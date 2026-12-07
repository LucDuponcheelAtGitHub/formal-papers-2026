module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miryam Mi-Ying Huang, Chung-Wei Lee, Max
   Raffel, Er-Cheng Tang, "Attribute-based Undetectable Watermarking for Generative AI Models",
   arXiv:2608.03174v1, https://arxiv.org/abs/2608.03174. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03174.AdaptiveRobustnessTarget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive Robustness — Step C1 Oracle-PPT Reduction Adversary

Formalizes Step C1 of Lemma 16 (`lemma:adaptive-robustness`, `main.tex:821`): switching the
guessed `j`-th distinct unauthorized target attribute `x̃`'s CPRF value from `CPRF.Eval(msk, x̃)`
(`targetGuessGame`, `G₁`) to a fresh uniform `r̃ ∈ {0, 1}^{outLen κ}` (`targetRandCPRFGame`, `G₁'`)
is computationally indistinguishable under adaptive CPRF security
(`ConstrainedPRF.IsAdaptiveSecure`).

## Main results

* `Papers.arxiv_2608_03174.robCPRFStepHandler`, `robCPRFAdv`: adaptive CPRF adversary.
* `Papers.arxiv_2608_03174.isOraclePPT_robCPRFAdv`: `robCPRFAdv` is oracle-PPT.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section StepC1

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-- Internal state of the adaptive CPRF reduction handler `robCPRFStepHandler`, tracking distinct
unauthorized attributes seen, the guessed target attribute `x*`, its cached CPRF value, and the
logged `(out, c)` pairs for `x*`. -/
abbrev RobCPRFState (Sym : Type) : Type :=
  ((List (List Bool) × Option (List Bool)) × Option (List Bool)) × List (List Sym × List Bool)

private abbrev encRobCPRFMeta :
    ((List (List Bool) × Option (List Bool)) × Option (List Bool)) ↪ List Bool :=
  encPair (encPair (encList encBits) (encOption encBits)) (encOption encBits)

private abbrev encRobCPRFState (encSym : Sym ↪ List Bool) : RobCPRFState Sym ↪ List Bool :=
  encPair encRobCPRFMeta (encList (encPair (encList encSym) encBits))

private abbrev RobCPRFCaller : Type := ((ℕ × List Bool) × ℕ) × List Bool

private abbrev encRobCPRFCaller : RobCPRFCaller ↪ List Bool :=
  encPair (encPair (encPair encUnary encBits) encUnary) encBits

/-- Open stateful handler simulating the generation oracle of `G_1` / `G_2` against a CPRF oracle
by routing the `j`-th distinct unauthorized attribute to `CPRFOp.challenge` and all other
attributes to `CPRFOp.eval`. -/
@[expose] noncomputable def robCPRFStepHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (f_κ : List Bool) (j : ℕ) (req : Unit × List Bool) :
    StateT (RobCPRFState Sym) (WordOracleComp CPRFOp) (List Bool) :=
  fun (((seen, target), tVal), tlog) => do
    let out' ← ProbOracleComp.sample (K.model.sample κ req.2)
    let x := K.classifier.classify κ out'
    if K.cprf.evalPolicy κ f_κ x = true then do
      let r ← List.take (K.cprf.outLen κ) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x)
      let c ← ProbOracleComp.sample (K.prc.encode κ (K.prc.gen κ (K.prg r)))
      let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
      return (encList encSym out, (((seen, target), tVal), tlog))
    else if target == some x then do
      let r := tVal.getD []
      let c ← ProbOracleComp.sample (K.prc.encode κ (K.prc.gen κ (K.prg r)))
      let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
      return (encList encSym out, (((seen, target), tVal), (out, c) :: tlog))
    else if seen.contains x then do
      let r ← List.take (K.cprf.outLen κ) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x)
      let c ← ProbOracleComp.sample (K.prc.encode κ (K.prc.gen κ (K.prg r)))
      let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
      return (encList encSym out, (((seen, target), tVal), tlog))
    else if seen.length == j then do
      let r ← List.take (K.cprf.outLen κ) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.challenge, x)
      let c ← ProbOracleComp.sample (K.prc.encode κ (K.prc.gen κ (K.prg r)))
      let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
      return (encList encSym out, (((x :: seen, some x), some r), (out, c) :: tlog))
    else do
      let r ← List.take (K.cprf.outLen κ) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x)
      let c ← ProbOracleComp.sample (K.prc.encode κ (K.prc.gen κ (K.prg r)))
      let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
      return (encList encSym out, (((x :: seen, target), tVal), tlog))

/-- Adaptive CPRF distinguisher used in Step C1 of Lemma 16 (`AdaptiveRobustnessCPRF.lean`):
samples a guessed unauthorized-attribute index `j`, obtains `dk_f` via `CPRFOp.constrain`, simulates
`adv` via `robCPRFStepHandler`, and checks the target-attribute robustness win predicate. -/
@[expose] noncomputable def robCPRFAdv (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q cskCap : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) :
    ℕ → List Bool → WordOracleComp CPRFOp Bool := fun κ _ => do
  let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q κ))
  if decide (j < Q κ) then do
    let dk ← List.take (cskCap κ) <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
        (CPRFOp.constrain, f κ)
    let (outStar, (((_, target), tVal), tlog)) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (robCPRFStepHandler K κ (f κ) j)) (adv κ dk)).run ((([], none), none), [])
    return (target == some (K.classifier.classify κ outStar)) &&
      relHammingDistSetLtBool outStar (tlog.map Prod.fst) δ &&
      !K.prc.decode κ (K.prc.gen κ (K.prg (tVal.getD []))) (K.randRecover.recover κ outStar)
  else
    return false

private theorem isOraclePPT_bind_pair_cprf {Operation α β γ : Type}
    [DecidableEq Operation] {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {first : α → WordOracleComp Operation β} {second : α × β → WordOracleComp Operation γ}
    (h1 : IsOraclePPTOn encA encB first)
    (h2 : IsOraclePPTOn (encPair encA encB) encC second) :
    IsOraclePPTOn encA encC (fun a => do let b ← first a; second (a, b)) :=
  h1.bind_with (second := fun a b => second (a, b)) h2

private abbrev RobArg0 (Sym : Type) : Type :=
  RobCPRFCaller × (Unit × List Bool) × RobCPRFState Sym

private abbrev encRobArg0 (encSym : Sym ↪ List Bool) : RobArg0 Sym ↪ List Bool :=
  encPair encRobCPRFCaller (encPair (encPair encUnit encBits) (encRobCPRFState encSym))

private abbrev RobArg1 (Sym : Type) : Type := RobArg0 Sym × List Sym

private abbrev encRobArg1 (encSym : Sym ↪ List Bool) : RobArg1 Sym ↪ List Bool :=
  encPair (encRobArg0 encSym) (encList encSym)

private theorem isOraclePPT_robCPRF_mkBranch (K : ConstructionComponents encSym)
    {rProg : RobArg1 Sym → WordOracleComp CPRFOp (List Bool)}
    (hrProg : IsOraclePPTOn (encRobArg1 encSym) encBits rProg)
    {newMeta : RobArg1 Sym → List Bool →
      (List (List Bool) × Option (List Bool)) × Option (List Bool)}
    (hnewMeta : ComputableInPolyTime (fun q : RobArg1 Sym × List Bool => newMeta q.1 q.2)
      (encPair (encRobArg1 encSym) encBits) encRobCPRFMeta)
    (pushLog : Bool) :
    IsOraclePPTOn (Operation := CPRFOp) (encRobArg1 encSym)
      (encPair encBits (encRobCPRFState encSym))
      (fun p : RobArg1 Sym => do
        let r ← rProg p
        let c ← ProbOracleComp.sample (K.prc.encode p.1.1.1.1.1 (K.prc.gen p.1.1.1.1.1 (K.prg r)))
        let out ← ProbOracleComp.sample (K.model.run p.1.1.1.1.1 p.1.2.1.2 c)
        return (encList encSym out,
          (newMeta p r, if pushLog then (out, c) :: p.1.2.2.2 else p.1.2.2.2))) := by
  let encSt := encRobCPRFState encSym
  let encTLog := encList (encPair (encList encSym) encBits)
  let Core := (((ℕ × List Bool) × List Bool) ×
    ((List (List Bool) × Option (List Bool)) × Option (List Bool))) × List (List Sym × List Bool)
  let encCore0 := encPair encUnary encBits
  let encCore1 := encPair encCore0 encBits
  let encCore2 := encPair encCore1 encRobCPRFMeta
  let encCore : Core ↪ List Bool := encPair encCore2 encTLog
  have hcore : IsPPTOn encCore (encPair encBits encSt) (fun q : Core => do
      let c ← K.prc.encode q.1.1.1.1 q.1.1.2
      let out ← K.model.run q.1.1.1.1 q.1.1.1.2 c
      return (encList encSym out,
        (q.1.2, if pushLog then (out, c) :: q.2 else q.2))) := by
    have hf2 := ComputableInPolyTime.fst encCore2 encTLog
    have hf1 := (ComputableInPolyTime.fst encCore1 encRobCPRFMeta).comp hf2
    have hκc := (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst encCore0 encBits).comp hf1)
    have hπc := (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.fst encCore0 encBits).comp hf1)
    have hsc := (ComputableInPolyTime.snd encCore0 encBits).comp hf1
    have hmc := (ComputableInPolyTime.snd encCore1 encRobCPRFMeta).comp hf2
    have htlc := ComputableInPolyTime.snd encCore2 encTLog
    have henc : IsPPTOn encCore encBits (fun q : Core => K.prc.encode q.1.1.1.1 q.1.1.2) :=
      K.prc.encode_ppt.preprocess (hκc.prod hsc)
    have hfCB := ComputableInPolyTime.fst encCore encBits
    have hsCB := ComputableInPolyTime.snd encCore encBits
    have hrun : IsPPTOn (encPair encCore encBits) (encList encSym)
        (fun q : Core × List Bool => K.model.run q.1.1.1.1.1 q.1.1.1.1.2 q.2) :=
      K.model.run_ppt.preprocess ((hκc.comp hfCB).prod ((hπc.comp hfCB).prod hsCB))
    let encAll := encPair (encPair encCore encBits) (encList encSym)
    have hfAll := ComputableInPolyTime.fst (encPair encCore encBits) (encList encSym)
    have hout := ComputableInPolyTime.snd (encPair encCore encBits) (encList encSym)
    have hmAll := (hmc.comp hfCB).comp hfAll
    have htlAll := (htlc.comp hfCB).comp hfAll
    have hcAll := hsCB.comp hfAll
    have hlogOut : ComputableInPolyTime
        (fun q : (Core × List Bool) × List Sym =>
          if pushLog then (q.2, q.1.2) :: q.1.1.2 else q.1.1.2) encAll encTLog := by
      cases pushLog
      · exact htlAll
      · exact ComputableInPolyTime.cons' (hout.prod hcAll) htlAll
    have hstep : IsPPTOn (encPair encCore encBits) (encPair encBits encSt)
        (fun q : Core × List Bool => do
          let out ← K.model.run q.1.1.1.1.1 q.1.1.1.1.2 q.2
          return (encList encSym out,
            (q.1.1.2, if pushLog then (out, q.2) :: q.1.2 else q.1.2))) := by
      simpa only [bind_pure_comp] using hrun.map_with
        (f := fun q out => (encList encSym out,
          (q.1.1.2, if pushLog then (out, q.2) :: q.1.2 else q.1.2)))
        (hout.encoding_comp.prod (hmAll.prod hlogOut))
    exact henc.bind_with hstep
  let inp2 := encPair (encRobArg1 encSym) encBits
  have hf2 := ComputableInPolyTime.fst (encRobArg1 encSym) encBits
  have hs2 := ComputableInPolyTime.snd (encRobArg1 encSym) encBits
  have hf1 := ComputableInPolyTime.fst (encRobArg0 encSym) (encList encSym)
  have hf0 := ComputableInPolyTime.fst encRobCPRFCaller
    (encPair (encPair encUnit encBits) encSt)
  have hs0 := ComputableInPolyTime.snd encRobCPRFCaller
    (encPair (encPair encUnit encBits) encSt)
  have hκ2 : ComputableInPolyTime (fun q : RobArg1 Sym × List Bool => q.1.1.1.1.1.1)
      inp2 encUnary :=
    ((by polytime : ComputableInPolyTime (fun c : RobCPRFCaller => c.1.1.1)
      encRobCPRFCaller encUnary).comp hf0).comp (hf1.comp hf2)
  have hπ2 : ComputableInPolyTime (fun q : RobArg1 Sym × List Bool => q.1.1.2.1.2)
      inp2 encBits :=
    (((ComputableInPolyTime.snd encUnit encBits).comp
      (ComputableInPolyTime.fst (encPair encUnit encBits) encSt)).comp hs0).comp (hf1.comp hf2)
  have htl2 : ComputableInPolyTime (fun q : RobArg1 Sym × List Bool => q.1.1.2.2.2)
      inp2 encTLog :=
    (((ComputableInPolyTime.snd encRobCPRFMeta encTLog).comp
      (ComputableInPolyTime.snd (encPair encUnit encBits) encSt)).comp hs0).comp (hf1.comp hf2)
  have hsKey2 : ComputableInPolyTime
      (fun q : RobArg1 Sym × List Bool => K.prc.gen q.1.1.1.1.1.1 (K.prg q.2)) inp2 encBits :=
    K.prc.gen_polyTime.comp (hκ2.prod (K.prg_polyTime.comp hs2))
  have hstep2 : IsOraclePPTOn (Operation := CPRFOp) inp2 (encPair encBits encSt)
      (fun q : RobArg1 Sym × List Bool => do
        let c ← ProbOracleComp.sample
          (K.prc.encode q.1.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1.1 (K.prg q.2)))
        let out ← ProbOracleComp.sample (K.model.run q.1.1.1.1.1.1 q.1.1.2.1.2 c)
        return (encList encSym out,
          (newMeta q.1 q.2, if pushLog then (out, c) :: q.1.1.2.2.2 else q.1.1.2.2.2))) := by
    refine (hcore.preprocess
      ((((hκ2.prod hπ2).prod hsKey2).prod hnewMeta).prod htl2)).isOraclePPTOn.congr
        fun q State oracle s => ?_
    simp only [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_bind,
      OracleComp.interpret_pure]
  exact isOraclePPT_bind_pair_cprf (Operation := CPRFOp) hrProg hstep2

private noncomputable def robCPRFSecondStep (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (q : RobArg1 Sym) :
    WordOracleComp CPRFOp (List Bool × RobCPRFState Sym) :=
  let x := K.classifier.classify q.1.1.1.1.1 q.2
  if K.cprf.evalPolicy q.1.1.1.1.1 (f q.1.1.1.1.1) x = true then do
    let r ← List.take (K.cprf.outLen q.1.1.1.1.1) <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x)
    let c ← ProbOracleComp.sample (K.prc.encode q.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1 (K.prg r)))
    let out ← ProbOracleComp.sample (K.model.run q.1.1.1.1.1 q.1.2.1.2 c)
    return (encList encSym out, (q.1.2.2.1, q.1.2.2.2))
  else if (q.1.2.2.1.1.2 == some x) = true then do
    let r := q.1.2.2.1.2.getD []
    let c ← ProbOracleComp.sample (K.prc.encode q.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1 (K.prg r)))
    let out ← ProbOracleComp.sample (K.model.run q.1.1.1.1.1 q.1.2.1.2 c)
    return (encList encSym out, (q.1.2.2.1, (out, c) :: q.1.2.2.2))
  else if q.1.2.2.1.1.1.contains x = true then do
    let r ← List.take (K.cprf.outLen q.1.1.1.1.1) <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x)
    let c ← ProbOracleComp.sample (K.prc.encode q.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1 (K.prg r)))
    let out ← ProbOracleComp.sample (K.model.run q.1.1.1.1.1 q.1.2.1.2 c)
    return (encList encSym out, (q.1.2.2.1, q.1.2.2.2))
  else if (q.1.2.2.1.1.1.length == q.1.1.1.2) = true then do
    let r ← List.take (K.cprf.outLen q.1.1.1.1.1) <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.challenge, x)
    let c ← ProbOracleComp.sample (K.prc.encode q.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1 (K.prg r)))
    let out ← ProbOracleComp.sample (K.model.run q.1.1.1.1.1 q.1.2.1.2 c)
    return (encList encSym out, (((x :: q.1.2.2.1.1.1, some x), some r), (out, c) :: q.1.2.2.2))
  else do
    let r ← List.take (K.cprf.outLen q.1.1.1.1.1) <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x)
    let c ← ProbOracleComp.sample (K.prc.encode q.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1 (K.prg r)))
    let out ← ProbOracleComp.sample (K.model.run q.1.1.1.1.1 q.1.2.1.2 c)
    return (encList encSym out, (((x :: q.1.2.2.1.1.1, q.1.2.2.1.1.2), q.1.2.2.1.2), q.1.2.2.2))

private theorem computableInPolyTime_robCPRFStepPreds (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) :
    ComputableInPolyTime (fun p : RobArg1 Sym =>
        K.cprf.evalPolicy p.1.1.1.1.1 (f p.1.1.1.1.1) (K.classifier.classify p.1.1.1.1.1 p.2))
      (encRobArg1 encSym) encBool ∧
    ComputableInPolyTime (fun p : RobArg1 Sym =>
        p.1.2.2.1.1.2 == some (K.classifier.classify p.1.1.1.1.1 p.2))
      (encRobArg1 encSym) encBool ∧
    ComputableInPolyTime (fun p : RobArg1 Sym =>
        p.1.2.2.1.1.1.contains (K.classifier.classify p.1.1.1.1.1 p.2))
      (encRobArg1 encSym) encBool ∧
    ComputableInPolyTime (fun p : RobArg1 Sym =>
        p.1.2.2.1.1.1.length == p.1.1.1.2)
      (encRobArg1 encSym) encBool := by
  let inp0 := encRobArg0 encSym
  let inp1 := encRobArg1 encSym
  let encSt := encRobCPRFState encSym
  let encTLog := encList (encPair (encList encSym) encBits)
  have hf0 := ComputableInPolyTime.fst encRobCPRFCaller
    (encPair (encPair encUnit encBits) encSt)
  have hs0 := ComputableInPolyTime.snd encRobCPRFCaller
    (encPair (encPair encUnit encBits) encSt)
  have hf1 := ComputableInPolyTime.fst inp0 (encList encSym)
  have hs1 := ComputableInPolyTime.snd inp0 (encList encSym)
  have hκC : ComputableInPolyTime (fun c : RobCPRFCaller => c.1.1.1) encRobCPRFCaller encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst (encPair encUnary encBits) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encUnary) encBits))
  have hjC : ComputableInPolyTime (fun c : RobCPRFCaller => c.1.2) encRobCPRFCaller encUnary :=
    (ComputableInPolyTime.snd (encPair encUnary encBits) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encUnary) encBits)
  have hκ1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.1.1.1.1) inp1 encUnary :=
    (hκC.comp hf0).comp hf1
  have hj1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.1.1.2) inp1 encUnary :=
    (hjC.comp hf0).comp hf1
  have hmeta1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.2.2.1) inp1 encRobCPRFMeta :=
    ((ComputableInPolyTime.fst encRobCPRFMeta encTLog).comp
      ((ComputableInPolyTime.snd (encPair encUnit encBits) encSt).comp hs0)).comp hf1
  let encST := encPair (encList encBits) (encOption encBits)
  have hseen1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.2.2.1.1.1)
      inp1 (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) (encOption encBits)).comp
      ((ComputableInPolyTime.fst encST (encOption encBits)).comp hmeta1)
  have htgt1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.2.2.1.1.2)
      inp1 (encOption encBits) :=
    (ComputableInPolyTime.snd (encList encBits) (encOption encBits)).comp
      ((ComputableInPolyTime.fst encST (encOption encBits)).comp hmeta1)
  have hcls1 : ComputableInPolyTime (fun p : RobArg1 Sym => K.classifier.classify p.1.1.1.1.1 p.2)
      inp1 encBits := K.classifier.classify_polyTime.comp (hκ1.prod hs1)
  refine ⟨K.cprf.evalPolicy_polyTime.comp (hκ1.prod ((hf_pt.comp hκ1).prod hcls1)), ?_, ?_,
    ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encBits).comp hseen1) hj1⟩
  · have hdec := ComputableInPolyTime.decide_eq' htgt1
      ((ComputableInPolyTime.optionSome encBits).comp hcls1)
    convert hdec using 1; funext p
    exact Bool.eq_iff_iff.mpr
      (by dsimp only [Function.comp_def]; rw [beq_iff_eq, decide_eq_true_eq])
  · have htest : ComputableInPolyTime (fun q : RobArg1 Sym × List Bool =>
        q.2 == K.classifier.classify q.1.1.1.1.1.1 q.1.2) (encPair inp1 encBits) encBool := by
      have hdec := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd inp1 encBits)
        (hcls1.comp (ComputableInPolyTime.fst inp1 encBits))
      convert hdec using 1; funext q
      exact Bool.eq_iff_iff.mpr
        (by dsimp only [Function.comp_def]; rw [beq_iff_eq, decide_eq_true_eq])
    have hany := ComputableInPolyTime.anyWithInput (encIn := inp1) hseen1
      (test := fun a x => x == K.classifier.classify a.1.1.1.1.1 a.2) htest
    have heq : (fun p : RobArg1 Sym =>
        p.1.2.2.1.1.1.contains (K.classifier.classify p.1.1.1.1.1 p.2)) =
        (fun p : RobArg1 Sym => p.1.2.2.1.1.1.any fun x =>
          x == K.classifier.classify p.1.1.1.1.1 p.2) := by
      funext p
      refine Bool.eq_iff_iff.mpr ?_
      rw [List.contains_iff_mem, List.any_eq_true]
      exact ⟨fun h => ⟨_, h, beq_self_eq_true _⟩, fun ⟨_, hm, he⟩ => beq_iff_eq.mp he ▸ hm⟩
    exact heq ▸ hany

private theorem isOraclePPT_robCPRFSecondStep (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) :
    IsOraclePPTOn (Operation := CPRFOp) (encRobArg1 encSym)
      (encPair encBits (encRobCPRFState encSym)) (robCPRFSecondStep K f) := by
  obtain ⟨hpol1, htgtEq1, hcont1, hlenEq1⟩ := computableInPolyTime_robCPRFStepPreds K hf_pt
  let inp0 := encRobArg0 encSym
  let inp1 := encRobArg1 encSym
  let encSt := encRobCPRFState encSym
  let encTLog := encList (encPair (encList encSym) encBits)
  have hf0 := ComputableInPolyTime.fst encRobCPRFCaller
    (encPair (encPair encUnit encBits) encSt)
  have hs0 := ComputableInPolyTime.snd encRobCPRFCaller
    (encPair (encPair encUnit encBits) encSt)
  have hf1 := ComputableInPolyTime.fst inp0 (encList encSym)
  have hs1 := ComputableInPolyTime.snd inp0 (encList encSym)
  have hκ1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.1.1.1.1) inp1 encUnary :=
    (((ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst (encPair encUnary encBits) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encUnary) encBits))).comp
      hf0).comp hf1
  have hmeta1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.2.2.1) inp1 encRobCPRFMeta :=
    ((ComputableInPolyTime.fst encRobCPRFMeta encTLog).comp
      ((ComputableInPolyTime.snd (encPair encUnit encBits) encSt).comp hs0)).comp hf1
  let encST := encPair (encList encBits) (encOption encBits)
  have hseen1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.2.2.1.1.1)
      inp1 (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) (encOption encBits)).comp
      ((ComputableInPolyTime.fst encST (encOption encBits)).comp hmeta1)
  have htgt1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.2.2.1.1.2)
      inp1 (encOption encBits) :=
    (ComputableInPolyTime.snd (encList encBits) (encOption encBits)).comp
      ((ComputableInPolyTime.fst encST (encOption encBits)).comp hmeta1)
  have htval1 : ComputableInPolyTime (fun p : RobArg1 Sym => p.1.2.2.1.2)
      inp1 (encOption encBits) :=
    (ComputableInPolyTime.snd encST (encOption encBits)).comp hmeta1
  have hcls1 : ComputableInPolyTime (fun p : RobArg1 Sym => K.classifier.classify p.1.1.1.1.1 p.2)
      inp1 encBits := K.classifier.classify_polyTime.comp (hκ1.prod hs1)
  have houtLen1 : ComputableInPolyTime (fun p : RobArg1 Sym => K.cprf.outLen p.1.1.1.1.1)
      inp1 encUnary := K.cprf.outLen_polyTime.comp hκ1
  have hrEval : IsOraclePPTOn (Operation := CPRFOp) inp1 encBits (fun p : RobArg1 Sym =>
      List.take (K.cprf.outLen p.1.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.eval, K.classifier.classify p.1.1.1.1.1 p.2)) :=
    IsOraclePPTOn.query_take CPRFOp.eval hcls1 houtLen1
  have hrChal : IsOraclePPTOn (Operation := CPRFOp) inp1 encBits (fun p : RobArg1 Sym =>
      List.take (K.cprf.outLen p.1.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.challenge, K.classifier.classify p.1.1.1.1.1 p.2)) :=
    IsOraclePPTOn.query_take CPRFOp.challenge hcls1 houtLen1
  have hrCached : IsOraclePPTOn (Operation := CPRFOp) inp1 encBits
      (fun p : RobArg1 Sym => pure (p.1.2.2.1.2.getD [])) :=
    (ComputableInPolyTime.optionGetDWithInput htval1
      (ComputableInPolyTime.const (encIn := inp1) (encOut := encBits) [])).isPPTOn.isOraclePPTOn
  let inp2 := encPair inp1 encBits
  have hf2 := ComputableInPolyTime.fst inp1 encBits
  have hs2 := ComputableInPolyTime.snd inp1 encBits
  have hmetaSame : ComputableInPolyTime (fun q : RobArg1 Sym × List Bool => q.1.1.2.2.1)
      inp2 encRobCPRFMeta := hmeta1.comp hf2
  have hmetaCons : ComputableInPolyTime
      (fun q : RobArg1 Sym × List Bool =>
        ((K.classifier.classify q.1.1.1.1.1.1 q.1.2 :: q.1.1.2.2.1.1.1, q.1.1.2.2.1.1.2),
          q.1.1.2.2.1.2)) inp2 encRobCPRFMeta :=
    ((ComputableInPolyTime.cons' (hcls1.comp hf2) (hseen1.comp hf2)).prod (htgt1.comp hf2)).prod
      (htval1.comp hf2)
  have hmetaTgt : ComputableInPolyTime
      (fun q : RobArg1 Sym × List Bool =>
        ((K.classifier.classify q.1.1.1.1.1.1 q.1.2 :: q.1.1.2.2.1.1.1,
          some (K.classifier.classify q.1.1.1.1.1.1 q.1.2)), some q.2)) inp2 encRobCPRFMeta :=
    ((ComputableInPolyTime.cons' (hcls1.comp hf2) (hseen1.comp hf2)).prod
      ((ComputableInPolyTime.optionSome encBits).comp (hcls1.comp hf2))).prod
      ((ComputableInPolyTime.optionSome encBits).comp hs2)
  have hbrEvalSame := isOraclePPT_robCPRF_mkBranch K hrEval
    (newMeta := fun p _ => p.1.2.2.1) hmetaSame false
  have hbrEvalCons := isOraclePPT_robCPRF_mkBranch K hrEval
    (newMeta := fun p _ =>
      ((K.classifier.classify p.1.1.1.1.1 p.2 :: p.1.2.2.1.1.1, p.1.2.2.1.1.2), p.1.2.2.1.2))
    hmetaCons false
  have hbrCached := isOraclePPT_robCPRF_mkBranch K hrCached
    (newMeta := fun p _ => p.1.2.2.1) hmetaSame true
  have hbrChal := isOraclePPT_robCPRF_mkBranch K hrChal
    (newMeta := fun p r =>
      ((K.classifier.classify p.1.1.1.1.1 p.2 :: p.1.2.2.1.1.1,
        some (K.classifier.classify p.1.1.1.1.1 p.2)), some r))
    hmetaTgt true
  have hstep1 := IsOraclePPTOn.cond hpol1 hbrEvalSame
    (IsOraclePPTOn.cond htgtEq1 hbrCached
      (IsOraclePPTOn.cond hcont1 hbrEvalSame
        (IsOraclePPTOn.cond hlenEq1 hbrChal hbrEvalCons)))
  refine hstep1.congr fun q State oracle s => ?_
  unfold robCPRFSecondStep
  dsimp only
  by_cases h1 : K.cprf.evalPolicy q.1.1.1.1.1 (f q.1.1.1.1.1)
      (K.classifier.classify q.1.1.1.1.1 q.2) = true
  · simp only [h1, ite_true, Bool.false_eq_true, ite_false]
  · have h1F := Bool.eq_false_iff.mpr h1
    simp only [h1F, Bool.false_eq_true, ite_false]
    by_cases h2 : (q.1.2.2.1.1.2 == some (K.classifier.classify q.1.1.1.1.1 q.2)) = true
    · simp only [h2, ite_true, ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.pure_bind]
    · have h2F := Bool.eq_false_iff.mpr h2
      simp only [h2F, Bool.false_eq_true, ite_false]
      by_cases h3 : q.1.2.2.1.1.1.contains (K.classifier.classify q.1.1.1.1.1 q.2) = true
      · simp only [h3, ite_true]
      · have h3F := Bool.eq_false_iff.mpr h3
        simp only [h3F, Bool.false_eq_true, ite_false]
        by_cases h4 : (q.1.2.2.1.1.1.length == q.1.1.1.2) = true
        · simp only [h4, ite_true]
        · have h4F := Bool.eq_false_iff.mpr h4
          simp only [h4F, Bool.false_eq_true, ite_false]

private theorem isOraclePPT_robCPRFStepHandler (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) :
    IsOraclePPTOn (Operation := CPRFOp)
      (encHandlerCall encRobCPRFCaller encUnit (encRobCPRFState encSym))
      (encPair encBits (encRobCPRFState encSym))
      (fun ⟨caller, req, st⟩ =>
        robCPRFStepHandler K caller.1.1.1 (f caller.1.1.1) caller.1.2 req st) := by
  let inp0 := encRobArg0 encSym
  let encSt := encRobCPRFState encSym
  have hf0 := ComputableInPolyTime.fst encRobCPRFCaller
    (encPair (encPair encUnit encBits) encSt)
  have hs0 := ComputableInPolyTime.snd encRobCPRFCaller
    (encPair (encPair encUnit encBits) encSt)
  have hκ0 : ComputableInPolyTime (fun p : RobArg0 Sym => p.1.1.1.1) inp0 encUnary :=
    ((ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst (encPair encUnary encBits) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encUnary) encBits))).comp hf0
  have hπ0 : ComputableInPolyTime (fun p : RobArg0 Sym => p.2.1.2) inp0 encBits :=
    ((ComputableInPolyTime.snd encUnit encBits).comp
      (ComputableInPolyTime.fst (encPair encUnit encBits) encSt)).comp hs0
  have hsample : IsOraclePPTOn (Operation := CPRFOp) inp0 (encList encSym)
      (fun p : RobArg0 Sym => ProbOracleComp.sample (K.model.sample p.1.1.1.1 p.2.1.2)) :=
    (K.model.isPPTOn_sample.preprocess (hκ0.prod hπ0)).isOraclePPTOn
  refine (isOraclePPT_bind_pair_cprf (Operation := CPRFOp) hsample
    (isOraclePPT_robCPRFSecondStep K hf_pt)).congr
    fun ⟨caller, ⟨⟨⟩, π⟩, (((seen, target), tVal), tlog)⟩ State oracle s => ?_
  unfold robCPRFStepHandler robCPRFSecondStep
  rfl

theorem isOraclePPT_robCPRFAdv (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {δ : ℚ} {Q cskCap : ℕ → ℕ}
    (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    (hcsk_pt : ComputableInPolyTime cskCap encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    IsOraclePPT encBool (robCPRFAdv K f δ Q cskCap adv) := by
  obtain ⟨outCap, houtCap_pt, houtCap_le⟩ := exists_modelRun_outCap K
  let enc0 := encPair encUnary encBits
  let enc1 := encPair enc0 encUnary
  let encSt := encRobCPRFState encSym
  have hsplit : IsOraclePPTOn (Operation := CPRFOp) enc0 encUnary
      (fun p : ℕ × List Bool => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q p.1))) :=
    (isPPTOn_sampleDyadicIndex
      (hQ_pt.comp (ComputableInPolyTime.fst encUnary encBits))).isOraclePPTOn
  have hκ1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.1) enc1 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst enc0 encUnary)
  have hcond1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < Q p.1.1))
      enc1 encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd enc0 encUnary).prod
      (hQ_pt.comp hκ1))
  have hdk : IsOraclePPTOn (Operation := CPRFOp) enc1 encBits (fun p : (ℕ × List Bool) × ℕ =>
      List.take (cskCap p.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.constrain, f p.1.1)) :=
    IsOraclePPTOn.query_take CPRFOp.constrain (hf_pt.comp hκ1) (hcsk_pt.comp hκ1)
  let resFn : RobCPRFCaller → List Bool → ℕ := fun caller π =>
    16 * outCap caller.1.1.1 π + 32 * K.classifier.attrLen caller.1.1.1 +
      16 * K.cprf.outLen caller.1.1.1 + 16 * K.prc.codeLen caller.1.1.1 + 128
  have hres_pt : ComputableInPolyTime (fun p : RobCPRFCaller × List Bool => resFn p.1 p.2)
      (encPair encRobCPRFCaller encBits) encUnary := by
    have hκ : ComputableInPolyTime (fun p : RobCPRFCaller × List Bool => p.1.1.1.1)
        (encPair encRobCPRFCaller encBits) encUnary := by polytime
    have hcap := houtCap_pt.comp (hκ.prod (ComputableInPolyTime.snd encRobCPRFCaller encBits))
    have hattr := K.classifier.attrLen_polyTime.comp hκ
    have hout := K.cprf.outLen_polyTime.comp hκ
    have hcode := K.prc.codeLen_polyTime.comp hκ
    dsimp only [resFn]; polytime
  have hrun : IsOraclePPTOn (Operation := CPRFOp) encRobCPRFCaller (encPair (encList encSym) encSt)
      (fun caller : RobCPRFCaller =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (robCPRFStepHandler K caller.1.1.1 (f caller.1.1.1) caller.1.2))
          (adv caller.1.1.1 caller.2)).run ((([], none), none), [])) := by
    refine hadv.run_interpret_preprocess_open (operationEncoding := encUnit)
      (stateEncoding := encSt)
      (prepare := fun caller : RobCPRFCaller => (caller.1.1.1, caller.2))
      (initial := fun _ => ((([], none), none), []))
      (resources := resFn) (invariant := fun _ _ => True)
      (by polytime) (isOraclePPT_robCPRFStepHandler K hf_pt)
      (ComputableInPolyTime.const (encIn := encRobCPRFCaller) (encOut := encSt)
        ((([], none), none), []))
      (fun _ => trivial) hres_pt ?_
    rintro caller ⟨⟨⟩, π⟩ ⟨⟨⟨seen, target⟩, tVal⟩, tlog⟩ _ ⟨reply, st'⟩ hmem
    have hgrow : ∀ (out : List Sym) (x c : List Bool) (seen' : List (List Bool))
        (target' tVal' : Option (List Bool)) (tlog' : List (List Sym × List Bool)),
        (encList encSym out).length ≤ outCap caller.1.1.1 π →
        x.length = K.classifier.attrLen caller.1.1.1 →
        c.length = K.prc.codeLen caller.1.1.1 →
        (encList encBits seen').length ≤ (encList encBits seen).length + (2 * x.length + 4) →
        (encOption encBits target').length ≤ (encOption encBits target).length + (x.length + 2) →
        (encOption encBits tVal').length ≤
          (encOption encBits tVal).length + (K.cprf.outLen caller.1.1.1 + 2) →
        (encList (encPair (encList encSym) encBits) tlog').length ≤
          (encList (encPair (encList encSym) encBits) tlog).length +
            (4 * (encList encSym out).length + 2 * c.length + 6) →
        True ∧ (encList encSym out).length ≤ resFn caller π ∧
          (encSt (((seen', target'), tVal'), tlog')).length ≤
            (encSt (((seen, target), tVal), tlog)).length + resFn caller π := by
      intro out x c seen' target' tVal' tlog' hout hx hc hsn ht hv hl
      refine ⟨trivial, by dsimp only [resFn]; omega, ?_⟩
      dsimp only [encSt, encRobCPRFState, encRobCPRFMeta, resFn] at hsn ht hv hl ⊢
      simp only [length_encPair]; omega
    have hcons_seen : ∀ x : List Bool,
        (encList encBits (x :: seen)).length ≤ (encList encBits seen).length + (2 * x.length + 4) :=
      fun x => by enc_len
    have hopt_x : ∀ x : List Bool,
        (encOption encBits (some x)).length ≤
          (encOption encBits target).length + (x.length + 2) := by
      intro x
      have h0 : (encOption encBits (some x)).length ≤ x.length + 2 := by enc_len
      omega
    have hopt_r : ∀ r : List Bool, r.length ≤ K.cprf.outLen caller.1.1.1 →
        (encOption encBits (some r)).length ≤
          (encOption encBits tVal).length + (K.cprf.outLen caller.1.1.1 + 2) := by
      intro r hr
      have h0 : (encOption encBits (some r)).length ≤ r.length + 2 := by enc_len
      omega
    have hcons_tlog : ∀ (out : List Sym) (c : List Bool),
        (encList (encPair (encList encSym) encBits) ((out, c) :: tlog)).length ≤
          (encList (encPair (encList encSym) encBits) tlog).length +
            (4 * (encList encSym out).length + 2 * c.length + 6) := fun out c => by enc_len
    unfold robCPRFStepHandler at hmem
    supp_cases hmem with ⟨out', -, hmem1⟩
    have hxlen := K.classifier.classify_length caller.1.1.1 out'
    rcases hmem1 with ⟨_, r, ⟨a, -, rfl⟩, c, hc, out, hout, rfl, rfl⟩ | ⟨_, hmem2⟩
    · have hclen := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
      have hout_le := houtCap_le _ _ c (le_of_eq hclen) out
        (by simpa [ProbComp.support_eval] using hout)
      exact hgrow out _ c seen target tVal tlog hout_le hxlen hclen
        (by omega) (by omega) (by omega) (by omega)
    · rcases hmem2 with ⟨_, c, hc, out, hout, rfl, rfl⟩ | ⟨_, hmem3⟩
      · have hclen := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
        have hout_le := houtCap_le _ _ c (le_of_eq hclen) out
          (by simpa [ProbComp.support_eval] using hout)
        exact hgrow out _ c seen target tVal _ hout_le hxlen hclen
          (by omega) (by omega) (by omega) (hcons_tlog _ _)
      · rcases hmem3 with ⟨_, r, ⟨a, -, rfl⟩, c, hc, out, hout, rfl, rfl⟩ | ⟨_, hmem4⟩
        · have hclen := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
          have hout_le := houtCap_le _ _ c (le_of_eq hclen) out
            (by simpa [ProbComp.support_eval] using hout)
          exact hgrow out _ c seen target tVal tlog hout_le hxlen hclen
            (by omega) (by omega) (by omega) (by omega)
        · rcases hmem4 with ⟨_, r, ⟨a, -, rfl⟩, c, hc, out, hout, rfl, rfl⟩ |
              ⟨_, r, ⟨a, -, rfl⟩, c, hc, out, hout, rfl, rfl⟩
          · have hclen := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
            have hout_le := houtCap_le _ _ c (le_of_eq hclen) out
              (by simpa [ProbComp.support_eval] using hout)
            exact hgrow out _ c _ (some _) (some _) _ hout_le hxlen hclen (hcons_seen _)
              (hopt_x _) (hopt_r _ (List.length_take_le _ _)) (hcons_tlog _ _)
          · have hclen := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
            have hout_le := houtCap_le _ _ c (le_of_eq hclen) out
              (by simpa [ProbComp.support_eval] using hout)
            exact hgrow out _ c _ target tVal tlog hout_le hxlen hclen
              (hcons_seen _) (by omega) (by omega) (by omega)
  let encOut := encPair encRobCPRFCaller (encPair (encList encSym) encSt)
  let encST := encPair (encList encBits) (encOption encBits)
  let encTLog := encList (encPair (encList encSym) encBits)
  have hfin : ComputableInPolyTime
      (fun p : RobCPRFCaller × List Sym × RobCPRFState Sym =>
        (p.2.2.1.1.2 == some (K.classifier.classify p.1.1.1.1 p.2.1)) &&
          relHammingDistSetLtBool p.2.1 (p.2.2.2.map Prod.fst) δ &&
          !K.prc.decode p.1.1.1.1 (K.prc.gen p.1.1.1.1 (K.prg (p.2.2.1.2.getD [])))
            (K.randRecover.recover p.1.1.1.1 p.2.1)) encOut encBool := by
    have hfO := ComputableInPolyTime.fst encRobCPRFCaller (encPair (encList encSym) encSt)
    have hsO := ComputableInPolyTime.snd encRobCPRFCaller (encPair (encList encSym) encSt)
    have hκO : ComputableInPolyTime (fun p : RobCPRFCaller × List Sym × RobCPRFState Sym =>
        p.1.1.1.1) encOut encUnary :=
      (by polytime : ComputableInPolyTime (fun c : RobCPRFCaller => c.1.1.1)
        encRobCPRFCaller encUnary).comp hfO
    have houtO := (ComputableInPolyTime.fst (encList encSym) encSt).comp hsO
    have hstO := (ComputableInPolyTime.snd (encList encSym) encSt).comp hsO
    have hmetaO := (ComputableInPolyTime.fst encRobCPRFMeta encTLog).comp hstO
    have htlogO := (ComputableInPolyTime.snd encRobCPRFMeta encTLog).comp hstO
    have htgtO : ComputableInPolyTime (fun p : RobCPRFCaller × List Sym × RobCPRFState Sym =>
        p.2.2.1.1.2) encOut (encOption encBits) :=
      (ComputableInPolyTime.snd (encList encBits) (encOption encBits)).comp
        ((ComputableInPolyTime.fst encST (encOption encBits)).comp hmetaO)
    have htvalO : ComputableInPolyTime (fun p : RobCPRFCaller × List Sym × RobCPRFState Sym =>
        p.2.2.1.2) encOut (encOption encBits) :=
      (ComputableInPolyTime.snd encST (encOption encBits)).comp hmetaO
    have hclsO := K.classifier.classify_polyTime.comp (hκO.prod houtO)
    have htgtEqO : ComputableInPolyTime (fun p : RobCPRFCaller × List Sym × RobCPRFState Sym =>
        p.2.2.1.1.2 == some (K.classifier.classify p.1.1.1.1 p.2.1)) encOut encBool := by
      have hdec := ComputableInPolyTime.decide_eq' htgtO
        ((ComputableInPolyTime.optionSome encBits).comp hclsO)
      convert hdec using 1; funext p
      exact Bool.eq_iff_iff.mpr
        (by dsimp only [Function.comp_def]; rw [beq_iff_eq, decide_eq_true_eq])
    have houtsO : ComputableInPolyTime (fun p : RobCPRFCaller × List Sym × RobCPRFState Sym =>
        p.2.2.2.map Prod.fst) encOut (encList (encList encSym)) :=
      (ComputableInPolyTime.map (ComputableInPolyTime.fst (encList encSym) encBits)).comp htlogO
    have hdistO := (computableInPolyTime_relHammingDistSetLtBool encSym δ).comp (houtO.prod houtsO)
    have hrO := ComputableInPolyTime.optionGetDWithInput htvalO
      (ComputableInPolyTime.const (encIn := encOut) (encOut := encBits) [])
    have hsKeyO := K.prc.gen_polyTime.comp (hκO.prod (K.prg_polyTime.comp hrO))
    have hrecO := K.randRecover.recover_polyTime.comp (hκO.prod houtO)
    have hdecO := K.prc.decode_polyTime.comp (hκO.prod (hsKeyO.prod hrecO))
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (htgtEqO.prod hdistO)).prod
        (ComputableInPolyTime.bool_not.comp hdecO))
  have hrunPost : IsOraclePPTOn (Operation := CPRFOp) encRobCPRFCaller encBool
      (fun caller : RobCPRFCaller => do
        let (outStar, (((_, target), tVal), tlog)) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (robCPRFStepHandler K caller.1.1.1 (f caller.1.1.1) caller.1.2))
          (adv caller.1.1.1 caller.2)).run ((([], none), none), [])
        return (target == some (K.classifier.classify caller.1.1.1 outStar)) &&
          relHammingDistSetLtBool outStar (tlog.map Prod.fst) δ &&
          !K.prc.decode caller.1.1.1 (K.prc.gen caller.1.1.1 (K.prg (tVal.getD [])))
            (K.randRecover.recover caller.1.1.1 outStar)) := by
    simpa only [bind_pure_comp] using hrun.map_with
      (f := fun caller r =>
        (r.2.1.1.2 == some (K.classifier.classify caller.1.1.1 r.1)) &&
          relHammingDistSetLtBool r.1 (r.2.2.map Prod.fst) δ &&
          !K.prc.decode caller.1.1.1 (K.prc.gen caller.1.1.1 (K.prg (r.2.1.2.getD [])))
            (K.randRecover.recover caller.1.1.1 r.1)) hfin
  have hbranchTrue := isOraclePPT_bind_pair_cprf (Operation := CPRFOp) hdk hrunPost
  have hstep1 := IsOraclePPTOn.cond hcond1 hbranchTrue
    (ComputableInPolyTime.const (encIn := enc1) (encOut := encBool) false).isPPTOn.isOraclePPTOn
  refine ((isOraclePPT_bind_pair_cprf (Operation := CPRFOp) hsplit hstep1).congr
    fun p State oracle s => ?_).isOraclePPT
  unfold robCPRFAdv
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨j, s1⟩ _ => ?_
  by_cases hj : decide (j < Q p.1) = true
  · simp [hj]
  · simp [hj, ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_pure]

private lemma runWith_sample_cprf_ppt {State α : Type}
    (oracle : CPRFOp × List Bool → State → PMF (List Bool × State))
    (p : ProbComp α) (s : State) :
    ProbOracleComp.runWith oracle (ProbOracleComp.sample p) s = (ProbComp.eval p).map (·, s) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.sample,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
  have hread := OracleComp.run_interpret_stateless (m := PMF) (oracle := ProbComp.unifOracle) p s
  have hlift : (fun q => OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
      (OracleComp.query (Sum.inl q))) =
      (fun q s => (fun a => (a, s)) <$> ProbComp.unifOracle q) := by
    funext q s
    simp only [OracleComp.interpret_query, OracleComp.sumHandler, StateT.lift,
      PMF.monad_map_eq_map, PMF.map, PMF.monad_bind_eq_bind]
    rfl
  rw [hlift]
  simpa only [ProbComp.eval, OracleComp.evalWith_eq_interpret, PMF.monad_map_eq_map] using hread

private lemma runWith_bind_cprf_ppt {State α β : Type}
    (oracle : CPRFOp × List Bool → State → PMF (List Bool × State))
    (p : WordOracleComp CPRFOp α) (f : α → WordOracleComp CPRFOp β) (s : State) :
    ProbOracleComp.runWith oracle (p >>= f) s =
      (ProbOracleComp.runWith oracle p s).bind fun ⟨a, s'⟩ =>
        ProbOracleComp.runWith oracle (f a) s' := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
    StateT.run_bind, PMF.monad_bind_eq_bind]

/-- Evaluate `robCPRFStepHandler` against any stateful `CPRFOp` oracle. -/
theorem runWith_robCPRFStepHandler {State : Type}
    (oracle : CPRFOp × List Bool → State → PMF (List Bool × State))
    (K : ConstructionComponents encSym) (κ : ℕ) (f_κ : List Bool) (j : ℕ)
    (req : Unit × List Bool) (seen : List (List Bool)) (target tVal : Option (List Bool))
    (tlog : List (List Sym × List Bool)) (st : State) :
    ProbOracleComp.runWith oracle
      (robCPRFStepHandler K κ f_κ j req (((seen, target), tVal), tlog)) st =
    (ProbComp.eval (K.model.sample κ req.2)).bind fun out' =>
      let x := K.classifier.classify κ out'
      if K.cprf.evalPolicy κ f_κ x = true then
        (ProbOracleComp.runWith oracle
          (List.take (K.cprf.outLen κ) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.eval, x)) st).bind fun ⟨r, st'⟩ =>
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg r)))).bind fun c =>
            (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
              ((encList encSym out, (((seen, target), tVal), tlog)), st')
      else if target == some x then
        (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg (tVal.getD []))))).bind fun c =>
          (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
            ((encList encSym out, (((seen, target), tVal), (out, c) :: tlog)), st)
      else if seen.contains x then
        (ProbOracleComp.runWith oracle
          (List.take (K.cprf.outLen κ) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.eval, x)) st).bind fun ⟨r, st'⟩ =>
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg r)))).bind fun c =>
            (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
              ((encList encSym out, (((seen, target), tVal), tlog)), st')
      else if seen.length == j then
        (ProbOracleComp.runWith oracle
          (List.take (K.cprf.outLen κ) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.challenge, x)) st).bind fun ⟨r, st'⟩ =>
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg r)))).bind fun c =>
            (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
              ((encList encSym out, (((x :: seen, some x), some r), (out, c) :: tlog)), st')
      else
        (ProbOracleComp.runWith oracle
          (List.take (K.cprf.outLen κ) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.eval, x)) st).bind fun ⟨r, st'⟩ =>
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg r)))).bind fun c =>
            (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
              ((encList encSym out, (((x :: seen, target), tVal), tlog)), st') := by
  unfold robCPRFStepHandler
  rw [runWith_bind_cprf_ppt, runWith_sample_cprf_ppt, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  dsimp only [Function.comp_def]
  split_ifs
  all_goals
    simp only [runWith_bind_cprf_ppt, runWith_sample_cprf_ppt, ProbOracleComp.runWith_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Evaluate `robCPRFAdv` against any stateful `CPRFOp` oracle. -/
theorem runWith_robCPRFAdv {State : Type}
    (oracle : CPRFOp × List Bool → State → PMF (List Bool × State))
    (K : ConstructionComponents encSym) (f : ℕ → List Bool) (δ : ℚ)
    (Q cskCap : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym))
    (κ : ℕ) (inp : List Bool) (st : State) :
    (ProbOracleComp.runWith oracle (robCPRFAdv K f δ Q cskCap adv κ inp) st).map Prod.fst =
    (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun j =>
      if j.val < Q κ then
        (oracle (CPRFOp.constrain, f κ) st).bind fun ⟨dk0, st1⟩ =>
          (ProbOracleComp.runWith
            (fun q (p : RobCPRFState Sym × State) =>
              (ProbOracleComp.runWith oracle
                ((robCPRFStepHandler K κ (f κ) j.val q).run p.1) p.2).map
                  fun ⟨⟨a, s1'⟩, s2'⟩ => (a, s1', s2'))
            (adv κ (List.take (cskCap κ) dk0)) (((([], none), none), []), st1)).map fun r =>
              (r.2.1.1.1.2 == some (K.classifier.classify κ r.1)) &&
                relHammingDistSetLtBool r.1 (r.2.1.2.map Prod.fst) δ &&
                !K.prc.decode κ (K.prc.gen κ (K.prg (r.2.1.1.2.getD [])))
                  (K.randRecover.recover κ r.1)
      else PMF.pure false := by
  unfold robCPRFAdv
  rw [runWith_bind_cprf_ppt, runWith_sample_cprf_ppt, ProbComp.eval_sampleDyadicIndex,
    PMF.map_bind, PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  dsimp only [Function.comp_def]
  by_cases hj : j.val < Q κ
  · simp only [hj, decide_true, ite_true]
    rw [runWith_bind_cprf_ppt, PMF.map_bind]
    have hq : ProbOracleComp.runWith oracle
        (List.take (cskCap κ) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.constrain, f κ)) st =
        (oracle (CPRFOp.constrain, f κ) st).map fun p => (List.take (cskCap κ) p.1, p.2) := by
      simp only [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.query,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_map, PMF.monad_map_eq_map]
      rfl
    rw [hq, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨dk0, st1⟩ _ => ?_
    dsimp only [Function.comp_def]
    rw [runWith_bind_cprf_ppt, ProbOracleComp.runWith_run_interpret, PMF.map_bind, PMF.bind_map]
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.map, Function.comp_def]
  · simp [hj, ProbOracleComp.runWith_pure]

end StepC1

end Papers.arxiv_2608_03174
