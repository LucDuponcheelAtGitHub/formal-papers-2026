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

public import Papers.arxiv_2608_03174.EnvHybrids
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 3 PRC Reduction Adversary and Oracle-PPT Certificate

Defines the single-key PRC pseudorandomness reduction `hop3PRCAdv` (and its open stateful handler
`prcStepHandler`) for Hop 3 (`Env₂ → Env₃`) of Lemma 17 (`main.tex:862–909`), together with its
uniform strict oracle-PPT certificate `isOraclePPT_hop3PRCAdv`.

## Main definitions

* `Papers.arxiv_2608_03174.KeyCache`, `Step23State`: unauthorized-attribute cache and target slot.
* `Papers.arxiv_2608_03174.prcStepHandler`: open stateful generation handler forwarding the
  `split`-th distinct unauthorized attribute to the external PRC pseudorandomness oracle.
* `Papers.arxiv_2608_03174.hop3PRCAdv`: PRC pseudorandomness distinguisher averaging over
  `split < Q κ`.

## Main results

* `Papers.arxiv_2608_03174.isOraclePPT_hop3PRCAdv`: `hop3PRCAdv` is uniform strict oracle-PPT.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section Hop3PPT

variable {Sym α : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool} {encA : α ↪ List Bool}

private theorem isOraclePPT_bind_pair {Op α β γ : Type} [DecidableEq Op]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {first : α → WordOracleComp Op β} {second : α × β → WordOracleComp Op γ}
    (h1 : IsOraclePPTOn encA encB first) (h2 : IsOraclePPTOn (encPair encA encB) encC second) :
    IsOraclePPTOn encA encC (fun a => do let b ← first a; second (a, b)) :=
  h1.bind_with (second := fun a b => second (a, b)) h2

/-- Cache of distinct unauthorized attributes mapped to `none` (uniform codewords) or `some sk`
(sampled secret PRC key). -/
abbrev KeyCache : Type := List (List Bool × Option (List Bool))

/-- State of the open Hop 3 handler: `(cache, targetAttr)` paired with the `(out, x)` log. -/
abbrev Step23State (Sym : Type) : Type :=
  (KeyCache × Option (List Bool)) × List (List Sym × List Bool)

private abbrev Hop3Caller : Type := (((ℕ × List Bool) × ℕ) × List Bool) × List Bool
private abbrev Hop3Arg0 (Sym : Type) : Type :=
  Hop3Caller × (Unit × List Bool) × Step23State Sym
private abbrev Hop3Arg1 (Sym : Type) : Type := Hop3Arg0 Sym × List Sym

/-- Open stateful handler for Hop 3: answers the `split`-th distinct unauthorized attribute (and
all repetitions of it, tracked in `target : Option (List Bool)`) by querying the external `Unit`
PRC pseudorandomness oracle. -/
@[expose] noncomputable def prcStepHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (split : ℕ) (req : Unit × List Bool) :
    StateT (Step23State Sym) (WordOracleComp Unit) (List Bool) := fun ((cache, target), log) => do
  let out' ← ProbOracleComp.sample (K.model.sample κ req.2)
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f x then do
    let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
    let c ← ProbOracleComp.sample (K.prc.encode κ s)
    let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
    return (encList encSym out, ((cache, target), (out, x) :: log))
  else if target.isSome && (target.getD [] == x) then do
    let c ← List.take (K.prc.codeLen κ) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
    let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
    return (encList encSym out, ((cache, target), (out, x) :: log))
  else
    match assocLookup cache x with
    | some none => do
      let c ← ProbOracleComp.sample (BitString.sampleList (K.prc.codeLen κ))
      let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
      return (encList encSym out, ((cache, target), (out, x) :: log))
    | some (some s) => do
      let c ← ProbOracleComp.sample (K.prc.encode κ s)
      let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
      return (encList encSym out, ((cache, target), (out, x) :: log))
    | none =>
      if decide (cache.length < split) then do
        let c ← ProbOracleComp.sample (BitString.sampleList (K.prc.codeLen κ))
        let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
        return (encList encSym out, (((x, none) :: cache, target), (out, x) :: log))
      else if cache.length == split then do
        let c ← List.take (K.prc.codeLen κ) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
        let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
        return (encList encSym out, (((x, none) :: cache, some x), (out, x) :: log))
      else do
        let s ← ProbOracleComp.sample (K.prc.genKey κ)
        let c ← ProbOracleComp.sample (K.prc.encode κ s)
        let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
        return (encList encSym out, (((x, some s) :: cache, target), (out, x) :: log))

/-- Single-key PRC pseudorandomness distinguisher averaging over `split < Q κ`. -/
@[expose] noncomputable def hop3PRCAdv (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) :
    OracleDistinguisher := fun κ _ => do
  let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q κ))
  if decide (split < Q κ) then do
    let msk ← ProbOracleComp.sample (K.cprf.gen κ)
    let dk ← ProbOracleComp.sample (K.cprf.constrain κ msk (f κ))
    let (outStar, (_, log)) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (prcStepHandler K κ msk (f κ) split)) (adv κ dk)).run (([], none), [])
    return post κ dk outStar log
  else
    return false

private abbrev encHop3Caller : Hop3Caller ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBits

private abbrev encHop3Cache : KeyCache ↪ List Bool :=
  encList (encPair encBits (encOption encBits))

private abbrev encHop3CT : (KeyCache × Option (List Bool)) ↪ List Bool :=
  encPair encHop3Cache (encOption encBits)

private abbrev encHop3State (encSym : Sym ↪ List Bool) : Step23State Sym ↪ List Bool :=
  encPair encHop3CT (encList (encPair (encList encSym) encBits))

private abbrev encHop3Arg0 (encSym : Sym ↪ List Bool) : Hop3Arg0 Sym ↪ List Bool :=
  encPair encHop3Caller (encPair (encPair encUnit encBits) (encHop3State encSym))

private abbrev encHop3Arg1 (encSym : Sym ↪ List Bool) : Hop3Arg1 Sym ↪ List Bool :=
  encPair (encHop3Arg0 encSym) (encList encSym)

private theorem isOraclePPT_prcStep_mkBranch (K : ConstructionComponents encSym)
    {cProg : Hop3Arg1 Sym → WordOracleComp Unit (List Bool)}
    {newCT : Hop3Arg1 Sym → KeyCache × Option (List Bool)}
    (hcProg : IsOraclePPTOn (encHop3Arg1 encSym) encBits cProg)
    (hnewCT : ComputableInPolyTime newCT (encHop3Arg1 encSym) encHop3CT) :
    IsOraclePPTOn (encHop3Arg1 encSym) (encPair encBits (encHop3State encSym))
      (fun p : Hop3Arg1 Sym => do
        let c ← cProg p
        let out ← ProbOracleComp.sample (K.model.run p.1.1.1.1.1.1 p.1.2.1.2 c)
        return (encList encSym out,
          (newCT p, (out, K.classifier.classify p.1.1.1.1.1.1 p.2) :: p.1.2.2.2))) := by
  let inp1 := encHop3Arg1 encSym
  let inp2 := encPair inp1 encBits
  let inp3 := encPair inp2 (encList encSym)
  have hκ1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.1.1.1.1.1) inp1 encUnary := by
    dsimp only [inp1]; polytime
  have hπ1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.2.1.2) inp1 encBits := by
    dsimp only [inp1]; polytime
  have hlog1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.2.2.2)
      inp1 (encList (encPair (encList encSym) encBits)) := by
    dsimp only [inp1]; polytime
  have hcls1 : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym => K.classifier.classify p.1.1.1.1.1.1 p.2) inp1 encBits :=
    K.classifier.classify_polyTime.comp
      (hκ1.prod (ComputableInPolyTime.snd (encHop3Arg0 encSym) (encList encSym)))
  have h12 := ComputableInPolyTime.fst inp1 encBits
  have hrun2 : IsOraclePPTOn (Operation := Unit) inp2 (encList encSym)
      (fun p : Hop3Arg1 Sym × List Bool =>
        ProbOracleComp.sample (K.model.run p.1.1.1.1.1.1.1 p.1.1.2.1.2 p.2)) :=
    (K.model.run_ppt.preprocess ((hκ1.comp h12).prod
      ((hπ1.comp h12).prod (ComputableInPolyTime.snd inp1 encBits)))).isOraclePPTOn
  have h23 := ComputableInPolyTime.fst inp2 (encList encSym)
  have h13 : ComputableInPolyTime (fun p : (Hop3Arg1 Sym × List Bool) × List Sym => p.1.1)
      inp3 inp1 := h12.comp h23
  have hout3 := ComputableInPolyTime.snd inp2 (encList encSym)
  have hret3 : ComputableInPolyTime
      (fun p : (Hop3Arg1 Sym × List Bool) × List Sym =>
        (encList encSym p.2,
          (newCT p.1.1,
            (p.2, K.classifier.classify p.1.1.1.1.1.1.1.1 p.1.1.2) :: p.1.1.1.2.2.2)))
      inp3 (encPair encBits (encHop3State encSym)) :=
    hout3.encoding_comp.prod ((hnewCT.comp h13).prod
      (ComputableInPolyTime.cons' (hout3.prod (hcls1.comp h13)) (hlog1.comp h13)))
  have hstep2 : IsOraclePPTOn (Operation := Unit) inp2 (encPair encBits (encHop3State encSym))
      (fun p : Hop3Arg1 Sym × List Bool => do
        let out ← ProbOracleComp.sample (K.model.run p.1.1.1.1.1.1.1 p.1.1.2.1.2 p.2)
        return (encList encSym out,
          (newCT p.1, (out, K.classifier.classify p.1.1.1.1.1.1.1 p.1.2) :: p.1.1.2.2.2))) := by
    simpa only [bind_pure_comp] using hrun2.map_with
      (f := fun p out => (encList encSym out,
        (newCT p.1, (out, K.classifier.classify p.1.1.1.1.1.1.1 p.1.2) :: p.1.1.2.2.2))) hret3
  exact hcProg.bind_with hstep2

private theorem isOraclePPT_prcStep_missGt (K : ConstructionComponents encSym) :
    IsOraclePPTOn (Operation := Unit) (encHop3Arg1 encSym) (encPair encBits (encHop3State encSym))
      (fun p : Hop3Arg1 Sym => do
        let s ← ProbOracleComp.sample (K.prc.genKey p.1.1.1.1.1.1)
        let c ← ProbOracleComp.sample (K.prc.encode p.1.1.1.1.1.1 s)
        let out ← ProbOracleComp.sample (K.model.run p.1.1.1.1.1.1 p.1.2.1.2 c)
        return (encList encSym out,
          (((K.classifier.classify p.1.1.1.1.1.1 p.2, some s) :: p.1.2.2.1.1, p.1.2.2.1.2),
            (out, K.classifier.classify p.1.1.1.1.1.1 p.2) :: p.1.2.2.2))) := by
  let Core := ((ℕ × List Bool) × List Bool) × Step23State Sym
  let encCore : Core ↪ List Bool :=
    encPair (encPair (encPair encUnary encBits) encBits) (encHop3State encSym)
  have hcore : IsPPTOn encCore (encPair encBits (encHop3State encSym)) (fun q : Core => do
      let s ← K.prc.genKey q.1.1.1
      let c ← K.prc.encode q.1.1.1 s
      let out ← K.model.run q.1.1.1 q.1.1.2 c
      return (encList encSym out,
        (((q.1.2, some s) :: q.2.1.1, q.2.1.2), (out, q.1.2) :: q.2.2))) := by
    have hgen : IsPPTOn encCore encBits (fun q : Core => K.prc.genKey q.1.1.1) :=
      K.prc.isPPTOn_genKey.preprocess
        (show ComputableInPolyTime (fun q : Core => q.1.1.1) encCore encUnary by
          dsimp only [encCore]; polytime)
    have henc : IsPPTOn (encPair encCore encBits) encBits
        (fun q : Core × List Bool => K.prc.encode q.1.1.1.1 q.2) :=
      K.prc.encode_ppt.preprocess
        (show ComputableInPolyTime (fun q : Core × List Bool => (q.1.1.1.1, q.2))
            (encPair encCore encBits) (encPair encUnary encBits) by
          dsimp only [encCore]; polytime)
    have hrun : IsPPTOn (encPair (encPair encCore encBits) encBits) (encList encSym)
        (fun q : (Core × List Bool) × List Bool => K.model.run q.1.1.1.1.1 q.1.1.1.1.2 q.2) :=
      K.model.run_ppt.preprocess
        (show ComputableInPolyTime
            (fun q : (Core × List Bool) × List Bool => (q.1.1.1.1.1, (q.1.1.1.1.2, q.2)))
            (encPair (encPair encCore encBits) encBits)
            (encPair encUnary (encPair encBits encBits)) by
          dsimp only [encCore]; polytime)
    let e3 := encPair (encPair (encPair encCore encBits) encBits) (encList encSym)
    have hout3 := ComputableInPolyTime.snd (encPair (encPair encCore encBits) encBits)
      (encList encSym)
    have hret : ComputableInPolyTime
        (fun q : ((Core × List Bool) × List Bool) × List Sym =>
          (encList encSym q.2,
            (((q.1.1.1.1.2, some q.1.1.2) :: q.1.1.1.2.1.1, q.1.1.1.2.1.2),
              (q.2, q.1.1.1.1.2) :: q.1.1.1.2.2)))
        e3 (encPair encBits (encHop3State encSym)) := by
      have hx3 : ComputableInPolyTime
          (fun q : ((Core × List Bool) × List Bool) × List Sym => q.1.1.1.1.2) e3 encBits := by
        dsimp only [e3, encCore]; polytime
      have hs3 : ComputableInPolyTime
          (fun q : ((Core × List Bool) × List Bool) × List Sym => q.1.1.2) e3 encBits := by
        dsimp only [e3, encCore]; polytime
      have hca3 : ComputableInPolyTime
          (fun q : ((Core × List Bool) × List Bool) × List Sym => q.1.1.1.2.1.1)
          e3 encHop3Cache := by dsimp only [e3, encCore]; polytime
      have htg3 : ComputableInPolyTime
          (fun q : ((Core × List Bool) × List Bool) × List Sym => q.1.1.1.2.1.2)
          e3 (encOption encBits) := by dsimp only [e3, encCore]; polytime
      have hlg3 : ComputableInPolyTime
          (fun q : ((Core × List Bool) × List Bool) × List Sym => q.1.1.1.2.2)
          e3 (encList (encPair (encList encSym) encBits)) := by dsimp only [e3, encCore]; polytime
      exact hout3.encoding_comp.prod
        (((ComputableInPolyTime.cons'
          (hx3.prod ((ComputableInPolyTime.optionSome encBits).comp hs3)) hca3).prod htg3).prod
          (ComputableInPolyTime.cons' (hout3.prod hx3) hlg3))
    have hstep : IsPPTOn (encPair (encPair encCore encBits) encBits)
        (encPair encBits (encHop3State encSym))
        (fun q : (Core × List Bool) × List Bool => do
          let out ← K.model.run q.1.1.1.1.1 q.1.1.1.1.2 q.2
          return (encList encSym out,
            (((q.1.1.1.2, some q.1.2) :: q.1.1.2.1.1, q.1.1.2.1.2),
              (out, q.1.1.1.2) :: q.1.1.2.2))) := by
      simpa only [bind_pure_comp] using hrun.map_with
        (f := fun q out => (encList encSym out,
          (((q.1.1.1.2, some q.1.2) :: q.1.1.2.1.1, q.1.1.2.1.2),
            (out, q.1.1.1.2) :: q.1.1.2.2))) hret
    exact hgen.bind_with (henc.bind_with hstep)
  have hprep : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym =>
        (((p.1.1.1.1.1.1, p.1.2.1.2), K.classifier.classify p.1.1.1.1.1.1 p.2), p.1.2.2))
      (encHop3Arg1 encSym) encCore := by
    have hκ : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.1.1.1.1.1)
        (encHop3Arg1 encSym) encUnary := by polytime
    have hcls := K.classifier.classify_polyTime.comp
      (hκ.prod (ComputableInPolyTime.snd (encHop3Arg0 encSym) (encList encSym)))
    exact ((hκ.prod (by polytime)).prod hcls).prod (by polytime)
  refine (hcore.preprocess hprep).isOraclePPTOn.congr fun p State oracle s => ?_
  simp only [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_bind,
    OracleComp.interpret_pure]

private theorem isOraclePPT_prcStepHandler (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) :
    IsOraclePPTOn (encHandlerCall encHop3Caller encUnit (encHop3State encSym))
      (encPair encBits (encHop3State encSym))
      (fun ⟨caller, req, st⟩ =>
        prcStepHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2 req st) := by
  let inp0 := encHop3Arg0 encSym
  let inp1 := encHop3Arg1 encSym
  have hκ0 : ComputableInPolyTime (fun p : Hop3Arg0 Sym => p.1.1.1.1.1) inp0 encUnary := by
    dsimp only [inp0]; polytime
  have hπ0 : ComputableInPolyTime (fun p : Hop3Arg0 Sym => p.2.1.2) inp0 encBits := by
    dsimp only [inp0]; polytime
  have hsample : IsOraclePPTOn (Operation := Unit) inp0 (encList encSym)
      (fun p : Hop3Arg0 Sym => ProbOracleComp.sample (K.model.sample p.1.1.1.1.1 p.2.1.2)) :=
    (K.model.isPPTOn_sample.preprocess (hκ0.prod hπ0)).isOraclePPTOn
  have hκ1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.1.1.1.1.1) inp1 encUnary := by
    dsimp only [inp1]; polytime
  have hsplit1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.1.1.1.2) inp1 encUnary := by
    dsimp only [inp1]; polytime
  have hmsk1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.1.1.2) inp1 encBits := by
    dsimp only [inp1]; polytime
  have hcache1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.2.2.1.1) inp1 encHop3Cache := by
    dsimp only [inp1]; polytime
  have htgt1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.2.2.1.2)
      inp1 (encOption encBits) := by
    dsimp only [inp1]; polytime
  have hcls1 : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym => K.classifier.classify p.1.1.1.1.1.1 p.2) inp1 encBits :=
    K.classifier.classify_polyTime.comp (hκ1.prod (ComputableInPolyTime.snd inp0 (encList encSym)))
  have hcodeLen1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => K.prc.codeLen p.1.1.1.1.1.1)
      inp1 encUnary := K.prc.codeLen_polyTime.comp hκ1
  have hpol1 : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym => K.cprf.evalPolicy p.1.1.1.1.1.1 (f p.1.1.1.1.1.1)
        (K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool :=
    K.cprf.evalPolicy_polyTime.comp (hκ1.prod ((hf_pt.comp hκ1).prod hcls1))
  have htgtEq1 : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym => p.1.2.2.1.2.isSome &&
        (p.1.2.2.1.2.getD [] == K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool := by
    have hsome := ComputableInPolyTime.optionIsSome htgt1
    have hget := ComputableInPolyTime.optionGetDWithInput htgt1
      (ComputableInPolyTime.const (encIn := inp1) (encOut := encBits) [])
    have hdec := ComputableInPolyTime.decide_eq' hget hcls1
    have hbeq : ComputableInPolyTime
        (fun p : Hop3Arg1 Sym => p.1.2.2.1.2.getD [] == K.classifier.classify p.1.1.1.1.1.1 p.2)
        inp1 encBool := by
      convert hdec using 1
      funext p
      exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq])
    exact ComputableInPolyTime.bool_and.comp (hsome.prod hbeq)
  have hlook1 : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym => assocLookup p.1.2.2.1.1 (K.classifier.classify p.1.1.1.1.1.1 p.2))
      inp1 (encOption (encOption encBits)) :=
    computableInPolyTime_assocLookup hcache1 hcls1
  have hlookSome1 := ComputableInPolyTime.optionIsSome hlook1
  have hlookInner1 := ComputableInPolyTime.optionGetDWithInput hlook1
    (ComputableInPolyTime.const (encIn := inp1) (encOut := encOption encBits) none)
  have hlookInnerSome1 := ComputableInPolyTime.optionIsSome hlookInner1
  have hcacheLen1 : ComputableInPolyTime (fun p : Hop3Arg1 Sym => p.1.2.2.1.1.length)
      inp1 encUnary :=
    (ComputableInPolyTime.length_list (encPair encBits (encOption encBits))).comp hcache1
  have hlt1 : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym => decide (p.1.2.2.1.1.length < p.1.1.1.1.2)) inp1 encBool :=
    ComputableInPolyTime.unary_lt.comp (hcacheLen1.prod hsplit1)
  have heq1 : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym => p.1.2.2.1.1.length == p.1.1.1.1.2) inp1 encBool :=
    ComputableInPolyTime.unary_beq hcacheLen1 hsplit1
  have hctSame : ComputableInPolyTime (fun p : Hop3Arg1 Sym => (p.1.2.2.1.1, p.1.2.2.1.2))
      inp1 encHop3CT := hcache1.prod htgt1
  have hctPushNone : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym =>
        ((K.classifier.classify p.1.1.1.1.1.1 p.2, (none : Option (List Bool))) ::
          p.1.2.2.1.1, p.1.2.2.1.2)) inp1 encHop3CT :=
    (ComputableInPolyTime.cons'
      (hcls1.prod (ComputableInPolyTime.const (encIn := inp1) (encOut := encOption encBits) none))
      hcache1).prod htgt1
  have hctPushTarget : ComputableInPolyTime
      (fun p : Hop3Arg1 Sym =>
        ((K.classifier.classify p.1.1.1.1.1.1 p.2, (none : Option (List Bool))) ::
          p.1.2.2.1.1, some (K.classifier.classify p.1.1.1.1.1.1 p.2))) inp1 encHop3CT :=
    (ComputableInPolyTime.cons'
      (hcls1.prod (ComputableInPolyTime.const (encIn := inp1) (encOut := encOption encBits) none))
      hcache1).prod ((ComputableInPolyTime.optionSome encBits).comp hcls1)
  have hcUnif : IsOraclePPTOn (Operation := Unit) inp1 encBits
      (fun p : Hop3Arg1 Sym =>
        ProbOracleComp.sample (BitString.sampleList (K.prc.codeLen p.1.1.1.1.1.1))) :=
    (isPPTOn_sampleList.preprocess hcodeLen1).isOraclePPTOn
  have hcQuery : IsOraclePPTOn inp1 encBits (fun p : Hop3Arg1 Sym =>
      List.take (K.prc.codeLen p.1.1.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const (encIn := inp1) (encOut := encBits) [])
      hcodeLen1
  have hsAuth : ComputableInPolyTime (fun p : Hop3Arg1 Sym => K.prc.gen p.1.1.1.1.1.1
      (K.prg (K.cprf.eval p.1.1.1.1.1.1 p.1.1.1.2 (K.classifier.classify p.1.1.1.1.1.1 p.2))))
      inp1 encBits :=
    K.prc.gen_polyTime.comp (hκ1.prod
      (K.prg_polyTime.comp (K.cprf.eval_polyTime.comp (hκ1.prod (hmsk1.prod hcls1)))))
  have hsHitSome := ComputableInPolyTime.optionGetDWithInput hlookInner1
    (ComputableInPolyTime.const (encIn := inp1) (encOut := encBits) [])
  have hbrAuth := isOraclePPT_prcStep_mkBranch K
    (K.prc.encode_ppt.preprocess (hκ1.prod hsAuth)).isOraclePPTOn hctSame
  have hbrTgt := isOraclePPT_prcStep_mkBranch K hcQuery hctSame
  have hbrHitNone := isOraclePPT_prcStep_mkBranch K hcUnif hctSame
  have hbrHitSome := isOraclePPT_prcStep_mkBranch K
    (K.prc.encode_ppt.preprocess (hκ1.prod hsHitSome)).isOraclePPTOn hctSame
  have hbrMissLt := isOraclePPT_prcStep_mkBranch K hcUnif hctPushNone
  have hbrMissEq := isOraclePPT_prcStep_mkBranch K hcQuery hctPushTarget
  have hbrMissGt := isOraclePPT_prcStep_missGt K
  have hbrMiss := IsOraclePPTOn.cond hlt1 hbrMissLt (IsOraclePPTOn.cond heq1 hbrMissEq hbrMissGt)
  have hbrHit := IsOraclePPTOn.cond hlookInnerSome1 hbrHitSome hbrHitNone
  have hstep1 := IsOraclePPTOn.cond hpol1 hbrAuth
    (IsOraclePPTOn.cond htgtEq1 hbrTgt (IsOraclePPTOn.cond hlookSome1 hbrHit hbrMiss))
  refine (isOraclePPT_bind_pair hsample hstep1).congr fun ⟨caller, ⟨⟨⟩, π⟩, ⟨⟨cache, target⟩, log⟩⟩
      State oracle s => ?_
  unfold prcStepHandler
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out', s1⟩ _ => ?_
  by_cases hpol : K.cprf.evalPolicy caller.1.1.1.1 (f caller.1.1.1.1)
      (K.classifier.classify caller.1.1.1.1 out') = true
  · simp [hpol]
  · simp only [hpol, Bool.false_eq_true, ite_false]
    by_cases htgt : (target.isSome && (target.getD [] ==
        K.classifier.classify caller.1.1.1.1 out')) = true
    · simp [htgt]
    · simp only [htgt, Bool.false_eq_true, ite_false]
      cases assocLookup cache (K.classifier.classify caller.1.1.1.1 out') with
      | none => simp
      | some opt => cases opt <;> simp

/-- `hop3PRCAdv` is uniform strict oracle-PPT. -/
theorem isOraclePPT_hop3PRCAdv (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit α} (hadv : IsOraclePPT encA adv)
    {post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) encBool) :
    IsOraclePPT encBool (hop3PRCAdv K f Q adv post) := by
  obtain ⟨outCap, houtCap_pt, houtCap_le⟩ := exists_modelRun_outCap K
  let enc0 := encPair encUnary encBits
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encBits
  let encState := encHop3State encSym
  have hsplit : IsOraclePPTOn (Operation := Unit) enc0 encUnary
      (fun p : ℕ × List Bool => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q p.1))) :=
    (isPPTOn_sampleDyadicIndex
      (hQ_pt.comp (ComputableInPolyTime.fst encUnary encBits))).isOraclePPTOn
  have hκ1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.1) enc1 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst enc0 encUnary)
  have hcond1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < Q p.1.1)) enc1 encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd enc0 encUnary).prod
      (hQ_pt.comp hκ1))
  have hmsk : IsOraclePPTOn (Operation := Unit) enc1 encBits
      (fun p : (ℕ × List Bool) × ℕ => ProbOracleComp.sample (K.cprf.gen p.1.1)) :=
    (K.cprf.gen_ppt.preprocess hκ1).isOraclePPTOn
  have hκ2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ℕ) × List Bool => p.1.1.1)
      (encPair enc1 encBits) encUnary := hκ1.comp (ComputableInPolyTime.fst enc1 encBits)
  have hdk : IsOraclePPTOn (Operation := Unit) (encPair enc1 encBits) encBits
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
        ProbOracleComp.sample (K.cprf.constrain p.1.1.1 p.2 (f p.1.1.1))) :=
    (K.cprf.constrain_ppt.preprocess
      (hκ2.prod ((ComputableInPolyTime.snd enc1 encBits).prod (hf_pt.comp hκ2)))).isOraclePPTOn
  let resFn : Hop3Caller → List Bool → ℕ := fun caller π =>
    16 * outCap caller.1.1.1.1 π + 32 * K.classifier.attrLen caller.1.1.1.1 +
      16 * K.prc.keyLen caller.1.1.1.1 + 64
  have hres_pt : ComputableInPolyTime (fun p : Hop3Caller × List Bool => resFn p.1 p.2)
      (encPair encHop3Caller encBits) encUnary := by
    have hκ : ComputableInPolyTime (fun p : Hop3Caller × List Bool => p.1.1.1.1.1)
        (encPair encHop3Caller encBits) encUnary := by polytime
    have hcap := houtCap_pt.comp (hκ.prod (ComputableInPolyTime.snd encHop3Caller encBits))
    have hattr := K.classifier.attrLen_polyTime.comp hκ
    have hkey := K.prc.keyLen_polyTime.comp hκ
    dsimp only [resFn]; polytime
  have hrun : IsOraclePPTOn encHop3Caller (encPair encA encState) (fun caller : Hop3Caller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (prcStepHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2))
        (adv caller.1.1.1.1 caller.2)).run (([], none), [])) := by
    refine hadv.run_interpret_preprocess_open (operationEncoding := encUnit)
      (stateEncoding := encState)
      (prepare := fun caller : Hop3Caller => (caller.1.1.1.1, caller.2))
      (initial := fun _ => (([], none), []))
      (resources := resFn) (invariant := fun _ _ => True)
      (by polytime)
      (isOraclePPT_prcStepHandler K hf_pt)
      (ComputableInPolyTime.const (encIn := encHop3Caller) (encOut := encState) (([], none), []))
      (fun _ => trivial) hres_pt ?_
    rintro caller ⟨⟨⟩, π⟩ ⟨⟨cache, target⟩, log⟩ _ ⟨reply, st'⟩ hmem
    have hgrow : ∀ (out : List Sym) (x : List Bool) (cache' : KeyCache)
        (target' : Option (List Bool)),
        (encList encSym out).length ≤ outCap caller.1.1.1.1 π →
        x.length = K.classifier.attrLen caller.1.1.1.1 →
        (encHop3Cache cache').length ≤ (encHop3Cache cache).length +
          (4 * x.length + 2 * K.prc.keyLen caller.1.1.1.1 + 10) →
        (encOption encBits target').length ≤ (encOption encBits target).length + (x.length + 2) →
        True ∧ (encList encSym out).length ≤ resFn caller π ∧
          (encState ((cache', target'), (out, x) :: log)).length ≤
            (encState ((cache, target), log)).length + resFn caller π := by
      intro out x cache' target' hout hx hc' ht'
      refine ⟨trivial, by dsimp only [resFn]; omega, ?_⟩
      dsimp only [encState, resFn] at hc' ⊢
      have hlog1 : (encList (encPair (encList encSym) encBits) ((out, x) :: log)).length ≤
          (encList (encPair (encList encSym) encBits) log).length +
            (4 * (encList encSym out).length + 2 * x.length + 6) := by enc_len
      simp only [length_encPair]; omega
    have hcons_opt : ∀ (x : List Bool) (opt : Option (List Bool)),
        (∀ s, opt = some s → s.length = K.prc.keyLen caller.1.1.1.1) →
        (encHop3Cache ((x, opt) :: cache)).length ≤
          (encHop3Cache cache).length + (4 * x.length + 2 * K.prc.keyLen caller.1.1.1.1 + 10) := by
      intro x opt hopt
      dsimp only [encHop3Cache]
      cases opt with
      | none =>
        have h0 : (encList (encPair encBits (encOption encBits))
            ((x, (none : Option (List Bool))) :: cache)).length ≤
            (encList (encPair encBits (encOption encBits)) cache).length + (4 * x.length + 8) := by
          enc_len
        omega
      | some s =>
        have hs := hopt s rfl
        have h0 : (encList (encPair encBits (encOption encBits)) ((x, some s) :: cache)).length ≤
            (encList (encPair encBits (encOption encBits)) cache).length +
              (4 * x.length + 2 * s.length + 10) := by enc_len
        omega
    have hopt_some : ∀ (x : List Bool),
        (encOption encBits (some x)).length ≤
          (encOption encBits target).length + (x.length + 2) := by
      intro x
      have h0 : (encOption encBits (some x)).length ≤ x.length + 2 := by enc_len
      omega
    have hsample_out : ∀ {c : List Bool} {out : List Sym},
        c.length ≤ K.prc.codeLen caller.1.1.1.1 →
        out ∈ OracleComp.supportWith (fun _ => Set.univ)
          (ProbOracleComp.sample (spec := fun _ : Unit × List Bool => List Bool)
            (K.model.run caller.1.1.1.1 π c)) →
        (encList encSym out).length ≤ outCap caller.1.1.1.1 π := by
      intro c out hc hout
      exact houtCap_le _ _ c hc out (by simpa [ProbComp.support_eval] using hout)
    unfold prcStepHandler at hmem
    supp_cases hmem with ⟨out', -, hmem1⟩
    have hxlen : (K.classifier.classify caller.1.1.1.1 out').length =
        K.classifier.attrLen caller.1.1.1.1 := K.classifier.classify_length _ _
    rcases hmem1 with ⟨_, c, hc, out, hout, rfl, rfl⟩ | ⟨_, hmem2⟩
    · have hc' := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
      exact hgrow out _ cache target (hsample_out (le_of_eq hc') hout) hxlen (by omega) (by omega)
    · rcases hmem2 with ⟨_, c, ⟨a, -, rfl⟩, out, hout, rfl, rfl⟩ | ⟨_, hmem3⟩
      · exact hgrow out _ cache target (hsample_out (List.length_take_le _ _) hout)
          hxlen (by omega) (by omega)
      · cases hlook : assocLookup cache (K.classifier.classify caller.1.1.1.1 out') with
        | some opt =>
          simp only [hlook] at hmem3
          cases opt with
          | none =>
            supp_cases hmem3 with ⟨c, hc, out, hout, rfl, rfl⟩
            have hc' : c.length = K.prc.codeLen caller.1.1.1.1 :=
              BitString.length_of_mem_support_uniformList
                (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hc)
            exact hgrow out _ cache target (hsample_out (le_of_eq hc') hout)
              hxlen (by omega) (by omega)
          | some s =>
            supp_cases hmem3 with ⟨c, hc, out, hout, rfl, rfl⟩
            have hc' := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
            exact hgrow out _ cache target (hsample_out (le_of_eq hc') hout)
              hxlen (by omega) (by omega)
        | none =>
          simp only [hlook] at hmem3
          supp_cases hmem3 with ⟨_, c, hc, out, hout, rfl, rfl⟩ | ⟨_, hmem4⟩
          · have hc' : c.length = K.prc.codeLen caller.1.1.1.1 :=
              BitString.length_of_mem_support_uniformList
                (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hc)
            exact hgrow out _ _ target (hsample_out (le_of_eq hc') hout)
              hxlen (hcons_opt _ none (by simp)) (by omega)
          · rcases hmem4 with ⟨_, c, ⟨a, -, rfl⟩, out, hout, rfl, rfl⟩ |
                ⟨_, s, hs, c, hc, out, hout, rfl, rfl⟩
            · exact hgrow out _ _ (some _) (hsample_out (List.length_take_le _ _) hout)
                hxlen (hcons_opt _ none (by simp)) (hopt_some _)
            · have hs_len : s.length = K.prc.keyLen caller.1.1.1.1 := by
                have hs' : s ∈ (ProbComp.eval (K.prc.genKey caller.1.1.1.1)).support := by
                  simpa [ProbComp.support_eval] using hs
                rw [SecretKeyPRC.eval_genKey, PMF.mem_support_map_iff] at hs'
                obtain ⟨r, hr, rfl⟩ := hs'
                exact K.prc.gen_length _ r (BitString.length_of_mem_support_uniformList hr)
              have hc' := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
              exact hgrow out _ _ target (hsample_out (le_of_eq hc') hout)
                hxlen (hcons_opt _ (some s) (fun _ h => by injection h with h'; exact h' ▸ hs_len))
                (by omega)
  have hfin : ComputableInPolyTime
      (fun p : Hop3Caller × α × Step23State Sym => post p.1.1.1.1.1 p.1.2 p.2.1 p.2.2.2)
      (encPair encHop3Caller (encPair encA encState)) encBool := by
    have hp1 := ComputableInPolyTime.fst encHop3Caller (encPair encA encState)
    have hp2 := ComputableInPolyTime.snd encHop3Caller (encPair encA encState)
    have hκf : ComputableInPolyTime (fun p : Hop3Caller × α × Step23State Sym => p.1.1.1.1.1)
        (encPair encHop3Caller (encPair encA encState)) encUnary := by polytime
    have hdkf := (ComputableInPolyTime.snd enc2 encBits).comp hp1
    have houtf := (ComputableInPolyTime.fst encA encState).comp hp2
    have hlogf := (ComputableInPolyTime.snd encHop3CT
      (encList (encPair (encList encSym) encBits))).comp
      ((ComputableInPolyTime.snd encA encState).comp hp2)
    exact hpost.comp (((hκf.prod hdkf).prod houtf).prod hlogf)
  have hrunPost : IsOraclePPTOn (encPair (encPair enc1 encBits) encBits) encBool
      (fun caller : Hop3Caller => do
        let (outStar, (_, log)) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (prcStepHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2))
          (adv caller.1.1.1.1 caller.2)).run (([], none), [])
        return post caller.1.1.1.1 caller.2 outStar log) := by
    simpa only [bind_pure_comp] using hrun.map_with
      (f := fun caller r => post caller.1.1.1.1 caller.2 r.1 r.2.2) hfin
  have hbranchTrue := isOraclePPT_bind_pair hmsk (isOraclePPT_bind_pair hdk hrunPost)
  have hstep1 := IsOraclePPTOn.cond hcond1 hbranchTrue
    (ComputableInPolyTime.const (encIn := enc1) (encOut := encBool) false).isPPTOn.isOraclePPTOn
  refine ((isOraclePPT_bind_pair hsplit hstep1).congr fun p State oracle s => ?_).isOraclePPT
  unfold hop3PRCAdv
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨split, s1⟩ _ => ?_
  by_cases hlt : decide (split < Q p.1) = true
  · simp [hlt]
  · simp [hlt, ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_pure]

private lemma interpret_sample_unit {γ : Type}
    (ext : Unit × List Bool → StateT Unit PMF (List Bool)) (p : ProbComp γ) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) ext)
      (ProbOracleComp.sample p)).run () = (ProbComp.eval p).map (·, ()) := by
  rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
  have hread := OracleComp.run_interpret_stateless (m := PMF) (oracle := ProbComp.unifOracle) p ()
  have hlift : (fun q => OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) ext)
      (OracleComp.query (Sum.inl q))) =
      (fun q s => (fun a => (a, s)) <$> ProbComp.unifOracle q) := by
    funext q s
    simp only [OracleComp.interpret_query, OracleComp.sumHandler, StateT.lift,
      PMF.monad_map_eq_map, PMF.map, PMF.monad_bind_eq_bind]
    rfl
  rw [hlift]
  simpa only [ProbComp.eval, OracleComp.evalWith_eq_interpret, PMF.monad_map_eq_map] using hread

/-- Evaluate `prcStepHandler` against any stateless codeword source `cw : ProbComp (List Bool)`
whose outputs all have length `K.prc.codeLen κ`. -/
theorem runWith_prcStepHandler_stateless (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (split : ℕ) {cw : ProbComp (List Bool)}
    (hcw_len : ∀ c ∈ (ProbComp.eval cw).support, c.length = K.prc.codeLen κ)
    (π : List Bool) (st : Step23State Sym) :
    (ProbOracleComp.runWith
      (fun _ () => (ProbComp.eval cw).map (·, ()))
      (prcStepHandler K κ msk f split ((), π) st) ()).map Prod.fst =
    ProbComp.eval (do
      let out' ← K.model.sample κ π
      let x := K.classifier.classify κ out'
      if K.cprf.evalPolicy κ f x then do
        let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
        let c ← K.prc.encode κ s
        let out ← K.model.run κ π c
        return (encList encSym out, (st.1, (out, x) :: st.2))
      else if st.1.2.isSome && (st.1.2.getD [] == x) then do
        let c ← cw
        let out ← K.model.run κ π c
        return (encList encSym out, (st.1, (out, x) :: st.2))
      else
        match assocLookup st.1.1 x with
        | some none => do
          let c ← BitString.sampleList (K.prc.codeLen κ)
          let out ← K.model.run κ π c
          return (encList encSym out, (st.1, (out, x) :: st.2))
        | some (some s) => do
          let c ← K.prc.encode κ s
          let out ← K.model.run κ π c
          return (encList encSym out, (st.1, (out, x) :: st.2))
        | none =>
          if decide (st.1.1.length < split) then do
            let c ← BitString.sampleList (K.prc.codeLen κ)
            let out ← K.model.run κ π c
            return (encList encSym out, (((x, none) :: st.1.1, st.1.2), (out, x) :: st.2))
          else if st.1.1.length == split then do
            let c ← cw
            let out ← K.model.run κ π c
            return (encList encSym out, (((x, none) :: st.1.1, some x), (out, x) :: st.2))
          else do
            let s ← K.prc.genKey κ
            let c ← K.prc.encode κ s
            let out ← K.model.run κ π c
            return (encList encSym out, (((x, some s) :: st.1.1, st.1.2), (out, x) :: st.2))) := by
  let ext : Unit × List Bool → StateT Unit PMF (List Bool) :=
    fun _ () => (ProbComp.eval cw).map (·, ())
  have hbind_sample : ∀ {γ δ : Type} (p : ProbComp γ) (k : γ → WordOracleComp Unit δ),
      (ProbOracleComp.runWith ext (ProbOracleComp.sample p >>= k) ()).map Prod.fst =
        (ProbComp.eval p).bind fun a => (ProbOracleComp.runWith ext (k a) ()).map Prod.fst := by
    intro γ δ p k
    rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      interpret_sample_unit, PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind]
    simp only [Function.comp_def, ← ProbOracleComp.runWith_eq_run_interpret]
  have hbind_query : ∀ {δ : Type} (k : List Bool → WordOracleComp Unit δ),
      (ProbOracleComp.runWith ext
        ((List.take (K.prc.codeLen κ) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) >>= k)
        ()).map Prod.fst =
        (ProbComp.eval cw).bind fun c => (ProbOracleComp.runWith ext (k c) ()).map Prod.fst := by
    intro δ k
    simp only [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query,
      OracleComp.sumHandler, StateT.run_bind, StateT.run_map, PMF.monad_bind_eq_bind,
      PMF.monad_map_eq_map, PMF.bind_map, PMF.map_bind, Function.comp_def]
    change ((ProbComp.eval cw).map (·, ())).bind _ = _
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
    have htake : List.take (K.prc.codeLen κ) c = c :=
      List.take_of_length_le (le_of_eq (hcw_len c hc))
    simp only [Function.comp_def, htake]
  have hpure : ∀ {δ : Type} (d : δ),
      (ProbOracleComp.runWith ext (pure d : WordOracleComp Unit δ) ()).map Prod.fst =
        PMF.pure d := by
    intro δ d
    simp [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure, StateT.run_pure]
  have hfinish_sample : ∀ (src : ProbComp (List Bool)) (x : List Bool)
      (ct' : KeyCache × Option (List Bool)) (log : List (List Sym × List Bool)),
      (ProbOracleComp.runWith ext (do
        let c ← ProbOracleComp.sample src
        let out ← ProbOracleComp.sample (K.model.run κ π c)
        return (encList encSym out, (ct', (out, x) :: log))) ()).map Prod.fst =
      ProbComp.eval (do
        let c ← src
        let out ← K.model.run κ π c
        return (encList encSym out, (ct', (out, x) :: log))) := by
    intro src x ct' log
    rw [hbind_sample]
    simp only [ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
    rw [hbind_sample]
    simp only [hpure, ProbComp.eval_pure]
  have hfinish_query : ∀ (x : List Bool) (ct' : KeyCache × Option (List Bool))
      (log : List (List Sym × List Bool)),
      (ProbOracleComp.runWith ext (do
        let c ← List.take (K.prc.codeLen κ) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
        let out ← ProbOracleComp.sample (K.model.run κ π c)
        return (encList encSym out, (ct', (out, x) :: log))) ()).map Prod.fst =
      ProbComp.eval (do
        let c ← cw
        let out ← K.model.run κ π c
        return (encList encSym out, (ct', (out, x) :: log))) := by
    intro x ct' log
    rw [hbind_query]
    simp only [ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
    rw [hbind_sample]
    simp only [hpure, ProbComp.eval_pure]
  rcases st with ⟨⟨cache, target⟩, log⟩
  unfold prcStepHandler
  rw [hbind_sample]
  simp only [ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true
  · simp only [hpol, ite_true]; exact hfinish_sample _ _ _ _
  · simp only [hpol, Bool.false_eq_true, ite_false]
    by_cases htgt : (target.isSome && (target.getD [] == K.classifier.classify κ out')) = true
    · simp only [htgt, ite_true]; exact hfinish_query _ _ _
    · simp only [htgt, Bool.false_eq_true, ite_false]
      cases assocLookup cache (K.classifier.classify κ out') with
      | some opt => cases opt <;> exact hfinish_sample _ _ _ _
      | none =>
        by_cases hlt : decide (cache.length < split) = true
        · simp only [hlt, ite_true]; exact hfinish_sample _ _ _ _
        · simp only [hlt, Bool.false_eq_true, ite_false]
          by_cases heq : (cache.length == split) = true
          · simp only [heq, ite_true]; exact hfinish_query _ _ _
          · simp only [heq, Bool.false_eq_true, ite_false]
            rw [hbind_sample]
            simp only [ProbComp.eval_bind]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
            simpa only [ProbComp.eval_bind] using hfinish_sample (K.prc.encode κ s) _ _ _

/-- Running `hop3PRCAdv` against any stateless codeword oracle `cw` pulls `sampleDyadicIndex`,
`msk`, and `dk` outside the stateful interaction with `prcStepHandler`. -/
theorem eval_hop3PRCAdv_stateless (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool)
    (κ : ℕ) (cw : ProbComp (List Bool)) :
    ProbComp.eval ((hop3PRCAdv K f Q adv post κ []).run fun _ => cw) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun i =>
        if i.val < Q κ then
          (K.cprf.gen κ).eval.bind fun msk =>
            (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
              (ProbOracleComp.runWith
                (fun q st => (ProbOracleComp.runWith
                  (fun _ () => (ProbComp.eval cw).map (·, ()))
                  (prcStepHandler K κ msk (f κ) i.val q st) ()).map Prod.fst)
                (adv κ dk) (([], none), [])).map fun p => post κ dk p.1 p.2.2
        else PMF.pure false := by
  have hrun_eq : ∀ {γ : Type} (prog : WordOracleComp Unit γ),
      ProbComp.eval (prog.run fun _ => cw) =
        (ProbOracleComp.runWith (fun _ () => (ProbComp.eval cw).map (·, ())) prog ()).map
          Prod.fst := by
    intro γ prog
    rw [ProbOracleComp.eval_run, ProbOracleComp.runWith_readOnly, PMF.map_comp,
      OracleComp.evalWith_eq_interpret]
    exact (PMF.map_id _).symm
  rw [hrun_eq]
  unfold hop3PRCAdv
  rw [ProbOracleComp.runWith_eq_run_interpret]
  simp only [OracleComp.interpret_bind, StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
    interpret_sample_unit, ProbComp.eval_sampleDyadicIndex, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ?_
  simp only [Function.comp_def]
  by_cases hi : i.val < Q κ
  · simp only [hi, decide_true, ite_true, OracleComp.interpret_bind, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, interpret_sample_unit, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_map, PMF.map_bind, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
    rw [← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_run_interpret,
      PMF.bind_map]
    have hdrop := ProbOracleComp.runWith_map_state
      (oracle := fun q state =>
        (ProbOracleComp.runWith (fun _ () => (ProbComp.eval cw).map (·, ()))
          ((prcStepHandler K κ msk (f κ) i.val q).run state.1) state.2).map
            fun ⟨⟨a, s'⟩, u'⟩ => (a, s', u'))
      (oracle' := fun q st => (ProbOracleComp.runWith
        (fun _ () => (ProbComp.eval cw).map (·, ()))
        (prcStepHandler K κ msk (f κ) i.val q st) ()).map Prod.fst)
      (represent := Prod.fst)
      (step := by rintro q ⟨st, ⟨⟩⟩; simp only [PMF.map_comp]; rfl)
      (program := adv κ dk) (s := ((([], none), []), ()))
    have hp := congrArg (fun μ => μ.map fun p => post κ dk p.1 p.2.2) hdrop
    simpa only [PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using hp
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false, OracleComp.interpret_pure,
      StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]

end Hop3PPT

end Papers.arxiv_2608_03174
