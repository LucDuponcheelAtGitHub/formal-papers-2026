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

public import Papers.arxiv_2608_03174.Watermarking
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Construction 1: Attribute-Based Watermarking from CPRF, PRG, PRC, and Randomness Recovery

Formalizes Section 3.1 (`sec:construction`, Construction 1, `main.tex:609–686`) of
Huang–Lee–Raffel–Tang (`arXiv:2608.03174v1`).

`ConstructionComponents` packages purely the syntactic algorithms and parameter-length
compatibility (leaving all cryptographic security properties as explicit hypotheses on each
theorem so each lemma states its exact minimal dependencies). `abWatermarkScheme` implements
Construction 1 and certifies strict uniform polynomial-time efficiency for all five algorithms.

This module also defines `unauthRobustGame` and `IsUnauthAdaptiveRobust` (recording generated
outputs whose generation attribute satisfies `f(x) = 0`, matching the informal specification at
`main.tex:546`), together with `NoAuthorizedFlip` relating literal `IsFullAdaptiveRobust`
(`main.tex:561–563`) to `IsUnauthAdaptiveRobust`.

## Main definitions

* `Papers.arxiv_2608_03174.ConstructionComponents`: syntactic ingredients (`Model`,
  `RandRecover`, `Classifier`, `PRG`, `CPRF`, `PRC`) and length compatibility.
* `Papers.arxiv_2608_03174.abWatermarkScheme`: Construction 1 (`main.tex:617–686`).
* `Papers.arxiv_2608_03174.ConstructionComponents.unauthRobustGame`,
  `ConstructionComponents.IsUnauthAdaptiveRobust`: unauthorized-generation adaptive robustness
  matching `main.tex:546`.
* `Papers.arxiv_2608_03174.ConstructionComponents.NoAuthorizedFlip`: condition that an
  adversary holding `dk_f` cannot perturb an authorized generation (`f(x) = 1`) into an
  unauthorized output (`f(Classifier(out*)) = 0`) within relative Hamming distance `< δ`.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Syntactic ingredients of Construction 1 (`main.tex:615–686`) together with parameter-length
compatibility. All cryptographic security properties are kept as explicit theorem hypotheses. -/
structure ConstructionComponents {Sym : Type} [DecidableEq Sym] (encSym : Sym ↪ List Bool) where
  /-- Underlying generative AI model `Model`. -/
  model : GenerativeModel encSym
  /-- Deterministic randomness recovery procedure `RandRecover`. -/
  randRecover : RandRecovery encSym
  /-- Deterministic output classifier `Classifier`. -/
  classifier : OutputClassifier encSym
  /-- Deterministic polynomial-time generator `PRG`. -/
  prg : List Bool → List Bool
  /-- Output length schedule of `PRG`. -/
  prgLen : ℕ → ℕ
  /-- `PRG` is computable in deterministic polynomial time. -/
  prg_polyTime : ComputableInPolyTime prg encBits encBits
  /-- `PRG` maps `m`-bit seeds to `prgLen m`-bit outputs. -/
  prg_length : ∀ seed, (prg seed).length = prgLen seed.length
  /-- Constrained pseudorandom function `CPRF`. -/
  cprf : ConstrainedPRF
  /-- Secret-key pseudorandom error-correcting code `PRC`. -/
  prc : SecretKeyPRC
  /-- Classifier output width matches CPRF input width (`n'(κ)`). -/
  attrLen_eq : ∀ κ, classifier.attrLen κ = cprf.inLen κ
  /-- PRG output width on CPRF outputs matches PRC key-generation randomness width. -/
  prgLen_eq : ∀ κ, prgLen (cprf.outLen κ) = prc.randLen κ
  /-- PRC codeword length matches model output / randomness-prefix length `n(κ)`. -/
  codeLen_eq : ∀ κ, prc.codeLen κ = model.outLen κ

namespace ConstructionComponents

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-- Generation step of Construction 1 (`main.tex:638–649`) returning both the watermarked output
`out` and the generation attribute `x = Classifier(out')`. -/
@[expose] noncomputable def generateWithAttr (K : ConstructionComponents encSym) (κ : ℕ)
    (msk prompt : List Bool) : ProbComp (List Sym × List Bool) := do
  let out' ← K.model.sample κ prompt
  let x := K.classifier.classify κ out'
  let r := K.cprf.eval κ msk x
  let s := K.prc.gen κ (K.prg r)
  let c ← K.prc.encode κ s
  let out ← K.model.run κ prompt c
  return (out, x)

theorem eval_generateWithAttr (K : ConstructionComponents encSym) (κ : ℕ)
    (msk prompt : List Bool) :
    ProbComp.eval (K.generateWithAttr κ msk prompt) =
      (ProbComp.eval (K.model.sample κ prompt)).bind fun out' =>
        let x := K.classifier.classify κ out'
        let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
        (ProbComp.eval (K.prc.encode κ s)).bind fun c =>
          (ProbComp.eval (K.model.run κ prompt c)).map fun out => (out, x) := by
  simp [generateWithAttr, pmf_norm, PMF.map, Function.comp_def]

/-- Generation algorithm `Generate(msk, π)` of Construction 1 (`main.tex:638–649`). -/
@[expose] noncomputable def generate (K : ConstructionComponents encSym) (κ : ℕ)
    (msk prompt : List Bool) : ProbComp (List Sym) :=
  Prod.fst <$> K.generateWithAttr κ msk prompt

theorem eval_generate (K : ConstructionComponents encSym) (κ : ℕ) (msk prompt : List Bool) :
    ProbComp.eval (K.generate κ msk prompt) =
      (ProbComp.eval (K.generateWithAttr κ msk prompt)).map Prod.fst := by
  change ProbComp.eval (Prod.fst <$> K.generateWithAttr κ msk prompt) = _
  simp [pmf_norm]

/-- Policy-scoped detection `Detect(dk, out)` of Construction 1 (`main.tex:655–666`). -/
@[expose] def detect (K : ConstructionComponents encSym) (κ : ℕ)
    (dk : List Bool) (out : List Sym) : Bool :=
  let x := K.classifier.classify κ out
  let r := K.cprf.ceval κ dk x
  let s := K.prc.gen κ (K.prg r)
  let c := K.randRecover.recover κ out
  K.prc.decode κ s c

theorem detect_eq_prc_decode (K : ConstructionComponents encSym) (κ : ℕ)
    (dk : List Bool) (out : List Sym) :
    K.detect κ dk out =
      K.prc.decode κ (K.prc.gen κ (K.prg (K.cprf.ceval κ dk (K.classifier.classify κ out))))
        (K.randRecover.recover κ out) := rfl

/-- Master detection `MasterDetect(msk, out)` of Construction 1 (`main.tex:669–681`). -/
@[expose] def masterDetect (K : ConstructionComponents encSym) (κ : ℕ)
    (msk : List Bool) (out : List Sym) : Bool :=
  let x := K.classifier.classify κ out
  let r := K.cprf.eval κ msk x
  let s := K.prc.gen κ (K.prg r)
  let c := K.randRecover.recover κ out
  K.prc.decode κ s c

theorem masterDetect_eq_prc_decode (K : ConstructionComponents encSym) (κ : ℕ)
    (msk : List Bool) (out : List Sym) :
    K.masterDetect κ msk out =
      K.prc.decode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk (K.classifier.classify κ out))))
        (K.randRecover.recover κ out) := rfl

theorem isPPTOn_generateWithAttr (K : ConstructionComponents encSym) :
    IsPPTOn (encPair encUnary (encPair encBits encBits)) (encPair (encList encSym) encBits)
      fun p => K.generateWithAttr p.1 p.2.1 p.2.2 := by
  let inp := encPair encUnary (encPair encBits encBits)
  have hsample : IsPPTOn inp (encList encSym)
      (fun p : ℕ × List Bool × List Bool => K.model.sample p.1 p.2.2) :=
    K.model.isPPTOn_sample.preprocess
      (show ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.1, p.2.2))
        inp (encPair encUnary encBits) by dsimp only [inp]; polytime)
  have hclass : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Sym => K.classifier.classify q.1.1 q.2)
      (encPair inp (encList encSym)) encBits :=
    K.classifier.classify_polyTime.comp
      (show ComputableInPolyTime (fun q : (ℕ × List Bool × List Bool) × List Sym => (q.1.1, q.2))
        (encPair inp (encList encSym)) (encPair encUnary (encList encSym)) by
        dsimp only [inp]; polytime)
  have heval : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Sym =>
        K.cprf.eval q.1.1 q.1.2.1 (K.classifier.classify q.1.1 q.2))
      (encPair inp (encList encSym)) encBits :=
    K.cprf.eval_polyTime.comp ((by dsimp only [inp]; polytime : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Sym => q.1.1) _ encUnary).prod
        ((by dsimp only [inp]; polytime : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List Bool) × List Sym => q.1.2.1) _ encBits).prod hclass))
  have hprg : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Sym =>
        K.prg (K.cprf.eval q.1.1 q.1.2.1 (K.classifier.classify q.1.1 q.2)))
      (encPair inp (encList encSym)) encBits :=
    K.prg_polyTime.comp heval
  have hgen : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Sym =>
        K.prc.gen q.1.1 (K.prg (K.cprf.eval q.1.1 q.1.2.1 (K.classifier.classify q.1.1 q.2))))
      (encPair inp (encList encSym)) encBits :=
    K.prc.gen_polyTime.comp ((by dsimp only [inp]; polytime : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Sym => q.1.1) _ encUnary).prod hprg)
  have henc : IsPPTOn (encPair inp (encList encSym)) encBits
      (fun q : (ℕ × List Bool × List Bool) × List Sym =>
        K.prc.encode q.1.1 (K.prc.gen q.1.1
          (K.prg (K.cprf.eval q.1.1 q.1.2.1 (K.classifier.classify q.1.1 q.2))))) :=
    K.prc.encode_ppt.preprocess ((by dsimp only [inp]; polytime : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Sym => q.1.1) _ encUnary).prod hgen)
  have hrun : IsPPTOn (encPair (encPair inp (encList encSym)) encBits) (encList encSym)
      (fun q : ((ℕ × List Bool × List Bool) × List Sym) × List Bool =>
        K.model.run q.1.1.1 q.1.1.2.2 q.2) :=
    K.model.run_ppt.preprocess
      (show ComputableInPolyTime
        (fun q : ((ℕ × List Bool × List Bool) × List Sym) × List Bool =>
          (q.1.1.1, q.1.1.2.2, q.2))
        (encPair (encPair inp (encList encSym)) encBits)
        (encPair encUnary (encPair encBits encBits)) by dsimp only [inp]; polytime)
  have hstep2 : IsPPTOn (encPair inp (encList encSym)) (encPair (encList encSym) encBits)
      (fun q : (ℕ × List Bool × List Bool) × List Sym => do
        let c ← K.prc.encode q.1.1 (K.prc.gen q.1.1
          (K.prg (K.cprf.eval q.1.1 q.1.2.1 (K.classifier.classify q.1.1 q.2))))
        let out ← K.model.run q.1.1 q.1.2.2 c
        return (out, K.classifier.classify q.1.1 q.2)) := by
    have hinner : IsPPTOn (encPair (encPair inp (encList encSym)) encBits)
        (encPair (encList encSym) encBits)
        (fun q : ((ℕ × List Bool × List Bool) × List Sym) × List Bool => do
          let out ← K.model.run q.1.1.1 q.1.1.2.2 q.2
          return (out, K.classifier.classify q.1.1.1 q.1.2)) := by
      have hcls2 : ComputableInPolyTime
          (fun q : ((ℕ × List Bool × List Bool) × List Sym) × List Bool =>
            K.classifier.classify q.1.1.1 q.1.2)
          (encPair (encPair inp (encList encSym)) encBits) encBits :=
        hclass.comp (show ComputableInPolyTime
          (fun q : ((ℕ × List Bool × List Bool) × List Sym) × List Bool => q.1)
          (encPair (encPair inp (encList encSym)) encBits) (encPair inp (encList encSym)) by
          dsimp only [inp]; polytime)
      let eRun := encPair (encPair inp (encList encSym)) encBits
      have hcls3 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool × List Bool) × List Sym) × List Bool) × List Sym =>
            K.classifier.classify p.1.1.1.1 p.1.1.2)
          (encPair eRun (encList encSym)) encBits :=
        hcls2.comp (ComputableInPolyTime.fst eRun (encList encSym))
      have hmap : IsPPTOn eRun (encPair (encList encSym) encBits)
          (fun q => (fun out => (out, K.classifier.classify q.1.1.1 q.1.2)) <$>
            K.model.run q.1.1.1 q.1.1.2.2 q.2) :=
        hrun.map_with (f := fun q out => (out, K.classifier.classify q.1.1.1 q.1.2))
          ((ComputableInPolyTime.snd eRun (encList encSym)).prod hcls3)
      simpa only [bind_pure_comp] using hmap
    exact henc.bind_with hinner
  exact hsample.bind_with hstep2

theorem isPPTOn_generate (K : ConstructionComponents encSym) :
    IsPPTOn (encPair encUnary (encPair encBits encBits)) (encList encSym)
      fun p => K.generate p.1 p.2.1 p.2.2 :=
  K.isPPTOn_generateWithAttr.map (by polytime)

theorem computableInPolyTime_detect (K : ConstructionComponents encSym) :
    ComputableInPolyTime (fun p => K.detect p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits (encList encSym))) encBool := by
  let inp := encPair encUnary (encPair encBits (encList encSym))
  have hcls : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym => K.classifier.classify p.1 p.2.2) inp encBits :=
    K.classifier.classify_polyTime.comp
      (show ComputableInPolyTime (fun p : ℕ × List Bool × List Sym => (p.1, p.2.2))
        inp (encPair encUnary (encList encSym)) by dsimp only [inp]; polytime)
  have hceval : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym =>
        K.cprf.ceval p.1 p.2.1 (K.classifier.classify p.1 p.2.2)) inp encBits :=
    K.cprf.ceval_polyTime.comp ((by dsimp only [inp]; polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym => p.1) inp encUnary).prod
        ((by dsimp only [inp]; polytime : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Sym => p.2.1) inp encBits).prod hcls))
  have hs : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym =>
        K.prc.gen p.1 (K.prg (K.cprf.ceval p.1 p.2.1 (K.classifier.classify p.1 p.2.2))))
      inp encBits :=
    K.prc.gen_polyTime.comp ((by dsimp only [inp]; polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym => p.1) inp encUnary).prod (K.prg_polyTime.comp hceval))
  have hrec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym => K.randRecover.recover p.1 p.2.2) inp encBits :=
    K.randRecover.recover_polyTime.comp
      (show ComputableInPolyTime (fun p : ℕ × List Bool × List Sym => (p.1, p.2.2))
        inp (encPair encUnary (encList encSym)) by dsimp only [inp]; polytime)
  exact K.prc.decode_polyTime.comp ((by dsimp only [inp]; polytime : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Sym => p.1) inp encUnary).prod (hs.prod hrec))

theorem computableInPolyTime_masterDetect (K : ConstructionComponents encSym) :
    ComputableInPolyTime (fun p => K.masterDetect p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits (encList encSym))) encBool := by
  let inp := encPair encUnary (encPair encBits (encList encSym))
  have hcls : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym => K.classifier.classify p.1 p.2.2) inp encBits :=
    K.classifier.classify_polyTime.comp
      (show ComputableInPolyTime (fun p : ℕ × List Bool × List Sym => (p.1, p.2.2))
        inp (encPair encUnary (encList encSym)) by dsimp only [inp]; polytime)
  have heval : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym =>
        K.cprf.eval p.1 p.2.1 (K.classifier.classify p.1 p.2.2)) inp encBits :=
    K.cprf.eval_polyTime.comp ((by dsimp only [inp]; polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym => p.1) inp encUnary).prod
        ((by dsimp only [inp]; polytime : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Sym => p.2.1) inp encBits).prod hcls))
  have hs : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym =>
        K.prc.gen p.1 (K.prg (K.cprf.eval p.1 p.2.1 (K.classifier.classify p.1 p.2.2))))
      inp encBits :=
    K.prc.gen_polyTime.comp ((by dsimp only [inp]; polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym => p.1) inp encUnary).prod (K.prg_polyTime.comp heval))
  have hrec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Sym => K.randRecover.recover p.1 p.2.2) inp encBits :=
    K.randRecover.recover_polyTime.comp
      (show ComputableInPolyTime (fun p : ℕ × List Bool × List Sym => (p.1, p.2.2))
        inp (encPair encUnary (encList encSym)) by dsimp only [inp]; polytime)
  exact K.prc.decode_polyTime.comp ((by dsimp only [inp]; polytime : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Sym => p.1) inp encUnary).prod (hs.prod hrec))

/-- Construction 1 (`main.tex:617–686`) packaged as an `ABWatermarkingScheme`. -/
@[expose] noncomputable def toScheme (K : ConstructionComponents encSym) :
    ABWatermarkingScheme encSym where
  setup := K.cprf.gen
  issue := K.cprf.constrain
  generate := K.generate
  detect := K.detect
  masterDetect := K.masterDetect
  setup_ppt := K.cprf.gen_ppt
  issue_ppt := K.cprf.constrain_ppt
  generate_ppt := K.isPPTOn_generate
  detect_polyTime := K.computableInPolyTime_detect
  masterDetect_polyTime := K.computableInPolyTime_masterDetect

theorem toScheme_setup (K : ConstructionComponents encSym) : K.toScheme.setup = K.cprf.gen := rfl

theorem toScheme_issue (K : ConstructionComponents encSym) :
    K.toScheme.issue = K.cprf.constrain := rfl

theorem toScheme_generate (K : ConstructionComponents encSym) :
    K.toScheme.generate = K.generate := rfl

theorem toScheme_detect (K : ConstructionComponents encSym) :
    K.toScheme.detect = K.detect := rfl

theorem toScheme_masterDetect (K : ConstructionComponents encSym) :
    K.toScheme.masterDetect = K.masterDetect := rfl

/-! ### Unauthorized-generation Adaptive Robustness (`main.tex:546`) -/

/-- Generation oracle handler recording each generated output together with its generation
attribute `(out, x)`. -/
@[expose] noncomputable def loggedGenHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk : List Bool) (req : Unit × List Bool) :
    StateT (List (List Sym × List Bool)) ProbComp (List Bool) := fun log => do
  let (out, x) ← K.generateWithAttr κ msk req.2
  return (encList encSym out, (out, x) :: log)

theorem eval_loggedGenHandler (K : ConstructionComponents encSym) (κ : ℕ) (msk : List Bool)
    (req : Unit × List Bool) (log : List (List Sym × List Bool)) :
    ProbComp.eval (K.loggedGenHandler κ msk req log) =
      (ProbComp.eval (K.generateWithAttr κ msk req.2)).map fun p =>
        (encList encSym p.1, (p.1, p.2) :: log) := by
  change ProbComp.eval (do
    let (out, x) ← K.generateWithAttr κ msk req.2
    return (encList encSym out, (out, x) :: log)) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- Unauthorized-generation adaptive robustness game for Construction 1 (matching `main.tex:546`,
where the target watermarked output `out` was generated under an unauthorized attribute
`f(x) = 0`). -/
@[expose] noncomputable def unauthRobustGame (K : ConstructionComponents encSym) (δ : ℚ)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let (outStar, log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (K.loggedGenHandler κ msk)) (adv κ dk)).run []
  let unauthS := (log.filter fun p => K.cprf.evalPolicy κ (f κ) p.2 == false).map Prod.fst
  return decide (K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false ∧
    relHammingDistSet outStar unauthS < ENNReal.ofReal (δ : ℝ) ∧
    K.masterDetect κ msk outStar = false)

theorem eval_unauthRobustGame (K : ConstructionComponents encSym) (δ : ℚ)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (K.unauthRobustGame δ f adv κ) =
      (ProbComp.eval (K.cprf.gen κ)).bind fun msk =>
        (ProbComp.eval (K.cprf.constrain κ msk (f κ))).bind fun dk =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (K.loggedGenHandler κ msk)) (adv κ dk)).run [])).map fun p =>
            let unauthS :=
              (p.2.filter fun e => K.cprf.evalPolicy κ (f κ) e.2 == false).map Prod.fst
            decide (K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ p.1) = false ∧
              relHammingDistSet p.1 unauthS < ENNReal.ofReal (δ : ℝ) ∧
              K.masterDetect κ msk p.1 = false) := by
  simp [unauthRobustGame, pmf_norm, PMF.map, Function.comp_def]

/-- Unauthorized-generation adaptive robustness for Construction 1 (`main.tex:546`). -/
@[expose] def IsUnauthAdaptiveRobust (K : ConstructionComponents encSym) (δ : ℚ) : Prop :=
  ∀ (f : ℕ → List Bool),
    ComputableInPolyTime f encUnary encBits →
    (∀ κ, K.cprf.validPolicy κ (f κ) = true) →
    ∀ (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)),
      IsOraclePPT (encList encSym) adv →
      Negligible fun κ =>
        Game.succProbability (ProbComp.eval (K.unauthRobustGame δ f adv κ))

/-- Event that an adversary holding `dk_f` produces an unauthorized `out*` within relative
Hamming distance `< δ` of an authorized generation (`f(x) = 1`). -/
@[expose] noncomputable def authFlipGame (K : ConstructionComponents encSym) (δ : ℚ)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let (outStar, log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (K.loggedGenHandler κ msk)) (adv κ dk)).run []
  let authS := (log.filter fun p => K.cprf.evalPolicy κ (f κ) p.2 == true).map Prod.fst
  return decide (K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false ∧
    relHammingDistSet outStar authS < ENNReal.ofReal (δ : ℝ))

theorem eval_authFlipGame (K : ConstructionComponents encSym) (δ : ℚ)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (K.authFlipGame δ f adv κ) =
      (ProbComp.eval (K.cprf.gen κ)).bind fun msk =>
        (ProbComp.eval (K.cprf.constrain κ msk (f κ))).bind fun dk =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (K.loggedGenHandler κ msk)) (adv κ dk)).run [])).map fun p =>
            let authS :=
              (p.2.filter fun e => K.cprf.evalPolicy κ (f κ) e.2 == true).map Prod.fst
            decide (K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ p.1) = false ∧
              relHammingDistSet p.1 authS < ENNReal.ofReal (δ : ℝ)) := by
  simp [authFlipGame, pmf_norm, PMF.map, Function.comp_def]

/-- Condition that no oracle-PPT adversary holding `dk_f` can perturb an authorized watermarked
generation (`f(x) = 1`) into an unauthorized output (`f(Classifier(out*)) = 0`) within relative
Hamming distance `< δ`. -/
@[expose] def NoAuthorizedFlip (K : ConstructionComponents encSym) (δ : ℚ) : Prop :=
  ∀ (f : ℕ → List Bool),
    ComputableInPolyTime f encUnary encBits →
    (∀ κ, K.cprf.validPolicy κ (f κ) = true) →
    ∀ (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)),
      IsOraclePPT (encList encSym) adv →
      Negligible fun κ =>
        Game.succProbability (ProbComp.eval (K.authFlipGame δ f adv κ))

end ConstructionComponents

/-- Construction 1 (`main.tex:617–686`). -/
noncomputable abbrev abWatermarkScheme {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym) : ABWatermarkingScheme encSym :=
  K.toScheme

end Papers.arxiv_2608_03174
