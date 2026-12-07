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

public import Papers.arxiv_2608_03174.AdaptiveRobustnessCPRF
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
# Lemma 16: Adaptive Robustness of Construction 1

Completes Steps D1 and D2 and proves Lemma 16 (`lemma:adaptive-robustness`, `main.tex:790–860`)
of Huang–Lee–Raffel–Tang (`arXiv:2608.03174v1`):

* **Step D1 (`prob_erec_negligible`)**: bounds the randomness-recovery failure event `E_rec` in
  `G₂` by first switching target-attribute PRC encodings to uniform via `K.prc.IsPseudorandom` and
  then inducting over the query bound `Q(κ)` using `K.model.AdmitsRandRecovery`.
* **Step D2 (`targetFreshPRC_le_erec_add_prcRobust`)**: reduces `G₂ ∧ ¬ E_rec` to
  `(2 * δ)`-adaptive robustness of `K.prc` (`K.prc.IsAdaptiveRobust (2 * δ)`).
* **`lemma_adaptive_robustness`**: proves unauthorized-generation adaptive robustness
  `K.IsUnauthAdaptiveRobust δ` (matching `main.tex:546`) using only the paper's primitives.
* **`lemma_adaptive_robustness_full`**: proves literal `ABWatermarkingScheme.IsFullAdaptiveRobust`
  (`main.tex:548–566`) under the additional `K.NoAuthorizedFlip δ` guard (see
  `CounterexampleRobustness` and `README.md` `## Formalization Notes`).

## Main results

* `Papers.arxiv_2608_03174.lemma_adaptive_robustness`: unauthorized-generation adaptive
  robustness of Construction 1 (`main.tex:546, 790–860`).
* `Papers.arxiv_2608_03174.lemma_adaptive_robustness_full`: literal Definition 9 adaptive
  robustness of Construction 1 assuming `NoAuthorizedFlip`.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section StepD

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

private theorem isOraclePPT_bind_pair_rob {Operation α β γ : Type}
    [DecidableEq Operation] {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {first : α → WordOracleComp Operation β} {second : α × β → WordOracleComp Operation γ}
    (h1 : IsOraclePPTOn encA encB first)
    (h2 : IsOraclePPTOn (encPair encA encB) encC second) :
    IsOraclePPTOn encA encC (fun a => do let b ← first a; second (a, b)) :=
  h1.bind_with (second := fun a b => second (a, b)) h2

/-- Single-entry randomness-recovery failure predicate on `(out*, (out, c))`. -/
private def eRecEntry (K : ConstructionComponents encSym) (δ : ℚ) (κ : ℕ) (outStar : List Sym)
    (entry : List Sym × List Bool) : Bool :=
  relHammingDistLtBool outStar entry.1 δ &&
    !relHammingDistLtBool (K.randRecover.recover κ outStar) entry.2 (2 * δ)

/-- Randomness-recovery failure event `E_rec` across all logged target `(out, c)` pairs. -/
private def eRecPred (K : ConstructionComponents encSym) (δ : ℚ) (κ : ℕ) (outStar : List Sym)
    (tlog : List (List Sym × List Bool)) : Bool :=
  tlog.any fun entry => eRecEntry K δ κ outStar entry

/-- Open stateful handler forwarding only the guessed `j`-th distinct unauthorized attribute `x̃`'s
PRC encoding queries to the external `Unit` oracle (shared by `eRecPRCAdv` and `robPRCAdv`). -/
private noncomputable def targetOracleHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (req : Unit × List Bool) :
    StateT (TargetTrackState Sym) (WordOracleComp Unit) (List Bool) :=
      fun ((seen, target), tlog) => do
  let out' ← ProbOracleComp.sample (K.model.sample κ req.2)
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f_κ x = true then do
    let c ← ProbOracleComp.sample (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))
    let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
    return (encList encSym out, ((seen, target), tlog))
  else if target == some x then do
    let c ← List.take (K.prc.codeLen κ) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
    let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
    return (encList encSym out, ((seen, target), (out, c) :: tlog))
  else if seen.contains x then do
    let c ← ProbOracleComp.sample (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))
    let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
    return (encList encSym out, ((seen, target), tlog))
  else if seen.length == j then do
    let c ← List.take (K.prc.codeLen κ) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
    let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
    return (encList encSym out, ((x :: seen, some x), (out, c) :: tlog))
  else do
    let c ← ProbOracleComp.sample (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))
    let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
    return (encList encSym out, ((x :: seen, target), tlog))

/-- PRC pseudorandomness distinguisher testing `E_rec` on `tlog`. -/
private noncomputable def eRecPRCAdv (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) : OracleDistinguisher := fun κ _ => do
  let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q κ))
  if decide (j < Q κ) then do
    let msk ← ProbOracleComp.sample (K.cprf.gen κ)
    let dk ← ProbOracleComp.sample (K.cprf.constrain κ msk (f κ))
    let (outStar, (_, tlog)) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (targetOracleHandler K κ msk (f κ) j)) (adv κ dk)).run (([], none), [])
    return eRecPred K δ κ outStar tlog
  else
    return false

/-- `(2 * δ)`-adaptive PRC robustness adversary `B` (`main.tex:822–835`). -/
private noncomputable def robPRCAdv (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) :
    ℕ → List Bool → WordOracleComp Unit (List Bool) := fun κ _ => do
  let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q κ))
  if decide (j < Q κ) then do
    let msk ← ProbOracleComp.sample (K.cprf.gen κ)
    let dk ← ProbOracleComp.sample (K.cprf.constrain κ msk (f κ))
    let (outStar, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (targetOracleHandler K κ msk (f κ) j)) (adv κ dk)).run (([], none), [])
    return K.randRecover.recover κ outStar
  else
    return []

/-- Closed handler substituting fresh uniform `codeLen κ`-bit strings on target `x̃`. -/
private noncomputable def targetUnifHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (req : Unit × List Bool) :
    StateT (TargetTrackState Sym) ProbComp (List Bool) := fun ((seen, target), tlog) => do
  let out' ← K.model.sample κ req.2
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f_κ x = true then
    let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((seen, target), tlog))
  else if target == some x then
    let c ← BitString.sampleList (K.prc.codeLen κ)
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((seen, target), (out, c) :: tlog))
  else if seen.contains x then
    let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((seen, target), tlog))
  else if seen.length == j then
    let c ← BitString.sampleList (K.prc.codeLen κ)
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((x :: seen, some x), (out, c) :: tlog))
  else
    let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((x :: seen, target), tlog))

/-! ### Uniform strict oracle-PPT certificates for `targetOracleHandler`, `eRecPRCAdv`,
  `robPRCAdv` -/

private abbrev RobPRCCaller : Type := (((ℕ × List Bool) × ℕ) × List Bool) × List Bool

private abbrev encRobPRCCaller : RobPRCCaller ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBits

private abbrev RobPRCArg0 (Sym : Type) : Type :=
  RobPRCCaller × (Unit × List Bool) × TargetTrackState Sym

private abbrev encRobPRCArg0 (encSym : Sym ↪ List Bool) : RobPRCArg0 Sym ↪ List Bool :=
  encPair encRobPRCCaller (encPair (encPair encUnit encBits) (encTargetState encSym))

private abbrev RobPRCArg1 (Sym : Type) : Type := RobPRCArg0 Sym × List Sym

private abbrev encRobPRCArg1 (encSym : Sym ↪ List Bool) : RobPRCArg1 Sym ↪ List Bool :=
  encPair (encRobPRCArg0 encSym) (encList encSym)

private theorem isOraclePPT_targetOracle_mkBranch (K : ConstructionComponents encSym)
    {cProg : RobPRCArg1 Sym → WordOracleComp Unit (List Bool)}
    (hcProg : IsOraclePPTOn (encRobPRCArg1 encSym) encBits cProg)
    {newST : RobPRCArg1 Sym → List (List Bool) × Option (List Bool)}
    (hnewST : ComputableInPolyTime newST (encRobPRCArg1 encSym)
      (encPair (encList encBits) (encOption encBits)))
    (pushLog : Bool) :
    IsOraclePPTOn (Operation := Unit) (encRobPRCArg1 encSym)
      (encPair encBits (encTargetState encSym))
      (fun p : RobPRCArg1 Sym => do
        let c ← cProg p
        let out ← ProbOracleComp.sample (K.model.run p.1.1.1.1.1.1 p.1.2.1.2 c)
        return (encList encSym out,
          (newST p, if pushLog then (out, c) :: p.1.2.2.2 else p.1.2.2.2))) := by
  let inp1 := encRobPRCArg1 encSym
  let inp2 := encPair inp1 encBits
  let encSt := encTargetState encSym
  let encST := encPair (encList encBits) (encOption encBits)
  let encTLog := encList (encPair (encList encSym) encBits)
  have hf2 := ComputableInPolyTime.fst inp1 encBits
  have hs2 := ComputableInPolyTime.snd inp1 encBits
  have hf1 := ComputableInPolyTime.fst (encRobPRCArg0 encSym) (encList encSym)
  have hf0 := ComputableInPolyTime.fst encRobPRCCaller
    (encPair (encPair encUnit encBits) encSt)
  have hs0 := ComputableInPolyTime.snd encRobPRCCaller
    (encPair (encPair encUnit encBits) encSt)
  have hκ2 : ComputableInPolyTime (fun q : RobPRCArg1 Sym × List Bool => q.1.1.1.1.1.1.1)
      inp2 encUnary :=
    ((by polytime : ComputableInPolyTime (fun c : RobPRCCaller => c.1.1.1.1)
      encRobPRCCaller encUnary).comp hf0).comp (hf1.comp hf2)
  have hπ2 : ComputableInPolyTime (fun q : RobPRCArg1 Sym × List Bool => q.1.1.2.1.2)
      inp2 encBits :=
    (((ComputableInPolyTime.snd encUnit encBits).comp
      (ComputableInPolyTime.fst (encPair encUnit encBits) encSt)).comp hs0).comp (hf1.comp hf2)
  have htl2 : ComputableInPolyTime (fun q : RobPRCArg1 Sym × List Bool => q.1.1.2.2.2)
      inp2 encTLog :=
    (((ComputableInPolyTime.snd encST encTLog).comp
      (ComputableInPolyTime.snd (encPair encUnit encBits) encSt)).comp hs0).comp (hf1.comp hf2)
  have hrun : IsOraclePPTOn (Operation := Unit) inp2 (encList encSym)
      (fun q : RobPRCArg1 Sym × List Bool =>
        ProbOracleComp.sample (K.model.run q.1.1.1.1.1.1.1 q.1.1.2.1.2 q.2)) :=
    (K.model.run_ppt.preprocess (hκ2.prod (hπ2.prod hs2))).isOraclePPTOn
  let inp3 := encPair inp2 (encList encSym)
  have hf3 := ComputableInPolyTime.fst inp2 (encList encSym)
  have hout3 := ComputableInPolyTime.snd inp2 (encList encSym)
  have hst3 : ComputableInPolyTime
      (fun q : (RobPRCArg1 Sym × List Bool) × List Sym => newST q.1.1) inp3 encST :=
    (hnewST.comp hf2).comp hf3
  have htl3 := htl2.comp hf3
  have hc3 := hs2.comp hf3
  have hlogOut : ComputableInPolyTime
      (fun q : (RobPRCArg1 Sym × List Bool) × List Sym =>
        if pushLog then (q.2, q.1.2) :: q.1.1.1.2.2.2 else q.1.1.1.2.2.2) inp3 encTLog := by
    cases pushLog
    · exact htl3
    · exact ComputableInPolyTime.cons' (hout3.prod hc3) htl3
  have hstep2 : IsOraclePPTOn (Operation := Unit) inp2 (encPair encBits encSt)
      (fun q : RobPRCArg1 Sym × List Bool => do
        let out ← ProbOracleComp.sample (K.model.run q.1.1.1.1.1.1.1 q.1.1.2.1.2 q.2)
        return (encList encSym out,
          (newST q.1, if pushLog then (out, q.2) :: q.1.1.2.2.2 else q.1.1.2.2.2))) := by
    simpa only [bind_pure_comp] using hrun.map_with
      (f := fun q out => (encList encSym out,
        (newST q.1, if pushLog then (out, q.2) :: q.1.1.2.2.2 else q.1.1.2.2.2)))
      (hout3.encoding_comp.prod (hst3.prod hlogOut))
  exact isOraclePPT_bind_pair_rob (Operation := Unit) hcProg hstep2

private theorem isOraclePPT_targetOracleHandler (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) :
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall encRobPRCCaller encUnit (encTargetState encSym))
      (encPair encBits (encTargetState encSym))
      (fun ⟨caller, req, st⟩ =>
        targetOracleHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2 req st)
          := by
  let inp0 := encRobPRCArg0 encSym
  let inp1 := encRobPRCArg1 encSym
  let encSt := encTargetState encSym
  let encST := encPair (encList encBits) (encOption encBits)
  let encTLog := encList (encPair (encList encSym) encBits)
  have hf0 := ComputableInPolyTime.fst encRobPRCCaller (encPair (encPair encUnit encBits) encSt)
  have hs0 := ComputableInPolyTime.snd encRobPRCCaller (encPair (encPair encUnit encBits) encSt)
  have hκ0 : ComputableInPolyTime (fun p : RobPRCArg0 Sym => p.1.1.1.1.1) inp0 encUnary :=
    (by polytime : ComputableInPolyTime (fun c : RobPRCCaller => c.1.1.1.1)
      encRobPRCCaller encUnary).comp hf0
  have hπ0 : ComputableInPolyTime (fun p : RobPRCArg0 Sym => p.2.1.2) inp0 encBits :=
    ((ComputableInPolyTime.snd encUnit encBits).comp
      (ComputableInPolyTime.fst (encPair encUnit encBits) encSt)).comp hs0
  have hsample : IsOraclePPTOn (Operation := Unit) inp0 (encList encSym)
      (fun p : RobPRCArg0 Sym => ProbOracleComp.sample (K.model.sample p.1.1.1.1.1 p.2.1.2)) :=
    (K.model.isPPTOn_sample.preprocess (hκ0.prod hπ0)).isOraclePPTOn
  have hf1 := ComputableInPolyTime.fst inp0 (encList encSym)
  have hs1 := ComputableInPolyTime.snd inp0 (encList encSym)
  have hκ1 := hκ0.comp hf1
  have hj1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym => p.1.1.1.1.2) inp1 encUnary :=
    ((by polytime : ComputableInPolyTime (fun c : RobPRCCaller => c.1.1.2)
      encRobPRCCaller encUnary).comp hf0).comp hf1
  have hmsk1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym => p.1.1.1.2) inp1 encBits :=
    ((by polytime : ComputableInPolyTime (fun c : RobPRCCaller => c.1.2)
      encRobPRCCaller encBits).comp hf0).comp hf1
  have hstPair1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym => p.1.2.2.1) inp1 encST :=
    ((ComputableInPolyTime.fst encST encTLog).comp
      ((ComputableInPolyTime.snd (encPair encUnit encBits) encSt).comp hs0)).comp hf1
  have hseen1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym => p.1.2.2.1.1)
      inp1 (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) (encOption encBits)).comp hstPair1
  have htgt1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym => p.1.2.2.1.2)
      inp1 (encOption encBits) :=
    (ComputableInPolyTime.snd (encList encBits) (encOption encBits)).comp hstPair1
  have hcls1 := K.classifier.classify_polyTime.comp (hκ1.prod hs1)
  have hcodeLen1 := K.prc.codeLen_polyTime.comp hκ1
  have hpol1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym =>
      K.cprf.evalPolicy p.1.1.1.1.1.1 (f p.1.1.1.1.1.1)
        (K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool :=
    K.cprf.evalPolicy_polyTime.comp (hκ1.prod ((hf_pt.comp hκ1).prod hcls1))
  have htgtEq1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym =>
      p.1.2.2.1.2 == some (K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool := by
    have hdec := ComputableInPolyTime.decide_eq' htgt1
      ((ComputableInPolyTime.optionSome encBits).comp hcls1)
    convert hdec using 1; funext p
    exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
  have hcont1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym =>
      p.1.2.2.1.1.contains (K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool := by
    have htest : ComputableInPolyTime (fun q : RobPRCArg1 Sym × List Bool =>
        q.2 == K.classifier.classify q.1.1.1.1.1.1.1 q.1.2) (encPair inp1 encBits) encBool := by
      have hdec := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd inp1 encBits)
        (hcls1.comp (ComputableInPolyTime.fst inp1 encBits))
      convert hdec using 1; funext q
      exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
    convert ComputableInPolyTime.anyWithInput
      (test := fun a b => b == K.classifier.classify a.1.1.1.1.1.1 a.2) hseen1 htest using 1
    funext p
    refine Bool.eq_iff_iff.mpr ?_
    rw [List.contains_iff_mem, List.any_eq_true]
    simp only [beq_iff_eq]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hb, h⟩ => h ▸ hb⟩
  have hlenEq1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym =>
      p.1.2.2.1.1.length == p.1.1.1.1.2) inp1 encBool :=
    ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encBits).comp hseen1) hj1
  have hsReal1 : ComputableInPolyTime (fun p : RobPRCArg1 Sym => K.prc.gen p.1.1.1.1.1.1
      (K.prg (K.cprf.eval p.1.1.1.1.1.1 p.1.1.1.2 (K.classifier.classify p.1.1.1.1.1.1 p.2))))
      inp1 encBits :=
    K.prc.gen_polyTime.comp (hκ1.prod
      (K.prg_polyTime.comp (K.cprf.eval_polyTime.comp (hκ1.prod (hmsk1.prod hcls1)))))
  have hcReal : IsOraclePPTOn (Operation := Unit) inp1 encBits (fun p : RobPRCArg1 Sym =>
      ProbOracleComp.sample (K.prc.encode p.1.1.1.1.1.1
        (K.prc.gen p.1.1.1.1.1.1 (K.prg (K.cprf.eval p.1.1.1.1.1.1 p.1.1.1.2
          (K.classifier.classify p.1.1.1.1.1.1 p.2)))))) :=
    (K.prc.encode_ppt.preprocess (hκ1.prod hsReal1)).isOraclePPTOn
  have hcQuery : IsOraclePPTOn (Operation := Unit) inp1 encBits (fun p : RobPRCArg1 Sym =>
      List.take (K.prc.codeLen p.1.1.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const (encIn := inp1) (encOut := encBits) [])
      hcodeLen1
  have hstCons := (ComputableInPolyTime.cons' hcls1 hseen1).prod htgt1
  have hstTarget := (ComputableInPolyTime.cons' hcls1 hseen1).prod
    ((ComputableInPolyTime.optionSome encBits).comp hcls1)
  have hbrRealSame := isOraclePPT_targetOracle_mkBranch K hcReal hstPair1 false
  have hbrRealCons := isOraclePPT_targetOracle_mkBranch K hcReal hstCons false
  have hbrTgtSame := isOraclePPT_targetOracle_mkBranch K hcQuery hstPair1 true
  have hbrTgtCons := isOraclePPT_targetOracle_mkBranch K hcQuery hstTarget true
  have hstep1 := IsOraclePPTOn.cond hpol1 hbrRealSame
    (IsOraclePPTOn.cond htgtEq1 hbrTgtSame
      (IsOraclePPTOn.cond hcont1 hbrRealSame
        (IsOraclePPTOn.cond hlenEq1 hbrTgtCons hbrRealCons)))
  refine (isOraclePPT_bind_pair_rob (Operation := Unit) hsample hstep1).congr
    fun ⟨caller, ⟨⟨⟩, π⟩, ⟨⟨seen, target⟩, tlog⟩⟩ State oracle s => ?_
  unfold targetOracleHandler
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out', s1⟩ _ => ?_
  simp only [Bool.false_eq_true, ite_false, ite_true]
  split_ifs <;> rfl

private theorem isOraclePPT_targetOracle_run (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    IsOraclePPTOn (Operation := Unit) encRobPRCCaller
      (encPair (encList encSym) (encTargetState encSym))
      (fun caller : RobPRCCaller =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (targetOracleHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2))
          (adv caller.1.1.1.1 caller.2)).run (([], none), [])) := by
  obtain ⟨outCap, houtCap_pt, houtCap_le⟩ := exists_modelRun_outCap K
  let encSt := encTargetState encSym
  let resFn : RobPRCCaller → List Bool → ℕ := fun caller π =>
    16 * outCap caller.1.1.1.1 π + 16 * K.classifier.attrLen caller.1.1.1.1 +
      16 * K.prc.codeLen caller.1.1.1.1 + 64
  have hres_pt : ComputableInPolyTime (fun p : RobPRCCaller × List Bool => resFn p.1 p.2)
      (encPair encRobPRCCaller encBits) encUnary := by
    have hκ : ComputableInPolyTime (fun p : RobPRCCaller × List Bool => p.1.1.1.1.1)
        (encPair encRobPRCCaller encBits) encUnary := by polytime
    have hcap := houtCap_pt.comp (hκ.prod (ComputableInPolyTime.snd encRobPRCCaller encBits))
    have hattr := K.classifier.attrLen_polyTime.comp hκ
    have hcode := K.prc.codeLen_polyTime.comp hκ
    dsimp only [resFn]; polytime
  refine hadv.run_interpret_preprocess_open (operationEncoding := encUnit)
    (stateEncoding := encSt)
    (prepare := fun caller : RobPRCCaller => (caller.1.1.1.1, caller.2))
    (initial := fun _ => (([], none), []))
    (resources := resFn) (invariant := fun _ _ => True)
    (by polytime) (isOraclePPT_targetOracleHandler K hf_pt)
    (ComputableInPolyTime.const (encIn := encRobPRCCaller) (encOut := encSt) (([], none), []))
    (fun _ => trivial) hres_pt ?_
  rintro caller ⟨⟨⟩, π⟩ ⟨⟨seen, target⟩, tlog⟩ _ ⟨reply, st'⟩ hmem
  have hgrow : ∀ (out : List Sym) (x c : List Bool) (seen' : List (List Bool))
      (target' : Option (List Bool)) (tlog' : List (List Sym × List Bool)),
      (encList encSym out).length ≤ outCap caller.1.1.1.1 π →
      x.length = K.classifier.attrLen caller.1.1.1.1 →
      c.length ≤ K.prc.codeLen caller.1.1.1.1 →
      (encList encBits seen').length ≤ (encList encBits seen).length + (2 * x.length + 4) →
      (encOption encBits target').length ≤ (encOption encBits target).length + (x.length + 2) →
      (encList (encPair (encList encSym) encBits) tlog').length ≤
        (encList (encPair (encList encSym) encBits) tlog).length +
          (4 * (encList encSym out).length + 2 * K.prc.codeLen caller.1.1.1.1 + 6) →
      True ∧ (encList encSym out).length ≤ resFn caller π ∧
        (encSt ((seen', target'), tlog')).length ≤
          (encSt ((seen, target), tlog)).length + resFn caller π := by
    intro out x c seen' target' tlog' hout hx hc hsn ht hl
    refine ⟨trivial, by dsimp only [resFn]; omega, ?_⟩
    dsimp only [encSt, resFn] at hsn ht hl ⊢
    simp only [length_encTargetState]; omega
  have hcons_seen : ∀ x : List Bool,
      (encList encBits (x :: seen)).length ≤ (encList encBits seen).length + (2 * x.length + 4) :=
    fun x => by enc_len
  have hopt_x : ∀ x : List Bool,
      (encOption encBits (some x)).length ≤
        (encOption encBits target).length + (x.length + 2) := by
    intro x
    have h0 : (encOption encBits (some x)).length ≤ x.length + 2 := by enc_len
    omega
  have hcons_tlog : ∀ (out : List Sym) (c : List Bool), c.length ≤ K.prc.codeLen caller.1.1.1.1 →
      (encList (encPair (encList encSym) encBits) ((out, c) :: tlog)).length ≤
        (encList (encPair (encList encSym) encBits) tlog).length +
          (4 * (encList encSym out).length + 2 * K.prc.codeLen caller.1.1.1.1 + 6) := by
    intro out c hc
    have h0 : (encList (encPair (encList encSym) encBits) ((out, c) :: tlog)).length ≤
        (encList (encPair (encList encSym) encBits) tlog).length +
          (4 * (encList encSym out).length + 2 * c.length + 6) := by enc_len
    omega
  unfold targetOracleHandler at hmem
  supp_cases hmem with ⟨out', -, hmem1⟩
  have hxlen := K.classifier.classify_length caller.1.1.1.1 out'
  rcases hmem1 with ⟨_, c, hc, out, hout, rfl, rfl⟩ | ⟨_, hmem2⟩
  · have hclen := le_of_eq (K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc))
    have hout_le := houtCap_le _ _ c hclen out (by simpa [ProbComp.support_eval] using hout)
    exact hgrow out _ c seen target tlog hout_le hxlen hclen (by omega) (by omega) (by omega)
  · rcases hmem2 with ⟨_, c, ⟨a, -, rfl⟩, out, hout, rfl, rfl⟩ | ⟨_, hmem3⟩
    · have hclen := List.length_take_le (K.prc.codeLen caller.1.1.1.1) a
      have hout_le := houtCap_le _ _ _ hclen out (by simpa [ProbComp.support_eval] using hout)
      exact hgrow out _ _ seen target _ hout_le hxlen hclen (by omega) (by omega)
        (hcons_tlog _ _ hclen)
    · rcases hmem3 with ⟨_, c, hc, out, hout, rfl, rfl⟩ | ⟨_, hmem4⟩
      · have hclen :=
        le_of_eq (K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc))
        have hout_le := houtCap_le _ _ c hclen out (by simpa [ProbComp.support_eval] using hout)
        exact hgrow out _ c seen target tlog hout_le hxlen hclen (by omega) (by omega) (by omega)
      · rcases hmem4 with ⟨_, c, ⟨a, -, rfl⟩, out, hout, rfl, rfl⟩ |
            ⟨_, c, hc, out, hout, rfl, rfl⟩
        · have hclen := List.length_take_le (K.prc.codeLen caller.1.1.1.1) a
          have hout_le := houtCap_le _ _ _ hclen out (by simpa [ProbComp.support_eval] using hout)
          exact hgrow out _ _ _ (some _) _ hout_le hxlen hclen (hcons_seen _) (hopt_x _)
            (hcons_tlog _ _ hclen)
        · have hclen := le_of_eq (K.prc.encode_length _ _ c
            (by simpa [ProbComp.support_eval] using hc))
          have hout_le := houtCap_le _ _ c hclen out (by simpa [ProbComp.support_eval] using hout)
          exact hgrow out _ c _ target tlog hout_le hxlen hclen (hcons_seen _) (by omega) (by omega)

private theorem isOraclePPT_eRecPRCAdv (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {δ : ℚ} {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    IsOraclePPT encBool (eRecPRCAdv K f δ Q adv) := by
  let enc0 := encPair encUnary encBits
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encBits
  let encSt := encTargetState encSym
  have hsplit : IsOraclePPTOn (Operation := Unit) enc0 encUnary
      (fun p : ℕ × List Bool => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q p.1))) :=
    (isPPTOn_sampleDyadicIndex
      (hQ_pt.comp (ComputableInPolyTime.fst encUnary encBits))).isOraclePPTOn
  have hκ1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.1) enc1 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst enc0 encUnary)
  have hcond1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < Q p.1.1))
      enc1 encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd enc0 encUnary).prod
      (hQ_pt.comp hκ1))
  have hmsk : IsOraclePPTOn (Operation := Unit) enc1 encBits
      (fun p : (ℕ × List Bool) × ℕ => ProbOracleComp.sample (K.cprf.gen p.1.1)) :=
    (K.cprf.gen_ppt.preprocess hκ1).isOraclePPTOn
  have hκ2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ℕ) × List Bool => p.1.1.1)
      enc2 encUnary := hκ1.comp (ComputableInPolyTime.fst enc1 encBits)
  have hdk : IsOraclePPTOn (Operation := Unit) enc2 encBits
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
        ProbOracleComp.sample (K.cprf.constrain p.1.1.1 p.2 (f p.1.1.1))) :=
    (K.cprf.constrain_ppt.preprocess
      (hκ2.prod ((ComputableInPolyTime.snd enc1 encBits).prod (hf_pt.comp hκ2)))).isOraclePPTOn
  have hrun := isOraclePPT_targetOracle_run K hf_pt hadv
  let encOut := encPair encRobPRCCaller (encPair (encList encSym) encSt)
  let encST := encPair (encList encBits) (encOption encBits)
  let encElem := encPair (encList encSym) encBits
  have hfin : ComputableInPolyTime
      (fun p : RobPRCCaller × List Sym × TargetTrackState Sym =>
        eRecPred K δ p.1.1.1.1.1 p.2.1 p.2.2.2) encOut encBool := by
    have hfO := ComputableInPolyTime.fst encRobPRCCaller (encPair (encList encSym) encSt)
    have hsO := ComputableInPolyTime.snd encRobPRCCaller (encPair (encList encSym) encSt)
    have hκO : ComputableInPolyTime (fun p : RobPRCCaller × List Sym × TargetTrackState Sym =>
        p.1.1.1.1.1) encOut encUnary :=
      (by polytime : ComputableInPolyTime (fun c : RobPRCCaller => c.1.1.1.1)
        encRobPRCCaller encUnary).comp hfO
    have houtO := (ComputableInPolyTime.fst (encList encSym) encSt).comp hsO
    have htlogO : ComputableInPolyTime (fun p : RobPRCCaller × List Sym × TargetTrackState Sym =>
        p.2.2.2) encOut (encList encElem) :=
      (ComputableInPolyTime.snd encST (encList encElem)).comp
        ((ComputableInPolyTime.snd (encList encSym) encSt).comp hsO)
    have htest : ComputableInPolyTime
        (fun q : (RobPRCCaller × List Sym × TargetTrackState Sym) × List Sym × List Bool =>
          eRecEntry K δ q.1.1.1.1.1.1 q.1.2.1 q.2) (encPair encOut encElem) encBool := by
      have hfE := ComputableInPolyTime.fst encOut encElem
      have hsE := ComputableInPolyTime.snd encOut encElem
      have hκE := hκO.comp hfE
      have houtSE := houtO.comp hfE
      have houtE := (ComputableInPolyTime.fst (encList encSym) encBits).comp hsE
      have hcE := (ComputableInPolyTime.snd (encList encSym) encBits).comp hsE
      have hd1 := (computableInPolyTime_relHammingDistLtBool encSym δ).comp (houtSE.prod houtE)
      have hrec := (bits_encList_polyTime encBool).1.comp
        (K.randRecover.recover_polyTime.comp (hκE.prod houtSE))
      have hd2 := (computableInPolyTime_relHammingDistLtBool encBool (2 * δ)).comp
        (hrec.prod ((bits_encList_polyTime encBool).1.comp hcE))
      exact ComputableInPolyTime.bool_and.comp (hd1.prod (ComputableInPolyTime.bool_not.comp hd2))
    exact ComputableInPolyTime.anyWithInput htlogO htest
  have hrunPost : IsOraclePPTOn (Operation := Unit) encRobPRCCaller encBool
      (fun caller : RobPRCCaller => do
        let (outStar, (_, tlog)) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (targetOracleHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2))
          (adv caller.1.1.1.1 caller.2)).run (([], none), [])
        return eRecPred K δ caller.1.1.1.1 outStar tlog) := by
    simpa only [bind_pure_comp] using hrun.map_with
      (f := fun caller r => eRecPred K δ caller.1.1.1.1 r.1 r.2.2) hfin
  have hbranchTrue := isOraclePPT_bind_pair_rob (Operation := Unit) hmsk
    (isOraclePPT_bind_pair_rob (Operation := Unit) hdk hrunPost)
  have hstep1 := IsOraclePPTOn.cond hcond1 hbranchTrue
    (ComputableInPolyTime.const (encIn := enc1) (encOut := encBool) false).isPPTOn.isOraclePPTOn
  refine ((isOraclePPT_bind_pair_rob (Operation := Unit) hsplit hstep1).congr
    fun p State oracle s => ?_).isOraclePPT
  unfold eRecPRCAdv
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨j, s1⟩ _ => ?_
  by_cases hj : decide (j < Q p.1) = true
  · simp [hj]
  · simp [hj, ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_pure]

private theorem isOraclePPT_robPRCAdv (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    IsOraclePPT encBits (robPRCAdv K f Q adv) := by
  let enc0 := encPair encUnary encBits
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encBits
  let encSt := encTargetState encSym
  have hsplit : IsOraclePPTOn (Operation := Unit) enc0 encUnary
      (fun p : ℕ × List Bool => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q p.1))) :=
    (isPPTOn_sampleDyadicIndex
      (hQ_pt.comp (ComputableInPolyTime.fst encUnary encBits))).isOraclePPTOn
  have hκ1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.1) enc1 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst enc0 encUnary)
  have hcond1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < Q p.1.1))
      enc1 encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd enc0 encUnary).prod
      (hQ_pt.comp hκ1))
  have hmsk : IsOraclePPTOn (Operation := Unit) enc1 encBits
      (fun p : (ℕ × List Bool) × ℕ => ProbOracleComp.sample (K.cprf.gen p.1.1)) :=
    (K.cprf.gen_ppt.preprocess hκ1).isOraclePPTOn
  have hκ2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ℕ) × List Bool => p.1.1.1)
      enc2 encUnary := hκ1.comp (ComputableInPolyTime.fst enc1 encBits)
  have hdk : IsOraclePPTOn (Operation := Unit) enc2 encBits
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
        ProbOracleComp.sample (K.cprf.constrain p.1.1.1 p.2 (f p.1.1.1))) :=
    (K.cprf.constrain_ppt.preprocess
      (hκ2.prod ((ComputableInPolyTime.snd enc1 encBits).prod (hf_pt.comp hκ2)))).isOraclePPTOn
  have hrun := isOraclePPT_targetOracle_run K hf_pt hadv
  let encOut := encPair encRobPRCCaller (encPair (encList encSym) encSt)
  have hfin : ComputableInPolyTime
      (fun p : RobPRCCaller × List Sym × TargetTrackState Sym =>
        K.randRecover.recover p.1.1.1.1.1 p.2.1) encOut encBits :=
    K.randRecover.recover_polyTime.comp
      (((by polytime : ComputableInPolyTime (fun c : RobPRCCaller => c.1.1.1.1)
          encRobPRCCaller encUnary).comp
        (ComputableInPolyTime.fst encRobPRCCaller (encPair (encList encSym) encSt))).prod
        ((ComputableInPolyTime.fst (encList encSym) encSt).comp
          (ComputableInPolyTime.snd encRobPRCCaller (encPair (encList encSym) encSt))))
  have hrunPost : IsOraclePPTOn (Operation := Unit) encRobPRCCaller encBits
      (fun caller : RobPRCCaller => do
        let (outStar, _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (targetOracleHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2))
          (adv caller.1.1.1.1 caller.2)).run (([], none), [])
        return K.randRecover.recover caller.1.1.1.1 outStar) := by
    simpa only [bind_pure_comp] using hrun.map_with
      (f := fun caller r => K.randRecover.recover caller.1.1.1.1 r.1) hfin
  have hbranchTrue := isOraclePPT_bind_pair_rob (Operation := Unit) hmsk
    (isOraclePPT_bind_pair_rob (Operation := Unit) hdk hrunPost)
  have hstep1 := IsOraclePPTOn.cond hcond1 hbranchTrue
    (ComputableInPolyTime.const (encIn := enc1) (encOut := encBits) []).isPPTOn.isOraclePPTOn
  refine ((isOraclePPT_bind_pair_rob (Operation := Unit) hsplit hstep1).congr
    fun p State oracle s => ?_).isOraclePPT
  unfold robPRCAdv
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨j, s1⟩ _ => ?_
  by_cases hj : decide (j < Q p.1) = true
  · simp [hj]
  · simp [hj, ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_pure]

/-! ### Step D1: Bounding `E_rec` via `K.prc.IsPseudorandom` and `K.model.AdmitsRandRecovery` -/

private lemma runWith_sample_unit {State γ : Type}
    (oracle : Unit × List Bool → State → PMF (List Bool × State))
    (p : ProbComp γ) (st : State) :
    ProbOracleComp.runWith oracle (ProbOracleComp.sample p) st = (ProbComp.eval p).map (·, st) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.sample,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
  have hread := OracleComp.run_interpret_stateless (m := PMF) (oracle := ProbComp.unifOracle) p st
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

private lemma runWith_bind_unit {State α β : Type}
    (oracle : Unit × List Bool → State → PMF (List Bool × State))
    (p : WordOracleComp Unit α) (k : α → WordOracleComp Unit β) (st : State) :
    ProbOracleComp.runWith oracle (p >>= k) st =
      (ProbOracleComp.runWith oracle p st).bind fun r =>
        ProbOracleComp.runWith oracle (k r.1) r.2 := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
    StateT.run_bind, PMF.monad_bind_eq_bind]

private lemma eval_run_stateless_unit {γ : Type} (cw : ProbComp (List Bool))
    (prog : WordOracleComp Unit γ) :
    ProbComp.eval (prog.run fun _ => cw) =
      (ProbOracleComp.runWith (fun _ () => (ProbComp.eval cw).map (·, ())) prog ()).map
        Prod.fst := by
  rw [ProbOracleComp.eval_run, ProbOracleComp.runWith_readOnly, PMF.map_comp,
    OracleComp.evalWith_eq_interpret]
  exact (PMF.map_id _).symm

private lemma runWith_targetOracle_stateless (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (cwDist : ProbComp (List Bool))
    (hcw_len : ∀ c ∈ (ProbComp.eval cwDist).support, c.length = K.prc.codeLen κ)
    (q : Unit × List Bool) (st : TargetTrackState Sym) :
    (ProbOracleComp.runWith (fun _ () => (ProbComp.eval cwDist).map (·, ()))
      ((targetOracleHandler K κ msk f_κ j q).run st) ()).map (fun p => (p.1.1, p.1.2)) =
    ProbComp.eval (do
      let out' ← K.model.sample κ q.2
      let x := K.classifier.classify κ out'
      if K.cprf.evalPolicy κ f_κ x = true then
        let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
        let out ← K.model.run κ q.2 c
        return (encList encSym out, st)
      else if st.1.2 == some x then
        let c ← cwDist
        let out ← K.model.run κ q.2 c
        return (encList encSym out, (st.1, (out, c) :: st.2))
      else if st.1.1.contains x then
        let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
        let out ← K.model.run κ q.2 c
        return (encList encSym out, st)
      else if st.1.1.length == j then
        let c ← cwDist
        let out ← K.model.run κ q.2 c
        return (encList encSym out, ((x :: st.1.1, some x), (out, c) :: st.2))
      else
        let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
        let out ← K.model.run κ q.2 c
        return (encList encSym out, ((x :: st.1.1, st.1.2), st.2))) := by
  rcases st with ⟨⟨seen, target⟩, tlog⟩
  change (ProbOracleComp.runWith _ (targetOracleHandler K κ msk f_κ j q ((seen, target), tlog))
    ()).map _ = _
  unfold targetOracleHandler
  simp only [runWith_bind_unit, runWith_sample_unit, PMF.map_bind, PMF.bind_map, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  have hquery : ProbOracleComp.runWith (fun _ () => (ProbComp.eval cwDist).map (·, ()))
      (List.take (K.prc.codeLen κ) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) () =
      (ProbComp.eval cwDist).map (·, ()) := by
    rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.query, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_map]
    dsimp only [StateT.run]
    simp only [PMF.monad_map_eq_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
    simp [List.take_of_length_le (le_of_eq (hcw_len c hc))]
  split_ifs
  all_goals
    simp only [runWith_bind_unit, ProbOracleComp.runWith_pure, runWith_sample_unit, hquery,
      PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, pmf_norm]

private lemma eval_eRecPRCAdv_stateless (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (δ : ℚ) (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ)
    (cw : ProbComp (List Bool))
    (targetH : List Bool → ℕ → Unit × List Bool →
      StateT (TargetTrackState Sym) ProbComp (List Bool))
    (htarget : ∀ msk j q st,
      (ProbOracleComp.runWith (fun _ () => (ProbComp.eval cw).map (·, ()))
        ((targetOracleHandler K κ msk (f κ) j q).run st) ()).map (fun p => (p.1.1, p.1.2)) =
      ProbComp.eval ((targetH msk j q).run st)) :
    ProbComp.eval ((eRecPRCAdv K f δ Q adv κ []).run fun _ => cw) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun j =>
        if j.val < Q κ then
          (K.cprf.gen κ).eval.bind fun msk =>
            (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
              (ProbOracleComp.runWith
                (fun q s => ProbComp.eval ((targetH msk j.val q).run s))
                (adv κ dk) (([], none), [])).map fun r => eRecPred K δ κ r.1 r.2.2
        else PMF.pure false := by
  rw [eval_run_stateless_unit]
  unfold eRecPRCAdv
  simp only [runWith_bind_unit, runWith_sample_unit, ProbComp.eval_sampleDyadicIndex,
    PMF.map_bind, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  simp only [Function.comp_def]
  by_cases hj : j.val < Q κ
  · simp only [hj, decide_true, ite_true, runWith_bind_unit, ProbOracleComp.runWith_pure,
      runWith_sample_unit, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
    rw [ProbOracleComp.runWith_run_interpret, PMF.bind_map]
    have hsim := ProbOracleComp.runWith_map_state
      (oracle := fun q (p : TargetTrackState Sym × Unit) =>
        (ProbOracleComp.runWith (fun _ () => (ProbComp.eval cw).map (·, ()))
          ((targetOracleHandler K κ msk (f κ) j.val q).run p.1) p.2).map
            fun ⟨⟨a, s'⟩, u'⟩ => (a, s', u'))
      (oracle' := fun q s => ProbComp.eval ((targetH msk j.val q).run s))
      (represent := Prod.fst)
      (step := fun q ⟨st, ⟨⟩⟩ => by
        simpa only [PMF.map_comp, Function.comp_def] using htarget msk j.val q st)
      (program := adv κ dk) (s := ((([], none), []), ()))
    have hproj := congrArg (PMF.map fun r => eRecPred K δ κ r.1 r.2.2) hsim
    simpa only [PMF.map_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
      PMF.map] using hproj
  · simp [hj, ProbOracleComp.runWith_pure, PMF.pure_map]

private lemma eval_eRecPRCAdv_ideal (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (δ : ℚ) (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (K.prc.idealGame (eRecPRCAdv K f δ Q adv) κ) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun j =>
        if j.val < Q κ then
          (K.cprf.gen κ).eval.bind fun msk =>
            (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
              (ProbOracleComp.runWith
                (fun q s => ProbComp.eval ((targetUnifHandler K κ msk (f κ) j.val q).run s))
                (adv κ dk) (([], none), [])).map fun r => eRecPred K δ κ r.1 r.2.2
        else PMF.pure false := by
  rw [SecretKeyPRC.eval_idealGame]
  exact eval_eRecPRCAdv_stateless K f δ Q adv κ (BitString.sampleList (K.prc.codeLen κ))
    (fun msk j => targetUnifHandler K κ msk (f κ) j) fun msk j q st =>
      runWith_targetOracle_stateless K κ msk (f κ) j (BitString.sampleList (K.prc.codeLen κ))
        (fun c hc => BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hc))
        q st

private lemma eval_eRecPRCAdv_real (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (δ : ℚ) (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ) =
      (K.prc.genKey κ).eval.bind fun sTgt =>
        (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun j =>
          if j.val < Q κ then
            (K.cprf.gen κ).eval.bind fun msk =>
              (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
                (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval ((targetParamHandler K κ msk (f κ) j.val sTgt q).run s))
                  (adv κ dk) (([], none), [])).map fun r => eRecPred K δ κ r.1 r.2.2
          else PMF.pure false := by
  rw [SecretKeyPRC.eval_realGame]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sTgt _ => ?_
  refine eval_eRecPRCAdv_stateless K f δ Q adv κ (K.prc.encode κ sTgt)
    (fun msk j => targetParamHandler K κ msk (f κ) j sTgt) fun msk j q ⟨⟨seen, target⟩, tlog⟩ => ?_
  rw [runWith_targetOracle_stateless K κ msk (f κ) j (K.prc.encode κ sTgt)
      (fun c hc => K.prc.encode_length κ sTgt c hc) q ((seen, target), tlog)]
  change _ = ProbComp.eval (targetParamHandler K κ msk (f κ) j sTgt q ((seen, target), tlog))
  rw [eval_targetParamHandler, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  dsimp only
  split_ifs <;> simp [pmf_norm, PMF.map, Function.comp_def]

/-- Append-only log shift lemma for `targetUnifHandler`: starting with `tlog0` simply appends
`tlog0` to the end of the newly generated target entries. -/
private lemma runWith_targetUnif_append (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (prog : WordOracleComp Unit (List Sym))
    (st0 : List (List Bool) × Option (List Bool)) (tlog0 : List (List Sym × List Bool)) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
      prog (st0, [])).map (fun r => (r.1, (r.2.1, r.2.2 ++ tlog0))) =
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
      prog (st0, tlog0) := by
  have h := ProbOracleComp.runWith_map_state
    (oracle := fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
    (oracle' := fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
    (represent := fun (st, tlog) => (st, tlog ++ tlog0))
    (step := by
      rintro ⟨⟨⟩, π⟩ ⟨⟨seen, target⟩, tlog⟩
      change (ProbComp.eval (targetUnifHandler K κ msk f_κ j ((), π) ((seen, target), tlog))).map
        _ = ProbComp.eval (targetUnifHandler K κ msk f_κ j ((), π) ((seen, target), tlog ++ tlog0))
      unfold targetUnifHandler
      simp only [pmf_norm, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      split_ifs
      all_goals
        simp only [pmf_norm, PMF.map_bind, PMF.pure_map, List.cons_append])
    (program := prog) (s := (st0, []))
  simpa only [List.nil_append] using h

/-- Structural query-bound induction bounding `Pr[E_rec]` under `targetUnifHandler` by `rem * ε`. -/
private lemma targetUnif_eRec_le (K : ConstructionComponents encSym) {δ : ℚ} (hδ : 0 < δ)
    {ε : ℕ → ℝ≥0}
    (hRec : ∀ κ prompt (E : List Sym → PMF (List Sym)),
      randRecoveryFailProb K.model K.randRecover δ κ prompt E ≤ ε κ)
    (κ : ℕ) (msk f_κ : List Bool) (j : ℕ) (prog : WordOracleComp Unit (List Sym)) (rem : ℕ)
    (hb : prog.IsQueryBounded rem) (st0 : List (List Bool) × Option (List Bool)) :
    ((ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
      prog (st0, [])).map fun r => eRecPred K δ κ r.1 r.2.2) true ≤
        (rem : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by
  have h2δ : (0 : ℚ) < 2 * δ := by linarith
  induction hb generalizing st0 with
  | pure a n =>
    simp [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.pure_map, eRecPred, PMF.pure_apply]
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind, PMF.bind_apply]
      calc
        _ ≤ ∑' a, ProbComp.unifOracle m a * ((n : ℝ≥0∞) * (ε κ : ℝ≥0∞)) := by
          refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
          simpa [ProbOracleComp.runWith_eq_run_interpret] using ih a st0
        _ = (n : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | inr req =>
      rcases req with ⟨⟨⟩, π⟩
      rcases st0 with ⟨seen, target⟩
      simp only [Sum.elim_inr]
      rw [ProbOracleComp.runWith_eq_run_interpret]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_apply,
        ← ProbOracleComp.runWith_eq_run_interpret]
      dsimp only [StateT.run, probOracleSpec]
      change (∑' p : List Bool × TargetTrackState Sym,
        (ProbComp.eval (targetUnifHandler K κ msk f_κ j ((), π) ((seen, target), []))) p *
        ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
          (cont p.1) p.2).map fun r => eRecPred K δ κ r.1 r.2.2) true) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * (ε κ : ℝ≥0∞)
      rw [← PMF.bind_apply]
      conv_lhs =>
        arg 1
        arg 1
        arg 1
        unfold targetUnifHandler
      simp only [pmf_norm, PMF.bind_bind, PMF.bind_apply]
      -- Helper for non-target branch (no entry pushed): bounded by `n * ε κ ≤ (n + 1) * ε κ`.
      have hnonTgt (sKey : List Bool) (st' : List (List Bool) × Option (List Bool)) :
          (((K.prc.encode κ sKey).eval.bind fun c =>
            (K.model.run κ π c).eval.bind fun out =>
              (ProbOracleComp.runWith
                (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
                (cont (encList encSym out)) (st',
                  [])).map fun r => eRecPred K δ κ r.1 r.2.2) true) ≤
            ((n + 1 : ℕ) : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by
        simp only [PMF.bind_apply]
        calc
          _ ≤ ∑' c, (K.prc.encode κ sKey).eval c *
                ∑' out, (K.model.run κ π c).eval out * ((n : ℝ≥0∞) * (ε κ : ℝ≥0∞)) := by
            refine tsum_le_tsum fun c => mul_le_mul_right (tsum_le_tsum fun out =>
              mul_le_mul_right (ih (encList encSym out) st') _) _
          _ = (n : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by
            simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by
            exact mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ n)) _
      -- Helper for target branch (`c ← sampleList`, pushes `(out, c)`): bounded by `n * ε + ε`.
      have hTgt (st' : List (List Bool) × Option (List Bool)) :
          (((BitString.sampleList (K.prc.codeLen κ)).eval.bind fun c =>
            (K.model.run κ π c).eval.bind fun out =>
              (ProbOracleComp.runWith
                (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
                (cont (encList encSym out)) (st', [(out, c)])).map
                  fun r => eRecPred K δ κ r.1 r.2.2) true) ≤
            ((n + 1 : ℕ) : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by
        -- Rewrite `runWith ... (st', [(out, c)])` via `runWith_targetUnif_append`!
        have hsplit_entry (c : List Bool) (out : List Sym) :
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
              (cont (encList encSym out)) (st', [(out, c)])).map
                fun r => eRecPred K δ κ r.1 r.2.2) true ≤
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
              (cont (encList encSym out)) (st', [])).map fun r => eRecPred K δ κ r.1 r.2.2) true +
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
              (cont (encList encSym out)) (st', [])).map
                fun r => eRecEntry K δ κ r.1 (out, c)) true := by
          rw [← runWith_targetUnif_append K κ msk f_κ j (cont (encList encSym out)) st' [(out, c)],
            PMF.map_comp, PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
          refine tsum_le_tsum fun r => ?_
          have hor : eRecPred K δ κ r.1 (r.2.2 ++ [(out, c)]) =
              (eRecPred K δ κ r.1 r.2.2 || eRecEntry K δ κ r.1 (out, c)) := by
            simp [eRecPred, List.any_append]
          simp only [Function.comp_def, hor]
          cases eRecPred K δ κ r.1 r.2.2 <;> cases eRecEntry K δ κ r.1 (out, c) <;> simp
        -- Define the randomized channel `E out := (runWith (cont (enc out)) (st', [])).map
        -- Prod.fst`.
        let E : List Sym → PMF (List Sym) := fun out =>
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
            (cont (encList encSym out)) (st', [])).map Prod.fst
        have hrec_eq :
            (∑' c, (BitString.sampleList (K.prc.codeLen κ)).eval c *
              ∑' out, (K.model.run κ π c).eval out *
                ((ProbOracleComp.runWith
                  (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
                  (cont (encList encSym out)) (st', [])).map
                    fun r => eRecEntry K δ κ r.1 (out, c)) true) =
            (randRecoveryFailProb K.model K.randRecover δ κ π E : ℝ≥0∞) := by
          rw [coe_randRecoveryFailProb_ennreal]
          simp only [BitString.eval_sampleList, K.codeLen_eq, PMF.bind_apply, E, PMF.map_comp]
          congr 1; ext c; congr 1; congr 1; ext out; congr 1
          simp only [PMF.map_apply, Function.comp_def]
          congr 1; ext r
          have hiff : eRecEntry K δ κ r.1 (out, c) =
              decide (relHammingDist r.1 out < ENNReal.ofReal (δ : ℝ) ∧
                ¬ relHammingDist (K.randRecover.recover κ r.1) c <
                  ENNReal.ofReal ((2 * δ : ℚ) : ℝ)) := by
            apply Bool.eq_iff_iff.mpr
            simp only [eRecEntry, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              relHammingDistLtBool_eq_true_iff _ _ hδ]
            rw [← Bool.not_eq_true, relHammingDistLtBool_eq_true_iff _ _ h2δ]
          rw [hiff]
        rw [PMF.bind_apply]
        calc
          _ ≤ ∑' c, (BitString.sampleList (K.prc.codeLen κ)).eval c *
                ∑' out, (K.model.run κ π c).eval out *
                  (((ProbOracleComp.runWith
                      (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
                      (cont (encList encSym out)) (st', [])).map
                        fun r => eRecPred K δ κ r.1 r.2.2) true +
                    ((ProbOracleComp.runWith
                      (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
                      (cont (encList encSym out)) (st', [])).map
                        fun r => eRecEntry K δ κ r.1 (out, c)) true) := by
            refine tsum_le_tsum fun c => mul_le_mul_right ?_ _
            rw [PMF.bind_apply]
            exact tsum_le_tsum fun out => mul_le_mul_right (hsplit_entry c out) _
          _ = (∑' c, (BitString.sampleList (K.prc.codeLen κ)).eval c *
                ∑' out, (K.model.run κ π c).eval out *
                  ((ProbOracleComp.runWith
                    (fun q s => ProbComp.eval ((targetUnifHandler K κ msk f_κ j q).run s))
                    (cont (encList encSym out)) (st', [])).map
                      fun r => eRecPred K δ κ r.1 r.2.2) true) +
              (randRecoveryFailProb K.model K.randRecover δ κ π E : ℝ≥0∞) := by
            simp only [mul_add, tsum_add, hrec_eq]
          _ ≤ (n : ℝ≥0∞) * (ε κ : ℝ≥0∞) + (ε κ : ℝ≥0∞) := by
            refine add_le_add ?_ (ENNReal.coe_le_coe.mpr (hRec κ π E))
            calc
              _ ≤ ∑' c, (BitString.sampleList (K.prc.codeLen κ)).eval c *
                    ∑' out, (K.model.run κ π c).eval out * ((n : ℝ≥0∞) * (ε κ : ℝ≥0∞)) :=
                tsum_le_tsum fun c => mul_le_mul_right (tsum_le_tsum fun out =>
                  mul_le_mul_right (ih (encList encSym out) st') _) _
              _ = (n : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by
                simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ = ((n + 1 : ℕ) : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by
            push_cast; ring
      calc
        _ ≤ ∑' out', (K.model.sample κ π).eval out' * (((n + 1 : ℕ) : ℝ≥0∞) * (ε κ : ℝ≥0∞)) := by
          refine tsum_le_tsum fun out' => mul_le_mul_right ?_ _
          split_ifs
          · simpa only [← PMF.bind_apply, pmf_norm, PMF.bind_bind, PMF.pure_bind] using
              hnonTgt (K.prc.gen κ (K.prg (K.cprf.eval κ msk (K.classifier.classify κ out'))))
                (seen, target)
          · simpa only [← PMF.bind_apply, pmf_norm, PMF.bind_bind, PMF.pure_bind] using
              hTgt (seen, target)
          · simpa only [← PMF.bind_apply, pmf_norm, PMF.bind_bind, PMF.pure_bind] using
              hnonTgt (K.prc.gen κ (K.prg (K.cprf.eval κ msk (K.classifier.classify κ out'))))
                (seen, target)
          · simpa only [← PMF.bind_apply, pmf_norm, PMF.bind_bind, PMF.pure_bind] using
              hTgt (K.classifier.classify κ out' :: seen, some (K.classifier.classify κ out'))
          · simpa only [← PMF.bind_apply, pmf_norm, PMF.bind_bind, PMF.pure_bind] using
              hnonTgt (K.prc.gen κ (K.prg (K.cprf.eval κ msk (K.classifier.classify κ out'))))
                (K.classifier.classify κ out' :: seen, target)
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * (ε κ : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Step D1 (`prob_erec_negligible`, `main.tex:845–856`)**: in `G₂`, the randomness-recovery
failure event `E_rec` occurs with negligible probability. -/
private theorem prob_erec_negligible (K : ConstructionComponents encSym)
    (hPRCPseudo : K.prc.IsPseudorandom)
    {δ : ℚ} (hδ : 0 < δ)
    (hRec : K.model.AdmitsRandRecovery K.randRecover δ)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    (hQ_poly : PolynomiallyBounded Q)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv)
    (hQ_bound : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support,
        (adv κ dk).IsQueryBounded (Q κ)) :
    Negligible fun κ =>
      Game.succProbability (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ)) := by
  obtain ⟨ε_rec, hRecNeg, hRecBound⟩ := hRec
  have hprc_neg := hPRCPseudo (eRecPRCAdv K f δ Q adv) (isOraclePPT_eRecPRCAdv K hf_pt hQ_pt hadv)
  have hideal_le : ∀ κ, Game.succProbability
      (ProbComp.eval (K.prc.idealGame (eRecPRCAdv K f δ Q adv) κ)) ≤ (Q κ : ℝ≥0) * ε_rec κ := by
    intro κ
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, eval_eRecPRCAdv_ideal,
      ENNReal.coe_mul, ENNReal.coe_natCast, PMF.bind_apply]
    calc
      _ ≤ ∑' j, (PMF.uniformOfFintype (Fin (dyadicSize (Q κ))) j) *
            ((Q κ : ℝ≥0∞) * (ε_rec κ : ℝ≥0∞)) := by
        refine tsum_le_tsum fun j => mul_le_mul_right ?_ _
        by_cases hj : j.val < Q κ
        · simp only [hj, ite_true, PMF.bind_apply]
          calc
            _ ≤ ∑' msk, (K.cprf.gen κ).eval msk *
                  ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
                    ((Q κ : ℝ≥0∞) * (ε_rec κ : ℝ≥0∞)) := by
              refine tsum_le_tsum fun msk => ?_
              by_cases hmsk : msk ∈ (K.cprf.gen κ).eval.support
              · refine mul_le_mul_right (tsum_le_tsum fun dk => ?_) _
                by_cases hdk : dk ∈ (K.cprf.constrain κ msk (f κ)).eval.support
                · exact mul_le_mul_right (targetUnif_eRec_le K hδ hRecBound κ msk (f κ) j.val
                    (adv κ dk) (Q κ) (hQ_bound κ msk hmsk dk hdk) ([], none)) _
                · rw [PMF.mem_support_iff, not_not] at hdk; simp [hdk]
              · rw [PMF.mem_support_iff, not_not] at hmsk; simp [hmsk]
            _ = (Q κ : ℝ≥0∞) * (ε_rec κ : ℝ≥0∞) := by
              simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        · simp [hj, PMF.pure_apply]
      _ = (Q κ : ℝ≥0∞) * (ε_rec κ : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine negligible_of_le (hprc_neg.add (hRecNeg.polynomiallyBounded_mul hQ_poly)) fun κ => ?_
  have hdiff : Game.succProbability (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ)) ≤
      Game.advantage
        (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ))
        (ProbComp.eval (K.prc.idealGame (eRecPRCAdv K f δ Q adv) κ)) +
      Game.succProbability (ProbComp.eval (K.prc.idealGame (eRecPRCAdv K f δ Q adv) κ)) := by
    have h := Game.coe_advantage
      (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ))
      (ProbComp.eval (K.prc.idealGame (eRecPRCAdv K f δ Q adv) κ))
    have hle : (Game.succProbability
          (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ)) : ℝ) -
        (Game.succProbability
          (ProbComp.eval (K.prc.idealGame (eRecPRCAdv K f δ Q adv) κ)) : ℝ) ≤
        Game.advantage
          (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ))
          (ProbComp.eval (K.prc.idealGame (eRecPRCAdv K f δ Q adv) κ)) := by
      rw [h]; exact le_abs_self _
    exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_add]; linarith)
  exact hdiff.trans (add_le_add le_rfl (hideal_le κ))

/-! ### Step D2: Coupling `G₂` with `K.prc.robustGame (2 * δ) (robPRCAdv ...)` -/

private lemma eval_robPRCAdv_game (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (δ : ℚ) (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (K.prc.robustGame (2 * δ) (robPRCAdv K f Q adv) κ) =
      (K.prc.genKey κ).eval.bind fun sTgt =>
        (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun j =>
          if j.val < Q κ then
            (K.cprf.gen κ).eval.bind fun msk =>
              (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
                (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval ((targetParamHandler K κ msk (f κ) j.val sTgt q).run s))
                  (adv κ dk) (([], none), [])).map fun r =>
                    decide (relHammingDistSet (K.randRecover.recover κ r.1) (r.2.2.map Prod.snd) <
                        ENNReal.ofReal ((2 * δ : ℚ) : ℝ) ∧
                      K.prc.decode κ sTgt (K.randRecover.recover κ r.1) = false)
          else PMF.pure false := by
  simp only [SecretKeyPRC.eval_robustGame, robPRCAdv, eval_run_interpret_probComp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sTgt _ => ?_
  simp only [runWith_bind_unit, runWith_sample_unit, ProbComp.eval_sampleDyadicIndex,
    PMF.map_bind, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  simp only [Function.comp_def]
  by_cases hj : j.val < Q κ
  · simp only [hj, decide_true, ite_true, runWith_bind_unit, ProbOracleComp.runWith_pure,
      runWith_sample_unit, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
    rw [ProbOracleComp.runWith_run_interpret, PMF.bind_map]
    -- Couple `(targetOracleHandler + K.prc.robustHandler κ sTgt)` with `targetParamHandler`
    -- via invariant `τ = tlog.map Prod.snd`!
    let robOracle (q : Unit × List Bool) (p : TargetTrackState Sym × List (List Bool)) :
        PMF (List Bool × TargetTrackState Sym × List (List Bool)) :=
      (ProbOracleComp.runWith
        (fun q' τ => ProbComp.eval ((K.prc.robustHandler κ sTgt q').run τ))
        ((targetOracleHandler K κ msk (f κ) j.val q).run p.1) p.2).map
          fun ⟨⟨a, s'⟩, τ'⟩ => (a, s', τ')
    have hq_rob : ∀ (τ : List (List Bool)),
        ProbOracleComp.runWith
          (fun q' τ => ProbComp.eval ((K.prc.robustHandler κ sTgt q').run τ))
          (List.take (K.prc.codeLen κ) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) τ =
          (K.prc.encode κ sTgt).eval.map fun c => (c, c :: τ) := by
      intro τ
      rw [ProbOracleComp.runWith_eq_run_interpret]
      simp only [ProbOracleComp.query, OracleComp.interpret_map, OracleComp.interpret_query,
        OracleComp.sumHandler, StateT.run_map, PMF.monad_map_eq_map]
      change (ProbComp.eval ((K.prc.robustHandler κ sTgt ((), [])).run τ)).map _ = _
      rw [SecretKeyPRC.eval_robustHandler, PMF.map_comp, PMF.map, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      simp [Function.comp_def, List.take_of_length_le (le_of_eq (K.prc.encode_length κ sTgt c hc))]
    have hpres : ∀ q (p : TargetTrackState Sym × List (List Bool)), p.2 = p.1.2.map Prod.snd →
        ∀ a (p' : TargetTrackState Sym × List (List Bool)), (a, p') ∈ (robOracle q p).support →
          p'.2 = p'.1.2.map Prod.snd := by
      rintro ⟨⟨⟩, π⟩ ⟨⟨⟨seen, target⟩, tlog⟩, τ⟩ hinv a ⟨⟨⟨seen', target'⟩, tlog'⟩, τ'⟩ hmem
      dsimp only at hinv ⊢
      change (a, ((seen', target'), tlog'), τ') ∈
        ((ProbOracleComp.runWith _ (targetOracleHandler K κ msk (f κ) j.val ((), π)
          ((seen, target), tlog)) τ).map _).support at hmem
      unfold targetOracleHandler at hmem
      simp only [runWith_bind_unit, runWith_sample_unit, PMF.map_bind, PMF.bind_map,
        Function.comp_def, PMF.mem_support_bind_iff] at hmem
      obtain ⟨out', _, hmem1⟩ := hmem
      have hclose_no (sKey : List Bool) (st' : List (List Bool) × Option (List Bool))
          (h : (a, ((seen', target'), tlog'), τ') ∈
            ((ProbOracleComp.runWith
              (fun q' τ => ProbComp.eval ((K.prc.robustHandler κ sTgt q').run τ))
              (do
                let c ← ProbOracleComp.sample (K.prc.encode κ sKey)
                let out ← ProbOracleComp.sample (K.model.run κ π c)
                pure (encList encSym out, (st', tlog))) τ).map
              fun ⟨⟨a, s'⟩, τ'⟩ => (a, s', τ')).support) :
          τ' = tlog'.map Prod.snd := by
        simp only [runWith_bind_unit, ProbOracleComp.runWith_pure, runWith_sample_unit,
          PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
        obtain ⟨c, _, out, _, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
        exact hinv
      have hclose_yes (st' : List (List Bool) × Option (List Bool))
          (h : (a, ((seen', target'), tlog'), τ') ∈
            ((ProbOracleComp.runWith
              (fun q' τ => ProbComp.eval ((K.prc.robustHandler κ sTgt q').run τ))
              (do
                let c ← List.take (K.prc.codeLen κ) <$>
                  ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
                let out ← ProbOracleComp.sample (K.model.run κ π c)
                pure (encList encSym out, (st', (out, c) :: tlog))) τ).map
              fun ⟨⟨a, s'⟩, τ'⟩ => (a, s', τ')).support) :
          τ' = tlog'.map Prod.snd := by
        simp only [runWith_bind_unit, ProbOracleComp.runWith_pure, runWith_sample_unit, hq_rob,
          PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
        obtain ⟨c, _, out, _, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
        simp only [List.map_cons, hinv]
      by_cases h1 : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
      · simp only [h1, ite_true] at hmem1; exact hclose_no _ _ hmem1
      · simp only [h1] at hmem1
        by_cases h2 : (target == some (K.classifier.classify κ out')) = true
        · simp only [h2, ite_true] at hmem1; exact hclose_yes _ hmem1
        · simp only [h2] at hmem1
          by_cases h3 : seen.contains (K.classifier.classify κ out') = true
          · simp only [h3, ite_true] at hmem1; exact hclose_no _ _ hmem1
          · simp only [h3] at hmem1
            by_cases h4 : (seen.length == j.val) = true
            · simp only [h4, ite_true] at hmem1; exact hclose_yes _ hmem1
            · simp only [h4] at hmem1; exact hclose_no _ _ hmem1
    have hsim := ProbOracleComp.runWith_map_state_of_invariant
      (oracle := robOracle)
      (oracle' := fun q s => ProbComp.eval ((targetParamHandler K κ msk (f κ) j.val sTgt q).run s))
      (represent := Prod.fst)
      (invariant := fun p : TargetTrackState Sym × List (List Bool) => p.2 = p.1.2.map Prod.snd)
      (preserve := hpres)
      (step := by
        rintro ⟨⟨⟩, π⟩ ⟨⟨⟨seen, target⟩, tlog⟩, τ⟩ _
        change ((ProbOracleComp.runWith _ (targetOracleHandler K κ msk (f κ) j.val ((), π)
          ((seen, target), tlog)) τ).map _).map _ =
          ProbComp.eval (targetParamHandler K κ msk (f κ) j.val sTgt ((), π) ((seen, target), tlog))
        unfold targetOracleHandler
        rw [eval_targetParamHandler]
        simp only [runWith_bind_unit, runWith_sample_unit, PMF.map_comp, PMF.map_bind,
          PMF.bind_map, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
        split_ifs
        all_goals
          simp only [runWith_bind_unit, ProbOracleComp.runWith_pure, runWith_sample_unit, hq_rob,
            PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def])
      (program := adv κ dk) (s := ((([], none), []), [])) (hs := rfl)
    have hsupp_τ : ∀ p ∈ (ProbOracleComp.runWith robOracle (adv κ dk)
        ((([], none), []), [])).support, p.2.2 = p.2.1.2.map Prod.snd :=
      fun p hp => ProbOracleComp.runWith_invariant (oracle := robOracle)
        (invariant := fun s : TargetTrackState Sym × List (List Bool) => s.2 = s.1.2.map Prod.snd)
        hpres (adv κ dk) ((([], none), []), []) rfl p.1 p.2 hp
    have hproj := congrArg (PMF.map fun r =>
      decide (relHammingDistSet (K.randRecover.recover κ r.1) (r.2.2.map Prod.snd) <
          ENNReal.ofReal ((2 * δ : ℚ) : ℝ) ∧
        K.prc.decode κ sTgt (K.randRecover.recover κ r.1) = false)) hsim
    rw [← hproj, PMF.map_comp, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    simp only [Function.comp_def, PMF.pure_map, hsupp_τ r hr]
  · simp [hj, ProbOracleComp.runWith_pure, PMF.pure_map, relHammingDistSet_nil]

/-- **Step D2 (`targetFreshPRC_le_erec_add_prcRobust`, `main.tex:839–856`)**:
`Pr[G₂] ≤ Pr[E_rec in G₂] + Pr[PRC.robustGame (2 * δ) robPRCAdv]`. -/
private theorem targetFreshPRC_le_erec_add_prcRobust (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} {δ : ℚ} (hδ : 0 < δ) {Q : ℕ → ℕ}
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    Game.succProbability (ProbComp.eval (targetFreshPRCGame K f δ Q adv κ)) ≤
      Game.succProbability (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ)) +
      Game.succProbability (ProbComp.eval (K.prc.robustGame (2 * δ) (robPRCAdv K f Q adv) κ)) := by
  have h2δ : (0 : ℚ) < 2 * δ := by linarith
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
    eval_eRecPRCAdv_real, eval_robPRCAdv_game]
  simp only [eval_targetFreshPRCGame, eval_targetWithKeyGame, PMF.bind_apply]
  rw [← tsum_add]
  refine tsum_le_tsum fun sTgt => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rw [← tsum_add]
  refine tsum_le_tsum fun j => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases hj : j.val < Q κ
  · simp only [hj, ite_true, pmf_norm, eval_run_interpret_probComp, PMF.bind_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun msk => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    rw [← tsum_add]
    refine tsum_le_tsum fun dk => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    simp only [PMF.map_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun r => ?_
    simp only [PMF.pure_apply, eq_comm (a := true)]
    by_cases hwin : ((r.2.1.2 == some (K.classifier.classify κ r.1)) &&
        relHammingDistSetLtBool r.1 (r.2.2.map Prod.fst) δ &&
        !K.prc.decode κ sTgt (K.randRecover.recover κ r.1)) = true
    · simp only [hwin, ite_true, mul_one]
      by_cases hrec : eRecPred K δ κ r.1 r.2.2 = true
      · simp only [hrec, ite_true]; exact le_self_add
      · have hrecF : eRecPred K δ κ r.1 r.2.2 = false := Bool.eq_false_iff.mpr hrec
        simp only [hrecF, Bool.false_eq_true, ite_false, zero_add]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwin
        rcases hwin with ⟨⟨_, hdistSet⟩, hdec⟩
        rw [relHammingDistSetLtBool_eq_true_iff _ _ hδ, relHammingDistSet_lt_iff] at hdistSet
        obtain ⟨out, hout_mem, hdist⟩ := hdistSet
        rw [List.mem_map] at hout_mem
        obtain ⟨⟨out', c⟩, hmem, hout_eq⟩ := hout_mem
        dsimp only at hout_eq; subst hout_eq
        have hdB : relHammingDistLtBool r.1 out' δ = true :=
          (relHammingDistLtBool_eq_true_iff _ _ hδ).mpr hdist
        have hcB : relHammingDistLtBool (K.randRecover.recover κ r.1) c (2 * δ) = true := by
          by_contra hnot
          have hnotF : relHammingDistLtBool (K.randRecover.recover κ r.1) c (2 * δ) = false :=
            Bool.eq_false_iff.mpr hnot
          apply hrec
          simp only [eRecPred, eRecEntry, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨(out', c), hmem, hdB, hnotF⟩
        have hc_dist : relHammingDist (K.randRecover.recover κ r.1) c <
            ENNReal.ofReal ((2 * δ : ℚ) : ℝ) :=
          (relHammingDistLtBool_eq_true_iff _ _ h2δ).mp hcB
        have hprc_win : decide (relHammingDistSet (K.randRecover.recover κ r.1)
              (r.2.2.map Prod.snd) < ENNReal.ofReal ((2 * δ : ℚ) : ℝ) ∧
            K.prc.decode κ sTgt (K.randRecover.recover κ r.1) = false) = true := by
          rw [decide_eq_true_eq, relHammingDistSet_lt_iff]
          exact ⟨⟨c, List.mem_map.mpr ⟨(out', c), hmem, rfl⟩, hc_dist⟩, hdec⟩
        simp only [hprc_win, ite_true]; exact le_rfl
    · have hwinF := Bool.eq_false_iff.mpr hwin
      simp only [hwinF, Bool.false_eq_true, ite_false, mul_zero]; exact zero_le
  · simp [hj, pmf_norm, PMF.pure_apply]

end StepD

/-! ### Lemma 16: Adaptive Robustness of Construction 1 -/

/-- **Lemma 16 (`lemma:adaptive-robustness`, `main.tex:546, 790–860`)**: Construction 1 satisfies
unauthorized-generation adaptive robustness (`K.IsUnauthAdaptiveRobust δ`) against `δ`-fraction
corruptions whenever:
* `K.cprf` is adaptively secure with strictly increasing output length,
* `K.prg` is a pseudorandom generator,
* `K.prc` is pseudorandom and `(2 * δ)`-adaptively robust,
* `K.model` admits `δ`-robust randomness recovery `K.randRecover`, and
* `K.classifier` is `(1 - negl)`-consistent and `(δ, negl)`-adaptively adversarially robust. -/
theorem lemma_adaptive_robustness {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hPRCPseudo : K.prc.IsPseudorandom)
    {δ : ℚ} (hδ : 0 < δ)
    (hPRCRobust : K.prc.IsAdaptiveRobust (2 * δ))
    (hRec : K.model.AdmitsRandRecovery K.randRecover δ)
    {η : ℕ → ℝ≥0} (hCons : K.classifier.IsConsistent K.model η)
    (hConsNeg : Negligible fun κ => 1 - η κ)
    {ε_adv : ℕ → ℝ≥0} (hAdvRob : K.classifier.IsAdaptiveAdversariallyRobust K.model δ ε_adv)
    (hAdvNeg : Negligible ε_adv) :
    K.IsUnauthAdaptiveRobust δ := by
  intro f hf_pt hf_valid adv hadv
  obtain ⟨cm, dm, hmskLen⟩ := K.cprf.gen_ppt.length_le
  obtain ⟨cc, dc, hcskLen⟩ := K.cprf.constrain_ppt.length_le
  obtain ⟨cf, df, hfLen⟩ := hf_pt.polyBounded_length.exists_le
  obtain ⟨cq, dq, hqBounds⟩ := hadv.query_bounds
  let mskBound (κ : ℕ) : ℕ := cm * (κ + 1) ^ dm
  let fBound (κ : ℕ) : ℕ := cf * (κ + 1) ^ df
  let cskCap (κ : ℕ) : ℕ := cc * (2 * κ + 1 + (2 * mskBound κ + 1 + fBound κ) + 1) ^ dc
  let Q (κ : ℕ) : ℕ := cq * (κ + cskCap κ + 2) ^ dq
  have hQ_pt : ComputableInPolyTime Q encUnary encUnary := by
    dsimp only [Q, cskCap, mskBound, fBound]; polytime
  have hQ_poly : PolynomiallyBounded Q := by
    rw [polynomiallyBounded_iff_le]
    obtain ⟨c, d, h⟩ := hQ_pt.polyBounded_length.exists_le
    exact ⟨c, d, fun κ => by simpa [encUnary_apply, List.length_replicate] using h κ⟩
  have hdyad_poly : PolynomiallyBounded (fun κ => dyadicSize (Q κ)) :=
    dyadicSize_polynomiallyBounded.comp hQ_poly
  have hQ_bound : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support,
        (adv κ dk).IsQueryBounded (Q κ) := by
    intro κ msk hmsk dk hdk
    have h1 : msk.length ≤ mskBound κ := by
      simpa [mskBound, encUnary_apply, List.length_replicate,
        encBits_apply] using hmskLen κ msk hmsk
    have h2 : (f κ).length ≤ fBound κ := by
      simpa [fBound, encUnary_apply, List.length_replicate, encBits_apply] using hfLen κ
    have h3 : dk.length ≤
        cc * ((encPair encUnary (encPair encBits encBits) (κ, msk, f κ)).length + 1) ^ dc := by
      simpa [encBits_apply] using hcskLen (κ, msk, f κ) dk hdk
    have h4 : (encPair encUnary (encPair encBits encBits) (κ, msk, f κ)).length + 1 ≤
        2 * κ + 1 + (2 * mskBound κ + 1 + fBound κ) + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    have hdk_le : dk.length ≤ cskCap κ :=
      h3.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h4 dc))
    exact (hqBounds κ dk).1.mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  -- Assemble all four steps: A (E_flip), C1 (CPRF), C2 (PRG), D1 (E_rec), D2 (PRC robustness)!
  have hStepA := prob_eflip_negligible K hAdapt hPRG hOutMono hPRCPseudo hCons hConsNeg hδ
    hAdvRob hAdvNeg hf_pt hf_valid hadv
  have hStepC1 := targetGuess_to_targetRandCPRF K hAdapt hf_pt hf_valid (δ := δ) hQ_pt hadv
  have hStepC2 := targetRandCPRF_to_targetFreshPRC K hPRG hOutMono hf_pt (δ := δ) hQ_pt hadv
  have hStepD1 := prob_erec_negligible K hPRCPseudo hδ hRec hf_pt hQ_pt hQ_poly hadv hQ_bound
  have hStepD2 := hPRCRobust (robPRCAdv K f Q adv) (isOraclePPT_robPRCAdv K hf_pt hQ_pt hadv)
  have hP1_neg : Negligible fun κ =>
      Game.advantage (ProbComp.eval (targetGuessGame K f δ Q adv κ))
        (ProbComp.eval (targetRandCPRFGame K f δ Q adv κ)) +
      (Game.advantage (ProbComp.eval (targetRandCPRFGame K f δ Q adv κ))
        (ProbComp.eval (targetFreshPRCGame K f δ Q adv κ)) +
      (Game.succProbability (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ)) +
        Game.succProbability (ProbComp.eval (K.prc.robustGame (2 * δ) (robPRCAdv K f Q adv) κ)))) :=
    hStepC1.add (hStepC2.add (hStepD1.add hStepD2))
  refine negligible_of_le (hStepA.add (hP1_neg.polynomiallyBounded_mul hdyad_poly)) fun κ => ?_
  have hStepB := unauthRobust_le_targetGuess K hδ κ (hQ_bound κ)
  have hdiff : ∀ (g1 g2 : Game),
      Game.succProbability g1 ≤ Game.advantage g1 g2 + Game.succProbability g2 := by
    intro g1 g2
    have h := Game.coe_advantage g1 g2
    have hle : (Game.succProbability g1 : ℝ) - (Game.succProbability g2 : ℝ) ≤
        Game.advantage g1 g2 := by rw [h]; exact le_abs_self _
    exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_add]; linarith)
  have hP1_le : Game.succProbability (ProbComp.eval (targetGuessGame K f δ Q adv κ)) ≤
      Game.advantage (ProbComp.eval (targetGuessGame K f δ Q adv κ))
        (ProbComp.eval (targetRandCPRFGame K f δ Q adv κ)) +
      (Game.advantage (ProbComp.eval (targetRandCPRFGame K f δ Q adv κ))
        (ProbComp.eval (targetFreshPRCGame K f δ Q adv κ)) +
      (Game.succProbability (ProbComp.eval (K.prc.realGame (eRecPRCAdv K f δ Q adv) κ)) +
        Game.succProbability (ProbComp.eval (K.prc.robustGame (2 * δ) (robPRCAdv K f Q adv) κ)))) :=
    (hdiff _ _).trans (add_le_add le_rfl ((hdiff _ _).trans (add_le_add le_rfl
      (targetFreshPRC_le_erec_add_prcRobust K hδ adv κ))))
  exact hStepB.trans (add_le_add le_rfl (mul_le_mul_right hP1_le _))

/-- **Lemma 16 (full literal Definition 9 form, `main.tex:548–566, 790–860`)**: Construction 1
satisfies literal `ABWatermarkingScheme.IsFullAdaptiveRobust` over all logged generations `S`
whenever the unauthorized-generation hypotheses of `lemma_adaptive_robustness` hold together with
`K.NoAuthorizedFlip δ` (ruling out authorized-to-unauthorized perturbations via `dk_f`). -/
theorem lemma_adaptive_robustness_full {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hPRCPseudo : K.prc.IsPseudorandom)
    {δ : ℚ} (hδ : 0 < δ)
    (hPRCRobust : K.prc.IsAdaptiveRobust (2 * δ))
    (hRec : K.model.AdmitsRandRecovery K.randRecover δ)
    {η : ℕ → ℝ≥0} (hCons : K.classifier.IsConsistent K.model η)
    (hConsNeg : Negligible fun κ => 1 - η κ)
    {ε_adv : ℕ → ℝ≥0} (hAdvRob : K.classifier.IsAdaptiveAdversariallyRobust K.model δ ε_adv)
    (hAdvNeg : Negligible ε_adv)
    (hNoAuthFlip : K.NoAuthorizedFlip δ) :
    (abWatermarkScheme K).IsFullAdaptiveRobust K.classifier
      K.cprf.validPolicy K.cprf.evalPolicy δ := by
  have hUnauth := lemma_adaptive_robustness K hAdapt hPRG hOutMono hPRCPseudo hδ hPRCRobust hRec
    hCons hConsNeg hAdvRob hAdvNeg
  intro f hf_pt hf_valid adv hadv
  refine negligible_of_le ((hUnauth f hf_pt hf_valid adv hadv).add
    (hNoAuthFlip f hf_pt hf_valid adv hadv)) fun κ => ?_
  dsimp only [Pi.add_apply]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  -- Couple `fullRobustHandler` with `K.loggedGenHandler` via `S = log.map Prod.fst`.
  have hcouple (msk dk : List Bool) :
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []).map
          (fun p => (p.1, p.2.map Prod.fst)) =
      ProbOracleComp.runWith
        (fun q s => ProbComp.eval (((abWatermarkScheme K).fullRobustHandler κ msk q).run s))
        (adv κ dk) [] := by
    exact ProbOracleComp.runWith_map_state
      (oracle := fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s))
      (oracle' := fun q s =>
        ProbComp.eval (((abWatermarkScheme K).fullRobustHandler κ msk q).run s))
      (represent := fun log => log.map Prod.fst)
      (step := by
        rintro ⟨⟨⟩, π⟩ log
        change (ProbComp.eval (K.loggedGenHandler κ msk ((), π) log)).map _ =
          ProbComp.eval ((abWatermarkScheme K).fullRobustHandler κ msk ((), π) (log.map Prod.fst))
        simp only [ConstructionComponents.eval_loggedGenHandler,
          ABWatermarkingScheme.eval_fullRobustHandler, ConstructionComponents.toScheme_generate,
          ConstructionComponents.eval_generate, PMF.map_comp, Function.comp_def, List.map_cons])
      (program := adv κ dk) (s := [])
  simp only [ABWatermarkingScheme.eval_fullRobustGame, ConstructionComponents.toScheme_setup,
    ConstructionComponents.toScheme_issue,
    ConstructionComponents.eval_unauthRobustGame, ConstructionComponents.eval_authFlipGame,
    eval_run_interpret_probComp, PMF.map, Function.comp_def, PMF.bind_apply]
  rw [← tsum_add]
  refine tsum_le_tsum fun msk => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rw [← tsum_add]
  refine tsum_le_tsum fun dk => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  have hL : (∑' p, (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (((abWatermarkScheme K).fullRobustHandler κ msk q).run s))
      (adv κ dk) []) p *
      (PMF.pure (decide (K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ p.1) = false ∧
        relHammingDistSet p.1 p.2 < ENNReal.ofReal (δ : ℝ) ∧
        (abWatermarkScheme K).masterDetect κ msk p.1 = false))) true) =
      ∑' p, (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []) p *
        (PMF.pure (decide (K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ p.1) = false ∧
          relHammingDistSet p.1 (p.2.map Prod.fst) < ENNReal.ofReal (δ : ℝ) ∧
          (abWatermarkScheme K).masterDetect κ msk p.1 = false))) true := by
    rw [← PMF.bind_apply, ← hcouple msk dk, PMF.bind_map, PMF.bind_apply]
    rfl
  rw [hL, ← tsum_add]
  refine tsum_le_tsum fun p => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq,
    ConstructionComponents.toScheme_masterDetect]
  by_cases hwin : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ p.1) = false ∧
      relHammingDistSet p.1 (p.2.map Prod.fst) < ENNReal.ofReal (δ : ℝ) ∧
      K.masterDetect κ msk p.1 = false
  · rcases hwin with ⟨hpolF, hdistSet, hmd⟩
    simp only [hpolF, hdistSet, hmd, and_self]
    rw [relHammingDistSet_lt_iff] at hdistSet
    obtain ⟨out, hout_mem, hdist⟩ := hdistSet
    rw [List.mem_map] at hout_mem
    obtain ⟨⟨out', x⟩, hmem, hout_eq⟩ := hout_mem
    dsimp only at hout_eq; subst hout_eq
    cases hx : K.cprf.evalPolicy κ (f κ) x
    · have hunauth : relHammingDistSet p.1
          ((p.2.filter fun e => K.cprf.evalPolicy κ (f κ) e.2 == false).map Prod.fst) <
            ENNReal.ofReal (δ : ℝ) := by
        rw [relHammingDistSet_lt_iff]
        exact ⟨out', List.mem_map.mpr ⟨(out', x), List.mem_filter.mpr ⟨hmem, by simp [hx]⟩, rfl⟩,
          hdist⟩
      simp only [hunauth, and_self, ite_true]
      exact le_self_add
    · have hauth : relHammingDistSet p.1
          ((p.2.filter fun e => K.cprf.evalPolicy κ (f κ) e.2 == true).map Prod.fst) <
            ENNReal.ofReal (δ : ℝ) := by
        rw [relHammingDistSet_lt_iff]
        exact ⟨out', List.mem_map.mpr ⟨(out', x), List.mem_filter.mpr ⟨hmem, by simp [hx]⟩, rfl⟩,
          hdist⟩
      simp only [hauth, and_self, ite_true]
      exact le_add_self
  · simp only [hwin]; exact bot_le

end Papers.arxiv_2608_03174
