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

public import Papers.arxiv_2608_03174.EnvHop3
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive Robustness — Step A: Negligibility of Unauthorized Label Flip (`E_flip`)

Proves Step A of Lemma 16 (`lemma:adaptive-robustness`, `main.tex:805–859`): in Construction 1's
real logged watermarking environment (`env0Logged`), no uniform oracle-PPT adversary holding `dk_f`
can produce an output `out*` within relative Hamming distance `< δ` of an unauthorized generated
output `(out, x)` (`f(x) = 0`) whose classifier label flips (`Classifier(out*) ≠ x`), except with
negligible probability.

The proof combines:
1. Hops 1–3 (`env0_to_env3_logged_indistinguishable`): transfer `E_flip` from `Env` to `Env₃`.
2. Classifier consistency (`OutputClassifier.IsConsistent`) via
   `ProbOracleComp.toOuterMeasure_bad_le`:
   bound `E_incons` (`∃ (out, x) ∈ log, f(x) = 0 ∧ Classifier(out) ≠ x`) by `Q(κ) * (1 - η(κ))`.
3. Adaptive-prompt adversarial robustness (`OutputClassifier.IsAdaptiveAdversariallyRobust`):
   guess the witness query index `j ← sampleDyadicIndex (Q κ)` and forward query `j` to
   `oneTimeModelHandler`, bounding `E_adv` by `dyadicSize (Q κ) * ε_adv(κ)`.

## Main definitions

* `Papers.arxiv_2608_03174.eFlipPred`: polynomial-time Boolean predicate checking whether `out*`
  lies within relative Hamming distance `< δ` of an unauthorized logged output with a different
  generation label (`E_flip`).

## Main results

* `Papers.arxiv_2608_03174.prob_eflip_negligible`: `Pr_{Env}[E_flip]` is negligible.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section FlipBound

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-- Polynomial-time predicate for the unauthorized label-flip event `E_flip`: there exists an
unauthorized logged generation `(out, x)` (`f(x) = false`) with `relHammingDist outStar out < δ`
and `C(outStar) ≠ x`. -/
@[expose] def eFlipPred (K : ConstructionComponents encSym) (f : ℕ → List Bool) (δ : ℚ)
    (κ : ℕ) (_ : List Bool) (outStar : List Sym) (log : List (List Sym × List Bool)) : Bool :=
  log.any fun p =>
    (K.cprf.evalPolicy κ (f κ) p.2 == false) &&
      relHammingDistLtBool outStar p.1 δ &&
      (K.classifier.classify κ outStar != p.2)

theorem eFlipPred_eq_true_iff (K : ConstructionComponents encSym) (f : ℕ → List Bool) (δ : ℚ)
    (κ : ℕ) (dk : List Bool) (outStar : List Sym) (log : List (List Sym × List Bool)) :
    eFlipPred K f δ κ dk outStar log = true ↔
      ∃ p ∈ log, K.cprf.evalPolicy κ (f κ) p.2 = false ∧
        relHammingDistLtBool outStar p.1 δ = true ∧
        K.classifier.classify κ outStar ≠ p.2 := by
  change (log.any fun p => (K.cprf.evalPolicy κ (f κ) p.2 == false) &&
    relHammingDistLtBool outStar p.1 δ && (K.classifier.classify κ outStar != p.2)) = true ↔ _
  simp [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, and_assoc]

private theorem computableInPolyTime_eFlipPred (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) (δ : ℚ) :
    ComputableInPolyTime (fun p => eFlipPred K f δ p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) (encList encSym))
        (encList (encPair (encList encSym) encBits))) encBool := by
  let encIn := encPair (encPair (encPair encUnary encBits) (encList encSym))
    (encList (encPair (encList encSym) encBits))
  let encElem := encPair (encList encSym) encBits
  let Inp := ((ℕ × List Bool) × List Sym) × List (List Sym × List Bool)
  have hlog : ComputableInPolyTime (fun p : Inp => p.2) encIn (encList encElem) :=
    ComputableInPolyTime.snd (encPair (encPair encUnary encBits) (encList encSym)) (encList encElem)
  have htest : ComputableInPolyTime
      (fun q : Inp × (List Sym × List Bool) =>
        (K.cprf.evalPolicy q.1.1.1.1 (f q.1.1.1.1) q.2.2 == false) &&
          relHammingDistLtBool q.1.1.2 q.2.1 δ &&
          (K.classifier.classify q.1.1.1.1 q.1.1.2 != q.2.2))
      (encPair encIn encElem) encBool := by
    have hκ : ComputableInPolyTime (fun q : Inp × (List Sym × List Bool) => q.1.1.1.1)
        (encPair encIn encElem) encUnary := by dsimp only [encIn, encElem]; polytime
    have houtS : ComputableInPolyTime (fun q : Inp × (List Sym × List Bool) => q.1.1.2)
        (encPair encIn encElem) (encList encSym) := by dsimp only [encIn, encElem]; polytime
    have hout : ComputableInPolyTime (fun q : Inp × (List Sym × List Bool) => q.2.1)
        (encPair encIn encElem) (encList encSym) := by dsimp only [encIn, encElem]; polytime
    have hx : ComputableInPolyTime (fun q : Inp × (List Sym × List Bool) => q.2.2)
        (encPair encIn encElem) encBits := by dsimp only [encIn, encElem]; polytime
    have hpol : ComputableInPolyTime
        (fun q : Inp × (List Sym × List Bool) => K.cprf.evalPolicy q.1.1.1.1 (f q.1.1.1.1) q.2.2)
        (encPair encIn encElem) encBool :=
      K.cprf.evalPolicy_polyTime.comp (hκ.prod ((hf_pt.comp hκ).prod hx))
    have hpolF : ComputableInPolyTime
        (fun q : Inp × (List Sym × List Bool) =>
          K.cprf.evalPolicy q.1.1.1.1 (f q.1.1.1.1) q.2.2 == false)
        (encPair encIn encElem) encBool := by
      convert ComputableInPolyTime.bool_not.comp hpol using 1
      funext q
      simp only [Function.comp_apply]
      cases K.cprf.evalPolicy q.1.1.1.1 (f q.1.1.1.1) q.2.2 <;> rfl
    have hdist : ComputableInPolyTime
        (fun q : Inp × (List Sym × List Bool) => relHammingDistLtBool q.1.1.2 q.2.1 δ)
        (encPair encIn encElem) encBool :=
      (computableInPolyTime_relHammingDistLtBool encSym δ).comp (houtS.prod hout)
    have hcls : ComputableInPolyTime
        (fun q : Inp × (List Sym × List Bool) => K.classifier.classify q.1.1.1.1 q.1.1.2)
        (encPair encIn encElem) encBits :=
      K.classifier.classify_polyTime.comp (hκ.prod houtS)
    have hne : ComputableInPolyTime
        (fun q : Inp × (List Sym × List Bool) => K.classifier.classify q.1.1.1.1 q.1.1.2 != q.2.2)
        (encPair encIn encElem) encBool := ComputableInPolyTime.bne hcls hx
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hpolF.prod hdist)).prod hne)
  exact ComputableInPolyTime.anyWithInput hlog htest

/-- Indexed `Env₃` handler: records `(queryIndex, out, x)` alongside the query counter. -/
private noncomputable def env3IdxHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) :
    StateT (ℕ × List (ℕ × List Sym × List Bool)) ProbComp (List Bool) := fun (cnt, log) => do
  let out' ← K.model.sample κ req.2
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f x = true then do
    let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
    let c ← K.prc.encode κ s
    let out ← K.model.run κ req.2 c
    return (encList encSym out, (cnt + 1, (cnt, out, x) :: log))
  else do
    let out ← K.model.sample κ req.2
    return (encList encSym out, (cnt + 1, (cnt, out, x) :: log))

/-- Open handler for the 1-of-`Q` adaptive adversarial-robustness reduction: simulates `Env₃` on
all queries except query index `j` when unauthorized, which it forwards to the external
`oneTimeModelHandler` oracle. -/
private noncomputable def eAdvStepHandler (K : ConstructionComponents encSym)
    (outCap : ℕ → List Bool → ℕ) (κ : ℕ) (msk f : List Bool) (j : ℕ) (req : Unit × List Bool) :
    StateT ℕ (WordOracleComp Unit) (List Bool) := fun cnt => do
  let out' ← ProbOracleComp.sample (K.model.sample κ req.2)
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f x then do
    let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
    let c ← ProbOracleComp.sample (K.prc.encode κ s)
    let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
    return (encList encSym out, cnt + 1)
  else if cnt == j then do
    let encOut ← List.take (outCap κ req.2) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), req.2)
    return (encOut, cnt + 1)
  else do
    let out ← ProbOracleComp.sample (K.model.sample κ req.2)
    return (encList encSym out, cnt + 1)

/-- Adaptive adversarial-robustness adversary guessing `j ← sampleDyadicIndex (Q κ)`. -/
private noncomputable def eAdvAdversary (K : ConstructionComponents encSym)
    (outCap : ℕ → List Bool → ℕ) (f : ℕ → List Bool) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) :
    ℕ → List Bool → WordOracleComp Unit (List Sym) := fun κ _ => do
  let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q κ))
  if decide (j < Q κ) then do
    let msk ← ProbOracleComp.sample (K.cprf.gen κ)
    let dk ← ProbOracleComp.sample (K.cprf.constrain κ msk (f κ))
    let (outStar, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (eAdvStepHandler K outCap κ msk (f κ) j)) (adv κ dk)).run 0
    return outStar
  else
    return []

private abbrev EAdvCaller : Type := (((ℕ × List Bool) × ℕ) × List Bool) × List Bool
private abbrev encEAdvCaller : EAdvCaller ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBits

private theorem isOraclePPT_bind_pair {Operation α β γ : Type}
    [DecidableEq Operation] {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {first : α → WordOracleComp Operation β} {second : α × β → WordOracleComp Operation γ}
    (h1 : IsOraclePPTOn encA encB first)
    (h2 : IsOraclePPTOn (encPair encA encB) encC second) :
    IsOraclePPTOn encA encC (fun a => do let b ← first a; second (a, b)) :=
  h1.bind_with (second := fun a b => second (a, b)) h2

private lemma ennreal_tsum_finsetSum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [tsum_add, ih]

private theorem isOraclePPT_eAdvStepHandler (K : ConstructionComponents encSym)
    {outCap : ℕ → List Bool → ℕ}
    (houtCap_pt : ComputableInPolyTime (fun p : ℕ × List Bool => outCap p.1 p.2)
      (encPair encUnary encBits) encUnary)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) :
    IsOraclePPTOn (encHandlerCall encEAdvCaller encUnit encUnary) (encPair encBits encUnary)
      (fun ⟨caller, req, cnt⟩ =>
        eAdvStepHandler K outCap caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1)
          caller.1.1.2 req cnt) := by
  let Arg0 := EAdvCaller × (Unit × List Bool) × ℕ
  let inp0 : Arg0 ↪ List Bool := encPair encEAdvCaller (encPair (encPair encUnit encBits) encUnary)
  let Arg1 := Arg0 × List Sym
  let inp1 : Arg1 ↪ List Bool := encPair inp0 (encList encSym)
  have hκ0 : ComputableInPolyTime (fun p : Arg0 => p.1.1.1.1.1) inp0 encUnary := by
    dsimp only [inp0]; polytime
  have hπ0 : ComputableInPolyTime (fun p : Arg0 => p.2.1.2) inp0 encBits := by
    dsimp only [inp0]; polytime
  have hsample : IsOraclePPTOn (Operation := Unit) inp0 (encList encSym)
      (fun p : Arg0 => ProbOracleComp.sample (K.model.sample p.1.1.1.1.1 p.2.1.2)) :=
    (K.model.isPPTOn_sample.preprocess (hκ0.prod hπ0)).isOraclePPTOn
  have hκ1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.1.1.1) inp1 encUnary := by
    dsimp only [inp1, inp0]; polytime
  have hj1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.1.2) inp1 encUnary := by
    dsimp only [inp1, inp0]; polytime
  have hmsk1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.2) inp1 encBits := by
    dsimp only [inp1, inp0]; polytime
  have hπ1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.1.2) inp1 encBits := by
    dsimp only [inp1, inp0]; polytime
  have hcnt1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2) inp1 encUnary := by
    dsimp only [inp1, inp0]; polytime
  have hcls1 : ComputableInPolyTime (fun p : Arg1 => K.classifier.classify p.1.1.1.1.1.1 p.2)
      inp1 encBits :=
    K.classifier.classify_polyTime.comp (hκ1.prod (ComputableInPolyTime.snd inp0 (encList encSym)))
  have hpol1 : ComputableInPolyTime
      (fun p : Arg1 => K.cprf.evalPolicy p.1.1.1.1.1.1 (f p.1.1.1.1.1.1)
        (K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool :=
    K.cprf.evalPolicy_polyTime.comp (hκ1.prod ((hf_pt.comp hκ1).prod hcls1))
  have heq1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2 == p.1.1.1.1.2) inp1 encBool :=
    ComputableInPolyTime.unary_beq hcnt1 hj1
  -- Branch 1: authorized watermarked generation (closed ProbComp lifted to oracle)
  have hbrAuth : IsOraclePPTOn (Operation := Unit) inp1 (encPair encBits encUnary)
      (fun p : Arg1 => do
        let c ← ProbOracleComp.sample (K.prc.encode p.1.1.1.1.1.1
          (K.prc.gen p.1.1.1.1.1.1
            (K.prg (K.cprf.eval p.1.1.1.1.1.1 p.1.1.1.2
              (K.classifier.classify p.1.1.1.1.1.1 p.2)))))
        let out ← ProbOracleComp.sample (K.model.run p.1.1.1.1.1.1 p.1.2.1.2 c)
        return (encList encSym out, p.1.2.2 + 1)) := by
    let Core := ((ℕ × List Bool) × List Bool) × ℕ
    let encCore : Core ↪ List Bool :=
      encPair (encPair (encPair encUnary encBits) encBits) encUnary
    have hcore : IsPPTOn encCore (encPair encBits encUnary) (fun q : Core => do
        let c ← K.prc.encode q.1.1.1 q.1.2
        let out ← K.model.run q.1.1.1 q.1.1.2 c
        return (encList encSym out, q.2 + 1)) := by
      let enc00 := encPair encUnary encBits
      let enc01 := encPair enc00 encBits
      have hfst01 := ComputableInPolyTime.fst enc01 encUnary
      have hκc : ComputableInPolyTime (fun q : Core => q.1.1.1) encCore encUnary :=
        (ComputableInPolyTime.fst encUnary encBits).comp
          ((ComputableInPolyTime.fst enc00 encBits).comp hfst01)
      have hπc : ComputableInPolyTime (fun q : Core => q.1.1.2) encCore encBits :=
        (ComputableInPolyTime.snd encUnary encBits).comp
          ((ComputableInPolyTime.fst enc00 encBits).comp hfst01)
      have hsc : ComputableInPolyTime (fun q : Core => q.1.2) encCore encBits :=
        (ComputableInPolyTime.snd enc00 encBits).comp hfst01
      have hcntc : ComputableInPolyTime (fun q : Core => q.2) encCore encUnary :=
        ComputableInPolyTime.snd enc01 encUnary
      have henc : IsPPTOn encCore encBits (fun q : Core => K.prc.encode q.1.1.1 q.1.2) :=
        K.prc.encode_ppt.preprocess (hκc.prod hsc)
      have hfstCB := ComputableInPolyTime.fst encCore encBits
      have hrun : IsPPTOn (encPair encCore encBits) (encList encSym)
          (fun q : Core × List Bool => K.model.run q.1.1.1.1 q.1.1.1.2 q.2) :=
        K.model.run_ppt.preprocess
          ((hκc.comp hfstCB).prod
            ((hπc.comp hfstCB).prod (ComputableInPolyTime.snd encCore encBits)))
      have hout := ComputableInPolyTime.snd (encPair encCore encBits) (encList encSym)
      have hfstAll := ComputableInPolyTime.fst (encPair encCore encBits) (encList encSym)
      let encCBL := encPair (encPair encCore encBits) (encList encSym)
      have hcnt : ComputableInPolyTime
          (fun q : (Core × List Bool) × List Sym => q.1.1.2 + 1) encCBL encUnary :=
        ComputableInPolyTime.unary_add.comp
          (((hcntc.comp hfstCB).comp hfstAll).prod
            (ComputableInPolyTime.const (encIn := encCBL) (encOut := encUnary) 1))
      have hstep : IsPPTOn (encPair encCore encBits) (encPair encBits encUnary)
          (fun q : Core × List Bool => do
            let out ← K.model.run q.1.1.1.1 q.1.1.1.2 q.2
            return (encList encSym out, q.1.2 + 1)) := by
        simpa only [bind_pure_comp] using hrun.map_with
          (f := fun q out => (encList encSym out, q.1.2 + 1))
          (hout.encoding_comp.prod hcnt)
      exact henc.bind_with hstep
    have hs1 : ComputableInPolyTime (fun p : Arg1 => K.prc.gen p.1.1.1.1.1.1
        (K.prg (K.cprf.eval p.1.1.1.1.1.1 p.1.1.1.2 (K.classifier.classify p.1.1.1.1.1.1 p.2))))
        inp1 encBits :=
      K.prc.gen_polyTime.comp (hκ1.prod
        (K.prg_polyTime.comp (K.cprf.eval_polyTime.comp (hκ1.prod (hmsk1.prod hcls1)))))
    refine (hcore.preprocess (((hκ1.prod hπ1).prod hs1).prod hcnt1)).isOraclePPTOn.congr
      fun p State oracle s => ?_
    simp only [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_bind,
      OracleComp.interpret_pure]
  -- Branch 2: query external `oneTimeModelHandler`
  have hbrQuery : IsOraclePPTOn inp1 (encPair encBits encUnary) (fun p : Arg1 => do
      let encOut ← List.take (outCap p.1.1.1.1.1.1 p.1.2.1.2) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.1.2.1.2)
      return (encOut, p.1.2.2 + 1)) := by
    have hq : IsOraclePPTOn inp1 encBits (fun p : Arg1 =>
        List.take (outCap p.1.1.1.1.1.1 p.1.2.1.2) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.1.2.1.2)) :=
      IsOraclePPTOn.query_take () hπ1 (houtCap_pt.comp (hκ1.prod hπ1))
    have hret : ComputableInPolyTime (fun q : Arg1 × List Bool => (q.2, q.1.1.2.2 + 1))
        (encPair inp1 encBits) (encPair encBits encUnary) :=
      (ComputableInPolyTime.snd inp1 encBits).prod
        (ComputableInPolyTime.unary_add.comp
          ((hcnt1.comp (ComputableInPolyTime.fst inp1 encBits)).prod
            (ComputableInPolyTime.const (encIn := encPair inp1 encBits) (encOut := encUnary) 1)))
    simpa only [bind_pure_comp] using hq.map_with (f := fun p encOut => (encOut, p.1.2.2 + 1)) hret
  -- Branch 3: unwatermarked local model sample
  have hbrUnauth : IsOraclePPTOn (Operation := Unit) inp1 (encPair encBits encUnary)
      (fun p : Arg1 => do
        let out ← ProbOracleComp.sample (K.model.sample p.1.1.1.1.1.1 p.1.2.1.2)
        return (encList encSym out, p.1.2.2 + 1)) := by
    have hsamp : IsOraclePPTOn (Operation := Unit) inp1 (encList encSym)
        (fun p : Arg1 => ProbOracleComp.sample (K.model.sample p.1.1.1.1.1.1 p.1.2.1.2)) :=
      (K.model.isPPTOn_sample.preprocess (hκ1.prod hπ1)).isOraclePPTOn
    have hout := ComputableInPolyTime.snd inp1 (encList encSym)
    have hcnt : ComputableInPolyTime (fun q : Arg1 × List Sym => q.1.1.2.2 + 1)
        (encPair inp1 (encList encSym)) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((hcnt1.comp (ComputableInPolyTime.fst inp1 (encList encSym))).prod
          (ComputableInPolyTime.const (encIn := encPair inp1 (encList encSym))
            (encOut := encUnary) 1))
    simpa only [bind_pure_comp] using hsamp.map_with
      (f := fun p out => (encList encSym out, p.1.2.2 + 1)) (hout.encoding_comp.prod hcnt)
  have hstep1 := IsOraclePPTOn.cond hpol1 hbrAuth (IsOraclePPTOn.cond heq1 hbrQuery hbrUnauth)
  exact isOraclePPT_bind_pair (Operation := Unit) hsample hstep1

private theorem isOraclePPT_eAdvAdversary (K : ConstructionComponents encSym)
    {outCap : ℕ → List Bool → ℕ}
    (houtCap_pt : ComputableInPolyTime (fun p : ℕ × List Bool => outCap p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (houtCap_le : ∀ κ π c, c.length ≤ K.prc.codeLen κ →
      ∀ out ∈ (ProbComp.eval (K.model.run κ π c)).support,
        (encList encSym out).length ≤ outCap κ π)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    IsOraclePPT (encList encSym) (eAdvAdversary K outCap f Q adv) := by
  let enc0 := encPair encUnary encBits
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encBits
  have hsplit : IsOraclePPTOn (Operation := Unit) enc0 encUnary
      (fun p : ℕ × List Bool => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q p.1))) :=
    (isPPTOn_sampleDyadicIndex
      (hQ_pt.comp (ComputableInPolyTime.fst encUnary encBits))).isOraclePPTOn
  have hκ1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.1) enc1 encUnary := by
    dsimp only [enc1, enc0]; polytime
  have hcond1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < Q p.1.1)) enc1 encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd enc0 encUnary).prod
      (hQ_pt.comp hκ1))
  have hmsk : IsOraclePPTOn (Operation := Unit) enc1 encBits
      (fun p : (ℕ × List Bool) × ℕ => ProbOracleComp.sample (K.cprf.gen p.1.1)) :=
    (K.cprf.gen_ppt.preprocess hκ1).isOraclePPTOn
  have hκ2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ℕ) × List Bool => p.1.1.1)
      enc2 encUnary := by dsimp only [enc2, enc1, enc0]; polytime
  have hdk : IsOraclePPTOn (Operation := Unit) enc2 encBits
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
        ProbOracleComp.sample (K.cprf.constrain p.1.1.1 p.2 (f p.1.1.1))) :=
    (K.cprf.constrain_ppt.preprocess
      (hκ2.prod ((ComputableInPolyTime.snd enc1 encBits).prod (hf_pt.comp hκ2)))).isOraclePPTOn
  let resFn : EAdvCaller → List Bool → ℕ := fun caller π => outCap caller.1.1.1.1 π + 4
  have hres_pt : ComputableInPolyTime (fun p : EAdvCaller × List Bool => resFn p.1 p.2)
      (encPair encEAdvCaller encBits) encUnary := by
    have hκ : ComputableInPolyTime (fun p : EAdvCaller × List Bool => p.1.1.1.1.1)
        (encPair encEAdvCaller encBits) encUnary := by polytime
    have hcap := houtCap_pt.comp (hκ.prod (ComputableInPolyTime.snd encEAdvCaller encBits))
    dsimp only [resFn]; polytime
  have hsample_cap : ∀ κ π, ∀ out ∈ (ProbComp.eval (K.model.sample κ π)).support,
      (encList encSym out).length ≤ outCap κ π := by
    intro κ π out hout
    rw [GenerativeModel.eval_sample, PMF.mem_support_bind_iff] at hout
    obtain ⟨r, hr, hrun⟩ := hout
    exact houtCap_le κ π r (by rw [BitString.length_of_mem_support_uniformList hr, K.codeLen_eq])
      out hrun
  have hrun : IsOraclePPTOn encEAdvCaller (encPair (encList encSym) encUnary)
      (fun caller : EAdvCaller =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (eAdvStepHandler K outCap caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2))
          (adv caller.1.1.1.1 caller.2)).run 0) := by
    refine hadv.run_interpret_preprocess_open (operationEncoding := encUnit)
      (stateEncoding := encUnary)
      (prepare := fun caller : EAdvCaller => (caller.1.1.1.1, caller.2))
      (initial := fun _ => 0) (resources := resFn) (invariant := fun _ _ => True)
      (by polytime) (isOraclePPT_eAdvStepHandler K houtCap_pt hf_pt)
      (ComputableInPolyTime.const (encIn := encEAdvCaller) (encOut := encUnary) 0)
      (fun _ => trivial) hres_pt ?_
    rintro caller ⟨⟨⟩, π⟩ cnt _ ⟨reply, cnt'⟩ hmem
    unfold eAdvStepHandler at hmem
    supp_cases hmem with ⟨out', -, hmem1⟩
    have hfin : ∀ r : List Bool, r.length ≤ outCap caller.1.1.1.1 π →
        True ∧ r.length ≤ resFn caller π ∧
          (encUnary (cnt + 1)).length ≤ (encUnary cnt).length + resFn caller π := by
      intro r hr
      refine ⟨trivial, by dsimp only [resFn]; omega, ?_⟩
      simp only [encUnary_apply, List.length_replicate, resFn]; omega
    rcases hmem1 with ⟨_, c, hc, out, hout, rfl, rfl⟩ | ⟨_, hmem2⟩
    · have hc' := K.prc.encode_length _ _ c (by simpa [ProbComp.support_eval] using hc)
      have hout' : out ∈ (K.model.run caller.1.1.1.1 π c).eval.support := by
        simpa [ProbComp.support_eval] using hout
      exact hfin _ (houtCap_le caller.1.1.1.1 π c (le_of_eq hc') out hout')
    · rcases hmem2 with ⟨_, encOut, ⟨a, -, rfl⟩, rfl, rfl⟩ | ⟨_, out, hout, rfl, rfl⟩
      · exact hfin _ (List.length_take_le _ _)
      · exact hfin _ (hsample_cap _ _ out (by simpa [ProbComp.support_eval] using hout))
  have hrunOut : IsOraclePPTOn (encPair enc2 encBits) (encList encSym)
      (fun caller : EAdvCaller => do
        let (outStar, _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (eAdvStepHandler K outCap caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2))
          (adv caller.1.1.1.1 caller.2)).run 0
        return outStar) := by
    simpa only [bind_pure_comp] using hrun.map_with (f := fun _ r => r.1) (by polytime)
  have hbranchTrue := isOraclePPT_bind_pair (Operation := Unit) hmsk
    (isOraclePPT_bind_pair (Operation := Unit) hdk hrunOut)
  have hstep1 := IsOraclePPTOn.cond hcond1 hbranchTrue
    (ComputableInPolyTime.const (encIn := enc1) (encOut := encList encSym) []).isPPTOn.isOraclePPTOn
  refine ((isOraclePPT_bind_pair (Operation := Unit) hsplit hstep1).congr
    fun p State oracle s => ?_).isOraclePPT
  unfold eAdvAdversary
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨j, s1⟩ _ => ?_
  by_cases hlt : decide (j < Q p.1) = true
  · simp [hlt]
  · simp [hlt, ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_pure]

/-- Coupling between `eAdvStepHandler` + `oneTimeModelHandler` and `env3IdxHandler`: for any
fixed target index `j`, `oneTimeModelHandler`'s recorded `Option (List Sym)` state equals the
output logged at index `j` iff query `j` was unauthorized. -/
private lemma runWith_eAdvStep_couple (K : ConstructionComponents encSym)
    {outCap : ℕ → List Bool → ℕ}
    (houtCap_sample : ∀ κ π, ∀ out ∈ (ProbComp.eval (K.model.sample κ π)).support,
      (encList encSym out).length ≤ outCap κ π)
    (κ : ℕ) (msk f : List Bool) (j : ℕ) (prog : WordOracleComp Unit (List Sym)) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((env3IdxHandler K κ msk f q).run s)) prog (0, [])).map
        (fun ⟨outStar, cnt, log⟩ =>
          (outStar, (cnt, (log.find? fun e =>
            (e.1 == j) && (K.cprf.evalPolicy κ f e.2.2 == false)).map fun e => e.2.1))) =
    ProbOracleComp.runWith
      (fun q state =>
        (ProbOracleComp.runWith
          (fun q' st' =>
            ProbComp.eval ((OutputClassifier.oneTimeModelHandler K.model κ q').run st'))
          ((eAdvStepHandler K outCap κ msk f j q).run state.1) state.2).map
            fun ⟨⟨a, cnt'⟩, opt'⟩ => (a, cnt', opt'))
      prog (0, none) := by
  let pick (log : List (ℕ × List Sym × List Bool)) : Option (List Sym) :=
    (log.find? fun e => (e.1 == j) && (K.cprf.evalPolicy κ f e.2.2 == false)).map fun e => e.2.1
  have hsample_step : ∀ {γ : Type} (p : ProbComp γ) (st : Option (List Sym)),
      ProbOracleComp.runWith
        (fun q' st' => ProbComp.eval ((OutputClassifier.oneTimeModelHandler K.model κ q').run st'))
        (ProbOracleComp.sample p) st = (ProbComp.eval p).map (·, st) := by
    intro γ p st
    rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.sample,
      OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
    have hread := OracleComp.run_interpret_stateless (m := PMF) (oracle := ProbComp.unifOracle) p st
    have hlift : (fun q => OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
          (fun q' st' =>
            ProbComp.eval ((OutputClassifier.oneTimeModelHandler K.model κ q').run st')))
        (OracleComp.query (Sum.inl q))) =
        (fun q s => (fun a => (a, s)) <$> ProbComp.unifOracle q) := by
      funext q s
      simp only [OracleComp.interpret_query, OracleComp.sumHandler, StateT.lift,
        PMF.monad_map_eq_map, PMF.map, PMF.monad_bind_eq_bind]
      rfl
    rw [hlift]
    simpa only [ProbComp.eval, OracleComp.evalWith_eq_interpret, PMF.monad_map_eq_map] using hread
  refine ProbOracleComp.runWith_map_state_of_invariant
    (oracle := fun q s => ProbComp.eval ((env3IdxHandler K κ msk f q).run s))
    (oracle' := fun q state =>
      (ProbOracleComp.runWith
        (fun q' st' => ProbComp.eval ((OutputClassifier.oneTimeModelHandler K.model κ q').run st'))
        ((eAdvStepHandler K outCap κ msk f j q).run state.1) state.2).map
          fun ⟨⟨a, cnt'⟩, opt'⟩ => (a, cnt', opt'))
    (represent := fun (cnt, log) => (cnt, pick log))
    (invariant := fun (cnt, log) => ∀ e ∈ log, e.1 < cnt)
    (preserve := by
      rintro ⟨⟨⟩, π⟩ ⟨cnt, log⟩ hinv a ⟨cnt', log'⟩ hmem
      change (a, cnt', log') ∈ (ProbComp.eval (env3IdxHandler K κ msk f ((), π) (cnt, log))).support
        at hmem
      unfold env3IdxHandler at hmem
      simp only [pmf_norm, PMF.mem_support_bind_iff] at hmem
      obtain ⟨out', _, hmem1⟩ := hmem
      by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true
      · simp only [hpol, ite_true, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem1
        obtain ⟨_, _, _, _, _, rfl, rfl⟩ := hmem1
        intro e he; rcases List.mem_cons.mp he with rfl | he'
        · omega
        · exact Nat.lt_succ_of_lt (hinv e he')
      · have hpolF : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = false :=
          Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false, pmf_norm, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem1
        obtain ⟨_, _, _, rfl, rfl⟩ := hmem1
        intro e he; rcases List.mem_cons.mp he with rfl | he'
        · omega
        · exact Nat.lt_succ_of_lt (hinv e he'))
    (step := by
      rintro ⟨⟨⟩, π⟩ ⟨cnt, log⟩ hinv
      change (ProbComp.eval (env3IdxHandler K κ msk f ((), π) (cnt, log))).map _ =
        (ProbOracleComp.runWith _ (eAdvStepHandler K outCap κ msk f j ((), π) cnt) (pick log)).map _
      unfold env3IdxHandler eAdvStepHandler
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.map_bind, pmf_norm]
      have h1 := hsample_step (K.model.sample κ π) (pick log)
      rw [ProbOracleComp.runWith_eq_run_interpret] at h1
      rw [h1, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      simp only [Function.comp_def]
      by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true
      · have hpolF : (K.cprf.evalPolicy κ f (K.classifier.classify κ out') == false) = false := by
          simp [hpol]
        simp only [hpol, ite_true, OracleComp.interpret_bind, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          pmf_norm, PMF.map_bind]
        have h2 := hsample_step (K.prc.encode κ (K.prc.gen κ
          (K.prg (K.cprf.eval κ msk (K.classifier.classify κ out'))))) (pick log)
        rw [ProbOracleComp.runWith_eq_run_interpret] at h2
        rw [h2, PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
        simp only [Function.comp_def]
        have h3 := hsample_step (K.model.run κ π c) (pick log)
        rw [ProbOracleComp.runWith_eq_run_interpret] at h3
        rw [h3, PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
        simp only [Function.comp_def, pick, List.find?_cons, hpolF, Bool.and_false]
      · have hpolF : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = false :=
          Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false]
        by_cases hcj : cnt = j
        · subst hcj
          have hpick_none : pick log = none := by
            simp only [pick, Option.map_eq_none_iff, List.find?_eq_none]
            intro e he
            have hlt := hinv e he
            have hne : (e.1 == cnt) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
            simp [hne]
          rw [hpick_none]
          simp only [beq_self_eq_true, ite_true, ProbOracleComp.query, OracleComp.interpret_bind,
            OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
            OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure,
            PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure, pmf_norm,
            PMF.map_bind]
          change (K.model.sample κ π).eval.bind _ =
            (ProbComp.eval (OutputClassifier.oneTimeModelHandler K.model κ ((), π) none)).bind _
          rw [OutputClassifier.oneTimeModelHandler_none]
          simp only [pmf_norm, PMF.bind_bind]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
          have htake : List.take (outCap κ π) (encList encSym out) = encList encSym out :=
            List.take_of_length_le (houtCap_sample κ π out hout)
          simp only [htake, pick, List.find?_cons, beq_self_eq_true, hpolF, Bool.and_self,
            Option.map_some]
        · have hcjB : (cnt == j) = false := beq_false_of_ne hcj
          simp only [hcjB, Bool.false_eq_true, ite_false, OracleComp.interpret_bind,
            OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, pmf_norm, PMF.map_bind]
          have h2 := hsample_step (K.model.sample κ π) (pick log)
          rw [ProbOracleComp.runWith_eq_run_interpret] at h2
          rw [h2, PMF.bind_map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
          simp only [Function.comp_def, pick, List.find?_cons, hcjB, Bool.false_and])
    (program := prog) (s := (0, [])) (hs := by simp)

/-- **Step A (`prob_eflip_negligible`)**: in Construction 1's real logged watermarking environment,
the unauthorized label-flip event `E_flip` occurs with negligible probability. -/
theorem prob_eflip_negligible (K : ConstructionComponents encSym)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hPRCPseudo : K.prc.IsPseudorandom)
    {η : ℕ → ℝ≥0} (hCons : K.classifier.IsConsistent K.model η)
    (hConsNeg : Negligible fun κ => 1 - η κ)
    {δ : ℚ} (hδ : 0 < δ)
    {ε_adv : ℕ → ℝ≥0} (hAdvRob : K.classifier.IsAdaptiveAdversariallyRobust K.model δ ε_adv)
    (hAdvNeg : Negligible ε_adv)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    (hf_valid : ∀ κ, K.cprf.validPolicy κ (f κ) = true)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    Negligible fun κ =>
      Game.succProbability (ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ)) := by
  have h03 := env0_to_env3_logged_indistinguishable K hAdapt hPRG hOutMono hPRCPseudo
    hf_pt hf_valid hadv (computableInPolyTime_eFlipPred K hf_pt δ)
  obtain ⟨outCap, houtCap_pt, houtCap_le⟩ := exists_modelRun_outCap K
  have houtCap_sample : ∀ κ π, ∀ out ∈ (ProbComp.eval (K.model.sample κ π)).support,
      (encList encSym out).length ≤ outCap κ π := by
    intro κ π out hout
    rw [GenerativeModel.eval_sample, PMF.mem_support_bind_iff] at hout
    obtain ⟨r, hr, hrun⟩ := hout
    exact houtCap_le κ π r (by rw [BitString.length_of_mem_support_uniformList hr, K.codeLen_eq])
      out hrun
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
      simpa [mskBound, encUnary_apply, List.length_replicate, encBits_apply] using
        hmskLen κ msk hmsk
    have h2 : (f κ).length ≤ fBound κ := by
      simpa [fBound, encUnary_apply, List.length_replicate, encBits_apply] using hfLen κ
    have h3 : dk.length ≤
        cc * ((encPair encUnary (encPair encBits encBits) (κ, msk, f κ)).length + 1) ^ dc := by
      simpa [encBits_apply] using hcskLen (κ, msk, f κ) dk hdk
    have h4 : (encPair encUnary (encPair encBits encBits) (κ, msk, f κ)).length + 1 ≤
        2 * κ + 1 + (2 * mskBound κ + 1 + fBound κ) + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]; omega
    have hdk_le : dk.length ≤ cskCap κ :=
      h3.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h4 dc))
    exact (hqBounds κ dk).1.mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  -- Step 2 & 3: bound `Pr_{Env₃}[E_flip] ≤ Q κ * (1 - η κ) + dyadicSize (Q κ) * ε_adv κ`
  have h3_bound : ∀ κ,
      Game.succProbability (ProbComp.eval (env3Logged K f adv (eFlipPred K f δ) κ)) ≤
        (Q κ : ℝ≥0) * (1 - η κ) + (dyadicSize (Q κ) : ℝ≥0) * ε_adv κ := by
    intro κ
    -- First show `env3Logged` equals the unindexed projection of `env3IdxHandler`.
    have hidx_eq : ∀ msk dk,
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
          (adv κ dk) (0, [])).map (fun p => (p.1, p.2.2.map Prod.snd)) =
        ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((env3Handler K κ msk (f κ) q).run s)) (adv κ dk) [] := by
      intro msk dk
      exact ProbOracleComp.runWith_map_state
        (oracle := fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
        (oracle' := fun q s => ProbComp.eval ((env3Handler K κ msk (f κ) q).run s))
        (represent := fun (_, log) => log.map Prod.snd)
        (step := by
          rintro ⟨⟨⟩, π⟩ ⟨cnt, log⟩
          change (ProbComp.eval (env3IdxHandler K κ msk (f κ) ((), π) (cnt, log))).map _ =
            ProbComp.eval (env3Handler K κ msk (f κ) ((), π) (log.map Prod.snd))
          unfold env3IdxHandler
          rw [eval_env3Handler]
          simp only [pmf_norm, PMF.map_bind]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
          by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true <;>
            simp [hpol, pmf_norm, PMF.map])
        (program := adv κ dk) (s := (0, []))
    -- Step 2a: bound `E_incons` on `env3IdxHandler` for each `(msk, dk)` in support
    have hincons_le : ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
        ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support,
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
            (adv κ dk) (0, [])).toOuterMeasure
              {p | ∃ e ∈ p.2.2, K.cprf.evalPolicy κ (f κ) e.2.2 = false ∧
                K.classifier.classify κ e.2.1 ≠ e.2.2} ≤
            (((Q κ : ℝ≥0) * (1 - η κ) : ℝ≥0) : ℝ≥0∞) := by
      intro msk hmsk dk hdk
      let bad (s : ℕ × List (ℕ × List Sym × List Bool)) : Prop :=
        ∃ e ∈ s.2, K.cprf.evalPolicy κ (f κ) e.2.2 = false ∧ K.classifier.classify κ e.2.1 ≠ e.2.2
      have hbad := ProbOracleComp.toOuterMeasure_bad_le
        (handler := fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
        (bad := bad) (cost := fun _ => 1) (budget := fun _ => ((1 - η κ : ℝ≥0) : ℝ≥0∞)) (δ := 0)
        (hstep := by
          rintro ⟨⟨⟩, π⟩ ⟨cnt, log⟩ hgood
          simp only [Nat.cast_one, one_mul]
          change (ProbComp.eval (env3IdxHandler K κ msk (f κ) ((), π) (cnt, log))).toOuterMeasure
            {x | bad x.2} ≤ _
          have hsub : (ProbComp.eval (env3IdxHandler K κ msk (f κ) ((), π) (cnt,
            log))).toOuterMeasure
              {x | bad x.2} ≤
              ((K.model.sample κ π).eval.bind fun out' =>
                (K.model.sample κ π).eval.map fun out =>
                  decide (K.classifier.classify κ out ≠ K.classifier.classify κ out')) true := by
            rw [PMF.toOuterMeasure_apply]
            have hle_map : ∀ p : PMF (List Bool × ℕ × List (ℕ × List Sym × List Bool)),
                ∑' x, ({x | bad x.2}).indicator p x =
                  (p.map fun x => decide (bad x.2)) true := by
              intro p; rw [PMF.map_apply]; congr 1; ext x
              by_cases hx : bad x.2 <;> simp [Set.indicator, hx]
            rw [hle_map]
            unfold env3IdxHandler
            simp only [pmf_norm, PMF.map_bind, PMF.bind_apply]
            refine tsum_le_tsum fun out' => mul_le_mul_right ?_ _
            by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
            · have hnotbad : ∀ out, ¬ bad (cnt +
              1, (cnt, out, K.classifier.classify κ out') :: log) := by
                rintro out ⟨e, he, hpf, hne⟩
                rcases List.mem_cons.mp he with rfl | he'
                · exact Bool.noConfusion (hpol.symm.trans hpf)
                · exact hgood ⟨e, he', hpf, hne⟩
              simp [hpol, hnotbad, pmf_norm, PMF.map_bind, PMF.map_apply]
            · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
                Bool.eq_false_iff.mpr hpol
              simp only [hpolF, Bool.false_eq_true, ite_false, pmf_norm, PMF.map_bind,
                PMF.bind_apply]
              refine tsum_le_tsum fun out => mul_le_mul_right ?_ _
              by_cases hne : K.classifier.classify κ out ≠ K.classifier.classify κ out'
              · simp only [PMF.pure_apply, eq_comm (a := true)]
                split_ifs <;> simp_all
              · have hnotbad : ¬ bad (cnt +
                1, (cnt, out, K.classifier.classify κ out') :: log) := by
                  rintro ⟨e, he, hpf, hne'⟩
                  rcases List.mem_cons.mp he with rfl | he'
                  · exact hne hne'
                  · exact hgood ⟨e, he', hpf, hne'⟩
                simp [hnotbad, PMF.pure_apply]
          rw [← Game.coe_succProbability_ennreal] at hsub
          exact hsub.trans
            (ENNReal.coe_le_coe.mpr (K.classifier.inconsistencyProb_le K.model hCons κ π)))
        (hgrow := fun _ _ _ _ _ _ => by simp)
        (hn := hQ_bound κ msk hmsk dk hdk) (hk := hQ_bound κ msk hmsk dk hdk)
        (s := (0, []))
        (hs := by simp [bad])
      simpa only [mul_zero, add_zero, ENNReal.coe_mul, ENNReal.coe_natCast] using hbad
    -- Step 2b: bound `E_adv` by `dyadicSize (Q κ) * Pr[adaptiveAdvRobustGame (eAdvAdversary)]`
    have hadv_prob := hAdvRob (eAdvAdversary K outCap f Q adv)
      (isOraclePPT_eAdvAdversary K houtCap_pt houtCap_le hf_pt hQ_pt hadv) κ
    -- Expand `adaptiveAdvRobustGame (eAdvAdversary ...)` using `runWith_eAdvStep_couple`!
    have hgame_eq : ProbComp.eval (K.classifier.adaptiveAdvRobustGame K.model δ
        (eAdvAdversary K outCap f Q adv) κ) =
        (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun j =>
          if j.val < Q κ then
            (K.cprf.gen κ).eval.bind fun msk =>
              (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
                (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
                  (adv κ dk) (0, [])).map fun ⟨outStar, _, log⟩ =>
                    match (log.find? fun e =>
                        (e.1 == j.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
                          fun e => e.2.1 with
                    | none => false
                    | some m => decide (K.classifier.classify κ outStar ≠
                      K.classifier.classify κ m ∧
                        relHammingDist outStar m < ENNReal.ofReal (δ : ℝ))
          else PMF.pure false := by
      have hsample_oneTime : ∀ {γ : Type} (p : ProbComp γ) (st : Option (List Sym)),
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
              (fun q' st' =>
                ProbComp.eval ((OutputClassifier.oneTimeModelHandler K.model κ q').run st')))
            (ProbOracleComp.sample p)).run st = (ProbComp.eval p).map (·, st) := by
        intro γ p st
        rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret,
          OracleComp.interpret_interpret]
        have hread := OracleComp.run_interpret_stateless (m := PMF) (oracle := ProbComp.unifOracle)
          p st
        have hlift : (fun q => OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
              (fun q' st' =>
                ProbComp.eval ((OutputClassifier.oneTimeModelHandler K.model κ q').run st')))
            (OracleComp.query (Sum.inl q))) =
            (fun q s => (fun a => (a, s)) <$> ProbComp.unifOracle q) := by
          funext q s
          simp only [OracleComp.interpret_query, OracleComp.sumHandler, StateT.lift,
            PMF.monad_map_eq_map, PMF.map, PMF.monad_bind_eq_bind]
          rfl
        rw [hlift]
        simpa only [ProbComp.eval, OracleComp.evalWith_eq_interpret, PMF.monad_map_eq_map]
          using hread
      simp only [OutputClassifier.eval_adaptiveAdvRobustGame, eAdvAdversary,
        eval_run_interpret_probComp]
      rw [ProbOracleComp.runWith_eq_run_interpret]
      simp only [OracleComp.interpret_bind, StateT.run_bind, hsample_oneTime,
        ProbComp.eval_sampleDyadicIndex, PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
      simp only [Function.comp_def]
      by_cases hj : j.val < Q κ
      · simp only [hj, decide_true, ite_true, OracleComp.interpret_bind, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, hsample_oneTime, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_map, PMF.bind_bind, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
        refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
        rw [← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_run_interpret,
          PMF.bind_map, ← runWith_eAdvStep_couple K houtCap_sample κ msk (f κ) j.val (adv κ dk),
          PMF.bind_map]
        simp only [Function.comp_def, PMF.pure_bind, PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
        cases (x.2.2.find? fun e =>
            (e.1 == j.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
              fun e => e.2.1 <;>
          simp [pmf_norm]
      · simp only [hj, decide_false, Bool.false_eq_true, ite_false, OracleComp.interpret_pure,
          StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind, pmf_norm]
    -- Show every entry in `env3IdxHandler` log has `e.1 < Q κ` and distinct indices (`Nodup`).
    have hidx_nodup : ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
        ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support,
          ∀ p ∈ (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
            (adv κ dk) (0, [])).support,
            (∀ e ∈ p.2.2, e.1 < Q κ) ∧ (p.2.2.map Prod.fst).Nodup := by
      intro msk hmsk dk hdk
      have hgen : ∀ (prog : WordOracleComp Unit (List Sym)) (rem cnt : ℕ)
          (log : List (ℕ × List Sym × List Bool)),
          prog.IsQueryBounded rem →
          (∀ e ∈ log, e.1 < cnt) → (log.map Prod.fst).Nodup →
          ∀ p ∈ (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
            prog (cnt, log)).support,
            (∀ e ∈ p.2.2, e.1 < cnt + rem) ∧ (p.2.2.map Prod.fst).Nodup := by
        intro prog rem cnt log hb
        induction hb generalizing cnt log with
        | pure a n =>
          intro hlt hnd p hp
          simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure,
            StateT.run_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hp
          subst hp
          exact ⟨fun e he => Nat.lt_of_lt_of_le (hlt e he) (Nat.le_add_right _ _), hnd⟩
        | liftBind q cont n hcont ih =>
          intro hlt hnd p hp
          cases q with
          | inl m =>
            simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
              OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
              PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
              PMF.mem_support_bind_iff] at hp
            obtain ⟨a, _, hp'⟩ := hp
            have h := ih a cnt log hlt hnd p
              (by simpa [ProbOracleComp.runWith_eq_run_interpret] using hp')
            simpa using h
          | inr req =>
            simp only [Sum.elim_inr]
            simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
              OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
              PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hp
            obtain ⟨⟨a, cnt1, log1⟩, hstep, hp'⟩ := hp
            change (a, cnt1, log1) ∈ (ProbComp.eval (env3IdxHandler K κ msk (f κ) req (cnt,
              log))).support
              at hstep
            unfold env3IdxHandler at hstep
            simp only [pmf_norm, PMF.mem_support_bind_iff] at hstep
            obtain ⟨out', _, hstep1⟩ := hstep
            have hcons_ok : ∀ out x,
                (∀ e ∈ (cnt, out, x) :: log, e.1 < cnt + 1) ∧
                  (((cnt, out, x) :: log).map Prod.fst).Nodup := by
              intro out x
              refine ⟨fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · omega
                · exact Nat.lt_succ_of_lt (hlt e he'), ?_⟩
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, hnd⟩
              obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
              have hlt_e : e.1 < cnt := hlt e he
              dsimp only at heq
              omega
            by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
            · simp only [hpol, ite_true, pmf_norm, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep1
              obtain ⟨_, _, out, _, rfl, rfl, rfl⟩ := hstep1
              obtain ⟨hlt1, hnd1⟩ := hcons_ok out (K.classifier.classify κ out')
              have h := ih (encList encSym out) (cnt + 1) _ hlt1 hnd1 p
                (by simpa [ProbOracleComp.runWith_eq_run_interpret] using hp')
              exact ⟨fun e he => by have := h.1 e he; omega, h.2⟩
            · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
                Bool.eq_false_iff.mpr hpol
              simp only [hpolF, Bool.false_eq_true, ite_false, pmf_norm, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep1
              obtain ⟨out, _, rfl, rfl, rfl⟩ := hstep1
              obtain ⟨hlt1, hnd1⟩ := hcons_ok out (K.classifier.classify κ out')
              have h := ih (encList encSym out) (cnt + 1) _ hlt1 hnd1 p
                (by simpa [ProbOracleComp.runWith_eq_run_interpret] using hp')
              exact ⟨fun e he => by have := h.1 e he; omega, h.2⟩
      simpa using hgen (adv κ dk) (Q κ) 0 [] (hQ_bound κ msk hmsk dk hdk) (by simp) (by simp)
    -- Combine via ENNReal pointwise indicator inequality!
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
    have hflip_eq : ProbComp.eval (env3Logged K f adv (eFlipPred K f δ) κ) true =
        ∑' msk, (K.cprf.gen κ).eval msk *
          ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
            ∑' p, (ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
              (adv κ dk) (0, [])) p *
              if eFlipPred K f δ κ dk p.1 (p.2.2.map Prod.snd) = true then 1 else 0 := by
      simp only [eval_env3Logged, eval_run_interpret_probComp]
      rw [PMF.bind_apply]
      congr 1; ext msk; congr 1
      rw [PMF.bind_apply]
      congr 1; ext dk; congr 1
      rw [← hidx_eq msk dk, PMF.bind_map, PMF.bind_apply]
      congr 1; ext p
      simp only [Function.comp_def, PMF.pure_apply, eq_comm (a := true)]
    rw [hflip_eq]
    -- Split the indicator into `E_incons` + `∑_{j : Fin (dyadicSize (Q κ))} E_adv(j)`!
    have hpt_le : ∀ msk ∈ (K.cprf.gen κ).eval.support,
        ∀ dk ∈ (K.cprf.constrain κ msk (f κ)).eval.support,
        ∀ p ∈ (ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
          (adv κ dk) (0, [])).support,
        (if eFlipPred K f δ κ dk p.1 (p.2.2.map Prod.snd) = true then (1 : ℝ≥0∞) else 0) ≤
          (if ∃ e ∈ p.2.2, K.cprf.evalPolicy κ (f κ) e.2.2 = false ∧
              K.classifier.classify κ e.2.1 ≠ e.2.2 then 1 else 0) +
          ∑ j : Fin (dyadicSize (Q κ)),
            if j.val < Q κ ∧
              (match (p.2.2.find? fun e =>
                  (e.1 == j.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
                    fun e => e.2.1 with
              | none => false
              | some m => decide (K.classifier.classify κ p.1 ≠ K.classifier.classify κ m ∧
                  relHammingDist p.1 m < ENNReal.ofReal (δ : ℝ))) = true
            then 1 else 0 := by
      intro msk hmsk dk hdk p hp
      by_cases hf : eFlipPred K f δ κ dk p.1 (p.2.2.map Prod.snd) = true
      · simp only [hf, ite_true]
        by_cases hinc : ∃ e ∈ p.2.2, K.cprf.evalPolicy κ (f κ) e.2.2 = false ∧
            K.classifier.classify κ e.2.1 ≠ e.2.2
        · simp only [hinc, ite_true]; exact le_self_add
        · simp only [hinc, ite_false, zero_add]
          simp only [eFlipPred, List.any_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq,
            bne_iff_ne] at hf
          obtain ⟨⟨out, x⟩, ⟨⟨idx, out', x'⟩, he, heq⟩, ⟨hpf, hdistB⟩, hne⟩ := hf
          dsimp only at heq hpf hdistB hne
          injection heq with hout_eq hx_eq
          subst hout_eq; subst hx_eq
          have hdist : relHammingDist p.1 out' < ENNReal.ofReal (δ : ℝ) :=
            (relHammingDistLtBool_eq_true_iff p.1 out' hδ).mp hdistB
          have hceq : K.classifier.classify κ out' = x' := by
            by_contra hne'
            exact hinc ⟨(idx, out', x'), he, hpf, hne'⟩
          obtain ⟨hltQ, hnd⟩ := hidx_nodup msk hmsk dk hdk p hp
          have heQ : idx < Q κ := hltQ (idx, out', x') he
          let j0 : Fin (dyadicSize (Q κ)) := ⟨idx, lt_trans heQ (lt_dyadicSize (Q κ))⟩
          have huniq : ∀ (L : List (ℕ × List Sym × List Bool))
              (a b : ℕ × List Sym × List Bool),
              (L.map Prod.fst).Nodup → a ∈ L → b ∈ L → b.1 = a.1 → b = a := by
            intro L a b hndL ha hb heq1
            induction L with
            | nil => cases ha
            | cons hd tl ih =>
              rw [List.map_cons, List.nodup_cons] at hndL
              rcases List.mem_cons.mp ha with rfl | ha_tl <;>
                rcases List.mem_cons.mp hb with rfl | hb_tl
              · rfl
              · exact absurd (List.mem_map.mpr ⟨b, hb_tl, heq1⟩) hndL.1
              · exact absurd (List.mem_map.mpr ⟨a, ha_tl, heq1.symm⟩) hndL.1
              · exact ih hndL.2 ha_tl hb_tl
          have hfind : p.2.2.find? (fun e' =>
              (e'.1 == j0.val) && (K.cprf.evalPolicy κ (f κ) e'.2.2 == false)) =
              some (idx, out', x') := by
            cases hres : p.2.2.find? (fun e' =>
                (e'.1 == j0.val) && (K.cprf.evalPolicy κ (f κ) e'.2.2 == false)) with
            | none =>
              have hfalse := List.find?_eq_none.mp hres (idx, out', x') he
              simp [j0, hpf] at hfalse
            | some e' =>
              have he'mem := List.mem_of_find?_eq_some hres
              have he'pred := List.find?_some hres
              simp only [Bool.and_eq_true, beq_iff_eq] at he'pred
              congr 1
              exact huniq p.2.2 (idx, out', x') e' hnd he he'mem he'pred.1
          have hterm : (1 : ℝ≥0∞) ≤
              if j0.val < Q κ ∧
                (match (p.2.2.find? fun e =>
                    (e.1 == j0.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
                      fun e => e.2.1 with
                | none => false
                | some m => decide (K.classifier.classify κ p.1 ≠ K.classifier.classify κ m ∧
                    relHammingDist p.1 m < ENNReal.ofReal (δ : ℝ))) = true
              then 1 else 0 := by
            rw [hfind, Option.map_some]
            have hcond : j0.val < Q κ ∧
                decide (K.classifier.classify κ p.1 ≠ K.classifier.classify κ out' ∧
                  relHammingDist p.1 out' < ENNReal.ofReal (δ : ℝ)) = true :=
              ⟨heQ, by simp [hceq, hne, hdist]⟩
            simp only [hcond]
            exact le_rfl
          let g (j : Fin (dyadicSize (Q κ))) : ℝ≥0∞ :=
            if j.val < Q κ ∧
              (match (p.2.2.find? fun e =>
                  (e.1 == j.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
                    fun e => e.2.1 with
              | none => false
              | some m => decide (K.classifier.classify κ p.1 ≠ K.classifier.classify κ m ∧
                  relHammingDist p.1 m < ENNReal.ofReal (δ : ℝ))) = true
            then 1 else 0
          refine le_trans (b := g j0) hterm ?_
          exact Finset.single_le_sum (f := g) (fun _ _ => zero_le) (Finset.mem_univ j0)
      · simp only [hf]
        exact bot_le
    -- Sum `hpt_le` over `p`, `dk`, `msk`!
    have hsum_le :
        (∑' msk, (K.cprf.gen κ).eval msk *
          ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
            ∑' p, (ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
              (adv κ dk) (0, [])) p *
              if eFlipPred K f δ κ dk p.1 (p.2.2.map Prod.snd) = true then 1 else 0) ≤
        (((Q κ : ℝ≥0) * (1 - η κ) : ℝ≥0) : ℝ≥0∞) +
          (dyadicSize (Q κ) : ℝ≥0∞) *
            (ProbComp.eval (K.classifier.adaptiveAdvRobustGame K.model δ
              (eAdvAdversary K outCap f Q adv) κ) true) := by
      let term1 (msk dk : List Bool) : ℝ≥0∞ :=
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
          (adv κ dk) (0, [])).toOuterMeasure
            {p | ∃ e ∈ p.2.2, K.cprf.evalPolicy κ (f κ) e.2.2 = false ∧
              K.classifier.classify κ e.2.1 ≠ e.2.2}
      let term2 (msk dk : List Bool) : ℝ≥0∞ :=
        ∑ j : Fin (dyadicSize (Q κ)),
          ∑' p, (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
            (adv κ dk) (0, [])) p *
            if j.val < Q κ ∧
              (match (p.2.2.find? fun e =>
                  (e.1 == j.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
                    fun e => e.2.1 with
              | none => false
              | some m => decide (K.classifier.classify κ p.1 ≠ K.classifier.classify κ m ∧
                  relHammingDist p.1 m < ENNReal.ofReal (δ : ℝ))) = true
            then 1 else 0
      have hinner : ∀ msk ∈ (K.cprf.gen κ).eval.support,
          ∀ dk ∈ (K.cprf.constrain κ msk (f κ)).eval.support,
            (∑' p, (ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
              (adv κ dk) (0, [])) p *
              if eFlipPred K f δ κ dk p.1 (p.2.2.map Prod.snd) = true then 1 else 0) ≤
            term1 msk dk + term2 msk dk := by
        intro msk hmsk dk hdk
        calc
          _ ≤ ∑' p, (ProbOracleComp.runWith
                (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
                (adv κ dk) (0, [])) p *
                ((if ∃ e ∈ p.2.2, K.cprf.evalPolicy κ (f κ) e.2.2 = false ∧
                    K.classifier.classify κ e.2.1 ≠ e.2.2 then 1 else 0) +
                ∑ j : Fin (dyadicSize (Q κ)),
                  if j.val < Q κ ∧
                    (match (p.2.2.find? fun e =>
                        (e.1 == j.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
                          fun e => e.2.1 with
                    | none => false
                    | some m => decide (K.classifier.classify κ p.1 ≠ K.classifier.classify κ m ∧
                        relHammingDist p.1 m < ENNReal.ofReal (δ : ℝ))) = true
                  then 1 else 0) := by
            refine tsum_le_tsum fun p => ?_
            by_cases hp : p ∈ (ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
              (adv κ dk) (0, [])).support
            · exact mul_le_mul_right (hpt_le msk hmsk dk hdk p hp) _
            · rw [PMF.mem_support_iff, not_not] at hp; simp [hp]
          _ = term1 msk dk + term2 msk dk := by
            simp_rw [mul_add, tsum_add, Finset.mul_sum, ennreal_tsum_finsetSum]
            congr 1
            dsimp only [term1]
            rw [PMF.toOuterMeasure_apply]
            congr 1; ext p
            by_cases h : ∃ e ∈ p.2.2, K.cprf.evalPolicy κ (f κ) e.2.2 = false ∧
                K.classifier.classify κ e.2.1 ≠ e.2.2 <;> simp [Set.indicator, h]
      have houter :
          (∑' msk, (K.cprf.gen κ).eval msk *
            ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
              ∑' p, (ProbOracleComp.runWith
                (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
                (adv κ dk) (0, [])) p *
                if eFlipPred K f δ κ dk p.1 (p.2.2.map Prod.snd) = true then 1 else 0) ≤
          (∑' msk, (K.cprf.gen κ).eval msk *
            ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk * term1 msk dk) +
          (∑' msk, (K.cprf.gen κ).eval msk *
            ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk * term2 msk dk) := by
        calc
          _ ≤ ∑' msk, (K.cprf.gen κ).eval msk *
                ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk * (term1 msk dk + term2 msk dk) := by
            refine tsum_le_tsum fun msk => ?_
            by_cases hmsk : msk ∈ (K.cprf.gen κ).eval.support
            · refine mul_le_mul_right (tsum_le_tsum fun dk => ?_) _
              by_cases hdk : dk ∈ (K.cprf.constrain κ msk (f κ)).eval.support
              · exact mul_le_mul_right (hinner msk hmsk dk hdk) _
              · rw [PMF.mem_support_iff, not_not] at hdk; simp [hdk]
            · rw [PMF.mem_support_iff, not_not] at hmsk; simp [hmsk]
          _ = _ := by
            simp only [mul_add, tsum_add]
      refine houter.trans (add_le_add ?_ ?_)
      · calc
          _ ≤ ∑' msk, (K.cprf.gen κ).eval msk *
                ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
                  (((Q κ : ℝ≥0) * (1 - η κ) : ℝ≥0) : ℝ≥0∞) := by
            refine tsum_le_tsum fun msk => ?_
            by_cases hmsk : msk ∈ (K.cprf.gen κ).eval.support
            · refine mul_le_mul_right (tsum_le_tsum fun dk => ?_) _
              by_cases hdk : dk ∈ (K.cprf.constrain κ msk (f κ)).eval.support
              · exact mul_le_mul_right (hincons_le msk hmsk dk hdk) _
              · rw [PMF.mem_support_iff, not_not] at hdk; simp [hdk]
            · rw [PMF.mem_support_iff, not_not] at hmsk; simp [hmsk]
          _ = (((Q κ : ℝ≥0) * (1 - η κ) : ℝ≥0) : ℝ≥0∞) := by
            simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · -- Express `dyadicSize (Q κ) * Pr[adaptiveAdvRobustGame]` as the exact sum over `j`!
        conv_rhs => rw [hgame_eq, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
        have hcard : (dyadicSize (Q κ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (dyadicSize_pos (Q κ)))
        have htop : (dyadicSize (Q κ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hrhs : ∀ j : Fin (dyadicSize (Q κ)),
            (dyadicSize (Q κ) : ℝ≥0∞) *
              ((PMF.uniformOfFintype (Fin (dyadicSize (Q κ))) j) *
                (if j.val < Q κ then
                  (K.cprf.gen κ).eval.bind fun msk =>
                    (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
                      (ProbOracleComp.runWith
                        (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
                        (adv κ dk) (0, [])).map fun ⟨outStar, _, log⟩ =>
                          match (log.find? fun e =>
                              (e.1 == j.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
                                fun e => e.2.1 with
                          | none => false
                          | some m => decide (K.classifier.classify κ outStar ≠
                              K.classifier.classify κ m ∧
                              relHammingDist outStar m < ENNReal.ofReal (δ : ℝ))
                else PMF.pure false) true) =
            ∑' msk, (K.cprf.gen κ).eval msk *
              ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
                ∑' p, (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval ((env3IdxHandler K κ msk (f κ) q).run s))
                  (adv κ dk) (0, [])) p *
                  if j.val < Q κ ∧
                    (match (p.2.2.find? fun e =>
                        (e.1 == j.val) && (K.cprf.evalPolicy κ (f κ) e.2.2 == false)).map
                          fun e => e.2.1 with
                    | none => false
                    | some m => decide (K.classifier.classify κ p.1 ≠ K.classifier.classify κ m ∧
                        relHammingDist p.1 m < ENNReal.ofReal (δ : ℝ))) = true
                  then 1 else 0 := by
          intro j
          rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
            ENNReal.mul_inv_cancel hcard htop, one_mul]
          by_cases hj : j.val < Q κ
          · simp only [hj, ite_true, true_and, PMF.bind_apply, PMF.map_apply]
            congr 1; ext msk; congr 1; congr 1; ext dk; congr 1; congr 1; ext p
            simp only [eq_comm (a := true)]
            split_ifs <;> simp
          · simp [hj, PMF.pure_apply]
        simp_rw [hrhs]
        dsimp only [term2]
        simp only [Finset.mul_sum, ennreal_tsum_finsetSum, le_rfl]
    refine hsum_le.trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, ← Game.coe_succProbability_ennreal]
    exact add_le_add le_rfl (mul_le_mul_right (ENNReal.coe_le_coe.mpr hadv_prob) _)
  -- Combine Hop 1–3 (`h03`) with `h3_bound`!
  have hneg_rhs : Negligible fun κ =>
      Game.advantage
        (ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ))
        (ProbComp.eval (env3Logged K f adv (eFlipPred K f δ) κ)) +
      ((Q κ : ℝ≥0) * (1 - η κ) + (dyadicSize (Q κ) : ℝ≥0) * ε_adv κ) :=
    h03.add ((hConsNeg.polynomiallyBounded_mul hQ_poly).add
      (hAdvNeg.polynomiallyBounded_mul hdyad_poly))
  refine negligible_of_le hneg_rhs fun κ => ?_
  have hdiff : Game.succProbability (ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ)) ≤
      Game.advantage
        (ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ))
        (ProbComp.eval (env3Logged K f adv (eFlipPred K f δ) κ)) +
      Game.succProbability (ProbComp.eval (env3Logged K f adv (eFlipPred K f δ) κ)) := by
    have h := Game.coe_advantage
      (ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ))
      (ProbComp.eval (env3Logged K f adv (eFlipPred K f δ) κ))
    have hle : (Game.succProbability (ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ)) : ℝ) -
        (Game.succProbability (ProbComp.eval (env3Logged K f adv (eFlipPred K f δ) κ)) : ℝ) ≤
        Game.advantage
          (ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ))
          (ProbComp.eval (env3Logged K f adv (eFlipPred K f δ) κ)) := by
      rw [h]; exact le_abs_self _
    exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_add]; linarith)
  exact hdiff.trans (add_le_add le_rfl (h3_bound κ))

end FlipBound

end Papers.arxiv_2608_03174
