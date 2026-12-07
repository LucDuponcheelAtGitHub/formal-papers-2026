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

public import Papers.arxiv_2608_03174.AdaptiveRobustnessFlip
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
# Adaptive Robustness — Steps B & C2: Target Guessing and PRG Switch

Formalizes the target-attribute guessing framework and Steps B and C2 of Lemma 16
(`lemma:adaptive-robustness`, `main.tex:795–821`):

* **Step B (`unauthRobust_le_targetGuess`)**: guessing the index `j ← sampleDyadicIndex (Q κ)` of
  the distinct unauthorized target attribute `x̃ = Classifier(out*)` loses at most a polynomial
  factor `dyadicSize (Q κ)` outside the label-flip event `E_flip` (bounded in
  `AdaptiveRobustnessFlip`).
* **Step C2 (`targetRandCPRF_to_targetFreshPRC`)**: switching the target attribute's PRC key from
  `PRC.Gen(1^κ; PRG(r̃))` (uniform `r̃`) to a fresh `PRC.Gen(1^κ)` is indistinguishable under
  PRG pseudorandomness.

## Main definitions

* `Papers.arxiv_2608_03174.TargetTrackState`: state `((seen, target), tlog)` tracking distinct
  unauthorized attributes, the guessed `j`-th target attribute `x̃`, and target `(out, c)` pairs.
* `Papers.arxiv_2608_03174.targetRealHandler`, `targetParamHandler`: generation handlers for
  real (`G₁`) and key-substituted (`G₁'`, `G₂`) target-guessing games.
* `Papers.arxiv_2608_03174.targetGuessGame`, `targetWithKeyGame`, `targetRandCPRFGame`,
  `targetFreshPRCGame`: games `G₁`, parameterized `G(sTgt)`, `G₁'`, and `G₂`.

## Main results

* `Papers.arxiv_2608_03174.unauthRobust_le_targetGuess`: Step B
  (`p₀ ≤ Pr[E_flip] + dyadicSize Q * p₁`).
* `Papers.arxiv_2608_03174.targetRandCPRF_to_targetFreshPRC`: Step C2 (`|p₁' - p₂| = negl`).
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section TargetTracking

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-- State for target-attribute tracking:
`(seen, target)` holds the distinct unauthorized attributes observed so far and the `j`-th distinct
unauthorized attribute `x̃` once reached; `tlog` records `(out, c)` pairs generated for `x̃`. -/
abbrev TargetTrackState (Sym : Type) : Type :=
  (List (List Bool) × Option (List Bool)) × List (List Sym × List Bool)

/-- Encoding for `TargetTrackState Sym`. -/
abbrev encTargetState (encSym : Sym ↪ List Bool) : TargetTrackState Sym ↪ List Bool :=
  encPair (encPair (encList encBits) (encOption encBits))
    (encList (encPair (encList encSym) encBits))

omit [DecidableEq Sym] in
theorem length_encTargetState (encSym : Sym ↪ List Bool) (s : TargetTrackState Sym) :
    (encTargetState encSym s).length =
      2 * (2 * (encList encBits s.1.1).length + 1 + (encOption encBits s.1.2).length) + 1 +
      (encList (encPair (encList encSym) encBits) s.2).length := by
  simp [encTargetState]

/-- Real generation handler passively tracking `TargetTrackState` (`G₁`, `main.tex:798–803`). -/
@[expose] noncomputable def targetRealHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (req : Unit × List Bool) :
    StateT (TargetTrackState Sym) ProbComp (List Bool) := fun ((seen, target), tlog) => do
  let out' ← K.model.sample κ req.2
  let x := K.classifier.classify κ out'
  let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
  let c ← K.prc.encode κ s
  let out ← K.model.run κ req.2 c
  if K.cprf.evalPolicy κ f_κ x = true then
    return (encList encSym out, ((seen, target), tlog))
  else if target == some x then
    return (encList encSym out, ((seen, target), (out, c) :: tlog))
  else if seen.contains x then
    return (encList encSym out, ((seen, target), tlog))
  else if seen.length == j then
    return (encList encSym out, ((x :: seen, some x), (out, c) :: tlog))
  else
    return (encList encSym out, ((x :: seen, target), tlog))

theorem eval_targetRealHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (req : Unit × List Bool)
    (seen : List (List Bool)) (target : Option (List Bool))
    (tlog : List (List Sym × List Bool)) :
    ProbComp.eval (targetRealHandler K κ msk f_κ j req ((seen, target), tlog)) =
      (ProbComp.eval (K.model.sample κ req.2)).bind fun out' =>
        let x := K.classifier.classify κ out'
        (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))).bind
          fun c => (ProbComp.eval (K.model.run κ req.2 c)).bind fun out =>
            if K.cprf.evalPolicy κ f_κ x = true then
              PMF.pure (encList encSym out, ((seen, target), tlog))
            else if target == some x then
              PMF.pure (encList encSym out, ((seen, target), (out, c) :: tlog))
            else if seen.contains x then
              PMF.pure (encList encSym out, ((seen, target), tlog))
            else if seen.length == j then
              PMF.pure (encList encSym out, ((x :: seen, some x), (out, c) :: tlog))
            else
              PMF.pure (encList encSym out, ((x :: seen, target), tlog)) := by
  dsimp only [targetRealHandler]
  simp only [pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
  split_ifs <;> simp [pmf_norm]

/-- Key-substituted generation handler (`G₁'` / `G₂`, `main.tex:807–818`): uses `sTgt` on the
guessed `j`-th distinct unauthorized attribute `x̃`, and real `s_x` on all other attributes. -/
@[expose] noncomputable def targetParamHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (sTgt : List Bool) (req : Unit × List Bool) :
    StateT (TargetTrackState Sym) ProbComp (List Bool) := fun ((seen, target), tlog) => do
  let out' ← K.model.sample κ req.2
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f_κ x = true then
    let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((seen, target), tlog))
  else if target == some x then
    let c ← K.prc.encode κ sTgt
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((seen, target), (out, c) :: tlog))
  else if seen.contains x then
    let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((seen, target), tlog))
  else if seen.length == j then
    let c ← K.prc.encode κ sTgt
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((x :: seen, some x), (out, c) :: tlog))
  else
    let c ← K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((x :: seen, target), tlog))

theorem eval_targetParamHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (sTgt : List Bool) (req : Unit × List Bool)
    (seen : List (List Bool)) (target : Option (List Bool))
    (tlog : List (List Sym × List Bool)) :
    ProbComp.eval (targetParamHandler K κ msk f_κ j sTgt req ((seen, target), tlog)) =
      (ProbComp.eval (K.model.sample κ req.2)).bind fun out' =>
        let x := K.classifier.classify κ out'
        if K.cprf.evalPolicy κ f_κ x = true then
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))).bind
            fun c => (ProbComp.eval (K.model.run κ req.2 c)).bind fun out =>
              PMF.pure (encList encSym out, ((seen, target), tlog))
        else if target == some x then
          (ProbComp.eval (K.prc.encode κ sTgt)).bind fun c =>
            (ProbComp.eval (K.model.run κ req.2 c)).bind fun out =>
              PMF.pure (encList encSym out, ((seen, target), (out, c) :: tlog))
        else if seen.contains x then
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))).bind
            fun c => (ProbComp.eval (K.model.run κ req.2 c)).bind fun out =>
              PMF.pure (encList encSym out, ((seen, target), tlog))
        else if seen.length == j then
          (ProbComp.eval (K.prc.encode κ sTgt)).bind fun c =>
            (ProbComp.eval (K.model.run κ req.2 c)).bind fun out =>
              PMF.pure (encList encSym out, ((x :: seen, some x), (out, c) :: tlog))
        else
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))).bind
            fun c => (ProbComp.eval (K.model.run κ req.2 c)).bind fun out =>
              PMF.pure (encList encSym out, ((x :: seen, target), tlog)) := by
  dsimp only [targetParamHandler]
  rw [ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  split_ifs <;> simp [pmf_norm, PMF.map, Function.comp_def]

/-- Target-guessing adaptive robustness game `G₁` (`p₁`, `main.tex:798–803`). -/
@[expose] noncomputable def targetGuessGame (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let j ← ProbComp.sampleDyadicIndex (Q κ)
  if decide (j < Q κ) then do
    let msk ← K.cprf.gen κ
    let dk ← K.cprf.constrain κ msk (f κ)
    let (outStar, ((_, target), tlog)) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (targetRealHandler K κ msk (f κ) j)) (adv κ dk)).run (([], none), [])
    return (target == some (K.classifier.classify κ outStar)) &&
      relHammingDistSetLtBool outStar (tlog.map Prod.fst) δ &&
      !K.masterDetect κ msk outStar
  else
    return false

theorem eval_targetGuessGame (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (targetGuessGame K f δ Q adv κ) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun j =>
        if j.val < Q κ then
          (ProbComp.eval (K.cprf.gen κ)).bind fun msk =>
            (ProbComp.eval (K.cprf.constrain κ msk (f κ))).bind fun dk =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (targetRealHandler K κ msk (f κ) j.val))
                (adv κ dk)).run (([], none), []))).bind fun r =>
                PMF.pure ((r.2.1.2 == some (K.classifier.classify κ r.1)) &&
                  relHammingDistSetLtBool r.1 (r.2.2.map Prod.fst) δ &&
                  !K.masterDetect κ msk r.1)
        else PMF.pure false := by
  change ProbComp.eval (do
    let j ← ProbComp.sampleDyadicIndex (Q κ)
    if decide (j < Q κ) then do
      let msk ← K.cprf.gen κ
      let dk ← K.cprf.constrain κ msk (f κ)
      let (outStar, ((_, target), tlog)) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (targetRealHandler K κ msk (f κ) j)) (adv κ dk)).run (([], none), [])
      return (target == some (K.classifier.classify κ outStar)) &&
        relHammingDistSetLtBool outStar (tlog.map Prod.fst) δ &&
        !K.masterDetect κ msk outStar
    else
      return false) = _
  rw [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  by_cases hj : j.val < Q κ <;> simp [hj, pmf_norm, PMF.map, Function.comp_def]

/-- Parameterized target-guessing game using an externally supplied PRC key `sTgt` on `x̃` and for
final decoding (`main.tex:807–818`). -/
@[expose] noncomputable def targetWithKeyGame (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) (sTgt : List Bool) :
    ProbComp Bool := do
  let j ← ProbComp.sampleDyadicIndex (Q κ)
  if decide (j < Q κ) then do
    let msk ← K.cprf.gen κ
    let dk ← K.cprf.constrain κ msk (f κ)
    let (outStar, ((_, target), tlog)) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (targetParamHandler K κ msk (f κ) j sTgt)) (adv κ dk)).run (([], none), [])
    return (target == some (K.classifier.classify κ outStar)) &&
      relHammingDistSetLtBool outStar (tlog.map Prod.fst) δ &&
      !K.prc.decode κ sTgt (K.randRecover.recover κ outStar)
  else
    return false

theorem eval_targetWithKeyGame (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) (sTgt : List Bool) :
    ProbComp.eval (targetWithKeyGame K f δ Q adv κ sTgt) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun j =>
        if j.val < Q κ then
          (ProbComp.eval (K.cprf.gen κ)).bind fun msk =>
            (ProbComp.eval (K.cprf.constrain κ msk (f κ))).bind fun dk =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (targetParamHandler K κ msk (f κ) j.val sTgt))
                (adv κ dk)).run (([], none), []))).bind fun r =>
                PMF.pure ((r.2.1.2 == some (K.classifier.classify κ r.1)) &&
                  relHammingDistSetLtBool r.1 (r.2.2.map Prod.fst) δ &&
                  !K.prc.decode κ sTgt (K.randRecover.recover κ r.1))
        else PMF.pure false := by
  change ProbComp.eval (do
    let j ← ProbComp.sampleDyadicIndex (Q κ)
    if decide (j < Q κ) then do
      let msk ← K.cprf.gen κ
      let dk ← K.cprf.constrain κ msk (f κ)
      let (outStar, ((_, target), tlog)) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (targetParamHandler K κ msk (f κ) j sTgt)) (adv κ dk)).run (([], none), [])
      return (target == some (K.classifier.classify κ outStar)) &&
        relHammingDistSetLtBool outStar (tlog.map Prod.fst) δ &&
        !K.prc.decode κ sTgt (K.randRecover.recover κ outStar)
    else
      return false) = _
  rw [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  by_cases hj : j.val < Q κ <;> simp [hj, pmf_norm, PMF.map, Function.comp_def]

/-- Intermediate game `G₁'`: target PRC key derived from a fresh random CPRF output `r̃`. -/
@[expose] noncomputable def targetRandCPRFGame (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let r ← BitString.sampleList (K.cprf.outLen κ)
  targetWithKeyGame K f δ Q adv κ (K.prc.gen κ (K.prg r))

theorem eval_targetRandCPRFGame (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (targetRandCPRFGame K f δ Q adv κ) =
      (BitString.uniformList (K.cprf.outLen κ)).bind fun r =>
        ProbComp.eval (targetWithKeyGame K f δ Q adv κ (K.prc.gen κ (K.prg r))) := by
  change ProbComp.eval (BitString.sampleList (K.cprf.outLen κ) >>= fun r =>
    targetWithKeyGame K f δ Q adv κ (K.prc.gen κ (K.prg r))) = _
  simp [pmf_norm, BitString.eval_sampleList]

/-- Game `G₂` (`p₂`, `main.tex:807–818`): target PRC key freshly generated by `K.prc.genKey κ`. -/
@[expose] noncomputable def targetFreshPRCGame (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let sTgt ← K.prc.genKey κ
  targetWithKeyGame K f δ Q adv κ sTgt

theorem eval_targetFreshPRCGame (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (targetFreshPRCGame K f δ Q adv κ) =
      (ProbComp.eval (K.prc.genKey κ)).bind fun sTgt =>
        ProbComp.eval (targetWithKeyGame K f δ Q adv κ sTgt) := by
  change ProbComp.eval (K.prc.genKey κ >>= fun sTgt =>
    targetWithKeyGame K f δ Q adv κ sTgt) = _
  simp [pmf_norm]

/-! ### Step B: Deterministic fold tracking and `p₀ ≤ Pr[E_flip] + dyadicSize (Q κ) * p₁` -/

private def seenUnauthList (K : ConstructionComponents encSym) (κ : ℕ) (f_κ : List Bool)
    (log : List (List Sym × List Bool)) : List (List Bool) :=
  log.foldr (fun entry seen =>
    if K.cprf.evalPolicy κ f_κ entry.2 = true then seen
    else if seen.contains entry.2 then seen
    else entry.2 :: seen) []

private def foldTrackStep (K : ConstructionComponents encSym) (κ : ℕ) (f_κ : List Bool) (j : ℕ)
    (entry : List Sym × List Bool)
    (acc : (List (List Bool) × Option (List Bool)) × List (List Sym)) :
    (List (List Bool) × Option (List Bool)) × List (List Sym) :=
  let ((seen, target), outs) := acc
  let (out, x) := entry
  if K.cprf.evalPolicy κ f_κ x = true then
    ((seen, target), outs)
  else if target == some x then
    ((seen, target), out :: outs)
  else if seen.contains x then
    ((seen, target), outs)
  else if seen.length == j then
    ((x :: seen, some x), out :: outs)
  else
    ((x :: seen, target), outs)

private lemma foldTrackStep_spec (K : ConstructionComponents encSym) (κ : ℕ) (f_κ : List Bool)
    (j : ℕ) (log : List (List Sym × List Bool)) :
    let res := log.foldr (foldTrackStep K κ f_κ j) (([], none), [])
    res.1.1 = seenUnauthList K κ f_κ log ∧
    res.1.1.length ≤ log.length ∧
    res.1.2 = res.1.1.reverse[j]? ∧
    (∀ entry ∈ log, K.cprf.evalPolicy κ f_κ entry.2 = false → entry.2 ∈ res.1.1) ∧
    (∀ entry ∈ log, K.cprf.evalPolicy κ f_κ entry.2 = false →
      res.1.2 = some entry.2 → entry.1 ∈ res.2) := by
  induction log with
  | nil => simp [seenUnauthList]
  | cons hd tl ih =>
    rcases hd with ⟨out, x⟩
    rcases ih with ⟨hseen, hlen, hrev, hmem, houts⟩
    cases hacc : tl.foldr (foldTrackStep K κ f_κ j) (([], none), []) with
    | mk st outs =>
      rcases st with ⟨seen, target⟩
      rw [hacc] at hseen hlen hrev hmem houts
      dsimp only at hseen hlen hrev hmem houts
      simp only [List.foldr_cons, hacc]
      unfold foldTrackStep
      by_cases hpol : K.cprf.evalPolicy κ f_κ x = true
      · simp only [hpol, ite_true]
        rw [seenUnauthList, List.foldr_cons, ← seenUnauthList, ← hseen]
        simp only [hpol, ite_true]
        refine ⟨trivial, by simp; omega, hrev, ?_, ?_⟩
        · intro e he hpf
          rcases List.mem_cons.mp he with rfl | he'
          · exact Bool.noConfusion (hpol.symm.trans hpf)
          · exact hmem e he' hpf
        · intro e he hpf htgt
          rcases List.mem_cons.mp he with rfl | he'
          · exact Bool.noConfusion (hpol.symm.trans hpf)
          · exact houts e he' hpf htgt
      · have hpolF : K.cprf.evalPolicy κ f_κ x = false := Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false]
        by_cases htgt : (target == some x) = true
        · have htgt_eq : target = some x := beq_iff_eq.mp htgt
          have hx_in : x ∈ seen := by
            rw [htgt_eq] at hrev
            exact List.mem_reverse.mp (List.mem_of_getElem? hrev.symm)
          have hcont : seen.contains x = true := List.contains_iff_mem.mpr hx_in
          simp only [htgt, ite_true]
          rw [seenUnauthList, List.foldr_cons, ← seenUnauthList, ← hseen]
          simp only [hpolF, Bool.false_eq_true, ite_false, hcont, ite_true]
          refine ⟨trivial, by simp; omega, hrev, ?_, ?_⟩
          · intro e he hpf
            rcases List.mem_cons.mp he with rfl | he'
            · exact hx_in
            · exact hmem e he' hpf
          · intro e he hpf ht
            rcases List.mem_cons.mp he with rfl | he'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (houts e he' hpf ht)
        · have htgtF : (target == some x) = false := Bool.eq_false_iff.mpr htgt
          simp only [htgtF, Bool.false_eq_true, ite_false]
          by_cases hcont : seen.contains x = true
          · have hx_in : x ∈ seen := List.contains_iff_mem.mp hcont
            simp only [hcont, ite_true]
            rw [seenUnauthList, List.foldr_cons, ← seenUnauthList, ← hseen]
            simp only [hpolF, Bool.false_eq_true, ite_false, hcont, ite_true]
            refine ⟨trivial, by simp; omega, hrev, ?_, ?_⟩
            · intro e he hpf
              rcases List.mem_cons.mp he with rfl | he'
              · exact hx_in
              · exact hmem e he' hpf
            · intro e he hpf ht
              rcases List.mem_cons.mp he with rfl | he'
              · exact absurd (beq_iff_eq.mpr ht) htgt
              · exact houts e he' hpf ht
          · have hx_notin : x ∉ seen := fun h => hcont (List.contains_iff_mem.mpr h)
            have hcontF : seen.contains x = false := Bool.eq_false_iff.mpr hcont
            simp only [hcontF, Bool.false_eq_true, ite_false]
            rw [seenUnauthList, List.foldr_cons, ← seenUnauthList, ← hseen]
            simp only [hpolF, hcontF, Bool.false_eq_true, ite_false]
            by_cases hlenj : (seen.length == j) = true
            · have hlen_eq : seen.length = j := beq_iff_eq.mp hlenj
              simp only [hlenj, ite_true]
              have hrev' : some x = (x :: seen).reverse[j]? := by
                rw [List.reverse_cons, List.getElem?_append_right (by simp [hlen_eq])]
                simp [hlen_eq]
              refine ⟨trivial, by simp; omega, hrev', ?_, ?_⟩
              · intro e he hpf
                rcases List.mem_cons.mp he with rfl | he'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hmem e he' hpf)
              · intro e he hpf ht
                rcases List.mem_cons.mp he with rfl | he'
                · exact List.mem_cons_self
                · injection ht with hx_eq
                  exact absurd (hx_eq ▸ hmem e he' hpf) hx_notin
            · have hlen_ne : seen.length ≠ j := fun h => hlenj (beq_iff_eq.mpr h)
              have hlenjF : (seen.length == j) = false := Bool.eq_false_iff.mpr hlenj
              simp only [hlenjF, Bool.false_eq_true, ite_false]
              have hrev' : target = (x :: seen).reverse[j]? := by
                rw [hrev, List.reverse_cons]
                by_cases hlt : j < seen.length
                · rw [List.getElem?_append_left (by simp [hlt])]
                · have hgt : seen.length + 1 ≤ j := by omega
                  rw [List.getElem?_eq_none (by simp; omega),
                    List.getElem?_eq_none (by simp; omega)]
              refine ⟨trivial, by simp; omega, hrev', ?_, ?_⟩
              · intro e he hpf
                rcases List.mem_cons.mp he with rfl | he'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hmem e he' hpf)
              · intro e he hpf ht
                rcases List.mem_cons.mp he with rfl | he'
                · rw [ht] at hrev
                  exact absurd (List.mem_reverse.mp (List.mem_of_getElem? hrev.symm)) hx_notin
                · exact houts e he' hpf ht

private lemma runWith_targetReal_eq_logged (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (prog : WordOracleComp Unit (List Sym)) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((targetRealHandler K κ msk f_κ j q).run s))
      prog (([], none), [])).map (fun ⟨outStar, (st, tlog)⟩ =>
        (outStar, (st, tlog.map Prod.fst))) =
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) prog []).map
      (fun ⟨outStar, log⟩ => (outStar, log.foldr (foldTrackStep K κ f_κ j) (([], none), []))) := by
  let midHandler (req : Unit × List Bool)
      (st : (List (List Bool) × Option (List Bool)) × List (List Sym)) :
      PMF (List Bool × (List (List Bool) × Option (List Bool)) × List (List Sym)) :=
    (K.generateWithAttr κ msk req.2).eval.map fun ⟨out, x⟩ =>
      (encList encSym out, foldTrackStep K κ f_κ j (out, x) st)
  have h1 := ProbOracleComp.runWith_map_state
    (oracle := fun q s => ProbComp.eval ((targetRealHandler K κ msk f_κ j q).run s))
    (oracle' := midHandler)
    (represent := fun (st, tlog) => (st, tlog.map Prod.fst))
    (step := by
      rintro ⟨⟨⟩, π⟩ ⟨⟨seen, target⟩, tlog⟩
      change (ProbComp.eval (targetRealHandler K κ msk f_κ j ((), π) ((seen, target), tlog))).map
        _ = _
      unfold targetRealHandler midHandler
      simp only [ConstructionComponents.eval_generateWithAttr, pmf_norm, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
      unfold foldTrackStep
      split_ifs <;> simp_all [pmf_norm])
    (program := prog) (s := (([], none), []))
  have h2 := ProbOracleComp.runWith_map_state
    (oracle := fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s))
    (oracle' := midHandler)
    (represent := fun log => log.foldr (foldTrackStep K κ f_κ j) (([], none), []))
    (step := by
      rintro ⟨⟨⟩, π⟩ log
      change (ProbComp.eval (K.loggedGenHandler κ msk ((), π) log)).map _ = _
      unfold midHandler
      rw [ConstructionComponents.eval_loggedGenHandler]
      simp only [PMF.map_comp, Function.comp_def, List.foldr_cons])
    (program := prog) (s := [])
  simpa only [List.map_nil, List.foldr_nil] using h1.trans h2.symm

private lemma loggedGen_length_le (K : ConstructionComponents encSym) (κ : ℕ) (msk : List Bool)
    (prog : WordOracleComp Unit (List Sym)) (rem : ℕ) (hb : prog.IsQueryBounded rem)
    (log : List (List Sym × List Bool)) :
    ∀ p ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) prog log).support,
      p.2.length ≤ log.length + rem := by
  induction hb generalizing log with
  | pure a n =>
    intro p hp
    simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hp
    subst hp; dsimp only; omega
  | liftBind q cont n hcont ih =>
    intro p hp
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.mem_support_bind_iff] at hp
      obtain ⟨a, _, hp'⟩ := hp
      have h := ih a log p (by simpa [ProbOracleComp.runWith_eq_run_interpret] using hp')
      simpa using h
    | inr req =>
      simp only [Sum.elim_inr]
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hp
      obtain ⟨⟨a, log1⟩, hstep, hp'⟩ := hp
      change (a, log1) ∈ (ProbComp.eval (K.loggedGenHandler κ msk req log)).support at hstep
      rw [ConstructionComponents.eval_loggedGenHandler, PMF.mem_support_map_iff] at hstep
      obtain ⟨⟨out, x⟩, _, hEq⟩ := hstep
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have h := ih (encList encSym out) ((out, x) :: log) p
        (by simpa [ProbOracleComp.runWith_eq_run_interpret] using hp')
      simp only [List.length_cons] at h
      omega

private lemma ennreal_tsum_finsetSum_target {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [tsum_add, ih]

/-- **Step B (`unauthRobust_le_targetGuess`, `main.tex:805`)**: in Construction 1,
`Pr[unauthRobustGame] ≤ Pr[E_flip] + dyadicSize (Q κ) * Pr[targetGuessGame]`. -/
theorem unauthRobust_le_targetGuess (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} {δ : ℚ} (hδ : 0 < δ) {Q : ℕ → ℕ}
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)} (κ : ℕ)
    (hQ_bound : ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support,
        (adv κ dk).IsQueryBounded (Q κ)) :
    Game.succProbability (ProbComp.eval (K.unauthRobustGame δ f adv κ)) ≤
      Game.succProbability (ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ)) +
      (dyadicSize (Q κ) : ℝ≥0) *
        Game.succProbability (ProbComp.eval (targetGuessGame K f δ Q adv κ)) := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal]
  -- Expand all three probabilities over `(msk, dk, (outStar, log))` from `K.loggedGenHandler`.
  have hL : ProbComp.eval (K.unauthRobustGame δ f adv κ) true =
      ∑' msk, (K.cprf.gen κ).eval msk *
        ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
          ∑' p, (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []) p *
            if (K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ p.1) = false ∧
                relHammingDistSet p.1
                  ((p.2.filter fun e => K.cprf.evalPolicy κ (f κ) e.2 == false).map Prod.fst) <
                    ENNReal.ofReal (δ : ℝ) ∧
                K.masterDetect κ msk p.1 = false) then 1 else 0 := by
    simp only [ConstructionComponents.eval_unauthRobustGame, eval_run_interpret_probComp,
      PMF.map, Function.comp_def, PMF.bind_apply]
    congr 1; ext msk; congr 1; congr 1; ext dk; congr 1; congr 1; ext p
    simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
  have hFlip : ProbComp.eval (env0Logged K f adv (eFlipPred K f δ) κ) true =
      ∑' msk, (K.cprf.gen κ).eval msk *
        ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
          ∑' p, (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []) p *
            if eFlipPred K f δ κ dk p.1 p.2 = true then 1 else 0 := by
    simp only [eval_env0Logged, eval_run_interpret_probComp, PMF.bind_apply]
    congr 1; ext msk; congr 1; congr 1; ext dk; congr 1; congr 1; ext p
    simp only [PMF.pure_apply, eq_comm (a := true)]
  have hcard : (dyadicSize (Q κ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (dyadicSize_pos (Q κ)))
  have htop : (dyadicSize (Q κ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hTgt : (dyadicSize (Q κ) : ℝ≥0∞) * ProbComp.eval (targetGuessGame K f δ Q adv κ) true =
      ∑' msk, (K.cprf.gen κ).eval msk *
        ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
          ∑' p, (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []) p *
            ∑ j : Fin (dyadicSize (Q κ)),
              if j.val < Q κ ∧
                let ((_, target), outs) :=
                  p.2.foldr (foldTrackStep K κ (f κ) j.val) (([], none), [])
                ((target == some (K.classifier.classify κ p.1)) &&
                  relHammingDistSetLtBool p.1 outs δ &&
                  !K.masterDetect κ msk p.1) = true
              then 1 else 0 := by
    have h1 : ProbComp.eval (targetGuessGame K f δ Q adv κ) true =
        ∑ j : Fin (dyadicSize (Q κ)),
          (PMF.uniformOfFintype (Fin (dyadicSize (Q κ))) j) *
            if j.val < Q κ then
              ∑' msk, (K.cprf.gen κ).eval msk *
                ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
                  ∑' p, (ProbOracleComp.runWith
                    (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s))
                    (adv κ dk) []) p *
                    let ((_, target), outs) :=
                      p.2.foldr (foldTrackStep K κ (f κ) j.val) (([], none), [])
                    if ((target == some (K.classifier.classify κ p.1)) &&
                        relHammingDistSetLtBool p.1 outs δ &&
                        !K.masterDetect κ msk p.1) = true
                    then 1 else 0
            else 0 := by
      simp only [targetGuessGame, pmf_norm, ProbComp.eval_sampleDyadicIndex, PMF.bind_apply,
        tsum_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      by_cases hj : j.val < Q κ
      · simp only [hj, decide_true, ite_true, pmf_norm, eval_run_interpret_probComp, PMF.bind_apply]
        congr 1; ext msk; congr 1; congr 1; ext dk; congr 1
        have htr := runWith_targetReal_eq_logged K κ msk (f κ) j.val (adv κ dk)
        have hbind_eq :
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((targetRealHandler K κ msk (f κ) j.val q).run s))
              (adv κ dk) (([], none), [])).bind fun r =>
                PMF.pure ((r.2.1.2 == some (K.classifier.classify κ r.1)) &&
                  relHammingDistSetLtBool r.1 (r.2.2.map Prod.fst) δ &&
                  !K.masterDetect κ msk r.1)) =
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s))
              (adv κ dk) []).bind fun p =>
                let ((_, target), outs) :=
                  p.2.foldr (foldTrackStep K κ (f κ) j.val) (([], none), [])
                PMF.pure ((target == some (K.classifier.classify κ p.1)) &&
                  relHammingDistSetLtBool p.1 outs δ &&
                  !K.masterDetect κ msk p.1)) := by
          have h := congrArg (fun μ => μ.bind fun r =>
              PMF.pure ((r.2.1.2 == some (K.classifier.classify κ r.1)) &&
                relHammingDistSetLtBool r.1 r.2.2 δ &&
                !K.masterDetect κ msk r.1)) htr
          simpa only [PMF.bind_map, Function.comp_def] using h
        have hbind_true := congrArg (fun μ => μ true) hbind_eq
        simp only [PMF.bind_apply, PMF.pure_apply, eq_comm (a := true)] at hbind_true ⊢
        exact hbind_true
      · simp [hj, pmf_norm, PMF.pure_apply]
    rw [h1, Finset.mul_sum]
    have hterm : ∀ j : Fin (dyadicSize (Q κ)),
        (dyadicSize (Q κ) : ℝ≥0∞) *
          ((PMF.uniformOfFintype (Fin (dyadicSize (Q κ))) j) *
            if j.val < Q κ then
              ∑' msk, (K.cprf.gen κ).eval msk *
                ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
                  ∑' p, (ProbOracleComp.runWith
                    (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s))
                    (adv κ dk) []) p *
                    let ((_, target), outs) :=
                      p.2.foldr (foldTrackStep K κ (f κ) j.val) (([], none), [])
                    if ((target == some (K.classifier.classify κ p.1)) &&
                        relHammingDistSetLtBool p.1 outs δ &&
                        !K.masterDetect κ msk p.1) = true
                    then 1 else 0
            else 0) =
        ∑' msk, (K.cprf.gen κ).eval msk *
          ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
            ∑' p, (ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []) p *
              if j.val < Q κ ∧
                let ((_, target), outs) :=
                  p.2.foldr (foldTrackStep K κ (f κ) j.val) (([], none), [])
                ((target == some (K.classifier.classify κ p.1)) &&
                  relHammingDistSetLtBool p.1 outs δ &&
                  !K.masterDetect κ msk p.1) = true
              then 1 else 0 := by
      intro j
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
        ENNReal.mul_inv_cancel hcard htop, one_mul]
      by_cases hj : j.val < Q κ
      · simp [hj]
      · simp [hj]
    simp_rw [hterm]
    rw [← ennreal_tsum_finsetSum_target]
    refine tsum_congr fun msk => ?_
    rw [← Finset.mul_sum, ← ennreal_tsum_finsetSum_target]
    congr 1; refine tsum_congr fun dk => ?_
    rw [← Finset.mul_sum, ← ennreal_tsum_finsetSum_target]
    congr 1; refine tsum_congr fun p => ?_
    rw [← Finset.mul_sum]
  rw [hL, hFlip, hTgt]
  -- Pointwise indicator inequality on the support of `(msk, dk, (outStar, log))`!
  have hpt : ∀ msk ∈ (K.cprf.gen κ).eval.support,
      ∀ dk ∈ (K.cprf.constrain κ msk (f κ)).eval.support,
      ∀ p ∈ (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []).support,
      (if (K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ p.1) = false ∧
          relHammingDistSet p.1
            ((p.2.filter fun e => K.cprf.evalPolicy κ (f κ) e.2 == false).map Prod.fst) <
              ENNReal.ofReal (δ : ℝ) ∧
          K.masterDetect κ msk p.1 = false) then (1 : ℝ≥0∞) else 0) ≤
        (if eFlipPred K f δ κ dk p.1 p.2 = true then (1 : ℝ≥0∞) else 0) +
        ∑ j : Fin (dyadicSize (Q κ)),
          if j.val < Q κ ∧
            let ((_, target), outs) := p.2.foldr (foldTrackStep K κ (f κ) j.val) (([], none), [])
            ((target == some (K.classifier.classify κ p.1)) &&
              relHammingDistSetLtBool p.1 outs δ &&
              !K.masterDetect κ msk p.1) = true
          then (1 : ℝ≥0∞) else 0 := by
    intro msk hmsk dk hdk p hp
    by_cases hwin : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ p.1) = false ∧
        relHammingDistSet p.1
          ((p.2.filter fun e => K.cprf.evalPolicy κ (f κ) e.2 == false).map Prod.fst) <
            ENNReal.ofReal (δ : ℝ) ∧
        K.masterDetect κ msk p.1 = false
    · simp only [hwin, and_self, ite_true]
      by_cases hfl : eFlipPred K f δ κ dk p.1 p.2 = true
      · simp only [hfl, ite_true]; exact le_self_add
      · have hflF : eFlipPred K f δ κ dk p.1 p.2 = false := Bool.eq_false_iff.mpr hfl
        simp only [hflF, Bool.false_eq_true, ite_false, zero_add]
        rcases hwin with ⟨_, hdistSet, hmd⟩
        rw [relHammingDistSet_lt_iff] at hdistSet
        obtain ⟨out, hout_mem, hdist⟩ := hdistSet
        rw [List.mem_map] at hout_mem
        obtain ⟨⟨out', x⟩, hfilt, hout_eq⟩ := hout_mem
        dsimp only at hout_eq; subst hout_eq
        rw [List.mem_filter] at hfilt
        rcases hfilt with ⟨he_mem, hpolB⟩
        have hpolF : K.cprf.evalPolicy κ (f κ) x = false := beq_iff_eq.mp hpolB
        have hdistB : relHammingDistLtBool p.1 out' δ = true :=
          (relHammingDistLtBool_eq_true_iff p.1 out' hδ).mpr hdist
        -- Since `¬ eFlipPred`, we must have `Classifier(out*) = x`!
        have hx_eq : K.classifier.classify κ p.1 = x := by
          by_contra hne
          apply hfl
          rw [eFlipPred_eq_true_iff]
          exact ⟨(out', x), he_mem, hpolF, hdistB, hne⟩
        -- `x ∈ seenUnauthList` and `seenUnauthList.length ≤ p.2.length ≤ Q κ`!
        have hlenQ : p.2.length ≤ Q κ := by
          simpa using loggedGen_length_le K κ msk (adv κ dk) (Q κ) (hQ_bound msk hmsk dk hdk)
            [] p hp
        have hspec0 := foldTrackStep_spec K κ (f κ) 0 p.2
        have hx_seen : x ∈ seenUnauthList K κ (f κ) p.2 :=
          hspec0.1 ▸ hspec0.2.2.2.1 (out', x) he_mem hpolF
        have hseen_len : (seenUnauthList K κ (f κ) p.2).length ≤ Q κ := by
          have := hspec0.2.1
          rw [hspec0.1] at this
          omega
        obtain ⟨j0_nat, hj0_lt, hget⟩ :=
          List.mem_iff_getElem.mp (List.mem_reverse.mpr hx_seen)
        have hj0_Q : j0_nat < Q κ := by simp only [List.length_reverse] at hj0_lt; omega
        let j0 : Fin (dyadicSize (Q κ)) := ⟨j0_nat, lt_trans hj0_Q (lt_dyadicSize (Q κ))⟩
        have hspecJ := foldTrackStep_spec K κ (f κ) j0.val p.2
        have htgtJ : (p.2.foldr (foldTrackStep K κ (f κ) j0.val) (([], none), [])).1.2 =
            some x := by
          rw [hspecJ.2.2.1, hspecJ.1, List.getElem?_eq_getElem hj0_lt, hget]
        have houtJ : out' ∈ (p.2.foldr (foldTrackStep K κ (f κ) j0.val) (([], none), [])).2 :=
          hspecJ.2.2.2.2 (out', x) he_mem hpolF htgtJ
        have hdistJ : relHammingDistSetLtBool p.1
            (p.2.foldr (foldTrackStep K κ (f κ) j0.val) (([], none), [])).2 δ = true := by
          rw [relHammingDistSetLtBool_eq_true_iff _ _ hδ, relHammingDistSet_lt_iff]
          exact ⟨out', houtJ, hdist⟩
        have hcond : j0.val < Q κ ∧
            let ((_, target), outs) :=
              p.2.foldr (foldTrackStep K κ (f κ) j0.val) (([], none), [])
            ((target == some (K.classifier.classify κ p.1)) &&
              relHammingDistSetLtBool p.1 outs δ &&
              !K.masterDetect κ msk p.1) = true := by
          refine ⟨hj0_Q, ?_⟩
          dsimp only
          simp [htgtJ, hx_eq, hdistJ, hmd]
        have hterm : (1 : ℝ≥0∞) ≤
            if j0.val < Q κ ∧
              let ((_, target), outs) :=
                p.2.foldr (foldTrackStep K κ (f κ) j0.val) (([], none), [])
              ((target == some (K.classifier.classify κ p.1)) &&
                relHammingDistSetLtBool p.1 outs δ &&
                !false) = true
            then 1 else 0 := by
          simp only [hmd] at hcond
          simp only [hcond]; exact le_rfl
        let g (j : Fin (dyadicSize (Q κ))) : ℝ≥0∞ :=
          if j.val < Q κ ∧
            let ((_, target), outs) := p.2.foldr (foldTrackStep K κ (f κ) j.val) (([], none), [])
            ((target == some (K.classifier.classify κ p.1)) &&
              relHammingDistSetLtBool p.1 outs δ &&
              !false) = true
          then 1 else 0
        refine le_trans (b := g j0) hterm ?_
        exact Finset.single_le_sum (f := g) (fun _ _ => zero_le) (Finset.mem_univ j0)
    · simp only [hwin, ite_false]; exact bot_le
  -- Sum `hpt` over `(msk, dk, p)`.
  calc
    _ ≤ ∑' msk, (K.cprf.gen κ).eval msk *
          ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
            ∑' p, (ProbOracleComp.runWith
              (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []) p *
              ((if eFlipPred K f δ κ dk p.1 p.2 = true then (1 : ℝ≥0∞) else 0) +
                ∑ j : Fin (dyadicSize (Q κ)),
                  if j.val < Q κ ∧
                    let ((_, target), outs) :=
                      p.2.foldr (foldTrackStep K κ (f κ) j.val) (([], none), [])
                    ((target == some (K.classifier.classify κ p.1)) &&
                      relHammingDistSetLtBool p.1 outs δ &&
                      !K.masterDetect κ msk p.1) = true
                  then (1 : ℝ≥0∞) else 0) := by
      refine tsum_le_tsum fun msk => ?_
      by_cases hmsk : msk ∈ (K.cprf.gen κ).eval.support
      · refine mul_le_mul_right (tsum_le_tsum fun dk => ?_) _
        by_cases hdk : dk ∈ (K.cprf.constrain κ msk (f κ)).eval.support
        · refine mul_le_mul_right (tsum_le_tsum fun p => ?_) _
          by_cases hp : p ∈ (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s)) (adv κ dk) []).support
          · exact mul_le_mul_right (hpt msk hmsk dk hdk p hp) _
          · rw [PMF.mem_support_iff, not_not] at hp; simp [hp]
        · rw [PMF.mem_support_iff, not_not] at hdk; simp [hdk]
      · rw [PMF.mem_support_iff, not_not] at hmsk; simp [hmsk]
    _ = _ := by
      simp_rw [mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]

/-! ### Step C2: PRG Pseudorandomness (`G₁' → G₂`) -/

private abbrev TargetCaller : Type := ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool)

private abbrev encTargetCaller : TargetCaller ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBits

private theorem isPPTOn_targetParamHandler (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) :
    IsPPTOn (encHandlerCall encTargetCaller encUnit (encTargetState encSym))
      (encPair encBits (encTargetState encSym))
      (fun ⟨caller, req, st⟩ =>
        targetParamHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1) caller.1.1.2
          caller.1.1.1.2 req st) := by
  let Arg0 := TargetCaller × (Unit × List Bool) × TargetTrackState Sym
  let encSt := encTargetState encSym
  let encReq := encPair encUnit encBits
  let encReqSt := encPair encReq encSt
  let inp0 : Arg0 ↪ List Bool := encPair encTargetCaller encReqSt
  let Arg1 := Arg0 × List Sym
  let inp1 : Arg1 ↪ List Bool := encPair inp0 (encList encSym)
  have hfst0 := ComputableInPolyTime.fst encTargetCaller encReqSt
  have hsnd0 := ComputableInPolyTime.snd encTargetCaller encReqSt
  have hκC : ComputableInPolyTime (fun c : TargetCaller => c.1.1.1.1) encTargetCaller encUnary := by
    polytime
  have hsTgtC : ComputableInPolyTime (fun c : TargetCaller => c.1.1.1.2)
      encTargetCaller encBits := by polytime
  have hjC : ComputableInPolyTime (fun c : TargetCaller => c.1.1.2) encTargetCaller encUnary := by
    polytime
  have hmskC : ComputableInPolyTime (fun c : TargetCaller => c.1.2) encTargetCaller encBits := by
    polytime
  have hπRS : ComputableInPolyTime (fun rs : (Unit × List Bool) × TargetTrackState Sym => rs.1.2)
      encReqSt encBits :=
    (ComputableInPolyTime.snd encUnit encBits).comp (ComputableInPolyTime.fst encReq encSt)
  have hκ0 := hκC.comp hfst0
  have hπ0 := hπRS.comp hsnd0
  have hsample : IsPPTOn inp0 (encList encSym)
      (fun p : Arg0 => K.model.sample p.1.1.1.1.1 p.2.1.2) :=
    K.model.isPPTOn_sample.preprocess (hκ0.prod hπ0)
  have hfst1 := ComputableInPolyTime.fst inp0 (encList encSym)
  have hsnd1 := ComputableInPolyTime.snd inp0 (encList encSym)
  have hκ1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.1.1.1) inp1 encUnary := hκ0.comp hfst1
  have hπ1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.1.2) inp1 encBits := hπ0.comp hfst1
  have hsTgt1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.1.1.2) inp1 encBits :=
    (hsTgtC.comp hfst0).comp hfst1
  have hj1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.1.2) inp1 encUnary :=
    (hjC.comp hfst0).comp hfst1
  have hmsk1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.2) inp1 encBits :=
    (hmskC.comp hfst0).comp hfst1
  have hst1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2) inp1 encSt :=
    ((ComputableInPolyTime.snd encReq encSt).comp hsnd0).comp hfst1
  let encST := encPair (encList encBits) (encOption encBits)
  let encTLog := encList (encPair (encList encSym) encBits)
  have hseen1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2.1.1) inp1 (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) (encOption encBits)).comp
      ((ComputableInPolyTime.fst encST encTLog).comp hst1)
  have htgt1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2.1.2) inp1 (encOption encBits) :=
    (ComputableInPolyTime.snd (encList encBits) (encOption encBits)).comp
      ((ComputableInPolyTime.fst encST encTLog).comp hst1)
  have htlog1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2.2) inp1 encTLog :=
    (ComputableInPolyTime.snd encST encTLog).comp hst1
  have hcls1 : ComputableInPolyTime (fun p : Arg1 => K.classifier.classify p.1.1.1.1.1.1 p.2)
      inp1 encBits := K.classifier.classify_polyTime.comp (hκ1.prod hsnd1)
  have hpol1 : ComputableInPolyTime (fun p : Arg1 =>
      K.cprf.evalPolicy p.1.1.1.1.1.1 (f p.1.1.1.1.1.1)
        (K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool :=
    K.cprf.evalPolicy_polyTime.comp (hκ1.prod ((hf_pt.comp hκ1).prod hcls1))
  have htgtEq1 : ComputableInPolyTime (fun p : Arg1 =>
      p.1.2.2.1.2 == some (K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool := by
    have hdec := ComputableInPolyTime.decide_eq' htgt1
      ((ComputableInPolyTime.optionSome encBits).comp hcls1)
    convert hdec using 1; funext p
    exact Bool.eq_iff_iff.mpr
      (by dsimp only [Function.comp_def]; rw [beq_iff_eq, decide_eq_true_eq])
  have hcont1 : ComputableInPolyTime (fun p : Arg1 =>
      p.1.2.2.1.1.contains (K.classifier.classify p.1.1.1.1.1.1 p.2)) inp1 encBool := by
    have htest : ComputableInPolyTime (fun q : Arg1 × List Bool =>
        q.2 == K.classifier.classify q.1.1.1.1.1.1.1 q.1.2) (encPair inp1 encBits) encBool := by
      have hdec := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd inp1 encBits)
        (hcls1.comp (ComputableInPolyTime.fst inp1 encBits))
      convert hdec using 1; funext q
      exact Bool.eq_iff_iff.mpr
        (by dsimp only [Function.comp_def]; rw [beq_iff_eq, decide_eq_true_eq])
    have hany := ComputableInPolyTime.anyWithInput (encIn := inp1) hseen1
      (test := fun a x => x == K.classifier.classify a.1.1.1.1.1.1 a.2) htest
    have heq : (fun p : Arg1 => p.1.2.2.1.1.contains (K.classifier.classify p.1.1.1.1.1.1 p.2)) =
        (fun p : Arg1 => p.1.2.2.1.1.any fun x =>
          x == K.classifier.classify p.1.1.1.1.1.1 p.2) := by
      funext p
      refine Bool.eq_iff_iff.mpr ?_
      rw [List.contains_iff_mem, List.any_eq_true]
      exact ⟨fun h => ⟨_, h, beq_self_eq_true _⟩, fun ⟨_, hm, he⟩ => beq_iff_eq.mp he ▸ hm⟩
    exact heq ▸ hany
  have hseenLen1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2.1.1.length) inp1 encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hseen1
  have hlenEq1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2.1.1.length == p.1.1.1.1.2)
      inp1 encBool := ComputableInPolyTime.unary_beq hseenLen1 hj1
  -- Reusable PPT builder for `(s_fn, seen', target', pushLog : Bool)` branches!
  let Core := (((ℕ × List Bool) × List Bool) × (List (List Bool) × Option (List Bool))) ×
    List (List Sym × List Bool)
  let encCore0 := encPair encUnary encBits
  let encCore1 := encPair encCore0 encBits
  let encCore2 := encPair encCore1 encST
  let encCore : Core ↪ List Bool := encPair encCore2 encTLog
  have hCoreBranch : ∀ (pushLog : Bool),
      IsPPTOn encCore (encPair encBits encSt) (fun q : Core => do
        let c ← K.prc.encode q.1.1.1.1 q.1.1.2
        let out ← K.model.run q.1.1.1.1 q.1.1.1.2 c
        return (encList encSym out,
          (q.1.2, if pushLog then (out, c) :: q.2 else q.2))) := by
    intro pushLog
    have hf2 := ComputableInPolyTime.fst encCore2 encTLog
    have hf1 := (ComputableInPolyTime.fst encCore1 encST).comp hf2
    have hκc := (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst encCore0 encBits).comp hf1)
    have hπc := (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.fst encCore0 encBits).comp hf1)
    have hsc := (ComputableInPolyTime.snd encCore0 encBits).comp hf1
    have hstc := (ComputableInPolyTime.snd encCore1 encST).comp hf2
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
    have hstAll := (hstc.comp hfCB).comp hfAll
    have htlAll := (htlc.comp hfCB).comp hfAll
    have hcAll := hsCB.comp hfAll
    have hlogOut : ComputableInPolyTime
        (fun q : (Core × List Bool) × List Sym => if pushLog then (q.2,
          q.1.2) :: q.1.1.2 else q.1.1.2)
        encAll encTLog := by
      cases pushLog
      · exact htlAll
      · exact ComputableInPolyTime.cons' (hout.prod hcAll) htlAll
    have hstep : IsPPTOn (encPair encCore encBits) (encPair encBits encSt)
        (fun q : Core × List Bool => do
          let out ← K.model.run q.1.1.1.1.1 q.1.1.1.1.2 q.2
          return (encList encSym out,
            (q.1.1.2, if pushLog then (out, q.2) :: q.1.2 else q.1.2))) := by
      dsimp only [encSt, encTargetState]
      simpa only [bind_pure_comp] using hrun.map_with
        (f := fun q out => (encList encSym out,
          (q.1.1.2, if pushLog then (out, q.2) :: q.1.2 else q.1.2)))
        (hout.encoding_comp.prod (hstAll.prod hlogOut))
    exact henc.bind_with hstep
  have hsReal1 : ComputableInPolyTime (fun p : Arg1 => K.prc.gen p.1.1.1.1.1.1
      (K.prg (K.cprf.eval p.1.1.1.1.1.1 p.1.1.1.2 (K.classifier.classify p.1.1.1.1.1.1 p.2))))
      inp1 encBits := by
    have h1 : ComputableInPolyTime (fun p : Arg1 =>
        (p.1.1.1.1.1.1, (p.1.1.1.2, K.classifier.classify p.1.1.1.1.1.1 p.2)))
        inp1 (encPair encUnary (encPair encBits encBits)) :=
      hκ1.prod (hmsk1.prod hcls1)
    have h2 : ComputableInPolyTime (fun p : Arg1 =>
        K.prg (K.cprf.eval p.1.1.1.1.1.1 p.1.1.1.2 (K.classifier.classify p.1.1.1.1.1.1 p.2)))
        inp1 encBits := K.prg_polyTime.comp (K.cprf.eval_polyTime.comp h1)
    exact K.prc.gen_polyTime.comp (hκ1.prod h2)
  have hstSame := hseen1.prod htgt1
  have hstCons := (ComputableInPolyTime.cons' hcls1 hseen1).prod htgt1
  have hstTarget := (ComputableInPolyTime.cons' hcls1 hseen1).prod
    ((ComputableInPolyTime.optionSome encBits).comp hcls1)
  have hbrRealSame := (hCoreBranch false).preprocess
    ((((hκ1.prod hπ1).prod hsReal1).prod hstSame).prod htlog1)
  have hbrRealCons := (hCoreBranch false).preprocess
    ((((hκ1.prod hπ1).prod hsReal1).prod hstCons).prod htlog1)
  have hbrTgtSame := (hCoreBranch true).preprocess
    ((((hκ1.prod hπ1).prod hsTgt1).prod hstSame).prod htlog1)
  have hbrTgtCons := (hCoreBranch true).preprocess
    ((((hκ1.prod hπ1).prod hsTgt1).prod hstTarget).prod htlog1)
  have hstep1 := IsPPTOn.cond hpol1 hbrRealSame
    (IsPPTOn.cond htgtEq1 hbrTgtSame
      (IsPPTOn.cond hcont1 hbrRealSame
        (IsPPTOn.cond hlenEq1 hbrTgtCons hbrRealCons)))
  let secondStep : Arg0 → List Sym → ProbComp (List Bool × TargetTrackState Sym) := fun p out' =>
    let q : Arg1 := (p, out')
    if K.cprf.evalPolicy q.1.1.1.1.1.1 (f q.1.1.1.1.1.1)
        (K.classifier.classify q.1.1.1.1.1.1 q.2) = true then
      do let c ← K.prc.encode q.1.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1.1
           (K.prg (K.cprf.eval q.1.1.1.1.1.1 q.1.1.1.2
             (K.classifier.classify q.1.1.1.1.1.1 q.2))))
         let out ← K.model.run q.1.1.1.1.1.1 q.1.2.1.2 c
         return (encList encSym out, ((q.1.2.2.1.1, q.1.2.2.1.2), q.1.2.2.2))
    else if (q.1.2.2.1.2 == some (K.classifier.classify q.1.1.1.1.1.1 q.2)) = true then
      do let c ← K.prc.encode q.1.1.1.1.1.1 q.1.1.1.1.1.2
         let out ← K.model.run q.1.1.1.1.1.1 q.1.2.1.2 c
         return (encList encSym out, ((q.1.2.2.1.1, q.1.2.2.1.2), (out, c) :: q.1.2.2.2))
    else if q.1.2.2.1.1.contains (K.classifier.classify q.1.1.1.1.1.1 q.2) = true then
      do let c ← K.prc.encode q.1.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1.1
           (K.prg (K.cprf.eval q.1.1.1.1.1.1 q.1.1.1.2
             (K.classifier.classify q.1.1.1.1.1.1 q.2))))
         let out ← K.model.run q.1.1.1.1.1.1 q.1.2.1.2 c
         return (encList encSym out, ((q.1.2.2.1.1, q.1.2.2.1.2), q.1.2.2.2))
    else if (q.1.2.2.1.1.length == q.1.1.1.1.2) = true then
      do let c ← K.prc.encode q.1.1.1.1.1.1 q.1.1.1.1.1.2
         let out ← K.model.run q.1.1.1.1.1.1 q.1.2.1.2 c
         return (encList encSym out,
           ((K.classifier.classify q.1.1.1.1.1.1 q.2 :: q.1.2.2.1.1,
             some (K.classifier.classify q.1.1.1.1.1.1 q.2)), (out, c) :: q.1.2.2.2))
    else
      do let c ← K.prc.encode q.1.1.1.1.1.1 (K.prc.gen q.1.1.1.1.1.1
           (K.prg (K.cprf.eval q.1.1.1.1.1.1 q.1.1.1.2
             (K.classifier.classify q.1.1.1.1.1.1 q.2))))
         let out ← K.model.run q.1.1.1.1.1.1 q.1.2.1.2 c
         return (encList encSym out,
           ((K.classifier.classify q.1.1.1.1.1.1 q.2 :: q.1.2.2.1.1, q.1.2.2.1.2),
             q.1.2.2.2))
  have hstep1' : IsPPTOn (encPair inp0 (encList encSym)) (encPair encBits (encTargetState encSym))
      (fun pair => secondStep pair.1 pair.2) :=
    hstep1.congr fun q => by
      dsimp only [secondStep, Function.comp_def]
      simp only [Bool.false_eq_true, ite_false, ite_true]
  refine (hsample.bind_with (second := secondStep) hstep1').congr fun ⟨caller, req, st⟩ => ?_
  rcases st with ⟨⟨seen, target⟩, tlog⟩
  unfold targetParamHandler
  simp only [pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  dsimp only [secondStep]

private theorem isPPTOn_targetWithKeyGame (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {δ : ℚ} {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    IsPPTOn (encPair encUnary encBits) encBool
      (fun p : ℕ × List Bool => targetWithKeyGame K f δ Q adv p.1 p.2) := by
  obtain ⟨outCap, houtCap_pt, houtCap_le⟩ := exists_modelRun_outCap K
  let enc0 := encPair encUnary encBits
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encBits
  let encSt := encTargetState encSym
  have hsplit : IsPPTOn enc0 encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (Q p.1)) :=
    isPPTOn_sampleDyadicIndex (hQ_pt.comp (ComputableInPolyTime.fst encUnary encBits))
  have hκ1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.1) enc1 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst enc0 encUnary)
  have hcond1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < Q p.1.1))
      enc1 encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd enc0 encUnary).prod
      (hQ_pt.comp hκ1))
  have hmsk : IsPPTOn enc1 encBits (fun p : (ℕ × List Bool) × ℕ => K.cprf.gen p.1.1) :=
    K.cprf.gen_ppt.preprocess hκ1
  have hκ2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ℕ) × List Bool => p.1.1.1)
      enc2 encUnary := hκ1.comp (ComputableInPolyTime.fst enc1 encBits)
  have hdk : IsPPTOn enc2 encBits
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool => K.cprf.constrain p.1.1.1 p.2 (f p.1.1.1)) :=
    K.cprf.constrain_ppt.preprocess
      (hκ2.prod ((ComputableInPolyTime.snd enc1 encBits).prod (hf_pt.comp hκ2)))
  let resFn : TargetCaller → List Bool → ℕ := fun caller π =>
    16 * outCap caller.1.1.1.1 π + 16 * K.classifier.attrLen caller.1.1.1.1 +
      16 * K.prc.codeLen caller.1.1.1.1 + 64
  have hres_pt : ComputableInPolyTime (fun p : TargetCaller × List Bool => resFn p.1 p.2)
      (encPair encTargetCaller encBits) encUnary := by
    have hκ : ComputableInPolyTime (fun p : TargetCaller × List Bool => p.1.1.1.1.1)
        (encPair encTargetCaller encBits) encUnary := by polytime
    have hcap := houtCap_pt.comp (hκ.prod (ComputableInPolyTime.snd encTargetCaller encBits))
    have hattr := K.classifier.attrLen_polyTime.comp hκ
    have hcode := K.prc.codeLen_polyTime.comp hκ
    dsimp only [resFn]; polytime
  have hrun : IsPPTOn encTargetCaller (encPair (encList encSym) encSt) (fun caller : TargetCaller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (targetParamHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1)
            caller.1.1.2 caller.1.1.1.2))
        (adv caller.1.1.1.1 caller.2)).run (([], none), [])) := by
    refine hadv.run_interpret_preprocess (operationEncoding := encUnit)
      (stateEncoding := encSt)
      (prepare := fun caller : TargetCaller => (caller.1.1.1.1, caller.2))
      (initial := fun _ => (([], none), []))
      (resources := resFn) (invariant := fun _ _ => True)
      (by polytime) (isPPTOn_targetParamHandler K hf_pt)
      (ComputableInPolyTime.const (encIn := encTargetCaller) (encOut := encSt) (([], none), []))
      (fun _ => trivial) hres_pt ?_
    rintro caller ⟨⟨⟩, π⟩ ⟨⟨seen, target⟩, tlog⟩ _ ⟨reply, st'⟩ hmem
    have hgrow : ∀ (out : List Sym) (x c : List Bool) (seen' : List (List Bool))
        (target' : Option (List Bool)) (tlog' : List (List Sym × List Bool)),
        (encList encSym out).length ≤ outCap caller.1.1.1.1 π →
        x.length = K.classifier.attrLen caller.1.1.1.1 →
        c.length = K.prc.codeLen caller.1.1.1.1 →
        (encList encBits seen').length ≤ (encList encBits seen).length + (2 * x.length + 4) →
        (encOption encBits target').length ≤ (encOption encBits target).length + (x.length + 2) →
        (encList (encPair (encList encSym) encBits) tlog').length ≤
          (encList (encPair (encList encSym) encBits) tlog).length +
            (4 * (encList encSym out).length + 2 * c.length + 6) →
        True ∧ (encList encSym out).length ≤ resFn caller π ∧
          (encSt ((seen', target'), tlog')).length ≤
            (encSt ((seen, target), tlog)).length + resFn caller π := by
      intro out x c seen' target' tlog' hout hx hc hsn ht hl
      refine ⟨trivial, by dsimp only [resFn]; omega, ?_⟩
      dsimp only [encSt, encTargetState, resFn] at hsn ht hl ⊢
      simp only [length_encPair]; omega
    have hcons_seen : ∀ x : List Bool,
        (encList encBits (x :: seen)).length ≤
          (encList encBits seen).length + (2 * x.length + 4) := by
      intro x
      have h0 : (encList encBits (x :: seen)).length ≤
          (encList encBits seen).length + (2 * x.length + 4) := by enc_len
      exact h0
    have hopt_some : ∀ x : List Bool,
        (encOption encBits (some x)).length ≤
          (encOption encBits target).length + (x.length + 2) := by
      intro x
      have h0 : (encOption encBits (some x)).length ≤ x.length + 2 := by enc_len
      omega
    have hcons_tlog : ∀ (out : List Sym) (c : List Bool),
        (encList (encPair (encList encSym) encBits) ((out, c) :: tlog)).length ≤
          (encList (encPair (encList encSym) encBits) tlog).length +
            (4 * (encList encSym out).length + 2 * c.length + 6) := by
      intro out c; enc_len
    unfold targetParamHandler at hmem
    simp only [pmf_norm, PMF.mem_support_bind_iff] at hmem
    obtain ⟨out', _, hmem1⟩ := hmem
    have hxlen : (K.classifier.classify caller.1.1.1.1 out').length =
        K.classifier.attrLen caller.1.1.1.1 := K.classifier.classify_length _ _
    split_ifs at hmem1
    all_goals
      simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem1
      obtain ⟨c, hc, out, hout, rfl, rfl⟩ := hmem1
      have hclen := K.prc.encode_length _ _ c hc
      have hout_le := houtCap_le _ _ c (le_of_eq hclen) out hout
    · exact hgrow out _ c seen target tlog hout_le hxlen hclen (by omega) (by omega) (by omega)
    · exact hgrow out _ c seen target _ hout_le hxlen hclen (by omega) (by omega) (hcons_tlog _ _)
    · exact hgrow out _ c seen target tlog hout_le hxlen hclen (by omega) (by omega) (by omega)
    · exact hgrow out _ c _ (some _) _ hout_le hxlen hclen (hcons_seen _) (hopt_some _)
        (hcons_tlog _ _)
    · exact hgrow out _ c _ target tlog hout_le hxlen hclen (hcons_seen _) (by omega) (by omega)
  let encOut := encPair encTargetCaller (encPair (encList encSym) encSt)
  have hfin : ComputableInPolyTime
      (fun p : TargetCaller × List Sym × TargetTrackState Sym =>
        (p.2.2.1.2 == some (K.classifier.classify p.1.1.1.1.1 p.2.1)) &&
          relHammingDistSetLtBool p.2.1 (p.2.2.2.map Prod.fst) δ &&
          !K.prc.decode p.1.1.1.1.1 p.1.1.1.1.2 (K.randRecover.recover p.1.1.1.1.1 p.2.1))
      encOut encBool := by
    have hfO := ComputableInPolyTime.fst encTargetCaller (encPair (encList encSym) encSt)
    have hsO := ComputableInPolyTime.snd encTargetCaller (encPair (encList encSym) encSt)
    have hκO : ComputableInPolyTime (fun p : TargetCaller × List Sym × TargetTrackState Sym =>
        p.1.1.1.1.1) encOut encUnary :=
      (by polytime : ComputableInPolyTime (fun c : TargetCaller => c.1.1.1.1)
        encTargetCaller encUnary).comp hfO
    have hsTgtO : ComputableInPolyTime (fun p : TargetCaller × List Sym × TargetTrackState Sym =>
        p.1.1.1.1.2) encOut encBits :=
      (by polytime : ComputableInPolyTime (fun c : TargetCaller => c.1.1.1.2)
        encTargetCaller encBits).comp hfO
    have houtO := (ComputableInPolyTime.fst (encList encSym) encSt).comp hsO
    have hstO := (ComputableInPolyTime.snd (encList encSym) encSt).comp hsO
    let encST := encPair (encList encBits) (encOption encBits)
    let encTLog := encList (encPair (encList encSym) encBits)
    have htgtO : ComputableInPolyTime (fun p : TargetCaller × List Sym × TargetTrackState Sym =>
        p.2.2.1.2) encOut (encOption encBits) :=
      (ComputableInPolyTime.snd (encList encBits) (encOption encBits)).comp
        ((ComputableInPolyTime.fst encST encTLog).comp hstO)
    have htlogO : ComputableInPolyTime (fun p : TargetCaller × List Sym × TargetTrackState Sym =>
        p.2.2.2) encOut encTLog := (ComputableInPolyTime.snd encST encTLog).comp hstO
    have hclsO := K.classifier.classify_polyTime.comp (hκO.prod houtO)
    have htgtEqO : ComputableInPolyTime (fun p : TargetCaller × List Sym × TargetTrackState Sym =>
        p.2.2.1.2 == some (K.classifier.classify p.1.1.1.1.1 p.2.1)) encOut encBool := by
      have hdec := ComputableInPolyTime.decide_eq' htgtO
        ((ComputableInPolyTime.optionSome encBits).comp hclsO)
      convert hdec using 1; funext p
      exact Bool.eq_iff_iff.mpr
        (by dsimp only [Function.comp_def]; rw [beq_iff_eq, decide_eq_true_eq])
    have houtsO : ComputableInPolyTime (fun p : TargetCaller × List Sym × TargetTrackState Sym =>
        p.2.2.2.map Prod.fst) encOut (encList (encList encSym)) :=
      (ComputableInPolyTime.map (ComputableInPolyTime.fst (encList encSym) encBits)).comp htlogO
    have hdistO := (computableInPolyTime_relHammingDistSetLtBool encSym δ).comp (houtO.prod houtsO)
    have hrecO := K.randRecover.recover_polyTime.comp (hκO.prod houtO)
    have hdecO := K.prc.decode_polyTime.comp (hκO.prod (hsTgtO.prod hrecO))
    have hnotDecO := ComputableInPolyTime.bool_not.comp hdecO
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (htgtEqO.prod hdistO)).prod hnotDecO)
  have hrunPost : IsPPTOn encTargetCaller encBool (fun caller : TargetCaller => do
      let (outStar, ((_, target), tlog)) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (targetParamHandler K caller.1.1.1.1 caller.1.2 (f caller.1.1.1.1)
            caller.1.1.2 caller.1.1.1.2))
        (adv caller.1.1.1.1 caller.2)).run (([], none), [])
      return (target == some (K.classifier.classify caller.1.1.1.1 outStar)) &&
        relHammingDistSetLtBool outStar (tlog.map Prod.fst) δ &&
        !K.prc.decode caller.1.1.1.1 caller.1.1.1.2
          (K.randRecover.recover caller.1.1.1.1 outStar)) := by
    simpa only [bind_pure_comp] using hrun.map_with
      (f := fun caller r =>
        (r.2.1.2 == some (K.classifier.classify caller.1.1.1.1 r.1)) &&
          relHammingDistSetLtBool r.1 (r.2.2.map Prod.fst) δ &&
          !K.prc.decode caller.1.1.1.1 caller.1.1.1.2
            (K.randRecover.recover caller.1.1.1.1 r.1)) hfin
  let secondMsk : ((ℕ × List Bool) × ℕ) → List Bool → ProbComp Bool := fun p msk => do
    let dk ← K.cprf.constrain p.1.1 msk (f p.1.1)
    let (outStar, ((_, target), tlog)) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (targetParamHandler K p.1.1 msk (f p.1.1) p.2 p.1.2))
      (adv p.1.1 dk)).run (([], none), [])
    return (target == some (K.classifier.classify p.1.1 outStar)) &&
      relHammingDistSetLtBool outStar (tlog.map Prod.fst) δ &&
      !K.prc.decode p.1.1 p.1.2 (K.randRecover.recover p.1.1 outStar)
  have hdkRun : IsPPTOn (encPair enc1 encBits) encBool (fun q => secondMsk q.1 q.2) :=
    hdk.bind_with (second := fun q dk => _) hrunPost
  have hbranchTrue := hmsk.bind_with (second := secondMsk) hdkRun
  let secondSplit : (ℕ × List Bool) → ℕ → ProbComp Bool := fun p j =>
    if decide (j < Q p.1) = true then
      do let msk ← K.cprf.gen p.1
         secondMsk (p, j) msk
    else pure false
  have hstep1 : IsPPTOn (encPair enc0 encUnary) encBool (fun pair => secondSplit pair.1 pair.2) :=
    IsPPTOn.cond hcond1 hbranchTrue
      (ComputableInPolyTime.const (encIn := enc1) (encOut := encBool) false).isPPTOn
  refine (hsplit.bind_with (second := secondSplit) hstep1).congr fun ⟨κ, sTgt⟩ => ?_
  unfold targetWithKeyGame
  simp only [pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  dsimp only [secondSplit, secondMsk]

private theorem isPPT_invertStrictMono_dist
    {g : ℕ → ℕ} (hg : ComputableInPolyTime g encUnary encUnary)
    {body : ℕ → List Bool → ProbComp Bool}
    (hbody : IsPPTOn (encPair encUnary encBits) encBool (fun p => body p.1 p.2)) :
    IsPPT encBool (fun m w =>
      match invertStrictMono g m with
      | none => pure false
      | some κ => body κ w) := by
  let inp := encPair encUnary encBits
  have hinv : ComputableInPolyTime (fun p : ℕ × List Bool => invertStrictMono g p.1)
      inp (encOption encUnary) :=
    (computableInPolyTime_invertStrictMono hg).comp (ComputableInPolyTime.fst encUnary encBits)
  have hcond_some := ComputableInPolyTime.optionIsSome hinv
  have hgetD : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((invertStrictMono g p.1).getD 0, p.2))
      inp (encPair encUnary encBits) :=
    (ComputableInPolyTime.optionGetDWithInput hinv
      (ComputableInPolyTime.const (encIn := inp) (encOut := encUnary) 0)).prod
      (ComputableInPolyTime.snd encUnary encBits)
  have hcomb : IsPPTOn inp encBool (fun p : ℕ × List Bool =>
      if (invertStrictMono g p.1).isSome then body ((invertStrictMono g p.1).getD 0) p.2
      else pure false) :=
    IsPPTOn.cond hcond_some (hbody.preprocess hgetD)
      (ComputableInPolyTime.const (encIn := inp) (encOut := encBool) false).isPPTOn
  refine (hcomb.congr fun p => ?_).isPPT
  cases invertStrictMono g p.1 <;> simp

private noncomputable def robPRGSeq (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) (w : List Bool) :
    ProbComp Bool :=
  targetWithKeyGame K f δ Q adv κ (K.prc.gen κ w)

private noncomputable def robPRGDistinguisher (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (δ : ℚ) (Q : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) : Distinguisher :=
  fun m w =>
    match invertStrictMono K.cprf.outLen m with
    | none => pure false
    | some κ => robPRGSeq K f δ Q adv κ w

private theorem isPPT_robPRGDistinguisher (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {δ : ℚ} {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    IsPPT encBool (robPRGDistinguisher K f δ Q adv) := by
  have hbase : IsPPTOn (encPair encUnary encBits) encBool
      (fun p : ℕ × List Bool => targetWithKeyGame K f δ Q adv p.1 p.2) :=
    isPPTOn_targetWithKeyGame K hf_pt hQ_pt hadv
  have hpre : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, K.prc.gen p.1 p.2))
      (encPair encUnary encBits) (encPair encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod K.prc.gen_polyTime
  have hbody : IsPPTOn (encPair encUnary encBits) encBool
      (fun p : ℕ × List Bool => robPRGSeq K f δ Q adv p.1 p.2) :=
    (hbase.preprocess hpre).congr fun _ => rfl
  exact isPPT_invertStrictMono_dist K.cprf.outLen_polyTime hbody

/-- **Step C2 (`targetRandCPRF_to_targetFreshPRC`, `main.tex:821`)**: switching the target
attribute's PRC key from `PRC.Gen(1^κ; PRG(r̃))` (`r̃` uniform) to fresh `PRC.Gen(1^κ)` is
computationally indistinguishable under PRG pseudorandomness. -/
theorem targetRandCPRF_to_targetFreshPRC (K : ConstructionComponents encSym)
    (hPRG : PRG K.prg K.prgLen) (hOutMono : StrictMono K.cprf.outLen)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {δ : ℚ} {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    Negligible fun κ =>
      Game.advantage
        (ProbComp.eval (targetRandCPRFGame K f δ Q adv κ))
        (ProbComp.eval (targetFreshPRCGame K f δ Q adv κ)) := by
  have hneg := negligible_comp_strictMono
    (hPRG.indistinguishable (robPRGDistinguisher K f δ Q adv)
      (isPPT_robPRGDistinguisher K hf_pt hQ_pt hadv)) hOutMono
  refine hneg.congr' (Filter.Eventually.of_forall fun κ => ?_)
  have hreal : distinguishingGame (generatorEnsemble K.prg (K.cprf.outLen κ))
      (robPRGDistinguisher K f δ Q adv (K.cprf.outLen κ)) =
      ProbComp.eval (targetRandCPRFGame K f δ Q adv κ) := by
    simp only [distinguishingGame_eq_bind, generatorEnsemble, robPRGDistinguisher, robPRGSeq,
      invertStrictMono_apply hOutMono, targetRandCPRFGame, pmf_norm, BitString.eval_sampleList,
      PMF.bind_map, Function.comp_def]
  have hideal : distinguishingGame (BitString.uniformList (K.prgLen (K.cprf.outLen κ)))
      (robPRGDistinguisher K f δ Q adv (K.cprf.outLen κ)) =
      ProbComp.eval (targetFreshPRCGame K f δ Q adv κ) := by
    simp only [distinguishingGame_eq_bind, robPRGDistinguisher, robPRGSeq,
      invertStrictMono_apply hOutMono, eval_targetFreshPRCGame, SecretKeyPRC.eval_genKey,
      K.prgLen_eq κ, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
  dsimp only
  rw [hreal, hideal]

end TargetTracking

end Papers.arxiv_2608_03174
