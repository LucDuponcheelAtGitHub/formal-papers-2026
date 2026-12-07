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

public import Papers.arxiv_2608_03174.Primitives
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-!
# Attribute-Based Watermarking Framework and Security Definitions

Formalizes Section 3 (`main.tex:494–607`) of Huang–Lee–Raffel–Tang (`arXiv:2608.03174v1`):

* Definition 7 (`main.tex:509–518`): Attribute-based watermarking scheme `ABWatermarkingScheme`.
* Definition 8 (`def:consistency`, `main.tex:523–534`): Consistency
  `ABWatermarkingScheme.IsConsistent`.
* Definition 9 (`def:adaptive robustness`, `main.tex:548–566`): Adaptive robustness with detection
  `ABWatermarkingScheme.IsFullAdaptiveRobust`.
* Definition 10 (`def:abundetectability`, `main.tex:571–588`): Attribute-based undetectability
  `ABWatermarkingScheme.IsUndetectable`.
* Definition 11 (`def:soundness`, `main.tex:592–607`): Soundness `ABWatermarkingScheme.IsSound`.

## Main definitions

* `Papers.arxiv_2608_03174.ABWatermarkingScheme`: the five efficient algorithms
  `Setup`, `Issue`, `Generate`, `Detect`, `MasterDetect`.
* `Papers.arxiv_2608_03174.ABWatermarkingScheme.IsConsistent`: authorized detection agrees with
  master detection except with negligible probability.
* `Papers.arxiv_2608_03174.ABWatermarkingScheme.fullRobustGame`,
  `ABWatermarkingScheme.IsFullAdaptiveRobust`: literal Definition 9 adaptive robustness game.
* `Papers.arxiv_2608_03174.ABWatermarkingScheme.envReal`, `envIdeal`, `IsUndetectable`:
  attribute-based undetectability environments and security notion.
* `Papers.arxiv_2608_03174.ABWatermarkingScheme.soundnessGame`, `IsSound`: soundness game and
  security notion.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- An attribute-based watermarking scheme `W` for a generative AI model over output alphabet `Sym`
(Definition 7, `main.tex:509–518`). -/
structure ABWatermarkingScheme {Sym : Type} [DecidableEq Sym] (encSym : Sym ↪ List Bool) where
  /-- Master key generation `Setup(1^κ) → msk`. -/
  setup : ℕ → ProbComp (List Bool)
  /-- Policy-scoped detection key issuance `Issue(msk, f) → dk_f`. -/
  issue : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Watermarked output generation `Generate(msk, π) → out`. -/
  generate : ℕ → List Bool → List Bool → ProbComp (List Sym)
  /-- Policy-scoped detection `Detect(dk_f, out) → Bool`. -/
  detect : ℕ → List Bool → List Sym → Bool
  /-- Master detection `MasterDetect(msk, out) → Bool`. -/
  masterDetect : ℕ → List Bool → List Sym → Bool
  /-- `Setup` is uniform strict PPT. -/
  setup_ppt : IsPPTOn encUnary encBits setup
  /-- `Issue` is uniform strict PPT. -/
  issue_ppt : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
    fun p => issue p.1 p.2.1 p.2.2
  /-- `Generate` is uniform strict PPT. -/
  generate_ppt : IsPPTOn (encPair encUnary (encPair encBits encBits)) (encList encSym)
    fun p => generate p.1 p.2.1 p.2.2
  /-- `Detect` is computable in deterministic polynomial time. -/
  detect_polyTime : ComputableInPolyTime (fun p => detect p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encBits (encList encSym))) encBool
  /-- `MasterDetect` is computable in deterministic polynomial time. -/
  masterDetect_polyTime : ComputableInPolyTime (fun p => masterDetect p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encBits (encList encSym))) encBool

namespace ABWatermarkingScheme

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-! ### Definition 8: Consistency (`def:consistency`, `main.tex:523–534`) -/

/-- Consistency failure experiment: `Detect(dk_f, out) ≠ MasterDetect(msk, out)`. -/
@[expose] noncomputable def consistencyFailGame (W : ABWatermarkingScheme encSym) (κ : ℕ)
    (f : List Bool) (out : List Sym) : ProbComp Bool := do
  let msk ← W.setup κ
  let dk ← W.issue κ msk f
  return decide (W.detect κ dk out ≠ W.masterDetect κ msk out)

theorem eval_consistencyFailGame (W : ABWatermarkingScheme encSym) (κ : ℕ)
    (f : List Bool) (out : List Sym) :
    ProbComp.eval (W.consistencyFailGame κ f out) =
      (ProbComp.eval (W.setup κ)).bind fun msk =>
        (ProbComp.eval (W.issue κ msk f)).map fun dk =>
          decide (W.detect κ dk out ≠ W.masterDetect κ msk out) := by
  change ProbComp.eval (do
    let msk ← W.setup κ
    let dk ← W.issue κ msk f
    return decide (W.detect κ dk out ≠ W.masterDetect κ msk out)) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- Consistency of an attribute-based watermarking scheme (Definition 8, `def:consistency`,
`main.tex:523–534`): for every valid policy family `f` and outcome family `out` authorized by `f`,
`Detect(dk_f, out) = MasterDetect(msk, out)` holds with probability `1 - negl(κ)`. -/
@[expose] def IsConsistent (W : ABWatermarkingScheme encSym) (C : OutputClassifier encSym)
    (validPolicy : ℕ → List Bool → Bool) (evalPolicy : ℕ → List Bool → List Bool → Bool) : Prop :=
  ∀ (f : ℕ → List Bool) (out : ℕ → List Sym),
    (∀ κ, validPolicy κ (f κ) = true) →
    (∀ κ, evalPolicy κ (f κ) (C.classify κ (out κ)) = true) →
    Negligible fun κ =>
      Game.succProbability (ProbComp.eval (W.consistencyFailGame κ (f κ) (out κ)))

/-! ### Definition 9: Adaptive Robustness with Detection (`main.tex:548–566`) -/

/-- Generation oracle handler recording all generated watermarked outputs in `S`
(Definition 9, `main.tex:561`). -/
@[expose] noncomputable def fullRobustHandler (W : ABWatermarkingScheme encSym) (κ : ℕ)
    (msk : List Bool) (req : Unit × List Bool) :
    StateT (List (List Sym)) ProbComp (List Bool) := fun S => do
  let out ← W.generate κ msk req.2
  return (encList encSym out, out :: S)

theorem eval_fullRobustHandler (W : ABWatermarkingScheme encSym) (κ : ℕ) (msk : List Bool)
    (req : Unit × List Bool) (S : List (List Sym)) :
    ProbComp.eval (W.fullRobustHandler κ msk req S) =
      (ProbComp.eval (W.generate κ msk req.2)).map fun out => (encList encSym out, out :: S) := by
  change ProbComp.eval (do
    let out ← W.generate κ msk req.2
    return (encList encSym out, out :: S)) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- Literal adaptive robustness security game `G^{Robust}_{κ, f, W}(A)` recording all generated
watermarked outputs `S` (Definition 9, `def:adaptive robustness`, `main.tex:558–564`). -/
@[expose] noncomputable def fullRobustGame (W : ABWatermarkingScheme encSym)
    (C : OutputClassifier encSym) (evalPolicy : ℕ → List Bool → List Bool → Bool)
    (δ : ℚ) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let msk ← W.setup κ
  let dk ← W.issue κ msk (f κ)
  let (outStar, S) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (W.fullRobustHandler κ msk)) (adv κ dk)).run []
  return decide (evalPolicy κ (f κ) (C.classify κ outStar) = false ∧
    relHammingDistSet outStar S < ENNReal.ofReal (δ : ℝ) ∧
    W.masterDetect κ msk outStar = false)

theorem eval_fullRobustGame (W : ABWatermarkingScheme encSym)
    (C : OutputClassifier encSym) (evalPolicy : ℕ → List Bool → List Bool → Bool)
    (δ : ℚ) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (W.fullRobustGame C evalPolicy δ f adv κ) =
      (ProbComp.eval (W.setup κ)).bind fun msk =>
        (ProbComp.eval (W.issue κ msk (f κ))).bind fun dk =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (W.fullRobustHandler κ msk)) (adv κ dk)).run [])).map fun p =>
            decide (evalPolicy κ (f κ) (C.classify κ p.1) = false ∧
              relHammingDistSet p.1 p.2 < ENNReal.ofReal (δ : ℝ) ∧
              W.masterDetect κ msk p.1 = false) := by
  change ProbComp.eval (do
    let msk ← W.setup κ
    let dk ← W.issue κ msk (f κ)
    let (outStar, S) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (W.fullRobustHandler κ msk)) (adv κ dk)).run []
    return decide (evalPolicy κ (f κ) (C.classify κ outStar) = false ∧
      relHammingDistSet outStar S < ENNReal.ofReal (δ : ℝ) ∧
      W.masterDetect κ msk outStar = false)) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- Literal adaptive robustness with detection against `δ`-fraction corruptions over all recorded
generations `S` (Definition 9, `main.tex:548–566`). -/
@[expose] def IsFullAdaptiveRobust (W : ABWatermarkingScheme encSym) (C : OutputClassifier encSym)
    (validPolicy : ℕ → List Bool → Bool) (evalPolicy : ℕ → List Bool → List Bool → Bool)
    (δ : ℚ) : Prop :=
  ∀ (f : ℕ → List Bool),
    ComputableInPolyTime f encUnary encBits →
    (∀ κ, validPolicy κ (f κ) = true) →
    ∀ (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)),
      IsOraclePPT (encList encSym) adv →
      Negligible fun κ =>
        Game.succProbability (ProbComp.eval (W.fullRobustGame C evalPolicy δ f adv κ))

/-! ### Definition 10: Undetectability (`def:abundetectability`, `main.tex:571–588`) -/

/-- Real environment `Env(1^κ, f)` for attribute-based undetectability (`main.tex:578–582`). -/
@[expose] noncomputable def envReal (W : ABWatermarkingScheme encSym) (f : ℕ → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) : ProbComp Bool := do
  let msk ← W.setup κ
  let dk ← W.issue κ msk (f κ)
  (adv κ dk).run fun req => encList encSym <$> W.generate κ msk req.2

theorem eval_envReal (W : ABWatermarkingScheme encSym) (f : ℕ → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (W.envReal f adv κ) =
      (ProbComp.eval (W.setup κ)).bind fun msk =>
        (ProbComp.eval (W.issue κ msk (f κ))).bind fun dk =>
          ProbComp.eval ((adv κ dk).run fun req => encList encSym <$> W.generate κ msk req.2) := by
  change ProbComp.eval (do
    let msk ← W.setup κ
    let dk ← W.issue κ msk (f κ)
    (adv κ dk).run fun req => encList encSym <$> W.generate κ msk req.2) = _
  simp [pmf_norm]

/-- Ideal environment `Env'(1^κ, f)` for attribute-based undetectability (`main.tex:583–587`):
on query `π`, sample `out ← Model(π)`; if `f(Classifier(out)) = 0` return `out`, otherwise return
a fresh watermarked output `out' ← Generate(msk, π)`. -/
@[expose] noncomputable def envIdeal (W : ABWatermarkingScheme encSym)
    (M : GenerativeModel encSym) (C : OutputClassifier encSym)
    (evalPolicy : ℕ → List Bool → List Bool → Bool) (f : ℕ → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) : ProbComp Bool := do
  let msk ← W.setup κ
  let dk ← W.issue κ msk (f κ)
  (adv κ dk).run fun req => do
    let out ← M.sample κ req.2
    if evalPolicy κ (f κ) (C.classify κ out) = false then
      return encList encSym out
    else
      encList encSym <$> W.generate κ msk req.2

theorem eval_envIdeal (W : ABWatermarkingScheme encSym)
    (M : GenerativeModel encSym) (C : OutputClassifier encSym)
    (evalPolicy : ℕ → List Bool → List Bool → Bool) (f : ℕ → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (W.envIdeal M C evalPolicy f adv κ) =
      (ProbComp.eval (W.setup κ)).bind fun msk =>
        (ProbComp.eval (W.issue κ msk (f κ))).bind fun dk =>
          ProbComp.eval ((adv κ dk).run fun req => do
            let out ← M.sample κ req.2
            if evalPolicy κ (f κ) (C.classify κ out) = false then
              return encList encSym out
            else
              encList encSym <$> W.generate κ msk req.2) := by
  change ProbComp.eval (do
    let msk ← W.setup κ
    let dk ← W.issue κ msk (f κ)
    (adv κ dk).run fun req => do
      let out ← M.sample κ req.2
      if evalPolicy κ (f κ) (C.classify κ out) = false then
        return encList encSym out
      else
        encList encSym <$> W.generate κ msk req.2) = _
  simp [pmf_norm]

/-- Attribute-based undetectability (Definition 10, `def:abundetectability`, `main.tex:571–588`):
for every valid polynomial-time policy family `f`, `Env(1^κ, f)` and `Env'(1^κ, f)` are
computationally indistinguishable to every uniform oracle-PPT adversary. -/
@[expose] def IsUndetectable (W : ABWatermarkingScheme encSym) (M : GenerativeModel encSym)
    (C : OutputClassifier encSym) (validPolicy : ℕ → List Bool → Bool)
    (evalPolicy : ℕ → List Bool → List Bool → Bool) : Prop :=
  ∀ (f : ℕ → List Bool),
    ComputableInPolyTime f encUnary encBits →
    (∀ κ, validPolicy κ (f κ) = true) →
    Game.Indistinguishable
      (fun adv κ => ProbComp.eval (W.envReal f adv κ))
      (fun adv κ => ProbComp.eval (W.envIdeal M C evalPolicy f adv κ))
      (IsOraclePPT encBool)

/-! ### Definition 11: Soundness (`def:soundness`, `main.tex:592–607`) -/

/-- Soundness security game `G^{Sound}_{κ, f, W}(A)` (Definition 11, `main.tex:600–605`). -/
@[expose] noncomputable def soundnessGame (W : ABWatermarkingScheme encSym)
    (C : OutputClassifier encSym) (evalPolicy : ℕ → List Bool → List Bool → Bool)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → ProbComp (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let msk ← W.setup κ
  let dk ← W.issue κ msk (f κ)
  let outStar ← adv κ dk
  return decide (evalPolicy κ (f κ) (C.classify κ outStar) = false ∧
    W.masterDetect κ msk outStar = true)

theorem eval_soundnessGame (W : ABWatermarkingScheme encSym)
    (C : OutputClassifier encSym) (evalPolicy : ℕ → List Bool → List Bool → Bool)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → ProbComp (List Sym)) (κ : ℕ) :
    ProbComp.eval (W.soundnessGame C evalPolicy f adv κ) =
      (ProbComp.eval (W.setup κ)).bind fun msk =>
        (ProbComp.eval (W.issue κ msk (f κ))).bind fun dk =>
          (ProbComp.eval (adv κ dk)).map fun outStar =>
            decide (evalPolicy κ (f κ) (C.classify κ outStar) = false ∧
              W.masterDetect κ msk outStar = true) := by
  change ProbComp.eval (do
    let msk ← W.setup κ
    let dk ← W.issue κ msk (f κ)
    let outStar ← adv κ dk
    return decide (evalPolicy κ (f κ) (C.classify κ outStar) = false ∧
      W.masterDetect κ msk outStar = true)) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- Soundness of an attribute-based watermarking scheme (Definition 11, `def:soundness`,
`main.tex:592–607`): no PPT adversary holding `dk_f` (without generation access) can produce an
unauthorized output accepted by `MasterDetect`, except with negligible probability. -/
@[expose] def IsSound (W : ABWatermarkingScheme encSym) (C : OutputClassifier encSym)
    (validPolicy : ℕ → List Bool → Bool) (evalPolicy : ℕ → List Bool → List Bool → Bool) : Prop :=
  ∀ (f : ℕ → List Bool),
    ComputableInPolyTime f encUnary encBits →
    (∀ κ, validPolicy κ (f κ) = true) →
    ∀ (adv : ℕ → List Bool → ProbComp (List Sym)),
      IsPPT (encList encSym) adv →
      Negligible fun κ =>
        Game.succProbability (ProbComp.eval (W.soundnessGame C evalPolicy f adv κ))

end ABWatermarkingScheme

end Papers.arxiv_2608_03174
