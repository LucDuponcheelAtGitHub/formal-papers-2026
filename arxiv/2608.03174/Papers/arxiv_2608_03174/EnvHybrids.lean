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

public import Papers.arxiv_2608_03174.CPRFHybrid
public import Papers.arxiv_2608_03174.Construction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Logged Environment Hybrids (Hops 1 and 2: CPRF and PRG)

Defines the logged watermark generation environments `env0Logged` (`Env`), `envCachedLogged`
(`Env₁` and `Env₂`), and `env3Logged` (`Env₃`) parameterized by an arbitrary oracle-PPT adversary
returning `α` and an arbitrary polynomial-time post-check `post` over the adversary's output and
the `(out, x)` generation log.

Proves the first two computational hops of Lemma 17 (`main.tex:862–909`) in this general logged
form so they serve both Lemma 17 (`Undetectability.lean`) and the `E_flip` bound in Lemma 16
(`AdaptiveRobustness.lean`):

* Hop 1 (`env0_to_env1_logged`): `Env → Env₁` via multi-challenge adaptive CPRF security
  (`cprfMultiChallenge_indistinguishable`).
* Hop 2 (`env1_to_env2_logged`): `Env₁ → Env₂` via pre-sampled lazy-table simulation and
  `Cslib.Crypto.sequenceTest_advantage` / `isPPTOn_sequenceTest` applied to PRG pseudorandomness.

## Main definitions

* `Papers.arxiv_2608_03174.env0Logged`: real Construction 1 logged environment (`Env`).
* `Papers.arxiv_2608_03174.envCachedHandler`, `envCachedLogged`: cached unauthorized-seed
  logged environment (`Env₁` with PRG outputs, `Env₂` with uniform seeds).
* `Papers.arxiv_2608_03174.env3Handler`, `env3Logged`: unwatermarked-on-unauthorized logged
  environment (`Env₃`).

## Main results

* `Papers.arxiv_2608_03174.assocLookup_map`: mapping values commutes with `assocLookup`.
* `Papers.arxiv_2608_03174.env0_to_env1_logged`: Hop 1 (`Env → Env₁`).
* `Papers.arxiv_2608_03174.env1_to_env2_logged`: Hop 2 (`Env₁ → Env₂`).
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Mapping stored values commutes with `assocLookup`. -/
theorem assocLookup_map {α β γ : Type} [BEq α] (g : β → γ) (tbl : List (α × β)) (key : α) :
    assocLookup (tbl.map (Prod.map id g)) key = (assocLookup tbl key).map g := by
  induction tbl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, Prod.map_apply, id_eq, assocLookup_cons]
    cases (key == k) <;> simp [ih]

/-! ### Logged Watermarking Environments (`Env`, `Env₁`, `Env₂`, `Env₃`) -/

section EnvDefs

variable {Sym α : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-- Real logged watermarking environment (`Env`): runs `adv κ dk` against Construction 1's
`loggedGenHandler` and evaluates `post κ dk outStar log`. -/
@[expose] noncomputable def env0Logged (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let (outStar, log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (K.loggedGenHandler κ msk)) (adv κ dk)).run []
  return post κ dk outStar log

theorem eval_env0Logged (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp.eval (env0Logged K f adv post κ) =
      (ProbComp.eval (K.cprf.gen κ)).bind fun msk =>
        (ProbComp.eval (K.cprf.constrain κ msk (f κ))).bind fun dk =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (K.loggedGenHandler κ msk)) (adv κ dk)).run [])).bind fun p =>
            PMF.pure (post κ dk p.1 p.2) := by
  change ProbComp.eval (do
    let msk ← K.cprf.gen κ
    let dk ← K.cprf.constrain κ msk (f κ)
    let (outStar, log) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (K.loggedGenHandler κ msk)) (adv κ dk)).run []
    return post κ dk outStar log) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- Cached unauthorized-seed generation handler: authorized attributes use `PRG(CPRF.Eval(msk, x))`,
while distinct unauthorized attributes lazily sample and cache a PRC key-generation seed `w` from
`seedSource`. -/
@[expose] noncomputable def envCachedHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (seedSource : ProbComp (List Bool)) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Sym × List Bool)) ProbComp (List Bool) :=
  fun (cache, log) => do
    let out' ← K.model.sample κ req.2
    let x := K.classifier.classify κ out'
    if K.cprf.evalPolicy κ f x = true then do
      let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
      let c ← K.prc.encode κ s
      let out ← K.model.run κ req.2 c
      return (encList encSym out, (cache, (out, x) :: log))
    else
      match assocLookup cache x with
      | some w => do
        let s := K.prc.gen κ w
        let c ← K.prc.encode κ s
        let out ← K.model.run κ req.2 c
        return (encList encSym out, (cache, (out, x) :: log))
      | none => do
        let w ← seedSource
        let s := K.prc.gen κ w
        let c ← K.prc.encode κ s
        let out ← K.model.run κ req.2 c
        return (encList encSym out, ((x, w) :: cache, (out, x) :: log))

theorem eval_envCachedHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (seedSource : ProbComp (List Bool)) (req : Unit × List Bool)
    (cache : List (List Bool × List Bool)) (log : List (List Sym × List Bool)) :
    ProbComp.eval (envCachedHandler K κ msk f seedSource req (cache, log)) =
      (ProbComp.eval (K.model.sample κ req.2)).bind fun out' =>
        let x := K.classifier.classify κ out'
        if K.cprf.evalPolicy κ f x = true then
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))).bind
            fun c => (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
              (encList encSym out, (cache, (out, x) :: log))
        else
          match assocLookup cache x with
          | some w =>
            (ProbComp.eval (K.prc.encode κ (K.prc.gen κ w))).bind fun c =>
              (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
                (encList encSym out, (cache, (out, x) :: log))
          | none =>
            (ProbComp.eval seedSource).bind fun w =>
              (ProbComp.eval (K.prc.encode κ (K.prc.gen κ w))).bind fun c =>
                (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
                  (encList encSym out, ((x, w) :: cache, (out, x) :: log)) := by
  dsimp only [envCachedHandler]
  rw [ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true
  · simp [hpol, pmf_norm, PMF.map, Function.comp_def]
  · simp only [hpol]
    cases assocLookup cache (K.classifier.classify κ out') <;>
      simp [pmf_norm, PMF.map, Function.comp_def]

/-- Logged environment with lazily cached unauthorized PRC seeds drawn from `seedSource κ`
(`Env₁` when `seedSource κ = K.prg <$> BitString.sampleList (K.cprf.outLen κ)`, and `Env₂` when
`seedSource κ = BitString.sampleList (K.prc.randLen κ)`). -/
@[expose] noncomputable def envCachedLogged (K : ConstructionComponents encSym)
    (seedSource : ℕ → ProbComp (List Bool)) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let (outStar, (_, log)) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (envCachedHandler K κ msk (f κ) (seedSource κ))) (adv κ dk)).run ([], [])
  return post κ dk outStar log

theorem eval_envCachedLogged (K : ConstructionComponents encSym)
    (seedSource : ℕ → ProbComp (List Bool)) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp.eval (envCachedLogged K seedSource f adv post κ) =
      (ProbComp.eval (K.cprf.gen κ)).bind fun msk =>
        (ProbComp.eval (K.cprf.constrain κ msk (f κ))).bind fun dk =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (envCachedHandler K κ msk (f κ) (seedSource κ)))
            (adv κ dk)).run ([], []))).bind fun p =>
            PMF.pure (post κ dk p.1 p.2.2) := by
  change ProbComp.eval (do
    let msk ← K.cprf.gen κ
    let dk ← K.cprf.constrain κ msk (f κ)
    let (outStar, (_, log)) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (envCachedHandler K κ msk (f κ) (seedSource κ))) (adv κ dk)).run ([], [])
    return post κ dk outStar log) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- `Env₃` generation handler: authorized attributes watermark via Construction 1, while
unauthorized attributes output a fresh unwatermarked sample `out ← M.sample κ π`. -/
@[expose] noncomputable def env3Handler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) :
    StateT (List (List Sym × List Bool)) ProbComp (List Bool) := fun log => do
  let out' ← K.model.sample κ req.2
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f x = true then do
    let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
    let c ← K.prc.encode κ s
    let out ← K.model.run κ req.2 c
    return (encList encSym out, (out, x) :: log)
  else do
    let out ← K.model.sample κ req.2
    return (encList encSym out, (out, x) :: log)

theorem eval_env3Handler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) (log : List (List Sym × List Bool)) :
    ProbComp.eval (env3Handler K κ msk f req log) =
      (ProbComp.eval (K.model.sample κ req.2)).bind fun out' =>
        let x := K.classifier.classify κ out'
        if K.cprf.evalPolicy κ f x = true then
          (ProbComp.eval (K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x))))).bind
            fun c => (ProbComp.eval (K.model.run κ req.2 c)).map fun out =>
              (encList encSym out, (out, x) :: log)
        else
          (ProbComp.eval (K.model.sample κ req.2)).map fun out =>
            (encList encSym out, (out, x) :: log) := by
  dsimp only [env3Handler]
  rw [ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true <;>
    simp [hpol, pmf_norm, PMF.map, Function.comp_def]

/-- Logged `Env₃` environment (`main.tex:897–901`). -/
@[expose] noncomputable def env3Logged (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let (outStar, log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (env3Handler K κ msk (f κ))) (adv κ dk)).run []
  return post κ dk outStar log

theorem eval_env3Logged (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp.eval (env3Logged K f adv post κ) =
      (ProbComp.eval (K.cprf.gen κ)).bind fun msk =>
        (ProbComp.eval (K.cprf.constrain κ msk (f κ))).bind fun dk =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (env3Handler K κ msk (f κ))) (adv κ dk)).run [])).bind fun p =>
            PMF.pure (post κ dk p.1 p.2) := by
  change ProbComp.eval (do
    let msk ← K.cprf.gen κ
    let dk ← K.cprf.constrain κ msk (f κ)
    let (outStar, log) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (env3Handler K κ msk (f κ))) (adv κ dk)).run []
    return post κ dk outStar log) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

end EnvDefs

/-! ### Reusable Polynomial Output-Length Cap for `K.model.run` -/

/-- Explicit polynomial upper bound on `(encList encSym out).length` for any output produced by
`K.model.run κ π c` with `c.length ≤ K.prc.codeLen κ`. -/
theorem exists_modelRun_outCap {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym) :
    ∃ cap : ℕ → List Bool → ℕ,
      ComputableInPolyTime (fun p : ℕ × List Bool => cap p.1 p.2)
        (encPair encUnary encBits) encUnary ∧
      ∀ κ π c, c.length ≤ K.prc.codeLen κ →
        ∀ out ∈ (ProbComp.eval (K.model.run κ π c)).support,
          (encList encSym out).length ≤ cap κ π := by
  obtain ⟨cm, dm, hlen⟩ := K.model.run_ppt.length_le
  let cap : ℕ → List Bool → ℕ :=
    fun κ π => cm * (2 * κ + 1 + (2 * π.length + 1 + K.prc.codeLen κ) + 1) ^ dm
  refine ⟨cap, ?_, ?_⟩
  · have hcode : ComputableInPolyTime (fun p : ℕ × List Bool => K.prc.codeLen p.1)
        (encPair encUnary encBits) encUnary :=
      K.prc.codeLen_polyTime.comp (ComputableInPolyTime.fst encUnary encBits)
    dsimp only [cap]
    polytime
  · intro κ π c hc out hout
    have h1 : (encList encSym out).length ≤
        cm * ((encPair encUnary (encPair encBits encBits) (κ, π, c)).length + 1) ^ dm :=
      hlen (κ, π, c) out hout
    have h2 : (encPair encUnary (encPair encBits encBits) (κ, π, c)).length + 1 ≤
        2 * κ + 1 + (2 * π.length + 1 + K.prc.codeLen κ) + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    exact h1.trans (Nat.mul_le_mul_left cm (Nat.pow_le_pow_left h2 dm))

/-! ### Hop 1 (`Env → Env₁`): Reduction to Multi-Challenge Adaptive CPRF Security -/

section Hop1

variable {Sym α : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool} {encA : α ↪ List Bool}

/-- Open stateful handler turning a `Unit` CPRF oracle (`x ↦ r_x`) into Construction 1's logged
generation oracle (`π ↦ (out, (out, x) :: log)`). -/
private noncomputable def cprfToGenHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (req : Unit × List Bool) :
    StateT (List (List Sym × List Bool)) (WordOracleComp Unit) (List Bool) := fun log => do
  let out' ← ProbOracleComp.sample (K.model.sample κ req.2)
  let x := K.classifier.classify κ out'
  let r ← List.take (K.cprf.outLen κ) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)
  let s := K.prc.gen κ (K.prg r)
  let c ← ProbOracleComp.sample (K.prc.encode κ s)
  let out ← ProbOracleComp.sample (K.model.run κ req.2 c)
  return (encList encSym out, (out, x) :: log)

/-- Multi-challenge CPRF distinguisher simulating `env0Logged` (against `cprfMultiRealHandler`)
and `envCachedLogged` (against `cprfMultiIdealHandler`). -/
private noncomputable def hop1Distinguisher (K : ConstructionComponents encSym)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) :
    OracleDistinguisher := fun κ dk => do
  let (outStar, log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (cprfToGenHandler K κ)) (adv κ dk)).run []
  return post κ dk outStar log

private theorem isOraclePPT_cprfToGenHandler (K : ConstructionComponents encSym) :
    let encCaller := encPair encUnary encBits
    let encLog := encList (encPair (encList encSym) encBits)
    IsOraclePPTOn (encHandlerCall encCaller encUnit encLog) (encPair encBits encLog)
      (fun ⟨caller, req, log⟩ => cprfToGenHandler K caller.1 req log) := by
  intro encCaller encLog
  let encReq := encPair encUnit encBits
  let encRS := encPair encReq encLog
  let inp0 := encPair encCaller encRS
  let Arg0 := (ℕ × List Bool) × (Unit × List Bool) × List (List Sym × List Bool)
  have hκ0 : ComputableInPolyTime (fun p : Arg0 => p.1.1) inp0 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst encCaller encRS)
  have hπ0 : ComputableInPolyTime (fun p : Arg0 => p.2.1.2) inp0 encBits :=
    (ComputableInPolyTime.snd encUnit encBits).comp
      ((ComputableInPolyTime.fst encReq encLog).comp (ComputableInPolyTime.snd encCaller encRS))
  have hlog0 : ComputableInPolyTime (fun p : Arg0 => p.2.2) inp0 encLog :=
    (ComputableInPolyTime.snd encReq encLog).comp (ComputableInPolyTime.snd encCaller encRS)
  have hsample : IsOraclePPTOn (Operation := Unit) inp0 (encList encSym)
      (fun p : Arg0 => ProbOracleComp.sample (K.model.sample p.1.1 p.2.1.2)) :=
    (K.model.isPPTOn_sample.preprocess (hκ0.prod hπ0)).isOraclePPTOn
  let inp1 := encPair inp0 (encList encSym)
  let Arg1 := Arg0 × List Sym
  have h01 : ComputableInPolyTime (fun p : Arg1 => p.1) inp1 inp0 :=
    ComputableInPolyTime.fst inp0 (encList encSym)
  have hκ1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1) inp1 encUnary := hκ0.comp h01
  have hcls1 : ComputableInPolyTime (fun p : Arg1 => K.classifier.classify p.1.1.1 p.2)
      inp1 encBits :=
    K.classifier.classify_polyTime.comp (hκ1.prod (ComputableInPolyTime.snd inp0 (encList encSym)))
  have houtLen1 : ComputableInPolyTime (fun p : Arg1 => K.cprf.outLen p.1.1.1) inp1 encUnary :=
    K.cprf.outLen_polyTime.comp hκ1
  have hquery : IsOraclePPTOn inp1 encBits (fun p : Arg1 =>
      List.take (K.cprf.outLen p.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), K.classifier.classify p.1.1.1 p.2)) :=
    IsOraclePPTOn.query_take () hcls1 houtLen1
  let inp2 := encPair inp1 encBits
  let Arg2 := Arg1 × List Bool
  have h12 : ComputableInPolyTime (fun p : Arg2 => p.1) inp2 inp1 :=
    ComputableInPolyTime.fst inp1 encBits
  have hκ2 : ComputableInPolyTime (fun p : Arg2 => p.1.1.1.1) inp2 encUnary := hκ1.comp h12
  have hs2 : ComputableInPolyTime (fun p : Arg2 => K.prc.gen p.1.1.1.1 (K.prg p.2))
      inp2 encBits :=
    K.prc.gen_polyTime.comp (hκ2.prod (K.prg_polyTime.comp (ComputableInPolyTime.snd inp1 encBits)))
  have henc : IsOraclePPTOn (Operation := Unit) inp2 encBits
      (fun p : Arg2 => ProbOracleComp.sample (K.prc.encode p.1.1.1.1
        (K.prc.gen p.1.1.1.1 (K.prg p.2)))) :=
    (K.prc.encode_ppt.preprocess (hκ2.prod hs2)).isOraclePPTOn
  let inp3 := encPair inp2 encBits
  let Arg3 := Arg2 × List Bool
  have h23 : ComputableInPolyTime (fun p : Arg3 => p.1) inp3 inp2 :=
    ComputableInPolyTime.fst inp2 encBits
  have h03 : ComputableInPolyTime (fun p : Arg3 => p.1.1.1) inp3 inp0 :=
    h01.comp (h12.comp h23)
  have hrun : IsOraclePPTOn (Operation := Unit) inp3 (encList encSym)
      (fun p : Arg3 => ProbOracleComp.sample (K.model.run p.1.1.1.1.1 p.1.1.1.2.1.2 p.2)) :=
    (K.model.run_ppt.preprocess
      ((hκ0.comp h03).prod
        ((hπ0.comp h03).prod (ComputableInPolyTime.snd inp2 encBits)))).isOraclePPTOn
  let inp4 := encPair inp3 (encList encSym)
  let Arg4 := Arg3 × List Sym
  have h34 : ComputableInPolyTime (fun p : Arg4 => p.1) inp4 inp3 :=
    ComputableInPolyTime.fst inp3 (encList encSym)
  have hret : ComputableInPolyTime
      (fun p : Arg4 =>
        (encList encSym p.2,
          (p.2, K.classifier.classify p.1.1.1.1.1.1 p.1.1.1.2) :: p.1.1.1.1.2.2))
      inp4 (encPair encBits encLog) := by
    have hout4 : ComputableInPolyTime (fun p : Arg4 => p.2) inp4 (encList encSym) :=
      ComputableInPolyTime.snd inp3 (encList encSym)
    have hencOut4 : ComputableInPolyTime (fun p : Arg4 => encList encSym p.2) inp4 encBits :=
      hout4.encoding_comp
    have hcls4 : ComputableInPolyTime
        (fun p : Arg4 => K.classifier.classify p.1.1.1.1.1.1 p.1.1.1.2) inp4 encBits :=
      hcls1.comp (h12.comp (h23.comp h34))
    have hlog4 : ComputableInPolyTime (fun p : Arg4 => p.1.1.1.1.2.2) inp4 encLog :=
      hlog0.comp (h03.comp h34)
    have hcons : ComputableInPolyTime
        (fun p : Arg4 =>
          (p.2, K.classifier.classify p.1.1.1.1.1.1 p.1.1.1.2) :: p.1.1.1.1.2.2)
        inp4 encLog :=
      ComputableInPolyTime.cons' (hout4.prod hcls4) hlog4
    exact hencOut4.prod hcons
  have hstep3 : IsOraclePPTOn (Operation := Unit) inp3 (encPair encBits encLog)
      (fun p : Arg3 => do
        let out ← ProbOracleComp.sample (K.model.run p.1.1.1.1.1 p.1.1.1.2.1.2 p.2)
        return (encList encSym out,
          (out, K.classifier.classify p.1.1.1.1.1 p.1.1.2) :: p.1.1.1.2.2)) := by
    simpa only [bind_pure_comp] using hrun.map_with
      (f := fun p out =>
        (encList encSym out,
          (out, K.classifier.classify p.1.1.1.1.1 p.1.1.2) :: p.1.1.1.2.2)) hret
  exact hsample.bind_with (hquery.bind_with (henc.bind_with hstep3))

private theorem isOraclePPT_hop1Distinguisher (K : ConstructionComponents encSym)
    {adv : ℕ → List Bool → WordOracleComp Unit α} (hadv : IsOraclePPT encA adv)
    {post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) encBool) :
    IsOraclePPT encBool (hop1Distinguisher K adv post) := by
  obtain ⟨outCap, houtCap_pt, houtCap_le⟩ := exists_modelRun_outCap K
  let encCaller := encPair encUnary encBits
  let encLog := encList (encPair (encList encSym) encBits)
  let resFn : (ℕ × List Bool) → List Bool → ℕ :=
    fun caller π => 4 * outCap caller.1 π + 2 * K.classifier.attrLen caller.1 + 10
  have hres_pt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => resFn p.1 p.2)
      (encPair encCaller encBits) encUnary := by
    have hcap : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => outCap p.1.1 p.2)
        (encPair encCaller encBits) encUnary :=
      houtCap_pt.comp (show ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2))
        (encPair encCaller encBits) (encPair encUnary encBits) by
        dsimp only [encCaller]; polytime)
    have hattr : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => K.classifier.attrLen p.1.1)
        (encPair encCaller encBits) encUnary :=
      K.classifier.attrLen_polyTime.comp (show ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => p.1.1) (encPair encCaller encBits) encUnary by
        dsimp only [encCaller]; polytime)
    dsimp only [resFn]
    polytime
  have hrun : IsOraclePPTOn encCaller (encPair encA encLog) (fun caller : ℕ × List Bool =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (cprfToGenHandler K caller.1)) (adv caller.1 caller.2)).run []) := by
    refine hadv.run_interpret_preprocess_open (operationEncoding := encUnit)
      (stateEncoding := encLog)
      (prepare := id) (initial := fun _ => []) (resources := resFn) (invariant := fun _ _ => True)
      ComputableInPolyTime.id'
      (isOraclePPT_cprfToGenHandler K)
      (ComputableInPolyTime.const (encIn := encCaller) (encOut := encLog) [])
      (fun _ => trivial) hres_pt ?_
    rintro caller ⟨⟨⟩, π⟩ log _ ⟨reply, log'⟩ hmem
    unfold cprfToGenHandler at hmem
    supp_cases hmem with ⟨out', -, r, -, c, hc, out, hout, rfl, rfl⟩
    have hc_mem : c ∈ (ProbComp.eval (K.prc.encode caller.1
        (K.prc.gen caller.1 (K.prg r)))).support := by
      simpa [ProbComp.support_eval] using hc
    have hc_len : c.length = K.prc.codeLen caller.1 := K.prc.encode_length caller.1 _ c hc_mem
    have hout_mem : out ∈ (ProbComp.eval (K.model.run caller.1 π c)).support := by
      simpa [ProbComp.support_eval] using hout
    have hout_le : (encList encSym out).length ≤ outCap caller.1 π :=
      houtCap_le caller.1 π c (le_of_eq hc_len) out hout_mem
    have hx_len : (K.classifier.classify caller.1 out').length = K.classifier.attrLen caller.1 :=
      K.classifier.classify_length caller.1 out'
    refine ⟨trivial, ?_, ?_⟩
    · dsimp only [resFn]; omega
    · dsimp only [encLog, resFn]
      have hgrow : (encList (encPair (encList encSym) encBits)
          ((out, K.classifier.classify caller.1 out') :: log)).length ≤
          (encList (encPair (encList encSym) encBits) log).length +
            (4 * (encList encSym out).length +
              2 * (K.classifier.classify caller.1 out').length + 6) := by enc_len
      omega
  have hfin : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × α × List (List Sym × List Bool) =>
        post p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encCaller (encPair encA encLog)) encBool :=
    hpost.comp (show ComputableInPolyTime
      (fun p : (ℕ × List Bool) × α × List (List Sym × List Bool) =>
        (((p.1.1, p.1.2), p.2.1), p.2.2))
      (encPair encCaller (encPair encA encLog))
      (encPair (encPair (encPair encUnary encBits) encA) encLog) by
      dsimp only [encCaller, encLog]; polytime)
  have hm := hrun.map_with (f := fun p r => post p.1 p.2 r.1 r.2) hfin
  refine (hm.congr fun p State oracle s => ?_).isOraclePPT
  simp only [hop1Distinguisher, bind_pure_comp]

private lemma runWith_cprfToGen_step {State : Type}
    (K : ConstructionComponents encSym) (κ : ℕ)
    (ext : Unit × List Bool → StateT State PMF (List Bool))
    (π : List Bool) (log : List (List Sym × List Bool)) (st : State) :
    (ProbOracleComp.runWith ext (cprfToGenHandler K κ ((), π) log) st).map
        (fun ⟨⟨a, l'⟩, st'⟩ => (a, l', st')) =
      (K.model.sample κ π).eval.bind fun out' =>
        let x := K.classifier.classify κ out'
        (ext ((), x) st).bind fun ⟨r, st'⟩ =>
          let s := K.prc.gen κ (K.prg (List.take (K.cprf.outLen κ) r))
          (K.prc.encode κ s).eval.bind fun c =>
            (K.model.run κ π c).eval.map fun out =>
              (encList encSym out, (out, x) :: log, st') := by
  have hsample : ∀ {γ : Type} (p : ProbComp γ) (s : State),
      ProbOracleComp.runWith ext (ProbOracleComp.sample p) s =
        (ProbComp.eval p).map (·, s) := by
    intro γ p s
    rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.sample,
      OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
    have hread := OracleComp.run_interpret_stateless
      (m := PMF) (oracle := ProbComp.unifOracle) p s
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
  unfold cprfToGenHandler
  simp only [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.query,
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.interpret_pure, OracleComp.sumHandler, StateT.run_bind, StateT.run_map,
    StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure]
  have h1 := hsample (K.model.sample κ π) st
  rw [ProbOracleComp.runWith_eq_run_interpret] at h1
  rw [h1, PMF.bind_map, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  simp only [Function.comp_def, PMF.bind_map, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, st'⟩ _ => ?_
  have h2 := hsample (K.prc.encode κ (K.prc.gen κ (K.prg (List.take (K.cprf.outLen κ) r)))) st'
  rw [ProbOracleComp.runWith_eq_run_interpret] at h2
  rw [h2, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  have h3 := hsample (K.model.run κ π c) st'
  rw [ProbOracleComp.runWith_eq_run_interpret] at h3
  simp only [Function.comp_def]
  rw [h3, PMF.bind_map]
  simp only [Function.comp_def, PMF.pure_bind, PMF.map]

private theorem eval_hop1_real (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp.eval (cprfMultiRealGame K.cprf f (hop1Distinguisher K adv post) κ) =
      ProbComp.eval (env0Logged K f adv post κ) := by
  simp only [eval_cprfMultiRealGame, hop1Distinguisher, eval_env0Logged]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [eval_run_interpret_probComp, eval_run_interpret_probComp]
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
  rw [← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_run_interpret,
    PMF.bind_map]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q state =>
      (ProbOracleComp.runWith
        (fun q' s' => ProbComp.eval ((cprfMultiRealHandler K.cprf κ msk q').run s'))
        ((cprfToGenHandler K κ q).run state.1) state.2).map fun ⟨⟨a, l'⟩, st'⟩ => (a, l', st'))
    (oracle' := fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s))
    (represent := Prod.fst)
    (step := by
      rintro ⟨⟨⟩, π⟩ ⟨log, ⟨⟩⟩
      change ((ProbOracleComp.runWith _ (cprfToGenHandler K κ ((), π) log) ()).map _).map _ =
        ProbComp.eval (K.loggedGenHandler κ msk ((), π) log)
      rw [runWith_cprfToGen_step]
      simp only [ConstructionComponents.eval_loggedGenHandler,
        ConstructionComponents.eval_generateWithAttr, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      have hxlen : (K.classifier.classify κ out').length = K.cprf.inLen κ := by
        rw [K.classifier.classify_length, K.attrLen_eq]
      have htake : List.take (K.cprf.outLen κ)
            (K.cprf.eval κ msk (K.classifier.classify κ out')) =
            K.cprf.eval κ msk (K.classifier.classify κ out') :=
        List.take_of_length_le (le_of_eq (K.cprf.eval_length κ msk _ hxlen))
      change (ProbComp.eval (cprfMultiRealHandler K.cprf κ msk
        ((), K.classifier.classify κ out') ())).bind _ = _
      simp only [eval_cprfMultiRealHandler, hxlen, ite_true, pmf_norm, htake, PMF.map,
        Function.comp_def])
    (program := adv κ dk) (s := ([], ()))
  rw [← ProbOracleComp.runWith_eq_run_interpret, ← hsim, PMF.bind_map]
  rfl

private theorem eval_hop1_ideal (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp.eval (cprfMultiIdealGame K.cprf f (hop1Distinguisher K adv post) κ) =
      ProbComp.eval (envCachedLogged K
        (fun κ => K.prg <$> BitString.sampleList (K.cprf.outLen κ)) f adv post κ) := by
  simp only [eval_cprfMultiIdealGame, hop1Distinguisher, eval_envCachedLogged]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [eval_run_interpret_probComp, eval_run_interpret_probComp]
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
  rw [← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_run_interpret,
    PMF.bind_map]
  let rep : List (List Sym × List Bool) × List (List Bool × List Bool) →
      List (List Bool × List Bool) × List (List Sym × List Bool) :=
    fun ⟨log, cache⟩ => (cache.map (Prod.map id K.prg), log)
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := fun q state =>
      (ProbOracleComp.runWith
        (fun q' s' => ProbComp.eval ((cprfMultiIdealHandler K.cprf κ msk (f κ) q').run s'))
        ((cprfToGenHandler K κ q).run state.1) state.2).map fun ⟨⟨a, l'⟩, st'⟩ => (a, l', st'))
    (oracle' := fun q s =>
      ProbComp.eval ((envCachedHandler K κ msk (f κ)
        (K.prg <$> BitString.sampleList (K.cprf.outLen κ)) q).run s))
    (represent := rep)
    (invariant := fun state => ∀ p ∈ state.2, p.2.length = K.cprf.outLen κ)
    (preserve := by
      rintro ⟨⟨⟩, π⟩ ⟨log, cache⟩ hinv a ⟨log', cache'⟩ hmem
      change (a, log', cache') ∈
        ((ProbOracleComp.runWith _ (cprfToGenHandler K κ ((), π) log) cache).map _).support at hmem
      rw [runWith_cprfToGen_step] at hmem
      supp_cases hmem with ⟨out', -, ⟨r, cache0⟩, hr, c, -, out, -, _, _, rfl⟩
      change (r, cache0) ∈ (ProbComp.eval
        (cprfMultiIdealHandler K.cprf κ msk (f κ) ((), K.classifier.classify κ out') cache)).support
        at hr
      have hxlen : (K.classifier.classify κ out').length = K.cprf.inLen κ := by
        rw [K.classifier.classify_length, K.attrLen_eq]
      rw [eval_cprfMultiIdealHandler] at hr
      simp only [hxlen, ite_true] at hr
      by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
      · simp only [hpol, ite_true, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
        exact hr.2 ▸ hinv
      · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
          Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false] at hr
        cases hlook : assocLookup cache (K.classifier.classify κ out') with
        | some v =>
          simp only [hlook, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
          exact hr.2 ▸ hinv
        | none =>
          simp only [hlook, PMF.mem_support_map_iff, Prod.mk.injEq] at hr
          obtain ⟨y, hy, _, rfl⟩ := hr
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact BitString.length_of_mem_support_uniformList hy
          · exact hinv p hp')
    (step := by
      rintro ⟨⟨⟩, π⟩ ⟨log, cache⟩ hinv
      change ((ProbOracleComp.runWith _ (cprfToGenHandler K κ ((), π) log) cache).map _).map _ =
        ProbComp.eval (envCachedHandler K κ msk (f κ)
          (K.prg <$> BitString.sampleList (K.cprf.outLen κ)) ((), π) (rep (log, cache)))
      rw [runWith_cprfToGen_step]
      unfold envCachedHandler
      simp only [pmf_norm, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      have hxlen : (K.classifier.classify κ out').length = K.cprf.inLen κ := by
        rw [K.classifier.classify_length, K.attrLen_eq]
      change (ProbComp.eval (cprfMultiIdealHandler K.cprf κ msk (f κ)
          ((), K.classifier.classify κ out') cache)).bind _ = _
      rw [eval_cprfMultiIdealHandler]
      simp only [hxlen, ite_true]
      by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
      · have htake : List.take (K.cprf.outLen κ)
            (K.cprf.eval κ msk (K.classifier.classify κ out')) =
            K.cprf.eval κ msk (K.classifier.classify κ out') :=
          List.take_of_length_le (le_of_eq (K.cprf.eval_length κ msk _ hxlen))
        simp only [hpol, ite_true, pmf_norm, htake, PMF.map, rep]
      · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
          Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false, rep, assocLookup_map]
        cases hlook : assocLookup cache (K.classifier.classify κ out') with
        | some v =>
          have hvlen : v.length = K.cprf.outLen κ := hinv _ (assocLookup_eq_some_mem hlook)
          have htake : List.take (K.cprf.outLen κ) v = v := List.take_of_length_le (le_of_eq hvlen)
          simp only [Option.map_some, pmf_norm, htake, PMF.map]
        | none =>
          simp only [Option.map_none, pmf_norm, BitString.eval_sampleList, PMF.bind_map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
          have hylen : y.length = K.cprf.outLen κ := BitString.length_of_mem_support_uniformList hy
          have htake : List.take (K.cprf.outLen κ) y = y := List.take_of_length_le (le_of_eq hylen)
          simp only [Function.comp_def, htake, List.map_cons, Prod.map_apply, id_eq, PMF.map])
    (program := adv κ dk) (s := ([], [])) (hs := by simp)
  rw [← ProbOracleComp.runWith_eq_run_interpret]
  have hpost := congrArg (fun p => p.bind fun q => PMF.pure (post κ dk q.1 q.2.2)) hsim
  simp only [PMF.bind_map, Function.comp_def, rep] at hpost
  exact hpost

/-- **Hop 1 (`Env → Env₁`)**: replacing `CPRF.Eval(msk, x)` on unauthorized attributes with lazily
cached fresh PRG outputs is computationally indistinguishable under adaptive CPRF security. -/
theorem env0_to_env1_logged (K : ConstructionComponents encSym)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    (hf_valid : ∀ κ, K.cprf.validPolicy κ (f κ) = true)
    {adv : ℕ → List Bool → WordOracleComp Unit α} (hadv : IsOraclePPT encA adv)
    {post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) encBool) :
    Negligible fun κ =>
      Game.advantage
        (ProbComp.eval (env0Logged K f adv post κ))
        (ProbComp.eval (envCachedLogged K
          (fun κ => K.prg <$> BitString.sampleList (K.cprf.outLen κ)) f adv post κ)) := by
  have h := cprfMultiChallenge_indistinguishable K.cprf hAdapt hf_pt hf_valid
    (isOraclePPT_hop1Distinguisher K hadv hpost)
  refine h.congr' (Filter.Eventually.of_forall fun κ => ?_)
  dsimp only
  rw [eval_hop1_real, eval_hop1_ideal]

end Hop1

/-! ### Hop 2 (`Env₁ → Env₂`): Pre-Sampled Lazy-Table Reduction to PRG Pseudorandomness -/

section Hop2

variable {Sym α : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool} {encA : α ↪ List Bool}

private abbrev PreState (Sym : Type) : Type :=
  (List (List Bool × List Bool) × List (List Bool)) × List (List Sym × List Bool)

/-- Closed stateful handler consuming pre-sampled unauthorized PRC seeds from `rem` (truncating
each popped seed to `K.prc.randLen κ` so arbitrary inputs stay resource-bounded). -/
private noncomputable def preSampledHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) :
    StateT (PreState Sym) ProbComp (List Bool) := fun ((cache, rem), log) => do
  let out' ← K.model.sample κ req.2
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f x = true then do
    let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
    let c ← K.prc.encode κ s
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((cache, rem), (out, x) :: log))
  else
    match assocLookup cache x with
    | some w => do
      let s := K.prc.gen κ w
      let c ← K.prc.encode κ s
      let out ← K.model.run κ req.2 c
      return (encList encSym out, ((cache, rem), (out, x) :: log))
    | none => do
      let w := List.take (K.prc.randLen κ) (rem.headD [])
      let s := K.prc.gen κ w
      let c ← K.prc.encode κ s
      let out ← K.model.run κ req.2 c
      return (encList encSym out, (((x, w) :: cache, rem.tail), (out, x) :: log))

/-- Pre-sampled test fed to `Cslib.Crypto.sequenceTest` for Hop 2 (`Env₁ → Env₂`). -/
private noncomputable def preSampledEnv (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool)
    (κ : ℕ) (ws : List (List Bool)) : ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let (outStar, (_, log)) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (preSampledHandler K κ msk (f κ))) (adv κ dk)).run (([], ws), [])
  return post κ dk outStar log

/-- Consuming `remLen ≥ qBound` independent pre-sampled seeds from `OracleComp.replicate remLen μ`
has the exact same joint `(output, log)` law as lazy sampling from `μ`. -/
private theorem preSampled_eq_lazy_of_queryBounded (K : ConstructionComponents encSym)
    (κ : ℕ) (msk f : List Bool) {μ : ProbComp (List Bool)}
    (hμ_len : ∀ w ∈ (ProbComp.eval μ).support, w.length = K.prc.randLen κ)
    {prog : WordOracleComp Unit α} {rem : ℕ} (hb : prog.IsQueryBounded rem)
    (remLen : ℕ) (hrem : rem ≤ remLen)
    (cache : List (List Bool × List Bool)) (log : List (List Sym × List Bool)) :
    (ProbComp.eval (OracleComp.replicate remLen μ)).bind (fun ws =>
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((preSampledHandler K κ msk f q).run s))
        prog ((cache, ws), log)).map fun p => (p.1, p.2.2)) =
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((envCachedHandler K κ msk f μ q).run s))
      prog (cache, log)).map fun p => (p.1, p.2.2) := by
  induction hb generalizing remLen cache log with
  | pure a n =>
    simp [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure, StateT.run_pure,
      PMF.bind_const]
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
      have hih := ih a remLen (by simpa using hrem) cache log
      simpa only [ProbOracleComp.runWith_eq_run_interpret] using hih
    | inr req =>
      simp only [Sum.elim_inr] at hrem
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.map_bind]
      change (ProbComp.eval (OracleComp.replicate remLen μ)).bind (fun ws =>
        (ProbComp.eval (preSampledHandler K κ msk f req ((cache, ws), log))).bind _) =
        (ProbComp.eval (envCachedHandler K κ msk f μ req (cache, log))).bind _
      conv_lhs =>
        arg 2; ext ws; arg 1; dsimp only [preSampledHandler]
      conv_rhs =>
        arg 1; dsimp only [envCachedHandler]
      simp only [pmf_norm, PMF.bind_bind]
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true
      · simp only [hpol, ite_true, pmf_norm, PMF.bind_bind, PMF.pure_bind]
        rw [PMF.bind_comm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
        rw [PMF.bind_comm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
        have hih := ih (encList encSym out) remLen (by omega) cache
          ((out, K.classifier.classify κ out') :: log)
        simpa only [ProbOracleComp.runWith_eq_run_interpret] using hih
      · have hpolF : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = false :=
          Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false]
        cases hlook : assocLookup cache (K.classifier.classify κ out') with
        | some w =>
          simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind]
          rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
          rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
          have hih := ih (encList encSym out) remLen (by omega) cache
            ((out, K.classifier.classify κ out') :: log)
          simpa only [ProbOracleComp.runWith_eq_run_interpret] using hih
        | none =>
          obtain ⟨remLen', rfl⟩ : ∃ m, remLen = m + 1 := ⟨remLen - 1, by omega⟩
          rw [OracleComp.replicate_succ]
          simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind, List.headD_cons,
            List.tail_cons]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun w hw => ?_
          have htake : List.take (K.prc.randLen κ) w = w :=
            List.take_of_length_le (le_of_eq (hμ_len w hw))
          simp only [htake]
          rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
          rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
          have hih := ih (encList encSym out) remLen' (by omega)
            ((K.classifier.classify κ out', w) :: cache)
            ((out, K.classifier.classify κ out') :: log)
          simpa only [ProbOracleComp.runWith_eq_run_interpret] using hih

private theorem eval_replicate_preSampledEnv (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool)
    {μ : ℕ → ProbComp (List Bool)}
    (hμ_len : ∀ κ, ∀ w ∈ (ProbComp.eval (μ κ)).support, w.length = K.prc.randLen κ)
    {Q : ℕ → ℕ}
    (hQ : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support,
        (adv κ dk).IsQueryBounded (Q κ))
    (κ : ℕ) :
    ProbComp.eval (OracleComp.replicate (Q κ) (μ κ) >>= preSampledEnv K f adv post κ) =
      ProbComp.eval (envCachedLogged K μ f adv post κ) := by
  simp only [preSampledEnv, envCachedLogged, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk hdk => ?_
  have hsim := preSampled_eq_lazy_of_queryBounded K κ msk (f κ) (hμ_len κ)
    (hQ κ msk hmsk dk hdk) (Q κ) le_rfl [] []
  have hpost' := congrArg (fun p => p.map fun q => post κ dk q.1 q.2) hsim
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hpost'
  simp only [eval_run_interpret_probComp, PMF.map, Function.comp_def] at hpost' ⊢
  exact hpost'

private theorem isPPTOn_preSampledHandler (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits) :
    let encCaller := encPair (encPair (encPair encUnary (encList encBits)) encBits) encBits
    let encState := encPair (encPair (encList (encPair encBits encBits)) (encList encBits))
      (encList (encPair (encList encSym) encBits))
    IsPPTOn (encPair encCaller (encPair (encPair encUnit encBits) encState))
      (encPair encBits encState)
      (fun ⟨caller, req, st⟩ =>
        preSampledHandler K caller.1.1.1 caller.1.2 (f caller.1.1.1) req st) := by
  intro encCaller encState
  let enc0 := encPair encUnary (encList encBits)
  let enc1 := encPair enc0 encBits
  let encReq := encPair encUnit encBits
  let encCache := encList (encPair encBits encBits)
  let encRem := encList encBits
  let encCR := encPair encCache encRem
  let encLog := encList (encPair (encList encSym) encBits)
  let encRS := encPair encReq encState
  let Caller := ((ℕ × List (List Bool)) × List Bool) × List Bool
  let inp0 := encPair encCaller encRS
  let Arg0 := Caller × (Unit × List Bool) × PreState Sym
  have hcal0 : ComputableInPolyTime (fun p : Arg0 => p.1) inp0 encCaller :=
    ComputableInPolyTime.fst encCaller encRS
  have hκ0 : ComputableInPolyTime (fun p : Arg0 => p.1.1.1.1) inp0 encUnary :=
    (ComputableInPolyTime.fst encUnary encRem).comp
      ((ComputableInPolyTime.fst enc0 encBits).comp
        ((ComputableInPolyTime.fst enc1 encBits).comp hcal0))
  have hmsk0 : ComputableInPolyTime (fun p : Arg0 => p.1.1.2) inp0 encBits :=
    (ComputableInPolyTime.snd enc0 encBits).comp
      ((ComputableInPolyTime.fst enc1 encBits).comp hcal0)
  have hrs0 : ComputableInPolyTime (fun p : Arg0 => p.2) inp0 encRS :=
    ComputableInPolyTime.snd encCaller encRS
  have hπ0 : ComputableInPolyTime (fun p : Arg0 => p.2.1.2) inp0 encBits :=
    (ComputableInPolyTime.snd encUnit encBits).comp
      ((ComputableInPolyTime.fst encReq encState).comp hrs0)
  have hst0 : ComputableInPolyTime (fun p : Arg0 => p.2.2) inp0 encState :=
    (ComputableInPolyTime.snd encReq encState).comp hrs0
  have hcache0 : ComputableInPolyTime (fun p : Arg0 => p.2.2.1.1) inp0 encCache :=
    (ComputableInPolyTime.fst encCache encRem).comp
      ((ComputableInPolyTime.fst encCR encLog).comp hst0)
  have hrem0 : ComputableInPolyTime (fun p : Arg0 => p.2.2.1.2) inp0 encRem :=
    (ComputableInPolyTime.snd encCache encRem).comp
      ((ComputableInPolyTime.fst encCR encLog).comp hst0)
  have hlog0 : ComputableInPolyTime (fun p : Arg0 => p.2.2.2) inp0 encLog :=
    (ComputableInPolyTime.snd encCR encLog).comp hst0
  have hsample : IsPPTOn inp0 (encList encSym)
      (fun p : Arg0 => K.model.sample p.1.1.1.1 p.2.1.2) :=
    K.model.isPPTOn_sample.preprocess (hκ0.prod hπ0)
  let inp1 := encPair inp0 (encList encSym)
  let Arg1 := Arg0 × List Sym
  have h01 : ComputableInPolyTime (fun p : Arg1 => p.1) inp1 inp0 :=
    ComputableInPolyTime.fst inp0 (encList encSym)
  have hκ1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.1.1) inp1 encUnary := hκ0.comp h01
  have hmsk1 : ComputableInPolyTime (fun p : Arg1 => p.1.1.1.2) inp1 encBits := hmsk0.comp h01
  have hf1 : ComputableInPolyTime (fun p : Arg1 => f p.1.1.1.1.1) inp1 encBits := hf_pt.comp hκ1
  have hcls1 : ComputableInPolyTime (fun p : Arg1 => K.classifier.classify p.1.1.1.1.1 p.2)
      inp1 encBits :=
    K.classifier.classify_polyTime.comp (hκ1.prod (ComputableInPolyTime.snd inp0 (encList encSym)))
  have hcache1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2.1.1) inp1 encCache :=
    hcache0.comp h01
  have hrem1 : ComputableInPolyTime (fun p : Arg1 => p.1.2.2.1.2) inp1 encRem :=
    hrem0.comp h01
  have hpol1 : ComputableInPolyTime
      (fun p : Arg1 => K.cprf.evalPolicy p.1.1.1.1.1 (f p.1.1.1.1.1)
        (K.classifier.classify p.1.1.1.1.1 p.2)) inp1 encBool :=
    K.cprf.evalPolicy_polyTime.comp (hκ1.prod (hf1.prod hcls1))
  have hlook1 : ComputableInPolyTime
      (fun p : Arg1 => assocLookup p.1.2.2.1.1 (K.classifier.classify p.1.1.1.1.1 p.2))
      inp1 (encOption encBits) :=
    computableInPolyTime_assocLookup hcache1 hcls1
  have hlookSome1 : ComputableInPolyTime
      (fun p : Arg1 => (assocLookup p.1.2.2.1.1 (K.classifier.classify p.1.1.1.1.1 p.2)).isSome)
      inp1 encBool :=
    ComputableInPolyTime.optionIsSome hlook1
  let nextPair : Arg1 → List Bool × (List (List Bool × List Bool) × List (List Bool)) := fun p =>
    let κ := p.1.1.1.1.1
    let msk := p.1.1.1.2
    let x := K.classifier.classify κ p.2
    let cache := p.1.2.2.1.1
    let rem := p.1.2.2.1.2
    if K.cprf.evalPolicy κ (f κ) x then
      (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)), (cache, rem))
    else if (assocLookup cache x).isSome then
      (K.prc.gen κ ((assocLookup cache x).getD []), (cache, rem))
    else
      let w := List.take (K.prc.randLen κ) (rem.headD [])
      (K.prc.gen κ w, ((x, w) :: cache, rem.tail))
  have hnextPair : ComputableInPolyTime nextPair inp1 (encPair encBits encCR) := by
    have hsAuth : ComputableInPolyTime
        (fun p : Arg1 => K.prc.gen p.1.1.1.1.1
          (K.prg (K.cprf.eval p.1.1.1.1.1 p.1.1.1.2 (K.classifier.classify p.1.1.1.1.1 p.2))))
        inp1 encBits :=
      K.prc.gen_polyTime.comp (hκ1.prod
        (K.prg_polyTime.comp (K.cprf.eval_polyTime.comp (hκ1.prod (hmsk1.prod hcls1)))))
    have hget1 : ComputableInPolyTime
        (fun p : Arg1 => (assocLookup p.1.2.2.1.1 (K.classifier.classify p.1.1.1.1.1 p.2)).getD [])
        inp1 encBits :=
      ComputableInPolyTime.optionGetDWithInput hlook1
        (ComputableInPolyTime.const (encIn := inp1) (encOut := encBits) [])
    have hsHit : ComputableInPolyTime
        (fun p : Arg1 => K.prc.gen p.1.1.1.1.1
          ((assocLookup p.1.2.2.1.1 (K.classifier.classify p.1.1.1.1.1 p.2)).getD []))
        inp1 encBits :=
      K.prc.gen_polyTime.comp (hκ1.prod hget1)
    have hwMiss : ComputableInPolyTime
        (fun p : Arg1 => List.take (K.prc.randLen p.1.1.1.1.1) (p.1.2.2.1.2.headD []))
        inp1 encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        ((ComputableInPolyTime.headD (encA := encBits) []).comp hrem1)
        (K.prc.randLen_polyTime.comp hκ1)
    have hsMiss : ComputableInPolyTime
        (fun p : Arg1 => K.prc.gen p.1.1.1.1.1
          (List.take (K.prc.randLen p.1.1.1.1.1) (p.1.2.2.1.2.headD []))) inp1 encBits :=
      K.prc.gen_polyTime.comp (hκ1.prod hwMiss)
    have hcrMiss : ComputableInPolyTime
        (fun p : Arg1 =>
          ((K.classifier.classify p.1.1.1.1.1 p.2,
            List.take (K.prc.randLen p.1.1.1.1.1) (p.1.2.2.1.2.headD [])) :: p.1.2.2.1.1,
            p.1.2.2.1.2.tail)) inp1 encCR :=
      ((ComputableInPolyTime.cons (encPair encBits encBits)).comp
        ((hcls1.prod hwMiss).prod hcache1)).prod
        ((ComputableInPolyTime.listTail encBits).comp hrem1)
    exact ComputableInPolyTime.ite hpol1 (hsAuth.prod (hcache1.prod hrem1))
      (ComputableInPolyTime.ite hlookSome1 (hsHit.prod (hcache1.prod hrem1))
        (hsMiss.prod hcrMiss))
  have henc1 : IsPPTOn inp1 encBits (fun p : Arg1 => K.prc.encode p.1.1.1.1.1 (nextPair p).1) :=
    K.prc.encode_ppt.preprocess
      (hκ1.prod ((ComputableInPolyTime.fst encBits encCR).comp hnextPair))
  let inp2 := encPair inp1 encBits
  let Arg2 := Arg1 × List Bool
  have h12 : ComputableInPolyTime (fun p : Arg2 => p.1) inp2 inp1 :=
    ComputableInPolyTime.fst inp1 encBits
  have h02 : ComputableInPolyTime (fun p : Arg2 => p.1.1) inp2 inp0 := h01.comp h12
  have hrun2 : IsPPTOn inp2 (encList encSym)
      (fun p : Arg2 => K.model.run p.1.1.1.1.1.1 p.1.1.2.1.2 p.2) :=
    K.model.run_ppt.preprocess
      ((hκ0.comp h02).prod ((hπ0.comp h02).prod (ComputableInPolyTime.snd inp1 encBits)))
  let inp3 := encPair inp2 (encList encSym)
  let Arg3 := Arg2 × List Sym
  have h23 : ComputableInPolyTime (fun p : Arg3 => p.1) inp3 inp2 :=
    ComputableInPolyTime.fst inp2 (encList encSym)
  have hret3 : ComputableInPolyTime
      (fun p : Arg3 =>
        (encList encSym p.2,
          ((nextPair p.1.1).2,
            (p.2, K.classifier.classify p.1.1.1.1.1.1.1 p.1.1.2) :: p.1.1.1.2.2.2)))
      inp3 (encPair encBits encState) := by
    have hout3 : ComputableInPolyTime (fun p : Arg3 => p.2) inp3 (encList encSym) :=
      ComputableInPolyTime.snd inp2 (encList encSym)
    have hencOut3 : ComputableInPolyTime (fun p : Arg3 => encList encSym p.2) inp3 encBits :=
      hout3.encoding_comp
    have harg1 : ComputableInPolyTime (fun p : Arg3 => p.1.1) inp3 inp1 := h12.comp h23
    have hcr3 : ComputableInPolyTime (fun p : Arg3 => (nextPair p.1.1).2) inp3 encCR :=
      (ComputableInPolyTime.snd encBits encCR).comp (hnextPair.comp harg1)
    have hcls3 : ComputableInPolyTime
        (fun p : Arg3 => K.classifier.classify p.1.1.1.1.1.1.1 p.1.1.2) inp3 encBits :=
      hcls1.comp harg1
    have hlog3 : ComputableInPolyTime (fun p : Arg3 => p.1.1.1.2.2.2) inp3 encLog :=
      hlog0.comp (h02.comp h23)
    have hcons3 : ComputableInPolyTime
        (fun p : Arg3 =>
          (p.2, K.classifier.classify p.1.1.1.1.1.1.1 p.1.1.2) :: p.1.1.1.2.2.2)
        inp3 encLog :=
      ComputableInPolyTime.cons' (hout3.prod hcls3) hlog3
    exact hencOut3.prod (hcr3.prod hcons3)
  have hstep2 : IsPPTOn inp2 (encPair encBits encState)
      (fun p : Arg2 => do
        let out ← K.model.run p.1.1.1.1.1.1 p.1.1.2.1.2 p.2
        return (encList encSym out,
          ((nextPair p.1).2,
            (out, K.classifier.classify p.1.1.1.1.1.1 p.1.2) :: p.1.1.2.2.2))) := by
    simpa only [bind_pure_comp] using hrun2.map_with
      (f := fun p out =>
        (encList encSym out,
          ((nextPair p.1).2,
            (out, K.classifier.classify p.1.1.1.1.1.1 p.1.2) :: p.1.1.2.2.2))) hret3
  have hcomb : IsPPTOn inp0 (encPair encBits encState)
      (fun p : Arg0 => do
        let out' ← K.model.sample p.1.1.1.1 p.2.1.2
        let c ← K.prc.encode p.1.1.1.1 (nextPair (p, out')).1
        let out ← K.model.run p.1.1.1.1 p.2.1.2 c
        return (encList encSym out,
          ((nextPair (p, out')).2,
            (out, K.classifier.classify p.1.1.1.1 out') :: p.2.2.2))) :=
    hsample.bind_with (henc1.bind_with hstep2)
  refine hcomb.congr fun ⟨caller, ⟨⟨⟩, π⟩, ⟨⟨cache, rem⟩, log⟩⟩ => ?_
  unfold preSampledHandler
  simp only [pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  dsimp only [nextPair]
  by_cases hpol : K.cprf.evalPolicy caller.1.1.1 (f caller.1.1.1)
      (K.classifier.classify caller.1.1.1 out') = true
  · simp [hpol, PMF.map, Function.comp_def]
  · have hpolF : K.cprf.evalPolicy caller.1.1.1 (f caller.1.1.1)
        (K.classifier.classify caller.1.1.1 out') = false := Bool.eq_false_iff.mpr hpol
    simp only [hpolF, Bool.false_eq_true, ite_false]
    cases hlook : assocLookup cache (K.classifier.classify caller.1.1.1 out') <;>
      simp [PMF.map, Function.comp_def]

private theorem isPPTOn_preSampledEnv (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {adv : ℕ → List Bool → WordOracleComp Unit α} (hadv : IsOraclePPT encA adv)
    {post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) encBool) :
    IsPPTOn (encPair encUnary (encList encBits)) encBool
      (fun p => preSampledEnv K f adv post p.1 p.2) := by
  obtain ⟨outCap, houtCap_pt, houtCap_le⟩ := exists_modelRun_outCap K
  let enc0 := encPair encUnary (encList encBits)
  let enc1 := encPair enc0 encBits
  let encCaller := encPair enc1 encBits
  let Caller := ((ℕ × List (List Bool)) × List Bool) × List Bool
  let encState := encPair (encPair (encList (encPair encBits encBits)) (encList encBits))
    (encList (encPair (encList encSym) encBits))
  have hgen : IsPPTOn enc0 encBits (fun p : ℕ × List (List Bool) => K.cprf.gen p.1) :=
    K.cprf.gen_ppt.preprocess (ComputableInPolyTime.fst encUnary (encList encBits))
  have hcon : IsPPTOn enc1 encBits
      (fun p : (ℕ × List (List Bool)) × List Bool => K.cprf.constrain p.1.1 p.2 (f p.1.1)) :=
    K.cprf.constrain_ppt.preprocess ((show ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => p.1.1) enc1 encUnary by
      dsimp only [enc1, enc0]; polytime).prod
      ((ComputableInPolyTime.snd enc0 encBits).prod (hf_pt.comp (show ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool => p.1.1) enc1 encUnary by
        dsimp only [enc1, enc0]; polytime))))
  let resFn : Caller → List Bool → ℕ := fun caller π =>
    16 * outCap caller.1.1.1 π + 20 * K.classifier.attrLen caller.1.1.1 +
      10 * K.prc.randLen caller.1.1.1 + 40
  have hres_pt : ComputableInPolyTime (fun p : Caller × List Bool => resFn p.1 p.2)
      (encPair encCaller encBits) encUnary := by
    have hκ : ComputableInPolyTime (fun p : Caller × List Bool => p.1.1.1.1)
        (encPair encCaller encBits) encUnary := by
      dsimp only [encCaller, enc1, enc0]; polytime
    have hcap : ComputableInPolyTime (fun p : Caller × List Bool => outCap p.1.1.1.1 p.2)
        (encPair encCaller encBits) encUnary :=
      houtCap_pt.comp (hκ.prod (ComputableInPolyTime.snd encCaller encBits))
    have hattr : ComputableInPolyTime
        (fun p : Caller × List Bool => K.classifier.attrLen p.1.1.1.1)
        (encPair encCaller encBits) encUnary :=
      K.classifier.attrLen_polyTime.comp hκ
    have hrand : ComputableInPolyTime
        (fun p : Caller × List Bool => K.prc.randLen p.1.1.1.1)
        (encPair encCaller encBits) encUnary :=
      K.prc.randLen_polyTime.comp hκ
    dsimp only [resFn]
    polytime
  have hrun : IsPPTOn encCaller (encPair encA encState) (fun caller : Caller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (preSampledHandler K caller.1.1.1 caller.1.2 (f caller.1.1.1)))
        (adv caller.1.1.1 caller.2)).run (([], caller.1.1.2), [])) := by
    refine hadv.run_interpret_preprocess (operationEncoding := encUnit)
      (stateEncoding := encState)
      (prepare := fun caller : Caller => (caller.1.1.1, caller.2))
      (initial := fun caller : Caller => (([], caller.1.1.2), []))
      (resources := resFn) (invariant := fun _ _ => True)
      (by dsimp only [encCaller, enc1, enc0]; polytime)
      (isPPTOn_preSampledHandler K hf_pt)
      (by dsimp only [encCaller, enc1, enc0, encState]; polytime)
      (fun _ => trivial) hres_pt ?_
    rintro caller ⟨⟨⟩, π⟩ ⟨⟨cache, rem⟩, log⟩ _ ⟨reply, st'⟩ hmem
    have htail_le : (encList encBits rem.tail).length ≤ (encList encBits rem).length :=
      length_encList_sublist encBits (List.tail_sublist rem)
    have hlog_grow : ∀ (out : List Sym) (x : List Bool) (cache' : List (List Bool × List Bool))
        (rem' : List (List Bool)),
        (encList encSym out).length ≤ outCap caller.1.1.1 π →
        x.length = K.classifier.attrLen caller.1.1.1 →
        (encList (encPair encBits encBits) cache').length ≤
          (encList (encPair encBits encBits) cache).length +
            (4 * x.length + 2 * K.prc.randLen caller.1.1.1 + 6) →
        (encList encBits rem').length ≤ (encList encBits rem).length →
        True ∧ (encList encSym out).length ≤ resFn caller π ∧
          (encState ((cache', rem'), (out, x) :: log)).length ≤
            (encState ((cache, rem), log)).length + resFn caller π := by
      intro out x cache' rem' hout hx hcache' hrem'
      refine ⟨trivial, by dsimp only [resFn]; omega, ?_⟩
      dsimp only [encState, resFn]
      have hlog1 : (encList (encPair (encList encSym) encBits) ((out, x) :: log)).length ≤
          (encList (encPair (encList encSym) encBits) log).length +
            (4 * (encList encSym out).length + 2 * x.length + 6) := by enc_len
      simp only [length_encPair]
      omega
    unfold preSampledHandler at hmem
    simp only [pmf_norm, PMF.mem_support_bind_iff] at hmem
    obtain ⟨out', _, hmem1⟩ := hmem
    have hxlen : (K.classifier.classify caller.1.1.1 out').length =
        K.classifier.attrLen caller.1.1.1 :=
      K.classifier.classify_length caller.1.1.1 out'
    by_cases hpol : K.cprf.evalPolicy caller.1.1.1 (f caller.1.1.1)
        (K.classifier.classify caller.1.1.1 out') = true
    · simp only [hpol, ite_true, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem1
      obtain ⟨c, hc, out, hout, rfl, rfl⟩ := hmem1
      exact hlog_grow out _ cache rem
        (houtCap_le _ _ c (le_of_eq (K.prc.encode_length _ _ c hc)) out hout)
        hxlen (by omega) le_rfl
    · have hpolF : K.cprf.evalPolicy caller.1.1.1 (f caller.1.1.1)
          (K.classifier.classify caller.1.1.1 out') = false := Bool.eq_false_iff.mpr hpol
      simp only [hpolF, Bool.false_eq_true, ite_false] at hmem1
      cases hlook : assocLookup cache (K.classifier.classify caller.1.1.1 out') with
      | some w =>
        simp only [hlook, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem1
        obtain ⟨c, hc, out, hout, rfl, rfl⟩ := hmem1
        exact hlog_grow out _ cache rem
          (houtCap_le _ _ c (le_of_eq (K.prc.encode_length _ _ c hc)) out hout)
          hxlen (by omega) le_rfl
      | none =>
        simp only [hlook, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem1
        obtain ⟨c, hc, out, hout, rfl, rfl⟩ := hmem1
        have hw_le : (List.take (K.prc.randLen caller.1.1.1) (rem.headD [])).length ≤
            K.prc.randLen caller.1.1.1 := List.length_take_le _ _
        have hc_grow : (encList (encPair encBits encBits)
            ((K.classifier.classify caller.1.1.1 out',
              List.take (K.prc.randLen caller.1.1.1) (rem.headD [])) :: cache)).length ≤
            (encList (encPair encBits encBits) cache).length +
              (4 * (K.classifier.classify caller.1.1.1 out').length +
                2 * K.prc.randLen caller.1.1.1 + 6) := by
          have h0 : (encList (encPair encBits encBits)
              ((K.classifier.classify caller.1.1.1 out',
                List.take (K.prc.randLen caller.1.1.1) (rem.headD [])) :: cache)).length ≤
              (encList (encPair encBits encBits) cache).length +
                (4 * (K.classifier.classify caller.1.1.1 out').length +
                  2 * (List.take (K.prc.randLen caller.1.1.1) (rem.headD [])).length + 6) := by
            enc_len
          omega
        exact hlog_grow out _ _ rem.tail
          (houtCap_le _ _ c (le_of_eq (K.prc.encode_length _ _ c hc)) out hout)
          hxlen hc_grow htail_le
  have hfin : ComputableInPolyTime
      (fun p : Caller × α × PreState Sym => post p.1.1.1.1 p.1.2 p.2.1 p.2.2.2)
      (encPair encCaller (encPair encA encState)) encBool :=
    hpost.comp (show ComputableInPolyTime
      (fun p : Caller × α × PreState Sym => (((p.1.1.1.1, p.1.2), p.2.1), p.2.2.2))
      (encPair encCaller (encPair encA encState))
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) by
      dsimp only [encCaller, enc1, enc0, encState]; polytime)
  have hstep3 : IsPPTOn encCaller encBool (fun caller : Caller => do
      let (outStar, (_, log)) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (preSampledHandler K caller.1.1.1 caller.1.2 (f caller.1.1.1)))
        (adv caller.1.1.1 caller.2)).run (([], caller.1.1.2), [])
      return post caller.1.1.1 caller.2 outStar log) := by
    simpa only [bind_pure_comp] using hrun.map_with
      (f := fun caller r => post caller.1.1.1 caller.2 r.1 r.2.2) hfin
  exact hgen.bind_with (hcon.bind_with hstep3)

/-- Single-coordinate `sequenceTest` body for Hop 2 (`Env₁ → Env₂`). -/
private noncomputable def hop2Seq (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool)
    (κ : ℕ) (w : List Bool) : ProbComp Bool :=
  sequenceTest
    (BitString.sampleList (K.prc.randLen κ))
    (K.prg <$> BitString.sampleList (K.cprf.outLen κ))
    (Q κ) (preSampledEnv K f adv post κ) w

/-- PRG distinguisher for Hop 2 (`Env₁ → Env₂`) wrapping `Cslib.Crypto.sequenceTest` with
`invertStrictMono K.cprf.outLen`. -/
private noncomputable def hop2PRGDistinguisher (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) : Distinguisher :=
  fun m w =>
    match invertStrictMono K.cprf.outLen m with
    | none => pure false
    | some κ => hop2Seq K f Q adv post κ w

private theorem isPPTOn_hop2Seq (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit α} (hadv : IsOraclePPT encA adv)
    {post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) encBool) :
    IsPPTOn (encPair encUnary encBits) encBool
      (fun p : ℕ × List Bool => hop2Seq K f Q adv post p.1 p.2) := by
  let inp := encPair encUnary encBits
  have hrepl : IsPPTOn inp encBits (fun p : ℕ × List Bool =>
      BitString.sampleList (K.prc.randLen p.1)) :=
    isPPTOn_sampleList.preprocess
      (K.prc.randLen_polyTime.comp (ComputableInPolyTime.fst encUnary encBits))
  have horig : IsPPTOn inp encBits (fun p : ℕ × List Bool =>
      K.prg <$> BitString.sampleList (K.cprf.outLen p.1)) :=
    (isPPTOn_sampleList.preprocess
      (K.cprf.outLen_polyTime.comp (ComputableInPolyTime.fst encUnary encBits))).map
        K.prg_polyTime
  have hcnt : ComputableInPolyTime (fun p : ℕ × List Bool => Q p.1) inp encUnary :=
    hQ_pt.comp (ComputableInPolyTime.fst encUnary encBits)
  have htest : IsPPTOn (encPair inp (encList encBits)) encBool
      (fun pair : (ℕ × List Bool) × List (List Bool) =>
        preSampledEnv K f adv post pair.1.1 pair.2) :=
    (isPPTOn_preSampledEnv K hf_pt hadv hpost).preprocess
      (((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst inp (encList encBits))).prod
        (ComputableInPolyTime.snd inp (encList encBits)))
  exact isPPTOn_sequenceTest hrepl horig hcnt htest (ComputableInPolyTime.snd encUnary encBits)

private theorem isPPT_invertStrictMono_distinguisher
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
  have hcond_some : ComputableInPolyTime
      (fun p : ℕ × List Bool => (invertStrictMono g p.1).isSome) inp encBool :=
    ComputableInPolyTime.optionIsSome hinv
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

private theorem isPPT_hop2PRGDistinguisher (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit α} (hadv : IsOraclePPT encA adv)
    {post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) encBool) :
    IsPPT encBool (hop2PRGDistinguisher K f Q adv post) :=
  isPPT_invertStrictMono_distinguisher K.cprf.outLen_polyTime
    (isPPTOn_hop2Seq K hf_pt hQ_pt hadv hpost)

/-- **Hop 2 (`Env₁ → Env₂`)**: replacing lazily cached PRG outputs with lazily cached uniform
PRC key-generation seeds is computationally indistinguishable under PRG pseudorandomness. -/
theorem env1_to_env2_logged (K : ConstructionComponents encSym)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {adv : ℕ → List Bool → WordOracleComp Unit α} (hadv : IsOraclePPT encA adv)
    {post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) encBool) :
    Negligible fun κ =>
      Game.advantage
        (ProbComp.eval (envCachedLogged K
          (fun κ => K.prg <$> BitString.sampleList (K.cprf.outLen κ)) f adv post κ))
        (ProbComp.eval (envCachedLogged K
          (fun κ => BitString.sampleList (K.prc.randLen κ)) f adv post κ)) := by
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
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    have hdk_le : dk.length ≤ cskCap κ :=
      h3.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h4 dc))
    exact (hqBounds κ dk).1.mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  have hprg_len : ∀ κ,
      ∀ w ∈ (ProbComp.eval (K.prg <$> BitString.sampleList (K.cprf.outLen κ))).support,
        w.length = K.prc.randLen κ := by
    intro κ w hw
    simp only [pmf_norm, BitString.eval_sampleList, PMF.mem_support_map_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    rw [hPRG.length_eq r, BitString.length_of_mem_support_uniformList hr, K.prgLen_eq κ]
  have hunif_len : ∀ κ, ∀ w ∈ (ProbComp.eval (BitString.sampleList (K.prc.randLen κ))).support,
      w.length = K.prc.randLen κ := by
    intro κ w hw
    exact BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hw)
  have hdist_neg := negligible_comp_strictMono
    (hPRG.indistinguishable (hop2PRGDistinguisher K f Q adv post)
      (isPPT_hop2PRGDistinguisher K hf_pt hQ_pt hadv hpost)) hOutMono
  have hdyad_poly : PolynomiallyBounded (fun κ => dyadicSize (Q κ)) := by
    have hQ_poly : PolynomiallyBounded Q := by
      rw [polynomiallyBounded_iff_le]
      obtain ⟨c, d, h⟩ := hQ_pt.polyBounded_length.exists_le
      refine ⟨c, d, fun κ => ?_⟩
      simpa [encUnary_apply, List.length_replicate] using h κ
    exact dyadicSize_polynomiallyBounded.comp hQ_poly
  have hmul_neg := hdist_neg.polynomiallyBounded_mul hdyad_poly
  refine hmul_neg.congr' (Filter.Eventually.of_forall fun κ => ?_)
  dsimp only
  have hseq_adv := sequenceTest_advantage
    (BitString.sampleList (K.prc.randLen κ))
    (K.prg <$> BitString.sampleList (K.cprf.outLen κ))
    (Q κ) (preSampledEnv K f adv post κ)
  rw [Experiment.advantage, Experiment.advantage,
    eval_replicate_preSampledEnv K f adv post hprg_len hQ_bound κ,
    eval_replicate_preSampledEnv K f adv post hunif_len hQ_bound κ] at hseq_adv
  have hreal : distinguishingGame (generatorEnsemble K.prg (K.cprf.outLen κ))
      (hop2PRGDistinguisher K f Q adv post (K.cprf.outLen κ)) =
      ProbComp.eval ((K.prg <$> BitString.sampleList (K.cprf.outLen κ)) >>=
        sequenceTest (BitString.sampleList (K.prc.randLen κ))
          (K.prg <$> BitString.sampleList (K.cprf.outLen κ))
          (Q κ) (preSampledEnv K f adv post κ)) := by
    simp only [distinguishingGame_eq_bind, generatorEnsemble, hop2PRGDistinguisher, hop2Seq,
      invertStrictMono_apply hOutMono, pmf_norm, BitString.eval_sampleList, PMF.bind_map,
      Function.comp_def]
  have hideal : distinguishingGame (BitString.uniformList (K.prgLen (K.cprf.outLen κ)))
      (hop2PRGDistinguisher K f Q adv post (K.cprf.outLen κ)) =
      ProbComp.eval (BitString.sampleList (K.prc.randLen κ) >>=
        sequenceTest (BitString.sampleList (K.prc.randLen κ))
          (K.prg <$> BitString.sampleList (K.cprf.outLen κ))
          (Q κ) (preSampledEnv K f adv post κ)) := by
    simp only [distinguishingGame_eq_bind, hop2PRGDistinguisher, hop2Seq,
      invertStrictMono_apply hOutMono, K.prgLen_eq κ, pmf_norm, BitString.eval_sampleList]
  rw [hreal, hideal]
  exact hseq_adv.symm

end Hop2

end Papers.arxiv_2608_03174
