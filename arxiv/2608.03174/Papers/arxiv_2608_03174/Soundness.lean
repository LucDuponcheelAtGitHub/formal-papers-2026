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

public import Papers.arxiv_2608_03174.Construction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Lemma 18: Soundness of Construction 1

Formalizes Lemma 18 (`lemma:soundness`, `main.tex:912–940`) of Huang–Lee–Raffel–Tang
(`arXiv:2608.03174v1`).

Following the paper's exact three-step hybrid argument (`p₀ → p₁ → p₂`):
1. Replace `CPRF.Eval(msk, x*)` with a fresh uniform `r* ∈ {0, 1}^{outLen κ}` using CPRF security
   (note: soundness requires only a single challenge query and zero post-constrain evaluation
   queries, so even literal pre-challenge-only `CPRFdef` security suffices!).
2. Replace `PRG(r*)` with a fresh uniform `u* ∈ {0, 1}^{randLen κ}` using PRG pseudorandomness.
3. Apply PRC soundness to the freshly sampled independent key `s* ← PRC.Gen(1^κ)`.

## Main results

* `Papers.arxiv_2608_03174.lemma_soundness_of_preChallenge`: soundness under literal
  pre-challenge-only CPRF security (`main.tex:759–768`), PRG security, and PRC soundness.
* `Papers.arxiv_2608_03174.lemma_soundness`: soundness under Boneh–Waters adaptive CPRF
  security (`ConstrainedPRF.IsAdaptiveSecure`), PRG security, and PRC soundness.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section SoundnessProof

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

private noncomputable def soundGame1 (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → ProbComp (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let outStar ← adv κ dk
  let xStar := K.classifier.classify κ outStar
  if K.cprf.evalPolicy κ (f κ) xStar = false then do
    let rStar ← BitString.sampleList (K.cprf.outLen κ)
    return K.prc.decode κ (K.prc.gen κ (K.prg rStar)) (K.randRecover.recover κ outStar)
  else
    return false

private noncomputable def soundGame2 (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → ProbComp (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let outStar ← adv κ dk
  let xStar := K.classifier.classify κ outStar
  if K.cprf.evalPolicy κ (f κ) xStar = false then do
    let sStar ← K.prc.genKey κ
    return K.prc.decode κ sStar (K.randRecover.recover κ outStar)
  else
    return false

private def soundCPRFAdv (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (cskCap : ℕ → ℕ) (adv : ℕ → List Bool → ProbComp (List Sym)) :
    ℕ → List Bool → WordOracleComp CPRFOp Bool := fun κ _ => do
  let dk ← List.take (cskCap κ) <$>
    ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.constrain, f κ)
  let outStar ← ProbOracleComp.sample (adv κ dk)
  let xStar := K.classifier.classify κ outStar
  if K.cprf.evalPolicy κ (f κ) xStar == false then do
    let yStar ← List.take (K.cprf.outLen κ) <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
        (CPRFOp.challenge, xStar)
    return K.prc.decode κ (K.prc.gen κ (K.prg yStar)) (K.randRecover.recover κ outStar)
  else
    return false

private theorem isOraclePPT_soundCPRFAdv (K : ConstructionComponents encSym) {f : ℕ → List Bool}
    (hf_pt : ComputableInPolyTime f encUnary encBits) {cskCap : ℕ → ℕ}
    (hcap_pt : ComputableInPolyTime cskCap encUnary encUnary)
    {adv : ℕ → List Bool → ProbComp (List Sym)} (hadv : IsPPT (encList encSym) adv) :
    IsOraclePPT encBool (soundCPRFAdv K f cskCap adv) := by
  let inp0 := encPair encUnary encBits
  have hq1 : IsOraclePPTOn inp0 encBits (fun p : ℕ × List Bool =>
      List.take (cskCap p.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.constrain, f p.1)) :=
    IsOraclePPTOn.query_take CPRFOp.constrain
      (hf_pt.comp (show ComputableInPolyTime (fun p : ℕ × List Bool => p.1) inp0 encUnary by
        dsimp only [inp0]; polytime))
      (hcap_pt.comp (show ComputableInPolyTime (fun p : ℕ × List Bool => p.1) inp0 encUnary by
        dsimp only [inp0]; polytime))
  let inp1 := encPair inp0 encBits
  have hadv1 : IsOraclePPTOn (Operation := CPRFOp) inp1 (encList encSym)
      (fun q : (ℕ × List Bool) × List Bool => ProbOracleComp.sample (adv q.1.1 q.2)) :=
    (hadv.on.preprocess
      (show ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => (q.1.1, q.2))
        inp1 (encPair encUnary encBits) by dsimp only [inp1, inp0]; polytime)).isOraclePPTOn
  let inp2 := encPair inp1 (encList encSym)
  have hcls2 : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × List Sym => K.classifier.classify r.1.1.1 r.2)
      inp2 encBits :=
    K.classifier.classify_polyTime.comp
      (show ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Sym => (r.1.1.1, r.2))
        inp2 (encPair encUnary (encList encSym)) by dsimp only [inp2, inp1, inp0]; polytime)
  have hf2 : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × List Sym => f r.1.1.1) inp2 encBits :=
    hf_pt.comp (show ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × List Sym => r.1.1.1) inp2 encUnary by
      dsimp only [inp2, inp1, inp0]; polytime)
  have hcond : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × List Sym =>
        K.cprf.evalPolicy r.1.1.1 (f r.1.1.1) (K.classifier.classify r.1.1.1 r.2) == false)
      inp2 encBool := by
    have hev : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Sym =>
          K.cprf.evalPolicy r.1.1.1 (f r.1.1.1) (K.classifier.classify r.1.1.1 r.2))
        inp2 encBool :=
      K.cprf.evalPolicy_polyTime.comp ((by dsimp only [inp2, inp1, inp0]; polytime :
        ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × List Bool) × List Sym => r.1.1.1) inp2 encUnary).prod
          (hf2.prod hcls2))
    dsimp only [inp2, inp1, inp0] at hev ⊢
    polytime
  have hq2 : IsOraclePPTOn inp2 encBits
      (fun r : ((ℕ × List Bool) × List Bool) × List Sym =>
        List.take (K.cprf.outLen r.1.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.challenge, K.classifier.classify r.1.1.1 r.2)) :=
    IsOraclePPTOn.query_take CPRFOp.challenge hcls2
      (K.cprf.outLen_polyTime.comp (show ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Sym => r.1.1.1) inp2 encUnary by
        dsimp only [inp2, inp1, inp0]; polytime))
  let inp3 := encPair inp2 encBits
  have hdec3 : ComputableInPolyTime
      (fun t : (((ℕ × List Bool) × List Bool) × List Sym) × List Bool =>
        K.prc.decode t.1.1.1.1 (K.prc.gen t.1.1.1.1 (K.prg t.2))
          (K.randRecover.recover t.1.1.1.1 t.1.2))
      inp3 encBool := by
    have hs3 : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Sym) × List Bool =>
          K.prc.gen t.1.1.1.1 (K.prg t.2)) inp3 encBits :=
      K.prc.gen_polyTime.comp ((by dsimp only [inp3, inp2, inp1, inp0]; polytime :
        ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Sym) × List Bool => t.1.1.1.1)
          inp3 encUnary).prod (K.prg_polyTime.comp (ComputableInPolyTime.snd inp2 encBits)))
    have hrec3 : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Sym) × List Bool =>
          K.randRecover.recover t.1.1.1.1 t.1.2) inp3 encBits :=
      K.randRecover.recover_polyTime.comp (show ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Sym) × List Bool => (t.1.1.1.1, t.1.2))
        inp3 (encPair encUnary (encList encSym)) by dsimp only [inp3, inp2, inp1, inp0]; polytime)
    exact K.prc.decode_polyTime.comp ((by dsimp only [inp3, inp2, inp1, inp0]; polytime :
      ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Sym) × List Bool => t.1.1.1.1)
        inp3 encUnary).prod (hs3.prod hrec3))
  have hbranchTrue : IsOraclePPTOn inp2 encBool
      (fun r : ((ℕ × List Bool) × List Bool) × List Sym => do
        let yStar ← List.take (K.cprf.outLen r.1.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.challenge, K.classifier.classify r.1.1.1 r.2)
        return K.prc.decode r.1.1.1 (K.prc.gen r.1.1.1 (K.prg yStar))
          (K.randRecover.recover r.1.1.1 r.2)) := by
    simpa only [bind_pure_comp] using hq2.map_with hdec3
  have hstep2 : IsOraclePPTOn inp2 encBool
      (fun r : ((ℕ × List Bool) × List Bool) × List Sym =>
        if K.cprf.evalPolicy r.1.1.1 (f r.1.1.1) (K.classifier.classify r.1.1.1 r.2) == false then
          do
            let yStar ← List.take (K.cprf.outLen r.1.1.1) <$>
              ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
                (CPRFOp.challenge, K.classifier.classify r.1.1.1 r.2)
            return K.prc.decode r.1.1.1 (K.prc.gen r.1.1.1 (K.prg yStar))
              (K.randRecover.recover r.1.1.1 r.2)
        else
          return false) :=
    IsOraclePPTOn.cond hcond hbranchTrue (by ppt)
  exact (hq1.bind_with (hadv1.bind_with hstep2)).isOraclePPT

private lemma eval_run_interpret_sample {Op State α : Type}
    (handler : Op × List Bool → StateT State ProbComp (List Bool))
    (prog : ProbComp α) (st : State) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) handler)
      (ProbOracleComp.sample prog)).run st) =
    (ProbComp.eval prog).map fun a => (a, st) := by
  rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
  have hread := OracleComp.run_interpret_stateless
    (m := ProbComp) (oracle := fun j => ProbComp.unifFin j) prog st
  have hcongr := congrArg ProbComp.eval hread
  have hlift : (fun q => OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) handler)
      (OracleComp.query (Sum.inl q))) =
      (fun q s => (fun a => (a, s)) <$> ProbComp.unifFin q) := by
    funext q s
    simp only [OracleComp.interpret_query, OracleComp.sumHandler, StateT.lift, map_eq_pure_bind]
  rw [hlift]
  simpa only [ProbComp.eval_map, ProbComp.unifFin, OracleComp.interpret_query_eq_self] using hcongr

private theorem eval_preChallengeGame_soundCPRFAdv (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_valid : ∀ κ, K.cprf.validPolicy κ (f κ) = true)
    {cskCap : ℕ → ℕ}
    (hcsk_le : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support, dk.length ≤ cskCap κ)
    (adv : ℕ → List Bool → ProbComp (List Sym)) (b : Bool) (κ : ℕ) :
    ProbComp.eval (K.cprf.preChallengeGame b (soundCPRFAdv K f cskCap adv) κ) =
      if !b then
        ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier K.cprf.evalPolicy f adv κ)
      else
        ProbComp.eval (soundGame1 K f adv κ) := by
  cases b
  · simp only [Bool.not_false, ite_true, ConstrainedPRF.eval_preChallengeGame,
      ABWatermarkingScheme.eval_soundnessGame, ConstructionComponents.toScheme_setup,
      ConstructionComponents.toScheme_issue, soundCPRFAdv, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query,
      OracleComp.sumHandler, StateT.run_bind, StateT.run_map, ProbComp.eval_bind,
      ProbComp.eval_map, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
    have hstep1 :
        ProbComp.eval ((K.cprf.preChallengeHandler κ msk false (CPRFOp.constrain, f κ)).run
          CPRFState.init) =
        (ProbComp.eval (K.cprf.constrain κ msk (f κ))).map fun dk =>
          (dk, { CPRFState.init with constrained := some (f κ) }) := by
      change ProbComp.eval (K.cprf.preChallengeHandler κ msk false (CPRFOp.constrain, f κ)
        CPRFState.init) = _
      rw [ConstrainedPRF.preChallengeHandler_constrain]
      simp only [CPRFState.init_constrained, CPRFState.init_challenged, Option.isNone_none,
        Bool.and_self, hf_valid κ, ite_true, pmf_norm, PMF.map, Function.comp_def]
    rw [hstep1, PMF.bind_map, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk hdk => ?_
    have htake_dk : List.take (cskCap κ) dk = dk :=
      List.take_of_length_le (hcsk_le κ msk hmsk dk hdk)
    simp only [Function.comp_def, htake_dk, eval_run_interpret_sample, PMF.map, PMF.bind_bind,
      PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun outStar _ => ?_
    by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false
    · have hxlen : (K.classifier.classify κ outStar).length = K.cprf.inLen κ := by
        rw [K.classifier.classify_length, K.attrLen_eq]
      simp only [hpol, beq_self_eq_true, ite_true, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
      change (((K.cprf.preChallengeHandler κ msk false
          (CPRFOp.challenge, K.classifier.classify κ outStar)
          { CPRFState.init with constrained := some (f κ) }).eval.map _).bind _).bind _ = _
      rw [ConstrainedPRF.preChallengeHandler_challenge]
      simp only [CPRFState.init_queried, CPRFState.init_challenged, Option.isNone_none,
        hxlen, beq_self_eq_true, List.contains_nil, Bool.not_false, hpol, Bool.and_self, ite_true]
      have htake_y : List.take (K.cprf.outLen κ)
            (K.cprf.eval κ msk (K.classifier.classify κ outStar)) =
            K.cprf.eval κ msk (K.classifier.classify κ outStar) :=
        List.take_of_length_le (le_of_eq (K.cprf.eval_length κ msk _ hxlen))
      simp only [pmf_norm, htake_y]
      congr 1
    · have hpolt : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = true :=
        Bool.eq_true_of_not_eq_false hpol
      simp [hpolt, OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ConstrainedPRF.eval_preChallengeGame,
      soundCPRFAdv, soundGame1, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
      StateT.run_map, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
    have hstep1 :
        ProbComp.eval ((K.cprf.preChallengeHandler κ msk true (CPRFOp.constrain, f κ)).run
          CPRFState.init) =
        (ProbComp.eval (K.cprf.constrain κ msk (f κ))).map fun dk =>
          (dk, { CPRFState.init with constrained := some (f κ) }) := by
      change ProbComp.eval (K.cprf.preChallengeHandler κ msk true (CPRFOp.constrain, f κ)
        CPRFState.init) = _
      rw [ConstrainedPRF.preChallengeHandler_constrain]
      simp only [CPRFState.init_constrained, CPRFState.init_challenged, Option.isNone_none,
        Bool.and_self, hf_valid κ, ite_true, pmf_norm, PMF.map, Function.comp_def]
    rw [hstep1, PMF.bind_map, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk hdk => ?_
    have htake_dk : List.take (cskCap κ) dk = dk :=
      List.take_of_length_le (hcsk_le κ msk hmsk dk hdk)
    simp only [Function.comp_def, htake_dk, eval_run_interpret_sample, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun outStar _ => ?_
    by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false
    · have hxlen : (K.classifier.classify κ outStar).length = K.cprf.inLen κ := by
        rw [K.classifier.classify_length, K.attrLen_eq]
      simp only [hpol, beq_self_eq_true, ite_true, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
      change (((K.cprf.preChallengeHandler κ msk true
          (CPRFOp.challenge, K.classifier.classify κ outStar)
          { CPRFState.init with constrained := some (f κ) }).eval.map _).bind _).bind _ = _
      rw [ConstrainedPRF.preChallengeHandler_challenge]
      simp only [CPRFState.init_queried, CPRFState.init_challenged, Option.isNone_none,
        hxlen, beq_self_eq_true, List.contains_nil, Bool.not_false, hpol, Bool.and_self, ite_true,
        Bool.not_true, Bool.false_eq_true, ite_false, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
      have hylen : y.length = K.cprf.outLen κ :=
        BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hy)
      have htake_y : List.take (K.cprf.outLen κ) y = y := List.take_of_length_le (le_of_eq hylen)
      simp only [htake_y]
    · have hpolt : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = true :=
        Bool.eq_true_of_not_eq_false hpol
      simp [hpolt, OracleComp.interpret_pure, StateT.run_pure, pmf_norm]

private noncomputable def soundPRGDistinguisher (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → ProbComp (List Sym)) : Distinguisher :=
  fun m w =>
    match invertStrictMono K.cprf.outLen m with
    | none => pure false
    | some κ => do
      let msk ← K.cprf.gen κ
      let dk ← K.cprf.constrain κ msk (f κ)
      let outStar ← adv κ dk
      if K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false then
        return K.prc.decode κ (K.prc.gen κ w) (K.randRecover.recover κ outStar)
      else
        return false

private theorem isPPT_soundPRGDistinguisher (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {adv : ℕ → List Bool → ProbComp (List Sym)} (hadv : IsPPT (encList encSym) adv) :
    IsPPT encBool (soundPRGDistinguisher K f adv) := by
  let inp := encPair encUnary encBits
  have hinv : ComputableInPolyTime
      (fun p : ℕ × List Bool => invertStrictMono K.cprf.outLen p.1)
      inp (encOption encUnary) :=
    (computableInPolyTime_invertStrictMono K.cprf.outLen_polyTime).comp
      (ComputableInPolyTime.fst encUnary encBits)
  let body : ℕ × List Bool → ProbComp Bool := fun q => do
    let msk ← K.cprf.gen q.1
    let dk ← K.cprf.constrain q.1 msk (f q.1)
    let outStar ← adv q.1 dk
    if K.cprf.evalPolicy q.1 (f q.1) (K.classifier.classify q.1 outStar) = false then
      return K.prc.decode q.1 (K.prc.gen q.1 q.2) (K.randRecover.recover q.1 outStar)
    else
      return false
  have hbody_ppt : IsPPTOn (encPair encUnary encBits) encBool body := by
    have hgen : IsPPTOn inp encBits (fun q : ℕ × List Bool => K.cprf.gen q.1) :=
      K.cprf.gen_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)
    have hcon : IsPPTOn (encPair inp encBits) encBits
        (fun r : (ℕ × List Bool) × List Bool => K.cprf.constrain r.1.1 r.2 (f r.1.1)) :=
      K.cprf.constrain_ppt.preprocess ((by dsimp only [inp]; polytime : ComputableInPolyTime
        (fun r : (ℕ × List Bool) × List Bool => r.1.1) _ encUnary).prod
          ((ComputableInPolyTime.snd inp encBits).prod
            (hf_pt.comp (show ComputableInPolyTime
              (fun r : (ℕ × List Bool) × List Bool => r.1.1) (encPair inp encBits) encUnary by
              dsimp only [inp]; polytime))))
    have hadv' : IsPPTOn (encPair (encPair inp encBits) encBits) (encList encSym)
        (fun t : ((ℕ × List Bool) × List Bool) × List Bool => adv t.1.1.1 t.2) :=
      hadv.on.preprocess (show ComputableInPolyTime
        (fun t : ((ℕ × List Bool) × List Bool) × List Bool => (t.1.1.1, t.2))
        (encPair (encPair inp encBits) encBits) (encPair encUnary encBits) by
        dsimp only [inp]; polytime)
    let inp3 := encPair (encPair (encPair inp encBits) encBits) (encList encSym)
    have hfin_pt : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym =>
          if K.cprf.evalPolicy t.1.1.1.1 (f t.1.1.1.1)
              (K.classifier.classify t.1.1.1.1 t.2) = false then
            K.prc.decode t.1.1.1.1 (K.prc.gen t.1.1.1.1 t.1.1.1.2)
              (K.randRecover.recover t.1.1.1.1 t.2)
          else false)
        inp3 encBool := by
      have hcls : ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym =>
            K.classifier.classify t.1.1.1.1 t.2) inp3 encBits :=
        K.classifier.classify_polyTime.comp (show ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym => (t.1.1.1.1, t.2))
          inp3 (encPair encUnary (encList encSym)) by dsimp only [inp3, inp]; polytime)
      have hf3 : ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym => f t.1.1.1.1)
          inp3 encBits := hf_pt.comp (show ComputableInPolyTime
            (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym => t.1.1.1.1)
            inp3 encUnary by dsimp only [inp3, inp]; polytime)
      have hev : ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym =>
            K.cprf.evalPolicy t.1.1.1.1 (f t.1.1.1.1) (K.classifier.classify t.1.1.1.1 t.2))
          inp3 encBool :=
        K.cprf.evalPolicy_polyTime.comp ((by dsimp only [inp3, inp]; polytime :
          ComputableInPolyTime
            (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym => t.1.1.1.1)
            inp3 encUnary).prod (hf3.prod hcls))
      have hcond : ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym =>
            K.cprf.evalPolicy t.1.1.1.1 (f t.1.1.1.1)
              (K.classifier.classify t.1.1.1.1 t.2) == false) inp3 encBool := by
        dsimp only [inp3, inp] at hev ⊢; polytime
      have hs : ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym =>
            K.prc.gen t.1.1.1.1 t.1.1.1.2) inp3 encBits :=
        K.prc.gen_polyTime.comp (show ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym =>
            (t.1.1.1.1, t.1.1.1.2))
          inp3 (encPair encUnary encBits) by dsimp only [inp3, inp]; polytime)
      have hrec : ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym =>
            K.randRecover.recover t.1.1.1.1 t.2) inp3 encBits :=
        K.randRecover.recover_polyTime.comp (show ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym => (t.1.1.1.1, t.2))
          inp3 (encPair encUnary (encList encSym)) by dsimp only [inp3, inp]; polytime)
      have hdec : ComputableInPolyTime
          (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym =>
            K.prc.decode t.1.1.1.1 (K.prc.gen t.1.1.1.1 t.1.1.1.2)
              (K.randRecover.recover t.1.1.1.1 t.2)) inp3 encBool :=
        K.prc.decode_polyTime.comp ((by dsimp only [inp3, inp]; polytime :
          ComputableInPolyTime
            (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Sym => t.1.1.1.1)
            inp3 encUnary).prod (hs.prod hrec))
      have hite := ComputableInPolyTime.ite hcond hdec
        (ComputableInPolyTime.const (encIn := inp3) (encOut := encBool) false)
      convert hite using 1
      funext t
      simp only [beq_iff_eq]
    have hstep3 : IsPPTOn (encPair (encPair inp encBits) encBits) encBool
        (fun pair : ((ℕ × List Bool) × List Bool) × List Bool => do
          let outStar ← adv pair.1.1.1 pair.2
          if K.cprf.evalPolicy pair.1.1.1 (f pair.1.1.1)
              (K.classifier.classify pair.1.1.1 outStar) = false then
            pure (K.prc.decode pair.1.1.1 (K.prc.gen pair.1.1.1 pair.1.1.2)
              (K.randRecover.recover pair.1.1.1 outStar))
          else pure false) := by
      have hm := hadv'.map_with
        (f := fun pair outStar =>
          if K.cprf.evalPolicy pair.1.1.1 (f pair.1.1.1)
              (K.classifier.classify pair.1.1.1 outStar) = false then
            K.prc.decode pair.1.1.1 (K.prc.gen pair.1.1.1 pair.1.1.2)
              (K.randRecover.recover pair.1.1.1 outStar)
          else false)
        hfin_pt
      refine hm.congr fun pair => ?_
      simp only [pmf_norm, PMF.map, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun outStar _ => ?_
      split_ifs <;> simp only [pmf_norm]
    exact hgen.bind_with (hcon.bind_with hstep3)
  have hcond_some : ComputableInPolyTime
      (fun p : ℕ × List Bool => (invertStrictMono K.cprf.outLen p.1).isSome) inp encBool := by
    have := hinv
    dsimp only [inp] at this ⊢
    polytime
  have hgetD : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((invertStrictMono K.cprf.outLen p.1).getD 0, p.2))
      inp (encPair encUnary encBits) := by
    have hg : ComputableInPolyTime
        (fun p : ℕ × List Bool => (invertStrictMono K.cprf.outLen p.1).getD 0) inp encUnary := by
      have := hinv
      dsimp only [inp] at this ⊢
      polytime
    exact hg.prod (ComputableInPolyTime.snd encUnary encBits)
  have hcomb : IsPPTOn inp encBool
      (fun p : ℕ × List Bool =>
        if (invertStrictMono K.cprf.outLen p.1).isSome then
          body ((invertStrictMono K.cprf.outLen p.1).getD 0, p.2)
        else pure false) :=
    IsPPTOn.cond hcond_some (hbody_ppt.preprocess hgetD) (by dsimp only [inp]; ppt)
  refine (hcomb.congr fun p => ?_).isPPT
  unfold soundPRGDistinguisher
  cases h : invertStrictMono K.cprf.outLen p.1 <;> simp [body]

private theorem eval_soundPRGDistinguisher_real (K : ConstructionComponents encSym)
    (hOutMono : StrictMono K.cprf.outLen) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → ProbComp (List Sym)) (κ : ℕ) :
    distinguishingGame (generatorEnsemble K.prg (K.cprf.outLen κ))
      (soundPRGDistinguisher K f adv (K.cprf.outLen κ)) =
    ProbComp.eval (soundGame1 K f adv κ) := by
  simp only [distinguishingGame_eq_bind, generatorEnsemble, soundPRGDistinguisher,
    invertStrictMono_apply hOutMono, soundGame1, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun outStar _ => ?_
  by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false
  · simp only [hpol, ite_true, pmf_norm, BitString.eval_sampleList]
  · simp [hpol, pmf_norm]

private theorem eval_soundPRGDistinguisher_ideal (K : ConstructionComponents encSym)
    (hOutMono : StrictMono K.cprf.outLen) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → ProbComp (List Sym)) (κ : ℕ) :
    distinguishingGame (BitString.uniformList (K.prgLen (K.cprf.outLen κ)))
      (soundPRGDistinguisher K f adv (K.cprf.outLen κ)) =
    ProbComp.eval (soundGame2 K f adv κ) := by
  simp only [distinguishingGame_eq_bind, soundPRGDistinguisher, invertStrictMono_apply hOutMono,
    soundGame2, K.prgLen_eq κ, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun outStar _ => ?_
  by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false
  · simp only [hpol, ite_true, pmf_norm, SecretKeyPRC.eval_genKey, PMF.bind_map, Function.comp_def]
  · simp [hpol, pmf_norm]

private theorem succProbability_soundGame2_le (K : ConstructionComponents encSym)
    (f : ℕ → List Bool) (adv : ℕ → List Bool → ProbComp (List Sym)) {ε : ℕ → ℝ≥0}
    (hSound : ∀ κ c, K.prc.soundFailProb κ c ≤ ε κ) (κ : ℕ) :
    Game.succProbability (ProbComp.eval (soundGame2 K f adv κ)) ≤ ε κ := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  simp only [soundGame2, pmf_norm, PMF.bind_apply]
  have hle :
      (∑' msk, (K.cprf.gen κ).eval msk *
        ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
          ∑' outStar, (adv κ dk).eval outStar *
            (if K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false then do
              let sStar ← K.prc.genKey κ
              pure (K.prc.decode κ sStar (K.randRecover.recover κ outStar))
            else pure false).eval true) ≤
      ∑' msk, (K.cprf.gen κ).eval msk *
        ∑' dk, (K.cprf.constrain κ msk (f κ)).eval dk *
          ∑' outStar, (adv κ dk).eval outStar * (ε κ : ℝ≥0∞) := by
    refine tsum_le_tsum fun msk => mul_le_mul_right (tsum_le_tsum fun dk =>
      mul_le_mul_right (tsum_le_tsum fun outStar => mul_le_mul_right ?_ _) _) _
    by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ outStar) = false
    · simp only [hpol, ite_true, pmf_norm]
      have h := hSound κ (K.randRecover.recover κ outStar)
      rw [← ENNReal.coe_le_coe, SecretKeyPRC.coe_soundFailProb_ennreal] at h
      simpa only [PMF.map, Function.comp_def] using h
    · simp [hpol, pmf_norm]
  exact hle.trans_eq (by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

end SoundnessProof

/-- **Lemma 18 (`lemma:soundness`, `main.tex:912–940`, sharp pre-challenge CPRF form)**:
Construction 1 (`abWatermarkScheme K`) satisfies soundness (`def:soundness`, `main.tex:592–607`)
under literal pre-challenge-only CPRF security (`main.tex:759–768`), PRG pseudorandomness,
strictly monotone CPRF output length, and PRC soundness. -/
theorem lemma_soundness_of_preChallenge {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym)
    (hPre : K.cprf.IsPreChallengeSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hSound : K.prc.IsSound) :
    (abWatermarkScheme K).IsSound K.classifier K.cprf.validPolicy K.cprf.evalPolicy := by
  intro f hf_pt hf_valid adv hadv
  obtain ⟨cm, dm, hmskLen⟩ := K.cprf.gen_ppt.length_le
  obtain ⟨cc, dc, hcskLen⟩ := K.cprf.constrain_ppt.length_le
  obtain ⟨cf, df, hfLen⟩ := hf_pt.polyBounded_length.exists_le
  let mskBound (κ : ℕ) : ℕ := cm * (κ + 1) ^ dm
  let fBound (κ : ℕ) : ℕ := cf * (κ + 1) ^ df
  let cskCap (κ : ℕ) : ℕ :=
    cc * (2 * κ + 1 + (2 * mskBound κ + 1 + fBound κ) + 1) ^ dc
  have hcap_pt : ComputableInPolyTime cskCap encUnary encUnary := by
    dsimp only [cskCap, mskBound, fBound]; polytime
  have hcsk_le : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support, dk.length ≤ cskCap κ := by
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
    exact h3.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h4 dc))
  have hhop1 : Negligible fun κ =>
      Game.advantage
        (ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier
          K.cprf.evalPolicy f adv κ))
        (ProbComp.eval (soundGame1 K f adv κ)) := by
    have h := hPre (soundCPRFAdv K f cskCap adv)
      (isOraclePPT_soundCPRFAdv K hf_pt hcap_pt hadv)
    refine h.congr' (Filter.Eventually.of_forall fun κ => ?_)
    dsimp only
    rw [eval_preChallengeGame_soundCPRFAdv K hf_valid hcsk_le adv false κ,
      eval_preChallengeGame_soundCPRFAdv K hf_valid hcsk_le adv true κ]
    simp
  have hhop2 : Negligible fun κ =>
      Game.advantage (ProbComp.eval (soundGame1 K f adv κ))
        (ProbComp.eval (soundGame2 K f adv κ)) := by
    have h := negligible_comp_strictMono
      (hPRG.indistinguishable (soundPRGDistinguisher K f adv)
        (isPPT_soundPRGDistinguisher K hf_pt hadv)) hOutMono
    refine h.congr' (Filter.Eventually.of_forall fun κ => ?_)
    dsimp only
    rw [eval_soundPRGDistinguisher_real K hOutMono f adv κ,
      eval_soundPRGDistinguisher_ideal K hOutMono f adv κ]
  obtain ⟨ε, hε, hSoundBound⟩ := hSound
  have htotal : Negligible fun κ =>
      Game.advantage
        (ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier
          K.cprf.evalPolicy f adv κ))
        (ProbComp.eval (soundGame1 K f adv κ)) +
      Game.advantage (ProbComp.eval (soundGame1 K f adv κ))
        (ProbComp.eval (soundGame2 K f adv κ)) +
      ε κ :=
    (hhop1.add hhop2).add hε
  refine negligible_of_le htotal fun κ => ?_
  have htri :
      Game.succProbability (ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier
        K.cprf.evalPolicy f adv κ)) ≤
      Game.succProbability (ProbComp.eval (soundGame2 K f adv κ)) +
        Game.advantage
          (ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier
            K.cprf.evalPolicy f adv κ))
          (ProbComp.eval (soundGame2 K f adv κ)) :=
    Game.succProbability_le_add_of_advantage_le le_rfl
  have hadv_tri := Game.advantage_triangle
    (ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier K.cprf.evalPolicy f adv κ))
    (ProbComp.eval (soundGame1 K f adv κ))
    (ProbComp.eval (soundGame2 K f adv κ))
  have hp2 := succProbability_soundGame2_le K f adv hSoundBound κ
  calc
    Game.succProbability (ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier
        K.cprf.evalPolicy f adv κ))
        ≤ Game.succProbability (ProbComp.eval (soundGame2 K f adv κ)) +
            (Game.advantage (ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier
              K.cprf.evalPolicy f adv κ)) (ProbComp.eval (soundGame1 K f adv κ)) +
            Game.advantage (ProbComp.eval (soundGame1 K f adv κ))
              (ProbComp.eval (soundGame2 K f adv κ))) :=
      htri.trans (add_le_add le_rfl hadv_tri)
    _ ≤ ε κ + (Game.advantage (ProbComp.eval ((abWatermarkScheme K).soundnessGame K.classifier
          K.cprf.evalPolicy f adv κ)) (ProbComp.eval (soundGame1 K f adv κ)) +
        Game.advantage (ProbComp.eval (soundGame1 K f adv κ))
          (ProbComp.eval (soundGame2 K f adv κ))) :=
      add_le_add hp2 le_rfl
    _ = _ := by ring

/-- **Lemma 18 (`lemma:soundness`, `main.tex:912–940`, adaptive CPRF form)**:
Construction 1 satisfies soundness (`def:soundness`, `main.tex:592–607`) under Boneh–Waters
adaptive CPRF security, PRG pseudorandomness, strictly monotone CPRF output length, and PRC
soundness. -/
theorem lemma_soundness {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}
    (K : ConstructionComponents encSym)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hSound : K.prc.IsSound) :
    (abWatermarkScheme K).IsSound K.classifier K.cprf.validPolicy K.cprf.evalPolicy :=
  lemma_soundness_of_preChallenge K hAdapt.toPreChallengeSecure hPRG hOutMono hSound

end Papers.arxiv_2608_03174
