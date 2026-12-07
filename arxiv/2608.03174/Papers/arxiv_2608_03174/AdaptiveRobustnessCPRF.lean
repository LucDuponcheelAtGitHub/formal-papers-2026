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
import Papers.arxiv_2608_03174.AdaptiveRobustnessCPRFPPT
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Adaptive Robustness — Step C1: Single-Challenge Adaptive CPRF Switch

Formalizes Step C1 of Lemma 16 (`lemma:adaptive-robustness`, `main.tex:821`): switching the
guessed `j`-th distinct unauthorized target attribute `x̃`'s CPRF value from `CPRF.Eval(msk, x̃)`
(`targetGuessGame`, `G₁`) to a fresh uniform `r̃ ∈ {0, 1}^{outLen κ}` (`targetRandCPRFGame`, `G₁'`)
is computationally indistinguishable under adaptive CPRF security
(`ConstrainedPRF.IsAdaptiveSecure`).

## Main results

* `Papers.arxiv_2608_03174.targetGuess_to_targetRandCPRF`: Step C1 (`|p₁ - p₁'| = negl`).
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section StepC1

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-! ### Exact evaluation of `K.cprf.adaptiveGame b (robCPRFAdv ...)` for `b = false` and `b =
  true` -/

private lemma runWith_sample_cprf {γ : Type} (oracle : CPRFOp × List Bool →
    StateT CPRFState PMF (List Bool)) (p : ProbComp γ) (st : CPRFState) :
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

private lemma runWith_bind_cprf {α β : Type}
    (oracle : CPRFOp × List Bool → CPRFState → PMF (List Bool × CPRFState))
    (p : WordOracleComp CPRFOp α) (f : α → WordOracleComp CPRFOp β) (s : CPRFState) :
    ProbOracleComp.runWith oracle (p >>= f) s =
      (ProbOracleComp.runWith oracle p s).bind fun ⟨a, s'⟩ =>
        ProbOracleComp.runWith oracle (f a) s' := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
    StateT.run_bind, PMF.monad_bind_eq_bind]

private lemma runWith_robCPRF_step_eval (K : ConstructionComponents encSym) (κ : ℕ)
    (msk : List Bool) (b : Bool) (x : List Bool) (st : CPRFState)
    (hxlen : x.length = K.cprf.inLen κ) (hne : st.challenged ≠ some x) :
    ProbOracleComp.runWith (fun q s => ProbComp.eval ((K.cprf.adaptiveHandler κ msk b q).run s))
      (List.take (K.cprf.outLen κ) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x))
      st =
    PMF.pure (K.cprf.eval κ msk x, { st with queried := x :: st.queried }) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  simp only [ProbOracleComp.query, OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_map, PMF.monad_map_eq_map]
  change (ProbComp.eval (K.cprf.adaptiveHandler κ msk b (CPRFOp.eval, x) st)).map _ = _
  have htake : List.take (K.cprf.outLen κ) (K.cprf.eval κ msk x) = K.cprf.eval κ msk x :=
    List.take_of_length_le (le_of_eq (K.cprf.eval_length κ msk x hxlen))
  rw [ConstrainedPRF.adaptiveHandler_eval]
  simp [hxlen, hne, pmf_norm, htake]

private lemma runWith_robCPRF_step_chal (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ x : List Bool) (b : Bool) (st : CPRFState)
    (hcon : st.constrained = some f_κ) (hch : st.challenged = none)
    (hxlen : x.length = K.cprf.inLen κ) (hnotq : st.queried.contains x = false)
    (hpolF : K.cprf.evalPolicy κ f_κ x = false) :
    ProbOracleComp.runWith (fun q s => ProbComp.eval ((K.cprf.adaptiveHandler κ msk b q).run s))
      (List.take (K.cprf.outLen κ) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.challenge, x)) st =
    if !b then
      PMF.pure (K.cprf.eval κ msk x, { st with challenged := some x })
    else
      (BitString.sampleList (K.cprf.outLen κ)).eval.map fun r =>
        (r, { st with challenged := some x }) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  simp only [ProbOracleComp.query, OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_map, PMF.monad_map_eq_map]
  change (ProbComp.eval (K.cprf.adaptiveHandler κ msk b (CPRFOp.challenge, x) st)).map _ = _
  rw [ConstrainedPRF.adaptiveHandler_challenge]
  simp only [hcon, hch, Option.isNone_none, hxlen,
    beq_self_eq_true, hnotq, Bool.not_false, hpolF, Bool.and_self, ite_true]
  cases b
  · have htake : List.take (K.cprf.outLen κ) (K.cprf.eval κ msk x) = K.cprf.eval κ msk x :=
      List.take_of_length_le (le_of_eq (K.cprf.eval_length κ msk x hxlen))
    simp [pmf_norm, htake]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pmf_norm, PMF.map_bind]
    simp only [PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hrlen : r.length = K.cprf.outLen κ :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hr)
    simp [List.take_of_length_le (le_of_eq hrlen)]

private lemma runWith_mem_support_of_invariant {Op State α : Type}
    (oracle : Op × List Bool → State → PMF (List Bool × State))
    (inv : State → Prop)
    (hpres : ∀ q s, inv s → ∀ a s', (a, s') ∈ (oracle q s).support → inv s')
    (prog : WordOracleComp Op α) (s : State) (hs : inv s) :
    ∀ p ∈ (ProbOracleComp.runWith oracle prog s).support, inv p.2 :=
  fun ⟨a, s'⟩ hp => ProbOracleComp.runWith_invariant oracle inv hpres prog s hs a s' hp

private noncomputable def robCPRFJointOracle (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f_κ : List Bool) (j : ℕ) (b : Bool) (q : Unit × List Bool)
    (state : RobCPRFState Sym × CPRFState) : PMF (List Bool × RobCPRFState Sym × CPRFState) :=
  (ProbOracleComp.runWith
    (fun q' s' => ProbComp.eval ((K.cprf.adaptiveHandler κ msk b q').run s'))
    ((robCPRFStepHandler K κ f_κ j q).run state.1) state.2).map
      fun ⟨⟨a, s1'⟩, s2'⟩ => (a, s1', s2')

private def robCPRFInv0 (K : ConstructionComponents encSym) (κ : ℕ) (msk f_κ : List Bool) (j : ℕ) :
    RobCPRFState Sym × CPRFState → Prop := fun ⟨(((seen, target), tVal), _), st⟩ =>
  st.constrained = some f_κ ∧
  st.challenged = target ∧
  (∀ x ∈ seen, K.cprf.evalPolicy κ f_κ x = false) ∧
  (∀ x ∈ st.queried, K.cprf.evalPolicy κ f_κ x = false → x ∈ seen) ∧
  (∀ xt, target = some xt →
    xt ∈ seen ∧ K.cprf.evalPolicy κ f_κ xt = false ∧
      tVal = some (K.cprf.eval κ msk xt)) ∧
  (target = none ↔ seen.length ≤ j)

private lemma robCPRF_pres0 (K : ConstructionComponents encSym) (κ : ℕ) (msk f_κ : List Bool)
    (j : ℕ) :
    ∀ q state, robCPRFInv0 K κ msk f_κ j state → ∀ a state',
      (a, state') ∈ (robCPRFJointOracle K κ msk f_κ j false q state).support →
        robCPRFInv0 K κ msk f_κ j state' := by
  rintro ⟨⟨⟩, π⟩ ⟨⟨⟨⟨seen, target⟩, tVal⟩, tlog⟩, st⟩
    ⟨hcon, hch, hseenF, hqIn, htgtSpec, hnoneIff⟩ a
    ⟨⟨⟨⟨seen', target'⟩, tVal'⟩, tlog'⟩, st'⟩ hmem
  change (a, (((seen', target'), tVal'), tlog'), st') ∈
    ((ProbOracleComp.runWith _ (robCPRFStepHandler K κ f_κ j ((), π)
      (((seen, target), tVal), tlog)) st).map _).support at hmem
  rw [runWith_robCPRFStepHandler] at hmem
  simp only [PMF.map_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨out', _, hmem1⟩ := hmem
  set x := K.classifier.classify κ out'
  have hxlen : x.length = K.cprf.inLen κ := by
    rw [K.classifier.classify_length, K.attrLen_eq]
  by_cases hpol : K.cprf.evalPolicy κ f_κ x = true
  · have hne_ch : st.challenged ≠ some x := by
      rw [hch]; intro h; have := (htgtSpec x h).2.1
      exact Bool.noConfusion (hpol.symm.trans this)
    simp only [hpol, ite_true,
      runWith_robCPRF_step_eval K κ msk false x st hxlen hne_ch,
      PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
    obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
    refine ⟨hcon, hch, hseenF, fun y hy hyF => ?_, htgtSpec, hnoneIff⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Bool.noConfusion (hpol.symm.trans hyF)
    · exact hqIn y hy' hyF
  · have hpolF : K.cprf.evalPolicy κ f_κ x = false := Bool.eq_false_iff.mpr hpol
    simp only [hpolF, Bool.false_eq_true, ite_false] at hmem1
    by_cases htgt : (target == some x) = true
    · simp only [htgt, ite_true, PMF.map_bind, PMF.map_comp, Function.comp_def,
        PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
      obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
      exact ⟨hcon, hch, hseenF, hqIn, htgtSpec, hnoneIff⟩
    · have hne_ch : st.challenged ≠ some x := by
        rw [hch]; intro h; exact htgt (beq_iff_eq.mpr h)
      have htgtF := Bool.eq_false_iff.mpr htgt
      simp only [htgtF, Bool.false_eq_true, ite_false] at hmem1
      by_cases hcont : seen.contains x = true
      · have hx_in : x ∈ seen := List.contains_iff_mem.mp hcont
        simp only [hcont, ite_true,
          runWith_robCPRF_step_eval K κ msk false x st hxlen hne_ch,
          PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
        obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
        refine ⟨hcon, hch, hseenF, fun y hy hyF => ?_, htgtSpec, hnoneIff⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx_in
        · exact hqIn y hy' hyF
      · have hx_notin : x ∉ seen := fun h => hcont (List.contains_iff_mem.mpr h)
        have hnotq : st.queried.contains x = false := by
          rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
          exact fun h => hx_notin (hqIn x h hpolF)
        have hcontF := Bool.eq_false_iff.mpr hcont
        simp only [hcontF, Bool.false_eq_true, ite_false] at hmem1
        by_cases hlen : (seen.length == j) = true
        · have hlen_eq : seen.length = j := beq_iff_eq.mp hlen
          have htgt_none : target = none := hnoneIff.mpr (le_of_eq hlen_eq)
          have hch_none : st.challenged = none := hch.trans htgt_none
          simp only [hlen, ite_true,
            runWith_robCPRF_step_chal K κ msk f_κ x false st hcon hch_none hxlen hnotq hpolF,
            Bool.not_false, PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
            PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
          obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
          refine ⟨hcon, rfl, fun y hy => ?_,
            fun y hy hyF => List.mem_cons_of_mem _ (hqIn y hy hyF), fun xt hxt => ?_,
            by simp [hlen_eq]⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hpolF
            · exact hseenF y hy'
          · injection hxt with hxt_eq; subst hxt_eq
            exact ⟨List.mem_cons_self, hpolF, rfl⟩
        · have hlen_ne : seen.length ≠ j := fun h => hlen (beq_iff_eq.mpr h)
          have hlenF := Bool.eq_false_iff.mpr hlen
          simp only [hlenF, Bool.false_eq_true, ite_false,
            runWith_robCPRF_step_eval K κ msk false x st hxlen hne_ch,
            PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
            PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
          obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
          refine ⟨hcon, hch, fun y hy => ?_, fun y hy hyF => ?_,
            fun xt hxt => ⟨List.mem_cons_of_mem _ (htgtSpec xt hxt).1, (htgtSpec xt hxt).2⟩,
            by simp only [List.length_cons, hnoneIff]; omega⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hpolF
            · exact hseenF y hy'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hqIn y hy' hyF)

private lemma eval_robCPRFAdv_false (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_valid : ∀ κ, K.cprf.validPolicy κ (f κ) = true)
    {δ : ℚ} {Q cskCap : ℕ → ℕ}
    (hcsk_le : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support, dk.length ≤ cskCap κ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (K.cprf.adaptiveGame false (robCPRFAdv K f δ Q cskCap adv) κ) =
      ProbComp.eval (targetGuessGame K f δ Q adv κ) := by
  simp only [ConstrainedPRF.eval_adaptiveGame, eval_targetGuessGame, eval_run_interpret_probComp,
    runWith_robCPRFAdv]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j' _ => ?_
  by_cases hj' : j'.val < Q κ
  · simp only [hj', ite_true]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
    have hcon_step :
        ProbComp.eval ((K.cprf.adaptiveHandler κ msk false (CPRFOp.constrain, f κ)).run
          CPRFState.init) =
        (K.cprf.constrain κ msk (f κ)).eval.map fun dk =>
          (dk, { CPRFState.init with constrained := some (f κ) }) := by
      change ProbComp.eval
        (K.cprf.adaptiveHandler κ msk false (CPRFOp.constrain, f κ) CPRFState.init) = _
      rw [ConstrainedPRF.adaptiveHandler_constrain]
      simp only [CPRFState.init_constrained, CPRFState.init_challenged, Option.isNone_none,
        hf_valid κ, Bool.and_self, ite_true, pmf_norm, PMF.map, Function.comp_def]
    rw [hcon_step, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk hdk => ?_
    have htake_dk : List.take (cskCap κ) dk = dk :=
      List.take_of_length_le (hcsk_le κ msk hmsk dk hdk)
    simp only [Function.comp_def, htake_dk]
    have hinit0 : robCPRFInv0 K κ msk (f κ) j'.val (((([], none), none), []),
        { CPRFState.init with constrained := some (f κ) }) :=
      ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩
    have hsim := ProbOracleComp.runWith_map_state_of_invariant
      (oracle := robCPRFJointOracle K κ msk (f κ) j'.val false)
      (oracle' := fun q s => ProbComp.eval ((targetRealHandler K κ msk (f κ) j'.val q).run s))
      (represent := fun ⟨(((seen, target), _), tlog), _⟩ => ((seen, target), tlog))
      (invariant := robCPRFInv0 K κ msk (f κ) j'.val)
      (preserve := robCPRF_pres0 K κ msk (f κ) j'.val)
      (step := by
        rintro ⟨⟨⟩, π⟩ ⟨⟨⟨⟨seen, target⟩, tVal⟩, tlog⟩, st⟩
          ⟨hcon, hch, hseenF, hqIn, htgtSpec, hnoneIff⟩
        change ((ProbOracleComp.runWith _ (robCPRFStepHandler K κ (f κ) j'.val ((), π)
          (((seen, target), tVal), tlog)) st).map _).map _ =
          ProbComp.eval (targetRealHandler K κ msk (f κ) j'.val ((), π) ((seen, target), tlog))
        rw [runWith_robCPRFStepHandler, eval_targetRealHandler]
        simp only [PMF.map_comp, PMF.map_bind, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
        set x := K.classifier.classify κ out'
        have hxlen : x.length = K.cprf.inLen κ := by
          rw [K.classifier.classify_length, K.attrLen_eq]
        by_cases hpol : K.cprf.evalPolicy κ (f κ) x = true
        · have hne_ch : st.challenged ≠ some x := by
            rw [hch]; intro h; have := (htgtSpec x h).2.1
            exact Bool.noConfusion (hpol.symm.trans this)
          simp only [hpol, ite_true, runWith_robCPRF_step_eval K κ msk false x st hxlen hne_ch,
            PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def]
        · have hpolF : K.cprf.evalPolicy κ (f κ) x = false := Bool.eq_false_iff.mpr hpol
          simp only [hpolF, Bool.false_eq_true, ite_false]
          by_cases htgt : (target == some x) = true
          · have htgt_eq : target = some x := beq_iff_eq.mp htgt
            have htval_eq : tVal = some (K.cprf.eval κ msk x) := (htgtSpec x htgt_eq).2.2
            simp only [htgt, ite_true, htval_eq, Option.getD_some,
              PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def]
          · have hne_ch : st.challenged ≠ some x := by
              rw [hch]; intro h; exact htgt (beq_iff_eq.mpr h)
            have htgtF := Bool.eq_false_iff.mpr htgt
            simp only [htgtF, Bool.false_eq_true, ite_false]
            by_cases hcont : seen.contains x = true
            · simp only [hcont, ite_true, runWith_robCPRF_step_eval K κ msk false x st hxlen hne_ch,
                PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def]
            · have hx_notin : x ∉ seen := fun h => hcont (List.contains_iff_mem.mpr h)
              have hnotq : st.queried.contains x = false := by
                rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
                exact fun h => hx_notin (hqIn x h hpolF)
              have hcontF := Bool.eq_false_iff.mpr hcont
              simp only [hcontF, Bool.false_eq_true, ite_false]
              by_cases hlen : (seen.length == j'.val) = true
              · have hlen_eq : seen.length = j'.val := beq_iff_eq.mp hlen
                have hch_none : st.challenged = none :=
                  hch.trans (hnoneIff.mpr (le_of_eq hlen_eq))
                simp only [hlen, ite_true,
                  runWith_robCPRF_step_chal K κ msk (f κ) x false st hcon hch_none hxlen hnotq
                    hpolF, Bool.not_false, PMF.pure_bind, PMF.bind_bind, PMF.map,
                  Function.comp_def]
              · have hlenF := Bool.eq_false_iff.mpr hlen
                simp only [hlenF, Bool.false_eq_true, ite_false,
                  runWith_robCPRF_step_eval K κ msk false x st hxlen hne_ch,
                  PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def])
      (program := adv κ dk)
      (s := (((([], none), none), []), { CPRFState.init with constrained := some (f κ) }))
      (hs := hinit0)
    have hsupp_inv := runWith_mem_support_of_invariant
      (robCPRFJointOracle K κ msk (f κ) j'.val false) (robCPRFInv0 K κ msk (f κ) j'.val)
      (robCPRF_pres0 K κ msk (f κ) j'.val) (adv κ dk) _ hinit0
    have hproj := congrArg (fun μ => μ.bind fun r =>
        PMF.pure ((r.2.1.2 == some (K.classifier.classify κ r.1)) &&
          relHammingDistSetLtBool r.1 (r.2.2.map Prod.fst) δ &&
          !K.masterDetect κ msk r.1)) hsim
    rw [PMF.bind_map] at hproj
    change (ProbOracleComp.runWith (robCPRFJointOracle K κ msk (f κ) j'.val false)
      (adv κ dk) _).map _ = _
    rw [PMF.map, ← hproj]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hInv := hsupp_inv r hr
    simp only [Function.comp_def, ConstructionComponents.masterDetect_eq_prc_decode]
    by_cases ht : (r.2.1.1.1.2 == some (K.classifier.classify κ r.1)) = true
    · have ht_eq := beq_iff_eq.mp ht
      have hv_eq := (hInv.2.2.2.2.1 _ ht_eq).2.2
      simp [ht, hv_eq]
    · simp [ht]
  · simp [hj', PMF.bind_const]

private def robCPRFInv1 (K : ConstructionComponents encSym) (κ : ℕ) (f_κ : List Bool) (j : ℕ) :
    RobCPRFState Sym × CPRFState → Prop := fun ⟨(((seen, target), tVal), _), st⟩ =>
  st.constrained = some f_κ ∧
  st.challenged = target ∧
  (∀ x ∈ seen, K.cprf.evalPolicy κ f_κ x = false) ∧
  (∀ x ∈ st.queried, K.cprf.evalPolicy κ f_κ x = false → x ∈ seen) ∧
  (target = none ↔ tVal = none) ∧
  (∀ xt, target = some xt → xt ∈ seen ∧ K.cprf.evalPolicy κ f_κ xt = false) ∧
  (target = none ↔ seen.length ≤ j)

private lemma robCPRF_pres1 (K : ConstructionComponents encSym) (κ : ℕ) (msk f_κ : List Bool)
    (j : ℕ) :
    ∀ q state, robCPRFInv1 K κ f_κ j state → ∀ a state',
      (a, state') ∈ (robCPRFJointOracle K κ msk f_κ j true q state).support →
        robCPRFInv1 K κ f_κ j state' := by
  rintro ⟨⟨⟩, π⟩ ⟨⟨⟨⟨seen, target⟩, tVal⟩, tlog⟩, st⟩
    ⟨hcon, hch, hseenF, hqIn, htvIff, htgtSpec, hnoneIff⟩ a
    ⟨⟨⟨⟨seen', target'⟩, tVal'⟩, tlog'⟩, st'⟩ hmem
  change (a, (((seen', target'), tVal'), tlog'), st') ∈
    ((ProbOracleComp.runWith _ (robCPRFStepHandler K κ f_κ j ((), π)
      (((seen, target), tVal), tlog)) st).map _).support at hmem
  rw [runWith_robCPRFStepHandler] at hmem
  simp only [PMF.map_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨out', _, hmem1⟩ := hmem
  set x := K.classifier.classify κ out'
  have hxlen : x.length = K.cprf.inLen κ := by
    rw [K.classifier.classify_length, K.attrLen_eq]
  by_cases hpol : K.cprf.evalPolicy κ f_κ x = true
  · have hne_ch : st.challenged ≠ some x := by
      rw [hch]; intro h; have := (htgtSpec x h).2
      exact Bool.noConfusion (hpol.symm.trans this)
    simp only [hpol, ite_true,
      runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
      PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
    obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
    refine ⟨hcon, hch, hseenF, fun y hy hyF => ?_, htvIff, htgtSpec, hnoneIff⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Bool.noConfusion (hpol.symm.trans hyF)
    · exact hqIn y hy' hyF
  · have hpolF : K.cprf.evalPolicy κ f_κ x = false := Bool.eq_false_iff.mpr hpol
    simp only [hpolF, Bool.false_eq_true, ite_false] at hmem1
    by_cases htgt : (target == some x) = true
    · simp only [htgt, ite_true, PMF.map_bind, PMF.map_comp, Function.comp_def,
        PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
      obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
      exact ⟨hcon, hch, hseenF, hqIn, htvIff, htgtSpec, hnoneIff⟩
    · have hne_ch : st.challenged ≠ some x := by
        rw [hch]; intro h; exact htgt (beq_iff_eq.mpr h)
      have htgtF := Bool.eq_false_iff.mpr htgt
      simp only [htgtF, Bool.false_eq_true, ite_false] at hmem1
      by_cases hcont : seen.contains x = true
      · have hx_in : x ∈ seen := List.contains_iff_mem.mp hcont
        simp only [hcont, ite_true,
          runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
          PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
        obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
        refine ⟨hcon, hch, hseenF, fun y hy hyF => ?_, htvIff, htgtSpec, hnoneIff⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx_in
        · exact hqIn y hy' hyF
      · have hx_notin : x ∉ seen := fun h => hcont (List.contains_iff_mem.mpr h)
        have hnotq : st.queried.contains x = false := by
          rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
          exact fun h => hx_notin (hqIn x h hpolF)
        have hcontF := Bool.eq_false_iff.mpr hcont
        simp only [hcontF, Bool.false_eq_true, ite_false] at hmem1
        by_cases hlen : (seen.length == j) = true
        · have hlen_eq : seen.length = j := beq_iff_eq.mp hlen
          have htgt_none : target = none := hnoneIff.mpr (le_of_eq hlen_eq)
          have hch_none : st.challenged = none := hch.trans htgt_none
          simp only [hlen, ite_true,
            runWith_robCPRF_step_chal K κ msk f_κ x true st hcon hch_none hxlen hnotq hpolF,
            Bool.not_true, Bool.false_eq_true, ite_false,
            PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.mem_support_bind_iff,
            PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
          obtain ⟨r, _, _, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
          refine ⟨hcon, rfl, fun y hy => ?_,
            fun y hy hyF => List.mem_cons_of_mem _ (hqIn y hy hyF), by simp,
            fun xt hxt => ?_, by simp [hlen_eq]⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hpolF
            · exact hseenF y hy'
          · injection hxt with hxt_eq; subst hxt_eq
            exact ⟨List.mem_cons_self, hpolF⟩
        · have hlen_ne : seen.length ≠ j := fun h => hlen (beq_iff_eq.mpr h)
          have hlenF := Bool.eq_false_iff.mpr hlen
          simp only [hlenF, Bool.false_eq_true, ite_false,
            runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
            PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
            PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem1
          obtain ⟨_, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmem1
          refine ⟨hcon, hch, fun y hy => ?_, fun y hy hyF => ?_, htvIff,
            fun xt hxt => ⟨List.mem_cons_of_mem _ (htgtSpec xt hxt).1, (htgtSpec xt hxt).2⟩,
            by simp only [List.length_cons, hnoneIff]; omega⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hpolF
            · exact hseenF y hy'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hqIn y hy' hyF)

private lemma eval_robCPRFAdv_true (K : ConstructionComponents encSym)
    {f : ℕ → List Bool} (hf_valid : ∀ κ, K.cprf.validPolicy κ (f κ) = true)
    {δ : ℚ} {Q cskCap : ℕ → ℕ}
    (hcsk_le : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support, dk.length ≤ cskCap κ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (K.cprf.adaptiveGame true (robCPRFAdv K f δ Q cskCap adv) κ) =
      ProbComp.eval (targetRandCPRFGame K f δ Q adv κ) := by
  simp only [ConstrainedPRF.eval_adaptiveGame, eval_targetRandCPRFGame, eval_targetWithKeyGame,
    eval_run_interpret_probComp, runWith_robCPRFAdv]
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j' _ => ?_
  by_cases hj' : j'.val < Q κ
  · simp only [hj', ite_true]
    conv_rhs => rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
    have hcon_step :
        ProbComp.eval ((K.cprf.adaptiveHandler κ msk true (CPRFOp.constrain, f κ)).run
          CPRFState.init) =
        (K.cprf.constrain κ msk (f κ)).eval.map fun dk =>
          (dk, { CPRFState.init with constrained := some (f κ) }) := by
      change ProbComp.eval
        (K.cprf.adaptiveHandler κ msk true (CPRFOp.constrain, f κ) CPRFState.init) = _
      rw [ConstrainedPRF.adaptiveHandler_constrain]
      simp only [CPRFState.init_constrained, CPRFState.init_challenged, Option.isNone_none,
        hf_valid κ, Bool.and_self, ite_true, pmf_norm, PMF.map, Function.comp_def]
    rw [hcon_step, PMF.bind_map]
    conv_rhs => rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk hdk => ?_
    have htake_dk : List.take (cskCap κ) dk = dk :=
      List.take_of_length_le (hcsk_le κ msk hmsk dk hdk)
    simp only [Function.comp_def, htake_dk]
    -- Simulation from lazy `robCPRFStepHandler + adaptiveHandler true` to eager `rTgt`!
    let eagerOracle (q : Unit × List Bool) (p : List Bool × TargetTrackState Sym) :
        PMF (List Bool × List Bool × TargetTrackState Sym) :=
      (ProbComp.eval
        ((targetParamHandler K κ msk (f κ) j'.val (K.prc.gen κ (K.prg p.1)) q).run p.2)).map
          fun ⟨a, s'⟩ => (a, p.1, s')
    let relate : RobCPRFState Sym × CPRFState → PMF (List Bool × TargetTrackState Sym) :=
      fun ⟨(((seen, target), tVal), tlog), _⟩ =>
        match tVal with
        | none => (BitString.uniformList (K.cprf.outLen κ)).map fun r =>
            (r, ((seen, target), tlog))
        | some r => PMF.pure (r, ((seen, target), tlog))
    have hinit1 : robCPRFInv1 K κ (f κ) j'.val (((([], none), none), []),
        { CPRFState.init with constrained := some (f κ) }) :=
      ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩
    have hsim := ProbOracleComp.runWith_simulation_of_invariant
      (oracle := robCPRFJointOracle K κ msk (f κ) j'.val true)
      (oracle' := eagerOracle) (relate := relate)
      (invariant := robCPRFInv1 K κ (f κ) j'.val)
      (preserve := robCPRF_pres1 K κ msk (f κ) j'.val)
      (step := by
        rintro ⟨⟨⟩, π⟩ ⟨⟨⟨⟨seen, target⟩, tVal⟩, tlog⟩, st⟩
          ⟨hcon, hch, hseenF, hqIn, htvIff, htgtSpec, hnoneIff⟩
        cases tVal with
        | none =>
          have htgt_none : target = none := htvIff.mpr rfl
          subst htgt_none
          have hch_none : st.challenged = none := hch
          change ((ProbOracleComp.runWith _ (robCPRFStepHandler K κ (f κ) j'.val ((), π)
              (((seen, none), none), tlog)) st).map _).bind
                (fun p : List Bool × RobCPRFState Sym × CPRFState => (relate p.2).map (p.1, ·)) =
            ((BitString.uniformList (K.cprf.outLen κ)).map fun r =>
              (r, ((seen, none), tlog))).bind (eagerOracle ((), π))
          unfold eagerOracle
          conv_rhs => dsimp only [StateT.run]
          rw [runWith_robCPRFStepHandler]
          simp only [eval_targetParamHandler, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
            Function.comp_def]
          rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
          set x := K.classifier.classify κ out'
          have hxlen : x.length = K.cprf.inLen κ := by
            rw [K.classifier.classify_length, K.attrLen_eq]
          have hne_ch : st.challenged ≠ some x := by rw [hch_none]; simp
          by_cases hpol : K.cprf.evalPolicy κ (f κ) x = true
          · simp only [hpol, ite_true, runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
              PMF.pure_bind, PMF.bind_bind, relate, PMF.map, Function.comp_def]
            rw [PMF.bind_comm]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
            rw [PMF.bind_comm]
          · have hpolF : K.cprf.evalPolicy κ (f κ) x = false := Bool.eq_false_iff.mpr hpol
            have hnone_beq : (none == some x) = false := rfl
            simp only [hpolF, hnone_beq, Bool.false_eq_true, ite_false]
            by_cases hcont : seen.contains x = true
            · simp only [hcont, ite_true,
                runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
                PMF.pure_bind, PMF.bind_bind, relate, PMF.map, Function.comp_def]
              rw [PMF.bind_comm]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
              rw [PMF.bind_comm]
            · have hx_notin : x ∉ seen := fun h => hcont (List.contains_iff_mem.mpr h)
              have hnotq : st.queried.contains x = false := by
                rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
                exact fun h => hx_notin (hqIn x h hpolF)
              have hcontF := Bool.eq_false_iff.mpr hcont
              simp only [hcontF, Bool.false_eq_true, ite_false]
              by_cases hlen : (seen.length == j'.val) = true
              · simp only [hlen, ite_true,
                  runWith_robCPRF_step_chal K κ msk (f κ) x true st hcon hch_none hxlen hnotq
                    hpolF, Bool.not_true, Bool.false_eq_true, ite_false,
                  BitString.eval_sampleList, PMF.pure_bind, PMF.bind_bind, relate, PMF.map,
                  Function.comp_def]
              · have hlenF := Bool.eq_false_iff.mpr hlen
                simp only [hlenF, Bool.false_eq_true, ite_false,
                  runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
                  PMF.pure_bind, PMF.bind_bind, relate, PMF.map, Function.comp_def]
                rw [PMF.bind_comm]
                refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
                rw [PMF.bind_comm]
        | some rTgt =>
          have htgt_ne_none : target ≠ none := fun h => by have := htvIff.mp h; cases this
          obtain ⟨xt, rfl⟩ := Option.ne_none_iff_exists'.mp htgt_ne_none
          have hlen_gt : ¬ seen.length ≤ j'.val := fun h => by have := hnoneIff.mpr h; cases this
          have hlen_ne : (seen.length == j'.val) = false := beq_false_of_ne (by omega)
          change ((ProbOracleComp.runWith _ (robCPRFStepHandler K κ (f κ) j'.val ((), π)
              (((seen, some xt), some rTgt), tlog)) st).map _).bind
                (fun p : List Bool × RobCPRFState Sym × CPRFState => (relate p.2).map (p.1, ·)) =
            (PMF.pure (rTgt, ((seen, some xt), tlog))).bind (eagerOracle ((), π))
          unfold eagerOracle
          conv_rhs => dsimp only [StateT.run]
          rw [runWith_robCPRFStepHandler]
          simp only [eval_targetParamHandler, PMF.pure_bind, PMF.map_bind, PMF.bind_map,
            PMF.bind_bind, Function.comp_def]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
          set x := K.classifier.classify κ out'
          have hxlen : x.length = K.cprf.inLen κ := by
            rw [K.classifier.classify_length, K.attrLen_eq]
          by_cases hpol : K.cprf.evalPolicy κ (f κ) x = true
          · have hne_ch : st.challenged ≠ some x := by
              rw [hch]; intro h; injection h with h'; rw [← h'] at hpol
              exact Bool.noConfusion (hpol.symm.trans (htgtSpec xt rfl).2)
            simp only [hpol, ite_true, runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
              PMF.pure_bind, PMF.bind_bind, relate, PMF.map, Function.comp_def]
          · have hpolF : K.cprf.evalPolicy κ (f κ) x = false := Bool.eq_false_iff.mpr hpol
            simp only [hpolF, Bool.false_eq_true, ite_false]
            by_cases htgt : (some xt == some x) = true
            · simp only [htgt, ite_true, Option.getD_some,
                PMF.pure_bind, PMF.bind_bind, relate, PMF.map, Function.comp_def]
            · have hne_ch : st.challenged ≠ some x := by
                rw [hch]; intro h; exact htgt (beq_iff_eq.mpr h)
              have htgtF := Bool.eq_false_iff.mpr htgt
              simp only [htgtF, Bool.false_eq_true, ite_false]
              by_cases hcont : seen.contains x = true
              · simp only [hcont, ite_true,
                  runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
                  PMF.pure_bind, PMF.bind_bind, relate, PMF.map, Function.comp_def]
              · have hcontF := Bool.eq_false_iff.mpr hcont
                simp only [hcontF, Bool.false_eq_true, ite_false, hlen_ne,
                  runWith_robCPRF_step_eval K κ msk true x st hxlen hne_ch,
                  PMF.pure_bind, PMF.bind_bind, relate, PMF.map, Function.comp_def])
      (program := adv κ dk)
      (s := (((([], none), none), []), { CPRFState.init with constrained := some (f κ) }))
      (hs := hinit1)
    have hsupp_inv := runWith_mem_support_of_invariant
      (robCPRFJointOracle K κ msk (f κ) j'.val true) (robCPRFInv1 K κ (f κ) j'.val)
      (robCPRF_pres1 K κ msk (f κ) j'.val) (adv κ dk) _ hinit1
    -- Connect `eagerOracle` run to `BitString.uniformList.bind (runWith targetParamHandler)`!
    have heager_eq : ∀ (rTgt : List Bool),
        ProbOracleComp.runWith eagerOracle (adv κ dk) (rTgt, (([], none), [])) =
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval
              ((targetParamHandler K κ msk (f κ) j'.val (K.prc.gen κ (K.prg rTgt)) q).run s))
            (adv κ dk) (([], none), [])).map fun ⟨a, s'⟩ => (a, rTgt, s') := by
      intro rTgt
      exact (ProbOracleComp.runWith_map_state
        (oracle := fun q s => ProbComp.eval
          ((targetParamHandler K κ msk (f κ) j'.val (K.prc.gen κ (K.prg rTgt)) q).run s))
        (oracle' := eagerOracle) (represent := fun s => (rTgt, s))
        (step := fun _ _ => rfl) (program := adv κ dk) (s := (([], none), []))).symm
    have hproj := congrArg (fun μ => μ.bind fun r =>
        PMF.pure ((r.2.2.1.2 == some (K.classifier.classify κ r.1)) &&
          relHammingDistSetLtBool r.1 (r.2.2.2.map Prod.fst) δ &&
          !K.prc.decode κ (K.prc.gen κ (K.prg r.2.1)) (K.randRecover.recover κ r.1))) hsim
    have hL_eq :
        ((ProbOracleComp.runWith (robCPRFJointOracle K κ msk (f κ) j'.val true)
          (adv κ dk)
          (((([], none), none), []), { CPRFState.init with constrained := some (f κ) })).bind
            fun r => (relate r.2).map (r.1, ·)).bind (fun r =>
              PMF.pure ((r.2.2.1.2 == some (K.classifier.classify κ r.1)) &&
                relHammingDistSetLtBool r.1 (r.2.2.2.map Prod.fst) δ &&
                !K.prc.decode κ (K.prc.gen κ (K.prg r.2.1)) (K.randRecover.recover κ r.1))) =
        (ProbOracleComp.runWith (robCPRFJointOracle K κ msk (f κ) j'.val true)
          (adv κ dk)
          (((([], none), none), []), { CPRFState.init with constrained := some (f κ) })).bind
            fun r =>
              PMF.pure ((r.2.1.1.1.2 == some (K.classifier.classify κ r.1)) &&
                relHammingDistSetLtBool r.1 (r.2.1.2.map Prod.fst) δ &&
                !K.prc.decode κ (K.prc.gen κ (K.prg (r.2.1.1.2.getD [])))
                  (K.randRecover.recover κ r.1)) := by
      rw [PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hInv := hsupp_inv r hr
      rcases r with ⟨outStar, ⟨⟨⟨⟨seen, target⟩, tVal⟩, tlog⟩, st⟩⟩
      cases tVal with
      | none =>
        have htgt_none : target = none := hInv.2.2.2.2.1.mpr rfl
        subst htgt_none
        have hnone_beq : (none == some (K.classifier.classify κ outStar)) = false := rfl
        simp only [relate, PMF.bind_map, Function.comp_def, hnone_beq,
          Bool.false_and, PMF.bind_const]
      | some rTgt =>
        simp only [relate, PMF.pure_map, PMF.pure_bind, Option.getD_some]
    change (ProbOracleComp.runWith (robCPRFJointOracle K κ msk (f κ) j'.val true)
      (adv κ dk) _).map _ = _
    rw [PMF.map]
    dsimp only [Function.comp_def]
    rw [← hL_eq, hproj]
    simp only [relate, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun rTgt _ => ?_
    rw [heager_eq rTgt, PMF.bind_map]
    rfl
  · simp [hj', PMF.bind_const]

/-- **Step C1 (`targetGuess_to_targetRandCPRF`, `main.tex:821`)**: switching the target attribute's
CPRF value from `CPRF.Eval(msk, x̃)` (`G₁`) to a fresh random `r̃ ∈ {0, 1}^{outLen κ}` (`G₁'`) is
computationally indistinguishable under adaptive CPRF security. -/
theorem targetGuess_to_targetRandCPRF (K : ConstructionComponents encSym)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    (hf_valid : ∀ κ, K.cprf.validPolicy κ (f κ) = true)
    {δ : ℚ} {Q : ℕ → ℕ} (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {adv : ℕ → List Bool → WordOracleComp Unit (List Sym)}
    (hadv : IsOraclePPT (encList encSym) adv) :
    Negligible fun κ =>
      Game.advantage
        (ProbComp.eval (targetGuessGame K f δ Q adv κ))
        (ProbComp.eval (targetRandCPRFGame K f δ Q adv κ)) := by
  obtain ⟨cm, dm, hmskLen⟩ := K.cprf.gen_ppt.length_le
  obtain ⟨cc, dc, hcskLen⟩ := K.cprf.constrain_ppt.length_le
  obtain ⟨cf, df, hfLen⟩ := hf_pt.polyBounded_length.exists_le
  let mskBound (κ : ℕ) : ℕ := cm * (κ + 1) ^ dm
  let fBound (κ : ℕ) : ℕ := cf * (κ + 1) ^ df
  let cskCap (κ : ℕ) : ℕ := cc * (2 * κ + 1 + (2 * mskBound κ + 1 + fBound κ) + 1) ^ dc
  have hcsk_pt : ComputableInPolyTime cskCap encUnary encUnary := by
    dsimp only [cskCap, mskBound, fBound]; polytime
  have hcsk_le : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support, dk.length ≤ cskCap κ := by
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
    exact h3.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h4 dc))
  have hneg := hAdapt (robCPRFAdv K f δ Q cskCap adv)
    (isOraclePPT_robCPRFAdv K hf_pt hQ_pt hcsk_pt hadv)
  refine negligible_of_le hneg fun κ => ?_
  dsimp only
  rw [eval_robCPRFAdv_false K hf_valid hcsk_le adv κ,
    eval_robCPRFAdv_true K hf_valid hcsk_le adv κ]

end StepC1

end Papers.arxiv_2608_03174
