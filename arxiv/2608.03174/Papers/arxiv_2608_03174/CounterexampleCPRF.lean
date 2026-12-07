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
public import Papers.arxiv_2608_03174.CounterexampleCPRFBase
import Papers.arxiv_2608_03174.CounterexampleCPRFHit
import Papers.arxiv_2608_03174.CPRFHybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Separation Between Literal Pre-Challenge and Adaptive CPRF Security

Documents the formalization note for `CPRFdef` (`main.tex:759–768`) versus the adaptive CPRF
security used in Lemmas 16–17 (`main.tex:476, 821, 886`) of Huang–Lee–Raffel–Tang
(`arXiv:2608.03174v1`).

Given any correct, pre-challenge-secure `ConstrainedPRF` `F₀` with input length `≥ κ + 2`, output
length `≥ 1`, and a polynomial-time valid all-false policy family `f₀`, `cprfCounterexample F₀`
satisfies `IsCorrect` and literal `IsPreChallengeSecure` (`CPRFdef`, `main.tex:759–768`) while
failing `IsAdaptiveSecure` (Boneh–Waters 2013, Def. 2.2).

## Main results

* `Papers.arxiv_2608_03174.cprfCounterexample_isPreChallengeSecure`: `cprfCounterexample F₀`
  satisfies literal `IsPreChallengeSecure`.
* `Papers.arxiv_2608_03174.cprf_preChallenge_not_adaptive`: `IsPreChallengeSecure` does not
  imply `IsAdaptiveSecure` for correct constrained PRFs.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- One-time-pad joint identity for two independent uniform `m`-bit strings:
`(r₁ ⊕ r₂, r₁, r₂)` can be sampled by first drawing `z ← Unif(m)`, then `r₁ ← Unif(m)`, and
setting `r₂ := r₁ ⊕ z`. -/
private lemma uniformList_otp_split {α : Type} (m : ℕ)
    (f : List Bool → List Bool → List Bool → PMF α) :
    (BitString.uniformList m).bind (fun z =>
      (BitString.uniformList m).bind fun r₁ => f z r₁ (List.zipWith Bool.xor r₁ z)) =
    (BitString.uniformList m).bind (fun r₁ =>
      (BitString.uniformList m).bind fun r₂ => f (List.zipWith Bool.xor r₁ r₂) r₁ r₂) := by
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r₁ hr₁ => ?_
  have hlr1 := BitString.length_of_mem_support_uniformList hr₁
  have hotp : (BitString.uniformList m).map (fun r₂ => List.zipWith Bool.xor r₁ r₂) =
      BitString.uniformList m := by
    have h := BitString.uniformList_map_zipWith_xor r₁
    rw [hlr1] at h
    simpa only [zipWith_xor_comm] using h
  conv_lhs => rw [← hotp, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r₂ hr₂ => ?_
  have hlr2 := BitString.length_of_mem_support_uniformList hr₂
  simp only [Function.comp_def, zipWith_xor_cancel_left (hlr1.trans hlr2.symm)]

private lemma runWith_sample_cprfC {State γ : Type}
    (oracle : CPRFOp × List Bool → State → PMF (List Bool × State))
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
      PMF.monad_map_eq_map, PMF.map, PMF.monad_bind_eq_bind]; rfl
  rw [hlift]
  simpa only [ProbComp.eval, OracleComp.evalWith_eq_interpret, PMF.monad_map_eq_map] using hread

private abbrev EagerState : Type :=
  Option (List Bool × List Bool × List Bool × List Bool) × CPRFState

private noncomputable def cprfJointOracle (F₀ : ConstrainedPRF) (κ : ℕ)
    (cskCap : ℕ → List Bool → ℕ) (msk₀ : List Bool) (b : Bool)
    (q : CPRFOp × List Bool) (p : PreSimState × CPRFState) :
    PMF (List Bool × PreSimState × CPRFState) :=
  (ProbOracleComp.runWith
    (fun q' s' => ProbComp.eval (F₀.preChallengeHandler κ msk₀ b q' s'))
    (preSimHandler F₀ κ cskCap q p.1) p.2).map fun ⟨⟨a, s1⟩, s2⟩ => (a, s1, s2)

private noncomputable def cprfEagerOracle (F₀ : ConstrainedPRF) (κ : ℕ)
    (msk₀ : List Bool) (b : Bool) (q : CPRFOp × List Bool) (p : EagerState) :
    PMF (List Bool × EagerState) :=
  let zeros := List.replicate (F₀.outLen κ) false
  match p.1 with
  | none => PMF.pure ([], (none, p.2))
  | some (u₁, u₂, r₁, r₂) =>
    (ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q p.2)).map fun ⟨a, s'⟩ =>
      let opt' :=
        if s'.challenged.isSome then none
        else match s'.constrained with
          | none => some (u₁, u₂, r₁, r₂)
          | some C =>
            some (u₁, u₂,
              if F₀.evalPolicy κ C u₁ then zeros else r₁,
              if F₀.evalPolicy κ C u₂ then zeros else r₂)
      let st' := if s'.challenged.isSome then { s' with challenged := some [] } else s'
      (a, opt', st')

private def cprfSimInv (F₀ : ConstrainedPRF) (κ : ℕ) (p : PreSimState × CPRFState) : Prop :=
  (p.2.challenged.isSome = true → p.1.2 = true) ∧
  match p.1.1 with
  | none => p.2.constrained = none ∧ p.1.2 = false
  | some (C, u₁, u₂, z') =>
    p.2.constrained = some C ∧ u₁.length = F₀.inLen κ ∧ u₂.length = F₀.inLen κ ∧
      z'.length = F₀.outLen κ

private noncomputable def cprfSimRelate (F₀ : ConstrainedPRF) (κ : ℕ)
    (p : PreSimState × CPRFState) : PMF EagerState :=
  let n := F₀.inLen κ
  let m := F₀.outLen κ
  let zeros := List.replicate m false
  if p.1.2 then PMF.pure (none, { p.2 with challenged := some [] })
  else match p.1.1 with
    | none =>
      (BitString.uniformList n).bind fun u₁ =>
        (BitString.uniformList n).bind fun u₂ =>
          (BitString.uniformList m).bind fun r₁ =>
            (BitString.uniformList m).map fun r₂ => (some (u₁, u₂, r₁, r₂), p.2)
    | some (C, u₁, u₂, z') =>
      let p₁ := F₀.evalPolicy κ C u₁
      let p₂ := F₀.evalPolicy κ C u₂
      if !p₁ && !p₂ && (u₁ != u₂) then
        (BitString.uniformList m).map fun r₁ =>
          (some (u₁, u₂, r₁, List.zipWith Bool.xor r₁ z'), p.2)
      else
        (BitString.uniformList m).bind fun r₁ =>
          (BitString.uniformList m).map fun r₂ =>
            (some (u₁, u₂, if p₁ then zeros else r₁, if p₂ then zeros else r₂), p.2)

private lemma cprfEager_eq_noHit (F₀ : ConstrainedPRF) (κ : ℕ)
    (msk₀ : List Bool) (b : Bool) (prog : WordOracleComp CPRFOp Bool)
    (u₁ u₂ r₁ r₂ : List Bool) :
    (ProbOracleComp.runWith (cprfEagerOracle F₀ κ msk₀ b) prog
      (some (u₁, u₂, r₁, r₂), CPRFState.init)).map Prod.fst =
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
      prog CPRFState.init).map Prod.fst := by
  let zeros := List.replicate (F₀.outLen κ) false
  let rep (s : CPRFState) : EagerState :=
    if s.challenged.isSome then (none, { s with challenged := some [] })
    else match s.constrained with
      | none => (some (u₁, u₂, r₁, r₂), s)
      | some C =>
        (some (u₁, u₂,
          if F₀.evalPolicy κ C u₁ then zeros else r₁,
          if F₀.evalPolicy κ C u₂ then zeros else r₂), s)
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q s => ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
    (oracle' := cprfEagerOracle F₀ κ msk₀ b) (represent := rep)
    (step := by
      rintro ⟨op, arg⟩ s
      change (ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b (op, arg) s)).map _ =
        cprfEagerOracle F₀ κ msk₀ b (op, arg) (rep s)
      by_cases hch : s.challenged.isSome = true
      · have hchN : s.challenged.isNone = false := by cases h : s.challenged <;> simp_all
        simp only [rep, hch, ite_true, cprfEagerOracle]
        cases op with
        | eval => simp [noHitHandler_eval, hch, hchN, pmf_norm, PMF.pure_map]
        | constrain => simp [noHitHandler_constrain, hch, hchN, pmf_norm, PMF.pure_map]
        | challenge =>
          cases h : s.constrained <;>
            simp [noHitHandler_challenge, hch, hchN, h, pmf_norm, PMF.pure_map]
      · have hchF : s.challenged.isSome = false := Bool.eq_false_iff.mpr hch
        have hchN : s.challenged.isNone = true := by cases h : s.challenged <;> simp_all
        simp only [rep, hchF, Bool.false_eq_true, ite_false]
        cases hcon : s.constrained with
        | none =>
          cases op
          · simp only [cprfEagerOracle, noHitHandler_eval, hcon, Option.isNone_none, hchN,
              Bool.true_and]
            split_ifs <;> simp [hchF, hcon, pmf_norm, PMF.pure_map]
          · simp only [cprfEagerOracle, noHitHandler_constrain, hcon, Option.isNone_none, hchN,
              Bool.true_and]
            split_ifs <;> simp [hchF, hcon, pmf_norm, PMF.map, zeros]
          · simp [cprfEagerOracle, noHitHandler_challenge, hchF, hcon, pmf_norm, PMF.pure_map]
        | some C =>
          cases op
          · simp only [cprfEagerOracle, noHitHandler_eval, hcon, Option.isNone_some, Bool.false_and,
              Bool.false_eq_true, ite_false, pmf_norm, PMF.pure_map, hchF]
            cases F₀.evalPolicy κ C u₁ <;> cases F₀.evalPolicy κ C u₂ <;> simp [zeros]
          · simp only [cprfEagerOracle, noHitHandler_constrain, hcon, Option.isNone_some,
              Bool.false_and, Bool.false_eq_true, ite_false, pmf_norm, PMF.pure_map, hchF]
            cases F₀.evalPolicy κ C u₁ <;> cases F₀.evalPolicy κ C u₂ <;> simp [zeros]
          · simp only [cprfEagerOracle, noHitHandler_challenge, hcon]
            by_cases hcond :
                (s.challenged.isNone && (arg.length == F₀.inLen κ) &&
                  ((arg == u₁) || (arg == u₂) || !s.queried.contains arg) &&
                  (F₀.evalPolicy κ C arg == false)) = true
            · have hp : F₀.evalPolicy κ C arg = false := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
              have hans :
                  (if (arg == u₁) = true then r₁
                    else if (arg == u₂) = true then r₂ else F₀.eval κ msk₀ arg) =
                  (if (arg == u₁) = true then (if F₀.evalPolicy κ C u₁ = true then zeros else r₁)
                    else if (arg == u₂) = true then
                      (if F₀.evalPolicy κ C u₂ = true then zeros else r₂)
                    else F₀.eval κ msk₀ arg) := by
                by_cases h1 : (arg == u₁) = true
                · rw [beq_iff_eq.mp h1] at hp; simp [h1, hp]
                · by_cases h2 : (arg == u₂) = true
                  · rw [beq_iff_eq.mp h2] at hp; simp [h1, h2, hp]
                  · simp [h1, h2]
              cases b
              · simp only [hcond, ite_true, Bool.not_false, pmf_norm, PMF.pure_map,
                  Option.isSome_some, hans]
              · simp only [hcond, ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
                  pmf_norm, PMF.map_bind, PMF.pure_map, Option.isSome_some]
            · have hcondF := Bool.eq_false_iff.mpr hcond
              simp only [hcondF, Bool.false_eq_true, ite_false, pmf_norm, PMF.pure_map,
                hchF, hcon]
              cases F₀.evalPolicy κ C u₁ <;> cases F₀.evalPolicy κ C u₂ <;> simp [zeros])
    (program := prog) (s := CPRFState.init)
  have hproj := congrArg (PMF.map Prod.fst) hsim
  simpa only [PMF.map_comp, Function.comp_def, rep, CPRFState.init_challenged,
    CPRFState.init_constrained, Option.isSome_none, Bool.false_eq_true, ite_false] using hproj.symm

private lemma cprfJoint_preserves_inv (F₀ : ConstrainedPRF) (κ : ℕ)
    (hOut : 1 ≤ F₀.outLen κ) (cskCap : ℕ → List Bool → ℕ)
    (msk₀ : List Bool) (b : Bool) :
    ∀ q p, cprfSimInv F₀ κ p →
      ∀ a p', (a, p') ∈ (cprfJointOracle F₀ κ cskCap msk₀ b q p).support →
        cprfSimInv F₀ κ p' := by
  rintro ⟨op, arg⟩ ⟨⟨optData, hasCh⟩, st⟩ ⟨hchImp, hoptInv⟩ a ⟨⟨optData', hasCh'⟩, st'⟩ hmem
  dsimp only [cprfSimInv] at hchImp hoptInv ⊢
  change (a, (optData', hasCh'), st') ∈ ((ProbOracleComp.runWith
    (fun q' s' => ProbComp.eval (F₀.preChallengeHandler κ msk₀ b q' s'))
    (preSimHandler F₀ κ cskCap (op, arg) (optData, hasCh)) st).map _).support at hmem
  cases op with
  | eval =>
    cases optData with
    | none =>
      rw [preSimHandler_eval] at hmem
      rcases hoptInv with ⟨hconN, rfl⟩
      have hchN : st.challenged = none := by
        cases h : st.challenged with
        | none => rfl
        | some _ => exfalso; exact Bool.noConfusion (hchImp (by simp [h]))
      by_cases hlen : (arg.length == F₀.inLen κ) = true
      · simp only [Bool.not_false, hlen, Bool.and_self, ite_true, runWith_bind_cprfC,
          runWith_query_take_cprfC, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
          PMF.pure_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        obtain ⟨⟨y, s2⟩, hq, rfl, ⟨rfl, rfl⟩, rfl⟩ := hmem
        simp only [ConstrainedPRF.preChallengeHandler_eval, hconN, hchN, Option.isNone_none, hlen,
          Bool.and_self, ite_true, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
        rcases hq with ⟨_, rfl⟩
        exact ⟨by simp, rfl, rfl⟩
      · have hlenF := Bool.eq_false_iff.mpr hlen
        simp only [Bool.not_false, Bool.true_and, hlenF, Bool.false_eq_true, ite_false,
          ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨hchImp, hconN, rfl⟩
    | some data =>
      rw [preSimHandler_eval] at hmem
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨hchImp, hoptInv⟩
  | constrain =>
    cases optData with
    | none =>
      rw [preSimHandler_constrain] at hmem
      rcases hoptInv with ⟨hconN, rfl⟩
      have hchN : st.challenged = none := by
        cases h : st.challenged with
        | none => rfl
        | some _ => exfalso; exact Bool.noConfusion (hchImp (by simp [h]))
      by_cases hval : F₀.validPolicy κ arg = true
      · simp only [Bool.not_false, hval, Bool.and_self, ite_true, runWith_bind_cprfC,
          runWith_query_take_cprfC, runWith_sample_cprfC, ProbOracleComp.runWith_pure,
          PMF.map_bind, PMF.bind_map, PMF.pure_map, BitString.eval_sampleList, Function.comp_def,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        obtain ⟨⟨csk₀, s2⟩, hq, u₁, hu1, u₂, hu2, _, _, _, _, z', hz', rfl, ⟨rfl, rfl⟩, rfl⟩ :=
          hmem
        simp only [ConstrainedPRF.preChallengeHandler_constrain, hconN, hchN, Option.isNone_none,
          hval, Bool.and_self, ite_true, pmf_norm, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
        obtain ⟨_, _, _, rfl⟩ := hq
        exact ⟨by simp, rfl,
          BitString.length_of_mem_support_uniformList hu1,
          BitString.length_of_mem_support_uniformList hu2,
          BitString.length_of_mem_support_uniformList hz'⟩
      · have hvalF := Bool.eq_false_iff.mpr hval
        simp only [Bool.not_false, Bool.true_and, hvalF, Bool.false_eq_true, ite_false,
          ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨hchImp, hconN, rfl⟩
    | some data =>
      rw [preSimHandler_constrain] at hmem
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨hchImp, hoptInv⟩
  | challenge =>
    cases optData with
    | none =>
      rw [preSimHandler_challenge] at hmem
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨hchImp, hoptInv⟩
    | some data =>
      rcases data with ⟨C, u₁, u₂, z'⟩
      rw [preSimHandler_challenge] at hmem
      rcases hoptInv with ⟨hconS, hlu1, hlu2, hlz'⟩
      by_cases hcond : (!hasCh && (arg.length == F₀.inLen κ) &&
          (F₀.evalPolicy κ C arg == false)) = true
      · have hchF : hasCh = false := by
          have := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcond).1).1
          simpa using this
        subst hchF
        have hstChN : st.challenged = none := by
          cases h : st.challenged with
          | none => rfl
          | some _ => exfalso; exact Bool.noConfusion (hchImp (by simp [h]))
        by_cases hhit : ((arg == u₁) || (arg == u₂)) = true
        · simp only [hcond, hhit, ite_true, runWith_bind_cprfC, runWith_sample_cprfC,
            ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map,
            Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          obtain ⟨_, _, rfl, ⟨rfl, rfl⟩, rfl⟩ := hmem
          exact ⟨fun _ => rfl, hconS, hlu1, hlu2, hlz'⟩
        · have hhitF := Bool.eq_false_iff.mpr hhit
          simp only [hcond, ite_true, hhitF, Bool.false_eq_true, ite_false, runWith_bind_cprfC,
            runWith_query_take_cprfC, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
            PMF.pure_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          obtain ⟨⟨y, s2⟩, hq, rfl, ⟨rfl, rfl⟩, rfl⟩ := hmem
          have hlenA : (arg.length == F₀.inLen κ) = true :=
            ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcond).1).2
          have hpolA : (F₀.evalPolicy κ C arg == false) = true :=
            ((Bool.and_eq_true _ _).mp hcond).2
          simp only [ConstrainedPRF.preChallengeHandler_challenge, hconS, hstChN,
            Option.isNone_none, hlenA, hpolA, Bool.true_and, Bool.and_true] at hq
          by_cases hqmem : (!st.queried.contains arg) = true
          · simp only [hqmem, ite_true] at hq
            have hyl : y.length = F₀.outLen κ := by
              cases b
              · simp only [Bool.not_false, ite_true, pmf_norm, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hq
                rcases hq with ⟨rfl, _⟩; exact F₀.eval_length κ msk₀ arg (beq_iff_eq.mp hlenA)
              · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pmf_norm,
                  BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hq
                obtain ⟨y', hy', rfl, _⟩ := hq
                exact BitString.length_of_mem_support_uniformList hy'
            have hne_empty : !(List.take (F₀.outLen κ) y).isEmpty = true := by
              rw [List.take_of_length_le hyl.le]
              cases y with | nil => simp at hyl; omega | cons _ _ => rfl
            have hs2_con : st'.constrained = some C := by
              cases b
              · simp only [Bool.not_false, ite_true, pmf_norm, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hq
                rcases hq with ⟨_, rfl⟩; rfl
              · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pmf_norm,
                  PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
                obtain ⟨_, _, _, rfl⟩ := hq; rfl
            exact ⟨fun _ => hne_empty, hs2_con, hlu1, hlu2, hlz'⟩
          · have hqmemF := Bool.eq_false_iff.mpr hqmem
            simp only [hqmemF, Bool.false_eq_true, ite_false, pmf_norm, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩
            exact ⟨by simp [hstChN], hconS, hlu1, hlu2, hlz'⟩
      · have hcondF := Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ite_false, ProbOracleComp.runWith_pure,
          PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨hchImp, hconS, hlu1, hlu2, hlz'⟩

private lemma cprfJoint_sim_step (F₀ : ConstrainedPRF) (κ : ℕ)
    (hOut : 1 ≤ F₀.outLen κ) (cskCap : ℕ → List Bool → ℕ)
    (msk₀ : List Bool)
    (hcsk_le : ∀ C, ∀ csk₀ ∈ (ProbComp.eval (F₀.constrain κ msk₀ C)).support,
      csk₀.length ≤ cskCap κ C)
    (b : Bool) (q : CPRFOp × List Bool) (p : PreSimState × CPRFState)
    (hp : cprfSimInv F₀ κ p) :
    (cprfJointOracle F₀ κ cskCap msk₀ b q p).bind (fun r =>
      (cprfSimRelate F₀ κ r.2).map fun s' => (r.1, s')) =
    (cprfSimRelate F₀ κ p).bind fun s => cprfEagerOracle F₀ κ msk₀ b q s := by
  rcases q with ⟨op, arg⟩
  rcases p with ⟨⟨optData, hasCh⟩, st⟩
  rcases hp with ⟨hchImp, hoptInv⟩
  dsimp only [cprfSimInv] at hchImp hoptInv
  let n := F₀.inLen κ
  let m := F₀.outLen κ
  let zeros := List.replicate m false
  by_cases hhasCh : hasCh = true
  · subst hhasCh
    have hjoint_noop : cprfJointOracle F₀ κ cskCap msk₀ b (op, arg) ((optData, true), st) =
        PMF.pure ([], (optData, true), st) := by
      unfold cprfJointOracle
      cases op with
      | eval =>
        cases optData <;> simp [preSimHandler_eval, ProbOracleComp.runWith_pure, PMF.pure_map]
      | constrain =>
        cases optData <;> simp [preSimHandler_constrain, ProbOracleComp.runWith_pure, PMF.pure_map]
      | challenge =>
        cases optData <;> simp [preSimHandler_challenge, ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [hjoint_noop, cprfSimRelate, ite_true, PMF.pure_bind, PMF.pure_map, cprfEagerOracle]
  · have hhasChF : hasCh = false := Bool.eq_false_iff.mpr hhasCh
    subst hhasChF
    have hstChN : st.challenged = none := by
      cases h : st.challenged with
      | none => rfl
      | some _ => exfalso; exact Bool.noConfusion (hchImp (by simp [h]))
    cases optData with
    | none =>
      rcases hoptInv with ⟨hconN, -⟩
      cases op with
      | eval =>
        by_cases hlen : (arg.length == n) = true
        · have hq : ProbComp.eval (F₀.preChallengeHandler κ msk₀ b (CPRFOp.eval, arg) st) =
              PMF.pure (F₀.eval κ msk₀ arg, { st with queried := arg :: st.queried }) := by
            simp [ConstrainedPRF.preChallengeHandler_eval, hconN, hstChN, hlen, pmf_norm, n]
          have hlenEv := F₀.eval_length κ msk₀ arg (beq_iff_eq.mp hlen)
          simp only [cprfJointOracle, preSimHandler_eval, Bool.not_false, n, hlen, Bool.and_self,
            ite_true, runWith_bind_cprfC, runWith_query_take_cprfC, ProbOracleComp.runWith_pure,
            Function.comp_def, hq, PMF.pure_bind,
            List.take_of_length_le hlenEv.le, cprfSimRelate, Bool.false_eq_true, ite_false,
            cprfEagerOracle, noHitHandler_eval, hconN, hstChN, Option.isNone_none,
            Option.isSome_none, pmf_norm, PMF.bind_bind, PMF.map]
        · have hlenF : (arg.length == F₀.inLen κ) = false := Bool.eq_false_iff.mpr hlen
          simp only [cprfJointOracle, preSimHandler_eval, Bool.not_false, Bool.true_and, hlenF,
            Bool.false_eq_true, ite_false, ProbOracleComp.runWith_pure,
            PMF.pure_bind, cprfSimRelate, cprfEagerOracle, noHitHandler_eval, hconN, hstChN,
            Option.isNone_none, Option.isSome_none, pmf_norm, PMF.bind_bind, PMF.map]
      | challenge =>
        simp only [cprfJointOracle, preSimHandler_challenge, ProbOracleComp.runWith_pure,
          PMF.pure_bind, cprfSimRelate, Bool.false_eq_true, ite_false, cprfEagerOracle,
          noHitHandler_challenge, hconN, hstChN, Option.isSome_none, pmf_norm, PMF.bind_bind,
          PMF.map]
      | constrain =>
        by_cases hval : F₀.validPolicy κ arg = true
        · have hq : ProbComp.eval
              (F₀.preChallengeHandler κ msk₀ b (CPRFOp.constrain, arg) st) =
              (F₀.constrain κ msk₀ arg).eval.map fun csk₀ =>
                (csk₀, { st with constrained := some arg }) := by
            simp [ConstrainedPRF.preChallengeHandler_constrain, hconN, hstChN, hval, pmf_norm,
              PMF.map]
          simp only [cprfJointOracle, preSimHandler_constrain, Bool.not_false, hval, Bool.and_self,
            ite_true, runWith_bind_cprfC, runWith_query_take_cprfC, runWith_sample_cprfC,
            ProbOracleComp.runWith_pure, BitString.eval_sampleList, Function.comp_def, hq,
            cprfSimRelate, Bool.false_eq_true, ite_false, cprfEagerOracle, noHitHandler_constrain,
            hconN, hstChN, Option.isNone_none, Option.isSome_none, pmf_norm, PMF.bind_bind,
            PMF.pure_bind, PMF.map]
          -- Pull `(F₀.constrain κ msk₀ arg).eval` outside on RHS preserving `(u₁, u₂, r₁, r₂)`.
          conv_rhs => arg 2; ext u₁; arg 2; ext u₂; arg 2; ext r₁; rw [PMF.bind_comm]
          conv_rhs => arg 2; ext u₁; arg 2; ext u₂; rw [PMF.bind_comm]
          conv_rhs => arg 2; ext u₁; rw [PMF.bind_comm]
          conv_rhs => rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun csk₀ hcsk₀ => ?_
          rw [List.take_of_length_le (hcsk_le arg csk₀ hcsk₀)]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun u₁ _ => ?_
          refine Probability.PMF.bind_congr_on_support _ _ _ fun u₂ _ => ?_
          cases hp1 : F₀.evalPolicy κ arg u₁ <;> cases hp2 : F₀.evalPolicy κ arg u₂
          · by_cases hneq : (u₁ != u₂) = true
            · simp only [hneq, Bool.not_false, Bool.false_eq_true, ite_false,
                Bool.and_self, ite_true, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
              exact uniformList_otp_split (F₀.outLen κ) fun z r₁ r₂ =>
                PMF.pure (u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++
                  List.replicate (F₀.outLen κ) false ++ z ++ csk₀,
                  some (u₁, u₂, r₁, r₂), { st with constrained := some arg, challenged := none })
            · have hneqF := Bool.eq_false_iff.mpr hneq
              simp only [hneqF, Bool.not_false, Bool.false_eq_true, ite_false,
                Bool.and_false, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
          · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
              Bool.and_false, Bool.false_and, ite_true, PMF.bind_bind, PMF.pure_bind,
              PMF.bind_const]
            exact PMF.bind_comm _ _ _
          · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
              Bool.false_and, ite_true, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.false_and,
              ite_true, PMF.pure_bind, PMF.bind_const]
        · have hvalF := Bool.eq_false_iff.mpr hval
          simp only [cprfJointOracle, preSimHandler_constrain, Bool.not_false, Bool.true_and, hvalF,
            Bool.false_eq_true, ite_false, ProbOracleComp.runWith_pure,
            PMF.pure_bind, cprfSimRelate, cprfEagerOracle, noHitHandler_constrain, hconN, hstChN,
            Option.isNone_none, Option.isSome_none, pmf_norm, PMF.bind_bind, PMF.map]
    | some data =>
      rcases data with ⟨C, u₁, u₂, z'⟩
      rcases hoptInv with ⟨hconS, hlu1, hlu2, hlz'⟩
      have hnoop_rel : ∀ (q_out : CPRFOp × List Bool),
          (∀ r₁' r₂',
            ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁' r₂' msk₀ b q_out st) =
              PMF.pure ([], st)) →
          (cprfSimRelate F₀ κ ((some (C, u₁, u₂, z'), false), st)).map (fun s' => ([], s')) =
          (cprfSimRelate F₀ κ ((some (C, u₁, u₂, z'), false), st)).bind
            (fun s => cprfEagerOracle F₀ κ msk₀ b q_out s) := by
        intro q_out hno
        simp only [cprfSimRelate, Bool.false_eq_true, ite_false]
        cases hp1 : F₀.evalPolicy κ C u₁ <;> cases hp2 : F₀.evalPolicy κ C u₂
        · by_cases hneq : (u₁ != u₂) = true
          · simp [hp1, hp2, hneq, cprfEagerOracle, hno, hconS, hstChN, PMF.map, PMF.bind_bind,
              PMF.pure_bind]
          · simp [hp1, hp2, Bool.eq_false_iff.mpr hneq, cprfEagerOracle, hno, hconS, hstChN,
              PMF.map, PMF.bind_bind, PMF.pure_bind]
        · simp [hp1, cprfEagerOracle, hno, hconS, hstChN, PMF.map, PMF.bind_bind, PMF.pure_bind]
        · simp [hp2, cprfEagerOracle, hno, hconS, hstChN, PMF.map, PMF.bind_bind, PMF.pure_bind]
        · simp [cprfEagerOracle, hno, hconS, hstChN, PMF.map, PMF.bind_bind, PMF.pure_bind]
      cases op with
      | eval =>
        have hjl : cprfJointOracle F₀ κ cskCap msk₀ b (CPRFOp.eval, arg)
            ((some (C, u₁, u₂, z'), false), st) =
            PMF.pure ([], (some (C, u₁, u₂, z'), false), st) := by
          simp [cprfJointOracle, preSimHandler_eval, ProbOracleComp.runWith_pure, PMF.pure_map]
        rw [hjl, PMF.pure_bind]
        exact hnoop_rel (CPRFOp.eval, arg) fun _ _ => by simp [noHitHandler_eval, hconS, pmf_norm]
      | constrain =>
        have hjl : cprfJointOracle F₀ κ cskCap msk₀ b (CPRFOp.constrain, arg)
            ((some (C, u₁, u₂, z'), false), st) =
            PMF.pure ([], (some (C, u₁, u₂, z'), false), st) := by
          simp [cprfJointOracle, preSimHandler_constrain, ProbOracleComp.runWith_pure, PMF.pure_map]
        rw [hjl, PMF.pure_bind]
        exact hnoop_rel (CPRFOp.constrain, arg) fun _ _ => by
          simp [noHitHandler_constrain, hconS, pmf_norm]
      | challenge =>
        by_cases hcond : ((arg.length == n) && (F₀.evalPolicy κ C arg == false)) = true
        · have hlenA : (arg.length == F₀.inLen κ) = true := (Bool.and_eq_true _ _).mp hcond |>.1
          have hpolA : (F₀.evalPolicy κ C arg == false) = true :=
            (Bool.and_eq_true _ _).mp hcond |>.2
          have hpolAF : F₀.evalPolicy κ C arg = false := beq_iff_eq.mp hpolA
          by_cases hhit1 : (arg == u₁) = true
          · have hu1eq : arg = u₁ := beq_iff_eq.mp hhit1
            have hp1F : F₀.evalPolicy κ C u₁ = false := hu1eq ▸ hpolAF
            have hjl : cprfJointOracle F₀ κ cskCap msk₀ b (CPRFOp.challenge, arg)
                ((some (C, u₁, u₂, z'), false), st) =
                (BitString.uniformList m).map fun y =>
                  (y, (some (C, u₁, u₂, z'), true), st) := by
              simp [cprfJointOracle, preSimHandler_challenge, hlenA, hpolA, hhit1,
                BitString.eval_sampleList, PMF.map, Function.comp_def, m]
            rw [hjl, PMF.bind_map]
            simp only [Function.comp_def, cprfSimRelate, ite_true, PMF.pure_map,
              Bool.false_eq_true, ite_false, hp1F, Bool.not_false, Bool.true_and]
            have heag (r₁ r₂ : List Bool) :
                cprfEagerOracle F₀ κ msk₀ b (CPRFOp.challenge, arg) (some (u₁, u₂, r₁, r₂), st) =
                if !b then PMF.pure (r₁, none, { st with challenged := some [] })
                else (BitString.uniformList m).map fun y =>
                  (y, none, { st with challenged := some [] }) := by
              simp only [cprfEagerOracle, noHitHandler_challenge, hconS, hstChN, Option.isNone_none,
                hlenA, hpolA, hhit1, Bool.true_or, Bool.and_self, ite_true]
              cases b <;> simp [pmf_norm, BitString.eval_sampleList, PMF.map, m]
            by_cases hR : (!F₀.evalPolicy κ C u₂ && (u₁ != u₂)) = true
            · simp only [hR, ite_true, PMF.bind_map, Function.comp_def, heag]
              cases b <;> simp [PMF.map, PMF.bind_const, Function.comp_def, m]
            · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ite_false, PMF.bind_bind,
                PMF.bind_map, Function.comp_def, heag]
              cases b <;> simp [PMF.map, PMF.bind_const, Function.comp_def, m]
          · have hhit1F : (arg == u₁) = false := Bool.eq_false_iff.mpr hhit1
            by_cases hhit2 : (arg == u₂) = true
            · have hu2eq : arg = u₂ := beq_iff_eq.mp hhit2
              have hp2F : F₀.evalPolicy κ C u₂ = false := hu2eq ▸ hpolAF
              have hjl : cprfJointOracle F₀ κ cskCap msk₀ b (CPRFOp.challenge, arg)
                  ((some (C, u₁, u₂, z'), false), st) =
                  (BitString.uniformList m).map fun y =>
                    (y, (some (C, u₁, u₂, z'), true), st) := by
                simp [cprfJointOracle, preSimHandler_challenge, hlenA, hpolA, hhit1F, hhit2,
                  BitString.eval_sampleList, PMF.map, Function.comp_def, m]
              rw [hjl, PMF.bind_map]
              simp only [Function.comp_def, cprfSimRelate, ite_true, PMF.pure_map,
                Bool.false_eq_true, ite_false, hp2F, Bool.not_false, Bool.and_true]
              have heag (r₁ r₂ : List Bool) :
                  cprfEagerOracle F₀ κ msk₀ b (CPRFOp.challenge, arg) (some (u₁, u₂, r₁, r₂), st) =
                  if !b then PMF.pure (r₂, none, { st with challenged := some [] })
                  else (BitString.uniformList m).map fun y =>
                    (y, none, { st with challenged := some [] }) := by
                simp only [cprfEagerOracle, noHitHandler_challenge, hconS, hstChN,
                  Option.isNone_none, hlenA, hpolA, hhit1F, hhit2, Bool.false_or, Bool.true_or,
                  Bool.and_self, ite_true, Bool.false_eq_true, ite_false]
                cases b <;> simp [pmf_norm, BitString.eval_sampleList, PMF.map, m]
              by_cases hR : (!F₀.evalPolicy κ C u₁ && (u₁ != u₂)) = true
              · simp only [hR, ite_true, PMF.bind_map, Function.comp_def, heag]
                cases b
                · simp only [Bool.not_false, ite_true]
                  have hotp := BitString.uniformList_map_zipWith_xor z'
                  rw [hlz'] at hotp
                  let eNone : Option (List Bool × List Bool × List Bool × List Bool) := none
                  have hstep :
                      (BitString.uniformList m).bind (fun r₁ =>
                        PMF.pure (List.zipWith Bool.xor r₁ z', eNone,
                          { st with challenged := some [] })) =
                      ((BitString.uniformList m).map
                        (fun r₁ => List.zipWith Bool.xor r₁ z')).map
                        (fun y => (y, eNone, { st with challenged := some [] })) := by
                    simp [PMF.map, PMF.bind_bind, PMF.pure_bind]
                  rw [hstep, hotp]; simp [PMF.map, Function.comp_def, m, eNone]
                · simp [PMF.map, PMF.bind_const, Function.comp_def]
              · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ite_false, PMF.bind_bind,
                  PMF.bind_map, Function.comp_def, heag]
                cases b <;> simp [PMF.map, PMF.bind_const, Function.comp_def, m]
            · have hhit2F : (arg == u₂) = false := Bool.eq_false_iff.mpr hhit2
              by_cases hqmem : (!st.queried.contains arg) = true
              · have hq : ProbComp.eval
                    (F₀.preChallengeHandler κ msk₀ b (CPRFOp.challenge, arg) st) =
                    if !b then
                      PMF.pure (F₀.eval κ msk₀ arg, { st with challenged := some arg })
                    else
                      (BitString.uniformList m).map fun y =>
                        (y, { st with challenged := some arg }) := by
                  simp only [ConstrainedPRF.preChallengeHandler_challenge, hconS, hstChN,
                    Option.isNone_none, hlenA, hpolA, hqmem, Bool.and_self, ite_true]
                  cases b <;> simp [pmf_norm, BitString.eval_sampleList, PMF.map, m]
                have heag (r₁ r₂ : List Bool) :
                    cprfEagerOracle F₀ κ msk₀ b (CPRFOp.challenge, arg)
                      (some (u₁, u₂, r₁, r₂), st) =
                    if !b then
                      PMF.pure (F₀.eval κ msk₀ arg, none, { st with challenged := some [] })
                    else (BitString.uniformList m).map fun y =>
                      (y, none, { st with challenged := some [] }) := by
                  simp only [cprfEagerOracle, noHitHandler_challenge, hconS, hstChN,
                    Option.isNone_none, hlenA, hpolA, hhit1F, hhit2F, Bool.false_or, hqmem,
                    Bool.and_self, ite_true, Bool.false_eq_true, ite_false]
                  cases b <;> simp [pmf_norm, BitString.eval_sampleList, PMF.map, m]
                have hjl : cprfJointOracle F₀ κ cskCap msk₀ b (CPRFOp.challenge, arg)
                    ((some (C, u₁, u₂, z'), false), st) =
                    if !b then
                      PMF.pure (F₀.eval κ msk₀ arg, (some (C, u₁, u₂, z'), true),
                        { st with challenged := some arg })
                    else
                      (BitString.uniformList m).map fun y =>
                        (y, (some (C, u₁, u₂, z'), true), { st with challenged := some arg }) := by
                  simp only [cprfJointOracle, preSimHandler_challenge, Bool.not_false,
                    hlenA, hpolA, Bool.and_self, ite_true, hhit1F, hhit2F, Bool.false_or,
                    Bool.false_eq_true, ite_false, runWith_bind_cprfC, runWith_query_take_cprfC,
                    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map,
                    Function.comp_def, hq]
                  cases b
                  · have hyl := F₀.eval_length κ msk₀ arg (beq_iff_eq.mp hlenA)
                    have hne : (F₀.eval κ msk₀ arg).isEmpty = false := by
                      cases h : F₀.eval κ msk₀ arg with
                      | nil => simp [h] at hyl; omega
                      | cons _ _ => rfl
                    simp [List.take_of_length_le hyl.le, hne]
                  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, PMF.map,
                      PMF.bind_bind]
                    refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
                    have hyl := BitString.length_of_mem_support_uniformList hy
                    have hne : y.isEmpty = false := by
                      cases y with | nil => simp at hyl; omega | cons _ _ => rfl
                    simp [m, List.take_of_length_le hyl.le, hne]
                rw [hjl]
                have hrhs_eq : (cprfSimRelate F₀ κ ((some (C, u₁, u₂, z'), false), st)).bind
                    (fun s => cprfEagerOracle F₀ κ msk₀ b (CPRFOp.challenge, arg) s) =
                    if !b then
                      PMF.pure (F₀.eval κ msk₀ arg, none, { st with challenged := some [] })
                    else (BitString.uniformList m).map fun y =>
                      (y, none, { st with challenged := some [] }) := by
                  simp only [cprfSimRelate, Bool.false_eq_true, ite_false]
                  by_cases hR :
                      (!F₀.evalPolicy κ C u₁ && !F₀.evalPolicy κ C u₂ && (u₁ != u₂)) = true
                  · simp only [hR, ite_true, PMF.bind_map, Function.comp_def, heag, PMF.bind_const]
                  · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ite_false,
                      PMF.bind_bind, PMF.bind_map, Function.comp_def, heag, PMF.bind_const]
                rw [hrhs_eq]
                cases b <;> simp [cprfSimRelate, PMF.map, PMF.bind_bind, PMF.pure_bind,
                  Function.comp_def]
              · have hqmemF : (!st.queried.contains arg) = false := Bool.eq_false_iff.mpr hqmem
                have hqIn : arg ∈ st.queried := by simpa using hqmemF
                have hhit1N : arg ≠ u₁ := by simpa using hhit1F
                have hhit2N : arg ≠ u₂ := by simpa using hhit2F
                have hq : ProbComp.eval
                    (F₀.preChallengeHandler κ msk₀ b (CPRFOp.challenge, arg) st) =
                    PMF.pure ([], st) := by
                  simp [ConstrainedPRF.preChallengeHandler_challenge, hconS, hstChN, hlenA, hpolA,
                    hqIn, pmf_norm]
                have hjl : cprfJointOracle F₀ κ cskCap msk₀ b (CPRFOp.challenge, arg)
                    ((some (C, u₁, u₂, z'), false), st) =
                    PMF.pure ([], (some (C, u₁, u₂, z'), false), st) := by
                  simp [cprfJointOracle, preSimHandler_challenge, hlenA, hpolA, hhit1F, hhit2F, hq]
                rw [hjl, PMF.pure_bind]
                exact hnoop_rel (CPRFOp.challenge, arg) fun _ _ => by
                  simp [noHitHandler_challenge, hconS, hstChN, hhit1N, hhit2N, hqIn, pmf_norm]
        · have hcond_prop : ¬(arg.length = F₀.inLen κ ∧ F₀.evalPolicy κ C arg = false) := by
            simpa [n] using hcond
          have hjl : cprfJointOracle F₀ κ cskCap msk₀ b (CPRFOp.challenge, arg)
              ((some (C, u₁, u₂, z'), false), st) =
              PMF.pure ([], (some (C, u₁, u₂, z'), false), st) := by
            simp [cprfJointOracle, preSimHandler_challenge, hcond_prop]
          rw [hjl, PMF.pure_bind]
          exact hnoop_rel (CPRFOp.challenge, arg) fun _ _ => by
            have hcond_not :
                ¬(((st.challenged = none ∧ arg.length = F₀.inLen κ) ∧
                  ((arg = u₁ ∨ arg = u₂) ∨ arg ∉ st.queried)) ∧
                  F₀.evalPolicy κ C arg = false) := fun h => hcond_prop ⟨h.1.1.2, h.2⟩
            simp [noHitHandler_challenge, hconS, hcond_not, pmf_norm]

/-- Exact simulation equivalence: `F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ` has the
exact same distribution as `noHitGame` (for both `b = false` and `b = true`). -/
private lemma eval_cprfPreSimAdv_eq_noHit (F₀ : ConstrainedPRF)
    (hOut : ∀ κ, 1 ≤ F₀.outLen κ)
    (cskCap : ℕ → List Bool → ℕ)
    (hcsk_le : ∀ κ, ∀ msk₀ ∈ (ProbComp.eval (F₀.gen κ)).support,
      ∀ C, ∀ csk₀ ∈ (ProbComp.eval (F₀.constrain κ msk₀ C)).support, csk₀.length ≤ cskCap κ C)
    (adv : ℕ → List Bool → WordOracleComp CPRFOp Bool) (b : Bool) (κ : ℕ) :
    ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ) =
      (F₀.gen κ).eval.bind fun msk₀ =>
        (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
          (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
            (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
              (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                  (adv κ []) CPRFState.init).map Prod.fst := by
  simp only [ConstrainedPRF.eval_preChallengeGame, eval_run_interpret_probComp,
    runWith_cprfPreSimAdv]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk₀ hmsk₀ => ?_
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (oracle := cprfJointOracle F₀ κ cskCap msk₀ b)
    (oracle' := cprfEagerOracle F₀ κ msk₀ b)
    (relate := cprfSimRelate F₀ κ)
    (invariant := cprfSimInv F₀ κ)
    (preserve := cprfJoint_preserves_inv F₀ κ (hOut κ) cskCap msk₀ b)
    (step := fun q p hp => cprfJoint_sim_step F₀ κ (hOut κ) cskCap msk₀ (hcsk_le κ msk₀ hmsk₀) b q
      p hp)
    (program := adv κ []) (s := ((none, false), CPRFState.init))
    (hs := ⟨by simp, rfl, rfl⟩)
  have hproj := congrArg (PMF.map Prod.fst) hsim
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hproj
  have hmc : ∀ a : Bool × (PreSimState × CPRFState),
      PMF.map (fun _ => a.1) (cprfSimRelate F₀ κ a.2) = PMF.pure a.1 := fun a => by
    rw [PMF.map, Function.comp_def, PMF.bind_const]
  simp only [hmc] at hproj
  conv_rhs at hproj =>
    simp only [cprfSimRelate, Bool.false_eq_true, ite_false, PMF.bind_map, PMF.bind_bind,
      Function.comp_def]
  change PMF.map Prod.fst (ProbOracleComp.runWith (cprfJointOracle F₀ κ cskCap msk₀ b) (adv κ [])
    ((none, false), CPRFState.init)) = _
  rw [PMF.map]
  simpa [Function.comp_def] using hproj.trans (by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun u₁ _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun u₂ _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r₁ _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r₂ _ => ?_
    exact cprfEager_eq_noHit F₀ κ msk₀ b (adv κ []) u₁ u₂ r₁ r₂)

theorem cprfCounterexample_isPreChallengeSecure (F₀ : ConstrainedPRF)
    (hPre : F₀.IsPreChallengeSecure) (hIn : ∀ κ, κ + 2 ≤ F₀.inLen κ)
    (hOut : ∀ κ, 1 ≤ F₀.outLen κ) :
    (cprfCounterexample F₀).IsPreChallengeSecure := by
  intro adv hadv
  obtain ⟨cm, dm, hmskLen⟩ := F₀.gen_ppt.length_le
  obtain ⟨cc, dc, hcskLen⟩ := F₀.constrain_ppt.length_le
  obtain ⟨cq, dq, hqBounds⟩ := hadv.query_bounds
  let mskBound (κ : ℕ) : ℕ := cm * (κ + 1) ^ dm
  let cskCap (κ : ℕ) (C : List Bool) : ℕ :=
    cc * (2 * κ + 1 + (2 * mskBound κ + 1 + C.length) + 1) ^ dc
  have hcap_pt : ComputableInPolyTime (fun p : ℕ × List Bool => cskCap p.1 p.2)
      (encPair encUnary encBits) encUnary := by
    have hκ : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encPair encUnary encBits) encUnary := by polytime
    have hClen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
        (encPair encUnary encBits) encUnary :=
      (ComputableInPolyTime.length_list encBool).comp
        ((bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.snd encUnary encBits))
    dsimp only [cskCap, mskBound]; polytime
  have hcsk_le : ∀ κ, ∀ msk₀ ∈ (ProbComp.eval (F₀.gen κ)).support,
      ∀ C, ∀ csk₀ ∈ (ProbComp.eval (F₀.constrain κ msk₀ C)).support, csk₀.length ≤ cskCap κ C := by
    intro κ msk₀ hmsk₀ C csk₀ hcsk₀
    have h1 : msk₀.length ≤ mskBound κ := by
      simpa [mskBound, encUnary_apply, List.length_replicate, encBits_apply] using
        hmskLen κ msk₀ hmsk₀
    have h2 : csk₀.length ≤
        cc * ((encPair encUnary (encPair encBits encBits) (κ, msk₀, C)).length + 1) ^ dc := by
      simpa [encBits_apply] using hcskLen (κ, msk₀, C) csk₀ hcsk₀
    have h3 : (encPair encUnary (encPair encBits encBits) (κ, msk₀, C)).length + 1 ≤
        2 * κ + 1 + (2 * mskBound κ + 1 + C.length) + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]; omega
    exact h2.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h3 dc))
  let Q (κ : ℕ) : ℕ := cq * (κ + 2) ^ dq
  have hQ_poly : PolynomiallyBounded Q := by
    rw [polynomiallyBounded_iff_le]
    exact ⟨cq * 2 ^ dq, dq, fun κ => by
      dsimp only [Q]
      have hle : κ + 2 ≤ 2 * (κ + 1) := by omega
      calc
        cq * (κ + 2) ^ dq ≤ cq * (2 * (κ + 1)) ^ dq :=
          Nat.mul_le_mul_left cq (Nat.pow_le_pow_left hle dq)
        _ = cq * 2 ^ dq * (κ + 1) ^ dq := by rw [mul_pow]; ring⟩
  have hQb : ∀ κ, (adv κ []).IsQueryBounded (Q κ) := fun κ => by
    simpa [Q] using (hqBounds κ []).1
  have hpre_neg := hPre (cprfPreSimAdv F₀ cskCap adv)
    (isOraclePPT_cprfPreSimAdv F₀ cskCap hcap_pt hadv)
  have herr_neg : Negligible (fun κ => ((4 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ)) := by
    have h4Q : PolynomiallyBounded (fun κ => 4 * Q κ) := by
      rw [polynomiallyBounded_iff_le] at hQ_poly ⊢
      obtain ⟨c, d, h⟩ := hQ_poly
      exact ⟨4 * c, d, fun κ => by have := h κ; nlinarith⟩
    exact (negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)).polynomiallyBounded_mul h4Q
  have hclose (b : Bool) (κ : ℕ) :
      Game.advantage
        (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ))
        (ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ)) ≤
      ((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) := by
    have hside (dir : Bool) :
        (if dir then ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ) true
          else ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ) true) ≤
        (if dir then ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ) true
          else ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ) true) +
          (((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) : ℝ≥0∞) := by
      rw [eval_cprfPreSimAdv_eq_noHit F₀ hOut cskCap hcsk_le adv b κ]
      have hgen := cprfCounterexample_gen_eq F₀ κ
      have hreal : ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ) =
          (F₀.gen κ).eval.bind fun msk₀ =>
            (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
              (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
                (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
                  (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                    (ProbOracleComp.runWith
                      (fun q s => ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                        (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
                      (adv κ []) CPRFState.init).map Prod.fst := by
        simp only [ConstrainedPRF.eval_preChallengeGame, eval_run_interpret_probComp, hgen,
          PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [hreal]
      have hbind_swap (F : List Bool → List Bool → List Bool → List Bool → List Bool → PMF Bool) :
          ((F₀.gen κ).eval.bind fun msk₀ =>
            (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
              (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
                (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
                  (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                    F msk₀ u₁ u₂ r₁ r₂) true =
          ∑' msk₀, (F₀.gen κ).eval msk₀ *
            ∑' r₁, BitString.uniformList (F₀.outLen κ) r₁ *
              ∑' r₂, BitString.uniformList (F₀.outLen κ) r₂ *
                ∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                  ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ * F msk₀ u₁ u₂ r₁ r₂ true := by
        simp only [PMF.bind_apply]
        congr 1; ext msk₀; congr 1
        let G (u₁ u₂ r₁ r₂ : List Bool) : ℝ≥0∞ :=
          BitString.uniformList (F₀.inLen κ) u₁ *
            (BitString.uniformList (F₀.inLen κ) u₂ *
              (BitString.uniformList (F₀.outLen κ) r₁ *
                (BitString.uniformList (F₀.outLen κ) r₂ * F msk₀ u₁ u₂ r₁ r₂ true)))
        have h1 : ∀ u₁ u₂,
            (∑' r₁, BitString.uniformList (F₀.outLen κ) r₁ *
              ∑' r₂, BitString.uniformList (F₀.outLen κ) r₂ * F msk₀ u₁ u₂ r₁ r₂ true) =
            ∑' r₁, ∑' r₂, BitString.uniformList (F₀.outLen κ) r₁ *
              (BitString.uniformList (F₀.outLen κ) r₂ * F msk₀ u₁ u₂ r₁ r₂ true) :=
          fun u₁ u₂ => by congr 1; ext r₁; rw [← ENNReal.tsum_mul_left]
        calc
          _ = ∑' u₁, ∑' u₂, ∑' r₁, ∑' r₂, G u₁ u₂ r₁ r₂ := by
              congr 1; ext u₁; rw [← ENNReal.tsum_mul_left]; congr 1; ext u₂
              rw [h1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
              congr 1; ext r₁; rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          _ = ∑' u₁, ∑' r₁, ∑' u₂, ∑' r₂, G u₁ u₂ r₁ r₂ := by
              congr 1; ext u₁; exact tsum_comm
          _ = ∑' r₁, ∑' u₁, ∑' u₂, ∑' r₂, G u₁ u₂ r₁ r₂ := tsum_comm
          _ = ∑' r₁, ∑' u₁, ∑' r₂, ∑' u₂, G u₁ u₂ r₁ r₂ := by
              congr 1; ext r₁; congr 1; ext u₁; exact tsum_comm
          _ = ∑' r₁, ∑' r₂, ∑' u₁, ∑' u₂, G u₁ u₂ r₁ r₂ := by
              congr 1; ext r₁; exact tsum_comm
          _ = _ := by
              congr 1; ext r₁; rw [← ENNReal.tsum_mul_left]; congr 1; ext r₂
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]; congr 1; ext u₁
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
              congr 1; ext u₂; dsimp only [G]; ring
      have hpow_le : (2 * Q κ : ℝ≥0∞) / 2 ^ F₀.inLen κ ≤
          (((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) : ℝ≥0∞) := by
        have h2le : (2 ^ κ : ℝ≥0∞) ≤ 2 ^ F₀.inLen κ := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (by have := hIn κ; omega)
        calc
          (2 * Q κ : ℝ≥0∞) / 2 ^ F₀.inLen κ ≤ (2 * Q κ : ℝ≥0∞) / 2 ^ κ :=
            ENNReal.div_le_div_left h2le _
          _ = (((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) : ℝ≥0∞) := by
            rw [ENNReal.coe_natCast, show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ by norm_num,
              div_eq_mul_inv, ENNReal.inv_pow]; push_cast; rfl
      have hwrap (d : Bool) :
          (if d then
            ((F₀.gen κ).eval.bind fun msk₀ =>
              (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
                (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
                  (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
                    (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                      (ProbOracleComp.runWith
                        (fun q s => ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                          (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
                        (adv κ []) CPRFState.init).map Prod.fst) true
          else
            ((F₀.gen κ).eval.bind fun msk₀ =>
              (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
                (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
                  (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
                    (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                      (ProbOracleComp.runWith
                        (fun q s => ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                        (adv κ []) CPRFState.init).map Prod.fst) true) =
          ∑' msk₀, (F₀.gen κ).eval msk₀ *
            ∑' r₁, BitString.uniformList (F₀.outLen κ) r₁ *
              ∑' r₂, BitString.uniformList (F₀.outLen κ) r₂ *
                ∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                  ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                    if u₁ ∉ CPRFState.init.queried ∧ u₂ ∉ CPRFState.init.queried then
                      ((ProbOracleComp.runWith
                        (fun q s => ProbComp.eval (if d then
                          ((cprfCounterexample F₀).preChallengeHandler κ
                            (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                        else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                        (adv κ []) CPRFState.init).map Prod.fst) true
                    else 0 := by
        cases d <;> simp only [ite_true, Bool.false_eq_true, ite_false, CPRFState.init_queried,
          List.not_mem_nil, not_false_eq_true, and_self, hbind_swap]
      have hflip_rhs :
          (if dir then
            ((F₀.gen κ).eval.bind fun msk₀ =>
              (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
                (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
                  (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
                    (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                      (ProbOracleComp.runWith
                        (fun q s => ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                        (adv κ []) CPRFState.init).map Prod.fst) true
          else
            ((F₀.gen κ).eval.bind fun msk₀ =>
              (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
                (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
                  (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
                    (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                      (ProbOracleComp.runWith
                        (fun q s => ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                          (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
                        (adv κ []) CPRFState.init).map Prod.fst) true) =
          (if !dir then
            ((F₀.gen κ).eval.bind fun msk₀ =>
              (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
                (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
                  (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
                    (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                      (ProbOracleComp.runWith
                        (fun q s => ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                          (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
                        (adv κ []) CPRFState.init).map Prod.fst) true
          else
            ((F₀.gen κ).eval.bind fun msk₀ =>
              (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
                (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
                  (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
                    (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                      (ProbOracleComp.runWith
                        (fun q s => ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                        (adv κ []) CPRFState.init).map Prod.fst) true) := by
        cases dir <;> rfl
      rw [hwrap dir, hflip_rhs, hwrap (!dir)]
      calc
        _ ≤ ∑' msk₀, (F₀.gen κ).eval msk₀ *
              ∑' r₁, BitString.uniformList (F₀.outLen κ) r₁ *
                ∑' r₂, BitString.uniformList (F₀.outLen κ) r₂ *
                  ((∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                    ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                      if u₁ ∉ CPRFState.init.queried ∧ u₂ ∉ CPRFState.init.queried then
                        ((ProbOracleComp.runWith
                          (fun q s => ProbComp.eval (if !dir then
                            ((cprfCounterexample F₀).preChallengeHandler κ
                              (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                          else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                          (adv κ []) CPRFState.init).map Prod.fst) true
                      else 0) + (2 * Q κ : ℝ≥0∞) / 2 ^ F₀.inLen κ) := by
          refine tsum_le_tsum fun msk₀ => mul_le_mul_right (tsum_le_tsum fun r₁ => ?_) _
          by_cases hr1 : r₁ ∈ (BitString.uniformList (F₀.outLen κ)).support
          · refine mul_le_mul_right (tsum_le_tsum fun r₂ => ?_) _
            by_cases hr2 : r₂ ∈ (BitString.uniformList (F₀.outLen κ)).support
            · refine mul_le_mul_right ?_ _
              have hb := preChallenge_noHit_one_sided F₀ κ (msk₀ := msk₀)
                (BitString.length_of_mem_support_uniformList hr1)
                (BitString.length_of_mem_support_uniformList hr2) b dir (adv κ []) (Q κ) (hQb κ)
                CPRFState.init rfl
              cases dir <;> simpa using hb
            · rw [PMF.mem_support_iff, not_not] at hr2; simp [hr2]
          · rw [PMF.mem_support_iff, not_not] at hr1; simp [hr1]
        _ = (∑' msk₀, (F₀.gen κ).eval msk₀ *
              ∑' r₁, BitString.uniformList (F₀.outLen κ) r₁ *
                ∑' r₂, BitString.uniformList (F₀.outLen κ) r₂ *
                  ∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                    ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                      if u₁ ∉ CPRFState.init.queried ∧ u₂ ∉ CPRFState.init.queried then
                        ((ProbOracleComp.runWith
                          (fun q s => ProbComp.eval (if !dir then
                            ((cprfCounterexample F₀).preChallengeHandler κ
                              (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                          else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                          (adv κ []) CPRFState.init).map Prod.fst) true
                      else 0) + (2 * Q κ : ℝ≥0∞) / 2 ^ F₀.inLen κ := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ _ := add_le_add le_rfl hpow_le
    have h1 : Game.succProbability
        (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ)) ≤
        Game.succProbability
          (ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ)) +
          ((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
        Game.coe_succProbability_ennreal]
      simpa [ENNReal.inv_pow] using hside true
    have h2 : Game.succProbability
        (ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ)) ≤
        Game.succProbability
          (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ)) +
          ((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
        Game.coe_succProbability_ennreal]
      simpa [ENNReal.inv_pow] using hside false
    have hcoe := Game.coe_advantage
      (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ))
      (ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ))
    have h1R : (Game.succProbability
        (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ)) : ℝ) ≤
        Game.succProbability
          (ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ)) +
          (((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) : ℝ≥0) := by exact_mod_cast h1
    have h2R : (Game.succProbability
        (ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ)) : ℝ) ≤
        Game.succProbability (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ)) +
          (((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) : ℝ≥0) := by exact_mod_cast h2
    have hadvR : (Game.advantage
        (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame b adv κ))
        (ProbComp.eval (F₀.preChallengeGame b (cprfPreSimAdv F₀ cskCap adv) κ)) : ℝ) ≤
        (((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) : ℝ≥0) := by
      rw [hcoe, abs_le]; constructor <;> linarith
    exact_mod_cast hadvR
  refine negligible_of_le (hpre_neg.add herr_neg) fun κ => ?_
  have htri1 := Game.advantage_triangle
    (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame false adv κ))
    (ProbComp.eval (F₀.preChallengeGame false (cprfPreSimAdv F₀ cskCap adv) κ))
    (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame true adv κ))
  have htri2 := Game.advantage_triangle
    (ProbComp.eval (F₀.preChallengeGame false (cprfPreSimAdv F₀ cskCap adv) κ))
    (ProbComp.eval (F₀.preChallengeGame true (cprfPreSimAdv F₀ cskCap adv) κ))
    (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame true adv κ))
  have hsym : Game.advantage
      (ProbComp.eval (F₀.preChallengeGame true (cprfPreSimAdv F₀ cskCap adv) κ))
      (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame true adv κ)) =
      Game.advantage
        (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame true adv κ))
        (ProbComp.eval (F₀.preChallengeGame true (cprfPreSimAdv F₀ cskCap adv) κ)) := by
    rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_advantage, abs_sub_comm]
  have hcF := hclose false κ
  have hcT := hclose true κ
  have hsum : ((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) +
      ((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) =
      ((4 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) := by
    push_cast; ring
  have hbound : Game.advantage
      (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame false adv κ))
      (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame true adv κ)) ≤
      Game.advantage
        (ProbComp.eval (F₀.preChallengeGame false (cprfPreSimAdv F₀ cskCap adv) κ))
        (ProbComp.eval (F₀.preChallengeGame true (cprfPreSimAdv F₀ cskCap adv) κ)) +
      (((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) +
        ((2 * Q κ : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ)) := by
    calc
      _ ≤ _ := htri1
      _ ≤ _ := add_le_add le_rfl htri2
      _ = Game.advantage
            (ProbComp.eval (F₀.preChallengeGame false (cprfPreSimAdv F₀ cskCap adv) κ))
            (ProbComp.eval (F₀.preChallengeGame true (cprfPreSimAdv F₀ cskCap adv) κ)) +
          (Game.advantage
            (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame false adv κ))
            (ProbComp.eval (F₀.preChallengeGame false (cprfPreSimAdv F₀ cskCap adv) κ)) +
           Game.advantage
            (ProbComp.eval ((cprfCounterexample F₀).preChallengeGame true adv κ))
            (ProbComp.eval (F₀.preChallengeGame true (cprfPreSimAdv F₀ cskCap adv) κ))) := by
        rw [hsym]; ring
      _ ≤ _ := add_le_add le_rfl (add_le_add hcF hcT)
  rwa [hsum] at hbound

/-- **Separation theorem for `CPRFdef` (`main.tex:759–768`)**: any correct, pre-challenge-secure
constrained PRF with input length `≥ κ + 2`, output length `≥ 1`, and a polynomial-time valid
all-false policy family transforms into a correct, pre-challenge-secure constrained PRF that fails
adaptive security (`IsAdaptiveSecure`). -/
theorem cprf_preChallenge_not_adaptive (F₀ : ConstrainedPRF)
    (hCorr : F₀.IsCorrect) (hPre : F₀.IsPreChallengeSecure)
    (hIn : ∀ κ, κ + 2 ≤ F₀.inLen κ) (hOut : ∀ κ, 1 ≤ F₀.outLen κ)
    {f₀ : ℕ → List Bool} (hf₀_pt : ComputableInPolyTime f₀ encUnary encBits)
    (hf₀_valid : ∀ κ, F₀.validPolicy κ (f₀ κ) = true)
    (hf₀_false : ∀ κ x, F₀.evalPolicy κ (f₀ κ) x = false) :
    ∃ F' : ConstrainedPRF, F'.IsCorrect ∧ F'.IsPreChallengeSecure ∧ ¬ F'.IsAdaptiveSecure :=
  ⟨cprfCounterexample F₀,
    cprfCounterexample_isCorrect F₀ hCorr,
    cprfCounterexample_isPreChallengeSecure F₀ hPre hIn hOut,
    cprfCounterexample_not_isAdaptiveSecure F₀ hIn hOut hf₀_pt hf₀_valid hf₀_false⟩

end Papers.arxiv_2608_03174
