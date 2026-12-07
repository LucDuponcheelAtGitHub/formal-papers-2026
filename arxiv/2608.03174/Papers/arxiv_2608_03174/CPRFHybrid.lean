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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.UniformNat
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
# Multi-Challenge Hybrid Security for Adaptively Secure Constrained PRFs

Derives standard multi-challenge constrained PRF indistinguishability from single-challenge
Boneh–Waters adaptive CPRF security (`ConstrainedPRF.IsAdaptiveSecure`).

Given a valid polynomial-time policy family `f` and an oracle-PPT distinguisher `D` receiving
`(κ, dk_f)` and making adaptive queries `x` to a `Unit` word oracle, the real experiment answering
every valid-length `x` with `F.eval κ msk x` is computationally indistinguishable from the ideal
experiment answering authorized `x` (`f(x) = 1`) with `F.eval κ msk x` and lazily caching fresh
uniform outputs `y ← {0, 1}^{outLen κ}` for distinct unauthorized `x` (`f(x) = 0`).

This reusable multi-challenge hybrid lemma powers Hop 1 (`Env → Env₁`) of Lemma 17
(`Undetectability.lean`) and the `Env → Env₃` transfer inside Lemma 16 (`AdaptiveRobustness.lean`).

## Main definitions

* `Papers.arxiv_2608_03174.assocLookup`: association-list lookup for lazy oracle caches.
* `Papers.arxiv_2608_03174.cprfMultiRealHandler`, `cprfMultiIdealHandler`: real and lazy-ideal
  multi-challenge CPRF oracle handlers.
* `Papers.arxiv_2608_03174.cprfMultiRealGame`, `cprfMultiIdealGame`: corresponding games.

## Main results

* `Papers.arxiv_2608_03174.computableInPolyTime_assocLookup`: polynomial-time certificate for
  `assocLookup`.
* `Papers.arxiv_2608_03174.eval_run_interpret_sample`: running a closed `ProbComp` lifted via
  `ProbOracleComp.sample` leaves any stateful oracle handler's state untouched.
* `Papers.arxiv_2608_03174.cprfMultiChallenge_indistinguishable`: adaptive single-challenge CPRF
  security implies multi-challenge lazy-random indistinguishability on unauthorized inputs.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Reusable Association-List Lookup and Oracle-Sampling Helpers -/

/-- Association-list lookup returning the value of the first entry with key `key`. -/
@[expose] def assocLookup {α β : Type} [BEq α] (tbl : List (α × β)) (key : α) : Option β :=
  (tbl.find? fun p => key == p.1).map Prod.snd

@[simp] theorem assocLookup_nil {α β : Type} [BEq α] (key : α) :
    assocLookup ([] : List (α × β)) key = none := rfl

theorem assocLookup_cons {α β : Type} [BEq α] (k : α) (v : β) (rest : List (α × β)) (key : α) :
    assocLookup ((k, v) :: rest) key =
      if key == k then some v else assocLookup rest key := by
  unfold assocLookup
  cases h : (key == k) <;> simp [List.find?, h]

theorem assocLookup_eq_none_iff {α β : Type} [BEq α] [LawfulBEq α]
    (tbl : List (α × β)) (key : α) :
    assocLookup tbl key = none ↔ ∀ p ∈ tbl, p.1 ≠ key := by
  simp only [assocLookup, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  constructor
  · intro h p hp heq
    exact h p hp heq.symm
  · intro h p hp heq
    exact h p hp heq.symm

theorem assocLookup_eq_some_mem {α β : Type} [BEq α] [LawfulBEq α]
    {tbl : List (α × β)} {key : α} {v : β} (h : assocLookup tbl key = some v) :
    (key, v) ∈ tbl := by
  simp only [assocLookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨k, w⟩, hfind, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [beq_iff_eq] at hpred
  exact hpred ▸ hmem

theorem computableInPolyTime_assocLookup {γ α β : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {tbl : γ → List (α × β)} {key : γ → α}
    (htbl : ComputableInPolyTime tbl encIn (encList (encPair encA encB)))
    (hkey : ComputableInPolyTime key encIn encA) :
    ComputableInPolyTime (fun x => assocLookup (tbl x) (key x)) encIn (encOption encB) := by
  classical
  have hfind : ComputableInPolyTime
      (fun x => (tbl x).find? fun p => key x == p.1) encIn (encOption (encPair encA encB)) := by
    have hpred : ComputableInPolyTime
        (fun q : γ × α × β => key q.1 == q.2.1) (encPair encIn (encPair encA encB)) encBool := by
      have h1 : ComputableInPolyTime (fun q : γ × α × β => key q.1)
          (encPair encIn (encPair encA encB)) encA :=
        hkey.comp (ComputableInPolyTime.fst encIn (encPair encA encB))
      have h2 : ComputableInPolyTime (fun q : γ × α × β => q.2.1)
          (encPair encIn (encPair encA encB)) encA := by polytime
      have heq : ComputableInPolyTime (fun q : γ × α × β => decide (key q.1 = q.2.1))
          (encPair encIn (encPair encA encB)) encBool :=
        ComputableInPolyTime.decide_eq' h1 h2
      convert heq using 1
      funext q
      exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq])
    exact ComputableInPolyTime.findWithInput htbl hpred
  have hmap : ComputableInPolyTime
      (fun x => ((tbl x).find? fun p => key x == p.1).map Prod.snd) encIn (encOption encB) := by
    refine ComputableInPolyTime.optionMapWithInput hfind ?_
    exact (ComputableInPolyTime.snd encA encB).comp
      (ComputableInPolyTime.snd encIn (encPair encA encB))
  exact hmap

/-- Evaluating a closed `ProbComp` lifted via `ProbOracleComp.sample` inside a stateful oracle
interpreter leaves the oracle state untouched. -/
theorem eval_run_interpret_sample {Op State α : Type}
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

/-- Interpreting a `ProbComp`-valued stateful handler evaluates via `ProbOracleComp.runWith`. -/
theorem eval_run_interpret_probComp {Op State α : Type}
    (handler : Op × List Bool → StateT State ProbComp (List Bool))
    (prog : WordOracleComp Op α) (st : State) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) handler) prog).run st) =
    ProbOracleComp.runWith (fun q s => ProbComp.eval ((handler q).run s)) prog st := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  induction prog using OracleComp.induction generalizing st with
  | pure a => simp [OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
  | query_bind q cont ih =>
    change ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) handler)
        (OracleComp.query q >>= cont)).run st) =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
          (fun q s => ProbComp.eval ((handler q).run s)))
        (OracleComp.query q >>= cont)).run st
    cases q with
    | inl n =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_unifFin, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
        PMF.pure_bind]
      change (ProbComp.unifOracle n).bind _ = (ProbComp.unifOracle n).bind _
      refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
      exact ih a st
    | inr req =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, ProbComp.eval_bind, PMF.monad_bind_eq_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ _ => ?_
      exact ih a s'

/-! ### Multi-Challenge CPRF Real, Ideal, and Hybrid Games -/

/-- Real multi-challenge CPRF oracle handler: answers valid-length queries `x` with
`F.eval κ msk x` and malformed queries with `[]`. -/
@[expose] noncomputable def cprfMultiRealHandler (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool)
    (req : Unit × List Bool) : StateT Unit ProbComp (List Bool) := fun _ =>
  if req.2.length = F.inLen κ then
    pure (F.eval κ msk req.2, ())
  else
    pure ([], ())

theorem eval_cprfMultiRealHandler (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool)
    (req : Unit × List Bool) (u : Unit) :
    ProbComp.eval (cprfMultiRealHandler F κ msk req u) =
      if req.2.length = F.inLen κ then PMF.pure (F.eval κ msk req.2, ())
      else PMF.pure ([], ()) := by
  change ProbComp.eval (if req.2.length = F.inLen κ then
    pure (F.eval κ msk req.2, ()) else pure ([], ())) = _
  split_ifs <;> simp [pmf_norm]

/-- Ideal multi-challenge CPRF oracle handler: answers authorized valid-length queries with
`F.eval κ msk x`, and lazily caches fresh uniform `y ← {0,1}^{outLen κ}` for each distinct
unauthorized valid-length query `x`. -/
@[expose] noncomputable def cprfMultiIdealHandler (F : ConstrainedPRF) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) := fun cache =>
  let x := req.2
  if x.length = F.inLen κ then
    if F.evalPolicy κ f x = true then
      pure (F.eval κ msk x, cache)
    else
      match assocLookup cache x with
      | some y => pure (y, cache)
      | none => do
        let y ← BitString.sampleList (F.outLen κ)
        return (y, (x, y) :: cache)
  else
    pure ([], cache)

theorem eval_cprfMultiIdealHandler (F : ConstrainedPRF) (κ : ℕ) (msk f : List Bool)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp.eval (cprfMultiIdealHandler F κ msk f req cache) =
      if req.2.length = F.inLen κ then
        if F.evalPolicy κ f req.2 = true then PMF.pure (F.eval κ msk req.2, cache)
        else
          match assocLookup cache req.2 with
          | some y => PMF.pure (y, cache)
          | none =>
            (BitString.uniformList (F.outLen κ)).map fun y => (y, (req.2, y) :: cache)
      else PMF.pure ([], cache) := by
  unfold cprfMultiIdealHandler
  by_cases hlen : req.2.length = F.inLen κ
  · by_cases hpol : F.evalPolicy κ f req.2 = true
    · simp [hlen, hpol, pmf_norm]
    · simp only [hlen, hpol, ite_true]
      cases assocLookup cache req.2 <;>
        simp [pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def]
  · simp [hlen, pmf_norm]

/-- Real multi-challenge CPRF experiment. -/
@[expose] noncomputable def cprfMultiRealGame (F : ConstrainedPRF) (f : ℕ → List Bool)
    (D : OracleDistinguisher) (κ : ℕ) : ProbComp Bool := do
  let msk ← F.gen κ
  let dk ← F.constrain κ msk (f κ)
  let (b, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (cprfMultiRealHandler F κ msk)) (D κ dk)).run ()
  return b

theorem eval_cprfMultiRealGame (F : ConstrainedPRF) (f : ℕ → List Bool)
    (D : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (cprfMultiRealGame F f D κ) =
      (ProbComp.eval (F.gen κ)).bind fun msk =>
        (ProbComp.eval (F.constrain κ msk (f κ))).bind fun dk =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (cprfMultiRealHandler F κ msk)) (D κ dk)).run ())).map Prod.fst := by
  simp [cprfMultiRealGame, pmf_norm, PMF.map, Function.comp_def]

/-- Ideal multi-challenge CPRF experiment (lazy uniform answers on distinct unauthorized `x`). -/
@[expose] noncomputable def cprfMultiIdealGame (F : ConstrainedPRF) (f : ℕ → List Bool)
    (D : OracleDistinguisher) (κ : ℕ) : ProbComp Bool := do
  let msk ← F.gen κ
  let dk ← F.constrain κ msk (f κ)
  let (b, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (cprfMultiIdealHandler F κ msk (f κ))) (D κ dk)).run []
  return b

theorem eval_cprfMultiIdealGame (F : ConstrainedPRF) (f : ℕ → List Bool)
    (D : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (cprfMultiIdealGame F f D κ) =
      (ProbComp.eval (F.gen κ)).bind fun msk =>
        (ProbComp.eval (F.constrain κ msk (f κ))).bind fun dk =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (cprfMultiIdealHandler F κ msk (f κ))) (D κ dk)).run [])).map Prod.fst := by
  simp [cprfMultiIdealGame, pmf_norm, PMF.map, Function.comp_def]

section HybridProof

/-- Hybrid handler `H_split`: the first `split` distinct unauthorized valid-length queries receive
fresh uniform strings; all subsequent distinct unauthorized queries receive `F.eval κ msk x`. -/
private noncomputable def cprfMultiHybridHandler (F : ConstrainedPRF) (κ : ℕ)
    (msk f : List Bool) (split : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) := fun cache =>
  let x := req.2
  if x.length = F.inLen κ then
    if F.evalPolicy κ f x = true then
      pure (F.eval κ msk x, cache)
    else
      match assocLookup cache x with
      | some y => pure (y, cache)
      | none =>
        if cache.length < split then do
          let y ← BitString.sampleList (F.outLen κ)
          return (y, (x, y) :: cache)
        else
          let y := F.eval κ msk x
          pure (y, (x, y) :: cache)
  else
    pure ([], cache)

private noncomputable def cprfMultiHybridGame (F : ConstrainedPRF) (f : ℕ → List Bool)
    (D : OracleDistinguisher) (κ split : ℕ) : ProbComp Bool := do
  let msk ← F.gen κ
  let dk ← F.constrain κ msk (f κ)
  let (b, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (cprfMultiHybridHandler F κ msk (f κ) split)) (D κ dk)).run []
  return b

/-- At `split = 0`, the hybrid handler agrees in output distribution with the stateless real
handler. -/
private theorem eval_hybridGame_zero (F : ConstrainedPRF) (f : ℕ → List Bool)
    (D : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (cprfMultiHybridGame F f D κ 0) =
      ProbComp.eval (cprfMultiRealGame F f D κ) := by
  simp only [cprfMultiHybridGame, cprfMultiRealGame, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [eval_run_interpret_probComp, eval_run_interpret_probComp]
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := fun q s => ProbComp.eval ((cprfMultiHybridHandler F κ msk (f κ) 0 q).run s))
    (oracle' := fun q s => ProbComp.eval ((cprfMultiRealHandler F κ msk q).run s))
    (represent := fun _ => ())
    (invariant := fun cache => ∀ p ∈ cache, p.2 = F.eval κ msk p.1)
    (preserve := by
      intro ⟨⟨⟩, x⟩ cache hinv a cache' hmem
      change (a, cache') ∈
        (ProbComp.eval (cprfMultiHybridHandler F κ msk (f κ) 0 ((), x) cache)).support at hmem
      unfold cprfMultiHybridHandler at hmem
      by_cases hlen : x.length = F.inLen κ
      · by_cases hpol : F.evalPolicy κ (f κ) x = true
        · simp only [hlen, hpol, ite_true, pmf_norm, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hinv
        · cases hlook : assocLookup cache x with
          | some y =>
            simp only [hlen, hpol, Bool.false_eq_true, ite_true, ite_false, hlook, pmf_norm,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            exact hmem.2 ▸ hinv
          | none =>
            simp only [hlen, hpol, Bool.false_eq_true, ite_true, ite_false, hlook, Nat.not_lt_zero,
              pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · rfl
            · exact hinv p hp'
      · simp only [hlen, ite_false, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hmem.2 ▸ hinv)
    (step := by
      intro ⟨⟨⟩, x⟩ cache hinv
      change (ProbComp.eval (cprfMultiHybridHandler F κ msk (f κ) 0 ((), x) cache)).map _ =
        ProbComp.eval (cprfMultiRealHandler F κ msk ((), x) ())
      unfold cprfMultiHybridHandler cprfMultiRealHandler
      by_cases hlen : x.length = F.inLen κ
      · by_cases hpol : F.evalPolicy κ (f κ) x = true
        · simp [hlen, hpol, pmf_norm]
        · cases hlook : assocLookup cache x with
          | some y =>
            have hy : y = F.eval κ msk x := hinv (x, y) (assocLookup_eq_some_mem hlook)
            simp [hlen, hpol, hlook, hy, pmf_norm]
          | none =>
            simp [hlen, hpol, hlook, pmf_norm]
      · simp [hlen, pmf_norm])
    (program := D κ dk) (s := []) (hs := by simp)
  have hfst := congrArg (PMF.map Prod.fst) hmap
  simpa only [PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using hfst

/-- On any `rem`-query-bounded program with `cache.length + rem ≤ Q`, the hybrid handler at `Q`
agrees identically with the ideal handler. -/
private theorem runWith_hybrid_eq_ideal_of_queryBounded (F : ConstrainedPRF) (κ : ℕ)
    (msk f : List Bool) (Q : ℕ) {α : Type} {prog : WordOracleComp Unit α} {rem : ℕ}
    (hb : prog.IsQueryBounded rem) (cache : List (List Bool × List Bool))
    (hlen : cache.length + rem ≤ Q) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((cprfMultiHybridHandler F κ msk f Q q).run s)) prog cache =
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((cprfMultiIdealHandler F κ msk f q).run s)) prog cache := by
  induction hb generalizing cache with
  | pure a n =>
    simp [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure, StateT.run_pure]
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
      rw [← ProbOracleComp.runWith_eq_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret]
      exact ih a cache (by simpa using hlen)
    | inr req =>
      simp only [Sum.elim_inr] at hlen
      have hlt : cache.length < Q := by omega
      have hstep :
          ProbComp.eval ((cprfMultiHybridHandler F κ msk f Q req).run cache) =
          ProbComp.eval ((cprfMultiIdealHandler F κ msk f req).run cache) := by
        change ProbComp.eval (cprfMultiHybridHandler F κ msk f Q req cache) =
          ProbComp.eval (cprfMultiIdealHandler F κ msk f req cache)
        unfold cprfMultiHybridHandler cprfMultiIdealHandler
        by_cases hx : req.2.length = F.inLen κ
        · by_cases hp : F.evalPolicy κ f req.2 = true
          · simp [hx, hp]
          · cases hl : assocLookup cache req.2 <;> simp [hx, hp, hl, hlt]
        · simp [hx]
      have hgrow : ∀ p ∈ (ProbComp.eval ((cprfMultiIdealHandler F κ msk f req).run cache)).support,
          p.2.length ≤ cache.length + 1 := by
        intro ⟨a, cache'⟩ hmem
        change (a, cache') ∈
          (ProbComp.eval (cprfMultiIdealHandler F κ msk f req cache)).support at hmem
        unfold cprfMultiIdealHandler at hmem
        by_cases hx : req.2.length = F.inLen κ
        · by_cases hp : F.evalPolicy κ f req.2 = true
          · simp only [hx, hp, ite_true, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            simp
          · cases hl : assocLookup cache req.2 with
            | some y =>
              simp only [hx, hp, Bool.false_eq_true, ite_true, ite_false, hl, pmf_norm,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, rfl⟩
              simp
            | none =>
              simp only [hx, hp, Bool.false_eq_true, ite_true, ite_false, hl, pmf_norm,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              obtain ⟨y, _, _, rfl⟩ := hmem
              simp
        · simp only [hx, ite_false, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          simp
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, PMF.monad_bind_eq_bind]
      change (ProbComp.eval ((cprfMultiHybridHandler F κ msk f Q req).run cache)).bind _ =
        (ProbComp.eval ((cprfMultiIdealHandler F κ msk f req).run cache)).bind _
      rw [hstep]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, cache'⟩ hmem => ?_
      rw [← ProbOracleComp.runWith_eq_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret]
      have hlen' : cache'.length + n ≤ Q := by
        have hg : cache'.length ≤ cache.length + 1 := hgrow (a, cache') hmem
        omega
      exact ih a cache' hlen'

private theorem eval_hybridGame_top (F : ConstrainedPRF) (f : ℕ → List Bool)
    (D : OracleDistinguisher) (Q : ℕ → ℕ)
    (hQ : ∀ κ, ∀ msk ∈ (ProbComp.eval (F.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (F.constrain κ msk (f κ))).support, (D κ dk).IsQueryBounded (Q κ))
    (κ : ℕ) :
    ProbComp.eval (cprfMultiHybridGame F f D κ (Q κ)) =
      ProbComp.eval (cprfMultiIdealGame F f D κ) := by
  simp only [cprfMultiHybridGame, cprfMultiIdealGame, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk hdk => ?_
  rw [eval_run_interpret_probComp, eval_run_interpret_probComp,
    runWith_hybrid_eq_ideal_of_queryBounded F κ msk (f κ) (Q κ) (hQ κ msk hmsk dk hdk) [] (by simp)]

/-! ### Single-Challenge Adaptive CPRF Reduction Adversary -/

/-- Open stateful handler simulating `D`'s `Unit` oracle using the external `CPRFOp` oracle at
hybrid split `split`. -/
private noncomputable def cprfStepHandler (F : ConstrainedPRF) (κ : ℕ) (f : List Bool)
    (split : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) (WordOracleComp CPRFOp) (List Bool) := fun cache =>
  let x := req.2
  if x.length == F.inLen κ then
    if F.evalPolicy κ f x then do
      let y ← List.take (F.outLen κ) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x)
      return (y, cache)
    else
      match assocLookup cache x with
      | some y => return (y, cache)
      | none =>
        if decide (cache.length < split) then do
          let y ← ProbOracleComp.sample (BitString.sampleList (F.outLen κ))
          return (y, (x, y) :: cache)
        else if cache.length == split then do
          let y ← List.take (F.outLen κ) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.challenge, x)
          return (y, (x, y) :: cache)
        else do
          let y ← List.take (F.outLen κ) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, x)
          return (y, (x, y) :: cache)
  else
    return ([], cache)

/-- Single-challenge adaptive CPRF adversary averaging across `split < Q κ` via
`ProbComp.sampleDyadicIndex (Q κ)`. -/
private noncomputable def cprfHybridAdv (F : ConstrainedPRF) (f : ℕ → List Bool)
    (cskCap Q : ℕ → ℕ) (D : OracleDistinguisher) :
    ℕ → List Bool → WordOracleComp CPRFOp Bool := fun κ _ => do
  let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q κ))
  if decide (split < Q κ) then do
    let dk ← List.take (cskCap κ) <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
        (CPRFOp.constrain, f κ)
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (cprfStepHandler F κ (f κ) split)) (D κ dk)).run []
    return res.1
  else
    return false

private abbrev HybridCaller : Type := ((ℕ × List Bool) × ℕ) × List Bool

private theorem isOraclePPT_cprfStepHandler (F : ConstrainedPRF) {f : ℕ → List Bool}
    (hf_pt : ComputableInPolyTime f encUnary encBits) :
    let encCaller := encPair (encPair (encPair encUnary encBits) encUnary) encBits
    let encState := encList (encPair encBits encBits)
    IsOraclePPTOn (encHandlerCall encCaller encUnit encState) (encPair encBits encState)
      (fun ⟨caller, req, cache⟩ =>
        cprfStepHandler F caller.1.1.1 (f caller.1.1.1) caller.1.2 req cache) := by
  intro encCaller encState
  let inp := encHandlerCall encCaller encUnit encState
  have hκ : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) => p.1.1.1.1)
      inp encUnary := by dsimp only [inp, encCaller, encState, encHandlerCall]; polytime
  have hsplit : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) => p.1.1.2)
      inp encUnary := by dsimp only [inp, encCaller, encState, encHandlerCall]; polytime
  have hx : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) => p.2.1.2)
      inp encBits := by dsimp only [inp, encCaller, encState, encHandlerCall]; polytime
  have hcache : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) => p.2.2)
      inp encState := by dsimp only [inp, encCaller, encState, encHandlerCall]; polytime
  have houtLen : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        F.outLen p.1.1.1.1) inp encUnary :=
    F.outLen_polyTime.comp hκ
  have hinLen : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        F.inLen p.1.1.1.1) inp encUnary :=
    F.inLen_polyTime.comp hκ
  have hf : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) => f p.1.1.1.1)
      inp encBits :=
    hf_pt.comp hκ
  have hlenCond : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        p.2.1.2.length == F.inLen p.1.1.1.1) inp encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hx) hinLen
  have hpolCond : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        F.evalPolicy p.1.1.1.1 (f p.1.1.1.1) p.2.1.2) inp encBool :=
    F.evalPolicy_polyTime.comp (hκ.prod (hf.prod hx))
  have hlook : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        assocLookup p.2.2 p.2.1.2) inp (encOption encBits) :=
    computableInPolyTime_assocLookup hcache hx
  have hlookSome : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        (assocLookup p.2.2 p.2.1.2).isSome) inp encBool :=
    ComputableInPolyTime.optionIsSome hlook
  have hlookGet : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        (assocLookup p.2.2 p.2.1.2).getD []) inp encBits :=
    ComputableInPolyTime.optionGetDWithInput hlook
      (ComputableInPolyTime.const (encIn := inp) (encOut := encBits) [])
  have hcacheLen : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) => p.2.2.length)
      inp encUnary :=
    (ComputableInPolyTime.length_list (encPair encBits encBits)).comp hcache
  have hltCond : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        decide (p.2.2.length < p.1.1.2)) inp encBool :=
    ComputableInPolyTime.unary_lt.comp (hcacheLen.prod hsplit)
  have heqCond : ComputableInPolyTime
      (fun p : HybridCaller × (Unit × List Bool) × List (List Bool × List Bool) =>
        p.2.2.length == p.1.1.2) inp encBool :=
    ComputableInPolyTime.unary_beq hcacheLen hsplit
  have hpackSame : ComputableInPolyTime
      (fun q : (HybridCaller × (Unit × List Bool) × List (List Bool × List Bool)) × List Bool =>
        (q.2, q.1.2.2)) (encPair inp encBits) (encPair encBits encState) :=
    (ComputableInPolyTime.snd inp encBits).prod (hcache.comp (ComputableInPolyTime.fst inp encBits))
  have hpackCons : ComputableInPolyTime
      (fun q : (HybridCaller × (Unit × List Bool) × List (List Bool × List Bool)) × List Bool =>
        (q.2, (q.1.2.1.2, q.2) :: q.1.2.2)) (encPair inp encBits) (encPair encBits encState) := by
    have hq2 : ComputableInPolyTime
        (fun q : (HybridCaller × (Unit × List Bool) × List (List Bool × List Bool)) × List Bool =>
          q.2) (encPair inp encBits) encBits := ComputableInPolyTime.snd inp encBits
    have hqx : ComputableInPolyTime
        (fun q : (HybridCaller × (Unit × List Bool) × List (List Bool × List Bool)) × List Bool =>
          q.1.2.1.2) (encPair inp encBits) encBits :=
      hx.comp (ComputableInPolyTime.fst inp encBits)
    have hqc : ComputableInPolyTime
        (fun q : (HybridCaller × (Unit × List Bool) × List (List Bool × List Bool)) × List Bool =>
          q.1.2.2) (encPair inp encBits) encState :=
      hcache.comp (ComputableInPolyTime.fst inp encBits)
    exact hq2.prod ((ComputableInPolyTime.cons (encPair encBits encBits)).comp
      ((hqx.prod hq2).prod hqc))
  have hqEval : IsOraclePPTOn inp encBits (fun p =>
      List.take (F.outLen p.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.eval, p.2.1.2)) :=
    IsOraclePPTOn.query_take CPRFOp.eval hx houtLen
  have hqChal : IsOraclePPTOn inp encBits (fun p =>
      List.take (F.outLen p.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.challenge, p.2.1.2)) :=
    IsOraclePPTOn.query_take CPRFOp.challenge hx houtLen
  have hqSample : IsOraclePPTOn (Operation := CPRFOp) inp encBits (fun p =>
      ProbOracleComp.sample (BitString.sampleList (F.outLen p.1.1.1.1))) :=
    (isPPTOn_sampleList.preprocess houtLen).isOraclePPTOn
  have hbrAuth : IsOraclePPTOn inp (encPair encBits encState) (fun p => do
      let y ← List.take (F.outLen p.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.eval, p.2.1.2)
      return (y, p.2.2)) := by
    simpa only [bind_pure_comp] using hqEval.map_with hpackSame
  have hbrLt : IsOraclePPTOn (Operation := CPRFOp) inp (encPair encBits encState) (fun p => do
      let y ← ProbOracleComp.sample (BitString.sampleList (F.outLen p.1.1.1.1))
      return (y, (p.2.1.2, y) :: p.2.2)) := by
    simpa only [bind_pure_comp] using hqSample.map_with hpackCons
  have hbrEq : IsOraclePPTOn inp (encPair encBits encState) (fun p => do
      let y ← List.take (F.outLen p.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.challenge, p.2.1.2)
      return (y, (p.2.1.2, y) :: p.2.2)) := by
    simpa only [bind_pure_comp] using hqChal.map_with hpackCons
  have hbrGt : IsOraclePPTOn inp (encPair encBits encState) (fun p => do
      let y ← List.take (F.outLen p.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.eval, p.2.1.2)
      return (y, (p.2.1.2, y) :: p.2.2)) := by
    simpa only [bind_pure_comp] using hqEval.map_with hpackCons
  have hbrMiss : IsOraclePPTOn inp (encPair encBits encState) (fun p =>
      if decide (p.2.2.length < p.1.1.2) then do
        let y ← ProbOracleComp.sample (BitString.sampleList (F.outLen p.1.1.1.1))
        return (y, (p.2.1.2, y) :: p.2.2)
      else if p.2.2.length == p.1.1.2 then do
        let y ← List.take (F.outLen p.1.1.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.challenge, p.2.1.2)
        return (y, (p.2.1.2, y) :: p.2.2)
      else do
        let y ← List.take (F.outLen p.1.1.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.eval, p.2.1.2)
        return (y, (p.2.1.2, y) :: p.2.2)) :=
    IsOraclePPTOn.cond hltCond hbrLt (IsOraclePPTOn.cond heqCond hbrEq hbrGt)
  have hbrHit : IsOraclePPTOn (Operation := CPRFOp) inp (encPair encBits encState) (fun p =>
      pure ((assocLookup p.2.2 p.2.1.2).getD [], p.2.2)) :=
    (hlookGet.prod hcache).isPPTOn.isOraclePPTOn
  have hbrUnauth_ite : IsOraclePPTOn inp (encPair encBits encState) (fun p =>
      if (assocLookup p.2.2 p.2.1.2).isSome then
        pure ((assocLookup p.2.2 p.2.1.2).getD [], p.2.2)
      else
        if decide (p.2.2.length < p.1.1.2) then do
          let y ← ProbOracleComp.sample (BitString.sampleList (F.outLen p.1.1.1.1))
          return (y, (p.2.1.2, y) :: p.2.2)
        else if p.2.2.length == p.1.1.2 then do
          let y ← List.take (F.outLen p.1.1.1.1) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.challenge, p.2.1.2)
          return (y, (p.2.1.2, y) :: p.2.2)
        else do
          let y ← List.take (F.outLen p.1.1.1.1) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.eval, p.2.1.2)
          return (y, (p.2.1.2, y) :: p.2.2)) :=
    IsOraclePPTOn.cond hlookSome hbrHit hbrMiss
  have hbrUnauth : IsOraclePPTOn inp (encPair encBits encState) (fun p =>
      match assocLookup p.2.2 p.2.1.2 with
      | some y => pure (y, p.2.2)
      | none =>
        if decide (p.2.2.length < p.1.1.2) then do
          let y ← ProbOracleComp.sample (BitString.sampleList (F.outLen p.1.1.1.1))
          return (y, (p.2.1.2, y) :: p.2.2)
        else if p.2.2.length == p.1.1.2 then do
          let y ← List.take (F.outLen p.1.1.1.1) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.challenge, p.2.1.2)
          return (y, (p.2.1.2, y) :: p.2.2)
        else do
          let y ← List.take (F.outLen p.1.1.1.1) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.eval, p.2.1.2)
          return (y, (p.2.1.2, y) :: p.2.2)) := by
    refine hbrUnauth_ite.congr fun p State oracle s => ?_
    cases h : assocLookup p.2.2 p.2.1.2 <;> simp
  have hbrBadLen : IsOraclePPTOn (Operation := CPRFOp) inp (encPair encBits encState) (fun p =>
      pure ([], p.2.2)) :=
    ((ComputableInPolyTime.const (encIn := inp) (encOut := encBits) []).prod
      hcache).isPPTOn.isOraclePPTOn
  exact IsOraclePPTOn.cond hlenCond (IsOraclePPTOn.cond hpolCond hbrAuth hbrUnauth) hbrBadLen

private theorem isOraclePPT_cprfHybridAdv (F : ConstrainedPRF) {f : ℕ → List Bool}
    (hf_pt : ComputableInPolyTime f encUnary encBits) {cskCap Q : ℕ → ℕ}
    (hcap_pt : ComputableInPolyTime cskCap encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encUnary)
    {D : OracleDistinguisher} (hD : IsOraclePPT encBool D) :
    IsOraclePPT encBool (cprfHybridAdv F f cskCap Q D) := by
  let inp0 := encPair encUnary encBits
  have hstep1 : IsOraclePPTOn (Operation := CPRFOp) inp0 encUnary
      (fun p : ℕ × List Bool => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q p.1))) :=
    (isPPTOn_sampleDyadicIndex
      (hQ_pt.comp (ComputableInPolyTime.fst encUnary encBits))).isOraclePPTOn
  let inp1 := encPair inp0 encUnary
  have hcond1 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => decide (q.2 < Q q.1.1)) inp1 encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd inp0 encUnary).prod
      (hQ_pt.comp (show ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.1)
        inp1 encUnary by dsimp only [inp1, inp0]; polytime)))
  have hqCon : IsOraclePPTOn inp1 encBits (fun q : (ℕ × List Bool) × ℕ =>
      List.take (cskCap q.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.constrain, f q.1.1)) :=
    IsOraclePPTOn.query_take CPRFOp.constrain
      (hf_pt.comp (show ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.1)
        inp1 encUnary by dsimp only [inp1, inp0]; polytime))
      (hcap_pt.comp (show ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.1)
        inp1 encUnary by dsimp only [inp1, inp0]; polytime))
  let Caller := ((ℕ × List Bool) × ℕ) × List Bool
  let encCaller := encPair inp1 encBits
  let encState := encList (encPair encBits encBits)
  let resFn : Caller → List Bool → ℕ :=
    fun caller req => 4 * req.length + 2 * F.outLen caller.1.1.1 + 10
  have hres_pt : ComputableInPolyTime (fun pair : Caller × List Bool => resFn pair.1 pair.2)
      (encPair encCaller encBits) encUnary := by
    have hreqLen : ComputableInPolyTime (fun pair : Caller × List Bool => pair.2.length)
        (encPair encCaller encBits) encUnary :=
      ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encCaller encBits)
    have hout : ComputableInPolyTime (fun pair : Caller × List Bool => F.outLen pair.1.1.1.1)
        (encPair encCaller encBits) encUnary :=
      F.outLen_polyTime.comp (show ComputableInPolyTime
        (fun pair : Caller × List Bool => pair.1.1.1.1) (encPair encCaller encBits) encUnary by
        dsimp only [encCaller, inp1, inp0]; polytime)
    dsimp only [resFn]
    have h4 := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encIn := encPair encCaller encBits)
        (encOut := encUnary) 4).prod hreqLen)
    have h2 := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encIn := encPair encCaller encBits)
        (encOut := encUnary) 2).prod hout)
    exact ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.unary_add.comp
      (h4.prod h2)).prod (ComputableInPolyTime.const (encIn := encPair encCaller encBits)
        (encOut := encUnary) 10))
  have hrunD : IsOraclePPTOn encCaller (encPair encBool encState) (fun caller : Caller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (cprfStepHandler F caller.1.1.1 (f caller.1.1.1) caller.1.2))
        (D caller.1.1.1 caller.2)).run []) := by
    refine hD.run_interpret_preprocess_open (operationEncoding := encUnit)
      (stateEncoding := encState)
      (prepare := fun caller : Caller => (caller.1.1.1, caller.2))
      (initial := fun _ => [])
      (resources := resFn)
      (invariant := fun caller cache => ∀ p ∈ cache, p.2.length ≤ F.outLen caller.1.1.1)
      (by dsimp only [encCaller, inp1, inp0]; polytime)
      (isOraclePPT_cprfStepHandler F hf_pt)
      (ComputableInPolyTime.const (encIn := encCaller) (encOut := encState) [])
      (fun _ => by simp)
      hres_pt
      ?_
    intro caller ⟨⟨⟩, x⟩ cache hinv ⟨y, cache'⟩ hmem
    unfold cprfStepHandler at hmem
    by_cases hlen : (x.length == F.inLen caller.1.1.1) = true
    · simp only [hlen, ite_true] at hmem
      by_cases hpol : F.evalPolicy caller.1.1.1 (f caller.1.1.1) x = true
      · simp only [hpol, ite_true] at hmem
        supp_cases hmem with ⟨w, ⟨a, -, rfl⟩, rfl, rfl⟩
        refine ⟨hinv, ?_, ?_⟩
        · have htle : (List.take (F.outLen caller.1.1.1) a).length ≤ F.outLen caller.1.1.1 :=
            List.length_take_le _ _
          dsimp only [resFn]; omega
        · dsimp only [resFn]; omega
      · simp only [hpol, Bool.false_eq_true, ite_false] at hmem
        cases hlook : assocLookup cache x with
        | some v =>
          simp only [hlook] at hmem
          supp_cases hmem
          have hv : y.length ≤ F.outLen caller.1.1.1 :=
            hinv (x, y) (assocLookup_eq_some_mem hlook)
          refine ⟨hinv, ?_, ?_⟩
          · dsimp only [resFn]; omega
          · dsimp only [resFn]; omega
        | none =>
          simp only [hlook] at hmem
          have hcons_bound : ∀ w : List Bool, w.length ≤ F.outLen caller.1.1.1 →
              (∀ p ∈ (x, w) :: cache, p.2.length ≤ F.outLen caller.1.1.1) ∧
              w.length ≤ resFn caller x ∧
              (encState ((x, w) :: cache)).length ≤ (encState cache).length + resFn caller x := by
            intro w hw
            refine ⟨?_, by dsimp only [resFn]; omega, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hw
              · exact hinv p hp'
            · dsimp only [encState, resFn]
              have hle : (encList (encPair encBits encBits) ((x, w) :: cache)).length ≤
                  (encList (encPair encBits encBits) cache).length +
                  (4 * x.length + 2 * w.length + 6) := by enc_len
              omega
          by_cases hlt : decide (cache.length < caller.1.2) = true
          · simp only [hlt, ite_true] at hmem
            supp_cases hmem with ⟨w, hw, rfl, rfl⟩
            have hy_len : y.length = F.outLen caller.1.1.1 := by
              have hmem' :
                  y ∈ (ProbComp.eval (BitString.sampleList (F.outLen caller.1.1.1))).support := by
                simpa [ProbComp.support_eval] using hw
              exact BitString.length_of_mem_support_uniformList
                (BitString.eval_sampleList _ ▸ hmem')
            exact hcons_bound y (le_of_eq hy_len)
          · simp only [hlt, Bool.false_eq_true, ite_false] at hmem
            by_cases heq : (cache.length == caller.1.2) = true
            · simp only [heq, ite_true] at hmem
              supp_cases hmem with ⟨w, ⟨a, -, rfl⟩, rfl, rfl⟩
              exact hcons_bound (List.take (F.outLen caller.1.1.1) a) (List.length_take_le _ _)
            · simp only [heq, Bool.false_eq_true, ite_false] at hmem
              supp_cases hmem with ⟨w, ⟨a, -, rfl⟩, rfl, rfl⟩
              exact hcons_bound (List.take (F.outLen caller.1.1.1) a) (List.length_take_le _ _)
    · simp only [hlen, Bool.false_eq_true, ite_false] at hmem
      supp_cases hmem
      exact ⟨hinv, by simp [resFn], by dsimp only [resFn]; omega⟩
  have hbranchTrue : IsOraclePPTOn inp1 encBool (fun q : (ℕ × List Bool) × ℕ => do
      let dk ← List.take (cskCap q.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.constrain, f q.1.1)
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (cprfStepHandler F q.1.1 (f q.1.1) q.2)) (D q.1.1 dk)).run []
      return res.1) := by
    have hm : IsOraclePPTOn encCaller encBool (fun caller : Caller => do
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (cprfStepHandler F caller.1.1.1 (f caller.1.1.1) caller.1.2))
          (D caller.1.1.1 caller.2)).run []
        return res.1) := by
      simpa only [bind_pure_comp] using hrunD.map (ComputableInPolyTime.fst encBool encState)
    exact hqCon.bind_with hm
  have hstep2 : IsOraclePPTOn inp1 encBool (fun q : (ℕ × List Bool) × ℕ =>
      if decide (q.2 < Q q.1.1) then do
        let dk ← List.take (cskCap q.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.constrain, f q.1.1)
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (cprfStepHandler F q.1.1 (f q.1.1) q.2)) (D q.1.1 dk)).run []
        return res.1
      else return false) :=
    IsOraclePPTOn.cond hcond1 hbranchTrue
      ((ComputableInPolyTime.const (encIn := inp1) (encOut := encBool) false).isPPTOn.isOraclePPTOn)
  exact (hstep1.bind_with hstep2).isOraclePPT

/-- Joint state invariant linking the local unauthorized cache `cache` and the external
`CPRFState` `st` during the hybrid reduction at index `split`. -/
private def StepInv (F : ConstrainedPRF) (κ : ℕ) (f : List Bool) (split : ℕ)
    (pair : List (List Bool × List Bool) × CPRFState) : Prop :=
  pair.2.constrained = some f ∧
  (pair.2.challenged.isNone ↔ pair.1.length ≤ split) ∧
  (∀ x, pair.2.challenged = some x → F.evalPolicy κ f x = false ∧ ∃ y, (x, y) ∈ pair.1) ∧
  (∀ z ∈ pair.2.queried, F.evalPolicy κ f z = true ∨ ∃ y, (z, y) ∈ pair.1)

private lemma runWith_query_take_bind_pure {Op State α : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool))
    (op : Op) (req : List Bool) (cap : ℕ) (g : List Bool → α) (st : State) :
    ProbOracleComp.runWith oracle
      (do
        let y ← List.take cap <$>
          ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, req)
        return g y) st =
    (oracle (op, req) st).map fun p => (g (List.take cap p.1), p.2) := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.query,
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.interpret_pure, OracleComp.sumHandler, StateT.run_bind, StateT.run_map,
    StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rfl

private lemma runWith_sample_bind_pure {Op State α β : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool))
    (prog : ProbComp α) (g : α → β) (st : State) :
    ProbOracleComp.runWith oracle
      (do
        let y ← ProbOracleComp.sample prog
        return g y) st =
    (ProbComp.eval prog).map fun y => (g y, st) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  have h1 : (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
      (ProbOracleComp.sample prog)).run st =
      (ProbComp.eval prog).map fun y => (y, st) := by
    rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
    have hread := OracleComp.run_interpret_stateless
      (m := PMF) (oracle := ProbComp.unifOracle) prog st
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
  simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind,
    StateT.run_pure, h1, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem runWith_stepHandler_adaptive (F : ConstrainedPRF) (κ : ℕ)
    (msk f : List Bool) (split : ℕ) (b : Bool) (prog : WordOracleComp Unit Bool) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((F.adaptiveHandler κ msk b q).run s))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (cprfStepHandler F κ f split)) prog).run [])
      { CPRFState.init with constrained := some f }).map (fun p => p.1.1) =
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((cprfMultiHybridHandler F κ msk f
        (if b then split + 1 else split) q).run s))
      prog []).map Prod.fst := by
  let ext : CPRFOp × List Bool → StateT CPRFState PMF (List Bool) :=
    fun q s => ProbComp.eval ((F.adaptiveHandler κ msk b q).run s)
  have hstep_pmf : ∀ (x : List Bool) (cache : List (List Bool × List Bool)) (st : CPRFState),
      StepInv F κ f split (cache, st) →
      (ProbOracleComp.runWith ext (cprfStepHandler F κ f split ((), x) cache) st).map
          (fun ⟨⟨a, c'⟩, st'⟩ => (a, c', st')) =
        if x.length = F.inLen κ then
          if F.evalPolicy κ f x = true then
            PMF.pure (F.eval κ msk x, cache, { st with queried := x :: st.queried })
          else
            match assocLookup cache x with
            | some y => PMF.pure (y, cache, st)
            | none =>
              if cache.length < split then
                (BitString.uniformList (F.outLen κ)).map fun y => (y, (x, y) :: cache, st)
              else if cache.length = split then
                if b then
                  (BitString.uniformList (F.outLen κ)).map fun y =>
                    (y, (x, y) :: cache, { st with challenged := some x })
                else
                  PMF.pure (F.eval κ msk x, (x, F.eval κ msk x) :: cache,
                    { st with challenged := some x })
              else
                PMF.pure (F.eval κ msk x, (x, F.eval κ msk x) :: cache,
                  { st with queried := x :: st.queried })
        else
          PMF.pure ([], cache, st) := by
    rintro x cache st ⟨hcon, hchNone, hchMem, hqMem⟩
    dsimp only at hcon hchNone hchMem hqMem
    unfold cprfStepHandler
    by_cases hlen : x.length = F.inLen κ
    · have hlenB : (x.length == F.inLen κ) = true := beq_iff_eq.mpr hlen
      simp only [hlen, beq_self_eq_true, ite_true]
      by_cases hpol : F.evalPolicy κ f x = true
      · simp only [hpol, ite_true]
        rw [runWith_query_take_bind_pure]
        have hchNe : st.challenged ≠ some x := by
          intro hsome
          have hfalse := (hchMem x hsome).1
          rw [hpol] at hfalse
          exact Bool.noConfusion hfalse
        have htake : List.take (F.outLen κ) (F.eval κ msk x) = F.eval κ msk x :=
          List.take_of_length_le (le_of_eq (F.eval_length κ msk x hlen))
        change (PMF.map _ (ProbComp.eval (F.adaptiveHandler κ msk b (CPRFOp.eval, x) st))).map _ = _
        rw [ConstrainedPRF.adaptiveHandler_eval]
        simp only [ite_eq_left (And.intro hlen hchNe), pmf_norm, htake]
      · have hpolF : F.evalPolicy κ f x = false := Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false]
        cases hlook : assocLookup cache x with
        | some y =>
          simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure,
            StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
        | none =>
          have hnotMem : ∀ p ∈ cache, p.1 ≠ x := (assocLookup_eq_none_iff cache x).mp hlook
          by_cases hlt : cache.length < split
          · simp only [hlt, decide_true, ite_true]
            rw [runWith_sample_bind_pure]
            simp only [BitString.eval_sampleList, PMF.map_comp, Function.comp_def]
          · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
            by_cases heq : cache.length = split
            · simp only [heq, beq_self_eq_true, ite_true]
              rw [runWith_query_take_bind_pure]
              have hnone : st.challenged.isNone = true := hchNone.mpr (le_of_eq heq)
              have hnotQ : st.queried.contains x = false := by
                rw [Bool.eq_false_iff]
                intro hc
                have hqx := List.contains_iff_mem.mp hc
                rcases hqMem x hqx with htrue | ⟨y, hy⟩
                · rw [hpolF] at htrue; exact Bool.noConfusion htrue
                · exact hnotMem (x, y) hy rfl
              change (PMF.map _
                (ProbComp.eval (F.adaptiveHandler κ msk b (CPRFOp.challenge, x) st))).map _ = _
              rw [ConstrainedPRF.adaptiveHandler_challenge]
              simp only [hnone, hlenB, hnotQ, Bool.not_false,
                hcon, hpolF, beq_self_eq_true, Bool.and_self, ite_true]
              cases b
              · have htake : List.take (F.outLen κ) (F.eval κ msk x) = F.eval κ msk x :=
                  List.take_of_length_le (le_of_eq (F.eval_length κ msk x hlen))
                simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, pmf_norm, htake]
              · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, pmf_norm,
                  BitString.eval_sampleList]
                change (BitString.uniformList (F.outLen κ)).bind _ =
                  (BitString.uniformList (F.outLen κ)).bind _
                refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
                have hylen : y.length = F.outLen κ := BitString.length_of_mem_support_uniformList hy
                have htake : List.take (F.outLen κ) y = y := List.take_of_length_le (le_of_eq hylen)
                simp only [htake, Function.comp_def]
            · have heqB : (cache.length == split) = false := beq_false_of_ne heq
              simp only [heqB, heq, Bool.false_eq_true, ite_false]
              rw [runWith_query_take_bind_pure]
              have hchNe : st.challenged ≠ some x := by
                intro hsome
                obtain ⟨_, y, hy⟩ := hchMem x hsome
                exact hnotMem (x, y) hy rfl
              have htake : List.take (F.outLen κ) (F.eval κ msk x) = F.eval κ msk x :=
                List.take_of_length_le (le_of_eq (F.eval_length κ msk x hlen))
              change (PMF.map _
                (ProbComp.eval (F.adaptiveHandler κ msk b (CPRFOp.eval, x) st))).map _ = _
              rw [ConstrainedPRF.adaptiveHandler_eval]
              simp only [ite_eq_left (And.intro hlen hchNe), pmf_norm, htake]
    · have hlenB : (x.length == F.inLen κ) = false := beq_false_of_ne hlen
      simp only [hlenB, hlen, Bool.false_eq_true, ite_false,
        ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure,
        StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
  rw [ProbOracleComp.runWith_run_interpret, PMF.map_comp]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := fun q state =>
      (ProbOracleComp.runWith ext ((cprfStepHandler F κ f split q).run state.1) state.2).map
        fun ⟨⟨a, c'⟩, st'⟩ => (a, c', st'))
    (oracle' := fun q s =>
      ProbComp.eval ((cprfMultiHybridHandler F κ msk f (if b then split + 1 else split) q).run s))
    (represent := Prod.fst)
    (invariant := StepInv F κ f split)
    (preserve := by
      rintro ⟨⟨⟩, x⟩ ⟨cache, st⟩ hinv a ⟨cache', st'⟩ hmem
      change (a, cache', st') ∈
        ((ProbOracleComp.runWith ext (cprfStepHandler F κ f split ((), x) cache) st).map
          fun ⟨⟨a, c'⟩, st'⟩ => (a, c', st')).support at hmem
      rw [hstep_pmf x cache st hinv] at hmem
      rcases hinv with ⟨hcon, hchNone, hchMem, hqMem⟩
      dsimp only at hcon hchNone hchMem hqMem
      by_cases hlen : x.length = F.inLen κ
      · simp only [hlen, ite_true] at hmem
        by_cases hpol : F.evalPolicy κ f x = true
        · simp only [hpol, ite_true, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl, rfl⟩
          refine ⟨hcon, hchNone, hchMem, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inl hpol
          · exact hqMem z hz'
        · have hpolF : F.evalPolicy κ f x = false := Bool.eq_false_iff.mpr hpol
          simp only [hpolF, Bool.false_eq_true, ite_false] at hmem
          cases hlook : assocLookup cache x with
          | some y =>
            simp only [hlook, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl, rfl⟩
            exact ⟨hcon, hchNone, hchMem, hqMem⟩
          | none =>
            simp only [hlook] at hmem
            by_cases hlt : cache.length < split
            · simp only [hlt, ite_true, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
              obtain ⟨y, _, _, rfl, rfl⟩ := hmem
              refine ⟨hcon, ?_, ?_, ?_⟩
              · simp only [List.length_cons]
                exact ⟨fun _ => by omega, fun _ => hchNone.mpr (by omega)⟩
              · intro z hz
                obtain ⟨hfp, w, hw⟩ := hchMem z hz
                exact ⟨hfp, w, List.mem_cons_of_mem _ hw⟩
              · intro z hz
                rcases hqMem z hz with h1 | ⟨w, hw⟩
                · exact Or.inl h1
                · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw⟩
            · simp only [hlt, ite_false] at hmem
              by_cases heq : cache.length = split
              · simp only [heq, ite_true] at hmem
                have hmem_ch : ∃ y, cache' = (x, y) :: cache ∧
                    st' = { st with challenged := some x } := by
                  cases b
                  · simp only [Bool.false_eq_true, ite_false, PMF.mem_support_pure_iff,
                      Prod.mk.injEq] at hmem
                    exact ⟨F.eval κ msk x, hmem.2.1, hmem.2.2⟩
                  · simp only [ite_true, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
                    obtain ⟨y, _, _, hc', hs'⟩ := hmem
                    exact ⟨y, hc'.symm, hs'.symm⟩
                obtain ⟨y, rfl, rfl⟩ := hmem_ch
                refine ⟨hcon, ?_, ?_, ?_⟩
                · simp only [Option.isNone_some, List.length_cons, Bool.false_eq_true, false_iff,
                    not_le]
                  omega
                · intro z hz
                  injection hz with hzx
                  subst hzx
                  exact ⟨hpolF, y, List.mem_cons_self⟩
                · intro z hz
                  rcases hqMem z hz with h1 | ⟨w, hw⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw⟩
              · simp only [heq, ite_false, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
                rcases hmem with ⟨_, rfl, rfl⟩
                refine ⟨hcon, ?_, ?_, ?_⟩
                · simp only [List.length_cons]
                  exact ⟨fun h => by have := hchNone.mp h; omega, fun h => by omega⟩
                · intro z hz
                  obtain ⟨hfp, w, hw⟩ := hchMem z hz
                  exact ⟨hfp, w, List.mem_cons_of_mem _ hw⟩
                · intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact Or.inr ⟨F.eval κ msk z, List.mem_cons_self⟩
                  · rcases hqMem z hz' with h1 | ⟨w, hw⟩
                    · exact Or.inl h1
                    · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw⟩
      · simp only [hlen, ite_false, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl, rfl⟩
        exact ⟨hcon, hchNone, hchMem, hqMem⟩)
    (step := by
      rintro ⟨⟨⟩, x⟩ ⟨cache, st⟩ hinv
      change ((ProbOracleComp.runWith ext (cprfStepHandler F κ f split ((), x) cache) st).map
        fun ⟨⟨a, c'⟩, st'⟩ => (a, c', st')).map (fun ⟨a, c', _⟩ => (a, c')) =
        ProbComp.eval (cprfMultiHybridHandler F κ msk f (if b then split + 1 else split) ((), x)
          cache)
      rw [hstep_pmf x cache st hinv]
      unfold cprfMultiHybridHandler
      by_cases hlen : x.length = F.inLen κ
      · simp only [hlen, ite_true]
        by_cases hpol : F.evalPolicy κ f x = true
        · simp [hpol, pmf_norm]
        · have hpolF : F.evalPolicy κ f x = false := Bool.eq_false_iff.mpr hpol
          simp only [hpolF, Bool.false_eq_true, ite_false]
          cases hlook : assocLookup cache x with
          | some y => simp [pmf_norm]
          | none =>
            by_cases hlt : cache.length < split
            · have hlt' : cache.length < (if b then split + 1 else split) := by
                cases b <;> simp <;> omega
              simp [hlt, hlt', pmf_norm, BitString.eval_sampleList, Function.comp_def, PMF.map]
            · by_cases heq : cache.length = split
              · cases b
                · simp [heq, pmf_norm]
                · simp [heq, pmf_norm, BitString.eval_sampleList, Function.comp_def, PMF.map]
              · have hgt : ¬ cache.length < (if b then split + 1 else split) := by
                  cases b <;> simp <;> omega
                simp [hlt, heq, hgt, pmf_norm]
      · simp [hlen, pmf_norm])
    (program := prog) (s := ([], { CPRFState.init with constrained := some f }))
    (hs := by simp [StepInv])
  have hfst := congrArg (PMF.map Prod.fst) hsim
  simpa only [PMF.map_comp, Function.comp_def] using hfst

private theorem eval_adaptiveGame_cprfHybridAdv (F : ConstrainedPRF) {f : ℕ → List Bool}
    (hf_valid : ∀ κ, F.validPolicy κ (f κ) = true) {cskCap Q : ℕ → ℕ}
    (hcsk_le : ∀ κ, ∀ msk ∈ (ProbComp.eval (F.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (F.constrain κ msk (f κ))).support, dk.length ≤ cskCap κ)
    (D : OracleDistinguisher) (b : Bool) (κ : ℕ) :
    ProbComp.eval (F.adaptiveGame b (cprfHybridAdv F f cskCap Q D) κ) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun i =>
        if i.val < Q κ then
          ProbComp.eval (cprfMultiHybridGame F f D κ (if b then i.val + 1 else i.val))
        else PMF.pure false := by
  simp only [ConstrainedPRF.eval_adaptiveGame, cprfHybridAdv, OracleComp.interpret_bind,
    StateT.run_bind, ProbComp.eval_bind, eval_run_interpret_sample, ProbComp.eval_sampleDyadicIndex,
    PMF.map_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ?_
  by_cases hi : i.val < Q κ
  · simp only [hi, decide_true, ite_true, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
      OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
      cprfMultiHybridGame]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
    have hcon : ProbComp.eval ((F.adaptiveHandler κ msk b (CPRFOp.constrain, f κ)).run
        CPRFState.init) =
        (ProbComp.eval (F.constrain κ msk (f κ))).map fun dk =>
          (dk, { CPRFState.init with constrained := some (f κ) }) := by
      change ProbComp.eval (F.adaptiveHandler κ msk b (CPRFOp.constrain, f κ) CPRFState.init) = _
      rw [ConstrainedPRF.adaptiveHandler_constrain]
      simp only [CPRFState.init_constrained, CPRFState.init_challenged, Option.isNone_none,
        hf_valid κ, Bool.and_self, ite_true, pmf_norm, PMF.map, Function.comp_def]
    rw [hcon, PMF.bind_map, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk hdk => ?_
    have htake : List.take (cskCap κ) dk = dk := List.take_of_length_le (hcsk_le κ msk hmsk dk hdk)
    simp only [Function.comp_def, htake]
    rw [eval_run_interpret_probComp, eval_run_interpret_probComp]
    have hrun := runWith_stepHandler_adaptive F κ msk (f κ) i.val b (D κ dk)
    simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind] using hrun
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false, OracleComp.interpret_pure,
      StateT.run_pure, ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]

end HybridProof

/-- **Multi-challenge adaptive CPRF security**: if `F` satisfies Boneh–Waters adaptive
single-challenge security (`ConstrainedPRF.IsAdaptiveSecure`), then for every valid polynomial-time
policy family `f` and every oracle-PPT distinguisher `D`, the real multi-challenge oracle
(`F.eval κ msk x`) is computationally indistinguishable from the ideal oracle answering authorized
inputs with `F.eval κ msk x` and distinct unauthorized inputs with lazily cached uniform strings. -/
theorem cprfMultiChallenge_indistinguishable (F : ConstrainedPRF)
    (hAdapt : F.IsAdaptiveSecure) {f : ℕ → List Bool}
    (hf_pt : ComputableInPolyTime f encUnary encBits)
    (hf_valid : ∀ κ, F.validPolicy κ (f κ) = true)
    {D : OracleDistinguisher} (hD : IsOraclePPT encBool D) :
    Negligible fun κ =>
      Game.advantage (ProbComp.eval (cprfMultiRealGame F f D κ))
        (ProbComp.eval (cprfMultiIdealGame F f D κ)) := by
  obtain ⟨cm, dm, hmskLen⟩ := F.gen_ppt.length_le
  obtain ⟨cc, dc, hcskLen⟩ := F.constrain_ppt.length_le
  obtain ⟨cf, df, hfLen⟩ := hf_pt.polyBounded_length.exists_le
  obtain ⟨cq, dq, hqBounds⟩ := hD.query_bounds
  let mskBound (κ : ℕ) : ℕ := cm * (κ + 1) ^ dm
  let fBound (κ : ℕ) : ℕ := cf * (κ + 1) ^ df
  let cskCap (κ : ℕ) : ℕ := cc * (2 * κ + 1 + (2 * mskBound κ + 1 + fBound κ) + 1) ^ dc
  let Q (κ : ℕ) : ℕ := cq * (κ + cskCap κ + 2) ^ dq
  have hcap_pt : ComputableInPolyTime cskCap encUnary encUnary := by
    dsimp only [cskCap, mskBound, fBound]; polytime
  have hQ_pt : ComputableInPolyTime Q encUnary encUnary := by
    dsimp only [Q, cskCap, mskBound, fBound]; polytime
  have hcsk_le : ∀ κ, ∀ msk ∈ (ProbComp.eval (F.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (F.constrain κ msk (f κ))).support, dk.length ≤ cskCap κ := by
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
  have hQ_bound : ∀ κ, ∀ msk ∈ (ProbComp.eval (F.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (F.constrain κ msk (f κ))).support,
        (D κ dk).IsQueryBounded (Q κ) := by
    intro κ msk hmsk dk hdk
    have hdk_le := hcsk_le κ msk hmsk dk hdk
    have hqb := (hqBounds κ dk).1
    exact hqb.mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  have hadv_neg : Negligible fun κ =>
      Game.advantage
        (ProbComp.eval (F.adaptiveGame false (cprfHybridAdv F f cskCap Q D) κ))
        (ProbComp.eval (F.adaptiveGame true (cprfHybridAdv F f cskCap Q D) κ)) :=
    hAdapt (cprfHybridAdv F f cskCap Q D)
      (isOraclePPT_cprfHybridAdv F hf_pt hcap_pt hQ_pt hD)
  have hdyad_poly : PolynomiallyBounded (fun κ => dyadicSize (Q κ)) := by
    have hQ_poly : PolynomiallyBounded Q := by
      rw [polynomiallyBounded_iff_le]
      obtain ⟨c, d, h⟩ := hQ_pt.polyBounded_length.exists_le
      refine ⟨c, d, fun κ => ?_⟩
      simpa [encUnary_apply, List.length_replicate] using h κ
    exact dyadicSize_polynomiallyBounded.comp hQ_poly
  have hmul_neg := hadv_neg.polynomiallyBounded_mul hdyad_poly
  refine hmul_neg.congr' (Filter.Eventually.of_forall fun κ => ?_)
  dsimp only
  have havg := Game.advantage_hybrid_average
    (fun i => ProbComp.eval (cprfMultiHybridGame F f D κ i))
    (Q κ) (dyadicSize (Q κ)) (lt_dyadicSize (Q κ)).le
  rw [eval_hybridGame_zero, eval_hybridGame_top F f D Q hQ_bound] at havg
  rw [eval_adaptiveGame_cprfHybridAdv F hf_valid hcsk_le D false κ,
    eval_adaptiveGame_cprfHybridAdv F hf_valid hcsk_le D true κ]
  simpa only [Bool.false_eq_true, ite_false, ite_true] using havg.symm

end Papers.arxiv_2608_03174

