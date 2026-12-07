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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Pre-Challenge Coupling and Simulator for the CPRF Separation

Auxiliary coupling bound and PPT pre-challenge simulator used by `CounterexampleCPRF` to prove
that `cprfCounterexample F₀` satisfies literal `IsPreChallengeSecure` (`CPRFdef`,
`main.tex:759–768`) of Huang–Lee–Raffel–Tang (`arXiv:2608.03174v1`).

## Main definitions

* `Papers.arxiv_2608_03174.noHitHandler`: modified pre-challenge handler ignoring hidden points
  `(u₁, u₂)` before `.constrain`.
* `Papers.arxiv_2608_03174.cprfPreSimAdv`: single-adversary PPT reduction simulating
  `noHitHandler` from `F₀`'s pre-challenge oracle.

## Main results

* `Papers.arxiv_2608_03174.preChallenge_noHit_one_sided`: one-sided coupling bound between
  `cprfCounterexample.preChallengeHandler` and `noHitHandler`.
* `Papers.arxiv_2608_03174.isOraclePPT_cprfPreSimAdv`: `cprfPreSimAdv` preserves oracle-PPT.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Part 3: Pre-challenge security of `cprfCounterexample F₀` -/

/-- Modified pre-challenge handler matching `cprfCounterexample F₀` except that pre-constrain
`eval` queries use `F₀.eval κ msk₀ x` (ignoring `u₁, u₂`) and `challenge` on `u₁` or `u₂` ignores
`st.queried`. Agrees identically with `cprfCounterexample.preChallengeHandler` whenever
`u₁ ∉ Q_pre ∧ u₂ ∉ Q_pre`. -/
@[expose] noncomputable def noHitHandler (F₀ : ConstrainedPRF) (κ : ℕ)
    (u₁ u₂ r₁ r₂ msk₀ : List Bool) (b : Bool) (req : CPRFOp × List Bool) :
    StateT CPRFState ProbComp (List Bool) := fun st =>
  match req.1 with
  | .eval =>
    let x := req.2
    if st.constrained.isNone && st.challenged.isNone && (x.length == F₀.inLen κ) then
      pure (F₀.eval κ msk₀ x, { st with queried := x :: st.queried })
    else
      pure ([], st)
  | .constrain =>
    let C := req.2
    if st.constrained.isNone && st.challenged.isNone && F₀.validPolicy κ C then do
      let csk₀ ← F₀.constrain κ msk₀ C
      let p₁ := F₀.evalPolicy κ C u₁
      let p₂ := F₀.evalPolicy κ C u₂
      let zeros := List.replicate (F₀.outLen κ) false
      let a₁ := if p₁ then r₁ else zeros
      let a₂ := if p₂ then r₂ else zeros
      let z := if !p₁ && !p₂ && (u₁ != u₂) then List.zipWith Bool.xor r₁ r₂ else zeros
      return (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀, { st with constrained := some C })
    else
      pure ([], st)
  | .challenge =>
    let xStar := req.2
    match st.constrained with
    | none => pure ([], st)
    | some C =>
      let freshOk := (xStar == u₁) || (xStar == u₂) || !st.queried.contains xStar
      if st.challenged.isNone && (xStar.length == F₀.inLen κ) &&
          freshOk && (F₀.evalPolicy κ C xStar == false) then
        let st' := { st with challenged := some xStar }
        if !b then
          let ans := if xStar == u₁ then r₁ else if xStar == u₂ then r₂ else F₀.eval κ msk₀ xStar
          pure (ans, st')
        else do
          let y ← BitString.sampleList (F₀.outLen κ)
          return (y, st')
      else
        pure ([], st)

theorem noHitHandler_eval (F₀ : ConstrainedPRF) (κ : ℕ)
    (u₁ u₂ r₁ r₂ msk₀ : List Bool) (b : Bool) (x : List Bool) (st : CPRFState) :
    noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b (CPRFOp.eval, x) st =
      if st.constrained.isNone && st.challenged.isNone && (x.length == F₀.inLen κ) then
        pure (F₀.eval κ msk₀ x, { st with queried := x :: st.queried })
      else pure ([], st) := rfl

theorem noHitHandler_constrain (F₀ : ConstrainedPRF) (κ : ℕ)
    (u₁ u₂ r₁ r₂ msk₀ : List Bool) (b : Bool) (C : List Bool) (st : CPRFState) :
    noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b (CPRFOp.constrain, C) st =
      if st.constrained.isNone && st.challenged.isNone && F₀.validPolicy κ C then do
        let csk₀ ← F₀.constrain κ msk₀ C
        let p₁ := F₀.evalPolicy κ C u₁
        let p₂ := F₀.evalPolicy κ C u₂
        let zeros := List.replicate (F₀.outLen κ) false
        let a₁ := if p₁ then r₁ else zeros
        let a₂ := if p₂ then r₂ else zeros
        let z := if !p₁ && !p₂ && (u₁ != u₂) then List.zipWith Bool.xor r₁ r₂ else zeros
        return (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀, { st with constrained := some C })
      else pure ([], st) := rfl

theorem noHitHandler_challenge (F₀ : ConstrainedPRF) (κ : ℕ)
    (u₁ u₂ r₁ r₂ msk₀ : List Bool) (b : Bool) (xStar : List Bool) (st : CPRFState) :
    noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b (CPRFOp.challenge, xStar) st =
      match st.constrained with
      | none => pure ([], st)
      | some C =>
        let freshOk := (xStar == u₁) || (xStar == u₂) || !st.queried.contains xStar
        if st.challenged.isNone && (xStar.length == F₀.inLen κ) &&
            freshOk && (F₀.evalPolicy κ C xStar == false) then
          let st' := { st with challenged := some xStar }
          if !b then
            let ans :=
              if xStar == u₁ then r₁ else if xStar == u₂ then r₂ else F₀.eval κ msk₀ xStar
            pure (ans, st')
          else do
            let y ← BitString.sampleList (F₀.outLen κ)
            return (y, st')
        else pure ([], st) := rfl

/-- Post-constrain exact agreement: once `st.constrained = some C` and `u₁, u₂ ∉ st.queried`,
`(cprfCounterexample F₀).preChallengeHandler` and `noHitHandler` coincide on all programs. -/
private lemma runWith_preChallenge_eq_noHit_of_constrained (F₀ : ConstrainedPRF) (κ : ℕ)
    {u₁ u₂ r₁ r₂ msk₀ : List Bool}
    (hu1 : u₁.length = F₀.inLen κ) (hu2 : u₂.length = F₀.inLen κ)
    (hr1 : r₁.length = F₀.outLen κ) (hr2 : r₂.length = F₀.outLen κ)
    (b : Bool) (prog : WordOracleComp CPRFOp Bool) (st : CPRFState)
    (hcon : st.constrained.isSome = true) (hq1 : u₁ ∉ st.queried) (hq2 : u₂ ∉ st.queried) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        (((cprfCounterexample F₀).preChallengeHandler κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
      prog st =
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
      prog st := by
  have hpres : ∀ q s, (s.constrained.isSome = true ∧ u₁ ∉ s.queried ∧ u₂ ∉ s.queried) →
      ∀ a s', (a, s') ∈ (ProbComp.eval
        (((cprfCounterexample F₀).preChallengeHandler κ
          (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s)).support →
      (s'.constrained.isSome = true ∧ u₁ ∉ s'.queried ∧ u₂ ∉ s'.queried) := by
    rintro ⟨op, arg⟩ s ⟨hcs, h1, h2⟩ a s' hmem
    change (a, s') ∈ (ProbComp.eval
      ((cprfCounterexample F₀).preChallengeHandler κ
        (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (op, arg) s)).support at hmem
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hcs
    cases op
    · simp only [ConstrainedPRF.preChallengeHandler_eval, hC, Option.isNone_some, Bool.false_and,
        Bool.false_eq_true, ite_false, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩; exact ⟨hcs, h1, h2⟩
    · simp only [ConstrainedPRF.preChallengeHandler_constrain, hC, Option.isNone_some,
        Bool.false_and, Bool.false_eq_true, ite_false, pmf_norm, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩; exact ⟨hcs, h1, h2⟩
    · simp only [ConstrainedPRF.preChallengeHandler_challenge, hC] at hmem
      split_ifs at hmem
      · simp only [pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; exact ⟨rfl, h1, h2⟩
      · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        obtain ⟨_, _, _, rfl⟩ := hmem; exact ⟨rfl, h1, h2⟩
      · simp only [pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; exact ⟨hcs, h1, h2⟩
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := fun q s => ProbComp.eval
      (((cprfCounterexample F₀).preChallengeHandler κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
    (oracle' := fun q s => ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
    (represent := id)
    (invariant := fun s : CPRFState =>
      s.constrained.isSome = true ∧ u₁ ∉ s.queried ∧ u₂ ∉ s.queried)
    (preserve := hpres)
    (step := by
      rintro ⟨op, arg⟩ s ⟨hcs, h1, h2⟩
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hcs
      have hid : (fun x : List Bool × CPRFState => (x.1, id x.2)) = id := rfl
      rw [hid, PMF.map_id]
      change ProbComp.eval
          ((cprfCounterexample F₀).preChallengeHandler κ
            (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (op, arg) s) =
        ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b (op, arg) s)
      cases op
      · simp [ConstrainedPRF.preChallengeHandler_eval, noHitHandler_eval, hC]
      · simp [ConstrainedPRF.preChallengeHandler_constrain, noHitHandler_constrain, hC]
      · simp only [ConstrainedPRF.preChallengeHandler_challenge, noHitHandler_challenge, hC,
          cprfCounterexample_inLen, cprfCounterexample_outLen, cprfCounterexample_evalPolicy,
          cprfCEval_pack F₀ κ hu1 hu2 hr1 hr2]
        have hfresh : (!s.queried.contains arg) =
            ((arg == u₁) || (arg == u₂) || !s.queried.contains arg) := by
          by_cases ha1 : (arg == u₁) = true
          · simp [beq_iff_eq.mp ha1, h1]
          · by_cases ha2 : (arg == u₂) = true
            · simp [beq_iff_eq.mp ha2, h2]
            · simp [Bool.eq_false_iff.mpr ha1, Bool.eq_false_iff.mpr ha2]
        rw [← hfresh])
    (program := prog) (s := st) (hs := ⟨hcon, hq1, hq2⟩)
  have hid : (fun x : Bool × CPRFState => (x.1, id x.2)) = id := rfl
  rw [hid, PMF.map_id] at hsim
  exact hsim

/-- Pre-constrain one-sided coupling bound: averaging over uniform `(u₁, u₂)`, `preChallengeHandler`
and `noHitHandler` differ by at most `2 * rem / 2 ^ F₀.inLen κ` on any `rem`-query program. -/
theorem preChallenge_noHit_one_sided (F₀ : ConstrainedPRF) (κ : ℕ)
    {r₁ r₂ msk₀ : List Bool} (hr1 : r₁.length = F₀.outLen κ) (hr2 : r₂.length = F₀.outLen κ)
    (b : Bool) (dir : Bool) (prog : WordOracleComp CPRFOp Bool) (rem : ℕ)
    (hqb : prog.IsQueryBounded rem) (st : CPRFState) (hcon : st.constrained = none) :
    (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
      ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
        if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then
          ((ProbOracleComp.runWith
            (fun q s => ProbComp.eval (if dir then
              ((cprfCounterexample F₀).preChallengeHandler κ
                (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
            else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
            prog st).map Prod.fst) true
        else 0) ≤
    (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
      ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
        if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then
          ((ProbOracleComp.runWith
            (fun q s => ProbComp.eval (if dir then
              (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s
            else ((cprfCounterexample F₀).preChallengeHandler κ
              (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
            prog st).map Prod.fst) true
        else 0) + (2 * rem : ℝ≥0∞) / 2 ^ F₀.inLen κ := by
  induction hqb generalizing st with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact le_self_add
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      have hstep_rw (f : List Bool → List Bool → CPRFOp × List Bool → StateT CPRFState ProbComp
          (List Bool)) (u₁ u₂ : List Bool) :
          ((ProbOracleComp.runWith (fun q s => ProbComp.eval ((f u₁ u₂ q).run s))
            (OracleComp.query (Sum.inl m) >>= cont) st).map Prod.fst) true =
          ∑' a, ProbComp.unifOracle m a *
            ((ProbOracleComp.runWith (fun q s => ProbComp.eval ((f u₁ u₂ q).run s))
              (cont a) st).map Prod.fst) true := by
        rw [ProbOracleComp.runWith_eq_run_interpret]
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.bind_apply,
          ← ProbOracleComp.runWith_eq_run_interpret]
      have hswap (F : List Bool → List Bool → Fin (m + 1) → ℝ≥0∞) :
          (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
            ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
              if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then
                ∑' a, ProbComp.unifOracle m a * F u₁ u₂ a
              else 0) =
          ∑' a, ProbComp.unifOracle m a *
            ∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
              ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then F u₁ u₂ a else 0 := by
        calc
          _ = ∑' u₁, ∑' u₂, ∑' a, BitString.uniformList (F₀.inLen κ) u₁ *
                (BitString.uniformList (F₀.inLen κ) u₂ *
                  (ProbComp.unifOracle m a *
                    if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then F u₁ u₂ a else 0)) := by
              congr 1; ext u₁
              rw [← ENNReal.tsum_mul_left]
              congr 1; ext u₂
              by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
              · simp only [ite_eq_left_iff.mpr (fun h => absurd hq h), ← ENNReal.tsum_mul_left]
              · simp only [ite_eq_right_iff.mpr (fun h => absurd h hq), mul_zero, tsum_zero]
          _ = ∑' u₁, ∑' a, ∑' u₂, BitString.uniformList (F₀.inLen κ) u₁ *
                (BitString.uniformList (F₀.inLen κ) u₂ *
                  (ProbComp.unifOracle m a *
                    if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then F u₁ u₂ a else 0)) := by
              congr 1; ext u₁; exact tsum_comm
          _ = ∑' a, ∑' u₁, ∑' u₂, BitString.uniformList (F₀.inLen κ) u₁ *
                (BitString.uniformList (F₀.inLen κ) u₂ *
                  (ProbComp.unifOracle m a *
                    if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then F u₁ u₂ a else 0)) := tsum_comm
          _ = _ := by
              congr 1; ext a
              rw [← ENNReal.tsum_mul_left]
              congr 1; ext u₁
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
              congr 1; ext u₂
              ring
      have hstep_l (u₁ u₂ : List Bool) := hstep_rw
        (fun u₁ u₂ q => if dir then
          (cprfCounterexample F₀).preChallengeHandler κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q
        else noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q) u₁ u₂
      have hstep_r (u₁ u₂ : List Bool) := hstep_rw
        (fun u₁ u₂ q => if dir then
          noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q
        else (cprfCounterexample F₀).preChallengeHandler κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q)
        u₁ u₂
      have hstep_l' (u₁ u₂ : List Bool) :
          ((ProbOracleComp.runWith
            (fun q s => ProbComp.eval (if dir then
              ((cprfCounterexample F₀).preChallengeHandler κ
                (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
            else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
            (OracleComp.query (Sum.inl m) >>= cont) st).map Prod.fst) true =
          ∑' a, ProbComp.unifOracle m a *
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval (if dir then
                ((cprfCounterexample F₀).preChallengeHandler κ
                  (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
              else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
              (cont a) st).map Prod.fst) true := by
        cases dir <;> simpa using hstep_l u₁ u₂
      have hstep_r' (u₁ u₂ : List Bool) :
          ((ProbOracleComp.runWith
            (fun q s => ProbComp.eval (if dir then
              (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s
            else ((cprfCounterexample F₀).preChallengeHandler κ
              (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
            (OracleComp.query (Sum.inl m) >>= cont) st).map Prod.fst) true =
          ∑' a, ProbComp.unifOracle m a *
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval (if dir then
                (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s
              else ((cprfCounterexample F₀).preChallengeHandler κ
                (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
              (cont a) st).map Prod.fst) true := by
        cases dir <;> simpa using hstep_r u₁ u₂
      simp only [hstep_l', hstep_r']
      rw [hswap, hswap]
      calc
        _ ≤ ∑' a, ProbComp.unifOracle m a *
              ((∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                  if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then
                    ((ProbOracleComp.runWith _ (cont a) st).map Prod.fst) true
                  else 0) + (2 * n : ℝ≥0∞) / 2 ^ F₀.inLen κ) :=
          tsum_le_tsum fun a => mul_le_mul_right (ih a st hcon) _
        _ = _ := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            Sum.elim_inl, add_zero]
    | inr req =>
      rcases req with ⟨op, arg⟩
      cases op with
      | eval =>
        by_cases hok : (st.challenged.isNone && (arg.length == F₀.inLen κ)) = true
        · have hok1 : st.challenged.isNone = true := (Bool.and_eq_true _ _).mp hok |>.1
          have hok2 : (arg.length == F₀.inLen κ) = true := (Bool.and_eq_true _ _).mp hok |>.2
          let st' : CPRFState := { st with queried := arg :: st.queried }
          have hcon' : st'.constrained = none := hcon
          have hstep_match (u₁ u₂ : List Bool)
              (hu1 : u₁.length = F₀.inLen κ) (hu2 : u₂.length = F₀.inLen κ)
              (hne1 : arg ≠ u₁) (hne2 : arg ≠ u₂) :
              (ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (CPRFOp.eval, arg)).run st) =
                PMF.pure (F₀.eval κ msk₀ arg, st')) ∧
              (ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b
                (CPRFOp.eval, arg)).run st) =
                PMF.pure (F₀.eval κ msk₀ arg, st')) := by
            have h1 : (arg == u₁) = false := beq_false_of_ne hne1
            have h2 : (arg == u₂) = false := beq_false_of_ne hne2
            constructor
            · change ProbComp.eval ((cprfCounterexample F₀).preChallengeHandler κ _ b _ st) = _
              simp only [ConstrainedPRF.preChallengeHandler_eval, hcon, Option.isNone_none,
                cprfCounterexample_inLen, hok1, hok2, Bool.and_self, ite_true,
                cprfCEval_pack F₀ κ hu1 hu2 hr1 hr2, h1, h2, Bool.false_eq_true, ite_false,
                pmf_norm, st']
            · change ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b _ st) = _
              simp only [noHitHandler, hcon, Option.isNone_none, hok1, hok2, Bool.and_self,
                ite_true, pmf_norm, st']
          have hbad_bound :
              (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                  if u₁ = arg ∨ u₂ = arg then (1 : ℝ≥0∞) else 0) ≤
              (2 : ℝ≥0∞) / 2 ^ F₀.inLen κ := by
            calc
              _ ≤ ∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                    ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                      ((if u₁ = arg then (1 : ℝ≥0∞) else 0) +
                        (if u₂ = arg then (1 : ℝ≥0∞) else 0)) := by
                refine tsum_le_tsum fun u₁ => mul_le_mul_right (tsum_le_tsum fun u₂ =>
                  mul_le_mul_right ?_ _) _
                by_cases h1 : u₁ = arg <;> by_cases h2 : u₂ = arg <;> simp [h1, h2]
              _ = (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                    if u₁ = arg then (1 : ℝ≥0∞) else 0) +
                  (∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                    if u₂ = arg then (1 : ℝ≥0∞) else 0) := by
                simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
              _ = BitString.uniformList (F₀.inLen κ) arg +
                  BitString.uniformList (F₀.inLen κ) arg := by
                have hsingle : (∑' u, BitString.uniformList (F₀.inLen κ) u *
                    if u = arg then (1 : ℝ≥0∞) else 0) =
                    BitString.uniformList (F₀.inLen κ) arg := by
                  rw [tsum_eq_single arg]
                  · simp
                  · intro u hu; simp [hu]
                rw [hsingle]
              _ ≤ (1 : ℝ≥0∞) / 2 ^ F₀.inLen κ + (1 : ℝ≥0∞) / 2 ^ F₀.inLen κ :=
                add_le_add (BitString.uniformList_apply_le _ _) (BitString.uniformList_apply_le _ _)
              _ = (2 : ℝ≥0∞) / 2 ^ F₀.inLen κ := by
                rw [← ENNReal.add_div, one_add_one_eq_two]
          have hsplit :
              (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                  if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then
                    ((ProbOracleComp.runWith
                      (fun q s => ProbComp.eval (if dir then
                        ((cprfCounterexample F₀).preChallengeHandler κ
                          (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                      else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                      (OracleComp.query (Sum.inr (CPRFOp.eval, arg)) >>= cont) st).map Prod.fst)
                      true
                  else 0) ≤
              (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                  if u₁ ∉ st'.queried ∧ u₂ ∉ st'.queried then
                    ((ProbOracleComp.runWith
                      (fun q s => ProbComp.eval (if dir then
                        ((cprfCounterexample F₀).preChallengeHandler κ
                          (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                      else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                      (cont (F₀.eval κ msk₀ arg)) st').map Prod.fst) true
                  else 0) +
              (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                  if u₁ = arg ∨ u₂ = arg then (1 : ℝ≥0∞) else 0) := by
            simp only [← tsum_add, ← mul_add]
            refine tsum_le_tsum fun u₁ => ?_
            by_cases hu1 : u₁ ∈ (BitString.uniformList (F₀.inLen κ)).support
            · refine mul_le_mul_right (tsum_le_tsum fun u₂ => ?_) _
              by_cases hu2 : u₂ ∈ (BitString.uniformList (F₀.inLen κ)).support
              · refine mul_le_mul_right ?_ _
                by_cases hhit : u₁ = arg ∨ u₂ = arg
                · simp only [hhit, ite_true]
                  refine le_trans ?_ le_add_self
                  by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
                  · rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]
                    exact PMF.coe_le_one _ _
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h hq)]
                    exact zero_le
                · push Not at hhit
                  have hqiff : (u₁ ∉ st.queried ∧ u₂ ∉ st.queried) ↔
                      (u₁ ∉ st'.queried ∧ u₂ ∉ st'.queried) := by
                    simp [st', List.mem_cons, hhit.1, hhit.2]
                  simp only [hhit, or_self, ite_false, add_zero, hqiff]
                  by_cases hq' : u₁ ∉ st'.queried ∧ u₂ ∉ st'.queried
                  · rw [ite_eq_left_iff.mpr (fun h => absurd hq' h),
                      ite_eq_left_iff.mpr (fun h => absurd hq' h)]
                    have hm := hstep_match u₁ u₂
                      (BitString.length_of_mem_support_uniformList hu1)
                      (BitString.length_of_mem_support_uniformList hu2)
                      (Ne.symm hhit.1) (Ne.symm hhit.2)
                    cases dir
                    · rw [ProbOracleComp.runWith_eq_run_interpret]
                      simp only [Bool.false_eq_true, ite_false, OracleComp.interpret_bind,
                        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                        PMF.monad_bind_eq_bind, PMF.map_bind,
                        ← ProbOracleComp.runWith_eq_run_interpret]
                      have hm2 := hm.2
                      dsimp only [StateT.run] at hm2 ⊢
                      rw [hm2, PMF.pure_bind]
                    · rw [ProbOracleComp.runWith_eq_run_interpret]
                      simp only [ite_true, OracleComp.interpret_bind, OracleComp.interpret_query,
                        OracleComp.sumHandler, StateT.run_bind, PMF.monad_bind_eq_bind,
                        PMF.map_bind, ← ProbOracleComp.runWith_eq_run_interpret]
                      have hm1 := hm.1
                      dsimp only [StateT.run] at hm1 ⊢
                      rw [hm1, PMF.pure_bind]
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h hq'),
                      ite_eq_right_iff.mpr (fun h => absurd h hq')]
              · rw [PMF.mem_support_iff, not_not] at hu2; simp [hu2]
            · rw [PMF.mem_support_iff, not_not] at hu1; simp [hu1]
          have hrhs_ge :
              (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                  if u₁ ∉ st'.queried ∧ u₂ ∉ st'.queried then
                    ((ProbOracleComp.runWith
                      (fun q s => ProbComp.eval (if dir then
                        (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s
                      else ((cprfCounterexample F₀).preChallengeHandler κ
                        (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
                      (cont (F₀.eval κ msk₀ arg)) st').map Prod.fst) true
                  else 0) ≤
              (∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                  if u₁ ∉ st.queried ∧ u₂ ∉ st.queried then
                    ((ProbOracleComp.runWith
                      (fun q s => ProbComp.eval (if dir then
                        (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s
                      else ((cprfCounterexample F₀).preChallengeHandler κ
                        (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
                      (OracleComp.query (Sum.inr (CPRFOp.eval, arg)) >>= cont) st).map Prod.fst)
                      true
                  else 0) := by
            refine tsum_le_tsum fun u₁ => ?_
            by_cases hu1 : u₁ ∈ (BitString.uniformList (F₀.inLen κ)).support
            · refine mul_le_mul_right (tsum_le_tsum fun u₂ => ?_) _
              by_cases hu2 : u₂ ∈ (BitString.uniformList (F₀.inLen κ)).support
              · refine mul_le_mul_right ?_ _
                by_cases hq' : u₁ ∉ st'.queried ∧ u₂ ∉ st'.queried
                · have hne1 : u₁ ≠ arg := fun h => hq'.1 (by simp [st', h])
                  have hne2 : u₂ ≠ arg := fun h => hq'.2 (by simp [st', h])
                  have hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried :=
                    ⟨fun h => hq'.1 (List.mem_cons_of_mem _ h),
                     fun h => hq'.2 (List.mem_cons_of_mem _ h)⟩
                  rw [ite_eq_left_iff.mpr (fun h => absurd hq' h),
                    ite_eq_left_iff.mpr (fun h => absurd hq h)]
                  have hm := hstep_match u₁ u₂
                    (BitString.length_of_mem_support_uniformList hu1)
                    (BitString.length_of_mem_support_uniformList hu2)
                    (Ne.symm hne1) (Ne.symm hne2)
                  cases dir
                  · conv_rhs => rw [ProbOracleComp.runWith_eq_run_interpret]
                    simp only [Bool.false_eq_true, ite_false, OracleComp.interpret_bind,
                      OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                      PMF.monad_bind_eq_bind, PMF.map_bind,
                      ← ProbOracleComp.runWith_eq_run_interpret]
                    have hm1 := hm.1
                    dsimp only [StateT.run] at hm1 ⊢
                    rw [hm1, PMF.pure_bind]
                  · conv_rhs => rw [ProbOracleComp.runWith_eq_run_interpret]
                    simp only [ite_true, OracleComp.interpret_bind, OracleComp.interpret_query,
                      OracleComp.sumHandler, StateT.run_bind, PMF.monad_bind_eq_bind,
                      PMF.map_bind, ← ProbOracleComp.runWith_eq_run_interpret]
                    have hm2 := hm.2
                    dsimp only [StateT.run] at hm2 ⊢
                    rw [hm2, PMF.pure_bind]
                · rw [ite_eq_right_iff.mpr (fun h => absurd h hq')]
                  exact zero_le
              · rw [PMF.mem_support_iff, not_not] at hu2; simp [hu2]
            · rw [PMF.mem_support_iff, not_not] at hu1; simp [hu1]
          calc
            _ ≤ _ := hsplit
            _ ≤ ((∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
                  ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
                    if u₁ ∉ st'.queried ∧ u₂ ∉ st'.queried then
                      ((ProbOracleComp.runWith
                        (fun q s => ProbComp.eval (if dir then
                          (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s
                        else ((cprfCounterexample F₀).preChallengeHandler κ
                          (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
                        (cont (F₀.eval κ msk₀ arg)) st').map Prod.fst) true
                    else 0) + (2 * n : ℝ≥0∞) / 2 ^ F₀.inLen κ) + (2 : ℝ≥0∞) / 2 ^ F₀.inLen κ :=
              add_le_add (ih (F₀.eval κ msk₀ arg) st' hcon') hbad_bound
            _ ≤ _ := by
              rw [add_assoc, ← ENNReal.add_div]
              have hnum : (2 * n : ℝ≥0∞) + 2 = (2 * (n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
              rw [hnum]
              exact add_le_add hrhs_ge le_rfl
        · -- Malformed eval query: both handlers return `([], st)` identically.
          have hmal (u₁ u₂ : List Bool) :
              (ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (CPRFOp.eval, arg)).run st) =
                PMF.pure ([], st)) ∧
              (ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b
                (CPRFOp.eval, arg)).run st) =
                PMF.pure ([], st)) := by
            have hokF : (st.challenged.isNone && (arg.length == F₀.inLen κ)) = false :=
              Bool.eq_false_iff.mpr hok
            constructor
            · change ProbComp.eval ((cprfCounterexample F₀).preChallengeHandler κ _ b _ st) = _
              simp only [ConstrainedPRF.preChallengeHandler_eval, hcon, Option.isNone_none,
                Bool.true_and, cprfCounterexample_inLen, hokF, Bool.false_eq_true, ite_false,
                pmf_norm]
            · change ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b _ st) = _
              simp only [noHitHandler, hcon, Option.isNone_none, Bool.true_and, hokF,
                Bool.false_eq_true, ite_false, pmf_norm]
          have hstep (u₁ u₂ : List Bool) (d : Bool) :
              ((ProbOracleComp.runWith
                (fun q s => ProbComp.eval (if d then
                  ((cprfCounterexample F₀).preChallengeHandler κ
                    (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                (OracleComp.query (Sum.inr (CPRFOp.eval, arg)) >>= cont) st).map Prod.fst) true =
              ((ProbOracleComp.runWith
                (fun q s => ProbComp.eval (if d then
                  ((cprfCounterexample F₀).preChallengeHandler κ
                    (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                (cont []) st).map Prod.fst) true := by
            cases d
            · rw [ProbOracleComp.runWith_eq_run_interpret]
              simp only [Bool.false_eq_true, ite_false, OracleComp.interpret_bind,
                OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                PMF.monad_bind_eq_bind, PMF.map_bind, ← ProbOracleComp.runWith_eq_run_interpret]
              have hm := (hmal u₁ u₂).2
              dsimp only [StateT.run] at hm ⊢
              rw [hm, PMF.pure_bind]
            · rw [ProbOracleComp.runWith_eq_run_interpret]
              simp only [ite_true, OracleComp.interpret_bind, OracleComp.interpret_query,
                OracleComp.sumHandler, StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
                ← ProbOracleComp.runWith_eq_run_interpret]
              have hm := (hmal u₁ u₂).1
              dsimp only [StateT.run] at hm ⊢
              rw [hm, PMF.pure_bind]
          calc
            _ = _ := by
              congr 1; ext u₁; congr 1; congr 1; ext u₂; congr 1
              by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
              · rw [ite_eq_left_iff.mpr (fun h => absurd hq h),
                  ite_eq_left_iff.mpr (fun h => absurd hq h)]
                exact hstep u₁ u₂ dir
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hq),
                  ite_eq_right_iff.mpr (fun h => absurd h hq)]
            _ ≤ _ + (2 * n : ℝ≥0∞) / 2 ^ F₀.inLen κ := ih [] st hcon
            _ ≤ _ + (2 * (n + 1 : ℕ) : ℝ≥0∞) / 2 ^ F₀.inLen κ := by
              refine add_le_add (le_of_eq ?_) ?_
              · congr 1; ext u₁; congr 1; congr 1; ext u₂; congr 1
                by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
                · rw [ite_eq_left_iff.mpr (fun h => absurd hq h),
                    ite_eq_left_iff.mpr (fun h => absurd hq h)]
                  have hs := (hstep u₁ u₂ (!dir)).symm
                  cases dir <;> simpa using hs
                · rw [ite_eq_right_iff.mpr (fun h => absurd h hq),
                    ite_eq_right_iff.mpr (fun h => absurd h hq)]
              · exact ENNReal.div_le_div_right
                  (by exact_mod_cast (by omega : 2 * n ≤ 2 * (n + 1))) _
      | constrain =>
        by_cases hok : (st.challenged.isNone && F₀.validPolicy κ arg) = true
        · have hok1 : st.challenged.isNone = true := (Bool.and_eq_true _ _).mp hok |>.1
          have hok2 : F₀.validPolicy κ arg = true := (Bool.and_eq_true _ _).mp hok |>.2
          -- Both handlers behave identically on `.constrain`, and after `.constrain` they agree
          -- identically by `runWith_preChallenge_eq_noHit_of_constrained`!
          refine le_trans (le_of_eq ?_) le_self_add
          refine tsum_congr fun u₁ => ?_
          by_cases hu1 : u₁ ∈ (BitString.uniformList (F₀.inLen κ)).support
          · congr 1; refine tsum_congr fun u₂ => ?_
            by_cases hu2 : u₂ ∈ (BitString.uniformList (F₀.inLen κ)).support
            · congr 1
              by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
              · rw [ite_eq_left_iff.mpr (fun h => absurd hq h),
                  ite_eq_left_iff.mpr (fun h => absurd hq h)]
                have hlu1 := BitString.length_of_mem_support_uniformList hu1
                have hlu2 := BitString.length_of_mem_support_uniformList hu2
                have hstep_eq :
                    ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                      (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (CPRFOp.constrain, arg)).run st) =
                    ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b
                      (CPRFOp.constrain, arg)).run st) := by
                  change ProbComp.eval ((cprfCounterexample F₀).preChallengeHandler κ _ b _ st) =
                    ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b _ st)
                  simp only [ConstrainedPRF.preChallengeHandler_constrain, noHitHandler_constrain,
                    hcon, Option.isNone_none, cprfCounterexample_validPolicy, hok1, hok2,
                    Bool.and_self, ite_true,
                    cprfCConstrain_pack F₀ κ hlu1 hlu2 hr1 hr2, pmf_norm, PMF.bind_bind,
                    PMF.pure_bind]
                rw [ProbOracleComp.runWith_eq_run_interpret,
                  ProbOracleComp.runWith_eq_run_interpret]
                simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
                  OracleComp.sumHandler, StateT.run_bind, PMF.monad_bind_eq_bind,
                  PMF.map_bind, ← ProbOracleComp.runWith_eq_run_interpret]
                have hstep_both :
                    (ProbComp.eval (if dir then
                      ((cprfCounterexample F₀).preChallengeHandler κ
                        (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (CPRFOp.constrain, arg)).run st
                    else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b (CPRFOp.constrain, arg)).run st)) =
                    (ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b
                      (CPRFOp.constrain, arg)).run st)) := by
                  cases dir
                  · simp only [Bool.false_eq_true, ite_false]
                  · simp only [ite_true, hstep_eq]
                have hstep_other :
                    (ProbComp.eval (if dir then
                      (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b (CPRFOp.constrain, arg)).run st
                    else ((cprfCounterexample F₀).preChallengeHandler κ
                      (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (CPRFOp.constrain, arg)).run st)) =
                    (ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b
                      (CPRFOp.constrain, arg)).run st)) := by
                  cases dir
                  · simp only [Bool.false_eq_true, ite_false, hstep_eq]
                  · simp only [ite_true]
                dsimp only [StateT.run] at hstep_both hstep_other ⊢
                rw [hstep_both, hstep_other]
                congr 1
                refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨csk, st'⟩ hmem => ?_
                have hst'_eq : st' = { st with constrained := some arg } := by
                  change (csk, st') ∈ (ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b
                    (CPRFOp.constrain, arg) st)).support at hmem
                  simp only [noHitHandler, hcon, Option.isNone_none, hok1, hok2, Bool.and_self,
                    ite_true, pmf_norm, PMF.mem_support_bind_iff,
                    PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
                  obtain ⟨_, _, _, rfl⟩ := hmem; rfl
                subst hst'_eq
                have hpost := runWith_preChallenge_eq_noHit_of_constrained F₀ κ (msk₀ := msk₀)
                  hlu1 hlu2 hr1 hr2 b (cont csk) { st with constrained := some arg } rfl hq.1 hq.2
                dsimp only [StateT.run] at hpost
                cases dir
                · simp only [Bool.false_eq_true, ite_false, hpost]
                · simp only [ite_true, hpost]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hq),
                  ite_eq_right_iff.mpr (fun h => absurd h hq)]
            · rw [PMF.mem_support_iff, not_not] at hu2; simp [hu2]
          · rw [PMF.mem_support_iff, not_not] at hu1; simp [hu1]
        · have hmal (u₁ u₂ : List Bool) :
              (ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (CPRFOp.constrain, arg)).run st) =
                PMF.pure ([], st)) ∧
              (ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b
                (CPRFOp.constrain, arg)).run st) =
                PMF.pure ([], st)) := by
            have hokF := Bool.eq_false_iff.mpr hok
            constructor
            · change ProbComp.eval ((cprfCounterexample F₀).preChallengeHandler κ _ b _ st) = _
              simp only [ConstrainedPRF.preChallengeHandler_constrain, hcon, Option.isNone_none,
                Bool.true_and, cprfCounterexample_validPolicy, hokF, Bool.false_eq_true, ite_false,
                pmf_norm]
            · change ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b _ st) = _
              simp only [noHitHandler, hcon, Option.isNone_none, Bool.true_and, hokF,
                Bool.false_eq_true, ite_false, pmf_norm]
          have hstep (u₁ u₂ : List Bool) (d : Bool) :
              ((ProbOracleComp.runWith
                (fun q s => ProbComp.eval (if d then
                  ((cprfCounterexample F₀).preChallengeHandler κ
                    (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                (OracleComp.query (Sum.inr (CPRFOp.constrain, arg)) >>= cont) st).map Prod.fst)
                true =
              ((ProbOracleComp.runWith
                (fun q s => ProbComp.eval (if d then
                  ((cprfCounterexample F₀).preChallengeHandler κ
                    (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
                else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
                (cont []) st).map Prod.fst) true := by
            cases d
            · rw [ProbOracleComp.runWith_eq_run_interpret]
              simp only [Bool.false_eq_true, ite_false, OracleComp.interpret_bind,
                OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                PMF.monad_bind_eq_bind, PMF.map_bind, ← ProbOracleComp.runWith_eq_run_interpret]
              have hm := (hmal u₁ u₂).2
              dsimp only [StateT.run] at hm ⊢
              rw [hm, PMF.pure_bind]
            · rw [ProbOracleComp.runWith_eq_run_interpret]
              simp only [ite_true, OracleComp.interpret_bind, OracleComp.interpret_query,
                OracleComp.sumHandler, StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
                ← ProbOracleComp.runWith_eq_run_interpret]
              have hm := (hmal u₁ u₂).1
              dsimp only [StateT.run] at hm ⊢
              rw [hm, PMF.pure_bind]
          calc
            _ = _ := by
              congr 1; ext u₁; congr 1; congr 1; ext u₂; congr 1
              by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
              · rw [ite_eq_left_iff.mpr (fun h => absurd hq h),
                  ite_eq_left_iff.mpr (fun h => absurd hq h)]
                exact hstep u₁ u₂ dir
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hq),
                  ite_eq_right_iff.mpr (fun h => absurd h hq)]
            _ ≤ _ + (2 * n : ℝ≥0∞) / 2 ^ F₀.inLen κ := ih [] st hcon
            _ ≤ _ + (2 * (n + 1 : ℕ) : ℝ≥0∞) / 2 ^ F₀.inLen κ := by
              refine add_le_add (le_of_eq ?_) ?_
              · congr 1; ext u₁; congr 1; congr 1; ext u₂; congr 1
                by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
                · rw [ite_eq_left_iff.mpr (fun h => absurd hq h),
                    ite_eq_left_iff.mpr (fun h => absurd hq h)]
                  have hs := (hstep u₁ u₂ (!dir)).symm
                  cases dir <;> simpa using hs
                · rw [ite_eq_right_iff.mpr (fun h => absurd h hq),
                    ite_eq_right_iff.mpr (fun h => absurd h hq)]
              · exact ENNReal.div_le_div_right
                  (by exact_mod_cast (by omega : 2 * n ≤ 2 * (n + 1))) _
      | challenge =>
        -- Since `st.constrained = none`, both handlers return `([], st)`.
        have hstep (u₁ u₂ : List Bool) (d : Bool) :
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval (if d then
                ((cprfCounterexample F₀).preChallengeHandler κ
                  (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
              else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
              (OracleComp.query (Sum.inr (CPRFOp.challenge, arg)) >>= cont) st).map Prod.fst)
              true =
            ((ProbOracleComp.runWith
              (fun q s => ProbComp.eval (if d then
                ((cprfCounterexample F₀).preChallengeHandler κ
                  (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s
              else (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b q).run s))
              (cont []) st).map Prod.fst) true := by
          cases d
          · have hno : ProbComp.eval ((noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b
                (CPRFOp.challenge, arg)).run st) = PMF.pure ([], st) := by
              change ProbComp.eval (noHitHandler F₀ κ u₁ u₂ r₁ r₂ msk₀ b _ st) = _
              simp [noHitHandler, hcon, pmf_norm]
            rw [ProbOracleComp.runWith_eq_run_interpret]
            simp only [Bool.false_eq_true, ite_false, OracleComp.interpret_bind,
              OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
              PMF.monad_bind_eq_bind, PMF.map_bind, ← ProbOracleComp.runWith_eq_run_interpret]
            dsimp only [StateT.run] at hno ⊢
            rw [hno, PMF.pure_bind]
          · have hno : ProbComp.eval (((cprfCounterexample F₀).preChallengeHandler κ
                (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b (CPRFOp.challenge, arg)).run st) =
                PMF.pure ([], st) := by
              change ProbComp.eval ((cprfCounterexample F₀).preChallengeHandler κ _ b _ st) = _
              simp [ConstrainedPRF.preChallengeHandler_challenge, hcon, pmf_norm]
            rw [ProbOracleComp.runWith_eq_run_interpret]
            simp only [ite_true, OracleComp.interpret_bind, OracleComp.interpret_query,
              OracleComp.sumHandler, StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
              ← ProbOracleComp.runWith_eq_run_interpret]
            dsimp only [StateT.run] at hno ⊢
            rw [hno, PMF.pure_bind]
        calc
          _ = _ := by
            congr 1; ext u₁; congr 1; congr 1; ext u₂; congr 1
            by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
            · rw [ite_eq_left_iff.mpr (fun h => absurd hq h),
                ite_eq_left_iff.mpr (fun h => absurd hq h)]
              exact hstep u₁ u₂ dir
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hq),
                ite_eq_right_iff.mpr (fun h => absurd h hq)]
          _ ≤ _ + (2 * n : ℝ≥0∞) / 2 ^ F₀.inLen κ := ih [] st hcon
          _ ≤ _ + (2 * (n + 1 : ℕ) : ℝ≥0∞) / 2 ^ F₀.inLen κ := by
            refine add_le_add (le_of_eq ?_) ?_
            · congr 1; ext u₁; congr 1; congr 1; ext u₂; congr 1
              by_cases hq : u₁ ∉ st.queried ∧ u₂ ∉ st.queried
              · rw [ite_eq_left_iff.mpr (fun h => absurd hq h),
                  ite_eq_left_iff.mpr (fun h => absurd hq h)]
                have hs := (hstep u₁ u₂ (!dir)).symm
                cases dir <;> simpa using hs
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hq),
                  ite_eq_right_iff.mpr (fun h => absurd h hq)]
            · exact ENNReal.div_le_div_right (by exact_mod_cast (by omega : 2 * n ≤ 2 * (n + 1))) _

/-- State of the single pre-challenge reduction adversary `cprfPreSimAdv`: tracks whether
`.constrain` has succeeded (storing `(C, u₁, u₂, z')`) and whether `.challenge` has succeeded. -/
abbrev PreSimData : Type :=
  List Bool × List Bool × List Bool × List Bool

private abbrev encPreSimData : PreSimData ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits encBits))

/-- Full state of `preSimHandler`: optional cached constrain payload `PreSimData` paired with a
boolean recording whether the single challenge query has already been issued. -/
abbrev PreSimState : Type :=
  Option PreSimData × Bool

private abbrev encPreSimState : PreSimState ↪ List Bool :=
  encPair (encOption encPreSimData) encBool

/-- Open stateful handler simulating `noHitHandler` using `F₀`'s pre-challenge oracle. -/
@[expose] noncomputable def preSimHandler (F₀ : ConstrainedPRF) (κ : ℕ) (cskCap : ℕ → List Bool → ℕ)
    (req : CPRFOp × List Bool) : StateT PreSimState (WordOracleComp CPRFOp) (List Bool) :=
  fun (optData, hasCh) =>
  match req.1 with
  | .eval =>
    match optData with
    | none =>
      if !hasCh && (req.2.length == F₀.inLen κ) then do
        let y ← List.take (F₀.outLen κ) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.eval, req.2)
        return (y, (none, hasCh))
      else
        pure ([], (none, hasCh))
    | some data => pure ([], (some data, hasCh))
  | .constrain =>
    match optData with
    | none =>
      if !hasCh && F₀.validPolicy κ req.2 then do
        let csk₀ ← List.take (cskCap κ req.2) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.constrain, req.2)
        let u₁ ← ProbOracleComp.sample (BitString.sampleList (F₀.inLen κ))
        let u₂ ← ProbOracleComp.sample (BitString.sampleList (F₀.inLen κ))
        let a₁' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen κ))
        let a₂' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen κ))
        let z' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen κ))
        let p₁ := F₀.evalPolicy κ req.2 u₁
        let p₂ := F₀.evalPolicy κ req.2 u₂
        let zeros := List.replicate (F₀.outLen κ) false
        let a₁ := if p₁ then a₁' else zeros
        let a₂ := if p₂ then a₂' else zeros
        let z := if !p₁ && !p₂ && (u₁ != u₂) then z' else zeros
        return (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀, (some (req.2, u₁, u₂, z'), hasCh))
      else
        pure ([], (none, hasCh))
    | some data => pure ([], (some data, hasCh))
  | .challenge =>
    match optData with
    | none => pure ([], (none, hasCh))
    | some (C, u₁, u₂, z') =>
      if !hasCh && (req.2.length == F₀.inLen κ) && (F₀.evalPolicy κ C req.2 == false) then
        if (req.2 == u₁) || (req.2 == u₂) then do
          let y ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen κ))
          return (y, (some (C, u₁, u₂, z'), true))
        else do
          let y ← List.take (F₀.outLen κ) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.challenge, req.2)
          return (y, (some (C, u₁, u₂, z'), !y.isEmpty))
      else
        pure ([], (some (C, u₁, u₂, z'), hasCh))

theorem preSimHandler_eval (F₀ : ConstrainedPRF) (κ : ℕ) (cskCap : ℕ → List Bool → ℕ)
    (arg : List Bool) (optData : Option PreSimData) (hasCh : Bool) :
    preSimHandler F₀ κ cskCap (CPRFOp.eval, arg) (optData, hasCh) =
      match optData with
      | none =>
        if !hasCh && (arg.length == F₀.inLen κ) then do
          let y ← List.take (F₀.outLen κ) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.eval, arg)
          return (y, (none, hasCh))
        else pure ([], (none, hasCh))
      | some data => pure ([], (some data, hasCh)) := rfl

theorem preSimHandler_constrain (F₀ : ConstrainedPRF) (κ : ℕ) (cskCap : ℕ → List Bool → ℕ)
    (arg : List Bool) (optData : Option PreSimData) (hasCh : Bool) :
    preSimHandler F₀ κ cskCap (CPRFOp.constrain, arg) (optData, hasCh) =
      match optData with
      | none =>
        if !hasCh && F₀.validPolicy κ arg then do
          let csk₀ ← List.take (cskCap κ arg) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.constrain, arg)
          let u₁ ← ProbOracleComp.sample (BitString.sampleList (F₀.inLen κ))
          let u₂ ← ProbOracleComp.sample (BitString.sampleList (F₀.inLen κ))
          let a₁' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen κ))
          let a₂' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen κ))
          let z' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen κ))
          let p₁ := F₀.evalPolicy κ arg u₁
          let p₂ := F₀.evalPolicy κ arg u₂
          let zeros := List.replicate (F₀.outLen κ) false
          let a₁ := if p₁ then a₁' else zeros
          let a₂ := if p₂ then a₂' else zeros
          let z := if !p₁ && !p₂ && (u₁ != u₂) then z' else zeros
          return (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀, (some (arg, u₁, u₂, z'), hasCh))
        else pure ([], (none, hasCh))
      | some data => pure ([], (some data, hasCh)) := rfl

theorem preSimHandler_challenge (F₀ : ConstrainedPRF) (κ : ℕ) (cskCap : ℕ → List Bool → ℕ)
    (arg : List Bool) (optData : Option PreSimData) (hasCh : Bool) :
    preSimHandler F₀ κ cskCap (CPRFOp.challenge, arg) (optData, hasCh) =
      match optData with
      | none => pure ([], (none, hasCh))
      | some (C, u₁, u₂, z') =>
        if !hasCh && (arg.length == F₀.inLen κ) && (F₀.evalPolicy κ C arg == false) then
          if (arg == u₁) || (arg == u₂) then do
            let y ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen κ))
            return (y, (some (C, u₁, u₂, z'), true))
          else do
            let y ← List.take (F₀.outLen κ) <$>
              ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
                (CPRFOp.challenge, arg)
            return (y, (some (C, u₁, u₂, z'), !y.isEmpty))
        else pure ([], (some (C, u₁, u₂, z'), hasCh)) := rfl

/-- Pre-challenge reduction adversary against `F₀`. -/
@[expose] noncomputable def cprfPreSimAdv (F₀ : ConstrainedPRF) (cskCap : ℕ → List Bool → ℕ)
    (adv : ℕ → List Bool → WordOracleComp CPRFOp Bool) (κ : ℕ) (aux : List Bool) :
    WordOracleComp CPRFOp Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (preSimHandler F₀ κ cskCap)) (adv κ aux)).run (none, false)

theorem runWith_cprfPreSimAdv {State : Type}
    (oracle : CPRFOp × List Bool → State → PMF (List Bool × State))
    (F₀ : ConstrainedPRF) (cskCap : ℕ → List Bool → ℕ)
    (adv : ℕ → List Bool → WordOracleComp CPRFOp Bool) (κ : ℕ) (aux : List Bool)
    (st : State) :
    (ProbOracleComp.runWith oracle (cprfPreSimAdv F₀ cskCap adv κ aux) st).map Prod.fst =
    (ProbOracleComp.runWith
      (fun q (p : PreSimState × State) =>
        (ProbOracleComp.runWith oracle
          ((preSimHandler F₀ κ cskCap q).run p.1) p.2).map
            fun ⟨⟨a, s1'⟩, s2'⟩ => (a, s1', s2'))
      (adv κ aux) ((none, false), st)).map Prod.fst := by
  unfold cprfPreSimAdv
  rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_map, StateT.run_map,
    PMF.monad_map_eq_map, PMF.map_comp, ← ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_run_interpret, PMF.map_comp]
  rfl

theorem isOraclePPT_cprfPreSimAdv (F₀ : ConstrainedPRF)
    (cskCap : ℕ → List Bool → ℕ)
    (hcap_pt : ComputableInPolyTime (fun p : ℕ × List Bool => cskCap p.1 p.2)
      (encPair encUnary encBits) encUnary)
    {adv : ℕ → List Bool → WordOracleComp CPRFOp Bool}
    (hadv : IsOraclePPT encBool adv) :
    IsOraclePPT encBool (cprfPreSimAdv F₀ cskCap adv) := by
  let encCaller := encPair encUnary encBits
  let encArg := encHandlerCall encCaller (encFinEnum CPRFOp) encPreSimState
  let encRet := encPair encBits encPreSimState
  have hhandler : IsOraclePPTOn (Operation := CPRFOp) encArg encRet
      (fun ⟨caller, req, st⟩ => preSimHandler F₀ caller.1 cskCap req st) := by
    have hκ : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.1.1)
        encArg encUnary := by polytime
    have hop : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.2.1.1)
        encArg (encFinEnum CPRFOp) := by polytime
    have harg : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.2.1.2)
        encArg encBits := by polytime
    have hst : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.2.2)
        encArg encPreSimState := by polytime
    have hopt : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.2.2.1)
        encArg (encOption encPreSimData) :=
      (ComputableInPolyTime.fst _ encBool).comp hst
    have hch : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.2.2.2)
        encArg encBool :=
      (ComputableInPolyTime.snd _ encBool).comp hst
    have hn := F₀.inLen_polyTime.comp hκ
    have hm := F₀.outLen_polyTime.comp hκ
    have hisNone : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.2.2.1.isNone)
        encArg encBool := by
      convert ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hopt) using 1
      funext p; cases h : p.2.2.1 <;> simp [h]
    have hargLen : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.2.1.2.length)
        encArg encUnary :=
      (ComputableInPolyTime.length_list encBool).comp
        ((bits_encList_polyTime encBool).1.comp harg)
    have hlenEq := ComputableInPolyTime.unary_beq hargLen hn
    have hnoop : IsOraclePPTOn (Operation := CPRFOp) encArg encRet
        (fun p => pure ([], p.2.2)) :=
      ((ComputableInPolyTime.const (encIn := encArg) (encOut := encBits) []).prod
        hst).isPPTOn.isOraclePPTOn
    -- Eval branch
    have hevCond := ComputableInPolyTime.bool_and.comp
      (hisNone.prod (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_not.comp hch).prod hlenEq)))
    have hevQ : IsOraclePPTOn (Operation := CPRFOp) encArg encBits
        (fun p => List.take (F₀.outLen p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.eval, p.2.1.2)) :=
      IsOraclePPTOn.query_take CPRFOp.eval harg hm
    have hevYes : IsOraclePPTOn (Operation := CPRFOp) encArg encRet
        (fun p => do
          let y ← List.take (F₀.outLen p.1.1) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.eval, p.2.1.2)
          pure (y, (none, p.2.2.2))) := by
      have hmap : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState) × List Bool =>
            (q.2, (none, q.1.2.2.2))) (encPair encArg encBits) encRet :=
        (ComputableInPolyTime.snd encArg encBits).prod
          ((ComputableInPolyTime.const (encIn := encPair encArg encBits)
            (encOut := encOption encPreSimData) none).prod
            (hch.comp (ComputableInPolyTime.fst encArg encBits)))
      simpa only [bind_pure_comp] using hevQ.map_with hmap
    have hevBranch := IsOraclePPTOn.cond hevCond hevYes hnoop
    -- Constrain branch
    have hconCond := ComputableInPolyTime.bool_and.comp
      (hisNone.prod (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_not.comp hch).prod
          (F₀.validPolicy_polyTime.comp (hκ.prod harg)))))
    have hconQ : IsOraclePPTOn (Operation := CPRFOp) encArg encBits
        (fun p => List.take (cskCap p.1.1 p.2.1.2) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.constrain, p.2.1.2)) :=
      IsOraclePPTOn.query_take CPRFOp.constrain harg (hcap_pt.comp (hκ.prod harg))
    let conRestFn :
        ((ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState) → List Bool →
          WordOracleComp CPRFOp (List Bool × PreSimState) := fun p csk₀ => do
      let u₁ ← ProbOracleComp.sample (BitString.sampleList (F₀.inLen p.1.1))
      let u₂ ← ProbOracleComp.sample (BitString.sampleList (F₀.inLen p.1.1))
      let a₁' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen p.1.1))
      let a₂' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen p.1.1))
      let z' ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen p.1.1))
      let p₁ := F₀.evalPolicy p.1.1 p.2.1.2 u₁
      let p₂ := F₀.evalPolicy p.1.1 p.2.1.2 u₂
      let zeros := List.replicate (F₀.outLen p.1.1) false
      let a₁ := if p₁ then a₁' else zeros
      let a₂ := if p₂ then a₂' else zeros
      let z := if !p₁ && !p₂ && (u₁ != u₂) then z' else zeros
      pure (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀, (some (p.2.1.2, u₁, u₂, z'), p.2.2.2))
    have hconRest : IsOraclePPTOn (Operation := CPRFOp) (encPair encArg encBits) encRet
        (fun q => conRestFn q.1 q.2) := by
      let encB0 := encPair encArg encBits
      let encB1 := encPair encB0 encBits
      let encB2 := encPair encB1 encBits
      let encB3 := encPair encB2 encBits
      let encB4 := encPair encB3 encBits
      let encB5 := encPair encB4 encBits
      have hs1 : IsPPTOn encB0 encBits (fun q => BitString.sampleList (F₀.inLen q.1.1.1)) :=
        isPPTOn_sampleList.preprocess (hn.comp (ComputableInPolyTime.fst encArg encBits))
      have hs2 : IsPPTOn encB1 encBits (fun q => BitString.sampleList (F₀.inLen q.1.1.1.1)) :=
        isPPTOn_sampleList.preprocess
          (hn.comp ((ComputableInPolyTime.fst encArg encBits).comp
            (ComputableInPolyTime.fst encB0 encBits)))
      have hs3 : IsPPTOn encB2 encBits
          (fun q => BitString.sampleList (F₀.outLen q.1.1.1.1.1)) :=
        isPPTOn_sampleList.preprocess
          (hm.comp (((ComputableInPolyTime.fst encArg encBits).comp
            (ComputableInPolyTime.fst encB0 encBits)).comp
            (ComputableInPolyTime.fst encB1 encBits)))
      have hs4 : IsPPTOn encB3 encBits
          (fun q => BitString.sampleList (F₀.outLen q.1.1.1.1.1.1)) :=
        isPPTOn_sampleList.preprocess
          (hm.comp ((((ComputableInPolyTime.fst encArg encBits).comp
            (ComputableInPolyTime.fst encB0 encBits)).comp
            (ComputableInPolyTime.fst encB1 encBits)).comp
            (ComputableInPolyTime.fst encB2 encBits)))
      have hs5 : IsPPTOn encB4 encBits
          (fun q => BitString.sampleList (F₀.outLen q.1.1.1.1.1.1.1)) :=
        isPPTOn_sampleList.preprocess
          (hm.comp (((((ComputableInPolyTime.fst encArg encBits).comp
            (ComputableInPolyTime.fst encB0 encBits)).comp
            (ComputableInPolyTime.fst encB1 encBits)).comp
            (ComputableInPolyTime.fst encB2 encBits)).comp
            (ComputableInPolyTime.fst encB3 encBits)))
      have hf5 : ComputableInPolyTime (fun q => q.1.1.1.1.1.1) encB5 encArg :=
        ((((ComputableInPolyTime.fst encArg encBits).comp
          (ComputableInPolyTime.fst encB0 encBits)).comp
          (ComputableInPolyTime.fst encB1 encBits)).comp
          (ComputableInPolyTime.fst encB2 encBits)).comp
          (ComputableInPolyTime.fst encB3 encBits) |>.comp
          (ComputableInPolyTime.fst encB4 encBits)
      have hcsk0_5 : ComputableInPolyTime (fun q => q.1.1.1.1.1.2) encB5 encBits :=
        (ComputableInPolyTime.snd encArg encBits).comp
          ((((ComputableInPolyTime.fst encB0 encBits).comp
            (ComputableInPolyTime.fst encB1 encBits)).comp
            (ComputableInPolyTime.fst encB2 encBits)).comp
            (ComputableInPolyTime.fst encB3 encBits) |>.comp
            (ComputableInPolyTime.fst encB4 encBits))
      have hu1_5 : ComputableInPolyTime (fun q => q.1.1.1.1.2) encB5 encBits :=
        (ComputableInPolyTime.snd encB0 encBits).comp
          (((ComputableInPolyTime.fst encB1 encBits).comp
            (ComputableInPolyTime.fst encB2 encBits)).comp
            (ComputableInPolyTime.fst encB3 encBits) |>.comp
            (ComputableInPolyTime.fst encB4 encBits))
      have hu2_5 : ComputableInPolyTime (fun q => q.1.1.1.2) encB5 encBits :=
        (ComputableInPolyTime.snd encB1 encBits).comp
          ((ComputableInPolyTime.fst encB2 encBits).comp
            (ComputableInPolyTime.fst encB3 encBits) |>.comp
            (ComputableInPolyTime.fst encB4 encBits))
      have ha1p_5 : ComputableInPolyTime (fun q => q.1.1.2) encB5 encBits :=
        (ComputableInPolyTime.snd encB2 encBits).comp
          ((ComputableInPolyTime.fst encB3 encBits).comp
            (ComputableInPolyTime.fst encB4 encBits))
      have ha2p_5 : ComputableInPolyTime (fun q => q.1.2) encB5 encBits :=
        (ComputableInPolyTime.snd encB3 encBits).comp (ComputableInPolyTime.fst encB4 encBits)
      have hzp_5 : ComputableInPolyTime (fun q => q.2) encB5 encBits :=
        ComputableInPolyTime.snd encB4 encBits
      have hκ5 := hκ.comp hf5
      have hC5 := harg.comp hf5
      have hch5 := hch.comp hf5
      have hm5 := hm.comp hf5
      have hp1 := F₀.evalPolicy_polyTime.comp (hκ5.prod (hC5.prod hu1_5))
      have hp2 := F₀.evalPolicy_polyTime.comp (hκ5.prod (hC5.prod hu2_5))
      have hzeros := (ComputableInPolyTime.bitsReplicate false).comp hm5
      have ha1 := ComputableInPolyTime.ite' hp1 ha1p_5 hzeros
      have ha2 := ComputableInPolyTime.ite' hp2 ha2p_5 hzeros
      have hneq : ComputableInPolyTime (fun q => q.1.1.1.1.2 != q.1.1.1.2) encB5 encBool := by
        have heq : ComputableInPolyTime (fun q => q.1.1.1.1.2 == q.1.1.1.2) encB5 encBool := by
          convert ComputableInPolyTime.decide_eq' hu1_5 hu2_5 using 1
          funext q; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
        convert ComputableInPolyTime.bool_not.comp heq using 1
        funext q; simp [bne]
      have hzCond := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_not.comp hp1).prod
            (ComputableInPolyTime.bool_not.comp hp2))).prod hneq)
      have hz := ComputableInPolyTime.ite' hzCond hzp_5 hzeros
      have houtBits := ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend
            (ComputableInPolyTime.bitsAppend
              (ComputableInPolyTime.bitsAppend hu1_5 hu2_5) ha1) ha2) hz) hcsk0_5
      have houtSt := ((ComputableInPolyTime.optionSome _).comp
        (hC5.prod (hu1_5.prod (hu2_5.prod hzp_5)))).prod hch5
      have hppt : IsPPTOn encB0 encRet (fun q => do
          let u₁ ← BitString.sampleList (F₀.inLen q.1.1.1)
          let u₂ ← BitString.sampleList (F₀.inLen q.1.1.1)
          let a₁' ← BitString.sampleList (F₀.outLen q.1.1.1)
          let a₂' ← BitString.sampleList (F₀.outLen q.1.1.1)
          let z' ← BitString.sampleList (F₀.outLen q.1.1.1)
          let p₁ := F₀.evalPolicy q.1.1.1 q.1.2.1.2 u₁
          let p₂ := F₀.evalPolicy q.1.1.1 q.1.2.1.2 u₂
          let zeros := List.replicate (F₀.outLen q.1.1.1) false
          let a₁ := if p₁ then a₁' else zeros
          let a₂ := if p₂ then a₂' else zeros
          let z := if !p₁ && !p₂ && (u₁ != u₂) then z' else zeros
          pure (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ q.2,
            (some (q.1.2.1.2, u₁, u₂, z'), q.1.2.2.2))) :=
        hs1.bind_with (hs2.bind_with (hs3.bind_with (hs4.bind_with
          (by simpa only [bind_pure_comp] using hs5.map_with (houtBits.prod houtSt)))))
      refine hppt.isOraclePPTOn.congr fun q State oracle s => ?_
      simp only [conRestFn, ProbOracleComp.sample, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.substitute_eq_interpret, OracleComp.interpret_bind, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hconBranch := IsOraclePPTOn.cond hconCond
      (hconQ.bind_with (second := conRestFn) hconRest) hnoop
    -- Challenge branch
    have hdata : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState =>
          p.2.2.1.getD ([], [], [], [])) encArg encPreSimData :=
      ComputableInPolyTime.optionGetDWithInput hopt
        (ComputableInPolyTime.const (encIn := encArg) (encOut := encPreSimData) ([], [], [], []))
    have hC_d : ComputableInPolyTime (fun p => (p.2.2.1.getD ([], [], [], [])).1) encArg encBits :=
      (ComputableInPolyTime.fst encBits _).comp hdata
    have hu1_d : ComputableInPolyTime
        (fun p => (p.2.2.1.getD ([], [], [], [])).2.1) encArg encBits :=
      (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp
        ((ComputableInPolyTime.snd encBits _).comp hdata)
    have hu2_d : ComputableInPolyTime
        (fun p => (p.2.2.1.getD ([], [], [], [])).2.2.1) encArg encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp
          ((ComputableInPolyTime.snd encBits _).comp hdata))
    have hchOk : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState =>
          !p.2.2.1.isNone && !p.2.2.2 && (p.2.1.2.length == F₀.inLen p.1.1) &&
            (F₀.evalPolicy p.1.1 (p.2.2.1.getD ([], [], [], [])).1 p.2.1.2 == false))
        encArg encBool := by
      have hpolF : ComputableInPolyTime
          (fun p => F₀.evalPolicy p.1.1 (p.2.2.1.getD ([], [], [], [])).1 p.2.1.2 == false)
          encArg encBool := by
        convert ComputableInPolyTime.bool_not.comp
          (F₀.evalPolicy_polyTime.comp (hκ.prod (hC_d.prod harg))) using 1
        funext p
        cases h : F₀.evalPolicy p.1.1 (p.2.2.1.getD ([], [], [], [])).1 p.2.1.2 <;> simp [h]
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp
            ((ComputableInPolyTime.bool_not.comp hisNone).prod
              (ComputableInPolyTime.bool_not.comp hch))).prod hlenEq)).prod hpolF)
    have hhitU : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState =>
          (p.2.1.2 == (p.2.2.1.getD ([], [], [], [])).2.1) ||
            (p.2.1.2 == (p.2.2.1.getD ([], [], [], [])).2.2.1)) encArg encBool := by
      have heq1 : ComputableInPolyTime
          (fun p => p.2.1.2 == (p.2.2.1.getD ([], [], [], [])).2.1) encArg encBool := by
        convert ComputableInPolyTime.decide_eq' harg hu1_d using 1
        funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
      have heq2 : ComputableInPolyTime
          (fun p => p.2.1.2 == (p.2.2.1.getD ([], [], [], [])).2.2.1) encArg encBool := by
        convert ComputableInPolyTime.decide_eq' harg hu2_d using 1
        funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
      exact ComputableInPolyTime.bool_or.comp (heq1.prod heq2)
    have hretTrue : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState) × List Bool =>
          (q.2, (q.1.2.2.1, true))) (encPair encArg encBits) encRet :=
      (ComputableInPolyTime.snd encArg encBits).prod
        ((hopt.comp (ComputableInPolyTime.fst encArg encBits)).prod
          (ComputableInPolyTime.const (encIn := encPair encArg encBits) (encOut := encBool) true))
    have hretNonEmpty : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState) × List Bool =>
          (q.2, (q.1.2.2.1, !q.2.isEmpty))) (encPair encArg encBits) encRet := by
      have hne : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState) × List Bool =>
            !q.2.isEmpty) (encPair encArg encBits) encBool := by
        have hlen : ComputableInPolyTime
            (fun q : ((ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState) × List Bool =>
              q.2.length) (encPair encArg encBits) encUnary :=
          (ComputableInPolyTime.length_list encBool).comp
            ((bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.snd encArg encBits))
        convert ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.unary_beq hlen
            (ComputableInPolyTime.const (encIn := encPair encArg encBits)
              (encOut := encUnary) 0)) using 1
        funext q; cases h : q.2 <;> simp [h]
      exact (ComputableInPolyTime.snd encArg encBits).prod
        ((hopt.comp (ComputableInPolyTime.fst encArg encBits)).prod hne)
    have hchSample : IsOraclePPTOn (Operation := CPRFOp) encArg encRet
        (fun p => do
          let y ← ProbOracleComp.sample (BitString.sampleList (F₀.outLen p.1.1))
          pure (y, (p.2.2.1, true))) := by
      simpa only [bind_pure_comp, Function.comp_def] using
        (isPPTOn_sampleList.preprocess hm).isOraclePPTOn.map_with hretTrue
    have hchQuery : IsOraclePPTOn (Operation := CPRFOp) encArg encRet
        (fun p => do
          let y ← List.take (F₀.outLen p.1.1) <$>
            ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
              (CPRFOp.challenge, p.2.1.2)
          pure (y, (p.2.2.1, !y.isEmpty))) := by
      simpa only [bind_pure_comp, Function.comp_def] using
        (IsOraclePPTOn.query_take CPRFOp.challenge harg hm).map_with hretNonEmpty
    have hchBranch := IsOraclePPTOn.cond hchOk
      (IsOraclePPTOn.cond hhitU hchSample hchQuery) hnoop
    have hisEval : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState => p.2.1.1 == CPRFOp.eval)
        encArg encBool := by
      convert ComputableInPolyTime.decide_eq' hop
        (ComputableInPolyTime.const (encIn := encArg) (encOut := encFinEnum CPRFOp)
          CPRFOp.eval) using 1
    have hisCon : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (CPRFOp × List Bool) × PreSimState =>
          p.2.1.1 == CPRFOp.constrain) encArg encBool := by
      convert ComputableInPolyTime.decide_eq' hop
        (ComputableInPolyTime.const (encIn := encArg) (encOut := encFinEnum CPRFOp)
          CPRFOp.constrain) using 1
    refine (IsOraclePPTOn.cond hisEval hevBranch
      (IsOraclePPTOn.cond hisCon hconBranch hchBranch)).congr
      fun ⟨caller, ⟨op, arg⟩, ⟨optData, hasCh⟩⟩ State oracle s => ?_
    cases op <;> cases optData <;> simp [preSimHandler, conRestFn]
  -- Resource bound for `run_interpret_preprocess_open`
  let resFn : (ℕ × List Bool) → List Bool → ℕ := fun caller arg =>
    32 * F₀.inLen caller.1 + 32 * F₀.outLen caller.1 + 4 * cskCap caller.1 arg +
      8 * arg.length + 128
  have hres_pt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => resFn p.1 p.2)
      (encPair encCaller encBits) encUnary := by
    have hκ : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => p.1.1) (encPair encCaller encBits) encUnary := by
      polytime
    have harg : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => p.2) (encPair encCaller encBits) encBits := by
      polytime
    have _ := F₀.inLen_polyTime.comp hκ
    have _ := F₀.outLen_polyTime.comp hκ
    have _ := hcap_pt.comp (hκ.prod harg)
    have _ : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => p.2.length) (encPair encCaller encBits) encUnary :=
      (ComputableInPolyTime.length_list encBool).comp ((bits_encList_polyTime encBool).1.comp harg)
    dsimp only [resFn]; polytime
  have hrun : IsOraclePPTOn (Operation := CPRFOp) encCaller (encPair encBool encPreSimState)
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (preSimHandler F₀ caller.1 cskCap))
          (adv caller.1 caller.2)).run (none, false)) := by
    refine hadv.run_interpret_preprocess_open (operationEncoding := (encFinEnum CPRFOp))
      (stateEncoding := encPreSimState) (prepare := id) (initial := fun _ => (none, false))
      (resources := resFn) (invariant := fun _ _ => True)
      (by polytime) hhandler
      (ComputableInPolyTime.const (encIn := encCaller) (encOut := encPreSimState) (none, false))
      (fun _ => trivial) hres_pt ?_
    rintro ⟨κ, aux⟩ ⟨op, arg⟩ ⟨optData, hasCh⟩ _ ⟨reply, st'⟩ hmem
    cases op
    · cases optData
      · dsimp only [preSimHandler] at hmem
        split_ifs at hmem
        · supp_cases hmem with ⟨y, ⟨yRaw, -, rfl⟩, rfl, rfl⟩
          refine ⟨trivial, by dsimp only [resFn]; simp only [List.length_take]; omega,
            by dsimp only [resFn]; omega⟩
        · supp_cases hmem with ⟨rfl, rfl⟩
          exact ⟨trivial, by dsimp only [resFn]; simp, by dsimp only [resFn]; omega⟩
      · dsimp only [preSimHandler] at hmem
        supp_cases hmem with ⟨rfl, rfl⟩
        exact ⟨trivial, by dsimp only [resFn]; simp, by dsimp only [resFn]; omega⟩
    · cases optData
      · dsimp only [preSimHandler] at hmem
        split_ifs at hmem
        · supp_cases hmem with
            ⟨csk₀, ⟨cskRaw, -, rfl⟩, u₁, hu1, u₂, hu2, a₁', ha1', a₂', ha2', z', hz', rfl, rfl⟩
          have hlu1 := BitString.length_of_mem_support_uniformList
            (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hu1)
          have hlu2 := BitString.length_of_mem_support_uniformList
            (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hu2)
          have hla1 := BitString.length_of_mem_support_uniformList
            (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using ha1')
          have hla2 := BitString.length_of_mem_support_uniformList
            (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using ha2')
          have hlz := BitString.length_of_mem_support_uniformList
            (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hz')
          have hcsk_len : (List.take (cskCap κ arg) cskRaw).length ≤ cskCap κ arg := by
            simp only [List.length_take]; omega
          have ha1_len : (if F₀.evalPolicy κ arg u₁ = true then a₁' else
              List.replicate (F₀.outLen κ) false).length = F₀.outLen κ := by
            split_ifs <;> simp [hla1]
          have ha2_len : (if F₀.evalPolicy κ arg u₂ = true then a₂' else
              List.replicate (F₀.outLen κ) false).length = F₀.outLen κ := by
            split_ifs <;> simp [hla2]
          have hz_len : (if (!F₀.evalPolicy κ arg u₁ && !F₀.evalPolicy κ arg u₂ &&
              (u₁ != u₂)) = true then z' else
              List.replicate (F₀.outLen κ) false).length = F₀.outLen κ := by
            split_ifs <;> simp [hlz]
          refine ⟨trivial, ?_, ?_⟩
          · dsimp only [resFn]
            simp only [List.length_append, hlu1, hlu2, ha1_len, ha2_len, hz_len]
            omega
          · have hst_len : (encPreSimState (some (arg, u₁, u₂, z'), hasCh)).length ≤
                8 * arg.length + 16 * u₁.length + 16 * u₂.length + 16 * z'.length + 64 := by
              enc_len
            dsimp only [resFn]; omega
        · supp_cases hmem with ⟨rfl, rfl⟩
          exact ⟨trivial, by dsimp only [resFn]; simp, by dsimp only [resFn]; omega⟩
      · dsimp only [preSimHandler] at hmem
        supp_cases hmem with ⟨rfl, rfl⟩
        exact ⟨trivial, by dsimp only [resFn]; simp, by dsimp only [resFn]; omega⟩
    · rcases optData with _ | ⟨C, u₁, u₂, z'⟩
      · dsimp only [preSimHandler] at hmem
        supp_cases hmem with ⟨rfl, rfl⟩
        exact ⟨trivial, by dsimp only [resFn]; simp, by dsimp only [resFn]; omega⟩
      · dsimp only [preSimHandler] at hmem
        split_ifs at hmem
        · supp_cases hmem with ⟨y, hy, rfl, rfl⟩
          have hly := BitString.length_of_mem_support_uniformList
            (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hy)
          have hst_len : (encPreSimState (some (C, u₁, u₂, z'), true)).length ≤
              (encPreSimState (some (C, u₁, u₂, z'), hasCh)).length + 4 := by enc_len
          refine ⟨trivial, by dsimp only [resFn]; simp [hly]; omega, by dsimp only [resFn]; omega⟩
        · supp_cases hmem with ⟨y, ⟨yRaw, -, rfl⟩, rfl, rfl⟩
          have hst_len : (encPreSimState (some (C, u₁, u₂, z'),
              !(List.take (F₀.outLen κ) yRaw).isEmpty)).length ≤
              (encPreSimState (some (C, u₁, u₂, z'), hasCh)).length + 4 := by enc_len
          refine ⟨trivial, by dsimp only [resFn]; simp only [List.length_take]; omega,
            by dsimp only [resFn]; omega⟩
        · supp_cases hmem with ⟨rfl, rfl⟩
          exact ⟨trivial, by dsimp only [resFn]; simp, by dsimp only [resFn]; omega⟩
  exact (hrun.map (ComputableInPolyTime.fst encBool encPreSimState)).isOraclePPT


end Papers.arxiv_2608_03174
