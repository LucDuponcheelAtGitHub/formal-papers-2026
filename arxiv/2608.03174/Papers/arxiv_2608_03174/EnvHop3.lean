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

public import Papers.arxiv_2608_03174.EnvHop3PPT
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Logged Environment Hybrids (Hop 3: PRC Pseudorandomness, `Env → Env₃`)

Completes the computational part (`Env₂ → Env₃`, hence `Env → Env₃`) of the hybrid argument of
Lemma 17 (`lemma:undetectability`, `main.tex:862–909`) of Huang–Lee–Raffel–Tang
(`arXiv:2608.03174v1`) in the general logged-adversary setting so it serves both Lemma 17
(`Undetectability.lean`) and the `E_flip` bound in Lemma 16 (`AdaptiveRobustness.lean`).

## Main results

* `Papers.arxiv_2608_03174.env2_to_env3_logged`: Hop 3 (`Env₂ → Env₃`) via a `Q(κ)`-hop hybrid
  over distinct unauthorized attributes reducing to `SecretKeyPRC.IsPseudorandom`.
* `Papers.arxiv_2608_03174.env0_to_env3_logged_indistinguishable`: chains Hops 1–3 (`Env → Env₃`)
  for arbitrary oracle-PPT adversaries and polynomial-time post-predicates over `(outStar, log)`.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section Hop3

variable {Sym α : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool} {encA : α ↪ List Bool}

private abbrev H23State (Sym : Type) : Type :=
  (KeyCache × Option (List Bool × List Bool)) × List (List Sym × List Bool)

/-- Hybrid handler `H_{2→3}(split)`: the first `split` distinct unauthorized attributes receive
fresh uniform codewords `BitString.sampleList (K.prc.codeLen κ)` on every occurrence, while
subsequent distinct unauthorized attributes receive `K.prc.encode κ s_x` under a lazily sampled
fresh key `s_x ← K.prc.genKey κ`. The ghost slot `target` records `(x_split, s_split)` at index
`split` to couple lazy key generation with `K.prc.realGame`'s up-front key generation. -/
private noncomputable def env23HybridHandler (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (split : ℕ) (req : Unit × List Bool) :
    StateT (H23State Sym) ProbComp (List Bool) := fun ((cache, target), log) => do
  let out' ← K.model.sample κ req.2
  let x := K.classifier.classify κ out'
  if K.cprf.evalPolicy κ f x = true then do
    let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
    let c ← K.prc.encode κ s
    let out ← K.model.run κ req.2 c
    return (encList encSym out, ((cache, target), (out, x) :: log))
  else
    match assocLookup cache x with
    | some none => do
      let c ← BitString.sampleList (K.prc.codeLen κ)
      let out ← K.model.run κ req.2 c
      return (encList encSym out, ((cache, target), (out, x) :: log))
    | some (some s) => do
      let c ← K.prc.encode κ s
      let out ← K.model.run κ req.2 c
      return (encList encSym out, ((cache, target), (out, x) :: log))
    | none =>
      if cache.length < split then do
        let c ← BitString.sampleList (K.prc.codeLen κ)
        let out ← K.model.run κ req.2 c
        return (encList encSym out, (((x, none) :: cache, target), (out, x) :: log))
      else do
        let s ← K.prc.genKey κ
        let c ← K.prc.encode κ s
        let out ← K.model.run κ req.2 c
        let target' := if cache.length = split then some (x, s) else target
        return (encList encSym out, (((x, some s) :: cache, target'), (out, x) :: log))

private noncomputable def env23HybridGame (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool)
    (κ split : ℕ) : ProbComp Bool := do
  let msk ← K.cprf.gen κ
  let dk ← K.cprf.constrain κ msk (f κ)
  let (outStar, (_, log)) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (env23HybridHandler K κ msk (f κ) split)) (adv κ dk)).run (([], none), [])
  return post κ dk outStar log

/-- `env23HybridGame` at `split = 0` matches `envCachedLogged` with uniform PRC key-generation
seeds (`Env₂`). -/
private theorem eval_env23Hybrid_zero (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp.eval (env23HybridGame K f adv post κ 0) =
      ProbComp.eval (envCachedLogged K (fun κ => BitString.sampleList (K.prc.randLen κ))
        f adv post κ) := by
  let simpleH (msk : List Bool) (req : Unit × List Bool) :
      StateT (KeyCache × List (List Sym × List Bool)) ProbComp (List Bool) :=
    fun (cache, log) => do
      let out' ← K.model.sample κ req.2
      let x := K.classifier.classify κ out'
      if K.cprf.evalPolicy κ (f κ) x = true then do
        let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
        let c ← K.prc.encode κ s
        let out ← K.model.run κ req.2 c
        return (encList encSym out, (cache, (out, x) :: log))
      else
        match assocLookup cache x with
        | some none => do
          let c ← BitString.sampleList (K.prc.codeLen κ)
          let out ← K.model.run κ req.2 c
          return (encList encSym out, (cache, (out, x) :: log))
        | some (some s) => do
          let c ← K.prc.encode κ s
          let out ← K.model.run κ req.2 c
          return (encList encSym out, (cache, (out, x) :: log))
        | none => do
          let s ← K.prc.genKey κ
          let c ← K.prc.encode κ s
          let out ← K.model.run κ req.2 c
          return (encList encSym out, ((x, some s) :: cache, (out, x) :: log))
  simp only [env23HybridGame, eval_envCachedLogged, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [eval_run_interpret_probComp, eval_run_interpret_probComp]
  have h1 := ProbOracleComp.runWith_map_state
    (oracle := fun q s => ProbComp.eval ((env23HybridHandler K κ msk (f κ) 0 q).run s))
    (oracle' := fun q s => ProbComp.eval ((simpleH msk q).run s))
    (represent := fun ((cache, _), log) => (cache, log))
    (step := by
      rintro ⟨⟨⟩, π⟩ ⟨⟨cache, target⟩, log⟩
      change (ProbComp.eval
        (env23HybridHandler K κ msk (f κ) 0 ((), π) ((cache, target), log))).map _ =
        ProbComp.eval (simpleH msk ((), π) (cache, log))
      unfold env23HybridHandler; dsimp only [simpleH]
      simp only [pmf_norm, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
      · simp [hpol, pmf_norm, PMF.map]
      · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
          Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false]
        cases assocLookup cache (K.classifier.classify κ out') with
        | none => simp [pmf_norm, PMF.map]
        | some opt => cases opt <;> simp [pmf_norm, PMF.map])
    (program := adv κ dk) (s := (([], none), []))
  have h2 := ProbOracleComp.runWith_map_state
    (oracle := fun q s => ProbComp.eval ((envCachedHandler K κ msk (f κ)
      (BitString.sampleList (K.prc.randLen κ)) q).run s))
    (oracle' := fun q s => ProbComp.eval ((simpleH msk q).run s))
    (represent := fun (cache, log) =>
      (cache.map (Prod.map id (fun w => some (K.prc.gen κ w))), log))
    (step := by
      rintro ⟨⟨⟩, π⟩ ⟨cache, log⟩
      change (ProbComp.eval (envCachedHandler K κ msk (f κ)
          (BitString.sampleList (K.prc.randLen κ)) ((), π) (cache, log))).map _ =
        ProbComp.eval (simpleH msk ((), π)
          (cache.map (Prod.map id (fun w => some (K.prc.gen κ w))), log))
      rw [eval_envCachedHandler]; dsimp only [simpleH]
      simp only [pmf_norm, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
      · simp [hpol, pmf_norm, PMF.map]
      · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
          Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false, assocLookup_map]
        cases assocLookup cache (K.classifier.classify κ out') with
        | some w => simp [pmf_norm, PMF.map]
        | none =>
          simp [SecretKeyPRC.eval_genKey, BitString.eval_sampleList, pmf_norm, PMF.map,
            List.map_cons])
    (program := adv κ dk) (s := ([], []))
  have hp1 := congrArg (fun μ => μ.bind fun p => PMF.pure (post κ dk p.1 p.2.2)) h1
  have hp2 := congrArg (fun μ => μ.bind fun p => PMF.pure (post κ dk p.1 p.2.2)) h2
  simp only [PMF.bind_map, Function.comp_def] at hp1 hp2
  exact hp1.trans hp2.symm

/-- On any `rem`-query-bounded program with `cache.length + rem ≤ Q` and all cached entries `none`,
`env23HybridHandler` at `Q` agrees in `(output, log)` distribution with `env3Handler`. -/
private theorem runWith_env23Hybrid_top (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (Q : ℕ) {prog : WordOracleComp Unit α} {rem : ℕ}
    (hb : prog.IsQueryBounded rem) (cache : KeyCache) (target : Option (List Bool × List Bool))
    (log : List (List Sym × List Bool))
    (hlen : cache.length + rem ≤ Q) (hall : ∀ p ∈ cache, p.2 = none) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((env23HybridHandler K κ msk f Q q).run s))
      prog ((cache, target), log)).map (fun p => (p.1, p.2.2)) =
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((env3Handler K κ msk f q).run s)) prog log := by
  induction hb generalizing cache target log with
  | pure a n =>
    simp [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_pure, StateT.run_pure]
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
      have hih := ih a cache target log (by simpa using hlen) hall
      simpa only [ProbOracleComp.runWith_eq_run_interpret] using hih
    | inr req =>
      simp only [Sum.elim_inr] at hlen
      have hlt : cache.length < Q := by omega
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.map_bind]
      change (ProbComp.eval (env23HybridHandler K κ msk f Q req ((cache, target), log))).bind _ =
        (ProbComp.eval (env3Handler K κ msk f req log)).bind _
      conv_lhs => arg 1; dsimp only [env23HybridHandler]
      rw [eval_env3Handler]
      simp only [pmf_norm, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true
      · simp only [hpol, ite_true, pmf_norm, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
          Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
        refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
        have hih := ih (encList encSym out) cache target
          ((out, K.classifier.classify κ out') :: log) (by omega) hall
        simpa only [ProbOracleComp.runWith_eq_run_interpret] using hih
      · have hpolF : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = false :=
          Bool.eq_false_iff.mpr hpol
        simp only [hpolF, Bool.false_eq_true, ite_false]
        have hsample_eq : ProbComp.eval (K.model.sample κ req.2) =
            ProbComp.eval (do
              let c ← BitString.sampleList (K.prc.codeLen κ)
              K.model.run κ req.2 c) := by
          simp only [GenerativeModel.eval_sample, K.codeLen_eq, ProbComp.eval_bind,
            BitString.eval_sampleList]
        cases hlook : assocLookup cache (K.classifier.classify κ out') with
        | some opt =>
          have hopt : opt = none := hall _ (assocLookup_eq_some_mem hlook)
          subst hopt
          simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def,
            hsample_eq]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
          have hih := ih (encList encSym out) cache target
            ((out, K.classifier.classify κ out') :: log) (by omega) hall
          simpa only [ProbOracleComp.runWith_eq_run_interpret] using hih
        | none =>
          simp only [hlt, ite_true, pmf_norm, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
            Function.comp_def, hsample_eq]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
          have hall' : ∀ p ∈ (K.classifier.classify κ out', none) :: cache, p.2 = none := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · rfl
            · exact hall p hp'
          have hih := ih (encList encSym out) ((K.classifier.classify κ out', none) :: cache)
            target ((out, K.classifier.classify κ out') :: log) (by simp; omega) hall'
          simpa only [ProbOracleComp.runWith_eq_run_interpret] using hih

private theorem eval_env23Hybrid_top (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool)
    {Q : ℕ → ℕ}
    (hQ : ∀ κ, ∀ msk ∈ (ProbComp.eval (K.cprf.gen κ)).support,
      ∀ dk ∈ (ProbComp.eval (K.cprf.constrain κ msk (f κ))).support,
        (adv κ dk).IsQueryBounded (Q κ))
    (κ : ℕ) :
    ProbComp.eval (env23HybridGame K f adv post κ (Q κ)) =
      ProbComp.eval (env3Logged K f adv post κ) := by
  simp only [env23HybridGame, eval_env3Logged, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk hdk => ?_
  rw [eval_run_interpret_probComp, eval_run_interpret_probComp]
  have hsim := runWith_env23Hybrid_top K κ msk (f κ) (Q κ) (hQ κ msk hmsk dk hdk) [] none []
    (by simp) (by simp)
  have hp := congrArg (fun μ => μ.bind fun p => PMF.pure (post κ dk p.1 p.2)) hsim
  simpa only [PMF.bind_map, Function.comp_def] using hp

/-- Mask a single key `xt` to `none` in `KeyCache`. -/
private def maskCache (cache : KeyCache) (xt : List Bool) : KeyCache :=
  cache.map fun p => if p.1 == xt then (p.1, none) else p

private lemma length_maskCache (cache : KeyCache) (xt : List Bool) :
    (maskCache cache xt).length = cache.length := List.length_map _

private lemma assocLookup_maskCache (cache : KeyCache) (xt x : List Bool) :
    assocLookup (maskCache cache xt) x =
      if x == xt then (assocLookup cache x).map (fun _ => none) else assocLookup cache x := by
  induction cache with
  | nil => cases (x == xt) <;> rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    change assocLookup ((if k == xt then (k, none) else (k, v)) :: maskCache rest xt) x = _
    rw [assocLookup_cons]
    by_cases hkx : (x == k) = true
    · have hkxeq : x = k := beq_iff_eq.mp hkx
      subst hkxeq
      by_cases hxt : (x == xt) = true <;> simp [hxt, assocLookup_cons]
    · have hkxF : (x == k) = false := Bool.eq_false_iff.mpr hkx
      by_cases hkt : (k == xt) = true
      · simp only [hkt, ite_true, assocLookup_cons, hkxF, Bool.false_eq_true, ite_false]
        exact ih
      · simp only [hkt, Bool.false_eq_true, ite_false, assocLookup_cons, hkxF]
        exact ih

private lemma maskCache_eq_self_of_lookup_none {cache : KeyCache} {xt : List Bool}
    (h : assocLookup cache xt = none) : maskCache cache xt = cache := by
  have hne := (assocLookup_eq_none_iff cache xt).mp h
  induction cache with
  | nil => rfl
  | cons p rest ih =>
    have hpb : (p.1 == xt) = false := beq_false_of_ne (hne p List.mem_cons_self)
    change (if p.1 == xt then (p.1, none) else p) :: maskCache rest xt = p :: rest
    simp only [hpb, Bool.false_eq_true, ite_false]
    congr 1
    exact ih ((assocLookup_eq_none_iff rest xt).mpr fun q hq => hne q (List.mem_cons_of_mem _ hq))
      (fun q hq => hne q (List.mem_cons_of_mem _ hq))

/-- Running `hop3PRCAdv` against `K.prc.idealGame` averages `env23HybridGame (split + 1)`. -/
private theorem eval_hop3_ideal (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp.eval (K.prc.idealGame (hop3PRCAdv K f Q adv post) κ) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun i =>
        if i.val < Q κ then
          ProbComp.eval (env23HybridGame K f adv post κ (i.val + 1))
        else PMF.pure false := by
  let cw : ProbComp (List Bool) := BitString.sampleList (K.prc.codeLen κ)
  have hcw_len : ∀ c ∈ (ProbComp.eval cw).support, c.length = K.prc.codeLen κ := fun c hc =>
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hc)
  rw [SecretKeyPRC.eval_idealGame, eval_hop3PRCAdv_stateless]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ?_
  by_cases hi : i.val < Q κ
  · simp only [hi, ite_true, env23HybridGame, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
    rw [eval_run_interpret_probComp]
    let simpleH : Unit × List Bool →
      StateT (KeyCache × List (List Sym × List Bool)) PMF (List Bool) :=
      fun q (cache, log) => ProbComp.eval (do
        let out' ← K.model.sample κ q.2
        let x := K.classifier.classify κ out'
        if K.cprf.evalPolicy κ (f κ) x = true then do
          let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
          let c ← K.prc.encode κ s
          let out ← K.model.run κ q.2 c
          return (encList encSym out, (cache, (out, x) :: log))
        else
          match assocLookup cache x with
          | some none => do
            let c ← cw
            let out ← K.model.run κ q.2 c
            return (encList encSym out, (cache, (out, x) :: log))
          | some (some s) => do
            let c ← K.prc.encode κ s
            let out ← K.model.run κ q.2 c
            return (encList encSym out, (cache, (out, x) :: log))
          | none =>
            if cache.length < i.val + 1 then do
              let c ← cw
              let out ← K.model.run κ q.2 c
              return (encList encSym out, ((x, none) :: cache, (out, x) :: log))
            else do
              let s ← K.prc.genKey κ
              let c ← K.prc.encode κ s
              let out ← K.model.run κ q.2 c
              return (encList encSym out, ((x, some s) :: cache, (out, x) :: log)))
    have hL := ProbOracleComp.runWith_map_state_of_invariant
      (oracle := fun q st => (ProbOracleComp.runWith (fun _ () => (ProbComp.eval cw).map (·, ()))
        (prcStepHandler K κ msk (f κ) i.val q st) ()).map Prod.fst)
      (oracle' := simpleH)
      (represent := fun st => (st.1.1, st.2))
      (invariant := fun st => ∀ t, st.1.2 = some t → assocLookup st.1.1 t = some none)
      (preserve := by
        rintro ⟨⟨⟩, π⟩ ⟨⟨cache, target⟩, log⟩ hinv a ⟨⟨cache', target'⟩, log'⟩ hmem
        rw [runWith_prcStepHandler_stateless K κ msk (f κ) i.val hcw_len π] at hmem
        simp only [pmf_norm, PMF.mem_support_bind_iff] at hmem
        obtain ⟨out', _, hmem2⟩ := hmem
        by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
        · simp only [hpol, ite_true, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem2
          obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2; exact hinv
        · simp only [hpol, Bool.false_eq_true, ite_false] at hmem2
          by_cases htgt : (target.isSome && (target.getD [] == K.classifier.classify κ out')) = true
          · simp only [htgt, ite_true, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hmem2
            obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2; exact hinv
          · simp only [htgt, Bool.false_eq_true, ite_false] at hmem2
            cases hlook : assocLookup cache (K.classifier.classify κ out') with
            | some opt =>
              simp only [hlook] at hmem2
              cases opt <;>
                · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
                    Prod.mk.injEq] at hmem2
                  obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2; exact hinv
            | none =>
              have hne_t : ∀ t, target = some t → t ≠ K.classifier.classify κ out' := by
                intro t ht heq
                have hs := hinv t ht
                rw [heq, hlook] at hs; cases hs
              simp only [hlook] at hmem2
              by_cases hlt : decide (cache.length < i.val) = true
              · simp only [hlt, ite_true, pmf_norm, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem2
                obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2
                intro t ht
                rw [assocLookup_cons, beq_false_of_ne (hne_t t ht)]; exact hinv t ht
              · simp only [hlt, Bool.false_eq_true, ite_false] at hmem2
                by_cases heq : (cache.length == i.val) = true
                · simp only [heq, ite_true, pmf_norm, PMF.mem_support_bind_iff,
                    PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem2
                  obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2
                  intro t ht; injection ht with htx; subst htx; simp [assocLookup_cons]
                · simp only [heq, Bool.false_eq_true, ite_false, pmf_norm,
                    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem2
                  obtain ⟨_, _, _, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2
                  intro t ht
                  rw [assocLookup_cons, beq_false_of_ne (hne_t t ht)]; exact hinv t ht)
      (step := by
        rintro ⟨⟨⟩, π⟩ ⟨⟨cache, target⟩, log⟩ hinv
        rw [runWith_prcStepHandler_stateless K κ msk (f κ) i.val hcw_len π]
        dsimp only [simpleH]
        simp only [pmf_norm, PMF.map_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
        by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
        · simp [hpol, pmf_norm, PMF.map]
        · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
            Bool.eq_false_iff.mpr hpol
          simp only [hpolF, Bool.false_eq_true, ite_false]
          by_cases htgt : (target.isSome && (target.getD [] == K.classifier.classify κ out')) = true
          · simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at htgt
            obtain ⟨⟨t, ht⟩, hteq⟩ := htgt
            subst ht
            have hlook := hinv t rfl
            rw [← hteq]
            simp [hlook, pmf_norm, PMF.map]
          · simp only [htgt, Bool.false_eq_true, ite_false]
            cases assocLookup cache (K.classifier.classify κ out') with
            | some opt => cases opt <;> simp [cw, pmf_norm, PMF.map]
            | none =>
              by_cases hlt : cache.length < i.val
              · have hlt1 : cache.length < i.val + 1 := by omega
                simp [hlt, hlt1, cw, pmf_norm, PMF.map]
              · by_cases heq : cache.length = i.val
                · simp [heq, pmf_norm, PMF.map]
                · have hge1 : ¬ cache.length < i.val + 1 := by omega
                  have heqB : (cache.length == i.val) = false := beq_false_of_ne heq
                  simp [hlt, heqB, hge1, pmf_norm, PMF.map])
      (program := adv κ dk) (s := (([], none), [])) (hs := by simp)
    have hR := ProbOracleComp.runWith_map_state
      (oracle := fun q s => ProbComp.eval ((env23HybridHandler K κ msk (f κ) (i.val + 1) q).run s))
      (oracle' := simpleH)
      (represent := fun ((cache, _), log) => (cache, log))
      (step := by
        rintro ⟨⟨⟩, π⟩ ⟨⟨cache, target⟩, log⟩
        change (ProbComp.eval (env23HybridHandler K κ msk (f κ) (i.val + 1) ((), π)
            ((cache, target), log))).map _ = simpleH ((), π) (cache, log)
        unfold env23HybridHandler; dsimp only [simpleH]
        simp only [pmf_norm, PMF.map_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
        by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
        · simp [hpol, pmf_norm, PMF.map]
        · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
            Bool.eq_false_iff.mpr hpol
          simp only [hpolF, Bool.false_eq_true, ite_false]
          cases assocLookup cache (K.classifier.classify κ out') with
          | some opt => cases opt <;> simp [cw, pmf_norm, PMF.map]
          | none =>
            by_cases hlt : cache.length < i.val + 1 <;> simp [hlt, cw, pmf_norm, PMF.map])
      (program := adv κ dk) (s := (([], none), []))
    have hpL := congrArg (fun μ => μ.map fun p => post κ dk p.1 p.2.2) hL
    have hpR := congrArg (fun μ => μ.map fun p => post κ dk p.1 p.2.2) hR
    simp only [PMF.map_comp, Function.comp_def] at hpL hpR
    simpa only [PMF.map, Function.comp_def, cw] using hpL.trans hpR.symm
  · simp only [hi, ite_false]

/-- Running `hop3PRCAdv` against `K.prc.realGame` averages `env23HybridGame split`. -/
private theorem eval_hop3_real (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (Q : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Unit α)
    (post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool) (κ : ℕ) :
    ProbComp.eval (K.prc.realGame (hop3PRCAdv K f Q adv post) κ) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q κ)))).bind fun i =>
        if i.val < Q κ then
          ProbComp.eval (env23HybridGame K f adv post κ i.val)
        else PMF.pure false := by
  have hcw_len : ∀ sk, ∀ c ∈ (ProbComp.eval (K.prc.encode κ sk)).support,
      c.length = K.prc.codeLen κ := fun sk c hc => K.prc.encode_length κ sk c hc
  simp only [SecretKeyPRC.eval_realGame, eval_hop3PRCAdv_stateless]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ?_
  by_cases hi : i.val < Q κ
  · simp only [hi, ite_true, env23HybridGame, pmf_norm]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
    rw [eval_run_interpret_probComp]
    let prcOracle (sk : List Bool) : Unit × List Bool → StateT (Step23State Sym) PMF (List Bool) :=
      fun q st => (ProbOracleComp.runWith
        (fun _ () => (ProbComp.eval (K.prc.encode κ sk)).map (·, ()))
        (prcStepHandler K κ msk (f κ) i.val q st) ()).map Prod.fst
    let eagerOracle : Unit × List Bool → StateT (List Bool × Step23State Sym) PMF (List Bool) :=
      fun q (sk, st) => (prcOracle sk q st).map fun (a, st') => (a, (sk, st'))
    have heager : ∀ sk,
        (ProbOracleComp.runWith eagerOracle (adv κ dk) (sk, (([], none), []))).map
            (fun p => post κ dk p.1 p.2.2.2) =
        (ProbOracleComp.runWith (prcOracle sk) (adv κ dk) (([], none), [])).map
            (fun p => post κ dk p.1 p.2.2) := by
      intro sk
      have hm := ProbOracleComp.runWith_map_state_of_invariant
        (oracle := eagerOracle) (oracle' := prcOracle sk)
        (represent := Prod.snd) (invariant := fun p => p.1 = sk)
        (preserve := by
          rintro q ⟨sk0, st⟩ rfl a ⟨sk', st'⟩ hmem
          simp only [eagerOracle, PMF.mem_support_map_iff] at hmem
          obtain ⟨⟨_, _⟩, _, hEq⟩ := hmem
          rcases Prod.mk.inj hEq with ⟨_, hst⟩
          exact (Prod.mk.inj hst).1.symm)
        (step := by
          rintro q ⟨sk0, st⟩ rfl
          simp only [eagerOracle, PMF.map_comp, Function.comp_def]
          exact PMF.map_id _)
        (program := adv κ dk) (s := (sk, (([], none), []))) (hs := rfl)
      have hp := congrArg (fun μ => μ.map fun p => post κ dk p.1 p.2.2) hm
      simpa only [PMF.map_comp, Function.comp_def] using hp
    let relate : H23State Sym → PMF (List Bool × Step23State Sym) := fun ((cache, target), log) =>
      match target with
      | none => (K.prc.genKey κ).eval.map fun sk => (sk, ((cache, none), log))
      | some (xt, st) => PMF.pure (st, ((maskCache cache xt, some xt), log))
    let HInv : H23State Sym → Prop := fun ((cache, target), _) =>
      (target = none ↔ cache.length ≤ i.val) ∧
      (∀ xt st, target = some (xt, st) → assocLookup cache xt = some (some st))
    have hsim := ProbOracleComp.runWith_simulation_of_invariant
      (oracle := fun q s => ProbComp.eval ((env23HybridHandler K κ msk (f κ) i.val q).run s))
      (oracle' := eagerOracle)
      (relate := relate) (invariant := HInv)
      (preserve := by
        rintro ⟨⟨⟩, π⟩ ⟨⟨cache, target⟩, log⟩ ⟨hiff, hlookup⟩ a ⟨⟨cache', target'⟩, log'⟩ hmem
        change (a, ((cache', target'), log')) ∈
          (ProbComp.eval (env23HybridHandler K κ msk (f κ) i.val ((), π)
            ((cache, target), log))).support at hmem
        unfold env23HybridHandler at hmem
        simp only [pmf_norm, PMF.mem_support_bind_iff] at hmem
        obtain ⟨out', _, hmem2⟩ := hmem
        by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
        · simp only [hpol, ite_true, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem2
          obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2; exact ⟨hiff, hlookup⟩
        · simp only [hpol, Bool.false_eq_true, ite_false] at hmem2
          cases hlook : assocLookup cache (K.classifier.classify κ out') with
          | some opt =>
            simp only [hlook] at hmem2
            cases opt <;>
              · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hmem2
                obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2; exact ⟨hiff, hlookup⟩
          | none =>
            simp only [hlook] at hmem2
            have hne_xt : ∀ xt st, target = some (xt, st) →
                xt ≠ K.classifier.classify κ out' := by
              intro xt st ht heq
              have hs := hlookup xt st ht
              rw [heq, hlook] at hs; cases hs
            by_cases hlt : cache.length < i.val
            · simp only [hlt, ite_true, pmf_norm, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem2
              have ht0 : target = none := hiff.mpr (by omega)
              subst ht0
              obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2
              exact ⟨⟨fun _ => by simp; omega, fun _ => rfl⟩, fun _ _ h => by cases h⟩
            · simp only [hlt, ite_false, pmf_norm, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem2
              obtain ⟨s, _, _, _, _, _, _, ⟨rfl, rfl⟩, _⟩ := hmem2
              by_cases heq : cache.length = i.val
              · simp only [heq, ite_true]
                refine ⟨⟨(fun h => by cases h), (fun h => by simp at h; omega)⟩, ?_⟩
                intro xt st ht
                injection ht with hpair
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                simp [assocLookup_cons]
              · simp only [heq, ite_false]
                have hgt : ¬ cache.length ≤ i.val := by omega
                have htne : target ≠ none := fun h => hgt (hiff.mp h)
                refine ⟨⟨(fun h => absurd h htne), (fun h => by simp at h; omega)⟩, ?_⟩
                intro xt st ht
                rw [assocLookup_cons, beq_false_of_ne (hne_xt xt st ht)]
                exact hlookup xt st ht)
      (step := by
        rintro ⟨⟨⟩, π⟩ ⟨⟨cache, target⟩, log⟩ ⟨hiff, hlookup⟩
        cases target with
        | none =>
          have hle : cache.length ≤ i.val := hiff.mp rfl
          have hstep_rw : ∀ sk, prcOracle sk ((), π) ((cache, none), log) = _ :=
            fun sk => runWith_prcStepHandler_stateless K κ msk (f κ) i.val (hcw_len sk) π
              ((cache, none), log)
          change (ProbComp.eval (env23HybridHandler K κ msk (f κ) i.val ((), π)
              ((cache, none), log))).bind (fun p => (relate p.2).map (p.1, ·)) =
            ((K.prc.genKey κ).eval.map fun sk => (sk, ((cache, none), log))).bind
              (eagerOracle ((), π))
          unfold env23HybridHandler
          simp only [eagerOracle, hstep_rw, pmf_norm, PMF.bind_map, PMF.map_bind, PMF.bind_bind]
          rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
          by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
          · simp only [hpol, ite_true, pmf_norm, PMF.bind_bind, PMF.pure_bind, relate, PMF.map]
            rw [PMF.bind_comm]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
            rw [PMF.bind_comm]
          · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
              Bool.eq_false_iff.mpr hpol
            simp only [hpolF, Bool.false_eq_true, ite_false, Option.isSome_none, Bool.false_and]
            cases hlook : assocLookup cache (K.classifier.classify κ out') with
            | some opt =>
              cases opt <;>
                · simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind, relate, PMF.map]
                  rw [PMF.bind_comm]
                  refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
                  rw [PMF.bind_comm]
            | none =>
              by_cases hlt : cache.length < i.val
              · simp only [hlt, ite_true, decide_true, pmf_norm, PMF.bind_bind, PMF.pure_bind,
                  relate, PMF.map]
                rw [PMF.bind_comm]
                refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
                rw [PMF.bind_comm]
              · have heq : cache.length = i.val := by omega
                simp only [heq, lt_irrefl, decide_false, Bool.false_eq_true, ite_false,
                  beq_self_eq_true, ite_true, pmf_norm, PMF.bind_bind, PMF.pure_bind, relate,
                  PMF.map]
                refine Probability.PMF.bind_congr_on_support _ _ _ fun sk _ => ?_
                refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
                refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
                have hm : List.map (fun p : List Bool × Option (List Bool) =>
                    if (p.1 == K.classifier.classify κ out') = true then (p.1, none) else p) cache =
                    cache := maskCache_eq_self_of_lookup_none hlook
                simp only [maskCache, List.map_cons, beq_self_eq_true, ite_true, hm]
        | some pair =>
          rcases pair with ⟨xt, st⟩
          have hgt : ¬ cache.length ≤ i.val := fun h => by have := hiff.mpr h; cases this
          have hlt_false : ¬ cache.length < i.val := by omega
          have heq_false : cache.length ≠ i.val := by omega
          have heq_beq : (cache.length == i.val) = false := beq_false_of_ne heq_false
          have hxt_look : assocLookup cache xt = some (some st) := hlookup xt st rfl
          have hstep_rw : prcOracle st ((), π) ((maskCache cache xt, some xt), log) = _ :=
            runWith_prcStepHandler_stateless K κ msk (f κ) i.val (hcw_len st) π
              ((maskCache cache xt, some xt), log)
          change (ProbComp.eval (env23HybridHandler K κ msk (f κ) i.val ((), π)
              ((cache, some (xt, st)), log))).bind (fun p => (relate p.2).map (p.1, ·)) =
            (PMF.pure (st, ((maskCache cache xt, some xt), log))).bind (eagerOracle ((), π))
          unfold env23HybridHandler
          simp only [eagerOracle, PMF.pure_bind, hstep_rw, pmf_norm, PMF.map_bind, PMF.bind_bind]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
          by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
          · simp [hpol, pmf_norm, PMF.bind_bind, PMF.pure_bind, relate, PMF.map]
          · have hpolF : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = false :=
              Bool.eq_false_iff.mpr hpol
            simp only [hpolF, Bool.false_eq_true, ite_false, Option.isSome_some, Option.getD_some,
              Bool.true_and]
            by_cases hxeq : xt = K.classifier.classify κ out'
            · subst hxeq
              simp only [beq_self_eq_true, ite_true, hxt_look, pmf_norm, PMF.bind_bind,
                PMF.pure_bind, relate, PMF.map]
            · have hxt_ne : (xt == K.classifier.classify κ out') = false := beq_false_of_ne hxeq
              have hx_ne : (K.classifier.classify κ out' == xt) = false :=
                beq_false_of_ne (Ne.symm hxeq)
              simp only [hxt_ne, Bool.false_eq_true, ite_false, assocLookup_maskCache, hx_ne]
              cases hlook : assocLookup cache (K.classifier.classify κ out') with
              | some opt =>
                cases opt <;> simp [pmf_norm, PMF.bind_bind, PMF.pure_bind, relate, PMF.map]
              | none =>
                rw [length_maskCache]
                simp only [hlt_false, heq_false, heq_beq, decide_false, Bool.false_eq_true,
                  ite_false, pmf_norm, PMF.bind_bind, PMF.pure_bind, relate, maskCache,
                  List.map_cons, hx_ne, PMF.map])
      (program := adv κ dk) (s := (([], none), []))
      (hs := ⟨⟨fun _ => Nat.zero_le _, fun _ => rfl⟩, fun _ _ h => by cases h⟩)
    have hproj := congrArg (fun μ => μ.map fun p => post κ dk p.1 p.2.2.2) hsim
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hproj
    have hL_eq : (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((env23HybridHandler K κ msk (f κ) i.val q).run s))
        (adv κ dk) (([], none), [])).bind
        (fun p => (relate p.2).map fun x => post κ dk p.1 x.2.2) =
        (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((env23HybridHandler K κ msk (f κ) i.val q).run s))
        (adv κ dk) (([], none), [])).bind
        (fun p => PMF.pure (post κ dk p.1 p.2.2)) := by
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, ⟨⟨cache, target⟩, log⟩⟩ _ => ?_
      cases target with
      | none =>
        simp only [relate, PMF.map_comp, Function.comp_def]
        exact PMF.map_const _ _
      | some pair => simp [relate]
    rw [hL_eq] at hproj
    have hR_eq : ((K.prc.genKey κ).eval.map fun sk => (sk, (([], none), []))).bind
        (fun s => (ProbOracleComp.runWith eagerOracle (adv κ dk) s).map
          fun p => post κ dk p.1 p.2.2.2) =
        (K.prc.genKey κ).eval.bind fun sk =>
          (ProbOracleComp.runWith (prcOracle sk) (adv κ dk) (([], none), [])).map
            fun p => post κ dk p.1 p.2.2 := by
      rw [PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun sk _ => heager sk
    rw [hR_eq] at hproj
    exact hproj.symm
  · simp only [hi, ite_false, PMF.bind_const]

/-- **Hop 3 (`Env₂ → Env₃`)**: replacing lazily sampled fresh secret-key PRC encodings on
unauthorized attributes with fresh uniform random codewords (i.e., fresh unwatermarked model
samples) is computationally indistinguishable under `SecretKeyPRC.IsPseudorandom`. -/
theorem env2_to_env3_logged (K : ConstructionComponents encSym)
    (hPRCPseudo : K.prc.IsPseudorandom)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {adv : ℕ → List Bool → WordOracleComp Unit α} (hadv : IsOraclePPT encA adv)
    {post : ℕ → List Bool → α → List (List Sym × List Bool) → Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encA)
        (encList (encPair (encList encSym) encBits))) encBool) :
    Negligible fun κ =>
      Game.advantage
        (ProbComp.eval (envCachedLogged K
          (fun κ => BitString.sampleList (K.prc.randLen κ)) f adv post κ))
        (ProbComp.eval (env3Logged K f adv post κ)) := by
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
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]; omega
    have hdk_le : dk.length ≤ cskCap κ :=
      h3.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h4 dc))
    exact (hqBounds κ dk).1.mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  have hprc_neg := hPRCPseudo (hop3PRCAdv K f Q adv post)
    (isOraclePPT_hop3PRCAdv K hf_pt hQ_pt hadv hpost)
  have hdyad_poly : PolynomiallyBounded (fun κ => dyadicSize (Q κ)) := by
    have hQ_poly : PolynomiallyBounded Q := by
      rw [polynomiallyBounded_iff_le]
      obtain ⟨c, d, h⟩ := hQ_pt.polyBounded_length.exists_le
      exact ⟨c, d, fun κ => by simpa [encUnary_apply, List.length_replicate] using h κ⟩
    exact dyadicSize_polynomiallyBounded.comp hQ_poly
  have hmul_neg := hprc_neg.polynomiallyBounded_mul hdyad_poly
  refine hmul_neg.congr' (Filter.Eventually.of_forall fun κ => ?_)
  dsimp only
  have hhyb := Game.advantage_hybrid_average
    (fun split => ProbComp.eval (env23HybridGame K f adv post κ split))
    (Q κ) (dyadicSize (Q κ)) (lt_dyadicSize (Q κ)).le
  rw [eval_env23Hybrid_zero K f adv post κ,
    eval_env23Hybrid_top K f adv post hQ_bound κ,
    ← eval_hop3_real K f Q adv post κ,
    ← eval_hop3_ideal K f Q adv post κ] at hhyb
  exact hhyb.symm

/-- **Combined Hops 1–3 (`Env → Env₃`)**: the real logged Construction 1 watermarking environment
is computationally indistinguishable from `Env₃` (where unauthorized generations draw fresh
unwatermarked model samples) for every oracle-PPT adversary `adv` and polynomial-time post-check
`post`. Reused in Lemma 17 (`Undetectability.lean`) and Lemma 16 (`AdaptiveRobustness.lean`). -/
theorem env0_to_env3_logged_indistinguishable (K : ConstructionComponents encSym)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hPRCPseudo : K.prc.IsPseudorandom)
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
        (ProbComp.eval (env3Logged K f adv post κ)) := by
  have h1 := env0_to_env1_logged K hAdapt hf_pt hf_valid hadv hpost
  have h2 := env1_to_env2_logged K hPRG hOutMono hf_pt hadv hpost
  have h3 := env2_to_env3_logged K hPRCPseudo hf_pt hadv hpost
  refine negligible_of_le ((h1.add h2).add h3) fun κ =>
    (Game.advantage_triangle _
      (ProbComp.eval (envCachedLogged K
        (fun κ => BitString.sampleList (K.prc.randLen κ)) f adv post κ)) _).trans
      (add_le_add (Game.advantage_triangle _
        (ProbComp.eval (envCachedLogged K
          (fun κ => K.prg <$> BitString.sampleList (K.cprf.outLen κ)) f adv post κ)) _) le_rfl)

end Hop3

end Papers.arxiv_2608_03174
