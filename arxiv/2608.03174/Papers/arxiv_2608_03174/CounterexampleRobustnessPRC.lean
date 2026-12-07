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

public import Papers.arxiv_2608_03174.CounterexampleRobustnessBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Presample
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2608_03174.CPRFHybrid

/-!
# Pseudorandomness of the Trapdoored PRC `robCxPRC` (Formalization Note 2)

Proves `robCxPRC_isPseudorandom` via four standard game hops:

1. **PRF hop (`H0 → H1`)**: replace `F_prf(k_mask, ·)` with `lazyRandomFunctionOracle` using
   `PseudorandomFunction.secure` and `prfIdealGame_eq_lazy`.
2. **Birthday hop (`H1 → H2`)**: replace the lazy random function with fresh uniform seeds
   `w ← {0, 1}^{κ+1}` on every query, incurring error at most `Q(κ)^2 · 2^{-(κ+1)}`.
3. **Parallel PRG hop (`H2 → H3`)**: replace `Q(κ)` fresh `G₁(w)` values with uniform
   `16(κ+1)`-bit strings via `ProbOracleComp.IsQueryBounded.eval_presample`,
   `IsOraclePPT.run_interpret_withSampleList`, and
   `ComputationallyIndistinguishable.replicate_bind`.
4. **Underlying PRC hop (`H3 → H4`)**: replace `P₀.encode(sk₀)` with uniform `16(κ+1)`-bit
   strings via `P₀.IsPseudorandom`, yielding uniform `33(κ+1)`-bit codewords.

## Main results

* `Papers.arxiv_2608_03174.robCxPRC_isPseudorandom`: pseudorandomness of `robCxPRC` from
  `PseudorandomFunction F_prf`, `PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)`,
  and `P₀.IsPseudorandom`.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Common helpers -/

private lemma advantage_le_of_ennreal_le {g₁ g₂ : Game} {ε : ℝ≥0}
    (h1 : g₁ true ≤ g₂ true + ↑ε) (h2 : g₂ true ≤ g₁ true + ↑ε) :
    Game.advantage g₁ g₂ ≤ ε := by
  rw [Game.advantage, NNReal.nndist_eq, max_le_iff, tsub_le_iff_left, tsub_le_iff_left,
    ← ENNReal.coe_le_coe, ← ENNReal.coe_le_coe]
  simpa only [ENNReal.coe_add, Game.coe_succProbability_ennreal] using ⟨h1, h2⟩

private lemma negligible_shift_succ {ε : ℕ → ℝ≥0} (h : Negligible ε) :
    Negligible fun κ => ε (κ + 1) :=
  negligible_comp_strictMono h (fun _ _ hlt => Nat.succ_lt_succ hlt)

private lemma eval_run_eq_runWith {Op α : Type}
    (prog : ProbOracleComp (fun _ : Op × List Bool => List Bool) α)
    (oracle : Op × List Bool → ProbComp (List Bool)) :
    ProbComp.eval (prog.run oracle) =
      (ProbOracleComp.runWith
        (fun req (_ : Unit) => (ProbComp.eval (oracle req)).map fun c => (c, ()))
        prog ()).map Prod.fst := by
  rw [ProbOracleComp.eval_run, ProbOracleComp.runWith_eq_run_interpret]
  have hst := OracleComp.run_interpret_stateless (m := PMF)
    (oracle := OracleComp.sumHandler ProbComp.unifOracle (fun q => ProbComp.eval (oracle q)))
    prog ()
  have hfun : (fun (q : ℕ ⊕ Op × List Bool) (s : Unit) =>
      (fun a => (a, s)) <$>
        OracleComp.sumHandler ProbComp.unifOracle (fun q => ProbComp.eval (oracle q)) q) =
      OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun req (_ : Unit) => (ProbComp.eval (oracle req)).map fun c => (c, ())) := by
    funext q s
    cases q <;>
      simp [OracleComp.sumHandler, StateT.lift, PMF.monad_map_eq_map, PMF.map, Function.comp_def]
  rw [← hfun, hst, PMF.monad_map_eq_map, PMF.map_comp]
  simp only [Function.comp_def]
  exact (PMF.map_id _).symm

/-! ### Hop 0 → 1: PRF reduction (`F_prf` → `lazyRandomFunctionOracle`) -/

/-- Inner step handler querying a `(κ + 1)`-bit PRF oracle on a fresh `r ← {0,1}^{κ+1}` and
assembling `r ‖ G₁(w) ‖ c₀` with `c₀ ← P₀.encode κ sk₀`. -/
private noncomputable def robCxPRFStepHandler (P₀ : SecretKeyPRC)
    (G₁ : List Bool → List Bool) (κ : ℕ) (sk₀ : List Bool) (_req : Unit × List Bool) :
    StateT Unit (WordOracleComp Unit) (List Bool) := fun () => do
  let r ← ProbOracleComp.sample (BitString.sampleList (κ + 1))
  let w ← List.take (κ + 1) <$> ProbOracleComp.query ((), r)
  let c₀ ← ProbOracleComp.sample (P₀.encode κ sk₀)
  return (r ++ G₁ (padOrTake (κ + 1) w) ++ c₀, ())

/-- PRF oracle distinguisher at security parameter `n`: returns `false` on `n = 0` and runs
`adv (n - 1) []` through `robCxPRFStepHandler` on `n = κ + 1`. -/
private noncomputable def robCxPRFAdv (P₀ : SecretKeyPRC)
    (G₁ : List Bool → List Bool) (adv : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ =>
    if n == 0 then pure false
    else do
      let κ := n - 1
      let sk₀ ← ProbOracleComp.sample (P₀.genKey κ)
      let (res, ()) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (robCxPRFStepHandler P₀ G₁ κ sk₀))
        (adv κ [])).run ()
      return res

private theorem isOraclePPT_robCxPRFStepHandler (P₀ : SecretKeyPRC)
    (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) :
    IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair encUnary encBits) encBits)
        (encPair (encPair encUnit encBits) encUnit))
      (encPair encBits encUnit)
      (fun x : ((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit) =>
        robCxPRFStepHandler P₀ G₁ (x.1.1.1 - 1) x.1.2 x.2.1 x.2.2) := by
  let encC := encPair (encPair encUnary encBits) encBits
  let encH := encPair encC (encPair (encPair encUnit encBits) encUnit)
  have hxκ : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit) => x.1.1.1 - 1)
      encH encUnary := by dsimp only [encH, encC]; polytime
  have hxκ1 : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit) => x.1.1.1 - 1 + 1)
      encH encUnary :=
    ComputableInPolyTime.unary_add.comp (hxκ.prod (ComputableInPolyTime.const 1))
  have hsr : IsOraclePPTOn (Operation := Unit) encH encBits
      (fun x => ProbOracleComp.sample (BitString.sampleList (x.1.1.1 - 1 + 1))) :=
    (isPPTOn_sampleList.preprocess hxκ1).isOraclePPTOn
  have hq : IsOraclePPTOn (Operation := Unit) (encPair encH encBits) encBits
      (fun y => List.take (y.1.1.1.1 - 1 + 1) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), y.2)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.snd encH encBits)
      (hxκ1.comp (ComputableInPolyTime.fst encH encBits))
  have hsc0 : IsOraclePPTOn (Operation := Unit) (encPair (encPair encH encBits) encBits) encBits
      (fun z => ProbOracleComp.sample (P₀.encode (z.1.1.1.1.1 - 1) z.1.1.1.2)) := by
    let encZ := encPair (encPair encH encBits) encBits
    have harg : ComputableInPolyTime
        (fun z : ((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool => (z.1.1.1.1.1 - 1, z.1.1.1.2)) encZ (encPair encUnary encBits) := by
      dsimp only [encZ, encH, encC]; polytime
    exact (P₀.encode_ppt.preprocess harg).isOraclePPTOn
  have hret : ComputableInPolyTime
      (fun t : (((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
          List Bool) × List Bool =>
        (t.1.1.2 ++ G₁ (padOrTake (t.1.1.1.1.1.1 - 1 + 1) t.1.2) ++ t.2, ()))
      (encPair (encPair (encPair encH encBits) encBits) encBits) (encPair encBits encUnit) := by
    let encT := encPair (encPair (encPair encH encBits) encBits) encBits
    have htκ1 : ComputableInPolyTime
        (fun t : (((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool) × List Bool => t.1.1.1.1.1.1 - 1 + 1) encT encUnary := by
      dsimp only [encT, encH, encC]; polytime
    have htr : ComputableInPolyTime
        (fun t : (((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool) × List Bool => t.1.1.2) encT encBits := by
      dsimp only [encT, encH, encC]; polytime
    have htw : ComputableInPolyTime
        (fun t : (((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool) × List Bool => t.1.2) encT encBits := by
      dsimp only [encT, encH, encC]; polytime
    have htc0 : ComputableInPolyTime
        (fun t : (((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool) × List Bool => t.2) encT encBits := by
      dsimp only [encT, encH, encC]; polytime
    have hpad := computableInPolyTime_padOrTake.comp (htκ1.prod htw)
    have hv := hG₁.polyTime.comp hpad
    exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend htr hv) htc0).prod
      (ComputableInPolyTime.const ())
  exact hsr.bind_with (hq.bind_with (hsc0.bind_with hret.isOraclePPTOn))

private theorem isOraclePPT_robCxPRFAdv (P₀ : SecretKeyPRC)
    (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    {adv : OracleDistinguisher} (hadv : IsOraclePPT encBool adv) :
    IsOraclePPT encBool (robCxPRFAdv P₀ G₁ adv) := by
  let encIn := encPair encUnary encBits
  let encC := encPair encIn encBits
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 == 0) encIn encBool := by
    dsimp only [encIn]; polytime
  have hgen : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (P₀.genKey (p.1 - 1))) := by
    have hsub : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 - 1) encIn encUnary := by
      dsimp only [encIn]; polytime
    exact (P₀.isPPTOn_genKey.preprocess hsub).isOraclePPTOn
  let resFn (caller : (ℕ × List Bool) × List Bool) (_arg : List Bool) : ℕ :=
    33 * (caller.1.1 - 1 + 1)
  have hres_pt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => resFn p.1 p.2)
      (encPair encC encBits) encUnary := by dsimp only [resFn, encC, encIn]; polytime
  have hrun : IsOraclePPTOn (Operation := Unit) encC (encPair encBool encUnit)
      (fun caller : (ℕ × List Bool) × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (robCxPRFStepHandler P₀ G₁ (caller.1.1 - 1) caller.2))
          (adv (caller.1.1 - 1) [])).run ()) := by
    refine hadv.run_interpret_preprocess_open (operationEncoding := encUnit)
      (stateEncoding := encUnit)
      (prepare := fun caller : (ℕ × List Bool) × List Bool => (caller.1.1 - 1, []))
      (initial := fun _ => ())
      (resources := resFn) (invariant := fun _ _ => True)
      (by dsimp only [encC, encIn]; polytime)
      (isOraclePPT_robCxPRFStepHandler P₀ G₁ hG₁)
      (ComputableInPolyTime.const ())
      (fun _ => trivial) hres_pt ?_
    rintro ⟨⟨n, _⟩, sk₀⟩ ⟨⟨⟩, arg⟩ ⟨⟩ _ ⟨reply, ⟨⟩⟩ hmem
    unfold robCxPRFStepHandler at hmem
    simp only [OracleComp.supportWith_bind, Set.mem_iUnion, OracleComp.supportWith_map,
      Set.mem_image, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨r, hr, _, ⟨w, -, rfl⟩, c₀, hc₀, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, _⟩
    have hrlen : r.length = n - 1 + 1 :=
      BitString.length_of_mem_support_uniformList
        (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hr)
    have hvlen : (G₁ (padOrTake (n - 1 + 1) (List.take (n - 1 + 1) w))).length =
        16 * (n - 1 + 1) := by
      rw [hG₁.length_eq, padOrTake_length]; simp
    have hc₀len : c₀.length = 16 * (n - 1 + 1) :=
      (P₀.encode_length (n - 1) sk₀ c₀
        (by simpa [ProbComp.support_eval] using hc₀)).trans (hP₀Code (n - 1))
    refine ⟨trivial, ?_, by simp [encUnit_apply]⟩
    simp only [List.length_append, hrlen, hvlen, hc₀len, resFn]
    omega
  have hbody : IsOraclePPTOn (Operation := Unit) encIn encBool
      (fun p : ℕ × List Bool => do
        let sk₀ ← ProbOracleComp.sample (P₀.genKey (p.1 - 1))
        let (res, ()) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (robCxPRFStepHandler P₀ G₁ (p.1 - 1) sk₀))
          (adv (p.1 - 1) [])).run ()
        return res) := by
    have hfst : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × (Bool × Unit) => q.2.1)
        (encPair encC (encPair encBool encUnit)) encBool := by dsimp only [encC, encIn]; polytime
    exact hgen.bind_with (hrun.bind_with hfst.isOraclePPTOn)
  exact (IsOraclePPTOn.cond hcond (ComputableInPolyTime.const false).isOraclePPTOn
    hbody).isOraclePPT

/-- Lazy-random-function oracle used in Hybrid `H1`: answers every query by sampling `r ← U_{κ+1}`,
querying `lazyRandomFunctionOracle (κ + 1) (κ + 1) r`, and sampling `c₀ ← P₀.encode κ sk₀`. -/
private noncomputable def h1Oracle (P₀ : SecretKeyPRC) (G₁ : List Bool → List Bool)
    (κ : ℕ) (sk₀ : List Bool) (_q : Unit × List Bool)
    (cache : RandomOracle.Cache (fun _ : BitString (κ + 1) => BitString (κ + 1))) :
    PMF (List Bool × RandomOracle.Cache (fun _ : BitString (κ + 1) => BitString (κ + 1))) :=
  (BitString.uniformList (κ + 1)).bind fun r =>
    (lazyRandomFunctionOracle (κ + 1) (κ + 1) r cache).bind fun (w, cache') =>
      (ProbComp.eval (P₀.encode κ sk₀)).map fun c₀ => (r ++ G₁ w ++ c₀, cache')

/-- Fresh-seed oracle used in Hybrid `H2`: answers every query with `r ← U_{κ+1}`,
`w ← U_{κ+1}`, and `c₀ ← P₀.encode κ sk₀`. -/
private noncomputable def h2Oracle (P₀ : SecretKeyPRC) (G₁ : List Bool → List Bool)
    (κ : ℕ) (sk₀ : List Bool) (_q : Unit × List Bool) (_s : Unit) :
    PMF (List Bool × Unit) :=
  (BitString.uniformList (κ + 1)).bind fun r =>
    (BitString.uniformList (κ + 1)).bind fun w =>
      (ProbComp.eval (P₀.encode κ sk₀)).map fun c₀ => (r ++ G₁ w ++ c₀, ())

/-- Hybrid `H1`: lazy random function replacing `F_prf(k_mask, ·)`. -/
private noncomputable def robCxH1 (P₀ : SecretKeyPRC) (G₁ : List Bool → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) : Game :=
  (ProbComp.eval (P₀.genKey κ)).bind fun sk₀ =>
    (ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) (adv κ []) (fun _ => none)).map Prod.fst

/-- Hybrid `H2`: fresh uniform seeds `w` on every query. -/
private noncomputable def robCxH2 (P₀ : SecretKeyPRC) (G₁ : List Bool → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) : Game :=
  (ProbComp.eval (P₀.genKey κ)).bind fun sk₀ =>
    (ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) (adv κ []) ()).map Prod.fst

/-- Hybrid `H3`: fresh uniform `v ← U_{16(κ+1)}` replacing `G₁(w)`. -/
private noncomputable def robCxH3 (P₀ : SecretKeyPRC) (adv : OracleDistinguisher) (κ : ℕ) : Game :=
  (ProbComp.eval (P₀.genKey κ)).bind fun sk₀ =>
    ProbComp.eval ((adv κ []).run fun _ => do
      let r ← BitString.sampleList (κ + 1)
      let v ← BitString.sampleList (16 * (κ + 1))
      let c₀ ← P₀.encode κ sk₀
      return r ++ v ++ c₀)

/-- Exact identification of `prfRealGame` at `κ + 1` with `(robCxPRC ...).realGame` at `κ`. -/
private lemma eval_prfRealGame_robCxPRFAdv (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (prfRealGame id F_prf (robCxPRFAdv P₀ G₁ adv) (κ + 1)) =
      ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).realGame adv κ) := by
  simp only [prfRealGame, id_eq, robCxPRFAdv, SecretKeyPRC.eval_realGame, eval_robCxPRC_genKey,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ite_false, Nat.add_sub_cancel,
    pmf_norm, BitString.eval_sampleList, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun km hkm => ?_
  have hkmlen : km.length = κ + 1 := BitString.length_of_mem_support_uniformList hkm
  rw [eval_run_eq_runWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
  simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sk₀ _ => ?_
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret, eval_run_eq_runWith]
  simp only [ProbOracleComp.runWith_pure, PMF.map_bind]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q (st : Unit × Unit) =>
      (ProbOracleComp.runWith
        (fun req (_ : Unit) =>
          (ProbComp.eval (pure (prfOracle F_prf (κ + 1) km req.2))).map fun c => (c, ()))
        ((robCxPRFStepHandler P₀ G₁ κ sk₀ q).run st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2)))
    (oracle' := fun _ (_ : Unit) =>
      (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).encode κ (km ++ sk₀))).map
        fun c => (c, ()))
    (represent := fun _ => ())
    (step := by
      intro q ⟨(), ()⟩
      simp only [robCxPRFStepHandler, StateT.run, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
        PMF.pure_map, PMF.pure_bind, PMF.map_comp, Prod.map, id_eq, Function.comp_def,
        eval_robCxPRC_encode, ProbComp.eval_pure,
        List.drop_append_of_le_length (le_of_eq hkmlen.symm),
        List.drop_eq_nil_of_le (le_of_eq hkmlen), List.nil_append,
        padOrTake_append_left hkmlen]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hrlen : r.length = κ + 1 := BitString.length_of_mem_support_uniformList hr
      have hwlen : (F_prf km r).length = κ + 1 := by
        have h := hPRF.length_eq km r (by simp [hkmlen, hrlen])
        simpa [hkmlen] using h
      simp only [prfOracle, hrlen, ite_true, List.take_of_length_le (le_of_eq hwlen),
        padOrTake_of_length_eq hwlen, PMF.map, Function.comp_def])
    (program := adv κ []) (s := ((), ()))
  have hproj := congrArg (PMF.map Prod.fst) hsim
  simpa only [PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using hproj

/-- Exact identification of `prfIdealGame` at `κ + 1` with `robCxH1` at `κ`. -/
private lemma eval_prfIdealGame_robCxPRFAdv (P₀ : SecretKeyPRC)
    (G₁ : List Bool → List Bool) (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (prfIdealGame id id (robCxPRFAdv P₀ G₁ adv) (κ + 1)) =
      robCxH1 P₀ G₁ adv κ := by
  rw [prfIdealGame_eq_lazy]
  simp only [id_eq, robCxPRFAdv, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq,
    ite_false, Nat.add_sub_cancel, ← ProbOracleComp.runWith_eq_run_interpret]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map]
  simp only [Function.comp_def, robCxH1]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sk₀ _ => ?_
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
  simp only [ProbOracleComp.runWith_pure, PMF.map_bind]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q (st : Unit × RandomOracle.Cache (fun _ : BitString (κ + 1) =>
        BitString (κ + 1))) =>
      (ProbOracleComp.runWith
        (fun req s => lazyRandomFunctionOracle (κ + 1) (κ + 1) req.2 s)
        ((robCxPRFStepHandler P₀ G₁ κ sk₀ q).run st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2)))
    (oracle' := h1Oracle P₀ G₁ κ sk₀)
    (represent := Prod.snd)
    (step := by
      intro q ⟨(), cache⟩
      simp only [robCxPRFStepHandler, StateT.run, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
        Prod.map, id_eq, Function.comp_def, h1Oracle]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hrlen : r.length = κ + 1 := BitString.length_of_mem_support_uniformList hr
      have hlazy_len : ∀ w cache',
          (w, cache') ∈ (lazyRandomFunctionOracle (κ + 1) (κ + 1) r cache).support →
          w.length = κ + 1 := by
        intro w cache' hw
        unfold lazyRandomFunctionOracle randomFunctionQuery at hw
        rw [ite_eq_left_iff.mpr fun h => absurd hrlen h] at hw
        simp only [OracleComp.interpret_map, ProbOracleComp.query, OracleComp.interpret_query,
          OracleComp.sumHandler] at hw
        change (w, cache') ∈ ((RandomOracle.answer
          (fun _ => PMF.uniformOfFintype (BitString (κ + 1)))
          (BitString.ofList (κ + 1) r) cache).map fun x => (List.ofFn x.1, x.2)).support at hw
        rw [PMF.mem_support_map_iff] at hw
        rcases hw with ⟨⟨wb, c'⟩, _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        exact List.length_ofFn
      refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      have hwlen : x.1.length = κ + 1 := hlazy_len x.1 x.2 hx
      simp only [List.take_of_length_le (le_of_eq hwlen), padOrTake_of_length_eq hwlen, PMF.map,
        PMF.pure_bind, Function.comp_def])
    (program := adv κ []) (s := ((), fun _ => none))
  have hproj := congrArg (PMF.map Prod.fst) hsim
  simpa only [PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using hproj

/-! ### Hop 1 → 2: Birthday collision bound (`robCxH1` → `robCxH2`) -/

private noncomputable def cacheCard (n : ℕ)
    (cache : RandomOracle.Cache (fun _ : BitString n => BitString n)) : ℕ :=
  (Finset.univ.filter fun x : BitString n => (cache x).isSome).card

private lemma cacheCard_update_le {n : ℕ}
    (cache : RandomOracle.Cache (fun _ : BitString n => BitString n))
    (x y : BitString n) :
    cacheCard n (Function.update cache x (some y)) ≤ cacheCard n cache + 1 := by
  classical
  unfold cacheCard
  have hsub : (Finset.univ.filter fun z : BitString n =>
      (Function.update cache x (some y) z).isSome) ⊆
      insert x (Finset.univ.filter fun z : BitString n => (cache z).isSome) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_cases hzx : z = x
    · exact Finset.mem_insert.mpr (Or.inl hzx)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [Function.update_of_ne hzx] using hz
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma lazyRandomFunctionOracle_of_none {n : ℕ}
    (cache : RandomOracle.Cache (fun _ : BitString n => BitString n))
    {r : List Bool} (hr : r.length = n) (hnone : cache (BitString.ofList n r) = none) :
    lazyRandomFunctionOracle n n r cache =
      (PMF.uniformOfFintype (BitString n)).map fun wb =>
        (List.ofFn wb, Function.update cache (BitString.ofList n r) (some wb)) := by
  classical
  unfold lazyRandomFunctionOracle randomFunctionQuery
  rw [ite_eq_left_iff.mpr fun h => absurd hr h]
  simp only [OracleComp.interpret_map, ProbOracleComp.query, OracleComp.interpret_query,
    OracleComp.sumHandler]
  change (RandomOracle.answer (fun _ => PMF.uniformOfFintype (BitString n))
    (BitString.ofList n r) cache).map (fun x => (List.ofFn x.1, x.2)) = _
  rw [RandomOracle.answer_of_none _ _ _ hnone, PMF.map_comp]
  rfl

/-- Birthday-collision bound between `h1Oracle` (lazy random function) and `h2Oracle` (fresh
independent uniform seeds) over any `m`-query-bounded program. -/
private lemma birthday_h1_h2_bound (P₀ : SecretKeyPRC) (G₁ : List Bool → List Bool)
    (κ : ℕ) (sk₀ : List Bool) :
    ∀ {m : ℕ} {prog : WordOracleComp Unit Bool},
      prog.IsQueryBounded m →
      ∀ (d : ℕ) (cache : RandomOracle.Cache (fun _ : BitString (κ + 1) => BitString (κ + 1))),
        cacheCard (κ + 1) cache ≤ d →
        ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) prog cache).map Prod.fst) true ≤
          ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) prog ()).map Prod.fst) true +
            ((m * (d + m) : ℕ) : ℝ≥0∞) * (((2 : ℝ≥0)⁻¹) ^ (κ + 1) : ℝ≥0∞) ∧
        ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) prog ()).map Prod.fst) true ≤
          ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) prog cache).map Prod.fst) true +
            ((m * (d + m) : ℕ) : ℝ≥0∞) * (((2 : ℝ≥0)⁻¹) ^ (κ + 1) : ℝ≥0∞) := by
  intro m prog hbound
  induction hbound with
  | pure a =>
    intro d cache _
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact ⟨le_add_right le_rfl, le_add_right le_rfl⟩
  | liftBind q cont m' hcont ih =>
    intro d cache hcard
    let stepErr : ℝ≥0∞ := (((2 : ℝ≥0)⁻¹) ^ (κ + 1) : ℝ≥0∞)
    cases q with
    | inl j =>
      simp only [Sum.elim_inl, Nat.add_zero]
      have hrun_inl : ∀ {State : Type}
          (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
          ((ProbOracleComp.runWith oracle
            (OracleComp.query (Sum.inl j) >>= cont) s).map Prod.fst) true =
          ∑' a, ProbComp.unifOracle j a *
            ((ProbOracleComp.runWith oracle (cont a) s).map Prod.fst) true := by
        intro State oracle s
        rw [ProbOracleComp.runWith_eq_run_interpret]
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply,
          ← ProbOracleComp.runWith_eq_run_interpret]
      rw [hrun_inl, hrun_inl]
      constructor
      · calc
          ∑' a, ProbComp.unifOracle j a *
              ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) (cont a) cache).map Prod.fst) true
              ≤ ∑' a, ProbComp.unifOracle j a *
                  (((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) (cont a) ()).map Prod.fst)
                      true +
                    ((m' * (d + m') : ℕ) : ℝ≥0∞) * stepErr) :=
                tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (ih a d cache hcard).1 zero_le
          _ = _ := by
                simp_rw [mul_add]
                rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · calc
          ∑' a, ProbComp.unifOracle j a *
              ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) (cont a) ()).map Prod.fst) true
              ≤ ∑' a, ProbComp.unifOracle j a *
                  (((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) (cont a) cache).map Prod.fst)
                      true +
                    ((m' * (d + m') : ℕ) : ℝ≥0∞) * stepErr) :=
                tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (ih a d cache hcard).2 zero_le
          _ = _ := by
                simp_rw [mul_add]
                rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | inr req =>
      simp only [Sum.elim_inr]
      have hsplit_query : ∀ (f₁ f₂ : List Bool → ℝ≥0∞),
          (∀ r : BitString (κ + 1),
            cache r = none → f₁ (List.ofFn r) ≤ f₂ (List.ofFn r) +
              ((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr) →
          (∀ r : BitString (κ + 1), f₁ (List.ofFn r) ≤ 1) →
          (∑' r : List Bool, BitString.uniformList (κ + 1) r * f₁ r) ≤
            (∑' r : List Bool, BitString.uniformList (κ + 1) r * f₂ r) +
              (((m' + 1) * (d + (m' + 1)) : ℕ) : ℝ≥0∞) * stepErr := by
        intro f₁ f₂ hnone hle1
        have hconv (f : List Bool → ℝ≥0∞) :
            (∑' r : List Bool, BitString.uniformList (κ + 1) r * f r) =
            ∑ r : BitString (κ + 1),
              (PMF.uniformOfFintype (BitString (κ + 1))) r * f (List.ofFn r) := by
          suffices h : (∑' r : List Bool, BitString.uniformList (κ + 1) r * f r) =
              ∑' rb : BitString (κ + 1),
                (PMF.uniformOfFintype (BitString (κ + 1))) rb * f (List.ofFn rb) by
            simpa [tsum_fintype] using h
          simp only [BitString.uniformList, PMF.map_apply]
          trans ∑' r : List Bool, ∑' rb : BitString (κ + 1),
            (if r = List.ofFn rb then
              PMF.uniformOfFintype (BitString (κ + 1)) rb * f r else 0)
          · refine tsum_congr fun r => ?_
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun rb => ?_
            split_ifs <;> simp
          · rw [tsum_comm]
            refine tsum_congr fun rb => ?_
            rw [tsum_eq_single (List.ofFn rb)]
            · simp
            · intro r hr; exact ite_eq_right hr
        rw [hconv f₁, hconv f₂]
        have hpt : ∀ r : BitString (κ + 1),
            (PMF.uniformOfFintype (BitString (κ + 1))) r * f₁ (List.ofFn r) ≤
            (PMF.uniformOfFintype (BitString (κ + 1))) r * f₂ (List.ofFn r) +
              (PMF.uniformOfFintype (BitString (κ + 1))) r *
                (if (cache r).isSome then (1 : ℝ≥0∞) else 0) +
              (PMF.uniformOfFintype (BitString (κ + 1))) r *
                (((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr) := by
          intro r
          cases hc : cache r with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ite_false, mul_zero, add_zero]
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hnone r hc) zero_le
          | some _ =>
            simp only [Option.isSome_some, ite_true, mul_one]
            calc
              (PMF.uniformOfFintype (BitString (κ + 1))) r * f₁ (List.ofFn r)
                  ≤ (PMF.uniformOfFintype (BitString (κ + 1))) r * 1 :=
                    mul_le_mul_of_nonneg_left (hle1 r) zero_le
              _ = (PMF.uniformOfFintype (BitString (κ + 1))) r := mul_one _
              _ ≤ (PMF.uniformOfFintype (BitString (κ + 1))) r * f₂ (List.ofFn r) +
                    (PMF.uniformOfFintype (BitString (κ + 1))) r := le_add_self
              _ ≤ _ := le_add_right le_rfl
        calc
          ∑ r : BitString (κ + 1),
              (PMF.uniformOfFintype (BitString (κ + 1))) r * f₁ (List.ofFn r)
              ≤ ∑ r : BitString (κ + 1),
                  ((PMF.uniformOfFintype (BitString (κ + 1))) r * f₂ (List.ofFn r) +
                   (PMF.uniformOfFintype (BitString (κ + 1))) r *
                     (if (cache r).isSome then (1 : ℝ≥0∞) else 0) +
                   (PMF.uniformOfFintype (BitString (κ + 1))) r *
                     (((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr)) :=
                Finset.sum_le_sum fun r _ => hpt r
          _ = (∑ r : BitString (κ + 1),
                (PMF.uniformOfFintype (BitString (κ + 1))) r * f₂ (List.ofFn r)) +
              ((∑ r : BitString (κ + 1),
                (PMF.uniformOfFintype (BitString (κ + 1))) r *
                  (if (cache r).isSome then (1 : ℝ≥0∞) else 0)) +
               (∑ r : BitString (κ + 1),
                (PMF.uniformOfFintype (BitString (κ + 1))) r *
                  (((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr))) := by
                simp only [Finset.sum_add_distrib, add_assoc]
          _ ≤ (∑ r : BitString (κ + 1),
                (PMF.uniformOfFintype (BitString (κ + 1))) r * f₂ (List.ofFn r)) +
              (((m' + 1) * (d + (m' + 1)) : ℕ) : ℝ≥0∞) * stepErr := by
                refine add_le_add le_rfl ?_
                have hhit : (∑ r : BitString (κ + 1),
                    (PMF.uniformOfFintype (BitString (κ + 1))) r *
                      (if (cache r).isSome then (1 : ℝ≥0∞) else 0)) ≤ (d : ℝ≥0∞) * stepErr := by
                  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
                    Fintype.card_fin]
                  rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
                  have hstep : (((2 ^ (κ + 1) : ℕ) : ℝ≥0∞))⁻¹ = stepErr := by
                    dsimp only [stepErr]; push_cast; rw [ENNReal.inv_pow]
                  rw [hstep]
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le
                have hcont_sum : (∑ r : BitString (κ + 1),
                    (PMF.uniformOfFintype (BitString (κ + 1))) r *
                      (((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr)) =
                    ((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr := by
                  have hsum1 : ∑ r : BitString (κ + 1),
                      (PMF.uniformOfFintype (BitString (κ + 1))) r = 1 := by
                    simpa [tsum_fintype] using
                      PMF.tsum_coe (PMF.uniformOfFintype (BitString (κ + 1)))
                  rw [← Finset.sum_mul, hsum1, one_mul]
                rw [hcont_sum]
                calc
                  (∑ r : BitString (κ + 1),
                      (PMF.uniformOfFintype (BitString (κ + 1))) r *
                        (if (cache r).isSome then (1 : ℝ≥0∞) else 0)) +
                      ((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr
                      ≤ (d : ℝ≥0∞) * stepErr + ((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr :=
                        add_le_add hhit le_rfl
                  _ = ((d + m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr := by
                        rw [← add_mul]; push_cast; rfl
                  _ ≤ (((m' + 1) * (d + (m' + 1)) : ℕ) : ℝ≥0∞) * stepErr := by
                        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le
                        nlinarith
      -- Express both `h1` and `h2` as expectations over `r ← uniformList (κ + 1)`.
      let F₁ (r : List Bool) : ℝ≥0∞ :=
        ((lazyRandomFunctionOracle (κ + 1) (κ + 1) r cache).bind fun (w, cache') =>
          (ProbComp.eval (P₀.encode κ sk₀)).bind fun c₀ =>
            (ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) (cont (r ++ G₁ w ++ c₀)) cache').map
              Prod.fst) true
      let F₂ (r : List Bool) : ℝ≥0∞ :=
        ((BitString.uniformList (κ + 1)).bind fun w =>
          (ProbComp.eval (P₀.encode κ sk₀)).bind fun c₀ =>
            (ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) (cont (r ++ G₁ w ++ c₀)) ()).map
              Prod.fst) true
      have hL : ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀)
          (OracleComp.query (Sum.inr req) >>= cont) cache).map Prod.fst) true =
          ∑' r : List Bool, BitString.uniformList (κ + 1) r * F₁ r := by
        change ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀)
          (ProbOracleComp.query req >>= cont) cache).map Prod.fst) true = _
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h1Oracle,
          PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_apply, F₁]
      have hR : ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀)
          (OracleComp.query (Sum.inr req) >>= cont) ()).map Prod.fst) true =
          ∑' r : List Bool, BitString.uniformList (κ + 1) r * F₂ r := by
        change ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀)
          (ProbOracleComp.query req >>= cont) ()).map Prod.fst) true = _
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h2Oracle,
          PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_apply, F₂]
      have hnone_both : ∀ r : BitString (κ + 1), cache r = none →
          F₁ (List.ofFn r) ≤ F₂ (List.ofFn r) + ((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr ∧
          F₂ (List.ofFn r) ≤ F₁ (List.ofFn r) + ((m' * (d + 1 + m') : ℕ) : ℝ≥0∞) * stepErr := by
        intro r hrnone
        have hlen : (List.ofFn r).length = κ + 1 := List.length_ofFn
        have hof : BitString.ofList (κ + 1) (List.ofFn r) = r := BitString.ofList_ofFn r
        have hlazy := lazyRandomFunctionOracle_of_none cache hlen (by rwa [hof])
        rw [hof] at hlazy
        have hF₁ : F₁ (List.ofFn r) =
            ∑' wb : BitString (κ + 1), (PMF.uniformOfFintype (BitString (κ + 1))) wb *
              ∑' c₀ : List Bool, (ProbComp.eval (P₀.encode κ sk₀)) c₀ *
                ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀)
                  (cont (List.ofFn r ++ G₁ (List.ofFn wb) ++ c₀))
                  (Function.update cache r (some wb))).map Prod.fst) true := by
          dsimp only [F₁]
          rw [hlazy, PMF.bind_map]
          simp only [Function.comp_def, PMF.bind_apply]
        have hF₂ : F₂ (List.ofFn r) =
            ∑' wb : BitString (κ + 1), (PMF.uniformOfFintype (BitString (κ + 1))) wb *
              ∑' c₀ : List Bool, (ProbComp.eval (P₀.encode κ sk₀)) c₀ *
                ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀)
                  (cont (List.ofFn r ++ G₁ (List.ofFn wb) ++ c₀)) ()).map Prod.fst) true := by
          simp only [F₂, BitString.uniformList, PMF.bind_map, Function.comp_def, PMF.bind_apply]
        have hadd (p : PMF (BitString (κ + 1))) (q_pmf : PMF (List Bool))
            (A B : BitString (κ + 1) → List Bool → ℝ≥0∞) (E : ℝ≥0∞)
            (hAB : ∀ wb c₀, A wb c₀ ≤ B wb c₀ + E) :
            (∑' wb, p wb * ∑' c₀, q_pmf c₀ * A wb c₀) ≤
            (∑' wb, p wb * ∑' c₀, q_pmf c₀ * B wb c₀) + E := by
          calc
            (∑' wb, p wb * ∑' c₀, q_pmf c₀ * A wb c₀)
                ≤ ∑' wb, p wb * ∑' c₀, q_pmf c₀ * (B wb c₀ + E) :=
                  tsum_le_tsum fun wb => mul_le_mul_of_nonneg_left
                    (tsum_le_tsum fun c₀ => mul_le_mul_of_nonneg_left (hAB wb c₀) zero_le) zero_le
            _ = ∑' wb, (p wb * (∑' c₀, q_pmf c₀ * B wb c₀) + p wb * E) := by
                  refine tsum_congr fun wb => ?_
                  simp_rw [mul_add]
                  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, mul_add]
            _ = (∑' wb, p wb * ∑' c₀, q_pmf c₀ * B wb c₀) + E := by
                  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [hF₁, hF₂]
        constructor
        · exact hadd _ _ _ _ _ fun wb c₀ =>
            (ih (List.ofFn r ++ G₁ (List.ofFn wb) ++ c₀) (d + 1)
              (Function.update cache r (some wb))
              ((cacheCard_update_le cache r wb).trans (Nat.add_le_add_right hcard 1))).1
        · exact hadd _ _ _ _ _ fun wb c₀ =>
            (ih (List.ofFn r ++ G₁ (List.ofFn wb) ++ c₀) (d + 1)
              (Function.update cache r (some wb))
              ((cacheCard_update_le cache r wb).trans (Nat.add_le_add_right hcard 1))).2
      rw [hL, hR]
      exact ⟨hsplit_query F₁ F₂ (fun r hr => (hnone_both r hr).1) (fun r => PMF.coe_le_one _ _),
        hsplit_query F₂ F₁ (fun r hr => (hnone_both r hr).2) (fun r => PMF.coe_le_one _ _)⟩

private lemma h1_h2_negligible (P₀ : SecretKeyPRC) (G₁ : List Bool → List Bool)
    {adv : OracleDistinguisher} (hadv : IsOraclePPT encBool adv) :
    Negligible fun κ => Game.advantage (robCxH1 P₀ G₁ adv κ) (robCxH2 P₀ G₁ adv κ) := by
  obtain ⟨cq, dq, hq⟩ := hadv.query_bounds
  let Q (κ : ℕ) : ℕ := cq * (κ + 2) ^ dq
  have hQ_poly : PolynomiallyBounded (fun κ => Q κ * Q κ) := by
    rw [polynomiallyBounded_iff_le]
    refine ⟨(cq * 2 ^ dq) * (cq * 2 ^ dq), 2 * dq, fun κ => ?_⟩
    have h1 : Q κ ≤ cq * 2 ^ dq * (κ + 1) ^ dq := by
      dsimp only [Q]
      have hle : κ + 2 ≤ 2 * (κ + 1) := by omega
      calc
        cq * (κ + 2) ^ dq ≤ cq * (2 * (κ + 1)) ^ dq :=
          Nat.mul_le_mul_left cq (Nat.pow_le_pow_left hle dq)
        _ = cq * 2 ^ dq * (κ + 1) ^ dq := by rw [mul_pow]; ring
    calc
      Q κ * Q κ ≤ (cq * 2 ^ dq * (κ + 1) ^ dq) * (cq * 2 ^ dq * (κ + 1) ^ dq) :=
        Nat.mul_le_mul h1 h1
      _ = (cq * 2 ^ dq) * (cq * 2 ^ dq) * (κ + 1) ^ (2 * dq) := by
        rw [two_mul, pow_add]; ring
  have hneg : Negligible fun κ => ((Q κ * Q κ : ℕ) : ℝ≥0) * (((2 : ℝ≥0)⁻¹) ^ (κ + 1)) := by
    have hgeom : Negligible fun κ => ((2 : ℝ≥0)⁻¹) ^ (κ + 1) := by
      have hg := negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
      refine negligible_of_le hg fun κ => ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right zero_le (by norm_num)
    exact hgeom.polynomiallyBounded_mul hQ_poly
  refine negligible_of_le hneg fun κ => ?_
  have hqb : (adv κ []).IsQueryBounded (Q κ) := by
    simpa [Q] using (hq κ []).1
  have hbd_both : ∀ sk₀,
      ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) (adv κ []) (fun _ => none)).map Prod.fst)
          true ≤
        ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) (adv κ []) ()).map Prod.fst) true +
          (((Q κ * Q κ : ℕ) : ℝ≥0) * (((2 : ℝ≥0)⁻¹) ^ (κ + 1)) : ℝ≥0) ∧
      ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) (adv κ []) ()).map Prod.fst) true ≤
        ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) (adv κ []) (fun _ => none)).map Prod.fst)
            true +
          (((Q κ * Q κ : ℕ) : ℝ≥0) * (((2 : ℝ≥0)⁻¹) ^ (κ + 1)) : ℝ≥0) := by
    intro sk₀
    have h := birthday_h1_h2_bound P₀ G₁ κ sk₀ hqb 0 (fun _ => none) (by simp [cacheCard])
    simpa [zero_add, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.inv_pow] using h
  refine advantage_le_of_ennreal_le ?_ ?_
  · simp only [robCxH1, robCxH2, PMF.bind_apply]
    calc
      ∑' sk₀, (ProbComp.eval (P₀.genKey κ)) sk₀ *
          ((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) (adv κ []) (fun _ => none)).map
            Prod.fst) true
          ≤ ∑' sk₀, (ProbComp.eval (P₀.genKey κ)) sk₀ *
              (((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) (adv κ []) ()).map Prod.fst) true +
                ↑(((Q κ * Q κ : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (κ + 1))) :=
            tsum_le_tsum fun sk₀ => mul_le_mul_of_nonneg_left (hbd_both sk₀).1 zero_le
      _ = _ := by
            simp_rw [mul_add]
            rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · simp only [robCxH1, robCxH2, PMF.bind_apply]
    calc
      ∑' sk₀, (ProbComp.eval (P₀.genKey κ)) sk₀ *
          ((ProbOracleComp.runWith (h2Oracle P₀ G₁ κ sk₀) (adv κ []) ()).map Prod.fst) true
          ≤ ∑' sk₀, (ProbComp.eval (P₀.genKey κ)) sk₀ *
              (((ProbOracleComp.runWith (h1Oracle P₀ G₁ κ sk₀) (adv κ []) (fun _ => none)).map
                Prod.fst) true +
                ↑(((Q κ * Q κ : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (κ + 1))) :=
            tsum_le_tsum fun sk₀ => mul_le_mul_of_nonneg_left (hbd_both sk₀).2 zero_le
      _ = _ := by
            simp_rw [mul_add]
            rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Hop 2 → 3: Parallel PRG hybrid (`robCxH2` → `robCxH3`) via `replicate_bind` -/

/-- Closed `ProbComp` handler consuming one presampled `16(κ+1)`-bit value `v` per query. -/
private noncomputable def robCxPresampleOracle (P₀ : SecretKeyPRC) (κ : ℕ) (sk₀ : List Bool)
    (v : List Bool) (_req : Unit × List Bool) (_s : Unit) : ProbComp (List Bool × Unit) := do
  let r ← BitString.sampleList (κ + 1)
  let c₀ ← P₀.encode κ sk₀
  return (r ++ padOrTake (16 * (κ + 1)) v ++ c₀, ())

private lemma h2_h3_negligible (P₀ : SecretKeyPRC) (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    {adv : OracleDistinguisher} (hadv : IsOraclePPT encBool adv) :
    Negligible fun κ => Game.advantage (robCxH2 P₀ G₁ adv κ) (robCxH3 P₀ adv κ) := by
  obtain ⟨cq, dq, hq⟩ := hadv.query_bounds
  let count (n : ℕ) : ℕ := cq * (n + 1) ^ dq
  have hcount : ComputableInPolyTime count encUnary encUnary := by dsimp only [count]; polytime
  let orig (n : ℕ) : ProbComp (List Bool) := BitString.sampleList n >>= fun w => pure (G₁ w)
  let repl (n : ℕ) : ProbComp (List Bool) := BitString.sampleList (if n = 0 then 1 else 16 * n)
  have horig : IsPPTOn encUnary encBits orig := by
    dsimp only [orig]
    have _ : IsPPTOn encUnary encBits BitString.sampleList := isPPTOn_sampleList
    have _ := hG₁.polyTime
    ppt
  have hrepl : IsPPTOn encUnary encBits repl :=
    isPPTOn_sampleList.preprocess hG₁.polyTime_length
  have hind_one : ComputationallyIndistinguishable (fun n => ProbComp.eval (orig n))
      (fun n => ProbComp.eval (repl n)) := by
    have h := hG₁.indistinguishable
    have heq1 : (fun n => ProbComp.eval (orig n)) = generatorEnsemble G₁ := by
      funext n
      simp [orig, generatorEnsemble, pmf_norm, BitString.eval_sampleList, PMF.map,
        Function.comp_def]
    have heq2 : (fun n => ProbComp.eval (repl n)) =
        fun n => BitString.uniformList (if n = 0 then 1 else 16 * n) := by
      funext n; simp [repl, BitString.eval_sampleList]
    rw [heq1, heq2]; exact h
  let process (n : ℕ) (vs : List (List Bool)) : ProbComp (List Bool) :=
    if n == 0 then pure [false]
    else do
      let κ := n - 1
      let sk₀ ← P₀.genKey κ
      let (res, _, _) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (OracleComp.withSampleList [] (robCxPresampleOracle P₀ κ sk₀)))
        (adv κ [])).run ((), vs)
      return [res]
  have hprocess : IsPPTOn (encPair encUnary (encList encBits)) encBits
      (fun p => process p.1 p.2) := by
    let encIn := encPair encUnary (encList encBits)
    let encC := encPair encIn encBits
    have hcond : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.1 == 0) encIn encBool := by
      dsimp only [encIn]; polytime
    have hgen : IsPPTOn encIn encBits (fun p : ℕ × List (List Bool) => P₀.genKey (p.1 - 1)) := by
      have hsub : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.1 - 1)
          encIn encUnary := by
        dsimp only [encIn]; polytime
      exact P₀.isPPTOn_genKey.preprocess hsub
    have horacle : IsPPTOn
        (encPair (encPair encC encBits) (encPair (encPair encUnit encBits) encUnit))
        (encPair encBits encUnit)
        (fun x : (((ℕ × List (List Bool)) × List Bool) × List Bool) ×
            ((Unit × List Bool) × Unit) =>
          robCxPresampleOracle P₀ (x.1.1.1.1 - 1) x.1.1.2 x.1.2 x.2.1 x.2.2) := by
      let encO := encPair (encPair encC encBits) (encPair (encPair encUnit encBits) encUnit)
      have hκ1 : ComputableInPolyTime
          (fun x : (((ℕ × List (List Bool)) × List Bool) × List Bool) ×
              ((Unit × List Bool) × Unit) => x.1.1.1.1 - 1 + 1) encO encUnary := by
        dsimp only [encO, encC, encIn]; polytime
      have hsr : IsPPTOn encO encBits
          (fun x => BitString.sampleList (x.1.1.1.1 - 1 + 1)) :=
        isPPTOn_sampleList.preprocess hκ1
      have hsc0 : IsPPTOn (encPair encO encBits) encBits
          (fun y => P₀.encode (y.1.1.1.1.1 - 1) y.1.1.1.2) := by
        have harg : ComputableInPolyTime
            (fun y : ((((ℕ × List (List Bool)) × List Bool) × List Bool) ×
                ((Unit × List Bool) × Unit)) × List Bool => (y.1.1.1.1.1 - 1, y.1.1.1.2))
            (encPair encO encBits) (encPair encUnary encBits) := by
          dsimp only [encO, encC, encIn]; polytime
        exact P₀.encode_ppt.preprocess harg
      have hret : ComputableInPolyTime
          (fun z : (((((ℕ × List (List Bool)) × List Bool) × List Bool) ×
              ((Unit × List Bool) × Unit)) × List Bool) × List Bool =>
            (z.1.2 ++ padOrTake (16 * (z.1.1.1.1.1.1 - 1 + 1)) z.1.1.1.2 ++ z.2, ()))
          (encPair (encPair encO encBits) encBits) (encPair encBits encUnit) := by
        let encZ := encPair (encPair encO encBits) encBits
        have hz16 : ComputableInPolyTime
            (fun z : (((((ℕ × List (List Bool)) × List Bool) × List Bool) ×
                ((Unit × List Bool) × Unit)) × List Bool) × List Bool =>
              16 * (z.1.1.1.1.1.1 - 1 + 1)) encZ encUnary := by
          dsimp only [encZ, encO, encC, encIn]; polytime
        have hzv : ComputableInPolyTime
            (fun z : (((((ℕ × List (List Bool)) × List Bool) × List Bool) ×
                ((Unit × List Bool) × Unit)) × List Bool) × List Bool => z.1.1.1.2)
            encZ encBits := by
          dsimp only [encZ, encO, encC, encIn]; polytime
        have hzr : ComputableInPolyTime
            (fun z : (((((ℕ × List (List Bool)) × List Bool) × List Bool) ×
                ((Unit × List Bool) × Unit)) × List Bool) × List Bool => z.1.2) encZ encBits := by
          dsimp only [encZ, encO, encC, encIn]; polytime
        have hzc0 : ComputableInPolyTime
            (fun z : (((((ℕ × List (List Bool)) × List Bool) × List Bool) ×
                ((Unit × List Bool) × Unit)) × List Bool) × List Bool => z.2) encZ encBits := by
          dsimp only [encZ, encO, encC, encIn]; polytime
        have hpad := computableInPolyTime_padOrTake.comp (hz16.prod hzv)
        exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hzr hpad) hzc0).prod
          (ComputableInPolyTime.const ())
      exact hsr.bind_with (hsc0.bind_with hret.isPPTOn)
    let resFn (c : (ℕ × List (List Bool)) × List Bool) (_arg : List Bool) : ℕ :=
      33 * (c.1.1 - 1 + 1)
    have hres_pt : ComputableInPolyTime
        (fun p : ((ℕ × List (List Bool)) × List Bool) × List Bool => resFn p.1 p.2)
        (encPair encC encBits) encUnary := by dsimp only [resFn, encC, encIn]; polytime
    have hrun : IsPPTOn encC (encPair encBool (encPair encUnit (encList encBits)))
        (fun c : (ℕ × List (List Bool)) × List Bool =>
          (OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
              (OracleComp.withSampleList [] (robCxPresampleOracle P₀ (c.1.1 - 1) c.2)))
            (adv (c.1.1 - 1) [])).run ((), c.1.2)) := by
      refine hadv.run_interpret_withSampleList (operationEncoding := encUnit)
        (stateEncoding := encUnit) (valueEncoding := encBits)
        (fallback := [])
        (prepare := fun c : (ℕ × List (List Bool)) × List Bool => (c.1.1 - 1, []))
        (initial := fun _ => ())
        (values := fun c : (ℕ × List (List Bool)) × List Bool => c.1.2)
        (resources := resFn) (invariant := fun _ _ => True)
        (by dsimp only [encC, encIn]; polytime)
        horacle
        (ComputableInPolyTime.const ())
        (by dsimp only [encC, encIn]; polytime)
        (fun _ => trivial) hres_pt ?_
      rintro ⟨⟨n, _⟩, sk₀⟩ v ⟨⟨⟩, arg⟩ ⟨⟩ _ ⟨reply, ⟨⟩⟩ hmem
      unfold robCxPresampleOracle at hmem
      simp only [pmf_norm, BitString.eval_sampleList, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hmem
      rcases hmem with ⟨r, hr, c₀, hc₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
      have hrlen : r.length = n - 1 + 1 := BitString.length_of_mem_support_uniformList hr
      have hc₀len : c₀.length = 16 * (n - 1 + 1) :=
        (P₀.encode_length (n - 1) sk₀ c₀ hc₀).trans (hP₀Code (n - 1))
      refine ⟨trivial, ?_, by simp [encUnit_apply]⟩
      simp only [List.length_append, hrlen, padOrTake_length, hc₀len, resFn]
      omega
    have hpost : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × List Bool) × (Bool × (Unit × List (List Bool))) =>
          [q.2.1])
        (encPair encC (encPair encBool (encPair encUnit (encList encBits)))) encBits := by
      have h1 : ComputableInPolyTime
          (fun q : ((ℕ × List (List Bool)) × List Bool) × (Bool × (Unit × List (List Bool))) =>
            q.2.1)
          (encPair encC (encPair encBool (encPair encUnit (encList encBits)))) encBool := by
        dsimp only [encC, encIn]; polytime
      exact ComputableInPolyTime.ite h1 (ComputableInPolyTime.const [true])
        (ComputableInPolyTime.const [false]) |>.of_enc_eq fun q => by cases q.2.1 <;> rfl
    have hbody : IsPPTOn encIn encBits (fun p : ℕ × List (List Bool) => do
        let sk₀ ← P₀.genKey (p.1 - 1)
        let (res, _, _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (OracleComp.withSampleList [] (robCxPresampleOracle P₀ (p.1 - 1) sk₀)))
          (adv (p.1 - 1) [])).run ((), p.2)
        return [res]) := hgen.bind_with (hrun.bind_with hpost.isPPTOn)
    exact IsPPTOn.ite hcond (ComputableInPolyTime.const [false]).isPPTOn hbody
  have hrep := ComputationallyIndistinguishable.replicate_bind horig hrepl hind_one hcount hprocess
  let D : Distinguisher := fun _ bs => pure (bs.headD false)
  have hD : IsPPT encBool D := by
    have h : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
        (encPair encUnary encBits) encBool := by polytime
    exact h.isPPTOn
  have hneg_shifted := negligible_shift_succ (hrep D hD)
  -- Identify the `orig` and `repl` sides at `n = κ + 1` with `robCxH2` and `robCxH3`.
  have hside : ∀ κ,
      distinguishingGame
        (ProbComp.eval (OracleComp.replicate (count (κ + 1)) (orig (κ + 1)) >>= process (κ + 1)))
        (D (κ + 1)) = robCxH2 P₀ G₁ adv κ ∧
      distinguishingGame
        (ProbComp.eval (OracleComp.replicate (count (κ + 1)) (repl (κ + 1)) >>= process (κ + 1)))
        (D (κ + 1)) = robCxH3 P₀ adv κ := by
    intro κ
    have hqb : (adv κ []).IsQueryBounded (count (κ + 1)) := by
      simpa [count] using (hq κ []).1
    have hgen_side (src : ProbComp (List Bool))
        (hlen : ∀ v ∈ (ProbComp.eval src).support, v.length = 16 * (κ + 1)) :
        distinguishingGame
          (ProbComp.eval (OracleComp.replicate (count (κ + 1)) src >>= process (κ + 1)))
          (D (κ + 1)) =
        (ProbComp.eval (P₀.genKey κ)).bind fun sk₀ =>
          (ProbOracleComp.runWith
            (fun _ (_ : Unit) =>
              (ProbComp.eval src).bind fun v =>
                (BitString.uniformList (κ + 1)).bind fun r =>
                  (ProbComp.eval (P₀.encode κ sk₀)).map fun c₀ => (r ++ v ++ c₀, ()))
            (adv κ []) ()).map Prod.fst := by
      simp only [distinguishingGame_eq_bind, D, process, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, beq_iff_eq, ite_false, Nat.add_sub_cancel, pmf_norm, PMF.bind_bind,
        PMF.pure_bind, List.headD_cons]
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun sk₀ _ => ?_
      have hpres := hqb.eval_presample src [] (robCxPresampleOracle P₀ κ sk₀) ()
      have hproj := congrArg (PMF.map Prod.fst) hpres
      simp only [pmf_norm, PMF.map_bind, PMF.map_comp, Function.comp_def,
        eval_run_interpret_probComp] at hproj
      simp only [StateT.run] at hproj
      simp only [eval_run_interpret_probComp]
      rw [show (ProbComp.eval (OracleComp.replicate (count (κ + 1)) src)).bind (fun a =>
          (ProbOracleComp.runWith
              (fun q s => ProbComp.eval
                ((OracleComp.withSampleList [] (robCxPresampleOracle P₀ κ sk₀) q).run s))
              (adv κ []) ((), a)).bind fun a_1 => PMF.pure a_1.1) =
          (ProbOracleComp.runWith
            (fun q s =>
              ProbComp.eval (src >>= fun value => robCxPresampleOracle P₀ κ sk₀ value q s))
            (adv κ []) ()).map Prod.fst from by
        simpa only [StateT.run, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
          using hproj]
      congr 1
      refine congrArg (fun o => ProbOracleComp.runWith o (adv κ []) ()) ?_
      funext q ⟨⟩
      simp only [robCxPresampleOracle, pmf_norm, BitString.eval_sampleList]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
      rw [padOrTake_of_length_eq (hlen v hv)]
      simp [PMF.map, Function.comp_def]
    constructor
    · rw [hgen_side (orig (κ + 1)) (by
        intro v hv
        simp only [orig, pmf_norm, BitString.eval_sampleList, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hv
        rcases hv with ⟨w, hw, rfl⟩
        rw [hG₁.length_eq, BitString.length_of_mem_support_uniformList hw]
        simp)]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun sk₀ _ => ?_
      congr 1
      refine congrArg (fun o => ProbOracleComp.runWith o (adv κ []) ()) ?_
      funext q ⟨⟩
      simp only [orig, h2Oracle, pmf_norm, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
    · rw [hgen_side (repl (κ + 1)) (by
        intro v hv
        have h := BitString.length_of_mem_support_uniformList
          (by simpa [repl, BitString.eval_sampleList] using hv)
        simpa using h)]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun sk₀ _ => ?_
      rw [eval_run_eq_runWith]
      congr 1
      refine congrArg (fun o => ProbOracleComp.runWith o (adv κ []) ()) ?_
      funext q ⟨⟩
      simp only [repl, pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      rw [PMF.bind_comm]
  simpa only [fun κ => (hside κ).1, fun κ => (hside κ).2] using hneg_shifted

/-! ### Hop 3 → 4: Underlying PRC pseudorandomness (`robCxH3` → `robCxPRC.idealGame`) -/

private noncomputable def robCxP0StepHandler (κ : ℕ) (_req : Unit × List Bool) :
    StateT Unit (WordOracleComp Unit) (List Bool) := fun () => do
  let r ← ProbOracleComp.sample (BitString.sampleList (κ + 1))
  let v ← ProbOracleComp.sample (BitString.sampleList (16 * (κ + 1)))
  let c₀ ← List.take (16 * (κ + 1)) <$> ProbOracleComp.query ((), [])
  return (r ++ v ++ c₀, ())

private noncomputable def robCxP0Adv (adv : OracleDistinguisher) : OracleDistinguisher :=
  fun κ _ => do
    let (res, ()) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (robCxP0StepHandler κ))
      (adv κ [])).run ()
    return res

private theorem isOraclePPT_robCxP0Adv {adv : OracleDistinguisher}
    (hadv : IsOraclePPT encBool adv) :
    IsOraclePPT encBool (robCxP0Adv adv) := by
  let encIn := encPair encUnary encBits
  have hstep : IsOraclePPTOn (Operation := Unit)
      (encPair encIn (encPair (encPair encUnit encBits) encUnit))
      (encPair encBits encUnit)
      (fun x : (ℕ × List Bool) × ((Unit × List Bool) × Unit) =>
        robCxP0StepHandler x.1.1 x.2.1 x.2.2) := by
    let encH := encPair encIn (encPair (encPair encUnit encBits) encUnit)
    have hxκ1 : ComputableInPolyTime
        (fun x : (ℕ × List Bool) × ((Unit × List Bool) × Unit) => x.1.1 + 1) encH encUnary := by
      dsimp only [encH, encIn]; polytime
    have hx16 : ComputableInPolyTime
        (fun x : (ℕ × List Bool) × ((Unit × List Bool) × Unit) => 16 * (x.1.1 + 1))
        encH encUnary := by dsimp only [encH, encIn]; polytime
    have hsr : IsOraclePPTOn (Operation := Unit) encH encBits
        (fun x => ProbOracleComp.sample (BitString.sampleList (x.1.1 + 1))) :=
      (isPPTOn_sampleList.preprocess hxκ1).isOraclePPTOn
    have hsv : IsOraclePPTOn (Operation := Unit) (encPair encH encBits) encBits
        (fun y => ProbOracleComp.sample (BitString.sampleList (16 * (y.1.1.1 + 1)))) :=
      (isPPTOn_sampleList.preprocess
        (hx16.comp (ComputableInPolyTime.fst encH encBits))).isOraclePPTOn
    have hq : IsOraclePPTOn (Operation := Unit) (encPair (encPair encH encBits) encBits) encBits
        (fun z => List.take (16 * (z.1.1.1.1 + 1)) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) :=
      IsOraclePPTOn.query_take () (ComputableInPolyTime.const [])
        (hx16.comp ((ComputableInPolyTime.fst encH encBits).comp
          (ComputableInPolyTime.fst (encPair encH encBits) encBits)))
    have hret : ComputableInPolyTime
        (fun t : ((((ℕ × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) × List Bool) ×
            List Bool => (t.1.1.2 ++ t.1.2 ++ t.2, ()))
        (encPair (encPair (encPair encH encBits) encBits) encBits) (encPair encBits encUnit) := by
      let encT := encPair (encPair (encPair encH encBits) encBits) encBits
      have htr : ComputableInPolyTime
          (fun t : ((((ℕ × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) × List Bool) ×
              List Bool => t.1.1.2) encT encBits := by dsimp only [encT, encH, encIn]; polytime
      have htv : ComputableInPolyTime
          (fun t : ((((ℕ × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) × List Bool) ×
              List Bool => t.1.2) encT encBits := by dsimp only [encT, encH, encIn]; polytime
      have htc0 : ComputableInPolyTime
          (fun t : ((((ℕ × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) × List Bool) ×
              List Bool => t.2) encT encBits := by dsimp only [encT, encH, encIn]; polytime
      exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend htr htv) htc0).prod
        (ComputableInPolyTime.const ())
    exact hsr.bind_with (hsv.bind_with (hq.bind_with hret.isOraclePPTOn))
  let resFn (caller : ℕ × List Bool) (_arg : List Bool) : ℕ := 33 * (caller.1 + 1)
  have hres_pt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => resFn p.1 p.2)
      (encPair encIn encBits) encUnary := by dsimp only [resFn, encIn]; polytime
  have hrun : IsOraclePPTOn (Operation := Unit) encIn (encPair encBool encUnit)
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (robCxP0StepHandler caller.1))
          (adv caller.1 [])).run ()) := by
    refine hadv.run_interpret_preprocess_open (operationEncoding := encUnit)
      (stateEncoding := encUnit)
      (prepare := fun caller : ℕ × List Bool => (caller.1, []))
      (initial := fun _ => ())
      (resources := resFn) (invariant := fun _ _ => True)
      (by dsimp only [encIn]; polytime)
      hstep
      (ComputableInPolyTime.const ())
      (fun _ => trivial) hres_pt ?_
    rintro ⟨κ, _⟩ ⟨⟨⟩, arg⟩ ⟨⟩ _ ⟨reply, ⟨⟩⟩ hmem
    unfold robCxP0StepHandler at hmem
    simp only [OracleComp.supportWith_bind, Set.mem_iUnion, OracleComp.supportWith_map,
      Set.mem_image, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨r, hr, v, hv, _, ⟨c₀, -, rfl⟩, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, _⟩
    have hrlen : r.length = κ + 1 :=
      BitString.length_of_mem_support_uniformList
        (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hr)
    have hvlen : v.length = 16 * (κ + 1) :=
      BitString.length_of_mem_support_uniformList
        (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hv)
    have hc₀len : (List.take (16 * (κ + 1)) c₀).length ≤ 16 * (κ + 1) := List.length_take_le _ _
    refine ⟨trivial, ?_, by simp [encUnit_apply]⟩
    simp only [List.length_append, hrlen, hvlen, resFn]
    omega
  have hfst : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (Bool × Unit) => q.2.1)
      (encPair encIn (encPair encBool encUnit)) encBool := by dsimp only [encIn]; polytime
  exact (hrun.bind_with hfst.isOraclePPTOn).isOraclePPT

private lemma eval_robCxP0Adv_run (κ : ℕ) (adv : OracleDistinguisher)
    (dist : ProbComp (List Bool))
    (hlen : ∀ c₀ ∈ (ProbComp.eval dist).support, c₀.length = 16 * (κ + 1)) :
    ProbComp.eval ((robCxP0Adv adv κ []).run fun _ => dist) =
      ProbComp.eval ((adv κ []).run fun _ => do
        let r ← BitString.sampleList (κ + 1)
        let v ← BitString.sampleList (16 * (κ + 1))
        let c₀ ← dist
        return r ++ v ++ c₀) := by
  rw [eval_run_eq_runWith, eval_run_eq_runWith]
  simp only [robCxP0Adv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_pure, PMF.map_bind]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q (st : Unit × Unit) =>
      (ProbOracleComp.runWith
        (fun _ (_ : Unit) => (ProbComp.eval dist).map fun c₀ => (c₀, ()))
        ((robCxP0StepHandler κ q).run st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2)))
    (oracle' := fun _ (_ : Unit) =>
      (ProbComp.eval (do
        let r ← BitString.sampleList (κ + 1)
        let v ← BitString.sampleList (16 * (κ + 1))
        let c₀ ← dist
        return r ++ v ++ c₀)).map fun c => (c, ()))
    (represent := fun _ => ())
    (step := by
      intro q ⟨(), ()⟩
      simp only [robCxP0StepHandler, StateT.run, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
        Prod.map, id_eq, Function.comp_def, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun c₀ hc₀ => ?_
      rw [List.take_of_length_le (le_of_eq (hlen c₀ hc₀))])
    (program := adv κ []) (s := ((), ()))
  have hproj := congrArg (PMF.map Prod.fst) hsim
  simpa only [PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using hproj

private lemma h3_h4_negligible (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Pseudo : P₀.IsPseudorandom)
    {adv : OracleDistinguisher} (hadv : IsOraclePPT encBool adv) :
    Negligible fun κ =>
      Game.advantage (robCxH3 P₀ adv κ)
        (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).idealGame adv κ)) := by
  have hneg := hP₀Pseudo (robCxP0Adv adv) (isOraclePPT_robCxP0Adv hadv)
  have hEq : ∀ κ,
      ProbComp.eval (P₀.realGame (robCxP0Adv adv) κ) = robCxH3 P₀ adv κ ∧
      ProbComp.eval (P₀.idealGame (robCxP0Adv adv) κ) =
        ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).idealGame adv κ) := by
    intro κ
    constructor
    · simp only [SecretKeyPRC.eval_realGame, robCxH3]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun sk₀ _ => ?_
      exact eval_robCxP0Adv_run κ adv (P₀.encode κ sk₀) fun c₀ hc₀ =>
        (P₀.encode_length κ sk₀ c₀ hc₀).trans (hP₀Code κ)
    · simp only [SecretKeyPRC.eval_idealGame]
      rw [eval_robCxP0Adv_run κ adv (BitString.sampleList (P₀.codeLen κ)) (fun c₀ hc₀ =>
        (BitString.length_of_mem_support_uniformList
          (by simpa [BitString.eval_sampleList] using hc₀)).trans (hP₀Code κ))]
      simp only [ProbOracleComp.eval_run, robCxPRC_codeLen]
      congr 1
      funext q
      cases q with
      | inl k => rfl
      | inr req =>
        simp only [OracleComp.sumHandler, pmf_norm, BitString.eval_sampleList, hP₀Code]
        have h33 : 33 * (κ + 1) = (κ + 1) + (16 * (κ + 1) + 16 * (κ + 1)) := by omega
        conv_rhs => rw [h33, BitString.uniformList_add]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
        conv_rhs => rw [BitString.uniformList_add, PMF.map_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
        simp only [Function.comp_def, List.append_assoc, PMF.map, PMF.bind_bind, PMF.pure_bind]
  simpa only [fun κ => (hEq κ).1, fun κ => (hEq κ).2] using hneg

/-! ### Main result: Pseudorandomness of `robCxPRC` -/

/-- `robCxPRC` is a pseudorandom secret-key PRC whenever `F_prf` is a PRF, `G₁` is a PRG with
stretch `m ↦ if m = 0 then 1 else 16 * m`, and `P₀` is a pseudorandom secret-key PRC with
`P₀.codeLen κ = 16 * (κ + 1)`. -/
theorem robCxPRC_isPseudorandom (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Pseudo : P₀.IsPseudorandom) :
    (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).IsPseudorandom := by
  intro adv hadv
  have h01 : Negligible fun κ =>
      Game.advantage
        (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).realGame adv κ))
        (robCxH1 P₀ G₁ adv κ) := by
    have hprf := negligible_shift_succ
      (hPRF.secure (robCxPRFAdv P₀ G₁ adv) (isOraclePPT_robCxPRFAdv P₀ G₁ hG₁ hP₀Code hadv))
    have hfun : (fun κ =>
        Game.advantage
          (ProbComp.eval (prfRealGame id F_prf (robCxPRFAdv P₀ G₁ adv) (κ + 1)))
          (ProbComp.eval (prfIdealGame id id (robCxPRFAdv P₀ G₁ adv) (κ + 1)))) =
        fun κ =>
          Game.advantage
            (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).realGame adv κ))
            (robCxH1 P₀ G₁ adv κ) := by
      funext κ
      rw [eval_prfRealGame_robCxPRFAdv, eval_prfIdealGame_robCxPRFAdv]
    rwa [hfun] at hprf
  have h12 := h1_h2_negligible P₀ G₁ hadv
  have h23 := h2_h3_negligible P₀ G₁ hG₁ hP₀Code hadv
  have h34 := h3_h4_negligible P₀ F_prf G₁ hPRF hG₁ hP₀Code hP₀Pseudo hadv
  refine negligible_of_le (((h01.add h12).add h23).add h34) fun κ => ?_
  calc
    Game.advantage (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).realGame adv κ))
        (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).idealGame adv κ))
        ≤ Game.advantage (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).realGame adv κ))
            (robCxH1 P₀ G₁ adv κ) +
          Game.advantage (robCxH1 P₀ G₁ adv κ)
            (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).idealGame adv κ)) :=
          Game.advantage_triangle _ _ _
    _ ≤ Game.advantage (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).realGame adv κ))
          (robCxH1 P₀ G₁ adv κ) +
        (Game.advantage (robCxH1 P₀ G₁ adv κ) (robCxH2 P₀ G₁ adv κ) +
          Game.advantage (robCxH2 P₀ G₁ adv κ)
            (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).idealGame adv κ))) :=
          add_le_add le_rfl (Game.advantage_triangle _ _ _)
    _ ≤ Game.advantage (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).realGame adv κ))
          (robCxH1 P₀ G₁ adv κ) +
        (Game.advantage (robCxH1 P₀ G₁ adv κ) (robCxH2 P₀ G₁ adv κ) +
          (Game.advantage (robCxH2 P₀ G₁ adv κ) (robCxH3 P₀ adv κ) +
            Game.advantage (robCxH3 P₀ adv κ)
              (ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).idealGame adv κ)))) :=
          add_le_add le_rfl (add_le_add le_rfl (Game.advantage_triangle _ _ _))
    _ = _ := by simp only [Pi.add_apply]; ring

end Papers.arxiv_2608_03174
