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

public import Papers.arxiv_2608_03174.EnvHop3
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Lemma 17: Attribute-Based Undetectability of Construction 1

Completes Hop 4 (`Env₃ → Env'`) and proves Lemma 17 (`lemma:undetectability`, `main.tex:862–909`)
of Huang–Lee–Raffel–Tang (`arXiv:2608.03174v1`).

## Main results

* `Papers.arxiv_2608_03174.env3_to_envIdeal`: Hop 4 (`Env₃ → Env'`) via a two-sample coupling
  `(out', out'') ~ M.sample × M.sample` and `ProbOracleComp.identicalUntilBad_withBadFlag` /
  `ProbOracleComp.toOuterMeasure_bad_le`, bounding the gap over `Q(κ)` adaptive queries by
  `Q(κ) * (1 - η(κ))`.
* `Papers.arxiv_2608_03174.lemma_undetectability`: Lemma 17 (`lemma:undetectability`,
  `main.tex:862–909`): Construction 1 satisfies `ABWatermarkingScheme.IsUndetectable` under
  adaptive CPRF security, PRG pseudorandomness (with strictly increasing CPRF output length),
  secret-key PRC pseudorandomness, and `(1 - negl)` classifier consistency.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section Hop4

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

private noncomputable def env3Stateless (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) : StateT Unit PMF (List Bool) := fun () =>
  (K.model.sample κ req.2).eval.bind fun out' =>
    let x := K.classifier.classify κ out'
    if K.cprf.evalPolicy κ f x = true then
      let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
      (K.prc.encode κ s).eval.bind fun c =>
        (K.model.run κ req.2 c).eval.map fun out => (encList encSym out, ())
    else
      (K.model.sample κ req.2).eval.map fun out => (encList encSym out, ())

private noncomputable def envIdealStateless (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) : StateT Unit PMF (List Bool) := fun () =>
  (K.model.sample κ req.2).eval.bind fun out =>
    if K.cprf.evalPolicy κ f (K.classifier.classify κ out) = false then
      PMF.pure (encList encSym out, ())
    else
      (K.generate κ msk req.2).eval.map fun out' => (encList encSym out', ())

/-- Flagged `Env₃` step on the coupled pair `(out', out'') ~ M.sample × M.sample`: sets the bad
flag whenever `C(out') ≠ C(out'')`. -/
private noncomputable def step3Flagged (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) : Unit → PMF (List Bool × (Unit × Bool)) :=
  fun () =>
    (K.model.sample κ req.2).eval.bind fun out' =>
      (K.model.sample κ req.2).eval.bind fun out'' =>
        let bad := decide (K.classifier.classify κ out' ≠ K.classifier.classify κ out'')
        let x := K.classifier.classify κ out'
        if K.cprf.evalPolicy κ f x = true then
          let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
          (K.prc.encode κ s).eval.bind fun c =>
            (K.model.run κ req.2 c).eval.map fun out => (encList encSym out, ((), bad))
        else
          PMF.pure (encList encSym out'', ((), bad))

/-- Flagged `Env'` step on the coupled pair `(out', out'') ~ M.sample × M.sample`: sets the bad
flag whenever `C(out') ≠ C(out'')`. -/
private noncomputable def stepIdealFlagged (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) : Unit → PMF (List Bool × (Unit × Bool)) :=
  fun () =>
    (K.model.sample κ req.2).eval.bind fun out' =>
      (K.model.sample κ req.2).eval.bind fun out'' =>
        let bad := decide (K.classifier.classify κ out' ≠ K.classifier.classify κ out'')
        if K.cprf.evalPolicy κ f (K.classifier.classify κ out'') = false then
          PMF.pure (encList encSym out'', ((), bad))
        else
          let x := K.classifier.classify κ out'
          let s := K.prc.gen κ (K.prg (K.cprf.eval κ msk x))
          (K.prc.encode κ s).eval.bind fun c =>
            (K.model.run κ req.2 c).eval.map fun out => (encList encSym out, ((), bad))

private lemma step3Flagged_map_fst (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) (u : Unit) :
    (step3Flagged K κ msk f req u).map (Prod.map id Prod.fst) =
      env3Stateless K κ msk f req u := by
  cases u
  simp only [step3Flagged, env3Stateless, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true
  · simp only [hpol, ite_true, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply,
      id_eq, PMF.bind_const]
  · have hpolF : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = false :=
      Bool.eq_false_iff.mpr hpol
    simp only [hpolF, Bool.false_eq_true, ite_false, PMF.map, PMF.pure_bind, Prod.map_apply,
      id_eq, Function.comp_def]

private lemma stepIdealFlagged_map_fst (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) (u : Unit) :
    (stepIdealFlagged K κ msk f req u).map (Prod.map id Prod.fst) =
      envIdealStateless K κ msk f req u := by
  cases u
  simp only [stepIdealFlagged, envIdealStateless]
  rw [PMF.bind_comm, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out'' _ => ?_
  by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out'') = false
  · simp only [hpol, ite_true, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, PMF.bind_const]
  · have hpolT : K.cprf.evalPolicy κ f (K.classifier.classify κ out'') = true :=
      Bool.eq_true_of_not_eq_false hpol
    simp only [hpolT, Bool.true_eq_false, ite_false, ConstructionComponents.eval_generate,
      ConstructionComponents.eval_generateWithAttr, PMF.map_bind, PMF.map_comp,
      Function.comp_def, Prod.map_apply, id_eq]

private lemma step3Flagged_agree_stepIdealFlagged (K : ConstructionComponents encSym) (κ : ℕ)
    (msk f : List Bool) (req : Unit × List Bool) (u : Unit) (a : List Bool) (u' : Unit) :
    step3Flagged K κ msk f req u (a, (u', false)) =
      stepIdealFlagged K κ msk f req u (a, (u', false)) := by
  cases u; cases u'
  simp only [step3Flagged, stepIdealFlagged, PMF.bind_apply]
  congr 1; ext out'
  congr 1; congr 1; ext out''
  congr 1
  by_cases heq : K.classifier.classify κ out' = K.classifier.classify κ out''
  · have hbad : decide (K.classifier.classify κ out' ≠ K.classifier.classify κ out'') = false := by
      simp [heq]
    rw [hbad, heq]
    cases K.cprf.evalPolicy κ f (K.classifier.classify κ out'') <;> simp
  · have hbad : decide (K.classifier.classify κ out' ≠ K.classifier.classify κ out'') = true := by
      simp [heq]
    rw [hbad]
    have hzero_wm : ∀ (x : List Bool),
        ((K.prc.encode κ (K.prc.gen κ (K.prg (K.cprf.eval κ msk x)))).eval.bind fun c =>
          (K.model.run κ req.2 c).eval.map fun out =>
            (encList encSym out, ((), true))) (a, ((), false)) = 0 := by
      intro x
      simp [PMF.bind_apply, PMF.map_apply]
    have hzero_pure : PMF.pure (encList encSym out'', ((), true)) (a, ((), false)) = 0 := by
      simp [PMF.pure_apply]
    split_ifs <;> simp [hzero_wm, hzero_pure]

private lemma toOuterMeasure_flagBad_eq {α σ : Type} (p : PMF (α × (σ × Bool))) :
    p.toOuterMeasure {x | OracleComp.FlagBad x.2} = (p.map fun x => x.2.2) true := by
  rw [PMF.toOuterMeasure_apply, PMF.map_apply]
  congr 1; ext x
  by_cases hx : x.2.2 = true
  · simp [OracleComp.FlagBad, Set.indicator, hx]
  · have hxF : x.2.2 = false := Bool.eq_false_iff.mpr hx
    simp [OracleComp.FlagBad, Set.indicator, hxF]

private lemma step3Flagged_bad_le (K : ConstructionComponents encSym) {η : ℕ → ℝ≥0}
    (hCons : K.classifier.IsConsistent K.model η) (κ : ℕ) (msk f : List Bool)
    (req : Unit × List Bool) (s : Unit × Bool) (hs : ¬ OracleComp.FlagBad s) :
    (OracleComp.withBadFlag (step3Flagged K κ msk f) req s).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤ ((1 - η κ : ℝ≥0) : ℝ≥0∞) := by
  rcases s with ⟨⟨⟩, b⟩
  have hb : b = false := Bool.eq_false_iff.mpr hs
  subst hb
  rw [OracleComp.withBadFlag_false, toOuterMeasure_flagBad_eq]
  have hmap : (step3Flagged K κ msk f req ()).map (fun x => x.2.2) =
      (K.model.sample κ req.2).eval.bind fun out' =>
        (K.model.sample κ req.2).eval.map fun out'' =>
          decide (K.classifier.classify κ out'' ≠ K.classifier.classify κ out') := by
    simp only [step3Flagged, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
    simp only [PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun out'' _ => ?_
    have hneq : decide (K.classifier.classify κ out' ≠ K.classifier.classify κ out'') =
        decide (K.classifier.classify κ out'' ≠ K.classifier.classify κ out') :=
      Bool.eq_iff_iff.mpr (by simp [ne_comm])
    rw [hneq]
    by_cases hpol : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = true
    · simp only [hpol, ite_true, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const]
    · have hpolF : K.cprf.evalPolicy κ f (K.classifier.classify κ out') = false :=
        Bool.eq_false_iff.mpr hpol
      simp only [hpolF, Bool.false_eq_true, ite_false, PMF.pure_bind, Function.comp_apply]
  rw [hmap, ← Game.coe_succProbability_ennreal]
  exact ENNReal.coe_le_coe.mpr (K.classifier.inconsistencyProb_le K.model hCons κ req.2)

private lemma eval_envReal_eq_env0Logged (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval ((abWatermarkScheme K).envReal f adv κ) =
      ProbComp.eval (env0Logged K f adv (fun _ _ b _ => b) κ) := by
  simp only [ABWatermarkingScheme.eval_envReal, ConstructionComponents.toScheme_setup,
    ConstructionComponents.toScheme_issue, ConstructionComponents.toScheme_generate,
    eval_env0Logged]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [ProbOracleComp.eval_run, eval_run_interpret_probComp]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q s => ProbComp.eval ((K.loggedGenHandler κ msk q).run s))
    (oracle' := fun q () => (ProbComp.eval (encList encSym <$> K.generate κ msk q.2)).map (·, ()))
    (represent := fun _ => ())
    (step := by
      rintro ⟨⟨⟩, π⟩ log
      change (ProbComp.eval (K.loggedGenHandler κ msk ((), π) log)).map _ = _
      simp only [ConstructionComponents.eval_loggedGenHandler, ConstructionComponents.eval_generate,
        ConstructionComponents.eval_generateWithAttr, pmf_norm, Function.comp_def, PMF.map])
    (program := adv κ dk) (s := [])
  have hro := ProbOracleComp.runWith_readOnly
    (oracle := fun q () => ProbComp.eval (encList encSym <$> K.generate κ msk q.2))
    (program := adv κ dk) (s := ())
  have hp := congrArg (fun μ => μ.map Prod.fst) hsim
  rw [hro, PMF.map_comp, PMF.map_comp] at hp
  simpa only [OracleComp.evalWith_eq_interpret, Function.comp_def, PMF.map, PMF.bind_pure] using
    hp.symm

private lemma eval_env3Logged_eq_stateless (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (env3Logged K f adv (fun _ _ b _ => b) κ) =
      (K.cprf.gen κ).eval.bind fun msk =>
        (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
          (ProbOracleComp.runWith (env3Stateless K κ msk (f κ)) (adv κ dk) ()).map Prod.fst := by
  simp only [eval_env3Logged]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [eval_run_interpret_probComp]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q s => ProbComp.eval ((env3Handler K κ msk (f κ) q).run s))
    (oracle' := env3Stateless K κ msk (f κ))
    (represent := fun _ => ())
    (step := by
      rintro ⟨⟨⟩, π⟩ log
      change (ProbComp.eval (env3Handler K κ msk (f κ) ((), π) log)).map _ = _
      simp only [eval_env3Handler, env3Stateless, pmf_norm, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
      by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out') = true
      · simp [hpol, pmf_norm, PMF.map]
      · simp [hpol, pmf_norm, PMF.map])
    (program := adv κ dk) (s := [])
  have hp := congrArg (fun μ => μ.map Prod.fst) hsim
  simpa only [PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using hp

private lemma eval_envIdeal_eq_stateless (K : ConstructionComponents encSym) (f : ℕ → List Bool)
    (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval ((abWatermarkScheme K).envIdeal K.model K.classifier K.cprf.evalPolicy f adv κ) =
      (K.cprf.gen κ).eval.bind fun msk =>
        (K.cprf.constrain κ msk (f κ)).eval.bind fun dk =>
          (ProbOracleComp.runWith (envIdealStateless K κ msk (f κ)) (adv κ dk)
            ()).map Prod.fst := by
  simp only [ABWatermarkingScheme.eval_envIdeal, ConstructionComponents.toScheme_setup,
    ConstructionComponents.toScheme_issue, ConstructionComponents.toScheme_generate]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  rw [ProbOracleComp.eval_run]
  have hro := ProbOracleComp.runWith_readOnly
    (oracle := fun (q : Unit × List Bool) () =>
      ProbComp.eval (do
        let out ← K.model.sample κ q.2
        if K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out) = false then
          return encList encSym out
        else encList encSym <$> K.generate κ msk q.2))
    (program := adv κ dk) (s := ())
  have heq : (fun (q : Unit × List Bool) () =>
      (ProbComp.eval (do
        let out ← K.model.sample κ q.2
        if K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out) = false then
          return encList encSym out
        else encList encSym <$> K.generate κ msk q.2)).map (·, ())) =
      envIdealStateless K κ msk (f κ) := by
    funext q u; cases u
    simp only [envIdealStateless, pmf_norm, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
    by_cases hpol : K.cprf.evalPolicy κ (f κ) (K.classifier.classify κ out) = false
    · simp [hpol, pmf_norm]
    · simp [hpol, pmf_norm, PMF.map_comp, Function.comp_def]
  rw [heq] at hro
  have hp := congrArg (fun μ => μ.map Prod.fst) hro
  simpa only [OracleComp.evalWith_eq_interpret, PMF.map_comp, Function.comp_def, PMF.map,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_pure] using hp.symm

/-- **Hop 4 (`Env₃ → Env'`)**: replacing `Env₃`'s independent-sample unauthorized branch with the
ideal environment `Env'` changes any `IsOraclePPT` distinguisher's acceptance probability by at
most `Q(κ) * (1 - η(κ)) = negl(κ)`. -/
theorem env3_to_envIdeal (K : ConstructionComponents encSym)
    {η : ℕ → ℝ≥0} (hCons : K.classifier.IsConsistent K.model η)
    (hConsNeg : Negligible fun κ => 1 - η κ)
    {f : ℕ → List Bool} (hf_pt : ComputableInPolyTime f encUnary encBits)
    {adv : OracleDistinguisher} (hadv : IsOraclePPT encBool adv) :
    Negligible fun κ =>
      Game.advantage
        (ProbComp.eval (env3Logged K f adv (fun _ _ b _ => b) κ))
        (ProbComp.eval
          ((abWatermarkScheme K).envIdeal K.model K.classifier K.cprf.evalPolicy f adv κ)) := by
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
  have hQ_poly : PolynomiallyBounded Q := by
    rw [polynomiallyBounded_iff_le]
    obtain ⟨c, d, h⟩ := hQ_pt.polyBounded_length.exists_le
    exact ⟨c, d, fun κ => by simpa [encUnary_apply, List.length_replicate] using h κ⟩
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
  refine negligible_of_le (hConsNeg.polynomiallyBounded_mul hQ_poly) fun κ => ?_
  rw [eval_env3Logged_eq_stateless, eval_envIdeal_eq_stateless]
  refine Game.advantage_bind_le_of_support _ _ _ fun msk hmsk => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun dk hdk => ?_
  have hiub := ProbOracleComp.identicalUntilBad_withBadFlag
    (step3Flagged K κ msk (f κ)) (stepIdealFlagged K κ msk (f κ))
    (step3Flagged_agree_stepIdealFlagged K κ msk (f κ))
  have hm3 := ProbOracleComp.runWith_withBadFlag_map_fst
    (step3Flagged K κ msk (f κ)) (env3Stateless K κ msk (f κ))
    (step3Flagged_map_fst K κ msk (f κ)) (adv κ dk) () false
  have hmI := ProbOracleComp.runWith_withBadFlag_map_fst
    (stepIdealFlagged K κ msk (f κ)) (envIdealStateless K κ msk (f κ))
    (stepIdealFlagged_map_fst K κ msk (f κ)) (adv κ dk) () false
  have hproj3 : (ProbOracleComp.runWith (env3Stateless K κ msk (f κ)) (adv κ dk) ()).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (step3Flagged K κ msk (f κ)))
        (adv κ dk) ((), false)).bind (fun x => PMF.pure x.1) := by
    rw [← hm3, PMF.map_comp, PMF.map]
    rfl
  have hprojI : (ProbOracleComp.runWith (envIdealStateless K κ msk (f κ))
      (adv κ dk) ()).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (stepIdealFlagged K κ msk (f κ)))
        (adv κ dk) ((), false)).bind (fun x => PMF.pure x.1) := by
    rw [← hmI, PMF.map_comp, PMF.map]
    rfl
  rw [hproj3, hprojI]
  have habs := hiub.abs_sub_le (adv κ dk) ((), false) (fun x => PMF.pure x.1) true
  have hbad := ProbOracleComp.toOuterMeasure_bad_le
    (handler := OracleComp.withBadFlag (step3Flagged K κ msk (f κ)))
    (bad := OracleComp.FlagBad)
    (cost := fun _ => 1)
    (budget := fun _ => ((1 - η κ : ℝ≥0) : ℝ≥0∞))
    (δ := 0)
    (hstep := fun q s hs => by
      simpa only [Nat.cast_one, one_mul] using step3Flagged_bad_le K hCons κ msk (f κ) q s hs)
    (hgrow := fun _ _ _ _ _ _ => by simp)
    (hn := hQ_bound κ msk hmsk dk hdk)
    (hk := hQ_bound κ msk hmsk dk hdk)
    (s := ((), false))
    (hs := by simp [OracleComp.FlagBad])
  have hbad_real : ((ProbOracleComp.runWith (OracleComp.withBadFlag (step3Flagged K κ msk (f κ)))
      (adv κ dk) ((), false)).toOuterMeasure {x | OracleComp.FlagBad x.2}).toReal ≤
      ((Q κ : ℝ≥0) * (1 - η κ) : ℝ≥0) := by
    have hle : (ProbOracleComp.runWith (OracleComp.withBadFlag (step3Flagged K κ msk (f κ)))
        (adv κ dk) ((), false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
        (((Q κ : ℝ≥0) * (1 - η κ) : ℝ≥0) : ℝ≥0∞) := by
      simpa only [mul_zero, add_zero, ENNReal.coe_mul, ENNReal.coe_natCast] using hbad
    have hfin : (((Q κ : ℝ≥0) * (1 - η κ) : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono hfin hle
  have hadv_eq : (Game.advantage
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (step3Flagged K κ msk (f κ)))
        (adv κ dk) ((), false)).bind (fun x => PMF.pure x.1))
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (stepIdealFlagged K κ msk (f κ)))
        (adv κ dk) ((), false)).bind (fun x => PMF.pure x.1)) : ℝ) =
      |(((ProbOracleComp.runWith (OracleComp.withBadFlag (step3Flagged K κ msk (f κ)))
          (adv κ dk) ((), false)).bind (fun x => PMF.pure x.1)) true).toReal -
        (((ProbOracleComp.runWith (OracleComp.withBadFlag (stepIdealFlagged K κ msk (f κ)))
          (adv κ dk) ((), false)).bind (fun x => PMF.pure x.1)) true).toReal| := by
    rw [Game.coe_advantage]
    rfl
  exact NNReal.coe_le_coe.mp (hadv_eq ▸ habs.trans hbad_real)

/-- **Lemma 17 (`lemma:undetectability`, `main.tex:862–909`)**: Construction 1 satisfies
attribute-based undetectability (`ABWatermarkingScheme.IsUndetectable`) when instantiated with an
adaptively secure constrained PRF (with strictly increasing output length), a pseudorandom
generator, a pseudorandom secret-key PRC, and a `(1 - negl)`-consistent output classifier. -/
theorem lemma_undetectability (K : ConstructionComponents encSym)
    (hAdapt : K.cprf.IsAdaptiveSecure)
    (hPRG : PRG K.prg K.prgLen)
    (hOutMono : StrictMono K.cprf.outLen)
    (hPRCPseudo : K.prc.IsPseudorandom)
    {η : ℕ → ℝ≥0} (hCons : K.classifier.IsConsistent K.model η)
    (hConsNeg : Negligible fun κ => 1 - η κ) :
    (abWatermarkScheme K).IsUndetectable K.model K.classifier
      K.cprf.validPolicy K.cprf.evalPolicy := by
  intro f hf_pt hf_valid adv hadv
  have hpost : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × List (List Sym × List Bool) => p.1.2)
      (encPair (encPair (encPair encUnary encBits) encBool)
        (encList (encPair (encList encSym) encBits))) encBool :=
    (ComputableInPolyTime.snd (encPair encUnary encBits) encBool).comp
      (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBool)
        (encList (encPair (encList encSym) encBits)))
  have h03 := env0_to_env3_logged_indistinguishable K hAdapt hPRG hOutMono hPRCPseudo
    hf_pt hf_valid hadv (post := fun _ _ b _ => b) hpost
  have h3I := env3_to_envIdeal K hCons hConsNeg hf_pt hadv
  refine negligible_of_le (h03.add h3I) fun κ => ?_
  dsimp only
  rw [eval_envReal_eq_env0Logged]
  exact Game.advantage_triangle _ _ _

end Hop4

end Papers.arxiv_2608_03174
