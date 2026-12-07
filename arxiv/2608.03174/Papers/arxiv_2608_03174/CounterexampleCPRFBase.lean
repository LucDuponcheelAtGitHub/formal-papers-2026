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
import Papers.arxiv_2608_03174.CPRFHybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Separation Between Literal Pre-Challenge and Adaptive CPRF Security

Documents the formalization note for `CPRFdef` (`main.tex:759–768`) versus the adaptive CPRF
security used in Lemmas 16–17 (`main.tex:476, 821, 886`) of Huang–Lee–Raffel–Tang
(`arXiv:2608.03174v1`).

Given any correct, pre-challenge-secure `ConstrainedPRF` `F₀` with input length `≥ κ + 2`, output
length `≥ 1`, and a polynomial-time valid all-false policy family `f₀`, we construct
`cprfCounterexample F₀ : ConstrainedPRF` that:
1. embeds two secret random inputs `(u₁, u₂)` and outputs `(r₁, r₂)` in `msk`;
2. reveals `(u₁, u₂, r₁ ⊕ r₂)` inside `csk` whenever `C(u₁) = C(u₂) = false` and `u₁ ≠ u₂`.

We prove unconditionally under standard Lean axioms (`cprf_preChallenge_not_adaptive`) that
`cprfCounterexample F₀` satisfies `IsCorrect` and literal `IsPreChallengeSecure` (`CPRFdef`,
`main.tex:759–768`) while failing `IsAdaptiveSecure` (Boneh–Waters 2013, Def. 2.2), because a
post-constrain evaluation query on `u₁` followed by a challenge query on `u₂` recovers `r₂` from
`r₁ ⊕ r₂` with advantage at least `3 / 8`.

## Main definitions

* `Papers.arxiv_2608_03174.cprfCounterexample`: separating `ConstrainedPRF` built from `F₀`.

## Main results

* `Papers.arxiv_2608_03174.cprf_preChallenge_not_adaptive`: `IsPreChallengeSecure` does not
  imply `IsAdaptiveSecure` for correct constrained PRFs.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Bit-string padding and XOR helpers -/

private def padBits (w : ℕ) (s : List Bool) : List Bool :=
  (s ++ List.replicate w false).take w

private lemma length_padBits (w : ℕ) (s : List Bool) : (padBits w s).length = w := by
  simp only [padBits, List.length_take, List.length_append, List.length_replicate]
  omega

private lemma padBits_eq_self {w : ℕ} {s : List Bool} (hs : s.length = w) :
    padBits w s = s := by
  simp only [padBits]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private lemma padBits_append_left {w : ℕ} {a b : List Bool} (ha : a.length = w) :
    padBits w (a ++ b) = a := by
  simp only [padBits, List.append_assoc]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private lemma computableInPolyTime_padBits {α : Type} {encA : α ↪ List Bool}
    {w : α → ℕ} {s : α → List Bool}
    (hw : ComputableInPolyTime w encA encUnary)
    (hs : ComputableInPolyTime s encA encBits) :
    ComputableInPolyTime (fun a => padBits (w a) (s a)) encA encBits := by
  unfold padBits
  exact ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hs ((ComputableInPolyTime.bitsReplicate false).comp hw)) hw

private lemma length_zipWith_xor {a b : List Bool} :
    (List.zipWith Bool.xor a b).length = min a.length b.length :=
  List.length_zipWith

theorem zipWith_xor_cancel_left {a b : List Bool} (h : a.length = b.length) :
    List.zipWith Bool.xor a (List.zipWith Bool.xor a b) = b := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    simp

theorem zipWith_xor_comm (a b : List Bool) :
    List.zipWith Bool.xor a b = List.zipWith Bool.xor b a := by
  apply List.ext_getElem
  · simp [min_comm]
  · intro i hi₁ hi₂
    simp [Bool.xor_comm]

private lemma zipWith_xor_inj_right {a b c : List Bool}
    (hb : a.length = b.length) (hc : a.length = c.length) :
    List.zipWith Bool.xor a b = List.zipWith Bool.xor a c ↔ b = c := by
  constructor
  · intro h
    have h' := congrArg (List.zipWith Bool.xor a) h
    rwa [zipWith_xor_cancel_left hb, zipWith_xor_cancel_left hc] at h'
  · intro h; subst h; rfl

/-! ### Separating CPRF construction -/

private def cprfCEval (F₀ : ConstrainedPRF) (κ : ℕ) (msk x : List Bool) : List Bool :=
  let n := F₀.inLen κ
  let m := F₀.outLen κ
  let u₁ := padBits n msk
  let u₂ := padBits n (msk.drop n)
  let r₁ := padBits m (msk.drop (2 * n))
  let r₂ := padBits m (msk.drop (2 * n + m))
  let msk₀ := msk.drop (2 * n + 2 * m)
  if x == u₁ then r₁ else if x == u₂ then r₂ else F₀.eval κ msk₀ x

private noncomputable def cprfCConstrain (F₀ : ConstrainedPRF) (κ : ℕ)
    (msk C : List Bool) : ProbComp (List Bool) := do
  let n := F₀.inLen κ
  let m := F₀.outLen κ
  let u₁ := padBits n msk
  let u₂ := padBits n (msk.drop n)
  let r₁ := padBits m (msk.drop (2 * n))
  let r₂ := padBits m (msk.drop (2 * n + m))
  let msk₀ := msk.drop (2 * n + 2 * m)
  let csk₀ ← F₀.constrain κ msk₀ C
  let p₁ := F₀.evalPolicy κ C u₁
  let p₂ := F₀.evalPolicy κ C u₂
  let zeros := List.replicate m false
  let a₁ := if p₁ then r₁ else zeros
  let a₂ := if p₂ then r₂ else zeros
  let z := if !p₁ && !p₂ && (u₁ != u₂) then List.zipWith Bool.xor r₁ r₂ else zeros
  return u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀

private def cprfCCEval (F₀ : ConstrainedPRF) (κ : ℕ) (csk x : List Bool) : List Bool :=
  let n := F₀.inLen κ
  let m := F₀.outLen κ
  let u₁ := padBits n csk
  let u₂ := padBits n (csk.drop n)
  let a₁ := padBits m (csk.drop (2 * n))
  let a₂ := padBits m (csk.drop (2 * n + m))
  let csk₀ := csk.drop (2 * n + 3 * m)
  if x == u₁ then a₁ else if x == u₂ then a₂ else F₀.ceval κ csk₀ x

private noncomputable def cprfCGen (F₀ : ConstrainedPRF) (κ : ℕ) : ProbComp (List Bool) := do
  let msk₀ ← F₀.gen κ
  let u₁ ← BitString.sampleList (F₀.inLen κ)
  let u₂ ← BitString.sampleList (F₀.inLen κ)
  let r₁ ← BitString.sampleList (F₀.outLen κ)
  let r₂ ← BitString.sampleList (F₀.outLen κ)
  return u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀

private theorem isPPTOn_cprfCGen (F₀ : ConstrainedPRF) :
    IsPPTOn encUnary encBits (cprfCGen F₀) := by
  have h1 : IsPPTOn encUnary encBits F₀.gen := F₀.gen_ppt
  have h2 : IsPPTOn (encPair encUnary encBits) encBits
      (fun p => BitString.sampleList (F₀.inLen p.1)) :=
    (isPPTOn_sampleList.preprocess
      (F₀.inLen_polyTime.comp (ComputableInPolyTime.fst encUnary encBits)))
  have h3 : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun p => BitString.sampleList (F₀.inLen p.1.1)) :=
    (isPPTOn_sampleList.preprocess
      (F₀.inLen_polyTime.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))))
  have h4 : IsPPTOn (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits
      (fun p => BitString.sampleList (F₀.outLen p.1.1.1)) :=
    (isPPTOn_sampleList.preprocess
      (F₀.outLen_polyTime.comp (((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)).comp
        (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBits) encBits))))
  have h5 : IsPPTOn
      (encPair (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits) encBits
      (fun p => BitString.sampleList (F₀.outLen p.1.1.1.1)) :=
    (isPPTOn_sampleList.preprocess
      (F₀.outLen_polyTime.comp ((((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)).comp
        (ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBits) encBits)).comp
        (ComputableInPolyTime.fst
          (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits))))
  let encG5 := encPair (encPair (encPair (encPair (encPair encUnary encBits) encBits) encBits)
    encBits) encBits
  have hfin : ComputableInPolyTime
      (fun p : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
        p.1.1.1.2 ++ p.1.1.2 ++ p.1.2 ++ p.2 ++ p.1.1.1.1.2)
      encG5 encBits := by
    have hmsk0 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
          p.1.1.1.1.2) encG5 encBits := by polytime
    have hu1 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
          p.1.1.1.2) encG5 encBits := by polytime
    have hu2 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
          p.1.1.2) encG5 encBits := by polytime
    have hr1 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
          p.1.2) encG5 encBits := by polytime
    have hr2 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
          p.2) encG5 encBits := by polytime
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend hu1 hu2) hr1) hr2) hmsk0
  unfold cprfCGen
  exact h1.bind_with (h2.bind_with (h3.bind_with (h4.bind_with
    (by simpa only [bind_pure_comp] using h5.map_with hfin))))

private theorem computableInPolyTime_cprfCEval (F₀ : ConstrainedPRF) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => cprfCEval F₀ p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let inp := encPair encUnary (encPair encBits encBits)
  have hκ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) inp encUnary := by
    polytime
  have hmsk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) inp encBits := by
    polytime
  have hx : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) inp encBits := by
    polytime
  have hn := F₀.inLen_polyTime.comp hκ
  have hm := F₀.outLen_polyTime.comp hκ
  have h2n : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => 2 * F₀.inLen p.1)
      inp encUnary := by polytime
  have h2nm : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => 2 * F₀.inLen p.1 + F₀.outLen p.1) inp encUnary := by
    polytime
  have h2n2m : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => 2 * F₀.inLen p.1 + 2 * F₀.outLen p.1)
      inp encUnary := by polytime
  have hu1 := computableInPolyTime_padBits hn hmsk
  have hu2 := computableInPolyTime_padBits hn (ComputableInPolyTime.bitsDropWithInput hmsk hn)
  have hr1 := computableInPolyTime_padBits hm (ComputableInPolyTime.bitsDropWithInput hmsk h2n)
  have hr2 := computableInPolyTime_padBits hm (ComputableInPolyTime.bitsDropWithInput hmsk h2nm)
  have hmsk0 := ComputableInPolyTime.bitsDropWithInput hmsk h2n2m
  have hbase := F₀.eval_polyTime.comp (hκ.prod (hmsk0.prod hx))
  have heq1 : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2 == padBits (F₀.inLen p.1) p.2.1) inp encBool := by
    convert ComputableInPolyTime.decide_eq' hx hu1 using 1
    funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
  have heq2 : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        p.2.2 == padBits (F₀.inLen p.1) (p.2.1.drop (F₀.inLen p.1))) inp encBool := by
    convert ComputableInPolyTime.decide_eq' hx hu2 using 1
    funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
  exact ComputableInPolyTime.ite' heq1 hr1 (ComputableInPolyTime.ite' heq2 hr2 hbase)

private theorem isPPTOn_cprfCConstrain (F₀ : ConstrainedPRF) :
    IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
      (fun p => cprfCConstrain F₀ p.1 p.2.1 p.2.2) := by
  let inp := encPair encUnary (encPair encBits encBits)
  have hκ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) inp encUnary := by
    polytime
  have hmsk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) inp encBits := by
    polytime
  have hC : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) inp encBits := by
    polytime
  have hn := F₀.inLen_polyTime.comp hκ
  have hm := F₀.outLen_polyTime.comp hκ
  have h2n2m : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => 2 * F₀.inLen p.1 + 2 * F₀.outLen p.1)
      inp encUnary := by polytime
  have hmsk0 := ComputableInPolyTime.bitsDropWithInput hmsk h2n2m
  have hcsk0 : IsPPTOn inp encBits
      (fun p : ℕ × List Bool × List Bool =>
        F₀.constrain p.1 (p.2.1.drop (2 * F₀.inLen p.1 + 2 * F₀.outLen p.1)) p.2.2) :=
    F₀.constrain_ppt.preprocess (hκ.prod (hmsk0.prod hC))
  let inp2 := encPair inp encBits
  have hf := ComputableInPolyTime.fst inp encBits
  have hs := ComputableInPolyTime.snd inp encBits
  have hκ2 := hκ.comp hf
  have hmsk2 := hmsk.comp hf
  have hC2 := hC.comp hf
  have hn2 := hn.comp hf
  have hm2 := hm.comp hf
  have h2n2 : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool => 2 * F₀.inLen q.1.1) inp2 encUnary := by
    have _ := hn2; polytime
  have h2nm2 : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool => 2 * F₀.inLen q.1.1 + F₀.outLen q.1.1)
      inp2 encUnary := by
    have _ := hn2; have _ := hm2; polytime
  have hu1 := computableInPolyTime_padBits hn2 hmsk2
  have hu2 := computableInPolyTime_padBits hn2 (ComputableInPolyTime.bitsDropWithInput hmsk2 hn2)
  have hr1 := computableInPolyTime_padBits hm2 (ComputableInPolyTime.bitsDropWithInput hmsk2 h2n2)
  have hr2 := computableInPolyTime_padBits hm2 (ComputableInPolyTime.bitsDropWithInput hmsk2 h2nm2)
  have hp1 := F₀.evalPolicy_polyTime.comp (hκ2.prod (hC2.prod hu1))
  have hp2 := F₀.evalPolicy_polyTime.comp (hκ2.prod (hC2.prod hu2))
  have hzeros := (ComputableInPolyTime.bitsReplicate false).comp hm2
  have ha1 := ComputableInPolyTime.ite' hp1 hr1 hzeros
  have ha2 := ComputableInPolyTime.ite' hp2 hr2 hzeros
  have hneq : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool =>
        padBits (F₀.inLen q.1.1) q.1.2.1 !=
          padBits (F₀.inLen q.1.1) (q.1.2.1.drop (F₀.inLen q.1.1))) inp2 encBool := by
    have heq : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × List Bool =>
          padBits (F₀.inLen q.1.1) q.1.2.1 ==
            padBits (F₀.inLen q.1.1) (q.1.2.1.drop (F₀.inLen q.1.1))) inp2 encBool := by
      convert ComputableInPolyTime.decide_eq' hu1 hu2 using 1
      funext q; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
    convert ComputableInPolyTime.bool_not.comp heq using 1
    funext q; simp [bne]
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp hp1).prod
        (ComputableInPolyTime.bool_not.comp hp2))).prod hneq)
  have hxor := ComputableInPolyTime.bitsZipWithInput Bool.xor hr1 hr2
  have hz := ComputableInPolyTime.ite' hcond hxor hzeros
  have hpack := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend hu1 hu2) ha1) ha2) hz) hs
  unfold cprfCConstrain
  simpa only [bind_pure_comp] using hcsk0.map_with hpack

private theorem computableInPolyTime_cprfCCEval (F₀ : ConstrainedPRF) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => cprfCCEval F₀ p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let inp := encPair encUnary (encPair encBits encBits)
  have hκ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) inp encUnary := by
    polytime
  have hcsk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) inp encBits := by
    polytime
  have hx : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) inp encBits := by
    polytime
  have hn := F₀.inLen_polyTime.comp hκ
  have hm := F₀.outLen_polyTime.comp hκ
  have h2n : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => 2 * F₀.inLen p.1)
      inp encUnary := by polytime
  have h2nm : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => 2 * F₀.inLen p.1 + F₀.outLen p.1) inp encUnary := by
    polytime
  have h2n3m : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => 2 * F₀.inLen p.1 + 3 * F₀.outLen p.1)
      inp encUnary := by polytime
  have hu1 := computableInPolyTime_padBits hn hcsk
  have hu2 := computableInPolyTime_padBits hn (ComputableInPolyTime.bitsDropWithInput hcsk hn)
  have ha1 := computableInPolyTime_padBits hm (ComputableInPolyTime.bitsDropWithInput hcsk h2n)
  have ha2 := computableInPolyTime_padBits hm (ComputableInPolyTime.bitsDropWithInput hcsk h2nm)
  have hcsk0 := ComputableInPolyTime.bitsDropWithInput hcsk h2n3m
  have hbase := F₀.ceval_polyTime.comp (hκ.prod (hcsk0.prod hx))
  have heq1 : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2 == padBits (F₀.inLen p.1) p.2.1) inp encBool := by
    convert ComputableInPolyTime.decide_eq' hx hu1 using 1
    funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
  have heq2 : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        p.2.2 == padBits (F₀.inLen p.1) (p.2.1.drop (F₀.inLen p.1))) inp encBool := by
    convert ComputableInPolyTime.decide_eq' hx hu2 using 1
    funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
  exact ComputableInPolyTime.ite' heq1 ha1 (ComputableInPolyTime.ite' heq2 ha2 hbase)

/-- Separating constrained PRF constructed from any base constrained PRF `F₀`: embeds two random
points `(u₁, u₂)` and values `(r₁, r₂)` in `msk`, revealing `r₁ ⊕ r₂` in `csk` when both points
are unauthorized and distinct. -/
noncomputable def cprfCounterexample (F₀ : ConstrainedPRF) : ConstrainedPRF where
  inLen := F₀.inLen
  inLen_polyTime := F₀.inLen_polyTime
  outLen := F₀.outLen
  outLen_polyTime := F₀.outLen_polyTime
  validPolicy := F₀.validPolicy
  validPolicy_polyTime := F₀.validPolicy_polyTime
  evalPolicy := F₀.evalPolicy
  evalPolicy_polyTime := F₀.evalPolicy_polyTime
  gen := cprfCGen F₀
  gen_ppt := isPPTOn_cprfCGen F₀
  eval := cprfCEval F₀
  eval_polyTime := computableInPolyTime_cprfCEval F₀
  eval_length := by
    intro κ msk x hx
    unfold cprfCEval
    dsimp only
    split_ifs
    · exact length_padBits _ _
    · exact length_padBits _ _
    · exact F₀.eval_length κ _ x hx
  constrain := cprfCConstrain F₀
  constrain_ppt := isPPTOn_cprfCConstrain F₀
  ceval := cprfCCEval F₀
  ceval_polyTime := computableInPolyTime_cprfCCEval F₀

/-! ### Unpacking lemmas for `cprfCounterexample` -/


theorem cprfCounterexample_gen_eq (F₀ : ConstrainedPRF) (κ : ℕ) :
    ProbComp.eval ((cprfCounterexample F₀).gen κ) =
      (F₀.gen κ).eval.bind fun msk₀ =>
        (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
          (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
            (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
              (BitString.uniformList (F₀.outLen κ)).map fun r₂ =>
                u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀ := by
  simp only [cprfCounterexample, cprfCGen, pmf_norm, BitString.eval_sampleList, PMF.map]

theorem cprfCounterexample_inLen (F₀ : ConstrainedPRF) :
    (cprfCounterexample F₀).inLen = F₀.inLen := by rfl

theorem cprfCounterexample_outLen (F₀ : ConstrainedPRF) :
    (cprfCounterexample F₀).outLen = F₀.outLen := by rfl

theorem cprfCounterexample_validPolicy (F₀ : ConstrainedPRF) :
    (cprfCounterexample F₀).validPolicy = F₀.validPolicy := by rfl

theorem cprfCounterexample_evalPolicy (F₀ : ConstrainedPRF) :
    (cprfCounterexample F₀).evalPolicy = F₀.evalPolicy := by rfl

theorem cprfCEval_pack (F₀ : ConstrainedPRF) (κ : ℕ)
    {u₁ u₂ r₁ r₂ msk₀ x : List Bool}
    (hu1 : u₁.length = F₀.inLen κ) (hu2 : u₂.length = F₀.inLen κ)
    (hr1 : r₁.length = F₀.outLen κ) (hr2 : r₂.length = F₀.outLen κ) :
    (cprfCounterexample F₀).eval κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) x =
      if x == u₁ then r₁ else if x == u₂ then r₂ else F₀.eval κ msk₀ x := by
  change cprfCEval F₀ κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) x = _
  unfold cprfCEval
  have h1 : padBits (F₀.inLen κ) (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) = u₁ := by
    simpa only [List.append_assoc] using padBits_append_left hu1
  have h2 : padBits (F₀.inLen κ) ((u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (F₀.inLen κ)) = u₂ := by
    have hd : (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (F₀.inLen κ) = u₂ ++ r₁ ++ r₂ ++ msk₀ := by
      simp only [List.append_assoc, ← hu1, List.drop_left]
    rw [hd]; simpa only [List.append_assoc] using padBits_append_left hu2
  have h3 : padBits (F₀.outLen κ) ((u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ)) = r₁ := by
    have hd : (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ) = r₁ ++ r₂ ++ msk₀ := by
      rw [show u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀ = (u₁ ++ u₂) ++ (r₁ ++ r₂ ++ msk₀) by simp]
      exact List.drop_left' (by simp [hu1, hu2]; omega)
    rw [hd]; simpa only [List.append_assoc] using padBits_append_left hr1
  have h4 : padBits (F₀.outLen κ)
      ((u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ + F₀.outLen κ)) = r₂ := by
    have hd : (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ + F₀.outLen κ) = r₂ ++ msk₀ := by
      rw [show u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀ = (u₁ ++ u₂ ++ r₁) ++ (r₂ ++ msk₀) by simp]
      exact List.drop_left' (by simp [hu1, hu2, hr1]; omega)
    rw [hd]; exact padBits_append_left hr2
  have h5 : (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ + 2 * F₀.outLen κ) = msk₀ := by
    rw [show u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀ = (u₁ ++ u₂ ++ r₁ ++ r₂) ++ msk₀ by simp]
    exact List.drop_left' (by simp [hu1, hu2, hr1, hr2]; omega)
  simp only [h1, h2, h3, h4, h5]

theorem cprfCConstrain_pack (F₀ : ConstrainedPRF) (κ : ℕ)
    {u₁ u₂ r₁ r₂ msk₀ C : List Bool}
    (hu1 : u₁.length = F₀.inLen κ) (hu2 : u₂.length = F₀.inLen κ)
    (hr1 : r₁.length = F₀.outLen κ) (hr2 : r₂.length = F₀.outLen κ) :
    (cprfCounterexample F₀).constrain κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) C =
      (do
        let csk₀ ← F₀.constrain κ msk₀ C
        let p₁ := F₀.evalPolicy κ C u₁
        let p₂ := F₀.evalPolicy κ C u₂
        let zeros := List.replicate (F₀.outLen κ) false
        let a₁ := if p₁ then r₁ else zeros
        let a₂ := if p₂ then r₂ else zeros
        let z := if !p₁ && !p₂ && (u₁ != u₂) then List.zipWith Bool.xor r₁ r₂ else zeros
        return u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀) := by
  change cprfCConstrain F₀ κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) C = _
  unfold cprfCConstrain
  have h1 : padBits (F₀.inLen κ) (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) = u₁ := by
    simpa only [List.append_assoc] using padBits_append_left hu1
  have h2 : padBits (F₀.inLen κ) ((u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (F₀.inLen κ)) = u₂ := by
    have hd : (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (F₀.inLen κ) = u₂ ++ r₁ ++ r₂ ++ msk₀ := by
      simp only [List.append_assoc, ← hu1, List.drop_left]
    rw [hd]; simpa only [List.append_assoc] using padBits_append_left hu2
  have h3 : padBits (F₀.outLen κ) ((u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ)) = r₁ := by
    have hd : (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ) = r₁ ++ r₂ ++ msk₀ := by
      rw [show u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀ = (u₁ ++ u₂) ++ (r₁ ++ r₂ ++ msk₀) by simp]
      exact List.drop_left' (by simp [hu1, hu2]; omega)
    rw [hd]; simpa only [List.append_assoc] using padBits_append_left hr1
  have h4 : padBits (F₀.outLen κ)
      ((u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ + F₀.outLen κ)) = r₂ := by
    have hd : (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ + F₀.outLen κ) = r₂ ++ msk₀ := by
      rw [show u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀ = (u₁ ++ u₂ ++ r₁) ++ (r₂ ++ msk₀) by simp]
      exact List.drop_left' (by simp [hu1, hu2, hr1]; omega)
    rw [hd]; exact padBits_append_left hr2
  have h5 : (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀).drop (2 * F₀.inLen κ + 2 * F₀.outLen κ) = msk₀ := by
    rw [show u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀ = (u₁ ++ u₂ ++ r₁ ++ r₂) ++ msk₀ by simp]
    exact List.drop_left' (by simp [hu1, hu2, hr1, hr2]; omega)
  simp only [h1, h2, h3, h4, h5]

private lemma cprfCCEval_pack (F₀ : ConstrainedPRF) (κ : ℕ)
    {u₁ u₂ a₁ a₂ z csk₀ x : List Bool}
    (hu1 : u₁.length = F₀.inLen κ) (hu2 : u₂.length = F₀.inLen κ)
    (ha1 : a₁.length = F₀.outLen κ) (ha2 : a₂.length = F₀.outLen κ)
    (hz : z.length = F₀.outLen κ) :
    (cprfCounterexample F₀).ceval κ (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀) x =
      if x == u₁ then a₁ else if x == u₂ then a₂ else F₀.ceval κ csk₀ x := by
  change cprfCCEval F₀ κ (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀) x = _
  unfold cprfCCEval
  have h1 : padBits (F₀.inLen κ) (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀) = u₁ := by
    simpa only [List.append_assoc] using padBits_append_left hu1
  have h2 : padBits (F₀.inLen κ)
      ((u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀).drop (F₀.inLen κ)) = u₂ := by
    have hd : (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀).drop (F₀.inLen κ) =
        u₂ ++ a₁ ++ a₂ ++ z ++ csk₀ := by
      simp only [List.append_assoc, ← hu1, List.drop_left]
    rw [hd]; simpa only [List.append_assoc] using padBits_append_left hu2
  have h3 : padBits (F₀.outLen κ)
      ((u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀).drop (2 * F₀.inLen κ)) = a₁ := by
    have hd : (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀).drop (2 * F₀.inLen κ) =
        a₁ ++ a₂ ++ z ++ csk₀ := by
      rw [show u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀ = (u₁ ++ u₂) ++ (a₁ ++ a₂ ++ z ++ csk₀) by simp]
      exact List.drop_left' (by simp [hu1, hu2]; omega)
    rw [hd]; simpa only [List.append_assoc] using padBits_append_left ha1
  have h4 : padBits (F₀.outLen κ)
      ((u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀).drop (2 * F₀.inLen κ + F₀.outLen κ)) = a₂ := by
    have hd : (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀).drop (2 * F₀.inLen κ + F₀.outLen κ) =
        a₂ ++ z ++ csk₀ := by
      rw [show u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀ = (u₁ ++ u₂ ++ a₁) ++ (a₂ ++ z ++ csk₀) by simp]
      exact List.drop_left' (by simp [hu1, hu2, ha1]; omega)
    rw [hd]; simpa only [List.append_assoc] using padBits_append_left ha2
  have h5 : (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀).drop (2 * F₀.inLen κ + 3 * F₀.outLen κ) = csk₀ := by
    rw [show u₁ ++ u₂ ++ a₁ ++ a₂ ++ z ++ csk₀ = (u₁ ++ u₂ ++ a₁ ++ a₂ ++ z) ++ csk₀ by simp]
    exact List.drop_left' (by simp [hu1, hu2, ha1, ha2, hz]; omega)
  simp only [h1, h2, h3, h4, h5]

/-! ### Part 1: Correctness of `cprfCounterexample F₀` -/

theorem cprfCounterexample_isCorrect (F₀ : ConstrainedPRF) (hCorr : F₀.IsCorrect) :
    (cprfCounterexample F₀).IsCorrect := by
  intro f x hf hx hfx
  refine negligible_of_le (hCorr f x hf hx hfx) fun κ => ?_
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  simp only [ConstrainedPRF.eval_correctnessFailGame, cprfCounterexample, cprfCGen, pmf_norm,
    BitString.eval_sampleList, PMF.map, Function.comp_def, PMF.bind_apply]
  refine tsum_le_tsum fun msk₀ => mul_le_mul_right ?_ _
  have haux : ∀ (u₁ u₂ r₁ r₂ : List Bool),
      u₁.length = F₀.inLen κ → u₂.length = F₀.inLen κ →
      r₁.length = F₀.outLen κ → r₂.length = F₀.outLen κ →
      ((cprfCConstrain F₀ κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) (f κ)).eval.bind fun csk =>
        PMF.pure (decide (cprfCEval F₀ κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) (x κ) ≠
          cprfCCEval F₀ κ csk (x κ)))) true ≤
      ((F₀.constrain κ msk₀ (f κ)).eval.bind fun csk₀ =>
        PMF.pure (decide (F₀.eval κ msk₀ (x κ) ≠ F₀.ceval κ csk₀ (x κ)))) true := by
    intro u₁ u₂ r₁ r₂ hu1 hu2 hr1 hr2
    have hcon := cprfCConstrain_pack F₀ κ (msk₀ := msk₀) (C := f κ) hu1 hu2 hr1 hr2
    have hev := cprfCEval_pack F₀ κ (msk₀ := msk₀) (x := x κ) hu1 hu2 hr1 hr2
    change (((cprfCounterexample F₀).constrain κ _ (f κ)).eval.bind _) true ≤ _
    rw [hcon]
    simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
    refine tsum_le_tsum fun csk₀ => mul_le_mul_right ?_ _
    have ha1_len : (if F₀.evalPolicy κ (f κ) u₁ = true then r₁ else
        List.replicate (F₀.outLen κ) false).length = F₀.outLen κ := by
      split_ifs <;> simp [hr1]
    have ha2_len : (if F₀.evalPolicy κ (f κ) u₂ = true then r₂ else
        List.replicate (F₀.outLen κ) false).length = F₀.outLen κ := by
      split_ifs <;> simp [hr2]
    have hz_len : (if (!F₀.evalPolicy κ (f κ) u₁ && !F₀.evalPolicy κ (f κ) u₂ && (u₁ != u₂)) = true
        then List.zipWith Bool.xor r₁ r₂ else List.replicate (F₀.outLen κ) false).length =
        F₀.outLen κ := by
      split_ifs <;> simp [hr1, hr2]
    have hcev := cprfCCEval_pack F₀ κ (csk₀ := csk₀) (x := x κ) hu1 hu2 ha1_len ha2_len hz_len
    change (PMF.pure (decide ((cprfCounterexample F₀).eval κ _ (x κ) ≠
      (cprfCounterexample F₀).ceval κ _ (x κ)))) true ≤ _
    rw [hev, hcev]
    by_cases hxu1 : (x κ == u₁) = true
    · have hxu1_eq : x κ = u₁ := beq_iff_eq.mp hxu1
      have hp1 : F₀.evalPolicy κ (f κ) u₁ = true := hxu1_eq ▸ hfx κ
      simp [hxu1, hp1, PMF.pure_apply]
    · have hxu1F := Bool.eq_false_iff.mpr hxu1
      by_cases hxu2 : (x κ == u₂) = true
      · have hxu2_eq : x κ = u₂ := beq_iff_eq.mp hxu2
        have hp2 : F₀.evalPolicy κ (f κ) u₂ = true := hxu2_eq ▸ hfx κ
        simp [hxu1F, hxu2, hp2, PMF.pure_apply]
      · have hxu2F := Bool.eq_false_iff.mpr hxu2
        simp [hxu1F, hxu2F]
  calc
    _ ≤ ∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
          ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
            ∑' r₁, BitString.uniformList (F₀.outLen κ) r₁ *
              ∑' r₂, BitString.uniformList (F₀.outLen κ) r₂ *
                ((F₀.constrain κ msk₀ (f κ)).eval.bind fun csk₀ =>
                  PMF.pure (decide (F₀.eval κ msk₀ (x κ) ≠ F₀.ceval κ csk₀ (x κ)))) true := by
      refine tsum_le_tsum fun u₁ => ?_
      by_cases hu1 : u₁ ∈ (BitString.uniformList (F₀.inLen κ)).support
      · refine mul_le_mul_right (tsum_le_tsum fun u₂ => ?_) _
        by_cases hu2 : u₂ ∈ (BitString.uniformList (F₀.inLen κ)).support
        · refine mul_le_mul_right (tsum_le_tsum fun r₁ => ?_) _
          by_cases hr1 : r₁ ∈ (BitString.uniformList (F₀.outLen κ)).support
          · refine mul_le_mul_right (tsum_le_tsum fun r₂ => ?_) _
            by_cases hr2 : r₂ ∈ (BitString.uniformList (F₀.outLen κ)).support
            · refine mul_le_mul_right (haux u₁ u₂ r₁ r₂
                (BitString.length_of_mem_support_uniformList hu1)
                (BitString.length_of_mem_support_uniformList hu2)
                (BitString.length_of_mem_support_uniformList hr1)
                (BitString.length_of_mem_support_uniformList hr2)) _
            · rw [PMF.mem_support_iff, not_not] at hr2; simp [hr2]
          · rw [PMF.mem_support_iff, not_not] at hr1; simp [hr1]
        · rw [PMF.mem_support_iff, not_not] at hu2; simp [hu2]
      · rw [PMF.mem_support_iff, not_not] at hu1; simp [hu1]
    _ = ((F₀.constrain κ msk₀ (f κ)).eval.bind fun csk₀ =>
          PMF.pure (decide (F₀.eval κ msk₀ (x κ) ≠ F₀.ceval κ csk₀ (x κ)))) true := by
      simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Part 2: Adaptive-security break for `cprfCounterexample F₀` -/

private def cprfBreakAdv (F₀ : ConstrainedPRF) (f₀ : ℕ → List Bool) (cskCap : ℕ → ℕ)
    (κ : ℕ) (_aux : List Bool) : WordOracleComp CPRFOp Bool := do
  let csk ← List.take (2 * F₀.inLen κ + 3 * F₀.outLen κ + cskCap κ) <$>
    ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
      (CPRFOp.constrain, f₀ κ)
  let n := F₀.inLen κ
  let m := F₀.outLen κ
  let u₁ := padBits n csk
  let u₂ := padBits n (csk.drop n)
  let z := padBits m (csk.drop (2 * n + 2 * m))
  if u₁ == u₂ then
    return false
  else do
    let y₁ ← List.take m <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.eval, u₁)
    let yStar ← List.take m <$>
      ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) (CPRFOp.challenge, u₂)
    return decide (List.zipWith Bool.xor y₁ yStar = z)

private theorem isOraclePPT_cprfBreakAdv (F₀ : ConstrainedPRF) {f₀ : ℕ → List Bool}
    (hf₀_pt : ComputableInPolyTime f₀ encUnary encBits)
    {cskCap : ℕ → ℕ} (hcsk_pt : ComputableInPolyTime cskCap encUnary encUnary) :
    IsOraclePPT encBool (cprfBreakAdv F₀ f₀ cskCap) := by
  let enc0 := encPair encUnary encBits
  let enc1 := encPair enc0 encBits
  let enc2 := encPair enc1 encBits
  let enc3 := encPair enc2 encBits
  have hκ0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) enc0 encUnary := by polytime
  have hcap0 : ComputableInPolyTime
      (fun p : ℕ × List Bool => 2 * F₀.inLen p.1 + 3 * F₀.outLen p.1 + cskCap p.1)
      enc0 encUnary := by
    have _ := F₀.inLen_polyTime.comp hκ0
    have _ := F₀.outLen_polyTime.comp hκ0
    have _ := hcsk_pt.comp hκ0
    polytime
  have hq1 : IsOraclePPTOn (Operation := CPRFOp) enc0 encBits (fun p : ℕ × List Bool =>
      List.take (2 * F₀.inLen p.1 + 3 * F₀.outLen p.1 + cskCap p.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.constrain, f₀ p.1)) :=
    IsOraclePPTOn.query_take CPRFOp.constrain (hf₀_pt.comp hκ0) hcap0
  have hκ1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      enc1 encUnary := by polytime
  have hcsk1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2)
      enc1 encBits := by polytime
  have hn1 := F₀.inLen_polyTime.comp hκ1
  have hm1 := F₀.outLen_polyTime.comp hκ1
  have hu1_1 := computableInPolyTime_padBits hn1 hcsk1
  have hu2_1 := computableInPolyTime_padBits hn1 (ComputableInPolyTime.bitsDropWithInput hcsk1 hn1)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        padBits (F₀.inLen p.1.1) p.2 == padBits (F₀.inLen p.1.1) (p.2.drop (F₀.inLen p.1.1)))
      enc1 encBool := by
    convert ComputableInPolyTime.decide_eq' hu1_1 hu2_1 using 1
    funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, decide_eq_true_eq])
  have hq2 : IsOraclePPTOn (Operation := CPRFOp) enc1 encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take (F₀.outLen p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.eval, padBits (F₀.inLen p.1.1) p.2)) :=
    IsOraclePPTOn.query_take CPRFOp.eval hu1_1 hm1
  have hκ2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.1.1)
      enc2 encUnary := by polytime
  have hu2_2 := hu2_1.comp (ComputableInPolyTime.fst enc1 encBits)
  have hm2 := F₀.outLen_polyTime.comp hκ2
  have hq3 : IsOraclePPTOn (Operation := CPRFOp) enc2 encBits
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        List.take (F₀.outLen p.1.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.challenge, padBits (F₀.inLen p.1.1.1) (p.1.2.drop (F₀.inLen p.1.1.1)))) :=
    IsOraclePPTOn.query_take CPRFOp.challenge hu2_2 hm2
  have hfin : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
        decide (List.zipWith Bool.xor p.1.2 p.2 =
          padBits (F₀.outLen p.1.1.1.1)
            (p.1.1.2.drop (2 * F₀.inLen p.1.1.1.1 + 2 * F₀.outLen p.1.1.1.1))))
      enc3 encBool := by
    have hκ3 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => p.1.1.1.1)
        enc3 encUnary := by polytime
    have hcsk3 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => p.1.1.2)
        enc3 encBits := by polytime
    have hy1 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => p.1.2)
        enc3 encBits := by polytime
    have hys : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => p.2)
        enc3 encBits := by polytime
    have hn3 := F₀.inLen_polyTime.comp hκ3
    have hm3 := F₀.outLen_polyTime.comp hκ3
    have hoff3 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          2 * F₀.inLen p.1.1.1.1 + 2 * F₀.outLen p.1.1.1.1) enc3 encUnary := by
      have _ := hn3; have _ := hm3; polytime
    have hz3 := computableInPolyTime_padBits hm3
      (ComputableInPolyTime.bitsDropWithInput hcsk3 hoff3)
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.bitsZipWithInput Bool.xor hy1 hys) hz3
  have hstep3 : IsOraclePPTOn (Operation := CPRFOp) enc2 encBool
      (fun p => do
        let yStar ← List.take (F₀.outLen p.1.1.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.challenge, padBits (F₀.inLen p.1.1.1) (p.1.2.drop (F₀.inLen p.1.1.1)))
        pure (decide (List.zipWith Bool.xor p.2 yStar =
          padBits (F₀.outLen p.1.1.1)
            (p.1.2.drop (2 * F₀.inLen p.1.1.1 + 2 * F₀.outLen p.1.1.1))))) := by
    simpa only [bind_pure_comp] using hq3.map_with hfin
  have hbranchFalse := hq2.bind_with (second := fun p y₁ => do
      let yStar ← List.take (F₀.outLen p.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.challenge, padBits (F₀.inLen p.1.1) (p.2.drop (F₀.inLen p.1.1)))
      pure (decide (List.zipWith Bool.xor y₁ yStar =
        padBits (F₀.outLen p.1.1)
          (p.2.drop (2 * F₀.inLen p.1.1 + 2 * F₀.outLen p.1.1))))) hstep3
  have hstep1 := IsOraclePPTOn.cond hcond
    (ComputableInPolyTime.const (encIn := enc1) (encOut := encBool) false).isPPTOn.isOraclePPTOn
    hbranchFalse
  refine ((hq1.bind_with (second := fun p csk =>
      if (padBits (F₀.inLen p.1) csk == padBits (F₀.inLen p.1) (csk.drop (F₀.inLen p.1))) = true
      then pure false
      else do
        let y₁ ← List.take (F₀.outLen p.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.eval, padBits (F₀.inLen p.1) csk)
        let yStar ← List.take (F₀.outLen p.1) <$>
          ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
            (CPRFOp.challenge, padBits (F₀.inLen p.1) (csk.drop (F₀.inLen p.1)))
        pure (decide (List.zipWith Bool.xor y₁ yStar =
          padBits (F₀.outLen p.1)
            (csk.drop (2 * F₀.inLen p.1 + 2 * F₀.outLen p.1))))) hstep1).congr
    fun p State oracle s => ?_).isOraclePPT
  unfold cprfBreakAdv
  rfl

theorem runWith_bind_cprfC {State α β : Type}
    (oracle : CPRFOp × List Bool → State → PMF (List Bool × State))
    (p : WordOracleComp CPRFOp α) (k : α → WordOracleComp CPRFOp β) (st : State) :
    ProbOracleComp.runWith oracle (p >>= k) st =
      (ProbOracleComp.runWith oracle p st).bind fun r =>
        ProbOracleComp.runWith oracle (k r.1) r.2 := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
    StateT.run_bind, PMF.monad_bind_eq_bind]

theorem runWith_query_take_cprfC {State : Type}
    (oracle : CPRFOp × List Bool → State → PMF (List Bool × State))
    (q : CPRFOp × List Bool) (cap : ℕ) (st : State) :
    ProbOracleComp.runWith oracle
      (List.take cap <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool) q) st =
      (oracle q st).map fun r => (r.1.take cap, r.2) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.query, OracleComp.interpret_map,
    OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_map]
  rfl

private lemma eval_cprfBreakAdv (F₀ : ConstrainedPRF)
    {f₀ : ℕ → List Bool} (hf₀_valid : ∀ κ, F₀.validPolicy κ (f₀ κ) = true)
    (hf₀_false : ∀ κ x, F₀.evalPolicy κ (f₀ κ) x = false)
    {cskCap : ℕ → ℕ}
    (hcsk_le : ∀ κ, ∀ msk₀ ∈ (ProbComp.eval (F₀.gen κ)).support,
      ∀ csk₀ ∈ (ProbComp.eval (F₀.constrain κ msk₀ (f₀ κ))).support, csk₀.length ≤ cskCap κ)
    (b : Bool) (κ : ℕ) :
    ProbComp.eval ((cprfCounterexample F₀).adaptiveGame b (cprfBreakAdv F₀ f₀ cskCap) κ) =
      (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
        (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
          if u₁ = u₂ then PMF.pure false
          else if !b then PMF.pure true
          else (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
            (BitString.uniformList (F₀.outLen κ)).map fun yStar => decide (yStar = r₂) := by
  have hgen_eq := cprfCounterexample_gen_eq F₀ κ
  simp only [ConstrainedPRF.eval_adaptiveGame, eval_run_interpret_probComp, hgen_eq]
  have hinner : ∀ msk₀ ∈ (F₀.gen κ).eval.support,
      ∀ u₁ ∈ (BitString.uniformList (F₀.inLen κ)).support,
      ∀ u₂ ∈ (BitString.uniformList (F₀.inLen κ)).support,
      ∀ r₁ ∈ (BitString.uniformList (F₀.outLen κ)).support,
      ∀ r₂ ∈ (BitString.uniformList (F₀.outLen κ)).support,
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (((cprfCounterexample F₀).adaptiveHandler κ
            (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
          (cprfBreakAdv F₀ f₀ cskCap κ []) CPRFState.init).map Prod.fst =
        (if u₁ = u₂ then PMF.pure false
         else if !b then PMF.pure true
         else (BitString.uniformList (F₀.outLen κ)).map fun yStar => decide (yStar = r₂)) := by
    intro msk₀ hmsk₀ u₁ hu1 u₂ hu2 r₁ hr1 r₂ hr2
    have hlu1 := BitString.length_of_mem_support_uniformList hu1
    have hlu2 := BitString.length_of_mem_support_uniformList hu2
    have hlr1 := BitString.length_of_mem_support_uniformList hr1
    have hlr2 := BitString.length_of_mem_support_uniformList hr2
    unfold cprfBreakAdv
    simp only [runWith_bind_cprfC, runWith_query_take_cprfC, PMF.map_bind, PMF.bind_map,
      Function.comp_def]
    have hcon_step :
        (((cprfCounterexample F₀).adaptiveHandler κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b
          (CPRFOp.constrain, f₀ κ)).run CPRFState.init).eval =
        (F₀.constrain κ msk₀ (f₀ κ)).eval.map fun csk₀ =>
          (u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++ List.replicate (F₀.outLen κ) false ++
            (if (u₁ != u₂) = true then List.zipWith Bool.xor r₁ r₂
              else List.replicate (F₀.outLen κ) false) ++ csk₀,
            { CPRFState.init with constrained := some (f₀ κ) }) := by
      change (ConstrainedPRF.adaptiveHandler (cprfCounterexample F₀) κ _ b _ CPRFState.init).eval =
        _
      have hvp : (cprfCounterexample F₀).validPolicy = F₀.validPolicy := rfl
      rw [ConstrainedPRF.adaptiveHandler_constrain]
      simp only [CPRFState.init_constrained, CPRFState.init_challenged, Option.isNone_none,
        hvp, hf₀_valid κ, Bool.and_self, ite_true]
      rw [cprfCConstrain_pack F₀ κ hlu1 hlu2 hlr1 hlr2]
      simp only [hf₀_false κ, Bool.not_false, Bool.false_eq_true, ite_false, Bool.true_and,
        pmf_norm, PMF.map]
    rw [hcon_step, PMF.bind_map]
    trans (F₀.constrain κ msk₀ (f₀ κ)).eval.bind fun _ =>
        (if u₁ = u₂ then PMF.pure false
         else if !b then PMF.pure true
         else (BitString.uniformList (F₀.outLen κ)).map fun yStar => decide (yStar = r₂))
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun csk₀ hcsk₀ => ?_
      dsimp only [Function.comp_def]
      have hzlen : (if (u₁ != u₂) = true then List.zipWith Bool.xor r₁ r₂
          else List.replicate (F₀.outLen κ) false).length = F₀.outLen κ := by
        split_ifs <;> simp [hlr1, hlr2]
      have htake_csk : List.take (2 * F₀.inLen κ + 3 * F₀.outLen κ + cskCap κ)
          (u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++ List.replicate (F₀.outLen κ) false ++
            (if (u₁ != u₂) = true then List.zipWith Bool.xor r₁ r₂
              else List.replicate (F₀.outLen κ) false) ++ csk₀) =
          u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++ List.replicate (F₀.outLen κ) false ++
            (if (u₁ != u₂) = true then List.zipWith Bool.xor r₁ r₂
              else List.replicate (F₀.outLen κ) false) ++ csk₀ := by
        apply List.take_of_length_le
        have hle := hcsk_le κ msk₀ hmsk₀ csk₀ hcsk₀
        simp only [List.length_append, List.length_replicate, hlu1, hlu2, hzlen]
        omega
      rw [htake_csk]
      set z0 := if (u₁ != u₂) = true then List.zipWith Bool.xor r₁ r₂
          else List.replicate (F₀.outLen κ) false
      have hu1_ext : padBits (F₀.inLen κ)
          (u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++
            List.replicate (F₀.outLen κ) false ++ z0 ++ csk₀) = u₁ := by
        simpa only [List.append_assoc] using padBits_append_left hlu1
      have hu2_ext : padBits (F₀.inLen κ)
          ((u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++
            List.replicate (F₀.outLen κ) false ++ z0 ++ csk₀).drop (F₀.inLen κ)) = u₂ := by
        have hd : (u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++
            List.replicate (F₀.outLen κ) false ++ z0 ++ csk₀).drop (F₀.inLen κ) =
            u₂ ++ List.replicate (F₀.outLen κ) false ++ List.replicate (F₀.outLen κ) false ++
              z0 ++ csk₀ := by
          simp only [List.append_assoc, ← hlu1, List.drop_left]
        rw [hd]; simpa only [List.append_assoc] using padBits_append_left hlu2
      have hz_ext : padBits (F₀.outLen κ)
          ((u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++
            List.replicate (F₀.outLen κ) false ++ z0 ++ csk₀).drop
              (2 * F₀.inLen κ + 2 * F₀.outLen κ)) = z0 := by
        have hd : (u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++
            List.replicate (F₀.outLen κ) false ++ z0 ++ csk₀).drop
              (2 * F₀.inLen κ + 2 * F₀.outLen κ) = z0 ++ csk₀ := by
          rw [show u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++
              List.replicate (F₀.outLen κ) false ++ z0 ++ csk₀ =
              (u₁ ++ u₂ ++ List.replicate (F₀.outLen κ) false ++
                List.replicate (F₀.outLen κ) false) ++ (z0 ++ csk₀) by simp]
          exact List.drop_left' (by simp [hlu1, hlu2]; omega)
        rw [hd]; exact padBits_append_left hzlen
      rw [hu1_ext, hu2_ext, hz_ext]
      by_cases heq : u₁ = u₂
      · simp [heq, ProbOracleComp.runWith_pure]
      · have hbeqF : (u₁ == u₂) = false := beq_false_of_ne heq
        have hbneT : (u₁ != u₂) = true := by simp [bne, hbeqF]
        have hz0_eq : z0 = List.zipWith Bool.xor r₁ r₂ := by simp [z0, hbneT]
        simp only [heq, ite_false, hbeqF, Bool.false_eq_true, runWith_bind_cprfC,
          runWith_query_take_cprfC, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
          Function.comp_def]
        have hev_step :
            (((cprfCounterexample F₀).adaptiveHandler κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b
              (CPRFOp.eval, u₁)).run { CPRFState.init with constrained := some (f₀ κ) }).eval =
            PMF.pure (r₁, { CPRFState.init with queried := [u₁], constrained := some (f₀ κ) }) := by
          change (ConstrainedPRF.adaptiveHandler (cprfCounterexample F₀) κ _ b _ _).eval = _
          have hin : (cprfCounterexample F₀).inLen = F₀.inLen := rfl
          rw [ConstrainedPRF.adaptiveHandler_eval]
          simp only [CPRFState.init_queried, CPRFState.init_challenged, hin, hlu1, ne_eq,
            reduceCtorEq, not_false_eq_true, and_self, ite_true,
            cprfCEval_pack F₀ κ hlu1 hlu2 hlr1 hlr2, beq_self_eq_true, pmf_norm]
        rw [hev_step, PMF.pure_bind, List.take_of_length_le hlr1.le]
        have hch_step :
            (((cprfCounterexample F₀).adaptiveHandler κ (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b
              (CPRFOp.challenge, u₂)).run
                { CPRFState.init with queried := [u₁], constrained := some (f₀ κ) }).eval =
            if !b then
              PMF.pure (r₂, { CPRFState.init with
                queried := [u₁], constrained := some (f₀ κ), challenged := some u₂ })
            else
              (BitString.uniformList (F₀.outLen κ)).map fun yStar =>
                (yStar, { CPRFState.init with
                  queried := [u₁], constrained := some (f₀ κ), challenged := some u₂ }) := by
          change (ConstrainedPRF.adaptiveHandler (cprfCounterexample F₀) κ _ b _ _).eval = _
          have hnotmem : ([u₁].contains u₂) = false := by
            rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
            simp [Ne.symm heq]
          have hbeq21 : (u₂ == u₁) = false := beq_false_of_ne (Ne.symm heq)
          have hin : (cprfCounterexample F₀).inLen = F₀.inLen := rfl
          have hout : (cprfCounterexample F₀).outLen = F₀.outLen := rfl
          have hep : (cprfCounterexample F₀).evalPolicy = F₀.evalPolicy := rfl
          rw [ConstrainedPRF.adaptiveHandler_challenge]
          simp only [CPRFState.init_challenged, Option.isNone_none,
            hin, hout, hep, hlu2, beq_self_eq_true, hnotmem, Bool.not_false, hf₀_false κ,
            Bool.and_self, ite_true]
          cases b
          · simp only [Bool.not_false, ite_true, pmf_norm]
            congr 1; ext1
            · rw [cprfCEval_pack F₀ κ hlu1 hlu2 hlr1 hlr2]
              simp [hbeq21]
            · rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pmf_norm,
              BitString.eval_sampleList, PMF.map]
        rw [hch_step]
        cases b
        · simp only [Bool.not_false, ite_true, PMF.pure_bind, PMF.pure_map,
            List.take_of_length_le hlr2.le, hz0_eq, decide_true]
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, PMF.map, PMF.bind_bind,
            PMF.pure_bind]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun yStar hyStar => ?_
          have hly := BitString.length_of_mem_support_uniformList hyStar
          simp only [Function.comp_def, PMF.pure_bind, List.take_of_length_le hly.le, hz0_eq,
            zipWith_xor_inj_right (hlr1.trans hly.symm) (hlr1.trans hlr2.symm)]
    · exact PMF.bind_const _ _
  have hcollapse :
      (F₀.gen κ).eval.bind (fun msk₀ =>
        (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
          (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
            (BitString.uniformList (F₀.outLen κ)).bind fun r₁ =>
              (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
                (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval (((cprfCounterexample F₀).adaptiveHandler κ
                    (u₁ ++ u₂ ++ r₁ ++ r₂ ++ msk₀) b q).run s))
                  (cprfBreakAdv F₀ f₀ cskCap κ []) CPRFState.init).map Prod.fst) =
      (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
        (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
          if u₁ = u₂ then PMF.pure false
          else if !b then PMF.pure true
          else (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
            (BitString.uniformList (F₀.outLen κ)).map fun yStar => decide (yStar = r₂) := by
    trans (F₀.gen κ).eval.bind (fun _ =>
      (BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
        (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
          if u₁ = u₂ then PMF.pure false
          else if !b then PMF.pure true
          else (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
            (BitString.uniformList (F₀.outLen κ)).map fun yStar => decide (yStar = r₂))
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun msk₀ hmsk₀ => ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun u₁ hu1 => ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun u₂ hu2 => ?_
      trans (BitString.uniformList (F₀.outLen κ)).bind fun _ =>
          if u₁ = u₂ then PMF.pure false
          else if !b then PMF.pure true
          else (BitString.uniformList (F₀.outLen κ)).bind fun r₂ =>
            (BitString.uniformList (F₀.outLen κ)).map fun yStar => decide (yStar = r₂)
      · refine Probability.PMF.bind_congr_on_support _ _ _ fun r₁ hr1 => ?_
        by_cases heq : u₁ = u₂
        · simp only [heq, ite_true]
          trans (BitString.uniformList (F₀.outLen κ)).bind fun _ => PMF.pure false
          · refine Probability.PMF.bind_congr_on_support _ _ _ fun r₂ hr2 => ?_
            simpa [heq] using hinner msk₀ hmsk₀ u₁ hu1 u₂ hu2 r₁ hr1 r₂ hr2
          · exact PMF.bind_const _ _
        · cases b
          · simp only [heq, ite_false, Bool.not_false, ite_true]
            trans (BitString.uniformList (F₀.outLen κ)).bind fun _ => PMF.pure true
            · refine Probability.PMF.bind_congr_on_support _ _ _ fun r₂ hr2 => ?_
              simpa [heq] using hinner msk₀ hmsk₀ u₁ hu1 u₂ hu2 r₁ hr1 r₂ hr2
            · exact PMF.bind_const _ _
          · simp only [heq, ite_false, Bool.not_true, Bool.false_eq_true]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun r₂ hr2 => ?_
            simpa [heq] using hinner msk₀ hmsk₀ u₁ hu1 u₂ hu2 r₁ hr1 r₂ hr2
      · exact PMF.bind_const _ _
    · exact PMF.bind_const _ _
  simpa only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.map, Function.comp_def] using
    hcollapse

theorem cprfCounterexample_not_isAdaptiveSecure (F₀ : ConstrainedPRF)
    (hIn : ∀ κ, κ + 2 ≤ F₀.inLen κ) (hOut : ∀ κ, 1 ≤ F₀.outLen κ)
    {f₀ : ℕ → List Bool} (hf₀_pt : ComputableInPolyTime f₀ encUnary encBits)
    (hf₀_valid : ∀ κ, F₀.validPolicy κ (f₀ κ) = true)
    (hf₀_false : ∀ κ x, F₀.evalPolicy κ (f₀ κ) x = false) :
    ¬ (cprfCounterexample F₀).IsAdaptiveSecure := by
  obtain ⟨cm, dm, hmskLen⟩ := F₀.gen_ppt.length_le
  obtain ⟨cc, dc, hcskLen⟩ := F₀.constrain_ppt.length_le
  obtain ⟨cf, df, hfLen⟩ := hf₀_pt.polyBounded_length.exists_le
  let mskBound (κ : ℕ) : ℕ := cm * (κ + 1) ^ dm
  let fBound (κ : ℕ) : ℕ := cf * (κ + 1) ^ df
  let cskCap (κ : ℕ) : ℕ := cc * (2 * κ + 1 + (2 * mskBound κ + 1 + fBound κ) + 1) ^ dc
  have hcsk_pt : ComputableInPolyTime cskCap encUnary encUnary := by
    dsimp only [cskCap, mskBound, fBound]; polytime
  have hcsk_le : ∀ κ, ∀ msk₀ ∈ (ProbComp.eval (F₀.gen κ)).support,
      ∀ csk₀ ∈ (ProbComp.eval (F₀.constrain κ msk₀ (f₀ κ))).support, csk₀.length ≤ cskCap κ := by
    intro κ msk₀ hmsk₀ csk₀ hcsk₀
    have h1 : msk₀.length ≤ mskBound κ := by
      simpa [mskBound, encUnary_apply, List.length_replicate, encBits_apply] using
        hmskLen κ msk₀ hmsk₀
    have h2 : (f₀ κ).length ≤ fBound κ := by
      simpa [fBound, encUnary_apply, List.length_replicate, encBits_apply] using hfLen κ
    have h3 : csk₀.length ≤
        cc * ((encPair encUnary (encPair encBits encBits) (κ, msk₀, f₀ κ)).length + 1) ^ dc := by
      simpa [encBits_apply] using hcskLen (κ, msk₀, f₀ κ) csk₀ hcsk₀
    have h4 : (encPair encUnary (encPair encBits encBits) (κ, msk₀, f₀ κ)).length + 1 ≤
        2 * κ + 1 + (2 * mskBound κ + 1 + fBound κ) + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]; omega
    exact h3.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h4 dc))
  intro hAdapt
  have hneg := hAdapt (cprfBreakAdv F₀ f₀ cskCap) (isOraclePPT_cprfBreakAdv F₀ hf₀_pt hcsk_pt)
  refine not_negligible_of_eventually_ge (c := (1 / 4 : ℝ≥0)) (by norm_num)
    (Filter.Eventually.of_forall fun κ => ?_) hneg
  have hpf : (3 / 4 : ℝ≥0) ≤ Game.succProbability
      (ProbComp.eval ((cprfCounterexample F₀).adaptiveGame false
        (cprfBreakAdv F₀ f₀ cskCap) κ)) := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
      eval_cprfBreakAdv F₀ hf₀_valid hf₀_false hcsk_le false κ]
    have hle_eq : ((BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
        (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
          if u₁ = u₂ then PMF.pure true else PMF.pure false) true ≤ (1 / 4 : ℝ≥0∞) := by
      simp only [PMF.bind_apply]
      calc
        _ ≤ ∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ * (1 / 4 : ℝ≥0∞) := by
          refine tsum_le_tsum fun u₁ => mul_le_mul_right ?_ _
          have h1 : (∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ *
              (if u₁ = u₂ then PMF.pure true else PMF.pure false) true) =
              BitString.uniformList (F₀.inLen κ) u₁ := by
            rw [tsum_eq_single u₁]
            · simp [PMF.pure_apply]
            · intro u₂ hu₂; simp [Ne.symm hu₂, PMF.pure_apply]
          rw [h1]
          refine (BitString.uniformList_apply_le (F₀.inLen κ) u₁).trans ?_
          have hpow : (4 : ℝ≥0∞) ≤ 2 ^ F₀.inLen κ := by
            have h2 : 2 ^ 2 ≤ 2 ^ F₀.inLen κ :=
              Nat.pow_le_pow_right (by omega) (by have := hIn κ; omega)
            exact_mod_cast h2
          exact ENNReal.div_le_div_left hpow 1
        _ = 1 / 4 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hsum1 :
        ((BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
          (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
            if u₁ = u₂ then PMF.pure false else PMF.pure true) true +
        ((BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
          (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
            if u₁ = u₂ then PMF.pure true else PMF.pure false) true = 1 := by
      simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
      have hpoint : ∀ u₁ u₂ : List Bool,
          (if u₁ = u₂ then PMF.pure false else PMF.pure true) true +
          (if u₁ = u₂ then PMF.pure true else PMF.pure false) true = (1 : ℝ≥0∞) := by
        intro u₁ u₂; split_ifs <;> simp [PMF.pure_apply]
      simp only [hpoint, mul_one, PMF.tsum_coe]
    have h34 : ((3 / 4 : ℝ≥0) : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
      rw [show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_add]
      norm_num
    have hgoal : ((3 / 4 : ℝ≥0) : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) ≤
        ((BitString.uniformList (F₀.inLen κ)).bind fun u₁ =>
          (BitString.uniformList (F₀.inLen κ)).bind fun u₂ =>
            if u₁ = u₂ then PMF.pure false else PMF.pure true) true + (1 / 4 : ℝ≥0∞) := by
      calc
        ((3 / 4 : ℝ≥0) : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := h34
        _ = _ := hsum1.symm
        _ ≤ _ := add_le_add le_rfl hle_eq
    have hfin : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by simp
    exact (ENNReal.add_le_add_iff_right hfin).mp hgoal
  have hpt : Game.succProbability
      (ProbComp.eval ((cprfCounterexample F₀).adaptiveGame true
        (cprfBreakAdv F₀ f₀ cskCap) κ)) ≤ (1 / 2 : ℝ≥0) := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
      eval_cprfBreakAdv F₀ hf₀_valid hf₀_false hcsk_le true κ]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, PMF.bind_apply]
    calc
      _ ≤ ∑' u₁, BitString.uniformList (F₀.inLen κ) u₁ *
            ∑' u₂, BitString.uniformList (F₀.inLen κ) u₂ * ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        refine tsum_le_tsum fun u₁ => mul_le_mul_right (tsum_le_tsum fun u₂ =>
          mul_le_mul_right ?_ _) _
        split_ifs
        · simp [PMF.pure_apply]
        · simp only [PMF.bind_apply]
          calc
            _ ≤ ∑' r₂, BitString.uniformList (F₀.outLen κ) r₂ * ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
              refine tsum_le_tsum fun r₂ => mul_le_mul_right ?_ _
              have heq_y : ((BitString.uniformList (F₀.outLen κ)).map
                  fun yStar => decide (yStar = r₂)) true =
                  BitString.uniformList (F₀.outLen κ) r₂ := by
                rw [PMF.map_apply, tsum_eq_single r₂]
                · simp
                · intro y hy; simp [hy]
              rw [heq_y]
              refine (BitString.uniformList_apply_le (F₀.outLen κ) r₂).trans ?_
              have hpow : (2 : ℝ≥0∞) ≤ 2 ^ F₀.outLen κ := by
                have h2 : 2 ^ 1 ≤ 2 ^ F₀.outLen κ := Nat.pow_le_pow_right (by omega) (hOut κ)
                exact_mod_cast h2
              rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 by norm_num]
              exact ENNReal.div_le_div_left hpow 1
            _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hcoe := Game.coe_advantage
    (ProbComp.eval ((cprfCounterexample F₀).adaptiveGame false (cprfBreakAdv F₀ f₀ cskCap) κ))
    (ProbComp.eval ((cprfCounterexample F₀).adaptiveGame true (cprfBreakAdv F₀ f₀ cskCap) κ))
  have hpfR : (3 / 4 : ℝ) ≤ Game.succProbability
      (ProbComp.eval ((cprfCounterexample F₀).adaptiveGame false
        (cprfBreakAdv F₀ f₀ cskCap) κ)) := by exact_mod_cast hpf
  have hptR : (Game.succProbability
      (ProbComp.eval ((cprfCounterexample F₀).adaptiveGame true
        (cprfBreakAdv F₀ f₀ cskCap) κ)) : ℝ) ≤ 1 / 2 := by exact_mod_cast hpt
  have hadvR : (1 / 4 : ℝ) ≤ Game.advantage
      (ProbComp.eval ((cprfCounterexample F₀).adaptiveGame false
        (cprfBreakAdv F₀ f₀ cskCap) κ))
      (ProbComp.eval ((cprfCounterexample F₀).adaptiveGame true
        (cprfBreakAdv F₀ f₀ cskCap) κ)) := by
    rw [hcoe]
    exact (by linarith : (1 / 4 : ℝ) ≤ _ - _).trans (le_abs_self _)
  exact_mod_cast hadvR


end Papers.arxiv_2608_03174
