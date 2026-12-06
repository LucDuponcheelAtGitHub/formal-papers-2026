module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiyuki Ootani, "Search-Bound Proximity
   Proofs: Binding Encrypted Geographic Search to Zero-Knowledge Verification",
   arXiv:2604.03902, https://arxiv.org/abs/2604.03902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03902.Protocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Core Session Binding, Cross-Session Isolation, and Transcript-Level Authorization (Theorems 1–3)

This module formalizes Theorems 1, 2, and 3 of Yoshiyuki Ootani, *Search-Bound Proximity Proofs:
Binding Encrypted Geographic Search to Zero-Knowledge Verification* (`arXiv:2604.03902`, Sections
5.5–5.7):

* **Theorem 1 (Core Session Binding, Section 5.5)**: under hash
  collision resistance (`Cslib.Crypto.CollisionResistant`) and NIZK public-input digest binding
  (`NIZKScheme.DigestBinding`), any uniform strict PPT adversary that produces a transcript `τ*`
  whose proof `π*` was validly generated under a nonce `N* ≠ N_S` makes `verifyCore` accept `τ*`
  under session `S` with at most negligible probability.
* **Theorem 2 (Cross-Session Isolation, Section 5.6)**: under hash
  collision resistance (`Cslib.Crypto.CollisionResistant`) and LP injectivity alone, for sessions
  `S₁, S₂` with `N₁ ≠ N₂`, any uniform strict PPT adversary producing a single transcript `τ₁`
  accepted by `verifyCore` under both `S₁` and `S₂` succeeds with at most negligible probability.
* **Theorem 3 (Transcript-Level Authorization (A4b), Section 5.7)**:
  under Merkle target-binding security (`MerkleAuthScheme.TargetBinding`), no uniform strict PPT
  adversary can cause `verifyFull` to accept a transcript for `D ∉ R_S` except with negligible
  probability — with an unconditional specialization to `sbppMerkleScheme H` under `HashFamily H`.

## Main definitions

* `Papers.arxiv_2604_03902.CoreBindingOutput`, `coreSessionBindingGame`,
  `coreBindingToCollisionFinder`, `coreBindingToDigestBreaker`: Theorem 1 game and PPT reductions.
* `Papers.arxiv_2604_03902.CrossSessionOutput`, `crossSessionIsolationGame`,
  `crossSessionToCollisionFinder`: Theorem 2 game and zero-loss PPT reduction.
* `Papers.arxiv_2604_03902.TranscriptAuthOutput`, `transcriptAuthGame`,
  `transcriptAuthToMerkleBreaker`: Theorem 3 game and zero-loss PPT reduction.

## Main results

* `Papers.arxiv_2604_03902.succProbability_coreSessionBindingGame_le`,
  `theorem_core_session_binding`: quantitative union bound and asymptotic negligible security for
  Theorem 1 (`thm:core-binding`).
* `Papers.arxiv_2604_03902.succProbability_crossSessionIsolationGame_le`,
  `theorem_cross_session_isolation`: zero-loss quantitative bound and asymptotic negligible
  security for Theorem 2 (`thm:cross-session`).
* `Papers.arxiv_2604_03902.succProbability_transcriptAuthGame_le`,
  `theorem_transcript_level_authorization`,
  `theorem_transcript_level_authorization_of_hashFamily`: zero-loss quantitative bound and
  asymptotic negligible security for Theorem 3 (`thm:transcript-auth`).
-/

public section

namespace Papers.arxiv_2604_03902

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Theorem 1: Core Session Binding -/

/-- Output of a Core Session Binding adversary: a target session `session`, timestamp `now`,
submitted transcript `transcript = (π*, pub*, D)`, and the originating context `(origDropId,
origPolicyVersion, origEpoch, origNonce, origPub)` with `origNonce ≠ session.nonce` under which
`π*` was generated (Section 5.5, Theorem 1). -/
@[ext]
structure CoreBindingOutput where
  /-- Target session `S` with nonce `N_S`. -/
  session : SessionRecord
  /-- Verification timestamp. -/
  now : ℕ
  /-- Submitted transcript `τ* = (π*, pub*, D)`. -/
  transcript : CoreTranscript
  /-- Originating drop identifier under which `π*` was generated. -/
  origDropId : List Bool
  /-- Originating policy version under which `π*` was generated. -/
  origPolicyVersion : List Bool
  /-- Originating epoch under which `π*` was generated. -/
  origEpoch : List Bool
  /-- Originating session nonce `N* ≠ N_S` under which `π*` was generated. -/
  origNonce : List Bool
  /-- Originating public input committing to `cd_core(..., N*)`. -/
  origPub : PublicInput
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `CoreBindingOutput`. -/
def encCoreBindingOutput : CoreBindingOutput ↪ List Bool :=
  encOfEquiv
    { toFun o :=
        ((o.session, o.now, o.transcript),
         ((o.origDropId, o.origPolicyVersion), (o.origEpoch, o.origNonce, o.origPub)))
      invFun p :=
        ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encSessionRecord (encPair encNat encCoreTranscript))
      (encPair (encPair encBits encBits)
        (encPair encBits (encPair encBits encPublicInput))))

section CoreBindingOutputPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encCoreBindingOutput_fields_polyTime :
    ComputableInPolyTime
      (fun o : CoreBindingOutput =>
        ((o.session, o.now, o.transcript),
         ((o.origDropId, o.origPolicyVersion), (o.origEpoch, o.origNonce, o.origPub))))
      encCoreBindingOutput
      (encPair (encPair encSessionRecord (encPair encNat encCoreTranscript))
        (encPair (encPair encBits encBits)
          (encPair encBits (encPair encBits encPublicInput)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `CoreBindingOutput.session` is polynomial-time. -/
@[fun_prop]
theorem encCoreBindingOutput_session_polyTime {f : γ → CoreBindingOutput}
    (hf : ComputableInPolyTime f encIn encCoreBindingOutput) :
    ComputableInPolyTime (fun a => (f a).session) encIn encSessionRecord :=
  encCoreBindingOutput_fields_polyTime.fst'.fst'.comp hf

/-- Reading `CoreBindingOutput.transcript` is polynomial-time. -/
@[fun_prop]
theorem encCoreBindingOutput_transcript_polyTime {f : γ → CoreBindingOutput}
    (hf : ComputableInPolyTime f encIn encCoreBindingOutput) :
    ComputableInPolyTime (fun a => (f a).transcript) encIn encCoreTranscript :=
  encCoreBindingOutput_fields_polyTime.fst'.snd'.snd'.comp hf

/-- Reading `CoreBindingOutput.origDropId` is polynomial-time. -/
@[fun_prop]
theorem encCoreBindingOutput_origDropId_polyTime {f : γ → CoreBindingOutput}
    (hf : ComputableInPolyTime f encIn encCoreBindingOutput) :
    ComputableInPolyTime (fun a => (f a).origDropId) encIn encBits :=
  encCoreBindingOutput_fields_polyTime.snd'.fst'.fst'.comp hf

/-- Reading `CoreBindingOutput.origPolicyVersion` is polynomial-time. -/
@[fun_prop]
theorem encCoreBindingOutput_origPolicyVersion_polyTime {f : γ → CoreBindingOutput}
    (hf : ComputableInPolyTime f encIn encCoreBindingOutput) :
    ComputableInPolyTime (fun a => (f a).origPolicyVersion) encIn encBits :=
  encCoreBindingOutput_fields_polyTime.snd'.fst'.snd'.comp hf

/-- Reading `CoreBindingOutput.origEpoch` is polynomial-time. -/
@[fun_prop]
theorem encCoreBindingOutput_origEpoch_polyTime {f : γ → CoreBindingOutput}
    (hf : ComputableInPolyTime f encIn encCoreBindingOutput) :
    ComputableInPolyTime (fun a => (f a).origEpoch) encIn encBits :=
  encCoreBindingOutput_fields_polyTime.snd'.snd'.fst'.comp hf

/-- Reading `CoreBindingOutput.origNonce` is polynomial-time. -/
@[fun_prop]
theorem encCoreBindingOutput_origNonce_polyTime {f : γ → CoreBindingOutput}
    (hf : ComputableInPolyTime f encIn encCoreBindingOutput) :
    ComputableInPolyTime (fun a => (f a).origNonce) encIn encBits :=
  encCoreBindingOutput_fields_polyTime.snd'.snd'.snd'.fst'.comp hf

/-- Reading `CoreBindingOutput.origPub` is polynomial-time. -/
@[fun_prop]
theorem encCoreBindingOutput_origPub_polyTime {f : γ → CoreBindingOutput}
    (hf : ComputableInPolyTime f encIn encCoreBindingOutput) :
    ComputableInPolyTime (fun a => (f a).origPub) encIn encPublicInput :=
  encCoreBindingOutput_fields_polyTime.snd'.snd'.snd'.snd'.comp hf

/-- Constructing a `CoreBindingOutput` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encCoreBindingOutput_mk_polyTime
    {s : γ → SessionRecord} {now : γ → ℕ} {tr : γ → CoreTranscript}
    {od opv oe on : γ → List Bool} {opub : γ → PublicInput}
    (hs : ComputableInPolyTime s encIn encSessionRecord)
    (hnow : ComputableInPolyTime now encIn encNat)
    (htr : ComputableInPolyTime tr encIn encCoreTranscript)
    (hod : ComputableInPolyTime od encIn encBits)
    (hopv : ComputableInPolyTime opv encIn encBits)
    (hoe : ComputableInPolyTime oe encIn encBits)
    (hon : ComputableInPolyTime on encIn encBits)
    (hopub : ComputableInPolyTime opub encIn encPublicInput) :
    ComputableInPolyTime
      (fun a => CoreBindingOutput.mk (s a) (now a) (tr a)
        (od a) (opv a) (oe a) (on a) (opub a))
      encIn encCoreBindingOutput :=
  ComputableInPolyTime.of_enc_eq
    ((hs.prod (hnow.prod htr)).prod
      ((hod.prod hopv).prod (hoe.prod (hon.prod hopub))))
    fun _ => rfl

end CoreBindingOutputPolyTime

/-- Adversary attacking Core Session Binding (Theorem 1), receiving `(n, encPair (k, crs))`. -/
abbrev CoreBindingAdversary := ℕ → List Bool → ProbComp CoreBindingOutput

/-- Check whether `out` wins the Core Session Binding game: `out.transcript` is accepted by
`verifyCore` under `out.session`, while `out.transcript.proof` was validly generated for
`out.origPub` committing to a distinct nonce `out.origNonce ≠ out.session.nonce`. -/
def isCoreBindingBreak (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (out : CoreBindingOutput) : Bool :=
  (out.origNonce != out.session.nonce) &&
    (out.origPub.challengeDigest ==
      coreDigest H k out.origDropId out.origPolicyVersion out.origEpoch out.origNonce) &&
    nizk.verify crs out.origPub out.transcript.proof &&
    verifyCore H nizk k crs out.session out.now out.transcript

/-- Core Session Binding experiment (Theorem 1): sample uniform `n`-bit hash key `k` and CRS
`crs ← nizk.setup n`, run `adv`, and check `isCoreBindingBreak`. -/
noncomputable def coreSessionBindingGame (H : List Bool → List Bool → List Bool)
    (nizk : NIZKScheme) (adv : CoreBindingAdversary) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let crs ← nizk.setup n
  let out ← adv n (encPair encBits encBits (k, crs))
  return isCoreBindingBreak H nizk k crs out

/-- Propositional characterization of `isCoreBindingBreak`. -/
theorem isCoreBindingBreak_eq_true_iff (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (out : CoreBindingOutput) :
    isCoreBindingBreak H nizk k crs out = true ↔
      out.origNonce ≠ out.session.nonce ∧
      out.origPub.challengeDigest =
        coreDigest H k out.origDropId out.origPolicyVersion out.origEpoch out.origNonce ∧
      nizk.verify crs out.origPub out.transcript.proof = true ∧
      verifyCore H nizk k crs out.session out.now out.transcript = true := by
  simp only [isCoreBindingBreak, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]

/-- Evaluated distribution of `coreSessionBindingGame`. -/
theorem eval_coreSessionBindingGame (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (adv : CoreBindingAdversary) (n : ℕ) :
    ProbComp.eval (coreSessionBindingGame H nizk adv n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        (ProbComp.eval (nizk.setup n)).bind fun crs =>
          (ProbComp.eval (adv n (encPair encBits encBits (k, crs)))).bind fun out =>
            PMF.pure (isCoreBindingBreak H nizk k crs out) := by
  simp only [coreSessionBindingGame, pmf_norm]

/-- Deterministic hash-collision pair extracted from a `CoreBindingOutput`. -/
def coreBindingCollisionPair (out : CoreBindingOutput) : List Bool × List Bool :=
  (coreDigestInput out.transcript.dropId out.session.policyVersion out.session.epoch
      out.session.nonce,
   coreDigestInput out.origDropId out.origPolicyVersion out.origEpoch out.origNonce)

/-- Deterministic digest-binding witness extracted from a `CoreBindingOutput`. -/
def coreBindingDigestPair (out : CoreBindingOutput) : NIZKScheme.DigestBindingOutput :=
  ⟨out.transcript.proof, out.transcript.pub, out.origPub⟩

/-- Strict PPT hash collision finder built from a Core Session Binding adversary. -/
def coreBindingToCollisionFinder (nizk : NIZKScheme)
    (adv : CoreBindingAdversary) : CollisionFinder :=
  fun n k => do
    let crs ← nizk.setup n
    let out ← adv n (encPair encBits encBits (k, crs))
    return coreBindingCollisionPair out

/-- Strict PPT NIZK digest-binding breaker built from a Core Session Binding adversary. -/
noncomputable def coreBindingToDigestBreaker (adv : CoreBindingAdversary) :
    NIZKScheme.DigestBindingAdversary :=
  fun n crs => do
    let k ← BitString.sampleList n
    let out ← adv n (encPair encBits encBits (k, crs))
    return coreBindingDigestPair out

/-- Every Core Session Binding break yields either a hash collision of `H k` or a public-input
digest-binding break of `nizk` under `crs`. -/
theorem coreBindingBreak_implies_collision_or_digestBreak
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    {n : ℕ} {k crs : List Bool} {out : CoreBindingOutput}
    (h : isCoreBindingBreak H nizk k crs out = true) :
    isCollision H (fun _ _ => true) n k
        (coreBindingCollisionPair out).1 (coreBindingCollisionPair out).2 = true ∨
      nizk.isDigestBindingBreak crs (coreBindingDigestPair out) = true := by
  simp only [isCoreBindingBreak, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨hne, horigDig⟩, horigVer⟩, hcoreVer⟩ := h
  rw [verifyCore_eq_true_iff] at hcoreVer
  obtain ⟨_, _, hpubDig, hnizkVer⟩ := hcoreVer
  by_cases hdigEq : out.transcript.pub.challengeDigest = out.origPub.challengeDigest
  · left
    rw [isCollision_eq_true_iff]
    refine ⟨rfl, rfl, coreDigestInput_ne_of_nonce_ne hne.symm, ?_⟩
    have heq : coreDigest H k out.transcript.dropId out.session.policyVersion
        out.session.epoch out.session.nonce =
      coreDigest H k out.origDropId out.origPolicyVersion out.origEpoch out.origNonce := by
      rw [← hpubDig, hdigEq, horigDig]
    simpa only [coreBindingCollisionPair, coreDigest_eq] using heq
  · right
    rw [NIZKScheme.isDigestBindingBreak_eq_true_iff]
    exact ⟨hnizkVer, horigVer, hdigEq⟩

/-- **Quantitative Core Session Binding bound (Theorem 1)**: at every security parameter `n`,
`Pr[coreSessionBindingGame] ≤ Adv^CR_H + Adv^Bind_NIZK`. -/
theorem succProbability_coreSessionBindingGame_le
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (adv : CoreBindingAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (coreSessionBindingGame H nizk adv n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (coreBindingToCollisionFinder nizk adv) n)) +
      Game.succProbability (ProbComp.eval (nizk.digestBindingGame
        (coreBindingToDigestBreaker adv) n)) := by
  let joint : PMF ((List Bool × List Bool) × CoreBindingOutput) :=
    (ProbComp.eval (BitString.sampleList n)).bind fun k =>
      (ProbComp.eval (nizk.setup n)).bind fun crs =>
        (ProbComp.eval (adv n (encPair encBits encBits (k, crs)))).map fun out => ((k, crs), out)
  have hmain : ProbComp.eval (coreSessionBindingGame H nizk adv n) =
      joint.bind fun s => PMF.pure (isCoreBindingBreak H nizk s.1.1 s.1.2 s.2) := by
    simp only [joint, coreSessionBindingGame, pmf_norm]
  have hcol : ProbComp.eval (collisionGame H (fun _ _ => true)
        (coreBindingToCollisionFinder nizk adv) n) =
      joint.bind fun s => PMF.pure (isCollision H (fun _ _ => true) n s.1.1
        (coreBindingCollisionPair s.2).1 (coreBindingCollisionPair s.2).2) := by
    simp only [joint, collisionGame, coreBindingToCollisionFinder, pmf_norm]
  have hbind : ProbComp.eval (nizk.digestBindingGame (coreBindingToDigestBreaker adv) n) =
      joint.bind fun s => PMF.pure (nizk.isDigestBindingBreak s.1.2
        (coreBindingDigestPair s.2)) := by
    rw [NIZKScheme.eval_digestBindingGame]
    simp only [joint, coreBindingToDigestBreaker, pmf_norm]
    rw [PMF.bind_comm]
  rw [hmain, hcol, hbind]
  exact Game.succProbability_bind_pure_le_add joint fun s _ hs =>
    coreBindingBreak_implies_collision_or_digestBreak H nizk hs

/-- Shared uniform strict PPT wrapper for reductions that sample `crs ← nizk.setup n`, run `adv`
on `(k, crs)`, and post-process the adversary output by a polynomial-time function `post`. -/
private lemma isPPT_nizkReduction {α β : Type} {encα : α ↪ List Bool} {encβ : β ↪ List Bool}
    (nizk : NIZKScheme) {adv : ℕ → List Bool → ProbComp α} (hadv : IsPPT encα adv)
    {post : α → β} (hpost : ComputableInPolyTime post encα encβ) :
    IsPPT encβ (fun n k => do
      let crs ← nizk.setup n
      let out ← adv n (encPair encBits encBits (k, crs))
      return post out) := by
  have hsetup : IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => nizk.setup p.1) :=
    nizk.setup_ppt.preprocess (ComputableInPolyTime.fst _ _)
  have hrun : IsPPTOn (encPair (encPair encUnary encBits) encBits) encα
      (fun p : (ℕ × List Bool) × List Bool =>
        adv p.1.1 (encPair encBits encBits (p.1.2, p.2))) :=
    hadv.on.preprocess
      ((ComputableInPolyTime.fst _ _).fst'.prod
        ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _)).encoding_comp)
  have hpost' : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × α => post p.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encα) encβ :=
    hpost.comp (ComputableInPolyTime.snd _ _)
  exact (hsetup.bind_with (hrun.bind_with hpost'.isPPTOn)).isPPT

/-- `coreBindingToCollisionFinder` is uniformly strict PPT whenever `adv` is strict PPT. -/
theorem isPPT_coreBindingToCollisionFinder (nizk : NIZKScheme)
    {adv : CoreBindingAdversary} (hadv : IsPPT encCoreBindingOutput adv) :
    IsPPT (encPair encBits encBits) (coreBindingToCollisionFinder nizk adv) := by
  have hpost : ComputableInPolyTime coreBindingCollisionPair
      encCoreBindingOutput (encPair encBits encBits) :=
    ((computableInPolyTime_coreDigestInput (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)).prod
      (computableInPolyTime_coreDigestInput (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))).of_enc_eq fun _ => rfl
  exact isPPT_nizkReduction nizk hadv hpost

/-- `coreBindingToDigestBreaker` is uniformly strict PPT whenever `adv` is strict PPT. -/
theorem isPPT_coreBindingToDigestBreaker {adv : CoreBindingAdversary}
    (hadv : IsPPT encCoreBindingOutput adv) :
    IsPPT NIZKScheme.encDigestBindingOutput (coreBindingToDigestBreaker adv) := by
  have hsample : IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => BitString.sampleList p.1) :=
    isPPTOn_sampleList.preprocess (ComputableInPolyTime.fst _ _)
  have hrun : IsPPTOn (encPair (encPair encUnary encBits) encBits) encCoreBindingOutput
      (fun p : (ℕ × List Bool) × List Bool =>
        adv p.1.1 (encPair encBits encBits (p.2, p.1.2))) :=
    hadv.on.preprocess
      ((ComputableInPolyTime.fst _ _).fst'.prod
        ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _).snd').encoding_comp)
  have hout : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × CoreBindingOutput => p.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encCoreBindingOutput)
      encCoreBindingOutput :=
    ComputableInPolyTime.snd _ _
  have hpost : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × CoreBindingOutput =>
        coreBindingDigestPair p.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encCoreBindingOutput)
      NIZKScheme.encDigestBindingOutput :=
    (NIZKScheme.encDigestBindingOutput_mk_polyTime (by fun_prop) (by fun_prop)
      (by fun_prop)).of_enc_eq fun _ => rfl
  exact (hsample.bind_with (hrun.bind_with hpost.isPPTOn)).isPPT

/-- **Theorem 1 (Core Session Binding, Section 5.5)**:
if `H` is collision-resistant (`CollisionResistant H`) and `nizk` satisfies public-input digest
binding (`nizk.DigestBinding`), then every uniform strict PPT adversary has negligible success
probability in `coreSessionBindingGame`. -/
theorem theorem_core_session_binding
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme}
    (hCR : CollisionResistant H) (hBind : nizk.DigestBinding)
    (adv : CoreBindingAdversary) (hadv : IsPPT encCoreBindingOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (coreSessionBindingGame H nizk adv n))) :=
  negligible_of_le
    ((hCR.negligible _ (isPPT_coreBindingToCollisionFinder nizk hadv)).add
      (hBind.negligible _ (isPPT_coreBindingToDigestBreaker hadv)))
    (succProbability_coreSessionBindingGame_le H nizk adv)

/-! ### Theorem 2: Cross-Session Isolation -/

/-- Output of a Cross-Session Isolation adversary: two sessions `session₁, session₂` with distinct
nonces `session₁.nonce ≠ session₂.nonce`, timestamps `now₁, now₂`, and a single Core transcript
`transcript` accepted under both sessions (Section 5.6, Theorem 2). -/
@[ext]
structure CrossSessionOutput where
  /-- First session `S₁`. -/
  session₁ : SessionRecord
  /-- Second session `S₂`. -/
  session₂ : SessionRecord
  /-- Verification timestamp for `S₁`. -/
  now₁ : ℕ
  /-- Verification timestamp for `S₂`. -/
  now₂ : ℕ
  /-- Single transcript `τ₁` submitted to both `S₁` and `S₂`. -/
  transcript : CoreTranscript
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `CrossSessionOutput`. -/
def encCrossSessionOutput : CrossSessionOutput ↪ List Bool :=
  encOfEquiv
    { toFun o := ((o.session₁, o.session₂), (o.now₁, o.now₂, o.transcript))
      invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encSessionRecord encSessionRecord)
      (encPair encNat (encPair encNat encCoreTranscript)))

section CrossSessionOutputPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encCrossSessionOutput_fields_polyTime :
    ComputableInPolyTime
      (fun o : CrossSessionOutput => ((o.session₁, o.session₂), (o.now₁, o.now₂, o.transcript)))
      encCrossSessionOutput
      (encPair (encPair encSessionRecord encSessionRecord)
        (encPair encNat (encPair encNat encCoreTranscript))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `CrossSessionOutput.session₁` is polynomial-time. -/
@[fun_prop]
theorem encCrossSessionOutput_session₁_polyTime {f : γ → CrossSessionOutput}
    (hf : ComputableInPolyTime f encIn encCrossSessionOutput) :
    ComputableInPolyTime (fun a => (f a).session₁) encIn encSessionRecord :=
  encCrossSessionOutput_fields_polyTime.fst'.fst'.comp hf

/-- Reading `CrossSessionOutput.session₂` is polynomial-time. -/
@[fun_prop]
theorem encCrossSessionOutput_session₂_polyTime {f : γ → CrossSessionOutput}
    (hf : ComputableInPolyTime f encIn encCrossSessionOutput) :
    ComputableInPolyTime (fun a => (f a).session₂) encIn encSessionRecord :=
  encCrossSessionOutput_fields_polyTime.fst'.snd'.comp hf

/-- Reading `CrossSessionOutput.transcript` is polynomial-time. -/
@[fun_prop]
theorem encCrossSessionOutput_transcript_polyTime {f : γ → CrossSessionOutput}
    (hf : ComputableInPolyTime f encIn encCrossSessionOutput) :
    ComputableInPolyTime (fun a => (f a).transcript) encIn encCoreTranscript :=
  encCrossSessionOutput_fields_polyTime.snd'.snd'.snd'.comp hf

/-- Constructing a `CrossSessionOutput` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encCrossSessionOutput_mk_polyTime
    {s₁ s₂ : γ → SessionRecord} {n₁ n₂ : γ → ℕ} {tr : γ → CoreTranscript}
    (hs₁ : ComputableInPolyTime s₁ encIn encSessionRecord)
    (hs₂ : ComputableInPolyTime s₂ encIn encSessionRecord)
    (hn₁ : ComputableInPolyTime n₁ encIn encNat)
    (hn₂ : ComputableInPolyTime n₂ encIn encNat)
    (htr : ComputableInPolyTime tr encIn encCoreTranscript) :
    ComputableInPolyTime (fun a => CrossSessionOutput.mk (s₁ a) (s₂ a) (n₁ a) (n₂ a) (tr a))
      encIn encCrossSessionOutput :=
  ComputableInPolyTime.of_enc_eq ((hs₁.prod hs₂).prod (hn₁.prod (hn₂.prod htr))) fun _ => rfl

end CrossSessionOutputPolyTime

/-- Adversary attacking Cross-Session Isolation (Theorem 2). -/
abbrev CrossSessionAdversary := ℕ → List Bool → ProbComp CrossSessionOutput

/-- Check whether `out` breaks Cross-Session Isolation: `session₁` and `session₂` have distinct
nonces yet `out.transcript` is accepted by `verifyCore` under both sessions. -/
def isCrossSessionBreak (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (out : CrossSessionOutput) : Bool :=
  (out.session₁.nonce != out.session₂.nonce) &&
    verifyCore H nizk k crs out.session₁ out.now₁ out.transcript &&
    verifyCore H nizk k crs out.session₂ out.now₂ out.transcript

/-- Cross-Session Isolation experiment (Theorem 2). -/
noncomputable def crossSessionIsolationGame (H : List Bool → List Bool → List Bool)
    (nizk : NIZKScheme) (adv : CrossSessionAdversary) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let crs ← nizk.setup n
  let out ← adv n (encPair encBits encBits (k, crs))
  return isCrossSessionBreak H nizk k crs out

/-- Propositional characterization of `isCrossSessionBreak`. -/
theorem isCrossSessionBreak_eq_true_iff (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (out : CrossSessionOutput) :
    isCrossSessionBreak H nizk k crs out = true ↔
      out.session₁.nonce ≠ out.session₂.nonce ∧
      verifyCore H nizk k crs out.session₁ out.now₁ out.transcript = true ∧
      verifyCore H nizk k crs out.session₂ out.now₂ out.transcript = true := by
  simp only [isCrossSessionBreak, Bool.and_eq_true, bne_iff_ne, and_assoc]

/-- Evaluated distribution of `crossSessionIsolationGame`. -/
theorem eval_crossSessionIsolationGame (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (adv : CrossSessionAdversary) (n : ℕ) :
    ProbComp.eval (crossSessionIsolationGame H nizk adv n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        (ProbComp.eval (nizk.setup n)).bind fun crs =>
          (ProbComp.eval (adv n (encPair encBits encBits (k, crs)))).bind fun out =>
            PMF.pure (isCrossSessionBreak H nizk k crs out) := by
  simp only [crossSessionIsolationGame, pmf_norm]

/-- Deterministic hash-collision pair extracted from a `CrossSessionOutput`. -/
def crossSessionCollisionPair (out : CrossSessionOutput) : List Bool × List Bool :=
  (coreDigestInput out.transcript.dropId out.session₁.policyVersion out.session₁.epoch
      out.session₁.nonce,
   coreDigestInput out.transcript.dropId out.session₂.policyVersion out.session₂.epoch
      out.session₂.nonce)

/-- Zero-loss strict PPT hash collision finder built from a Cross-Session Isolation adversary. -/
def crossSessionToCollisionFinder (nizk : NIZKScheme)
    (adv : CrossSessionAdversary) : CollisionFinder :=
  fun n k => do
    let crs ← nizk.setup n
    let out ← adv n (encPair encBits encBits (k, crs))
    return crossSessionCollisionPair out

/-- Every Cross-Session Isolation break directly yields a collision of `H k`. -/
theorem isCollision_of_crossSessionBreak (H : List Bool → List Bool → List Bool)
    (nizk : NIZKScheme) {n : ℕ} {k crs : List Bool} {out : CrossSessionOutput}
    (h : isCrossSessionBreak H nizk k crs out = true) :
    isCollision H (fun _ _ => true) n k
      (crossSessionCollisionPair out).1 (crossSessionCollisionPair out).2 = true := by
  simp only [isCrossSessionBreak, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hne, hv₁⟩, hv₂⟩ := h
  rw [verifyCore_eq_true_iff] at hv₁ hv₂
  rw [isCollision_eq_true_iff]
  refine ⟨rfl, rfl, coreDigestInput_ne_of_nonce_ne hne, ?_⟩
  have heq : coreDigest H k out.transcript.dropId out.session₁.policyVersion
      out.session₁.epoch out.session₁.nonce =
    coreDigest H k out.transcript.dropId out.session₂.policyVersion
      out.session₂.epoch out.session₂.nonce :=
    hv₁.2.2.1.symm.trans hv₂.2.2.1
  simpa only [crossSessionCollisionPair, coreDigest_eq] using heq

/-- **Zero-loss quantitative Cross-Session Isolation bound (Theorem 2)**: at every security
parameter `n`, `Pr[crossSessionIsolationGame] ≤ Adv^CR_H`. -/
theorem succProbability_crossSessionIsolationGame_le
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (adv : CrossSessionAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (crossSessionIsolationGame H nizk adv n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (crossSessionToCollisionFinder nizk adv) n)) := by
  apply Game.succProbability_mono
  simp only [pmf_norm, crossSessionIsolationGame, collisionGame, crossSessionToCollisionFinder]
  apply Probability.PMF.bind_apply_mono_on_support
  intro k _
  apply Probability.PMF.bind_apply_mono_on_support
  intro crs _
  apply Probability.PMF.bind_apply_mono_on_support
  intro out _
  cases h : isCrossSessionBreak H nizk k crs out
  · simp
  · exact (isCollision_of_crossSessionBreak H nizk h).symm ▸ le_rfl

/-- `crossSessionToCollisionFinder` is uniformly strict PPT whenever `adv` is strict PPT. -/
theorem isPPT_crossSessionToCollisionFinder (nizk : NIZKScheme)
    {adv : CrossSessionAdversary} (hadv : IsPPT encCrossSessionOutput adv) :
    IsPPT (encPair encBits encBits) (crossSessionToCollisionFinder nizk adv) := by
  have hpost : ComputableInPolyTime crossSessionCollisionPair
      encCrossSessionOutput (encPair encBits encBits) :=
    ((computableInPolyTime_coreDigestInput (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)).prod
      (computableInPolyTime_coreDigestInput (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))).of_enc_eq fun _ => rfl
  exact isPPT_nizkReduction nizk hadv hpost

/-- **Theorem 2 (Cross-Session Isolation, Section 5.6)**:
under collision resistance of `H` (and LP injectivity), no uniform strict PPT adversary can produce
a transcript accepted by `verifyCore` under two sessions with distinct nonces `N₁ ≠ N₂` except with
negligible probability. -/
theorem theorem_cross_session_isolation
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme}
    (hCR : CollisionResistant H)
    (adv : CrossSessionAdversary) (hadv : IsPPT encCrossSessionOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (crossSessionIsolationGame H nizk adv n))) :=
  negligible_of_le
    (hCR.negligible _ (isPPT_crossSessionToCollisionFinder nizk hadv))
    (succProbability_crossSessionIsolationGame_le H nizk adv)

/-! ### Theorem 3: Transcript-Level Authorization (A4b) -/

/-- Output of a Transcript-Level Authorization adversary: a session `session` whose commitment
commits to `session.resultSet`, timestamp `now`, and a Full SBPP transcript `transcript` for a
drop `transcript.dropId ∉ session.resultSet` (Section 5.7, Theorem 3). -/
@[ext]
structure TranscriptAuthOutput where
  /-- Target session `S` with committed candidate set `R_S`. -/
  session : SessionRecord
  /-- Verification timestamp. -/
  now : ℕ
  /-- Submitted Full SBPP transcript `τ = (π, pub, D, mp)`. -/
  transcript : FullTranscript
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `TranscriptAuthOutput`. -/
def encTranscriptAuthOutput : TranscriptAuthOutput ↪ List Bool :=
  encOfEquiv
    { toFun o := (o.session, (o.now, o.transcript))
      invFun p := ⟨p.1, p.2.1, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair encSessionRecord (encPair encNat encFullTranscript))

section TranscriptAuthOutputPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encTranscriptAuthOutput_fields_polyTime :
    ComputableInPolyTime
      (fun o : TranscriptAuthOutput => (o.session, (o.now, o.transcript)))
      encTranscriptAuthOutput
      (encPair encSessionRecord (encPair encNat encFullTranscript)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `TranscriptAuthOutput.session` is polynomial-time. -/
@[fun_prop]
theorem encTranscriptAuthOutput_session_polyTime {f : γ → TranscriptAuthOutput}
    (hf : ComputableInPolyTime f encIn encTranscriptAuthOutput) :
    ComputableInPolyTime (fun a => (f a).session) encIn encSessionRecord :=
  encTranscriptAuthOutput_fields_polyTime.fst'.comp hf

/-- Reading `TranscriptAuthOutput.transcript` is polynomial-time. -/
@[fun_prop]
theorem encTranscriptAuthOutput_transcript_polyTime {f : γ → TranscriptAuthOutput}
    (hf : ComputableInPolyTime f encIn encTranscriptAuthOutput) :
    ComputableInPolyTime (fun a => (f a).transcript) encIn encFullTranscript :=
  encTranscriptAuthOutput_fields_polyTime.snd'.snd'.comp hf

end TranscriptAuthOutputPolyTime

/-- Adversary attacking Transcript-Level Authorization (Theorem 3). -/
abbrev TranscriptAuthAdversary := ℕ → List Bool → ProbComp TranscriptAuthOutput

/-- Check whether `out` breaks Transcript-Level Authorization (A4b): `out.session.commitment`
commits to `out.session.resultSet`, `out.transcript.dropId ∉ out.session.resultSet`, yet
`verifyFull` accepts `out.transcript`. -/
def isTranscriptAuthBreak (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (k crs : List Bool) (out : TranscriptAuthOutput) : Bool :=
  (out.session.commitment == M.commit k out.session.resultSet) &&
    !out.session.resultSet.contains out.transcript.dropId &&
    verifyFull H nizk M k crs out.session out.now out.transcript

/-- Transcript-Level Authorization experiment (Theorem 3). -/
noncomputable def transcriptAuthGame (H : List Bool → List Bool → List Bool)
    (nizk : NIZKScheme) (M : MerkleAuthScheme) (adv : TranscriptAuthAdversary)
    (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let crs ← nizk.setup n
  let out ← adv n (encPair encBits encBits (k, crs))
  return isTranscriptAuthBreak H nizk M k crs out

/-- Deterministic Merkle target-binding witness extracted from a `TranscriptAuthOutput`. -/
def transcriptAuthMerkleOutput (out : TranscriptAuthOutput) :
    MerkleAuthScheme.TargetBindingOutput :=
  ⟨out.session.resultSet, out.transcript.dropId, out.transcript.merkleWitness⟩

/-- Zero-loss strict PPT Merkle target-binding breaker built from a Transcript-Level Authorization
adversary. -/
def transcriptAuthToMerkleBreaker (nizk : NIZKScheme)
    (adv : TranscriptAuthAdversary) : MerkleAuthScheme.TargetBindingAdversary :=
  fun n k => do
    let crs ← nizk.setup n
    let out ← adv n (encPair encBits encBits (k, crs))
    return transcriptAuthMerkleOutput out

/-- Every Transcript-Level Authorization break yields a Merkle target-binding break. -/
theorem isTargetBindingBreak_of_transcriptAuthBreak
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    {k crs : List Bool} {out : TranscriptAuthOutput}
    (h : isTranscriptAuthBreak H nizk M k crs out = true) :
    M.isTargetBindingBreak k (transcriptAuthMerkleOutput out) = true := by
  simp only [isTranscriptAuthBreak, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at h
  obtain ⟨⟨hcomm, hnotmem⟩, hfull⟩ := h
  rw [verifyFull_eq_true_iff] at hfull
  rw [MerkleAuthScheme.isTargetBindingBreak_eq_true_iff]
  refine ⟨hnotmem, ?_⟩
  simpa only [transcriptAuthMerkleOutput, ← hcomm] using hfull.2.2.2.2

/-- **Zero-loss quantitative Transcript-Level Authorization bound (Theorem 3)**: at every security
parameter `n`, `Pr[transcriptAuthGame] ≤ Adv^Merkle_target-bind`. -/
theorem succProbability_transcriptAuthGame_le
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (adv : TranscriptAuthAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (transcriptAuthGame H nizk M adv n)) ≤
      Game.succProbability (ProbComp.eval (M.targetBindingGame
        (transcriptAuthToMerkleBreaker nizk adv) n)) := by
  apply Game.succProbability_mono
  rw [MerkleAuthScheme.eval_targetBindingGame]
  simp only [pmf_norm, transcriptAuthGame, transcriptAuthToMerkleBreaker]
  apply Probability.PMF.bind_apply_mono_on_support
  intro k _
  apply Probability.PMF.bind_apply_mono_on_support
  intro crs _
  apply Probability.PMF.bind_apply_mono_on_support
  intro out _
  cases h : isTranscriptAuthBreak H nizk M k crs out
  · simp
  · exact (isTargetBindingBreak_of_transcriptAuthBreak H nizk M h).symm ▸ le_rfl

/-- `transcriptAuthToMerkleBreaker` is uniformly strict PPT whenever `adv` is strict PPT. -/
theorem isPPT_transcriptAuthToMerkleBreaker (nizk : NIZKScheme)
    {adv : TranscriptAuthAdversary} (hadv : IsPPT encTranscriptAuthOutput adv) :
    IsPPT MerkleAuthScheme.encTargetBindingOutput (transcriptAuthToMerkleBreaker nizk adv) := by
  have hpost : ComputableInPolyTime transcriptAuthMerkleOutput
      encTranscriptAuthOutput MerkleAuthScheme.encTargetBindingOutput :=
    (MerkleAuthScheme.encTargetBindingOutput_mk_polyTime (by fun_prop) (by fun_prop)
      (by fun_prop)).of_enc_eq fun _ => rfl
  exact isPPT_nizkReduction nizk hadv hpost

/-- **Theorem 3 (Transcript-Level Authorization (A4b),
Section 5.7)**: assuming Merkle target-binding security (`M.TargetBinding`), no uniform strict PPT
adversary can cause `verifyFull` to accept a transcript for `D ∉ R_S` except with negligible
probability. -/
theorem theorem_transcript_level_authorization
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    (hTB : M.TargetBinding)
    (adv : TranscriptAuthAdversary) (hadv : IsPPT encTranscriptAuthOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (transcriptAuthGame H nizk M adv n))) :=
  negligible_of_le
    (hTB.negligible _ (isPPT_transcriptAuthToMerkleBreaker nizk hadv))
    (succProbability_transcriptAuthGame_le H nizk M adv)

/-- **Hash-family instantiation of Theorem 3**: when Full SBPP is instantiated with
`sbppMerkleScheme H` over a collision-resistant `HashFamily H`, Transcript-Level Authorization
follows directly from hash collision resistance alone. -/
theorem theorem_transcript_level_authorization_of_hashFamily
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme}
    (hH : HashFamily H)
    (adv : TranscriptAuthAdversary) (hadv : IsPPT encTranscriptAuthOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval
        (transcriptAuthGame H nizk (sbppMerkleScheme H hH.polyTime hH.length_eq) adv n))) :=
  theorem_transcript_level_authorization (sbppMerkleScheme_targetBinding_of_hashFamily hH) adv hadv

end Papers.arxiv_2604_03902
