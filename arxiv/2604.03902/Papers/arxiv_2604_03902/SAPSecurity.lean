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

public import Papers.arxiv_2604_03902.SAPGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# End-to-End SAP Security: Definition 5 and Theorems 4–7

This module formalizes the winning conditions of the **SAP Security Game**
(`\label{def:sap-game}`, Section 5.8) and proves the four end-to-end adaptive security theorems
of Yoshiyuki Ootani, *Search-Bound Proximity Proofs: Binding Encrypted Geographic Search to
Zero-Knowledge Verification* (`arXiv:2604.03902`):

* **Theorem 5** (Appendix A, `Win₁` Reduction): session rebinding reduces with zero polynomial
  loss to `CollisionResistant H` and `NIZKScheme.DigestBinding`.
* **Theorem 6** (Appendix A, `Win₂` Reduction): unauthorized drop acceptance reduces with zero
  loss to `MerkleAuthScheme.TargetBinding`.
* **Theorem 7** (Appendix A, `Win₃` Reduction): offline audit re-association reduces with zero
  loss to `WordSignatureScheme.EUFCMA`, `CollisionResistant H`, `NIZKScheme.DigestBinding`, and
  `MerkleAuthScheme.TargetBinding`.
* **Theorem 4** (`\label{thm:sap}`, Section 5.8, SAP Security of Full SBPP): exact four-term
  union bound
  `Pr[Win₁ ∨ Win₂ ∨ Win₃] ≤ Adv^CR_H + Adv^Bind_NIZK + Adv^Merkle_M + Adv^EUF-CMA_Sig`
  and asymptotic negligibility, together with the concrete instantiation corollary for
  `sbppMerkleScheme` discharging Merkle target-binding from `HashFamily H`.

## Main definitions

* `Papers.arxiv_2604_03902.sapRunClosed`: full closed SAP game execution sampling
  `(k, crs, (pk, sk))` and running the four-oracle adversary.
* `Papers.arxiv_2604_03902.isWin1`, `isWin2`, `isWin3`, `isSAPWin`: winning predicates for
  Definition 5 (`def:sap-game`).
* `Papers.arxiv_2604_03902.sapWin1Game`, `sapWin2Game`, `sapWin3Game`, `sapGame`: individual
  and composite Boolean security experiments.
* `Papers.arxiv_2604_03902.sapToCollisionFinder`, `sapToDigestBreaker`,
  `sapToMerkleBreaker`, `sapToSigForger`: explicit uniform strict PPT / oracle-PPT reductions.

## Main results

* `Papers.arxiv_2604_03902.succProbability_sapWin1Game_le`, `theorem_win1_reduction`:
  Theorem 5 (`Win₁` Reduction).
* `Papers.arxiv_2604_03902.succProbability_sapWin2Game_le`, `theorem_win2_reduction`:
  Theorem 6 (`Win₂` Reduction).
* `Papers.arxiv_2604_03902.succProbability_sapWin3Game_le`, `theorem_win3_reduction`:
  Theorem 7 (`Win₃` Reduction).
* `Papers.arxiv_2604_03902.succProbability_sapGame_le`, `theorem_sap_security`,
  `theorem_sap_security_of_hashFamily`: Theorem 4 (`thm:sap`) exact four-term union bound and
  negligible advantage for Full SBPP.
-/

public section

namespace Papers.arxiv_2604_03902

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### SAP Game Execution and Definition 5 Winning Predicates -/

/-- Execute the closed SAP Security Game (Definition 5): sample hash key `k ← {0,1}^n`,
`crs ← nizk.setup n`, `(pk, sk) ← Sig.keyGen n`, and run `adv` against all four server oracles
(`O_Issue`, `O_Search`, `O_Prove`, `O_Verify`). -/
noncomputable def sapRunClosed
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp ((List Bool × List Bool × List Bool) × (SAPOutput × SAPState)) := do
  let k ← BitString.sampleList n
  let crs ← nizk.setup n
  let keys ← Sig.keyGen n
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (sapClosedHandler H nizk M Sig Q n k crs keys.2))
    (adv n (encodeSAPPublicParams k crs keys.1))).run SAPState.empty
  return ((k, crs, keys.1), res)

/-- **Win₁ (Session rebinding, Definition 5)**: `out.onlineTranscript` is accepted by
`verifyFull` under an active unconsumed searched session `s` (`s.sessionId = targetSessionId`),
while `out.onlineTranscript.proof` was honestly generated in `st.proofLog` under a distinct
session nonce `e.nonce ≠ s.nonce`. -/
def isWin1 (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (k crs : List Bool) (out : SAPOutput) (st : SAPState) : Bool :=
  !st.consumedIds.contains out.targetSessionId &&
  match st.searched.find? (fun s => s.sessionId == out.targetSessionId) with
  | none => false
  | some s =>
    verifyFull H nizk M k crs s out.targetTime out.onlineTranscript &&
    st.proofLog.any (fun e => e.proof == out.onlineTranscript.proof && e.nonce != s.nonce)

/-- **Win₂ (Unauthorized drop, Definition 5)**: `out.onlineTranscript` is accepted by `verifyFull`
under an active unconsumed searched session `s`, yet `out.onlineTranscript.dropId ∉ s.resultSet`. -/
def isWin2 (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (k crs : List Bool) (out : SAPOutput) (st : SAPState) : Bool :=
  !st.consumedIds.contains out.targetSessionId &&
  match st.searched.find? (fun s => s.sessionId == out.targetSessionId) with
  | none => false
  | some s =>
    verifyFull H nizk M k crs s out.targetTime out.onlineTranscript &&
    !s.resultSet.contains out.onlineTranscript.dropId

/-- **Win₃ (Audit re-association, Definition 5 and Appendix A Theorem 7)**:
`verifyAudit` accepts `out.auditTranscript`, yet either (i) its receipt payload was never signed
by `O_Search` (receipt forgery), (ii) its proof `π` was honestly generated under a different
authorization context (`e.nonce ≠ receipt.nonce` or `e.commitment ≠ receipt.commitment`), or
(iii) its drop `D` does not belong to the honest result set committed in the signed receipt. -/
def isWin3 (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (k crs pk : List Bool) (out : SAPOutput) (st : SAPState) : Bool :=
  verifyAudit H nizk M Sig k crs pk out.auditTranscript &&
  (!st.signedReceipts.contains out.auditTranscript.receipt.payload ||
    st.proofLog.any (fun e =>
      e.proof == out.auditTranscript.proof &&
      (e.nonce != out.auditTranscript.receipt.nonce ||
       e.commitment != out.auditTranscript.receipt.commitment)) ||
    st.searched.any (fun s =>
      s.receiptMsg == out.auditTranscript.receipt.payload &&
      !s.resultSet.contains out.auditTranscript.dropId))

/-- Composite SAP Security Game winning predicate `Win₁ ∨ Win₂ ∨ Win₃` (Definition 5). -/
def isSAPWin (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (k crs pk : List Bool) (out : SAPOutput) (st : SAPState) : Bool :=
  isWin1 H nizk M k crs out st || isWin2 H nizk M k crs out st ||
    isWin3 H nizk M Sig k crs pk out st

/-- Boolean experiment for `Win₁` (Theorem 5). -/
noncomputable def sapWin1Game
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp Bool := do
  let s ← sapRunClosed H nizk M Sig Q adv n
  return isWin1 H nizk M s.1.1 s.1.2.1 s.2.1 s.2.2

/-- Boolean experiment for `Win₂` (Theorem 6). -/
noncomputable def sapWin2Game
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp Bool := do
  let s ← sapRunClosed H nizk M Sig Q adv n
  return isWin2 H nizk M s.1.1 s.1.2.1 s.2.1 s.2.2

/-- Boolean experiment for `Win₃` (Theorem 7). -/
noncomputable def sapWin3Game
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp Bool := do
  let s ← sapRunClosed H nizk M Sig Q adv n
  return isWin3 H nizk M Sig s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2

/-- Composite SAP Security Game experiment (`Win₁ ∨ Win₂ ∨ Win₃`, Theorem 4). -/
noncomputable def sapGame
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp Bool := do
  let s ← sapRunClosed H nizk M Sig Q adv n
  return isSAPWin H nizk M Sig s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2

/-- Evaluated distribution of `sapRunClosed`. -/
theorem eval_sapRunClosed
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp.eval (sapRunClosed H nizk M Sig Q adv n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        (ProbComp.eval (nizk.setup n)).bind fun crs =>
          (ProbComp.eval (Sig.keyGen n)).bind fun keys =>
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (sapClosedHandler H nizk M Sig Q n k crs keys.2))
              (adv n (encodeSAPPublicParams k crs keys.1))).run SAPState.empty)).bind fun res =>
              PMF.pure ((k, crs, keys.1), res) := by
  simp only [sapRunClosed, pmf_norm]

/-- Evaluated distribution of `sapWin3Game`. -/
theorem eval_sapWin3Game
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp.eval (sapWin3Game H nizk M Sig Q adv n) =
      (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
        PMF.pure (isWin3 H nizk M Sig s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2) := by
  simp only [sapWin3Game, pmf_norm]

/-- Evaluated distribution of `sapGame`. -/
theorem eval_sapGame
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp.eval (sapGame H nizk M Sig Q adv n) =
      (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
        PMF.pure (isSAPWin H nizk M Sig s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2) := by
  simp only [sapGame, pmf_norm]

/-- An accepted offline audit transcript whose receipt was never signed by `O_Search` satisfies
`isWin3`. -/
theorem isWin3_of_forged_receipt
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} {k crs pk : List Bool} {out : SAPOutput} {st : SAPState}
    (haud : verifyAudit H nizk M Sig k crs pk out.auditTranscript = true)
    (hforged : st.signedReceipts.contains out.auditTranscript.receipt.payload = false) :
    isWin3 H nizk M Sig k crs pk out st = true := by
  simp only [isWin3, haud, hforged, Bool.not_false, Bool.true_or, Bool.and_self]

/-- Any `Win₃` break implies the composite `isSAPWin` event. -/
theorem isSAPWin_of_win3
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} {k crs pk : List Bool} {out : SAPOutput} {st : SAPState}
    (h : isWin3 H nizk M Sig k crs pk out st = true) :
    isSAPWin H nizk M Sig k crs pk out st = true := by
  simp only [isSAPWin, h, Bool.or_true]

/-! ### Deterministic Polynomial-Time Break Extractors -/

private def entryDigestInput (e : ProofLogEntry) : List Bool :=
  fullDigestInput e.dropId e.policyVersion e.epoch e.nonce (encodeCommitment e.commitment)

private def win1TargetInput (s : SessionRecord) (out : SAPOutput) : List Bool :=
  fullDigestInput out.onlineTranscript.dropId s.policyVersion s.epoch s.nonce
    (encodeCommitment s.commitment)

private def win3TargetInput (out : SAPOutput) : List Bool :=
  fullDigestInput out.auditTranscript.dropId out.auditTranscript.receipt.policyVersion
    out.auditTranscript.receipt.epoch out.auditTranscript.receipt.nonce
    (encodeCommitment out.auditTranscript.receipt.commitment)

/-- Deterministic polynomial-time collision extractor unifying `Win₁` and `Win₃` digest
collisions. -/
def extractSAPCollision (H : List Bool → List Bool → List Bool) (k : List Bool)
    (out : SAPOutput) (st : SAPState) : List Bool × List Bool :=
  let sOpt := st.searched.find? (fun s => s.sessionId == out.targetSessionId)
  let s := sOpt.getD default
  let x1Target := win1TargetInput s out
  let e1Opt := st.proofLog.find? (fun e =>
    e.proof == out.onlineTranscript.proof && e.nonce != s.nonce &&
    (H k (entryDigestInput e) == H k x1Target))
  let x3Target := win3TargetInput out
  let e3Opt := st.proofLog.find? (fun e =>
    e.proof == out.auditTranscript.proof &&
    (e.nonce != out.auditTranscript.receipt.nonce ||
     e.commitment != out.auditTranscript.receipt.commitment) &&
    (H k (entryDigestInput e) == H k x3Target))
  if sOpt.isSome && e1Opt.isSome then
    (entryDigestInput (e1Opt.getD default), x1Target)
  else if e3Opt.isSome then
    (entryDigestInput (e3Opt.getD default), x3Target)
  else
    ([], [])

/-- Deterministic polynomial-time NIZK digest-binding break extractor unifying `Win₁` and
`Win₃`. -/
def extractSAPDigestBreak (nizk : NIZKScheme) (crs : List Bool)
    (out : SAPOutput) (st : SAPState) : NIZKScheme.DigestBindingOutput :=
  let e1Opt := st.proofLog.find? (fun e =>
    e.proof == out.onlineTranscript.proof &&
    e.pub.challengeDigest != out.onlineTranscript.pub.challengeDigest)
  let e3Opt := st.proofLog.find? (fun e =>
    e.proof == out.auditTranscript.proof &&
    e.pub.challengeDigest != out.auditTranscript.pub.challengeDigest)
  if nizk.verify crs out.onlineTranscript.pub out.onlineTranscript.proof && e1Opt.isSome then
    ⟨out.onlineTranscript.proof, (e1Opt.getD default).pub, out.onlineTranscript.pub⟩
  else if nizk.verify crs out.auditTranscript.pub out.auditTranscript.proof && e3Opt.isSome then
    ⟨out.auditTranscript.proof, (e3Opt.getD default).pub, out.auditTranscript.pub⟩
  else
    default

/-- Deterministic polynomial-time Merkle target-binding break extractor unifying `Win₂` and
`Win₃`. -/
def extractSAPMerkleBreak (M : MerkleAuthScheme) (k : List Bool)
    (out : SAPOutput) (st : SAPState) : MerkleAuthScheme.TargetBindingOutput :=
  let s2Opt := st.searched.find? (fun s => s.sessionId == out.targetSessionId)
  let s2 := s2Opt.getD default
  let s3Opt := st.searched.find? (fun s =>
    s.receiptMsg == out.auditTranscript.receipt.payload &&
    !s.resultSet.contains out.auditTranscript.dropId)
  if s2Opt.isSome &&
      M.verify k (M.commit k s2.resultSet) out.onlineTranscript.dropId
        out.onlineTranscript.merkleWitness &&
      !s2.resultSet.contains out.onlineTranscript.dropId then
    ⟨s2.resultSet, out.onlineTranscript.dropId, out.onlineTranscript.merkleWitness⟩
  else if s3Opt.isSome then
    ⟨(s3Opt.getD default).resultSet, out.auditTranscript.dropId, out.auditTranscript.merkleWitness⟩
  else
    default

/-- Event predicate: `out.auditTranscript.receipt` is an existential signature forgery not signed
by `O_Search`. -/
def isSAPSigForgery (Sig : WordSignatureScheme) (pk : List Bool)
    (out : SAPOutput) (st : SAPState) : Bool :=
  !st.signedReceipts.contains out.auditTranscript.receipt.payload &&
    Sig.verify pk out.auditTranscript.receipt.payload out.auditTranscript.receipt.signature

/-! ### Polynomial-Time Certificates for the Three Extractors -/

private theorem computableInPolyTime_listContains {γ : Type} {encIn : γ ↪ List Bool}
    {list : γ → List (List Bool)} {x : γ → List Bool}
    (hlist : ComputableInPolyTime list encIn (encList encBits))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => (list a).contains (x a)) encIn encBool :=
  (ComputableInPolyTime.anyWithInput (test := fun a y => y == x a) hlist
    ((ComputableInPolyTime.beq (encB := encBits)
      (ComputableInPolyTime.snd _ _) (hx.comp (ComputableInPolyTime.fst _ _))).of_enc_eq
      fun _ => rfl)).of_enc_eq fun a => by
    congr 1
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.any_eq_true]
    simp only [beq_iff_eq]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩

private theorem computableInPolyTime_entryDigestInput {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ProofLogEntry} (hf : ComputableInPolyTime f encIn encProofLogEntry) :
    ComputableInPolyTime (fun a => entryDigestInput (f a)) encIn encBits :=
  computableInPolyTime_fullDigestInput
    (encProofLogEntry_dropId_polyTime hf)
    (encProofLogEntry_policyVersion_polyTime hf)
    (encProofLogEntry_epoch_polyTime hf)
    (encProofLogEntry_nonce_polyTime hf)
    (computableInPolyTime_encodeCommitment (encProofLogEntry_commitment_polyTime hf))

private theorem computableInPolyTime_win1TargetInput {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SessionRecord} {out : γ → SAPOutput}
    (hs : ComputableInPolyTime s encIn encSessionRecord)
    (hout : ComputableInPolyTime out encIn encSAPOutput) :
    ComputableInPolyTime (fun a => win1TargetInput (s a) (out a)) encIn encBits :=
  computableInPolyTime_fullDigestInput
    (encFullTranscript_dropId_polyTime (encSAPOutput_onlineTranscript_polyTime hout))
    (encSessionRecord_policyVersion_polyTime hs)
    (encSessionRecord_epoch_polyTime hs)
    (encSessionRecord_nonce_polyTime hs)
    (computableInPolyTime_encodeCommitment (encSessionRecord_commitment_polyTime hs))

private theorem computableInPolyTime_win3TargetInput {γ : Type} {encIn : γ ↪ List Bool}
    {out : γ → SAPOutput} (hout : ComputableInPolyTime out encIn encSAPOutput) :
    ComputableInPolyTime (fun a => win3TargetInput (out a)) encIn encBits := by
  have haud := encSAPOutput_auditTranscript_polyTime hout
  have hrec := encAuditTranscript_receipt_polyTime haud
  exact computableInPolyTime_fullDigestInput
    (encAuditTranscript_dropId_polyTime haud)
    (encSignedReceipt_policyVersion_polyTime hrec)
    (encSignedReceipt_epoch_polyTime hrec)
    (encSignedReceipt_nonce_polyTime hrec)
    (computableInPolyTime_encodeCommitment (encSignedReceipt_commitment_polyTime hrec))

private theorem computableInPolyTime_extractSAPCollision {γ : Type} {encIn : γ ↪ List Bool}
    {H : List Bool → List Bool → List Bool}
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k : γ → List Bool} {out : γ → SAPOutput} {st : γ → SAPState}
    (hk : ComputableInPolyTime k encIn encBits)
    (hout : ComputableInPolyTime out encIn encSAPOutput)
    (hst : ComputableInPolyTime st encIn encSAPState) :
    ComputableInPolyTime (fun a => extractSAPCollision H (k a) (out a) (st a))
      encIn (encPair encBits encBits) := by
  have hsea := encSAPState_searched_polyTime hst
  have hlog := encSAPState_proofLog_polyTime hst
  have htid := encSAPOutput_targetSessionId_polyTime hout
  have hsOpt := ComputableInPolyTime.findWithInput
    (test := fun a s => s.sessionId == (out a).targetSessionId) hsea
    ((ComputableInPolyTime.beq (encB := encBits)
      (encSessionRecord_sessionId_polyTime (ComputableInPolyTime.snd _ _))
      (htid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)
  have hsIs := ComputableInPolyTime.optionIsSome hsOpt
  have hs := ComputableInPolyTime.optionGetDWithInput hsOpt (.const default)
  have hx1 := computableInPolyTime_win1TargetInput hs hout
  have hx3 := computableInPolyTime_win3TargetInput hout
  have hfst := ComputableInPolyTime.fst encIn encProofLogEntry
  have hsnd := ComputableInPolyTime.snd encIn encProofLogEntry
  have hH_e := hH_poly.comp ((hk.comp hfst).prod (computableInPolyTime_entryDigestInput hsnd))
  have hH_x1 := hH_poly.comp ((hk.comp hfst).prod (hx1.comp hfst))
  have hH_x3 := hH_poly.comp ((hk.comp hfst).prod (hx3.comp hfst))
  have honProof := encFullTranscript_proof_polyTime (encSAPOutput_onlineTranscript_polyTime hout)
  have haud := encSAPOutput_auditTranscript_polyTime hout
  have haudProof := encAuditTranscript_proof_polyTime haud
  have hrec := encAuditTranscript_receipt_polyTime haud
  have he1Opt := ComputableInPolyTime.findWithInput
    (test := fun a e =>
      e.proof == (out a).onlineTranscript.proof &&
      e.nonce != (((st a).searched.find? (fun s => s.sessionId == (out a).targetSessionId)).getD
        default).nonce &&
      (H (k a) (entryDigestInput e) ==
        H (k a) (win1TargetInput
          (((st a).searched.find? (fun s => s.sessionId == (out a).targetSessionId)).getD default)
          (out a)))) hlog
    ((((ComputableInPolyTime.beq (encB := encBits)
        (encProofLogEntry_proof_polyTime hsnd) (honProof.comp hfst)).bool_and'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq (encB := encBits)
        (encProofLogEntry_nonce_polyTime hsnd)
        ((encSessionRecord_nonce_polyTime hs).comp hfst)))).bool_and'
      (ComputableInPolyTime.beq (encB := encBits) hH_e hH_x1)).of_enc_eq fun _ => by
        simp [bne])
  have he3Opt := ComputableInPolyTime.findWithInput
    (test := fun a e =>
      e.proof == (out a).auditTranscript.proof &&
      (e.nonce != (out a).auditTranscript.receipt.nonce ||
       e.commitment != (out a).auditTranscript.receipt.commitment) &&
      (H (k a) (entryDigestInput e) == H (k a) (win3TargetInput (out a)))) hlog
    ((((ComputableInPolyTime.beq (encB := encBits)
        (encProofLogEntry_proof_polyTime hsnd) (haudProof.comp hfst)).bool_and'
      ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq (encB := encBits)
          (encProofLogEntry_nonce_polyTime hsnd)
          ((encSignedReceipt_nonce_polyTime hrec).comp hfst))).bool_or'
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq (encB := encMerkleCommitment)
          (encProofLogEntry_commitment_polyTime hsnd)
          ((encSignedReceipt_commitment_polyTime hrec).comp hfst))))).bool_and'
      (ComputableInPolyTime.beq (encB := encBits) hH_e hH_x3)).of_enc_eq fun _ => by
        simp [bne])
  have he1Is := ComputableInPolyTime.optionIsSome he1Opt
  have he1 := ComputableInPolyTime.optionGetDWithInput he1Opt (.const default)
  have he3Is := ComputableInPolyTime.optionIsSome he3Opt
  have he3 := ComputableInPolyTime.optionGetDWithInput he3Opt (.const default)
  exact (ComputableInPolyTime.ite' (hsIs.bool_and' he1Is)
    ((computableInPolyTime_entryDigestInput he1).prod hx1)
    (ComputableInPolyTime.ite' he3Is
      ((computableInPolyTime_entryDigestInput he3).prod hx3)
      (ComputableInPolyTime.const (encOut := encPair encBits encBits) ([], [])))).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_extractSAPDigestBreak {γ : Type} {encIn : γ ↪ List Bool}
    (nizk : NIZKScheme) {crs : γ → List Bool} {out : γ → SAPOutput} {st : γ → SAPState}
    (hcrs : ComputableInPolyTime crs encIn encBits)
    (hout : ComputableInPolyTime out encIn encSAPOutput)
    (hst : ComputableInPolyTime st encIn encSAPState) :
    ComputableInPolyTime (fun a => extractSAPDigestBreak nizk (crs a) (out a) (st a))
      encIn NIZKScheme.encDigestBindingOutput := by
  have hlog := encSAPState_proofLog_polyTime hst
  have hon := encSAPOutput_onlineTranscript_polyTime hout
  have haud := encSAPOutput_auditTranscript_polyTime hout
  have honProof := encFullTranscript_proof_polyTime hon
  have honPub := encFullTranscript_pub_polyTime hon
  have haudProof := encAuditTranscript_proof_polyTime haud
  have haudPub := encAuditTranscript_pub_polyTime haud
  have hfst := ComputableInPolyTime.fst encIn encProofLogEntry
  have hsnd := ComputableInPolyTime.snd encIn encProofLogEntry
  have he1Opt := ComputableInPolyTime.findWithInput
    (test := fun a e =>
      e.proof == (out a).onlineTranscript.proof &&
      e.pub.challengeDigest != (out a).onlineTranscript.pub.challengeDigest) hlog
    (((ComputableInPolyTime.beq (encB := encBits)
        (encProofLogEntry_proof_polyTime hsnd) (honProof.comp hfst)).bool_and'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq (encB := encBits)
        (encPublicInput_challengeDigest_polyTime (encProofLogEntry_pub_polyTime hsnd))
        ((encPublicInput_challengeDigest_polyTime honPub).comp hfst)))).of_enc_eq fun _ => by
      simp [bne])
  have he3Opt := ComputableInPolyTime.findWithInput
    (test := fun a e =>
      e.proof == (out a).auditTranscript.proof &&
      e.pub.challengeDigest != (out a).auditTranscript.pub.challengeDigest) hlog
    (((ComputableInPolyTime.beq (encB := encBits)
        (encProofLogEntry_proof_polyTime hsnd) (haudProof.comp hfst)).bool_and'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq (encB := encBits)
        (encPublicInput_challengeDigest_polyTime (encProofLogEntry_pub_polyTime hsnd))
        ((encPublicInput_challengeDigest_polyTime haudPub).comp hfst)))).of_enc_eq fun _ => by
      simp [bne])
  have he1Is := ComputableInPolyTime.optionIsSome he1Opt
  have he1 := ComputableInPolyTime.optionGetDWithInput he1Opt (.const default)
  have he3Is := ComputableInPolyTime.optionIsSome he3Opt
  have he3 := ComputableInPolyTime.optionGetDWithInput he3Opt (.const default)
  have hv1 := nizk.computableInPolyTime_verify_comp hcrs honPub honProof
  have hv3 := nizk.computableInPolyTime_verify_comp hcrs haudPub haudProof
  exact (ComputableInPolyTime.ite' (hv1.bool_and' he1Is)
    (NIZKScheme.encDigestBindingOutput_mk_polyTime
      honProof (encProofLogEntry_pub_polyTime he1) honPub)
    (ComputableInPolyTime.ite' (hv3.bool_and' he3Is)
      (NIZKScheme.encDigestBindingOutput_mk_polyTime
        haudProof (encProofLogEntry_pub_polyTime he3) haudPub)
      (.const default))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_extractSAPMerkleBreak {γ : Type} {encIn : γ ↪ List Bool}
    (M : MerkleAuthScheme) {k : γ → List Bool} {out : γ → SAPOutput} {st : γ → SAPState}
    (hk : ComputableInPolyTime k encIn encBits)
    (hout : ComputableInPolyTime out encIn encSAPOutput)
    (hst : ComputableInPolyTime st encIn encSAPState) :
    ComputableInPolyTime (fun a => extractSAPMerkleBreak M (k a) (out a) (st a))
      encIn MerkleAuthScheme.encTargetBindingOutput := by
  have hsea := encSAPState_searched_polyTime hst
  have htid := encSAPOutput_targetSessionId_polyTime hout
  have hon := encSAPOutput_onlineTranscript_polyTime hout
  have haud := encSAPOutput_auditTranscript_polyTime hout
  have hrec := encAuditTranscript_receipt_polyTime haud
  have hfst := ComputableInPolyTime.fst encIn encSessionRecord
  have hsnd := ComputableInPolyTime.snd encIn encSessionRecord
  have hs2Opt := ComputableInPolyTime.findWithInput
    (test := fun a s => s.sessionId == (out a).targetSessionId) hsea
    ((ComputableInPolyTime.beq (encB := encBits)
      (encSessionRecord_sessionId_polyTime hsnd) (htid.comp hfst)).of_enc_eq fun _ => rfl)
  have hs2Is := ComputableInPolyTime.optionIsSome hs2Opt
  have hs2 := ComputableInPolyTime.optionGetDWithInput hs2Opt (.const default)
  have hs3Opt := ComputableInPolyTime.findWithInput
    (test := fun a s =>
      s.receiptMsg == (out a).auditTranscript.receipt.payload &&
      !s.resultSet.contains (out a).auditTranscript.dropId) hsea
    (((ComputableInPolyTime.beq (encB := encBits)
        (computableInPolyTime_sessionRecord_receiptMsg hsnd)
        ((computableInPolyTime_signedReceipt_payload hrec).comp hfst)).bool_and'
      (ComputableInPolyTime.bool_not.comp (computableInPolyTime_listContains
        (encSessionRecord_resultSet_polyTime hsnd)
        ((encAuditTranscript_dropId_polyTime haud).comp hfst)))).of_enc_eq fun _ => rfl)
  have hs3Is := ComputableInPolyTime.optionIsSome hs3Opt
  have hs3 := ComputableInPolyTime.optionGetDWithInput hs3Opt (.const default)
  have hR2 := encSessionRecord_resultSet_polyTime hs2
  have hmVer := M.computableInPolyTime_verify_comp hk (M.computableInPolyTime_commit_comp hk hR2)
    (encFullTranscript_dropId_polyTime hon) (encFullTranscript_merkleWitness_polyTime hon)
  have hnotIn := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_listContains hR2 (encFullTranscript_dropId_polyTime hon))
  exact (ComputableInPolyTime.ite' ((hs2Is.bool_and' hmVer).bool_and' hnotIn)
    (MerkleAuthScheme.encTargetBindingOutput_mk_polyTime
      hR2 (encFullTranscript_dropId_polyTime hon) (encFullTranscript_merkleWitness_polyTime hon))
    (ComputableInPolyTime.ite' hs3Is
      (MerkleAuthScheme.encTargetBindingOutput_mk_polyTime
        (encSessionRecord_resultSet_polyTime hs3)
        (encAuditTranscript_dropId_polyTime haud)
        (encAuditTranscript_merkleWitness_polyTime haud))
      (.const default))).of_enc_eq fun _ => rfl

/-! ### Deterministic Soundness of the Extractors Under `SAPStateInv` -/

private theorem extractSAPCollision_valid_of_win1_or_win3
    {H : List Bool → List Bool → List Bool} {k : List Bool} {out : SAPOutput} {st : SAPState}
    (h : (∃ s, st.searched.find? (fun s => s.sessionId == out.targetSessionId) = some s ∧
            ∃ e ∈ st.proofLog, e.proof = out.onlineTranscript.proof ∧ e.nonce ≠ s.nonce ∧
              H k (entryDigestInput e) = H k (win1TargetInput s out)) ∨
         (∃ e ∈ st.proofLog, e.proof = out.auditTranscript.proof ∧
            (e.nonce ≠ out.auditTranscript.receipt.nonce ∨
             e.commitment ≠ out.auditTranscript.receipt.commitment) ∧
            H k (entryDigestInput e) = H k (win3TargetInput out))) :
    isCollision H (fun _ _ => true) k.length k
      (extractSAPCollision H k out st).1 (extractSAPCollision H k out st).2 = true := by
  dsimp only [extractSAPCollision]
  set sOpt := st.searched.find? (fun s => s.sessionId == out.targetSessionId)
  set e1Opt := st.proofLog.find? (fun e =>
    e.proof == out.onlineTranscript.proof && e.nonce != (sOpt.getD default).nonce &&
    (H k (entryDigestInput e) == H k (win1TargetInput (sOpt.getD default) out)))
  set e3Opt := st.proofLog.find? (fun e =>
    e.proof == out.auditTranscript.proof &&
    (e.nonce != out.auditTranscript.receipt.nonce ||
     e.commitment != out.auditTranscript.receipt.commitment) &&
    (H k (entryDigestInput e) == H k (win3TargetInput out)))
  have hbranch1 : ∀ e1, e1Opt = some e1 →
      isCollision H (fun _ _ => true) k.length k (entryDigestInput e1)
        (win1TargetInput (sOpt.getD default) out) = true := by
    intro e1 he1
    have hspec := List.find?_some he1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hspec
    have hne : entryDigestInput e1 ≠ win1TargetInput (sOpt.getD default) out := by
      intro heq
      have hinj := fullDigestInput_injective heq
      exact hspec.1.2 hinj.2.2.2.1
    simp only [isCollision, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨trivial, trivial⟩, hne⟩, hspec.2⟩
  have hbranch3 : ∀ e3, e3Opt = some e3 →
      isCollision H (fun _ _ => true) k.length k (entryDigestInput e3)
        (win3TargetInput out) = true := by
    intro e3 he3
    have hspec := List.find?_some he3
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hspec
    have hne : entryDigestInput e3 ≠ win3TargetInput out := by
      intro heq
      have hinj := fullDigestInput_injective heq
      rcases hspec.1.2 with hn | hc
      · exact hn hinj.2.2.2.1
      · exact hc (encodeCommitment_injective hinj.2.2.2.2)
    simp only [isCollision, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨trivial, trivial⟩, hne⟩, hspec.2⟩
  by_cases hb1 : (sOpt.isSome && e1Opt.isSome) = true
  · simp only [hb1, ↓reduceIte]
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hb1
    obtain ⟨_, ⟨e1, he1⟩⟩ := hb1
    simpa only [he1, Option.getD_some] using hbranch1 e1 he1
  · have hb3 : e3Opt.isSome = true := by
      rcases h with ⟨s0, hs0, e1, he1Mem, he1P, he1N, he1H⟩ | ⟨e3, he3Mem, he3P, he3C, he3H⟩
      · exfalso
        have hs0' : sOpt.getD default = s0 := by simp [hs0]
        have he1Is : e1Opt.isSome = true := List.find?_isSome.mpr ⟨e1, he1Mem, by
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
          exact ⟨⟨he1P, hs0' ▸ he1N⟩, by simpa only [hs0'] using he1H⟩⟩
        have hsIs : sOpt.isSome = true := by simp [hs0]
        exact hb1 (by simp [hsIs, he1Is])
      · exact List.find?_isSome.mpr ⟨e3, he3Mem, by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
          exact ⟨⟨he3P, he3C⟩, he3H⟩⟩
    simp only [Bool.eq_false_iff.mpr hb1, Bool.false_eq_true, hb3, ↓reduceIte]
    obtain ⟨e3, he3⟩ := Option.isSome_iff_exists.mp hb3
    simpa only [he3, Option.getD_some] using hbranch3 e3 he3

private theorem extractSAPDigestBreak_valid_of_win1_or_win3
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {n : ℕ} {k crs : List Bool} {out : SAPOutput} {st : SAPState}
    (hinv : SAPStateInv H nizk M n k crs st)
    (h : (nizk.verify crs out.onlineTranscript.pub out.onlineTranscript.proof = true ∧
            ∃ e ∈ st.proofLog, e.proof = out.onlineTranscript.proof ∧
              e.pub.challengeDigest ≠ out.onlineTranscript.pub.challengeDigest) ∨
         (nizk.verify crs out.auditTranscript.pub out.auditTranscript.proof = true ∧
            ∃ e ∈ st.proofLog, e.proof = out.auditTranscript.proof ∧
              e.pub.challengeDigest ≠ out.auditTranscript.pub.challengeDigest)) :
    nizk.isDigestBindingBreak crs (extractSAPDigestBreak nizk crs out st) = true := by
  dsimp only [extractSAPDigestBreak]
  set e1Opt := st.proofLog.find? (fun e =>
    e.proof == out.onlineTranscript.proof &&
    e.pub.challengeDigest != out.onlineTranscript.pub.challengeDigest)
  set e3Opt := st.proofLog.find? (fun e =>
    e.proof == out.auditTranscript.proof &&
    e.pub.challengeDigest != out.auditTranscript.pub.challengeDigest)
  by_cases hb1 : (nizk.verify crs out.onlineTranscript.pub out.onlineTranscript.proof &&
      e1Opt.isSome) = true
  · simp only [hb1, ↓reduceIte]
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hb1
    obtain ⟨hv1, ⟨e1, he1⟩⟩ := hb1
    have hspec := List.find?_some he1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hspec
    have he1Inv := hinv.proofLog_spec (List.mem_of_find?_eq_some he1)
    rw [NIZKScheme.isDigestBindingBreak_eq_true_iff]
    simp only [he1, Option.getD_some]
    exact ⟨hspec.1 ▸ he1Inv.1, hv1, hspec.2⟩
  · have hb3 : (nizk.verify crs out.auditTranscript.pub out.auditTranscript.proof &&
        e3Opt.isSome) = true := by
      rcases h with ⟨hv1, e1, he1Mem, he1P, he1D⟩ | ⟨hv3, e3, he3Mem, he3P, he3D⟩
      · exfalso
        have he1Is : e1Opt.isSome = true := List.find?_isSome.mpr ⟨e1, he1Mem, by
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨he1P, he1D⟩⟩
        exact hb1 (by simp [hv1, he1Is])
      · have he3Is : e3Opt.isSome = true := List.find?_isSome.mpr ⟨e3, he3Mem, by
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨he3P, he3D⟩⟩
        simp [hv3, he3Is]
    simp only [Bool.eq_false_iff.mpr hb1, Bool.false_eq_true, hb3, ↓reduceIte]
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hb3
    obtain ⟨hv3, ⟨e3, he3⟩⟩ := hb3
    have hspec := List.find?_some he3
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hspec
    have he3Inv := hinv.proofLog_spec (List.mem_of_find?_eq_some he3)
    rw [NIZKScheme.isDigestBindingBreak_eq_true_iff]
    simp only [he3, Option.getD_some]
    exact ⟨hspec.1 ▸ he3Inv.1, hv3, hspec.2⟩

private theorem extractSAPMerkleBreak_valid_of_win2_or_win3
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {n : ℕ} {k crs : List Bool} {out : SAPOutput} {st : SAPState}
    (hinv : SAPStateInv H nizk M n k crs st)
    (h : (∃ s, st.searched.find? (fun s => s.sessionId == out.targetSessionId) = some s ∧
            M.verify k s.commitment out.onlineTranscript.dropId
              out.onlineTranscript.merkleWitness = true ∧
            (!s.resultSet.contains out.onlineTranscript.dropId) = true) ∨
         (M.verify k out.auditTranscript.receipt.commitment out.auditTranscript.dropId
            out.auditTranscript.merkleWitness = true ∧
          ∃ s ∈ st.searched, s.receiptMsg = out.auditTranscript.receipt.payload ∧
            (!s.resultSet.contains out.auditTranscript.dropId) = true)) :
    M.isTargetBindingBreak k (extractSAPMerkleBreak M k out st) = true := by
  dsimp only [extractSAPMerkleBreak]
  set s2Opt := st.searched.find? (fun s => s.sessionId == out.targetSessionId)
  set s3Opt := st.searched.find? (fun s =>
    s.receiptMsg == out.auditTranscript.receipt.payload &&
    !s.resultSet.contains out.auditTranscript.dropId)
  by_cases hb2 : (s2Opt.isSome &&
      M.verify k (M.commit k (s2Opt.getD default).resultSet) out.onlineTranscript.dropId
        out.onlineTranscript.merkleWitness &&
      !(s2Opt.getD default).resultSet.contains out.onlineTranscript.dropId) = true
  · simp only [hb2, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      List.contains_iff_mem] at hb2
    rw [MerkleAuthScheme.isTargetBindingBreak_eq_true_iff]
    exact ⟨hb2.2, hb2.1.2⟩
  · have hb3 : M.verify k out.auditTranscript.receipt.commitment out.auditTranscript.dropId
        out.auditTranscript.merkleWitness = true ∧ s3Opt.isSome = true := by
      rcases h with ⟨s0, hs0, hmVer, hnotIn⟩ | ⟨hmVer, s3, hs3Mem, hs3Msg, hs3NotIn⟩
      · exfalso
        have hs0Comm := hinv.searched_commitment (List.mem_of_find?_eq_some hs0)
        have hs2Eq : s2Opt.getD default = s0 := by simp [hs0]
        have hs2Is : s2Opt.isSome = true := by simp [hs0]
        have hmVer' : M.verify k (M.commit k s0.resultSet)
            out.onlineTranscript.dropId out.onlineTranscript.merkleWitness = true := by
          rw [← hs0Comm]; exact hmVer
        exact hb2 (by simp only [hs2Is, hs2Eq, hmVer', hnotIn, Bool.and_self])
      · refine ⟨hmVer, List.find?_isSome.mpr ⟨s3, hs3Mem, ?_⟩⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hs3Msg, hs3NotIn⟩
    simp only [Bool.eq_false_iff.mpr hb2, Bool.false_eq_true, hb3.2, ↓reduceIte]
    obtain ⟨s3, hs3⟩ := Option.isSome_iff_exists.mp hb3.2
    have hspec := List.find?_some hs3
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      List.contains_iff_mem] at hspec
    have hs3Comm := hinv.searched_commitment (List.mem_of_find?_eq_some hs3)
    have hfields := SessionRecord.fields_eq_of_receiptMsg_eq_payload hspec.1
    rw [MerkleAuthScheme.isTargetBindingBreak_eq_true_iff]
    simp only [hs3, Option.getD_some]
    refine ⟨hspec.2, ?_⟩
    rw [← hs3Comm, hfields.2.2.2.1]
    exact hb3.1

private theorem win1_implies_cr_or_bind
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {n : ℕ} {k crs : List Bool} {out : SAPOutput} {st : SAPState}
    (hinv : SAPStateInv H nizk M n k crs st)
    (hwin : isWin1 H nizk M k crs out st = true) :
    isCollision H (fun _ _ => true) k.length k
        (extractSAPCollision H k out st).1 (extractSAPCollision H k out st).2 = true ∨
      nizk.isDigestBindingBreak crs (extractSAPDigestBreak nizk crs out st) = true := by
  unfold isWin1 at hwin
  simp only [Bool.and_eq_true] at hwin
  cases hfind : st.searched.find? (fun s => s.sessionId == out.targetSessionId) with
  | none => simp [hfind] at hwin
  | some s =>
    rw [hfind] at hwin
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne] at hwin
    obtain ⟨_, hver, ⟨e, heMem, heProof, heNonce⟩⟩ := hwin
    obtain ⟨_, _, hDig, hNizk, _⟩ :=
      (verifyFull_eq_true_iff H nizk M k crs s out.targetTime out.onlineTranscript).mp hver
    have heInv := hinv.proofLog_spec heMem
    by_cases hdig : e.pub.challengeDigest = out.onlineTranscript.pub.challengeDigest
    · left
      apply extractSAPCollision_valid_of_win1_or_win3
      left
      refine ⟨s, hfind, e, heMem, heProof, heNonce, ?_⟩
      have h1 : H k (entryDigestInput e) = e.pub.challengeDigest := by
        rw [heInv.2, fullDigest_eq]; rfl
      have h2 : H k (win1TargetInput s out) = out.onlineTranscript.pub.challengeDigest := by
        rw [hDig, fullDigest_eq]; rfl
      rw [h1, h2, hdig]
    · right
      exact extractSAPDigestBreak_valid_of_win1_or_win3 hinv
        (Or.inl ⟨hNizk, e, heMem, heProof, hdig⟩)

private theorem win2_implies_merkle
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {n : ℕ} {k crs : List Bool} {out : SAPOutput} {st : SAPState}
    (hinv : SAPStateInv H nizk M n k crs st)
    (hwin : isWin2 H nizk M k crs out st = true) :
    M.isTargetBindingBreak k (extractSAPMerkleBreak M k out st) = true := by
  unfold isWin2 at hwin
  simp only [Bool.and_eq_true] at hwin
  cases hfind : st.searched.find? (fun s => s.sessionId == out.targetSessionId) with
  | none => simp [hfind] at hwin
  | some s =>
    rw [hfind] at hwin
    simp only [Bool.and_eq_true] at hwin
    obtain ⟨_, _, _, _, hMerkle⟩ :=
      (verifyFull_eq_true_iff H nizk M k crs s out.targetTime out.onlineTranscript).mp hwin.2.1
    exact extractSAPMerkleBreak_valid_of_win2_or_win3 hinv
      (Or.inl ⟨s, hfind, hMerkle, hwin.2.2⟩)

private theorem win3_implies_four_bad
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} {n : ℕ} {k crs pk : List Bool} {out : SAPOutput} {st : SAPState}
    (hinv : SAPStateInv H nizk M n k crs st)
    (hwin : isWin3 H nizk M Sig k crs pk out st = true) :
    isCollision H (fun _ _ => true) k.length k
        (extractSAPCollision H k out st).1 (extractSAPCollision H k out st).2 = true ∨
      nizk.isDigestBindingBreak crs (extractSAPDigestBreak nizk crs out st) = true ∨
      M.isTargetBindingBreak k (extractSAPMerkleBreak M k out st) = true ∨
      isSAPSigForgery Sig pk out st = true := by
  unfold isWin3 at hwin
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hwin
  obtain ⟨haud, hcases⟩ := hwin
  obtain ⟨hSig, hDig, hMerkle, hNizk⟩ :=
    (verifyAudit_eq_true_iff H nizk M Sig k crs pk out.auditTranscript).mp haud
  rcases hcases with (hforged | hreassoc) | hunauth
  · right; right; right
    unfold isSAPSigForgery
    simp only [Bool.and_eq_true]
    exact ⟨hforged, hSig⟩
  · simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne] at hreassoc
    obtain ⟨e, heMem, heProof, heDiff⟩ := hreassoc
    have heInv := hinv.proofLog_spec heMem
    by_cases hdig : e.pub.challengeDigest = out.auditTranscript.pub.challengeDigest
    · left
      apply extractSAPCollision_valid_of_win1_or_win3
      right
      refine ⟨e, heMem, heProof, heDiff, ?_⟩
      have h1 : H k (entryDigestInput e) = e.pub.challengeDigest := by
        rw [heInv.2, fullDigest_eq]; rfl
      have h2 : H k (win3TargetInput out) = out.auditTranscript.pub.challengeDigest := by
        rw [hDig, fullDigest_eq]; rfl
      rw [h1, h2, hdig]
    · right; left
      exact extractSAPDigestBreak_valid_of_win1_or_win3 hinv
        (Or.inr ⟨hNizk, e, heMem, heProof, hdig⟩)
  · right; right; left
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hunauth
    obtain ⟨s, hsMem, hsMsg, hsNotIn⟩ := hunauth
    exact extractSAPMerkleBreak_valid_of_win2_or_win3 hinv
      (Or.inr ⟨hMerkle, s, hsMem, hsMsg, hsNotIn⟩)

/-! ### Explicit Uniform Strict PPT and Oracle-PPT Reductions -/

/-- Collision-finder reduction from any `SAPAdversary` to `CollisionResistant H` (unifying
Theorems 4, 5, and 7). -/
noncomputable def sapToCollisionFinder
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) :
    ℕ → List Bool → ProbComp (List Bool × List Bool) :=
  fun n k => do
    let crs ← nizk.setup n
    let keys ← Sig.keyGen n
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (sapClosedHandler H nizk M Sig Q n k crs keys.2))
      (adv n (encodeSAPPublicParams k crs keys.1))).run SAPState.empty
    return extractSAPCollision H k res.1 res.2

/-- NIZK digest-binding reduction from any `SAPAdversary` to `nizk.DigestBinding` (unifying
Theorems 4, 5, and 7). -/
noncomputable def sapToDigestBreaker
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) :
    NIZKScheme.DigestBindingAdversary :=
  fun n crs => do
    let k ← BitString.sampleList n
    let keys ← Sig.keyGen n
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (sapClosedHandler H nizk M Sig Q n k crs keys.2))
      (adv n (encodeSAPPublicParams k crs keys.1))).run SAPState.empty
    return extractSAPDigestBreak nizk crs res.1 res.2

/-- Merkle target-binding reduction from any `SAPAdversary` to `M.TargetBinding` (unifying
Theorems 4, 6, and 7). -/
noncomputable def sapToMerkleBreaker
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) :
    MerkleAuthScheme.TargetBindingAdversary :=
  fun n k => do
    let crs ← nizk.setup n
    let keys ← Sig.keyGen n
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (sapClosedHandler H nizk M Sig Q n k crs keys.2))
      (adv n (encodeSAPPublicParams k crs keys.1))).run SAPState.empty
    return extractSAPMerkleBreak M k res.1 res.2

/-- EUF-CMA signature forger reduction from any `SAPAdversary` to `Sig.EUFCMA` using
`sapOpenHandler` (Theorems 4 and 7). -/
noncomputable def sapToSigForger
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Q : SearchProtocol) (sigBound : ℕ → ℕ → ℕ) (adv : SAPAdversary) : Forger :=
  fun n pk => do
    let k ← ProbOracleComp.sample (BitString.sampleList n)
    let crs ← ProbOracleComp.sample (nizk.setup n)
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (sapOpenHandler H nizk M Q sigBound n k crs))
      (adv n (encodeSAPPublicParams k crs pk))).run SAPState.empty
    return (res.1.auditTranscript.receipt.payload, res.1.auditTranscript.receipt.signature)

/-- Shared uniform strict PPT wrapper for closed-handler SAP reductions (`sapToCollisionFinder`,
`sapToDigestBreaker`, and `sapToMerkleBreaker`). -/
private lemma isPPT_sapClosedReduction {β : Type} {encβ : β ↪ List Bool}
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {adv : SAPAdversary} (hadv : IsOraclePPT encSAPOutput adv)
    {sampleFirst : ℕ → ProbComp (List Bool)}
    (hfirst : IsPPTOn encUnary encBits sampleFirst)
    {mkParams : List Bool → List Bool → List Bool × List Bool}
    (hmk : ComputableInPolyTime (fun p : List Bool × List Bool => mkParams p.1 p.2)
      (encPair encBits encBits) (encPair encBits encBits))
    {post : List Bool → SAPOutput → SAPState → β}
    (hpost : ComputableInPolyTime
      (fun p : List Bool × (SAPOutput × SAPState) => post p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encSAPOutput encSAPState)) encβ) :
    IsPPT encβ (fun n x => do
      let y ← sampleFirst n
      let keys ← Sig.keyGen n
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (sapClosedHandler H nizk M Sig Q n (mkParams x y).1 (mkParams x y).2 keys.2))
        (adv n (encodeSAPPublicParams (mkParams x y).1 (mkParams x y).2 keys.1))).run SAPState.empty
      return post x res.1 res.2) := by
  have h1 : IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => sampleFirst p.1) :=
    hfirst.preprocess (ComputableInPolyTime.fst _ _)
  have hkeys : IsPPTOn (encPair (encPair encUnary encBits) encBits) (encPair encBits encBits)
      (fun p : (ℕ × List Bool) × List Bool => Sig.keyGen p.1.1) :=
    Sig.keyGen_ppt.preprocess (ComputableInPolyTime.fst _ _).fst'
  have hxy : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × (List Bool × List Bool) =>
        mkParams p.1.1.2 p.1.2)
      (encPair (encPair (encPair encUnary encBits) encBits) (encPair encBits encBits))
      (encPair encBits encBits) :=
    hmk.comp (((ComputableInPolyTime.fst _ _).fst'.snd').prod ((ComputableInPolyTime.fst _ _).snd'))
  have hprep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × (List Bool × List Bool) =>
        (p.1.1.1, (mkParams p.1.1.2 p.1.2).1, (mkParams p.1.1.2 p.1.2).2, p.2.1, p.2.2))
      (encPair (encPair (encPair encUnary encBits) encBits) (encPair encBits encBits))
      (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))) :=
    ((ComputableInPolyTime.fst _ _).fst'.fst').prod
      (hxy.fst'.prod (hxy.snd'.prod
        (((ComputableInPolyTime.snd _ _).fst').prod ((ComputableInPolyTime.snd _ _).snd'))))
  have hrun := (isPPTOn_run_sapClosedHandler nizk M Sig Q hH_poly hH_len hadv).preprocess hprep
  have hpost' : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × (List Bool × List Bool)) ×
          (SAPOutput × SAPState) =>
        post p.1.1.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encUnary encBits) encBits)
        (encPair encBits encBits)) (encPair encSAPOutput encSAPState))
      encβ :=
    hpost.comp (((ComputableInPolyTime.fst _ _).fst'.fst'.snd').prod (ComputableInPolyTime.snd _ _))
  exact (h1.bind_with (hkeys.bind_with (hrun.bind_with hpost'.isPPTOn))).isPPT

/-- `sapToCollisionFinder` is uniformly strict PPT whenever `adv` is oracle-PPT and `H` is
polynomial-time length-preserving. -/
theorem isPPT_sapToCollisionFinder
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {adv : SAPAdversary} (hadv : IsOraclePPT encSAPOutput adv) :
    IsPPT (encPair encBits encBits) (sapToCollisionFinder H nizk M Sig Q adv) :=
  isPPT_sapClosedReduction nizk M Sig Q hH_poly hH_len hadv nizk.setup_ppt
    ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _))
    (computableInPolyTime_extractSAPCollision hH_poly
      (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _).fst'
      (ComputableInPolyTime.snd _ _).snd')

/-- `sapToDigestBreaker` is uniformly strict PPT whenever `adv` is oracle-PPT and `H` is
polynomial-time length-preserving. -/
theorem isPPT_sapToDigestBreaker
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {adv : SAPAdversary} (hadv : IsOraclePPT encSAPOutput adv) :
    IsPPT NIZKScheme.encDigestBindingOutput (sapToDigestBreaker H nizk M Sig Q adv) :=
  isPPT_sapClosedReduction nizk M Sig Q hH_poly hH_len hadv isPPTOn_sampleList
    (mkParams := fun x y => (y, x))
    ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _))
    (computableInPolyTime_extractSAPDigestBreak nizk
      (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _).fst'
      (ComputableInPolyTime.snd _ _).snd')

/-- `sapToMerkleBreaker` is uniformly strict PPT whenever `adv` is oracle-PPT and `H` is
polynomial-time length-preserving. -/
theorem isPPT_sapToMerkleBreaker
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {adv : SAPAdversary} (hadv : IsOraclePPT encSAPOutput adv) :
    IsPPT MerkleAuthScheme.encTargetBindingOutput (sapToMerkleBreaker H nizk M Sig Q adv) :=
  isPPT_sapClosedReduction nizk M Sig Q hH_poly hH_len hadv nizk.setup_ppt
    ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _))
    (computableInPolyTime_extractSAPMerkleBreak M
      (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _).fst'
      (ComputableInPolyTime.snd _ _).snd')

/-- `sapToSigForger` is uniformly strict oracle-PPT whenever `adv` is oracle-PPT, `H` is
polynomial-time length-preserving, and `sigBound` is polynomial-time computable. -/
theorem isOraclePPT_sapToSigForger
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Q : SearchProtocol) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {adv : SAPAdversary} (hadv : IsOraclePPT encSAPOutput adv) :
    IsOraclePPT (encPair encBits encBits) (sapToSigForger H nizk M Q sigBound adv) := by
  have hk : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (isPPTOn_sampleList.preprocess (ComputableInPolyTime.fst _ _)).isOraclePPTOn
      (Operation := Unit)
  have hcrs : IsOraclePPTOn (Operation := Unit) (encPair (encPair encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool => ProbOracleComp.sample (nizk.setup p.1.1)) :=
    (nizk.setup_ppt.preprocess (ComputableInPolyTime.fst _ _).fst').isOraclePPTOn
      (Operation := Unit)
  have hrun := isOraclePPTOn_run_sapOpenHandler nizk M Q hsigBound hH_poly hH_len hadv
  have hout : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × (SAPOutput × SAPState) => p.2.1)
      (encPair (encPair (encPair (encPair encUnary encBits) encBits) encBits)
        (encPair encSAPOutput encSAPState))
      encSAPOutput :=
    (ComputableInPolyTime.snd _ _).fst'
  have hrec := encAuditTranscript_receipt_polyTime (encSAPOutput_auditTranscript_polyTime hout)
  have hpost : IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair (encPair encUnary encBits) encBits) encBits)
        (encPair encSAPOutput encSAPState))
      (encPair encBits encBits)
      (fun p => pure (p.2.1.auditTranscript.receipt.payload,
        p.2.1.auditTranscript.receipt.signature)) :=
    ((computableInPolyTime_signedReceipt_payload hrec).prod
      (encSignedReceipt_signature_polyTime hrec)).isPPTOn.isOraclePPTOn (Operation := Unit)
  exact (hk.bind_with (hcrs.bind_with (hrun.bind_with hpost))).isOraclePPT

/-! ### Exact Distributional Identities for the Four Reductions -/

private theorem eval_collisionGame_sapToCollisionFinder
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp.eval (collisionGame H (fun _ _ => true)
      (sapToCollisionFinder H nizk M Sig Q adv) n) =
    (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
      PMF.pure (isCollision H (fun _ _ => true) n s.1.1
        (extractSAPCollision H s.1.1 s.2.1 s.2.2).1
        (extractSAPCollision H s.1.1 s.2.1 s.2.2).2) := by
  simp only [collisionGame, sapToCollisionFinder, sapRunClosed, pmf_norm]

private theorem eval_digestBindingGame_sapToDigestBreaker
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp.eval (nizk.digestBindingGame (sapToDigestBreaker H nizk M Sig Q adv) n) =
    (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
      PMF.pure (nizk.isDigestBindingBreak s.1.2.1
        (extractSAPDigestBreak nizk s.1.2.1 s.2.1 s.2.2)) := by
  rw [NIZKScheme.eval_digestBindingGame]
  simp only [sapToDigestBreaker, sapRunClosed, pmf_norm]
  rw [PMF.bind_comm]

private theorem eval_targetBindingGame_sapToMerkleBreaker
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    ProbComp.eval (M.targetBindingGame (sapToMerkleBreaker H nizk M Sig Q adv) n) =
    (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
      PMF.pure (M.isTargetBindingBreak s.1.1
        (extractSAPMerkleBreak M s.1.1 s.2.1 s.2.2)) := by
  rw [MerkleAuthScheme.eval_targetBindingGame]
  simp only [sapToMerkleBreaker, sapRunClosed, pmf_norm]

private theorem eval_eufCmaGame_sapToSigForger
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) {sigBound : ℕ → ℕ → ℕ}
    (adv : SAPAdversary) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (Sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (Sig.sign keys.2 msg)).support →
      sig.length ≤ sigBound n msg.length) :
    ProbComp.eval (Sig.eufCmaGame (sapToSigForger H nizk M Q sigBound adv) n) =
    (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
      PMF.pure (isSAPSigForgery Sig s.1.2.2 s.2.1 s.2.2) := by
  simp only [WordSignatureScheme.eufCmaGame, sapRunClosed, pmf_norm]
  have hstep : ∀ keys ∈ (ProbComp.eval (Sig.keyGen n)).support,
      ((ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (Sig.signingOracle keys.2))
        (sapToSigForger H nizk M Q sigBound adv n keys.1)).run [])).bind fun out =>
        PMF.pure (!out.2.contains out.1.1 && Sig.verify keys.1 out.1.1 out.1.2)) =
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        (ProbComp.eval (nizk.setup n)).bind fun crs =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (sapClosedHandler H nizk M Sig Q n k crs keys.2))
            (adv n (encodeSAPPublicParams k crs keys.1))).run SAPState.empty)).bind fun res =>
            PMF.pure (isSAPSigForgery Sig keys.1 res.1 res.2) := by
    intro keys hkeys
    unfold sapToSigForger
    rw [ProbOracleComp.eval_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, pmf_norm]
    apply Probability.PMF.bind_congr_on_support
    intro k _
    apply Probability.PMF.bind_congr_on_support
    intro crs _
    have heq := eval_run_sapOpenHandler_eq (H := H) (nizk := nizk) (M := M) (Sig := Sig) (Q := Q)
      (sigBound := sigBound) (n := n) (k := k) (crs := crs) (pk := keys.1) (sk := keys.2)
      (hbound keys hkeys) adv
    rw [ProbOracleComp.eval_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret] at heq
    rw [heq]
    simp only [pmf_norm, isSAPSigForgery]
  trans ((ProbComp.eval (Sig.keyGen n)).bind fun keys =>
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        (ProbComp.eval (nizk.setup n)).bind fun crs =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (sapClosedHandler H nizk M Sig Q n k crs keys.2))
            (adv n (encodeSAPPublicParams k crs keys.1))).run SAPState.empty)).bind fun res =>
            PMF.pure (isSAPSigForgery Sig keys.1 res.1 res.2))
  · exact Probability.PMF.bind_congr_on_support _ _ _ hstep
  · rw [PMF.bind_comm]
    apply Probability.PMF.bind_congr_on_support
    intro k _
    rw [PMF.bind_comm]

private theorem sapRunClosed_support_inv
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} {Q : SearchProtocol} {adv : SAPAdversary} {n : ℕ}
    {s : (List Bool × List Bool × List Bool) × (SAPOutput × SAPState)}
    (hs : s ∈ (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).support) :
    s.1.1.length = n ∧ SAPStateInv H nizk M n s.1.1 s.1.2.1 s.2.2 := by
  simp only [sapRunClosed, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨k, hk, crs, hcrs, keys, _, res, hres, rfl⟩ := hs
  have hkLen : k.length = n := BitString.length_of_mem_support_uniformList
    (BitString.eval_sampleList n ▸ hk)
  exact ⟨hkLen, sapStateInv_of_mem_support_run_sapClosedHandler hkLen hcrs adv hres⟩

private theorem succProbability_bind_pure_mono {α : Type} (joint : PMF α)
    {p q : α → Bool} (h : ∀ s ∈ joint.support, p s = true → q s = true) :
    Game.succProbability (joint.bind fun s => PMF.pure (p s)) ≤
      Game.succProbability (joint.bind fun s => PMF.pure (q s)) := by
  have h1 := Game.succProbability_bind_pure_le_add joint
    (f := p) (g₁ := q) (g₂ := fun _ => false) (fun s hs hp => Or.inl (h s hs hp))
  have h0 : Game.succProbability (joint.bind fun _ => PMF.pure false) = 0 := by
    simp [Game.succProbability]
  simpa only [h0, add_zero] using h1

private theorem succProbability_bind_pure_le_add4 {α : Type} (joint : PMF α)
    {p q₁ q₂ q₃ q₄ : α → Bool}
    (h : ∀ s ∈ joint.support, p s = true →
      q₁ s = true ∨ q₂ s = true ∨ q₃ s = true ∨ q₄ s = true) :
    Game.succProbability (joint.bind fun s => PMF.pure (p s)) ≤
      Game.succProbability (joint.bind fun s => PMF.pure (q₁ s)) +
      Game.succProbability (joint.bind fun s => PMF.pure (q₂ s)) +
      Game.succProbability (joint.bind fun s => PMF.pure (q₃ s)) +
      Game.succProbability (joint.bind fun s => PMF.pure (q₄ s)) := by
  have h1 := Game.succProbability_bind_pure_le_add joint
    (f := p) (g₁ := fun s => q₁ s || q₂ s) (g₂ := fun s => q₃ s || q₄ s) (fun s hs hp => by
      rcases h s hs hp with hb | hb | hb | hb <;> simp [hb])
  have h2 := Game.succProbability_bind_pure_le_add joint
    (f := fun s => q₁ s || q₂ s) (g₁ := q₁) (g₂ := q₂) (fun s _ hq => (Bool.or_eq_true _ _).mp hq)
  have h3 := Game.succProbability_bind_pure_le_add joint
    (f := fun s => q₃ s || q₄ s) (g₁ := q₃) (g₂ := q₄) (fun s _ hq => (Bool.or_eq_true _ _).mp hq)
  calc
    Game.succProbability (joint.bind fun s => PMF.pure (p s))
      ≤ Game.succProbability (joint.bind fun s => PMF.pure (q₁ s || q₂ s)) +
        Game.succProbability (joint.bind fun s => PMF.pure (q₃ s || q₄ s)) := h1
    _ ≤ (Game.succProbability (joint.bind fun s => PMF.pure (q₁ s)) +
         Game.succProbability (joint.bind fun s => PMF.pure (q₂ s))) +
        (Game.succProbability (joint.bind fun s => PMF.pure (q₃ s)) +
         Game.succProbability (joint.bind fun s => PMF.pure (q₄ s))) := add_le_add h2 h3
    _ = Game.succProbability (joint.bind fun s => PMF.pure (q₁ s)) +
        Game.succProbability (joint.bind fun s => PMF.pure (q₂ s)) +
        Game.succProbability (joint.bind fun s => PMF.pure (q₃ s)) +
        Game.succProbability (joint.bind fun s => PMF.pure (q₄ s)) := by ring

/-! ### Theorem 5: Win₁ Reduction (Appendix A) -/

/-- **Quantitative Win₁ Reduction (Theorem 5)**:
`Pr[Win₁] ≤ Adv^CR_H + Adv^Bind_NIZK`. -/
theorem succProbability_sapWin1Game_le
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (sapWin1Game H nizk M Sig Q adv n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (sapToCollisionFinder H nizk M Sig Q adv) n)) +
      Game.succProbability (ProbComp.eval (nizk.digestBindingGame
        (sapToDigestBreaker H nizk M Sig Q adv) n)) := by
  have hmain : ProbComp.eval (sapWin1Game H nizk M Sig Q adv n) =
      (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
        PMF.pure (isWin1 H nizk M s.1.1 s.1.2.1 s.2.1 s.2.2) := by
    simp only [sapWin1Game, pmf_norm]
  rw [hmain, eval_collisionGame_sapToCollisionFinder, eval_digestBindingGame_sapToDigestBreaker]
  exact Game.succProbability_bind_pure_le_add _ fun s hs hwin => by
    obtain ⟨hkLen, hinv⟩ := sapRunClosed_support_inv hs
    simpa only [hkLen] using win1_implies_cr_or_bind hinv hwin

/-- **Theorem 5 (`Win₁` Reduction, Appendix A)**: under `HashFamily H` and `nizk.DigestBinding`,
every oracle-PPT `SAPAdversary` wins `Win₁` only with negligible probability. -/
theorem theorem_win1_reduction
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (hH : HashFamily H) (hBind : nizk.DigestBinding)
    (adv : SAPAdversary) (hadv : IsOraclePPT encSAPOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (sapWin1Game H nizk M Sig Q adv n))) :=
  negligible_of_le
    ((hH.collisionResistant.negligible _
        (isPPT_sapToCollisionFinder nizk M Sig Q hH.polyTime hH.length_eq hadv)).add
      (hBind.negligible _
        (isPPT_sapToDigestBreaker nizk M Sig Q hH.polyTime hH.length_eq hadv)))
    (succProbability_sapWin1Game_le H nizk M Sig Q adv)

/-! ### Theorem 6: Win₂ Reduction (Appendix A) -/

/-- **Quantitative Win₂ Reduction (Theorem 6)**:
`Pr[Win₂] ≤ Adv^Merkle_M`. -/
theorem succProbability_sapWin2Game_le
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) (adv : SAPAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (sapWin2Game H nizk M Sig Q adv n)) ≤
      Game.succProbability (ProbComp.eval (M.targetBindingGame
        (sapToMerkleBreaker H nizk M Sig Q adv) n)) := by
  have hmain : ProbComp.eval (sapWin2Game H nizk M Sig Q adv n) =
      (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
        PMF.pure (isWin2 H nizk M s.1.1 s.1.2.1 s.2.1 s.2.2) := by
    simp only [sapWin2Game, pmf_norm]
  rw [hmain, eval_targetBindingGame_sapToMerkleBreaker]
  exact succProbability_bind_pure_mono _ fun s hs hwin => by
    obtain ⟨_, hinv⟩ := sapRunClosed_support_inv hs
    exact win2_implies_merkle hinv hwin

/-- **Theorem 6 (`Win₂` Reduction, Appendix A)**: under `M.TargetBinding` (and polynomial-time
length-preserving `H`), every oracle-PPT `SAPAdversary` wins `Win₂` only with negligible
probability. -/
theorem theorem_win2_reduction
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) {M : MerkleAuthScheme}
    (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    (hMerkle : M.TargetBinding)
    (adv : SAPAdversary) (hadv : IsOraclePPT encSAPOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (sapWin2Game H nizk M Sig Q adv n))) :=
  negligible_of_le
    (hMerkle.negligible _ (isPPT_sapToMerkleBreaker nizk M Sig Q hH_poly hH_len hadv))
    (succProbability_sapWin2Game_le H nizk M Sig Q adv)

/-! ### Theorem 7: Win₃ Reduction (Appendix A) -/

/-- **Quantitative Win₃ Reduction (Theorem 7)**:
`Pr[Win₃] ≤ Adv^CR_H + Adv^Bind_NIZK + Adv^Merkle_M + Adv^EUF-CMA_Sig`. -/
theorem succProbability_sapWin3Game_le
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) {sigBound : ℕ → ℕ → ℕ}
    (adv : SAPAdversary) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (Sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (Sig.sign keys.2 msg)).support →
      sig.length ≤ sigBound n msg.length) :
    Game.succProbability (ProbComp.eval (sapWin3Game H nizk M Sig Q adv n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (sapToCollisionFinder H nizk M Sig Q adv) n)) +
      Game.succProbability (ProbComp.eval (nizk.digestBindingGame
        (sapToDigestBreaker H nizk M Sig Q adv) n)) +
      Game.succProbability (ProbComp.eval (M.targetBindingGame
        (sapToMerkleBreaker H nizk M Sig Q adv) n)) +
      Game.succProbability (ProbComp.eval (Sig.eufCmaGame
        (sapToSigForger H nizk M Q sigBound adv) n)) := by
  have hmain : ProbComp.eval (sapWin3Game H nizk M Sig Q adv n) =
      (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
        PMF.pure (isWin3 H nizk M Sig s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2) := by
    simp only [sapWin3Game, pmf_norm]
  rw [hmain, eval_collisionGame_sapToCollisionFinder, eval_digestBindingGame_sapToDigestBreaker,
    eval_targetBindingGame_sapToMerkleBreaker, eval_eufCmaGame_sapToSigForger _ _ _ _ _ _ _ hbound]
  exact succProbability_bind_pure_le_add4 _ fun s hs hwin => by
    obtain ⟨hkLen, hinv⟩ := sapRunClosed_support_inv hs
    simpa only [hkLen] using win3_implies_four_bad hinv hwin

/-- **Theorem 7 (`Win₃` Reduction, Appendix A)**: under `HashFamily H`, `nizk.DigestBinding`,
`M.TargetBinding`, and `Sig.EUFCMA`, every oracle-PPT `SAPAdversary` wins `Win₃` only with
negligible probability. -/
theorem theorem_win3_reduction
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} (Q : SearchProtocol)
    (hH : HashFamily H) (hBind : nizk.DigestBinding) (hMerkle : M.TargetBinding)
    (hSig : Sig.EUFCMA) (adv : SAPAdversary) (hadv : IsOraclePPT encSAPOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (sapWin3Game H nizk M Sig Q adv n))) := by
  obtain ⟨sigBound, hsigBoundPoly, hsigBound⟩ := Sig.toSignatureScheme.exists_sign_length_bound
  have hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (Sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (Sig.sign keys.2 msg)).support →
      sig.length ≤ sigBound n msg.length := by
    simpa only [WordSignatureScheme.toSignatureScheme_keyGen,
      WordSignatureScheme.toSignatureScheme_sign] using hsigBound
  exact negligible_of_le
    ((((hH.collisionResistant.negligible _
          (isPPT_sapToCollisionFinder nizk M Sig Q hH.polyTime hH.length_eq hadv)).add
        (hBind.negligible _
          (isPPT_sapToDigestBreaker nizk M Sig Q hH.polyTime hH.length_eq hadv))).add
      (hMerkle.negligible _
        (isPPT_sapToMerkleBreaker nizk M Sig Q hH.polyTime hH.length_eq hadv))).add
      (hSig.negligible _
        (isOraclePPT_sapToSigForger nizk M Q hsigBoundPoly hH.polyTime hH.length_eq hadv)))
    (fun n => succProbability_sapWin3Game_le H nizk M Sig Q adv n (hbound n))

/-! ### Theorem 4: Composite SAP Security of Full SBPP -/

/-- **Quantitative Composite SAP Security Bound (Theorem 4 & Appendix A union bound)**:
at every security parameter `n`,
`Pr[Win₁ ∨ Win₂ ∨ Win₃] ≤ Adv^CR_H + Adv^Bind_NIZK + Adv^Merkle_M + Adv^EUF-CMA_Sig`. -/
theorem succProbability_sapGame_le
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol) {sigBound : ℕ → ℕ → ℕ}
    (adv : SAPAdversary) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (Sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (Sig.sign keys.2 msg)).support →
      sig.length ≤ sigBound n msg.length) :
    Game.succProbability (ProbComp.eval (sapGame H nizk M Sig Q adv n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (sapToCollisionFinder H nizk M Sig Q adv) n)) +
      Game.succProbability (ProbComp.eval (nizk.digestBindingGame
        (sapToDigestBreaker H nizk M Sig Q adv) n)) +
      Game.succProbability (ProbComp.eval (M.targetBindingGame
        (sapToMerkleBreaker H nizk M Sig Q adv) n)) +
      Game.succProbability (ProbComp.eval (Sig.eufCmaGame
        (sapToSigForger H nizk M Q sigBound adv) n)) := by
  have hmain : ProbComp.eval (sapGame H nizk M Sig Q adv n) =
      (ProbComp.eval (sapRunClosed H nizk M Sig Q adv n)).bind fun s =>
        PMF.pure (isSAPWin H nizk M Sig s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2) := by
    simp only [sapGame, pmf_norm]
  rw [hmain, eval_collisionGame_sapToCollisionFinder, eval_digestBindingGame_sapToDigestBreaker,
    eval_targetBindingGame_sapToMerkleBreaker, eval_eufCmaGame_sapToSigForger _ _ _ _ _ _ _ hbound]
  exact succProbability_bind_pure_le_add4 _ fun s hs hwin => by
    obtain ⟨hkLen, hinv⟩ := sapRunClosed_support_inv hs
    unfold isSAPWin at hwin
    simp only [Bool.or_eq_true] at hwin
    rcases hwin with (h1 | h2) | h3
    · rcases win1_implies_cr_or_bind hinv h1 with hcr | hbind
      · left; simpa only [hkLen] using hcr
      · right; left; exact hbind
    · right; right; left; exact win2_implies_merkle hinv h2
    · simpa only [hkLen] using win3_implies_four_bad hinv h3

/-- **Theorem 4 (SAP Security of Full SBPP, Section 5.8)**:
under collision resistance (`HashFamily H`), NIZK public-input digest binding
(`nizk.DigestBinding`), Merkle target-binding security (`M.TargetBinding`), and EUF-CMA security
of the receipt signature scheme (`Sig.EUFCMA`), every adaptive oracle-PPT adversary has negligible
winning probability `Pr[Win₁ ∨ Win₂ ∨ Win₃]` in the SAP Security Game. -/
theorem theorem_sap_security
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} (Q : SearchProtocol)
    (hH : HashFamily H) (hBind : nizk.DigestBinding) (hMerkle : M.TargetBinding)
    (hSig : Sig.EUFCMA) (adv : SAPAdversary) (hadv : IsOraclePPT encSAPOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (sapGame H nizk M Sig Q adv n))) := by
  obtain ⟨sigBound, hsigBoundPoly, hsigBound⟩ := Sig.toSignatureScheme.exists_sign_length_bound
  have hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (Sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (Sig.sign keys.2 msg)).support →
      sig.length ≤ sigBound n msg.length := by
    simpa only [WordSignatureScheme.toSignatureScheme_keyGen,
      WordSignatureScheme.toSignatureScheme_sign] using hsigBound
  exact negligible_of_le
    ((((hH.collisionResistant.negligible _
          (isPPT_sapToCollisionFinder nizk M Sig Q hH.polyTime hH.length_eq hadv)).add
        (hBind.negligible _
          (isPPT_sapToDigestBreaker nizk M Sig Q hH.polyTime hH.length_eq hadv))).add
      (hMerkle.negligible _
        (isPPT_sapToMerkleBreaker nizk M Sig Q hH.polyTime hH.length_eq hadv))).add
      (hSig.negligible _
        (isOraclePPT_sapToSigForger nizk M Q hsigBoundPoly hH.polyTime hH.length_eq hadv)))
    (fun n => succProbability_sapGame_le H nizk M Sig Q adv n (hbound n))

/-- **Theorem 4 concrete instantiation**: instantiating the Merkle commitment scheme with
`sbppMerkleScheme H`, Merkle target-binding is discharged directly from `HashFamily H`, so Full
SBPP achieves composite SAP security under only `HashFamily H`, `nizk.DigestBinding`, and
`Sig.EUFCMA`. -/
theorem theorem_sap_security_of_hashFamily
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme}
    {Sig : WordSignatureScheme} (Q : SearchProtocol)
    (hH : HashFamily H) (hBind : nizk.DigestBinding) (hSig : Sig.EUFCMA)
    (adv : SAPAdversary) (hadv : IsOraclePPT encSAPOutput adv) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (sapGame H nizk (sbppMerkleScheme H hH.polyTime hH.length_eq)
        Sig Q adv n))) :=
  theorem_sap_security Q hH hBind (sbppMerkleScheme_targetBinding_of_hashFamily hH) hSig adv hadv

end Papers.arxiv_2604_03902
