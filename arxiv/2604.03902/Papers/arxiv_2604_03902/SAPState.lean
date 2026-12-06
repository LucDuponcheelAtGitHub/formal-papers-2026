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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import Papers.arxiv_2604_03902.Protocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# SAP Security Game Data Structures, Encodings, and Request Decoders

This module defines the data structures, canonical Turing-machine encodings, polynomial-time
field projections, encoding length bounds, and total polynomial-time oracle request decoders for
the four-oracle **SAP Security Game** (`\label{def:sap-game}`, Section 5.8) of Yoshiyuki Ootani,
*Search-Bound Proximity Proofs: Binding Encrypted Geographic Search to Zero-Knowledge
Verification* (`arXiv:2604.03902`).

## Main definitions

* `Papers.arxiv_2604_03902.SearchProtocol`: encrypted geographic search index matching tokens
  `T` to candidate drop lists `R` in polynomial time.
* `Papers.arxiv_2604_03902.IssuedSession`: session metadata issued by `O_Issue`.
* `Papers.arxiv_2604_03902.ProofLogEntry`: honest proof transcript logged by `O_Prove`.
* `Papers.arxiv_2604_03902.SAPState`: append-only game state tracking issued sessions, searched
  sessions, honest proof log, and consumed session IDs.
* `Papers.arxiv_2604_03902.SAPOutput`: adversary output pair for online (`Win₁`/`Win₂`) and
  offline (`Win₃`) winning conditions.
* `Papers.arxiv_2604_03902.SAPOp`, `SAPAdversary`: four-oracle index type (`Fin 4`) and
  adaptive adversary signature.
* `Papers.arxiv_2604_03902.decIssueReq`, `decSearchReq`, `decProveReq`, `decVerifyReq`: total
  polynomial-time request decoders for `O_Issue`, `O_Search`, `O_Prove`, and `O_Verify`.

## Main results

* `Papers.arxiv_2604_03902.length_encSAPState_eq`, `length_encIssuedSession_bound`,
  `length_encProofLogEntry_bound`: explicit encoding length bounds for oracle resource analysis.
* `Papers.arxiv_2604_03902.length_decSearchReq_tokens_le`, `length_decProveReq_le`,
  `length_decVerifyReq_sid_le`: decoder output-length bounds in terms of raw query bit-length.
-/

public section

namespace Papers.arxiv_2604_03902

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Encrypted Search Index and Game Data Structures -/

/-- An encrypted geographic search protocol (e.g. GridSE) mapping opaque client search tokens `T`
to a list of matching candidate drop IDs `R` in polynomial time (Sections 2.1, 4.1, 5.1). -/
structure SearchProtocol where
  /-- Match opaque search tokens `T` against the server index, returning candidate drop IDs. -/
  matchTokens : List Bool → List (List Bool)
  /-- Token matching runs in deterministic polynomial time. -/
  matchTokens_polyTime : ComputableInPolyTime matchTokens encBits (encList encBits)

/-- Record of a freshly issued search session `(S, N, t_exp, pv, e)` before search execution
(step 2 of Section 4.1, `O_Issue` in Definition 5). -/
@[ext]
structure IssuedSession where
  /-- Fresh session ID `S`. -/
  sessionId : List Bool
  /-- Fresh session nonce `N`. -/
  nonce : List Bool
  /-- Session expiry timestamp `t_exp`. -/
  expiry : ℕ
  /-- Policy version `pv`. -/
  policyVersion : List Bool
  /-- Epoch `e`. -/
  epoch : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `IssuedSession`. -/
def encIssuedSession : IssuedSession ↪ List Bool :=
  encOfEquiv
    { toFun s := ((s.sessionId, s.nonce), (s.expiry, s.policyVersion, s.epoch))
      invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encBits encBits) (encPair encNat (encPair encBits encBits)))

section IssuedSessionPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encIssuedSession_fields_polyTime :
    ComputableInPolyTime
      (fun s : IssuedSession => ((s.sessionId, s.nonce), (s.expiry, s.policyVersion, s.epoch)))
      encIssuedSession
      (encPair (encPair encBits encBits) (encPair encNat (encPair encBits encBits))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `IssuedSession.sessionId` is polynomial-time. -/
@[fun_prop]
theorem encIssuedSession_sessionId_polyTime {f : γ → IssuedSession}
    (hf : ComputableInPolyTime f encIn encIssuedSession) :
    ComputableInPolyTime (fun a => (f a).sessionId) encIn encBits :=
  encIssuedSession_fields_polyTime.fst'.fst'.comp hf

/-- Reading `IssuedSession.nonce` is polynomial-time. -/
@[fun_prop]
theorem encIssuedSession_nonce_polyTime {f : γ → IssuedSession}
    (hf : ComputableInPolyTime f encIn encIssuedSession) :
    ComputableInPolyTime (fun a => (f a).nonce) encIn encBits :=
  encIssuedSession_fields_polyTime.fst'.snd'.comp hf

/-- Reading `IssuedSession.expiry` is polynomial-time. -/
@[fun_prop]
theorem encIssuedSession_expiry_polyTime {f : γ → IssuedSession}
    (hf : ComputableInPolyTime f encIn encIssuedSession) :
    ComputableInPolyTime (fun a => (f a).expiry) encIn encNat :=
  encIssuedSession_fields_polyTime.snd'.fst'.comp hf

/-- Reading `IssuedSession.policyVersion` is polynomial-time. -/
@[fun_prop]
theorem encIssuedSession_policyVersion_polyTime {f : γ → IssuedSession}
    (hf : ComputableInPolyTime f encIn encIssuedSession) :
    ComputableInPolyTime (fun a => (f a).policyVersion) encIn encBits :=
  encIssuedSession_fields_polyTime.snd'.snd'.fst'.comp hf

/-- Reading `IssuedSession.epoch` is polynomial-time. -/
@[fun_prop]
theorem encIssuedSession_epoch_polyTime {f : γ → IssuedSession}
    (hf : ComputableInPolyTime f encIn encIssuedSession) :
    ComputableInPolyTime (fun a => (f a).epoch) encIn encBits :=
  encIssuedSession_fields_polyTime.snd'.snd'.snd'.comp hf

/-- Constructing an `IssuedSession` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encIssuedSession_mk_polyTime {sid nonce pv e : γ → List Bool} {exp : γ → ℕ}
    (hsid : ComputableInPolyTime sid encIn encBits)
    (hn : ComputableInPolyTime nonce encIn encBits)
    (hexp : ComputableInPolyTime exp encIn encNat)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits) :
    ComputableInPolyTime (fun a => IssuedSession.mk (sid a) (nonce a) (exp a) (pv a) (e a))
      encIn encIssuedSession :=
  ComputableInPolyTime.of_enc_eq ((hsid.prod hn).prod (hexp.prod (hpv.prod he))) fun _ => rfl

end IssuedSessionPolyTime

/-- Encoding length bound for an `IssuedSession` whose fields are bounded by `n`. -/
theorem length_encIssuedSession_bound {n : ℕ} {s : IssuedSession}
    (h : s.sessionId.length = n ∧ s.nonce.length = n ∧
      s.policyVersion.length ≤ n ∧ s.epoch.length ≤ n ∧ (encNat s.expiry).length ≤ n) :
    (encIssuedSession s).length ≤ 20 * n + 20 := by
  simp only [encIssuedSession, encOfEquiv_apply, Equiv.coe_fn_mk, length_encPair, encBits_apply]
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  omega

/-- Log entry recording an honest proof produced by `O_Prove`, together with its public input and
originating authorization context `(D, pv, e, N, root)` (Definition 2 P3, Definition 5). -/
@[ext]
structure ProofLogEntry where
  /-- Honestly generated NIZK proof `π`. -/
  proof : List Bool
  /-- Public input committed by `π`. -/
  pub : PublicInput
  /-- Drop identifier `D`. -/
  dropId : List Bool
  /-- Policy version `pv`. -/
  policyVersion : List Bool
  /-- Epoch `e`. -/
  epoch : List Bool
  /-- Originating session nonce `N`. -/
  nonce : List Bool
  /-- Originating Merkle commitment `root(R)`. -/
  commitment : MerkleCommitment
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `ProofLogEntry`. -/
def encProofLogEntry : ProofLogEntry ↪ List Bool :=
  encOfEquiv
    { toFun e :=
        ((e.proof, e.pub, e.dropId),
         (e.policyVersion, e.epoch, e.nonce, e.commitment))
      invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encBits (encPair encPublicInput encBits))
      (encPair encBits (encPair encBits (encPair encBits encMerkleCommitment))))

section ProofLogEntryPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encProofLogEntry_fields_polyTime :
    ComputableInPolyTime
      (fun e : ProofLogEntry =>
        ((e.proof, e.pub, e.dropId),
         (e.policyVersion, e.epoch, e.nonce, e.commitment)))
      encProofLogEntry
      (encPair (encPair encBits (encPair encPublicInput encBits))
        (encPair encBits (encPair encBits (encPair encBits encMerkleCommitment)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `ProofLogEntry.proof` is polynomial-time. -/
@[fun_prop]
theorem encProofLogEntry_proof_polyTime {f : γ → ProofLogEntry}
    (hf : ComputableInPolyTime f encIn encProofLogEntry) :
    ComputableInPolyTime (fun a => (f a).proof) encIn encBits :=
  encProofLogEntry_fields_polyTime.fst'.fst'.comp hf

/-- Reading `ProofLogEntry.pub` is polynomial-time. -/
@[fun_prop]
theorem encProofLogEntry_pub_polyTime {f : γ → ProofLogEntry}
    (hf : ComputableInPolyTime f encIn encProofLogEntry) :
    ComputableInPolyTime (fun a => (f a).pub) encIn encPublicInput :=
  encProofLogEntry_fields_polyTime.fst'.snd'.fst'.comp hf

/-- Reading `ProofLogEntry.dropId` is polynomial-time. -/
@[fun_prop]
theorem encProofLogEntry_dropId_polyTime {f : γ → ProofLogEntry}
    (hf : ComputableInPolyTime f encIn encProofLogEntry) :
    ComputableInPolyTime (fun a => (f a).dropId) encIn encBits :=
  encProofLogEntry_fields_polyTime.fst'.snd'.snd'.comp hf

/-- Reading `ProofLogEntry.policyVersion` is polynomial-time. -/
@[fun_prop]
theorem encProofLogEntry_policyVersion_polyTime {f : γ → ProofLogEntry}
    (hf : ComputableInPolyTime f encIn encProofLogEntry) :
    ComputableInPolyTime (fun a => (f a).policyVersion) encIn encBits :=
  encProofLogEntry_fields_polyTime.snd'.fst'.comp hf

/-- Reading `ProofLogEntry.epoch` is polynomial-time. -/
@[fun_prop]
theorem encProofLogEntry_epoch_polyTime {f : γ → ProofLogEntry}
    (hf : ComputableInPolyTime f encIn encProofLogEntry) :
    ComputableInPolyTime (fun a => (f a).epoch) encIn encBits :=
  encProofLogEntry_fields_polyTime.snd'.snd'.fst'.comp hf

/-- Reading `ProofLogEntry.nonce` is polynomial-time. -/
@[fun_prop]
theorem encProofLogEntry_nonce_polyTime {f : γ → ProofLogEntry}
    (hf : ComputableInPolyTime f encIn encProofLogEntry) :
    ComputableInPolyTime (fun a => (f a).nonce) encIn encBits :=
  encProofLogEntry_fields_polyTime.snd'.snd'.snd'.fst'.comp hf

/-- Reading `ProofLogEntry.commitment` is polynomial-time. -/
@[fun_prop]
theorem encProofLogEntry_commitment_polyTime {f : γ → ProofLogEntry}
    (hf : ComputableInPolyTime f encIn encProofLogEntry) :
    ComputableInPolyTime (fun a => (f a).commitment) encIn encMerkleCommitment :=
  encProofLogEntry_fields_polyTime.snd'.snd'.snd'.snd'.comp hf

/-- Constructing a `ProofLogEntry` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encProofLogEntry_mk_polyTime {π d pv e n : γ → List Bool} {pub : γ → PublicInput}
    {comm : γ → MerkleCommitment}
    (hπ : ComputableInPolyTime π encIn encBits)
    (hpub : ComputableInPolyTime pub encIn encPublicInput)
    (hd : ComputableInPolyTime d encIn encBits)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hn : ComputableInPolyTime n encIn encBits)
    (hcomm : ComputableInPolyTime comm encIn encMerkleCommitment) :
    ComputableInPolyTime
      (fun a => ProofLogEntry.mk (π a) (pub a) (d a) (pv a) (e a) (n a) (comm a))
      encIn encProofLogEntry :=
  ComputableInPolyTime.of_enc_eq
    ((hπ.prod (hpub.prod hd)).prod (hpv.prod (he.prod (hn.prod hcomm)))) fun _ => rfl

end ProofLogEntryPolyTime

/-- Encoding length bound for a `ProofLogEntry`. -/
theorem length_encProofLogEntry_bound {n kLen : ℕ} {e : ProofLogEntry}
    (hpv : e.policyVersion.length ≤ n) (he : e.epoch.length ≤ n) (hn : e.nonce.length = n)
    (hcd : e.commitment.depth ≤ n) (hcr : e.commitment.rootHash.length = kLen) :
    (encProofLogEntry e).length ≤
      4 * e.proof.length + 8 * e.pub.geoParams.length + 4 * e.pub.challengeDigest.length +
      2 * e.dropId.length + 20 * n + 4 * kLen + 40 := by
  simp only [encProofLogEntry, encOfEquiv_apply, Equiv.coe_fn_mk, length_encPair, encBits_apply]
  have hpub := length_encPublicInput e.pub
  have hcomm := length_encMerkleCommitment e.commitment
  omega

/-- Append-only server and oracle transcript state for the SAP security game (Definition 5). -/
@[ext]
structure SAPState where
  /-- Sessions created by `O_Issue`. -/
  issued : List IssuedSession
  /-- Sessions that have completed `O_Search` (each with a signed receipt). -/
  searched : List SessionRecord
  /-- Honest proofs emitted by `O_Prove`. -/
  proofLog : List ProofLogEntry
  /-- Session IDs consumed by an accepted `O_Verify` call. -/
  consumedIds : List (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Initial empty SAP game state. -/
def SAPState.empty : SAPState := ⟨[], [], [], []⟩

/-- The initial empty state has no issued sessions. -/
@[simp] theorem SAPState.issued_empty : SAPState.empty.issued = [] := by rfl

/-- The initial empty state has no searched sessions. -/
@[simp] theorem SAPState.searched_empty : SAPState.empty.searched = [] := by rfl

/-- The initial empty state has an empty proof log. -/
@[simp] theorem SAPState.proofLog_empty : SAPState.empty.proofLog = [] := by rfl

/-- The initial empty state has no consumed session IDs. -/
@[simp] theorem SAPState.consumedIds_empty : SAPState.empty.consumedIds = [] := by rfl

/-- Canonical receipt payload signed for a searched session `s`. -/
def SessionRecord.receiptMsg (s : SessionRecord) : List Bool :=
  receiptPayload s.sessionId s.nonce s.expiry (encodeCommitment s.commitment)
    s.mode s.policyVersion s.epoch

/-- Receipt payload of an explicitly constructed `SessionRecord`. -/
@[simp] theorem SessionRecord.receiptMsg_mk (sid nonce : List Bool) (exp : ℕ)
    (pv e m : List Bool) (R : List (List Bool)) (c : MerkleCommitment) (f : Bool) :
    (SessionRecord.mk sid nonce exp pv e m R c f).receiptMsg =
      receiptPayload sid nonce exp (encodeCommitment c) m pv e := by rfl

/-- Computing `SessionRecord.receiptMsg` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_sessionRecord_receiptMsg {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → SessionRecord} (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).receiptMsg) encIn encBits :=
  computableInPolyTime_receiptPayload
    (encSessionRecord_sessionId_polyTime hf)
    (encSessionRecord_nonce_polyTime hf)
    (encSessionRecord_expiry_polyTime hf)
    (computableInPolyTime_encodeCommitment (encSessionRecord_commitment_polyTime hf))
    (encSessionRecord_mode_polyTime hf)
    (encSessionRecord_policyVersion_polyTime hf)
    (encSessionRecord_epoch_polyTime hf)

/-- Exact list of receipt messages signed by `O_Search` during a game execution. -/
def SAPState.signedReceipts (st : SAPState) : List (List Bool) :=
  st.searched.map SessionRecord.receiptMsg

/-- The initial empty state has no signed receipts. -/
@[simp] theorem SAPState.signedReceipts_empty : SAPState.empty.signedReceipts = [] := by rfl

/-- Signed receipts of an explicitly constructed `SAPState`. -/
@[simp] theorem SAPState.signedReceipts_mk (iss : List IssuedSession) (sea : List SessionRecord)
    (log : List ProofLogEntry) (cons : List (List Bool)) :
    (SAPState.mk iss sea log cons).signedReceipts = sea.map SessionRecord.receiptMsg := by rfl

/-- Membership characterization for `SAPState.signedReceipts`. -/
theorem SAPState.mem_signedReceipts_iff {st : SAPState} {msg : List Bool} :
    msg ∈ st.signedReceipts ↔ ∃ s ∈ st.searched, s.receiptMsg = msg :=
  List.mem_map

/-- If a searched session's signed receipt payload equals a `SignedReceipt`'s payload, then every
bound field (`sessionId`, `nonce`, `expiry`, `commitment`, `mode`, `policyVersion`, `epoch`)
agrees identically. -/
theorem SessionRecord.fields_eq_of_receiptMsg_eq_payload {s : SessionRecord} {r : SignedReceipt}
    (h : s.receiptMsg = r.payload) :
    s.sessionId = r.sessionId ∧ s.nonce = r.nonce ∧ s.expiry = r.expiry ∧
      s.commitment = r.commitment ∧ s.mode = r.mode ∧
      s.policyVersion = r.policyVersion ∧ s.epoch = r.epoch := by
  have hr : r.payload = receiptPayload r.sessionId r.nonce r.expiry (encodeCommitment r.commitment)
      r.mode r.policyVersion r.epoch := by
    cases r; exact SignedReceipt.payload_mk _ _ _ _ _ _ _ _
  rw [SessionRecord.receiptMsg, hr] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := receiptPayload_injective h
  exact ⟨h1, h2, h3, encodeCommitment_injective h4, h5, h6, h7⟩

/-- Canonical bit-string encoding of `SAPState`. -/
def encSAPState : SAPState ↪ List Bool :=
  encOfEquiv
    { toFun st := ((st.issued, st.searched), (st.proofLog, st.consumedIds))
      invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair (encList encIssuedSession) (encList encSessionRecord))
      (encPair (encList encProofLogEntry) (encList encBits)))

section SAPStatePolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encSAPState_fields_polyTime :
    ComputableInPolyTime
      (fun st : SAPState => ((st.issued, st.searched), (st.proofLog, st.consumedIds)))
      encSAPState
      (encPair (encPair (encList encIssuedSession) (encList encSessionRecord))
        (encPair (encList encProofLogEntry) (encList encBits))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `SAPState.issued` is polynomial-time. -/
@[fun_prop]
theorem encSAPState_issued_polyTime {f : γ → SAPState}
    (hf : ComputableInPolyTime f encIn encSAPState) :
    ComputableInPolyTime (fun a => (f a).issued) encIn (encList encIssuedSession) :=
  encSAPState_fields_polyTime.fst'.fst'.comp hf

/-- Reading `SAPState.searched` is polynomial-time. -/
@[fun_prop]
theorem encSAPState_searched_polyTime {f : γ → SAPState}
    (hf : ComputableInPolyTime f encIn encSAPState) :
    ComputableInPolyTime (fun a => (f a).searched) encIn (encList encSessionRecord) :=
  encSAPState_fields_polyTime.fst'.snd'.comp hf

/-- Reading `SAPState.proofLog` is polynomial-time. -/
@[fun_prop]
theorem encSAPState_proofLog_polyTime {f : γ → SAPState}
    (hf : ComputableInPolyTime f encIn encSAPState) :
    ComputableInPolyTime (fun a => (f a).proofLog) encIn (encList encProofLogEntry) :=
  encSAPState_fields_polyTime.snd'.fst'.comp hf

/-- Reading `SAPState.consumedIds` is polynomial-time. -/
@[fun_prop]
theorem encSAPState_consumedIds_polyTime {f : γ → SAPState}
    (hf : ComputableInPolyTime f encIn encSAPState) :
    ComputableInPolyTime (fun a => (f a).consumedIds) encIn (encList encBits) :=
  encSAPState_fields_polyTime.snd'.snd'.comp hf

/-- Constructing a `SAPState` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encSAPState_mk_polyTime
    {iss : γ → List IssuedSession} {sea : γ → List SessionRecord}
    {log : γ → List ProofLogEntry} {cons : γ → List (List Bool)}
    (hiss : ComputableInPolyTime iss encIn (encList encIssuedSession))
    (hsea : ComputableInPolyTime sea encIn (encList encSessionRecord))
    (hlog : ComputableInPolyTime log encIn (encList encProofLogEntry))
    (hcons : ComputableInPolyTime cons encIn (encList encBits)) :
    ComputableInPolyTime (fun a => SAPState.mk (iss a) (sea a) (log a) (cons a))
      encIn encSAPState :=
  ComputableInPolyTime.of_enc_eq ((hiss.prod hsea).prod (hlog.prod hcons)) fun _ => rfl

end SAPStatePolyTime

/-- Exact encoding bit-length of `encSAPState st`. -/
theorem length_encSAPState_eq (st : SAPState) :
    (encSAPState st).length =
      2 * (2 * (encList encIssuedSession st.issued).length + 1 +
            (encList encSessionRecord st.searched).length) + 1 +
      (2 * (encList encProofLogEntry st.proofLog).length + 1 +
            (encList encBits st.consumedIds).length) := by
  simp only [encSAPState, encOfEquiv_apply, Equiv.coe_fn_mk, length_encPair]

/-- Output produced by an adversary at the end of the SAP Security Game (Definition 5):
a target online submission `(targetSessionId, targetTime, onlineTranscript)` for `Win₁`/`Win₂`
and a candidate offline audit record `auditTranscript` for `Win₃`. -/
@[ext]
structure SAPOutput where
  /-- Target session ID `S` for `Win₁` / `Win₂`. -/
  targetSessionId : List Bool
  /-- Target verification timestamp for `Win₁` / `Win₂`. -/
  targetTime : ℕ
  /-- Submitted Full SBPP online transcript `τ` for `Win₁` / `Win₂`. -/
  onlineTranscript : FullTranscript
  /-- Submitted offline audit transcript `τ*_audit` for `Win₃`. -/
  auditTranscript : AuditTranscript
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `SAPOutput`. -/
def encSAPOutput : SAPOutput ↪ List Bool :=
  encOfEquiv
    { toFun o := ((o.targetSessionId, o.targetTime), (o.onlineTranscript, o.auditTranscript))
      invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encBits encNat) (encPair encFullTranscript encAuditTranscript))

section SAPOutputPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encSAPOutput_fields_polyTime :
    ComputableInPolyTime
      (fun o : SAPOutput =>
        ((o.targetSessionId, o.targetTime), (o.onlineTranscript, o.auditTranscript)))
      encSAPOutput
      (encPair (encPair encBits encNat) (encPair encFullTranscript encAuditTranscript)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `SAPOutput.targetSessionId` is polynomial-time. -/
@[fun_prop]
theorem encSAPOutput_targetSessionId_polyTime {f : γ → SAPOutput}
    (hf : ComputableInPolyTime f encIn encSAPOutput) :
    ComputableInPolyTime (fun a => (f a).targetSessionId) encIn encBits :=
  encSAPOutput_fields_polyTime.fst'.fst'.comp hf

/-- Reading `SAPOutput.targetTime` is polynomial-time. -/
@[fun_prop]
theorem encSAPOutput_targetTime_polyTime {f : γ → SAPOutput}
    (hf : ComputableInPolyTime f encIn encSAPOutput) :
    ComputableInPolyTime (fun a => (f a).targetTime) encIn encNat :=
  encSAPOutput_fields_polyTime.fst'.snd'.comp hf

/-- Reading `SAPOutput.onlineTranscript` is polynomial-time. -/
@[fun_prop]
theorem encSAPOutput_onlineTranscript_polyTime {f : γ → SAPOutput}
    (hf : ComputableInPolyTime f encIn encSAPOutput) :
    ComputableInPolyTime (fun a => (f a).onlineTranscript) encIn encFullTranscript :=
  encSAPOutput_fields_polyTime.snd'.fst'.comp hf

/-- Reading `SAPOutput.auditTranscript` is polynomial-time. -/
@[fun_prop]
theorem encSAPOutput_auditTranscript_polyTime {f : γ → SAPOutput}
    (hf : ComputableInPolyTime f encIn encSAPOutput) :
    ComputableInPolyTime (fun a => (f a).auditTranscript) encIn encAuditTranscript :=
  encSAPOutput_fields_polyTime.snd'.snd'.comp hf

/-- Constructing a `SAPOutput` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encSAPOutput_mk_polyTime
    {tid : γ → List Bool} {t : γ → ℕ} {onl : γ → FullTranscript} {aud : γ → AuditTranscript}
    (htid : ComputableInPolyTime tid encIn encBits)
    (ht : ComputableInPolyTime t encIn encNat)
    (honl : ComputableInPolyTime onl encIn encFullTranscript)
    (haud : ComputableInPolyTime aud encIn encAuditTranscript) :
    ComputableInPolyTime (fun a => SAPOutput.mk (tid a) (t a) (onl a) (aud a))
      encIn encSAPOutput :=
  ComputableInPolyTime.of_enc_eq ((htid.prod ht).prod (honl.prod haud)) fun _ => rfl

end SAPOutputPolyTime

/-- Oracle operation indices for the four SAP oracles (`O_Issue`, `O_Search`, `O_Prove`,
`O_Verify`) in Definition 5 (`def:sap-game`). -/
abbrev SAPOp := Fin 4

/-- `O_Issue` oracle operation index. -/
def sapOpIssue : SAPOp := 0

/-- `O_Search` oracle operation index. -/
def sapOpSearch : SAPOp := 1

/-- `O_Prove` oracle operation index. -/
def sapOpProve : SAPOp := 2

/-- `O_Verify` oracle operation index. -/
def sapOpVerify : SAPOp := 3

/-- Adaptive adversary in the SAP Security Game (Definition 5): receives `(n, enc (k, crs, pk))`,
interacts adaptively with `O_Issue`, `O_Search`, `O_Prove`, and `O_Verify`, and outputs a
`SAPOutput`. -/
abbrev SAPAdversary := ℕ → List Bool → WordOracleComp SAPOp SAPOutput

/-- Public parameter encoding passed to a `SAPAdversary`: `(k, (crs, pk))`. -/
def encodeSAPPublicParams (k crs pk : List Bool) : List Bool :=
  encPair encBits (encPair encBits encBits) (k, (crs, pk))

/-- Computing `encodeSAPPublicParams` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_encodeSAPPublicParams {γ : Type} {encIn : γ ↪ List Bool}
    {k crs pk : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encBits)
    (hcrs : ComputableInPolyTime crs encIn encBits)
    (hpk : ComputableInPolyTime pk encIn encBits) :
    ComputableInPolyTime (fun a => encodeSAPPublicParams (k a) (crs a) (pk a)) encIn encBits :=
  (hk.prod (hcrs.prod hpk)).encoding_comp

/-- Total polynomial-time decoder for `encodeSAPPublicParams`. -/
def decSAPPublicParams : Decoder (encPair encBits (encPair encBits encBits)) :=
  Decoder.pair .bits (Decoder.pair .bits .bits)

/-- Decoding `encodeSAPPublicParams k crs pk` recovers `(k, (crs, pk))`. -/
@[simp]
theorem decode_encodeSAPPublicParams (k crs pk : List Bool) :
    decSAPPublicParams.decode (encodeSAPPublicParams k crs pk) = (k, (crs, pk)) := by
  simpa only [encodeSAPPublicParams] using decSAPPublicParams.decode_enc (k, (crs, pk))

/-! ### Total Polynomial-Time Request Decoders -/

/-- Decoder for `O_Issue` requests `(policyVersion, (epoch, expiry))`. -/
def decIssueReq : Decoder (encPair encBits (encPair encBits encNat)) :=
  Decoder.pair .bits (Decoder.pair .bits .nat)

/-- Decoder for `O_Search` requests `(sessionId, (mode, tokens))`. -/
def decSearchReq : Decoder (encPair encBits (encPair encBits encBits)) :=
  Decoder.pair .bits (Decoder.pair .bits .bits)

/-- Decoder for `O_Prove` requests `(sessionId, (dropId, (geoParams, witness)))`. -/
def decProveReq : Decoder (encPair encBits (encPair encBits (encPair encBits encBits))) :=
  Decoder.pair .bits (Decoder.pair .bits (Decoder.pair .bits .bits))

/-- Decoder for `O_Verify` requests `(sessionId, (now, transcript))`. -/
def decVerifyReq : Decoder (encPair encBits (encPair encNat encFullTranscript)) :=
  Decoder.pair .bits (Decoder.pair .nat decFullTranscript)

private theorem length_unframe_le_local : ∀ u : List Bool, (unframe u).length ≤ u.length
  | [] => by simp [unframe]
  | false :: _ => by simp [unframe]
  | [true] => by simp [unframe]
  | true :: _ :: r2 => by
    have h := length_unframe_le_local r2
    simp only [unframe, List.length_cons]
    omega

/-- Decoded search tokens never exceed the raw `O_Search` query length. -/
theorem length_decSearchReq_tokens_le (w : List Bool) :
    (decSearchReq.decode w).2.2.length ≤ w.length := by
  simp only [decSearchReq, Decoder.pair, Decoder.bits, id_eq]
  exact (length_dropFrame_le _).trans (length_dropFrame_le _)

/-- Decoded `O_Prove` drop ID, geographic parameters, and witness each have length at most the raw
query length. -/
theorem length_decProveReq_le (w : List Bool) :
    (decProveReq.decode w).2.1.length ≤ w.length ∧
    (decProveReq.decode w).2.2.1.length ≤ w.length ∧
    (decProveReq.decode w).2.2.2.length ≤ w.length := by
  simp only [decProveReq, Decoder.pair, Decoder.bits, id_eq]
  refine ⟨(length_unframe_le_local _).trans (length_dropFrame_le _),
    (length_unframe_le_local _).trans ((length_dropFrame_le _).trans (length_dropFrame_le _)),
    (length_dropFrame_le _).trans ((length_dropFrame_le _).trans (length_dropFrame_le _))⟩

/-- Decoded `O_Verify` session ID never exceeds the raw query length. -/
theorem length_decVerifyReq_sid_le (w : List Bool) :
    (decVerifyReq.decode w).1.length ≤ w.length := by
  simp only [decVerifyReq, Decoder.pair, Decoder.bits, id_eq]
  exact length_unframe_le_local w

end Papers.arxiv_2604_03902
