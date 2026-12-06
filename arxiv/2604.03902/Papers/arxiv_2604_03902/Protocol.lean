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

public import Papers.arxiv_2604_03902.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# SBPP Verification Algorithms, Offline Audit, Completeness, and Fault Localization

This module formalizes the Core SBPP verifier, Full SBPP verifier, receipt-backed offline audit
algorithm, completeness properties, session consumption replay defense (A5), and property-level
fault localization (contrasted with the opaque internalized-token baseline V8) from Yoshiyuki
Ootani, *Search-Bound Proximity Proofs: Binding Encrypted Geographic Search to Zero-Knowledge
Verification* (`arXiv:2604.03902`, Sections 4.1–4.7, 5.5, 5.7, 6.3, 7.2, Table 2, and Appendix A).

## Main definitions

* `Papers.arxiv_2604_03902.verifyCore`: Core SBPP verification (Section 5.5).
* `Papers.arxiv_2604_03902.verifyFull`: Full SBPP verification with Merkle witness check
  (Section 5.7).
* `Papers.arxiv_2604_03902.verifyAudit`: stateless five-step offline audit verifier
  (Section 4.7, Appendix A).
* `Papers.arxiv_2604_03902.SessionRecord.consume`: one-time session consumption transition
  (Section 4.2).
* `Papers.arxiv_2604_03902.AuditDiagnosis`, `diagnoseAudit`: property-level audit fault
  diagnostics (Section 6.3, Section 7.2, Table 2).
* `Papers.arxiv_2604_03902.V8Diagnosis`, `diagnoseV8`: opaque internalized-token-hash audit
  baseline V8 (Section 7.2, Table 2).

## Main results

* `Papers.arxiv_2604_03902.verifyCore_honest`, `verifyFull_honest`, `verifyAudit_honest`:
  completeness of Core SBPP, Full SBPP, and offline audit.
* `Papers.arxiv_2604_03902.verifyCore_consume_eq_false`, `verifyFull_consume_eq_false`,
  `verifyCore_expired`, `verifyFull_expired`: session consumption and TTL expiry enforce A5
  delayed-replay prevention.
* `Papers.arxiv_2604_03902.diagnoseAudit_eq_ok_iff`, `diagnoseAudit_forged_signature`,
  `diagnoseAudit_nonce_mismatch`, `diagnoseAudit_merkle_failure`, `diagnoseV8_undifferentiated`:
  property-level fault localization of Full SBPP versus undifferentiated hash mismatch in V8.
* `Papers.arxiv_2604_03902.computableInPolyTime_verifyCore`, `computableInPolyTime_verifyFull`,
  `computableInPolyTime_verifyAudit`: polynomial-time verification certificates.
-/

public section

namespace Papers.arxiv_2604_03902

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### Core and Full SBPP Online Verification -/

/-- **Core SBPP Verification** (`Verify_core(S, τ)`, Definition in Section 5.5):
accepts transcript `τ = (π, pub, D)` under session `session` at timestamp `now` iff:
(i) `session` is unconsumed and non-expired (`now ≤ session.expiry`);
(ii) `τ.pub.challengeDigest = cd_core(session, D)`;
(iii) `π` is a valid NIZK proof over `τ.pub`. -/
def verifyCore (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (session : SessionRecord) (now : ℕ) (τ : CoreTranscript) : Bool :=
  !session.consumed &&
    decide (now ≤ session.expiry) &&
    (τ.pub.challengeDigest ==
      coreDigest H k τ.dropId session.policyVersion session.epoch session.nonce) &&
    nizk.verify crs τ.pub τ.proof

/-- Propositional characterization of `verifyCore`. -/
theorem verifyCore_eq_true_iff (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (session : SessionRecord) (now : ℕ) (τ : CoreTranscript) :
    verifyCore H nizk k crs session now τ = true ↔
      session.consumed = false ∧
        now ≤ session.expiry ∧
        τ.pub.challengeDigest =
          coreDigest H k τ.dropId session.policyVersion session.epoch session.nonce ∧
        nizk.verify crs τ.pub τ.proof = true := by
  simp only [verifyCore, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, and_assoc]

/-- **Full SBPP Verification** (`Verify_full(S, τ)`, Definition in Section 5.7):
extends Core verification (with `cd_full` embedding `session.commitment`) by checking:
(iv) the Merkle membership witness `τ.merkleWitness` for `τ.dropId` verifies against
`session.commitment`. -/
def verifyFull (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (k crs : List Bool) (session : SessionRecord) (now : ℕ)
    (τ : FullTranscript) : Bool :=
  !session.consumed &&
    decide (now ≤ session.expiry) &&
    (τ.pub.challengeDigest ==
      fullDigest H k τ.dropId session.policyVersion session.epoch session.nonce
        (encodeCommitment session.commitment)) &&
    nizk.verify crs τ.pub τ.proof &&
    M.verify k session.commitment τ.dropId τ.merkleWitness

/-- Propositional characterization of `verifyFull`. -/
theorem verifyFull_eq_true_iff (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (k crs : List Bool) (session : SessionRecord) (now : ℕ)
    (τ : FullTranscript) :
    verifyFull H nizk M k crs session now τ = true ↔
      session.consumed = false ∧
        now ≤ session.expiry ∧
        τ.pub.challengeDigest =
          fullDigest H k τ.dropId session.policyVersion session.epoch session.nonce
            (encodeCommitment session.commitment) ∧
        nizk.verify crs τ.pub τ.proof = true ∧
        M.verify k session.commitment τ.dropId τ.merkleWitness = true := by
  simp only [verifyFull, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, and_assoc]

/-- **Stateless Offline Audit Algorithm** (`Audit(π, pub, D, mp, ρ)`, Section 4.7 and Appendix A):
verifies an audit record without any live server session state via five checks:
(1) verify server signature on receipt `ρ`;
(2) extract `(nonce, commitment, pv, epoch)` from `ρ`;
(3) recompute `cd' = H(LP("SBPP-v1", D, pv, e, N, root))` and check `pub[7] = cd'`;
(4) verify Merkle witness `mp` for `D` against `commitment`;
(5) verify NIZK proof `π` over `pub`. -/
def verifyAudit (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    (k crs pk : List Bool) (τ : AuditTranscript) : Bool :=
  Sig.verify pk τ.receipt.payload τ.receipt.signature &&
    (τ.pub.challengeDigest ==
      fullDigest H k τ.dropId τ.receipt.policyVersion τ.receipt.epoch τ.receipt.nonce
        (encodeCommitment τ.receipt.commitment)) &&
    M.verify k τ.receipt.commitment τ.dropId τ.merkleWitness &&
    nizk.verify crs τ.pub τ.proof

/-- Propositional characterization of `verifyAudit`. -/
theorem verifyAudit_eq_true_iff (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    (k crs pk : List Bool) (τ : AuditTranscript) :
    verifyAudit H nizk M Sig k crs pk τ = true ↔
      Sig.verify pk τ.receipt.payload τ.receipt.signature = true ∧
        τ.pub.challengeDigest =
          fullDigest H k τ.dropId τ.receipt.policyVersion τ.receipt.epoch τ.receipt.nonce
            (encodeCommitment τ.receipt.commitment) ∧
        M.verify k τ.receipt.commitment τ.dropId τ.merkleWitness = true ∧
        nizk.verify crs τ.pub τ.proof = true := by
  simp only [verifyAudit, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-! ### Completeness and Replay Defense (A5) -/

/-- Consume a session after a successful proof verification (Section 4.2). -/
def SessionRecord.consume (s : SessionRecord) : SessionRecord :=
  { s with consumed := true }

/-- **Session consumption prevents replay in Core SBPP (A5)**: once a session is consumed,
`verifyCore` rejects every transcript. -/
theorem verifyCore_consume_eq_false (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (session : SessionRecord) (now : ℕ) (τ : CoreTranscript) :
    verifyCore H nizk k crs session.consume now τ = false := by
  simp only [verifyCore, SessionRecord.consume, Bool.not_true, Bool.false_and]

/-- **Session consumption prevents replay in Full SBPP (A5)**: once a session is consumed,
`verifyFull` rejects every transcript. -/
theorem verifyFull_consume_eq_false (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (k crs : List Bool) (session : SessionRecord) (now : ℕ)
    (τ : FullTranscript) :
    verifyFull H nizk M k crs session.consume now τ = false := by
  simp only [verifyFull, SessionRecord.consume, Bool.not_true, Bool.false_and]

/-- **Session expiry prevents delayed replay in Core SBPP (A5)**: an expired session
(`session.expiry < now`) rejects every transcript. -/
theorem verifyCore_expired (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (session : SessionRecord) (now : ℕ) (τ : CoreTranscript)
    (hexp : session.expiry < now) :
    verifyCore H nizk k crs session now τ = false := by
  have hnot : ¬ now ≤ session.expiry := Nat.not_le_of_lt hexp
  simp only [verifyCore, decide_eq_false hnot, Bool.and_false, Bool.false_and]

/-- **Session expiry prevents delayed replay in Full SBPP (A5)**: an expired session
(`session.expiry < now`) rejects every transcript. -/
theorem verifyFull_expired (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (k crs : List Bool) (session : SessionRecord) (now : ℕ)
    (τ : FullTranscript) (hexp : session.expiry < now) :
    verifyFull H nizk M k crs session now τ = false := by
  have hnot : ¬ now ≤ session.expiry := Nat.not_le_of_lt hexp
  simp only [verifyFull, decide_eq_false hnot, Bool.and_false, Bool.false_and]

/-- **Core SBPP completeness**: an honest proximity proof whose challenge digest equals
`cd_core(session, D)` is accepted under any valid, unconsumed, non-expired session. -/
theorem verifyCore_honest (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    {n : ℕ} {k crs geo w D π : List Bool} {session : SessionRecord} {now : ℕ}
    (hcrs : crs ∈ (ProbComp.eval (nizk.setup n)).support)
    (hcons : session.consumed = false) (htime : now ≤ session.expiry)
    (hrel : nizk.relation geo w = true)
    (hπ : π ∈ (ProbComp.eval (nizk.prove crs
      ⟨geo, coreDigest H k D session.policyVersion session.epoch session.nonce⟩ w)).support) :
    verifyCore H nizk k crs session now
      ⟨π, ⟨geo, coreDigest H k D session.policyVersion session.epoch session.nonce⟩, D⟩ = true := by
  rw [verifyCore_eq_true_iff]
  exact ⟨hcons, htime, rfl, nizk.complete n crs hcrs _ w hrel π hπ⟩

/-- **Full SBPP completeness**: an honest proximity proof with `cd_full(session, D)` and an honest
Merkle witness for `D ∈ session.resultSet` is accepted under any valid, unconsumed, non-expired
session whose commitment matches `M.commit k session.resultSet`. -/
theorem verifyFull_honest (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme)
    {n : ℕ} {k crs geo w D π : List Bool} {session : SessionRecord} {now : ℕ}
    (hcrs : crs ∈ (ProbComp.eval (nizk.setup n)).support)
    (hcons : session.consumed = false) (htime : now ≤ session.expiry)
    (hcomm : session.commitment = M.commit k session.resultSet)
    (hmem : D ∈ session.resultSet)
    (hrel : nizk.relation geo w = true)
    (hπ : π ∈ (ProbComp.eval (nizk.prove crs
      ⟨geo, fullDigest H k D session.policyVersion session.epoch session.nonce
        (encodeCommitment session.commitment)⟩ w)).support) :
    verifyFull H nizk M k crs session now
      ⟨π, ⟨geo, fullDigest H k D session.policyVersion session.epoch session.nonce
        (encodeCommitment session.commitment)⟩, D, M.prove k session.resultSet D⟩ = true := by
  rw [verifyFull_eq_true_iff]
  refine ⟨hcons, htime, rfl, nizk.complete n crs hcrs _ w hrel π hπ, ?_⟩
  rw [hcomm]
  exact M.complete k session.resultSet D hmem

/-- **Offline audit completeness**: an honest Full SBPP proof, honest Merkle membership witness for
`D ∈ R`, and honest server-signed receipt pass `verifyAudit` independently of any live session
state (Section 4.7). -/
theorem verifyAudit_honest (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    {n : ℕ} {k crs pk sk geo w D π sig : List Bool}
    {sid nonce mode pv epoch : List Bool} {expiry : ℕ} {R : List (List Bool)}
    (hcrs : crs ∈ (ProbComp.eval (nizk.setup n)).support)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (Sig.keyGen n)).support)
    (hmem : D ∈ R) (hrel : nizk.relation geo w = true)
    (hsig : sig ∈ (ProbComp.eval (Sig.sign sk
      (receiptPayload sid nonce expiry (encodeCommitment (M.commit k R)) mode pv epoch))).support)
    (hπ : π ∈ (ProbComp.eval (nizk.prove crs
      ⟨geo, fullDigest H k D pv epoch nonce (encodeCommitment (M.commit k R))⟩ w)).support) :
    let receipt : SignedReceipt :=
      ⟨sid, nonce, expiry, M.commit k R, mode, pv, epoch, sig⟩
    verifyAudit H nizk M Sig k crs pk
      ⟨π, ⟨geo, fullDigest H k D pv epoch nonce (encodeCommitment (M.commit k R))⟩,
        D, M.prove k R D, receipt⟩ = true := by
  dsimp only
  rw [verifyAudit_eq_true_iff, SignedReceipt.payload_mk]
  refine ⟨Sig.verify_sign n pk sk hkeys _ sig hsig, rfl, M.complete k R D hmem,
    nizk.complete n crs hcrs _ w hrel π hπ⟩

/-! ### Property-Level Fault Localization vs. Opaque Token Hash (V8, Table 2) -/

/-- Fine-grained audit diagnostic outcome for Full SBPP, mapping each verification stage to a
distinct failure mode (Section 6.3, Section 7.2, Table 2). -/
inductive AuditDiagnosis
  /-- All four audit checks passed. -/
  | ok
  /-- Receipt signature check failed (fabricated context / P3 violation). -/
  | signatureInvalid
  /-- Recomputed challenge digest disagrees with `pub[7]` (session rebinding / A1–A2). -/
  | digestMismatch
  /-- Merkle membership witness failed against committed root (result-set escape / A4b). -/
  | merkleInvalid
  /-- NIZK proximity proof verification failed. -/
  | proofInvalid
  deriving DecidableEq, Repr, Inhabited

/-- Diagnostic offline auditor for Full SBPP returning property-level fault localization
(Section 6.3, Section 7.2, Table 2). -/
def diagnoseAudit (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    (k crs pk : List Bool) (τ : AuditTranscript) : AuditDiagnosis :=
  if !Sig.verify pk τ.receipt.payload τ.receipt.signature then
    .signatureInvalid
  else if τ.pub.challengeDigest !=
      fullDigest H k τ.dropId τ.receipt.policyVersion τ.receipt.epoch τ.receipt.nonce
        (encodeCommitment τ.receipt.commitment) then
    .digestMismatch
  else if !M.verify k τ.receipt.commitment τ.dropId τ.merkleWitness then
    .merkleInvalid
  else if !nizk.verify crs τ.pub τ.proof then
    .proofInvalid
  else
    .ok

/-- `diagnoseAudit` returns `.ok` iff `verifyAudit` accepts. -/
theorem diagnoseAudit_eq_ok_iff (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    (k crs pk : List Bool) (τ : AuditTranscript) :
    diagnoseAudit H nizk M Sig k crs pk τ = .ok ↔
      verifyAudit H nizk M Sig k crs pk τ = true := by
  unfold diagnoseAudit
  rw [verifyAudit_eq_true_iff]
  by_cases h1 : Sig.verify pk τ.receipt.payload τ.receipt.signature = true
  · by_cases h2 : τ.pub.challengeDigest =
        fullDigest H k τ.dropId τ.receipt.policyVersion τ.receipt.epoch τ.receipt.nonce
          (encodeCommitment τ.receipt.commitment)
    · by_cases h3 : M.verify k τ.receipt.commitment τ.dropId τ.merkleWitness = true
      · by_cases h4 : nizk.verify crs τ.pub τ.proof = true
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-- **Fault localization — fabricated context (P3)**: when the receipt signature fails verification,
`diagnoseAudit` isolates `.signatureInvalid`. -/
theorem diagnoseAudit_forged_signature (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    (k crs pk : List Bool) (τ : AuditTranscript)
    (hbadSig : Sig.verify pk τ.receipt.payload τ.receipt.signature = false) :
    diagnoseAudit H nizk M Sig k crs pk τ = .signatureInvalid := by
  simp [diagnoseAudit, hbadSig]

/-- **Fault localization — session rebinding (A1/A2)**: when the receipt signature is valid but the
proof's committed `pub[7]` disagrees with the digest recomputed from the receipt, `diagnoseAudit`
isolates `.digestMismatch`. -/
theorem diagnoseAudit_nonce_mismatch (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    (k crs pk : List Bool) (τ : AuditTranscript)
    (hsig : Sig.verify pk τ.receipt.payload τ.receipt.signature = true)
    (hdig : τ.pub.challengeDigest ≠
      fullDigest H k τ.dropId τ.receipt.policyVersion τ.receipt.epoch τ.receipt.nonce
        (encodeCommitment τ.receipt.commitment)) :
    diagnoseAudit H nizk M Sig k crs pk τ = .digestMismatch := by
  simp [diagnoseAudit, hsig, hdig]

/-- **Fault localization — result-set escape (A4b)**: when receipt signature and digest match but
the Merkle witness fails verification, `diagnoseAudit` isolates `.merkleInvalid`. -/
theorem diagnoseAudit_merkle_failure (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    (k crs pk : List Bool) (τ : AuditTranscript)
    (hsig : Sig.verify pk τ.receipt.payload τ.receipt.signature = true)
    (hdig : τ.pub.challengeDigest =
      fullDigest H k τ.dropId τ.receipt.policyVersion τ.receipt.epoch τ.receipt.nonce
        (encodeCommitment τ.receipt.commitment))
    (hmerkle : M.verify k τ.receipt.commitment τ.dropId τ.merkleWitness = false) :
    diagnoseAudit H nizk M Sig k crs pk τ = .merkleInvalid := by
  simp [diagnoseAudit, hsig, hdig, hmerkle]

/-- Diagnostic outcome for the opaque internalized-token-hash baseline V8 (Section 7.2, Table 2):
because V8 commits only a single opaque hash `H(token)` in `pub[7]` without separating receipt,
nonce, and Merkle witness, any mismatch against the committed hash produces an undifferentiated
`hashMismatch`. -/
inductive V8Diagnosis
  /-- Hash check and NIZK verification passed. -/
  | ok
  /-- Undifferentiated opaque-token hash mismatch. -/
  | hashMismatch
  /-- NIZK proof verification failed. -/
  | proofInvalid
  deriving DecidableEq, Repr, Inhabited

/-- Opaque internalized-token-hash auditor V8 comparing `pub.challengeDigest` against `H k token`
before checking the NIZK proof (Section 6.2, Section 7.2, Table 2). -/
def diagnoseV8 (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (pub : PublicInput) (proof token : List Bool) : V8Diagnosis :=
  if pub.challengeDigest != H k token then
    .hashMismatch
  else if !nizk.verify crs pub proof then
    .proofInvalid
  else
    .ok

/-- **Undifferentiated V8 diagnostics (Table 2, Section 6.3, Section 7.2)**: any tampered token
`token'` whose hash differs from `pub.challengeDigest` produces the identical `.hashMismatch`
outcome regardless of whether the fault was a nonce swap, root alteration, or signature forgery. -/
theorem diagnoseV8_undifferentiated (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs : List Bool) (pub : PublicInput) (proof token₁ token₂ token₃ : List Bool)
    (h₁ : pub.challengeDigest ≠ H k token₁)
    (h₂ : pub.challengeDigest ≠ H k token₂)
    (h₃ : pub.challengeDigest ≠ H k token₃) :
    diagnoseV8 H nizk k crs pub proof token₁ = .hashMismatch ∧
      diagnoseV8 H nizk k crs pub proof token₂ = .hashMismatch ∧
      diagnoseV8 H nizk k crs pub proof token₃ = .hashMismatch := by
  simp [diagnoseV8, h₁, h₂, h₃]

/-! ### Polynomial-Time Verification Certificates -/

/-- `verifyCore` is computable in polynomial time when `H` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verifyCore {γ : Type} {encIn : γ ↪ List Bool}
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k crs : γ → List Bool} {session : γ → SessionRecord} {now : γ → ℕ}
    {τ : γ → CoreTranscript}
    (hk : ComputableInPolyTime k encIn encBits)
    (hcrs : ComputableInPolyTime crs encIn encBits)
    (hsess : ComputableInPolyTime session encIn encSessionRecord)
    (hnow : ComputableInPolyTime now encIn encNat)
    (hτ : ComputableInPolyTime τ encIn encCoreTranscript) :
    ComputableInPolyTime (fun a => verifyCore H nizk (k a) (crs a) (session a) (now a) (τ a))
      encIn encBool := by
  have hcons : ComputableInPolyTime (fun a => !(session a).consumed) encIn encBool :=
    ComputableInPolyTime.bool_not.comp (encSessionRecord_consumed_polyTime hsess)
  have htime : ComputableInPolyTime (fun a => decide (now a ≤ (session a).expiry)) encIn encBool :=
    ComputableInPolyTime.binary_le' hnow (encSessionRecord_expiry_polyTime hsess)
  have hcd : ComputableInPolyTime
      (fun a => coreDigest H (k a) (τ a).dropId (session a).policyVersion
        (session a).epoch (session a).nonce) encIn encBits :=
    computableInPolyTime_coreDigest hH hk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hdig : ComputableInPolyTime
      (fun a => (τ a).pub.challengeDigest ==
        coreDigest H (k a) (τ a).dropId (session a).policyVersion
          (session a).epoch (session a).nonce) encIn encBool :=
    ComputableInPolyTime.beq (encB := encBits) (by fun_prop) hcd
  have hver : ComputableInPolyTime (fun a => nizk.verify (crs a) (τ a).pub (τ a).proof)
      encIn encBool :=
    nizk.computableInPolyTime_verify_comp hcrs (by fun_prop) (by fun_prop)
  exact ((hcons.bool_and' htime).bool_and' hdig).bool_and' hver

/-- `verifyFull` is computable in polynomial time when `H` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verifyFull {γ : Type} {encIn : γ ↪ List Bool}
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k crs : γ → List Bool} {session : γ → SessionRecord} {now : γ → ℕ}
    {τ : γ → FullTranscript}
    (hk : ComputableInPolyTime k encIn encBits)
    (hcrs : ComputableInPolyTime crs encIn encBits)
    (hsess : ComputableInPolyTime session encIn encSessionRecord)
    (hnow : ComputableInPolyTime now encIn encNat)
    (hτ : ComputableInPolyTime τ encIn encFullTranscript) :
    ComputableInPolyTime (fun a => verifyFull H nizk M (k a) (crs a) (session a) (now a) (τ a))
      encIn encBool := by
  have hcons : ComputableInPolyTime (fun a => !(session a).consumed) encIn encBool :=
    ComputableInPolyTime.bool_not.comp (encSessionRecord_consumed_polyTime hsess)
  have htime : ComputableInPolyTime (fun a => decide (now a ≤ (session a).expiry)) encIn encBool :=
    ComputableInPolyTime.binary_le' hnow (encSessionRecord_expiry_polyTime hsess)
  have hcd : ComputableInPolyTime
      (fun a => fullDigest H (k a) (τ a).dropId (session a).policyVersion
        (session a).epoch (session a).nonce (encodeCommitment (session a).commitment))
      encIn encBits :=
    computableInPolyTime_fullDigest hH hk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (computableInPolyTime_encodeCommitment (by fun_prop))
  have hdig : ComputableInPolyTime
      (fun a => (τ a).pub.challengeDigest ==
        fullDigest H (k a) (τ a).dropId (session a).policyVersion
          (session a).epoch (session a).nonce (encodeCommitment (session a).commitment))
      encIn encBool :=
    ComputableInPolyTime.beq (encB := encBits) (by fun_prop) hcd
  have hver : ComputableInPolyTime (fun a => nizk.verify (crs a) (τ a).pub (τ a).proof)
      encIn encBool :=
    nizk.computableInPolyTime_verify_comp hcrs (by fun_prop) (by fun_prop)
  have hmerkle : ComputableInPolyTime
      (fun a => M.verify (k a) (session a).commitment (τ a).dropId (τ a).merkleWitness)
      encIn encBool :=
    M.computableInPolyTime_verify_comp hk (by fun_prop) (by fun_prop) (by fun_prop)
  exact (((hcons.bool_and' htime).bool_and' hdig).bool_and' hver).bool_and' hmerkle

/-- `verifyAudit` is computable in polynomial time when `H` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verifyAudit {γ : Type} {encIn : γ ↪ List Bool}
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k crs pk : γ → List Bool} {τ : γ → AuditTranscript}
    (hk : ComputableInPolyTime k encIn encBits)
    (hcrs : ComputableInPolyTime crs encIn encBits)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hτ : ComputableInPolyTime τ encIn encAuditTranscript) :
    ComputableInPolyTime (fun a => verifyAudit H nizk M Sig (k a) (crs a) (pk a) (τ a))
      encIn encBool := by
  have hrec := encAuditTranscript_receipt_polyTime hτ
  have hsig : ComputableInPolyTime
      (fun a => Sig.verify (pk a) (τ a).receipt.payload (τ a).receipt.signature) encIn encBool :=
    Sig.computableInPolyTime_verify_comp hpk (computableInPolyTime_signedReceipt_payload hrec)
      (encSignedReceipt_signature_polyTime hrec)
  have hcd : ComputableInPolyTime
      (fun a => fullDigest H (k a) (τ a).dropId (τ a).receipt.policyVersion
        (τ a).receipt.epoch (τ a).receipt.nonce (encodeCommitment (τ a).receipt.commitment))
      encIn encBits :=
    computableInPolyTime_fullDigest hH hk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (computableInPolyTime_encodeCommitment (by fun_prop))
  have hdig : ComputableInPolyTime
      (fun a => (τ a).pub.challengeDigest ==
        fullDigest H (k a) (τ a).dropId (τ a).receipt.policyVersion
          (τ a).receipt.epoch (τ a).receipt.nonce (encodeCommitment (τ a).receipt.commitment))
      encIn encBool :=
    ComputableInPolyTime.beq (encB := encBits) (by fun_prop) hcd
  have hmerkle : ComputableInPolyTime
      (fun a => M.verify (k a) (τ a).receipt.commitment (τ a).dropId (τ a).merkleWitness)
      encIn encBool :=
    M.computableInPolyTime_verify_comp hk (by fun_prop) (by fun_prop) (by fun_prop)
  have hver : ComputableInPolyTime (fun a => nizk.verify (crs a) (τ a).pub (τ a).proof)
      encIn encBool :=
    nizk.computableInPolyTime_verify_comp hcrs (by fun_prop) (by fun_prop)
  exact ((hsig.bool_and' hdig).bool_and' hmerkle).bool_and' hver

end Papers.arxiv_2604_03902
