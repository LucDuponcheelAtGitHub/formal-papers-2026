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

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2604_03902.Protocol
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff

/-!
# Search-Authorized Proofs: Provenance Gap, Formal Requirements, and Proof-External Separation

This module formalizes the conceptual security framework and impossibility/separation results of
Yoshiyuki Ootani, *Search-Bound Proximity Proofs: Binding Encrypted Geographic Search to
Zero-Knowledge Verification* (`arXiv:2604.03902`, Section 3.3 and Sections 5.1–5.3):

* **Definition (Authorization Provenance Gap, Section 3.3)**: when a geo-content protocol's
  committed public inputs encode no session-identifying information, no proof-transcript-only
  forensic procedure can attribute a proof to its originating search session after session state is
  purged.
* **Definition (Search-Authorized Proof, `def:sap`, Section 5.1)**: five-algorithm SAP scheme
  interface and security properties **P1** (authorization binding), **P2** (result-set soundness),
  and **P3** (authorization provenance).
* **Observation 1 (Formal Requirements, `thm:necessity`, Section 5.2)**:
  (1) P1 requires session-distinguishing `pub`;
  (2) P3 requires server authentication of committed values (`N`, `root`).
* **Remark (Design Rationale for P2, Section 5.2)**: pigeonhole lower bound showing that any
  verifier with fewer than `2^n` states (e.g. `< n` bits of state for an `n`-drop universe) cannot
  decide all result-set membership queries from verifier state alone.
* **Definition (Proof-External Authorization) & Proposition (Audit Re-Association Attack,
  Section 5.3)**: proof-external authorization schemes where the same `(D, pv, e)` recurs across
  two sessions suffer a deterministic audit re-association attack (even with arbitrary log-level
  metadata enrichment outside `pub`), whereas Full SBPP detects and rejects the re-association.

## Main definitions

* `Papers.arxiv_2604_03902.HasAuthProvenanceGap`: authorization provenance gap predicate
  (Section 3.3).
* `Papers.arxiv_2604_03902.SAPScheme`, `SAPScheme.SatisfiesP1`, `SAPScheme.SatisfiesP2`,
  `SAPScheme.SatisfiesP3Deterministic`: abstract SAP scheme and properties P1–P3 (Section 5.1).
* `Papers.arxiv_2604_03902.verifyAuditWithoutServerAuth`: unauthenticated offline auditor used in
  Observation 1 Part 2 (Section 5.2).
* `Papers.arxiv_2604_03902.ProofExternalScheme`: proof-external authorization scheme
  (Section 5.3).

## Main results

* `Papers.arxiv_2604_03902.authorization_provenance_gap_unattributable`: formal consequence of the
  authorization provenance gap (Section 3.3).
* `Papers.arxiv_2604_03902.observation1_p1_requires_session_pub`,
  `p1_implies_session_distinguishing_pub`: Observation 1, Part 1 (Section 5.2).
* `Papers.arxiv_2604_03902.observation1_p3_requires_server_auth`: Observation 1, Part 2
  (Section 5.2).
* `Papers.arxiv_2604_03902.remark_p2_compact_state_pigeonhole`,
  `remark_p2_sublinear_bits_pigeonhole`: Remark (Design Rationale for P2) pigeonhole bound
  (Section 5.2).
* `Papers.arxiv_2604_03902.proposition_audit_reassociation_attack`,
  `proposition_log_enrichment_insufficient`, `proposition_sbpp_blocks_reassociation`: Proposition
  (Audit Re-Association Attack), log-enrichment insufficiency, and Full SBPP defense (Section 5.3).
-/

public section

namespace Papers.arxiv_2604_03902

open Cslib Cslib.Crypto

/-! ### Section 3.3: Definition (Authorization Provenance Gap) -/

/-- **Definition (Authorization Provenance Gap, Section 3.3)**: a geo-content protocol has an
authorization provenance gap on `(D, pv, e, geo)` across distinct sessions `S₁ ≠ S₂` when the
proof's committed public inputs `pubOf` encode no session-identifying information, so both sessions
produce identical public inputs. -/
def HasAuthProvenanceGap {Session DropId PolicyVersion Epoch GeoParams Pub : Type*}
    (pubOf : Session → DropId → PolicyVersion → Epoch → GeoParams → Pub) : Prop :=
  ∃ (S₁ S₂ : Session) (D : DropId) (pv : PolicyVersion) (e : Epoch) (geo : GeoParams),
    S₁ ≠ S₂ ∧ pubOf S₁ D pv e geo = pubOf S₂ D pv e geo

/-- **Unattributability under an authorization provenance gap (Section 3.3)**: whenever two
distinct sessions `S₁ ≠ S₂` share the same committed public input `pub` for `(D, pv, e, geo)`, no
proof-transcript-only forensic procedure `forensicAttr : Proof → Pub → Option Session` can
accurately attribute a valid proof `π` to both originating sessions once server-side session state
is purged. -/
theorem authorization_provenance_gap_unattributable
    {Session DropId PolicyVersion Epoch GeoParams Pub Proof : Type*}
    {pubOf : Session → DropId → PolicyVersion → Epoch → GeoParams → Pub}
    (hgap : HasAuthProvenanceGap pubOf)
    (π : Proof) (forensicAttr : Proof → Pub → Option Session) :
    ∃ (S₁ S₂ : Session) (D : DropId) (pv : PolicyVersion) (e : Epoch) (geo : GeoParams),
      S₁ ≠ S₂ ∧
      pubOf S₁ D pv e geo = pubOf S₂ D pv e geo ∧
      ¬ (forensicAttr π (pubOf S₁ D pv e geo) = some S₁ ∧
         forensicAttr π (pubOf S₂ D pv e geo) = some S₂) := by
  obtain ⟨S₁, S₂, D, pv, e, geo, hne, hpub⟩ := hgap
  refine ⟨S₁, S₂, D, pv, e, geo, hne, hpub, ?_⟩
  rintro ⟨h1, h2⟩
  rw [hpub] at h1
  rw [h1] at h2
  exact hne (Option.some.inj h2)

/-! ### Section 5.1: Definition (Search-Authorized Proof, `def:sap`) -/

/-- Abstract five-component interface of a **Search-Authorized Proof (SAP)** scheme over a NIZK
proof system and a search protocol returning candidate drop sets `resultSetOf S` within each
session `S` (Definition 2 / `\label{def:sap}`, Section 5.1). -/
structure SAPScheme (Session DropId PolicyVersion Epoch GeoParams Pub Proof Witness
    Receipt Context : Type*) where
  /-- Deterministic NIZK verifier `V(pub, π)`. -/
  nizkVerify : Pub → Proof → Bool
  /-- Public input assigned to `(S, D, pv, e, geo)`. -/
  pubOf : Session → DropId → PolicyVersion → Epoch → GeoParams → Pub
  /-- Candidate drop result set `R_S` authorized by search session `S`. -/
  resultSetOf : Session → Set DropId
  /-- Online verification algorithm `Verify(S, π, pub, D, w)`. -/
  verify : Session → Proof → Pub → DropId → Witness → Bool
  /-- Offline stateless audit algorithm `Audit(π, pub, D, w, ρ)`. -/
  audit : Proof → Pub → DropId → Witness → Receipt → Bool
  /-- Authorization context `(N_ρ, root_ρ)` claimed by a receipt `ρ`. -/
  receiptContext : Receipt → Context
  /-- Authorization context `(N_S, root_S)` associated with session `S`. -/
  sessionContext : Session → Context

namespace SAPScheme

variable {Session DropId PolicyVersion Epoch GeoParams Pub Proof Witness Receipt Context : Type*}

/-- **Property P1 (Authorization binding, `def:sap`, Section 5.1)**: a proof transcript accepted for
drop `D` under session `S` cannot be accepted under any distinct session `S' ≠ S`. -/
def SatisfiesP1
    (scheme : SAPScheme Session DropId PolicyVersion Epoch GeoParams Pub Proof Witness
      Receipt Context) : Prop :=
  ∀ (S S' : Session) (π : Proof) (pub : Pub) (D : DropId) (w : Witness),
    S ≠ S' → scheme.verify S π pub D w = true → scheme.verify S' π pub D w = false

/-- **Property P2 (Result-set soundness, `def:sap`, Section 5.1)**: no transcript for a drop
`D ∉ R_S` can be accepted under session `S`. -/
def SatisfiesP2
    (scheme : SAPScheme Session DropId PolicyVersion Epoch GeoParams Pub Proof Witness
      Receipt Context) : Prop :=
  ∀ (S : Session) (π : Proof) (pub : Pub) (D : DropId) (w : Witness),
    D ∉ scheme.resultSetOf S → scheme.verify S π pub D w = false

/-- **Property P3 (Authorization provenance — deterministic soundness criterion, `def:sap`,
Section 5.1)**: whenever an audit record `(π, pub, D, w, ρ)` passes `Audit`, if `π` was honestly
generated under authorization context `ctx'`, then `ctx'` agrees with the context `receiptContext ρ`
claimed by `ρ` (the computational negligible-advantage version is formalized in `SAPSecurity.lean`).
-/
def SatisfiesP3Deterministic
    (scheme : SAPScheme Session DropId PolicyVersion Epoch GeoParams Pub Proof Witness
      Receipt Context)
    (generatedUnder : Proof → Context → Prop) : Prop :=
  ∀ (π : Proof) (pub : Pub) (D : DropId) (w : Witness) (ρ : Receipt) (ctx' : Context),
    generatedUnder π ctx' → scheme.audit π pub D w ρ = true → ctx' = scheme.receiptContext ρ

end SAPScheme

/-! ### Section 5.2: Observation 1 (Formal Requirements) -/

/-- **Observation 1, Part 1 (P1 requires session-distinguishing `pub`, Section 5.2)**:
for any NIZK-based verification scheme where `Verify(S, π, pub, D)` checks `pub = pubOf(S, D, pv, e,
geo)` and deterministic `V(pub, π)`, if `pubOf(S₁, D, pv, e, geo) = pubOf(S₂, D, pv, e, geo)` for
`S₁ ≠ S₂`, then any proof `π` valid under `S₁` is equally valid under `S₂`, violating P1. -/
theorem observation1_p1_requires_session_pub
    {Session DropId PolicyVersion Epoch GeoParams Pub Proof : Type*} [DecidableEq Pub]
    (V : Pub → Proof → Bool)
    (pubOf : Session → DropId → PolicyVersion → Epoch → GeoParams → Pub)
    {S₁ S₂ : Session} {D : DropId} {pv : PolicyVersion} {e : Epoch} {geo : GeoParams}
    {π : Proof}
    (hpubEq : pubOf S₁ D pv e geo = pubOf S₂ D pv e geo)
    (hvalid : V (pubOf S₁ D pv e geo) π = true) :
    let verifyProofOnly : Session → Proof → Pub → Bool :=
      fun S p pub => decide (pub = pubOf S D pv e geo) && V pub p
    verifyProofOnly S₁ π (pubOf S₁ D pv e geo) = true ∧
      verifyProofOnly S₂ π (pubOf S₁ D pv e geo) = true := by
  dsimp only
  simp only [← hpubEq, decide_true, Bool.true_and, hvalid, and_self]

/-- Contrapositive form of Observation 1, Part 1: if proof-only verification satisfies P1 on
`(S₁, S₂)` and a valid proof exists for `S₁`, then `pubOf S₁ D pv e geo ≠ pubOf S₂ D pv e geo`. -/
theorem p1_implies_session_distinguishing_pub
    {Session DropId PolicyVersion Epoch GeoParams Pub Proof : Type*} [DecidableEq Pub]
    (V : Pub → Proof → Bool)
    (pubOf : Session → DropId → PolicyVersion → Epoch → GeoParams → Pub)
    {S₁ S₂ : Session} {D : DropId} {pv : PolicyVersion} {e : Epoch} {geo : GeoParams}
    (hne : S₁ ≠ S₂)
    (hexProof : ∃ π, V (pubOf S₁ D pv e geo) π = true)
    (hP1 : ∀ (S S' : Session) (p : Proof) (pub : Pub),
      S ≠ S' →
      (decide (pub = pubOf S D pv e geo) && V pub p) = true →
      (decide (pub = pubOf S' D pv e geo) && V pub p) = false) :
    pubOf S₁ D pv e geo ≠ pubOf S₂ D pv e geo := by
  intro hpubEq
  obtain ⟨π, hπ⟩ := hexProof
  have ⟨h1, h2⟩ := observation1_p1_requires_session_pub V pubOf hpubEq hπ
  dsimp only at h1 h2
  have hfalse := hP1 S₁ S₂ π (pubOf S₁ D pv e geo) hne h1
  rw [h2] at hfalse
  cases hfalse

/-- Offline audit check identical to `verifyAudit` **except** that server signature verification on
the receipt is omitted (modeling a scheme without server authentication of committed values,
Observation 1 Part 2, Section 5.2). -/
def verifyAuditWithoutServerAuth (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (k crs : List Bool) (τ : AuditTranscript) : Bool :=
  (τ.pub.challengeDigest ==
    fullDigest H k τ.dropId τ.receipt.policyVersion τ.receipt.epoch τ.receipt.nonce
      (encodeCommitment τ.receipt.commitment)) &&
    M.verify k τ.receipt.commitment τ.dropId τ.merkleWitness &&
    nizk.verify crs τ.pub τ.proof

private theorem exists_fresh_bits (used : List (List Bool)) :
    ∃ fresh : List Bool, fresh ∉ used := by
  let m := (used.map List.length).foldl max 0
  refine ⟨List.replicate (m + 1) true, ?_⟩
  intro hmem
  have hle : ∀ l : List (List Bool), ∀ acc : ℕ, ∀ x ∈ l,
      x.length ≤ (l.map List.length).foldl max acc := by
    intro l
    induction l with
    | nil => intro _ _ hx; cases hx
    | cons a rest ih =>
      intro acc x hx
      simp only [List.map_cons, List.foldl_cons]
      have hmono : ∀ (ns : List ℕ) (b : ℕ), b ≤ ns.foldl max b := by
        intro ns
        induction ns with
        | nil => intro b; exact le_rfl
        | cons u us ihu =>
          intro b
          exact (Nat.le_max_left b u).trans (ihu (max b u))
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact (Nat.le_max_right acc x.length).trans (hmono _ _)
      · exact ih (max acc a.length) x hrest
  have hbound := hle used 0 (List.replicate (m + 1) true) hmem
  simp only [List.length_replicate] at hbound
  omega

/-- **Observation 1, Part 2 (P3 requires server authentication of committed values, Section 5.2)**:
without server authentication of the receipt, a prover holding a valid proximity witness `w` for
any drop `D` can fabricate an arbitrary fresh nonce `N_fab ∉ issuedNonces` and self-chosen result
set `R_fab = [D]`, produce a valid NIZK proof and Merkle witness, and pass
`verifyAuditWithoutServerAuth` with a fabricated context never issued by the server. -/
theorem observation1_p3_requires_server_auth
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    {n : ℕ} {k crs geo w D sid mode pv epoch : List Bool} {expiry : ℕ}
    (issuedNonces : List (List Bool))
    (hcrs : crs ∈ (ProbComp.eval (nizk.setup n)).support)
    (hrel : nizk.relation geo w = true) :
    ∃ (nonceFab : List Bool) (τ : AuditTranscript),
      nonceFab ∉ issuedNonces ∧
      τ.receipt.nonce = nonceFab ∧
      τ.dropId = D ∧
      verifyAuditWithoutServerAuth H nizk M k crs τ = true := by
  obtain ⟨nonceFab, hfresh⟩ := exists_fresh_bits issuedNonces
  let commFab := M.commit k [D]
  let cdFab := fullDigest H k D pv epoch nonceFab (encodeCommitment commFab)
  let pubFab : PublicInput := ⟨geo, cdFab⟩
  obtain ⟨πFab, hπFab⟩ := (ProbComp.eval (nizk.prove crs pubFab w)).support_nonempty
  let receiptFab : SignedReceipt :=
    ⟨sid, nonceFab, expiry, commFab, mode, pv, epoch, []⟩
  let τFab : AuditTranscript :=
    ⟨πFab, pubFab, D, M.prove k [D] D, receiptFab⟩
  refine ⟨nonceFab, τFab, hfresh, rfl, rfl, ?_⟩
  simp only [verifyAuditWithoutServerAuth, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨rfl, M.complete k [D] D (List.mem_singleton_self D)⟩,
    nizk.complete n crs hcrs pubFab w hrel πFab hπFab⟩

/-! ### Section 5.2: Remark (Design Rationale for P2 — Pigeonhole Lower Bound) -/

/-- **Remark (Design Rationale for P2, Section 5.2)**: over a finite drop universe `U` of size
`n = Fintype.card U`, there are `2^n` possible result sets `R : Finset U`. Any verifier storing a
state in a finite space `State` with `Fintype.card State < 2 ^ n` (for instance `o(n)` bits of
state) has two distinct result sets `R₁ ≠ R₂` collapsing to the same state; hence NO state-only
membership predicate `decideMem : State → U → Bool` can decide `D ∈ R` correctly for all `(R, D)`
(any state-only verifier suffers either a P2 violation `D ∉ R` accepted or a completeness failure
`D ∈ R` rejected). -/
theorem remark_p2_compact_state_pigeonhole
    {U State : Type*} [Fintype U] [DecidableEq U] [Fintype State]
    (hsmall : Fintype.card State < 2 ^ Fintype.card U)
    (encodeState : Finset U → State) :
    (∃ R₁ R₂ : Finset U, R₁ ≠ R₂ ∧ encodeState R₁ = encodeState R₂ ∧
      ∃ D : U, (D ∈ R₁ ∧ D ∉ R₂) ∨ (D ∈ R₂ ∧ D ∉ R₁)) ∧
    (∀ decideMem : State → U → Bool,
      ∃ (R : Finset U) (D : U), decideMem (encodeState R) D ≠ decide (D ∈ R)) := by
  have hlt : Fintype.card State < Fintype.card (Finset U) := by
    simpa only [Fintype.card_finset] using hsmall
  obtain ⟨R₁, R₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt encodeState hlt
  have hdiff : ∃ D : U, (D ∈ R₁ ∧ D ∉ R₂) ∨ (D ∈ R₂ ∧ D ∉ R₁) := by
    by_contra hall
    push Not at hall
    apply hne
    ext D
    have ⟨h1, h2⟩ := hall D
    exact ⟨h1, h2⟩
  refine ⟨⟨R₁, R₂, hne, heq, hdiff⟩, fun decideMem => ?_⟩
  obtain ⟨D, hD⟩ := hdiff
  cases hval : decideMem (encodeState R₁) D with
  | true =>
    rcases hD with ⟨_, hnot₂⟩ | ⟨_, hnot₁⟩
    · refine ⟨R₂, D, ?_⟩
      rw [← heq, hval, decide_eq_false hnot₂]
      decide
    · refine ⟨R₁, D, ?_⟩
      rw [hval, decide_eq_false hnot₁]
      decide
  | false =>
    rcases hD with ⟨hmem₁, _⟩ | ⟨hmem₂, _⟩
    · refine ⟨R₁, D, ?_⟩
      rw [hval, decide_eq_true hmem₁]
      decide
    · refine ⟨R₂, D, ?_⟩
      rw [← heq, hval, decide_eq_true hmem₂]
      decide

/-- Bit-vector specialization of the P2 pigeonhole bound: storing `k < Fintype.card U` bits of
verifier state cannot distinguish all membership queries over `U` from state alone. -/
theorem remark_p2_sublinear_bits_pigeonhole
    {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ} (hk : k < Fintype.card U)
    (encodeState : Finset U → (Fin k → Bool))
    (decideMem : (Fin k → Bool) → U → Bool) :
    ∃ (R : Finset U) (D : U), decideMem (encodeState R) D ≠ decide (D ∈ R) := by
  have hcard : Fintype.card (Fin k → Bool) < 2 ^ Fintype.card U := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right Nat.one_lt_two hk
  exact (remark_p2_compact_state_pigeonhole hcard encodeState).2 decideMem

/-! ### Section 5.3: Definition (Proof-External Authorization) & Audit Re-Association Attack -/

/-- **Definition (Proof-External Authorization, Section 5.3)**: an authorization mechanism in which
the authorization evidence `Token` (signed capability token, MAC, receipt, etc.) is verified
alongside the NIZK proof via `verifyAuth`, while the NIZK public inputs `pubOf(D, pv, e, geo)` are
**session-independent** (authorization evidence is not committed as a public input). -/
structure ProofExternalScheme (Session DropId PolicyVersion Epoch GeoParams Pub Proof
    Token : Type*) where
  /-- Deterministic NIZK verifier `V(pub, π)`. -/
  nizkVerify : Pub → Proof → Bool
  /-- Session-independent public input determined solely by `(D, pv, e, geo)`. -/
  pubOf : DropId → PolicyVersion → Epoch → GeoParams → Pub
  /-- External authorization evidence verifier (e.g. capability signature or MAC check). -/
  verifyAuth : Token → DropId → PolicyVersion → Epoch → Bool
  /-- Session claimed by an external authorization token. -/
  tokenSession : Token → Session

/-- Offline audit check of a proof-external scheme: verifies `pub = pubOf(D, pv, e, geo)`,
`nizkVerify pub π`, and `verifyAuth token D pv e` independently. -/
def ProofExternalScheme.audit
    {Session DropId PolicyVersion Epoch GeoParams Pub Proof Token : Type*} [DecidableEq Pub]
    (scheme : ProofExternalScheme Session DropId PolicyVersion Epoch GeoParams Pub Proof Token)
    (π : Proof) (pub : Pub) (D : DropId) (pv : PolicyVersion) (e : Epoch) (geo : GeoParams)
    (token : Token) : Bool :=
  decide (pub = scheme.pubOf D pv e geo) &&
    scheme.nizkVerify pub π &&
    scheme.verifyAuth token D pv e

/-- **Proposition (Audit Re-Association Attack, Section 5.3)**:
for any proof-external authorization scheme in which the same `(D, pv, e, geo)` appears in two
distinct honest sessions `S₁ ≠ S₂` with valid proof-token pairs `(π₁, σ₁)` and `(π₂, σ₂)`:
1. both sessions share identical NIZK public inputs `pub₁ = pub₂`;
2. pairing `π₁` (originating from `S₁`) with authorization evidence `σ₂` (claiming `S₂`) passes
   `scheme.audit`, producing a forged audit record that misattributes `π₁` to `S₂ ≠ S₁` and
   violates P3 with probability 1. -/
theorem proposition_audit_reassociation_attack
    {Session DropId PolicyVersion Epoch GeoParams Pub Proof Token : Type*} [DecidableEq Pub]
    (scheme : ProofExternalScheme Session DropId PolicyVersion Epoch GeoParams Pub Proof Token)
    {S₁ S₂ : Session} {D : DropId} {pv : PolicyVersion} {e : Epoch} {geo : GeoParams}
    {π₁ : Proof} {σ₁ σ₂ : Token}
    (hne : S₁ ≠ S₂)
    (hπ₁ : scheme.nizkVerify (scheme.pubOf D pv e geo) π₁ = true)
    (hσ₂ : scheme.verifyAuth σ₂ D pv e = true)
    (hS₁ : scheme.tokenSession σ₁ = S₁)
    (hS₂ : scheme.tokenSession σ₂ = S₂) :
    let pub₁ := scheme.pubOf D pv e geo
    let pub₂ := scheme.pubOf D pv e geo
    pub₁ = pub₂ ∧
      scheme.audit π₁ pub₁ D pv e geo σ₂ = true ∧
      scheme.tokenSession σ₁ ≠ scheme.tokenSession σ₂ := by
  refine ⟨rfl, ?_, by rw [hS₁, hS₂]; exact hne⟩
  simp only [ProofExternalScheme.audit, decide_true, Bool.true_and, hπ₁, hσ₂]

/-- **Why log-level mitigations are insufficient (Section 5.3)**:
even when an audit verifier checks arbitrary auxiliary log metadata `meta : Metadata` (timestamps,
IPs, correlation IDs) alongside the external token via `verifyAuthWithLog`, because deterministic
NIZK verification `V(pub, π)` depends only on the session-independent `pub`, swapping `(π₁, σ₁, m₁)`
and `(π₂, σ₂, m₂)` into `(π₁, σ₂, m₂)` and `(π₂, σ₁, m₁)` produces TWO individually valid audit
records with no cryptographically detectable inconsistency. -/
theorem proposition_log_enrichment_insufficient
    {Session DropId PolicyVersion Epoch GeoParams Pub Proof Token Metadata : Type*}
    [DecidableEq Pub]
    (scheme : ProofExternalScheme Session DropId PolicyVersion Epoch GeoParams Pub Proof Token)
    (verifyAuthWithLog : Token → Metadata → DropId → PolicyVersion → Epoch → Bool)
    {D : DropId} {pv : PolicyVersion} {e : Epoch} {geo : GeoParams}
    {π₁ π₂ : Proof} {σ₁ σ₂ : Token} {m₁ m₂ : Metadata}
    (hπ₁ : scheme.nizkVerify (scheme.pubOf D pv e geo) π₁ = true)
    (hπ₂ : scheme.nizkVerify (scheme.pubOf D pv e geo) π₂ = true)
    (hlog₁ : verifyAuthWithLog σ₁ m₁ D pv e = true)
    (hlog₂ : verifyAuthWithLog σ₂ m₂ D pv e = true) :
    let pub := scheme.pubOf D pv e geo
    let enrichedAudit : Proof → Pub → Token → Metadata → Bool :=
      fun π p σ m =>
        decide (p = scheme.pubOf D pv e geo) &&
          scheme.nizkVerify p π &&
          verifyAuthWithLog σ m D pv e
    enrichedAudit π₁ pub σ₂ m₂ = true ∧ enrichedAudit π₂ pub σ₁ m₁ = true := by
  simp only [decide_true, Bool.true_and, hπ₁, hπ₂, hlog₁, hlog₂, and_self]

/-- **Full SBPP defeats the audit re-association attack (Section 5.3)**:
if proof `π₁` from session `S₁` commits to `fullDigest H k D pv e N₁ (encodeCommitment c₁)` in
`pub₁.challengeDigest`, while receipt `ρ₂` from session `S₂` carries a distinct nonce `N₂ ≠ N₁`
(and `H k` does not collide on the two distinct LP preimages), then pairing `π₁` with `ρ₂` is
rejected by `verifyAudit` (and isolated as `.digestMismatch` by `diagnoseAudit` whenever `ρ₂`'s
signature is valid). -/
theorem proposition_sbpp_blocks_reassociation
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme)
    {k crs pk geo π₁ D : List Bool} {c₁ : MerkleCommitment} {w₂ : MerkleWitness}
    {ρ₂ : SignedReceipt} {N₁ : List Bool}
    (hne : N₁ ≠ ρ₂.nonce)
    (hnoCol :
      H k (fullDigestInput D ρ₂.policyVersion ρ₂.epoch N₁ (encodeCommitment c₁)) ≠
      H k (fullDigestInput D ρ₂.policyVersion ρ₂.epoch ρ₂.nonce (encodeCommitment ρ₂.commitment))) :
    let pub₁ : PublicInput :=
      ⟨geo, fullDigest H k D ρ₂.policyVersion ρ₂.epoch N₁ (encodeCommitment c₁)⟩
    let τSwapped : AuditTranscript := ⟨π₁, pub₁, D, w₂, ρ₂⟩
    fullDigestInput D ρ₂.policyVersion ρ₂.epoch N₁ (encodeCommitment c₁) ≠
      fullDigestInput D ρ₂.policyVersion ρ₂.epoch ρ₂.nonce (encodeCommitment ρ₂.commitment) ∧
    verifyAudit H nizk M Sig k crs pk τSwapped = false ∧
    (Sig.verify pk ρ₂.payload ρ₂.signature = true →
      diagnoseAudit H nizk M Sig k crs pk τSwapped = .digestMismatch) := by
  have hneDigest :
      fullDigest H k D ρ₂.policyVersion ρ₂.epoch N₁ (encodeCommitment c₁) ≠
      fullDigest H k D ρ₂.policyVersion ρ₂.epoch ρ₂.nonce (encodeCommitment ρ₂.commitment) := by
    simpa only [fullDigest_eq] using hnoCol
  refine ⟨fullDigestInput_ne_of_context_ne (Or.inl hne), ?_, ?_⟩
  · cases hval : verifyAudit H nizk M Sig k crs pk _ with
    | false => rfl
    | true =>
      rw [verifyAudit_eq_true_iff] at hval
      exact absurd hval.2.1 hneDigest
  · intro hsig
    exact diagnoseAudit_nonce_mismatch H nizk M Sig k crs pk _ hsig hneDigest

end Papers.arxiv_2604_03902
