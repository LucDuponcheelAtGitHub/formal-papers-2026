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

public import Papers.arxiv_2604_03902.SAPState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind

/-!
# Multi-Oracle SAP Security Game Handlers, State Invariants, and PPT Simulation

This module formalizes the stateful four-oracle execution semantics of the **SAP Security Game**
(`\label{def:sap-game}`, Section 5.8) for Yoshiyuki Ootani, *Search-Bound Proximity Proofs:
Binding Encrypted Geographic Search to Zero-Knowledge Verification* (`arXiv:2604.03902`):

* Shared per-oracle step definitions (`sapIssueStep`, `sapProveStep`, `sapVerifyStep`) and closed
  vs. open receipt-signing search steps (`sapClosedHandler`, `sapOpenHandler`).
* Structural and cryptographic invariant preservation (`SAPStateInv`) across arbitrary adaptive
  oracle adversary executions (`sapStateInv_of_mem_support_run_sapClosedHandler`).
* Exact distributional equivalence (`eval_run_sapOpenHandler_eq`) between running `sapOpenHandler`
  against `WordSignatureScheme.signingOracle` and running `sapClosedHandler` directly, proved via
  `Cslib.ProbOracleComp.runWith_run_interpret_map`.
* Uniform strict PPT and oracle-PPT execution certificates (`isPPTOn_run_sapClosedHandler`,
  `isOraclePPTOn_run_sapOpenHandler`) enabling zero-loss adaptive reductions in `SAPSecurity`.

## Main definitions

* `Papers.arxiv_2604_03902.sapIssueStep`, `sapSearchClosedStep`, `sapSearchOpenStep`,
  `sapProveStep`, `sapVerifyStep`: per-oracle state transition functions.
* `Papers.arxiv_2604_03902.sapClosedHandler`, `sapOpenHandler`: closed and open SAP four-oracle
  handlers.
* `Papers.arxiv_2604_03902.SAPStateInv`: structural and cryptographic invariant maintained across
  all oracle calls.

## Main results

* `Papers.arxiv_2604_03902.sapStateInv_of_mem_support_run_sapClosedHandler`: invariant
  preservation across arbitrary oracle-adversary executions.
* `Papers.arxiv_2604_03902.eval_run_sapOpenHandler_eq`: exact distributional equivalence between
  the open handler run against `Sig.signingOracle` and the closed handler run with `Sig.sign`.
* `Papers.arxiv_2604_03902.isPPTOn_run_sapClosedHandler`: strict PPT certificate for closed
  handler execution.
* `Papers.arxiv_2604_03902.isOraclePPTOn_run_sapOpenHandler`: strict oracle-PPT certificate for
  open handler execution inside `WordSignatureScheme.eufCmaGame`.
-/

public section

namespace Papers.arxiv_2604_03902

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared Per-Oracle Steps and Closed / Open Handlers -/

/-- `O_Issue` oracle step (shared by both closed and open handlers). -/
noncomputable def sapIssueStep (n : ℕ) (reqBits : List Bool) (st : SAPState) :
    ProbComp (List Bool × SAPState) :=
  if decide ((decIssueReq.decode reqBits).1.length ≤ n) &&
      decide ((decIssueReq.decode reqBits).2.1.length ≤ n) &&
      decide ((encNat (decIssueReq.decode reqBits).2.2).length ≤ n) then do
    let sid ← BitString.sampleList n
    let nonce ← BitString.sampleList n
    if st.issued.any (fun s => s.sessionId == sid) then
      return ([], st)
    else
      let entry : IssuedSession :=
        ⟨sid, nonce, (decIssueReq.decode reqBits).2.2,
          (decIssueReq.decode reqBits).1, (decIssueReq.decode reqBits).2.1⟩
      return (encPair encBits encBits (sid, nonce),
        ⟨entry :: st.issued, st.searched, st.proofLog, st.consumedIds⟩)
  else
    return ([], st)

/-- `O_Search` oracle step using secret key `sk` directly (closed handler). -/
def sapSearchClosedStep (M : MerkleAuthScheme) (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (n : ℕ) (k sk reqBits : List Bool) (st : SAPState) : ProbComp (List Bool × SAPState) :=
  if decide ((decSearchReq.decode reqBits).2.1.length ≤ n) &&
      !st.searched.any (fun s => s.sessionId == (decSearchReq.decode reqBits).1) then
    match st.issued.find? (fun s => s.sessionId == (decSearchReq.decode reqBits).1) with
    | none => return ([], st)
    | some isess =>
      if decide (Nat.clog 2 (Q.matchTokens (decSearchReq.decode reqBits).2.2).length ≤ n) then do
        let R := Q.matchTokens (decSearchReq.decode reqBits).2.2
        let comm := M.commit k R
        let payload := receiptPayload isess.sessionId isess.nonce isess.expiry
          (encodeCommitment comm) (decSearchReq.decode reqBits).2.1
          isess.policyVersion isess.epoch
        let sig ← Sig.sign sk payload
        let srec : SessionRecord :=
          ⟨isess.sessionId, isess.nonce, isess.expiry, isess.policyVersion, isess.epoch,
            (decSearchReq.decode reqBits).2.1, R, comm, false⟩
        return (encPair (encList encBits) (encPair encMerkleCommitment encBits) (R, (comm, sig)),
          ⟨st.issued, srec :: st.searched, st.proofLog, st.consumedIds⟩)
      else
        return ([], st)
  else
    return ([], st)

/-- `O_Search` oracle step delegating receipt signing to an external EUF-CMA signing oracle
(open handler). -/
def sapSearchOpenStep (M : MerkleAuthScheme) (Q : SearchProtocol) (sigBound : ℕ → ℕ → ℕ)
    (n : ℕ) (k reqBits : List Bool) (st : SAPState) : WordOracleComp Unit (List Bool × SAPState) :=
  if decide ((decSearchReq.decode reqBits).2.1.length ≤ n) &&
      !st.searched.any (fun s => s.sessionId == (decSearchReq.decode reqBits).1) then
    match st.issued.find? (fun s => s.sessionId == (decSearchReq.decode reqBits).1) with
    | none => return ([], st)
    | some isess =>
      if decide (Nat.clog 2 (Q.matchTokens (decSearchReq.decode reqBits).2.2).length ≤ n) then do
        let R := Q.matchTokens (decSearchReq.decode reqBits).2.2
        let comm := M.commit k R
        let payload := receiptPayload isess.sessionId isess.nonce isess.expiry
          (encodeCommitment comm) (decSearchReq.decode reqBits).2.1
          isess.policyVersion isess.epoch
        let sig ← List.take (sigBound n payload.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), payload)
        let srec : SessionRecord :=
          ⟨isess.sessionId, isess.nonce, isess.expiry, isess.policyVersion, isess.epoch,
            (decSearchReq.decode reqBits).2.1, R, comm, false⟩
        return (encPair (encList encBits) (encPair encMerkleCommitment encBits) (R, (comm, sig)),
          ⟨st.issued, srec :: st.searched, st.proofLog, st.consumedIds⟩)
      else
        return ([], st)
  else
    return ([], st)

/-- `O_Prove` oracle step (shared by both closed and open handlers). -/
def sapProveStep (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (k crs reqBits : List Bool) (st : SAPState) : ProbComp (List Bool × SAPState) :=
  match st.searched.find? (fun s => s.sessionId == (decProveReq.decode reqBits).1) with
  | none => return ([], st)
  | some sess =>
    if nizk.relation (decProveReq.decode reqBits).2.2.1
        (decProveReq.decode reqBits).2.2.2 then do
      let cd := fullDigest H k (decProveReq.decode reqBits).2.1 sess.policyVersion sess.epoch
        sess.nonce (encodeCommitment sess.commitment)
      let pub : PublicInput := ⟨(decProveReq.decode reqBits).2.2.1, cd⟩
      let π ← nizk.prove crs pub (decProveReq.decode reqBits).2.2.2
      let logEntry : ProofLogEntry :=
        ⟨π, pub, (decProveReq.decode reqBits).2.1,
          sess.policyVersion, sess.epoch, sess.nonce, sess.commitment⟩
      return (encPair encBits encPublicInput (π, pub),
        ⟨st.issued, st.searched, logEntry :: st.proofLog, st.consumedIds⟩)
    else
      return ([], st)

/-- `O_Verify` oracle step (shared by both closed and open handlers). -/
def sapVerifyStep (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (k crs reqBits : List Bool) (st : SAPState) :
    List Bool × SAPState :=
  if st.consumedIds.contains (decVerifyReq.decode reqBits).1 then
    ([false], st)
  else
    match st.searched.find? (fun s => s.sessionId == (decVerifyReq.decode reqBits).1) with
    | none => ([false], st)
    | some sess =>
      if verifyFull H nizk M k crs sess (decVerifyReq.decode reqBits).2.1
          (decVerifyReq.decode reqBits).2.2 then
        ([true],
          ⟨st.issued, st.searched, st.proofLog,
            (decVerifyReq.decode reqBits).1 :: st.consumedIds⟩)
      else
        ([false], st)

/-- Closed stateful handler simulating all four SAP oracles (`O_Issue`, `O_Search`, `O_Prove`,
`O_Verify`) using the server's secret signing key `sk` directly. -/
noncomputable def sapClosedHandler
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (n : ℕ) (k crs sk : List Bool)
    (request : SAPOp × List Bool) (st : SAPState) : ProbComp (List Bool × SAPState) :=
  if request.1 == sapOpIssue then
    sapIssueStep n request.2 st
  else if request.1 == sapOpSearch then
    sapSearchClosedStep M Sig Q n k sk request.2 st
  else if request.1 == sapOpProve then
    sapProveStep H nizk k crs request.2 st
  else
    pure (sapVerifyStep H nizk M k crs request.2 st)

/-- Open stateful handler simulating all four SAP oracles inside `Sig.eufCmaGame`: identical to
`sapClosedHandler` except `O_Search` queries the external `Unit` signing oracle on the receipt
payload (truncating replies to `sigBound n payload.length` bits). -/
noncomputable def sapOpenHandler
    (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Q : SearchProtocol) (sigBound : ℕ → ℕ → ℕ)
    (n : ℕ) (k crs : List Bool)
    (request : SAPOp × List Bool) (st : SAPState) : WordOracleComp Unit (List Bool × SAPState) :=
  if request.1 == sapOpIssue then
    ProbOracleComp.sample (sapIssueStep n request.2 st)
  else if request.1 == sapOpSearch then
    sapSearchOpenStep M Q sigBound n k request.2 st
  else if request.1 == sapOpProve then
    ProbOracleComp.sample (sapProveStep H nizk k crs request.2 st)
  else
    pure (sapVerifyStep H nizk M k crs request.2 st)

/-! ### State Invariant and Preservation -/

/-- Structural and cryptographic invariant maintained across every oracle invocation in the SAP
security game. -/
def SAPStateInv (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (n : ℕ) (k crs : List Bool) (st : SAPState) : Prop :=
  (∀ s ∈ st.issued,
    s.sessionId.length = n ∧ s.nonce.length = n ∧
    s.policyVersion.length ≤ n ∧ s.epoch.length ≤ n ∧ (encNat s.expiry).length ≤ n) ∧
  (∀ s ∈ st.searched,
    s.sessionId.length = n ∧ s.nonce.length = n ∧
    s.policyVersion.length ≤ n ∧ s.epoch.length ≤ n ∧ (encNat s.expiry).length ≤ n ∧
    s.mode.length ≤ n ∧ s.commitment = M.commit k s.resultSet ∧
    s.commitment.depth ≤ n ∧ s.commitment.rootHash.length = n ∧ s.consumed = false) ∧
  (∀ e ∈ st.proofLog,
    nizk.verify crs e.pub e.proof = true ∧
    e.pub.challengeDigest = fullDigest H k e.dropId e.policyVersion e.epoch e.nonce
      (encodeCommitment e.commitment))

/-- The initial empty state satisfies `SAPStateInv`. -/
theorem sapStateInv_empty (H : List Bool → List Bool → List Bool) (nizk : NIZKScheme)
    (M : MerkleAuthScheme) (n : ℕ) (k crs : List Bool) :
    SAPStateInv H nizk M n k crs SAPState.empty := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Every searched session recorded in a state satisfying `SAPStateInv` commits honestly to its
stored result set `s.resultSet`. -/
theorem SAPStateInv.searched_commitment
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {n : ℕ} {k crs : List Bool} {st : SAPState} (hinv : SAPStateInv H nizk M n k crs st)
    {s : SessionRecord} (hs : s ∈ st.searched) :
    s.commitment = M.commit k s.resultSet :=
  (hinv.2.1 s hs).2.2.2.2.2.2.1

/-- Every honest proof log entry recorded in a state satisfying `SAPStateInv` verifies under `crs`
and commits to `fullDigest` of its originating context. -/
theorem SAPStateInv.proofLog_spec
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {n : ℕ} {k crs : List Bool} {st : SAPState} (hinv : SAPStateInv H nizk M n k crs st)
    {e : ProofLogEntry} (he : e ∈ st.proofLog) :
    nizk.verify crs e.pub e.proof = true ∧
    e.pub.challengeDigest = fullDigest H k e.dropId e.policyVersion e.epoch e.nonce
      (encodeCommitment e.commitment) :=
  hinv.2.2 e he

private theorem sapClosedHandler_preserves_inv
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} {Q : SearchProtocol}
    {n : ℕ} {k crs sk : List Bool}
    (hk : k.length = n) (hcrs : crs ∈ (ProbComp.eval (nizk.setup n)).support)
    (request : SAPOp × List Bool) (st : SAPState)
    (hinv : SAPStateInv H nizk M n k crs st)
    {res : List Bool × SAPState}
    (hres : res ∈ (ProbComp.eval
      (sapClosedHandler H nizk M Sig Q n k crs sk request st)).support) :
    SAPStateInv H nizk M n k crs res.2 := by
  unfold sapClosedHandler at hres
  split_ifs at hres with hop0 hop1 hop2
  · unfold sapIssueStep at hres
    split_ifs at hres with hguard0
    · simp only [pmf_norm, PMF.mem_support_bind_iff] at hres
      obtain ⟨sid, hsid, nonce, hnonce, htail⟩ := hres
      have hsidL : sid.length = n := BitString.length_of_mem_support_uniformList
        (BitString.eval_sampleList n ▸ hsid)
      have hnonceL : nonce.length = n := BitString.length_of_mem_support_uniformList
        (BitString.eval_sampleList n ▸ hnonce)
      split_ifs at htail with hdup
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htail
        subst htail; exact hinv
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htail
        subst htail
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard0
        refine ⟨fun s hs => ?_, hinv.2.1, hinv.2.2⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨hsidL, hnonceL, hguard0.1.1, hguard0.1.2, hguard0.2⟩
        · exact hinv.1 s hs
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres; exact hinv
  · unfold sapSearchClosedStep at hres
    by_cases hguard1 : (decide ((decSearchReq.decode request.2).2.1.length ≤ n) &&
        !st.searched.any (fun s => s.sessionId == (decSearchReq.decode request.2).1)) = true
    · simp only [hguard1, ↓reduceIte] at hres
      cases hfind : st.issued.find?
          (fun s => s.sessionId == (decSearchReq.decode request.2).1) with
      | none =>
        simp only [hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres; exact hinv
      | some isess =>
        rw [hfind] at hres; dsimp only at hres
        split_ifs at hres with hclog
        · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
          obtain ⟨sig, _, rfl⟩ := hres
          have hisess := hinv.1 isess (List.mem_of_find?_eq_some hfind)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard1 hclog
          refine ⟨hinv.1, fun s hs => ?_, hinv.2.2⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · refine ⟨hisess.1, hisess.2.1, hisess.2.2.1, hisess.2.2.2.1, hisess.2.2.2.2,
              hguard1.1, rfl, (M.commit_depth_le k _).trans hclog,
              (M.commit_rootHash_length k _).trans hk, rfl⟩
          · exact hinv.2.1 s hs
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres; exact hinv
    · simp only [Bool.eq_false_iff.mpr hguard1, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres; exact hinv
  · unfold sapProveStep at hres
    cases hfind : st.searched.find?
      (fun s => s.sessionId == (decProveReq.decode request.2).1) with
    | none =>
      simp only [hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres; exact hinv
    | some sess =>
      rw [hfind] at hres; dsimp only at hres
      split_ifs at hres with hrel
      · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
        obtain ⟨π, hπ, rfl⟩ := hres
        refine ⟨hinv.1, hinv.2.1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨nizk.complete n crs hcrs _ _ hrel π hπ, rfl⟩
        · exact hinv.2.2 e he
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres; exact hinv
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    unfold sapVerifyStep
    split_ifs
    · exact hinv
    · cases st.searched.find? (fun s => s.sessionId == (decVerifyReq.decode request.2).1) with
      | none => exact hinv
      | some sess =>
        dsimp only
        split_ifs <;> exact hinv

/-- Every final state reachable by running a `SAPAdversary` against `sapClosedHandler` satisfies
`SAPStateInv`. -/
theorem sapStateInv_of_mem_support_run_sapClosedHandler
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} {Q : SearchProtocol}
    {n : ℕ} {k crs pk sk : List Bool}
    (hk : k.length = n) (hcrs : crs ∈ (ProbComp.eval (nizk.setup n)).support)
    (adv : SAPAdversary)
    {out : SAPOutput} {st : SAPState}
    (hmem : (out, st) ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (sapClosedHandler H nizk M Sig Q n k crs sk))
      (adv n (encodeSAPPublicParams k crs pk))).run SAPState.empty)).support) :
    SAPStateInv H nizk M n k crs st := by
  rw [ProbOracleComp.eval_run_interpret] at hmem
  exact ProbOracleComp.run_interpret_invariant
    (oracle := fun q s => ProbComp.eval (sapClosedHandler H nizk M Sig Q n k crs sk q s))
    (invariant := SAPStateInv H nizk M n k crs)
    (fun q s hs a s' hres => sapClosedHandler_preserves_inv hk hcrs q s hs hres)
    (adv n (encodeSAPPublicParams k crs pk))
    SAPState.empty (sapStateInv_empty H nizk M n k crs) out st hmem

/-! ### Exact Distributional Equivalence Between Open and Closed Handlers -/

/-- **Simulation equivalence**: running `sapOpenHandler` (with signature length truncation
`sigBound`) against `Sig.signingOracle sk` produces the exact same distribution as running
`sapClosedHandler` with `Sig.sign sk`, with the external signing oracle's query log equal to
`finalState.signedReceipts`. -/
theorem eval_run_sapOpenHandler_eq
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {Sig : WordSignatureScheme} {Q : SearchProtocol}
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {k crs pk sk : List Bool}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (Sig.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (adv : SAPAdversary) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (Sig.signingOracle sk))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (sapOpenHandler H nizk M Q sigBound n k crs))
        (adv n (encodeSAPPublicParams k crs pk))).run SAPState.empty)).run []) =
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (sapClosedHandler H nizk M Sig Q n k crs sk))
      (adv n (encodeSAPPublicParams k crs pk))).run SAPState.empty)).map
      (fun (out, st) => ((out, st), st.signedReceipts)) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.eval_run_interpret,
    ← ProbOracleComp.runWith_eq_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret]
  have hmap := ProbOracleComp.runWith_run_interpret_map
    (inner := sapOpenHandler H nizk M Q sigBound n k crs)
    (oOuter := fun q s => ProbComp.eval (Sig.signingOracle sk q s))
    (oSimple := fun q s => ProbComp.eval (sapClosedHandler H nizk M Sig Q n k crs sk q s))
    (rep₂ := id) (repE := SAPState.signedReceipts)
    (fun q st => by
      dsimp only [StateT.run, id_eq]
      unfold sapClosedHandler sapOpenHandler
      split_ifs with hop0 hop1 hop2
      · rw [ProbOracleComp.runWith_sample]
        simp only [pmf_norm]
        apply Probability.PMF.bind_congr_on_support
        intro res hres
        have heq : res.2.signedReceipts = st.signedReceipts := by
          unfold sapIssueStep at hres
          split_ifs at hres with hguard0
          · simp only [pmf_norm, PMF.mem_support_bind_iff] at hres
            obtain ⟨_, _, _, _, htail⟩ := hres
            split_ifs at htail <;>
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htail
              subst htail; cases st; simp
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            subst hres; rfl
        simp [heq]
      · unfold sapSearchClosedStep sapSearchOpenStep
        by_cases hguard1 : (decide ((decSearchReq.decode q.2).2.1.length ≤ n) &&
            !st.searched.any (fun s => s.sessionId == (decSearchReq.decode q.2).1)) = true
        · simp only [hguard1, ↓reduceIte]
          cases hfind : st.issued.find? (fun s => s.sessionId == (decSearchReq.decode q.2).1) with
          | none => simp [ProbOracleComp.runWith_pure, pmf_norm]
          | some isess =>
            dsimp only
            split_ifs with hclog
            · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
                WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
                SignatureScheme.signingOracleOn, ite_true, pmf_norm]
              apply Probability.PMF.bind_congr_on_support
              intro sig hsig
              have htake : List.take (sigBound n (receiptPayload isess.sessionId isess.nonce
                  isess.expiry (encodeCommitment (M.commit k (Q.matchTokens
                    (decSearchReq.decode q.2).2.2))) (decSearchReq.decode q.2).2.1
                  isess.policyVersion isess.epoch).length) sig = sig :=
                List.take_of_length_le (hbound _ sig hsig)
              cases st
              simp only [Prod.map_apply, id_eq, htake, SAPState.signedReceipts_mk,
                SessionRecord.receiptMsg_mk, List.map_cons]
            · simp [ProbOracleComp.runWith_pure, pmf_norm]
        · simp [hguard1, ProbOracleComp.runWith_pure, pmf_norm]
      · rw [ProbOracleComp.runWith_sample]
        simp only [pmf_norm]
        apply Probability.PMF.bind_congr_on_support
        intro res hres
        have heq : res.2.signedReceipts = st.signedReceipts := by
          unfold sapProveStep at hres
          cases hfind : st.searched.find? (fun s => s.sessionId == (decProveReq.decode q.2).1) with
          | none =>
            simp only [hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            subst hres; rfl
          | some sess =>
            rw [hfind] at hres; dsimp only at hres
            split_ifs at hres with hrel
            · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
              obtain ⟨_, _, rfl⟩ := hres; cases st; simp
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              subst hres; rfl
        simp [heq]
      · have heq : (sapVerifyStep H nizk M k crs q.2 st).2.signedReceipts = st.signedReceipts := by
          unfold sapVerifyStep
          split_ifs
          · rfl
          · cases st.searched.find? (fun s => s.sessionId == (decVerifyReq.decode q.2).1) with
            | none => rfl
            | some sess => dsimp only; split_ifs <;> (cases st; simp)
        simp [ProbOracleComp.runWith_pure, pmf_norm, heq])
    (adv n (encodeSAPPublicParams k crs pk)) SAPState.empty
  simpa only [id_eq, SAPState.signedReceipts_empty] using hmap

/-! ### Shared PPT Certificates for Per-Oracle Steps -/

private theorem isPPTOn_sapIssueStep {α : Type} {encA : α ↪ List Bool}
    {n : α → ℕ} {req : α → List Bool} {st : α → SAPState}
    (hn : ComputableInPolyTime n encA encUnary)
    (hreq : ComputableInPolyTime req encA encBits)
    (hst : ComputableInPolyTime st encA encSAPState) :
    IsPPTOn encA (encPair encBits encSAPState) (fun a => sapIssueStep (n a) (req a) (st a)) := by
  have hdec := decIssueReq.computableInPolyTime.comp hreq
  have hpv := hdec.fst'
  have hepoch := hdec.snd'.fst'
  have hexp := hdec.snd'.snd'
  have hexpBits : ComputableInPolyTime (fun a => encNat (decIssueReq.decode (req a)).2.2)
      encA encBits := hexp.of_enc_eq fun _ => rfl
  have hguard : ComputableInPolyTime
      (fun a =>
        decide ((decIssueReq.decode (req a)).1.length ≤ n a) &&
          decide ((decIssueReq.decode (req a)).2.1.length ≤ n a) &&
          decide ((encNat (decIssueReq.decode (req a)).2.2).length ≤ n a)) encA encBool :=
    ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hpv) hn).bool_and'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hepoch) hn)).bool_and'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hexpBits) hn)
  refine IsPPTOn.cond hguard ?_ ((ComputableInPolyTime.const []).prod hst).isPPTOn
  refine (isPPTOn_sampleList.preprocess hn).bind_with ?_
  refine (isPPTOn_sampleList.preprocess (hn.comp (ComputableInPolyTime.fst _ _))).bind_with ?_
  let E2 := encPair (encPair encA encBits) encBits
  have hbase : ComputableInPolyTime (fun q : (α × List Bool) × List Bool => q.1.1) E2 encA :=
    (ComputableInPolyTime.fst _ _).fst'
  have hsid : ComputableInPolyTime (fun q : (α × List Bool) × List Bool => q.1.2) E2 encBits :=
    (ComputableInPolyTime.fst _ _).snd'
  have hnonce : ComputableInPolyTime (fun q : (α × List Bool) × List Bool => q.2) E2 encBits :=
    ComputableInPolyTime.snd _ _
  have hst2 := hst.comp hbase
  have hiss2 := encSAPState_issued_polyTime hst2
  have hdup : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool =>
        (st q.1.1).issued.any (fun s => s.sessionId == q.1.2))
      E2 encBool :=
    (ComputableInPolyTime.anyWithInput (test := fun q s => s.sessionId == q.1.2) hiss2
      ((ComputableInPolyTime.beq (encB := encBits)
        (encIssuedSession_sessionId_polyTime (ComputableInPolyTime.snd _ _))
        (hsid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)).of_enc_eq
      fun _ => rfl
  have hentry := encIssuedSession_mk_polyTime hsid hnonce (hexp.comp hbase) (hpv.comp hbase)
    (hepoch.comp hbase)
  have hnewSt := encSAPState_mk_polyTime (ComputableInPolyTime.cons' hentry hiss2)
    (encSAPState_searched_polyTime hst2) (encSAPState_proofLog_polyTime hst2)
    (encSAPState_consumedIds_polyTime hst2)
  have hrep := (hsid.prod hnonce).encoding_comp
  exact IsPPTOn.cond hdup ((ComputableInPolyTime.const []).prod hst2).isPPTOn
    (hrep.prod hnewSt).isPPTOn

private theorem isPPTOn_sapProveStep {α : Type} {encA : α ↪ List Bool}
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k crs req : α → List Bool} {st : α → SAPState}
    (hk : ComputableInPolyTime k encA encBits)
    (hcrs : ComputableInPolyTime crs encA encBits)
    (hreq : ComputableInPolyTime req encA encBits)
    (hst : ComputableInPolyTime st encA encSAPState) :
    IsPPTOn encA (encPair encBits encSAPState)
      (fun a => sapProveStep H nizk (k a) (crs a) (req a) (st a)) := by
  have hdec := decProveReq.computableInPolyTime.comp hreq
  have hsid := hdec.fst'
  have hdrop := hdec.snd'.fst'
  have hgeo := hdec.snd'.snd'.fst'
  have hwit := hdec.snd'.snd'.snd'
  have hsea := encSAPState_searched_polyTime hst
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a s => s.sessionId == (decProveReq.decode (req a)).1) hsea
    ((ComputableInPolyTime.beq (encB := encBits)
      (encSessionRecord_sessionId_polyTime (ComputableInPolyTime.snd _ _))
      (hsid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)
  have hisSome := ComputableInPolyTime.optionIsSome hfind
  have hsess := ComputableInPolyTime.optionGetDWithInput hfind (.const default)
  have hrel := nizk.computableInPolyTime_relation_comp hgeo hwit
  have hcd := computableInPolyTime_fullDigest hH_poly hk hdrop
    (encSessionRecord_policyVersion_polyTime hsess)
    (encSessionRecord_epoch_polyTime hsess)
    (encSessionRecord_nonce_polyTime hsess)
    (computableInPolyTime_encodeCommitment (encSessionRecord_commitment_polyTime hsess))
  have hpub := encPublicInput_mk_polyTime hgeo hcd
  have hsome : IsPPTOn encA (encPair encBits encSAPState) (fun a =>
      let sess := ((st a).searched.find?
        (fun s => s.sessionId == (decProveReq.decode (req a)).1)).getD default
      if nizk.relation (decProveReq.decode (req a)).2.2.1
          (decProveReq.decode (req a)).2.2.2 then do
        let cd := fullDigest H (k a) (decProveReq.decode (req a)).2.1
          sess.policyVersion sess.epoch sess.nonce (encodeCommitment sess.commitment)
        let pub : PublicInput := ⟨(decProveReq.decode (req a)).2.2.1, cd⟩
        let π ← nizk.prove (crs a) pub (decProveReq.decode (req a)).2.2.2
        let logEntry : ProofLogEntry :=
          ⟨π, pub, (decProveReq.decode (req a)).2.1,
            sess.policyVersion, sess.epoch, sess.nonce, sess.commitment⟩
        return (encPair encBits encPublicInput (π, pub),
          ⟨(st a).issued, (st a).searched, logEntry :: (st a).proofLog, (st a).consumedIds⟩)
      else return ([], st a)) := by
    refine IsPPTOn.cond hrel ?_ ((ComputableInPolyTime.const []).prod hst).isPPTOn
    refine (nizk.prove_ppt.preprocess (hcrs.prod (hpub.prod hwit))).bind_with ?_
    have hb := ComputableInPolyTime.fst encA encBits
    have hπ := ComputableInPolyTime.snd encA encBits
    have hsess2 := hsess.comp hb
    have hpub2 := hpub.comp hb
    have hst2 := hst.comp hb
    have hlogEntry := encProofLogEntry_mk_polyTime hπ hpub2 (hdrop.comp hb)
      (encSessionRecord_policyVersion_polyTime hsess2)
      (encSessionRecord_epoch_polyTime hsess2)
      (encSessionRecord_nonce_polyTime hsess2)
      (encSessionRecord_commitment_polyTime hsess2)
    have hrep := (hπ.prod hpub2).encoding_comp
    have hnewSt := encSAPState_mk_polyTime (encSAPState_issued_polyTime hst2)
      (encSAPState_searched_polyTime hst2)
      (ComputableInPolyTime.cons' hlogEntry (encSAPState_proofLog_polyTime hst2))
      (encSAPState_consumedIds_polyTime hst2)
    exact (hrep.prod hnewSt).isPPTOn
  exact (IsPPTOn.cond hisSome hsome ((ComputableInPolyTime.const []).prod hst).isPPTOn).congr
    fun a => by
      unfold sapProveStep
      cases h : (st a).searched.find? (fun s => s.sessionId == (decProveReq.decode (req a)).1) <;>
        simp

private theorem computableInPolyTime_sapVerifyStep {α : Type} {encA : α ↪ List Bool}
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k crs req : α → List Bool} {st : α → SAPState}
    (hk : ComputableInPolyTime k encA encBits)
    (hcrs : ComputableInPolyTime crs encA encBits)
    (hreq : ComputableInPolyTime req encA encBits)
    (hst : ComputableInPolyTime st encA encSAPState) :
    ComputableInPolyTime (fun a => sapVerifyStep H nizk M (k a) (crs a) (req a) (st a))
      encA (encPair encBits encSAPState) := by
  have hdec := decVerifyReq.computableInPolyTime.comp hreq
  have hsid := hdec.fst'
  have hnow := hdec.snd'.fst'
  have hτ := hdec.snd'.snd'
  have hcons := encSAPState_consumedIds_polyTime hst
  have hsea := encSAPState_searched_polyTime hst
  have hhasCons : ComputableInPolyTime
      (fun a => (st a).consumedIds.contains (decVerifyReq.decode (req a)).1) encA encBool :=
    (ComputableInPolyTime.anyWithInput
      (test := fun a x => x == (decVerifyReq.decode (req a)).1) hcons
      ((ComputableInPolyTime.beq (encB := encBits)
        (ComputableInPolyTime.snd _ _)
        (hsid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)).of_enc_eq
      fun a => by
        congr 1
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.any_eq_true]
        simp only [beq_iff_eq]
        exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a s => s.sessionId == (decVerifyReq.decode (req a)).1) hsea
    ((ComputableInPolyTime.beq (encB := encBits)
      (encSessionRecord_sessionId_polyTime (ComputableInPolyTime.snd _ _))
      (hsid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)
  have hisSome := ComputableInPolyTime.optionIsSome hfind
  have hsess := ComputableInPolyTime.optionGetDWithInput hfind (.const default)
  have hver := computableInPolyTime_verifyFull nizk M hH_poly hk hcrs hsess hnow hτ
  have haccept := (ComputableInPolyTime.const (encOut := encBits) [true]).prod
    (encSAPState_mk_polyTime (encSAPState_issued_polyTime hst) hsea
      (encSAPState_proofLog_polyTime hst) (ComputableInPolyTime.cons' hsid hcons))
  have hreject := (ComputableInPolyTime.const (encOut := encBits) [false]).prod hst
  exact (ComputableInPolyTime.ite' hhasCons hreject
    (ComputableInPolyTime.ite' hisSome (ComputableInPolyTime.ite' hver haccept hreject)
      hreject)).of_enc_eq fun a => by
    congr 1
    unfold sapVerifyStep
    cases hc : (st a).consumedIds.contains (decVerifyReq.decode (req a)).1
    · cases h : (st a).searched.find?
        (fun s => s.sessionId == (decVerifyReq.decode (req a)).1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some,
          Option.getD_some, Function.comp_apply]
    · simp only [↓reduceIte]

private theorem isPPTOn_sapSearchClosedStep {α : Type} {encA : α ↪ List Bool}
    (M : MerkleAuthScheme) (Sig : WordSignatureScheme) (Q : SearchProtocol)
    {n : α → ℕ} {k sk req : α → List Bool} {st : α → SAPState}
    (hn : ComputableInPolyTime n encA encUnary)
    (hk : ComputableInPolyTime k encA encBits)
    (hsk : ComputableInPolyTime sk encA encBits)
    (hreq : ComputableInPolyTime req encA encBits)
    (hst : ComputableInPolyTime st encA encSAPState) :
    IsPPTOn encA (encPair encBits encSAPState)
      (fun a => sapSearchClosedStep M Sig Q (n a) (k a) (sk a) (req a) (st a)) := by
  have hdec := decSearchReq.computableInPolyTime.comp hreq
  have hsid := hdec.fst'
  have hmode := hdec.snd'.fst'
  have htok := hdec.snd'.snd'
  have hsea := encSAPState_searched_polyTime hst
  have hiss := encSAPState_issued_polyTime hst
  have hguard : ComputableInPolyTime
      (fun a =>
        decide ((decSearchReq.decode (req a)).2.1.length ≤ n a) &&
          !(st a).searched.any (fun s => s.sessionId == (decSearchReq.decode (req a)).1))
      encA encBool :=
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hmode) hn).bool_and'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput
          (test := fun a s => s.sessionId == (decSearchReq.decode (req a)).1) hsea
          ((ComputableInPolyTime.beq (encB := encBits)
            (encSessionRecord_sessionId_polyTime (ComputableInPolyTime.snd _ _))
            (hsid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)))
  refine IsPPTOn.cond hguard ?_ ((ComputableInPolyTime.const []).prod hst).isPPTOn
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a s => s.sessionId == (decSearchReq.decode (req a)).1) hiss
    ((ComputableInPolyTime.beq (encB := encBits)
      (encIssuedSession_sessionId_polyTime (ComputableInPolyTime.snd _ _))
      (hsid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)
  have hisSome := ComputableInPolyTime.optionIsSome hfind
  have hisess := ComputableInPolyTime.optionGetDWithInput hfind (.const default)
  have hR := Q.matchTokens_polyTime.comp htok
  have hclog := ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.unary_clog_const 2).comp
      ((ComputableInPolyTime.length_list encBits).comp hR)) hn
  have hcomm := M.computableInPolyTime_commit_comp hk hR
  have hpayload := computableInPolyTime_receiptPayload
    (encIssuedSession_sessionId_polyTime hisess)
    (encIssuedSession_nonce_polyTime hisess)
    (encIssuedSession_expiry_polyTime hisess)
    (computableInPolyTime_encodeCommitment hcomm) hmode
    (encIssuedSession_policyVersion_polyTime hisess)
    (encIssuedSession_epoch_polyTime hisess)
  have hsome : IsPPTOn encA (encPair encBits encSAPState) (fun a =>
      let isess := ((st a).issued.find?
        (fun s => s.sessionId == (decSearchReq.decode (req a)).1)).getD default
      if decide (Nat.clog 2 (Q.matchTokens (decSearchReq.decode (req a)).2.2).length ≤ n a) then do
        let R := Q.matchTokens (decSearchReq.decode (req a)).2.2
        let comm := M.commit (k a) R
        let payload := receiptPayload isess.sessionId isess.nonce isess.expiry
          (encodeCommitment comm) (decSearchReq.decode (req a)).2.1
          isess.policyVersion isess.epoch
        let sig ← Sig.sign (sk a) payload
        let srec : SessionRecord :=
          ⟨isess.sessionId, isess.nonce, isess.expiry, isess.policyVersion, isess.epoch,
            (decSearchReq.decode (req a)).2.1, R, comm, false⟩
        return (encPair (encList encBits) (encPair encMerkleCommitment encBits) (R, (comm, sig)),
          ⟨(st a).issued, srec :: (st a).searched, (st a).proofLog, (st a).consumedIds⟩)
      else return ([], st a)) := by
    refine IsPPTOn.cond hclog ?_ ((ComputableInPolyTime.const []).prod hst).isPPTOn
    refine (Sig.isPPTOn_sign_comp hsk hpayload).bind_with ?_
    have hb := ComputableInPolyTime.fst encA encBits
    have hsig := ComputableInPolyTime.snd encA encBits
    have hisess2 := hisess.comp hb
    have hR2 := hR.comp hb
    have hcomm2 := hcomm.comp hb
    have hst2 := hst.comp hb
    have hsrec := encSessionRecord_mk_polyTime
      (encIssuedSession_sessionId_polyTime hisess2)
      (encIssuedSession_nonce_polyTime hisess2)
      (encIssuedSession_expiry_polyTime hisess2)
      (encIssuedSession_policyVersion_polyTime hisess2)
      (encIssuedSession_epoch_polyTime hisess2)
      (hmode.comp hb) hR2 hcomm2 (.const false)
    have hrep := (hR2.prod (hcomm2.prod hsig)).encoding_comp
    have hnewSt := encSAPState_mk_polyTime (encSAPState_issued_polyTime hst2)
      (ComputableInPolyTime.cons' hsrec (encSAPState_searched_polyTime hst2))
      (encSAPState_proofLog_polyTime hst2) (encSAPState_consumedIds_polyTime hst2)
    exact (hrep.prod hnewSt).isPPTOn
  exact (IsPPTOn.cond hisSome hsome ((ComputableInPolyTime.const []).prod hst).isPPTOn).congr
    fun a => by
      cases h : (st a).issued.find? (fun s => s.sessionId == (decSearchReq.decode (req a)).1) <;>
        simp

private theorem isOraclePPTOn_sapSearchOpenStep {α : Type} {encA : α ↪ List Bool}
    (M : MerkleAuthScheme) (Q : SearchProtocol) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {n : α → ℕ} {k req : α → List Bool} {st : α → SAPState}
    (hn : ComputableInPolyTime n encA encUnary)
    (hk : ComputableInPolyTime k encA encBits)
    (hreq : ComputableInPolyTime req encA encBits)
    (hst : ComputableInPolyTime st encA encSAPState) :
    IsOraclePPTOn (Operation := Unit) encA (encPair encBits encSAPState)
      (fun a => sapSearchOpenStep M Q sigBound (n a) (k a) (req a) (st a)) := by
  have hdec := decSearchReq.computableInPolyTime.comp hreq
  have hsid := hdec.fst'
  have hmode := hdec.snd'.fst'
  have htok := hdec.snd'.snd'
  have hsea := encSAPState_searched_polyTime hst
  have hiss := encSAPState_issued_polyTime hst
  have hguard : ComputableInPolyTime
      (fun a =>
        decide ((decSearchReq.decode (req a)).2.1.length ≤ n a) &&
          !(st a).searched.any (fun s => s.sessionId == (decSearchReq.decode (req a)).1))
      encA encBool :=
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hmode) hn).bool_and'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput
          (test := fun a s => s.sessionId == (decSearchReq.decode (req a)).1) hsea
          ((ComputableInPolyTime.beq (encB := encBits)
            (encSessionRecord_sessionId_polyTime (ComputableInPolyTime.snd _ _))
            (hsid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)))
  refine IsOraclePPTOn.cond hguard ?_
    (((ComputableInPolyTime.const []).prod hst).isPPTOn.isOraclePPTOn)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a s => s.sessionId == (decSearchReq.decode (req a)).1) hiss
    ((ComputableInPolyTime.beq (encB := encBits)
      (encIssuedSession_sessionId_polyTime (ComputableInPolyTime.snd _ _))
      (hsid.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl)
  have hisSome := ComputableInPolyTime.optionIsSome hfind
  have hisess := ComputableInPolyTime.optionGetDWithInput hfind (.const default)
  have hR := Q.matchTokens_polyTime.comp htok
  have hclog := ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.unary_clog_const 2).comp
      ((ComputableInPolyTime.length_list encBits).comp hR)) hn
  have hcomm := M.computableInPolyTime_commit_comp hk hR
  have hpayload := computableInPolyTime_receiptPayload
    (encIssuedSession_sessionId_polyTime hisess)
    (encIssuedSession_nonce_polyTime hisess)
    (encIssuedSession_expiry_polyTime hisess)
    (computableInPolyTime_encodeCommitment hcomm) hmode
    (encIssuedSession_policyVersion_polyTime hisess)
    (encIssuedSession_epoch_polyTime hisess)
  have hlim := hsigBound.comp (hn.prod (ComputableInPolyTime.length_bits.comp hpayload))
  have hsome : IsOraclePPTOn (Operation := Unit) encA (encPair encBits encSAPState) (fun a =>
      let isess := ((st a).issued.find?
        (fun s => s.sessionId == (decSearchReq.decode (req a)).1)).getD default
      if decide (Nat.clog 2 (Q.matchTokens (decSearchReq.decode (req a)).2.2).length ≤ n a) then do
        let R := Q.matchTokens (decSearchReq.decode (req a)).2.2
        let comm := M.commit (k a) R
        let payload := receiptPayload isess.sessionId isess.nonce isess.expiry
          (encodeCommitment comm) (decSearchReq.decode (req a)).2.1
          isess.policyVersion isess.epoch
        let sig ← List.take (sigBound (n a) payload.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), payload)
        let srec : SessionRecord :=
          ⟨isess.sessionId, isess.nonce, isess.expiry, isess.policyVersion, isess.epoch,
            (decSearchReq.decode (req a)).2.1, R, comm, false⟩
        return (encPair (encList encBits) (encPair encMerkleCommitment encBits) (R, (comm, sig)),
          ⟨(st a).issued, srec :: (st a).searched, (st a).proofLog, (st a).consumedIds⟩)
      else return ([], st a)) := by
    refine IsOraclePPTOn.cond hclog ?_
      (((ComputableInPolyTime.const []).prod hst).isPPTOn.isOraclePPTOn)
    refine (IsOraclePPTOn.query_take () hpayload hlim).bind_with ?_
    have hb := ComputableInPolyTime.fst encA encBits
    have hsig := ComputableInPolyTime.snd encA encBits
    have hisess2 := hisess.comp hb
    have hR2 := hR.comp hb
    have hcomm2 := hcomm.comp hb
    have hst2 := hst.comp hb
    have hsrec := encSessionRecord_mk_polyTime
      (encIssuedSession_sessionId_polyTime hisess2)
      (encIssuedSession_nonce_polyTime hisess2)
      (encIssuedSession_expiry_polyTime hisess2)
      (encIssuedSession_policyVersion_polyTime hisess2)
      (encIssuedSession_epoch_polyTime hisess2)
      (hmode.comp hb) hR2 hcomm2 (.const false)
    have hrep := (hR2.prod (hcomm2.prod hsig)).encoding_comp
    have hnewSt := encSAPState_mk_polyTime (encSAPState_issued_polyTime hst2)
      (ComputableInPolyTime.cons' hsrec (encSAPState_searched_polyTime hst2))
      (encSAPState_proofLog_polyTime hst2) (encSAPState_consumedIds_polyTime hst2)
    exact ((hrep.prod hnewSt).isPPTOn).isOraclePPTOn
  exact (IsOraclePPTOn.cond hisSome hsome
    (((ComputableInPolyTime.const []).prod hst).isPPTOn.isOraclePPTOn)).congr fun a => by
      intro _ _ _
      cases h : (st a).issued.find? (fun s => s.sessionId == (decSearchReq.decode (req a)).1) <;>
        simp

/-! ### Shared Resource-Growth Lemmas and Full Run Certificates -/

private def sapResFn (cQ dQ cS dS cP dP n kL crsL skOrN qL : ℕ) : ℕ :=
  let rBound := cQ * (qL + 1) ^ dQ
  let payMax := 2 * domainSbppReceipt.length + 20 * n + 4 * kL + 20
  let sigMax := cS * (2 * skOrN + 1 + payMax + 1) ^ dS
  let proofMax := cP * (2 * crsL + 1 + (2 * (2 * qL + 1 + kL) + 1 + qL) + 1) ^ dP
  16 * (16 * n + 4 * kL + 4 * qL + rBound + sigMax + proofMax + 50)

private theorem computableInPolyTime_sapResFn {α : Type} {encA : α ↪ List Bool}
    (cQ dQ cS dS cP dP : ℕ) {n kL crsL skOrN qL : α → ℕ}
    (hn : ComputableInPolyTime n encA encUnary)
    (hkL : ComputableInPolyTime kL encA encUnary)
    (hcrsL : ComputableInPolyTime crsL encA encUnary)
    (hsk : ComputableInPolyTime skOrN encA encUnary)
    (hqL : ComputableInPolyTime qL encA encUnary) :
    ComputableInPolyTime
      (fun a => sapResFn cQ dQ cS dS cP dP (n a) (kL a) (crsL a) (skOrN a) (qL a))
      encA encUnary := by
  have add := @ComputableInPolyTime.unary_add' α encA
  have mul := @ComputableInPolyTime.unary_mul' α encA
  have cst (m : ℕ) : ComputableInPolyTime (fun _ : α => m) encA encUnary := .const m
  have hrBound : ComputableInPolyTime (fun a => cQ * (qL a + 1) ^ dQ) encA encUnary :=
    mul (cst cQ) ((ComputableInPolyTime.unary_pow dQ).comp (add hqL (cst 1)))
  have hpayMax : ComputableInPolyTime
      (fun a => 2 * domainSbppReceipt.length + 20 * n a + 4 * kL a + 20) encA encUnary :=
    add (add (add (cst (2 * domainSbppReceipt.length)) (mul (cst 20) hn)) (mul (cst 4) hkL))
      (cst 20)
  have hsigMax : ComputableInPolyTime
      (fun a => cS * (2 * skOrN a + 1 +
        (2 * domainSbppReceipt.length + 20 * n a + 4 * kL a + 20) + 1) ^ dS) encA encUnary :=
    mul (cst cS) ((ComputableInPolyTime.unary_pow dS).comp
      (add (add (add (mul (cst 2) hsk) (cst 1)) hpayMax) (cst 1)))
  have hproofMax : ComputableInPolyTime
      (fun a => cP * (2 * crsL a + 1 + (2 * (2 * qL a + 1 + kL a) + 1 + qL a) + 1) ^ dP)
      encA encUnary :=
    mul (cst cP) ((ComputableInPolyTime.unary_pow dP).comp
      (add (add (add (mul (cst 2) hcrsL) (cst 1))
        (add (add (mul (cst 2) (add (add (mul (cst 2) hqL) (cst 1)) hkL)) (cst 1)) hqL))
        (cst 1)))
  exact mul (cst 16)
    (add (add (add (add (add (add (mul (cst 16) hn) (mul (cst 4) hkL)) (mul (cst 4) hqL))
      hrBound) hsigMax) hproofMax) (cst 50))

private def SAPStateLenInv (n kLen : ℕ) (st : SAPState) : Prop :=
  (∀ s ∈ st.issued,
    s.sessionId.length = n ∧ s.nonce.length = n ∧
    s.policyVersion.length ≤ n ∧ s.epoch.length ≤ n ∧ (encNat s.expiry).length ≤ n) ∧
  (∀ s ∈ st.searched,
    s.sessionId.length = n ∧ s.nonce.length = n ∧
    s.policyVersion.length ≤ n ∧ s.epoch.length ≤ n ∧ (encNat s.expiry).length ≤ n ∧
    s.mode.length ≤ n ∧ s.commitment.depth ≤ n ∧ s.commitment.rootHash.length = kLen)

private theorem sapStateLenInv_empty (n kLen : ℕ) : SAPStateLenInv n kLen SAPState.empty := by
  refine ⟨?_, ?_⟩ <;> simp

private theorem sapIssueStep_bounds {n kLen : ℕ} {req : List Bool} {st : SAPState}
    (hinv : SAPStateLenInv n kLen st) {res : List Bool × SAPState}
    (hres : res ∈ (ProbComp.eval (sapIssueStep n req st)).support) :
    SAPStateLenInv n kLen res.2 ∧
      res.1.length ≤ 4 * n + 4 ∧
      (encSAPState res.2).length ≤ (encSAPState st).length + 160 * n + 180 := by
  unfold sapIssueStep at hres
  split_ifs at hres with hguard0
  · simp only [pmf_norm, PMF.mem_support_bind_iff] at hres
    obtain ⟨sid, hsid, nonce, hnonce, htail⟩ := hres
    have hsidL : sid.length = n := BitString.length_of_mem_support_uniformList
      (BitString.eval_sampleList n ▸ hsid)
    have hnonceL : nonce.length = n := BitString.length_of_mem_support_uniformList
      (BitString.eval_sampleList n ▸ hnonce)
    split_ifs at htail with hdup
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htail
      subst htail; exact ⟨hinv, by simp, by dsimp; omega⟩
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htail
      subst htail
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard0
      have hent : sid.length = n ∧ nonce.length = n ∧
          (decIssueReq.decode req).1.length ≤ n ∧
          (decIssueReq.decode req).2.1.length ≤ n ∧
          (encNat (decIssueReq.decode req).2.2).length ≤ n :=
        ⟨hsidL, hnonceL, hguard0.1.1, hguard0.1.2, hguard0.2⟩
      refine ⟨⟨fun s hs => ?_, hinv.2⟩, ?_, ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact hent
        · exact hinv.1 s hs
      · simp only [length_encPair, encBits_apply, hsidL, hnonceL]; omega
      · rw [length_encSAPState_eq, length_encSAPState_eq]
        simp only [encList_cons, List.length_append, length_frame]
        have hlenE := length_encIssuedSession_bound
          (s := ⟨sid, nonce, (decIssueReq.decode req).2.2,
            (decIssueReq.decode req).1, (decIssueReq.decode req).2.1⟩) hent
        omega
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres; exact ⟨hinv, by simp, by dsimp; omega⟩

private theorem sapSearchStep_accept_bounds
    {M : MerkleAuthScheme} {Q : SearchProtocol}
    {n rBound sigMax : ℕ} {k req sig : List Bool} {st : SAPState} {isess : IssuedSession}
    (hinv : SAPStateLenInv n k.length st)
    (hmem : isess ∈ st.issued)
    (hmode : (decSearchReq.decode req).2.1.length ≤ n)
    (hclog : Nat.clog 2 (Q.matchTokens (decSearchReq.decode req).2.2).length ≤ n)
    (hRL : (encList encBits (Q.matchTokens (decSearchReq.decode req).2.2)).length ≤ rBound)
    (hsigB : sig.length ≤ sigMax) :
    let R := Q.matchTokens (decSearchReq.decode req).2.2
    let comm := M.commit k R
    let srec : SessionRecord :=
      ⟨isess.sessionId, isess.nonce, isess.expiry, isess.policyVersion, isess.epoch,
        (decSearchReq.decode req).2.1, R, comm, false⟩
    let st' : SAPState := ⟨st.issued, srec :: st.searched, st.proofLog, st.consumedIds⟩
    let reply := encPair (encList encBits) (encPair encMerkleCommitment encBits) (R, (comm, sig))
    SAPStateLenInv n k.length st' ∧
      reply.length ≤ 2 * rBound + 4 * n + 2 * k.length + sigMax + 10 ∧
      (encSAPState st').length ≤
        (encSAPState st).length + 8 * rBound + 120 * n + 8 * k.length + 120 := by
  have hisess := hinv.1 isess hmem
  have hcommD : (M.commit k (Q.matchTokens (decSearchReq.decode req).2.2)).depth ≤ n :=
    (M.commit_depth_le k _).trans hclog
  have hcommR : (M.commit k (Q.matchTokens (decSearchReq.decode req).2.2)).rootHash.length =
      k.length := M.commit_rootHash_length k _
  have hcm := length_encMerkleCommitment (M.commit k (Q.matchTokens (decSearchReq.decode req).2.2))
  have hsrecInv :
      isess.sessionId.length = n ∧ isess.nonce.length = n ∧
      isess.policyVersion.length ≤ n ∧ isess.epoch.length ≤ n ∧
      (encNat isess.expiry).length ≤ n ∧ (decSearchReq.decode req).2.1.length ≤ n ∧
      (M.commit k (Q.matchTokens (decSearchReq.decode req).2.2)).depth ≤ n ∧
      (M.commit k (Q.matchTokens (decSearchReq.decode req).2.2)).rootHash.length = k.length :=
    ⟨hisess.1, hisess.2.1, hisess.2.2.1, hisess.2.2.2.1, hisess.2.2.2.2,
      hmode, hcommD, hcommR⟩
  refine ⟨⟨hinv.1, fun s hs => ?_⟩, ?_, ?_⟩
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact hsrecInv
    · exact hinv.2 s hs
  · simp only [length_encPair, encBits_apply]
    omega
  · rw [length_encSAPState_eq, length_encSAPState_eq]
    simp only [encList_cons, List.length_append, length_frame]
    have hlenSrec := length_encSessionRecord_le
      ⟨isess.sessionId, isess.nonce, isess.expiry, isess.policyVersion, isess.epoch,
        (decSearchReq.decode req).2.1, Q.matchTokens (decSearchReq.decode req).2.2,
        M.commit k (Q.matchTokens (decSearchReq.decode req).2.2), false⟩
    dsimp only at hlenSrec
    rcases hsrecInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    omega

private theorem sapProveStep_bounds
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme}
    (hH_len : ∀ k x, (H k x).length = k.length)
    {cP dP : ℕ}
    (hlenP : ∀ (a : List Bool × PublicInput × List Bool) (π : List Bool),
      π ∈ (ProbComp.eval (nizk.prove a.1 a.2.1 a.2.2)).support →
      π.length ≤ cP * ((encPair encBits (encPair encPublicInput encBits) a).length + 1) ^ dP)
    {n : ℕ} {k crs req : List Bool} {st : SAPState}
    (hinv : SAPStateLenInv n k.length st) {res : List Bool × SAPState}
    (hres : res ∈ (ProbComp.eval (sapProveStep H nizk k crs req st)).support) :
    let proofMax :=
      cP * (2 * crs.length + 1 + (2 * (2 * req.length + 1 + k.length) + 1 + req.length) + 1) ^ dP
    SAPStateLenInv n k.length res.2 ∧
      res.1.length ≤ 2 * proofMax + 2 * req.length + k.length + 10 ∧
      (encSAPState res.2).length ≤
        (encSAPState st).length + 16 * proofMax + 40 * req.length + 80 * n +
          32 * k.length + 200 := by
  unfold sapProveStep at hres
  cases hfind : st.searched.find? (fun s => s.sessionId == (decProveReq.decode req).1) with
  | none =>
    simp only [hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres; exact ⟨hinv, by simp, by dsimp; omega⟩
  | some sess =>
    rw [hfind] at hres; dsimp only at hres
    split_ifs at hres with hrel
    · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      obtain ⟨π, hπ, rfl⟩ := hres
      have hsess := hinv.2 sess (List.mem_of_find?_eq_some hfind)
      have ⟨hdropL, hgeoL, hwitL⟩ := length_decProveReq_le req
      set cd := fullDigest H k (decProveReq.decode req).2.1 sess.policyVersion sess.epoch
        sess.nonce (encodeCommitment sess.commitment)
      have hcdL : cd.length = k.length := by simp only [cd, fullDigest_eq, hH_len]
      have hpubL : (encPublicInput ⟨(decProveReq.decode req).2.2.1, cd⟩).length =
          2 * (decProveReq.decode req).2.2.1.length + 1 + cd.length :=
        length_encPublicInput ⟨(decProveReq.decode req).2.2.1, cd⟩
      have hπL := hlenP (crs, ⟨(decProveReq.decode req).2.2.1, cd⟩,
        (decProveReq.decode req).2.2.2) π hπ
      simp only [length_encPair, encBits_apply, hpubL] at hπL
      have hπBound : π.length ≤
          cP * (2 * crs.length + 1 +
            (2 * (2 * req.length + 1 + k.length) + 1 + req.length) + 1) ^ dP :=
        hπL.trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by omega) dP))
      refine ⟨hinv, ?_, ?_⟩
      · simp only [length_encPair, encBits_apply, hpubL]; omega
      · rw [length_encSAPState_eq, length_encSAPState_eq]
        simp only [encList_cons, List.length_append, length_frame]
        have hlenLog := length_encProofLogEntry_bound
          (e := ⟨π, ⟨(decProveReq.decode req).2.2.1, cd⟩, (decProveReq.decode req).2.1,
            sess.policyVersion, sess.epoch, sess.nonce, sess.commitment⟩)
          hsess.2.2.1 hsess.2.2.2.1 hsess.2.1 hsess.2.2.2.2.2.2.1 hsess.2.2.2.2.2.2.2
        dsimp only at hlenLog
        omega
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres; exact ⟨hinv, by simp, by dsimp; omega⟩

private theorem sapVerifyStep_bounds
    {H : List Bool → List Bool → List Bool} {nizk : NIZKScheme} {M : MerkleAuthScheme}
    {n kLen : ℕ} {k crs req : List Bool} {st : SAPState}
    (hinv : SAPStateLenInv n kLen st) :
    let res := sapVerifyStep H nizk M k crs req st
    SAPStateLenInv n kLen res.2 ∧
      res.1.length ≤ 1 ∧
      (encSAPState res.2).length ≤ (encSAPState st).length + 2 * req.length + 2 := by
  dsimp only
  unfold sapVerifyStep
  split_ifs
  · exact ⟨hinv, by simp, by dsimp; omega⟩
  · cases st.searched.find? (fun s => s.sessionId == (decVerifyReq.decode req).1) with
    | none => exact ⟨hinv, by simp, by dsimp; omega⟩
    | some sess =>
      dsimp only
      split_ifs
      · refine ⟨hinv, by simp, ?_⟩
        rw [length_encSAPState_eq, length_encSAPState_eq]
        simp only [encList_cons, List.length_append, length_frame, encBits_apply]
        have hsidL := length_decVerifyReq_sid_le req
        omega
      · exact ⟨hinv, by simp, by dsimp; omega⟩

/-- **Uniform strict PPT execution of the closed SAP game handler**: for any oracle-PPT
`SAPAdversary`, running `adv` against `sapClosedHandler` is uniformly strict PPT in
`(n, k, crs, pk, sk)`. -/
theorem isPPTOn_run_sapClosedHandler
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Sig : WordSignatureScheme) (Q : SearchProtocol)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {adv : SAPAdversary} (hadv : IsOraclePPT encSAPOutput adv) :
    IsPPTOn
      (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits))))
      (encPair encSAPOutput encSAPState)
      (fun caller : ℕ × List Bool × List Bool × List Bool × List Bool =>
        let n := caller.1
        let k := caller.2.1
        let crs := caller.2.2.1
        let pk := caller.2.2.2.1
        let sk := caller.2.2.2.2
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (sapClosedHandler H nizk M Sig Q n k crs sk))
          (adv n (encodeSAPPublicParams k crs pk))).run SAPState.empty) := by
  let encC : (ℕ × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
    encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))
  obtain ⟨cQ, dQ, hlenQ⟩ := Q.matchTokens_polyTime.isPPTOn.length_le
  obtain ⟨cS, dS, hlenS⟩ := Sig.sign_ppt.length_le
  obtain ⟨cP, dP, hlenP⟩ := nizk.prove_ppt.length_le
  have hQbound : ∀ T, (encList encBits (Q.matchTokens T)).length ≤ cQ * (T.length + 1) ^ dQ :=
    fun T => by simpa only [encBits_apply] using hlenQ T (Q.matchTokens T) (by simp)
  let resFn : (ℕ × List Bool × List Bool × List Bool × List Bool) → List Bool → ℕ :=
    fun c q => sapResFn cQ dQ cS dS cP dP c.1 c.2.1.length c.2.2.1.length c.2.2.2.2.length q.length
  have hresPoly : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool => resFn p.1 p.2)
      (encPair encC encBits) encUnary :=
    computableInPolyTime_sapResFn cQ dQ cS dS cP dP
      (ComputableInPolyTime.fst encC encBits).fst'
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encC encBits).snd'.fst')
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encC encBits).snd'.snd'.fst')
      (ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.fst encC encBits).snd'.snd'.snd'.snd')
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encC encBits))
  have hhandler : IsPPTOn (encHandlerCall encC (encFinEnum SAPOp) encSAPState)
      (encPair encBits encSAPState)
      (fun p => sapClosedHandler H nizk M Sig Q
        p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2) := by
    have hcall := ComputableInPolyTime.fst encC
      (encPair (encPair (encFinEnum SAPOp) encBits) encSAPState)
    have harg := ComputableInPolyTime.snd encC
      (encPair (encPair (encFinEnum SAPOp) encBits) encSAPState)
    have hn := hcall.fst'
    have hk := hcall.snd'.fst'
    have hcrs := hcall.snd'.snd'.fst'
    have hsk := hcall.snd'.snd'.snd'.snd'
    have hop := harg.fst'.fst'
    have hreq := harg.fst'.snd'
    have hst := harg.snd'
    exact IsPPTOn.cond
      (ComputableInPolyTime.beq (encB := encFinEnum SAPOp) hop (.const sapOpIssue))
      (isPPTOn_sapIssueStep hn hreq hst)
      (IsPPTOn.cond
        (ComputableInPolyTime.beq (encB := encFinEnum SAPOp) hop (.const sapOpSearch))
        (isPPTOn_sapSearchClosedStep M Sig Q hn hk hsk hreq hst)
        (IsPPTOn.cond
          (ComputableInPolyTime.beq (encB := encFinEnum SAPOp) hop (.const sapOpProve))
          (isPPTOn_sapProveStep nizk hH_poly hk hcrs hreq hst)
          (computableInPolyTime_sapVerifyStep nizk M hH_poly hk hcrs hreq hst).isPPTOn))
  refine hadv.run_interpret_preprocess
    (operationEncoding := encFinEnum SAPOp) (stateEncoding := encSAPState)
    (prepare := fun c : ℕ × List Bool × List Bool × List Bool × List Bool =>
      (c.1, encodeSAPPublicParams c.2.1 c.2.2.1 c.2.2.2.1))
    (initial := fun _ => SAPState.empty) (resources := resFn)
    ((ComputableInPolyTime.fst _ _).prod
      (computableInPolyTime_encodeSAPPublicParams
        (ComputableInPolyTime.snd _ _).fst'
        (ComputableInPolyTime.snd _ _).snd'.fst'
        (ComputableInPolyTime.snd _ _).snd'.snd'.fst'))
    hhandler (.const SAPState.empty)
    (fun c st => SAPStateLenInv c.1 c.2.1.length st)
    (fun c => sapStateLenInv_empty c.1 c.2.1.length)
    hresPoly ?_
  intro c req st hinv res hres
  unfold sapClosedHandler at hres
  split_ifs at hres with hop0 hop1 hop2
  · obtain ⟨hinv', h1, h2⟩ := sapIssueStep_bounds hinv hres
    refine ⟨hinv', ?_, ?_⟩ <;> (dsimp only [resFn, sapResFn]; lia)
  · unfold sapSearchClosedStep at hres
    by_cases hguard1 : (decide ((decSearchReq.decode req.2).2.1.length ≤ c.1) &&
        !st.searched.any (fun s => s.sessionId == (decSearchReq.decode req.2).1)) = true
    · simp only [hguard1, ↓reduceIte] at hres
      cases hfind : st.issued.find? (fun s => s.sessionId == (decSearchReq.decode req.2).1) with
      | none =>
        simp only [hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩
      | some isess =>
        rw [hfind] at hres; dsimp only at hres
        split_ifs at hres with hclog
        · simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
          obtain ⟨sig, hsig, rfl⟩ := hres
          have hmem := List.mem_of_find?_eq_some hfind
          have hisess := hinv.1 isess hmem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard1 hclog
          set R := Q.matchTokens (decSearchReq.decode req.2).2.2
          set comm := M.commit c.2.1 R
          have hcommD : comm.depth ≤ c.1 := (M.commit_depth_le c.2.1 R).trans hclog
          have hcommR : comm.rootHash.length = c.2.1.length := M.commit_rootHash_length c.2.1 R
          have hcommL := length_encodeCommitment comm
          have hpayL : (receiptPayload isess.sessionId isess.nonce isess.expiry
              (encodeCommitment comm) (decSearchReq.decode req.2).2.1
              isess.policyVersion isess.epoch).length ≤
              2 * domainSbppReceipt.length + 20 * c.1 + 4 * c.2.1.length + 20 := by
            rw [length_receiptPayload]; rcases hisess with ⟨h1, h2, h3, h4, h5⟩
            have := hguard1.1; omega
          have hsigL := hlenS (c.2.2.2.2, _) sig hsig
          simp only [encBits_apply, length_encPair] at hsigL
          have hsigB : sig.length ≤ cS * (2 * c.2.2.2.2.length + 1 +
              (2 * domainSbppReceipt.length + 20 * c.1 + 4 * c.2.1.length + 20) + 1) ^ dS :=
            hsigL.trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS))
          have hRL : (encList encBits R).length ≤ cQ * (req.2.length + 1) ^ dQ :=
            (hQbound _).trans (Nat.mul_le_mul_left cQ
              (Nat.pow_le_pow_left
                (Nat.add_le_add_right (length_decSearchReq_tokens_le req.2) 1) dQ))
          obtain ⟨hinv', h1, h2⟩ := sapSearchStep_accept_bounds (M := M) (Q := Q)
            hinv hmem hguard1.1 hclog hRL hsigB
          refine ⟨hinv', ?_, ?_⟩ <;> (dsimp only [resFn, sapResFn]; lia)
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩
    · simp only [Bool.eq_false_iff.mpr hguard1, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩
  · obtain ⟨hinv', h1, h2⟩ := sapProveStep_bounds hH_len hlenP hinv hres
    refine ⟨hinv', ?_, ?_⟩ <;> (dsimp only [resFn, sapResFn]; lia)
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    obtain ⟨hinv', h1, h2⟩ := sapVerifyStep_bounds (H := H) (nizk := nizk) (M := M)
      (k := c.2.1) (crs := c.2.2.1) (req := req.2) hinv
    refine ⟨hinv', ?_, ?_⟩ <;> (dsimp only [resFn, sapResFn]; lia)

/-- **Uniform strict oracle-PPT execution of the open SAP game handler**: for any oracle-PPT
`SAPAdversary` and polynomial-time signature length bound `sigBound`, running `adv` against
`sapOpenHandler` inside `WordSignatureScheme.eufCmaGame` is uniformly strict oracle-PPT in
`(n, pk, k, crs)`. -/
theorem isOraclePPTOn_run_sapOpenHandler
    {H : List Bool → List Bool → List Bool} (nizk : NIZKScheme) (M : MerkleAuthScheme)
    (Q : SearchProtocol) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {adv : SAPAdversary} (hadv : IsOraclePPT encSAPOutput adv) :
    IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair encUnary encBits) encBits) encBits)
      (encPair encSAPOutput encSAPState)
      (fun caller : ((ℕ × List Bool) × List Bool) × List Bool =>
        let n := caller.1.1.1
        let pk := caller.1.1.2
        let k := caller.1.2
        let crs := caller.2
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (sapOpenHandler H nizk M Q sigBound n k crs))
          (adv n (encodeSAPPublicParams k crs pk))).run SAPState.empty) := by
  let encC : (((ℕ × List Bool) × List Bool) × List Bool) ↪ List Bool :=
    encPair (encPair (encPair encUnary encBits) encBits) encBits
  obtain ⟨cQ, dQ, hlenQ⟩ := Q.matchTokens_polyTime.isPPTOn.length_le
  obtain ⟨cB, dB, hlenB⟩ := hsigBound.isPPTOn.length_le
  obtain ⟨cP, dP, hlenP⟩ := nizk.prove_ppt.length_le
  have hQbound : ∀ T, (encList encBits (Q.matchTokens T)).length ≤ cQ * (T.length + 1) ^ dQ :=
    fun T => by simpa only [encBits_apply] using hlenQ T (Q.matchTokens T) (by simp)
  have hBbound : ∀ n L, sigBound n L ≤ cB * (2 * n + 1 + L + 1) ^ dB := fun n L => by
    have h := hlenB (n, L) (sigBound n L) (by simp)
    simpa only [encUnary_apply, List.length_replicate, length_encPair] using h
  let resFn : (((ℕ × List Bool) × List Bool) × List Bool) → List Bool → ℕ :=
    fun c q => sapResFn cQ dQ cB dB cP dP c.1.1.1 c.1.2.length c.2.length c.1.1.1 q.length
  have hresPoly : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => resFn p.1 p.2)
      (encPair encC encBits) encUnary :=
    computableInPolyTime_sapResFn cQ dQ cB dB cP dP
      (ComputableInPolyTime.fst encC encBits).fst'.fst'.fst'
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encC encBits).fst'.snd')
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encC encBits).snd')
      (ComputableInPolyTime.fst encC encBits).fst'.fst'.fst'
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encC encBits))
  have hhandler : IsOraclePPTOn (Operation := Unit)
      (encHandlerCall encC (encFinEnum SAPOp) encSAPState)
      (encPair encBits encSAPState)
      (fun p => sapOpenHandler H nizk M Q sigBound p.1.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
    have hcall := ComputableInPolyTime.fst encC
      (encPair (encPair (encFinEnum SAPOp) encBits) encSAPState)
    have harg := ComputableInPolyTime.snd encC
      (encPair (encPair (encFinEnum SAPOp) encBits) encSAPState)
    have hn := hcall.fst'.fst'.fst'
    have hk := hcall.fst'.snd'
    have hcrs := hcall.snd'
    have hop := harg.fst'.fst'
    have hreq := harg.fst'.snd'
    have hst := harg.snd'
    have hverStep :=
      (computableInPolyTime_sapVerifyStep nizk M hH_poly hk hcrs hreq hst).isPPTOn.isOraclePPTOn
        (Operation := Unit)
    exact IsOraclePPTOn.cond
      (ComputableInPolyTime.beq (encB := encFinEnum SAPOp) hop (.const sapOpIssue))
      (isPPTOn_sapIssueStep hn hreq hst).isOraclePPTOn
      (IsOraclePPTOn.cond
        (ComputableInPolyTime.beq (encB := encFinEnum SAPOp) hop (.const sapOpSearch))
        (isOraclePPTOn_sapSearchOpenStep M Q hsigBound hn hk hreq hst)
        (IsOraclePPTOn.cond
          (ComputableInPolyTime.beq (encB := encFinEnum SAPOp) hop (.const sapOpProve))
          (isPPTOn_sapProveStep nizk hH_poly hk hcrs hreq hst).isOraclePPTOn
          hverStep))
  refine hadv.run_interpret_preprocess_open
    (operationEncoding := encFinEnum SAPOp) (stateEncoding := encSAPState)
    (prepare := fun c : ((ℕ × List Bool) × List Bool) × List Bool =>
      (c.1.1.1, encodeSAPPublicParams c.1.2 c.2 c.1.1.2))
    (initial := fun _ => SAPState.empty) (resources := resFn)
    ((ComputableInPolyTime.fst _ _).fst'.fst'.prod
      (computableInPolyTime_encodeSAPPublicParams
        (ComputableInPolyTime.fst _ _).snd'
        (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _).fst'.snd'))
    hhandler (.const SAPState.empty)
    (fun c st => SAPStateLenInv c.1.1.1 c.1.2.length st)
    (fun c => sapStateLenInv_empty c.1.1.1 c.1.2.length)
    hresPoly ?_
  intro c req st hinv res hres
  unfold sapOpenHandler at hres
  split_ifs at hres with hop0 hop1 hop2
  · rw [ProbOracleComp.support_sample] at hres
    obtain ⟨hinv', h1, h2⟩ := sapIssueStep_bounds hinv hres
    refine ⟨hinv', ?_, ?_⟩ <;> (dsimp only [resFn, sapResFn]; lia)
  · unfold sapSearchOpenStep at hres
    by_cases hguard1 : (decide ((decSearchReq.decode req.2).2.1.length ≤ c.1.1.1) &&
        !st.searched.any (fun s => s.sessionId == (decSearchReq.decode req.2).1)) = true
    · simp only [hguard1, ↓reduceIte] at hres
      cases hfind : st.issued.find? (fun s => s.sessionId == (decSearchReq.decode req.2).1) with
      | none =>
        rw [hfind] at hres
        have hr := OracleComp.eq_of_mem_supportWith_pure hres
        subst hr; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩
      | some isess =>
        rw [hfind] at hres; dsimp only at hres
        split_ifs at hres with hclog
        · rw [OracleComp.mem_supportWith_bind_iff] at hres
          obtain ⟨sig, hsigM, htail⟩ := hres
          rw [OracleComp.mem_supportWith_map_iff] at hsigM
          obtain ⟨rawSig, _, rfl⟩ := hsigM
          have hr := OracleComp.eq_of_mem_supportWith_pure htail
          subst hr
          have hmem := List.mem_of_find?_eq_some hfind
          have hisess := hinv.1 isess hmem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard1 hclog
          set R := Q.matchTokens (decSearchReq.decode req.2).2.2
          set comm := M.commit c.1.2 R
          have hcommD : comm.depth ≤ c.1.1.1 := (M.commit_depth_le c.1.2 R).trans hclog
          have hcommR : comm.rootHash.length = c.1.2.length := M.commit_rootHash_length c.1.2 R
          have hcommL := length_encodeCommitment comm
          have hpayL : (receiptPayload isess.sessionId isess.nonce isess.expiry
              (encodeCommitment comm) (decSearchReq.decode req.2).2.1
              isess.policyVersion isess.epoch).length ≤
              2 * domainSbppReceipt.length + 20 * c.1.1.1 + 4 * c.1.2.length + 20 := by
            rw [length_receiptPayload]; rcases hisess with ⟨h1, h2, h3, h4, h5⟩
            have := hguard1.1; omega
          have hsigB : (List.take (sigBound c.1.1.1 (receiptPayload isess.sessionId isess.nonce
              isess.expiry (encodeCommitment comm) (decSearchReq.decode req.2).2.1
              isess.policyVersion isess.epoch).length) rawSig).length ≤
              cB * (2 * c.1.1.1 + 1 +
                (2 * domainSbppReceipt.length + 20 * c.1.1.1 + 4 * c.1.2.length + 20) + 1) ^ dB :=
            (List.length_take_le _ _).trans ((hBbound c.1.1.1 _).trans
              (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by omega) dB)))
          have hRL : (encList encBits R).length ≤ cQ * (req.2.length + 1) ^ dQ :=
            (hQbound _).trans (Nat.mul_le_mul_left cQ
              (Nat.pow_le_pow_left
                (Nat.add_le_add_right (length_decSearchReq_tokens_le req.2) 1) dQ))
          obtain ⟨hinv', h1, h2⟩ := sapSearchStep_accept_bounds (M := M) (Q := Q)
            hinv hmem hguard1.1 hclog hRL hsigB
          refine ⟨hinv', ?_, ?_⟩ <;> (dsimp only [resFn, sapResFn]; lia)
        · have hr := OracleComp.eq_of_mem_supportWith_pure hres
          subst hr; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩
    · simp only [Bool.eq_false_iff.mpr hguard1, Bool.false_eq_true, ↓reduceIte] at hres
      have hr := OracleComp.eq_of_mem_supportWith_pure hres
      subst hr; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩
  · rw [ProbOracleComp.support_sample] at hres
    obtain ⟨hinv', h1, h2⟩ := sapProveStep_bounds hH_len hlenP hinv hres
    refine ⟨hinv', ?_, ?_⟩ <;> (dsimp only [resFn, sapResFn]; lia)
  · have hr := OracleComp.eq_of_mem_supportWith_pure hres
    subst hr
    obtain ⟨hinv', h1, h2⟩ := sapVerifyStep_bounds (H := H) (nizk := nizk) (M := M)
      (k := c.1.2) (crs := c.2) (req := req.2) hinv
    refine ⟨hinv', ?_, ?_⟩ <;> (dsimp only [resFn, sapResFn]; lia)

end Papers.arxiv_2604_03902
