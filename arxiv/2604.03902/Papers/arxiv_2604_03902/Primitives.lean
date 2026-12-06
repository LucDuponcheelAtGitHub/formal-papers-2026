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
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import CslibFrontier.Crypto.Computational.WordSignature
public import Papers.arxiv_2604_03902.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import Mathlib.Data.List.GetD

/-!
# Cryptographic Primitives and Data Carriers for Search-Bound Proximity Proofs

This module defines the cryptographic primitives and structured transcript carriers used throughout
the formalization of Yoshiyuki Ootani, *Search-Bound Proximity Proofs: Binding Encrypted Geographic
Search to Zero-Knowledge Verification* (`arXiv:2604.03902`, Sections 2, 4, 5, and Appendix A), built
on top of `Cslib.Crypto` (`CollisionResistant`, `MerkleTree`, `WordSignatureScheme`, `Game`,
`Negligible`).

## Main definitions

* `Papers.arxiv_2604_03902.PublicInput`: NIZK public inputs separating session-independent
  geographic parameters (`geoParams`) from the committed challenge digest (`challengeDigest`,
  corresponding to `pub[7]` in Section 2.2 and Section 4.4).
* `Papers.arxiv_2604_03902.NIZKScheme`: non-interactive zero-knowledge proof system with
  completeness, language `Soundness`, and public-input `DigestBinding` (formalizing the paper's
  assumption that a valid Groth16 proof fixes `pub[7]`, Sections 4.4, 5.5, and Appendix A).
* `Papers.arxiv_2604_03902.MerkleCommitment`, `MerkleWitness`, `MerkleAuthScheme`,
  `MerkleAuthScheme.TargetBinding`: authenticated Merkle-tree result-set commitment interface and
  target-binding security game (Theorem 3, Theorem 6).
* `Papers.arxiv_2604_03902.sbppMerkleScheme`: concrete instantiation of `MerkleAuthScheme` using
  `Cslib.Crypto.merkleRoot`, `merklePath`, and `merkleVerify` over domain-separated leaves
  `LP("SBPP-LEAF", D)`.
* `Papers.arxiv_2604_03902.SessionRecord`, `SignedReceipt`, `CoreTranscript`, `FullTranscript`,
  `AuditTranscript`: SBPP session state, signed session receipts, and online/audit transcripts.

## Main results

* `Papers.arxiv_2604_03902.isCollision_of_sbppMerkleTargetBindingBreak`,
  `succProbability_sbppMerkleTargetBindingGame_le`,
  `isPPT_sbppMerkleToCollisionFinder`: exact zero-loss strict PPT reduction from Merkle
  target-binding of `sbppMerkleScheme` to hash collision finding (`Cslib.Crypto.collisionGame`).
* `Papers.arxiv_2604_03902.sbppMerkleScheme_targetBinding_of_hashFamily`: collision resistance
  (`Cslib.Crypto.HashFamily`) implies `MerkleAuthScheme.TargetBinding` for `sbppMerkleScheme`.
-/

public section

namespace Papers.arxiv_2604_03902

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### NIZK Public Inputs and Proof System -/

/-- Public inputs to the proximity NIZK circuit: session-independent geographic/public parameters
`geoParams` (target coordinates, radius, etc.) and the committed challenge digest `challengeDigest`
(`pub[7]` in Sections 2.2 and 4.4). -/
@[ext]
structure PublicInput where
  /-- Session-independent public parameters (target coordinates, radius). -/
  geoParams : List Bool
  /-- Committed challenge digest (`pub[7]`). -/
  challengeDigest : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `PublicInput`. -/
def encPublicInput : PublicInput ↪ List Bool :=
  encOfEquiv
    { toFun p := (p.geoParams, p.challengeDigest)
      invFun p := ⟨p.1, p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair encBits encBits)

/-- Length of `encPublicInput p`. -/
theorem length_encPublicInput (p : PublicInput) :
    (encPublicInput p).length = 2 * p.geoParams.length + 1 + p.challengeDigest.length := by
  simp only [encPublicInput, encOfEquiv_apply, length_encPair, encBits_apply]
  rfl

section PublicInputPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encPublicInput_fields_polyTime :
    ComputableInPolyTime (fun p : PublicInput => (p.geoParams, p.challengeDigest))
      encPublicInput (encPair encBits encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `PublicInput.geoParams` is polynomial-time. -/
@[fun_prop]
theorem encPublicInput_geoParams_polyTime {f : γ → PublicInput}
    (hf : ComputableInPolyTime f encIn encPublicInput) :
    ComputableInPolyTime (fun a => (f a).geoParams) encIn encBits :=
  encPublicInput_fields_polyTime.fst'.comp hf

/-- Reading `PublicInput.challengeDigest` is polynomial-time. -/
@[fun_prop]
theorem encPublicInput_challengeDigest_polyTime {f : γ → PublicInput}
    (hf : ComputableInPolyTime f encIn encPublicInput) :
    ComputableInPolyTime (fun a => (f a).challengeDigest) encIn encBits :=
  encPublicInput_fields_polyTime.snd'.comp hf

/-- Constructing a `PublicInput` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encPublicInput_mk_polyTime {g d : γ → List Bool}
    (hg : ComputableInPolyTime g encIn encBits)
    (hd : ComputableInPolyTime d encIn encBits) :
    ComputableInPolyTime (fun a => PublicInput.mk (g a) (d a)) encIn encPublicInput :=
  ComputableInPolyTime.of_enc_eq (hg.prod hd) fun _ => rfl

end PublicInputPolyTime

/-- Total polynomial-time decoder for `encPublicInput`. -/
def decPublicInput : Decoder encPublicInput :=
  (Decoder.pair .bits .bits).map
    (fun p => ⟨p.1, p.2⟩) (fun p => (p.geoParams, p.challengeDigest))
    (fun _ => rfl) (fun _ => rfl)

/-- A non-interactive zero-knowledge proof system for proximity statements whose public input
includes an unconstrained challenge digest `pub.challengeDigest` (`pub[7]`, Sections 2.2 and 4.4),
with strict PPT setup and proving, deterministic polynomial-time verification, and completeness. -/
structure NIZKScheme where
  /-- Common reference string / proving-and-verification key generator at unary parameter `n`. -/
  setup : ℕ → ProbComp (List Bool)
  /-- Prover generating a proof `π` from `(crs, pub, witness)`. -/
  prove : List Bool → PublicInput → List Bool → ProbComp (List Bool)
  /-- Deterministic verifier `V(crs, pub, π)`. -/
  verify : List Bool → PublicInput → List Bool → Bool
  /-- Proximity witness relation on `(geoParams, witness)`, independent of `challengeDigest`. -/
  relation : List Bool → List Bool → Bool
  /-- Setup is uniformly strict PPT. -/
  setup_ppt : IsPPTOn encUnary encBits setup
  /-- Proving is uniformly strict PPT. -/
  prove_ppt : IsPPTOn (encPair encBits (encPair encPublicInput encBits)) encBits
    (fun p => prove p.1 p.2.1 p.2.2)
  /-- Verification is deterministic polynomial-time. -/
  verify_polyTime : ComputableInPolyTime
    (fun p : List Bool × PublicInput × List Bool => verify p.1 p.2.1 p.2.2)
    (encPair encBits (encPair encPublicInput encBits)) encBool
  /-- The witness relation is deterministic polynomial-time. -/
  relation_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => relation p.1 p.2)
    (encPair encBits encBits) encBool
  /-- Perfect completeness: every proof produced by `prove` for a valid witness is accepted. -/
  complete : ∀ n crs, crs ∈ (ProbComp.eval (setup n)).support →
    ∀ pub w, relation pub.geoParams w = true →
    ∀ π, π ∈ (ProbComp.eval (prove crs pub w)).support →
    verify crs pub π = true

namespace NIZKScheme

/-- Verification composed with polynomial-time inputs is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verify_comp (nizk : NIZKScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {crs π : γ → List Bool} {pub : γ → PublicInput}
    (hcrs : ComputableInPolyTime crs encIn encBits)
    (hpub : ComputableInPolyTime pub encIn encPublicInput)
    (hπ : ComputableInPolyTime π encIn encBits) :
    ComputableInPolyTime (fun a => nizk.verify (crs a) (pub a) (π a)) encIn encBool :=
  nizk.verify_polyTime.comp (hcrs.prod (hpub.prod hπ))

/-- The proximity relation composed with polynomial-time inputs is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_relation_comp (nizk : NIZKScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {geo w : γ → List Bool}
    (hgeo : ComputableInPolyTime geo encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => nizk.relation (geo a) (w a)) encIn encBool :=
  nizk.relation_polyTime.comp (hgeo.prod hw)

/-- Language soundness experiment: sample `crs ← nizk.setup n`, run `adv n crs` to obtain
`(pub, π)`, and accept if `π` verifies while `pub.geoParams` has no valid witness. -/
noncomputable def soundnessGame (nizk : NIZKScheme)
    (adv : ℕ → List Bool → ProbComp (PublicInput × List Bool)) (n : ℕ) : ProbComp Bool := do
  let crs ← nizk.setup n
  let out ← adv n crs
  return nizk.verify crs out.1 out.2 &&
    @decide (¬ ∃ w, nizk.relation out.1.geoParams w = true) (Classical.propDecidable _)

/-- Standard computational language soundness for `nizk`. -/
def Soundness (nizk : NIZKScheme) : Prop :=
  Game.Indistinguishable
    (fun adv n => ProbComp.eval (nizk.soundnessGame adv n))
    (fun _ _ => PMF.pure false)
    (IsPPT (encPair encPublicInput encBits))

/-- Evaluated distribution of `soundnessGame`. -/
theorem eval_soundnessGame (nizk : NIZKScheme)
    (adv : ℕ → List Bool → ProbComp (PublicInput × List Bool)) (n : ℕ) :
    ProbComp.eval (nizk.soundnessGame adv n) =
      (ProbComp.eval (nizk.setup n)).bind fun crs =>
        (ProbComp.eval (adv n crs)).bind fun out =>
          PMF.pure (nizk.verify crs out.1 out.2 &&
            @decide (¬ ∃ w, nizk.relation out.1.geoParams w = true)
              (Classical.propDecidable _)) := by
  simp only [soundnessGame, pmf_norm]

/-- Establish language soundness by proving every strict PPT adversary has negligible advantage. -/
theorem Soundness.of_negligible {nizk : NIZKScheme}
    (h : ∀ adv : ℕ → List Bool → ProbComp (PublicInput × List Bool),
      IsPPT (encPair encPublicInput encBits) adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval (nizk.soundnessGame adv n)))) :
    nizk.Soundness := by
  intro adv hadv
  simpa only [Game.advantage_pure_false] using h adv hadv

/-- Output of a public-input digest-binding adversary: one proof `π` and two public inputs
`pub₁, pub₂` with distinct challenge digests. -/
@[ext]
structure DigestBindingOutput where
  /-- The single proof `π`. -/
  proof : List Bool
  /-- First public input. -/
  pub₁ : PublicInput
  /-- Second public input. -/
  pub₂ : PublicInput
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `DigestBindingOutput`. -/
def encDigestBindingOutput : DigestBindingOutput ↪ List Bool :=
  encOfEquiv
    { toFun o := (o.proof, (o.pub₁, o.pub₂))
      invFun p := ⟨p.1, p.2.1, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair encBits (encPair encPublicInput encPublicInput))

/-- Constructing a `DigestBindingOutput` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encDigestBindingOutput_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {π : γ → List Bool} {p₁ p₂ : γ → PublicInput}
    (hπ : ComputableInPolyTime π encIn encBits)
    (hp₁ : ComputableInPolyTime p₁ encIn encPublicInput)
    (hp₂ : ComputableInPolyTime p₂ encIn encPublicInput) :
    ComputableInPolyTime (fun a => DigestBindingOutput.mk (π a) (p₁ a) (p₂ a))
      encIn encDigestBindingOutput :=
  ComputableInPolyTime.of_enc_eq (hπ.prod (hp₁.prod hp₂)) fun _ => rfl

/-- Adversary attacking public-input digest binding of `nizk`. -/
abbrev DigestBindingAdversary := ℕ → List Bool → ProbComp DigestBindingOutput

/-- Check whether `out` breaks public-input digest binding under `crs`: the same proof `out.proof`
verifies for two public inputs `out.pub₁`, `out.pub₂` with distinct challenge digests. -/
def isDigestBindingBreak (nizk : NIZKScheme) (crs : List Bool)
    (out : DigestBindingOutput) : Bool :=
  nizk.verify crs out.pub₁ out.proof && nizk.verify crs out.pub₂ out.proof &&
    (out.pub₁.challengeDigest != out.pub₂.challengeDigest)

/-- Proposition characterization of `isDigestBindingBreak`. -/
theorem isDigestBindingBreak_eq_true_iff (nizk : NIZKScheme) (crs : List Bool)
    (out : DigestBindingOutput) :
    nizk.isDigestBindingBreak crs out = true ↔
      nizk.verify crs out.pub₁ out.proof = true ∧
        nizk.verify crs out.pub₂ out.proof = true ∧
        out.pub₁.challengeDigest ≠ out.pub₂.challengeDigest := by
  simp only [isDigestBindingBreak, Bool.and_eq_true, bne_iff_ne, and_assoc]

/-- Public-input digest-binding experiment: sample `crs ← nizk.setup n`, run `adv n crs`, and
accept if `adv` produces one proof accepted under two distinct challenge digests (`pub[7]`). -/
def digestBindingGame (nizk : NIZKScheme) (adv : DigestBindingAdversary) (n : ℕ) :
    ProbComp Bool := do
  let crs ← nizk.setup n
  let out ← adv n crs
  return nizk.isDigestBindingBreak crs out

/-- Evaluated distribution of `digestBindingGame`. -/
theorem eval_digestBindingGame (nizk : NIZKScheme) (adv : DigestBindingAdversary) (n : ℕ) :
    ProbComp.eval (nizk.digestBindingGame adv n) =
      (ProbComp.eval (nizk.setup n)).bind fun crs =>
        (ProbComp.eval (adv n crs)).bind fun out =>
          PMF.pure (nizk.isDigestBindingBreak crs out) := by
  simp only [digestBindingGame, pmf_norm]

/-- **Public-input digest binding** of `nizk`: no uniform strict PPT adversary can produce a single
proof accepted under two distinct challenge digests (`pub[7]`) except with negligible probability.
This formalizes the paper's Groth16 soundness property that "`π*` fixes `pub*[7]`" (Sections 4.4,
5.5, and Appendix A, Theorem 5). -/
def DigestBinding (nizk : NIZKScheme) : Prop :=
  Game.Indistinguishable
    (fun adv n => ProbComp.eval (nizk.digestBindingGame adv n))
    (fun _ _ => PMF.pure false)
    (IsPPT encDigestBindingOutput)

/-- Digest binding gives negligible success probability for every strict PPT adversary. -/
theorem DigestBinding.negligible {nizk : NIZKScheme} (h : nizk.DigestBinding)
    (adv : DigestBindingAdversary) (hadv : IsPPT encDigestBindingOutput adv) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (nizk.digestBindingGame adv n))) := by
  simpa only [Game.advantage_pure_false] using h adv hadv

/-- Establish digest binding by proving every strict PPT adversary has negligible advantage. -/
theorem DigestBinding.of_negligible {nizk : NIZKScheme}
    (h : ∀ adv : DigestBindingAdversary, IsPPT encDigestBindingOutput adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval (nizk.digestBindingGame adv n)))) :
    nizk.DigestBinding := by
  intro adv hadv
  simpa only [Game.advantage_pure_false] using h adv hadv

end NIZKScheme

/-! ### Merkle Commitments, Witnesses, and Target-Binding Security -/

/-- Compact `O(1)` Merkle-tree commitment to a candidate result set `R`, storing the tree depth
`depth = ⌈log₂ |R|⌉` and the root hash `rootHash` (Section 4.5, Section 4.6). -/
@[ext]
structure MerkleCommitment where
  /-- Tree depth `⌈log₂ |R|⌉`. -/
  depth : ℕ
  /-- Root hash digest. -/
  rootHash : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Canonical injective encoding of `MerkleCommitment` (unary depth paired with root digest). -/
def encMerkleCommitment : MerkleCommitment ↪ List Bool :=
  encOfEquiv
    { toFun c := (c.depth, c.rootHash)
      invFun p := ⟨p.1, p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair encUnary encBits)

/-- Bit-string encoding of a `MerkleCommitment` for embedding into `fullDigest` and receipts. -/
def encodeCommitment (c : MerkleCommitment) : List Bool :=
  encMerkleCommitment c

/-- `encodeCommitment` is injective. -/
theorem encodeCommitment_injective : Function.Injective encodeCommitment :=
  encMerkleCommitment.injective

/-- Length of `encMerkleCommitment c`. -/
theorem length_encMerkleCommitment (c : MerkleCommitment) :
    (encMerkleCommitment c).length = 2 * c.depth + 1 + c.rootHash.length := by
  simp only [encMerkleCommitment, encOfEquiv_apply, Equiv.coe_fn_mk, length_encPair,
    encUnary_apply, List.length_replicate, encBits_apply]

/-- Length of `encodeCommitment c`. -/
theorem length_encodeCommitment (c : MerkleCommitment) :
    (encodeCommitment c).length = 2 * c.depth + 1 + c.rootHash.length :=
  length_encMerkleCommitment c

section MerkleCommitmentPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encMerkleCommitment_fields_polyTime :
    ComputableInPolyTime (fun c : MerkleCommitment => (c.depth, c.rootHash))
      encMerkleCommitment (encPair encUnary encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `MerkleCommitment.depth` is polynomial-time. -/
@[fun_prop]
theorem encMerkleCommitment_depth_polyTime {f : γ → MerkleCommitment}
    (hf : ComputableInPolyTime f encIn encMerkleCommitment) :
    ComputableInPolyTime (fun a => (f a).depth) encIn encUnary :=
  encMerkleCommitment_fields_polyTime.fst'.comp hf

/-- Reading `MerkleCommitment.rootHash` is polynomial-time. -/
@[fun_prop]
theorem encMerkleCommitment_rootHash_polyTime {f : γ → MerkleCommitment}
    (hf : ComputableInPolyTime f encIn encMerkleCommitment) :
    ComputableInPolyTime (fun a => (f a).rootHash) encIn encBits :=
  encMerkleCommitment_fields_polyTime.snd'.comp hf

/-- Constructing a `MerkleCommitment` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encMerkleCommitment_mk_polyTime {d : γ → ℕ} {r : γ → List Bool}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hr : ComputableInPolyTime r encIn encBits) :
    ComputableInPolyTime (fun a => MerkleCommitment.mk (d a) (r a))
      encIn encMerkleCommitment :=
  ComputableInPolyTime.of_enc_eq (hd.prod hr) fun _ => rfl

/-- Encoding a `MerkleCommitment` to raw bits via `encodeCommitment` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_encodeCommitment {f : γ → MerkleCommitment}
    (hf : ComputableInPolyTime f encIn encMerkleCommitment) :
    ComputableInPolyTime (fun a => encodeCommitment (f a)) encIn encBits :=
  hf.of_enc_eq fun _ => rfl

end MerkleCommitmentPolyTime

/-- Merkle membership witness consisting of the leaf index `position` and sibling digest path. -/
@[ext]
structure MerkleWitness where
  /-- Leaf index in the tree. -/
  position : ℕ
  /-- Authentication path of sibling digests from leaf to root. -/
  path : List (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `MerkleWitness`. -/
def encMerkleWitness : MerkleWitness ↪ List Bool :=
  encOfEquiv
    { toFun w := (w.position, w.path)
      invFun p := ⟨p.1, p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair encUnary (encList encBits))

section MerkleWitnessPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encMerkleWitness_fields_polyTime :
    ComputableInPolyTime (fun w : MerkleWitness => (w.position, w.path))
      encMerkleWitness (encPair encUnary (encList encBits)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `MerkleWitness.position` is polynomial-time. -/
@[fun_prop]
theorem encMerkleWitness_position_polyTime {f : γ → MerkleWitness}
    (hf : ComputableInPolyTime f encIn encMerkleWitness) :
    ComputableInPolyTime (fun a => (f a).position) encIn encUnary :=
  encMerkleWitness_fields_polyTime.fst'.comp hf

/-- Reading `MerkleWitness.path` is polynomial-time. -/
@[fun_prop]
theorem encMerkleWitness_path_polyTime {f : γ → MerkleWitness}
    (hf : ComputableInPolyTime f encIn encMerkleWitness) :
    ComputableInPolyTime (fun a => (f a).path) encIn (encList encBits) :=
  encMerkleWitness_fields_polyTime.snd'.comp hf

/-- Constructing a `MerkleWitness` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encMerkleWitness_mk_polyTime {i : γ → ℕ} {p : γ → List (List Bool)}
    (hi : ComputableInPolyTime i encIn encUnary)
    (hp : ComputableInPolyTime p encIn (encList encBits)) :
    ComputableInPolyTime (fun a => MerkleWitness.mk (i a) (p a)) encIn encMerkleWitness :=
  ComputableInPolyTime.of_enc_eq (hi.prod hp) fun _ => rfl

end MerkleWitnessPolyTime

/-- Total polynomial-time decoder for `encMerkleWitness`. -/
def decMerkleWitness : Decoder encMerkleWitness :=
  (Decoder.pair .unary (.list .bits)).map
    (fun p => ⟨p.1, p.2⟩) (fun w => (w.position, w.path))
    (fun _ => rfl) (fun _ => rfl)

/-- Keyed authenticated Merkle-tree scheme for committing to candidate drop sets `R` and verifying
membership witnesses (Sections 4.5, 5.7, and Appendix A Theorem 6). -/
structure MerkleAuthScheme where
  /-- Commit to a list of candidate drop IDs under key `k`. -/
  commit : List Bool → List (List Bool) → MerkleCommitment
  /-- Produce a membership witness for drop `D` in `R` under key `k`. -/
  prove : List Bool → List (List Bool) → List Bool → MerkleWitness
  /-- Verify a membership witness for drop `D` against a commitment under key `k`. -/
  verify : List Bool → MerkleCommitment → List Bool → MerkleWitness → Bool
  /-- Committing is polynomial-time. -/
  commit_polyTime : ComputableInPolyTime
    (fun p : List Bool × List (List Bool) => commit p.1 p.2)
    (encPair encBits (encList encBits)) encMerkleCommitment
  /-- Proving membership is polynomial-time. -/
  prove_polyTime : ComputableInPolyTime
    (fun p : List Bool × List (List Bool) × List Bool => prove p.1 p.2.1 p.2.2)
    (encPair encBits (encPair (encList encBits) encBits)) encMerkleWitness
  /-- Verification is polynomial-time. -/
  verify_polyTime : ComputableInPolyTime
    (fun p : List Bool × MerkleCommitment × List Bool × MerkleWitness =>
      verify p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encBits (encPair encMerkleCommitment (encPair encBits encMerkleWitness))) encBool
  /-- Committed tree depth is at most `⌈log₂ |R|⌉`. -/
  commit_depth_le : ∀ k R, (commit k R).depth ≤ Nat.clog 2 R.length
  /-- Committed root hash has length equal to the key length. -/
  commit_rootHash_length : ∀ k R, (commit k R).rootHash.length = k.length
  /-- Completeness: every honest drop `D ∈ R` has an accepted membership witness. -/
  complete : ∀ k R D, D ∈ R → verify k (commit k R) D (prove k R D) = true

namespace MerkleAuthScheme

/-- Composing `M.commit` with polynomial-time inputs is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_commit_comp (M : MerkleAuthScheme) {γ : Type}
    {encIn : γ ↪ List Bool} {k : γ → List Bool} {R : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encBits)
    (hR : ComputableInPolyTime R encIn (encList encBits)) :
    ComputableInPolyTime (fun a => M.commit (k a) (R a)) encIn encMerkleCommitment :=
  M.commit_polyTime.comp (hk.prod hR)

/-- Composing `M.prove` with polynomial-time inputs is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_prove_comp (M : MerkleAuthScheme) {γ : Type}
    {encIn : γ ↪ List Bool} {k : γ → List Bool} {R : γ → List (List Bool)} {D : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encBits)
    (hR : ComputableInPolyTime R encIn (encList encBits))
    (hD : ComputableInPolyTime D encIn encBits) :
    ComputableInPolyTime (fun a => M.prove (k a) (R a) (D a)) encIn encMerkleWitness :=
  M.prove_polyTime.comp (hk.prod (hR.prod hD))

/-- Composing `M.verify` with polynomial-time inputs is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verify_comp (M : MerkleAuthScheme) {γ : Type}
    {encIn : γ ↪ List Bool} {k D : γ → List Bool} {c : γ → MerkleCommitment}
    {w : γ → MerkleWitness}
    (hk : ComputableInPolyTime k encIn encBits)
    (hc : ComputableInPolyTime c encIn encMerkleCommitment)
    (hD : ComputableInPolyTime D encIn encBits)
    (hw : ComputableInPolyTime w encIn encMerkleWitness) :
    ComputableInPolyTime (fun a => M.verify (k a) (c a) (D a) (w a)) encIn encBool :=
  M.verify_polyTime.comp (hk.prod (hc.prod (hD.prod hw)))

/-- Output of a Merkle target-binding adversary: a candidate result set `resultSet`, a drop
`dropId ∉ resultSet`, and a claimed membership witness `witness`. -/
@[ext]
structure TargetBindingOutput where
  /-- Candidate result set `R`. -/
  resultSet : List (List Bool)
  /-- Forged drop `D ∉ R`. -/
  dropId : List Bool
  /-- Claimed membership witness against `M.commit k R`. -/
  witness : MerkleWitness
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `TargetBindingOutput`. -/
def encTargetBindingOutput : TargetBindingOutput ↪ List Bool :=
  encOfEquiv
    { toFun o := (o.resultSet, (o.dropId, o.witness))
      invFun p := ⟨p.1, p.2.1, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encList encBits) (encPair encBits encMerkleWitness))

section TargetBindingOutputPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encTargetBindingOutput_fields_polyTime :
    ComputableInPolyTime
      (fun o : TargetBindingOutput => (o.resultSet, (o.dropId, o.witness)))
      encTargetBindingOutput
      (encPair (encList encBits) (encPair encBits encMerkleWitness)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `TargetBindingOutput.resultSet` is polynomial-time. -/
@[fun_prop]
theorem encTargetBindingOutput_resultSet_polyTime {f : γ → TargetBindingOutput}
    (hf : ComputableInPolyTime f encIn encTargetBindingOutput) :
    ComputableInPolyTime (fun a => (f a).resultSet) encIn (encList encBits) :=
  encTargetBindingOutput_fields_polyTime.fst'.comp hf

/-- Reading `TargetBindingOutput.dropId` is polynomial-time. -/
@[fun_prop]
theorem encTargetBindingOutput_dropId_polyTime {f : γ → TargetBindingOutput}
    (hf : ComputableInPolyTime f encIn encTargetBindingOutput) :
    ComputableInPolyTime (fun a => (f a).dropId) encIn encBits :=
  encTargetBindingOutput_fields_polyTime.snd'.fst'.comp hf

/-- Reading `TargetBindingOutput.witness` is polynomial-time. -/
@[fun_prop]
theorem encTargetBindingOutput_witness_polyTime {f : γ → TargetBindingOutput}
    (hf : ComputableInPolyTime f encIn encTargetBindingOutput) :
    ComputableInPolyTime (fun a => (f a).witness) encIn encMerkleWitness :=
  encTargetBindingOutput_fields_polyTime.snd'.snd'.comp hf

/-- Constructing a `TargetBindingOutput` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encTargetBindingOutput_mk_polyTime {R : γ → List (List Bool)} {D : γ → List Bool}
    {w : γ → MerkleWitness}
    (hR : ComputableInPolyTime R encIn (encList encBits))
    (hD : ComputableInPolyTime D encIn encBits)
    (hw : ComputableInPolyTime w encIn encMerkleWitness) :
    ComputableInPolyTime (fun a => TargetBindingOutput.mk (R a) (D a) (w a))
      encIn encTargetBindingOutput :=
  ComputableInPolyTime.of_enc_eq (hR.prod (hD.prod hw)) fun _ => rfl

end TargetBindingOutputPolyTime

/-- Adversary attacking Merkle target-binding security (Theorem 3, Theorem 6). -/
abbrev TargetBindingAdversary := ℕ → List Bool → ProbComp TargetBindingOutput

/-- Check whether `out` breaks Merkle target-binding under key `k`: `out.dropId ∉ out.resultSet`
yet `M.verify` accepts `out.witness` against `M.commit k out.resultSet`. -/
def isTargetBindingBreak (M : MerkleAuthScheme) (k : List Bool)
    (out : TargetBindingOutput) : Bool :=
  !out.resultSet.contains out.dropId &&
    M.verify k (M.commit k out.resultSet) out.dropId out.witness

/-- Proposition characterization of `isTargetBindingBreak`. -/
theorem isTargetBindingBreak_eq_true_iff (M : MerkleAuthScheme) (k : List Bool)
    (out : TargetBindingOutput) :
    M.isTargetBindingBreak k out = true ↔
      out.dropId ∉ out.resultSet ∧
        M.verify k (M.commit k out.resultSet) out.dropId out.witness = true := by
  simp only [isTargetBindingBreak, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem]

/-- Merkle target-binding experiment (Theorem 3, Appendix A Theorem 6): sample a uniform `n`-bit
hash key `k`, run `adv n k`, and accept iff `out.dropId ∉ out.resultSet` and `out.witness`
verifies against `M.commit k out.resultSet`. -/
noncomputable def targetBindingGame (M : MerkleAuthScheme) (adv : TargetBindingAdversary)
    (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let out ← adv n k
  return M.isTargetBindingBreak k out

/-- Evaluated distribution of `targetBindingGame`. -/
theorem eval_targetBindingGame (M : MerkleAuthScheme) (adv : TargetBindingAdversary) (n : ℕ) :
    ProbComp.eval (M.targetBindingGame adv n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        (ProbComp.eval (adv n k)).bind fun out =>
          PMF.pure (M.isTargetBindingBreak k out) := by
  simp only [targetBindingGame, pmf_norm]

/-- **Merkle target-binding security**: no uniform strict PPT adversary can produce a valid
membership proof for `D ∉ R` against `M.commit k R` except with negligible probability
(Theorem 3, Theorem 4, Theorem 6). -/
def TargetBinding (M : MerkleAuthScheme) : Prop :=
  Game.Indistinguishable
    (fun adv n => ProbComp.eval (M.targetBindingGame adv n))
    (fun _ _ => PMF.pure false)
    (IsPPT encTargetBindingOutput)

/-- Target-binding gives negligible success probability for every strict PPT adversary. -/
theorem TargetBinding.negligible {M : MerkleAuthScheme} (h : M.TargetBinding)
    (adv : TargetBindingAdversary) (hadv : IsPPT encTargetBindingOutput adv) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.targetBindingGame adv n))) := by
  simpa only [Game.advantage_pure_false] using h adv hadv

/-- Establish Merkle target-binding by bounding every strict PPT adversary's success probability. -/
theorem TargetBinding.of_negligible {M : MerkleAuthScheme}
    (h : ∀ adv : TargetBindingAdversary, IsPPT encTargetBindingOutput adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.targetBindingGame adv n)))) :
    M.TargetBinding := by
  intro adv hadv
  simpa only [Game.advantage_pure_false] using h adv hadv

end MerkleAuthScheme

/-! ### Concrete SBPP Merkle Scheme Built on `Cslib.Crypto.merkleRoot` / `merkleVerify` -/

private theorem merkleLeafInput_ne_getD_of_not_mem {R : List (List Bool)} {D : List Bool}
    (hnot : D ∉ R) (i : ℕ) :
    merkleLeafInput D ≠ (R.map merkleLeafInput).getD i [] := by
  by_cases hi : i < R.length
  · have hi' : i < (R.map merkleLeafInput).length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hi', List.getElem_map]
    intro heq
    exact hnot (merkleLeafInput_injective heq ▸ List.getElem_mem hi)
  · have hi' : (R.map merkleLeafInput).length ≤ i := by
      rw [List.length_map]; omega
    rw [List.getD_eq_default _ _ hi']
    exact merkleLeafInput_ne_nil D

/-- Concrete SBPP Merkle tree scheme built directly on `Cslib.Crypto.merkleRoot`, `merklePath`,
and `merkleVerify` with domain-separated leaf inputs `LP("SBPP-LEAF", D)` (Section 4.5, Section 5.7,
Appendix A). -/
def sbppMerkleScheme (H : List Bool → List Bool → List Bool)
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length) : MerkleAuthScheme where
  commit k R := ⟨Nat.clog 2 R.length, merkleRoot H k (R.map merkleLeafInput)⟩
  prove k R D := ⟨R.idxOf D, merklePath H k (R.map merkleLeafInput) (R.idxOf D)⟩
  verify k comm D w :=
    merkleVerify H k comm.depth comm.rootHash w.position (merkleLeafInput D) w.path
  commit_polyTime := by
    have hleaves : ComputableInPolyTime
        (fun p : List Bool × List (List Bool) => p.2.map merkleLeafInput)
        (encPair encBits (encList encBits)) (encList encBits) :=
      ComputableInPolyTime.mapWithInput (by fun_prop)
        (computableInPolyTime_merkleLeafInput (ComputableInPolyTime.snd _ _))
    have hdepth : ComputableInPolyTime
        (fun p : List Bool × List (List Bool) => Nat.clog 2 p.2.length)
        (encPair encBits (encList encBits)) encUnary :=
      (ComputableInPolyTime.unary_clog_const 2).comp (by fun_prop)
    have hroot : ComputableInPolyTime
        (fun p : List Bool × List (List Bool) => merkleRoot H p.1 (p.2.map merkleLeafInput))
        (encPair encBits (encList encBits)) encBits :=
      (computableInPolyTime_merkleRoot hH_poly hH_len).comp
        ((ComputableInPolyTime.fst _ _).prod hleaves)
    exact encMerkleCommitment_mk_polyTime hdepth hroot
  prove_polyTime := by
    let E := encPair encBits (encPair (encList encBits) encBits)
    have hleaves : ComputableInPolyTime
        (fun p : List Bool × List (List Bool) × List Bool => p.2.1.map merkleLeafInput)
        E (encList encBits) :=
      ComputableInPolyTime.mapWithInput (by fun_prop)
        (computableInPolyTime_merkleLeafInput (ComputableInPolyTime.snd _ _))
    have hidx : ComputableInPolyTime
        (fun p : List Bool × List (List Bool) × List Bool => p.2.1.idxOf p.2.2) E encUnary :=
      (ComputableInPolyTime.idxOfWithInput (encA := encBits)
        ((ComputableInPolyTime.snd _ _).fst')
        ((ComputableInPolyTime.snd _ _).snd')).of_enc_eq fun p => by
        congr 1
        simp only [List.idxOf]
        congr 1
        funext a
        exact Bool.eq_iff_iff.mpr (by simp)
    have hpath : ComputableInPolyTime
        (fun p : List Bool × List (List Bool) × List Bool =>
          merklePath H p.1 (p.2.1.map merkleLeafInput) (p.2.1.idxOf p.2.2))
        E (encList encBits) :=
      (computableInPolyTime_merklePath hH_poly hH_len).comp
        ((ComputableInPolyTime.fst _ _).prod (hleaves.prod hidx))
    exact encMerkleWitness_mk_polyTime hidx hpath
  verify_polyTime := by
    let E := encPair encBits (encPair encMerkleCommitment (encPair encBits encMerkleWitness))
    have harg : ComputableInPolyTime
        (fun p : List Bool × MerkleCommitment × List Bool × MerkleWitness =>
          ((p.1, p.2.1.depth), (p.2.1.rootHash, p.2.2.2.position),
            (merkleLeafInput p.2.2.1, p.2.2.2.path)))
        E
        (encPair (encPair encBits encUnary)
          (encPair (encPair encBits encUnary) (encPair encBits (encList encBits)))) := by
      have hk : ComputableInPolyTime
          (fun p : List Bool × MerkleCommitment × List Bool × MerkleWitness => p.1) E encBits := by
        fun_prop
      have hd : ComputableInPolyTime
          (fun p : List Bool × MerkleCommitment × List Bool × MerkleWitness => p.2.1.depth)
          E encUnary := by fun_prop
      have hr : ComputableInPolyTime
          (fun p : List Bool × MerkleCommitment × List Bool × MerkleWitness => p.2.1.rootHash)
          E encBits := by fun_prop
      have hi : ComputableInPolyTime
          (fun p : List Bool × MerkleCommitment × List Bool × MerkleWitness => p.2.2.2.position)
          E encUnary := by fun_prop
      have hleaf : ComputableInPolyTime
          (fun p : List Bool × MerkleCommitment × List Bool × MerkleWitness =>
            merkleLeafInput p.2.2.1) E encBits :=
        computableInPolyTime_merkleLeafInput (by fun_prop)
      have hpath : ComputableInPolyTime
          (fun p : List Bool × MerkleCommitment × List Bool × MerkleWitness => p.2.2.2.path)
          E (encList encBits) := by fun_prop
      exact (hk.prod hd).prod ((hr.prod hi).prod (hleaf.prod hpath))
    exact (computableInPolyTime_merkleVerify hH_poly hH_len).comp harg
  commit_depth_le _ _ := le_rfl
  commit_rootHash_length k R := length_merkleRoot (hH_len k) (R.map merkleLeafInput)
  complete k R D hmem := by
    have hidx_lt : R.idxOf D < R.length := List.idxOf_lt_length_of_mem hmem
    have hpow : R.length ≤ 2 ^ Nat.clog 2 R.length := Nat.le_pow_clog Nat.one_lt_two R.length
    have hi : R.idxOf D < 2 ^ Nat.clog 2 (R.map merkleLeafInput).length := by
      rw [List.length_map]; exact lt_of_lt_of_le hidx_lt hpow
    have hget : (R.map merkleLeafInput).getD (R.idxOf D) [] = merkleLeafInput D := by
      rw [List.getD_eq_getElem _ _ (by simpa using hidx_lt), List.getElem_map,
        List.getElem_idxOf hidx_lt]
    have hver := merkleVerify_merklePath (hH_len k) (R.map merkleLeafInput) hi
    rw [List.length_map, hget] at hver
    exact hver

/-- Deterministic hash-collision extractor from a candidate target-binding output against
`sbppMerkleScheme`. -/
def extractSbppMerkleCollision (H : List Bool → List Bool → List Bool)
    (k : List Bool) (out : MerkleAuthScheme.TargetBindingOutput) : List Bool × List Bool :=
  extractMerkleCollision H k (merkleLeafInput out.dropId)
    ((out.resultSet.map merkleLeafInput).getD out.witness.position []) out.witness.position
    out.witness.path (merklePath H k (out.resultSet.map merkleLeafInput) out.witness.position)

/-- Collision finder extracted from a Merkle target-binding adversary against `sbppMerkleScheme`:
runs the adversary to obtain `(R, D, (i, path))` and extracts the colliding pair of hash inputs
between the forged path for `D` and the honest path at position `i` of `R`. -/
def sbppMerkleToCollisionFinder (H : List Bool → List Bool → List Bool)
    (adv : MerkleAuthScheme.TargetBindingAdversary) : CollisionFinder :=
  fun n k => do
    let out ← adv n k
    return extractSbppMerkleCollision H k out

/-- Every Merkle target-binding break against `sbppMerkleScheme` yields a collision of `H k`. -/
theorem isCollision_of_sbppMerkleTargetBindingBreak
    {H : List Bool → List Bool → List Bool}
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {n : ℕ} {k : List Bool} {out : MerkleAuthScheme.TargetBindingOutput}
    (hbreak : (sbppMerkleScheme H hH_poly hH_len).isTargetBindingBreak k out = true) :
    let col := extractSbppMerkleCollision H k out
    isCollision H (fun _ _ => true) n k col.1 col.2 = true := by
  rw [MerkleAuthScheme.isTargetBindingBreak_eq_true_iff] at hbreak
  obtain ⟨hnotmem, hver⟩ := hbreak
  have hne : merkleLeafInput out.dropId ≠
      (out.resultSet.map merkleLeafInput).getD out.witness.position [] :=
    merkleLeafInput_ne_getD_of_not_mem hnotmem out.witness.position
  have hd : Nat.clog 2 (out.resultSet.map merkleLeafInput).length =
      Nat.clog 2 out.resultSet.length := by rw [List.length_map]
  exact isCollision_of_merkleVerify_merklePath hd hver hne n

/-- **Zero-loss Merkle target-binding reduction**: at every security parameter `n`, the Merkle
target-binding advantage against `sbppMerkleScheme H` is bounded above by the hash-collision
advantage of `sbppMerkleToCollisionFinder H adv`. -/
theorem succProbability_sbppMerkleTargetBindingGame_le
    {H : List Bool → List Bool → List Bool}
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    (adv : MerkleAuthScheme.TargetBindingAdversary) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((sbppMerkleScheme H hH_poly hH_len).targetBindingGame adv n)) ≤
      Game.succProbability
        (ProbComp.eval (collisionGame H (fun _ _ => true)
          (sbppMerkleToCollisionFinder H adv) n)) := by
  apply Game.succProbability_mono
  simp only [pmf_norm, MerkleAuthScheme.targetBindingGame, collisionGame,
    sbppMerkleToCollisionFinder]
  apply Probability.PMF.bind_apply_mono_on_support
  intro k _
  apply Probability.PMF.bind_apply_mono_on_support
  intro out _
  cases h : (sbppMerkleScheme H hH_poly hH_len).isTargetBindingBreak k out
  · simp
  · exact (isCollision_of_sbppMerkleTargetBindingBreak hH_poly hH_len h).symm ▸ le_rfl

/-- The Merkle target-binding collision extractor is uniformly strict PPT. -/
theorem isPPT_sbppMerkleToCollisionFinder
    {H : List Bool → List Bool → List Bool}
    (hH_poly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH_len : ∀ k x, (H k x).length = k.length)
    {adv : MerkleAuthScheme.TargetBindingAdversary}
    (hadv : IsPPT MerkleAuthScheme.encTargetBindingOutput adv) :
    IsPPT (encPair encBits encBits) (sbppMerkleToCollisionFinder H adv) := by
  have hk : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × MerkleAuthScheme.TargetBindingOutput => p.1.2)
      (encPair (encPair encUnary encBits) MerkleAuthScheme.encTargetBindingOutput) encBits :=
    (ComputableInPolyTime.fst _ _).snd'
  have hout : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × MerkleAuthScheme.TargetBindingOutput => p.2)
      (encPair (encPair encUnary encBits) MerkleAuthScheme.encTargetBindingOutput)
      MerkleAuthScheme.encTargetBindingOutput :=
    ComputableInPolyTime.snd _ _
  have hR := MerkleAuthScheme.encTargetBindingOutput_resultSet_polyTime hout
  have hD := MerkleAuthScheme.encTargetBindingOutput_dropId_polyTime hout
  have hw := MerkleAuthScheme.encTargetBindingOutput_witness_polyTime hout
  have hleaves : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × MerkleAuthScheme.TargetBindingOutput =>
        p.2.resultSet.map merkleLeafInput)
      (encPair (encPair encUnary encBits) MerkleAuthScheme.encTargetBindingOutput)
      (encList encBits) :=
    ComputableInPolyTime.mapWithInput hR
      (computableInPolyTime_merkleLeafInput (ComputableInPolyTime.snd _ _))
  have hpos := encMerkleWitness_position_polyTime hw
  have hleaf₁ := computableInPolyTime_merkleLeafInput hD
  have hleaf₂ := ComputableInPolyTime.listGetDWithInput hleaves hpos []
  have hpath₁ := encMerkleWitness_path_polyTime hw
  have hpath₂ := (computableInPolyTime_merklePath hH_poly hH_len).comp
    (hk.prod (hleaves.prod hpos))
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × MerkleAuthScheme.TargetBindingOutput =>
        extractSbppMerkleCollision H p.1.2 p.2)
      (encPair (encPair encUnary encBits) MerkleAuthScheme.encTargetBindingOutput)
      (encPair encBits encBits) :=
    ((computableInPolyTime_extractMerkleCollision hH_poly hH_len).comp
      (hk.prod ((hleaf₁.prod hleaf₂).prod (hpos.prod (hpath₁.prod hpath₂))))).of_enc_eq
      fun _ => rfl
  exact (hadv.on.bind_with hpost.isPPTOn).isPPT

/-- **Collision resistance implies Merkle target-binding security**: when `H` is a
collision-resistant `HashFamily`, the domain-separated SBPP Merkle scheme `sbppMerkleScheme H`
satisfies `MerkleAuthScheme.TargetBinding`. -/
theorem sbppMerkleScheme_targetBinding_of_hashFamily
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    (sbppMerkleScheme H hH.polyTime hH.length_eq).TargetBinding :=
  MerkleAuthScheme.TargetBinding.of_negligible fun adv hadv =>
    negligible_of_le
      (hH.collisionResistant.negligible _
        (isPPT_sbppMerkleToCollisionFinder hH.polyTime hH.length_eq hadv))
      (succProbability_sbppMerkleTargetBindingGame_le hH.polyTime hH.length_eq adv)

/-! ### Sessions, Signed Receipts, and Transcripts -/

/-- Server-side session record tracking session ID `S`, nonce `N`, expiry `t_exp`, policy version
`pv`, epoch `e`, verifier mode, candidate result set `R`, compact Merkle commitment `root(R)`, and
consumption flag (Sections 4.1, 4.2, and 4.6). -/
@[ext]
structure SessionRecord where
  /-- Unique session identifier `S`. -/
  sessionId : List Bool
  /-- Cryptographically random session nonce `N`. -/
  nonce : List Bool
  /-- Expiry timestamp `t_exp`. -/
  expiry : ℕ
  /-- Policy version `pv`. -/
  policyVersion : List Bool
  /-- Epoch `e`. -/
  epoch : List Bool
  /-- Verifier mode identifier. -/
  mode : List Bool
  /-- Candidate drop IDs `R` returned during encrypted search. -/
  resultSet : List (List Bool)
  /-- Merkle commitment `(depth, rootHash)` over `resultSet`. -/
  commitment : MerkleCommitment
  /-- Whether the session has already been consumed by a successful proof verification. -/
  consumed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `SessionRecord`. -/
def encSessionRecord : SessionRecord ↪ List Bool :=
  encOfEquiv
    { toFun s :=
        ((s.sessionId, s.nonce, s.expiry),
         ((s.policyVersion, s.epoch, s.mode),
          (s.resultSet, s.commitment, s.consumed)))
      invFun p :=
        ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2.1, p.2.1.2.2,
          p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encBits (encPair encBits encNat))
      (encPair (encPair encBits (encPair encBits encBits))
        (encPair (encList encBits) (encPair encMerkleCommitment encBool))))

/-- Length upper bound on `encSessionRecord s` in terms of field lengths. -/
theorem length_encSessionRecord_le (s : SessionRecord) :
    (encSessionRecord s).length ≤
      4 * s.sessionId.length + 4 * s.nonce.length + 2 * (encNat s.expiry).length +
      4 * s.policyVersion.length + 4 * s.epoch.length + 2 * s.mode.length +
      2 * (encList encBits s.resultSet).length +
      4 * s.commitment.depth + 2 * s.commitment.rootHash.length + 20 := by
  simp only [encSessionRecord, encOfEquiv_apply, Equiv.coe_fn_mk, length_encPair, encBits_apply]
  have hcomm : (encMerkleCommitment s.commitment).length =
      2 * s.commitment.depth + 1 + s.commitment.rootHash.length :=
    length_encMerkleCommitment s.commitment
  have hbool : (encBool s.consumed).length = 1 := by cases s.consumed <;> rfl
  omega

section SessionRecordPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encSessionRecord_fields_polyTime :
    ComputableInPolyTime
      (fun s : SessionRecord =>
        ((s.sessionId, s.nonce, s.expiry),
         ((s.policyVersion, s.epoch, s.mode),
          (s.resultSet, s.commitment, s.consumed))))
      encSessionRecord
      (encPair (encPair encBits (encPair encBits encNat))
        (encPair (encPair encBits (encPair encBits encBits))
          (encPair (encList encBits) (encPair encMerkleCommitment encBool)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `SessionRecord.sessionId` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_sessionId_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).sessionId) encIn encBits :=
  encSessionRecord_fields_polyTime.fst'.fst'.comp hf

/-- Reading `SessionRecord.nonce` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_nonce_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).nonce) encIn encBits :=
  encSessionRecord_fields_polyTime.fst'.snd'.fst'.comp hf

/-- Reading `SessionRecord.expiry` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_expiry_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).expiry) encIn encNat :=
  encSessionRecord_fields_polyTime.fst'.snd'.snd'.comp hf

/-- Reading `SessionRecord.policyVersion` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_policyVersion_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).policyVersion) encIn encBits :=
  encSessionRecord_fields_polyTime.snd'.fst'.fst'.comp hf

/-- Reading `SessionRecord.epoch` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_epoch_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).epoch) encIn encBits :=
  encSessionRecord_fields_polyTime.snd'.fst'.snd'.fst'.comp hf

/-- Reading `SessionRecord.mode` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_mode_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).mode) encIn encBits :=
  encSessionRecord_fields_polyTime.snd'.fst'.snd'.snd'.comp hf

/-- Reading `SessionRecord.resultSet` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_resultSet_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).resultSet) encIn (encList encBits) :=
  encSessionRecord_fields_polyTime.snd'.snd'.fst'.comp hf

/-- Reading `SessionRecord.commitment` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_commitment_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).commitment) encIn encMerkleCommitment :=
  encSessionRecord_fields_polyTime.snd'.snd'.snd'.fst'.comp hf

/-- Reading `SessionRecord.consumed` is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_consumed_polyTime {f : γ → SessionRecord}
    (hf : ComputableInPolyTime f encIn encSessionRecord) :
    ComputableInPolyTime (fun a => (f a).consumed) encIn encBool :=
  encSessionRecord_fields_polyTime.snd'.snd'.snd'.snd'.comp hf

/-- Constructing a `SessionRecord` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encSessionRecord_mk_polyTime
    {sid nonce pv e mode : γ → List Bool} {exp : γ → ℕ}
    {R : γ → List (List Bool)} {comm : γ → MerkleCommitment} {cons : γ → Bool}
    (hsid : ComputableInPolyTime sid encIn encBits)
    (hn : ComputableInPolyTime nonce encIn encBits)
    (hexp : ComputableInPolyTime exp encIn encNat)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hm : ComputableInPolyTime mode encIn encBits)
    (hR : ComputableInPolyTime R encIn (encList encBits))
    (hcomm : ComputableInPolyTime comm encIn encMerkleCommitment)
    (hcons : ComputableInPolyTime cons encIn encBool) :
    ComputableInPolyTime
      (fun a => SessionRecord.mk (sid a) (nonce a) (exp a) (pv a) (e a)
        (mode a) (R a) (comm a) (cons a))
      encIn encSessionRecord :=
  ComputableInPolyTime.of_enc_eq
    ((hsid.prod (hn.prod hexp)).prod
      ((hpv.prod (he.prod hm)).prod (hR.prod (hcomm.prod hcons))))
    fun _ => rfl

end SessionRecordPolyTime

/-- Signed session receipt `ρ = Sign_srv(S, N, t_exp, root(R), mode, pv, e)` issued by the server
for offline auditability (Section 4.7, Appendix A). -/
@[ext]
structure SignedReceipt where
  /-- Session identifier `S`. -/
  sessionId : List Bool
  /-- Session nonce `N`. -/
  nonce : List Bool
  /-- Expiry timestamp `t_exp`. -/
  expiry : ℕ
  /-- Merkle commitment `root(R)`. -/
  commitment : MerkleCommitment
  /-- Verifier mode identifier. -/
  mode : List Bool
  /-- Policy version `pv`. -/
  policyVersion : List Bool
  /-- Epoch `e`. -/
  epoch : List Bool
  /-- Server digital signature over the canonical receipt payload. -/
  signature : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Canonical length-prefixed signed message payload of a `SignedReceipt`. -/
def SignedReceipt.payload (r : SignedReceipt) : List Bool :=
  receiptPayload r.sessionId r.nonce r.expiry (encodeCommitment r.commitment)
    r.mode r.policyVersion r.epoch

/-- Equation lemma for `SignedReceipt.payload` on a constructed receipt. -/
@[simp]
theorem SignedReceipt.payload_mk (sid nonce : List Bool) (expiry : ℕ)
    (comm : MerkleCommitment) (mode pv epoch sig : List Bool) :
    (SignedReceipt.mk sid nonce expiry comm mode pv epoch sig).payload =
      receiptPayload sid nonce expiry (encodeCommitment comm) mode pv epoch := by
  rfl

/-- Two receipts with equal payloads agree on all seven signed context fields. -/
theorem SignedReceipt.payload_injective_fields {r₁ r₂ : SignedReceipt}
    (h : r₁.payload = r₂.payload) :
    r₁.sessionId = r₂.sessionId ∧ r₁.nonce = r₂.nonce ∧ r₁.expiry = r₂.expiry ∧
      r₁.commitment = r₂.commitment ∧ r₁.mode = r₂.mode ∧
      r₁.policyVersion = r₂.policyVersion ∧ r₁.epoch = r₂.epoch := by
  have hinj := receiptPayload_injective h
  exact ⟨hinj.1, hinj.2.1, hinj.2.2.1, encodeCommitment_injective hinj.2.2.2.1,
    hinj.2.2.2.2.1, hinj.2.2.2.2.2.1, hinj.2.2.2.2.2.2⟩

/-- Canonical bit-string encoding of `SignedReceipt`. -/
def encSignedReceipt : SignedReceipt ↪ List Bool :=
  encOfEquiv
    { toFun r :=
        ((r.sessionId, r.nonce, r.expiry, r.commitment),
         (r.mode, r.policyVersion, r.epoch, r.signature))
      invFun p :=
        ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2,
          p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encBits (encPair encBits (encPair encNat encMerkleCommitment)))
      (encPair encBits (encPair encBits (encPair encBits encBits))))

section SignedReceiptPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encSignedReceipt_fields_polyTime :
    ComputableInPolyTime
      (fun r : SignedReceipt =>
        ((r.sessionId, r.nonce, r.expiry, r.commitment),
         (r.mode, r.policyVersion, r.epoch, r.signature)))
      encSignedReceipt
      (encPair (encPair encBits (encPair encBits (encPair encNat encMerkleCommitment)))
        (encPair encBits (encPair encBits (encPair encBits encBits)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `SignedReceipt.sessionId` is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_sessionId_polyTime {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).sessionId) encIn encBits :=
  encSignedReceipt_fields_polyTime.fst'.fst'.comp hf

/-- Reading `SignedReceipt.nonce` is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_nonce_polyTime {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).nonce) encIn encBits :=
  encSignedReceipt_fields_polyTime.fst'.snd'.fst'.comp hf

/-- Reading `SignedReceipt.expiry` is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_expiry_polyTime {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).expiry) encIn encNat :=
  encSignedReceipt_fields_polyTime.fst'.snd'.snd'.fst'.comp hf

/-- Reading `SignedReceipt.commitment` is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_commitment_polyTime {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).commitment) encIn encMerkleCommitment :=
  encSignedReceipt_fields_polyTime.fst'.snd'.snd'.snd'.comp hf

/-- Reading `SignedReceipt.mode` is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_mode_polyTime {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).mode) encIn encBits :=
  encSignedReceipt_fields_polyTime.snd'.fst'.comp hf

/-- Reading `SignedReceipt.policyVersion` is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_policyVersion_polyTime {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).policyVersion) encIn encBits :=
  encSignedReceipt_fields_polyTime.snd'.snd'.fst'.comp hf

/-- Reading `SignedReceipt.epoch` is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_epoch_polyTime {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).epoch) encIn encBits :=
  encSignedReceipt_fields_polyTime.snd'.snd'.snd'.fst'.comp hf

/-- Reading `SignedReceipt.signature` is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_signature_polyTime {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).signature) encIn encBits :=
  encSignedReceipt_fields_polyTime.snd'.snd'.snd'.snd'.comp hf

/-- Computing `SignedReceipt.payload` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_signedReceipt_payload {f : γ → SignedReceipt}
    (hf : ComputableInPolyTime f encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => (f a).payload) encIn encBits :=
  computableInPolyTime_receiptPayload (by fun_prop) (by fun_prop) (by fun_prop)
    (computableInPolyTime_encodeCommitment (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop)

/-- Constructing a `SignedReceipt` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encSignedReceipt_mk_polyTime
    {sid nonce mode pv e sig : γ → List Bool} {exp : γ → ℕ} {comm : γ → MerkleCommitment}
    (hsid : ComputableInPolyTime sid encIn encBits)
    (hn : ComputableInPolyTime nonce encIn encBits)
    (hexp : ComputableInPolyTime exp encIn encNat)
    (hcomm : ComputableInPolyTime comm encIn encMerkleCommitment)
    (hmode : ComputableInPolyTime mode encIn encBits)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime
      (fun a => SignedReceipt.mk (sid a) (nonce a) (exp a) (comm a)
        (mode a) (pv a) (e a) (sig a))
      encIn encSignedReceipt :=
  ComputableInPolyTime.of_enc_eq
    ((hsid.prod (hn.prod (hexp.prod hcomm))).prod
      (hmode.prod (hpv.prod (he.prod hsig))))
    fun _ => rfl

end SignedReceiptPolyTime

/-- Core SBPP proof transcript `τ = (π, pub, D)` (Definition of Core SBPP Verification,
Section 5.5). -/
@[ext]
structure CoreTranscript where
  /-- Zero-knowledge proximity proof `π`. -/
  proof : List Bool
  /-- Public inputs including `challengeDigest` (`pub[7]`). -/
  pub : PublicInput
  /-- Target drop identifier `D`. -/
  dropId : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `CoreTranscript`. -/
def encCoreTranscript : CoreTranscript ↪ List Bool :=
  encOfEquiv
    { toFun t := (t.proof, (t.pub, t.dropId))
      invFun p := ⟨p.1, p.2.1, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair encBits (encPair encPublicInput encBits))

section CoreTranscriptPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encCoreTranscript_fields_polyTime :
    ComputableInPolyTime (fun t : CoreTranscript => (t.proof, (t.pub, t.dropId)))
      encCoreTranscript (encPair encBits (encPair encPublicInput encBits)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `CoreTranscript.proof` is polynomial-time. -/
@[fun_prop]
theorem encCoreTranscript_proof_polyTime {f : γ → CoreTranscript}
    (hf : ComputableInPolyTime f encIn encCoreTranscript) :
    ComputableInPolyTime (fun a => (f a).proof) encIn encBits :=
  encCoreTranscript_fields_polyTime.fst'.comp hf

/-- Reading `CoreTranscript.pub` is polynomial-time. -/
@[fun_prop]
theorem encCoreTranscript_pub_polyTime {f : γ → CoreTranscript}
    (hf : ComputableInPolyTime f encIn encCoreTranscript) :
    ComputableInPolyTime (fun a => (f a).pub) encIn encPublicInput :=
  encCoreTranscript_fields_polyTime.snd'.fst'.comp hf

/-- Reading `CoreTranscript.dropId` is polynomial-time. -/
@[fun_prop]
theorem encCoreTranscript_dropId_polyTime {f : γ → CoreTranscript}
    (hf : ComputableInPolyTime f encIn encCoreTranscript) :
    ComputableInPolyTime (fun a => (f a).dropId) encIn encBits :=
  encCoreTranscript_fields_polyTime.snd'.snd'.comp hf

/-- Constructing a `CoreTranscript` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encCoreTranscript_mk_polyTime {π d : γ → List Bool} {pub : γ → PublicInput}
    (hπ : ComputableInPolyTime π encIn encBits)
    (hpub : ComputableInPolyTime pub encIn encPublicInput)
    (hd : ComputableInPolyTime d encIn encBits) :
    ComputableInPolyTime (fun a => CoreTranscript.mk (π a) (pub a) (d a))
      encIn encCoreTranscript :=
  ComputableInPolyTime.of_enc_eq (hπ.prod (hpub.prod hd)) fun _ => rfl

end CoreTranscriptPolyTime

/-- Full SBPP online transcript `τ = (π, pub, D, merkleWitness)` (Definition of Full SBPP
Verification, Section 5.7). -/
@[ext]
structure FullTranscript where
  /-- Zero-knowledge proximity proof `π`. -/
  proof : List Bool
  /-- Public inputs including `challengeDigest` (`pub[7]`). -/
  pub : PublicInput
  /-- Target drop identifier `D`. -/
  dropId : List Bool
  /-- Merkle membership witness for `D` against `root_S`. -/
  merkleWitness : MerkleWitness
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `FullTranscript`. -/
def encFullTranscript : FullTranscript ↪ List Bool :=
  encOfEquiv
    { toFun t := ((t.proof, t.pub), (t.dropId, t.merkleWitness))
      invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encBits encPublicInput) (encPair encBits encMerkleWitness))

section FullTranscriptPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encFullTranscript_fields_polyTime :
    ComputableInPolyTime
      (fun t : FullTranscript => ((t.proof, t.pub), (t.dropId, t.merkleWitness)))
      encFullTranscript
      (encPair (encPair encBits encPublicInput) (encPair encBits encMerkleWitness)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `FullTranscript.proof` is polynomial-time. -/
@[fun_prop]
theorem encFullTranscript_proof_polyTime {f : γ → FullTranscript}
    (hf : ComputableInPolyTime f encIn encFullTranscript) :
    ComputableInPolyTime (fun a => (f a).proof) encIn encBits :=
  encFullTranscript_fields_polyTime.fst'.fst'.comp hf

/-- Reading `FullTranscript.pub` is polynomial-time. -/
@[fun_prop]
theorem encFullTranscript_pub_polyTime {f : γ → FullTranscript}
    (hf : ComputableInPolyTime f encIn encFullTranscript) :
    ComputableInPolyTime (fun a => (f a).pub) encIn encPublicInput :=
  encFullTranscript_fields_polyTime.fst'.snd'.comp hf

/-- Reading `FullTranscript.dropId` is polynomial-time. -/
@[fun_prop]
theorem encFullTranscript_dropId_polyTime {f : γ → FullTranscript}
    (hf : ComputableInPolyTime f encIn encFullTranscript) :
    ComputableInPolyTime (fun a => (f a).dropId) encIn encBits :=
  encFullTranscript_fields_polyTime.snd'.fst'.comp hf

/-- Reading `FullTranscript.merkleWitness` is polynomial-time. -/
@[fun_prop]
theorem encFullTranscript_merkleWitness_polyTime {f : γ → FullTranscript}
    (hf : ComputableInPolyTime f encIn encFullTranscript) :
    ComputableInPolyTime (fun a => (f a).merkleWitness) encIn encMerkleWitness :=
  encFullTranscript_fields_polyTime.snd'.snd'.comp hf

end FullTranscriptPolyTime

/-- Total polynomial-time decoder for `encFullTranscript`. -/
def decFullTranscript : Decoder encFullTranscript :=
  (Decoder.pair (Decoder.pair .bits decPublicInput)
    (Decoder.pair .bits decMerkleWitness)).map
    (fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩)
    (fun t => ((t.proof, t.pub), (t.dropId, t.merkleWitness)))
    (fun _ => rfl) (fun _ => rfl)

/-- Offline audit transcript `τ_audit = (π, pub, D, merklePath, ρ)` (Sections 4.6, 4.7, 5.1, and
Appendix A). -/
@[ext]
structure AuditTranscript where
  /-- Zero-knowledge proximity proof `π`. -/
  proof : List Bool
  /-- Public inputs including `challengeDigest` (`pub[7]`). -/
  pub : PublicInput
  /-- Target drop identifier `D`. -/
  dropId : List Bool
  /-- Merkle membership witness for `D`. -/
  merkleWitness : MerkleWitness
  /-- Server-signed session receipt `ρ`. -/
  receipt : SignedReceipt
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string encoding of `AuditTranscript`. -/
def encAuditTranscript : AuditTranscript ↪ List Bool :=
  encOfEquiv
    { toFun t := ((t.proof, t.pub), (t.dropId, t.merkleWitness, t.receipt))
      invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (encPair (encPair encBits encPublicInput)
      (encPair encBits (encPair encMerkleWitness encSignedReceipt)))

section AuditTranscriptPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem encAuditTranscript_fields_polyTime :
    ComputableInPolyTime
      (fun t : AuditTranscript => ((t.proof, t.pub), (t.dropId, t.merkleWitness, t.receipt)))
      encAuditTranscript
      (encPair (encPair encBits encPublicInput)
        (encPair encBits (encPair encMerkleWitness encSignedReceipt))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `AuditTranscript.proof` is polynomial-time. -/
@[fun_prop]
theorem encAuditTranscript_proof_polyTime {f : γ → AuditTranscript}
    (hf : ComputableInPolyTime f encIn encAuditTranscript) :
    ComputableInPolyTime (fun a => (f a).proof) encIn encBits :=
  encAuditTranscript_fields_polyTime.fst'.fst'.comp hf

/-- Reading `AuditTranscript.pub` is polynomial-time. -/
@[fun_prop]
theorem encAuditTranscript_pub_polyTime {f : γ → AuditTranscript}
    (hf : ComputableInPolyTime f encIn encAuditTranscript) :
    ComputableInPolyTime (fun a => (f a).pub) encIn encPublicInput :=
  encAuditTranscript_fields_polyTime.fst'.snd'.comp hf

/-- Reading `AuditTranscript.dropId` is polynomial-time. -/
@[fun_prop]
theorem encAuditTranscript_dropId_polyTime {f : γ → AuditTranscript}
    (hf : ComputableInPolyTime f encIn encAuditTranscript) :
    ComputableInPolyTime (fun a => (f a).dropId) encIn encBits :=
  encAuditTranscript_fields_polyTime.snd'.fst'.comp hf

/-- Reading `AuditTranscript.merkleWitness` is polynomial-time. -/
@[fun_prop]
theorem encAuditTranscript_merkleWitness_polyTime {f : γ → AuditTranscript}
    (hf : ComputableInPolyTime f encIn encAuditTranscript) :
    ComputableInPolyTime (fun a => (f a).merkleWitness) encIn encMerkleWitness :=
  encAuditTranscript_fields_polyTime.snd'.snd'.fst'.comp hf

/-- Reading `AuditTranscript.receipt` is polynomial-time. -/
@[fun_prop]
theorem encAuditTranscript_receipt_polyTime {f : γ → AuditTranscript}
    (hf : ComputableInPolyTime f encIn encAuditTranscript) :
    ComputableInPolyTime (fun a => (f a).receipt) encIn encSignedReceipt :=
  encAuditTranscript_fields_polyTime.snd'.snd'.snd'.comp hf

/-- Constructing an `AuditTranscript` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encAuditTranscript_mk_polyTime
    {π d : γ → List Bool} {pub : γ → PublicInput} {w : γ → MerkleWitness}
    {r : γ → SignedReceipt}
    (hπ : ComputableInPolyTime π encIn encBits)
    (hpub : ComputableInPolyTime pub encIn encPublicInput)
    (hd : ComputableInPolyTime d encIn encBits)
    (hw : ComputableInPolyTime w encIn encMerkleWitness)
    (hr : ComputableInPolyTime r encIn encSignedReceipt) :
    ComputableInPolyTime (fun a => AuditTranscript.mk (π a) (pub a) (d a) (w a) (r a))
      encIn encAuditTranscript :=
  ComputableInPolyTime.of_enc_eq ((hπ.prod hpub).prod (hd.prod (hw.prod hr))) fun _ => rfl

end AuditTranscriptPolyTime

end Papers.arxiv_2604_03902
