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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Canonical Length-Prefixed Encoding, Domain Separators, and SBPP Challenge Digests

This module formalizes the canonical length-prefixed encoding `LP(·)`, domain separation tags, and
challenge-digest constructions from Yoshiyuki Ootani, *Search-Bound Proximity Proofs: Binding
Encrypted Geographic Search to Zero-Knowledge Verification* (`arXiv:2604.03902`, Equations (1)–(4),
Sections 2.3, 4.1, 4.4, 4.7, 5.4, and 6).

## Main definitions

* `Papers.arxiv_2604_03902.lpField`, `Papers.arxiv_2604_03902.lpEncode`: unary length-prefixed
  canonical encoding `LP(·)` over bit-string fields.
* `Papers.arxiv_2604_03902.domainSbppV1`, `domainSbppLeaf`, `domainSbppNode`,
  `domainSbppReceipt`: concrete UTF-8 bit-string encodings of the SBPP domain separators
  `"SBPP-v1"`, `"SBPP-LEAF"`, `"SBPP-NODE"`, and `"SBPP-RECEIPT"`.
* `Papers.arxiv_2604_03902.contextDigestInput`, `contextDigest`: Zairn context-binding digest
  `H(LP(D, pv, e))` (Equation (1)).
* `Papers.arxiv_2604_03902.coreDigestInput`, `coreDigest`: Core SBPP challenge digest
  `H(LP("SBPP-v1", D, pv, e, N))` (Equation (3)).
* `Papers.arxiv_2604_03902.fullDigestInput`, `fullDigest`: Full SBPP challenge digest
  `H(LP("SBPP-v1", D, pv, e, N, root))` (Equations (2) and (4)).
* `Papers.arxiv_2604_03902.merkleLeafInput`: domain-separated Merkle leaf preimage
  `LP("SBPP-LEAF", D)` (Section 5.7, Appendix A).
* `Papers.arxiv_2604_03902.receiptPayload`: canonical length-prefixed signed-receipt payload
  `LP(S, N, t_exp, root, mode, pv, e)` (Section 4.7).

## Main results

* `Papers.arxiv_2604_03902.lpEncode_injective`: injectivity of `LP(·)`.
* `Papers.arxiv_2604_03902.coreDigestInput_injective`, `fullDigestInput_injective`,
  `merkleLeafInput_injective`, `receiptPayload_injective`: injectivity of each structured preimage.
* `Papers.arxiv_2604_03902.coreDigestInput_ne_contextDigestInput`,
  `fullDigestInput_ne_contextDigestInput`, `coreDigestInput_ne_fullDigestInput`,
  `merkleLeafInput_ne_nil`: domain-separation and downgrade-prevention guarantees.
* `Papers.arxiv_2604_03902.computableInPolyTime_lpField`,
  `computableInPolyTime_coreDigestInput`, `computableInPolyTime_fullDigestInput`,
  `computableInPolyTime_merkleLeafInput`, `computableInPolyTime_receiptPayload`: plain
  polynomial-time certificates in `Turing.MultiTapeTM.ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2604_03902

open Turing.MultiTapeTM

/-! ### Byte-to-bit domain separator helpers -/

/-- Convert a single byte (`UInt8`) to its 8 big-endian bits. -/
def byteToBits (b : UInt8) : List Bool :=
  (List.range 8).map fun i => b.toNat.testBit (7 - i)

/-- Encode a list of ASCII/UTF-8 bytes to its canonical big-endian bit list. -/
def asciiBytesToBits (bs : List UInt8) : List Bool :=
  bs.flatMap byteToBits

/-- Domain separator `"SBPP-v1"` (ASCII bytes) for SBPP challenge digests
(Section 4.4, Section 6). -/
def domainSbppV1 : List Bool :=
  asciiBytesToBits [0x53, 0x42, 0x50, 0x50, 0x2d, 0x76, 0x31]

/-- Domain separator `"SBPP-LEAF"` (ASCII bytes) for SBPP Merkle leaf hashing
(Section 5.7, Section 6). -/
def domainSbppLeaf : List Bool :=
  asciiBytesToBits [0x53, 0x42, 0x50, 0x50, 0x2d, 0x4c, 0x45, 0x41, 0x46]

/-- Domain separator `"SBPP-NODE"` (ASCII bytes) for SBPP Merkle internal node hashing
(Section 6). -/
def domainSbppNode : List Bool :=
  asciiBytesToBits [0x53, 0x42, 0x50, 0x50, 0x2d, 0x4e, 0x4f, 0x44, 0x45]

/-- Domain separator `"SBPP-RECEIPT"` (ASCII bytes) for signed session receipts (Section 4.7). -/
def domainSbppReceipt : List Bool :=
  asciiBytesToBits [0x53, 0x42, 0x50, 0x50, 0x2d, 0x52, 0x45, 0x43, 0x45, 0x49, 0x50, 0x54]

/-- The SBPP challenge-digest and Merkle-leaf domain separators are distinct. -/
theorem domainSbppV1_ne_domainSbppLeaf : domainSbppV1 ≠ domainSbppLeaf := by
  intro h
  have hlen := congrArg List.length h
  simp only [domainSbppV1, domainSbppLeaf, asciiBytesToBits, byteToBits,
    List.length_flatMap, List.map_cons, List.map_nil, List.length_map, List.length_range,
    List.sum_cons, List.sum_nil] at hlen
  omega

/-- The SBPP challenge-digest and Merkle-node domain separators are distinct. -/
theorem domainSbppV1_ne_domainSbppNode : domainSbppV1 ≠ domainSbppNode := by
  intro h
  have hlen := congrArg List.length h
  simp only [domainSbppV1, domainSbppNode, asciiBytesToBits, byteToBits,
    List.length_flatMap, List.map_cons, List.map_nil, List.length_map, List.length_range,
    List.sum_cons, List.sum_nil] at hlen
  omega

/-- The SBPP Merkle-leaf and Merkle-node domain separators are distinct. -/
theorem domainSbppLeaf_ne_domainSbppNode : domainSbppLeaf ≠ domainSbppNode := by
  intro h
  have hget := congrArg (fun l : List Bool => l[46]?) h
  simp only [domainSbppLeaf, domainSbppNode, asciiBytesToBits] at hget
  revert hget
  decide

/-! ### Canonical length-prefixed encoding `LP(·)` -/

/-- Length-prefixed encoding of a single bit-string field: its length in unary (`x.length` ones),
followed by a `false` delimiter bit, followed by the raw bits of `x`. -/
def lpField (x : List Bool) : List Bool :=
  List.replicate x.length true ++ false :: x

/-- Canonical length-prefixed encoding `LP(x₁, ..., xₖ)` of a list of bit-string fields. -/
def lpEncode (xs : List (List Bool)) : List Bool :=
  xs.flatMap lpField

/-- Length of a single length-prefixed field. -/
@[simp]
theorem length_lpField (x : List Bool) : (lpField x).length = 2 * x.length + 1 := by
  simp only [lpField, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- A single length-prefixed field is never empty. -/
theorem lpField_ne_nil (x : List Bool) : lpField x ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [length_lpField, List.length_nil] at hlen
  omega

/-- Empty field list encodes to the empty bit string. -/
@[simp]
theorem lpEncode_nil : lpEncode [] = [] := by
  simp only [lpEncode, List.flatMap_nil]

/-- Encoding a cons list prepends `lpField a` to `lpEncode l`. -/
@[simp]
theorem lpEncode_cons (a : List Bool) (l : List (List Bool)) :
    lpEncode (a :: l) = lpField a ++ lpEncode l := by
  simp only [lpEncode, List.flatMap_cons]

/-- Concatenating field lists concatenates their length-prefixed encodings. -/
@[simp]
theorem lpEncode_append (l₁ l₂ : List (List Bool)) :
    lpEncode (l₁ ++ l₂) = lpEncode l₁ ++ lpEncode l₂ := by
  simp only [lpEncode, List.flatMap_append]

private theorem replicate_true_cons_false_append_inj {m n : ℕ} {r₁ r₂ : List Bool}
    (h : List.replicate m true ++ false :: r₁ = List.replicate n true ++ false :: r₂) :
    m = n ∧ r₁ = r₂ := by
  have hmn : m = n := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l : List Bool => l[m]?) h
      have hl : (List.replicate m true ++ false :: r₁)[m]? = some false := by
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
        rfl
      have hr : (List.replicate n true ++ false :: r₂)[m]? = some true := by
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
        simp [hlt]
      rw [hl, hr] at hget
      cases hget
    · have hget := congrArg (fun l : List Bool => l[n]?) h
      have hl : (List.replicate m true ++ false :: r₁)[n]? = some true := by
        rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_replicate]
        simp [hgt]
      have hr : (List.replicate n true ++ false :: r₂)[n]? = some false := by
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
        rfl
      rw [hl, hr] at hget
      cases hget
  subst hmn
  have hrest := List.append_cancel_left h
  exact ⟨rfl, List.cons.inj hrest |>.2⟩

/-- Prefix-freeness of `lpField`: a length-prefixed field followed by a suffix uniquely determines
both the field and the suffix. -/
theorem lpField_append_inj {x y r₁ r₂ : List Bool}
    (h : lpField x ++ r₁ = lpField y ++ r₂) : x = y ∧ r₁ = r₂ := by
  simp only [lpField, List.append_assoc, List.cons_append] at h
  obtain ⟨hlen, htail⟩ := replicate_true_cons_false_append_inj h
  exact List.append_inj htail hlen

/-- Canonical length-prefixed encoding `lpEncode` is injective on all lists of bit strings
(Section 4.4, Section 5.5, Theorem 4). -/
theorem lpEncode_injective : Function.Injective lpEncode := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [lpEncode_nil, lpEncode_cons] at h
      exfalso
      have hlen := congrArg List.length h
      simp only [List.length_nil, List.length_append, length_lpField] at hlen
      omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [lpEncode_nil, lpEncode_cons] at h
      exfalso
      have hlen := congrArg List.length h
      simp only [List.length_nil, List.length_append, length_lpField] at hlen
      omega
    | cons b ys =>
      simp only [lpEncode_cons] at h
      obtain ⟨hab, hrest⟩ := lpField_append_inj h
      rw [hab, ih hrest]

/-- Any non-empty list of fields has a non-empty length-prefixed encoding. -/
theorem lpEncode_ne_nil_of_ne_nil {xs : List (List Bool)} (h : xs ≠ []) :
    lpEncode xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl h
  | cons a rest =>
    intro heq
    have hlen := congrArg List.length heq
    simp only [lpEncode_cons, List.length_append, length_lpField, List.length_nil] at hlen
    omega

/-- Length of `lpEncode xs` as the sum of encoded field lengths. -/
theorem length_lpEncode (xs : List (List Bool)) :
    (lpEncode xs).length = (xs.map fun x => 2 * x.length + 1).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih]

/-! ### Polynomial-time certificates for `lpField` and `lpEncode` -/

/-- Encoding a single bit-string field with `lpField` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lpField :
    ComputableInPolyTime lpField encBits encBits := by
  have hrep : ComputableInPolyTime (fun x : List Bool => List.replicate x.length true)
      encBits encBits :=
    ComputableInPolyTime.length_bits.of_enc_eq fun x => by
      simp only [encUnary_apply, encBits_apply]
  have hdelim : ComputableInPolyTime (fun x : List Bool => false :: x) encBits encBits := by
    have hconst : ComputableInPolyTime (fun _ : List Bool => [false]) encBits encBits :=
      ComputableInPolyTime.const [false]
    exact (ComputableInPolyTime.bitsAppend hconst ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend hrep hdelim).of_enc_eq fun _ => rfl

/-- Composing `lpField` with a polynomial-time bit-string map is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_lpField_comp {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => lpField (f a)) encIn encBits :=
  computableInPolyTime_lpField.comp hf

/-- Encoding an arbitrary list of bit-string fields with `lpEncode` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_lpEncode :
    ComputableInPolyTime lpEncode (encList encBits) encBits := by
  have heq (xs : List (List Bool)) :
      xs.foldl (fun acc x => acc ++ lpField x) [] = lpEncode xs := by
    suffices ∀ acc, xs.foldl (fun a x => a ++ lpField x) acc = acc ++ lpEncode xs by
      simpa using this []
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, lpEncode_cons, ih, List.append_assoc]
  have hstep : ComputableInPolyTime
      (fun p : (Unit × List Bool) × List Bool => p.1.2 ++ lpField p.2)
      (encPair (encPair (encFinEnum Unit) encBits) encBits) encBits := by
    have h1 : ComputableInPolyTime
        (fun p : (Unit × List Bool) × List Bool => p.1.2)
        (encPair (encPair (encFinEnum Unit) encBits) encBits) encBits := by fun_prop
    have h2 : ComputableInPolyTime
        (fun p : (Unit × List Bool) × List Bool => lpField p.2)
        (encPair (encPair (encFinEnum Unit) encBits) encBits) encBits := by fun_prop
    exact ComputableInPolyTime.bitsAppend h1 h2
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encList encBits) (encP := encFinEnum Unit) (encA := encBits)
    (encL := encList encBits) (encB := encBits)
    (par := fun _ => ()) (list := fun xs : List (List Bool) => xs)
    (init := fun _ => ([] : List Bool))
    (step := fun _ acc x => acc ++ lpField x)
    (.const ()) ComputableInPolyTime.id' (.const []) hstep
    (growth := fun xs => 2 * (encList encBits xs).length + 1)
    (((PolyBounded.const 2).mul
      (ComputableInPolyTime.id' (encIn := encList encBits)).polyBounded_length).add (.const 1))
    (fun xs acc x hmem => by
      have hx : x.length ≤ (encList encBits xs).length := by
        have hsum := List.le_sum_of_mem
          (List.mem_map_of_mem (f := fun y : List Bool => 2 * y.length + 1) hmem)
        have hlen := length_encList (enc := encBits) xs
        simp only [encBits_apply] at hlen
        omega
      simp only [encBits_apply, List.length_append, length_lpField]
      omega)
  exact hfold.of_enc_eq fun xs => by simp only [heq]

/-! ### Structured SBPP preimages and challenge digests (Equations (1)–(4)) -/

/-- Preimage `LP(D, pv, e)` for the Zairn proof-level context digest (Equation (1)). -/
def contextDigestInput (dropId policyVersion epoch : List Bool) : List Bool :=
  lpEncode [dropId, policyVersion, epoch]

/-- Zairn context-binding digest `H(LP(D, pv, e))` (Equation (1), Section 2.3). -/
def contextDigest (H : List Bool → List Bool → List Bool) (k : List Bool)
    (dropId policyVersion epoch : List Bool) : List Bool :=
  H k (contextDigestInput dropId policyVersion epoch)

/-- Preimage `LP("SBPP-v1", D, pv, e, N)` for the Core SBPP challenge digest (Equation (3)). -/
def coreDigestInput (dropId policyVersion epoch nonce : List Bool) : List Bool :=
  lpEncode [domainSbppV1, dropId, policyVersion, epoch, nonce]

/-- Core SBPP challenge digest `cd_core(S, D) = H(LP("SBPP-v1", D, pv, e, N_S))`
(Equation (3), Section 5.4). -/
def coreDigest (H : List Bool → List Bool → List Bool) (k : List Bool)
    (dropId policyVersion epoch nonce : List Bool) : List Bool :=
  H k (coreDigestInput dropId policyVersion epoch nonce)

/-- Equation relating `coreDigest` to `H k (coreDigestInput ...)`. -/
theorem coreDigest_eq (H : List Bool → List Bool → List Bool) (k : List Bool)
    (dropId policyVersion epoch nonce : List Bool) :
    coreDigest H k dropId policyVersion epoch nonce =
      H k (coreDigestInput dropId policyVersion epoch nonce) := by
  rfl

/-- Preimage `LP("SBPP-v1", D, pv, e, N, root)` for the Full SBPP challenge digest
(Equations (2) and (4)). -/
def fullDigestInput (dropId policyVersion epoch nonce root : List Bool) : List Bool :=
  lpEncode [domainSbppV1, dropId, policyVersion, epoch, nonce, root]

/-- Full SBPP challenge digest `cd_full(S, D) = H(LP("SBPP-v1", D, pv, e, N_S, root_S))`
(Equations (2) and (4), Sections 4.1 and 5.4). -/
def fullDigest (H : List Bool → List Bool → List Bool) (k : List Bool)
    (dropId policyVersion epoch nonce root : List Bool) : List Bool :=
  H k (fullDigestInput dropId policyVersion epoch nonce root)

/-- Equation relating `fullDigest` to `H k (fullDigestInput ...)`. -/
theorem fullDigest_eq (H : List Bool → List Bool → List Bool) (k : List Bool)
    (dropId policyVersion epoch nonce root : List Bool) :
    fullDigest H k dropId policyVersion epoch nonce root =
      H k (fullDigestInput dropId policyVersion epoch nonce root) := by
  rfl

/-- Domain-separated Merkle leaf preimage `LP("SBPP-LEAF", D)` (Section 5.7, Appendix A). -/
def merkleLeafInput (dropId : List Bool) : List Bool :=
  lpEncode [domainSbppLeaf, dropId]

/-- Canonical signed-receipt payload `LP("SBPP-RECEIPT", S, N, encNat t_exp, root, mode, pv, e)`
encoding all seven receipt fields `(S, N, t_exp, root(R), mode, pv, e)` from Section 4.7 with a
dedicated domain separator. -/
def receiptPayload (sessionId nonce : List Bool) (expiry : ℕ)
    (root mode policyVersion epoch : List Bool) : List Bool :=
  lpEncode [domainSbppReceipt, sessionId, nonce, encNat expiry, root, mode, policyVersion, epoch]

/-! ### Injectivity, domain separation, and downgrade prevention -/

/-- `contextDigestInput` is injective in `(D, pv, e)`. -/
theorem contextDigestInput_injective {d₁ p₁ e₁ d₂ p₂ e₂ : List Bool}
    (h : contextDigestInput d₁ p₁ e₁ = contextDigestInput d₂ p₂ e₂) :
    d₁ = d₂ ∧ p₁ = p₂ ∧ e₁ = e₂ := by
  have hlist := lpEncode_injective h
  simp only [List.cons.injEq, and_true] at hlist
  exact hlist

/-- `coreDigestInput` is injective in `(D, pv, e, N)`. -/
theorem coreDigestInput_injective {d₁ p₁ e₁ n₁ d₂ p₂ e₂ n₂ : List Bool}
    (h : coreDigestInput d₁ p₁ e₁ n₁ = coreDigestInput d₂ p₂ e₂ n₂) :
    d₁ = d₂ ∧ p₁ = p₂ ∧ e₁ = e₂ ∧ n₁ = n₂ := by
  have hlist := lpEncode_injective h
  simp only [List.cons.injEq, true_and, and_true] at hlist
  exact hlist

/-- Distinct nonces always yield distinct Core SBPP preimages, even across arbitrary drops, policy
versions, and epochs. -/
theorem coreDigestInput_ne_of_nonce_ne {d₁ p₁ e₁ n₁ d₂ p₂ e₂ n₂ : List Bool}
    (hne : n₁ ≠ n₂) :
    coreDigestInput d₁ p₁ e₁ n₁ ≠ coreDigestInput d₂ p₂ e₂ n₂ := fun h =>
  hne (coreDigestInput_injective h).2.2.2

/-- `fullDigestInput` is injective in `(D, pv, e, N, root)`. -/
theorem fullDigestInput_injective {d₁ p₁ e₁ n₁ r₁ d₂ p₂ e₂ n₂ r₂ : List Bool}
    (h : fullDigestInput d₁ p₁ e₁ n₁ r₁ = fullDigestInput d₂ p₂ e₂ n₂ r₂) :
    d₁ = d₂ ∧ p₁ = p₂ ∧ e₁ = e₂ ∧ n₁ = n₂ ∧ r₁ = r₂ := by
  have hlist := lpEncode_injective h
  simp only [List.cons.injEq, true_and, and_true] at hlist
  exact hlist

/-- Distinct authorization contexts `(N, root)` always yield distinct Full SBPP preimages. -/
theorem fullDigestInput_ne_of_context_ne {d₁ p₁ e₁ n₁ r₁ d₂ p₂ e₂ n₂ r₂ : List Bool}
    (hne : n₁ ≠ n₂ ∨ r₁ ≠ r₂) :
    fullDigestInput d₁ p₁ e₁ n₁ r₁ ≠ fullDigestInput d₂ p₂ e₂ n₂ r₂ := by
  intro h
  have hinj := fullDigestInput_injective h
  rcases hne with hn | hr
  · exact hn hinj.2.2.2.1
  · exact hr hinj.2.2.2.2

/-- `merkleLeafInput` is injective in the drop identifier `D`. -/
theorem merkleLeafInput_injective : Function.Injective merkleLeafInput := by
  intro d₁ d₂ h
  have hlist := lpEncode_injective h
  simp only [List.cons.injEq, true_and, and_true] at hlist
  exact hlist

/-- `merkleLeafInput D` is never the empty bit string (preventing collisions with Merkle tree
empty-word padding leaves). -/
theorem merkleLeafInput_ne_nil (d : List Bool) : merkleLeafInput d ≠ [] :=
  lpEncode_ne_nil_of_ne_nil (by simp)

/-- `receiptPayload` is injective in all seven receipt fields `(S, N, t_exp, root, mode, pv, e)`. -/
theorem receiptPayload_injective
    {s₁ n₁ r₁ m₁ p₁ e₁ s₂ n₂ r₂ m₂ p₂ e₂ : List Bool} {t₁ t₂ : ℕ}
    (h : receiptPayload s₁ n₁ t₁ r₁ m₁ p₁ e₁ = receiptPayload s₂ n₂ t₂ r₂ m₂ p₂ e₂) :
    s₁ = s₂ ∧ n₁ = n₂ ∧ t₁ = t₂ ∧ r₁ = r₂ ∧ m₁ = m₂ ∧ p₁ = p₂ ∧ e₁ = e₂ := by
  have hlist := lpEncode_injective h
  simp only [List.cons.injEq, true_and, and_true] at hlist
  refine ⟨hlist.1, hlist.2.1, encNat.injective hlist.2.2.1, hlist.2.2.2.1,
    hlist.2.2.2.2.1, hlist.2.2.2.2.2.1, hlist.2.2.2.2.2.2⟩

/-- **Downgrade prevention (Core vs. legacy Zairn)**: a Core SBPP preimage can never equal a
legacy 3-field Zairn context-digest preimage (Section 4.4). -/
theorem coreDigestInput_ne_contextDigestInput (d₁ p₁ e₁ n₁ d₂ p₂ e₂ : List Bool) :
    coreDigestInput d₁ p₁ e₁ n₁ ≠ contextDigestInput d₂ p₂ e₂ := by
  intro h
  have hlen := congrArg List.length (lpEncode_injective h)
  simp at hlen

/-- **Downgrade prevention (Full vs. legacy Zairn)**: a Full SBPP preimage can never equal a
legacy 3-field Zairn context-digest preimage (Section 4.4). -/
theorem fullDigestInput_ne_contextDigestInput (d₁ p₁ e₁ n₁ r₁ d₂ p₂ e₂ : List Bool) :
    fullDigestInput d₁ p₁ e₁ n₁ r₁ ≠ contextDigestInput d₂ p₂ e₂ := by
  intro h
  have hlen := congrArg List.length (lpEncode_injective h)
  simp at hlen

/-- **Core vs. Full mode separation**: a Core SBPP preimage can never equal a Full SBPP preimage. -/
theorem coreDigestInput_ne_fullDigestInput (d₁ p₁ e₁ n₁ d₂ p₂ e₂ n₂ r₂ : List Bool) :
    coreDigestInput d₁ p₁ e₁ n₁ ≠ fullDigestInput d₂ p₂ e₂ n₂ r₂ := by
  intro h
  have hlen := congrArg List.length (lpEncode_injective h)
  simp at hlen

/-- **Leaf vs. Full digest domain separation**: a Merkle leaf preimage can never equal a Full SBPP
challenge-digest preimage. -/
theorem merkleLeafInput_ne_fullDigestInput (d₁ d₂ p₂ e₂ n₂ r₂ : List Bool) :
    merkleLeafInput d₁ ≠ fullDigestInput d₂ p₂ e₂ n₂ r₂ := by
  intro h
  have hlen := congrArg List.length (lpEncode_injective h)
  simp at hlen

/-! ### Polynomial-time certificates for structured preimages and digests -/

private theorem lpEncode_two (a b : List Bool) :
    lpEncode [a, b] = lpField a ++ lpField b := by
  simp

private theorem lpEncode_five (a b c d e : List Bool) :
    lpEncode [a, b, c, d, e] =
      lpField a ++ lpField b ++ lpField c ++ lpField d ++ lpField e := by
  simp [List.append_assoc]

private theorem lpEncode_six (a b c d e f : List Bool) :
    lpEncode [a, b, c, d, e, f] =
      lpField a ++ lpField b ++ lpField c ++ lpField d ++ lpField e ++ lpField f := by
  simp [List.append_assoc]

private theorem lpEncode_eight (a b c d e f g h : List Bool) :
    lpEncode [a, b, c, d, e, f, g, h] =
      lpField a ++ lpField b ++ lpField c ++ lpField d ++
        lpField e ++ lpField f ++ lpField g ++ lpField h := by
  simp [List.append_assoc]

/-- Length of `merkleLeafInput d` in terms of `d.length`. -/
theorem length_merkleLeafInput (d : List Bool) :
    (merkleLeafInput d).length = 2 * domainSbppLeaf.length + 1 + (2 * d.length + 1) := by
  simp only [merkleLeafInput, length_lpEncode, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

/-- Length of `receiptPayload` in terms of its fields. -/
theorem length_receiptPayload (sid nonce : List Bool) (expiry : ℕ)
    (root mode pv e : List Bool) :
    (receiptPayload sid nonce expiry root mode pv e).length =
      (2 * domainSbppReceipt.length + 1) + (2 * sid.length + 1) + (2 * nonce.length + 1) +
      (2 * (encNat expiry).length + 1) + (2 * root.length + 1) + (2 * mode.length + 1) +
      (2 * pv.length + 1) + (2 * e.length + 1) := by
  simp only [receiptPayload, length_lpEncode, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  omega

/-- Computing `merkleLeafInput` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_merkleLeafInput {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → List Bool} (hd : ComputableInPolyTime d encIn encBits) :
    ComputableInPolyTime (fun a => merkleLeafInput (d a)) encIn encBits := by
  have h : (fun a => merkleLeafInput (d a)) = fun a => lpField domainSbppLeaf ++ lpField (d a) := by
    funext a; exact lpEncode_two _ _
  rw [h]
  exact ComputableInPolyTime.bitsAppend (.const _) (computableInPolyTime_lpField_comp hd)

/-- Computing `coreDigestInput` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_coreDigestInput {γ : Type} {encIn : γ ↪ List Bool}
    {d pv e nonce : γ → List Bool}
    (hd : ComputableInPolyTime d encIn encBits)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hn : ComputableInPolyTime nonce encIn encBits) :
    ComputableInPolyTime (fun a => coreDigestInput (d a) (pv a) (e a) (nonce a)) encIn encBits := by
  have h : (fun a => coreDigestInput (d a) (pv a) (e a) (nonce a)) =
      fun a => lpField domainSbppV1 ++ lpField (d a) ++ lpField (pv a) ++
        lpField (e a) ++ lpField (nonce a) := by
    funext a; exact lpEncode_five _ _ _ _ _
  rw [h]
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend (.const _) (computableInPolyTime_lpField_comp hd))
        (computableInPolyTime_lpField_comp hpv))
      (computableInPolyTime_lpField_comp he))
    (computableInPolyTime_lpField_comp hn)

/-- Computing `fullDigestInput` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_fullDigestInput {γ : Type} {encIn : γ ↪ List Bool}
    {d pv e nonce root : γ → List Bool}
    (hd : ComputableInPolyTime d encIn encBits)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hn : ComputableInPolyTime nonce encIn encBits)
    (hr : ComputableInPolyTime root encIn encBits) :
    ComputableInPolyTime
      (fun a => fullDigestInput (d a) (pv a) (e a) (nonce a) (root a)) encIn encBits := by
  have h : (fun a => fullDigestInput (d a) (pv a) (e a) (nonce a) (root a)) =
      fun a => lpField domainSbppV1 ++ lpField (d a) ++ lpField (pv a) ++
        lpField (e a) ++ lpField (nonce a) ++ lpField (root a) := by
    funext a; exact lpEncode_six _ _ _ _ _ _
  rw [h]
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend (.const _) (computableInPolyTime_lpField_comp hd))
          (computableInPolyTime_lpField_comp hpv))
        (computableInPolyTime_lpField_comp he))
      (computableInPolyTime_lpField_comp hn))
    (computableInPolyTime_lpField_comp hr)

/-- Computing `receiptPayload` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_receiptPayload {γ : Type} {encIn : γ ↪ List Bool}
    {sid nonce root mode pv e : γ → List Bool} {expiry : γ → ℕ}
    (hsid : ComputableInPolyTime sid encIn encBits)
    (hn : ComputableInPolyTime nonce encIn encBits)
    (hexp : ComputableInPolyTime expiry encIn encNat)
    (hr : ComputableInPolyTime root encIn encBits)
    (hm : ComputableInPolyTime mode encIn encBits)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits) :
    ComputableInPolyTime
      (fun a => receiptPayload (sid a) (nonce a) (expiry a) (root a) (mode a) (pv a) (e a))
      encIn encBits := by
  have h : (fun a => receiptPayload (sid a) (nonce a) (expiry a) (root a) (mode a) (pv a) (e a)) =
      fun a => lpField domainSbppReceipt ++ lpField (sid a) ++ lpField (nonce a) ++
        lpField (encNat (expiry a)) ++ lpField (root a) ++ lpField (mode a) ++
        lpField (pv a) ++ lpField (e a) := by
    funext a; exact lpEncode_eight _ _ _ _ _ _ _ _
  rw [h]
  have hexpBits : ComputableInPolyTime (fun a => encNat (expiry a)) encIn encBits :=
    hexp.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend
            (ComputableInPolyTime.bitsAppend
              (ComputableInPolyTime.bitsAppend (.const _) (computableInPolyTime_lpField_comp hsid))
              (computableInPolyTime_lpField_comp hn))
            (computableInPolyTime_lpField_comp hexpBits))
          (computableInPolyTime_lpField_comp hr))
        (computableInPolyTime_lpField_comp hm))
      (computableInPolyTime_lpField_comp hpv))
    (computableInPolyTime_lpField_comp he)

/-- Computing `coreDigest H` is polynomial-time whenever `H` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_coreDigest {γ : Type} {encIn : γ ↪ List Bool}
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k d pv e nonce : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encBits)
    (hd : ComputableInPolyTime d encIn encBits)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hn : ComputableInPolyTime nonce encIn encBits) :
    ComputableInPolyTime (fun a => coreDigest H (k a) (d a) (pv a) (e a) (nonce a))
      encIn encBits :=
  hH.comp (hk.prod (computableInPolyTime_coreDigestInput hd hpv he hn))

/-- Computing `fullDigest H` is polynomial-time whenever `H` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_fullDigest {γ : Type} {encIn : γ ↪ List Bool}
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k d pv e nonce root : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encBits)
    (hd : ComputableInPolyTime d encIn encBits)
    (hpv : ComputableInPolyTime pv encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hn : ComputableInPolyTime nonce encIn encBits)
    (hr : ComputableInPolyTime root encIn encBits) :
    ComputableInPolyTime (fun a => fullDigest H (k a) (d a) (pv a) (e a) (nonce a) (root a))
      encIn encBits :=
  hH.comp (hk.prod (computableInPolyTime_fullDigestInput hd hpv he hn hr))

end Papers.arxiv_2604_03902
