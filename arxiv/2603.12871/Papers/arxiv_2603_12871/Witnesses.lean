module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871v1,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12871.Defs
public import Papers.arxiv_2603_12871.HIBEReduction
public import Papers.arxiv_2603_12871.RMLHybrid
public import Papers.arxiv_2603_12871.Ratchet
public import Papers.arxiv_2603_12871.TimeSync
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2603_12871.EpochTree
import Papers.arxiv_2603_12871.FSAnon
import Papers.arxiv_2603_12871.RMLPrivacy
import Papers.arxiv_2603_12871.SemanticSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses

This module provides unconditional, non-degenerate, intended-domain witnesses inhabiting all
custom algebraic, cryptographic, and distributed-protocol structures and headline theorem
hypotheses of `Papers.arxiv_2603_12871` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2603_12871.zmod3BilinearPairing`: order-3 cyclic `BilinearGroupPairing` on
  `Multiplicative (ZMod 3)` with non-degenerate pairing `e(g, g) = g ≠ 1`.
* `Papers.arxiv_2603_12871.otpSymCipher`: `(n + 1)`-bit one-time-pad `SymCipher` built on
  `CslibFrontier`'s `otpKeyWordEncrypt`/`otpKeyWordDecrypt`, unconditionally satisfying
  `SymCipher.IsPPT`, `SymCipher.Correct`, and `SymCipher.IsOneTimeINDCPA`.
* `Papers.arxiv_2603_12871.correctHIBEWitness`: non-degenerate `(n + 1)`-bit HIBE satisfying
  `HIBE.Correct`, `HIBE.DelegationInvariant`, and `HIBE.IsPPT`, exercising `fosamKePKE_correct`
  across all 7 epochs of Figure 1 (`D = 2`).
* `Papers.arxiv_2603_12871.prHIDWitnessHIBE`: non-degenerate `(n + 1)`-bit HIBE unconditionally
  and jointly satisfying `HIBE.IsPPT`, `HIBE.DelegationInvariant`, `HasProductSampleKC`,
  `HIBE.IsPRHIDCPA`, and `HIBE.IsINDHIDCPA`, jointly inhabiting `theorem_1_fosam_isFSAnon`,
  `theorem_fosam_isFSAnonAt`, `fosamKePKE_isFSCPA`, `advantage_fosamFloodProto_le_sum_prHIDCPA`,
  and `fosamFloodProto_satisfies_rml`.
* `Papers.arxiv_2603_12871.threeMajorityVote_witness_three_neighbors`: concrete 3-neighbor
  two-opinion MANET clock vote confirming `p = 2/3` amplifies strictly to `20/27`.
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Non-Degenerate Cyclic `BilinearGroupPairing` Witness -/

/-- Non-degenerate bilinear pairing on the order-3 cyclic group `Multiplicative (ZMod 3)`:
`e(g^a, g^b) = g^(a * b)` with generator `g = ofAdd 1 ≠ 1` and `e(g, g) = g ≠ 1`. -/
def zmod3BilinearPairing :
    BilinearGroupPairing (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))
      (Multiplicative (ZMod 3)) where
  g₁ := Multiplicative.ofAdd (1 : ZMod 3)
  g₂ := Multiplicative.ofAdd (1 : ZMod 3)
  gₜ := Multiplicative.ofAdd (1 : ZMod 3)
  gen₁ := by
    rw [Subgroup.eq_top_iff']
    intro x
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod 3)) = x
    simp
  gen₂ := by
    rw [Subgroup.eq_top_iff']
    intro x
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod 3)) = x
    simp
  genₜ := by
    rw [Subgroup.eq_top_iff']
    intro x
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod 3)) = x
    simp
  pair x y := Multiplicative.ofAdd (Multiplicative.toAdd x * Multiplicative.toAdd y)
  bilinear u v a b := by
    change Multiplicative.ofAdd ((a • Multiplicative.toAdd u) * (b • Multiplicative.toAdd v)) =
      Multiplicative.ofAdd ((a * b) • (Multiplicative.toAdd u * Multiplicative.toAdd v))
    simp only [zsmul_eq_mul]
    congr 1
    push_cast
    ring
  nondegenerate := by
    change Multiplicative.ofAdd ((1 : ZMod 3) * 1) ≠ Multiplicative.ofAdd (0 : ZMod 3)
    decide

/-- Non-degeneracy of `zmod3BilinearPairing`: nontrivial group of cardinality `3` with
`e(g₁, g₂) ≠ 1`. -/
theorem zmod3BilinearPairing_nondegenerate :
    Fintype.card (Multiplicative (ZMod 3)) = 3 ∧
      zmod3BilinearPairing.pair zmod3BilinearPairing.g₁ zmod3BilinearPairing.g₂ ≠ 1 := by
  refine ⟨by decide, zmod3BilinearPairing.nondegenerate⟩

/-! ### 2. Non-Degenerate `(n + 1)`-Bit One-Time-Pad `SymCipher` Witness -/

/-- `(n + 1)`-bit one-time-pad symmetric cipher built directly on `CslibFrontier`'s
`otpKeyWordEncrypt` and `otpKeyWordDecrypt` (`kdf` = identity). -/
def otpSymCipher : SymCipher where
  kdf _ k := k
  encrypt n k m := otpKeyWordEncrypt (fun r => r + 1) n k m
  decrypt n k ct := some (otpKeyWordDecrypt (fun r => r + 1) n k ct)

private theorem computableInPolyTime_succUnary :
    ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
  ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_succXorDecrypt :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => otpKeyWordDecrypt (fun r => r + 1) p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits :=
  computableInPolyTime_otpKeyWordDecrypt computableInPolyTime_succUnary

/-- `otpSymCipher` is uniform strict PPT. -/
theorem otpSymCipher_isPPT : otpSymCipher.IsPPT where
  kdf := by
    change ComputableInPolyTime (fun p : ℕ × List Bool => p.2) (encPair encUnary encBits) encBits
    polytime
  encrypt := isPPTOn_otpKeyWordEncrypt computableInPolyTime_succUnary
  decrypt := by
    have hsome : ComputableInPolyTime (Option.some : List Bool → Option (List Bool))
        encBits (encOption encBits) := by polytime
    exact hsome.comp computableInPolyTime_succXorDecrypt

/-- `otpSymCipher` satisfies exact decryption correctness on all `(n + 1)`-bit messages. -/
theorem otpSymCipher_correct :
    otpSymCipher.Correct (fun n m => m.length = n + 1) := by
  rw [SymCipher.correct_iff]
  intro n k m hm c hc
  simp only [otpSymCipher, otpKeyWordEncrypt, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hc
  subst hc
  simp only [otpSymCipher, otpKeyWordDecrypt_otpKeyWordEncrypt (fun r => r + 1) n k hm]

/-- `otpSymCipher` is unconditionally one-time IND-CPA secure under uniform `(n + 1)`-bit keys
for every message-validity predicate `validMsg`. -/
theorem otpSymCipher_isOneTimeINDCPA (validMsg : ℕ → List Bool → List Bool → Bool) :
    otpSymCipher.IsOneTimeINDCPA (fun n => BitString.sampleList (n + 1)) validMsg := by
  rw [SymCipher.isOneTimeINDCPA_iff]
  intro A _
  have hEq : ∀ n,
      ProbComp.eval (otpSymCipher.oneTimeGame (fun r => BitString.sampleList (r + 1))
        validMsg A false n) =
      ProbComp.eval (otpSymCipher.oneTimeGame (fun r => BitString.sampleList (r + 1))
        validMsg A true n) := by
    intro n
    simp only [SymCipher.eval_oneTimeGame, otpSymCipher, otpKeyWordEncrypt, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext choice
    split_ifs
    · have hpad (msg : List Bool) :
          ((BitString.uniformList (n + 1)).bind fun k =>
            ProbComp.eval (A.guess n choice.2 (BitString.listXor (n + 1) [k, msg]))) =
          (BitString.uniformList (n + 1)).bind fun ct =>
            ProbComp.eval (A.guess n choice.2 ct) := by
        have h := congrArg
          (fun law : PMF (List Bool) => law.bind (fun ct => ProbComp.eval (A.guess n choice.2 ct)))
          (BitString.uniformList_map_listXor (n + 1) msg)
        simpa only [PMF.bind_map, Function.comp_def] using h
      exact (hpad choice.1.1).trans (hpad choice.1.2).symm
    · rfl
  have hzero : (fun n => Game.advantage
      (ProbComp.eval (otpSymCipher.oneTimeGame (fun r => BitString.sampleList (r + 1))
        validMsg A false n))
      (ProbComp.eval (otpSymCipher.oneTimeGame (fun r => BitString.sampleList (r + 1))
        validMsg A true n))) = fun _ => 0 := by
    funext n
    rw [hEq n, Game.advantage_self]
  rw [hzero]
  exact negligible_zero

/-! ### 3. Non-Degenerate Correct & Delegation-Invariant Depth-2 HIBE Witness -/

/-- Non-degenerate `(n + 1)`-bit HIBE witness satisfying `HIBE.Correct`,
`HIBE.DelegationInvariant`, and `HIBE.IsPPT`: keys are uniform `(n + 1)`-bit strings and
encapsulation masks a fresh `(n + 1)`-bit session key `K` with `pk ⊕ id`. -/
noncomputable def correctHIBEWitness : HIBE where
  keyGen n := do
    let s ← BitString.sampleList (n + 1)
    return (s, s)
  skGen _ msk _ := pure (msk, msk)
  del _ usk _ _ _ := pure (usk, usk)
  enc n pk id := do
    let k ← BitString.sampleList (n + 1)
    let mask := encPair encBits encBits (pk, id)
    return (k, otpKeyWordDecrypt (fun r => r + 1) n mask k)
  dec n usk id ct :=
    let mask := encPair encBits encBits (usk, id)
    some (otpKeyWordDecrypt (fun r => r + 1) n mask ct)
  sampleKC n := do
    let k ← BitString.sampleList (n + 1)
    let c ← BitString.sampleList (n + 1)
    return (k, c)

/-- `correctHIBEWitness` satisfies decapsulation correctness for every tree depth. -/
theorem correctHIBEWitness_correct (depth : ℕ → ℕ) :
    correctHIBEWitness.Correct depth := by
  rw [HIBE.correct_iff]
  intro n pk msk hkg id _ usk udk hsk k ct henc
  simp only [correctHIBEWitness, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkg hsk henc
  obtain ⟨s, _, rfl, rfl⟩ := hkg
  rcases hsk with ⟨rfl, rfl⟩
  obtain ⟨k', hk', rfl, rfl⟩ := henc
  have hkLen : k.length = n + 1 := BitString.length_of_mem_support_uniformList hk'
  simp only [correctHIBEWitness, otpKeyWordDecrypt,
    BitString.listXor_pair_self_left_of_length (encPair encBits encBits (udk, id)) hkLen]

/-- `correctHIBEWitness` satisfies `HIBE.DelegationInvariant` for every tree depth. -/
theorem correctHIBEWitness_delegationInvariant (depth : ℕ → ℕ) :
    correctHIBEWitness.DelegationInvariant depth := by
  rw [HIBE.delegationInvariant_iff]
  intro n pk msk hkg id _ usk udk hsk c
  simp only [correctHIBEWitness, ProbComp.eval_pure, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hsk
  rcases hsk with ⟨rfl, rfl⟩
  rfl

private theorem isPPT_correctHIBE_enc :
    IsPPTOn (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits)
      (fun ⟨n, pk, id⟩ => correctHIBEWitness.enc n pk id) := by
  let eIn := encPair encUnary (encPair encBits encBits)
  have hn0 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) eIn encUnary := by
    polytime
  have hlen : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.1 + 1) eIn encUnary :=
    computableInPolyTime_succUnary.comp hn0
  have hs : IsPPTOn eIn encBits (fun p => BitString.sampleList (p.1 + 1)) :=
    hlen.sampleList
  let eMid := encPair eIn encBits
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool =>
        (q.2, otpKeyWordDecrypt (fun r => r + 1) q.1.1
          (encPair encBits encBits (q.1.2.1, q.1.2.2)) q.2))
      eMid (encPair encBits encBits) := by
    have hpair : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × List Bool => (q.1.2.1, q.1.2.2))
        eMid (encPair encBits encBits) := by polytime
    have hmask : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × List Bool =>
          encPair encBits encBits (q.1.2.1, q.1.2.2)) eMid encBits :=
      hpair.encoding_comp
    have hn : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × List Bool => q.1.1) eMid encUnary := by polytime
    have hk : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × List Bool => q.2) eMid encBits := by polytime
    have harg := hn.prod (hmask.prod hk)
    have hct : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × List Bool =>
          otpKeyWordDecrypt (fun r => r + 1) q.1.1
            (encPair encBits encBits (q.1.2.1, q.1.2.2)) q.2)
        eMid encBits :=
      ComputableInPolyTime.comp'
        (g := fun q : (ℕ × List Bool × List Bool) × List Bool =>
          (q.1.1, encPair encBits encBits (q.1.2.1, q.1.2.2), q.2))
        computableInPolyTime_succXorDecrypt harg
    exact hk.prod hct
  exact (hs.keep_input.map hpost).congr fun ⟨n, pk, id⟩ => by
    simp only [correctHIBEWitness, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem isPPT_correctHIBE_dec :
    ComputableInPolyTime (fun ⟨n, usk, id, ct⟩ => correctHIBEWitness.dec n usk id ct)
      (encPair encUnary (encPair encBits (encPair encBits encBits))) (encOption encBits) := by
  let eIn := encPair encUnary (encPair encBits (encPair encBits encBits))
  have hpair : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => (p.2.1, p.2.2.1))
      eIn (encPair encBits encBits) := by polytime
  have hmask : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool =>
        encPair encBits encBits (p.2.1, p.2.2.1)) eIn encBits :=
    hpair.encoding_comp
  have hn : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => p.1) eIn encUnary := by polytime
  have hct : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => p.2.2.2) eIn encBits := by polytime
  have harg := hn.prod (hmask.prod hct)
  have hrec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool =>
        otpKeyWordDecrypt (fun r => r + 1) p.1
          (encPair encBits encBits (p.2.1, p.2.2.1)) p.2.2.2) eIn encBits :=
    ComputableInPolyTime.comp'
      (g := fun p : ℕ × List Bool × List Bool × List Bool =>
        (p.1, encPair encBits encBits (p.2.1, p.2.2.1), p.2.2.2))
      computableInPolyTime_succXorDecrypt harg
  have hsome : ComputableInPolyTime (Option.some : List Bool → Option (List Bool))
      encBits (encOption encBits) := by polytime
  have hfn : (fun p : ℕ × List Bool × List Bool × List Bool =>
        some (otpKeyWordDecrypt (fun r => r + 1) p.1
          (encPair encBits encBits (p.2.1, p.2.2.1)) p.2.2.2)) =
      (fun ⟨n, usk, id, ct⟩ => correctHIBEWitness.dec n usk id ct) := by
    funext ⟨n, usk, id, ct⟩
    rfl
  rw [← hfn]
  exact ComputableInPolyTime.comp'
    (g := fun p : ℕ × List Bool × List Bool × List Bool =>
      otpKeyWordDecrypt (fun r => r + 1) p.1
        (encPair encBits encBits (p.2.1, p.2.2.1)) p.2.2.2)
    hsome hrec

/-- `correctHIBEWitness` is uniform strict PPT. -/
theorem correctHIBEWitness_isPPT : correctHIBEWitness.IsPPT where
  keyGen := by
    have hs : IsPPTOn encUnary encBits (fun n => BitString.sampleList (n + 1)) :=
      computableInPolyTime_succUnary.sampleList
    have hdup : ComputableInPolyTime (fun s : List Bool => (s, s)) encBits
        (encPair encBits encBits) := by polytime
    exact (hs.map hdup).congr fun n => by
      simp only [correctHIBEWitness, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, Function.comp_def]
  skGen := by
    have hf : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (p.2.1, p.2.1))
        (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits) := by polytime
    exact hf.isPPTOn
  del := by
    have hf : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool × List Bool => (p.2.1, p.2.1))
        (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits))))
        (encPair encBits encBits) := by polytime
    exact hf.isPPTOn
  enc := isPPT_correctHIBE_enc
  dec := isPPT_correctHIBE_dec
  sampleKC := by
    have hs : IsPPTOn encUnary encBits (fun n => BitString.sampleList (n + 1)) :=
      computableInPolyTime_succUnary.sampleList
    have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encPair encUnary encBits) encUnary := by polytime
    have hs2 : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => BitString.sampleList (p.1 + 1)) :=
      hs.preprocess hfst
    exact (hs.bind_with (second := fun n k => (k, ·) <$> BitString.sampleList (n + 1))
      (hs2.map_with (f := fun p c => (p.2, c)) (by polytime))).congr fun n => by
        simp only [correctHIBEWitness, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
          PMF.map, Function.comp_def]

/-- **Joint Correctness Witness across Figure 1 (`D = 2`, 7 epochs `0..6`)**:
`fosamKePKE correctHIBEWitness otpSymCipher (fun _ => 2)` satisfies `KePKE.Correct` across all
`totalEpochs 2 = 7` epochs on all `(n + 1)`-bit messages. -/
theorem fosamKePKE_correct_witness :
    (fosamKePKE correctHIBEWitness otpSymCipher (fun _ => 2)).Correct
      (fun _ => totalEpochs 2) (fun n m => m.length = n + 1) :=
  fosamKePKE_correct (correctHIBEWitness_correct (fun _ => 2))
    (correctHIBEWitness_delegationInvariant (fun _ => 2))
    otpSymCipher_correct

/-! ### 4. Joint Non-Degenerate Witness for All Security Theorems -/

/-- Non-degenerate `(n + 1)`-bit HIBE witness unconditionally satisfying `HIBE.IsPPT`,
`HIBE.DelegationInvariant`, `HasProductSampleKC`, `HIBE.IsPRHIDCPA`, and `HIBE.IsINDHIDCPA`:
every key and ciphertext coordinate is drawn uniformly from `{0, 1}^{n+1}`. -/
noncomputable def prHIDWitnessHIBE : HIBE where
  keyGen n := do
    let pk ← BitString.sampleList (n + 1)
    let msk ← BitString.sampleList (n + 1)
    return (pk, msk)
  skGen n _ _ := do
    let usk ← BitString.sampleList (n + 1)
    let udk ← BitString.sampleList (n + 1)
    return (usk, udk)
  del n _ _ _ _ := do
    let usk ← BitString.sampleList (n + 1)
    let udk ← BitString.sampleList (n + 1)
    return (usk, udk)
  enc n _ _ := do
    let k ← BitString.sampleList (n + 1)
    let c ← BitString.sampleList (n + 1)
    return (k, c)
  dec _ _ _ _ := none
  sampleKC n := do
    let k ← BitString.sampleList (n + 1)
    let c ← BitString.sampleList (n + 1)
    return (k, c)

private theorem isPPTOn_uniformPair {α : Type} {enc : α ↪ List Bool}
    {fn : α → ℕ} (hfn : ComputableInPolyTime fn enc encUnary) :
    IsPPTOn enc (encPair encBits encBits)
      (fun a => do
        let x ← BitString.sampleList (fn a + 1)
        let y ← BitString.sampleList (fn a + 1)
        return (x, y)) := by
  have h1 : ComputableInPolyTime (fun a => fn a + 1) enc encUnary :=
    ComputableInPolyTime.unary_add' hfn (ComputableInPolyTime.const 1)
  have hs1 : IsPPTOn enc encBits (fun a => BitString.sampleList (fn a + 1)) := h1.sampleList
  have hfst : ComputableInPolyTime (fun p : α × List Bool => p.1) (encPair enc encBits) enc := by
    polytime
  have hs2 : IsPPTOn (encPair enc encBits) encBits
      (fun p : α × List Bool => BitString.sampleList (fn p.1 + 1)) :=
    hs1.preprocess hfst
  have hmap : IsPPTOn (encPair enc encBits) (encPair encBits encBits)
      (fun p : α × List Bool => (p.2, ·) <$> BitString.sampleList (fn p.1 + 1)) :=
    hs2.map_with (f := fun p y => (p.2, y)) (by polytime)
  exact (hs1.bind_with (second := fun a x => (x, ·) <$> BitString.sampleList (fn a + 1))
    hmap).congr fun a => by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.map,
        Function.comp_def]

/-- `prHIDWitnessHIBE` is uniform strict PPT. -/
theorem prHIDWitnessHIBE_isPPT : prHIDWitnessHIBE.IsPPT where
  keyGen := isPPTOn_uniformPair ComputableInPolyTime.id'
  skGen := isPPTOn_uniformPair (by polytime)
  del := isPPTOn_uniformPair (by polytime)
  enc := isPPTOn_uniformPair (by polytime)
  dec := ComputableInPolyTime.const none
  sampleKC := isPPTOn_uniformPair ComputableInPolyTime.id'

/-- `prHIDWitnessHIBE` satisfies `HIBE.DelegationInvariant` for every depth schedule `depth`. -/
theorem prHIDWitnessHIBE_delegationInvariant (depth : ℕ → ℕ) :
    prHIDWitnessHIBE.DelegationInvariant depth := by
  rw [HIBE.delegationInvariant_iff]
  intro _ _ _ _ _ _ _ _ _ _
  rfl

/-- `prHIDWitnessHIBE.sampleKC` is the product of two independent uniform `(n + 1)`-bit
samplers. -/
theorem prHIDWitnessHIBE_hasProductSampleKC :
    HasProductSampleKC prHIDWitnessHIBE
      (fun n => BitString.sampleList (n + 1))
      (fun n => BitString.sampleList (n + 1)) := by
  rw [hasProductSampleKC_iff]
  intro n
  simp only [prHIDWitnessHIBE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]

/-- `prHIDWitnessHIBE` unconditionally satisfies `HIBE.IsPRHIDCPA` (advantage identically `0`). -/
theorem prHIDWitnessHIBE_isPRHIDCPA : prHIDWitnessHIBE.IsPRHIDCPA := by
  rw [HIBE.isPRHIDCPA_iff]
  intro A _
  have hEq : ∀ n,
      ProbComp.eval (prHIDCPAGame prHIDWitnessHIBE A false n) =
      ProbComp.eval (prHIDCPAGame prHIDWitnessHIBE A true n) := by
    intro n
    rw [eval_prHIDCPAGame, eval_prHIDCPAGame]
    congr 1; funext keys; congr 1; congr 1
    funext req st
    rcases req with ⟨op, req⟩
    cases op with
    | uskGen => simp only [prHIDOracle_uskGen]
    | enc =>
      rcases st with ⟨qs, cid⟩
      cases cid with
      | none =>
        simp only [prHIDOracle_enc_none, Bool.false_eq_true, ↓reduceIte, prHIDWitnessHIBE]
      | some prev =>
        simp only [prHIDOracle_enc_some]
  have hzero : (fun n => Game.advantage
      (ProbComp.eval (prHIDCPAGame prHIDWitnessHIBE A false n))
      (ProbComp.eval (prHIDCPAGame prHIDWitnessHIBE A true n))) = fun _ => 0 := by
    funext n
    rw [hEq n, Game.advantage_self]
  rw [hzero]
  exact negligible_zero

/-- **Joint Security Witness for Theorem 1 (`FS-ANON`), Multi-Epoch `FS-ANON`, and Section 6.1
(`fs-CPA`)**: unconditionally instantiates every hypothesis of `theorem_1_fosam_isFSAnon`,
`theorem_fosam_isFSAnonAt`, `isPRHIDCPA_imp_isINDHIDCPA`, and `fosamKePKE_isFSCPA` on the
non-degenerate `(n + 1)`-bit pair `(prHIDWitnessHIBE, otpSymCipher)` at depth `D = 2`. -/
theorem fosam_security_joint_witness :
    prHIDWitnessHIBE.IsINDHIDCPA ∧
    (fosamKePKE prHIDWitnessHIBE otpSymCipher (fun _ => 2)).IsFSAnon ∧
    (fosamKePKE prHIDWitnessHIBE otpSymCipher (fun _ => 2)).IsFSAnonAt 1 4 ∧
    (fosamKePKE prHIDWitnessHIBE otpSymCipher (fun _ => 2)).IsFSCPA
      (fun _ => totalEpochs 2) (fun _ m₀ m₁ => m₀.length == m₁.length) := by
  have hIND := isPRHIDCPA_imp_isINDHIDCPA prHIDWitnessHIBE_isPPT
    prHIDWitnessHIBE_hasProductSampleKC prHIDWitnessHIBE_isPRHIDCPA
  have hAnon := theorem_1_fosam_isFSAnon (depth := fun _ => 2)
    prHIDWitnessHIBE_isPRHIDCPA (prHIDWitnessHIBE_delegationInvariant (fun _ => 2))
    prHIDWitnessHIBE_isPPT otpSymCipher_isPPT (fun _ => by omega)
  have hAnonAt := theorem_fosam_isFSAnonAt (depth := fun _ => 2) (tChal := 1) (tBreak := 4)
    (ComputableInPolyTime.const 2) prHIDWitnessHIBE_isPRHIDCPA
    (prHIDWitnessHIBE_delegationInvariant (fun _ => 2))
    prHIDWitnessHIBE_isPPT otpSymCipher_isPPT (by omega) (fun _ => by decide)
  have hFSCPA := fosamKePKE_isFSCPA (fun _ => 2) (ComputableInPolyTime.const 2)
    computableInPolyTime_eqLength prHIDWitnessHIBE_isPPT prHIDWitnessHIBE_hasProductSampleKC
    (prHIDWitnessHIBE_delegationInvariant (fun _ => 2))
    prHIDWitnessHIBE_isPRHIDCPA otpSymCipher_isPPT
    (otpSymCipher_isOneTimeINDCPA (fun _ m₀ m₁ => m₀.length == m₁.length))
  exact ⟨hIND, hAnon, hAnonAt, hFSCPA⟩

/-- **Joint `RM\bar{L}` Privacy Witness**: unconditionally instantiates every hypothesis of
`fosamFloodProto_satisfies_rml` on `(prHIDWitnessHIBE, otpSymCipher)` at depth `D = 2`, challenge
epoch `1`, break-in epoch `2`, `U = 2` users, and scenario bound `q = 2`. -/
theorem fosam_rml_satisfies_witness :
    SatisfiesPrivacyNotion encScenario encFloodObservation
      (fun _ => rmlValidAt 2 1 2) (fosamFloodProto prHIDWitnessHIBE otpSymCipher 2 1 2 2) :=
  fosamFloodProto_satisfies_rml prHIDWitnessHIBE_isPRHIDCPA
    (prHIDWitnessHIBE_delegationInvariant (fun _ => 2))
    prHIDWitnessHIBE_isPPT otpSymCipher_isPPT (by omega) (by decide)

/-- Concrete non-degenerate `rmlValidAt`-valid scenario pair (`r₀ ≠ r₁`) swapping recipients `0`
and `1` across two messages at epoch `1` (with break-in at epoch `2 < 7 = totalEpochs 2`),
demonstrating non-vacuity of `rmlValid`, `rmlValidAt`, and
`advantage_fosamFloodProto_le_sum_prHIDCPA`. -/
theorem fosam_rml_scenario_witness :
    let r₀ : Scenario :=
      [{ sender := 10, recipient := 0, epoch := 1, payload := [true, false] },
       { sender := 11, recipient := 1, epoch := 1, payload := [false, true] }]
    let r₁ : Scenario :=
      [{ sender := 10, recipient := 1, epoch := 1, payload := [true, false] },
       { sender := 11, recipient := 0, epoch := 1, payload := [false, true] }]
    r₀ ≠ r₁ ∧ rmlValid r₀ r₁ = true ∧ rmlValidAt 2 1 2 r₀ r₁ = true := by
  intro r₀ r₁
  have hrml : rmlValid r₀ r₁ = true := by
    rw [rmlValid_eq_true_iff]
    refine ⟨by simp [r₀], by simp [r₁], by simp [r₀, r₁], ?_, ?_⟩
    · intro p hp
      simp only [r₀, r₁, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    · intro u hu
      simp only [r₀, r₁, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp [r₀, r₁]
  refine ⟨?_, hrml, ?_⟩
  · intro heq
    have hhead := congrArg (fun l => l.head?.map (·.recipient)) heq
    simp [r₀, r₁] at hhead
  · rw [rmlValidAt_eq_true_iff]
    refine ⟨hrml, by simp [r₀], ?_, ?_⟩
    · intro m hm
      simp only [r₀, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ⟨by decide, rfl⟩
    · intro m hm
      simp only [r₁, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ⟨by decide, rfl⟩

/-! ### 5. Concrete Non-Degenerate Three-Majority-Vote Witness (Algorithm 1) -/

/-- Concrete 3-neighbor MANET clock vote (`N_u = {0, 1, 2}`, majority `S = {0, 1}` at clock `10`,
outlier `2` at clock `20`, tolerance `ε = 1`): confirms exact adoption probability `20 / 27` and
strict amplification `2 / 3 < 20 / 27`. -/
theorem threeMajorityVote_witness_three_neighbors :
    (threeMajorityVote (Finset.univ : Finset (Fin 3)) ⟨0, Finset.mem_univ 0⟩
      (fun i : Fin 3 => if i.val < 2 then (10 : ℝ) else 20) 1 (10, ∅)).toReal = 20 / 27 ∧
      (2 : ℝ) / 3 <
        (threeMajorityVote (Finset.univ : Finset (Fin 3)) ⟨0, Finset.mem_univ 0⟩
          (fun i : Fin 3 => if i.val < 2 then (10 : ℝ) else 20) 1 (10, ∅)).toReal := by
  let N_u : Finset (Fin 3) := Finset.univ
  let hN : N_u.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let t : Fin 3 → ℝ := fun i => if i.val < 2 then 10 else 20
  change (threeMajorityVote N_u hN t 1 (10, ∅)).toReal = 20 / 27 ∧
    (2 : ℝ) / 3 < (threeMajorityVote N_u hN t 1 (10, ∅)).toReal
  let S : Finset (Fin 3) := {0, 1}
  have hprob := threeMajorityVote_twoOpinion_prob N_u S hN (Finset.subset_univ S) t 1 10 20
    (by norm_num) (by norm_num)
    (fun x hx => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [t])
    (fun x hx => by
      simp only [N_u, S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hx
      fin_cases x
      · exact absurd rfl hx.1
      · exact absurd rfl hx.2
      · simp [t])
  have hScard : S.card = 2 := by decide
  have hNcard : N_u.card = 3 := by decide
  rw [hScard, hNcard] at hprob
  norm_num at hprob
  exact ⟨hprob, by linarith⟩

end Papers.arxiv_2603_12871
