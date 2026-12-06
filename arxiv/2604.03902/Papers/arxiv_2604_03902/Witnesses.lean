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

public import Papers.arxiv_2604_03902.CoreSecurity
public import Papers.arxiv_2604_03902.SAPFoundations
public import Papers.arxiv_2604_03902.SAPSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Non-Vacuity Witnesses and Drop-One Sharpness Counterexamples

This module establishes joint non-vacuity of every custom protocol structure and hypothesis bundle
introduced in `Papers.arxiv_2604_03902` on concrete, non-degenerate intended-domain objects, and
proves sharp drop-one counterexamples certifying that each security assumption is necessary:

* **Concrete Euclidean proximity relation (`geoProximityRelation`)**: models the paper's squared
  distance proximity check `(x - tx)^2 + (y - ty)^2 ≤ r^2` (Section 4.4 / Section 6) in polynomial
  time over decoded coordinates, with concrete accepting and rejecting geographic points.
* **Concrete non-degenerate protocol witnesses**:
  - `digestCommittingNIZK`: a concrete `NIZKScheme` over `geoProximityRelation` satisfying
    completeness, unconditional language `Soundness`, and unconditional `DigestBinding`.
  - `toyGridSearch`: a multi-drop `SearchProtocol` returning distinct candidate subsets.
  - `end_to_end_sbpp_honest_witness`: concrete multi-drop execution passing `verifyCore`,
    `verifyFull`, and `verifyAudit` with `sbppMerkleScheme`, rejecting consumed replay, and
    producing `AuditDiagnosis.ok`.
  - `proofExternalScheme_nonvacuous_witness`: concrete multi-session, multi-drop inhabitant
    witnessing joint non-vacuity of `SAPFoundations`.
* **Drop-one sharpness counterexamples**:
  - `exists_sound_nizk_not_digestBinding`: a concrete `NIZKScheme` over `geoProximityRelation`
    satisfying unconditional language `Soundness` (`Adv^Sound = 0`) that violates `DigestBinding`
    with probability `1` and breaks `coreSessionBindingGame` (Theorem 1) with probability `1`
    for **every** polynomial-time hash function `H` — proving that bare language soundness does
    not imply that `π*` fixes `pub*[7]` (documented in `README.md` `## Formalization Notes`).
  - `exists_non_cr_hash_breaks_crossSession`: a constant length-preserving hash breaking
    `crossSessionIsolationGame` (Theorem 2) with probability `1`.
  - `exists_trivial_sig_breaks_win3`: an unauthenticated signature scheme breaking `sapWin3Game`
    (Theorem 7) and `sapGame` (Theorem 4) with probability `1` via a zero-query oracle-PPT
    adversary.

## Main definitions

* `Papers.arxiv_2604_03902.geoProximityRelation`, `digestCommittingNIZK`, `digestIgnoringNIZK`,
  `toyGridSearch`, `constOneHash`, `trivialWordSignature`: concrete intended-domain inhabitants.

## Main results

* `Papers.arxiv_2604_03902.digestCommittingNIZK_sound`,
  `digestCommittingNIZK_digestBinding`: unconditional soundness and digest-binding witness.
* `Papers.arxiv_2604_03902.exists_sound_nizk_not_digestBinding`: sharp separation between bare
  language soundness and public-input digest binding (`pub[7]`), breaking `coreSessionBindingGame`
  with probability `1`.
* `Papers.arxiv_2604_03902.exists_non_cr_hash_breaks_crossSession`: sharpness of collision
  resistance for Theorem 2.
* `Papers.arxiv_2604_03902.exists_trivial_sig_breaks_win3`: sharpness of EUF-CMA receipt
  signatures for Theorems 4 and 7.
-/

public section

namespace Papers.arxiv_2604_03902

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Helper PMF Lemmas -/

private theorem bind_pure_const_eq {α : Type} (p : PMF α) (c : Bool) (f : α → Bool)
    (hf : ∀ a ∈ p.support, f a = c) :
    (p.bind fun a => PMF.pure (f a)) = PMF.pure c := by
  calc
    (p.bind fun a => PMF.pure (f a)) = p.bind fun _ => PMF.pure c := by
      apply Probability.PMF.bind_congr_on_support
      intro a ha; simp only [hf a ha]
    _ = PMF.pure c := by
      ext b
      rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private theorem succProbability_pure_true : Game.succProbability (PMF.pure true) = 1 := by
  simp [Game.succProbability]

private theorem succProbability_pure_false : Game.succProbability (PMF.pure false) = 0 := by
  simp [Game.succProbability]

/-! ### Concrete Geographic Proximity Relation (`(x - tx)^2 + (y - ty)^2 ≤ r^2`) -/

/-- Total polynomial-time decoder for geographic target parameters `(tx, (ty, r))`. -/
def decGeoParams : Decoder (encPair encNat (encPair encNat encNat)) :=
  Decoder.pair .nat (Decoder.pair .nat .nat)

/-- Total polynomial-time decoder for prover coordinate witnesses `(x, y)`. -/
def decGeoWitness : Decoder (encPair encNat encNat) :=
  Decoder.pair .nat .nat

/-- Squared integer difference `|a - b|^2` on natural coordinates. -/
def sqDiff (a b : ℕ) : ℕ :=
  let d := if a ≤ b then b - a else a - b
  d * d

/-- Concrete Euclidean proximity relation (Section 4.4 / Section 6): checks whether witness
coordinates `(x, y)` lie within radius `r` of target `(tx, ty)`, i.e.
`(x - tx)^2 + (y - ty)^2 ≤ r^2`. -/
def geoProximityRelation (geoBits witBits : List Bool) : Bool :=
  let g := decGeoParams.decode geoBits
  let w := decGeoWitness.decode witBits
  decide (sqDiff w.1 g.1 + sqDiff w.2 g.2.1 ≤ g.2.2 * g.2.2)

/-- Encoded target drop coordinates `(tx = 10, ty = 20, r = 5)`. -/
def sampleGeoTarget : List Bool :=
  encPair encNat (encPair encNat encNat) (10, (20, 5))

/-- Encoded close user position `(x = 13, y = 24)` (`3^2 + 4^2 = 25 ≤ 5^2`). -/
def sampleGeoNearWitness : List Bool :=
  encPair encNat encNat (13, 24)

/-- Encoded distant user position `(x = 30, y = 40)` (`20^2 + 20^2 = 800 > 5^2`). -/
def sampleGeoFarWitness : List Bool :=
  encPair encNat encNat (30, 40)

/-- The near witness `(13, 24)` satisfies `geoProximityRelation` for target `(10, 20, r = 5)`. -/
theorem geoProximityRelation_near :
    geoProximityRelation sampleGeoTarget sampleGeoNearWitness = true := by
  simp only [geoProximityRelation, sampleGeoTarget, sampleGeoNearWitness,
    decGeoParams.decode_enc, decGeoWitness.decode_enc, sqDiff]
  decide

/-- The distant witness `(30, 40)` is rejected by `geoProximityRelation` for `(10, 20, r = 5)`. -/
theorem geoProximityRelation_far :
    geoProximityRelation sampleGeoTarget sampleGeoFarWitness = false := by
  simp only [geoProximityRelation, sampleGeoTarget, sampleGeoFarWitness,
    decGeoParams.decode_enc, decGeoWitness.decode_enc, sqDiff]
  decide

private theorem computableInPolyTime_sqDiff {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a => sqDiff (f a) (g a)) encIn encNat := by
  have hd : ComputableInPolyTime (fun a => if f a ≤ g a then g a - f a else f a - g a)
      encIn encNat :=
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le' hf hg)
      (ComputableInPolyTime.binary_sub' hg hf)
      (ComputableInPolyTime.binary_sub' hf hg)).of_enc_eq fun a => by
        congr 1; simp only [decide_eq_true_eq]
  exact (ComputableInPolyTime.binary_mul.comp (hd.prod hd)).of_enc_eq fun _ => rfl

/-- `geoProximityRelation` is polynomial-time computable. -/
theorem computableInPolyTime_geoProximityRelation :
    ComputableInPolyTime (fun p : List Bool × List Bool => geoProximityRelation p.1 p.2)
      (encPair encBits encBits) encBool := by
  have hg := decGeoParams.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
  have hw := decGeoWitness.computableInPolyTime.comp (ComputableInPolyTime.snd encBits encBits)
  have hlhs := ComputableInPolyTime.binary_add'
    (computableInPolyTime_sqDiff hw.fst' hg.fst')
    (computableInPolyTime_sqDiff hw.snd' hg.snd'.fst')
  have hrhs := ComputableInPolyTime.binary_mul.comp (hg.snd'.snd'.prod hg.snd'.snd')
  exact (ComputableInPolyTime.binary_le' hlhs hrhs).of_enc_eq fun _ => rfl

/-! ### Concrete Non-Degenerate NIZK Inhabitant (Sound and Digest-Binding) -/

private def decBitsPair : Decoder (encPair encBits encBits) :=
  Decoder.pair .bits .bits

/-- Concrete non-degenerate `NIZKScheme` over `geoProximityRelation` whose proof explicitly
commits to `pub.challengeDigest` alongside the proximity witness, witnessing joint satisfiability
of completeness, unconditional `Soundness`, and unconditional `DigestBinding`. -/
def digestCommittingNIZK : NIZKScheme where
  relation := geoProximityRelation
  setup _ := pure [true]
  prove _ pub w := pure (encPair encBits encBits (pub.challengeDigest, w))
  verify _ pub π :=
    let p := decBitsPair.decode π
    (p.1 == pub.challengeDigest) && geoProximityRelation pub.geoParams p.2
  relation_polyTime := computableInPolyTime_geoProximityRelation
  setup_ppt := (ComputableInPolyTime.const (encOut := encBits) [true]).isPPTOn
  prove_ppt :=
    ((encPublicInput_challengeDigest_polyTime
        (ComputableInPolyTime.snd encBits (encPair encPublicInput encBits)).fst').prod
      (ComputableInPolyTime.snd encBits
        (encPair encPublicInput encBits)).snd').encoding_comp.isPPTOn
  verify_polyTime := by
    have hpub := (ComputableInPolyTime.snd encBits (encPair encPublicInput encBits)).fst'
    have hπ := (ComputableInPolyTime.snd encBits (encPair encPublicInput encBits)).snd'
    have hdec := decBitsPair.computableInPolyTime.comp hπ
    exact ((ComputableInPolyTime.beq (encB := encBits) hdec.fst'
        (encPublicInput_challengeDigest_polyTime hpub)).bool_and'
      (computableInPolyTime_geoProximityRelation.comp
        ((encPublicInput_geoParams_polyTime hpub).prod hdec.snd'))).of_enc_eq fun _ => rfl
  complete _ _ _ pub w hrel π hπ := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
    subst hπ
    simp only [decBitsPair.decode_enc, beq_self_eq_true, Bool.true_and, hrel]

/-- `digestCommittingNIZK` satisfies unconditional language `Soundness` (zero soundness error). -/
theorem digestCommittingNIZK_sound : digestCommittingNIZK.Soundness := by
  refine NIZKScheme.Soundness.of_negligible fun adv _ => ?_
  have hzero : ∀ n, Game.succProbability
      (ProbComp.eval (digestCommittingNIZK.soundnessGame adv n)) = 0 := by
    intro n
    rw [NIZKScheme.eval_soundnessGame]
    simp only [digestCommittingNIZK, pmf_norm]
    rw [bind_pure_const_eq _ false _ fun out _ => ?_]
    · exact succProbability_pure_false
    · by_cases h : (decBitsPair.decode out.2).1 = out.1.challengeDigest ∧
          geoProximityRelation out.1.geoParams (decBitsPair.decode out.2).2 = true
      · have hex : ∃ w, geoProximityRelation out.1.geoParams w = true := ⟨_, h.2⟩
        simp [hex]
      · cases h1 : ((decBitsPair.decode out.2).1 == out.1.challengeDigest) <;>
          cases h2 : geoProximityRelation out.1.geoParams (decBitsPair.decode out.2).2 <;>
          simp_all
  simpa only [hzero] using negligible_zero

/-- `digestCommittingNIZK` satisfies unconditional `DigestBinding` (zero digest-binding error). -/
theorem digestCommittingNIZK_digestBinding : digestCommittingNIZK.DigestBinding := by
  refine NIZKScheme.DigestBinding.of_negligible fun adv _ => ?_
  have hzero : ∀ n, Game.succProbability
      (ProbComp.eval (digestCommittingNIZK.digestBindingGame adv n)) = 0 := by
    intro n
    rw [NIZKScheme.eval_digestBindingGame]
    simp only [digestCommittingNIZK, pmf_norm]
    rw [bind_pure_const_eq _ false _ fun out _ => ?_]
    · exact succProbability_pure_false
    · by_contra hne
      have ht : digestCommittingNIZK.isDigestBindingBreak [true] out = true :=
        Bool.eq_true_of_not_eq_false hne
      rw [NIZKScheme.isDigestBindingBreak_eq_true_iff] at ht
      obtain ⟨h1, h2, hneDig⟩ := ht
      simp only [digestCommittingNIZK, Bool.and_eq_true, beq_iff_eq] at h1 h2
      exact hneDig (h1.1.symm.trans h2.1)
  simpa only [hzero] using negligible_zero

/-! ### Drop-One Sharpness 1: Language-Sound NIZK Without `DigestBinding` -/

/-- A concrete `NIZKScheme` over `geoProximityRelation` that checks the geographic witness
faithfully (so it is unconditionally language-sound with error `0`) yet ignores
`pub.challengeDigest` (`pub[7]`) during verification. This witnesses that bare language soundness
does NOT imply that a proof `π*` fixes `pub*[7]` (Section 4.4, Theorem 1, Theorem 5). -/
def digestIgnoringNIZK : NIZKScheme where
  relation := geoProximityRelation
  setup _ := pure [true]
  prove _ _ w := pure w
  verify _ pub π := geoProximityRelation pub.geoParams π
  relation_polyTime := computableInPolyTime_geoProximityRelation
  setup_ppt := (ComputableInPolyTime.const (encOut := encBits) [true]).isPPTOn
  prove_ppt :=
    (ComputableInPolyTime.snd encBits (encPair encPublicInput encBits)).snd'.isPPTOn
  verify_polyTime :=
    (computableInPolyTime_geoProximityRelation.comp
      ((encPublicInput_geoParams_polyTime
          (ComputableInPolyTime.snd encBits (encPair encPublicInput encBits)).fst').prod
        (ComputableInPolyTime.snd encBits (encPair encPublicInput encBits)).snd')).of_enc_eq
      fun _ => rfl
  complete _ _ _ _ _ hrel _ hπ := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
    subst hπ; exact hrel

/-- `digestIgnoringNIZK` satisfies unconditional language `Soundness` (zero soundness error). -/
theorem digestIgnoringNIZK_sound : digestIgnoringNIZK.Soundness := by
  refine NIZKScheme.Soundness.of_negligible fun adv _ => ?_
  have hzero : ∀ n, Game.succProbability
      (ProbComp.eval (digestIgnoringNIZK.soundnessGame adv n)) = 0 := by
    intro n
    rw [NIZKScheme.eval_soundnessGame]
    simp only [digestIgnoringNIZK, pmf_norm]
    rw [bind_pure_const_eq _ false _ fun out _ => ?_]
    · exact succProbability_pure_false
    · by_cases h : geoProximityRelation out.1.geoParams out.2 = true
      · have hex : ∃ w, geoProximityRelation out.1.geoParams w = true := ⟨out.2, h⟩
        simp [hex]
      · simp [Bool.eq_false_iff.mpr h]
  simpa only [hzero] using negligible_zero

/-- Explicit strict PPT adversary breaking `digestIgnoringNIZK.DigestBinding` with probability `1`
at every security parameter `n`. -/
def digestIgnoringBreaker : NIZKScheme.DigestBindingAdversary :=
  fun _ _ => pure ⟨sampleGeoNearWitness, ⟨sampleGeoTarget, [false]⟩, ⟨sampleGeoTarget, [true]⟩⟩

/-- Explicit strict PPT adversary breaking `coreSessionBindingGame` (Theorem 1) on
`digestIgnoringNIZK` with probability `1` for **every** hash function `H` (even if `H` is
collision-resistant). -/
def digestIgnoringCoreBreaker (H : List Bool → List Bool → List Bool) : CoreBindingAdversary :=
  fun _ kCrs =>
    let k := (decBitsPair.decode kCrs).1
    let d := [true]
    let pv := [true]
    let ep := [false]
    let n1 := [false]
    let n2 := [true]
    let s : SessionRecord := ⟨[true], n2, 10, pv, ep, [false], [d], ⟨0, []⟩, false⟩
    let pubTarget : PublicInput := ⟨sampleGeoTarget, coreDigest H k d pv ep n2⟩
    let pubOrig : PublicInput := ⟨sampleGeoTarget, coreDigest H k d pv ep n1⟩
    pure ⟨s, 5, ⟨sampleGeoNearWitness, pubTarget, d⟩, d, pv, ep, n1, pubOrig⟩

/-- **Drop-One Sharpness (Groth16 soundness vs. `DigestBinding`)**: there exists a concrete
`NIZKScheme` (`digestIgnoringNIZK`) over `geoProximityRelation` that is unconditionally
language-sound (`Soundness`), yet:
1. fails `DigestBinding` (`digestBindingGame` succeeds with probability `1` at every `n`), and
2. breaks `coreSessionBindingGame` (Theorem 1) with probability `1` at every `n` for **every**
   polynomial-time hash function `H` (even when `H` is collision-resistant). -/
theorem exists_sound_nizk_not_digestBinding :
    ∃ nizk : NIZKScheme,
      nizk.Soundness ∧
      ¬ nizk.DigestBinding ∧
      (∀ (H : List Bool → List Bool → List Bool),
        ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
          (encPair encBits encBits) encBits →
        ∃ adv : CoreBindingAdversary, IsPPT encCoreBindingOutput adv ∧
          ∀ n, Game.succProbability
            (ProbComp.eval (coreSessionBindingGame H nizk adv n)) = 1) := by
  refine ⟨digestIgnoringNIZK, digestIgnoringNIZK_sound, ?_, ?_⟩
  · intro hBind
    have hneg := hBind.negligible digestIgnoringBreaker
      (ComputableInPolyTime.const _).isPPTOn.isPPT
    have hone : (fun n => Game.succProbability
        (ProbComp.eval (digestIgnoringNIZK.digestBindingGame digestIgnoringBreaker n))) =
        fun _ => (1 : ℝ≥0) := by
      funext n
      rw [NIZKScheme.eval_digestBindingGame]
      have hbr : digestIgnoringNIZK.isDigestBindingBreak [true]
          ⟨sampleGeoNearWitness, ⟨sampleGeoTarget, [false]⟩, ⟨sampleGeoTarget, [true]⟩⟩ = true := by
        rw [NIZKScheme.isDigestBindingBreak_eq_true_iff]
        exact ⟨geoProximityRelation_near, geoProximityRelation_near, by decide⟩
      have hsetup : digestIgnoringNIZK.setup n = pure [true] := rfl
      rw [hsetup]
      simp only [digestIgnoringBreaker, pmf_norm, hbr]
      exact succProbability_pure_true
    rw [hone] at hneg
    exact not_negligible_const (c := 1) one_ne_zero hneg
  · intro H hH_poly
    refine ⟨digestIgnoringCoreBreaker H, ?_, ?_⟩
    · have hk := (decBitsPair.computableInPolyTime.comp
        (ComputableInPolyTime.snd encUnary encBits)).fst'
      have hs : ComputableInPolyTime
          (fun _ : ℕ × List Bool =>
            SessionRecord.mk [true] [true] 10 [true] [false] [false] [[true]] ⟨0, []⟩ false)
          (encPair encUnary encBits) encSessionRecord := .const _
      have hcdT := computableInPolyTime_coreDigest hH_poly hk
        (.const [true]) (.const [true]) (.const [false]) (.const [true])
      have hcdO := computableInPolyTime_coreDigest hH_poly hk
        (.const [true]) (.const [true]) (.const [false]) (.const [false])
      have hpubT := encPublicInput_mk_polyTime (.const sampleGeoTarget) hcdT
      have hpubO := encPublicInput_mk_polyTime (.const sampleGeoTarget) hcdO
      have htr := encCoreTranscript_mk_polyTime
        (.const sampleGeoNearWitness) hpubT (.const [true])
      have hout := encCoreBindingOutput_mk_polyTime hs (.const 5) htr
        (.const [true]) (.const [true]) (.const [false]) (.const [false]) hpubO
      exact (hout.of_enc_eq fun _ => rfl).isPPTOn.isPPT
    · intro n
      rw [eval_coreSessionBindingGame]
      simp only [digestIgnoringNIZK, digestIgnoringCoreBreaker, pmf_norm]
      rw [bind_pure_const_eq _ true _ fun k _ => ?_]
      · exact succProbability_pure_true
      · rw [decBitsPair.decode_enc, isCoreBindingBreak_eq_true_iff]
        refine ⟨by dsimp; decide, rfl, geoProximityRelation_near, ?_⟩
        rw [verifyCore_eq_true_iff]
        exact ⟨rfl, by dsimp; omega, rfl, geoProximityRelation_near⟩

/-! ### Drop-One Sharpness 2: Non-CR Hash Breaks Cross-Session Isolation (Theorem 2) -/

/-- Constant length-preserving hash function returning `k.length` ones (not collision-resistant). -/
def constOneHash (k _ : List Bool) : List Bool :=
  List.replicate k.length true

/-- `constOneHash` is polynomial-time computable. -/
theorem computableInPolyTime_constOneHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constOneHash p.1 p.2)
      (encPair encBits encBits) encBits :=
  (ComputableInPolyTime.length_bits.comp
    (ComputableInPolyTime.fst encBits encBits)).of_enc_eq fun _ => rfl

/-- `constOneHash` is length-preserving (`(constOneHash k x).length = k.length`). -/
theorem constOneHash_length (k x : List Bool) : (constOneHash k x).length = k.length :=
  List.length_replicate

/-- **Drop-One Sharpness (Theorem 2)**: `constOneHash` is polynomial-time and length-preserving,
yet a strict PPT adversary breaks `crossSessionIsolationGame` (even with the sound,
digest-binding `digestCommittingNIZK`) with probability `1` at every security parameter `n`. -/
theorem exists_non_cr_hash_breaks_crossSession :
    ∃ (H : List Bool → List Bool → List Bool) (adv : CrossSessionAdversary),
      ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
        (encPair encBits encBits) encBits ∧
      (∀ k x, (H k x).length = k.length) ∧
      IsPPT encCrossSessionOutput adv ∧
      ∀ n, Game.succProbability
        (ProbComp.eval (crossSessionIsolationGame H digestCommittingNIZK adv n)) = 1 := by
  let buildCross : List Bool → CrossSessionOutput := fun kCrs =>
    let k := (decBitsPair.decode kCrs).1
    let d : List Bool := [true]
    let cd := constOneHash k []
    let s1 : SessionRecord := ⟨[false], [false], 10, [true], [false], [false], [d], ⟨0, []⟩, false⟩
    let s2 : SessionRecord := ⟨[true], [true], 10, [true], [false], [false], [d], ⟨0, []⟩, false⟩
    let π := encPair encBits encBits (cd, sampleGeoNearWitness)
    ⟨s1, s2, 5, 5, ⟨π, ⟨sampleGeoTarget, cd⟩, d⟩⟩
  have hpoly : ComputableInPolyTime (fun p : ℕ × List Bool => buildCross p.2)
      (encPair encUnary encBits) encCrossSessionOutput := by
    have hk := (decBitsPair.computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)).fst'
    have hcd := computableInPolyTime_constOneHash.comp (hk.prod (.const []))
    have hπ := (hcd.prod (ComputableInPolyTime.const (encOut := encBits)
      sampleGeoNearWitness)).encoding_comp
    have hpub := encPublicInput_mk_polyTime (.const sampleGeoTarget) hcd
    have htr := encCoreTranscript_mk_polyTime hπ hpub (.const [true])
    have hout := encCrossSessionOutput_mk_polyTime
      (.const ⟨[false], [false], 10, [true], [false], [false], [[true]], ⟨0, []⟩, false⟩)
      (.const ⟨[true], [true], 10, [true], [false], [false], [[true]], ⟨0, []⟩, false⟩)
      (.const 5) (.const 5) htr
    exact hout.of_enc_eq fun _ => rfl
  refine ⟨constOneHash, fun _ kCrs => pure (buildCross kCrs), computableInPolyTime_constOneHash,
    constOneHash_length, hpoly.isPPTOn.isPPT, fun n => ?_⟩
  rw [eval_crossSessionIsolationGame]
  simp only [digestCommittingNIZK, pmf_norm]
  rw [bind_pure_const_eq _ true _ fun k _ => ?_]
  · exact succProbability_pure_true
  · rw [isCrossSessionBreak_eq_true_iff]
    have hdecK : (decBitsPair.decode (encPair encBits encBits (k, [true]))).1 = k := by
      rw [decBitsPair.decode_enc]
    refine ⟨by dsimp [buildCross]; decide, ?_, ?_⟩ <;>
    · rw [verifyCore_eq_true_iff]
      refine ⟨rfl, by dsimp [buildCross]; omega, ?_, ?_⟩
      · simp only [buildCross, hdecK, coreDigest_eq, constOneHash]
      · simp only [buildCross, decBitsPair.decode_enc, beq_self_eq_true, Bool.true_and,
          geoProximityRelation_near]

/-! ### Concrete Search Protocol, Trivial Signature, and Drop-One Sharpness 3 (Theorems 4 & 7) -/

/-- Concrete multi-drop encrypted search protocol returning three distinct drops for matching
search tokens and one fallback drop otherwise (witnessing non-vacuity of `SearchProtocol`). -/
def toyGridSearch : SearchProtocol where
  matchTokens tok :=
    if tok.isEmpty then [[true, false]]
    else [[true, false], [false, true], [true, true]]
  matchTokens_polyTime :=
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.beq (encB := encBits) ComputableInPolyTime.id' (.const []))
      (.const [[true, false]])
      (.const [[true, false], [false, true], [true, true]])).of_enc_eq fun tok => by
        congr 1; cases tok <;> rfl

/-- Trivial signature scheme accepting every signature (not EUF-CMA), witnessing sharpness of
`Sig.EUFCMA` in Theorems 4 and 7. -/
def trivialWordSignature : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ _ := pure [true]
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const (encOut := encPair encBits encBits)
    ([true], [false])).isPPTOn
  sign_ppt := (ComputableInPolyTime.const (encOut := encBits) [true]).isPPTOn
  verify_polyTime := ComputableInPolyTime.const (encOut := encBool) true
  verify_sign _ _ _ _ _ _ _ := rfl

/-- **Drop-One Sharpness (Theorems 4 & 7)**: without `Sig.EUFCMA` (`trivialWordSignature`), a
zero-oracle-query oracle-PPT `SAPAdversary` forges an offline audit transcript passing
`verifyAudit` and wins `sapWin3Game` and `sapGame` with probability `1` at every `n`. -/
theorem exists_trivial_sig_breaks_win3 :
    ∃ (adv : SAPAdversary),
      IsOraclePPT encSAPOutput adv ∧
      (∀ n, Game.succProbability (ProbComp.eval
        (sapWin3Game constOneHash digestCommittingNIZK
          (sbppMerkleScheme constOneHash computableInPolyTime_constOneHash constOneHash_length)
          trivialWordSignature toyGridSearch adv n)) = 1) ∧
      (∀ n, Game.succProbability (ProbComp.eval
        (sapGame constOneHash digestCommittingNIZK
          (sbppMerkleScheme constOneHash computableInPolyTime_constOneHash constOneHash_length)
          trivialWordSignature toyGridSearch adv n)) = 1) := by
  let M := sbppMerkleScheme constOneHash computableInPolyTime_constOneHash constOneHash_length
  let buildOut : List Bool → SAPOutput := fun params =>
    let k := (decSAPPublicParams.decode params).1
    let drop : List Bool := [true, false]
    let comm := M.commit k [drop]
    let wit := M.prove k [drop] drop
    let cd := fullDigest constOneHash k drop [true] [false] [true] (encodeCommitment comm)
    let pub : PublicInput := ⟨sampleGeoTarget, cd⟩
    let π := encPair encBits encBits (cd, sampleGeoNearWitness)
    let rcpt : SignedReceipt := ⟨[true], [true], 10, comm, [true], [true], [false], [true]⟩
    let aud : AuditTranscript := ⟨π, pub, drop, wit, rcpt⟩
    ⟨[], 0, default, aud⟩
  let adv : SAPAdversary := fun _ params => pure (buildOut params)
  have hbuildPoly : ComputableInPolyTime (fun p : ℕ × List Bool => buildOut p.2)
      (encPair encUnary encBits) encSAPOutput := by
    have hk := (decSAPPublicParams.computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)).fst'
    have hdrop : ComputableInPolyTime (fun _ : ℕ × List Bool => ([true, false] : List Bool))
        (encPair encUnary encBits) encBits := .const _
    have hR : ComputableInPolyTime (fun _ : ℕ × List Bool => ([[true, false]] : List (List Bool)))
        (encPair encUnary encBits) (encList encBits) := .const _
    have hcomm := M.computableInPolyTime_commit_comp hk hR
    have hwit := M.computableInPolyTime_prove_comp hk hR hdrop
    have hcd := computableInPolyTime_fullDigest computableInPolyTime_constOneHash hk hdrop
      (.const [true]) (.const [false]) (.const [true]) (computableInPolyTime_encodeCommitment hcomm)
    have hpub := encPublicInput_mk_polyTime (.const sampleGeoTarget) hcd
    have hπ := (hcd.prod (ComputableInPolyTime.const (encOut := encBits)
      sampleGeoNearWitness)).encoding_comp
    have hrcpt := encSignedReceipt_mk_polyTime
      (.const [true]) (.const [true]) (.const 10) hcomm
      (.const [true]) (.const [true]) (.const [false]) (.const [true])
    have haud := encAuditTranscript_mk_polyTime hπ hpub hdrop hwit hrcpt
    have hout := encSAPOutput_mk_polyTime (.const []) (.const 0) (.const default) haud
    exact hout.of_enc_eq fun _ => rfl
  have hadv : IsOraclePPT encSAPOutput adv :=
    (hbuildPoly.isPPTOn.isOraclePPTOn (Operation := SAPOp)).isOraclePPT
  have hwin3 : ∀ k : List Bool,
      isWin3 constOneHash digestCommittingNIZK M trivialWordSignature k [true] [true]
        (buildOut (encodeSAPPublicParams k [true] [true])) SAPState.empty = true := by
    intro k
    refine isWin3_of_forged_receipt ?_ (by simp)
    rw [verifyAudit_eq_true_iff]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [buildOut, decode_encodeSAPPublicParams]
    · simp only [buildOut, decode_encodeSAPPublicParams]
      exact M.complete k [[true, false]] [true, false] (by simp)
    · simp only [buildOut, decode_encodeSAPPublicParams, digestCommittingNIZK,
        decBitsPair.decode_enc, beq_self_eq_true, Bool.true_and, geoProximityRelation_near]
  have hevalRun : ∀ n, ProbComp.eval (sapRunClosed constOneHash digestCommittingNIZK M
      trivialWordSignature toyGridSearch adv n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        PMF.pure ((k, [true], [true]),
          (buildOut (encodeSAPPublicParams k [true] [true]), SAPState.empty)) := by
    intro n
    rw [eval_sapRunClosed]
    simp only [digestCommittingNIZK, trivialWordSignature, adv,
      ProbOracleComp.eval_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret,
      ProbOracleComp.runWith_pure, pmf_norm]
  refine ⟨adv, hadv, fun n => ?_, fun n => ?_⟩
  · rw [eval_sapWin3Game, hevalRun]
    simp only [pmf_norm]
    rw [bind_pure_const_eq _ true _ fun k _ => hwin3 k]
    exact succProbability_pure_true
  · rw [eval_sapGame, hevalRun]
    simp only [pmf_norm]
    rw [bind_pure_const_eq _ true _ fun k _ => isSAPWin_of_win3 (hwin3 k)]
    exact succProbability_pure_true

/-! ### Joint Non-Vacuity Witnesses for `Protocol` and `SAPFoundations` -/

/-- Concrete multi-drop end-to-end execution of Full SBPP over `sbppMerkleScheme` and
`digestCommittingNIZK`, demonstrating honest acceptance (`verifyCore`, `verifyFull`,
`verifyAudit`), single-use replay rejection, and property-level fault localization
(Section 4, Section 7.2, Table 2). -/
theorem end_to_end_sbpp_honest_witness :
    let H := constOneHash
    let M := sbppMerkleScheme H computableInPolyTime_constOneHash constOneHash_length
    let k : List Bool := [true, false, true, false]
    let R : List (List Bool) := [[true, false], [false, true], [true, true]]
    let D : List Bool := [false, true]
    let comm := M.commit k R
    let sess : SessionRecord :=
      ⟨[true, true], [false, true], 100, [true], [false], [true], R, comm, false⟩
    let cdCore := coreDigest H k D [true] [false] [false, true]
    let cdFull := fullDigest H k D [true] [false] [false, true] (encodeCommitment comm)
    let πCore := encPair encBits encBits (cdCore, sampleGeoNearWitness)
    let πFull := encPair encBits encBits (cdFull, sampleGeoNearWitness)
    let τCore : CoreTranscript := ⟨πCore, ⟨sampleGeoTarget, cdCore⟩, D⟩
    let τFull : FullTranscript := ⟨πFull, ⟨sampleGeoTarget, cdFull⟩, D, M.prove k R D⟩
    let rcpt : SignedReceipt :=
      ⟨[true, true], [false, true], 100, comm, [true], [true], [false], [true]⟩
    let τAudit : AuditTranscript := ⟨πFull, ⟨sampleGeoTarget, cdFull⟩, D, M.prove k R D, rcpt⟩
    verifyCore H digestCommittingNIZK k [true] sess 50 τCore = true ∧
    verifyFull H digestCommittingNIZK M k [true] sess 50 τFull = true ∧
    verifyFull H digestCommittingNIZK M k [true] sess.consume 50 τFull = false ∧
    verifyAudit H digestCommittingNIZK M trivialWordSignature k [true] [true] τAudit = true ∧
    diagnoseAudit H digestCommittingNIZK M trivialWordSignature k [true] [true] τAudit =
      AuditDiagnosis.ok := by
  dsimp only
  have hcrs : [true] ∈ (ProbComp.eval (digestCommittingNIZK.setup 4)).support := by
    simp [digestCommittingNIZK]
  have hkeys : ([true], [false]) ∈ (ProbComp.eval (trivialWordSignature.keyGen 4)).support := by
    simp [trivialWordSignature]
  have hmem : ([false, true] : List Bool) ∈ [[true, false], [false, true], [true, true]] := by
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact verifyCore_honest constOneHash digestCommittingNIZK hcrs rfl (by dsimp; omega)
      geoProximityRelation_near (by simp [digestCommittingNIZK])
  · exact verifyFull_honest constOneHash digestCommittingNIZK _ hcrs rfl (by dsimp; omega) rfl hmem
      geoProximityRelation_near (by simp [digestCommittingNIZK])
  · exact verifyFull_consume_eq_false _ _ _ _ _ _ _ _
  · exact verifyAudit_honest constOneHash digestCommittingNIZK _ trivialWordSignature hcrs hkeys
      hmem geoProximityRelation_near (by simp [trivialWordSignature])
      (by simp [digestCommittingNIZK])
  · rw [diagnoseAudit_eq_ok_iff]
    exact verifyAudit_honest constOneHash digestCommittingNIZK _ trivialWordSignature hcrs hkeys
      hmem geoProximityRelation_near (by simp [trivialWordSignature])
      (by simp [digestCommittingNIZK])

/-- Concrete non-degenerate `ProofExternalScheme` inhabitant on `ℕ` (with two distinct sessions
`1 ≠ 2` and two distinct tokens `σ₁ ≠ σ₂`), witnessing joint non-vacuity of
`proposition_audit_reassociation_attack` and `proposition_log_enrichment_insufficient`. -/
theorem proofExternalScheme_nonvacuous_witness :
    ∃ (S : ProofExternalScheme ℕ ℕ ℕ ℕ ℕ ℕ ℕ ℕ)
      (s₁ s₂ d pv e geo π σ₁ σ₂ : ℕ),
      s₁ ≠ s₂ ∧
      S.audit π (S.pubOf d pv e geo) d pv e geo σ₁ = true ∧
      S.audit π (S.pubOf d pv e geo) d pv e geo σ₂ = true ∧
      S.tokenSession σ₁ = s₁ ∧
      S.tokenSession σ₂ = s₂ := by
  let S : ProofExternalScheme ℕ ℕ ℕ ℕ ℕ ℕ ℕ ℕ :=
    { nizkVerify := fun pub π => decide (π = pub)
      pubOf := fun d pv e geo => d + pv + e + geo
      verifyAuth := fun tok d _ _ => decide (0 < tok ∧ 0 < d)
      tokenSession := fun tok => tok }
  have h1 := proposition_audit_reassociation_attack S (D := 10) (pv := 3) (e := 4) (geo := 5)
    (π₁ := 22) (σ₁ := 2) (σ₂ := 1) (by decide : (2 : ℕ) ≠ 1) (by decide) (by decide) rfl rfl
  have h2 := proposition_audit_reassociation_attack S (D := 10) (pv := 3) (e := 4) (geo := 5)
    (π₁ := 22) (σ₁ := 1) (σ₂ := 2) (by decide : (1 : ℕ) ≠ 2) (by decide) (by decide) rfl rfl
  exact ⟨S, 1, 2, 10, 3, 4, 5, 22, 1, 2, by decide, h1.2.1, h2.2.1, rfl, rfl⟩

end Papers.arxiv_2604_03902
