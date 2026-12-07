module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miryam Mi-Ying Huang, Chung-Wei Lee, Max
   Raffel, Er-Cheng Tang, "Attribute-based Undetectable Watermarking for Generative AI Models",
   arXiv:2608.03174v1, https://arxiv.org/abs/2608.03174. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03174.Consistency
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Non-Degenerate Witnesses for Construction 1

Provides unconditional, non-degenerate inhabitants (over `Sym := Bool`, `attrLen κ = 2`,
`outLen κ = κ + 4`) of `GenerativeModel`, `RandRecovery`, `OutputClassifier`, `SecretKeyPRC`,
`ConstrainedPRF`, `ConstructionComponents`, and `ABWatermarkingScheme`, together with
unconditional proofs of:

* `AdmitsRandRecovery` (at `δ = 1 / 4`, zero failure probability),
* `ConstrainedPRF.IsCorrect` (exact agreement on authorized attributes, distinct from unauthorized
  attributes), and
* `ABWatermarkingScheme.IsConsistent` via `lemma_consistency`.

## Main definitions

* `Papers.arxiv_2608_03174.witnessModel`, `witnessRandRecover`, `witnessClassifier`,
  `witnessPRC`, `witnessCPRF`, `witnessComponents`: concrete non-degenerate instances of all core
  structures in the paper.

## Main results

* `Papers.arxiv_2608_03174.witness_admitsRandRecovery`: `witnessModel` admits `1/4`-robust
  randomness recovery via `witnessRandRecover`.
* `Papers.arxiv_2608_03174.witness_consistency`: Construction 1 instantiated with
  `witnessComponents` satisfies `ABWatermarkingScheme.IsConsistent` with both authorized and
  unauthorized attributes inhabited.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section Witnesses

/-- Deterministic padding/truncation to length `n` (polynomial-time computable). -/
@[expose] def padOrTake (n : ℕ) (bs : List Bool) : List Bool :=
  (bs ++ List.replicate n false).take n

theorem padOrTake_length (n : ℕ) (bs : List Bool) : (padOrTake n bs).length = n := by
  simp [padOrTake]

theorem padOrTake_of_length_eq {n : ℕ} {bs : List Bool} (h : bs.length = n) :
    padOrTake n bs = bs := by
  simp [padOrTake, List.take_append_of_le_length (le_of_eq h.symm), h]

theorem padOrTake_of_le_length {n : ℕ} {bs : List Bool} (h : n ≤ bs.length) :
    padOrTake n bs = bs.take n := by
  simp [padOrTake, List.take_append_of_le_length h]

theorem padOrTake_append_left {n : ℕ} {a b : List Bool} (ha : a.length = n) :
    padOrTake n (a ++ b) = a := by
  simp [padOrTake, List.append_assoc, List.take_append_of_le_length (le_of_eq ha.symm), ha]

theorem computableInPolyTime_padOrTake :
    ComputableInPolyTime (fun p : ℕ × List Bool => padOrTake p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hrep : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encPair encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst encUnary encBits)
  have happ : ComputableInPolyTime (fun p : ℕ × List Bool => p.2 ++ List.replicate p.1 false)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd encUnary encBits) hrep
  exact ComputableInPolyTime.bitsTakeWithInput happ (ComputableInPolyTime.fst encUnary encBits)

/-- Concrete non-degenerate generative model (`Sym := Bool`, `outLen κ = κ + 4`): outputs the
explicit `κ + 4`-bit randomness prefix `r` directly. -/
@[expose] noncomputable def witnessModel : GenerativeModel encBool where
  outLen κ := κ + 4
  outLen_polyTime := by polytime
  outLen_pos κ := by omega
  run κ _ r := pure (padOrTake (κ + 4) r)
  run_ppt := by
    let encIn := encPair encUnary (encPair encBits encBits)
    have hκ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) encIn encUnary :=
      ComputableInPolyTime.fst encUnary (encPair encBits encBits)
    have hκ4 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1 + 4) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp
        (hκ.prod (ComputableInPolyTime.const (encIn := encIn) (encOut := encUnary) 4))
    have hr : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) encIn encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    have hpt : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => padOrTake (p.1 + 4) p.2.2)
        encIn (encList encBool) :=
      (bits_encList_polyTime encBool).1.comp (computableInPolyTime_padOrTake.comp (hκ4.prod hr))
    exact hpt.isPPTOn
  run_length κ _ r out hout := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact padOrTake_length (κ + 4) r

/-- Concrete deterministic randomness recovery returning the output bits verbatim. -/
@[expose] def witnessRandRecover : RandRecovery encBool where
  recover _ out := out
  recover_polyTime := by
    exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.snd encUnary (encList encBool))

theorem witnessRandRecover_recover (κ : ℕ) (out : List Bool) :
    witnessRandRecover.recover κ out = out := rfl

/-- Concrete non-degenerate 2-bit output classifier reading the first two symbols of `out`. -/
@[expose] def witnessClassifier : OutputClassifier encBool where
  attrLen _ := 2
  attrLen_polyTime := by polytime
  classify _ out := padOrTake 2 out
  classify_polyTime := by
    have h : ComputableInPolyTime (fun p : ℕ × List Bool => padOrTake 2 p.2)
        (encPair encUnary encBits) encBits :=
      computableInPolyTime_padOrTake.comp
        ((ComputableInPolyTime.const (encIn := encPair encUnary encBits)
            (encOut := encUnary) 2).prod
          (ComputableInPolyTime.snd encUnary encBits))
    exact h.comp ((ComputableInPolyTime.fst encUnary (encList encBool)).prod
      ((bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.snd encUnary (encList encBool))))
  classify_length _ out := by exact padOrTake_length 2 out

/-- Concrete non-degenerate `SecretKeyPRC` syntax witness (`randLen = keyLen = κ + 2`,
`codeLen = κ + 4`). -/
@[expose] noncomputable def witnessPRC : SecretKeyPRC where
  randLen κ := κ + 2
  randLen_polyTime := by polytime
  keyLen κ := κ + 2
  keyLen_polyTime := by polytime
  codeLen κ := κ + 4
  codeLen_polyTime := by polytime
  codeLen_pos κ := by omega
  gen κ r := padOrTake (κ + 2) r
  gen_polyTime := by
    have hκ2 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 2)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.fst encUnary encBits).prod
          (ComputableInPolyTime.const (encIn := encPair encUnary encBits) (encOut := encUnary) 2))
    exact computableInPolyTime_padOrTake.comp
      (hκ2.prod (ComputableInPolyTime.snd encUnary encBits))
  gen_length κ r _ := by exact padOrTake_length (κ + 2) r
  encode κ sk := pure (padOrTake (κ + 4) sk)
  encode_ppt := by
    have hκ4 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 4)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.fst encUnary encBits).prod
          (ComputableInPolyTime.const (encIn := encPair encUnary encBits) (encOut := encUnary) 4))
    exact (computableInPolyTime_padOrTake.comp
      (hκ4.prod (ComputableInPolyTime.snd encUnary encBits))).isPPTOn
  encode_length κ sk c hc := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    exact padOrTake_length (κ + 4) sk
  decode _ sk c := (padOrTake (sk.length) c == sk)
  decode_polyTime := by
    let encIn := encPair encUnary (encPair encBits encBits)
    have hsk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) encIn encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    have hc : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) encIn encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    have hlen : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1.length)
        encIn encUnary := ComputableInPolyTime.length_bits.comp hsk
    have hpad := computableInPolyTime_padOrTake.comp (hlen.prod hc)
    have hdec := ComputableInPolyTime.decide_eq' hpad hsk
    convert hdec using 1; funext p
    exact Bool.eq_iff_iff.mpr
      (by dsimp only [Function.comp_def]; rw [beq_iff_eq, decide_eq_true_eq])

/-- Concrete non-degenerate `ConstrainedPRF` witness (`inLen = 2`, `outLen = κ + 1`, policy checks
whether the first attribute bit equals the policy's target bit). -/
@[expose] noncomputable def witnessCPRF : ConstrainedPRF where
  inLen _ := 2
  inLen_polyTime := by polytime
  outLen κ := κ + 1
  outLen_polyTime := by polytime
  validPolicy _ f := f.length == 1
  validPolicy_polyTime := by polytime
  evalPolicy _ f x := (x.headD false == f.headD false)
  evalPolicy_polyTime := by
    let encIn := encPair encUnary (encPair encBits encBits)
    have hf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1.headD false)
        encIn encBool := by polytime
    have hx : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.headD false)
        encIn encBool := by polytime
    have hdec := ComputableInPolyTime.decide_eq' hx hf
    have heq : (fun p : ℕ × List Bool × List Bool => p.2.2.headD false == p.2.1.headD false) =
        (fun p : ℕ × List Bool × List Bool => decide (p.2.2.headD false = p.2.1.headD false)) := by
      funext p
      exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq])
    exact heq ▸ hdec
  gen κ := BitString.sampleList (κ + 1)
  gen_ppt := by exact isPPTOn_sampleList.preprocess (by polytime)
  eval κ msk _ := padOrTake (κ + 1) msk
  eval_polyTime := by
    let encIn := encPair encUnary (encPair encBits encBits)
    have hκ1 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1 + 1) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).prod
          (ComputableInPolyTime.const (encIn := encIn) (encOut := encUnary) 1))
    have hmsk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) encIn encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    exact computableInPolyTime_padOrTake.comp (hκ1.prod hmsk)
  eval_length κ msk _ _ := by exact padOrTake_length (κ + 1) msk
  constrain _ msk _ := pure msk
  constrain_ppt := by
    exact ((ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.snd encUnary (encPair encBits encBits))).isPPTOn
  ceval κ csk _ := padOrTake (κ + 1) csk
  ceval_polyTime := by
    let encIn := encPair encUnary (encPair encBits encBits)
    have hκ1 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1 + 1) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).prod
          (ComputableInPolyTime.const (encIn := encIn) (encOut := encUnary) 1))
    have hcsk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) encIn encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    exact computableInPolyTime_padOrTake.comp (hκ1.prod hcsk)

/-- Concrete non-degenerate `ConstructionComponents` assembling the witness primitives. -/
@[expose] noncomputable def witnessComponents : ConstructionComponents encBool where
  model := witnessModel
  randRecover := witnessRandRecover
  classifier := witnessClassifier
  prg r := false :: r
  prgLen n := n + 1
  prg_polyTime := by
    have h := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.const (encIn := encBits) (encOut := encBits) [false])
      (by polytime : ComputableInPolyTime (fun r : List Bool => r) encBits encBits)
    simpa only [List.singleton_append] using h
  prg_length seed := by simp
  cprf := witnessCPRF
  prc := witnessPRC
  attrLen_eq _ := rfl
  prgLen_eq _ := rfl
  codeLen_eq _ := rfl

/-- Unconditional proof that `witnessModel` admits `1/4`-robust randomness recovery with zero
failure probability. -/
theorem witness_admitsRandRecovery :
    witnessModel.AdmitsRandRecovery witnessRandRecover (1 / 4) := by
  refine ⟨fun _ => 0, negligible_zero, fun κ prompt E => ?_⟩
  rw [← ENNReal.coe_le_coe, coe_randRecoveryFailProb_ennreal, ENNReal.coe_zero, nonpos_iff_eq_zero]
  simp only [witnessModel, witnessRandRecover, pmf_norm, PMF.bind_apply, PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun r => ?_
  by_cases hr : r ∈ (BitString.uniformList (κ + 4)).support
  · have hrlen : r.length = κ + 4 := BitString.length_of_mem_support_uniformList hr
    rw [padOrTake_of_length_eq hrlen]
    simp only [mul_eq_zero]
    right
    refine tsum_eq_zero_iff.mpr fun out' => ?_
    have hle : ENNReal.ofReal ((1 / 4 : ℚ) : ℝ) ≤ ENNReal.ofReal ((2 * (1 / 4 : ℚ) : ℚ) : ℝ) :=
      ENNReal.ofReal_le_ofReal (by norm_num)
    by_cases hlt : relHammingDist out' r < ENNReal.ofReal ((1 / 4 : ℚ) : ℝ)
    · have hlt2 := lt_of_lt_of_le hlt hle
      simp only [hlt, hlt2, not_true_eq_false, and_false, decide_false, Bool.true_eq_false,
        ite_false]
    · simp only [hlt, false_and, decide_false, Bool.true_eq_false, ite_false]
  · rw [PMF.mem_support_iff, not_not] at hr; simp [hr]

/-- Unconditional proof that `witnessCPRF` satisfies `ConstrainedPRF.IsCorrect`. -/
theorem witnessCPRF_isCorrect : witnessCPRF.IsCorrect := by
  intro f x _ _ _
  refine negligible_of_le negligible_zero fun κ => ?_
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_zero, nonpos_iff_eq_zero,
    ConstrainedPRF.eval_correctnessFailGame]
  simp [witnessCPRF, pmf_norm]

/-- Non-vacuity witness for `lemma_consistency`: Construction 1 instantiated on `witnessComponents`
satisfies `ABWatermarkingScheme.IsConsistent`, with concrete valid policy `[true]` accepting
`[true, false, true, false]` and rejecting `[false, true, false, true]`. -/
theorem witness_consistency :
    (abWatermarkScheme witnessComponents).IsConsistent witnessComponents.classifier
      witnessComponents.cprf.validPolicy witnessComponents.cprf.evalPolicy ∧
    witnessComponents.cprf.validPolicy 0 [true] = true ∧
    witnessComponents.cprf.evalPolicy 0 [true]
      (witnessComponents.classifier.classify 0 [true, false, true, false]) = true ∧
    witnessComponents.cprf.evalPolicy 0 [true]
      (witnessComponents.classifier.classify 0 [false, true, false, true]) = false :=
  ⟨lemma_consistency witnessComponents witnessCPRF_isCorrect,
    by simp [witnessComponents, witnessCPRF],
    by simp [witnessComponents, witnessCPRF, witnessClassifier, padOrTake],
    by simp [witnessComponents, witnessCPRF, witnessClassifier, padOrTake]⟩

end Witnesses

end Papers.arxiv_2608_03174
