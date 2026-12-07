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

public import Papers.arxiv_2608_03174.CounterexampleRobustnessPRC
public import Papers.arxiv_2608_03174.Main
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2608_03174.CPRFHybrid

/-!
# Counterexample to Literal Full Adaptive Robustness of Construction 1 (Formalization Note 2)

Formalizes the counterexample backing Formalization Note 2 in `README.md` (`def:adaptive robustness`
and `lemma:adaptive-robustness`, `main.tex:546, 561–563, 805`):

Under standard cryptographic primitives (an adaptively secure, correct 1-bit CPRF `F`, a PRG `G`,
a `1/3`-adaptively robust pseudorandom sound PRC `P₀`, a PRF `F_prf`, and a PRG `G₁` with stretch
`m ↦ if m = 0 then 1 else 16 * m`),
there exists an instantiation `K : ConstructionComponents encBool` satisfying **every** hypothesis
of Lemma 16 and Theorem 12 (at `δ = 1 / 16`, `2 * δ = 1 / 8`, with `η`-consistency and
`(1 / 16, ε_adv)`-adaptive adversarial robustness of `K.classifier`) for which Construction 1
(`abWatermarkScheme K`) **fails** literal `ABWatermarkingScheme.IsFullAdaptiveRobust`
(`main.tex:561–563`) via a 1-query oracle-PPT adversary holding `dk_f`.

The attack uses `dk_f` to derive the authorized PRC secret key `s_auth` for `[true]`, extracts the
trapdoor PRF key `k_mask`, queries `Generate(msk, [])` once to obtain
`out = r ‖ G₁(F_prf(k_mask, r)) ‖ c₀`, and outputs
`out* = F_prf(k_mask, r) ‖ G₁(F_prf(k_mask, r)) ‖ c₀`. Then `Classifier(out*) = [false]`
(unauthorized), `dist(out*, out) ≤ 1/33 < 1/16`, and `MasterDetect(msk, out*) = false` except with
negligible probability (by `F.IsAdaptiveSecure`, `PRG G`, and `P₀.IsSound`).

## Main definitions

* `Papers.arxiv_2608_03174.robCxComponents`: `ConstructionComponents encBool` assembling
  `robCxModel`, `witnessRandRecover`, `robCxClassifier`, `G`, `F`, and `robCxPRC`.

## Main results

* `Papers.arxiv_2608_03174.fullAdaptiveRobustness_counterexample`: unconditional (relative to
  the paper's primitives plus `F_prf`, `G₁`) disproof showing all hypotheses of `thm_main_theorem`
  at `δ = 1/16` are satisfied while `¬ (abWatermarkScheme K).IsFullAdaptiveRobust ... (1/16)`.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Decoding `encList encBool` back to raw bits in polynomial time -/

/-- Extract `len` bits from the framed encoding `encList encBool out` (each bit `b` is framed as
`[true, b, false]`, so the `i`-th bit sits at index `3 * i + 1`). -/
private def unframeBoolList (len : ℕ) (raw : List Bool) : List Bool :=
  (List.range len).map fun i => raw.getD (3 * i + 1) false

private lemma length_encList_encBool (out : List Bool) :
    (encList encBool out).length = 3 * out.length := by
  induction out with
  | nil => simp
  | cons b bs ih =>
    simp only [encList_cons, encBool_apply, frame, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

private lemma unframeBoolList_encList (out : List Bool) :
    unframeBoolList out.length (encList encBool out) = out := by
  induction out with
  | nil => rfl
  | cons b bs ih =>
    unfold unframeBoolList at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, encList_cons, encBool_apply, frame, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      Nat.mul_zero, Nat.zero_add, List.getD_cons_succ, List.getD_cons_zero]
    exact congrArg (b :: ·) ih

private theorem computableInPolyTime_unframeBoolList :
    ComputableInPolyTime (fun p : ℕ × List Bool => unframeBoolList p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let encIn := encPair encUnary encBits
  have hrange : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.1)
      encIn (encList encUnary) := by dsimp only [encIn]; polytime
  have hstep : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.getD (3 * q.2 + 1) false)
      (encPair encBits encUnary) encBool := by
    have hidx : ComputableInPolyTime (fun q : List Bool × ℕ => 3 * q.2 + 1)
        (encPair encBits encUnary) encUnary := by polytime
    exact ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encUnary)
      hidx false
  have hmap := ComputableInPolyTime.mapWith hstep
    (ComputableInPolyTime.snd encUnary encBits) hrange
  exact (bits_encList_polyTime encBool).2.comp hmap

/-! ### Assembling `robCxComponents` -/

/-- Complete `ConstructionComponents encBool` for the literal full adaptive robustness
counterexample. -/
@[expose] noncomputable def robCxComponents
    (F : ConstrainedPRF)
    (hIn : ∀ κ, F.inLen κ = 1)
    (G : List Bool → List Bool) (prgLen : ℕ → ℕ) (hPRG : PRG G prgLen)
    (P₀ : SecretKeyPRC)
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Rand : ∀ κ, P₀.randLen κ + (κ + 1) = prgLen (F.outLen κ))
    (F_prf : List Bool → List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) :
    ConstructionComponents encBool where
  model := robCxModel
  randRecover := witnessRandRecover
  classifier := robCxClassifier G₁ hG₁
  prg := G
  prgLen := prgLen
  prg_polyTime := hPRG.polyTime
  prg_length := hPRG.length_eq
  cprf := F
  prc := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
  attrLen_eq κ := (hIn κ).symm
  prgLen_eq κ := (hP₀Rand κ).symm
  codeLen_eq _ := rfl

/-! ### 1-Query oracle-PPT attacker against literal `IsFullAdaptiveRobust` -/

/-- 1-query oracle-PPT adversary breaking literal `IsFullAdaptiveRobust` (`main.tex:561–563`):
queries `Generate(msk, [])` once to receive `out = r ‖ G₁(F_prf(k_mask, r)) ‖ c₀`, derives
`k_mask` from `dk_f` on the authorized attribute `[true]`, and outputs
`F_prf(k_mask, r) ‖ G₁(F_prf(k_mask, r)) ‖ c₀`. -/
private noncomputable def robCxAttackAdv
    (F : ConstrainedPRF)
    (G : List Bool → List Bool)
    (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) :
    ℕ → List Bool → WordOracleComp Unit (List Bool) := fun κ dk => do
  let raw ← List.take (99 * (κ + 1)) <$> ProbOracleComp.query ((), [])
  let out := unframeBoolList (33 * (κ + 1)) raw
  let r_auth := F.ceval κ dk [true]
  let s_auth := (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).gen κ (G r_auth)
  let k_mask := padOrTake (κ + 1) s_auth
  let r := padOrTake (κ + 1) out
  let w := F_prf k_mask r
  return w ++ out.drop (κ + 1)

private theorem isOraclePPT_robCxAttackAdv
    (F : ConstrainedPRF)
    (G : List Bool → List Bool) (prgLen : ℕ → ℕ) (hPRG : PRG G prgLen)
    (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) :
    IsOraclePPT (encList encBool)
      (robCxAttackAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) := by
  let encIn := encPair encUnary encBits
  have hq : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun p : ℕ × List Bool => List.take (99 * (p.1 + 1)) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const []) (by dsimp only [encIn]; polytime)
  let encQ := encPair encIn encBits
  have hκ : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.1) encQ encUnary := by
    dsimp only [encQ, encIn]; polytime
  have hdk : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.2) encQ encBits := by
    dsimp only [encQ, encIn]; polytime
  have hraw : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2) encQ encBits := by
    dsimp only [encQ, encIn]; polytime
  have hκ1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.1 + 1)
      encQ encUnary := by dsimp only [encQ, encIn]; polytime
  have h33 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => 33 * (q.1.1 + 1))
      encQ encUnary := by dsimp only [encQ, encIn]; polytime
  have hout : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => unframeBoolList (33 * (q.1.1 + 1)) q.2)
      encQ encBits := computableInPolyTime_unframeBoolList.comp (h33.prod hraw)
  have hr_auth : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => F.ceval q.1.1 q.1.2 [true]) encQ encBits :=
    F.ceval_polyTime.comp (hκ.prod (hdk.prod (ComputableInPolyTime.const [true])))
  have hs_auth : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).gen q.1.1 (G (F.ceval q.1.1 q.1.2 [true])))
      encQ encBits :=
    (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).gen_polyTime.comp
      (hκ.prod (hPRG.polyTime.comp hr_auth))
  have hkm := computableInPolyTime_padOrTake.comp (hκ1.prod hs_auth)
  have hr := computableInPolyTime_padOrTake.comp (hκ1.prod hout)
  have hw := hPRF.polyTime.comp (hkm.prod hr)
  have hdrop := ComputableInPolyTime.bitsDropWithInput hout hκ1
  have houtStar : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        let out := unframeBoolList (33 * (q.1.1 + 1)) q.2
        let s_auth :=
          (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).gen q.1.1 (G (F.ceval q.1.1 q.1.2 [true]))
        F_prf (padOrTake (q.1.1 + 1) s_auth) (padOrTake (q.1.1 + 1) out) ++ out.drop (q.1.1 + 1))
      encQ (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.bitsAppend hw hdrop)
  exact (hq.bind_with houtStar.isOraclePPTOn).isOraclePPT

/-! ### Bounding the cross-key PRC false-positive event `E3` via CPRF + PRG + PRC soundness -/

/-- Event `E3`: under `msk ← F.gen κ`, a `P₀` codeword encoded under the `[true]`-derived key
decodes to `true` under the `[false]`-derived key. -/
private noncomputable def badDecGame
    (F : ConstrainedPRF) (G : List Bool → List Bool)
    (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) (κ : ℕ) : ProbComp Bool := do
  let msk ← F.gen κ
  let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
  let s_true := P.gen κ (G (F.eval κ msk [true]))
  let c₀ ← P₀.encode κ (s_true.drop (κ + 1))
  let s_false := P.gen κ (G (F.eval κ msk [false]))
  return P₀.decode κ (s_false.drop (κ + 1)) c₀

/-- 2-query adaptive CPRF distinguisher replacing `F.eval κ msk [false]` in `badDecGame` with a
fresh uniform `F.outLen κ`-bit string. -/
private noncomputable def badDecCPRFAdv
    (F : ConstrainedPRF) (G : List Bool → List Bool)
    (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) :
    ℕ → List Bool → WordOracleComp CPRFOp Bool := fun κ _ => do
  let r_true ← List.take (F.outLen κ) <$> ProbOracleComp.query (CPRFOp.eval, [true])
  let r_false ← List.take (F.outLen κ) <$> ProbOracleComp.query (CPRFOp.challenge, [false])
  let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
  let s_true := P.gen κ (G r_true)
  let c₀ ← ProbOracleComp.sample (P₀.encode κ (s_true.drop (κ + 1)))
  let s_false := P.gen κ (G r_false)
  return P₀.decode κ (s_false.drop (κ + 1)) c₀

private theorem isOraclePPT_badDecCPRFAdv
    (F : ConstrainedPRF) (G : List Bool → List Bool) (prgLen : ℕ → ℕ) (hPRG : PRG G prgLen)
    (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) :
    IsOraclePPT encBool (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) := by
  let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
  let encIn := encPair encUnary encBits
  have hq1 : IsOraclePPTOn (Operation := CPRFOp) encIn encBits
      (fun p : ℕ × List Bool => List.take (F.outLen p.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.eval, [true])) :=
    IsOraclePPTOn.query_take CPRFOp.eval (ComputableInPolyTime.const [true])
      (F.outLen_polyTime.comp (ComputableInPolyTime.fst encUnary encBits))
  have hq2 : IsOraclePPTOn (Operation := CPRFOp) (encPair encIn encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool => List.take (F.outLen p.1.1) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.challenge, [false])) :=
    IsOraclePPTOn.query_take CPRFOp.challenge (ComputableInPolyTime.const [false])
      (F.outLen_polyTime.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst encIn encBits)))
  let enc2 := encPair (encPair encIn encBits) encBits
  have hsc0 : IsOraclePPTOn (Operation := CPRFOp) enc2 encBits
      (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
        ProbOracleComp.sample
          (P₀.encode q.1.1.1 ((P.gen q.1.1.1 (G q.1.2)).drop (q.1.1.1 + 1)))) := by
    have hqκ : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1.1.1)
        enc2 encUnary := by dsimp only [enc2, encIn]; polytime
    have hqκ1 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1.1.1 + 1)
        enc2 encUnary := by dsimp only [enc2, encIn]; polytime
    have hqrt : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1.2)
        enc2 encBits := by dsimp only [enc2, encIn]; polytime
    have hst := P.gen_polyTime.comp (hqκ.prod (hPRG.polyTime.comp hqrt))
    have harg := hqκ.prod (ComputableInPolyTime.bitsDropWithInput hst hqκ1)
    exact (P₀.encode_ppt.preprocess harg).isOraclePPTOn
  let enc3 := encPair enc2 encBits
  have hdec : ComputableInPolyTime
      (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
        P₀.decode z.1.1.1.1 ((P.gen z.1.1.1.1 (G z.1.2)).drop (z.1.1.1.1 + 1)) z.2)
      enc3 encBool := by
    have hzκ : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => z.1.1.1.1)
        enc3 encUnary := by dsimp only [enc3, enc2, encIn]; polytime
    have hzκ1 : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => z.1.1.1.1 + 1)
        enc3 encUnary := by dsimp only [enc3, enc2, encIn]; polytime
    have hzrf : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => z.1.2)
        enc3 encBits := by dsimp only [enc3, enc2, encIn]; polytime
    have hzc0 : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => z.2)
        enc3 encBits := by dsimp only [enc3, enc2, encIn]; polytime
    have hsf := P.gen_polyTime.comp (hzκ.prod (hPRG.polyTime.comp hzrf))
    have hdrop := ComputableInPolyTime.bitsDropWithInput hsf hzκ1
    exact P₀.decode_polyTime.comp (hzκ.prod (hdrop.prod hzc0))
  exact (hq1.bind_with (hq2.bind_with (hsc0.bind_with hdec.isOraclePPTOn))).isOraclePPT

/-- PRG distinguisher replacing `G(r_false)` in the ideal CPRF hybrid of `badDecGame` with a
fresh uniform `prgLen (F.outLen κ)`-bit seed. -/
private noncomputable def badDecPRGAdv
    (F : ConstrainedPRF) (G : List Bool → List Bool)
    (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) : Distinguisher :=
  fun m seed =>
    match invertStrictMono F.outLen m with
    | none => pure false
    | some κ => do
      let msk ← F.gen κ
      let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
      let s_true := P.gen κ (G (F.eval κ msk [true]))
      let c₀ ← P₀.encode κ (s_true.drop (κ + 1))
      let s_false := P.gen κ seed
      return P₀.decode κ (s_false.drop (κ + 1)) c₀

private theorem isPPT_badDecPRGAdv
    (F : ConstrainedPRF) (G : List Bool → List Bool) (prgLen : ℕ → ℕ) (hPRG : PRG G prgLen)
    (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) :
    IsPPT encBool (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) := by
  let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
  let encIn := encPair encUnary encBits
  have hinv : ComputableInPolyTime (fun p : ℕ × List Bool => invertStrictMono F.outLen p.1)
      encIn (encOption encUnary) :=
    (computableInPolyTime_invertStrictMono F.outLen_polyTime).comp
      (ComputableInPolyTime.fst encUnary encBits)
  have hisSome : ComputableInPolyTime
      (fun p : ℕ × List Bool => (invertStrictMono F.outLen p.1).isSome) encIn encBool :=
    ComputableInPolyTime.optionIsSome hinv
  have hgetK : ComputableInPolyTime
      (fun p : ℕ × List Bool => (invertStrictMono F.outLen p.1).getD 0) encIn encUnary :=
    ComputableInPolyTime.optionGetDWithInput hinv (ComputableInPolyTime.const 0)
  have hgen : IsPPTOn encIn encBits
      (fun p : ℕ × List Bool => F.gen ((invertStrictMono F.outLen p.1).getD 0)) :=
    F.gen_ppt.preprocess hgetK
  let enc1 := encPair encIn encBits
  have hsc0 : IsPPTOn enc1 encBits
      (fun q : (ℕ × List Bool) × List Bool =>
        let κ := (invertStrictMono F.outLen q.1.1).getD 0
        P₀.encode κ ((P.gen κ (G (F.eval κ q.2 [true]))).drop (κ + 1))) := by
    have hqκ : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool =>
        (invertStrictMono F.outLen q.1.1).getD 0) enc1 encUnary :=
      hgetK.comp (ComputableInPolyTime.fst encIn encBits)
    have hqκ1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool =>
        (invertStrictMono F.outLen q.1.1).getD 0 + 1) enc1 encUnary :=
      ComputableInPolyTime.unary_add.comp (hqκ.prod (ComputableInPolyTime.const 1))
    have hqmsk : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2)
        enc1 encBits := ComputableInPolyTime.snd encIn encBits
    have hev := F.eval_polyTime.comp (hqκ.prod (hqmsk.prod (ComputableInPolyTime.const [true])))
    have hst := P.gen_polyTime.comp (hqκ.prod (hPRG.polyTime.comp hev))
    have hdrop := ComputableInPolyTime.bitsDropWithInput hst hqκ1
    exact P₀.encode_ppt.preprocess (hqκ.prod hdrop)
  let enc2 := encPair enc1 encBits
  have hdec : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × List Bool) × List Bool =>
        let κ := (invertStrictMono F.outLen z.1.1.1).getD 0
        P₀.decode κ ((P.gen κ z.1.1.2).drop (κ + 1)) z.2)
      enc2 encBool := by
    have hzκ : ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool) × List Bool =>
        (invertStrictMono F.outLen z.1.1.1).getD 0) enc2 encUnary :=
      hgetK.comp ((ComputableInPolyTime.fst encIn encBits).comp
        (ComputableInPolyTime.fst enc1 encBits))
    have hzκ1 : ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool) × List Bool =>
        (invertStrictMono F.outLen z.1.1.1).getD 0 + 1) enc2 encUnary :=
      ComputableInPolyTime.unary_add.comp (hzκ.prod (ComputableInPolyTime.const 1))
    have hzseed : ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool) × List Bool =>
        z.1.1.2) enc2 encBits := by dsimp only [enc2, enc1, encIn]; polytime
    have hzc0 : ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool) × List Bool => z.2)
        enc2 encBits := ComputableInPolyTime.snd enc1 encBits
    have hsf := P.gen_polyTime.comp (hzκ.prod hzseed)
    have hdrop := ComputableInPolyTime.bitsDropWithInput hsf hzκ1
    exact P₀.decode_polyTime.comp (hzκ.prod (hdrop.prod hzc0))
  have hsome : IsPPTOn encIn encBool
      (fun p : ℕ × List Bool => do
        let κ := (invertStrictMono F.outLen p.1).getD 0
        let msk ← F.gen κ
        let c₀ ← P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))
        return P₀.decode κ ((P.gen κ p.2).drop (κ + 1)) c₀) :=
    hgen.bind_with (hsc0.bind_with hdec.isPPTOn)
  have hite := IsPPTOn.cond hisSome hsome (ComputableInPolyTime.const false).isPPTOn
  dsimp only [IsPPT, encIn] at hite ⊢
  convert hite using 1
  funext ⟨m, seed⟩
  dsimp only [badDecPRGAdv]
  cases invertStrictMono F.outLen m <;> rfl

/-- `badDecGame` outputs `true` with negligible probability under `F.IsAdaptiveSecure`, `PRG G`,
`StrictMono F.outLen`, and `P₀.IsSound`. -/
private lemma badDecGame_negligible
    (F : ConstrainedPRF) (hAdapt : F.IsAdaptiveSecure)
    (hIn : ∀ κ, F.inLen κ = 1) (hOutMono : StrictMono F.outLen)
    (G : List Bool → List Bool) (prgLen : ℕ → ℕ) (hPRG : PRG G prgLen)
    (P₀ : SecretKeyPRC) (hP₀Sound : P₀.IsSound)
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Rand : ∀ κ, P₀.randLen κ + (κ + 1) = prgLen (F.outLen κ))
    (F_prf : List Bool → List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) :
    Negligible fun κ =>
      Game.succProbability (ProbComp.eval (badDecGame F G P₀ F_prf G₁ hPRF hG₁ hP₀Code κ)) := by
  let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
  have hcprf := hAdapt (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code)
    (isOraclePPT_badDecCPRFAdv F G prgLen hPRG P₀ F_prf G₁ hPRF hG₁ hP₀Code)
  have hprg := negligible_comp_strictMono
    (hPRG.indistinguishable (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code)
      (isPPT_badDecPRGAdv F G prgLen hPRG P₀ F_prf G₁ hPRF hG₁ hP₀Code)) hOutMono
  rcases hP₀Sound with ⟨ε_s, hε_s, hs_bound⟩
  -- Identify `F.adaptiveGame false/true` and `distinguishingGame` on `badDecPRGAdv`.
  have hcprf_false : ∀ κ,
      ProbComp.eval (F.adaptiveGame false (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ) =
      ProbComp.eval (badDecGame F G P₀ F_prf G₁ hPRF hG₁ hP₀Code κ) := by
    intro κ
    simp only [ConstrainedPRF.eval_adaptiveGame, badDecCPRFAdv, badDecGame, pmf_norm,
      eval_run_interpret_probComp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
    have hq1 : ProbComp.eval (F.adaptiveHandler κ msk false (CPRFOp.eval, [true]) CPRFState.init) =
        PMF.pure (F.eval κ msk [true], { CPRFState.init with queried := [[true]] }) := by
      rw [ConstrainedPRF.adaptiveHandler_eval]
      simp [hIn κ, pmf_norm]
    have hq2 : ProbComp.eval (F.adaptiveHandler κ msk false (CPRFOp.challenge, [false])
        { CPRFState.init with queried := [[true]] }) =
        PMF.pure (F.eval κ msk [false],
          { queried := [[true]], constrained := none, challenged := some [false] }) := by
      rw [ConstrainedPRF.adaptiveHandler_challenge]
      simp [hIn κ, pmf_norm]
    have hl1 : (F.eval κ msk [true]).length = F.outLen κ :=
      F.eval_length κ msk [true] (by simp [hIn κ])
    have hl2 : (F.eval κ msk [false]).length = F.outLen κ :=
      F.eval_length κ msk [false] (by simp [hIn κ])
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq,
      Function.comp_def, StateT.run, hq1, hq2,
      List.take_of_length_le (le_of_eq hl1), List.take_of_length_le (le_of_eq hl2)]
  have hcprf_true : ∀ κ,
      ProbComp.eval (F.adaptiveGame true (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ) =
      distinguishingGame (generatorEnsemble G (F.outLen κ))
        (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ)) := by
    intro κ
    simp only [ConstrainedPRF.eval_adaptiveGame, badDecCPRFAdv, distinguishingGame_eq_bind,
      generatorEnsemble, badDecPRGAdv, invertStrictMono_apply hOutMono κ, pmf_norm,
      eval_run_interpret_probComp, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
    have hq1 : ProbComp.eval (F.adaptiveHandler κ msk true (CPRFOp.eval, [true]) CPRFState.init) =
        PMF.pure (F.eval κ msk [true], { CPRFState.init with queried := [[true]] }) := by
      rw [ConstrainedPRF.adaptiveHandler_eval]
      simp [hIn κ, pmf_norm]
    have hq2 : ProbComp.eval (F.adaptiveHandler κ msk true (CPRFOp.challenge, [false])
        { CPRFState.init with queried := [[true]] }) =
        (BitString.uniformList (F.outLen κ)).map fun y =>
          (y, { queried := [[true]], constrained := none, challenged := some [false] }) := by
      rw [ConstrainedPRF.adaptiveHandler_challenge]
      simp [hIn κ, pmf_norm, BitString.eval_sampleList, PMF.map]
    have hl1 : (F.eval κ msk [true]).length = F.outLen κ :=
      F.eval_length κ msk [true] (by simp [hIn κ])
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq,
      Function.comp_def, StateT.run, hq1, hq2, List.take_of_length_le (le_of_eq hl1)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have hyl : y.length = F.outLen κ := BitString.length_of_mem_support_uniformList hy
    rw [List.take_of_length_le (le_of_eq hyl)]
  have hideal_le : ∀ κ,
      Game.succProbability (distinguishingGame (BitString.uniformList (prgLen (F.outLen κ)))
        (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ))) ≤ ε_s κ := by
    intro κ
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
    simp only [distinguishingGame_eq_bind, badDecPRGAdv, invertStrictMono_apply hOutMono κ,
      pmf_norm]
    rw [PMF.bind_comm]
    calc
      (((F.gen κ).eval.bind fun msk =>
          (BitString.uniformList (prgLen (F.outLen κ))).bind fun seed =>
            (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval.bind fun c₀ =>
              PMF.pure (P₀.decode κ ((P.gen κ seed).drop (κ + 1)) c₀)) true)
          = ((F.gen κ).eval.bind fun msk =>
              (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval.bind fun c₀ =>
                (BitString.uniformList (prgLen (F.outLen κ))).map fun seed =>
                  P₀.decode κ ((P.gen κ seed).drop (κ + 1)) c₀) true := by
            congr 1
            refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
            rw [PMF.bind_comm]
            rfl
      _ ≤ (ε_s κ : ℝ≥0∞) := by
            simp only [PMF.bind_apply]
            have hseed_eq (c₀ : List Bool) :
                ((BitString.uniformList (prgLen (F.outLen κ))).map fun seed =>
                  P₀.decode κ ((P.gen κ seed).drop (κ + 1)) c₀) =
                (ProbComp.eval (P₀.genKey κ)).map fun sk₀ => P₀.decode κ sk₀ c₀ := by
              rw [← hP₀Rand κ, BitString.uniformList_add (P₀.randLen κ) (κ + 1), PMF.map_bind]
              simp only [SecretKeyPRC.eval_genKey, PMF.map, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun s₀ hs₀ => ?_
              have hs0len : s₀.length = P₀.randLen κ :=
                BitString.length_of_mem_support_uniformList hs₀
              have hconst : ∀ km,
                  P₀.decode κ ((P.gen κ (s₀ ++ km)).drop (κ + 1)) c₀ =
                  P₀.decode κ (P₀.gen κ s₀) c₀ := fun km => by
                have htake : (s₀ ++ km).take (P₀.randLen κ) = s₀ := by
                  rw [List.take_append_of_le_length (le_of_eq hs0len.symm),
                    List.take_of_length_le (le_of_eq hs0len)]
                have hpadlen : (padOrTake (κ + 1) ((s₀ ++ km).drop (P₀.randLen κ))).length =
                    κ + 1 := padOrTake_length (κ + 1) _
                have hdrop : (padOrTake (κ + 1) ((s₀ ++ km).drop (P₀.randLen κ)) ++
                    P₀.gen κ ((s₀ ++ km).take (P₀.randLen κ))).drop (κ + 1) = P₀.gen κ s₀ := by
                  rw [List.drop_append_of_le_length (le_of_eq hpadlen.symm),
                    List.drop_eq_nil_of_le (le_of_eq hpadlen), List.nil_append, htake]
                simp only [P, robCxPRC_gen, hdrop]
              simp only [hconst, PMF.bind_const]
            calc
              ∑' msk, (F.gen κ).eval msk *
                  ∑' c₀, (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval c₀ *
                    ((BitString.uniformList (prgLen (F.outLen κ))).map fun seed =>
                      P₀.decode κ ((P.gen κ seed).drop (κ + 1)) c₀) true
                  ≤ ∑' msk, (F.gen κ).eval msk *
                      ∑' c₀, (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval
                        c₀ * (ε_s κ : ℝ≥0∞) := by
                    refine tsum_le_tsum fun msk => mul_le_mul_of_nonneg_left
                      (tsum_le_tsum fun c₀ => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
                    rw [hseed_eq c₀, ← Game.coe_succProbability_ennreal]
                    exact ENNReal.coe_le_coe.mpr (hs_bound κ c₀)
              _ = (ε_s κ : ℝ≥0∞) := by
                    simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine negligible_of_le ((hcprf.add hprg).add hε_s) fun κ => ?_
  have h1 : Game.succProbability (ProbComp.eval (badDecGame F G P₀ F_prf G₁ hPRF hG₁ hP₀Code κ)) ≤
      Game.advantage
        (ProbComp.eval (F.adaptiveGame false (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ))
        (ProbComp.eval (F.adaptiveGame true (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ)) +
      Game.succProbability
        (ProbComp.eval
          (F.adaptiveGame true (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ)) := by
    rw [hcprf_false κ, Game.advantage, NNReal.nndist_eq]
    exact le_trans le_tsub_add (add_le_add (le_max_left _ _) le_rfl)
  have h2 : Game.succProbability
        (ProbComp.eval (F.adaptiveGame true (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ)) ≤
      Game.advantage
        (distinguishingGame (generatorEnsemble G (F.outLen κ))
          (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ)))
        (distinguishingGame (BitString.uniformList (prgLen (F.outLen κ)))
          (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ))) +
      Game.succProbability
        (distinguishingGame (BitString.uniformList (prgLen (F.outLen κ)))
          (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ))) := by
    rw [hcprf_true κ, Game.advantage, NNReal.nndist_eq]
    exact le_trans le_tsub_add (add_le_add (le_max_left _ _) le_rfl)
  calc
    Game.succProbability (ProbComp.eval (badDecGame F G P₀ F_prf G₁ hPRF hG₁ hP₀Code κ))
        ≤ Game.advantage
            (ProbComp.eval
              (F.adaptiveGame false (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ))
            (ProbComp.eval
              (F.adaptiveGame true (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ)) +
          (Game.advantage
            (distinguishingGame (generatorEnsemble G (F.outLen κ))
              (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ)))
            (distinguishingGame (BitString.uniformList (prgLen (F.outLen κ)))
              (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ))) +
           Game.succProbability
            (distinguishingGame (BitString.uniformList (prgLen (F.outLen κ)))
              (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ)))) :=
          h1.trans (add_le_add le_rfl h2)
    _ ≤ Game.advantage
          (ProbComp.eval
            (F.adaptiveGame false (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ))
          (ProbComp.eval
            (F.adaptiveGame true (badDecCPRFAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ)) +
        (Game.advantage
          (distinguishingGame (generatorEnsemble G (F.outLen κ))
            (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ)))
          (distinguishingGame (BitString.uniformList (prgLen (F.outLen κ)))
            (badDecPRGAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code (F.outLen κ))) + ε_s κ) :=
          add_le_add le_rfl (add_le_add le_rfl (hideal_le κ))
    _ = _ := by simp only [Pi.add_apply]; ring

/-! ### Unfolding `fullRobustGame` and deterministic win condition for `robCxAttackAdv` -/

private lemma eval_fullRobustGame_robCxAttack
    (F : ConstrainedPRF) (hIn : ∀ κ, F.inLen κ = 1)
    (fAuth : ℕ → List Bool)
    (G : List Bool → List Bool) (prgLen : ℕ → ℕ) (hPRG : PRG G prgLen)
    (P₀ : SecretKeyPRC)
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Rand : ∀ κ, P₀.randLen κ + (κ + 1) = prgLen (F.outLen κ))
    (F_prf : List Bool → List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (κ : ℕ) :
    let K := robCxComponents F hIn G prgLen hPRG P₀ hP₀Code hP₀Rand F_prf hPRF G₁ hG₁
    let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
    ProbComp.eval
      ((abWatermarkScheme K).fullRobustGame K.classifier K.cprf.evalPolicy (1 / 16) fAuth
        (robCxAttackAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code) κ) =
    (F.gen κ).eval.bind fun msk =>
      (F.constrain κ msk (fAuth κ)).eval.bind fun dk =>
        (robCxModel.sample κ []).eval.bind fun out' =>
          let x := (robCxClassifier G₁ hG₁).classify κ out'
          let s := P.gen κ (G (F.eval κ msk x))
          (BitString.uniformList (κ + 1)).bind fun r =>
            (P₀.encode κ (s.drop (κ + 1))).eval.bind fun c₀ =>
              let c := r ++ G₁ (F_prf (padOrTake (κ + 1) s) r) ++ c₀
              let s_auth := P.gen κ (G (F.ceval κ dk [true]))
              let w := F_prf (padOrTake (κ + 1) s_auth) (padOrTake (κ + 1) c)
              let outStar := w ++ c.drop (κ + 1)
              PMF.pure (decide (
                F.evalPolicy κ (fAuth κ) ((robCxClassifier G₁ hG₁).classify κ outStar) = false ∧
                relHammingDistSet outStar [c] < ENNReal.ofReal ((1 / 16 : ℚ) : ℝ) ∧
                K.masterDetect κ msk outStar = false)) := by
  intro K P
  have hsetup : (abWatermarkScheme K).setup κ = F.gen κ := rfl
  have hissue (msk : List Bool) : (abWatermarkScheme K).issue κ msk (fAuth κ) =
      F.constrain κ msk (fAuth κ) := rfl
  have hgen (msk : List Bool) :
      ProbComp.eval ((abWatermarkScheme K).fullRobustHandler κ msk ((), []) []) =
      (robCxModel.sample κ []).eval.bind fun out' =>
        let x := (robCxClassifier G₁ hG₁).classify κ out'
        let s := P.gen κ (G (F.eval κ msk x))
        (BitString.uniformList (κ + 1)).bind fun r =>
          (P₀.encode κ (s.drop (κ + 1))).eval.bind fun c₀ =>
            let c := r ++ G₁ (F_prf (padOrTake (κ + 1) s) r) ++ c₀
            PMF.pure (encList encBool (padOrTake (33 * (κ + 1)) c),
              [padOrTake (33 * (κ + 1)) c]) := by
    simp only [ABWatermarkingScheme.eval_fullRobustHandler,
      ConstructionComponents.toScheme_generate, ConstructionComponents.eval_generate,
      ConstructionComponents.eval_generateWithAttr, K, robCxComponents, robCxModel_run, P,
      eval_robCxPRC_encode, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, PMF.bind_bind, Function.comp_def]
  simp only [ABWatermarkingScheme.eval_fullRobustGame, hsetup, hissue,
    eval_run_interpret_probComp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun msk _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun dk _ => ?_
  simp only [robCxAttackAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, StateT.run, hgen msk,
    PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map, id_eq]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun out' _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hrlen : r.length = κ + 1 := BitString.length_of_mem_support_uniformList hr
  refine Probability.PMF.bind_congr_on_support _ _ _ fun c₀ hc₀ => ?_
  have hc₀len : c₀.length = 16 * (κ + 1) := (P₀.encode_length κ _ c₀ hc₀).trans (hP₀Code κ)
  set s := P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out')))
  set c := r ++ G₁ (F_prf (padOrTake (κ + 1) s) r) ++ c₀
  have hclen : c.length = 33 * (κ + 1) := by
    have hkm := padOrTake_length (κ + 1) s
    have hw : (F_prf (padOrTake (κ + 1) s) r).length = κ + 1 := by
      have h := hPRF.length_eq (padOrTake (κ + 1) s) r (by simp [hkm, hrlen])
      simpa [hkm] using h
    have hv : (G₁ (F_prf (padOrTake (κ + 1) s) r)).length = 16 * (κ + 1) := by
      rw [hG₁.length_eq, hw]; simp
    simp only [c, List.length_append, hrlen, hv, hc₀len]; omega
  have hpad_c : padOrTake (33 * (κ + 1)) c = c := padOrTake_of_length_eq hclen
  have hlen_enc : (encList encBool c).length = 99 * (κ + 1) := by
    rw [length_encList_encBool, hclen]; omega
  have hunf :
      unframeBoolList (33 * (κ + 1)) (List.take (99 * (κ + 1)) (encList encBool c)) = c := by
    rw [List.take_of_length_le (le_of_eq hlen_enc), ← hclen, unframeBoolList_encList]
  simp only [hpad_c, hunf]
  rfl

private lemma robCxAttack_win_det
    (F : ConstrainedPRF) (hIn : ∀ κ, F.inLen κ = 1)
    (fAuth : ℕ → List Bool)
    (hfAuth_false : ∀ κ, F.evalPolicy κ (fAuth κ) [false] = false)
    (G : List Bool → List Bool) (prgLen : ℕ → ℕ) (hPRG : PRG G prgLen)
    (P₀ : SecretKeyPRC)
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Rand : ∀ κ, P₀.randLen κ + (κ + 1) = prgLen (F.outLen κ))
    (F_prf : List Bool → List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (κ : ℕ) (msk dk out' r c₀ : List Bool)
    (hrlen : r.length = κ + 1) (hc₀len : c₀.length = 16 * (κ + 1))
    (hnotE1 : (robCxClassifier G₁ hG₁).classify κ out' ≠ [false])
    (hnotE2 : F.ceval κ dk [true] = F.eval κ msk [true])
    (hnotE3 : P₀.decode κ (((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).gen κ
      (G (F.eval κ msk [false]))).drop (κ + 1)) c₀ = false) :
    let K := robCxComponents F hIn G prgLen hPRG P₀ hP₀Code hP₀Rand F_prf hPRF G₁ hG₁
    let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
    let s := P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out')))
    let c := r ++ G₁ (F_prf (padOrTake (κ + 1) s) r) ++ c₀
    let s_auth := P.gen κ (G (F.ceval κ dk [true]))
    let w := F_prf (padOrTake (κ + 1) s_auth) (padOrTake (κ + 1) c)
    let outStar := w ++ c.drop (κ + 1)
    F.evalPolicy κ (fAuth κ) ((robCxClassifier G₁ hG₁).classify κ outStar) = false ∧
    relHammingDistSet outStar [c] < ENNReal.ofReal ((1 / 16 : ℚ) : ℝ) ∧
    K.masterDetect κ msk outStar = false := by
  intro K P
  have hx_true : (robCxClassifier G₁ hG₁).classify κ out' = [true] := by
    rw [robCxClassifier_classify_eq_true_iff]
    exact fun h => hnotE1 ((robCxClassifier_classify_eq_false_iff G₁ hG₁ κ out').mpr h)
  dsimp only
  rw [hx_true, hnotE2]
  set s := P.gen κ (G (F.eval κ msk [true]))
  set km := padOrTake (κ + 1) s
  have hkmlen : km.length = κ + 1 := padOrTake_length (κ + 1) s
  set w₀ := F_prf km r with hw0_def
  have hw0len : w₀.length = κ + 1 := by
    have h := hPRF.length_eq km r (by simp [hkmlen, hrlen])
    simpa [hkmlen] using h
  have hvlen : (G₁ w₀).length = 16 * (κ + 1) := by rw [hG₁.length_eq, hw0len]; simp
  have hpad_c : padOrTake (κ + 1) (r ++ G₁ w₀ ++ c₀) = r := by
    rw [List.append_assoc, padOrTake_append_left hrlen]
  have hdrop_c : (r ++ G₁ w₀ ++ c₀).drop (κ + 1) = G₁ w₀ ++ c₀ := by
    rw [List.append_assoc, List.drop_append_of_le_length (le_of_eq hrlen.symm),
      List.drop_eq_nil_of_le (le_of_eq hrlen), List.nil_append]
  rw [hpad_c, hdrop_c, ← hw0_def]
  have hclass_star : (robCxClassifier G₁ hG₁).classify κ (w₀ ++ (G₁ w₀ ++ c₀)) = [false] := by
    rw [robCxClassifier_classify_eq_false_iff, padOrTake_append_left hw0len,
      List.drop_append_of_le_length (le_of_eq hw0len.symm),
      List.drop_eq_nil_of_le (le_of_eq hw0len), List.nil_append,
      padOrTake_append_left hvlen]
  refine ⟨?_, ?_, ?_⟩
  · rw [hclass_star]; exact hfAuth_false κ
  · rw [relHammingDistSet_lt_iff]
    refine ⟨r ++ G₁ w₀ ++ c₀, List.mem_singleton_self _, ?_⟩
    rw [← relHammingDistLtBool_eq_true_iff _ _ (by norm_num),
      relHammingDistLtBool_eq_true_iff_countDiff]
    have hl1 : (w₀ ++ (G₁ w₀ ++ c₀)).length = 33 * (κ + 1) := by
      simp only [List.length_append, hw0len, hvlen, hc₀len]; omega
    have hl2 : (r ++ G₁ w₀ ++ c₀).length = 33 * (κ + 1) := by
      simp only [List.length_append, hrlen, hvlen, hc₀len]; omega
    refine ⟨hl1.trans hl2.symm, Or.inr ?_⟩
    have hd16 : ((1 / 16 : ℚ).den) = 16 := by norm_num
    have hn16 : ((1 / 16 : ℚ).num.toNat) = 1 := by norm_num
    rw [hd16, hn16, hl1, List.append_assoc,
      countDiff_append_of_length_eq (hw0len.trans hrlen.symm), countDiff_self, Nat.add_zero]
    have hcd := countDiff_le_length_left w₀ r
    omega
  · simp only [ConstructionComponents.masterDetect_eq_prc_decode, K, robCxComponents,
      witnessRandRecover_recover, hclass_star, robCxPRC_decode]
    have hdrop17 : (w₀ ++ (G₁ w₀ ++ c₀)).drop (17 * (κ + 1)) = c₀ := by
      rw [← List.append_assoc]
      have hpref : (w₀ ++ G₁ w₀).length = 17 * (κ + 1) := by
        simp only [List.length_append, hw0len, hvlen]; omega
      rw [List.drop_append_of_le_length (le_of_eq hpref.symm),
        List.drop_eq_nil_of_le (le_of_eq hpref), List.nil_append]
    simpa only [P, hdrop17] using hnotE3

/-! ### Main counterexample theorem -/

private example : ∀ n : ℕ, n < (if n = 0 then 1 else 16 * n) := fun n => by
  split_ifs <;> omega

/-- **Counterexample to Literal Full Adaptive Robustness of Construction 1 (Formalization Note 2)**:
Given standard cryptographic primitives (correct, adaptively secure 1-bit CPRF `F` with a valid
distinguishing policy `fAuth`, PRG `G`, `1/3`-adaptively robust pseudorandom sound PRC `P₀`, PRF
`F_prf`, and PRG `G₁` with stretch `m ↦ if m = 0 then 1 else 16 * m`), `robCxComponents` satisfies
**every** hypothesis of Lemma 16 and Theorem 12 (`thm_main_theorem`) at `δ = 1 / 16`
(`2 * δ = 1 / 8`), yet Construction 1 fails literal Definition 9
`ABWatermarkingScheme.IsFullAdaptiveRobust` (`main.tex:548–566`). -/
theorem fullAdaptiveRobustness_counterexample
    (F : ConstrainedPRF)
    (hCorrect : F.IsCorrect)
    (hAdapt : F.IsAdaptiveSecure)
    (hIn : ∀ κ, F.inLen κ = 1)
    (hOutMono : StrictMono F.outLen)
    (fAuth : ℕ → List Bool)
    (hfAuth_pt : ComputableInPolyTime fAuth encUnary encBits)
    (hfAuth_val : ∀ κ, F.validPolicy κ (fAuth κ) = true)
    (hfAuth_true : ∀ κ, F.evalPolicy κ (fAuth κ) [true] = true)
    (hfAuth_false : ∀ κ, F.evalPolicy κ (fAuth κ) [false] = false)
    (G : List Bool → List Bool) (prgLen : ℕ → ℕ) (hPRG : PRG G prgLen)
    (P₀ : SecretKeyPRC)
    (hP₀Pseudo : P₀.IsPseudorandom)
    (hP₀Sound : P₀.IsSound)
    (hP₀Rob : P₀.IsAdaptiveRobust (1 / 3))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Rand : ∀ κ, P₀.randLen κ + (κ + 1) = prgLen (F.outLen κ))
    (F_prf : List Bool → List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) :
    ∃ (K : ConstructionComponents encBool) (η ε_adv : ℕ → ℝ≥0),
      K.cprf = F ∧ K.prg = G ∧ K.prgLen = prgLen ∧
      K.cprf.IsCorrect ∧
      K.cprf.IsAdaptiveSecure ∧
      PRG K.prg K.prgLen ∧
      StrictMono K.cprf.outLen ∧
      K.prc.IsPseudorandom ∧
      K.prc.IsSound ∧
      K.prc.IsAdaptiveRobust (2 * (1 / 16 : ℚ)) ∧
      K.model.AdmitsRandRecovery K.randRecover (1 / 16) ∧
      K.classifier.IsConsistent K.model η ∧
      Negligible (fun κ => 1 - η κ) ∧
      K.classifier.IsAdaptiveAdversariallyRobust K.model (1 / 16) ε_adv ∧
      Negligible ε_adv ∧
      ¬ (abWatermarkScheme K).IsFullAdaptiveRobust K.classifier
          K.cprf.validPolicy K.cprf.evalPolicy (1 / 16) := by
  let K := robCxComponents F hIn G prgLen hPRG P₀ hP₀Code hP₀Rand F_prf hPRF G₁ hG₁
  let η : ℕ → ℝ≥0 := fun κ => 1 - 2 * ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1))
  let ε_adv : ℕ → ℝ≥0 := fun κ => ((8 : ℝ≥0)⁻¹) ^ (κ + 1)
  have hCons := robCxClassifier_isConsistent G₁ hG₁
  have hAdvRob := robCxClassifier_isAdaptiveAdversariallyRobust G₁ hG₁
  have h2d : (2 * (1 / 16 : ℚ)) = (1 / 8 : ℚ) := by norm_num
  refine ⟨K, η, ε_adv, rfl, rfl, rfl, hCorrect, hAdapt, hPRG, hOutMono,
    robCxPRC_isPseudorandom P₀ F_prf G₁ hPRF hG₁ hP₀Code hP₀Pseudo,
    robCxPRC_isSound P₀ F_prf G₁ hPRF hG₁ hP₀Code hP₀Sound,
    h2d ▸ robCxPRC_isAdaptiveRobust P₀ F_prf G₁ hPRF hG₁ hP₀Code hP₀Rob,
    robCxModel_admitsRandRecovery,
    hCons.1, hCons.2, hAdvRob.1, hAdvRob.2, ?_⟩
  intro hFullRob
  let adv := robCxAttackAdv F G P₀ F_prf G₁ hPRF hG₁ hP₀Code
  have hWinNeg : Negligible fun κ =>
      Game.succProbability (ProbComp.eval
        ((abWatermarkScheme K).fullRobustGame K.classifier K.cprf.evalPolicy
          (1 / 16) fAuth adv κ)) :=
    hFullRob fAuth hfAuth_pt hfAuth_val adv
      (isOraclePPT_robCxAttackAdv F G prgLen hPRG P₀ F_prf G₁ hPRF hG₁ hP₀Code)
  -- Show failure probability of `fullRobustGame` is bounded by `E1 + E2 + E3` (negligible).
  let pE1 (κ : ℕ) : ℝ≥0 := ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1))
  let pE2 (κ : ℕ) : ℝ≥0 := Game.succProbability (ProbComp.eval
    (F.correctnessFailGame κ (fAuth κ) [true]))
  let pE3 (κ : ℕ) : ℝ≥0 := Game.succProbability (ProbComp.eval
    (badDecGame F G P₀ F_prf G₁ hPRF hG₁ hP₀Code κ))
  have hE1_neg : Negligible pE1 := by
    have hg := negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
    refine negligible_of_le hg fun κ => ?_
    exact pow_le_pow_of_le_one zero_le (by norm_num) (by omega)
  have hE2_neg : Negligible pE2 :=
    hCorrect fAuth (fun _ => [true]) hfAuth_val (fun κ => by simp [hIn κ]) hfAuth_true
  have hE3_neg : Negligible pE3 :=
    badDecGame_negligible F hAdapt hIn hOutMono G prgLen hPRG P₀ hP₀Sound hP₀Code hP₀Rand
      F_prf hPRF G₁ hG₁
  have hFail_le : ∀ κ,
      ProbComp.eval
        ((abWatermarkScheme K).fullRobustGame K.classifier K.cprf.evalPolicy
          (1 / 16) fAuth adv κ) false ≤ ↑(pE1 κ + pE2 κ + pE3 κ) := by
    intro κ
    let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
    have hgame := eval_fullRobustGame_robCxAttack F hIn fAuth G prgLen hPRG P₀ hP₀Code hP₀Rand
      F_prf hPRF G₁ hG₁ κ
    -- Union bound `Pr[false] ≤ pE1 + pE2 + pE3`.
    rw [hgame]
    let indE1 (out' : List Bool) : ℝ≥0∞ :=
      if (robCxClassifier G₁ hG₁).classify κ out' = [false] then 1 else 0
    let indE2 (msk dk : List Bool) : ℝ≥0∞ :=
      if F.ceval κ dk [true] ≠ F.eval κ msk [true] then 1 else 0
    let indE3 (msk c₀ : List Bool) : ℝ≥0∞ :=
      if P₀.decode κ ((P.gen κ (G (F.eval κ msk [false]))).drop (κ + 1)) c₀ = true then 1 else 0
    have hsumE1 : (∑' out', (robCxModel.sample κ []).eval out' * indE1 out') = (pE1 κ : ℝ≥0∞) := by
      have h := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (robCxClassifier_prob_false G₁ hG₁ κ [])
      rw [Game.coe_succProbability_ennreal, PMF.map_apply] at h
      rw [← h]
      refine tsum_congr fun out' => ?_
      dsimp only [indE1]
      by_cases hc : (robCxClassifier G₁ hG₁).classify κ out' = [false]
      · simp [hc]
      · simp [hc]
    have hsumE2 : (∑' msk, (F.gen κ).eval msk * ∑' dk, (F.constrain κ msk (fAuth κ)).eval dk *
        indE2 msk dk) = (pE2 κ : ℝ≥0∞) := by
      have h : (pE2 κ : ℝ≥0∞) = (ProbComp.eval (F.correctnessFailGame κ (fAuth κ) [true])) true :=
        Game.coe_succProbability_ennreal _
      rw [h]
      simp only [ConstrainedPRF.eval_correctnessFailGame, PMF.bind_apply, PMF.map_apply, indE2]
      refine tsum_congr fun msk => congrArg ((F.gen κ).eval msk * ·) (tsum_congr fun dk => ?_)
      by_cases hne : F.ceval κ dk [true] ≠ F.eval κ msk [true]
      · simp [hne, hne.symm]
      · push Not at hne; simp [hne]
    have hsumE3 : (∑' msk, (F.gen κ).eval msk *
        ∑' c₀, (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval c₀ *
          indE3 msk c₀) = (pE3 κ : ℝ≥0∞) := by
      have h : (pE3 κ : ℝ≥0∞) =
          (ProbComp.eval (badDecGame F G P₀ F_prf G₁ hPRF hG₁ hP₀Code κ)) true :=
        Game.coe_succProbability_ennreal _
      rw [h]
      simp only [badDecGame, pmf_norm, PMF.bind_apply, PMF.pure_apply, indE3, P]
      refine tsum_congr fun msk => congrArg ((F.gen κ).eval msk * ·) (tsum_congr fun c₀ => ?_)
      cases P₀.decode κ (((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).gen κ
          (G (F.eval κ msk [false]))).drop (κ + 1)) c₀ <;> simp
    simp only [PMF.bind_apply]
    have hpmf_le1 (d : PMF (List Bool)) (p : List Bool → Bool) :
        (∑' x, d x * (PMF.pure (p x)) false) ≤ 1 := by
      calc
        _ ≤ ∑' x, d x * 1 :=
          tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
        _ = 1 := by simp [PMF.tsum_coe]
    -- Bound each outcome inside the 5-fold expectation by `indE1 out' + indE2 msk dk + ...`.
    have hinner_bound (msk dk out' : List Bool) :
        (∑' r, BitString.uniformList (κ + 1) r *
          ∑' c₀, (P₀.encode κ ((P.gen κ (G (F.eval κ msk
            ((robCxClassifier G₁ hG₁).classify κ out')))).drop (κ + 1))).eval c₀ *
            (PMF.pure (decide (
              F.evalPolicy κ (fAuth κ) ((robCxClassifier G₁ hG₁).classify κ
                (F_prf (padOrTake (κ + 1) (P.gen κ (G (F.ceval κ dk [true]))))
                  (padOrTake (κ + 1) (r ++ G₁ (F_prf (padOrTake (κ + 1)
                    (P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out'))))) r) ++
                    c₀)) ++
                (r ++ G₁ (F_prf (padOrTake (κ + 1)
                  (P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out'))))) r) ++
                  c₀).drop (κ + 1))) = false ∧
              relHammingDistSet
                (F_prf (padOrTake (κ + 1) (P.gen κ (G (F.ceval κ dk [true]))))
                  (padOrTake (κ + 1) (r ++ G₁ (F_prf (padOrTake (κ + 1)
                    (P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out'))))) r) ++
                    c₀)) ++
                (r ++ G₁ (F_prf (padOrTake (κ + 1)
                  (P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out'))))) r) ++
                  c₀).drop (κ + 1))
                [r ++ G₁ (F_prf (padOrTake (κ + 1)
                  (P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out'))))) r) ++
                  c₀]
                < ENNReal.ofReal ((1 / 16 : ℚ) : ℝ) ∧
              K.masterDetect κ msk
                (F_prf (padOrTake (κ + 1) (P.gen κ (G (F.ceval κ dk [true]))))
                  (padOrTake (κ + 1) (r ++ G₁ (F_prf (padOrTake (κ + 1)
                    (P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out'))))) r) ++
                    c₀)) ++
                (r ++ G₁ (F_prf (padOrTake (κ + 1)
                  (P.gen κ (G (F.eval κ msk ((robCxClassifier G₁ hG₁).classify κ out'))))) r) ++
                  c₀).drop (κ + 1)) = false))) false) ≤
        indE1 out' + indE2 msk dk +
          ∑' c₀, (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval c₀ *
            indE3 msk c₀ := by
      by_cases h1 : (robCxClassifier G₁ hG₁).classify κ out' = [false]
      · calc
          _ ≤ ∑' r, BitString.uniformList (κ + 1) r * 1 :=
            tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hpmf_le1 _ _) zero_le
          _ = 1 := by simp [PMF.tsum_coe]
          _ = indE1 out' := by simp [indE1, h1]
          _ ≤ _ := le_add_right (le_add_right le_rfl)
      · by_cases h2 : F.ceval κ dk [true] ≠ F.eval κ msk [true]
        · calc
            _ ≤ ∑' r, BitString.uniformList (κ + 1) r * 1 :=
              tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hpmf_le1 _ _) zero_le
            _ = 1 := by simp [PMF.tsum_coe]
            _ = indE2 msk dk := by simp [indE2, h2]
            _ ≤ _ := le_add_right le_add_self
        · push Not at h2
          have hx_true : (robCxClassifier G₁ hG₁).classify κ out' = [true] := by
            rw [robCxClassifier_classify_eq_true_iff]
            exact fun h => h1 ((robCxClassifier_classify_eq_false_iff G₁ hG₁ κ out').mpr h)
          calc
            _ ≤ ∑' r, BitString.uniformList (κ + 1) r *
                  ∑' c₀,
                    (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval c₀ *
                    indE3 msk c₀ := by
              refine tsum_le_tsum fun r => ?_
              by_cases hr : r ∈ (BitString.uniformList (κ + 1)).support
              · have hrlen : r.length = κ + 1 := BitString.length_of_mem_support_uniformList hr
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                rw [hx_true]
                refine tsum_le_tsum fun c₀ => ?_
                by_cases hc₀ : c₀ ∈ (P₀.encode κ
                    ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval.support
                · have hc₀len : c₀.length = 16 * (κ + 1) :=
                    (P₀.encode_length κ _ c₀ hc₀).trans (hP₀Code κ)
                  refine mul_le_mul_of_nonneg_left ?_ zero_le
                  by_cases h3 :
                      P₀.decode κ ((P.gen κ (G (F.eval κ msk [false]))).drop (κ + 1)) c₀ = true
                  · simp only [indE3, h3, ite_true]; exact PMF.coe_le_one _ _
                  · have h3F : P₀.decode κ ((P.gen κ (G (F.eval κ msk [false]))).drop (κ + 1))
                        c₀ = false := Bool.eq_false_iff.mpr h3
                    have hwin := robCxAttack_win_det F hIn fAuth hfAuth_false G prgLen hPRG P₀
                      hP₀Code hP₀Rand F_prf hPRF G₁ hG₁ κ msk dk out' r c₀ hrlen hc₀len h1 h2 h3F
                    simp only [hx_true] at hwin
                    rw [decide_eq_true hwin]
                    simp
                · rw [PMF.mem_support_iff, not_not] at hc₀; simp [hc₀]
              · rw [PMF.mem_support_iff, not_not] at hr; simp [hr]
            _ = ∑' c₀, (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval c₀ *
                  indE3 msk c₀ := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ _ := le_add_self
    calc
      (∑' msk, (F.gen κ).eval msk * ∑' dk, (F.constrain κ msk (fAuth κ)).eval dk *
          ∑' out', (robCxModel.sample κ []).eval out' * _)
          ≤ ∑' msk, (F.gen κ).eval msk * ∑' dk, (F.constrain κ msk (fAuth κ)).eval dk *
              ∑' out', (robCxModel.sample κ []).eval out' *
                (indE1 out' + indE2 msk dk +
                  ∑' c₀,
                    (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval c₀ *
                    indE3 msk c₀) :=
            tsum_le_tsum fun msk => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun dk => mul_le_mul_of_nonneg_left
                (tsum_le_tsum fun out' => mul_le_mul_of_nonneg_left
                  (hinner_bound msk dk out') zero_le) zero_le) zero_le
      _ = (pE1 κ : ℝ≥0∞) + (pE2 κ : ℝ≥0∞) + (pE3 κ : ℝ≥0∞) := by
            have hstep1 (msk dk : List Bool) :
                (∑' out', (robCxModel.sample κ []).eval out' *
                  (indE1 out' + indE2 msk dk +
                    ∑' c₀, (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval
                      c₀ * indE3 msk c₀)) =
                (pE1 κ : ℝ≥0∞) + indE2 msk dk +
                  ∑' c₀,
                    (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval c₀ *
                    indE3 msk c₀ := by
              simp_rw [mul_add]
              rw [tsum_add, tsum_add, hsumE1, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
                PMF.tsum_coe, one_mul, one_mul]
            simp_rw [hstep1, mul_add]
            have hstep2 (msk : List Bool) :
                (∑' dk, ((F.constrain κ msk (fAuth κ)).eval dk * (pE1 κ : ℝ≥0∞) +
                  (F.constrain κ msk (fAuth κ)).eval dk * indE2 msk dk +
                  (F.constrain κ msk (fAuth κ)).eval dk *
                    ∑' c₀, (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval
                      c₀ * indE3 msk c₀)) =
                (pE1 κ : ℝ≥0∞) +
                  (∑' dk, (F.constrain κ msk (fAuth κ)).eval dk * indE2 msk dk) +
                  ∑' c₀,
                    (P₀.encode κ ((P.gen κ (G (F.eval κ msk [true]))).drop (κ + 1))).eval c₀ *
                    indE3 msk c₀ := by
              rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
                PMF.tsum_coe, one_mul, one_mul]
            simp_rw [hstep2, mul_add]
            rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hsumE2, hsumE3]
      _ = ↑(pE1 κ + pE2 κ + pE3 κ) := by push_cast; rfl
  have hOneNeg : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    refine negligible_of_le (hWinNeg.add ((hE1_neg.add hE2_neg).add hE3_neg)) fun κ => ?_
    rw [← ENNReal.coe_le_coe]
    let g := ProbComp.eval ((abWatermarkScheme K).fullRobustGame K.classifier K.cprf.evalPolicy
      (1 / 16) fAuth adv κ)
    have hsum : g true + g false = 1 := by
      simpa [tsum_fintype, Fintype.sum_bool] using PMF.tsum_coe g
    calc
      ((1 : ℝ≥0) : ℝ≥0∞) = g true + g false := by simpa using hsum.symm
      _ ≤ ↑(Game.succProbability g) + ↑(pE1 κ + pE2 κ + pE3 κ) :=
            add_le_add (le_of_eq (Game.coe_succProbability_ennreal g).symm) (hFail_le κ)
      _ = _ := by simp only [g, Pi.add_apply, ENNReal.coe_add]
  rw [negligible_iff] at hOneNeg
  obtain ⟨N, hN⟩ := hOneNeg 0 1 one_pos
  have hlt := hN N le_rfl
  simp at hlt

end Papers.arxiv_2608_03174
