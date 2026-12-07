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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.BitString
public import Papers.arxiv_2608_03174.Hamming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Basic.ENNReal.Real

/-!
# Cryptographic Primitives and Model Abstractions for Attribute-Based Watermarking

Formalizes the preliminary definitions from Section 2 (`main.tex:408–491`) and Appendix A
(`main.tex:709–771`) of Huang–Lee–Raffel–Tang (`arXiv:2608.03174v1`) directly over the uniform
computational cryptography infrastructure of `Cslib` and `CslibFrontier`:

* Generative AI models (`GenerativeModel`, Definition 1, `main.tex:412–415`) and robust
  randomness recovery (`RandRecovery`, `GenerativeModel.AdmitsRandRecovery`, Definition 2,
  `main.tex:424–433`).
* Output classifiers (`OutputClassifier`, Definition 3, `main.tex:438–444`), $\eta$-consistency,
  and both single-prompt and adaptive-prompt $(\delta, \varepsilon)$-adversarial robustness.
* Secret-key pseudorandom error-correcting codes (`SecretKeyPRC`, Definitions 4 and 13,
  `main.tex:452–461, 712–739`) with adaptive robustness, soundness, and pseudorandomness.
* Pseudorandom generators (`PRG`, Definition 5, `main.tex:464–474`), reusing
  `Cslib.Crypto.PseudorandomGenerator` directly, together with strictly monotone parameter
  inversion helpers.
* Constrained pseudorandom functions (`ConstrainedPRF`, Definitions 6 and 14,
  `main.tex:479–491, 744–771`) with correctness, literal pre-challenge-only security
  (`IsPreChallengeSecure`), and standard Boneh–Waters (2013) adaptive security
  (`IsAdaptiveSecure`).

## Main definitions

* `Papers.arxiv_2608_03174.GenerativeModel`, `RandRecovery`, `GenerativeModel.AdmitsRandRecovery`
* `Papers.arxiv_2608_03174.OutputClassifier`, `OutputClassifier.IsConsistent`,
  `OutputClassifier.IsAdversariallyRobust`, `OutputClassifier.IsAdaptiveAdversariallyRobust`
* `Papers.arxiv_2608_03174.SecretKeyPRC`, `SecretKeyPRC.IsAdaptiveRobust`,
  `SecretKeyPRC.IsSound`, `SecretKeyPRC.IsPseudorandom`
* `Papers.arxiv_2608_03174.PRG`
* `Papers.arxiv_2608_03174.CPRFOp`, `ConstrainedPRF`, `ConstrainedPRF.IsCorrect`,
  `ConstrainedPRF.IsPreChallengeSecure`, `ConstrainedPRF.IsAdaptiveSecure`

## Main results

* `Papers.arxiv_2608_03174.GenerativeModel.isPPTOn_sample`: unseeded model sampling is PPT.
* `Papers.arxiv_2608_03174.randRecoveryFailProb_le_of_deterministic`: worst-case deterministic
  channels bound randomized error channels.
* `Papers.arxiv_2608_03174.OutputClassifier.IsAdaptiveAdversariallyRobust.toAdversariallyRobust`:
  adaptive-prompt robustness implies fixed-prompt robustness.
* `Papers.arxiv_2608_03174.SecretKeyPRC.isSound_codeLen_iff_forall_seq`: uniform PRC soundness
  on codeword-length inputs is equivalent to pointwise soundness over all input sequences.
* `Papers.arxiv_2608_03174.negligible_comp_strictMono`, `invertStrictMono`: strictly monotone
  reindexing preserves negligibility and admits polynomial-time unary inversion.
* `Papers.arxiv_2608_03174.ConstrainedPRF.IsAdaptiveSecure.toPreChallengeSecure`: Boneh–Waters
  adaptive CPRF security implies pre-challenge-only security.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Helper lemmas for strictly monotone parameter schedules -/

/-- Reindexing a negligible function along a strictly monotone schedule stays negligible. -/
theorem negligible_comp_strictMono {ε : ℕ → ℝ≥0} {g : ℕ → ℕ}
    (hε : Negligible ε) (hg : StrictMono g) : Negligible (fun κ => ε (g κ)) := by
  rw [negligible_iff] at hε ⊢
  intro k δ hδ
  obtain ⟨m, hm⟩ := hε k δ hδ
  refine ⟨m, fun κ hκ => ?_⟩
  have hge : κ ≤ g κ := hg.id_le κ
  have hpow : (κ : ℝ≥0) ^ k ≤ (g κ : ℝ≥0) ^ k :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hge) k
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_lt (hm (g κ) (hκ.trans hge))

/-- Invert a strictly monotone function `g : ℕ → ℕ` on its range by scanning `0, ..., m`. -/
@[expose] def invertStrictMono (g : ℕ → ℕ) (m : ℕ) : Option ℕ :=
  (List.range (m + 1)).find? fun k => g k == m

theorem invertStrictMono_apply {g : ℕ → ℕ} (hg : StrictMono g) (κ : ℕ) :
    invertStrictMono g (g κ) = some κ := by
  unfold invertStrictMono
  have hmem : κ ∈ List.range (g κ + 1) := List.mem_range.mpr (Nat.lt_succ_of_le (hg.id_le κ))
  have hex : ∃ k ∈ List.range (g κ + 1), (g k == g κ) = true := ⟨κ, hmem, by simp⟩
  obtain ⟨k, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hpred := List.find?_some hfind
  have hk : k = κ := hg.injective (beq_iff_eq.mp hpred)
  rw [hfind, hk]

theorem invertStrictMono_eq_some_iff {g : ℕ → ℕ} (hg : StrictMono g) {m κ : ℕ} :
    invertStrictMono g m = some κ ↔ g κ = m := by
  constructor
  · intro h
    unfold invertStrictMono at h
    have hpred := List.find?_some h
    exact beq_iff_eq.mp hpred
  · rintro rfl
    exact invertStrictMono_apply hg κ

/-- Unary polynomial-time computability of `invertStrictMono g` whenever `g` is poly-time. -/
theorem computableInPolyTime_invertStrictMono {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (invertStrictMono g) encUnary (encOption encUnary) := by
  have hrange : ComputableInPolyTime (fun m : ℕ => List.range (m + 1))
      encUnary (encList encUnary) := by polytime
  have hpred : ComputableInPolyTime (fun p : ℕ × ℕ => g p.2 == p.1)
      (encPair encUnary encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => g p.2) (encPair encUnary encUnary) encUnary :=
      hg.comp (by polytime)
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary := by
      polytime
    exact ComputableInPolyTime.unary_beq h1 h2
  have hid : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by polytime
  exact ComputableInPolyTime.findWith hpred hid hrange

/-! ### Definition 1 & Definition 2: Generative AI Model and Randomness Recovery -/

/-- A generative AI model over output alphabet `Sym` (Definition 1, `main.tex:412–415`):
given security parameter `κ`, prompt `π`, and an explicit `outLen κ`-bit randomness prefix `r`,
`run κ π r` probabilistically generates an output in `Sym^(outLen κ)` (using any additional
internal randomness inside `ProbComp`). -/
structure GenerativeModel {Sym : Type} [DecidableEq Sym] (encSym : Sym ↪ List Bool) where
  /-- Output and randomness-prefix length `n(κ)`. -/
  outLen : ℕ → ℕ
  /-- `outLen` is computable in polynomial time in unary. -/
  outLen_polyTime : ComputableInPolyTime outLen encUnary encUnary
  /-- Output length is positive for every security parameter. -/
  outLen_pos : ∀ κ, 0 < outLen κ
  /-- Seeded generation `Model(π; r)`. -/
  run : ℕ → List Bool → List Bool → ProbComp (List Sym)
  /-- `run` is uniform strict PPT. -/
  run_ppt : IsPPTOn (encPair encUnary (encPair encBits encBits)) (encList encSym)
    fun p => run p.1 p.2.1 p.2.2
  /-- Every generated output has length `outLen κ`. -/
  run_length : ∀ κ prompt r, ∀ out ∈ (ProbComp.eval (run κ prompt r)).support,
    out.length = outLen κ

namespace GenerativeModel

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-- Unseeded model execution `Model(π)`: sample uniform `r ∈ {0, 1}^n` and run `Model(π; r)`. -/
@[expose] noncomputable def sample (M : GenerativeModel encSym) (κ : ℕ)
    (prompt : List Bool) : ProbComp (List Sym) := do
  let r ← BitString.sampleList (M.outLen κ)
  M.run κ prompt r

theorem eval_sample (M : GenerativeModel encSym) (κ : ℕ) (prompt : List Bool) :
    ProbComp.eval (M.sample κ prompt) =
      (BitString.uniformList (M.outLen κ)).bind fun r => ProbComp.eval (M.run κ prompt r) := by
  change ProbComp.eval (BitString.sampleList (M.outLen κ) >>= M.run κ prompt) = _
  simp [pmf_norm, BitString.eval_sampleList]

/-- Unseeded sampling `M.sample` is uniform strict PPT. -/
theorem isPPTOn_sample (M : GenerativeModel encSym) :
    IsPPTOn (encPair encUnary encBits) (encList encSym) fun p => M.sample p.1 p.2 := by
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => M.outLen p.1)
      (encPair encUnary encBits) encUnary := M.outLen_polyTime.comp (by polytime)
  have hprep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => (q.1.1, q.1.2, q.2))
      (encPair (encPair encUnary encBits) encBits)
      (encPair encUnary (encPair encBits encBits)) := by polytime
  have hrun : IsPPTOn (encPair (encPair encUnary encBits) encBits) (encList encSym)
      fun q => M.run q.1.1 q.1.2 q.2 := M.run_ppt.preprocess hprep
  unfold sample
  ppt

/-- Every output sampled from `M.sample κ prompt` has length `M.outLen κ`. -/
theorem sample_length (M : GenerativeModel encSym) (κ : ℕ) (prompt : List Bool)
    {out : List Sym} (hout : out ∈ (ProbComp.eval (M.sample κ prompt)).support) :
    out.length = M.outLen κ := by
  simp only [sample, ProbComp.eval_bind, BitString.eval_sampleList,
    PMF.mem_support_bind_iff] at hout
  obtain ⟨r, _, hrun⟩ := hout
  exact M.run_length κ prompt r out hrun

end GenerativeModel

/-- A deterministic polynomial-time randomness recovery algorithm `RandRecover`
(Definition 2, `main.tex:424–433`). -/
structure RandRecovery {Sym : Type} [DecidableEq Sym] (encSym : Sym ↪ List Bool) where
  /-- Deterministic recovery mapping a (possibly corrupted) output `out' ∈ Sym^n` to `r'`. -/
  recover : ℕ → List Sym → List Bool
  /-- `recover` is computable in deterministic polynomial time. -/
  recover_polyTime : ComputableInPolyTime (fun p => recover p.1 p.2)
    (encPair encUnary (encList encSym)) encBits

/-- Failure probability of robust randomness recovery on prompt `prompt` and error channel `E`
(complement of the event in Definition 2, `main.tex:427–431`). -/
@[expose] noncomputable def randRecoveryFailProb {Sym : Type} [DecidableEq Sym]
    {encSym : Sym ↪ List Bool} (M : GenerativeModel encSym) (R : RandRecovery encSym)
    (δ : ℚ) (κ : ℕ) (prompt : List Bool) (E : List Sym → PMF (List Sym)) : ℝ≥0 :=
  Game.succProbability <|
    (BitString.uniformList (M.outLen κ)).bind fun r =>
    (ProbComp.eval (M.run κ prompt r)).bind fun out =>
    (E out).map fun out' =>
      decide (relHammingDist out' out < ENNReal.ofReal (δ : ℝ) ∧
        ¬ (relHammingDist (R.recover κ out') r < ENNReal.ofReal ((2 * δ : ℚ) : ℝ)))

theorem coe_randRecoveryFailProb_ennreal {Sym : Type} [DecidableEq Sym]
    {encSym : Sym ↪ List Bool} (M : GenerativeModel encSym) (R : RandRecovery encSym)
    (δ : ℚ) (κ : ℕ) (prompt : List Bool) (E : List Sym → PMF (List Sym)) :
    (randRecoveryFailProb M R δ κ prompt E : ℝ≥0∞) =
      ((BitString.uniformList (M.outLen κ)).bind fun r =>
        (ProbComp.eval (M.run κ prompt r)).bind fun out =>
        (E out).map fun out' =>
          decide (relHammingDist out' out < ENNReal.ofReal (δ : ℝ) ∧
            ¬ (relHammingDist (R.recover κ out') r < ENNReal.ofReal ((2 * δ : ℚ) : ℝ)))) true := by
  rw [show randRecoveryFailProb M R δ κ prompt E = Game.succProbability (
    (BitString.uniformList (M.outLen κ)).bind fun r =>
    (ProbComp.eval (M.run κ prompt r)).bind fun out =>
    (E out).map fun out' =>
      decide (relHammingDist out' out < ENNReal.ofReal (δ : ℝ) ∧
        ¬ (relHammingDist (R.recover κ out') r < ENNReal.ofReal ((2 * δ : ℚ) : ℝ))))
    from rfl, Game.coe_succProbability_ennreal]

/-- A generative AI model admits robust randomness recovery with error rate `δ`
(Definition 2, `main.tex:424–433`): for all prompts and error channels, the failure probability is
uniformly bounded by a negligible function of `κ`. -/
@[expose] def GenerativeModel.AdmitsRandRecovery {Sym : Type} [DecidableEq Sym]
    {encSym : Sym ↪ List Bool} (M : GenerativeModel encSym) (R : RandRecovery encSym)
    (δ : ℚ) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
    ∀ κ prompt (E : List Sym → PMF (List Sym)), randRecoveryFailProb M R δ κ prompt E ≤ ε κ

/-- If a bound `B` holds for every deterministic channel `f : List Sym → List Sym`, then it also
holds for every randomized error channel `E : List Sym → PMF (List Sym)`. -/
theorem randRecoveryFailProb_le_of_deterministic {Sym : Type} [DecidableEq Sym]
    {encSym : Sym ↪ List Bool} {M : GenerativeModel encSym} {R : RandRecovery encSym}
    {δ : ℚ} {κ : ℕ} {prompt : List Bool} {B : ℝ≥0}
    (hdet : ∀ f : List Sym → List Sym,
      randRecoveryFailProb M R δ κ prompt (fun out => PMF.pure (f out)) ≤ B)
    (E : List Sym → PMF (List Sym)) :
    randRecoveryFailProb M R δ κ prompt E ≤ B := by
  classical
  let P (r : List Bool) (out out' : List Sym) : Bool :=
    decide (relHammingDist out' out < ENNReal.ofReal (δ : ℝ) ∧
      ¬ (relHammingDist (R.recover κ out') r < ENNReal.ofReal ((2 * δ : ℚ) : ℝ)))
  let weight (out out' : List Sym) : ℝ≥0∞ :=
    ∑' r : List Bool, (BitString.uniformList (M.outLen κ) r) *
      (ProbComp.eval (M.run κ prompt r) out) * (if P r out out' then 1 else 0)
  have hformula (F : List Sym → PMF (List Sym)) :
      (randRecoveryFailProb M R δ κ prompt F : ℝ≥0∞) =
        ∑' out : List Sym, ∑' out' : List Sym, F out out' * weight out out' := by
    unfold randRecoveryFailProb
    rw [Game.coe_succProbability_ennreal]
    simp only [PMF.bind_apply, PMF.map_apply, P, weight]
    have hswap1 :
        (∑' r, (BitString.uniformList (M.outLen κ) r) *
          ∑' out, (ProbComp.eval (M.run κ prompt r) out) *
            ∑' out', F out out' * (if true = P r out out' then 1 else 0)) =
        ∑' out, ∑' out', F out out' *
          ∑' r, (BitString.uniformList (M.outLen κ) r) *
            (ProbComp.eval (M.run κ prompt r) out) * (if P r out out' then 1 else 0) := by
      calc
        _ = ∑' r, ∑' out, ∑' out', (BitString.uniformList (M.outLen κ) r) *
              ((ProbComp.eval (M.run κ prompt r) out) *
                (F out out' * (if P r out out' then 1 else 0))) := by
              congr 1; ext r
              rw [← ENNReal.tsum_mul_left]
              congr 1; ext out
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
              congr 1; ext out'
              simp only [eq_comm (a := true)]
        _ = ∑' out, ∑' r, ∑' out', (BitString.uniformList (M.outLen κ) r) *
              ((ProbComp.eval (M.run κ prompt r) out) *
                (F out out' * (if P r out out' then 1 else 0))) := tsum_comm
        _ = ∑' out, ∑' out', ∑' r, (BitString.uniformList (M.outLen κ) r) *
              ((ProbComp.eval (M.run κ prompt r) out) *
                (F out out' * (if P r out out' then 1 else 0))) := by
              congr 1; ext out; exact tsum_comm
        _ = _ := by
              congr 1; ext out; congr 1; ext out'
              rw [← ENNReal.tsum_mul_left]
              congr 1; ext r
              ring
    simpa [P] using hswap1
  rw [← ENNReal.coe_le_coe, hformula E]
  have hfin : ∀ out : List Sym, Set.Finite (Set.range (weight out)) := by
    intro out
    let S := (BitString.uniformList (M.outLen κ)).support
    have hS : S.Finite := by
      have : S ⊆ {r : List Bool | r.length = M.outLen κ} := fun r hr =>
        BitString.length_of_mem_support_uniformList hr
      refine Set.Finite.subset ?_ this
      have hbi : Set.Finite (Set.range (List.ofFn : (Fin (M.outLen κ) → Bool) → List Bool)) :=
        Set.finite_range _
      refine hbi.subset fun r hr => ?_
      change r.length = M.outLen κ at hr
      refine ⟨fun i => r[i.val]'(by omega), ?_⟩
      apply List.ext_getElem
      · simp [hr]
      · intro i hi₁ hi₂
        simp
    let _ : Fintype S := hS.fintype
    let phi : List Sym → (S → Bool) := fun out' r => P r.1 out out'
    have hfactor : ∀ out₁ out₂, phi out₁ = phi out₂ → weight out out₁ = weight out out₂ := by
      intro out₁ out₂ hphi
      dsimp only [weight]
      congr 1; ext r
      by_cases hr : r ∈ S
      · have heq : P r out out₁ = P r out out₂ := congrFun hphi ⟨r, hr⟩
        rw [heq]
      · have hzero : BitString.uniformList (M.outLen κ) r = 0 := by
          simpa [S, PMF.mem_support_iff] using hr
        simp [hzero]
    have hrange_sub : Set.range (weight out) ⊆
        (fun f : S → Bool => if h : ∃ out', phi out' = f then weight out h.choose else 0) ''
          Set.univ := by
      rintro _ ⟨out', rfl⟩
      refine ⟨phi out', Set.mem_univ _, ?_⟩
      dsimp only
      have hex : ∃ o, phi o = phi out' := ⟨out', rfl⟩
      rw [dite_eq_left hex]
      exact hfactor hex.choose out' hex.choose_spec
    exact (Set.finite_univ.image _).subset hrange_sub
  have hex_max : ∀ out : List Sym, ∃ best : List Sym, ∀ out' : List Sym,
      weight out out' ≤ weight out best := by
    intro out
    have hne : (Set.range (weight out)).Nonempty := ⟨weight out [], [], rfl⟩
    obtain ⟨m, hm_mem, hm_max⟩ := (hfin out).exists_maximal hne
    obtain ⟨best, rfl⟩ := hm_mem
    exact ⟨best, fun out' => le_of_not_gt fun hlt =>
      not_lt_of_ge (hm_max ⟨out', rfl⟩ (le_of_lt hlt)) hlt⟩
  choose f hf using hex_max
  have hle_f : (∑' out, ∑' out', E out out' * weight out out') ≤
      ∑' out, ∑' out', (PMF.pure (f out)) out' * weight out out' := by
    refine tsum_le_tsum fun out => ?_
    calc
      ∑' out', E out out' * weight out out'
          ≤ ∑' out', E out out' * weight out (f out) :=
        tsum_le_tsum fun out' => mul_le_mul_right (hf out out') _
      _ = (∑' out', E out out') * weight out (f out) := ENNReal.tsum_mul_right
      _ = 1 * weight out (f out) := by rw [PMF.tsum_coe]
      _ = weight out (f out) := one_mul _
      _ = ∑' out', (PMF.pure (f out)) out' * weight out out' := by
        simp [PMF.pure_apply]
  exact hle_f.trans (by rw [← hformula (fun out => PMF.pure (f out))]; exact_mod_cast hdet f)

/-! ### Definition 3: Output Classifier, Consistency, and Adversarial Robustness -/

/-- A deterministic polynomial-time output classifier `Classifier(m) → x ∈ {0, 1}^{n'}`
(Definition 3, `main.tex:438–444`). -/
structure OutputClassifier {Sym : Type} [DecidableEq Sym] (encSym : Sym ↪ List Bool) where
  /-- Attribute bit-length `n'(κ)`. -/
  attrLen : ℕ → ℕ
  /-- `attrLen` is computable in polynomial time in unary. -/
  attrLen_polyTime : ComputableInPolyTime attrLen encUnary encUnary
  /-- Deterministic classifier mapping `m ∈ Sym^n` to label `x ∈ {0, 1}^{n'}`. -/
  classify : ℕ → List Sym → List Bool
  /-- `classify` is computable in deterministic polynomial time. -/
  classify_polyTime : ComputableInPolyTime (fun p => classify p.1 p.2)
    (encPair encUnary (encList encSym)) encBits
  /-- Every classified label has length `attrLen κ`. -/
  classify_length : ∀ κ m, (classify κ m).length = attrLen κ

namespace OutputClassifier

variable {Sym : Type} [DecidableEq Sym] {encSym : Sym ↪ List Bool}

/-- Probability that two independent outputs from `M.sample κ prompt` receive the same label
(Definition 3, `main.tex:440–441`). -/
@[expose] noncomputable def consistencyProb (C : OutputClassifier encSym)
    (M : GenerativeModel encSym) (κ : ℕ) (prompt : List Bool) : ℝ≥0 :=
  Game.succProbability <|
    (ProbComp.eval (M.sample κ prompt)).bind fun m =>
    (ProbComp.eval (M.sample κ prompt)).map fun m' =>
      decide (C.classify κ m' = C.classify κ m)

/-- `η`-consistency of `C` on `M` (Definition 3, `main.tex:440–441`). -/
@[expose] def IsConsistent (C : OutputClassifier encSym) (M : GenerativeModel encSym)
    (η : ℕ → ℝ≥0) : Prop :=
  ∀ κ prompt, η κ ≤ C.consistencyProb M κ prompt

/-- Complement inconsistency bound: `Pr[C(m') ≠ C(m)] ≤ 1 - η κ`. -/
theorem inconsistencyProb_le (C : OutputClassifier encSym) (M : GenerativeModel encSym)
    {η : ℕ → ℝ≥0} (hcons : C.IsConsistent M η) (κ : ℕ) (prompt : List Bool) :
    Game.succProbability ((ProbComp.eval (M.sample κ prompt)).bind fun m =>
      (ProbComp.eval (M.sample κ prompt)).map fun m' =>
        decide (C.classify κ m' ≠ C.classify κ m)) ≤ 1 - η κ := by
  have hnot :
      ((ProbComp.eval (M.sample κ prompt)).bind fun m =>
        (ProbComp.eval (M.sample κ prompt)).map fun m' =>
          decide (C.classify κ m' ≠ C.classify κ m)) =
      ((ProbComp.eval (M.sample κ prompt)).bind fun m =>
        (ProbComp.eval (M.sample κ prompt)).map fun m' =>
          decide (C.classify κ m' = C.classify κ m)).map Bool.not := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, decide_not]
  rw [hnot, Game.succProbability_not, Game.failProbability_eq]
  exact tsub_le_tsub_left (hcons κ prompt) 1

/-- Single-prompt adversarial robustness game (Definition 3, `main.tex:442–444`). -/
@[expose] noncomputable def advRobustGame (C : OutputClassifier encSym)
    (M : GenerativeModel encSym) (δ : ℚ) (prompt : ℕ → List Bool)
    (adv : ℕ → List Sym → ProbComp (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let m ← M.sample κ (prompt κ)
  let m' ← adv κ m
  return decide (C.classify κ m' ≠ C.classify κ m ∧
    relHammingDist m' m < ENNReal.ofReal (δ : ℝ))

/-- Fixed-prompt `(δ, ε)`-adversarial robustness over `M` (Definition 3, `main.tex:442–445`). -/
@[expose] def IsAdversariallyRobust (C : OutputClassifier encSym) (M : GenerativeModel encSym)
    (δ : ℚ) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ (prompt : ℕ → List Bool), ComputableInPolyTime prompt encUnary encBits →
    ∀ (adv : ℕ → List Sym → ProbComp (List Sym)),
      IsPPTOn (encPair encUnary (encList encSym)) (encList encSym) (fun p => adv p.1 p.2) →
      ∀ κ, Game.succProbability (ProbComp.eval (C.advRobustGame M δ prompt adv κ)) ≤ ε κ

/-- One-time model sampling oracle for adaptive-prompt adversarial robustness: the first query
`prompt` draws `m ← M.sample κ prompt`, records `m`, and returns `encList encSym m`. -/
@[expose] noncomputable def oneTimeModelHandler (M : GenerativeModel encSym) (κ : ℕ)
    (req : Unit × List Bool) : StateT (Option (List Sym)) ProbComp (List Bool) := fun st =>
  match st with
  | some m => pure ([], some m)
  | none => do
    let m ← M.sample κ req.2
    return (encList encSym m, some m)

theorem oneTimeModelHandler_none (M : GenerativeModel encSym) (κ : ℕ) (req : Unit × List Bool) :
    oneTimeModelHandler M κ req none =
      (M.sample κ req.2 >>= fun m => pure (encList encSym m, some m)) := rfl

theorem oneTimeModelHandler_some (M : GenerativeModel encSym) (κ : ℕ) (req : Unit × List Bool)
    (m : List Sym) :
    oneTimeModelHandler M κ req (some m) = pure ([], some m) := rfl

/-- Adaptive-prompt adversarial robustness game: the oracle-PPT adversary `adv` adaptively chooses
one prompt `prompt` (maintaining arbitrary internal state), receives `m ← M.sample κ prompt`,
and outputs a perturbation `m'`. -/
@[expose] noncomputable def adaptiveAdvRobustGame (C : OutputClassifier encSym)
    (M : GenerativeModel encSym) (δ : ℚ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) : ProbComp Bool := do
  let (m', st) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (oneTimeModelHandler M κ)) (adv κ [])).run none
  match st with
  | none => return false
  | some m =>
    return decide (C.classify κ m' ≠ C.classify κ m ∧
      relHammingDist m' m < ENNReal.ofReal (δ : ℝ))

theorem eval_adaptiveAdvRobustGame (C : OutputClassifier encSym) (M : GenerativeModel encSym)
    (δ : ℚ) (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)) (κ : ℕ) :
    ProbComp.eval (C.adaptiveAdvRobustGame M δ adv κ) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (oneTimeModelHandler M κ)) (adv κ [])).run none)).bind fun p =>
        match p.2 with
        | none => PMF.pure false
        | some m =>
          PMF.pure (decide (C.classify κ p.1 ≠ C.classify κ m ∧
            relHammingDist p.1 m < ENNReal.ofReal (δ : ℝ))) := by
  dsimp only [adaptiveAdvRobustGame]
  rw [ProbComp.eval_bind]
  congr 1; funext ⟨m', st⟩; cases st <;> simp [pmf_norm]

/-- Adaptive-prompt `(δ, ε)`-adversarial robustness over `M`: every uniform oracle-PPT adversary
choosing a single prompt adaptively has winning probability at most `ε κ`. -/
@[expose] def IsAdaptiveAdversariallyRobust (C : OutputClassifier encSym)
    (M : GenerativeModel encSym)
    (δ : ℚ) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ (adv : ℕ → List Bool → WordOracleComp Unit (List Sym)),
    IsOraclePPT (encList encSym) adv →
    ∀ κ, Game.succProbability (ProbComp.eval (C.adaptiveAdvRobustGame M δ adv κ)) ≤ ε κ

/-- Adaptive-prompt adversarial robustness implies fixed-prompt adversarial robustness for every
polynomial-time prompt family (given a polynomial-time left-inverse decoder for
`encList encSym`). -/
theorem IsAdaptiveAdversariallyRobust.toAdversariallyRobust {C : OutputClassifier encSym}
    {M : GenerativeModel encSym} {δ : ℚ} {ε : ℕ → ℝ≥0}
    (hadapt : C.IsAdaptiveAdversariallyRobust M δ ε)
    (decOut : List Bool → List Sym)
    (hdec_pt : ComputableInPolyTime decOut encBits (encList encSym))
    (hdec_inv : ∀ m : List Sym, decOut (encList encSym m) = m) :
    C.IsAdversariallyRobust M δ ε := by
  intro prompt hprompt adv hadv κ
  obtain ⟨cm, dm, hmLen⟩ := M.isPPTOn_sample.length_le
  obtain ⟨cp, dp, hpLen⟩ := hprompt.polyBounded_length.exists_le
  let cap (k : ℕ) : ℕ := cm * (2 * k + 1 + cp * (k + 1) ^ dp + 1) ^ dm
  have hcap_pt : ComputableInPolyTime cap encUnary encUnary := by
    dsimp only [cap]; polytime
  have hcap_ge : ∀ k, ∀ m ∈ (ProbComp.eval (M.sample k (prompt k))).support,
      (encList encSym m).length ≤ cap k := by
    intro k m hm
    have h1 := hmLen (k, prompt k) m hm
    have h2 : (prompt k).length ≤ cp * (k + 1) ^ dp := by
      simpa [encUnary_apply, List.length_replicate, encBits_apply] using hpLen k
    have h3 : (encPair encUnary encBits (k, prompt k)).length + 1 ≤
        2 * k + 1 + cp * (k + 1) ^ dp + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    exact h1.trans (Nat.mul_le_mul_left cm (Nat.pow_le_pow_left h3 dm))
  let wrapped : ℕ → List Bool → WordOracleComp Unit (List Sym) := fun k _ => do
    let encM ← List.take (cap k) <$> ProbOracleComp.query ((), prompt k)
    ProbOracleComp.sample (adv k (decOut encM))
  have hwrapped_ppt : IsOraclePPT (encList encSym) wrapped := by
    have hq : IsOraclePPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool =>
          List.take (cap p.1) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), prompt p.1)) :=
      IsOraclePPTOn.query_take () (hprompt.comp (by polytime)) (hcap_pt.comp (by polytime))
    have hstep : IsOraclePPTOn (Operation := Unit)
        (encPair (encPair encUnary encBits) encBits) (encList encSym)
        (fun q : (ℕ × List Bool) × List Bool =>
          ProbOracleComp.sample (adv q.1.1 (decOut q.2))) := by
      have hdec_comp : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × List Bool => (q.1.1, decOut q.2))
          (encPair (encPair encUnary encBits) encBits) (encPair encUnary (encList encSym)) :=
        (by polytime : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × List Bool => q.1.1) _ encUnary).prod
            (hdec_pt.comp (by polytime))
      exact (hadv.preprocess hdec_comp).isOraclePPTOn
    exact (hq.bind_with hstep).isOraclePPT
  have heq : ProbComp.eval (C.adaptiveAdvRobustGame M δ wrapped κ) =
      ProbComp.eval (C.advRobustGame M δ prompt adv κ) := by
    simp only [adaptiveAdvRobustGame, advRobustGame, wrapped, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query,
      OracleComp.sumHandler, StateT.run_bind, StateT.run_map, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    change (ProbComp.eval (do
        let m ← M.sample κ (prompt κ)
        return (encList encSym m, some m))).bind _ = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun m hm => ?_
    have htake : List.take (cap κ) (encList encSym m) = encList encSym m :=
      List.take_of_length_le (hcap_ge κ m hm)
    simp only [htake, hdec_inv]
    have hsample :
        ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (oneTimeModelHandler M κ))
          (ProbOracleComp.sample (adv κ m))).run (some m)) =
        (ProbComp.eval (adv κ m)).map (fun m' => (m', some m)) := by
      rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
      have hread := OracleComp.run_interpret_stateless
        (m := ProbComp) (oracle := fun j => ProbComp.unifFin j) (adv κ m) (some m)
      have hcongr := congrArg ProbComp.eval hread
      have hlift : (fun q => OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (oneTimeModelHandler M κ)) (OracleComp.query (Sum.inl q))) =
          (fun q s => (fun a => (a, s)) <$> ProbComp.unifFin q) := by
        funext q s
        simp only [OracleComp.interpret_query, OracleComp.sumHandler, StateT.lift,
          map_eq_pure_bind]
      rw [hlift]
      simpa only [ProbComp.eval_map, ProbComp.unifFin, OracleComp.interpret_query_eq_self]
        using hcongr
    rw [hsample, PMF.bind_map]
    simp [Function.comp_def]
  rw [← heq]
  exact hadapt wrapped hwrapped_ppt κ

end OutputClassifier

/-! ### Definition 4 & Definition 13: Secret-Key Pseudorandom Codes (PRC) -/

/-- A secret-key pseudorandom error-correcting code over the binary alphabet `{0, 1}`
(Definitions 4 and 13, `main.tex:452–461, 712–739`). `gen κ r` is deterministic given explicit
`randLen κ`-bit randomness `r`, `encode` is PPT, and `decode` is deterministic polynomial-time
(as used in `lemma:consistency`, `main.tex:787`). -/
structure SecretKeyPRC where
  /-- Key-generation randomness length. -/
  randLen : ℕ → ℕ
  randLen_polyTime : ComputableInPolyTime randLen encUnary encUnary
  /-- Secret-key bit-length `ℓ_sk(κ)`. -/
  keyLen : ℕ → ℕ
  keyLen_polyTime : ComputableInPolyTime keyLen encUnary encUnary
  /-- Codeword bit-length `n(κ)`. -/
  codeLen : ℕ → ℕ
  codeLen_polyTime : ComputableInPolyTime codeLen encUnary encUnary
  codeLen_pos : ∀ κ, 0 < codeLen κ
  /-- Deterministic key generation `Gen(1^κ; r)`. -/
  gen : ℕ → List Bool → List Bool
  gen_polyTime : ComputableInPolyTime (fun p => gen p.1 p.2) (encPair encUnary encBits) encBits
  gen_length : ∀ κ r, r.length = randLen κ → (gen κ r).length = keyLen κ
  /-- Randomized encoding `Encode(sk) → c ∈ {0, 1}^n`. -/
  encode : ℕ → List Bool → ProbComp (List Bool)
  encode_ppt : IsPPTOn (encPair encUnary encBits) encBits fun p => encode p.1 p.2
  encode_length : ∀ κ sk, ∀ c ∈ (ProbComp.eval (encode κ sk)).support, c.length = codeLen κ
  /-- Deterministic decoding `Decode(sk, c) → Bool`. -/
  decode : ℕ → List Bool → List Bool → Bool
  decode_polyTime : ComputableInPolyTime (fun p => decode p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encBits encBits)) encBool

namespace SecretKeyPRC

/-- Randomized key generation `Gen(1^κ)`: sample uniform `r ∈ {0, 1}^{randLen κ}` and run
`gen κ r`. -/
@[expose] noncomputable def genKey (P : SecretKeyPRC) (κ : ℕ) : ProbComp (List Bool) := do
  let r ← BitString.sampleList (P.randLen κ)
  return P.gen κ r

theorem eval_genKey (P : SecretKeyPRC) (κ : ℕ) :
    ProbComp.eval (P.genKey κ) = (BitString.uniformList (P.randLen κ)).map (P.gen κ) := by
  simp [genKey, pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def]

theorem isPPTOn_genKey (P : SecretKeyPRC) : IsPPTOn encUnary encBits P.genKey := by
  have hlen := P.randLen_polyTime
  have hgen : ComputableInPolyTime (fun p : ℕ × List Bool => P.gen p.1 p.2)
      (encPair encUnary encBits) encBits := P.gen_polyTime
  unfold genKey
  ppt

/-- Encoding oracle handler for the PRC adaptive robustness game (`PRCdef`, `main.tex:723–728`). -/
@[expose] noncomputable def robustHandler (P : SecretKeyPRC) (κ : ℕ) (sk : List Bool)
    (_req : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) := fun τ => do
  let c ← P.encode κ sk
  return (c, c :: τ)

theorem eval_robustHandler (P : SecretKeyPRC) (κ : ℕ) (sk : List Bool)
    (req : Unit × List Bool) (τ : List (List Bool)) :
    ProbComp.eval ((P.robustHandler κ sk req).run τ) =
      (ProbComp.eval (P.encode κ sk)).map fun c => (c, c :: τ) := by
  change ProbComp.eval ((do
    let c ← P.encode κ sk
    return (c, c :: τ) : ProbComp (List Bool × List (List Bool)))) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- PRC `δ`-adaptive robustness security game `G^{sk-robust}_{PRC, δ, A}(κ)`
(`main.tex:722–728`). -/
@[expose] noncomputable def robustGame (P : SecretKeyPRC) (δ : ℚ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Bool)) (κ : ℕ) : ProbComp Bool := do
  let sk ← P.genKey κ
  let (cStar, τ) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (P.robustHandler κ sk)) (adv κ [])).run []
  return decide (relHammingDistSet cStar τ < ENNReal.ofReal (δ : ℝ) ∧ P.decode κ sk cStar = false)

theorem eval_robustGame (P : SecretKeyPRC) (δ : ℚ)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Bool)) (κ : ℕ) :
    ProbComp.eval (P.robustGame δ adv κ) =
      (ProbComp.eval (P.genKey κ)).bind fun sk =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (P.robustHandler κ sk)) (adv κ [])).run [])).map fun p =>
          decide (relHammingDistSet p.1 p.2 < ENNReal.ofReal (δ : ℝ) ∧
            P.decode κ sk p.1 = false) := by
  change ProbComp.eval (do
    let sk ← P.genKey κ
    let (cStar, τ) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (P.robustHandler κ sk)) (adv κ [])).run []
    return decide (relHammingDistSet cStar τ < ENNReal.ofReal (δ : ℝ) ∧
      P.decode κ sk cStar = false)) = _
  simp [pmf_norm, PMF.map, Function.comp_def]

/-- `δ`-adaptive robustness of `P` (`PRCdef`, `main.tex:722–728`). -/
@[expose] def IsAdaptiveRobust (P : SecretKeyPRC) (δ : ℚ) : Prop :=
  ∀ (adv : ℕ → List Bool → WordOracleComp Unit (List Bool)),
    IsOraclePPT encBits adv →
    Negligible fun κ => Game.succProbability (ProbComp.eval (P.robustGame δ adv κ))

/-- False-positive decoding probability for a fixed word `c` (`PRCdef`, `main.tex:729–732`). -/
@[expose] noncomputable def soundFailProb (P : SecretKeyPRC) (κ : ℕ) (c : List Bool) : ℝ≥0 :=
  Game.succProbability ((ProbComp.eval (P.genKey κ)).map fun sk => P.decode κ sk c)

theorem coe_soundFailProb_ennreal (P : SecretKeyPRC) (κ : ℕ) (c : List Bool) :
    (P.soundFailProb κ c : ℝ≥0∞) =
      ((ProbComp.eval (P.genKey κ)).map fun sk => P.decode κ sk c) true := by
  rw [show P.soundFailProb κ c =
      Game.succProbability ((ProbComp.eval (P.genKey κ)).map fun sk => P.decode κ sk c)
    from rfl, Game.coe_succProbability_ennreal]

/-- Soundness of `P` (`PRCdef`, `main.tex:729–732`): uniformly over all words `c`, a fresh secret
key decodes `c` to `true` with negligible probability. -/
@[expose] def IsSound (P : SecretKeyPRC) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ c, P.soundFailProb κ c ≤ ε κ

/-- On fixed codeword length `P.codeLen κ`, uniform soundness is equivalent to pointwise soundness
for every sequence of words `c : (κ : ℕ) → BitString (P.codeLen κ)`. -/
theorem isSound_codeLen_iff_forall_seq (P : SecretKeyPRC) :
    (∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (c : List Bool), c.length = P.codeLen κ →
      P.soundFailProb κ c ≤ ε κ) ↔
    (∀ c : (κ : ℕ) → BitString (P.codeLen κ),
      Negligible fun κ => P.soundFailProb κ (List.ofFn (c κ))) := by
  constructor
  · rintro ⟨ε, hε, hbound⟩ c
    exact negligible_of_le hε fun κ => hbound κ (List.ofFn (c κ)) (List.length_ofFn)
  · intro hseq
    have hex_max : ∀ κ, ∃ cMax : BitString (P.codeLen κ),
        ∀ c : BitString (P.codeLen κ),
          P.soundFailProb κ (List.ofFn c) ≤ P.soundFailProb κ (List.ofFn cMax) := by
      intro κ
      have hne : (Finset.univ : Finset (BitString (P.codeLen κ))).Nonempty := Finset.univ_nonempty
      obtain ⟨cMax, _, hmax⟩ :=
        Finset.exists_max_image Finset.univ (fun c => P.soundFailProb κ (List.ofFn c)) hne
      exact ⟨cMax, fun c => hmax c (Finset.mem_univ c)⟩
    choose cMax hcMax using hex_max
    refine ⟨fun κ => P.soundFailProb κ (List.ofFn (cMax κ)), hseq cMax, fun κ c hlen => ?_⟩
    have hc : c = List.ofFn (BitString.ofList (P.codeLen κ) c) :=
      (BitString.ofFn_ofList hlen).symm
    rw [hc]
    exact hcMax κ (BitString.ofList (P.codeLen κ) c)

/-- Real game for PRC pseudorandomness (`PRCdef`, `main.tex:733–737`). -/
@[expose] noncomputable def realGame (P : SecretKeyPRC) (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp Bool := do
  let sk ← P.genKey κ
  (adv κ []).run fun _ => P.encode κ sk

theorem eval_realGame (P : SecretKeyPRC) (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (P.realGame adv κ) =
      (ProbComp.eval (P.genKey κ)).bind fun sk =>
        ProbComp.eval ((adv κ []).run fun _ => P.encode κ sk) := by
  change ProbComp.eval (do
    let sk ← P.genKey κ
    (adv κ []).run fun _ => P.encode κ sk) = _
  simp [pmf_norm]

/-- Ideal game for PRC pseudorandomness (`PRCdef`, `main.tex:733–737`): answers every query with
a fresh uniform `codeLen κ`-bit string. -/
@[expose] noncomputable def idealGame (P : SecretKeyPRC) (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp Bool :=
  (adv κ []).run fun _ => BitString.sampleList (P.codeLen κ)

theorem eval_idealGame (P : SecretKeyPRC) (adv : OracleDistinguisher) (κ : ℕ) :
    ProbComp.eval (P.idealGame adv κ) =
      ProbComp.eval ((adv κ []).run fun _ => BitString.sampleList (P.codeLen κ)) := rfl

/-- Pseudorandomness of `P` (`PRCdef`, `main.tex:733–737`). -/
@[expose] def IsPseudorandom (P : SecretKeyPRC) : Prop :=
  Game.Indistinguishable
    (fun adv κ => ProbComp.eval (P.realGame adv κ))
    (fun adv κ => ProbComp.eval (P.idealGame adv κ))
    (IsOraclePPT encBool)

end SecretKeyPRC

/-! ### Definition 5: Pseudorandom Generators (PRG) -/

/-- Pseudorandom generator (Definition 5, `main.tex:464–474`), reusing the canonical
`Cslib.Crypto.PseudorandomGenerator` directly. -/
abbrev PRG := Cslib.Crypto.PseudorandomGenerator

/-! ### Definition 6 & Definition 14: Constrained Pseudorandom Functions (CPRF) -/

/-- Oracle operations for CPRF security experiments (`CPRFdef`, `main.tex:759–768`). -/
inductive CPRFOp
  | eval
  | constrain
  | challenge
  deriving DecidableEq

/-- Constructive finite enumeration of `CPRFOp` for polynomial-time oracle encodings. -/
instance instFinEnumCPRFOp : FinEnum CPRFOp :=
  FinEnum.ofList [.eval, .constrain, .challenge] (by intro x; cases x <;> decide)

/-- Finite instance for `CPRFOp` derived from `FinEnum`. -/
instance instFiniteCPRFOp : Finite CPRFOp := inferInstance

/-- State maintained by the CPRF security challenger. -/
@[ext] structure CPRFState where
  /-- Inputs queried to the evaluation oracle. -/
  queried : List (List Bool)
  /-- Constraint submitted to the single constrain query (if any). -/
  constrained : Option (List Bool)
  /-- Input submitted to the single challenge query (if any). -/
  challenged : Option (List Bool)

/-- Initial empty CPRF challenger state. -/
@[expose, simps] def CPRFState.init : CPRFState := ⟨[], none, none⟩

/-- A Constrained Pseudorandom Function (Definitions 6 and 14, `main.tex:479–491, 744–771`) with
input length `inLen`, output length `outLen`, and polynomial-time constraint circuit class
`(validPolicy, evalPolicy)`. -/
structure ConstrainedPRF where
  /-- Input attribute bit-length. -/
  inLen : ℕ → ℕ
  inLen_polyTime : ComputableInPolyTime inLen encUnary encUnary
  /-- Output bit-length. -/
  outLen : ℕ → ℕ
  outLen_polyTime : ComputableInPolyTime outLen encUnary encUnary
  /-- Membership predicate for the supported constraint circuit family `C`. -/
  validPolicy : ℕ → List Bool → Bool
  validPolicy_polyTime : ComputableInPolyTime (fun p => validPolicy p.1 p.2)
    (encPair encUnary encBits) encBool
  /-- Constraint evaluation `C(x) ∈ {0, 1}`. -/
  evalPolicy : ℕ → List Bool → List Bool → Bool
  evalPolicy_polyTime : ComputableInPolyTime (fun p => evalPolicy p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encBits encBits)) encBool
  /-- Randomized master key generation `Gen(1^κ) → msk`. -/
  gen : ℕ → ProbComp (List Bool)
  gen_ppt : IsPPTOn encUnary encBits gen
  /-- Deterministic evaluation `Eval(msk, x) → y`. -/
  eval : ℕ → List Bool → List Bool → List Bool
  eval_polyTime : ComputableInPolyTime (fun p => eval p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encBits encBits)) encBits
  eval_length : ∀ κ msk x, x.length = inLen κ → (eval κ msk x).length = outLen κ
  /-- Randomized constrained key generation `Constrain(msk, C) → csk`. -/
  constrain : ℕ → List Bool → List Bool → ProbComp (List Bool)
  constrain_ppt : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
    fun p => constrain p.1 p.2.1 p.2.2
  /-- Deterministic constrained evaluation `CEval(csk, x) → y`. -/
  ceval : ℕ → List Bool → List Bool → List Bool
  ceval_polyTime : ComputableInPolyTime (fun p => ceval p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encBits encBits)) encBits

namespace ConstrainedPRF

/-- Correctness failure probability for policy `f` and input `x` (`CPRFdef`, `main.tex:755–758`). -/
@[expose] noncomputable def correctnessFailGame (F : ConstrainedPRF) (κ : ℕ)
    (f x : List Bool) : ProbComp Bool := do
  let msk ← F.gen κ
  let csk ← F.constrain κ msk f
  return decide (F.eval κ msk x ≠ F.ceval κ csk x)

theorem eval_correctnessFailGame (F : ConstrainedPRF) (κ : ℕ) (f x : List Bool) :
    ProbComp.eval (F.correctnessFailGame κ f x) =
      (ProbComp.eval (F.gen κ)).bind fun msk =>
        (ProbComp.eval (F.constrain κ msk f)).map fun csk =>
          decide (F.eval κ msk x ≠ F.ceval κ csk x) := by
  simp [correctnessFailGame, pmf_norm, PMF.map, Function.comp_def]

/-- CPRF correctness (`CPRFdef`, `main.tex:755–758`): for every valid policy family `f` and
authorized input family `x` (`f(x) = 1`), `Eval(msk, x) = CEval(csk, x)` holds except with
negligible probability. -/
@[expose] def IsCorrect (F : ConstrainedPRF) : Prop :=
  ∀ (f x : ℕ → List Bool),
    (∀ κ, F.validPolicy κ (f κ) = true) →
    (∀ κ, (x κ).length = F.inLen κ) →
    (∀ κ, F.evalPolicy κ (f κ) (x κ) = true) →
    Negligible fun κ => Game.succProbability (ProbComp.eval (F.correctnessFailGame κ (f κ) (x κ)))

/-- Adaptive CPRF oracle handler (Boneh–Waters 2013, Definition 2.2): allows adaptive `eval`
queries throughout the experiment (subject to `x ≠ x*`), one `constrain` query `C ∈ C_κ`
(satisfying `C(x*) = 0` if `x*` was already chosen), and one `challenge` query `x* ∉ Q` with
`C(x*) = 0`. -/
@[expose] noncomputable def adaptiveHandler (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool)
    (b : Bool) (req : CPRFOp × List Bool) : StateT CPRFState ProbComp (List Bool) := fun st =>
  match req.1 with
  | .eval =>
    let x := req.2
    if x.length = F.inLen κ ∧ st.challenged ≠ some x then
      pure (F.eval κ msk x, { st with queried := x :: st.queried })
    else
      pure ([], st)
  | .constrain =>
    let C := req.2
    let okChallenge := match st.challenged with
      | none => true
      | some xStar => F.evalPolicy κ C xStar == false
    if st.constrained.isNone && F.validPolicy κ C && okChallenge then do
      let csk ← F.constrain κ msk C
      return (csk, { st with constrained := some C })
    else
      pure ([], st)
  | .challenge =>
    let xStar := req.2
    let okConstrain := match st.constrained with
      | none => true
      | some C => F.evalPolicy κ C xStar == false
    if st.challenged.isNone && (xStar.length == F.inLen κ) &&
        !st.queried.contains xStar && okConstrain then
      let st' := { st with challenged := some xStar }
      if !b then
        pure (F.eval κ msk xStar, st')
      else do
        let y ← BitString.sampleList (F.outLen κ)
        return (y, st')
    else
      pure ([], st)

theorem adaptiveHandler_eval (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool) (b : Bool)
    (x : List Bool) (st : CPRFState) :
    F.adaptiveHandler κ msk b (.eval, x) st =
      if x.length = F.inLen κ ∧ st.challenged ≠ some x then
        pure (F.eval κ msk x, { st with queried := x :: st.queried })
      else
        pure ([], st) := by
  exact (rfl : F.adaptiveHandler κ msk b (.eval, x) st = _)

theorem adaptiveHandler_constrain (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool) (b : Bool)
    (C : List Bool) (st : CPRFState) :
    F.adaptiveHandler κ msk b (.constrain, C) st =
      let okChallenge := match st.challenged with
        | none => true
        | some xStar => F.evalPolicy κ C xStar == false
      if st.constrained.isNone && F.validPolicy κ C && okChallenge then do
        let csk ← F.constrain κ msk C
        return (csk, { st with constrained := some C })
      else
        pure ([], st) := rfl

theorem adaptiveHandler_challenge (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool) (b : Bool)
    (xStar : List Bool) (st : CPRFState) :
    F.adaptiveHandler κ msk b (.challenge, xStar) st =
      let okConstrain := match st.constrained with
        | none => true
        | some C => F.evalPolicy κ C xStar == false
      if st.challenged.isNone && (xStar.length == F.inLen κ) &&
          !st.queried.contains xStar && okConstrain then
        let st' := { st with challenged := some xStar }
        if !b then
          pure (F.eval κ msk xStar, st')
        else do
          let y ← BitString.sampleList (F.outLen κ)
          return (y, st')
      else
        pure ([], st) := rfl

/-- Adaptive CPRF security experiment `exp^{CPRF}_{A, b}(κ)` with post-constrain and
post-challenge evaluation queries (Boneh–Waters 2013, Def. 2.2). -/
@[expose] noncomputable def adaptiveGame (F : ConstrainedPRF) (b : Bool)
    (adv : ℕ → List Bool → WordOracleComp CPRFOp Bool) (κ : ℕ) : ProbComp Bool := do
  let msk ← F.gen κ
  let (guess, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (F.adaptiveHandler κ msk b)) (adv κ [])).run CPRFState.init
  return guess

theorem eval_adaptiveGame (F : ConstrainedPRF) (b : Bool)
    (adv : ℕ → List Bool → WordOracleComp CPRFOp Bool) (κ : ℕ) :
    ProbComp.eval (F.adaptiveGame b adv κ) =
      (ProbComp.eval (F.gen κ)).bind fun msk =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (F.adaptiveHandler κ msk b)) (adv κ [])).run CPRFState.init)).map Prod.fst := by
  simp [adaptiveGame, pmf_norm, PMF.map, Function.comp_def]

/-- Adaptive CPRF security (Boneh–Waters 2013, Def. 2.2). -/
@[expose] def IsAdaptiveSecure (F : ConstrainedPRF) : Prop :=
  Game.Indistinguishable
    (fun adv κ => ProbComp.eval (F.adaptiveGame false adv κ))
    (fun adv κ => ProbComp.eval (F.adaptiveGame true adv κ))
    (IsOraclePPT encBool)

/-- Pre-challenge-only CPRF oracle handler (literal `CPRFdef`, `main.tex:762–768`):
evaluation queries are permitted strictly before the constrain query, and the single challenge
query occurs after the constrain query. -/
@[expose] noncomputable def preChallengeHandler (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool)
    (b : Bool) (req : CPRFOp × List Bool) : StateT CPRFState ProbComp (List Bool) := fun st =>
  match req.1 with
  | .eval =>
    let x := req.2
    if st.constrained.isNone && st.challenged.isNone && (x.length == F.inLen κ) then
      pure (F.eval κ msk x, { st with queried := x :: st.queried })
    else
      pure ([], st)
  | .constrain =>
    let C := req.2
    if st.constrained.isNone && st.challenged.isNone && F.validPolicy κ C then do
      let csk ← F.constrain κ msk C
      return (csk, { st with constrained := some C })
    else
      pure ([], st)
  | .challenge =>
    let xStar := req.2
    match st.constrained with
    | none => pure ([], st)
    | some C =>
      if st.challenged.isNone && (xStar.length == F.inLen κ) &&
          !st.queried.contains xStar && (F.evalPolicy κ C xStar == false) then
        let st' := { st with challenged := some xStar }
        if !b then
          pure (F.eval κ msk xStar, st')
        else do
          let y ← BitString.sampleList (F.outLen κ)
          return (y, st')
      else
        pure ([], st)

theorem preChallengeHandler_eval (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool) (b : Bool)
    (x : List Bool) (st : CPRFState) :
    F.preChallengeHandler κ msk b (.eval, x) st =
      if st.constrained.isNone && st.challenged.isNone && (x.length == F.inLen κ) then
        pure (F.eval κ msk x, { st with queried := x :: st.queried })
      else
        pure ([], st) := by
  exact (rfl : F.preChallengeHandler κ msk b (.eval, x) st = _)

theorem preChallengeHandler_constrain (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool) (b : Bool)
    (C : List Bool) (st : CPRFState) :
    F.preChallengeHandler κ msk b (.constrain, C) st =
      if st.constrained.isNone && st.challenged.isNone && F.validPolicy κ C then do
        let csk ← F.constrain κ msk C
        return (csk, { st with constrained := some C })
      else
        pure ([], st) := by
  exact (rfl : F.preChallengeHandler κ msk b (.constrain, C) st = _)

theorem preChallengeHandler_challenge (F : ConstrainedPRF) (κ : ℕ) (msk : List Bool) (b : Bool)
    (xStar : List Bool) (st : CPRFState) :
    F.preChallengeHandler κ msk b (.challenge, xStar) st =
      match st.constrained with
      | none => pure ([], st)
      | some C =>
        if st.challenged.isNone && (xStar.length == F.inLen κ) &&
            !st.queried.contains xStar && (F.evalPolicy κ C xStar == false) then
          let st' := { st with challenged := some xStar }
          if !b then
            pure (F.eval κ msk xStar, st')
          else do
            let y ← BitString.sampleList (F.outLen κ)
            return (y, st')
        else
          pure ([], st) := rfl

/-- Literal pre-challenge-only CPRF security experiment (`CPRFdef`, `main.tex:759–768`). -/
@[expose] noncomputable def preChallengeGame (F : ConstrainedPRF) (b : Bool)
    (adv : ℕ → List Bool → WordOracleComp CPRFOp Bool) (κ : ℕ) : ProbComp Bool := do
  let msk ← F.gen κ
  let (guess, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (F.preChallengeHandler κ msk b)) (adv κ [])).run CPRFState.init
  return guess

theorem eval_preChallengeGame (F : ConstrainedPRF) (b : Bool)
    (adv : ℕ → List Bool → WordOracleComp CPRFOp Bool) (κ : ℕ) :
    ProbComp.eval (F.preChallengeGame b adv κ) =
      (ProbComp.eval (F.gen κ)).bind fun msk =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (F.preChallengeHandler κ msk b)) (adv κ [])).run CPRFState.init)).map Prod.fst := by
  simp [preChallengeGame, pmf_norm, PMF.map, Function.comp_def]

/-- Literal pre-challenge-only CPRF security (`CPRFdef`, `main.tex:759–768`). -/
@[expose] def IsPreChallengeSecure (F : ConstrainedPRF) : Prop :=
  Game.Indistinguishable
    (fun adv κ => ProbComp.eval (F.preChallengeGame false adv κ))
    (fun adv κ => ProbComp.eval (F.preChallengeGame true adv κ))
    (IsOraclePPT encBool)

private def wrapPreChallengeHandler (F : ConstrainedPRF) (cap : ℕ → List Bool → ℕ)
    (caller : ℕ × List Bool) (req : CPRFOp × List Bool) (hasC : Bool) :
    WordOracleComp CPRFOp (List Bool × Bool) :=
  match req.1 with
  | .eval =>
    if !hasC then
      (·, false) <$> (List.take (cap caller.1 req.2) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.eval, req.2))
    else
      pure ([], true)
  | .constrain =>
    if !hasC && F.validPolicy caller.1 req.2 then
      (·, true) <$> (List.take (cap caller.1 req.2) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.constrain, req.2))
    else
      pure ([], hasC)
  | .challenge =>
    if hasC then
      (·, true) <$> (List.take (cap caller.1 req.2) <$>
        ProbOracleComp.query (spec := fun _ : CPRFOp × List Bool => List Bool)
          (CPRFOp.challenge, req.2))
    else
      pure ([], false)

private def wrapPreChallenge (F : ConstrainedPRF) (cap : ℕ → List Bool → ℕ)
    (adv : ℕ → List Bool → WordOracleComp CPRFOp Bool) :
    ℕ → List Bool → WordOracleComp CPRFOp Bool := fun κ aux =>
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (wrapPreChallengeHandler F cap (κ, aux))) (adv κ aux)).run false

private theorem isOraclePPTOn_wrapPreChallengeHandler (F : ConstrainedPRF)
    (cap : ℕ → List Bool → ℕ)
    (hcap_pt : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => cap p.1.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encUnary) :
    IsOraclePPTOn (encHandlerCall (encPair encUnary encBits) (encFinEnum CPRFOp) encBool)
      (encPair encBits encBool)
      (fun q => wrapPreChallengeHandler F cap q.1 q.2.1 q.2.2) := by
  let inp := encHandlerCall (encPair encUnary encBits) (encFinEnum CPRFOp) encBool
  have htag : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (CPRFOp × List Bool) × Bool => q.2.1.1)
      inp (encFinEnum CPRFOp) := by polytime
  have hbranch : ∀ op : CPRFOp, IsOraclePPTOn inp (encPair encBits encBool)
      (fun q => wrapPreChallengeHandler F cap q.1 (op, q.2.1.2) q.2.2) := by
    intro op
    have hreq_pt : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (CPRFOp × List Bool) × Bool => q.2.1.2)
        inp encBits := by polytime
    have hcap_q : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (CPRFOp × List Bool) × Bool => cap q.1.1 q.2.1.2)
        inp encUnary :=
      hcap_pt.comp ((by polytime : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (CPRFOp × List Bool) × Bool => q.1) _ _).prod hreq_pt)
    have hhasC : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (CPRFOp × List Bool) × Bool => q.2.2)
        inp encBool := by polytime
    cases op with
    | eval =>
      dsimp only [wrapPreChallengeHandler]
      refine IsOraclePPTOn.cond (by polytime) ?_ (by ppt)
      exact (IsOraclePPTOn.query_take CPRFOp.eval hreq_pt hcap_q).map (by polytime)
    | constrain =>
      dsimp only [wrapPreChallengeHandler]
      have hvp : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × (CPRFOp × List Bool) × Bool =>
            !q.2.2 && F.validPolicy q.1.1 q.2.1.2) inp encBool := by
        have hv : ComputableInPolyTime
            (fun q : (ℕ × List Bool) × (CPRFOp × List Bool) × Bool =>
              F.validPolicy q.1.1 q.2.1.2) inp encBool :=
          F.validPolicy_polyTime.comp ((by polytime : ComputableInPolyTime
            (fun q : (ℕ × List Bool) × (CPRFOp × List Bool) × Bool => q.1.1) _ encUnary).prod
              hreq_pt)
        polytime
      refine IsOraclePPTOn.cond hvp ?_ (by ppt)
      exact (IsOraclePPTOn.query_take CPRFOp.constrain hreq_pt hcap_q).map (by polytime)
    | challenge =>
      dsimp only [wrapPreChallengeHandler]
      refine IsOraclePPTOn.cond hhasC ?_ (by ppt)
      exact (IsOraclePPTOn.query_take CPRFOp.challenge hreq_pt hcap_q).map (by polytime)
  have hfin := IsOraclePPTOn.finite_cases htag hbranch
  exact hfin.congr fun _ _ _ _ => rfl

private lemma run_interpret_map_query {Op State β : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool))
    (f : List Bool → List Bool × β) (q : Op × List Bool) (s : State) :
    ((OracleComp.interpret (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
      oracle) (f <$> ProbOracleComp.query q)).run s).map (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) =
    (oracle q s).map fun ⟨y, s'⟩ => ((f y).1, (f y).2, s') := by
  simp only [ProbOracleComp.query, OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_map, pmf_norm, Function.comp_def]
  rfl

private lemma run_interpret_pure_pair {Op State β : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool))
    (v : List Bool × β) (s : State) :
    ((OracleComp.interpret (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
      oracle) (pure v : WordOracleComp Op (List Bool × β))).run s).map
      (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) =
    PMF.pure (v.1, v.2, s) := by
  simp only [OracleComp.interpret_pure, StateT.run_pure, pmf_norm]

/-- Adaptive CPRF security (Boneh–Waters 2013, Def. 2.2) implies literal pre-challenge-only
CPRF security (`CPRFdef`, `main.tex:759–768`). -/
theorem IsAdaptiveSecure.toPreChallengeSecure {F : ConstrainedPRF} (h : F.IsAdaptiveSecure) :
    F.IsPreChallengeSecure := by
  intro adv hadv
  obtain ⟨cm, dm, hmskLen⟩ := F.gen_ppt.length_le
  obtain ⟨cc, dc, hcskLen⟩ := F.constrain_ppt.length_le
  let mskBound (κ : ℕ) : ℕ := cm * (κ + 1) ^ dm
  let cap (κ : ℕ) (req : List Bool) : ℕ :=
    F.outLen κ + cc * (2 * κ + 1 + (2 * mskBound κ + 1 + req.length) + 1) ^ dc
  have hcap_pt : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => cap p.1.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encUnary := by
    have hout : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => F.outLen p.1.1)
        (encPair (encPair encUnary encBits) encBits) encUnary :=
      F.outLen_polyTime.comp (by polytime)
    dsimp only [cap, mskBound]
    polytime
  have hcap_eval : ∀ κ msk x, x.length = F.inLen κ → (F.eval κ msk x).length ≤ cap κ x := by
    intro κ msk x hx
    rw [F.eval_length κ msk x hx]
    dsimp only [cap]
    omega
  have hcap_csk : ∀ κ, ∀ msk ∈ (ProbComp.eval (F.gen κ)).support, ∀ C,
      ∀ csk ∈ (ProbComp.eval (F.constrain κ msk C)).support, csk.length ≤ cap κ C := by
    intro κ msk hmsk C csk hcsk
    have h1 : msk.length ≤ mskBound κ := by
      simpa [mskBound, encUnary_apply, List.length_replicate, encBits_apply] using
        hmskLen κ msk hmsk
    have h2 : csk.length ≤
        cc * ((encPair encUnary (encPair encBits encBits) (κ, msk, C)).length + 1) ^ dc := by
      simpa [encBits_apply] using hcskLen (κ, msk, C) csk hcsk
    have h3 : (encPair encUnary (encPair encBits encBits) (κ, msk, C)).length + 1 ≤
        2 * κ + 1 + (2 * mskBound κ + 1 + C.length) + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    have h4 := h2.trans (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left h3 dc))
    dsimp only [cap]
    omega
  have hhandler_ppt := isOraclePPTOn_wrapPreChallengeHandler F cap hcap_pt
  have hwrapped_ppt : IsOraclePPT encBool (wrapPreChallenge F cap adv) := by
    have hrun := hadv.run_interpret_preprocess_open
      (input := encPair encUnary encBits)
      (operationEncoding := encFinEnum CPRFOp)
      (stateEncoding := encBool)
      (handler := wrapPreChallengeHandler F cap)
      (prepare := id) (initial := fun _ => false)
      (resources := fun caller req => cap caller.1 req + 1)
      (by polytime) hhandler_ppt (by polytime)
      (invariant := fun _ _ => True) (fun _ => trivial)
      (by polytime)
      (fun caller req hasC _ res hres => by
        refine ⟨trivial, ?_, by simp [encBool_apply]⟩
        rcases req with ⟨op, x⟩
        cases op <;> dsimp only [wrapPreChallengeHandler] at hres <;> split_ifs at hres <;>
          supp_cases hres
        all_goals simp only [List.length_take, List.length_nil]
        all_goals omega)
    exact (hrun.map (by polytime)).isOraclePPT
  have hgame_eq (b : Bool) (κ : ℕ) :
      ProbComp.eval (F.adaptiveGame b (wrapPreChallenge F cap adv) κ) =
        ProbComp.eval (F.preChallengeGame b adv κ) := by
    simp only [adaptiveGame, preChallengeGame, wrapPreChallenge, ProbComp.eval_bind,
      ProbComp.eval_pure]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun msk hmsk => ?_
    simp only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
      ProbOracleComp.eval_run_interpret, PMF.bind_map, Function.comp_def]
    rw [ProbOracleComp.run_interpret_run_interpret]
    simp only [PMF.bind_map, Function.comp_def]
    have hsim := ProbOracleComp.run_interpret_map_state_of_invariant
      (oracle := fun req p =>
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
            (fun q s => ProbComp.eval (F.adaptiveHandler κ msk b q s)))
          (wrapPreChallengeHandler F cap (κ, []) req p.1)).run p.2).map
            fun ⟨⟨a, b'⟩, c'⟩ => (a, b', c'))
      (oracle' := fun req st => ProbComp.eval (F.preChallengeHandler κ msk b req st))
      (represent := fun p : Bool × CPRFState => p.2)
      (invariant := fun p : Bool × CPRFState =>
        p.1 = p.2.constrained.isSome ∧ (p.1 = false → p.2.challenged = none))
      (preserve := fun req ⟨hasC, st⟩ ⟨h1, h2⟩ a ⟨hasC', st'⟩ hsupp => by
        rcases req with ⟨op, x⟩
        cases op with
        | eval =>
          dsimp only [wrapPreChallengeHandler] at hsupp
          by_cases hc : hasC = false
          · subst hc
            have hnone : st.constrained = none := Option.isNone_iff_eq_none.mp (by simpa using h1)
            have hch : st.challenged = none := h2 rfl
            simp only [Bool.not_false, ite_true, Functor.map_map] at hsupp
            rw [run_interpret_map_query] at hsupp
            simp only [PMF.mem_support_map_iff, adaptiveHandler, hch] at hsupp
            rcases hsupp with ⟨⟨y, st''⟩, hmem, heq⟩
            cases heq
            by_cases hx : x.length = F.inLen κ
            · simp only [hx, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true,
                ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨by simp [hnone], fun _ => rfl⟩
            · simp only [hx, false_and, ite_false, ProbComp.eval_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨by simp [hnone], fun _ => hch⟩
          · have hct : hasC = true := by cases hasC <;> simp_all
            subst hct
            simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hsupp
            rw [run_interpret_pure_pair] at hsupp
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
            rcases hsupp with ⟨rfl, rfl, rfl⟩
            exact ⟨h1, by simp⟩
        | constrain =>
          dsimp only [wrapPreChallengeHandler] at hsupp
          by_cases hc : hasC = false ∧ F.validPolicy κ x = true
          · rcases hc with ⟨rfl, hvp⟩
            have hnone : st.constrained = none := Option.isNone_iff_eq_none.mp (by simpa using h1)
            have hch : st.challenged = none := h2 rfl
            simp only [Bool.not_false, hvp, Bool.and_self, ite_true, Functor.map_map] at hsupp
            rw [run_interpret_map_query] at hsupp
            simp only [PMF.mem_support_map_iff, adaptiveHandler, hnone, hch,
              Option.isNone_none, hvp, Bool.and_true, ite_true] at hsupp
            rcases hsupp with ⟨⟨y, st''⟩, hmem, heq⟩
            cases heq
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨csk, _, rfl, rfl⟩
            exact ⟨by simp, by simp⟩
          · have hcond : (!hasC && F.validPolicy κ x) = false := by
              cases hasC <;> cases hvp : F.validPolicy κ x <;> simp_all
            simp only [hcond, Bool.false_eq_true, ite_false] at hsupp
            rw [run_interpret_pure_pair] at hsupp
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
            rcases hsupp with ⟨rfl, rfl, rfl⟩
            exact ⟨h1, h2⟩
        | challenge =>
          dsimp only [wrapPreChallengeHandler] at hsupp
          by_cases hc : hasC = true
          · subst hc
            simp only [ite_true, Functor.map_map] at hsupp
            rw [run_interpret_map_query] at hsupp
            simp only [PMF.mem_support_map_iff, adaptiveHandler] at hsupp
            rcases hsupp with ⟨⟨y, st''⟩, hmem, heq⟩
            cases heq
            split_ifs at hmem
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨by simpa using h1, by simp⟩
            · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨y', _, rfl, rfl⟩
              exact ⟨by simpa using h1, by simp⟩
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨h1, by simp⟩
          · have hcf : hasC = false := Bool.eq_false_iff.mpr hc
            subst hcf
            simp only [Bool.false_eq_true, ite_false] at hsupp
            rw [run_interpret_pure_pair] at hsupp
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
            rcases hsupp with ⟨rfl, rfl, rfl⟩
            exact ⟨h1, h2⟩)
      (step := fun req ⟨hasC, st⟩ ⟨h1, h2⟩ => by
        rcases req with ⟨op, x⟩
        cases op with
        | eval =>
          dsimp only [wrapPreChallengeHandler, preChallengeHandler]
          by_cases hc : hasC = false
          · subst hc
            have hnone : st.constrained = none := Option.isNone_iff_eq_none.mp (by simpa using h1)
            have hch : st.challenged = none := h2 rfl
            simp only [Bool.not_false, ite_true, Functor.map_map]
            rw [run_interpret_map_query]
            simp only [pmf_norm, adaptiveHandler, hnone, hch, Option.isNone_none, Bool.true_and]
            by_cases hx : x.length = F.inLen κ
            · have htake : List.take (cap κ x) (F.eval κ msk x) = F.eval κ msk x :=
                List.take_of_length_le (hcap_eval κ msk x hx)
              simp [hx, htake]
            · simp [hx]
          · have hct : hasC = true := by cases hasC <;> simp_all
            subst hct
            have hnotnone : st.constrained.isNone = false := by
              cases hst : st.constrained <;> simp_all
            simp only [Bool.not_true, Bool.false_eq_true, ite_false, hnotnone, Bool.false_and]
            rw [run_interpret_pure_pair]
            simp only [pmf_norm]
        | constrain =>
          dsimp only [wrapPreChallengeHandler, preChallengeHandler]
          by_cases hc : hasC = false ∧ F.validPolicy κ x = true
          · rcases hc with ⟨rfl, hvp⟩
            have hnone : st.constrained = none := Option.isNone_iff_eq_none.mp (by simpa using h1)
            have hch : st.challenged = none := h2 rfl
            simp only [Bool.not_false, hvp, Bool.and_self, ite_true, Functor.map_map]
            rw [run_interpret_map_query]
            simp only [pmf_norm, adaptiveHandler, hnone, hch, Option.isNone_none, hvp,
              Bool.and_true, ite_true]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun csk hcsk => ?_
            have htake : List.take (cap κ x) csk = csk :=
              List.take_of_length_le (hcap_csk κ msk hmsk x csk hcsk)
            simp [htake]
          · have hcond : (!hasC && F.validPolicy κ x) = false := by
              cases hasC <;> cases hvp : F.validPolicy κ x <;> simp_all
            have hcond2 : (st.constrained.isNone && st.challenged.isNone && F.validPolicy κ x) =
                false := by
              cases hasC
              · have hvp : F.validPolicy κ x = false := by
                  cases hv : F.validPolicy κ x <;> simp_all
                simp [hvp]
              · have hnotnone : st.constrained.isNone = false := by
                  cases hst : st.constrained <;> simp_all
                simp [hnotnone]
            simp only [hcond, hcond2, Bool.false_eq_true, ite_false]
            rw [run_interpret_pure_pair]
            simp only [pmf_norm]
        | challenge =>
          dsimp only [wrapPreChallengeHandler, preChallengeHandler]
          by_cases hc : hasC = true
          · subst hc
            cases hst : st.constrained with
            | none => simp [hst] at h1
            | some C =>
              simp only [ite_true, Functor.map_map]
              rw [run_interpret_map_query]
              simp only [adaptiveHandler, hst]
              by_cases hguard : (st.challenged.isNone && (x.length == F.inLen κ) &&
                  !st.queried.contains x && (F.evalPolicy κ C x == false)) = true
              · have hx : x.length = F.inLen κ := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hguard
                  exact hguard.1.1.2
                simp only [hguard, ite_true]
                cases b
                · have htake : List.take (cap κ x) (F.eval κ msk x) = F.eval κ msk x :=
                    List.take_of_length_le (hcap_eval κ msk x hx)
                  simp only [Bool.not_false, ite_true, pmf_norm, htake]
                · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pmf_norm,
                    BitString.eval_sampleList]
                  refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
                  have hylen : y.length = F.outLen κ :=
                    BitString.length_of_mem_support_uniformList hy
                  have htake : List.take (cap κ x) y = y :=
                    List.take_of_length_le (by rw [hylen]; dsimp only [cap]; omega)
                  simp only [htake]
              · have hgf : (st.challenged.isNone && (x.length == F.inLen κ) &&
                    !st.queried.contains x && (F.evalPolicy κ C x == false)) = false := by
                  cases h : (st.challenged.isNone && (x.length == F.inLen κ) &&
                    !st.queried.contains x && (F.evalPolicy κ C x == false)) <;> simp_all
                simp only [hgf, Bool.false_eq_true, ite_false, pmf_norm, List.take_nil]
          · have hcf : hasC = false := Bool.eq_false_iff.mpr hc
            subst hcf
            have hnone : st.constrained = none := Option.isNone_iff_eq_none.mp (by simpa using h1)
            simp only [Bool.false_eq_true, ite_false, hnone]
            rw [run_interpret_pure_pair]
            simp only [pmf_norm])
      (adv κ []) (false, CPRFState.init) ⟨by simp [CPRFState.init], fun _ => rfl⟩
    have hfst := congrArg (PMF.map Prod.fst) hsim
    simpa only [PMF.map, Function.comp_def, StateT.run, PMF.bind_bind, PMF.pure_bind] using hfst
  have hneg := h (wrapPreChallenge F cap adv) hwrapped_ppt
  simpa only [hgame_eq] using hneg

end ConstrainedPRF

end Papers.arxiv_2608_03174
