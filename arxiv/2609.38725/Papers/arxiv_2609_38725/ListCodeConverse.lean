module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Papers.arxiv_2609_38725.NonasymptoticConverse

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_38725.SphericalCap

/-!
# Kostina–Verdú List-Code Comparison for GMS–BLEC Coding

Comparison of the non-asymptotic GMS–BLEC converse with the Lebesgue-volume Kostina–Verdú
hypothesis-testing list-code converse for `arXiv:2609.38725v2` under standard Lean axioms:

1. **Hypothesis-testing minimum $Q$-mass and list codes**: `hypothesisTestingBeta`,
   deterministic and randomized Lebesgue-volume list codes (`DeterministicListCode`,
   `RandomizedListCode.{u, v}`), embeddings `DeterministicListCode.toRandomized.{u, v}`, and
   reductions `DeterministicJSCCCode.toListCode` and `RandomizedJSCCCode.toListCode.{u}`.
2. **Comparison measures and likelihood-ratio symmetry**: `listComparisonP`, `listComparisonQ`,
   `blecBlockChannel_eq_mul_blecMarginalOutput`, `listComparisonTest`,
   `testPower_listComparisonTest_eq`, and `lintegral_listComparisonTest_eq`.
3. **Comparison theorems**: `list_converse_of_nonasymptoticConverseBound`,
   `hypothesisTestingBeta_le_of_listCode.{u, v}`, and
   `hypothesisTestingBeta_le_of_deterministicListCode`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Appendix E.1 (`\label{list_code_converse}`,
  L3022–3223).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Hypothesis-testing minimum Q-mass and list codes -/

/-- Binary hypothesis-testing minimum $Q$-mass
$\beta_\alpha(P, Q) = \inf_{\varphi : \int \varphi\,dP \ge \alpha} \int \varphi\,dQ$ over all
randomized hypothesis tests `ProbabilityTheory.IsRandomizedTest φ` with power at least `α` under
`P`, valued in `ℝ≥0∞` so $\sigma$-finite measures `Q` require no integrability side conditions. -/
def hypothesisTestingBeta {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P Q : Measure Ω) : ℝ≥0∞ :=
  ⨅ (φ : Ω → ℝ) (_ : ProbabilityTheory.IsRandomizedTest φ)
    (_ : α ≤ ProbabilityTheory.testPower φ P),
    ∫⁻ ω, ENNReal.ofReal (φ ω) ∂Q

lemma hypothesisTestingBeta_def {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P Q : Measure Ω) :
    hypothesisTestingBeta α P Q =
      ⨅ (φ : Ω → ℝ) (_ : ProbabilityTheory.IsRandomizedTest φ)
        (_ : α ≤ ProbabilityTheory.testPower φ P),
        ∫⁻ ω, ENNReal.ofReal (φ ω) ∂Q := by
  rw [hypothesisTestingBeta]

/-- Any admissible randomized test `φ` with `testPower φ P ≥ α` upper-bounds
`hypothesisTestingBeta α P Q`. -/
theorem hypothesisTestingBeta_le_of_test {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {P Q : Measure Ω} {φ : Ω → ℝ} (hφ : ProbabilityTheory.IsRandomizedTest φ)
    (hpow : α ≤ ProbabilityTheory.testPower φ P) :
    hypothesisTestingBeta α P Q ≤ ∫⁻ ω, ENNReal.ofReal (φ ω) ∂Q :=
  iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le _ hpow))

private lemma measurableSet_prod_discrete {α β : Type*} [MeasurableSpace α] [Countable β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] {S : β → Set α}
    (hS : ∀ b, MeasurableSet (S b)) :
    MeasurableSet {ab : α × β | ab.1 ∈ S ab.2} := by
  have heq : {ab : α × β | ab.1 ∈ S ab.2} = ⋃ b : β, S b ×ˢ ({b} : Set β) := by
    ext ⟨a, b⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun b ↦ (hS b).prod (measurableSet_singleton b)

/-- Deterministic $(n, k)$ Lebesgue-volume list code mapping source vectors in
`EuclideanSpace ℝ (Fin k)` to `n` blocks and each channel output `y` to a measurable list subset
`decList y ⊆ EuclideanSpace ℝ (Fin k)`. -/
structure DeterministicListCode (m n k : ℕ) where
  /-- Measurable source–channel encoder. -/
  enc : EuclideanSpace ℝ (Fin k) → (Fin n → BlockSymbol m)
  /-- Measurability of `enc`. -/
  measurable_enc : Measurable enc
  /-- Measurable list decoder mapping each output `y` to a subset of
  `EuclideanSpace ℝ (Fin k)`. -/
  decList : (Fin n → ErasureSymbol m) → Set (EuclideanSpace ℝ (Fin k))
  /-- Measurability of each decoded list `decList y`. -/
  measurableSet_decList : ∀ y, MeasurableSet (decList y)

/-- List-decoding error probability $\mathbb{P}[S^k \notin \mathcal{L}(Y^n)]$ of a deterministic
list code over `blecBlockChannel m n p`. -/
def DeterministicListCode.errorProb {m n k : ℕ} (C : DeterministicListCode m n k)
    (p : Fin n → ℝ) (σ : ℝ) : ℝ :=
  ((gaussianSourceMeasure k σ).compProd
      ((blecBlockKernel m n p).comap C.enc C.measurable_enc)).real
    {sy | sy.1 ∉ C.decList sy.2}

lemma DeterministicListCode.errorProb_def {m n k : ℕ} (C : DeterministicListCode m n k)
    (p : Fin n → ℝ) (σ : ℝ) :
    C.errorProb p σ =
      ((gaussianSourceMeasure k σ).compProd
          ((blecBlockKernel m n p).comap C.enc C.measurable_enc)).real
        {sy | sy.1 ∉ C.decList sy.2} := by
  rw [DeterministicListCode.errorProb]

/-- Admissibility of a deterministic $(\epsilon, L, \mathrm{volume})$ list code: list-decoding
error probability at most `ε` and Lebesgue list volume at most `L` for every channel output. -/
def DeterministicListCode.IsAdmissible {m n k : ℕ} (C : DeterministicListCode m n k)
    (p : Fin n → ℝ) (σ ε L : ℝ) : Prop :=
  C.errorProb p σ ≤ ε ∧ ∀ y, volume (C.decList y) ≤ ENNReal.ofReal L

lemma DeterministicListCode.isAdmissible_def {m n k : ℕ} (C : DeterministicListCode m n k)
    (p : Fin n → ℝ) (σ ε L : ℝ) :
    C.IsAdmissible p σ ε L =
      (C.errorProb p σ ≤ ε ∧ ∀ y, volume (C.decList y) ≤ ENNReal.ofReal L) := by
  rw [DeterministicListCode.IsAdmissible]

/-- Canonical list code induced by a deterministic JSCC code `C` via
`y ↦ distortionBall d (C.dec y)`. -/
def DeterministicJSCCCode.toListCode {m n k : ℕ} (C : DeterministicJSCCCode m n k) (d : ℝ) :
    DeterministicListCode m n k where
  enc := C.enc
  measurable_enc := C.measurable_enc
  decList y := distortionBall d (C.dec y)
  measurableSet_decList y := measurableSet_distortionBall d (C.dec y)

@[simp]
theorem DeterministicJSCCCode.toListCode_errorProb {m n k : ℕ} (C : DeterministicJSCCCode m n k)
    (p : Fin n → ℝ) (σ d : ℝ) :
    (C.toListCode d).errorProb p σ = C.excessDistortionProb p σ d := by
  rw [DeterministicListCode.errorProb_def]
  change ((gaussianSourceMeasure k σ).compProd
      ((blecBlockKernel m n p).comap C.enc C.measurable_enc)).real
        {sy | sy.1 ∉ distortionBall d (C.dec sy.2)} =
    ((gaussianSourceMeasure k σ).compProd
      ((blecBlockKernel m n p).comap C.enc C.measurable_enc)).real
        {sy | (k : ℝ) * d < ‖sy.1 - C.dec sy.2‖ ^ 2}
  congr 1
  ext sy
  simp only [mem_ofPred_eq, mem_distortionBall, not_le, norm_sub_rev]

/-- Every admissible deterministic $(d, \epsilon, n, k)$ source–channel code (`d ≥ 0`) induces an
admissible $(\epsilon, v_{k, d}, \mathrm{volume})$ deterministic list code. -/
theorem DeterministicJSCCCode.isAdmissible_toListCode {m n k : ℕ}
    {C : DeterministicJSCCCode m n k} {p : Fin n → ℝ} {σ d ε : ℝ} (hd : 0 ≤ d)
    (hC : C.IsAdmissible p σ d ε) :
    (C.toListCode d).IsAdmissible p σ ε (distortionBallVolume k d) := by
  rw [DeterministicListCode.isAdmissible_def]
  refine ⟨?_, fun y ↦ (volume_distortionBall hd (C.dec y)).le⟩
  rwa [C.toListCode_errorProb]

/-- Randomized $(n, k)$ Lebesgue-volume list code allowing shared/private coding randomness
`(Seed, seedLaw)` together with a Markov-kernel encoder, a Markov-kernel decoder valued in an
auxiliary measurable outcome space `DecOut`, and a jointly measurable decoded list assignment
`listOf : DecOut → Set (EuclideanSpace ℝ (Fin k))`. -/
structure RandomizedListCode.{u, v} (m n k : ℕ) where
  /-- Randomness space shared between (or factorized across) the encoder and decoder. -/
  Seed : Type u
  /-- Measurable space structure on `Seed`. -/
  [measurableSpaceSeed : MeasurableSpace Seed]
  /-- Probability law of the source- and channel-independent coding seed. -/
  seedLaw : Measure Seed
  /-- `seedLaw` is a probability measure. -/
  [isProbabilityMeasureSeedLaw : IsProbabilityMeasure seedLaw]
  /-- Markov-kernel encoder mapping `(ω, s^k)` to a distribution over `X^n`. -/
  encKernel : Kernel (Seed × EuclideanSpace ℝ (Fin k)) (Fin n → BlockSymbol m)
  /-- `encKernel` is a Markov kernel. -/
  [isMarkovKernelEnc : IsMarkovKernel encKernel]
  /-- Measurable space of randomized decoder outcomes indexing decoded lists. -/
  DecOut : Type v
  /-- Measurable space structure on `DecOut`. -/
  [measurableSpaceDecOut : MeasurableSpace DecOut]
  /-- Markov-kernel decoder mapping `(ω, y^n)` to a distribution over `DecOut`. -/
  decKernel : Kernel (Seed × (Fin n → ErasureSymbol m)) DecOut
  /-- `decKernel` is a Markov kernel. -/
  [isMarkovKernelDec : IsMarkovKernel decKernel]
  /-- Decoded subset of `EuclideanSpace ℝ (Fin k)` indexed by a decoder outcome `z : DecOut`. -/
  listOf : DecOut → Set (EuclideanSpace ℝ (Fin k))
  /-- Joint measurability of `{sz : EuclideanSpace ℝ (Fin k) × DecOut | sz.1 ∈ listOf sz.2}`. -/
  measurableSet_list :
    MeasurableSet {sz : EuclideanSpace ℝ (Fin k) × DecOut | sz.1 ∈ listOf sz.2}

attribute [instance] RandomizedListCode.measurableSpaceSeed
  RandomizedListCode.isProbabilityMeasureSeedLaw
  RandomizedListCode.isMarkovKernelEnc
  RandomizedListCode.measurableSpaceDecOut
  RandomizedListCode.isMarkovKernelDec

/-- Measurability of each individual decoded list `C.listOf z`. -/
theorem RandomizedListCode.measurableSet_listOf.{u, v} {m n k : ℕ}
    (C : RandomizedListCode.{u, v} m n k) (z : C.DecOut) :
    MeasurableSet (C.listOf z) :=
  C.measurableSet_list.preimage (measurable_id.prodMk measurable_const)

/-- Joint probability measure over `(((Seed × ℝ^k) × X^n) × Y^n) × DecOut` induced by a
randomized list code `C`, Gaussian source `gaussianSourceMeasure k σ`, and `blecBlockKernel`. -/
def RandomizedListCode.jointLaw.{u, v} {m n k : ℕ} (C : RandomizedListCode.{u, v} m n k)
    (p : Fin n → ℝ) (σ : ℝ) :
    Measure
      ((((C.Seed × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
          (Fin n → ErasureSymbol m)) ×
        C.DecOut) :=
  let μ0 := C.seedLaw.prod (gaussianSourceMeasure k σ)
  let μ1 := μ0.compProd C.encKernel
  let κY := (blecBlockKernel m n p).comap Prod.snd measurable_snd
  let μ2 := μ1.compProd κY
  let κZ := C.decKernel.comap (fun w ↦ (w.1.1.1, w.2)) (by fun_prop)
  μ2.compProd κZ

lemma RandomizedListCode.jointLaw_def.{u, v} {m n k : ℕ} (C : RandomizedListCode.{u, v} m n k)
    (p : Fin n → ℝ) (σ : ℝ) :
    C.jointLaw p σ =
      ((C.seedLaw.prod (gaussianSourceMeasure k σ)).compProd C.encKernel
          |>.compProd ((blecBlockKernel m n p).comap Prod.snd measurable_snd)).compProd
        (C.decKernel.comap (fun w ↦ (w.1.1.1, w.2)) (by fun_prop)) := by
  rw [RandomizedListCode.jointLaw]

/-- `RandomizedListCode.jointLaw` is a probability measure. -/
instance instIsProbabilityMeasureRandomizedListJointLaw.{u, v} {m n k : ℕ}
    (C : RandomizedListCode.{u, v} m n k) (p : Fin n → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (C.jointLaw p σ) := by
  rw [RandomizedListCode.jointLaw_def]
  infer_instance

/-- List-decoding error probability $\mathbb{P}[S^k \notin \mathcal{L}(Z)]$ of a randomized list
code over `blecBlockChannel m n p`. -/
def RandomizedListCode.errorProb.{u, v} {m n k : ℕ} (C : RandomizedListCode.{u, v} m n k)
    (p : Fin n → ℝ) (σ : ℝ) : ℝ :=
  (C.jointLaw p σ).real {w | w.1.1.1.2 ∉ C.listOf w.2}

lemma RandomizedListCode.errorProb_def.{u, v} {m n k : ℕ} (C : RandomizedListCode.{u, v} m n k)
    (p : Fin n → ℝ) (σ : ℝ) :
    C.errorProb p σ = (C.jointLaw p σ).real {w | w.1.1.1.2 ∉ C.listOf w.2} := by
  rw [RandomizedListCode.errorProb]

/-- Admissibility of a randomized $(\epsilon, L, \mathrm{volume})$ list code: list-decoding error
probability at most `ε`, and for every channel output `y` the Lebesgue volume of the random
decoded list is at most `L` almost surely under `seedLaw ⊗ₘ decKernel(·, y)`. -/
def RandomizedListCode.IsAdmissible.{u, v} {m n k : ℕ} (C : RandomizedListCode.{u, v} m n k)
    (p : Fin n → ℝ) (σ ε L : ℝ) : Prop :=
  C.errorProb p σ ≤ ε ∧
    ∀ y : Fin n → ErasureSymbol m,
      ∀ᵐ wz ∂(C.seedLaw.compProd
        (C.decKernel.comap (fun ω ↦ (ω, y)) (measurable_id.prodMk measurable_const))),
        volume (C.listOf wz.2) ≤ ENNReal.ofReal L

lemma RandomizedListCode.isAdmissible_def.{u, v} {m n k : ℕ} (C : RandomizedListCode.{u, v} m n k)
    (p : Fin n → ℝ) (σ ε L : ℝ) :
    C.IsAdmissible p σ ε L =
      (C.errorProb p σ ≤ ε ∧
        ∀ y : Fin n → ErasureSymbol m,
          ∀ᵐ wz ∂(C.seedLaw.compProd
            (C.decKernel.comap (fun ω ↦ (ω, y)) (measurable_id.prodMk measurable_const))),
            volume (C.listOf wz.2) ≤ ENNReal.ofReal L) := by
  rw [RandomizedListCode.IsAdmissible]

/-- Canonical embedding of a deterministic list code as a randomized list code with `PUnit` seed
and `ULift (Fin n → ErasureSymbol m)` decoder output space. -/
def DeterministicListCode.toRandomized.{u, v} {m n k : ℕ} (C : DeterministicListCode m n k) :
    RandomizedListCode.{u, v} m n k where
  Seed := PUnit.{u + 1}
  seedLaw := Measure.dirac PUnit.unit
  encKernel := Kernel.deterministic (fun q ↦ C.enc q.2) (C.measurable_enc.comp measurable_snd)
  DecOut := ULift.{v} (Fin n → ErasureSymbol m)
  decKernel := Kernel.deterministic (fun q ↦ ULift.up q.2) (measurable_up.comp measurable_snd)
  listOf z := C.decList z.down
  measurableSet_list :=
    (measurableSet_prod_discrete C.measurableSet_decList).preimage
      (measurable_fst.prodMk (measurable_down.comp measurable_snd))

@[simp]
theorem DeterministicListCode.toRandomized_errorProb.{u, v} {m n k : ℕ}
    (C : DeterministicListCode m n k) (p : Fin n → ℝ) (σ : ℝ) :
    (C.toRandomized.{u, v}).errorProb p σ = C.errorProb p σ := by
  let E := EuclideanSpace ℝ (Fin k)
  let XSeq := Fin n → BlockSymbol m
  let YSeq := Fin n → ErasureSymbol m
  have hE :
      MeasurableSet
        {w : ((((PUnit.{u + 1} × E) × XSeq) × YSeq) × ULift.{v} YSeq) |
          w.1.1.1.2 ∉ C.decList w.2.down} :=
    (C.toRandomized.{u, v}).measurableSet_list.compl.preimage
      ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        measurable_snd)
  have hE' : MeasurableSet {sy : E × YSeq | sy.1 ∉ C.decList sy.2} :=
    (measurableSet_prod_discrete C.measurableSet_decList).compl
  have h1 : MeasurableSet {u : ((PUnit.{u + 1} × E) × XSeq) × YSeq | u.1.1.2 ∉ C.decList u.2} :=
    hE'.preimage
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  rw [RandomizedListCode.errorProb_def, DeterministicListCode.errorProb_def,
    measureReal_def, measureReal_def]
  congr 1
  change
    ((((Measure.dirac PUnit.unit).prod (gaussianSourceMeasure k σ)).compProd
          (Kernel.deterministic (fun q : PUnit.{u + 1} × E ↦ C.enc q.2)
            (C.measurable_enc.comp measurable_snd))).compProd
        ((blecBlockKernel m n p).comap Prod.snd measurable_snd)).compProd
        ((Kernel.deterministic (fun q : PUnit.{u + 1} × YSeq ↦ ULift.up.{v} q.2)
          (measurable_up.comp measurable_snd)).comap
          (fun w ↦ (w.1.1.1, w.2)) (by fun_prop))
        {w | w.1.1.1.2 ∉ C.decList w.2.down} =
      ((gaussianSourceMeasure k σ).compProd
        ((blecBlockKernel m n p).comap C.enc C.measurable_enc)) {sy | sy.1 ∉ C.decList sy.2}
  rw [Measure.compProd_apply hE]
  simp_rw [Kernel.comap_apply, Kernel.deterministic_apply]
  have hpre1 :
      ∀ u : ((PUnit.{u + 1} × E) × XSeq) × YSeq,
        Measure.dirac (ULift.up u.2)
            (Prod.mk u ⁻¹' {w | w.1.1.1.2 ∉ C.decList w.2.down}) =
          ({u' | u'.1.1.2 ∉ C.decList u'.2} : Set _).indicator 1 u := by
    intro u
    rw [Measure.dirac_apply' _ (hE.preimage measurable_prodMk_left)]
    rfl
  simp_rw [hpre1]
  rw [lintegral_indicator_one h1, Measure.compProd_apply h1]
  simp_rw [Kernel.comap_apply]
  have hf_meas :
      Measurable fun a : (PUnit.{u + 1} × E) × XSeq ↦
        blecBlockKernel m n p a.2 (Prod.mk a ⁻¹' {u | u.1.1.2 ∉ C.decList u.2}) :=
    Kernel.measurable_kernel_prodMk_left
      (κ := (blecBlockKernel m n p).comap Prod.snd measurable_snd) h1
  rw [Measure.lintegral_compProd hf_meas]
  simp_rw [Kernel.deterministic_apply]
  have hdirac_int :
      ∀ qs : PUnit.{u + 1} × E,
        (∫⁻ x, blecBlockKernel m n p x
            (Prod.mk (qs, x) ⁻¹' {u | u.1.1.2 ∉ C.decList u.2})
          ∂Measure.dirac (C.enc qs.2)) =
          blecBlockKernel m n p (C.enc qs.2) {y | qs.2 ∉ C.decList y} := by
    intro qs
    have hsec : MeasurableSet {xy : XSeq × YSeq | qs.2 ∉ C.decList xy.2} :=
      measurable_snd (MeasurableSet.of_discrete (s := {y : YSeq | qs.2 ∉ C.decList y}))
    have hm :
        Measurable fun x : XSeq ↦ blecBlockKernel m n p x {y | qs.2 ∉ C.decList y} :=
      Kernel.measurable_kernel_prodMk_left hsec
    exact lintegral_dirac' _ hm
  rw [lintegral_congr fun qs ↦ hdirac_int qs]
  have hprod_meas :
      Measurable fun a : PUnit.{u + 1} × E ↦
        blecBlockKernel m n p (C.enc a.2) {y | a.2 ∉ C.decList y} :=
    (Kernel.measurable_kernel_prodMk_left
      (κ := (blecBlockKernel m n p).comap C.enc C.measurable_enc) hE').comp measurable_snd
  rw [MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable, lintegral_dirac,
    Measure.compProd_apply hE']
  rfl

/-- Every admissible deterministic $(\epsilon, L, \mathrm{volume})$ list code embeds as an
admissible randomized list code at arbitrary universe levels `(u, v)`. -/
theorem DeterministicListCode.isAdmissible_toRandomized.{u, v} {m n k : ℕ}
    {C : DeterministicListCode m n k} {p : Fin n → ℝ} {σ ε L : ℝ}
    (hC : C.IsAdmissible p σ ε L) :
    (C.toRandomized.{u, v}).IsAdmissible p σ ε L := by
  rw [DeterministicListCode.isAdmissible_def] at hC
  rw [RandomizedListCode.isAdmissible_def]
  refine ⟨?_, fun _ ↦ Filter.Eventually.of_forall fun wz ↦ hC.2 wz.2.down⟩
  simpa [DeterministicListCode.toRandomized_errorProb] using hC.1

/-- Canonical randomized list code induced by a randomized JSCC code `C` via
`z ↦ distortionBall d z`. -/
def RandomizedJSCCCode.toListCode.{u} {m n k : ℕ} (C : RandomizedJSCCCode.{u} m n k)
    (d : ℝ) : RandomizedListCode.{u, 0} m n k where
  Seed := C.Seed
  seedLaw := C.seedLaw
  encKernel := C.encKernel
  DecOut := EuclideanSpace ℝ (Fin k)
  decKernel := C.decKernel
  listOf z := distortionBall d z
  measurableSet_list :=
    measurableSet_le
      (((continuous_norm.pow 2).measurable).comp (measurable_snd.sub measurable_fst))
      measurable_const

@[simp]
theorem RandomizedJSCCCode.toListCode_errorProb.{u} {m n k : ℕ}
    (C : RandomizedJSCCCode.{u} m n k) (p : Fin n → ℝ) (σ d : ℝ) :
    (C.toListCode.{u} d).errorProb p σ = C.excessDistortionProb p σ d := by
  rw [RandomizedListCode.errorProb_def]
  change (C.jointLaw p σ).real {w | w.1.1.1.2 ∉ distortionBall d w.2} =
    (C.jointLaw p σ).real {w | (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2}
  congr 1
  ext w
  simp only [mem_ofPred_eq, mem_distortionBall, not_le, norm_sub_rev]

/-- Every admissible randomized $(d, \epsilon, n, k)$ source–channel code (`d ≥ 0`) induces an
admissible $(\epsilon, v_{k, d}, \mathrm{volume})$ randomized list code. -/
theorem RandomizedJSCCCode.isAdmissible_toListCode.{u} {m n k : ℕ}
    {C : RandomizedJSCCCode.{u} m n k} {p : Fin n → ℝ} {σ d ε : ℝ} (hd : 0 ≤ d)
    (hC : C.IsAdmissible p σ d ε) :
    (C.toListCode.{u} d).IsAdmissible p σ ε (distortionBallVolume k d) := by
  rw [RandomizedListCode.isAdmissible_def]
  refine ⟨?_, fun _ ↦ Filter.Eventually.of_forall fun wz ↦ (volume_distortionBall hd wz.2).le⟩
  rw [C.toListCode_errorProb.{u}]
  exact hC

/-! ### 2. Comparison measures, likelihood-ratio symmetry, and auxiliary test -/

/-- Joint product probability measure $P_{x^n} = P_{S^k} \otimes P_{Y^n \mid X^n = x^n}$ on
`EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m)` for reference input `x`. -/
def listComparisonP (m n k : ℕ) (p : Fin n → ℝ) (σ : ℝ) (x : Fin n → BlockSymbol m) :
    Measure (EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m)) :=
  (gaussianSourceMeasure k σ).prod (blecBlockChannel m n p x).toMeasure

lemma listComparisonP_def (m n k : ℕ) (p : Fin n → ℝ) (σ : ℝ) (x : Fin n → BlockSymbol m) :
    listComparisonP m n k p σ x =
      (gaussianSourceMeasure k σ).prod (blecBlockChannel m n p x).toMeasure := by
  rw [listComparisonP]

/-- `listComparisonP` is a probability measure. -/
instance instIsProbabilityMeasureListComparisonP (m n k : ℕ) (p : Fin n → ℝ) (σ : ℝ)
    (x : Fin n → BlockSymbol m) :
    IsProbabilityMeasure (listComparisonP m n k p σ x) := by
  rw [listComparisonP_def]
  infer_instance

/-- Auxiliary $\sigma$-finite product measure $Q = \mathrm{volume} \otimes P_{\overline{Y}^n}$ on
`EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m)`. -/
def listComparisonQ (m n k : ℕ) (p : Fin n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin k))).prod (blecMarginalOutput m n p).toMeasure

lemma listComparisonQ_def (m n k : ℕ) (p : Fin n → ℝ) :
    listComparisonQ m n k p =
      (volume : Measure (EuclideanSpace ℝ (Fin k))).prod
        (blecMarginalOutput m n p).toMeasure := by
  rw [listComparisonQ]

/-- Deterministic indicator test $T_{x^n}(s^k, y^n) = \mathbf{1}\{\mathrm{IsDecoderConsistent}\,
x^n\,y^n \wedge \|s^k\| \le \sqrt{k d}\,2^{m j(y^n) / k}\}$. -/
def listComparisonTest (m n k : ℕ) (d : ℝ) (x : Fin n → BlockSymbol m)
    (sy : EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m)) : ℝ :=
  if IsDecoderConsistent x sy.2 ∧
      ‖sy.1‖ ≤ √((k : ℝ) * d) * (2 : ℝ) ^ (((m * unerasedCount sy.2 : ℕ) : ℝ) / (k : ℝ))
    then 1 else 0

lemma listComparisonTest_def (m n k : ℕ) (d : ℝ) (x : Fin n → BlockSymbol m)
    (sy : EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m)) :
    listComparisonTest m n k d x sy =
      if IsDecoderConsistent x sy.2 ∧
           ‖sy.1‖ ≤ √((k : ℝ) * d) * (2 : ℝ) ^ (((m * unerasedCount sy.2 : ℕ) : ℝ) / (k : ℝ))
        then 1 else 0 := by
  rw [listComparisonTest]

/-- `listComparisonTest m n k d x` is a measurable `{0, 1}`-valued randomized test. -/
theorem isRandomizedTest_listComparisonTest (m n k : ℕ) (d : ℝ) (x : Fin n → BlockSymbol m) :
    ProbabilityTheory.IsRandomizedTest (listComparisonTest m n k d x) := by
  classical
  let S : (Fin n → ErasureSymbol m) → Set (EuclideanSpace ℝ (Fin k)) := fun y ↦
    if IsDecoderConsistent x y then
      Metric.closedBall 0
        (√((k : ℝ) * d) * (2 : ℝ) ^ (((m * unerasedCount y : ℕ) : ℝ) / (k : ℝ)))
    else ∅
  have hS : ∀ y, MeasurableSet (S y) := fun y ↦ by
    dsimp [S]
    split_ifs <;> simp [Metric.isClosed_closedBall.measurableSet]
  have heq :
      listComparisonTest m n k d x =
        {sy : EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m) |
          sy.1 ∈ S sy.2}.indicator 1 := by
    funext ⟨s, y⟩
    change listComparisonTest m n k d x (s, y) = if s ∈ S y then 1 else 0
    rw [listComparisonTest_def]
    by_cases hc : IsDecoderConsistent x y
    · simp only [S, hc, true_and, ↓reduceIte, Metric.mem_closedBall, dist_zero_right]
    · simp only [S, hc, false_and, ↓reduceIte, mem_empty_iff_false]
  rw [heq]
  exact ProbabilityTheory.isRandomizedTest_indicator_one (measurableSet_prod_discrete hS)

private lemma sum_blecErasureSetPMF_mul_card {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (f : ℕ → ℝ) :
    (∑ A : Finset (Fin n), (blecErasureSetPMF p A).toReal * f A.card) =
      ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * f j := by
  have huniv :
      (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.range (n + 1)).biUnion
          (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      true_iff]
    exact ⟨A.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A),
      Finset.subset_univ A, rfl⟩
  have hdisj :
      ((Finset.range (n + 1) : Set ℕ)).PairwiseDisjoint
        (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [huniv, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [erasureCountPMF_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
  have hnn : 0 ≤ (∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2)
      (Finset.prod_nonneg fun i _ ↦ (hp i).1)
  rw [blecErasureSetPMF_apply hp, ENNReal.toReal_ofReal hnn, hcard]

private lemma lintegral_toMeasure_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (q : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂q.toMeasure = ∑ a : α, q a * f a := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [q.toMeasure_apply_singleton a (measurableSet_singleton a), mul_comm]

/-- Exact power of `listComparisonTest` under `listComparisonP`:
$\int T_{x^n}\,d P_{x^n} = \sum_{j=0}^n \pi_j F_{\chi_k^2}(k \delta 2^{2 m j / k})$. -/
theorem testPower_listComparisonTest_eq (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d)
    (x : Fin n → BlockSymbol m) :
    ProbabilityTheory.testPower (listComparisonTest m n k d x) (listComparisonP m n k p σ x) =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          cdf (TauCeti.Probability.chiSquaredMeasure k)
            ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j) : ℝ) / (k : ℝ))) := by
  classical
  have hT := isRandomizedTest_listComparisonTest m n k d x
  have hint := hT.integrable (listComparisonP m n k p σ x)
  rw [ProbabilityTheory.testPower_def, listComparisonP_def, integral_prod_symm _ hint,
    blecBlockChannel_eq_map_blecMaskOutput m n hp x,
    ← PMF.toMeasure_map _ (blecErasureSetPMF p) Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hg_int : Integrable
      (fun A : Finset (Fin n) ↦
        ∫ s, listComparisonTest m n k d x (s, blecMaskOutput A x) ∂gaussianSourceMeasure k σ)
      (blecErasureSetPMF p).toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun A ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun s ↦ hT.nonneg (s, blecMaskOutput A x))]
      calc ∫ s, listComparisonTest m n k d x (s, blecMaskOutput A x) ∂gaussianSourceMeasure k σ
          ≤ ∫ _ : EuclideanSpace ℝ (Fin k), (1 : ℝ) ∂gaussianSourceMeasure k σ :=
            integral_mono
              (Integrable.of_mem_Icc 0 1
                (hT.measurable.comp (measurable_id.prodMk measurable_const)).aemeasurable
                (ae_of_all _ fun s ↦ hT.mem_Icc (s, blecMaskOutput A x)))
              (integrable_const 1) (fun s ↦ hT.le_one (s, blecMaskOutput A x))
        _ = 1 := by rw [integral_const, probReal_univ, one_smul])
  rw [integral_fintype hg_int]
  simp only [smul_eq_mul]
  have hpmf_real : ∀ A : Finset (Fin n),
      (blecErasureSetPMF p).toMeasure.real {A} = (blecErasureSetPMF p A).toReal := fun A ↦ by
    rw [Measure.real,
      (blecErasureSetPMF p).toMeasure_apply_singleton A (measurableSet_singleton A)]
  simp_rw [hpmf_real]
  have hinner : ∀ A : Finset (Fin n),
      ∫ s, listComparisonTest m n k d x (s, blecMaskOutput A x) ∂gaussianSourceMeasure k σ =
        cdf (TauCeti.Probability.chiSquaredMeasure k)
          ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * A.card) : ℝ) / (k : ℝ))) := by
    intro A
    let R : ℝ := √((k : ℝ) * d) * (2 : ℝ) ^ (((m * A.card : ℕ) : ℝ) / (k : ℝ))
    have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg zero_le_two _)
    have hfun : (fun s : EuclideanSpace ℝ (Fin k) ↦
        listComparisonTest m n k d x (s, blecMaskOutput A x)) =
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R).indicator 1 := by
      funext s
      change listComparisonTest m n k d x (s, blecMaskOutput A x) =
        if s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R then 1 else 0
      simp only [listComparisonTest_def, isDecoderConsistent_blecMaskOutput A x,
        unerasedCount_blecMaskOutput A x, true_and, Metric.mem_closedBall, dist_zero_right, R]
    rw [hfun, integral_indicator_one Metric.isClosed_closedBall.measurableSet,
      gaussianSourceMeasure_real_closedBall_zero hσ hR]
    congr 1
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul zero_le_two]
    have hexp : (((m * A.card : ℕ) : ℝ) / (k : ℝ)) * ((2 : ℕ) : ℝ) =
        (2 * (m * A.card) : ℝ) / (k : ℝ) := by push_cast; ring
    rw [hexp]; ring
  simp_rw [hinner]
  exact sum_blecErasureSetPMF_mul_card hp fun j ↦
    cdf (TauCeti.Probability.chiSquaredMeasure k)
      ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j) : ℝ) / (k : ℝ)))

private lemma blecMarginalOutput_blecMaskOutput (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (A : Finset (Fin n)) (x : Fin n → BlockSymbol m) :
    blecMarginalOutput m n p (blecMaskOutput A x) =
      blecErasureSetPMF p A * ((2 : ℝ≥0∞) ^ (m * A.card))⁻¹ := by
  rw [blecMarginalOutput_eq_pi, PMF.pi_apply, ← Finset.prod_compl_mul_prod A, mul_comm]
  have h1 : ∏ i ∈ A, blecSingleMarginal m (p i) (blecMaskOutput A x i) =
      (∏ i ∈ A, ENNReal.ofReal (1 - p i)) * ((2 : ℝ≥0∞) ^ (m * A.card))⁻¹ := by
    have hterm : ∀ i ∈ A, blecSingleMarginal m (p i) (blecMaskOutput A x i) =
        ENNReal.ofReal (1 - p i) * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
      intro i hi
      simp only [blecMaskOutput_apply, hi, ↓reduceIte,
        blecSingleMarginal_apply_block (hp i) (x i)]
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      ← ENNReal.inv_pow, ← pow_mul]
  have h2 : ∏ i ∈ Aᶜ, blecSingleMarginal m (p i) (blecMaskOutput A x i) =
      ∏ i ∈ Aᶜ, ENNReal.ofReal (p i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hni : i ∉ A := Finset.mem_compl.mp hi
    simp [hni, blecSingleMarginal_apply_erasure (hp i)]
  rw [h1, h2, mul_right_comm, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hp i).2),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hp i).1),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2),
    blecErasureSetPMF_apply hp]

/-- Exact likelihood-ratio symmetry relation between `blecBlockChannel` and `blecMarginalOutput`:
`P_{Y^n | X^n = x}(y) = 2^{m j(y)} P_{\overline{Y}^n}(y)` when `IsDecoderConsistent x y`, and `0`
otherwise. -/
theorem blecBlockChannel_eq_mul_blecMarginalOutput (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (x : Fin n → BlockSymbol m)
    (y : Fin n → ErasureSymbol m) :
    blecBlockChannel m n p x y =
      if IsDecoderConsistent x y then
        (2 : ℝ≥0∞) ^ (m * unerasedCount y) * blecMarginalOutput m n p y
      else 0 := by
  classical
  rw [blecBlockChannel_eq_map_blecMaskOutput m n hp x, PMF.map_apply, tsum_fintype]
  by_cases hc : IsDecoderConsistent x y
  · simp only [hc, ↓reduceIte]
    rw [Fintype.sum_eq_single (unerasedPositions y)]
    · have hy_eq := eq_blecMaskOutput_unerasedPositions hc
      split_ifs
      have hmarg : blecMarginalOutput m n p y = blecErasureSetPMF p (unerasedPositions y) *
          ((2 : ℝ≥0∞) ^ (m * unerasedCount y))⁻¹ := by
        conv_lhs => rw [hy_eq]
        rw [blecMarginalOutput_blecMaskOutput m n hp (unerasedPositions y) x, unerasedCount_def]
      have h2_ne0 : ((2 : ℝ≥0∞) ^ (m * unerasedCount y)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2_netop : ((2 : ℝ≥0∞) ^ (m * unerasedCount y)) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [hmarg, mul_left_comm, ENNReal.mul_inv_cancel h2_ne0 h2_netop, mul_one]
    · intro A hA
      split_ifs with hyA
      · exact absurd
          ((congrArg unerasedPositions hyA).trans (unerasedPositions_blecMaskOutput A x)).symm hA
      · rfl
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    split_ifs with hyA
    · exact absurd (hyA ▸ isDecoderConsistent_blecMaskOutput A x) hc
    · rfl

/-- Exact $Q$-mass of `listComparisonTest` under `listComparisonQ`:
$\int T_{x^n}\,d Q = v_{k, d}$ for every reference input `x` and profile `p ∈ [0, 1]^n`. -/
theorem lintegral_listComparisonTest_eq (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {d : ℝ} (hd : 0 ≤ d) (x : Fin n → BlockSymbol m) :
    ∫⁻ sy, ENNReal.ofReal (listComparisonTest m n k d x sy) ∂listComparisonQ m n k p =
      ENNReal.ofReal (distortionBallVolume k d) := by
  classical
  have hT := isRandomizedTest_listComparisonTest m n k d x
  rw [listComparisonQ_def, lintegral_prod_symm' _ hT.measurable.ennreal_ofReal,
    lintegral_toMeasure_fintype]
  have hinner : ∀ y : Fin n → ErasureSymbol m,
      ∫⁻ s, ENNReal.ofReal (listComparisonTest m n k d x (s, y)) ∂volume =
        if IsDecoderConsistent x y then
          (2 : ℝ≥0∞) ^ (m * unerasedCount y) * ENNReal.ofReal (distortionBallVolume k d)
        else 0 := by
    intro y
    by_cases hc : IsDecoderConsistent x y
    · let R : ℝ := √((k : ℝ) * d) * (2 : ℝ) ^ (((m * unerasedCount y : ℕ) : ℝ) / (k : ℝ))
      have hfun : (fun s : EuclideanSpace ℝ (Fin k) ↦
          ENNReal.ofReal (listComparisonTest m n k d x (s, y))) =
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R).indicator 1 := by
        funext s
        change ENNReal.ofReal (listComparisonTest m n k d x (s, y)) =
          if s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R then 1 else 0
        rw [listComparisonTest_def]
        by_cases hs : ‖s‖ ≤ R
        · dsimp only [R] at hs ⊢
          simp only [hc, hs, and_self, ↓reduceIte, ENNReal.ofReal_one,
            Metric.mem_closedBall, dist_zero_right]
        · dsimp only [R] at hs ⊢
          simp only [hc, hs, and_false, ↓reduceIte, ENNReal.ofReal_zero,
            Metric.mem_closedBall, dist_zero_right]
      rw [hfun, lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
      simp only [hc, ↓reduceIte]
      exact volume_closedBall_scaled_distortion m (unerasedCount y) hk hd
    · simp only [listComparisonTest_def, hc, false_and, ↓reduceIte, ENNReal.ofReal_zero,
        lintegral_const, zero_mul]
  simp_rw [hinner]
  have hterm : ∀ y : Fin n → ErasureSymbol m,
      blecMarginalOutput m n p y *
          (if IsDecoderConsistent x y then
            (2 : ℝ≥0∞) ^ (m * unerasedCount y) * ENNReal.ofReal (distortionBallVolume k d)
          else 0) =
        blecBlockChannel m n p x y * ENNReal.ofReal (distortionBallVolume k d) := by
    intro y
    rw [blecBlockChannel_eq_mul_blecMarginalOutput m n hp x y]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hpmf_sum : ∑ y : Fin n → ErasureSymbol m, blecBlockChannel m n p x y = 1 := by
    have h := (blecBlockChannel m n p x).tsum_coe
    rwa [tsum_fintype] at h
  rw [hpmf_sum, one_mul]

/-! ### 3. List-code comparison theorems -/

/-- The non-asymptotic converse condition `nonasymptoticConverseBound m n k p σ d ≤ ε` implies the
Lebesgue-volume Kostina–Verdú hypothesis-testing converse condition
`hypothesisTestingBeta (1 - ε) (listComparisonP m n k p σ x) (listComparisonQ m n k p) ≤ v_{k, d}`
for every reference channel input `x`. -/
theorem list_converse_of_nonasymptoticConverseBound (m n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d)
    (hconv : nonasymptoticConverseBound m n k p σ d ≤ ε) (x : Fin n → BlockSymbol m) :
    hypothesisTestingBeta (1 - ε) (listComparisonP m n k p σ x) (listComparisonQ m n k p) ≤
      ENNReal.ofReal (distortionBallVolume k d) := by
  have hpow :
      1 - ε ≤
        ProbabilityTheory.testPower (listComparisonTest m n k d x)
          (listComparisonP m n k p σ x) := by
    rw [testPower_listComparisonTest_eq m n hk hp hσ hd x]
    have hvol_le :
        ∑ j ∈ Finset.range (n + 1),
            erasureCountPMF p j *
              (1 - cdf (TauCeti.Probability.chiSquaredMeasure k)
                ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j) : ℝ) / (k : ℝ)))) ≤
          nonasymptoticConverseBound m n k p σ d := by
      rw [nonasymptoticConverseBound_def]
      refine Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ?_ (erasureCountPMF_nonneg hp j)
      rw [conditionalConverseTerm_def]
      exact le_max_right _ _
    have hsplit :
        ∑ j ∈ Finset.range (n + 1),
            erasureCountPMF p j *
              (1 - cdf (TauCeti.Probability.chiSquaredMeasure k)
                ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j) : ℝ) / (k : ℝ)))) =
          1 - ∑ j ∈ Finset.range (n + 1),
            erasureCountPMF p j *
              cdf (TauCeti.Probability.chiSquaredMeasure k)
                ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j) : ℝ) / (k : ℝ))) := by
      conv_rhs => rw [← sum_erasureCountPMF p, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  refine (hypothesisTestingBeta_le_of_test
    (isRandomizedTest_listComparisonTest m n k d x) hpow).trans_eq ?_
  exact lintegral_listComparisonTest_eq m n hk hp hd x

private def xorBlock {m : ℕ} (a b : BlockSymbol m) : BlockSymbol m :=
  fun i ↦ bne (a i) (b i)

private lemma xorBlock_involutive {m : ℕ} (a : BlockSymbol m) :
    Function.Involutive (xorBlock a) := by
  intro b; ext i; dsimp [xorBlock]; cases a i <;> cases b i <;> rfl

private lemma xorBlock_cancel_left {m : ℕ} (a b : BlockSymbol m) :
    xorBlock (xorBlock a b) a = b := by
  ext i; dsimp [xorBlock]; cases a i <;> cases b i <;> rfl

private def shiftErasureSymbol {m : ℕ} (Δ : BlockSymbol m) : ErasureSymbol m → ErasureSymbol m
  | .erasure => .erasure
  | .block z => .block (xorBlock Δ z)

private lemma shiftErasureSymbol_involutive {m : ℕ} (Δ : BlockSymbol m) :
    Function.Involutive (shiftErasureSymbol Δ) := by
  intro y
  cases y with
  | erasure => rfl
  | block z => simp [shiftErasureSymbol, xorBlock_involutive Δ z]

private def shiftErasureSeq {m n : ℕ} (Δ : Fin n → BlockSymbol m)
    (y : Fin n → ErasureSymbol m) : Fin n → ErasureSymbol m :=
  fun i ↦ shiftErasureSymbol (Δ i) (y i)

private lemma shiftErasureSeq_involutive {m n : ℕ} (Δ : Fin n → BlockSymbol m) :
    Function.Involutive (shiftErasureSeq Δ) :=
  fun y ↦ funext fun i ↦ shiftErasureSymbol_involutive (Δ i) (y i)

private lemma map_shiftErasureSeq_blecBlockChannel {m n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (x₁ x₂ : Fin n → BlockSymbol m) :
    (blecBlockChannel m n p x₁).map (shiftErasureSeq (fun i ↦ xorBlock (x₁ i) (x₂ i))) =
      blecBlockChannel m n p x₂ := by
  rw [blecBlockChannel_eq_map_blecMaskOutput m n hp x₁,
    blecBlockChannel_eq_map_blecMaskOutput m n hp x₂, PMF.map_comp]
  congr 1
  funext A i
  by_cases hi : i ∈ A
  · simp [Function.comp_apply, shiftErasureSeq, hi, shiftErasureSymbol, xorBlock_cancel_left]
  · simp [Function.comp_apply, shiftErasureSeq, hi, shiftErasureSymbol]

private lemma map_shiftErasureSeq_blecMarginalOutput {m n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (Δ : Fin n → BlockSymbol m) :
    (blecMarginalOutput m n p).map (shiftErasureSeq Δ) = blecMarginalOutput m n p := by
  ext y
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_eq_single (shiftErasureSeq Δ y)]
  · have hinv : shiftErasureSeq Δ (shiftErasureSeq Δ y) = y := shiftErasureSeq_involutive Δ y
    simp only [hinv, ↓reduceIte, blecMarginalOutput_eq_pi, PMF.pi_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hy : y i with
    | erasure => simp [shiftErasureSeq, hy, shiftErasureSymbol]
    | block z =>
      simp [shiftErasureSeq, hy, shiftErasureSymbol, blecSingleMarginal_apply_block (hp i)]
  · intro y' hy'
    split_ifs with h
    · exact absurd (by rw [h, shiftErasureSeq_involutive Δ y']) hy'
    · rfl

/-- Kostina–Verdú list-code converse inequality for BLEC: every admissible
$(\epsilon, L, \mathrm{volume})$ randomized list code `C` satisfies
`hypothesisTestingBeta (1 - ε) (listComparisonP m n k p σ x) (listComparisonQ m n k p) ≤ L`
for every reference input `x`. -/
theorem hypothesisTestingBeta_le_of_listCode.{u, v} {m n k : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ ε L : ℝ}
    {C : RandomizedListCode.{u, v} m n k} (hC : C.IsAdmissible p σ ε L)
    (x : Fin n → BlockSymbol m) :
    hypothesisTestingBeta (1 - ε) (listComparisonP m n k p σ x) (listComparisonQ m n k p) ≤
      ENNReal.ofReal L := by
  classical
  rw [RandomizedListCode.isAdmissible_def] at hC
  let E := EuclideanSpace ℝ (Fin k)
  let XSeq := Fin n → BlockSymbol m
  let YSeq := Fin n → ErasureSymbol m
  let Δ : XSeq → XSeq := fun x' i ↦ xorBlock (x i) (x' i)
  have hS_list : MeasurableSet {qz : (C.Seed × E) × C.DecOut | qz.1.2 ∈ C.listOf qz.2} :=
    C.measurableSet_list.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hdec_meas : ∀ y' : YSeq,
      Measurable fun q : C.Seed × E ↦ C.decKernel (q.1, y') {z | q.2 ∈ C.listOf z} := fun y' ↦
    Kernel.measurable_kernel_prodMk_left
      (κ := C.decKernel.comap (fun q : C.Seed × E ↦ (q.1, y'))
        (measurable_fst.prodMk measurable_const))
      hS_list
  let F : YSeq → C.Seed × E → ℝ≥0∞ := fun y q ↦
    ∑ x' : XSeq, C.encKernel q {x'} *
      C.decKernel (q.1, shiftErasureSeq (Δ x') y) {z | q.2 ∈ C.listOf z}
  have hF_meas : ∀ y : YSeq, Measurable (F y) := fun y ↦
    Finset.measurable_sum Finset.univ fun x' _ ↦
      (Kernel.measurable_coe C.encKernel (measurableSet_singleton x')).mul
        (hdec_meas (shiftErasureSeq (Δ x') y))
  let φE : E × YSeq → ℝ≥0∞ := fun sy ↦ ∫⁻ ω, F sy.2 (ω, sy.1) ∂C.seedLaw
  have hφE_meas : Measurable φE :=
    measurable_from_prod_countable_left fun y ↦ (hF_meas y).lintegral_prod_left
  have hφE_le_one : ∀ sy : E × YSeq, φE sy ≤ 1 := fun ⟨s, y⟩ ↦ by
    have hinner_le : ∀ ω : C.Seed, F y (ω, s) ≤ 1 := fun ω ↦ by
      calc F y (ω, s)
          ≤ ∑ x' : XSeq, C.encKernel (ω, s) {x'} * 1 :=
            Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left prob_le_one zero_le
        _ = ∑ x' : XSeq, C.encKernel (ω, s) {x'} := by simp only [mul_one]
        _ = 1 := by simp
    calc φE (s, y)
        ≤ ∫⁻ _ : C.Seed, (1 : ℝ≥0∞) ∂C.seedLaw := lintegral_mono hinner_le
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have hφE_ne_top : ∀ sy : E × YSeq, φE sy ≠ ⊤ :=
    fun sy ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hφE_le_one sy)
  let φ : E × YSeq → ℝ := fun sy ↦ (φE sy).toReal
  have hφ_test : ProbabilityTheory.IsRandomizedTest φ :=
    ProbabilityTheory.isRandomizedTest_iff.mpr
      ⟨ENNReal.measurable_toReal.comp hφE_meas, fun sy ↦
        ⟨ENNReal.toReal_nonneg,
          (ENNReal.toReal_mono ENNReal.one_ne_top (hφE_le_one sy)).trans_eq ENNReal.toReal_one⟩⟩
  have hφ_ofReal : ∀ sy : E × YSeq, ENNReal.ofReal (φ sy) = φE sy :=
    fun sy ↦ ENNReal.ofReal_toReal (hφE_ne_top sy)
  have hpow : 1 - ε ≤ ProbabilityTheory.testPower φ (listComparisonP m n k p σ x) := by
    have hmeas_succ : MeasurableSet
        {w : ((((C.Seed × E) × XSeq) × YSeq) × C.DecOut) | w.1.1.1.2 ∈ C.listOf w.2} :=
      C.measurableSet_list.preimage
        ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          measurable_snd)
    have herr_compl :
        C.errorProb p σ = 1 - (C.jointLaw p σ).real {w | w.1.1.1.2 ∈ C.listOf w.2} := by
      rw [RandomizedListCode.errorProb_def]
      have hc : {w : ((((C.Seed × E) × XSeq) × YSeq) × C.DecOut) | w.1.1.1.2 ∉ C.listOf w.2} =
          ({w | w.1.1.1.2 ∈ C.listOf w.2})ᶜ := rfl
      rw [hc, probReal_compl_eq_one_sub hmeas_succ]
    have hLHS :
        ∫⁻ sy, φE sy ∂(listComparisonP m n k p σ x) =
          ∫⁻ s, (∫⁻ ω, (∫⁻ x', (∫⁻ y', C.decKernel (ω, y') {z | s ∈ C.listOf z}
            ∂blecBlockKernel m n p x') ∂C.encKernel (ω, s)) ∂C.seedLaw)
            ∂gaussianSourceMeasure k σ := by
      rw [listComparisonP_def, MeasureTheory.lintegral_prod _ hφE_meas.aemeasurable]
      refine lintegral_congr fun s ↦ ?_
      have hswap_yω :
          (∫⁻ y, φE (s, y) ∂(blecBlockChannel m n p x).toMeasure) =
            ∫⁻ ω, (∫⁻ y, F y (ω, s) ∂(blecBlockChannel m n p x).toMeasure) ∂C.seedLaw :=
        MeasureTheory.lintegral_lintegral_swap
          (measurable_from_prod_countable_right fun y ↦
            (hF_meas y).comp (measurable_id.prodMk measurable_const)).aemeasurable
      rw [hswap_yω]
      refine lintegral_congr fun ω ↦ ?_
      dsimp only [F]
      rw [lintegral_finsetSum Finset.univ fun _ _ ↦ Measurable.of_discrete]
      have hsum_term :
          (∑ x' : XSeq, ∫⁻ y, C.encKernel (ω, s) {x'} *
              C.decKernel (ω, shiftErasureSeq (Δ x') y) {z | s ∈ C.listOf z}
            ∂(blecBlockChannel m n p x).toMeasure) =
            ∑ x' : XSeq, C.encKernel (ω, s) {x'} *
              ∫⁻ y', C.decKernel (ω, y') {z | s ∈ C.listOf z} ∂blecBlockKernel m n p x' := by
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [lintegral_const_mul _ Measurable.of_discrete]
        congr 1
        have hmap := map_shiftErasureSeq_blecBlockChannel hp x x'
        rw [blecBlockKernel_def, discreteChannelToKernel_apply]
        have hpmf := congrArg PMF.toMeasure hmap
        rw [← PMF.toMeasure_map _ _ Measurable.of_discrete] at hpmf
        rw [← hpmf, lintegral_map Measurable.of_discrete Measurable.of_discrete]
      rw [hsum_term]
      have hint_fintype := lintegral_fintype (μ := C.encKernel (ω, s))
        (fun x' : XSeq ↦
          ∫⁻ y', C.decKernel (ω, y') {z | s ∈ C.listOf z} ∂blecBlockKernel m n p x')
      rw [hint_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hRHS :
        (C.jointLaw p σ) {w | w.1.1.1.2 ∈ C.listOf w.2} =
          ∫⁻ s, (∫⁻ ω, (∫⁻ x', (∫⁻ y', C.decKernel (ω, y') {z | s ∈ C.listOf z}
            ∂blecBlockKernel m n p x') ∂C.encKernel (ω, s)) ∂C.seedLaw)
            ∂gaussianSourceMeasure k σ := by
      let μ0 := C.seedLaw.prod (gaussianSourceMeasure k σ)
      let μ1 := μ0.compProd C.encKernel
      let κY : Kernel ((C.Seed × E) × XSeq) YSeq :=
        (blecBlockKernel m n p).comap Prod.snd measurable_snd
      let μ2 := μ1.compProd κY
      let κZ := C.decKernel.comap (fun u : ((C.Seed × E) × XSeq) × YSeq ↦ (u.1.1.1, u.2))
        (by fun_prop)
      change (μ2.compProd κZ) {w | w.1.1.1.2 ∈ C.listOf w.2} = _
      rw [Measure.compProd_apply hmeas_succ]
      have hstepZ : ∀ u : ((C.Seed × E) × XSeq) × YSeq,
          κZ u (Prod.mk u ⁻¹' {w | w.1.1.1.2 ∈ C.listOf w.2}) =
            C.decKernel (u.1.1.1, u.2) {z | u.1.1.2 ∈ C.listOf z} := fun _ ↦ rfl
      simp_rw [hstepZ]
      have hm_u : Measurable (fun u : ((C.Seed × E) × XSeq) × YSeq ↦
          C.decKernel (u.1.1.1, u.2) {z | u.1.1.2 ∈ C.listOf z}) :=
        Kernel.measurable_kernel_prodMk_left (κ := κZ) hmeas_succ
      rw [Measure.lintegral_compProd hm_u]
      dsimp only [κY]
      simp_rw [Kernel.comap_apply]
      have hm_qx : Measurable (fun qx : (C.Seed × E) × XSeq ↦
          ∫⁻ y', C.decKernel (qx.1.1, y') {z | qx.1.2 ∈ C.listOf z}
            ∂blecBlockKernel m n p qx.2) :=
        Measurable.lintegral_kernel_prod_right (κ := κY)
          (f := fun qx y' ↦ C.decKernel (qx.1.1, y') {z | qx.1.2 ∈ C.listOf z}) hm_u
      rw [Measure.lintegral_compProd hm_qx]
      have hm_qs : Measurable (fun qs : C.Seed × E ↦
          ∫⁻ x', (∫⁻ y', C.decKernel (qs.1, y') {z | qs.2 ∈ C.listOf z}
            ∂blecBlockKernel m n p x') ∂C.encKernel qs) :=
        Measurable.lintegral_kernel_prod_right (κ := C.encKernel)
          (f := fun qs x' ↦ ∫⁻ y', C.decKernel (qs.1, y') {z | qs.2 ∈ C.listOf z}
            ∂blecBlockKernel m n p x') hm_qx
      exact MeasureTheory.lintegral_prod_symm _ hm_qs.aemeasurable
    have hP_eq :
        ∫⁻ sy, φE sy ∂(listComparisonP m n k p σ x) =
          (C.jointLaw p σ) {w | w.1.1.1.2 ∈ C.listOf w.2} :=
      hLHS.trans hRHS.symm
    have hreal_eq : ProbabilityTheory.testPower φ (listComparisonP m n k p σ x) =
        1 - C.errorProb p σ := by
      have hof :
          ENNReal.ofReal (ProbabilityTheory.testPower φ (listComparisonP m n k p σ x)) =
            ∫⁻ sy, φE sy ∂(listComparisonP m n k p σ x) := by
        rw [ProbabilityTheory.testPower_def,
          ofReal_integral_eq_lintegral_ofReal (hφ_test.integrable _) (ae_of_all _ hφ_test.nonneg)]
        exact lintegral_congr fun sy ↦ hφ_ofReal sy
      have htoReal := congrArg ENNReal.toReal (hof.trans hP_eq)
      rw [ENNReal.toReal_ofReal (hφ_test.testPower_nonneg _), ← Measure.real] at htoReal
      linarith [herr_compl]
    linarith [hC.1]
  have hQ_le : ∫⁻ sy, ENNReal.ofReal (φ sy) ∂listComparisonQ m n k p ≤ ENNReal.ofReal L := by
    simp_rw [hφ_ofReal]
    rw [listComparisonQ_def, MeasureTheory.lintegral_prod _ hφE_meas.aemeasurable]
    have hinner_s : ∀ s : E,
        (∫⁻ y, φE (s, y) ∂(blecMarginalOutput m n p).toMeasure) =
          ∑ y' : YSeq, blecMarginalOutput m n p y' *
            ∫⁻ ω, C.decKernel (ω, y') {z | s ∈ C.listOf z} ∂C.seedLaw := by
      intro s
      have hswap_yω :
          (∫⁻ y, φE (s, y) ∂(blecMarginalOutput m n p).toMeasure) =
            ∫⁻ ω, (∫⁻ y, F y (ω, s) ∂(blecMarginalOutput m n p).toMeasure) ∂C.seedLaw :=
        MeasureTheory.lintegral_lintegral_swap
          (measurable_from_prod_countable_right fun y ↦
            (hF_meas y).comp (measurable_id.prodMk measurable_const)).aemeasurable
      rw [hswap_yω]
      have hω_eq : ∀ ω : C.Seed,
          (∫⁻ y, F y (ω, s) ∂(blecMarginalOutput m n p).toMeasure) =
            ∫⁻ y', C.decKernel (ω, y') {z | s ∈ C.listOf z}
              ∂(blecMarginalOutput m n p).toMeasure := fun ω ↦ by
        dsimp only [F]
        rw [lintegral_finsetSum Finset.univ fun _ _ ↦ Measurable.of_discrete]
        have hsum_term :
            (∑ x' : XSeq, ∫⁻ y, C.encKernel (ω, s) {x'} *
                C.decKernel (ω, shiftErasureSeq (Δ x') y) {z | s ∈ C.listOf z}
              ∂(blecMarginalOutput m n p).toMeasure) =
              ∑ x' : XSeq, C.encKernel (ω, s) {x'} *
                ∫⁻ y', C.decKernel (ω, y') {z | s ∈ C.listOf z}
                  ∂(blecMarginalOutput m n p).toMeasure := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [lintegral_const_mul _ Measurable.of_discrete]
          congr 1
          have hpmf := congrArg PMF.toMeasure (map_shiftErasureSeq_blecMarginalOutput hp (Δ x'))
          rw [← PMF.toMeasure_map _ _ Measurable.of_discrete] at hpmf
          rw [← lintegral_map (f := fun y' ↦ C.decKernel (ω, y') {z | s ∈ C.listOf z})
            Measurable.of_discrete Measurable.of_discrete, hpmf]
        rw [hsum_term, ← Finset.sum_mul]
        have hsum1 : ∑ x' : XSeq, C.encKernel (ω, s) {x'} = 1 := by simp
        rw [hsum1, one_mul]
      simp_rw [hω_eq, lintegral_toMeasure_fintype]
      rw [lintegral_finsetSum (f := fun y' ω ↦
            blecMarginalOutput m n p y' * C.decKernel (ω, y') {z | s ∈ C.listOf z})
          Finset.univ fun y' _ ↦
            ((hdec_meas y').comp (measurable_id.prodMk measurable_const)).const_mul _]
      exact Finset.sum_congr rfl fun y' _ ↦
        lintegral_const_mul (f := fun ω ↦ C.decKernel (ω, y') {z | s ∈ C.listOf z})
          _ ((hdec_meas y').comp (measurable_id.prodMk measurable_const))
    rw [lintegral_congr hinner_s]
    have hm_s : ∀ y' : YSeq,
        Measurable fun s : E ↦ ∫⁻ ω, C.decKernel (ω, y') {z | s ∈ C.listOf z} ∂C.seedLaw :=
      fun y' ↦ (hdec_meas y').lintegral_prod_left
    rw [lintegral_finsetSum (f := fun y' s ↦
          blecMarginalOutput m n p y' *
            ∫⁻ ω, C.decKernel (ω, y') {z | s ∈ C.listOf z} ∂C.seedLaw)
        Finset.univ fun y' _ ↦ (hm_s y').const_mul _]
    have hslice_le : ∀ y' : YSeq,
        ∫⁻ s, blecMarginalOutput m n p y' *
            (∫⁻ ω, C.decKernel (ω, y') {z | s ∈ C.listOf z} ∂C.seedLaw) ∂volume ≤
          blecMarginalOutput m n p y' * ENNReal.ofReal L := fun y' ↦ by
      rw [lintegral_const_mul _ (hm_s y')]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      let κy' : Kernel C.Seed C.DecOut :=
        C.decKernel.comap (fun ω ↦ (ω, y')) (measurable_id.prodMk measurable_const)
      let B : Set (E × (C.Seed × C.DecOut)) := {swz | swz.1 ∈ C.listOf swz.2.2}
      have hB : MeasurableSet B :=
        C.measurableSet_list.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      have hsec_s : ∀ s : E,
          (∫⁻ ω, C.decKernel (ω, y') {z | s ∈ C.listOf z} ∂C.seedLaw) =
            (C.seedLaw.compProd κy') (Prod.mk s ⁻¹' B) := fun s ↦ by
        rw [Measure.compProd_apply (hB.preimage measurable_prodMk_left)]
        rfl
      simp_rw [hsec_s]
      rw [← Measure.prod_apply hB, Measure.prod_apply_symm hB]
      calc ∫⁻ wz, volume ((fun s ↦ (s, wz)) ⁻¹' B) ∂(C.seedLaw.compProd κy')
          = ∫⁻ wz, volume (C.listOf wz.2) ∂(C.seedLaw.compProd κy') := rfl
        _ ≤ ∫⁻ _ : C.Seed × C.DecOut, ENNReal.ofReal L ∂(C.seedLaw.compProd κy') :=
            lintegral_mono_ae (hC.2 y')
        _ = ENNReal.ofReal L := by rw [lintegral_const, measure_univ, mul_one]
    calc ∑ y' : YSeq, ∫⁻ s, blecMarginalOutput m n p y' *
            (∫⁻ ω, C.decKernel (ω, y') {z | s ∈ C.listOf z} ∂C.seedLaw) ∂volume
        ≤ ∑ y' : YSeq, blecMarginalOutput m n p y' * ENNReal.ofReal L :=
          Finset.sum_le_sum fun y' _ ↦ hslice_le y'
      _ = (∑ y' : YSeq, blecMarginalOutput m n p y') * ENNReal.ofReal L := by rw [Finset.sum_mul]
      _ = ENNReal.ofReal L := by
          have hsum : ∑ y' : YSeq, blecMarginalOutput m n p y' = 1 := by
            have h := (blecMarginalOutput m n p).tsum_coe
            rwa [tsum_fintype] at h
          rw [hsum, one_mul]
  exact (hypothesisTestingBeta_le_of_test hφ_test hpow).trans hQ_le

/-- Kostina–Verdú list-code converse inequality specialized to deterministic list codes: every
admissible $(\epsilon, L, \mathrm{volume})$ deterministic list code `C` satisfies
`hypothesisTestingBeta (1 - ε) (listComparisonP m n k p σ x) (listComparisonQ m n k p) ≤ L`. -/
theorem hypothesisTestingBeta_le_of_deterministicListCode {m n k : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ ε L : ℝ}
    {C : DeterministicListCode m n k} (hC : C.IsAdmissible p σ ε L)
    (x : Fin n → BlockSymbol m) :
    hypothesisTestingBeta (1 - ε) (listComparisonP m n k p σ x) (listComparisonQ m n k p) ≤
      ENNReal.ofReal L :=
  hypothesisTestingBeta_le_of_listCode.{0, 0} hp (C.isAdmissible_toRandomized.{0, 0} hC) x

end Papers.arxiv_2609_38725
