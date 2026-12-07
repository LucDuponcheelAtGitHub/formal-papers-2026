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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_38725.Codes

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2609_38725.SphericalCap

/-!
# Non-Asymptotic JSCC Achievability over Block Erasure Channels

Infinite-codebook random joint source–channel coding scheme, exact conditional geometric-series
analysis for arbitrary Borel sources and reproduction laws, and non-asymptotic GMS–BLEC
achievability for `arXiv:2609.38725v2` under standard Lean axioms:

1. **Random infinite-codebook JSCC scheme**: `RandomCodebook`, `randomCodebookLaw`,
   `genDistortionBall`, `randomBlecEncIdx`, `randomBlecDecIdx`, joint and fiberwise Borel
   measurability, deterministic realization `randomBlecDetCode`, and shared-randomness ensemble
   `randomBlecJSCCCode`.
2. **Adaptation to arbitrary Borel source and reproduction laws**: operational general-source
   excess-distortion probabilities (`DeterministicJSCCCode.genExcessDistortionProb`,
   `RandomizedJSCCCode.genExcessDistortionProb`), exact conditional geometric-series evaluation
   given any source realization and erasure mask, and exact ensemble-average excess-distortion
   formula (`general_sources_ensemble_excessDistortionProb`).
3. **GMS–BLEC non-asymptotic achievability**: specialization to `gaussianSourceMeasure` and
   `sphericalReproductionMeasure` (`gmsBlecEnsemble_excessDistortionProb_eq`,
   `integral_gmsBlecDetCode_excessDistortionProb_eq`), deterministic and randomized code existence
   (`exists_jscc_code_of_nonasymptoticAchievabilityBound`,
   `exists_randomized_jscc_code_of_nonasymptoticAchievabilityBound`), stationary BLEC corollary,
   and strict tightening comparison `achievabilityKernel ≤ altAchievabilityKernel` with equality
   if and only if `ρ = 0`.

## Main declarations

- `Papers.arxiv_2609_38725.RandomCodebook`, `Papers.arxiv_2609_38725.randomCodebookLaw`,
  `Papers.arxiv_2609_38725.randomBlecEncIdx`, `Papers.arxiv_2609_38725.randomBlecDecIdx`,
  `Papers.arxiv_2609_38725.randomBlecDetCode`, `Papers.arxiv_2609_38725.randomBlecJSCCCode`
- `Papers.arxiv_2609_38725.general_sources_ensemble_excessDistortionProb`,
  `Papers.arxiv_2609_38725.integral_randomBlecDetCode_genExcessDistortionProb`
- `Papers.arxiv_2609_38725.gmsBlecEnsemble_excessDistortionProb_eq`,
  `Papers.arxiv_2609_38725.exists_jscc_code_of_nonasymptoticAchievabilityBound`,
  `Papers.arxiv_2609_38725.exists_jscc_code_stationary`,
  `Papers.arxiv_2609_38725.achievabilityKernel_le_altAchievabilityKernel`,
  `Papers.arxiv_2609_38725.achievabilityKernel_eq_altAchievabilityKernel_iff`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section III, random scheme $C_{n, k}^{(d)}$, Theorem 1, stationary remark, kernel comparison,
  and Proposition 2, and
- Appendix C, Proof of Theorem 1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Random infinite-codebook JSCC scheme -/

/-- Infinite codebook space $\Omega = (\mathcal{X}^n \times \mathbb{R}^k)^{\mathbb{N}}$ whose
`i`-th entry `(ω i).1` is an `n`-block channel codeword and `(ω i).2` is a `k`-dimensional
reproduction vector. -/
abbrev RandomCodebook (m n k : ℕ) : Type :=
  ℕ → (Fin n → BlockSymbol m) × EuclideanSpace ℝ (Fin k)

/-- Countable product probability measure $\bigotimes_{i \in \mathbb{N}} (P_{X^n} \times Q_{Z^k})$
on `RandomCodebook m n k` with i.i.d. uniform channel codewords and reproduction law `QZ`. -/
def randomCodebookLaw (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) : Measure (RandomCodebook m n k) :=
  Measure.infinitePi fun _ : ℕ ↦ (blecUniformInput m n).toMeasure.prod QZ

lemma randomCodebookLaw_def (m n : ℕ) {k : ℕ} (QZ : Measure (EuclideanSpace ℝ (Fin k))) :
    randomCodebookLaw m n QZ =
      Measure.infinitePi fun _ : ℕ ↦ (blecUniformInput m n).toMeasure.prod QZ :=
  rfl

/-- `randomCodebookLaw m n QZ` is a probability measure whenever `QZ` is a probability measure. -/
instance instIsProbabilityMeasureRandomCodebookLaw (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure QZ] :
    IsProbabilityMeasure (randomCodebookLaw m n QZ) := by
  rw [randomCodebookLaw_def]
  infer_instance

/-- Closed distortion ball $\{z \in \mathbb{R}^k : \mathrm{distFn}(s, z) \le d\}$ around `s` under
an arbitrary distortion function `distFn` at threshold `d`. -/
def genDistortionBall {k : ℕ}
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (d : ℝ) (s : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin k)) :=
  {z | distFn s z ≤ d}

lemma genDistortionBall_def {k : ℕ}
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (d : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    genDistortionBall distFn d s = {z | distFn s z ≤ d} :=
  rfl

@[simp, grind =]
theorem mem_genDistortionBall {k : ℕ}
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    {d : ℝ} {s z : EuclideanSpace ℝ (Fin k)} :
    z ∈ genDistortionBall distFn d s ↔ distFn s z ≤ d :=
  Iff.rfl

/-- Encoder-selected codebook index (indexed on `ℕ` with fallback `0`): selects the smallest index
`i` with `(ω i).2 ∈ genDistortionBall distFn d s` when `0 < QZ (genDistortionBall distFn d s)` and
such an index exists, and `0` otherwise. -/
def randomBlecEncIdx {m n k : ℕ} (QZ : Measure (EuclideanSpace ℝ (Fin k)))
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) (d : ℝ)
    (ω : RandomCodebook m n k) (s : EuclideanSpace ℝ (Fin k)) : ℕ := by
  classical
  exact
    if h : 0 < QZ (genDistortionBall distFn d s) ∧
        ∃ i : ℕ, (ω i).2 ∈ genDistortionBall distFn d s
    then Nat.find h.2
    else 0

/-- Characterization of `randomBlecEncIdx QZ distFn d ω s = t` when the distortion ball has
positive `QZ`-measure and contains at least one reproduction codeword. -/
theorem randomBlecEncIdx_eq_iff_of_pos_exists {m n k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k)))
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) (d : ℝ)
    (ω : RandomCodebook m n k) (s : EuclideanSpace ℝ (Fin k))
    (hpos : 0 < QZ (genDistortionBall distFn d s))
    (hex : ∃ i : ℕ, (ω i).2 ∈ genDistortionBall distFn d s) {t : ℕ} :
    randomBlecEncIdx QZ distFn d ω s = t ↔
      (ω t).2 ∈ genDistortionBall distFn d s ∧
        ∀ i < t, (ω i).2 ∉ genDistortionBall distFn d s := by
  classical
  unfold randomBlecEncIdx
  rw [dite_eq_left ⟨hpos, hex⟩, Nat.find_eq_iff]

/-- Fallback value `randomBlecEncIdx QZ distFn d ω s = 0` when either the distortion ball has
zero `QZ`-measure or no reproduction codeword lies in the distortion ball. -/
theorem randomBlecEncIdx_eq_zero_of_not {m n k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k)))
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) (d : ℝ)
    (ω : RandomCodebook m n k) (s : EuclideanSpace ℝ (Fin k))
    (h : ¬ (0 < QZ (genDistortionBall distFn d s) ∧
      ∃ i : ℕ, (ω i).2 ∈ genDistortionBall distFn d s)) :
    randomBlecEncIdx QZ distFn d ω s = 0 := by
  classical
  unfold randomBlecEncIdx
  exact dite_eq_right h

/-- Decoder-selected codebook index: selects the smallest index `i` whose channel codeword
`(ω i).1` is decoder-consistent with the received output `y`, and `0` if none exists. -/
def randomBlecDecIdx {m n k : ℕ} (ω : RandomCodebook m n k)
    (y : Fin n → ErasureSymbol m) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, IsDecoderConsistent (ω i).1 y then Nat.find h else 0

/-- Characterization of `randomBlecDecIdx ω y = t` when at least one codebook entry is
decoder-consistent with `y`. -/
theorem randomBlecDecIdx_eq_iff_of_exists {m n k : ℕ} (ω : RandomCodebook m n k)
    (y : Fin n → ErasureSymbol m) (hex : ∃ i : ℕ, IsDecoderConsistent (ω i).1 y) {t : ℕ} :
    randomBlecDecIdx ω y = t ↔
      IsDecoderConsistent (ω t).1 y ∧ ∀ i < t, ¬ IsDecoderConsistent (ω i).1 y := by
  classical
  unfold randomBlecDecIdx
  rw [dite_eq_left hex, Nat.find_eq_iff]

/-- Fallback value `randomBlecDecIdx ω y = 0` when no codebook entry is decoder-consistent with
`y`. -/
theorem randomBlecDecIdx_eq_zero_of_not_exists {m n k : ℕ} (ω : RandomCodebook m n k)
    (y : Fin n → ErasureSymbol m) (h : ¬ ∃ i : ℕ, IsDecoderConsistent (ω i).1 y) :
    randomBlecDecIdx ω y = 0 := by
  classical
  unfold randomBlecDecIdx
  exact dite_eq_right h

/-- Minimality bound: if `(ω i).1` is decoder-consistent with `y`, then
`randomBlecDecIdx ω y ≤ i`. -/
theorem randomBlecDecIdx_le {m n k : ℕ} (ω : RandomCodebook m n k)
    (y : Fin n → ErasureSymbol m) {i : ℕ} (hi : IsDecoderConsistent (ω i).1 y) :
    randomBlecDecIdx ω y ≤ i := by
  classical
  unfold randomBlecDecIdx
  rw [dite_eq_left ⟨i, hi⟩]
  exact Nat.find_min' ⟨i, hi⟩ hi

private lemma measurable_to_nat {α : Type*} [MeasurableSpace α] {f : α → ℕ}
    (hf : ∀ t : ℕ, MeasurableSet (f ⁻¹' {t})) : Measurable f := by
  intro S _
  have hpre : f ⁻¹' S = ⋃ t ∈ S, f ⁻¹' {t} := by ext a; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable S) fun t _ ↦ hf t

private lemma measurable_select_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {idx : α → ℕ} (hidx : Measurable idx) {val : ℕ → α → β} (hval : ∀ t, Measurable (val t)) :
    Measurable fun a ↦ val (idx a) a := by
  intro S hS
  have hpre : (fun a ↦ val (idx a) a) ⁻¹' S = ⋃ t : ℕ, idx ⁻¹' {t} ∩ val t ⁻¹' S := by
    ext a; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun t ↦ (hidx (measurableSet_singleton t)).inter (hval t hS)

/-- Borel measurability of `s ↦ QZ (genDistortionBall distFn d s)` for jointly measurable `distFn`
and `SFinite` reproduction measure `QZ`. -/
theorem measurable_measure_genDistortionBall {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ]
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    Measurable fun s ↦ QZ (genDistortionBall distFn d s) := by
  have hD : MeasurableSet
      {sz : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) | distFn sz.1 sz.2 ≤ d} :=
    measurableSet_le hdist measurable_const
  exact measurable_measure_prodMk_left hD

/-- Joint measurability of `(ω, s) ↦ randomBlecEncIdx QZ distFn d ω s`. -/
theorem measurable_randomBlecEncIdx {m n k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ]
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    Measurable fun q : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) ↦
      randomBlecEncIdx QZ distFn d q.1 q.2 := by
  classical
  let Ppos : Set (RandomCodebook m n k × EuclideanSpace ℝ (Fin k)) :=
    {q | 0 < QZ (genDistortionBall distFn d q.2)}
  have hPpos : MeasurableSet Ppos :=
    measurableSet_lt measurable_const
      ((measurable_measure_genDistortionBall QZ hdist d).comp measurable_snd)
  let Hit : ℕ → Set (RandomCodebook m n k × EuclideanSpace ℝ (Fin k)) :=
    fun i ↦ {q | (q.1 i).2 ∈ genDistortionBall distFn d q.2}
  have hHit : ∀ i, MeasurableSet (Hit i) := fun i ↦ by
    have hmap : Measurable
        (fun q : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) ↦ (q.2, (q.1 i).2)) :=
      measurable_snd.prodMk (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
    exact measurableSet_le (hdist.comp hmap) measurable_const
  let First : ℕ → Set (RandomCodebook m n k × EuclideanSpace ℝ (Fin k)) :=
    fun t ↦ Hit t ∩ ⋂ i ∈ Finset.range t, (Hit i)ᶜ
  have hFirst : ∀ t, MeasurableSet (First t) := fun t ↦
    (hHit t).inter (Finset.measurableSet_biInter _ fun i _ ↦ (hHit i).compl)
  have hEx : MeasurableSet (⋃ i : ℕ, Hit i) := MeasurableSet.iUnion hHit
  refine measurable_to_nat fun t ↦ ?_
  rcases t with _ | t
  · have hpre :
        (fun q : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) ↦
            randomBlecEncIdx QZ distFn d q.1 q.2) ⁻¹' {0} =
          (Ppos ∩ ⋃ i : ℕ, Hit i)ᶜ ∪ (Ppos ∩ First 0) := by
      ext q
      change randomBlecEncIdx QZ distFn d q.1 q.2 = 0 ↔
        ¬ (q ∈ Ppos ∧ q ∈ ⋃ i : ℕ, Hit i) ∨ (q ∈ Ppos ∧ q ∈ First 0)
      have hEx_iff : q ∈ (⋃ i : ℕ, Hit i) ↔ ∃ i : ℕ, (q.1 i).2 ∈ genDistortionBall distFn d q.2 :=
        mem_iUnion
      have hF0_iff : q ∈ First 0 ↔ (q.1 0).2 ∈ genDistortionBall distFn d q.2 := by
        simp [First, Hit]
      by_cases h : 0 < QZ (genDistortionBall distFn d q.2) ∧
          ∃ i : ℕ, (q.1 i).2 ∈ genDistortionBall distFn d q.2
      · rw [randomBlecEncIdx_eq_iff_of_pos_exists QZ distFn d q.1 q.2 h.1 h.2, hF0_iff]
        have hqP : q ∈ Ppos := h.1
        have hqE : q ∈ ⋃ i : ℕ, Hit i := hEx_iff.mpr h.2
        exact ⟨fun h0 ↦ Or.inr ⟨hqP, h0.1⟩,
          fun hor ↦ hor.elim (fun hn ↦ absurd ⟨hqP, hqE⟩ hn)
            fun h0 ↦ ⟨h0.2, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩⟩
      · rw [randomBlecEncIdx_eq_zero_of_not QZ distFn d q.1 q.2 h]
        refine ⟨fun _ ↦ Or.inl fun ⟨hqP, hqE⟩ ↦ h ⟨hqP, hEx_iff.mp hqE⟩, fun _ ↦ rfl⟩
    rw [hpre]
    exact (hPpos.inter hEx).compl.union (hPpos.inter (hFirst 0))
  · have hpre :
        (fun q : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) ↦
            randomBlecEncIdx QZ distFn d q.1 q.2) ⁻¹' {t + 1} =
          Ppos ∩ First (t + 1) := by
      ext q
      change randomBlecEncIdx QZ distFn d q.1 q.2 = t + 1 ↔ q ∈ Ppos ∧ q ∈ First (t + 1)
      have hFt_iff : q ∈ First (t + 1) ↔
          (q.1 (t + 1)).2 ∈ genDistortionBall distFn d q.2 ∧
            ∀ i < t + 1, (q.1 i).2 ∉ genDistortionBall distFn d q.2 := by
        simp [First, Hit]
      by_cases h : 0 < QZ (genDistortionBall distFn d q.2) ∧
          ∃ i : ℕ, (q.1 i).2 ∈ genDistortionBall distFn d q.2
      · rw [randomBlecEncIdx_eq_iff_of_pos_exists QZ distFn d q.1 q.2 h.1 h.2, hFt_iff]
        exact ⟨fun hf ↦ ⟨h.1, hf⟩, And.right⟩
      · rw [randomBlecEncIdx_eq_zero_of_not QZ distFn d q.1 q.2 h, hFt_iff]
        exact ⟨fun h0 ↦ absurd h0 (Nat.add_one_ne_zero t).symm,
          fun ⟨hqP, hhit, _⟩ ↦ absurd ⟨hqP, ⟨t + 1, hhit⟩⟩ h⟩
    rw [hpre]
    exact hPpos.inter (hFirst (t + 1))

/-- Joint measurability of `(ω, s) ↦ (ω (randomBlecEncIdx QZ distFn d ω s)).1`. -/
theorem measurable_randomBlecEnc {m n k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ]
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    Measurable fun q : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) ↦
      (q.1 (randomBlecEncIdx QZ distFn d q.1 q.2)).1 :=
  measurable_select_nat (measurable_randomBlecEncIdx QZ hdist d) fun t ↦
    measurable_fst.comp ((measurable_pi_apply t).comp measurable_fst)

/-- Fiberwise measurability of `s ↦ (ω (randomBlecEncIdx QZ distFn d ω s)).1` for any fixed
codebook realization `ω`. -/
theorem measurable_randomBlecEnc_right {m n k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ]
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) (ω : RandomCodebook m n k) :
    Measurable fun s : EuclideanSpace ℝ (Fin k) ↦
      (ω (randomBlecEncIdx QZ distFn d ω s)).1 :=
  (measurable_randomBlecEnc QZ hdist d).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `(ω, y) ↦ randomBlecDecIdx ω y`. -/
theorem measurable_randomBlecDecIdx {m n k : ℕ} :
    Measurable fun q : RandomCodebook m n k × (Fin n → ErasureSymbol m) ↦
      randomBlecDecIdx q.1 q.2 := by
  classical
  let Cons : ℕ → Set (RandomCodebook m n k × (Fin n → ErasureSymbol m)) :=
    fun i ↦ {q | IsDecoderConsistent (q.1 i).1 q.2}
  have hCons : ∀ i, MeasurableSet (Cons i) := fun i ↦ by
    have hmap : Measurable
        (fun q : RandomCodebook m n k × (Fin n → ErasureSymbol m) ↦ ((q.1 i).1, q.2)) :=
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd
    exact hmap (DiscreteMeasurableSpace.forall_measurableSet
      {xy : (Fin n → BlockSymbol m) × (Fin n → ErasureSymbol m) |
        IsDecoderConsistent xy.1 xy.2})
  let First : ℕ → Set (RandomCodebook m n k × (Fin n → ErasureSymbol m)) :=
    fun t ↦ Cons t ∩ ⋂ i ∈ Finset.range t, (Cons i)ᶜ
  have hFirst : ∀ t, MeasurableSet (First t) := fun t ↦
    (hCons t).inter (Finset.measurableSet_biInter _ fun i _ ↦ (hCons i).compl)
  have hEx : MeasurableSet (⋃ i : ℕ, Cons i) := MeasurableSet.iUnion hCons
  refine measurable_to_nat fun t ↦ ?_
  rcases t with _ | t
  · have hpre :
        (fun q : RandomCodebook m n k × (Fin n → ErasureSymbol m) ↦
            randomBlecDecIdx q.1 q.2) ⁻¹' {0} =
          (⋃ i : ℕ, Cons i)ᶜ ∪ First 0 := by
      ext q
      change randomBlecDecIdx q.1 q.2 = 0 ↔ q ∉ (⋃ i : ℕ, Cons i) ∨ q ∈ First 0
      have hEx_iff : q ∈ (⋃ i : ℕ, Cons i) ↔ ∃ i : ℕ, IsDecoderConsistent (q.1 i).1 q.2 :=
        mem_iUnion
      have hF0_iff : q ∈ First 0 ↔ IsDecoderConsistent (q.1 0).1 q.2 := by
        simp [First, Cons]
      by_cases h : ∃ i : ℕ, IsDecoderConsistent (q.1 i).1 q.2
      · rw [randomBlecDecIdx_eq_iff_of_exists q.1 q.2 h, hF0_iff]
        have hqE : q ∈ ⋃ i : ℕ, Cons i := hEx_iff.mpr h
        exact ⟨fun h0 ↦ Or.inr h0.1,
          fun hor ↦ hor.elim (fun hn ↦ absurd hqE hn)
            fun h0 ↦ ⟨h0, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩⟩
      · rw [randomBlecDecIdx_eq_zero_of_not_exists q.1 q.2 h]
        exact ⟨fun _ ↦ Or.inl fun hqE ↦ h (hEx_iff.mp hqE), fun _ ↦ rfl⟩
    rw [hpre]
    exact hEx.compl.union (hFirst 0)
  · have hpre :
        (fun q : RandomCodebook m n k × (Fin n → ErasureSymbol m) ↦
            randomBlecDecIdx q.1 q.2) ⁻¹' {t + 1} =
          First (t + 1) := by
      ext q
      change randomBlecDecIdx q.1 q.2 = t + 1 ↔ q ∈ First (t + 1)
      have hFt_iff : q ∈ First (t + 1) ↔
          IsDecoderConsistent (q.1 (t + 1)).1 q.2 ∧
            ∀ i < t + 1, ¬ IsDecoderConsistent (q.1 i).1 q.2 := by
        simp [First, Cons]
      by_cases h : ∃ i : ℕ, IsDecoderConsistent (q.1 i).1 q.2
      · rw [randomBlecDecIdx_eq_iff_of_exists q.1 q.2 h, hFt_iff]
      · rw [randomBlecDecIdx_eq_zero_of_not_exists q.1 q.2 h, hFt_iff]
        exact ⟨fun h0 ↦ absurd h0 (Nat.add_one_ne_zero t).symm,
          fun ⟨hhit, _⟩ ↦ absurd ⟨t + 1, hhit⟩ h⟩
    rw [hpre]
    exact hFirst (t + 1)

/-- Joint measurability of the random decoder `(ω, y) ↦ (ω (randomBlecDecIdx ω y)).2`. -/
theorem measurable_randomBlecDec {m n k : ℕ} :
    Measurable fun q : RandomCodebook m n k × (Fin n → ErasureSymbol m) ↦
      (q.1 (randomBlecDecIdx q.1 q.2)).2 :=
  measurable_select_nat measurable_randomBlecDecIdx fun t ↦
    measurable_snd.comp ((measurable_pi_apply t).comp measurable_fst)

/-- Deterministic $(n, k)$ JSCC code induced by a single codebook realization `ω`. -/
def randomBlecDetCode (m n : ℕ) {k : ℕ} (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ]
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ)
    (ω : RandomCodebook m n k) : DeterministicJSCCCode m n k where
  enc s := (ω (randomBlecEncIdx QZ distFn d ω s)).1
  measurable_enc := measurable_randomBlecEnc_right QZ hdist d ω
  dec y := (ω (randomBlecDecIdx ω y)).2

/-- Shared-codebook randomized $(n, k)$ JSCC code $C_{n, k}^{(d)}$ with seed law
`randomCodebookLaw m n QZ`. -/
def randomBlecJSCCCode.{u} (m n : ℕ) {k : ℕ} (QZ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure QZ]
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    RandomizedJSCCCode.{u} m n k where
  Seed := ULift.{u} (RandomCodebook m n k)
  seedLaw := (randomCodebookLaw m n QZ).map ULift.up
  encKernel := Kernel.deterministic
    (fun q ↦ (q.1.down (randomBlecEncIdx QZ distFn d q.1.down q.2)).1)
    ((measurable_randomBlecEnc QZ hdist d).comp
      ((measurable_down.comp measurable_fst).prodMk measurable_snd))
  decKernel := Kernel.deterministic
    (fun q ↦ (q.1.down (randomBlecDecIdx q.1.down q.2)).2)
    (measurable_randomBlecDec.comp ((measurable_down.comp measurable_fst).prodMk measurable_snd))

/-! ### 2. Exact ensemble analysis for arbitrary Borel source and reproduction laws -/

/-- Excess-distortion probability $\mathbb{P}[\mathrm{distFn}(S^k, g(Y^n)) > d]$ of a
deterministic $(n, k)$ JSCC code under an arbitrary Borel source law `QS` and distortion function
`distFn`. -/
def DeterministicJSCCCode.genExcessDistortionProb {m n k : ℕ}
    (C : DeterministicJSCCCode m n k) (QS : Measure (EuclideanSpace ℝ (Fin k)))
    (p : Fin n → ℝ)
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) (d : ℝ) : ℝ :=
  (QS.compProd ((blecBlockKernel m n p).comap C.enc C.measurable_enc)).real
    {sy | d < distFn sy.1 (C.dec sy.2)}

/-- Joint probability measure induced by a randomized $(n, k)$ JSCC code, an arbitrary Borel
source distribution `QS`, and `blecBlockKernel m n p`. -/
def RandomizedJSCCCode.genJointLaw.{u} {m n k : ℕ} (C : RandomizedJSCCCode.{u} m n k)
    (QS : Measure (EuclideanSpace ℝ (Fin k))) (p : Fin n → ℝ) :
    Measure
      ((((C.Seed × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
          (Fin n → ErasureSymbol m)) ×
        EuclideanSpace ℝ (Fin k)) :=
  let μ0 := C.seedLaw.prod QS
  let μ1 := μ0.compProd C.encKernel
  let κY := (blecBlockKernel m n p).comap Prod.snd measurable_snd
  let μ2 := μ1.compProd κY
  let κZ := C.decKernel.comap (fun w ↦ (w.1.1.1, w.2)) (by fun_prop)
  μ2.compProd κZ

/-- Excess-distortion probability $\mathbb{P}[\mathrm{distFn}(S^k, Z^k) > d]$ of a randomized
$(n, k)$ JSCC code under an arbitrary Borel source law `QS` and distortion function `distFn`. -/
def RandomizedJSCCCode.genExcessDistortionProb.{u} {m n k : ℕ}
    (C : RandomizedJSCCCode.{u} m n k) (QS : Measure (EuclideanSpace ℝ (Fin k)))
    (p : Fin n → ℝ)
    (distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) (d : ℝ) : ℝ :=
  (C.genJointLaw QS p).real {w | d < distFn w.1.1.1.2 w.2}

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma toMeasure_map_fintype {α β : Type*} [Fintype α] [Finite β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (q : PMF α) (f : α → β) (S : Set β) :
    (q.map f).toMeasure S = ∑ a : α, (f ⁻¹' S).indicator q a := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [PMF.toMeasure_apply_fintype]
  have hterm : ∀ y : β, S.indicator (q.map f) y =
      ∑ a : α, if y = f a then (f ⁻¹' S).indicator q a else 0 := by
    intro y
    rw [Set.indicator_apply, PMF.map_apply, tsum_fintype]
    by_cases hy : y ∈ S
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with hya
      · simp [← hya, hy]
      · rfl
    · simp only [hy, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with hya
      · simp [← hya, hy]
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

private lemma blecBlockKernel_apply_eq_sum_mask {m n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (x : Fin n → BlockSymbol m)
    (S : Set (Fin n → ErasureSymbol m)) :
    blecBlockKernel m n p x S =
      ∑ A : Finset (Fin n),
        ((fun A' ↦ blecMaskOutput A' x) ⁻¹' S).indicator (blecErasureSetPMF p) A := by
  rw [blecBlockKernel_def, discreteChannelToKernel_apply,
    blecBlockChannel_eq_map_blecMaskOutput m n hp x, toMeasure_map_fintype]

private lemma isDecoderConsistent_blecMaskOutput_iff {m n : ℕ} (A : Finset (Fin n))
    (x₁ x₂ : Fin n → BlockSymbol m) :
    IsDecoderConsistent x₁ (blecMaskOutput A x₂) ↔ ∀ i ∈ A, x₁ i = x₂ i := by
  rw [isDecoderConsistent_iff]
  constructor
  · intro h i hi
    exact h i (x₂ i) (by simp [blecMaskOutput_apply, hi])
  · intro h i z hy
    by_cases hi : i ∈ A
    · simp only [blecMaskOutput_apply, hi, ↓reduceIte, ErasureSymbol.block.injEq] at hy
      rw [h i hi, hy]
    · simp [blecMaskOutput_apply, hi] at hy

private lemma blecUniformInput_consistent_prob {m n : ℕ} (A : Finset (Fin n))
    (x₀ : Fin n → BlockSymbol m) :
    (blecUniformInput m n).toMeasure
        {x₁ : Fin n → BlockSymbol m | ¬ IsDecoderConsistent x₁ (blecMaskOutput A x₀)} =
      ENNReal.ofReal (1 - ((2 : ℝ) ^ (m * A.card))⁻¹) := by
  classical
  let PX := (blecUniformInput m n).toMeasure
  let Cset : Set (Fin n → BlockSymbol m) :=
    {x₁ | IsDecoderConsistent x₁ (blecMaskOutput A x₀)}
  have hC_meas : MeasurableSet Cset := DiscreteMeasurableSpace.forall_measurableSet Cset
  let equivCompl :
      {x₁ : Fin n → BlockSymbol m // ∀ i ∈ A, x₁ i = x₀ i} ≃
        (∀ _ : {i : Fin n // i ∉ A}, BlockSymbol m) :=
    { toFun := fun x ⟨i, _⟩ ↦ x.1 i
      invFun := fun g ↦
        ⟨fun i ↦ if hi : i ∈ A then x₀ i else g ⟨i, hi⟩,
          fun i hi ↦ by simp [hi]⟩
      left_inv := fun ⟨x₁, hx₁⟩ ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i ∈ A <;> simp [hi, hx₁])
      right_inv := fun g ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  have hcard_compl : Fintype.card {i : Fin n // i ∉ A} = n - A.card := by
    have hc : Fintype.card {i : Fin n // i ∉ A} = Aᶜ.card := by
      simpa using Fintype.card_coe Aᶜ
    rw [hc, Finset.card_compl, Fintype.card_fin]
  have hcard_sub : Fintype.card Cset = 2 ^ (m * (n - A.card)) := by
    have hiff : ∀ x₁, x₁ ∈ Cset ↔ ∀ i ∈ A, x₁ i = x₀ i := fun x₁ ↦
      isDecoderConsistent_blecMaskOutput_iff A x₁ x₀
    calc
      Fintype.card Cset
          = Fintype.card {x₁ : Fin n → BlockSymbol m // ∀ i ∈ A, x₁ i = x₀ i} :=
            Fintype.card_congr (Equiv.subtypeEquivRight hiff)
      _ = Fintype.card (∀ _ : {i : Fin n // i ∉ A}, BlockSymbol m) :=
            Fintype.card_congr equivCompl
      _ = 2 ^ (m * (n - A.card)) := by simp [hcard_compl, ← pow_mul]
  have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hmul : m * (n - A.card) + m * A.card = m * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hPX_C : PX Cset = ((2 : ℝ≥0∞) ^ (m * A.card))⁻¹ := by
    rw [PMF.toMeasure_apply_fintype]
    have hsum :
        (∑ x₁ : Fin n → BlockSymbol m, Cset.indicator (blecUniformInput m n) x₁) =
          (Fintype.card Cset : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (m * n))⁻¹ := by
      have hconst : ∀ x₁ : Fin n → BlockSymbol m,
          Cset.indicator (blecUniformInput m n) x₁ =
            if x₁ ∈ Cset then ((2 : ℝ≥0∞) ^ (m * n))⁻¹ else 0 := by
        intro x₁; simp [Set.indicator_apply]
      simp_rw [hconst]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      exact (Fintype.card_ofFinset _ fun _ ↦ Finset.mem_filter_univ _).symm
    rw [hsum, hcard_sub, Nat.cast_pow, Nat.cast_ofNat, ← hmul, pow_add,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      ← mul_assoc,
      ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
      one_mul]
  have hcompl_eq :
      {x₁ : Fin n → BlockSymbol m | ¬ IsDecoderConsistent x₁ (blecMaskOutput A x₀)} = Csetᶜ :=
    rfl
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m * A.card) := by positivity
  rw [hcompl_eq, prob_compl_eq_one_sub hC_meas, hPX_C,
    ENNReal.ofReal_sub 1 (inv_nonneg.mpr hpow_pos.le), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hpow_pos, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- Exact conditional excess-distortion probability under `randomCodebookLaw m n QZ` for any fixed
source realization `s` and fixed unerased block set `A`. -/
theorem randomCodebookLaw_conditional_excessDistortionProb (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure QZ]
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ)
    (A : Finset (Fin n)) (s : EuclideanSpace ℝ (Fin k)) :
    (randomCodebookLaw m n QZ)
        {ω | d < distFn s ((ω (randomBlecDecIdx ω
          (blecMaskOutput A ((ω (randomBlecEncIdx QZ distFn d ω s)).1)))).2)} =
      ENNReal.ofReal
        (achievabilityKernel m A.card (QZ.real (genDistortionBall distFn d s))) := by
  classical
  set PΩ := randomCodebookLaw m n QZ
  let PX := (blecUniformInput m n).toMeasure
  set B := genDistortionBall distFn d s
  have hB_meas : MeasurableSet B :=
    measurableSet_le (hdist.comp (measurable_const.prodMk measurable_id)) measurable_const
  set r : ℝ := QZ.real B
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr1 : r ≤ 1 := measureReal_le_one
  have hQZB : QZ B = ENNReal.ofReal r := (ENNReal.ofReal_toReal (measure_ne_top QZ B)).symm
  have hQZB_compl : QZ Bᶜ = ENNReal.ofReal (1 - r) := by
    rw [prob_compl_eq_one_sub hB_meas, hQZB, ENNReal.ofReal_sub 1 hr0, ENNReal.ofReal_one]
  let decOut : RandomCodebook m n k → EuclideanSpace ℝ (Fin k) :=
    fun ω ↦ (ω (randomBlecDecIdx ω
      (blecMaskOutput A ((ω (randomBlecEncIdx QZ distFn d ω s)).1)))).2
  have hdecOut_meas : Measurable decOut := by
    have henc_s : Measurable fun ω : RandomCodebook m n k ↦
        (ω (randomBlecEncIdx QZ distFn d ω s)).1 :=
      (measurable_randomBlecEnc QZ hdist d).comp (measurable_id.prodMk measurable_const)
    have hmask : Measurable fun ω : RandomCodebook m n k ↦
        blecMaskOutput A ((ω (randomBlecEncIdx QZ distFn d ω s)).1) :=
      (Measurable.of_discrete (f := blecMaskOutput A)).comp henc_s
    exact measurable_randomBlecDec.comp (measurable_id.prodMk hmask)
  have hErr_compl :
      {ω : RandomCodebook m n k | d < distFn s (decOut ω)} = (decOut ⁻¹' B)ᶜ := by
    ext ω; simp [B, genDistortionBall_def, not_le]
  have hSuccess_meas : MeasurableSet (decOut ⁻¹' B) := hdecOut_meas hB_meas
  have hD_le_I : ∀ ω : RandomCodebook m n k,
      randomBlecDecIdx ω (blecMaskOutput A ((ω (randomBlecEncIdx QZ distFn d ω s)).1)) ≤
        randomBlecEncIdx QZ distFn d ω s :=
    fun ω ↦ randomBlecDecIdx_le ω _ (isDecoderConsistent_blecMaskOutput A _)
  rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
  · have hQZ_zero : QZ B = 0 := by rw [hQZB, ← hr_zero, ENNReal.ofReal_zero]
    have hI0 : ∀ ω : RandomCodebook m n k, randomBlecEncIdx QZ distFn d ω s = 0 := fun ω ↦
      randomBlecEncIdx_eq_zero_of_not QZ distFn d ω s fun h ↦ h.1.ne' hQZ_zero
    have hD0 : ∀ ω : RandomCodebook m n k,
        randomBlecDecIdx ω (blecMaskOutput A ((ω (randomBlecEncIdx QZ distFn d ω s)).1)) = 0 :=
      fun ω ↦ Nat.eq_zero_of_le_zero ((hD_le_I ω).trans (hI0 ω).le)
    have hpre0 : decOut ⁻¹' B = Set.pi ({0} : Finset ℕ) (fun _ : ℕ ↦ univ ×ˢ B) := by
      ext ω; simp [decOut, hD0 ω]
    have hP0 : PΩ (decOut ⁻¹' B) = 0 := by
      dsimp only [PΩ]
      rw [hpre0, randomCodebookLaw_def,
        Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.univ.prod hB_meas]
      simp [Measure.prod_prod, hQZ_zero]
    change PΩ {ω | d < distFn s (decOut ω)} = ENNReal.ofReal (achievabilityKernel m A.card r)
    rw [hErr_compl, prob_compl_eq_one_sub hSuccess_meas, hP0, tsub_zero,
      achievabilityKernel_def, ← hr_zero]
    norm_num
  · have hQZ_pos : 0 < QZ B := by rw [hQZB]; exact ENNReal.ofReal_pos.mpr hr_pos
    let Ex : Set (RandomCodebook m n k) := {ω | ∃ i : ℕ, (ω i).2 ∈ B}
    have hEx_compl_null : PΩ Exᶜ = 0 := by
      have hbound : ∀ N : ℕ, PΩ Exᶜ ≤ (ENNReal.ofReal (1 - r)) ^ N := by
        intro N
        have hsub : Exᶜ ⊆ Set.pi (Finset.range N) (fun _ : ℕ ↦ univ ×ˢ Bᶜ) := by
          intro ω hω i _
          simp only [Ex, mem_compl_iff, mem_ofPred_eq, not_exists] at hω
          exact ⟨trivial, hω i⟩
        calc
          PΩ Exᶜ ≤ PΩ (Set.pi (Finset.range N) (fun _ : ℕ ↦ univ ×ˢ Bᶜ)) := measure_mono hsub
          _ = ∏ _i ∈ Finset.range N, (PX.prod QZ) (univ ×ˢ Bᶜ) := by
                dsimp only [PΩ]
                rw [randomCodebookLaw_def,
                  Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.univ.prod hB_meas.compl]
          _ = (ENNReal.ofReal (1 - r)) ^ N := by simp [Measure.prod_prod, PX, hQZB_compl]
      have hlt1 : ENNReal.ofReal (1 - r) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
      exact nonpos_iff_eq_zero.mp
        (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1)
          (Filter.Eventually.of_forall hbound))
    let G : ℕ → Set (RandomCodebook m n k) := fun t ↦
      {ω | (∀ i < t, (ω i).2 ∉ B) ∧ (ω t).2 ∈ B ∧
        ∀ i < t, ¬ IsDecoderConsistent (ω i).1 (blecMaskOutput A ((ω t).1))}
    have hG_disj : Pairwise fun t₁ t₂ ↦ Disjoint (G t₁) (G t₂) := by
      intro t₁ t₂ hne
      rw [Set.disjoint_iff]
      intro ω hω
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact hω.2.1 t₁ hlt hω.1.2.1
      · exact hne rfl
      · exact hω.1.1 t₂ hgt hω.2.2.1
    have hEx_inter_eq : Ex ∩ (decOut ⁻¹' B) = ⋃ t : ℕ, G t := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_iUnion]
      constructor
      · rintro ⟨hex, hdec⟩
        let t := randomBlecEncIdx QZ distFn d ω s
        obtain ⟨ht_mem, ht_min⟩ :=
          (randomBlecEncIdx_eq_iff_of_pos_exists QZ distFn d ω s hQZ_pos hex).mp rfl
        let dIdx := randomBlecDecIdx ω (blecMaskOutput A ((ω t).1))
        have hd_le : dIdx ≤ t := hD_le_I ω
        have hd_eq : dIdx = t := by
          rcases lt_or_eq_of_le hd_le with hlt | heq
          · exact absurd hdec (ht_min dIdx hlt)
          · exact heq
        have hex_dec : ∃ i : ℕ, IsDecoderConsistent (ω i).1 (blecMaskOutput A ((ω t).1)) :=
          ⟨t, isDecoderConsistent_blecMaskOutput A ((ω t).1)⟩
        obtain ⟨_, hno_cons⟩ := (randomBlecDecIdx_eq_iff_of_exists ω _ hex_dec).mp hd_eq
        exact ⟨t, ht_min, ht_mem, hno_cons⟩
      · rintro ⟨t, ht_min, ht_mem, hno_cons⟩
        have hex : ∃ i : ℕ, (ω i).2 ∈ B := ⟨t, ht_mem⟩
        have hI_eq : randomBlecEncIdx QZ distFn d ω s = t :=
          (randomBlecEncIdx_eq_iff_of_pos_exists QZ distFn d ω s hQZ_pos hex).mpr ⟨ht_mem, ht_min⟩
        have hex_dec : ∃ i : ℕ, IsDecoderConsistent (ω i).1 (blecMaskOutput A ((ω t).1)) :=
          ⟨t, isDecoderConsistent_blecMaskOutput A ((ω t).1)⟩
        have hD_eq : randomBlecDecIdx ω (blecMaskOutput A ((ω t).1)) = t :=
          (randomBlecDecIdx_eq_iff_of_exists ω _ hex_dec).mpr
            ⟨isDecoderConsistent_blecMaskOutput A ((ω t).1), hno_cons⟩
        refine ⟨hex, ?_⟩
        dsimp [decOut]
        rw [hI_eq, hD_eq]
        exact ht_mem
    let c : ℝ := ((2 : ℝ) ^ (m * A.card))⁻¹
    have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    let q : ℝ := (1 - c) * (1 - r)
    have hG_meas_and_prob : ∀ t : ℕ,
        MeasurableSet (G t) ∧ PΩ (G t) = ENNReal.ofReal (q ^ t * r) := by
      intro t
      let cell : (Fin n → BlockSymbol m) → Set (RandomCodebook m n k) := fun x₀ ↦
        Set.pi (Finset.Iic t) fun i ↦
          if i = t then {x₀} ×ˢ B
          else {x₁ : Fin n → BlockSymbol m | ¬ IsDecoderConsistent x₁ (blecMaskOutput A x₀)} ×ˢ Bᶜ
      have hcell_meas : ∀ x₀, MeasurableSet (cell x₀) := fun x₀ ↦ by
        refine MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ ?_
        split_ifs
        · exact (DiscreteMeasurableSpace.forall_measurableSet _).prod hB_meas
        · exact (DiscreteMeasurableSpace.forall_measurableSet _).prod hB_meas.compl
      have hG_eq : G t = ⋃ x₀ : Fin n → BlockSymbol m, cell x₀ := by
        ext ω
        simp only [G, cell, mem_ofPred_eq, mem_iUnion, Set.mem_pi, Finset.mem_coe, Finset.mem_Iic]
        constructor
        · rintro ⟨ht_min, ht_mem, hno_cons⟩
          refine ⟨(ω t).1, fun i hi ↦ ?_⟩
          rcases eq_or_lt_of_le hi with rfl | hlt
          · simp [ht_mem]
          · simp only [hlt.ne, ↓reduceIte, mem_prod, mem_ofPred_eq, mem_compl_iff]
            exact ⟨hno_cons i hlt, ht_min i hlt⟩
        · rintro ⟨x₀, hx₀⟩
          have hxt : (ω t).1 = x₀ ∧ (ω t).2 ∈ B := by simpa using hx₀ t le_rfl
          refine ⟨fun i hi ↦ ?_, hxt.2, fun i hi ↦ ?_⟩
          · have hi_mem := hx₀ i hi.le
            simp only [hi.ne, ↓reduceIte, mem_prod, mem_compl_iff] at hi_mem
            exact hi_mem.2
          · have hi_mem := hx₀ i hi.le
            simp only [hi.ne, ↓reduceIte, mem_prod, mem_ofPred_eq] at hi_mem
            rw [hxt.1]
            exact hi_mem.1
      have hcell_disj : Pairwise fun x₁ x₂ ↦ Disjoint (cell x₁) (cell x₂) := by
        intro x₁ x₂ hne
        rw [Set.disjoint_iff]
        intro ω hω
        have h1 : (ω t).1 = x₁ ∧ (ω t).2 ∈ B := by
          simpa using hω.1 t (Finset.mem_coe.mpr (Finset.mem_Iic.mpr le_rfl))
        have h2 : (ω t).1 = x₂ ∧ (ω t).2 ∈ B := by
          simpa using hω.2 t (Finset.mem_coe.mpr (Finset.mem_Iic.mpr le_rfl))
        exact hne (h1.1.symm.trans h2.1)
      have hG_meas : MeasurableSet (G t) := by
        rw [hG_eq]; exact MeasurableSet.iUnion hcell_meas
      refine ⟨hG_meas, ?_⟩
      have hcell_prob : ∀ x₀ : Fin n → BlockSymbol m,
          PΩ (cell x₀) = ENNReal.ofReal (q ^ t) * (PX {x₀} * ENNReal.ofReal r) := by
        intro x₀
        dsimp only [PΩ, cell]
        rw [randomCodebookLaw_def, Measure.infinitePi_pi _ fun i _ ↦ by
          split_ifs
          · exact (DiscreteMeasurableSpace.forall_measurableSet _).prod hB_meas
          · exact (DiscreteMeasurableSpace.forall_measurableSet _).prod hB_meas.compl]
        have hIic : Finset.Iic t = insert t (Finset.range t) := by
          ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]; omega
        rw [hIic, Finset.prod_insert Finset.notMem_range_self]
        simp only [↓reduceIte, Measure.prod_prod, hQZB]
        have hprod_range :
            (∏ i ∈ Finset.range t,
              (PX.prod QZ)
                (if i = t then {x₀} ×ˢ B
                else
                  {x₁ | ¬ IsDecoderConsistent x₁ (blecMaskOutput A x₀)} ×ˢ Bᶜ)) =
              ENNReal.ofReal (q ^ t) := by
          have hcongr : ∀ i ∈ Finset.range t,
              (PX.prod QZ)
                  (if i = t then {x₀} ×ˢ B
                  else
                    {x₁ | ¬ IsDecoderConsistent x₁ (blecMaskOutput A x₀)} ×ˢ Bᶜ) =
                ENNReal.ofReal q := by
            intro i hi
            have hne : i ≠ t := (Finset.mem_range.mp hi).ne
            simp only [hne, ↓reduceIte, Measure.prod_prod, PX,
              blecUniformInput_consistent_prob A x₀, hQZB_compl]
            rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hc_le)]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range,
            ENNReal.ofReal_pow (mul_nonneg (sub_nonneg.mpr hc_le) (sub_nonneg.mpr hr1))]
        rw [hprod_range, mul_comm]
      rw [hG_eq, measure_iUnion hcell_disj hcell_meas, tsum_fintype]
      simp_rw [hcell_prob, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsum_PX : (∑ x₀ : Fin n → BlockSymbol m, PX {x₀}) = 1 := by
        have huniv : PX univ = 1 := measure_univ
        rw [PMF.toMeasure_apply_fintype] at huniv
        simpa [PX, PMF.toMeasure_apply_singleton] using huniv
      rw [hsum_PX, one_mul,
        ← ENNReal.ofReal_mul
          (pow_nonneg (mul_nonneg (sub_nonneg.mpr hc_le) (sub_nonneg.mpr hr1)) t)]
    have hP_succ : PΩ (decOut ⁻¹' B) = PΩ (⋃ t : ℕ, G t) := by
      have hUG_meas : MeasurableSet (⋃ t : ℕ, G t) :=
        MeasurableSet.iUnion fun t ↦ (hG_meas_and_prob t).1
      have hInter_meas : MeasurableSet (Ex ∩ decOut ⁻¹' B) := hEx_inter_eq ▸ hUG_meas
      have hdiff : decOut ⁻¹' B \ (Ex ∩ decOut ⁻¹' B) ⊆ Exᶜ := fun _ hω hEx ↦ hω.2 ⟨hEx, hω.1⟩
      have hnull : PΩ (decOut ⁻¹' B \ (Ex ∩ decOut ⁻¹' B)) = 0 :=
        measure_mono_null hdiff hEx_compl_null
      have hunion :
          (Ex ∩ decOut ⁻¹' B) ∪ (decOut ⁻¹' B \ (Ex ∩ decOut ⁻¹' B)) = decOut ⁻¹' B := by
        ext ω; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
      rw [← hunion, measure_union disjoint_sdiff_self_right (hSuccess_meas.diff hInter_meas),
        hnull, add_zero, hEx_inter_eq]
    have hq_nonneg : 0 ≤ q := mul_nonneg (sub_nonneg.mpr hc_le) (sub_nonneg.mpr hr1)
    have hq_lt1 : q < 1 := by
      have hc0 : 0 ≤ c := by positivity
      have h1r : 1 - r < 1 := by linarith
      have h1c : 1 - c ≤ 1 := by linarith
      nlinarith
    have hsumm : Summable fun t : ℕ ↦ q ^ t * r :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt1).mul_right r
    have htsum_val : (∑' t : ℕ, q ^ t * r) =
        ((2 : ℝ) ^ (m * A.card) * r) / (1 + ((2 : ℝ) ^ (m * A.card) - 1) * r) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hq_nonneg hq_lt1]
      have hM_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m * A.card) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hden_pos : 0 < 1 + ((2 : ℝ) ^ (m * A.card) - 1) * r := by nlinarith
      have h1q : 1 - q = c * (1 + ((2 : ℝ) ^ (m * A.card) - 1) * r) := by
        dsimp [q, c]; field_simp; ring
      rw [h1q]
      dsimp [c]
      field_simp
    have hP_val : PΩ (decOut ⁻¹' B) =
        ENNReal.ofReal (((2 : ℝ) ^ (m * A.card) * r) /
          (1 + ((2 : ℝ) ^ (m * A.card) - 1) * r)) := by
      rw [hP_succ, measure_iUnion hG_disj fun t ↦ (hG_meas_and_prob t).1]
      simp_rw [(hG_meas_and_prob _).2]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg hq_nonneg t) hr0) hsumm,
        htsum_val]
    have hM_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m * A.card) :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hden_pos : 0 < 1 + ((2 : ℝ) ^ (m * A.card) - 1) * r := by nlinarith
    have hfrac_nonneg : 0 ≤ ((2 : ℝ) ^ (m * A.card) * r) /
        (1 + ((2 : ℝ) ^ (m * A.card) - 1) * r) := div_nonneg (by positivity) hden_pos.le
    change PΩ {ω | d < distFn s (decOut ω)} = ENNReal.ofReal (achievabilityKernel m A.card r)
    rw [hErr_compl, prob_compl_eq_one_sub hSuccess_meas, hP_val,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hfrac_nonneg, achievabilityKernel_def]
    congr 1
    field_simp
    ring

private lemma measurable_blecBlockKernel_enc_err (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ] (p : Fin n → ℝ)
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    Measurable fun qs : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) ↦
      blecBlockKernel m n p ((qs.1 (randomBlecEncIdx QZ distFn d qs.1 qs.2)).1)
        {y | d < distFn qs.2 ((qs.1 (randomBlecDecIdx qs.1 y)).2)} := by
  let enc : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) → (Fin n → BlockSymbol m) :=
    fun q ↦ (q.1 (randomBlecEncIdx QZ distFn d q.1 q.2)).1
  let dec : RandomCodebook m n k × (Fin n → ErasureSymbol m) → EuclideanSpace ℝ (Fin k) :=
    fun q ↦ (q.1 (randomBlecDecIdx q.1 q.2)).2
  have henc : Measurable enc := measurable_randomBlecEnc QZ hdist d
  have hdec : Measurable dec := measurable_randomBlecDec
  have hE2 : MeasurableSet
      {qsy : (RandomCodebook m n k × EuclideanSpace ℝ (Fin k)) × (Fin n → ErasureSymbol m) |
        d < distFn qsy.1.2 (dec (qsy.1.1, qsy.2))} :=
    measurableSet_lt measurable_const
      (hdist.comp ((measurable_snd.comp measurable_fst).prodMk
        (hdec.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  have hraw :=
    Kernel.measurable_kernel_prodMk_left (κ := (blecBlockKernel m n p).comap enc henc) hE2
  simp only [Kernel.comap_apply] at hraw
  exact hraw

private lemma compProd_randomBlecDetCode_err_eq (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ]
    (QS : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QS] (p : Fin n → ℝ)
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) (ω : RandomCodebook m n k) :
    (QS.compProd ((blecBlockKernel m n p).comap
        (randomBlecDetCode m n QZ distFn hdist d ω).enc
        (randomBlecDetCode m n QZ distFn hdist d ω).measurable_enc))
        {sy | d < distFn sy.1 ((randomBlecDetCode m n QZ distFn hdist d ω).dec sy.2)} =
      ∫⁻ s, blecBlockKernel m n p ((ω (randomBlecEncIdx QZ distFn d ω s)).1)
        {y | d < distFn s ((ω (randomBlecDecIdx ω y)).2)} ∂QS := by
  have hdec_ω : Measurable ((randomBlecDetCode m n QZ distFn hdist d ω).dec) :=
    measurable_randomBlecDec.comp (measurable_const.prodMk measurable_id)
  have hE_ω : MeasurableSet
      {sy : EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m) |
        d < distFn sy.1 ((randomBlecDetCode m n QZ distFn hdist d ω).dec sy.2)} :=
    measurableSet_lt measurable_const
      (hdist.comp (measurable_fst.prodMk (hdec_ω.comp measurable_snd)))
  rw [Measure.compProd_apply hE_ω]
  simp_rw [Kernel.comap_apply]
  rfl

private lemma measurable_randomBlecDetCode_fib (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ]
    (QS : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QS] (p : Fin n → ℝ)
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    Measurable fun ω ↦
      (QS.compProd ((blecBlockKernel m n p).comap
        (randomBlecDetCode m n QZ distFn hdist d ω).enc
        (randomBlecDetCode m n QZ distFn hdist d ω).measurable_enc))
        {sy | d < distFn sy.1 ((randomBlecDetCode m n QZ distFn hdist d ω).dec sy.2)} := by
  simp_rw [compProd_randomBlecDetCode_err_eq m n QZ QS p hdist d]
  exact Measurable.lintegral_prod_right (measurable_blecBlockKernel_enc_err m n QZ p hdist d)

private lemma measurable_randomBlecDetCode_genExcessDistortionProb (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QZ]
    (QS : Measure (EuclideanSpace ℝ (Fin k))) [SFinite QS] (p : Fin n → ℝ)
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    Measurable fun ω ↦
      (randomBlecDetCode m n QZ distFn hdist d ω).genExcessDistortionProb QS p distFn d :=
  ENNReal.measurable_toReal.comp (measurable_randomBlecDetCode_fib m n QZ QS p hdist d)

/-- Unrolling identity showing that the `RandomizedJSCCCode` excess-distortion probability of
`randomBlecJSCCCode` equals the `randomCodebookLaw` expectation of the fiberwise deterministic
excess-distortion probabilities `(randomBlecDetCode ... ω).genExcessDistortionProb`. -/
theorem randomBlecJSCCCode_genExcessDistortionProb_eq_integral.{u} (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure QZ]
    (QS : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure QS]
    (p : Fin n → ℝ)
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    (randomBlecJSCCCode.{u} m n QZ distFn hdist d).genExcessDistortionProb QS p distFn d =
      ∫ ω, (randomBlecDetCode m n QZ distFn hdist d ω).genExcessDistortionProb QS p distFn d
        ∂randomCodebookLaw m n QZ := by
  let PΩ := randomCodebookLaw m n QZ
  let UΩ := ULift.{u} (RandomCodebook m n k)
  let enc : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) → (Fin n → BlockSymbol m) :=
    fun q ↦ (q.1 (randomBlecEncIdx QZ distFn d q.1 q.2)).1
  let dec : RandomCodebook m n k × (Fin n → ErasureSymbol m) → EuclideanSpace ℝ (Fin k) :=
    fun q ↦ (q.1 (randomBlecDecIdx q.1 q.2)).2
  have hdec : Measurable dec := measurable_randomBlecDec
  have hE : MeasurableSet
      {w : (((UΩ × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
          (Fin n → ErasureSymbol m)) × EuclideanSpace ℝ (Fin k) |
        d < distFn w.1.1.1.2 w.2} :=
    measurableSet_lt measurable_const
      (hdist.comp ((measurable_snd.comp (measurable_fst.comp
        (measurable_fst.comp measurable_fst))).prodMk measurable_snd))
  have h1 : MeasurableSet
      {u : ((UΩ × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
          (Fin n → ErasureSymbol m) |
        d < distFn u.1.1.2 (dec (u.1.1.1.down, u.2))} :=
    measurableSet_lt measurable_const
      (hdist.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        (hdec.comp ((measurable_down.comp (measurable_fst.comp
          (measurable_fst.comp measurable_fst))).prodMk measurable_snd))))
  have hjoint_lintegral :
      (randomBlecJSCCCode.{u} m n QZ distFn hdist d).genJointLaw QS p
          {w | d < distFn w.1.1.1.2 w.2} =
        ∫⁻ ω,
          (QS.compProd ((blecBlockKernel m n p).comap
            (randomBlecDetCode m n QZ distFn hdist d ω).enc
            (randomBlecDetCode m n QZ distFn hdist d ω).measurable_enc))
            {sy | d < distFn sy.1 ((randomBlecDetCode m n QZ distFn hdist d ω).dec sy.2)}
          ∂PΩ := by
    unfold RandomizedJSCCCode.genJointLaw randomBlecJSCCCode
    dsimp
    rw [Measure.compProd_apply hE]
    simp_rw [Kernel.comap_apply, Kernel.deterministic_apply]
    have hpre1 : ∀ u : ((UΩ × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m)) ×
          (Fin n → ErasureSymbol m),
        Measure.dirac ((u.1.1.1.down (randomBlecDecIdx u.1.1.1.down u.2)).2)
            (Prod.mk u ⁻¹' {w | d < distFn w.1.1.1.2 w.2}) =
          ({u' | d < distFn u'.1.1.2 (dec (u'.1.1.1.down, u'.2))} : Set _).indicator 1 u := by
      intro u
      rw [Measure.dirac_apply' _ (hE.preimage measurable_prodMk_left)]
      rfl
    simp_rw [hpre1]
    rw [lintegral_indicator_one h1, Measure.compProd_apply h1]
    simp_rw [Kernel.comap_apply]
    have hf_meas : Measurable fun a : (UΩ × EuclideanSpace ℝ (Fin k)) × (Fin n → BlockSymbol m) ↦
        blecBlockKernel m n p a.2
          (Prod.mk a ⁻¹' {u | d < distFn u.1.1.2 (dec (u.1.1.1.down, u.2))}) := by
      have hraw := Kernel.measurable_kernel_prodMk_left
        (κ := (blecBlockKernel m n p).comap Prod.snd measurable_snd) h1
      simpa only [Kernel.comap_apply] using hraw
    rw [Measure.lintegral_compProd hf_meas]
    simp_rw [Kernel.deterministic_apply]
    have hdirac_int : ∀ qs : UΩ × EuclideanSpace ℝ (Fin k),
        (∫⁻ x, blecBlockKernel m n p x
            (Prod.mk (qs, x) ⁻¹' {u | d < distFn u.1.1.2 (dec (u.1.1.1.down, u.2))})
          ∂Measure.dirac ((qs.1.down (randomBlecEncIdx QZ distFn d qs.1.down qs.2)).1)) =
          blecBlockKernel m n p (enc (qs.1.down, qs.2))
            {y | d < distFn qs.2 (dec (qs.1.down, y))} := by
      intro qs
      have hsec : MeasurableSet
          {xy : (Fin n → BlockSymbol m) × (Fin n → ErasureSymbol m) |
            d < distFn qs.2 (dec (qs.1.down, xy.2))} :=
        measurableSet_lt measurable_const
          (hdist.comp (measurable_const.prodMk
            (hdec.comp (measurable_const.prodMk measurable_snd))))
      exact lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hsec)
    simp_rw [hdirac_int]
    have hprod_meas : Measurable fun qs : UΩ × EuclideanSpace ℝ (Fin k) ↦
        blecBlockKernel m n p (enc (qs.1.down, qs.2))
          {y | d < distFn qs.2 (dec (qs.1.down, y))} :=
      (measurable_blecBlockKernel_enc_err m n QZ p hdist d).comp
        ((measurable_down.comp measurable_fst).prodMk measurable_snd)
    rw [MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable]
    dsimp only [enc, dec]
    simp_rw [fun ω : UΩ ↦ (compProd_randomBlecDetCode_err_eq m n QZ QS p hdist d ω.down).symm]
    exact MeasureTheory.lintegral_map
      (measurable_randomBlecDetCode_fib m n QZ QS p hdist d) measurable_up
  have hfib_meas := measurable_randomBlecDetCode_fib m n QZ QS p hdist d
  have hfib_lt_top : ∀ᵐ ω ∂PΩ,
      (QS.compProd ((blecBlockKernel m n p).comap
        (randomBlecDetCode m n QZ distFn hdist d ω).enc
        (randomBlecDetCode m n QZ distFn hdist d ω).measurable_enc))
        {sy | d < distFn sy.1 ((randomBlecDetCode m n QZ distFn hdist d ω).dec sy.2)} < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _
  rw [RandomizedJSCCCode.genExcessDistortionProb, measureReal_def, hjoint_lintegral,
    ← integral_toReal hfib_meas.aemeasurable hfib_lt_top]
  rfl

/-- Exact ensemble-average excess-distortion probability of `randomBlecDetCode` over
`randomCodebookLaw m n QZ` for arbitrary Borel probability laws `QS`, `QZ` on
`EuclideanSpace ℝ (Fin k)` and arbitrary jointly measurable distortion `distFn`. -/
theorem integral_randomBlecDetCode_genExcessDistortionProb (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure QZ]
    (QS : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure QS]
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    (∫ ω, (randomBlecDetCode m n QZ distFn hdist d ω).genExcessDistortionProb QS p distFn d
        ∂randomCodebookLaw m n QZ) =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ∫ s, achievabilityKernel m j (QZ.real (genDistortionBall distFn d s)) ∂QS := by
  classical
  let PΩ := randomCodebookLaw m n QZ
  let enc : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) → (Fin n → BlockSymbol m) :=
    fun q ↦ (q.1 (randomBlecEncIdx QZ distFn d q.1 q.2)).1
  let dec : RandomCodebook m n k × (Fin n → ErasureSymbol m) → EuclideanSpace ℝ (Fin k) :=
    fun q ↦ (q.1 (randomBlecDecIdx q.1 q.2)).2
  have henc : Measurable enc := measurable_randomBlecEnc QZ hdist d
  have hdec : Measurable dec := measurable_randomBlecDec
  let indA : Finset (Fin n) → RandomCodebook m n k × EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun A q ↦ if d < distFn q.2 (dec (q.1, blecMaskOutput A (enc q))) then 1 else 0
  have hindA_meas : ∀ A : Finset (Fin n), Measurable (indA A) := fun A ↦ by
    have hmap : Measurable fun q : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) ↦
        (q.2, dec (q.1, blecMaskOutput A (enc q))) :=
      measurable_snd.prodMk
        (hdec.comp (measurable_fst.prodMk
          ((Measurable.of_discrete (f := blecMaskOutput A)).comp henc)))
    have hS : MeasurableSet
        {q : RandomCodebook m n k × EuclideanSpace ℝ (Fin k) |
          d < distFn q.2 (dec (q.1, blecMaskOutput A (enc q)))} :=
      measurableSet_lt measurable_const (hdist.comp hmap)
    exact Measurable.ite hS measurable_const measurable_const
  let fib : RandomCodebook m n k → ℝ≥0∞ := fun ω ↦
    (QS.compProd ((blecBlockKernel m n p).comap
      (randomBlecDetCode m n QZ distFn hdist d ω).enc
      (randomBlecDetCode m n QZ distFn hdist d ω).measurable_enc))
      {sy | d < distFn sy.1 ((randomBlecDetCode m n QZ distFn hdist d ω).dec sy.2)}
  have hfib_sum : ∀ ω : RandomCodebook m n k,
      fib ω = ∑ A : Finset (Fin n), blecErasureSetPMF p A * ∫⁻ s, indA A (ω, s) ∂QS := by
    intro ω
    have hE_ω : MeasurableSet
        {sy : EuclideanSpace ℝ (Fin k) × (Fin n → ErasureSymbol m) |
          d < distFn sy.1 ((randomBlecDetCode m n QZ distFn hdist d ω).dec sy.2)} :=
      measurableSet_lt measurable_const
        (hdist.comp (measurable_fst.prodMk
          ((hdec.comp (measurable_const.prodMk measurable_id)).comp measurable_snd)))
    dsimp [fib]
    rw [Measure.compProd_apply hE_ω]
    simp_rw [Kernel.comap_apply, blecBlockKernel_apply_eq_sum_mask hp]
    have hpoint : ∀ s : EuclideanSpace ℝ (Fin k),
        (∑ A : Finset (Fin n),
            ((fun A' ↦ blecMaskOutput A' ((randomBlecDetCode m n QZ distFn hdist d ω).enc s)) ⁻¹'
                (Prod.mk s ⁻¹'
                  {sy | d < distFn sy.1 ((randomBlecDetCode m n QZ distFn hdist d ω).dec sy.2)})
              ).indicator (blecErasureSetPMF p) A) =
          ∑ A : Finset (Fin n), blecErasureSetPMF p A * indA A (ω, s) := by
      intro s
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Set.indicator_apply]
      change (if d < distFn s (dec (ω, blecMaskOutput A (enc (ω, s))))
        then blecErasureSetPMF p A else 0) = blecErasureSetPMF p A * indA A (ω, s)
      by_cases hcond : d < distFn s (dec (ω, blecMaskOutput A (enc (ω, s))))
      · simp [indA, hcond]
      · simp [indA, hcond]
    simp_rw [hpoint]
    rw [lintegral_sum_finset QS Finset.univ
      (f := fun A s ↦ blecErasureSetPMF p A * indA A (ω, s))
      fun A _ ↦ ((hindA_meas A).comp measurable_prodMk_left).const_mul _]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    exact lintegral_const_mul _ ((hindA_meas A).comp measurable_prodMk_left)
  have hfib_meas : Measurable fib := by
    rw [funext hfib_sum]
    exact Finset.measurable_sum _ fun A _ ↦
      (Measurable.lintegral_prod_right (hindA_meas A)).const_mul _
  have hlintegral_eval :
      (∫⁻ ω, fib ω ∂PΩ) =
        ∑ A : Finset (Fin n),
          blecErasureSetPMF p A *
            ∫⁻ s,
              ENNReal.ofReal
                (achievabilityKernel m A.card (QZ.real (genDistortionBall distFn d s))) ∂QS := by
    simp_rw [hfib_sum]
    rw [lintegral_sum_finset PΩ Finset.univ fun A _ ↦
      (Measurable.lintegral_prod_right (hindA_meas A)).const_mul _]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right (hindA_meas A)),
      ← lintegral_prod _ (hindA_meas A).aemeasurable,
      lintegral_prod_symm _ (hindA_meas A).aemeasurable]
    congr 1
    refine lintegral_congr fun s ↦ ?_
    have hind_eq : (fun ω : RandomCodebook m n k ↦ indA A (ω, s)) =
        {ω | d < distFn s (dec (ω, blecMaskOutput A (enc (ω, s))))}.indicator 1 := by
      ext ω; simp [indA, Set.indicator_apply]
    have hmap_ω : Measurable fun ω : RandomCodebook m n k ↦
        (s, dec (ω, blecMaskOutput A (enc (ω, s)))) :=
      measurable_const.prodMk
        (hdec.comp (measurable_id.prodMk
          ((Measurable.of_discrete (f := blecMaskOutput A)).comp
            (henc.comp (measurable_id.prodMk measurable_const)))))
    have hS_meas : MeasurableSet
        {ω : RandomCodebook m n k | d < distFn s (dec (ω, blecMaskOutput A (enc (ω, s))))} :=
      measurableSet_lt measurable_const (hdist.comp hmap_ω)
    rw [hind_eq, lintegral_indicator_one hS_meas]
    exact randomCodebookLaw_conditional_excessDistortionProb m n QZ hdist d A s
  have hkern_meas : ∀ j : ℕ,
      Measurable fun s ↦ achievabilityKernel m j (QZ.real (genDistortionBall distFn d s)) := by
    intro j
    have hball_real : Measurable fun s ↦ QZ.real (genDistortionBall distFn d s) :=
      ENNReal.measurable_toReal.comp (measurable_measure_genDistortionBall QZ hdist d)
    have hkern_fn : Measurable (achievabilityKernel m j) := by
      rw [funext (achievabilityKernel_def m j)]
      fun_prop
    exact hkern_fn.comp hball_real
  have hkern_nonneg : ∀ (j : ℕ) (s : EuclideanSpace ℝ (Fin k)),
      0 ≤ achievabilityKernel m j (QZ.real (genDistortionBall distFn d s)) := by
    intro j s
    rw [achievabilityKernel_def]
    have hr0 : 0 ≤ QZ.real (genDistortionBall distFn d s) := measureReal_nonneg
    have hr1 : QZ.real (genDistortionBall distFn d s) ≤ 1 := measureReal_le_one
    have hM : (1 : ℝ) ≤ (2 : ℝ) ^ (m * j) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact div_nonneg (by linarith) (by nlinarith)
  have htoReal :
      (∫ ω, (randomBlecDetCode m n QZ distFn hdist d ω).genExcessDistortionProb QS p distFn d
          ∂PΩ) =
        (∫⁻ ω, fib ω ∂PΩ).toReal :=
    integral_toReal hfib_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)
  rw [htoReal, hlintegral_eval, ENNReal.toReal_sum fun A _ ↦
    ENNReal.mul_ne_top
      (ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one _ _) ENNReal.one_lt_top))
      (ne_of_lt (by
        calc
          (∫⁻ s, ENNReal.ofReal
              (achievabilityKernel m A.card (QZ.real (genDistortionBall distFn d s))) ∂QS)
              ≤ ∫⁻ _s, (1 : ℝ≥0∞) ∂QS := lintegral_mono fun s ↦ by
                rw [← ENNReal.ofReal_one]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [achievabilityKernel_def]
                have hr0 : 0 ≤ QZ.real (genDistortionBall distFn d s) := measureReal_nonneg
                have hr1 : QZ.real (genDistortionBall distFn d s) ≤ 1 := measureReal_le_one
                have hM : (1 : ℝ) ≤ (2 : ℝ) ^ (m * A.card) :=
                  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
                rw [div_le_one (by nlinarith)]
                nlinarith
          _ < ⊤ := by simp))]
  have hterm_toReal : ∀ A : Finset (Fin n),
      (blecErasureSetPMF p A *
          ∫⁻ s, ENNReal.ofReal
            (achievabilityKernel m A.card (QZ.real (genDistortionBall distFn d s))) ∂QS).toReal =
        ((∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i) *
          ∫ s, achievabilityKernel m A.card (QZ.real (genDistortionBall distFn d s)) ∂QS := by
    intro A
    have hprod_nonneg : 0 ≤ (∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i :=
      mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2)
        (Finset.prod_nonneg fun i _ ↦ (hp i).1)
    rw [ENNReal.toReal_mul, blecErasureSetPMF_apply hp, ENNReal.toReal_ofReal hprod_nonneg]
    congr 1
    have hint_toReal := integral_toReal (μ := QS)
      ((hkern_meas A.card).ennreal_ofReal.aemeasurable)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    rw [← hint_toReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    exact ENNReal.toReal_ofReal (hkern_nonneg A.card s)
  simp_rw [hterm_toReal]
  have hpart :
      (∑ A : Finset (Fin n),
          ((∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i) *
            ∫ s, achievabilityKernel m A.card (QZ.real (genDistortionBall distFn d s)) ∂QS) =
        ∑ j ∈ Finset.range (n + 1),
          (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
            (∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i) *
            ∫ s, achievabilityKernel m j (QZ.real (genDistortionBall distFn d s)) ∂QS := by
    have huniv : (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.range (n + 1)).biUnion
          fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := by
      ext A
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, true_iff]
      exact ⟨A.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A),
        Finset.subset_univ A, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)))
        fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      exact hne ((Finset.mem_powersetCard.mp hA₁).2.symm.trans
        (Finset.mem_powersetCard.mp hA₂).2)
    conv_lhs => rw [huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_powersetCard.mp hA).2]
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← erasureCountPMF_eq_sum]

/-- Exact ensemble-average excess-distortion probability of `randomBlecJSCCCode` for arbitrary
Borel source and reproduction probability distributions `QS`, `QZ` on `EuclideanSpace ℝ (Fin k)`
and arbitrary jointly measurable distortion `distFn`. -/
theorem general_sources_ensemble_excessDistortionProb.{u} (m n : ℕ) {k : ℕ}
    (QZ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure QZ]
    (QS : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure QS]
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    {distFn : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hdist : Measurable (Function.uncurry distFn)) (d : ℝ) :
    (randomBlecJSCCCode.{u} m n QZ distFn hdist d).genExcessDistortionProb QS p distFn d =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ∫ s, achievabilityKernel m j (QZ.real (genDistortionBall distFn d s)) ∂QS := by
  rw [randomBlecJSCCCode_genExcessDistortionProb_eq_integral.{u},
    integral_randomBlecDetCode_genExcessDistortionProb m n QZ QS hp hdist d]

/-! ### 3. GMS–BLEC non-asymptotic achievability, stationary case, and kernel comparison -/

/-- Per-symbol squared Euclidean distortion $\|s - z\|^2 / k$ on `EuclideanSpace ℝ (Fin k)`. -/
def gmsBlecDistortion (k : ℕ) (s z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖s - z‖ ^ 2 / (k : ℝ)

lemma gmsBlecDistortion_def (k : ℕ) (s z : EuclideanSpace ℝ (Fin k)) :
    gmsBlecDistortion k s z = ‖s - z‖ ^ 2 / (k : ℝ) :=
  rfl

/-- Joint Borel measurability of `gmsBlecDistortion k`. -/
theorem measurable_gmsBlecDistortion (k : ℕ) :
    Measurable (Function.uncurry (gmsBlecDistortion k)) := by
  have hEq : Function.uncurry (gmsBlecDistortion k) =
      fun sz : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        ‖sz.1 - sz.2‖ ^ 2 / (k : ℝ) := rfl
  rw [hEq]
  fun_prop

/-- Deterministic $(n, k)$ GMS–BLEC code induced by codebook realization `ω` with spherical
reproduction law `sphericalReproductionMeasure k (σ^2 - d)`. -/
def gmsBlecDetCode (m n k : ℕ) [NeZero k] (σ d : ℝ) (ω : RandomCodebook m n k) :
    DeterministicJSCCCode m n k :=
  randomBlecDetCode m n (sphericalReproductionMeasure k (σ ^ 2 - d))
    (gmsBlecDistortion k) (measurable_gmsBlecDistortion k) d ω

/-- Shared-codebook randomized $(n, k)$ GMS–BLEC code $C_{n, k}^{(d)}$ with spherical reproduction
law `sphericalReproductionMeasure k (σ^2 - d)`. -/
def gmsBlecJSCCCode.{u} (m n k : ℕ) [NeZero k] (σ d : ℝ) : RandomizedJSCCCode.{u} m n k :=
  randomBlecJSCCCode.{u} m n (sphericalReproductionMeasure k (σ ^ 2 - d))
    (gmsBlecDistortion k) (measurable_gmsBlecDistortion k) d

private lemma det_genExcessDistortionProb_gmsBlec {m n k : ℕ} (hk : 1 ≤ k)
    (C : DeterministicJSCCCode m n k) (p : Fin n → ℝ) (σ d : ℝ) :
    C.genExcessDistortionProb (gaussianSourceMeasure k σ) p (gmsBlecDistortion k) d =
      C.excessDistortionProb p σ d := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  change ((gaussianSourceMeasure k σ).compProd
      ((blecBlockKernel m n p).comap C.enc C.measurable_enc)).real
        {sy | d < gmsBlecDistortion k sy.1 (C.dec sy.2)} =
    ((gaussianSourceMeasure k σ).compProd
      ((blecBlockKernel m n p).comap C.enc C.measurable_enc)).real
        {sy | (k : ℝ) * d < ‖sy.1 - C.dec sy.2‖ ^ 2}
  congr 1
  ext sy
  simp only [mem_ofPred_eq, gmsBlecDistortion_def, lt_div_iff₀ hk_pos]
  constructor <;> intro h <;> linarith

private lemma rand_genExcessDistortionProb_gmsBlec.{u} {m n k : ℕ} (hk : 1 ≤ k)
    (C : RandomizedJSCCCode.{u} m n k) (p : Fin n → ℝ) (σ d : ℝ) :
    C.genExcessDistortionProb (gaussianSourceMeasure k σ) p (gmsBlecDistortion k) d =
      C.excessDistortionProb p σ d := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  change (C.jointLaw p σ).real {w | d < gmsBlecDistortion k w.1.1.1.2 w.2} =
    (C.jointLaw p σ).real {w | (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2}
  congr 1
  ext w
  simp only [mem_ofPred_eq, gmsBlecDistortion_def, lt_div_iff₀ hk_pos]
  constructor <;> intro h <;> linarith

/-- Exact codebook-ensemble expectation of the deterministic GMS–BLEC excess-distortion
probability: averaging `(gmsBlecDetCode m n k σ d ω).excessDistortionProb p σ d` over
`randomCodebookLaw` yields `nonasymptoticAchievabilityBound m n k p σ d`. -/
theorem integral_gmsBlecDetCode_excessDistortionProb_eq {m n k : ℕ} (hk : 1 ≤ k)
    [NeZero k] {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    (∫ ω, (gmsBlecDetCode m n k σ d ω).excessDistortionProb p σ d
        ∂randomCodebookLaw m n (sphericalReproductionMeasure k (σ ^ 2 - d))) =
      nonasymptoticAchievabilityBound m n k p σ d := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hconv : ∀ ω, (gmsBlecDetCode m n k σ d ω).excessDistortionProb p σ d =
      (gmsBlecDetCode m n k σ d ω).genExcessDistortionProb
        (gaussianSourceMeasure k σ) p (gmsBlecDistortion k) d :=
    fun ω ↦ (det_genExcessDistortionProb_gmsBlec hk _ p σ d).symm
  simp_rw [hconv, gmsBlecDetCode]
  rw [integral_randomBlecDetCode_genExcessDistortionProb m n
    (sphericalReproductionMeasure k (σ ^ 2 - d)) (gaussianSourceMeasure k σ) hp
    (measurable_gmsBlecDistortion k) d, nonasymptoticAchievabilityBound_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hball_eq : ∀ s : EuclideanSpace ℝ (Fin k),
      genDistortionBall (gmsBlecDistortion k) d s = distortionBall d s := by
    intro s
    ext z
    simp only [mem_genDistortionBall, mem_distortionBall, gmsBlecDistortion_def,
      div_le_iff₀ hk_pos]
    constructor <;> intro h <;> linarith
  simp_rw [hball_eq]
  have h_ae :
      (fun s : EuclideanSpace ℝ (Fin k) ↦
          achievabilityKernel m j
            ((sphericalReproductionMeasure k (σ ^ 2 - d)).real (distortionBall d s))) =ᵐ[
          gaussianSourceMeasure k σ]
        fun s ↦
          achievabilityKernel m j (sphericalCapProb k σ d (normalizedSourceEnergy σ s)) := by
    have hzero : ∀ᵐ s ∂gaussianSourceMeasure k σ, s ≠ 0 := by
      rw [ae_iff]
      simpa using gaussianSourceMeasure_singleton_zero hk hσ
    filter_upwards [hzero] with s hs
    rw [sphericalReproductionMeasure_distortionBall_eq_sphericalCapProb hk hσ hd hs]
  rw [integral_congr_ae h_ae]
  have hh_meas : Measurable fun υ : ℝ ↦ achievabilityKernel m j (sphericalCapProb k σ d υ) := by
    have hkern : Measurable (achievabilityKernel m j) := by
      rw [funext (achievabilityKernel_def m j)]; fun_prop
    exact hkern.comp (measurable_sphericalCapProb hk σ d)
  have hh_bdd : ∃ M, ∀ υ > 0, |achievabilityKernel m j (sphericalCapProb k σ d υ)| ≤ M := by
    refine ⟨1, fun υ _ ↦ ?_⟩
    have hρ := sphericalCapProb_mem_Icc k σ d υ
    have hM : (1 : ℝ) ≤ (2 : ℝ) ^ (m * j) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hnonneg : 0 ≤ achievabilityKernel m j (sphericalCapProb k σ d υ) := by
      rw [achievabilityKernel_def]
      exact div_nonneg (by linarith [hρ.2]) (by nlinarith [hρ.1])
    have hle1 : achievabilityKernel m j (sphericalCapProb k σ d υ) ≤ 1 := by
      rw [achievabilityKernel_def, div_le_one (by nlinarith [hρ.1])]
      nlinarith [hρ.1]
    rw [abs_of_nonneg hnonneg]
    exact hle1
  exact integral_comp_normalizedSourceEnergy hk hσ hh_meas hh_bdd

/-- Exact ensemble-average excess-distortion probability of `gmsBlecJSCCCode`: for every `k ≥ 1`,
`σ > 0`, `d ∈ (0, σ^2)`, and `p : Fin n → ℝ` with `∀ i, p i ∈ [0, 1]`, the excess-distortion
probability of `gmsBlecJSCCCode m n k σ d` equals
`nonasymptoticAchievabilityBound m n k p σ d`. -/
theorem gmsBlecEnsemble_excessDistortionProb_eq.{u} {m n k : ℕ} (hk : 1 ≤ k)
    [NeZero k] {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    (gmsBlecJSCCCode.{u} m n k σ d).excessDistortionProb p σ d =
      nonasymptoticAchievabilityBound m n k p σ d := by
  rw [← rand_genExcessDistortionProb_gmsBlec.{u} hk, gmsBlecJSCCCode,
    randomBlecJSCCCode_genExcessDistortionProb_eq_integral.{u},
    ← integral_gmsBlecDetCode_excessDistortionProb_eq hk hp hσ hd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact det_genExcessDistortionProb_gmsBlec hk (gmsBlecDetCode m n k σ d ω) p σ d

private lemma exists_le_integral_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) :
    ∃ ω : Ω, f ω ≤ ∫ ω', f ω' ∂P := by
  by_contra h
  push Not at h
  set c : ℝ := ∫ ω', f ω' ∂P
  have hsub_int : Integrable (fun ω ↦ f ω - c) P := hf.sub (integrable_const c)
  have hsub_nonneg : 0 ≤ fun ω ↦ f ω - c := fun ω ↦ sub_nonneg.mpr (h ω).le
  have hint_zero : ∫ ω, (f ω - c) ∂P = 0 := by
    rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  have hae_zero : ∀ᵐ ω ∂P, f ω - c = 0 :=
    (integral_eq_zero_iff_of_nonneg hsub_nonneg hsub_int).mp hint_zero
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω⟩ := hae_zero.exists
  linarith [h ω]

/-- Non-asymptotic GMS–BLEC achievability (deterministic code existence): for any `k ≥ 1`,
`σ > 0`, `d ∈ (0, σ^2)`, erasure profile `p : Fin n → ℝ` with `∀ i, p i ∈ [0, 1]`, and target
error probability `ε`, if `nonasymptoticAchievabilityBound m n k p σ d ≤ ε`, then there exists
an admissible deterministic $(d, \epsilon, n, k)$ joint source–channel code. -/
theorem exists_jscc_code_of_nonasymptoticAchievabilityBound {m n k : ℕ} (hk : 1 ≤ k)
    {p : Fin n → ℝ} {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hε : nonasymptoticAchievabilityBound m n k p σ d ≤ ε) :
    ExistsDeterministicJSCCCode m n k p σ d ε := by
  have : NeZero k := ⟨by omega⟩
  let PΩ := randomCodebookLaw m n (sphericalReproductionMeasure k (σ ^ 2 - d))
  let f : RandomCodebook m n k → ℝ :=
    fun ω ↦ (gmsBlecDetCode m n k σ d ω).excessDistortionProb p σ d
  have hconv : ∀ ω, f ω = (gmsBlecDetCode m n k σ d ω).genExcessDistortionProb
      (gaussianSourceMeasure k σ) p (gmsBlecDistortion k) d :=
    fun ω ↦ (det_genExcessDistortionProb_gmsBlec hk _ p σ d).symm
  have hf_meas : Measurable f := by
    rw [funext hconv]
    exact measurable_randomBlecDetCode_genExcessDistortionProb m n
      (sphericalReproductionMeasure k (σ ^ 2 - d)) (gaussianSourceMeasure k σ) p
      (measurable_gmsBlecDistortion k) d
  have hf_int : Integrable f PΩ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hconv ω]
    dsimp only [DeterministicJSCCCode.genExcessDistortionProb]
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  obtain ⟨ω, hω⟩ := exists_le_integral_prob hf_int
  rw [integral_gmsBlecDetCode_excessDistortionProb_eq hk hp hσ hd] at hω
  exact ⟨gmsBlecDetCode m n k σ d ω, hω.trans hε⟩

/-- Randomized-code corollary of `exists_jscc_code_of_nonasymptoticAchievabilityBound`: whenever
`nonasymptoticAchievabilityBound m n k p σ d ≤ ε`, there exists an admissible randomized
$(d, \epsilon, n, k)$ joint source–channel code. -/
theorem exists_randomized_jscc_code_of_nonasymptoticAchievabilityBound.{u} {m n k : ℕ}
    (hk : 1 ≤ k) {p : Fin n → ℝ} {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hε : nonasymptoticAchievabilityBound m n k p σ d ≤ ε) :
    ExistsJSCCCode.{u} m n k p σ d ε :=
  (exists_jscc_code_of_nonasymptoticAchievabilityBound hk hσ hd hp hε).existsJSCCCode.{u}

/-- Stationary BLEC specialization of `nonasymptoticAchievabilityBound`: when `p_i = p` for all
`i`, `erasureCountPMF` simplifies to `stationaryErasureCountPMF n p`. -/
theorem nonasymptoticAchievabilityBound_const (m n k : ℕ) (p σ d : ℝ) :
    nonasymptoticAchievabilityBound m n k (fun _ : Fin n ↦ p) σ d =
      ∑ j ∈ Finset.range (n + 1),
        stationaryErasureCountPMF n p j *
          ∫ υ in Ioi (0 : ℝ),
            sourceEnergyPDF k υ * achievabilityKernel m j (sphericalCapProb k σ d υ) := by
  rw [nonasymptoticAchievabilityBound_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [erasureCountPMF_const]

/-- Stationary BLEC non-asymptotic achievability: when all `n` channel uses share erasure
probability `p ∈ [0, 1]`, any target error `ε` at least the stationary binomial bound is
achievable by both deterministic and randomized $(d, \epsilon, n, k)$ source–channel codes. -/
theorem exists_jscc_code_stationary.{u} {m n k : ℕ} (hk : 1 ≤ k) {p σ d ε : ℝ}
    (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hp : p ∈ Icc (0 : ℝ) 1)
    (hε :
      (∑ j ∈ Finset.range (n + 1),
          stationaryErasureCountPMF n p j *
            ∫ υ in Ioi (0 : ℝ),
              sourceEnergyPDF k υ * achievabilityKernel m j (sphericalCapProb k σ d υ)) ≤ ε) :
    ExistsDeterministicJSCCCode m n k (fun _ : Fin n ↦ p) σ d ε ∧
      ExistsJSCCCode.{u} m n k (fun _ : Fin n ↦ p) σ d ε := by
  rw [← nonasymptoticAchievabilityBound_const] at hε
  have hdet := exists_jscc_code_of_nonasymptoticAchievabilityBound hk hσ hd (fun _ ↦ hp) hε
  exact ⟨hdet, hdet.existsJSCCCode.{u}⟩

/-- Pointwise tightening inequality $\Psi_j(\rho) \le \overline{\Psi}_j(\rho)$ for all
`ρ ∈ [0, 1]`. -/
theorem achievabilityKernel_le_altAchievabilityKernel {m j : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    achievabilityKernel m j ρ ≤ altAchievabilityKernel m j ρ := by
  rw [achievabilityKernel_def, altAchievabilityKernel_def]
  have hρ0 : 0 ≤ ρ := hρ.1
  have hM : (1 : ℝ) ≤ (2 : ℝ) ^ (m * j) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hden1 : 0 < 1 + ((2 : ℝ) ^ (m * j) - 1) * ρ := by nlinarith
  have hden2 : 0 < 1 + (2 : ℝ) ^ (m * j) * ρ := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hsq : 0 ≤ (2 : ℝ) ^ (m * j) * ρ ^ 2 := by positivity
  nlinarith

/-- Equality $\Psi_j(\rho) = \overline{\Psi}_j(\rho)$ holds on `[0, 1]` if and only if `ρ = 0`. -/
theorem achievabilityKernel_eq_altAchievabilityKernel_iff {m j : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    achievabilityKernel m j ρ = altAchievabilityKernel m j ρ ↔ ρ = 0 := by
  rw [achievabilityKernel_def, altAchievabilityKernel_def]
  have hρ0 : 0 ≤ ρ := hρ.1
  have hM : (1 : ℝ) ≤ (2 : ℝ) ^ (m * j) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hM_pos : (0 : ℝ) < (2 : ℝ) ^ (m * j) := by positivity
  have hden1 : 1 + ((2 : ℝ) ^ (m * j) - 1) * ρ ≠ 0 :=
    (by nlinarith : 0 < 1 + ((2 : ℝ) ^ (m * j) - 1) * ρ).ne'
  have hden2 : 1 + (2 : ℝ) ^ (m * j) * ρ ≠ 0 :=
    (by positivity : 0 < 1 + (2 : ℝ) ^ (m * j) * ρ).ne'
  rw [div_eq_div_iff hden1 hden2]
  constructor
  · intro h
    have hzero : (2 : ℝ) ^ (m * j) * ρ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hM0 | hρ2
    · exact absurd hM0 hM_pos.ne'
    · exact sq_eq_zero_iff.mp hρ2
  · rintro rfl
    ring

end Papers.arxiv_2609_38725
