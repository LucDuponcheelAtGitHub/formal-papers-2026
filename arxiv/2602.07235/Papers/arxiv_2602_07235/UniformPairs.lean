module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import Papers.arxiv_2602_07235.Capacity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Watermarking Capacity for Uniform Distributions on Token Pairs

Formalizes Corollary 4.2 (`mydraft.tex:389-396`), Appendix D (`mydraft.tex:732-864`, Table 2
3-token example, and repaired Claim D.1), and the Section 4 asymptotic limit (`mydraft.tex:396`)
of `arXiv:2602.07235v2`.

## Main declarations

- `OrderedPair`, `pairTokenPMF`, `uniformPairMeasure`: the class `P_2(X)` of uniform two-token
  distributions on `Fin N` and the uniform probability measure over `P_2(X)`.
- `avg_pairTokenPMF_apply`, `shannonEntropyReal_avg_pairTokenPMF`: average token distribution
  `1 / N` and average token entropy `log N`.
- `pairTargetEntropy`, `pairCapacityFormula`: repaired minimum conditional entropy `H(X | W)` and
  closed-form capacity formula `log₂ N - H(X | W)`.
- `majorizedBy_rowCounts`, `rowEntropy_ge_pairTargetEntropy`: row-count majorization bound and
  Schur-concavity lower bound on conditional entropy for every feasible choice function.
- `singleLetterMI_le_pairCapacityFormula`, `exists_validChannelRule_pairCapacityFormula`:
  converse upper bound and unit-interval inverse-CDF attainment for `I(W; X)`.
- `singleLetterCapacity_uniformPairMeasure`, `watermarkOperationalCapacity_uniformPairMeasure`,
  `watermarkOperationalCapacity_uniformPairMeasure_three`: Corollary 4.2 and Table 2 `N = 3`
  capacity value `2 / 3`.
- `tendsto_pairCapacityFormula`, `tendsto_watermarkOperationalCapacity_uniformPair`,
  `logb_two_div_sqrt_e_bounds`: Section 4 asymptotic limit `log₂ (2 / exp(1 / 2)) ≈ 0.2787`.

## Source correspondence

- Section 4 (`mydraft.tex:380-396`): `OrderedPair`, `pairTokenPMF`,
  `uniformPairMeasure`, `watermarkOperationalCapacity_uniformPairMeasure`,
  `tendsto_watermarkOperationalCapacity_uniformPair`, `logb_two_div_sqrt_e_bounds`.
- Appendix D (Table 2, Claim D.1, `mydraft.tex:732-864`):
  `avg_pairTokenPMF_apply`, `shannonEntropyReal_avg_pairTokenPMF`, `majorizedBy_rowCounts`,
  `rowEntropy_ge_pairTargetEntropy`, `singleLetterMI_le_pairCapacityFormula`,
  `exists_validChannelRule_pairCapacityFormula`,
  `watermarkOperationalCapacity_uniformPairMeasure_three`.

## Formalization Notes

Claim D.1 (`mydraft.tex:815-820`) omits the leading minus sign in the formula for
`min H(X | W)`; `pairTargetEntropy` formalizes the positive repaired minimum conditional entropy
matching `mydraft.tex:804-806, 858` and Corollary 4.2 (`mydraft.tex:392`).
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory ProbabilityTheory Set InformationTheory Filter
open scoped BigOperators ENNReal NNReal Topology

universe u

section PairDistributions

/-- Ordered pair `(i, j)` of distinct tokens `i < j` in `Fin N`, indexing the uniform two-token
distributions in the class of unordered token pairs. -/
@[expose, nolint defsWithUnderscore]
def OrderedPair (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

@[nolint defsWithUnderscore]
instance instMeasurableSpaceOrderedPair (N : ℕ) : MeasurableSpace (OrderedPair N) := ⊤

instance instDiscreteMeasurableSpaceOrderedPair (N : ℕ) :
    DiscreteMeasurableSpace (OrderedPair N) := inferInstance

@[nolint defsWithUnderscore]
instance instFintypeOrderedPair (N : ℕ) : Fintype (OrderedPair N) :=
  inferInstanceAs (Fintype {p : Fin N × Fin N // p.1 < p.2})

@[nolint defsWithUnderscore]
instance instDecidableEqOrderedPair (N : ℕ) : DecidableEq (OrderedPair N) :=
  inferInstanceAs (DecidableEq {p : Fin N × Fin N // p.1 < p.2})

/-- Existence of an ordered pair whenever `2 ≤ N`. -/
theorem nonempty_orderedPair {N : ℕ} (hN : 2 ≤ N) : Nonempty (OrderedPair N) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, hN⟩), by simp [Fin.lt_def]⟩⟩

instance instNonemptyOrderedPair (N : ℕ) [Nat.AtLeastTwo N] : Nonempty (OrderedPair N) :=
  nonempty_orderedPair Nat.AtLeastTwo.prop

private lemma card_orderedPair_filter_mem_and_mem (N : ℕ) (A : Finset (Fin N)) :
    (Finset.univ.filter fun p : OrderedPair N ↦ p.1.1 ∈ A ∧ p.1.2 ∈ A).card =
      A.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 A]
  refine Finset.card_bij (fun p _ ↦ ({p.1.1, p.1.2} : Finset (Fin N))) ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_powersetCard.mpr
      ⟨by simp [Finset.insert_subset_iff, hp'.1, hp'.2], Finset.card_pair p.2.ne⟩
  · intro p₁ _ p₂ _ h
    have h1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin N)) := h ▸ Finset.mem_insert_self _ _
    have h2 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin N)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
    have hp₁ : p₁.1.1.1 < p₁.1.2.1 := p₁.2; have hp₂ : p₂.1.1.1 < p₂.1.2.1 := p₂.2
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro s hs
    obtain ⟨hsA, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs2
    have hx : x ∈ A := hsA (Finset.mem_insert_self x {y})
    have hy : y ∈ A := hsA (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨⟨(x, y), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩, rfl⟩
    · exact ⟨⟨(y, x), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hx⟩,
        Finset.pair_comm y x⟩

/-- The number of ordered pairs of distinct tokens in `Fin N` equals `N.choose 2`. -/
theorem card_orderedPair (N : ℕ) : Fintype.card (OrderedPair N) = N.choose 2 := by
  simpa [Finset.card_univ] using card_orderedPair_filter_mem_and_mem N Finset.univ

/-- `N.choose 2` is nonzero whenever `2 ≤ N`. -/
theorem neZero_choose_two {N : ℕ} (hN : 2 ≤ N) : NeZero (N.choose 2) :=
  ⟨by rw [Nat.choose_two_right]; have := Nat.mul_le_mul hN (by omega : 1 ≤ N - 1); omega⟩

private lemma choose_two_cast_real {N : ℕ} :
    ((N.choose 2 : ℕ) : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) / 2 := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ N * (N - 1) := by
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
    · rw [show 2 * k + 1 - 1 = 2 * k by omega]; exact dvd_mul_of_dvd_right ⟨k, by ring⟩ _
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by exact_mod_cast Nat.div_mul_cancel hdvd)

/-- Uniform two-token probability mass function supported on `{p.1.1, p.1.2}` in `Fin N`. -/
@[nolint defsWithUnderscore]
noncomputable def pairTokenPMF {N : ℕ} (p : OrderedPair N) : PMF (Fin N) :=
  PMF.ofFintype (fun x : Fin N ↦ if x = p.1.1 ∨ x = p.1.2 then (2 : ℝ≥0∞)⁻¹ else 0) <| by
    classical
    have hsplit : (∑ x : Fin N, if x = p.1.1 ∨ x = p.1.2 then (2 : ℝ≥0∞)⁻¹ else 0) =
        (∑ x : Fin N, if x = p.1.1 then (2 : ℝ≥0∞)⁻¹ else 0) +
          ∑ x : Fin N, if x = p.1.2 then (2 : ℝ≥0∞)⁻¹ else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : x = p.1.1
      · subst h1; simp [p.2.ne]
      · by_cases h2 : x = p.1.2
        · subst h2; simp [p.2.ne.symm]
        · simp [h1, h2]
    rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [← two_mul, ENNReal.mul_inv_cancel]

@[simp]
theorem pairTokenPMF_apply {N : ℕ} (p : OrderedPair N) (x : Fin N) :
    pairTokenPMF p x = if x = p.1.1 ∨ x = p.1.2 then (2 : ℝ≥0∞)⁻¹ else 0 := by rfl

theorem pairTokenPMF_fst {N : ℕ} (p : OrderedPair N) :
    pairTokenPMF p p.1.1 = (2 : ℝ≥0∞)⁻¹ := by simp

theorem pairTokenPMF_snd {N : ℕ} (p : OrderedPair N) :
    pairTokenPMF p p.1.2 = (2 : ℝ≥0∞)⁻¹ := by simp

theorem pairTokenPMF_of_ne {N : ℕ} (p : OrderedPair N) {x : Fin N}
    (hx1 : x ≠ p.1.1) (hx2 : x ≠ p.1.2) : pairTokenPMF p x = 0 := by simp [hx1, hx2]

/-- Measurability of `pairTokenPMF : OrderedPair N → PMF (Fin N)`. -/
theorem isMeasurableTokenDist_pairTokenPMF (N : ℕ) :
    IsMeasurableTokenDist (pairTokenPMF (N := N)) := by
  rw [isMeasurableTokenDist_def]; exact fun _ ↦ Measurable.of_discrete

/-- Uniform probability measure over the class of unordered pairs of distinct tokens in `Fin N`
(defaulting to `0` when `N < 2`, where no distinct pairs exist). -/
@[nolint defsWithUnderscore]
noncomputable def uniformPairMeasure (N : ℕ) : Measure (OrderedPair N) :=
  if h : 2 ≤ N then
    @PMF.toMeasure (OrderedPair N) ⊤
      (@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair h))
  else 0

lemma uniformPairMeasure_def (N : ℕ) :
    uniformPairMeasure N =
      if h : 2 ≤ N then
        @PMF.toMeasure (OrderedPair N) ⊤
          (@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair h))
      else 0 := by rfl

theorem uniformPairMeasure_eq_toMeasure {N : ℕ} (hN : 2 ≤ N) :
    uniformPairMeasure N =
      @PMF.toMeasure (OrderedPair N) ⊤
        (@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair hN)) := by
  rw [uniformPairMeasure_def]; split_ifs; rfl

instance instIsProbabilityMeasureUniformPairMeasure (N : ℕ) [Nat.AtLeastTwo N] :
    IsProbabilityMeasure (uniformPairMeasure N) := by
  rw [uniformPairMeasure_eq_toMeasure Nat.AtLeastTwo.prop]; infer_instance

/-- `uniformPairMeasure N` is a probability measure whenever `2 ≤ N`. -/
theorem isProbabilityMeasure_uniformPairMeasure {N : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (uniformPairMeasure N) := by
  have : Nat.AtLeastTwo N := ⟨hN⟩; infer_instance

theorem uniformPairMeasure_real_finset {N : ℕ} (hN : 2 ≤ N) (S : Finset (OrderedPair N)) :
    (uniformPairMeasure N).real (S : Set (OrderedPair N)) = (S.card : ℝ) / (N.choose 2 : ℝ) := by
  rw [uniformPairMeasure_eq_toMeasure hN, Measure.real, PMF.toMeasure_apply_finset]
  simp [PMF.uniformFintype_apply, card_orderedPair, nsmul_eq_mul, div_eq_mul_inv]

private lemma pair_other_mem_injective {N : ℕ} {x : Fin N} {p₁ p₂ : OrderedPair N}
    (h1 : p₁.1.1 = x ∨ p₁.1.2 = x) (h2 : p₂.1.1 = x ∨ p₂.1.2 = x)
    (heq : (if p₁.1.1 = x then p₁.1.2 else p₁.1.1) =
      if p₂.1.1 = x then p₂.1.2 else p₂.1.1) : p₁ = p₂ := by
  have hp₁ : p₁.1.1.1 < p₁.1.2.1 := p₁.2; have hp₂ : p₂.1.1.1 < p₂.1.2.1 := p₂.2
  by_cases ha : p₁.1.1 = x <;> by_cases hb : p₂.1.1 = x <;>
    · simp [ha, hb] at heq; simp only [Fin.ext_iff] at h1 h2 heq ha hb
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Average probability assigned to token `x : Fin N` by the uniform mixture of `pairTokenPMF` is
`(N : ℝ)⁻¹`. -/
theorem avg_pairTokenPMF_apply {N : ℕ} (hN : 2 ≤ N) (x : Fin N) :
    (N.choose 2 : ℝ)⁻¹ * ∑ p : OrderedPair N, (pairTokenPMF p x).toReal = (N : ℝ)⁻¹ := by
  classical
  have hcard_eq : (Finset.univ.filter fun p : OrderedPair N ↦ p.1.1 = x ∨ p.1.2 = x).card =
      (Finset.univ.erase x : Finset (Fin N)).card := by
    refine Finset.card_bij (fun p _ ↦ if p.1.1 = x then p.1.2 else p.1.1) ?_ ?_ ?_
    · intro p _; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      split_ifs with h1 <;> [exact (h1 ▸ p.2).ne'; exact h1]
    · exact fun _ hp₁ _ hp₂ heq ↦
        pair_other_mem_injective (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 heq
    · intro y hy
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hy).1 with hlt | hgt
      · exact ⟨⟨(y, x), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,
          by simp [hlt.ne]⟩
      · exact ⟨⟨(x, y), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by simp⟩
  have hpt : ∀ p : OrderedPair N, (pairTokenPMF p x).toReal =
      if p.1.1 = x ∨ p.1.2 = x then (2 : ℝ)⁻¹ else 0 := fun p ↦ by
    rw [pairTokenPMF_apply]
    by_cases h : x = p.1.1 ∨ x = p.1.2 <;> [have h' := h.imp Eq.symm Eq.symm;
      have h' : ¬(p.1.1 = x ∨ p.1.2 = x) := fun hp ↦ h (hp.imp Eq.symm Eq.symm)] <;> simp [h, h']
  have hsum : ∑ p : OrderedPair N, (pairTokenPMF p x).toReal = ((N - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ := by
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_eq,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N - 1 ≠ 0)
  rw [hsum, choose_two_cast_real]; field_simp [hN0, hNm1]

/-- The uniform mixture of `pairTokenPMF` over `OrderedPair N` equals
`PMF.uniformFintype (Fin N)`. -/
theorem bind_uniformFintype_pairTokenPMF {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair hN)).bind pairTokenPMF =
      PMF.uniformFintype (Fin N) := by
  ext x
  rw [PMF.bind_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin]
  simp_rw [PMF.uniformFintype_apply, card_orderedPair]
  have hch_ne : (N.choose 2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (neZero_choose_two hN).ne
  have hN_ne : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hfin : ∀ p : OrderedPair N, (N.choose 2 : ℝ≥0∞)⁻¹ * pairTokenPMF p x ≠ ⊤ := fun p ↦
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hch_ne) (PMF.apply_ne_top _ _)
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun p _ ↦ hfin p),
    ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hN_ne)]
  congr 1; rw [ENNReal.toReal_sum fun p _ ↦ hfin p]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
  exact avg_pairTokenPMF_apply hN x

/-- The Shannon entropy (in nats) of the uniform mixture over `P_2(X)` equals `Real.log N`. -/
theorem shannonEntropyReal_avg_pairTokenPMF {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    shannonEntropyReal
        ((@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair hN)).bind
          pairTokenPMF).toMeasure = Real.log N := by
  rw [bind_uniformFintype_pairTokenPMF hN, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin N))).mpr rfl,
    Fintype.card_fin]

private lemma map_validChannelRule_uniformPairMeasure {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {W : Type*} [MeasurableSpace W] {P_W : Measure W} {x_rule : W → PMF (Fin N) → Fin N}
    (hvalid : IsValidChannelRule P_W pairTokenPMF x_rule) :
    (P_W.prod (uniformPairMeasure N)).map (fun q : W × OrderedPair N ↦
        x_rule q.1 (pairTokenPMF q.2)) = (PMF.uniformFintype (Fin N)).toMeasure := by
  have _ : Nonempty (OrderedPair N) := nonempty_orderedPair hN
  rw [isValidChannelRule_def] at hvalid; obtain ⟨hPW, hjoint, hmarg⟩ := hvalid
  have : IsProbabilityMeasure P_W := hPW
  have : IsProbabilityMeasure (uniformPairMeasure N) := isProbabilityMeasure_uniformPairMeasure hN
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply hjoint (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    PMF.uniformFintype_apply, Fintype.card_fin,
    Measure.prod_apply_symm ((measurableSet_singleton x).preimage hjoint), lintegral_fintype,
    ← show ((@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair hN)).bind
        pairTokenPMF) x = (N : ℝ≥0∞)⁻¹ by
      rw [bind_uniformFintype_pairTokenPMF hN, PMF.uniformFintype_apply, Fintype.card_fin],
    PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (fun w : W ↦ (w, p)) ⁻¹'
      ((fun q : W × OrderedPair N ↦ x_rule q.1 (pairTokenPMF q.2)) ⁻¹' {x}) =
      {w : W | x_rule w (pairTokenPMF p) = x} from rfl,
    (hmarg (pairTokenPMF p) x).2, uniformPairMeasure_eq_toMeasure hN,
    PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p),
    PMF.uniformFintype_apply, card_orderedPair, mul_comm]

end PairDistributions

section RowEntropyBound

/-- Repaired minimum conditional entropy `H(X | W)` (in bits/token) for uniform token pairs on
`Fin N`. -/
@[nolint defsWithUnderscore]
noncomputable def pairTargetEntropy (N : ℕ) : ℝ :=
  - ∑ t ∈ Finset.Ico 1 N, ((t : ℝ) / (N.choose 2 : ℝ)) * Real.logb 2 ((t : ℝ) / (N.choose 2 : ℝ))

lemma pairTargetEntropy_def (N : ℕ) :
    pairTargetEntropy N =
      - ∑ t ∈ Finset.Ico 1 N,
        ((t : ℝ) / (N.choose 2 : ℝ)) * Real.logb 2 ((t : ℝ) / (N.choose 2 : ℝ)) := by rfl

/-- Closed-form capacity expression (in bits/token) for uniform token pairs on `Fin N`. -/
@[nolint defsWithUnderscore]
noncomputable def pairCapacityFormula (N : ℕ) : ℝ := Real.logb 2 N - pairTargetEntropy N

lemma pairCapacityFormula_def (N : ℕ) :
    pairCapacityFormula N = Real.logb 2 N - pairTargetEntropy N := by rfl

theorem pairCapacityFormula_eq_add (N : ℕ) :
    pairCapacityFormula N =
      Real.logb 2 N +
        ∑ t ∈ Finset.Ico 1 N,
          ((t : ℝ) / (N.choose 2 : ℝ)) * Real.logb 2 ((t : ℝ) / (N.choose 2 : ℝ)) := by
  rw [pairCapacityFormula_def, pairTargetEntropy_def, sub_neg_eq_add]

theorem pairTargetEntropy_nonneg (N : ℕ) : 0 ≤ pairTargetEntropy N := by
  rw [pairTargetEntropy_def, neg_nonneg]; refine Finset.sum_nonpos fun t ht ↦ ?_
  rcases Finset.mem_Ico.mp ht with ⟨ht1, htN⟩
  have hN2 : 2 ≤ N := by omega
  have hch_pos : (0 : ℝ) < (N.choose 2 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (neZero_choose_two hN2).ne
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hratio_le : (t : ℝ) / (N.choose 2 : ℝ) ≤ 1 := by
    rw [div_le_one hch_pos]
    have hch_ge : ((N - 1 : ℕ) : ℝ) ≤ (N.choose 2 : ℝ) := by
      rw [choose_two_cast_real]; nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast hN2]
    exact (by exact_mod_cast (by omega : t ≤ N - 1) : (t : ℝ) ≤ ((N - 1 : ℕ) : ℝ)).trans hch_ge
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht_pos.le hch_pos.le)
    (Real.logb_nonpos (by norm_num) (div_nonneg ht_pos.le hch_pos.le) hratio_le)

private lemma val_fin_rev_eq {N : ℕ} (i : Fin N) : (Fin.revPerm i).1 = N - 1 - i.1 := by
  simp [Fin.revPerm, Fin.val_rev]; omega

private lemma sum_fin_rev_val (N : ℕ) : ∑ i : Fin N, (N - 1 - i.1) = N.choose 2 := by
  have hrev : ∑ i : Fin N, (N - 1 - i.1) = ∑ i : Fin N, (Fin.revPerm i).1 :=
    Finset.sum_congr rfl fun i _ ↦ (val_fin_rev_eq i).symm
  rw [hrev, Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N)) (fun i : Fin N ↦ i.1),
    Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ t), Finset.sum_range_id, Nat.choose_two_right]

private lemma sum_filter_rev_val (N k : ℕ) (hk : k ≤ N) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), (N - 1 - i.1) =
      N.choose 2 - (N - k).choose 2 := by
  have hcomp : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < k), (N - 1 - i.1) =
      (N - k).choose 2 := by
    rw [Nat.choose_two_right, ← Finset.sum_range_id]
    refine Finset.sum_bij (fun i _ ↦ N - 1 - i.1)
      (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun t ht ↦ ⟨⟨N - 1 - t, by have := Finset.mem_range.mp ht; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only; have := Finset.mem_range.mp ht; omega⟩,
        by dsimp only; have := Finset.mem_range.mp ht; omega⟩) (fun _ _ ↦ rfl)
  have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin N ↦ i.1 < k) (fun i : Fin N ↦ N - 1 - i.1)
  rw [sum_fin_rev_val, hcomp] at htot; omega

/-- Row-count majorization bound: for every selector `f` choosing `p.1.1` or `p.1.2` on each pair
`p : OrderedPair N`, its normalized token frequencies are majorized by
`((N - 1 - i) / C(N, 2))_{i=0}^{N-1}`. -/
theorem majorizedBy_rowCounts {N : ℕ} (_hN : 2 ≤ N) (f : OrderedPair N → Fin N)
    (hf : ∀ p : OrderedPair N, f p = p.1.1 ∨ f p = p.1.2) :
    TauCeti.MajorizedBy
      (fun i : Fin N ↦ ((Finset.univ.filter fun p : OrderedPair N ↦ f p = i).card : ℝ) /
        (N.choose 2 : ℝ))
      (fun i : Fin N ↦ ((N - 1 - i.1 : ℕ) : ℝ) / (N.choose 2 : ℝ)) := by
  let c : Fin N → ℕ := fun i ↦ (Finset.univ.filter fun p : OrderedPair N ↦ f p = i).card
  let v : Fin N → ℝ := fun i ↦ (c i : ℝ)
  let vStar : Fin N → ℝ := fun i ↦ ((N - 1 - i.1 : ℕ) : ℝ)
  have hvStar_anti : Antitone vStar := fun i j hij ↦ by
    dsimp only [vStar]; exact_mod_cast (by omega : N - 1 - j.1 ≤ N - 1 - i.1)
  have hsum_c : ∑ i : Fin N, c i = N.choose 2 := by
    simpa [c, Finset.card_univ, card_orderedPair] using (Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := (Finset.univ : Finset (Fin N)))
      (fun p _ ↦ Finset.mem_univ (f p))).symm
  have hsum_eq : ∑ i : Fin N, v i = ∑ i : Fin N, vStar i := by
    calc ∑ i : Fin N, v i = (N.choose 2 : ℝ) := by simp only [v]; exact_mod_cast hsum_c
      _ = ∑ i : Fin N, vStar i := by simp only [vStar]; exact_mod_cast (sum_fin_rev_val N).symm
  have hweak : TauCeti.WeaklySubmajorizedBy v vStar := by
    rw [TauCeti.weaklySubmajorizedBy_iff]; intro k
    rw [TauCeti.decSort_eq_self_of_antitone hvStar_anti]
    let m : ℕ := min k N
    have hmN : m ≤ N := min_le_right k N
    have hpre_eq : ∀ g : Fin N → ℝ, TauCeti.prefixSum k g = TauCeti.prefixSum m g := fun g ↦ by
      simp only [TauCeti.prefixSum_def]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have hiN := i.2; omega
    rw [hpre_eq, hpre_eq]
    let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < m
    let S : Finset (Fin N) := A.map (Tuple.sortDesc v).toEmbedding
    have hS_sum : TauCeti.prefixSum m (TauCeti.decSort v) = ∑ i ∈ S, v i := by
      rw [TauCeti.prefixSum_def, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
    have hS_card : S.card = m := by
      rw [Finset.card_map, show A = Finset.univ.map (Fin.castLEEmb hmN) by
        ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
        Finset.card_map, Finset.card_fin]
    have hcount_le : ∑ i ∈ S, c i ≤ N.choose 2 - (N - m).choose 2 := by
      have hfib : ∑ i ∈ S, c i = (Finset.univ.filter fun p : OrderedPair N ↦ f p ∈ S).card := by
        simp_rw [c, Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : f p ∈ S <;> simp [hp]
      have hsub : (Finset.univ.filter fun p : OrderedPair N ↦ f p ∈ S) ⊆
          (Finset.univ.filter fun p : OrderedPair N ↦ p.1.1 ∈ S ∨ p.1.2 ∈ S) := fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases hf p with h1 | h2 <;> [exact Or.inl (h1 ▸ (Finset.mem_filter.mp hp).2);
            exact Or.inr (h2 ▸ (Finset.mem_filter.mp hp).2)]⟩
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (OrderedPair N)))
        (p := fun p : OrderedPair N ↦ p.1.1 ∈ S ∨ p.1.2 ∈ S)
      have hnot : (Finset.univ.filter fun p : OrderedPair N ↦
          ¬ (p.1.1 ∈ S ∨ p.1.2 ∈ S)).card = (N - m).choose 2 := by
        rw [show Finset.univ.filter (fun p : OrderedPair N ↦ ¬ (p.1.1 ∈ S ∨ p.1.2 ∈ S)) =
            Finset.univ.filter (fun p : OrderedPair N ↦ p.1.1 ∈ Sᶜ ∧ p.1.2 ∈ Sᶜ) by
            ext p; simp [Finset.mem_compl, not_or],
          card_orderedPair_filter_mem_and_mem N Sᶜ, Finset.card_compl, Fintype.card_fin, hS_card]
      rw [Finset.card_univ, card_orderedPair] at hpart
      rw [hfib]; exact (Finset.card_le_card hsub).trans (by omega)
    rw [hS_sum, show TauCeti.prefixSum m vStar = ((N.choose 2 - (N - m).choose 2 : ℕ) : ℝ) by
      rw [TauCeti.prefixSum_def]; simp only [vStar]; exact_mod_cast sum_filter_rev_val N m hmN]
    simp only [v]; exact_mod_cast hcount_le
  convert (TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨hweak, hsum_eq⟩).smul
    (N.choose 2 : ℝ)⁻¹ using 1 <;> ext i <;> simp [v, vStar, c, div_eq_mul_inv, mul_comm]

private lemma sum_negMulLog_ideal_eq_pairTargetEntropy (N : ℕ) (hN : 2 ≤ N) :
    (∑ i : Fin N, Real.negMulLog (((N - 1 - i.1 : ℕ) : ℝ) / (N.choose 2 : ℝ))) / Real.log 2 =
      pairTargetEntropy N := by
  have hsum_rev : ∑ i : Fin N, Real.negMulLog (((N - 1 - i.1 : ℕ) : ℝ) / (N.choose 2 : ℝ)) =
      ∑ i : Fin N, Real.negMulLog ((i.1 : ℝ) / (N.choose 2 : ℝ)) := by
    simp_rw [fun i : Fin N ↦ (by exact_mod_cast (val_fin_rev_eq i).symm :
      ((N - 1 - i.1 : ℕ) : ℝ) = ((Fin.revPerm i).1 : ℝ))]
    exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))
      (fun i : Fin N ↦ Real.negMulLog ((i.1 : ℝ) / (N.choose 2 : ℝ)))
  have hsplit : ∑ t ∈ Finset.range N, Real.negMulLog ((t : ℝ) / (N.choose 2 : ℝ)) =
      ∑ t ∈ Finset.Ico 1 N, Real.negMulLog ((t : ℝ) / (N.choose 2 : ℝ)) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 0 < N)]
    simp
  rw [hsum_rev, Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ Real.negMulLog ((t : ℝ) /
      (N.choose 2 : ℝ))), hsplit, pairTargetEntropy_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Real.negMulLog_def, Real.logb]; dsimp only; ring

/-- Every selector choosing `p.1.1` or `p.1.2` for each pair `p : OrderedPair N` induces row
frequencies whose Shannon entropy (in bits) is at least `pairTargetEntropy N`. -/
theorem rowEntropy_ge_pairTargetEntropy {N : ℕ} (hN : 2 ≤ N) (f : OrderedPair N → Fin N)
    (hf : ∀ p : OrderedPair N, f p = p.1.1 ∨ f p = p.1.2) :
    pairTargetEntropy N ≤
      (∑ x : Fin N,
        Real.negMulLog
          (((Finset.univ.filter fun p : OrderedPair N ↦ f p = x).card : ℝ) /
            (N.choose 2 : ℝ))) / Real.log 2 := by
  have hschur := Real.concaveOn_negMulLog.isSchurConcaveOn_sum (n := N)
  rw [TauCeti.isSchurConcaveOn_iff] at hschur
  have hmem1 : (fun i : Fin N ↦ ((Finset.univ.filter fun p : OrderedPair N ↦ f p = i).card : ℝ) /
      (N.choose 2 : ℝ)) ∈ {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ici (0 : ℝ)} :=
    fun _ ↦ by simp only [Set.mem_Ici]; positivity
  have hmem2 : (fun i : Fin N ↦ ((N - 1 - i.1 : ℕ) : ℝ) / (N.choose 2 : ℝ)) ∈
      {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ici (0 : ℝ)} :=
    fun _ ↦ by simp only [Set.mem_Ici]; positivity
  rw [← sum_negMulLog_ideal_eq_pairTargetEntropy N hN]
  exact div_le_div_of_nonneg_right (hschur hmem1 hmem2 (majorizedBy_rowCounts hN f hf))
    (Real.log_pos (by norm_num)).le

end RowEntropyBound

section CapacityBoundsAndAttainment

/-- Converse bound for uniform token pairs: every valid single-letter channel rule achieves mutual
information at most `pairCapacityFormula N`. -/
theorem singleLetterMI_le_pairCapacityFormula {N : ℕ} (hN : 2 ≤ N)
    {W : Type*} [MeasurableSpace W] {P_W : Measure W} {x_rule : W → PMF (Fin N) → Fin N}
    (hvalid : IsValidChannelRule P_W pairTokenPMF x_rule) :
    singleLetterMI P_W (uniformPairMeasure N) pairTokenPMF x_rule ≤ pairCapacityFormula N := by
  have : NeZero N := ⟨by omega⟩
  have hvalid' := hvalid; rw [isValidChannelRule_def] at hvalid'
  obtain ⟨hPW, hjoint, hmarg⟩ := hvalid'
  have : IsProbabilityMeasure P_W := hPW
  have : IsProbabilityMeasure (uniformPairMeasure N) := isProbabilityMeasure_uniformPairMeasure hN
  have hmi := singleLetterMI_eq_shannonEntropy_sub_integral (P_Q := uniformPairMeasure N) hvalid
  have hmarg_ent : shannonEntropyReal ((P_W.prod (uniformPairMeasure N)).map
      (fun p : W × OrderedPair N ↦ x_rule p.1 (pairTokenPMF p.2))) = Real.log N := by
    rw [map_validChannelRule_uniformPairMeasure hN hvalid, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin N))).mpr rfl,
      Fintype.card_fin]
  have hae_pair : ∀ p : OrderedPair N, ∀ᵐ w ∂P_W,
      x_rule w (pairTokenPMF p) = p.1.1 ∨ x_rule w (pairTokenPMF p) = p.1.2 := fun p ↦ by
    have hdisj : Disjoint {w | x_rule w (pairTokenPMF p) = p.1.1}
        {w | x_rule w (pairTokenPMF p) = p.1.2} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ p.2.ne (h1.symm.trans h2)
    have hunion : P_W ({w | x_rule w (pairTokenPMF p) = p.1.1} ∪
        {w | x_rule w (pairTokenPMF p) = p.1.2}) = 1 := by
      rw [measure_union hdisj (hmarg (pairTokenPMF p) p.1.2).1, (hmarg _ p.1.1).2,
        (hmarg _ p.1.2).2, pairTokenPMF_fst, pairTokenPMF_snd, ← two_mul, ENNReal.mul_inv_cancel]
      all_goals norm_num
    rw [ae_iff, show {w : W | ¬ (x_rule w (pairTokenPMF p) = p.1.1 ∨
          x_rule w (pairTokenPMF p) = p.1.2)} =
        ({w | x_rule w (pairTokenPMF p) = p.1.1} ∪ {w | x_rule w (pairTokenPMF p) = p.1.2})ᶜ by
        ext w; simp,
      measure_compl ((hmarg _ p.1.1).1.union (hmarg _ p.1.2).1) (measure_ne_top P_W _),
      hunion, measure_univ, tsub_self]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt_bound : ∀ᵐ w ∂P_W, pairTargetEntropy N * Real.log 2 ≤
      ∑ a : Fin N, Real.negMulLog
        ((uniformPairMeasure N).real {p | x_rule w (pairTokenPMF p) = a}) := by
    filter_upwards [ae_all_iff.mpr hae_pair] with w hw
    have hrow := rowEntropy_ge_pairTargetEntropy hN (fun p ↦ x_rule w (pairTokenPMF p)) hw
    simp_rw [show ∀ a : Fin N,
        (uniformPairMeasure N).real {p : OrderedPair N | x_rule w (pairTokenPMF p) = a} =
          ((Finset.univ.filter fun p : OrderedPair N ↦ x_rule w (pairTokenPMF p) = a).card : ℝ) /
            (N.choose 2 : ℝ) from fun a ↦ by
      rw [← uniformPairMeasure_real_finset hN]; congr 1; ext p; simp]
    exact (le_div_iff₀ hlog2).mp hrow
  have hmeas_k : ∀ a : Fin N, Measurable fun w ↦
      (uniformPairMeasure N).real {p | x_rule w (pairTokenPMF p) = a} := fun a ↦
    ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left ((measurableSet_singleton a).preimage hjoint))
  have hint_rhs : Integrable (fun w ↦ ∑ a : Fin N,
      Real.negMulLog ((uniformPairMeasure N).real {p | x_rule w (pairTokenPMF p) = a})) P_W := by
    refine integrable_finsetSum _ fun a _ ↦ Integrable.of_bound
      (Real.continuous_negMulLog.measurable.comp (hmeas_k a)).aestronglyMeasurable
      1 (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one),
      Real.negMulLog_def]
    linarith [Real.self_sub_one_le_mul_log (measureReal_nonneg (μ := uniformPairMeasure N)
      (s := {p | x_rule w (pairTokenPMF p) = a})),
      measureReal_nonneg (μ := uniformPairMeasure N) (s := {p | x_rule w (pairTokenPMF p) = a})]
  have hint_mono := integral_mono_ae (integrable_const _) hint_rhs hpt_bound
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    at hint_mono
  rw [hmi, hmarg_ent, pairCapacityFormula_def, Real.logb]
  refine (div_le_div_of_nonneg_right (sub_le_sub_left hint_mono _) hlog2.le).trans_eq ?_
  field_simp [hlog2.ne']

private noncomputable def pairPerm (N : ℕ) : Equiv.Perm (Fin N) :=
  (Fintype.equivFin (Fin N)).trans (finCongr (Fintype.card_fin N))

private noncomputable def pairChooseBy {N : ℕ} (g : Fin N → ℕ) (p : OrderedPair N) : Fin N :=
  if g p.1.1 < g p.1.2 then p.1.1 else p.1.2

private noncomputable def pairMinToken {N : ℕ} (p : OrderedPair N) : Fin N :=
  pairChooseBy (fun y ↦ (pairPerm N y).1) p

private noncomputable def pairMaxToken {N : ℕ} (p : OrderedPair N) : Fin N :=
  pairChooseBy (fun y ↦ N - 1 - (pairPerm N y).1) p

private lemma pmfPrefixSum_pairTokenPMF {N : ℕ} (p : OrderedPair N) (k : ℕ) :
    let a := min (pairPerm N p.1.1).1 (pairPerm N p.1.2).1
    let b := max (pairPerm N p.1.1).1 (pairPerm N p.1.2).1
    pmfPrefixSum (pairTokenPMF p) k =
      (if a < k then (2 : ℝ)⁻¹ else 0) + (if b < k then (2 : ℝ)⁻¹ else 0) := by
  classical
  intro a b; rw [pmfPrefixSum_def]
  let e := Fintype.equivFin (Fin N)
  let i₁ : Fin (Fintype.card (Fin N)) := e p.1.1
  let i₂ : Fin (Fintype.card (Fin N)) := e p.1.2
  have hne : i₁ ≠ i₂ := fun h ↦ p.2.ne (e.injective h)
  have he1 : e.symm i₁ = p.1.1 := e.symm_apply_apply _
  have he2 : e.symm i₂ = p.1.2 := e.symm_apply_apply _
  have hsum : ∑ j : Fin (Fintype.card (Fin N)),
      (if j.1 < k then (pairTokenPMF p (e.symm j)).toReal else 0) =
      ∑ j : Fin (Fintype.card (Fin N)),
        ((if j = i₁ then (if i₁.1 < k then (2 : ℝ)⁻¹ else 0) else 0) +
          (if j = i₂ then (if i₂.1 < k then (2 : ℝ)⁻¹ else 0) else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj1 : j = i₁
    · subst hj1; by_cases hk : i₁.1 < k <;> simp [hne, hk, he1]
    · by_cases hj2 : j = i₂
      · subst hj2; by_cases hk : i₂.1 < k <;> simp [hj1, hk, he2]
      · simp [hj1, hj2, pairTokenPMF_of_ne p
          (fun h ↦ hj1 (e.symm_apply_eq.mp h)) (fun h ↦ hj2 (e.symm_apply_eq.mp h))]
  change (∑ j : Fin (Fintype.card (Fin N)),
    if j.1 < k then (pairTokenPMF p (e.symm j)).toReal else 0) = _
  rw [hsum]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases le_total i₁.1 i₂.1 with h12 | h21
  · rw [show a = i₁.1 from min_eq_left h12, show b = i₂.1 from max_eq_right h12]
  · rw [show a = i₂.1 from min_eq_right h21, show b = i₁.1 from max_eq_left h21, add_comm]

private lemma samplePMF_pairTokenPMF_lt_half {N : ℕ} [NeZero N] (p : OrderedPair N)
    {u : unitInterval} (hu : (u : ℝ) < 1 / 2) :
    samplePMF (pairTokenPMF p) u = pairMinToken p := by
  have hne : (pairPerm N p.1.1).1 ≠ (pairPerm N p.1.2).1 :=
    fun h ↦ p.2.ne ((pairPerm N).injective (Fin.ext h))
  have hlt : min (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 <
      max (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 := by omega
  have he_min : (Fintype.equivFin (Fin N) (pairMinToken p)).1 =
      min (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 := by
    change (pairPerm N (pairMinToken p)).1 = _
    dsimp [pairMinToken, pairChooseBy]; split_ifs with h
    · exact (min_eq_left h.le).symm
    · exact (min_eq_right (not_lt.mp h)).symm
  refine samplePMF_eq_of_mem_Ico (pairTokenPMF p) u (pairMinToken p) ?_ ?_
  · rw [he_min, pmfPrefixSum_pairTokenPMF]; simp [not_lt.mpr hlt.le, u.2.1]
  · rw [he_min, pmfPrefixSum_pairTokenPMF]
    have h2 : ¬ max (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 <
        min (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 + 1 := by omega
    simp only [Nat.lt_succ_self, ↓reduceIte, h2, add_zero]; linarith

private lemma samplePMF_pairTokenPMF_ge_half {N : ℕ} [NeZero N] (p : OrderedPair N)
    {u : unitInterval} (hu0 : 1 / 2 ≤ (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    samplePMF (pairTokenPMF p) u = pairMaxToken p := by
  have hne : (pairPerm N p.1.1).1 ≠ (pairPerm N p.1.2).1 :=
    fun h ↦ p.2.ne ((pairPerm N).injective (Fin.ext h))
  have hlt : min (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 <
      max (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 := by omega
  have he_max : (Fintype.equivFin (Fin N) (pairMaxToken p)).1 =
      max (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 := by
    change (pairPerm N (pairMaxToken p)).1 = _
    dsimp [pairMaxToken, pairChooseBy]; split_ifs with h <;>
    · have := (pairPerm N p.1.1).2; have := (pairPerm N p.1.2).2
      first | exact (max_eq_left (by omega)).symm | exact (max_eq_right (by omega)).symm
  refine samplePMF_eq_of_mem_Ico (pairTokenPMF p) u (pairMaxToken p) ?_ ?_
  · rw [he_max, pmfPrefixSum_pairTokenPMF]; simp [hlt]; linarith
  · rw [he_max, pmfPrefixSum_pairTokenPMF]
    have h1 : min (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 <
        max (pairPerm N p.1.1).1 (pairPerm N p.1.2).1 + 1 := by omega
    simp only [h1, ↓reduceIte, Nat.lt_succ_self]; linarith

private lemma card_filter_pairChooseBy {N : ℕ} (g : Fin N → ℕ) (hg : Function.Injective g)
    (x : Fin N) :
    (Finset.univ.filter fun p : OrderedPair N ↦ pairChooseBy g p = x).card =
      (Finset.univ.filter fun y : Fin N ↦ g x < g y).card := by
  classical
  have hmem : ∀ p, pairChooseBy g p = x → p.1.1 = x ∨ p.1.2 = x := fun p hp ↦ by
    dsimp only [pairChooseBy] at hp; split_ifs at hp <;> [exact Or.inl hp; exact Or.inr hp]
  refine Finset.card_bij (fun p _ ↦ if p.1.1 = x then p.1.2 else p.1.1) ?_ ?_ ?_
  · intro p hp; have hc : pairChooseBy g p = x := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pairChooseBy] at hc; split_ifs at hc with hlt
    · subst hc; simp [hlt]
    · subst hc; simp [p.2.ne, lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ p.2.ne (hg h.symm)]
  · exact fun _ hp₁ _ hp₂ heq ↦ pair_other_mem_injective
      (hmem _ (Finset.mem_filter.mp hp₁).2) (hmem _ (Finset.mem_filter.mp hp₂).2) heq
  · intro y hy; have hygt : g x < g y := (Finset.mem_filter.mp hy).2
    have hxy : x ≠ y := fun h ↦ by rw [h] at hygt; exact lt_irrefl _ hygt
    rcases lt_or_gt_of_ne hxy.symm with hlt | hgt
    · refine ⟨⟨(y, x), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hlt.ne]⟩
      dsimp only [pairChooseBy]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hygt.le)
    · refine ⟨⟨(x, y), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      dsimp only [pairChooseBy]; exact ite_eq_left_iff.mpr fun h ↦ absurd hygt h

private lemma card_filter_fin_lt (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter fun k : Fin N ↦ k.1 < m).card = m := by
  rw [show Finset.univ.filter (fun k : Fin N ↦ k.1 < m) = Finset.univ.map (Fin.castLEEmb hm) by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩,
    Finset.card_map, Finset.card_fin]

private lemma card_filter_pairPerm {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter fun y : Fin N ↦ P (pairPerm N y)).card =
      (Finset.univ.filter fun k : Fin N ↦ P k).card :=
  Finset.card_bij (fun y _ ↦ pairPerm N y)
    (fun _ hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ (pairPerm N).injective h)
    (fun k hk ↦ ⟨(pairPerm N).symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)

private lemma card_filter_pairMinToken {N : ℕ} (x : Fin N) :
    (Finset.univ.filter fun p : OrderedPair N ↦ pairMinToken p = x).card =
      N - 1 - (pairPerm N x).1 := by
  have hinj : Function.Injective (fun y : Fin N ↦ (pairPerm N y).1) :=
    fun _ _ h ↦ (pairPerm N).injective (Fin.ext h)
  change (Finset.univ.filter fun p : OrderedPair N ↦
      pairChooseBy (fun y ↦ (pairPerm N y).1) p = x).card = _
  rw [card_filter_pairChooseBy _ hinj,
    card_filter_pairPerm (fun k : Fin N ↦ (pairPerm N x).1 < k.1)]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun k : Fin N ↦ k.1 < (pairPerm N x).1 + 1)
  rw [card_filter_fin_lt N _ (pairPerm N x).2, Finset.card_univ, Fintype.card_fin,
    show Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 < (pairPerm N x).1 + 1) =
      Finset.univ.filter (fun k : Fin N ↦ (pairPerm N x).1 < k.1) by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega] at hpart
  omega

private lemma card_filter_pairMaxToken {N : ℕ} (x : Fin N) :
    (Finset.univ.filter fun p : OrderedPair N ↦ pairMaxToken p = x).card = (pairPerm N x).1 := by
  have hinj : Function.Injective (fun y : Fin N ↦ N - 1 - (pairPerm N y).1) := fun a b h ↦ by
    have ha := (pairPerm N a).2; have hb := (pairPerm N b).2
    exact (pairPerm N).injective (Fin.ext (by dsimp only at h; omega))
  change (Finset.univ.filter fun p : OrderedPair N ↦
      pairChooseBy (fun y ↦ N - 1 - (pairPerm N y).1) p = x).card = _
  rw [card_filter_pairChooseBy _ hinj,
    show (Finset.univ.filter fun y : Fin N ↦
        N - 1 - (pairPerm N x).1 < N - 1 - (pairPerm N y).1) =
        Finset.univ.filter fun y : Fin N ↦ (pairPerm N y).1 < (pairPerm N x).1 by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx := (pairPerm N x).2; have hy := (pairPerm N y).2; omega,
    card_filter_pairPerm (fun k : Fin N ↦ k.1 < (pairPerm N x).1),
    card_filter_fin_lt N _ (pairPerm N x).2.le]

/-- Explicit capacity-achieving single-letter channel rule on `ULift.{u} unitInterval` via
inverse-CDF sampling `samplePMF`. -/
theorem exists_validChannelRule_pairCapacityFormula {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type u) (mW : MeasurableSpace W) (P_W : @Measure W mW)
      (x_rule : W → PMF (Fin N) → Fin N),
      @IsValidChannelRule (Fin N) W (OrderedPair N) _ mW _ P_W pairTokenPMF x_rule ∧
        @singleLetterMI (Fin N) W (OrderedPair N) _ mW _ P_W (uniformPairMeasure N)
          pairTokenPMF x_rule = pairCapacityFormula N := by
  have : NeZero N := ⟨by omega⟩
  let m0 : MeasurableSpace unitInterval := inferInstance
  let mW : MeasurableSpace (ULift.{u} unitInterval) := MeasurableSpace.comap ULift.down m0
  let _ : MeasurableSpace (ULift.{u} unitInterval) := mW
  let P_W : Measure (ULift.{u} unitInterval) := (volume : Measure unitInterval).map ULift.up
  have hup_meas : @Measurable unitInterval (ULift.{u} unitInterval) m0 mW ULift.up := by
    rw [measurable_iff_comap_le, show mW = MeasurableSpace.comap ULift.down m0 from rfl,
      MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_id.le
  have hdown_meas : @Measurable (ULift.{u} unitInterval) unitInterval mW m0 ULift.down :=
    comap_measurable ULift.down
  have hPW : IsProbabilityMeasure P_W :=
    (Measure.isProbabilityMeasure_map_iff hup_meas.aemeasurable).mpr inferInstance
  let x_rule : ULift.{u} unitInterval → PMF (Fin N) → Fin N := fun w q ↦ samplePMF q w.down
  have hmap_down : P_W.map ULift.down = (volume : Measure unitInterval) := by
    rw [Measure.map_map hdown_meas hup_meas]; simp [Function.comp_def]
  have hvalid : IsValidChannelRule P_W pairTokenPMF x_rule := by
    rw [isValidChannelRule_def]
    refine ⟨hPW, (measurable_samplePMF_param pairTokenPMF (fun _ ↦ Measurable.of_discrete)).comp
      (measurable_snd.prodMk (hdown_meas.comp measurable_fst)), fun q a ↦
      ⟨(measurableSet_singleton a).preimage ((measurable_samplePMF q).comp hdown_meas), ?_⟩⟩
    rw [show {w : ULift.{u} unitInterval | x_rule w q = a} =
        ULift.down ⁻¹' (samplePMF q ⁻¹' {a}) from rfl,
      ← Measure.map_apply hdown_meas
        ((measurableSet_singleton a).preimage (measurable_samplePMF q)),
      hmap_down, ← Measure.map_apply (measurable_samplePMF q) (measurableSet_singleton a),
      map_samplePMF_volume q, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)]
  refine ⟨ULift.{u} unitInterval, mW, P_W, x_rule, hvalid, ?_⟩
  have : IsProbabilityMeasure (uniformPairMeasure N) := isProbabilityMeasure_uniformPairMeasure hN
  have hmi := singleLetterMI_eq_shannonEntropy_sub_integral (P_Q := uniformPairMeasure N) hvalid
  have hmarg_ent : shannonEntropyReal ((P_W.prod (uniformPairMeasure N)).map
      (fun p : ULift.{u} unitInterval × OrderedPair N ↦ x_rule p.1 (pairTokenPMF p.2))) =
      Real.log N := by
    rw [map_validChannelRule_uniformPairMeasure hN hvalid, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin N))).mpr rfl,
      Fintype.card_fin]
  have hae_lt1 : ∀ᵐ w ∂P_W, (w.down : ℝ) < 1 := by
    rw [ae_iff, show {w : ULift.{u} unitInterval | ¬ (w.down : ℝ) < 1} =
        ULift.down ⁻¹' {(1 : unitInterval)} by
      ext w; simp only [Set.mem_ofPred_eq, not_lt, Set.mem_preimage, Set.mem_singleton_iff,
        Subtype.ext_iff, Set.Icc.coe_one]
      exact ⟨fun h ↦ le_antisymm w.down.2.2 h, fun h ↦ h.ge⟩,
      ← Measure.map_apply hdown_meas (measurableSet_singleton 1), hmap_down, measure_singleton]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt_eq : ∀ᵐ w ∂P_W,
      (∑ a : Fin N, Real.negMulLog
        ((uniformPairMeasure N).real {p | x_rule w (pairTokenPMF p) = a})) =
        pairTargetEntropy N * Real.log 2 := by
    filter_upwards [hae_lt1] with w hw
    simp_rw [show ∀ a : Fin N, (uniformPairMeasure N).real {p | x_rule w (pairTokenPMF p) = a} =
        ((Finset.univ.filter fun p : OrderedPair N ↦ x_rule w (pairTokenPMF p) = a).card : ℝ) /
          (N.choose 2 : ℝ) from fun a ↦ by
      rw [← uniformPairMeasure_real_finset hN]; congr 1; ext p; simp]
    rw [show ∑ a : Fin N, Real.negMulLog (((Finset.univ.filter fun p : OrderedPair N ↦
          x_rule w (pairTokenPMF p) = a).card : ℝ) / (N.choose 2 : ℝ)) =
        ∑ i : Fin N, Real.negMulLog (((N - 1 - i.1 : ℕ) : ℝ) / (N.choose 2 : ℝ)) by
      dsimp only [x_rule]
      rcases lt_or_ge (w.down : ℝ) (1 / 2) with hhalf | hhalf
      · simp_rw [fun p ↦ samplePMF_pairTokenPMF_lt_half p hhalf, card_filter_pairMinToken]
        exact Equiv.sum_comp (pairPerm N : Fin N ≃ Fin N)
          (fun i : Fin N ↦ Real.negMulLog (((N - 1 - i.1 : ℕ) : ℝ) / (N.choose 2 : ℝ)))
      · simp_rw [fun p ↦ samplePMF_pairTokenPMF_ge_half p hhalf hw, card_filter_pairMaxToken]
        rw [Equiv.sum_comp (pairPerm N : Fin N ≃ Fin N)
          (fun i : Fin N ↦ Real.negMulLog ((i.1 : ℝ) / (N.choose 2 : ℝ)))]
        simp_rw [fun i : Fin N ↦ (by exact_mod_cast (val_fin_rev_eq i).symm :
          ((N - 1 - i.1 : ℕ) : ℝ) = ((Fin.revPerm i).1 : ℝ))]
        exact (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N)) _).symm,
      (div_eq_iff hlog2.ne').mp (sum_negMulLog_ideal_eq_pairTargetEntropy N hN)]
  rw [hmi, hmarg_ent, integral_congr_ae hpt_eq, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul, pairCapacityFormula_def, Real.logb]
  field_simp [hlog2.ne']

/-- Exact single-letter watermarking capacity for uniform distributions on `OrderedPair N`. -/
theorem singleLetterCapacity_uniformPairMeasure (N : ℕ) (hN : 2 ≤ N) :
    singleLetterCapacity (uniformPairMeasure N) pairTokenPMF = pairCapacityFormula N := by
  have : IsProbabilityMeasure (uniformPairMeasure N) := isProbabilityMeasure_uniformPairMeasure hN
  rw [singleLetterCapacity_def]
  obtain ⟨W, mW, P_W, x_rule, hvalid, hval⟩ :=
    exists_validChannelRule_pairCapacityFormula.{0} hN
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨pairCapacityFormula N, W, mW, P_W, x_rule, hvalid, hval.symm⟩ ?_
    rintro r ⟨W', mW', P_W', x_rule', hvalid', rfl⟩
    exact @singleLetterMI_le_pairCapacityFormula N hN W' mW' P_W' x_rule' hvalid'
  · exact le_csSup (bddAbove_singleLetterMI (uniformPairMeasure N) pairTokenPMF)
      ⟨W, mW, P_W, x_rule, hvalid, hval.symm⟩

/-- Operational multi-bit watermarking capacity for uniform distributions on unordered token
pairs in `Fin N` (`2 ≤ N`). -/
theorem watermarkOperationalCapacity_uniformPairMeasure (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    watermarkOperationalCapacity (uniformPairMeasure N) pairTokenPMF = pairCapacityFormula N := by
  have : IsProbabilityMeasure (uniformPairMeasure N) := isProbabilityMeasure_uniformPairMeasure hN
  rw [watermarking_capacity_eq (uniformPairMeasure N) pairTokenPMF]
  exact singleLetterCapacity_uniformPairMeasure N hN

/-- Minimum conditional entropy value at `N = 3`: `Real.logb 2 3 - 2 / 3`. -/
theorem pairTargetEntropy_three : pairTargetEntropy 3 = Real.logb 2 3 - 2 / 3 := by
  rw [pairTargetEntropy_def, show Finset.Ico 1 3 = {1, 2} by decide,
    show Nat.choose 3 2 = 3 by decide, Finset.sum_pair (by decide)]
  norm_num
  rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_div (by norm_num) (by norm_num),
    Real.logb_one, Real.logb_self_eq_one (by norm_num)]; ring

/-- Closed-form capacity formula at `N = 3`: `2 / 3` bits/token. -/
theorem pairCapacityFormula_three : pairCapacityFormula 3 = 2 / 3 := by
  rw [pairCapacityFormula_def, pairTargetEntropy_three]; norm_num

/-- Operational multi-bit watermarking capacity for the 3-token uniform-pair model (`N = 3`) is
`2 / 3` bits/token. -/
theorem watermarkOperationalCapacity_uniformPairMeasure_three :
    watermarkOperationalCapacity (uniformPairMeasure 3) pairTokenPMF = 2 / 3 := by
  rw [watermarkOperationalCapacity_uniformPairMeasure 3 (by norm_num), pairCapacityFormula_three]

end CapacityBoundsAndAttainment

section AsymptoticLimit

private noncomputable def pairLimIntegrand (u : ℝ) : ℝ := 2 * u * Real.logb 2 (2 * u)

private lemma continuous_pairLimIntegrand : Continuous pairLimIntegrand := by
  rw [show pairLimIntegrand = fun u : ℝ ↦ ((2 * u) * Real.log (2 * u)) / Real.log 2 from by
    ext u; simp only [pairLimIntegrand, Real.logb]; ring]
  exact (Real.continuous_mul_log.comp (continuous_const.mul continuous_id)).div_const _

private lemma pairCapacityFormula_eq_riemannSum {N : ℕ} (hN : 2 ≤ N) :
    pairCapacityFormula N = ((N - 1 : ℝ) / N) *
      ((1 / (N - 1 : ℝ)) * ∑ t ∈ Finset.Ico 1 N, pairLimIntegrand ((t : ℝ) / (N - 1 : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hch_pos : (0 : ℝ) < (N.choose 2 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (neZero_choose_two hN).ne
  have hch_real : (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [choose_two_cast_real, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsum_t : ∑ t ∈ Finset.Ico 1 N, (t : ℝ) / (N.choose 2 : ℝ) = 1 := by
    have hnat : ∑ t ∈ Finset.Ico 1 N, t = N.choose 2 := by
      rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 0 < N)]; simp
    rw [← Finset.sum_div, ← Nat.cast_sum, hnat, div_self hch_pos.ne']
  rw [pairCapacityFormula_eq_add,
    show Real.logb 2 N = ∑ t ∈ Finset.Ico 1 N, ((t : ℝ) / (N.choose 2 : ℝ)) * Real.logb 2 N by
      rw [← Finset.sum_mul, hsum_t, one_mul],
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ht).1
  have harg : (N : ℝ) * ((t : ℝ) / (N.choose 2 : ℝ)) = 2 * ((t : ℝ) / ((N : ℝ) - 1)) := by
    rw [hch_real]; field_simp [hNpos.ne', hNm1_pos.ne']
  rw [← mul_add, ← Real.logb_mul hNpos.ne' (div_pos ht_pos hch_pos).ne', harg,
    pairLimIntegrand, hch_real]
  field_simp [hNpos.ne', hNm1_pos.ne']

private lemma integral_pairLimIntegrand :
    ∫ u in (0 : ℝ)..1, pairLimIntegrand u = Real.logb 2 (2 / Real.exp (1 / 2)) := by
  let F : ℝ → ℝ := fun x ↦ (x ^ 2 * Real.log (2 * x) - x ^ 2 / 2) / Real.log 2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (pairLimIntegrand x) x := fun x hx ↦ by
    have hd_log := (Real.hasDerivAt_log (mul_pos (by norm_num : (0 : ℝ) < 2) hx.1).ne').comp x
      (by simpa using (hasDerivAt_id x).const_mul 2)
    have hd_sq := hasDerivAt_pow 2 x
    refine (((hd_sq.mul hd_log).sub (hd_sq.div_const 2)).div_const (Real.log 2)).congr_deriv ?_
    simp only [pairLimIntegrand, Real.logb, Function.comp_def]
    field_simp [hx.1.ne', hlog2.ne']; ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    let G : ℝ → ℝ := fun x ↦ (x ^ 2 * Real.log 2 + x * (x * Real.log x) - x ^ 2 / 2) / Real.log 2
    have hG_cont : Continuous G := Continuous.div_const
      (((continuous_pow 2).mul continuous_const |>.add
        (continuous_id.mul Real.continuous_mul_log)).sub ((continuous_pow 2).div_const 2)) _
    have htG : Tendsto G (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [show G 0 = 0 by simp [G]] using (hG_cont.continuousAt (x := (0 : ℝ))).tendsto
    refine (tendsto_nhdsWithin_of_tendsto_nhds htG).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx_pos : 0 < x)
    dsimp only [F, G]; rw [Real.log_mul (by norm_num) hx_pos.ne']; ring
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := tendsto_nhdsWithin_of_tendsto_nhds
    ((((continuousAt_id.pow 2).mul ((Real.continuousAt_log (by norm_num : (2 : ℝ) * 1 ≠ 0)).comp
      (continuousAt_const.mul continuousAt_id))).sub
      ((continuousAt_id.pow 2).div_const 2)).div_const (Real.log 2)).tendsto
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := F) (fa := 0) (fb := F 1)
    zero_lt_one hderiv (continuous_pairLimIntegrand.intervalIntegrable 0 1) hlim0 hlim1, sub_zero]
  simp only [F, one_pow, mul_one, one_mul, Real.logb,
    Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]

private lemma tendsto_riemannSum_Icc_one {g : ℝ → ℝ} (hg : Continuous g) :
    Filter.Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, g (((k + 1 : ℕ) : ℝ) / M))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, g u)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous
      hg.continuousOn)) (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨max 1 M₀, fun M hM ↦ ?_⟩
  have hMpos : (0 : ℝ) < M := by have := (le_max_left 1 M₀).trans hM; positivity
  have hMlt : 1 / (M : ℝ) < δ := (div_lt_iff₀ hMpos).mpr <| by
    have hM0_le : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right 1 M₀).trans hM
    linarith [(div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hM₀ hM0_le)]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / M
  have hstep : ∀ k, a (k + 1) - a k = 1 / (M : ℝ) := fun k ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hint_pieces : ∀ k < M, IntervalIntegrable g volume (a k) (a (k + 1)) :=
    fun _ _ ↦ hg.intervalIntegrable _ _
  have hsum_int : ∑ k ∈ Finset.range M, ∫ u in a k..a (k + 1), g u = ∫ u in (0 : ℝ)..1, g u := by
    rw [← show a 0 = 0 by simp [a], ← show a M = 1 by simp [a, div_self hMpos.ne']]
    exact intervalIntegral.sum_integral_adjacent_intervals hint_pieces
  have hsum_step : (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, g (((k + 1 : ℕ) : ℝ) / M) =
      ∑ k ∈ Finset.range M, ∫ u in a k..a (k + 1), g (a (k + 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep]
  rw [Real.dist_eq, hsum_step, ← hsum_int, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range M, ((∫ u in a k..a (k + 1), g (a (k + 1))) -
          ∫ u in a k..a (k + 1), g u)‖
      ≤ ∑ k ∈ Finset.range M, ‖(∫ u in a k..a (k + 1), g (a (k + 1))) -
          ∫ u in a k..a (k + 1), g u‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range M, (ε / 2) / M := Finset.sum_le_sum fun k hk ↦ by
        have hkM : k < M := Finset.mem_range.mp hk
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_pieces k hkM)]
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u ↦ g (a (k + 1)) - g u) (a := a k) (b := a (k + 1)) (C := ε / 2)
          fun u hu ↦ by
            rw [Set.uIoc_of_le (div_le_div_of_nonneg_right
              (by exact_mod_cast Nat.le_succ k) hMpos.le)] at hu
            have ha1 : a (k + 1) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast hkM)⟩
            have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨(show 0 ≤ a k by dsimp only [a]; positivity).trans hu.1.le, hu.2.trans ha1.2⟩
            have hdist : dist (a (k + 1)) u < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
              linarith [sub_le_sub_left hu.1.le (a (k + 1)), hstep k]
            exact (hδ (a (k + 1)) ha1 u hu_mem hdist).le
        rwa [hstep, abs_of_pos (one_div_pos.mpr hMpos), mul_one_div] at hbound
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hMpos.ne']
    _ < ε := half_lt_self hε

/-- Asymptotic limit of the closed-form pair-distribution capacity formula as `N → ∞`:
`pairCapacityFormula N → Real.logb 2 (2 / Real.exp (1 / 2))`. -/
theorem tendsto_pairCapacityFormula :
    Filter.Tendsto pairCapacityFormula Filter.atTop
      (nhds (Real.logb 2 (2 / Real.exp (1 / 2)))) := by
  have hriem := (tendsto_riemannSum_Icc_one continuous_pairLimIntegrand).comp
    (Filter.tendsto_sub_atTop_nat 1)
  rw [integral_pairLimIntegrand] at hriem
  have hratio : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1) / (N : ℝ)) Filter.atTop (nhds 1) := by
    refine (show Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ)) Filter.atTop (nhds 1) by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp [hN0]
  have hprod := hratio.mul hriem; rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [pairCapacityFormula_eq_riemannSum hN]
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  dsimp only [Function.comp_def]; rw [hsub]
  congr 2; rw [← hsub]
  refine (Finset.sum_bij (fun t _ ↦ t - 1)
    (fun _ ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
    (fun _ ht₁ _ ht₂ h ↦ by
      have h1 := (Finset.mem_Ico.mp ht₁).1; have h2 := (Finset.mem_Ico.mp ht₂).1; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr
      ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
    (fun t ht ↦ by
      have ht1 := (Finset.mem_Ico.mp ht).1
      congr 2; exact_mod_cast (by omega : t = (t - 1) + 1))).symm

/-- Asymptotic limit of the operational multi-bit watermarking capacity for uniform
distributions on unordered token pairs as vocabulary size grows to infinity. -/
theorem tendsto_watermarkOperationalCapacity_uniformPair :
    Filter.Tendsto
      (fun N : ℕ ↦ watermarkOperationalCapacity (uniformPairMeasure (N + 2)) pairTokenPMF)
      Filter.atTop (nhds (Real.logb 2 (2 / Real.exp (1 / 2)))) := by
  refine (tendsto_pairCapacityFormula.comp (Filter.tendsto_add_atTop_nat 2)).congr fun N ↦ ?_
  exact (watermarkOperationalCapacity_uniformPairMeasure (N + 2) (by omega)).symm

/-- Numerical approximation bounds `0.278 < log₂ (2 / exp(1 / 2)) < 0.279`. -/
theorem logb_two_div_sqrt_e_bounds :
    (0.278 : ℝ) < Real.logb 2 (2 / Real.exp (1 / 2)) ∧
      Real.logb 2 (2 / Real.exp (1 / 2)) < 0.279 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : Real.logb 2 (2 / Real.exp (1 / 2)) = (Real.log 2 - 1 / 2) / Real.log 2 := by
    rw [Real.logb, Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  rw [heq, lt_div_iff₀ hlog2, div_lt_iff₀ hlog2]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end AsymptoticLimit

end Papers.arxiv_2602_07235
