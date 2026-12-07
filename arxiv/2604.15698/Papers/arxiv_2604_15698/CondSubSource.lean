module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.DeductiveSource

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Sub-Source Distributions and Core Information Bounds

Formalization of Appendix A.1 and supporting uniform-law lemmas for Section III of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v4`):

- **Conditional sub-source distributions and homogenized channels** (Appendix A.1):
  `sourceMass`, `condPMF`, `pmf_eq_mix_condPMF`, `homogenizeChannel`,
  `sum_toReal_mul_eq_sourceMass_mul_sum_condPMF`, `mul_channelMutualInfo_condPMF_le`,
  `channelMutualInfo_homogenizeChannel`,
  `pmfEntropyBase_condPMF_le_channelMutualInfo_of_pairwiseDisjoint`.
- **Uniform distribution on finite subsets** (Section III, Corollary 3.1):
  `uniformOnFinset`, `pmfEntropyBase_two_uniformOnFinset`, `condPMF_uniformOnFinset`.

## Main declarations

- `Papers.arxiv_2604_15698.sourceMass`,
  `Papers.arxiv_2604_15698.condPMF`,
  `Papers.arxiv_2604_15698.pmf_eq_mix_condPMF`,
  `Papers.arxiv_2604_15698.homogenizeChannel`,
  `Papers.arxiv_2604_15698.sum_toReal_mul_eq_sourceMass_mul_sum_condPMF`,
  `Papers.arxiv_2604_15698.mul_channelMutualInfo_condPMF_le`,
  `Papers.arxiv_2604_15698.channelMutualInfo_homogenizeChannel`,
  `Papers.arxiv_2604_15698.pmfEntropyBase_condPMF_le_channelMutualInfo_of_pairwiseDisjoint`,
  `Papers.arxiv_2604_15698.uniformOnFinset`,
  `Papers.arxiv_2604_15698.pmfEntropyBase_two_uniformOnFinset`,
  `Papers.arxiv_2604_15698.condPMF_uniformOnFinset`.

## Source correspondence

- Section III (`main.tex:655-945`), Corollary 3.1 (`main.tex:865-916`), and
  Appendix A.1 (`main.tex:2324-2420`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Conditional sub-source distributions and general core-collapse mutual-information bounds -/

section CoreInformationBounds

section GeneralAlphabet

variable {S : Type*}

/-- Probability mass `P_O(B) = ∑ s ∈ B, (P_O s).toReal` assigned by `P_O : PMF S` to `B`. -/
def sourceMass (P_O : PMF S) (B : Finset S) : ℝ :=
  ∑ s ∈ B, (P_O s).toReal

theorem sourceMass_def (P_O : PMF S) (B : Finset S) :
    sourceMass P_O B = ∑ s ∈ B, (P_O s).toReal := by
  unfold sourceMass; rfl

theorem sourceMass_nonneg (P_O : PMF S) (B : Finset S) : 0 ≤ sourceMass P_O B :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem sourceMass_le_one (P_O : PMF S) (B : Finset S) : sourceMass P_O B ≤ 1 := by
  rw [sourceMass_def, ← ENNReal.toReal_sum fun s _ ↦ P_O.apply_ne_top s, ← ENNReal.toReal_one,
    ← P_O.tsum_coe]
  exact ENNReal.toReal_mono (by rw [P_O.tsum_coe]; exact ENNReal.one_ne_top) (sum_le_tsum B)

@[simp, grind =]
theorem sourceMass_empty (P_O : PMF S) : sourceMass P_O ∅ = 0 := by
  simp [sourceMass_def]

@[grind =]
theorem sourceMass_eq_zero_iff (P_O : PMF S) (B : Finset S) :
    sourceMass P_O B = 0 ↔ ∀ s ∈ B, P_O s = 0 := by
  rw [sourceMass_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  exact forall₂_congr fun s _ ↦ ⟨fun h ↦
    ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (P_O.apply_ne_top s),
    fun h ↦ by simp [h]⟩

theorem sourceMass_pos_iff (P_O : PMF S) (B : Finset S) :
    0 < sourceMass P_O B ↔ ∃ s ∈ B, P_O s ≠ 0 := by
  rw [(sourceMass_nonneg P_O B).lt_iff_ne', ne_eq, sourceMass_eq_zero_iff]
  push Not; rfl

theorem sourceMass_eq_one_of_support_subset {P_O : PMF S} {B : Finset S}
    (hsupp : P_O.support ⊆ (B : Set S)) : sourceMass P_O B = 1 := by
  rw [sourceMass_def, ← ENNReal.toReal_sum fun s _ ↦ P_O.apply_ne_top s]
  have htsum : (∑ s ∈ B, P_O s) = ∑' s, P_O s := by
    refine (tsum_eq_sum fun s hsB ↦ ?_).symm
    by_contra hne
    exact hsB (hsupp ((P_O.mem_support_iff s).mpr hne))
  rw [htsum, P_O.tsum_coe, ENNReal.toReal_one]

/-- Source distribution `P_O` conditioned on a subset `B : Finset S`, returning `P_O.filter B`
when `sourceMass P_O B > 0` and defaulting to `P_O` when `sourceMass P_O B = 0`. -/
def condPMF (P_O : PMF S) (B : Finset S) : PMF S := by
  classical
  exact if h : ∃ s ∈ B, P_O s ≠ 0 then
    P_O.filter (B : Set S)
      (let ⟨s, hsB, hs0⟩ := h; ⟨s, hsB, (P_O.mem_support_iff s).mpr hs0⟩)
  else P_O

theorem condPMF_def (P_O : PMF S) (B : Finset S) :
    condPMF P_O B = by
      classical
      exact if h : ∃ s ∈ B, P_O s ≠ 0 then
        P_O.filter (B : Set S)
          (let ⟨s, hsB, hs0⟩ := h; ⟨s, hsB, (P_O.mem_support_iff s).mpr hs0⟩)
      else P_O := by
  unfold condPMF; rfl

theorem support_condPMF_subset {P_O : PMF S} {B : Finset S} (hB : 0 < sourceMass P_O B) :
    (condPMF P_O B).support ⊆ (B : Set S) := by
  have hex : ∃ a ∈ B, P_O a ≠ 0 := (sourceMass_pos_iff P_O B).mp hB
  simp only [condPMF_def, hex, ↓reduceDIte, PMF.support_filter]
  exact Set.inter_subset_left

theorem mem_support_condPMF_iff {P_O : PMF S} {B : Finset S} (hB : 0 < sourceMass P_O B)
    (s : S) :
    s ∈ (condPMF P_O B).support ↔ s ∈ B ∧ P_O s ≠ 0 := by
  have hex : ∃ a ∈ B, P_O a ≠ 0 := (sourceMass_pos_iff P_O B).mp hB
  simp only [condPMF_def, hex, ↓reduceDIte, PMF.support_filter, Set.mem_inter_iff,
    Finset.mem_coe, PMF.mem_support_iff]

/-- When `0 < sourceMass P_O B`,
`(condPMF P_O B s).toReal = if s ∈ B then (P_O s).toReal / sourceMass P_O B else 0`. -/
theorem toReal_condPMF_apply [DecidableEq S] {P_O : PMF S} {B : Finset S}
    (hB : 0 < sourceMass P_O B) (s : S) :
    (condPMF P_O B s).toReal =
      if s ∈ B then (P_O s).toReal / sourceMass P_O B else 0 := by
  have hex : ∃ a ∈ B, P_O a ≠ 0 := (sourceMass_pos_iff P_O B).mp hB
  simp only [condPMF_def, hex, ↓reduceDIte, PMF.filter_apply]
  have hsum : (∑' a : S, (B : Set S).indicator P_O a).toReal = sourceMass P_O B := by
    rw [tsum_eq_sum (s := B) fun a ha ↦ by
      have ha' : a ∉ (B : Set S) := ha
      exact Set.indicator_of_notMem ha' P_O]
    rw [ENNReal.toReal_sum fun a ha ↦ by
      have ha' : a ∈ (B : Set S) := ha
      rw [Set.indicator_of_mem ha']; exact P_O.apply_ne_top a]
    rw [sourceMass_def]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a ∈ (B : Set S) := ha
    rw [Set.indicator_of_mem ha']
  by_cases hs : s ∈ B
  · have hs' : s ∈ (B : Set S) := hs
    simp only [hs, ↓reduceIte, Set.indicator_of_mem hs', ENNReal.toReal_mul,
      ENNReal.toReal_inv, hsum, div_eq_mul_inv]
  · have hs' : s ∉ (B : Set S) := hs
    simp only [hs, ↓reduceIte, Set.indicator_of_notMem hs', zero_mul, ENNReal.toReal_zero]

theorem condPMF_eq_self_of_support_subset {P_O : PMF S} {B : Finset S}
    (hsupp : P_O.support ⊆ (B : Set S)) : condPMF P_O B = P_O := by
  classical
  have h1 : sourceMass P_O B = 1 := sourceMass_eq_one_of_support_subset hsupp
  have hpos : 0 < sourceMass P_O B := by linarith
  ext s
  apply (ENNReal.toReal_eq_toReal_iff' ((condPMF P_O B).apply_ne_top s) (P_O.apply_ne_top s)).mp
  rw [toReal_condPMF_apply hpos, h1, div_one]
  by_cases hs : s ∈ B
  · simp [hs]
  · have hs0 : P_O s = 0 := by
      by_contra hne
      exact hs (hsupp ((P_O.mem_support_iff s).mpr hne))
    simp [hs, hs0]

theorem mul_toReal_condPMF_eq {P_O : PMF S} {B : Finset S} {s : S} (hs : s ∈ B) :
    sourceMass P_O B * (condPMF P_O B s).toReal = (P_O s).toReal := by
  classical
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O B) with h0 | hpos
  · have hs0 : P_O s = 0 := (sourceMass_eq_zero_iff P_O B).mp h0.symm s hs
    simp [← h0, hs0]
  · rw [toReal_condPMF_apply hpos]
    simp only [hs, ↓reduceIte, mul_div_cancel₀ _ hpos.ne']

theorem sourceMass_add_compl [DecidableEq S] {P_O : PMF S} {S_O B : Finset S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hB : B ⊆ S_O) :
    sourceMass P_O B + sourceMass P_O (S_O \ B) = 1 := by
  rw [sourceMass_def, sourceMass_def, ← Finset.sum_union disjoint_sdiff,
    union_sdiff_of_subset hB, ← sourceMass_def]
  exact sourceMass_eq_one_of_support_subset hsupp

/-- Mixture decomposition of `P_O` across `B` and `S_O \ B` when `0 < sourceMass P_O B < 1`. -/
theorem pmf_eq_mix_condPMF [DecidableEq S] {P_O : PMF S} {S_O B : Finset S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hB_sub : B ⊆ S_O)
    (hB_pos : 0 < sourceMass P_O B) (hB_lt : sourceMass P_O B < 1) :
    ∃ (a b : ℝ≥0) (hab : a + b = 1),
      (a : ℝ) = sourceMass P_O B ∧
      (b : ℝ) = sourceMass P_O (S_O \ B) ∧
      P_O = (condPMF P_O B).mix hab (condPMF P_O (S_O \ B)) := by
  have hsum : sourceMass P_O B + sourceMass P_O (S_O \ B) = 1 :=
    sourceMass_add_compl hsupp hB_sub
  have hJ_pos : 0 < sourceMass P_O (S_O \ B) := by linarith
  let a : ℝ≥0 := ⟨sourceMass P_O B, hB_pos.le⟩
  let b : ℝ≥0 := ⟨sourceMass P_O (S_O \ B), hJ_pos.le⟩
  have hab : a + b = 1 := by ext; exact hsum
  refine ⟨a, b, hab, rfl, rfl, PMF.ext fun s ↦ ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (P_O.apply_ne_top s)
    (((condPMF P_O B).mix hab _).apply_ne_top s)).mp
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((condPMF P_O B).apply_ne_top s))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((condPMF P_O (S_O \ B)).apply_ne_top s)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  change (P_O s).toReal =
    sourceMass P_O B * (condPMF P_O B s).toReal +
      sourceMass P_O (S_O \ B) * (condPMF P_O (S_O \ B) s).toReal
  by_cases hsS : s ∈ S_O
  · by_cases hsB : s ∈ B
    · have hsJ : s ∉ S_O \ B := fun h ↦ (mem_sdiff.mp h).2 hsB
      rw [mul_toReal_condPMF_eq hsB, toReal_condPMF_apply hJ_pos]
      simp [hsJ]
    · have hsJ : s ∈ S_O \ B := mem_sdiff.mpr ⟨hsS, hsB⟩
      rw [mul_toReal_condPMF_eq hsJ, toReal_condPMF_apply hB_pos]
      simp [hsB]
  · have hsB : s ∉ B := fun h ↦ hsS (hB_sub h)
    have hsJ : s ∉ S_O \ B := fun h ↦ hsS (sdiff_subset h)
    have hs0 : P_O s = 0 := by
      by_contra hne
      exact hsS (hsupp ((P_O.mem_support_iff s).mpr hne))
    rw [toReal_condPMF_apply hB_pos, toReal_condPMF_apply hJ_pos]
    simp [hsB, hsJ, hs0]

/-- **Homogenized extension of a core channel**: reproduces `W_B s` for `s ∈ B` and outputs the
core output marginal `channelOutputPMF (condPMF P_O B) W_B` for `s ∉ B`. -/
def homogenizeChannel [DecidableEq S] {Y : Type*} (B : Finset S) (P_O : PMF S)
    (W_B : DiscreteChannel S Y) : DiscreteChannel S Y :=
  fun s ↦ if s ∈ B then W_B s else channelOutputPMF (condPMF P_O B) W_B

theorem homogenizeChannel_def [DecidableEq S] {Y : Type*} (B : Finset S) (P_O : PMF S)
    (W_B : DiscreteChannel S Y) :
    homogenizeChannel B P_O W_B =
      fun s ↦ if s ∈ B then W_B s else channelOutputPMF (condPMF P_O B) W_B := by
  unfold homogenizeChannel; rfl

@[simp, grind =]
theorem homogenizeChannel_apply_of_mem [DecidableEq S] {Y : Type*} {B : Finset S}
    (P_O : PMF S) (W_B : DiscreteChannel S Y) {s : S} (hs : s ∈ B) :
    homogenizeChannel B P_O W_B s = W_B s := by
  simp [homogenizeChannel_def, hs]

@[simp, grind =]
theorem homogenizeChannel_apply_of_notMem [DecidableEq S] {Y : Type*} {B : Finset S}
    (P_O : PMF S) (W_B : DiscreteChannel S Y) {s : S} (hs : s ∉ B) :
    homogenizeChannel B P_O W_B s = channelOutputPMF (condPMF P_O B) W_B := by
  simp [homogenizeChannel_def, hs]

end GeneralAlphabet

variable {S : Type*} [Fintype S]

/-- Weighted sum over `B` against `P_O` equals `sourceMass P_O B` times the expectation under
`condPMF P_O B`. -/
theorem sum_toReal_mul_eq_sourceMass_mul_sum_condPMF {P_O : PMF S} {B : Finset S}
    (hB : 0 < sourceMass P_O B) (f : S → ℝ) :
    (∑ s ∈ B, (P_O s).toReal * f s) =
      sourceMass P_O B * ∑ s : S, (condPMF P_O B s).toReal * f s := by
  classical
  rw [Finset.mul_sum, ← Finset.sum_subset (subset_univ B)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← mul_assoc, mul_toReal_condPMF_eq hs]
  · intro s _ hsB
    rw [toReal_condPMF_apply hB]
    simp [hsB]

/-- **Core mutual-information lower bound**: for any subset `B : Finset S` and any discrete channel
`W : DiscreteChannel S Y`,
`sourceMass P_O B * channelMutualInfo (condPMF P_O B) W ≤ channelMutualInfo P_O W`. -/
theorem mul_channelMutualInfo_condPMF_le {Y : Type*} [Fintype Y] (P_O : PMF S) (B : Finset S)
    (W : DiscreteChannel S Y) :
    sourceMass P_O B * channelMutualInfo (condPMF P_O B) W ≤ channelMutualInfo P_O W := by
  classical
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O B) with h0 | hB_pos
  · rw [← h0, zero_mul]
    exact channelMutualInfo_nonneg P_O W
  rcases eq_or_lt_of_le (sourceMass_le_one P_O B) with h1 | hB_lt
  · have hsupp : P_O.support ⊆ (B : Set S) := by
      intro s hs
      by_contra hsB
      have hle : sourceMass P_O B + (P_O s).toReal ≤ 1 := by
        have hdisj : Disjoint B {s} := disjoint_singleton_right.mpr hsB
        have hsub : sourceMass P_O (B ∪ {s}) ≤ 1 := sourceMass_le_one P_O (B ∪ {s})
        rwa [sourceMass_def, Finset.sum_union hdisj, Finset.sum_singleton,
          ← sourceMass_def] at hsub
      have hs_pos : 0 < (P_O s).toReal :=
        ENNReal.toReal_pos ((P_O.mem_support_iff s).mp hs) (P_O.apply_ne_top s)
      linarith
    rw [h1, one_mul, condPMF_eq_self_of_support_subset hsupp]
  · have hsupp_univ : P_O.support ⊆ ((univ : Finset S) : Set S) := by
      rw [coe_univ]; exact Set.subset_univ _
    obtain ⟨a, b, hab, ha_eq, hb_eq, hmix⟩ :=
      pmf_eq_mix_condPMF hsupp_univ (subset_univ B) hB_pos hB_lt
    have hconc :=
      add_mul_channelMutualInfo_le_mix hab (condPMF P_O B) (condPMF P_O (univ \ B)) W
    rw [← hmix, ha_eq, hb_eq] at hconc
    have hnn : 0 ≤ sourceMass P_O (univ \ B) *
        channelMutualInfo (condPMF P_O (univ \ B)) W :=
      mul_nonneg (sourceMass_nonneg P_O _) (channelMutualInfo_nonneg _ W)
    linarith

/-- **Exact mutual-information identity for `homogenizeChannel`**:
`channelMutualInfo P_O (homogenizeChannel B P_O W_B) =
  sourceMass P_O B * channelMutualInfo (condPMF P_O B) W_B`. -/
theorem channelMutualInfo_homogenizeChannel [DecidableEq S] {Y : Type*} [Fintype Y]
    (B : Finset S) (P_O : PMF S) (W_B : DiscreteChannel S Y) :
    channelMutualInfo P_O (homogenizeChannel B P_O W_B) =
      sourceMass P_O B * channelMutualInfo (condPMF P_O B) W_B := by
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O B) with h0 | hB
  · rw [← h0, zero_mul]
    have hconst : ∀ s, P_O s ≠ 0 →
        homogenizeChannel B P_O W_B s = channelOutputPMF (condPMF P_O B) W_B := fun s hs ↦ by
      have hsB : s ∉ B := fun hmem ↦ hs ((sourceMass_eq_zero_iff P_O B).mp h0.symm s hmem)
      exact homogenizeChannel_apply_of_notMem P_O W_B hsB
    have hout : channelOutputPMF P_O (homogenizeChannel B P_O W_B) =
        channelOutputPMF (condPMF P_O B) W_B := by
      ext y
      rw [channelOutputPMF_apply_fintype]
      have hterm : ∀ s : S, P_O s * homogenizeChannel B P_O W_B s y =
          P_O s * channelOutputPMF (condPMF P_O B) W_B y := fun s ↦ by
        by_cases hs : P_O s = 0 <;> [simp [hs]; rw [hconst s hs]]
      have hsum1 : ∑ s : S, P_O s = 1 := by
        rw [← tsum_fintype (L := .unconditional _), P_O.tsum_coe]
      simp_rw [hterm, ← Finset.sum_mul, hsum1, one_mul]
    have hcond : (∑ s : S, (P_O s).toReal *
        pmfShannonEntropyReal (homogenizeChannel B P_O W_B s)) =
        pmfShannonEntropyReal (channelOutputPMF (condPMF P_O B) W_B) := by
      have hterm : ∀ s : S, (P_O s).toReal *
          pmfShannonEntropyReal (homogenizeChannel B P_O W_B s) =
          (P_O s).toReal *
            pmfShannonEntropyReal (channelOutputPMF (condPMF P_O B) W_B) := fun s ↦ by
        by_cases hs : P_O s = 0 <;> [simp [hs]; rw [hconst s hs]]
      simp_rw [hterm, ← Finset.sum_mul, P_O.sum_toReal_eq_one, one_mul]
    rw [channelMutualInfo_def, hout, hcond, sub_self, zero_div]
  · set q := channelOutputPMF (condPMF P_O B) W_B
    have hsupp_univ : P_O.support ⊆ ((univ : Finset S) : Set S) := by
      rw [coe_univ]; exact Set.subset_univ _
    have hcompl := sourceMass_add_compl hsupp_univ (subset_univ B)
    have hsub_mass : sourceMass P_O (univ \ B) = 1 - sourceMass P_O B := by linarith
    have huniv : (univ : Finset S) = B ∪ (univ \ B) :=
      (union_sdiff_of_subset (subset_univ B)).symm
    have hout : channelOutputPMF P_O (homogenizeChannel B P_O W_B) = q := by
      ext y
      apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top y)
        (q.apply_ne_top y)).mp
      rw [toReal_channelOutputPMF_apply]
      have hsplit : (∑ s : S, (P_O s).toReal * (homogenizeChannel B P_O W_B s y).toReal) =
          (∑ s ∈ B, (P_O s).toReal * (W_B s y).toReal) +
            (∑ s ∈ univ \ B, (P_O s).toReal * (q y).toReal) := by
        conv_lhs => rw [huniv, Finset.sum_union disjoint_sdiff]
        congr 1
        · exact Finset.sum_congr rfl fun s hs ↦ by rw [homogenizeChannel_apply_of_mem P_O W_B hs]
        · exact Finset.sum_congr rfl fun s hs ↦ by
            rw [homogenizeChannel_apply_of_notMem P_O W_B (mem_sdiff.mp hs).2]
      rw [hsplit, sum_toReal_mul_eq_sourceMass_mul_sum_condPMF hB,
        ← toReal_channelOutputPMF_apply, ← Finset.sum_mul, ← sourceMass_def, hsub_mass]
      change sourceMass P_O B * (q y).toReal + (1 - sourceMass P_O B) * (q y).toReal =
        (q y).toReal
      ring
    have hsplit : (∑ s : S, (P_O s).toReal *
        pmfShannonEntropyReal (homogenizeChannel B P_O W_B s)) =
        sourceMass P_O B * (∑ s : S, (condPMF P_O B s).toReal * pmfShannonEntropyReal (W_B s)) +
          (1 - sourceMass P_O B) * pmfShannonEntropyReal q := by
      have hunion : (∑ s : S, (P_O s).toReal *
          pmfShannonEntropyReal (homogenizeChannel B P_O W_B s)) =
          (∑ s ∈ B, (P_O s).toReal * pmfShannonEntropyReal (W_B s)) +
            (∑ s ∈ univ \ B, (P_O s).toReal * pmfShannonEntropyReal q) := by
        conv_lhs => rw [huniv, Finset.sum_union disjoint_sdiff]
        congr 1
        · exact Finset.sum_congr rfl fun s hs ↦ by rw [homogenizeChannel_apply_of_mem P_O W_B hs]
        · exact Finset.sum_congr rfl fun s hs ↦ by
            rw [homogenizeChannel_apply_of_notMem P_O W_B (mem_sdiff.mp hs).2]
      rw [hunion, sum_toReal_mul_eq_sourceMass_mul_sum_condPMF hB, ← Finset.sum_mul,
        ← sourceMass_def, hsub_mass]
    rw [channelMutualInfo_def, channelMutualInfo_def, hout, hsplit, ← mul_div_assoc]
    congr 1; ring

/-- **Disjoint-support entropy Converse lemma on a subset `B`**: if `R : S → Finset Y` is pairwise
disjoint on `B` and `W : DiscreteChannel S Y` maps each `b ∈ B` with `P_O b ≠ 0` into `R b`, then
`pmfEntropyBase 2 (condPMF P_O B) ≤ channelMutualInfo (condPMF P_O B) W`. -/
theorem pmfEntropyBase_condPMF_le_channelMutualInfo_of_pairwiseDisjoint {Y : Type*} [Fintype Y]
    {P_O : PMF S} {B : Finset S} (hB : 0 < sourceMass P_O B)
    {R : S → Finset Y} (hdisj : (B : Set S).PairwiseDisjoint R)
    {W : DiscreteChannel S Y}
    (hsupp : ∀ b ∈ B, P_O b ≠ 0 → (W b).support ⊆ (R b : Set Y)) :
    pmfEntropyBase 2 (condPMF P_O B) ≤ channelMutualInfo (condPMF P_O B) W := by
  classical
  obtain ⟨b₀, hb₀B, hb₀0⟩ := (sourceMass_pos_iff P_O B).mp hB
  let π := condPMF P_O B
  let g : Y → S := fun y ↦ if h : ∃ b ∈ B, y ∈ R b then h.choose else b₀
  have hg_of_mem : ∀ {b : S} {y : Y}, b ∈ B → y ∈ R b → g y = b := fun {b y} hb hy ↦ by
    have hex : ∃ a ∈ B, y ∈ R a := ⟨b, hb, hy⟩
    have hchoose := hex.choose_spec
    have heq : g y = hex.choose := by simp [g, hex]
    rw [heq]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hchoose.1 hb hne) hchoose.2 hy
  have hmap_row : ∀ b, π b ≠ 0 → (W b).map g = PMF.pure b := fun b hbπ ↦ by
    have hb_mem : b ∈ B ∧ P_O b ≠ 0 := (mem_support_condPMF_iff hB b).mp
      ((π.mem_support_iff b).mpr hbπ)
    ext s
    rw [PMF.map_apply, PMF.pure_apply, tsum_fintype]
    have hterm : ∀ y : Y,
        (if s = g y then W b y else 0) = if s = b then W b y else 0 := fun y ↦ by
      by_cases hy : W b y = 0
      · simp [hy]
      · have hyR : y ∈ R b :=
          hsupp b hb_mem.1 hb_mem.2 (((W b).mem_support_iff y).mpr hy)
        rw [hg_of_mem hb_mem.1 hyR]
    simp_rw [hterm]
    split_ifs
    · rw [← tsum_fintype (L := .unconditional _), (W b).tsum_coe]
    · exact Finset.sum_const_zero
  have hmap_out : (channelOutputPMF π W).map g = π := by
    rw [channelOutputPMF_def, PMF.map_bind]
    ext s
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
    · by_cases hs : π s = 0
      · simp [hs]
      · rw [hmap_row s hs, PMF.pure_apply_self, mul_one]
    · intro b _ hbs
      by_cases hb : π b = 0
      · simp [hb]
      · rw [hmap_row b hb, PMF.pure_apply]; simp [hbs.symm]
    · intro hs; exact False.elim (hs (mem_univ s))
  have hPost := channelMutualInfo_map_le π W g
  have hId : channelMutualInfo π (fun b ↦ (W b).map g) = pmfEntropyBase 2 π := by
    have hout : channelOutputPMF π (fun b ↦ (W b).map g) = π := by
      calc channelOutputPMF π (fun b ↦ (W b).map g)
        _ = (channelOutputPMF π W).map g := by
            rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
        _ = π := hmap_out
    have hcond : (∑ b : S, (π b).toReal * pmfShannonEntropyReal ((W b).map g)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        by_cases hb : π b = 0
        · simp [hb]
        · rw [hmap_row b hb, pmfShannonEntropyReal_pure, mul_zero]
    rw [channelMutualInfo_def, hout, hcond, sub_zero, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def]
  rwa [hId] at hPost

end CoreInformationBounds

/-! ### Uniform distribution on a nonempty finite subset -/

section UniformOnFinset

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Uniform probability mass function on a nonempty finite set `B : Finset S`. -/
def uniformOnFinset (B : Finset S) (hB : B.Nonempty) : PMF S :=
  PMF.ofFintype (fun s ↦ if s ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0) (by
    rw [← Finset.sum_filter, filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hB.card_pos.ne')
        (ENNReal.natCast_ne_top _)])

theorem uniformOnFinset_def (B : Finset S) (hB : B.Nonempty) :
    uniformOnFinset B hB =
      PMF.ofFintype (fun s ↦ if s ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0) (by
        rw [← Finset.sum_filter, filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hB.card_pos.ne')
            (ENNReal.natCast_ne_top _)]) := by
  unfold uniformOnFinset; rfl

@[simp, grind =]
theorem uniformOnFinset_apply (B : Finset S) (hB : B.Nonempty) (s : S) :
    uniformOnFinset B hB s = if s ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformOnFinset_def]; rfl

theorem toReal_uniformOnFinset_apply (B : Finset S) (hB : B.Nonempty) (s : S) :
    (uniformOnFinset B hB s).toReal = if s ∈ B then (B.card : ℝ)⁻¹ else 0 := by
  rw [uniformOnFinset_apply]; split_ifs <;> simp

@[simp]
theorem support_uniformOnFinset (B : Finset S) (hB : B.Nonempty) :
    (uniformOnFinset B hB).support = (B : Set S) := by
  ext s; simp [PMF.mem_support_iff, ENNReal.natCast_ne_top]

/-- Base-`2` Shannon entropy of `uniformOnFinset B hB` equals `Real.logb 2 B.card`. -/
@[simp, grind =]
theorem pmfEntropyBase_two_uniformOnFinset (B : Finset S) (hB : B.Nonempty) :
    pmfEntropyBase 2 (uniformOnFinset B hB) = Real.logb 2 B.card := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
  simp_rw [toReal_uniformOnFinset_apply]
  have hsum : (∑ x : S, Real.negMulLog (if x ∈ B then (B.card : ℝ)⁻¹ else 0)) =
      ∑ x ∈ B, Real.negMulLog (B.card : ℝ)⁻¹ := by
    rw [← Finset.sum_subset (subset_univ B)]
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    · intro x _ hx; simp [hx, Real.negMulLog_zero]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv, neg_mul_neg,
    mul_inv_cancel_left₀ (Nat.cast_pos.mpr hB.card_pos).ne', Real.logb]

/-- Conditioning `uniformOnFinset S_O hS_O` on a nonempty subset `A ⊆ S_O` yields
`uniformOnFinset A hA`. -/
theorem condPMF_uniformOnFinset {S_O A : Finset S} (hS_O : S_O.Nonempty) (hA : A.Nonempty)
    (hAS : A ⊆ S_O) :
    condPMF (uniformOnFinset S_O hS_O) A = uniformOnFinset A hA := by
  have hmass : sourceMass (uniformOnFinset S_O hS_O) A = (A.card : ℝ) / (S_O.card : ℝ) := by
    rw [sourceMass_def]
    have hcongr : ∀ s ∈ A,
        (uniformOnFinset S_O hS_O s).toReal = (S_O.card : ℝ)⁻¹ := fun s hs ↦ by
      rw [toReal_uniformOnFinset_apply]; simp [hAS hs]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hpos : 0 < sourceMass (uniformOnFinset S_O hS_O) A := by
    rw [hmass]; exact div_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hS_O.card_pos)
  ext s
  apply (ENNReal.toReal_eq_toReal_iff' ((condPMF _ _).apply_ne_top s)
    ((uniformOnFinset A hA).apply_ne_top s)).mp
  rw [toReal_condPMF_apply hpos, toReal_uniformOnFinset_apply, hmass]
  by_cases hsA : s ∈ A
  · have hsSO : s ∈ S_O := hAS hsA
    simp only [hsA, ↓reduceIte, toReal_uniformOnFinset_apply, hsSO]
    have hSO_ne : (S_O.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_O.card_pos.ne'
    have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    field_simp
  · simp [hsA]

end UniformOnFinset

end Papers.arxiv_2604_15698

end
