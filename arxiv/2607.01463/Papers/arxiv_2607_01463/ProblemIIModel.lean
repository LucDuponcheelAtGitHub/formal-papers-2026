module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2607_01463.Defs
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Problem II: Phase Decomposition, Mean, Variance, and Characteristic Function

Exact probabilistic analysis of the least-collected retention rule (Problem II) on the genuine
infinite-draw space `(drawProcessMeasure N d, leastCollectedTime N pick)` for any valid
least-collected tie-breaking rule `[IsLeastCollectedPicker N pick]` (`1 ≤ d ≤ N`), formalizing
Doumas and Spektor (*Two Multi--Draw Coupon Collector models with different retention rules*,
`arXiv:2607.01463`).

## Main declarations

- **Unit-interval phase probabilities**:
  `Papers.«arxiv-2607.01463».phaseSuccessProbUnit`.
- **Phase entry and waiting times**:
  `Papers.«arxiv-2607.01463».leastCollectedPhaseStartENat`,
  `Papers.«arxiv-2607.01463».leastCollectedPhaseStart`,
  `Papers.«arxiv-2607.01463».leastCollectedPhaseTime`,
  `Papers.«arxiv-2607.01463».one_le_leastCollectedPhaseTime`,
  `Papers.«arxiv-2607.01463».leastCollectedTime_eq_sum_phaseTime`.
- **Exact joint PMF, independence, and geometric marginals**:
  `Papers.«arxiv-2607.01463».measureReal_leastCollectedPhaseTime_eq`,
  `Papers.«arxiv-2607.01463».ae_leastCollectedTimeENat_ne_top`,
  `Papers.«arxiv-2607.01463».ae_leastCollectedTimeENat_lt_top`,
  `Papers.«arxiv-2607.01463».hasLaw_pi_leastCollectedPhaseTime_sub_one`,
  `Papers.«arxiv-2607.01463».hasLaw_leastCollectedPhaseTime_sub_one`,
  `Papers.«arxiv-2607.01463».iIndepFun_leastCollectedPhaseTime`,
  `Papers.«arxiv-2607.01463».memLp_two_leastCollectedTime`,
  `Papers.«arxiv-2607.01463».integrable_leastCollectedTime`.
- **Exact expectation, variance, and normalized characteristic function**:
  `Papers.«arxiv-2607.01463».integral_leastCollectedTime`,
  `Papers.«arxiv-2607.01463».integral_leastCollectedTime_eq_sum_inv_phaseSuccessProb`,
  `Papers.«arxiv-2607.01463».variance_leastCollectedTime`,
  `Papers.«arxiv-2607.01463».variance_leastCollectedTime_eq_sum_inv_sq_sub_integral`,
  `Papers.«arxiv-2607.01463».charFun_normalized_leastCollectedTime`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 3 (`\label{theorem12}`, `\label{80}`): exact mean of $T_{N,1}$ under the
    least-collected retention rule (`integral_leastCollectedTime`).
  - Section 4 (`\label{pj}`, `\label{tn}`, `\label{cf}`): phase decomposition
    $T_{N,1} = \sum_{j=1}^N Y_{j,N}$ into independent geometric phase waiting times and exact
    characteristic function of $\widetilde{T}_{N,1} = \frac{d}{N} T_{N,1} - \log N - d C_d$
    (`leastCollectedTime_eq_sum_phaseTime`, `measureReal_leastCollectedPhaseTime_eq`,
    `iIndepFun_leastCollectedPhaseTime`, `hasLaw_leastCollectedPhaseTime_sub_one`,
    `charFun_normalized_leastCollectedTime`).
  - Section 5 (`\label{varsum}`): exact variance identity
    $\mathrm{Var}[T_{N,1}] = \sum_{j=1}^N \frac{1 - p_{j,N}}{p_{j,N}^2}
      = \sum_{j=1}^N \frac{1}{p_{j,N}^2} - \mathbb{E}[T_{N,1}]$
    (`variance_leastCollectedTime`, `variance_leastCollectedTime_eq_sum_inv_sq_sub_integral`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_01463

/-! ### 1. Unit-Interval Phase Success Probabilities -/

/-- For all `N, d, j : ℕ`, `phaseSuccessProb N d j` lies in `[0, 1]`. -/
theorem phaseSuccessProb_mem_unitInterval (N d j : ℕ) :
    phaseSuccessProb N d j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [phaseSuccessProb_def]
  refine ⟨sub_nonneg.mpr ?_, sub_le_self 1 (by positivity)⟩
  by_cases hcho : N.choose d = 0
  · simp [hcho]
  · have hpos : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.pos_of_ne_zero hcho
    rw [div_le_one hpos]
    exact_mod_cast Nat.choose_le_choose d (Nat.sub_le N j)

/-- Phase-$j$ success probability $p_{j,N} = 1 - \binom{N - j}{d} / \binom{N}{d}$ bundled in
`unitInterval`. -/
def phaseSuccessProbUnit (N d j : ℕ) : unitInterval :=
  ⟨phaseSuccessProb N d j, phaseSuccessProb_mem_unitInterval N d j⟩

/-- Definitional unfolding of `phaseSuccessProbUnit`. -/
theorem phaseSuccessProbUnit_def (N d j : ℕ) :
    phaseSuccessProbUnit N d j =
      ⟨phaseSuccessProb N d j, phaseSuccessProb_mem_unitInterval N d j⟩ :=
  rfl

@[simp, grind =]
theorem coe_phaseSuccessProbUnit (N d j : ℕ) :
    (phaseSuccessProbUnit N d j : ℝ) = phaseSuccessProb N d j :=
  rfl

/-- For `1 ≤ d ≤ N` and `1 ≤ j ≤ N`, `phaseSuccessProbUnit N d j ≠ 0`. -/
theorem phaseSuccessProbUnit_ne_zero {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hj : 1 ≤ j)
    (hjN : j ≤ N) :
    phaseSuccessProbUnit N d j ≠ 0 := by
  intro h
  have h0 : (phaseSuccessProbUnit N d j : ℝ) = 0 := by rw [h]; rfl
  exact (phaseSuccessProb_pos hd hdN hj hjN).ne' h0

/-! ### 2. Phase Entry Times, Phase Waiting Times, and Pathwise Decomposition -/

/-- `ℕ∞`-valued first step `k` at which `leastCollectedSet N pick ω k` has cardinality `m`
(returning `⊤` if cardinality `m` is never attained). -/
def leastCollectedPhaseStartENat (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (m : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ t : ℕ, k = (t : ℕ∞) ∧ (leastCollectedSet N pick ω t).card = m}

/-- Definitional unfolding of `leastCollectedPhaseStartENat`. -/
theorem leastCollectedPhaseStartENat_def (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (m : ℕ) :
    leastCollectedPhaseStartENat N pick ω m =
      sInf {k : ℕ∞ | ∃ t : ℕ, k = (t : ℕ∞) ∧ (leastCollectedSet N pick ω t).card = m} :=
  rfl

/-- `ℕ`-valued first step `k` at which `leastCollectedSet N pick ω k` has cardinality `m`
(totalized via `.toNat` at `⊤`). -/
def leastCollectedPhaseStart (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (m : ℕ) : ℕ :=
  (leastCollectedPhaseStartENat N pick ω m).toNat

/-- Definitional unfolding of `leastCollectedPhaseStart`. -/
theorem leastCollectedPhaseStart_def (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (m : ℕ) :
    leastCollectedPhaseStart N pick ω m = (leastCollectedPhaseStartENat N pick ω m).toNat :=
  rfl

/-- Waiting time $Y_{j,N}$ spent in phase $j$ (when $j$ coupon types are still missing, i.e.
trials needed to advance from $N - j$ to $N - j + 1$ collected coupon types). -/
def leastCollectedPhaseTime (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (j : ℕ) : ℕ :=
  leastCollectedPhaseStart N pick ω (N - j + 1) - leastCollectedPhaseStart N pick ω (N - j)

/-- Definitional unfolding of `leastCollectedPhaseTime`. -/
theorem leastCollectedPhaseTime_def (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (j : ℕ) :
    leastCollectedPhaseTime N pick ω j =
      leastCollectedPhaseStart N pick ω (N - j + 1) - leastCollectedPhaseStart N pick ω (N - j) :=
  rfl

private lemma sInf_natCast_eq_top_iff (P : ℕ → Prop) :
    sInf {k : ℕ∞ | ∃ t : ℕ, k = (t : ℕ∞) ∧ P t} = ⊤ ↔ ∀ t : ℕ, ¬ P t := by
  rw [eq_top_iff]
  refine ⟨fun h t ht ↦ ENat.natCast_ne_top t (top_le_iff.mp (h.trans (sInf_le ⟨t, rfl, ht⟩))),
    fun h ↦ le_sInf fun _ ⟨t, _, ht⟩ ↦ False.elim (h t ht)⟩

private lemma sInf_natCast_eq_coe_iff (P : ℕ → Prop) (k : ℕ) :
    sInf {x : ℕ∞ | ∃ t : ℕ, x = (t : ℕ∞) ∧ P t} = (k : ℕ∞) ↔ P k ∧ ∀ t < k, ¬ P t := by
  set S : Set ℕ∞ := {x : ℕ∞ | ∃ t : ℕ, x = (t : ℕ∞) ∧ P t}
  constructor
  · intro h
    have hlt : ∀ t < k, ¬ P t := fun t ht hPt ↦ by
      have hmem : (t : ℕ∞) ∈ S := ⟨t, rfl, hPt⟩
      have : k ≤ t := Nat.cast_le.mp (h ▸ sInf_le hmem)
      omega
    refine ⟨?_, hlt⟩
    by_contra hPk
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ sInf S := by
      refine le_sInf ?_
      rintro _ ⟨t, rfl, hPt⟩
      have htk : ¬ (t < k) := fun hlt' ↦ hlt t hlt' hPt
      have hne : t ≠ k := fun heq ↦ hPk (heq ▸ hPt)
      exact Nat.cast_le.mpr (by omega)
    have : k + 1 ≤ k := Nat.cast_le.mp (h ▸ hge)
    omega
  · rintro ⟨hPk, hlt⟩
    have hmem : (k : ℕ∞) ∈ S := ⟨k, rfl, hPk⟩
    refine le_antisymm (sInf_le hmem) (le_sInf ?_)
    rintro _ ⟨t, rfl, hPt⟩
    exact Nat.cast_le.mpr (not_lt.mp fun ht ↦ hlt t ht hPt)

@[simp, grind =]
theorem leastCollectedPhaseStartENat_zero (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    leastCollectedPhaseStartENat N pick ω 0 = 0 := by
  rw [leastCollectedPhaseStartENat_def]
  exact (sInf_natCast_eq_coe_iff _ 0).mpr ⟨by simp, fun _ ht ↦ by omega⟩

@[simp, grind =]
theorem leastCollectedPhaseStart_zero (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    leastCollectedPhaseStart N pick ω 0 = 0 := by
  simp [leastCollectedPhaseStart_def]

@[simp]
theorem leastCollectedPhaseStartENat_self (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    leastCollectedPhaseStartENat N pick ω N = leastCollectedTimeENat N pick ω := by
  rw [leastCollectedPhaseStartENat_def, leastCollectedTimeENat_def]
  have hcard : ∀ S : Finset (Fin N), S.card = N ↔ S = Finset.univ := fun S ↦ by
    simpa [Fintype.card_fin] using Finset.card_eq_iff_eq_univ (s := S)
  simp_rw [hcard]

@[simp]
theorem leastCollectedPhaseStart_self (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    leastCollectedPhaseStart N pick ω N = leastCollectedTime N pick ω := by
  rw [leastCollectedPhaseStart_def, leastCollectedTime_def, leastCollectedPhaseStartENat_self]

/-- Measurability of `leastCollectedPhaseStartENat N pick · m`. -/
@[fun_prop]
theorem measurable_leastCollectedPhaseStartENat (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) (m : ℕ) :
    Measurable (fun ω : ℕ → Finset (Fin N) ↦ leastCollectedPhaseStartENat N pick ω m) := by
  have hcard : ∀ t : ℕ, Measurable (fun ω : ℕ → Finset (Fin N) ↦
      (leastCollectedSet N pick ω t).card) :=
    fun t ↦ (Measurable.of_discrete (f := Finset.card)).comp (measurable_leastCollectedSet N pick t)
  refine measurable_to_countable' fun z ↦ ?_
  cases z with
  | top =>
    have heq : (fun ω ↦ leastCollectedPhaseStartENat N pick ω m) ⁻¹' {⊤} =
        ⋂ t : ℕ, {ω : ℕ → Finset (Fin N) | (leastCollectedSet N pick ω t).card ≠ m} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        leastCollectedPhaseStartENat_def, sInf_natCast_eq_top_iff]
    rw [heq]
    exact MeasurableSet.iInter fun t ↦ ((hcard t) (MeasurableSet.singleton m)).compl
  | coe k =>
    have heq : (fun ω ↦ leastCollectedPhaseStartENat N pick ω m) ⁻¹' {(k : ℕ∞)} =
        {ω : ℕ → Finset (Fin N) | (leastCollectedSet N pick ω k).card = m} ∩
          ⋂ t ∈ Finset.range k,
            {ω : ℕ → Finset (Fin N) | (leastCollectedSet N pick ω t).card ≠ m} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_range, leastCollectedPhaseStartENat_def,
        sInf_natCast_eq_coe_iff]
    rw [heq]
    refine MeasurableSet.inter ((hcard k) (MeasurableSet.singleton m))
      (MeasurableSet.biInter (Finset.range k).countable_toSet fun t _ ↦
        ((hcard t) (MeasurableSet.singleton m)).compl)

/-- Measurability of `leastCollectedPhaseStart N pick · m`. -/
@[fun_prop]
theorem measurable_leastCollectedPhaseStart (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) (m : ℕ) :
    Measurable (fun ω : ℕ → Finset (Fin N) ↦ leastCollectedPhaseStart N pick ω m) :=
  (Measurable.of_discrete (f := ENat.toNat)).comp
    (measurable_leastCollectedPhaseStartENat N pick m)

/-- Measurability of `leastCollectedPhaseTime N pick · j`. -/
@[fun_prop]
theorem measurable_leastCollectedPhaseTime (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) (j : ℕ) :
    Measurable (fun ω : ℕ → Finset (Fin N) ↦ leastCollectedPhaseTime N pick ω j) :=
  (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 - p.2)).comp
    ((measurable_leastCollectedPhaseStart N pick (N - j + 1)).prodMk
      (measurable_leastCollectedPhaseStart N pick (N - j)))

/-- Under `drawProcessMeasure N d` (`d ≤ N`), almost every trajectory consists of draws of
cardinality `d` at every step. -/
theorem ae_card_eq_drawProcessMeasure {N d : ℕ} (hdN : d ≤ N) :
    ∀ᵐ ω ∂(drawProcessMeasure N d), ∀ t : ℕ, (ω t).card = d := by
  have hprob_u : ∀ _ : ℕ, IsProbabilityMeasure (uniformDrawMeasure N d) :=
    fun _ ↦ isProbabilityMeasure_uniformDrawMeasure hdN
  rw [ae_all_iff]; intro t; rw [ae_iff]
  have hpres : (drawProcessMeasure N d).map (fun ω ↦ ω t) = uniformDrawMeasure N d := by
    rw [drawProcessMeasure_def]
    exact Measure.infinitePi_map_eval (hμ := hprob_u) (fun _ : ℕ ↦ uniformDrawMeasure N d) t
  have hpre : {ω : ℕ → Finset (Fin N) | ¬ (ω t).card = d} =
      (fun ω : ℕ → Finset (Fin N) ↦ ω t) ⁻¹' {S : Finset (Fin N) | S.card ≠ d} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete, hpres,
    uniformDrawMeasure_def, Measure.uniformOfFinset_apply]
  simp

private lemma card_leastCollectedSet_succ_of_not_subset {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (ω : ℕ → Finset (Fin N)) (k : ℕ)
    (hnsub : ¬ (ω k ⊆ leastCollectedSet N pick ω k)) :
    (leastCollectedSet N pick ω (k + 1)).card = (leastCollectedSet N pick ω k).card + 1 := by
  obtain ⟨p, _, hp_nmem, heq⟩ := leastCollectedSet_succ_of_not_subset pick ω k hnsub
  rw [heq, Finset.card_insert_of_notMem hp_nmem]

private lemma card_leastCollectedSet_succ_le {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    (leastCollectedSet N pick ω (k + 1)).card ≤ (leastCollectedSet N pick ω k).card + 1 := by
  by_cases hsub : ω k ⊆ leastCollectedSet N pick ω k
  · rw [leastCollectedSet_succ_of_subset pick ω k hsub]; omega
  · rw [card_leastCollectedSet_succ_of_not_subset pick ω k hsub]

private lemma exists_card_leastCollectedSet_eq {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (ω : ℕ → Finset (Fin N)) :
    ∀ {K m : ℕ}, m ≤ (leastCollectedSet N pick ω K).card →
      ∃ t ≤ K, (leastCollectedSet N pick ω t).card = m
  | 0, m, hm => by
    simp only [leastCollectedSet_zero, Finset.card_empty, Nat.le_zero] at hm
    exact ⟨0, le_rfl, by simp [hm]⟩
  | K + 1, m, hm => by
    by_cases hmK : m ≤ (leastCollectedSet N pick ω K).card
    · obtain ⟨t, htK, hcard⟩ := exists_card_leastCollectedSet_eq pick ω hmK
      exact ⟨t, Nat.le_succ_of_le htK, hcard⟩
    · have hle := card_leastCollectedSet_succ_le pick ω K
      exact ⟨K + 1, le_rfl, by omega⟩

private lemma leastCollectedPhaseStartENat_ne_top_of_time_ne_top {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] {ω : ℕ → Finset (Fin N)}
    (hfin : leastCollectedTimeENat N pick ω ≠ ⊤) {m : ℕ} (hm : m ≤ N) :
    leastCollectedPhaseStartENat N pick ω m ≠ ⊤ := by
  set T := leastCollectedTime N pick ω
  have hT_coe : leastCollectedTimeENat N pick ω = (T : ℕ∞) := (ENat.natCast_toNat hfin).symm
  have huniv : leastCollectedSet N pick ω T = Finset.univ :=
    (leastCollectedTimeENat_le_natCast_iff N pick ω T).mp hT_coe.le
  have hcardT : (leastCollectedSet N pick ω T).card = N := by simp [huniv]
  obtain ⟨t, _, ht_eq⟩ := exists_card_leastCollectedSet_eq pick ω (hcardT ▸ hm)
  exact fun htop ↦ ((sInf_natCast_eq_top_iff _).mp htop) t ht_eq

private lemma card_leastCollectedSet_phaseStart {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    {ω : ℕ → Finset (Fin N)} {m : ℕ}
    (hfin : leastCollectedPhaseStartENat N pick ω m ≠ ⊤) :
    (leastCollectedSet N pick ω (leastCollectedPhaseStart N pick ω m)).card = m := by
  have hcoe : leastCollectedPhaseStartENat N pick ω m =
      (leastCollectedPhaseStart N pick ω m : ℕ∞) := by
    rw [leastCollectedPhaseStart_def, ENat.natCast_toNat hfin]
  exact ((sInf_natCast_eq_coe_iff _ _).mp hcoe).1

private lemma leastCollectedPhaseStart_strictMono {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] {ω : ℕ → Finset (Fin N)}
    (hfin : leastCollectedTimeENat N pick ω ≠ ⊤) {m : ℕ} (hm : m < N) :
    leastCollectedPhaseStart N pick ω m < leastCollectedPhaseStart N pick ω (m + 1) := by
  have hfin0 := leastCollectedPhaseStartENat_ne_top_of_time_ne_top pick hfin hm.le
  have hfin1 := leastCollectedPhaseStartENat_ne_top_of_time_ne_top pick hfin
    (by omega : m + 1 ≤ N)
  have hc0 := card_leastCollectedSet_phaseStart pick hfin0
  have hc1 := card_leastCollectedSet_phaseStart pick hfin1
  by_contra hle
  push Not at hle
  have hmono := Finset.card_le_card (leastCollectedSet_mono N pick ω hle)
  omega

/-- On any trajectory `ω` collecting all `N` coupons (`leastCollectedTimeENat N pick ω ≠ ⊤`),
each phase waiting time `leastCollectedPhaseTime N pick ω j` (`1 ≤ j ≤ N`) is at least `1`. -/
theorem one_le_leastCollectedPhaseTime {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] {ω : ℕ → Finset (Fin N)}
    (hfin : leastCollectedTimeENat N pick ω ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    1 ≤ leastCollectedPhaseTime N pick ω j := by
  rw [leastCollectedPhaseTime_def]
  have hlt := leastCollectedPhaseStart_strictMono pick hfin (by omega : N - j < N)
  omega

private lemma le_of_forall_lt_le_succ (f : ℕ → ℕ) :
    ∀ K : ℕ, (∀ m < K, f m ≤ f (m + 1)) → f 0 ≤ f K
  | 0, _ => le_rfl
  | K + 1, h => (le_of_forall_lt_le_succ f K fun m hm ↦ h m (by omega)).trans (h K (by omega))

private lemma sum_range_sub_of_monotone (f : ℕ → ℕ) :
    ∀ K : ℕ, (∀ m < K, f m ≤ f (m + 1)) →
      ∑ m ∈ Finset.range K, (f (m + 1) - f m) = f K - f 0
  | 0, _ => by simp
  | K + 1, hmono => by
    have hmK : ∀ m < K, f m ≤ f (m + 1) := fun m hm ↦ hmono m (by omega)
    rw [Finset.sum_range_succ, sum_range_sub_of_monotone f K hmK]
    have h0K := le_of_forall_lt_le_succ f K hmK
    have hKK1 := hmono K (by omega)
    omega

/-- Pathwise phase decomposition $T_{N,1} = \sum_{j=1}^N Y_{j,N}$ on any trajectory collecting
all `N` coupons (`leastCollectedTimeENat N pick ω ≠ ⊤`). -/
theorem leastCollectedTime_eq_sum_phaseTime {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] {ω : ℕ → Finset (Fin N)}
    (hfin : leastCollectedTimeENat N pick ω ≠ ⊤) :
    leastCollectedTime N pick ω = ∑ j ∈ Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j := by
  have hbij : ∑ j ∈ Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j =
      ∑ m ∈ Finset.range N,
        (leastCollectedPhaseStart N pick ω (m + 1) - leastCollectedPhaseStart N pick ω m) := by
    refine Finset.sum_nbij' (fun j ↦ N - j) (fun m ↦ N - m)
      (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_)
      (fun _ _ ↦ leastCollectedPhaseTime_def _ _ _ _)
    · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hj; omega
    · rw [Finset.mem_range] at hm; omega
  rw [hbij, sum_range_sub_of_monotone (leastCollectedPhaseStart N pick ω) N
    (fun m hm ↦ (leastCollectedPhaseStart_strictMono pick hfin hm).le),
    leastCollectedPhaseStart_self, leastCollectedPhaseStart_zero, Nat.sub_zero]

/-! ### 3. Elementary Fiber Counting and Exact Joint Cylinder Distribution -/

private def suppCount {N : ℕ} (c : Fin N → ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x ↦ 0 < c x

private lemma leastCollectedSet_eq_suppCount (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    leastCollectedSet N pick ω k = suppCount (leastCollectedCounts N pick ω k) :=
  rfl

private lemma suppCount_leastCollectedStep_of_subset {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [hpick : IsLeastCollectedPicker N pick] (c : Fin N → ℕ) {S : Finset (Fin N)}
    (hsub : S ⊆ suppCount c) :
    suppCount (leastCollectedStep N pick c S) = suppCount c := by
  ext x
  simp only [suppCount, Finset.mem_filter, Finset.mem_univ, true_and, leastCollectedStep_def]
  split_ifs with hS
  · set p := pick c S hS
    have hp_mem : p ∈ suppCount c := hsub (hpick.mem c S hS)
    simp only [suppCount, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
    by_cases hxp : x = p
    · subst hxp; simp [hp_mem]
    · simp [hxp]
  · simp

private lemma card_suppCount_leastCollectedStep_of_not_subset {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [hpick : IsLeastCollectedPicker N pick] (c : Fin N → ℕ) {S : Finset (Fin N)}
    (hnsub : ¬ (S ⊆ suppCount c)) :
    (suppCount (leastCollectedStep N pick c S)).card = (suppCount c).card + 1 := by
  obtain ⟨y, hy_mem, hy_nmem⟩ := Finset.not_subset.mp hnsub
  have hS : S.Nonempty := ⟨y, hy_mem⟩
  set p := pick c S hS
  have hy_zero : c y = 0 := by
    by_contra hy_pos
    exact hy_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Nat.pos_of_ne_zero hy_pos⟩)
  have hp_le : c p ≤ c y := hpick.le_of_mem c S hS hy_mem
  have hp_nmem : p ∉ suppCount c := by
    simp only [suppCount, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have heq : suppCount (leastCollectedStep N pick c S) = insert p (suppCount c) := by
    ext x
    simp only [suppCount, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      leastCollectedStep_def, dite_true, hS]
    by_cases hxp : x = p
    · subst hxp; simp [p]
    · simp [p, hxp]
  rw [heq, Finset.card_insert_of_notMem hp_nmem]

private def leastCollectedCountsFrom (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (c : Fin N → ℕ) (ω : ℕ → Finset (Fin N)) : ℕ → Fin N → ℕ
  | 0 => c
  | k + 1 => leastCollectedStep N pick (leastCollectedCountsFrom N pick c ω k) (ω k)

private lemma leastCollectedCountsFrom_zero_init (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    leastCollectedCountsFrom N pick 0 ω k = leastCollectedCounts N pick ω k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [leastCollectedCountsFrom, leastCollectedCounts_succ, ih]

private lemma leastCollectedCountsFrom_add (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (c : Fin N → ℕ) (ω : ℕ → Finset (Fin N)) (a b : ℕ) :
    leastCollectedCountsFrom N pick c ω (a + b) =
      leastCollectedCountsFrom N pick (leastCollectedCountsFrom N pick c ω a)
        (fun t ↦ ω (t + a)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, leastCollectedCountsFrom, ih, leastCollectedCountsFrom, Nat.add_comm b a]

private lemma leastCollectedCountsFrom_succ_shift (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (c : Fin N → ℕ) (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    leastCollectedCountsFrom N pick c ω (k + 1) =
      leastCollectedCountsFrom N pick (leastCollectedStep N pick c (ω 0))
        (fun t ↦ ω (t + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [leastCollectedCountsFrom, ih]; rfl

/-- Boolean schedule-following check on finite words `v : Fin bs.length → Finset (Fin N)`. -/
private def followsScheduleB (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (c : Fin N → ℕ) : ∀ (bs : List Bool), (Fin bs.length → Finset (Fin N)) → Bool
  | [], _ => true
  | b :: bs, v =>
    (if b then !decide (v 0 ⊆ suppCount c) else decide (v 0 ⊆ suppCount c)) &&
      followsScheduleB N pick (leastCollectedStep N pick c (v 0)) bs (Fin.tail v)

/-- Schedule-following predicate on infinite trajectories `ω : ℕ → Finset (Fin N)`. -/
private def followsScheduleTraj (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (c : Fin N → ℕ) : List Bool → (ℕ → Finset (Fin N)) → Prop
  | [], _ => True
  | b :: bs, ω =>
    (if b then ¬ (ω 0 ⊆ suppCount c) else ω 0 ⊆ suppCount c) ∧
      followsScheduleTraj N pick (leastCollectedStep N pick c (ω 0)) bs (fun t ↦ ω (t + 1))

private lemma followsScheduleTraj_iff_followsScheduleB (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) :
    ∀ (bs : List Bool) (c : Fin N → ℕ) (ω : ℕ → Finset (Fin N)),
      followsScheduleTraj N pick c bs ω ↔
        followsScheduleB N pick c bs (fun i : Fin bs.length ↦ ω i) = true
  | [], _, _ => by simp [followsScheduleTraj, followsScheduleB]
  | b :: bs, c, ω => by
    simp only [followsScheduleTraj, followsScheduleB, Bool.and_eq_true]
    refine and_congr ?_ (followsScheduleTraj_iff_followsScheduleB N pick bs _ (fun t ↦ ω (t + 1)))
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero]
      exact decide_eq_true_iff.symm
    · simp only [↓reduceIte, Bool.not_eq_true', Fin.val_zero]
      exact decide_eq_false_iff_not.symm

private lemma followsScheduleTraj_append (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) :
    ∀ (bs₁ bs₂ : List Bool) (c : Fin N → ℕ) (ω : ℕ → Finset (Fin N)),
      followsScheduleTraj N pick c (bs₁ ++ bs₂) ω ↔
        followsScheduleTraj N pick c bs₁ ω ∧
          followsScheduleTraj N pick (leastCollectedCountsFrom N pick c ω bs₁.length) bs₂
            (fun t ↦ ω (t + bs₁.length))
  | [], bs₂, c, ω => by simp [followsScheduleTraj, leastCollectedCountsFrom]
  | b :: bs₁, bs₂, c, ω => by
    simp only [List.cons_append, followsScheduleTraj, List.length_cons]
    rw [followsScheduleTraj_append N pick bs₁ bs₂, ← leastCollectedCountsFrom_succ_shift]
    have hfun : (fun t ↦ ω (t + bs₁.length + 1)) = (fun t ↦ ω (t + (bs₁.length + 1))) :=
      funext fun t ↦ congrArg ω (Nat.add_assoc t bs₁.length 1)
    rw [hfun, and_assoc]

/-- Exact fiber count for `followsScheduleB` over `Fin bs.length → drawFinset N d`. -/
private def countScheduleList (N d : ℕ) : ℕ → List Bool → ℕ
  | _, [] => 1
  | m, b :: bs =>
    if b then
      (N.choose d - m.choose d) * countScheduleList N d (m + 1) bs
    else
      m.choose d * countScheduleList N d m bs

private lemma card_drawFinset_filter_subset {N d : ℕ} (T : Finset (Fin N)) :
    ((drawFinset N d).filter fun S ↦ decide (S ⊆ T) = true).card = T.card.choose d := by
  have heq : ((drawFinset N d).filter fun S ↦ decide (S ⊆ T) = true) = T.powersetCard d := by
    ext S; simp [drawFinset_def, Finset.mem_powersetCard, and_comm]
  rw [heq, Finset.card_powersetCard]

private lemma card_drawFinset_filter_not_subset {N d : ℕ} (T : Finset (Fin N)) :
    ((drawFinset N d).filter fun S ↦ (!decide (S ⊆ T)) = true).card =
      N.choose d - T.card.choose d := by
  have hsub : T.powersetCard d ⊆ drawFinset N d := fun S hS ↦ by
    simp [drawFinset_def, (Finset.mem_powersetCard.mp hS).2]
  have heq : ((drawFinset N d).filter fun S ↦ (!decide (S ⊆ T)) = true) =
      drawFinset N d \ T.powersetCard d := by
    ext S; simp [drawFinset_def, Finset.mem_powersetCard]; tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, card_drawFinset, Finset.card_powersetCard]

private lemma card_filter_followsScheduleB_eq {N : ℕ} (d : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (bs : List Bool) :
    ∀ c : Fin N → ℕ,
      ((Fintype.piFinset fun _ : Fin bs.length ↦ drawFinset N d).filter
        fun v ↦ followsScheduleB N pick c bs v = true).card =
      countScheduleList N d (suppCount c).card bs := by
  induction bs with
  | nil =>
    intro c
    have htrue : ((Fintype.piFinset fun _ : Fin [].length ↦ drawFinset N d).filter
        fun v ↦ followsScheduleB N pick c [] v = true) =
        Fintype.piFinset fun _ : Fin 0 ↦ drawFinset N d := by
      ext v; simp [followsScheduleB]
    rw [htrue, Fintype.card_piFinset, countScheduleList]
    simp
  | cons b bs ih =>
    intro c
    set b0 : Finset (Fin N) → Bool :=
      fun S ↦ if b then !decide (S ⊆ suppCount c) else decide (S ⊆ suppCount c)
    set valid0 := (drawFinset N d).filter fun S ↦ b0 S = true
    set tailBox := Fintype.piFinset fun _ : Fin bs.length ↦ drawFinset N d
    have hbij :
        ((Fintype.piFinset fun _ : Fin (b :: bs).length ↦ drawFinset N d).filter
          fun v ↦ followsScheduleB N pick c (b :: bs) v = true).card =
        (valid0.sigma fun S ↦
          tailBox.filter fun w ↦
            followsScheduleB N pick (leastCollectedStep N pick c S) bs w = true).card := by
      refine Finset.card_bij (fun v _ ↦ ⟨v 0, Fin.tail v⟩) (fun v hv ↦ ?_)
        (fun v₁ _ v₂ _ heq ↦ ?_) (fun ⟨S, w⟩ hSw ↦ ?_)
      · rw [Finset.mem_filter] at hv
        have hv1 := Fintype.mem_piFinset.mp hv.1
        have hv2 : b0 (v 0) = true ∧
            followsScheduleB N pick (leastCollectedStep N pick c (v 0)) bs
              (Fin.tail v) = true := by
          simpa [followsScheduleB, b0] using hv.2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hv1 0, hv2.1⟩,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hv1 i.succ, hv2.2⟩⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, heq.1, heq.2]
      · obtain ⟨hS, hw⟩ := Finset.mem_sigma.mp hSw
        obtain ⟨hS_mem, hS_ok⟩ := Finset.mem_filter.mp hS
        obtain ⟨hw_mem, hw_ok⟩ := Finset.mem_filter.mp hw
        refine ⟨Fin.cons S w, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Fin.cases hS_mem (fun j ↦ Fintype.mem_piFinset.mp hw_mem j) i, ?_⟩, by simp⟩
        simp [followsScheduleB, b0, hS_ok, hw_ok]
    rw [hbij, Finset.card_sigma, countScheduleList]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hconst : ∀ S ∈ valid0,
          (tailBox.filter fun w ↦
            followsScheduleB N pick (leastCollectedStep N pick c S) bs w = true).card =
            countScheduleList N d (suppCount c).card bs := by
        intro S hS
        have hsub : S ⊆ suppCount c := by simpa [valid0, b0] using (Finset.mem_filter.mp hS).2
        have hih := ih (leastCollectedStep N pick c S)
        rwa [suppCount_leastCollectedStep_of_subset pick c hsub] at hih
      have hv0 : valid0 = (drawFinset N d).filter fun S ↦ decide (S ⊆ suppCount c) = true := rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hv0,
        card_drawFinset_filter_subset]
    · simp only [↓reduceIte]
      have hconst : ∀ S ∈ valid0,
          (tailBox.filter fun w ↦
            followsScheduleB N pick (leastCollectedStep N pick c S) bs w = true).card =
            countScheduleList N d ((suppCount c).card + 1) bs := by
        intro S hS
        have hnsub : ¬ (S ⊆ suppCount c) := by simpa [valid0, b0] using (Finset.mem_filter.mp hS).2
        have hih := ih (leastCollectedStep N pick c S)
        rwa [card_suppCount_leastCollectedStep_of_not_subset pick c hnsub] at hih
      have hv0 : valid0 = (drawFinset N d).filter fun S ↦ (!decide (S ⊆ suppCount c)) = true := rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hv0,
        card_drawFinset_filter_not_subset]

private lemma countScheduleList_replicate_false_append (N d m : ℕ) :
    ∀ (k : ℕ) (rest : List Bool),
      countScheduleList N d m (List.replicate k false ++ rest) =
        (m.choose d) ^ k * countScheduleList N d m rest
  | 0, rest => by simp
  | k + 1, rest => by
    rw [List.replicate_succ, List.cons_append, countScheduleList]
    simp only [Bool.false_eq_true, ↓reduceIte,
      countScheduleList_replicate_false_append N d m k rest, pow_succ]
    ring

private def phaseSched (r : ℕ) : List Bool :=
  List.replicate (r - 1) false ++ [true]

private lemma length_phaseSched {r : ℕ} (hr : 1 ≤ r) : (phaseSched r).length = r := by
  simp only [phaseSched, List.length_append, List.length_replicate, List.length_singleton]; omega

private def fullSched (w : ℕ → ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => fullSched w k ++ phaseSched (w k)

private lemma length_fullSched (w : ℕ → ℕ) :
    ∀ {k : ℕ}, (∀ m < k, 1 ≤ w m) → (fullSched w k).length = ∑ m ∈ Finset.range k, w m
  | 0, _ => by simp [fullSched]
  | k + 1, hw => by
    rw [fullSched, List.length_append, length_fullSched w (fun m hm ↦ hw m (by omega)),
      length_phaseSched (hw k (by omega)), Finset.sum_range_succ]

private lemma countScheduleList_append_phaseSched (N d : ℕ) :
    ∀ (bs : List Bool) (m r : ℕ),
      countScheduleList N d m (bs ++ phaseSched r) =
        countScheduleList N d m bs *
          ((m + bs.count true).choose d ^ (r - 1) *
            (N.choose d - (m + bs.count true).choose d))
  | [], m, r => by
    simp only [List.nil_append, countScheduleList, one_mul, List.count_nil, add_zero, phaseSched]
    rw [countScheduleList_replicate_false_append, countScheduleList]
    simp [countScheduleList]
  | b :: bs, m, r => by
    rw [List.cons_append, countScheduleList, countScheduleList]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.count_cons, beq_iff_eq, add_zero]
      rw [countScheduleList_append_phaseSched N d bs m r, mul_assoc]
    · simp only [↓reduceIte, List.count_cons, beq_self_eq_true]
      rw [countScheduleList_append_phaseSched N d bs (m + 1) r]
      have hadd : m + 1 + bs.count true = m + (bs.count true + 1) := by omega
      rw [hadd, mul_assoc]

private lemma count_true_phaseSched (r : ℕ) : (phaseSched r).count true = 1 := by
  simp [phaseSched, List.count_replicate]

private lemma count_true_fullSched (w : ℕ → ℕ) :
    ∀ k : ℕ, (fullSched w k).count true = k
  | 0 => rfl
  | k + 1 => by rw [fullSched, List.count_append, count_true_fullSched w k, count_true_phaseSched]

private lemma countScheduleList_fullSched (N d : ℕ) (w : ℕ → ℕ) :
    ∀ k : ℕ, countScheduleList N d 0 (fullSched w k) =
      ∏ m ∈ Finset.range k, (m.choose d ^ (w m - 1) * (N.choose d - m.choose d))
  | 0 => by simp [fullSched, countScheduleList]
  | k + 1 => by
    rw [fullSched, countScheduleList_append_phaseSched, countScheduleList_fullSched N d w k,
      count_true_fullSched, zero_add, Finset.prod_range_succ]

private lemma followsScheduleTraj_replicate_false (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) (k : ℕ) :
    ∀ (c : Fin N → ℕ) (ω : ℕ → Finset (Fin N)),
      followsScheduleTraj N pick c (List.replicate k false) ω ↔
        ∀ i < k, ω i ⊆ suppCount (leastCollectedCountsFrom N pick c ω i) := by
  induction k with
  | zero => intro _ _; simp [followsScheduleTraj]
  | succ k ih =>
    intro c ω
    rw [List.replicate_succ, followsScheduleTraj]
    simp only [Bool.false_eq_true, ↓reduceIte, ih]
    constructor
    · rintro ⟨h0, htail⟩ i hi
      cases i with
      | zero => simpa [leastCollectedCountsFrom] using h0
      | succ i => rw [leastCollectedCountsFrom_succ_shift]; exact htail i (by omega)
    · intro h
      have h0 : ω 0 ⊆ suppCount c := by simpa [leastCollectedCountsFrom] using h 0 (by omega)
      refine ⟨h0, fun i hi ↦ ?_⟩
      rw [← leastCollectedCountsFrom_succ_shift]; exact h (i + 1) (by omega)

private lemma followsScheduleTraj_phaseSched_iff (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    {r : ℕ} (S₀ : ℕ) (ω : ℕ → Finset (Fin N)) :
    followsScheduleTraj N pick (leastCollectedCounts N pick ω S₀) (phaseSched r)
        (fun t ↦ ω (t + S₀)) ↔
      (∀ i < r - 1, ω (S₀ + i) ⊆ leastCollectedSet N pick ω (S₀ + i)) ∧
        ¬ (ω (S₀ + (r - 1)) ⊆ leastCollectedSet N pick ω (S₀ + (r - 1))) := by
  rw [phaseSched, followsScheduleTraj_append, followsScheduleTraj_replicate_false]
  simp only [List.length_replicate, followsScheduleTraj, ↓reduceIte, and_true]
  have h1 : ∀ i : ℕ,
      leastCollectedCountsFrom N pick (leastCollectedCounts N pick ω S₀) (fun t ↦ ω (t + S₀)) i =
        leastCollectedCounts N pick ω (S₀ + i) := fun i ↦ by
    rw [← leastCollectedCountsFrom_zero_init N pick ω S₀,
      ← leastCollectedCountsFrom_add N pick 0 ω S₀ i, leastCollectedCountsFrom_zero_init]
  refine and_congr (forall₂_congr fun i _ ↦ ?_) ?_
  · rw [h1 i, Nat.add_comm i S₀, leastCollectedSet_eq_suppCount]
  · have hidx : 0 + (r - 1) + S₀ = S₀ + (r - 1) := by omega
    rw [h1 (r - 1), hidx, leastCollectedSet_eq_suppCount]

private lemma card_leastCollectedSet_const_of_forall_subset {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (ω : ℕ → Finset (Fin N)) (S₀ : ℕ) {n : ℕ} :
    (∀ i < n, ω (S₀ + i) ⊆ leastCollectedSet N pick ω (S₀ + i)) →
      ∀ j ≤ n, leastCollectedSet N pick ω (S₀ + j) = leastCollectedSet N pick ω S₀ := by
  induction n with
  | zero => intro _ j hj; simp [Nat.le_zero.mp hj]
  | succ n ih =>
    intro hsub j hj
    rcases Nat.of_le_succ hj with hj' | rfl
    · exact ih (fun i hi ↦ hsub i (by omega)) j hj'
    · have hsn : S₀ + (n + 1) = (S₀ + n) + 1 := by omega
      rw [hsn, leastCollectedSet_succ_of_subset pick ω (S₀ + n) (hsub n (Nat.lt_succ_self n))]
      exact ih (fun i hi ↦ hsub i (by omega)) n le_rfl

private lemma followsScheduleTraj_fullSched_iff (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (w : ℕ → ℕ) (ω : ℕ → Finset (Fin N)) {k : ℕ} :
    (∀ m < k, 1 ≤ w m) →
      (followsScheduleTraj N pick 0 (fullSched w k) ω ↔
        ∀ m ≤ k, leastCollectedPhaseStartENat N pick ω m =
          ((∑ i ∈ Finset.range m, w i : ℕ) : ℕ∞)) := by
  induction k with
  | zero =>
    intro _
    simp only [fullSched, followsScheduleTraj, Nat.le_zero, forall_eq, Finset.range_zero,
      Finset.sum_empty, Nat.cast_zero, leastCollectedPhaseStartENat_zero]
  | succ k ih =>
    intro hw
    have hwk : ∀ m < k, 1 ≤ w m := fun m hm ↦ hw m (by omega)
    have hr : 1 ≤ w k := hw k (by omega)
    set S₀ := ∑ i ∈ Finset.range k, w i
    rw [fullSched, followsScheduleTraj_append, ih hwk, length_fullSched w hwk,
      leastCollectedCountsFrom_zero_init, followsScheduleTraj_phaseSched_iff N pick S₀ ω]
    constructor
    · rintro ⟨hprev, hfail, hsucc⟩ m hm
      rcases Nat.of_le_succ hm with hm' | rfl
      · exact hprev m hm'
      · have hcard_S0 : (leastCollectedSet N pick ω S₀).card = k :=
          ((sInf_natCast_eq_coe_iff _ S₀).mp (hprev k le_rfl)).1
        have hstay := card_leastCollectedSet_const_of_forall_subset pick ω S₀ hfail
        have hcard_end : (leastCollectedSet N pick ω (S₀ + w k)).card = k + 1 := by
          have hlast_eq : S₀ + (w k - 1) + 1 = S₀ + w k := by omega
          rw [← hlast_eq, card_leastCollectedSet_succ_of_not_subset pick ω _ hsucc,
            hstay (w k - 1) le_rfl, hcard_S0]
        rw [Finset.sum_range_succ, leastCollectedPhaseStartENat_def, sInf_natCast_eq_coe_iff]
        refine ⟨hcard_end, fun t ht ↦ ?_⟩
        by_cases htS : t ≤ S₀
        · have hle := Finset.card_le_card (leastCollectedSet_mono N pick ω htS); omega
        · have hct : (leastCollectedSet N pick ω t).card = k := by
            have ht_eq : S₀ + (t - S₀) = t := by omega
            rw [← ht_eq, hstay (t - S₀) (by omega), hcard_S0]
          omega
    · intro hall
      have hprev : ∀ m ≤ k, leastCollectedPhaseStartENat N pick ω m =
          ((∑ i ∈ Finset.range m, w i : ℕ) : ℕ∞) := fun m hm ↦ hall m (Nat.le_succ_of_le hm)
      refine ⟨hprev, ?_⟩
      have hk1_start := hall (k + 1) le_rfl
      rw [Finset.sum_range_succ] at hk1_start
      have hcard_S0 : (leastCollectedSet N pick ω S₀).card = k :=
        ((sInf_natCast_eq_coe_iff _ S₀).mp (hprev k le_rfl)).1
      obtain ⟨hcard_end, hlt_end⟩ := (sInf_natCast_eq_coe_iff _ (S₀ + w k)).mp hk1_start
      have hcard_mid : ∀ j ≤ w k - 1, (leastCollectedSet N pick ω (S₀ + j)).card = k := by
        intro j hj
        have hge : k ≤ (leastCollectedSet N pick ω (S₀ + j)).card := by
          rw [← hcard_S0]
          exact Finset.card_le_card (leastCollectedSet_mono N pick ω (Nat.le_add_right S₀ j))
        by_contra hne
        obtain ⟨s, hs_le, hs_eq⟩ := exists_card_leastCollectedSet_eq pick ω
          (by omega : k + 1 ≤ (leastCollectedSet N pick ω (S₀ + j)).card)
        exact hlt_end s (by omega) hs_eq
      refine ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
      · by_contra hnsub
        have hjump := card_leastCollectedSet_succ_of_not_subset pick ω (S₀ + i) hnsub
        have hc1 := hcard_mid i (by omega)
        have hc2 := hcard_mid (i + 1) (by omega)
        rw [← Nat.add_assoc] at hc2; omega
      · have hstay := leastCollectedSet_succ_of_subset pick ω (S₀ + (w k - 1)) hsub
        have hlast_eq : S₀ + (w k - 1) + 1 = S₀ + w k := by omega
        rw [hlast_eq] at hstay
        have : (leastCollectedSet N pick ω (S₀ + w k)).card = k := by
          rw [hstay, hcard_mid (w k - 1) le_rfl]
        omega

private lemma forall_phaseTime_eq_iff_followsScheduleB {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (y : Finset.Icc 1 N → ℕ) (hy : ∀ j, 1 ≤ y j)
    (ω : ℕ → Finset (Fin N)) :
    let w : ℕ → ℕ := fun m ↦ if hm : m < N then y ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      else 1
    (∀ j : Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j.1 = y j) ↔
      followsScheduleB N pick 0 (fullSched w N) (fun i : Fin (fullSched w N).length ↦ ω i) =
        true := by
  intro w
  have hw : ∀ m < N, 1 ≤ w m := fun m hm ↦ by simp only [w, hm, ↓reduceDIte]; exact hy _
  rw [← followsScheduleTraj_iff_followsScheduleB, followsScheduleTraj_fullSched_iff N pick w ω hw]
  constructor
  · intro hy_eq m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm1
      have hm : m < N := by omega
      have hprev := ih hm.le
      have hprev_nat : leastCollectedPhaseStart N pick ω m = ∑ i ∈ Finset.range m, w i := by
        rw [leastCollectedPhaseStart_def, hprev, ENat.toNat_natCast]
      let j : Finset.Icc 1 N := ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hj_eq := hy_eq j
      have hNj : N - j.1 = m := by dsimp [j]; omega
      rw [leastCollectedPhaseTime_def, hNj, hprev_nat] at hj_eq
      have hwm : w m = y j := dite_eq_left hm
      have hge1 : 1 ≤ y j := hy j
      have hpos_start : 0 < leastCollectedPhaseStart N pick ω (m + 1) := by omega
      have hfin_m1 : leastCollectedPhaseStartENat N pick ω (m + 1) ≠ ⊤ := by
        intro htop
        rw [leastCollectedPhaseStart_def, htop, ENat.toNat_top] at hpos_start
        omega
      have hc_m : (leastCollectedSet N pick ω (∑ i ∈ Finset.range m, w i)).card = m :=
        ((sInf_natCast_eq_coe_iff _ _).mp hprev).1
      have hc_m1 := card_leastCollectedSet_phaseStart pick hfin_m1
      have hgt : ∑ i ∈ Finset.range m, w i < leastCollectedPhaseStart N pick ω (m + 1) := by
        by_contra hle
        push Not at hle
        have hmono := Finset.card_le_card (leastCollectedSet_mono N pick ω hle)
        omega
      have hnat_eq : leastCollectedPhaseStart N pick ω (m + 1) =
          ∑ i ∈ Finset.range (m + 1), w i := by
        rw [Finset.sum_range_succ, hwm]; omega
      rw [← ENat.natCast_toNat hfin_m1, ← leastCollectedPhaseStart_def, hnat_eq]
  · intro hall j
    have hj_mem := Finset.mem_Icc.mp j.2
    have hm : N - j.1 < N := by omega
    have hn1 : leastCollectedPhaseStart N pick ω (N - j.1) =
        ∑ i ∈ Finset.range (N - j.1), w i := by
      rw [leastCollectedPhaseStart_def, hall (N - j.1) hm.le, ENat.toNat_natCast]
    have hn2 : leastCollectedPhaseStart N pick ω (N - j.1 + 1) =
        ∑ i ∈ Finset.range (N - j.1 + 1), w i := by
      rw [leastCollectedPhaseStart_def, hall (N - j.1 + 1) (by omega), ENat.toNat_natCast]
    rw [leastCollectedPhaseTime_def, hn1, hn2, Finset.sum_range_succ, Nat.add_sub_cancel_left]
    simp only [w, hm, ↓reduceDIte]
    congr 1; ext; dsimp; omega

/-- Measure of a finite-prefix event under `drawProcessMeasure N d` via counting on
`Fin M → drawFinset N d`. -/
private lemma measureReal_prefix_event {N d M : ℕ} (hdN : d ≤ N)
    (P : (Fin M → Finset (Fin N)) → Bool) :
    (drawProcessMeasure N d).real
        {ω : ℕ → Finset (Fin N) | P (fun i : Fin M ↦ ω i) = true} =
      (((Fintype.piFinset fun _ : Fin M ↦ drawFinset N d).filter fun v ↦ P v = true).card : ℝ) *
        ((N.choose d : ℝ)⁻¹) ^ M := by
  have hprob_u : ∀ _ : ℕ, IsProbabilityMeasure (uniformDrawMeasure N d) :=
    fun _ ↦ isProbabilityMeasure_uniformDrawMeasure hdN
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  set cyl : (Fin M → Finset (Fin N)) → Set (ℕ → Finset (Fin N)) :=
    fun v ↦ {ω | ∀ i : Fin M, ω i = v i}
  have hcyl_meas : ∀ v : Fin M → Finset (Fin N), MeasurableSet (cyl v) := fun v ↦ by
    have heq : cyl v = ⋂ i : Fin M, (fun ω : ℕ → Finset (Fin N) ↦ ω i) ⁻¹' {v i} := by
      ext ω; simp [cyl]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (MeasurableSet.singleton _)
  have hcyl_disj : Set.PairwiseDisjoint ↑(Finset.univ.filter fun v ↦ P v = true) cyl := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun ω h₁ h₂ ↦ hne (funext fun i ↦ (h₁ i).symm.trans (h₂ i))
  have hunion : {ω : ℕ → Finset (Fin N) | P (fun i : Fin M ↦ ω i) = true} =
      ⋃ v ∈ Finset.univ.filter (fun v ↦ P v = true), cyl v := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, cyl]
    refine ⟨fun h ↦ ⟨fun i ↦ ω i, h, fun _ ↦ rfl⟩, ?_⟩
    rintro ⟨v, hv, hω⟩
    rwa [funext hω]
  have hcyl_val : ∀ v : Fin M → Finset (Fin N),
      (drawProcessMeasure N d).real (cyl v) =
        if v ∈ Fintype.piFinset (fun _ : Fin M ↦ drawFinset N d) then
          ((N.choose d : ℝ)⁻¹) ^ M
        else 0 := by
    intro v
    have hpi : cyl v = (Finset.range M : Set ℕ).pi
        (fun t ↦ if ht : t < M then {v ⟨t, ht⟩} else Set.univ) := by
      ext ω
      simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      exact ⟨fun h t ht ↦ by simp [ht, h ⟨t, ht⟩],
        fun h ⟨t, ht⟩ ↦ by simpa [ht] using h t ht⟩
    have hmeas_val : drawProcessMeasure N d (cyl v) =
        ∏ i : Fin M, uniformDrawMeasure N d {v i} := by
      rw [hpi, drawProcessMeasure_def,
        Measure.infinitePi_pi (hμ := hprob_u) _ (fun _ _ ↦ MeasurableSet.of_discrete),
        ← Fin.prod_univ_eq_prod_range
          (fun t ↦ uniformDrawMeasure N d (if ht : t < M then {v ⟨t, ht⟩} else Set.univ)) M]
      exact Finset.prod_congr rfl fun ⟨t, ht⟩ _ ↦ by simp [ht]
    rw [measureReal_def, hmeas_val, ENNReal.toReal_prod]
    by_cases hv : v ∈ Fintype.piFinset (fun _ : Fin M ↦ drawFinset N d)
    · rw [ite_eq_left hv]
      have hterm : ∀ i : Fin M, (uniformDrawMeasure N d {v i}).toReal = (N.choose d : ℝ)⁻¹ := by
        intro i
        have hcard : (v i).card = d :=
          (mem_drawFinset_iff N d (v i)).mp ((Fintype.mem_piFinset.mp hv) i)
        rw [uniformDrawMeasure_apply_singleton, ite_eq_left hcard, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · rw [ite_eq_right hv]
      rw [Fintype.mem_piFinset] at hv
      push Not at hv
      obtain ⟨i, hi⟩ := hv
      rw [mem_drawFinset_iff] at hi
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [uniformDrawMeasure_apply_singleton, ite_eq_right hi, ENNReal.toReal_zero]
  rw [hunion, measureReal_biUnion_finset hcyl_disj (fun v _ ↦ hcyl_meas v)]
  simp_rw [hcyl_val]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun v ↦ P v = true).filter
      (· ∈ Fintype.piFinset (fun _ : Fin M ↦ drawFinset N d)) =
      (Fintype.piFinset fun _ : Fin M ↦ drawFinset N d).filter fun v ↦ P v = true := by
    ext v; simp [and_comm]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

private lemma pow_sum_range (a : ℝ) (w : ℕ → ℕ) :
    ∀ K : ℕ, a ^ (∑ m ∈ Finset.range K, w m) = ∏ m ∈ Finset.range K, a ^ w m
  | 0 => by simp
  | K + 1 => by rw [Finset.sum_range_succ, Finset.prod_range_succ, pow_add, pow_sum_range a w K]

/-- Exact joint cylinder distribution of the phase waiting times $Y_{1,N}, \ldots, Y_{N,N}$:
for any `y : Finset.Icc 1 N → ℕ` with `1 ≤ y j` (`d ≤ N`), the probability that
`leastCollectedPhaseTime N pick ω j = y j` for all `1 ≤ j ≤ N` factors into geometric weights with
parameters `phaseSuccessProb N d j`. -/
theorem measureReal_leastCollectedPhaseTime_eq {N d : ℕ} (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (y : Finset.Icc 1 N → ℕ) (hy : ∀ j, 1 ≤ y j) :
    (drawProcessMeasure N d).real
        {ω | ∀ j : Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j.1 = y j} =
      ∏ j : Finset.Icc 1 N,
        (1 - phaseSuccessProb N d j.1) ^ (y j - 1) * phaseSuccessProb N d j.1 := by
  set w : ℕ → ℕ := fun m ↦
    if hm : m < N then y ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ else 1
  have hw : ∀ m < N, 1 ≤ w m := fun m hm ↦ by simp only [w, hm, ↓reduceDIte]; exact hy _
  have hev : {ω | ∀ j : Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j.1 = y j} =
      {ω | followsScheduleB N pick 0 (fullSched w N)
        (fun i : Fin (fullSched w N).length ↦ ω i) = true} := by
    ext ω; exact forall_phaseTime_eq_iff_followsScheduleB pick y hy ω
  have hsupp0 : (suppCount (0 : Fin N → ℕ)).card = 0 := by
    have : suppCount (0 : Fin N → ℕ) = ∅ := by ext x; simp [suppCount]
    simp [this]
  rw [hev, measureReal_prefix_event hdN, card_filter_followsScheduleB_eq d pick (fullSched w N) 0,
    hsupp0, countScheduleList_fullSched, length_fullSched w hw]
  have hcho_pos : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  have hcho_ne : (N.choose d : ℝ) ≠ 0 := hcho_pos.ne'
  push_cast
  rw [pow_sum_range ((N.choose d : ℝ)⁻¹) w N, ← Finset.prod_mul_distrib]
  have hrange_eq :
      ∏ m ∈ Finset.range N,
          ((m.choose d : ℝ) ^ (w m - 1) * ↑(N.choose d - m.choose d) *
            ((N.choose d : ℝ)⁻¹) ^ w m) =
        ∏ m ∈ Finset.range N,
          (((m.choose d : ℝ) / (N.choose d : ℝ)) ^ (w m - 1) *
            (1 - (m.choose d : ℝ) / (N.choose d : ℝ))) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hm_le : m.choose d ≤ N.choose d := Nat.choose_le_choose d hm_lt.le
    have hw_pos : 1 ≤ w m := hw m hm_lt
    set k := w m - 1
    have hwk : w m = k + 1 := by omega
    rw [Nat.cast_sub hm_le, hwk, pow_succ, inv_pow, div_pow]
    field_simp [hcho_ne]
  rw [hrange_eq]; symm
  refine Finset.prod_bij (fun (j : Finset.Icc 1 N) _ ↦ N - j.1) ?_ ?_ ?_ ?_
  · intro j _; have hj := Finset.mem_Icc.mp j.2; rw [Finset.mem_range]; omega
  · intro j₁ _ j₂ _ heq
    have hj₁ := Finset.mem_Icc.mp j₁.2; have hj₂ := Finset.mem_Icc.mp j₂.2
    exact Subtype.ext (by omega)
  · intro m hm; rw [Finset.mem_range] at hm
    exact ⟨⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro j _; have hj := Finset.mem_Icc.mp j.2; have hm_lt : N - j.1 < N := by omega
    have hw_eq : w (N - j.1) = y j := by
      simp only [w, hm_lt, ↓reduceDIte]; congr 1; exact Subtype.ext (by dsimp; omega)
    rw [hw_eq, phaseSuccessProb_def]; ring

/-! ### 4. Almost-Sure Finiteness, Joint Independence, Geometric Marginals, and $L^2$ Bounds -/

private lemma time_ne_top_of_forall_phaseTime_pos {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] {ω : ℕ → Finset (Fin N)} (y : Finset.Icc 1 N → ℕ)
    (hy : ∀ j, 1 ≤ y j)
    (hω : ∀ j : Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j.1 = y j) :
    leastCollectedTimeENat N pick ω ≠ ⊤ := by
  set w : ℕ → ℕ := fun m ↦
    if hm : m < N then y ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ else 1
  have hw : ∀ m < N, 1 ≤ w m := fun m hm ↦ by simp only [w, hm, ↓reduceDIte]; exact hy _
  have hsched := (forall_phaseTime_eq_iff_followsScheduleB pick y hy ω).mp hω
  rw [← followsScheduleTraj_iff_followsScheduleB,
    followsScheduleTraj_fullSched_iff N pick w ω hw] at hsched
  have hN := hsched N le_rfl
  rw [leastCollectedPhaseStartENat_self] at hN
  exact hN ▸ ENat.natCast_ne_top _

private lemma measure_phaseTime_eq_pi_geometric {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (z : Finset.Icc 1 N → ℕ) :
    drawProcessMeasure N d
        {ω | ∀ j : Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j.1 = z j + 1} =
      Measure.pi (fun j : Finset.Icc 1 N ↦ geometricMeasure (phaseSuccessProbUnit N d j.1))
        {z} := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  set μ := Measure.pi fun j : Finset.Icc 1 N ↦ geometricMeasure (phaseSuccessProbUnit N d j.1)
  have hreal_lhs : (drawProcessMeasure N d).real
      {ω | ∀ j : Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j.1 = z j + 1} =
      ∏ j : Finset.Icc 1 N,
        (1 - phaseSuccessProb N d j.1) ^ z j * phaseSuccessProb N d j.1 := by
    simpa using measureReal_leastCollectedPhaseTime_eq hdN pick (fun j ↦ z j + 1)
      (fun _ ↦ Nat.le_add_left 1 _)
  have hsing : ({z} : Set (Finset.Icc 1 N → ℕ)) = Set.univ.pi fun j ↦ {z j} := by
    ext x; simp [funext_iff]
  have hreal_rhs : μ.real {z} =
      ∏ j : Finset.Icc 1 N,
        (1 - phaseSuccessProb N d j.1) ^ z j * phaseSuccessProb N d j.1 := by
    rw [measureReal_def, hsing, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_mem := Finset.mem_Icc.mp j.2
    have hp := phaseSuccessProbUnit_ne_zero hd hdN hj_mem.1 hj_mem.2
    rw [← measureReal_def, geometricMeasure_real_singleton hp, coe_phaseSuccessProbUnit]
  rw [← ofReal_measureReal (μ := drawProcessMeasure N d) (measure_ne_top _ _),
    ← ofReal_measureReal (μ := μ) (measure_ne_top _ _), hreal_lhs, hreal_rhs]

/-- For `1 ≤ d ≤ N` and any valid least-collected picker `pick`, all `N` coupons are collected in
finitely many steps almost surely under `drawProcessMeasure N d`. -/
theorem ae_leastCollectedTimeENat_ne_top {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    ∀ᵐ ω ∂(drawProcessMeasure N d), leastCollectedTimeENat N pick ω ≠ ⊤ := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  set A : (Finset.Icc 1 N → ℕ) → Set (ℕ → Finset (Fin N)) :=
    fun z ↦ {ω | ∀ j : Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j.1 = z j + 1}
  have hA_meas : ∀ z, MeasurableSet (A z) := fun z ↦ by
    have heq : A z = ⋂ j : Finset.Icc 1 N,
        (fun ω ↦ leastCollectedPhaseTime N pick ω j.1) ⁻¹' {z j + 1} := by
      ext ω; simp [A]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      (measurable_leastCollectedPhaseTime N pick j.1) (MeasurableSet.singleton _)
  have hA_disj : Pairwise fun z₁ z₂ ↦ Disjoint (A z₁) (A z₂) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    apply hne; ext j
    have h1j := h₁ j; have h2j := h₂ j; omega
  have hunion : {ω | leastCollectedTimeENat N pick ω ≠ ⊤} = ⋃ z, A z := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · intro hfin
      refine ⟨fun j ↦ leastCollectedPhaseTime N pick ω j.1 - 1, fun j ↦ ?_⟩
      dsimp only
      have hj := Finset.mem_Icc.mp j.2
      have hge1 := one_le_leastCollectedPhaseTime pick hfin hj.1 hj.2
      omega
    · rintro ⟨z, hz⟩
      exact time_ne_top_of_forall_phaseTime_pos pick (fun j ↦ z j + 1)
        (fun _ ↦ Nat.le_add_left 1 _) hz
  have hprob1 : drawProcessMeasure N d {ω | leastCollectedTimeENat N pick ω ≠ ⊤} = 1 := by
    rw [hunion, measure_iUnion hA_disj hA_meas]
    have hval : ∀ z, drawProcessMeasure N d (A z) =
        Measure.pi (fun j : Finset.Icc 1 N ↦ geometricMeasure (phaseSuccessProbUnit N d j.1))
          {z} := fun z ↦ measure_phaseTime_eq_pi_geometric hd hdN pick z
    simp_rw [hval]
    have hsing_disj : Pairwise fun z₁ z₂ : Finset.Icc 1 N → ℕ ↦ Disjoint ({z₁} : Set _) {z₂} :=
      fun _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [← measure_iUnion hsing_disj (fun _ ↦ MeasurableSet.singleton _)]
    have huniv : (⋃ z : Finset.Icc 1 N → ℕ, ({z} : Set _)) = Set.univ := by ext z; simp
    rw [huniv, measure_univ]
  rw [ae_iff]
  have hcompl : {ω | ¬ leastCollectedTimeENat N pick ω ≠ ⊤} =
      {ω | leastCollectedTimeENat N pick ω ≠ ⊤}ᶜ := by ext ω; simp
  rw [hcompl, prob_compl_eq_zero_iff (by rw [hunion]; exact MeasurableSet.iUnion hA_meas)]
  exact hprob1

/-- Strict-inequality form `leastCollectedTimeENat N pick ω < ⊤` almost everywhere under
`drawProcessMeasure N d` (`1 ≤ d ≤ N`). -/
theorem ae_leastCollectedTimeENat_lt_top {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    ∀ᵐ ω ∂(drawProcessMeasure N d), leastCollectedTimeENat N pick ω < ⊤ := by
  filter_upwards [ae_leastCollectedTimeENat_ne_top hd hdN pick] with ω hω
  exact lt_top_iff_ne_top.mpr hω

/-- Almost-everywhere phase decomposition
`leastCollectedTime N pick ω = ∑ j ∈ Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j`
under `drawProcessMeasure N d` (`1 ≤ d ≤ N`). -/
theorem ae_leastCollectedTime_eq_sum_phaseTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    ∀ᵐ ω ∂(drawProcessMeasure N d),
      leastCollectedTime N pick ω = ∑ j ∈ Finset.Icc 1 N, leastCollectedPhaseTime N pick ω j := by
  filter_upwards [ae_leastCollectedTimeENat_ne_top hd hdN pick] with ω hω
  exact leastCollectedTime_eq_sum_phaseTime pick hω

/-- Joint law of the shifted phase waiting times `(leastCollectedPhaseTime N pick ω j - 1)` is the
product measure `Measure.pi (fun j ↦ geometricMeasure (phaseSuccessProbUnit N d j.1))`. -/
theorem hasLaw_pi_leastCollectedPhaseTime_sub_one {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    HasLaw (fun ω (j : Finset.Icc 1 N) ↦ leastCollectedPhaseTime N pick ω j.1 - 1)
      (Measure.pi fun j : Finset.Icc 1 N ↦ geometricMeasure (phaseSuccessProbUnit N d j.1))
      (drawProcessMeasure N d) := by
  have hmeas : Measurable (fun (ω : ℕ → Finset (Fin N)) (j : Finset.Icc 1 N) ↦
      leastCollectedPhaseTime N pick ω j.1 - 1) :=
    measurable_pi_iff.mpr fun j ↦ (Measurable.of_discrete (f := fun n : ℕ ↦ n - 1)).comp
      (measurable_leastCollectedPhaseTime N pick j.1)
  refine ⟨hmeas.aemeasurable, Measure.ext_of_singleton fun z ↦ ?_⟩
  rw [Measure.map_apply hmeas (MeasurableSet.singleton z),
    ← measure_phaseTime_eq_pi_geometric hd hdN pick z]
  refine measure_congr ?_
  filter_upwards [ae_leastCollectedTimeENat_ne_top hd hdN pick] with ω hfin
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  exact forall_congr' fun j ↦ by
    have hj := Finset.mem_Icc.mp j.2
    have hge1 := one_le_leastCollectedPhaseTime pick hfin hj.1 hj.2
    change (leastCollectedPhaseTime N pick ω j.1 - 1 = z j) ↔
      leastCollectedPhaseTime N pick ω j.1 = z j + 1
    omega

/-- For each `1 ≤ j ≤ N` (`1 ≤ d ≤ N`), the failure count `leastCollectedPhaseTime N pick ω j - 1`
in phase `j` follows `geometricMeasure (phaseSuccessProbUnit N d j)`. -/
theorem hasLaw_leastCollectedPhaseTime_sub_one {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    HasLaw (fun ω ↦ leastCollectedPhaseTime N pick ω j - 1)
      (geometricMeasure (phaseSuccessProbUnit N d j)) (drawProcessMeasure N d) := by
  let idx : Finset.Icc 1 N := ⟨j, Finset.mem_Icc.mpr ⟨hj, hjN⟩⟩
  have hpres := measurePreserving_eval
    (fun k : Finset.Icc 1 N ↦ geometricMeasure (phaseSuccessProbUnit N d k.1)) idx
  exact hpres.fun_comp_hasLaw (hasLaw_pi_leastCollectedPhaseTime_sub_one hd hdN pick)

/-- Joint independence of the real-cast phase waiting times
`fun (j : Finset.Icc 1 N) ω ↦ (leastCollectedPhaseTime N pick ω j.1 : ℝ)` under
`drawProcessMeasure N d` (`1 ≤ d ≤ N`). -/
theorem iIndepFun_leastCollectedPhaseTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    ProbabilityTheory.iIndepFun
      (fun (j : Finset.Icc 1 N) ω ↦ (leastCollectedPhaseTime N pick ω j.1 : ℝ))
      (drawProcessMeasure N d) := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  have hpi := hasLaw_pi_leastCollectedPhaseTime_sub_one hd hdN pick
  have hmarg : ∀ j : Finset.Icc 1 N,
      HasLaw (fun ω ↦ leastCollectedPhaseTime N pick ω j.1 - 1)
        (geometricMeasure (phaseSuccessProbUnit N d j.1)) (drawProcessMeasure N d) := fun j ↦
    hasLaw_leastCollectedPhaseTime_sub_one hd hdN (Finset.mem_Icc.mp j.2).1
      (Finset.mem_Icc.mp j.2).2 pick
  have hindep_sub : iIndepFun
      (fun (j : Finset.Icc 1 N) ω ↦ leastCollectedPhaseTime N pick ω j.1 - 1)
      (drawProcessMeasure N d) :=
    (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hpi
  have hindep_add : iIndepFun
      (fun (j : Finset.Icc 1 N) ω ↦
        ((leastCollectedPhaseTime N pick ω j.1 - 1 : ℕ) : ℝ) + 1)
      (drawProcessMeasure N d) :=
    hindep_sub.comp (fun _ (n : ℕ) ↦ (n : ℝ) + 1) (fun _ ↦ Measurable.of_discrete)
  refine hindep_add.congr fun j ↦ ?_
  filter_upwards [ae_leastCollectedTimeENat_ne_top hd hdN pick] with ω hfin
  have hj := Finset.mem_Icc.mp j.2
  have hge1 := one_le_leastCollectedPhaseTime pick hfin hj.1 hj.2
  rw [Nat.cast_sub hge1]; push_cast; ring

private lemma hasLaw_cast_leastCollectedPhaseTime_sub_one {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    HasLaw (fun ω ↦ ((leastCollectedPhaseTime N pick ω j - 1 : ℕ) : ℝ))
      ((geometricMeasure (phaseSuccessProbUnit N d j)).map (Nat.cast : ℕ → ℝ))
      (drawProcessMeasure N d) :=
  (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp
    (hasLaw_leastCollectedPhaseTime_sub_one hd hdN hj hjN pick)

private lemma ae_cast_leastCollectedPhaseTime_eq_add_one {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    (fun ω ↦ ((leastCollectedPhaseTime N pick ω j - 1 : ℕ) : ℝ) + 1) =ᵐ[drawProcessMeasure N d]
      (fun ω ↦ (leastCollectedPhaseTime N pick ω j : ℝ)) := by
  filter_upwards [ae_leastCollectedTimeENat_ne_top hd hdN pick] with ω hfin
  have hge1 := one_le_leastCollectedPhaseTime pick hfin hj hjN
  rw [Nat.cast_sub hge1]; push_cast; ring

/-- Each phase waiting time `(leastCollectedPhaseTime N pick · j : ℝ)` (`1 ≤ j ≤ N`, `1 ≤ d ≤ N`)
belongs to $L^2(\mathrm{drawProcessMeasure}\ N\ d)$. -/
theorem memLp_two_leastCollectedPhaseTime {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    MemLp (fun ω ↦ (leastCollectedPhaseTime N pick ω j : ℝ)) 2 (drawProcessMeasure N d) := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  set p := phaseSuccessProbUnit N d j
  have hp : p ≠ 0 := phaseSuccessProbUnit_ne_zero hd hdN hj hjN
  have hp0 : 0 < (p : ℝ) := phaseSuccessProb_pos hd hdN hj hjN
  have hmem_geom : MemLp id 2 ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp]
    simpa using TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  have hmem_sub : MemLp (fun ω ↦ ((leastCollectedPhaseTime N pick ω j - 1 : ℕ) : ℝ)) 2
      (drawProcessMeasure N d) :=
    (hasLaw_cast_leastCollectedPhaseTime_sub_one hd hdN hj hjN pick).memLp hmem_geom
  exact (hmem_sub.add (memLp_const (1 : ℝ))).ae_eq
    (ae_cast_leastCollectedPhaseTime_eq_add_one hd hdN hj hjN pick)

/-- Integrability of `(leastCollectedPhaseTime N pick · j : ℝ)` (`1 ≤ j ≤ N`, `1 ≤ d ≤ N`). -/
theorem integrable_leastCollectedPhaseTime {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    Integrable (fun ω ↦ (leastCollectedPhaseTime N pick ω j : ℝ)) (drawProcessMeasure N d) := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  exact (memLp_two_leastCollectedPhaseTime hd hdN hj hjN pick).integrable one_le_two

/-- Square-integrability `MemLp ... 2` of the Problem II completion time
`(leastCollectedTime N pick · : ℝ)` under `drawProcessMeasure N d` (`1 ≤ d ≤ N`). -/
theorem memLp_two_leastCollectedTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    MemLp (fun ω ↦ (leastCollectedTime N pick ω : ℝ)) 2 (drawProcessMeasure N d) := by
  have hsum : MemLp
      (∑ j ∈ Finset.Icc 1 N, fun ω ↦ (leastCollectedPhaseTime N pick ω j : ℝ)) 2
      (drawProcessMeasure N d) := by
    refine memLp_finsetSum' (Finset.Icc 1 N) fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    exact memLp_two_leastCollectedPhaseTime hd hdN hj'.1 hj'.2 pick
  refine hsum.ae_eq ?_
  filter_upwards [ae_leastCollectedTime_eq_sum_phaseTime hd hdN pick] with ω hω
  simp only [Finset.sum_apply]
  exact_mod_cast hω.symm

/-- Integrability of the Problem II completion time `(leastCollectedTime N pick · : ℝ)` under
`drawProcessMeasure N d` (`1 ≤ d ≤ N`). -/
theorem integrable_leastCollectedTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    Integrable (fun ω ↦ (leastCollectedTime N pick ω : ℝ)) (drawProcessMeasure N d) := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  exact (memLp_two_leastCollectedTime hd hdN pick).integrable one_le_two

/-! ### 5. Exact Mean, Exact Variance, and Exact Normalized Characteristic Function -/

/-- Expected waiting time in phase `j` (`1 ≤ j ≤ N`, `1 ≤ d ≤ N`) is `(phaseSuccessProb N d j)⁻¹`.
-/
theorem integral_leastCollectedPhaseTime {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    ∫ ω, (leastCollectedPhaseTime N pick ω j : ℝ) ∂(drawProcessMeasure N d) =
      (phaseSuccessProb N d j)⁻¹ := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  have hlaw := hasLaw_cast_leastCollectedPhaseTime_sub_one hd hdN hj hjN pick
  have hint_sub : Integrable (fun ω ↦ ((leastCollectedPhaseTime N pick ω j - 1 : ℕ) : ℝ))
      (drawProcessMeasure N d) := by
    refine hlaw.integrable ?_
    exact (integrable_map_measure aestronglyMeasurable_id
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).mpr
      TauCeti.Probability.integrable_cast_geometricMeasure
  rw [← integral_congr_ae (ae_cast_leastCollectedPhaseTime_eq_add_one hd hdN hj hjN pick),
    integral_add hint_sub (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure hlaw,
    coe_phaseSuccessProbUnit]
  have hp : phaseSuccessProb N d j ≠ 0 := (phaseSuccessProb_pos hd hdN hj hjN).ne'
  field_simp [hp]
  ring

/-- Exact expected Problem II completion time expressed over missing-coupon phases `1 ≤ j ≤ N`:
$\mathbb{E}[T_{N,1}] = \sum_{j=1}^N p_{j,N}^{-1}$. -/
theorem integral_leastCollectedTime_eq_sum_inv_phaseSuccessProb {N d : ℕ} (hd : 1 ≤ d)
    (hdN : d ≤ N) (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    ∫ ω, (leastCollectedTime N pick ω : ℝ) ∂(drawProcessMeasure N d) =
      ∑ j ∈ Finset.Icc 1 N, (phaseSuccessProb N d j)⁻¹ := by
  have hae : (fun ω ↦ (leastCollectedTime N pick ω : ℝ)) =ᵐ[drawProcessMeasure N d]
      (fun ω ↦ ∑ j ∈ Finset.Icc 1 N, (leastCollectedPhaseTime N pick ω j : ℝ)) := by
    filter_upwards [ae_leastCollectedTime_eq_sum_phaseTime hd hdN pick] with ω hω
    exact_mod_cast hω
  rw [integral_congr_ae hae, integral_finsetSum (Finset.Icc 1 N) fun j hj ↦
    integrable_leastCollectedPhaseTime hd hdN (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
      pick]
  exact Finset.sum_congr rfl fun j hj ↦
    integral_leastCollectedPhaseTime hd hdN (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 pick

/-- Exact expected completion time for Problem II (least-collected retention rule):
$$\mathbb{E}[T_{N,1}] = \sum_{k=0}^{N-1} \frac{1}{1 - \binom{k}{d} / \binom{N}{d}}.$$ -/
theorem integral_leastCollectedTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    ∫ ω, (leastCollectedTime N pick ω : ℝ) ∂(drawProcessMeasure N d) =
      ∑ k ∈ Finset.range N, (1 - (k.choose d : ℝ) / (N.choose d : ℝ))⁻¹ := by
  rw [integral_leastCollectedTime_eq_sum_inv_phaseSuccessProb hd hdN pick]
  refine Finset.sum_nbij' (fun j ↦ N - j) (fun k ↦ N - k)
    (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    (fun _ _ ↦ by rw [phaseSuccessProb_def])
  · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_Icc] at hj; omega
  · rw [Finset.mem_range] at hk; omega

/-- Exact variance of the phase-$j$ waiting time (`1 ≤ j ≤ N`, `1 ≤ d ≤ N`):
$\mathrm{Var}[Y_{j,N}] = (1 - p_{j,N}) / p_{j,N}^2$. -/
theorem variance_leastCollectedPhaseTime {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    variance (fun ω ↦ (leastCollectedPhaseTime N pick ω j : ℝ)) (drawProcessMeasure N d) =
      (1 - phaseSuccessProb N d j) / (phaseSuccessProb N d j) ^ 2 := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  have hlaw := hasLaw_cast_leastCollectedPhaseTime_sub_one hd hdN hj hjN pick
  rw [← variance_congr (ae_cast_leastCollectedPhaseTime_eq_add_one hd hdN hj hjN pick),
    variance_add_const hlaw.aemeasurable.aestronglyMeasurable 1,
    TauCeti.Probability.variance_of_hasLaw_map_cast_geometricMeasure hlaw,
    coe_phaseSuccessProbUnit]

/-- Exact variance of the Problem II completion time $T_{N,1}$ (`1 ≤ d ≤ N`):
$$\mathrm{Var}[T_{N,1}] = \sum_{j=1}^N \frac{1 - p_{j,N}}{p_{j,N}^2}.$$ -/
theorem variance_leastCollectedTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    variance (fun ω ↦ (leastCollectedTime N pick ω : ℝ)) (drawProcessMeasure N d) =
      ∑ j ∈ Finset.Icc 1 N, (1 - phaseSuccessProb N d j) / (phaseSuccessProb N d j) ^ 2 := by
  set X : Finset.Icc 1 N → (ℕ → Finset (Fin N)) → ℝ :=
    fun j ω ↦ (leastCollectedPhaseTime N pick ω j.1 : ℝ)
  have hae : (fun ω ↦ (leastCollectedTime N pick ω : ℝ)) =ᵐ[drawProcessMeasure N d]
      ∑ j ∈ (Finset.univ : Finset (Finset.Icc 1 N)), X j := by
    filter_upwards [ae_leastCollectedTime_eq_sum_phaseTime hd hdN pick] with ω hω
    simp only [Finset.sum_apply, X]
    rw [Finset.sum_coe_sort (Finset.Icc 1 N)
      (fun j ↦ (leastCollectedPhaseTime N pick ω j : ℝ))]
    exact_mod_cast hω
  have hindep := iIndepFun_leastCollectedPhaseTime hd hdN pick
  rw [variance_congr hae, IndepFun.variance_sum
    (fun j _ ↦ memLp_two_leastCollectedPhaseTime hd hdN (Finset.mem_Icc.mp j.2).1
      (Finset.mem_Icc.mp j.2).2 pick)
    (fun i _ j _ hij ↦ hindep.indepFun hij)]
  rw [← Finset.sum_coe_sort (Finset.Icc 1 N)
    (fun j ↦ (1 - phaseSuccessProb N d j) / (phaseSuccessProb N d j) ^ 2)]
  exact Finset.sum_congr rfl fun j _ ↦
    variance_leastCollectedPhaseTime hd hdN (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2
      pick

/-- Subtracted-mean form of the exact variance of $T_{N,1}$ (`1 ≤ d ≤ N`):
$$\mathrm{Var}[T_{N,1}] = \sum_{j=1}^N \frac{1}{p_{j,N}^2} - \mathbb{E}[T_{N,1}].$$ -/
theorem variance_leastCollectedTime_eq_sum_inv_sq_sub_integral {N d : ℕ} (hd : 1 ≤ d)
    (hdN : d ≤ N) (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    variance (fun ω ↦ (leastCollectedTime N pick ω : ℝ)) (drawProcessMeasure N d) =
      (∑ j ∈ Finset.Icc 1 N, ((phaseSuccessProb N d j) ^ 2)⁻¹) -
        ∫ ω, (leastCollectedTime N pick ω : ℝ) ∂(drawProcessMeasure N d) := by
  rw [variance_leastCollectedTime hd hdN pick,
    integral_leastCollectedTime_eq_sum_inv_phaseSuccessProb hd hdN pick, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_Icc.mp hj
  have hp : phaseSuccessProb N d j ≠ 0 := (phaseSuccessProb_pos hd hdN hj'.1 hj'.2).ne'
  field_simp [hp]

/-- Exact characteristic function of the normalized Problem II completion time
$\widetilde{T}_{N,1} = \frac{d}{N} T_{N,1} - \log N - d C_d$ (`1 ≤ d ≤ N`):
$$\mathbb{E}\bigl[e^{it \widetilde{T}_{N,1}}\bigr]
  = e^{-it(\log N + d C_d)} \prod_{j=1}^N
      \frac{p_{j,N} e^{it d / N}}{1 - (1 - p_{j,N}) e^{it d / N}}.$$ -/
theorem charFun_normalized_leastCollectedTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] (t : ℝ) :
    charFun ((drawProcessMeasure N d).map
        (fun ω ↦ (d : ℝ) / (N : ℝ) * (leastCollectedTime N pick ω : ℝ) -
          Real.log N - (d : ℝ) * cdConst d)) t =
      Complex.exp (-Complex.I * t * (Real.log N + d * cdConst d)) *
        ∏ j ∈ Finset.Icc 1 N,
          ((phaseSuccessProb N d j : ℂ) * Complex.exp (Complex.I * t * d / N)) /
            (1 - (1 - (phaseSuccessProb N d j : ℂ)) * Complex.exp (Complex.I * t * d / N)) := by
  have : IsProbabilityMeasure (drawProcessMeasure N d) :=
    isProbabilityMeasure_drawProcessMeasure hdN
  set P := drawProcessMeasure N d
  set r : ℝ := (d : ℝ) / (N : ℝ)
  set c : ℝ := -(Real.log N + (d : ℝ) * cdConst d)
  set X : Finset.Icc 1 N → (ℕ → Finset (Fin N)) → ℝ :=
    fun j ω ↦ (leastCollectedPhaseTime N pick ω j.1 : ℝ)
  have hX_meas : ∀ j : Finset.Icc 1 N, Measurable (X j) := fun j ↦
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_leastCollectedPhaseTime N pick j.1)
  have hsum_meas : Measurable (fun ω ↦ ∑ j : Finset.Icc 1 N, X j ω) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hX_meas j
  have hae_norm :
      (fun ω ↦ (d : ℝ) / (N : ℝ) * (leastCollectedTime N pick ω : ℝ) -
        Real.log N - (d : ℝ) * cdConst d) =ᵐ[P]
      ((· + c) ∘ (fun ω ↦ r * ∑ j : Finset.Icc 1 N, X j ω)) := by
    filter_upwards [ae_leastCollectedTime_eq_sum_phaseTime hd hdN pick] with ω hω
    simp only [Function.comp_apply, r, c, X]
    rw [Finset.sum_coe_sort (Finset.Icc 1 N)
      (fun j ↦ (leastCollectedPhaseTime N pick ω j : ℝ))]
    have hcast : (leastCollectedTime N pick ω : ℝ) =
        ∑ j ∈ Finset.Icc 1 N, (leastCollectedPhaseTime N pick ω j : ℝ) := by exact_mod_cast hω
    rw [hcast]; ring
  rw [Measure.map_congr hae_norm,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_add_const c).aemeasurable
      (hsum_meas.const_mul r).aemeasurable,
    charFun_map_add_const c t,
    charFun_map_mul_comp hsum_meas.aemeasurable r t]
  have hindep := iIndepFun_leastCollectedPhaseTime hd hdN pick
  have hprod := congrFun (hindep.charFun_map_fun_sum_eq_prod (fun j ↦ (hX_meas j).aemeasurable))
    (r * t)
  simp only [Finset.prod_apply] at hprod
  rw [hprod]
  have hphase_cf : ∀ j : Finset.Icc 1 N,
      charFun (P.map (X j)) (r * t) =
        ((phaseSuccessProb N d j.1 : ℂ) * Complex.exp (Complex.I * t * d / N)) /
          (1 - (1 - (phaseSuccessProb N d j.1 : ℂ)) * Complex.exp (Complex.I * t * d / N)) := by
    intro j
    have hj := Finset.mem_Icc.mp j.2
    have hlaw := hasLaw_cast_leastCollectedPhaseTime_sub_one hd hdN hj.1 hj.2 pick
    have hae_j : X j =ᵐ[P]
        ((· + (1 : ℝ)) ∘ fun ω ↦ ((leastCollectedPhaseTime N pick ω j.1 - 1 : ℕ) : ℝ)) :=
      (ae_cast_leastCollectedPhaseTime_eq_add_one hd hdN hj.1 hj.2 pick).symm
    have hp : phaseSuccessProbUnit N d j.1 ≠ 0 := phaseSuccessProbUnit_ne_zero hd hdN hj.1 hj.2
    rw [Measure.map_congr hae_j,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_add_const (1 : ℝ)).aemeasurable
        hlaw.aemeasurable,
      hlaw.map_eq, charFun_map_add_const (1 : ℝ) (r * t),
      TauCeti.Probability.charFun_map_cast_geometricMeasure hp (r * t),
      coe_phaseSuccessProbUnit]
    have hexp1 : Complex.exp (Complex.I * ↑(r * t)) = Complex.exp (Complex.I * t * d / N) := by
      congr 1; simp only [r]; push_cast; ring
    have hexp2 : Complex.exp (↑⟪(1 : ℝ), r * t⟫ * Complex.I) =
        Complex.exp (Complex.I * t * d / N) := by
      congr 1; simp only [RCLike.inner_apply, conj_trivial, r]; push_cast; ring
    rw [hexp1, hexp2, div_mul_eq_mul_div]
  have hprod_eq : ∏ j : Finset.Icc 1 N, charFun (P.map (X j)) (r * t) =
      ∏ j ∈ Finset.Icc 1 N,
        ((phaseSuccessProb N d j : ℂ) * Complex.exp (Complex.I * t * d / N)) /
          (1 - (1 - (phaseSuccessProb N d j : ℂ)) * Complex.exp (Complex.I * t * d / N)) := by
    rw [← Finset.prod_coe_sort (Finset.Icc 1 N)
      (fun j ↦ ((phaseSuccessProb N d j : ℂ) * Complex.exp (Complex.I * t * d / N)) /
        (1 - (1 - (phaseSuccessProb N d j : ℂ)) * Complex.exp (Complex.I * t * d / N)))]
    exact Finset.prod_congr rfl fun j _ ↦ hphase_cf j
  rw [hprod_eq, mul_comm]
  have hexp_c : Complex.exp (↑⟪c, t⟫ * Complex.I) =
      Complex.exp (-Complex.I * t * (Real.log N + d * cdConst d)) := by
    congr 1
    simp only [c, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [hexp_c]

end Papers.arxiv_2607_01463
