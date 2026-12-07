module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, Noah Krever, Jakub Černý,
   Lily Xu, "Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence
   Sequences", arXiv:2610.33262 (v1), https://arxiv.org/abs/2610.33262. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33262.EntropyObservations

/-!
# Anytime-Valid Lower Confidence Sequence and Two-Sided Entropy Guarantee

This module formalizes the feasible composition polytope, lower-end e-process, anytime-valid lower
confidence sequence, and two-sided confidence sequence guarantee from `arXiv:2610.33262v2`:

- **Lower confidence bound (`ent:app:lower`)**: `lowerEntropyBound`, `lowerEntropyBound_mem_Icc`,
  `lowerEntropyBound_monotone`, `feasibleCompSet`, `correctedProp_mem_feasibleCompSet`, and
  `feasibleCompSet_antitone`.
- **Linear log-likelihood decomposition and lower stake cap (`ent:eq:Zp-linear`,
  `ent:eq:lower-cap`)**: `lowerObsWeight`, `sum_lowerObsWeight`, `lowerObsOffset`,
  `lowerEntropyObsAt_eq_sum_log`, `SatisfiesLowerCap`, `lam_mul_sum_lowerObsWeight_le`, and
  `lowerEntropyFactor_pos`.
- **Lower e-process and validity (`ent:thm:lower`, `ent:eq:goal`)**: `lowerEntropyEProcess`,
  `lowerLogProfile`, `lowerLogProfile_eq_sum_log`, `lowerEntropyEProcess_antitoneOn`,
  `lowerLogProfile_antitoneOn`, `isTestSupermartingale_lowerEntropyEProcess`,
  `lowerEntropyBound_valid_of_ruleOut`, `lowerEntropyBound_valid`, and `twoSidedEntropyCS_valid`.

## Main declarations

- `Papers.arxiv_2610_33262.lowerEntropyBound`, `Papers.arxiv_2610_33262.feasibleCompSet`,
  `Papers.arxiv_2610_33262.correctedProp_mem_feasibleCompSet`
- `Papers.arxiv_2610_33262.lowerObsWeight`, `Papers.arxiv_2610_33262.lowerObsOffset`,
  `Papers.arxiv_2610_33262.lowerEntropyObsAt_eq_sum_log`,
  `Papers.arxiv_2610_33262.SatisfiesLowerCap`, `Papers.arxiv_2610_33262.lowerEntropyFactor_pos`
- `Papers.arxiv_2610_33262.lowerEntropyEProcess`, `Papers.arxiv_2610_33262.lowerLogProfile`,
  `Papers.arxiv_2610_33262.isTestSupermartingale_lowerEntropyEProcess`,
  `Papers.arxiv_2610_33262.lowerEntropyBound_valid`,
  `Papers.arxiv_2610_33262.twoSidedEntropyCS_valid`

## Source correspondence

- `appendices/confidence_sequences_appendices.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2610_33262

/-! ### Private measure and population helpers -/

section Helpers

private lemma nat_log_nonneg (n : ℕ) : (0 : ℝ) ≤ Real.log n := by
  rcases n with _ | n <;> [simp; exact Real.log_nonneg (by simp)]

private lemma card_I_pos {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    (pop : LabeledPopulation I L G) : (0 : ℝ) < Fintype.card I := by
  rw [← popSize_def pop]; exact Nat.cast_pos.mpr (popSize_pos pop)

private lemma measureReal_mono_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (hst : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae
    (hst.mono fun _ hω ↦ by simpa only [le_Prop_eq] using hω))

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} {α : ℝ} (hc : P.real sᶜ ≤ α) :
    1 - α ≤ P.real s := by
  have hle : (1 : ℝ) ≤ P.real s + P.real sᶜ := by
    simpa only [Set.union_compl_self, probReal_univ] using measureReal_union_le (μ := P) s sᶜ
  linarith

end Helpers

/-! ### Lower confidence bound (`ent:app:lower`) -/

section LowerBoundDef

variable {Ω : Type*}

/-- Lower entropy confidence bound `L_t = sup ({h ∈ [0, log |L|] | ∃ s ≤ t, ruleOut s ω h} ∪
{0})`, matching fallback `0` when empty (`ent:app:lower`). -/
noncomputable def lowerEntropyBound (ruleOut : ℕ → Ω → ℝ → Prop) (L_card t : ℕ) (ω : Ω) : ℝ :=
  sSup ({h ∈ Set.Icc (0 : ℝ) (Real.log L_card) | ∃ s ≤ t, ruleOut s ω h} ∪ {0})

lemma lowerEntropyBound_def (ruleOut : ℕ → Ω → ℝ → Prop) (L_card t : ℕ) (ω : Ω) :
    lowerEntropyBound ruleOut L_card t ω =
      sSup ({h ∈ Set.Icc (0 : ℝ) (Real.log L_card) | ∃ s ≤ t, ruleOut s ω h} ∪ {0}) := by rfl

lemma lowerEntropyBound_mem_Icc (ruleOut : ℕ → Ω → ℝ → Prop) {L_card : ℕ} (hL : 1 ≤ L_card)
    (t : ℕ) (ω : Ω) :
    lowerEntropyBound ruleOut L_card t ω ∈ Set.Icc (0 : ℝ) (Real.log L_card) := by
  have h0 : 0 ≤ Real.log L_card := Real.log_nonneg (Nat.one_le_cast.mpr hL)
  rw [lowerEntropyBound_def]
  exact ⟨le_csSup ⟨Real.log L_card, by rintro _ (h | rfl); exacts [h.1.2, h0]⟩ (Or.inr rfl),
    csSup_le ⟨_, Or.inr rfl⟩ (by rintro _ (h | rfl); exacts [h.1.2, h0])⟩

theorem lowerEntropyBound_monotone (ruleOut : ℕ → Ω → ℝ → Prop) (L_card : ℕ) (ω : Ω) :
    Monotone (fun t ↦ lowerEntropyBound ruleOut L_card t ω) := fun t₁ t₂ hle ↦ by
  dsimp only; rw [lowerEntropyBound_def, lowerEntropyBound_def]
  have hbd : BddAbove ({h ∈ Set.Icc (0 : ℝ) (Real.log L_card) |
      ∃ s ≤ t₂, ruleOut s ω h} ∪ {0}) :=
    ⟨Real.log L_card, by rintro _ (h | rfl); exacts [h.1.2, nat_log_nonneg L_card]⟩
  exact csSup_le_csSup hbd ⟨_, Or.inr rfl⟩ (Set.union_subset_union_left _ fun _ hx ↦
    ⟨hx.1, let ⟨s, hs, hr⟩ := hx.2; ⟨s, hs.trans hle, hr⟩⟩)

end LowerBoundDef

section LowerConfidenceSequence

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]

section FeasibleSet

variable [DecidableEq L]

/-- Feasible composition polytope `𝒫_t = {p ∈ Δ^{L-1} | ∀ s, O_{t, s} / N ≤ p_s}`
(`ent:app:lower`). -/
def feasibleCompSet (_pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) : Set (L → ℝ) :=
  {p : L → ℝ | (∀ s, 0 ≤ p s) ∧ (∑ s : L, p s = 1) ∧
    ∀ s, (auditedVerifiedCount v A s : ℝ) / (Fintype.card I : ℝ) ≤ p s}

lemma feasibleCompSet_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) :
    feasibleCompSet pop v A = {p : L → ℝ | (∀ s, 0 ≤ p s) ∧ (∑ s : L, p s = 1) ∧
      ∀ s, (auditedVerifiedCount v A s : ℝ) / (Fintype.card I : ℝ) ≤ p s} := by rfl

@[simp] lemma mem_feasibleCompSet_iff {pop : LabeledPopulation I L G} {v : I → L}
    {A : Finset I} {p : L → ℝ} : p ∈ feasibleCompSet pop v A ↔
      (∀ s, 0 ≤ p s) ∧ (∑ s : L, p s = 1) ∧
      ∀ s, (auditedVerifiedCount v A s : ℝ) / (Fintype.card I : ℝ) ≤ p s := by rfl

/-- The true corrected composition `p^\star` lies in `𝒫_t` for every audited subset `A`. -/
theorem correctedProp_mem_feasibleCompSet (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) :
    correctedProp (fun r s ↦ (confusionMatrix pop v r s : ℝ)) ∈ feasibleCompSet pop v A := by
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp
    (pstar_mem_stdSimplex pop v)
  refine ⟨hp₀, hp₁, fun s ↦ ?_⟩
  rw [correctedProp_confusionMatrix]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast auditedVerifiedCount_le_confusionMatrix_sum pop v A s) (card_I_pos pop).le

theorem feasibleCompSet_antitone (pop : LabeledPopulation I L G) (v : I → L)
    {A₁ A₂ : Finset I} (hA : A₁ ⊆ A₂) : feasibleCompSet pop v A₂ ⊆ feasibleCompSet pop v A₁ := by
  refine fun p hp ↦ ⟨hp.1, hp.2.1, fun s ↦ le_trans (div_le_div_of_nonneg_right ?_
    (Nat.cast_nonneg _)) (hp.2.2 s)⟩
  simp only [auditedVerifiedCount_def]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hA)

private lemma ae_lowerEntropyBound_rule {Ω : Type*} {pop : LabeledPopulation I L G} (v : I → L)
    (ruleOut : ℕ → Ω → ℝ → Prop) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    ∀ ω (t : ℕ), shannonVec pstar < lowerEntropyBound ruleOut (Fintype.card L) t ω →
      ∃ s ≤ t, ∃ h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)),
        shannonVec pstar < h ∧ ruleOut s ω h := by
  intro pstar ω t ht
  have hH_nn := (shannonVec_bounds ((Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp
    (pstar_mem_stdSimplex pop v)).1 ((Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp
      (pstar_mem_stdSimplex pop v)).2).1
  have hlt : shannonVec pstar < sSup ({h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)) |
      ∃ s ≤ t, ruleOut s ω h} ∪ {0}) := by simpa only [lowerEntropyBound_def] using ht
  obtain ⟨h, ⟨hh_icc, s, hst, hrule⟩ | rfl, hh_gt⟩ := exists_lt_of_lt_csSup ⟨_, Or.inr rfl⟩ hlt
  · exact ⟨s, hst, h, hh_icc, hh_gt, hrule⟩
  · exact False.elim (not_lt_of_ge hH_nn hh_gt)

end FeasibleSet

section LowerWeightsAndCap

variable [DecidableEq I] [DecidableEq G]

/-- Weight coefficient `χ_{i, s} = N⁻¹ (O_{i-1, s} + (M_{G_i, i} / π_{G_i, i}) 1{V_i = s})` in
the linear decomposition of `Z_i(p)` (`ent:eq:Zp-linear`). -/
noncomputable def lowerObsWeight [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (π : G → ℝ) (j : I) (s : L) : ℝ :=
  ((auditedVerifiedCount v A s : ℝ) + ((remSize pop A (pop.stratum j) : ℝ) / π (pop.stratum j)) *
    (if v j = s then 1 else 0)) / (Fintype.card I : ℝ)

lemma lowerObsWeight_def [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (π : G → ℝ) (j : I) (s : L) : lowerObsWeight pop v A π j s =
      ((auditedVerifiedCount v A s : ℝ) + ((remSize pop A (pop.stratum j) : ℝ) /
        π (pop.stratum j)) * (if v j = s then 1 else 0)) / (Fintype.card I : ℝ) := by rfl

lemma lowerObsWeight_nonneg [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {π : G → ℝ} (j : I) (hπ : 0 ≤ π (pop.stratum j)) (s : L) :
    0 ≤ lowerObsWeight pop v A π j s := by
  rw [lowerObsWeight_def]
  exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) hπ) (by split_ifs <;> norm_num))) (Nat.cast_nonneg _)

theorem sum_lowerObsWeight [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (π : G → ℝ) (j : I) : ∑ s : L, lowerObsWeight pop v A π j s =
      ((A.card : ℝ) + (remSize pop A (pop.stratum j) : ℝ) / π (pop.stratum j)) /
        (Fintype.card I : ℝ) := by
  simp only [lowerObsWeight_def, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  have haud : ∑ s : L, (auditedVerifiedCount v A s : ℝ) = (A.card : ℝ) := by
    exact_mod_cast sum_auditedVerifiedCount v A
  simp [haud]

/-- Candidate-independent offset
`ϱ_i = N⁻¹ (∑_g M_{g, i} μ̂_{g, i} - M_{G_i, i} μ̂_{G_i, i} / π_{G_i, i})` (`ent:eq:Zp-linear`). -/
noncomputable def lowerObsOffset (pop : LabeledPopulation I L G) (A : Finset I) (muHat π : G → ℝ)
    (j : I) : ℝ := ((∑ g : G, (remSize pop A g : ℝ) * muHat g) -
      ((remSize pop A (pop.stratum j) : ℝ) / π (pop.stratum j)) * muHat (pop.stratum j)) /
    (Fintype.card I : ℝ)

lemma lowerObsOffset_def (pop : LabeledPopulation I L G) (A : Finset I) (muHat π : G → ℝ)
    (j : I) : lowerObsOffset pop A muHat π j = ((∑ g : G, (remSize pop A g : ℝ) * muHat g) -
      ((remSize pop A (pop.stratum j) : ℝ) / π (pop.stratum j)) * muHat (pop.stratum j)) /
      (Fintype.card I : ℝ) := by rfl

/-- **Linear decomposition `ent:eq:Zp-linear`**:
`Z_i(p) = ∑_s χ_{i, s} log (1 / p̃_s) + ϱ_i`. -/
theorem lowerEntropyObsAt_eq_sum_log [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (p : L → ℝ) (muHat π : G → ℝ) (j : I) :
    lowerEntropyObsAt pop v A p muHat π j = (∑ s : L, lowerObsWeight pop v A π j s *
      Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s)) +
        lowerObsOffset pop A muHat π j := by
  let f : L → ℝ := fun s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s)
  have h1 : ∀ s : L, lowerObsWeight pop v A π j s * f s = ((auditedVerifiedCount v A s : ℝ) *
      f s + ((remSize pop A (pop.stratum j) : ℝ) / π (pop.stratum j)) *
        ((if v j = s then 1 else 0) * f s)) / (Fintype.card I : ℝ) := fun s ↦ by
    rw [lowerObsWeight_def]; ring
  change lowerEntropyObsAt pop v A p muHat π j = (∑ s : L, lowerObsWeight pop v A π j s * f s) +
    lowerObsOffset pop A muHat π j
  simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∑ s : L, (if v j = s then (1 : ℝ) else 0) * f s = f (v j) by simp,
    ← sum_audited_comp v A f, lowerEntropyObsAt_def, lowerObsOffset_def]
  have hN := (card_I_pos pop).ne'; dsimp only [f]; field_simp [hN]; ring

/-- Lower-end stake cap (`ent:eq:lower-cap`) enforcing positivity and convexity across all
candidate compositions `p ∈ Δ^{L-1}` and `h ≤ hmax`. The `A = Finset.univ` clause extends the
bound seamlessly after all `N` records are audited. -/
def SatisfiesLowerCap (pop : LabeledPopulation I L G) (A : Finset I) (n : ℕ) (muHat pi : G → ℝ)
    (lamL hmax : ℝ) : Prop :=
  0 ≤ lamL ∧ (A = Finset.univ →
      lamL * (1 + hmax + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≤ 1) ∧
    ∀ g : G, 0 < remSize pop A g → lamL * ((n : ℝ) / (Fintype.card I : ℝ) +
      ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * pi g)) * (1 + muHat g) -
      ((Fintype.card I : ℝ))⁻¹ * ∑ k : G, (remSize pop A k : ℝ) * muHat k +
      hmax + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≤ 1

lemma satisfiesLowerCap_def (pop : LabeledPopulation I L G) (A : Finset I) (n : ℕ)
    (muHat pi : G → ℝ) (lamL hmax : ℝ) : SatisfiesLowerCap pop A n muHat pi lamL hmax =
      (0 ≤ lamL ∧ (A = Finset.univ →
        lamL * (1 + hmax + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≤ 1) ∧
      ∀ g : G, 0 < remSize pop A g → lamL * ((n : ℝ) / (Fintype.card I : ℝ) +
        ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * pi g)) * (1 + muHat g) -
        ((Fintype.card I : ℝ))⁻¹ * ∑ k : G, (remSize pop A k : ℝ) * muHat k +
        hmax + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≤ 1) := by rfl

lemma satisfiesLowerCap_iff {pop : LabeledPopulation I L G} {A : Finset I} {n : ℕ}
    {muHat pi : G → ℝ} {lamL hmax : ℝ} : SatisfiesLowerCap pop A n muHat pi lamL hmax ↔
      0 ≤ lamL ∧ (A = Finset.univ →
        lamL * (1 + hmax + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≤ 1) ∧
      ∀ g : G, 0 < remSize pop A g → lamL * ((n : ℝ) / (Fintype.card I : ℝ) +
        ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * pi g)) * (1 + muHat g) -
        ((Fintype.card I : ℝ))⁻¹ * ∑ k : G, (remSize pop A k : ℝ) * muHat k +
        hmax + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≤ 1 := by rfl

@[simp] lemma satisfiesLowerCap_zero (pop : LabeledPopulation I L G) (A : Finset I) (n : ℕ)
    (muHat pi : G → ℝ) (hmax : ℝ) : SatisfiesLowerCap pop A n muHat pi 0 hmax :=
  ⟨le_rfl, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

lemma SatisfiesLowerCap.nonneg {pop : LabeledPopulation I L G} {A : Finset I} {n : ℕ}
    {muHat pi : G → ℝ} {lamL hmax : ℝ} (h : SatisfiesLowerCap pop A n muHat pi lamL hmax) :
    0 ≤ lamL := h.1

lemma SatisfiesLowerCap.mono_hmax {pop : LabeledPopulation I L G} {A : Finset I} {n : ℕ}
    {muHat pi : G → ℝ} {lamL h₁ h₂ : ℝ} (hle : h₁ ≤ h₂)
    (h : SatisfiesLowerCap pop A n muHat pi lamL h₂) :
    SatisfiesLowerCap pop A n muHat pi lamL h₁ :=
  ⟨h.1, fun hu ↦ (mul_le_mul_of_nonneg_left (by linarith) h.1).trans (h.2.1 hu),
    fun g hg ↦ (mul_le_mul_of_nonneg_left (by linarith) h.1).trans (h.2.2 g hg)⟩

/-- Core stake-weight inequality `λ^L ∑_s χ_s ≤ 1 + λ^L (ϱ - h - c)` underlying both positivity
and profile convexity. -/
theorem lam_mul_sum_lowerObsWeight_le [DecidableEq L] {pop : LabeledPopulation I L G} (v : I → L)
    {A : Finset I} {n : ℕ} (hcard : A.card ≤ n) {muHat pi : G → ℝ} {lamL hmax h : ℝ}
    (hcap : SatisfiesLowerCap pop A n muHat pi lamL hmax) (hh : h ≤ hmax) (j : I)
    (hrem : A = Finset.univ ∨ j ∉ A) : lamL * (∑ s : L, lowerObsWeight pop v A pi j s) ≤
      1 + lamL * (lowerObsOffset pop A muHat pi j - h -
        Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) := by
  have hN := card_I_pos pop; rw [sum_lowerObsWeight, lowerObsOffset_def]
  rcases hrem with rfl | hjA
  · have hw : ((Finset.univ : Finset I).card : ℝ) / (Fintype.card I : ℝ) = 1 := by simp [hN.ne']
    simp only [remSize_univ, Nat.cast_zero, zero_div, add_zero, zero_mul, Finset.sum_const_zero,
      sub_zero, zero_sub, hw]; nlinarith [hcap.2.1 rfl, mul_le_mul_of_nonneg_left hh hcap.1]
  · have hcap_j := hcap.2.2 (pop.stratum j) ((remSize_pos_iff pop A _).mpr ⟨j, rfl, hjA⟩)
    have hnn : 0 ≤ ((n : ℝ) - A.card) / (Fintype.card I : ℝ) + (hmax - h) :=
      add_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hcard)) hN.le) (sub_nonneg.mpr hh)
    have hid : (n : ℝ) / (Fintype.card I : ℝ) + ((remSize pop A (pop.stratum j) : ℝ) /
        ((Fintype.card I : ℝ) * pi (pop.stratum j))) * (1 + muHat (pop.stratum j)) -
        ((Fintype.card I : ℝ))⁻¹ * ∑ k : G, (remSize pop A k : ℝ) * muHat k + hmax +
        Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)) =
        ((A.card : ℝ) + (remSize pop A (pop.stratum j) : ℝ) / pi (pop.stratum j)) /
          (Fintype.card I : ℝ) - ((∑ g : G, (remSize pop A g : ℝ) * muHat g -
            (remSize pop A (pop.stratum j) : ℝ) / pi (pop.stratum j) * muHat (pop.stratum j)) /
          (Fintype.card I : ℝ) - h - Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) +
        (((n : ℝ) - A.card) / (Fintype.card I : ℝ) + (hmax - h)) := by
      rw [mul_comm (Fintype.card I : ℝ) _, ← div_div]; field_simp [hN.ne']; ring
    rw [hid] at hcap_j; linarith [mul_nonneg hcap.1 hnn]

/-- Strict positivity of every lower-end factor `1 + λ^L (Z(p) - h - c)` for all `p ∈ Δ^{L-1}`
and `h ≤ hmax` under `SatisfiesLowerCap`. -/
theorem lowerEntropyFactor_pos {pop : LabeledPopulation I L G} (v : I → L) {A : Finset I}
    {n : ℕ} (hcard : A.card ≤ n) {muHat pi : G → ℝ} {lamL hmax h : ℝ}
    (hcap : SatisfiesLowerCap pop A n muHat pi lamL hmax) (hh : h ≤ hmax) {p : L → ℝ}
    (hp₀ : ∀ s, 0 ≤ p s) (hp₁ : ∑ s : L, p s = 1) (j : I)
    (hrem : A = Finset.univ ∨ (j ∉ A ∧ 0 < pi (pop.stratum j))) :
    0 < 1 + lamL * (lowerEntropyObsAt pop v A p muHat pi j - h -
      Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) := by
  classical
  have : Nonempty L := pop.nonemptyLabels; have hN := card_I_pos pop
  have hsum_w_pos : 0 < ∑ s : L, lowerObsWeight pop v A pi j s := by
    rw [sum_lowerObsWeight]; rcases hrem with rfl | ⟨hjA, hpi⟩
    · simp [remSize_univ, hN.ne']
    · exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos
        (Nat.cast_pos.mpr ((remSize_pos_iff pop A _).mpr ⟨j, rfl, hjA⟩)) hpi)) hN
  have hJ_nn : 0 ≤ ∑ s : L, lowerObsWeight pop v A pi j s *
      Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s) := by
    refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_ (by
      obtain ⟨hlo, hhi⟩ := smoothedCandProp_bounds hN hp₀ hp₁ s
      exact Real.log_nonneg ((one_le_div (lt_of_lt_of_le (by positivity) hlo)).mpr hhi))
    rcases hrem with rfl | ⟨_, hpi⟩
    · rw [lowerObsWeight_def, remSize_univ]; simpa using div_nonneg (Nat.cast_nonneg _) hN.le
    · exact lowerObsWeight_nonneg pop v A j hpi.le s
  have hcap_le := lam_mul_sum_lowerObsWeight_le v hcard hcap hh j (hrem.imp id And.left)
  rw [lowerEntropyObsAt_eq_sum_log]; by_cases hlam0 : lamL = 0
  · simp [hlam0]
  · linarith [mul_pos (lt_of_le_of_ne hcap.1 (Ne.symm hlam0)) hsum_w_pos, mul_nonneg hcap.1 hJ_nn]

section LowerProcess

variable {Ω : Type*}

section LowerProcessDecls

variable (pop : LabeledPopulation I L G) (v : I → L) (audited : ℕ → Ω → Finset I)
  (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ) (lamL : ℕ → Ω → ℝ) (p : L → ℝ)

/-- Lower-end e-process `E^L_t(p; h) = ∏_{i < t} (1 + λ^L_i (Z_i(p) - h - c))`
(`ent:app:lower`). -/
noncomputable def lowerEntropyEProcess (h : ℝ) : ℕ → Ω → ℝ :=
  bettingWealthProcess (fun n ω ↦ lowerEntropyObsAt pop v (audited n ω) p (muHat n ω)
    (pi n ω) (rec n ω)) lamL (h + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))

lemma lowerEntropyEProcess_def (h : ℝ) (t : ℕ) (ω : Ω) :
    lowerEntropyEProcess pop v audited rec pi muHat lamL p h t ω = bettingWealthProcess
      (fun n ω ↦ lowerEntropyObsAt pop v (audited n ω) p (muHat n ω) (pi n ω) (rec n ω))
      lamL (h + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) t ω := by rfl

@[simp] lemma lowerEntropyEProcess_zero (h : ℝ) :
    lowerEntropyEProcess pop v audited rec pi muHat lamL p h 0 = 1 := by
  ext ω; rw [lowerEntropyEProcess_def, bettingWealthProcess_zero]

@[simp] lemma lowerEntropyEProcess_succ (h : ℝ) (t : ℕ) (ω : Ω) :
    lowerEntropyEProcess pop v audited rec pi muHat lamL p h (t + 1) ω =
      lowerEntropyEProcess pop v audited rec pi muHat lamL p h t ω * (1 + lamL t ω *
        (lowerEntropyObsAt pop v (audited t ω) p (muHat t ω) (pi t ω) (rec t ω) - h -
          Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))) := by
  rw [lowerEntropyEProcess_def, bettingWealthProcess_succ, ← lowerEntropyEProcess_def]; ring

/-- Lower-end log wealth profile `F_t(p; h) = log E^L_t(p; h)` (`ent:app:lower`). -/
noncomputable def lowerLogProfile (h : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.log (lowerEntropyEProcess pop v audited rec pi muHat lamL p h t ω)

lemma lowerLogProfile_def (h : ℝ) (t : ℕ) (ω : Ω) :
    lowerLogProfile pop v audited rec pi muHat lamL p h t ω =
      Real.log (lowerEntropyEProcess pop v audited rec pi muHat lamL p h t ω) := by rfl

theorem lowerLogProfile_eq_sum_log (h : ℝ) (t : ℕ) (ω : Ω)
    (hne : ∀ i < t, 1 + lamL i ω * (lowerEntropyObsAt pop v (audited i ω) p (muHat i ω)
      (pi i ω) (rec i ω) - h - Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≠ 0) :
    lowerLogProfile pop v audited rec pi muHat lamL p h t ω = ∑ i ∈ Finset.range t, Real.log
      (1 + lamL i ω * (lowerEntropyObsAt pop v (audited i ω) p (muHat i ω) (pi i ω) (rec i ω) -
        h - Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))) := by
  rw [lowerLogProfile_def, lowerEntropyEProcess_def, bettingWealthProcess_eq_prod]
  simpa only [sub_add_eq_sub_sub] using Real.log_prod (s := Finset.range t)
    (f := fun i ↦ 1 + lamL i ω * (lowerEntropyObsAt pop v (audited i ω) p (muHat i ω)
      (pi i ω) (rec i ω) - (h + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))))
    (fun i hi ↦ by simpa only [sub_add_eq_sub_sub] using hne i (Finset.mem_range.mp hi))

lemma lowerEntropyEProcess_pos (h : ℝ) (t : ℕ) (ω : Ω)
    (hfac : ∀ i < t, 0 < 1 + lamL i ω * (lowerEntropyObsAt pop v (audited i ω) p (muHat i ω)
      (pi i ω) (rec i ω) - h - Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))) :
    0 < lowerEntropyEProcess pop v audited rec pi muHat lamL p h t ω := by
  rw [lowerEntropyEProcess_def, bettingWealthProcess_eq_prod]
  exact Finset.prod_pos fun i hi ↦ by
    simpa only [sub_add_eq_sub_sub] using hfac i (Finset.mem_range.mp hi)

lemma lowerEntropyEProcess_antitoneOn {hmax : ℝ} (t : ℕ) (ω : Ω) (hlam : ∀ i < t, 0 ≤ lamL i ω)
    (hfac : ∀ i < t, 0 ≤ 1 + lamL i ω * (lowerEntropyObsAt pop v (audited i ω) p (muHat i ω)
      (pi i ω) (rec i ω) - hmax -
        Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))) : AntitoneOn
      (fun h ↦ lowerEntropyEProcess pop v audited rec pi muHat lamL p h t ω) (Set.Iic hmax) := by
  intro h₁ _ h₂ hh₂ hle; simp only [lowerEntropyEProcess_def, bettingWealthProcess_eq_prod]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hi' := Finset.mem_range.mp hi; have : h₂ ≤ hmax := hh₂
    linarith [hfac i hi', mul_le_mul_of_nonneg_left (show _ - hmax - _ ≤ _ - (h₂ + _) by
      linarith) (hlam i hi')]
  · have hi' := Finset.mem_range.mp hi
    linarith [mul_le_mul_of_nonneg_left (show _ - (h₂ + _) ≤ _ - (h₁ + _) by linarith) (hlam i hi')]

lemma lowerLogProfile_antitoneOn {hmax : ℝ} (t : ℕ) (ω : Ω) (hlam : ∀ i < t, 0 ≤ lamL i ω)
    (hfac : ∀ i < t, 0 < 1 + lamL i ω * (lowerEntropyObsAt pop v (audited i ω) p (muHat i ω)
      (pi i ω) (rec i ω) - hmax -
        Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))) : AntitoneOn
      (fun h ↦ lowerLogProfile pop v audited rec pi muHat lamL p h t ω) (Set.Iic hmax) := by
  intro h₁ hh₁ h₂ hh₂ hle; dsimp only
  have hpos₂ := lowerEntropyEProcess_pos pop v audited rec pi muHat lamL p h₂ t ω fun i hi ↦ by
    have : h₂ ≤ hmax := hh₂
    linarith [hfac i hi, mul_le_mul_of_nonneg_left (show _ - hmax - _ ≤ _ - h₂ - _ by linarith)
      (hlam i hi)]
  rw [lowerLogProfile_def, lowerLogProfile_def]
  exact Real.log_le_log hpos₂ (lowerEntropyEProcess_antitoneOn pop v audited rec pi muHat lamL p t
    ω hlam (fun i hi ↦ (hfac i hi).le) hh₁ hh₂ hle)

end LowerProcessDecls

private lemma ae_lowerEntropyFactor_pos {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi)
    (v : I → L) (muHat : ℕ → Ω → G → ℝ) (lamL : ℕ → Ω → ℝ) {hmax : ℕ → Ω → ℝ} {h : ℝ}
    (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap pop (audited n ω) n (muHat n ω) (pi n ω)
      (lamL n ω) (hmax n ω)) (hh : ∀ n, ∀ᵐ ω ∂P, h ≤ hmax n ω) {p : L → ℝ} (hp₀ : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s : L, p s = 1) (n : ℕ) : ∀ᵐ ω ∂P, 0 < 1 + lamL n ω * (lowerEntropyObsAt pop v
      (audited n ω) p (muHat n ω) (pi n ω) (rec n ω) - h -
        Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) := by
  filter_upwards [hAudit.ae_univ_or_notMem_and_pi_pos n, hcap n, hh n] with ω hrem hcapω hhω
  exact lowerEntropyFactor_pos v (hAudit.audited_card_le n ω) hcapω hhω hp₀ hp₁ (rec n ω) hrem

section LowerValidity

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] [DecidableEq L]

section LowerValidityDecls

variable {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
  {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
  {muHat : ℕ → Ω → G → ℝ} (hmu_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat n ω g))
  (hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C) {lamL : ℕ → Ω → ℝ}
  (hlam_m : ∀ n, StronglyMeasurable[ℱ n] (lamL n))

include hAudit hmu_m hmu_bdd hlam_m

/-- Under `SatisfiesLowerCap`, `E^L_t(p^\star; H^\star)` is a test supermartingale whenever
`H^\star ≤ hmax_t` (for instance `hmax_t = log |L|` or cross-capped `U_{t-1}`). -/
theorem isTestSupermartingale_lowerEntropyEProcess {hmax : ℕ → Ω → ℝ}
    (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap pop (audited n ω) n (muHat n ω) (pi n ω)
      (lamL n ω) (hmax n ω)) (hhmax : ∀ n, ∀ᵐ ω ∂P, shannonVec (correctedProp fun r₀ s ↦
      (confusionMatrix pop v r₀ s : ℝ)) ≤ hmax n ω) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    IsTestSupermartingale (lowerEntropyEProcess pop v audited rec pi muHat lamL pstar
      (shannonVec pstar)) ℱ P := by
  intro pstar
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp
    (pstar_mem_stdSimplex pop v)
  have hfac_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lamL n ω * (lowerEntropyObsAt pop v (audited n ω) pstar
      (muHat n ω) (pi n ω) (rec n ω) - (shannonVec pstar + Real.log
        (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))) := fun n ↦
    (ae_lowerEntropyFactor_pos hAudit v muHat lamL hcap hhmax hp₀ hp₁ n).mono fun _ h ↦ by
      change (0 : ℝ) ≤ _; linarith
  exact isTestSupermartingale_bettingWealthProcess
    (fun n ↦ stronglyMeasurable_lowerEntropyObs hAudit n v pstar (hmu_m n))
    (fun n ↦ lowerEntropyObs_integrable hAudit n v pstar (hmu_m n) (hmu_bdd n))
    hlam_m hfac_nn (fun n ↦ (hcap n).mono fun _ hω ↦ hω.1)
    (fun n ↦ lowerEntropyObs_condExp_true_le hAudit n v (hmu_m n) (hmu_bdd n))

theorem isEProcess_lowerEntropyEProcess {hmax : ℕ → Ω → ℝ}
    (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap pop (audited n ω) n (muHat n ω) (pi n ω)
      (lamL n ω) (hmax n ω)) (hhmax : ∀ n, ∀ᵐ ω ∂P, shannonVec (correctedProp fun r₀ s ↦
      (confusionMatrix pop v r₀ s : ℝ)) ≤ hmax n ω) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    IsEProcess (lowerEntropyEProcess pop v audited rec pi muHat lamL pstar (shannonVec pstar))
      ℱ P :=
  (isTestSupermartingale_lowerEntropyEProcess hAudit v hmu_m hmu_bdd hlam_m hcap hhmax).isEProcess

lemma lowerEntropyBound_compl_le_of_ruleOut (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap
      pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω) (Real.log (Fintype.card L)))
    {αm : ℝ} (hαm : 0 < αm) {ruleOut : ℕ → Ω → ℝ → Prop}
    (hcert : ∀ᵐ ω ∂P, ∀ s h, h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)) → ruleOut s ω h →
      ∀ p ∈ feasibleCompSet pop v (audited s ω), Real.log (1 / αm) ≤
        lowerLogProfile pop v audited rec pi muHat lamL p h s ω) {L_bound : ℕ → Ω → ℝ}
    (hL_rule : ∀ᵐ ω ∂P, ∀ t : ℕ, shannonVec (correctedProp fun r₀ s ↦
      (confusionMatrix pop v r₀ s : ℝ)) < L_bound t ω → ∃ s ≤ t, ∃ h ∈ Set.Icc (0 : ℝ)
        (Real.log (Fintype.card L)), shannonVec (correctedProp fun r₀ s ↦
          (confusionMatrix pop v r₀ s : ℝ)) < h ∧ ruleOut s ω h) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    P.real {ω | ∀ t : ℕ, L_bound t ω ≤ shannonVec pstar}ᶜ ≤ αm := by
  intro pstar
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp
    (pstar_mem_stdSimplex pop v)
  obtain ⟨_, hH_le⟩ := shannonVec_bounds hp₀ hp₁
  have hville := (isEProcess_lowerEntropyEProcess hAudit v hmu_m hmu_bdd hlam_m
    (hmax := fun _ _ ↦ Real.log (Fintype.card L)) hcap
    (fun _ ↦ Eventually.of_forall fun _ ↦ hH_le)).measureReal_exists_one_div_le hαm
  have hae_good := ae_all_iff.mpr fun n ↦ ((hcap n).mono fun _ hω ↦ hω.1).and
    (ae_lowerEntropyFactor_pos hAudit v muHat lamL (hmax := fun _ _ ↦ Real.log (Fintype.card L))
      hcap (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) hp₀ hp₁ n)
  refine (measureReal_mono_ae ?_).trans hville
  filter_upwards [hae_good, hcert, hL_rule] with ω hgood hcertω hLω hnot
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hnot
  obtain ⟨t, ht⟩ := hnot; obtain ⟨s, _, h, hh_icc, hh_gt, hrule⟩ := hLω t ht
  have hlog_H := (hcertω s h hh_icc hrule pstar
    (correctedProp_mem_feasibleCompSet pop v _)).trans (lowerLogProfile_antitoneOn pop v audited
    rec pi muHat lamL pstar (hmax := Real.log (Fintype.card L)) s ω (fun i _ ↦ (hgood i).1)
    (fun i _ ↦ (hgood i).2) hH_le hh_icc.2 hh_gt.le)
  have hE_pos := lowerEntropyEProcess_pos pop v audited rec pi muHat lamL pstar
    (shannonVec pstar) s ω fun i _ ↦ by
      linarith [(hgood i).2, mul_le_mul_of_nonneg_left (show _ - Real.log (Fintype.card L) - _ ≤
        _ - shannonVec pstar - _ by linarith) (hgood i).1]
  dsimp only at hlog_H
  exact ⟨s, by rwa [lowerLogProfile_def, Real.log_le_log_iff (one_div_pos.mpr hαm) hE_pos] at
    hlog_H⟩

/-- Abstract form of **Theorem `ent:thm:lower`** for any sequence `L_t` bounded above by a
certified lower-bound rejection rule `ruleOut`. -/
theorem lowerEntropyBound_valid_of_ruleOut (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap
      pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω) (Real.log (Fintype.card L)))
    {αm : ℝ} (hαm : 0 < αm) {ruleOut : ℕ → Ω → ℝ → Prop}
    (hcert : ∀ᵐ ω ∂P, ∀ s h, h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)) → ruleOut s ω h →
      ∀ p ∈ feasibleCompSet pop v (audited s ω), Real.log (1 / αm) ≤
        lowerLogProfile pop v audited rec pi muHat lamL p h s ω) {L_bound : ℕ → Ω → ℝ}
    (hL_rule : ∀ᵐ ω ∂P, ∀ t : ℕ, shannonVec (correctedProp fun r₀ s ↦
      (confusionMatrix pop v r₀ s : ℝ)) < L_bound t ω → ∃ s ≤ t, ∃ h ∈ Set.Icc (0 : ℝ)
        (Real.log (Fintype.card L)), shannonVec (correctedProp fun r₀ s ↦
          (confusionMatrix pop v r₀ s : ℝ)) < h ∧ ruleOut s ω h) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    1 - αm ≤ P.real {ω | ∀ t : ℕ, L_bound t ω ≤ shannonVec pstar} :=
  one_sub_le_measureReal_of_compl_le
    (lowerEntropyBound_compl_le_of_ruleOut hAudit v hmu_m hmu_bdd hlam_m hcap hαm hcert hL_rule)

/-- **Theorem `ent:thm:lower` (Lower confidence sequence)**: for any `α_- > 0`, predictable stakes
satisfying the lower cap at `hmax = log |L|`, and any certified lower-bound rule `ruleOut`,
`P{L_t ≤ H^\star ∀ t} ≥ 1 - α_-`. -/
theorem lowerEntropyBound_valid (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap
      pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω) (Real.log (Fintype.card L)))
    {αm : ℝ} (hαm : 0 < αm) {ruleOut : ℕ → Ω → ℝ → Prop}
    (hcert : ∀ᵐ ω ∂P, ∀ s h, h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)) → ruleOut s ω h →
      ∀ p ∈ feasibleCompSet pop v (audited s ω), Real.log (1 / αm) ≤
        lowerLogProfile pop v audited rec pi muHat lamL p h s ω) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    let L_b := lowerEntropyBound ruleOut (Fintype.card L)
    1 - αm ≤ P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar} :=
  lowerEntropyBound_valid_of_ruleOut hAudit v hmu_m hmu_bdd hlam_m hcap hαm hcert
    (Eventually.of_forall (ae_lowerEntropyBound_rule v ruleOut))

end LowerValidityDecls

/-- **Two-sided anytime-valid guarantee (`ent:eq:goal`)**: splitting the error budget as
`α = α_- + α_+` gives `P{L_t ≤ H^\star ≤ U_t ∀ t} ≥ 1 - α_- - α_+`. -/
theorem twoSidedEntropyCS_valid {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi)
    (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {r : ℕ → Ω → L → ℝ}
    (hr_m : ∀ n s, StronglyMeasurable[ℱ n] (fun ω ↦ r n ω s))
    (hr_bdd : ∀ n, ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r n ω s)| ≤ B)
    (hr_simplex : ∀ n, ∀ᵐ ω ∂P, (∀ s, 0 < r n ω s) ∧ ∑ s : L, r n ω s ≤ 1)
    {lamU : ℕ → Ω → ℝ} (hlamU_m : ∀ n, StronglyMeasurable[ℱ n] (lamU n))
    (hcapU : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap
      (upperEntropyRange pop v (audited n ω) (q n ω) (r n ω) (pi n ω)) 0 (lamU n ω))
    {muHat : ℕ → Ω → G → ℝ} (hmu_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat n ω g))
    (hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C) {lamL : ℕ → Ω → ℝ}
    (hlamL_m : ∀ n, StronglyMeasurable[ℱ n] (lamL n)) (hcapL : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap
      pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω) (Real.log (Fintype.card L)))
    {αm αp : ℝ} (hαm : 0 < αm) (hαp : 0 < αp) {ruleOut : ℕ → Ω → ℝ → Prop}
    (hcert : ∀ᵐ ω ∂P, ∀ s h, h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)) → ruleOut s ω h →
      ∀ p ∈ feasibleCompSet pop v (audited s ω), Real.log (1 / αm) ≤
        lowerLogProfile pop v audited rec pi muHat lamL p h s ω) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    let L_b := lowerEntropyBound ruleOut (Fintype.card L)
    let U := upperEntropyBound (upperEntropyEProcess pop v audited rec pi q r lamU)
      (Fintype.card L) αp
    1 - αm - αp ≤ P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar ∧ shannonVec pstar ≤ U t ω} := by
  intro pstar L_b U
  have hLc := lowerEntropyBound_compl_le_of_ruleOut hAudit v hmu_m hmu_bdd hlamL_m hcapL hαm hcert
    (Eventually.of_forall (ae_lowerEntropyBound_rule v ruleOut))
  have hUc := upperEntropyBound_compl_le hAudit v hq_m hq_bdd hr_m hr_bdd hr_simplex hlamU_m
    hcapU hαp
  have hsub : {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar ∧ shannonVec pstar ≤ U t ω}ᶜ ⊆
      {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar}ᶜ ∪
        {ω | ∀ t : ℕ, shannonVec pstar ≤ U t ω}ᶜ := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_forall, not_and] at hω ⊢
    obtain ⟨t, ht⟩ := hω
    by_cases h1 : L_b t ω ≤ shannonVec pstar <;> [exact Or.inr ⟨t, ht h1⟩; exact Or.inl ⟨t, h1⟩]
  exact (by linarith [one_sub_le_measureReal_of_compl_le ((measureReal_mono hsub
    (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans (add_le_add hLc hUc)))])

end LowerValidity

end LowerProcess

end LowerWeightsAndCap

end LowerConfidenceSequence

end Papers.arxiv_2610_33262
