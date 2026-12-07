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

public import Papers.arxiv_2610_33262.ConvexProfile

/-!
# Cross-Capped Entropy Stakes, One-Sided Ceilings, and Hyperbolic-Tangent Reporting

This module formalizes the cross-capped stakes theorem (`ent:prop:cross`), the one-sided
predictable-ceiling remark, a concrete measurable finite-grid cross-capped confidence sequence
(`crossGridLower` / `crossGridUpper`), and the `Real.artanh` report width characterization
(`ent:prop:report`) from `arXiv:2610.33262v2`.

## Main declarations

- `Papers.arxiv_2610_33262.stoppedUpperStake`,
  `Papers.arxiv_2610_33262.stoppedLowerStake`
- `Papers.arxiv_2610_33262.isTestSupermartingale_stoppedUpperEntropyEProcess`,
  `Papers.arxiv_2610_33262.isTestSupermartingale_stoppedLowerEntropyEProcess`
- `Papers.arxiv_2610_33262.crossCappedEntropyCS_valid`,
  `Papers.arxiv_2610_33262.oneSidedCeilingLowerEntropy_valid`
- `Papers.arxiv_2610_33262.crossGridPrefix`,
  `Papers.arxiv_2610_33262.crossGridLower`,
  `Papers.arxiv_2610_33262.crossGridUpper`,
  `Papers.arxiv_2610_33262.crossGrid_entropyCS_valid`
- `Papers.arxiv_2610_33262.two_mul_artanh_eq_log`,
  `Papers.arxiv_2610_33262.relMarginOfError_exp_le_artanh_iff`,
  `Papers.arxiv_2610_33262.two_mul_artanh_five_pct_eq_log`

## Source correspondence

- `appendices/confidence_sequences_appendices.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2610_33262

/-! ### Private measurability, measure, and list-extremum helpers -/

section Helpers

private lemma stronglyMeasurable_ite_cross {Ω : Type*} {m : MeasurableSpace Ω} {p : Ω → Prop}
    [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω}) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ if p ω then f ω else g ω) := by
  have heq : (fun ω ↦ if p ω then f ω else g ω) =
      fun ω ↦ {ω | p ω}.indicator f ω + {ω | p ω}ᶜ.indicator g ω := by
    ext ω; by_cases h : p ω <;> simp [h]
  exact heq ▸ (hf.indicator hp).fun_add (hg.indicator hp.compl)

private lemma measureReal_mono_ae_cross {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (hst : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae
    (hst.mono fun _ hω ↦ by simpa only [le_Prop_eq] using hω))

private lemma one_sub_le_measureReal_of_compl_le_cross {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} {α : ℝ} (hc : P.real sᶜ ≤ α) :
    1 - α ≤ P.real s := by
  have hle : (1 : ℝ) ≤ P.real s + P.real sᶜ := by
    simpa only [Set.union_compl_self, probReal_univ] using measureReal_union_le (μ := P) s sᶜ
  linarith

private lemma foldl_max_ge (l : List ℝ) (init : ℝ) (c : ℝ → Prop) [∀ h, Decidable (c h)] :
    init ≤ l.foldl (fun acc h ↦ if c h then max acc h else acc) init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    by_cases hca : c a
    · simp only [hca, ↓reduceIte]
      exact (le_max_left init a).trans (ih (max init a))
    · simp only [hca, ↓reduceIte]
      exact ih init

private lemma lt_foldl_max_imp (l : List ℝ) (init x : ℝ) (c : ℝ → Prop) [∀ h, Decidable (c h)]
    (hx : x < l.foldl (fun acc h ↦ if c h then max acc h else acc) init) :
    x < init ∨ ∃ h ∈ l, c h ∧ x < h := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil] at hx; exact Or.inl hx
  | cons a t ih =>
    simp only [List.foldl_cons] at hx
    by_cases hca : c a
    · simp only [hca, ↓reduceIte] at hx
      rcases ih (max init a) hx with hlt | ⟨h, hm, hc, hh⟩
      · rcases lt_max_iff.mp hlt with hi | ha
        · exact Or.inl hi
        · exact Or.inr ⟨a, List.mem_cons_self, hca, ha⟩
      · exact Or.inr ⟨h, List.mem_cons_of_mem a hm, hc, hh⟩
    · simp only [hca, ↓reduceIte] at hx
      rcases ih init hx with hlt | ⟨h, hm, hc, hh⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨h, List.mem_cons_of_mem a hm, hc, hh⟩

private lemma foldl_min_le (l : List ℝ) (init : ℝ) (c : ℝ → Prop) [∀ h, Decidable (c h)] :
    l.foldl (fun acc h ↦ if c h then min acc h else acc) init ≤ init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    by_cases hca : c a
    · simp only [hca, ↓reduceIte]
      exact (ih (min init a)).trans (min_le_left init a)
    · simp only [hca, ↓reduceIte]
      exact ih init

private lemma foldl_min_lt_imp (l : List ℝ) (init x : ℝ) (c : ℝ → Prop) [∀ h, Decidable (c h)]
    (hx : l.foldl (fun acc h ↦ if c h then min acc h else acc) init < x) :
    init < x ∨ ∃ h ∈ l, c h ∧ h < x := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil] at hx; exact Or.inl hx
  | cons a t ih =>
    simp only [List.foldl_cons] at hx
    by_cases hca : c a
    · simp only [hca, ↓reduceIte] at hx
      rcases ih (min init a) hx with hlt | ⟨h, hm, hc, hh⟩
      · rcases min_lt_iff.mp hlt with hi | ha
        · exact Or.inl hi
        · exact Or.inr ⟨a, List.mem_cons_self, hca, ha⟩
      · exact Or.inr ⟨h, List.mem_cons_of_mem a hm, hc, hh⟩
    · simp only [hca, ↓reduceIte] at hx
      rcases ih init hx with hlt | ⟨h, hm, hc, hh⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨h, List.mem_cons_of_mem a hm, hc, hh⟩

private lemma stronglyMeasurable_foldl_max {Ω : Type*} {m : MeasurableSpace Ω} (l : List ℝ)
    (c : ℝ → Ω → Prop) [∀ h ω, Decidable (c h ω)]
    (hc : ∀ h ∈ l, MeasurableSet[m] {ω | c h ω})
    {init : Ω → ℝ} (hinit : StronglyMeasurable[m] init) :
    StronglyMeasurable[m] (fun ω ↦ l.foldl
      (fun acc h ↦ if c h ω then max acc h else acc) (init ω)) := by
  induction l generalizing init with
  | nil => simpa using hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    refine ih (fun h hm ↦ hc h (List.mem_cons_of_mem a hm)) ?_
    exact stronglyMeasurable_ite_cross (hc a List.mem_cons_self)
      (hinit.sup stronglyMeasurable_const) hinit

private lemma stronglyMeasurable_foldl_min {Ω : Type*} {m : MeasurableSpace Ω} (l : List ℝ)
    (c : ℝ → Ω → Prop) [∀ h ω, Decidable (c h ω)]
    (hc : ∀ h ∈ l, MeasurableSet[m] {ω | c h ω})
    {init : Ω → ℝ} (hinit : StronglyMeasurable[m] init) :
    StronglyMeasurable[m] (fun ω ↦ l.foldl
      (fun acc h ↦ if c h ω then min acc h else acc) (init ω)) := by
  induction l generalizing init with
  | nil => simpa using hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    refine ih (fun h hm ↦ hc h (List.mem_cons_of_mem a hm)) ?_
    exact stronglyMeasurable_ite_cross (hc a List.mem_cons_self)
      (hinit.inf stronglyMeasurable_const) hinit

end Helpers

/-! ### Stopped stakes and cross-capped entropy confidence sequences (`ent:prop:cross`) -/

section StoppedStakes

/-- Stopped upper stake `λ^{U'}_n = λ^U_n 1{L_n ≤ H⋆}` (`ent:prop:cross`). -/
noncomputable def stoppedUpperStake {Ω : Type*} (L_b : ℕ → Ω → ℝ) (Hstar : ℝ)
    (lamU : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if L_b n ω ≤ Hstar then lamU n ω else 0

lemma stoppedUpperStake_apply {Ω : Type*} (L_b : ℕ → Ω → ℝ) (Hstar : ℝ)
    (lamU : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stoppedUpperStake L_b Hstar lamU n ω = if L_b n ω ≤ Hstar then lamU n ω else 0 := by rfl

/-- Stopped lower stake `λ^{L'}_n = λ^L_n 1{H⋆ ≤ U_n}` (`ent:prop:cross`). -/
noncomputable def stoppedLowerStake {Ω : Type*} (U_b : ℕ → Ω → ℝ) (Hstar : ℝ)
    (lamL : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if Hstar ≤ U_b n ω then lamL n ω else 0

lemma stoppedLowerStake_apply {Ω : Type*} (U_b : ℕ → Ω → ℝ) (Hstar : ℝ)
    (lamL : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stoppedLowerStake U_b Hstar lamL n ω = if Hstar ≤ U_b n ω then lamL n ω else 0 := by rfl

private lemma upperEntropyEProcess_stopped_eq {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi : ℕ → Ω → G → ℝ)
    (q : ℕ → Ω → G → L → ℝ) (r : ℕ → Ω → L → ℝ) (L_b lamU : ℕ → Ω → ℝ) (Hstar : ℝ)
    {t : ℕ} {ω : Ω} (h_le : ∀ i < t, L_b i ω ≤ Hstar) :
    upperEntropyEProcess pop v audited rec pi q r (stoppedUpperStake L_b Hstar lamU) Hstar t ω =
      upperEntropyEProcess pop v audited rec pi q r lamU Hstar t ω := by
  simp only [upperEntropyEProcess_def, bettingWealthProcess_eq_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [stoppedUpperStake_apply]; simp only [h_le i hi', ↓reduceIte]

private lemma lowerEntropyEProcess_stopped_eq {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (U_b lamL : ℕ → Ω → ℝ) (p : L → ℝ) (Hstar : ℝ) {t : ℕ} {ω : Ω}
    (h_le : ∀ i < t, Hstar ≤ U_b i ω) :
    lowerEntropyEProcess pop v audited rec pi muHat (stoppedLowerStake U_b Hstar lamL) p Hstar t ω =
      lowerEntropyEProcess pop v audited rec pi muHat lamL p Hstar t ω := by
  simp only [lowerEntropyEProcess_def, bettingWealthProcess_eq_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [stoppedLowerStake_apply]; simp only [h_le i hi', ↓reduceIte]

section Supermartingales

variable {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem stronglyMeasurable_stoppedUpperStake {L_b lamU : ℕ → Ω → ℝ} {Hstar : ℝ}
    (hL_m : ∀ n, StronglyMeasurable[ℱ n] (L_b n))
    (hlamU_m : ∀ n, StronglyMeasurable[ℱ n] (lamU n)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (stoppedUpperStake L_b Hstar lamU n) :=
  stronglyMeasurable_ite_cross
    (@measurableSet_le _ _ _ _ _ (ℱ n) _ _ _ _ _ (hL_m n).measurable
      (@measurable_const ℝ Ω _ (ℱ n) Hstar))
    (hlamU_m n) stronglyMeasurable_const

theorem stronglyMeasurable_stoppedLowerStake {U_b lamL : ℕ → Ω → ℝ} {Hstar : ℝ}
    (hU_m : ∀ n, StronglyMeasurable[ℱ n] (U_b n))
    (hlamL_m : ∀ n, StronglyMeasurable[ℱ n] (lamL n)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (stoppedLowerStake U_b Hstar lamL n) :=
  stronglyMeasurable_ite_cross
    (@measurableSet_le _ _ _ _ _ (ℱ n) _ _ _ _ _ (@measurable_const ℝ Ω _ (ℱ n) Hstar)
      (hU_m n).measurable)
    (hlamL_m n) stronglyMeasurable_const

/-- Under the cross-capped upper cap `SatisfiesUpperCap Z̄^U_n (L_n) λ^U_n`, the stopped upper
process `E^{U'}_t(H⋆)` is a test supermartingale regardless of whether `L_n ≤ H⋆` persists
(`ent:prop:cross`). -/
theorem isTestSupermartingale_stoppedUpperEntropyEProcess [DecidableEq L]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
    {q : ℕ → Ω → G → L → ℝ} (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {r : ℕ → Ω → L → ℝ}
    (hr_m : ∀ n s, StronglyMeasurable[ℱ n] (fun ω ↦ r n ω s))
    (hr_bdd : ∀ n, ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r n ω s)| ≤ B)
    (hr_simplex : ∀ n, ∀ᵐ ω ∂P, (∀ s, 0 < r n ω s) ∧ ∑ s : L, r n ω s ≤ 1)
    {L_b lamU : ℕ → Ω → ℝ} (hL_m : ∀ n, StronglyMeasurable[ℱ n] (L_b n))
    (hlamU_m : ∀ n, StronglyMeasurable[ℱ n] (lamU n))
    (hcapU : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap
      (upperEntropyRange pop v (audited n ω) (q n ω) (r n ω) (pi n ω)) (L_b n ω) (lamU n ω)) :
    let Hstar := shannonVec (correctedProp fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    IsTestSupermartingale (upperEntropyEProcess pop v audited rec pi q r
      (stoppedUpperStake L_b Hstar lamU) Hstar) ℱ P := by
  intro Hstar
  refine isTestSupermartingale_upperEntropyEProcess hAudit v hq_m hq_bdd hr_m hr_bdd hr_simplex
    (stronglyMeasurable_stoppedUpperStake hL_m hlamU_m) (hmin := fun _ _ ↦ Hstar) ?_ le_rfl
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
  intro n; filter_upwards [hcapU n] with ω hcapω
  rw [stoppedUpperStake_apply]; split_ifs with hLH
  · exact hcapω.mono_hmin hLH
  · exact satisfiesUpperCap_zero _ _

/-- Under the cross-capped lower cap `SatisfiesLowerCap ... λ^L_n (U_n)`, the stopped lower
process `E^{L'}_t(p^\star; H⋆)` is a test supermartingale regardless of whether `H⋆ ≤ U_n`
persists (`ent:prop:cross`). -/
theorem isTestSupermartingale_stoppedLowerEntropyEProcess [DecidableEq L]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
    {muHat : ℕ → Ω → G → ℝ} (hmu_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat n ω g))
    (hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C)
    {U_b lamL : ℕ → Ω → ℝ} (hU_m : ∀ n, StronglyMeasurable[ℱ n] (U_b n))
    (hlamL_m : ∀ n, StronglyMeasurable[ℱ n] (lamL n))
    (hcapL : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap
      pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω) (U_b n ω)) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    let Hstar := shannonVec pstar
    IsTestSupermartingale (lowerEntropyEProcess pop v audited rec pi muHat
      (stoppedLowerStake U_b Hstar lamL) pstar Hstar) ℱ P := by
  intro pstar Hstar
  refine isTestSupermartingale_lowerEntropyEProcess hAudit v hmu_m hmu_bdd
    (stronglyMeasurable_stoppedLowerStake hU_m hlamL_m) (hmax := fun _ _ ↦ Hstar) ?_
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
  intro n; filter_upwards [hcapL n] with ω hcapω
  rw [stoppedLowerStake_apply]; split_ifs with hHU
  · exact hcapω.mono_hmax hHU
  · exact satisfiesLowerCap_zero pop (audited n ω) n (muHat n ω) (pi n ω) Hstar

/-- **Proposition `ent:prop:cross` (Cross-capped stakes)**: running both ends on the same audits
with cross-capped stakes (`h^{min}_t = L_{t-1}` for the upper end and `h^{max}_t = U_{t-1}` for the
lower end), testing only candidates inside `[L_{t-1}, U_{t-1}]` preserves the two-sided coverage
guarantee `1 - α_- - α_+ ≤ P{L_t ≤ H⋆ ≤ U_t ∀ t}`. -/
theorem crossCappedEntropyCS_valid [DecidableEq L] {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
    {q : ℕ → Ω → G → L → ℝ} (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {r : ℕ → Ω → L → ℝ}
    (hr_m : ∀ n s, StronglyMeasurable[ℱ n] (fun ω ↦ r n ω s))
    (hr_bdd : ∀ n, ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r n ω s)| ≤ B)
    (hr_simplex : ∀ n, ∀ᵐ ω ∂P, (∀ s, 0 < r n ω s) ∧ ∑ s : L, r n ω s ≤ 1)
    {muHat : ℕ → Ω → G → ℝ} (hmu_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat n ω g))
    (hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C)
    {L_b U_b : ℕ → Ω → ℝ} (hL_m : ∀ n, StronglyMeasurable[ℱ n] (L_b n))
    (hU_m : ∀ n, StronglyMeasurable[ℱ n] (U_b n))
    (hL0 : ∀ᵐ ω ∂P,
      L_b 0 ω ≤ shannonVec (correctedProp fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ)))
    (hU0 : ∀ᵐ ω ∂P,
      shannonVec (correctedProp fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ)) ≤ U_b 0 ω)
    (hL_mono : ∀ᵐ ω ∂P, Monotone (fun t ↦ L_b t ω))
    (hU_anti : ∀ᵐ ω ∂P, Antitone (fun t ↦ U_b t ω))
    {lamU lamL : ℕ → Ω → ℝ} (hlamU_m : ∀ n, StronglyMeasurable[ℱ n] (lamU n))
    (hlamL_m : ∀ n, StronglyMeasurable[ℱ n] (lamL n))
    (hcapU : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap
      (upperEntropyRange pop v (audited n ω) (q n ω) (r n ω) (pi n ω)) (L_b n ω) (lamU n ω))
    (hcapL : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap
      pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω) (U_b n ω))
    {αm αp : ℝ} (hαm : 0 < αm) (hαp : 0 < αp) {ruleOut : ℕ → Ω → ℝ → Prop}
    (hcert : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ h ∈ Set.Icc (L_b n ω) (U_b n ω), ruleOut (n + 1) ω h →
      ∀ p ∈ feasibleCompSet pop v (audited (n + 1) ω), Real.log (1 / αm) ≤
        lowerLogProfile pop v audited rec pi muHat lamL p h (n + 1) ω)
    (hU_step : ∀ᵐ ω ∂P, ∀ n : ℕ,
      let Hstar := shannonVec (correctedProp fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
      L_b n ω ≤ Hstar → Hstar ≤ U_b n ω → U_b (n + 1) ω < Hstar →
        ∃ h ∈ Set.Ico (L_b n ω) Hstar, 1 / αp ≤
          upperEntropyEProcess pop v audited rec pi q r lamU h (n + 1) ω)
    (hL_step : ∀ᵐ ω ∂P, ∀ n : ℕ,
      let Hstar := shannonVec (correctedProp fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
      L_b n ω ≤ Hstar → Hstar ≤ U_b n ω → Hstar < L_b (n + 1) ω →
        ∃ h ∈ Set.Ioc Hstar (U_b n ω), ruleOut (n + 1) ω h) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    1 - αm - αp ≤
      P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar ∧ shannonVec pstar ≤ U_b t ω} := by
  classical
  intro pstar
  let Hstar := shannonVec pstar
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
    (R := ℝ) (X := L)).mp (pstar_mem_stdSimplex pop v)
  have hEU := (isTestSupermartingale_stoppedUpperEntropyEProcess hAudit v hq_m hq_bdd hr_m hr_bdd
    hr_simplex hL_m hlamU_m hcapU).isEProcess
  have hEL := (isTestSupermartingale_stoppedLowerEntropyEProcess hAudit v hmu_m hmu_bdd hU_m
    hlamL_m hcapL).isEProcess
  have hvilleU := hEU.measureReal_exists_one_div_le hαp
  have hvilleL := hEL.measureReal_exists_one_div_le hαm
  have hae_capU := ae_all_iff.mpr fun n ↦ (hcapU n).and (hAudit.ae_univ_or_notMem_and_pi_pos n)
  have hae_capL := ae_all_iff.mpr fun n ↦ (hcapL n).and (hAudit.ae_univ_or_notMem_and_pi_pos n)
  have hsub : P.real {ω | ∀ t : ℕ, L_b t ω ≤ Hstar ∧ Hstar ≤ U_b t ω}ᶜ ≤
      P.real ({ω | ∃ s : ℕ, 1 / αp ≤ upperEntropyEProcess pop v audited rec pi q r
          (stoppedUpperStake L_b Hstar lamU) Hstar s ω} ∪
        {ω | ∃ s : ℕ, 1 / αm ≤ lowerEntropyEProcess pop v audited rec pi muHat
          (stoppedLowerStake U_b Hstar lamL) pstar Hstar s ω}) := by
    refine measureReal_mono_ae_cross ?_
    filter_upwards [hL0, hU0, hL_mono, hU_anti, hae_capU, hae_capL, hcert, hU_step, hL_step] with
      ω hL0ω hU0ω hLmω hUaω hcu hcl hcertω hUsω hLsω hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and] at hnot
    have hex : ∃ t : ℕ, ¬ (L_b t ω ≤ Hstar ∧ Hstar ≤ U_b t ω) := by
      obtain ⟨t, ht⟩ := hnot
      exact ⟨t, fun ⟨h1, h2⟩ ↦ ht h1 h2⟩
    let t₀ := Nat.find hex
    have ht₀_spec : ¬ (L_b t₀ ω ≤ Hstar ∧ Hstar ≤ U_b t₀ ω) := Nat.find_spec hex
    have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ ht₀_spec (h0 ▸ ⟨hL0ω, hU0ω⟩)
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht₀_ne
    have hprev : ∀ i ≤ n, L_b i ω ≤ Hstar ∧ Hstar ≤ U_b i ω := fun i hi ↦ by
      by_contra hcon
      exact Nat.find_min hex (by omega : i < t₀) hcon
    have hLn : L_b n ω ≤ Hstar := (hprev n le_rfl).1
    have hUn : Hstar ≤ U_b n ω := (hprev n le_rfl).2
    rw [hn_eq] at ht₀_spec
    by_cases hLn1 : L_b (n + 1) ω ≤ Hstar
    · left
      have hU_lt : U_b (n + 1) ω < Hstar := lt_of_not_ge fun hge ↦ ht₀_spec ⟨hLn1, hge⟩
      obtain ⟨h, hh_ico, hhE⟩ := hUsω n hLn hUn hU_lt
      have hmono := upperEntropyEProcess_monotoneOn pop v audited rec pi q r lamU
        (hmin := L_b n ω) (n + 1) ω (fun i _ ↦ (hcu i).1.nonneg) fun i hi ↦ by
          have hi' : i ≤ n := Nat.lt_succ_iff.mp hi
          have hfac := upperEntropyFactor_ge_one_tenth (hcu i).1
            (upperEntropyObsAt_le_upperEntropyRange pop v (audited i ω) (q i ω) (r i ω) (pi i ω)
              (rec i ω) (hcu i).2)
            (hLmω hi')
          linarith
      have hle_H := hmono hh_ico.1 hLn hh_ico.2.le
      refine ⟨n + 1, ?_⟩
      rw [upperEntropyEProcess_stopped_eq pop v audited rec pi q r L_b lamU Hstar
        (fun i hi ↦ (hprev i (Nat.lt_succ_iff.mp hi)).1)]
      exact hhE.trans hle_H
    · right
      have hL_gt : Hstar < L_b (n + 1) ω := lt_of_not_ge hLn1
      obtain ⟨h, hh_ioc, hrule⟩ := hLsω n hLn hUn hL_gt
      have hh_icc : h ∈ Set.Icc (L_b n ω) (U_b n ω) := ⟨hLn.trans hh_ioc.1.le, hh_ioc.2⟩
      have hlog := hcertω n h hh_icc hrule pstar (correctedProp_mem_feasibleCompSet pop v _)
      have hfac_pos : ∀ i < n + 1, 0 < 1 + lamL i ω * (lowerEntropyObsAt pop v (audited i ω)
          pstar (muHat i ω) (pi i ω) (rec i ω) - U_b n ω -
          Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) := fun i hi ↦
        lowerEntropyFactor_pos v (hAudit.audited_card_le i ω) (hcl i).1
          (hUaω (Nat.lt_succ_iff.mp hi)) hp₀ hp₁ (rec i ω) (hcl i).2
      have hanti := lowerLogProfile_antitoneOn pop v audited rec pi muHat lamL pstar
        (hmax := U_b n ω) (n + 1) ω (fun i _ ↦ (hcl i).1.nonneg) hfac_pos hUn hh_ioc.2 hh_ioc.1.le
      have hlog_H : Real.log (1 / αm) ≤
          lowerLogProfile pop v audited rec pi muHat lamL pstar Hstar (n + 1) ω :=
        hlog.trans hanti
      have hE_pos : 0 < lowerEntropyEProcess pop v audited rec pi muHat lamL pstar Hstar
          (n + 1) ω :=
        lowerEntropyEProcess_pos pop v audited rec pi muHat lamL pstar Hstar (n + 1) ω fun i hi ↦ by
          linarith [hfac_pos i hi, mul_le_mul_of_nonneg_left
            (show _ - U_b n ω - _ ≤ _ - Hstar - _ by linarith) (hcl i).1.nonneg]
      refine ⟨n + 1, ?_⟩
      rw [lowerEntropyEProcess_stopped_eq pop v audited rec pi muHat U_b lamL pstar Hstar
        (fun i hi ↦ (hprev i (Nat.lt_succ_iff.mp hi)).2)]
      rwa [lowerLogProfile_def, Real.log_le_log_iff (one_div_pos.mpr hαm) hE_pos] at hlog_H
  have hunion := hsub.trans ((measureReal_union_le _ _).trans (add_le_add hvilleU hvilleL))
  exact (by linarith [one_sub_le_measureReal_of_compl_le_cross hunion])

/-- **Remark after `ent:prop:cross` (One-sided lower bound with arbitrary predictable antitone
ceiling)**: for any predictable antitone ceiling `hmax` (not necessarily an upper confidence
bound), using `SatisfiesLowerCap` at `hmax_t` and testing candidates in `(-∞, hmax_{t-1}]`
retains `1 - α_- ≤ P{L_t ≤ H⋆ ∀ t}`. -/
theorem oneSidedCeilingLowerEntropy_valid [DecidableEq L] {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
    {muHat : ℕ → Ω → G → ℝ} (hmu_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat n ω g))
    (hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C)
    {hmax L_b lamL : ℕ → Ω → ℝ} (hmax_m : ∀ n, StronglyMeasurable[ℱ n] (hmax n))
    (hmax_anti : ∀ᵐ ω ∂P, Antitone (fun t ↦ hmax t ω))
    (hL0 : ∀ᵐ ω ∂P,
      L_b 0 ω ≤ shannonVec (correctedProp fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ)))
    (hlamL_m : ∀ n, StronglyMeasurable[ℱ n] (lamL n))
    (hcapL : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap
      pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω) (hmax n ω))
    {αm : ℝ} (hαm : 0 < αm) {ruleOut : ℕ → Ω → ℝ → Prop}
    (hcert : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ h ≤ hmax n ω, ruleOut (n + 1) ω h →
      ∀ p ∈ feasibleCompSet pop v (audited (n + 1) ω), Real.log (1 / αm) ≤
        lowerLogProfile pop v audited rec pi muHat lamL p h (n + 1) ω)
    (hL_step : ∀ᵐ ω ∂P, ∀ n : ℕ,
      let Hstar := shannonVec (correctedProp fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
      L_b n ω ≤ Hstar → Hstar < L_b (n + 1) ω →
        ∃ h ∈ Set.Ioc Hstar (hmax n ω), ruleOut (n + 1) ω h) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    1 - αm ≤ P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar} := by
  classical
  intro pstar
  let Hstar := shannonVec pstar
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
    (R := ℝ) (X := L)).mp (pstar_mem_stdSimplex pop v)
  have hEL := (isTestSupermartingale_stoppedLowerEntropyEProcess hAudit v hmu_m hmu_bdd hmax_m
    hlamL_m hcapL).isEProcess
  have hvilleL := hEL.measureReal_exists_one_div_le hαm
  have hae_capL := ae_all_iff.mpr fun n ↦ (hcapL n).and (hAudit.ae_univ_or_notMem_and_pi_pos n)
  have hsub : P.real {ω | ∀ t : ℕ, L_b t ω ≤ Hstar}ᶜ ≤
      P.real {ω | ∃ s : ℕ, 1 / αm ≤ lowerEntropyEProcess pop v audited rec pi muHat
        (stoppedLowerStake hmax Hstar lamL) pstar Hstar s ω} := by
    refine measureReal_mono_ae_cross ?_
    filter_upwards [hL0, hmax_anti, hae_capL, hcert, hL_step] with
      ω hL0ω haω hcl hcertω hLsω hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hnot
    let t₀ := Nat.find hnot
    have ht₀_gt : Hstar < L_b t₀ ω := Nat.find_spec hnot
    have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ not_lt_of_ge hL0ω (h0 ▸ ht₀_gt)
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht₀_ne
    have hprev : ∀ i ≤ n, L_b i ω ≤ Hstar := fun i hi ↦
      not_lt.mp (Nat.find_min hnot (by omega : i < t₀))
    have hLn1_gt : Hstar < L_b (n + 1) ω := by
      simpa only [← Nat.succ_eq_add_one, ← hn_eq] using ht₀_gt
    obtain ⟨h, hh_ioc, hrule⟩ := hLsω n (hprev n le_rfl) hLn1_gt
    have hH_le_hmax : ∀ i < n + 1, Hstar ≤ hmax i ω := fun i hi ↦
      (hh_ioc.1.le.trans hh_ioc.2).trans (haω (Nat.lt_succ_iff.mp hi))
    have hlog := hcertω n h hh_ioc.2 hrule pstar (correctedProp_mem_feasibleCompSet pop v _)
    have hfac_pos : ∀ i < n + 1, 0 < 1 + lamL i ω * (lowerEntropyObsAt pop v (audited i ω)
        pstar (muHat i ω) (pi i ω) (rec i ω) - hmax n ω -
        Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) := fun i hi ↦
      lowerEntropyFactor_pos v (hAudit.audited_card_le i ω) (hcl i).1
        (haω (Nat.lt_succ_iff.mp hi)) hp₀ hp₁ (rec i ω) (hcl i).2
    have hanti := lowerLogProfile_antitoneOn pop v audited rec pi muHat lamL pstar
      (hmax := hmax n ω) (n + 1) ω (fun i _ ↦ (hcl i).1.nonneg) hfac_pos
      (hh_ioc.1.le.trans hh_ioc.2) hh_ioc.2 hh_ioc.1.le
    have hlog_H : Real.log (1 / αm) ≤
        lowerLogProfile pop v audited rec pi muHat lamL pstar Hstar (n + 1) ω :=
      hlog.trans hanti
    have hE_pos : 0 < lowerEntropyEProcess pop v audited rec pi muHat lamL pstar Hstar
        (n + 1) ω :=
      lowerEntropyEProcess_pos pop v audited rec pi muHat lamL pstar Hstar (n + 1) ω fun i hi ↦ by
        have hH_le_hmax_n : Hstar ≤ hmax n ω := hh_ioc.1.le.trans hh_ioc.2
        linarith [hfac_pos i hi, mul_le_mul_of_nonneg_left
          (show lowerEntropyObsAt pop v (audited i ω) pstar (muHat i ω) (pi i ω) (rec i ω) -
            hmax n ω - Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)) ≤
            lowerEntropyObsAt pop v (audited i ω) pstar (muHat i ω) (pi i ω) (rec i ω) -
            Hstar - Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)) by linarith)
          (hcl i).1.nonneg]
    refine ⟨n + 1, ?_⟩
    rw [lowerEntropyEProcess_stopped_eq pop v audited rec pi muHat hmax lamL pstar Hstar hH_le_hmax]
    rwa [lowerLogProfile_def, Real.log_le_log_iff (one_div_pos.mpr hαm) hE_pos] at hlog_H
  exact one_sub_le_measureReal_of_compl_le_cross (hsub.trans hvilleL)

end Supermartingales

end StoppedStakes

/-! ### Non-circular finite-grid cross-capped realization (`ent:prop:cross`) -/

section CrossGrid

/-- Single inward update step on a finite candidate grid `hgrid` (`ent:prop:cross`). -/
noncomputable def crossGridStep {Ω : Type*} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (αp : ℝ) (n : ℕ) (prev : ℝ × ℝ) (ω : Ω) : ℝ × ℝ :=
  by
    classical
    let nextL := hgrid.foldl
      (fun acc h ↦ if prev.1 ≤ h ∧ h ≤ prev.2 ∧ ruleOut (n + 1) ω h then max acc h else acc)
      prev.1
    let nextU := hgrid.foldl
      (fun acc h ↦ if prev.1 ≤ h ∧ h ≤ prev.2 ∧ 1 / αp ≤ EU h (n + 1) ω then min acc h else acc)
      prev.2
    exact (nextL, nextU)

/-- Pair-valued `Nat.rec` prefix generating cross-capped bounds `(L_t, U_t)` starting at
`(0, log |L|)`. -/
noncomputable def crossGridPrefix {Ω : Type*} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (L_card : ℕ) (αp : ℝ) : ℕ → Ω → ℝ × ℝ
  | 0 => fun _ ↦ (0, Real.log L_card)
  | n + 1 => fun ω ↦
      crossGridStep EU ruleOut hgrid αp n (crossGridPrefix EU ruleOut hgrid L_card αp n ω) ω

/-- Lower bound `L_t` produced by `crossGridPrefix`. -/
noncomputable def crossGridLower {Ω : Type*} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (L_card : ℕ) (αp : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (crossGridPrefix EU ruleOut hgrid L_card αp t ω).1

/-- Upper bound `U_t` produced by `crossGridPrefix`. -/
noncomputable def crossGridUpper {Ω : Type*} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (L_card : ℕ) (αp : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (crossGridPrefix EU ruleOut hgrid L_card αp t ω).2

@[simp]
lemma crossGridLower_zero {Ω : Type*} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (L_card : ℕ) (αp : ℝ) (ω : Ω) :
    crossGridLower EU ruleOut hgrid L_card αp 0 ω = 0 := by
  rw [crossGridLower, crossGridPrefix]

@[simp]
lemma crossGridUpper_zero {Ω : Type*} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (L_card : ℕ) (αp : ℝ) (ω : Ω) :
    crossGridUpper EU ruleOut hgrid L_card αp 0 ω = Real.log L_card := by
  rw [crossGridUpper, crossGridPrefix]

theorem crossGridLower_monotone {Ω : Type*} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (L_card : ℕ) (αp : ℝ) (ω : Ω) :
    Monotone (fun t ↦ crossGridLower EU ruleOut hgrid L_card αp t ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    classical
    change (crossGridPrefix EU ruleOut hgrid L_card αp n ω).1 ≤
      (crossGridStep EU ruleOut hgrid αp n
        (crossGridPrefix EU ruleOut hgrid L_card αp n ω) ω).1
    dsimp only [crossGridStep]
    exact foldl_max_ge hgrid _ fun h ↦
      (crossGridPrefix EU ruleOut hgrid L_card αp n ω).1 ≤ h ∧
        h ≤ (crossGridPrefix EU ruleOut hgrid L_card αp n ω).2 ∧ ruleOut (n + 1) ω h

theorem crossGridUpper_antitone {Ω : Type*} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (L_card : ℕ) (αp : ℝ) (ω : Ω) :
    Antitone (fun t ↦ crossGridUpper EU ruleOut hgrid L_card αp t ω) :=
  antitone_nat_of_succ_le fun n ↦ by
    classical
    change (crossGridStep EU ruleOut hgrid αp n
        (crossGridPrefix EU ruleOut hgrid L_card αp n ω) ω).2 ≤
      (crossGridPrefix EU ruleOut hgrid L_card αp n ω).2
    dsimp only [crossGridStep]
    exact foldl_min_le hgrid _ fun h ↦
      (crossGridPrefix EU ruleOut hgrid L_card αp n ω).1 ≤ h ∧
        h ≤ (crossGridPrefix EU ruleOut hgrid L_card αp n ω).2 ∧ 1 / αp ≤ EU h (n + 1) ω

theorem stronglyMeasurable_crossGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (EU : ℝ → ℕ → Ω → ℝ) (ruleOut : ℕ → Ω → ℝ → Prop)
    (hgrid : List ℝ) (L_card : ℕ) (αp : ℝ)
    (hEU_m : ∀ h ∈ hgrid, ∀ n, StronglyMeasurable[ℱ (n + 1)] (EU h (n + 1)))
    (hrule_m : ∀ h ∈ hgrid, ∀ n, MeasurableSet[ℱ (n + 1)] {ω | ruleOut (n + 1) ω h}) (n : ℕ) :
    StronglyMeasurable[ℱ n] (crossGridLower EU ruleOut hgrid L_card αp n) ∧
      StronglyMeasurable[ℱ n] (crossGridUpper EU ruleOut hgrid L_card αp n) := by
  classical
  induction n with
  | zero =>
    exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ n ih =>
    have hLm : StronglyMeasurable[ℱ (n + 1)] (crossGridLower EU ruleOut hgrid L_card αp n) :=
      ih.1.mono (ℱ.mono n.le_succ)
    have hUm : StronglyMeasurable[ℱ (n + 1)] (crossGridUpper EU ruleOut hgrid L_card αp n) :=
      ih.2.mono (ℱ.mono n.le_succ)
    have hcL : ∀ h ∈ hgrid, MeasurableSet[ℱ (n + 1)] {ω |
        crossGridLower EU ruleOut hgrid L_card αp n ω ≤ h ∧
        h ≤ crossGridUpper EU ruleOut hgrid L_card αp n ω ∧ ruleOut (n + 1) ω h} :=
      fun h hh ↦
        ((@measurableSet_le _ _ _ _ _ (ℱ (n + 1)) _ _ _ _ _ hLm.measurable
          (@measurable_const ℝ Ω _ (ℱ (n + 1)) h)).inter
        ((@measurableSet_le _ _ _ _ _ (ℱ (n + 1)) _ _ _ _ _ (@measurable_const ℝ Ω _ (ℱ (n + 1)) h)
          hUm.measurable).inter (hrule_m h hh n)))
    have hcU : ∀ h ∈ hgrid, MeasurableSet[ℱ (n + 1)] {ω |
        crossGridLower EU ruleOut hgrid L_card αp n ω ≤ h ∧
        h ≤ crossGridUpper EU ruleOut hgrid L_card αp n ω ∧ 1 / αp ≤ EU h (n + 1) ω} :=
      fun h hh ↦
        ((@measurableSet_le _ _ _ _ _ (ℱ (n + 1)) _ _ _ _ _ hLm.measurable
          (@measurable_const ℝ Ω _ (ℱ (n + 1)) h)).inter
        ((@measurableSet_le _ _ _ _ _ (ℱ (n + 1)) _ _ _ _ _ (@measurable_const ℝ Ω _ (ℱ (n + 1)) h)
          hUm.measurable).inter
        (@measurableSet_le _ _ _ _ _ (ℱ (n + 1)) _ _ _ _ _
          (@measurable_const ℝ Ω _ (ℱ (n + 1)) (1 / αp)) (hEU_m h hh n).measurable)))
    refine ⟨?_, ?_⟩
    · have heq : crossGridLower EU ruleOut hgrid L_card αp (n + 1) = fun ω ↦ hgrid.foldl
          (fun acc h ↦ if crossGridLower EU ruleOut hgrid L_card αp n ω ≤ h ∧
              h ≤ crossGridUpper EU ruleOut hgrid L_card αp n ω ∧ ruleOut (n + 1) ω h
              then max acc h else acc)
          (crossGridLower EU ruleOut hgrid L_card αp n ω) := by
        ext ω; rfl
      exact heq ▸ stronglyMeasurable_foldl_max hgrid _ hcL hLm
    · have heq : crossGridUpper EU ruleOut hgrid L_card αp (n + 1) = fun ω ↦ hgrid.foldl
          (fun acc h ↦ if crossGridLower EU ruleOut hgrid L_card αp n ω ≤ h ∧
              h ≤ crossGridUpper EU ruleOut hgrid L_card αp n ω ∧ 1 / αp ≤ EU h (n + 1) ω
              then min acc h else acc)
          (crossGridUpper EU ruleOut hgrid L_card αp n ω) := by
        ext ω; rfl
      exact heq ▸ stronglyMeasurable_foldl_min hgrid _ hcU hUm

/-- Anytime-valid two-sided guarantee for the concrete finite-grid cross-capped bounds
(`crossGridLower`, `crossGridUpper`) under `crossCappedEntropyCS_valid`. -/
theorem crossGrid_entropyCS_valid {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq L] [DecidableEq G] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
    {q : ℕ → Ω → G → L → ℝ} (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {r : ℕ → Ω → L → ℝ}
    (hr_m : ∀ n s, StronglyMeasurable[ℱ n] (fun ω ↦ r n ω s))
    (hr_bdd : ∀ n, ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r n ω s)| ≤ B)
    (hr_simplex : ∀ n, ∀ᵐ ω ∂P, (∀ s, 0 < r n ω s) ∧ ∑ s : L, r n ω s ≤ 1)
    {muHat : ℕ → Ω → G → ℝ} (hmu_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat n ω g))
    (hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C)
    (hgrid : List ℝ) {αm αp : ℝ} (hαm : 0 < αm) (hαp : 0 < αp)
    {lamU lamL : ℕ → Ω → ℝ} (hlamU_m : ∀ n, StronglyMeasurable[ℱ n] (lamU n))
    (hlamL_m : ∀ n, StronglyMeasurable[ℱ n] (lamL n))
    (ruleOut : ℕ → Ω → ℝ → Prop)
    (hrule_m : ∀ h ∈ hgrid, ∀ n, MeasurableSet[ℱ (n + 1)] {ω | ruleOut (n + 1) ω h})
    (hcapU : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap
      (upperEntropyRange pop v (audited n ω) (q n ω) (r n ω) (pi n ω))
      (crossGridLower (upperEntropyEProcess pop v audited rec pi q r lamU) ruleOut hgrid
        (Fintype.card L) αp n ω) (lamU n ω))
    (hcapL : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap
      pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω)
      (crossGridUpper (upperEntropyEProcess pop v audited rec pi q r lamU) ruleOut hgrid
        (Fintype.card L) αp n ω))
    (hcert : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ h ∈ Set.Icc
      (crossGridLower (upperEntropyEProcess pop v audited rec pi q r lamU) ruleOut hgrid
        (Fintype.card L) αp n ω)
      (crossGridUpper (upperEntropyEProcess pop v audited rec pi q r lamU) ruleOut hgrid
        (Fintype.card L) αp n ω),
      ruleOut (n + 1) ω h → ∀ p ∈ feasibleCompSet pop v (audited (n + 1) ω),
        Real.log (1 / αm) ≤ lowerLogProfile pop v audited rec pi muHat lamL p h (n + 1) ω) :
    let EU := upperEntropyEProcess pop v audited rec pi q r lamU
    let L_b := crossGridLower EU ruleOut hgrid (Fintype.card L) αp
    let U_b := crossGridUpper EU ruleOut hgrid (Fintype.card L) αp
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    1 - αm - αp ≤
      P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar ∧ shannonVec pstar ≤ U_b t ω} := by
  intro EU L_b U_b pstar
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
    (R := ℝ) (X := L)).mp (pstar_mem_stdSimplex pop v)
  obtain ⟨hH_nn, hH_le⟩ := shannonVec_bounds hp₀ hp₁
  have hEU_m : ∀ h : ℝ, ∀ t : ℕ, StronglyMeasurable[ℱ t] (EU h t) := fun h t ↦ by
    induction t with
    | zero =>
      rw [show EU h 0 = fun _ ↦ (1 : ℝ) from by ext; simp [EU]]
      exact stronglyMeasurable_const
    | succ k ih =>
      have heq : EU h (k + 1) = fun ω ↦ EU h k ω * (1 - lamU k ω *
          (upperEntropyObsAt pop v (audited k ω) (q k ω) (r k ω) (pi k ω) (rec k ω) - h)) :=
        funext fun ω ↦ upperEntropyEProcess_succ pop v audited rec pi q r lamU h k ω
      rw [heq]
      have hZU := stronglyMeasurable_upperEntropyObs hAudit k v (hq_m k) (hr_m k)
      exact (ih.mono (ℱ.mono k.le_succ)).fun_mul (stronglyMeasurable_const.fun_sub
        (((hlamU_m k).mono (ℱ.mono k.le_succ)).fun_mul (hZU.fun_sub stronglyMeasurable_const)))
  have hm := fun n ↦ stronglyMeasurable_crossGrid EU ruleOut hgrid (Fintype.card L) αp
    (fun h _ k ↦ hEU_m h (k + 1)) hrule_m n
  refine crossCappedEntropyCS_valid hAudit v hq_m hq_bdd hr_m hr_bdd hr_simplex hmu_m hmu_bdd
    (fun n ↦ (hm n).1) (fun n ↦ (hm n).2) (Eventually.of_forall fun _ ↦ hH_nn)
    (Eventually.of_forall fun _ ↦ hH_le)
    (Eventually.of_forall (crossGridLower_monotone EU ruleOut hgrid (Fintype.card L) αp))
    (Eventually.of_forall (crossGridUpper_antitone EU ruleOut hgrid (Fintype.card L) αp))
    hlamU_m hlamL_m hcapU hcapL hαm hαp hcert ?_ ?_
  · refine Eventually.of_forall fun ω n _ hUn hU1 ↦ ?_
    classical
    change (crossGridStep EU ruleOut hgrid αp n
      (crossGridPrefix EU ruleOut hgrid (Fintype.card L) αp n ω) ω).2 < shannonVec pstar at hU1
    dsimp only [crossGridStep] at hU1
    rcases foldl_min_lt_imp hgrid (U_b n ω) (shannonVec pstar) (fun h ↦
        L_b n ω ≤ h ∧ h ≤ U_b n ω ∧ 1 / αp ≤ EU h (n + 1) ω) hU1 with
      habs | ⟨h, _, hc, hlt⟩
    · exact False.elim (not_lt_of_ge hUn habs)
    · exact ⟨h, ⟨hc.1, hlt⟩, hc.2.2⟩
  · refine Eventually.of_forall fun ω n hLn _ hL1 ↦ ?_
    classical
    change shannonVec pstar < (crossGridStep EU ruleOut hgrid αp n (crossGridPrefix EU ruleOut
      hgrid (Fintype.card L) αp n ω) ω).1 at hL1
    dsimp only [crossGridStep] at hL1
    rcases lt_foldl_max_imp hgrid (L_b n ω) (shannonVec pstar) (fun h ↦
        L_b n ω ≤ h ∧ h ≤ U_b n ω ∧ ruleOut (n + 1) ω h) hL1 with
      habs | ⟨h, _, hc, hgt⟩
    · exact False.elim (not_lt_of_ge hLn habs)
    · exact ⟨h, ⟨hgt, hc.2.1⟩, hc.2.2⟩

end CrossGrid

/-! ### Hyperbolic-tangent log-width equivalence (`ent:prop:report`) -/

section ArtanhReport

/-- Explicit identity `2 artanh ρ = log ((1 + ρ) / (1 - ρ))` for `|ρ| ≤ 1` (`ent:prop:report`). -/
theorem two_mul_artanh_eq_log {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    2 * Real.artanh ρ = Real.log ((1 + ρ) / (1 - ρ)) := by
  rw [Real.artanh_eq_half_log hρ]; ring

/-- **Proposition `ent:prop:report` (artanh form)**: for `ρ ∈ (0, 1)`,
`relMarginOfError (exp L) (exp U) ≤ ρ ↔ U - L ≤ 2 * Real.artanh ρ`. -/
theorem relMarginOfError_exp_le_artanh_iff {L U ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    relMarginOfError (Real.exp L) (Real.exp U) ≤ ρ ↔ U - L ≤ 2 * Real.artanh ρ := by
  rw [two_mul_artanh_eq_log ⟨by linarith, hρ1.le⟩]
  exact relMarginOfError_exp_le_iff hρ0 hρ1

/-- Exact 5% numerical threshold from `ent:prop:report`: `2 artanh (0.05) = log (21 / 19)`. -/
theorem two_mul_artanh_five_pct_eq_log :
    2 * Real.artanh (5 / 100 : ℝ) = Real.log (21 / 19 : ℝ) := by
  rw [two_mul_artanh_eq_log ⟨by norm_num, by norm_num⟩]
  norm_num

end ArtanhReport

end Papers.arxiv_2610_33262
