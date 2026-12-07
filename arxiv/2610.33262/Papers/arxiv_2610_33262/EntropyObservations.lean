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

public import Papers.arxiv_2610_33262.AuditProcess
public import Papers.arxiv_2610_33262.EntropyEnvelopes
public import PaperLib.Statistics.Sequential.ConfidenceSequence

/-!
# Entropy Audit Observations and Anytime-Valid Upper Confidence Sequence

This module formalizes the plug-in label composition, prediction-corrected entropy observations,
and the upper confidence sequence for Shannon entropy from `arXiv:2610.33262v2`:

- **Plug-in composition and audit observations (`ent:eq:ref`, `ent:eq:ZU`, `ent:eq:Zp`,
  `ent:lem:obs`)**: `plugInProp`, `sum_plugInProp`, `plugInProp_univ`, `upperEntropyObsAt`,
  `upperEntropyObsAt_eq_generalIpwObsAt`, `upperEntropyObs_condExp_eq`, `lowerEntropyObsAt`,
  `lowerEntropyObs_condExp_eq`, and `lowerEntropyObs_condExp_true_le`.
- **Upper confidence sequence (`ent:app:upper`, `ent:eq:range-upper`, `ent:eq:cap-upper`,
  `ent:prop:upper`)**: `SatisfiesUpperCap`, `upperEntropyFactor_ge_one_tenth`, `upperEntropyBound`,
  `upperEntropyBound_antitone`, `upperEntropyRange`, `upperEntropyObsAt_le_upperEntropyRange`,
  `upperEntropyEProcess`, `isTestSupermartingale_upperEntropyEProcess`,
  `upperEntropyBound_compl_le`, and `upperEntropyBound_valid`.

## Main declarations

- `Papers.arxiv_2610_33262.plugInProp`, `Papers.arxiv_2610_33262.sum_plugInProp`,
  `Papers.arxiv_2610_33262.plugInProp_univ`
- `Papers.arxiv_2610_33262.upperEntropyObsAt`,
  `Papers.arxiv_2610_33262.upperEntropyObs_condExp_eq`,
  `Papers.arxiv_2610_33262.lowerEntropyObsAt`,
  `Papers.arxiv_2610_33262.lowerEntropyObs_condExp_eq`
- `Papers.arxiv_2610_33262.SatisfiesUpperCap`,
  `Papers.arxiv_2610_33262.upperEntropyBound`, `Papers.arxiv_2610_33262.upperEntropyRange`,
  `Papers.arxiv_2610_33262.upperEntropyEProcess`,
  `Papers.arxiv_2610_33262.isTestSupermartingale_upperEntropyEProcess`,
  `Papers.arxiv_2610_33262.upperEntropyBound_valid`

## Source correspondence

- `sections/entropy.tex`,
  `appendices/confidence_sequences_appendices.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2610_33262

/-! ### Measurability, counting, and probability helpers -/

section Helpers

private lemma nat_log_nonneg (n : ℕ) : (0 : ℝ) ≤ Real.log n := by
  rcases n with _ | n <;> [simp; exact Real.log_nonneg (by simp)]

private lemma stronglyMeasurable_log_inv {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) : StronglyMeasurable[m] (fun ω ↦ Real.log (1 / f ω)) :=
  (Real.measurable_log.comp (measurable_const.div hf.measurable)).stronglyMeasurable

private lemma stronglyMeasurable_predCrossMean {Ω L G : Type*} [Fintype L]
    {m : MeasurableSpace Ω} {q : Ω → G → L → ℝ} {r : Ω → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[m] (fun ω ↦ q ω g s))
    (hr_m : ∀ s, StronglyMeasurable[m] (fun ω ↦ r ω s)) (g : G) :
    StronglyMeasurable[m] (fun ω ↦ ∑ s : L, q ω g s * Real.log (1 / r ω s)) :=
  Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
    (hq_m g s).fun_mul (stronglyMeasurable_log_inv (hr_m s))

private lemma ae_bound_predCrossMean {Ω L G : Type*} [Fintype L] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {q : Ω → G → L → ℝ} {r : Ω → L → ℝ} {C B : ℝ}
    (hq_bdd : ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C)
    (hr_bdd : ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r ω s)| ≤ B) :
    ∃ M : ℝ, ∀ᵐ ω ∂P, ∀ g : G, |∑ s : L, q ω g s * Real.log (1 / r ω s)| ≤ M := by
  refine ⟨(Fintype.card L : ℝ) * (max C 0 * max B 0), ?_⟩
  filter_upwards [hq_bdd, hr_bdd] with ω hqω hrω g
  have hle : ∑ s : L, |q ω g s * Real.log (1 / r ω s)| ≤ ∑ _s : L, max C 0 * max B 0 :=
    Finset.sum_le_sum fun s _ ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hqω g s).trans (le_max_left _ _)) ((hrω s).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hle.trans_eq (by simp))

private lemma exists_abs_bound_vec {L : Type*} [Finite L] [Nonempty L] (f : L → ℝ) :
    ∃ B : ℝ, ∀ s : L, |f s| ≤ B :=
  let _ := Fintype.ofFinite L
  ⟨Finset.univ.sup' Finset.univ_nonempty (fun s : L ↦ |f s|),
    fun s ↦ Finset.le_sup' (fun s : L ↦ |f s|) (Finset.mem_univ s)⟩

/-- Expressing a sum of label values over an audited subset `A` via `auditedVerifiedCount`. -/
lemma sum_audited_comp {I L : Type*} [Fintype L] [DecidableEq L] (v : I → L)
    (A : Finset I) (f : L → ℝ) :
    ∑ i ∈ A, f (v i) = ∑ s : L, (auditedVerifiedCount v A s : ℝ) * f s := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := (Finset.univ : Finset L)) (g := v)
    (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ f (v i))]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
      Finset.sum_const, nsmul_eq_mul, auditedVerifiedCount_def]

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

/-! ### Plug-in composition and audit observations (`ent:eq:ref`, `ent:lem:obs`) -/

section PlugInAndObservations

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]

private lemma card_I_pos (pop : LabeledPopulation I L G) : (0 : ℝ) < Fintype.card I := by
  rw [← popSize_def pop]; exact Nat.cast_pos.mpr (popSize_pos pop)

/-- The true corrected label composition `p^\star` lies in the standard probability simplex. -/
lemma pstar_mem_stdSimplex [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L) :
    correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ)) ∈
      Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights := by
  have htot : matrixTotal (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ)) =
      (Fintype.card I : ℝ) := by rw [matrixTotal_def]; exact_mod_cast sum_confusionMatrix_all pop v
  exact correctedProp_mem_stdSimplex
    (fun r₀ s ↦ Nat.cast_nonneg (confusionMatrix pop v r₀ s)) (htot ▸ card_I_pos pop)

/-- Almost surely under `IsAdaptiveAudit`, either all records are audited or the next sampled
record is unaudited and lies in a stratum with positive sampling probability. -/
lemma IsAdaptiveAudit.ae_univ_or_notMem_and_pi_pos [DecidableEq I] [DecidableEq G]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) :
    ∀ᵐ ω ∂P, audited n ω = Finset.univ ∨
      (rec n ω ∉ audited n ω ∧ 0 < pi n ω (pop.stratum (rec n ω))) := by
  filter_upwards [hAudit.rec_notMem_audited n, ae_all_iff.mpr (hAudit.pi_pos_of_rem_pos n)] with
    ω hrec hpi
  exact if hu : audited n ω = Finset.univ then Or.inl hu else
    Or.inr ⟨hrec hu, hpi _ ((remSize_pos_iff pop _ _).mpr ⟨rec n ω, rfl, hrec hu⟩)⟩

private lemma linearScore_const_row [DecidableEq L] (pop : LabeledPopulation I L G)
    (v : I → L) (f : L → ℝ) : linearScore pop (fun _ s ↦ f s) v =
      ∑ s : L, correctedProp (fun r t ↦ (confusionMatrix pop v r t : ℝ)) s * f s := by
  rw [linearScore_eq_confusion_sum]
  simp_rw [correctedProp_confusionMatrix, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1; exact Finset.sum_comm

section UpperObs

variable [DecidableEq I] [DecidableEq L] [DecidableEq G]

/-- Plug-in label composition `p̂_{t-1, s} = N⁻¹ (O_{t-1, s} + ∑_g M_{g, t} q_{g, t}(s))`
(`ent:eq:ref`). -/
noncomputable def plugInProp (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (q : G → L → ℝ) (s : L) : ℝ :=
  ((auditedVerifiedCount v A s : ℝ) + ∑ g : G, (remSize pop A g : ℝ) * q g s) /
    (Fintype.card I : ℝ)

lemma plugInProp_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) (q : G → L → ℝ)
    (s : L) : plugInProp pop v A q s = ((auditedVerifiedCount v A s : ℝ) +
      ∑ g : G, (remSize pop A g : ℝ) * q g s) / (Fintype.card I : ℝ) := by rfl

lemma plugInProp_nonneg (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {q : G → L → ℝ} (hq : ∀ g s, 0 ≤ q g s) (s : L) : 0 ≤ plugInProp pop v A q s :=
  div_nonneg (add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun g _ ↦ mul_nonneg (Nat.cast_nonneg _) (hq g s))) (Nat.cast_nonneg _)

/-- Total sum of `plugInProp` equals `1` when predicted stratum distributions sum to `1`. -/
theorem sum_plugInProp (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {q : G → L → ℝ} (hq : ∀ g, ∑ s : L, q g s = 1) : ∑ s : L, plugInProp pop v A q s = 1 := by
  simp only [plugInProp_def, ← Finset.sum_div, Finset.sum_add_distrib]
  have h1 : ∑ s : L, (auditedVerifiedCount v A s : ℝ) = (A.card : ℝ) := by
    exact_mod_cast sum_auditedVerifiedCount v A
  have h2 : ∑ s : L, ∑ g : G, (remSize pop A g : ℝ) * q g s = (Fintype.card I : ℝ) - A.card := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hq, mul_one, sum_remSize_cast]
  rw [h1, h2, add_sub_cancel, div_self (card_I_pos pop).ne']

lemma plugInProp_mem_stdSimplex (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {q : G → L → ℝ} (hq₀ : ∀ g s, 0 ≤ q g s) (hq₁ : ∀ g, ∑ s : L, q g s = 1) :
    plugInProp pop v A q ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mpr
    ⟨plugInProp_nonneg pop v A hq₀, sum_plugInProp pop v A hq₁⟩

/-- Once all records are audited (`A = Finset.univ`), `plugInProp` equals `p^\star`. -/
theorem plugInProp_univ (pop : LabeledPopulation I L G) (v : I → L) (q : G → L → ℝ) :
    plugInProp pop v Finset.univ q =
      correctedProp (fun r s ↦ (confusionMatrix pop v r s : ℝ)) := by
  ext s; rw [plugInProp_def, correctedProp_confusionMatrix]
  have haud : auditedVerifiedCount v Finset.univ s = ∑ r : L, confusionMatrix pop v r s := by
    rw [← sum_rowVerifiedCount_rows pop v Finset.univ s]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [rowVerifiedCount_def, confusionMatrix_def]
  simp [haud]

/-- Upper-end prediction-corrected IPW observation `Z^U_t` (`ent:eq:ZU`). -/
noncomputable def upperEntropyObsAt (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (q : G → L → ℝ) (r : L → ℝ) (π : G → ℝ) (j : I) : ℝ :=
  crossEntropyVec (plugInProp pop v A q) r + ((remSize pop A (pop.stratum j) : ℝ) /
    ((Fintype.card I : ℝ) * π (pop.stratum j))) * (Real.log (1 / r (v j)) -
      ∑ s : L, q (pop.stratum j) s * Real.log (1 / r s))

lemma upperEntropyObsAt_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (q : G → L → ℝ) (r : L → ℝ) (π : G → ℝ) (j : I) : upperEntropyObsAt pop v A q r π j =
      crossEntropyVec (plugInProp pop v A q) r + ((remSize pop A (pop.stratum j) : ℝ) /
        ((Fintype.card I : ℝ) * π (pop.stratum j))) * (Real.log (1 / r (v j)) -
          ∑ s : L, q (pop.stratum j) s * Real.log (1 / r s)) := by rfl

/-- `upperEntropyObsAt` coincides with `generalIpwObsAt` for the row-constant cross-entropy
matrix `(r, s) ↦ log (1 / r_t s)` and predicted stratum mean `∑ s, q g s * log (1 / r_t s)`. -/
theorem upperEntropyObsAt_eq_generalIpwObsAt (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (q : G → L → ℝ) (r : L → ℝ) (π : G → ℝ) (j : I) :
    upperEntropyObsAt pop v A q r π j = generalIpwObsAt pop (fun _ s ↦ Real.log (1 / r s)) v A
      (fun g ↦ ∑ s : L, q g s * Real.log (1 / r s)) π j := by
  rw [upperEntropyObsAt_def, generalIpwObsAt_def, crossEntropyVec_def]
  congr 2; simp_rw [plugInProp_def, div_mul_eq_mul_div, ← Finset.sum_div, add_mul,
    Finset.sum_add_distrib]
  rw [← sum_audited_comp]; congr 2
  simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]

section UpperStoch

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

section UpperStochMeas

variable {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
  {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L)

include hAudit

theorem stronglyMeasurable_plugInProp {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) (s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ plugInProp pop v (audited n ω) (q ω) s) := by
  rw [show (fun ω ↦ plugInProp pop v (audited n ω) (q ω) s) = fun ω ↦
      ((∑ i ∈ audited n ω, (if v i = s then (1 : ℝ) else 0)) +
        ∑ g : G, (remSize pop (audited n ω) g : ℝ) * q ω g s) * ((Fintype.card I : ℝ)⁻¹) by
    ext ω; rw [plugInProp_def, div_eq_mul_inv, auditedVerifiedCount_def, Finset.card_filter,
      Nat.cast_sum]; simp]
  exact ((hAudit.stronglyMeasurable_sum_audited n (f := fun _ i ↦ if v i = s then (1 : ℝ) else 0)
    (fun _ ↦ stronglyMeasurable_const)).add (Finset.stronglyMeasurable_fun_sum _ fun g _ ↦
      (hAudit.stronglyMeasurable_remSize n g).fun_mul (hq_m g s))).mul_const _

theorem stronglyMeasurable_smoothedRef (η : ℝ) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) (s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ smoothedRef η (plugInProp pop v (audited n ω) (q ω)) s) := by
  simp_rw [smoothedRef_def]
  exact (stronglyMeasurable_const.fun_mul (stronglyMeasurable_plugInProp hAudit n v hq_m s)).add
    stronglyMeasurable_const

theorem stronglyMeasurable_upperEntropyObs {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) {r : Ω → L → ℝ}
    (hr_m : ∀ s, StronglyMeasurable[ℱ n] (fun ω ↦ r ω s)) : StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ upperEntropyObsAt pop v (audited n ω) (q ω) (r ω) (pi n ω) (rec n ω)) := by
  simp_rw [upperEntropyObsAt_eq_generalIpwObsAt]
  exact hAudit.stronglyMeasurable_generalIpwObs n (fun _ s ↦ stronglyMeasurable_log_inv (hr_m s))
    v (stronglyMeasurable_predCrossMean hq_m hr_m)

end UpperStochMeas

variable [IsProbabilityMeasure P]

section UpperStochProb

variable {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
  {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L)
  {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
  (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C) {r : Ω → L → ℝ}
  (hr_m : ∀ s, StronglyMeasurable[ℱ n] (fun ω ↦ r ω s))
  (hr_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r ω s)| ≤ B)

include hAudit hq_m hq_bdd hr_m hr_bdd

theorem upperEntropyObs_integrable : Integrable
    (fun ω ↦ upperEntropyObsAt pop v (audited n ω) (q ω) (r ω) (pi n ω) (rec n ω)) P := by
  obtain ⟨C, hC⟩ := hq_bdd; obtain ⟨B, hB⟩ := hr_bdd
  simp_rw [upperEntropyObsAt_eq_generalIpwObsAt]
  exact generalIpwObs_integrable hAudit n (fun _ s ↦ stronglyMeasurable_log_inv (hr_m s))
    ⟨B, hB.mono fun _ hω _ s ↦ hω s⟩ v (stronglyMeasurable_predCrossMean hq_m hr_m)
    (ae_bound_predCrossMean hC hB)

/-- **Lemma `ent:lem:obs` (Part 1)**: `E[Z^U_t | ℱ_{t-1}] = CE(p^\star, r_t)` almost surely. -/
theorem upperEntropyObs_condExp_eq :
    P[(fun ω ↦ upperEntropyObsAt pop v (audited n ω) (q ω) (r ω) (pi n ω) (rec n ω)) | ℱ n]
      =ᵐ[P] fun ω ↦
        crossEntropyVec (correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))) (r ω) := by
  obtain ⟨C, hC⟩ := hq_bdd; obtain ⟨B, hB⟩ := hr_bdd
  simp_rw [upperEntropyObsAt_eq_generalIpwObsAt]
  exact (generalIpwObs_condExp_eq hAudit n (fun _ s ↦ stronglyMeasurable_log_inv (hr_m s))
    ⟨B, hB.mono fun _ hω _ s ↦ hω s⟩ v (stronglyMeasurable_predCrossMean hq_m hr_m)
    (ae_bound_predCrossMean hC hB)).trans
    (Eventually.of_forall fun ω ↦ by dsimp only; rw [linearScore_const_row, crossEntropyVec_def])

theorem shannonVec_le_upperEntropyObs_condExp
    (hr_simplex : ∀ᵐ ω ∂P, (∀ s, 0 < r ω s) ∧ ∑ s : L, r ω s ≤ 1) :
    (fun _ : Ω ↦ shannonVec (correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ)))) ≤ᵐ[P]
      P[(fun ω ↦ upperEntropyObsAt pop v (audited n ω) (q ω) (r ω) (pi n ω) (rec n ω)) | ℱ n] := by
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp
    (pstar_mem_stdSimplex pop v)
  filter_upwards [upperEntropyObs_condExp_eq hAudit n v hq_m hq_bdd hr_m hr_bdd, hr_simplex]
    with ω hce ⟨hr₀, hr₁⟩
  rw [hce]; exact shannonVec_le_crossEntropyVec hp₀ hp₁ hr₀ hr₁

end UpperStochProb

end UpperStoch

end UpperObs

section LowerObs

variable [DecidableEq I] [DecidableEq G]

/-- Lower-end candidate-indexed IPW observation `Z_t(p)` (`ent:eq:Zp`). -/
noncomputable def lowerEntropyObsAt (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (p : L → ℝ) (muHat : G → ℝ) (π : G → ℝ) (j : I) : ℝ := generalIpwObsAt pop
  (fun _ s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s)) v A muHat π j

lemma lowerEntropyObsAt_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (p : L → ℝ) (muHat : G → ℝ) (π : G → ℝ) (j : I) : lowerEntropyObsAt pop v A p muHat π j =
      ((∑ i ∈ A, Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p (v i))) +
        ∑ g : G, (remSize pop A g : ℝ) * muHat g) / (Fintype.card I : ℝ) +
      ((remSize pop A (pop.stratum j) : ℝ) / ((Fintype.card I : ℝ) * π (pop.stratum j))) *
        (Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p (v j)) -
          muHat (pop.stratum j)) := by rw [lowerEntropyObsAt, generalIpwObsAt_def]

lemma lowerEntropyObsAt_eq_generalIpwObsAt (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (p : L → ℝ) (muHat : G → ℝ) (π : G → ℝ) (j : I) :
    lowerEntropyObsAt pop v A p muHat π j = generalIpwObsAt pop
      (fun _ s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s)) v A muHat π j := by rfl

section LowerStoch

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

theorem stronglyMeasurable_lowerEntropyObs {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (p : L → ℝ)
    {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g)) :
    StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ lowerEntropyObsAt pop v (audited n ω) p (muHat ω) (pi n ω) (rec n ω)) := by
  simp_rw [lowerEntropyObsAt_eq_generalIpwObsAt]
  exact hAudit.stronglyMeasurable_generalIpwObs n
    (D := fun _ _ s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s))
    (fun _ _ ↦ stronglyMeasurable_const) v hmu_m

omit [DecidableEq I] [DecidableEq G] in
private lemma lowerObs_ae_bound (pop : LabeledPopulation I L G) (p : L → ℝ) : ∃ B : ℝ,
    ∀ᵐ _ ∂P, ∀ (_ : L) (s : L),
      |Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s)| ≤ B :=
  have : Nonempty L := pop.nonemptyLabels
  let ⟨B, hB⟩ := exists_abs_bound_vec
    (fun s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s))
  ⟨B, Eventually.of_forall fun _ _ s ↦ hB s⟩

variable [IsProbabilityMeasure P]

theorem lowerEntropyObs_integrable {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi)
    (n : ℕ) (v : I → L) (p : L → ℝ) {muHat : Ω → G → ℝ}
    (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (hmu_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C) : Integrable
      (fun ω ↦ lowerEntropyObsAt pop v (audited n ω) p (muHat ω) (pi n ω) (rec n ω)) P := by
  simp_rw [lowerEntropyObsAt_eq_generalIpwObsAt]
  exact generalIpwObs_integrable hAudit n
    (D := fun _ _ s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s))
    (fun _ _ ↦ stronglyMeasurable_const) (lowerObs_ae_bound pop p) v hmu_m hmu_bdd

/-- **Lemma `ent:lem:obs` (Part 2)**: `E[Z_t(p) | ℱ_{t-1}] = CE(p^\star, p̃)` almost surely. -/
theorem lowerEntropyObs_condExp_eq [DecidableEq L] {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (p : L → ℝ)
    {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (hmu_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C) :
    P[(fun ω ↦ lowerEntropyObsAt pop v (audited n ω) p (muHat ω) (pi n ω) (rec n ω)) | ℱ n]
      =ᵐ[P] fun _ ↦ crossEntropyVec (correctedProp fun r₀ s ↦
        (confusionMatrix pop v r₀ s : ℝ)) (smoothedCandProp (Fintype.card I : ℝ) p) := by
  simp_rw [lowerEntropyObsAt_eq_generalIpwObsAt]
  exact (generalIpwObs_condExp_eq hAudit n
    (D := fun _ _ s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s))
    (fun _ _ ↦ stronglyMeasurable_const) (lowerObs_ae_bound pop p) v hmu_m hmu_bdd).trans
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [linearScore_const_row, crossEntropyVec_def])

theorem lowerEntropyObs_condExp_true_le [DecidableEq L] {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) {muHat : Ω → G → ℝ}
    (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (hmu_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    P[(fun ω ↦ lowerEntropyObsAt pop v (audited n ω) pstar (muHat ω) (pi n ω) (rec n ω)) | ℱ n]
      ≤ᵐ[P] fun _ ↦
        shannonVec pstar + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)) := by
  intro pstar
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp
    (pstar_mem_stdSimplex pop v)
  filter_upwards [lowerEntropyObs_condExp_eq hAudit n v pstar hmu_m hmu_bdd] with ω hce
  rw [hce]; exact crossEntropyVec_smoothedCandProp_le (card_I_pos pop) hp₀ hp₁

end LowerStoch

end LowerObs

end PlugInAndObservations

/-! ### Upper confidence sequence (`ent:app:upper`, `ent:prop:upper`) -/

section UpperCapAndBound

/-- Upper-end stake cap (`ent:eq:cap-upper`): `0 ≤ λ^U` and `λ^U ≤ 0.9 / (Z̄^U - hmin)` when
`Z̄^U - hmin > 0` (the cap is dropped when `Z̄^U - hmin ≤ 0`). -/
def SatisfiesUpperCap (zbar hmin lam : ℝ) : Prop :=
  0 ≤ lam ∧ (0 < zbar - hmin → lam ≤ (9 / 10 : ℝ) / (zbar - hmin))

lemma satisfiesUpperCap_def (zbar hmin lam : ℝ) : SatisfiesUpperCap zbar hmin lam =
    (0 ≤ lam ∧ (0 < zbar - hmin → lam ≤ (9 / 10 : ℝ) / (zbar - hmin))) := by rfl

lemma satisfiesUpperCap_iff {zbar hmin lam : ℝ} : SatisfiesUpperCap zbar hmin lam ↔
    0 ≤ lam ∧ (0 < zbar - hmin → lam ≤ (9 / 10 : ℝ) / (zbar - hmin)) := by rfl

@[simp] lemma satisfiesUpperCap_zero (zbar hmin : ℝ) : SatisfiesUpperCap zbar hmin 0 :=
  ⟨le_rfl, fun h ↦ div_nonneg (by norm_num) h.le⟩

lemma SatisfiesUpperCap.nonneg {zbar hmin lam : ℝ} (h : SatisfiesUpperCap zbar hmin lam) :
    0 ≤ lam := h.1

lemma SatisfiesUpperCap.mono_hmin {zbar h₁ h₂ lam : ℝ} (hle : h₁ ≤ h₂)
    (h : SatisfiesUpperCap zbar h₁ lam) : SatisfiesUpperCap zbar h₂ lam :=
  ⟨h.1, fun h2 ↦ (h.2 (by linarith)).trans (div_le_div_of_nonneg_left (by norm_num) h2
    (by linarith))⟩

/-- Under `SatisfiesUpperCap zbar hmin lam`, every factor `1 - lam * (z - h)` with `z ≤ zbar`
and `hmin ≤ h` is bounded below by `0.1`. -/
theorem upperEntropyFactor_ge_one_tenth {zbar hmin lam z h : ℝ}
    (hcap : SatisfiesUpperCap zbar hmin lam) (hz : z ≤ zbar) (hh : hmin ≤ h) :
    (1 / 10 : ℝ) ≤ 1 - lam * (z - h) := by
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub hz hh) hcap.1
  have h2 : lam * (zbar - hmin) ≤ 9 / 10 := by
    by_cases hpos : 0 < zbar - hmin
    · exact (le_div_iff₀ hpos).mp (hcap.2 hpos)
    · exact (mul_nonpos_of_nonneg_of_nonpos hcap.1 (not_lt.mp hpos)).trans (by norm_num)
  linarith

variable {Ω : Type*}

/-- Upper entropy confidence bound `U_t = inf ({h ∈ [0, log |L|] | ∃ s ≤ t, 1 / α ≤ E_s(h)} ∪
{log |L|})`, matching fallback `log |L|` when empty (`ent:prop:upper`). -/
noncomputable def upperEntropyBound (E : ℝ → ℕ → Ω → ℝ) (L_card : ℕ) (α : ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  sInf ({h ∈ Set.Icc (0 : ℝ) (Real.log L_card) | ∃ s ≤ t, 1 / α ≤ E h s ω} ∪
    {Real.log L_card})

lemma upperEntropyBound_def (E : ℝ → ℕ → Ω → ℝ) (L_card : ℕ) (α : ℝ) (t : ℕ) (ω : Ω) :
    upperEntropyBound E L_card α t ω =
      sInf ({h ∈ Set.Icc (0 : ℝ) (Real.log L_card) | ∃ s ≤ t, 1 / α ≤ E h s ω} ∪
        {Real.log L_card}) := by rfl

lemma upperEntropyBound_mem_Icc (E : ℝ → ℕ → Ω → ℝ) {L_card : ℕ} (hL : 1 ≤ L_card) (α : ℝ)
    (t : ℕ) (ω : Ω) : upperEntropyBound E L_card α t ω ∈ Set.Icc (0 : ℝ) (Real.log L_card) := by
  have h0 : 0 ≤ Real.log L_card := Real.log_nonneg (Nat.one_le_cast.mpr hL)
  rw [upperEntropyBound_def]
  exact ⟨le_csInf ⟨_, Or.inr rfl⟩ (by rintro _ (h | rfl); exacts [h.1.1, h0]),
    csInf_le ⟨0, by rintro _ (h | rfl); exacts [h.1.1, h0]⟩ (Or.inr rfl)⟩

theorem upperEntropyBound_antitone (E : ℝ → ℕ → Ω → ℝ) (L_card : ℕ) (α : ℝ) (ω : Ω) :
    Antitone (fun t ↦ upperEntropyBound E L_card α t ω) := fun t₁ t₂ hle ↦ by
  dsimp only; rw [upperEntropyBound_def, upperEntropyBound_def]
  have hbd : BddBelow ({h ∈ Set.Icc (0 : ℝ) (Real.log L_card) |
      ∃ s ≤ t₂, 1 / α ≤ E h s ω} ∪ {Real.log L_card}) :=
    ⟨0, by rintro _ (h | rfl); exacts [h.1.1, nat_log_nonneg L_card]⟩
  exact csInf_le_csInf hbd ⟨_, Or.inr rfl⟩ (Set.union_subset_union_left _ fun _ hx ↦
    ⟨hx.1, let ⟨s, hs, he⟩ := hx.2; ⟨s, hs.trans hle, he⟩⟩)

end UpperCapAndBound

section UpperConfidenceSequence

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
  [DecidableEq I] [DecidableEq L] [DecidableEq G]

/-- Predictable upper range `Z̄^U_t` (`ent:eq:range-upper`) bounding `Z^U_t`. -/
noncomputable def upperEntropyRange (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (q : G → L → ℝ) (r : L → ℝ) (π : G → ℝ) : ℝ :=
  let active := Finset.univ.filter fun g : G ↦ 0 < remSize pop A g
  let maxPsi := Finset.univ.sup' (@Finset.univ_nonempty L _ pop.nonemptyLabels)
    (fun s : L ↦ Real.log (1 / r s))
  crossEntropyVec (plugInProp pop v A q) r + if h : active.Nonempty then active.sup' h fun g ↦
    ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
      (maxPsi - ∑ s : L, q g s * Real.log (1 / r s)) else 0

lemma upperEntropyRange_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (q : G → L → ℝ) (r : L → ℝ) (π : G → ℝ) : upperEntropyRange pop v A q r π =
      let active := Finset.univ.filter fun g : G ↦ 0 < remSize pop A g
      let maxPsi := Finset.univ.sup' (@Finset.univ_nonempty L _ pop.nonemptyLabels)
        (fun s : L ↦ Real.log (1 / r s))
      crossEntropyVec (plugInProp pop v A q) r + if h : active.Nonempty then active.sup' h fun g ↦
        ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
          (maxPsi - ∑ s : L, q g s * Real.log (1 / r s)) else 0 := by rfl

/-- Deterministic pointwise bound `Z^U_t ≤ Z̄^U_t` whenever all records are audited or the
sampled record is unaudited in a stratum with positive sampling probability. -/
theorem upperEntropyObsAt_le_upperEntropyRange (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (q : G → L → ℝ) (r : L → ℝ) (π : G → ℝ) (j : I)
    (hrem : A = Finset.univ ∨ (j ∉ A ∧ 0 < π (pop.stratum j))) :
    upperEntropyObsAt pop v A q r π j ≤ upperEntropyRange pop v A q r π := by
  rw [upperEntropyObsAt_def, upperEntropyRange_def]; refine add_le_add_right ?_ _
  rcases hrem with rfl | ⟨hjA, hpi⟩
  · simp [remSize_univ]
  · have hmem : pop.stratum j ∈ Finset.univ.filter fun g : G ↦ 0 < remSize pop A g := by
      simp [(remSize_pos_iff pop A (pop.stratum j)).mpr ⟨j, rfl, hjA⟩]
    rw [dite_eq_left ⟨_, hmem⟩]
    have hwt : 0 ≤ (remSize pop A (pop.stratum j) : ℝ) /
        ((Fintype.card I : ℝ) * π (pop.stratum j)) :=
      div_nonneg (Nat.cast_nonneg _) (mul_pos (card_I_pos pop) hpi).le
    have hpsi := Finset.le_sup' (fun s : L ↦ Real.log (1 / r s)) (Finset.mem_univ (v j))
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hpsi _) hwt).trans
      (Finset.le_sup' (fun g ↦ ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
        (Finset.univ.sup' (@Finset.univ_nonempty L _ pop.nonemptyLabels)
          (fun s : L ↦ Real.log (1 / r s)) - ∑ s : L, q g s * Real.log (1 / r s))) hmem)

section UpperProcess

variable {Ω : Type*}

section UpperProcessDecls

variable (pop : LabeledPopulation I L G) (v : I → L) (audited : ℕ → Ω → Finset I)
  (rec : ℕ → Ω → I) (pi : ℕ → Ω → G → ℝ) (q : ℕ → Ω → G → L → ℝ) (r : ℕ → Ω → L → ℝ)
  (lamU : ℕ → Ω → ℝ)

/-- Upper-end e-process `E^U_t(h) = ∏_{i < t} (1 - λ^U_i (Z^U_i - h))` (`ent:app:upper`). -/
noncomputable def upperEntropyEProcess (h : ℝ) : ℕ → Ω → ℝ :=
  bettingWealthProcess (fun n ω ↦ upperEntropyObsAt pop v (audited n ω) (q n ω) (r n ω)
    (pi n ω) (rec n ω)) (fun n ω ↦ -lamU n ω) h

lemma upperEntropyEProcess_def (h : ℝ) (t : ℕ) (ω : Ω) :
    upperEntropyEProcess pop v audited rec pi q r lamU h t ω = bettingWealthProcess
      (fun n ω ↦ upperEntropyObsAt pop v (audited n ω) (q n ω) (r n ω) (pi n ω) (rec n ω))
      (fun n ω ↦ -lamU n ω) h t ω := by rfl

@[simp] lemma upperEntropyEProcess_zero (h : ℝ) :
    upperEntropyEProcess pop v audited rec pi q r lamU h 0 = 1 := by
  ext ω; rw [upperEntropyEProcess_def, bettingWealthProcess_zero]

@[simp] lemma upperEntropyEProcess_succ (h : ℝ) (t : ℕ) (ω : Ω) :
    upperEntropyEProcess pop v audited rec pi q r lamU h (t + 1) ω =
      upperEntropyEProcess pop v audited rec pi q r lamU h t ω * (1 - lamU t ω *
        (upperEntropyObsAt pop v (audited t ω) (q t ω) (r t ω) (pi t ω) (rec t ω) - h)) := by
  rw [upperEntropyEProcess_def, bettingWealthProcess_succ, ← upperEntropyEProcess_def]; ring

/-- Sign-reversal identity `1 - λ^U (Z^U - h) = 1 + λ^U ((-Z^U) - (-h))` rewriting
`upperEntropyEProcess` into a nonnegative-stake `bettingWealthProcess`. -/
theorem upperEntropyEProcess_eq_neg_bettingWealthProcess (h : ℝ) :
    upperEntropyEProcess pop v audited rec pi q r lamU h = bettingWealthProcess
      (fun n ω ↦ -upperEntropyObsAt pop v (audited n ω) (q n ω) (r n ω) (pi n ω) (rec n ω))
      lamU (-h) := by
  ext t ω; induction t with
  | zero => simp
  | succ t ih => rw [upperEntropyEProcess_succ, bettingWealthProcess_succ, ih]; ring

lemma upperEntropyEProcess_monotoneOn {hmin : ℝ} (t : ℕ) (ω : Ω) (hlam : ∀ i < t, 0 ≤ lamU i ω)
    (hfac : ∀ i < t, 0 ≤ 1 - lamU i ω *
      (upperEntropyObsAt pop v (audited i ω) (q i ω) (r i ω) (pi i ω) (rec i ω) - hmin)) :
    MonotoneOn (fun h ↦ upperEntropyEProcess pop v audited rec pi q r lamU h t ω)
      (Set.Ici hmin) := fun h₁ hh₁ h₂ _ hle ↦ by
  simp only [upperEntropyEProcess_def, bettingWealthProcess_eq_prod]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hi' := Finset.mem_range.mp hi; have : hmin ≤ h₁ := hh₁
    linarith [hfac i hi', mul_le_mul_of_nonneg_left (show _ - h₁ ≤ _ - hmin by linarith)
      (hlam i hi')]
  · have hi' := Finset.mem_range.mp hi
    linarith [mul_le_mul_of_nonneg_left (show _ - h₂ ≤ _ - h₁ by linarith) (hlam i hi')]

end UpperProcessDecls

private lemma ae_upperEntropyFactor_ge_one_tenth {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi)
    (v : I → L) (q : ℕ → Ω → G → L → ℝ) (r : ℕ → Ω → L → ℝ) (lamU : ℕ → Ω → ℝ)
    {hmin : ℕ → Ω → ℝ} {h : ℝ} (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap
      (upperEntropyRange pop v (audited n ω) (q n ω) (r n ω) (pi n ω)) (hmin n ω) (lamU n ω))
    (hhmin : ∀ n, ∀ᵐ ω ∂P, hmin n ω ≤ h) (n : ℕ) : ∀ᵐ ω ∂P, (1 / 10 : ℝ) ≤ 1 - lamU n ω *
      (upperEntropyObsAt pop v (audited n ω) (q n ω) (r n ω) (pi n ω) (rec n ω) - h) := by
  filter_upwards [hAudit.ae_univ_or_notMem_and_pi_pos n, hcap n, hhmin n] with ω hrem hcapω hhω
  exact upperEntropyFactor_ge_one_tenth hcapω (upperEntropyObsAt_le_upperEntropyRange pop v
    (audited n ω) (q n ω) (r n ω) (pi n ω) (rec n ω) hrem) hhω

section UpperValidity

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

section UpperValidityDecls

variable {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
  {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
  {q : ℕ → Ω → G → L → ℝ} (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
  (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {r : ℕ → Ω → L → ℝ}
  (hr_m : ∀ n s, StronglyMeasurable[ℱ n] (fun ω ↦ r n ω s))
  (hr_bdd : ∀ n, ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r n ω s)| ≤ B)
  (hr_simplex : ∀ n, ∀ᵐ ω ∂P, (∀ s, 0 < r n ω s) ∧ ∑ s : L, r n ω s ≤ 1)
  {lamU : ℕ → Ω → ℝ} (hlam_m : ∀ n, StronglyMeasurable[ℱ n] (lamU n))

include hAudit hq_m hq_bdd hr_m hr_bdd hr_simplex hlam_m

/-- For any `h ≤ shannonVec p^\star` bounded below by `hmin` (`hmin = 0` in the basic version),
`upperEntropyEProcess` at `h` is a test supermartingale. -/
theorem isTestSupermartingale_upperEntropyEProcess {hmin : ℕ → Ω → ℝ}
    (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap (upperEntropyRange pop v (audited n ω) (q n ω) (r n ω)
      (pi n ω)) (hmin n ω) (lamU n ω)) {h : ℝ} (hh_le : h ≤ shannonVec (correctedProp fun r₀ s ↦
      (confusionMatrix pop v r₀ s : ℝ))) (hhmin : ∀ n, ∀ᵐ ω ∂P, hmin n ω ≤ h) :
    IsTestSupermartingale (upperEntropyEProcess pop v audited rec pi q r lamU h) ℱ P := by
  rw [upperEntropyEProcess_eq_neg_bettingWealthProcess]
  let Z : ℕ → Ω → ℝ := fun n ω ↦
    upperEntropyObsAt pop v (audited n ω) (q n ω) (r n ω) (pi n ω) (rec n ω)
  have hcond : ∀ n, P[(fun ω ↦ -Z n ω) | ℱ n] ≤ᵐ[P] fun _ ↦ -h := fun n ↦ by
    rw [show (fun ω ↦ -Z n ω) = -Z n from rfl]
    filter_upwards [condExp_neg (μ := P) (Z n) (ℱ n), shannonVec_le_upperEntropyObs_condExp
      hAudit n v (hq_m n) (hq_bdd n) (hr_m n) (hr_bdd n) (hr_simplex n)] with ω h1 h2
    rw [h1, Pi.neg_apply]; linarith
  have hnn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lamU n ω * (-Z n ω - -h) := fun n ↦
    (ae_upperEntropyFactor_ge_one_tenth hAudit v q r lamU hcap hhmin n).mono fun _ hω ↦ by
      change (0 : ℝ) ≤ _; linarith
  exact isTestSupermartingale_bettingWealthProcess
    (fun n ↦ (stronglyMeasurable_upperEntropyObs hAudit n v (hq_m n) (hr_m n)).neg)
    (fun n ↦ (upperEntropyObs_integrable hAudit n v (hq_m n) (hq_bdd n) (hr_m n) (hr_bdd n)).neg)
    hlam_m hnn (fun n ↦ (hcap n).mono fun _ hω ↦ hω.1) hcond

theorem isEProcess_upperEntropyEProcess {hmin : ℕ → Ω → ℝ}
    (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap (upperEntropyRange pop v (audited n ω) (q n ω) (r n ω)
      (pi n ω)) (hmin n ω) (lamU n ω)) {h : ℝ} (hh_le : h ≤ shannonVec (correctedProp fun r₀ s ↦
      (confusionMatrix pop v r₀ s : ℝ))) (hhmin : ∀ n, ∀ᵐ ω ∂P, hmin n ω ≤ h) :
    IsEProcess (upperEntropyEProcess pop v audited rec pi q r lamU h) ℱ P :=
  (isTestSupermartingale_upperEntropyEProcess hAudit v hq_m hq_bdd hr_m hr_bdd hr_simplex
    hlam_m hcap hh_le hhmin).isEProcess

lemma upperEntropyBound_compl_le (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap (upperEntropyRange
      pop v (audited n ω) (q n ω) (r n ω) (pi n ω)) 0 (lamU n ω)) {αp : ℝ} (hαp : 0 < αp) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    let U := upperEntropyBound (upperEntropyEProcess pop v audited rec pi q r lamU)
      (Fintype.card L) αp
    P.real {ω | ∀ t : ℕ, shannonVec pstar ≤ U t ω}ᶜ ≤ αp := by
  intro pstar U
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp
    (pstar_mem_stdSimplex pop v)
  obtain ⟨hH_nn, hH_le⟩ := shannonVec_bounds hp₀ hp₁
  have hville := (isEProcess_upperEntropyEProcess hAudit v hq_m hq_bdd hr_m hr_bdd hr_simplex
    hlam_m hcap le_rfl (fun _ ↦ Eventually.of_forall fun _ ↦ hH_nn)).measureReal_exists_one_div_le
    hαp
  have hae_cap := ae_all_iff.mpr fun n ↦ (hcap n).and (ae_upperEntropyFactor_ge_one_tenth hAudit v
    q r lamU hcap (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) n)
  refine (measureReal_mono_ae ?_).trans hville
  filter_upwards [hae_cap] with ω hω hnot
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hnot
  obtain ⟨t, ht⟩ := hnot
  have hlt : sInf ({h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)) |
      ∃ s ≤ t, 1 / αp ≤ upperEntropyEProcess pop v audited rec pi q r lamU h s ω} ∪
        {Real.log (Fintype.card L)}) < shannonVec pstar := by
    simpa only [U, upperEntropyBound_def] using ht
  obtain ⟨h, ⟨⟨hh0, _⟩, s, _, hs⟩ | rfl, hh_lt⟩ := exists_lt_of_csInf_lt ⟨_, Or.inr rfl⟩ hlt
  · exact ⟨s, hs.trans (upperEntropyEProcess_monotoneOn pop v audited rec pi q r lamU
      (hmin := 0) s ω (fun i _ ↦ (hω i).1.1) (fun i _ ↦ by linarith [(hω i).2]) hh0 hH_nn
      hh_lt.le)⟩
  · exact False.elim (not_lt_of_ge hH_le hh_lt)

/-- **Proposition `ent:prop:upper` (Upper confidence sequence)**: for any `α_+ > 0` and
predictable stakes satisfying the zero-floor upper cap (`hmin = 0`),
`P{H^\star ≤ U_t ∀ t} ≥ 1 - α_+`. -/
theorem upperEntropyBound_valid (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap (upperEntropyRange pop v
      (audited n ω) (q n ω) (r n ω) (pi n ω)) 0 (lamU n ω)) {αp : ℝ} (hαp : 0 < αp) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    let U := upperEntropyBound (upperEntropyEProcess pop v audited rec pi q r lamU)
      (Fintype.card L) αp
    1 - αp ≤ P.real {ω | ∀ t : ℕ, shannonVec pstar ≤ U t ω} :=
  one_sub_le_measureReal_of_compl_le
    (upperEntropyBound_compl_le hAudit v hq_m hq_bdd hr_m hr_bdd hr_simplex hlam_m hcap hαp)

end UpperValidityDecls

end UpperValidity

end UpperProcess

end UpperConfidenceSequence

end Papers.arxiv_2610_33262
