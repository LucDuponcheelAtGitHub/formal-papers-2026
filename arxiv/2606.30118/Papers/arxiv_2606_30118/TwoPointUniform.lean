module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_30118.Defs
import Mathlib.Probability.Independence.InfinitePi

/-!
# Canonical Two-Point Uniform Product Space and Tie-Breaking Events

This module constructs the canonical single product probability space
$\mathbb{N} \to \mathrm{Bool} \times \mathbb{R}$ carrying i.i.d. two-point rewards and
$\mathrm{Unif}(0, 1]$ tie-breaking random variables across all stages under standard Lean axioms
(`proof_upper.tex`, lines 50–58; `upper_bound_common_decay.tex`, Remark 3;
`comparision_value_quantile.tex`, Appendix A.1, Proposition 10).

## Main declarations

- `Papers.arxiv_2606_30118.twoPointUniformStageMeasure`,
  `Papers.arxiv_2606_30118.twoPointUniformMeasure`,
  `Papers.arxiv_2606_30118.twoPointCanonicalRareEvent`,
  `Papers.arxiv_2606_30118.twoPointCanonicalUnif`.
- `Papers.arxiv_2606_30118.isProbabilityMeasure_twoPointUniformMeasure`,
  `Papers.arxiv_2606_30118.isProbabilityMeasure_twoPointUniformMeasure_inv_sq`,
  `Papers.arxiv_2606_30118.iIndepFun_twoPointUniform_coord`,
  `Papers.arxiv_2606_30118.measureReal_twoPointCanonicalRareEvent`,
  `Papers.arxiv_2606_30118.measureReal_twoPointCanonicalUnif_le`.
- `Papers.arxiv_2606_30118.identDistrib_twoPointBaseReward_canonical`,
  `Papers.arxiv_2606_30118.iIndepFun_twoPointBaseReward_canonical`,
  `Papers.arxiv_2606_30118.indepFun_twoPointBaseReward_twoPointCanonicalUnif`,
  `Papers.arxiv_2606_30118.iIndep_rare_tieBreakAcceptEvent_twoPointDecayedReward_canonical`,
  `Papers.arxiv_2606_30118.measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical`,
  `Papers.arxiv_2606_30118.isTwoPointThresholdProcess_tieBreak_canonical`,
  `Papers.arxiv_2606_30118.exists_isTwoPointThresholdProcess_tieBreak_canonical`.

## Source correspondence

- `proof_upper.tex` (lines 50–58) & `proof_upper_final.tex` (lines 38–45):
  `twoPointUniformStageMeasure`, `twoPointUniformMeasure`, `twoPointCanonicalRareEvent`,
  `isTwoPointThresholdProcess_tieBreak_canonical`,
  `exists_isTwoPointThresholdProcess_tieBreak_canonical`.
- `upper_bound_common_decay.tex` (Remark 3) & `comparision_value_quantile.tex` (Appendix A.1,
  Proposition 10): `twoPointCanonicalUnif`, `measureReal_twoPointCanonicalUnif_le`,
  `iIndep_rare_tieBreakAcceptEvent_twoPointDecayedReward_canonical`,
  `measureReal_tieBreakAcceptEvent_twoPointDecayedReward_eq_of_mem_phaseInterval`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_30118

private theorem inv_sq_le_one_local (n : ℕ) : 1 / (n : ℝ) ^ 2 ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)

private noncomputable def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

private theorem isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) := by
  constructor
  simp only [bernoulliBoolMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]

private theorem isProbabilityMeasure_volume_restrict_unit :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Per-stage product law on $\mathrm{Bool} \times \mathbb{R}$ coupling a $\mathrm{Bernoulli}(q)$
rare-draw indicator with an independent $\mathrm{Unif}[0, 1]$ tie-breaker (`proof_upper.tex`,
lines 50–58; `upper_bound_common_decay.tex`, Remark 3; `comparision_value_quantile.tex`,
lines 80–90 and 141). -/
noncomputable def twoPointUniformStageMeasure (q : ℝ) : Measure (Bool × ℝ) :=
  (ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false).prod
    (volume.restrict (Icc (0 : ℝ) 1))

theorem twoPointUniformStageMeasure_def (q : ℝ) :
    twoPointUniformStageMeasure q =
      (ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false).prod
        (volume.restrict (Icc (0 : ℝ) 1)) := by
  rfl

/-- Infinite product law on $\mathbb{N} \to \mathrm{Bool} \times \mathbb{R}$ realizing a single
probability space for all two-point rewards and tie-breaking policies simultaneously across stages
$i \in \mathbb{N}$ (`proof_upper.tex`, lines 50–58; `comparision_value_quantile.tex`,
lines 80–90). -/
noncomputable def twoPointUniformMeasure (q : ℝ) : Measure (ℕ → Bool × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ twoPointUniformStageMeasure q)

theorem twoPointUniformMeasure_def (q : ℝ) :
    twoPointUniformMeasure q = Measure.infinitePi (fun _ : ℕ ↦ twoPointUniformStageMeasure q) := by
  rfl

/-- Canonical stage-$i$ rare-draw event $\{(\omega_i)_1 = \mathrm{true}\}$ on
$\mathbb{N} \to \mathrm{Bool} \times \mathbb{R}$. -/
def twoPointCanonicalRareEvent (i : ℕ) : Set (ℕ → Bool × ℝ) :=
  {ω | (ω i).1 = true}

theorem twoPointCanonicalRareEvent_def (i : ℕ) :
    twoPointCanonicalRareEvent i = {ω | (ω i).1 = true} := by
  rfl

@[simp]
theorem mem_twoPointCanonicalRareEvent {i : ℕ} {ω : ℕ → Bool × ℝ} :
    ω ∈ twoPointCanonicalRareEvent i ↔ (ω i).1 = true :=
  Iff.rfl

private noncomputable def unitTieBreakProj (u : ℝ) : ℝ :=
  by
    classical
    exact if u ∈ Ioc (0 : ℝ) 1 then u else 1

private theorem measurable_unitTieBreakProj : Measurable unitTieBreakProj := by
  classical
  exact measurable_id.ite measurableSet_Ioc measurable_const

private theorem unitTieBreakProj_pos (u : ℝ) : 0 < unitTieBreakProj u := by
  classical
  dsimp [unitTieBreakProj]
  split_ifs with h
  · exact h.1
  · exact zero_lt_one

private theorem unitTieBreakProj_le_one (u : ℝ) : unitTieBreakProj u ≤ 1 := by
  classical
  dsimp [unitTieBreakProj]
  split_ifs with h
  · exact h.2
  · exact le_rfl

private theorem measureReal_unitTieBreakProj_le {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real {u : ℝ | unitTieBreakProj u ≤ θ} = θ := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_unit
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · have hemp : {u : ℝ | unitTieBreakProj u ≤ 0} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact unitTieBreakProj_pos u
    simp [hemp]
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt1
    · have huniv : {u : ℝ | unitTieBreakProj u ≤ 1} = univ := by
        ext u
        simp [unitTieBreakProj_le_one u]
      rw [huniv, probReal_univ]
    · have hset : {u : ℝ | unitTieBreakProj u ≤ θ} = Ioc (0 : ℝ) θ := by
        ext u
        classical
        simp only [Set.mem_ofPred_eq, unitTieBreakProj, Set.mem_Ioc]
        split_ifs with hu
        · exact ⟨fun hle ↦ ⟨hu.1, hle⟩, fun h ↦ h.2⟩
        · exact ⟨fun hle ↦ (not_le_of_gt hθ_lt1 hle).elim,
            fun h ↦ (hu ⟨h.1, le_trans h.2 (le_of_lt hθ_lt1)⟩).elim⟩
      have hsub : Ioc (0 : ℝ) θ ⊆ Icc (0 : ℝ) 1 :=
        fun u hu ↦ ⟨le_of_lt hu.1, le_trans hu.2 (le_of_lt hθ_lt1)⟩
      rw [hset, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left hsub, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (le_of_lt hθ_pos)]

/-- Canonical stage-$i$ $\mathrm{Unif}(0, 1]$ tie-breaking random variable on
$\mathbb{N} \to \mathrm{Bool} \times \mathbb{R}$, equal to $(\omega_i)_2$ on $(0, 1]$ and
normalized to $1$ on the null complement so that $0 < U_i(\omega) \le 1$ holds pointwise across
the entire product space (`upper_bound_common_decay.tex`, Remark 3;
`comparision_value_quantile.tex`, line 141). -/
noncomputable def twoPointCanonicalUnif (i : ℕ) (ω : ℕ → Bool × ℝ) : ℝ :=
  unitTieBreakProj (ω i).2

theorem twoPointCanonicalUnif_def (i : ℕ) (ω : ℕ → Bool × ℝ) :
    twoPointCanonicalUnif i ω =
      by
        classical
        exact if (ω i).2 ∈ Ioc (0 : ℝ) 1 then (ω i).2 else 1 := by
  rfl

/-- Every value of `twoPointCanonicalUnif` is strictly positive. -/
theorem twoPointCanonicalUnif_pos (i : ℕ) (ω : ℕ → Bool × ℝ) :
    0 < twoPointCanonicalUnif i ω :=
  unitTieBreakProj_pos (ω i).2

/-- Every value of `twoPointCanonicalUnif` is at most $1$. -/
theorem twoPointCanonicalUnif_le_one (i : ℕ) (ω : ℕ → Bool × ℝ) :
    twoPointCanonicalUnif i ω ≤ 1 :=
  unitTieBreakProj_le_one (ω i).2

/-- For $q \in [0, 1]$, the per-stage law `twoPointUniformStageMeasure q` is a probability measure
on $\mathrm{Bool} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_twoPointUniformStageMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (twoPointUniformStageMeasure q) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
    isProbabilityMeasure_bernoulliBoolMeasure hq0 hq1
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_unit
  change IsProbabilityMeasure ((bernoulliBoolMeasure q).prod (volume.restrict (Icc (0 : ℝ) 1)))
  infer_instance

/-- For $q \in [0, 1]$, the infinite product law `twoPointUniformMeasure q` is a probability
measure on $\mathbb{N} \to \mathrm{Bool} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_twoPointUniformMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (twoPointUniformMeasure q) := by
  have : IsProbabilityMeasure (twoPointUniformStageMeasure q) :=
    isProbabilityMeasure_twoPointUniformStageMeasure hq0 hq1
  rw [twoPointUniformMeasure_def]
  infer_instance

/-- For every $n \in \mathbb{N}$, `twoPointUniformMeasure (1 / (n : ℝ) ^ 2)` is a probability
measure. -/
theorem isProbabilityMeasure_twoPointUniformMeasure_inv_sq (n : ℕ) :
    IsProbabilityMeasure (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)) :=
  isProbabilityMeasure_twoPointUniformMeasure (by positivity) (inv_sq_le_one_local n)

/-- Each canonical rare-draw event `twoPointCanonicalRareEvent i` is measurable. -/
theorem measurableSet_twoPointCanonicalRareEvent (i : ℕ) :
    MeasurableSet (twoPointCanonicalRareEvent i) :=
  (measurable_pi_apply i).fst (MeasurableSet.singleton true)

/-- Each canonical tie-breaker `twoPointCanonicalUnif i` is measurable. -/
theorem measurable_twoPointCanonicalUnif (i : ℕ) :
    Measurable (twoPointCanonicalUnif i) :=
  measurable_unitTieBreakProj.comp (measurable_pi_apply i).snd

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), the stage coordinates $\omega \mapsto
\omega_i$ are mutually independent across $i \in \mathbb{N}$. -/
theorem iIndepFun_twoPointUniform_coord {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ProbabilityTheory.iIndepFun (fun i (ω : ℕ → Bool × ℝ) ↦ ω i) (twoPointUniformMeasure q) := by
  have : IsProbabilityMeasure (twoPointUniformStageMeasure q) :=
    isProbabilityMeasure_twoPointUniformStageMeasure hq0 hq1
  rw [twoPointUniformMeasure_def]
  simpa [Function.comp_def] using
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ twoPointUniformStageMeasure q)
      (X := fun _ (z : Bool × ℝ) ↦ z) (fun _ ↦ measurable_id)

private theorem map_eval_twoPointUniformMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) :
    (twoPointUniformMeasure q).map (fun ω : ℕ → Bool × ℝ ↦ ω i) =
      twoPointUniformStageMeasure q := by
  have : IsProbabilityMeasure (twoPointUniformStageMeasure q) :=
    isProbabilityMeasure_twoPointUniformStageMeasure hq0 hq1
  rw [twoPointUniformMeasure_def]
  exact Measure.infinitePi_map_eval _ i

private theorem measureReal_preimage_twoPointUniformMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (i : ℕ) {S : Set (Bool × ℝ)} (hS : MeasurableSet S) :
    (twoPointUniformMeasure q).real ((fun ω : ℕ → Bool × ℝ ↦ ω i) ⁻¹' S) =
      q * (volume.restrict (Icc (0 : ℝ) 1)).real {u : ℝ | (true, u) ∈ S} +
        (1 - q) * (volume.restrict (Icc (0 : ℝ) 1)).real {u : ℝ | (false, u) ∈ S} := by
  have hprobB : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
    isProbabilityMeasure_bernoulliBoolMeasure hq0 hq1
  have hprobU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_unit
  let S_t : Set ℝ := (fun u : ℝ ↦ (true, u)) ⁻¹' S
  let S_f : Set ℝ := (fun u : ℝ ↦ (false, u)) ⁻¹' S
  have hSt : MeasurableSet S_t := (measurable_const.prodMk measurable_id) hS
  have hSf : MeasurableSet S_f := (measurable_const.prodMk measurable_id) hS
  have hdecomp : S = ({true} ×ˢ S_t) ∪ ({false} ×ˢ S_f) := by
    ext ⟨b, u⟩
    cases b <;> simp [S_t, S_f]
  have hdisj : Disjoint ({true} ×ˢ S_t) ({false} ×ˢ S_f) := by
    rw [Set.disjoint_left]
    rintro ⟨b, u⟩ h1 h2
    have ht : b = true := h1.1
    have hf : b = false := h2.1
    exact Bool.false_ne_true (hf.symm.trans ht)
  have hB_true : bernoulliBoolMeasure q {true} = ENNReal.ofReal q := by
    simp [bernoulliBoolMeasure]
  have hB_false : bernoulliBoolMeasure q {false} = ENNReal.ofReal (1 - q) := by
    simp [bernoulliBoolMeasure]
  have hmeas_eval :
      twoPointUniformMeasure q ((fun ω : ℕ → Bool × ℝ ↦ ω i) ⁻¹' S) =
        twoPointUniformStageMeasure q S := by
    rw [← Measure.map_apply (measurable_pi_apply i) hS,
      map_eval_twoPointUniformMeasure hq0 hq1 i]
  have hstage :
      twoPointUniformStageMeasure q S =
        ENNReal.ofReal q * (volume.restrict (Icc (0 : ℝ) 1)) S_t +
          ENNReal.ofReal (1 - q) * (volume.restrict (Icc (0 : ℝ) 1)) S_f := by
    change ((bernoulliBoolMeasure q).prod (volume.restrict (Icc (0 : ℝ) 1))) S = _
    rw [hdecomp,
      measure_union hdisj ((MeasurableSet.singleton false).prod hSf),
      Measure.prod_prod, Measure.prod_prod, hB_true, hB_false]
  rw [measureReal_def, hmeas_eval, hstage,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  rfl

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), each rare-draw event has probability $q$. -/
theorem measureReal_twoPointCanonicalRareEvent {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) :
    (twoPointUniformMeasure q).real (twoPointCanonicalRareEvent i) = q := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_unit
  have hS : MeasurableSet {z : Bool × ℝ | z.1 = true} :=
    measurable_fst (MeasurableSet.singleton true)
  have h := measureReal_preimage_twoPointUniformMeasure hq0 hq1 i hS
  simpa [twoPointCanonicalRareEvent, probReal_univ] using h

/-- Under `twoPointUniformMeasure (1 / (n : ℝ) ^ 2)`, each rare-draw event has probability
$1 / n^2$. -/
theorem measureReal_twoPointCanonicalRareEvent_inv_sq (n i : ℕ) :
    (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)).real (twoPointCanonicalRareEvent i) =
      1 / (n : ℝ) ^ 2 :=
  measureReal_twoPointCanonicalRareEvent (by positivity) (inv_sq_le_one_local n) i

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), each tie-breaker `twoPointCanonicalUnif i`
satisfies $\mathbb{P}(U_i \le \theta) = \theta$ for all $\theta \in [0, 1]$. -/
theorem measureReal_twoPointCanonicalUnif_le {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    (twoPointUniformMeasure q).real {ω | twoPointCanonicalUnif i ω ≤ θ} = θ := by
  have hS : MeasurableSet {z : Bool × ℝ | unitTieBreakProj z.2 ≤ θ} :=
    (measurable_unitTieBreakProj.comp measurable_snd) measurableSet_Iic
  have h := measureReal_preimage_twoPointUniformMeasure hq0 hq1 i hS
  change (twoPointUniformMeasure q).real
      ((fun ω : ℕ → Bool × ℝ ↦ ω i) ⁻¹' {z : Bool × ℝ | unitTieBreakProj z.2 ≤ θ}) = θ
  rw [h]
  simp only [Set.mem_ofPred_eq, measureReal_unitTieBreakProj_le hθ]
  ring

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), the canonical rare-draw events are mutually
independent across stages. -/
theorem iIndepSet_twoPointCanonicalRareEvent {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ProbabilityTheory.iIndepSet twoPointCanonicalRareEvent (twoPointUniformMeasure q) := by
  rw [ProbabilityTheory.iIndepSet_iff_iIndep]
  refine ProbabilityTheory.iIndep_of_iIndep_of_le
    (iIndepFun_twoPointUniform_coord hq0 hq1).iIndep fun i ↦ ?_
  rw [MeasurableSpace.generateFrom_le_iff]
  rintro B rfl
  exact ⟨{z : Bool × ℝ | z.1 = true}, measurable_fst (MeasurableSet.singleton true), rfl⟩

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), the canonical tie-breakers are mutually
independent across stages. -/
theorem iIndepFun_twoPointCanonicalUnif {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ProbabilityTheory.iIndepFun twoPointCanonicalUnif (twoPointUniformMeasure q) :=
  (iIndepFun_twoPointUniform_coord hq0 hq1).comp
    (fun _ (z : Bool × ℝ) ↦ unitTieBreakProj z.2)
    (fun _ ↦ measurable_unitTieBreakProj.comp measurable_snd)

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), all canonical tie-breakers are identically
distributed across stages. -/
theorem identDistrib_twoPointCanonicalUnif {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i j : ℕ) :
    ProbabilityTheory.IdentDistrib (twoPointCanonicalUnif i) (twoPointCanonicalUnif j)
      (twoPointUniformMeasure q) (twoPointUniformMeasure q) := by
  have hcoord :
      ProbabilityTheory.IdentDistrib (fun ω : ℕ → Bool × ℝ ↦ ω i) (fun ω ↦ ω j)
        (twoPointUniformMeasure q) (twoPointUniformMeasure q) :=
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := (measurable_pi_apply j).aemeasurable
      map_eq := by
        rw [map_eval_twoPointUniformMeasure hq0 hq1 i,
          map_eval_twoPointUniformMeasure hq0 hq1 j] }
  exact hcoord.comp (measurable_unitTieBreakProj.comp measurable_snd)

private theorem twoPointBaseReward_canonical_eq_comp (n : ℕ) (y : ℝ) (i : ℕ) :
    twoPointBaseReward twoPointCanonicalRareEvent n y i =
      (fun z : Bool × ℝ ↦ if z.1 = true then (n : ℝ) else y) ∘
        (fun ω : ℕ → Bool × ℝ ↦ ω i) := by
  ext ω
  by_cases h : (ω i).1 = true
  · have hm : ω ∈ twoPointCanonicalRareEvent i := h
    simp [hm, h]
  · have hm : ω ∉ twoPointCanonicalRareEvent i := h
    simp [hm, h]

/-- Each stage of `twoPointBaseReward twoPointCanonicalRareEvent n y` is measurable. -/
theorem measurable_twoPointBaseReward_canonical (n : ℕ) (y : ℝ) (i : ℕ) :
    Measurable (twoPointBaseReward twoPointCanonicalRareEvent n y i) := by
  rw [twoPointBaseReward_canonical_eq_comp]
  exact (measurable_const.ite (measurable_fst (MeasurableSet.singleton true))
    measurable_const).comp (measurable_pi_apply i)

/-- Each stage of `twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent` is measurable. -/
theorem measurable_twoPointDecayedReward_canonical (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ)
    (i : ℕ) :
    Measurable (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent i) := by
  rw [twoPointDecayedReward_def]
  exact measurable_const.mul (measurable_twoPointBaseReward_canonical n y i)

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), any two stages of the canonical two-point
base reward sequence are identically distributed. -/
theorem identDistrib_twoPointBaseReward_twoPointUniformMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (y : ℝ) (i j : ℕ) :
    ProbabilityTheory.IdentDistrib
      (twoPointBaseReward twoPointCanonicalRareEvent n y i)
      (twoPointBaseReward twoPointCanonicalRareEvent n y j)
      (twoPointUniformMeasure q) (twoPointUniformMeasure q) := by
  have hcoord :
      ProbabilityTheory.IdentDistrib (fun ω : ℕ → Bool × ℝ ↦ ω i) (fun ω ↦ ω j)
        (twoPointUniformMeasure q) (twoPointUniformMeasure q) :=
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := (measurable_pi_apply j).aemeasurable
      map_eq := by
        rw [map_eval_twoPointUniformMeasure hq0 hq1 i,
          map_eval_twoPointUniformMeasure hq0 hq1 j] }
  rw [twoPointBaseReward_canonical_eq_comp n y i, twoPointBaseReward_canonical_eq_comp n y j]
  exact hcoord.comp (measurable_const.ite (measurable_fst (MeasurableSet.singleton true))
    measurable_const)

/-- Under `twoPointUniformMeasure (1 / (n : ℝ) ^ 2)`, any two stages of the canonical two-point
base reward sequence are identically distributed. -/
theorem identDistrib_twoPointBaseReward_canonical (n : ℕ) (y : ℝ) (i j : ℕ) :
    ProbabilityTheory.IdentDistrib
      (twoPointBaseReward twoPointCanonicalRareEvent n y i)
      (twoPointBaseReward twoPointCanonicalRareEvent n y j)
      (twoPointUniformMeasure (1 / (n : ℝ) ^ 2))
      (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)) :=
  identDistrib_twoPointBaseReward_twoPointUniformMeasure
    (by positivity) (inv_sq_le_one_local n) n y i j

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), the canonical two-point base rewards are
mutually independent across stages. -/
theorem iIndepFun_twoPointBaseReward_twoPointUniformMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (y : ℝ) :
    ProbabilityTheory.iIndepFun
      (twoPointBaseReward twoPointCanonicalRareEvent n y) (twoPointUniformMeasure q) := by
  have heq :
      twoPointBaseReward twoPointCanonicalRareEvent n y =
        fun i ↦ (fun z : Bool × ℝ ↦ if z.1 = true then (n : ℝ) else y) ∘
          (fun ω : ℕ → Bool × ℝ ↦ ω i) := by
    ext i ω
    exact congr_fun (twoPointBaseReward_canonical_eq_comp n y i) ω
  rw [heq]
  exact (iIndepFun_twoPointUniform_coord hq0 hq1).comp _ fun _ ↦
    measurable_const.ite (measurable_fst (MeasurableSet.singleton true)) measurable_const

/-- Under `twoPointUniformMeasure (1 / (n : ℝ) ^ 2)`, the canonical two-point base rewards are
mutually independent across stages. -/
theorem iIndepFun_twoPointBaseReward_canonical (n : ℕ) (y : ℝ) :
    ProbabilityTheory.iIndepFun
      (twoPointBaseReward twoPointCanonicalRareEvent n y)
      (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)) :=
  iIndepFun_twoPointBaseReward_twoPointUniformMeasure (by positivity) (inv_sq_le_one_local n) n y

/-- Under `twoPointUniformMeasure q` ($q \in [0, 1]$), at each stage $i$ the canonical two-point
base reward $Y_i$ and the tie-breaking uniform variable $U_i$ are independent. -/
theorem indepFun_twoPointBaseReward_twoPointCanonicalUnif {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (y : ℝ) (i : ℕ) :
    ProbabilityTheory.IndepFun
      (twoPointBaseReward twoPointCanonicalRareEvent n y i)
      (twoPointCanonicalUnif i)
      (twoPointUniformMeasure q) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
    isProbabilityMeasure_bernoulliBoolMeasure hq0 hq1
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_unit
  have : IsProbabilityMeasure (twoPointUniformMeasure q) :=
    isProbabilityMeasure_twoPointUniformMeasure hq0 hq1
  let fY : Bool → ℝ := fun b ↦ if b = true then (n : ℝ) else y
  have hfY : Measurable fY := measurable_const.ite (MeasurableSet.singleton true) measurable_const
  have hstage :
      ProbabilityTheory.IndepFun (fun z : Bool × ℝ ↦ fY z.1)
        (fun z : Bool × ℝ ↦ unitTieBreakProj z.2) (twoPointUniformStageMeasure q) := by
    change ProbabilityTheory.IndepFun (fun z : Bool × ℝ ↦ fY z.1)
      (fun z : Bool × ℝ ↦ unitTieBreakProj z.2)
      ((bernoulliBoolMeasure q).prod (volume.restrict (Icc (0 : ℝ) 1)))
    exact ProbabilityTheory.indepFun_prod hfY measurable_unitTieBreakProj
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hstage ⊢
  intro s t hs ht
  have hY_pre : twoPointBaseReward twoPointCanonicalRareEvent n y i ⁻¹' s =
      (fun ω : ℕ → Bool × ℝ ↦ ω i) ⁻¹' ((fun z : Bool × ℝ ↦ fY z.1) ⁻¹' s) := by
    ext ω; simp [fY, twoPointBaseReward_canonical_eq_comp]
  have hU_pre : twoPointCanonicalUnif i ⁻¹' t =
      (fun ω : ℕ → Bool × ℝ ↦ ω i) ⁻¹' ((fun z : Bool × ℝ ↦ unitTieBreakProj z.2) ⁻¹' t) := rfl
  have hs' : MeasurableSet ((fun z : Bool × ℝ ↦ fY z.1) ⁻¹' s) := (hfY.comp measurable_fst) hs
  have ht' : MeasurableSet ((fun z : Bool × ℝ ↦ unitTieBreakProj z.2) ⁻¹' t) :=
    (measurable_unitTieBreakProj.comp measurable_snd) ht
  rw [hY_pre, hU_pre, ← Set.preimage_inter,
    ← Measure.map_apply (measurable_pi_apply i) (hs'.inter ht'),
    ← Measure.map_apply (measurable_pi_apply i) hs',
    ← Measure.map_apply (measurable_pi_apply i) ht',
    map_eval_twoPointUniformMeasure hq0 hq1 i]
  exact hstage s t hs ht

private def stageTieBreakSet (c : ℝ) (n : ℕ) (y α θ : ℝ) : Set (Bool × ℝ) :=
  let r : Bool × ℝ → ℝ := fun z ↦ c * (if z.1 = true then (n : ℝ) else y)
  {z | α < r z} ∪ ({z | r z = α} ∩ {z | unitTieBreakProj z.2 ≤ θ})

private theorem measurableSet_stageTieBreakSet (c : ℝ) (n : ℕ) (y α θ : ℝ) :
    MeasurableSet (stageTieBreakSet c n y α θ) := by
  have hr : Measurable (fun z : Bool × ℝ ↦ c * (if z.1 = true then (n : ℝ) else y)) :=
    measurable_const.mul (measurable_const.ite (measurable_fst (MeasurableSet.singleton true))
      measurable_const)
  have hu : Measurable (fun z : Bool × ℝ ↦ unitTieBreakProj z.2) :=
    measurable_unitTieBreakProj.comp measurable_snd
  exact (hr measurableSet_Ioi).union
    ((hr (MeasurableSet.singleton α)).inter (hu measurableSet_Iic))

private theorem tieBreakAcceptEvent_twoPointBaseReward_eq_preimage (n : ℕ) (y : ℝ)
    (α θ : ℕ → ℝ) (i : ℕ) :
    tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y)
      twoPointCanonicalUnif α θ i =
      (fun ω : ℕ → Bool × ℝ ↦ ω i) ⁻¹' stageTieBreakSet 1 n y (α i) (θ i) := by
  ext ω
  have hY : twoPointBaseReward twoPointCanonicalRareEvent n y i ω =
      1 * (if (ω i).1 = true then (n : ℝ) else y) := by
    rw [one_mul]
    exact congr_fun (twoPointBaseReward_canonical_eq_comp n y i) ω
  simp only [tieBreakAcceptEvent_def, stageTieBreakSet, Set.mem_preimage, Set.mem_union,
    Set.mem_inter_iff, Set.mem_ofPred_eq, hY, twoPointCanonicalUnif]

private theorem tieBreakAcceptEvent_twoPointDecayedReward_eq_preimage (γ : ℕ → ℝ) (n_s : ℕ → ℕ)
    (S n : ℕ) (y : ℝ) (α θ : ℕ → ℝ) (i : ℕ) :
    tieBreakAcceptEvent (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent)
      twoPointCanonicalUnif α θ i =
      (fun ω : ℕ → Bool × ℝ ↦ ω i) ⁻¹'
        stageTieBreakSet (stageDecay γ n_s S i) n y (α i) (θ i) := by
  ext ω
  have hX : twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent i ω =
      stageDecay γ n_s S i * (if (ω i).1 = true then (n : ℝ) else y) := by
    rw [twoPointDecayedReward_def, decayedReward_def,
      congr_fun (twoPointBaseReward_canonical_eq_comp n y i) ω]
    rfl
  simp only [tieBreakAcceptEvent_def, stageTieBreakSet, Set.mem_preimage, Set.mem_union,
    Set.mem_inter_iff, Set.mem_ofPred_eq, hX, twoPointCanonicalUnif]

/-- Measurability of the randomized tie-breaking acceptance event for the canonical two-point base
reward sequence at stage $i$. -/
theorem measurableSet_tieBreakAcceptEvent_twoPointBaseReward_canonical (n : ℕ) (y : ℝ)
    (α θ : ℕ → ℝ) (i : ℕ) :
    MeasurableSet
      (tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y)
        twoPointCanonicalUnif α θ i) := by
  rw [tieBreakAcceptEvent_twoPointBaseReward_eq_preimage]
  exact measurable_pi_apply i (measurableSet_stageTieBreakSet 1 n y (α i) (θ i))

/-- Measurability of the randomized tie-breaking acceptance event for the canonical decayed
two-point reward sequence at stage $i$. -/
theorem measurableSet_tieBreakAcceptEvent_twoPointDecayedReward_canonical (γ : ℕ → ℝ)
    (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) (α θ : ℕ → ℝ) (i : ℕ) :
    MeasurableSet
      (tieBreakAcceptEvent (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent)
        twoPointCanonicalUnif α θ i) := by
  rw [tieBreakAcceptEvent_twoPointDecayedReward_eq_preimage]
  exact measurable_pi_apply i
    (measurableSet_stageTieBreakSet (stageDecay γ n_s S i) n y (α i) (θ i))

/-- Mutual independence of the stage $\sigma$-algebras $\sigma(E_i, A_i)$ generated by the
canonical rare-draw events and base-reward tie-breaking acceptance events under
`twoPointUniformMeasure q` ($q \in [0, 1]$). -/
theorem iIndep_rare_tieBreakAcceptEvent_twoPointBaseReward_canonical {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (y : ℝ) (α θ : ℕ → ℝ) :
    ProbabilityTheory.iIndep
      (fun i ↦
        MeasurableSpace.generateFrom
          {twoPointCanonicalRareEvent i,
            tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y)
              twoPointCanonicalUnif α θ i})
      (twoPointUniformMeasure q) := by
  refine ProbabilityTheory.iIndep_of_iIndep_of_le
    (iIndepFun_twoPointUniform_coord hq0 hq1).iIndep fun i ↦ ?_
  rw [MeasurableSpace.generateFrom_le_iff]
  rintro B (rfl | rfl)
  · exact ⟨{z : Bool × ℝ | z.1 = true}, measurable_fst (MeasurableSet.singleton true), rfl⟩
  · exact ⟨stageTieBreakSet 1 n y (α i) (θ i),
      measurableSet_stageTieBreakSet 1 n y (α i) (θ i),
      (tieBreakAcceptEvent_twoPointBaseReward_eq_preimage n y α θ i).symm⟩

/-- Mutual independence of the stage $\sigma$-algebras $\sigma(E_i, B_i)$ generated by the
canonical rare-draw events and decayed observed-value tie-breaking acceptance events under
`twoPointUniformMeasure q` ($q \in [0, 1]$) (`comparision_value_quantile.tex`, Proposition 10). -/
theorem iIndep_rare_tieBreakAcceptEvent_twoPointDecayedReward_canonical {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) (α θ : ℕ → ℝ) :
    ProbabilityTheory.iIndep
      (fun i ↦
        MeasurableSpace.generateFrom
          {twoPointCanonicalRareEvent i,
            tieBreakAcceptEvent (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent)
              twoPointCanonicalUnif α θ i})
      (twoPointUniformMeasure q) := by
  refine ProbabilityTheory.iIndep_of_iIndep_of_le
    (iIndepFun_twoPointUniform_coord hq0 hq1).iIndep fun i ↦ ?_
  rw [MeasurableSpace.generateFrom_le_iff]
  rintro B (rfl | rfl)
  · exact ⟨{z : Bool × ℝ | z.1 = true}, measurable_fst (MeasurableSet.singleton true), rfl⟩
  · exact ⟨stageTieBreakSet (stageDecay γ n_s S i) n y (α i) (θ i),
      measurableSet_stageTieBreakSet (stageDecay γ n_s S i) n y (α i) (θ i),
      (tieBreakAcceptEvent_twoPointDecayedReward_eq_preimage γ n_s S n y α θ i).symm⟩

/-- Any two stages sharing the same decay factor, threshold, and tie-breaking parameter have
equal acceptance probability under `twoPointUniformMeasure q` ($q \in [0, 1]$). -/
theorem measureReal_tieBreakAcceptEvent_twoPointDecayedReward_eq_of_stageDecay_eq
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S n : ℕ} (y : ℝ)
    {α θ : ℕ → ℝ} {i j : ℕ} (hd : stageDecay γ n_s S i = stageDecay γ n_s S j)
    (hα : α i = α j) (hθ : θ i = θ j) :
    (twoPointUniformMeasure q).real
      (tieBreakAcceptEvent (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent)
        twoPointCanonicalUnif α θ i) =
    (twoPointUniformMeasure q).real
      (tieBreakAcceptEvent (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent)
        twoPointCanonicalUnif α θ j) := by
  rw [tieBreakAcceptEvent_twoPointDecayedReward_eq_preimage,
    tieBreakAcceptEvent_twoPointDecayedReward_eq_preimage, hd, hα, hθ,
    measureReal_preimage_twoPointUniformMeasure hq0 hq1 i
      (measurableSet_stageTieBreakSet _ n y _ _),
    measureReal_preimage_twoPointUniformMeasure hq0 hq1 j
      (measurableSet_stageTieBreakSet _ n y _ _)]

/-- Within any phase interval $\mathcal{T}_s$ ($s < S$), a static observed-value policy $(\alpha,
\rho)$ has identical acceptance probability across all stages $i, j \in \mathcal{T}_s$ under
`twoPointUniformMeasure q` ($q \in [0, 1]$). -/
theorem measureReal_tieBreakAcceptEvent_twoPointDecayedReward_eq_of_mem_phaseInterval
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (γ : ℕ → ℝ) {n_s : ℕ → ℕ} {S s n i j : ℕ}
    (y α ρ : ℝ) (hs : s < S) (hi : i ∈ phaseInterval n_s s) (hj : j ∈ phaseInterval n_s s) :
    (twoPointUniformMeasure q).real
      (tieBreakAcceptEvent (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent)
        twoPointCanonicalUnif (fun _ ↦ α) (fun _ ↦ ρ) i) =
    (twoPointUniformMeasure q).real
      (tieBreakAcceptEvent (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent)
        twoPointCanonicalUnif (fun _ ↦ α) (fun _ ↦ ρ) j) :=
  measureReal_tieBreakAcceptEvent_twoPointDecayedReward_eq_of_stageDecay_eq hq0 hq1 y
    ((stageDecay_of_mem_phaseInterval hi hs).trans (stageDecay_of_mem_phaseInterval hj hs).symm)
    rfl rfl

/-- Closed-form per-stage acceptance probability of the base-reward tie-breaking event
`tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y) twoPointCanonicalUnif`
under `twoPointUniformMeasure q` ($q \in [0, 1]$, $y < n$, $\theta \in [0, 1]$) across all five
regimes of $\alpha_1$ relative to $y < n$. -/
theorem measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ} {y : ℝ} (hyn : y < (n : ℝ))
    (α₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    (twoPointUniformMeasure q).real
      (tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y)
        twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ) i) =
      if (n : ℝ) < α₁ then 0
      else if α₁ = (n : ℝ) then q * θ
      else if y < α₁ then q
      else if α₁ = y then q + (1 - q) * θ
      else 1 := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_unit
  rw [tieBreakAcceptEvent_twoPointBaseReward_eq_preimage,
    measureReal_preimage_twoPointUniformMeasure hq0 hq1 i
      (measurableSet_stageTieBreakSet 1 n y α₁ θ)]
  have htrue :
      {u : ℝ | (true, u) ∈ stageTieBreakSet 1 n y α₁ θ} =
        if (n : ℝ) < α₁ then ∅
        else if α₁ = (n : ℝ) then {u : ℝ | unitTieBreakProj u ≤ θ}
        else univ := by
    ext u
    simp only [stageTieBreakSet, one_mul, ↓reduceIte, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · simp [not_lt_of_gt h1, ne_of_lt h1]
    · subst h2; simp
    · have hlt : α₁ < (n : ℝ) := lt_of_le_of_ne (not_lt.mp h1) h2
      simp [hlt]
  have hfalse :
      {u : ℝ | (false, u) ∈ stageTieBreakSet 1 n y α₁ θ} =
        if y < α₁ then ∅
        else if α₁ = y then {u : ℝ | unitTieBreakProj u ≤ θ}
        else univ := by
    ext u
    simp only [stageTieBreakSet, Bool.false_eq_true, ↓reduceIte, one_mul, Set.mem_union,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · simp [not_lt_of_gt h1, ne_of_lt h1]
    · subst h2; simp
    · have hlt : α₁ < y := lt_of_le_of_ne (not_lt.mp h1) h2
      simp [hlt]
  rw [htrue, hfalse]
  by_cases hn_lt : (n : ℝ) < α₁
  · have hy_lt' : y < α₁ := lt_trans hyn hn_lt
    simp [hn_lt, hy_lt']
  · by_cases hn_eq : α₁ = (n : ℝ)
    · subst hn_eq
      simp [hyn, measureReal_unitTieBreakProj_le hθ]
    · by_cases hy_lt : y < α₁
      · simp [hn_lt, hn_eq, hy_lt, probReal_univ]
      · by_cases hy_eq : α₁ = y
        · subst hy_eq
          simp [ne_of_lt hyn, not_lt_of_gt hyn,
            measureReal_unitTieBreakProj_le hθ, probReal_univ]
        · simp [hn_lt, hn_eq, hy_lt, hy_eq, probReal_univ]

/-- For every horizon $n \ge 2$, baseline value $y < n$, base threshold $\alpha_1 \in \mathbb{R}$,
and tie-breaking parameter $\theta \in [0, 1]$, the randomized tie-breaking acceptance events
`A_Y := tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y) ...` form an
`IsTwoPointThresholdProcess` on the single canonical space
`twoPointUniformMeasure (1 / (n : ℝ) ^ 2)`. -/
theorem isTwoPointThresholdProcess_tieBreak_canonical {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hyn : y < (n : ℝ)) (α₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let A_Y := tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y)
      twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ)
    IsTwoPointThresholdProcess (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)) n
      ((twoPointUniformMeasure (1 / (n : ℝ) ^ 2)).real (A_Y 0))
      twoPointCanonicalRareEvent A_Y := by
  intro A_Y
  set q := 1 / (n : ℝ) ^ 2
  have hq0 : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    dsimp [q]
    rw [div_lt_one (by linarith)]
    linarith
  have hq1 : q ≤ 1 := le_of_lt hq_lt1
  have hp_eval : ∀ i, (twoPointUniformMeasure q).real (A_Y i) =
      if (n : ℝ) < α₁ then 0
      else if α₁ = (n : ℝ) then q * θ
      else if y < α₁ then q
      else if α₁ = y then q + (1 - q) * θ
      else 1 :=
    measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical hq0 hq1 hyn α₁ hθ
  refine
    { measurableSet_rare := measurableSet_twoPointCanonicalRareEvent
      measurableSet_accept :=
        measurableSet_tieBreakAcceptEvent_twoPointBaseReward_canonical n y _ _
      indep_stage :=
        iIndep_rare_tieBreakAcceptEvent_twoPointBaseReward_canonical hq0 hq1 n y _ _
      measureReal_rare := measureReal_twoPointCanonicalRareEvent_inv_sq n
      measureReal_accept := fun i ↦ (hp_eval i).trans (hp_eval 0).symm
      accept_subset_rare := ?_
      rare_subset_accept := ?_ }
  · intro hp_le i ω hω
    by_contra hnotE
    have hYi : twoPointBaseReward twoPointCanonicalRareEvent n y i ω = y :=
      twoPointBaseReward_of_notMem hnotE
    have hy_ge : α₁ ≤ y := by
      rcases hω with hlt | ⟨heq, _⟩
      · exact le_of_lt (by simpa [hYi] using hlt)
      · exact le_of_eq (by simpa [hYi] using heq.symm)
    have hnot_n_lt : ¬ (n : ℝ) < α₁ := not_lt_of_ge (le_trans hy_ge (le_of_lt hyn))
    have hnot_n_eq : α₁ ≠ (n : ℝ) := ne_of_lt (lt_of_le_of_lt hy_ge hyn)
    have hnot_y_lt : ¬ y < α₁ := not_lt_of_ge hy_ge
    rw [hp_eval 0] at hp_le
    simp only [hnot_n_lt, hnot_n_eq, hnot_y_lt, ↓reduceIte] at hp_le
    rcases lt_or_eq_of_le hy_ge with hα_lt_y | rfl
    · simp only [ne_of_lt hα_lt_y, ↓reduceIte] at hp_le
      linarith
    · simp only [↓reduceIte] at hp_le
      have hθ_le0 : θ ≤ 0 := by
        have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
        nlinarith
      rcases hω with hlt | ⟨_, hU⟩
      · simp [hYi] at hlt
      · exact not_lt_of_ge (le_trans hU hθ_le0) (twoPointCanonicalUnif_pos i ω)
  · intro hp_gt i ω hωE
    have hYi : twoPointBaseReward twoPointCanonicalRareEvent n y i ω = (n : ℝ) :=
      twoPointBaseReward_of_mem hωE
    have hα_lt_n : α₁ < (n : ℝ) := by
      by_contra hge
      have hn_le : (n : ℝ) ≤ α₁ := not_lt.mp hge
      rw [hp_eval 0] at hp_gt
      rcases lt_or_eq_of_le hn_le with hn_lt | rfl
      · simp only [hn_lt, ↓reduceIte] at hp_gt
        linarith
      · simp only [lt_irrefl, ↓reduceIte] at hp_gt
        have hqθ : q * θ ≤ q := mul_le_of_le_one_right hq0 hθ.2
        linarith
    dsimp only [A_Y]
    rw [tieBreakAcceptEvent_def]
    left
    rw [Set.mem_ofPred_eq, hYi]
    exact hα_lt_n

/-- Existential form on the canonical single probability space: for every $n \ge 2$, $y < n$,
base threshold $\alpha_1 \in \mathbb{R}$, and tie-breaking parameter $\theta \in [0, 1]$, there
exists $p \in [0, 1]$ such that the induced tie-breaking acceptance events satisfy
`IsTwoPointThresholdProcess` on `twoPointUniformMeasure (1 / (n : ℝ) ^ 2)`. -/
theorem exists_isTwoPointThresholdProcess_tieBreak_canonical {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hyn : y < (n : ℝ)) (α₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ Icc (0 : ℝ) 1,
      IsTwoPointThresholdProcess (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)) n p
        twoPointCanonicalRareEvent
        (tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y)
          twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ)) := by
  have : IsProbabilityMeasure (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)) :=
    isProbabilityMeasure_twoPointUniformMeasure_inv_sq n
  exact ⟨_, ⟨measureReal_nonneg, measureReal_le_one⟩,
    isTwoPointThresholdProcess_tieBreak_canonical hn hyn α₁ hθ⟩

end Papers.arxiv_2606_30118
