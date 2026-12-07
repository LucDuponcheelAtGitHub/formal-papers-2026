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

public import Papers.arxiv_2606_30118.TwoPointBase
public import Papers.arxiv_2606_30118.TwoPointUniform
import Mathlib.Probability.Independence.InfinitePi

/-!
# Measure-Theoretic Bridges for the Two-Point Threshold Process

This module connects `IsTwoPointThresholdProcess` and `twoPointUniformMeasure` to the closed-form
functionals `twoPointProphetMax`, `dpTwoPointProphet`, `twoPointThresholdExpectedReward`, and
`twoPointCRBound` under standard Lean axioms (`proof_upper.tex`, Appendix A.2;
`proof_upper_final.tex`, Appendix A.6; `comparision_value_quantile.tex`, Appendix A.1).

## Main declarations

- `IsTwoPointThresholdProcess.{isProbabilityMeasure,iIndepSet_rare,iIndepSet_accept,
  measureReal_biInter}`, `exists_isTwoPointThresholdProcess`,
  `iIndep_measureReal_biInter_compl_inter`, `iIndep_measureReal_biInter_compl`, `noRareBeforePhase`.
- `prophetMax_twoPointDecayedReward_eq_sum_indicator`,
  `expectedProphetMax_twoPointDecayedReward_eq`,
  `expectedProphetMax_twoPointDecayedReward_canonical`, `expectedProphetMax_eq_dpTwoPointProphet`.
- `expectedStoppedReward_twoPointDecayedReward_eq`,
  `expectedStoppedReward_firstAcceptTime_eq_zero_of_measureReal_eq_zero`,
  `competitiveRatio_twoPointDecayedReward_eq_zero_of_accept_zero`,
  `competitiveRatio_twoPointDecayedReward_nonneg`,
  `competitiveRatio_twoPointDecayedReward_le_twoPointCRBound`.

## Source correspondence

- `proof_upper.tex` (Appendix A.2) & `proof_upper_final.tex` (Appendix A.6):
  `exists_isTwoPointThresholdProcess`, `expectedProphetMax_twoPointDecayedReward_eq`,
  `expectedStoppedReward_twoPointDecayedReward_eq`,
  `competitiveRatio_twoPointDecayedReward_le_twoPointCRBound`.
- `comparision_value_quantile.tex` (Eq. (115)) & `proof_DP.tex` (Appendix B.4, Eq. (85)):
  `iIndep_measureReal_biInter_compl_inter`, `iIndep_measureReal_biInter_compl`,
  `expectedProphetMax_eq_dpTwoPointProphet`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2606_30118

/-! ### Threshold-process probability-space API and existence -/

/-- Every `IsTwoPointThresholdProcess` is defined on a probability measure. -/
theorem IsTwoPointThresholdProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A) :
    IsProbabilityMeasure μ :=
  h.indep_stage.isProbabilityMeasure

/-- The rare-draw events $E_i$ of an `IsTwoPointThresholdProcess` are mutually independent. -/
theorem IsTwoPointThresholdProcess.iIndepSet_rare {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A) :
    ProbabilityTheory.iIndepSet E μ := by
  rw [ProbabilityTheory.iIndepSet_iff_iIndep]
  exact ProbabilityTheory.iIndep_of_iIndep_of_le h.indep_stage fun i ↦
    MeasurableSpace.generateFrom_mono (by simp)

/-- The threshold acceptance events $A_i$ of an `IsTwoPointThresholdProcess` are mutually
independent. -/
theorem IsTwoPointThresholdProcess.iIndepSet_accept {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A) :
    ProbabilityTheory.iIndepSet A μ := by
  rw [ProbabilityTheory.iIndepSet_iff_iIndep]
  exact ProbabilityTheory.iIndep_of_iIndep_of_le h.indep_stage fun i ↦
    MeasurableSpace.generateFrom_mono (by simp)

/-- Stagewise product formula for the real measure of any finite intersection of stage events
$F_i \in \sigma(E_i, A_i)$. -/
theorem IsTwoPointThresholdProcess.measureReal_biInter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A) (I : Finset ℕ) (F : ℕ → Set Ω)
    (hF : ∀ i ∈ I, MeasurableSet[MeasurableSpace.generateFrom {E i, A i}] (F i)) :
    μ.real (⋂ i ∈ I, F i) = ∏ i ∈ I, μ.real (F i) := by
  simp only [measureReal_def, h.indep_stage.meas_biInter hF, ENNReal.toReal_prod]

private noncomputable def twoPointStageMeasure (n : ℕ) (p : ℝ) : Measure (Fin 3) :=
  let q := 1 / (n : ℝ) ^ 2
  ENNReal.ofReal (min p q) • Measure.dirac 0 +
    ENNReal.ofReal (max p q - min p q) • Measure.dirac 1 +
    ENNReal.ofReal (1 - max p q) • Measure.dirac 2

private theorem isProbabilityMeasure_twoPointStageMeasure {n : ℕ} (_hn : 1 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointStageMeasure n p) := by
  constructor
  have hq0 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have hq1 : 1 / (n : ℝ) ^ 2 ≤ 1 := inv_sq_le_one n
  have hmin0 : 0 ≤ min p (1 / (n : ℝ) ^ 2) := le_min hp0 hq0
  have hminmax : min p (1 / (n : ℝ) ^ 2) ≤ max p (1 / (n : ℝ) ^ 2) := min_le_max
  have hmax1 : max p (1 / (n : ℝ) ^ 2) ≤ 1 := max_le hp1 hq1
  simp only [twoPointStageMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hmin0 (sub_nonneg.mpr hminmax),
    ← ENNReal.ofReal_add (by linarith) (sub_nonneg.mpr hmax1)]
  ring_nf
  exact ENNReal.ofReal_one

/-- Concrete existence of a probability space $(\Omega, \mu)$ and events $E, A : \mathbb{N} \to
\mathrm{Set}\ \Omega$ realizing `IsTwoPointThresholdProcess μ n p E A` for any horizon $n \ge 1$
and acceptance probability $p \in [0, 1]$. -/
theorem exists_isTwoPointThresholdProcess {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (E A : ℕ → Set Ω), IsTwoPointThresholdProcess μ n p E A := by
  let ν : Measure (Fin 3) := twoPointStageMeasure n p
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPointStageMeasure hn hp0 hp1
  let μ : Measure (ℕ → Fin 3) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let sSmall : Set (Fin 3) := {0}
  let sLarge : Set (Fin 3) := {0, 1}
  let sE : Set (Fin 3) := if p ≤ 1 / (n : ℝ) ^ 2 then sLarge else sSmall
  let sA : Set (Fin 3) := if p ≤ 1 / (n : ℝ) ^ 2 then sSmall else sLarge
  let E : ℕ → Set (ℕ → Fin 3) := fun i ↦ (fun ω : ℕ → Fin 3 ↦ ω i) ⁻¹' sE
  let A : ℕ → Set (ℕ → Fin 3) := fun i ↦ (fun ω : ℕ → Fin 3 ↦ ω i) ⁻¹' sA
  have hq0 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have hmin0 : 0 ≤ min p (1 / (n : ℝ) ^ 2) := le_min hp0 hq0
  have hminmax : min p (1 / (n : ℝ) ^ 2) ≤ max p (1 / (n : ℝ) ^ 2) := min_le_max
  have hν_small : ν.real sSmall = min p (1 / (n : ℝ) ^ 2) := by
    have h0 : (0 : Fin 3) ∈ sSmall := by simp [sSmall]
    have h1 : (1 : Fin 3) ∉ sSmall := by decide
    have h2 : (2 : Fin 3) ∉ sSmall := by decide
    rw [measureReal_def]
    simp only [ν, twoPointStageMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ .of_discrete, Set.indicator_of_mem h0, Set.indicator_of_notMem h1,
      Set.indicator_of_notMem h2, Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    exact ENNReal.toReal_ofReal hmin0
  have hν_large : ν.real sLarge = max p (1 / (n : ℝ) ^ 2) := by
    have h0 : (0 : Fin 3) ∈ sLarge := by simp [sLarge]
    have h1 : (1 : Fin 3) ∈ sLarge := by simp [sLarge]
    have h2 : (2 : Fin 3) ∉ sLarge := by decide
    rw [measureReal_def]
    simp only [ν, twoPointStageMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ .of_discrete, Set.indicator_of_mem h0, Set.indicator_of_mem h1,
      Set.indicator_of_notMem h2, Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [← ENNReal.ofReal_add hmin0 (sub_nonneg.mpr hminmax), add_sub_cancel,
      ENNReal.toReal_ofReal (le_max_of_le_left hp0)]
  have hpre_pi : ∀ (i : ℕ) (S : Set (Fin 3)),
      μ.real ((fun ω : ℕ → Fin 3 ↦ ω i) ⁻¹' S) = ν.real S := by
    intro i S
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply i) .of_discrete, Measure.infinitePi_map_eval]
  have hindep_coord : ProbabilityTheory.iIndepFun (fun i (ω : ℕ → Fin 3) ↦ ω i) μ := by
    simpa [Function.comp_def] using
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν)
        (X := fun _ (x : Fin 3) ↦ x) (fun _ ↦ measurable_id)
  refine ⟨ℕ → Fin 3, inferInstance, μ, inferInstance, E, A, ?_⟩
  refine
    { measurableSet_rare := fun i ↦ measurable_pi_apply i .of_discrete
      measurableSet_accept := fun i ↦ measurable_pi_apply i .of_discrete
      indep_stage := ?_
      measureReal_rare := ?_
      measureReal_accept := ?_
      accept_subset_rare := ?_
      rare_subset_accept := ?_ }
  · refine ProbabilityTheory.iIndep_of_iIndep_of_le hindep_coord.iIndep fun i ↦ ?_
    rw [MeasurableSpace.generateFrom_le_iff]
    rintro B (rfl | rfl)
    · exact ⟨sE, .of_discrete, rfl⟩
    · exact ⟨sA, .of_discrete, rfl⟩
  · intro i
    dsimp [E, sE]
    rw [hpre_pi]
    split_ifs with hle
    · rw [hν_large, max_eq_right hle]
    · rw [hν_small, min_eq_right (le_of_not_ge hle)]
  · intro i
    dsimp [A, sA]
    rw [hpre_pi]
    split_ifs with hle
    · rw [hν_small, min_eq_left hle]
    · rw [hν_large, max_eq_left (le_of_not_ge hle)]
  · intro hle i ω hω
    dsimp [A, E, sA, sE] at hω ⊢
    simp only [hle, ↓reduceIte] at hω ⊢
    exact Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hω))
  · intro hgt i ω hω
    have hnot : ¬ p ≤ 1 / (n : ℝ) ^ 2 := not_le_of_gt hgt
    dsimp [A, E, sA, sE] at hω ⊢
    simp only [hnot, ↓reduceIte] at hω ⊢
    exact Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hω))

/-! ### Stagewise independence product formula -/

/-- If `m : ℕ → MeasurableSpace Ω` is an independent family of $\sigma$-algebras under a
probability measure $\mu$, $A_j$ is `m j`-measurable for $j < k$, and $B$ is `m i`-measurable with
$k \le i$, then $\mu\bigl((\bigcap_{j < k} A_j^c) \cap B\bigr) =
\bigl(\prod_{j < k} (1 - \mu(A_j))\bigr) \mu(B)$. -/
theorem iIndep_measureReal_biInter_compl_inter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    (hIndep : ProbabilityTheory.iIndep m μ) {A : ℕ → Set Ω} {k i : ℕ} (hki : k ≤ i)
    {B : Set Ω} (hA_m : ∀ j < k, MeasurableSet[m j] (A j))
    (hA_meas : ∀ j < k, MeasurableSet (A j)) (hB_m : MeasurableSet[m i] B) :
    μ.real ((⋂ j ∈ Finset.range k, (A j)ᶜ) ∩ B) =
      (∏ j ∈ Finset.range k, (1 - μ.real (A j))) * μ.real B := by
  classical
  let f : ℕ → Set Ω := fun j ↦ if j = i then B else (A j)ᶜ
  have hi_notMem : i ∉ Finset.range k := by
    rw [Finset.mem_range]
    omega
  have hf_m : ∀ j ∈ insert i (Finset.range k), MeasurableSet[m j] (f j) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj_rng
    · simp [f, hB_m]
    · have hj_lt : j < k := Finset.mem_range.mp hj_rng
      have hj_ne : j ≠ i := by omega
      simp [f, hj_ne, (hA_m j hj_lt).compl]
  have hinter_eq :
      (⋂ j ∈ insert i (Finset.range k), f j) = (⋂ j ∈ Finset.range k, (A j)ᶜ) ∩ B := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_range, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, by simpa [f] using h i (Or.inl rfl)⟩
      have hj_ne : j ≠ i := by omega
      simpa [f, hj_ne] using h j (Or.inr hj)
    · rintro ⟨hA, hB⟩ j (rfl | hj)
      · simpa [f] using hB
      · have hj_ne : j ≠ i := by omega
        simpa [f, hj_ne] using hA j hj
  have hmeas_prod := hIndep.meas_biInter hf_m
  rw [hinter_eq, Finset.prod_insert hi_notMem] at hmeas_prod
  have hprod_eq :
      ∏ j ∈ Finset.range k, μ (f j) = ∏ j ∈ Finset.range k, μ ((A j)ᶜ) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hj_ne : j ≠ i := by omega
    simp [f, hj_ne]
  have hfi : f i = B := by simp [f]
  rw [hprod_eq, hfi, mul_comm] at hmeas_prod
  rw [measureReal_def, hmeas_prod, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [← measureReal_def, probReal_compl_eq_one_sub (hA_meas j (Finset.mem_range.mp hj))]

/-- Product formula for the survival probability $\mu(\bigcap_{j < k} A_j^c)$ under an independent
family of $\sigma$-algebras. -/
theorem iIndep_measureReal_biInter_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    (hIndep : ProbabilityTheory.iIndep m μ) {A : ℕ → Set Ω} (k : ℕ)
    (hA_m : ∀ j < k, MeasurableSet[m j] (A j)) (hA_meas : ∀ j < k, MeasurableSet (A j)) :
    μ.real (⋂ j ∈ Finset.range k, (A j)ᶜ) = ∏ j ∈ Finset.range k, (1 - μ.real (A j)) := by
  have h := iIndep_measureReal_biInter_compl_inter μ hIndep le_rfl hA_m hA_meas
    (@MeasurableSet.univ Ω (m k))
  rwa [Set.inter_univ, probReal_univ, mul_one] at h

/-! ### Exact prophet benchmark and stopped reward of the two-point process -/

private theorem lt_cumPhaseLen_iff_exists_mem_phaseInterval (n_s : ℕ → ℕ) (S i : ℕ) :
    i < cumPhaseLen n_s S ↔ ∃ s < S, i ∈ phaseInterval n_s s := by
  rw [← Finset.mem_range, ← biUnion_phaseInterval, Finset.mem_biUnion]
  simp only [Finset.mem_range]

private theorem prophetMax_le_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) {c : ℝ}
    (hc : 0 ≤ c) :
    prophetMax X N ω ≤ c ↔ ∀ i < N, X i ω ≤ c := by
  induction N with
  | zero => simp [hc]
  | succ N ih =>
    rw [prophetMax_succ, max_le_iff, ih]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h1 i) (fun h ↦ h ▸ h2),
      fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h N (Nat.lt_succ_self N)⟩⟩

private theorem prophetMax_eq_of_le_of_exists {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ i < N, X i ω ≤ c) (hex : ∃ i < N, X i ω = c) :
    prophetMax X N ω = c := by
  refine le_antisymm ((prophetMax_le_iff X N ω hc).mpr hle) ?_
  rcases hex with ⟨i, hi, hXi⟩
  exact hXi ▸ le_prophetMax X hi ω

/-- Event $\bigcap_{i < N_s} E_i^c$ that no rare draw occurs prior to phase $s$. -/
def noRareBeforePhase {Ω : Type*} (n_s : ℕ → ℕ) (E : ℕ → Set Ω) (s : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.range (cumPhaseLen n_s s), (E i)ᶜ

theorem noRareBeforePhase_def {Ω : Type*} (n_s : ℕ → ℕ) (E : ℕ → Set Ω) (s : ℕ) :
    noRareBeforePhase n_s E s = ⋂ i ∈ Finset.range (cumPhaseLen n_s s), (E i)ᶜ := by
  rfl

@[simp]
theorem mem_noRareBeforePhase {Ω : Type*} {n_s : ℕ → ℕ} {E : ℕ → Set Ω} {s : ℕ} {ω : Ω} :
    ω ∈ noRareBeforePhase n_s E s ↔ ∀ i < cumPhaseLen n_s s, ω ∉ E i := by
  simp [noRareBeforePhase_def]

@[simp]
theorem noRareBeforePhase_zero {Ω : Type*} (n_s : ℕ → ℕ) (E : ℕ → Set Ω) :
    noRareBeforePhase n_s E 0 = univ := by
  simp [noRareBeforePhase_def]

private theorem noRareBeforePhase_antitone {Ω : Type*} (n_s : ℕ → ℕ) (E : ℕ → Set Ω) :
    Antitone (noRareBeforePhase n_s E) := fun _ _ hst _ hω ↦
  mem_noRareBeforePhase.mpr fun i hi ↦
    mem_noRareBeforePhase.mp hω i (lt_of_lt_of_le hi (cumPhaseLen_mono n_s hst))

private theorem prophetMax_twoPointDecayedReward_of_mem_noRareBeforePhase_top {Ω : Type*}
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S n : ℕ} {y : ℝ} {E : ℕ → Set Ω} {ω : Ω}
    (hS : 0 < S) (hn0 : 0 < n_s 0) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hy0 : 0 ≤ y)
    (hω : ω ∈ noRareBeforePhase n_s E S) :
    prophetMax (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S) ω = y := by
  rw [mem_noRareBeforePhase] at hω
  have h0_mem : 0 ∈ phaseInterval n_s 0 := by
    rw [mem_phaseInterval, cumPhaseLen_zero, cumPhaseLen_succ, cumPhaseLen_zero, zero_add]
    exact ⟨le_rfl, hn0⟩
  have h0_lt : 0 < cumPhaseLen n_s S :=
    (lt_cumPhaseLen_iff_exists_mem_phaseInterval n_s S 0).mpr ⟨0, hS, h0_mem⟩
  refine prophetMax_eq_of_le_of_exists _ _ ω hy0 (fun i hi ↦ ?_) ⟨0, h0_lt, ?_⟩
  · rcases (lt_cumPhaseLen_iff_exists_mem_phaseInterval n_s S i).mp hi with ⟨t, ht, hit⟩
    rw [twoPointDecayedReward_of_mem_phaseInterval γ y E ω hit ht,
      twoPointBaseReward_of_notMem (hω i hi)]
    exact mul_le_of_le_one_left hy0 (cumDecay_le_one hγ0 hγ1 t)
  · rw [twoPointDecayedReward_of_mem_phaseInterval γ y E ω h0_mem hS,
      twoPointBaseReward_of_notMem (hω 0 h0_lt), cumDecay_zero, one_mul]

private theorem prophetMax_twoPointDecayedReward_of_mem_diff_noRareBeforePhase {Ω : Type*}
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S s n : ℕ} {y : ℝ} {E : ℕ → Set Ω} {ω : Ω}
    (hs : s < S) (hn0 : 0 < n_s 0) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ (n : ℝ))
    (hω : ω ∈ noRareBeforePhase n_s E s \ noRareBeforePhase n_s E (s + 1)) :
    prophetMax (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S) ω =
      max y (cumDecay γ s * (n : ℝ)) := by
  rcases hω with ⟨hω_in, hω_out⟩
  rw [mem_noRareBeforePhase] at hω_in hω_out
  push Not at hω_out
  rcases hω_out with ⟨i_s, hi_s_lt, hi_s_E⟩
  have hi_s_ge : cumPhaseLen n_s s ≤ i_s := by
    by_contra hlt
    exact hω_in i_s (lt_of_not_ge hlt) hi_s_E
  have hi_s_mem : i_s ∈ phaseInterval n_s s := mem_phaseInterval.mpr ⟨hi_s_ge, hi_s_lt⟩
  have hi_s_lt_S : i_s < cumPhaseLen n_s S :=
    (lt_cumPhaseLen_iff_exists_mem_phaseInterval n_s S i_s).mpr ⟨s, hs, hi_s_mem⟩
  have hXi_s : twoPointDecayedReward γ n_s S n y E i_s ω = cumDecay γ s * (n : ℝ) := by
    rw [twoPointDecayedReward_of_mem_phaseInterval γ y E ω hi_s_mem hs,
      twoPointBaseReward_of_mem hi_s_E]
  refine prophetMax_eq_of_le_of_exists _ _ ω (le_max_of_le_left hy0) (fun i hi ↦ ?_) ?_
  · rcases (lt_cumPhaseLen_iff_exists_mem_phaseInterval n_s S i).mp hi with ⟨t, ht, hit⟩
    rw [twoPointDecayedReward_of_mem_phaseInterval γ y E ω hit ht]
    by_cases hiE : ω ∈ E i
    · rw [twoPointBaseReward_of_mem hiE]
      have hNs_le : cumPhaseLen n_s s ≤ i := by
        by_contra hlt
        exact hω_in i (lt_of_not_ge hlt) hiE
      have hst : s ≤ t := by
        by_contra hgt
        have hle := cumPhaseLen_mono n_s (show t + 1 ≤ s by omega)
        have hit' := (mem_phaseInterval.mp hit).2
        omega
      exact le_max_of_le_right
        (mul_le_mul_of_nonneg_right (cumDecay_antitone hγ0 hγ1 hst) (Nat.cast_nonneg n))
    · rw [twoPointBaseReward_of_notMem hiE]
      exact le_max_of_le_left (mul_le_of_le_one_left hy0 (cumDecay_le_one hγ0 hγ1 t))
  · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact ⟨i_s, hi_s_lt_S, by rw [hXi_s, cumDecay_zero, one_mul, max_eq_right hy1]⟩
    · rcases max_choice y (cumDecay γ s * (n : ℝ)) with hmax | hmax
      · have h0_mem : 0 ∈ phaseInterval n_s 0 := by
          rw [mem_phaseInterval, cumPhaseLen_zero, cumPhaseLen_succ, cumPhaseLen_zero, zero_add]
          exact ⟨le_rfl, hn0⟩
        have h0_lt_s : 0 < cumPhaseLen n_s s :=
          lt_of_lt_of_le (by simp [hn0]) (cumPhaseLen_mono n_s hs_pos)
        have h0_lt_S : 0 < cumPhaseLen n_s S :=
          lt_of_lt_of_le h0_lt_s (cumPhaseLen_mono n_s (le_of_lt hs))
        refine ⟨0, h0_lt_S, ?_⟩
        rw [hmax, twoPointDecayedReward_of_mem_phaseInterval γ y E ω h0_mem (lt_trans hs_pos hs),
          twoPointBaseReward_of_notMem (hω_in 0 h0_lt_s), cumDecay_zero, one_mul]
      · exact ⟨i_s, hi_s_lt_S, hXi_s.trans hmax.symm⟩

private theorem sum_indicator_diff_add_indicator_top {Ω : Type*} (G : ℕ → Set Ω)
    (hG0 : G 0 = univ) (hanti : Antitone G) (f : Ω → ℝ) (S : ℕ) (ω : Ω) :
    (∑ s ∈ Finset.range S, (G s \ G (s + 1)).indicator f ω) + (G S).indicator f ω = f ω := by
  induction S with
  | zero => simp [hG0]
  | succ S ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hsplit :
        (G S \ G (S + 1)).indicator f ω + (G (S + 1)).indicator f ω = (G S).indicator f ω := by
      by_cases h1 : ω ∈ G (S + 1)
      · simp [Set.indicator, h1, hanti (Nat.le_succ S) h1]
      · by_cases h0 : ω ∈ G S <;> simp [Set.indicator, h1, h0]
    rw [hsplit, ih]

/-- Pointwise decomposition of `prophetMax (twoPointDecayedReward γ n_s S n y E)` along the
first-rare-draw phase partition. -/
theorem prophetMax_twoPointDecayedReward_eq_sum_indicator {Ω : Type*}
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S n : ℕ} {y : ℝ} {E : ℕ → Set Ω}
    (hS : 0 < S) (hn0 : 0 < n_s 0) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ (n : ℝ)) (ω : Ω) :
    prophetMax (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S) ω =
      (∑ s ∈ Finset.range S,
        (noRareBeforePhase n_s E s \ noRareBeforePhase n_s E (s + 1)).indicator
          (fun _ ↦ max y (cumDecay γ s * (n : ℝ))) ω) +
      (noRareBeforePhase n_s E S).indicator (fun _ ↦ y) ω := by
  have htel := sum_indicator_diff_add_indicator_top (noRareBeforePhase n_s E)
    (noRareBeforePhase_zero n_s E) (noRareBeforePhase_antitone n_s E)
    (prophetMax (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S)) S ω
  rw [← htel]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsS : s < S := Finset.mem_range.mp hs
    by_cases hω : ω ∈ noRareBeforePhase n_s E s \ noRareBeforePhase n_s E (s + 1)
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        prophetMax_twoPointDecayedReward_of_mem_diff_noRareBeforePhase hsS hn0 hγ0 hγ1 hy0 hy1 hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  · by_cases hω : ω ∈ noRareBeforePhase n_s E S
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        prophetMax_twoPointDecayedReward_of_mem_noRareBeforePhase_top hS hn0 hγ0 hγ1 hy0 hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]

private theorem expectedProphetMax_twoPointDecayedReward_eq_of_iIndepSet
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S n : ℕ} {y : ℝ} {E : ℕ → Set Ω}
    (hIndep : ProbabilityTheory.iIndepSet E μ)
    (hE_meas : ∀ i < cumPhaseLen n_s S, MeasurableSet (E i))
    (hE_prob : ∀ i < cumPhaseLen n_s S, μ.real (E i) = 1 / (n : ℝ) ^ 2)
    (hS : 0 < S) (hn0 : 0 < n_s 0) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ (n : ℝ)) :
    expectedProphetMax μ (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S) =
      twoPointProphetMax γ n_s S n y := by
  have hmeas_G : ∀ s ≤ S, MeasurableSet (noRareBeforePhase n_s E s) := fun s hs ↦
    Finset.measurableSet_biInter _ fun i hi ↦
      (hE_meas i (lt_of_lt_of_le (Finset.mem_range.mp hi) (cumPhaseLen_mono n_s hs))).compl
  have hprob_G : ∀ s ≤ S,
      μ.real (noRareBeforePhase n_s E s) = (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s := by
    intro s hs
    have hIndep' : ProbabilityTheory.iIndep (fun i ↦ MeasurableSpace.generateFrom {E i}) μ :=
      (ProbabilityTheory.iIndepSet_iff_iIndep E μ).mp hIndep
    rw [noRareBeforePhase_def,
      iIndep_measureReal_biInter_compl μ hIndep' (cumPhaseLen n_s s)
        (fun j _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E j)))
        (fun j hj ↦ hE_meas j (lt_of_lt_of_le hj (cumPhaseLen_mono n_s hs)))]
    calc
      ∏ j ∈ Finset.range (cumPhaseLen n_s s), (1 - μ.real (E j))
        = ∏ _j ∈ Finset.range (cumPhaseLen n_s s), (1 - 1 / (n : ℝ) ^ 2) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [hE_prob j (lt_of_lt_of_le (Finset.mem_range.mp hj) (cumPhaseLen_mono n_s hs))]
      _ = (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s := by simp
  rw [expectedProphetMax_def]
  have hpt :
      prophetMax (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S) =
        fun ω ↦
          (∑ s ∈ Finset.range S,
            (noRareBeforePhase n_s E s \ noRareBeforePhase n_s E (s + 1)).indicator
              (fun _ ↦ max y (cumDecay γ s * (n : ℝ))) ω) +
          (noRareBeforePhase n_s E S).indicator (fun _ ↦ y) ω := by
    ext ω
    exact prophetMax_twoPointDecayedReward_eq_sum_indicator hS hn0 hγ0 hγ1 hy0 hy1 ω
  have hInt_term : ∀ s ∈ Finset.range S,
      Integrable ((noRareBeforePhase n_s E s \ noRareBeforePhase n_s E (s + 1)).indicator
        (fun _ ↦ max y (cumDecay γ s * (n : ℝ)))) μ := fun s hs ↦
    (integrable_const _).indicator
      ((hmeas_G s (le_of_lt (Finset.mem_range.mp hs))).diff
        (hmeas_G (s + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hs))))
  have hInt_sum := integrable_finsetSum (Finset.range S) hInt_term
  have hInt_top : Integrable ((noRareBeforePhase n_s E S).indicator (fun _ ↦ y)) μ :=
    (integrable_const _).indicator (hmeas_G S le_rfl)
  rw [hpt, integral_add hInt_sum hInt_top,
    integral_finsetSum (Finset.range S) hInt_term,
    integral_indicator_const _ (hmeas_G S le_rfl), smul_eq_mul,
    hprob_G S le_rfl, mul_comm _ y, twoPointProphetMax_def]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsS : s < S := Finset.mem_range.mp hs
  have hmeas_diff := (hmeas_G s (le_of_lt hsS)).diff (hmeas_G (s + 1) hsS)
  have hsub := noRareBeforePhase_antitone n_s E (Nat.le_succ s)
  rw [integral_indicator_const _ hmeas_diff, smul_eq_mul,
    measureReal_sdiff hsub (hmeas_G (s + 1) hsS),
    hprob_G s (le_of_lt hsS), hprob_G (s + 1) hsS, cumPhaseLen_succ, pow_add]
  ring

/-- On any probability space realizing `IsTwoPointThresholdProcess μ n p E A`, the
measure-theoretic expected offline maximum `expectedProphetMax` of `twoPointDecayedReward` equals
`twoPointProphetMax` (`proof_upper.tex`, Eq. (102); `proof_upper_final.tex`, Eq. (98)). -/
theorem expectedProphetMax_twoPointDecayedReward_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S n : ℕ} {y p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A)
    (hS : 0 < S) (hn0 : 0 < n_s 0) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ (n : ℝ)) :
    expectedProphetMax μ (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S) =
      twoPointProphetMax γ n_s S n y := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  exact expectedProphetMax_twoPointDecayedReward_eq_of_iIndepSet h.iIndepSet_rare
    (fun i _ ↦ h.measurableSet_rare i) (fun i _ ↦ h.measureReal_rare i)
    hS hn0 hγ0 hγ1 hy0 hy1

/-- On the canonical single probability space `twoPointUniformMeasure (1 / (n : ℝ) ^ 2)`, the
expected offline maximum of `twoPointDecayedReward` equals `twoPointProphetMax`. -/
theorem expectedProphetMax_twoPointDecayedReward_canonical
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S n : ℕ} {y : ℝ}
    (hS : 0 < S) (hn0 : 0 < n_s 0) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ (n : ℝ)) :
    expectedProphetMax (twoPointUniformMeasure (1 / (n : ℝ) ^ 2))
      (twoPointDecayedReward γ n_s S n y twoPointCanonicalRareEvent) (cumPhaseLen n_s S) =
      twoPointProphetMax γ n_s S n y := by
  have : IsProbabilityMeasure (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)) :=
    isProbabilityMeasure_twoPointUniformMeasure_inv_sq n
  exact expectedProphetMax_twoPointDecayedReward_eq_of_iIndepSet
    (iIndepSet_twoPointCanonicalRareEvent (by positivity) (inv_sq_le_one n))
    (fun i _ ↦ measurableSet_twoPointCanonicalRareEvent i)
    (fun i _ ↦ measureReal_twoPointCanonicalRareEvent_inv_sq n i)
    hS hn0 hγ0 hγ1 hy0 hy1

/-- Exact measure-theoretic evaluation of `expectedProphetMax` on the common-decay, equal-length
two-point i.i.d. reward process when $0 \le y \le g^{S-1} n$ (`proof_DP.tex`, Eq. (85);
`comparision_value_quantile.tex`, Eq. (115)). -/
theorem expectedProphetMax_eq_dpTwoPointProphet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S m : ℕ}
    (hS : 0 < S) (hm : 0 < m) {E : ℕ → Set Ω}
    (hIndep : ProbabilityTheory.iIndepSet E μ)
    (hE_meas : ∀ i < S * m, MeasurableSet (E i))
    (hE_prob : ∀ i < S * m, μ.real (E i) = 1 / ((S * m : ℕ) : ℝ) ^ 2)
    {y : ℝ} (hy0 : 0 ≤ y) (hyn : y ≤ g ^ (S - 1) * ((S * m : ℕ) : ℝ)) :
    expectedProphetMax μ
      (decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E (S * m) y)) (S * m) =
      dpTwoPointProphet g S m (S * m) y := by
  have hy_le_n : y ≤ ((S * m : ℕ) : ℝ) :=
    le_trans hyn (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hg0 hg1))
  have hmain := expectedProphetMax_twoPointDecayedReward_eq_of_iIndepSet
    (γ := fun _ ↦ g) (n_s := fun _ ↦ m) hIndep
    (fun i hi ↦ hE_meas i (by simpa [cumPhaseLen_const] using hi))
    (fun i hi ↦ hE_prob i (by simpa [cumPhaseLen_const] using hi))
    hS hm (fun _ ↦ hg0) (fun _ ↦ hg1) hy0 hy_le_n
  rw [cumPhaseLen_const, twoPointDecayedReward_def] at hmain
  exact hmain.trans (dpTwoPointProphet_eq_twoPointProphetMax hg0 hg1 S m (S * m) hyn).symm

private theorem sum_phaseInterval_geom_local (n_s : ℕ → ℕ) (s : ℕ) {p : ℝ} (hp : p ≠ 0) :
    ∑ i ∈ phaseInterval n_s s, (1 - p) ^ i =
      (1 - p) ^ (cumPhaseLen n_s s) * ((1 - (1 - p) ^ (n_s s)) / p) := by
  rw [phaseInterval_def, cumPhaseLen_succ, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hpow :
      ∑ j ∈ Finset.range (n_s s), (1 - p) ^ (cumPhaseLen n_s s + j) =
        (1 - p) ^ (cumPhaseLen n_s s) * ∑ j ∈ Finset.range (n_s s), (1 - p) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ pow_add (1 - p) (cumPhaseLen n_s s) j
  have hne1 : 1 - p ≠ 1 := fun h ↦ hp (by linarith)
  have hsub : (1 - p) - 1 = -p := by ring
  rw [hpow, geom_sum_eq hne1, hsub]
  ring

private theorem measureReal_inter_noAcceptBefore {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A) (i : ℕ) {C : Set Ω}
    (hC : MeasurableSet[MeasurableSpace.generateFrom {E i, A i}] C) :
    μ.real (C ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ) = μ.real C * (1 - p) ^ i := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let F : ℕ → Set Ω := fun j ↦ if j = i then C else (A j)ᶜ
  have hset : C ∩ (⋂ j ∈ Finset.range i, (A j)ᶜ) = ⋂ j ∈ Finset.range (i + 1), F j := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, F]
    constructor
    · rintro ⟨hωC, hωA⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · simp only [Nat.ne_of_lt hlt, ↓reduceIte]
        exact hωA j hlt
      · simp only [↓reduceIte, hωC]
    · intro hω
      refine ⟨?_, fun j hj ↦ ?_⟩
      · have hi := hω i (Nat.lt_succ_self i)
        simpa [F] using hi
      · have hj' := hω j (Nat.lt_succ_of_lt hj)
        simpa [F, Nat.ne_of_lt hj] using hj'
  have hF_meas : ∀ j ∈ Finset.range (i + 1),
      MeasurableSet[MeasurableSpace.generateFrom {E j, A j}] (F j) := by
    intro j _
    dsimp [F]
    split_ifs with heq
    · exact heq ▸ hC
    · exact (MeasurableSpace.measurableSet_generateFrom (by simp)).compl
  rw [hset, h.measureReal_biInter (Finset.range (i + 1)) F hF_meas, Finset.prod_range_succ]
  have hprod : ∏ j ∈ Finset.range i, μ.real (F j) = (1 - p) ^ i := by
    have hconst : ∀ j ∈ Finset.range i, μ.real (F j) = 1 - p := fun j hj ↦ by
      have hjne : j ≠ i := Nat.ne_of_lt (Finset.mem_range.mp hj)
      dsimp [F]
      simp only [hjne, ↓reduceIte]
      rw [measureReal_compl (h.measurableSet_accept j), probReal_univ, h.measureReal_accept j]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range]
  have hFi : μ.real (F i) = μ.real C := by simp [F]
  rw [hprod, hFi, mul_comm]

private theorem stage_reward_combination_eq_twoPointStageAcceptReward {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A) (hn : 0 < n) (γ : ℕ → ℝ) (s : ℕ) (y : ℝ)
    (i : ℕ) :
    (cumDecay γ s * (n : ℝ)) * μ.real (A i ∩ E i) +
      (cumDecay γ s * y) * μ.real (A i \ E i) =
      twoPointStageAcceptReward γ s n y p := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rw [twoPointStageAcceptReward_def]
  split_ifs with hle
  · have hsub : A i ⊆ E i := h.accept_subset_rare hle i
    rw [Set.inter_eq_self_of_subset_left hsub, Set.sdiff_eq_empty.mpr hsub,
      h.measureReal_accept i, measureReal_empty]
    ring
  · have hsub : E i ⊆ A i := h.rare_subset_accept (lt_of_not_ge hle) i
    rw [Set.inter_eq_self_of_subset_right hsub,
      measureReal_sdiff hsub (h.measurableSet_rare i),
      h.measureReal_rare i, h.measureReal_accept i]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp

/-- On any probability space realizing `IsTwoPointThresholdProcess μ n p E A` with $n > 0$ and
$p \in (0, 1]$, the measure-theoretic expected stopped reward `expectedStoppedReward` of
`firstAcceptTime A (cumPhaseLen n_s S)` on `twoPointDecayedReward` equals
`twoPointThresholdExpectedReward` (`proof_upper.tex`, Eq. (254); `proof_upper_final.tex`,
Eq. (145)). -/
theorem expectedStoppedReward_twoPointDecayedReward_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S n : ℕ} {y p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A) (hn : 0 < n) (hp0 : 0 < p) :
    expectedStoppedReward μ (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S)
      (firstAcceptTime A (cumPhaseLen n_s S)) =
      twoPointThresholdExpectedReward γ n_s S n y p := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let X := twoPointDecayedReward γ n_s S n y E
  let N := cumPhaseLen n_s S
  let τ := firstAcceptTime A N
  have hstage_eq : ∀ s < S, ∀ i ∈ phaseInterval n_s s,
      {ω : Ω | τ ω = i}.indicator (X i) =
        fun ω ↦
          ((A i ∩ E i) ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ).indicator
            (fun _ ↦ cumDecay γ s * (n : ℝ)) ω +
          ((A i \ E i) ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ).indicator
            (fun _ ↦ cumDecay γ s * y) ω := by
    intro s hs i hi
    have hiN : i < N := (lt_cumPhaseLen_iff_exists_mem_phaseInterval n_s S i).mpr ⟨s, hs, hi⟩
    ext ω
    have hτ : ω ∈ {ω' : Ω | τ ω' = i} ↔ ω ∈ A i ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ := by
      simp only [Set.mem_ofPred_eq, τ, firstAcceptTime_eq_iff A hiN ω, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
    by_cases hmem : ω ∈ A i ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ
    · have hτ_mem : ω ∈ {ω' : Ω | τ ω' = i} := hτ.mpr hmem
      rw [Set.indicator_of_mem hτ_mem]
      dsimp only [X]
      rw [twoPointDecayedReward_of_mem_phaseInterval γ y E ω hi hs]
      by_cases hE : ω ∈ E i
      · have h1 : ω ∈ (A i ∩ E i) ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ := ⟨⟨hmem.1, hE⟩, hmem.2⟩
        have h2 : ω ∉ (A i \ E i) ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ := fun h ↦ h.1.2 hE
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          twoPointBaseReward_of_mem hE, add_zero]
      · have h1 : ω ∉ (A i ∩ E i) ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ := fun h ↦ hE h.1.2
        have h2 : ω ∈ (A i \ E i) ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ := ⟨⟨hmem.1, hE⟩, hmem.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          twoPointBaseReward_of_notMem hE, zero_add]
    · have hτ_not : ω ∉ {ω' : Ω | τ ω' = i} := fun h ↦ hmem (hτ.mp h)
      have h1 : ω ∉ (A i ∩ E i) ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ := fun h ↦ hmem ⟨h.1.1, h.2⟩
      have h2 : ω ∉ (A i \ E i) ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ := fun h ↦ hmem ⟨h.1.1, h.2⟩
      rw [Set.indicator_of_notMem hτ_not, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, add_zero]
  have hmeas_R : ∀ i, MeasurableSet (⋂ j ∈ Finset.range i, (A j)ᶜ) :=
    fun i ↦ Finset.measurableSet_biInter _ fun j _ ↦ (h.measurableSet_accept j).compl
  have hInt_stage : ∀ i < N, Integrable ({ω : Ω | τ ω = i}.indicator (X i)) μ := by
    intro i hi
    rcases (lt_cumPhaseLen_iff_exists_mem_phaseInterval n_s S i).mp hi with ⟨s, hs, his⟩
    rw [hstage_eq s hs i his]
    exact ((integrable_const _).indicator
        (((h.measurableSet_accept i).inter (h.measurableSet_rare i)).inter (hmeas_R i))).add
      ((integrable_const _).indicator
        (((h.measurableSet_accept i).diff (h.measurableSet_rare i)).inter (hmeas_R i)))
  have hstage_int : ∀ s < S, ∀ i ∈ phaseInterval n_s s,
      (∫ ω, ({ω' : Ω | τ ω' = i}.indicator (X i)) ω ∂μ) =
        twoPointStageAcceptReward γ s n y p * (1 - p) ^ i := by
    intro s hs i hi
    have hmeas1 := ((h.measurableSet_accept i).inter (h.measurableSet_rare i)).inter (hmeas_R i)
    have hmeas2 := ((h.measurableSet_accept i).diff (h.measurableSet_rare i)).inter (hmeas_R i)
    have hgen : ∀ s ∈ ({E i, A i} : Set (Set Ω)),
        MeasurableSet[MeasurableSpace.generateFrom {E i, A i}] s :=
      fun _ hs ↦ MeasurableSpace.measurableSet_generateFrom hs
    have hgen1 : MeasurableSet[MeasurableSpace.generateFrom {E i, A i}] (A i ∩ E i) :=
      (hgen _ (by simp)).inter (hgen _ (by simp))
    have hgen2 : MeasurableSet[MeasurableSpace.generateFrom {E i, A i}] (A i \ E i) :=
      (hgen _ (by simp)).diff (hgen _ (by simp))
    rw [hstage_eq s hs i hi,
      integral_add ((integrable_const _).indicator hmeas1)
        ((integrable_const _).indicator hmeas2),
      integral_indicator_const _ hmeas1, integral_indicator_const _ hmeas2,
      smul_eq_mul, smul_eq_mul,
      measureReal_inter_noAcceptBefore h i hgen1,
      measureReal_inter_noAcceptBefore h i hgen2]
    calc
      μ.real (A i ∩ E i) * (1 - p) ^ i * (cumDecay γ s * (n : ℝ)) +
          μ.real (A i \ E i) * (1 - p) ^ i * (cumDecay γ s * y)
        = ((cumDecay γ s * (n : ℝ)) * μ.real (A i ∩ E i) +
            (cumDecay γ s * y) * μ.real (A i \ E i)) * (1 - p) ^ i := by ring
      _ = twoPointStageAcceptReward γ s n y p * (1 - p) ^ i := by
        rw [stage_reward_combination_eq_twoPointStageAcceptReward h hn γ s y i]
  rw [expectedStoppedReward_def]
  have hpt :
      stoppedRewardAt X N τ =
        fun ω ↦ ∑ i ∈ Finset.range N, ({ω' : Ω | τ ω' = i}.indicator (X i)) ω := by
    ext ω
    exact stoppedRewardAt_eq_sum_indicator X N τ ω
  change ∫ ω, stoppedRewardAt X N τ ω ∂μ = _
  rw [hpt,
    integral_finsetSum (Finset.range N) (fun i hi ↦ hInt_stage i (Finset.mem_range.mp hi)),
    ← biUnion_phaseInterval n_s S,
    Finset.sum_biUnion (fun s _ t _ hst ↦ disjoint_phaseInterval n_s hst),
    twoPointThresholdExpectedReward_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsS : s < S := Finset.mem_range.mp hs
  have hinner :
      ∑ x ∈ phaseInterval n_s s, (∫ ω, ({ω' : Ω | τ ω' = x}.indicator (X x)) ω ∂μ) =
        twoPointStageAcceptReward γ s n y p * ∑ x ∈ phaseInterval n_s s, (1 - p) ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hstage_int s hsS i hi
  rw [hinner, sum_phaseInterval_geom_local n_s s (ne_of_gt hp0), ← mul_assoc]

/-- Under any finite measure $\mu$, if every stage acceptance event $A_i$ ($i < N$) has zero real
measure, then `expectedStoppedReward` of `firstAcceptTime A N` vanishes. -/
theorem expectedStoppedReward_firstAcceptTime_eq_zero_of_measureReal_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℕ → Ω → ℝ) {A : ℕ → Set Ω} {N : ℕ} (hA : ∀ i < N, μ.real (A i) = 0) :
    expectedStoppedReward μ X N (firstAcceptTime A N) = 0 := by
  rw [expectedStoppedReward_def]
  refine integral_eq_zero_of_ae ?_
  change ∀ᵐ ω ∂μ, stoppedRewardAt X N (firstAcceptTime A N) ω = 0
  rw [ae_iff]
  have hsub :
      {ω : Ω | stoppedRewardAt X N (firstAcceptTime A N) ω ≠ 0} ⊆
        ⋃ i ∈ Finset.range N, A i := by
    intro ω hne
    rw [Set.mem_ofPred_eq, stoppedRewardAt_def] at hne
    split_ifs at hne with hlt
    · exact Set.mem_biUnion (Finset.mem_range.mpr hlt) (mem_of_firstAcceptTime_lt A hlt)
    · exact (hne rfl).elim
  have hnull : μ (⋃ i ∈ Finset.range N, A i) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i hi ↦
      (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (hA i (Finset.mem_range.mp hi))
  exact measure_mono_null hsub hnull

/-- When every stage acceptance event $A_i$ ($i < N_S$) has zero real measure under a finite
measure $\mu$, the competitive ratio of `firstAcceptTime A N_S` on `twoPointDecayedReward` is
zero. -/
theorem competitiveRatio_twoPointDecayedReward_eq_zero_of_accept_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) (E : ℕ → Set Ω) {A : ℕ → Set Ω}
    (hA : ∀ i < cumPhaseLen n_s S, μ.real (A i) = 0) :
    competitiveRatio μ (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S)
      (firstAcceptTime A (cumPhaseLen n_s S)) = 0 := by
  rw [competitiveRatio_def,
    expectedStoppedReward_firstAcceptTime_eq_zero_of_measureReal_eq_zero μ _ hA, zero_div]

/-- Nonnegativity of `competitiveRatio` on the two-point decayed reward process for $\gamma_t \ge 0$
and $y \ge 0$. -/
theorem competitiveRatio_twoPointDecayedReward_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (n_s : ℕ → ℕ) (S n : ℕ)
    {y : ℝ} (hy0 : 0 ≤ y) (E : ℕ → Set Ω) (τ : Ω → ℕ) :
    0 ≤ competitiveRatio μ (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S) τ := by
  rw [competitiveRatio_def, expectedStoppedReward_def, expectedProphetMax_def]
  refine div_nonneg (integral_nonneg fun ω ↦ ?_) (integral_nonneg fun ω ↦ prophetMax_nonneg _ _ ω)
  rw [stoppedRewardAt_def]
  split_ifs
  · exact twoPointDecayedReward_nonneg hγ0 n_s S n hy0 E _ ω
  · exact le_rfl

/-- Finite-$n$ competitive-ratio upper bound bridging the probability-space `competitiveRatio` of
the two-point threshold process ($p \in (0, 1]$) to `twoPointCRBound` (`proof_upper.tex`, Eqs.
(102) and (258); `proof_upper_final.tex`, Eqs. (98) and (159)). -/
theorem competitiveRatio_twoPointDecayedReward_le_twoPointCRBound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S n : ℕ} {y p : ℝ} {E A : ℕ → Set Ω}
    (h : IsTwoPointThresholdProcess μ n p E A)
    (hn : 0 < n) (hS : 0 < S) (hn0 : 0 < n_s 0)
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ (n : ℝ)) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    competitiveRatio μ (twoPointDecayedReward γ n_s S n y E) (cumPhaseLen n_s S)
      (firstAcceptTime A (cumPhaseLen n_s S)) ≤
      twoPointCRBound γ n_s S n y p := by
  rw [competitiveRatio_def,
    expectedStoppedReward_twoPointDecayedReward_eq h hn hp0,
    expectedProphetMax_twoPointDecayedReward_eq h hS hn0 hγ0 hγ1 hy0 hy1]
  exact twoPointThresholdExpectedReward_div_le_twoPointCRBound hγ0 n_s S n hy0 (le_of_lt hp0) hp1

end Papers.arxiv_2606_30118
