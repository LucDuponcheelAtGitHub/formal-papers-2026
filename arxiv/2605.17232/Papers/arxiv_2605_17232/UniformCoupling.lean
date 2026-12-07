module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2605_17232.PoissonUniformization

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Synchronous Uniform Coupling and Vocabulary-Size-Independent Prior Bounds

Total-variation coupling duality, synchronous multi-coordinate Poisson coupling on `Fin d → S`,
exact marginal and multi-time finite-dimensional Markov verification for `coupledX` and `coupledY`,
and the vocabulary-size-independent prior mismatch bound for `arXiv:2605.17232v5` under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2605_17232.SyncCouplingSpace`, `Papers.arxiv_2605_17232.coupledX`,
  `Papers.arxiv_2605_17232.coupledY`, `Papers.arxiv_2605_17232.syncCouplingMeasure`:
  synchronous multi-coordinate Poisson coupling space, coupled paths, and joint law.

## Main results

* `Papers.arxiv_2605_17232.probTvDist_isLeast_coupling`,
  `Papers.arxiv_2605_17232.probTvDist_le_of_isCoupling`,
  `Papers.arxiv_2605_17232.tvDistVec_le_of_hasLaw`: total-variation coupling duality and bounds.
* `Papers.arxiv_2605_17232.ae_coupledX_zero`, `Papers.arxiv_2605_17232.ae_coupledY_zero`,
  `Papers.arxiv_2605_17232.hasLaw_coupledX`, `Papers.arxiv_2605_17232.hasLaw_coupledY`,
  `Papers.arxiv_2605_17232.coupledX_fin_time_measureReal_eq`,
  `Papers.arxiv_2605_17232.coupledX_markov_property`,
  `Papers.arxiv_2605_17232.coupledY_fin_time_measureReal_eq`,
  `Papers.arxiv_2605_17232.coupledY_markov_property`,
  `Papers.arxiv_2605_17232.isCoupling_map_coupledXY`: pathwise CTMC verification.
* `Papers.arxiv_2605_17232.tvDistVec_forwardMarginal_uniform_le`,
  `Papers.arxiv_2605_17232.tvDistVec_forwardMarginal_uniform_le_of_log_le`,
  `Papers.arxiv_2605_17232.tvDistVec_forwardMarginal_uniform_le_one_sub_pow`: vocabulary-size-
  independent prior mismatch bounds.

## References

* `main.tex` (`arXiv:2605.17232v5`): `Lemma F.1` (`main.tex:1647-1661`),
  `Theorem F.4` (`main.tex:1750-1757`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### 1. Coupling characterization of total variation -/

section CouplingTV

private theorem offDiag_eq_compl_diagonal (X : Type*) :
    {p : X × X | p.1 ≠ p.2} = (Set.diagonal X)ᶜ := by ext p; simp [Set.mem_diagonal_iff]

/-- Dobrushin's maximal coupling attains disagreement `probTvDist μ.toMeasure ν.toMeasure`. -/
theorem probTvDist_dobrushinProbabilityCoupling {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ ν : ProbabilityMeasure X) :
    ((dobrushinProbabilityCoupling μ ν).1 : Measure (X × X)).real {p : X × X | p.1 ≠ p.2} =
      probTvDist μ.toMeasure ν.toMeasure := by
  rw [offDiag_eq_compl_diagonal, coe_dobrushinProbabilityCoupling, probTvDist_def]
  linarith [two_mul_dobrushinCoupling_real_compl_diagonal (μ := μ.toMeasure) (ν := ν.toMeasure)
    (by simp)]

/-- `probTvDist` is the minimum disagreement probability over `TauCeti.Coupling μ ν`. -/
theorem probTvDist_isLeast_coupling {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ ν : ProbabilityMeasure X) :
    IsLeast (Set.range fun Γ : TauCeti.Coupling μ ν ↦ (Γ.1 : Measure (X × X)).real {p | p.1 ≠ p.2})
      (probTvDist μ.toMeasure ν.toMeasure) := by
  rw [← probTvDist_dobrushinProbabilityCoupling μ ν]
  simpa only [offDiag_eq_compl_diagonal] using
    isLeast_dobrushinProbabilityCoupling_real_compl_diagonal μ ν

/-- Any coupling `Γ` of finite measures `μ, ν` bounds `probTvDist μ ν` by `Γ.real {p.1 ≠ p.2}`. -/
theorem probTvDist_le_of_isCoupling {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] {Γ : Measure (X × X)} (hΓ : TauCeti.IsCoupling Γ μ ν) :
    probTvDist μ ν ≤ Γ.real {p : X × X | p.1 ≠ p.2} := by
  rw [offDiag_eq_compl_diagonal, probTvDist_def]
  linarith [tvDist_le_two_mul_measureReal_compl_diagonal hΓ]

private theorem measurableEq_of_finite (α : Type*) [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableEq α := ⟨by
  have hdiag : Set.diagonal α = ⋃ a : α, ({a} : Set α) ×ˢ ({a} : Set α) := by
    ext ⟨x, y⟩; simp only [Set.mem_diagonal_iff, Set.mem_iUnion, Set.mem_prod, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨x, rfl, h.symm⟩, fun ⟨a, hx, hy⟩ ↦ hx.trans hy.symm⟩
  exact hdiag ▸ MeasurableSet.iUnion fun a ↦
    (measurableSet_singleton a).prod (measurableSet_singleton a)⟩

/-- Disagreement coupling bound for finite probability vectors `p, q : α → ℝ`. -/
theorem tvDistVec_le_of_hasLaw {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → α} (hX : HasLaw X hp.toPMF.toMeasure P) (hY : HasLaw Y hq.toPMF.toMeasure P) :
    tvDistVec p q ≤ P.real {ω | X ω ≠ Y ω} := by
  have : MeasurableEq α := measurableEq_of_finite α
  rw [tvDistVec_eq_probTvDist hp hq, probTvDist_def]
  linarith [tvDist_le_two_mul_measureReal_ne_of_hasLaw hX hY]

end CouplingTV

/-! ### 2. Joint uniformized construction and synchronous prior-mismatch bound -/

section SynchronousCoupling

/-- Canonical probability space for the `d`-coordinate synchronous coupling. -/
abbrev SyncCouplingSpace (S : Type*) (d : ℕ) : Type _ :=
  (Fin d → Measure ℝ) × (Fin d → ℕ → S) × (Fin d → S) × (Fin d → S)

/-- First coupled sequence trajectory `X_t` started at `X₀`. -/
noncomputable def coupledX {S : Type*} {d : ℕ} (t : ℝ) (ω : SyncCouplingSpace S d) : Fin d → S :=
  fun i ↦ uniformizedSiteState (ω.1 i) (ω.2.1 i) (ω.2.2.1 i) t

theorem coupledX_def {S : Type*} {d : ℕ} (t : ℝ) :
    coupledX (S := S) (d := d) t =
      fun ω i ↦ uniformizedSiteState (ω.1 i) (ω.2.1 i) (ω.2.2.1 i) t := by rfl

@[simp, grind =]
theorem coupledX_apply {S : Type*} {d : ℕ} (t : ℝ) (ω : SyncCouplingSpace S d) (i : Fin d) :
    coupledX t ω i = uniformizedSiteState (ω.1 i) (ω.2.1 i) (ω.2.2.1 i) t := by rfl

/-- Second coupled sequence trajectory `Y_t` started at `Y₀`. -/
noncomputable def coupledY {S : Type*} {d : ℕ} (t : ℝ) (ω : SyncCouplingSpace S d) : Fin d → S :=
  fun i ↦ uniformizedSiteState (ω.1 i) (ω.2.1 i) (ω.2.2.2 i) t

theorem coupledY_def {S : Type*} {d : ℕ} (t : ℝ) :
    coupledY (S := S) (d := d) t =
      fun ω i ↦ uniformizedSiteState (ω.1 i) (ω.2.1 i) (ω.2.2.2 i) t := by rfl

@[simp, grind =]
theorem coupledY_apply {S : Type*} {d : ℕ} (t : ℝ) (ω : SyncCouplingSpace S d) (i : Fin d) :
    coupledY t ω i = uniformizedSiteState (ω.1 i) (ω.2.1 i) (ω.2.2.2 i) t := by rfl

/-- Per-coordinate coalescence once coordinate `i`'s Poisson clock has rung on `[0, t]`. -/
theorem coupledX_eq_coupledY_coord_of_pos {S : Type*} {d : ℕ} (t : ℝ)
    (ω : SyncCouplingSpace S d) (i : Fin d) (hpos : 1 ≤ ⌊(ω.1 i (Icc 0 t)).toNNReal⌋₊) :
    coupledX t ω i = coupledY t ω i := by
  have hne : ⌊(ω.1 i (Icc 0 t)).toNNReal⌋₊ ≠ 0 := by omega
  rw [coupledX_apply, coupledY_apply, uniformizedSiteState_of_ne_zero _ _ hne,
    uniformizedSiteState_of_ne_zero _ _ hne]

/-- Disagreement `{coupledX t ≠ coupledY t}` is contained in the union of zero-ring events. -/
theorem coupledX_ne_coupledY_subset_iUnion {S : Type*} {d : ℕ} (t : ℝ) :
    {ω : SyncCouplingSpace S d | coupledX t ω ≠ coupledY t ω} ⊆
      ⋃ i : Fin d, {ω : SyncCouplingSpace S d | ⌊(ω.1 i (Icc 0 t)).toNNReal⌋₊ = 0} := by
  intro ω hne; rw [mem_iUnion]; by_contra hall; push Not at hall
  exact hne (funext fun i ↦
    coupledX_eq_coupledY_coord_of_pos t ω i (Nat.one_le_iff_ne_zero.mpr (hall i)))

private noncomputable abbrev clockVecLaw (d : ℕ) (β : ℝ → ℝ) (T : ℝ) :
    Measure (Fin d → Measure ℝ) :=
  Measure.pi fun _ : Fin d ↦ (scheduleIntensityMeasure β T).poissonLaw

private noncomputable abbrev unifResetLaw (S : Type*) [Fintype S] [MeasurableSpace S] :
    Measure (ℕ → S) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S)

private noncomputable abbrev resetVecLaw (S : Type*) [Fintype S] [MeasurableSpace S] (d : ℕ) :
    Measure (Fin d → ℕ → S) :=
  Measure.pi fun _ : Fin d ↦ unifResetLaw S

private theorem measurable_natFloor_Icc :
    Measurable (fun μ : Measure ℝ ↦ ⌊(μ (Icc 0 (0 : ℝ))).toNNReal⌋₊) :=
  (Measurable.ennreal_toNNReal (Measure.measurable_coe measurableSet_Icc)).nat_floor

private theorem measurable_natFloor_Icc_of (T : ℝ) :
    Measurable (fun μ : Measure ℝ ↦ ⌊(μ (Icc 0 T)).toNNReal⌋₊) :=
  (Measurable.ennreal_toNNReal (Measure.measurable_coe measurableSet_Icc)).nat_floor

private theorem measurable_coupledX {S : Type*} [MeasurableSpace S] {d : ℕ} (t : ℝ) :
    Measurable (coupledX (S := S) (d := d) t) :=
  Measurable.of_eval fun i ↦ (measurable_uniformizedSiteState_prod t).comp
    (by fun_prop : Measurable fun ω : SyncCouplingSpace S d ↦ (ω.1 i, ω.2.1 i, ω.2.2.1 i))

private theorem measurable_coupledY {S : Type*} [MeasurableSpace S] {d : ℕ} (t : ℝ) :
    Measurable (coupledY (S := S) (d := d) t) :=
  Measurable.of_eval fun i ↦ (measurable_uniformizedSiteState_prod t).comp
    (by fun_prop : Measurable fun ω : SyncCouplingSpace S d ↦ (ω.1 i, ω.2.1 i, ω.2.2.2 i))

private theorem poissonLaw_natFloor_zero_real {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T) :
    ((scheduleIntensityMeasure β T).poissonLaw).real
        {μ : Measure ℝ | ⌊(μ (Icc 0 T)).toNNReal⌋₊ = 0} = Real.exp (-∫ s in (0 : ℝ)..T, β s) := by
  let Λ := scheduleIntensityMeasure β T
  have hΛ_fin : Λ (Icc 0 T) < ∞ :=
    (scheduleIntensityMeasure_Icc hT hnn hint le_rfl hT le_rfl) ▸ ENNReal.ofReal_lt_top
  have heq : Λ.poissonLaw.real {μ : Measure ℝ | ⌊(μ (Icc 0 T)).toNNReal⌋₊ = 0} =
      (poissonMeasure (Λ (Icc 0 T)).toNNReal).real {0} := by
    simpa using ((TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).hasLaw_natFloor
      measurableSet_Icc hΛ_fin).measureReal_eq (p := (· = 0)) (measurableSet_singleton 0)
  rw [heq, TauCeti.Probability.poissonMeasure_real_singleton_zero,
    show ((Λ (Icc 0 T)).toNNReal : ℝ) = ∫ s in (0 : ℝ)..T, β s from
      toReal_scheduleIntensityMeasure_Icc hT hnn hint ⟨hT, le_rfl⟩]

section WithMeasurableSpace

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]

/-- Joint product law on `SyncCouplingSpace S d` driving `coupledX` and `coupledY`. -/
noncomputable def syncCouplingMeasure (d : ℕ) (β : ℝ → ℝ) (T : ℝ)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) : Measure (SyncCouplingSpace S d) :=
  (Measure.pi fun _ : Fin d ↦ (scheduleIntensityMeasure β T).poissonLaw).prod
    ((Measure.pi fun _ : Fin d ↦ Measure.infinitePi fun _ : ℕ ↦
        Measure.uniformOfFinset (Finset.univ : Finset S)).prod
      (hp₀.toPMF.toMeasure.prod (isProbDist_uniformBaseDist S d).toPMF.toMeasure))

theorem syncCouplingMeasure_def (d : ℕ) (β : ℝ → ℝ) (T : ℝ)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    syncCouplingMeasure d β T hp₀ =
      (Measure.pi fun _ : Fin d ↦ (scheduleIntensityMeasure β T).poissonLaw).prod
        ((Measure.pi fun _ : Fin d ↦ Measure.infinitePi fun _ : ℕ ↦
            Measure.uniformOfFinset (Finset.univ : Finset S)).prod
          (hp₀.toPMF.toMeasure.prod (isProbDist_uniformBaseDist S d).toPMF.toMeasure)) := by rfl

scoped instance instIsProbabilityMeasureSyncCouplingMeasure (d : ℕ) (β : ℝ → ℝ) (T : ℝ)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    IsProbabilityMeasure (syncCouplingMeasure d β T hp₀) := by
  rw [syncCouplingMeasure_def]; infer_instance

private theorem measurePreserving_fst_sync (d : ℕ) (β : ℝ → ℝ) (T : ℝ)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    MeasurePreserving Prod.fst (syncCouplingMeasure d β T hp₀) (clockVecLaw d β T) := by
  rw [syncCouplingMeasure_def]; exact MeasureTheory.measurePreserving_fst

/-- Union-bound disagreement estimate `P_sync.real {coupledX T ≠ coupledY T} ≤ d * exp (-∫_0^T β)`.
-/
theorem measureReal_coupledX_ne_coupledY_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    (syncCouplingMeasure d β T hp₀).real {ω | coupledX T ω ≠ coupledY T ω} ≤
      (d : ℝ) * Real.exp (-∫ s in (0 : ℝ)..T, β s) := by
  let A₀ : Set (Measure ℝ) := {μ : Measure ℝ | ⌊(μ (Icc 0 T)).toNNReal⌋₊ = 0}
  have hA₀ : NullMeasurableSet A₀ (scheduleIntensityMeasure β T).poissonLaw :=
    ((measurable_natFloor_Icc_of T) (measurableSet_singleton 0)).nullMeasurableSet
  calc (syncCouplingMeasure d β T hp₀).real {ω | coupledX T ω ≠ coupledY T ω}
      ≤ ∑ i : Fin d, (syncCouplingMeasure d β T hp₀).real
          {ω : SyncCouplingSpace S d | ω.1 i ∈ A₀} :=
        (measureReal_mono (coupledX_ne_coupledY_subset_iUnion T)).trans
          (measureReal_iUnion_fintype_le _)
    _ = ∑ _i : Fin d, Real.exp (-∫ s in (0 : ℝ)..T, β s) := Finset.sum_congr rfl fun i _ ↦ by
        have hmp_i := (measurePreserving_eval (μ := fun _ : Fin d ↦
          (scheduleIntensityMeasure β T).poissonLaw) i).comp (measurePreserving_fst_sync d β T hp₀)
        rw [measureReal_def]
        change ((syncCouplingMeasure d β T hp₀) (Function.eval i ∘ Prod.fst ⁻¹' A₀)).toReal = _
        rw [hmp_i.measure_preimage hA₀, ← measureReal_def,
          poissonLaw_natFloor_zero_real hT hnn hint]
    _ = (d : ℝ) * Real.exp (-∫ s in (0 : ℝ)..T, β s) := by simp

/-- Exact independent-clock bound `P_sync.real {coupledX T ≠ coupledY T} ≤ 1 - (1 - ρ_T) ^ d`. -/
theorem measureReal_coupledX_ne_coupledY_le_one_sub_pow (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    (syncCouplingMeasure d β T hp₀).real {ω | coupledX T ω ≠ coupledY T ω} ≤
      1 - (1 - Real.exp (-∫ s in (0 : ℝ)..T, β s)) ^ d := by
  let A₀ : Set (Measure ℝ) := {μ : Measure ℝ | ⌊(μ (Icc 0 T)).toNNReal⌋₊ = 0}
  have hA₀_meas : MeasurableSet A₀ :=
    (measurable_natFloor_Icc_of T) (measurableSet_singleton 0)
  let G : Set (Fin d → Measure ℝ) := Set.univ.pi fun _ : Fin d ↦ A₀ᶜ
  have hG_meas : MeasurableSet G := MeasurableSet.univ_pi fun _ ↦ hA₀_meas.compl
  have hsub : {ω : SyncCouplingSpace S d | coupledX T ω ≠ coupledY T ω} ⊆ Prod.fst ⁻¹' Gᶜ :=
    fun ω hne hmem ↦ hne (funext fun i ↦ coupledX_eq_coupledY_coord_of_pos T ω i
      (Nat.one_le_iff_ne_zero.mpr (hmem i (mem_univ i))))
  have hcompl : ((scheduleIntensityMeasure β T).poissonLaw).real A₀ᶜ =
      1 - Real.exp (-∫ s in (0 : ℝ)..T, β s) := by
    rw [measureReal_compl hA₀_meas, probReal_univ, poissonLaw_natFloor_zero_real hT hnn hint]
  have hpi : (clockVecLaw d β T).real G = (1 - Real.exp (-∫ s in (0 : ℝ)..T, β s)) ^ d := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, hcompl]; simp
  calc (syncCouplingMeasure d β T hp₀).real {ω | coupledX T ω ≠ coupledY T ω}
      ≤ (syncCouplingMeasure d β T hp₀).real (Prod.fst ⁻¹' Gᶜ) := measureReal_mono hsub
    _ = 1 - (1 - Real.exp (-∫ s in (0 : ℝ)..T, β s)) ^ d := by
        rw [measureReal_def, (measurePreserving_fst_sync d β T
          hp₀).measure_preimage hG_meas.compl.nullMeasurableSet, ← measureReal_def,
          measureReal_compl hG_meas, probReal_univ, hpi]

end WithMeasurableSpace

section MarginalVerification

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private theorem measure_eq_of_forall_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ a : α, μ {a} = ν {a}) : μ = ν := by
  ext A _hA
  classical
  cases nonempty_fintype α
  let F : Finset α := Finset.univ.filter (· ∈ A)
  have hAF : A = ⋃ a ∈ F, ({a} : Set α) := by ext x; simp [F]
  have hdisj : (F : Set α).PairwiseDisjoint (fun a : α ↦ ({a} : Set α)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hAF, measure_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleton a),
    measure_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleton a)]
  exact Finset.sum_congr rfl fun a _ ↦ h a

private theorem joint_uniformized_hasLaw [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    (ht : t ∈ Icc 0 T) {q₀ : (Fin d → S) → ℝ} (hq₀ : IsProbDist q₀) :
    HasLaw (fun r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) ↦
        fun i : Fin d ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) t)
      (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hq₀
        ht.1).toPMF.toMeasure (((clockVecLaw d β T).prod (resetVecLaw S d)).prod
          hq₀.toPMF.toMeasure) := by
  let hqt := isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hq₀ ht.1
  let F : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) → Fin d → S :=
    fun r i ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) t
  have hF_meas : Measurable F := Measurable.of_eval fun i ↦
    (measurable_uniformizedSiteState_prod t).comp
      (by fun_prop : Measurable fun r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) ↦
        (r.1.1 i, r.1.2 i, r.2 i))
  have hK_nn (u v : S) :
      0 ≤ (1 + (1 - Real.exp (-∫ s in (0 : ℝ)..t, β s)) • uniformTokGenerator S) u v := by
    rw [← exp_smul_eq_of_mul_self_eq_neg uniformTokGenerator_mul_self (∫ s in (0 : ℝ)..t, β s)]
    exact (Matrix.isStochasticMatrix_exp_smul isMarkovGenerator_uniformTokGenerator
      (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hnn s ⟨hs.1, hs.2.trans ht.2⟩)).1 u v
  refine ⟨hF_meas.aemeasurable, measure_eq_of_forall_singleton fun x ↦ ?_⟩
  rw [Measure.map_apply hF_meas (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), hqt.toPMF_apply]
  have hswap : MeasurePreserving Prod.swap
      (hq₀.toPMF.toMeasure.prod ((clockVecLaw d β T).prod (resetVecLaw S d)))
      (((clockVecLaw d β T).prod (resetVecLaw S d)).prod hq₀.toPMF.toMeasure) :=
    Measure.measurePreserving_swap
  rw [← hswap.measure_preimage (hF_meas (measurableSet_singleton x)).nullMeasurableSet,
    Measure.prod_apply (measurable_swap (hF_meas (measurableSet_singleton x))), lintegral_fintype]
  have hmp_arrow := measurePreserving_arrowProdEquivProdArrow (Measure ℝ) (ℕ → S) (Fin d)
    (fun _ : Fin d ↦ (scheduleIntensityMeasure β T).poissonLaw) (fun _ : Fin d ↦ unifResetLaw S)
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Measure ℝ) (ℕ → S) (Fin d)
  have hslice (z₀ : Fin d → S) :
      ((clockVecLaw d β T).prod (resetVecLaw S d)) (Prod.mk z₀ ⁻¹' (Prod.swap ⁻¹' (F ⁻¹' {x}))) =
        ENNReal.ofReal (∏ i : Fin d, (1 + (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)) •
          uniformTokGenerator S) (z₀ i) (x i)) := by
    let E_z := Prod.mk z₀ ⁻¹' (Prod.swap ⁻¹' (F ⁻¹' {x}))
    have hEz : NullMeasurableSet E_z ((clockVecLaw d β T).prod (resetVecLaw S d)) :=
      (measurable_prodMk_left (measurable_swap
        (hF_meas (measurableSet_singleton x)))).nullMeasurableSet
    have hpre_e : e ⁻¹' E_z = Set.univ.pi fun i : Fin d ↦
        {q : Measure ℝ × (ℕ → S) | uniformizedSiteState q.1 q.2 (z₀ i) t = x i} := by
      ext f; simp only [mem_preimage, E_z, F, mem_singleton_iff, funext_iff, Set.mem_univ_pi,
        Set.mem_ofPred]; rfl
    rw [← hmp_arrow.measure_preimage hEz, hpre_e, Measure.pi_pi,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hK_nn (z₀ i) (x i)]
    exact Finset.prod_congr rfl fun i _ ↦ siteDrive_singleton_eq hT hnn hint ht (z₀ i) (x i)
  simp_rw [hslice, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hq₀.toPMF_apply]
  rw [forwardMarginal_eq_sum_prod isMarkovGenerator_uniformTokGenerator
      uniformTokGenerator_mul_self d hT hnn hint ht.1 ht.2,
    ENNReal.ofReal_sum_of_nonneg fun z₀ _ ↦
      mul_nonneg (hq₀.nonneg z₀) (Finset.prod_nonneg fun i _ ↦ hK_nn (z₀ i) (x i))]
  exact Finset.sum_congr rfl fun z₀ _ ↦ by rw [ENNReal.ofReal_mul (hq₀.nonneg z₀), mul_comm]

/-- Marginal verification for `coupledX t`: at every `t ∈ [0, T]`, `coupledX t` has law
`forwardMarginal (uniformTokGenerator S) d β T p₀ t` under `syncCouplingMeasure d β T hp₀`. -/
theorem hasLaw_coupledX [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) (ht : t ∈ Icc 0 T) :
    HasLaw (coupledX t)
      (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hp₀
        ht.1).toPMF.toMeasure (syncCouplingMeasure d β T hp₀) := by
  have hmp : MeasurePreserving (fun ω : SyncCouplingSpace S d ↦ ((ω.1, ω.2.1), ω.2.2.1))
      (syncCouplingMeasure d β T hp₀)
      (((clockVecLaw d β T).prod (resetVecLaw S d)).prod hp₀.toPMF.toMeasure) := by
    rw [syncCouplingMeasure_def]
    exact ((MeasurePreserving.id _).prod MeasureTheory.measurePreserving_fst).comp
      (MeasureTheory.measurePreserving_prodAssoc (clockVecLaw d β T) (resetVecLaw S d) _).symm
  exact (joint_uniformized_hasLaw d hT hnn hint ht hp₀).comp hmp.hasLaw

/-- Marginal verification for `coupledY t`: at every `t ∈ [0, T]`, `coupledY t` has stationary
uniform product law `uniformBaseDist S d` under `syncCouplingMeasure d β T hp₀`. -/
theorem hasLaw_coupledY (d : ℕ) {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) (ht : t ∈ Icc 0 T) :
    HasLaw (coupledY t) (isProbDist_uniformBaseDist S d).toPMF.toMeasure
      (syncCouplingMeasure d β T hp₀) := by
  classical
  let hπ := isProbDist_uniformBaseDist S d
  have hmp : MeasurePreserving (fun ω : SyncCouplingSpace S d ↦ ((ω.1, ω.2.1), ω.2.2.2))
      (syncCouplingMeasure d β T hp₀)
      (((clockVecLaw d β T).prod (resetVecLaw S d)).prod hπ.toPMF.toMeasure) := by
    rw [syncCouplingMeasure_def]
    exact ((MeasurePreserving.id _).prod MeasureTheory.measurePreserving_snd).comp
      (MeasureTheory.measurePreserving_prodAssoc (clockVecLaw d β T) (resetVecLaw S d) _).symm
  have hlaw_fwd := (joint_uniformized_hasLaw d hT hnn hint ht hπ).comp hmp.hasLaw
  have hstat : (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hπ
      ht.1).toPMF = hπ.toPMF := by
    ext x; rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply,
      forwardMarginal_uniformBaseDist d hT hnn hint ht.1 ht.2]
  rwa [hstat] at hlaw_fwd

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem prod_exp_uniformTokGenerator_eq_markovEvolution [DecidableEq S] (d : ℕ)
    {β : ℝ → ℝ} {T s t : ℝ} (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hint : IntervalIntegrable β volume 0 T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (x y : Fin d → S) :
    (∏ i : Fin d, NormedSpace.exp ((∫ r in s..t, β r) • uniformTokGenerator S) (x i) (y i)) =
      Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T) s t x y := by
  rw [markovEvolution_forwardProdGen_eq_prod isMarkovGenerator_uniformTokGenerator
    uniformTokGenerator_mul_self d hT hnn hint hs hst htT]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [exp_smul_eq_of_mul_self_eq_neg uniformTokGenerator_mul_self]

private theorem joint_uniformized_fin_time_eval [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {m : ℕ} {t : Fin (m + 1) → ℝ} (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T)
    {q₀ : (Fin d → S) → ℝ} (hq₀ : IsProbDist q₀) (x : Fin (m + 1) → Fin d → S) :
    (((clockVecLaw d β T).prod (resetVecLaw S d)).prod hq₀.toPMF.toMeasure)
        {r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) |
          ∀ j : Fin (m + 1),
            (fun i : Fin d ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) (t j)) = x j} =
      ENNReal.ofReal
        (forwardMarginal (uniformTokGenerator S) d β T q₀ (t 0) (x 0) *
          ∏ j : Fin m, Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T)
            (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ)) := by
  let F : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) → Fin (m + 1) → Fin d → S :=
    fun r j i ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) (t j)
  have hF_meas : Measurable F := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (measurable_uniformizedSiteState_prod (t j)).comp
      (by fun_prop : Measurable fun r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) ↦
        (r.1.1 i, r.1.2 i, r.2 i))
  have hset_eq : {r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) |
      ∀ j : Fin (m + 1),
        (fun i : Fin d ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) (t j)) = x j} =
      F ⁻¹' {x} := by
    ext r; simp only [Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff, F, funext_iff]
  have hswap : MeasurePreserving Prod.swap
      (hq₀.toPMF.toMeasure.prod ((clockVecLaw d β T).prod (resetVecLaw S d)))
      (((clockVecLaw d β T).prod (resetVecLaw S d)).prod hq₀.toPMF.toMeasure) :=
    Measure.measurePreserving_swap
  rw [hset_eq, ← hswap.measure_preimage (hF_meas (measurableSet_singleton x)).nullMeasurableSet,
    Measure.prod_apply (measurable_swap (hF_meas (measurableSet_singleton x))), lintegral_fintype]
  have hmp_arrow := measurePreserving_arrowProdEquivProdArrow (Measure ℝ) (ℕ → S) (Fin d)
    (fun _ : Fin d ↦ (scheduleIntensityMeasure β T).poissonLaw) (fun _ : Fin d ↦ unifResetLaw S)
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Measure ℝ) (ℕ → S) (Fin d)
  have hexp_nn {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T) (a b : S) :
      0 ≤ NormedSpace.exp ((∫ r in s..u, β r) • uniformTokGenerator S) a b :=
    (Matrix.isStochasticMatrix_exp_smul isMarkovGenerator_uniformTokGenerator
      (intervalIntegral.integral_nonneg hsu fun r hr ↦ hnn r ⟨hs.trans hr.1, hr.2.trans hu⟩)).1 a b
  have hslice (z₀ : Fin d → S) :
      ((clockVecLaw d β T).prod (resetVecLaw S d)) (Prod.mk z₀ ⁻¹' (Prod.swap ⁻¹' (F ⁻¹' {x}))) =
        ENNReal.ofReal
          (Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T) 0 (t 0) z₀ (x 0) *
            ∏ j : Fin m, Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T)
              (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ)) := by
    let E_z := Prod.mk z₀ ⁻¹' (Prod.swap ⁻¹' (F ⁻¹' {x}))
    have hEz : NullMeasurableSet E_z ((clockVecLaw d β T).prod (resetVecLaw S d)) :=
      (measurable_prodMk_left (measurable_swap
        (hF_meas (measurableSet_singleton x)))).nullMeasurableSet
    have hpre_e : e ⁻¹' E_z = Set.univ.pi fun i : Fin d ↦
        {q : Measure ℝ × (ℕ → S) |
          ∀ j : Fin (m + 1), uniformizedSiteState q.1 q.2 (z₀ i) (t j) = x j i} := by
      ext f; simp only [mem_preimage, E_z, F, mem_singleton_iff, funext_iff, Set.mem_univ_pi,
        Set.mem_ofPred]
      exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩
    have hprod_nn (i : Fin d) :
        0 ≤ NormedSpace.exp ((∫ r in (0 : ℝ)..t 0, β r) • uniformTokGenerator S) (z₀ i) (x 0 i) *
          ∏ j : Fin m, NormedSpace.exp ((∫ r in t j.castSucc..t j.succ, β r) •
            uniformTokGenerator S) (x j.castSucc i) (x j.succ i) :=
      mul_nonneg (hexp_nn le_rfl (ht_mem 0).1 (ht_mem 0).2 (z₀ i) (x 0 i))
        (Finset.prod_nonneg fun j _ ↦ hexp_nn (ht_mem j.castSucc).1
          (ht_mono j.castSucc_le_succ) (ht_mem j.succ).2 (x j.castSucc i) (x j.succ i))
    rw [← hmp_arrow.measure_preimage hEz, hpre_e, Measure.pi_pi]
    have hsite : (∏ i : Fin d, ((scheduleIntensityMeasure β T).poissonLaw.prod (unifResetLaw S))
          {q : Measure ℝ × (ℕ → S) |
            ∀ j : Fin (m + 1), uniformizedSiteState q.1 q.2 (z₀ i) (t j) = x j i}) =
        ENNReal.ofReal (∏ i : Fin d,
          NormedSpace.exp ((∫ r in (0 : ℝ)..t 0, β r) • uniformTokGenerator S) (z₀ i) (x 0 i) *
            ∏ j : Fin m, NormedSpace.exp ((∫ r in t j.castSucc..t j.succ, β r) •
              uniformTokGenerator S) (x j.castSucc i) (x j.succ i)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hprod_nn i]
      exact Finset.prod_congr rfl fun i _ ↦
        siteDrive_fin_time_eq hT hnn hint ht_mono ht_mem (z₀ i) (fun j ↦ x j i)
    rw [hsite, Finset.prod_mul_distrib, Finset.prod_comm]
    congr 1
    rw [prod_exp_uniformTokGenerator_eq_markovEvolution d hT hnn hint le_rfl (ht_mem 0).1
      (ht_mem 0).2]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ prod_exp_uniformTokGenerator_eq_markovEvolution d hT hnn
      hint (ht_mem j.castSucc).1 (ht_mono j.castSucc_le_succ) (ht_mem j.succ).2 _ _
  let K_prod : ℝ := ∏ j : Fin m, Matrix.markovEvolution
    (forwardProdGen (uniformTokGenerator S) d β T) (t j.castSucc) (t j.succ) (x j.castSucc)
    (x j.succ)
  have hK_prod_nn : 0 ≤ K_prod := Finset.prod_nonneg fun j _ ↦ by
    rw [← prod_exp_uniformTokGenerator_eq_markovEvolution d hT hnn hint (ht_mem j.castSucc).1
      (ht_mono j.castSucc_le_succ) (ht_mem j.succ).2]
    exact Finset.prod_nonneg fun i _ ↦ hexp_nn (ht_mem j.castSucc).1
      (ht_mono j.castSucc_le_succ) (ht_mem j.succ).2 _ _
  have hM0_nn (z₀ : Fin d → S) :
      0 ≤ Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T) 0 (t 0) z₀
        (x 0) := by
    rw [← prod_exp_uniformTokGenerator_eq_markovEvolution d hT hnn hint le_rfl (ht_mem 0).1
      (ht_mem 0).2]
    exact Finset.prod_nonneg fun i _ ↦ hexp_nn le_rfl (ht_mem 0).1 (ht_mem 0).2 _ _
  simp_rw [hslice, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hq₀.toPMF_apply]
  have hf_eq : forwardMarginal (uniformTokGenerator S) d β T q₀ (t 0) (x 0) =
      ∑ z₀ : Fin d → S, q₀ z₀ * Matrix.markovEvolution
        (forwardProdGen (uniformTokGenerator S) d β T) 0 (t 0) z₀ (x 0) := by
    rw [forwardMarginal_apply, Matrix.markovFlow_apply]
  rw [hf_eq, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun z₀ _ ↦
    mul_nonneg (mul_nonneg (hq₀.nonneg z₀) (hM0_nn z₀)) hK_prod_nn]
  exact Finset.sum_congr rfl fun z₀ _ ↦ by
    rw [mul_assoc, ENNReal.ofReal_mul (hq₀.nonneg z₀), mul_comm]

omit [DiscreteMeasurableSpace S] in
private theorem ae_sync_clock_zero (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    ∀ᵐ ω ∂(syncCouplingMeasure d β T hp₀),
      ∀ i : Fin d, ⌊(ω.1 i (Icc 0 0)).toNNReal⌋₊ = 0 := by
  let Λ := scheduleIntensityMeasure β T
  have hΛ0 : Λ (Icc 0 0) = 0 := by
    rw [scheduleIntensityMeasure_Icc hT hnn hint le_rfl le_rfl hT, intervalIntegral.integral_same,
      ENNReal.ofReal_zero]
  have hsingle : ∀ᵐ μ ∂Λ.poissonLaw, ⌊(μ (Icc 0 0)).toNNReal⌋₊ = 0 := by
    have hK0_law := (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).hasLaw_natFloor
      measurableSet_Icc (hΛ0 ▸ ENNReal.zero_lt_top)
    have hzero : Λ.poissonLaw {μ : Measure ℝ | ⌊(μ (Icc 0 0)).toNNReal⌋₊ ≠ 0} = 0 := by
      change Λ.poissonLaw ((fun μ ↦ ⌊(μ (Icc 0 0)).toNNReal⌋₊) ⁻¹' ({0} : Set ℕ)ᶜ) = 0
      rw [← Measure.map_apply measurable_natFloor_Icc (measurableSet_singleton 0).compl,
        show (fun μ : Measure ℝ ↦ ⌊(μ (Icc 0 0)).toNNReal⌋₊) =
          fun ω ↦ ⌊((id ω) (Icc 0 0)).toNNReal⌋₊ from rfl, hK0_law.map_eq,
        show (Λ (Icc 0 0)).toNNReal = 0 by rw [hΛ0]; simp,
        TauCeti.Probability.poissonMeasure_zero]
      simp [Measure.dirac_apply']
    rw [ae_iff]; simpa only [Classical.not_not] using hzero
  rw [ae_all_iff]; intro i
  have hmp_i := (measurePreserving_eval (μ := fun _ : Fin d ↦ Λ.poissonLaw) i).comp
    (measurePreserving_fst_sync d β T hp₀)
  exact hmp_i.quasiMeasurePreserving.ae hsingle

omit [DiscreteMeasurableSpace S] in
/-- Almost surely under `syncCouplingMeasure d β T hp₀`, `coupledX 0 ω = ω.2.2.1`. -/
theorem ae_coupledX_zero (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    ∀ᵐ ω ∂(syncCouplingMeasure d β T hp₀), coupledX 0 ω = ω.2.2.1 := by
  filter_upwards [ae_sync_clock_zero d hT hnn hint hp₀] with ω hω
  ext i; exact uniformizedSiteState_of_zero _ _ (hω i)

omit [DiscreteMeasurableSpace S] in
/-- Almost surely under `syncCouplingMeasure d β T hp₀`, `coupledY 0 ω = ω.2.2.2`. -/
theorem ae_coupledY_zero (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    ∀ᵐ ω ∂(syncCouplingMeasure d β T hp₀), coupledY 0 ω = ω.2.2.2 := by
  filter_upwards [ae_sync_clock_zero d hT hnn hint hp₀] with ω hω
  ext i; exact uniformizedSiteState_of_zero _ _ (hω i)

/-- Multi-time finite-dimensional CTMC cylinder law for `coupledX` under
`syncCouplingMeasure d β T hp₀` with transition kernel
`Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T)`. -/
theorem coupledX_fin_time_measureReal_eq [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T) (x : Fin (m + 1) → Fin d → S) :
    (syncCouplingMeasure d β T hp₀).real
        {ω : SyncCouplingSpace S d | ∀ j : Fin (m + 1), coupledX (t j) ω = x j} =
      forwardMarginal (uniformTokGenerator S) d β T p₀ (t 0) (x 0) *
        ∏ j : Fin m, Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T)
          (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ) := by
  have hmp : MeasurePreserving (fun ω : SyncCouplingSpace S d ↦ ((ω.1, ω.2.1), ω.2.2.1))
      (syncCouplingMeasure d β T hp₀)
      (((clockVecLaw d β T).prod (resetVecLaw S d)).prod hp₀.toPMF.toMeasure) := by
    rw [syncCouplingMeasure_def]
    exact ((MeasurePreserving.id _).prod MeasureTheory.measurePreserving_fst).comp
      (MeasureTheory.measurePreserving_prodAssoc (clockVecLaw d β T) (resetVecLaw S d) _).symm
  let E : Set (((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S)) :=
    {r | ∀ j : Fin (m + 1),
      (fun i : Fin d ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) (t j)) = x j}
  have hE_eq : E = ⋂ j : Fin (m + 1),
      (fun r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) ↦
        fun i : Fin d ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) (t j)) ⁻¹' {x j} := by
    ext r; simp [E]
  have hE_meas : MeasurableSet E := hE_eq ▸ MeasurableSet.iInter fun j ↦
    (Measurable.of_eval fun i ↦ (measurable_uniformizedSiteState_prod (t j)).comp
      (by fun_prop : Measurable fun r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) ↦
        (r.1.1 i, r.1.2 i, r.2 i))) (measurableSet_singleton (x j))
  rw [measureReal_def, show {ω : SyncCouplingSpace S d |
      ∀ j : Fin (m + 1), coupledX (t j) ω = x j} =
      (fun ω : SyncCouplingSpace S d ↦ ((ω.1, ω.2.1), ω.2.2.1)) ⁻¹' E from rfl,
    hmp.measure_preimage hE_meas.nullMeasurableSet,
    joint_uniformized_fin_time_eval d hT hnn hint ht_mono ht_mem hp₀ x,
    ENNReal.toReal_ofReal]
  refine mul_nonneg ((isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint
    hp₀ (ht_mem 0).1).nonneg (x 0)) (Finset.prod_nonneg fun j _ ↦ ?_)
  exact (Matrix.isStochasticMatrix_markovEvolution
    (isLocallyIntegrableGenerator_forwardProdGen isMarkovGenerator_uniformTokGenerator d hT hint)
    (ht_mem j.castSucc).1 (ht_mono j.castSucc_le_succ)).1 _ _

/-- Multi-time Markov cylinder property for `coupledX` under `syncCouplingMeasure d β T hp₀` with
transition kernel `Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T)`. -/
theorem coupledX_markov_property [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T) {t_next : ℝ}
    (ht_le : t (Fin.last m) ≤ t_next) (ht_next : t_next ∈ Icc 0 T)
    (C : Set (Fin (m + 1) → Fin d → S)) (u w : Fin d → S) :
    (syncCouplingMeasure d β T hp₀).real {ω |
        (fun j : Fin (m + 1) ↦ coupledX (t j) ω) ∈ C ∧
          coupledX (t (Fin.last m)) ω = u ∧ coupledX t_next ω = w} =
      (syncCouplingMeasure d β T hp₀).real {ω |
          (fun j : Fin (m + 1) ↦ coupledX (t j) ω) ∈ C ∧ coupledX (t (Fin.last m)) ω = u} *
        Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T)
          (t (Fin.last m)) t_next u w :=
  markovCylinder_of_finTime (X := coupledX) (fun r _ ↦ (measurable_coupledX r).aemeasurable)
    (μ₀ := fun r x₀ ↦ forwardMarginal (uniformTokGenerator S) d β T p₀ r x₀)
    (fun _ _ htm hm s ↦ coupledX_fin_time_measureReal_eq d hT hnn hint hp₀ htm hm s)
    ht_mono ht_mem ht_le ht_next C u w

/-- Multi-time finite-dimensional CTMC cylinder law for the stationary trajectory `coupledY` under
`syncCouplingMeasure d β T hp₀`. -/
theorem coupledY_fin_time_measureReal_eq [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T) (y : Fin (m + 1) → Fin d → S) :
    (syncCouplingMeasure d β T hp₀).real
        {ω : SyncCouplingSpace S d | ∀ j : Fin (m + 1), coupledY (t j) ω = y j} =
      uniformBaseDist S d (y 0) *
        ∏ j : Fin m, Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T)
          (t j.castSucc) (t j.succ) (y j.castSucc) (y j.succ) := by
  let hπ := isProbDist_uniformBaseDist S d
  have hmp : MeasurePreserving (fun ω : SyncCouplingSpace S d ↦ ((ω.1, ω.2.1), ω.2.2.2))
      (syncCouplingMeasure d β T hp₀)
      (((clockVecLaw d β T).prod (resetVecLaw S d)).prod hπ.toPMF.toMeasure) := by
    rw [syncCouplingMeasure_def]
    exact ((MeasurePreserving.id _).prod MeasureTheory.measurePreserving_snd).comp
      (MeasureTheory.measurePreserving_prodAssoc (clockVecLaw d β T) (resetVecLaw S d) _).symm
  let E : Set (((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S)) :=
    {r | ∀ j : Fin (m + 1),
      (fun i : Fin d ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) (t j)) = y j}
  have hE_eq : E = ⋂ j : Fin (m + 1),
      (fun r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) ↦
        fun i : Fin d ↦ uniformizedSiteState (r.1.1 i) (r.1.2 i) (r.2 i) (t j)) ⁻¹' {y j} := by
    ext r; simp [E]
  have hE_meas : MeasurableSet E := hE_eq ▸ MeasurableSet.iInter fun j ↦
    (Measurable.of_eval fun i ↦ (measurable_uniformizedSiteState_prod (t j)).comp
      (by fun_prop : Measurable fun r : ((Fin d → Measure ℝ) × (Fin d → ℕ → S)) × (Fin d → S) ↦
        (r.1.1 i, r.1.2 i, r.2 i))) (measurableSet_singleton (y j))
  rw [measureReal_def, show {ω : SyncCouplingSpace S d |
      ∀ j : Fin (m + 1), coupledY (t j) ω = y j} =
      (fun ω : SyncCouplingSpace S d ↦ ((ω.1, ω.2.1), ω.2.2.2)) ⁻¹' E from rfl,
    hmp.measure_preimage hE_meas.nullMeasurableSet,
    joint_uniformized_fin_time_eval d hT hnn hint ht_mono ht_mem hπ y,
    forwardMarginal_uniformBaseDist d hT hnn hint (ht_mem 0).1 (ht_mem 0).2,
    ENNReal.toReal_ofReal]
  refine mul_nonneg (hπ.nonneg (y 0)) (Finset.prod_nonneg fun j _ ↦ ?_)
  exact (Matrix.isStochasticMatrix_markovEvolution
    (isLocallyIntegrableGenerator_forwardProdGen isMarkovGenerator_uniformTokGenerator d hT hint)
    (ht_mem j.castSucc).1 (ht_mono j.castSucc_le_succ)).1 _ _

/-- Multi-time Markov cylinder property for the stationary trajectory `coupledY` under
`syncCouplingMeasure d β T hp₀`. -/
theorem coupledY_markov_property [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T) {t_next : ℝ}
    (ht_le : t (Fin.last m) ≤ t_next) (ht_next : t_next ∈ Icc 0 T)
    (C : Set (Fin (m + 1) → Fin d → S)) (u w : Fin d → S) :
    (syncCouplingMeasure d β T hp₀).real {ω |
        (fun j : Fin (m + 1) ↦ coupledY (t j) ω) ∈ C ∧
          coupledY (t (Fin.last m)) ω = u ∧ coupledY t_next ω = w} =
      (syncCouplingMeasure d β T hp₀).real {ω |
          (fun j : Fin (m + 1) ↦ coupledY (t j) ω) ∈ C ∧ coupledY (t (Fin.last m)) ω = u} *
        Matrix.markovEvolution (forwardProdGen (uniformTokGenerator S) d β T)
          (t (Fin.last m)) t_next u w :=
  markovCylinder_of_finTime (X := coupledY) (fun r _ ↦ (measurable_coupledY r).aemeasurable)
    (μ₀ := fun _ y₀ ↦ uniformBaseDist S d y₀)
    (fun _ _ htm hm s ↦ coupledY_fin_time_measureReal_eq d hT hnn hint hp₀ htm hm s)
    ht_mono ht_mem ht_le ht_next C u w

/-- Pushing `syncCouplingMeasure d β T hp₀` forward by `ω ↦ (coupledX T ω, coupledY T ω)` yields
an explicit `TauCeti.IsCoupling` between `p_T` and `uniformBaseDist S d`. -/
theorem isCoupling_map_coupledXY [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    TauCeti.IsCoupling
      ((syncCouplingMeasure d β T hp₀).map fun ω ↦ (coupledX T ω, coupledY T ω))
      (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hp₀
        hT).toPMF.toMeasure (isProbDist_uniformBaseDist S d).toPMF.toMeasure := by
  have hmXY := (measurable_coupledX (S := S) (d := d) T).prodMk (measurable_coupledY T)
  exact ⟨by rw [Measure.fst, Measure.map_map measurable_fst hmXY]; exact (hasLaw_coupledX d hT hnn
    hint hp₀ ⟨hT, le_rfl⟩).map_eq, by rw [Measure.snd, Measure.map_map measurable_snd hmXY]; exact
    (hasLaw_coupledY d hT hnn hint hp₀ ⟨hT, le_rfl⟩).map_eq⟩

end MarginalVerification

section PriorMismatchBounds

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

private theorem tvDistVec_forwardMarginal_uniform_le_of_sync (d : ℕ) {β : ℝ → ℝ} {T B : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀)
    (hB : ∀ [MeasurableSpace S],
      (syncCouplingMeasure d β T hp₀).real {ω | coupledX T ω ≠ coupledY T ω} ≤ B) :
    tvDistVec (forwardMarginal (uniformTokGenerator S) d β T p₀ T) (uniformBaseDist S d) ≤ B := by
  have h : ∀ (mS : MeasurableSpace S) (_ : @DiscreteMeasurableSpace S mS),
      tvDistVec (forwardMarginal (uniformTokGenerator S) d β T p₀ T) (uniformBaseDist S d) ≤ B :=
    fun _ _ ↦ (tvDistVec_le_of_hasLaw
      (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hp₀ hT)
      (isProbDist_uniformBaseDist S d) (hasLaw_coupledX d hT hnn hint hp₀ ⟨hT, le_rfl⟩)
      (hasLaw_coupledY d hT hnn hint hp₀ ⟨hT, le_rfl⟩)).trans hB
  exact h ⊤ (@DiscreteMeasurableSpace.mk S ⊤ fun _ ↦ trivial)

/-- Vocabulary-size-independent total-variation prior mismatch bound under the uniform rate:
`tvDistVec (p_T) (π^{⊗ d}) ≤ d * exp (-∫_0^T β(s) ds)`. -/
theorem tvDistVec_forwardMarginal_uniform_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    tvDistVec (forwardMarginal (uniformTokGenerator S) d β T p₀ T) (uniformBaseDist S d) ≤
      (d : ℝ) * Real.exp (-∫ s in (0 : ℝ)..T, β s) :=
  tvDistVec_forwardMarginal_uniform_le_of_sync d hT hnn hint hp₀
    (measureReal_coupledX_ne_coupledY_le d hT hnn hint hp₀)

/-- Consequently, `tvDistVec (p_T) (π^{⊗ d}) ≤ ε` whenever `0 < ε` and
`log (d / ε) ≤ ∫_0^T β(s) ds`, with no dependence on the vocabulary size `|S|`. -/
theorem tvDistVec_forwardMarginal_uniform_le_of_log_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε : 0 < ε)
    (hlog : Real.log ((d : ℝ) / ε) ≤ ∫ s in (0 : ℝ)..T, β s) :
    tvDistVec (forwardMarginal (uniformTokGenerator S) d β T p₀ T) (uniformBaseDist S d) ≤ ε := by
  refine (tvDistVec_forwardMarginal_uniform_le d hT hnn hint hp₀).trans ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hε.le]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hexp : Real.exp (-∫ s in (0 : ℝ)..T, β s) ≤ ε / d :=
      (Real.exp_le_exp.mpr (neg_le_neg hlog)).trans_eq
        (by rw [← Real.log_inv, inv_div, Real.exp_log (div_pos hε hd_pos)])
    exact (mul_le_mul_of_nonneg_left hexp hd_pos.le).trans_eq (mul_div_cancel₀ ε hd_pos.ne')

/-- Tighter strong-stationary-time bound `tvDistVec (p_T) (π^{⊗ d}) ≤ 1 - (1 - ρ_T) ^ d`
obtained from joint coalescence across all `d` independent coordinates. -/
theorem tvDistVec_forwardMarginal_uniform_le_one_sub_pow (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : IsProbDist p₀) :
    tvDistVec (forwardMarginal (uniformTokGenerator S) d β T p₀ T) (uniformBaseDist S d) ≤
      1 - (1 - Real.exp (-∫ s in (0 : ℝ)..T, β s)) ^ d :=
  tvDistVec_forwardMarginal_uniform_le_of_sync d hT hnn hint hp₀
    (measureReal_coupledX_ne_coupledY_le_one_sub_pow d hT hnn hint hp₀)

end PriorMismatchBounds

end SynchronousCoupling

end Papers.arxiv_2605_17232
