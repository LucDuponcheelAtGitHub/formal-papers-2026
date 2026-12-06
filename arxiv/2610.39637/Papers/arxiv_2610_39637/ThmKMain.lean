module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_39637.Defs
public import Papers.arxiv_2610_39637.ThmKCriterion

/-!
# Level-by-Level Cube Induction and Main Sumset Theorem (`arXiv:2610.39637v1`, Section 2)

This module completes the unconditional formalization of Section 2 (`sections/thmK.tex`) and the
Main Theorem of Section 1 (`sections/intro.tex`) of Shisheng Li and Yong Su, *Solutions to several
problems on infinite sumset configurations* (`arXiv:2610.39637v1`), under standard Lean axioms:

* Graph-measure Kronecker map (`isAbelianKroneckerMap_graph`), re-based generic pairs
  (`exists_rebased_pairs`), and codimension-`1` face-support preservation (`face_support`).
* The level-by-level cube-datum induction step (`prop_step`) and iterated
  cube-datum existence (`exists_isCubeDatum`).
* Unconditional ergodic Furstenberg correspondence (`thm_corr`).
* The main `k`-fold infinite sumset theorem in countably infinite abelian groups
  (`thm_k_main`, `thm_k_main_pairwiseDisjoint`, `thm_k_main_finSumset`, `thm_k_two_sumset`,
  `\label{K:thm:main}` and `sections/intro.tex` Main Theorem).
* Specialization to `A ⊆ ℕ_{≥ 1}` (`thm_k_nat`), finite-group sharpness
  (`eventually_folnerSeq_eq_univ_of_finite`, `upperBanachDensity_pos_of_nonempty_finite`,
  `rem_finite_sharpness`, `rem_finite_zmod2_counterexample`), and an
  intended-domain non-vacuity witness on `2ℤ ⊆ ℤ` (`thm_k_even_int_witness`).

## Main declarations

* `Papers.arxiv_2610_39637.finSumset`: `k`-fold pointwise sumset `{∑ i, b i | ∀ i, b i ∈ B i}`.
* `Papers.arxiv_2610_39637.isAbelianKroneckerMap_graph`: `Prod.snd` is an abelian Kronecker map
  for `graphMeasure μ κ`.
* `Papers.arxiv_2610_39637.exists_rebased_pairs`, `Papers.arxiv_2610_39637.face_support`:
  Steps 1–2 and Step 4 of the level-by-level induction.
* `Papers.arxiv_2610_39637.prop_step`, `Papers.arxiv_2610_39637.exists_isCubeDatum`:
  cube-datum induction step and `n`-fold iteration.
* `Papers.arxiv_2610_39637.thm_corr`: unconditional Furstenberg correspondence theorem.
* `Papers.arxiv_2610_39637.thm_k_main`,
  `Papers.arxiv_2610_39637.thm_k_main_pairwiseDisjoint`,
  `Papers.arxiv_2610_39637.thm_k_main_finSumset`,
  `Papers.arxiv_2610_39637.thm_k_two_sumset`,
  `Papers.arxiv_2610_39637.thm_k_nat`: unconditional main `k`-fold infinite sumset theorems.
* `Papers.arxiv_2610_39637.eventually_folnerSeq_eq_univ_of_finite`,
  `Papers.arxiv_2610_39637.upperBanachDensity_pos_of_nonempty_finite`,
  `Papers.arxiv_2610_39637.rem_finite_sharpness`,
  `Papers.arxiv_2610_39637.rem_finite_zmod2_counterexample`,
  `Papers.arxiv_2610_39637.thm_k_even_int_witness`: sharpness and non-vacuity witnesses.

## Source correspondence

* `sections/intro.tex` (lines 16–20): Main Theorem (`thm_k_main`).
* `sections/thmK.tex`:
  * Main Theorem `\label{K:thm:main}` (lines 41–48): `thm_k_main`,
    `thm_k_main_pairwiseDisjoint`, `thm_k_main_finSumset`, `thm_k_two_sumset`.
  * Remark `\label{K:rem:finite}` (lines 50–57): `eventually_folnerSeq_eq_univ_of_finite`,
    `upperBanachDensity_pos_of_nonempty_finite`, `rem_finite_sharpness`,
    `rem_finite_zmod2_counterexample`.
  * Remark `\label{K:rem:N}` (lines 86–97): `thm_k_nat`.
  * Theorem `\label{K:thm:corr}` (lines 440–446): `thm_corr`.
  * Proposition `\label{K:prop:step}` (lines 1089–1189): `isAbelianKroneckerMap_graph`,
    `exists_rebased_pairs`, `face_support`, `prop_step`, `exists_isCubeDatum`.
  * Proof of `\label{K:thm:main}` (lines 1192–1208): `thm_k_main_pairwiseDisjoint`, `thm_k_main`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Iterated `k`-fold sumset `finSumset` and bridges to pointwise addition -/

section FinSumset

/-- The `k`-fold pointwise sumset `B₀ + ⋯ + B_{k-1} = {∑ i, b i | ∀ i, b i ∈ B i}` of a tuple
`B : Fin k → Set α` in an additive commutative monoid. -/
def finSumset {α : Type*} [AddCommMonoid α] {k : ℕ} (B : Fin k → Set α) : Set α :=
  {x : α | ∃ b : Fin k → α, (∀ i, b i ∈ B i) ∧ ∑ i, b i = x}

lemma finSumset_def {α : Type*} [AddCommMonoid α] {k : ℕ} (B : Fin k → Set α) :
    finSumset B = {x : α | ∃ b : Fin k → α, (∀ i, b i ∈ B i) ∧ ∑ i, b i = x} := by
  rfl

@[simp]
lemma mem_finSumset_iff {α : Type*} [AddCommMonoid α] {k : ℕ} {B : Fin k → Set α} {x : α} :
    x ∈ finSumset B ↔ ∃ b : Fin k → α, (∀ i, b i ∈ B i) ∧ ∑ i, b i = x := by
  rfl

/-- Equivalence between `finSumset B` and the subtype-indexed sumset
`{x | ∃ b : ∀ i, B i, ∑ i, (b i : α) = x}`. -/
theorem finSumset_eq_subtype_sum {α : Type*} [AddCommMonoid α] {k : ℕ} (B : Fin k → Set α) :
    finSumset B = {x : α | ∃ b : ∀ i, B i, ∑ i, (b i : α) = x} := by
  ext x
  simp only [mem_finSumset_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨b, hb, hx⟩ ↦ ⟨fun i ↦ ⟨b i, hb i⟩, hx⟩,
    fun ⟨b, hx⟩ ↦ ⟨fun i ↦ (b i).1, fun i ↦ (b i).2, hx⟩⟩

/-- Recursive unfolding `finSumset B = finSumset (Fin.init B) + B (Fin.last m)` for `k = m + 1`. -/
theorem finSumset_succ_eq_add {α : Type*} [AddCommMonoid α] {m : ℕ} (B : Fin (m + 1) → Set α) :
    finSumset B = finSumset (Fin.init B) + B (Fin.last m) := by
  ext x
  simp only [mem_finSumset_iff, Set.mem_add]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨∑ i : Fin m, b i.castSucc, ⟨Fin.init b, fun i ↦ hb i.castSucc, rfl⟩,
      b (Fin.last m), hb (Fin.last m), (Fin.sum_univ_castSucc b).symm⟩
  · rintro ⟨y, ⟨b₀, hb₀, rfl⟩, z, hz, rfl⟩
    refine ⟨Fin.snoc b₀ z, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simpa only [Fin.snoc_last] using hz
      · intro j
        simpa only [Fin.snoc_castSucc, Fin.init] using hb₀ j
    · simp [Fin.sum_univ_castSucc]

/-- For `k = 2`, `finSumset ![B, C]` coincides with `sumset B C`. -/
theorem finSumset_two_eq_sumset {α : Type*} [AddCommMonoid α] (B C : Set α) :
    finSumset ![B, C] = sumset B C := by
  ext x
  simp only [mem_finSumset_iff, mem_sumset_iff, Fin.sum_univ_two, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨b, ⟨hb0, hb1⟩, hx⟩ ↦ ⟨b 0, hb0, b 1, hb1, hx.symm⟩,
    fun ⟨b0, hb0, b1, hb1, hx⟩ ↦ ⟨![b0, b1], ⟨hb0, hb1⟩, hx.symm⟩⟩

/-- For `k = 2`, `finSumset ![B, C]` coincides with Mathlib's pointwise sumset `B + C`. -/
theorem finSumset_two_eq_add {α : Type*} [AddCommMonoid α] (B C : Set α) :
    finSumset ![B, C] = B + C := by
  rw [finSumset_two_eq_sumset, sumset_eq_add]

end FinSumset

/-! ### 2. Graph-measure Kronecker map, re-based generic pairs, and face support -/

section GraphAndStepHelpers

private lemma continuousConstVAdd_prod {Γ A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [VAdd Γ A] [VAdd Γ B] [ContinuousConstVAdd Γ A] [ContinuousConstVAdd Γ B] :
    ContinuousConstVAdd Γ (A × B) :=
  ⟨fun γ ↦ ((continuous_const_vadd γ).comp continuous_fst).prodMk
    ((continuous_const_vadd γ).comp continuous_snd)⟩

private lemma vaddInvariantMeasure_graphMeasure {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α} (hκ : Measurable κ)
    (hκe : ∀ γ : Γ, ∀ᵐ y ∂μ, κ (γ +ᵥ y) = κ y + abelianKroneckerHom α γ) :
    VAddInvariantMeasure Γ (Y × AbelianKroneckerGroup α) (graphMeasure μ κ) := by
  refine ⟨fun γ s hs ↦ ?_⟩
  have hemb : Measurable fun y : Y ↦ (y, κ y) := measurable_id'.prodMk hκ
  rw [graphMeasure_def, Measure.map_apply hemb (hs.preimage (measurable_const_vadd γ)),
    Measure.map_apply hemb hs]
  have hae : (fun y ↦ (y, κ y)) ⁻¹' ((γ +ᵥ ·) ⁻¹' s) =ᵐ[μ]
      (γ +ᵥ ·) ⁻¹' ((fun y ↦ (y, κ y)) ⁻¹' s) := by
    refine (hκe γ).mono fun y hy ↦ ?_
    change ((γ +ᵥ y, abelianKroneckerHom α γ + κ y) ∈ s) ↔ ((γ +ᵥ y, κ (γ +ᵥ y)) ∈ s)
    rw [hy, add_comm]
  rw [measure_congr hae]
  exact VAddInvariantMeasure.measure_preimage_vadd (μ := μ) γ (hemb hs)

/-- First-coordinate marginal of `graphMeasure μ κ` equals `μ`. -/
theorem graphMeasure_map_fst {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    {α : Γ →+ CountableTorus} (μ : Measure Y) {κ : Y → AbelianKroneckerGroup α}
    (hκ : Measurable κ) :
    (graphMeasure μ κ).map Prod.fst = μ := by
  rw [graphMeasure_def, Measure.map_map measurable_fst (measurable_id'.prodMk hκ)]
  exact Measure.map_id

/-- Second-coordinate marginal of `graphMeasure μ κ` equals `μ.map κ`. -/
theorem graphMeasure_map_snd {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    {α : Γ →+ CountableTorus} (μ : Measure Y) {κ : Y → AbelianKroneckerGroup α}
    (hκ : Measurable κ) :
    (graphMeasure μ κ).map Prod.snd = μ.map κ := by
  rw [graphMeasure_def, Measure.map_map measurable_snd (measurable_id'.prodMk hκ)]
  rfl

/-- `graphMeasure μ κ` concentrates on the graph `{p | p.2 = κ p.1}`. -/
theorem ae_graphMeasure {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    {α : Γ →+ CountableTorus} (μ : Measure Y) {κ : Y → AbelianKroneckerGroup α}
    (hκ : Measurable κ) :
    ∀ᵐ p ∂graphMeasure μ κ, p.2 = κ p.1 := by
  have hm : MeasurableSet {p : Y × AbelianKroneckerGroup α | p.2 = κ p.1} :=
    measurableSet_eq_fun measurable_snd (hκ.comp measurable_fst)
  rw [graphMeasure_def, ae_map_iff (measurable_id'.prodMk hκ).aemeasurable hm]
  exact .of_forall fun _ ↦ rfl

/-- Step 1 of `\label{K:prop:step}`: if `κ : Y → AbelianKroneckerGroup α` is an abelian Kronecker
map for `(Y, μ)`, then `Prod.snd` is a continuous everywhere-equivariant abelian Kronecker map for
`graphMeasure μ κ`. -/
theorem isAbelianKroneckerMap_graph {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) :
    IsAbelianKroneckerMap (graphMeasure μ κ) α Prod.snd where
  measurable := measurable_snd
  map_eq := by rw [graphMeasure_map_snd μ hκ.measurable, hκ.map_eq]
  ae_equivariant γ := .of_forall fun p ↦ by
    simp [Prod.vadd_def, vadd_abelianKroneckerGroup, add_comm]
  eigen := by
    intro h hh ⟨ψ, heig⟩
    set ρ := graphMeasure μ κ with hρ
    have _ : IsProbabilityMeasure ρ := isProbabilityMeasure_graphMeasure hκ.measurable
    have _ : VAddInvariantMeasure Γ (Y × AbelianKroneckerGroup α) ρ :=
      vaddInvariantMeasure_graphMeasure hκ.measurable hκ.ae_equivariant
    have hemb : Measurable fun y : Y ↦ (y, κ y) := measurable_id'.prodMk hκ.measurable
    have hh_aem : AEMeasurable h ρ := hh.aestronglyMeasurable.aemeasurable
    let h₁ : Y × AbelianKroneckerGroup α → ℂ := hh_aem.mk h
    have hh₁m : Measurable h₁ := hh_aem.measurable_mk
    have hh₁eq : h =ᵐ[ρ] h₁ := hh_aem.ae_eq_mk
    have heig₁ : ∀ γ : Γ, (fun p ↦ h₁ (γ +ᵥ p)) =ᵐ[ρ] fun p ↦ ψ γ * h₁ p := fun γ ↦ by
      have hsh : (fun p ↦ h (γ +ᵥ p)) =ᵐ[ρ] fun p ↦ h₁ (γ +ᵥ p) :=
        (measurePreserving_vadd γ ρ).quasiMeasurePreserving.ae hh₁eq
      filter_upwards [hsh.symm, heig γ, hh₁eq] with p hp1 hp2 hp3
      rw [hp1, hp2, hp3]
    let h₀ : Y → ℂ := fun y ↦ h₁ (y, κ y)
    have hh₀ : MemLp h₀ 2 μ := by
      have hh₁_lp : MemLp h₁ 2 ρ := hh.ae_eq hh₁eq
      rw [hρ, graphMeasure_def] at hh₁_lp
      exact (memLp_map_measure_iff hh₁m.aestronglyMeasurable hemb.aemeasurable).mp hh₁_lp
    have heig₀ : ∀ γ : Γ, (fun y ↦ h₀ (γ +ᵥ y)) =ᵐ[μ] fun y ↦ ψ γ * h₀ y := fun γ ↦ by
      have hm_eq : MeasurableSet {p : Y × AbelianKroneckerGroup α | h₁ (γ +ᵥ p) = ψ γ * h₁ p} :=
        measurableSet_eq_fun (hh₁m.comp (measurable_const_vadd γ)) (measurable_const.mul hh₁m)
      have hae_pull : ∀ᵐ y ∂μ, h₁ (γ +ᵥ (y, κ y)) = ψ γ * h₁ (y, κ y) := by
        have he1 : ∀ᵐ p ∂ρ, h₁ (γ +ᵥ p) = ψ γ * h₁ p := heig₁ γ
        rwa [hρ, graphMeasure_def, ae_map_iff hemb.aemeasurable hm_eq] at he1
      filter_upwards [hκ.ae_equivariant γ, hae_pull] with y hy1 hy2
      change h₁ (γ +ᵥ y, κ (γ +ᵥ y)) = ψ γ * h₁ (y, κ y)
      rw [hy1, add_comm]
      exact hy2
    obtain ⟨g, hgm, hg_eq⟩ := hκ.eigen h₀ hh₀ ⟨ψ, heig₀⟩
    have hh₁_g : h₁ =ᵐ[ρ] g ∘ Prod.snd := by
      have hm_eq : MeasurableSet {p : Y × AbelianKroneckerGroup α | h₁ p = g p.2} :=
        measurableSet_eq_fun hh₁m (hgm.comp measurable_snd)
      rw [hρ, graphMeasure_def]
      exact (ae_map_iff hemb.aemeasurable hm_eq).mpr hg_eq
    exact ⟨g, hgm, hh₁eq.trans hh₁_g⟩

/-- Steps 1 and 2 of Proposition `\label{K:prop:step}`: re-basing `(w, lam, Ψ)` along `κ` and
applying the generic-pairs theorem (`lem_pairs_ae`) on `graphMeasure lam κ` produces `d ∈ K`, a
Følner sequence `Ψ'` with `(w, d) ∈ gen(graphMeasure lam κ, Ψ')`, and a subsequence `Ψ' ∘ φ` along
which `(w, x)` is generic for `relativeProduct lam κ (κ x - d)` for `lam`-almost every `x`. -/
theorem exists_rebased_pairs {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y] {α : Γ →+ CountableTorus}
    {lam : Measure Y} [IsProbabilityMeasure lam] [ErgodicVAdd Γ Y lam]
    {Ψ : ℕ → Finset Γ} {w : Y} (hw : IsFolnerGeneric lam Ψ w)
    {κ : Y → AbelianKroneckerGroup α} (hκ : IsAbelianKroneckerMap lam α κ) :
    ∃ (d : AbelianKroneckerGroup α) (Ψ' : ℕ → Finset Γ) (φ : ℕ → ℕ),
      AddCommGroup.IsFolnerSeq Ψ' ∧ StrictMono φ ∧
        IsFolnerGeneric (graphMeasure lam κ) Ψ' (w, d) ∧
        ∀ᵐ x ∂lam, IsFolnerGeneric (relativeProduct lam κ (κ x - d)) (Ψ' ∘ φ) (w, x) := by
  have hsupp_orb : lam.support ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ w) :=
    support_subset_closure_orbit_of_isFolnerGeneric hw
  obtain ⟨d, Ψ', hΨ', hgen_wd⟩ :=
    lem_rebase_of_support_subset hsupp_orb hκ.measurable hκ.ae_equivariant
  set lamHat := graphMeasure lam κ with hlamHat
  have _ : ContinuousConstVAdd Γ (Y × AbelianKroneckerGroup α) := continuousConstVAdd_prod
  have _ : IsProbabilityMeasure lamHat := isProbabilityMeasure_graphMeasure hκ.measurable
  have _ : ErgodicVAdd Γ (Y × AbelianKroneckerGroup α) lamHat :=
    ergodicVAdd_graphMeasure hκ.measurable hκ.ae_equivariant
  have hπ : IsAbelianKroneckerMap lamHat α Prod.snd := isAbelianKroneckerMap_graph hκ
  obtain ⟨φ, hφ, hae_hat⟩ := lem_pairs_ae (μ := lamHat) (π := Prod.snd) continuous_snd
    (fun γ p ↦ by simp [Prod.vadd_def, vadd_abelianKroneckerGroup, add_comm])
    hπ hΨ' hgen_wd
  have hpr : IsFactorMap (Γ := Γ) lamHat lam Prod.fst :=
    IsFactorMap.of_equivariant measurable_fst (fun _ _ ↦ rfl)
      (graphMeasure_map_fst lam hκ.measurable)
  have hc0 : ∀ᵐ p ∂lamHat, κ p.1 = id p.2 + 0 := by
    filter_upwards [ae_graphMeasure lam hκ.measurable] with p hp
    simp [hp]
  have hmap_rel : ∀ s : AbelianKroneckerGroup α,
      (relativeProduct lamHat Prod.snd s).map (Prod.map Prod.fst Prod.fst) =
        relativeProduct lam κ s := fun s ↦
    hpr.map_relativeProduct (isRotationFactor_of_isAbelianKroneckerMap hπ) hκ isFactorHom_id hc0 s
  have hae_x : ∀ᵐ x ∂lam,
      IsFolnerGeneric (relativeProduct lamHat Prod.snd (κ x - d)) (Ψ' ∘ φ) ((w, d), (x, κ x)) := by
    have hpull : ∀ᵐ q ∂lam.map (fun y ↦ (y, κ y)),
        IsFolnerGeneric (relativeProduct lamHat Prod.snd (q.2 - d)) (Ψ' ∘ φ) ((w, d), q) := by
      rwa [← graphMeasure_def, ← hlamHat]
    exact ae_of_ae_map (measurable_id'.prodMk hκ.measurable).aemeasurable hpull
  refine ⟨d, Ψ', φ, hΨ', hφ, hgen_wd, hae_x.mono fun x hx ↦ ?_⟩
  have hcont_pr : Continuous (Prod.map (Prod.fst : Y × AbelianKroneckerGroup α → Y)
      (Prod.fst : Y × AbelianKroneckerGroup α → Y)) :=
    continuous_fst.prodMap continuous_fst
  have hgen_pr := isFolnerGeneric_map_continuous hx hcont_pr fun _ ↦ rfl
  rwa [hmap_rel (κ x - d)] at hgen_pr

/-- Step 3 (`(D3)`, `i ≤ m`) and Step 4 (`(D4)`, `i ≤ m`) of Proposition `\label{K:prop:step}`: for
continuous equivariant maps `L U : Y → Z` with `lam.map L = lam.map U` and
`U w ∈ (lam.map U).support`, `(L × L)_* J^lam_s = (U × U)_* J^lam_s` for all `s` and
`(U w, U x) ∈ ((U × U)_* J^lam_{κ x - d}).support` for `lam`-almost every `x`. -/
theorem face_support {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [AddAction Γ Z] [ContinuousConstVAdd Γ Z]
    {α : Γ →+ CountableTorus} {lam : Measure Y} [IsProbabilityMeasure lam] [ErgodicVAdd Γ Y lam]
    {L U : Y → Z} (hLc : Continuous L) (hUc : Continuous U)
    (hLe : ∀ (γ : Γ) (y : Y), L (γ +ᵥ y) = γ +ᵥ L y)
    (hUe : ∀ (γ : Γ) (y : Y), U (γ +ᵥ y) = γ +ᵥ U y)
    (hface : lam.map L = lam.map U) {w : Y} (hU_supp : U w ∈ (lam.map U).support)
    {κ : Y → AbelianKroneckerGroup α} (hκ : IsAbelianKroneckerMap lam α κ)
    {Ψ' : ℕ → Finset Γ} {d : AbelianKroneckerGroup α}
    (hgen_wd : IsFolnerGeneric (graphMeasure lam κ) Ψ' (w, d)) :
    (∀ s : AbelianKroneckerGroup α,
      (relativeProduct lam κ s).map (Prod.map L L) =
        (relativeProduct lam κ s).map (Prod.map U U)) ∧
      (∀ᵐ x ∂lam,
        (U w, U x) ∈ ((relativeProduct lam κ (κ x - d)).map (Prod.map U U)).support) := by
  set ν := lam.map U with hν_def
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [hν_def, Measure.map_apply hUc.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have _ : ErgodicVAdd Γ Z ν := ErgodicVAdd.map hUc.measurable hUe
  obtain ⟨α', ι, hι⟩ := exists_isAbelianKroneckerMap (Γ := Γ) ν
  have hκR := isRotationFactor_of_isAbelianKroneckerMap hκ
  have hιR := isRotationFactor_of_isAbelianKroneckerMap hι
  have hUf : IsFactorMap (Γ := Γ) lam ν U := IsFactorMap.of_equivariant hUc.measurable hUe rfl
  have hLf : IsFactorMap (Γ := Γ) lam ν L := IsFactorMap.of_equivariant hLc.measurable hLe hface
  obtain ⟨χ, hχ⟩ := hUf.exists_isFactorHom hκ hιR
  obtain ⟨cU, hcU⟩ := hUf.exists_affine hκR hιR hχ
  obtain ⟨cL, hcL⟩ := hLf.exists_affine hκR hιR hχ
  have hU_rel : ∀ s, (relativeProduct lam κ s).map (Prod.map U U) = relativeProduct ν ι (χ s) :=
    fun s ↦ hUf.map_relativeProduct hκR hι hχ hcU s
  have hL_rel : ∀ s, (relativeProduct lam κ s).map (Prod.map L L) = relativeProduct ν ι (χ s) :=
    fun s ↦ hLf.map_relativeProduct hκR hι hχ hcL s
  refine ⟨fun s ↦ by rw [hL_rel s, hU_rel s], ?_⟩
  let M : Y × AbelianKroneckerGroup α → Z × AbelianKroneckerGroup α' :=
    fun q ↦ (U q.1, χ q.2 + cU)
  have hMc : Continuous M :=
    (hUc.comp continuous_fst).prodMk ((hχ.continuous.comp continuous_snd).add continuous_const)
  have hMe : ∀ (γ : Γ) (q : Y × AbelianKroneckerGroup α), M (γ +ᵥ q) = γ +ᵥ M q := fun γ q ↦ by
    ext
    · exact hUe γ q.1
    · simp only [M, Prod.vadd_snd, vadd_abelianKroneckerGroup]
      rw [hχ.map_add, hχ.comp_eq γ, add_assoc]
  have hM_map : (graphMeasure lam κ).map M = graphMeasure ν ι := by
    have hemb : Measurable fun y : Y ↦ (y, κ y) := measurable_id'.prodMk hκ.measurable
    rw [graphMeasure_def, Measure.map_map hMc.measurable hemb]
    have hae_eq : (M ∘ fun y ↦ (y, κ y)) =ᵐ[lam] fun y ↦ (U y, ι (U y)) :=
      hcU.mono fun y hy ↦ by simp [M, hy]
    rw [Measure.map_congr hae_eq, graphMeasure_def, hν_def,
      Measure.map_map (measurable_id'.prodMk hι.measurable) hUc.measurable]
    rfl
  have _ : ContinuousConstVAdd Γ (Y × AbelianKroneckerGroup α) := continuousConstVAdd_prod
  have _ : ContinuousConstVAdd Γ (Z × AbelianKroneckerGroup α') := continuousConstVAdd_prod
  have hgen_pθ : IsFolnerGeneric (graphMeasure ν ι) Ψ' (U w, χ d + cU) := by
    have hg := isFolnerGeneric_map_continuous hgen_wd hMc (fun γ ↦ hMe γ (w, d))
    rwa [hM_map] at hg
  have hpθ_supp : (U w, χ d + cU) ∈ (graphMeasure ν ι).support :=
    mem_support_graphMeasure_of_isFolnerGeneric hι.measurable hι.ae_equivariant hgen_pθ hU_supp
  have hae_ps := hιR.ae_mem_support_relativeProduct hpθ_supp
  have hUi_map : lam.map (fun x ↦ (U x, ι (U x))) = graphMeasure ν ι := by
    rw [graphMeasure_def, hν_def,
      Measure.map_map (measurable_id'.prodMk hι.measurable) hUc.measurable]
    rfl
  have hae_pull : ∀ᵐ x ∂lam,
      (U w, U x) ∈ (relativeProduct ν ι (ι (U x) - (χ d + cU))).support := by
    rw [← hUi_map] at hae_ps
    exact ae_of_ae_map (hUc.measurable.prodMk (hι.measurable.comp hUc.measurable)).aemeasurable
      hae_ps
  filter_upwards [hae_pull, hcU] with x hx hcx
  have hdiff : ι (U x) - (χ d + cU) = χ (κ x - d) := by
    rw [hcx, hχ.map_sub]
    abel
  rw [hU_rel (κ x - d), ← hdiff]
  exact hx

end GraphAndStepHelpers

/-! ### 3. Level-by-level cube-datum induction -/

section CubeDatumInduction

/-- Proposition `\label{K:prop:step}` (Induction step): if an `m`-dimensional cube datum exists for
`(X, μ)` and `a ∈ X`, then an `(m + 1)`-dimensional cube datum exists for `(X, μ)` and `a`. -/
theorem prop_step {Γ X : Type*} [AddCommGroup Γ] [Countable Γ]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddAction Γ X] [ContinuousConstVAdd Γ X]
    {μ : Measure X} {a : X} {m : ℕ} {w : CubeSpace X m} {lam : Measure (CubeSpace X m)}
    {Ψ : ℕ → Finset Γ} (hd : IsCubeDatum Γ μ a m w lam Ψ) :
    ∃ (w' : CubeSpace X (m + 1)) (lam' : Measure (CubeSpace X (m + 1))) (Ψ'' : ℕ → Finset Γ),
      IsCubeDatum Γ μ a (m + 1) w' lam' Ψ'' := by
  rcases isCubeDatum_iff.mp hd with ⟨⟨hprob, herg, hΨ, hgen, hbot⟩, hmarg, hface, hsupp⟩
  obtain ⟨α, κ, hκ⟩ := exists_isAbelianKroneckerMap (Γ := Γ) lam
  have hκR := isRotationFactor_of_isAbelianKroneckerMap hκ
  obtain ⟨d, Ψ', φ, hΨ', hφ, hgen_wd, hae_gen⟩ := exists_rebased_pairs hgen hκ
  have hshift_map : lam.map (fun x ↦ κ x - d) = abelianKroneckerHaar α := by
    have heq : (fun x ↦ κ x - d) = (fun z ↦ z + -d) ∘ κ := funext fun x ↦ sub_eq_add_neg (κ x) d
    rw [heq, ← Measure.map_map (measurable_add_const (-d)) hκ.measurable, hκ.map_eq,
      map_add_right_abelianKroneckerHaar]
  have hae_erg : ∀ᵐ x ∂lam,
      ErgodicVAdd Γ (CubeSpace X m × CubeSpace X m) (relativeProduct lam κ (κ x - d)) := by
    have hJc := lem_J_c hκ
    rw [← hshift_map] at hJc
    exact ae_of_ae_map (hκ.measurable.sub_const d).aemeasurable hJc
  have hfaces : ∀ i : Fin m,
      (∀ s : AbelianKroneckerGroup α,
        (relativeProduct lam κ s).map (Prod.map (dimLowerFace i) (dimLowerFace i)) =
          (relativeProduct lam κ s).map (Prod.map (dimUpperFace i) (dimUpperFace i))) ∧
      (∀ᵐ x ∂lam,
        (dimUpperFace i w, dimUpperFace i x) ∈
          ((relativeProduct lam κ (κ x - d)).map
            (Prod.map (dimUpperFace i) (dimUpperFace i))).support) := fun i ↦
    face_support (continuous_dimLowerFace i) (continuous_dimUpperFace i)
      (dimLowerFace_vadd i) (dimUpperFace_vadd i) (hface i) (hsupp i) hκ hgen_wd
  have hae_faces : ∀ᵐ x ∂lam, ∀ i : Fin m,
      (dimUpperFace i w, dimUpperFace i x) ∈
        ((relativeProduct lam κ (κ x - d)).map
          (Prod.map (dimUpperFace i) (dimUpperFace i))).support :=
    eventually_all.mpr fun i ↦ (hfaces i).2
  have hae_all := ((hae_gen.and hae_erg).and Measure.support_mem_ae).and hae_faces
  have _ : (ae lam).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero lam)
  obtain ⟨x, ⟨⟨hgen_wx, herg_wx⟩, hx_supp⟩, hx_faces⟩ := hae_all.exists
  set J := relativeProduct lam κ (κ x - d)
  set w' : CubeSpace X (m + 1) := cubeMerge (w, x)
  set lam' : Measure (CubeSpace X (m + 1)) := J.map cubeMerge
  have _ : ContinuousConstVAdd Γ (CubeSpace X m × CubeSpace X m) := continuousConstVAdd_prod
  have hm_merge : Measurable (cubeMerge (X := X) (m := m)) := continuous_cubeMerge.measurable
  have hprob' : IsProbabilityMeasure lam' :=
    ⟨by rw [Measure.map_apply hm_merge .univ, Set.preimage_univ, measure_univ]⟩
  have herg' : ErgodicVAdd Γ (CubeSpace X (m + 1)) lam' := by
    let _ := herg_wx
    exact ErgodicVAdd.map hm_merge cubeMerge_vadd
  have hgen' : IsFolnerGeneric lam' (Ψ' ∘ φ) w' :=
    isFolnerGeneric_map_continuous hgen_wx continuous_cubeMerge fun γ ↦ cubeMerge_vadd γ (w, x)
  refine ⟨w', lam', Ψ' ∘ φ, isCubeDatum_iff.mpr ⟨⟨hprob', herg', hΨ'.comp hφ, hgen', ?_⟩,
    fun ε ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa [w', cubeMerge_bot] using hbot
  · have hm_ev : Measurable fun y : CubeSpace X (m + 1) ↦ y ε :=
      (continuous_apply (ι := Fin (m + 1) → Bool) (A := fun _ ↦ X) ε).measurable
    rw [Measure.map_map hm_ev hm_merge]
    have hm_init : Measurable fun y : CubeSpace X m ↦ y (Fin.init ε) :=
      (continuous_apply (ι := Fin m → Bool) (A := fun _ ↦ X) (Fin.init ε)).measurable
    by_cases hε : ε (Fin.last m)
    · have hcomp : ((fun y : CubeSpace X (m + 1) ↦ y ε) ∘ cubeMerge) =
          (fun y : CubeSpace X m ↦ y (Fin.init ε)) ∘ Prod.snd := by
        funext p
        simp [cubeMerge_def, hε]
      rw [hcomp, ← Measure.map_map hm_init measurable_snd, hκR.relativeProduct_map_snd,
        hmarg (Fin.init ε)]
    · have hcomp : ((fun y : CubeSpace X (m + 1) ↦ y ε) ∘ cubeMerge) =
          (fun y : CubeSpace X m ↦ y (Fin.init ε)) ∘ Prod.fst := by
        funext p
        simp [cubeMerge_def, hε]
      rw [hcomp, ← Measure.map_map hm_init measurable_fst, hκR.relativeProduct_map_fst,
        hmarg (Fin.init ε)]
  · induction i using Fin.lastCases with
    | last =>
      have hL : (dimLowerFace (Fin.last m) ∘ cubeMerge (X := X)) = Prod.fst := by
        funext p; simp [dimLowerFace_succ, cubeLowerFace_last_cubeMerge]
      have hU : (dimUpperFace (Fin.last m) ∘ cubeMerge (X := X)) = Prod.snd := by
        funext p; simp [dimUpperFace_succ, cubeUpperFace_last_cubeMerge]
      rw [Measure.map_map (continuous_dimLowerFace _).measurable hm_merge,
        Measure.map_map (continuous_dimUpperFace _).measurable hm_merge, hL, hU,
        hκR.relativeProduct_map_fst, hκR.relativeProduct_map_snd]
    | cast j =>
      cases m with
      | zero => exact j.elim0
      | succ k =>
        have hL : (dimLowerFace (Fin.castSucc j) ∘ cubeMerge (X := X)) =
            cubeMerge ∘ Prod.map (dimLowerFace j) (dimLowerFace j) := by
          funext p
          simp only [Function.comp_apply, dimLowerFace_succ, cubeLowerFace_castSucc_cubeMerge]
          rfl
        have hU : (dimUpperFace (Fin.castSucc j) ∘ cubeMerge (X := X)) =
            cubeMerge ∘ Prod.map (dimUpperFace j) (dimUpperFace j) := by
          funext p
          simp only [Function.comp_apply, dimUpperFace_succ, cubeUpperFace_castSucc_cubeMerge]
          rfl
        have hm_merge_k : Measurable (cubeMerge (X := X) (m := k)) :=
          continuous_cubeMerge.measurable
        have hmL : Measurable (Prod.map (dimLowerFace (X := X) j) (dimLowerFace (X := X) j)) :=
          (continuous_dimLowerFace j).measurable.prodMap (continuous_dimLowerFace j).measurable
        have hmU : Measurable (Prod.map (dimUpperFace (X := X) j) (dimUpperFace (X := X) j)) :=
          (continuous_dimUpperFace j).measurable.prodMap (continuous_dimUpperFace j).measurable
        rw [Measure.map_map (continuous_dimLowerFace _).measurable hm_merge,
          Measure.map_map (continuous_dimUpperFace _).measurable hm_merge, hL, hU,
          ← Measure.map_map hm_merge_k hmL, ← Measure.map_map hm_merge_k hmU,
          (hfaces j).1 (κ x - d)]
  · induction i using Fin.lastCases with
    | last =>
      have hU : (dimUpperFace (Fin.last m) ∘ cubeMerge (X := X)) = Prod.snd := by
        funext p; simp [dimUpperFace_succ, cubeUpperFace_last_cubeMerge]
      rw [Measure.map_map (continuous_dimUpperFace _).measurable hm_merge, hU,
        hκR.relativeProduct_map_snd]
      simp only [w', dimUpperFace_succ, cubeUpperFace_last_cubeMerge]
      exact hx_supp
    | cast j =>
      cases m with
      | zero => exact j.elim0
      | succ k =>
        have hU : (dimUpperFace (Fin.castSucc j) ∘ cubeMerge (X := X)) =
            cubeMerge ∘ Prod.map (dimUpperFace j) (dimUpperFace j) := by
          funext p
          simp only [Function.comp_apply, dimUpperFace_succ, cubeUpperFace_castSucc_cubeMerge]
          rfl
        have hm_merge_k : Measurable (cubeMerge (X := X) (m := k)) :=
          continuous_cubeMerge.measurable
        have hmU : Measurable (Prod.map (dimUpperFace (X := X) j) (dimUpperFace (X := X) j)) :=
          (continuous_dimUpperFace j).measurable.prodMap (continuous_dimUpperFace j).measurable
        rw [Measure.map_map (continuous_dimUpperFace _).measurable hm_merge, hU,
          ← Measure.map_map hm_merge_k hmU]
        have hpt : dimUpperFace (Fin.castSucc j) w' =
            cubeMerge (dimUpperFace j w, dimUpperFace j x) := by
          simp [w', dimUpperFace_succ, cubeUpperFace_castSucc_cubeMerge]
        rw [hpt]
        exact image_support_subset_support_map continuous_cubeMerge
          ⟨(dimUpperFace j w, dimUpperFace j x), hx_faces j, rfl⟩

/-- Iterating `prop_step` `n` times from `isCubeDatum_zero` produces an `n`-dimensional cube datum
for every `n : ℕ`. -/
theorem exists_isCubeDatum {Γ X : Type*} [AddCommGroup Γ] [Countable Γ]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddAction Γ X] [ContinuousConstVAdd Γ X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd Γ X μ]
    {Ψ : ℕ → Finset Γ} (hΨ : AddCommGroup.IsFolnerSeq Ψ) {a : X}
    (ha : IsFolnerGeneric μ Ψ a) (n : ℕ) :
    ∃ (w : CubeSpace X n) (lam : Measure (CubeSpace X n)) (Ψ' : ℕ → Finset Γ),
      IsCubeDatum Γ μ a n w lam Ψ' := by
  induction n with
  | zero => exact ⟨emb0 a, μ.map emb0, Ψ, isCubeDatum_zero hΨ ha⟩
  | succ m ih =>
    obtain ⟨w, lam, Ψ', hd⟩ := ih
    exact prop_step hd

end CubeDatumInduction

/-! ### 4. Furstenberg correspondence and Main Theorem -/

section CorrespondenceAndMain

/-- Theorem `\label{K:thm:corr}` (Unconditional ergodic Furstenberg correspondence principle): for
any countable abelian group `Γ`, subset `A ⊆ Γ`, and Følner sequence `Φ` along which the relative
density `folnerRelDensity (Φ N) A` converges to `c > 0`, there exist a compact metric Borel
`Γ`-system `(X, μ)`, an ergodic `Γ`-invariant Borel probability measure `μ`, a clopen set `E ⊆ X`
with `ENNReal.ofReal c ≤ μ E` (in particular `0 < μ E`), a Følner sequence `Ψ`, and a point
`a ∈ gen(μ, Ψ)` with `A = {γ : Γ | γ +ᵥ a ∈ E}`. -/
theorem thm_corr.{u} {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A : Set Γ) (Φ : ℕ → Finset Γ)
    {c : ℝ} (hc : 0 < c) (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (hlim : Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Φ N) A) atTop (𝓝 c)) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction Γ X) (_ : ContinuousConstVAdd Γ X)
      (μ : Measure X) (E : Set X) (Ψ : ℕ → Finset Γ) (a : X),
      IsProbabilityMeasure μ ∧ ErgodicVAdd Γ X μ ∧ IsClopen E ∧ ENNReal.ofReal c ≤ μ E ∧
        0 < μ E ∧ AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric μ Ψ a ∧
        A = {γ : Γ | γ +ᵥ a ∈ E} := by
  obtain ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, hμE, hΨ, hgen, hA⟩ :=
    exists_ergodic_clopen_generic_correspondence Γ A Φ c hΦ hlim
  exact ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, hμE,
    (ENNReal.ofReal_pos.mpr hc).trans_le hμE, hΨ, hgen, hA⟩

/-- Pairwise-disjoint form of Theorem `\label{K:thm:main}`: in every countably infinite abelian
group `Γ`, for every `k ≥ 1` and every `A ⊆ Γ` with `0 < AddCommGroup.upperBanachDensity A`, there
exist `k` pairwise-disjoint infinite subsets `B : Fin k → Set Γ` such that
`finSumset B = B₀ + ⋯ + B_{k-1} ⊆ A`. -/
theorem thm_k_main_pairwiseDisjoint {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
    {k : ℕ} (hk : 1 ≤ k) {A : Set Γ} (hA : 0 < AddCommGroup.upperBanachDensity A) :
    ∃ B : Fin k → Set Γ, (∀ i, (B i).Infinite) ∧ Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      finSumset B ⊆ A := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨Φ, c, hΦ, hc, hlim⟩ := AddCommGroup.exists_isFolnerSeq_tendsto_folnerRelDensity hA
  obtain ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, -, hμE, hΨ, hgen, hA_eq⟩ :=
    thm_corr A Φ hc hΦ hlim
  obtain ⟨w, lam, Ψ', hd⟩ := exists_isCubeDatum hΨ hgen m
  obtain ⟨x, hy_cube, hy0, -, hy1⟩ := prop_criterion hd hE.isOpen hμE
  obtain ⟨B, hB_inf, hB_disj, hB_sum⟩ :=
    lem_cube_sumset_pairwiseDisjoint hy_cube hE.isOpen hy1
  refine ⟨B, hB_inf, hB_disj, ?_⟩
  rintro g ⟨b, hb, rfl⟩
  rw [hA_eq, Set.mem_ofPred_eq, ← hy0]
  exact hB_sum b hb

/-- Main Theorem (`\label{K:thm:main}` and `sections/intro.tex` Main Theorem): in every countably
infinite abelian group `Γ`, for every `k ≥ 1` and every subset `A ⊆ Γ` of strictly positive upper
Banach density, there exist infinite subsets `B₀, ..., B_{k-1} ⊆ Γ` such that
`{∑ i, b i | ∀ i, b i ∈ B i} ⊆ A`. -/
theorem thm_k_main {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
    {k : ℕ} (hk : 1 ≤ k) {A : Set Γ} (hA : 0 < AddCommGroup.upperBanachDensity A) :
    ∃ B : Fin k → Set Γ, (∀ i, (B i).Infinite) ∧
      {x : Γ | ∃ b : ∀ i, B i, ∑ i, (b i : Γ) = x} ⊆ A := by
  obtain ⟨B, hB_inf, -, hB_sum⟩ := thm_k_main_pairwiseDisjoint hk hA
  refine ⟨B, hB_inf, ?_⟩
  rwa [← finSumset_eq_subtype_sum]

/-- `finSumset` form of Theorem `\label{K:thm:main}` (`finSumset B ⊆ A`). -/
theorem thm_k_main_finSumset {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
    {k : ℕ} (hk : 1 ≤ k) {A : Set Γ} (hA : 0 < AddCommGroup.upperBanachDensity A) :
    ∃ B : Fin k → Set Γ, (∀ i, (B i).Infinite) ∧ finSumset B ⊆ A := by
  obtain ⟨B, hB_inf, -, hB_sum⟩ := thm_k_main_pairwiseDisjoint hk hA
  exact ⟨B, hB_inf, hB_sum⟩

/-- Two-summand (`k = 2`) specialization of Theorem `\label{K:thm:main}`: every subset `A` of
positive upper Banach density in a countably infinite abelian group contains `sumset B C = B + C`
for disjoint infinite sets `B, C ⊆ Γ`. -/
theorem thm_k_two_sumset {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
    {A : Set Γ} (hA : 0 < AddCommGroup.upperBanachDensity A) :
    ∃ B C : Set Γ, B.Infinite ∧ C.Infinite ∧ Disjoint B C ∧ sumset B C ⊆ A := by
  obtain ⟨B, hB_inf, hB_disj, hB_sum⟩ := thm_k_main_pairwiseDisjoint (k := 2) (by decide) hA
  refine ⟨B 0, B 1, hB_inf 0, hB_inf 1, hB_disj (by decide), ?_⟩
  rw [← finSumset_two_eq_sumset]
  refine Subset.trans ?_ hB_sum
  rintro x ⟨b, hb, rfl⟩
  refine ⟨b, fun i ↦ ?_, rfl⟩
  fin_cases i
  · exact hb 0
  · exact hb 1

end CorrespondenceAndMain

/-! ### 5. Specialization to `ℕ_{≥ 1}`, finite sharpness, and non-vacuity -/

section IntegersAndFiniteSharpness

private lemma isFolnerSeq_int_Ico (a : ℕ → ℤ) :
    AddCommGroup.IsFolnerSeq (fun n : ℕ ↦ Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ))) := by
  rw [AddCommGroup.isFolnerSeq_iff_card_inter_image]
  refine ⟨fun n ↦ ⟨a n, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩, fun g ↦ ?_⟩
  have hcard : ∀ n : ℕ, (Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ))).card = n + 1 := fun n ↦ by
    rw [Int.card_Ico]
    omega
  have hlow : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (g.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
      ((tendsto_const_div_atTop_nhds_zero_nat (g.natAbs : ℝ)).comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine (eventually_ge_atTop g.natAbs).mono fun n hn ↦ ?_
    set J := Finset.Ico (max (a n) (a n + g))
      (min (a n + ((n + 1 : ℕ) : ℤ)) (a n + ((n + 1 : ℕ) : ℤ) + g))
    have hsub : J ⊆ Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ)) ∩
        (Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ))).image (g + ·) := by
      intro z hz
      rw [Finset.mem_Ico] at hz
      rw [Finset.mem_inter, Finset.mem_Ico, Finset.mem_image]
      refine ⟨⟨(le_max_left _ _).trans hz.1, hz.2.trans_le (min_le_left _ _)⟩, z - g, ?_, by ring⟩
      rw [Finset.mem_Ico]
      have h1 := (le_max_right (a n) (a n + g)).trans hz.1
      have h2 := hz.2.trans_le (min_le_right (a n + ((n + 1 : ℕ) : ℤ))
        (a n + ((n + 1 : ℕ) : ℤ) + g))
      omega
    have hJcard : n + 1 - g.natAbs ≤ J.card := by
      rw [Int.card_Ico]
      omega
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hcard n]
    have hstep : 1 - (g.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ) =
        (((n + 1 - g.natAbs : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), sub_div, div_self hpos.ne']
    rw [hstep]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hJcard.trans (Finset.card_le_card hsub))) hpos.le
  · refine .of_forall fun n ↦ ?_
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hcard n, div_le_one hpos]
    exact Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans_eq (hcard n))

private lemma upperBanachDensityNat_le_upperBanachDensity_int (A : Set ℕ) :
    Dynamics.upperBanachDensityNat A ≤
      AddCommGroup.upperBanachDensity ((Nat.cast : ℕ → ℤ) '' A) := by
  classical
  set Aℤ : Set ℤ := (Nat.cast : ℕ → ℤ) '' A
  choose a ha using fun n : ℕ ↦ Dynamics.exists_intIntervalCount_eq_maxIntIntervalCount Aℤ (n + 1)
  set Φ : ℕ → Finset ℤ := fun n ↦ Finset.Ico (a n) (a n + ((n + 1 : ℕ) : ℤ))
  have hΦ : AddCommGroup.IsFolnerSeq Φ := isFolnerSeq_int_Ico a
  have hrel : ∀ n : ℕ, AddCommGroup.folnerRelDensity (Φ n) Aℤ =
      (Dynamics.maxNatIntervalCount A (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [AddCommGroup.folnerRelDensity_eq_card_filter_div,
      show ((Φ n).filter (· ∈ Aℤ)).card = Dynamics.intIntervalCount Aℤ (a n) (n + 1) from
        (Dynamics.intIntervalCount_def Aℤ (a n) (n + 1)).symm,
      ha n, Dynamics.maxIntIntervalCount_natCast_image, Int.card_Ico]
    congr 2
    omega
  have hlim : Tendsto (fun n : ℕ ↦ AddCommGroup.folnerRelDensity (Φ n) Aℤ) atTop
      (𝓝 (Dynamics.upperBanachDensityNat A)) := by
    simp_rw [hrel]
    exact (Dynamics.tendsto_maxNatIntervalCount_div A).comp (tendsto_add_atTop_nat 1)
  calc Dynamics.upperBanachDensityNat A
      = AddCommGroup.folnerUpperDensity Φ Aℤ :=
        (AddCommGroup.folnerUpperDensity_eq_of_tendsto hlim).symm
    _ ≤ AddCommGroup.upperBanachDensity Aℤ :=
        AddCommGroup.folnerUpperDensity_le_upperBanachDensity hΦ Aℤ

/-- Remark `\label{K:rem:N}` (Specialization to `ℕ_{≥ 1}` without pronilfactors): if `k ≥ 1` and
`A ⊆ posNatSet` satisfies `0 < Dynamics.upperBanachDensityNat A`, there exist `k` pairwise-disjoint
infinite subsets `B₀, ..., B_{k-1} ⊆ posNatSet` such that `finSumset B ⊆ A`. -/
theorem thm_k_nat {k : ℕ} (hk : 1 ≤ k) {A : Set ℕ} (hA_posNat : A ⊆ posNatSet)
    (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ B : Fin k → Set ℕ, (∀ i, B i ⊆ posNatSet) ∧ (∀ i, (B i).Infinite) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ finSumset B ⊆ A := by
  classical
  have hAℤ : 0 < AddCommGroup.upperBanachDensity ((Nat.cast : ℕ → ℤ) '' A) :=
    hA.trans_le (upperBanachDensityNat_le_upperBanachDensity_int A)
  obtain ⟨Bℤ, hBℤ_inf, hBℤ_disj, hBℤ_sum⟩ := thm_k_main_pairwiseDisjoint hk hAℤ
  have hne : ∀ i : Fin k, (Bℤ i).Nonempty := fun i ↦ (hBℤ_inf i).nonempty
  choose b₀ hb₀ using hne
  let C : Fin k → Set ℕ := fun i ↦ {m : ℕ | 1 ≤ m ∧ (m : ℤ) ∈ Bℤ i}
  refine ⟨C, fun i m hm ↦ hm.1, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · set L : ℤ := 1 - ∑ j ∈ Finset.univ.erase i, b₀ j
    have hlow : ∀ z ∈ Bℤ i, L ≤ z := fun z hz ↦ by
      have hmem : ∑ j : Fin k, Function.update b₀ i z j ∈ (Nat.cast : ℕ → ℤ) '' A :=
        hBℤ_sum ⟨Function.update b₀ i z, fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa using hz
          · simpa [hj] using hb₀ j, rfl⟩
      obtain ⟨m, hmA, hm_eq⟩ := hmem
      have hm1 : 1 ≤ m := hA_posNat hmA
      have hsum_eq : ∑ j : Fin k, Function.update b₀ i z j =
          z + ∑ j ∈ Finset.univ.erase i, b₀ j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      omega
    have hfin_nonpos : (Bℤ i ∩ Set.Iic 0).Finite :=
      (Set.finite_Icc L 0).subset fun z hz ↦ ⟨hlow z hz.1, hz.2⟩
    have hpos_inf : (Bℤ i \ (Bℤ i ∩ Set.Iic 0)).Infinite := (hBℤ_inf i).sdiff hfin_nonpos
    have himg_sub : Bℤ i \ (Bℤ i ∩ Set.Iic 0) ⊆ (Nat.cast : ℕ → ℤ) '' C i := by
      intro z ⟨hzB, hz0⟩
      have hz_pos : 0 < z := by
        by_contra hle
        exact hz0 ⟨hzB, not_lt.mp hle⟩
      lift z to ℕ using hz_pos.le
      exact ⟨z, ⟨by omega, hzB⟩, rfl⟩
    exact (hpos_inf.mono himg_sub).of_image _
  · dsimp only
    rw [Set.disjoint_left]
    intro m hmi hmj
    exact Set.disjoint_left.mp (hBℤ_disj hij) hmi.2 hmj.2
  · rintro n ⟨c, hc, rfl⟩
    have hmem : ((∑ i : Fin k, c i : ℕ) : ℤ) ∈ (Nat.cast : ℕ → ℤ) '' A := by
      rw [Nat.cast_sum]
      exact hBℤ_sum ⟨fun i ↦ (c i : ℤ), fun i ↦ (hc i).2, rfl⟩
    obtain ⟨m, hmA, hm_eq⟩ := hmem
    exact (Nat.cast_injective hm_eq) ▸ hmA

/-- Remark `\label{K:rem:finite}` (part 1): in any finite additive commutative group `Γ`, every
Følner sequence `Φ` eventually equals `Finset.univ`. -/
theorem eventually_folnerSeq_eq_univ_of_finite {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    ∀ᶠ N in atTop, Φ N = Finset.univ := by
  classical
  have hc_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) + 1 := by positivity
  have hev_all : ∀ᶠ N in atTop, ∀ g : Γ,
      1 - 1 / ((Fintype.card Γ : ℝ) + 1) <
        ((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) / ((Φ N).card : ℝ) := by
    refine eventually_all.mpr fun g ↦ ?_
    have hlim := (AddCommGroup.isFolnerSeq_iff_card_inter_image.mp hΦ).2 g
    exact hlim.eventually (lt_mem_nhds (by
      have : (0 : ℝ) < 1 / ((Fintype.card Γ : ℝ) + 1) := by positivity
      linarith))
  refine hev_all.mono fun N hN ↦ ?_
  by_contra hne
  have hnot_sub : ¬ (Finset.univ : Finset Γ) ⊆ Φ N := fun hsub ↦
    hne (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
  obtain ⟨x, -, hxN⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨y, hyN⟩ := hΦ.nonempty N
  let g : Γ := x - y
  have hxg : x ∈ (Φ N).image (g + ·) := Finset.mem_image.mpr ⟨y, hyN, by simp [g]⟩
  have hssub : Φ N ∩ (Φ N).image (g + ·) ⊂ (Φ N).image (g + ·) := by
    refine Finset.ssubset_iff_of_subset Finset.inter_subset_right |>.mpr ⟨x, hxg, ?_⟩
    simp [hxN]
  have hcard_img : ((Φ N).image (g + ·)).card = (Φ N).card :=
    Finset.card_image_of_injective _ (add_right_injective g)
  have hlt_card : (Φ N ∩ (Φ N).image (g + ·)).card + 1 ≤ (Φ N).card := by
    have := Finset.card_lt_card hssub
    omega
  have hcard_pos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
  have hcard_le : ((Φ N).card : ℝ) ≤ (Fintype.card Γ : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ (Φ N))
  have hbound : ((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) / ((Φ N).card : ℝ) ≤
      1 - 1 / ((Fintype.card Γ : ℝ) + 1) := by
    have h1_add : ((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) + 1 ≤ ((Φ N).card : ℝ) := by
      exact_mod_cast hlt_card
    have h1 : ((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) ≤ ((Φ N).card : ℝ) - 1 := by linarith
    calc ((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) / ((Φ N).card : ℝ)
        ≤ (((Φ N).card : ℝ) - 1) / ((Φ N).card : ℝ) :=
          div_le_div_of_nonneg_right h1 hcard_pos.le
      _ = 1 - 1 / ((Φ N).card : ℝ) := by rw [sub_div, div_self hcard_pos.ne']
      _ ≤ 1 - 1 / ((Fintype.card Γ : ℝ) + 1) := by
          gcongr
          linarith
  exact not_lt_of_ge hbound (hN g)

/-- Remark `\label{K:rem:finite}` (part 2): in any finite additive commutative group `Γ`, every
nonempty subset `A ⊆ Γ` satisfies `0 < AddCommGroup.upperBanachDensity A`. -/
theorem upperBanachDensity_pos_of_nonempty_finite {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {A : Set Γ} (hA : A.Nonempty) :
    0 < AddCommGroup.upperBanachDensity A := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have _ : Nonempty Γ := ⟨hA.some⟩
  let Φ : ℕ → Finset Γ := fun _ ↦ Finset.univ
  have hΦ : AddCommGroup.IsFolnerSeq Φ := by
    rw [AddCommGroup.isFolnerSeq_iff_card_inter_image]
    refine ⟨fun _ ↦ Finset.univ_nonempty, fun g ↦ ?_⟩
    have himg : (Finset.univ : Finset Γ).image (g + ·) = Finset.univ := by
      ext x
      simp
    have hpos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hconst : (fun _ : ℕ ↦
        (((Finset.univ : Finset Γ) ∩ Finset.univ.image (g + ·)).card : ℝ) /
          ((Finset.univ : Finset Γ).card : ℝ)) = fun _ ↦ (1 : ℝ) := by
      funext _
      rw [himg, Finset.inter_self, Finset.card_univ, div_self hpos.ne']
    rw [hconst]
    exact tendsto_const_nhds
  have hrel : ∀ N : ℕ, AddCommGroup.folnerRelDensity (Φ N) A =
      (A.ncard : ℝ) / (Fintype.card Γ : ℝ) := fun _ ↦ by
    rw [AddCommGroup.folnerRelDensity_def, Finset.coe_univ, Set.inter_univ, Finset.card_univ]
  have hlim : Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Φ N) A) atTop
      (𝓝 ((A.ncard : ℝ) / (Fintype.card Γ : ℝ))) := by
    simp_rw [hrel]
    exact tendsto_const_nhds
  have hncard_pos : 0 < A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr hA
  have hpos : 0 < (A.ncard : ℝ) / (Fintype.card Γ : ℝ) :=
    div_pos (Nat.cast_pos.mpr hncard_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  exact hpos.trans_le ((AddCommGroup.folnerUpperDensity_eq_of_tendsto hlim).symm.trans_le
    (AddCommGroup.folnerUpperDensity_le_upperBanachDensity hΦ A))

/-- Remark `\label{K:rem:finite}` (Sharpness of `[Infinite Γ]`): in any finite additive commutative
group `Γ`, every nonempty subset `A ⊆ Γ` has `0 < AddCommGroup.upperBanachDensity A`, yet for every
`k ≥ 1` no `k`-tuple of infinite subsets `B : Fin k → Set Γ` exists. -/
theorem rem_finite_sharpness {Γ : Type*} [AddCommGroup Γ] [Finite Γ] {k : ℕ} (hk : 1 ≤ k)
    {A : Set Γ} (hA : A.Nonempty) :
    0 < AddCommGroup.upperBanachDensity A ∧
      ¬ ∃ B : Fin k → Set Γ, (∀ i, (B i).Infinite) ∧ finSumset B ⊆ A := by
  refine ⟨upperBanachDensity_pos_of_nonempty_finite hA, ?_⟩
  rintro ⟨B, hB_inf, -⟩
  exact hB_inf ⟨0, hk⟩ (Set.toFinite _)

/-- Concrete finite-group counterexample on `ZMod 2`. -/
theorem rem_finite_zmod2_counterexample {k : ℕ} (hk : 1 ≤ k) :
    0 < AddCommGroup.upperBanachDensity (Set.univ : Set (ZMod 2)) ∧
      ¬ ∃ B : Fin k → Set (ZMod 2), (∀ i, (B i).Infinite) ∧
        finSumset B ⊆ (Set.univ : Set (ZMod 2)) :=
  rem_finite_sharpness hk Set.univ_nonempty

/-- Intended-domain non-vacuity witness on `Γ = ℤ` with `A = 2ℤ`: `2ℤ` is a non-`univ` subset of a
countably infinite abelian group satisfying `AddCommGroup.upperBanachDensity (2ℤ) = 1 / 2 > 0`, and
for every `k ≥ 1` contains a `k`-fold sumset `finSumset B` of pairwise-disjoint infinite subsets of
`ℤ`. -/
theorem thm_k_even_int_witness {k : ℕ} (hk : 1 ≤ k) :
    let A : Set ℤ := (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ)
    A ≠ Set.univ ∧ AddCommGroup.upperBanachDensity A = 1 / 2 ∧
      0 < AddCommGroup.upperBanachDensity A ∧
      ∃ B : Fin k → Set ℤ, (∀ i, (B i).Infinite) ∧ Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
        finSumset B ⊆ A := by
  let H : AddSubgroup ℤ := AddSubgroup.zmultiples 2
  have hH_idx : H.index = 2 := Int.index_zmultiples 2
  have _ : H.FiniteIndex := ⟨by rw [hH_idx]; decide⟩
  have hne_univ : (H : Set ℤ) ≠ Set.univ := by
    intro huniv
    have h1 : (1 : ℤ) ∈ (H : Set ℤ) := huniv ▸ Set.mem_univ 1
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨m, hm⟩ := h1
    rw [zsmul_eq_mul] at hm
    omega
  have hubd : AddCommGroup.upperBanachDensity (H : Set ℤ) = 1 / 2 := by
    have hcoset : ((0 : ℤ) + ·) '' (H : Set ℤ) = (H : Set ℤ) := by ext n; simp
    have hc := AddCommGroup.upperBanachDensity_coset H 0
    rwa [hcoset, hH_idx, Nat.cast_ofNat] at hc
  have hpos : 0 < AddCommGroup.upperBanachDensity (H : Set ℤ) := by linarith
  exact ⟨hne_univ, hubd, hpos, thm_k_main_pairwiseDisjoint hk hpos⟩

end IntegersAndFiniteSharpness

end Papers.arxiv_2610_39637
