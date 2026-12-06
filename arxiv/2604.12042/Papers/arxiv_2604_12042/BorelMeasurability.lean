module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Murphy, "Karhunen Loève Expansions
   of Hilbert Space-Valued Random Elements", arXiv:2604.12042 (v1),
   https://arxiv.org/abs/2604.12042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.PettisDunford
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2604_12042.BochnerExpectation

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# Borel Measurability, Nedoma's Pathology, and Separable Borel Domains

Formalizes the first half of Section 2.5 (`H-valued_functions/Borel-measurable_functions.tex`) and
the image-of-complement characterization of Definition 2.4
(`H-valued_functions/Square_Integrable_Bochner_Functions.tex`) of Trajan Murphy's
*Karhunen Loève Expansions of Hilbert Space-Valued Random Elements* (`arXiv:2604.12042v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_12042.isAESeparablyValued_iff_exists_null_image_compl_isSeparable`:
  equivalence of `MeasureTheory.IsAESeparablyValued` with existence of a measurable null set
  `Ω₀` whose complement has separable image `v '' Ω₀ᶜ`.
- `Papers.arxiv_2604_12042.isWeaklyMeasurable_of_measurable`,
  `Papers.arxiv_2604_12042.isBochnerMeasurable_of_measurable_separableSpace`,
  `Papers.arxiv_2604_12042.memLp_two_of_measurable_separableSpace`: Borel measurability implies
  weak measurability, and on separable spaces implies Bochner measurability and $L^2$ membership
  under finite second moment.
- `Papers.arxiv_2604_12042.nedoma_diagonal_not_measurable_prod`: Nedoma's pathology showing the
  diagonal of $I \times I$ is not product-measurable whenever $\mathfrak{c} < \# I$.
- `Papers.arxiv_2604_12042.lpSingleFst`, `Papers.arxiv_2604_12042.negLpSingleSnd`,
  `Papers.arxiv_2604_12042.measurable_lpSingle_fst`,
  `Papers.arxiv_2604_12042.measurable_neg_lpSingle_snd`,
  `Papers.arxiv_2604_12042.not_measurable_add_lpSingle`,
  `Papers.arxiv_2604_12042.not_measurable_add_lpSingle_real_to_bool`: two Borel measurable maps
  into $\ell^2(I)$ whose sum is not Borel measurable, explicitly witnessed for $I = \mathbb{R}
  \to \mathrm{Bool}$.
- `Papers.arxiv_2604_12042.mk_borel_le_continuum`,
  `Papers.arxiv_2604_12042.isSeparable_range_of_separable_borel_of_ch`,
  `Papers.arxiv_2604_12042.isAESeparablyValued_of_separable_borel_of_ch`: Borel cardinality
  bound $\le \mathfrak{c}$ on second-countable Borel spaces and the Continuum Hypothesis proof of
  essential separable valuedness on separable metric Borel spaces.
- `Papers.arxiv_2604_12042.not_isAESeparablyValued_of_top_sigmaAlgebra`: counterexample showing
  that for an infinite measure (`Measure.count`), `borel Ω ≤ mΩ` allows `mΩ = ⊤` and fails.

## Source correspondence

- `H-valued_functions/Square_Integrable_Bochner_Functions.tex`:
  - Definition 2.4 (Essentially Separably Valued, lines 20–22):
    `isAESeparablyValued_iff_exists_null_image_compl_isSeparable`
- `H-valued_functions/Borel-measurable_functions.tex`:
  - Prose opening (Borel measurable implies weakly measurable, and Bochner/$L^2$ if separable):
    `isWeaklyMeasurable_of_measurable`, `isBochnerMeasurable_of_measurable_separableSpace`,
    `memLp_two_of_measurable_separableSpace`
  - Example 2.1 (two Borel-measurable functions whose sum is not Borel, line 7):
    `nedoma_diagonal_not_measurable_prod`, `lpSingleFst`, `negLpSingleSnd`,
    `measurable_lpSingle_fst`, `measurable_neg_lpSingle_snd`, `not_measurable_add_lpSingle`,
    `continuum_lt_mk_real_to_bool`, `not_measurable_add_lpSingle_real_to_bool`
  - Lemma 2.2 (measurable functions on separable metric spaces are ESV, lines 71–73):
    `mk_borel_le_continuum`, `isSeparable_range_of_separable_borel_of_ch`,
    `isAESeparablyValued_of_separable_borel_of_ch`, `not_isAESeparablyValued_of_top_sigmaAlgebra`

## Formalization notes

Under standing probability-measure assumptions, the set-theoretic cardinal step
$2^{\# I} \le 2^{\aleph_0} \implies \# I \le \aleph_0$ in the proof of Lemma 2.2
(lines 75–77) is made explicit via `Cardinal.ContinuumHypothesis`
(`isAESeparablyValued_of_separable_borel_of_ch` for Borel domains, and Ulam's $\omega_1$-matrix
theorem `isAESeparablyValued_of_separable_of_ch` in `Papers.arxiv_2604_12042.TightMeasures` for
finite measures on arbitrary $\sigma$-algebras over separable metric spaces; for infinite measures
with `mΩ = ⊤`, see `not_isAESeparablyValued_of_top_sigmaAlgebra`).
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped Cardinal ENNReal MeasureTheory Topology

namespace Papers.arxiv_2604_12042

section BorelProseAndESV

private lemma isSeparable_mono {M : Type*} [PseudoMetricSpace M] {T S : Set M}
    (hTS : T ⊆ S) (hS : TopologicalSpace.IsSeparable S) :
    TopologicalSpace.IsSeparable T := by
  classical
  obtain ⟨D, hD_cnt, hS_sub⟩ := hS
  have : Countable ↥D := hD_cnt.to_subtype
  let cell (p : ↥D × ℕ) : Set M := T ∩ Metric.ball p.1.1 (1 / ((p.2 : ℝ) + 1))
  let Valid : Type _ := {p : ↥D × ℕ // (cell p).Nonempty}
  let pick (v : Valid) : M := v.2.choose
  refine ⟨Set.range pick, Set.countable_range pick, fun x hxT ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨d, hdD, hxd⟩ := Metric.mem_closure_iff.mp (hS_sub (hTS hxT)) _ hn_pos
  have hne : (cell (⟨d, hdD⟩, n)).Nonempty :=
    ⟨x, hxT, Metric.mem_ball.mpr hxd⟩
  let v : Valid := ⟨(⟨d, hdD⟩, n), hne⟩
  have hv_mem : pick v ∈ cell (⟨d, hdD⟩, n) := v.2.choose_spec
  refine ⟨pick v, ⟨v, rfl⟩, ?_⟩
  have hyd : dist (pick v) d < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp hv_mem.2
  calc dist x (pick v)
      ≤ dist x d + dist d (pick v) := dist_triangle _ _ _
    _ = dist x d + dist (pick v) d := by rw [dist_comm d]
    _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hxd hyd
    _ < ε / 2 + ε / 2 := add_lt_add hn hn
    _ = ε := add_halves ε

/-- Characterization of essential separable valuedness via existence of a measurable null set
`Ω₀` whose complement has separable image `v '' Ω₀ᶜ`. -/
theorem isAESeparablyValued_iff_exists_null_image_compl_isSeparable {Ω M : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace M] {v : Ω → M} {P : Measure Ω} :
    IsAESeparablyValued v P ↔
      ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 0 ∧ TopologicalSpace.IsSeparable (v '' Ω₀ᶜ) := by
  constructor
  · rintro ⟨S, hS_sep, hS_ae⟩
    let Ω₀ : Set Ω := toMeasurable P {ω | v ω ∉ S}
    have hΩ₀_meas : MeasurableSet Ω₀ := measurableSet_toMeasurable P _
    have hΩ₀_null : P Ω₀ = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hS_ae
    have himg_sub : v '' Ω₀ᶜ ⊆ S := by
      rintro _ ⟨ω, hω, rfl⟩
      by_contra hnot
      exact hω (subset_toMeasurable P {ω | v ω ∉ S} hnot)
    exact ⟨Ω₀, hΩ₀_meas, hΩ₀_null, isSeparable_mono himg_sub hS_sep⟩
  · rintro ⟨Ω₀, -, hΩ₀_null, hsep⟩
    refine ⟨v '' Ω₀ᶜ, hsep, ?_⟩
    refine measure_mono_null (fun ω (hω : v ω ∉ v '' Ω₀ᶜ) ↦ ?_) hΩ₀_null
    by_contra hnot
    exact hω ⟨ω, hnot, rfl⟩

/-- Every Borel measurable map `v : Ω → B` into a normed space with open sets measurable is
weakly measurable. -/
theorem isWeaklyMeasurable_of_measurable {Ω B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [OpensMeasurableSpace B]
    {v : Ω → B} (hv : Measurable v) :
    IsWeaklyMeasurable v :=
  fun xStar ↦ xStar.continuous.measurable.comp hv

/-- Every Borel measurable map `v : Ω → B` into a separable Borel normed group is Bochner
measurable with respect to any measure `P`. -/
theorem isBochnerMeasurable_of_measurable_separableSpace {Ω B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup B] [SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
    (P : Measure Ω) {v : Ω → B} (hv : Measurable v) :
    IsBochnerMeasurable v P :=
  isBochnerMeasurable_iff_aestronglyMeasurable.mpr hv.aestronglyMeasurable

/-- Every Borel measurable map `v : Ω → B` into a separable Borel normed group with finite second
moment belongs to `MemLp v 2 P`. -/
theorem memLp_two_of_measurable_separableSpace {Ω B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup B] [SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
    {P : Measure Ω} {v : Ω → B} (hv : Measurable v) (h2 : ∫⁻ ω, ‖v ω‖ₑ ^ 2 ∂P < ⊤) :
    MemLp v 2 P := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hv.aestronglyMeasurable]
  simpa using h2

end BorelProseAndESV

section Nedoma

private lemma measurableSet_generateFrom_exists_countable {α : Type*} (G : Set (Set α))
    {s : Set α} (hs : MeasurableSet[MeasurableSpace.generateFrom G] s) :
    ∃ C : Set (Set α), C ⊆ G ∧ C.Countable ∧ MeasurableSet[MeasurableSpace.generateFrom C] s := by
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    exact ⟨{t}, Set.singleton_subset_iff.mpr ht, Set.countable_singleton t,
      MeasurableSpace.measurableSet_generateFrom rfl⟩
  | empty =>
    let _ : MeasurableSpace α := MeasurableSpace.generateFrom ∅
    exact ⟨∅, Set.empty_subset G, Set.countable_empty, MeasurableSet.empty⟩
  | compl t _ ht =>
    rcases ht with ⟨C, hCG, hCc, htm⟩
    let _ : MeasurableSpace α := MeasurableSpace.generateFrom C
    exact ⟨C, hCG, hCc, htm.compl⟩
  | iUnion f _ hf =>
    choose C hCG hCc hfm using hf
    refine ⟨⋃ n, C n, Set.iUnion_subset hCG, Set.countable_iUnion hCc, ?_⟩
    let _ : MeasurableSpace α := MeasurableSpace.generateFrom (⋃ n, C n)
    exact MeasurableSet.iUnion fun n ↦
      MeasurableSpace.generateFrom_mono (Set.subset_iUnion C n) _ (hfm n)

/-- **Nedoma's pathology.** For any set `I` of cardinality strictly greater than the continuum
equipped with any measurable space structure, the diagonal `{(i, i) | i ∈ I}` is not measurable
with respect to the product `σ`-algebra on `I × I`. -/
theorem nedoma_diagonal_not_measurable_prod {I : Type*} [MeasurableSpace I]
    (hI : Cardinal.continuum < Cardinal.mk I) :
    ¬ MeasurableSet {p : I × I | p.1 = p.2} := by
  classical
  intro hdiag
  have : Nonempty I := Cardinal.mk_ne_zero_iff.mp (Cardinal.continuum_pos.trans hI).ne'
  let G : Set (Set (I × I)) :=
    Set.range (fun A : Set I ↦ Prod.fst ⁻¹' A) ∪ Set.range (fun B : Set I ↦ Prod.snd ⁻¹' B)
  have hle : (inferInstance : MeasurableSpace (I × I)) ≤ MeasurableSpace.generateFrom G := by
    refine sup_le ?_ ?_
    · intro s hs
      rcases hs with ⟨A, -, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A, rfl⟩)
    · intro s hs
      rcases hs with ⟨B, -, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, rfl⟩)
  obtain ⟨D, hDG, hDc, hdiagD⟩ :=
    measurableSet_generateFrom_exists_countable G (hle _ hdiag)
  let C : Set (Set I) :=
    (fun A : Set I ↦ Prod.fst ⁻¹' A) ⁻¹' D ∪ (fun B : Set I ↦ Prod.snd ⁻¹' B) ⁻¹' D
  have hCc : C.Countable :=
    (hDc.preimage (Set.preimage_injective.mpr Prod.fst_surjective)).union
      (hDc.preimage (Set.preimage_injective.mpr Prod.snd_surjective))
  let φ : I → (↥C → Bool) := fun i A ↦ decide (i ∈ A.1)
  let g : I × I → (↥C → Bool) × (↥C → Bool) := fun p ↦ (φ p.1, φ p.2)
  have hle_comap : MeasurableSpace.generateFrom D ≤ MeasurableSpace.comap g ⊤ := by
    refine MeasurableSpace.generateFrom_le fun U hUD ↦ ?_
    rcases hDG hUD with ⟨A, rfl⟩ | ⟨B, rfl⟩
    · have hAC : A ∈ C := Or.inl hUD
      refine ⟨{q : (↥C → Bool) × (↥C → Bool) | q.1 ⟨A, hAC⟩ = true}, trivial, ?_⟩
      ext p
      simp [g, φ]
    · have hBC : B ∈ C := Or.inr hUD
      refine ⟨{q : (↥C → Bool) × (↥C → Bool) | q.2 ⟨B, hBC⟩ = true}, trivial, ?_⟩
      ext p
      simp [g, φ]
  obtain ⟨T, -, hT⟩ := hle_comap _ hdiagD
  have hcard : Cardinal.mk (↥C → Bool) ≤ Cardinal.continuum := by
    have hC_aleph0 : Cardinal.mk ↥C ≤ Cardinal.aleph0 := by
      have : Countable ↥C := hCc.to_subtype
      exact Cardinal.mk_le_aleph0
    calc Cardinal.mk (↥C → Bool)
        = 2 ^ Cardinal.mk ↥C := by simp
      _ ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left (by norm_num) hC_aleph0
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  have hnot_inj : ¬ Function.Injective φ := fun hinj ↦
    hI.not_ge ((Cardinal.mk_le_of_injective hinj).trans hcard)
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i₁, i₂, hφ, hne_i⟩ := hnot_inj
  have hg : g (i₁, i₁) = g (i₁, i₂) := by simp [g, hφ]
  have hmem₁ : (i₁, i₁) ∈ g ⁻¹' T := by
    rw [hT]
    rfl
  have hmem₂ : (i₁, i₂) ∈ g ⁻¹' T := by
    rw [Set.mem_preimage, ← hg]
    exact hmem₁
  rw [hT] at hmem₂
  exact hne_i hmem₂

/-- First summand $v_1(\omega_1, \omega_2) = e_{\omega_1} \in \ell^2(I)$ in Nedoma's
non-measurable sum example. -/
noncomputable def lpSingleFst (I : Type*) : I × I → lp (fun _ : I ↦ ℝ) 2 := by
  classical exact fun p ↦ lp.single 2 p.1 (1 : ℝ)

/-- Definitional formula for `lpSingleFst`. -/
theorem lpSingleFst_def (I : Type*) :
    lpSingleFst I = by classical exact fun p ↦ lp.single 2 p.1 (1 : ℝ) := by
  rfl

/-- At coordinate `p.1`, `lpSingleFst I p` equals `1`. -/
@[simp, grind =]
theorem lpSingleFst_apply_self (I : Type*) (p : I × I) : lpSingleFst I p p.1 = 1 := by
  classical simp [lpSingleFst_def]

/-- At any coordinate `j ≠ p.1`, `lpSingleFst I p` equals `0`. -/
theorem lpSingleFst_apply_of_ne {I : Type*} {p : I × I} {j : I} (hj : j ≠ p.1) :
    lpSingleFst I p j = 0 := by
  classical simp [lpSingleFst_def, hj]

/-- Second summand $v_2(\omega_1, \omega_2) = -e_{\omega_2} \in \ell^2(I)$ in Nedoma's
non-measurable sum example. -/
noncomputable def negLpSingleSnd (I : Type*) : I × I → lp (fun _ : I ↦ ℝ) 2 := by
  classical exact fun p ↦ -lp.single 2 p.2 (1 : ℝ)

/-- Definitional formula for `negLpSingleSnd`. -/
theorem negLpSingleSnd_def (I : Type*) :
    negLpSingleSnd I = by classical exact fun p ↦ -lp.single 2 p.2 (1 : ℝ) := by
  rfl

/-- At coordinate `p.2`, `negLpSingleSnd I p` equals `-1`. -/
@[simp, grind =]
theorem negLpSingleSnd_apply_self (I : Type*) (p : I × I) : negLpSingleSnd I p p.2 = -1 := by
  classical simp [negLpSingleSnd_def]

/-- At any coordinate `j ≠ p.2`, `negLpSingleSnd I p` equals `0`. -/
theorem negLpSingleSnd_apply_of_ne {I : Type*} {p : I × I} {j : I} (hj : j ≠ p.2) :
    negLpSingleSnd I p j = 0 := by
  classical simp [negLpSingleSnd_def, hj]

/-- When `I` has discrete topology and Borel `σ`-algebra, `lpSingleFst I` is Borel
measurable on `I × I`. -/
theorem measurable_lpSingle_fst {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (lp (fun _ : I ↦ ℝ) 2)] [BorelSpace (lp (fun _ : I ↦ ℝ) 2)] :
    Measurable (lpSingleFst I) := by
  classical
  have hcomp : lpSingleFst I = (fun i : I ↦ lp.single 2 i (1 : ℝ)) ∘ Prod.fst := by
    rw [lpSingleFst_def]; rfl
  rw [hcomp]
  exact continuous_of_discreteTopology.measurable.comp measurable_fst

/-- When `I` has discrete topology and Borel `σ`-algebra, `negLpSingleSnd I` is Borel
measurable on `I × I`. -/
theorem measurable_neg_lpSingle_snd {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (lp (fun _ : I ↦ ℝ) 2)] [BorelSpace (lp (fun _ : I ↦ ℝ) 2)] :
    Measurable (negLpSingleSnd I) := by
  classical
  have hcomp : negLpSingleSnd I = (fun j : I ↦ -lp.single 2 j (1 : ℝ)) ∘ Prod.snd := by
    rw [negLpSingleSnd_def]; rfl
  rw [hcomp]
  exact continuous_of_discreteTopology.measurable.comp measurable_snd

/-- The preimage of `{0}` under `lpSingleFst I + negLpSingleSnd I` is the diagonal of
`I × I`. -/
theorem add_lpSingle_preimage_singleton_zero (I : Type*) :
    (lpSingleFst I + negLpSingleSnd I) ⁻¹' {(0 : lp (fun _ : I ↦ ℝ) 2)} =
      {p : I × I | p.1 = p.2} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.add_apply, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hne
    have hcoord := congrArg (fun f : lp (fun _ : I ↦ ℝ) 2 ↦ (f : I → ℝ) p.1) h
    simp only [lp.coeFn_add, Pi.add_apply, lpSingleFst_apply_self,
      negLpSingleSnd_apply_of_ne hne, add_zero, lp.coeFn_zero, Pi.zero_apply] at hcoord
    norm_num at hcoord
  · intro heq
    ext j
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_zero, Pi.zero_apply]
    by_cases hj : j = p.1
    · subst hj
      rw [lpSingleFst_apply_self, heq, negLpSingleSnd_apply_self]
      ring
    · have hj2 : j ≠ p.2 := heq ▸ hj
      rw [lpSingleFst_apply_of_ne hj, negLpSingleSnd_apply_of_ne hj2, add_zero]

/-- Whenever `Cardinal.continuum < Cardinal.mk I`, the sum `lpSingleFst I + negLpSingleSnd I`
is not measurable with respect to the product `σ`-algebra on `I × I`. -/
theorem not_measurable_add_lpSingle {I : Type*} [MeasurableSpace I]
    [MeasurableSpace (lp (fun _ : I ↦ ℝ) 2)] [OpensMeasurableSpace (lp (fun _ : I ↦ ℝ) 2)]
    (hI : Cardinal.continuum < Cardinal.mk I) :
    ¬ Measurable (lpSingleFst I + negLpSingleSnd I) := by
  intro hm
  have hdiag : MeasurableSet {p : I × I | p.1 = p.2} := by
    rw [← add_lpSingle_preimage_singleton_zero I]
    exact hm isClosed_singleton.measurableSet
  exact nedoma_diagonal_not_measurable_prod hI hdiag

/-- The function space `ℝ → Bool` has cardinality strictly greater than `Cardinal.continuum`. -/
theorem continuum_lt_mk_real_to_bool : Cardinal.continuum < Cardinal.mk (ℝ → Bool) := by
  calc Cardinal.continuum
      < 2 ^ Cardinal.continuum := Cardinal.cantor Cardinal.continuum
    _ = Cardinal.mk (ℝ → Bool) := by simp [Cardinal.mk_real]

/-- Explicit non-vacuous witness of Nedoma's pathology on `I := ℝ → Bool` endowed with the
discrete topology and Borel `σ`-algebra. -/
theorem not_measurable_add_lpSingle_real_to_bool :
    let tI : TopologicalSpace (ℝ → Bool) := ⊥
    let mI : MeasurableSpace (ℝ → Bool) := ⊤
    let mH : MeasurableSpace (lp (fun _ : (ℝ → Bool) ↦ ℝ) 2) :=
      borel (lp (fun _ : (ℝ → Bool) ↦ ℝ) 2)
    @DiscreteTopology (ℝ → Bool) tI ∧
    @BorelSpace (ℝ → Bool) tI mI ∧
    @Measurable ((ℝ → Bool) × (ℝ → Bool)) _ (mI.prod mI) mH (lpSingleFst (ℝ → Bool)) ∧
    @Measurable ((ℝ → Bool) × (ℝ → Bool)) _ (mI.prod mI) mH (negLpSingleSnd (ℝ → Bool)) ∧
    ¬ @Measurable ((ℝ → Bool) × (ℝ → Bool)) _ (mI.prod mI) mH
        (lpSingleFst (ℝ → Bool) + negLpSingleSnd (ℝ → Bool)) := by
  let tI : TopologicalSpace (ℝ → Bool) := ⊥
  let mI : MeasurableSpace (ℝ → Bool) := ⊤
  let mH : MeasurableSpace (lp (fun _ : (ℝ → Bool) ↦ ℝ) 2) :=
    borel (lp (fun _ : (ℝ → Bool) ↦ ℝ) 2)
  have hdisc : @DiscreteTopology (ℝ → Bool) tI := ⟨rfl⟩
  have hborelI : @BorelSpace (ℝ → Bool) tI mI :=
    ⟨(@borel_eq_top_of_discrete (ℝ → Bool) tI hdisc).symm⟩
  have hborelH : @BorelSpace (lp (fun _ : (ℝ → Bool) ↦ ℝ) 2) _ mH := ⟨rfl⟩
  have hopensI : @OpensMeasurableSpace (ℝ → Bool) tI mI :=
    @BorelSpace.opensMeasurable _ tI mI hborelI
  have hopensH : @OpensMeasurableSpace (lp (fun _ : (ℝ → Bool) ↦ ℝ) 2) _ mH :=
    @BorelSpace.opensMeasurable _ _ mH hborelH
  exact ⟨hdisc, hborelI,
    @measurable_lpSingle_fst (ℝ → Bool) tI hdisc mI hopensI mH hborelH,
    @measurable_neg_lpSingle_snd (ℝ → Bool) tI hdisc mI hopensI mH hborelH,
    @not_measurable_add_lpSingle (ℝ → Bool) mI mH hopensH continuum_lt_mk_real_to_bool⟩

end Nedoma

section SeparableAndCH

/-- Every countably generated measurable space has at most `Cardinal.continuum` measurable sets. -/
theorem mk_measurableSet_le_continuum_of_countablyGenerated.{u} {K : Type u} [MeasurableSpace K]
    [MeasurableSpace.CountablyGenerated K] :
    Cardinal.mk {s : Set K | MeasurableSet s} ≤ Cardinal.continuum := by
  have hle : Cardinal.mk (MeasurableSpace.countableGeneratingSet K) ≤ Cardinal.continuum.{u} :=
    (Cardinal.mk_le_aleph0_iff.mpr MeasurableSpace.countable_countableGeneratingSet).trans
      Cardinal.aleph0_le_continuum
  have hset :
      {s : Set K | MeasurableSet s} =
        {t : Set K |
          @MeasurableSet K
            (MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet K)) t} := by
    ext t
    have hgen :
        MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet K) =
          ‹MeasurableSpace K› :=
      MeasurableSpace.generateFrom_countableGeneratingSet
    exact iff_of_eq (congrArg (fun m ↦ @MeasurableSet K m t) hgen.symm)
  rw [hset]
  exact MeasurableSpace.cardinal_measurableSet_le_continuum hle

/-- A second-countable topological space equipped with its Borel `σ`-algebra has at most
`Cardinal.continuum` measurable sets. -/
theorem mk_borel_le_continuum {K : Type*} [TopologicalSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] :
    Cardinal.mk {s : Set K | MeasurableSet s} ≤ Cardinal.continuum :=
  mk_measurableSet_le_continuum_of_countablyGenerated

private lemma exists_uncountable_separated_of_not_isSeparable {M : Type*} [PseudoMetricSpace M]
    {S : Set M} (hS : ¬ TopologicalSpace.IsSeparable S) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : Set M, T ⊆ S ∧ ¬ T.Countable ∧ T.Pairwise (fun x y ↦ r ≤ dist x y) := by
  let P (n : ℕ) (A : Set M) : Prop :=
    A ⊆ S ∧ A.Pairwise (fun x y ↦ (1 : ℝ) / (n + 1) ≤ dist x y)
  have hzorn : ∀ n : ℕ, ∃ D : Set M, Maximal (fun A ↦ A ∈ {A : Set M | P n A}) D := by
    intro n
    refine zorn_subset {A : Set M | P n A} fun c hc hchain ↦ ?_
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun A hA ↦ (hc hA).1, ?_⟩,
      fun A hA ↦ Set.subset_sUnion_of_mem hA⟩
    rintro x ⟨A, hA, hx⟩ y ⟨B, hB, hy⟩ hxy
    rcases hchain.total hA hB with hAB | hBA
    · exact (hc hB).2 (hAB hx) hy hxy
    · exact (hc hA).2 hx (hBA hy) hxy
  choose D hD using hzorn
  by_cases hcnt : ∀ n : ℕ, (D n).Countable
  · exfalso
    apply hS
    refine ⟨⋃ n, D n, Set.countable_iUnion hcnt, fun y hyS ↦ ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hex : ∃ d ∈ D n, dist y d < 1 / ((n : ℝ) + 1) := by
      by_contra hno
      push Not at hno
      have hsymm : Std.Symm (fun x z : M ↦ (1 : ℝ) / (n + 1) ≤ dist x z) :=
        ⟨fun _ _ h ↦ by simpa [dist_comm] using h⟩
      have hP : P n (insert y (D n)) := by
        refine ⟨Set.insert_subset_iff.mpr ⟨hyS, (hD n).prop.1⟩, ?_⟩
        rw [Set.pairwise_insert_of_symm]
        exact ⟨(hD n).prop.2, fun d hd _ ↦ hno d hd⟩
      have heq : D n = insert y (D n) :=
        (hD n).eq_of_subset hP (Set.subset_insert y (D n))
      have hyD : y ∈ D n := heq.symm ▸ Set.mem_insert y (D n)
      linarith [hno y hyD, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity, dist_self y]
    obtain ⟨d, hd, hdist⟩ := hex
    exact ⟨d, Set.mem_iUnion.mpr ⟨n, hd⟩, hdist.trans hn⟩
  · push Not at hcnt
    obtain ⟨n, hn⟩ := hcnt
    exact ⟨1 / ((n : ℝ) + 1), by positivity, D n, (hD n).prop.1, hn, (hD n).prop.2⟩

/-- Under the Continuum Hypothesis, any Borel measurable map from a separable pseudometric
Borel space into a pseudometric space has separable range. -/
theorem isSeparable_range_of_separable_borel_of_ch.{u₁, u₂} {Ω : Type u₁} {M : Type u₂}
    [PseudoMetricSpace Ω] [SeparableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (hCH : Cardinal.ContinuumHypothesis) {v : Ω → M} (hv : Measurable v) :
    TopologicalSpace.IsSeparable (Set.range v) := by
  by_contra hnonsep
  obtain ⟨r, hr, T, hT_range, hT_unc, hT_sep⟩ :=
    exists_uncountable_separated_of_not_isSeparable hnonsep
  have hω : ∀ x : ↥T, ∃ ω : Ω, v ω = x.1 := fun x ↦ hT_range x.2
  choose ω hω using hω
  let preOpen (J : Set ↥T) : {s : Set Ω | MeasurableSet s} :=
    ⟨v ⁻¹' ⋃ x ∈ J, Metric.ball x.1 (r / 2),
      hv (isOpen_biUnion fun x _ ↦ Metric.isOpen_ball).measurableSet⟩
  have hpre_inj : Function.Injective preOpen := by
    intro J₁ J₂ hJ
    have hJ' : v ⁻¹' ⋃ x ∈ J₁, Metric.ball x.1 (r / 2) =
        v ⁻¹' ⋃ x ∈ J₂, Metric.ball x.1 (r / 2) := congr_arg Subtype.val hJ
    ext x
    constructor <;> intro hx
    · have hmem₁ : ω x ∈ v ⁻¹' ⋃ y ∈ J₁, Metric.ball y.1 (r / 2) := by
        simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
        exact ⟨x, hx, by simpa [hω x] using half_pos hr⟩
      rw [hJ'] at hmem₁
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop] at hmem₁
      obtain ⟨y, hy, hdist⟩ := hmem₁
      rw [hω x] at hdist
      have heq : x = y := by
        by_contra hne
        have hsep := hT_sep x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
        have hball : dist x.1 y.1 < r / 2 := Metric.mem_ball.mp hdist
        linarith
      exact heq ▸ hy
    · have hmem₂ : ω x ∈ v ⁻¹' ⋃ y ∈ J₂, Metric.ball y.1 (r / 2) := by
        simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
        exact ⟨x, hx, by simpa [hω x] using half_pos hr⟩
      rw [← hJ'] at hmem₂
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop] at hmem₂
      obtain ⟨y, hy, hdist⟩ := hmem₂
      rw [hω x] at hdist
      have heq : x = y := by
        by_contra hne
        have hsep := hT_sep x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
        have hball : dist x.1 y.1 < r / 2 := Metric.mem_ball.mp hdist
        linarith
      exact heq ▸ hy
  have hunc : Uncountable ↥T :=
    not_countable_iff.mp fun hc ↦ hT_unc (Set.countable_coe_iff.mp hc)
  have haleph0_lt : Cardinal.aleph0 < Cardinal.mk ↥T := Cardinal.aleph0_lt_mk_iff.mpr hunc
  have haleph1_le : Cardinal.aleph 1 ≤ Cardinal.mk ↥T := by
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt haleph0_lt
  have hch_eq : Cardinal.continuum.{u₂} = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  have hc_le_T : Cardinal.continuum.{u₂} ≤ Cardinal.mk ↥T := hch_eq.trans_le haleph1_le
  have h2c : (2 : Cardinal.{u₂}) ^ Cardinal.continuum ≤ Cardinal.mk (Set ↥T) := by
    rw [Cardinal.mk_set]
    exact Cardinal.power_le_power_left (by norm_num) hc_le_T
  have h2c_lift : (2 : Cardinal.{max u₁ u₂}) ^ Cardinal.continuum ≤
      Cardinal.lift.{u₁} (Cardinal.mk (Set ↥T)) := by
    simpa using Cardinal.lift_le.{u₁}.mpr h2c
  have hpow_le : Cardinal.lift.{u₁} (Cardinal.mk (Set ↥T)) ≤
      Cardinal.lift.{u₂} (Cardinal.mk {s : Set Ω | MeasurableSet s}) :=
    Cardinal.lift_mk_le'.mpr ⟨⟨preOpen, hpre_inj⟩⟩
  have : SecondCountableTopology Ω := UniformSpace.secondCountable_of_separable Ω
  have hborel_lift :
      Cardinal.lift.{u₂} (Cardinal.mk {s : Set Ω | MeasurableSet s}) ≤ Cardinal.continuum := by
    simpa using Cardinal.lift_le.{u₂}.mpr (mk_borel_le_continuum (K := Ω))
  exact (Cardinal.cantor Cardinal.continuum).not_ge
    (h2c_lift.trans (hpow_le.trans hborel_lift))

/-- Under the Continuum Hypothesis, any Borel measurable map from a separable pseudometric
Borel space into a pseudometric space is `P`-a.e. separably valued for every measure `P`. -/
theorem isAESeparablyValued_of_separable_borel_of_ch {Ω : Type*} {M : Type*}
    [PseudoMetricSpace Ω] [SeparableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (P : Measure Ω) (hCH : Cardinal.ContinuumHypothesis) {v : Ω → M} (hv : Measurable v) :
    IsAESeparablyValued v P :=
  ⟨Set.range v, isSeparable_range_of_separable_borel_of_ch hCH hv,
    Eventually.of_forall Set.mem_range_self⟩

/-- Unit-vector map $\mathbb{R} \to \ell^2(\mathbb{R})$ sending $x$ to `lp.single 2 x 1`. -/
noncomputable def lpSingleTwoReal (x : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2 := by
  classical exact lp.single 2 x (1 : ℝ)

/-- Definitional formula for `lpSingleTwoReal`. -/
theorem lpSingleTwoReal_def :
    lpSingleTwoReal = by classical exact fun x : ℝ ↦ lp.single 2 x (1 : ℝ) := by
  rfl

/-- At coordinate `x`, `lpSingleTwoReal x` equals `1`. -/
@[simp, grind =]
theorem lpSingleTwoReal_apply_self (x : ℝ) : lpSingleTwoReal x x = 1 := by
  classical simp [lpSingleTwoReal_def]

/-- At any coordinate `y ≠ x`, `lpSingleTwoReal x` equals `0`. -/
theorem lpSingleTwoReal_apply_of_ne {x y : ℝ} (h : y ≠ x) : lpSingleTwoReal x y = 0 := by
  classical simp [lpSingleTwoReal_def, h]

private lemma count_top_singleton {α : Type*} (x : α) : (@Measure.count α ⊤) {x} = 1 := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  exact Measure.count_singleton x

/-- Counterexample showing that assuming only `borel Ω ≤ mΩ` (instead of `[BorelSpace Ω]`) on a
separable metric space with an infinite measure allows `mΩ = ⊤`, for which `lpSingleTwoReal` is
measurable yet not `Measure.count`-a.e. separably valued. -/
theorem not_isAESeparablyValued_of_top_sigmaAlgebra :
    borel ℝ ≤ (⊤ : MeasurableSpace ℝ) ∧
    (∀ mH : MeasurableSpace (lp (fun _ : ℝ ↦ ℝ) 2),
      @Measurable ℝ (lp (fun _ : ℝ ↦ ℝ) 2) ⊤ mH lpSingleTwoReal) ∧
    ¬ @IsAESeparablyValued ℝ (lp (fun _ : ℝ ↦ ℝ) 2) ⊤ _ lpSingleTwoReal
        (@Measure.count ℝ ⊤) := by
  refine ⟨le_top, fun _ ↦ measurable_from_top, ?_⟩
  rintro ⟨S, ⟨D, hD_cnt, hS_sub⟩, hS_ae⟩
  have hAll : ∀ x : ℝ, lpSingleTwoReal x ∈ S := by
    intro x
    by_contra hx
    have hzero : (@Measure.count ℝ ⊤) {y | lpSingleTwoReal y ∉ S} = 0 := ae_iff.mp hS_ae
    have hmem : ({x} : Set ℝ) ⊆ {y | lpSingleTwoReal y ∉ S} := Set.singleton_subset_iff.mpr hx
    have h1 : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞)
          = (@Measure.count ℝ ⊤) {x} := (count_top_singleton x).symm
        _ ≤ (@Measure.count ℝ ⊤) {y | lpSingleTwoReal y ∉ S} := measure_mono hmem
        _ = 0 := hzero
    norm_num at h1
  choose d hd_mem hd_dist using fun x : ℝ ↦
    Metric.mem_closure_iff.mp (hS_sub (hAll x)) (1 / 2) (by norm_num)
  have hinj : Function.Injective (fun x : ℝ ↦ (⟨d x, hd_mem x⟩ : D)) := by
    intro x y hxy
    by_contra hne
    have hnorm : (1 : ℝ) ≤ ‖lpSingleTwoReal x - lpSingleTwoReal y‖ := by
      have hle := lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num)
        (lpSingleTwoReal x - lpSingleTwoReal y) x
      have hval : (lpSingleTwoReal x - lpSingleTwoReal y) x = 1 := by
        simp [lpSingleTwoReal_apply_self, lpSingleTwoReal_apply_of_ne hne]
      rw [hval] at hle
      simpa using hle
    have hxy' : d x = d y := congr_arg Subtype.val hxy
    have htri : dist (lpSingleTwoReal x) (lpSingleTwoReal y) < 1 := by
      calc dist (lpSingleTwoReal x) (lpSingleTwoReal y)
          ≤ dist (lpSingleTwoReal x) (d x) + dist (d x) (lpSingleTwoReal y) :=
            dist_triangle _ _ _
        _ = dist (lpSingleTwoReal x) (d x) + dist (lpSingleTwoReal y) (d y) := by
            rw [hxy', dist_comm (d y)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hd_dist x) (hd_dist y)
        _ = 1 := by norm_num
    rw [dist_eq_norm] at htri
    linarith
  have : Countable D := hD_cnt.to_subtype
  have : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real Set.countable_univ

end SeparableAndCH

end Papers.arxiv_2604_12042
