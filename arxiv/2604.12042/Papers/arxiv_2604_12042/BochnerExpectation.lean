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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.NullMeasurable

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Bochner Measurability, Pettis' Theorem, Expectation, and the KLE Definition

Formalizes Sections 2.1 and 2.2 of Trajan Murphy's *Karhunen Loève Expansions of Hilbert
Space-Valued Random Elements* (`arXiv:2604.12042v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_12042.IsSimpleAE`,
  `Papers.arxiv_2604_12042.isSimpleAE_iff_exists_simpleFunc_ae_eq`: simple functions a.e.
- `Papers.arxiv_2604_12042.IsBochnerMeasurable`,
  `Papers.arxiv_2604_12042.isBochnerMeasurable_iff_aestronglyMeasurable`: Bochner measurability
  and equivalence with `MeasureTheory.AEStronglyMeasurable`.
- `Papers.arxiv_2604_12042.pettis_theorem_general`,
  `Papers.arxiv_2604_12042.pettis_theorem`: Pettis' measurability theorem on arbitrary real
  normed/Banach spaces (and complete measure spaces).
- `Papers.arxiv_2604_12042.IsBochnerIntegrable`,
  `Papers.arxiv_2604_12042.isBochnerIntegrable_iff_integrable`: Bochner integrability via
  simple-function $L^1$ approximation and equivalence with `MeasureTheory.Integrable`.
- `Papers.arxiv_2604_12042.expectation`, `Papers.arxiv_2604_12042.expectationLp`,
  `Papers.arxiv_2604_12042.expectationCLM`, `Papers.arxiv_2604_12042.constLp`,
  `Papers.arxiv_2604_12042.rankLp`: expectation operator and $L^2(\Omega, \mathcal{H})$
  embedding/rank-one primitives.
- `Papers.arxiv_2604_12042.KLE`: Karhunen–Loève expansion structure on $L^2(\Omega, \mathcal{H})$.

## Source correspondence

- `H-valued_functions/Square_Integrable_Bochner_Functions.tex`:
  - Definition 2.1 (Simple Function, lines 7–9): `IsSimpleAE`,
    `isSimpleAE_iff_exists_simpleFunc_ae_eq`
  - Definition 2.2 (Bochner Measurable, lines 12–14): `IsBochnerMeasurable`,
    `isBochnerMeasurable_iff_aestronglyMeasurable`
  - Definition 2.3 (Weakly Measurable, lines 16–18): `MeasureTheory.IsWeaklyMeasurable` (reused)
  - Definition 2.4 (Essentially Separably Valued, lines 20–22):
    `MeasureTheory.IsAESeparablyValued` (reused)
  - Theorem 2.1 (Pettis' Theorem, lines 52–66): `pettis_theorem_general`, `pettis_theorem`
- `H-valued_functions/The_Expectation_Operator.tex`:
  - Section 2.2 (Bochner integrability & $L^p$ space): `IsBochnerIntegrable`,
    `isBochnerIntegrable_iff_integrable`, `setIntegral_simpleAE_eq`, `expectation`,
    `expectationLp`, `expectationCLM`, `constLp`, `rankLp`
  - Definition 2.5 and Equation (2) (KLE of $v$, lines 37–63): `KLE`, `KLE.tendsto_partialSum`,
    `KLE.coeff_eq_inner`
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2604_12042

section Measurability

variable {Ω B : Type*} [MeasurableSpace Ω]

/-- A function $v : \Omega \to B$ is simple $\mathbb{P}$-almost everywhere if there exist
$N \in \mathbb{N}$, measurable sets $E_0, \dots, E_{N-1}$, and vectors $e_0, \dots, e_{N-1} \in B$
such that $v(\omega) = \sum_{n=0}^{N-1} \mathbf{1}_{E_n}(\omega)\, e_n$ for $\mathbb{P}$-a.e.
$\omega$. -/
@[expose]
def IsSimpleAE [AddCommMonoid B] (v : Ω → B) (P : Measure Ω) : Prop :=
  ∃ (N : ℕ) (E : Fin N → Set Ω) (e : Fin N → B),
    (∀ n, MeasurableSet (E n)) ∧
      ∀ᵐ ω ∂P, v ω = ∑ n : Fin N, (E n).indicator (fun _ ↦ e n) ω

/-- Definitional formula for `IsSimpleAE`. -/
theorem isSimpleAE_def [AddCommMonoid B] (v : Ω → B) (P : Measure Ω) :
    IsSimpleAE v P =
      (∃ (N : ℕ) (E : Fin N → Set Ω) (e : Fin N → B),
        (∀ n, MeasurableSet (E n)) ∧
          ∀ᵐ ω ∂P, v ω = ∑ n : Fin N, (E n).indicator (fun _ ↦ e n) ω) :=
  rfl

/-- Characterization of `IsSimpleAE`. -/
@[simp, grind =]
theorem isSimpleAE_iff [AddCommMonoid B] {v : Ω → B} {P : Measure Ω} :
    IsSimpleAE v P ↔
      ∃ (N : ℕ) (E : Fin N → Set Ω) (e : Fin N → B),
        (∀ n, MeasurableSet (E n)) ∧
          ∀ᵐ ω ∂P, v ω = ∑ n : Fin N, (E n).indicator (fun _ ↦ e n) ω :=
  Iff.rfl

/-- A function is `IsSimpleAE` iff it agrees $\mathbb{P}$-almost everywhere with a
`MeasureTheory.SimpleFunc`. -/
theorem isSimpleAE_iff_exists_simpleFunc_ae_eq [AddCommMonoid B] {v : Ω → B} {P : Measure Ω} :
    IsSimpleAE v P ↔ ∃ s : SimpleFunc Ω B, v =ᵐ[P] s := by
  classical
  constructor
  · rintro ⟨N, E, e, hE, h_ae⟩
    let ind : Fin N → SimpleFunc Ω B := fun n ↦
      SimpleFunc.piecewise (E n) (hE n) (SimpleFunc.const Ω (e n)) 0
    refine ⟨∑ n : Fin N, ind n, ?_⟩
    have hsum_apply (ω : Ω) : ∀ s : Finset (Fin N),
        (∑ n ∈ s, ind n) ω = ∑ n ∈ s, ind n ω := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih,
          Finset.sum_insert ha]
    filter_upwards [h_ae] with ω hω
    rw [hω, hsum_apply ω Finset.univ]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hmem : ω ∈ E n
    · simp [ind, hmem]
    · simp [ind, hmem]
  · rintro ⟨s, hs⟩
    let vals : Finset B := s.range
    let eFin : Fin vals.card ≃ vals := (Finset.equivFin vals).symm
    refine ⟨vals.card, fun n ↦ s ⁻¹' {(eFin n : B)}, fun n ↦ (eFin n : B),
      fun n ↦ s.measurableSet_preimage _, ?_⟩
    filter_upwards [hs] with ω hω
    rw [hω]
    have hmem : s ω ∈ vals := s.mem_range_self ω
    let n₀ : Fin vals.card := Finset.equivFin vals ⟨s ω, hmem⟩
    have hn₀ : (eFin n₀ : B) = s ω := by
      simp [eFin, n₀]
    rw [Finset.sum_eq_single n₀]
    · simp [hn₀]
    · intro n _ hne
      have hdiff : s ω ≠ (eFin n : B) := by
        intro heq
        apply hne
        apply eFin.injective
        exact Subtype.ext (heq.symm.trans hn₀.symm)
      simp [Set.indicator_of_notMem, hdiff]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ n₀))

/-- Every `IsSimpleAE` function is `Integrable` on a finite measure space. -/
theorem IsSimpleAE.integrable_of_isFiniteMeasure [NormedAddCommGroup B] {v : Ω → B}
    {P : Measure Ω} [IsFiniteMeasure P] (hv : IsSimpleAE v P) : Integrable v P := by
  obtain ⟨s, hs⟩ := isSimpleAE_iff_exists_simpleFunc_ae_eq.mp hv
  exact (SimpleFunc.integrable_of_isFiniteMeasure s).congr hs.symm

/-- A function $v : \Omega \to B$ is Bochner (or strongly) measurable with respect to $\mathbb{P}$
if there exists a sequence of `IsSimpleAE` functions converging to $v$ $\mathbb{P}$-a.e. in
norm. -/
@[expose]
def IsBochnerMeasurable [SeminormedAddCommGroup B] (v : Ω → B) (P : Measure Ω) : Prop :=
  ∃ s : ℕ → Ω → B, (∀ n, IsSimpleAE (s n) P) ∧
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖s n ω - v ω‖) atTop (𝓝 0)

/-- Definitional formula for `IsBochnerMeasurable`. -/
theorem isBochnerMeasurable_def [SeminormedAddCommGroup B] (v : Ω → B) (P : Measure Ω) :
    IsBochnerMeasurable v P =
      (∃ s : ℕ → Ω → B, (∀ n, IsSimpleAE (s n) P) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖s n ω - v ω‖) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `IsBochnerMeasurable`. -/
@[simp, grind =]
theorem isBochnerMeasurable_iff [SeminormedAddCommGroup B] {v : Ω → B} {P : Measure Ω} :
    IsBochnerMeasurable v P ↔
      ∃ s : ℕ → Ω → B, (∀ n, IsSimpleAE (s n) P) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖s n ω - v ω‖) atTop (𝓝 0) :=
  Iff.rfl

/-- A function into a normed group is Bochner measurable iff it is
`MeasureTheory.AEStronglyMeasurable`. -/
theorem isBochnerMeasurable_iff_aestronglyMeasurable [NormedAddCommGroup B]
    {v : Ω → B} {P : Measure Ω} :
    IsBochnerMeasurable v P ↔ AEStronglyMeasurable v P := by
  constructor
  · rintro ⟨s, hs, hlim⟩
    choose f hf using fun n ↦ isSimpleAE_iff_exists_simpleFunc_ae_eq.mp (hs n)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (f n).aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.mpr hf, hlim] with ω hω_eq hω_lim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hω_lim.congr fun n ↦ ?_
    rw [hω_eq n]
  · rintro ⟨g, hg, hvg⟩
    refine ⟨fun n ↦ hg.approx n, fun n ↦ ?_, ?_⟩
    · exact isSimpleAE_iff_exists_simpleFunc_ae_eq.mpr ⟨hg.approx n, EventuallyEq.rfl⟩
    · filter_upwards [hvg] with ω hω
      rw [hω, ← tendsto_iff_norm_sub_tendsto_zero]
      exact hg.tendsto_approx ω

/-- On a complete measure space, weak measurability (`IsWeaklyMeasurable`) is equivalent to
almost-everywhere weak measurability (`IsAEWeaklyMeasurable`). -/
theorem isWeaklyMeasurable_iff_isAEWeaklyMeasurable_of_isComplete
    [NormedAddCommGroup B] [NormedSpace ℝ B] {v : Ω → B} (P : Measure Ω) [P.IsComplete] :
    IsWeaklyMeasurable v ↔ IsAEWeaklyMeasurable v P := by
  refine ⟨IsWeaklyMeasurable.isAEWeaklyMeasurable, fun h xStar ↦ ?_⟩
  exact aemeasurable_iff_measurable.mp (h xStar).aemeasurable

/-- **Pettis' Measurability Theorem** (general measure space version, for any real normed space
$B$): $v : \Omega \to B$ is `AEStronglyMeasurable` iff it is $\mathbb{P}$-a.e. weakly measurable
and $\mathbb{P}$-a.e. separably valued. -/
theorem pettis_theorem_general [NormedAddCommGroup B] [NormedSpace ℝ B]
    {v : Ω → B} {P : Measure Ω} :
    AEStronglyMeasurable v P ↔ IsAEWeaklyMeasurable v P ∧ IsAESeparablyValued v P := by
  classical
  refine ⟨fun h ↦ ⟨h.isAEWeaklyMeasurable, h.isAESeparablyValued⟩, ?_⟩
  rintro ⟨hW, S, hS_sep, hS_ae⟩
  borelize B
  have hS_sep' : IsSeparable S := hS_sep
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · have hP : P = 0 := Measure.measure_univ_eq_zero.mp (measure_mono_null (fun _ _ ↦ by simp)
      (ae_iff.mp hS_ae))
    subst hP
    exact aestronglyMeasurable_zero_measure v
  · obtain ⟨C, hC_cnt, hS_sub⟩ := hS_sep
    have hC_ne : C.Nonempty := by
      by_contra hC_emp
      rw [Set.not_nonempty_iff_eq_empty] at hC_emp
      subst hC_emp
      rw [closure_empty, Set.subset_empty_iff] at hS_sub
      exact hS_ne.ne_empty hS_sub
    obtain ⟨c₀, hc₀⟩ := hC_ne
    let Cdiff : Set B := Set.image2 (fun a b ↦ a - b) C C
    have hCdiff_cnt : Cdiff.Countable := hC_cnt.image2 hC_cnt _
    have hCdiff_ne : Nonempty Cdiff := ⟨⟨c₀ - c₀, ⟨c₀, hc₀, c₀, hc₀, rfl⟩⟩⟩
    have hex : ∀ z : Cdiff, ∃ f : StrongDual ℝ B, ‖f‖ ≤ 1 ∧ f z.1 = ‖z.1‖ :=
      fun z ↦ exists_norm_le_one_apply_eq_norm z.1
    choose dual hdual_norm hdual_eq using hex
    have h_norm_eq : ∀ c ∈ C, ∀ y ∈ closure C,
        ‖y - c‖ = ⨆ z : Cdiff, dual z (y - c) := by
      intro c hc y hy
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨c₁, hc₁, hdist⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
        let z : Cdiff := ⟨c₁ - c, ⟨c₁, hc₁, c, hc, rfl⟩⟩
        have hz_le : dual z (y - c) ≤ ⨆ w : Cdiff, dual w (y - c) := by
          refine le_ciSup (f := fun w : Cdiff ↦ dual w (y - c)) ⟨‖y - c‖, ?_⟩ z
          rintro _ ⟨w, rfl⟩
          calc dual w (y - c) ≤ ‖dual w (y - c)‖ := le_abs_self _
            _ ≤ ‖dual w‖ * ‖y - c‖ := (dual w).le_opNorm _
            _ ≤ 1 * ‖y - c‖ := mul_le_mul_of_nonneg_right (hdual_norm w) (norm_nonneg _)
            _ = ‖y - c‖ := one_mul _
        have h1 : ‖c₁ - c‖ = dual z (c₁ - c) := (hdual_eq z).symm
        have h2 : dual z (c₁ - y) ≤ ‖y - c₁‖ := by
          calc dual z (c₁ - y) ≤ ‖dual z (c₁ - y)‖ := le_abs_self _
            _ ≤ ‖dual z‖ * ‖c₁ - y‖ := (dual z).le_opNorm _
            _ ≤ 1 * ‖c₁ - y‖ := mul_le_mul_of_nonneg_right (hdual_norm z) (norm_nonneg _)
            _ = ‖y - c₁‖ := by rw [one_mul, norm_sub_rev]
        have htri : ‖y - c‖ ≤ ‖c₁ - c‖ + ‖y - c₁‖ := by
          calc ‖y - c‖ = ‖(c₁ - c) + (y - c₁)‖ := by congr 1; abel
            _ ≤ ‖c₁ - c‖ + ‖y - c₁‖ := norm_add_le _ _
        have hdual_split : dual z (c₁ - c) = dual z (y - c) + dual z (c₁ - y) := by
          rw [← map_add]
          congr 1
          abel
        rw [h1, hdual_split] at htri
        rw [dist_eq_norm] at hdist
        linarith
      · refine ciSup_le fun z ↦ ?_
        calc dual z (y - c) ≤ ‖dual z (y - c)‖ := le_abs_self _
          _ ≤ ‖dual z‖ * ‖y - c‖ := (dual z).le_opNorm _
          _ ≤ 1 * ‖y - c‖ := mul_le_mul_of_nonneg_right (hdual_norm z) (norm_nonneg _)
          _ = ‖y - c‖ := one_mul _
    have h_ae_mem : ∀ᵐ ω ∂P, v ω ∈ closure C := by
      filter_upwards [hS_ae] with ω hω
      exact hS_sub hω
    let bad₀ : Set Ω := toMeasurable P {ω | v ω ∉ closure C}
    have hbad₀_meas : MeasurableSet bad₀ := measurableSet_toMeasurable P _
    have hbad₀_null : P bad₀ = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp h_ae_mem
    let badz : Cdiff → Set Ω := fun z ↦ toMeasurable P {ω | dual z (v ω) ≠ (hW (dual z)).mk _ ω}
    have hbadz_meas : ∀ z : Cdiff, MeasurableSet (badz z) :=
      fun z ↦ measurableSet_toMeasurable P _
    have hbadz_null : ∀ z : Cdiff, P (badz z) = 0 := fun z ↦ by
      rw [measure_toMeasurable]
      exact (hW (dual z)).ae_eq_mk
    let N : Set Ω := bad₀ ∪ ⋃ z : Cdiff, badz z
    have : Countable Cdiff := hCdiff_cnt.to_subtype
    have hN_meas : MeasurableSet N := hbad₀_meas.union (.iUnion hbadz_meas)
    have hN_null : P N = 0 := by
      refine measure_mono_null (fun ω hω ↦ hω) ?_
      rw [measure_union_null_iff]
      exact ⟨hbad₀_null, measure_iUnion_null hbadz_null⟩
    let v' : Ω → B := fun ω ↦ if ω ∈ N then c₀ else v ω
    have hv_ae : v =ᵐ[P] v' := by
      filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
      have hnot : ω ∉ N := hω
      simp [v', hnot]
    have hv'_mem : ∀ ω, v' ω ∈ closure C := fun ω ↦ by
      by_cases hω : ω ∈ N
      · simp [v', hω, subset_closure hc₀]
      · simp only [v', hω, ↓reduceIte]
        by_contra hnot
        exact hω (Or.inl (subset_toMeasurable P {ω | v ω ∉ closure C} hnot))
    have h_dual_meas : ∀ z : Cdiff, Measurable fun ω ↦ dual z (v' ω) := by
      intro z
      have h_eq : (fun ω ↦ dual z (v' ω)) =
          N.piecewise (fun _ ↦ dual z c₀) ((hW (dual z)).mk _) := by
        ext ω
        by_cases hω : ω ∈ N
        · simp [v', hω]
        · simp only [v', hω, ↓reduceIte, Set.piecewise_eq_of_notMem _ _ _ hω]
          by_contra hne
          exact hω (Or.inr (Set.mem_iUnion.mpr ⟨z, subset_toMeasurable P _ hne⟩))
      rw [h_eq]
      exact Measurable.piecewise hN_meas measurable_const (hW (dual z)).measurable_mk
    have h_dist_meas : ∀ c ∈ C, Measurable fun ω ↦ ‖v' ω - c‖ := by
      intro c hc
      have h_eq : (fun ω ↦ ‖v' ω - c‖) = fun ω ↦ ⨆ z : Cdiff, dual z (v' ω - c) := by
        ext ω
        exact h_norm_eq c hc (v' ω) (hv'_mem ω)
      rw [h_eq]
      refine Measurable.iSup fun z ↦ ?_
      simpa [map_sub] using (h_dual_meas z).sub_const (dual z c)
    have hv'_meas : Measurable v' := by
      refine measurable_of_isOpen fun U hU ↦ ?_
      have : Countable C := hC_cnt.to_subtype
      have hpre : v' ⁻¹' U =
          ⋃ (c : C) (q : {q : ℚ // 0 < q ∧ Metric.ball c.1 (q : ℝ) ⊆ U}),
            {ω | ‖v' ω - c.1‖ < (q : ℝ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro hmem
          obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU (v' ω) hmem
          obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hr_pos)
          obtain ⟨c, hc, hdist⟩ := Metric.mem_closure_iff.mp (hv'_mem ω) (q : ℝ) hq_pos
          refine ⟨⟨c, hc⟩, ⟨q, Rat.cast_pos.mp hq_pos, fun y hy ↦ hrU ?_⟩, ?_⟩
          · rw [Metric.mem_ball] at hy ⊢
            calc dist y (v' ω) ≤ dist y c + dist c (v' ω) := dist_triangle _ _ _
              _ = dist y c + dist (v' ω) c := by rw [dist_comm c (v' ω)]
              _ < (q : ℝ) + (q : ℝ) := add_lt_add hy hdist
              _ < r := by linarith
          · rwa [← dist_eq_norm]
        · rintro ⟨c, ⟨q, _, hqU⟩, hlt⟩
          exact hqU (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
      rw [hpre]
      exact MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun q ↦
        (h_dist_meas c.1 c.2) measurableSet_Iio
    exact aestronglyMeasurable_iff_aemeasurable_separable.mpr
      ⟨⟨v', hv'_meas, hv_ae⟩, S, hS_sep', hS_ae⟩

/-- **Pettis' Measurability Theorem** on a complete measure space $(\Omega, \mathcal{F},
\mathbb{P})$ into a real Banach/normed space $B$: $v$ is Bochner measurable iff $v$ is weakly
measurable and essentially separably valued. -/
theorem pettis_theorem [NormedAddCommGroup B] [NormedSpace ℝ B]
    {v : Ω → B} {P : Measure Ω} [P.IsComplete] :
    IsBochnerMeasurable v P ↔ IsWeaklyMeasurable v ∧ IsAESeparablyValued v P := by
  rw [isBochnerMeasurable_iff_aestronglyMeasurable, pettis_theorem_general,
    isWeaklyMeasurable_iff_isAEWeaklyMeasurable_of_isComplete P]

end Measurability

section BochnerAndL2

variable {Ω H : Type*} [MeasurableSpace Ω]

/-- Bochner integrability via integrable simple-function $L^1$ approximation: there exists a
sequence of integrable `IsSimpleAE` functions converging $\mathbb{P}$-a.e. to $v$ with
$\int_\Omega \|s_n - v\|\, d\mathbb{P} \to 0$. -/
@[expose]
def IsBochnerIntegrable [NormedAddCommGroup H] (v : Ω → H) (P : Measure Ω) : Prop :=
  ∃ s : ℕ → Ω → H, (∀ n, IsSimpleAE (s n) P) ∧ (∀ n, Integrable (s n) P) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖s n ω - v ω‖) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ ∫⁻ ω, ‖s n ω - v ω‖ₑ ∂P) atTop (𝓝 0)

/-- Definitional formula for `IsBochnerIntegrable`. -/
theorem isBochnerIntegrable_def [NormedAddCommGroup H] (v : Ω → H) (P : Measure Ω) :
    IsBochnerIntegrable v P =
      (∃ s : ℕ → Ω → H, (∀ n, IsSimpleAE (s n) P) ∧ (∀ n, Integrable (s n) P) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖s n ω - v ω‖) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ∫⁻ ω, ‖s n ω - v ω‖ₑ ∂P) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `IsBochnerIntegrable`. -/
@[simp, grind =]
theorem isBochnerIntegrable_iff [NormedAddCommGroup H] {v : Ω → H} {P : Measure Ω} :
    IsBochnerIntegrable v P ↔
      ∃ s : ℕ → Ω → H, (∀ n, IsSimpleAE (s n) P) ∧ (∀ n, Integrable (s n) P) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖s n ω - v ω‖) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ∫⁻ ω, ‖s n ω - v ω‖ₑ ∂P) atTop (𝓝 0) :=
  Iff.rfl

/-- A map $v : \Omega \to H$ satisfies `IsBochnerIntegrable v P` iff it is
`MeasureTheory.Integrable v P`. -/
theorem isBochnerIntegrable_iff_integrable [NormedAddCommGroup H]
    {v : Ω → H} {P : Measure Ω} :
    IsBochnerIntegrable v P ↔ Integrable v P := by
  borelize H
  constructor
  · rintro ⟨s, hs, hs_int, hlim, hint⟩
    have hv_aesm : AEStronglyMeasurable v P :=
      isBochnerMeasurable_iff_aestronglyMeasurable.mp ⟨s, hs, hlim⟩
    obtain ⟨n, hn⟩ := (hint.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
    have hdiff_fin : HasFiniteIntegral (fun ω ↦ s n ω - v ω) P :=
      lt_trans hn ENNReal.one_lt_top
    have hdiff_int : Integrable (fun ω ↦ s n ω - v ω) P :=
      ⟨(hs_int n).aestronglyMeasurable.sub hv_aesm, hdiff_fin⟩
    exact ((hs_int n).sub hdiff_int).congr (Eventually.of_forall fun ω ↦ sub_sub_cancel _ _)
  · intro hv
    have hv_aesm := hv.aestronglyMeasurable
    let g := hv_aesm.mk v
    have hg_sm : StronglyMeasurable g := hv_aesm.stronglyMeasurable_mk
    have hg_meas : Measurable g := hg_sm.measurable
    have hg_int : Integrable g P := hv.congr hv_aesm.ae_eq_mk
    let S : Set H := Set.range g ∪ {0}
    have : SeparableSpace S :=
      (hg_sm.isSeparable_range.union (Set.finite_singleton (0 : H)).isSeparable).separableSpace
    let approx := SimpleFunc.approxOn g hg_meas S 0 (by simp [S])
    refine ⟨fun n ↦ approx n, fun n ↦
        isSimpleAE_iff_exists_simpleFunc_ae_eq.mpr ⟨approx n, EventuallyEq.rfl⟩,
      fun n ↦ SimpleFunc.integrable_approxOn_range hg_meas hg_int n, ?_, ?_⟩
    · filter_upwards [hv_aesm.ae_eq_mk] with ω hω
      rw [hω, ← tendsto_iff_norm_sub_tendsto_zero]
      have hmem : g ω ∈ closure S := subset_closure (by simp [S])
      exact SimpleFunc.tendsto_approxOn hg_meas (by simp [S]) hmem
    · have htend := SimpleFunc.tendsto_approxOn_range_L1_eNorm hg_meas hg_int
      refine htend.congr fun n ↦ lintegral_congr_ae ?_
      filter_upwards [hv_aesm.ae_eq_mk] with ω hω
      rw [hω]

/-- On a finite measure space, the integrability of the simple functions in `IsBochnerIntegrable`
holds automatically, matching the classical definition. -/
theorem isBochnerIntegrable_of_simpleAE [NormedAddCommGroup H]
    {v : Ω → H} {P : Measure Ω} [IsFiniteMeasure P] (s : ℕ → Ω → H)
    (hs : ∀ n, IsSimpleAE (s n) P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖s n ω - v ω‖) atTop (𝓝 0))
    (hint : Tendsto (fun n ↦ ∫⁻ ω, ‖s n ω - v ω‖ₑ ∂P) atTop (𝓝 0)) :
    IsBochnerIntegrable v P :=
  ⟨s, hs, fun n ↦ (hs n).integrable_of_isFiniteMeasure, hlim, hint⟩

/-- When $v$ is Bochner integrable, its approximating sequence also satisfies $\int_E \|s_n - v\|
\to 0$ over every measurable set $E \in \mathcal{F}$. -/
theorem IsBochnerIntegrable.exists_tendsto_setIntegral_norm [NormedAddCommGroup H]
    {v : Ω → H} {P : Measure Ω} (hv : IsBochnerIntegrable v P) :
    ∃ s : ℕ → Ω → H, (∀ n, IsSimpleAE (s n) P) ∧ (∀ n, Integrable (s n) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖s n ω - v ω‖) atTop (𝓝 0)) ∧
      ∀ E : Set Ω, MeasurableSet E → Tendsto (fun n ↦ ∫ ω in E, ‖s n ω - v ω‖ ∂P) atTop (𝓝 0) := by
  have hv_int : Integrable v P := isBochnerIntegrable_iff_integrable.mp hv
  obtain ⟨s, hs, hs_int, hlim, hint⟩ := hv
  refine ⟨s, hs, hs_int, hlim, fun E _ ↦ ?_⟩
  have hle : ∀ n, ∫ ω in E, ‖s n ω - v ω‖ ∂P ≤ (∫⁻ ω, ‖s n ω - v ω‖ₑ ∂P).toReal := fun n ↦ by
    have hsub_int : Integrable (fun ω ↦ s n ω - v ω) P := (hs_int n).sub hv_int
    calc ∫ ω in E, ‖s n ω - v ω‖ ∂P
        ≤ ∫ ω, ‖s n ω - v ω‖ ∂P :=
          setIntegral_le_integral hsub_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ = (∫⁻ ω, ‖s n ω - v ω‖ₑ ∂P).toReal :=
          integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable
  have hnonneg : ∀ n, 0 ≤ ∫ ω in E, ‖s n ω - v ω‖ ∂P :=
    fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have ht_top : Tendsto (fun n ↦ (∫⁻ ω, ‖s n ω - v ω‖ₑ ∂P).toReal) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun n ↦ ∫⁻ ω, ‖s n ω - v ω‖ₑ ∂P) atTop (𝓝 0)
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hint
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_top hnonneg hle

/-- The Bochner integral over a measurable set $E$ of a finite linear combination of indicators of
measurable sets of finite measure equals $\sum_{n=0}^{N-1} \mathbb{P}(E_n \cap E)\, e_n$. -/
theorem setIntegral_simpleAE_eq [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {v : Ω → H} {P : Measure Ω} {N : ℕ} {E : Fin N → Set Ω} {e : Fin N → H}
    (hE : ∀ n, MeasurableSet (E n)) (hfin : ∀ n, P (E n) ≠ ∞)
    (hv : ∀ᵐ ω ∂P, v ω = ∑ n : Fin N, (E n).indicator (fun _ ↦ e n) ω)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω in A, v ω ∂P = ∑ n : Fin N, P.real (E n ∩ A) • e n := by
  have hint_glob : ∀ n, Integrable ((E n).indicator fun _ ↦ e n) P := fun n ↦
    (integrable_indicator_iff (hE n)).mpr (integrableOn_const (hfin n))
  have hint : ∀ n, IntegrableOn ((E n).indicator fun _ ↦ e n) A P :=
    fun n ↦ (hint_glob n).integrableOn
  rw [setIntegral_congr_ae hA (hv.mono fun ω hω _ ↦ hω),
    integral_finsetSum Finset.univ fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← integral_indicator hA, Set.indicator_indicator, Set.inter_comm A (E n),
    integral_indicator ((hE n).inter hA), setIntegral_const]

/-- The Bochner expectation $\mathbb{E}(v) = \int_\Omega v \, d\mathbb{P}$ of $v : \Omega \to H$.
-/
@[expose]
noncomputable def expectation [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : Ω → H) (P : Measure Ω) : H :=
  ∫ ω, v ω ∂P

/-- Definitional formula for `expectation`. -/
theorem expectation_def [NormedAddCommGroup H] [NormedSpace ℝ H] (v : Ω → H) (P : Measure Ω) :
    expectation v P = ∫ ω, v ω ∂P := rfl

/-- The expectation operator $\mathbb{E} : L^2(\Omega, \mathcal{H}) \to \mathcal{H}$ sending an
equivalence class $v \in L^2(\Omega, \mathcal{H})$ to $\int_\Omega v \, d\mathbb{P}$. -/
@[expose]
noncomputable def expectationLp [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Measure Ω} (v : Ω →₂[P] H) : H :=
  ∫ ω, v ω ∂P

/-- Definitional formula for `expectationLp`. -/
theorem expectationLp_def [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (v : Ω →₂[P] H) :
    expectationLp v = ∫ ω, v ω ∂P := rfl

/-- Cauchy–Schwarz norm bound for `expectationLp` on a finite measure space:
$\|\mathbb{E}(v)\| \le \mathbb{P}(\Omega)^{1/2} \|v\|_{L^2(\Omega, \mathcal{H})}$. -/
theorem norm_expectationLp_le [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Measure Ω} [IsFiniteMeasure P] (v : Ω →₂[P] H) :
    ‖expectationLp v‖ ≤ (P.real Set.univ) ^ (1 / 2 : ℝ) * ‖v‖ := by
  rw [expectationLp_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hv2 : MemLp v 2 P := Lp.memLp v
  have h1_le : ∫ ω, ‖v ω‖ ∂P ≤
      ‖MemLp.toLp (fun _ : Ω ↦ (1 : ℝ)) (memLp_const (p := 2) (μ := P) 1)‖ * ‖v‖ := by
    have hnorm : MemLp (fun ω ↦ ‖v ω‖) 2 P := hv2.norm
    have hinner : ∫ ω, ‖v ω‖ ∂P =
        ⟪MemLp.toLp (fun _ : Ω ↦ (1 : ℝ)) (memLp_const (p := 2) (μ := P) 1),
          hnorm.toLp (fun ω ↦ ‖v ω‖)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (p := 2) (μ := P) (1 : ℝ)).coeFn_toLp, hnorm.coeFn_toLp]
        with ω h1ω h2ω
      rw [h1ω, h2ω, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_one]
    rw [hinner]
    refine (abs_le.mp (abs_real_inner_le_norm _ _)).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable v)]
  refine h1_le.trans_eq ?_
  congr 1
  rw [Lp.norm_toLp, eLpNorm_const' (1 : ℝ) (by norm_num) ENNReal.ofNat_ne_top]
  simp only [eNorm_one, one_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofNat, Measure.real]

/-- On a probability space, $\|\mathbb{E}(v)\| \le \|v\|_{L^2(\Omega, \mathcal{H})}$. -/
theorem norm_expectationLp_le_of_isProbabilityMeasure [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : Ω →₂[P] H) :
    ‖expectationLp v‖ ≤ ‖v‖ := by
  have h := norm_expectationLp_le v
  simpa [probReal_univ] using h

/-- Linearity and continuity of `expectationLp` on a finite measure space, packaged as a
continuous linear map $L^2(\Omega, \mathcal{H}) \to_L \mathcal{H}$. -/
@[expose]
noncomputable def expectationCLM
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Measure Ω) [IsFiniteMeasure P] : (Ω →₂[P] H) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := expectationLp
      map_add' := fun u v ↦ by
        rw [expectationLp_def, expectationLp_def, expectationLp_def]
        have hu : Integrable u P := (Lp.memLp u).integrable one_le_two
        have hv : Integrable v P := (Lp.memLp v).integrable one_le_two
        rw [← integral_add hu hv]
        exact integral_congr_ae (Lp.coeFn_add u v)
      map_smul' := fun c u ↦ by
        rw [expectationLp_def, expectationLp_def, RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Lp.coeFn_smul c u) }
    ((P.real Set.univ) ^ (1 / 2 : ℝ))
    norm_expectationLp_le

@[simp, grind =]
theorem expectationCLM_apply [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Measure Ω) [IsFiniteMeasure P] (v : Ω →₂[P] H) :
    expectationCLM P v = expectationLp v := rfl

/-- Constant embedding $\mathcal{H} \to_L L^2(\Omega, \mathcal{H})$ on a finite measure space. -/
noncomputable def constLp [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Measure Ω) [IsFiniteMeasure P] : H →L[ℝ] (Ω →₂[P] H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ MemLp.toLp (fun _ : Ω ↦ x) (memLp_const x)
      map_add' := fun x y ↦ by
        ext1
        filter_upwards [(memLp_const (p := 2) (μ := P) (x + y)).coeFn_toLp,
          Lp.coeFn_add (MemLp.toLp (fun _ : Ω ↦ x) (memLp_const x))
            (MemLp.toLp (fun _ : Ω ↦ y) (memLp_const y)),
          (memLp_const (p := 2) (μ := P) x).coeFn_toLp,
          (memLp_const (p := 2) (μ := P) y).coeFn_toLp] with ω hxy hadd hx hy
        rw [hxy, hadd, Pi.add_apply, hx, hy]
      map_smul' := fun c x ↦ by
        ext1
        filter_upwards [(memLp_const (p := 2) (μ := P) (c • x)).coeFn_toLp,
          Lp.coeFn_smul c (MemLp.toLp (fun _ : Ω ↦ x) (memLp_const x)),
          (memLp_const (p := 2) (μ := P) x).coeFn_toLp] with ω hcx hsmul hx
        rw [hcx, RingHom.id_apply, hsmul, Pi.smul_apply, hx] }
    ((P.real Set.univ) ^ (1 / 2 : ℝ))
    fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      rw [eLpNorm_const' x (by norm_num) ENNReal.ofNat_ne_top, ENNReal.toReal_mul, toReal_eNorm]
      simp only [ENNReal.toReal_rpow, ENNReal.toReal_ofNat, one_div, Measure.real]
      rw [mul_comm]

theorem coeFn_constLp [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Measure Ω} [IsFiniteMeasure P] (x : H) :
    (constLp P x : Ω → H) =ᵐ[P] fun _ ↦ x :=
  (memLp_const x).coeFn_toLp

@[simp]
theorem norm_constLp_of_isProbabilityMeasure [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Measure Ω} [IsProbabilityMeasure P] (x : H) :
    ‖constLp P x‖ = ‖x‖ := by
  have h1 : constLp P x = MemLp.toLp (fun _ : Ω ↦ x) (memLp_const x) := rfl
  rw [h1, Lp.norm_toLp, eLpNorm_const' x (by norm_num) ENNReal.ofNat_ne_top]
  simp

@[simp]
theorem expectationLp_constLp [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] (x : H) :
    expectationLp (constLp P x) = P.real Set.univ • x := by
  rw [expectationLp_def, integral_congr_ae (coeFn_constLp x), integral_const]

/-- Subtracting the constant expectation on a probability space yields a centered element of
$L^2(\Omega, \mathcal{H})$ with $\mathbb{E}(v - \mathbb{E}(v)) = 0$. -/
@[simp]
theorem expectationLp_centered [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : Ω →₂[P] H) :
    expectationLp (v - constLp P (expectationLp v)) = 0 := by
  rw [← expectationCLM_apply, map_sub, expectationCLM_apply, expectationCLM_apply,
    expectationLp_constLp, probReal_univ, one_smul, sub_self]

/-- Rank-one product $(Y, \varphi) \mapsto Y(\omega)\varphi$ in $L^2(\Omega, \mathcal{H})$,
constructed continuously and bilinearly via `ContinuousLinearMap.compLpL₂`. -/
@[expose]
noncomputable def rankLp [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (Y : Ω →₂[P] ℝ) (φ : H) : Ω →₂[P] H :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight φ).compLp Y

/-- Definitional formula for `rankLp`. -/
theorem rankLp_def [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (Y : Ω →₂[P] ℝ) (φ : H) :
    rankLp Y φ = ((ContinuousLinearMap.id ℝ ℝ).smulRight φ).compLp Y := rfl

theorem coeFn_rankLp [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (Y : Ω →₂[P] ℝ) (φ : H) :
    (rankLp Y φ : Ω → H) =ᵐ[P] fun ω ↦ Y ω • φ := by
  filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight φ).coeFn_compLp Y] with ω hω
  simpa [rankLp] using hω

@[simp]
theorem rankLp_zero_left [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω} (φ : H) :
    rankLp (0 : Ω →₂[P] ℝ) φ = 0 := by
  ext1
  filter_upwards [coeFn_rankLp (0 : Ω →₂[P] ℝ) φ, Lp.coeFn_zero ℝ 2 P, Lp.coeFn_zero H 2 P]
    with ω h1 h2 h3
  rw [h1, h2, h3, Pi.zero_apply, Pi.zero_apply, zero_smul]

@[simp]
theorem rankLp_zero_right [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (Y : Ω →₂[P] ℝ) :
    rankLp Y (0 : H) = 0 := by
  ext1
  filter_upwards [coeFn_rankLp Y (0 : H), Lp.coeFn_zero H 2 P] with ω h1 h2
  rw [h1, h2, Pi.zero_apply, smul_zero]

theorem rankLp_add_left [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (Y₁ Y₂ : Ω →₂[P] ℝ) (φ : H) :
    rankLp (Y₁ + Y₂) φ = rankLp Y₁ φ + rankLp Y₂ φ :=
  map_add (((ContinuousLinearMap.id ℝ ℝ).smulRight φ).compLpₗ 2 P) Y₁ Y₂

theorem rankLp_add_right [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (Y : Ω →₂[P] ℝ) (φ₁ φ₂ : H) :
    rankLp Y (φ₁ + φ₂) = rankLp Y φ₁ + rankLp Y φ₂ := by
  ext1
  filter_upwards [coeFn_rankLp Y (φ₁ + φ₂), Lp.coeFn_add (rankLp Y φ₁) (rankLp Y φ₂),
    coeFn_rankLp Y φ₁, coeFn_rankLp Y φ₂] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, smul_add]

@[simp]
theorem rankLp_smul_left [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (c : ℝ) (Y : Ω →₂[P] ℝ) (φ : H) :
    rankLp (c • Y) φ = c • rankLp Y φ :=
  map_smul (((ContinuousLinearMap.id ℝ ℝ).smulRight φ).compLpₗ 2 P) c Y

@[simp]
theorem rankLp_smul_right [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (c : ℝ) (Y : Ω →₂[P] ℝ) (φ : H) :
    rankLp Y (c • φ) = c • rankLp Y φ := by
  ext1
  filter_upwards [coeFn_rankLp Y (c • φ), Lp.coeFn_smul c (rankLp Y φ), coeFn_rankLp Y φ]
    with ω h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_comm]

theorem inner_rankLp [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω}
    (Y₁ Y₂ : Ω →₂[P] ℝ) (φ₁ φ₂ : H) :
    ⟪rankLp Y₁ φ₁, rankLp Y₂ φ₂⟫_ℝ = ⟪Y₁, Y₂⟫_ℝ * ⟪φ₁, φ₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (fun ω ↦ ⟪(rankLp Y₁ φ₁) ω, (rankLp Y₂ φ₂) ω⟫_ℝ) =ᵐ[P]
      fun ω ↦ (Y₁ ω * Y₂ ω) * ⟪φ₁, φ₂⟫_ℝ := by
    filter_upwards [coeFn_rankLp Y₁ φ₁, coeFn_rankLp Y₂ φ₂] with ω h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  rw [integral_congr_ae hcongr, integral_mul_const]
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm]

@[simp]
theorem norm_rankLp [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω}
    (Y : Ω →₂[P] ℝ) (φ : H) :
    ‖rankLp Y φ‖ = ‖Y‖ * ‖φ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
  rw [real_inner_self_eq_norm_sq _ |>.symm, inner_rankLp, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

@[simp]
theorem expectationLp_rankLp [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} (Y : Ω →₂[P] ℝ) (φ : H) :
    expectationLp (rankLp Y φ) = expectationLp Y • φ := by
  rw [expectationLp_def, expectationLp_def, integral_congr_ae (coeFn_rankLp Y φ)]
  exact integral_smul_const Y φ

/-- A **Karhunen–Loève Expansion (KLE)** of a square-integrable random element
$v \in L^2(\Omega, \mathcal{H})$ on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$:
$v = \mathbb{E}(v) + \sum_{r < R} \lambda_r^{1/2} Y_r \phi_r$ in $L^2(\Omega, \mathcal{H})$
with $R \in \mathbb{N} \cup \{\infty\}$, positive nonincreasing eigenvalues $\lambda_r > 0$
summing to $\|v - \mathbb{E}(v)\|_{L^2}^2$, zero-mean orthonormal stochastic coefficients $Y_r$,
and orthonormal principal components $\phi_r \in \mathcal{H}$. -/
structure KLE [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P] (v : Ω →₂[P] H) where
  /-- Expansion rank $R \in \mathbb{N} \cup \{\infty\}$. -/
  rank : ℕ∞
  /-- Positive nonincreasing eigenvalues $\lambda_r > 0$ ($0 \le r < R$). -/
  eigval : {r : ℕ // (r : ℕ∞) < rank} → ℝ
  /-- Zero-mean orthonormal stochastic components $Y_r \in L^2(\Omega)$. -/
  stoch : {r : ℕ // (r : ℕ∞) < rank} → (Ω →₂[P] ℝ)
  /-- Orthonormal principal components $\phi_r \in \mathcal{H}$. -/
  basis : {r : ℕ // (r : ℕ∞) < rank} → H
  /-- Positivity of all eigenvalues $\lambda_r > 0$. -/
  eigval_pos : ∀ r, 0 < eigval r
  /-- Nonincreasing ordering $\lambda_0 \ge \lambda_1 \ge \cdots$. -/
  eigval_antitone : Antitone eigval
  /-- Summability $\sum_r \lambda_r < \infty$. -/
  summable_eigval : Summable eigval
  /-- Total variance identity
  $\sum_r \lambda_r = \|v - \mathbb{E}(v)\|_{L^2(\Omega, \mathcal{H})}^2$. -/
  tsum_eigval : (∑' r, eigval r) = ‖v - constLp P (expectationLp v)‖ ^ 2
  /-- Zero-mean property $\mathbb{E}(Y_r) = 0$. -/
  stoch_mean_zero : ∀ r, expectationLp (stoch r) = 0
  /-- Orthonormality of $\{Y_r\}$ in $L^2(\Omega)$. -/
  stoch_orthonormal : Orthonormal ℝ stoch
  /-- Orthonormality of $\{\phi_r\}$ in $\mathcal{H}$. -/
  basis_orthonormal : Orthonormal ℝ basis
  /-- Unconditional $L^2(\Omega, \mathcal{H})$ convergence of
  $\sum_{r < R} \lambda_r^{1/2} Y_r \phi_r = v - \mathbb{E}(v)$. -/
  hasSum_expansion :
    HasSum (fun r ↦ Real.sqrt (eigval r) • rankLp (stoch r) (basis r))
      (v - constLp P (expectationLp v))

section KLEProperties

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω →₂[P] H}

/-- The centered random element $v - \mathbb{E}(v)$ equals the infinite/finite $L^2$-sum of
its KLE terms. -/
theorem KLE.centered_eq_tsum (K : KLE P v) :
    v - constLp P (expectationLp v) =
      ∑' r, Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r) :=
  K.hasSum_expansion.tsum_eq.symm

/-- Taking finite partial sums up to $N$ gives $L^2(\Omega, \mathcal{H})$ convergence of the
KLE partial sums to $v$. -/
theorem KLE.tendsto_partialSum (K : KLE P v) :
    Tendsto (fun N : ℕ ↦ constLp P (expectationLp v) +
      ∑ r ∈ (Finset.range N).subtype (fun r : ℕ ↦ (r : ℕ∞) < K.rank),
        Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r))
      atTop (𝓝 v) := by
  classical
  have ht : Tendsto
      (fun N : ℕ ↦ (Finset.range N).subtype (fun r : ℕ ↦ (r : ℕ∞) < K.rank))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun r ↦ r.1 + 1), fun n hn r hr ↦ ?_⟩
    rw [Finset.mem_subtype, Finset.mem_range]
    exact lt_of_lt_of_le (Nat.lt_succ_self r.1)
      ((Finset.le_sup (f := fun x ↦ x.1 + 1) hr).trans hn)
  have hsum : Tendsto (fun N : ℕ ↦
      ∑ r ∈ (Finset.range N).subtype (fun r : ℕ ↦ (r : ℕ∞) < K.rank),
        Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r))
      atTop (𝓝 (v - constLp P (expectationLp v))) :=
    K.hasSum_expansion.comp ht
  have hadd := (tendsto_const_nhds (x := constLp P (expectationLp v))).add hsum
  simpa [add_sub_cancel] using hadd

/-- Applying $\langle \cdot, \phi_r \rangle_{\mathcal{H}}$ to the centered expansion recovers
$\lambda_r^{1/2} Y_r$ in $L^2(\Omega)$. -/
theorem KLE.compLp_inner_basis (K : KLE P v) (r : {r : ℕ // (r : ℕ∞) < K.rank}) :
    ((innerSL ℝ (K.basis r)).compLp (v - constLp P (expectationLp v))) =
      Real.sqrt (K.eigval r) • K.stoch r := by
  classical
  let L : (Ω →₂[P] H) →L[ℝ] (Ω →₂[P] ℝ) := (innerSL ℝ (K.basis r)).compLpL 2 P
  have hL : HasSum (fun s ↦ L (Real.sqrt (K.eigval s) • rankLp (K.stoch s) (K.basis s)))
      (L (v - constLp P (expectationLp v))) :=
    K.hasSum_expansion.map L L.continuous
  have hterm : ∀ s, L (Real.sqrt (K.eigval s) • rankLp (K.stoch s) (K.basis s)) =
      if s = r then Real.sqrt (K.eigval r) • K.stoch r else 0 := by
    intro s
    have hL_rank : L (rankLp (K.stoch s) (K.basis s)) =
        ⟪K.basis r, K.basis s⟫_ℝ • K.stoch s := by
      ext1
      filter_upwards [(innerSL ℝ (K.basis r)).coeFn_compLpL (rankLp (K.stoch s) (K.basis s)),
        coeFn_rankLp (K.stoch s) (K.basis s),
        Lp.coeFn_smul ⟪K.basis r, K.basis s⟫_ℝ (K.stoch s)] with ω hLω hrω hsω
      rw [hLω, hsω, hrω, innerSL_apply_apply, inner_smul_right, Pi.smul_apply]
      simp [smul_eq_mul, mul_comm]
    have hL_rank' : L (rankLp (K.stoch s) (K.basis s)) =
        ⟪K.basis s, K.basis r⟫_ℝ • K.stoch s := by
      rw [hL_rank, real_inner_comm]
    rw [map_smul, hL_rank', (orthonormal_iff_ite.mp K.basis_orthonormal) s r]
    split_ifs with hrs
    · subst hrs; simp
    · simp
  have hsum_single : HasSum
      (fun s ↦ if s = r then Real.sqrt (K.eigval r) • K.stoch r else 0)
      (Real.sqrt (K.eigval r) • K.stoch r) :=
    hasSum_ite_eq r (Real.sqrt (K.eigval r) • K.stoch r)
  simp_rw [hterm] at hL
  exact hL.unique hsum_single

/-- Projecting the centered random element against a rank-one term $Y \phi_r$ gives
$\lambda_r^{1/2} \langle Y_r, Y \rangle_{L^2(\Omega)}$. -/
theorem KLE.coeff_eq_inner (K : KLE P v) (r : {r : ℕ // (r : ℕ∞) < K.rank})
    (Y : Ω →₂[P] ℝ) :
    ⟪v - constLp P (expectationLp v), rankLp Y (K.basis r)⟫_ℝ =
      Real.sqrt (K.eigval r) * ⟪K.stoch r, Y⟫_ℝ := by
  classical
  let φ : (Ω →₂[P] H) →L[ℝ] ℝ := innerSL ℝ (rankLp Y (K.basis r))
  have hsum : HasSum (fun s ↦ ⟪Real.sqrt (K.eigval s) • rankLp (K.stoch s) (K.basis s),
      rankLp Y (K.basis r)⟫_ℝ)
      ⟪v - constLp P (expectationLp v), rankLp Y (K.basis r)⟫_ℝ := by
    have h0 := K.hasSum_expansion.map φ φ.continuous
    simpa [φ, Function.comp_def, innerSL_apply_apply, real_inner_comm] using h0
  have hterm : ∀ s, ⟪Real.sqrt (K.eigval s) • rankLp (K.stoch s) (K.basis s),
      rankLp Y (K.basis r)⟫_ℝ =
      if s = r then Real.sqrt (K.eigval r) * ⟪K.stoch r, Y⟫_ℝ else 0 := by
    intro s
    rw [inner_smul_left, inner_rankLp, conj_trivial,
      (orthonormal_iff_ite.mp K.basis_orthonormal) s r]
    split_ifs with hsr
    · subst hsr; simp
    · simp
  simp_rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq r _)

end KLEProperties

end BochnerAndL2

end Papers.arxiv_2604_12042
