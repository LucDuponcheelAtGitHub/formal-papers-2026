module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "Càdlàguity and
   compactness in submetric spaces", arXiv:2609.33841, https://arxiv.org/abs/2609.33841v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33841.CompactnessProperties
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Regular Submetric Spaces and Compactness Criteria for Càdlàg Trajectories

This module formalizes Section 4 (`Cadlaguity_ArXiv.tex:368–554`) of Adam Jakubowski,
*Càdlàguity and compactness in submetric spaces* (`arXiv:2609.33841v1`), under standard Lean
axioms; the concrete Skorokhod $S$-topology construction and regularity proof for Example 4.11 are
completed in `Papers.arxiv_2609_33841.SkorokhodSTopology`.

## Main declarations

- `Papers.arxiv_2609_33841.closure_eq_metric_closure_and_seqLimits`: Theorem 4.1,
  identifying the topological closure of a relatively sequentially compact subset of a submetric
  space with its metric closure and with the set of limits of convergent sequences in the subset.
- `Papers.arxiv_2609_33841.isCompact_closure_of_isRelativelySeqCompact`: Corollary 4.2.
- `Papers.arxiv_2609_33841.jansonTrajectory`, `Papers.arxiv_2609_33841.jansonLiteralTrajectory`:
  Janson's trajectory on `[0, 1]` into `SmirnovReal` (Example 4.4) and discrepancy witnesses for
  `x(1) = 1` and `K_x = [0, 1]`.
- `Papers.arxiv_2609_33841.IsRegularSubmetricSpace`: Definition 4.6.
- `Papers.arxiv_2609_33841.IsSeqLowerSemicontinuous`,
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_of_seqLowerSemicontinuous`: Theorem 4.9
  (regularity from a family of sequentially lower semicontinuous functionals characterizing relative
  sequential compactness).
- `Papers.arxiv_2609_33841.isSeqLowerSemicontinuous_norm_separableHilbertWeak`,
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_separableHilbertWeak`: Example 4.10
  (regularity of a separable Hilbert space in its weak topology).
- `Papers.arxiv_2609_33841.uniformNormOn`, `Papers.arxiv_2609_33841.upcrossingsOn`,
  `Papers.arxiv_2609_33841.oscillationsOn`, `Papers.arxiv_2609_33841.totalVariationOn`,
  `Papers.arxiv_2609_33841.stieltjesIntegralOn`, `Papers.arxiv_2609_33841.weakStarBVConvergesOn`,
  `Papers.arxiv_2609_33841.IsSConvergentOn`,
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_of_sTopology_criteria`: Example 4.11
  functionals, sequential $S$-convergence on `[0, T]`, and abstract regularity criterion
  (concrete $S$-topology and unconditional regularity proved in `SkorokhodSTopology.lean`).
- `Papers.arxiv_2609_33841.isRegularSubmetricSpace_of_regularSpace_of_sequentialSpace`,
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_of_regularSpace_of_firstCountableTopology`:
  Proposition 4.13 (regular submetric spaces from regular sequential or regular first-countable
  submetric spaces).

## Source correspondence

- Theorem 4.1 (`Cadlaguity_ArXiv.tex:379–391`):
  `Papers.arxiv_2609_33841.closure_eq_metric_closure_and_seqLimits`.
- Corollary 4.2 (`Cadlaguity_ArXiv.tex:392–397`):
  `Papers.arxiv_2609_33841.isCompact_closure_of_isRelativelySeqCompact`.
- Example 4.4 (`Cadlaguity_ArXiv.tex:402–412`): `Papers.arxiv_2609_33841.jansonTrajectory`,
  `Papers.arxiv_2609_33841.jansonLiteralTrajectory`.
- Definition 4.6 (`Cadlaguity_ArXiv.tex:416–418`):
  `Papers.arxiv_2609_33841.IsRegularSubmetricSpace`.
- Theorem 4.9 (`Cadlaguity_ArXiv.tex:435–452`): `Papers.arxiv_2609_33841.IsSeqLowerSemicontinuous`,
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_of_seqLowerSemicontinuous`.
- Example 4.10 (`Cadlaguity_ArXiv.tex:454–462`):
  `Papers.arxiv_2609_33841.isSeqLowerSemicontinuous_norm_separableHilbertWeak`,
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_separableHilbertWeak`.
- Example 4.11 (`Cadlaguity_ArXiv.tex:463–516`): `Papers.arxiv_2609_33841.uniformNormOn`,
  `Papers.arxiv_2609_33841.upcrossingsOn`, `Papers.arxiv_2609_33841.oscillationsOn`,
  `Papers.arxiv_2609_33841.totalVariationOn`, `Papers.arxiv_2609_33841.stieltjesIntegralOn`,
  `Papers.arxiv_2609_33841.weakStarBVConvergesOn`, `Papers.arxiv_2609_33841.IsSConvergentOn`,
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_of_sTopology_criteria`
  (continued in `Papers.arxiv_2609_33841.SkorokhodSTopology`).
- Proposition 4.13 (`Cadlaguity_ArXiv.tex:526–553`):
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_of_regularSpace_of_sequentialSpace`,
  `Papers.arxiv_2609_33841.isRegularSubmetricSpace_of_regularSpace_of_firstCountableTopology`.

## Formalization Notes

- In Example 4.4 (`Cadlaguity_ArXiv.tex:403–411`), $Z = \{1/n \mid n \in \mathbb{N}_+\}$ contains
  $1 = 1/1$, while Eq. (6) sets $x(1) = 1$, placing $1 \in V_x \cap Z$ contrary to
  $V_x \cap Z = \emptyset$ (`jansonLiteralEndpoint_mem_inter`). Setting `jansonTrajectory 1 = 0`
  preserves càdlàguity and $x(1-) = 1 \in K_x$ while ensuring $V_x \cap Z = \emptyset$ and
  $Z \subseteq K_x$. Moreover, $K_x \neq [0, 1]$ for both `jansonTrajectory` and
  `jansonLiteralTrajectory` (e.g., $5/8 \in [0, 1] \setminus K_x$, proved in
  `fiveEighths_notMem_extendedCadlagValues_jansonTrajectory` and
  `fiveEighths_notMem_extendedCadlagValues_jansonLiteralTrajectory`), while $Z \subseteq K_x$ still
  yields non-compactness of $K_x$.
-/

public section

namespace Papers.arxiv_2609_33841

open Filter TopologicalSpace
open scoped Topology ENNReal

private lemma tendsto_of_top_le' {X : Type*} {t₁ t₂ : TopologicalSpace X} (hle : t₂ ≤ t₁)
    {u : ℕ → X} {x₀ : X} (hu : Tendsto u atTop (@nhds X t₂ x₀)) :
    Tendsto u atTop (@nhds X t₁ x₀) := by
  rw [@tendsto_nhds X t₁]
  intro U hU hxU
  exact (@tendsto_nhds X t₂).mp hu U (hle U hU) hxU

private lemma metric_tendsto_nhds_iff {X : Type*} [MetricSpace X] {u : ℕ → X} {x₀ : X} :
    Tendsto u atTop (𝓝 x₀) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, dist (u n) x₀ < ε :=
  Metric.tendsto_nhds

private lemma metric_tendsto_nhds_unique {X : Type*} [MetricSpace X] {u : ℕ → X} {y₀ x₀ : X}
    (hy₀ : Tendsto u atTop (𝓝 y₀)) (hx₀ : Tendsto u atTop (𝓝 x₀)) : y₀ = x₀ :=
  tendsto_nhds_unique hy₀ hx₀

private lemma metric_isSeqCompact_closure_of_isRelativelySeqCompact {X : Type*} [MetricSpace X]
    {J : Set X} (hJ : IsRelativelySeqCompact J) : IsSeqCompact (closure J) :=
  ((isConditionallyCompact_def J).mp
    (isRelativelySeqCompact_iff_isConditionallyCompact.mp hJ)).isSeqCompact

private lemma metric_isClosed_of_isCompact {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) : IsClosed K :=
  hK.isClosed

private lemma exists_monotone_or_antitone_subseq (t : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (t ∘ φ) ∨ Antitone (t ∘ φ)) := by
  classical
  let P : Set ℕ := {n : ℕ | ∀ m : ℕ, n < m → t m ≤ t n}
  by_cases hP : P.Infinite
  · have h_ex : ∀ a : ℕ, ∃ b : ℕ, a < b ∧ b ∈ P := by
      intro a
      by_contra hall
      push Not at hall
      have hsub : P ⊆ (Finset.range (a + 1) : Set ℕ) := by
        intro b hb
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        exact hall b (by omega) hb
      exact hP ((Finset.finite_toSet (Finset.range (a + 1))).subset hsub)
    choose next hnext_gt hnext_P using h_ex
    let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k)
    have hφ_P : ∀ k : ℕ, φ k ∈ P := by
      intro k
      cases k with
      | zero => exact hnext_P 0
      | succ k => exact hnext_P (φ k)
    refine ⟨φ, hφ_mono, Or.inr fun a b hab ↦ ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact hφ_P a (φ b) (hφ_mono hlt)
  · rw [Set.not_infinite] at hP
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → n ∉ P := by
      by_cases hne : hP.toFinset.Nonempty
      · refine ⟨hP.toFinset.sup id + 1, fun n hn hnP ↦ ?_⟩
        have hmem : n ∈ hP.toFinset := hP.mem_toFinset.mpr hnP
        have hle : n ≤ hP.toFinset.sup id := Finset.le_sup (f := id) hmem
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, fun n _ hnP ↦ ?_⟩
        have hmem : n ∈ hP.toFinset := hP.mem_toFinset.mpr hnP
        rw [hne] at hmem
        exact Finset.notMem_empty n hmem
    have h_step : ∀ n : ℕ, M ≤ n → ∃ m : ℕ, n < m ∧ t n < t m := by
      intro n hn
      have hnotP := hM n hn
      simp only [P, Set.mem_ofPred_eq, not_forall, not_le] at hnotP
      rcases hnotP with ⟨m, hnm, htm⟩
      exact ⟨m, hnm, htm⟩
    let step : ℕ → ℕ := fun n ↦ if h : M ≤ n then Classical.choose (h_step n h) else M
    let φ : ℕ → ℕ := Nat.rec M (fun _ prev ↦ step prev)
    have hφ_ge : ∀ k : ℕ, M ≤ φ k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        change M ≤ step (φ k)
        simp only [step, ih, ↓reduceDIte]
        exact le_of_lt (ih.trans_lt (Classical.choose_spec (h_step (φ k) ih)).1)
    have hφ_succ : ∀ k : ℕ, φ k < φ (k + 1) ∧ t (φ k) < t (φ (k + 1)) := by
      intro k
      change φ k < step (φ k) ∧ t (φ k) < t (step (φ k))
      have hge := hφ_ge k
      simp only [step, hge, ↓reduceDIte]
      exact Classical.choose_spec (h_step (φ k) hge)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hφ_succ k).1
    refine ⟨φ, hφ_mono, Or.inl fun a b hab ↦ ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (strictMono_nat_of_lt_succ (fun k ↦ (hφ_succ k).2) hlt)

section CadlagRelativeCompactness

/-- Introductory paragraph of Section 4 (`Cadlaguity_ArXiv.tex:368–370`): for any càdlàg
function `x : ℝ → X` on `[0, T]` with values in a topological space `X`, the set of values
`V_x = {x(t) | t ∈ [0, T]}` is relatively sequentially compact. -/
theorem isRelativelySeqCompact_cadlagValues {X : Type*} [TopologicalSpace X] {T : ℝ}
    (_hT : 0 ≤ T) {x : ℝ → X} (hx : IsCadlagOn T x) :
    IsRelativelySeqCompact (cadlagValues T x) := by
  have hx' := (isCadlagOn_def T x).mp hx
  rw [isRelativelySeqCompact_def, cadlagValues_def]
  intro u hu
  have hex : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) T, x t = u n := fun n ↦ hu n
  choose t ht_mem hxt using hex
  rcases exists_monotone_or_antitone_subseq t with ⟨φ, hφ_mono, hmono | hanti⟩
  · let s : ℕ → ℝ := t ∘ φ
    have hs_mem : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) T := fun k ↦ ht_mem (φ k)
    have hbdd : BddAbove (Set.range s) := ⟨T, by rintro _ ⟨k, rfl⟩; exact (hs_mem k).2⟩
    let t₀ : ℝ := ⨆ k : ℕ, s k
    have ht₀_lim : Tendsto s atTop (𝓝 t₀) := tendsto_atTop_ciSup hmono hbdd
    have ht₀_le_T : t₀ ≤ T := ciSup_le fun k ↦ (hs_mem k).2
    by_cases heq : ∃ k₀ : ℕ, s k₀ = t₀
    · rcases heq with ⟨k₀, hk₀⟩
      refine ⟨x t₀, φ, hφ_mono, tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_⟩
      have hsk_eq : s k = t₀ := le_antisymm (le_ciSup hbdd k) (hk₀ ▸ hmono hk)
      rw [Function.comp_apply, ← hxt (φ k)]
      change x (s k) = x t₀
      rw [hsk_eq]
    · push Not at heq
      have hlt : ∀ k : ℕ, s k < t₀ := fun k ↦ lt_of_le_of_ne (le_ciSup hbdd k) (heq k)
      have ht₀_pos : 0 < t₀ := lt_of_le_of_lt (hs_mem 0).1 (hlt 0)
      rcases hx'.2 t₀ ⟨ht₀_pos, ht₀_le_T⟩ with ⟨l, hl⟩
      have hs_within : Tendsto s atTop (𝓝[<] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s ht₀_lim
          (Eventually.of_forall hlt)
      refine ⟨l, φ, hφ_mono, ?_⟩
      have hcomp : Tendsto (fun k ↦ x (s k)) atTop (𝓝 l) := hl.comp hs_within
      simpa [Function.comp_def, s, hxt] using hcomp
  · let s : ℕ → ℝ := t ∘ φ
    have hs_mem : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) T := fun k ↦ ht_mem (φ k)
    have hbdd : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hs_mem k).1⟩
    let t₀ : ℝ := ⨅ k : ℕ, s k
    have ht₀_lim : Tendsto s atTop (𝓝 t₀) := tendsto_atTop_ciInf hanti hbdd
    have h0_le_t₀ : 0 ≤ t₀ := le_ciInf fun k ↦ (hs_mem k).1
    by_cases heq : ∃ k₀ : ℕ, s k₀ = t₀
    · rcases heq with ⟨k₀, hk₀⟩
      refine ⟨x t₀, φ, hφ_mono, tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_⟩
      have hsk_eq : s k = t₀ := le_antisymm (hk₀ ▸ hanti hk) (ciInf_le hbdd k)
      rw [Function.comp_apply, ← hxt (φ k)]
      change x (s k) = x t₀
      rw [hsk_eq]
    · push Not at heq
      have hgt : ∀ k : ℕ, t₀ < s k := fun k ↦ lt_of_le_of_ne (ciInf_le hbdd k) (Ne.symm (heq k))
      have ht₀_lt_T : t₀ < T := lt_of_lt_of_le (hgt 0) (hs_mem 0).2
      have hright : ContinuousWithinAt x (Set.Ioi t₀) t₀ := hx'.1 t₀ ⟨h0_le_t₀, ht₀_lt_T⟩
      have hs_within : Tendsto s atTop (𝓝[>] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s ht₀_lim
          (Eventually.of_forall hgt)
      refine ⟨x t₀, φ, hφ_mono, ?_⟩
      have hcomp : Tendsto (fun k ↦ x (s k)) atTop (𝓝 (x t₀)) := hright.tendsto.comp hs_within
      simpa [Function.comp_def, s, hxt] using hcomp

/-- Theorem 4.1: in a submetrizable space, for any relatively sequentially compact
subset `J` and any compatible metric `d`, the closure of `J` coincides with the metric closure of
`J` and consists of the limits of convergent sequences of elements of `J`. -/
theorem closure_eq_metric_closure_and_seqLimits {X : Type*} [tX : TopologicalSpace X]
    {J : Set X} (hJ : IsRelativelySeqCompact J) (d : MetricSpace X)
    (hd : IsCompatibleMetric d) :
    @closure X tX J = @closure X d.toUniformSpace.toTopologicalSpace J ∧
      @closure X tX J = {x₀ : X | ∃ u : ℕ → X, (∀ n : ℕ, u n ∈ J) ∧ Tendsto u atTop (𝓝 x₀)} := by
  have hle : tX ≤ d.toUniformSpace.toTopologicalSpace := (@isCompatibleMetric_def X tX d).mp hd
  let S : Set X := {x₀ : X | ∃ u : ℕ → X, (∀ n : ℕ, u n ∈ J) ∧ Tendsto u atTop (𝓝 x₀)}
  have hcl_le_d : @closure X tX J ⊆ @closure X d.toUniformSpace.toTopologicalSpace J := by
    refine @closure_minimal X tX J (@closure X d.toUniformSpace.toTopologicalSpace J)
      (@subset_closure X d.toUniformSpace.toTopologicalSpace J) ?_
    rw [← @isOpen_compl_iff X _ tX]
    exact hle _ ((@isOpen_compl_iff X _ d.toUniformSpace.toTopologicalSpace).mpr
      (@isClosed_closure X d.toUniformSpace.toTopologicalSpace J))
  have hd_le_S : @closure X d.toUniformSpace.toTopologicalSpace J ⊆ S := by
    intro x₀ hx₀
    have hex : ∀ n : ℕ, ∃ y ∈ J, @dist X d.toDist y x₀ < 1 / ((n : ℝ) + 1) := by
      intro n
      rcases (@Metric.mem_closure_iff X d.toPseudoMetricSpace J x₀).mp hx₀
        (1 / ((n : ℝ) + 1)) (by positivity) with ⟨y, hyJ, hydist⟩
      rw [@dist_comm X d.toPseudoMetricSpace x₀ y] at hydist
      exact ⟨y, hyJ, hydist⟩
    choose u huJ hudist using hex
    rcases (isRelativelySeqCompact_def J).mp hJ u huJ with ⟨y₀, φ, hφ_mono, hlim_tX⟩
    have hlim_td_y₀ : Tendsto (u ∘ φ) atTop (@nhds X d.toUniformSpace.toTopologicalSpace y₀) :=
      tendsto_of_top_le' hle hlim_tX
    have hlim_td_x₀ : Tendsto (u ∘ φ) atTop (@nhds X d.toUniformSpace.toTopologicalSpace x₀) := by
      rw [@metric_tendsto_nhds_iff X d]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop N] with k hk
      have hφk : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
      have hsmall : 1 / ((φ k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hN1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact (hudist (φ k)).trans hsmall
    have hy₀_eq : y₀ = x₀ := @metric_tendsto_nhds_unique X d (u ∘ φ) y₀ x₀ hlim_td_y₀ hlim_td_x₀
    exact ⟨u ∘ φ, fun k ↦ huJ (φ k), hy₀_eq ▸ hlim_tX⟩
  have hS_le_cl : S ⊆ @closure X tX J := by
    rintro x₀ ⟨u, huJ, hlim⟩
    exact mem_of_isClosed_of_tendsto isClosed_closure (fun n ↦ subset_closure (huJ n)) hlim
  exact ⟨Set.Subset.antisymm hcl_le_d (hd_le_S.trans hS_le_cl),
    Set.Subset.antisymm (hcl_le_d.trans hd_le_S) hS_le_cl⟩

/-- Metric-free consequence of Theorem 4.1: in a submetrizable space, the closure
of a relatively sequentially compact set `J` equals the set of sequential limits from `J`. -/
theorem closure_eq_seqLimits {X : Type*} [TopologicalSpace X] (hX : IsSubmetrizableSpace X)
    {J : Set X} (hJ : IsRelativelySeqCompact J) :
    closure J = {x₀ : X | ∃ u : ℕ → X, (∀ n : ℕ, u n ∈ J) ∧ Tendsto u atTop (𝓝 x₀)} := by
  rcases (isSubmetrizableSpace_iff_exists_isCompatibleMetric X).mp hX with ⟨d, hd⟩
  exact (closure_eq_metric_closure_and_seqLimits hJ d hd).2

/-- Corollary 4.2: in a submetrizable space, if the closure of `J` is relatively
sequentially compact, then `closure J` is compact. -/
theorem isCompact_closure_of_isRelativelySeqCompact {X : Type*} [TopologicalSpace X]
    (hX : IsSubmetrizableSpace X) {J : Set X} (hcl : IsRelativelySeqCompact (closure J)) :
    IsCompact (closure J) := by
  rw [isCompact_iff_isSeqCompact hX]
  intro u hu
  rcases (isRelativelySeqCompact_def (closure J)).mp hcl u hu with ⟨x₀, φ, hφ, hlim⟩
  exact ⟨x₀, mem_of_isClosed_of_tendsto isClosed_closure (fun k ↦ hu (φ k)) hlim, φ, hφ, hlim⟩

/-- Remark (L399–401): in a submetrizable space, for any càdlàg function `x` on `[0, T]`, the
closure of `V_x = cadlagValues T x` equals `K_x = extendedCadlagValues T x`. -/
theorem closure_cadlagValues_eq_extendedCadlagValues {X : Type*} [TopologicalSpace X] [Nonempty X]
    (hX : IsSubmetrizableSpace X) {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} (hx : IsCadlagOn T x) :
    closure (cadlagValues T x) = extendedCadlagValues T x := by
  have : T2Space X := hX.t2Space
  have hx' := (isCadlagOn_def T x).mp hx
  have hrel : IsRelativelySeqCompact (cadlagValues T x) :=
    isRelativelySeqCompact_cadlagValues hT hx
  rw [closure_eq_seqLimits hX hrel, extendedCadlagValues_def, cadlagValues_def]
  ext x₀
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ⟨u, huV, hlim⟩
    choose t ht_mem hxt using huV
    rcases exists_monotone_or_antitone_subseq t with ⟨φ, hφ_mono, hmono | hanti⟩
    · let s : ℕ → ℝ := t ∘ φ
      have hs_mem : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) T := fun k ↦ ht_mem (φ k)
      have hbdd : BddAbove (Set.range s) := ⟨T, by rintro _ ⟨k, rfl⟩; exact (hs_mem k).2⟩
      let t₀ : ℝ := ⨆ k : ℕ, s k
      have ht₀_lim : Tendsto s atTop (𝓝 t₀) := tendsto_atTop_ciSup hmono hbdd
      have ht₀_le_T : t₀ ≤ T := ciSup_le fun k ↦ (hs_mem k).2
      have h0_le_t₀ : 0 ≤ t₀ := (hs_mem 0).1.trans (le_ciSup hbdd 0)
      by_cases heq : ∃ k₀ : ℕ, s k₀ = t₀
      · rcases heq with ⟨k₀, hk₀⟩
        have hconst : Tendsto (u ∘ φ) atTop (𝓝 (x t₀)) :=
          tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ by
            have hsk_eq : s k = t₀ := le_antisymm (le_ciSup hbdd k) (hk₀ ▸ hmono hk)
            rw [Function.comp_apply, ← hxt (φ k)]
            change x (s k) = x t₀
            rw [hsk_eq]
        have hx₀_eq : x₀ = x t₀ :=
          tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) hconst
        exact Or.inl ⟨t₀, ⟨h0_le_t₀, ht₀_le_T⟩, hx₀_eq.symm⟩
      · push Not at heq
        have hlt : ∀ k : ℕ, s k < t₀ := fun k ↦ lt_of_le_of_ne (le_ciSup hbdd k) (heq k)
        have ht₀_pos : 0 < t₀ := lt_of_le_of_lt (hs_mem 0).1 (hlt 0)
        rcases hx'.2 t₀ ⟨ht₀_pos, ht₀_le_T⟩ with ⟨l, hl⟩
        have hs_within : Tendsto s atTop (𝓝[<] t₀) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s ht₀_lim
            (Eventually.of_forall hlt)
        have hcomp : Tendsto (u ∘ φ) atTop (𝓝 l) := by
          have h1 : Tendsto (fun k ↦ x (s k)) atTop (𝓝 l) := hl.comp hs_within
          simpa [Function.comp_def, s, hxt] using h1
        have hx₀_eq : x₀ = l := tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) hcomp
        have hl_eq : leftLimitVal x t₀ = l := hl.limUnder_eq
        exact Or.inr ⟨t₀, ⟨ht₀_pos, ht₀_le_T⟩, hl_eq.trans hx₀_eq.symm⟩
    · let s : ℕ → ℝ := t ∘ φ
      have hs_mem : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) T := fun k ↦ ht_mem (φ k)
      have hbdd : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hs_mem k).1⟩
      let t₀ : ℝ := ⨅ k : ℕ, s k
      have ht₀_lim : Tendsto s atTop (𝓝 t₀) := tendsto_atTop_ciInf hanti hbdd
      have h0_le_t₀ : 0 ≤ t₀ := le_ciInf fun k ↦ (hs_mem k).1
      have ht₀_le_T : t₀ ≤ T := (ciInf_le hbdd 0).trans (hs_mem 0).2
      by_cases heq : ∃ k₀ : ℕ, s k₀ = t₀
      · rcases heq with ⟨k₀, hk₀⟩
        have hconst : Tendsto (u ∘ φ) atTop (𝓝 (x t₀)) :=
          tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ by
            have hsk_eq : s k = t₀ := le_antisymm (hk₀ ▸ hanti hk) (ciInf_le hbdd k)
            rw [Function.comp_apply, ← hxt (φ k)]
            change x (s k) = x t₀
            rw [hsk_eq]
        have hx₀_eq : x₀ = x t₀ :=
          tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) hconst
        exact Or.inl ⟨t₀, ⟨h0_le_t₀, ht₀_le_T⟩, hx₀_eq.symm⟩
      · push Not at heq
        have hgt : ∀ k : ℕ, t₀ < s k := fun k ↦ lt_of_le_of_ne (ciInf_le hbdd k) (Ne.symm (heq k))
        have ht₀_lt_T : t₀ < T := lt_of_lt_of_le (hgt 0) (hs_mem 0).2
        have hright : ContinuousWithinAt x (Set.Ioi t₀) t₀ := hx'.1 t₀ ⟨h0_le_t₀, ht₀_lt_T⟩
        have hs_within : Tendsto s atTop (𝓝[>] t₀) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s ht₀_lim
            (Eventually.of_forall hgt)
        have hcomp : Tendsto (u ∘ φ) atTop (𝓝 (x t₀)) := by
          have h1 : Tendsto (fun k ↦ x (s k)) atTop (𝓝 (x t₀)) := hright.tendsto.comp hs_within
          simpa [Function.comp_def, s, hxt] using h1
        have hx₀_eq : x₀ = x t₀ :=
          tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) hcomp
        exact Or.inl ⟨t₀, ⟨h0_le_t₀, ht₀_le_T⟩, hx₀_eq.symm⟩
  · rintro (hx₀V | ⟨t, ⟨ht0, htT⟩, rfl⟩)
    · exact ⟨fun _ ↦ x₀, fun _ ↦ hx₀V, tendsto_const_nhds⟩
    · rcases hx'.2 t ⟨ht0, htT⟩ with ⟨l, hl⟩
      have hl_eq : leftLimitVal x t = l := hl.limUnder_eq
      let s : ℕ → ℝ := fun n ↦ t - t / ((n : ℝ) + 2)
      have hs_lt : ∀ n : ℕ, s n < t := fun n ↦ sub_lt_self t (by positivity)
      have hs_nonneg : ∀ n : ℕ, 0 ≤ s n := by
        intro n
        have hdiv : t / ((n : ℝ) + 2) ≤ t := div_le_self ht0.le (by linarith)
        dsimp only [s]
        linarith
      have hs_lim : Tendsto s atTop (𝓝 t) := by
        have hdiv0 : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [s] using tendsto_const_nhds.sub hdiv0
      have hs_within : Tendsto s atTop (𝓝[<] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
          (Eventually.of_forall hs_lt)
      refine ⟨fun n ↦ x (s n), fun n ↦ ⟨s n, ⟨hs_nonneg n, (hs_lt n).le.trans htT⟩, rfl⟩, ?_⟩
      rw [hl_eq]
      exact hl.comp hs_within

end CadlagRelativeCompactness

section ExampleJanson

/-- Janson's trajectory on `[0, 1]` into `SmirnovReal` (Example 4.4, L402–412):
`jansonTrajectory 0 = 0`, `jansonTrajectory t = (t + 1 / (n + 1)) / 2` for
`t ∈ [1 / (n + 2), 1 / (n + 1))` (`n : ℕ`), and `jansonTrajectory 1 = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def jansonTrajectory (t : ℝ) : SmirnovReal :=
  if 0 < t ∧ t < 1 then
    let n : ℕ := Nat.ceil (1 / t) - 2
    (t + 1 / ((n : ℝ) + 1)) / 2
  else
    0

private lemma jansonTrajectory_interval_eq {n : ℕ} {t : ℝ}
    (ht1 : 1 / ((n : ℝ) + 2) ≤ t) (ht2 : t < 1 / ((n : ℝ) + 1)) :
    jansonTrajectory t = (t + 1 / ((n : ℝ) + 1)) / 2 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hn1_ge_one : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have ht_lt_one : t < 1 := lt_of_lt_of_le ht2 ((div_le_one (by positivity)).mpr hn1_ge_one)
  have hceil_eq : Nat.ceil (1 / t) = n + 2 := by
    rw [Nat.ceil_eq_iff (by omega)]
    have hgt : ((n + 2 - 1 : ℕ) : ℝ) < 1 / t := by
      have hcast : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        have : n + 2 - 1 = n + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      rw [hcast, lt_div_iff₀ ht_pos]
      have hmul : t * ((n : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).mp ht2
      linarith
    have hle : 1 / t ≤ ((n + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ ht_pos]
      have hmul : 1 ≤ t * ((n : ℝ) + 2) := (div_le_iff₀ (by positivity)).mp ht1
      push_cast
      linarith
    exact ⟨hgt, hle⟩
  simp only [jansonTrajectory, ht_pos, ht_lt_one, and_self, ↓reduceIte, hceil_eq]
  have hsub : n + 2 - 2 = n := by omega
  rw [hsub]

private lemma jansonTrajectory_interval_bounds {n : ℕ} {t : ℝ}
    (ht1 : 1 / ((n : ℝ) + 2) ≤ t) (ht2 : t < 1 / ((n : ℝ) + 1)) :
    1 / ((n : ℝ) + 2) < jansonTrajectory t ∧ jansonTrajectory t < 1 / ((n : ℝ) + 1) := by
  rw [jansonTrajectory_interval_eq ht1 ht2]
  have hstep : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor <;> linarith

private lemma exists_nat_interval_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 2) ≤ t ∧ t < 1 / ((n : ℝ) + 1) := by
  let m : ℕ := Nat.ceil (1 / t)
  have hm_gt : (1 : ℝ) < (m : ℝ) :=
    lt_of_lt_of_le ((one_lt_div ht0).mpr ht1) (Nat.le_ceil (1 / t))
  have hm_ge2 : 2 ≤ m := by
    have : 1 < m := (Nat.cast_lt (α := ℝ)).mp (by simpa using hm_gt)
    omega
  refine ⟨m - 2, ?_, ?_⟩
  · have hm_cast : (((m - 2 : ℕ) : ℝ) + 2) = (m : ℝ) := by
      have : m - 2 + 2 = m := by omega
      have h1 : ((m - 2 + 2 : ℕ) : ℝ) = (m : ℝ) := congrArg Nat.cast this
      push_cast at h1
      exact h1
    rw [hm_cast, div_le_iff₀ (by positivity)]
    have hceil : 1 ≤ (m : ℝ) * t := (div_le_iff₀ ht0).mp (Nat.le_ceil (1 / t))
    linarith
  · have hm_cast : (((m - 2 : ℕ) : ℝ) + 1) = (m : ℝ) - 1 := by
      have : m - 2 + 1 = m - 1 := by omega
      have h1 : ((m - 2 + 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := congrArg Nat.cast this
      push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at h1
      exact h1
    rw [hm_cast, lt_div_iff₀ (by positivity)]
    have hm1_lt : ((m : ℝ) - 1) < 1 / t := by
      have hm1 := (Nat.ceil_eq_iff (show m ≠ 0 by omega)).mp rfl |>.1
      push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at hm1
      exact hm1
    have hmul2 : ((m : ℝ) - 1) * t < 1 := (lt_div_iff₀ ht0).mp hm1_lt
    linarith

/-- In Example 4.4, the value set `V_x = cadlagValues 1 jansonTrajectory` is disjoint
from `smirnovZ`. -/
theorem disjoint_cadlagValues_jansonTrajectory_smirnovZ :
    Disjoint (cadlagValues 1 jansonTrajectory) smirnovZ := by
  rw [Set.disjoint_left, cadlagValues_def]
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ hmZ
  rcases mem_smirnovZ_iff.mp hmZ with ⟨m, hm⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [jansonTrajectory] at hm
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    linarith
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
    · simp [jansonTrajectory] at hm
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      linarith
    · rcases exists_nat_interval_of_mem_Ioo ht_pos ht_lt1 with ⟨n, hn1, hn2⟩
      have hb := jansonTrajectory_interval_bounds hn1 hn2
      rw [hm] at hb
      rcases hb with ⟨hgt, hlt⟩
      have hgt' : ((m : ℝ) + 1) < (n : ℝ) + 2 := by
        have h1 := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hgt
        linarith
      have hlt' : (n : ℝ) + 1 < (m : ℝ) + 1 := by
        have h1 := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hlt
        linarith
      have hm_lt : m < n + 1 := (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)
      have hn_lt : n < m := (Nat.cast_lt (α := ℝ)).mp (by linarith)
      omega

private lemma not_isCompact_extendedCadlagValues_of_smirnovZ_subset_aux {x : ℝ → SmirnovReal}
    (hsub : smirnovZ ⊆
      @extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 x) :
    ¬ @IsCompact SmirnovReal smirnovTopology
      (@extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 x) := by
  intro hK
  have hZ_comp : @IsCompact SmirnovReal smirnovTopology smirnovZ := by
    have heq : smirnovZ = smirnovZ ∩
        @extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 x :=
      (Set.inter_eq_left.mpr hsub).symm
    rw [heq]
    exact @IsCompact.inter_left SmirnovReal smirnovTopology _ _ hK isClosed_smirnovZ
  have hZ_seq : @IsSeqCompact SmirnovReal smirnovTopology smirnovZ :=
    (@isCompact_iff_isSeqCompact SmirnovReal smirnovTopology isSubmetrizableSpace_smirnovReal
      smirnovZ).mp hZ_comp
  let z : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  rcases hZ_seq (fun n ↦ mem_smirnovZ_iff.mpr ⟨n, rfl⟩) with ⟨z₀, hz₀Z, φ, hφ_mono, hlim_smir⟩
  have hlim_eucl : Tendsto (z ∘ φ) atTop (𝓝 z₀) :=
    tendsto_of_top_le' smirnovTopology_le_euclidean hlim_smir
  have hlim_zero : Tendsto (z ∘ φ) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  exact zero_notMem_smirnovZ ((tendsto_nhds_unique hlim_eucl hlim_zero) ▸ hz₀Z)

/-- Example 4.4: the extended set of values `K_x` of Janson's trajectory is not
compact in `SmirnovReal`, whenever `smirnovZ ⊆ K_x`. -/
theorem not_isCompact_extendedCadlagValues_of_smirnovZ_subset
    (hsub : smirnovZ ⊆
      @extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 jansonTrajectory) :
    ¬ @IsCompact SmirnovReal smirnovTopology
      (@extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 jansonTrajectory) :=
  not_isCompact_extendedCadlagValues_of_smirnovZ_subset_aux hsub

private lemma tendsto_smirnov_of_tendsto_eucl {α : Type*} {l : Filter α} {f : α → ℝ} {x₀ : ℝ}
    (heucl : Tendsto f l (𝓝 x₀)) (hnotZ : ∀ᶠ a in l, f a = x₀ ∨ f a ∉ smirnovZ) :
    Tendsto f l (@nhds SmirnovReal smirnovTopology x₀) := by
  rw [@tendsto_nhds SmirnovReal smirnovTopology]
  intro U hU hx₀U
  rcases isOpen_smirnovTopology_iff.mp hU x₀ hx₀U with ⟨ε, hε, hball⟩
  have hdist : ∀ᶠ a in l, |f a - x₀| < ε := by
    filter_upwards [Metric.tendsto_nhds.mp heucl ε hε] with a ha
    simpa [Real.dist_eq] using ha
  filter_upwards [hdist, hnotZ] with a ha1 ha2
  change f a ∈ U
  rcases ha2 with heq | hmemZ
  · rw [heq]
    exact hx₀U
  · exact hball (f a) ha1 (fun _ ↦ hmemZ)

private lemma jansonTrajectory_notMem_smirnovZ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    jansonTrajectory t ∉ smirnovZ :=
  Set.disjoint_left.mp disjoint_cadlagValues_jansonTrajectory_smirnovZ ⟨t, ⟨ht0, ht1⟩, rfl⟩

private lemma tendsto_jansonTrajectory_nhdsLT_inv_succ (n : ℕ) :
    Tendsto jansonTrajectory (𝓝[<] (1 / ((n : ℝ) + 1)))
      (@nhds SmirnovReal smirnovTopology (1 / ((n : ℝ) + 1))) := by
  have ha_lt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have heq : jansonTrajectory =ᶠ[𝓝[<] (1 / ((n : ℝ) + 1))]
      fun s : ℝ ↦ (s + 1 / ((n : ℝ) + 1)) / 2 := by
    filter_upwards [Ioo_mem_nhdsLT ha_lt] with s hs
    exact jansonTrajectory_interval_eq hs.1.le hs.2
  have heucl : Tendsto jansonTrajectory (𝓝[<] (1 / ((n : ℝ) + 1)))
      (𝓝 (1 / ((n : ℝ) + 1))) := by
    refine Tendsto.congr' heq.symm ?_
    have hlim : Tendsto (fun s : ℝ ↦ (s + 1 / ((n : ℝ) + 1)) / 2)
        (𝓝[<] (1 / ((n : ℝ) + 1)))
        (𝓝 ((1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) / 2)) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add tendsto_const_nhds).div_const 2
    simpa [add_halves] using hlim
  have hnotZ : ∀ᶠ s in 𝓝[<] (1 / ((n : ℝ) + 1)), jansonTrajectory s = 1 / ((n : ℝ) + 1) ∨
      jansonTrajectory s ∉ smirnovZ := by
    filter_upwards [Ioo_mem_nhdsLT ha_lt] with s hs
    right
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1.le
    have hs1 : s ≤ 1 := le_trans hs.2.le ((div_le_one (by positivity)).mpr (by linarith))
    exact jansonTrajectory_notMem_smirnovZ hs0 hs1
  exact tendsto_smirnov_of_tendsto_eucl heucl hnotZ

/-- Example 4.4: Janson's trajectory is càdlàg on `[0, 1]` with values in
`SmirnovReal`. -/
theorem isCadlagOn_jansonTrajectory :
    @IsCadlagOn SmirnovReal smirnovTopology 1 jansonTrajectory := by
  rw [@isCadlagOn_def SmirnovReal smirnovTopology]
  constructor
  · intro t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · have heucl : Tendsto jansonTrajectory (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hmin : 0 < min (1 : ℝ) (ε / 2) := lt_min zero_lt_one (half_pos hε)
        filter_upwards [Ioo_mem_nhdsGT hmin] with s hs
        have hs_pos : 0 < s := hs.1
        have hs_lt1 : s < 1 := lt_of_lt_of_le hs.2 (min_le_left _ _)
        have hs_lt_eps : s < ε / 2 := lt_of_lt_of_le hs.2 (min_le_right _ _)
        rcases exists_nat_interval_of_mem_Ioo hs_pos hs_lt1 with ⟨n, hn1, hn2⟩
        have hb := jansonTrajectory_interval_bounds hn1 hn2
        have hstep : 1 / ((n : ℝ) + 1) ≤ 2 * s := by
          have h1 : 1 ≤ s * ((n : ℝ) + 2) := (div_le_iff₀ (by positivity)).mp hn1
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans (by positivity) hb.1)]
        linarith [hb.2]
      have hnotZ : ∀ᶠ s in 𝓝[>] (0 : ℝ), jansonTrajectory s = 0 ∨
          jansonTrajectory s ∉ smirnovZ := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        exact Or.inr (jansonTrajectory_notMem_smirnovZ hs.1.le hs.2.le)
      have h0_eq : jansonTrajectory 0 = 0 := by simp [jansonTrajectory]
      change Tendsto jansonTrajectory (𝓝[>] (0 : ℝ))
        (@nhds SmirnovReal smirnovTopology (jansonTrajectory 0))
      rw [h0_eq]
      exact tendsto_smirnov_of_tendsto_eucl heucl hnotZ
    · rcases exists_nat_interval_of_mem_Ioo ht_pos ht1 with ⟨n, hn1, hn2⟩
      have heq : jansonTrajectory =ᶠ[𝓝[>] t] fun s : ℝ ↦ (s + 1 / ((n : ℝ) + 1)) / 2 := by
        filter_upwards [Ioo_mem_nhdsGT hn2] with s hs
        exact jansonTrajectory_interval_eq (hn1.trans hs.1.le) hs.2
      have heucl : Tendsto jansonTrajectory (𝓝[>] t) (𝓝 (jansonTrajectory t)) := by
        rw [jansonTrajectory_interval_eq hn1 hn2]
        refine Tendsto.congr' heq.symm ?_
        exact (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add tendsto_const_nhds).div_const 2)
      have hnotZ : ∀ᶠ s in 𝓝[>] t, jansonTrajectory s = jansonTrajectory t ∨
          jansonTrajectory s ∉ smirnovZ := by
        filter_upwards [Ioo_mem_nhdsGT ht1] with s hs
        exact Or.inr (jansonTrajectory_notMem_smirnovZ (ht_pos.le.trans hs.1.le) hs.2.le)
      exact tendsto_smirnov_of_tendsto_eucl heucl hnotZ
  · intro t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
    · exact ⟨1, by simpa using tendsto_jansonTrajectory_nhdsLT_inv_succ 0⟩
    · rcases exists_nat_interval_of_mem_Ioo ht0 ht_lt1 with ⟨n, hn1, hn2⟩
      rcases eq_or_lt_of_le hn1 with rfl | hn1_lt
      · refine ⟨1 / ((n : ℝ) + 2), ?_⟩
        have hcast : 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2) := by
          push_cast
          ring
        exact hcast ▸ tendsto_jansonTrajectory_nhdsLT_inv_succ (n + 1)
      · refine ⟨jansonTrajectory t, ?_⟩
        have heq : jansonTrajectory =ᶠ[𝓝[<] t] fun s : ℝ ↦ (s + 1 / ((n : ℝ) + 1)) / 2 := by
          filter_upwards [Ioo_mem_nhdsLT hn1_lt] with s hs
          exact jansonTrajectory_interval_eq hs.1.le (hs.2.trans hn2)
        have heucl : Tendsto jansonTrajectory (𝓝[<] t) (𝓝 (jansonTrajectory t)) := by
          rw [jansonTrajectory_interval_eq hn1_lt.le hn2]
          refine Tendsto.congr' heq.symm ?_
          exact ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add
            tendsto_const_nhds).div_const 2
        have hnotZ : ∀ᶠ s in 𝓝[<] t, jansonTrajectory s = jansonTrajectory t ∨
            jansonTrajectory s ∉ smirnovZ := by
          filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
          exact Or.inr (jansonTrajectory_notMem_smirnovZ hs.1.le (hs.2.le.trans ht1))
        exact tendsto_smirnov_of_tendsto_eucl heucl hnotZ

/-- In Example 4.4, the deleted sequence `smirnovZ` is contained in the extended
set of values `K_x = extendedCadlagValues 1 jansonTrajectory`. -/
theorem smirnovZ_subset_extendedCadlagValues_jansonTrajectory :
    smirnovZ ⊆
      @extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 jansonTrajectory := by
  intro z hmZ
  rcases mem_smirnovZ_iff.mp hmZ with ⟨n, rfl⟩
  rw [@extendedCadlagValues_def SmirnovReal smirnovTopology inferInstance]
  refine Or.inr ⟨1 / ((n : ℝ) + 1),
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩, ?_⟩
  rw [@leftLimitVal_def SmirnovReal smirnovTopology inferInstance]
  let : TopologicalSpace SmirnovReal := smirnovTopology
  have : T2Space SmirnovReal := t2Space_smirnovReal
  exact (tendsto_jansonTrajectory_nhdsLT_inv_succ n).limUnder_eq

/-- Example 4.4 (`Cadlaguity_ArXiv.tex:402–412`): the extended set of values `K_x` of Janson's
trajectory is not compact in `SmirnovReal`. -/
theorem not_isCompact_extendedCadlagValues_jansonTrajectory :
    ¬ @IsCompact SmirnovReal smirnovTopology
      (@extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 jansonTrajectory) :=
  not_isCompact_extendedCadlagValues_of_smirnovZ_subset
    smirnovZ_subset_extendedCadlagValues_jansonTrajectory

/-- Literal endpoint variant of Janson's trajectory from Example 4.4 (Eq. (6),
`Cadlaguity_ArXiv.tex:404–410`) with `x(1) = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def jansonLiteralTrajectory (t : ℝ) : SmirnovReal :=
  if t = 1 then (1 : SmirnovReal) else jansonTrajectory t

/-- Discrepancy witness for Example 4.4 (`Cadlaguity_ArXiv.tex:404–411`): with the literal
endpoint value `x(1) = 1` printed in Eq. (6), `1 ∈ V_x ∩ smirnovZ` (`n = 0` in `1 / (n + 1)`),
so `V_x ∩ smirnovZ` is nonempty unless `x(1)` is adjusted to `0`. -/
theorem jansonLiteralEndpoint_mem_inter :
    (1 : SmirnovReal) ∈
      cadlagValues 1 (fun t : ℝ ↦ if t = 1 then (1 : SmirnovReal) else jansonTrajectory t) ∩
        smirnovZ := by
  refine ⟨?_, mem_smirnovZ_iff.mpr ⟨0, by norm_num⟩⟩
  rw [cadlagValues_def]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- The literal endpoint trajectory `jansonLiteralTrajectory` (`x(1) = 1`) is also càdlàg on
`[0, 1]` with values in `SmirnovReal`. -/
theorem isCadlagOn_jansonLiteralTrajectory :
    @IsCadlagOn SmirnovReal smirnovTopology 1 jansonLiteralTrajectory := by
  rw [@isCadlagOn_def SmirnovReal smirnovTopology]
  have heq_Ico : Set.EqOn jansonLiteralTrajectory jansonTrajectory (Set.Ico (0 : ℝ) 1) :=
    fun t ht ↦ by simp [jansonLiteralTrajectory, ht.2.ne]
  have hc := (@isCadlagOn_def SmirnovReal smirnovTopology 1 jansonTrajectory).mp
    isCadlagOn_jansonTrajectory
  constructor
  · intro t ht
    have hev : jansonLiteralTrajectory =ᶠ[𝓝[>] t] jansonTrajectory := by
      filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      simp [jansonLiteralTrajectory, hs.2.ne]
    have hct : Tendsto jansonTrajectory (𝓝[>] t)
        (@nhds SmirnovReal smirnovTopology (jansonTrajectory t)) := hc.1 t ht
    change Tendsto jansonLiteralTrajectory (𝓝[>] t)
      (@nhds SmirnovReal smirnovTopology (jansonLiteralTrajectory t))
    rw [heq_Ico ht]
    exact hct.congr' hev.symm
  · intro t ht
    rcases hc.2 t ht with ⟨l, hl⟩
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    simp [jansonLiteralTrajectory, (hs.2.trans_le ht.2).ne]

/-- For the literal endpoint trajectory `jansonLiteralTrajectory`, `smirnovZ` is still contained
in `K_x` and `K_x` is still non-compact in `SmirnovReal`. -/
theorem smirnovZ_subset_extendedCadlagValues_jansonLiteralTrajectory :
    smirnovZ ⊆
      @extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1
        jansonLiteralTrajectory := by
  intro z hmZ
  rcases mem_smirnovZ_iff.mp hmZ with ⟨n, rfl⟩
  rw [@extendedCadlagValues_def SmirnovReal smirnovTopology inferInstance]
  refine Or.inr ⟨1 / ((n : ℝ) + 1),
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩, ?_⟩
  rw [@leftLimitVal_def SmirnovReal smirnovTopology inferInstance]
  have heq : jansonLiteralTrajectory =ᶠ[𝓝[<] (1 / ((n : ℝ) + 1))] jansonTrajectory := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
    have hs1 : s < 1 := hs.2.trans_le ((div_le_one (by positivity)).mpr (by linarith))
    simp [jansonLiteralTrajectory, hs1.ne]
  have hlim : Tendsto jansonLiteralTrajectory (𝓝[<] (1 / ((n : ℝ) + 1)))
      (@nhds SmirnovReal smirnovTopology (1 / ((n : ℝ) + 1))) :=
    (tendsto_jansonTrajectory_nhdsLT_inv_succ n).congr' heq.symm
  let : TopologicalSpace SmirnovReal := smirnovTopology
  have : T2Space SmirnovReal := t2Space_smirnovReal
  exact hlim.limUnder_eq

/-- For the literal endpoint trajectory `jansonLiteralTrajectory`, the extended value set `K_x`
is also not compact in `SmirnovReal`. -/
theorem not_isCompact_extendedCadlagValues_jansonLiteralTrajectory :
    ¬ @IsCompact SmirnovReal smirnovTopology
      (@extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1
        jansonLiteralTrajectory) :=
  not_isCompact_extendedCadlagValues_of_smirnovZ_subset_aux
    smirnovZ_subset_extendedCadlagValues_jansonLiteralTrajectory

private lemma jansonTrajectory_not_in_half_threeQuarters {t : ℝ} :
    jansonTrajectory t ≤ 1 / 2 ∨ 3 / 4 ≤ jansonTrajectory t := by
  by_cases hIoo : 0 < t ∧ t < 1
  · rcases exists_nat_interval_of_mem_Ioo hIoo.1 hIoo.2 with ⟨n, hn1, hn2⟩
    have hb := jansonTrajectory_interval_bounds hn1 hn2
    rcases n with _ | n
    · right
      rw [jansonTrajectory_interval_eq hn1 hn2]
      norm_num at hn1 ⊢
      linarith
    · left
      have hle : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        linarith
      exact hb.2.le.trans hle
  · left
    simp [jansonTrajectory, hIoo]

private lemma jansonLiteralTrajectory_not_in_half_threeQuarters {t : ℝ} :
    jansonLiteralTrajectory t ≤ 1 / 2 ∨ 3 / 4 ≤ jansonLiteralTrajectory t := by
  by_cases ht1 : t = 1
  · right
    simp [jansonLiteralTrajectory, ht1]
    norm_num
  · simpa [jansonLiteralTrajectory, ht1] using jansonTrajectory_not_in_half_threeQuarters (t := t)

private lemma fiveEighths_notMem_extendedCadlagValues_of_gap {x : ℝ → SmirnovReal}
    (hcad : @IsCadlagOn SmirnovReal smirnovTopology 1 x)
    (hgap : ∀ t : ℝ, x t ≤ 1 / 2 ∨ 3 / 4 ≤ x t) :
    ((5 / 8 : ℝ) : SmirnovReal) ∈ Set.Icc (0 : ℝ) 1 ∧
      ((5 / 8 : ℝ) : SmirnovReal) ∉
        @extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 x := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [@extendedCadlagValues_def SmirnovReal smirnovTopology inferInstance]
  rintro (⟨t, _, ht⟩ | ⟨t, ⟨ht0, ht1⟩, ht⟩)
  · rcases hgap t with hle | hge <;> linarith
  · rw [@leftLimitVal_def SmirnovReal smirnovTopology inferInstance] at ht
    obtain ⟨l, hl⟩ := (@isCadlagOn_def SmirnovReal smirnovTopology 1 x).mp hcad |>.2 t ⟨ht0, ht1⟩
    have hl_lim : l = 5 / 8 := by
      let : TopologicalSpace SmirnovReal := smirnovTopology
      have : T2Space SmirnovReal := t2Space_smirnovReal
      exact hl.limUnder_eq.symm.trans ht
    have hl_eucl : Tendsto x (𝓝[<] t) (𝓝 (5 / 8 : ℝ)) :=
      (hl_lim ▸ hl).mono_right (nhds_mono (a := (5 / 8 : ℝ)) smirnovTopology_le_euclidean)
    have hmem : ∀ s : ℝ, x s ∉ Set.Ioo (1 / 2 : ℝ) (3 / 4 : ℝ) := fun s hs ↦ by
      rcases hgap s with hle | hge
      · exact (not_lt_of_ge hle) hs.1
      · exact (not_lt_of_ge hge) hs.2
    have hcl : (5 / 8 : ℝ) ∈ (Set.Ioo (1 / 2 : ℝ) (3 / 4 : ℝ))ᶜ := by
      have : (𝓝[<] t).NeBot := nhdsLT_neBot t
      exact (isOpen_Ioo.isClosed_compl).mem_of_tendsto hl_eucl (Eventually.of_forall hmem)
    exact hcl ⟨by norm_num, by norm_num⟩

/-- Discrepancy witness for `K_x = [0, 1]` in Example 4.4 (`Cadlaguity_ArXiv.tex:411`):
`(5 / 8 : ℝ) ∈ [0, 1]` does not belong to `K_x` for `jansonTrajectory`, showing `K_x ≠ [0, 1]`. -/
theorem fiveEighths_notMem_extendedCadlagValues_jansonTrajectory :
    ((5 / 8 : ℝ) : SmirnovReal) ∈ Set.Icc (0 : ℝ) 1 ∧
      ((5 / 8 : ℝ) : SmirnovReal) ∉
        @extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1 jansonTrajectory :=
  fiveEighths_notMem_extendedCadlagValues_of_gap isCadlagOn_jansonTrajectory
    fun _ ↦ jansonTrajectory_not_in_half_threeQuarters

/-- Discrepancy witness for `K_x = [0, 1]` in Example 4.4 (`Cadlaguity_ArXiv.tex:411`) with the
literal endpoint `x(1) = 1`: `(5 / 8 : ℝ) ∈ [0, 1]` does not belong to `K_x`, showing
`K_x ≠ [0, 1]`. -/
theorem fiveEighths_notMem_extendedCadlagValues_jansonLiteralTrajectory :
    ((5 / 8 : ℝ) : SmirnovReal) ∈ Set.Icc (0 : ℝ) 1 ∧
      ((5 / 8 : ℝ) : SmirnovReal) ∉
        @extendedCadlagValues SmirnovReal smirnovTopology inferInstance 1
          jansonLiteralTrajectory :=
  fiveEighths_notMem_extendedCadlagValues_of_gap isCadlagOn_jansonLiteralTrajectory
    fun _ ↦ jansonLiteralTrajectory_not_in_half_threeQuarters

end ExampleJanson

section RegularSubmetricSpaces

/-- Definition 4.6: a topological space `X` is a *regular submetric space*
if it is submetrizable and the closure of every relatively sequentially compact subset is
compact. -/
@[nolint defsWithUnderscore]
def IsRegularSubmetricSpace (X : Type*) [TopologicalSpace X] : Prop :=
  IsSubmetrizableSpace X ∧ ∀ J : Set X, IsRelativelySeqCompact J → IsCompact (closure J)

/-- Explicit unfolding of `IsRegularSubmetricSpace`. -/
lemma isRegularSubmetricSpace_def (X : Type*) [TopologicalSpace X] :
    IsRegularSubmetricSpace X ↔
      IsSubmetrizableSpace X ∧ ∀ J : Set X, IsRelativelySeqCompact J → IsCompact (closure J) :=
  Iff.rfl

/-- Corollary (L419–421): in a regular submetric space, for every càdlàg function `x` on `[0, T]`,
the extended set of values `K_x = extendedCadlagValues T x` is compact. -/
theorem isCompact_extendedCadlagValues_of_isRegularSubmetricSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] (hX : IsRegularSubmetricSpace X) {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X}
    (hx : IsCadlagOn T x) :
    IsCompact (extendedCadlagValues T x) := by
  rw [← closure_cadlagValues_eq_extendedCadlagValues hX.1 hT hx]
  exact hX.2 (cadlagValues T x) (isRelativelySeqCompact_cadlagValues hT hx)

/-- Sequential lower semicontinuity (L435–437): `h : X → ℝ` satisfies
$\liminf_{n\to\infty} h(x_n) \ge h(x_0)$ whenever $x_n \to x_0$. -/
@[nolint defsWithUnderscore]
def IsSeqLowerSemicontinuous {X : Type*} [TopologicalSpace X] (h : X → ℝ) : Prop :=
  ∀ (u : ℕ → X) (x₀ : X), Tendsto u atTop (𝓝 x₀) →
    ∀ c : ℝ, c < h x₀ → ∀ᶠ n : ℕ in atTop, c < h (u n)

/-- Explicit unfolding of `IsSeqLowerSemicontinuous`. -/
lemma isSeqLowerSemicontinuous_def {X : Type*} [TopologicalSpace X] (h : X → ℝ) :
    IsSeqLowerSemicontinuous h ↔
      ∀ (u : ℕ → X) (x₀ : X), Tendsto u atTop (𝓝 x₀) →
        ∀ c : ℝ, c < h x₀ → ∀ᶠ n : ℕ in atTop, c < h (u n) :=
  Iff.rfl

/-- If `h` is sequentially lower semicontinuous, `u n → x₀`, and `h (u n) ≤ C` for all `n`, then
`h x₀ ≤ C`. -/
lemma IsSeqLowerSemicontinuous.le_const_of_forall_le {X : Type*} [TopologicalSpace X]
    {h : X → ℝ} (hlsc : IsSeqLowerSemicontinuous h) {u : ℕ → X} {x₀ : X}
    (hlim : Tendsto u atTop (𝓝 x₀)) {C : ℝ} (hC : ∀ n : ℕ, h (u n) ≤ C) :
    h x₀ ≤ C := by
  by_contra hgt
  push Not at hgt
  rcases (hlsc u x₀ hlim C hgt).exists with ⟨n, hn⟩
  linarith [hC n]

/-- Theorem 4.9: if a submetrizable space `X` admits a family
`{h i}_{i : ι}` of sequentially lower semicontinuous functionals characterizing relative
sequential compactness by boundedness on `J`, then `X` is a regular submetric space. -/
theorem isRegularSubmetricSpace_of_seqLowerSemicontinuous {X : Type*} [TopologicalSpace X]
    (hX : IsSubmetrizableSpace X) {ι : Type*} (h : ι → X → ℝ)
    (hlsc : ∀ i : ι, IsSeqLowerSemicontinuous (h i))
    (hcrit : ∀ J : Set X, IsRelativelySeqCompact J ↔
      ∀ i : ι, ∃ C : ℝ, ∀ x ∈ J, h i x ≤ C) :
    IsRegularSubmetricSpace X := by
  refine ⟨hX, fun J hJ ↦ isCompact_closure_of_isRelativelySeqCompact hX ?_⟩
  rw [hcrit (closure J)]
  intro i
  rcases (hcrit J).mp hJ i with ⟨C, hC⟩
  refine ⟨C, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_seq : x₀ ∈ {y : X | ∃ u : ℕ → X, (∀ n : ℕ, u n ∈ J) ∧ Tendsto u atTop (𝓝 y)} := by
    rw [← closure_eq_seqLimits hX hJ]
    exact hx₀
  rcases hx₀_seq with ⟨u, huJ, hlim⟩
  exact (hlsc i).le_const_of_forall_le hlim fun n ↦ hC (u n) (huJ n)

end RegularSubmetricSpaces

section ExampleHilbertRegular

/-- Example 4.10: the Hilbert-space norm on `SeparableHilbertWeak` is sequentially
lower semicontinuous. -/
theorem isSeqLowerSemicontinuous_norm_separableHilbertWeak :
    IsSeqLowerSemicontinuous (fun φ : SeparableHilbertWeak ↦ ‖WeakDual.toStrongDual φ‖) := by
  intro u φ₀ hlim c hc
  by_cases hc_neg : c < 0
  · exact Eventually.of_forall fun n ↦ lt_of_lt_of_le hc_neg (norm_nonneg _)
  · push Not at hc_neg
    let v₀ : SeparableHilbertSpace :=
      (InnerProductSpace.toDual ℝ SeparableHilbertSpace).symm (WeakDual.toStrongDual φ₀)
    have hv₀_norm : ‖v₀‖ = ‖WeakDual.toStrongDual φ₀‖ := by
      have h1 : InnerProductSpace.toDual ℝ SeparableHilbertSpace v₀ =
          WeakDual.toStrongDual φ₀ :=
        (InnerProductSpace.toDual ℝ SeparableHilbertSpace).apply_symm_apply _
      calc ‖v₀‖ = ‖InnerProductSpace.toDual ℝ SeparableHilbertSpace v₀‖ :=
            ((InnerProductSpace.toDual ℝ SeparableHilbertSpace).norm_map v₀).symm
        _ = ‖WeakDual.toStrongDual φ₀‖ := congrArg norm h1
    have hv₀_pos : 0 < ‖v₀‖ := lt_of_le_of_lt hc_neg (hv₀_norm ▸ hc)
    let y : SeparableHilbertSpace := (1 / ‖v₀‖) • v₀
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hv₀_pos.ne']
    have hφ₀_y : φ₀ y = ‖v₀‖ := by
      have h1 : φ₀ y = (WeakDual.toStrongDual φ₀) y := rfl
      have h2 : InnerProductSpace.toDual ℝ SeparableHilbertSpace v₀ =
          WeakDual.toStrongDual φ₀ :=
        (InnerProductSpace.toDual ℝ SeparableHilbertSpace).apply_symm_apply _
      rw [h1, ← h2, InnerProductSpace.toDual_apply_apply]
      dsimp only [y]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hv₀_pos.ne']
    have heval_tendsto : Tendsto (fun n : ℕ ↦ u n y) atTop (𝓝 (φ₀ y)) :=
      (WeakBilin.eval_continuous _ y).tendsto φ₀ |>.comp hlim
    have hev : ∀ᶠ n : ℕ in atTop, c < u n y :=
      (tendsto_order.mp heval_tendsto).1 c (hφ₀_y ▸ (hv₀_norm ▸ hc))
    refine hev.mono fun n hn ↦ ?_
    have hle1 : u n y ≤ ‖WeakDual.toStrongDual (u n) y‖ := Real.le_norm_self _
    have hle2 : ‖WeakDual.toStrongDual (u n) y‖ ≤ ‖WeakDual.toStrongDual (u n)‖ * ‖y‖ :=
      ContinuousLinearMap.le_opNorm _ _
    rw [hy_norm, mul_one] at hle2
    linarith

/-- Example 4.10: a separable real Hilbert space equipped with the weak topology is
a regular submetric space. -/
theorem isRegularSubmetricSpace_separableHilbertWeak :
    IsRegularSubmetricSpace SeparableHilbertWeak := by
  refine isRegularSubmetricSpace_of_seqLowerSemicontinuous
    isSubmetrizableSpace_separableHilbertWeak
    (fun (_ : Unit) (φ : SeparableHilbertWeak) ↦ ‖WeakDual.toStrongDual φ‖)
    (fun _ ↦ isSeqLowerSemicontinuous_norm_separableHilbertWeak) ?_
  intro J
  constructor
  · intro hJ _
    by_contra hunbdd
    push Not at hunbdd
    have hex : ∀ n : ℕ, ∃ φ ∈ J, (n : ℝ) < ‖WeakDual.toStrongDual φ‖ := fun n ↦ hunbdd (n : ℝ)
    choose φ hφJ hφ_norm using hex
    rcases (isRelativelySeqCompact_def J).mp hJ φ hφJ with ⟨φ₀, ψ, hψ_mono, hlim⟩
    have hbdd_eval : ∀ y : SeparableHilbertSpace,
        ∃ C : ℝ, ∀ k : ℕ, ‖WeakDual.toStrongDual (φ (ψ k)) y‖ ≤ C := by
      intro y
      have hy_tendsto : Tendsto (fun k ↦ (φ (ψ k)) y) atTop (𝓝 (φ₀ y)) :=
        (WeakBilin.eval_continuous _ y).tendsto φ₀ |>.comp hlim
      obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
        (Metric.isBounded_range_of_tendsto (fun k ↦ (φ (ψ k)) y) hy_tendsto)
      refine ⟨max C 0, fun k ↦ ?_⟩
      have hmem := hC ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left C 0)
    obtain ⟨R, hR⟩ := banach_steinhaus hbdd_eval
    let k : ℕ := Nat.ceil (max R 0) + 1
    have h1 := hR k
    have h2 := hφ_norm (ψ k)
    have h3 : (k : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.mpr (hψ_mono.id_le k)
    have h4 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil (max R 0)
    have h5 : R ≤ max R 0 := le_max_left R 0
    have hk_cast : (k : ℝ) = (Nat.ceil (max R 0) : ℝ) + 1 := by simp [k]
    linarith
  · intro hbdd
    rcases hbdd () with ⟨C, hC⟩
    let R : ℝ := max C 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    let B : Set SeparableHilbertSpace := Metric.closedBall (0 : SeparableHilbertSpace) (1 / R)
    let P : Set SeparableHilbertWeak := WeakDual.polar ℝ B
    have hJP : J ⊆ P := by
      intro φ hφJ y hyB
      rw [Metric.mem_closedBall, dist_zero_right] at hyB
      have h1 : ‖(φ y : ℝ)‖ ≤ ‖WeakDual.toStrongDual φ‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖WeakDual.toStrongDual φ‖ ≤ R := (hC φ hφJ).trans (le_max_left C 1)
      have h3 : ‖WeakDual.toStrongDual φ‖ * ‖y‖ ≤ R * (1 / R) :=
        mul_le_mul h2 hyB (norm_nonneg y) hR_pos.le
      rw [mul_one_div_cancel hR_pos.ne'] at h3
      exact h1.trans h3
    have hP_comp : IsCompact P :=
      WeakDual.isCompact_polar (𝕜 := ℝ) (Metric.closedBall_mem_nhds 0 (by positivity))
    have hP_seq : IsSeqCompact P :=
      (isCompact_iff_isSeqCompact isSubmetrizableSpace_separableHilbertWeak).mp hP_comp
    rw [isRelativelySeqCompact_def]
    intro u huJ
    rcases hP_seq (fun n ↦ hJP (huJ n)) with ⟨φ₀, _, ψ, hψ_mono, hlim⟩
    exact ⟨φ₀, ψ, hψ_mono, hlim⟩

end ExampleHilbertRegular

section ExampleSTopology

/-- Uniform supremum norm `‖x‖_∞ = sup_{t ∈ [0, T]} |x(t)|` on `[0, T]` (Example 4.11,
item 1, `Cadlaguity_ArXiv.tex:468`). -/
@[nolint defsWithUnderscore]
noncomputable def uniformNormOn (T : ℝ) (x : ℝ → ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ |x t|) '' Set.Icc (0 : ℝ) T)

/-- Explicit unfolding of `uniformNormOn`. -/
lemma uniformNormOn_def (T : ℝ) (x : ℝ → ℝ) :
    uniformNormOn T x = sSup ((fun t : ℝ ↦ |x t|) '' Set.Icc (0 : ℝ) T) := by
  unfold uniformNormOn
  rfl

/-- Existence of at least `k` upcrossings of levels `a < b` by `x` on `[0, T]`
(Example 4.11, item 2, `Cadlaguity_ArXiv.tex:470`). -/
@[nolint defsWithUnderscore]
def HasUpcrossings (T a b : ℝ) (x : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ t : Fin (2 * k) → ℝ, StrictMono t ∧ (∀ j : Fin (2 * k), t j ∈ Set.Icc (0 : ℝ) T) ∧
    ∀ i : Fin k, x (t ⟨2 * i.1, by omega⟩) < a ∧ b < x (t ⟨2 * i.1 + 1, by omega⟩)

/-- Explicit unfolding of `HasUpcrossings`. -/
lemma hasUpcrossings_def (T a b : ℝ) (x : ℝ → ℝ) (k : ℕ) :
    HasUpcrossings T a b x k ↔
      ∃ t : Fin (2 * k) → ℝ, StrictMono t ∧ (∀ j : Fin (2 * k), t j ∈ Set.Icc (0 : ℝ) T) ∧
        ∀ i : Fin k, x (t ⟨2 * i.1, by omega⟩) < a ∧ b < x (t ⟨2 * i.1 + 1, by omega⟩) :=
  Iff.rfl

/-- Number of upcrossings `N^{a,b}(x)` of levels `a` and `b` by `x` on `[0, T]`
(Example 4.11, item 2, `Cadlaguity_ArXiv.tex:470`). -/
@[nolint defsWithUnderscore]
noncomputable def upcrossingsOn (T a b : ℝ) (x : ℝ → ℝ) : ℕ :=
  sSup {k : ℕ | HasUpcrossings T a b x k}

/-- Explicit unfolding of `upcrossingsOn`. -/
lemma upcrossingsOn_def (T a b : ℝ) (x : ℝ → ℝ) :
    upcrossingsOn T a b x = sSup {k : ℕ | HasUpcrossings T a b x k} := by
  unfold upcrossingsOn
  rfl

/-- Existence of at least `k` `η`-oscillations of `x` on `[0, T]`
(Example 4.11, item 3, `Cadlaguity_ArXiv.tex:471`). -/
@[nolint defsWithUnderscore]
def HasOscillations (T η : ℝ) (x : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ t : Fin (2 * k) → ℝ, Monotone t ∧ (∀ j : Fin (2 * k), t j ∈ Set.Icc (0 : ℝ) T) ∧
    ∀ i : Fin k, t ⟨2 * i.1, by omega⟩ < t ⟨2 * i.1 + 1, by omega⟩ ∧
      η < |x (t ⟨2 * i.1 + 1, by omega⟩) - x (t ⟨2 * i.1, by omega⟩)|

/-- Explicit unfolding of `HasOscillations`. -/
lemma hasOscillations_def (T η : ℝ) (x : ℝ → ℝ) (k : ℕ) :
    HasOscillations T η x k ↔
      ∃ t : Fin (2 * k) → ℝ, Monotone t ∧ (∀ j : Fin (2 * k), t j ∈ Set.Icc (0 : ℝ) T) ∧
        ∀ i : Fin k, t ⟨2 * i.1, by omega⟩ < t ⟨2 * i.1 + 1, by omega⟩ ∧
          η < |x (t ⟨2 * i.1 + 1, by omega⟩) - x (t ⟨2 * i.1, by omega⟩)| :=
  Iff.rfl

/-- Number of `η`-oscillations `N_η(x)` of `x` on `[0, T]`
(Example 4.11, item 3, `Cadlaguity_ArXiv.tex:471`). -/
@[nolint defsWithUnderscore]
noncomputable def oscillationsOn (T η : ℝ) (x : ℝ → ℝ) : ℕ :=
  sSup {k : ℕ | HasOscillations T η x k}

/-- Explicit unfolding of `oscillationsOn`. -/
lemma oscillationsOn_def (T η : ℝ) (x : ℝ → ℝ) :
    oscillationsOn T η x = sSup {k : ℕ | HasOscillations T η x k} := by
  unfold oscillationsOn
  rfl

/-- Total variation norm `‖v‖(T) = |v(0)| + V_{[0, T]}(v)` on `[0, T]`
(Example 4.11, item 4, `Cadlaguity_ArXiv.tex:472–477`). -/
@[nolint defsWithUnderscore]
noncomputable def totalVariationOn (T : ℝ) (v : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |v 0| + eVariationOn v (Set.Icc (0 : ℝ) T)

/-- Explicit unfolding of `totalVariationOn`. -/
lemma totalVariationOn_def (T : ℝ) (v : ℝ → ℝ) :
    totalVariationOn T v = ENNReal.ofReal |v 0| + eVariationOn v (Set.Icc (0 : ℝ) T) := by
  unfold totalVariationOn
  rfl

/-- Riemann–Stieltjes integral `∫_{[0, T]} f(t) dv(t)` including the mass `f(0) v(0)` at `0`
(Example 4.11, item 6, Eq. (8), `Cadlaguity_ArXiv.tex:479–482`). -/
@[nolint defsWithUnderscore]
noncomputable def stieltjesIntegralOn (T : ℝ) (f v : ℝ → ℝ) : ℝ :=
  f 0 * v 0 + Filter.limUnder atTop (fun m : ℕ ↦
    ∑ k ∈ Finset.range (m + 1),
      f ((k : ℝ) / ((m : ℝ) + 1) * T) *
        (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T)))

/-- Explicit unfolding of `stieltjesIntegralOn`. -/
lemma stieltjesIntegralOn_def (T : ℝ) (f v : ℝ → ℝ) :
    stieltjesIntegralOn T f v = f 0 * v 0 + Filter.limUnder atTop (fun m : ℕ ↦
      ∑ k ∈ Finset.range (m + 1),
        f ((k : ℝ) / ((m : ℝ) + 1) * T) *
          (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T))) := by
  unfold stieltjesIntegralOn
  rfl

/-- Eq. (9) (`Cadlaguity_ArXiv.tex:484–486`): integrating `f(t) ≡ 1` against `v` on `[0, T]`
evaluates to `v(T)`. -/
lemma stieltjesIntegralOn_one (T : ℝ) (v : ℝ → ℝ) :
    stieltjesIntegralOn T (fun _ ↦ 1) v = v T := by
  have hsum : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1),
        (1 : ℝ) * (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T))) =
      v T - v 0 := by
    intro m
    simp_rw [one_mul]
    have htele := Finset.sum_range_sub
      (fun k : ℕ ↦ v ((k : ℝ) / ((m : ℝ) + 1) * T)) (m + 1)
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have htop : (((m + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) * T) = T := by
      push_cast
      rw [div_self hm_ne, one_mul]
    have hbot : (((0 : ℕ) : ℝ) / ((m : ℝ) + 1) * T) = 0 := by simp
    rw [htop, hbot] at htele
    simpa [Nat.cast_add, Nat.cast_one] using htele
  unfold stieltjesIntegralOn
  simp_rw [hsum, one_mul]
  rw [tendsto_const_nhds.limUnder_eq]
  ring

/-- Weak-* convergence `v_n ⇒ v_0` in `𝔹𝕍` on `[0, T]` (Eq. (8), `Cadlaguity_ArXiv.tex:479–482`). -/
@[nolint defsWithUnderscore]
def weakStarBVConvergesOn (T : ℝ) (v : ℕ → ℝ → ℝ) (v₀ : ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
    Tendsto (fun n : ℕ ↦ stieltjesIntegralOn T f (v n)) atTop (𝓝 (stieltjesIntegralOn T f v₀))

/-- Explicit unfolding of `weakStarBVConvergesOn`. -/
lemma weakStarBVConvergesOn_def (T : ℝ) (v : ℕ → ℝ → ℝ) (v₀ : ℝ → ℝ) :
    weakStarBVConvergesOn T v v₀ ↔
      ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
        Tendsto (fun n : ℕ ↦ stieltjesIntegralOn T f (v n)) atTop
          (𝓝 (stieltjesIntegralOn T f v₀)) :=
  Iff.rfl

/-- Sequential `S`-convergence `x_n →_S x_0` on `[0, T]` (Eqs. (10)–(11),
`Cadlaguity_ArXiv.tex:490–499`). -/
@[nolint defsWithUnderscore]
def IsSConvergentOn (T : ℝ) (x : ℕ → ℝ → ℝ) (x₀ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (v : ℕ → ℝ → ℝ) (v₀ : ℝ → ℝ),
      (∀ n : ℕ, IsCadlagOn T (v n) ∧ totalVariationOn T (v n) < ⊤) ∧
      (IsCadlagOn T v₀ ∧ totalVariationOn T v₀ < ⊤) ∧
      (∀ n : ℕ, uniformNormOn T (fun t ↦ x n t - v n t) ≤ ε) ∧
      uniformNormOn T (fun t ↦ x₀ t - v₀ t) ≤ ε ∧
      weakStarBVConvergesOn T v v₀

/-- Explicit unfolding of `IsSConvergentOn`. -/
lemma isSConvergentOn_def (T : ℝ) (x : ℕ → ℝ → ℝ) (x₀ : ℝ → ℝ) :
    IsSConvergentOn T x x₀ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (v : ℕ → ℝ → ℝ) (v₀ : ℝ → ℝ),
          (∀ n : ℕ, IsCadlagOn T (v n) ∧ totalVariationOn T (v n) < ⊤) ∧
          (IsCadlagOn T v₀ ∧ totalVariationOn T v₀ < ⊤) ∧
          (∀ n : ℕ, uniformNormOn T (fun t ↦ x n t - v n t) ≤ ε) ∧
          uniformNormOn T (fun t ↦ x₀ t - v₀ t) ≤ ε ∧
          weakStarBVConvergesOn T v v₀ :=
  Iff.rfl

/-- Abstract criterion for Example 4.11 (`Cadlaguity_ArXiv.tex:463–516`): a submetrizable
space `D` of càdlàg functions on `[0, T]` whose convergent sequences admit `IsSConvergentOn T`
subsequences, on which `uniformNormOn T`, `upcrossingsOn T a b`, and `oscillationsOn T η` are
sequentially lower semicontinuous along càdlàg `S`-convergent sequences and either Eqs. (12)–(13)
or Eqs. (12), (14) characterizes relative sequential compactness, is a regular submetric space by
Theorem 4.9. See `SkorokhodSTopology.lean` (`isRegularSubmetricSpace_sTopology`) for the
unconditional construction on `CadlagOnIcc T` instantiating these hypotheses. -/
theorem isRegularSubmetricSpace_of_sTopology_criteria {D : Type*} [TopologicalSpace D]
    (hD : IsSubmetrizableSpace D) {T : ℝ} (eval : D → ℝ → ℝ)
    (hcad : ∀ x : D, IsCadlagOn T (eval x))
    (hseq : ∀ (u : ℕ → D) (x₀ : D),
      Tendsto u atTop (𝓝 x₀) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsSConvergentOn T (fun n ↦ eval (u (φ n))) (eval x₀))
    (hlsc_norm : ∀ (u : ℕ → ℝ → ℝ) (x₀ : ℝ → ℝ),
      (∀ n : ℕ, IsCadlagOn T (u n)) → IsCadlagOn T x₀ → IsSConvergentOn T u x₀ →
      ∀ c : ℝ, c < uniformNormOn T x₀ → ∀ᶠ n : ℕ in atTop, c < uniformNormOn T (u n))
    (hlsc_up : ∀ (a b : ℝ), a < b → ∀ (u : ℕ → ℝ → ℝ) (x₀ : ℝ → ℝ),
      (∀ n : ℕ, IsCadlagOn T (u n)) → IsCadlagOn T x₀ → IsSConvergentOn T u x₀ →
      ∀ c : ℝ, c < (upcrossingsOn T a b x₀ : ℝ) →
        ∀ᶠ n : ℕ in atTop, c < (upcrossingsOn T a b (u n) : ℝ))
    (hlsc_osc : ∀ (η : ℝ), 0 < η → ∀ (u : ℕ → ℝ → ℝ) (x₀ : ℝ → ℝ),
      (∀ n : ℕ, IsCadlagOn T (u n)) → IsCadlagOn T x₀ → IsSConvergentOn T u x₀ →
      ∀ c : ℝ, c < (oscillationsOn T η x₀ : ℝ) →
        ∀ᶠ n : ℕ in atTop, c < (oscillationsOn T η (u n) : ℝ))
    (hcrit :
      (∀ J : Set D, IsRelativelySeqCompact J ↔
        (∃ C : ℝ, ∀ x ∈ J, uniformNormOn T (eval x) ≤ C) ∧
        (∀ a b : ℝ, a < b → ∃ C : ℕ, ∀ x ∈ J, upcrossingsOn T a b (eval x) ≤ C)) ∨
      (∀ J : Set D, IsRelativelySeqCompact J ↔
        (∃ C : ℝ, ∀ x ∈ J, uniformNormOn T (eval x) ≤ C) ∧
        (∀ η : ℝ, 0 < η → ∃ C : ℕ, ∀ x ∈ J, oscillationsOn T η (eval x) ≤ C))) :
    IsRegularSubmetricSpace D := by
  have hlsc_from_subseq : ∀ {f : (ℝ → ℝ) → ℝ},
      (∀ (u : ℕ → ℝ → ℝ) (x₀ : ℝ → ℝ),
        (∀ n : ℕ, IsCadlagOn T (u n)) → IsCadlagOn T x₀ → IsSConvergentOn T u x₀ →
        ∀ c : ℝ, c < f x₀ → ∀ᶠ n : ℕ in atTop, c < f (u n)) →
      IsSeqLowerSemicontinuous (fun x : D ↦ f (eval x)) := by
    intro f hf u x₀ hlim c hc
    by_contra hnot
    obtain ⟨φ, hφ, hφ_le⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
    obtain ⟨ψ, _, hconv⟩ := hseq (u ∘ φ) x₀ (hlim.comp hφ.tendsto_atTop)
    have hev := hf (fun k ↦ eval (u (φ (ψ k)))) (eval x₀) (fun k ↦ hcad _) (hcad x₀) hconv c hc
    rcases hev.exists with ⟨k, hk⟩
    exact absurd hk (hφ_le (ψ k))
  rcases hcrit with hcrit_up | hcrit_osc
  · let ι := Unit ⊕ {p : ℝ × ℝ // p.1 < p.2}
    let h : ι → D → ℝ := fun i x ↦ match i with
      | Sum.inl () => uniformNormOn T (eval x)
      | Sum.inr ⟨⟨a, b⟩, _⟩ => (upcrossingsOn T a b (eval x) : ℝ)
    refine isRegularSubmetricSpace_of_seqLowerSemicontinuous hD h ?_ fun J ↦ ?_
    · rintro (⟨⟩ | ⟨⟨a, b⟩, hab⟩)
      · exact hlsc_from_subseq hlsc_norm
      · exact hlsc_from_subseq (hlsc_up a b hab)
    · rw [hcrit_up J]
      refine ⟨?_, fun hall ↦ ⟨hall (Sum.inl ()), fun a b hab ↦ ?_⟩⟩
      · rintro ⟨⟨C₀, hC₀⟩, hup⟩ (⟨⟩ | ⟨⟨a, b⟩, hab⟩)
        · exact ⟨C₀, hC₀⟩
        · obtain ⟨C, hC⟩ := hup a b hab
          exact ⟨(C : ℝ), fun x hx ↦ Nat.cast_le.mpr (hC x hx)⟩
      · obtain ⟨C, hC⟩ := hall (Sum.inr ⟨⟨a, b⟩, hab⟩)
        exact ⟨Nat.floor (max C 0), fun x hx ↦ Nat.le_floor ((hC x hx).trans (le_max_left C 0))⟩
  · let ι := Unit ⊕ {η : ℝ // 0 < η}
    let h : ι → D → ℝ := fun i x ↦ match i with
      | Sum.inl () => uniformNormOn T (eval x)
      | Sum.inr ⟨η, _⟩ => (oscillationsOn T η (eval x) : ℝ)
    refine isRegularSubmetricSpace_of_seqLowerSemicontinuous hD h ?_ fun J ↦ ?_
    · rintro (⟨⟩ | ⟨η, hη⟩)
      · exact hlsc_from_subseq hlsc_norm
      · exact hlsc_from_subseq (hlsc_osc η hη)
    · rw [hcrit_osc J]
      refine ⟨?_, fun hall ↦ ⟨hall (Sum.inl ()), fun η hη ↦ ?_⟩⟩
      · rintro ⟨⟨C₀, hC₀⟩, hosc⟩ (⟨⟩ | ⟨η, hη⟩)
        · exact ⟨C₀, hC₀⟩
        · obtain ⟨C, hC⟩ := hosc η hη
          exact ⟨(C : ℝ), fun x hx ↦ Nat.cast_le.mpr (hC x hx)⟩
      · obtain ⟨C, hC⟩ := hall (Sum.inr ⟨η, hη⟩)
        exact ⟨Nat.floor (max C 0), fun x hx ↦ Nat.le_floor ((hC x hx).trans (le_max_left C 0))⟩

end ExampleSTopology

section TopologicalRegularSubmetricCriteria

private lemma exists_metric_limit_no_subseq_of_not_isRegularSubmetricSpace
    {X : Type*} [tX : TopologicalSpace X] (hX : IsSubmetrizableSpace X)
    (hnot : ¬ IsRegularSubmetricSpace X) :
    ∃ (J : Set X) (d : MetricSpace X) (x : ℕ → X) (x₀ : X),
      IsRelativelySeqCompact J ∧ IsCompatibleMetric d ∧
      (∀ k : ℕ, x k ∈ @closure X tX J) ∧
      (∀ (z : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (x ∘ φ) atTop (@nhds X tX z)) ∧
      Tendsto x atTop (@nhds X d.toUniformSpace.toTopologicalSpace x₀) ∧
      x₀ ∉ Set.range x := by
  classical
  have hnot_cl : ¬ ∀ J : Set X, IsRelativelySeqCompact J → @IsCompact X tX (@closure X tX J) :=
    fun hall ↦ hnot ⟨hX, hall⟩
  push Not at hnot_cl
  rcases hnot_cl with ⟨J, hJ, hnot_comp⟩
  have hnot_rel : ¬ @IsRelativelySeqCompact X tX (@closure X tX J) :=
    fun hrel ↦ hnot_comp (isCompact_closure_of_isRelativelySeqCompact hX hrel)
  rw [@isRelativelySeqCompact_def X tX] at hnot_rel
  push Not at hnot_rel
  rcases hnot_rel with ⟨y, hy_cl, hy_nosub⟩
  rcases (isSubmetrizableSpace_iff_exists_isCompatibleMetric X).mp hX with ⟨d, hd⟩
  have hle : tX ≤ d.toUniformSpace.toTopologicalSpace := (@isCompatibleMetric_def X tX d).mp hd
  have hJ_rel_d : @IsRelativelySeqCompact X d.toUniformSpace.toTopologicalSpace J := by
    rw [@isRelativelySeqCompact_def X d.toUniformSpace.toTopologicalSpace]
    intro u hu
    rcases (isRelativelySeqCompact_def J).mp hJ u hu with ⟨z₀, φ, hφ, hlim⟩
    exact ⟨z₀, φ, hφ, tendsto_of_top_le' hle hlim⟩
  have hcl_eq : @closure X tX J = @closure X d.toUniformSpace.toTopologicalSpace J :=
    (closure_eq_metric_closure_and_seqLimits hJ d hd).1
  have hcl_seq_d : @IsSeqCompact X d.toUniformSpace.toTopologicalSpace (@closure X tX J) := by
    rw [hcl_eq]
    exact @metric_isSeqCompact_closure_of_isRelativelySeqCompact X d J hJ_rel_d
  rcases hcl_seq_d hy_cl with ⟨x₀, _, φ, hφ_mono, hlim_d⟩
  let w : ℕ → X := y ∘ φ
  have hw_nosub : ∀ (z : X) (ψ : ℕ → ℕ), StrictMono ψ →
      ¬ Tendsto (w ∘ ψ) atTop (@nhds X tX z) := fun z ψ hψ_mono hlim_z ↦
    hy_nosub z (φ ∘ ψ) (hφ_mono.comp hψ_mono) hlim_z
  have hev_ne : ∀ᶠ k : ℕ in atTop, w k ≠ x₀ := by
    by_contra hnot_ev
    have hfreq : ∃ᶠ k : ℕ in atTop, w k = x₀ :=
      Filter.frequently_atTop.mpr (by simpa using hnot_ev)
    rcases extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ_eq⟩
    exact hw_nosub x₀ ψ hψ_mono (tendsto_atTop_of_eventually_const (i₀ := 0) fun r _ ↦ hψ_eq r)
  rcases Filter.eventually_atTop.mp hev_ne with ⟨K₀, hK₀⟩
  let x : ℕ → X := fun k ↦ w (k + K₀)
  refine ⟨J, d, x, x₀, hJ, hd, fun k ↦ hy_cl (φ (k + K₀)), ?_, ?_, ?_⟩
  · intro z ψ hψ_mono hlim_z
    exact hw_nosub z (fun r ↦ ψ r + K₀) (fun _ _ hab ↦ Nat.add_lt_add_right (hψ_mono hab) K₀) hlim_z
  · exact hlim_d.comp (tendsto_add_atTop_nat K₀)
  · rintro ⟨k, hkx⟩
    exact hK₀ (k + K₀) (Nat.le_add_left K₀ k) hkx

private lemma contradiction_of_isClosed_range {X : Type*} [tX : TopologicalSpace X]
    [RegularSpace X] {J : Set X} (hJ : IsRelativelySeqCompact J) (d : MetricSpace X)
    (hd : IsCompatibleMetric d) {x : ℕ → X} {x₀ : X}
    (hx_cl : ∀ k : ℕ, x k ∈ @closure X tX J)
    (hx_lim_d : Tendsto x atTop (@nhds X d.toUniformSpace.toTopologicalSpace x₀))
    (hx₀_notMem : x₀ ∉ Set.range x) (hF_closed : @IsClosed X tX (Set.range x)) :
    False := by
  have hle : tX ≤ d.toUniformSpace.toTopologicalSpace := (@isCompatibleMetric_def X tX d).mp hd
  rcases Filter.disjoint_iff.mp (RegularSpace.regular hF_closed hx₀_notMem) with
    ⟨U, hU_nhds, V, hV_nhds, hdisj⟩
  rw [mem_nhdsSet_iff_forall] at hU_nhds
  have hex_z : ∀ k : ℕ, ∃ z ∈ J, z ∈ U ∧ @dist X d.toDist z (x k) < 1 / ((k : ℝ) + 1) := by
    intro k
    let B : Set X := @Metric.ball X d.toPseudoMetricSpace (x k) (1 / ((k : ℝ) + 1))
    have hBk_open : @IsOpen X tX B := hle B (@Metric.isOpen_ball X d.toPseudoMetricSpace _ _)
    have hBk_mem : x k ∈ B :=
      @Metric.mem_ball_self X d.toPseudoMetricSpace (x k) (1 / ((k : ℝ) + 1)) (by positivity)
    have hUB_nhds : U ∩ B ∈ @nhds X tX (x k) :=
      Filter.inter_mem (hU_nhds (x k) ⟨k, rfl⟩) (hBk_open.mem_nhds hBk_mem)
    rcases mem_closure_iff_nhds.mp (hx_cl k) (U ∩ B) hUB_nhds with ⟨z, ⟨hzU, hzB⟩, hzJ⟩
    exact ⟨z, hzJ, hzU, hzB⟩
  choose z hzJ hzU hzdist using hex_z
  rcases (isRelativelySeqCompact_def J).mp hJ z hzJ with ⟨y₀, ψ, hψ_mono, hlim_tX⟩
  have hlim_td_y₀ : Tendsto (z ∘ ψ) atTop (@nhds X d.toUniformSpace.toTopologicalSpace y₀) :=
    tendsto_of_top_le' hle hlim_tX
  have hlim_td_x₀ : Tendsto (z ∘ ψ) atTop (@nhds X d.toUniformSpace.toTopologicalSpace x₀) := by
    rw [@metric_tendsto_nhds_iff X d] at hx_lim_d ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    filter_upwards
      [hψ_mono.tendsto_atTop.eventually (hx_lim_d (ε / 2) (half_pos hε)),
        eventually_ge_atTop N] with r hr1 hr2
    have hψr : (N : ℝ) ≤ (ψ r : ℝ) := Nat.cast_le.mpr (hr2.trans (hψ_mono.id_le r))
    have hsmall : 1 / ((ψ r : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hN1 : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    have htri : @dist X d.toDist (z (ψ r)) x₀ ≤
        @dist X d.toDist (z (ψ r)) (x (ψ r)) + @dist X d.toDist (x (ψ r)) x₀ :=
      @dist_triangle X d.toPseudoMetricSpace _ _ _
    have hd1 : @dist X d.toDist (z (ψ r)) (x (ψ r)) < 1 / ((ψ r : ℝ) + 1) := hzdist (ψ r)
    have hd2 : @dist X d.toDist (x (ψ r)) x₀ < ε / 2 := hr1
    change @dist X d.toDist (z (ψ r)) x₀ < ε
    linarith
  have hy₀_eq : y₀ = x₀ := @metric_tendsto_nhds_unique X d (z ∘ ψ) y₀ x₀ hlim_td_y₀ hlim_td_x₀
  have hlim_x₀ : Tendsto (z ∘ ψ) atTop (@nhds X tX x₀) := hy₀_eq ▸ hlim_tX
  rcases (Filter.eventually_atTop.mp (hlim_x₀ hV_nhds)) with ⟨r, hrV⟩
  exact Set.disjoint_left.mp hdisj (hzU (ψ r)) (hrV r le_rfl)

/-- Proposition 4.13 (`Cadlaguity_ArXiv.tex:526–553`, part 1): every regular sequential
submetrizable space is a regular submetric space. -/
theorem isRegularSubmetricSpace_of_regularSpace_of_sequentialSpace {X : Type*}
    [TopologicalSpace X] [RegularSpace X] [SequentialSpace X] (hX : IsSubmetrizableSpace X) :
    IsRegularSubmetricSpace X := by
  have : T2Space X := hX.t2Space
  by_contra hnot
  rcases exists_metric_limit_no_subseq_of_not_isRegularSubmetricSpace hX hnot with
    ⟨J, d, x, x₀, hJ, hd, hx_cl, hx_nosub, hx_lim_d, hx₀_notMem⟩
  have hF_closed : IsClosed (Set.range x) := by
    refine IsSeqClosed.isClosed fun w w₀ hw hw_lim ↦ ?_
    choose m hm using hw
    by_cases hm_fin : (Set.range m).Finite
    · have : Finite (Set.range m) := Set.Finite.to_subtype hm_fin
      rcases Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨m n, ⟨n, rfl⟩⟩ : Set.range m)) with
        ⟨⟨m₀, _⟩, hinf_m⟩
      have hfreq : ∃ᶠ n : ℕ in atTop, m n = m₀ := by
        rw [Filter.frequently_atTop]
        intro a
        by_contra hall
        push Not at hall
        have hsub : ((fun n ↦ (⟨m n, ⟨n, rfl⟩⟩ : Set.range m)) ⁻¹' {⟨m₀, ‹_›⟩}) ⊆
            (Finset.range a : Set ℕ) := by
          intro n hn
          rw [Finset.mem_coe, Finset.mem_range]
          by_contra hge
          exact hall n (by omega) (congrArg Subtype.val hn)
        exact (Set.infinite_coe_iff.mp hinf_m) ((Finset.finite_toSet (Finset.range a)).subset hsub)
      rcases extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ_m⟩
      have hconst : Tendsto (w ∘ ψ) atTop (𝓝 (x m₀)) :=
        tendsto_atTop_of_eventually_const (i₀ := 0) fun r _ ↦ by
          rw [Function.comp_apply, ← hm (ψ r), hψ_m r]
      exact ⟨m₀, (tendsto_nhds_unique (hw_lim.comp hψ_mono.tendsto_atTop) hconst).symm⟩
    · rw [Set.not_finite] at hm_fin
      have hunbdd : ∀ N : ℕ, ∃ n : ℕ, N < m n := fun N ↦ by
        by_contra hall; push Not at hall
        exact hm_fin ((Finset.finite_toSet (Finset.range (N + 1))).subset fun _ ⟨n, hn⟩ ↦
          hn ▸ Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := hall n; omega)))
      have hnext : ∀ prev : ℕ, ∃ n : ℕ, prev < n ∧ m prev < m n := by
        intro prev
        let S_le : Finset ℕ := (Finset.range (prev + 1)).image m
        let M : ℕ := max (m prev) (S_le.sup id)
        rcases hunbdd M with ⟨n, hmn⟩
        have hgt_prev : prev < n := by
          by_contra hle
          have hmem : m n ∈ S_le := Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
          have hle_sup : m n ≤ M := (Finset.le_sup (f := id) hmem).trans (le_max_right _ _)
          omega
        exact ⟨n, hgt_prev, lt_of_le_of_lt (le_max_left _ _) hmn⟩
      let r : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hnext prev))
      have hr_succ : ∀ k : ℕ, r k < r (k + 1) ∧ m (r k) < m (r (k + 1)) := fun k ↦
        Classical.choose_spec (hnext (r k))
      have hmr_mono : StrictMono (m ∘ r) := strictMono_nat_of_lt_succ fun k ↦ (hr_succ k).2
      have hsub_lim : Tendsto (x ∘ (m ∘ r)) atTop (𝓝 w₀) := by
        have heq : x ∘ (m ∘ r) = w ∘ r := funext fun k ↦ hm (r k)
        rw [heq]
        exact hw_lim.comp (strictMono_nat_of_lt_succ fun k ↦ (hr_succ k).1).tendsto_atTop
      exact absurd hsub_lim (hx_nosub w₀ (m ∘ r) hmr_mono)
  exact contradiction_of_isClosed_range hJ d hd hx_cl hx_lim_d hx₀_notMem hF_closed

/-- Proposition 4.13 (`Cadlaguity_ArXiv.tex:526–553`, part 2): every regular first-countable
submetrizable space is a regular submetric space. -/
theorem isRegularSubmetricSpace_of_regularSpace_of_firstCountableTopology {X : Type*}
    [tX : TopologicalSpace X] [RegularSpace X] [FirstCountableTopology X]
    (hX : IsSubmetrizableSpace X) :
    IsRegularSubmetricSpace X := by
  have : T2Space X := hX.t2Space
  by_contra hnot
  rcases exists_metric_limit_no_subseq_of_not_isRegularSubmetricSpace hX hnot with
    ⟨J, d, x, x₀, hJ, hd, hx_cl, hx_nosub, hx_lim_d, hx₀_notMem⟩
  by_cases hF_closed : @IsClosed X tX (Set.range x)
  · exact contradiction_of_isClosed_range hJ d hd hx_cl hx_lim_d hx₀_notMem hF_closed
  · have hle : tX ≤ d.toUniformSpace.toTopologicalSpace := (@isCompatibleMetric_def X tX d).mp hd
    have hcl_sub : @closure X tX (Set.range x) ⊆ insert x₀ (Set.range x) := by
      refine @closure_minimal X tX (Set.range x) (insert x₀ (Set.range x))
        (Set.subset_insert x₀ (Set.range x)) ?_
      have hcomp_d : @IsCompact X d.toUniformSpace.toTopologicalSpace (insert x₀ (Set.range x)) :=
        @Filter.Tendsto.isCompact_insert_range X d.toUniformSpace.toTopologicalSpace x x₀ hx_lim_d
      have hclosed_d : @IsClosed X d.toUniformSpace.toTopologicalSpace (insert x₀ (Set.range x)) :=
        @metric_isClosed_of_isCompact X d (insert x₀ (Set.range x)) hcomp_d
      rw [← @isOpen_compl_iff X _ tX]
      exact hle _ ((@isOpen_compl_iff X _ d.toUniformSpace.toTopologicalSpace).mpr hclosed_d)
    have hx₀_cl : x₀ ∈ @closure X tX (Set.range x) := by
      have hne : @closure X tX (Set.range x) ≠ Set.range x :=
        fun heq ↦ hF_closed (heq ▸ @isClosed_closure X tX (Set.range x))
      rcases Set.exists_of_ssubset (ssubset_of_subset_of_ne (@subset_closure X tX _) hne.symm) with
        ⟨y, hy_cl, hy_notMem⟩
      rcases hcl_sub hy_cl with rfl | hy_range
      · exact hy_cl
      · exact absurd hy_range hy_notMem
    rcases (nhds_basis_opens x₀).exists_antitone_subbasis with ⟨V, _, hV_basis⟩
    have hfin : ∀ j : ℕ, ∃ W : Set X, @IsOpen X tX W ∧ x₀ ∈ W ∧ x j ∉ W := fun j ↦ by
      rcases t2_separation (fun heq ↦ hx₀_notMem ⟨j, heq.symm⟩) with
        ⟨W₁, W₂, hW₁, _, hx₀W₁, hxjW₂, hdisj⟩
      exact ⟨W₁, hW₁, hx₀W₁, fun hmem ↦ Set.disjoint_left.mp hdisj hmem hxjW₂⟩
    choose W hW_open hx₀W hxjW using hfin
    have hex_next : ∀ (m N : ℕ), ∃ k : ℕ, N < k ∧ x k ∈ V m := fun m N ↦ by
      let U_avoid : Set X := ⋂ j ∈ Finset.range (N + 1), W j
      have hU_open : @IsOpen X tX U_avoid :=
        @isOpen_biInter_finset X ℕ tX (Finset.range (N + 1)) W fun j _ ↦ hW_open j
      have hx₀U : x₀ ∈ U_avoid := Set.mem_biInter fun j _ ↦ hx₀W j
      have hVU_nhds : V m ∩ U_avoid ∈ @nhds X tX x₀ :=
        Filter.inter_mem (hV_basis.mem_iff.mpr ⟨m, Set.Subset.rfl⟩) (hU_open.mem_nhds hx₀U)
      rcases mem_closure_iff_nhds.mp hx₀_cl (V m ∩ U_avoid) hVU_nhds with
        ⟨_, ⟨hxkV, hxkU⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, hxkV⟩
      by_contra hle
      exact hxjW k (Set.mem_iInter₂.mp hxkU k (Finset.mem_range.mpr (by omega)))
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex_next 0 0))
      (fun m prev ↦ Classical.choose (hex_next (m + 1) prev))
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hex_next (m + 1) (φ m))).1
    have hφ_mem : ∀ m : ℕ, x (φ m) ∈ V m := fun m ↦ by
      cases m with
      | zero => exact (Classical.choose_spec (hex_next 0 0)).2
      | succ m => exact (Classical.choose_spec (hex_next (m + 1) (φ m))).2
    have hlim_x₀ : Tendsto (x ∘ φ) atTop (@nhds X tX x₀) :=
      hV_basis.tendsto_right_iff.mpr fun m _ ↦
        Filter.eventually_atTop.mpr ⟨m, fun r hr ↦ hV_basis.antitone hr (hφ_mem r)⟩
    exact absurd hlim_x₀ (hx_nosub x₀ φ hφ_mono)

end TopologicalRegularSubmetricCriteria

end Papers.arxiv_2609_33841
