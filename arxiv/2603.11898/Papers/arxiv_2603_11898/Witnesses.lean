module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.BoxReduction
public import Papers.arxiv_2603_11898.ArithmeticLowerBound
public import Papers.arxiv_2603_11898.ShallowBootstrap
public import Papers.arxiv_2603_11898.OfflineSweep
public import Papers.arxiv_2603_11898.OfflineThreeSided

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Non-Vacuity Witnesses (`arXiv:2603.11898`)

Instantiates the headline data-structure, lower-bound, shallow-cutting, and offline-sweep theorems
of `arXiv:2603.11898` on concrete, non-degenerate multi-color point sets (`n = 8` and `n = 16`,
`φ = 3`, `d ∈ {1, 2, 3}`, `s = 2`, faithful semigroup `(ℕ, +)`) with strictly positive output
complexities (`k = 3`, `K ≥ 5`).

## Main definitions

* `witnessPoints`, `witnessPoints1D`, `witnessPoints2D`, `witnessPoints3D`, `witnessPoints2D16`.

## Main results

* `witness_lemma_1d_dominance_fc`, `witness_lemma_2d_dominance`,
  `witness_thm_tradeoff_dominance_3d`, `witness_col_tradeoff_general_boxes`,
  `witness_remark_inclusion_exclusion`.
* `witness_lemma_chazellesLemma`, `witness_lemma_probabilityHalfSuccesses`,
  `witness_lemma_monochromatic_generators`, `witness_lemma_lower_bound`.
* `witness_obs_shallow_and_repair`, `witness_col_shallow_datastruct_specific_case`.
* `witness_lemma_dominanceOfflineSweep`, `witness_thm_offline_three_sided_2d`.
-/

public section

namespace Papers.arxiv_2603_11898

/-- Concrete `n`-point `3`-colored diagonal point set `{(i + 1, ..., i + 1) | 0 ≤ i < n}` in `ℝ^d`
with color `i mod 3` and unit weight `1`. -/
public def witnessPoints (d n : ℕ) : PointSet d 3 ℝ ℕ :=
  (List.range n).map fun i ↦
    ColoredPoint.unweighted (fun _ : Fin d ↦ ((i + 1 : ℕ) : ℝ)) ⟨i % 3, Nat.mod_lt i (by decide)⟩

/-- Concrete 8-point 3-colored dataset in `ℝ¹`. -/
public abbrev witnessPoints1D : PointSet 1 3 ℝ ℕ := witnessPoints 1 8

/-- Concrete 8-point 3-colored dataset in `ℝ²`. -/
public abbrev witnessPoints2D : PointSet 2 3 ℝ ℕ := witnessPoints 2 8

/-- Concrete 8-point 3-colored dataset in `ℝ³`. -/
public abbrev witnessPoints3D : PointSet 3 3 ℝ ℕ := witnessPoints 3 8

/-- Concrete 16-point 3-colored dataset in `ℝ²` (for `col_shallow_datastruct_specific_case`). -/
public abbrev witnessPoints2D16 : PointSet 2 3 ℝ ℕ := witnessPoints 2 16

private lemma witnessPoints_length (d n : ℕ) : (witnessPoints d n).length = n := by
  simp [witnessPoints]

private lemma colorWeight_pos_of_mem {d φ : ℕ} {α : Type*} (P : PointSet d φ α ℕ)
    (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (p : ColoredPoint d φ α ℕ)
    (hp : p ∈ P) (hin : inQ p.coord) (hw : 0 < p.weight) :
    colorWeight P inQ p.color ≠ 0 := by
  induction P with
  | nil => cases hp
  | cons a tl ih =>
    have hcons : a :: tl = [a] ++ tl := rfl
    rw [hcons, colorWeight_append, colorWeight_singleton]
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [hin, and_self, ↓reduceIte]; omega
    · have := ih htl; omega

private lemma outputComplexity_witnessPoints_eq_three {d n : ℕ} (hn : 3 ≤ n)
    (inQ : (Fin d → ℝ) → Prop) [DecidablePred inQ]
    (h1 : inQ (fun _ ↦ (1 : ℝ))) (h2 : inQ (fun _ ↦ (2 : ℝ))) (h3 : inQ (fun _ ↦ (3 : ℝ))) :
    outputComplexity (witnessPoints d n) inQ = 3 := by
  have hall : ∀ c : Fin 3, colorWeight (witnessPoints d n) inQ c ≠ 0 := by
    intro c
    have hc_lt : c.val < n := lt_of_lt_of_le c.isLt hn
    have hmem : ColoredPoint.unweighted (fun _ : Fin d ↦ ((c.val + 1 : ℕ) : ℝ))
        ⟨c.val % 3, Nat.mod_lt c.val (by decide)⟩ ∈ witnessPoints d n :=
      List.mem_map.mpr ⟨c.val, List.mem_range.mpr hc_lt, rfl⟩
    have hcol : (⟨c.val % 3, Nat.mod_lt c.val (by decide)⟩ : Fin 3) = c :=
      Fin.ext (Nat.mod_eq_of_lt c.isLt)
    have hq : inQ (fun _ : Fin d ↦ ((c.val + 1 : ℕ) : ℝ)) := by
      fin_cases c
      · simpa using h1
      · simpa using h2
      · simpa using h3
    have hne := colorWeight_pos_of_mem (witnessPoints d n) inQ _ hmem hq Nat.one_pos
    simpa [hcol] using hne
  have hrep : CorrectReport (witnessPoints d n) inQ
      ((List.finRange 3).map fun c ↦ (c, colorWeight (witnessPoints d n) inQ c)) := by
    refine ⟨by simp [Function.comp_def, List.nodup_finRange], ?_, ?_⟩
    · intro c w hm
      simp only [List.mem_map, Prod.mk.injEq] at hm
      rcases hm with ⟨c', _, rfl, rfl⟩
      exact ⟨rfl, hall c'⟩
    · intro c _; exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
  simpa using hrep.length_eq.symm

/-- Non-vacuity witness for `lemma_1d_dominance_fc` (`n = 8`, `φ = 3`, `k = 3`). -/
public theorem witness_lemma_1d_dominance_fc :
    let q : DominanceQuery 1 ℝ := ⟨fun _ ↦ 5⟩
    let r := OneDimDominanceDS.buildTimed witnessPoints1D
    r.val.size ≤ 6 * witnessPoints1D.length + 1 ∧
      outputComplexity witnessPoints1D q.contains = 3 ∧
      CorrectReport witnessPoints1D q.contains (r.val.query q).val := by
  have h := lemma_1d_dominance_fc witnessPoints1D
  refine ⟨h.1, ?_, (h.2.2 ⟨fun _ ↦ 5⟩).1⟩
  exact outputComplexity_witnessPoints_eq_three (by decide) _
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- Non-vacuity witness for `lemma_2d_dominance` (`n = 8`, `φ = 3`, `s = 2`, `k = 3`). -/
public theorem witness_lemma_2d_dominance :
    let q : DominanceQuery 2 ℝ := ⟨fun _ ↦ 5⟩
    let r := TwoDimDominanceDS.buildTimed 2 witnessPoints2D
    (r.val.size : ℝ) ≤ 104 * (witnessPoints2D.length : ℝ) * 2 * logBase 2 witnessPoints2D.length ∧
      outputComplexity witnessPoints2D q.contains = 3 ∧
      CorrectReport witnessPoints2D q.contains (r.val.query q).val := by
  have h := lemma_2d_dominance witnessPoints2D 2 le_rfl (by simp [witnessPoints_length])
  refine ⟨by simpa using h.1, ?_, (h.2.2 ⟨fun _ ↦ 5⟩).1⟩
  exact outputComplexity_witnessPoints_eq_three (by decide) _
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- Non-vacuity witness for `thm_tradeoff_dominance_data_structure` in 3D
(`d = 3`, `n = 8`, `φ = 3`, `s = 2`, `k = 3`). -/
public theorem witness_thm_tradeoff_dominance_3d :
    let q : DominanceQuery 3 ℝ := ⟨fun _ ↦ 5⟩
    let r := DominanceDS.buildTimed 1 2 witnessPoints3D
    outputComplexity witnessPoints3D q.contains = 3 ∧
      CorrectReport witnessPoints3D q.contains (r.val.query q).val ∧
      (r.val.size : ℝ) ≤
        (36 * 18 ^ 1 * 3 : ℝ) * (witnessPoints3D.length : ℝ) *
          ((2 : ℝ) * logBase 2 witnessPoints3D.length) ^ 2 := by
  have h := thm_tradeoff_dominance_data_structure 1 witnessPoints3D 2 le_rfl
    (by simp [witnessPoints_length])
  refine ⟨?_, (h.2.2 ⟨fun _ ↦ 5⟩).1, by simpa using h.1⟩
  exact outputComplexity_witnessPoints_eq_three (by decide) _
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- Non-vacuity witness for `col_tradeoff_datastructure_general_boxes` (`d = 2`, `4`-sided box
`[1, 5] × [1, 5]`, `n = 8`, `φ = 3`, `s = 2`, `k = 3`). -/
public theorem witness_col_tradeoff_general_boxes :
    let Q : BoxQuery 2 ℝ (BoxSignature.fullBox 2) := ⟨fun _ ↦ .both 1 5⟩
    let r := buildGeneralBoxDS 0 2 witnessPoints2D
    outputComplexity witnessPoints2D Q.contains = 3 ∧
      CorrectReport witnessPoints2D Q.contains (r.val.query Q).val := by
  have h := col_tradeoff_datastructure_general_boxes 0 witnessPoints2D 2 le_rfl
    (by simp [witnessPoints_length])
  refine ⟨?_, (h.2.2 ⟨fun _ ↦ .both 1 5⟩).1⟩
  exact outputComplexity_witnessPoints_eq_three (by decide) _
    (fun _ ↦ (AxisInterval.contains_both 1 5 1).mpr (by norm_num))
    (fun _ ↦ (AxisInterval.contains_both 1 5 2).mpr (by norm_num))
    (fun _ ↦ (AxisInterval.contains_both 1 5 3).mpr (by norm_num))

/-- Non-vacuity witness for the inclusion/exclusion remark (`φ = 5` colors: `k = 0` vs `5` and
`k = 1` vs `5`). -/
public theorem witness_remark_inclusion_exclusion :
    outputComplexity (incExclPointsZero 5) incExclRectQuery.contains = 0 ∧
      outputComplexity (incExclPointsZero 5) incExclTRQuery.contains = 5 ∧
      outputComplexity (incExclPointsOne 5 (by decide)) incExclRectQuery.contains = 1 ∧
      outputComplexity (incExclPointsOne 5 (by decide)) incExclTRQuery.contains = 5 :=
  ⟨(remark_inclusion_exclusion_not_output_sensitive_zero 5).1,
    (remark_inclusion_exclusion_not_output_sensitive_zero 5).2,
    (remark_inclusion_exclusion_not_output_sensitive_one 5 (by decide)).1,
    (remark_inclusion_exclusion_not_output_sensitive_one 5 (by decide)).2⟩

/-- Non-vacuity witness for `lemma_chazellesLemma` (`d = 2`, `ε = 1/2`, faithful `(ℕ, +)`). -/
public theorem witness_lemma_chazellesLemma :
    ∃ (n₀ : ℕ) (r : ℝ) (GoodP : Set (Fin n₀ → (Fin 2 → ℝ))),
      2 ≤ n₀ ∧ 0 < r ∧ MeasurableSet GoodP ∧
      ENNReal.ofReal (3 / 4) ≤ randPointsMeasure 2 n₀ GoodP ∧
      ∀ P ∈ GoodP, ∀ Γ : StorageScheme P ℕ, Γ.generators.card ≤ 2 * n₀ →
        ENNReal.ofReal (3 / 4) ≤ unitCubeMeasure 2
          {q | r * (Real.log (n₀ : ℝ) / Real.log (2 * ((2 * n₀ : ℕ) : ℝ) / (n₀ : ℝ))) ≤
            (queryCost P Γ q : ℝ)} := by
  obtain ⟨n₀, r, hn₀, hr, huniv⟩ :=
    lemma_chazellesLemma_universal 2 (by decide) (1 / 2) (by norm_num)
  obtain ⟨GoodP, hGm, hGmeas, hper⟩ := huniv n₀ (2 * n₀) le_rfl (by omega)
  refine ⟨n₀, r, GoodP, hn₀, hr, hGm, by norm_num at hGmeas; exact hGmeas, ?_⟩
  intro P hP Γ hcard
  have h := hper isFaithfulSemigroup_nat P hP Γ hcard
  norm_num at h
  simpa using h

/-- Non-vacuity witness for `lemma_probabilityHalfSuccesses` (`n = 4`, `p = 3 / 4`). -/
public theorem witness_lemma_probabilityHalfSuccesses :
    ENNReal.ofReal (3 / 4 : ℝ) ≤
      ProbabilityTheory.binomial 4 ⟨3 / 4, by norm_num, by norm_num⟩
        {k : ℕ | (4 : ℝ) / 2 ≤ (k : ℝ)} :=
  lemma_probabilityHalfSuccesses (n := 4) (by decide) ⟨3 / 4, by norm_num, by norm_num⟩
    (by norm_num)

/-- Non-vacuity witness for `lemma_monochromatic_generators`: a concrete `2`-point `2`-color
optimal storage scheme over faithful `(ℕ, +)` has only monochromatic generators. -/
public theorem witness_lemma_monochromatic_generators :
    let P : Fin 2 → (Fin 1 → ℝ) := fun i _ ↦ (i.val : ℝ)
    let col : Fin 2 → Fin 2 := id
    ∃ Γ : ColoredStorageScheme P col ℕ,
      IsOptimalColoredScheme P col Γ ∧
      Γ.generators.card = 2 ∧
      ∀ g ∈ Γ.generators, ∃ c : Fin 2, ∀ i ∈ g, col i = c := by
  let P : Fin 2 → (Fin 1 → ℝ) := fun i _ ↦ (i.val : ℝ)
  let col : Fin 2 → Fin 2 := id
  let Γ : ColoredStorageScheme P col ℕ :=
    { generators := {{(0 : Fin 2)}, {(1 : Fin 2)}}
      nonempty_gen := fun g hg ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl <;> simp
      answers := fun q c hq ↦ by
        have hdom : domColorSet P col q c = {c} := by
          ext i
          simp only [mem_domColorSet, Finset.mem_singleton, col, id]
          constructor
          · exact fun h ↦ h.2
          · intro hic
            subst hic
            obtain ⟨j, hj⟩ := hq
            have hj' := (mem_domColorSet P col q i j).mp hj
            have hjc : j = i := hj'.2
            exact ⟨hjc ▸ hj'.1, rfl⟩
        refine ⟨{{c}}, ?_, fun _ ↦ 1, Finset.singleton_nonempty _, fun w ↦ by
          rw [hdom]; simp⟩
        intro g hg
        simp only [Finset.mem_singleton] at hg; subst hg
        fin_cases c <;> simp }
  have hcard : Γ.generators.card = 2 := by decide
  have hopt : IsOptimalColoredScheme P col Γ := by
    intro Γ'
    have hmem_c : ∀ c : Fin 2, {c} ∈ Γ'.generators := by
      intro c
      have hq_ne : (domColorSet P col (fun _ ↦ (2 : ℝ)) c).Nonempty := by
        refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ ?_⟩,
          rfl⟩⟩
        fin_cases c <;> simp [P]
      obtain ⟨F, hFsub, coeff, hFne, heq⟩ := Γ'.answers (fun _ ↦ (2 : ℝ)) c hq_ne
      obtain ⟨g, hgF⟩ := hFne
      have hmono := generator_monochromatic_of_answer isFaithfulSemigroup_nat hq_ne
        (fun g' hg' ↦ Γ'.nonempty_gen g' (hFsub hg')) coeff heq g hgF
      have hg_ne := Γ'.nonempty_gen g (hFsub hgF)
      have hgeq : g = {c} := by
        ext i; simp only [Finset.mem_singleton]
        constructor
        · exact fun hi ↦ hmono i hi
        · intro hi
          subst hi
          obtain ⟨j, hj⟩ := hg_ne
          have hjc : j = i := hmono j hj
          exact hjc ▸ hj
      exact hgeq ▸ hFsub hgF
    have hsub : Γ.generators ⊆ Γ'.generators := by
      intro g hg
      simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact hmem_c 0
      · exact hmem_c 1
    exact Finset.card_le_card hsub
  exact ⟨Γ, hopt, hcard, lemma_monochromatic_generators isFaithfulSemigroup_nat Γ hopt⟩

/-- Non-vacuity witness for `lemma_lower_bound_universal` (`d = 2`, `ε = 1/2`, `φ = 3`,
`m = 6 * n₀`, faithful semigroup `(ℕ, +)`). -/
public theorem witness_lemma_lower_bound :
    ∃ (n₀ : ℕ) (R : ℝ) (GoodP : Set (Fin 3 → Fin n₀ → (Fin 2 → ℝ))),
      2 ≤ n₀ ∧ 0 < R ∧ MeasurableSet GoodP ∧
      ENNReal.ofReal (3 / 4) ≤ randColoredPointsMeasure 2 3 n₀ GoodP ∧
      ∀ P ∈ GoodP,
        ∀ (Γ : ColoredStorageScheme (flattenColoredPoints P) (coloredPointColor 3 n₀) ℕ),
          Γ.generators.card ≤ 6 * n₀ →
          ENNReal.ofReal (3 / 4) ≤ unitCubeMeasure 2
            {q | R * (3 : ℝ) *
              (Real.log (n₀ : ℝ) / Real.log (2 * ((6 * n₀ : ℕ) : ℝ) / ((3 * n₀ : ℕ) : ℝ))) ≤
              (coloredQueryCost (flattenColoredPoints P) (coloredPointColor 3 n₀) Γ q : ℝ)} := by
  obtain ⟨n₀, R, hn₀, hR, huniv⟩ :=
    lemma_lower_bound_universal 2 (by decide) (1 / 2) (by norm_num)
  obtain ⟨GoodP, hGm, hGmeas, hper⟩ := huniv 3 n₀ (6 * n₀) (by decide) le_rfl (by omega)
  refine ⟨n₀, R, GoodP, hn₀, hR, hGm, by norm_num at hGmeas; exact hGmeas, ?_⟩
  intro P hP Γ hcard
  have h := hper isFaithfulSemigroup_nat P hP Γ hcard
  norm_num at h
  simpa using h

/-- Non-vacuity witness for `obs:shallow` counterexamples and the sharp half-open repair
`lemma_shallow_halfOpen`. -/
public theorem witness_obs_shallow_and_repair :
    ((bozanisLift3D obsShallowCounterexamplePs).filter fun lp ↦
      decide (closedQuadContains 3 1 1 lp)).length = 3 ∧
    ((bozanisLift3D obsShallowCounterexamplePs).filter fun lp ↦
      decide (closedQuadContains 2 2 1 lp)).length = 2 ∧
    ((bozanisLift3D obsShallowCounterexamplePs).filter fun lp ↦
      decide (halfOpenQuadContains 2 2 1 lp)).length ≤ 1 :=
  ⟨obs_shallow_counterexample_unrestricted.1,
    obs_shallow_counterexample_diagonal_closed.1,
    (lemma_shallow_halfOpen obsShallowCounterexamplePs 1 2 2 le_rfl).1⟩

/-- Non-vacuity witness for `col_shallow_datastruct_specific_case` (`ε = 1 / 2`, `C_φ = 1`,
`n = 16`, `φ = 3 ≤ 1 * log_2 16 = 4`, `k = 3`). -/
public theorem witness_col_shallow_datastruct_specific_case :
    let q : DominanceQuery 2 ℝ := ⟨fun _ ↦ 10⟩
    ∃ (C_S C_Q : ℝ), 0 < C_S ∧ 0 < C_Q ∧
      ∃ ds : ShallowDom2DDS 3 (tradeoffOracleS (1 / 2)) (tradeoffOracleQ (1 / 2))
          (tradeoffOracleCk (1 / 2)) (tradeoffDom3DOracle 3 (by norm_num)),
        outputComplexity witnessPoints2D16 q.contains = 3 ∧
        CorrectReport witnessPoints2D16 q.contains (ds.query q).val ∧
        (ds.size : ℝ) ≤
          C_S * (16 : ℝ) * (logBase 2 16) ^ (2 * (1 / 2 : ℝ)) *
            (logBase 2 16 / logBase 2 (logBase 2 16)) := by
  obtain ⟨C_S, C_Q, hCS, hCQ, hinst⟩ :=
    col_shallow_datastruct_specific_case (1 / 2) 1 (by norm_num) (by norm_num)
  have hlog16 : logBase 2 16 = 4 := by
    rw [logBase_eq_div]
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    have hpos : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp [mul_div_cancel_right₀ _ hpos]
  have hlen : witnessPoints2D16.length = 16 := witnessPoints_length 2 16
  have hφ_le : (3 : ℝ) ≤ 1 * logBase 2 witnessPoints2D16.length := by
    rw [hlen]; norm_num [hlog16]
  obtain ⟨ds, hsz, hq⟩ := hinst (by decide) witnessPoints2D16 (by rw [hlen]) hφ_le
  refine ⟨C_S, C_Q, hCS, hCQ, ds, ?_, (hq ⟨fun _ ↦ 10⟩).1, by rw [hlen] at hsz; exact hsz⟩
  exact outputComplexity_witnessPoints_eq_three (by decide) _
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- Non-vacuity witness for `lemma_dominanceOfflineSweep` in both 2D and 3D (`n = 8`, `φ = 3`,
`s = 2`, 2 queries, `K = 6`). -/
public theorem witness_lemma_dominanceOfflineSweep :
    let Qs2 : List (DominanceQuery 2 ℝ) := [⟨fun _ ↦ 5⟩, ⟨fun _ ↦ 8⟩]
    let Qs3 : List (DominanceQuery 3 ℝ) := [⟨fun _ ↦ 5⟩, ⟨fun _ ↦ 8⟩]
    totalOutputComplexity witnessPoints2D DominanceQuery.contains Qs2 = 6 ∧
      OfflineCorrect witnessPoints2D DominanceQuery.contains Qs2
        (dominanceOfflineSweep 0 2 witnessPoints2D Qs2).trace ∧
      totalOutputComplexity witnessPoints3D DominanceQuery.contains Qs3 = 6 ∧
      OfflineCorrect witnessPoints3D DominanceQuery.contains Qs3
        (dominanceOfflineSweep 1 2 witnessPoints3D Qs3).trace := by
  have h2 := lemma_dominanceOfflineSweep 0 witnessPoints2D [⟨fun _ ↦ 5⟩, ⟨fun _ ↦ 8⟩] 2 le_rfl
    (by simp [witnessPoints_length])
  have h3 := lemma_dominanceOfflineSweep 1 witnessPoints3D [⟨fun _ ↦ 5⟩, ⟨fun _ ↦ 8⟩] 2 le_rfl
    (by simp [witnessPoints_length])
  have hk2_a := outputComplexity_witnessPoints_eq_three (d := 2) (n := 8) (by decide)
    (⟨fun _ ↦ 5⟩ : DominanceQuery 2 ℝ).contains
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hk2_b := outputComplexity_witnessPoints_eq_three (d := 2) (n := 8) (by decide)
    (⟨fun _ ↦ 8⟩ : DominanceQuery 2 ℝ).contains
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hk3_a := outputComplexity_witnessPoints_eq_three (d := 3) (n := 8) (by decide)
    (⟨fun _ ↦ 5⟩ : DominanceQuery 3 ℝ).contains
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hk3_b := outputComplexity_witnessPoints_eq_three (d := 3) (n := 8) (by decide)
    (⟨fun _ ↦ 8⟩ : DominanceQuery 3 ℝ).contains
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  refine ⟨?_, h2.1, ?_, h3.1⟩
  · simp [hk2_a, hk2_b]
  · simp [hk3_a, hk3_b]

/-- Non-vacuity witness for `thm_offline_three_sided_2d` (`n = 8`, `φ = 3`, `s = 2`, two 3-sided
queries `[1, 5] × (-∞, 6]` and `[1, 7] × (-∞, 8]`, `K = 6`). -/
public theorem witness_thm_offline_three_sided_2d :
    let Qs : List (ThreeSidedQuery ℝ) := [⟨1, 5, 6⟩, ⟨1, 7, 8⟩]
    totalOutputComplexity witnessPoints2D ThreeSidedQuery.contains Qs = 6 ∧
      OfflineCorrect witnessPoints2D ThreeSidedQuery.contains Qs
        (offlineThreeSided2D 2 witnessPoints2D Qs).trace := by
  have h := thm_offline_three_sided_2d witnessPoints2D [⟨1, 5, 6⟩, ⟨1, 7, 8⟩] 2 le_rfl
    (by simp [witnessPoints_length])
  have hka := outputComplexity_witnessPoints_eq_three (d := 2) (n := 8) (by decide)
    (⟨1, 5, 6⟩ : ThreeSidedQuery ℝ).contains
    ((ThreeSidedQuery.contains_iff _ _).mpr (by norm_num))
    ((ThreeSidedQuery.contains_iff _ _).mpr (by norm_num))
    ((ThreeSidedQuery.contains_iff _ _).mpr (by norm_num))
  have hkb := outputComplexity_witnessPoints_eq_three (d := 2) (n := 8) (by decide)
    (⟨1, 7, 8⟩ : ThreeSidedQuery ℝ).contains
    ((ThreeSidedQuery.contains_iff _ _).mpr (by norm_num))
    ((ThreeSidedQuery.contains_iff _ _).mpr (by norm_num))
    ((ThreeSidedQuery.contains_iff _ _).mpr (by norm_num))
  exact ⟨by simp [hka, hkb], h.1⟩

end Papers.arxiv_2603_11898
