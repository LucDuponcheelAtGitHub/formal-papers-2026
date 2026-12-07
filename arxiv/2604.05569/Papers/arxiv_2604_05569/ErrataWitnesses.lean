module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaan Kristjan Kaasik, "A note on attaining diameter two properties in Lipschitz-free spaces",
arXiv:2604.05569 (v1), https://arxiv.org/abs/2604.05569v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/
public import PaperLib.Analysis.LipschitzFree.Duality
public import TauCeti.Topology.MetricSpace.Length
public import TauCeti.Topology.Path.Variation

/-!
# Errata Counterexample Witnesses for `arXiv:2604.05569`

Constructive counterexample witnesses on complete length metric spaces (`Fin 2 → ℝ` with the
supremum metric `Pi.metricSpace` and `ℝ`) demonstrating two statement discrepancies in
Jaan Kristjan Kaasik, *A note on attaining diameter two properties in Lipschitz-free spaces*
(`main.tex`).

## Main declarations

* `Papers.arxiv_2604_05569.negFirstCoordLipZero`,
  `Papers.arxiv_2604_05569.negFirstCoordLipZero_def`,
  `Papers.arxiv_2604_05569.negFirstCoordLipZero_apply`: the norm-one pointed Lipschitz functional
  `p ↦ -(p 0)` on `(Fin 2 → ℝ, 0)`.
* `Papers.arxiv_2604_05569.backtrackVertices`,
  `Papers.arxiv_2604_05569.backtrackVertices_def`,
  `Papers.arxiv_2604_05569.backtrackPath`,
  `Papers.arxiv_2604_05569.backtrackPath_def`: piecewise-affine path from `fun _ ↦ 0` to
  `![10, 5]` visiting `![1, 6]` before `![5, 5]` with total variation `15`.
* `Papers.arxiv_2604_05569.unitOscillationVertices`,
  `Papers.arxiv_2604_05569.unitOscillationVertices_def`,
  `Papers.arxiv_2604_05569.unitOscillationPath`,
  `Papers.arxiv_2604_05569.unitOscillationPath_def`: piecewise-affine path from `0 : ℝ` to
  `1 : ℝ` traversing `0 → 1 → 0 → 1` with image `[0, 1]` and total variation `3`.
* `Papers.arxiv_2604_05569.erratum_lemma_molecule_in_slice_counterexample`: counterexample to
  the stated form of Lemma 2.1 (`main.tex:153-209`), satisfying all stated hypotheses on the
  complete length space `Fin 2 → ℝ` while violating the lower bound on `⟨f, m_{u,v}⟩`.
* `Papers.arxiv_2604_05569.erratum_path_length_ball_cover_counterexample`: counterexample to
  the ball-cover path-length bound in the proof of Theorem 2.2 (`main.tex:265-274`, `282-287`)
  on `ℝ`.

## Source correspondence

* `main.tex`:
  * Section 2, Lemma 2.1 (lines 153–209):
    `Papers.arxiv_2604_05569.erratum_lemma_molecule_in_slice_counterexample`.
  * Section 2, Theorem 2.2 (lines 265–274 and 282–287):
    `Papers.arxiv_2604_05569.erratum_path_length_ball_cover_counterexample`.

## Formalization Notes

Two statement discrepancies in `main.tex` are witnessed here:

1. **Backtracking paths in Lemma 2.1 (lines 153–209)**: the hypothesis
   `d(x, u) < d(x, v)` does not force `u` to precede `v` along `γ`, so
   `d(x, u) + d(u, v) + d(v, y) ≤ L(γ)` can fail. On `Fin 2 → ℝ` with the supremum metric,
   `x = (0, 0)`, `y = (10, 5)`, `u = (5, 5)`, `v = (1, 6)`, `ε = 1 / 10`, `r = 4`,
   `f p = -(p 0)`, and the piecewise-affine path `x → v → u → y` of length `15`, every
   hypothesis holds while `⟨f, m_{u,v}⟩ = -1 ≤ -1 / 2 = 1 - (15 - 9) / 4`.
2. **Covering a rectifiable path by open balls (Theorem 2.2, lines 265–274 and
   282–287)**: `Im γ ⊆ ⋃ p ∈ F, B(p, R)` does not imply `L(γ) ≤ ∑ p ∈ F, diam(B(p, R))`. On `ℝ`,
   the oscillating path `0 → 1 → 0 → 1` has range `[0, 1] ⊆ B(1 / 2, 3 / 5)` and length `3`,
   strictly exceeding `diam(B(1 / 2, 3 / 5)) = 6 / 5`.
-/

public section

open Metric Set

namespace Papers.arxiv_2604_05569

private lemma pi_fin2_dist_eq (a b : Fin 2 → ℝ) :
    dist a b = max |a 0 - b 0| |a 1 - b 1| := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff (le_max_iff.mpr (Or.inl (abs_nonneg _)))]
    intro i
    fin_cases i
    · simp [Real.dist_eq]
    · simp [Real.dist_eq]
  · refine max_le ?_ ?_
    · simpa [Real.dist_eq] using dist_le_pi_dist a b 0
    · simpa [Real.dist_eq] using dist_le_pi_dist a b 1

private lemma eVariationOn_segment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : eVariationOn (Path.segment a b) Set.univ = ENNReal.ofReal (dist a b) := by
  rw [← Path.eVariationOn_extend,
    eVariationOn.eq_of_eqOn (Path.eqOn_extend_segment a b),
    (TauCeti.isGeodesicSegment_lineMap a b).eVariationOn_eq, edist_dist]

private lemma mem_range_concat {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p : Fin (n + 1) → X) (F : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (j : Fin (n + 1)) : p j ∈ Set.range (Path.concat p F) := by
  induction n with
  | zero =>
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    rw [Path.concat_zero]
    exact Path.source_mem_range _
  | succ n ih =>
    have hcoe :
        ⇑(Path.concat p F) =
          ⇑((Path.concat (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc)).trans (F (Fin.last n))) :=
      congrArg (fun q : Path (p 0) (p (Fin.last (n + 1))) ↦ (q : unitInterval → X))
        (Path.concat_succ p F)
    rw [hcoe, Path.trans_range]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact Set.mem_union_right _ (Path.target_mem_range _)
    · exact Set.mem_union_left _ (ih (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc) i)

private lemma range_concat_subset {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p : Fin (n + 1) → X) (F : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    {s : Set X} (h0 : p 0 ∈ s) (hF : ∀ k : Fin n, Set.range (F k) ⊆ s) :
    Set.range (Path.concat p F) ⊆ s := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    rintro _ ⟨_, rfl⟩
    exact h0
  | succ n ih =>
    have hcoe :
        ⇑(Path.concat p F) =
          ⇑((Path.concat (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc)).trans (F (Fin.last n))) :=
      congrArg (fun q : Path (p 0) (p (Fin.last (n + 1))) ↦ (q : unitInterval → X))
        (Path.concat_succ p F)
    rw [hcoe, Path.trans_range]
    exact Set.union_subset
      (ih (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc) h0 (fun k ↦ hF k.castSucc))
      (hF (Fin.last n))

/-- The norm-one pointed Lipschitz functional `p ↦ -(p 0)` on `(Fin 2 → ℝ, 0)`. -/
@[expose] noncomputable def negFirstCoordLipZero : LipZeroMap (Fin 2 → ℝ) 0 ℝ :=
  LipZeroMap.mkOfIsLipschitz (fun p : Fin 2 → ℝ ↦ -(p 0))
    (by
      refine Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun p q ↦ ?_⟩
      rw [one_mul, Real.dist_eq, neg_sub_neg, abs_sub_comm]
      simpa [Real.dist_eq] using dist_le_pi_dist p q 0)
    (by simp)

/-- Equational unfolding of `Papers.arxiv_2604_05569.negFirstCoordLipZero`. -/
theorem negFirstCoordLipZero_def :
    negFirstCoordLipZero =
      LipZeroMap.mkOfIsLipschitz (fun p : Fin 2 → ℝ ↦ -(p 0))
        (by
          refine Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun p q ↦ ?_⟩
          rw [one_mul, Real.dist_eq, neg_sub_neg, abs_sub_comm]
          simpa [Real.dist_eq] using dist_le_pi_dist p q 0)
        (by simp) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2604_05569.negFirstCoordLipZero`. -/
@[simp, grind =]
theorem negFirstCoordLipZero_apply (p : Fin 2 → ℝ) :
    negFirstCoordLipZero p = -(p 0) :=
  rfl

/-- Ordered vertices `x = (0, 0)`, `v = (1, 6)`, `u = (5, 5)`, `y = (10, 5)` in `Fin 2 → ℝ`
for the backtracking path witness. -/
@[expose] def backtrackVertices : Fin 4 → (Fin 2 → ℝ) :=
  ![fun _ ↦ 0, ![1, 6], ![5, 5], ![10, 5]]

/-- Equational unfolding of `Papers.arxiv_2604_05569.backtrackVertices`. -/
theorem backtrackVertices_def :
    backtrackVertices = ![fun _ ↦ 0, ![1, 6], ![5, 5], ![10, 5]] :=
  rfl

/-- Piecewise-affine path in `Fin 2 → ℝ` from `fun _ ↦ 0` to `![10, 5]` visiting
`![1, 6]` before `![5, 5]`. -/
@[expose] noncomputable def backtrackPath : Path (fun _ : Fin 2 ↦ (0 : ℝ)) ![10, 5] :=
  Path.concat backtrackVertices
    (fun k ↦ Path.segment (backtrackVertices k.castSucc) (backtrackVertices k.succ))

/-- Equational unfolding of `Papers.arxiv_2604_05569.backtrackPath`. -/
theorem backtrackPath_def :
    backtrackPath =
      Path.concat backtrackVertices
        (fun k ↦ Path.segment (backtrackVertices k.castSucc) (backtrackVertices k.succ)) :=
  rfl

/-- Counterexample witnessing that requiring `u, v ∈ Set.range γ` and `dist x u < dist x v`
along a rectifiable path `γ : Path x y` does not prevent a backtracking path `x → v → u → y`
from violating `1 - (L(γ) - (1 - ε) * dist x y) / r < ⟨f, m_{u,v}⟩` even on the complete length
metric space `Fin 2 → ℝ` with the supremum norm. -/
theorem erratum_lemma_molecule_in_slice_counterexample :
    let p₀ : Fin 2 → ℝ := 0
    let x : Fin 2 → ℝ := fun _ ↦ 0
    let y : Fin 2 → ℝ := ![10, 5]
    let u : Fin 2 → ℝ := ![5, 5]
    let v : Fin 2 → ℝ := ![1, 6]
    let ε : ℝ := 1 / 10
    let r : ℝ := 4
    let f : LipZeroMap (Fin 2 → ℝ) p₀ ℝ := negFirstCoordLipZero
    let γ : Path x y := backtrackPath
    CompleteSpace (Fin 2 → ℝ) ∧
    TauCeti.IsLengthSpace (Fin 2 → ℝ) ∧
    f ∈ Metric.sphere (0 : LipZeroMap (Fin 2 → ℝ) p₀ ℝ) 1 ∧
    0 < ε ∧ 0 < r ∧ x ≠ y ∧
    1 - ε < (LipschitzFree.dualEquiv (Fin 2 → ℝ) p₀).symm f (LipschitzFree.molecule p₀ x y) ∧
    r < dist x y ∧
    u ∈ Set.range γ ∧ v ∈ Set.range γ ∧
    r ≤ dist u v ∧ dist x u < dist x v ∧
    BoundedVariationOn γ Set.univ ∧
    (LipschitzFree.dualEquiv (Fin 2 → ℝ) p₀).symm f (LipschitzFree.molecule p₀ u v) ≤
      1 - ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / r := by
  intro p₀ x y u v ε r f γ
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (LipZeroMap.norm_le_iff zero_le_one).mpr fun p q ↦ ?_
      dsimp only [p₀, f]
      rw [one_mul, Real.norm_eq_abs, negFirstCoordLipZero_apply, negFirstCoordLipZero_apply,
        neg_sub_neg, abs_sub_comm]
      simpa [Real.dist_eq] using dist_le_pi_dist p q 0
    · refine LipZeroMap.le_norm_of_mul_dist_le (p := ![1, 0]) (q := 0) ?_ ?_
      · rw [pi_fin2_dist_eq]
        norm_num
      · rw [pi_fin2_dist_eq]
        dsimp only [p₀, f]
        rw [Real.norm_eq_abs, negFirstCoordLipZero_apply, negFirstCoordLipZero_apply]
        norm_num
  have hxy_dist : dist x y = 10 := by
    rw [pi_fin2_dist_eq]
    norm_num [x, y]
  have huv_dist : dist u v = 4 := by
    rw [pi_fin2_dist_eq]
    norm_num [u, v]
  have hxu_dist : dist x u = 5 := by
    rw [pi_fin2_dist_eq]
    norm_num [x, u]
  have hxv_dist : dist x v = 6 := by
    rw [pi_fin2_dist_eq]
    norm_num [x, v]
  have hvu_dist : dist v u = 4 := by
    rw [dist_comm, huv_dist]
  have huy_dist : dist u y = 5 := by
    rw [pi_fin2_dist_eq]
    norm_num [u, y]
  have hf_xy :
      (LipschitzFree.dualEquiv (Fin 2 → ℝ) p₀).symm f (LipschitzFree.molecule p₀ x y) = 1 := by
    rw [LipschitzFree.dualEquiv_symm_molecule, hxy_dist]
    dsimp only [p₀, f]
    rw [negFirstCoordLipZero_apply, negFirstCoordLipZero_apply]
    norm_num [x, y]
  have hf_uv :
      (LipschitzFree.dualEquiv (Fin 2 → ℝ) p₀).symm f (LipschitzFree.molecule p₀ u v) = -1 := by
    rw [LipschitzFree.dualEquiv_symm_molecule, huv_dist]
    dsimp only [p₀, f]
    rw [negFirstCoordLipZero_apply, negFirstCoordLipZero_apply]
    norm_num [u, v]
  have hvar : eVariationOn γ Set.univ = ENNReal.ofReal 15 := by
    have hcoe :
        ⇑γ = ⇑(Path.concat backtrackVertices
          fun k ↦ Path.segment (backtrackVertices k.castSucc) (backtrackVertices k.succ)) := rfl
    rw [hcoe, Path.eVariationOn_concat]
    simp_rw [eVariationOn_segment]
    rw [Fin.sum_univ_three]
    change ENNReal.ofReal (dist x v) + ENNReal.ofReal (dist v u) + ENNReal.ofReal (dist u y) =
      ENNReal.ofReal 15
    rw [hxv_dist, hvu_dist, huy_dist, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hbv : BoundedVariationOn γ Set.univ := by
    rw [BoundedVariationOn, hvar]
    exact ENNReal.ofReal_ne_top
  have hvar_real : (eVariationOn γ Set.univ).toReal = 15 := by
    rw [hvar, ENNReal.toReal_ofReal (by norm_num)]
  have hu_mem : u ∈ Set.range γ := by
    have hcoe :
        ⇑γ = ⇑(Path.concat backtrackVertices
          fun k ↦ Path.segment (backtrackVertices k.castSucc) (backtrackVertices k.succ)) := rfl
    rw [hcoe]
    exact mem_range_concat backtrackVertices _ 2
  have hv_mem : v ∈ Set.range γ := by
    have hcoe :
        ⇑γ = ⇑(Path.concat backtrackVertices
          fun k ↦ Path.segment (backtrackVertices k.castSucc) (backtrackVertices k.succ)) := rfl
    rw [hcoe]
    exact mem_range_concat backtrackVertices _ 1
  have hxy_ne : x ≠ y := by
    intro h
    have h0 := congrFun h 0
    simp [x, y] at h0
  refine ⟨inferInstance, inferInstance, mem_sphere_zero_iff_norm.mpr hf_norm, by norm_num [ε],
    by norm_num [r], hxy_ne, ?_, ?_, hu_mem, hv_mem, ?_, ?_, hbv, ?_⟩
  · rw [hf_xy]
    norm_num [ε]
  · rw [hxy_dist]
    norm_num [r]
  · rw [huv_dist]
  · rw [hxu_dist, hxv_dist]
    norm_num
  · rw [hf_uv, hvar_real, hxy_dist]
    norm_num [ε, r]

/-- Ordered vertices `0, 1, 0, 1` in `ℝ` for the oscillating path witness. -/
@[expose] def unitOscillationVertices : Fin 4 → ℝ :=
  ![0, 1, 0, 1]

/-- Equational unfolding of `Papers.arxiv_2604_05569.unitOscillationVertices`. -/
theorem unitOscillationVertices_def :
    unitOscillationVertices = ![0, 1, 0, 1] :=
  rfl

/-- Piecewise-affine path in `ℝ` from `0` to `1` traversing `0 → 1 → 0 → 1`. -/
@[expose] noncomputable def unitOscillationPath : Path (0 : ℝ) 1 :=
  Path.concat unitOscillationVertices
    (fun k ↦ Path.segment (unitOscillationVertices k.castSucc) (unitOscillationVertices k.succ))

/-- Equational unfolding of `Papers.arxiv_2604_05569.unitOscillationPath`. -/
theorem unitOscillationPath_def :
    unitOscillationPath =
      Path.concat unitOscillationVertices
        (fun k ↦ Path.segment (unitOscillationVertices k.castSucc)
          (unitOscillationVertices k.succ)) :=
  rfl

/-- Counterexample showing that covering the image of a rectifiable path by finitely many open
balls does not bound the length of the path by the sum of the diameters of the balls. -/
theorem erratum_path_length_ball_cover_counterexample :
    let F : Finset ℝ := {1 / 2}
    let R : ℝ := 3 / 5
    let γ : Path (0 : ℝ) 1 := unitOscillationPath
    Set.range γ ⊆ ⋃ p ∈ F, Metric.ball p R ∧
    BoundedVariationOn γ Set.univ ∧
    ∑ p ∈ F, Metric.diam (Metric.ball p R) < (eVariationOn γ Set.univ).toReal := by
  intro F R γ
  have hball0 : (0 : ℝ) ∈ Metric.ball (1 / 2 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq]
    norm_num [R]
  have hball1 : (1 : ℝ) ∈ Metric.ball (1 / 2 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq]
    norm_num [R]
  have hvert : ∀ j : Fin 4, unitOscillationVertices j ∈ Metric.ball (1 / 2 : ℝ) R := by
    intro j
    fin_cases j
    · exact hball0
    · exact hball1
    · exact hball0
    · exact hball1
  have hrange : Set.range γ ⊆ ⋃ p ∈ F, Metric.ball p R := by
    have hcoe :
        ⇑γ = ⇑(Path.concat unitOscillationVertices
          fun k ↦ Path.segment (unitOscillationVertices k.castSucc)
            (unitOscillationVertices k.succ)) := rfl
    rw [hcoe]
    refine Subset.trans (range_concat_subset unitOscillationVertices _ (hvert 0) fun k ↦ ?_) ?_
    · rw [Path.range_segment]
      exact (convex_ball (1 / 2 : ℝ) R).segment_subset (hvert k.castSucc) (hvert k.succ)
    · intro z hz
      exact Set.mem_biUnion (Finset.mem_singleton_self (1 / 2 : ℝ)) hz
  have hvar : eVariationOn γ Set.univ = ENNReal.ofReal 3 := by
    have hcoe :
        ⇑γ = ⇑(Path.concat unitOscillationVertices
          fun k ↦ Path.segment (unitOscillationVertices k.castSucc)
            (unitOscillationVertices k.succ)) := rfl
    rw [hcoe, Path.eVariationOn_concat]
    simp_rw [eVariationOn_segment]
    rw [Fin.sum_univ_three]
    change ENNReal.ofReal (dist (0 : ℝ) 1) + ENNReal.ofReal (dist (1 : ℝ) 0) +
      ENNReal.ofReal (dist (0 : ℝ) 1) = ENNReal.ofReal 3
    have h01 : dist (0 : ℝ) 1 = 1 := by norm_num
    have h10 : dist (1 : ℝ) 0 = 1 := by norm_num
    rw [h01, h10, ← ENNReal.ofReal_add zero_le_one zero_le_one,
      ← ENNReal.ofReal_add (by norm_num) zero_le_one]
    norm_num
  have hbv : BoundedVariationOn γ Set.univ := by
    rw [BoundedVariationOn, hvar]
    exact ENNReal.ofReal_ne_top
  have hvar_real : (eVariationOn γ Set.univ).toReal = 3 := by
    rw [hvar, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hrange, hbv, ?_⟩
  rw [hvar_real, Finset.sum_singleton, Metric.diam_ball_eq (1 / 2 : ℝ) (by norm_num [R])]
  norm_num [R]

end Papers.arxiv_2604_05569
