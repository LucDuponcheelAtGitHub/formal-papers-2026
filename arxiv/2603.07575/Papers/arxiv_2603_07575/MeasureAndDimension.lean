module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmytro Karvatskyi, "Topological, metric and fractal properties of one family of self-similar sets",
arXiv:2603.07575 (v1), https://arxiv.org/abs/2603.07575. Original paper copyright (c) 2026
Dmytro Karvatskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SequenceSpace.AchievementSet.Basic
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Cantorval
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Kakeya
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Trichotomy
public import PaperLib.Dynamics.ConformalIFS.HausdorffDim
public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.SchiefMeasure
public import Papers.arxiv_2603_07575.Decomposition

/-!
# Cantorval Topology, Lebesgue Measure, and Boundary Hausdorff Dimension

This module formalizes Section 3 of Dmytro Karvatskyi, *Topological, metric and fractal properties
of one family of self-similar sets* (`arXiv:2603.07575v2`):

1. **Achievement-set bridge and M-Cantorval topology**: identifies
   `Papers.arxiv_2603_07575.cantorvalSet l` with `Real.achievementSet (cantorvalSeries l)`,
   proves that `Papers.arxiv_2603_07575.cantorvalSeries l` fails Kakeya's condition for
   $l \ge 1$, and establishes that $K_l$ is an M-Cantorval (perfect, regular closed, neither a
   finite union of closed intervals nor homeomorphic to the Cantor set).
2. **Exact Lebesgue measure and open-interval decomposition of the interior**: proves
   $\mathcal{L}^1(K_l) = 1$, $\mathcal{L}^1(\mathrm{int}(K_l)) = 1$, and
   $\mathcal{L}^1(\mathrm{fr}(K_l)) = 0$, establishes the geometric-series identity for the
   interior interval lengths across scales, and expresses $\mathrm{int}(K_l)$ directly as a
   countable pairwise-disjoint union of bounded open intervals of total length $1$
   (`Papers.arxiv_2603_07575.interior_cantorvalSet_eq_iUnion_openIntervals`).
3. **Countable conformal IFS and boundary Hausdorff dimension**: instantiates
   `Dynamics.IsConformalIFS` for `Papers.arxiv_2603_07575.cantorvalOuterMap l` on
   `Papers.arxiv_2603_07575.cantorvalHull l` with ambient open set
   `Papers.arxiv_2603_07575.cantorvalAmbientOpen l` ($l \ge 1$), decomposes $\mathrm{fr}(K_l)$
   into the limit set and the countable orbit of $\{2l / (2l + 1), 1\}$, and proves
   $\dim_{\mathrm{H}}(\mathrm{fr}(K_l)) = \log(2l + 1) / \log(2l + 2) \in (0, 1)$.

## Source correspondence

- `arXiv:2603.07575v2`, Section 3, Cantorval corollary (lines 275--284):
  `cantorvalSet_eq_achievementSet`, `not_satisfiesKakeyaCondition_cantorvalSeries`,
  `isMCantorval_cantorvalSet` (all in `Papers.arxiv_2603_07575`).
- `arXiv:2603.07575v2`, Section 3, `\label{MT}` (lines 344--362): `volume_cantorvalSet`,
  `volume_interior_cantorvalSet`, `volume_frontier_cantorvalSet`,
  `add_tsum_cantorvalInteriorLayerLength`, `interior_cantorvalSet_eq_iUnion_openIntervals`,
  `isConformalIFS_cantorvalOuter`, `hasSum_outerSimilarityEquation`,
  `dimH_cantorvalOuter_limitSet`, `frontier_cantorvalSet_eq_limitSet_union`,
  `dimH_frontier_cantorvalSet`, `toReal_dimH_frontier_cantorvalSet_ne_intCast`
  (all in `Papers.arxiv_2603_07575`).

## Formalization Notes

In the proof of `\label{MT}` (`arXiv:2603.07575v2`, line 355), $\mathrm{fr}(K_l)$ is described as
$\bigcup_p \phi_p(\mathrm{fr}(K_l))$. Because $I_l = [2l / (2l + 1), 1]$ is closed while
$\mathrm{int}(K_l) \cap I_l = (2l / (2l + 1), 1)$, the endpoints $\{2l / (2l + 1), 1\}$ lie in
$\mathrm{fr}(K_l) \setminus \bigcup_p \phi_p(\mathrm{fr}(K_l))$
(`Papers.arxiv_2603_07575.mem_frontier_and_notMem_iUnion_outerMap`). Thus $\mathrm{fr}(K_l)$ is
the union of the limit set with `Papers.arxiv_2603_07575.cantorvalCoreEndpointOrbit l`
(`Papers.arxiv_2603_07575.frontier_cantorvalSet_eq_limitSet_union`), so the Hausdorff dimension
formula holds verbatim (`Papers.arxiv_2603_07575.dimH_frontier_cantorvalSet`). See
`Papers/arxiv_2603_07575/README.md`.
-/

public section

namespace Papers.arxiv_2603_07575

open Dynamics Filter MeasureTheory Metric PaperLib Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Achievement-Set Bridge and M-Cantorval Topology -/

section CantorvalTopology

/-- `Papers.arxiv_2603_07575.cantorvalSet l` equals `Real.achievementSet (cantorvalSeries l)`. -/
theorem cantorvalSet_eq_achievementSet (l : ℕ) :
    cantorvalSet l = Real.achievementSet (cantorvalSeries l) := by
  rw [cantorvalSet_eq_range_subsum, Real.achievementSet_def]
  exact congrArg Set.range (funext fun b ↦ (Real.achievementMap_def _ _).symm)

/-- `Papers.arxiv_2603_07575.cantorvalSeriesTail l n` equals
`Real.seriesTail (cantorvalSeries l) n`. -/
theorem cantorvalSeriesTail_eq_seriesTail (l n : ℕ) :
    cantorvalSeriesTail l n = Real.seriesTail (cantorvalSeries l) n := by
  rw [cantorvalSeriesTail_def, Real.seriesTail_def]

/-- `Papers.arxiv_2603_07575.cantorvalSet l` is a perfect subset of $\mathbb{R}$. -/
theorem perfect_cantorvalSet (l : ℕ) : Perfect (cantorvalSet l) := by
  rw [cantorvalSet_eq_achievementSet]
  exact Real.perfect_achievementSet (cantorvalSeries_pos l) (summable_cantorvalSeries l)

/-- `interior (cantorvalSet l)` is nonempty for every $l \in \mathbb{N}$. -/
theorem nonempty_interior_cantorvalSet (l : ℕ) : (interior (cantorvalSet l)).Nonempty := by
  have hlt : (2 * l : ℝ) / (2 * l + 1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact (nonempty_Ioo.mpr hlt).mono <| interior_maximal
    (Ioo_subset_Icc_self.trans (cantorvalCoreInterval_def l ▸
      cantorvalCoreInterval_subset_cantorvalSet l)) isOpen_Ioo

/-- `Papers.arxiv_2603_07575.cantorvalSet l` is regular closed. -/
theorem closure_interior_cantorvalSet (l : ℕ) :
    closure (interior (cantorvalSet l)) = cantorvalSet l := by
  have hint : (interior (Real.achievementSet (cantorvalSeries l))).Nonempty := by
    rw [← cantorvalSet_eq_achievementSet]; exact nonempty_interior_cantorvalSet l
  simpa only [← cantorvalSet_eq_achievementSet] using
    Real.closure_interior_achievementSet (summable_cantorvalSeries l) hint

/-- The Hausdorff dimension of `Papers.arxiv_2603_07575.cantorvalSet l` equals $1$. -/
theorem dimH_cantorvalSet (l : ℕ) : dimH (cantorvalSet l) = 1 := by
  simpa using Real.dimH_of_nonempty_interior (nonempty_interior_cantorvalSet l)

/-- For $l \ge 1$, `Papers.arxiv_2603_07575.cantorvalSeries l` fails Kakeya's condition. -/
theorem not_satisfiesKakeyaCondition_cantorvalSeries {l : ℕ} (hl : 1 ≤ l) :
    ¬ Real.SatisfiesKakeyaCondition (cantorvalSeries l) := by
  rw [Real.not_satisfiesKakeyaCondition_iff]
  simp_rw [← cantorvalSeriesTail_eq_seriesTail]
  exact ⟨frequently_cantorvalSeriesTail_lt hl,
    (frequently_cantorvalSeries_lt_tail hl).mono fun _ h ↦ h.le⟩

/-- Concrete $l = 1$ check: $z_0 = 3 / 4 < 11 / 12 = Z_0$ while $z_1 = 1 / 2 > 5 / 12 = Z_1$. -/
theorem cantorvalSeries_one_initial_values :
    cantorvalSeries 1 0 = 3 / 4 ∧ cantorvalSeriesTail 1 0 = 11 / 12 ∧
      cantorvalSeries 1 1 = 1 / 2 ∧ cantorvalSeriesTail 1 1 = 5 / 12 := by
  have ht0 := cantorvalSeriesTail_mul_add 1 0 (r := 0) (by omega)
  have ht1 := cantorvalSeriesTail_block_end 1 0
  refine ⟨by rw [cantorvalSeries_apply]; norm_num, by rw [Nat.zero_mul, zero_add] at ht0; linarith,
    by rw [cantorvalSeries_apply]; norm_num, by rw [Nat.zero_mul, zero_add] at ht1; linarith⟩

/-- For every $l \ge 1$, `Papers.arxiv_2603_07575.cantorvalSet l` is an M-Cantorval. -/
theorem isMCantorval_cantorvalSet {l : ℕ} (hl : 1 ≤ l) :
    Real.IsMCantorval (cantorvalSet l) := by
  have hlt : (2 * l : ℝ) / (2 * l + 1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hsub : Icc ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1 ⊆
      Real.achievementSet (cantorvalSeries l) := by
    rw [← cantorvalSet_eq_achievementSet, ← cantorvalCoreInterval_def]
    exact cantorvalCoreInterval_subset_cantorvalSet l
  rw [cantorvalSet_eq_achievementSet]
  exact Real.isMCantorval_achievementSet_of_not_satisfiesKakeyaCondition_of_Icc_subset
    (cantorvalSeries_pos l) (antitone_cantorvalSeries l) (summable_cantorvalSeries l)
    (not_satisfiesKakeyaCondition_cantorvalSeries hl) hlt hsub

/-- For $l \ge 1$, $K_l$ is not a finite union of bounded closed intervals. -/
theorem not_isFiniteUnionClosedIntervals_cantorvalSet {l : ℕ} (hl : 1 ≤ l) :
    ¬ Real.IsFiniteUnionClosedIntervals (cantorvalSet l) := fun hfin ↦
  Real.not_isFiniteUnionClosedIntervals_and_isMCantorval (cantorvalSet l)
    ⟨hfin, isMCantorval_cantorvalSet hl⟩

/-- For $l \ge 1$, $K_l$ is not homeomorphic to the ternary Cantor set. -/
theorem not_homeomorph_cantorSet_cantorvalSet {l : ℕ} (hl : 1 ≤ l) :
    ¬ Nonempty (↥(cantorvalSet l) ≃ₜ cantorSet) := fun hC ↦
  Real.not_homeomorph_cantorSet_and_isMCantorval (cantorvalSet l)
    ⟨hC, isMCantorval_cantorvalSet hl⟩

end CantorvalTopology

/-! ### Section 2: Exact Lebesgue Measure of $K_l$, $\mathrm{int}(K_l)$, and $\mathrm{fr}(K_l)$ -/

section LebesgueMeasure

private lemma tsum_outerPiece_ratio_ennreal (l : ℕ) :
    (∑' p : OuterPieceIndex l, ENNReal.ofReal ((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1))) =
      ENNReal.ofReal ((2 * l : ℝ) / (2 * l + 1 : ℝ)) := by
  have hr1 : 1 / (2 * l + 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [tsum_prod' (f := fun p : ℕ × (Fin l ⊕ Fin l) ↦
    ENNReal.ofReal ((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)))]
  have hinner : ∀ n : ℕ,
      (∑' _ : Fin l ⊕ Fin l, ENNReal.ofReal ((1 / (2 * l + 2 : ℝ)) ^ (n + 1))) =
        ENNReal.ofReal (((2 * l : ℝ) / (2 * l + 2 : ℝ)) * (1 / (2 * l + 2 : ℝ)) ^ n) := fun n ↦ by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast (l + l), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      pow_succ']
    congr 1; push_cast; ring
  simp_rw [hinner]
  have hsum : HasSum (fun n : ℕ ↦ ((2 * l : ℝ) / (2 * l + 2 : ℝ)) * (1 / (2 * l + 2 : ℝ)) ^ n)
      ((2 * l : ℝ) / (2 * l + 1 : ℝ)) := by
    have hg := (hasSum_geometric_of_lt_one (by positivity) hr1).mul_left
      ((2 * l : ℝ) / (2 * l + 2 : ℝ))
    have hval : ((2 * l : ℝ) / (2 * l + 2 : ℝ)) * (1 - 1 / (2 * l + 2 : ℝ))⁻¹ =
        (2 * l : ℝ) / (2 * l + 1 : ℝ) := by
      have h1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (2 * l + 2 : ℝ) ≠ 0 := by positivity
      rw [show (1 : ℝ) - 1 / (2 * l + 2 : ℝ) = (2 * l + 1 : ℝ) / (2 * l + 2 : ℝ) by
        field_simp; ring, inv_div]
      field_simp
    rwa [hval] at hg
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable, hsum.tsum_eq]

private lemma volume_eq_one_of_core_and_outer_union (l : ℕ) {S C : Set ℝ}
    (hS_sub : S ⊆ cantorvalHull l) (hC_sub : C ⊆ cantorvalCoreInterval l)
    (hC_vol : volume C = ENNReal.ofReal (1 / (2 * l + 1 : ℝ)))
    (h_meas : ∀ p : OuterPieceIndex l, MeasurableSet (cantorvalOuterMap l p '' S))
    (h_decomp : S = C ∪ ⋃ p : OuterPieceIndex l, cantorvalOuterMap l p '' S) :
    volume S = 1 := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have hvol_eq : volume S = ENNReal.ofReal (1 / (2 * l + 1 : ℝ)) +
      ENNReal.ofReal ((2 * l : ℝ) / (2 * l + 1 : ℝ)) * volume S := by
    conv_lhs => rw [h_decomp]
    rw [measure_union (disjoint_iUnion_right.mpr fun p ↦
        (disjoint_image_ambientOpen_coreInterval l p).symm.mono hC_sub
          (image_mono (hS_sub.trans (cantorvalHull_subset_ambientOpen l))))
        (MeasurableSet.iUnion h_meas), hC_vol,
      measure_iUnion (fun _ _ hne ↦ (pairwise_disjoint_image_cantorvalHull l hne).mono
        (image_mono hS_sub) (image_mono hS_sub)) h_meas]
    simp_rw [volume_cantorvalOuterMap_image, ENNReal.tsum_mul_right, tsum_outerPiece_ratio_ennreal]
  have hS_fin : volume S ≠ ⊤ :=
    ((measure_mono hS_sub).trans_lt (by
      rw [cantorvalHull_def, Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hreal := congrArg ENNReal.toReal hvol_eq
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_fin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hv1 : (volume S).toReal = 1 := by
    have hmul := congrArg ((2 * l + 1 : ℝ) * ·) hreal
    have hsimp : (2 * l + 1 : ℝ) *
        (1 / (2 * l + 1 : ℝ) + (2 * l : ℝ) / (2 * l + 1 : ℝ) * (volume S).toReal) =
        1 + (2 * l : ℝ) * (volume S).toReal := by have hne := h2l1.ne'; field_simp
    linarith
  rw [← ENNReal.ofReal_toReal hS_fin, hv1, ENNReal.ofReal_one]

/-- The Lebesgue measure of `Papers.arxiv_2603_07575.cantorvalSet l` equals $1$. -/
theorem volume_cantorvalSet (l : ℕ) : volume (cantorvalSet l) = 1 := by
  refine volume_eq_one_of_core_and_outer_union l (cantorvalSet_subset_cantorvalHull l)
    Subset.rfl ?_ (fun p ↦ ?_) (cantorvalSet_eq_coreInterval_union l)
  · rw [cantorvalCoreInterval_def, Real.volume_Icc]
    congr 1; have h1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  · exact ((isCompact_cantorvalSet l).image
      (isContractingSimilarity_cantorvalOuterMap l p).continuous).isClosed.measurableSet

/-- For $l \ge 1$, the Lebesgue measure of `interior (cantorvalSet l)` equals $1$. -/
theorem volume_interior_cantorvalSet {l : ℕ} (hl : 1 ≤ l) :
    volume (interior (cantorvalSet l)) = 1 := by
  refine volume_eq_one_of_core_and_outer_union l
    (interior_subset.trans (cantorvalSet_subset_cantorvalHull l))
    (cantorvalCoreInterval_def l ▸ Ioo_subset_Icc_self) ?_ (fun p ↦ ?_)
    (interior_cantorvalSet_eq hl)
  · rw [Real.volume_Ioo]
    congr 1; have h1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  · rw [← coe_cantorvalOuterHomeomorph]
    exact ((cantorvalOuterHomeomorph l p).isOpenMap _ isOpen_interior).measurableSet

/-- For $l \ge 1$, the boundary `frontier (cantorvalSet l)` has Lebesgue measure $0$. -/
theorem volume_frontier_cantorvalSet {l : ℕ} (hl : 1 ≤ l) :
    volume (frontier (cantorvalSet l)) = 0 := by
  rw [(isClosed_cantorvalSet l).frontier_eq,
    measure_sdiff interior_subset isOpen_interior.nullMeasurableSet
      (by simp [volume_interior_cantorvalSet hl]),
    volume_cantorvalSet l, volume_interior_cantorvalSet hl, tsub_self]

/-- Geometric series sum for the total length of the $2l(2l + 1)^n$ open subintervals of
$\mathrm{int}(K_l) \setminus I_l$ across generation $n \in \mathbb{N}$. -/
theorem hasSum_cantorvalInteriorLayerLength (l : ℕ) :
    HasSum (fun n : ℕ ↦
      (1 / (2 * l + 1 : ℝ)) *
        ((2 * l : ℝ) * ((2 * l + 1 : ℝ) ^ n) / ((2 * l + 2 : ℝ) ^ (n + 1))))
      ((2 * l : ℝ) / (2 * l + 1 : ℝ)) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  rw [show (fun n : ℕ ↦ (1 / (2 * l + 1 : ℝ)) *
      ((2 * l : ℝ) * ((2 * l + 1 : ℝ) ^ n) / ((2 * l + 2 : ℝ) ^ (n + 1)))) =
      fun n : ℕ ↦ ((2 * l : ℝ) / ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))) *
        (((2 * l + 1 : ℝ) / (2 * l + 2 : ℝ)) ^ n) by
    ext n; rw [div_pow, pow_succ']; field_simp]
  have hg := (hasSum_geometric_of_lt_one (by positivity)
    ((div_lt_one h2l2).mpr (by linarith))).mul_left
      ((2 * l : ℝ) / ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)))
  have hval : ((2 * l : ℝ) / ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))) *
      (1 - (2 * l + 1 : ℝ) / (2 * l + 2 : ℝ))⁻¹ = (2 * l : ℝ) / (2 * l + 1 : ℝ) := by
    rw [show (1 : ℝ) - (2 * l + 1 : ℝ) / (2 * l + 2 : ℝ) = 1 / (2 * l + 2 : ℝ) by
      field_simp; ring, inv_div]
    field_simp
  rwa [hval] at hg

/-- Total interior length identity
$\frac{1}{2l + 1} + \sum_{n = 0}^{\infty} \frac{1}{2l + 1} \cdot
\frac{2l(2l + 1)^n}{(2l + 2)^{n + 1}} = 1$. -/
theorem add_tsum_cantorvalInteriorLayerLength (l : ℕ) :
    1 / (2 * l + 1 : ℝ) +
      (∑' n : ℕ, (1 / (2 * l + 1 : ℝ)) *
        ((2 * l : ℝ) * ((2 * l + 1 : ℝ) ^ n) / ((2 * l + 2 : ℝ) ^ (n + 1)))) = 1 := by
  rw [(hasSum_cantorvalInteriorLayerLength l).tsum_eq]
  have h1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
  field_simp; ring

end LebesgueMeasure

/-! ### Section 3: Countable Conformal IFS and Hausdorff Dimension of $\mathrm{fr}(K_l)$ -/

section BoundaryHausdorffDimension

private lemma mapsTo_cantorvalOuterMap_cantorvalHull (l : ℕ) (p : OuterPieceIndex l) :
    MapsTo (cantorvalOuterMap l p) (cantorvalHull l) (cantorvalHull l) := by
  rw [cantorvalOuterMap_def]
  suffices hword : ∀ w : Word (Fin (2 * l + 2)),
      MapsTo (wordMap (cantorvalIFS l) w) (cantorvalHull l) (cantorvalHull l) from
    hword (cantorvalOuterWord l p)
  intro w; induction w with
  | nil => exact mapsTo_id _
  | cons i u ih => exact (mapsTo_cantorvalIFS_cantorvalHull l i).comp ih

private lemma hasFDerivAt_cantorvalOuterMap (l : ℕ) (p : OuterPieceIndex l) (x : ℝ) :
    HasFDerivAt (cantorvalOuterMap l p)
      (((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)) • ContinuousLinearMap.id ℝ ℝ) x := by
  refine (((hasFDerivAt_id x).const_smul
    ((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1))).add_const
      (cantorvalOuterMap l p 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [cantorvalOuterMap_apply_eq_div_add l p y]; simp [div_eq_inv_mul]

private lemma norm_fderiv_cantorvalOuterMap (l : ℕ) (p : OuterPieceIndex l) (x : ℝ) :
    ‖fderiv ℝ (cantorvalOuterMap l p) x‖ = (1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1) := by
  rw [(hasFDerivAt_cantorvalOuterMap l p x).fderiv, norm_smul, ContinuousLinearMap.norm_id,
    mul_one, Real.norm_of_nonneg (by positivity)]

private lemma hasFDerivAt_wordMap_cantorvalOuterMap (l : ℕ) :
    ∀ (w : Word (OuterPieceIndex l)) (x : ℝ),
      HasFDerivAt (wordMap (cantorvalOuterMap l) w)
        ((wordProd (fun p : OuterPieceIndex l ↦ (1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)) w) •
          ContinuousLinearMap.id ℝ ℝ) x
  | [], x => by simpa using hasFDerivAt_id x
  | p :: u, x => by
    rw [wordMap_cons]
    have hcomp := (hasFDerivAt_cantorvalOuterMap l p
      (wordMap (cantorvalOuterMap l) u x)).comp x (hasFDerivAt_wordMap_cantorvalOuterMap l u x)
    refine (show (((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)) • ContinuousLinearMap.id ℝ ℝ).comp
        ((wordProd (fun q : OuterPieceIndex l ↦ (1 / (2 * l + 2 : ℝ)) ^ (q.1 + 1)) u) •
          ContinuousLinearMap.id ℝ ℝ) =
        (wordProd (fun q : OuterPieceIndex l ↦ (1 / (2 * l + 2 : ℝ)) ^ (q.1 + 1)) (p :: u)) •
          ContinuousLinearMap.id ℝ ℝ by
      ext; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, wordProd_cons]; ring) ▸ hcomp

/-- For $l \ge 1$, `Papers.arxiv_2603_07575.cantorvalOuterMap l` forms a `Dynamics.IsConformalIFS`
on `Papers.arxiv_2603_07575.cantorvalHull l` with ambient open set
`Papers.arxiv_2603_07575.cantorvalAmbientOpen l`. -/
theorem isConformalIFS_cantorvalOuter {l : ℕ} (hl : 1 ≤ l) :
    IsConformalIFS (cantorvalOuterMap l) (cantorvalHull l) (cantorvalAmbientOpen l) := by
  let b : ℝ := (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ)
  have hb_ge1 : 1 ≤ b := (one_le_div (by positivity)).mpr (by linarith)
  have hb_pos : 0 < b := zero_lt_one.trans_le hb_ge1
  refine
    { countable_index := inferInstance
      nonempty_index := ⟨(0, Sum.inl ⟨0, hl⟩)⟩
      isCompact_X := cantorvalHull_def l ▸ isCompact_Icc
      isConnected_X := cantorvalHull_def l ▸ isConnected_Icc hb_pos.le
      nonempty_interior_X := by rw [cantorvalHull_def, interior_Icc]; exact nonempty_Ioo.mpr hb_pos
      mapsTo_X := mapsTo_cantorvalOuterMap_cantorvalHull l
      osc_mapsTo := fun p _ hx ↦ interior_maximal
        ((image_mono interior_subset).trans
          (mapsTo_cantorvalOuterMap_cantorvalHull l p).image_subset)
        (by rw [← coe_cantorvalOuterHomeomorph]
            exact (cantorvalOuterHomeomorph l p).isOpenMap _ isOpen_interior)
        (mem_image_of_mem _ hx)
      osc_pairwise := fun _ _ hne ↦ (pairwise_disjoint_image_cantorvalHull l hne).mono
        (image_mono interior_subset) (image_mono interior_subset)
      cone_pos := ⟨1 / 2, by norm_num, fun x hx r hr ↦ ?_⟩
      isOpen_V := isOpen_cantorvalAmbientOpen l
      isBounded_V := isBounded_cantorvalAmbientOpen l
      isConnected_V := by
        rw [cantorvalAmbientOpen_def]
        exact isConnected_Ioo ((div_neg_of_neg_of_pos (by norm_num) (by positivity)).trans
          (by positivity))
      X_subset_V := cantorvalHull_subset_ambientOpen l
      mapsTo_V := mapsTo_cantorvalOuterMap_ambientOpen l
      isOpen_image_V := fun p ↦ by
        rw [← coe_cantorvalOuterHomeomorph]
        exact (cantorvalOuterHomeomorph l p).isOpenMap _ (isOpen_cantorvalAmbientOpen l)
      injOn_V := fun p ↦ by
        rw [← coe_cantorvalOuterHomeomorph]; exact (cantorvalOuterHomeomorph l p).injective.injOn
      contDiffOn_V := fun p ↦
        (contDiff_one_iff_fderiv.mpr
          ⟨fun x ↦ (hasFDerivAt_cantorvalOuterMap l p x).differentiableAt, by
            rw [show fderiv ℝ (cantorvalOuterMap l p) =
              fun _ ↦ ((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)) • ContinuousLinearMap.id ℝ ℝ from
                funext fun x ↦ (hasFDerivAt_cantorvalOuterMap l p x).fderiv]
            exact continuous_const⟩).contDiffOn
      holder_fderiv_V := ⟨1, zero_lt_one, fun p ↦ ⟨0, fun x _ y _ ↦ by
        dsimp only; rw [(hasFDerivAt_cantorvalOuterMap l p x).fderiv,
          (hasFDerivAt_cantorvalOuterMap l p y).fderiv]; simp⟩⟩
      conformalAt_V := fun p x _ ↦
        ⟨_, hasFDerivAt_cantorvalOuterMap l p x, (1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1),
          by positivity, LinearIsometry.id, rfl⟩
      contraction_lt_one := ⟨1 / 2, by norm_num, fun p x _ ↦ by
        rw [norm_fderiv_cantorvalOuterMap]
        have hB : (4 : ℝ) ≤ (2 * l + 2 : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * l + 2)
        have hle1 : 1 / (2 * l + 2 : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hB
        have hpow : (1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1) ≤ 1 / (2 * l + 2 : ℝ) := by
          simpa using pow_le_pow_of_le_one (by positivity) (hle1.trans (by norm_num))
            (Nat.succ_pos p.1)
        linarith⟩
      bdp := ⟨1, le_rfl, fun w x _ y _ ↦ by
        rw [(hasFDerivAt_wordMap_cantorvalOuterMap l w y).fderiv,
          (hasFDerivAt_wordMap_cantorvalOuterMap l w x).fderiv, one_mul]⟩ }
  rw [Module.finrank_self, pow_one, cantorvalHull_def, interior_Icc]
  rw [mem_cantorvalHull_iff] at hx
  change 0 ≤ x ∧ x ≤ b at hx
  change (1 / 2 : ℝ) * r ≤ (volume (ball x r ∩ Ioo 0 b)).toReal
  have hvol : ∀ u v : ℝ, Ioo u v ⊆ ball x r ∩ Ioo 0 b → v - u = r / 2 →
      (1 / 2 : ℝ) * r ≤ (volume (ball x r ∩ Ioo 0 b)).toReal := fun u v hs huv ↦ by
    have htr : (volume (Ioo u v)).toReal ≤ (volume (ball x r ∩ Ioo 0 b)).toReal :=
      ENNReal.toReal_mono
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
        (measure_mono hs)
    rw [Real.volume_Ioo, huv, ENNReal.toReal_ofReal (by linarith [hr.1])] at htr; linarith
  rcases le_or_gt x (b / 2) with hx_le | hx_gt
  · exact hvol x (x + r / 2) (fun y hy ↦ ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
      ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr.2, hx_le, hb_ge1]⟩⟩) (by ring)
  · exact hvol (x - r / 2) x (fun y hy ↦ ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
      ⟨by linarith [hy.1, hr.2, hx_gt, hb_ge1], by linarith [hx.2, hy.2]⟩⟩) (by ring)

private lemma outerRatio_rpow_dim (l n : ℕ) :
    ((1 / (2 * l + 2 : ℝ)) ^ (n + 1)) ^
        (Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ)) =
      (1 / (2 * l + 1 : ℝ)) ^ (n + 1) := by
  let A : ℝ := 2 * l + 1; let B : ℝ := 2 * l + 2; let s : ℝ := Real.log A / Real.log B
  have hA : 0 < A := by positivity
  have hB1 : 1 < B := by dsimp [B]; linarith
  have hB : 0 < B := zero_lt_one.trans hB1
  have hBs : (1 / B) ^ s = 1 / A := by
    rw [one_div, one_div, Real.inv_rpow hB.le, Real.rpow_def_of_pos hB,
      mul_div_cancel₀ _ (Real.log_pos hB1).ne', Real.exp_log hA]
  calc ((1 / B) ^ (n + 1)) ^ s
      = ((1 / B) ^ ((n + 1 : ℕ) : ℝ)) ^ s := by rw [Real.rpow_natCast]
    _ = (1 / B) ^ (s * ((n + 1 : ℕ) : ℝ)) := by rw [← Real.rpow_mul (by positivity), mul_comm]
    _ = ((1 / B) ^ s) ^ ((n + 1 : ℕ) : ℝ) := by rw [Real.rpow_mul (by positivity)]
    _ = (1 / A) ^ (n + 1) := by rw [Real.rpow_natCast, hBs]

private lemma hasSum_inv_two_mul_add_one_pow {l : ℕ} (hl : 1 ≤ l) :
    HasSum (fun n : ℕ ↦ (1 / (2 * l + 1 : ℝ)) ^ (n + 1)) (1 / (2 * l : ℝ)) := by
  have hl_real : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hr1 : 1 / (2 * l + 1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [show (fun n : ℕ ↦ (1 / (2 * l + 1 : ℝ)) ^ (n + 1)) =
    fun n : ℕ ↦ (1 / (2 * l + 1 : ℝ)) * ((1 / (2 * l + 1 : ℝ)) ^ n) from
      funext fun n ↦ pow_succ' _ n]
  have hg := (hasSum_geometric_of_lt_one (by positivity) hr1).mul_left (1 / (2 * l + 1 : ℝ))
  have hval : (1 / (2 * l + 1 : ℝ)) * (1 - 1 / (2 * l + 1 : ℝ))⁻¹ = 1 / (2 * l : ℝ) := by
    have h2l : (2 * l : ℝ) ≠ 0 := by linarith
    have h2l1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
    rw [show (1 : ℝ) - 1 / (2 * l + 1 : ℝ) = (2 * l : ℝ) / (2 * l + 1 : ℝ) by
      field_simp; ring, inv_div]
    field_simp
  rwa [hval] at hg

/-- Countable Moran similarity-dimension equation for $l \ge 1$ at
$s = \log(2l + 1) / \log(2l + 2)$. -/
theorem hasSum_outerSimilarityEquation {l : ℕ} (hl : 1 ≤ l) :
    HasSum (fun n : ℕ ↦ (2 * l : ℝ) * (((1 / (2 * l + 2 : ℝ)) ^ (n + 1)) ^
      (Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ)))) 1 := by
  simp_rw [outerRatio_rpow_dim]
  have h2l : (2 * l : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * l ≠ 0)
  have hmul := (hasSum_inv_two_mul_add_one_pow hl).mul_left (2 * l : ℝ)
  rwa [mul_one_div, div_self h2l] at hmul

private lemma tsum_outerPiece_rpow_eq_one {l : ℕ} (hl : 1 ≤ l) :
    (∑' p : OuterPieceIndex l, ((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)) ^
      (Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ))) = 1 := by
  let s : ℝ := Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ)
  let f : ℕ → ℝ := fun n ↦ (1 / (2 * l + 1 : ℝ)) ^ (n + 1)
  have hslice : ∀ u : Fin l ⊕ Fin l,
      HasSum (fun p : OuterPieceIndex l ↦ if p.2 = u then f p.1 else 0)
        (1 / (2 * l : ℝ)) := fun u ↦ by
    have hinj : Function.Injective (fun n : ℕ ↦ (n, u)) := fun _ _ h ↦ (Prod.mk.inj h).1
    refine (hinj.hasSum_iff ?_).mp
      (by simpa [Function.comp_def, f] using hasSum_inv_two_mul_add_one_pow hl)
    intro p hp; simp [show p.2 ≠ u from fun h ↦ hp ⟨p.1, Prod.ext rfl h.symm⟩]
  have htot := hasSum_sum (s := (Finset.univ : Finset (Fin l ⊕ Fin l))) fun u _ ↦ hslice u
  have h2l : (2 * l : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * l ≠ 0)
  have hsum_val : (∑ _ : Fin l ⊕ Fin l, (1 / (2 * l : ℝ))) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [← two_mul, mul_one_div, div_self h2l]
  have hfun_eq : (fun p : OuterPieceIndex l ↦ ∑ u : Fin l ⊕ Fin l, if p.2 = u then f p.1 else 0) =
      fun p : OuterPieceIndex l ↦ ((1 / (2 * l + 2 : ℝ)) ^ (p.1 + 1)) ^ s := by
    ext p; rw [Finset.sum_ite_eq Finset.univ p.2]
    simp only [Finset.mem_univ, ↓reduceIte]; exact (outerRatio_rpow_dim l p.1).symm
  rw [hfun_eq, hsum_val] at htot; exact htot.tsum_eq

/-- Hausdorff dimension of the limit set of
`Papers.arxiv_2603_07575.isConformalIFS_cantorvalOuter hl`. -/
theorem dimH_cantorvalOuter_limitSet {l : ℕ} (hl : 1 ≤ l) :
    dimH (isConformalIFS_cantorvalOuter hl).limitSet =
      ENNReal.ofReal (Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ)) :=
  (isConformalIFS_cantorvalOuter hl).dimH_limitSet_eq_of_similarity_tsum_eq_one
    (fun p x _ ↦ norm_fderiv_cantorvalOuterMap l p x)
    (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by linarith)).le)
    (tsum_outerPiece_rpow_eq_one hl)

/-- Countable forward orbit $\bigcup_w \phi_w(\{2l / (2l + 1), 1\})$ of the core interval
endpoints under finite words in `Papers.arxiv_2603_07575.cantorvalOuterMap l`. -/
noncomputable def cantorvalCoreEndpointOrbit (l : ℕ) : Set ℝ :=
  ⋃ w : Word (OuterPieceIndex l), wordMap (cantorvalOuterMap l) w '' {(2 * l : ℝ) / (2 * l + 1), 1}

lemma cantorvalCoreEndpointOrbit_def (l : ℕ) :
    cantorvalCoreEndpointOrbit l = ⋃ w : Word (OuterPieceIndex l),
      wordMap (cantorvalOuterMap l) w '' {(2 * l : ℝ) / (2 * l + 1 : ℝ), 1} := by rfl

/-- `Papers.arxiv_2603_07575.cantorvalCoreEndpointOrbit l` is countable. -/
theorem countable_cantorvalCoreEndpointOrbit (l : ℕ) : (cantorvalCoreEndpointOrbit l).Countable :=
  countable_iUnion fun _ ↦
    ((countable_singleton (1 : ℝ)).insert ((2 * l : ℝ) / (2 * l + 1 : ℝ))).image _

/-- `Papers.arxiv_2603_07575.cantorvalCoreEndpointOrbit l` has Hausdorff dimension $0$. -/
theorem dimH_cantorvalCoreEndpointOrbit (l : ℕ) : dimH (cantorvalCoreEndpointOrbit l) = 0 :=
  dimH_countable (countable_cantorvalCoreEndpointOrbit l)

private lemma wordMap_cantorvalOuterMap_frontier_subset {l : ℕ} (hl : 1 ≤ l)
    (w : Word (OuterPieceIndex l)) :
    wordMap (cantorvalOuterMap l) w '' frontier (cantorvalSet l) ⊆
      frontier (cantorvalSet l) := by
  induction w with
  | nil => simp
  | cons p u ih =>
    rw [wordMap_cons, image_comp]
    refine (image_mono ih).trans ?_
    conv_rhs => rw [frontier_cantorvalSet_eq hl]
    exact (subset_iUnion (fun q ↦ cantorvalOuterMap l q '' frontier (cantorvalSet l)) p).trans
      subset_union_right

/-- Concrete boundary check for $l \ge 1$:
$1 \in \mathrm{fr}(K_l) \setminus \bigcup_p \phi_p(\mathrm{fr}(K_l))$. -/
theorem mem_frontier_and_notMem_iUnion_outerMap {l : ℕ} (hl : 1 ≤ l) :
    (1 : ℝ) ∈ frontier (cantorvalSet l) ∧
      (1 : ℝ) ∉ ⋃ p : OuterPieceIndex l, cantorvalOuterMap l p '' frontier (cantorvalSet l) := by
  refine ⟨by rw [frontier_cantorvalSet_eq hl]; exact Or.inl (Or.inr rfl), fun hmem ↦ ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp hmem
  have hfr_sub : frontier (cantorvalSet l) ⊆ cantorvalAmbientOpen l := by
    rw [(isClosed_cantorvalSet l).frontier_eq]
    exact sdiff_subset.trans
      ((cantorvalSet_subset_cantorvalHull l).trans (cantorvalHull_subset_ambientOpen l))
  exact Set.disjoint_left.mp (disjoint_image_ambientOpen_coreInterval l p) (image_mono hfr_sub hp)
    (mem_cantorvalCoreInterval_iff.mpr ⟨(div_le_one (by positivity)).mpr (by linarith), le_rfl⟩)

private lemma limitSet_subset_frontier_cantorvalSet {l : ℕ} (hl : 1 ≤ l) :
    (isConformalIFS_cantorvalOuter hl).limitSet ⊆ frontier (cantorvalSet l) := by
  let hCIFS := isConformalIFS_cantorvalOuter hl
  rw [IsConformalIFS.limitSet_def]
  rintro _ ⟨ω, rfl⟩
  have h1_fr := (mem_frontier_and_notMem_iUnion_outerMap hl).1
  have h1_hull : (1 : ℝ) ∈ cantorvalHull l :=
    cantorvalCoreInterval_subset_cantorvalHull l
      (mem_cantorvalCoreInterval_iff.mpr ⟨(div_le_one (by positivity)).mpr (by linarith), le_rfl⟩)
  let y : ℕ → ℝ := fun n ↦ wordMap (cantorvalOuterMap l) (seqRestrict ω n) 1
  obtain ⟨C, _, ξ, hξ, hdiam⟩ := hCIFS.exists_diam_wordMap_le_pow
  have htend0 : Tendsto (fun n : ℕ ↦ C * ξ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
  have htend : Tendsto y atTop (𝓝 (hCIFS.codingMap ω)) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0 (fun _ ↦ dist_nonneg)
        fun n ↦ (dist_le_diam_of_mem (hCIFS.isCompact_wordMap_image_X _).isBounded
          (mem_image_of_mem _ h1_hull) (hCIFS.codingMap_mem_wordMap_image ω n)).trans
          (by simpa [length_seqRestrict] using hdiam (seqRestrict ω n))
  exact isClosed_frontier.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
    wordMap_cantorvalOuterMap_frontier_subset hl (seqRestrict ω n) (mem_image_of_mem _ h1_fr))

private lemma trajectory_eq_wordMap_seqRestrict {ι α : Type*} (S : ι → α → α)
    (ω : ℕ → ι) (z : ℕ → α) (hstep : ∀ k : ℕ, z k = S (ω k) (z (k + 1))) :
    ∀ n : ℕ, z 0 = wordMap S (seqRestrict ω n) (z n)
  | 0 => rfl
  | n + 1 => by
    rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton,
      ← hstep n, trajectory_eq_wordMap_seqRestrict S ω z hstep n]

/-- Exact decomposition of `frontier (cantorvalSet l)` ($l \ge 1$) into the limit set of
`Papers.arxiv_2603_07575.isConformalIFS_cantorvalOuter hl` and
`Papers.arxiv_2603_07575.cantorvalCoreEndpointOrbit l`. -/
theorem frontier_cantorvalSet_eq_limitSet_union {l : ℕ} (hl : 1 ≤ l) :
    frontier (cantorvalSet l) =
      (isConformalIFS_cantorvalOuter hl).limitSet ∪ cantorvalCoreEndpointOrbit l := by
  let hCIFS := isConformalIFS_cantorvalOuter hl
  refine Subset.antisymm ?_ (union_subset (limitSet_subset_frontier_cantorvalSet hl) ?_)
  · intro x hxF
    by_cases hxE : x ∈ cantorvalCoreEndpointOrbit l
    · exact Or.inr hxE
    · left
      let R := frontier (cantorvalSet l) \ cantorvalCoreEndpointOrbit l
      have hfr_sub_hull : frontier (cantorvalSet l) ⊆ cantorvalHull l := by
        rw [(isClosed_cantorvalSet l).frontier_eq]
        exact sdiff_subset.trans (cantorvalSet_subset_cantorvalHull l)
      have hex_step : ∀ u : ↥R, ∃ p : OuterPieceIndex l, ∃ v : ↥R,
          u.1 = cantorvalOuterMap l p v.1 := by
        rintro ⟨y, hyF, hyE⟩
        have hy_decomp := hyF
        rw [frontier_cantorvalSet_eq hl, mem_union] at hy_decomp
        rcases hy_decomp with hy_end | hy_out
        · exact False.elim (hyE (mem_iUnion.mpr ⟨[], y, hy_end, rfl⟩))
        · obtain ⟨p, z, hzF, hzy⟩ := mem_iUnion.mp hy_out
          have hzE : z ∉ cantorvalCoreEndpointOrbit l := by
            rintro ⟨_, ⟨w, rfl⟩, a, ha, rfl⟩
            exact hyE (mem_iUnion.mpr
              ⟨p :: w, a, ha, by rw [wordMap_cons, Function.comp_apply, hzy]⟩)
          exact ⟨p, ⟨z, hzF, hzE⟩, hzy.symm⟩
      choose stepP stepV hstep using hex_step
      let traj : ℕ → ↥R := fun k ↦ Nat.rec ⟨x, hxF, hxE⟩ (fun _ s ↦ stepV s) k
      let ω : ℕ → OuterPieceIndex l := fun k ↦ stepP (traj k)
      have htraj_eq : ∀ n : ℕ, x =
          wordMap (cantorvalOuterMap l) (seqRestrict ω n) (traj n).1 :=
        trajectory_eq_wordMap_seqRestrict (cantorvalOuterMap l) ω (fun k ↦ (traj k).1)
          fun k ↦ hstep (traj k)
      have hx_inter : x ∈ ⋂ n : ℕ,
          wordMap (cantorvalOuterMap l) (seqRestrict ω n) '' cantorvalHull l :=
        mem_iInter.mpr fun n ↦ by
          rw [htraj_eq n]; exact mem_image_of_mem _ (hfr_sub_hull (traj n).2.1)
      rw [hCIFS.iInter_wordMap_seqRestrict_eq_singleton ω, mem_singleton_iff] at hx_inter
      rw [IsConformalIFS.limitSet_def]; exact ⟨ω, hx_inter.symm⟩
  · refine iUnion_subset fun w ↦ (image_mono ?_).trans
      (wordMap_cantorvalOuterMap_frontier_subset hl w)
    rw [frontier_cantorvalSet_eq hl]; exact subset_union_left

/-- For $l \ge 1$, $\dim_{\mathrm{H}}(\mathrm{fr}(K_l)) = \log(2l + 1) / \log(2l + 2)$. -/
theorem dimH_frontier_cantorvalSet {l : ℕ} (hl : 1 ≤ l) :
    dimH (frontier (cantorvalSet l)) =
      ENNReal.ofReal (Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ)) := by
  rw [frontier_cantorvalSet_eq_limitSet_union hl, dimH_union, dimH_cantorvalOuter_limitSet hl,
    dimH_cantorvalCoreEndpointOrbit l, max_eq_left zero_le]

/-- For $l \ge 1$, `0 < dimH (frontier (cantorvalSet l))`. -/
theorem dimH_frontier_cantorvalSet_pos {l : ℕ} (hl : 1 ≤ l) :
    0 < dimH (frontier (cantorvalSet l)) := by
  have h1 : (1 : ℝ) < 2 * l + 1 := by exact_mod_cast (by omega : 1 < 2 * l + 1)
  rw [dimH_frontier_cantorvalSet hl, ENNReal.ofReal_pos]
  exact div_pos (Real.log_pos h1) (Real.log_pos (by linarith))

/-- For $l \ge 1$, `dimH (frontier (cantorvalSet l)) < 1`. -/
theorem dimH_frontier_cantorvalSet_lt_one {l : ℕ} (hl : 1 ≤ l) :
    dimH (frontier (cantorvalSet l)) < 1 := by
  rw [dimH_frontier_cantorvalSet hl, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    ((div_lt_one (Real.log_pos (by linarith))).mpr (Real.log_lt_log (by positivity) (by linarith)))

/-- Real-valued Hausdorff dimension `(dimH (frontier (cantorvalSet l))).toReal` for $l \ge 1$. -/
theorem toReal_dimH_frontier_cantorvalSet {l : ℕ} (hl : 1 ≤ l) :
    (dimH (frontier (cantorvalSet l))).toReal =
      Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ) := by
  rw [dimH_frontier_cantorvalSet hl,
    ENNReal.toReal_ofReal (div_nonneg (Real.log_nonneg (by linarith))
      (Real.log_pos (by linarith)).le)]

/-- For $l \ge 1$, `(dimH (frontier (cantorvalSet l))).toReal` is not an integer. -/
theorem toReal_dimH_frontier_cantorvalSet_ne_intCast {l : ℕ} (hl : 1 ≤ l) (m : ℤ) :
    (dimH (frontier (cantorvalSet l))).toReal ≠ (m : ℝ) := by
  have hpos : 0 < (dimH (frontier (cantorvalSet l))).toReal :=
    ENNReal.toReal_pos (dimH_frontier_cantorvalSet_pos hl).ne'
      (dimH_frontier_cantorvalSet_lt_one hl).ne_top
  have hlt1 : (dimH (frontier (cantorvalSet l))).toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top (dimH_frontier_cantorvalSet_lt_one hl)
  intro hEq; rw [hEq] at hpos hlt1
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hpos
  have hm1 : m < (1 : ℤ) := by exact_mod_cast hlt1
  omega

/-- For $l \ge 1$, `dimH (frontier (cantorvalSet l))` is not a natural number in `ℝ≥0∞`. -/
theorem dimH_frontier_cantorvalSet_ne_natCast {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    dimH (frontier (cantorvalSet l)) ≠ (m : ℝ≥0∞) := fun hEq ↦
  toReal_dimH_frontier_cantorvalSet_ne_intCast hl (m : ℤ) (by simp [hEq])

end BoundaryHausdorffDimension

/-! ### Section 4: Countable Pairwise-Disjoint Open-Interval Decomposition of $\mathrm{int}(K_l)$ -/

section InteriorOpenIntervals

private lemma strictMono_cantorvalOuterMap (l : ℕ) (p : OuterPieceIndex l) :
    StrictMono (cantorvalOuterMap l p) := fun x y hxy ↦ by
  rw [cantorvalOuterMap_apply_eq_div_add l p x, cantorvalOuterMap_apply_eq_div_add l p y]
  have hpos : (0 : ℝ) < (2 * l + 2 : ℝ) ^ (p.1 + 1) := by positivity
  linarith [div_lt_div_of_pos_right hxy hpos]

private lemma image_cantorvalOuterMap_Ioo (l : ℕ) (p : OuterPieceIndex l) (u v : ℝ) :
    cantorvalOuterMap l p '' Ioo u v =
      Ioo (cantorvalOuterMap l p u) (cantorvalOuterMap l p v) := by
  ext y
  have hpos : (0 : ℝ) < (2 * l + 2 : ℝ) ^ (p.1 + 1) := by positivity
  constructor
  · rintro ⟨x, ⟨hux, hxv⟩, rfl⟩
    exact ⟨strictMono_cantorvalOuterMap l p hux, strictMono_cantorvalOuterMap l p hxv⟩
  · rintro ⟨hu, hv⟩
    refine ⟨(y - cantorvalOuterMap l p 0) * ((2 * l + 2 : ℝ) ^ (p.1 + 1)), ⟨?_, ?_⟩, ?_⟩
    · rw [cantorvalOuterMap_apply_eq_div_add] at hu
      exact (div_lt_iff₀ hpos).mp (by linarith)
    · rw [cantorvalOuterMap_apply_eq_div_add] at hv
      exact (lt_div_iff₀ hpos).mp (by linarith)
    · rw [cantorvalOuterMap_apply_eq_div_add, mul_div_cancel_right₀ _ hpos.ne', sub_add_cancel]

private lemma strictMono_wordMap_cantorvalOuterMap (l : ℕ) :
    ∀ w : Word (OuterPieceIndex l), StrictMono (wordMap (cantorvalOuterMap l) w)
  | [] => strictMono_id
  | p :: w => by
    rw [wordMap_cons]
    exact (strictMono_cantorvalOuterMap l p).comp (strictMono_wordMap_cantorvalOuterMap l w)

private lemma image_wordMap_cantorvalOuterMap_Ioo (l : ℕ) (u v : ℝ) :
    ∀ w : Word (OuterPieceIndex l),
      wordMap (cantorvalOuterMap l) w '' Ioo u v =
        Ioo (wordMap (cantorvalOuterMap l) w u) (wordMap (cantorvalOuterMap l) w v)
  | [] => by simp
  | p :: w => by
    rw [wordMap_cons, image_comp, image_wordMap_cantorvalOuterMap_Ioo l u v w,
      image_cantorvalOuterMap_Ioo]
    rfl

private lemma mapsTo_wordMap_cantorvalOuterMap_cantorvalHull (l : ℕ) :
    ∀ w : Word (OuterPieceIndex l),
      MapsTo (wordMap (cantorvalOuterMap l) w) (cantorvalHull l) (cantorvalHull l)
  | [] => mapsTo_id _
  | p :: w => by
    rw [wordMap_cons]
    exact (mapsTo_cantorvalOuterMap_cantorvalHull l p).comp
      (mapsTo_wordMap_cantorvalOuterMap_cantorvalHull l w)

private lemma wordMap_cantorvalOuterMap_interior_subset {l : ℕ} (hl : 1 ≤ l)
    (w : Word (OuterPieceIndex l)) :
    wordMap (cantorvalOuterMap l) w '' interior (cantorvalSet l) ⊆
      interior (cantorvalSet l) := by
  induction w with
  | nil => simp
  | cons p u ih =>
    rw [wordMap_cons, image_comp]
    refine (image_mono ih).trans ?_
    conv_rhs => rw [interior_cantorvalSet_eq hl]
    exact (subset_iUnion (fun q ↦ cantorvalOuterMap l q '' interior (cantorvalSet l)) p).trans
      subset_union_right

private lemma interior_cantorvalSet_eq_iUnion_wordMap_Ioo {l : ℕ} (hl : 1 ≤ l) :
    interior (cantorvalSet l) =
      ⋃ w : Word (OuterPieceIndex l),
        wordMap (cantorvalOuterMap l) w '' Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1 := by
  let hCIFS := isConformalIFS_cantorvalOuter hl
  let U : Set ℝ := ⋃ w : Word (OuterPieceIndex l),
    wordMap (cantorvalOuterMap l) w '' Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1
  refine Subset.antisymm ?_ (iUnion_subset fun w ↦ (image_mono ?_).trans
    (wordMap_cantorvalOuterMap_interior_subset hl w))
  · intro x hxI
    by_contra hxU
    let R := interior (cantorvalSet l) \ U
    have hI_sub_hull : interior (cantorvalSet l) ⊆ cantorvalHull l :=
      interior_subset.trans (cantorvalSet_subset_cantorvalHull l)
    have hex_step : ∀ u : ↥R, ∃ p : OuterPieceIndex l, ∃ v : ↥R,
        u.1 = cantorvalOuterMap l p v.1 := by
      rintro ⟨y, hyI, hyU⟩
      have hy_decomp := hyI
      rw [interior_cantorvalSet_eq hl, mem_union] at hy_decomp
      rcases hy_decomp with hy_core | hy_out
      · exact False.elim (hyU (mem_iUnion.mpr ⟨[], y, hy_core, rfl⟩))
      · obtain ⟨p, z, hzI, hzy⟩ := mem_iUnion.mp hy_out
        have hzU : z ∉ U := by
          rintro ⟨_, ⟨w, rfl⟩, a, ha, rfl⟩
          exact hyU (mem_iUnion.mpr
            ⟨p :: w, a, ha, by rw [wordMap_cons, Function.comp_apply, hzy]⟩)
        exact ⟨p, ⟨z, hzI, hzU⟩, hzy.symm⟩
    choose stepP stepV hstep using hex_step
    let traj : ℕ → ↥R := fun k ↦ Nat.rec ⟨x, hxI, hxU⟩ (fun _ s ↦ stepV s) k
    let ω : ℕ → OuterPieceIndex l := fun k ↦ stepP (traj k)
    have htraj_eq : ∀ n : ℕ, x =
        wordMap (cantorvalOuterMap l) (seqRestrict ω n) (traj n).1 :=
      trajectory_eq_wordMap_seqRestrict (cantorvalOuterMap l) ω (fun k ↦ (traj k).1)
        fun k ↦ hstep (traj k)
    have hx_inter : x ∈ ⋂ n : ℕ,
        wordMap (cantorvalOuterMap l) (seqRestrict ω n) '' cantorvalHull l :=
      mem_iInter.mpr fun n ↦ by
        rw [htraj_eq n]; exact mem_image_of_mem _ (hI_sub_hull (traj n).2.1)
    rw [hCIFS.iInter_wordMap_seqRestrict_eq_singleton ω, mem_singleton_iff] at hx_inter
    have hx_lim : x ∈ hCIFS.limitSet := by
      rw [IsConformalIFS.limitSet_def]; exact ⟨ω, hx_inter.symm⟩
    have hx_fr : x ∈ frontier (cantorvalSet l) := limitSet_subset_frontier_cantorvalSet hl hx_lim
    rw [(isClosed_cantorvalSet l).frontier_eq] at hx_fr
    exact hx_fr.2 hxI
  · rw [interior_cantorvalSet_eq hl]; exact subset_union_left

private lemma pairwise_disjoint_wordMap_cantorvalOuterMap_Ioo (l : ℕ) :
    Pairwise fun w₁ w₂ : Word (OuterPieceIndex l) ↦
      Disjoint (wordMap (cantorvalOuterMap l) w₁ '' Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1)
        (wordMap (cantorvalOuterMap l) w₂ '' Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1) := by
  let I₀ : Set ℝ := Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1
  have hI₀_core : I₀ ⊆ cantorvalCoreInterval l := cantorvalCoreInterval_def l ▸ Ioo_subset_Icc_self
  have hI₀_hull : I₀ ⊆ cantorvalHull l :=
    hI₀_core.trans (cantorvalCoreInterval_subset_cantorvalHull l)
  have hword_hull : ∀ w : Word (OuterPieceIndex l),
      wordMap (cantorvalOuterMap l) w '' I₀ ⊆ cantorvalHull l := fun w ↦
    (image_mono hI₀_hull).trans (mapsTo_wordMap_cantorvalOuterMap_cantorvalHull l w).image_subset
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ hne
    rcases w₂ with _ | ⟨p, u⟩
    · exact False.elim (hne rfl)
    · rw [wordMap_nil, image_id, wordMap_cons, image_comp]
      exact (disjoint_image_ambientOpen_coreInterval l p).symm.mono hI₀_core
        (image_mono ((hword_hull u).trans (cantorvalHull_subset_ambientOpen l)))
  | cons p u₁ ih =>
    intro w₂ hne
    rcases w₂ with _ | ⟨q, u₂⟩
    · rw [wordMap_nil, image_id, wordMap_cons, image_comp]
      exact (disjoint_image_ambientOpen_coreInterval l p).mono
        (image_mono ((hword_hull u₁).trans (cantorvalHull_subset_ambientOpen l))) hI₀_core
    · rw [wordMap_cons, image_comp, wordMap_cons, image_comp]
      by_cases hpq : p = q
      · subst hpq
        have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg (p :: ·) h)
        have hdisj := ih hu
        refine Set.disjoint_left.mpr fun _ ⟨x, hx, hxy⟩ ⟨y, hy, hyz⟩ ↦ ?_
        have hxy' : x = y := (strictMono_cantorvalOuterMap l p).injective (hxy.trans hyz.symm)
        exact Set.disjoint_left.mp hdisj hx (hxy' ▸ hy)
      · exact (pairwise_disjoint_image_cantorvalHull l hpq).mono
          (image_mono (hword_hull u₁)) (image_mono (hword_hull u₂))

/-- For $l \ge 1$, `interior (cantorvalSet l)` is a countable pairwise-disjoint union of bounded
open intervals indexed by `Word (OuterPieceIndex l)` whose lengths sum to $1$. -/
theorem interior_cantorvalSet_eq_iUnion_openIntervals {l : ℕ} (hl : 1 ≤ l) :
    ∃ (a b : Word (OuterPieceIndex l) → ℝ),
      (∀ w, a w < b w) ∧
      interior (cantorvalSet l) = ⋃ w : Word (OuterPieceIndex l), Set.Ioo (a w) (b w) ∧
      (Pairwise fun w₁ w₂ ↦ Disjoint (Set.Ioo (a w₁) (b w₁)) (Set.Ioo (a w₂) (b w₂))) ∧
      HasSum (fun w : Word (OuterPieceIndex l) ↦ b w - a w) 1 := by
  let a : Word (OuterPieceIndex l) → ℝ :=
    fun w ↦ wordMap (cantorvalOuterMap l) w ((2 * l : ℝ) / (2 * l + 1 : ℝ))
  let b : Word (OuterPieceIndex l) → ℝ :=
    fun w ↦ wordMap (cantorvalOuterMap l) w 1
  have hlt0 : (2 * l : ℝ) / (2 * l + 1 : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have hlt : ∀ w, a w < b w := fun w ↦ strictMono_wordMap_cantorvalOuterMap l w hlt0
  have himg : ∀ w, wordMap (cantorvalOuterMap l) w '' Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1 =
      Ioo (a w) (b w) := fun w ↦ image_wordMap_cantorvalOuterMap_Ioo l _ _ w
  have heq : interior (cantorvalSet l) = ⋃ w : Word (OuterPieceIndex l), Ioo (a w) (b w) := by
    rw [interior_cantorvalSet_eq_iUnion_wordMap_Ioo hl]
    exact iUnion_congr himg
  have hdisj : Pairwise fun w₁ w₂ ↦ Disjoint (Ioo (a w₁) (b w₁)) (Ioo (a w₂) (b w₂)) :=
    fun w₁ w₂ hne ↦ by
      dsimp only
      rw [← himg w₁, ← himg w₂]
      exact pairwise_disjoint_wordMap_cantorvalOuterMap_Ioo l hne
  have hvol : (∑' w : Word (OuterPieceIndex l), ENNReal.ofReal (b w - a w)) = 1 := by
    have h1 := volume_interior_cantorvalSet hl
    rw [heq, measure_iUnion hdisj (fun _ ↦ measurableSet_Ioo)] at h1
    simpa only [Real.volume_Ioo] using h1
  have hne_top : (∑' w : Word (OuterPieceIndex l), ENNReal.ofReal (b w - a w)) ≠ ⊤ := by
    rw [hvol]; exact ENNReal.one_ne_top
  have hsumm : Summable fun w : Word (OuterPieceIndex l) ↦ b w - a w := by
    simpa only [ENNReal.toReal_ofReal (sub_pos.mpr (hlt _)).le] using
      ENNReal.summable_toReal hne_top
  have htsum : (∑' w : Word (OuterPieceIndex l), (b w - a w)) = 1 := by
    have hof : ENNReal.ofReal (∑' w : Word (OuterPieceIndex l), (b w - a w)) =
      ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun w ↦ (sub_pos.mpr (hlt w)).le) hsumm, hvol,
        ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun w ↦ (sub_pos.mpr (hlt w)).le) zero_le_one).mp hof
  exact ⟨a, b, hlt, heq, hdisj, htsum ▸ hsumm.hasSum⟩

end InteriorOpenIntervals

end Papers.arxiv_2603_07575
