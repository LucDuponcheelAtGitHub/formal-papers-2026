module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Bennouna, Amine Bennouna, Saurabh
   Amin, Asuman Ozdaglar, "Data Informativeness in Linear Optimization under Uncertainty",
   arXiv:2602.15365v1, https://arxiv.org/abs/2602.15365. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_15365.NoisyAndExtensions
public import Papers.arxiv_2602_15365.ReachableSolutions

/-!
# Source Statement Repair Counterexamples

Compiling counterexamples on canonical carriers (`EuclideanSpace ℝ (Fin d)`, `stdPolyhedron`,
`binaryCube`, `convexHull`, `optimalSet`, `IsSufficientDataset`, `IsSufficientTuple`, `queryMat`,
`minSingularValue`, `feasibleDirs`, `extremalDirs`, `PointedCone.IsExtremalRayGen`) documenting
four statement discrepancies in `OR_arxiv-4.tex`
(`arXiv:2602.15365v1`):

1. **MIP sufficiency (Section 3.3, Corollary 1, lines 673–675;
   Appendix B.6)**:
   `erratum_cor_mip_sufficiency` constructs a nonempty convex polytope `X`, a nonempty compact
   convex (non-relatively-open) triangle `C`, and `D = {!₂[1, 0]}` where `D` is sufficient for
   `(X ∩ binaryCube 2, C)` even though `vectorSpan ℝ (reachableSols (X ∩ binaryCube 2) C)` is
   not contained in `(vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D` (repaired in `ReachableSolutions.lean`
   as `isSufficientDataset_binary_iff` by requiring `IsRelativelyOpen C` and `Convex ℝ C`).
2. **Relatively open query selection (Section 4.2.2, Lemma 3,
   lines 985–987; Algorithm 5, lines 998–1020; Proposition 9, line 1022;
   Appendices C.11–C.12)**:
   `erratum_equivalent_data_set_open` exports `relOpen_lemma_unrepaired_counterexample` showing that
   the perturbation lemma requires linear independence of `D`, and
   `erratum_alg_relatively_open_zero_missingInfo` exhibits a task with `missingInfo A V = 0` where
   the empty-intersection branch of Algorithm 5 picks a singleton `{q}` of size `1` while `∅ ⊆ Q`
   is already sufficient of cardinality `0` (`relOpenMinimalCover_card_eq_zero` handles this via
   the `0 < missingInfo A V` guard).
3. **Noisy-measurement bound (Appendix D, Proposition 10,
   lines 1735–1744; Appendix E, lines 1780–1797)**:
   `erratum_prop_bound_noisy_case` constructs a convex polytope `X` with `Metric.diam X = 1`, a
   compact convex segment `C`, a linearly independent sufficient tuple `q` (`r = 1`), `c_true ∈ C`
   (`c_true ≠ 0`), noise `ε = !₂[-1]`, and an exact least-squares minimizer `cHat ∈ C` where the
   projection-invariance step at line 1784 fails and the realized normalized optimality gap is
   25 times larger than `2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖)` (and strictly
   positive, refuting both branches of the unrepaired piecewise inequality).
4. **Feasible directions at non-extreme points (Appendix F, Lemma 11, lines 1835–1837, second
sentence)**:
   `erratum_feasible_dirs_nonextreme` exhibits a bounded standard-form polyhedron `X` and a
   non-extreme point `x ∈ X` where `activeCoordSpan X ⊓ matKerSubmodule A` has dimension `1`,
   `feasibleDirs X x` contains opposite nonzero directions `!₂[1, -1]` and `!₂[-1, 1]`, the
   feasible cone is not salient and has zero extremal ray generators, and `extremalDirs X x = ∅`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Set
open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_15365

/-! ### Helpers for 2D Euclidean examples -/

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_fin2_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]
  ring

private lemma fin2_e0_apply_zero : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
private lemma fin2_e0_apply_one : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
private lemma fin2_e1_apply_zero : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
private lemma fin2_e1_apply_one : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp
private lemma fin2_diag_apply_zero : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
private lemma fin2_diag_apply_one : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp

/-! ### 1. Statement repair 1: `\label{cor:MIP-sufficiency}` -/

section ErratumMIPSufficiency

private lemma triangle_eq_convexHull :
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1} =
      convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), !₂[1, 0], !₂[1, 1]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1}
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {0, !₂[1, 0], !₂[1, 1]}
  have hTconv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
        (mul_le_mul_of_nonneg_left hy.2.1 hb)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2.2, hy.2.2]
  have hVT : V ⊆ T := by
    rintro x (rfl | rfl | rfl)
    · simp [T]
    · simp [T]
    · simp [T]
  refine Subset.antisymm (fun x hx ↦ ?_) (convexHull_min hVT hTconv)
  let w : Fin 3 → ℝ := ![1 - x 0, x 0 - x 1, x 1]
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, !₂[1, 0], !₂[1, 1]]
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
    fin_cases i <;> dsimp [w] <;> linarith [hx.1, hx.2.1, hx.2.2]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    simp [w, Fin.sum_univ_three]
  have hp_mem : ∀ i : Fin 3, p i ∈ V := fun i ↦ by
    fin_cases i <;> simp [p, V]
  have hx_eq : ∑ i : Fin 3, w i • p i = x := by
    ext j
    fin_cases j <;> simp [w, p, Fin.sum_univ_three]
  rw [← hx_eq]
  exact (convex_convexHull ℝ V).sum_mem (fun i _ ↦ hw_nn i) hw_sum
    fun i _ ↦ subset_convexHull ℝ V (hp_mem i)

private lemma triangle_not_isRelativelyOpen :
    ¬ IsRelativelyOpen {c : EuclideanSpace ℝ (Fin 2) | 0 ≤ c 1 ∧ c 1 ≤ c 0 ∧ c 0 ≤ 1} := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {c | 0 ≤ c 1 ∧ c 1 ≤ c 0 ∧ c 0 ≤ 1}
  intro hopen
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := by simp [C]
  have he0C : !₂[(1 : ℝ), 0] ∈ C := by simp [C]
  obtain ⟨ε, hε_pos, hball⟩ := isRelativelyOpen_iff_ball.mp hopen 0 h0C
  let t : ℝ := min (ε / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hε_pos) zero_lt_one
  let v : EuclideanSpace ℝ (Fin 2) := (-t) • !₂[1, 0]
  have he0_norm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
      rw [norm_fin2_sq, fin2_e0_apply_zero, fin2_e0_apply_one]
      norm_num
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
    rw [Metric.mem_ball, dist_zero_right, show v = (-t) • !₂[1, 0] from rfl, norm_smul,
      Real.norm_of_nonpos (neg_nonpos.mpr ht_pos.le), neg_neg, he0_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hv_aff : v ∈ (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [affineSpan_eq_vadd_vectorSpan h0C, Set.mem_vadd_set]
    refine ⟨v, (vectorSpan ℝ C).smul_mem (-t) ?_, by simp⟩
    simpa using vsub_mem_vectorSpan ℝ he0C h0C
  have hvC : v ∈ C := hball ⟨hv_ball, hv_aff⟩
  have hv0_nn : 0 ≤ v 0 := hvC.1.trans hvC.2.1
  have hv0_neg : v 0 < 0 := by
    change (-t) * (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 < 0
    rw [fin2_e0_apply_zero, mul_one]
    linarith
  linarith

/-- **Statement repair witness**:
The unrepaired corollary asserts `IsSufficientDataset (X ∩ binaryCube d) C D ↔
vectorSpan ℝ (reachableSols (X ∩ binaryCube d) C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D`
for arbitrary `C ⊆ ℝ^d` without requiring `IsRelativelyOpen C` and `Convex ℝ C`. In `ℝ²`, the
closed convex triangle `C = {c | 0 ≤ c 1 ≤ c 0 ≤ 1}` and convex polytope `X = {x | 0 ≤ x 1 ≤ x 0
≤ 1}` (so `X ∩ binaryCube 2 = {0, !₂[1, 0], !₂[1, 1]}`) make `D = {!₂[1, 0]}` sufficient even
though `!₂[1, 1] ∈ vectorSpan ℝ (reachableSols (X ∩ binaryCube 2) C)` lies outside
`(vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D = ℝ ∙ !₂[1, 0]`. -/
theorem erratum_cor_mip_sufficiency :
    ∃ (X C D : Set (EuclideanSpace ℝ (Fin 2))),
      Convex.IsPolytope X ∧ (X ∩ binaryCube 2).Nonempty ∧
        IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧ ¬ IsRelativelyOpen C ∧
        IsSufficientDataset (X ∩ binaryCube 2) C D ∧
        ¬ vectorSpan ℝ (reachableSols (X ∩ binaryCube 2) C) ≤
            (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0}
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {c | 0 ≤ c 1 ∧ c 1 ≤ c 0 ∧ c 0 ≤ 1}
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[1, 0]}
  have hXC : X = C := by
    ext x
    simp only [X, C, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h2, h3, h4⟩ ↦ ⟨h3, h4, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans h2, h3, h1, h2⟩⟩
  have hC_poly : Convex.IsPolytope C := by
    classical
    refine ⟨{0, !₂[1, 0], !₂[1, 1]}, ?_⟩
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, ← triangle_eq_convexHull]
  have hX_poly : Convex.IsPolytope X := hXC ▸ hC_poly
  have hS_eq : X ∩ binaryCube 2 =
      ({(0 : EuclideanSpace ℝ (Fin 2)), !₂[1, 0], !₂[1, 1]} : Set _) := by
    ext x
    simp only [Set.mem_inter_iff, mem_binaryCube_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, X, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, _, hx1_nn, hx_le⟩, hbin⟩
      rcases hbin 0 with hx0 | hx0 <;> rcases hbin 1 with hx1 | hx1
      · exact Or.inl (by ext i; fin_cases i <;> simp [hx0, hx1])
      · exfalso; linarith
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hx0, hx1]))
      · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp [hx0, hx1]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨by norm_num, fun i ↦ by fin_cases i <;> simp⟩
      · exact ⟨by norm_num [fin2_e0_apply_zero, fin2_e0_apply_one],
          fun i ↦ by fin_cases i <;> simp⟩
      · exact ⟨by norm_num [fin2_diag_apply_zero, fin2_diag_apply_one],
          fun i ↦ by fin_cases i <;> simp⟩
  have hopt_zero {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ C) (hc0 : c 0 = 0) :
      optimalSet (X ∩ binaryCube 2) c = X ∩ binaryCube 2 := by
    have hc1 : c 1 = 0 := by linarith [hc.1, hc.2.1]
    have hc_eq : c = 0 := by ext i; fin_cases i <;> simp [hc0, hc1]
    ext y
    simp [hc_eq]
  have hopt_pos {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ C) (hc0 : c 0 ≠ 0) :
      optimalSet (X ∩ binaryCube 2) c = {0} := by
    have hc0_pos : 0 < c 0 := lt_of_le_of_ne (hc.1.trans hc.2.1) hc0.symm
    ext y
    simp only [mem_optimalSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyS, hymin⟩
      rw [hS_eq] at hyS
      have hle := hymin 0 (by rw [hS_eq]; simp)
      rw [inner_zero_right] at hle
      rcases hyS with rfl | rfl | rfl
      · rfl
      · exfalso
        rw [inner_fin2, fin2_e0_apply_zero, fin2_e0_apply_one] at hle
        linarith
      · exfalso
        rw [inner_fin2, fin2_diag_apply_zero, fin2_diag_apply_one] at hle
        linarith [hc.1]
    · rintro rfl
      refine ⟨by rw [hS_eq]; simp, fun z hz ↦ ?_⟩
      rw [hS_eq] at hz
      rw [inner_zero_right]
      rcases hz with rfl | rfl | rfl
      · simp
      · rw [inner_fin2, fin2_e0_apply_zero, fin2_e0_apply_one]
        linarith
      · rw [inner_fin2, fin2_diag_apply_zero, fin2_diag_apply_one]
        linarith [hc.1]
  have hSuff : IsSufficientDataset (X ∩ binaryCube 2) C D := by
    rw [isSufficientDataset_iff_proj]
    intro c hc c' hc' hproj
    have hinner := (starProjection_span_eq_iff D c c').mp hproj !₂[1, 0] rfl
    rw [inner_fin2, inner_fin2, fin2_e0_apply_zero, fin2_e0_apply_one] at hinner
    have hc_eq : c 0 = c' 0 := by linarith
    by_cases h0 : c 0 = 0
    · rw [hopt_zero hc h0, hopt_zero hc' (hc_eq ▸ h0)]
    · rw [hopt_pos hc h0, hopt_pos hc' (hc_eq ▸ h0)]
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := by simp [C]
  have hdiag_reach : !₂[(1 : ℝ), 1] ∈ reachableSols (X ∩ binaryCube 2) C := by
    rw [mem_reachableSols_iff]
    refine ⟨0, h0C, ?_⟩
    rw [hopt_zero h0C (by simp), hS_eq]
    simp
  have h0_reach : (0 : EuclideanSpace ℝ (Fin 2)) ∈ reachableSols (X ∩ binaryCube 2) C := by
    rw [mem_reachableSols_iff]
    refine ⟨0, h0C, ?_⟩
    rw [hopt_zero h0C (by simp), hS_eq]
    simp
  have hdiag_span : !₂[(1 : ℝ), 1] ∈ vectorSpan ℝ (reachableSols (X ∩ binaryCube 2) C) := by
    simpa using vsub_mem_vectorSpan ℝ hdiag_reach h0_reach
  have hV_orth_bot : (vectorSpan ℝ C)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have he0C : !₂[(1 : ℝ), 0] ∈ C := by simp [C]
    have he11C : !₂[(1 : ℝ), 1] ∈ C := by simp [C]
    have he0_V : !₂[(1 : ℝ), 0] ∈ vectorSpan ℝ C := by
      simpa using vsub_mem_vectorSpan ℝ he0C h0C
    have he1_V : !₂[(0 : ℝ), 1] ∈ vectorSpan ℝ C := by
      have hsub : !₂[(1 : ℝ), 1] -ᵥ !₂[(1 : ℝ), 0] = !₂[(0 : ℝ), 1] := by
        ext i; fin_cases i <;> simp
      exact hsub ▸ vsub_mem_vectorSpan ℝ he11C he0C
    have hu0 : u 0 = 0 := by
      have h := (Submodule.mem_orthogonal (vectorSpan ℝ C) u).mp hu !₂[1, 0] he0_V
      rw [real_inner_comm, inner_fin2, fin2_e0_apply_zero, fin2_e0_apply_one] at h
      linarith
    have hu1 : u 1 = 0 := by
      have h := (Submodule.mem_orthogonal (vectorSpan ℝ C) u).mp hu !₂[0, 1] he1_V
      rw [real_inner_comm, inner_fin2, fin2_e1_apply_zero, fin2_e1_apply_one] at h
      linarith
    ext i
    fin_cases i <;> simp [hu0, hu1]
  have hnot_le : ¬ vectorSpan ℝ (reachableSols (X ∩ binaryCube 2) C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ D := by
    intro hle
    have hmem := hle hdiag_span
    rw [hV_orth_bot, bot_sup_eq] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (show !₂[(1 : ℝ), 1] ∈ ℝ ∙ !₂[1, 0] from hmem)
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ht
    simp at h1
  refine ⟨X, C, D, hX_poly, ⟨0, by rw [hS_eq]; simp⟩, hC_poly.isCompact, hC_poly.convex,
    ⟨0, h0C⟩, triangle_not_isRelativelyOpen, hSuff, hnot_le⟩

end ErratumMIPSufficiency

/-! ### 2. Statement repair 2: `\label{equivalent data set open}`
and `\label{alg:relatively open}` -/

section ErratumRelativelyOpenQuerySelection

/-- **Statement repair witness**:
The unrepaired perturbation lemma omits linear independence of `D`. On the affine line
`Q = {x | x 0 = 1}` in `ℝ²`, `D = {!₂[1, 0], !₂[2, 0]}` is linearly dependent, intersects `Q`,
and lies in `Submodule.span ℝ Q`, yet no two-element subset `D' ⊆ Q` has the same span as `D`
(repaired in `QuerySelection.lean` as `exists_relOpen_finset_span_eq_of_finset`). -/
theorem erratum_equivalent_data_set_open :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (D : Finset (EuclideanSpace ℝ (Fin 2))),
      IsRelativelyOpen Q ∧ ((D : Set (EuclideanSpace ℝ (Fin 2))) ∩ Q).Nonempty ∧
      (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (Submodule.span ℝ Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ LinearIndepOn ℝ id (D : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ∃ D' : Finset (EuclideanSpace ℝ (Fin 2)),
        (D' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Q ∧ D'.card = D.card ∧
          Submodule.span ℝ (D' : Set (EuclideanSpace ℝ (Fin 2))) =
            Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨Q, D, hQ, ⟨q₀, hq₀D, hq₀Q⟩, hDQ, hno⟩ := relOpen_lemma_unrepaired_counterexample
  refine ⟨Q, D, hQ, ⟨q₀, hq₀D, hq₀Q⟩, hDQ, fun hli ↦ ?_, hno⟩
  exact hno (exists_relOpen_finset_span_eq_of_finset hQ hq₀Q hq₀D hDQ hli)

/-- **Statement repair witness**:
When `missingInfo A V = 0`, the intersection `(Q ∩ ((A ⊔ Vᗮ : Submodule ℝ E) : Set E)) \ (Vᗮ : Set
E)` is empty, so the unrepaired else-branch unconditionally inserts an element `q ∈ Q` to
produce a dataset of size `1` (shown on `X = {0}`, `C = Set.univ`, `Q = {!₂[1, 0]}`), even
though `∅ ⊆ Q` is already sufficient of minimal cardinality `missingInfo A V = 0` (handled in
`QuerySelection.lean` via the explicit `0 < missingInfo A V` guard in `relOpenMinimalCover`). -/
theorem erratum_alg_relatively_open_zero_missingInfo :
    ∃ (X C Q : Set (EuclideanSpace ℝ (Fin 2))),
      Convex.IsPolytope X ∧ X.Nonempty ∧ IsOpen C ∧ IsRelativelyOpen C ∧ Convex ℝ C ∧
        IsRelativelyOpen Q ∧ Q.Nonempty ∧
        vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ Q ∧
        missingInfo (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C) = 0 ∧
        ((Q ∩ (((vectorSpan ℝ (reachableSols X C) ⊔
          (vectorSpan ℝ C)ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))))) \
          ((vectorSpan ℝ C)ᗮ : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ ∧
        IsSufficientDataset X C ((∅ : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) ∧
        (∅ : Finset (EuclideanSpace ℝ (Fin 2))).card = 0 ∧
        ∀ (D₀ : Finset (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)),
          D₀.card = missingInfo (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C) →
          q ∈ Q →
          (insert q D₀).card = 1 ∧
          ∀ D' : Finset (EuclideanSpace ℝ (Fin 2)),
            (D' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Q →
            D'.card = (insert q D₀).card →
            (∅ : Finset (EuclideanSpace ℝ (Fin 2))).card < D'.card := by
  classical
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {0}
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[1, 0]}
  let A : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := vectorSpan ℝ (reachableSols X C)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := vectorSpan ℝ C
  have hX_poly : Convex.IsPolytope X := ⟨{0}, by simp [X]⟩
  have hC_open : IsOpen C := isOpen_univ
  have hC_rel : IsRelativelyOpen C := isRelativelyOpen_of_isOpen hC_open
  have hA_bot : A = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine (vectorSpan_mono ℝ (reachableSols_subset X C)).trans_eq ?_
    simp [X, vectorSpan_def]
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]
    intro v _
    simpa [V] using vsub_mem_vectorSpan ℝ (Set.mem_univ v)
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
  have hV_orth : Vᗮ = ⊥ := by rw [hV_top, Submodule.top_orthogonal_eq_bot]
  have hmiss0 : missingInfo A V = 0 :=
    (missingInfo_eq_zero_iff A V).mpr (by rw [hA_bot]; exact bot_le)
  have hcov : A ≤ Vᗮ ⊔ Submodule.span ℝ Q := by rw [hA_bot]; exact bot_le
  have hemp : ((Q ∩ ((A ⊔ Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set _)) \
      (Vᗮ : Set _)) = ∅ := by
    rw [hA_bot, hV_orth, bot_sup_eq]
    ext x
    simp
  have hSuff0 : IsSufficientDataset X C ((∅ : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    rw [isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex hX_poly hC_rel
      convex_univ]
    exact (missingInfo_eq_zero_iff A V).mp hmiss0 |>.trans le_sup_left
  refine ⟨X, C, Q, hX_poly, ⟨0, rfl⟩, hC_open, hC_rel, convex_univ,
    isRelativelyOpen_singleton !₂[1, 0], ⟨!₂[1, 0], rfl⟩, hcov, hmiss0, hemp, hSuff0, rfl,
    fun D₀ q hcard hqQ ↦ ?_⟩
  have hD₀_empty : D₀ = ∅ := Finset.card_eq_zero.mp (hcard.trans hmiss0)
  subst hD₀_empty
  refine ⟨rfl, fun D' _ hD'card ↦ ?_⟩
  simp [hD'card]

end ErratumRelativelyOpenQuerySelection

/-! ### 3. Statement repair 3: `\label{prop:bound on noisy case}` -/

section ErratumNoisyBound

private lemma noisySeg_mem_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), !₂[0, 1]} :
      Set (EuclideanSpace ℝ (Fin 2))) →
      x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 = 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}
  have hSconv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy.1, hz.1, mul_zero, add_zero]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hy.2.1) (mul_nonneg hb hz.2.1)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hy.2.2, hz.2.2]
  have hsub : ({(0 : EuclideanSpace ℝ (Fin 2)), !₂[0, 1]} : Set _) ⊆ S := by
    rintro y (rfl | rfl)
    · simp [S]
    · simp [S]
  exact fun hx ↦ convexHull_min hsub hSconv hx

private lemma minSingularValue_e0_row :
    minSingularValue (queryMat (![!₂[(1 : ℝ), 0]] : Fin 1 → EuclideanSpace ℝ (Fin 2))) = 1 := by
  let q : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0]]
  let D : Matrix.CompactSVD 1 2 (min 1 2) :=
    { U := Matrix.of fun (_ : Fin 1) (_ : Fin (min 1 2)) ↦ (1 : ℝ)
      s := fun _ ↦ 1
      V := Matrix.of fun (j : Fin 2) (_ : Fin (min 1 2)) ↦ if j = 0 then (1 : ℝ) else 0 }
  have hD : D.IsOrderedThinSVD (queryMat q) := by
    refine ⟨⟨?_, ?_, fun _ ↦ zero_le_one, ?_⟩, fun _ _ _ ↦ le_rfl⟩
    · rw [Matrix.isOrthonormalCols_iff]
      ext i j
      fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp [D]
    · rw [Matrix.isOrthonormalCols_iff]
      ext i j
      fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [D]
    · ext i j
      fin_cases i; fin_cases j <;> simp [D, q, queryMat_apply]
  exact minSingularValue_eq_of_isOrderedThinSVD (by decide : 0 < min 1 2) hD

/-- **Statement repair witness**:
The unrepaired noisy-measurement bound omits `LinearIndependent ℝ q`, the `r`-vs-`d` noise
dimension (`ε : Fin r → ℝ`), `c_true ≠ 0`, `0 < Metric.diam X`, compactness of `C`, and the
projection-invariance condition needed in the proof (`P_{(span D)ᗮ}(c_true - cHat) ∈ vectorSpan ℝ
C`). Even on a compact convex segment `C`, a convex polytope `X` with `Metric.diam X = 1 > 0`, a
linearly independent sufficient query `q = ![!₂[1, 0]]`, `c_true ≠ 0`, and `ε = !₂[-1]`, the
orthogonality step fails (`P_{(span q)ᗮ}(c_true - cHat) ∉ vectorSpan ℝ C`) and the realized
normalized optimality gap is `50 / ‖c_true‖ > 2 / ‖c_true‖` (25 times larger than the claimed
upper bound, and strictly positive for every `κ > 0`). -/
theorem erratum_prop_bound_noisy_case :
    ∃ (X C : Set (EuclideanSpace ℝ (Fin 2)))
      (q : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (c_true cHat xHat x_true : EuclideanSpace ℝ (Fin 2))
      (ε : EuclideanSpace ℝ (Fin 1)),
      Convex.IsPolytope X ∧ X.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧
        LinearIndependent ℝ q ∧ IsSufficientTuple X C q ∧
        c_true ∈ C ∧ cHat ∈ C ∧ c_true ≠ 0 ∧ 0 < Metric.diam X ∧
        IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
          (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat ∧
        xHat ∈ optimalSet X cHat ∧ x_true ∈ optimalSet X c_true ∧
        ((c_true - cHat) - (Submodule.span ℝ (Set.range q)).starProjection (c_true - cHat)) ∉
          vectorSpan ℝ C ∧
        2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) <
          (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ∧
        ∀ κ : ℝ, ¬ ((⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
          if ‖ε‖ < κ then 0 else 2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖)) := by
  classical
  let X : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {(0 : EuclideanSpace ℝ (Fin 2)), !₂[0, 1]}
  let dirC : EuclideanSpace ℝ (Fin 2) := !₂[1, 100]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {c | ∃ t ∈ Set.Icc (-1 : ℝ) 1, c = t • dirC}
  let q : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0]]
  let c_true : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 50]
  let ε : EuclideanSpace ℝ (Fin 1) := !₂[-1]
  let cHat : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, -50]
  let xHat : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let x_true : EuclideanSpace ℝ (Fin 2) := 0
  have hX_poly : Convex.IsPolytope X := ⟨{0, !₂[0, 1]}, by simp [X]⟩
  have h0X : x_true ∈ X := subset_convexHull ℝ _ (by simp [x_true])
  have h1X : xHat ∈ X := subset_convexHull ℝ _ (by simp [xHat])
  have hC_eq : C = (fun t : ℝ ↦ t • dirC) '' Set.Icc (-1 : ℝ) 1 := by
    ext c
    simp only [C, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
  have hC_cpt : IsCompact C := by
    rw [hC_eq]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  have hC_conv : Convex ℝ C := by
    rw [hC_eq]
    let L : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.smulRight LinearMap.id dirC
    simpa [L] using (convex_Icc (-1 : ℝ) 1).linear_image L
  have hc_true_eq : c_true = (1 / 2 : ℝ) • dirC := by
    ext i; fin_cases i <;> simp [c_true, dirC]; norm_num
  have hcHat_eq : cHat = (-1 / 2 : ℝ) • dirC := by
    ext i; fin_cases i <;> simp [cHat, dirC]; norm_num
  have hc_true_C : c_true ∈ C := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hc_true_eq⟩
  have hcHat_C : cHat ∈ C := ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, hcHat_eq⟩
  have hc_true_ne : c_true ≠ 0 := by
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [c_true] at h
  have hq_li : LinearIndependent ℝ q := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum i
    rw [Fin.sum_univ_one] at hsum
    have h0 : α 0 = 0 := by
      have hsum0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
      simpa [q] using hsum0
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact h0
  have hSuff : IsSufficientTuple X C q := by
    rw [isSufficientTuple_iff_proj]
    intro c hc c' hc' hproj
    have hinner := (starProjection_span_eq_iff (Set.range q) c c').mp hproj (q 0)
      (Set.mem_range_self 0)
    rw [show q 0 = !₂[1, 0] from rfl, inner_fin2, inner_fin2, fin2_e0_apply_zero,
      fin2_e0_apply_one] at hinner
    obtain ⟨t, _, rfl⟩ := hc
    obtain ⟨t', _, rfl⟩ := hc'
    have htt' : t = t' := by
      simpa [dirC] using hinner
    rw [htt']
  have hmin : IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
      (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat := by
    intro c _
    have hzero : WithLp.toLp 2 ((queryMat q) *ᵥ cHat.ofLp) -
        (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε) = 0 := by
      have hq0 : q 0 = !₂[(1 : ℝ), 0] := rfl
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply,
        WithLp.ofLp_zero, Pi.zero_apply]
      rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, queryMat_mulVec_apply, queryMat_mulVec_apply,
        hq0, inner_fin2, inner_fin2, fin2_e0_apply_zero, fin2_e0_apply_one]
      have hcHat0 : cHat 0 = -1 / 2 := by simp [cHat]
      have hcTrue0 : c_true 0 = 1 / 2 := by simp [c_true]
      have hε0 : ε 0 = -1 := by simp [ε]
      rw [hcHat0, hcTrue0, hε0]
      ring
    change ‖WithLp.toLp 2 ((queryMat q) *ᵥ cHat.ofLp) -
      (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖ ≤ _
    rw [hzero, norm_zero]
    exact norm_nonneg _
  have hx_true_opt : x_true ∈ optimalSet X c_true := by
    refine ⟨h0X, fun y hy ↦ ?_⟩
    have hy_mem := noisySeg_mem_iff y hy
    rw [inner_zero_right, inner_fin2]
    have hc0 : c_true 0 = 1 / 2 := by simp [c_true]
    have hc1 : c_true 1 = 50 := by simp [c_true]
    rw [hc0, hc1, hy_mem.1]
    nlinarith [hy_mem.2.1]
  have hxHat_opt : xHat ∈ optimalSet X cHat := by
    refine ⟨h1X, fun y hy ↦ ?_⟩
    have hy_mem := noisySeg_mem_iff y hy
    rw [inner_fin2, inner_fin2]
    have hc0 : cHat 0 = -1 / 2 := by simp [cHat]
    have hc1 : cHat 1 = -50 := by simp [cHat]
    rw [hc0, hc1, fin2_e1_apply_zero, fin2_e1_apply_one, hy_mem.1]
    nlinarith [hy_mem.2.2]
  have hdiam_eq : Metric.diam X = 1 := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le zero_le_one fun y hy z hz ↦ ?_
      have hy_mem := noisySeg_mem_iff y hy
      have hz_mem := noisySeg_mem_iff z hz
      rw [dist_eq_norm]
      have hsq : ‖y - z‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_fin2_sq]
        simp only [PiLp.sub_apply, hy_mem.1, hz_mem.1, sub_self]
        nlinarith [hy_mem.2.1, hy_mem.2.2, hz_mem.2.1, hz_mem.2.2]
      nlinarith [norm_nonneg (y - z)]
    · have hdist : dist x_true xHat = 1 := by
        rw [dist_eq_norm]
        have hsq : ‖x_true - xHat‖ ^ 2 = 1 ^ 2 := by
          rw [norm_fin2_sq]
          simp [x_true, xHat]
        nlinarith [norm_nonneg (x_true - xHat)]
      exact hdist ▸ Metric.dist_le_diam_of_mem hX_poly.isCompact.isBounded h0X h1X
  have hε_norm : ‖ε‖ = 1 := by
    have hsq : ‖ε‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
      simp [ε]
    nlinarith [norm_nonneg ε]
  have hmsv : minSingularValue (queryMat q) = 1 := minSingularValue_e0_row
  have hproj_diff :
      (Submodule.span ℝ (Set.range q)).starProjection (c_true - cHat) = !₂[1, 0] := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · exact Submodule.subset_span ⟨0, rfl⟩
    · rw [Submodule.mem_orthogonal']
      intro w hw
      refine Submodule.span_induction (p := fun w _ ↦ ⟪(c_true - cHat) - !₂[1, 0], w⟫_ℝ = 0)
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
        (fun a u _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hw
      rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rw [show q 0 = !₂[1, 0] from rfl, inner_fin2, fin2_e0_apply_zero, fin2_e0_apply_one]
      simp [c_true, cHat]
      norm_num
  have hnotin_V : ((c_true - cHat) -
      (Submodule.span ℝ (Set.range q)).starProjection (c_true - cHat)) ∉ vectorSpan ℝ C := by
    rw [hproj_diff]
    intro hmem
    have hle : vectorSpan ℝ C ≤ ℝ ∙ dirC := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨ta, _, rfl⟩ := ha
      obtain ⟨tb, _, rfl⟩ := hb
      exact Submodule.mem_span_singleton.mpr ⟨ta - tb, by rw [sub_smul]; rfl⟩
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hle hmem)
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hs
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hs
    simp [c_true, cHat, dirC] at h0 h1
    linarith
  have hgap_eq : (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) =
      50 / ‖c_true‖ := by
    rw [hdiam_eq, mul_one, inner_zero_right, inner_fin2, fin2_e1_apply_zero, fin2_e1_apply_one]
    simp [c_true]
  have hbound_eq : 2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) = 2 / ‖c_true‖ := by
    rw [hε_norm, hmsv]
    ring
  have hcnorm_pos : 0 < ‖c_true‖ := norm_pos_iff.mpr hc_true_ne
  have hstrict : 2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) <
      (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) := by
    rw [hbound_eq, hgap_eq]
    exact div_lt_div_of_pos_right (by norm_num) hcnorm_pos
  refine ⟨X, C, q, c_true, cHat, xHat, x_true, ε, hX_poly, ⟨0, h0X⟩, hC_cpt, hC_conv,
    ⟨c_true, hc_true_C⟩, hq_li, hSuff, hc_true_C, hcHat_C, hc_true_ne,
    by rw [hdiam_eq]; exact zero_lt_one, hmin, hxHat_opt, hx_true_opt, hnotin_V, hstrict,
    fun κ hle ↦ ?_⟩
  split_ifs at hle
  · have hpos_gap : 0 < (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) := by
      rw [hgap_eq]
      exact div_pos (by norm_num) hcnorm_pos
    linarith
  · linarith

end ErratumNoisyBound

/-! ### 4. Statement repair 4: `\label{lemma:feasible directions in general polyhedron}` -/

section ErratumFeasibleDirsNonextreme

/-- **Statement repair witness (`\label{lemma:feasible directions in general polyhedron}`,
second sentence)**:
While `feasibleDirs (stdPolyhedron A b) x` spans `activeCoordSpan (stdPolyhedron A b) ⊓
matKerSubmodule A` for every `x ∈ stdPolyhedron A b` (`feasibleDirs_span_eq`), the second
sentence claiming that the extreme directions of `FD(x)` span `F₀ ∩ ker A` fails at non-extreme
points `x`. For `A = !![1, 1]`, `b = ![1]`, and `x = !₂[1 / 2, 1 / 2] ∈ stdPolyhedron A b`, the
1-dimensional active kernel subspace `ℝ ∙ !₂[1, -1]` meets `feasibleDirs X x` along both
`!₂[1, -1]` and `!₂[-1, 1]`, so the feasible cone at `x` is neither salient nor generated by
extreme rays (it has zero `PointedCone.IsExtremalRayGen` vectors and `extremalDirs X x = ∅`),
hence its extreme directions span `⊥ ≠ activeCoordSpan X ⊓ matKerSubmodule A` (repaired in
`Basic.lean` as `extremalDirs_span_eq` at extreme points `xStar ∈ X.extremePoints ℝ`). -/
theorem erratum_feasible_dirs_nonextreme :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 2))
      (K : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))),
      let X := stdPolyhedron A b
      x ∈ X ∧ Bornology.IsBounded X ∧ x ∉ X.extremePoints ℝ ∧
        (K : Set (EuclideanSpace ℝ (Fin 2))) = feasibleDirs X x ∧
        Module.finrank ℝ ↥(activeCoordSpan X ⊓ matKerSubmodule A) = 1 ∧
        !₂[(1 : ℝ), -1] ∈ feasibleDirs X x ∧ !₂[(-1 : ℝ), 1] ∈ feasibleDirs X x ∧
        ¬ (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient ∧
        (∀ v : EuclideanSpace ℝ (Fin 2), ¬ K.IsExtremalRayGen v) ∧
        (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → v ∈ feasibleDirs X x →
          ∃ δ₁ ∈ feasibleDirs X x, ∃ δ₂ ∈ feasibleDirs X x, δ₁ + δ₂ = v ∧ δ₁ ∉ ℝ ∙₊ v) ∧
        extremalDirs X x = ∅ ∧
        Submodule.span ℝ (extremalDirs X x) ≠ activeCoordSpan X ⊓ matKerSubmodule A := by
  classical
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 1]
  let b : Fin 1 → ℝ := ![1]
  let X : Set (EuclideanSpace ℝ (Fin 2)) := stdPolyhedron A b
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  have hx : x ∈ X := by
    rw [mem_stdPolyhedron_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [x]⟩
    ext i
    fin_cases i
    simp [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hp0 : !₂[(1 : ℝ), 0] ∈ X := by
    rw [mem_stdPolyhedron_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num⟩
    ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp1 : !₂[(0 : ℝ), 1] ∈ X := by
    rw [mem_stdPolyhedron_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num⟩
    ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbdd : Bornology.IsBounded X := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun y hy ↦ ?_⟩
    have hy_mem := mem_stdPolyhedron_iff.mp hy
    have hsum := congrFun hy_mem.1 0
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hsum
    have hy0_nn := hy_mem.2 0
    have hy1_nn := hy_mem.2 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_fin2_sq]
      nlinarith
    nlinarith [norm_nonneg y]
  have hx_not_ext : x ∉ X.extremePoints ℝ := by
    intro hxt
    have hmid : x ∈ openSegment ℝ !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 1] :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext i; fin_cases i <;> simp [x]⟩
    have heq := hxt.2 hp0 hp1 hmid
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp [x] at h0
  have hact_ker : activeCoordSpan X ⊓ matKerSubmodule A = ℝ ∙ !₂[(1 : ℝ), -1] := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨?_, ?_⟩))
    · rintro v ⟨_, hvker⟩
      rw [SetLike.mem_coe, mem_matKerSubmodule_iff] at hvker
      have h0 := congrFun hvker 0
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
        Pi.zero_apply] at h0
      refine Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩
      ext i
      fin_cases i <;> simp
      linarith
    · rw [SetLike.mem_coe, mem_activeCoordSpan_iff]
      intro i hi
      exfalso
      fin_cases i
      · exact hi (mem_activeIndices_iff.mpr ⟨!₂[1, 0], hp0, by simp⟩)
      · exact hi (mem_activeIndices_iff.mpr ⟨!₂[0, 1], hp1, by simp⟩)
    · rw [SetLike.mem_coe, mem_matKerSubmodule_iff]
      ext i; fin_cases i
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfinrank : Module.finrank ℝ ↥(activeCoordSpan X ⊓ matKerSubmodule A) = 1 := by
    rw [hact_ker]
    refine finrank_span_singleton fun h0 ↦ ?_
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp at h
  have hfd_pos : !₂[(1 : ℝ), -1] ∈ feasibleDirs X x := by
    refine mem_feasibleDirs_iff.mpr ⟨1 / 2, by norm_num, ?_⟩
    have heq : x + (1 / 2 : ℝ) • !₂[1, -1] = !₂[1, 0] := by
      ext i; fin_cases i <;> simp [x]; norm_num
    rwa [heq]
  have hfd_neg : !₂[(-1 : ℝ), 1] ∈ feasibleDirs X x := by
    refine mem_feasibleDirs_iff.mpr ⟨1 / 2, by norm_num, ?_⟩
    have heq : x + (1 / 2 : ℝ) • !₂[-1, 1] = !₂[0, 1] := by
      ext i; fin_cases i <;> simp [x]; norm_num
    rwa [heq]
  have hfd_symm : ∀ {w : EuclideanSpace ℝ (Fin 2)},
      w ∈ feasibleDirs X x → -w ∈ feasibleDirs X x := by
    intro w hw
    obtain ⟨hmul, _⟩ := (feasibleDirs_stdPolyhedron_iff hx).mp hw
    refine (feasibleDirs_stdPolyhedron_iff hx).mpr ⟨?_, fun i hxi ↦ ?_⟩
    · rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hmul, neg_zero]
    · exfalso; fin_cases i <;> simp [x] at hxi
  let K : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := feasibleDirs X x
      add_mem' := add_mem_feasibleDirs (convex_stdPolyhedron A b)
      zero_mem' := zero_mem_feasibleDirs hx
      smul_mem' := fun r _ h ↦ smul_mem_feasibleDirs hx r.2 h }
  have hnot_salient : ¬ (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient := by
    intro hsal
    have hne0 : !₂[(1 : ℝ), -1] ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      simp at h
    have hfd_pos_K : !₂[(1 : ℝ), -1] ∈ (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))) := hfd_pos
    have hneg_mem : -!₂[(1 : ℝ), -1] ∈ (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))) := by
      change -!₂[(1 : ℝ), -1] ∈ feasibleDirs X x
      rwa [show -!₂[(1 : ℝ), -1] = !₂[-1, 1] by ext i; fin_cases i <;> simp]
    exact hsal !₂[(1 : ℝ), -1] hfd_pos_K hne0 hneg_mem
  have hsplit_ray : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → v ∈ feasibleDirs X x →
      ∃ δ₁ ∈ feasibleDirs X x, ∃ δ₂ ∈ feasibleDirs X x, δ₁ + δ₂ = v ∧ δ₁ ∉ ℝ ∙₊ v := by
    intro v hv0 hv
    refine ⟨-v, hfd_symm hv, (2 : ℝ) • v, smul_mem_feasibleDirs hx (by norm_num) hv,
      by module, fun hmem ↦ ?_⟩
    obtain ⟨r, hr_nn, hr_eq⟩ := PointedCone.mem_hull_singleton.mp hmem
    have hsum0 : (r + 1) • v = 0 := by
      rw [add_smul, one_smul, hr_eq, neg_add_cancel]
    have hpos : (0 : ℝ) < r + 1 := by linarith
    exact hv0 ((smul_eq_zero.mp hsum0).resolve_left hpos.ne')
  have hno_ray : ∀ v : EuclideanSpace ℝ (Fin 2), ¬ K.IsExtremalRayGen v := by
    intro v hv
    obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hsum, hnot⟩ := hsplit_ray v hv.ne_zero hv.mem
    have hsum_ray : δ₁ + δ₂ ∈ ℝ ∙₊ v := hsum ▸ PointedCone.subset_hull rfl
    exact hnot ((hv.isFaceOf.add_mem_iff_mem hδ₁ hδ₂).mp hsum_ray).1
  have hext_empty : extremalDirs X x = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro δ hδ
    obtain ⟨x', _, _, hedge, _⟩ := mem_extremalDirs_iff.mp hδ
    have hface : Convex.IsFace X (segment ℝ x x') := hedge.1
    have hx_seg : (1 - (1 / 2 : ℝ)) • !₂[(1 : ℝ), 0] + (1 / 2 : ℝ) • !₂[(0 : ℝ), 1] ∈
        segment ℝ x x' := by
      have heq : (1 - (1 / 2 : ℝ)) • !₂[(1 : ℝ), 0] + (1 / 2 : ℝ) • !₂[(0 : ℝ), 1] = x := by
        ext i; fin_cases i <;> simp [x]; norm_num
      rw [heq]
      exact left_mem_segment ℝ x x'
    have hmem0 : !₂[(1 : ℝ), 0] ∈ segment ℝ x x' :=
      hface.mem_left_of_open_combo hp0 hp1 ⟨by norm_num, by norm_num⟩ hx_seg
    have hmem1 : !₂[(0 : ℝ), 1] ∈ segment ℝ x x' :=
      hface.mem_right_of_open_combo hp0 hp1 ⟨by norm_num, by norm_num⟩ hx_seg
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hmix₁⟩ := hmem0
    obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hmix₂⟩ := hmem1
    have h0₁ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hmix₁
    have h0₂ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hmix₂
    simp [x] at h0₁ h0₂
    have hgt : 1 / 2 < x' 0 := by nlinarith
    have hlt : x' 0 < 1 / 2 := by nlinarith
    linarith
  have hspan_ne : Submodule.span ℝ (extremalDirs X x) ≠ activeCoordSpan X ⊓ matKerSubmodule A := by
    intro heq
    have hdim := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) ↦ Module.finrank ℝ ↥S) heq
    rw [hext_empty, Submodule.span_empty, finrank_bot, hfinrank] at hdim
    omega
  refine ⟨A, b, x, K, hx, hbdd, hx_not_ext, rfl, hfinrank, hfd_pos, hfd_neg,
    hnot_salient, hno_ray, hsplit_ray, hext_empty, hspan_ne⟩

end ErratumFeasibleDirsNonextreme

end Papers.arxiv_2602_15365
