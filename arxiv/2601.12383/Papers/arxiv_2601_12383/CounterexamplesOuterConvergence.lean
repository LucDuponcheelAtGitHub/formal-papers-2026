module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Mousavi, Morteza Kimiaei, Saman
   Babaie-Kafaki, Vyacheslav Kungurtsev, "An efficient penalty decomposition algorithm for
   minimization over sparse symmetric sets", arXiv:2601.12383v1, https://arxiv.org/abs/2601.12383v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12383.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Counterexamples to Outer Convergence and Finite Restarts (arXiv:2601.12383v1)

Explicit bounded-domain counterexamples on `C = [-1, 1]^2` (`n = 2`, `s = 1`, `H = I`) satisfying
all hypotheses of `PD-QN` (`AssumptionHessian`, `AssumptionGradGrowth`, `AssumptionPenalty`)
under standard Lean axioms:

1. **Counterexample A (Linear objective `f(x) = -10 x_0`)**: Every `PD-QN` execution satisfies
   `x^{(j)} → (5/4, 0) ∉ C`, `y^{(j)} = (1, 0)`, `‖x^{(j)} - y^{(j)}‖ → 1/4 > 0`, and triggers a
   restart at every outer iteration `j ≥ 3`. This refutes `lem:finite-restarts`,
   `thm:outer-original-CCM`, and `cor:algo-convergence`.
2. **Counterexample B (Quadratic objective `f(x) = ‖x‖^2`, zero restarts)**: There exists a
   `PD-QN` execution triggering zero restarts (`restartFlag j = false` for all `j ≥ 1`) with
   `x^{(j)} = y^{(j)} = ((-1)^j c_j, 0)` and `c_j ↓ c_* ∈ [3/4, 1)`. The sequence oscillates
   between `(c_*, 0)` and `(-c_*, 0)`, and every accumulation point `(x^*, y^*)` violates
   `∇_x Φ_{(ρ^*, x^*)}(x^*, y^*) = 0`, basic feasibility, `CC-AM` stationarity, and `CC-M`
   stationarity. This refutes `thm:outer-model-CCAM`(iii), `thm:outer-original-CCM`, and
   `cor:algo-convergence`.

## Main declarations

- Shared geometry & Hessian: `box2`, `interior_nonempty_box2`, `HId`, `assumptionHessian_HId`.
- Counterexample A: `fA`, `gA`, `ρA`, `ρA_def`, `εA`, `εA_def`, `ηA`, `ηA_def`, `x0A`, `y0A`,
  `hasGradientAt_fA`, `contDiff_fA`, `assumptionGradGrowth_A`, `assumptionPenalty_A`,
  `exists_isPDQNExecution_A`, `pdqnExecution_A_universal`,
  `counterexampleA_refutes_finite_restarts_and_outer_convergence`.
- Counterexample B: `fB`, `gB`, `ρB`, `ρB_def`, `εB`, `εB_def`, `ηB`, `ηB_def`, `x0B`, `y0B`,
  `hasGradientAt_fB`, `contDiff_fB`, `assumptionGradGrowth_B`, `assumptionPenalty_B`,
  `exists_isPDQNExecution_B_zero_restarts`.

## Source correspondence

Refutes `lem:finite-restarts` (`PDQN.tex:1836`), `thm:outer-model-CCAM`(iii) (`PDQN.tex:1765`),
`thm:outer-original-CCM` (`PDQN.tex:1942`), and `cor:algo-convergence` (`PDQN.tex:2043`) of
`arXiv:2601.12383v1`. See `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2601_12383

/-! ### Shared Bounded Symmetric Box `[-1, 1]^2` and Identity Hessian API -/

section SharedBox2

/-- The two-dimensional unit box `[-1, 1]^2 ⊆ ℝ^2`. -/
def box2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `box2`. -/
theorem box2_def :
    box2 = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `box2`. -/
@[simp, grind =]
theorem mem_box2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ box2 ↔ ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- `box2` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_box2 : IsClosed box2 := by
  rw [box2_def]
  have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1} =
      ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)

/-- `box2` is convex. -/
theorem convex_box2 : Convex ℝ box2 := fun _ hx _ hy _ _ ha hb hab i ↦
  convex_Icc (-1 : ℝ) 1 (mem_box2_iff.1 hx i) (mem_box2_iff.1 hy i) ha hb hab

/-- `box2` is type-1 symmetric (closed, convex, and permutation-invariant). -/
theorem isType1Symmetric_box2 : IsType1Symmetric box2 := by
  rw [isType1Symmetric_def]
  refine ⟨isClosed_box2, convex_box2, fun x π hx ↦ ?_⟩
  rw [mem_box2_iff]; intro i; rw [permuteVec_apply]; exact mem_box2_iff.1 hx (π i)

/-- `box2` is not contained in the nonnegative orthant. -/
theorem not_isNonnegSet_box2 : ¬ IsNonnegSet box2 := by
  rw [isNonnegSet_def]
  intro h
  have hneg : EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) ∈ box2 := by
    rw [mem_box2_iff]; intro i; fin_cases i <;> simp
  have h0 := h _ hneg 0
  rw [PiLp.single_apply] at h0; norm_num at h0

/-- `box2` is type-2 symmetric (type-1 symmetric and sign-flip invariant). -/
theorem isType2Symmetric_box2 : IsType2Symmetric box2 := by
  rw [isType2Symmetric_def]
  refine ⟨isType1Symmetric_box2, fun x σ hσ hx ↦ ?_⟩
  rw [mem_box2_iff]; intro i; rw [signFlipVec_apply]
  rcases mem_box2_iff.1 hx i with ⟨hlo, hhi⟩
  rcases hσ i with hpos | hneg
  · rw [hpos, mul_one]; exact ⟨hlo, hhi⟩
  · rw [hneg, mul_neg_one]; exact ⟨by linarith, by linarith⟩

/-- Every point of `box2` has Euclidean norm at most `√2`. -/
theorem norm_le_sqrt_two_of_mem_box2 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box2) :
    ‖x‖ ≤ Real.sqrt 2 := by
  rw [mem_box2_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    have hcoord : ∀ i : Fin 2, ‖x i‖ ^ 2 ≤ 1 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx i).1, (hx i).2]
    linarith [hcoord 0, hcoord 1]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)

/-- The norm image of `box2` is bounded above. -/
theorem bddAbove_norm_box2 : BddAbove (norm '' box2) :=
  ⟨Real.sqrt 2, by rintro _ ⟨x, hx, rfl⟩; exact norm_le_sqrt_two_of_mem_box2 hx⟩

/-- `box2` is nonempty (`0 ∈ box2`). -/
theorem box2_nonempty : box2.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- There exists `x ∈ box2` attaining `‖x‖ = √2`. -/
theorem exists_norm_eq_sqrt_two_box2 : ∃ x ∈ box2, ‖x‖ = Real.sqrt 2 := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_⟩
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1 hsq

/-- `box2` has nonempty interior (`0 ∈ interior box2`). -/
theorem interior_nonempty_box2 : (interior box2).Nonempty := by
  refine ⟨0, mem_interior.2 ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, fun x hx i ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact abs_le.1 (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx.le)

/-- Constant identity Hessian sequence `H^(j) = I` on `ℝ^2`. -/
def HId : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `HId`. -/
theorem HId_def :
    HId = fun _ : ℕ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Evaluation of `HId` at any outer index `j`. -/
@[simp]
theorem HId_apply (j : ℕ) :
    HId j = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by rfl

/-- `HId` satisfies `AssumptionHessian HId 1 1`. -/
theorem assumptionHessian_HId : AssumptionHessian HId 1 1 := by
  rw [assumptionHessian_def]
  refine ⟨by norm_num, le_rfl, fun j ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · rw [HId_apply]; exact LinearMap.IsSymmetric.isSelfAdjoint fun _ _ ↦ rfl
  · rw [HId_apply, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩

private lemma single_zero_apply_zero (a : ℝ) : (EuclideanSpace.single (0 : Fin 2) a) 0 = a := by
  rw [PiLp.single_apply]; simp

private lemma single_zero_apply_one (a : ℝ) : (EuclideanSpace.single (0 : Fin 2) a) 1 = 0 := by
  rw [PiLp.single_apply]; simp

private lemma smul_single_zero (a : ℝ) :
    a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = EuclideanSpace.single (0 : Fin 2) a := by
  ext i; fin_cases i <;> simp

private lemma norm_single_zero (a : ℝ) : ‖EuclideanSpace.single (0 : Fin 2) a‖ = |a| := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) a‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, single_zero_apply_zero,
      single_zero_apply_one, Real.norm_eq_abs, sq_abs]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

private lemma supportSet_single_zero {a : ℝ} (ha : a ≠ 0) :
    supportSet (EuclideanSpace.single (0 : Fin 2) a) = {0} := by
  ext i; rw [mem_supportSet_iff, Finset.mem_singleton]
  fin_cases i
  · simp [ha]
  · simp

private lemma pdqnModel_id_expand
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (z xStar x y : EuclideanSpace ℝ (Fin 2)) :
    pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z x y =
      pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xStar y +
        ⟪x - xStar, gradXpdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xStar y⟫_ℝ +
        ((1 + ρ) / 2) * ‖x - xStar‖ ^ 2 := by
  rw [pdqnModel_def, pdqnModel_def, gradXpdqnModel_def, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq (x - z),
    real_inner_self_eq_norm_sq (xStar - z)]
  rw [show x - z = (xStar - z) + (x - xStar) by abel,
    show x - y = (xStar - y) + (x - xStar) by abel,
    norm_add_sq_real (xStar - z) (x - xStar), norm_add_sq_real (xStar - y) (x - xStar),
    inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
    real_inner_comm (x - xStar) (xStar - z), real_inner_comm (x - xStar) (xStar - y)]
  ring

private lemma gradXpdqnModel_id_eq_zero_formula
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 1 + ρ ≠ 0)
    (z y : EuclideanSpace ℝ (Fin 2)) :
    gradXpdqnModel g (ContinuousLinearMap.id ℝ _) ρ z
      ((1 / (1 + ρ)) • (z + ρ • y - g z)) y = 0 := by
  rw [gradXpdqnModel_def, ContinuousLinearMap.id_apply]
  set xStar := (1 / (1 + ρ)) • (z + ρ • y - g z)
  have hlin : g z + (xStar - z) + ρ • (xStar - y) =
      (1 + ρ) • xStar - (z + ρ • y - g z) := by module
  rw [hlin]; dsimp [xStar]; rw [smul_smul, mul_one_div_cancel hρ, one_smul, sub_self]

private lemma isMinOn_pdqnModel_id_iff
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < 1 + ρ)
    {z xStar y : EuclideanSpace ℝ (Fin 2)}
    (hgrad : gradXpdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xStar y = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (fun u ↦ pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z u y) Set.univ x ↔
      x = xStar := by
  constructor
  · intro hmin
    have hle := hmin (Set.mem_univ xStar)
    change pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z x y ≤
      pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xStar y at hle
    rw [pdqnModel_id_expand g ρ z xStar x y, hgrad, inner_zero_right, add_zero] at hle
    have hhalf_pos : 0 < (1 + ρ) / 2 := by positivity
    have hsq0 : ‖x - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hhalf_pos
    have hnorm0 : ‖x - xStar‖ = 0 := by nlinarith [norm_nonneg (x - xStar)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  · intro hx u _
    rw [hx]
    change pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xStar y ≤
      pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z u y
    rw [pdqnModel_id_expand g ρ z xStar u y, hgrad, inner_zero_right, add_zero]
    linarith [show 0 ≤ ((1 + ρ) / 2) * ‖u - xStar‖ ^ 2 by positivity]

private lemma Lnext_eq_singleton_zero_of_support {yPrev : EuclideanSpace ℝ (Fin 2)}
    (hy : supportSet yPrev = {0}) {π : Equiv.Perm (Fin 2)} {i : ℕ} {Lnext : Finset (Fin 2)}
    (hL : Lnext = supportSet yPrev ∪ permSegment π i 2) (hcard : Lnext.card = 1) :
    Lnext = {0} := by
  have hmem0 : (0 : Fin 2) ∈ Lnext := by
    rw [hL, hy]; exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
  rw [ha, Finset.mem_singleton] at hmem0
  rw [ha, hmem0]

private lemma yStep_box2_single_zero_eq
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ)
    {z xNext yNext : EuclideanSpace ℝ (Fin 2)}
    (hyMem : yNext ∈ box2 ∩ cardinalitySet 2 1) (hySupp : supportSet yNext ⊆ {0})
    (hyMin : ∀ y ∈ box2 ∩ cardinalitySet 2 1, supportSet y ⊆ {0} →
      pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xNext yNext ≤
        pdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xNext y) :
    yNext = EuclideanSpace.single 0 (max (-1 : ℝ) (min 1 (xNext 0))) := by
  let c0 : ℝ := max (-1 : ℝ) (min 1 (xNext 0))
  let yStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 c0
  have hyStar_box : yStar ∈ box2 := fun i ↦ by
    fin_cases i
    · simpa [yStar, single_zero_apply_zero] using ⟨le_max_left (-1 : ℝ) (min 1 (xNext 0)),
        max_le (by norm_num) (min_le_left _ _)⟩
    · simp [yStar]
  have hyStar_supp : supportSet yStar ⊆ {0} := fun i hi ↦ by
    rw [mem_supportSet_iff] at hi; fin_cases i
    · exact Finset.mem_singleton_self 0
    · exact absurd (single_zero_apply_one c0) hi
  have hyStar_card : yStar ∈ cardinalitySet 2 1 := by
    rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
    exact (Finset.card_le_card hyStar_supp).trans_eq (Finset.card_singleton 0)
  have hpd := hyMin yStar ⟨hyStar_box, hyStar_card⟩ hyStar_supp
  rw [pdqnModel_def, pdqnModel_def] at hpd
  have hmul : (1 / 2 * ρ) * ‖xNext - yNext‖ ^ 2 ≤ (1 / 2 * ρ) * ‖xNext - yStar‖ ^ 2 := by
    linarith
  have hnorm_sq : ‖xNext - yNext‖ ^ 2 ≤ ‖xNext - yStar‖ ^ 2 :=
    le_of_mul_le_mul_left hmul (by positivity)
  have hyNext1 : yNext 1 = 0 := by
    by_contra hne
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hySupp (mem_supportSet_iff.2 hne)
    simp at h1
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two] at hnorm_sq
  have h0_le : (xNext 0 - yNext 0) ^ 2 ≤ (xNext 0 - c0) ^ 2 := by
    have hsub1 : ‖(xNext - yNext) 1‖ ^ 2 = ‖xNext 1‖ ^ 2 := by simp [hyNext1]
    have hsub1' : ‖(xNext - yStar) 1‖ ^ 2 = ‖xNext 1‖ ^ 2 := by simp [yStar]
    have hsub0 : ‖(xNext - yNext) 0‖ ^ 2 = (xNext 0 - yNext 0) ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hsub0' : ‖(xNext - yStar) 0‖ ^ 2 = (xNext 0 - c0) ^ 2 := by
      rw [PiLp.sub_apply, single_zero_apply_zero, Real.norm_eq_abs, sq_abs]
    linarith
  have hc0_le : (xNext 0 - c0) ^ 2 + (yNext 0 - c0) ^ 2 ≤ (xNext 0 - yNext 0) ^ 2 := by
    have hcross : 0 ≤ (c0 - xNext 0) * (yNext 0 - c0) := by
      rcases le_or_gt (xNext 0) (-1 : ℝ) with hx | hx
      · have hc0_eq : c0 = -1 := by
          dsimp [c0]; rw [min_eq_right (by linarith), max_eq_left hx]
        rw [hc0_eq]; exact mul_nonneg (by linarith) (by linarith [(hyMem.1 0).1])
      · rcases le_or_gt 1 (xNext 0) with hx1 | hx1
        · have hc0_eq : c0 = 1 := by
            dsimp [c0]; rw [min_eq_left hx1, max_eq_right (by norm_num)]
          rw [hc0_eq]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(hyMem.1 0).2])
        · have hc0_eq : c0 = xNext 0 := by
            dsimp [c0]; rw [min_eq_right hx1.le, max_eq_right hx.le]
          rw [hc0_eq, sub_self, zero_mul]
    nlinarith
  have hy0_eq : yNext 0 = c0 := by nlinarith [sq_nonneg (yNext 0 - c0)]
  ext i; fin_cases i
  · exact hy0_eq.trans (single_zero_apply_zero _).symm
  · exact hyNext1.trans (single_zero_apply_one _).symm

private lemma isPDQNInnerStep_box2_single_zero
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < 1 + ρ)
    (hρ_pos : 0 ≤ ρ) {z yPrev xNext yNext : EuclideanSpace ℝ (Fin 2)}
    (hgrad : gradXpdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xNext yPrev = 0)
    (hyPrev : supportSet yPrev = {0})
    (hyNext_box : yNext ∈ box2) (hyNext_supp : supportSet yNext ⊆ {0})
    (hyNext_min : ∀ y ∈ box2 ∩ cardinalitySet 2 1, supportSet y ⊆ {0} →
      ‖xNext - yNext‖ ^ 2 ≤ ‖xNext - y‖ ^ 2) :
    IsPDQNInnerStep box2 1 g (ContinuousLinearMap.id ℝ _) ρ z yPrev xNext yNext {0} := by
  rw [isPDQNInnerStep_def]
  refine ⟨fun x ↦ (isMinOn_pdqnModel_id_iff g hρ hgrad xNext).2 rfl (Set.mem_univ x),
    ⟨Equiv.refl (Fin 2), ?_, 3, by norm_num, by norm_num,
      by rw [hyPrev, permSegment_def]; simp, by simp⟩,
    ⟨hyNext_box, ?_⟩, hyNext_supp, fun y hy hsupp ↦ ?_⟩
  · rw [isSortingPerm_def]
    have hzero : -symTransform box2 (-gradXpdqnModel g (ContinuousLinearMap.id ℝ _) ρ z xNext
        yPrev) = 0 := by
      rw [hgrad, neg_zero, symTransform_def]
      have habs : absVec (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext i; rw [absVec_apply]; simp
      split_ifs <;> simp [habs]
    rw [hzero]; exact fun _ _ _ ↦ le_rfl
  · rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
    exact (Finset.card_le_card hyNext_supp).trans_eq (Finset.card_singleton 0)
  · rw [pdqnModel_def, pdqnModel_def]
    have hmul : (1 / 2 : ℝ) * ρ * ‖xNext - yNext‖ ^ 2 ≤ (1 / 2 : ℝ) * ρ * ‖xNext - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hyNext_min y hy hsupp) (by positivity)
    linarith

private lemma barKappa_le_of_rhomin {ρmin γ : ℝ} (hρ : 0 < ρmin) (hγ : 0 < γ) :
    barKappa 1 γ ρmin (Real.sqrt 2) ≤ max 1 ((ρmin + γ) / (1 + ρmin)) := by
  rw [barKappa_def]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hdiv : (ρmin + γ / Real.sqrt 2) / (1 + ρmin) ≤ (ρmin + γ) / (1 + ρmin) := by
    gcongr; exact div_le_self hγ.le hsqrt.le
  exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (hdiv.trans (le_max_right _ _)))

private lemma antitone_half_pow_shift (a : ℤ) :
    Antitone (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - a)) := fun _ _ hij ↦
  zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma tendsto_half_pow_shift (a : ℤ) :
    Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - a)) atTop (𝓝 0) := by
  have heq : (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - a)) =
      fun j : ℕ ↦ (2 : ℝ) ^ (-a) * ((1 / 2 : ℝ) ^ j) := by
    ext j; rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div,
      ← inv_pow, mul_comm]
  rw [heq]
  have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.const_mul ((2 : ℝ) ^ (-a))

private lemma summable_half_pow_shift (a : ℤ) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - a)) := by
  have heq : (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - a)) =
      fun j : ℕ ↦ (2 : ℝ) ^ (-a) * ((1 / 2 : ℝ) ^ j) := by
    ext j; rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div,
      ← inv_pow, mul_comm]
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((2 : ℝ) ^ (-a))

end SharedBox2

/-! ### Counterexample A: Infinitely Many Restarts and Non-Vanishing Discrepancy -/

section CounterexampleA

/-- Objective `f_A(x) = -10 x_0` for Counterexample A. -/
def fA (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -10 * x 0
/-- Definitional unfolding of `fA`. -/
theorem fA_def : fA = fun x : EuclideanSpace ℝ (Fin 2) ↦ -10 * x 0 := by rfl
/-- Evaluation of `fA`. -/
@[simp] theorem fA_apply (x : EuclideanSpace ℝ (Fin 2)) : fA x = -10 * x 0 := by rfl

/-- Constant gradient `g_A(x) = (-10, 0)` for Counterexample A. -/
noncomputable def gA (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (-10 : ℝ)
/-- Definitional unfolding of `gA`. -/
theorem gA_def :
    gA = fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single (0 : Fin 2) (-10 : ℝ) := by rfl
/-- Evaluation of `gA`. -/
@[simp] theorem gA_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gA x = EuclideanSpace.single (0 : Fin 2) (-10 : ℝ) := by rfl

/-- Penalty sequence `ρ_A(0) = 21`, `ρ_A(j) = 40` (`j ≥ 1`) for Counterexample A. -/
def ρA (j : ℕ) : ℝ := if j = 0 then (21 : ℝ) else 40
/-- Definitional unfolding of `ρA`. -/
theorem ρA_def : ρA = fun j : ℕ ↦ if j = 0 then (21 : ℝ) else 40 := by rfl
/-- Initial penalty `ρ_A(0) = 21`. -/
@[simp] theorem ρA_zero : ρA 0 = 21 := by rfl
/-- Subsequent penalties `ρ_A(j + 1) = 40`. -/
@[simp] theorem ρA_succ (j : ℕ) : ρA (j + 1) = 40 := by rfl

/-- Inner stopping tolerance `ε_A(j) = 2^(-j - 1)` for Counterexample A. -/
noncomputable def εA (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ) - 1)
/-- Definitional unfolding of `εA`. -/
theorem εA_def : εA = fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - 1) := by rfl
/-- Evaluation of `εA`. -/
@[simp] theorem εA_apply (j : ℕ) : εA j = (2 : ℝ) ^ (-(j : ℤ) - 1) := by rfl

/-- Agreement tolerance `η_A(j) = 2^(-j - 1)` for Counterexample A. -/
noncomputable def ηA (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ) - 1)
/-- Definitional unfolding of `ηA`. -/
theorem ηA_def : ηA = fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - 1) := by rfl
/-- Evaluation of `ηA`. -/
@[simp] theorem ηA_apply (j : ℕ) : ηA j = (2 : ℝ) ^ (-(j : ℤ) - 1) := by rfl

/-- Initial primal point `x_0^A = (0, 0)` for Counterexample A. -/
def x0A : EuclideanSpace ℝ (Fin 2) := 0
/-- Definitional unfolding of `x0A`. -/
theorem x0A_def : x0A = (0 : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Initial dual/sparse point `y_0^A = (1, 0)` for Counterexample A. -/
noncomputable def y0A : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
/-- Definitional unfolding of `y0A`. -/
theorem y0A_def : y0A = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Exact gradient relation `∇f_A(x) = g_A(x)`. -/
theorem hasGradientAt_fA (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt fA (gA x) x := by
  rw [hasGradientAt_iff_isLittleO]
  have h0 : (fun x' : EuclideanSpace ℝ (Fin 2) ↦ fA x' - fA x - ⟪gA x, x' - x⟫_ℝ) = 0 := by
    ext x'; rw [Pi.zero_apply, fA_apply, fA_apply, gA_apply, EuclideanSpace.inner_single_left,
      conj_trivial, PiLp.sub_apply]; ring
  rw [h0]; exact Asymptotics.isLittleO_zero _ _

/-- `f_A` is infinitely differentiable (`C^∞`). -/
theorem contDiff_fA : ContDiff ℝ ⊤ fA := by
  have heq : fA = fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪gA 0, x⟫_ℝ := by
    ext x; rw [fA_apply, gA_apply, EuclideanSpace.inner_single_left, conj_trivial]
  rw [heq]
  exact contDiff_const.inner ℝ contDiff_id

private lemma barKappa_A_le : barKappa 1 10 20 (Real.sqrt 2) ≤ 30 / 21 := by
  have h := barKappa_le_of_rhomin (ρmin := 20) (γ := 10) (by norm_num) (by norm_num)
  linarith [h, show max (1 : ℝ) ((20 + 10) / (1 + 20)) = 30 / 21 by norm_num]

/-- Counterexample A satisfies `AssumptionGradGrowth` with `γ = 10`, `ζ = √2`, `c = 4`. -/
theorem assumptionGradGrowth_A :
    AssumptionGradGrowth box2 gA 10 (Real.sqrt 2) 4 1 1 20 := by
  rw [assumptionGradGrowth_def]
  refine ⟨⟨isType1Symmetric_box2, Or.inr isType2Symmetric_box2⟩, continuous_const,
    by norm_num, by norm_num, Or.inl ⟨bddAbove_norm_box2,
    fun x hx ↦ norm_le_sqrt_two_of_mem_box2 hx, fun _ ↦ exists_norm_eq_sqrt_two_box2⟩,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_, ?_⟩
  · rw [gA_apply, norm_single_zero]; norm_num
  · rw [gA_apply, norm_single_zero]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    norm_num; linarith
  · rw [barTheta_def]; linarith [barKappa_A_le]

/-- Counterexample A satisfies `AssumptionPenalty` with `ρmin = 20`, `ρmax = 40`. -/
theorem assumptionPenalty_A :
    AssumptionPenalty ρA 20 40 1 1 10 (Real.sqrt 2) 4 := by
  rw [assumptionPenalty_def]
  have htheta : barTheta 1 1 10 20 = 11 / 21 := by rw [barTheta_def]; norm_num
  refine ⟨by norm_num, by norm_num, fun j ↦ ?_, by norm_num, ?_, ?_, ?_⟩
  · cases j with | zero => rw [ρA_zero]; norm_num | succ _ => rw [ρA_succ]; norm_num
  · rw [htheta]; norm_num
  · rw [htheta]; linarith [barKappa_A_le]
  · rw [tildeTheta_def, htheta]; linarith [barKappa_A_le]

private noncomputable def alphaA : ℕ → ℝ
  | 0 => 0
  | j + 1 => if j = 0 then 31 / 22 else (alphaA j + 50) / 41

private lemma alphaA_zero : alphaA 0 = 0 := by rfl
private lemma alphaA_one : alphaA 1 = 31 / 22 := by rfl

private lemma alphaA_succ_of_pos {j : ℕ} (hj : 1 ≤ j) :
    alphaA (j + 1) = (alphaA j + 50) / 41 := by
  cases j with | zero => omega | succ _ => rfl

private lemma alphaA_eq_closed {j : ℕ} (hj : 1 ≤ j) :
    alphaA j = 5 / 4 + (7 / 44) * (1 / 41 : ℝ) ^ (j - 1) := by
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [alphaA_one]; norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rw [alphaA_succ_of_pos hm, ih hm]; simp only [Nat.add_sub_cancel]; ring

private lemma one_lt_alphaA {j : ℕ} (hj : 1 ≤ j) : (1 : ℝ) < alphaA j := by
  rw [alphaA_eq_closed hj]
  linarith [show (0 : ℝ) < (7 / 44) * (1 / 41 : ℝ) ^ (j - 1) by positivity]

private lemma gradX_alphaA_step (j : ℕ) :
    gradXpdqnModel gA (ContinuousLinearMap.id ℝ _) (ρA j) (alphaA j • y0A)
      (alphaA (j + 1) • y0A) y0A = 0 := by
  rw [gradXpdqnModel_def, ContinuousLinearMap.id_apply, gA_apply]
  have hg : EuclideanSpace.single (0 : Fin 2) (-10 : ℝ) = (-10 : ℝ) • y0A := by
    rw [y0A_def, smul_single_zero]
  rw [hg]
  cases j with
  | zero =>
    rw [ρA_zero, alphaA_zero, alphaA_one, zero_smul]
    have hfac : (-10 : ℝ) • y0A + ((31 / 22 : ℝ) • y0A - 0) +
        (21 : ℝ) • ((31 / 22 : ℝ) • y0A - y0A) =
        ((-10 : ℝ) + 31 / 22 + 21 * (31 / 22 - 1)) • y0A := by module
    rw [hfac, show (-10 : ℝ) + 31 / 22 + 21 * (31 / 22 - 1) = 0 by norm_num, zero_smul]
  | succ k =>
    rw [ρA_succ, alphaA_succ_of_pos (Nat.succ_le_succ (Nat.zero_le k))]
    have hfac : (-10 : ℝ) • y0A + (((alphaA (k + 1) + 50) / 41) • y0A - alphaA (k + 1) • y0A) +
        (40 : ℝ) • (((alphaA (k + 1) + 50) / 41) • y0A - y0A) =
        ((-10 : ℝ) + ((alphaA (k + 1) + 50) / 41 - alphaA (k + 1)) +
          40 * ((alphaA (k + 1) + 50) / 41 - 1)) • y0A := by module
    rw [hfac, show (-10 : ℝ) + ((alphaA (k + 1) + 50) / 41 - alphaA (k + 1)) +
      40 * ((alphaA (k + 1) + 50) / 41 - 1) = 0 by ring, zero_smul]

private lemma rhoA_rec {j : ℕ} (hj : 1 ≤ j) :
    ρA j = max 20 (min (2 * ρA (j - 1)) 40) := by
  rcases j with _ | _ | _ <;> simp_all [ρA_zero, ρA_succ] <;> norm_num

/-- Existence of a `PD-QN` execution for Counterexample A. -/
theorem exists_isPDQNExecution_A :
    ∃ (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (LInner : ℕ → ℕ → Finset (Fin 2)) (termStep : ℕ → ℕ)
      (y0Inner : ℕ → EuclideanSpace ℝ (Fin 2)) (restartFlag : ℕ → Bool)
      (upsilon : ℕ → ℝ) (α : ℕ → ℝ),
      IsPDQNExecution box2 1 fA gA 2 1 20 40 (1 / 2) εA ηA HId ρA x0A y0A
        xSeq ySeq xInner yInner LInner termStep y0Inner restartFlag upsilon ∧
        (∀ j, termStep j = 1) ∧ (∀ j, ySeq j = y0A) ∧
        α 0 = 0 ∧ α 1 = 31 / 22 ∧ (∀ j, 1 ≤ j → α (j + 1) = (α j + 50) / 41) ∧
        (∀ j, xSeq j = α j • y0A) := by
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ alphaA j • y0A
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ y0A
  let xInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun j _ ↦ alphaA (j + 1) • y0A
  let yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ y0A
  let LInner : ℕ → ℕ → Finset (Fin 2) := fun _ _ ↦ {0}
  let termStep : ℕ → ℕ := fun _ ↦ 1
  let y0Inner : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ y0A
  let mVal : ℕ → ℝ := fun j ↦ pdqnModel gA (HId j) (ρA j) (xSeq j) (alphaA (j + 1) • y0A) y0A
  let upsilon : ℕ → ℝ := Nat.rec
    (max (fA x0A) (max (mVal 0) 1))
    (fun k prev ↦ max prev (max (fA (xSeq (k + 1))) (mVal (k + 1))))
  let restartFlag : ℕ → Bool := fun j ↦
    if j = 0 then false else
      @decide (upsilon (j - 1) < mVal j ∨
        (1 / 2 : ℝ) * ‖xSeq (j - 1) - ySeq (j - 1)‖ + ηA j < ‖xSeq j - ySeq j‖)
        (Classical.propDecidable _)
  refine ⟨xSeq, ySeq, xInner, yInner, LInner, termStep, y0Inner, restartFlag, upsilon, alphaA,
    ?_, fun _ ↦ rfl, fun _ ↦ rfl, alphaA_zero, alphaA_one, fun _ hj ↦ alphaA_succ_of_pos hj,
    fun _ ↦ rfl⟩
  rw [isPDQNExecution_def]
  have hy0_mem : y0A ∈ box2 ∩ cardinalitySet 2 1 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [y0A_def]; fin_cases i
      · rw [PiLp.single_apply]; norm_num
      · rw [PiLp.single_apply]; norm_num
    · rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, y0A_def,
        supportSet_single_zero one_ne_zero, Finset.card_singleton]
  have hx0_eq : xSeq 0 = x0A := by
    dsimp [xSeq]; rw [alphaA_zero, zero_smul, x0A_def]
  have hrho_pos : ∀ j, (0 : ℝ) < 1 + ρA j := fun j ↦ by
    cases j with | zero => rw [ρA_zero]; norm_num | succ _ => rw [ρA_succ]; norm_num
  have hxmin : ∀ j, IsMinOn (fun x ↦ pdqnModel gA (HId j) (ρA j) (xSeq j) x y0A) Set.univ
      (alphaA (j + 1) • y0A) := fun j ↦ by
    rw [HId_apply]; exact (isMinOn_pdqnModel_id_iff gA (hrho_pos j) (gradX_alphaA_step j) _).2 rfl
  have hm_eq0 : pdqnModel gA (HId 0) (ρA 0) x0A (alphaA 1 • y0A) y0A = mVal 0 := by
    dsimp [mVal]; rw [hx0_eq]
  refine ⟨hasGradientAt_fA, by norm_num, by norm_num, by norm_num,
    by rw [ρA_zero]; norm_num, by rw [ρA_zero]; norm_num,
    antitone_half_pow_shift 1, fun j ↦ by rw [εA_apply]; positivity, tendsto_half_pow_shift 1,
    antitone_half_pow_shift 1, fun j ↦ by rw [ηA_apply]; positivity, tendsto_half_pow_shift 1,
    by norm_num, by norm_num, hy0_mem, hx0_eq, rfl, rfl,
    ⟨alphaA 1 • y0A, by rw [← hx0_eq]; exact hxmin 0, by rw [hm_eq0]; exact le_rfl,
      lt_of_lt_of_le (by norm_num) (le_max_of_le_right (le_max_right _ _))⟩, fun j hj ↦ ?_⟩
  have hjm1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hjne : j ≠ 0 := Nat.pos_iff_ne_zero.1 hj
  refine ⟨rfl, le_rfl, fun ℓ hℓ1 hℓ2 ↦ ?_, fun ℓ _ hℓ2 ↦ by dsimp [termStep] at hℓ2; omega, ?_,
    rhoA_rec hj, ?_, rfl, ⟨alphaA (j + 1) • y0A, hxmin j, ?_⟩, ?_,
    ⟨alphaA (j + 1) • y0A, hxmin j, ?_⟩⟩
  · dsimp [termStep] at hℓ2
    have hℓ : ℓ = 1 := by omega
    subst hℓ; rw [HId_apply]
    refine isPDQNInnerStep_box2_single_zero (hrho_pos (j - 1)) (by
      cases j - 1 with | zero => rw [ρA_zero]; norm_num | succ _ => rw [ρA_succ]; norm_num)
      (by dsimp [xSeq, xInner, yInner]; exact gradX_alphaA_step (j - 1))
      (by dsimp [yInner]; rw [y0A_def]; exact supportSet_single_zero one_ne_zero) hy0_mem.1
      (by dsimp [yInner]; rw [y0A_def, supportSet_single_zero one_ne_zero]) ?_
    intro y hy hsupp
    have hy1 : y 1 = 0 := by
      by_contra hne
      have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hsupp (mem_supportSet_iff.2 hne)
      simp at h1
    have hα_ge : (1 : ℝ) ≤ alphaA j := (one_lt_alphaA hj).le
    have hy0_le : y 0 ≤ 1 := (hy.1 0).2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hx_eq : xInner (j - 1) 1 = alphaA j • y0A := by dsimp [xInner]; rw [hjm1]
    rw [hx_eq]; dsimp [yInner]
    simp only [y0A_def, single_zero_apply_zero, single_zero_apply_one, mul_one, mul_zero, hy1,
      sub_zero, sq_abs]
    nlinarith
  · dsimp [xSeq, xInner, yInner, termStep]
    rw [HId_apply, gradX_alphaA_step (j - 1), norm_zero, εA_apply]; positivity
  · dsimp [xSeq, xInner, termStep]; rw [hjm1]
  · dsimp [restartFlag, mVal, ySeq]
    split_ifs with h
    · exact absurd h hjne
    · exact @decide_eq_true_iff _ (Classical.propDecidable _)
  · dsimp [y0Inner, ySeq]; split_ifs <;> rfl
  · obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne; rfl

/-- Universal trajectory and restart behavior for ANY `PD-QN` execution on Counterexample A. -/
theorem pdqnExecution_A_universal
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    {xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)}
    {LInner : ℕ → ℕ → Finset (Fin 2)} {termStep : ℕ → ℕ}
    {y0Inner : ℕ → EuclideanSpace ℝ (Fin 2)} {restartFlag : ℕ → Bool}
    {upsilon : ℕ → ℝ}
    (hexec : IsPDQNExecution box2 1 fA gA 2 1 20 40 (1 / 2) εA ηA HId ρA x0A y0A
      xSeq ySeq xInner yInner LInner termStep y0Inner restartFlag upsilon) :
    (∀ j, 1 ≤ j →
      xSeq j 0 = 5 / 4 + (7 / 44) * (1 / 41 : ℝ) ^ (j - 1) ∧ xSeq j 1 = 0 ∧ ySeq j = y0A) ∧
      (∀ j, 3 ≤ j → restartFlag j = true) ∧
      Tendsto xSeq atTop (𝓝 ((5 / 4 : ℝ) • y0A)) ∧
      Tendsto ySeq atTop (𝓝 y0A) ∧
      ((5 / 4 : ℝ) • y0A) ≠ y0A ∧ ((5 / 4 : ℝ) • y0A) ∉ box2 ∧
      Tendsto (fun j ↦ ‖xSeq j - ySeq j‖) atTop (𝓝 (1 / 4 : ℝ)) := by
  rw [isPDQNExecution_def] at hexec
  rcases hexec with ⟨_, _, _, _, _, _, _, hε_pos, _, _, _, _, _, _, _, hx0, hy0, hy0Inner0, _,
    hstep⟩
  have hrho_pos : ∀ j, (0 : ℝ) < 1 + ρA j := fun j ↦ by
    cases j with | zero => rw [ρA_zero]; norm_num | succ _ => rw [ρA_succ]; norm_num
  have hrho_gt : ∀ j, (0 : ℝ) < ρA j := fun j ↦ by
    cases j with | zero => rw [ρA_zero]; norm_num | succ _ => rw [ρA_succ]; norm_num
  have hinv : ∀ j : ℕ, xSeq j = alphaA j • y0A ∧ ySeq j = y0A ∧ y0Inner j = y0A := by
    intro j
    induction j with
    | zero => rw [hx0, hy0, hy0Inner0, x0A_def, alphaA_zero, zero_smul]; exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hxk, _, hy0k⟩ := ih
      obtain ⟨hyInner0, hterm_ge, hinner, hgt, _, _, hxsucc, hysucc, _, hy0succ, _⟩ :=
        hstep (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      simp only [Nat.add_sub_cancel] at hyInner0 hinner hgt hxsucc hysucc
      have hstep1 := hinner 1 le_rfl hterm_ge
      rw [isPDQNInnerStep_def, HId_apply] at hstep1
      rcases hstep1 with ⟨hx1_min, ⟨π, _, i, _, _, hL1, hcard1⟩, hy1_mem, hy1_supp, hy1_min⟩
      rw [Nat.sub_self, hyInner0, hy0k] at hx1_min hL1
      have hgrad0 := (isMinOn_pdqnModel_id_iff gA (hrho_pos k) (gradX_alphaA_step k)
        (xInner k 1)).1 (fun x _ ↦ by rw [← hxk]; exact hx1_min x)
      have hL_eq : LInner k 1 = {0} :=
        Lnext_eq_singleton_zero_of_support
          (by rw [y0A_def]; exact supportSet_single_zero one_ne_zero) hL1 hcard1
      rw [hL_eq] at hy1_supp hy1_min
      have hy1_eq : yInner k 1 = y0A := by
        have hy_clamp := yStep_box2_single_zero_eq (hrho_gt k) hy1_mem hy1_supp hy1_min
        rw [hgrad0] at hy_clamp
        have hk1 : (1 : ℝ) < (alphaA (k + 1) • y0A) 0 := by
          simp only [PiLp.smul_apply, smul_eq_mul, y0A_def, single_zero_apply_zero, mul_one]
          exact one_lt_alphaA (Nat.succ_le_succ (Nat.zero_le k))
        rw [hy_clamp, min_eq_left hk1.le, max_eq_right (by norm_num), y0A_def]
      have hgrad_1 : gradXpdqnModel gA (HId k) (ρA k) (xSeq k) (xInner k 1) (yInner k 1) = 0 := by
        rw [HId_apply, hgrad0, hy1_eq, hxk]; exact gradX_alphaA_step k
      have hterm1 : termStep (k + 1) = 1 := by
        by_contra hne
        have hlt := hgt 1 le_rfl (lt_of_le_of_ne hterm_ge (Ne.symm hne))
        rw [hgrad_1, norm_zero] at hlt; linarith [hε_pos k]
      have hy_val : ySeq (k + 1) = y0A := by rw [hysucc, hterm1, hy1_eq]
      exact ⟨by rw [hxsucc, hterm1, hgrad0], hy_val, by rw [hy0succ, hy_val]; split_ifs <;> rfl⟩
  have htraj : ∀ j, 1 ≤ j →
      xSeq j 0 = 5 / 4 + (7 / 44) * (1 / 41 : ℝ) ^ (j - 1) ∧ xSeq j 1 = 0 ∧ ySeq j = y0A := by
    intro j hj; obtain ⟨hxj, hyj, _⟩ := hinv j
    refine ⟨?_, ?_, hyj⟩
    · rw [hxj, PiLp.smul_apply, smul_eq_mul, y0A_def, single_zero_apply_zero, mul_one,
        alphaA_eq_closed hj]
    · rw [hxj, PiLp.smul_apply, smul_eq_mul, y0A_def, single_zero_apply_one, mul_zero]
  have hdiff : ∀ j, 1 ≤ j → ‖xSeq j - ySeq j‖ = 1 / 4 + (7 / 44) * (1 / 41 : ℝ) ^ (j - 1) := by
    intro j hj; obtain ⟨hxj, hyj, _⟩ := hinv j
    have hvec : alphaA j • y0A - y0A = (alphaA j - 1) • y0A := by module
    rw [hxj, hyj, hvec, norm_smul, Real.norm_eq_abs, y0A_def, norm_single_zero, abs_one, mul_one,
      alphaA_eq_closed hj]
    have hpos : (0 : ℝ) < (7 / 44) * (1 / 41 : ℝ) ^ (j - 1) := by positivity
    rw [abs_of_pos (by linarith)]; ring
  have hrestart : ∀ j, 3 ≤ j → restartFlag j = true := by
    intro j hj
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, hr_iff⟩, _, _⟩ := hstep j (by omega)
    rw [hr_iff]; refine Or.inr ?_
    have hprev : ‖xSeq (j - 1) - ySeq (j - 1)‖ < 3 / 10 := by
      rw [hdiff (j - 1) (by omega), show j - 1 - 1 = j - 2 by omega]
      have hpow : (1 / 41 : ℝ) ^ (j - 2) ≤ (1 / 41 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ j - 2 by omega)
      rw [pow_one] at hpow; linarith
    have hη : ηA j ≤ 1 / 16 := by
      rw [ηA_apply]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega : -(j : ℤ) - 1 ≤ -4)).trans_eq
        (by norm_num)
    have hcur : (1 / 4 : ℝ) < ‖xSeq j - ySeq j‖ := by
      rw [hdiff j (by omega)]
      linarith [show (0 : ℝ) < (7 / 44) * (1 / 41 : ℝ) ^ (j - 1) by positivity]
    linarith
  have hlim_alpha : Tendsto alphaA atTop (𝓝 (5 / 4 : ℝ)) := by
    have hpow : Tendsto (fun j : ℕ ↦ (1 / 41 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htail : Tendsto (fun j : ℕ ↦ 5 / 4 + (7 / 44) * (1 / 41 : ℝ) ^ (j - 1)) atTop
        (𝓝 (5 / 4 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (5 / 4 : ℝ))).add
        ((hpow.comp (tendsto_sub_atTop_nat 1)).const_mul (7 / 44 : ℝ))
    exact htail.congr' (eventually_atTop.2 ⟨1, fun j hj ↦ (alphaA_eq_closed hj).symm⟩)
  have hlim_x : Tendsto xSeq atTop (𝓝 ((5 / 4 : ℝ) • y0A)) := by
    rw [show xSeq = fun j ↦ alphaA j • y0A from funext fun j ↦ (hinv j).1]
    exact hlim_alpha.smul tendsto_const_nhds
  have hlim_y : Tendsto ySeq atTop (𝓝 y0A) := by
    rw [show ySeq = fun _ ↦ y0A from funext fun j ↦ (hinv j).2.1]; exact tendsto_const_nhds
  have hne : ((5 / 4 : ℝ) • y0A) ≠ y0A := by
    intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [PiLp.smul_apply, smul_eq_mul, y0A_def, single_zero_apply_zero, mul_one] at h0
    norm_num at h0
  have hnot_box : ((5 / 4 : ℝ) • y0A) ∉ box2 := fun h ↦ by
    have h0 := (mem_box2_iff.1 h 0).2
    simp only [PiLp.smul_apply, smul_eq_mul, y0A_def, single_zero_apply_zero, mul_one] at h0
    norm_num at h0
  have hlim_diff : Tendsto (fun j ↦ ‖xSeq j - ySeq j‖) atTop (𝓝 (1 / 4 : ℝ)) := by
    have hnorm := (hlim_x.sub hlim_y).norm
    have hvec : (5 / 4 : ℝ) • y0A - y0A = (1 / 4 : ℝ) • y0A := by module
    have heq : ‖(5 / 4 : ℝ) • y0A - y0A‖ = (1 / 4 : ℝ) := by
      rw [hvec, norm_smul, Real.norm_eq_abs, y0A_def, norm_single_zero]; norm_num
    rwa [heq] at hnorm
  exact ⟨htraj, hrestart, hlim_x, hlim_y, hne, hnot_box, hlim_diff⟩

/-- Counterexample A directly refutes `lem:finite-restarts`, `thm:outer-original-CCM`, and
`cor:algo-convergence`: under all standing hypotheses (including bounded type-2 symmetric `box2`,
nonempty interior, `C^∞` `fA`, Assumptions 1–3, and summable `εA`, `ηA`), there exists a `PD-QN`
execution restarting at every `j ≥ 3` with `‖x^{(j)} - y^{(j)}‖ → 1/4 ≠ 0` and
`x^{(j)} → (5/4, 0) ∉ box2`. -/
theorem counterexampleA_refutes_finite_restarts_and_outer_convergence :
    ∃ (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (LInner : ℕ → ℕ → Finset (Fin 2)) (termStep : ℕ → ℕ)
      (y0Inner : ℕ → EuclideanSpace ℝ (Fin 2)) (restartFlag : ℕ → Bool)
      (upsilon : ℕ → ℝ),
      (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed box2 ∧ Convex ℝ box2 ∧
        IsType1Symmetric box2 ∧ IsType2Symmetric box2 ∧ (interior box2).Nonempty ∧
        ContDiff ℝ ⊤ fA ∧ (∀ x, HasGradientAt fA (gA x) x) ∧
        AssumptionHessian HId 1 1 ∧
        AssumptionGradGrowth box2 gA 10 (Real.sqrt 2) 4 1 1 20 ∧
        AssumptionPenalty ρA 20 40 1 1 10 (Real.sqrt 2) 4 ∧
        Summable εA ∧ Summable ηA ∧
        IsPDQNExecution box2 1 fA gA 2 1 20 40 (1 / 2) εA ηA HId ρA x0A y0A
          xSeq ySeq xInner yInner LInner termStep y0Inner restartFlag upsilon ∧
        (¬ ∃ N : ℕ, ∀ j, N ≤ j → restartFlag j = false) ∧
        (¬ Tendsto (fun j ↦ ‖xSeq j - ySeq j‖) atTop (𝓝 (0 : ℝ))) ∧
        (∃ xStar yStar : EuclideanSpace ℝ (Fin 2),
          Tendsto xSeq atTop (𝓝 xStar) ∧ Tendsto ySeq atTop (𝓝 yStar) ∧
          xStar ≠ yStar ∧ xStar ∉ box2) := by
  obtain ⟨xSeq, ySeq, xInner, yInner, LInner, termStep, y0Inner, restartFlag, upsilon, _,
    hexec, _⟩ := exists_isPDQNExecution_A
  obtain ⟨_, hrestart, hlim_x, hlim_y, hne, hnot_box, hlim_diff⟩ :=
    pdqnExecution_A_universal hexec
  have hsym2 := isType2Symmetric_box2
  refine ⟨xSeq, ySeq, xInner, yInner, LInner, termStep, y0Inner, restartFlag, upsilon,
    by norm_num, by norm_num, hsym2.1.1, hsym2.1.2.1, hsym2.1, hsym2, interior_nonempty_box2,
    contDiff_fA, hasGradientAt_fA, assumptionHessian_HId, assumptionGradGrowth_A,
    assumptionPenalty_A, summable_half_pow_shift 1, summable_half_pow_shift 1, hexec, ?_, ?_,
    ⟨(5 / 4 : ℝ) • y0A, y0A, hlim_x, hlim_y, hne, hnot_box⟩⟩
  · rintro ⟨N, hN⟩
    have hfalse := hN (max N 3) (le_max_left _ _)
    have htrue := hrestart (max N 3) (le_max_right _ _)
    rw [hfalse] at htrue; contradiction
  · intro hlim0; have heq := tendsto_nhds_unique hlim_diff hlim0; norm_num at heq

end CounterexampleA

/-! ### Counterexample B: Zero Restarts, Oscillation, and Non-Stationary Accumulation Points -/

section CounterexampleB

/-- Objective `f_B(x) = ‖x‖^2` for Counterexample B. -/
noncomputable def fB (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2
/-- Definitional unfolding of `fB`. -/
theorem fB_def : fB = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 := by rfl
/-- Evaluation of `fB`. -/
@[simp] theorem fB_apply (x : EuclideanSpace ℝ (Fin 2)) : fB x = ‖x‖ ^ 2 := by rfl

/-- Gradient `g_B(x) = 2 • x` for Counterexample B. -/
def gB (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • x
/-- Definitional unfolding of `gB`. -/
theorem gB_def : gB = fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x := by rfl
/-- Evaluation of `gB`. -/
@[simp] theorem gB_apply (x : EuclideanSpace ℝ (Fin 2)) : gB x = (2 : ℝ) • x := by rfl

/-- Penalty sequence `ρ_B(0) = 201`, `ρ_B(j) = 202` (`j ≥ 1`) for Counterexample B. -/
def ρB (j : ℕ) : ℝ := if j = 0 then (201 : ℝ) else 202
/-- Definitional unfolding of `ρB`. -/
theorem ρB_def : ρB = fun j : ℕ ↦ if j = 0 then (201 : ℝ) else 202 := by rfl
/-- Initial penalty `ρ_B(0) = 201`. -/
@[simp] theorem ρB_zero : ρB 0 = 201 := by rfl
/-- Subsequent penalties `ρ_B(j + 1) = 202`. -/
@[simp] theorem ρB_succ (j : ℕ) : ρB (j + 1) = 202 := by rfl

/-- Inner stopping tolerance `ε_B(j) = 2^(-j - 3)` for Counterexample B. -/
noncomputable def εB (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ) - 3)
/-- Definitional unfolding of `εB`. -/
theorem εB_def : εB = fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - 3) := by rfl
/-- Evaluation of `εB`. -/
@[simp] theorem εB_apply (j : ℕ) : εB j = (2 : ℝ) ^ (-(j : ℤ) - 3) := by rfl

/-- Agreement tolerance `η_B(j) = 2^(-j - 1)` for Counterexample B. -/
noncomputable def ηB (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ) - 1)
/-- Definitional unfolding of `ηB`. -/
theorem ηB_def : ηB = fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ) - 1) := by rfl
/-- Evaluation of `ηB`. -/
@[simp] theorem ηB_apply (j : ℕ) : ηB j = (2 : ℝ) ^ (-(j : ℤ) - 1) := by rfl

/-- Initial primal point `x_0^B = (1, 0)` for Counterexample B. -/
noncomputable def x0B : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
/-- Definitional unfolding of `x0B`. -/
theorem x0B_def : x0B = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Initial dual/sparse point `y_0^B = x_0^B = (1, 0)` for Counterexample B. -/
noncomputable def y0B : EuclideanSpace ℝ (Fin 2) := x0B
/-- Definitional unfolding of `y0B`. -/
theorem y0B_def : y0B = x0B := by rfl

/-- Exact gradient relation `∇f_B(x) = g_B(x) = 2 • x`. -/
theorem hasGradientAt_fB (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt fB (gB x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt fB ((2 : ℕ) • innerSL ℝ x) x := by
    rw [fB_def]; exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hgrad : (2 : ℕ) • innerSL ℝ x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gB x) := by
    ext v
    change (2 : ℕ) • ⟪x, v⟫_ℝ = ⟪gB x, v⟫_ℝ
    rw [gB_apply, real_inner_smul_left, nsmul_eq_mul]; norm_num
  rwa [hgrad] at hf

/-- `f_B` is infinitely differentiable (`C^∞`). -/
theorem contDiff_fB : ContDiff ℝ ⊤ fB := by
  have heq : fB = fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, x⟫_ℝ := by
    ext x; rw [fB_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma barKappa_B_le : barKappa 1 6 200 (Real.sqrt 2) ≤ 206 / 201 := by
  have h := barKappa_le_of_rhomin (ρmin := 200) (γ := 6) (by norm_num) (by norm_num)
  linarith [h, show max (1 : ℝ) ((200 + 6) / (1 + 200)) = 206 / 201 by norm_num]

/-- Counterexample B satisfies `AssumptionGradGrowth` with `γ = 6`, `ζ = √2`, `c = 2`. -/
theorem assumptionGradGrowth_B :
    AssumptionGradGrowth box2 gB 6 (Real.sqrt 2) 2 1 1 200 := by
  rw [assumptionGradGrowth_def]
  have hcont : Continuous gB := by
    rw [gB_def]
    exact (continuous_const (y := (2 : ℝ))).smul
      (continuous_id : Continuous (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
  refine ⟨⟨isType1Symmetric_box2, Or.inr isType2Symmetric_box2⟩, hcont, by norm_num, by norm_num,
    Or.inl ⟨bddAbove_norm_box2, fun x hx ↦ norm_le_sqrt_two_of_mem_box2 hx,
      fun _ ↦ exists_norm_eq_sqrt_two_box2⟩,
    fun x hx ↦ ?_, fun x _ ↦ ?_, ?_⟩
  · rw [gB_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h4 : 4 * Real.sqrt 2 ≤ 6 :=
      le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
    linarith
  · rw [gB_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_nonneg x]
  · rw [barTheta_def]; linarith [barKappa_B_le]

/-- Counterexample B satisfies `AssumptionPenalty` with `ρmin = 200`, `ρmax = 202`. -/
theorem assumptionPenalty_B :
    AssumptionPenalty ρB 200 202 1 1 6 (Real.sqrt 2) 2 := by
  rw [assumptionPenalty_def]
  have htheta : barTheta 1 1 6 200 = 7 / 201 := by rw [barTheta_def]; norm_num
  refine ⟨by norm_num, by norm_num, fun j ↦ ?_, by norm_num, ?_, ?_, ?_⟩
  · cases j with | zero => rw [ρB_zero]; norm_num | succ _ => rw [ρB_succ]; norm_num
  · rw [htheta]; norm_num
  · rw [htheta]; linarith [barKappa_B_le]
  · rw [tildeTheta_def, htheta]; linarith [barKappa_B_le]

private lemma exists_inner_stop (ρ c ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ ℓ : ℕ, 2 * (ρ / (ρ + 1)) ^ ℓ * c ≤ ε := by
  have hnonneg : 0 ≤ ρ / (ρ + 1) := by positivity
  have hlt1 : ρ / (ρ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hlim : Tendsto (fun ℓ : ℕ ↦ 2 * (ρ / (ρ + 1)) ^ ℓ * c) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt1).const_mul (2 : ℝ)
    simpa [mul_assoc] using h0.mul_const c
  exact (hlim.eventually (ge_mem_nhds hε)).exists

private noncomputable def innerStopB (ρ c ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) : ℕ := by
  classical
  exact Nat.find (exists_inner_stop ρ c ε hρ hε)

private lemma innerStopB_spec (ρ c ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    2 * (ρ / (ρ + 1)) ^ innerStopB ρ c ε hρ hε * c ≤ ε := by
  classical
  exact Nat.find_spec (exists_inner_stop ρ c ε hρ hε)

private lemma innerStopB_min (ρ c ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) {ℓ : ℕ}
    (hℓ : ℓ < innerStopB ρ c ε hρ hε) :
    ε < 2 * (ρ / (ρ + 1)) ^ ℓ * c := by
  classical
  exact lt_of_not_ge (Nat.find_min (exists_inner_stop ρ c ε hρ hε) hℓ)

private lemma rhoB_pos (j : ℕ) : 0 < ρB j := by
  cases j with | zero => rw [ρB_zero]; norm_num | succ _ => rw [ρB_succ]; norm_num

private lemma epsB_pos (j : ℕ) : 0 < εB j := by rw [εB_apply]; positivity

private noncomputable def cSeqB : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
    let ℓ := innerStopB (ρB j) (cSeqB j) (εB j) (rhoB_pos j) (epsB_pos j)
    (1 - 2 * (ρB j / (ρB j + 1)) ^ ℓ) * cSeqB j

private noncomputable def termStepB : ℕ → ℕ
  | 0 => 1
  | j + 1 => innerStopB (ρB j) (cSeqB j) (εB j) (rhoB_pos j) (epsB_pos j)

private lemma cSeqB_lower_and_term (j : ℕ) :
    3 / 4 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j ≤ cSeqB j ∧
      1 ≤ termStepB (j + 1) ∧ cSeqB (j + 1) < cSeqB j := by
  induction j with
  | zero =>
    have hc0 : cSeqB 0 = 1 := rfl
    have hterm : 1 ≤ termStepB 1 := by
      rw [Nat.one_le_iff_ne_zero]; intro hzero
      have hspec := innerStopB_spec (ρB 0) (cSeqB 0) (εB 0) (rhoB_pos 0) (epsB_pos 0)
      change 2 * (ρB 0 / (ρB 0 + 1)) ^ termStepB 1 * cSeqB 0 ≤ εB 0 at hspec
      rw [hzero, hc0, εB_apply] at hspec; norm_num at hspec
    have hpow_pos : 0 < (ρB 0 / (ρB 0 + 1)) ^ termStepB 1 :=
      pow_pos (div_pos (rhoB_pos 0) (by linarith [rhoB_pos 0])) _
    have hsucc_lt : cSeqB 1 < cSeqB 0 := by
      change (1 - 2 * (ρB 0 / (ρB 0 + 1)) ^ termStepB 1) * cSeqB 0 < cSeqB 0
      rw [hc0, mul_one]; linarith
    exact ⟨by rw [hc0]; norm_num, hterm, hsucc_lt⟩
  | succ k ih =>
    rcases ih with ⟨hk_lo, _, _⟩
    have hspec_k := innerStopB_spec (ρB k) (cSeqB k) (εB k) (rhoB_pos k) (epsB_pos k)
    have heps_k : εB k = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [εB_apply, show (-(k : ℤ) - 3 : ℤ) = -3 + -(k : ℤ) by ring, zpow_add₀ (by norm_num)]
      simp only [zpow_neg, zpow_natCast, one_div, inv_pow]; norm_num
    have hc_succ_ge : cSeqB k - εB k ≤ cSeqB (k + 1) := by
      change cSeqB k - εB k ≤ (1 - 2 * (ρB k / (ρB k + 1)) ^
        innerStopB (ρB k) (cSeqB k) (εB k) (rhoB_pos k) (epsB_pos k)) * cSeqB k
      linarith
    have hlo_succ : 3 / 4 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤ cSeqB (k + 1) := by
      have hp : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      linarith
    have hc_pos : (3 / 4 : ℝ) ≤ cSeqB (k + 1) := by
      linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) by positivity]
    have heps_succ_le : εB (k + 1) ≤ 1 / 8 := by
      rw [εB_apply]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega : -((k + 1 : ℕ) : ℤ) - 3 ≤ -3)).trans_eq
        (by norm_num)
    have hterm_succ : 1 ≤ termStepB (k + 2) := by
      rw [Nat.one_le_iff_ne_zero]; intro hzero
      have hspec := innerStopB_spec (ρB (k + 1)) (cSeqB (k + 1)) (εB (k + 1))
        (rhoB_pos (k + 1)) (epsB_pos (k + 1))
      change 2 * (ρB (k + 1) / (ρB (k + 1) + 1)) ^ termStepB (k + 2) * cSeqB (k + 1) ≤
        εB (k + 1) at hspec
      rw [hzero, pow_zero, mul_one] at hspec; linarith
    have hpow_pos : 0 < (ρB (k + 1) / (ρB (k + 1) + 1)) ^ termStepB (k + 2) :=
      pow_pos (div_pos (rhoB_pos (k + 1)) (by linarith [rhoB_pos (k + 1)])) _
    have hsucc_lt : cSeqB (k + 2) < cSeqB (k + 1) := by
      change (1 - 2 * (ρB (k + 1) / (ρB (k + 1) + 1)) ^ termStepB (k + 2)) * cSeqB (k + 1) <
        cSeqB (k + 1)
      have hdec : 0 < 2 * (ρB (k + 1) / (ρB (k + 1) + 1)) ^ termStepB (k + 2) * cSeqB (k + 1) :=
        by positivity
      linarith
    exact ⟨hlo_succ, hterm_succ, hsucc_lt⟩

private lemma cSeqB_strictAnti : StrictAnti cSeqB :=
  strictAnti_nat_of_succ_lt fun j ↦ (cSeqB_lower_and_term j).2.2

private lemma cSeqB_ge_three_fourths (j : ℕ) : (3 / 4 : ℝ) ≤ cSeqB j := by
  linarith [(cSeqB_lower_and_term j).1,
    show (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j by positivity]

private lemma cSeqB_le_one (j : ℕ) : cSeqB j ≤ 1 := by
  simpa [show cSeqB 0 = 1 from rfl] using cSeqB_strictAnti.antitone (Nat.zero_le j)

private lemma two_mul_ratio_ne_one (j ℓ : ℕ) : 2 * (ρB j / (ρB j + 1)) ^ ℓ ≠ 1 := by
  intro heq
  cases j with
  | zero =>
    rw [ρB_zero] at heq
    have hnat : 2 * 201 ^ ℓ = 202 ^ ℓ := by
      have hpos : (0 : ℝ) < (201 + 1 : ℝ) ^ ℓ := by positivity
      rw [div_pow, mul_div_assoc', div_eq_iff hpos.ne', one_mul] at heq
      norm_num at heq; exact_mod_cast heq
    rcases ℓ with _ | _ | k
    · norm_num at hnat
    · norm_num at hnat
    · have hmod1 : 201 ^ (k + 2) % 4 = 1 := by rw [Nat.pow_mod]; norm_num
      have hdiv : 202 ^ (k + 2) = 4 * (101 * 101 * 202 ^ k) := by ring
      have hmod := congr_arg (· % 4) hnat
      rw [Nat.mul_mod, hmod1, hdiv, Nat.mul_mod_right] at hmod; norm_num at hmod
  | succ _ =>
    rw [ρB_succ] at heq
    have hnat : 2 * 202 ^ ℓ = 203 ^ ℓ := by
      have hpos : (0 : ℝ) < (202 + 1 : ℝ) ^ ℓ := by positivity
      rw [div_pow, mul_div_assoc', div_eq_iff hpos.ne', one_mul] at heq
      norm_num at heq; exact_mod_cast heq
    have hmod : 203 ^ ℓ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    omega

private lemma rhoB_rec {j : ℕ} (hj : 1 ≤ j) : ρB j = max 200 (min (2 * ρB (j - 1)) 202) := by
  rcases j with _ | _ | _ <;> simp_all [ρB_zero, ρB_succ] <;> norm_num

private noncomputable def innerCoeffB (j ℓ : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (-1 + 2 * (ρB j / (ρB j + 1)) ^ ℓ) * cSeqB j

private lemma innerCoeffB_zero (j : ℕ) : innerCoeffB j 0 = (-1 : ℝ) ^ j * cSeqB j := by
  dsimp [innerCoeffB]; rw [pow_zero]; ring

private lemma innerCoeffB_termStep (j : ℕ) :
    innerCoeffB j (termStepB (j + 1)) = (-1 : ℝ) ^ (j + 1) * cSeqB (j + 1) := by
  dsimp [innerCoeffB, termStepB, cSeqB]; rw [pow_succ]; ring

private lemma innerCoeffB_ne_zero (j ℓ : ℕ) : innerCoeffB j ℓ ≠ 0 := by
  dsimp [innerCoeffB]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (fun h ↦ two_mul_ratio_ne_one j ℓ (by linarith)))
    (by linarith [cSeqB_ge_three_fourths j])

private lemma abs_innerCoeffB_le_one (j ℓ : ℕ) : |innerCoeffB j ℓ| ≤ 1 := by
  dsimp [innerCoeffB]
  have hρ_nonneg : 0 ≤ ρB j / (ρB j + 1) := by positivity [rhoB_pos j]
  have hρ_le1 : ρB j / (ρB j + 1) ≤ 1 := by rw [div_le_one (by linarith [rhoB_pos j])]; linarith
  have hpow_le1 : (ρB j / (ρB j + 1)) ^ ℓ ≤ 1 := pow_le_one₀ hρ_nonneg hρ_le1
  have habs_mid : |-1 + 2 * (ρB j / (ρB j + 1)) ^ ℓ| ≤ 1 :=
    abs_le.2 ⟨by linarith [pow_nonneg hρ_nonneg ℓ], by linarith⟩
  have hc_pos : 0 ≤ cSeqB j := by linarith [cSeqB_ge_three_fourths j]
  have hc_abs : |cSeqB j| = cSeqB j := abs_of_nonneg hc_pos
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hc_abs]
  calc |-1 + 2 * (ρB j / (ρB j + 1)) ^ ℓ| * cSeqB j
      ≤ 1 * cSeqB j := mul_le_mul_of_nonneg_right habs_mid hc_pos
    _ ≤ 1 := by linarith [cSeqB_le_one j]

private lemma gradX_innerB_prev (j ℓ : ℕ) :
    gradXpdqnModel gB (ContinuousLinearMap.id ℝ _) (ρB j) (((-1 : ℝ) ^ j * cSeqB j) • x0B)
      (innerCoeffB j (ℓ + 1) • x0B) (innerCoeffB j ℓ • x0B) = 0 := by
  rw [gradXpdqnModel_def, ContinuousLinearMap.id_apply, gB_apply, x0B_def]
  have hid : (2 : ℝ) • (((-1 : ℝ) ^ j * cSeqB j) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (innerCoeffB j (ℓ + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        ((-1 : ℝ) ^ j * cSeqB j) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ρB j • (innerCoeffB j (ℓ + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        innerCoeffB j ℓ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      ((1 + ρB j) * innerCoeffB j (ℓ + 1) + (-1 : ℝ) ^ j * cSeqB j -
        ρB j * innerCoeffB j ℓ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by module
  rw [hid]
  have hρ_ne : ρB j + 1 ≠ 0 := by linarith [rhoB_pos j]
  have hcoef : (1 + ρB j) * innerCoeffB j (ℓ + 1) + (-1 : ℝ) ^ j * cSeqB j -
      ρB j * innerCoeffB j ℓ = 0 := by
    dsimp [innerCoeffB]; rw [pow_succ]; field_simp; ring
  rw [hcoef, zero_smul]

private lemma gradX_innerB_curr (j ℓ : ℕ) :
    gradXpdqnModel gB (ContinuousLinearMap.id ℝ _) (ρB j) (((-1 : ℝ) ^ j * cSeqB j) • x0B)
      (innerCoeffB j ℓ • x0B) (innerCoeffB j ℓ • x0B) =
      ((-1 : ℝ) ^ j * (2 * (ρB j / (ρB j + 1)) ^ ℓ * cSeqB j)) • x0B := by
  rw [gradXpdqnModel_def, ContinuousLinearMap.id_apply, gB_apply, sub_self, smul_zero, add_zero]
  have hid : (2 : ℝ) • (((-1 : ℝ) ^ j * cSeqB j) • x0B) +
      (innerCoeffB j ℓ • x0B - ((-1 : ℝ) ^ j * cSeqB j) • x0B) =
      ((-1 : ℝ) ^ j * cSeqB j + innerCoeffB j ℓ) • x0B := by module
  rw [hid]; congr 1; dsimp [innerCoeffB]; ring

private noncomputable def xSeqB (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((-1 : ℝ) ^ j * cSeqB j) • x0B

private lemma xSeqB_def (j : ℕ) : xSeqB j = ((-1 : ℝ) ^ j * cSeqB j) • x0B := by rfl

private noncomputable def cLimB : ℝ := ⨅ j, cSeqB j

private lemma tendsto_two_mul_atTop : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun _ hk ↦ by omega⟩

private lemma tendsto_two_mul_add_one_atTop : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun _ hk ↦ by omega⟩

private lemma normalCones_near_B_limit {xStar : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hc_lo : 3 / 4 ≤ c) (hc_hi : c < 1) (hx_abs : |xStar 0| = c) (hx1 : xStar 1 = 0) :
    ∃ r0 > (0 : ℝ),
      (∀ z ∈ Metric.ball xStar r0, VariationalAnalysis.innerFrechetNormalCone box2 z = {0}) ∧
      (∀ z ∈ Metric.ball xStar r0, ∀ γ,
        γ ∈ VariationalAnalysis.innerFrechetNormalCone (cardinalitySet 2 1) z → γ 0 = 0) := by
  let r0 : ℝ := min ((1 - c) / 2) (c / 2)
  have hr0 : 0 < r0 := lt_min (by linarith) (by linarith)
  have hball_box : ∀ z ∈ Metric.ball xStar r0, box2 ∈ 𝓝 z := fun z hz ↦ by
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) fun w hw i ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hcoord (k : Fin 2) : |w k - xStar k| < r0 := by
      have hle := PiLp.norm_apply_le (w - xStar) k
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hle; exact hle.trans_lt hw
    have hr0_1 : r0 ≤ (1 - c) / 2 := min_le_left _ _
    have hmem0 : w 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      have h0 : |w 0| ≤ |xStar 0| + |w 0 - xStar 0| := by
        simpa [sub_add_cancel] using abs_add_le (xStar 0) (w 0 - xStar 0)
      rw [hx_abs] at h0; exact abs_le.1 (by linarith [hcoord 0])
    have hmem1 : w 1 ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 := hcoord 1; rw [hx1, sub_zero] at h1; exact abs_le.1 (by linarith)
    fin_cases i
    · exact hmem0
    · exact hmem1
  have hball_cone_zero : ∀ z ∈ Metric.ball xStar r0,
      VariationalAnalysis.innerFrechetNormalCone box2 z = {0} := fun z hz ↦ by
    ext v
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds (hball_box z hz),
      Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun hv ↦ innerSL_inj.1 (hv.trans (map_zero _).symm), by rintro rfl; exact map_zero _⟩
  have hball_card : ∀ z ∈ Metric.ball xStar r0, z ∈ cardinalitySet 2 1 ↔ z 1 = 0 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h0 : |z 0 - xStar 0| < c / 2 := by
      have hle := PiLp.norm_apply_le (z - xStar) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
      exact hle.trans_lt (hz.trans_le (min_le_right _ _))
    have hz0_ne : z 0 ≠ 0 := fun hzero ↦ by rw [hzero, zero_sub, abs_neg, hx_abs] at h0; linarith
    constructor
    · intro hcard; by_contra hz1_ne
      have hsupp : supportSet z = Finset.univ := by
        ext i; fin_cases i <;> simp [mem_supportSet_iff, hz0_ne, hz1_ne]
      rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, hsupp, Finset.card_univ,
        Fintype.card_fin] at hcard; omega
    · intro hz1
      have hsupp : supportSet z ⊆ {0} := fun i hi ↦ by
        fin_cases i
        · exact Finset.mem_singleton_self 0
        · rw [mem_supportSet_iff] at hi; exact absurd hz1 hi
      rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
      exact (Finset.card_le_card hsupp).trans_eq (Finset.card_singleton 0)
  refine ⟨r0, hr0, hball_cone_zero, fun z hz γ hγ ↦ ?_⟩
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos] at hγ
  obtain ⟨hz_card, hε_prop⟩ := hγ
  have hz1 : z 1 = 0 := (hball_card z hz).1 hz_card
  obtain ⟨δ1, hδ1, hball_sub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hz)
  have hγ_le : ∀ ε > (0 : ℝ), |γ 0| ≤ ε := fun ε hε ↦ by
    obtain ⟨δ2, hδ2, hcone⟩ := hε_prop ε hε
    let t : ℝ := (1 / 2) * min δ1 δ2
    have ht : 0 < t := by positivity
    have ht_norm : ‖t • x0B‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, x0B_def, norm_single_zero, abs_one, mul_one]
    have hlt_min : t < min δ1 δ2 := by dsimp [t]; linarith [lt_min hδ1 hδ2]
    have hy_pos_ball : z + t • x0B ∈ Metric.ball xStar r0 := hball_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ht_norm]
      exact hlt_min.trans_le (min_le_left _ _))
    have hy_neg_ball : z - t • x0B ∈ Metric.ball xStar r0 := hball_sub (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, ht_norm]
      exact hlt_min.trans_le (min_le_left _ _))
    have hpos_ineq := hcone (z + t • x0B)
      ((hball_card _ hy_pos_ball).2 (by simp [hz1, x0B_def]))
      (by rw [add_sub_cancel_left, ht_norm]; exact hlt_min.trans_le (min_le_right _ _))
    have hneg_ineq := hcone (z - t • x0B)
      ((hball_card _ hy_neg_ball).2 (by simp [hz1, x0B_def]))
      (by rw [sub_sub_cancel_left, norm_neg, ht_norm]; exact hlt_min.trans_le (min_le_right _ _))
    rw [add_sub_cancel_left, ht_norm, inner_smul_right, x0B_def,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm ε t] at hpos_ineq
    rw [sub_sub_cancel_left, norm_neg, ht_norm, inner_neg_right, inner_smul_right, x0B_def,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm ε t,
      ← mul_neg] at hneg_ineq
    have hpos_le : γ 0 ≤ ε := le_of_mul_le_mul_left hpos_ineq ht
    have hneg_le : -γ 0 ≤ ε := le_of_mul_le_mul_left hneg_ineq ht
    exact abs_le.2 ⟨by linarith, hpos_le⟩
  by_contra hne
  have hle := hγ_le (|γ 0| / 2) (div_pos (abs_pos.2 hne) (by norm_num))
  linarith [abs_pos.2 hne]

private lemma refutations_at_B_limit {xStar yStar : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hxy : xStar = yStar) (hc_lo : 3 / 4 ≤ c) (hc_hi : c < 1)
    (hx_abs : |xStar 0| = c) (hx1 : xStar 1 = 0) :
    (∀ ρStar ∈ Set.Icc (200 : ℝ) 202,
      gradXpdqnModel gB (ContinuousLinearMap.id ℝ _) ρStar xStar xStar yStar ≠ 0) ∧
    ¬ IsBasicFeasible box2 1 gB xStar ∧
    ¬ IsCCAMStationary box2 1 gB xStar ∧
    ¬ IsCCMStationary box2 1 gB xStar := by
  have hx0_ne : xStar 0 ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at hx_abs; linarith
  obtain ⟨r0, hr0, hball_cone_zero, hball_card_normal⟩ :=
    normalCones_near_B_limit hc_lo hc_hi hx_abs hx1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρStar _ hzero
    rw [← hxy, gradXpdqnModel_def, ContinuousLinearMap.id_apply, sub_self, smul_zero, add_zero,
      add_zero, gB_apply] at hzero
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0; exact hx0_ne (by linarith)
  · intro hbf; rw [isBasicFeasible_def] at hbf
    have hsupp_x : supportSet xStar = {0} := by
      ext i; fin_cases i <;> simp [mem_supportSet_iff, hx0_ne, hx1]
    have hsuper : IsSuperSupport 1 xStar {0} := by
      rw [isSuperSupport_def, hsupp_x]; exact ⟨Subset.rfl, Finset.card_singleton 0⟩
    have hineq := hbf.2 {0} hsuper 0 (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      (by rw [supportSet_zero]; exact Finset.empty_subset _)
    have hinner_val : ⟪restrictGrad gB {0} xStar,
        coordRestrict {0} 0 - coordRestrict {0} xStar⟫_ℝ = -2 * (xStar 0) ^ 2 := by
      rw [PiLp.inner_apply]
      have huniv : (Finset.univ : Finset {i : Fin 2 // i ∈ ({0} : Finset (Fin 2))}) =
          {⟨0, Finset.mem_singleton_self 0⟩} := by
        ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.1 hi
      rw [huniv, Finset.sum_singleton, PiLp.sub_apply, coordRestrict_apply, coordRestrict_apply,
        restrictGrad_apply, gB_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        RCLike.inner_apply, conj_trivial]; ring
    rw [hinner_val] at hineq; linarith [sq_pos_of_ne_zero hx0_ne]
  · intro hccam; rw [isCCAMStationary_def] at hccam
    rcases hccam with ⟨_, xk, uk, gk, _, hxk_lim, huk, hgk, hsum_lim⟩
    have hev : ∀ᶠ k in atTop, xk k ∈ Metric.ball xStar r0 :=
      hxk_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
    have hsum0 : Tendsto (fun k ↦ (gB (xk k) + uk k + gk k) 0) atTop (𝓝 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hsum_lim
    have h2x0 : Tendsto (fun k ↦ 2 * xk k 0) atTop (𝓝 (2 * xStar 0)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp
        hxk_lim).const_mul 2
    have hev_eq : ∀ᶠ k in atTop, (gB (xk k) + uk k + gk k) 0 = 2 * xk k 0 := by
      filter_upwards [hev] with k hk
      have huk0 : uk k = 0 := by
        have hmem := huk k; rw [hball_cone_zero _ hk, Set.mem_singleton_iff] at hmem; exact hmem
      simp [gB_apply, huk0, hball_card_normal _ hk _ (hgk k)]
    exact hx0_ne (by linarith [tendsto_nhds_unique h2x0 (hsum0.congr' hev_eq)])
  · intro hccm; rw [isCCMStationary_def] at hccm
    rcases hccm with ⟨_, u, hu, γ, hγ, hsum⟩
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hu hγ
    rcases hu with ⟨uk, wk, _, huk_lim, hwk_lim, hwk⟩
    rcases hγ with ⟨zk, ηk, _, hzk_lim, hηk_lim, hηk⟩
    have hev_u : ∀ᶠ k in atTop, wk k = 0 := by
      filter_upwards [huk_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))]
        with k hk
      have hmem := hwk k; rw [hball_cone_zero _ hk, Set.mem_singleton_iff] at hmem; exact hmem
    have hu0 : u = 0 :=
      tendsto_nhds_unique hwk_lim (tendsto_const_nhds.congr' (hev_u.mono fun _ hk ↦ hk.symm))
    have hη0_lim : Tendsto (fun k ↦ ηk k 0) atTop (𝓝 (γ 0)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hηk_lim
    have hev_γ : ∀ᶠ k in atTop, ηk k 0 = 0 := by
      filter_upwards [hzk_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))]
        with k hk
      exact hball_card_normal _ hk _ (hηk k)
    have hγ0 : γ 0 = 0 :=
      tendsto_nhds_unique hη0_lim (tendsto_const_nhds.congr' (hev_γ.mono fun _ hk ↦ hk.symm))
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    simp only [PiLp.add_apply, gB_apply, PiLp.smul_apply, smul_eq_mul, hu0, PiLp.zero_apply,
      add_zero, hγ0] at h0
    exact hx0_ne (by linarith)

private lemma exists_isPDQNExecution_B_aux :
    ∃ (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (LInner : ℕ → ℕ → Finset (Fin 2))
      (y0Inner : ℕ → EuclideanSpace ℝ (Fin 2)) (restartFlag : ℕ → Bool)
      (upsilon : ℕ → ℝ),
      IsPDQNExecution box2 1 fB gB 2 1 200 202 (1 / 2) εB ηB HId ρB x0B y0B
        xSeqB xSeqB xInner yInner LInner termStepB y0Inner restartFlag upsilon ∧
        (∀ j, 1 ≤ j → restartFlag j = false) := by
  let xInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun j ℓ ↦ innerCoeffB j ℓ • x0B
  let LInner : ℕ → ℕ → Finset (Fin 2) := fun _ _ ↦ {0}
  let y0Inner : ℕ → EuclideanSpace ℝ (Fin 2) := xSeqB
  let restartFlag : ℕ → Bool := fun _ ↦ false
  let mStar (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
    (1 / (1 + ρB j)) • (xSeqB j + ρB j • xSeqB j - gB (xSeqB j))
  let mVal (j : ℕ) : ℝ := pdqnModel gB (HId j) (ρB j) (xSeqB j) (mStar j) (xSeqB j)
  let upsilon : ℕ → ℝ := Nat.rec
    (max (fB x0B) (max (mVal 0) 1))
    (fun k prev ↦ max prev (max (fB (xSeqB (k + 1))) (mVal (k + 1))))
  have hx0_eq : xSeqB 0 = x0B := by
    rw [xSeqB_def, pow_zero, one_mul, show cSeqB 0 = 1 from rfl, one_smul]
  have hy0_mem : y0B ∈ box2 ∩ cardinalitySet 2 1 := by
    refine ⟨fun i ↦ ?_, by rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, y0B_def,
      x0B_def, supportSet_single_zero one_ne_zero, Finset.card_singleton]⟩
    rw [y0B_def, x0B_def]; fin_cases i <;> simp
  have hrho_1pos : ∀ j, 0 < 1 + ρB j := fun j ↦ by linarith [rhoB_pos j]
  have hm_grad : ∀ j, gradXpdqnModel gB (ContinuousLinearMap.id ℝ _) (ρB j) (xSeqB j) (mStar j)
      (xSeqB j) = 0 := fun j ↦
    gradXpdqnModel_id_eq_zero_formula gB (hrho_1pos j).ne' (xSeqB j) (xSeqB j)
  have hm_min : ∀ j, IsMinOn (fun x ↦ pdqnModel gB (HId j) (ρB j) (xSeqB j) x (xSeqB j))
      Set.univ (mStar j) := fun j ↦ by
    rw [HId_apply]; exact (isMinOn_pdqnModel_id_iff gB (hrho_1pos j) (hm_grad j) _).2 rfl
  have hm_nonpos : ∀ j, mVal j ≤ 0 := fun j ↦ by
    have hle := hm_min j (Set.mem_univ (xSeqB j))
    have hzero : pdqnModel gB (HId j) (ρB j) (xSeqB j) (xSeqB j) (xSeqB j) = 0 := by
      rw [HId_apply, pdqnModel_def]; simp
    exact hle.trans_eq hzero
  have hupsilon_ge1 : ∀ j, (1 : ℝ) ≤ upsilon j := fun j ↦ by
    induction j with
    | zero => exact le_max_of_le_right (le_max_right _ _)
    | succ _ ih => exact ih.trans (le_max_left _ _)
  have hnorm_grad : ∀ j ℓ,
      ‖gradXpdqnModel gB (HId j) (ρB j) (xSeqB j) (xInner j ℓ) (xInner j ℓ)‖ =
        2 * (ρB j / (ρB j + 1)) ^ ℓ * cSeqB j := fun j ℓ ↦ by
    rw [xSeqB_def]; dsimp [xInner]
    rw [HId_apply, gradX_innerB_curr, norm_smul, Real.norm_eq_abs, x0B_def, norm_single_zero,
      abs_one, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by have := rhoB_pos j; have := cSeqB_ge_three_fourths j; positivity)]
  have hu0_le : max (fB x0B) (max (pdqnModel gB (HId 0) (ρB 0) x0B (mStar 0) y0B) 1) ≤
      upsilon 0 := by
    have hm0 : pdqnModel gB (HId 0) (ρB 0) x0B (mStar 0) y0B = mVal 0 := by
      dsimp [mVal]; rw [y0B_def, hx0_eq]
    rw [hm0]; exact le_rfl
  refine ⟨xInner, xInner, LInner, y0Inner, restartFlag, upsilon, ?_, fun _ _ ↦ rfl⟩
  rw [isPDQNExecution_def]
  refine ⟨hasGradientAt_fB, by norm_num, by norm_num, by norm_num,
    by rw [ρB_zero]; norm_num, by rw [ρB_zero]; norm_num,
    antitone_half_pow_shift 3, epsB_pos, tendsto_half_pow_shift 3,
    antitone_half_pow_shift 1, fun j ↦ by rw [ηB_apply]; positivity, tendsto_half_pow_shift 1,
    by norm_num, by norm_num, hy0_mem, hx0_eq, by rw [hx0_eq, y0B_def],
    by dsimp [y0Inner]; rw [hx0_eq, y0B_def],
    ⟨mStar 0, by rw [y0B_def, ← hx0_eq]; exact hm_min 0, hu0_le,
      lt_of_lt_of_le (by norm_num) (hupsilon_ge1 0)⟩, fun j hj ↦ ?_⟩
  rcases j with _ | k
  · exact absurd rfl (Nat.pos_iff_ne_zero.1 hj)
  · simp only [Nat.add_sub_cancel]
    have hinner_ok : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ termStepB (k + 1) →
        IsPDQNInnerStep box2 1 gB (HId k) (ρB k) (xSeqB k) (xInner k (ℓ - 1))
          (xInner k ℓ) (xInner k ℓ) (LInner k ℓ) := by
      intro ℓ hℓ _
      rcases ℓ with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]; rw [HId_apply]
        have h0_val : (xInner k (m + 1)) 0 = innerCoeffB k (m + 1) := by
          change (innerCoeffB k (m + 1) • x0B) 0 = innerCoeffB k (m + 1)
          rw [PiLp.smul_apply, smul_eq_mul, x0B_def, single_zero_apply_zero, mul_one]
        have h1_val : (xInner k (m + 1)) 1 = 0 := by
          change (innerCoeffB k (m + 1) • x0B) 1 = 0
          rw [PiLp.smul_apply, smul_eq_mul, x0B_def, single_zero_apply_one, mul_zero]
        have hsupp_prev : supportSet (xInner k m) = {0} := by
          change supportSet (innerCoeffB k m • x0B) = {0}
          rw [x0B_def, smul_single_zero]; exact supportSet_single_zero (innerCoeffB_ne_zero k m)
        have hbox : xInner k (m + 1) ∈ box2 := fun i ↦ by
          fin_cases i
          · dsimp; rw [h0_val]; exact abs_le.1 (abs_innerCoeffB_le_one k (m + 1))
          · dsimp; rw [h1_val]; exact ⟨by norm_num, by norm_num⟩
        have hsupp_next : supportSet (xInner k (m + 1)) ⊆ {0} := fun i hi ↦ by
          rw [mem_supportSet_iff] at hi; fin_cases i
          · exact Finset.mem_singleton_self 0
          · exact absurd h1_val hi
        refine isPDQNInnerStep_box2_single_zero (hrho_1pos k) (rhoB_pos k).le
          (by rw [xSeqB_def]; exact gradX_innerB_prev k m) hsupp_prev hbox hsupp_next
          (fun _ _ _ ↦ by rw [sub_self, norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _)
    refine ⟨by dsimp [xInner, y0Inner]; rw [xSeqB_def, innerCoeffB_zero],
      (cSeqB_lower_and_term k).2.1, hinner_ok, fun ℓ _ hℓlt ↦ ?_, ?_, rhoB_rec hj,
      by dsimp [xInner]; rw [xSeqB_def, innerCoeffB_termStep],
      by dsimp [xInner]; rw [xSeqB_def, innerCoeffB_termStep],
      ⟨mStar (k + 1), hm_min (k + 1), ?_⟩, rfl, ⟨mStar (k + 1), hm_min (k + 1), rfl⟩⟩
    · rw [hnorm_grad]; exact innerStopB_min (ρB k) (cSeqB k) (εB k) (rhoB_pos k) (epsB_pos k) hℓlt
    · rw [hnorm_grad]; exact innerStopB_spec (ρB k) (cSeqB k) (εB k) (rhoB_pos k) (epsB_pos k)
    · constructor
      · intro hf; contradiction
      · rintro (hup | hgap)
        · linarith [hupsilon_ge1 k, hm_nonpos (k + 1)]
        · simp only [sub_self, norm_zero, mul_zero, zero_add] at hgap
          have hη : 0 < ηB (k + 1) := by rw [ηB_apply]; positivity
          linarith

/-- Existence of a zero-restart `PD-QN` execution for Counterexample B under all standing
hypotheses (`box2` type-2 symmetric with nonempty interior, `C^∞` `fB`, Assumptions 1–3, and
summable `εB`, `ηB`), together with its exact oscillating trajectory, even/odd limit points, and
refutation of model-gradient vanishing, `BF`, `CC-AM`, and `CC-M` at every accumulation point. -/
theorem exists_isPDQNExecution_B_zero_restarts :
    ∃ (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (LInner : ℕ → ℕ → Finset (Fin 2)) (termStep : ℕ → ℕ)
      (y0Inner : ℕ → EuclideanSpace ℝ (Fin 2)) (restartFlag : ℕ → Bool)
      (upsilon : ℕ → ℝ) (cSeq : ℕ → ℝ) (cLim : ℝ),
      (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed box2 ∧ Convex ℝ box2 ∧
        IsType1Symmetric box2 ∧ IsType2Symmetric box2 ∧ (interior box2).Nonempty ∧
        ContDiff ℝ ⊤ fB ∧ (∀ x, HasGradientAt fB (gB x) x) ∧
        AssumptionHessian HId 1 1 ∧
        AssumptionGradGrowth box2 gB 6 (Real.sqrt 2) 2 1 1 200 ∧
        AssumptionPenalty ρB 200 202 1 1 6 (Real.sqrt 2) 2 ∧
        Summable εB ∧ Summable ηB ∧
        IsPDQNExecution box2 1 fB gB 2 1 200 202 (1 / 2) εB ηB HId ρB x0B y0B
          xSeq ySeq xInner yInner LInner termStep y0Inner restartFlag upsilon ∧
        (∀ j, 1 ≤ j → restartFlag j = false) ∧
        (∀ j, xSeq j = ((-1 : ℝ) ^ j * cSeq j) • x0B ∧ ySeq j = xSeq j) ∧
        StrictAnti cSeq ∧ (∀ j, 3 / 4 ≤ cSeq j) ∧ cSeq 1 < 1 ∧
        3 / 4 ≤ cLim ∧ cLim ≤ cSeq 1 ∧
        Tendsto cSeq atTop (𝓝 cLim) ∧
        Tendsto (fun k ↦ (xSeq (2 * k), ySeq (2 * k))) atTop
          (𝓝 (cLim • x0B, cLim • x0B)) ∧
        Tendsto (fun k ↦ (xSeq (2 * k + 1), ySeq (2 * k + 1))) atTop
          (𝓝 ((-cLim) • x0B, (-cLim) • x0B)) ∧
        (¬ ∃ L, Tendsto xSeq atTop (𝓝 L)) ∧
        (∀ (φ : ℕ → ℕ) (xStar yStar : EuclideanSpace ℝ (Fin 2)),
          StrictMono φ → Tendsto (fun k ↦ (xSeq (φ k), ySeq (φ k))) atTop (𝓝 (xStar, yStar)) →
          xStar = yStar ∧ (xStar = cLim • x0B ∨ xStar = (-cLim) • x0B) ∧
          (∀ ρStar ∈ Set.Icc (200 : ℝ) 202,
            gradXpdqnModel gB (ContinuousLinearMap.id ℝ _) ρStar xStar xStar yStar ≠ 0) ∧
          ¬ IsBasicFeasible box2 1 gB xStar ∧
          ¬ IsCCAMStationary box2 1 gB xStar ∧
          ¬ IsCCMStationary box2 1 gB xStar) := by
  obtain ⟨xInner, yInner, LInner, y0Inner, restartFlag, upsilon, hexec, hno_restart⟩ :=
    exists_isPDQNExecution_B_aux
  have hcLim_lo : 3 / 4 ≤ cLimB := le_ciInf fun j ↦ cSeqB_ge_three_fourths j
  have hcLim_hi : cLimB ≤ cSeqB 1 :=
    ciInf_le ⟨3 / 4, by rintro _ ⟨j, rfl⟩; exact cSeqB_ge_three_fourths j⟩ 1
  have hcLim_lt1 : cLimB < 1 := lt_of_le_of_lt hcLim_hi (cSeqB_strictAnti (by norm_num : 0 < 1))
  have hcLim_tendsto : Tendsto cSeqB atTop (𝓝 cLimB) :=
    tendsto_atTop_ciInf cSeqB_strictAnti.antitone
      ⟨3 / 4, by rintro _ ⟨j, rfl⟩; exact cSeqB_ge_three_fourths j⟩
  have heven_x : Tendsto (fun k ↦ xSeqB (2 * k)) atTop (𝓝 (cLimB • x0B)) := by
    have heq : (fun k ↦ xSeqB (2 * k)) = fun k ↦ cSeqB (2 * k) • x0B := by
      ext k i; rw [xSeqB_def]; simp [pow_mul]
    rw [heq]; exact (hcLim_tendsto.comp tendsto_two_mul_atTop).smul tendsto_const_nhds
  have hodd_x : Tendsto (fun k ↦ xSeqB (2 * k + 1)) atTop (𝓝 ((-cLimB) • x0B)) := by
    have heq : (fun k ↦ xSeqB (2 * k + 1)) = fun k ↦ (-cSeqB (2 * k + 1)) • x0B := by
      ext k i; rw [xSeqB_def]; simp [pow_succ, pow_mul]
    rw [heq]; exact (hcLim_tendsto.comp tendsto_two_mul_add_one_atTop).neg.smul tendsto_const_nhds
  have hnot_conv : ¬ ∃ L, Tendsto xSeqB atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have h1 := tendsto_nhds_unique (hL.comp tendsto_two_mul_atTop) heven_x
    have h2 := tendsto_nhds_unique (hL.comp tendsto_two_mul_add_one_atTop) hodd_x
    have heq0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h1.symm.trans h2)
    simp only [PiLp.smul_apply, smul_eq_mul, x0B_def, single_zero_apply_zero, mul_one] at heq0
    linarith
  have hsym2 := isType2Symmetric_box2
  refine ⟨xSeqB, xSeqB, xInner, yInner, LInner, termStepB, y0Inner, restartFlag, upsilon,
    cSeqB, cLimB, by norm_num, by norm_num, hsym2.1.1, hsym2.1.2.1, hsym2.1, hsym2,
    interior_nonempty_box2, contDiff_fB, hasGradientAt_fB, assumptionHessian_HId,
    assumptionGradGrowth_B, assumptionPenalty_B, summable_half_pow_shift 3,
    summable_half_pow_shift 1, hexec, hno_restart, fun j ↦ ⟨xSeqB_def j, rfl⟩,
    cSeqB_strictAnti, cSeqB_ge_three_fourths, cSeqB_strictAnti (by norm_num : 0 < 1), hcLim_lo,
    hcLim_hi, hcLim_tendsto, heven_x.prodMk_nhds heven_x, hodd_x.prodMk_nhds hodd_x, hnot_conv,
    fun φ xStar yStar hφ hlim ↦ ?_⟩
  have hlim_x : Tendsto (fun k ↦ xSeqB (φ k)) atTop (𝓝 xStar) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlim_y : Tendsto (fun k ↦ xSeqB (φ k)) atTop (𝓝 yStar) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hxy : xStar = yStar := tendsto_nhds_unique hlim_x hlim_y
  have hc_sub : Tendsto (fun k ↦ cSeqB (φ k)) atTop (𝓝 cLimB) :=
    hcLim_tendsto.comp hφ.tendsto_atTop
  have hlim_0 : Tendsto (fun k ↦ xSeqB (φ k) 0) atTop (𝓝 (xStar 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hlim_x
  have hlim_1 : Tendsto (fun k ↦ xSeqB (φ k) 1) atTop (𝓝 (xStar 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hlim_x
  have hx1_zero : xStar 1 = 0 := by
    have hconst : (fun k ↦ xSeqB (φ k) 1) = fun _ ↦ (0 : ℝ) := by
      ext k; rw [xSeqB_def, PiLp.smul_apply, smul_eq_mul, x0B_def, single_zero_apply_one, mul_zero]
    rw [hconst] at hlim_1; exact tendsto_nhds_unique hlim_1 tendsto_const_nhds
  have hx0_dich : xStar 0 = cLimB ∨ xStar 0 = -cLimB := by
    by_cases hfreq : ∀ N, ∃ k, N ≤ k ∧ Even (φ k)
    · left; by_contra hne
      have hpos : 0 < |xStar 0 - cLimB| / 2 :=
        div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
      obtain ⟨N1, hN1⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim_0 _ hpos)
      obtain ⟨N2, hN2⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hc_sub _ hpos)
      obtain ⟨k, hk, ⟨m, hm⟩⟩ := hfreq (max N1 N2)
      have hx_k : xSeqB (φ k) 0 = cSeqB (φ k) := by
        rw [xSeqB_def, hm, ← two_mul, pow_mul, PiLp.smul_apply, smul_eq_mul, x0B_def,
          single_zero_apply_zero]; norm_num
      have h1 := hN1 k (le_trans (le_max_left _ _) hk)
      have h2 := hN2 k (le_trans (le_max_right _ _) hk)
      rw [Real.dist_eq, hx_k] at h1; rw [Real.dist_eq] at h2
      have htri := abs_sub_le (xStar 0) (cSeqB (φ k)) cLimB
      rw [abs_sub_comm (xStar 0) (cSeqB (φ k))] at htri; linarith
    · right; push Not at hfreq; obtain ⟨N0, hN0⟩ := hfreq
      have hev_neg : ∀ᶠ k in atTop, xSeqB (φ k) 0 = -cSeqB (φ k) := by
        refine eventually_atTop.2 ⟨N0, fun k hk ↦ ?_⟩
        obtain ⟨m, hm⟩ := hN0 k hk
        rw [xSeqB_def, hm, pow_succ, pow_mul, PiLp.smul_apply, smul_eq_mul, x0B_def,
          single_zero_apply_zero]; norm_num
      exact tendsto_nhds_unique hlim_0 (hc_sub.neg.congr' (hev_neg.mono fun _ hk ↦ hk.symm))
  have hxStar_dich : xStar = cLimB • x0B ∨ xStar = (-cLimB) • x0B := by
    rcases hx0_dich with h0 | h0
    · left; ext i; fin_cases i <;> simp [x0B_def, h0, hx1_zero]
    · right; ext i; fin_cases i <;> simp [x0B_def, h0, hx1_zero]
  have hx0_abs : |xStar 0| = cLimB := by
    rcases hx0_dich with h0 | h0 <;> simp [h0, abs_of_nonneg (by linarith : 0 ≤ cLimB)]
  obtain ⟨hgrad_ne, hbf_not, hccam_not, hccm_not⟩ :=
    refutations_at_B_limit hxy hcLim_lo hcLim_lt1 hx0_abs hx1_zero
  exact ⟨hxy, hxStar_dich, hgrad_ne, hbf_not, hccam_not, hccm_not⟩

end CounterexampleB

end Papers.arxiv_2601_12383
