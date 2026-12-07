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

import Papers.arxiv_2601_12383.PrelimsTheory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Counterexamples for Local Optimality, Unbounded Domains, and Inner/Penalty Bounds

Explicit counterexamples (with all standing and local hypotheses verified and standard Lean axioms
only) refuting the following statements in `arXiv:2601.12383v1`:

1. **Theorem `thm:locmin-CCAM`** (`PDQN.tex` lines 775-784): a closed, convex, nonnegative,
   type-1 symmetric set with nonempty interior and `CCP` (`n = 3, s = 2`) where `0` is a global
   minimizer of a linear objective over `C ∩ C_s` yet fails `CC-AM` stationarity.
2. **Unbounded-domain divergence** (`C = ℝ^2`, `n = 2, s = 1`): an explicit `PD-QN` execution
   satisfying Assumptions 1–3 (`lem:uniform-bound`, `cor:autbd`, `lem:bounded_below_quadratic`,
   `cor:BCD_boundedness`, `thm:outer-model-CCAM`) whose iterates diverge geometrically.
3. **Proposition `prop:uniform-penalty-bound`** (`PDQN.tex` lines 1473-1487): even on bounded
   type-2 symmetric `C = [-1, 1]^2` (`n = 2, s = 1`), the penalty model value exceeds `Υ` at
   both `j = 0` and `j = 1`.
4. **Theorem `thm:BCD_convergence`(ii)** (`PDQN.tex` lines 1676-1688): on bounded type-2 symmetric
   `C = [-10, 10]^2` (`n = 2, s = 1`), the inner loop converges to `(x*, y*)` where `y*` fails to
   minimize `Φ_{(ρ, z)}(x*, ·)` over `C ∩ C_s`.
5. **Non-vacuity**: joint inhabitance of `IsType1Symmetric`, `IsNonnegSet` / `IsType2Symmetric`,
   `AssumptionHessian`, `AssumptionGradGrowth`, `AssumptionPenalty`, and `IsPDQNExecution`.

## Main declarations

- `thm_locmin_CCAM_refuted`
- `lem_uniform_bound_unbounded_refuted`, `cor_autbd_unbounded_refuted`,
  `lem_bounded_below_quadratic_unbounded_refuted`, `cor_BCD_boundedness_unbounded_refuted`,
  `thm_outer_model_CCAM_unbounded_refuted`
- `prop_uniform_penalty_bound_refuted`
- `thm_BCD_convergence_ii_refuted`
- `nonvacuity_type2_bounded_joint_satisfiability`, `nonvacuity_type1_nonneg_joint_satisfiability`

## Source correspondence

Refutes `thm:locmin-CCAM` (`PDQN.tex:775`), `lem:uniform-bound` (`PDQN.tex:1282`), `cor:autbd`
(`PDQN.tex:1413`), `prop:uniform-penalty-bound` (`PDQN.tex:1473`), `lem:bounded_below_quadratic`
(`PDQN.tex:1544`), `cor:BCD_boundedness` (`PDQN.tex:1652`), `thm:BCD_convergence`(ii)
(`PDQN.tex:1676`), and `thm:outer-model-CCAM` (`PDQN.tex:1748`, unbounded case) of `PDQN.tex`.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace Papers.arxiv_2601_12383

/-! ### Shared Euclidean, Quadratic, and Box Helpers -/

section Helpers

private lemma isType1Symmetric_coordBox {n : ℕ} (a b : ℝ) :
    IsType1Symmetric {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a ≤ x i ∧ x i ≤ b} := by
  rw [isType1Symmetric_def]
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a ≤ x i ∧ x i ≤ b} := by
    rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a ≤ x i ∧ x i ≤ b} =
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | a ≤ x i ∧ x i ≤ b} from by ext x; simp]
    refine isClosed_iInter fun i ↦ ?_
    have hc := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hcvx : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a ≤ x i ∧ x i ≤ b} := by
    intro x hx y hy u v hu hv huv i
    have hxi := hx i; have hyi := hy i
    have ha : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
    have hb : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
    rw [show (u • x + v • y) i = u * x i + v * y i from rfl]
    exact ⟨by nlinarith only [hu, hv, ha, hxi.1, hyi.1],
      by nlinarith only [hu, hv, hb, hxi.2, hyi.2]⟩
  exact ⟨hcl, hcvx, fun x π hx i ↦ by rw [permuteVec_apply]; exact hx (π i)⟩

private lemma isType2Symmetric_symCoordBox {n : ℕ} (M : ℝ) :
    IsType2Symmetric {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, -M ≤ x i ∧ x i ≤ M} := by
  rw [isType2Symmetric_def]
  refine ⟨isType1Symmetric_coordBox (-M) M, fun x σ hσ hx i ↦ ?_⟩
  rw [signFlipVec_apply]
  rcases hσ i with h1 | h1 <;> rw [h1] <;> have hxi := hx i <;> constructor <;> linarith

private lemma interior_nonempty_symCoordBox {n : ℕ} {M : ℝ} (hM : 0 < M) :
    (interior {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, -M ≤ x i ∧ x i ≤ M}).Nonempty := by
  refine ⟨0, mem_interior.2 ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) M, fun x hx i ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hM⟩⟩
  have hlt : ‖x‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact abs_le.1 (hi.trans hlt.le)

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_le_sqrt_two_mul_coordBox {M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ i : Fin 2, -M ≤ x i ∧ x i ≤ M) :
    ‖x‖ ≤ M * Real.sqrt 2 := by
  have h0 : x 0 ^ 2 ≤ M ^ 2 := by nlinarith only [(hx 0).1, (hx 0).2]
  have h1 : x 1 ^ 2 ≤ M ^ 2 := by nlinarith only [(hx 1).1, (hx 1).2]
  have hsq : ‖x‖ ^ 2 ≤ (M * Real.sqrt 2) ^ 2 := by
    rw [norm_sq_fin2, mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma symCoordBox_radius {M : ℝ} (hM : 0 ≤ M) :
    let C := {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, -M ≤ x i ∧ x i ≤ M}
    BddAbove (norm '' C) ∧ (∀ x ∈ C, ‖x‖ ≤ M * Real.sqrt 2) ∧
      (∃ x ∈ C, ‖x‖ = M * Real.sqrt 2) := by
  intro C
  have hle : ∀ x ∈ C, ‖x‖ ≤ M * Real.sqrt 2 := fun x hx ↦ norm_le_sqrt_two_mul_coordBox hM hx
  refine ⟨⟨M * Real.sqrt 2, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩, hle,
    ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ M), fun _ ↦ ⟨by linarith, le_rfl⟩, ?_⟩⟩
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ M)‖ ^ 2 = (M * Real.sqrt 2) ^ 2 := by
    rw [norm_sq_fin2, mul_pow, Real.sq_sqrt (by norm_num)]; dsimp; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private lemma norm_smul_single {n : ℕ} (i : Fin n) (a : ℝ) :
    ‖a • EuclideanSpace.single i (1 : ℝ)‖ = |a| := by
  rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.orthonormal_single.norm_eq_one i, mul_one]

private lemma supportSet_smul_single_zero_fin2 {a : ℝ} (ha : a ≠ 0) :
    supportSet (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = {0} := by
  ext i; rw [mem_supportSet_iff, Finset.mem_singleton]
  fin_cases i <;> simp [ha]

private lemma supportSet_smul_single_zero_subset (a : ℝ) :
    supportSet (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ⊆ ({0} : Finset (Fin 2)) := by
  intro i hi; rw [mem_supportSet_iff] at hi; rw [Finset.mem_singleton]
  fin_cases i
  · rfl
  · exact absurd (by simp : (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0) hi

private lemma apply_one_eq_zero_of_subset_zero {y : EuclideanSpace ℝ (Fin 2)}
    (hsub : supportSet y ⊆ ({0} : Finset (Fin 2))) : y 1 = 0 := by
  by_contra hne
  have h1 := hsub (mem_supportSet_iff.2 hne)
  rw [Finset.mem_singleton] at h1; exact absurd h1 (by decide)

private lemma mem_cardinalitySet_smul_single_fin2 (i : Fin 2) (a : ℝ) :
    a • EuclideanSpace.single i (1 : ℝ) ∈ cardinalitySet 2 1 := by
  rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
  have hsub : supportSet (a • EuclideanSpace.single i (1 : ℝ)) ⊆ {i} := fun j hj ↦ by
    rw [mem_supportSet_iff] at hj; rw [Finset.mem_singleton]
    by_contra hji; exact hj (by simp [hji])
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma pdqnModel_id_sub_eq {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (z x0 x y : EuclideanSpace ℝ (Fin n)) :
    pdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ρ z x y -
      pdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ρ z x0 y =
      ⟪x - x0, gradXpdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        ρ z x0 y⟫_ℝ + ((1 + ρ) / 2 : ℝ) * ‖x - x0‖ ^ 2 := by
  rw [pdqnModel_def, pdqnModel_def, gradXpdqnModel_def]; simp only [ContinuousLinearMap.id_apply]
  set d := x - x0
  have hx : x - z = (x0 - z) + d := by dsimp [d]; abel
  have hxy : x - y = (x0 - y) + d := by dsimp [d]; abel
  rw [hx, hxy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, inner_add_left,
    norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_comm (x0 - z) d, real_inner_comm (x0 - y) d]
  ring

private lemma isMinOn_pdqnModel_id_of_gradX_eq_zero {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : -1 ≤ ρ)
    (z x0 y : EuclideanSpace ℝ (Fin n))
    (hgrad : gradXpdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      ρ z x0 y = 0) :
    IsMinOn (fun x ↦ pdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      ρ z x y) Set.univ x0 := fun x _ ↦ by
  have hdiff := pdqnModel_id_sub_eq g ρ z x0 x y
  rw [hgrad, inner_zero_right, zero_add] at hdiff
  exact sub_nonneg.1 (hdiff ▸ mul_nonneg (div_nonneg (by linarith) (by norm_num)) (sq_nonneg _))

private lemma exists_isMinOn_pdqnModel_id
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {ρ : ℝ} (hρ : 0 < ρ) (z y : EuclideanSpace ℝ (Fin 2)) :
    ∃ xm : EuclideanSpace ℝ (Fin 2),
      xm = (1 / (1 + ρ)) • (z - g z + ρ • y) ∧
      IsMinOn (fun x ↦ pdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        ρ z x y) Set.univ xm := by
  let xm : EuclideanSpace ℝ (Fin 2) := (1 / (1 + ρ)) • (z - g z + ρ • y)
  have hρ_ne : 1 + ρ ≠ 0 := by linarith
  have hgrad : gradXpdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      ρ z xm y = 0 := by
    rw [gradXpdqnModel_def]; ext i
    simp only [ContinuousLinearMap.id_apply, xm, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, one_div]
    field_simp [hρ_ne]; ring
  exact ⟨xm, rfl, isMinOn_pdqnModel_id_of_gradX_eq_zero g (by linarith) z xm y hgrad⟩

private lemma assumptionHessian_id (n : ℕ) :
    AssumptionHessian (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 1 1 := by
  rw [assumptionHessian_def]
  refine ⟨by norm_num, le_rfl, fun _ ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y; simp
  · simp

private lemma isSortingPerm_symTransform_neg_zero {C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsSortingPerm (-symTransform C (-(0 : EuclideanSpace ℝ (Fin 2)))) (Equiv.refl (Fin 2)) := by
  classical
  rw [neg_zero, symTransform_def]; split_ifs
  · rw [neg_zero, isSortingPerm_def]; intro _ _ _; rfl
  · have habs0 : absVec (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; simp
    rw [habs0, neg_zero, isSortingPerm_def]; intro _ _ _; rfl

private lemma isPDQNInnerStep_id_coord0 {C : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z yPrev xNext yNext : EuclideanSpace ℝ (Fin 2)} {cPrev : ℝ} (hcPrev : cPrev ≠ 0)
    (hyPrev : yPrev = cPrev • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (hgrad : gradXpdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      ρ z xNext yPrev = 0)
    (hyNext_mem : yNext ∈ C ∩ cardinalitySet 2 1)
    (hyNext_sup : supportSet yNext ⊆ ({0} : Finset (Fin 2)))
    (hyNext_min : ∀ y ∈ C ∩ cardinalitySet 2 1, supportSet y ⊆ ({0} : Finset (Fin 2)) →
      ‖xNext - yNext‖ ^ 2 ≤ ‖xNext - y‖ ^ 2) :
    IsPDQNInnerStep C 1 g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      ρ z yPrev xNext yNext ({0} : Finset (Fin 2)) := by
  rw [isPDQNInnerStep_def]
  have hmin_x := isMinOn_pdqnModel_id_of_gradX_eq_zero g (by linarith) z xNext yPrev hgrad
  have hsort : IsSortingPerm (-symTransform C
      (-gradXpdqnModel g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        ρ z xNext yPrev)) (Equiv.refl (Fin 2)) := by
    rw [hgrad]; exact isSortingPerm_symTransform_neg_zero
  have hsup : ({0} : Finset (Fin 2)) =
      supportSet yPrev ∪ permSegment (Equiv.refl (Fin 2)) 3 2 := by
    rw [hyPrev, supportSet_smul_single_zero_fin2 hcPrev, permSegment_def]; simp
  refine ⟨fun x ↦ hmin_x trivial,
    ⟨Equiv.refl (Fin 2), hsort, 3, by norm_num, by norm_num, hsup, by simp⟩,
    hyNext_mem, hyNext_sup, fun y hy hsub ↦ ?_⟩
  rw [pdqnModel_def, pdqnModel_def]
  linarith [mul_le_mul_of_nonneg_left (hyNext_min y hy hsub) (by positivity : (0 : ℝ) ≤ 1 / 2 * ρ)]

private lemma contDiff_inner_const {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (fun x ↦ ⟪v, x⟫_ℝ) ∧ (∀ x, HasGradientAt (fun z ↦ ⟪v, z⟫_ℝ) v x) := by
  refine ⟨(innerSL ℝ v).contDiff, fun x ↦ ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v = innerSL ℝ v := by
    ext w; rfl
  rw [hdual]; exact (innerSL ℝ v).hasFDerivAt

private noncomputable def halfPowSeq (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

private lemma halfPowSeq_antitone : Antitone halfPowSeq := fun _ _ hij ↦
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma halfPowSeq_pos (j : ℕ) : 0 < halfPowSeq j := by rw [halfPowSeq]; positivity

private lemma halfPowSeq_le_half (j : ℕ) : halfPowSeq j ≤ 1 / 2 := by
  rw [halfPowSeq]
  exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) (by omega : 1 ≤ j + 1)).trans_eq (pow_one _)

private lemma halfPowSeq_tendsto : Tendsto halfPowSeq atTop (𝓝 0) := by
  rw [show halfPowSeq = fun j ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j from
    funext fun j ↦ by rw [halfPowSeq, pow_succ']]
  simpa using tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))

end Helpers

/-! ### 1. Disproof of `thm:locmin-CCAM` (`PDQN.tex` lines 775-784) -/

section LocminCCAM

/-- All-ones vector in `ℝ^3`. -/
def oneVec3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `oneVec3`. -/
theorem oneVec3_def : oneVec3 = WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) := by rfl

/-- Coordinate evaluation of `oneVec3`. -/
@[simp] theorem oneVec3_apply (i : Fin 3) : oneVec3 i = 1 := by rfl

/-- Counterexample constraint set `conv({0} ∪ B(oneVec3, 1/2)) ⊆ ℝ^3` for `thm:locmin-CCAM`. -/
noncomputable def locminSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 3))} ∪ Metric.closedBall oneVec3 (1 / 2))

/-- Definitional unfolding of `locminSet`. -/
theorem locminSet_def :
    locminSet =
      convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 3))} ∪ Metric.closedBall oneVec3 (1 / 2)) := by
  rfl

/-- Linear objective `locminObj(x) = -(x₀ + x₁ + x₂)`. -/
def locminObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ := -(x 0 + x 1 + x 2)

/-- Definitional unfolding of `locminObj`. -/
theorem locminObj_def (x : EuclideanSpace ℝ (Fin 3)) : locminObj x = -(x 0 + x 1 + x 2) := by rfl

/-- Constant gradient `locminGrad(x) = -oneVec3`. -/
def locminGrad (_ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := -oneVec3

/-- Definitional unfolding of `locminGrad`. -/
theorem locminGrad_def (x : EuclideanSpace ℝ (Fin 3)) : locminGrad x = -oneVec3 := by rfl

private lemma isType1Symmetric_locminSet : IsType1Symmetric locminSet := by
  have hcl : IsClosed locminSet := by
    rw [locminSet_def]
    exact (isCompact_singleton.union (isCompact_closedBall oneVec3 (1 / 2))).convexHull.isClosed
  have hcvx : Convex ℝ locminSet := by rw [locminSet_def]; exact convex_convexHull ℝ _
  rw [isType1Symmetric_def]; refine ⟨hcl, hcvx, fun x π hx ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := permuteVec π
      map_add' := fun _ _ ↦ by ext i; simp [permuteVec_apply]
      map_smul' := fun _ _ ↦ by ext i; simp [permuteVec_apply] }
  have hsub : {(0 : EuclideanSpace ℝ (Fin 3))} ∪ Metric.closedBall oneVec3 (1 / 2) ⊆
      L ⁻¹' locminSet := fun z hz ↦ by
    change permuteVec π z ∈ locminSet; rw [locminSet_def]; refine subset_convexHull ℝ _ ?_
    rcases hz with rfl | hz
    · exact Or.inl (by ext i; simp [permuteVec_apply])
    · refine Or.inr ?_; rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      have hsq : ‖permuteVec π z - oneVec3‖ ^ 2 = ‖z - oneVec3‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simpa [permuteVec_apply, oneVec3_apply, Real.norm_eq_abs, sq_abs] using
          Equiv.sum_comp π (fun i ↦ (z i - oneVec3 i) ^ 2)
      exact (le_of_sq_le_sq hsq.le (norm_nonneg _)).trans hz
  have hcvx' := convexHull_min hsub (hcvx.linear_preimage L)
  rw [← locminSet_def] at hcvx'; exact hcvx' hx

private lemma locminSet_inter_cardinalitySet_eq_singleton :
    locminSet ∩ cardinalitySet 3 2 = {0} := by
  let posCone : Set (EuclideanSpace ℝ (Fin 3)) := {x | x = 0 ∨ ∀ i : Fin 3, 0 < x i}
  have hconv_pos : Convex ℝ posCone := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hx
    rcases hx with rfl | hx_pos <;> rcases hy with rfl | hy_pos
    · exact Or.inl (by simp)
    · exact Or.inr fun i ↦ by simpa using mul_pos hb_pos (hy_pos i)
    · exact Or.inr fun i ↦ by simpa using mul_pos ha_pos (hx_pos i)
    · exact Or.inr fun i ↦ add_pos (mul_pos ha_pos (hx_pos i)) (mul_pos hb_pos (hy_pos i))
  have hsub : {(0 : EuclideanSpace ℝ (Fin 3))} ∪ Metric.closedBall oneVec3 (1 / 2) ⊆ posCone := by
    rintro z (rfl | hz)
    · exact Or.inl rfl
    · refine Or.inr fun i ↦ ?_; rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hi : |z i - 1| ≤ 1 / 2 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (z - oneVec3) i).trans hz
      linarith [(abs_le.1 hi).1]
  have hloc_sub : locminSet ⊆ posCone := by
    rw [locminSet_def]; exact convexHull_min hsub hconv_pos
  ext x; rw [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx_loc, hx_card⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hloc_sub hx_loc with rfl | hx_pos
    · rfl
    · exfalso; rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm] at hx_card
      have hsup : supportSet x = Finset.univ := by
        ext i; rw [mem_supportSet_iff]
        exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ (hx_pos i).ne'⟩
      rw [hsup, Finset.card_univ, Fintype.card_fin] at hx_card; omega
  · subst h; rw [locminSet_def]
    exact ⟨subset_convexHull ℝ _ (Or.inl rfl), zero_mem_cardinalitySet 3 2⟩

/-- Explicit refutation of Theorem `thm:locmin-CCAM` (`PDQN.tex` lines 775-784): `locminSet` is
closed, convex, nonnegative, type-1 symmetric, has nonempty interior, and satisfies `CCP`;
`0 ∈ locminSet ∩ cardinalitySet 3 2` is a local (even global) minimizer of the linear objective
`locminObj` (`s = 2 < 3`); yet `0` is not `CC-AM` stationary. -/
theorem thm_locmin_CCAM_refuted :
    (0 : ℕ) < 2 ∧ (2 : ℕ) < 3 ∧ IsClosed locminSet ∧ Convex ℝ locminSet ∧
      IsType1Symmetric locminSet ∧ IsNonnegSet locminSet ∧ (interior locminSet).Nonempty ∧
      HasConeContinuityProperty locminSet ∧ ContDiff ℝ ⊤ locminObj ∧
      (∀ x, HasGradientAt locminObj (locminGrad x) x) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ locminSet ∩ cardinalitySet 3 2 ∧
      IsLocalMinOn locminObj (locminSet ∩ cardinalitySet 3 2) 0 ∧
      ¬ IsCCAMStationary locminSet 2 locminGrad 0 := by
  have hsym := isType1Symmetric_locminSet
  have hcl := hsym.1; have hcvx := hsym.2.1
  have hnn : IsNonnegSet locminSet := by
    let nonnegCone : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, 0 ≤ x i}
    have hconv_nn : Convex ℝ nonnegCone := fun x hx y hy a b ha hb _ i ↦
      add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    have hsub_nn : {(0 : EuclideanSpace ℝ (Fin 3))} ∪ Metric.closedBall oneVec3 (1 / 2) ⊆
        nonnegCone := by
      rintro z (rfl | hz) i
      · simp
      · rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have hi : |z i - 1| ≤ 1 / 2 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (z - oneVec3) i).trans hz
        linarith [(abs_le.1 hi).1]
    rw [isNonnegSet_def, locminSet_def]
    exact convexHull_min hsub_nn hconv_nn
  have hint : oneVec3 ∈ interior locminSet := mem_interior.2 ⟨Metric.ball oneVec3 (1 / 2),
    fun x hx ↦ by
      rw [locminSet_def]; exact subset_convexHull ℝ _ (Or.inr (Metric.ball_subset_closedBall hx)),
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  have hccp : HasConeContinuityProperty locminSet :=
    hasConeContinuityProperty_of_isClosed_convex hcl hcvx
  have hobj : locminObj = fun x ↦ ⟪-oneVec3, x⟫_ℝ := by
    ext x; rw [locminObj_def, PiLp.inner_apply, Fin.sum_univ_three]; simp [oneVec3_apply]; ring
  have hlin := contDiff_inner_const (-oneVec3)
  have hcont : ContDiff ℝ ⊤ locminObj := by rw [hobj]; exact hlin.1
  have hgrad : ∀ x, HasGradientAt locminObj (locminGrad x) x := fun x ↦ by
    rw [hobj, locminGrad_def]; exact hlin.2 x
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ locminSet ∩ cardinalitySet 3 2 := by
    rw [locminSet_inter_cardinalitySet_eq_singleton]; rfl
  have hmin0 : IsLocalMinOn locminObj (locminSet ∩ cardinalitySet 3 2) 0 :=
    IsMinOn.isLocalMinOn fun y hy ↦ by
      rw [locminSet_inter_cardinalitySet_eq_singleton, Set.mem_singleton_iff] at hy
      subst hy; exact le_rfl
  refine ⟨by norm_num, by norm_num, hcl, hcvx, hsym, hnn, ⟨oneVec3, hint⟩, hccp,
    hcont, hgrad, hmem0, hmin0, ?_⟩
  intro hccam; rw [isCCAMStationary_def] at hccam
  rcases hccam with ⟨_, xk, uk, gk, hxk_C, _, huk, hgk, hlim⟩
  have hxk_zero : ∀ k, xk k = 0 := fun k ↦ by
    have hmem : xk k ∈ locminSet ∩ cardinalitySet 3 2 :=
      ⟨hxk_C k, (VariationalAnalysis.mem_innerFrechetNormalCone_iff.1 (hgk k)).1⟩
    rwa [locminSet_inter_cardinalitySet_eq_singleton, Set.mem_singleton_iff] at hmem
  have hgk_zero : ∀ k, gk k = 0 := fun k ↦ by
    have hlt0 : EuclideanSpace.l0Norm (0 : EuclideanSpace ℝ (Fin 3)) < 2 := by
      rw [EuclideanSpace.l0Norm_zero]; norm_num
    rw [← Set.mem_singleton_iff, ← innerFrechetNormalCone_cardinalitySet_eq_zero_of_lt hlt0]
    simpa [hxk_zero k] using hgk k
  have hone_mem : oneVec3 ∈ locminSet := by
    rw [locminSet_def]
    exact subset_convexHull ℝ _ (Or.inr (Metric.mem_closedBall_self (by norm_num)))
  have huk_le : ∀ k, ⟪uk k, oneVec3⟫_ℝ ≤ 0 := fun k ↦ by
    have hu0 : uk k ∈ VariationalAnalysis.innerFrechetNormalCone locminSet 0 := by
      simpa [hxk_zero k] using huk k
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hcvx hmem0.1] at hu0
    simpa using hu0 oneVec3 hone_mem
  have hinner_le : ∀ k, ⟪locminGrad (xk k) + uk k + gk k, oneVec3⟫_ℝ ≤ -3 := fun k ↦ by
    rw [locminGrad_def, hgk_zero k, add_zero, inner_add_left, inner_neg_left]
    have hself : ⟪oneVec3, oneVec3⟫_ℝ = 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [oneVec3_apply]; norm_num
    linarith only [huk_le k, hself]
  have hlim_inner :
      Tendsto (fun k ↦ ⟪locminGrad (xk k) + uk k + gk k, oneVec3⟫_ℝ) atTop (𝓝 0) := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ ⟪z, oneVec3⟫_ℝ) :=
      continuous_id.inner continuous_const
    simpa [Function.comp_def] using (hc.tendsto 0).comp hlim
  linarith [le_of_tendsto hlim_inner (Eventually.of_forall hinner_le)]

end LocminCCAM

/-! ### 2. Unbounded-Domain Counterexample (`C = ℝ^2`, `n = 2, s = 1`) -/

section UnboundedDomain

/-- Unbounded type-2 symmetric feasible set `C = ℝ^2`. -/
def unboundedSet : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ

/-- Concave quadratic objective `f(x) = -(1 / 4) ‖x‖^2`. -/
noncomputable def unboundedObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -(1 / 4 : ℝ) * ‖x‖ ^ 2

/-- Gradient `g(x) = -(1 / 2) x` of `unboundedObj`. -/
noncomputable def unboundedGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(1 / 2 : ℝ) • x

/-- Constant identity Hessian approximation `H^{(j)} = I`. -/
def unboundedHess (_ : ℕ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Bounded penalty sequence `ρ^{(0)} = 101`, `ρ^{(j)} = 102` for `j ≥ 1`. -/
noncomputable def unboundedRho (j : ℕ) : ℝ := if j = 0 then 101 else 102

/-- Inner and agreement tolerance sequence `ε_j = η_j = 2^(-(j+1))`. -/
noncomputable def unboundedEps (j : ℕ) : ℝ := halfPowSeq j

/-- Initial primal and sparse iterate `x^{(0)} = y^{(0)} = (20, 0)`. -/
noncomputable def unboundedX0 : EuclideanSpace ℝ (Fin 2) :=
  (20 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1

private lemma exists_inner_stop_unbounded (j : ℕ) (a : ℝ) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧
      (1 / 2 : ℝ) * |a| * (unboundedRho j / (1 + unboundedRho j)) ^ ℓ ≤ unboundedEps j := by
  have hρ_pos : 0 < unboundedRho j := by rw [unboundedRho]; split_ifs <;> norm_num
  have hq_nn : 0 ≤ unboundedRho j / (1 + unboundedRho j) := by positivity
  have hq_lt : unboundedRho j / (1 + unboundedRho j) < 1 :=
    (div_lt_one (by linarith)).2 (by linarith)
  have htend : Tendsto (fun ℓ : ℕ ↦ (1 / 2 : ℝ) * |a| *
      (unboundedRho j / (1 + unboundedRho j)) ^ ℓ) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt)
  have hev := htend.eventually (gt_mem_nhds (by rw [unboundedEps]; exact halfPowSeq_pos j :
    (0 : ℝ) < unboundedEps j))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨max N 1, le_max_right N 1, (hN (max N 1) (le_max_left N 1)).le⟩

private noncomputable def unboundedStepOf (j : ℕ) (a : ℝ) : ℕ :=
  Nat.find (exists_inner_stop_unbounded j a)

private noncomputable def unboundedASeq : ℕ → ℝ
  | 0 => 20
  | j + 1 =>
    (3 / 2 - (1 / 2) *
      (unboundedRho j / (1 + unboundedRho j)) ^ (unboundedStepOf j (unboundedASeq j))) *
      unboundedASeq j

/-- Outer primal and sparse iterates `x^{(j)} = y^{(j)} = (a_j, 0)`. -/
noncomputable def unboundedXSeq (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  unboundedASeq j • EuclideanSpace.single (0 : Fin 2) 1

/-- Inner primal and sparse iterates `x^{(j)}_\ell = y^{(j)}_\ell`. -/
noncomputable def unboundedXInner (j ℓ : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((3 / 2 - (1 / 2) * (unboundedRho j / (1 + unboundedRho j)) ^ ℓ) * unboundedASeq j) •
    EuclideanSpace.single (0 : Fin 2) 1

/-- Inner candidate supports `L^{(j)}_\ell = {0}`. -/
def unboundedLInner (_ _ : ℕ) : Finset (Fin 2) := {0}

/-- Inner termination step count at outer step `j`. -/
noncomputable def unboundedTermStep (j : ℕ) : ℕ :=
  if j = 0 then 1 else unboundedStepOf (j - 1) (unboundedASeq (j - 1))

private lemma unboundedASeq_bounds (j : ℕ) :
    20 ≤ unboundedASeq j ∧ (5 / 4 : ℝ) ^ j * 20 ≤ unboundedASeq j ∧
      unboundedASeq (j + 1) ≤ (3 / 2 : ℝ) * unboundedASeq j := by
  suffices h : ∀ k, 20 ≤ unboundedASeq k ∧ (5 / 4 : ℝ) ^ k * 20 ≤ unboundedASeq k by
    refine ⟨(h j).1, (h j).2, ?_⟩
    rw [unboundedASeq]
    have hρ_pos : 0 < unboundedRho j := by rw [unboundedRho]; split_ifs <;> norm_num
    have hpow_nn : 0 ≤ (unboundedRho j / (1 + unboundedRho j)) ^
        (unboundedStepOf j (unboundedASeq j)) := by positivity
    nlinarith only [(h j).1, hpow_nn]
  intro k; induction k with
  | zero => simp [unboundedASeq]
  | succ k ih =>
    have hspec := Nat.find_spec (exists_inner_stop_unbounded k (unboundedASeq k))
    have habs : |unboundedASeq k| = unboundedASeq k := abs_of_nonneg (by linarith [ih.1])
    have hstop : (1 / 2 : ℝ) * unboundedASeq k *
        (unboundedRho k / (1 + unboundedRho k)) ^ (unboundedStepOf k (unboundedASeq k)) ≤
        unboundedEps k := by simpa [unboundedStepOf, habs] using hspec.2
    have hge : (5 / 4 : ℝ) * unboundedASeq k ≤ unboundedASeq (k + 1) := by
      have heps : unboundedEps k ≤ 1 / 2 := halfPowSeq_le_half k
      rw [unboundedASeq]; nlinarith only [ih.1, hstop, heps]
    refine ⟨by linarith [ih.1], ?_⟩
    calc (5 / 4 : ℝ) ^ (k + 1) * 20 = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ k * 20) := by ring
      _ ≤ (5 / 4 : ℝ) * unboundedASeq k := by nlinarith only [ih.2]
      _ ≤ unboundedASeq (k + 1) := hge

private lemma unbounded_sym :
    IsType1Symmetric unboundedSet ∧ IsType2Symmetric unboundedSet ∧
      (interior unboundedSet).Nonempty := by
  have h1 : IsType1Symmetric unboundedSet := by
    rw [isType1Symmetric_def, unboundedSet]
    exact ⟨isClosed_univ, convex_univ, fun _ _ _ ↦ trivial⟩
  have h2 : IsType2Symmetric unboundedSet := by
    rw [isType2Symmetric_def, unboundedSet]; exact ⟨h1, fun _ _ _ _ ↦ trivial⟩
  exact ⟨h1, h2, by rw [unboundedSet, interior_univ]; exact Set.univ_nonempty⟩

private lemma unbounded_grad_obj :
    ContDiff ℝ ⊤ unboundedObj ∧ (∀ x, HasGradientAt unboundedObj (unboundedGrad x) x) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [show unboundedObj = fun x ↦ -(1 / 4 : ℝ) * ⟪x, x⟫_ℝ from
      funext fun x ↦ by rw [unboundedObj, real_inner_self_eq_norm_sq]]
    exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  · rw [unboundedGrad, hasGradientAt_iff_hasFDerivAt,
      show unboundedObj = fun z ↦ -(1 / 4 : ℝ) * ‖z‖ ^ 2 from rfl]
    have hmul := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 4 : ℝ))
    convert hmul using 1; ext v; simp; ring

private lemma unbounded_gg_pen :
    AssumptionGradGrowth unboundedSet unboundedGrad 5 1 10 1 1 100 ∧
      AssumptionPenalty unboundedRho 100 102 1 1 5 1 10 := by
  have hgg : AssumptionGradGrowth unboundedSet unboundedGrad 5 1 10 1 1 100 := by
    rw [assumptionGradGrowth_def]
    have hcont_g : Continuous unboundedGrad := by
      rw [show unboundedGrad = fun x : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) • x from rfl]
      exact continuous_id.const_smul (-(1 / 2 : ℝ))
    have hunbdd : ¬ BddAbove (norm '' unboundedSet) := by
      rintro ⟨B, hB⟩
      have hle := hB ⟨(max B 0 + 1 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1,
        by rw [unboundedSet]; trivial, rfl⟩
      rw [norm_smul_single, abs_of_nonneg (by positivity)] at hle; linarith [le_max_left B 0]
    refine ⟨⟨unbounded_sym.1, Or.inr unbounded_sym.2.1⟩, hcont_g, by norm_num, by norm_num,
      Or.inr ⟨hunbdd, le_rfl⟩, fun x hx ↦ ?_, fun x _ ↦ ?_,
      (by rw [barKappa_def, barTheta_def]; norm_num)⟩
    · rw [unboundedGrad, norm_smul, Real.norm_eq_abs]
      nlinarith only [show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num, hx]
    · rw [unboundedGrad, norm_smul, Real.norm_eq_abs]
      nlinarith only [show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num, norm_nonneg x]
  have hpen : AssumptionPenalty unboundedRho 100 102 1 1 5 1 10 := by
    rw [assumptionPenalty_def, tildeTheta_def, barKappa_def, barTheta_def]
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
    rw [unboundedRho]; split_ifs <;> norm_num
  exact ⟨hgg, hpen⟩

private lemma unbounded_min_of (j : ℕ) :
    ∃ xm : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x ↦ pdqnModel unboundedGrad (unboundedHess j) (unboundedRho j)
        (unboundedXSeq j) x (unboundedXSeq j)) Set.univ xm ∧
      pdqnModel unboundedGrad (unboundedHess j) (unboundedRho j)
        (unboundedXSeq j) xm (unboundedXSeq j) ≤ 0 := by
  have hρ_pos : 0 < unboundedRho j := by rw [unboundedRho]; split_ifs <;> norm_num
  obtain ⟨xm, _, hmin⟩ := exists_isMinOn_pdqnModel_id unboundedGrad hρ_pos
    (unboundedXSeq j) (unboundedXSeq j)
  have h0 : pdqnModel unboundedGrad (unboundedHess j) (unboundedRho j)
      (unboundedXSeq j) (unboundedXSeq j) (unboundedXSeq j) = 0 := by rw [pdqnModel_def]; simp
  exact ⟨xm, hmin, (hmin trivial).trans_eq h0⟩

private lemma unbounded_exec :
    IsPDQNExecution unboundedSet 1 unboundedObj unboundedGrad 2 1 100 102 (1 / 2)
      unboundedEps unboundedEps unboundedHess unboundedRho unboundedX0 unboundedX0
      unboundedXSeq unboundedXSeq unboundedXInner unboundedXInner unboundedLInner
      unboundedTermStep unboundedXSeq (fun _ ↦ false) (fun _ ↦ 1) := by
  rw [isPDQNExecution_def]
  have hy0_mem : unboundedX0 ∈ unboundedSet ∩ cardinalitySet 2 1 :=
    ⟨by rw [unboundedSet]; trivial, mem_cardinalitySet_smul_single_fin2 0 20⟩
  have hx0_eq : unboundedXSeq 0 = unboundedX0 := by rw [unboundedXSeq, unboundedASeq, unboundedX0]
  obtain ⟨xm0, hxm0, hle0⟩ := unbounded_min_of 0
  have hmin0 : ∃ xm : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x ↦ pdqnModel unboundedGrad (unboundedHess 0) (unboundedRho 0)
        unboundedX0 x unboundedX0) Set.univ xm ∧
      max (unboundedObj unboundedX0)
        (max (pdqnModel unboundedGrad (unboundedHess 0) (unboundedRho 0)
          unboundedX0 xm unboundedX0) 1) ≤ (1 : ℝ) ∧ (0 : ℝ) < 1 := by
    rw [hx0_eq] at hxm0 hle0
    have hf0 : unboundedObj unboundedX0 ≤ 0 := by
      rw [unboundedObj]; nlinarith only [sq_nonneg ‖unboundedX0‖]
    exact ⟨xm0, hxm0, max_le (by linarith) (max_le (by linarith) le_rfl), by norm_num⟩
  refine ⟨unbounded_grad_obj.2, by norm_num, by norm_num, by norm_num,
    by rw [unboundedRho]; norm_num, by rw [unboundedRho]; norm_num,
    halfPowSeq_antitone, halfPowSeq_pos, halfPowSeq_tendsto,
    halfPowSeq_antitone, halfPowSeq_pos, halfPowSeq_tendsto,
    by norm_num, by norm_num, hy0_mem, hx0_eq, hx0_eq, hx0_eq, hmin0, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hj)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hak := (unboundedASeq_bounds k).1
  have hρ_pos : 0 < unboundedRho k := by rw [unboundedRho]; split_ifs <;> norm_num
  have hρ_ne : 1 + unboundedRho k ≠ 0 := by linarith
  have hq_nn : 0 ≤ unboundedRho k / (1 + unboundedRho k) := by positivity
  have hq_le : unboundedRho k / (1 + unboundedRho k) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  have hterm_spec := Nat.find_spec (exists_inner_stop_unbounded k (unboundedASeq k))
  have hterm_eq : unboundedTermStep (k + 1) = unboundedStepOf k (unboundedASeq k) := by
    rw [unboundedTermStep, ite_eq_right_iff.mpr (by omega)]; simp only [Nat.add_sub_cancel]
  have hgrad_prev : ∀ ℓ, 1 ≤ ℓ →
      gradXpdqnModel unboundedGrad (unboundedHess k) (unboundedRho k) (unboundedXSeq k)
        (unboundedXInner k ℓ) (unboundedXInner k (ℓ - 1)) = 0 := fun ℓ hℓ ↦ by
    simp only [gradXpdqnModel_def, unboundedHess, unboundedGrad, unboundedXSeq, unboundedXInner,
      ContinuousLinearMap.id_apply]
    rw [smul_smul, ← sub_smul, ← sub_smul, smul_smul, ← add_smul, ← add_smul]
    have hpow : (unboundedRho k / (1 + unboundedRho k)) ^ ℓ =
        (unboundedRho k / (1 + unboundedRho k)) *
          (unboundedRho k / (1 + unboundedRho k)) ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    have hc : -(1 / 2 : ℝ) * unboundedASeq k +
        ((3 / 2 - 1 / 2 * (unboundedRho k / (1 + unboundedRho k)) ^ ℓ) * unboundedASeq k -
          unboundedASeq k) + unboundedRho k *
          ((3 / 2 - 1 / 2 * (unboundedRho k / (1 + unboundedRho k)) ^ ℓ) * unboundedASeq k -
            (3 / 2 - 1 / 2 * (unboundedRho k / (1 + unboundedRho k)) ^ (ℓ - 1)) *
              unboundedASeq k) = 0 := by rw [hpow]; field_simp [hρ_ne]; ring
    rw [hc, zero_smul]
  have hgrad_norm : ∀ ℓ,
      ‖gradXpdqnModel unboundedGrad (unboundedHess k) (unboundedRho k) (unboundedXSeq k)
        (unboundedXInner k ℓ) (unboundedXInner k ℓ)‖ =
        (1 / 2 : ℝ) * |unboundedASeq k| *
          (unboundedRho k / (1 + unboundedRho k)) ^ ℓ := fun ℓ ↦ by
    simp only [gradXpdqnModel_def, unboundedHess, unboundedGrad, unboundedXSeq, unboundedXInner,
      ContinuousLinearMap.id_apply, sub_self, smul_zero, add_zero]
    rw [smul_smul, ← sub_smul, ← add_smul, norm_smul_single]
    have hc : -(1 / 2 : ℝ) * unboundedASeq k +
        ((3 / 2 - 1 / 2 * (unboundedRho k / (1 + unboundedRho k)) ^ ℓ) * unboundedASeq k -
          unboundedASeq k) =
        -(1 / 2 : ℝ) * unboundedASeq k * (unboundedRho k / (1 + unboundedRho k)) ^ ℓ := by ring
    rw [hc, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num),
      abs_of_nonneg (pow_nonneg hq_nn ℓ)]
  have hinner_step : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ unboundedTermStep (k + 1) →
      IsPDQNInnerStep unboundedSet 1 unboundedGrad (unboundedHess k) (unboundedRho k)
        (unboundedXSeq k) (unboundedXInner k (ℓ - 1)) (unboundedXInner k ℓ)
        (unboundedXInner k ℓ) (unboundedLInner k ℓ) := fun ℓ hℓ _ ↦ by
    have hpow_le := pow_le_one₀ hq_nn hq_le (n := ℓ - 1)
    have hcoeff : (3 / 2 - 1 / 2 * (unboundedRho k / (1 + unboundedRho k)) ^ (ℓ - 1)) *
        unboundedASeq k ≠ 0 := by nlinarith only [hak, hpow_le]
    exact isPDQNInnerStep_id_coord0 hρ_pos.le hcoeff (by rw [unboundedXInner])
      (hgrad_prev ℓ hℓ) ⟨by rw [unboundedSet]; trivial, mem_cardinalitySet_smul_single_fin2 0 _⟩
      (supportSet_smul_single_zero_subset _)
      (fun y _ _ ↦ by rw [sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
  have hnot_stop : ∀ ℓ, 1 ≤ ℓ → ℓ < unboundedTermStep (k + 1) → unboundedEps k <
      ‖gradXpdqnModel unboundedGrad (unboundedHess k) (unboundedRho k) (unboundedXSeq k)
        (unboundedXInner k ℓ) (unboundedXInner k ℓ)‖ := fun ℓ hℓ hlt ↦ by
    rw [hterm_eq] at hlt; rw [hgrad_norm ℓ]
    have hnot := Nat.find_min (exists_inner_stop_unbounded k (unboundedASeq k)) hlt
    push Not at hnot; exact hnot hℓ
  have hstop : ‖gradXpdqnModel unboundedGrad (unboundedHess k) (unboundedRho k) (unboundedXSeq k)
      (unboundedXInner k (unboundedTermStep (k + 1)))
      (unboundedXInner k (unboundedTermStep (k + 1)))‖ ≤ unboundedEps k := by
    rw [hgrad_norm, hterm_eq]; exact hterm_spec.2
  have hx_eq : unboundedXSeq (k + 1) = unboundedXInner k (unboundedTermStep (k + 1)) := by
    rw [unboundedXSeq, unboundedXInner, hterm_eq, unboundedASeq]
  obtain ⟨xmNext, hxmNext_min, hxmNext_le0⟩ := unbounded_min_of (k + 1)
  refine ⟨by rw [unboundedXInner, unboundedXSeq, pow_zero]; congr 1; ring,
    hterm_eq ▸ hterm_spec.1, hinner_step, hnot_stop, hstop,
    by rw [unboundedRho, unboundedRho, ite_eq_right_iff.mpr (by omega)]; split_ifs <;> norm_num,
    hx_eq, hx_eq, ⟨xmNext, hxmNext_min, ?_⟩, rfl, ⟨xmNext, hxmNext_min, ?_⟩⟩
  · simp only [Bool.false_eq_true, sub_self, norm_zero, mul_zero, zero_add]
    have heps_pos : 0 < unboundedEps (k + 1) := halfPowSeq_pos (k + 1)
    exact ⟨False.elim, fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩
  · have hf_le0 : unboundedObj (unboundedXSeq (k + 1)) ≤ 0 := by
      rw [unboundedObj]; nlinarith only [sq_nonneg ‖unboundedXSeq (k + 1)‖]
    symm; exact max_eq_left (max_le (by linarith) (by linarith))

private lemma norm_unboundedXSeq_eq (j : ℕ) : ‖unboundedXSeq j‖ = unboundedASeq j := by
  rw [unboundedXSeq, norm_smul_single, abs_of_nonneg (by linarith [(unboundedASeq_bounds j).1])]

private lemma tendsto_norm_unboundedXSeq :
    Tendsto (fun j ↦ ‖unboundedXSeq j‖) atTop atTop := by
  have hpow : Tendsto (fun j : ℕ ↦ (5 / 4 : ℝ) ^ j * 20) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4)).atTop_mul_const
      (by norm_num : (0 : ℝ) < 20)
  refine tendsto_atTop_mono (fun j ↦ ?_) hpow
  rw [norm_unboundedXSeq_eq]; exact (unboundedASeq_bounds j).2.1

/-- Explicit refutation of Lemma `lem:uniform-bound` (`PDQN.tex` line 1282) on `C = ℝ^2`: all
standing hypotheses (Assumptions 1–3) and `IsPDQNExecution` hold, yet `‖x^{(j)}‖` is unbounded. -/
theorem lem_uniform_bound_unbounded_refuted :
    (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed unboundedSet ∧ Convex ℝ unboundedSet ∧
      IsType1Symmetric unboundedSet ∧ IsType2Symmetric unboundedSet ∧
      (interior unboundedSet).Nonempty ∧ ContDiff ℝ ⊤ unboundedObj ∧
      (∀ x, HasGradientAt unboundedObj (unboundedGrad x) x) ∧
      AssumptionHessian unboundedHess 1 1 ∧
      AssumptionGradGrowth unboundedSet unboundedGrad 5 1 10 1 1 100 ∧
      AssumptionPenalty unboundedRho 100 102 1 1 5 1 10 ∧
      IsPDQNExecution unboundedSet 1 unboundedObj unboundedGrad 2 1 100 102 (1 / 2)
        unboundedEps unboundedEps unboundedHess unboundedRho unboundedX0 unboundedX0
        unboundedXSeq unboundedXSeq unboundedXInner unboundedXInner unboundedLInner
        unboundedTermStep unboundedXSeq (fun _ ↦ false) (fun _ ↦ 1) ∧
      ¬ BddAbove (Set.range fun j ↦ ‖unboundedXSeq j‖) := by
  refine ⟨by norm_num, by norm_num, unbounded_sym.1.1, unbounded_sym.1.2.1, unbounded_sym.1,
    unbounded_sym.2.1, unbounded_sym.2.2, unbounded_grad_obj.1, unbounded_grad_obj.2,
    assumptionHessian_id 2, unbounded_gg_pen.1, unbounded_gg_pen.2, unbounded_exec, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨j, hj⟩ := (tendsto_norm_unboundedXSeq.eventually (Filter.eventually_gt_atTop B)).exists
  exact absurd (hB ⟨j, rfl⟩) hj.not_ge

/-- Explicit refutation of Corollary `cor:autbd` (`PDQN.tex` line 1413) on `C = ℝ^2`: `‖x^{(j)}‖`
eventually exceeds `R_∞ + 1`. -/
theorem cor_autbd_unbounded_refuted :
    (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed unboundedSet ∧ Convex ℝ unboundedSet ∧
      IsType1Symmetric unboundedSet ∧ IsType2Symmetric unboundedSet ∧
      (interior unboundedSet).Nonempty ∧ ContDiff ℝ ⊤ unboundedObj ∧
      (∀ x, HasGradientAt unboundedObj (unboundedGrad x) x) ∧
      AssumptionHessian unboundedHess 1 1 ∧
      AssumptionGradGrowth unboundedSet unboundedGrad 5 1 10 1 1 100 ∧
      AssumptionPenalty unboundedRho 100 102 1 1 5 1 10 ∧
      IsPDQNExecution unboundedSet 1 unboundedObj unboundedGrad 2 1 100 102 (1 / 2)
        unboundedEps unboundedEps unboundedHess unboundedRho unboundedX0 unboundedX0
        unboundedXSeq unboundedXSeq unboundedXInner unboundedXInner unboundedLInner
        unboundedTermStep unboundedXSeq (fun _ ↦ false) (fun _ ↦ 1) ∧
      ¬ (∀ᶠ j in atTop,
        ‖unboundedXSeq j‖ ≤ barKappa 1 5 100 1 * 1 / (1 - barTheta 1 1 5 100) + 1) := by
  refine ⟨by norm_num, by norm_num, unbounded_sym.1.1, unbounded_sym.1.2.1, unbounded_sym.1,
    unbounded_sym.2.1, unbounded_sym.2.2, unbounded_grad_obj.1, unbounded_grad_obj.2,
    assumptionHessian_id 2, unbounded_gg_pen.1, unbounded_gg_pen.2, unbounded_exec, ?_⟩
  intro hle
  have hgt := tendsto_norm_unboundedXSeq.eventually
    (Filter.eventually_gt_atTop (barKappa 1 5 100 1 * 1 / (1 - barTheta 1 1 5 100) + 1))
  obtain ⟨j, hj1, hj2⟩ := (hle.and hgt).exists; linarith

/-- Explicit refutation of Lemma `lem:bounded_below_quadratic` (`PDQN.tex` line 1544) on
`C = ℝ^2`: the quadratic model decrease term tends to `-∞` and is not bounded below. -/
theorem lem_bounded_below_quadratic_unbounded_refuted :
    (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed unboundedSet ∧ Convex ℝ unboundedSet ∧
      IsType1Symmetric unboundedSet ∧ IsType2Symmetric unboundedSet ∧
      (interior unboundedSet).Nonempty ∧ ContDiff ℝ ⊤ unboundedObj ∧
      (∀ x, HasGradientAt unboundedObj (unboundedGrad x) x) ∧
      AssumptionHessian unboundedHess 1 1 ∧
      AssumptionGradGrowth unboundedSet unboundedGrad 5 1 10 1 1 100 ∧
      AssumptionPenalty unboundedRho 100 102 1 1 5 1 10 ∧
      IsPDQNExecution unboundedSet 1 unboundedObj unboundedGrad 2 1 100 102 (1 / 2)
        unboundedEps unboundedEps unboundedHess unboundedRho unboundedX0 unboundedX0
        unboundedXSeq unboundedXSeq unboundedXInner unboundedXInner unboundedLInner
        unboundedTermStep unboundedXSeq (fun _ ↦ false) (fun _ ↦ 1) ∧
      ¬ ∃ cB : ℝ, ∀ j : ℕ, 1 ≤ j →
        cB ≤ ⟪unboundedXSeq j - unboundedXSeq (j - 1),
          unboundedGrad (unboundedXSeq (j - 1))⟫_ℝ +
          (1 / 2 : ℝ) * ⟪unboundedXSeq j - unboundedXSeq (j - 1),
            unboundedHess (j - 1) (unboundedXSeq j - unboundedXSeq (j - 1))⟫_ℝ := by
  refine ⟨by norm_num, by norm_num, unbounded_sym.1.1, unbounded_sym.1.2.1, unbounded_sym.1,
    unbounded_sym.2.1, unbounded_sym.2.2, unbounded_grad_obj.1, unbounded_grad_obj.2,
    assumptionHessian_id 2, unbounded_gg_pen.1, unbounded_gg_pen.2, unbounded_exec, ?_⟩
  rintro ⟨cB, hcB⟩
  have hquad_le : ∀ k : ℕ,
      ⟪unboundedXSeq (k + 1) - unboundedXSeq k, unboundedGrad (unboundedXSeq k)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪unboundedXSeq (k + 1) - unboundedXSeq k,
          unboundedHess k (unboundedXSeq (k + 1) - unboundedXSeq k)⟫_ℝ ≤
        -(1 / 16 : ℝ) * (unboundedASeq k) ^ 2 := fun k ↦ by
    have hbds := unboundedASeq_bounds k
    have hba_ge : (1 / 4 : ℝ) * unboundedASeq k ≤ unboundedASeq (k + 1) - unboundedASeq k := by
      have hspec := Nat.find_spec (exists_inner_stop_unbounded k (unboundedASeq k))
      have habs : |unboundedASeq k| = unboundedASeq k := abs_of_nonneg (by linarith [hbds.1])
      have h1 : (1 / 2 : ℝ) * unboundedASeq k *
          (unboundedRho k / (1 + unboundedRho k)) ^ (unboundedStepOf k (unboundedASeq k)) ≤
          unboundedEps k := by simpa [unboundedStepOf, habs] using hspec.2
      have hstop := h1.trans (halfPowSeq_le_half k)
      rw [unboundedASeq]; nlinarith only [hbds.1, hstop]
    have hba_le : unboundedASeq (k + 1) - unboundedASeq k ≤ (1 / 2 : ℝ) * unboundedASeq k := by
      linarith [hbds.2.2]
    simp only [unboundedXSeq, unboundedGrad, unboundedHess, ContinuousLinearMap.id_apply]
    rw [← sub_smul, smul_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanSpace.orthonormal_single.norm_eq_one 0]
    set a := unboundedASeq k; set d := unboundedASeq (k + 1) - a
    have hd_pos : 0 ≤ d := by linarith [hbds.1, hba_ge]
    have hda_neg : d - a ≤ -(1 / 2 : ℝ) * a := by linarith
    have hmul : d * (d - a) ≤ ((1 / 4 : ℝ) * a) * (-(1 / 2 : ℝ) * a) := by
      nlinarith only [hd_pos, hba_ge, hda_neg, hbds.1]
    nlinarith only [hmul]
  have hnorm : Tendsto (fun k : ℕ ↦ (unboundedASeq k) ^ 2) atTop atTop := by
    rw [show (fun k : ℕ ↦ (unboundedASeq k) ^ 2) = fun k ↦ ‖unboundedXSeq k‖ ^ 2 from
      funext fun k ↦ by rw [norm_unboundedXSeq_eq]]
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_unboundedXSeq
  have htend_neg : Tendsto (fun k : ℕ ↦ -(1 / 16 : ℝ) * (unboundedASeq k) ^ 2) atTop atBot := by
    simpa using hnorm.const_mul_atTop_of_neg (by norm_num : (-(1 / 16 : ℝ)) < 0)
  obtain ⟨k, hk⟩ := (htend_neg.eventually (Filter.eventually_lt_atBot cB)).exists
  have hcb := hcB (k + 1) (by omega); simp only [Nat.add_sub_cancel] at hcb; linarith [hquad_le k]

/-- Explicit refutation of Corollary `cor:BCD_boundedness` (`PDQN.tex` line 1652) on `C = ℝ^2`:
the inner iterates `x^{(j)}_\ell` are not uniformly bounded. -/
theorem cor_BCD_boundedness_unbounded_refuted :
    (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed unboundedSet ∧ Convex ℝ unboundedSet ∧
      IsType1Symmetric unboundedSet ∧ IsType2Symmetric unboundedSet ∧
      (interior unboundedSet).Nonempty ∧ ContDiff ℝ ⊤ unboundedObj ∧
      (∀ x, HasGradientAt unboundedObj (unboundedGrad x) x) ∧
      AssumptionHessian unboundedHess 1 1 ∧
      AssumptionGradGrowth unboundedSet unboundedGrad 5 1 10 1 1 100 ∧
      AssumptionPenalty unboundedRho 100 102 1 1 5 1 10 ∧
      IsPDQNExecution unboundedSet 1 unboundedObj unboundedGrad 2 1 100 102 (1 / 2)
        unboundedEps unboundedEps unboundedHess unboundedRho unboundedX0 unboundedX0
        unboundedXSeq unboundedXSeq unboundedXInner unboundedXInner unboundedLInner
        unboundedTermStep unboundedXSeq (fun _ ↦ false) (fun _ ↦ 1) ∧
      (¬ ∃ R : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ unboundedTermStep j →
        ‖unboundedXInner (j - 1) ℓ‖ ≤ R) ∧
      ¬ ∃ R : ℝ, ∀ j ℓ : ℕ, ‖unboundedXInner j ℓ‖ ≤ R := by
  have hactive : ¬ ∃ R : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ unboundedTermStep j →
      ‖unboundedXInner (j - 1) ℓ‖ ≤ R := by
    rintro ⟨R, hR⟩
    obtain ⟨j, hj⟩ := (tendsto_norm_unboundedXSeq.eventually
      (Filter.eventually_gt_atTop (max R ‖unboundedXSeq 0‖))).exists
    cases j with
    | zero => exact absurd (le_max_right R ‖unboundedXSeq 0‖) hj.not_ge
    | succ k =>
      have hterm_ge : 1 ≤ unboundedTermStep (k + 1) := by
        rw [unboundedTermStep, ite_eq_right_iff.mpr (by omega)]
        exact (Nat.find_spec (exists_inner_stop_unbounded k (unboundedASeq k))).1
      have hx : unboundedXSeq (k + 1) = unboundedXInner k (unboundedTermStep (k + 1)) := by
        rw [unboundedXSeq, unboundedXInner, unboundedTermStep, ite_eq_right_iff.mpr (by omega),
          unboundedASeq]; rfl
      have hle := hR (k + 1) (by omega) (unboundedTermStep (k + 1)) hterm_ge le_rfl
      simp only [Nat.add_sub_cancel] at hle
      exact absurd (hx ▸ hle.trans (le_max_left _ _)) hj.not_ge
  refine ⟨by norm_num, by norm_num, unbounded_sym.1.1, unbounded_sym.1.2.1, unbounded_sym.1,
    unbounded_sym.2.1, unbounded_sym.2.2, unbounded_grad_obj.1, unbounded_grad_obj.2,
    assumptionHessian_id 2, unbounded_gg_pen.1, unbounded_gg_pen.2, unbounded_exec, hactive,
    fun ⟨R, hR⟩ ↦ hactive ⟨R, fun j _ ℓ _ _ ↦ hR (j - 1) ℓ⟩⟩

/-- Explicit refutation of Theorem `thm:outer-model-CCAM` (`PDQN.tex` line 1748) on `C = ℝ^2`:
no subsequence of `(x^{(j)}, y^{(j)})` converges. -/
theorem thm_outer_model_CCAM_unbounded_refuted :
    (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed unboundedSet ∧ Convex ℝ unboundedSet ∧
      IsType1Symmetric unboundedSet ∧ IsType2Symmetric unboundedSet ∧
      (interior unboundedSet).Nonempty ∧ ContDiff ℝ ⊤ unboundedObj ∧
      (∀ x, HasGradientAt unboundedObj (unboundedGrad x) x) ∧
      AssumptionHessian unboundedHess 1 1 ∧
      AssumptionGradGrowth unboundedSet unboundedGrad 5 1 10 1 1 100 ∧
      AssumptionPenalty unboundedRho 100 102 1 1 5 1 10 ∧
      IsPDQNExecution unboundedSet 1 unboundedObj unboundedGrad 2 1 100 102 (1 / 2)
        unboundedEps unboundedEps unboundedHess unboundedRho unboundedX0 unboundedX0
        unboundedXSeq unboundedXSeq unboundedXInner unboundedXInner unboundedLInner
        unboundedTermStep unboundedXSeq (fun _ ↦ false) (fun _ ↦ 1) ∧
      ¬ ∃ (φ : ℕ → ℕ) (xStar yStar : EuclideanSpace ℝ (Fin 2)), StrictMono φ ∧
        Tendsto (fun k ↦ (unboundedXSeq (φ k), unboundedXSeq (φ k)))
          atTop (𝓝 (xStar, yStar)) := by
  refine ⟨by norm_num, by norm_num, unbounded_sym.1.1, unbounded_sym.1.2.1, unbounded_sym.1,
    unbounded_sym.2.1, unbounded_sym.2.2, unbounded_grad_obj.1, unbounded_grad_obj.2,
    assumptionHessian_id 2, unbounded_gg_pen.1, unbounded_gg_pen.2, unbounded_exec, ?_⟩
  rintro ⟨φ, xStar, yStar, hφ, hlim⟩
  have hlim_norm := ((continuous_fst.tendsto (xStar, yStar)).comp hlim).norm
  have htend_sub := tendsto_norm_unboundedXSeq.comp hφ.tendsto_atTop
  obtain ⟨k, hk1, hk2⟩ := ((hlim_norm.eventually (eventually_lt_nhds (by linarith :
    ‖xStar‖ < ‖xStar‖ + 1))).and (htend_sub.eventually
      (Filter.eventually_gt_atTop (‖xStar‖ + 1)))).exists
  dsimp only [Function.comp_def] at hk1 hk2; linarith

end UnboundedDomain

/-! ### 3. Disproof of `prop:uniform-penalty-bound` Even on Bounded `C = [-1, 1]^2` -/

section UniformPenaltyBound

/-- Bounded type-2 symmetric box `C = [-1, 1]^2`. -/
def boundedBoxSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, -1 ≤ x i ∧ x i ≤ 1}

/-- Zero objective on `[-1, 1]^2`. -/
def boundedObj (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 0

/-- Zero gradient of `boundedObj`. -/
def boundedGrad (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := 0

/-- Constant identity Hessian approximation `H^{(j)} = I`. -/
def boundedHess (_ : ℕ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Bounded penalty sequence `ρ^{(0)} = 3`, `ρ^{(j)} = 4` for `j ≥ 1`. -/
noncomputable def boundedRho (j : ℕ) : ℝ := if j = 0 then 3 else 4

/-- Inner and agreement tolerance sequence `ε_j = η_j = 2^(-(j+1))`. -/
noncomputable def boundedEps (j : ℕ) : ℝ := halfPowSeq j

/-- Initial primal iterate `x^{(0)} = (100, 0)`. -/
noncomputable def boundedX0 : EuclideanSpace ℝ (Fin 2) :=
  (100 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1

/-- Initial sparse iterate `y^{(0)} = (1, 0)`. -/
noncomputable def boundedY0 : EuclideanSpace ℝ (Fin 2) :=
  (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1

private noncomputable def boundedDSeq : ℕ → ℝ
  | 0 => 99
  | j + 1 => boundedDSeq j / (1 + boundedRho j)

private lemma boundedDSeq_zero : boundedDSeq 0 = 99 := rfl

private lemma boundedDSeq_succ (j : ℕ) :
    boundedDSeq (j + 1) = boundedDSeq j / (1 + boundedRho j) := rfl

/-- Outer primal iterates `x^{(j)} = (1 + d_j, 0)`. -/
noncomputable def boundedXSeq (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (1 + boundedDSeq j) • EuclideanSpace.single (0 : Fin 2) 1

/-- Inner primal iterates `x^{(j)}_\ell`. -/
noncomputable def boundedXInner (j ℓ : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if ℓ = 0 then boundedXSeq j else boundedXSeq (j + 1)

private lemma boundedDSeq_bounds (j : ℕ) :
    0 ≤ boundedDSeq j ∧ boundedDSeq j ≤ 99 ∧ boundedDSeq (j + 1) ≤ 99 / 4 := by
  suffices h : ∀ k, 0 ≤ boundedDSeq k ∧ boundedDSeq k ≤ 99 by
    refine ⟨(h j).1, (h j).2, ?_⟩
    rw [boundedDSeq_succ, boundedRho]
    have h4 : (4 : ℝ) ≤ 1 + if j = 0 then (3 : ℝ) else 4 := by split_ifs <;> norm_num
    exact (div_le_iff₀ (by linarith)).2 (by nlinarith only [(h j).2, h4])
  intro k; induction k with
  | zero => rw [boundedDSeq_zero]; norm_num
  | succ k ih =>
    rw [boundedDSeq_succ, boundedRho]
    have h1 : (1 : ℝ) ≤ 1 + if k = 0 then (3 : ℝ) else 4 := by split_ifs <;> norm_num
    exact ⟨div_nonneg ih.1 (by linarith),
      (div_le_iff₀ (by linarith)).2 (by nlinarith only [ih.2, h1])⟩

private lemma contDiff_boundedObj : ContDiff ℝ ⊤ boundedObj := by
  rw [show boundedObj = fun _ ↦ (0 : ℝ) from rfl]; exact contDiff_const

private lemma hasGradientAt_boundedObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt boundedObj (boundedGrad x) x := by
  rw [show boundedObj = fun _ ↦ (0 : ℝ) from rfl, boundedGrad,
    hasGradientAt_iff_hasFDerivAt, map_zero]
  exact hasFDerivAt_const 0 x

private lemma barKappa_unit_le : barKappa 1 1 2 (Real.sqrt 2) ≤ 1 := by
  rw [barKappa_def]
  have hsqrt1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).2 hsqrt1
  exact max_le le_rfl (max_le (by norm_num) (by linarith))

private lemma assumptionGradGrowth_boundedZero {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hsym1 : IsType1Symmetric C) (hkind : IsNonnegSet C ∨ IsType2Symmetric C)
    (hbdd : BddAbove (norm '' C)) (hle : ∀ x ∈ C, ‖x‖ ≤ Real.sqrt 2)
    (hatt : ∃ x ∈ C, ‖x‖ = Real.sqrt 2) :
    AssumptionGradGrowth C boundedGrad 1 (Real.sqrt 2) 10 1 1 2 := by
  rw [assumptionGradGrowth_def]
  have hcont : Continuous boundedGrad := by
    rw [show boundedGrad = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) from rfl]
    exact continuous_const
  have hth : barTheta 1 1 1 2 = 2 / 3 := by rw [barTheta_def]; norm_num
  refine ⟨⟨hsym1, hkind⟩, hcont, by norm_num, by norm_num, Or.inl ⟨hbdd, hle, fun _ ↦ hatt⟩,
    fun x _ ↦ by rw [boundedGrad, norm_zero]; norm_num,
    fun x _ ↦ by rw [boundedGrad, norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg x),
    by rw [hth]; linarith [barKappa_unit_le]⟩

private lemma assumptionPenalty_bounded :
    AssumptionPenalty boundedRho 2 4 1 1 1 (Real.sqrt 2) 10 := by
  rw [assumptionPenalty_def, tildeTheta_def]
  have hth : barTheta 1 1 1 2 = 2 / 3 := by rw [barTheta_def]; norm_num
  refine ⟨by norm_num, by norm_num, fun j ↦ ?_, by norm_num, by rw [hth]; norm_num,
    by rw [hth]; linarith [barKappa_unit_le], by rw [hth]; linarith [barKappa_unit_le]⟩
  rw [boundedRho]; split_ifs <;> norm_num

private lemma bounded_exec :
    IsPDQNExecution boundedBoxSet 1 boundedObj boundedGrad 2 1 2 4 (1 / 2)
      boundedEps boundedEps boundedHess boundedRho boundedX0 boundedY0
      boundedXSeq (fun _ ↦ boundedY0) boundedXInner (fun _ _ ↦ boundedY0) (fun _ _ ↦ {0})
      (fun _ ↦ 1) (fun _ ↦ boundedY0) (fun _ ↦ false) (fun _ ↦ 29403 / 8) := by
  rw [isPDQNExecution_def]
  have hy0_mem : boundedY0 ∈ boundedBoxSet ∩ cardinalitySet 2 1 := by
    refine ⟨fun i ↦ ?_, mem_cardinalitySet_smul_single_fin2 0 1⟩
    rw [boundedY0]; fin_cases i <;> simp
  have hx0_eq : boundedXSeq 0 = boundedX0 := by
    rw [boundedXSeq, boundedDSeq_zero, boundedX0]; norm_num
  have hmin_of : ∀ j : ℕ, ∃ xm : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x ↦ pdqnModel boundedGrad (boundedHess j) (boundedRho j)
        (boundedXSeq j) x boundedY0) Set.univ xm ∧
      pdqnModel boundedGrad (boundedHess j) (boundedRho j) (boundedXSeq j) xm boundedY0 =
        (1 / 2 : ℝ) * (boundedRho j / (1 + boundedRho j)) * (boundedDSeq j) ^ 2 := fun j ↦ by
    have hρ_pos : 0 < boundedRho j := by rw [boundedRho]; split_ifs <;> norm_num
    have hρ_ne : 1 + boundedRho j ≠ 0 := by linarith
    obtain ⟨xm, hxm_eq, hmin⟩ := exists_isMinOn_pdqnModel_id boundedGrad hρ_pos
      (boundedXSeq j) boundedY0
    have hxm' : xm = (1 + boundedDSeq j / (1 + boundedRho j)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [hxm_eq, boundedGrad, boundedXSeq, boundedY0]; ext i
      simp only [sub_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hρ_ne]; ring
    have hval : pdqnModel boundedGrad (boundedHess j) (boundedRho j)
        (boundedXSeq j) xm boundedY0 =
        (1 / 2 : ℝ) * (boundedRho j / (1 + boundedRho j)) * (boundedDSeq j) ^ 2 := by
      rw [pdqnModel_def, boundedGrad, boundedHess, boundedXSeq, boundedY0, hxm']
      simp only [ContinuousLinearMap.id_apply, inner_zero_right, zero_add]
      rw [← sub_smul, ← sub_smul, real_inner_self_eq_norm_sq, norm_smul_single,
        norm_smul_single, sq_abs, sq_abs]; field_simp [hρ_ne]; ring
    exact ⟨xm, hmin, hval⟩
  obtain ⟨xm0, hxm0, hval0⟩ := hmin_of 0
  rw [hx0_eq, boundedRho] at hxm0 hval0; rw [boundedDSeq_zero] at hval0
  have hmin0 : ∃ xm : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x ↦ pdqnModel boundedGrad (boundedHess 0) (boundedRho 0)
        boundedX0 x boundedY0) Set.univ xm ∧
      max (boundedObj boundedX0)
        (max (pdqnModel boundedGrad (boundedHess 0) (boundedRho 0)
          boundedX0 xm boundedY0) 1) ≤ (29403 / 8 : ℝ) ∧ (0 : ℝ) < 29403 / 8 := by
    rw [boundedRho]; norm_num at hval0
    exact ⟨xm0, hxm0, by simp [boundedObj, hval0]; norm_num, by norm_num⟩
  refine ⟨hasGradientAt_boundedObj, by norm_num, by norm_num, by norm_num,
    by rw [boundedRho]; norm_num, by rw [boundedRho]; norm_num,
    halfPowSeq_antitone, halfPowSeq_pos, halfPowSeq_tendsto,
    halfPowSeq_antitone, halfPowSeq_pos, halfPowSeq_tendsto,
    by norm_num, by norm_num, hy0_mem, hx0_eq, rfl, rfl, hmin0, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hj)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hk_pos : 0 < boundedRho k := by rw [boundedRho]; split_ifs <;> norm_num
  have hk_ne : 1 + boundedRho k ≠ 0 := by linarith
  have hgrad_step : gradXpdqnModel boundedGrad (boundedHess k) (boundedRho k)
      (boundedXSeq k) (boundedXInner k 1) boundedY0 = 0 := by
    rw [gradXpdqnModel_def, boundedGrad, boundedHess, boundedXSeq,
      boundedXInner, ite_eq_right_iff.mpr (by omega), boundedXSeq, boundedY0, boundedDSeq_succ]
    simp only [ContinuousLinearMap.id_apply, zero_add]
    rw [← sub_smul, ← sub_smul, smul_smul, ← add_smul]
    have hc : (1 + boundedDSeq k / (1 + boundedRho k) - (1 + boundedDSeq k)) +
        boundedRho k * (1 + boundedDSeq k / (1 + boundedRho k) - 1) = 0 := by
      field_simp [hk_ne]; ring
    rw [hc, zero_smul]
  have hinner_step : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 1 →
      IsPDQNInnerStep boundedBoxSet 1 boundedGrad (boundedHess k) (boundedRho k)
        (boundedXSeq k) boundedY0 (boundedXInner k ℓ) boundedY0 ({0} : Finset (Fin 2)) := by
    intro ℓ hℓ1 hℓ2; obtain rfl : ℓ = 1 := le_antisymm hℓ2 hℓ1
    refine isPDQNInnerStep_id_coord0 hk_pos.le (by norm_num : (1 : ℝ) ≠ 0) rfl
      hgrad_step hy0_mem (supportSet_smul_single_zero_subset _) (fun y hy hsub ↦ ?_)
    have hy_box := hy.1 0; have hy_zero1 := apply_one_eq_zero_of_subset_zero hsub
    rw [norm_sq_fin2, norm_sq_fin2, boundedXInner, ite_eq_right_iff.mpr (by omega),
      boundedXSeq, boundedY0]
    simp [hy_zero1]
    nlinarith only [hy_box.2, (boundedDSeq_bounds (k + 1)).1]
  have hstop : ‖gradXpdqnModel boundedGrad (boundedHess k) (boundedRho k) (boundedXSeq k)
      (boundedXInner k 1) boundedY0‖ ≤ boundedEps k := by
    rw [hgrad_step, norm_zero]; exact (halfPowSeq_pos k).le
  have hx_eq : boundedXSeq (k + 1) = boundedXInner k 1 := by
    rw [boundedXInner, ite_eq_right_iff.mpr (by omega)]
  obtain ⟨xmNext, hxmNext_min, hxmNext_val⟩ := hmin_of (k + 1)
  have hxmNext_le : pdqnModel boundedGrad (boundedHess (k + 1)) (boundedRho (k + 1))
      (boundedXSeq (k + 1)) xmNext boundedY0 ≤ 29403 / 8 := by
    rw [hxmNext_val, show boundedRho (k + 1) / (1 + boundedRho (k + 1)) = 4 / 5 by
      rw [boundedRho]; norm_num]
    have hsq : (boundedDSeq (k + 1)) ^ 2 ≤ (99 / 4 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [(boundedDSeq_bounds (k + 1)).1]) (boundedDSeq_bounds k).2.2
    nlinarith only [hsq]
  have hgap : ‖boundedXSeq (k + 1) - boundedY0‖ ≤
      (1 / 2 : ℝ) * ‖boundedXSeq k - boundedY0‖ + boundedEps (k + 1) := by
    have hnorm_gap : ∀ m, ‖boundedXSeq m - boundedY0‖ = boundedDSeq m := fun m ↦ by
      rw [boundedXSeq, boundedY0, ← sub_smul, norm_smul_single,
        show 1 + boundedDSeq m - 1 = boundedDSeq m by ring,
        abs_of_nonneg (boundedDSeq_bounds m).1]
    rw [hnorm_gap (k + 1), hnorm_gap k, boundedDSeq_succ, boundedRho]
    have heta : 0 < boundedEps (k + 1) := halfPowSeq_pos (k + 1)
    have hd_nn := (boundedDSeq_bounds k).1
    split_ifs <;> [nlinarith only [heta, hd_nn]; nlinarith only [heta, hd_nn]]
  refine ⟨trivial, le_rfl, hinner_step, fun _ h1 h2 ↦ absurd h2 (by omega), hstop,
    by rw [boundedRho, boundedRho, ite_eq_right_iff.mpr (by omega)]; split_ifs <;> norm_num,
    hx_eq, trivial, ⟨xmNext, hxmNext_min, ?_⟩, rfl, ⟨xmNext, hxmNext_min, ?_⟩⟩
  · exact ⟨fun h ↦ absurd h Bool.false_ne_true,
      fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩
  · rw [boundedObj]; symm; exact max_eq_left (max_le (by norm_num) hxmNext_le)

/-- Explicit refutation of Proposition `prop:uniform-penalty-bound` (`PDQN.tex` lines 1473-1487)
even on the bounded type-2 symmetric set `C = [-1, 1]^2` (`ζ = √2`): at both `j = 0` and `j = 1`,
`Φ_{(ρ^{(j)}, x^{(j)})}(x^{(j)}, y^{(j)}) > Υ`. -/
theorem prop_uniform_penalty_bound_refuted :
    (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed boundedBoxSet ∧ Convex ℝ boundedBoxSet ∧
      IsType1Symmetric boundedBoxSet ∧ IsType2Symmetric boundedBoxSet ∧
      (interior boundedBoxSet).Nonempty ∧ BddAbove (norm '' boundedBoxSet) ∧
      (∀ x ∈ boundedBoxSet, ‖x‖ ≤ Real.sqrt 2) ∧ (∃ x ∈ boundedBoxSet, ‖x‖ = Real.sqrt 2) ∧
      ContDiff ℝ ⊤ boundedObj ∧ (∀ x, HasGradientAt boundedObj (boundedGrad x) x) ∧
      AssumptionHessian boundedHess 1 1 ∧
      AssumptionGradGrowth boundedBoxSet boundedGrad 1 (Real.sqrt 2) 10 1 1 2 ∧
      AssumptionPenalty boundedRho 2 4 1 1 1 (Real.sqrt 2) 10 ∧
      IsPDQNExecution boundedBoxSet 1 boundedObj boundedGrad 2 1 2 4 (1 / 2)
        boundedEps boundedEps boundedHess boundedRho boundedX0 boundedY0
        boundedXSeq (fun _ ↦ boundedY0) boundedXInner (fun _ _ ↦ boundedY0) (fun _ _ ↦ {0})
        (fun _ ↦ 1) (fun _ ↦ boundedY0) (fun _ ↦ false) (fun _ ↦ 29403 / 8) ∧
      (⨆ k : ℕ, (boundedEps k) ^ 2) = (1 / 2 : ℝ) ^ 2 ∧
      pdqnModel boundedGrad (boundedHess 0) (boundedRho 0)
        (boundedXSeq 0) (boundedXSeq 0) boundedY0 >
        (1 / 2 : ℝ) * 4 * (10 + 1) ^ 2 * (Real.sqrt 2) ^ 2 +
          (1 / (2 * (1 + 2))) * (1 / 2 : ℝ) ^ 2 ∧
      pdqnModel boundedGrad (boundedHess 1) (boundedRho 1)
        (boundedXSeq 1) (boundedXSeq 1) boundedY0 >
        (1 / 2 : ℝ) * 4 * (10 + 1) ^ 2 * (Real.sqrt 2) ^ 2 +
          (1 / (2 * (1 + 2))) * (1 / 2 : ℝ) ^ 2 ∧
      ¬ (∀ j : ℕ, pdqnModel boundedGrad (boundedHess j) (boundedRho j)
          (boundedXSeq j) (boundedXSeq j) boundedY0 ≤
        (1 / 2 : ℝ) * 4 * (10 + 1) ^ 2 * (Real.sqrt 2) ^ 2 +
          (1 / (2 * (1 + 2))) * (⨆ k : ℕ, (boundedEps k) ^ 2)) := by
  have hsym2 : IsType2Symmetric boundedBoxSet := isType2Symmetric_symCoordBox 1
  have hsym1 := hsym2.1
  have hrad := symCoordBox_radius (by norm_num : (0 : ℝ) ≤ 1)
  simp only [one_mul] at hrad
  have hsup : (⨆ k : ℕ, (boundedEps k) ^ 2) = (1 / 2 : ℝ) ^ 2 := by
    have hle : ∀ k : ℕ, (boundedEps k) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun k ↦ by
      have hk : boundedEps k ≤ 1 / 2 := halfPowSeq_le_half k
      have hp : 0 < boundedEps k := halfPowSeq_pos k
      nlinarith only [hk, hp]
    refine le_antisymm (ciSup_le hle) ?_
    have hbd : BddAbove (Set.range fun k : ℕ ↦ (boundedEps k) ^ 2) :=
      ⟨(1 / 2 : ℝ) ^ 2, by rintro _ ⟨k, rfl⟩; exact hle k⟩
    calc (1 / 2 : ℝ) ^ 2 = (boundedEps 0) ^ 2 := by rw [boundedEps, halfPowSeq]; norm_num
      _ ≤ ⨆ k : ℕ, (boundedEps k) ^ 2 := le_ciSup hbd 0
  have hval0 : pdqnModel boundedGrad (boundedHess 0) (boundedRho 0)
      (boundedXSeq 0) (boundedXSeq 0) boundedY0 >
      (1 / 2 : ℝ) * 4 * (10 + 1) ^ 2 * (Real.sqrt 2) ^ 2 +
        (1 / (2 * (1 + 2))) * (1 / 2 : ℝ) ^ 2 := by
    rw [pdqnModel_def, boundedXSeq, boundedY0, boundedRho, boundedDSeq_zero]
    simp only [sub_self, inner_zero_left, map_zero, mul_zero, zero_add]
    rw [← sub_smul, norm_smul_single, Real.sq_sqrt (by norm_num)]; norm_num
  have hval1 : pdqnModel boundedGrad (boundedHess 1) (boundedRho 1)
      (boundedXSeq 1) (boundedXSeq 1) boundedY0 >
      (1 / 2 : ℝ) * 4 * (10 + 1) ^ 2 * (Real.sqrt 2) ^ 2 +
        (1 / (2 * (1 + 2))) * (1 / 2 : ℝ) ^ 2 := by
    have hd1 : boundedDSeq 1 = 99 / 4 := by
      rw [boundedDSeq_succ, boundedDSeq_zero, boundedRho]; norm_num
    rw [pdqnModel_def, boundedXSeq, boundedY0, boundedRho, hd1]
    simp only [sub_self, inner_zero_left, map_zero, mul_zero, zero_add]
    rw [← sub_smul, norm_smul_single, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, hsym1.1, hsym1.2.1, hsym1, hsym2,
    interior_nonempty_symCoordBox (by norm_num), hrad.1, hrad.2.1, hrad.2.2,
    contDiff_boundedObj, hasGradientAt_boundedObj, assumptionHessian_id 2,
    assumptionGradGrowth_boundedZero hsym1 (Or.inr hsym2) hrad.1 hrad.2.1 hrad.2.2,
    assumptionPenalty_bounded, bounded_exec, hsup, hval0, hval1,
    fun h ↦ absurd (h 0) (by linarith [hsup, hval0])⟩

end UniformPenaltyBound

/-! ### 4. Disproof of `thm:BCD_convergence`(ii) (`PDQN.tex` lines 1676-1688) -/

section BCDConvergence

/-- Bounded type-2 symmetric box `C = [-10, 10]^2`. -/
def bcdSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, -10 ≤ x i ∧ x i ≤ 10}

/-- Linear objective `f(x) = -5 x₁`. -/
def bcdObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -5 * x 1

/-- Constant gradient `g(x) = (0, -5)` of `bcdObj`. -/
noncomputable def bcdGrad (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-5 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1

/-- Identity Hessian approximation `H = I`. -/
def bcdHess : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Initial sparse point `y_0 = (1, 0)`. -/
noncomputable def bcdY0 : EuclideanSpace ℝ (Fin 2) :=
  (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1

/-- Inner primal sequence `x_\ell = ((10/11)^\ell, 5/11)` for `ℓ ≥ 1`. -/
noncomputable def bcdXInner (ℓ : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(10 / 11 : ℝ) ^ ℓ, (5 / 11 : ℝ)]

/-- Inner sparse sequence `y_\ell = ((10/11)^\ell, 0)`. -/
noncomputable def bcdYInner (ℓ : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (10 / 11 : ℝ) ^ ℓ • EuclideanSpace.single (0 : Fin 2) 1

/-- Constant candidate support `L_\ell = {0}`. -/
def bcdLInner (_ : ℕ) : Finset (Fin 2) := {0}

/-- Limit primal point `x* = (0, 5/11)`. -/
noncomputable def bcdXStar : EuclideanSpace ℝ (Fin 2) :=
  (5 / 11 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1

/-- Limit sparse point `y* = (0, 0)`. -/
noncomputable def bcdYStar : EuclideanSpace ℝ (Fin 2) := 0

private lemma bcd_inner_seq :
    IsPDQNInnerSeq bcdSet 1 bcdGrad bcdHess 10 0 bcdY0 bcdXInner bcdYInner bcdLInner := by
  rw [isPDQNInnerSeq_def]
  have hy0_mem : bcdY0 ∈ bcdSet ∩ cardinalitySet 2 1 := by
    rw [bcdY0]; refine ⟨fun i ↦ ?_, mem_cardinalitySet_smul_single_fin2 0 1⟩
    (fin_cases i <;> simp); norm_num
  refine ⟨hy0_mem, by rw [bcdYInner, bcdY0, pow_zero], fun ℓ hℓ ↦ ?_⟩
  have hgrad : gradXpdqnModel bcdGrad bcdHess 10 0 (bcdXInner ℓ) (bcdYInner (ℓ - 1)) = 0 := by
    rw [gradXpdqnModel_def, bcdGrad, bcdHess, bcdXInner, bcdYInner]
    ext i; simp only [ContinuousLinearMap.id_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, PiLp.single_apply]
    have hpow : (10 / 11 : ℝ) ^ ℓ = (10 / 11 : ℝ) * (10 / 11 : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    fin_cases i <;> simp [hpow] <;> ring
  have hy_mem : bcdYInner ℓ ∈ bcdSet ∩ cardinalitySet 2 1 := by
    rw [bcdYInner]; refine ⟨fun i ↦ ?_, mem_cardinalitySet_smul_single_fin2 0 _⟩
    have hpow_nn : 0 ≤ (10 / 11 : ℝ) ^ ℓ := pow_nonneg (by norm_num) ℓ
    have hpow_le : (10 / 11 : ℝ) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    (fin_cases i <;> simp); constructor <;> linarith
  refine isPDQNInnerStep_id_coord0 (by norm_num : (0 : ℝ) ≤ 10)
    (pow_ne_zero _ (by norm_num) : (10 / 11 : ℝ) ^ (ℓ - 1) ≠ 0) (by rw [bcdYInner])
    hgrad hy_mem (by rw [bcdYInner]; exact supportSet_smul_single_zero_subset _)
    fun y _ hsub ↦ ?_
  have hy_zero1 := apply_one_eq_zero_of_subset_zero hsub
  rw [norm_sq_fin2, norm_sq_fin2, bcdXInner, bcdYInner]
  simp [hy_zero1]
  linarith [sq_nonneg ((10 / 11 : ℝ) ^ ℓ - y 0)]

/-- Explicit refutation of Theorem `thm:BCD_convergence`(ii) (`PDQN.tex` lines 1676-1688): even on
the bounded type-2 symmetric box `C = [-10, 10]^2` under Assumptions 1–3, the inner sequence
converges to `(x*, y*) = ((0, 5/11), (0, 0))`, where `x* ∈ C ∩ C_1` yet
`Φ(x*, x*) < Φ(x*, y*)`, so `y*` is not a `y`-block minimizer over `C ∩ C_1`. -/
theorem thm_BCD_convergence_ii_refuted :
    (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧ IsClosed bcdSet ∧ Convex ℝ bcdSet ∧
      IsType1Symmetric bcdSet ∧ IsType2Symmetric bcdSet ∧ (interior bcdSet).Nonempty ∧
      BddAbove (norm '' bcdSet) ∧
      (∀ x ∈ bcdSet, ‖x‖ ≤ 10 * Real.sqrt 2) ∧ (∃ x ∈ bcdSet, ‖x‖ = 10 * Real.sqrt 2) ∧
      ContDiff ℝ ⊤ bcdObj ∧ (∀ x, HasGradientAt bcdObj (bcdGrad x) x) ∧
      AssumptionHessian (fun _ ↦ bcdHess) 1 1 ∧
      AssumptionGradGrowth bcdSet bcdGrad 5 (10 * Real.sqrt 2) 10 1 1 10 ∧
      AssumptionPenalty (fun _ ↦ (10 : ℝ)) 10 12 1 1 5 (10 * Real.sqrt 2) 10 ∧
      IsPDQNInnerSeq bcdSet 1 bcdGrad bcdHess 10 0 bcdY0 bcdXInner bcdYInner bcdLInner ∧
      Tendsto (fun ℓ ↦ (bcdXInner ℓ, bcdYInner ℓ)) atTop (𝓝 (bcdXStar, bcdYStar)) ∧
      bcdXStar ∈ bcdSet ∩ cardinalitySet 2 1 ∧
      pdqnModel bcdGrad bcdHess 10 0 bcdXStar bcdXStar <
        pdqnModel bcdGrad bcdHess 10 0 bcdXStar bcdYStar ∧
      ¬ (∀ y ∈ bcdSet ∩ cardinalitySet 2 1,
        pdqnModel bcdGrad bcdHess 10 0 bcdXStar bcdYStar ≤
          pdqnModel bcdGrad bcdHess 10 0 bcdXStar y) := by
  have hsym2 : IsType2Symmetric bcdSet := isType2Symmetric_symCoordBox 10
  have hsym1 := hsym2.1
  have hrad := symCoordBox_radius (by norm_num : (0 : ℝ) ≤ 10)
  have hobj_inner : bcdObj = fun x ↦ ⟪(-5 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1, x⟫_ℝ := by
    ext x; rw [bcdObj, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hlin := contDiff_inner_const ((-5 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1)
  have hcont_obj : ContDiff ℝ ⊤ bcdObj := by rw [hobj_inner]; exact hlin.1
  have hgrad_obj : ∀ x, HasGradientAt bcdObj (bcdGrad x) x := fun x ↦ by
    rw [hobj_inner, bcdGrad]; exact hlin.2 x
  have hsqrt1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hkappa_le : barKappa 1 5 10 (10 * Real.sqrt 2) ≤ 15 / 11 := by
    rw [barKappa_def]
    have hdiv : 5 / (10 * Real.sqrt 2) ≤ 5 :=
      (div_le_iff₀ (by positivity)).2 (by nlinarith only [hsqrt1])
    exact max_le (by norm_num) (max_le (by norm_num) (by linarith))
  have hth : barTheta 1 1 5 10 = 6 / 11 := by rw [barTheta_def]; norm_num
  have hgg : AssumptionGradGrowth bcdSet bcdGrad 5 (10 * Real.sqrt 2) 10 1 1 10 := by
    rw [assumptionGradGrowth_def]
    have hcont_g : Continuous bcdGrad := by
      rw [show bcdGrad = fun _ ↦ (-5 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from rfl]
      exact continuous_const
    have hgnorm : ∀ x, ‖bcdGrad x‖ = 5 := fun x ↦ by rw [bcdGrad, norm_smul_single]; norm_num
    refine ⟨⟨hsym1, Or.inr hsym2⟩, hcont_g, by norm_num, by norm_num,
      Or.inl ⟨hrad.1, hrad.2.1, fun _ ↦ hrad.2.2⟩, fun x _ ↦ (hgnorm x).le, fun x hx ↦ ?_,
      by rw [hth]; linarith⟩
    have h10 : 10 ≤ ‖x‖ := by nlinarith only [hx, hsqrt1]
    exact (hgnorm x).trans_le (by linarith)
  have hpen : AssumptionPenalty (fun _ ↦ (10 : ℝ)) 10 12 1 1 5 (10 * Real.sqrt 2) 10 := by
    rw [assumptionPenalty_def, tildeTheta_def]
    refine ⟨by norm_num, by norm_num, fun _ ↦ ⟨le_rfl, by norm_num⟩,
      by norm_num, by rw [hth]; norm_num, by rw [hth]; linarith, by rw [hth]; linarith⟩
  have hpow : Tendsto (fun ℓ : ℕ ↦ (10 / 11 : ℝ) ^ ℓ) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim_y : Tendsto bcdYInner atTop (𝓝 bcdYStar) := by
    change Tendsto (fun ℓ ↦ (10 / 11 : ℝ) ^ ℓ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) _ _
    simpa [bcdYStar] using hpow.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hlim_x : Tendsto bcdXInner atTop (𝓝 bcdXStar) := by
    have heq : bcdXInner = fun ℓ ↦ bcdXStar + bcdYInner ℓ := by
      ext ℓ i; rw [bcdXInner, bcdXStar, bcdYInner]; fin_cases i <;> simp
    rw [heq]; simpa [bcdYStar] using (tendsto_const_nhds (x := bcdXStar)).add hlim_y
  have hxstar_mem : bcdXStar ∈ bcdSet ∩ cardinalitySet 2 1 := by
    rw [bcdXStar]; refine ⟨fun i ↦ ?_, mem_cardinalitySet_smul_single_fin2 1 _⟩
    (fin_cases i <;> simp); norm_num
  have hlt : pdqnModel bcdGrad bcdHess 10 0 bcdXStar bcdXStar <
      pdqnModel bcdGrad bcdHess 10 0 bcdXStar bcdYStar := by
    rw [pdqnModel_def, pdqnModel_def, bcdYStar, bcdXStar]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero]
    have hnorm_pos : 0 < ‖(5 / 11 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 := by
      rw [norm_smul_single]; norm_num
    linarith
  refine ⟨by norm_num, by norm_num, hsym1.1, hsym1.2.1, hsym1, hsym2,
    interior_nonempty_symCoordBox (by norm_num), hrad.1, hrad.2.1, hrad.2.2,
    hcont_obj, hgrad_obj, assumptionHessian_id 2, hgg, hpen, bcd_inner_seq,
    hlim_x.prodMk_nhds hlim_y, hxstar_mem, hlt, fun h ↦ absurd (h bcdXStar hxstar_mem) hlt.not_ge⟩

end BCDConvergence

/-! ### 5. Joint Non-Vacuity Witnesses -/

section NonVacuity

private def unitNonnegBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1}

private def trivialLInner (_ _ : ℕ) : Finset (Fin 2) := {1}

private lemma nonvac_type1_exec :
    IsPDQNExecution unitNonnegBox 1 boundedObj boundedGrad 2 1 2 4 (1 / 2)
      boundedEps boundedEps boundedHess boundedRho 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) trivialLInner (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ false) (fun _ ↦ 1) := by
  rw [isPDQNExecution_def]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitNonnegBox ∩ cardinalitySet 2 1 :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, zero_mem_cardinalitySet 2 1⟩
  have hmin_zero : ∀ j : ℕ, IsMinOn
      (fun x ↦ pdqnModel boundedGrad (boundedHess j) (boundedRho j) 0 x 0) Set.univ 0 := fun j ↦
    isMinOn_pdqnModel_id_of_gradX_eq_zero boundedGrad
      (by rw [boundedRho]; split_ifs <;> norm_num) 0 0 0
      (by rw [gradXpdqnModel_def, boundedGrad]; simp)
  have hmin0 : ∃ xm : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x ↦ pdqnModel boundedGrad (boundedHess 0) (boundedRho 0) 0 x 0) Set.univ xm ∧
      max (boundedObj 0)
        (max (pdqnModel boundedGrad (boundedHess 0) (boundedRho 0) 0 xm 0) 1) ≤ (1 : ℝ) ∧
      (0 : ℝ) < 1 :=
    ⟨0, hmin_zero 0, by simp [boundedObj, pdqnModel_def, boundedGrad], by norm_num⟩
  refine ⟨hasGradientAt_boundedObj, by norm_num, by norm_num, by norm_num,
    by rw [boundedRho]; norm_num, by rw [boundedRho]; norm_num,
    halfPowSeq_antitone, halfPowSeq_pos, halfPowSeq_tendsto,
    halfPowSeq_antitone, halfPowSeq_pos, halfPowSeq_tendsto,
    by norm_num, by norm_num, h0_mem, rfl, rfl, rfl, hmin0, fun j hj ↦ ?_⟩
  have hρ_pos : 0 < boundedRho (j - 1) := by rw [boundedRho]; split_ifs <;> norm_num
  have hstep : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 1 →
      IsPDQNInnerStep unitNonnegBox 1 boundedGrad (boundedHess (j - 1)) (boundedRho (j - 1))
        0 0 0 0 (trivialLInner (j - 1) ℓ) := fun ℓ _ _ ↦ by
    rw [isPDQNInnerStep_def]
    have hgrad0 : gradXpdqnModel boundedGrad (boundedHess (j - 1)) (boundedRho (j - 1)) 0 0 0 =
        0 := by rw [gradXpdqnModel_def, boundedGrad]; simp
    have hsup : trivialLInner (j - 1) ℓ =
        supportSet (0 : EuclideanSpace ℝ (Fin 2)) ∪ permSegment (Equiv.refl (Fin 2)) 2 2 := by
      rw [trivialLInner, supportSet_zero, Finset.empty_union, permSegment_def,
        ite_eq_left_iff.mpr (by omega)]
      ext k; fin_cases k <;> simp
    refine ⟨fun x ↦ hmin_zero (j - 1) trivial,
      ⟨Equiv.refl (Fin 2), by rw [hgrad0]; exact isSortingPerm_symTransform_neg_zero,
        2, by norm_num, by norm_num, hsup, by rw [trivialLInner]; simp⟩,
      h0_mem, by simp [supportSet_zero], fun y _ _ ↦ ?_⟩
    rw [pdqnModel_def, pdqnModel_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hρ_pos.le)
      (sq_nonneg ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖)]
  have hρ_rec : boundedRho j = max 2 (min (2 * boundedRho (j - 1)) 4) := by
    rw [boundedRho, boundedRho]; have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]; split_ifs <;> norm_num
  refine ⟨rfl, le_rfl, hstep, fun _ _ h2 ↦ absurd h2 (by omega),
    by rw [gradXpdqnModel_def, boundedGrad]
       simp only [sub_self, map_zero, add_zero, smul_zero, norm_zero]
       exact (halfPowSeq_pos (j - 1)).le,
    hρ_rec, rfl, rfl, ⟨0, hmin_zero j, ?_⟩, rfl,
    ⟨0, hmin_zero j, by simp [boundedObj, pdqnModel_def, boundedGrad]⟩⟩
  simp only [Bool.false_eq_true, pdqnModel_def, boundedGrad, sub_self, inner_zero_left,
    map_zero, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero, zero_add]
  have heta : 0 < boundedEps j := halfPowSeq_pos j
  exact ⟨False.elim, fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩

/-- Joint non-vacuity witness for the bounded type-2 symmetric setting (`s < n`, nonempty
interior, `ContDiff`, Assumptions 1–3, and `IsPDQNExecution`). -/
theorem nonvacuity_type2_bounded_joint_satisfiability :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (s : ℕ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (r cHat ρmin ρmax τ γ ζ c lamMin lamMax : ℝ) (ε η : ℕ → ℝ)
      (H : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (ρ : ℕ → ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 2))
      (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (LInner : ℕ → ℕ → Finset (Fin 2)) (termStep : ℕ → ℕ)
      (y0Inner : ℕ → EuclideanSpace ℝ (Fin 2)) (restartFlag : ℕ → Bool)
      (upsilon : ℕ → ℝ),
      0 < s ∧ s < 2 ∧ IsType1Symmetric C ∧ IsType2Symmetric C ∧ (interior C).Nonempty ∧
      BddAbove (norm '' C) ∧ ContDiff ℝ ⊤ f ∧ AssumptionHessian H lamMin lamMax ∧
      AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin ∧
      AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c ∧
      IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
        LInner termStep y0Inner restartFlag upsilon := by
  obtain ⟨h1, h2, _, _, hsym1, hsym2, hint, hbdd, _, _, hcont, _, hhess, hgg, hpen, hexec, _⟩ :=
    prop_uniform_penalty_bound_refuted
  exact ⟨boundedBoxSet, 1, boundedObj, boundedGrad, 2, 1, 2, 4, 1 / 2, 1, Real.sqrt 2,
    10, 1, 1, boundedEps, boundedEps, boundedHess, boundedRho, boundedX0, boundedY0,
    boundedXSeq, fun _ ↦ boundedY0, boundedXInner, fun _ _ ↦ boundedY0, fun _ _ ↦ {0},
    fun _ ↦ 1, fun _ ↦ boundedY0, fun _ ↦ false, fun _ ↦ 29403 / 8,
    h1, h2, hsym1, hsym2, hint, hbdd, hcont, hhess, hgg, hpen, hexec⟩

/-- Joint non-vacuity witness for the bounded nonnegative type-1 symmetric setting (`[0, 1]^2`,
`s < n`, nonempty interior, `ContDiff`, Assumptions 1–3, and `IsPDQNExecution`). -/
theorem nonvacuity_type1_nonneg_joint_satisfiability :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (s : ℕ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (r cHat ρmin ρmax τ γ ζ c lamMin lamMax : ℝ) (ε η : ℕ → ℝ)
      (H : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (ρ : ℕ → ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 2))
      (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (LInner : ℕ → ℕ → Finset (Fin 2)) (termStep : ℕ → ℕ)
      (y0Inner : ℕ → EuclideanSpace ℝ (Fin 2)) (restartFlag : ℕ → Bool)
      (upsilon : ℕ → ℝ),
      0 < s ∧ s < 2 ∧ IsType1Symmetric C ∧ IsNonnegSet C ∧ (interior C).Nonempty ∧
      BddAbove (norm '' C) ∧ ContDiff ℝ ⊤ f ∧ AssumptionHessian H lamMin lamMax ∧
      AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin ∧
      AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c ∧
      IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
        LInner termStep y0Inner restartFlag upsilon := by
  have hsym1 : IsType1Symmetric unitNonnegBox := isType1Symmetric_coordBox 0 1
  have hnn : IsNonnegSet unitNonnegBox := by
    rw [isNonnegSet_def]; exact fun x hx i ↦ (hx i).1
  have hint : (interior unitNonnegBox).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    refine ⟨p, mem_interior.2 ⟨Metric.ball p (1 / 4), fun x hx i ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hi : |x i - 1 / 2| ≤ 1 / 4 := by
      have hle := (PiLp.norm_apply_le (x - p) i).trans hx.le
      rw [Real.norm_eq_abs, PiLp.sub_apply] at hle; exact hle
    have hab := abs_le.1 hi; constructor <;> linarith
  have hrad_le : ∀ x ∈ unitNonnegBox, ‖x‖ ≤ Real.sqrt 2 := fun x hx ↦
    norm_le_sqrt_two_mul_coordBox (by norm_num : (0 : ℝ) ≤ 1)
      (fun i ↦ ⟨by linarith [(hx i).1], (hx i).2⟩) |>.trans_eq (one_mul _)
  have hbdd : BddAbove (norm '' unitNonnegBox) :=
    ⟨Real.sqrt 2, by rintro _ ⟨x, hx, rfl⟩; exact hrad_le x hx⟩
  have hatt : ∃ x ∈ unitNonnegBox, ‖x‖ = Real.sqrt 2 := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun i ↦ by simp, ?_⟩
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [norm_sq_fin2, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1 hsq
  exact ⟨unitNonnegBox, 1, boundedObj, boundedGrad, 2, 1, 2, 4, 1 / 2, 1, Real.sqrt 2,
    10, 1, 1, boundedEps, boundedEps, boundedHess, boundedRho, 0, 0,
    fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, trivialLInner, fun _ ↦ 1,
    fun _ ↦ 0, fun _ ↦ false, fun _ ↦ 1,
    by norm_num, by norm_num, hsym1, hnn, hint, hbdd, contDiff_boundedObj,
    assumptionHessian_id 2, assumptionGradGrowth_boundedZero hsym1 (Or.inl hnn) hbdd hrad_le hatt,
    assumptionPenalty_bounded, nonvac_type1_exec⟩

end NonVacuity

end Papers.arxiv_2601_12383
