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
public import Papers.arxiv_2601_12383.PrelimsTheory
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Boundedness, Inner-Loop Convergence, and Bounded-Domain Outer Subsequences

Joint non-vacuity of Assumptions 1–3 and Algorithm 1 (`PD-QN`), sharp bounded-`C` uniform iterate
and penalty bounds, autonomous boundedness, lower boundedness of the quadratic decrease sequence,
boundedness and convergence of the inner BCD loop, and subsequential outer convergence (parts (i),
(ii), and the vanishing inner-termination gradient clause of (iii)) for `arXiv:2601.12383v1`, using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Joint non-vacuity**: `assumptions_jointly_inhabited_bounded`,
  `assumptions_jointly_inhabited_unbounded`.
- **Bounded-`C` uniform bound and autonomous boundedness**:
  `lem_uniform_bound_boundedC_recurrence`, `lem_uniform_bound_boundedC_decay`,
  `lem_uniform_bound_boundedC_invariance`, `lem_uniform_bound_boundedC_all_le`,
  `lem_uniform_bound_boundedC`, `cor_autbd_boundedC`.
- **Repaired penalty bound, quadratic lower bound, and inner boundedness**:
  `prop_uniform_penalty_bound_after_entrance`, `lem_bounded_below_quadratic_boundedC`,
  `cor_BCD_boundedness_boundedC`.
- **Inner-loop BCD convergence**: `thm_BCD_convergence_i`, `innerStep_y_model_decrease`,
  `innerStep_gradX_eq`, `tendsto_gradXpdqnModel_innerSeq`, `thm_BCD_convergence_iii`.
- **Subsequential outer convergence**: `thm_outer_model_CCAM_i_ii_boundedC`,
  `thm_outer_model_CCAM_iii_grad_tendsto_zero`.

## Source correspondence

Formalizes the sound bounded-`C` and unconditional outer-gradient results of Sections 4.1–4.4 of
`PDQN.tex` (`arXiv:2601.12383v1`): Assumptions `assumption_hessian`, `assGrad`, and
`assumption_penalty`; Lemma `lem:uniform-bound`; Corollary `cor:autbd`; repaired post-entrance form
of Proposition `prop:uniform-penalty-bound`; Lemma `lem:bounded_below_quadratic`; Corollary
`cor:BCD_boundedness`; Theorem `thm:BCD_convergence` parts (i) and (iii); Theorem
`thm:outer-model-CCAM` parts (i) and (ii) on bounded `C`; and Theorem `thm:outer-model-CCAM` part
(iii) first clause.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace Papers.arxiv_2601_12383

/-! ### 1. Joint Non-Vacuity of Assumptions 1–3 and Algorithm 1 -/

section JointNonVacuity

private def symUnitBox2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, -1 ≤ x i ∧ x i ≤ 1}

private def constIdHess (n : ℕ) :
    ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

private noncomputable def halfPowSeq (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (j + 1)

private noncomputable def bddNonvacRho (j : ℕ) : ℝ :=
  if j = 0 then 150 else 200

private noncomputable def unbddNonvacRho (j : ℕ) : ℝ :=
  if j = 0 then 15 else 20

private lemma assumptionHessian_constId (n : ℕ) :
    AssumptionHessian (constIdHess n) 1 1 := by
  rw [assumptionHessian_def]
  refine ⟨by norm_num, le_rfl, fun j ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; rfl
  · simp only [constIdHess, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩

private lemma isType2Symmetric_symUnitBox2 : IsType2Symmetric symUnitBox2 := by
  rw [isType2Symmetric_def, isType1Symmetric_def]
  have hcl : IsClosed symUnitBox2 := by
    have heq :
        symUnitBox2 = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | -1 ≤ x i ∧ x i ≤ 1} := by
      ext x; simp [symUnitBox2]
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hc := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hcvx : Convex ℝ symUnitBox2 := fun x hx y hy u v hu hv huv i ↦ by
    have hxi := hx i; have hyi := hy i
    have h1 : u * (-1 : ℝ) + v * (-1 : ℝ) = -1 := by rw [← add_mul, huv, one_mul]
    have h2 : u * (1 : ℝ) + v * (1 : ℝ) = 1 := by rw [← add_mul, huv, one_mul]
    change -1 ≤ u * x i + v * y i ∧ u * x i + v * y i ≤ 1
    exact ⟨by nlinarith only [hu, hv, h1, hxi.1, hyi.1],
      by nlinarith only [hu, hv, h2, hxi.2, hyi.2]⟩
  refine ⟨⟨hcl, hcvx, fun x π hx i ↦ by rw [permuteVec_apply]; exact hx (π i)⟩,
    fun x σ hσ hx i ↦ ?_⟩
  rw [signFlipVec_apply]
  have hxi := hx i
  rcases hσ i with hi | hi <;> rw [hi] <;> constructor <;> linarith

private lemma isType2Symmetric_univ (n : ℕ) :
    IsType2Symmetric (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [isType2Symmetric_def, isType1Symmetric_def]
  exact ⟨⟨isClosed_univ, convex_univ, fun _ _ _ ↦ trivial⟩, fun _ _ _ _ ↦ trivial⟩

private lemma hasGradientAt_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hinner : (innerSL ℝ ((2 : ℝ) • x)) h = 2 * ⟪x, h⟫_ℝ := by
    change ⟪(2 : ℝ) • x, h⟫_ℝ = 2 * ⟪x, h⟫_ℝ
    rw [real_inner_smul_left]
  have hdiff : ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - (innerSL ℝ ((2 : ℝ) • x)) h = ‖h‖ ^ 2 := by
    rw [hinner, norm_add_sq_real]; ring
  change ‖‖x + h‖ ^ 2 - ‖x‖ ^ 2 - (innerSL ℝ ((2 : ℝ) • x)) h‖ ≤ c * ‖h‖
  rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma hasGradientAt_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := (hasGradientAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  convert hf using 1
  ext v
  change ⟪x, v⟫_ℝ = (1 / 2 : ℝ) * ⟪(2 : ℝ) • x, v⟫_ℝ
  rw [real_inner_smul_left]
  ring

private lemma contDiff_norm_sq {n : ℕ} :
    ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) = fun u ↦ ⟪u, u⟫_ℝ := by
    ext u; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma halfPowSeq_antitone : Antitone halfPowSeq := fun a b hab ↦
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma halfPowSeq_pos (j : ℕ) : 0 < halfPowSeq j := by
  rw [halfPowSeq]; positivity

private lemma halfPowSeq_tendsto : Tendsto halfPowSeq atTop (𝓝 0) := by
  have heq : halfPowSeq = fun j ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
    ext j; rw [halfPowSeq, pow_succ']
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ)

private lemma isSortingPerm_symTransform_zero {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsSortingPerm (-symTransform C (0 : EuclideanSpace ℝ (Fin n))) (Equiv.refl (Fin n)) := by
  rw [isSortingPerm_def]
  intro i j _
  rw [symTransform_def]
  split_ifs <;> simp [absVec_apply]

private lemma trivial_zero_exec {C : Set (EuclideanSpace ℝ (Fin 2))}
    (h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hfg : ∀ x, HasGradientAt f (g x) x)
    {ρmin ρmax : ℝ} {ρ : ℕ → ℝ} (hρmin : 0 < ρmin) (hρ0_lo : ρmin < ρ 0)
    (hρ0_hi : ρ 0 < ρmax) (hρ_pos : ∀ j, 0 < ρ j)
    (hρ_rec : ∀ j, 1 ≤ j → ρ j = max ρmin (min (2 * ρ (j - 1)) ρmax)) :
    IsPDQNExecution C 1 f g 2 1 ρmin ρmax (1 / 2) halfPowSeq halfPowSeq (constIdHess 2)
      ρ 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ {1})
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ false) (fun _ ↦ 1) := by
  rw [isPDQNExecution_def]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C ∩ cardinalitySet 2 1 :=
    ⟨h0C, zero_mem_cardinalitySet 2 1⟩
  have hmin_zero : ∀ j : ℕ, IsMinOn
      (fun x ↦ pdqnModel g (constIdHess 2 j) (ρ j) 0 x 0) Set.univ 0 := by
    intro j
    have hH := (assumptionHessian_constId 2).2.2 j
    refine (isMinOn_pdqnModel_x_iff g hH.1 (by linarith [hρ_pos j])
      (fun v ↦ (hH.2 v).1) 0 0 0).2 ?_
    rw [gradXpdqnModel_def, hg0]; simp
  have hmin0 : ∃ xm : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x ↦ pdqnModel g (constIdHess 2 0) (ρ 0) 0 x 0) Set.univ xm ∧
      max (f 0) (max (pdqnModel g (constIdHess 2 0) (ρ 0) 0 xm 0) 1) ≤ (1 : ℝ) ∧
      (0 : ℝ) < 1 :=
    ⟨0, hmin_zero 0, by simp [hf0, pdqnModel_def, hg0], by norm_num⟩
  refine ⟨hfg, by norm_num, by norm_num, hρmin, hρ0_lo, hρ0_hi,
    halfPowSeq_antitone, halfPowSeq_pos, halfPowSeq_tendsto,
    halfPowSeq_antitone, halfPowSeq_pos, halfPowSeq_tendsto,
    by norm_num, by norm_num, h0_mem, rfl, rfl, rfl, hmin0, fun j hj ↦ ?_⟩
  have hstep : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 1 →
      IsPDQNInnerStep C 1 g (constIdHess 2 (j - 1)) (ρ (j - 1)) 0 0 0 0 {1} := by
    intro ℓ _ _
    rw [isPDQNInnerStep_def]
    have hgrad0 : gradXpdqnModel g (constIdHess 2 (j - 1)) (ρ (j - 1)) 0 0 0 = 0 := by
      rw [gradXpdqnModel_def, hg0]; simp
    have hsup : ({1} : Finset (Fin 2)) =
        supportSet (0 : EuclideanSpace ℝ (Fin 2)) ∪
          permSegment (Equiv.refl (Fin 2)) 2 2 := by
      rw [supportSet_zero, Finset.empty_union, permSegment_def]
      split_ifs
      · ext k; fin_cases k <;> simp
      · omega
    refine ⟨fun x ↦ hmin_zero (j - 1) trivial,
      ⟨Equiv.refl (Fin 2), by rw [hgrad0, neg_zero]; exact isSortingPerm_symTransform_zero C,
        2, by norm_num, by norm_num, hsup, by simp⟩,
      h0_mem, by simp [supportSet_zero], fun y _ _ ↦ ?_⟩
    rw [pdqnModel_def, pdqnModel_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hρ_pos (j - 1)).le)
      (sq_nonneg ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖)]
  have hrestart : (false : Bool) = true ↔
      (1 : ℝ) < pdqnModel g (constIdHess 2 j) (ρ j) 0 0 0 ∨
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ + halfPowSeq j <
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ := by
    simp only [Bool.false_eq_true, pdqnModel_def, hg0, sub_self, inner_zero_left, map_zero,
      mul_zero, add_zero, norm_zero, zero_pow two_ne_zero, zero_add]
    refine ⟨fun h ↦ False.elim h, ?_⟩
    rintro (h1 | h2)
    · linarith
    · linarith [halfPowSeq_pos j]
  refine ⟨rfl, le_rfl, hstep, fun _ h1 h2 ↦ absurd h2 (by omega), ?_, hρ_rec j hj, rfl, rfl,
    ⟨0, hmin_zero j, hrestart⟩, rfl, ⟨0, hmin_zero j, ?_⟩⟩
  · rw [gradXpdqnModel_def, hg0]
    simp only [sub_self, map_zero, add_zero, smul_zero, norm_zero]
    exact (halfPowSeq_pos (j - 1)).le
  · simp [hf0, pdqnModel_def, hg0]

/-- Joint non-vacuity of Assumptions 1–3 and `IsPDQNExecution` on the bounded type-2 symmetric
box `C = [-1, 1]^2` (`n = 2`, `s = 1`) with quadratic objective `f(x) = ‖x‖^2` and `H = I`. -/
theorem assumptions_jointly_inhabited_bounded :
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
      BddAbove (norm '' C) ∧ 0 < ζ ∧ ContDiff ℝ ⊤ f ∧
      AssumptionHessian H lamMin lamMax ∧
      AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin ∧
      AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c ∧
      ρmin < ρ 0 ∧ ρ 0 < ρmax ∧
      IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
        LInner termStep y0Inner restartFlag upsilon := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
  have hsym2 := isType2Symmetric_symUnitBox2
  have hint : (interior symUnitBox2).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, fun x hx i ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hi : |x i| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx.le
    exact abs_le.1 hi
  have hle_sqrt2 : ∀ x ∈ symUnitBox2, ‖x‖ ≤ Real.sqrt 2 := fun x hx ↦ by
    have h0 : x 0 ^ 2 ≤ 1 := by nlinarith only [(hx 0).1, (hx 0).2]
    have h1 : x 1 ^ 2 ≤ 1 := by nlinarith only [(hx 1).1, (hx 1).2]
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      simp only [Real.norm_eq_abs, sq_abs]; linarith
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)
  have hbdd : BddAbove (norm '' symUnitBox2) :=
    ⟨Real.sqrt 2, by rintro _ ⟨x, hx, rfl⟩; exact hle_sqrt2 x hx⟩
  have hatt : ∃ x ∈ symUnitBox2, ‖x‖ = Real.sqrt 2 := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_⟩
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      simp; norm_num
    exact le_antisymm (le_of_sq_le_sq hsq.le (Real.sqrt_nonneg 2))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hsqrt1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hth : barTheta 1 1 16 100 = 17 / 101 := by rw [barTheta_def]; norm_num
  have hkappa : barKappa 1 16 100 (Real.sqrt 2) ≤ 116 / 101 := by
    rw [barKappa_def]
    have hdiv : 16 / Real.sqrt 2 ≤ 16 := div_le_self (by norm_num) hsqrt1
    exact max_le (by norm_num) (max_le (by norm_num) (by linarith))
  have hgg : AssumptionGradGrowth symUnitBox2 g 16 (Real.sqrt 2) 4 1 1 100 := by
    rw [assumptionGradGrowth_def]
    have hcont : Continuous g := continuous_id.const_smul (2 : ℝ)
    refine ⟨⟨hsym2.1, Or.inr hsym2⟩, hcont, by norm_num, by norm_num,
      Or.inl ⟨hbdd, hle_sqrt2, fun _ ↦ hatt⟩, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · rw [show ‖g x‖ = 2 * ‖x‖ by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]]
      nlinarith only [hx, hsqrt2]
    · rw [show ‖g x‖ = 2 * ‖x‖ by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]]
      nlinarith only [hx, hsqrt1, norm_nonneg x]
    · rw [hth]; linarith
  have hpen : AssumptionPenalty bddNonvacRho 100 200 1 1 16 (Real.sqrt 2) 4 := by
    rw [assumptionPenalty_def, tildeTheta_def]
    refine ⟨by norm_num, by norm_num, fun j ↦ by rw [bddNonvacRho]; split_ifs <;> norm_num,
      by norm_num, by rw [hth]; norm_num, by rw [hth]; linarith, by rw [hth]; linarith⟩
  have hexec := trivial_zero_exec (C := symUnitBox2) (ρmin := 100) (ρmax := 200)
    (ρ := bddNonvacRho) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (by simp) (by simp) hasGradientAt_norm_sq (by norm_num : (0 : ℝ) < 100)
    (by rw [bddNonvacRho]; norm_num) (by rw [bddNonvacRho]; norm_num)
    (fun j ↦ by rw [bddNonvacRho]; split_ifs <;> norm_num)
    (fun j hj ↦ by
      rw [bddNonvacRho, bddNonvacRho]; have : j ≠ 0 := by omega
      simp only [this, ↓reduceIte]; split_ifs <;> norm_num)
  exact ⟨symUnitBox2, 1, f, g, 2, 1, 100, 200, 1 / 2, 16, Real.sqrt 2, 4, 1, 1,
    halfPowSeq, halfPowSeq, constIdHess 2, bddNonvacRho, 0, 0,
    fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ {1},
    fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ false, fun _ ↦ 1,
    by norm_num, by norm_num, hsym2.1, hsym2, hint, hbdd, Real.sqrt_pos.2 (by norm_num),
    contDiff_norm_sq, assumptionHessian_constId 2, hgg, hpen,
    by rw [bddNonvacRho]; norm_num, by rw [bddNonvacRho]; norm_num, hexec⟩

/-- Joint non-vacuity of Assumptions 1–3 and `IsPDQNExecution` on the unbounded domain
`C = Set.univ` (`n = 2`, `s = 1`) with quadratic objective `f(x) = (1 / 2) * ‖x‖^2` and
`H = I`. -/
theorem assumptions_jointly_inhabited_unbounded :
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
      ¬ BddAbove (norm '' C) ∧ ContDiff ℝ ⊤ f ∧
      AssumptionHessian H lamMin lamMax ∧
      AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin ∧
      AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c ∧
      ρmin < ρ 0 ∧ ρ 0 < ρmax ∧
      IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
        LInner termStep y0Inner restartFlag upsilon := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hsym2 := isType2Symmetric_univ 2
  have hunbdd : ¬ BddAbove (norm '' (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rintro ⟨B, hB⟩
    let v : EuclideanSpace ℝ (Fin 2) := (max B 0 + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hmem : ‖v‖ ∈ norm '' (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := ⟨v, trivial, rfl⟩
    have hnorm : ‖v‖ = max B 0 + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        EuclideanSpace.orthonormal_single.norm_eq_one 0, mul_one]
    linarith [hB hmem, le_max_left B 0]
  have hth : barTheta 1 1 4 10 = 5 / 11 := by rw [barTheta_def]; norm_num
  have hkappa : barKappa 1 4 10 1 = 14 / 11 := by rw [barKappa_def]; norm_num
  have hgg : AssumptionGradGrowth Set.univ g 4 1 4 1 1 10 := by
    rw [assumptionGradGrowth_def]
    refine ⟨⟨hsym2.1, Or.inr hsym2⟩, continuous_id, by norm_num, by norm_num,
      Or.inr ⟨hunbdd, le_rfl⟩, fun x hx ↦ by simpa [g] using hx,
      fun x hx ↦ by dsimp [g]; nlinarith [norm_nonneg x], by rw [hth, hkappa]; norm_num⟩
  have hpen : AssumptionPenalty unbddNonvacRho 10 20 1 1 4 1 4 := by
    rw [assumptionPenalty_def, tildeTheta_def]
    refine ⟨by norm_num, by norm_num, fun j ↦ by rw [unbddNonvacRho]; split_ifs <;> norm_num,
      by norm_num, by rw [hth]; norm_num, by rw [hth, hkappa]; norm_num,
      by rw [hth, hkappa]; norm_num⟩
  have hexec := trivial_zero_exec (C := Set.univ) (ρmin := 10) (ρmax := 20)
    (ρ := unbddNonvacRho) trivial (by simp) rfl
    hasGradientAt_half_norm_sq (by norm_num : (0 : ℝ) < 10)
    (by rw [unbddNonvacRho]; norm_num) (by rw [unbddNonvacRho]; norm_num)
    (fun j ↦ by rw [unbddNonvacRho]; split_ifs <;> norm_num)
    (fun j hj ↦ by
      rw [unbddNonvacRho, unbddNonvacRho]; have : j ≠ 0 := by omega
      simp only [this, ↓reduceIte]; split_ifs <;> norm_num)
  exact ⟨Set.univ, 1, f, g, 2, 1, 10, 20, 1 / 2, 4, 1, 4, 1, 1,
    halfPowSeq, halfPowSeq, constIdHess 2, unbddNonvacRho, 0, 0,
    fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ {1},
    fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ false, fun _ ↦ 1,
    by norm_num, by norm_num, hsym2.1, hsym2, by rw [interior_univ]; exact ⟨0, trivial⟩, hunbdd,
    contDiff_const.mul contDiff_norm_sq, assumptionHessian_constId 2, hgg, hpen,
    by rw [unbddNonvacRho]; norm_num, by rw [unbddNonvacRho]; norm_num, hexec⟩

end JointNonVacuity

/-! ### 2. Bounded-`C` Uniform Bound, Autonomous Boundedness, and Quadratic Bounds -/

section BoundedCTheory

variable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {r cHat ρmin ρmax τ γ ζ c lamMin lamMax : ℝ}
variable {ε η : ℕ → ℝ}
variable {H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {ρ : ℕ → ℝ} {x0 y0 : EuclideanSpace ℝ (Fin n)}
variable {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)}
variable {xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin n)}
variable {LInner : ℕ → ℕ → Finset (Fin n)} {termStep : ℕ → ℕ}
variable {y0Inner : ℕ → EuclideanSpace ℝ (Fin n)} {restartFlag : ℕ → Bool}
variable {upsilon : ℕ → ℝ}

private lemma norm_le_zeta_of_mem_boundedC
    (hC_bdd : BddAbove (norm '' C))
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C) :
    ‖y‖ ≤ ζ := by
  rw [assumptionGradGrowth_def] at hgrad
  rcases hgrad.2.2.2.2.1 with ⟨_, hle, _⟩ | ⟨hunbdd, _⟩
  · exact hle y hy
  · exact absurd hC_bdd hunbdd

private lemma yInner_mem_of_le
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    (∀ j : ℕ, ySeq j ∈ C ∩ cardinalitySet n s) ∧
      (∀ j : ℕ, y0Inner j ∈ C ∩ cardinalitySet n s) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ ℓ : ℕ, ℓ ≤ termStep j →
        yInner (j - 1) ℓ ∈ C ∩ cardinalitySet n s) := by
  rw [isPDQNExecution_def] at hexec
  rcases hexec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hy0, hx0, hy0eq, hy0in, _, hstep⟩
  have hySeq : ∀ j : ℕ, ySeq j ∈ C ∩ cardinalitySet n s := fun j ↦ by
    cases j with
    | zero => rw [hy0eq]; exact hy0
    | succ k =>
      obtain ⟨_, hterm, hsteps, _, _, _, _, hyk, _⟩ := hstep (k + 1) (by omega)
      rw [hyk]
      have hs := hsteps (termStep (k + 1)) hterm le_rfl
      rw [isPDQNInnerStep_def] at hs
      exact hs.2.2.1
  have hy0Inner : ∀ j : ℕ, y0Inner j ∈ C ∩ cardinalitySet n s := fun j ↦ by
    cases j with
    | zero => rw [hy0in]; exact hy0
    | succ k =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hy0k, _⟩ := hstep (k + 1) (by omega)
      rw [hy0k]
      split_ifs
      · exact hy0
      · exact hySeq (k + 1)
  refine ⟨hySeq, hy0Inner, fun j hj ↦ ?_⟩
  obtain ⟨hyinit, _, hsteps, _⟩ := hstep j hj
  intro ℓ hℓ
  cases ℓ with
  | zero => rw [hyinit]; exact hy0Inner (j - 1)
  | succ m =>
    have hs := hsteps (m + 1) (by omega) hℓ
    rw [isPDQNInnerStep_def] at hs
    exact hs.2.2.1

private lemma execution_xSeq0
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    xSeq 0 = x0 := by
  rw [isPDQNExecution_def] at hexec
  rcases hexec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hx0, _⟩
  exact hx0

private lemma execution_step
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon)
    {j : ℕ} (hj : 1 ≤ j) :
    yInner (j - 1) 0 = y0Inner (j - 1) ∧
    1 ≤ termStep j ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ termStep j →
      IsPDQNInnerStep C s g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
        (yInner (j - 1) (ℓ - 1)) (xInner (j - 1) ℓ) (yInner (j - 1) ℓ)
        (LInner (j - 1) ℓ)) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ < termStep j →
      ε (j - 1) <
        ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
          (xInner (j - 1) ℓ) (yInner (j - 1) ℓ)‖) ∧
    ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
      (xInner (j - 1) (termStep j)) (yInner (j - 1) (termStep j))‖ ≤ ε (j - 1) ∧
    ρ j = max ρmin (min (r * ρ (j - 1)) ρmax) ∧
    xSeq j = xInner (j - 1) (termStep j) ∧
    ySeq j = yInner (j - 1) (termStep j) ∧
    (∃ xminCheck : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (ySeq j)) Set.univ xminCheck ∧
      (restartFlag j = true ↔
        upsilon (j - 1) < pdqnModel g (H j) (ρ j) (xSeq j) xminCheck (ySeq j) ∨
        τ * ‖xSeq (j - 1) - ySeq (j - 1)‖ + η j < ‖xSeq j - ySeq j‖)) ∧
    y0Inner j = (if restartFlag j then y0 else ySeq j) ∧
    (∃ xminUpd : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (y0Inner j)) Set.univ xminUpd ∧
      upsilon j =
        max (upsilon (j - 1))
          (max (f (xSeq j)) (pdqnModel g (H j) (ρ j) (xSeq j) xminUpd (y0Inner j)))) := by
  rw [isPDQNExecution_def] at hexec
  rcases hexec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩
  exact hstep j hj

private lemma barTheta_pos
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c) :
    0 < barTheta lamMin lamMax γ ρmin := by
  rw [assumptionHessian_def] at hH
  rw [assumptionGradGrowth_def] at hgrad
  rw [assumptionPenalty_def] at hpen
  rw [barTheta_def]
  have hlamMax : 0 < lamMax := hH.1.trans_le hH.2.1
  have hden : 0 < lamMin + ρmin := add_pos hH.1 hpen.1
  have hnum : 0 < lamMax + γ := add_pos hlamMax hgrad.2.2.1
  exact div_pos hnum hden

private lemma one_le_barKappa : 1 ≤ barKappa lamMin γ ρmin ζ := by
  rw [barKappa_def]
  exact le_max_left _ _

private lemma tildeTheta_pos
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c) :
    0 < tildeTheta lamMin lamMax γ ρmin ζ c := by
  have hc : 0 < c := by rw [assumptionGradGrowth_def] at hgrad; exact hgrad.2.2.2.1
  have hth := barTheta_pos hH hgrad hpen
  have hk : 0 < barKappa lamMin γ ρmin ζ := zero_lt_one.trans_le one_le_barKappa
  rw [tildeTheta_def]
  exact add_pos hth (div_pos hk hc)

/-- Unified bounded-`C` contraction recurrence for the outer iterates `‖xSeq j‖`. -/
theorem lem_uniform_bound_boundedC_recurrence
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    ∀ j : ℕ, 1 ≤ j →
      ‖xSeq j‖ ≤
        barTheta lamMin lamMax γ ρmin * ‖xSeq (j - 1)‖ + barKappa lamMin γ ρmin ζ * ζ := by
  have hH_def := hH; rw [assumptionHessian_def] at hH_def
  have hgrad_def := hgrad; rw [assumptionGradGrowth_def] at hgrad_def
  have hpen_def := hpen; rw [assumptionPenalty_def] at hpen_def
  have hlam : 0 < lamMin := hH_def.1
  have hlam_le : lamMin ≤ lamMax := hH_def.2.1
  have hγ : 0 < γ := hgrad_def.2.2.1
  have hρmin : 0 < ρmin := hpen_def.1
  have hy_all := (yInner_mem_of_le hexec).2.2
  intro j hj
  obtain ⟨_, hterm, hsteps, _, _, _, hxseq, _⟩ := execution_step hexec hj
  have hstep_last := hsteps (termStep j) hterm le_rfl
  rw [isPDQNInnerStep_def] at hstep_last
  have hmin : IsMinOn
      (fun x ↦ pdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) x
        (yInner (j - 1) (termStep j - 1))) Set.univ (xSeq j) := by
    rw [hxseq]
    intro x _
    exact hstep_last.1 x
  have hρj_lo : ρmin ≤ ρ (j - 1) := (hpen_def.2.2.1 (j - 1)).1
  have hρj_pos : 0 < ρ (j - 1) := hρmin.trans_le hρj_lo
  have hnorm_bound := norm_xMin_le_of_isMinOn_pdqnModel g (hH_def.2.2 (j - 1)).1
    hlam.le hρj_pos.le (hH_def.2.2 (j - 1)).2 hmin
  have hy_prev_mem : yInner (j - 1) (termStep j - 1) ∈ C :=
    (hy_all j hj (termStep j - 1) (by omega)).1
  have hy_norm : ‖yInner (j - 1) (termStep j - 1)‖ ≤ ζ :=
    norm_le_zeta_of_mem_boundedC hC_bdd hgrad hy_prev_mem
  have hden_pos : 0 < lamMin + ρ (j - 1) := add_pos hlam hρj_pos
  have hden_min_pos : 0 < lamMin + ρmin := add_pos hlam hρmin
  have hden_le : lamMin + ρmin ≤ lamMin + ρ (j - 1) := by linarith
  have hcomb :
      (lamMin + ρ (j - 1)) * ‖xSeq j‖ ≤
        lamMax * ‖xSeq (j - 1)‖ + ρ (j - 1) * ζ + ‖g (xSeq (j - 1))‖ := by
    have := mul_le_mul_of_nonneg_left hy_norm hρj_pos.le
    linarith
  have hdiv :
      ‖xSeq j‖ ≤
        (lamMax * ‖xSeq (j - 1)‖ + ρ (j - 1) * ζ + ‖g (xSeq (j - 1))‖) /
          (lamMin + ρ (j - 1)) :=
    (le_div_iff₀ hden_pos).2 (by linarith)
  by_cases hcase : ‖xSeq (j - 1)‖ ≤ c * ζ
  · have hg_le : ‖g (xSeq (j - 1))‖ ≤ γ := hgrad_def.2.2.2.2.2.1 (xSeq (j - 1)) hcase
    have h1 : lamMax / (lamMin + ρ (j - 1)) ≤ barTheta lamMin lamMax γ ρmin := by
      rw [barTheta_def]
      calc lamMax / (lamMin + ρ (j - 1))
          ≤ (lamMax + γ) / (lamMin + ρ (j - 1)) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
        _ ≤ (lamMax + γ) / (lamMin + ρmin) :=
            div_le_div_of_nonneg_left (by linarith [hlam.trans_le hlam_le]) hden_min_pos hden_le
    have hcoeff : (ρ (j - 1) + γ / ζ) / (lamMin + ρ (j - 1)) ≤ barKappa lamMin γ ρmin ζ := by
      by_cases hcmp : γ / ζ ≤ lamMin
      · have hle1 : (ρ (j - 1) + γ / ζ) / (lamMin + ρ (j - 1)) ≤ 1 :=
          (div_le_one hden_pos).2 (by linarith)
        exact hle1.trans one_le_barKappa
      · push Not at hcmp
        have hle_min :
            (ρ (j - 1) + γ / ζ) / (lamMin + ρ (j - 1)) ≤
              (ρmin + γ / ζ) / (lamMin + ρmin) := by
          rw [div_le_div_iff₀ hden_pos hden_min_pos]
          nlinarith only [hρj_lo, hcmp]
        have hle_k : (ρmin + γ / ζ) / (lamMin + ρmin) ≤ barKappa lamMin γ ρmin ζ := by
          rw [barKappa_def]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact hle_min.trans hle_k
    have h2 : (ρ (j - 1) * ζ + γ) / (lamMin + ρ (j - 1)) ≤ barKappa lamMin γ ρmin ζ * ζ := by
      have heq : (ρ (j - 1) * ζ + γ) / (lamMin + ρ (j - 1)) =
          ((ρ (j - 1) + γ / ζ) / (lamMin + ρ (j - 1))) * ζ := by
        field_simp [hζ_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcoeff hζ_pos.le
    calc ‖xSeq j‖
        ≤ (lamMax * ‖xSeq (j - 1)‖ + ρ (j - 1) * ζ + ‖g (xSeq (j - 1))‖) /
            (lamMin + ρ (j - 1)) := hdiv
      _ ≤ (lamMax * ‖xSeq (j - 1)‖ + ρ (j - 1) * ζ + γ) / (lamMin + ρ (j - 1)) := by
          gcongr
      _ = (lamMax / (lamMin + ρ (j - 1))) * ‖xSeq (j - 1)‖ +
            (ρ (j - 1) * ζ + γ) / (lamMin + ρ (j - 1)) := by ring
      _ ≤ barTheta lamMin lamMax γ ρmin * ‖xSeq (j - 1)‖ +
            barKappa lamMin γ ρmin ζ * ζ := by
          gcongr
  · push Not at hcase
    have hg_le : ‖g (xSeq (j - 1))‖ ≤ γ * ‖xSeq (j - 1)‖ :=
      hgrad_def.2.2.2.2.2.2.1 (xSeq (j - 1)) hcase
    have h1 : (lamMax + γ) / (lamMin + ρ (j - 1)) ≤ barTheta lamMin lamMax γ ρmin := by
      rw [barTheta_def]
      exact div_le_div_of_nonneg_left (by linarith [hlam.trans_le hlam_le]) hden_min_pos hden_le
    have h2 : ρ (j - 1) / (lamMin + ρ (j - 1)) ≤ barKappa lamMin γ ρmin ζ :=
      ((div_le_one hden_pos).2 (by linarith)).trans one_le_barKappa
    calc ‖xSeq j‖
        ≤ (lamMax * ‖xSeq (j - 1)‖ + ρ (j - 1) * ζ + ‖g (xSeq (j - 1))‖) /
            (lamMin + ρ (j - 1)) := hdiv
      _ ≤ (lamMax * ‖xSeq (j - 1)‖ + ρ (j - 1) * ζ + γ * ‖xSeq (j - 1)‖) /
            (lamMin + ρ (j - 1)) := by gcongr
      _ = ((lamMax + γ) / (lamMin + ρ (j - 1))) * ‖xSeq (j - 1)‖ +
            (ρ (j - 1) / (lamMin + ρ (j - 1))) * ζ := by ring
      _ ≤ barTheta lamMin lamMax γ ρmin * ‖xSeq (j - 1)‖ +
            barKappa lamMin γ ρmin ζ * ζ := by
          gcongr

/-- Geometric decay above the invariant ball radius `c * ζ` on bounded `C`. -/
theorem lem_uniform_bound_boundedC_decay
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon)
    {j : ℕ} (hj : 1 ≤ j) (hgt : c * ζ < ‖xSeq (j - 1)‖) :
    ‖xSeq j‖ ≤ tildeTheta lamMin lamMax γ ρmin ζ c * ‖xSeq (j - 1)‖ := by
  have hc : 0 < c := by rw [assumptionGradGrowth_def] at hgrad; exact hgrad.2.2.2.1
  have hk_nn : 0 ≤ barKappa lamMin γ ρmin ζ / c := by
    have : 0 ≤ barKappa lamMin γ ρmin ζ := zero_le_one.trans one_le_barKappa
    positivity
  have hrec := lem_uniform_bound_boundedC_recurrence hC_bdd hζ_pos hH hgrad hpen hexec j hj
  have hadd : barKappa lamMin γ ρmin ζ * ζ ≤ (barKappa lamMin γ ρmin ζ / c) * ‖xSeq (j - 1)‖ := by
    have heq : barKappa lamMin γ ρmin ζ * ζ = (barKappa lamMin γ ρmin ζ / c) * (c * ζ) := by
      field_simp [hc.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hgt.le hk_nn
  rw [tildeTheta_def, add_mul]
  linarith

/-- Invariance of the ball `{x | ‖x‖ ≤ c * ζ}` under outer steps on bounded `C`. -/
theorem lem_uniform_bound_boundedC_invariance
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon)
    {j : ℕ} (hj : 1 ≤ j) (hle : ‖xSeq (j - 1)‖ ≤ c * ζ) :
    ‖xSeq j‖ ≤ c * ζ := by
  have hth_nn : 0 ≤ barTheta lamMin lamMax γ ρmin := (barTheta_pos hH hgrad hpen).le
  have hbal : barKappa lamMin γ ρmin ζ < c * (1 - barTheta lamMin lamMax γ ρmin) := by
    rw [assumptionPenalty_def] at hpen; exact hpen.2.2.2.2.2.1
  have hrec := lem_uniform_bound_boundedC_recurrence hC_bdd hζ_pos hH hgrad hpen hexec j hj
  have h1 : barTheta lamMin lamMax γ ρmin * ‖xSeq (j - 1)‖ ≤
      barTheta lamMin lamMax γ ρmin * (c * ζ) :=
    mul_le_mul_of_nonneg_left hle hth_nn
  have h2 : barKappa lamMin γ ρmin ζ * ζ ≤ c * (1 - barTheta lamMin lamMax γ ρmin) * ζ :=
    mul_le_mul_of_nonneg_right hbal.le hζ_pos.le
  linarith

/-- Global uniform bound `‖xSeq j‖ ≤ max ‖x0‖ (c * ζ)` for all outer iterations on bounded `C`,
together with invariance from `j = 0` when `‖x0‖ ≤ c * ζ`. -/
theorem lem_uniform_bound_boundedC_all_le
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    (∀ j : ℕ, ‖xSeq j‖ ≤ max ‖x0‖ (c * ζ)) ∧
      (‖x0‖ ≤ c * ζ → ∀ j : ℕ, ‖xSeq j‖ ≤ c * ζ) := by
  have hx0 := execution_xSeq0 hexec
  have htilde_lt : tildeTheta lamMin lamMax γ ρmin ζ c < 1 := by
    rw [assumptionPenalty_def] at hpen; exact hpen.2.2.2.2.2.2
  have hall : ∀ j : ℕ, ‖xSeq j‖ ≤ max ‖x0‖ (c * ζ) := fun j ↦ by
    induction j with
    | zero => rw [hx0]; exact le_max_left _ _
    | succ k ih =>
      by_cases hle : ‖xSeq k‖ ≤ c * ζ
      · have hinv := lem_uniform_bound_boundedC_invariance hC_bdd hζ_pos hH hgrad hpen hexec
          (j := k + 1) (by omega) (by simpa using hle)
        exact hinv.trans (le_max_right _ _)
      · push Not at hle
        have hdec := lem_uniform_bound_boundedC_decay hC_bdd hζ_pos hH hgrad hpen hexec
          (j := k + 1) (by omega) (by simpa using hle)
        simp only [Nat.add_sub_cancel] at hdec
        have h1 : tildeTheta lamMin lamMax γ ρmin ζ c * ‖xSeq k‖ ≤ 1 * ‖xSeq k‖ :=
          mul_le_mul_of_nonneg_right htilde_lt.le (norm_nonneg _)
        linarith
  refine ⟨hall, fun hx0_le j ↦ ?_⟩
  induction j with
  | zero => rw [hx0]; exact hx0_le
  | succ k ih =>
    exact lem_uniform_bound_boundedC_invariance hC_bdd hζ_pos hH hgrad hpen hexec
      (j := k + 1) (by omega) (by simpa using ih)

private lemma min_pdqnModel_le_of_bound
    (hC_bdd : BddAbove (norm '' C))
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon)
    {j : ℕ} {R : ℝ} (hR : 0 ≤ R) (hx_le : ‖xSeq j‖ ≤ R) :
    ∃ xm : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (y0Inner j)) Set.univ xm ∧
      pdqnModel g (H j) (ρ j) (xSeq j) xm (y0Inner j) ≤
        (1 / 2 : ℝ) * ρmax * (R + ζ) ^ 2 := by
  have hH_def := hH; rw [assumptionHessian_def] at hH_def
  have hpen_def := hpen; rw [assumptionPenalty_def] at hpen_def
  have hpos : 0 < lamMin + ρ j := add_pos hH_def.1 (hpen_def.1.trans_le (hpen_def.2.2.1 j).1)
  obtain ⟨xm, hxm_min, _⟩ := existsUnique_isMinOn_pdqnModel_x g (hH_def.2.2 j).1 hpos
    (fun v ↦ ((hH_def.2.2 j).2 v).1) (xSeq j) (y0Inner j)
  have hy_mem := (yInner_mem_of_le hexec).2.1 j
  have hy_norm : ‖y0Inner j‖ ≤ ζ := norm_le_zeta_of_mem_boundedC hC_bdd hgrad hy_mem.1
  have hζ_nn : 0 ≤ ζ := (norm_nonneg _).trans hy_norm
  have hdiff_norm : ‖xSeq j - y0Inner j‖ ≤ R + ζ :=
    (norm_sub_le _ _).trans (add_le_add hx_le hy_norm)
  have hρj_pos : 0 < ρ j := hpen_def.1.trans_le (hpen_def.2.2.1 j).1
  have hρj_le : ρ j ≤ ρmax := (hpen_def.2.2.1 j).2
  have hρmax_nn : 0 ≤ ρmax := (hpen_def.1.trans_le hpen_def.2.1).le
  have hval_le : pdqnModel g (H j) (ρ j) (xSeq j) xm (y0Inner j) ≤
      pdqnModel g (H j) (ρ j) (xSeq j) (xSeq j) (y0Inner j) :=
    hxm_min (Set.mem_univ (xSeq j))
  have heval : pdqnModel g (H j) (ρ j) (xSeq j) (xSeq j) (y0Inner j) =
      (1 / 2 : ℝ) * ρ j * ‖xSeq j - y0Inner j‖ ^ 2 := by
    rw [pdqnModel_def]; simp
  refine ⟨xm, hxm_min, hval_le.trans ?_⟩
  rw [heval]
  have hp : 0 ≤ ρ j := hρj_pos.le
  have hRζ : 0 ≤ R + ζ := add_nonneg hR hζ_nn
  gcongr

/-- Sharp bounded-`C` uniform bound (`lem:uniform-bound`): boundedness of `{‖xSeq j‖}`,
universal upper bound `∃ U > 0, ∀ j, min_x Φ_{(ρ^(j), x^(j))}(x, y_0^(j)) ≤ U` (`PDQN.tex`
lines 1295-1298), and finite-time entrance into `{x | ‖x‖ ≤ c * ζ}` with sharp post-entrance
bound `(1 / 2) * ρmax * (c + 1)^2 * ζ^2`. -/
theorem lem_uniform_bound_boundedC
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    BddAbove (Set.range fun j ↦ ‖xSeq j‖) ∧
      (∃ U : ℝ, 0 < U ∧
        ∀ j : ℕ, ∃ xm : EuclideanSpace ℝ (Fin n),
          IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (y0Inner j)) Set.univ xm ∧
          pdqnModel g (H j) (ρ j) (xSeq j) xm (y0Inner j) ≤ U) ∧
      ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
        ‖xSeq j‖ ≤ c * ζ ∧
          ∃ xm : EuclideanSpace ℝ (Fin n),
            IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (y0Inner j)) Set.univ xm ∧
            pdqnModel g (H j) (ρ j) (xSeq j) xm (y0Inner j) ≤
              (1 / 2 : ℝ) * ρmax * (c + 1) ^ 2 * ζ ^ 2 := by
  have hall := (lem_uniform_bound_boundedC_all_le hC_bdd hζ_pos hH hgrad hpen hexec).1
  have hbdd : BddAbove (Set.range fun j ↦ ‖xSeq j‖) :=
    ⟨max ‖x0‖ (c * ζ), by rintro _ ⟨j, rfl⟩; exact hall j⟩
  have hex_entry : ∃ j0 : ℕ, ‖xSeq j0‖ ≤ c * ζ := by
    by_contra hnone
    push Not at hnone
    have hdec_pow : ∀ j : ℕ, ‖xSeq j‖ ≤ (tildeTheta lamMin lamMax γ ρmin ζ c) ^ j * ‖x0‖ := by
      intro j
      induction j with
      | zero => rw [execution_xSeq0 hexec, pow_zero, one_mul]
      | succ k ih =>
        have hstep := lem_uniform_bound_boundedC_decay hC_bdd hζ_pos hH hgrad hpen hexec
          (j := k + 1) (by omega) (by simpa using hnone k)
        have htilde_nn : 0 ≤ tildeTheta lamMin lamMax γ ρmin ζ c :=
          (tildeTheta_pos hH hgrad hpen).le
        calc ‖xSeq (k + 1)‖
            ≤ tildeTheta lamMin lamMax γ ρmin ζ c * ‖xSeq k‖ := hstep
          _ ≤ tildeTheta lamMin lamMax γ ρmin ζ c *
                ((tildeTheta lamMin lamMax γ ρmin ζ c) ^ k * ‖x0‖) :=
              mul_le_mul_of_nonneg_left ih htilde_nn
          _ = (tildeTheta lamMin lamMax γ ρmin ζ c) ^ (k + 1) * ‖x0‖ := by
              rw [pow_succ']; ring
    have hc : 0 < c := by rw [assumptionGradGrowth_def] at hgrad; exact hgrad.2.2.2.1
    have htilde_pos := tildeTheta_pos hH hgrad hpen
    have htilde_lt : tildeTheta lamMin lamMax γ ρmin ζ c < 1 := by
      rw [assumptionPenalty_def] at hpen; exact hpen.2.2.2.2.2.2
    have htend : Tendsto (fun j : ℕ ↦ (tildeTheta lamMin lamMax γ ρmin ζ c) ^ j * ‖x0‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one htilde_pos.le htilde_lt).mul_const ‖x0‖
    obtain ⟨j, hj⟩ := (htend.eventually (Iio_mem_nhds (mul_pos hc hζ_pos))).exists
    have hlt := (hnone j).trans_le (hdec_pow j)
    exact absurd hj (not_lt.2 hlt.le)
  obtain ⟨j0, hj0⟩ := hex_entry
  have hstay : ∀ j : ℕ, j0 ≤ j → ‖xSeq j‖ ≤ c * ζ := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction m with
    | zero => simpa using hj0
    | succ k ih =>
      exact lem_uniform_bound_boundedC_invariance hC_bdd hζ_pos hH hgrad hpen hexec
        (j := j0 + k + 1) (by omega) (by simpa [add_assoc] using ih (by omega))
  have hR_nn : 0 ≤ max ‖x0‖ (c * ζ) := (norm_nonneg x0).trans (le_max_left _ _)
  let U : ℝ := max 1 ((1 / 2 : ℝ) * ρmax * (max ‖x0‖ (c * ζ) + ζ) ^ 2)
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hU_bound : ∀ j : ℕ, ∃ xm : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (y0Inner j)) Set.univ xm ∧
      pdqnModel g (H j) (ρ j) (xSeq j) xm (y0Inner j) ≤ U := fun j ↦ by
    obtain ⟨xm, hxm, hle⟩ := min_pdqnModel_le_of_bound hC_bdd hH hgrad hpen hexec hR_nn (hall j)
    exact ⟨xm, hxm, hle.trans (le_max_right _ _)⟩
  have hc_nn : 0 ≤ c * ζ :=
    mul_nonneg (by rw [assumptionGradGrowth_def] at hgrad; exact hgrad.2.2.2.1.le) hζ_pos.le
  refine ⟨hbdd, ⟨U, hU_pos, hU_bound⟩, j0, fun j hj ↦ ⟨hstay j hj, ?_⟩⟩
  obtain ⟨xm, hxm, hle⟩ := min_pdqnModel_le_of_bound hC_bdd hH hgrad hpen hexec hc_nn (hstay j hj)
  exact ⟨xm, hxm, hle.trans_eq (by ring)⟩

/-- Autonomous boundedness on bounded `C`: explicit unrolled geometric bound for all `j` and
`limsup_{j → ∞} ‖xSeq j‖ ≤ barKappa * ζ / (1 - barTheta)`. -/
theorem cor_autbd_boundedC
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    (∀ j : ℕ,
      ‖xSeq j‖ ≤
        (barTheta lamMin lamMax γ ρmin) ^ j * ‖x0‖ +
          (barKappa lamMin γ ρmin ζ * ζ / (1 - barTheta lamMin lamMax γ ρmin)) *
            (1 - (barTheta lamMin lamMax γ ρmin) ^ j)) ∧
      Filter.limsup (fun j ↦ ‖xSeq j‖) atTop ≤
        barKappa lamMin γ ρmin ζ * ζ / (1 - barTheta lamMin lamMax γ ρmin) := by
  set θ := barTheta lamMin lamMax γ ρmin
  set K := barKappa lamMin γ ρmin ζ * ζ
  have hθ_pos : 0 < θ := barTheta_pos hH hgrad hpen
  have hθ_lt : θ < 1 := by rw [assumptionPenalty_def] at hpen; exact hpen.2.2.2.2.1
  have h1θ_ne : 1 - θ ≠ 0 := sub_ne_zero.2 hθ_lt.ne'
  have hx0 := execution_xSeq0 hexec
  have hunroll : ∀ j : ℕ,
      ‖xSeq j‖ ≤ θ ^ j * ‖x0‖ + (K / (1 - θ)) * (1 - θ ^ j) := by
    intro j
    induction j with
    | zero => rw [hx0, pow_zero, one_mul, sub_self, mul_zero, add_zero]
    | succ k ih =>
      have hrec := lem_uniform_bound_boundedC_recurrence hC_bdd hζ_pos hH hgrad hpen hexec
        (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrec
      have hmul := mul_le_mul_of_nonneg_left ih hθ_pos.le
      have hcomb : ‖xSeq (k + 1)‖ ≤ θ * (θ ^ k * ‖x0‖ + (K / (1 - θ)) * (1 - θ ^ k)) + K :=
        hrec.trans (by linarith)
      have hid : θ * (θ ^ k * ‖x0‖ + (K / (1 - θ)) * (1 - θ ^ k)) + K =
          θ ^ (k + 1) * ‖x0‖ + (K / (1 - θ)) * (1 - θ ^ (k + 1)) := by
        rw [pow_succ']
        field_simp [h1θ_ne]
        ring
      exact hcomb.trans_eq hid
  have htend_pow : Tendsto (fun j : ℕ ↦ θ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt
  have htend_rhs :
      Tendsto (fun j : ℕ ↦ θ ^ j * ‖x0‖ + (K / (1 - θ)) * (1 - θ ^ j)) atTop
        (𝓝 (K / (1 - θ))) := by
    have ht :
        Tendsto (fun j : ℕ ↦ θ ^ j * ‖x0‖ + (K / (1 - θ)) * (1 - θ ^ j)) atTop
          (𝓝 (0 * ‖x0‖ + (K / (1 - θ)) * (1 - 0))) :=
      (htend_pow.mul_const ‖x0‖).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_pow).const_mul (K / (1 - θ)))
    simpa only [zero_mul, sub_zero, mul_one, zero_add] using ht
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ ‖xSeq j‖) :=
    ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun j ↦ norm_nonneg (xSeq j))⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun j ↦ ‖xSeq j‖) :=
    hbdd_below.isCoboundedUnder_le
  have hlim_le : Filter.limsup (fun j ↦ ‖xSeq j‖) atTop ≤ K / (1 - θ) := by
    rw [← htend_rhs.limsup_eq]
    exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hunroll)
      hcobdd htend_rhs.isBoundedUnder_le
  exact ⟨hunroll, hlim_le⟩

/-- Repaired uniform penalty-model bound on bounded `C`: once the outer sequence enters
`{x | ‖x‖ ≤ c * ζ}`, `Φ_{(ρ j, xSeq j)}(xSeq j, ySeq j) ≤ (1 / 2) * ρmax * (c + 1)^2 * ζ^2`. -/
theorem prop_uniform_penalty_bound_after_entrance
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
      pdqnModel g (H j) (ρ j) (xSeq j) (xSeq j) (ySeq j) ≤
        (1 / 2 : ℝ) * ρmax * (c + 1) ^ 2 * ζ ^ 2 := by
  obtain ⟨_, _, j0, hj0⟩ := lem_uniform_bound_boundedC hC_bdd hζ_pos hH hgrad hpen hexec
  have hpen_def := hpen; rw [assumptionPenalty_def] at hpen_def
  have hy_all := (yInner_mem_of_le hexec).1
  refine ⟨j0, fun j hj ↦ ?_⟩
  have hx_le := (hj0 j hj).1
  have hy_norm : ‖ySeq j‖ ≤ ζ := norm_le_zeta_of_mem_boundedC hC_bdd hgrad (hy_all j).1
  have hdiff : ‖xSeq j - ySeq j‖ ≤ (c + 1) * ζ := by
    calc ‖xSeq j - ySeq j‖ ≤ ‖xSeq j‖ + ‖ySeq j‖ := norm_sub_le _ _
      _ ≤ c * ζ + ζ := add_le_add hx_le hy_norm
      _ = (c + 1) * ζ := by ring
  have hρj_pos : 0 < ρ j := hpen_def.1.trans_le (hpen_def.2.2.1 j).1
  have hρj_le : ρ j ≤ ρmax := (hpen_def.2.2.1 j).2
  have hρmax_nn : 0 ≤ ρmax := (hpen_def.1.trans_le hpen_def.2.1).le
  rw [pdqnModel_def]
  simp only [sub_self, inner_zero_left, map_zero, inner_zero_right, mul_zero, add_zero, zero_add]
  calc (1 / 2 : ℝ) * ρ j * ‖xSeq j - ySeq j‖ ^ 2
      ≤ (1 / 2 : ℝ) * ρmax * ((c + 1) * ζ) ^ 2 := by
        have hp : 0 ≤ ρ j := hρj_pos.le
        gcongr
    _ = (1 / 2 : ℝ) * ρmax * (c + 1) ^ 2 * ζ ^ 2 := by ring

private lemma grad_norm_le_of_le_radius
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    {M : ℝ} (hM_pos : 1 ≤ M) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ M) :
    ‖g x‖ ≤ γ * M := by
  rw [assumptionGradGrowth_def] at hgrad
  have hγ : 0 < γ := hgrad.2.2.1
  by_cases hle : ‖x‖ ≤ c * ζ
  · exact (hgrad.2.2.2.2.2.1 x hle).trans (le_mul_of_one_le_right hγ.le hM_pos)
  · push Not at hle
    exact (hgrad.2.2.2.2.2.2.1 x hle).trans (mul_le_mul_of_nonneg_left hx hγ.le)

private lemma inner_add_half_quad_ge
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {lamMin : ℝ}
    (hlam : 0 < lamMin)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    -(‖b‖ ^ 2) / (2 * lamMin) ≤ ⟪a, b⟫_ℝ + (1 / 2 : ℝ) * ⟪a, H a⟫_ℝ := by
  have hcs : -⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := by
    rw [← inner_neg_left]
    calc ⟪-a, b⟫_ℝ ≤ ‖-a‖ * ‖b‖ := real_inner_le_norm (-a) b
      _ = ‖a‖ * ‖b‖ := by rw [norm_neg]
  have hsq : 0 ≤ (lamMin * ‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  have hquad : -(‖b‖ ^ 2) / (2 * lamMin) ≤ -‖a‖ * ‖b‖ + (lamMin / 2) * ‖a‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hlam, hsq]
  linarith [hbound a]

/-- Boundedness below of the quadratic model decrease sequence on bounded `C`. -/
theorem lem_bounded_below_quadratic_boundedC
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    BddBelow (Set.range fun j : ℕ ↦
      ⟪xSeq j - xSeq (j - 1), g (xSeq (j - 1))⟫_ℝ +
        (1 / 2 : ℝ) * ⟪xSeq j - xSeq (j - 1), H (j - 1) (xSeq j - xSeq (j - 1))⟫_ℝ) := by
  have hH_def := hH; rw [assumptionHessian_def] at hH_def
  have hlam : 0 < lamMin := hH_def.1
  have hall := (lem_uniform_bound_boundedC_all_le hC_bdd hζ_pos hH hgrad hpen hexec).1
  let M : ℝ := max 1 (max ‖x0‖ (c * ζ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_ge : ∀ j : ℕ, ‖xSeq j‖ ≤ M := fun j ↦ (hall j).trans (le_max_right _ _)
  refine ⟨-(γ * M) ^ 2 / (2 * lamMin), ?_⟩
  rintro _ ⟨j, rfl⟩
  have hbase := inner_add_half_quad_ge hlam (fun v ↦ ((hH_def.2.2 (j - 1)).2 v).1)
    (xSeq j - xSeq (j - 1)) (g (xSeq (j - 1)))
  have hgb : ‖g (xSeq (j - 1))‖ ≤ γ * M := grad_norm_le_of_le_radius hgrad hM1 (hM_ge (j - 1))
  have hsq : ‖g (xSeq (j - 1))‖ ^ 2 ≤ (γ * M) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgb 2
  have hdiv : -(γ * M) ^ 2 / (2 * lamMin) ≤ -(‖g (xSeq (j - 1))‖ ^ 2) / (2 * lamMin) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  exact hdiv.trans hbase

/-- Uniform boundedness of all executed inner-loop iterates `xInner (j - 1) ℓ`
(`1 ≤ ℓ ≤ termStep j`) on bounded `C`. -/
theorem cor_BCD_boundedness_boundedC
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    ∃ R : ℝ, 0 < R ∧ ∀ j : ℕ, 1 ≤ j → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ termStep j →
      ‖xInner (j - 1) ℓ‖ ≤ R := by
  have hH_def := hH; rw [assumptionHessian_def] at hH_def
  have hpen_def := hpen; rw [assumptionPenalty_def] at hpen_def
  have hlam : 0 < lamMin := hH_def.1
  have hρmin : 0 < ρmin := hpen_def.1
  have hall := (lem_uniform_bound_boundedC_all_le hC_bdd hζ_pos hH hgrad hpen hexec).1
  let M : ℝ := max 1 (max ‖x0‖ (c * ζ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_ge : ∀ j : ℕ, ‖xSeq j‖ ≤ M := fun j ↦ (hall j).trans (le_max_right _ _)
  let R : ℝ := (lamMax * M + ρmax * ζ + γ * M) / (lamMin + ρmin) + 1
  have hlamMax_nn : 0 ≤ lamMax := (hlam.trans_le hH_def.2.1).le
  have hρmax_nn : 0 ≤ ρmax := (hρmin.trans_le hpen_def.2.1).le
  have hγ_nn : 0 ≤ γ := by rw [assumptionGradGrowth_def] at hgrad; exact hgrad.2.2.1.le
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hy_all := (yInner_mem_of_le hexec).2.2
  refine ⟨R, hR_pos, fun j hj ℓ hℓ1 hℓ2 ↦ ?_⟩
  obtain ⟨_, _, hsteps, _⟩ := execution_step hexec hj
  have hs := hsteps ℓ hℓ1 hℓ2
  rw [isPDQNInnerStep_def] at hs
  have hmin : IsMinOn
      (fun x ↦ pdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) x (yInner (j - 1) (ℓ - 1)))
      Set.univ (xInner (j - 1) ℓ) := fun x _ ↦ hs.1 x
  have hρj_lo : ρmin ≤ ρ (j - 1) := (hpen_def.2.2.1 (j - 1)).1
  have hρj_hi : ρ (j - 1) ≤ ρmax := (hpen_def.2.2.1 (j - 1)).2
  have hρj_pos : 0 < ρ (j - 1) := hρmin.trans_le hρj_lo
  have hnorm_bound := norm_xMin_le_of_isMinOn_pdqnModel g (hH_def.2.2 (j - 1)).1
    hlam.le hρj_pos.le (hH_def.2.2 (j - 1)).2 hmin
  have hy_norm : ‖yInner (j - 1) (ℓ - 1)‖ ≤ ζ :=
    norm_le_zeta_of_mem_boundedC hC_bdd hgrad (hy_all j hj (ℓ - 1) (by omega)).1
  have hgx_norm : ‖g (xSeq (j - 1))‖ ≤ γ * M :=
    grad_norm_le_of_le_radius hgrad hM1 (hM_ge (j - 1))
  have hnum :
      lamMax * ‖xSeq (j - 1)‖ + ρ (j - 1) * ‖yInner (j - 1) (ℓ - 1)‖ + ‖g (xSeq (j - 1))‖ ≤
        lamMax * M + ρmax * ζ + γ * M := by
    have h1 : lamMax * ‖xSeq (j - 1)‖ ≤ lamMax * M :=
      mul_le_mul_of_nonneg_left (hM_ge (j - 1)) hlamMax_nn
    have h2 : ρ (j - 1) * ‖yInner (j - 1) (ℓ - 1)‖ ≤ ρmax * ζ :=
      mul_le_mul hρj_hi hy_norm (norm_nonneg _) hρmax_nn
    linarith
  have hden_pos : 0 < lamMin + ρmin := add_pos hlam hρmin
  have hle_div : ‖xInner (j - 1) ℓ‖ ≤ (lamMax * M + ρmax * ζ + γ * M) / (lamMin + ρmin) := by
    have hmul : (lamMin + ρmin) * ‖xInner (j - 1) ℓ‖ ≤ lamMax * M + ρmax * ζ + γ * M := by
      have h1 : (lamMin + ρmin) * ‖xInner (j - 1) ℓ‖ ≤
          (lamMin + ρ (j - 1)) * ‖xInner (j - 1) ℓ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    exact (le_div_iff₀ hden_pos).2 (by linarith)
  linarith

end BoundedCTheory

/-! ### 3. Inner-Loop Block-Coordinate Descent Convergence (`thm:BCD_convergence`(i) & (iii)) -/

section InnerConvergence

variable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
variable {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
variable {ρ lamMin : ℝ} {z y0 : EuclideanSpace ℝ (Fin n)}
variable {xInner yInner : ℕ → EuclideanSpace ℝ (Fin n)} {LInner : ℕ → Finset (Fin n)}

private lemma yInner_mem_innerSeq
    (hseq : IsPDQNInnerSeq C s g H ρ z y0 xInner yInner LInner) (ℓ : ℕ) :
    yInner ℓ ∈ C ∩ cardinalitySet n s := by
  rw [isPDQNInnerSeq_def] at hseq
  cases ℓ with
  | zero => rw [hseq.2.1]; exact hseq.1
  | succ k =>
    have hs := hseq.2.2 (k + 1) (by omega)
    rw [isPDQNInnerStep_def] at hs
    exact hs.2.2.1

/-- Theorem `thm:BCD_convergence`(i): along any `IsPDQNInnerSeq`, the inner model values
`Φ_{(ρ, z)}(xInner ℓ, yInner ℓ)` are nonincreasing for `1 ≤ ℓ`, bounded below by
`-‖g z‖^2 / (2 * lamMin)`, and convergent to a finite limit. -/
theorem thm_BCD_convergence_i
    (hlam : 0 < lamMin)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (hρ : 0 < ρ)
    (hseq : IsPDQNInnerSeq C s g H ρ z y0 xInner yInner LInner) :
    (∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ ℓ₂ →
      pdqnModel g H ρ z (xInner ℓ₂) (yInner ℓ₂) ≤
        pdqnModel g H ρ z (xInner ℓ₁) (yInner ℓ₁)) ∧
      (∀ ℓ : ℕ, -(‖g z‖ ^ 2) / (2 * lamMin) ≤ pdqnModel g H ρ z (xInner ℓ) (yInner ℓ)) ∧
      ∃ Lval : ℝ, Tendsto (fun ℓ ↦ pdqnModel g H ρ z (xInner ℓ) (yInner ℓ)) atTop (𝓝 Lval) := by
  have hseq_def := hseq; rw [isPDQNInnerSeq_def] at hseq_def
  have hstep_dec : ∀ ℓ : ℕ, 1 ≤ ℓ →
      pdqnModel g H ρ z (xInner (ℓ + 1)) (yInner (ℓ + 1)) ≤
        pdqnModel g H ρ z (xInner ℓ) (yInner ℓ) := by
    intro ℓ _
    have hs := hseq_def.2.2 (ℓ + 1) (by omega)
    rw [isPDQNInnerStep_def] at hs
    simp only [Nat.add_sub_cancel] at hs
    rcases hs with ⟨hx_min, ⟨π, _, i, _, _, hL_eq, _⟩, _, _, hy_min⟩
    have hy_mem := yInner_mem_innerSeq hseq ℓ
    have hy_sub : supportSet (yInner ℓ) ⊆ LInner (ℓ + 1) := by
      rw [hL_eq]; exact Finset.subset_union_left
    have h1 : pdqnModel g H ρ z (xInner (ℓ + 1)) (yInner (ℓ + 1)) ≤
        pdqnModel g H ρ z (xInner (ℓ + 1)) (yInner ℓ) :=
      hy_min (yInner ℓ) hy_mem hy_sub
    have h2 : pdqnModel g H ρ z (xInner (ℓ + 1)) (yInner ℓ) ≤
        pdqnModel g H ρ z (xInner ℓ) (yInner ℓ) :=
      hx_min (xInner ℓ)
    exact h1.trans h2
  have hmono : ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ ℓ₂ →
      pdqnModel g H ρ z (xInner ℓ₂) (yInner ℓ₂) ≤
        pdqnModel g H ρ z (xInner ℓ₁) (yInner ℓ₁) := by
    intro ℓ₁ ℓ₂ h1 h12
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction m with
    | zero => simp
    | succ k ih =>
      exact (hstep_dec (ℓ₁ + k) (by omega)).trans (ih (by omega))
  have hlb : ∀ ℓ : ℕ, -(‖g z‖ ^ 2) / (2 * lamMin) ≤
      pdqnModel g H ρ z (xInner ℓ) (yInner ℓ) := by
    intro ℓ
    have hbase := inner_add_half_quad_ge hlam hbound (xInner ℓ - z) (g z)
    have hpen_nn : 0 ≤ (1 / 2 : ℝ) * ρ * ‖xInner ℓ - yInner ℓ‖ ^ 2 := by positivity
    rw [pdqnModel_def]
    linarith
  let ψ : ℕ → ℝ := fun k ↦ pdqnModel g H ρ z (xInner (k + 1)) (yInner (k + 1))
  have hψ_anti : Antitone ψ := fun a b hab ↦ hmono (a + 1) (b + 1) (by omega) (by omega)
  have hψ_bdd : BddBelow (Set.range ψ) :=
    ⟨-(‖g z‖ ^ 2) / (2 * lamMin), by rintro _ ⟨k, rfl⟩; exact hlb (k + 1)⟩
  have hψ_lim : Tendsto ψ atTop (𝓝 (⨅ k : ℕ, ψ k)) := tendsto_atTop_ciInf hψ_anti hψ_bdd
  have hlim :
      Tendsto (fun ℓ ↦ pdqnModel g H ρ z (xInner ℓ) (yInner ℓ)) atTop (𝓝 (⨅ k : ℕ, ψ k)) :=
    (tendsto_add_atTop_iff_nat 1).1 hψ_lim
  exact ⟨hmono, hlb, ⨅ k : ℕ, ψ k, hlim⟩

/-- Exact quadratic-projection decrease `(ρ / 2) * ‖yInner ℓ - yInner (ℓ - 1)‖^2 ≤`
`Φ(x_ℓ, y_{ℓ-1}) - Φ(x_ℓ, y_ℓ)` via the Hilbert projection variational inequality on
`C ∩ supportSubspace (LInner ℓ)`. -/
theorem innerStep_y_model_decrease
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hρ : 0 < ρ)
    (hseq : IsPDQNInnerSeq C s g H ρ z y0 xInner yInner LInner)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (ρ / 2) * ‖yInner ℓ - yInner (ℓ - 1)‖ ^ 2 ≤
      pdqnModel g H ρ z (xInner ℓ) (yInner (ℓ - 1)) -
        pdqnModel g H ρ z (xInner ℓ) (yInner ℓ) := by
  have hseq_def := hseq; rw [isPDQNInnerSeq_def] at hseq_def
  have hs := hseq_def.2.2 ℓ hℓ
  rw [isPDQNInnerStep_def] at hs
  rcases hs with ⟨_, ⟨π, _, i, _, _, hL_eq, hL_card⟩, hy_mem, hy_sub, hy_min⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    C ∩ (supportSubspace (LInner ℓ) : Set (EuclideanSpace ℝ (Fin n)))
  have hy_prev_mem := yInner_mem_innerSeq hseq (ℓ - 1)
  have hy_prev_sub : supportSet (yInner (ℓ - 1)) ⊆ LInner ℓ := by
    rw [hL_eq]; exact Finset.subset_union_left
  have hy_prev_S : yInner (ℓ - 1) ∈ S :=
    ⟨hy_prev_mem.1, supportSet_subset_iff_mem_supportSubspace.1 hy_prev_sub⟩
  have hS_ne : S.Nonempty := ⟨yInner (ℓ - 1), hy_prev_S⟩
  have hS_cl : IsClosed S := hclosed.inter (isClosed_supportSubspace (LInner ℓ))
  have hS_cvx : Convex ℝ S := hconv.inter (supportSubspace (LInner ℓ)).convex
  have hproj : yInner ℓ = Optimization.metricProj S (xInner ℓ) :=
    (isMinOn_pdqnModel_y_iff_metricProj hclosed hconv g H hρ z (xInner ℓ) (yInner ℓ)
      hL_card.le hS_ne).1 ⟨hy_mem, hy_sub, hy_min⟩
  have hvi := Optimization.inner_sub_metricProj_le_zero hS_ne hS_cl hS_cvx (xInner ℓ) hy_prev_S
  rw [← hproj] at hvi
  have hsq : ‖xInner ℓ - yInner ℓ‖ ^ 2 + ‖yInner ℓ - yInner (ℓ - 1)‖ ^ 2 ≤
      ‖xInner ℓ - yInner (ℓ - 1)‖ ^ 2 := by
    have hid : xInner ℓ - yInner (ℓ - 1) =
        (xInner ℓ - yInner ℓ) - (yInner (ℓ - 1) - yInner ℓ) := by abel
    rw [hid, norm_sub_sq_real (xInner ℓ - yInner ℓ) (yInner (ℓ - 1) - yInner ℓ),
      norm_sub_rev (yInner (ℓ - 1)) (yInner ℓ)]
    linarith
  rw [pdqnModel_def, pdqnModel_def]
  have hdiff :
      ⟪xInner ℓ - z, g z⟫_ℝ + (1 / 2 : ℝ) * ⟪xInner ℓ - z, H (xInner ℓ - z)⟫_ℝ +
          (1 / 2 : ℝ) * ρ * ‖xInner ℓ - yInner (ℓ - 1)‖ ^ 2 -
        (⟪xInner ℓ - z, g z⟫_ℝ + (1 / 2 : ℝ) * ⟪xInner ℓ - z, H (xInner ℓ - z)⟫_ℝ +
          (1 / 2 : ℝ) * ρ * ‖xInner ℓ - yInner ℓ‖ ^ 2) =
        (ρ / 2) * (‖xInner ℓ - yInner (ℓ - 1)‖ ^ 2 - ‖xInner ℓ - yInner ℓ‖ ^ 2) := by
    ring
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Gradient relation `∇_x Φ_{(ρ, z)}(xInner ℓ, yInner ℓ) = ρ • (yInner (ℓ - 1) - yInner ℓ)` for
every inner step `ℓ ≥ 1`. -/
theorem innerStep_gradX_eq
    (hlam : 0 < lamMin) (hH : IsSelfAdjoint H)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (hρ : 0 < ρ)
    (hseq : IsPDQNInnerSeq C s g H ρ z y0 xInner yInner LInner)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    gradXpdqnModel g H ρ z (xInner ℓ) (yInner ℓ) = ρ • (yInner (ℓ - 1) - yInner ℓ) := by
  have hseq_def := hseq; rw [isPDQNInnerSeq_def] at hseq_def
  have hs := hseq_def.2.2 ℓ hℓ
  rw [isPDQNInnerStep_def] at hs
  have hmin : IsMinOn (fun x ↦ pdqnModel g H ρ z x (yInner (ℓ - 1))) Set.univ (xInner ℓ) :=
    fun x _ ↦ hs.1 x
  have hgrad0 : gradXpdqnModel g H ρ z (xInner ℓ) (yInner (ℓ - 1)) = 0 :=
    (isMinOn_pdqnModel_x_iff g hH (add_pos hlam hρ) hbound z (xInner ℓ) (yInner (ℓ - 1))).1 hmin
  calc gradXpdqnModel g H ρ z (xInner ℓ) (yInner ℓ)
      = gradXpdqnModel g H ρ z (xInner ℓ) (yInner ℓ) -
          gradXpdqnModel g H ρ z (xInner ℓ) (yInner (ℓ - 1)) := by rw [hgrad0, sub_zero]
    _ = ρ • (yInner (ℓ - 1) - yInner ℓ) := by
        rw [gradXpdqnModel_def, gradXpdqnModel_def]; module

/-- The `x`-gradient norms `‖∇_x Φ_{(ρ, z)}(xInner ℓ, yInner ℓ)‖` converge to `0` along every
inner BCD sequence. -/
theorem tendsto_gradXpdqnModel_innerSeq
    (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hlam : 0 < lamMin) (hH : IsSelfAdjoint H)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (hρ : 0 < ρ)
    (hseq : IsPDQNInnerSeq C s g H ρ z y0 xInner yInner LInner) :
    Tendsto (fun ℓ ↦ ‖gradXpdqnModel g H ρ z (xInner ℓ) (yInner ℓ)‖) atTop (𝓝 0) := by
  obtain ⟨_, _, Lval, hlim⟩ := thm_BCD_convergence_i hlam hbound hρ hseq
  have hseq_def := hseq; rw [isPDQNInnerSeq_def] at hseq_def
  have hlim_shift :
      Tendsto (fun k : ℕ ↦ pdqnModel g H ρ z (xInner (k + 1)) (yInner (k + 1))) atTop (𝓝 Lval) :=
    (tendsto_add_atTop_iff_nat 1).2 hlim
  have hlim_diff :
      Tendsto (fun k : ℕ ↦
        (2 * ρ) * (pdqnModel g H ρ z (xInner (k + 1)) (yInner (k + 1)) -
          pdqnModel g H ρ z (xInner (k + 2)) (yInner (k + 2)))) atTop (𝓝 0) := by
    have hlim2 :
        Tendsto (fun k : ℕ ↦ pdqnModel g H ρ z (xInner (k + 2)) (yInner (k + 2)))
          atTop (𝓝 Lval) :=
      (tendsto_add_atTop_iff_nat 1).2 hlim_shift
    have h0 : (2 * ρ) * (Lval - Lval) = 0 := by ring
    rw [← h0]
    exact (hlim_shift.sub hlim2).const_mul (2 * ρ)
  have hsq_le : ∀ k : ℕ,
      ‖gradXpdqnModel g H ρ z (xInner (k + 2)) (yInner (k + 2))‖ ^ 2 ≤
        (2 * ρ) * (pdqnModel g H ρ z (xInner (k + 1)) (yInner (k + 1)) -
          pdqnModel g H ρ z (xInner (k + 2)) (yInner (k + 2))) := by
    intro k
    have heq := innerStep_gradX_eq hlam hH hbound hρ hseq (ℓ := k + 2) (by omega)
    have hdec := innerStep_y_model_decrease hclosed hconv hρ hseq (ℓ := k + 2) (by omega)
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub] at heq hdec
    have hs := hseq_def.2.2 (k + 2) (by omega)
    rw [isPDQNInnerStep_def] at hs
    rw [hsub] at hs
    have hx_dec : pdqnModel g H ρ z (xInner (k + 2)) (yInner (k + 1)) ≤
        pdqnModel g H ρ z (xInner (k + 1)) (yInner (k + 1)) :=
      hs.1 (xInner (k + 1))
    have hnorm_sq : ‖gradXpdqnModel g H ρ z (xInner (k + 2)) (yInner (k + 2))‖ ^ 2 =
        (2 * ρ) * ((ρ / 2) * ‖yInner (k + 2) - yInner (k + 1)‖ ^ 2) := by
      rw [heq, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow, norm_sub_rev]
      ring
    rw [hnorm_sq]
    exact mul_le_mul_of_nonneg_left (hdec.trans (by linarith)) (by positivity)
  have hsq_tend :
      Tendsto (fun k : ℕ ↦ ‖gradXpdqnModel g H ρ z (xInner (k + 2)) (yInner (k + 2))‖ ^ 2)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_diff
      (fun _ ↦ sq_nonneg _) hsq_le
  have hnorm_shift :
      Tendsto (fun k : ℕ ↦ ‖gradXpdqnModel g H ρ z (xInner (k + 2)) (yInner (k + 2))‖)
        atTop (𝓝 0) := by
    have := hsq_tend.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  exact (tendsto_add_atTop_iff_nat 2).1 hnorm_shift

/-- Theorem `thm:BCD_convergence`(iii): for every tolerance `ε > 0`, the inner loop attains
`‖∇_x Φ_{(ρ, z)}(xInner ℓ, yInner ℓ)‖ ≤ ε` at some finite step `ℓ ≥ 1`. -/
theorem thm_BCD_convergence_iii
    (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hlam : 0 < lamMin) (hH : IsSelfAdjoint H)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (hρ : 0 < ρ)
    (hseq : IsPDQNInnerSeq C s g H ρ z y0 xInner yInner LInner) :
    ∀ ε : ℝ, 0 < ε → ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ‖gradXpdqnModel g H ρ z (xInner ℓ) (yInner ℓ)‖ ≤ ε := by
  intro ε hε
  have htend := tendsto_gradXpdqnModel_innerSeq hclosed hconv hlam hH hbound hρ hseq
  have hev := (htend.eventually (Iio_mem_nhds hε)).and (eventually_ge_atTop 1)
  obtain ⟨ℓ, hlt, h1⟩ := hev.exists
  exact ⟨ℓ, h1, hlt.le⟩

end InnerConvergence

/-! ### 4. Subsequential Outer Convergence on Bounded `C` (`thm:outer-model-CCAM`(i) & (ii)) -/

section BoundedOuterConvergence

variable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {r cHat ρmin ρmax τ γ ζ c lamMin lamMax : ℝ}
variable {ε η : ℕ → ℝ}
variable {H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {ρ : ℕ → ℝ} {x0 y0 : EuclideanSpace ℝ (Fin n)}
variable {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)}
variable {xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin n)}
variable {LInner : ℕ → ℕ → Finset (Fin n)} {termStep : ℕ → ℕ}
variable {y0Inner : ℕ → EuclideanSpace ℝ (Fin n)} {restartFlag : ℕ → Bool}
variable {upsilon : ℕ → ℝ}

/-- Theorem `thm:outer-model-CCAM`(i) and (ii) on bounded `C`: there exists a convergent
subsequence `(xSeq (φ k), ySeq (φ k), ρ (φ k)) → (xStar, yStar, ρStar)` with `yStar ∈ C ∩ C_s`
and `yStar` minimizing `v ↦ Φ_{(ρStar, xStar)}(xStar, coordEmbed (supportSet yStar) v)` over
`restrictSet C (supportSet yStar)` (for any operator `HStar`). -/
theorem thm_outer_model_CCAM_i_ii_boundedC
    (hC_bdd : BddAbove (norm '' C)) (hζ_pos : 0 < ζ)
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    ∃ (φ : ℕ → ℕ) (xStar yStar : EuclideanSpace ℝ (Fin n)) (ρStar : ℝ),
      StrictMono φ ∧
      ρStar ∈ Set.Icc ρmin ρmax ∧
      Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ ySeq (φ k)) atTop (𝓝 yStar) ∧
      Tendsto (fun k ↦ ρ (φ k)) atTop (𝓝 ρStar) ∧
      yStar ∈ C ∩ cardinalitySet n s ∧
      (∀ i : Fin n, i ∉ supportSet yStar → yStar i = 0) ∧
      (supportSet yStar).card ≤ s ∧
      (∀ (HStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        ∀ v ∈ restrictSet C (supportSet yStar),
          pdqnModel g HStar ρStar xStar xStar
            (coordEmbed (supportSet yStar) (coordRestrict (supportSet yStar) yStar)) ≤
          pdqnModel g HStar ρStar xStar xStar (coordEmbed (supportSet yStar) v)) := by
  have hgrad_def := hgrad; rw [assumptionGradGrowth_def] at hgrad_def
  have hpen_def := hpen; rw [assumptionPenalty_def] at hpen_def
  have hC_cl : IsClosed C := by rw [isType1Symmetric_def] at hgrad_def; exact hgrad_def.1.1.1
  have hall := (lem_uniform_bound_boundedC_all_le hC_bdd hζ_pos hH hgrad hpen hexec).1
  have hy_all := (yInner_mem_of_le hexec).1
  let M : ℝ := max ‖x0‖ (c * ζ)
  let Kset : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) :=
    (Metric.closedBall 0 M ×ˢ Metric.closedBall 0 ζ) ×ˢ Set.Icc ρmin ρmax
  have hK_cpt : IsCompact Kset :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) M).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ζ)).prod isCompact_Icc
  let zSeq : ℕ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ :=
    fun k ↦ ((xSeq (k + 1), ySeq (k + 1)), ρ (k + 1))
  have hz_mem : ∀ k : ℕ, zSeq k ∈ Kset := fun k ↦
    ⟨⟨mem_closedBall_zero_iff.2 (hall (k + 1)),
      mem_closedBall_zero_iff.2 (norm_le_zeta_of_mem_boundedC hC_bdd hgrad (hy_all (k + 1)).1)⟩,
      hpen_def.2.2.1 (k + 1)⟩
  obtain ⟨⟨⟨xStar, yStar⟩, ρStar⟩, hlim_mem, ψ, hψ_mono, hψ_lim⟩ :=
    hK_cpt.tendsto_subseq hz_mem
  have hfreq_exists : ∃ᶠ k in atTop,
      ∃ L ∈ (Finset.univ : Finset (Finset (Fin n))),
        LInner (ψ k) (termStep (ψ k + 1)) = L :=
    Filter.Frequently.of_forall fun k ↦
      ⟨LInner (ψ k) (termStep (ψ k + 1)), Finset.mem_univ _, rfl⟩
  rw [Finset.frequently_exists] at hfreq_exists
  obtain ⟨L, _, hL_freq⟩ := hfreq_exists
  obtain ⟨α, hα_mono, hα_eq⟩ := extraction_of_frequently_atTop hL_freq
  let φ : ℕ → ℕ := fun k ↦ ψ (α k) + 1
  have hφ_pos : ∀ k : ℕ, 1 ≤ φ k := fun k ↦ Nat.succ_le_succ (Nat.zero_le _)
  have hφ_mono : StrictMono φ := fun a b hab ↦
    Nat.add_lt_add_right (hψ_mono (hα_mono hab)) 1
  have hφ_lim : Tendsto (fun k ↦ zSeq (ψ (α k))) atTop (𝓝 ((xStar, yStar), ρStar)) :=
    hψ_lim.comp hα_mono.tendsto_atTop
  have hx_lim : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar) :=
    (continuous_fst.fst.tendsto _).comp hφ_lim
  have hy_lim : Tendsto (fun k ↦ ySeq (φ k)) atTop (𝓝 yStar) :=
    (continuous_snd.comp continuous_fst |>.tendsto _).comp hφ_lim
  have hρ_lim : Tendsto (fun k ↦ ρ (φ k)) atTop (𝓝 ρStar) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hCCs_cl : IsClosed (C ∩ cardinalitySet n s) := hC_cl.inter (cardinalitySet_isClosed n s)
  have hyStar_mem : yStar ∈ C ∩ cardinalitySet n s :=
    hCCs_cl.mem_of_tendsto hy_lim (Filter.Eventually.of_forall fun k ↦ hy_all (φ k))
  have hyStar_card : (supportSet yStar).card ≤ s := by
    rw [card_supportSet_eq_l0Norm]
    exact mem_cardinalitySet_iff.1 hyStar_mem.2
  have hyStar_off : ∀ i : Fin n, i ∉ supportSet yStar → yStar i = 0 := fun i hi ↦ by
    rw [mem_supportSet_iff, not_not] at hi; exact hi
  have hL_card : L.card = s := by
    obtain ⟨_, hterm0, hsteps, _⟩ := execution_step hexec (j := φ 0) (hφ_pos 0)
    have hs0 := hsteps (termStep (φ 0)) hterm0 le_rfl
    rw [isPDQNInnerStep_def] at hs0
    rcases hs0.2.1 with ⟨_, _, _, _, _, _, hcard⟩
    have hL0 : LInner (φ 0 - 1) (termStep (φ 0)) = L := by
      simpa [φ] using hα_eq 0
    rwa [← hL0]
  have hyStar_sub_L : supportSet yStar ⊆ L := by
    intro i hi
    by_contra hiL
    have hy_zero_k : ∀ k : ℕ, ySeq (φ k) i = 0 := fun k ↦ by
      obtain ⟨_, hterm, hsteps, _, _, _, _, hy_eq, _⟩ :=
        execution_step hexec (j := φ k) (hφ_pos k)
      have hsk := hsteps (termStep (φ k)) hterm le_rfl
      rw [isPDQNInnerStep_def] at hsk
      have hsub : supportSet (ySeq (φ k)) ⊆ L := by
        rw [hy_eq]
        have hLk : LInner (φ k - 1) (termStep (φ k)) = L := by
          simpa [φ] using hα_eq k
        rw [← hLk]
        exact hsk.2.2.2.1
      exact mem_supportSubspace_iff.1 (supportSet_subset_iff_mem_supportSubspace.1 hsub) i hiL
    have htend_i : Tendsto (fun k ↦ ySeq (φ k) i) atTop (𝓝 (yStar i)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).tendsto yStar).comp hy_lim
    have hyStar_i : yStar i = 0 :=
      isClosed_singleton.mem_of_tendsto htend_i (Filter.Eventually.of_forall hy_zero_k)
    exact (mem_supportSet_iff.1 hi) hyStar_i
  have hyStar_embed :
      coordEmbed (supportSet yStar) (coordRestrict (supportSet yStar) yStar) = yStar :=
    coordEmbed_coordRestrict_of_subset Subset.rfl
  refine ⟨φ, xStar, yStar, ρStar, hφ_mono, hlim_mem.2, hx_lim, hy_lim, hρ_lim,
    hyStar_mem, hyStar_off, hyStar_card, fun HStar v hv ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) := coordEmbed (supportSet yStar) v
  have hw_C : w ∈ C := mem_restrictSet_iff.1 hv
  have hw_sub : supportSet w ⊆ L :=
    (supportSet_coordEmbed_subset (supportSet yStar) v).trans hyStar_sub_L
  have hw_Cs : w ∈ cardinalitySet n s := by
    rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm, ← hL_card]
    exact Finset.card_le_card hw_sub
  have hnorm_k : ∀ k : ℕ, ‖xSeq (φ k) - ySeq (φ k)‖ ≤ ‖xSeq (φ k) - w‖ := by
    intro k
    obtain ⟨_, hterm, hsteps, _, _, _, hx_eq, hy_eq, _⟩ :=
      execution_step hexec (j := φ k) (hφ_pos k)
    have hsk := hsteps (termStep (φ k)) hterm le_rfl
    rw [isPDQNInnerStep_def] at hsk
    have hLk : LInner (φ k - 1) (termStep (φ k)) = L := by simpa [φ] using hα_eq k
    have hobj := hsk.2.2.2.2 w ⟨hw_C, hw_Cs⟩ (hLk.symm ▸ hw_sub)
    rw [← hx_eq, ← hy_eq, pdqnModel_def, pdqnModel_def] at hobj
    have hρ_pos : 0 < ρ (φ k - 1) := hpen_def.1.trans_le (hpen_def.2.2.1 (φ k - 1)).1
    have hsq_le : ‖xSeq (φ k) - ySeq (φ k)‖ ^ 2 ≤ ‖xSeq (φ k) - w‖ ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * ρ (φ k - 1))
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq_le
  have hnorm_lim : ‖xStar - yStar‖ ≤ ‖xStar - w‖ := by
    have ht1 : Tendsto (fun k ↦ ‖xSeq (φ k) - ySeq (φ k)‖) atTop (𝓝 ‖xStar - yStar‖) :=
      (hx_lim.sub hy_lim).norm
    have ht2 : Tendsto (fun k ↦ ‖xSeq (φ k) - w‖) atTop (𝓝 ‖xStar - w‖) :=
      (hx_lim.sub tendsto_const_nhds).norm
    exact le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall hnorm_k)
  have hρStar_nn : 0 ≤ ρStar := hpen_def.1.le.trans hlim_mem.2.1
  rw [hyStar_embed, pdqnModel_def, pdqnModel_def]
  simp only [sub_self, inner_zero_left, map_zero, inner_zero_right, mul_zero, add_zero, zero_add]
  have hsq : ‖xStar - yStar‖ ^ 2 ≤ ‖xStar - w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_lim 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Theorem `thm:outer-model-CCAM`(iii), clause 1 (`PDQN.tex` line 1765): for every `PD-QN`
execution (unconditionally, without requiring bounded `C` or Assumptions 1–3), the inner
termination model gradient `∇_x Φ_{(ρ^(j-1), x^(j-1))}(x^(j), y^(j))` converges to `0` as
`j → ∞` (whereas the limit-model claim `∇_x Φ_{(ρ^*, x^*)}(x^*, y^*) = 0` fails in general,
as refuted by `exists_isPDQNExecution_B_zero_restarts`). -/
theorem thm_outer_model_CCAM_iii_grad_tendsto_zero
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon) :
    Tendsto
      (fun j ↦ gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) (xSeq j) (ySeq j))
      atTop (𝓝 0) := by
  have hexec_def := hexec
  rw [isPDQNExecution_def] at hexec_def
  have hε_lim : Tendsto ε atTop (𝓝 0) := hexec_def.2.2.2.2.2.2.2.2.1
  have hε_shift : Tendsto (fun j : ℕ ↦ ε (j - 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (by simpa using hε_lim)
  refine squeeze_zero_norm' ?_ hε_shift
  refine eventually_atTop.2 ⟨1, fun j hj ↦ ?_⟩
  obtain ⟨_, _, _, _, hstop, _, hx_eq, hy_eq, _⟩ := execution_step hexec (j := j) hj
  simpa [hx_eq, hy_eq] using hstop

end BoundedOuterConvergence

end Papers.arxiv_2601_12383
