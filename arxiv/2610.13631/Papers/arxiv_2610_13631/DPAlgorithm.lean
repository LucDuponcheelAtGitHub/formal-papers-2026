module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2610_13631.DualNormSubgradient
public import Papers.arxiv_2610_13631.ProblemSetup

/-!
# Differentially Private Federated Multiclass DRO Algorithm

Formalizes Section 4, the subgradient and convexity properties
used in Section 5, Section 6, and
Appendix A.5 of `arXiv:2610.13631v1` (*"Private and Distributionally
Robust Federated Multiclass Classification"*):

1. **Bertsekas quadratic penalty and augmented local objectives**: `bertsekasPenalty`,
   `localNonsmoothObj`, `localAugmentedObj`, and the split-label reformulation
   `localRobustLoss_eq_max_split`.
2. **Constructive subgradients, convexity, and subgradient bounds**: explicit subgradients
   `subgradRobustLossM`, `subgradRobustLossLam`, `subgradBertsekasM`, `subgradBertsekasLam`,
   `subgradNonsmoothM`, `subgradNonsmoothLam`, `subgradAugmentedObjM`, `subgradAugmentedObjLam`
   (building on `subgradDualNormPenalty` from `DualNormSubgradient`), exact subgradient
   inequalities, global convexity `convexOn_localAugmentedObj`, Frobenius norm bounds, and
   interval bounds.
3. **Proximal linearized Lagrangian surrogate and closed-form update**:
   `proxLinearizedLagrangian`, `dpClientUpdateM`, `dpClientUpdateLam`, completing-the-square
   identity `proxLinearizedLagrangian_eq_min_add`, and unique global minimizer characterization
   `isMin_proxLinearizedLagrangian_iff`.
4. **Coercivity of the proximal linearized surrogate**: `proxLinearizedLagrangian_coercive` and
   `tendsto_proxLinearizedLagrangian_atTop`.
5. **DP-Fed DRO algorithm and finite-horizon trajectory boundedness**: `DPFedDROState`,
   `dpFedDROStep`, `dpFedDROTrace`, weighted consensus dual sum invariance
   `dpFedDROTrace_dual_sum_eq_zero`, multiplier nonnegativity `tau_g_nonneg`, and finite-horizon
   trajectory boundedness `dpFedDRO_trajectory_bounded`.

## Main declarations

- `Papers.arxiv_2610_13631.bertsekasPenalty`, `Papers.arxiv_2610_13631.localNonsmoothObj`,
  `Papers.arxiv_2610_13631.localAugmentedObj`,
  `Papers.arxiv_2610_13631.localRobustLoss_eq_max_split`.
- `Papers.arxiv_2610_13631.subgradRobustLossM`,
  `Papers.arxiv_2610_13631.subgradRobustLossLam`,
  `Papers.arxiv_2610_13631.subgradRobustLoss_ineq`,
  `Papers.arxiv_2610_13631.norm_subgradRobustLossM_le`,
  `Papers.arxiv_2610_13631.subgradRobustLossLam_mem_Icc`,
  `Papers.arxiv_2610_13631.subgradBertsekasM`,
  `Papers.arxiv_2610_13631.subgradBertsekasLam`,
  `Papers.arxiv_2610_13631.subgradBertsekas_ineq`,
  `Papers.arxiv_2610_13631.norm_subgradBertsekasM_le`,
  `Papers.arxiv_2610_13631.abs_subgradBertsekasLam_le`,
  `Papers.arxiv_2610_13631.subgradNonsmoothM`,
  `Papers.arxiv_2610_13631.subgradNonsmoothLam`,
  `Papers.arxiv_2610_13631.abs_subgradNonsmoothM_part_le`,
  `Papers.arxiv_2610_13631.abs_r_add_subgradRobustLossLam_avg_le`,
  `Papers.arxiv_2610_13631.subgradAugmentedObjM`,
  `Papers.arxiv_2610_13631.subgradAugmentedObjLam`,
  `Papers.arxiv_2610_13631.subgradAugmentedObj_ineq`,
  `Papers.arxiv_2610_13631.convexOn_localAugmentedObj`.
- `Papers.arxiv_2610_13631.proxLinearizedLagrangian`,
  `Papers.arxiv_2610_13631.dpClientUpdateM`,
  `Papers.arxiv_2610_13631.dpClientUpdateLam`,
  `Papers.arxiv_2610_13631.proxLinearizedLagrangian_eq_min_add`,
  `Papers.arxiv_2610_13631.isMin_proxLinearizedLagrangian_iff`.
- `Papers.arxiv_2610_13631.proxLinearizedLagrangian_coercive`,
  `Papers.arxiv_2610_13631.tendsto_proxLinearizedLagrangian_atTop`.
- `Papers.arxiv_2610_13631.DPFedDROState`, `Papers.arxiv_2610_13631.dpFedDROStep`,
  `Papers.arxiv_2610_13631.dpFedDROTrace`,
  `Papers.arxiv_2610_13631.dpFedDROTrace_dual_sum_eq_zero`,
  `Papers.arxiv_2610_13631.tau_g_nonneg`,
  `Papers.arxiv_2610_13631.dpFedDRO_trajectory_bounded`.

## Source correspondence

- `main.tex`:
  - Section 4 (lines 315–383) and Algorithm 2 (lines 327–355).
  - Section 6 (lines 514–560).
  - Appendix A.5 (lines 1684–2082): Lemma 4 (lines 1687–1693) and Lemma 5 (lines 1968–2011).
  - Subgradient estimates in Appendices A.2 (lines 927–1013), A.3 (lines 1015–1088), and A.7
    (lines 3032–3115).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2610_13631

/-! ### 1. Bertsekas quadratic penalty and augmented client objectives -/

section Objectives

/-- Bertsekas quadratic penalty term
`(2 * γ)⁻¹ * ((max 0 (τ_g + γ * (φ(M_g) - λ_g))) ^ 2 - τ_g ^ 2)`
moving the dual-norm constraint `φ(M_g) ≤ λ_g` into the unconstrained client objective. -/
@[expose]
noncomputable def bertsekasPenalty {K P : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : ℝ :=
  (2 * γ)⁻¹ * ((max 0 (τ_g + γ * (dualNormPenalty e M_g - lam_g))) ^ 2 - τ_g ^ 2)

/-- Definitional unfolding of `bertsekasPenalty`. -/
theorem bertsekasPenalty_def {K P : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    bertsekasPenalty e γ τ_g M_g lam_g =
      (2 * γ)⁻¹ * ((max 0 (τ_g + γ * (dualNormPenalty e M_g - lam_g))) ^ 2 - τ_g ^ 2) :=
  rfl

/-- For `0 < γ` and `0 ≤ τ_g`, any primal-dual pair `(M_g, λ_g)` satisfying the dual-norm
constraint `dualNormPenalty e M_g ≤ λ_g` incurs nonpositive Bertsekas penalty. -/
theorem bertsekasPenalty_nonpos_of_dualNormPenalty_le {K P : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {γ τ_g : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ_g)
    {M_g : Matrix (Fin K) (Fin P) ℝ} {lam_g : ℝ} (hfeas : dualNormPenalty e M_g ≤ lam_g) :
    bertsekasPenalty e γ τ_g M_g lam_g ≤ 0 := by
  rw [bertsekasPenalty_def]
  have hmul : γ * (dualNormPenalty e M_g - lam_g) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr hfeas)
  have hmax_le : max 0 (τ_g + γ * (dualNormPenalty e M_g - lam_g)) ≤ τ_g :=
    max_le hτ (add_le_of_nonpos_right hmul)
  have hsq : max 0 (τ_g + γ * (dualNormPenalty e M_g - lam_g)) ^ 2 ≤ τ_g ^ 2 :=
    sq_le_sq' (by linarith [le_max_left (0 : ℝ) (τ_g + γ * (dualNormPenalty e M_g - lam_g))])
      hmax_le
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) (sub_nonpos.mpr hsq)

/-- Nonsmooth part `f(M_g, λ_g)` of client `g`'s augmented objective, combining the empirical
robust Crammer–Singer loss average with the Bertsekas quadratic penalty. -/
@[expose]
noncomputable def localNonsmoothObj {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : ℝ :=
  (N_g : ℝ)⁻¹ * (∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g) +
    bertsekasPenalty e γ τ_g M_g lam_g

/-- Definitional unfolding of `localNonsmoothObj`. -/
theorem localNonsmoothObj_def {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    localNonsmoothObj e κ γ samples τ_g M_g lam_g =
      (N_g : ℝ)⁻¹ * (∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g) +
        bertsekasPenalty e γ τ_g M_g lam_g :=
  rfl

/-- Augmented non-consensus local client objective
`h_g(M_g, λ_g; τ_g) := λ_g r_g + f(M_g, λ_g)`. -/
@[expose]
noncomputable def localAugmentedObj {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : ℝ :=
  lam_g * r_g + localNonsmoothObj e κ γ samples τ_g M_g lam_g

/-- Definitional unfolding of `localAugmentedObj`. -/
theorem localAugmentedObj_def {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    localAugmentedObj e r_g κ γ samples τ_g M_g lam_g =
      lam_g * r_g + localNonsmoothObj e κ γ samples τ_g M_g lam_g :=
  rfl

theorem filter_oneHotLabel_ne_nonempty {K : ℕ} (hK : 2 ≤ K)
    {y_n : EuclideanSpace ℝ (Fin K)} (hy_n : y_n ∈ oneHotLabelSet K) :
    (Finset.univ.filter (fun k : Fin K ↦ oneHotLabel k ≠ y_n)).Nonempty := by
  obtain ⟨j, rfl⟩ := mem_oneHotLabelSet_iff.mp hy_n
  have hj_lt : (j : ℕ) < K := j.isLt
  let k : Fin K := ⟨if (j : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun h ↦ ?_⟩⟩
  have hval : (k : ℕ) = (j : ℕ) := congrArg Fin.val (oneHotLabel_injective h)
  dsimp [k] at hval
  split_ifs at hval <;> omega

/-- Equivalence between `localRobustLoss` and the split maximum over the observed class `y_n` and
perturbed classes `y ≠ y_n` when `2 ≤ K` and `y_n ∈ oneHotLabelSet K`. -/
theorem localRobustLoss_eq_max_split {K P : ℕ} [NeZero K] (hK : 2 ≤ K) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) {y_n : EuclideanSpace ℝ (Fin K)}
    (hy_n : y_n ∈ oneHotLabelSet K) (lam_g : ℝ) :
    localRobustLoss e κ M_g x_n y_n lam_g =
      max (crammerSingerLoss M_g (e x_n) y_n)
        ((Finset.univ.filter (fun k : Fin K ↦ oneHotLabel k ≠ y_n)).sup'
          (filter_oneHotLabel_ne_nonempty hK hy_n)
          (fun k : Fin K ↦ crammerSingerLoss M_g (e x_n) (oneHotLabel k) - κ * lam_g)) := by
  obtain ⟨j, hy_eq⟩ := mem_oneHotLabelSet_iff.mp hy_n
  subst hy_eq
  let S : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ oneHotLabel k ≠ oneHotLabel j)
  have hS : S.Nonempty := filter_oneHotLabel_ne_nonempty hK (oneHotLabel_mem_oneHotLabelSet j)
  let f : Fin K → ℝ := fun k ↦
    crammerSingerLoss M_g (e x_n) (oneHotLabel k) -
      if oneHotLabel k = oneHotLabel j then 0 else κ * lam_g
  let g : Fin K → ℝ := fun k ↦ crammerSingerLoss M_g (e x_n) (oneHotLabel k) - κ * lam_g
  change Finset.univ.sup' Finset.univ_nonempty f =
    max (crammerSingerLoss M_g (e x_n) (oneHotLabel j)) (S.sup' hS g)
  have hS_eq : S.sup' hS g = S.sup' hS f := by
    refine Finset.sup'_congr hS rfl fun k hk ↦ ?_
    have hne : oneHotLabel k ≠ oneHotLabel j := (Finset.mem_filter.mp hk).2
    simp [f, g, hne]
  rw [hS_eq]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty f fun k _ ↦ ?_) (max_le ?_ ?_)
  · by_cases hkj : oneHotLabel k = oneHotLabel j
    · have hkj' : k = j := oneHotLabel_injective hkj
      subst hkj'
      have hj_eq : f k = crammerSingerLoss M_g (e x_n) (oneHotLabel k) := by simp [f]
      rw [hj_eq]
      exact le_max_left _ _
    · exact le_max_of_le_right (Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩))
  · have hj_eq : crammerSingerLoss M_g (e x_n) (oneHotLabel j) = f j := by simp [f]
    rw [hj_eq]
    exact Finset.le_sup' f (Finset.mem_univ j)
  · exact Finset.sup'_le hS f fun k _ ↦ Finset.le_sup' f (Finset.mem_univ k)

end Objectives

/-! ### 2. Constructive subgradients, subgradient inequalities, convexity, and bounds -/

section Subgradients

/-- Explicit scalar subgradient `∂_{λ_g} R_g(M_g, λ_g; τ_g)` of the Bertsekas quadratic penalty. -/
@[expose]
noncomputable def subgradBertsekasLam {K P : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : ℝ :=
  -max 0 (τ_g + γ * (dualNormPenalty e M_g - lam_g))

/-- Upper bound on `|∂_{λ_g} R_g(M_g, λ_g; τ_g)|` in terms of `|τ_g|`, `φ(M_g)`, and
`max 0 (-λ_g)`. -/
theorem abs_subgradBertsekasLam_le {K P : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {γ : ℝ} (hγ : 0 ≤ γ) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    |subgradBertsekasLam e γ τ_g M_g lam_g| ≤
      |τ_g| + γ * dualNormPenalty e M_g + γ * max 0 (-lam_g) := by
  dsimp [subgradBertsekasLam]
  rw [abs_neg, abs_of_nonneg (le_max_left _ _)]
  have h0 : 0 ≤ |τ_g| + γ * dualNormPenalty e M_g + γ * max 0 (-lam_g) :=
    add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hγ (dualNormPenalty_nonneg e M_g)))
      (mul_nonneg hγ (le_max_left _ _))
  refine max_le h0 ?_
  have hτ : τ_g ≤ |τ_g| := le_abs_self τ_g
  have hlam : -lam_g ≤ max 0 (-lam_g) := le_max_right 0 (-lam_g)
  nlinarith

section NeZeroK

variable {K P : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Active class index pair `(y_star, c_star) : Fin K × Fin K` attaining the outer and inner maxima
in `localRobustLoss e κ M_g x_n y_n lam_g`. -/
@[expose]
noncomputable def robustLossActivePair (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g : ℝ) : Fin K × Fin K :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun q : Fin K × Fin K ↦
      (M_g *ᵥ e x_n) q.2 - (M_g *ᵥ e x_n) q.1 + (if q.2 = q.1 then (0 : ℝ) else 1) -
        (if oneHotLabel q.1 = y_n then 0 else κ * lam_g))
    Finset.univ_nonempty)

private lemma localRobustLoss_eq_sup'_prod (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g : ℝ) :
    localRobustLoss e κ M_g x_n y_n lam_g =
      Finset.univ.sup' Finset.univ_nonempty (fun q : Fin K × Fin K ↦
        (M_g *ᵥ e x_n) q.2 - (M_g *ᵥ e x_n) q.1 + (if q.2 = q.1 then (0 : ℝ) else 1) -
          (if oneHotLabel q.1 = y_n then 0 else κ * lam_g)) := by
  let G : Fin K × Fin K → ℝ := fun q ↦
    (M_g *ᵥ e x_n) q.2 - (M_g *ᵥ e x_n) q.1 + (if q.2 = q.1 then (0 : ℝ) else 1) -
      (if oneHotLabel q.1 = y_n then 0 else κ * lam_g)
  change Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦
    crammerSingerLoss M_g (e x_n) (oneHotLabel k) -
      if oneHotLabel k = y_n then 0 else κ * lam_g) =
    Finset.univ.sup' Finset.univ_nonempty G
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty G fun q _ ↦ ?_)
  · rw [crammerSingerLoss_oneHotLabel, sub_le_iff_le_add]
    refine Finset.sup'_le Finset.univ_nonempty _ fun c _ ↦ ?_
    have hle : G (k, c) ≤ Finset.univ.sup' Finset.univ_nonempty G :=
      Finset.le_sup' G (Finset.mem_univ (k, c))
    dsimp [G] at hle
    linarith
  · have hcs : (M_g *ᵥ e x_n) q.2 - (M_g *ᵥ e x_n) q.1 + (if q.2 = q.1 then (0 : ℝ) else 1) ≤
        crammerSingerLoss M_g (e x_n) (oneHotLabel q.1) := by
      rw [crammerSingerLoss_oneHotLabel]
      exact Finset.le_sup'
        (fun c : Fin K ↦ (M_g *ᵥ e x_n) c - (M_g *ᵥ e x_n) q.1 + if c = q.1 then 0 else 1)
        (Finset.mem_univ q.2)
    have houter := Finset.le_sup' (fun k : Fin K ↦
      crammerSingerLoss M_g (e x_n) (oneHotLabel k) -
        if oneHotLabel k = y_n then 0 else κ * lam_g)
      (Finset.mem_univ q.1)
    dsimp [G]
    linarith

/-- Explicit matrix subgradient `∂_{M_g} L_n(M_g, λ_g) = (v_{(c^*)} - v_{(k^*)}) (e x_n)ᵀ`
of the sample-wise robust Crammer–Singer loss. -/
@[expose]
noncomputable def subgradRobustLossM (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g : ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  let p := robustLossActivePair e κ M_g x_n y_n lam_g
  Matrix.vecMulVec (oneHotLabel p.2 - oneHotLabel p.1).ofLp (e x_n)

/-- Explicit scalar subgradient `∂_{λ_g} L_n(M_g, λ_g) ∈ {-κ, 0}` of the sample-wise robust
Crammer–Singer loss. -/
@[expose]
noncomputable def subgradRobustLossLam (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g : ℝ) : ℝ :=
  let p := robustLossActivePair e κ M_g x_n y_n lam_g
  if oneHotLabel p.1 = y_n then 0 else -κ

/-- Exact joint subgradient inequality for `localRobustLoss` with respect to `(M_g, λ_g)`. -/
theorem subgradRobustLoss_ineq (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g M_g' : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g lam_g' : ℝ) :
    ⟪subgradRobustLossM e κ M_g x_n y_n lam_g, M_g' - M_g⟫ +
        subgradRobustLossLam e κ M_g x_n y_n lam_g * (lam_g' - lam_g) ≤
      localRobustLoss e κ M_g' x_n y_n lam_g' - localRobustLoss e κ M_g x_n y_n lam_g := by
  let G : Matrix (Fin K) (Fin P) ℝ → ℝ → Fin K × Fin K → ℝ := fun M lam q ↦
    (M *ᵥ e x_n) q.2 - (M *ᵥ e x_n) q.1 + (if q.2 = q.1 then (0 : ℝ) else 1) -
      (if oneHotLabel q.1 = y_n then 0 else κ * lam)
  let p := robustLossActivePair e κ M_g x_n y_n lam_g
  have hp_max := (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (G M_g lam_g) Finset.univ_nonempty)).2
  have hval : localRobustLoss e κ M_g x_n y_n lam_g = G M_g lam_g p := by
    rw [localRobustLoss_eq_sup'_prod]
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty (G M_g lam_g) fun q hq ↦ hp_max q hq)
      (Finset.le_sup' (G M_g lam_g) (Finset.mem_univ p))
  have hval' : G M_g' lam_g' p ≤ localRobustLoss e κ M_g' x_n y_n lam_g' := by
    rw [localRobustLoss_eq_sup'_prod]
    exact Finset.le_sup' (G M_g' lam_g') (Finset.mem_univ p)
  have hmat : ⟪subgradRobustLossM e κ M_g x_n y_n lam_g, M_g' - M_g⟫ =
      ((M_g' *ᵥ e x_n) p.2 - (M_g' *ᵥ e x_n) p.1) -
        ((M_g *ᵥ e x_n) p.2 - (M_g *ᵥ e x_n) p.1) := by
    dsimp [subgradRobustLossM, p]
    rw [inner_vecMulVec]
    simp only [oneHotLabel_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.sub_mulVec, Pi.sub_apply]
    ring
  have hlam : subgradRobustLossLam e κ M_g x_n y_n lam_g * (lam_g' - lam_g) =
      -(if oneHotLabel p.1 = y_n then 0 else κ * lam_g') +
        (if oneHotLabel p.1 = y_n then 0 else κ * lam_g) := by
    dsimp [subgradRobustLossLam, p]
    split_ifs <;> ring
  dsimp [G] at hval hval'
  linarith

/-- Frobenius norm bound `‖∂_{M_g} L_n(M_g, λ_g)‖_F ≤ √2 ‖e x_n‖_2`. -/
theorem norm_subgradRobustLossM_le (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g : ℝ) :
    ‖subgradRobustLossM e κ M_g x_n y_n lam_g‖ ≤ Real.sqrt 2 * ‖WithLp.toLp 2 (e x_n)‖ := by
  let p := robustLossActivePair e κ M_g x_n y_n lam_g
  have heq : subgradRobustLossM e κ M_g x_n y_n lam_g =
      Matrix.vecMulVec (oneHotLabel p.2 - oneHotLabel p.1).ofLp
        (WithLp.toLp 2 (e x_n)).ofLp := rfl
  rw [heq, norm_vecMulVec]
  exact mul_le_mul_of_nonneg_right
    (norm_oneHotLabel_sub_le (oneHotLabel_mem_oneHotLabelSet p.2)
      (oneHotLabel_mem_oneHotLabelSet p.1))
    (norm_nonneg _)

/-- Uniform Frobenius norm bound `‖∂_{M_g} L_n(M_g, λ_g)‖_F ≤ √2 L` when `‖e x_n‖_2 ≤ L`. -/
theorem norm_subgradRobustLossM_le_of_norm_le (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) (lam_g L : ℝ)
    (hx : ‖WithLp.toLp 2 (e x_n)‖ ≤ L) :
    ‖subgradRobustLossM e κ M_g x_n y_n lam_g‖ ≤ Real.sqrt 2 * L :=
  (norm_subgradRobustLossM_le e κ M_g x_n y_n lam_g).trans
    (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))

/-- Vanishing of `subgradRobustLossM` when the active Crammer–Singer class matches the active
label class. -/
theorem subgradRobustLossM_eq_zero_of_eq (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) (lam_g : ℝ)
    (heq : (robustLossActivePair e κ M_g x_n y_n lam_g).2 =
      (robustLossActivePair e κ M_g x_n y_n lam_g).1) :
    subgradRobustLossM e κ M_g x_n y_n lam_g = 0 := by
  dsimp [subgradRobustLossM]
  rw [heq, sub_self]
  ext i j
  simp

/-- Interval containment `∂_{λ_g} L_n(M_g, λ_g) ∈ [-κ, 0]` for `0 ≤ κ`. -/
theorem subgradRobustLossLam_mem_Icc (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {κ : ℝ} (hκ : 0 ≤ κ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g : ℝ) :
    subgradRobustLossLam e κ M_g x_n y_n lam_g ∈ Set.Icc (-κ) 0 := by
  dsimp [subgradRobustLossLam]
  split_ifs
  · exact ⟨neg_nonpos.mpr hκ, le_rfl⟩
  · exact ⟨le_rfl, neg_nonpos.mpr hκ⟩

/-- Absolute value bound `|∂_{λ_g} L_n(M_g, λ_g)| ≤ κ` for `0 ≤ κ`. -/
theorem abs_subgradRobustLossLam_le (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {κ : ℝ} (hκ : 0 ≤ κ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g : ℝ) :
    |subgradRobustLossLam e κ M_g x_n y_n lam_g| ≤ κ := by
  obtain ⟨hlo, hhi⟩ := subgradRobustLossLam_mem_Icc e hκ M_g x_n y_n lam_g
  exact abs_le.mpr ⟨hlo, by linarith⟩

/-- Explicit matrix subgradient `∂_{M_g} R_g(M_g, λ_g; τ_g)` of the Bertsekas quadratic penalty. -/
@[expose]
noncomputable def subgradBertsekasM (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  max 0 (τ_g + γ * (dualNormPenalty e M_g - lam_g)) • subgradDualNormPenalty e M_g

private lemma half_max_sq_sub_half_max_sq (a b : ℝ) :
    max 0 a * (b - a) ≤ 2⁻¹ * max 0 b ^ 2 - 2⁻¹ * max 0 a ^ 2 := by
  by_cases ha : a ≤ 0
  · rw [max_eq_left ha, zero_mul]
    norm_num
  · push Not at ha
    rw [max_eq_right ha.le]
    nlinarith [sq_nonneg (max 0 b - a), le_max_right (0 : ℝ) b]

/-- Exact joint subgradient inequality for `bertsekasPenalty` when `0 < γ`. -/
theorem subgradBertsekas_ineq (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {γ : ℝ} (hγ : 0 < γ) (τ_g : ℝ)
    (M_g M_g' : Matrix (Fin K) (Fin P) ℝ) (lam_g lam_g' : ℝ) :
    ⟪subgradBertsekasM e γ τ_g M_g lam_g, M_g' - M_g⟫ +
        subgradBertsekasLam e γ τ_g M_g lam_g * (lam_g' - lam_g) ≤
      bertsekasPenalty e γ τ_g M_g' lam_g' - bertsekasPenalty e γ τ_g M_g lam_g := by
  let a : ℝ := τ_g + γ * (dualNormPenalty e M_g - lam_g)
  let b : ℝ := τ_g + γ * (dualNormPenalty e M_g' - lam_g')
  let w : ℝ := max 0 a
  have hw : 0 ≤ w := le_max_left 0 a
  have hphi := subgradDualNormPenalty_ineq e M_g M_g'
  have hlin : ⟪subgradBertsekasM e γ τ_g M_g lam_g, M_g' - M_g⟫ +
      subgradBertsekasLam e γ τ_g M_g lam_g * (lam_g' - lam_g) ≤ γ⁻¹ * (w * (b - a)) := by
    have h1 : ⟪subgradBertsekasM e γ τ_g M_g lam_g, M_g' - M_g⟫ =
        w * ⟪subgradDualNormPenalty e M_g, M_g' - M_g⟫ := by
      dsimp [subgradBertsekasM, w, a]
      rw [Matrix.frobenius_inner_smul_left, conj_trivial]
    have h2 : w * ⟪subgradDualNormPenalty e M_g, M_g' - M_g⟫ ≤
        w * (dualNormPenalty e M_g' - dualNormPenalty e M_g) :=
      mul_le_mul_of_nonneg_left hphi hw
    have h3 : subgradBertsekasLam e γ τ_g M_g lam_g * (lam_g' - lam_g) = -w * (lam_g' - lam_g) := by
      dsimp [subgradBertsekasLam, w, a]
    have h4 : γ⁻¹ * (w * (b - a)) =
        w * (dualNormPenalty e M_g' - dualNormPenalty e M_g) + -w * (lam_g' - lam_g) := by
      dsimp [a, b]
      field_simp [hγ.ne']
      ring
    linarith
  have hquad : γ⁻¹ * (w * (b - a)) ≤
      bertsekasPenalty e γ τ_g M_g' lam_g' - bertsekasPenalty e γ τ_g M_g lam_g := by
    have hmul := mul_le_mul_of_nonneg_left (half_max_sq_sub_half_max_sq a b) (inv_nonneg.mpr hγ.le)
    have hrhs : γ⁻¹ * (2⁻¹ * max 0 b ^ 2 - 2⁻¹ * max 0 a ^ 2) =
        bertsekasPenalty e γ τ_g M_g' lam_g' - bertsekasPenalty e γ τ_g M_g lam_g := by
      rw [bertsekasPenalty_def, bertsekasPenalty_def]
      dsimp [a, b]
      ring
    exact hmul.trans_eq hrhs
  exact hlin.trans hquad

/-- Upper bound on `‖∂_{M_g} R_g(M_g, λ_g; τ_g)‖_F` in terms of `|τ_g|`, `φ(M_g)`, and
`max 0 (-λ_g)`. -/
theorem norm_subgradBertsekasM_le (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {γ : ℝ} (hγ : 0 ≤ γ) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    ‖subgradBertsekasM e γ τ_g M_g lam_g‖ ≤
      (|τ_g| + γ * dualNormPenalty e M_g + γ * max 0 (-lam_g)) * dualNormEquivConst e := by
  dsimp [subgradBertsekasM]
  rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
  have hlam : max 0 (τ_g + γ * (dualNormPenalty e M_g - lam_g)) ≤
      |τ_g| + γ * dualNormPenalty e M_g + γ * max 0 (-lam_g) := by
    have habs := abs_subgradBertsekasLam_le e hγ τ_g M_g lam_g
    dsimp [subgradBertsekasLam] at habs
    rwa [abs_neg, abs_of_nonneg (le_max_left _ _)] at habs
  exact mul_le_mul hlam (norm_subgradDualNormPenalty_le e M_g) (norm_nonneg _)
    (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hγ (dualNormPenalty_nonneg e M_g)))
      (mul_nonneg hγ (le_max_left _ _)))

/-- Norm-based upper bound on `‖∂_{M_g} R_g(M_g, λ_g; τ_g)‖_F` in terms of `‖M_g‖_F`. -/
theorem norm_subgradBertsekasM_le_norm (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {γ : ℝ} (hγ : 0 ≤ γ) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    ‖subgradBertsekasM e γ τ_g M_g lam_g‖ ≤
      (|τ_g| + γ * (dualNormEquivConst e * ‖M_g‖) + γ * max 0 (-lam_g)) *
        dualNormEquivConst e := by
  refine (norm_subgradBertsekasM_le e hγ τ_g M_g lam_g).trans ?_
  have hphi := mul_le_mul_of_nonneg_left (dualNormPenalty_le e M_g) hγ
  exact mul_le_mul_of_nonneg_right (by linarith) (dualNormEquivConst_nonneg e)

/-- Norm-based upper bound on `|∂_{λ_g} R_g(M_g, λ_g; τ_g)|` in terms of `‖M_g‖_F`. -/
theorem abs_subgradBertsekasLam_le_norm (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {γ : ℝ} (hγ : 0 ≤ γ)
    (τ_g : ℝ) (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    |subgradBertsekasLam e γ τ_g M_g lam_g| ≤
      |τ_g| + γ * (dualNormEquivConst e * ‖M_g‖) + γ * max 0 (-lam_g) := by
  refine (abs_subgradBertsekasLam_le e hγ τ_g M_g lam_g).trans ?_
  have hphi := mul_le_mul_of_nonneg_left (dualNormPenalty_le e M_g) hγ
  linarith

/-- Explicit matrix subgradient `∂_{M_g} f(M_g, λ_g)` of `localNonsmoothObj`. -/
@[expose]
noncomputable def subgradNonsmoothM {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  (N_g : ℝ)⁻¹ •
      (∑ n : Fin N_g, subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g) +
    subgradBertsekasM e γ τ_g M_g lam_g

/-- Explicit scalar subgradient `∂_{λ_g} f(M_g, λ_g)` of `localNonsmoothObj`. -/
@[expose]
noncomputable def subgradNonsmoothLam {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : ℝ :=
  (N_g : ℝ)⁻¹ *
      (∑ n : Fin N_g, subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g) +
    subgradBertsekasLam e γ τ_g M_g lam_g

/-- Uniform bound on the empirical robust-loss matrix subgradient average assuming `0 ≤ L`. -/
theorem abs_subgradNonsmoothM_part_le_of_nonneg {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (M_g : Matrix (Fin K) (Fin P) ℝ)
    (lam_g L : ℝ) (hL : 0 ≤ L) (hx : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (samples n).1)‖ ≤ L) :
    ‖(N_g : ℝ)⁻¹ •
        (∑ n : Fin N_g, subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g)‖ ≤
      Real.sqrt 2 * L := by
  have hN0 : 0 ≤ (N_g : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N_g)
  rw [norm_smul, Real.norm_of_nonneg hN0]
  have hsum :
      ‖∑ n : Fin N_g, subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g‖ ≤
        (N_g : ℝ) * (Real.sqrt 2 * L) := by
    calc
      ‖∑ n : Fin N_g, subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g‖
          ≤ ∑ n : Fin N_g, ‖subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _n : Fin N_g, Real.sqrt 2 * L :=
            Finset.sum_le_sum fun n _ ↦
              norm_subgradRobustLossM_le_of_norm_le e κ M_g (samples n).1 (samples n).2 lam_g L
                (hx n)
      _ = (N_g : ℝ) * (Real.sqrt 2 * L) := by simp
  calc
    (N_g : ℝ)⁻¹ * ‖∑ n : Fin N_g, subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g‖
        ≤ (N_g : ℝ)⁻¹ * ((N_g : ℝ) * (Real.sqrt 2 * L)) :=
          mul_le_mul_of_nonneg_left hsum hN0
    _ = ((N_g : ℝ)⁻¹ * (N_g : ℝ)) * (Real.sqrt 2 * L) := by ring
    _ ≤ 1 * (Real.sqrt 2 * L) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) hL)
          by_cases hN : N_g = 0
          · subst hN
            simp
          · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)]
    _ = Real.sqrt 2 * L := one_mul _

/-- Uniform bound `‖(N_g)⁻¹ • ∑ n, ∂_{M_g} L_n‖_F ≤ √2 L` for nonempty local datasets. -/
theorem abs_subgradNonsmoothM_part_le {N_g : ℕ} [NeZero N_g] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (M_g : Matrix (Fin K) (Fin P) ℝ)
    (lam_g L : ℝ) (hx : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (samples n).1)‖ ≤ L) :
    ‖(N_g : ℝ)⁻¹ •
        (∑ n : Fin N_g, subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g)‖ ≤
      Real.sqrt 2 * L :=
  abs_subgradNonsmoothM_part_le_of_nonneg e κ samples M_g lam_g L
    ((norm_nonneg _).trans (hx ⟨0, NeZero.pos N_g⟩)) hx

/-- Uniform interval bound `|r_g + (N_g)⁻¹ ∑ n, ∂_{λ_g} L_n| ≤ max r_g (κ - r_g)` for `0 ≤ κ`. -/
theorem abs_r_add_subgradRobustLossLam_avg_le {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    |r_g + (N_g : ℝ)⁻¹ *
        (∑ n : Fin N_g, subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g)| ≤
      max r_g (κ - r_g) := by
  let avg : ℝ := (N_g : ℝ)⁻¹ *
    (∑ n : Fin N_g, subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g)
  have hN0 : 0 ≤ (N_g : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N_g)
  have havg_nonpos : avg ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hN0 (Finset.sum_nonpos fun n _ ↦
      (subgradRobustLossLam_mem_Icc e hκ M_g (samples n).1 (samples n).2 lam_g).2)
  have havg_ge : -κ ≤ avg := by
    have hsum_ge :
        (N_g : ℝ) * (-κ) ≤
          ∑ n : Fin N_g, subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g := by
      calc
        (N_g : ℝ) * (-κ) = ∑ _n : Fin N_g, (-κ) := by simp
        _ ≤ ∑ n : Fin N_g, subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g :=
              Finset.sum_le_sum fun n _ ↦
                (subgradRobustLossLam_mem_Icc e hκ M_g (samples n).1 (samples n).2 lam_g).1
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hN0
    by_cases hN : N_g = 0
    · subst hN
      have havg0 : avg = 0 := by simp [avg]
      linarith
    · have hid : (N_g : ℝ)⁻¹ * ((N_g : ℝ) * (-κ)) = -κ := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]
      linarith
  exact abs_le.mpr ⟨by linarith [le_max_right r_g (κ - r_g)],
    by linarith [le_max_left r_g (κ - r_g)]⟩

/-- Explicit matrix subgradient `∂_{M_g} h_g(M_g, λ_g; τ_g)` of `localAugmentedObj`. -/
@[expose]
noncomputable def subgradAugmentedObjM {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  subgradNonsmoothM e κ γ samples τ_g M_g lam_g

/-- Explicit scalar subgradient `∂_{λ_g} h_g(M_g, λ_g; τ_g)` of `localAugmentedObj`. -/
@[expose]
noncomputable def subgradAugmentedObjLam {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : ℝ :=
  r_g + subgradNonsmoothLam e κ γ samples τ_g M_g lam_g

/-- Exact joint subgradient inequality for `localAugmentedObj` when `0 < γ`. -/
theorem subgradAugmentedObj_ineq {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g κ : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ)
    (M_g M_g' : Matrix (Fin K) (Fin P) ℝ) (lam_g lam_g' : ℝ) :
    ⟪subgradAugmentedObjM e κ γ samples τ_g M_g lam_g, M_g' - M_g⟫ +
        subgradAugmentedObjLam e r_g κ γ samples τ_g M_g lam_g * (lam_g' - lam_g) ≤
      localAugmentedObj e r_g κ γ samples τ_g M_g' lam_g' -
        localAugmentedObj e r_g κ γ samples τ_g M_g lam_g := by
  have hN0 : 0 ≤ (N_g : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N_g)
  let gM_loss := (N_g : ℝ)⁻¹ •
    ∑ n : Fin N_g, subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g
  let glam_loss := (N_g : ℝ)⁻¹ *
    ∑ n : Fin N_g, subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g
  have hsum_ineq :
      ⟪gM_loss, M_g' - M_g⟫ + glam_loss * (lam_g' - lam_g) ≤
        (N_g : ℝ)⁻¹ *
            ∑ n : Fin N_g, localRobustLoss e κ M_g' (samples n).1 (samples n).2 lam_g' -
          (N_g : ℝ)⁻¹ *
            ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g := by
    have hpt :
        ∑ n : Fin N_g,
            (⟪subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g, M_g' - M_g⟫ +
              subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g * (lam_g' - lam_g)) ≤
          ∑ n : Fin N_g,
            (localRobustLoss e κ M_g' (samples n).1 (samples n).2 lam_g' -
              localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g) :=
      Finset.sum_le_sum fun n _ ↦
        subgradRobustLoss_ineq e κ M_g M_g' (samples n).1 (samples n).2 lam_g lam_g'
    have hmul := mul_le_mul_of_nonneg_left hpt hN0
    have hlhs :
        (N_g : ℝ)⁻¹ *
            ∑ n : Fin N_g,
              (⟪subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g, M_g' - M_g⟫ +
                subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g *
                  (lam_g' - lam_g)) =
          ⟪gM_loss, M_g' - M_g⟫ + glam_loss * (lam_g' - lam_g) := by
      dsimp [gM_loss, glam_loss]
      rw [Matrix.frobenius_inner_smul_left, conj_trivial, Finset.sum_add_distrib, mul_add,
        ← Finset.sum_mul, sum_inner]
      ring
    have hrhs :
        (N_g : ℝ)⁻¹ *
            ∑ n : Fin N_g,
              (localRobustLoss e κ M_g' (samples n).1 (samples n).2 lam_g' -
                localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g) =
          (N_g : ℝ)⁻¹ *
              ∑ n : Fin N_g, localRobustLoss e κ M_g' (samples n).1 (samples n).2 lam_g' -
            (N_g : ℝ)⁻¹ *
              ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g := by
      rw [Finset.sum_sub_distrib, mul_sub]
    linarith
  have hbert := subgradBertsekas_ineq e hγ τ_g M_g M_g' lam_g lam_g'
  rw [localAugmentedObj_def, localAugmentedObj_def, localNonsmoothObj_def, localNonsmoothObj_def]
  have hM_eq : ⟪subgradAugmentedObjM e κ γ samples τ_g M_g lam_g, M_g' - M_g⟫ =
      ⟪gM_loss, M_g' - M_g⟫ + ⟪subgradBertsekasM e γ τ_g M_g lam_g, M_g' - M_g⟫ := by
    dsimp [subgradAugmentedObjM, subgradNonsmoothM, gM_loss]
    exact inner_add_left _ _ _
  have hlam_eq : subgradAugmentedObjLam e r_g κ γ samples τ_g M_g lam_g * (lam_g' - lam_g) =
      (lam_g' * r_g - lam_g * r_g) + glam_loss * (lam_g' - lam_g) +
        subgradBertsekasLam e γ τ_g M_g lam_g * (lam_g' - lam_g) := by
    dsimp [subgradAugmentedObjLam, subgradNonsmoothLam, glam_loss]
    ring
  rw [hM_eq, hlam_eq]
  linarith

/-- Global joint convexity of `localAugmentedObj` in `(M_g, λ_g)` when `0 < γ`. -/
theorem convexOn_localAugmentedObj {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g κ : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (τ_g : ℝ) :
    ConvexOn ℝ Set.univ (fun z : Matrix (Fin K) (Fin P) ℝ × ℝ ↦
      localAugmentedObj e r_g κ γ samples τ_g z.1 z.2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let Mbar : Matrix (Fin K) (Fin P) ℝ := a • z₁.1 + b • z₂.1
  let lambar : ℝ := a * z₁.2 + b * z₂.2
  have hm1 := mul_le_mul_of_nonneg_left
    (subgradAugmentedObj_ineq e r_g κ hγ samples τ_g Mbar z₁.1 lambar z₁.2) ha
  have hm2 := mul_le_mul_of_nonneg_left
    (subgradAugmentedObj_ineq e r_g κ hγ samples τ_g Mbar z₂.1 lambar z₂.2) hb
  let gM := subgradAugmentedObjM e κ γ samples τ_g Mbar lambar
  let glam := subgradAugmentedObjLam e r_g κ γ samples τ_g Mbar lambar
  have hcomb_M : a * ⟪gM, z₁.1 - Mbar⟫ + b * ⟪gM, z₂.1 - Mbar⟫ = 0 := by
    have h1 : a * ⟪gM, z₁.1 - Mbar⟫ = ⟪a • (z₁.1 - Mbar), gM⟫ := by
      rw [Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
    have h2 : b * ⟪gM, z₂.1 - Mbar⟫ = ⟪b • (z₂.1 - Mbar), gM⟫ := by
      rw [Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
    rw [h1, h2, ← inner_add_left]
    have hzero : a • (z₁.1 - Mbar) + b • (z₂.1 - Mbar) = 0 := by
      ext i j
      simp only [Mbar, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply,
        smul_eq_mul]
      calc
        a * (z₁.1 i j - (a * z₁.1 i j + b * z₂.1 i j)) +
            b * (z₂.1 i j - (a * z₁.1 i j + b * z₂.1 i j))
            = (1 - (a + b)) * (a * z₁.1 i j + b * z₂.1 i j) := by ring
        _ = 0 := by rw [hab]; ring
    rw [hzero, inner_zero_left]
  have hcomb_lam : a * (glam * (z₁.2 - lambar)) + b * (glam * (z₂.2 - lambar)) = 0 := by
    dsimp [lambar]
    calc
      a * (glam * (z₁.2 - (a * z₁.2 + b * z₂.2))) +
          b * (glam * (z₂.2 - (a * z₁.2 + b * z₂.2)))
          = glam * (1 - (a + b)) * (a * z₁.2 + b * z₂.2) := by ring
      _ = 0 := by rw [hab]; ring
  have hcomb_val :
      a * localAugmentedObj e r_g κ γ samples τ_g Mbar lambar +
          b * localAugmentedObj e r_g κ γ samples τ_g Mbar lambar =
        localAugmentedObj e r_g κ γ samples τ_g Mbar lambar := by
    rw [← add_mul, hab, one_mul]
  change localAugmentedObj e r_g κ γ samples τ_g Mbar lambar ≤
    a * localAugmentedObj e r_g κ γ samples τ_g z₁.1 z₁.2 +
      b * localAugmentedObj e r_g κ γ samples τ_g z₂.1 z₂.2
  linarith

end NeZeroK

end Subgradients

/-! ### 3. Proximal linearized Lagrangian surrogate and closed-form unique minimizer -/

section ProximalSurrogate

private lemma matrix_complete_square {K P : ℕ}
    (M Mstar A B gM : Matrix (Fin K) (Fin P) ℝ) (ρ η : ℝ)
    (hstat : (ρ + η⁻¹) • Mstar = -gM + ρ • A + η⁻¹ • B) :
    (⟪gM, M - B⟫ + (ρ / 2) * ‖M - A‖ ^ 2 + (2 * η)⁻¹ * ‖M - B‖ ^ 2) -
      (⟪gM, Mstar - B⟫ + (ρ / 2) * ‖Mstar - A‖ ^ 2 + (2 * η)⁻¹ * ‖Mstar - B‖ ^ 2) =
      ((ρ + η⁻¹) / 2) * ‖M - Mstar‖ ^ 2 := by
  have hg_sub : ⟪gM, M - B⟫ - ⟪gM, Mstar - B⟫ = ⟪gM, M - Mstar⟫ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hA : ‖M - A‖ ^ 2 - ‖Mstar - A‖ ^ 2 =
      (‖M‖ ^ 2 - ‖Mstar‖ ^ 2) - 2 * ⟪A, M - Mstar⟫ := by
    rw [norm_sub_sq_real M A, norm_sub_sq_real Mstar A, inner_sub_right,
      real_inner_comm A M, real_inner_comm A Mstar]
    ring
  have hB : ‖M - B‖ ^ 2 - ‖Mstar - B‖ ^ 2 =
      (‖M‖ ^ 2 - ‖Mstar‖ ^ 2) - 2 * ⟪B, M - Mstar⟫ := by
    rw [norm_sub_sq_real M B, norm_sub_sq_real Mstar B, inner_sub_right,
      real_inner_comm B M, real_inner_comm B Mstar]
    ring
  have h2eta : (2 * η)⁻¹ * 2 = η⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
  have hgM_eq : gM = -(ρ + η⁻¹) • Mstar + ρ • A + η⁻¹ • B := by
    rw [neg_smul, hstat]
    abel
  have hlin : ⟪gM, M - Mstar⟫ - ρ * ⟪A, M - Mstar⟫ - η⁻¹ * ⟪B, M - Mstar⟫ =
      -(ρ + η⁻¹) * (⟪M, Mstar⟫ - ‖Mstar‖ ^ 2) := by
    rw [hgM_eq, inner_add_left, inner_add_left, Matrix.frobenius_inner_smul_left,
      Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, conj_trivial,
      conj_trivial, conj_trivial, inner_sub_right, real_inner_comm Mstar M,
      real_inner_self_eq_norm_sq]
    ring
  calc
    (⟪gM, M - B⟫ + (ρ / 2) * ‖M - A‖ ^ 2 + (2 * η)⁻¹ * ‖M - B‖ ^ 2) -
        (⟪gM, Mstar - B⟫ + (ρ / 2) * ‖Mstar - A‖ ^ 2 + (2 * η)⁻¹ * ‖Mstar - B‖ ^ 2)
        = ⟪gM, M - Mstar⟫ + (ρ / 2) * (‖M - A‖ ^ 2 - ‖Mstar - A‖ ^ 2) +
            (2 * η)⁻¹ * (‖M - B‖ ^ 2 - ‖Mstar - B‖ ^ 2) := by linarith
    _ = ((ρ + η⁻¹) / 2) * (‖M‖ ^ 2 - ‖Mstar‖ ^ 2) +
          (⟪gM, M - Mstar⟫ - ρ * ⟪A, M - Mstar⟫ - (2 * η)⁻¹ * 2 * ⟪B, M - Mstar⟫) := by
          rw [hA, hB]
          ring
    _ = ((ρ + η⁻¹) / 2) * (‖M‖ ^ 2 - ‖Mstar‖ ^ 2) -
          (ρ + η⁻¹) * (⟪M, Mstar⟫ - ‖Mstar‖ ^ 2) := by
          rw [h2eta, hlin]
          ring
    _ = ((ρ + η⁻¹) / 2) * (‖M‖ ^ 2 - 2 * ⟪M, Mstar⟫ + ‖Mstar‖ ^ 2) := by ring
    _ = ((ρ + η⁻¹) / 2) * ‖M - Mstar‖ ^ 2 := by rw [← norm_sub_sq_real M Mstar]

variable {K P N_g : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Proximal linearized client surrogate `L̂_{ρ,g}^t(M_g, λ_g)` around the previous perturbed
iterate `(M̃_g^{t-1}, λ̃_g^{t-1})`. -/
@[expose]
noncomputable def proxLinearizedLagrangian (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ρ η_g ν_g : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : ℝ :=
  localNonsmoothObj e κ γ samples tau_prev M_tilde_prev lam_tilde_prev +
    lam_g * r_g +
    ⟪subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev, M_g - M_tilde_prev⟫ +
    subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev *
      (lam_g - lam_tilde_prev) +
    (ρ / 2) * ‖M_g - M_prev + mu_prev‖ ^ 2 +
    (2 * η_g)⁻¹ * ‖M_g - M_tilde_prev‖ ^ 2 +
    (2 * ν_g)⁻¹ * (lam_g - lam_tilde_prev) ^ 2

/-- Definitional unfolding of `proxLinearizedLagrangian`. -/
theorem proxLinearizedLagrangian_def (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ρ η_g ν_g : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g =
      localNonsmoothObj e κ γ samples tau_prev M_tilde_prev lam_tilde_prev +
        lam_g * r_g +
        ⟪subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev,
          M_g - M_tilde_prev⟫ +
        subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev *
          (lam_g - lam_tilde_prev) +
        (ρ / 2) * ‖M_g - M_prev + mu_prev‖ ^ 2 +
        (2 * η_g)⁻¹ * ‖M_g - M_tilde_prev‖ ^ 2 +
        (2 * ν_g)⁻¹ * (lam_g - lam_tilde_prev) ^ 2 :=
  rfl

/-- Closed-form client primal model update
`M_g^t := (ρ + η_g⁻¹)⁻¹ • (-g_M + ρ • (M^{t-1} - μ_g^{t-1}) + η_g⁻¹ • M̃_g^{t-1})`. -/
@[expose]
noncomputable def dpClientUpdateM (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  (ρ + η_g⁻¹)⁻¹ •
    (-subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev +
      ρ • (M_prev - mu_prev) + η_g⁻¹ • M_tilde_prev)

/-- Definitional unfolding of `dpClientUpdateM`. -/
theorem dpClientUpdateM_def (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    dpClientUpdateM e κ γ ρ η_g samples M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev =
      (ρ + η_g⁻¹)⁻¹ •
        (-subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev +
          ρ • (M_prev - mu_prev) + η_g⁻¹ • M_tilde_prev) :=
  rfl

/-- Closed-form client DRO dual update `λ_g^t := λ̃_g^{t-1} - ν_g * (r_g + g_λ)`. -/
@[expose]
noncomputable def dpClientUpdateLam (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev tau_prev : ℝ) : ℝ :=
  lam_tilde_prev -
    ν_g * (r_g + subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev)

/-- Definitional unfolding of `dpClientUpdateLam`. -/
theorem dpClientUpdateLam_def (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev tau_prev : ℝ) :
    dpClientUpdateLam e r_g κ γ ν_g samples M_tilde_prev lam_tilde_prev tau_prev =
      lam_tilde_prev -
        ν_g * (r_g + subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev) :=
  rfl

/-- Completing-the-square identity expressing `proxLinearizedLagrangian` at any `(M_g, λ_g)`
as its value at `(dpClientUpdateM, dpClientUpdateLam)` plus strictly positive quadratic terms. -/
theorem proxLinearizedLagrangian_eq_min_add (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ : ℝ) {ρ η_g ν_g : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 < ν_g)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g =
      proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev
        (dpClientUpdateM e κ γ ρ η_g samples M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev)
        (dpClientUpdateLam e r_g κ γ ν_g samples M_tilde_prev lam_tilde_prev tau_prev) +
      ((ρ + η_g⁻¹) / 2) *
        ‖M_g - dpClientUpdateM e κ γ ρ η_g samples
          M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev‖ ^ 2 +
      (2 * ν_g)⁻¹ *
        (lam_g - dpClientUpdateLam e r_g κ γ ν_g samples
          M_tilde_prev lam_tilde_prev tau_prev) ^ 2 := by
  let Mstar := dpClientUpdateM e κ γ ρ η_g samples
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev
  let lamstar := dpClientUpdateLam e r_g κ γ ν_g samples
    M_tilde_prev lam_tilde_prev tau_prev
  let gM := subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev
  let glam := subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev
  have hcM : ρ + η_g⁻¹ ≠ 0 := by positivity
  have hstat : (ρ + η_g⁻¹) • Mstar = -gM + ρ • (M_prev - mu_prev) + η_g⁻¹ • M_tilde_prev := by
    dsimp [Mstar, dpClientUpdateM, gM]
    exact smul_inv_smul₀ hcM _
  have hM := matrix_complete_square M_g Mstar (M_prev - mu_prev) M_tilde_prev gM ρ η_g hstat
  have hM' :
      (⟪gM, M_g - M_tilde_prev⟫ + (ρ / 2) * ‖M_g - M_prev + mu_prev‖ ^ 2 +
          (2 * η_g)⁻¹ * ‖M_g - M_tilde_prev‖ ^ 2) -
        (⟪gM, Mstar - M_tilde_prev⟫ + (ρ / 2) * ‖Mstar - M_prev + mu_prev‖ ^ 2 +
          (2 * η_g)⁻¹ * ‖Mstar - M_tilde_prev‖ ^ 2) =
        ((ρ + η_g⁻¹) / 2) * ‖M_g - Mstar‖ ^ 2 := by
    simpa only [sub_add] using hM
  have hlam :
      (lam_g * r_g + glam * (lam_g - lam_tilde_prev) +
          (2 * ν_g)⁻¹ * (lam_g - lam_tilde_prev) ^ 2) -
        (lamstar * r_g + glam * (lamstar - lam_tilde_prev) +
          (2 * ν_g)⁻¹ * (lamstar - lam_tilde_prev) ^ 2) =
        (2 * ν_g)⁻¹ * (lam_g - lamstar) ^ 2 := by
    dsimp [lamstar, dpClientUpdateLam, glam]
    field_simp [hν.ne']
    ring
  rw [proxLinearizedLagrangian_def, proxLinearizedLagrangian_def]
  dsimp only [Mstar, lamstar, gM, glam] at hM' hlam ⊢
  linarith

/-- Characterization of the unique global minimizer of `proxLinearizedLagrangian`:
for `0 < ρ`, `0 < η_g`, and `0 < ν_g`, `(M_g, λ_g)` minimizes `proxLinearizedLagrangian` if and
only if `M_g = dpClientUpdateM ...` and `λ_g = dpClientUpdateLam ...`. -/
theorem isMin_proxLinearizedLagrangian_iff (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ : ℝ) {ρ η_g ν_g : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 < ν_g)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    IsMinOn
        (fun z : Matrix (Fin K) (Fin P) ℝ × ℝ ↦
          proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
            M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev z.1 z.2)
        Set.univ (M_g, lam_g) ↔
      M_g = dpClientUpdateM e κ γ ρ η_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev ∧
      lam_g = dpClientUpdateLam e r_g κ γ ν_g samples
        M_tilde_prev lam_tilde_prev tau_prev := by
  let Mstar := dpClientUpdateM e κ γ ρ η_g samples
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev
  let lamstar := dpClientUpdateLam e r_g κ γ ν_g samples
    M_tilde_prev lam_tilde_prev tau_prev
  have hc1 : 0 < (ρ + η_g⁻¹) / 2 := by positivity
  have hc2 : 0 < (2 * ν_g)⁻¹ := by positivity
  refine ⟨fun hmin ↦ ?_, fun ⟨hM, hlam⟩ z _ ↦ ?_⟩
  · have hle := hmin (Set.mem_univ (Mstar, lamstar))
    have heq := proxLinearizedLagrangian_eq_min_add e r_g κ γ hρ hη hν samples
      M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g
    change proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g ≤
      proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev Mstar lamstar at hle
    have hnonneg1 : 0 ≤ ((ρ + η_g⁻¹) / 2) * ‖M_g - Mstar‖ ^ 2 :=
      mul_nonneg hc1.le (sq_nonneg _)
    have hnonneg2 : 0 ≤ (2 * ν_g)⁻¹ * (lam_g - lamstar) ^ 2 :=
      mul_nonneg hc2.le (sq_nonneg _)
    have hzero1 : ((ρ + η_g⁻¹) / 2) * ‖M_g - Mstar‖ ^ 2 = 0 := by linarith
    have hzero2 : (2 * ν_g)⁻¹ * (lam_g - lamstar) ^ 2 = 0 := by linarith
    have hsq1 : ‖M_g - Mstar‖ ^ 2 = 0 := (mul_eq_zero.mp hzero1).resolve_left hc1.ne'
    have hsq2 : (lam_g - lamstar) ^ 2 = 0 := (mul_eq_zero.mp hzero2).resolve_left hc2.ne'
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2)⟩
  · have heq := proxLinearizedLagrangian_eq_min_add e r_g κ γ hρ hη hν samples
      M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev z.1 z.2
    have hnonneg1 : 0 ≤ ((ρ + η_g⁻¹) / 2) * ‖z.1 - Mstar‖ ^ 2 :=
      mul_nonneg hc1.le (sq_nonneg _)
    have hnonneg2 : 0 ≤ (2 * ν_g)⁻¹ * (z.2 - lamstar) ^ 2 :=
      mul_nonneg hc2.le (sq_nonneg _)
    change proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g ≤
      proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev z.1 z.2
    rw [hM, hlam]
    linarith

/-- Existence and uniqueness of the global minimizer of `proxLinearizedLagrangian` for
`0 < ρ`, `0 < η_g`, and `0 < ν_g`. -/
theorem existsUnique_isMin_proxLinearizedLagrangian (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ : ℝ) {ρ η_g ν_g : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 < ν_g)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    ∃! z : Matrix (Fin K) (Fin P) ℝ × ℝ,
      IsMinOn
        (fun w : Matrix (Fin K) (Fin P) ℝ × ℝ ↦
          proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
            M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev w.1 w.2)
        Set.univ z := by
  let Mstar := dpClientUpdateM e κ γ ρ η_g samples
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev
  let lamstar := dpClientUpdateLam e r_g κ γ ν_g samples
    M_tilde_prev lam_tilde_prev tau_prev
  refine ⟨(Mstar, lamstar), ?_, ?_⟩
  · exact (isMin_proxLinearizedLagrangian_iff e r_g κ γ hρ hη hν samples
      M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev Mstar lamstar).mpr ⟨rfl, rfl⟩
  · rintro ⟨M_g, lam_g⟩ hz
    obtain ⟨hM, hlam⟩ := (isMin_proxLinearizedLagrangian_iff e r_g κ γ hρ hη hν samples
      M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g).mp hz
    exact Prod.ext hM hlam

end ProximalSurrogate

/-! ### 4. Coercivity of the proximal linearized surrogate -/

section Coercivity

private lemma norm_sq_le_two_mul_norm_sub_sq {V : Type*} [SeminormedAddGroup V] (x y : V) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - y) y
  have hsq : ‖x‖ ^ 2 ≤ (‖x - y‖ + ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (x - y), norm_nonneg y]) htri
  nlinarith [sq_nonneg (‖x - y‖ - ‖y‖)]

/-- Sublevel coercivity of `proxLinearizedLagrangian`: for `0 < ρ`, `0 < η_g`, and `0 < ν_g`,
every sublevel threshold `B : ℝ` is exceeded whenever `R ≤ ‖M_g‖_F^2 + λ_g^2` for a suitable
radius `R : ℝ`. -/
theorem proxLinearizedLagrangian_coercive {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ : ℝ) {ρ η_g ν_g : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 < ν_g)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) (B : ℝ) :
    ∃ R : ℝ, ∀ (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ),
      R ≤ ‖M_g‖ ^ 2 + lam_g ^ 2 →
        B ≤ proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
          M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g := by
  let Mstar := dpClientUpdateM e κ γ ρ η_g samples
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev
  let lamstar := dpClientUpdateLam e r_g κ γ ν_g samples
    M_tilde_prev lam_tilde_prev tau_prev
  let Lmin := proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev Mstar lamstar
  let c1 : ℝ := (ρ + η_g⁻¹) / 2
  let c2 : ℝ := (2 * ν_g)⁻¹
  let c : ℝ := min (c1 / 2) (c2 / 2)
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let C0 : ℝ := Lmin - c1 * ‖Mstar‖ ^ 2 - c2 * lamstar ^ 2
  refine ⟨(B - C0) / c, fun M_g lam_g hR ↦ ?_⟩
  have heq := proxLinearizedLagrangian_eq_min_add e r_g κ γ hρ hη hν samples
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g
  have hM_tri : (1 / 2 : ℝ) * ‖M_g‖ ^ 2 - ‖Mstar‖ ^ 2 ≤ ‖M_g - Mstar‖ ^ 2 := by
    linarith [norm_sq_le_two_mul_norm_sub_sq M_g Mstar]
  have hlam_tri : (1 / 2 : ℝ) * lam_g ^ 2 - lamstar ^ 2 ≤ (lam_g - lamstar) ^ 2 := by
    have h := norm_sq_le_two_mul_norm_sub_sq lam_g lamstar
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have hm1 := mul_le_mul_of_nonneg_left hM_tri hc1.le
  have hm2 := mul_le_mul_of_nonneg_left hlam_tri hc2.le
  have hdist1 : c1 * ((1 / 2 : ℝ) * ‖M_g‖ ^ 2 - ‖Mstar‖ ^ 2) =
      (c1 / 2) * ‖M_g‖ ^ 2 - c1 * ‖Mstar‖ ^ 2 := by ring
  have hdist2 : c2 * ((1 / 2 : ℝ) * lam_g ^ 2 - lamstar ^ 2) =
      (c2 / 2) * lam_g ^ 2 - c2 * lamstar ^ 2 := by ring
  rw [hdist1] at hm1
  rw [hdist2] at hm2
  have hcM : c * ‖M_g‖ ^ 2 ≤ (c1 / 2) * ‖M_g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hclam : c * lam_g ^ 2 ≤ (c2 / 2) * lam_g ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h1 : c * ‖M_g‖ ^ 2 - c1 * ‖Mstar‖ ^ 2 ≤ c1 * ‖M_g - Mstar‖ ^ 2 := by linarith
  have h2 : c * lam_g ^ 2 - c2 * lamstar ^ 2 ≤ c2 * (lam_g - lamstar) ^ 2 := by linarith
  have hdist_c : c * (‖M_g‖ ^ 2 + lam_g ^ 2) = c * ‖M_g‖ ^ 2 + c * lam_g ^ 2 := by ring
  have hlower : c * (‖M_g‖ ^ 2 + lam_g ^ 2) + C0 ≤
      proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev M_g lam_g := by
    rw [heq, hdist_c]
    dsimp only [Mstar, lamstar, Lmin, c1, c2, C0] at h1 h2 ⊢
    linarith
  have hB : B ≤ c * (‖M_g‖ ^ 2 + lam_g ^ 2) + C0 := by
    have hmul := (div_le_iff₀' hc).mp hR
    linarith
  exact hB.trans hlower

/-- Cocompact coercivity of `proxLinearizedLagrangian`: for `0 < ρ`, `0 < η_g`, and `0 < ν_g`,
`proxLinearizedLagrangian` tends to `+∞` along `Filter.cocompact`. -/
theorem tendsto_proxLinearizedLagrangian_atTop {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ : ℝ) {ρ η_g ν_g : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 < ν_g)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    Filter.Tendsto
      (fun z : Matrix (Fin K) (Fin P) ℝ × ℝ ↦
        proxLinearizedLagrangian e r_g κ γ ρ η_g ν_g samples
          M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev z.1 z.2)
      (Filter.cocompact (Matrix (Fin K) (Fin P) ℝ × ℝ)) Filter.atTop := by
  have : ProperSpace (Matrix (Fin K) (Fin P) ℝ × ℝ) := FiniteDimensional.proper ℝ _
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨R, hR⟩ := proxLinearizedLagrangian_coercive e r_g κ γ hρ hη hν samples
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev B
  let R0 : ℝ := max R 0
  let C : Set (Matrix (Fin K) (Fin P) ℝ × ℝ) :=
    Metric.closedBall (0 : Matrix (Fin K) (Fin P) ℝ × ℝ) (Real.sqrt R0)
  have hC : IsCompact C := isCompact_closedBall 0 (Real.sqrt R0)
  refine Filter.mem_cocompact.mpr ⟨C, hC, fun z hz ↦ ?_⟩
  have hlt : Real.sqrt R0 < ‖z‖ := by
    by_contra hle
    push Not at hle
    exact hz (mem_closedBall_zero_iff.mpr hle)
  have hR0_lt : R0 < ‖z‖ ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg R0) hlt
    rwa [Real.mul_self_sqrt (le_max_right R 0), ← sq] at hsq
  have hz_sq : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + z.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    rcases le_total ‖z.1‖ |z.2| with h | h
    · rw [max_eq_right h, sq_abs]
      linarith [sq_nonneg ‖z.1‖]
    · rw [max_eq_left h]
      linarith [sq_nonneg z.2]
  exact hR z.1 z.2 (by linarith [le_max_left R 0])

end Coercivity

/-! ### 5. DP-Fed DRO algorithm and finite-horizon trajectory boundedness -/

section DPFedDRO

/-- State of the DP-Fed DRO algorithm at round `t`, storing the global consensus model `M`,
perturbed client models `MTilde`, perturbed client DRO dual variables `lamTilde`, scaled ADMM
consensus dual variables `mu`, and Bertsekas penalty multipliers `tau`. -/
@[ext]
structure DPFedDROState (G K P : ℕ) where
  /-- Global consensus model `M^(t) ∈ ℝ^{K × P}`. -/
  M : Matrix (Fin K) (Fin P) ℝ
  /-- Perturbed local client models `M̃_g^(t) ∈ ℝ^{K × P}`. -/
  MTilde : Fin G → Matrix (Fin K) (Fin P) ℝ
  /-- Perturbed local DRO dual variables `λ̃_g^(t) ∈ ℝ`. -/
  lamTilde : Fin G → ℝ
  /-- Scaled ADMM consensus dual variables `μ_g^(t) ∈ ℝ^{K × P}`. -/
  mu : Fin G → Matrix (Fin K) (Fin P) ℝ
  /-- Bertsekas quadratic penalty multipliers `τ_g^(t) ≥ 0`. -/
  tau : Fin G → ℝ

section TraceAPI

variable {G K P : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
  (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))

/-- One round of the DP-Fed DRO algorithm given the previous state `state` and realized client
perturbations `(ξ, ζ)`. -/
@[expose]
noncomputable def dpFedDROStep (state : DPFedDROState G K P)
    (ξ : Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Fin G → ℝ) :
    DPFedDROState G K P :=
  let M_tilde_next : Fin G → Matrix (Fin K) (Fin P) ℝ := fun g ↦
    dpClientUpdateM e κ γ ρ (η g) (samples g)
      state.M (state.MTilde g) (state.lamTilde g) (state.mu g) (state.tau g) + ξ g
  let lam_tilde_next : Fin G → ℝ := fun g ↦
    dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
      (state.MTilde g) (state.lamTilde g) (state.tau g) + ζ g
  let M_next : Matrix (Fin K) (Fin P) ℝ :=
    ∑ g : Fin G, α g • (M_tilde_next g + state.mu g)
  let mu_next : Fin G → Matrix (Fin K) (Fin P) ℝ := fun g ↦
    state.mu g + M_tilde_next g - M_next
  let tau_next : Fin G → ℝ := fun g ↦
    max 0 (state.tau g + γ * (dualNormPenalty e (M_tilde_next g) - lam_tilde_next g))
  { M := M_next
    MTilde := M_tilde_next
    lamTilde := lam_tilde_next
    mu := mu_next
    tau := tau_next }

@[simp]
theorem dpFedDROStep_M_tilde (state : DPFedDROState G K P)
    (ξ : Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Fin G → ℝ) (g : Fin G) :
    (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).MTilde g =
      dpClientUpdateM e κ γ ρ (η g) (samples g)
        state.M (state.MTilde g) (state.lamTilde g) (state.mu g) (state.tau g) + ξ g :=
  rfl

@[simp]
theorem dpFedDROStep_lam_tilde (state : DPFedDROState G K P)
    (ξ : Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Fin G → ℝ) (g : Fin G) :
    (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).lamTilde g =
      dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
        (state.MTilde g) (state.lamTilde g) (state.tau g) + ζ g :=
  rfl

@[simp]
theorem dpFedDROStep_M (state : DPFedDROState G K P)
    (ξ : Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Fin G → ℝ) :
    (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).M =
      ∑ g : Fin G, α g •
        ((dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).MTilde g + state.mu g) :=
  rfl

@[simp]
theorem dpFedDROStep_mu (state : DPFedDROState G K P)
    (ξ : Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Fin G → ℝ) (g : Fin G) :
    (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).mu g =
      state.mu g + (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).MTilde g -
        (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).M :=
  rfl

@[simp]
theorem dpFedDROStep_tau (state : DPFedDROState G K P)
    (ξ : Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Fin G → ℝ) (g : Fin G) :
    (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).tau g =
      max 0 (state.tau g + γ *
        (dualNormPenalty e ((dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).MTilde g) -
          (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).lamTilde g)) :=
  rfl

/-- Trajectory generated by the DP-Fed DRO algorithm starting from zero initialization
`(M^0, M̃_g^0, λ̃_g^0, μ_g^0, τ_g^0) = (0, 0, 0, 0, 0)`. -/
@[expose]
noncomputable def dpFedDROTrace (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) :
    ℕ → DPFedDROState G K P
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | t + 1 =>
    dpFedDROStep e r κ γ ρ η ν α N samples
      (dpFedDROTrace ξ ζ t) (ξ t) (ζ t)

@[simp]
theorem dpFedDROTrace_zero (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) :
    dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ 0 = ⟨0, 0, 0, 0, 0⟩ :=
  rfl

@[simp]
theorem dpFedDROTrace_succ (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ)
    (t : ℕ) :
    dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ (t + 1) =
      dpFedDROStep e r κ γ ρ η ν α N samples
        (dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t) (ξ t) (ζ t) :=
  rfl

/-- Weighted consensus dual sum vanishes after any `dpFedDROStep` whenever `∑ g, α g = 1`. -/
theorem dpFedDROStep_dual_sum_eq_zero (state : DPFedDROState G K P)
    (ξ : Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Fin G → ℝ)
    (hα : ∑ g : Fin G, α g = 1) :
    ∑ g : Fin G, α g • (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ).mu g = 0 := by
  let s1 := dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ
  change ∑ g : Fin G, α g • (state.mu g + s1.MTilde g - s1.M) = 0
  have hsplit :
      ∑ g : Fin G, α g • (state.mu g + s1.MTilde g - s1.M) =
        (∑ g : Fin G, α g • (s1.MTilde g + state.mu g)) - ∑ g : Fin G, α g • s1.M := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [add_comm (state.mu g), smul_sub]
  have hM : ∑ g : Fin G, α g • (s1.MTilde g + state.mu g) = s1.M := rfl
  rw [hsplit, hM, ← Finset.sum_smul, hα, one_smul, sub_self]

/-- Weighted consensus dual sum vanishes at every positive round `t + 1` along `dpFedDROTrace`
whenever `∑ g, α g = 1`. -/
theorem dpFedDROTrace_dual_sum_eq_zero
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ)
    (hα : ∑ g : Fin G, α g = 1) (t : ℕ) :
    ∑ g : Fin G, α g • (dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ (t + 1)).mu g = 0 :=
  dpFedDROStep_dual_sum_eq_zero e r κ γ ρ η ν α N samples
    (dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t) (ξ t) (ζ t) hα

/-- Weighted consensus dual sum vanishes at every round `t : ℕ` (including `t = 0`) along
`dpFedDROTrace` whenever `∑ g, α g = 1`. -/
theorem dpFedDROTrace_dual_sum_eq_zero_all
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ)
    (hα : ∑ g : Fin G, α g = 1) :
    ∀ t : ℕ, ∑ g : Fin G, α g • (dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t).mu g = 0
  | 0 => by simp
  | t + 1 => dpFedDROTrace_dual_sum_eq_zero e r κ γ ρ η ν α N samples ξ ζ hα t

/-- Nonnegativity `0 ≤ τ_g^(t)` of the Bertsekas penalty multiplier along the entire trajectory
`dpFedDROTrace`. -/
theorem tau_g_nonneg (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) :
    ∀ (t : ℕ) (g : Fin G), 0 ≤ (dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t).tau g
  | 0, _ => by simp
  | t + 1, g => by
    rw [dpFedDROTrace_succ, dpFedDROStep_tau]
    exact le_max_left 0 _

/-- Finite-horizon boundedness of the generated trajectory: for any horizon `T : ℕ` and any
realized perturbation sequence `(ξ, ζ)`, there exists `E_T > 0` uniformly bounding all iterates
`M̃_g^t`, `λ̃_g^t`, `M^t`, `μ_g^t`, `τ_g^t` across all `g : Fin G` and `t ≤ T`. -/
theorem dpFedDRO_trajectory_bounded
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) (T : ℕ) :
    ∃ E_T > 0, ∀ (g : Fin G) (t : ℕ), t ≤ T →
      ‖(dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t).MTilde g‖ ≤ E_T ∧
      |(dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t).lamTilde g| ≤ E_T ∧
      ‖(dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t).M‖ ≤ E_T ∧
      ‖(dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t).mu g‖ ≤ E_T ∧
      |(dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t).tau g| ≤ E_T := by
  let s := dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ
  let term : ℕ → Fin G → ℝ := fun t g ↦
    ‖(s t).MTilde g‖ + |(s t).lamTilde g| + ‖(s t).M‖ + ‖(s t).mu g‖ + |(s t).tau g|
  have hterm_nonneg : ∀ t g, 0 ≤ term t g := fun t g ↦
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)) (abs_nonneg _)
  let E_T : ℝ := 1 + ∑ t ∈ Finset.range (T + 1), ∑ g : Fin G, term t g
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.range (T + 1), ∑ g : Fin G, term t g :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun g _ ↦ hterm_nonneg t g
  refine ⟨E_T, by linarith, fun g t ht ↦ ?_⟩
  have hle_client : term t g ≤ ∑ g' : Fin G, term t g' :=
    Finset.single_le_sum (fun g' _ ↦ hterm_nonneg t g') (Finset.mem_univ g)
  have hle_total :
      ∑ g' : Fin G, term t g' ≤ ∑ t' ∈ Finset.range (T + 1), ∑ g' : Fin G, term t' g' :=
    Finset.single_le_sum (fun t' _ ↦ Finset.sum_nonneg fun g' _ ↦ hterm_nonneg t' g')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hle_ET : term t g ≤ E_T := by
    dsimp [E_T]
    linarith
  have hM_tilde_0 : 0 ≤ ‖(s t).MTilde g‖ := norm_nonneg _
  have hlam_0 : 0 ≤ |(s t).lamTilde g| := abs_nonneg _
  have hM_0 : 0 ≤ ‖(s t).M‖ := norm_nonneg _
  have hmu_0 : 0 ≤ ‖(s t).mu g‖ := norm_nonneg _
  have htau_0 : 0 ≤ |(s t).tau g| := abs_nonneg _
  dsimp [term] at hle_ET
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- At each round `t`, when `0 < ρ`, `0 < η_g`, and `0 < ν_g`, the unperturbed client primal-dual
update `(M_g^{t+1}, λ_g^{t+1})` is the unique global minimizer of `proxLinearizedLagrangian`. -/
theorem dpFedDROTrace_client_isMin (hρ : 0 < ρ)
    (hη : ∀ g : Fin G, 0 < η g) (hν : ∀ g : Fin G, 0 < ν g)
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) (t : ℕ) (g : Fin G) :
    let st := dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t
    IsMinOn
      (fun z : Matrix (Fin K) (Fin P) ℝ × ℝ ↦
        proxLinearizedLagrangian e (r g) κ γ ρ (η g) (ν g) (samples g)
          st.M (st.MTilde g) (st.lamTilde g) (st.mu g) (st.tau g) z.1 z.2)
      Set.univ
      (dpClientUpdateM e κ γ ρ (η g) (samples g)
        st.M (st.MTilde g) (st.lamTilde g) (st.mu g) (st.tau g),
       dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
        (st.MTilde g) (st.lamTilde g) (st.tau g)) := by
  intro st
  exact (isMin_proxLinearizedLagrangian_iff e (r g) κ γ hρ (hη g) (hν g) (samples g)
    st.M (st.MTilde g) (st.lamTilde g) (st.mu g) (st.tau g) _ _).mpr ⟨rfl, rfl⟩

end TraceAPI

end DPFedDRO

end Papers.arxiv_2610_13631
