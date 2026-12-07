module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23841.MaximumLikelihoodRelativeSmooth

import Mathlib.Topology.Order.IntermediateValue

/-!
# Primal Gradient Scheme for Bézier Maximum Likelihood Estimation

Formalization of the Bregman proximal-gradient subproblem over the probability simplex, the
unique Lagrange multiplier characterization $\phi(\lambda^*) = 1$ on $(s, \infty)$, Algorithm 2
(the primal gradient scheme for Bézier maximum likelihood estimation), exact first-order optimality
and monotone descent, and the $\mathcal{O}(1/N)$ Lu–Freund–Nesterov sublinear convergence rate
from Section 4.1 of Leiva, Medaglia, and Zuluaga
(`arXiv:2606.23841v1`) under standard Lean axioms.

## Main declarations

- `mleBregmanSubproblemObj`, `mleReducedSubproblemObj`,
  `mleBregmanSubproblemObj_eq_reduced_add_const`: Bregman mirror-descent subproblem objective and
  its reduced affine-plus-barrier form on $\mathrm{int}(\Delta^{n-1})$.
- `mleSubproblemLinearCoeff`, `mleDualThreshold`, `mleDualPhi`, `mleDualPhi_pos`,
  `mleDualPhi_strictAntiOn`, `mleDualPhi_continuousOn`, `existsUnique_mleLagrangeMultiplier`,
  `mleLagrangeMultiplier`: dual secular equation $\phi(\lambda) = 1$ on $(s, \infty)$ and unique
  root $\lambda^*$.
- `mlePrimalGradStep`, `mlePrimalGradIter`, `mlePrimalGradStep_mem_posSimplex`,
  `mlePrimalGradIter_mem_posSimplex`, `mlePrimalGradStep_first_order_eq`,
  `isMinOn_mleBregmanSubproblemObj`: Algorithm 2 update, strict simplex invariance, and exact
  first-order KKT optimality.
- `bezierSimplexNllObj_mlePrimalGradStep_sub_le`, `bezierSimplexNllObj_mlePrimalGradStep_le`,
  `bezierSimplexNllObj_mlePrimalGradIter_sub_le`, `mlePrimalGrad_fin2_witness`: three-point
  Bregman descent, monotone objective decrease, $\mathcal{O}(1/N)$ sublinear convergence rate,
  and a non-degenerate intended-domain witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Section 4.1):
- Lines 435–446: `mleBregmanSubproblemObj`, `mleReducedSubproblemObj`,
  `mleBregmanSubproblemObj_eq_reduced_add_const`.
- Line 447: `mleSubproblemLinearCoeff`, `mleDualThreshold`, `mleDualPhi`,
  `mleDualPhi_strictAntiOn`, `mleDualPhi_continuousOn`, `existsUnique_mleLagrangeMultiplier`,
  `mleLagrangeMultiplier`.
- Algorithm 2 (`main.tex:449-468`): `mlePrimalGradStep`,
  `mlePrimalGradIter`, `mlePrimalGradStep_mem_posSimplex`, `isMinOn_mleBregmanSubproblemObj`,
  `bezierSimplexNllObj_mlePrimalGradStep_le`, `bezierSimplexNllObj_mlePrimalGradIter_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Set InnerProductSpace
open scoped InnerProductSpace

/-! ### Bregman subproblem and dual secular equation $\phi(\lambda) = 1$ -/

section PrimalGradientDual

/-- Full Bregman proximal-gradient subproblem objective
$l(\mathbf{w}^k) + \langle \nabla l(\mathbf{w}^k), \mathbf{w} - \mathbf{w}^k \rangle +
m D_h(\mathbf{w}, \mathbf{w}^k)$ from Section 4.1. -/
@[expose]
noncomputable def mleBregmanSubproblemObj (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bezierSimplexNllObj n t wCurr + ⟪bezierSimplexNllGrad n t wCurr, w - wCurr⟫_ℝ +
    (m : ℝ) * bregmanDivergence burgBarrier w wCurr

/-- Definitional unfolding of `mleBregmanSubproblemObj`. -/
lemma mleBregmanSubproblemObj_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr w : EuclideanSpace ℝ (Fin n)) :
    mleBregmanSubproblemObj n t wCurr w =
      bezierSimplexNllObj n t wCurr + ⟪bezierSimplexNllGrad n t wCurr, w - wCurr⟫_ℝ +
        (m : ℝ) * bregmanDivergence burgBarrier w wCurr := rfl

/-- Reduced subproblem objective
$\langle \nabla l(\mathbf{w}^k), \mathbf{w} \rangle +
m(h(\mathbf{w}) - \langle \nabla h(\mathbf{w}^k), \mathbf{w} \rangle)$ obtained after dropping
terms independent of $\mathbf{w}$. -/
@[expose]
noncomputable def mleReducedSubproblemObj (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪bezierSimplexNllGrad n t wCurr, w⟫_ℝ +
    (m : ℝ) * (burgBarrier w - ⟪burgBarrierGrad wCurr, w⟫_ℝ)

/-- Definitional unfolding of `mleReducedSubproblemObj`. -/
lemma mleReducedSubproblemObj_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr w : EuclideanSpace ℝ (Fin n)) :
    mleReducedSubproblemObj n t wCurr w =
      ⟪bezierSimplexNllGrad n t wCurr, w⟫_ℝ +
        (m : ℝ) * (burgBarrier w - ⟪burgBarrierGrad wCurr, w⟫_ℝ) := rfl

/-- Equivalence up to an additive constant between `mleBregmanSubproblemObj` and
`mleReducedSubproblemObj` for any anchor $\mathbf{w}^k \in \mathbb{R}_{++}^n$. -/
theorem mleBregmanSubproblemObj_eq_reduced_add_const {n m : ℕ} (t : Fin m → ℝ)
    {wCurr : EuclideanSpace ℝ (Fin n)} (hwCurr : wCurr ∈ posOrthant n)
    (w : EuclideanSpace ℝ (Fin n)) :
    mleBregmanSubproblemObj n t wCurr w =
      mleReducedSubproblemObj n t wCurr w +
        (bezierSimplexNllObj n t wCurr - ⟪bezierSimplexNllGrad n t wCurr, wCurr⟫_ℝ -
          (m : ℝ) * (burgBarrier wCurr - ⟪burgBarrierGrad wCurr, wCurr⟫_ℝ)) := by
  rw [mleBregmanSubproblemObj_def, mleReducedSubproblemObj_def,
    (hasGradientAt_burgBarrier hwCurr).hasFDerivAt.bregmanDivergence_eq w]
  simp only [toDual_apply_apply, inner_sub_right]
  ring

/-- Linear coefficient $c_i(\mathbf{w}^k) = \nabla l(\mathbf{w}^k)_i + m / w^k_i$ appearing in
the first-order optimality condition for the Burg-barrier subproblem. -/
@[expose]
noncomputable def mleSubproblemLinearCoeff (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  bezierSimplexNllGrad n t wCurr i + (m : ℝ) / wCurr i

/-- Definitional unfolding of `mleSubproblemLinearCoeff`. -/
lemma mleSubproblemLinearCoeff_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    mleSubproblemLinearCoeff n t wCurr i =
      bezierSimplexNllGrad n t wCurr i + (m : ℝ) / wCurr i := rfl

/-- Lower threshold $s = -\min_{0 \le i < n} (\nabla l(\mathbf{w}^k)_i + m / w^k_i)$ defining
the open interval $(s, \infty)$ of admissible Lagrange multipliers. -/
@[expose]
noncomputable def mleDualThreshold (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then
    -Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
      (mleSubproblemLinearCoeff n t wCurr)
  else 0

/-- Dual secular function
$\phi(\lambda) = \sum_{i=0}^{n-1} \frac{m}{\nabla l(\mathbf{w}^k)_i + m / w^k_i + \lambda}$. -/
@[expose]
noncomputable def mleDualPhi (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  ∑ i : Fin n, (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i + lam)

/-- Definitional unfolding of `mleDualPhi`. -/
lemma mleDualPhi_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    mleDualPhi n t wCurr lam =
      ∑ i : Fin n, (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i + lam) := rfl

/-- Every denominator $c_i(\mathbf{w}^k) + \lambda$ is strictly positive for
$\lambda > s$. -/
theorem mleDualThreshold_lt_add_coeff {n m : ℕ} (hn : 1 ≤ n) (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : mleDualThreshold n t wCurr < lam) (i : Fin n) :
    0 < mleSubproblemLinearCoeff n t wCurr i + lam := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  simp only [mleDualThreshold, dite_eq_left (by omega : 0 < n)] at hlam
  have hle := Finset.inf'_le (mleSubproblemLinearCoeff n t wCurr) (Finset.mem_univ i)
  linarith

/-- Positivity of $\phi(\lambda)$ on $(s, \infty)$ when $n \ge 1$ and $m \ge 1$. -/
theorem mleDualPhi_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : mleDualThreshold n t wCurr < lam) :
    0 < mleDualPhi n t wCurr lam := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hm_pos : (0 : ℝ) < m := by positivity
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  exact div_pos hm_pos (mleDualThreshold_lt_add_coeff hn t wCurr hlam i)

/-- Strict antitone monotonicity of $\phi(\lambda)$ on $(s, \infty)$ for $n \ge 1$ and $m \ge 1$. -/
theorem mleDualPhi_strictAntiOn {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) :
    StrictAntiOn (mleDualPhi n t wCurr) (Set.Ioi (mleDualThreshold n t wCurr)) := by
  intro lam₁ h1 lam₂ h2 hlt
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hm_pos : (0 : ℝ) < m := by positivity
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hp1 := mleDualThreshold_lt_add_coeff hn t wCurr h1 i
  exact div_lt_div_of_pos_left hm_pos hp1 (by linarith)

/-- Continuity of $\phi(\lambda)$ on $(s, \infty)$ for $n \ge 1$. -/
theorem mleDualPhi_continuousOn {n m : ℕ} (hn : 1 ≤ n) (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (mleDualPhi n t wCurr) (Set.Ioi (mleDualThreshold n t wCurr)) := by
  rw [funext (mleDualPhi_def n t wCurr)]
  refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun a s ha ih ↦ ?_
  simp only [Finset.sum_insert ha]
  refine (ContinuousOn.div continuousOn_const
    (continuous_const.add continuous_id).continuousOn fun lam hlam ↦
      (mleDualThreshold_lt_add_coeff hn t wCurr hlam a).ne').add ih

/-- At the lower bracket $\lambda_{\mathrm{low}} = s + m / 2 > s$,
$\phi(\lambda_{\mathrm{low}}) > 1$. -/
theorem one_lt_mleDualPhi_low {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) :
    1 < mleDualPhi n t wCurr (mleDualThreshold n t wCurr + (m : ℝ) / 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hm_pos : (0 : ℝ) < m := by positivity
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (mleSubproblemLinearCoeff n t wCurr)
  have hs_eq : mleDualThreshold n t wCurr = -mleSubproblemLinearCoeff n t wCurr i₀ := by
    simp only [mleDualThreshold, dite_eq_left (by omega : 0 < n), hi₀]
  have hlow_gt : mleDualThreshold n t wCurr < mleDualThreshold n t wCurr + (m : ℝ) / 2 := by
    linarith
  rw [mleDualPhi_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0_term : (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i₀ +
      (mleDualThreshold n t wCurr + (m : ℝ) / 2)) = 2 := by
    rw [hs_eq]
    have hden : mleSubproblemLinearCoeff n t wCurr i₀ +
        (-mleSubproblemLinearCoeff n t wCurr i₀ + (m : ℝ) / 2) = (m : ℝ) / 2 := by ring
    rw [hden]
    field_simp [hm_pos.ne']
  have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
      (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i +
        (mleDualThreshold n t wCurr + (m : ℝ) / 2)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact div_nonneg hm_pos.le (mleDualThreshold_lt_add_coeff hn t wCurr hlow_gt i).le
  linarith

/-- At the upper bracket $\lambda_{\mathrm{high}} = s + n m + 1 > s$,
$\phi(\lambda_{\mathrm{high}}) < 1$. -/
theorem mleDualPhi_high_lt_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) :
    mleDualPhi n t wCurr (mleDualThreshold n t wCurr + (n : ℝ) * (m : ℝ) + 1) < 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  simp only [mleDualThreshold, dite_eq_left (by omega : 0 < n), mleDualPhi_def]
  have hterm : ∀ i : Fin n,
      (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i +
        (-Finset.univ.inf' Finset.univ_nonempty (mleSubproblemLinearCoeff n t wCurr) +
          (n : ℝ) * (m : ℝ) + 1)) < 1 / (n : ℝ) := by
    intro i
    have hle := Finset.inf'_le (mleSubproblemLinearCoeff n t wCurr) (Finset.mem_univ i)
    have hden_gt : (n : ℝ) * (m : ℝ) < mleSubproblemLinearCoeff n t wCurr i +
        (-Finset.univ.inf' Finset.univ_nonempty (mleSubproblemLinearCoeff n t wCurr) +
          (n : ℝ) * (m : ℝ) + 1) := by linarith
    calc
      (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i +
          (-Finset.univ.inf' Finset.univ_nonempty (mleSubproblemLinearCoeff n t wCurr) +
            (n : ℝ) * (m : ℝ) + 1))
        < (m : ℝ) / ((n : ℝ) * (m : ℝ)) :=
          div_lt_div_of_pos_left hm_pos (by positivity) hden_gt
      _ = 1 / (n : ℝ) := by field_simp [hm_pos.ne', hn_pos.ne']
  calc
    ∑ i : Fin n, (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i +
        (-Finset.univ.inf' Finset.univ_nonempty (mleSubproblemLinearCoeff n t wCurr) +
          (n : ℝ) * (m : ℝ) + 1))
      < ∑ _ : Fin n, (1 / (n : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-- **Existence and uniqueness of the Lagrange multiplier $\lambda^* \in (s, \infty)$** solving
$\phi(\lambda^*) = 1$ (Section 4.1). -/
theorem existsUnique_mleLagrangeMultiplier {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) :
    ∃! lam : ℝ, mleDualThreshold n t wCurr < lam ∧ mleDualPhi n t wCurr lam = 1 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := mleDualThreshold n t wCurr
  set a := s + (m : ℝ) / 2
  set b := s + (n : ℝ) * (m : ℝ) + 1
  have hab : a ≤ b := by
    have : 1 * (m : ℝ) ≤ (n : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hn_ge1 hm_pos.le
    dsimp only [a, b]
    linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi s := fun x hx ↦ by
    have ha_gt : s < a := by dsimp [a]; linarith
    exact lt_of_lt_of_le ha_gt hx.1
  have hcont : ContinuousOn (mleDualPhi n t wCurr) (Set.Icc a b) :=
    (mleDualPhi_continuousOn hn t wCurr).mono hsub
  have h1_mem : (1 : ℝ) ∈ Set.Icc (mleDualPhi n t wCurr b) (mleDualPhi n t wCurr a) :=
    ⟨(mleDualPhi_high_lt_one hn hm t wCurr).le, (one_lt_mleDualPhi_low hn hm t wCurr).le⟩
  obtain ⟨lam, hlam_icc, hphi⟩ := intermediate_value_Icc' hab hcont h1_mem
  refine ⟨lam, ⟨hsub hlam_icc, hphi⟩, ?_⟩
  intro lam' ⟨hgt', hphi'⟩
  exact (mleDualPhi_strictAntiOn hn hm t wCurr).injOn hgt' (hsub hlam_icc) (hphi'.trans hphi.symm)

/-- The unique Lagrange multiplier $\lambda^* \in (s, \infty)$ satisfying $\phi(\lambda^*) = 1$. -/
@[expose]
noncomputable def mleLagrangeMultiplier (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 1 ≤ n ∧ 1 ≤ m then
    Classical.choose (existsUnique_mleLagrangeMultiplier h.1 h.2 t wCurr).exists
  else 0

/-- Admissibility $\lambda^* > s$ of `mleLagrangeMultiplier` for $n \ge 1$ and $m \ge 1$. -/
theorem mleDualThreshold_lt_mleLagrangeMultiplier {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (t : Fin m → ℝ) (wCurr : EuclideanSpace ℝ (Fin n)) :
    mleDualThreshold n t wCurr < mleLagrangeMultiplier n t wCurr := by
  simp only [mleLagrangeMultiplier, dite_eq_left (And.intro hn hm)]
  exact (Classical.choose_spec (existsUnique_mleLagrangeMultiplier hn hm t wCurr).exists).1

/-- Secular equation $\phi(\lambda^*) = 1$ satisfied by `mleLagrangeMultiplier`. -/
theorem mleDualPhi_mleLagrangeMultiplier {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (t : Fin m → ℝ) (wCurr : EuclideanSpace ℝ (Fin n)) :
    mleDualPhi n t wCurr (mleLagrangeMultiplier n t wCurr) = 1 := by
  simp only [mleLagrangeMultiplier, dite_eq_left (And.intro hn hm)]
  exact (Classical.choose_spec (existsUnique_mleLagrangeMultiplier hn hm t wCurr).exists).2

end PrimalGradientDual

/-! ### Algorithm 2 (Primal gradient scheme), subproblem optimality, and $\mathcal{O}(1/N)$ rate -/

section PrimalGradientAlgorithm

/-- Single iteration $\mathbf{w}^{k+1}$ of Algorithm 2:
$w^{k+1}_i = \frac{m}{\nabla l(\mathbf{w}^k)_i + m / w^k_i + \lambda^*}$. -/
@[expose]
noncomputable def mlePrimalGradStep (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i + mleLagrangeMultiplier n t wCurr)

/-- Definitional unfolding of `mlePrimalGradStep`. -/
lemma mlePrimalGradStep_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) :
    mlePrimalGradStep n t wCurr = WithLp.toLp 2 fun i : Fin n ↦
      (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i + mleLagrangeMultiplier n t wCurr) := rfl

@[simp, grind =]
theorem mlePrimalGradStep_apply (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (wCurr : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    mlePrimalGradStep n t wCurr i =
      (m : ℝ) / (mleSubproblemLinearCoeff n t wCurr i + mleLagrangeMultiplier n t wCurr) := rfl

/-- $N$-step sequence $\{\mathbf{w}^k\}_{k \ge 0}$ generated by Algorithm 2 starting from
$\mathbf{w}^0$. -/
@[expose]
noncomputable def mlePrimalGradIter (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => w0
  | k + 1 => mlePrimalGradStep n t (mlePrimalGradIter n t w0 k)

@[simp, grind =]
theorem mlePrimalGradIter_zero (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w0 : EuclideanSpace ℝ (Fin n)) :
    mlePrimalGradIter n t w0 0 = w0 := rfl

@[simp, grind =]
theorem mlePrimalGradIter_succ (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (w0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    mlePrimalGradIter n t w0 (k + 1) =
      mlePrimalGradStep n t (mlePrimalGradIter n t w0 k) := rfl

/-- Strict simplex invariance: one step of Algorithm 2 maps any point into
$\mathrm{int}(\Delta^{n-1})$. -/
theorem mlePrimalGradStep_mem_posSimplex {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (t : Fin m → ℝ) (wCurr : EuclideanSpace ℝ (Fin n)) :
    mlePrimalGradStep n t wCurr ∈ posSimplex n := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlam := mleDualThreshold_lt_mleLagrangeMultiplier hn hm t wCurr
  refine ⟨fun i ↦ div_pos hm_pos (mleDualThreshold_lt_add_coeff hn t wCurr hlam i), ?_⟩
  simpa [mlePrimalGradStep_apply, mleDualPhi_def] using
    mleDualPhi_mleLagrangeMultiplier hn hm t wCurr

/-- Strict simplex invariance across all iterates $k \ge 0$ of Algorithm 2 starting from
$\mathbf{w}^0 \in \mathrm{int}(\Delta^{n-1})$. -/
theorem mlePrimalGradIter_mem_posSimplex {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (t : Fin m → ℝ) {w0 : EuclideanSpace ℝ (Fin n)} (hw0 : w0 ∈ posSimplex n) (k : ℕ) :
    mlePrimalGradIter n t w0 k ∈ posSimplex n := by
  cases k with
  | zero => exact hw0
  | succ k => exact mlePrimalGradStep_mem_posSimplex hn hm t _

/-- Exact first-order KKT identity for Algorithm 2: for every $\mathbf{w}$ with
$\sum_{i=0}^{n-1} w_i = 1$,
$\langle \nabla l(\mathbf{w}^k) + m(\nabla h(\mathbf{w}^{k+1}) - \nabla h(\mathbf{w}^k)),
\mathbf{w} - \mathbf{w}^{k+1} \rangle = 0$. -/
theorem mlePrimalGradStep_first_order_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (t : Fin m → ℝ) {wCurr : EuclideanSpace ℝ (Fin n)} (hwCurr : wCurr ∈ posOrthant n)
    {w : EuclideanSpace ℝ (Fin n)} (hw_sum : ∑ i : Fin n, w i = 1) :
    ⟪bezierSimplexNllGrad n t wCurr +
        (m : ℝ) • (burgBarrierGrad (mlePrimalGradStep n t wCurr) - burgBarrierGrad wCurr),
      w - mlePrimalGradStep n t wCurr⟫_ℝ = 0 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnext := mlePrimalGradStep_mem_posSimplex hn hm t wCurr
  have hcoord : ∀ i : Fin n,
      (bezierSimplexNllGrad n t wCurr +
        (m : ℝ) • (burgBarrierGrad (mlePrimalGradStep n t wCurr) - burgBarrierGrad wCurr)) i =
        -mleLagrangeMultiplier n t wCurr := by
    intro i
    have hlam := mleDualThreshold_lt_mleLagrangeMultiplier hn hm t wCurr
    have hden_ne : (mleSubproblemLinearCoeff n t wCurr i + mleLagrangeMultiplier n t wCurr) ≠ 0 :=
      (mleDualThreshold_lt_add_coeff hn t wCurr hlam i).ne'
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      burgBarrierGrad_apply, mlePrimalGradStep_apply, mleSubproblemLinearCoeff_def]
    field_simp [hm_pos.ne', hden_ne, (hwCurr i).ne']
    ring
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hcoord]
  have hsum :
      ∑ i : Fin n,
          ((w - mlePrimalGradStep n t wCurr) i) * (-mleLagrangeMultiplier n t wCurr) =
        (-mleLagrangeMultiplier n t wCurr) *
          (∑ i : Fin n, w i - ∑ i : Fin n, mlePrimalGradStep n t wCurr i) := by
    simp_rw [PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib,
      mul_comm _ (-mleLagrangeMultiplier n t wCurr), ← Finset.mul_sum]
    ring
  rw [hsum, hw_sum, hnext.2, sub_self, mul_zero]

/-- **Exact Bregman subproblem optimality** (Section 4.1): $\mathbf{w}^{k+1}$ minimizes the
Bregman subproblem objective `mleBregmanSubproblemObj n t wCurr` over $\mathrm{int}(\Delta^{n-1})$.
-/
theorem isMinOn_mleBregmanSubproblemObj {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (t : Fin m → ℝ) {wCurr : EuclideanSpace ℝ (Fin n)} (hwCurr : wCurr ∈ posSimplex n) :
    IsMinOn (mleBregmanSubproblemObj n t wCurr) (posSimplex n)
      (mlePrimalGradStep n t wCurr) := by
  intro w hw
  dsimp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnext := mlePrimalGradStep_mem_posSimplex hn hm t wCurr
  have hconv_h := (strictConvexOn_posOrthant_burgBarrier n).convexOn
  have htan_h := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_posOrthant n)
    (fun u hu ↦ (hasGradientAt_burgBarrier hu).hasFDerivAt.hasFDerivWithinAt)).mp hconv_h
      w (posSimplex_subset_posOrthant n hw)
      (mlePrimalGradStep n t wCurr) (posSimplex_subset_posOrthant n hnext)
  have hbreg_w := (hasGradientAt_burgBarrier
    (posSimplex_subset_posOrthant n hwCurr)).hasFDerivAt.bregmanDivergence_eq w
  have hbreg_next := (hasGradientAt_burgBarrier
    (posSimplex_subset_posOrthant n hwCurr)).hasFDerivAt.bregmanDivergence_eq
      (mlePrimalGradStep n t wCurr)
  have hkkt := mlePrimalGradStep_first_order_eq hn hm t
    (posSimplex_subset_posOrthant n hwCurr) hw.2
  simp only [toDual_apply_apply] at htan_h hbreg_w hbreg_next
  simp only [inner_add_left, inner_smul_left, inner_sub_left, conj_trivial] at hkkt
  have hsub_id :
      ⟪bezierSimplexNllGrad n t wCurr, w - wCurr⟫_ℝ -
        ⟪bezierSimplexNllGrad n t wCurr, mlePrimalGradStep n t wCurr - wCurr⟫_ℝ =
      ⟪bezierSimplexNllGrad n t wCurr, w - mlePrimalGradStep n t wCurr⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hgrad_id :
      ⟪burgBarrierGrad wCurr, w - wCurr⟫_ℝ -
        ⟪burgBarrierGrad wCurr, mlePrimalGradStep n t wCurr - wCurr⟫_ℝ =
      ⟪burgBarrierGrad wCurr, w - mlePrimalGradStep n t wCurr⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  rw [mleBregmanSubproblemObj_def, mleBregmanSubproblemObj_def, hbreg_w, hbreg_next]
  nlinarith only [hm_pos, htan_h, hkkt, hsub_id, hgrad_id]

/-- **One-step three-point Bregman inequality** (Lu–Freund–Nesterov): for every
$\mathbf{w}^k, \mathbf{w} \in \mathrm{int}(\Delta^{n-1})$,
$l(\mathbf{w}^{k+1}) - l(\mathbf{w}) \le
m D_h(\mathbf{w}, \mathbf{w}^k) - m D_h(\mathbf{w}, \mathbf{w}^{k+1})$. -/
theorem bezierSimplexNllObj_mlePrimalGradStep_sub_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1)
    {wCurr : EuclideanSpace ℝ (Fin n)} (hwCurr : wCurr ∈ posSimplex n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ posSimplex n) :
    bezierSimplexNllObj n t (mlePrimalGradStep n t wCurr) - bezierSimplexNllObj n t w ≤
      (m : ℝ) * bregmanDivergence burgBarrier w wCurr -
        (m : ℝ) * bregmanDivergence burgBarrier w (mlePrimalGradStep n t wCurr) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnext := mlePrimalGradStep_mem_posSimplex hn hm t wCurr
  have hsmooth := bregmanDivergence_bezierSimplexNllObj_le hn ht hnext hwCurr
  have hbreg_l := (hasGradientAt_bezierSimplexNllObj hn ht
    (posSimplex_subset_posOrthant n hwCurr)).hasFDerivAt.bregmanDivergence_eq
      (mlePrimalGradStep n t wCurr)
  have hconv_l := convexOn_posSimplex_bezierSimplexNllObj hn ht
  have htan_l := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_posSimplex n)
    (fun u hu ↦ (hasGradientAt_bezierSimplexNllObj hn ht
      (posSimplex_subset_posOrthant n hu)).hasFDerivAt.hasFDerivWithinAt)).mp hconv_l
      w hw wCurr hwCurr
  have h3pt := (hasGradientAt_burgBarrier
    (posSimplex_subset_posOrthant n hnext)).hasFDerivAt.bregmanDivergence_three_point
      (hasGradientAt_burgBarrier (posSimplex_subset_posOrthant n hwCurr)).hasFDerivAt w
  have hkkt := mlePrimalGradStep_first_order_eq hn hm t
    (posSimplex_subset_posOrthant n hwCurr) hw.2
  simp only [toDual_apply_apply] at hbreg_l htan_l h3pt
  simp only [sub_apply, toDual_apply_apply] at h3pt
  simp only [inner_add_left, inner_smul_left, inner_sub_left, conj_trivial] at hkkt
  have hlin_id :
      ⟪bezierSimplexNllGrad n t wCurr, mlePrimalGradStep n t wCurr - wCurr⟫_ℝ -
        ⟪bezierSimplexNllGrad n t wCurr, w - wCurr⟫_ℝ =
      -⟪bezierSimplexNllGrad n t wCurr, w - mlePrimalGradStep n t wCurr⟫_ℝ := by
    rw [← inner_sub_right, ← inner_neg_right]
    congr 1
    abel
  rw [hbreg_l] at hsmooth
  nlinarith only [hm_pos, hsmooth, htan_l, h3pt, hkkt, hlin_id]

/-- **Monotone objective descent** of Algorithm 2:
$l(\mathbf{w}^{k+1}) \le l(\mathbf{w}^k)$ for every $\mathbf{w}^k \in \mathrm{int}(\Delta^{n-1})$.
-/
theorem bezierSimplexNllObj_mlePrimalGradStep_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1)
    {wCurr : EuclideanSpace ℝ (Fin n)} (hwCurr : wCurr ∈ posSimplex n) :
    bezierSimplexNllObj n t (mlePrimalGradStep n t wCurr) ≤
      bezierSimplexNllObj n t wCurr := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnext := mlePrimalGradStep_mem_posSimplex hn hm t wCurr
  have hstep := bezierSimplexNllObj_mlePrimalGradStep_sub_le hn hm ht hwCurr hwCurr
  have hconv_h := (strictConvexOn_posOrthant_burgBarrier n).convexOn
  have htan_h := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_posOrthant n)
    (fun u hu ↦ (hasGradientAt_burgBarrier hu).hasFDerivAt.hasFDerivWithinAt)).mp hconv_h
      wCurr (posSimplex_subset_posOrthant n hwCurr)
      (mlePrimalGradStep n t wCurr) (posSimplex_subset_posOrthant n hnext)
  have hbreg_nonneg : 0 ≤ bregmanDivergence burgBarrier wCurr (mlePrimalGradStep n t wCurr) := by
    rw [(hasGradientAt_burgBarrier
      (posSimplex_subset_posOrthant n hnext)).hasFDerivAt.bregmanDivergence_eq wCurr]
    simp only [toDual_apply_apply] at htan_h ⊢
    linarith
  rw [bregmanDivergence_self, mul_zero] at hstep
  nlinarith

/-- **$\mathcal{O}(1/N)$ sublinear convergence of Algorithm 2** (`main.tex:449-468`,
Section 4.1): for any $n \ge 1$, $m \ge 1$, sample parameters $t_j \in [0, 1]$, initial point
$\mathbf{w}^0 \in \mathrm{int}(\Delta^{n-1})$, reference point
$\mathbf{w} \in \mathrm{int}(\Delta^{n-1})$, and horizon $N \ge 1$,
$$l(\mathbf{w}^N) - l(\mathbf{w}) \le \frac{m}{N} D_h(\mathbf{w}, \mathbf{w}^0).$$ -/
theorem bezierSimplexNllObj_mlePrimalGradIter_sub_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1)
    {w0 : EuclideanSpace ℝ (Fin n)} (hw0 : w0 ∈ posSimplex n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ posSimplex n)
    {N : ℕ} (hN : 1 ≤ N) :
    bezierSimplexNllObj n t (mlePrimalGradIter n t w0 N) - bezierSimplexNllObj n t w ≤
      ((m : ℝ) / (N : ℝ)) * bregmanDivergence burgBarrier w w0 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hN_pos : (0 : ℝ) < N := by positivity
  have hmono : ∀ k : ℕ,
      bezierSimplexNllObj n t (mlePrimalGradIter n t w0 (k + 1)) ≤
        bezierSimplexNllObj n t (mlePrimalGradIter n t w0 k) := fun k ↦
    bezierSimplexNllObj_mlePrimalGradStep_le hn hm ht
      (mlePrimalGradIter_mem_posSimplex hn hm t hw0 k)
  have hsum_le :
      (N : ℝ) * (bezierSimplexNllObj n t (mlePrimalGradIter n t w0 N) -
        bezierSimplexNllObj n t w) ≤
      ∑ k ∈ Finset.range N,
        (bezierSimplexNllObj n t (mlePrimalGradIter n t w0 (k + 1)) -
          bezierSimplexNllObj n t w) := by
    have hterm_ge : ∀ k ∈ Finset.range N,
        bezierSimplexNllObj n t (mlePrimalGradIter n t w0 N) - bezierSimplexNllObj n t w ≤
          bezierSimplexNllObj n t (mlePrimalGradIter n t w0 (k + 1)) -
            bezierSimplexNllObj n t w := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hanti : Antitone (fun r ↦ bezierSimplexNllObj n t (mlePrimalGradIter n t w0 r)) :=
        antitone_nat_of_succ_le hmono
      linarith [hanti (Nat.succ_le_of_lt hk)]
    calc
      (N : ℝ) * (bezierSimplexNllObj n t (mlePrimalGradIter n t w0 N) -
          bezierSimplexNllObj n t w)
        = ∑ _ ∈ Finset.range N,
            (bezierSimplexNllObj n t (mlePrimalGradIter n t w0 N) -
              bezierSimplexNllObj n t w) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N,
            (bezierSimplexNllObj n t (mlePrimalGradIter n t w0 (k + 1)) -
              bezierSimplexNllObj n t w) := Finset.sum_le_sum hterm_ge
  have htele :
      ∑ k ∈ Finset.range N,
        (bezierSimplexNllObj n t (mlePrimalGradIter n t w0 (k + 1)) -
          bezierSimplexNllObj n t w) ≤
      (m : ℝ) * bregmanDivergence burgBarrier w w0 -
        (m : ℝ) * bregmanDivergence burgBarrier w (mlePrimalGradIter n t w0 N) := by
    calc
      ∑ k ∈ Finset.range N,
          (bezierSimplexNllObj n t (mlePrimalGradIter n t w0 (k + 1)) -
            bezierSimplexNllObj n t w)
        ≤ ∑ k ∈ Finset.range N,
            ((m : ℝ) * bregmanDivergence burgBarrier w (mlePrimalGradIter n t w0 k) -
              (m : ℝ) * bregmanDivergence burgBarrier w
                (mlePrimalGradIter n t w0 (k + 1))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact bezierSimplexNllObj_mlePrimalGradStep_sub_le hn hm ht
            (mlePrimalGradIter_mem_posSimplex hn hm t hw0 k) hw
      _ = (m : ℝ) * bregmanDivergence burgBarrier w (mlePrimalGradIter n t w0 0) -
            (m : ℝ) * bregmanDivergence burgBarrier w (mlePrimalGradIter n t w0 N) :=
          Finset.sum_range_sub'
            (fun k ↦ (m : ℝ) * bregmanDivergence burgBarrier w (mlePrimalGradIter n t w0 k)) N
      _ = (m : ℝ) * bregmanDivergence burgBarrier w w0 -
            (m : ℝ) * bregmanDivergence burgBarrier w (mlePrimalGradIter n t w0 N) := rfl
  have hwN := mlePrimalGradIter_mem_posSimplex hn hm t hw0 N
  have hconv_h := (strictConvexOn_posOrthant_burgBarrier n).convexOn
  have htan_h := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_posOrthant n)
    (fun u hu ↦ (hasGradientAt_burgBarrier hu).hasFDerivAt.hasFDerivWithinAt)).mp hconv_h
      w (posSimplex_subset_posOrthant n hw)
      (mlePrimalGradIter n t w0 N) (posSimplex_subset_posOrthant n hwN)
  have hbreg_nonneg : 0 ≤ bregmanDivergence burgBarrier w (mlePrimalGradIter n t w0 N) := by
    rw [(hasGradientAt_burgBarrier
      (posSimplex_subset_posOrthant n hwN)).hasFDerivAt.bregmanDivergence_eq w]
    simp only [toDual_apply_apply] at htan_h ⊢
    linarith
  have hmul_bound :
      (N : ℝ) * (bezierSimplexNllObj n t (mlePrimalGradIter n t w0 N) -
        bezierSimplexNllObj n t w) ≤
      (m : ℝ) * bregmanDivergence burgBarrier w w0 := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hN_pos, mul_comm]
  exact hmul_bound

/-- **Non-vacuity witness on a quadratic ($n = 2$) Bézier MLE instance**: for $n = 2$, $m = 2$,
sample parameters $t = (1/4, 3/4)$, and uniform initial point $\mathbf{w}^0 = (1/2, 1/2)$,
every iterate $\mathbf{w}^N$ of Algorithm 2 remains in $\mathrm{int}(\Delta^1)$ and satisfies
the $\mathcal{O}(1/N)$ sublinear convergence bound. -/
theorem mlePrimalGrad_fin2_witness :
    let t : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    w0 ∈ posSimplex 2 ∧
      (∀ N : ℕ, mlePrimalGradIter 2 t w0 N ∈ posSimplex 2) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ w ∈ posSimplex 2,
        bezierSimplexNllObj 2 t (mlePrimalGradIter 2 t w0 N) - bezierSimplexNllObj 2 t w ≤
          (2 / (N : ℝ)) * bregmanDivergence burgBarrier w w0) := by
  intro t w0
  have ht : ∀ j : Fin 2, t j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    fin_cases j <;> simp [t] <;> norm_num
  have hw0 : w0 ∈ posSimplex 2 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [w0]
    · simp [w0, Fin.sum_univ_two]
      norm_num
  refine ⟨hw0, fun N ↦ mlePrimalGradIter_mem_posSimplex (by decide) (by decide) t hw0 N, ?_⟩
  intro N hN w hw
  simpa using bezierSimplexNllObj_mlePrimalGradIter_sub_le (by decide) (by decide) ht hw0 hw hN

end PrimalGradientAlgorithm

end Papers.arxiv_2606_23841
