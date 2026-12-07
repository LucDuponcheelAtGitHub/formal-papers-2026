module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.ProximalGap
public import Papers.arxiv_2603_29128.BacktrackingInit

import Papers.arxiv_2603_29128.ErrorBounds
import Papers.arxiv_2603_29128.LyapunovError

/-!
# Convergence Guarantees for ADUCA (Repaired Theorem 4.4)

Formalization of the Lyapunov telescoping merit bound `(4.19)`, the one-step initialization
distance bound, repaired Theorem 4.4 (ergodic restricted-gap and prox-center distance-contraction
guarantees), and its specialization to the fully online adaptive sequences `aducaOnlineA`,
`aducaOnlineU`, and `aducaOnlineV` (`arXiv:2603.29128v1`, Section 4).

## Main declarations

- `Papers.arxiv_2603_29128.first_step_dist_sq_le`: one-step initialization bound
  $\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2 \le
  2 \|\mathbf{u}^* - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$.
- `Papers.arxiv_2603_29128.aducaGapConst`, `Papers.arxiv_2603_29128.aducaDistConst`,
  `Papers.arxiv_2603_29128.sum_theta_merit_le`: telescoping merit sum bound `(4.19)` and
  repaired constants for Theorem 4.4.
- `Papers.arxiv_2603_29128.theorem_bound_gap`,
  `Papers.arxiv_2603_29128.theorem_bound_gap_online`: repaired Theorem 4.4 and its online
  adaptive specialization.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- Theorem 4.4 (`main.tex:1084-1138`): `first_step_dist_sq_le`,
  `sum_theta_merit_le`, `aducaGapConst`, `aducaDistConst`, `theorem_bound_gap`,
  `theorem_bound_gap_online`.

## Formalization Notes

See `README.md#formalization-notes` for the repaired initial boundary term
$\frac{1 + \beta \mu a_0}{\beta} \|\mathbf{u}^* - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$ and
affine-combination factor $\frac{1 + \mu a_0}{2\beta(1 - \beta)}$ in Theorem 4.4
(`aducaGapConst`, `aducaDistConst`, `theorem_bound_gap`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Repaired Theorem 4.4 and Online Specialization -/

section BoundGap

private lemma sum_Icc_sub (K : ℕ) (P : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, (P k - P (k - 1)) = P K - P 0 := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp only [Nat.add_sub_cancel]; ring

private lemma real_young_prod {a b c δ : ℝ} (hδ : 0 < δ) :
    a * (b * c) ≤ (a ^ 2 * δ / 2) * b ^ 2 + (1 / (2 * δ)) * c ^ 2 := by
  have hsq : 0 ≤ (a * b * δ - c) ^ 2 / (2 * δ) := div_nonneg (sq_nonneg _) (by positivity)
  linarith [show (a ^ 2 * δ / 2) * b ^ 2 + (1 / (2 * δ)) * c ^ 2 - a * (b * c) =
    (a * b * δ - c) ^ 2 / (2 * δ) by field_simp [hδ.ne']; ring]

/-- One-step initialization distance bound (`main.tex:1125-1137`): under `BacktrackStopCond`
($\sqrt{2} a_0 L_1 \le 1$) and GMVI optimality at $\mathbf{u}^*$,
$\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2 \le
2 \|\mathbf{u}^* - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$. -/
theorem first_step_dist_sq_le {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β ρ μ : ℝ} {u₀ uStar : TotalVec d} {a : ℕ → ℝ}
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock μ) (ha0 : 0 < a 0)
    (hInit : BacktrackStopCond lam F gBlock u₀ (a 0)) :
    Matrix.weightedNorm (concatDiag lam) (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) ^ 2 ≤
      2 * Matrix.weightedNorm (concatDiag lam) (uStar - u₀) ^ 2 := by
  set M := concatDiag lam; set g := blockSumEReal gBlock
  set u₁ := aducaU lam F gBlock β ρ μ u₀ a 1
  have hu₁_eq : u₁ = proxLinearStep M (a 0) (F u₀) g u₀ := by dsimp only [u₁]; rw [aducaU_one]
  have hu₁_dom : g u₁ ≠ ⊤ := hu₁_eq ▸ proxLinearStep_ne_top (posDef_concatDiag hg.posDiag) ha0
    (F u₀) (isProper_blockSumEReal hg) (convex_epigraph_blockSumEReal hg)
    (lsc_blockSumEReal hg) u₀
  obtain ⟨huStar_dom, hminty⟩ := (isGMVISolution_iff_dom (isProper_blockSumEReal hg)).mp hsol
  have h3 := proxLinearStep_concatDiag_three_point hg ha0 (F u₀) u₀ uStar huStar_dom
  dsimp only at h3; rw [← hu₁_eq] at h3
  have hm := mul_nonneg ha0.le (hminty u₁ hu₁_dom)
  have hnn : 0 ≤ (a 0 * μ / 2) * Matrix.weightedNorm M (uStar - u₁) ^ 2 := by
    have := hg.mu_nonneg; positivity
  have hin : ⟪F u₀ - F u₁, uStar - u₁⟫_ℝ = ⟪F u₁, u₁ - uStar⟫_ℝ - ⟪F u₀, u₁ - uStar⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub u₁ uStar, inner_neg_right, inner_neg_right]; ring
  have hdiff : (1 / 2) * Matrix.weightedNorm M (u₁ - u₀) ^ 2 -
      (1 / 2) * Matrix.weightedNorm M (uStar - u₀) ^ 2 +
      (1 / 2) * Matrix.weightedNorm M (uStar - u₁) ^ 2 ≤
      a 0 * ⟪F u₀ - F u₁, uStar - u₁⟫_ℝ := by rw [hin]; linarith
  have hcs := mul_le_mul_of_nonneg_left
    (inner_le_weightedNorm_concatDiagInv_mul hg.posDiag (F u₀ - F u₁) (uStar - u₁)) ha0.le
  rw [← neg_sub (F u₁) (F u₀), Matrix.weightedNorm_neg,
    weightedNorm_op_sub_eq_localLipL hg.posDiag] at hcs
  set L₁ := localLipL lam F u₁ u₀
  have hstop : Real.sqrt 2 * a 0 * L₁ ≤ 1 := by
    rw [show L₁ = backtrackTrialL1 lam F gBlock u₀ (a 0) by
      dsimp only [L₁]; rw [backtrackTrialL1_def, backtrackTrialU1_def, hu₁_eq]]
    exact backtrackStopCond_iff.mp hInit
  have hstop_sq : a 0 ^ 2 * L₁ ^ 2 ≤ 1 / 2 := by
    have hnn' : 0 ≤ Real.sqrt 2 * a 0 * L₁ := by
      have := localLipL_nonneg lam F u₁ u₀; positivity
    have hsq := pow_le_pow_left₀ hnn' hstop 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow] at hsq; linarith
  have hy : a 0 * (L₁ * Matrix.weightedNorm M (u₁ - u₀) * Matrix.weightedNorm M (uStar - u₁)) ≤
      (a 0 ^ 2 * L₁ ^ 2 / 2) * Matrix.weightedNorm M (u₁ - u₀) ^ 2 +
        (1 / 2) * Matrix.weightedNorm M (uStar - u₁) ^ 2 := by
    linarith [sq_nonneg (a 0 * L₁ * Matrix.weightedNorm M (u₁ - u₀) -
      Matrix.weightedNorm M (uStar - u₁))]
  have hquad : (a 0 ^ 2 * L₁ ^ 2 / 2) * Matrix.weightedNorm M (u₁ - u₀) ^ 2 ≤
      (1 / 4) * Matrix.weightedNorm M (u₁ - u₀) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [inner_neg_left] at hcs; rw [← neg_sub (F u₁) (F u₀), inner_neg_left] at hdiff; linarith

/-- Explicit constant in the ergodic gap + prox-center bound of repaired Theorem 4.4. -/
def aducaGapConst {m : ℕ} {d : Fin m → ℕ} (β γ μ a₀ : ℝ)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar u : TotalVec d) : ℝ :=
  ((1 + μ * a₀) / (2 * β * (1 - β))) * Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 +
    (aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a₀ + (1 + β * μ * a₀) / β) *
      Matrix.weightedNorm (concatDiag lam) (uStar - u₀) ^ 2

theorem aducaGapConst_def {m : ℕ} {d : Fin m → ℕ} (β γ μ a₀ : ℝ)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar u : TotalVec d) :
    aducaGapConst β γ μ a₀ lam u₀ uStar u =
      ((1 + μ * a₀) / (2 * β * (1 - β))) * Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 +
        (aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a₀ + (1 + β * μ * a₀) / β) *
          Matrix.weightedNorm (concatDiag lam) (uStar - u₀) ^ 2 := by rfl

theorem aducaGapConst_nonneg {m : ℕ} {d : Fin m → ℕ} {β γ ρ μ a₀ : ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (ha₀ : 0 ≤ a₀)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar u : TotalVec d) :
    0 ≤ aducaGapConst β γ μ a₀ lam u₀ uStar u := by
  rw [aducaGapConst_def]
  have := hp.beta_pos; have := hp.one_sub_beta_pos
  have := sq_nonneg (aducaEta β γ)
  have := sq_nonneg (Matrix.weightedNorm (concatDiag lam) (u - u₀))
  have := sq_nonneg (Matrix.weightedNorm (concatDiag lam) (uStar - u₀))
  positivity

/-- Explicit constant in the $\theta_K^{-1}$ distance-contraction bound of repaired Theorem 4.4.
-/
def aducaDistConst {m : ℕ} {d : Fin m → ℕ} (β γ μ a₀ : ℝ)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar : TotalVec d) : ℝ :=
  4 * (1 - β) *
    ((1 + μ * a₀) / (2 * β * (1 - β)) + aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a₀ +
      (1 + β * μ * a₀) / β) *
    Matrix.weightedNorm (concatDiag lam) (uStar - u₀) ^ 2

theorem aducaDistConst_def {m : ℕ} {d : Fin m → ℕ} (β γ μ a₀ : ℝ)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar : TotalVec d) :
    aducaDistConst β γ μ a₀ lam u₀ uStar =
      4 * (1 - β) *
        ((1 + μ * a₀) / (2 * β * (1 - β)) + aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a₀ +
          (1 + β * μ * a₀) / β) *
        Matrix.weightedNorm (concatDiag lam) (uStar - u₀) ^ 2 := by rfl

theorem aducaDistConst_nonneg {m : ℕ} {d : Fin m → ℕ} {β γ ρ μ a₀ : ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (ha₀ : 0 ≤ a₀)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar : TotalVec d) :
    0 ≤ aducaDistConst β γ μ a₀ lam u₀ uStar := by
  rw [aducaDistConst_def]
  have := hp.beta_pos; have := hp.one_sub_beta_pos
  have := sq_nonneg (aducaEta β γ)
  have := sq_nonneg (Matrix.weightedNorm (concatDiag lam) (uStar - u₀))
  positivity

private lemma theta_step_coeff_le {β γ ρ τ μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (hStep : CompleteStepSizeCond β γ ρ τ μ aPrev L hatL a) {k : ℕ} (hk : 1 ≤ k) :
    aducaTheta ρ β μ a k * (1 + β * μ * a k) ≤
      aducaTheta ρ β μ a (k - 1) * (1 + μ * a (k - 1)) := by
  have ha := hStep.a_pos; have hβ := hp.beta_pos; have hρβ := hp.rho_mul_beta_pos
  have hω_rel := aducaTheta_pred_mul_omega hp hμ ha hk
  have hsub : aducaTheta ρ β μ a k * (1 + β * μ * a k) =
      aducaTheta ρ β μ a (k - 1) * ((1 + β * μ * a k) / aducaOmega ρ β μ (a (k - 1))) := by
    rw [← hω_rel]; field_simp [(aducaOmega_pos hp hμ (ha (k - 1))).ne']
  have hfrac : (1 + β * μ * a k) / aducaOmega ρ β μ (a (k - 1)) ≤ 1 + μ * a (k - 1) := by
    rw [aducaOmega_def, div_div_eq_mul_div,
      div_le_iff₀ (by have := (ha (k - 1)).le; positivity)]
    have hmul : β * μ * a k ≤ ρ * β * μ * a (k - 1) := by
      have := mul_le_mul_of_nonneg_left (hStep.le_rho k hk) (mul_nonneg hβ.le hμ); linarith
    have h1ma : 0 ≤ 1 + μ * a (k - 1) := by have := (ha (k - 1)).le; positivity
    linarith [mul_le_mul_of_nonneg_right (by linarith : 1 + β * μ * a k ≤
      1 + ρ * β * μ * a (k - 1)) h1ma]
  rw [hsub]; exact mul_le_mul_of_nonneg_left hfrac (aducaTheta_pos hp hμ ha (k - 1)).le

private def lyapQ {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (β ρ μ : ℝ) (u₀ : TotalVec d) (a : ℕ → ℝ) (j : ℤ) : ℝ :=
  aducaCoeffC ρ β μ (a 0) a j * Matrix.weightedNorm (concatDiag lam)
    (aducaUAt lam F gBlock β ρ μ u₀ a (j + 1) - aducaUAt lam F gBlock β ρ μ u₀ a j) ^ 2

private def lyapG1 {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (β ρ μ : ℝ) (u₀ u : TotalVec d) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  aducaTheta ρ β μ a j * a j * ⟪F (aducaU lam F gBlock β ρ μ u₀ a j) -
    aducaFtilde lam F gBlock β ρ μ u₀ a j, aducaU lam F gBlock β ρ μ u₀ a (j + 1) - u⟫_ℝ

private def lyapG2 {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (β ρ μ : ℝ) (u₀ u : TotalVec d) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (1 / (2 * (1 - β))) * (aducaTheta ρ β μ a j * (1 + μ * a j) *
    Matrix.weightedNorm (concatDiag lam) (u - aducaV lam F gBlock β ρ μ u₀ a (j + 1)) ^ 2)

private def lyapG3 {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (β γ ρ μ : ℝ) (u₀ : TotalVec d) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (aducaEta β γ ^ 2 * β ^ 2 / 2) * (aducaTheta ρ β μ a j *
    Matrix.weightedNorm (concatDiag lam) (aducaU lam F gBlock β ρ μ u₀ a (j + 1) -
      aducaV lam F gBlock β ρ μ u₀ a j) ^ 2)

private def lyapP4 {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (β ρ μ : ℝ) (u₀ : TotalVec d) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  -(1 / 2) * lyapQ lam F gBlock β ρ μ u₀ a (j : ℤ) -
    (3 / 8) * lyapQ lam F gBlock β ρ μ u₀ a ((j : ℤ) - 1) -
    (1 / 8) * lyapQ lam F gBlock β ρ μ u₀ a ((j : ℤ) - 2)

private lemma sum_theta_merit_step {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ τ μ : ℝ} {a : ℕ → ℝ} {u₀ u : TotalVec d}
    (hp : ValidHyperparams β γ ρ) (hg : BlockStronglyConvexReg lam gBlock μ)
    (hStep : CompleteStepSizeCond β γ ρ τ μ (a 0)
      (fun j ↦ localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      (fun j ↦ localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1))) a)
    {k : ℕ} (hk : 1 ≤ k) (hu : blockSumEReal gBlock u ≠ ⊤) :
    aducaTheta ρ β μ a k *
        meritFunc F (blockSumEReal gBlock) (a k) (aducaU lam F gBlock β ρ μ u₀ a k) u ≤
      (lyapG1 lam F gBlock β ρ μ u₀ u a k - lyapG1 lam F gBlock β ρ μ u₀ u a (k - 1)) -
        (lyapG2 lam F gBlock β ρ μ u₀ u a k - lyapG2 lam F gBlock β ρ μ u₀ u a (k - 1)) -
        (lyapG3 lam F gBlock β γ ρ μ u₀ a k - lyapG3 lam F gBlock β γ ρ μ u₀ a (k - 1)) +
        (lyapP4 lam F gBlock β ρ μ u₀ a k - lyapP4 lam F gBlock β ρ μ u₀ a (k - 1)) := by
  have hlam := hg.posDiag; have hμ := hg.mu_nonneg; have ha := hStep.a_pos
  have h1β := hp.one_sub_beta_pos
  have hθk : 0 < aducaTheta ρ β μ a k := aducaTheta_pos hp hμ ha k
  have h1 := lemma_op_correction (lam := lam) (F := F) (gBlock := gBlock) (β := β) (ρ := ρ)
    (μ := μ) (u₀ := u₀) hk (ha k).ne' u
  have hm2 := mul_le_mul_of_nonneg_left
    (lemma_update_merit_error (F := F) (u₀ := u₀) hp hg hStep hk hu) hθk.le
  have h3 := lemma_error_k hlam hp hμ hStep k
  have hm := meritFunc_eq_add_parts F (blockSumEReal gBlock) (a k)
    (aducaFbar lam F gBlock β ρ μ u₀ a k) (aducaU lam F gBlock β ρ μ u₀ a k) u
  have hω_rel := aducaTheta_pred_mul_omega hp hμ ha hk
  have h1_mul : aducaTheta ρ β μ a k *
        meritPart1 F (a k) (aducaFbar lam F gBlock β ρ μ u₀ a k)
          (aducaU lam F gBlock β ρ μ u₀ a k) u =
      (lyapG1 lam F gBlock β ρ μ u₀ u a k - lyapG1 lam F gBlock β ρ μ u₀ u a (k - 1)) +
        aducaTheta ρ β μ a k * (a k * ⟪F (aducaU lam F gBlock β ρ μ u₀ a k) -
          aducaFtilde lam F gBlock β ρ μ u₀ a k,
          aducaU lam F gBlock β ρ μ u₀ a k - aducaU lam F gBlock β ρ μ u₀ a (k + 1)⟫_ℝ) := by
    rw [h1]; dsimp only [lyapG1]; rw [show (k - 1) + 1 = k by omega]
    linear_combination -(a (k - 1) * ⟪F (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) -
      aducaFtilde lam F gBlock β ρ μ u₀ a (k - 1),
      aducaU lam F gBlock β ρ μ u₀ a k - u⟫_ℝ) * hω_rel
  have hg2_step : aducaTheta ρ β μ a k * ((1 / (2 * (1 - β))) *
      ((1 + β * μ * a k) * Matrix.weightedNorm (concatDiag lam)
          (u - aducaV lam F gBlock β ρ μ u₀ a k) ^ 2 -
        (1 + μ * a k) * Matrix.weightedNorm (concatDiag lam)
          (u - aducaV lam F gBlock β ρ μ u₀ a (k + 1)) ^ 2)) ≤
      lyapG2 lam F gBlock β ρ μ u₀ u a (k - 1) - lyapG2 lam F gBlock β ρ μ u₀ u a k := by
    have hle1 := mul_le_mul_of_nonneg_right (theta_step_coeff_le hp hμ hStep hk)
      (sq_nonneg (Matrix.weightedNorm (concatDiag lam) (u - aducaV lam F gBlock β ρ μ u₀ a k)))
    have hdiv := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 1 / (2 * (1 - β)))
    dsimp only [lyapG2]; rw [show (k - 1) + 1 = k by omega]; linarith
  have hg3_step : aducaTheta ρ β μ a k * ((γ * β ^ 2 * (1 + β) / (2 * (1 + β ^ 2))) *
      (aducaOmega ρ β μ (a (k - 1)) * Matrix.weightedNorm (concatDiag lam)
          (aducaU lam F gBlock β ρ μ u₀ a k - aducaV lam F gBlock β ρ μ u₀ a (k - 1)) ^ 2 -
        Matrix.weightedNorm (concatDiag lam)
          (aducaU lam F gBlock β ρ μ u₀ a (k + 1) - aducaV lam F gBlock β ρ μ u₀ a k) ^ 2)) =
      lyapG3 lam F gBlock β γ ρ μ u₀ a (k - 1) - lyapG3 lam F gBlock β γ ρ μ u₀ a k := by
    dsimp only [lyapG3]; rw [show (k - 1) + 1 = k by omega, aducaEta_sq hp]
    field_simp [(by positivity : 1 + β ^ 2 ≠ 0)]
    linear_combination (γ * β ^ 2 * (1 + β) * Matrix.weightedNorm (concatDiag lam)
      (aducaU lam F gBlock β ρ μ u₀ a k - aducaV lam F gBlock β ρ μ u₀ a (k - 1)) ^ 2) * hω_rel
  have herr_eq := congrArg (aducaTheta ρ β μ a k * ·)
    (aducaError_of_pos lam F gBlock β γ ρ μ (a 0) u₀ a hk)
  have h3_rew : -(aducaCoeffC ρ β μ (a 0) a (k : ℤ) / 2) *
        Matrix.weightedNorm (concatDiag lam) (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) + 1) -
          aducaUAt lam F gBlock β ρ μ u₀ a (k : ℤ)) ^ 2 +
      (aducaCoeffC ρ β μ (a 0) a ((k : ℤ) - 1) / 8) *
        Matrix.weightedNorm (concatDiag lam) (aducaUAt lam F gBlock β ρ μ u₀ a (k : ℤ) -
          aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1)) ^ 2 +
      (aducaCoeffC ρ β μ (a 0) a ((k : ℤ) - 2) / 4) *
        Matrix.weightedNorm (concatDiag lam) (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1) -
          aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 2)) ^ 2 +
      (aducaCoeffC ρ β μ (a 0) a ((k : ℤ) - 3) / 8) *
        Matrix.weightedNorm (concatDiag lam) (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 2) -
          aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 3)) ^ 2 =
      lyapP4 lam F gBlock β ρ μ u₀ a k - lyapP4 lam F gBlock β ρ μ u₀ a (k - 1) := by
    dsimp only [lyapP4, lyapQ]
    rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega,
      show ((k : ℤ) - 1) + 1 = (k : ℤ) by omega,
      show ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 by omega,
      show ((k : ℤ) - 2) + 1 = (k : ℤ) - 1 by omega,
      show ((k : ℤ) - 1) - 2 = (k : ℤ) - 3 by omega,
      show ((k : ℤ) - 3) + 1 = (k : ℤ) - 2 by omega]
    ring
  rw [hm, mul_add, h1_mul]
  dsimp only [lyapG2, lyapG3] at hm2 hg2_step hg3_step herr_eq h3_rew ⊢; linarith

private lemma hg1_K_bound {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ τ μ : ℝ} {a : ℕ → ℝ} {u₀ u : TotalVec d} {K : ℕ}
    (hp : ValidHyperparams β γ ρ) (hg : BlockStronglyConvexReg lam gBlock μ)
    (hStep : CompleteStepSizeCond β γ ρ τ μ (a 0)
      (fun j ↦ localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      (fun j ↦ localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1))) a) (hK : 1 ≤ K) :
    lyapG1 lam F gBlock β ρ μ u₀ u a K ≤
      lyapG2 lam F gBlock β ρ μ u₀ u a K / 2 + lyapG3 lam F gBlock β γ ρ μ u₀ a K +
        (3 / 8) * lyapQ lam F gBlock β ρ μ u₀ a ((K : ℤ) - 1) := by
  have hlam := hg.posDiag; have hμ := hg.mu_nonneg; have ha := hStep.a_pos
  have hβ := hp.beta_pos; have h1β := hp.one_sub_beta_pos
  set M := concatDiag lam; set θ := aducaTheta ρ β μ a
  set uIt := aducaU lam F gBlock β ρ μ u₀ a; set vIt := aducaV lam F gBlock β ρ μ u₀ a
  set fT := aducaFtilde lam F gBlock β ρ μ u₀ a
  have hK_sub : ((K : ℤ) - 1) = ((K - 1 : ℕ) : ℤ) := by omega
  set θK := θ K; set ωK1 := aducaOmega ρ β μ (a (K - 1))
  have hθK : 0 < θK := aducaTheta_pos hp hμ ha K
  have hωK1 : 0 < ωK1 := aducaOmega_pos hp hμ (ha (K - 1))
  have hθ_rel := aducaTheta_pred_mul_omega hp hμ ha hK
  set dK := F (uIt K) - fT K
  set nD := Matrix.weightedNorm M (uIt K - uIt (K - 1))
  set hatLK := localLipHatL lam F (uIt K) (uIt (K - 1))
  set nV := Matrix.weightedNorm M (u - vIt (K + 1))
  set nW := Matrix.weightedNorm M (uIt (K + 1) - vIt K)
  have hdK_norm : Matrix.weightedNorm (concatDiagInv lam) dK = hatLK * nD := by
    dsimp only [dK, fT, hatLK, nD, M]
    rw [aducaFtilde_of_pos _ _ _ _ _ _ _ _ hK, weightedNorm_op_sub_delayed_eq_localLipHatL hlam]
  have hcs1 : ⟪dK, uIt (K + 1) - vIt (K + 1)⟫_ℝ ≤ hatLK * nD * (β * nW) := by
    have h := inner_le_weightedNorm_concatDiagInv_mul hlam dK (uIt (K + 1) - vIt (K + 1))
    have huv : uIt (K + 1) - vIt (K + 1) = β • (uIt (K + 1) - vIt K) := by
      dsimp only [vIt]; rw [aducaV_succ]; module
    rw [huv, Matrix.weightedNorm_smul, abs_of_pos hβ] at h; rw [huv]; exact hdK_norm ▸ h
  have hcs2 : ⟪dK, vIt (K + 1) - u⟫_ℝ ≤ hatLK * nD * nV := by
    simpa only [← neg_sub u (vIt (K + 1)), Matrix.weightedNorm_neg, hdK_norm] using
      inner_le_weightedNorm_concatDiagInv_mul hlam dK (vIt (K + 1) - u)
  have hsplit_in : ⟪dK, uIt (K + 1) - u⟫_ℝ =
      ⟪dK, uIt (K + 1) - vIt (K + 1)⟫_ℝ + ⟪dK, vIt (K + 1) - u⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hη_pos : 0 < aducaEta β γ := aducaEta_pos hp
  have h1μK : 0 < 1 + μ * a K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hμ (ha K).le)
  set δ₁ := 2 * (1 - β) / (θK * (1 + μ * a K))
  set δ₂ := 1 / (aducaEta β γ ^ 2 * θK)
  have hδ₁ : 0 < δ₁ := div_pos (mul_pos two_pos h1β) (mul_pos hθK h1μK)
  have hδ₂ : 0 < δ₂ := div_pos zero_lt_one (mul_pos (sq_pos_of_pos hη_pos) hθK)
  have hY1 := real_young_prod (a := θK * a K * hatLK) (b := nD) (c := nV) hδ₁
  have hY2 := real_young_prod (a := θK * a K * hatLK) (b := nD) (c := β * nW) hδ₂
  have hcomb : θK * a K * ⟪dK, uIt (K + 1) - u⟫_ℝ ≤
      ((θK * a K * hatLK) ^ 2 * (δ₁ + δ₂) / 2) * nD ^ 2 +
        (1 / (2 * δ₁)) * nV ^ 2 + (1 / (2 * δ₂)) * (β * nW) ^ 2 := by
    have hcs_tot := mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2)
      (mul_nonneg hθK.le (ha K).le)
    rw [hsplit_in]
    linarith [show θK * a K * (hatLK * nD * (β * nW) + hatLK * nD * nV) =
      (θK * a K * hatLK) * (nD * (β * nW)) + (θK * a K * hatLK) * (nD * nV) by ring]
  set cK1 := aducaCoeffC ρ β μ (a 0) a ((K : ℤ) - 1)
  have hqK_eq : lyapQ lam F gBlock β ρ μ u₀ a ((K : ℤ) - 1) = cK1 * nD ^ 2 := by
    dsimp only [lyapQ, cK1, nD, uIt, M]
    rw [hK_sub, show ((K - 1 : ℕ) : ℤ) + 1 = (K : ℤ) by omega, aducaUAt_natCast,
      aducaUAt_natCast]
  have hcoeff_q : ((θK * a K * hatLK) ^ 2 * (δ₁ + δ₂) / 2) * nD ^ 2 ≤
      (3 / 8) * (cK1 * nD ^ 2) := by
    have hcK1_eq : cK1 = θ (K - 1) * aducaPhi β μ (a 0) a (K - 1) ^ 2 := by
      dsimp only [cK1, θ]; rw [hK_sub]
      exact aducaCoeffC_natCast_eq_theta_mul_phi_sq hp hμ (ha 0) ha (K - 1)
    have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hStep.tau_lt_one.le
    have hsq_lip := pow_le_pow_left₀ (mul_nonneg (ha K).le (localLipHatL_nonneg _ _ _ _))
      (hStep.lip_hatL K hK) 2
    have hrad_sq : (Real.sqrt ((1 - τ) * ωK1) / Real.sqrt 2) ^ 2 = (1 - τ) * ωK1 / 2 := by
      rw [div_pow, Real.sq_sqrt (mul_nonneg h1τ hωK1.le),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq_bound : (θK * a K * hatLK) ^ 2 ≤ (1 - τ) / 8 * aducaEta β γ ^ 2 * θK * cK1 := by
      have h1 : (θK * a K * hatLK) ^ 2 ≤ θK ^ 2 * ((aducaEta β γ / 2) *
          (Real.sqrt ((1 - τ) * ωK1) / Real.sqrt 2) * aducaPhi β μ (a 0) a (K - 1)) ^ 2 := by
        rw [mul_assoc θK, mul_pow]; exact mul_le_mul_of_nonneg_left hsq_lip (sq_nonneg θK)
      have h2 : θK ^ 2 * ((aducaEta β γ / 2) * (Real.sqrt ((1 - τ) * ωK1) / Real.sqrt 2) *
          aducaPhi β μ (a 0) a (K - 1)) ^ 2 = (1 - τ) / 8 * aducaEta β γ ^ 2 * θK * cK1 := by
        rw [mul_pow, mul_pow, hrad_sq, hcK1_eq]
        dsimp only [θ]
        rw [← hθ_rel]; ring
      exact h1.trans_eq h2
    have hη_le1 : aducaEta β γ ^ 2 ≤ 1 := by
      have hlt := (aducaEta_lt_one hp).le; rw [sq, ← one_mul (1 : ℝ)]
      exact mul_le_mul hlt hlt hη_pos.le zero_le_one
    have hdiv_le1 : 2 * (1 - β) * aducaEta β γ ^ 2 / (1 + μ * a K) ≤ 1 := by
      rw [div_le_one h1μK]
      exact le_trans (mul_le_mul (by linarith [hp.one_half_lt_beta]) hη_le1
        (sq_nonneg _) zero_le_one) (by linarith [mul_nonneg hμ (ha K).le])
    have h3 : θK * (δ₁ + δ₂) * aducaEta β γ ^ 2 ≤ 3 := by
      have hδ_id : θK * (δ₁ + δ₂) * aducaEta β γ ^ 2 =
          2 * (1 - β) * aducaEta β γ ^ 2 / (1 + μ * a K) + 1 := by
        dsimp only [δ₁, δ₂]; field_simp [hθK.ne', hη_pos.ne', h1μK.ne']
      linarith
    have hcK1_nn : 0 ≤ cK1 := by
      dsimp only [cK1]; rw [hK_sub]; exact (aducaCoeffC_pos hp hμ (ha 0) ha (K - 1)).le
    have hprod : (1 - τ) * (θK * (δ₁ + δ₂) * aducaEta β γ ^ 2) ≤ 3 := by
      have := mul_le_mul (by linarith [hStep.tau_pos] : 1 - τ ≤ 1) h3
        (mul_nonneg (mul_nonneg hθK.le (add_pos hδ₁ hδ₂).le) (sq_nonneg _)) zero_le_one
      linarith
    have hmul_c : (θK * a K * hatLK) ^ 2 * (δ₁ + δ₂) / 2 ≤ (3 / 8) * cK1 := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq_bound (add_pos hδ₁ hδ₂).le) zero_le_two
      rw [show ((1 - τ) / 8 * aducaEta β γ ^ 2 * θK * cK1) * (δ₁ + δ₂) / 2 =
        ((1 - τ) * (θK * (δ₁ + δ₂) * aducaEta β γ ^ 2)) * (cK1 / 16) by ring] at h1
      linarith [mul_le_mul_of_nonneg_right hprod
        (div_nonneg hcK1_nn (by norm_num : (0 : ℝ) ≤ 16))]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul_c (sq_nonneg nD)
  have hV_eq : (1 / (2 * δ₁)) * nV ^ 2 = lyapG2 lam F gBlock β ρ μ u₀ u a K / 2 := by
    dsimp only [lyapG2, δ₁, nV, θK, θ, vIt, M]; field_simp [h1β.ne', hθK.ne', h1μK.ne']
  have hW_eq : (1 / (2 * δ₂)) * (β * nW) ^ 2 = lyapG3 lam F gBlock β γ ρ μ u₀ a K := by
    dsimp only [lyapG3, δ₂, nW, θK, θ, uIt, vIt, M]; field_simp [hη_pos.ne', hθK.ne']
  dsimp only [lyapG1]; rw [hqK_eq]; linarith

private lemma hg2_0_bound {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ μ : ℝ} {a : ℕ → ℝ} {u₀ u : TotalVec d}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (ha₀ : 0 < a 0)
    (hM_psd : (concatDiag lam).PosSemidef) :
    ((1 / (2 * (1 - β))) * (aducaTheta ρ β μ a 0 * (1 + μ * a 0) *
        Matrix.weightedNorm (concatDiag lam) (u - aducaV lam F gBlock β ρ μ u₀ a 1) ^ 2)) ≤
      ((1 + μ * a 0) / (2 * β * (1 - β))) * Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 +
        ((1 + μ * a 0) / 2) *
          Matrix.weightedNorm (concatDiag lam) (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) ^ 2 := by
  have hβ := hp.beta_pos; have h1β := hp.one_sub_beta_pos
  set M := concatDiag lam; set u₁ := aducaU lam F gBlock β ρ μ u₀ a 1
  have hv1 : u - aducaV lam F gBlock β ρ μ u₀ a 1 =
      β • ((1 / β) • (u - u₀)) + (1 - β) • (u₀ - u₁) := by
    rw [aducaV_succ, aducaV_zero, smul_smul, mul_one_div_cancel hβ.ne', one_smul]; module
  have haff := weightedNorm_sq_affine_comb hM_psd ((1 / β) • (u - u₀)) (u₀ - u₁) β
  rw [← hv1, Matrix.weightedNorm_smul, abs_of_pos (div_pos zero_lt_one hβ), mul_pow,
    ← neg_sub u₁ u₀, Matrix.weightedNorm_neg] at haff
  have hdrop : 0 ≤ β * (1 - β) * Matrix.weightedNorm M ((1 / β) • (u - u₀) - -(u₁ - u₀)) ^ 2 := by
    have := sq_nonneg (Matrix.weightedNorm M ((1 / β) • (u - u₀) - -(u₁ - u₀))); positivity
  have halg : β * ((1 / β) ^ 2 * Matrix.weightedNorm M (u - u₀) ^ 2) +
      (1 - β) * Matrix.weightedNorm M (u₁ - u₀) ^ 2 =
      (1 / β) * Matrix.weightedNorm M (u - u₀) ^ 2 +
        (1 - β) * Matrix.weightedNorm M (u₁ - u₀) ^ 2 := by field_simp [hβ.ne']
  have hle_norm : Matrix.weightedNorm M (u - aducaV lam F gBlock β ρ μ u₀ a 1) ^ 2 ≤
      (1 / β) * Matrix.weightedNorm M (u - u₀) ^ 2 +
        (1 - β) * Matrix.weightedNorm M (u₁ - u₀) ^ 2 := by linarith
  have hcoeff : 0 ≤ (1 / (2 * (1 - β))) * (1 + μ * a 0) := by
    have := ha₀.le; positivity
  have hcancel := mul_le_mul_of_nonneg_left hle_norm hcoeff
  have hfac : (1 / (2 * (1 - β))) * (1 + μ * a 0) *
        ((1 / β) * Matrix.weightedNorm M (u - u₀) ^ 2 +
          (1 - β) * Matrix.weightedNorm M (u₁ - u₀) ^ 2) =
      ((1 + μ * a 0) / (2 * β * (1 - β))) * Matrix.weightedNorm M (u - u₀) ^ 2 +
        ((1 + μ * a 0) / 2) * Matrix.weightedNorm M (u₁ - u₀) ^ 2 := by
    field_simp [hβ.ne', h1β.ne']
  rw [aducaTheta_zero, one_mul]; linarith

/-- Repaired telescoping merit sum bound (`(4.19)`, `main.tex:1093-1123`) for all $K \ge 1$ and
$\mathbf{u} \in \mathrm{dom}(g)$, retaining the non-vanishing initial boundary contribution
$\frac{1 + \beta \mu a_0}{2 \beta} \|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$
and affine-combination factor $\frac{1 + \mu a_0}{2 \beta (1 - \beta)}$. -/
theorem sum_theta_merit_le {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ τ μ : ℝ} {a : ℕ → ℝ} {u₀ u : TotalVec d} {K : ℕ}
    (hp : ValidHyperparams β γ ρ) (hg : BlockStronglyConvexReg lam gBlock μ)
    (hStep : CompleteStepSizeCond β γ ρ τ μ (a 0)
      (fun j ↦ localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      (fun j ↦ localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      a)
    (hK : 1 ≤ K) (hu : blockSumEReal gBlock u ≠ ⊤) :
    ∑ k ∈ Finset.Icc 1 K,
        aducaTheta ρ β μ a k * meritFunc F (blockSumEReal gBlock) (a k)
          (aducaU lam F gBlock β ρ μ u₀ a k) u +
      (aducaTheta ρ β μ a K * (1 + μ * a K) / (4 * (1 - β))) *
        Matrix.weightedNorm (concatDiag lam)
          (u - aducaV lam F gBlock β ρ μ u₀ a (K + 1)) ^ 2 ≤
      ((1 + μ * a 0) / (2 * β * (1 - β))) *
          Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 +
        ((aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a 0 + (1 + β * μ * a 0) / β) / 2) *
          Matrix.weightedNorm (concatDiag lam)
            (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) ^ 2 := by
  have hlam := hg.posDiag; have hμ := hg.mu_nonneg; have ha := hStep.a_pos; have hβ := hp.beta_pos
  have hM_psd : (concatDiag lam).PosSemidef := (posDef_concatDiag hlam).posSemidef
  have hq_nn : ∀ j : ℤ, 0 ≤ lyapQ lam F gBlock β ρ μ u₀ a j := fun j ↦ by
    rcases lt_or_ge j 0 with hj | hj
    · simp [lyapQ, aducaCoeffC_of_lt_zero _ _ _ _ _ hj]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) := ⟨j.toNat, by omega⟩
      exact mul_nonneg (aducaCoeffC_pos hp hμ (ha 0) ha n).le (sq_nonneg _)
  have hstep : ∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β μ a k *
        meritFunc F (blockSumEReal gBlock) (a k) (aducaU lam F gBlock β ρ μ u₀ a k) u ≤
      ∑ k ∈ Finset.Icc 1 K,
        ((lyapG1 lam F gBlock β ρ μ u₀ u a k - lyapG1 lam F gBlock β ρ μ u₀ u a (k - 1)) -
          (lyapG2 lam F gBlock β ρ μ u₀ u a k - lyapG2 lam F gBlock β ρ μ u₀ u a (k - 1)) -
          (lyapG3 lam F gBlock β γ ρ μ u₀ a k - lyapG3 lam F gBlock β γ ρ μ u₀ a (k - 1)) +
          (lyapP4 lam F gBlock β ρ μ u₀ a k - lyapP4 lam F gBlock β ρ μ u₀ a (k - 1))) :=
    Finset.sum_le_sum fun k hk_mem ↦
      sum_theta_merit_step hp hg hStep (Finset.mem_Icc.mp hk_mem).1 hu
  have hs1 := sum_Icc_sub K (lyapG1 lam F gBlock β ρ μ u₀ u a)
  have hs2 := sum_Icc_sub K (lyapG2 lam F gBlock β ρ μ u₀ u a)
  have hs3 := sum_Icc_sub K (lyapG3 lam F gBlock β γ ρ μ u₀ a)
  have hs4 := sum_Icc_sub K (lyapP4 lam F gBlock β ρ μ u₀ a)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hstep hs1 hs2 hs3 hs4
  have hg1_0 : lyapG1 lam F gBlock β ρ μ u₀ u a 0 = 0 := by simp [lyapG1]
  have hg3_0 : lyapG3 lam F gBlock β γ ρ μ u₀ a 0 = (aducaEta β γ ^ 2 * β ^ 2 / 2) *
      Matrix.weightedNorm (concatDiag lam) (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) ^ 2 := by
    simp [lyapG3]
  have hP4_0 : -lyapP4 lam F gBlock β ρ μ u₀ a 0 =
      (1 / 2) * lyapQ lam F gBlock β ρ μ u₀ a 0 := by
    have hlt1 : (0 : ℤ) - 1 < 0 := by omega
    have hlt2 : (0 : ℤ) - 2 < 0 := by omega
    dsimp only [lyapP4, lyapQ]
    rw [Nat.cast_zero, aducaCoeffC_of_lt_zero _ _ _ _ _ hlt1,
      aducaCoeffC_of_lt_zero _ _ _ _ _ hlt2]; ring
  have hq0_eq : lyapQ lam F gBlock β ρ μ u₀ a 0 = (1 + β * μ * a 0) / β *
      Matrix.weightedNorm (concatDiag lam) (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) ^ 2 := by
    have hlt1 : (-1 : ℤ) < 0 := by omega
    dsimp only [lyapQ]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, aducaCoeffC_natCast, aducaTheta_zero, one_mul,
      Nat.cast_zero, zero_sub, stepAt_neg_of_lt_zero _ _ hlt1, zero_add,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, aducaUAt_natCast, aducaUAt_zero]
    congr 1; field_simp [(ha 0).ne', hβ.ne']; ring
  have hP4_K : lyapP4 lam F gBlock β ρ μ u₀ a K ≤
      -(3 / 8) * lyapQ lam F gBlock β ρ μ u₀ a ((K : ℤ) - 1) := by
    dsimp only [lyapP4]; linarith [hq_nn (K : ℤ), hq_nn ((K : ℤ) - 2)]
  have hg1_K := hg1_K_bound (u := u) hp hg hStep hK
  have hg2_0 : lyapG2 lam F gBlock β ρ μ u₀ u a 0 ≤
      ((1 + μ * a 0) / (2 * β * (1 - β))) * Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 +
        ((1 + μ * a 0) / 2) *
          Matrix.weightedNorm (concatDiag lam) (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) ^ 2 :=
    hg2_0_bound (F := F) (gBlock := gBlock) (ρ := ρ) (u₀ := u₀) (u := u) hp hμ (ha 0) hM_psd
  have hg2_K_eq : lyapG2 lam F gBlock β ρ μ u₀ u a K / 2 =
      (aducaTheta ρ β μ a K * (1 + μ * a K) / (4 * (1 - β))) *
        Matrix.weightedNorm (concatDiag lam)
          (u - aducaV lam F gBlock β ρ μ u₀ a (K + 1)) ^ 2 := by
    dsimp only [lyapG2]; field_simp [hp.one_sub_beta_pos.ne']; ring
  have hg3_K_nn : 0 ≤ lyapG3 lam F gBlock β γ ρ μ u₀ a K := by
    dsimp only [lyapG3]
    have := (aducaTheta_pos hp hμ ha K).le
    have := sq_nonneg (aducaEta β γ)
    have := sq_nonneg (Matrix.weightedNorm (concatDiag lam)
      (aducaU lam F gBlock β ρ μ u₀ a (K + 1) - aducaV lam F gBlock β ρ μ u₀ a K))
    positivity
  linarith

/-- **Repaired Theorem 4.4** (`main.tex:1084-1138`):
for any `K ≥ 1`, under `MonotoneSolvableVI`, `BlockStronglyConvexReg`, `LocalBlockLipschitzOp`,
`ValidHyperparams`, `CompleteStepSizeCond`, and `BacktrackStopCond` at initialization:
1. For all $\mathbf{u} \in \mathrm{dom}(g)$, $A_K \mathrm{Gap}(\hat{\mathbf{u}}_K; \mathbf{u}) +
   \frac{\theta_K (1 + \mu a_K)}{4(1 - \beta)}
   \|\mathbf{u} - \mathbf{v}_{K+1}\|_{\boldsymbol{\Lambda}}^2 \le \mathrm{aducaGapConst}$.
2. When $0 < L_1$, $a_0 \le \frac{1}{\sqrt{2} L_1} < \frac{1}{L_1}$ and $\mu a_0 \le \mu / L_1$.
3. Distance contraction at $\mathbf{u}^*$:
   $\theta_K \|\mathbf{u}^* - \mathbf{v}_{K+1}\|_{\boldsymbol{\Lambda}}^2 \le
   \mathrm{aducaDistConst}$. -/
theorem theorem_bound_gap {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ τ μ : ℝ} {a : ℕ → ℝ} {u₀ uStar : TotalVec d} {K : ℕ}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock μ) (hlip : LocalBlockLipschitzOp lam F)
    (hp : ValidHyperparams β γ ρ)
    (hStep : CompleteStepSizeCond β γ ρ τ μ (a 0)
      (fun j ↦ localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      (fun j ↦ localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      a)
    (hInit : BacktrackStopCond lam F gBlock u₀ (a 0)) (hK : 1 ≤ K) :
    (∀ u : TotalVec d, blockSumEReal gBlock u ≠ ⊤ →
      (∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β μ a k * a k) *
          gmviGap F (blockSumEReal gBlock)
            (ergodicAvg K (aducaTheta ρ β μ a) a (aducaU lam F gBlock β ρ μ u₀ a)) u +
        (aducaTheta ρ β μ a K * (1 + μ * a K) / (4 * (1 - β))) *
          Matrix.weightedNorm (concatDiag lam)
            (u - aducaV lam F gBlock β ρ μ u₀ a (K + 1)) ^ 2 ≤
        aducaGapConst β γ μ (a 0) lam u₀ uStar u) ∧
    (0 < localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a 1) u₀ →
      a 0 ≤ 1 / (Real.sqrt 2 * localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a 1) u₀) ∧
        a 0 < 1 / localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a 1) u₀ ∧
        μ * a 0 ≤ μ / localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a 1) u₀) ∧
    aducaTheta ρ β μ a K *
        Matrix.weightedNorm (concatDiag lam)
          (uStar - aducaV lam F gBlock β ρ μ u₀ a (K + 1)) ^ 2 ≤
      aducaDistConst β γ μ (a 0) lam u₀ uStar := by
  have ha := hStep.a_pos; have hμ := hg.mu_nonneg; have hβ := hp.beta_pos
  have h1β := hp.one_sub_beta_pos
  have hprop := isProper_blockSumEReal hg; have hconv := convex_epigraph_blockSumEReal hg
  have huSeq : ∀ k ∈ Finset.Icc 1 K,
      blockSumEReal gBlock (aducaU lam F gBlock β ρ μ u₀ a k) ≠ ⊤ := fun k hk_mem ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hn]; exact aducaU_ne_top hg ha n
  have hgap_bound : ∀ u : TotalVec d, blockSumEReal gBlock u ≠ ⊤ →
      (∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β μ a k * a k) *
          gmviGap F (blockSumEReal gBlock)
            (ergodicAvg K (aducaTheta ρ β μ a) a (aducaU lam F gBlock β ρ μ u₀ a)) u +
        (aducaTheta ρ β μ a K * (1 + μ * a K) / (4 * (1 - β))) *
          Matrix.weightedNorm (concatDiag lam)
            (u - aducaV lam F gBlock β ρ μ u₀ a (K + 1)) ^ 2 ≤
        aducaGapConst β γ μ (a 0) lam u₀ uStar u := fun u hu ↦ by
    have hsum := sum_theta_merit_le hp hg hStep hK hu
    have h1 := first_step_dist_sq_le (β := β) (ρ := ρ) hsol hg (ha 0) hInit
    have hfac_nn : 0 ≤ (aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a 0 +
        (1 + β * μ * a 0) / β) / 2 := by have := (ha 0).le; positivity
    have hinit_mul := mul_le_mul_of_nonneg_left h1 hfac_nn
    have hS_pos : 0 < ∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β μ a k * a k :=
      Finset.sum_pos (fun k _ ↦ mul_pos (aducaTheta_pos hp hμ ha k) (ha k))
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
    have hAk_gap := (le_div_iff₀ hS_pos).mp (gmviGap_ergodicAvg_le_merit hK (fun k _ ↦ ha k)
      (fun k _ ↦ aducaTheta_pos hp hμ ha k) huSeq hprop hconv hmono (u := u))
    rw [mul_comm] at hAk_gap
    rw [aducaGapConst_def]; linarith
  refine ⟨hgap_bound, ?_, ?_⟩
  · intro hL1
    have hstop :
        Real.sqrt 2 * a 0 * localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a 1) u₀ ≤ 1 := by
      simpa only [backtrackStopCond_iff, backtrackTrialL1_def, backtrackTrialU1_def,
        aducaU_one] using hInit
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : a 0 ≤ 1 / (Real.sqrt 2 *
        localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a 1) u₀) := by
      rw [le_div_iff₀ (mul_pos hs2 hL1)]; linarith
    have h2 : a 0 < 1 / localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a 1) u₀ := by
      rw [lt_div_iff₀ hL1]
      have h1_lt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hpos : 0 < a 0 * localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a 1) u₀ :=
        mul_pos (ha 0) hL1
      nlinarith
    exact ⟨h1, h2, by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2.le hμ⟩
  · have hF_cont : Continuous F := continuous_of_localBlockLipschitzOp hg.posDiag hlip
    have havg_dom : blockSumEReal gBlock
        (ergodicAvg K (aducaTheta ρ β μ a) a (aducaU lam F gBlock β ρ μ u₀ a)) ≠ ⊤ :=
      (ergodicAvg_ne_top hK (fun k _ ↦ ha k) (fun k _ ↦ aducaTheta_pos hp hμ ha k)
        huSeq hprop hconv).1
    have hgap_nn := gmviGap_nonneg_of_isGMVISolution hsol hprop hconv hF_cont havg_dom
    have hS_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β μ a k * a k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (aducaTheta_pos hp hμ ha k).le (ha k).le
    have hgap_prod_nn := mul_nonneg hS_nn hgap_nn
    have hsat := hgap_bound uStar (hsol.ne_top hprop)
    set V := Matrix.weightedNorm (concatDiag lam)
      (uStar - aducaV lam F gBlock β ρ μ u₀ a (K + 1)) ^ 2
    have h1μ : 1 ≤ 1 + μ * a K := by linarith [mul_nonneg hμ (ha K).le]
    have hV_nn : 0 ≤ V := sq_nonneg _
    have h1V := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1μ (aducaTheta_pos hp hμ ha K).le) hV_nn
    have hθK_le : aducaTheta ρ β μ a K * V ≤ aducaTheta ρ β μ a K * (1 + μ * a K) * V := by
      simpa only [mul_one] using h1V
    have hmul4 : aducaTheta ρ β μ a K * (1 + μ * a K) * V ≤
        4 * (1 - β) * aducaGapConst β γ μ (a 0) lam u₀ uStar uStar := by
      rw [div_mul_eq_mul_div] at hsat
      linarith [(div_le_iff₀ (by positivity : 0 < 4 * (1 - β))).mp (by linarith :
        aducaTheta ρ β μ a K * (1 + μ * a K) * V / (4 * (1 - β)) ≤
          aducaGapConst β γ μ (a 0) lam u₀ uStar uStar)]
    have hconst_eq : 4 * (1 - β) * aducaGapConst β γ μ (a 0) lam u₀ uStar uStar =
        aducaDistConst β γ μ (a 0) lam u₀ uStar := by
      rw [aducaGapConst_def, aducaDistConst_def]; ring
    linarith

/-- Specialization of repaired Theorem 4.4 (`theorem_bound_gap`) to the fully online adaptive
`ADUCA` sequences `aducaOnlineA`, `aducaOnlineU`, and `aducaOnlineV`. -/
theorem theorem_bound_gap_online {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ μ a₀ : ℝ} {u₀ uStar : TotalVec d} {K : ℕ}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock μ) (hlip : LocalBlockLipschitzOp lam F)
    (hp : ValidHyperparams β γ ρ) (ha₀ : 0 < a₀)
    (hInit : BacktrackStopCond lam F gBlock u₀ a₀) (hK : 1 ≤ K) :
    let aSeq := aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀
    let uSeq := aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀
    let vSeq := aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀
    (∀ u : TotalVec d, blockSumEReal gBlock u ≠ ⊤ →
      (∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β μ aSeq k * aSeq k) *
          gmviGap F (blockSumEReal gBlock)
            (ergodicAvg K (aducaTheta ρ β μ aSeq) aSeq uSeq) u +
        (aducaTheta ρ β μ aSeq K * (1 + μ * aSeq K) / (4 * (1 - β))) *
          Matrix.weightedNorm (concatDiag lam) (u - vSeq (K + 1)) ^ 2 ≤
        aducaGapConst β γ μ a₀ lam u₀ uStar u) ∧
    aducaTheta ρ β μ aSeq K *
        Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ^ 2 ≤
      aducaDistConst β γ μ a₀ lam u₀ uStar := by
  dsimp only
  set aSeq := aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀
  have ha0 : aSeq 0 = a₀ := aducaOnlineA_zero lam F gBlock β γ ρ μ u₀ a₀
  have hStep := completeStepSizeCond_aducaOnlineA lam F gBlock hp hg.mu_nonneg μ u₀ ha₀
  have hu_eq : aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ = aducaU lam F gBlock β ρ μ u₀ aSeq :=
    funext fun k ↦ aducaOnlineU_eq_aducaU lam F gBlock β γ ρ μ u₀ a₀ k
  have hv_eq : aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀ = aducaV lam F gBlock β ρ μ u₀ aSeq :=
    funext fun k ↦ aducaOnlineV_eq_aducaV lam F gBlock β γ ρ μ u₀ a₀ k
  have hInit' : BacktrackStopCond lam F gBlock u₀ (aSeq 0) := by rwa [ha0]
  have hStep' : CompleteStepSizeCond β γ ρ (aducaTau β γ ρ) μ (aSeq 0)
      (fun j ↦ localLipL lam F (aducaU lam F gBlock β ρ μ u₀ aSeq j)
        (aducaU lam F gBlock β ρ μ u₀ aSeq (j - 1)))
      (fun j ↦ localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ aSeq j)
        (aducaU lam F gBlock β ρ μ u₀ aSeq (j - 1))) aSeq := by
    rw [ha0]; simpa only [← hu_eq] using hStep
  have hmain := theorem_bound_gap hmono hsol hg hlip hp hStep' hInit' hK
  rw [← hu_eq, ← hv_eq, ha0] at hmain; exact ⟨hmain.1, hmain.2.2⟩

end BoundGap

end Papers.arxiv_2603_29128

end
