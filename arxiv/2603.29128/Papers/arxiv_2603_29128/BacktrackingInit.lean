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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2603_29128.AdaptiveStepSize

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Global Lipschitz Bounds, Backtracking Initialization, and AM–GM Step-Size Bound

Formalization of Section 5.1 and Claim 5.2 of `arXiv:2603.29128v1`: global dual Mahalanobis
Lipschitz bounds on $\mathbf{F}$ and $\widetilde{\mathbf{F}}$, asymptotic step-size scale
$s_\infty$, Algorithm 2 (backtracking initialization) and Lemma 5.1, and Claim 5.2 (AM–GM lower
bound on $a_k + a_{k-2}$).

## Main declarations

- `Papers.arxiv_2603_29128.GlobalDualLipschitz`,
  `Papers.arxiv_2603_29128.GlobalDualLipschitz.localLipL_le`,
  `Papers.arxiv_2603_29128.GlobalDualLipschitz.localLipHatL_le`,
  `Papers.arxiv_2603_29128.GlobalDualLipschitz.localBlockLipschitzOp`: global dual Mahalanobis
  Lipschitz bounds on $\mathbf{F}$ and $\widetilde{\mathbf{F}}$ and implication of Assumption 2.3.
- `Papers.arxiv_2603_29128.aducaStepInf`, `Papers.arxiv_2603_29128.aducaStepInf_pos`,
  `Papers.arxiv_2603_29128.aducaStepScale_ge_stepInf`: asymptotic step-size scale $s_\infty$,
  comparison with $1 / (L + \widehat{L})$, and branch dichotomy for `aducaGlobalStepRule`.
- `Papers.arxiv_2603_29128.backtrackTrialU1`, `Papers.arxiv_2603_29128.backtrackTrialL1`,
  `Papers.arxiv_2603_29128.BacktrackStopCond`, `Papers.arxiv_2603_29128.backtrackStartStep`,
  `Papers.arxiv_2603_29128.backtrackCandidate`, `Papers.arxiv_2603_29128.backtrackHalvingCount`,
  `Papers.arxiv_2603_29128.backtrackOutputStep`, `Papers.arxiv_2603_29128.backtrackRepeatIters`,
  `Papers.arxiv_2603_29128.lemma_robust_initialization`,
  `Papers.arxiv_2603_29128.lemma_robust_initialization_of_globalDualLipschitz`: Algorithm 2 and
  Lemma 5.1.
- `Papers.arxiv_2603_29128.claim_am_gm`: Claim 5.2 (AM–GM lower bound on $a_k + a_{k-2}$).

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- Section 5, `Eq. (5.3)`
  (`main.tex:1148-1165`): `GlobalDualLipschitz`, `aducaStepInf`, `aducaStepInf_ge_div_add`,
  `aducaStepInf_le_div_add`, `aducaStepScale_ge_stepInf`.
- Algorithm 2, Lemma 5.1 (`main.tex:1167-1255`):
  `BacktrackStopCond`, `backtrackHalvingCount`, `backtrackOutputStep`, `backtrackRepeatIters`,
  `lemma_robust_initialization`, `lemma_robust_initialization_of_globalDualLipschitz`.
- Claim 5.2 (`main.tex:1263-1268`): `claim_am_gm`.

## Formalization Notes

See `README.md#formalization-notes` for the off-by-one repeat-loop body count in Lemma 5.1
(`backtrackHalvingCount` $\le \lceil \log_2(s_{\mathrm{pr}} / s_\infty) \rceil$ vs. repeat-loop
body executions $N_{\mathrm{bt}} = t + 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Global Dual Mahalanobis Lipschitz Bounds -/

/-- Global dual Mahalanobis Lipschitz bounds (Section 5, `main.tex:1148, 1161-1165`):
$L > 0$ and $\widehat{L} > 0$ bound the full-operator and delayed-cyclic operator differences
globally in $\|\cdot\|_{\boldsymbol{\Lambda}^{-1}}$ against $\|\cdot\|_{\boldsymbol{\Lambda}}$. -/
structure GlobalDualLipschitz {m : ℕ} {d : Fin m → ℕ}
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d) (L hatL : ℝ) : Prop where
  /-- Strict positivity $0 < L$ of the full-operator Lipschitz constant. -/
  L_pos : 0 < L
  /-- Strict positivity $0 < \widehat{L}$ of the delayed-cyclic Lipschitz constant. -/
  hatL_pos : 0 < hatL
  /-- Global full-operator Lipschitz bound $\|\mathbf{F}(\mathbf{u}) -
  \mathbf{F}(\mathbf{v})\|_{\boldsymbol{\Lambda}^{-1}} \le L \|\mathbf{u} -
  \mathbf{v}\|_{\boldsymbol{\Lambda}}$. -/
  lip_full : ∀ u v : TotalVec d,
    Matrix.weightedNorm (concatDiagInv lam) (F u - F v) ≤
      L * Matrix.weightedNorm (concatDiag lam) (u - v)
  /-- Global delayed-cyclic Lipschitz bound $\|\mathbf{F}(\mathbf{u}) -
  \widetilde{\mathbf{F}}(\mathbf{u}, \mathbf{v})\|_{\boldsymbol{\Lambda}^{-1}} \le \widehat{L}
  \|\mathbf{u} - \mathbf{v}\|_{\boldsymbol{\Lambda}}$. -/
  lip_delayed : ∀ u v : TotalVec d,
    Matrix.weightedNorm (concatDiagInv lam) (F u - delayedCyclicOp F u v) ≤
      hatL * Matrix.weightedNorm (concatDiag lam) (u - v)

/-- Under `GlobalDualLipschitz`, every local ratio `localLipL lam F u v` is at most $L$. -/
theorem GlobalDualLipschitz.localLipL_le {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d} {L hatL : ℝ}
    (hG : GlobalDualLipschitz lam F L hatL) (u v : TotalVec d) :
    localLipL lam F u v ≤ L := by
  rw [localLipL_def]
  rcases eq_or_lt_of_le (Matrix.weightedNorm_nonneg (concatDiag lam) (u - v)) with h0 | hpos
  · rw [← h0, div_zero]; exact hG.L_pos.le
  · exact (div_le_iff₀ hpos).mpr (hG.lip_full u v)

/-- Under `GlobalDualLipschitz`, every local delayed ratio `localLipHatL lam F u v` is at most
$\widehat{L}$. -/
theorem GlobalDualLipschitz.localLipHatL_le {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d} {L hatL : ℝ}
    (hG : GlobalDualLipschitz lam F L hatL) (u v : TotalVec d) :
    localLipHatL lam F u v ≤ hatL := by
  rw [localLipHatL_def]
  rcases eq_or_lt_of_le (Matrix.weightedNorm_nonneg (concatDiag lam) (u - v)) with h0 | hpos
  · rw [← h0, div_zero]; exact hG.hatL_pos.le
  · exact (div_le_iff₀ hpos).mpr (hG.lip_delayed u v)

/-- Global dual Lipschitz continuity implies the standing local block-wise Lipschitz assumption
`LocalBlockLipschitzOp lam F`. -/
theorem GlobalDualLipschitz.localBlockLipschitzOp {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d} {L hatL : ℝ}
    (hlam : IsPosBlockDiag lam) (hG : GlobalDualLipschitz lam F L hatL) :
    LocalBlockLipschitzOp lam F := by
  rw [localBlockLipschitzOp_def]
  intro C _
  have hpsd_lam : (concatDiag lam).PosSemidef := (posDef_concatDiag hlam).posSemidef
  have hpsd : ((L ^ 2) • concatDiag lam).PosSemidef := hpsd_lam.smul (sq_nonneg L)
  refine ⟨fun _ ↦ (L ^ 2) • concatDiag lam, fun _ ↦ hpsd, fun i u _ v _ ↦ ?_⟩
  have hsingle :
      Matrix.weightedNorm (blockDiagInv lam i) (blockOp F i u - blockOp F i v) ^ 2 ≤
        Matrix.weightedNorm (concatDiagInv lam) (F u - F v) ^ 2 := by
    rw [weightedNorm_concatDiagInv_sq hlam]
    have hbl : blockOp F i u - blockOp F i v = blockExtract (F u - F v) i := by
      rw [blockExtract_sub, blockOp_def, blockOp_def]
    rw [hbl]
    exact Finset.single_le_sum
      (f := fun j : Fin m ↦
        Matrix.weightedNorm (blockDiagInv lam j) (blockExtract (F u - F v) j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hfull_sq :
      Matrix.weightedNorm (concatDiagInv lam) (F u - F v) ^ 2 ≤
        (L * Matrix.weightedNorm (concatDiag lam) (u - v)) ^ 2 :=
    pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (hG.lip_full u v) 2
  have hsmul_sq :
      (L * Matrix.weightedNorm (concatDiag lam) (u - v)) ^ 2 =
        Matrix.weightedNorm ((L ^ 2) • concatDiag lam) (u - v) ^ 2 := by
    rw [mul_pow, Matrix.weightedNorm_sq_of_posSemidef hpsd_lam,
      Matrix.weightedNorm_sq_of_posSemidef hpsd, map_smul, LinearMap.smul_apply,
      real_inner_smul_right]
  have hcomb :
      Matrix.weightedNorm (blockDiagInv lam i) (blockOp F i u - blockOp F i v) ^ 2 ≤
        Matrix.weightedNorm ((L ^ 2) • concatDiag lam) (u - v) ^ 2 :=
    hsingle.trans (hfull_sq.trans hsmul_sq.le)
  nlinarith [Matrix.weightedNorm_nonneg (blockDiagInv lam i) (blockOp F i u - blockOp F i v),
    Matrix.weightedNorm_nonneg ((L ^ 2) • concatDiag lam) (u - v)]

/-! ### Global Step-Size Scale Constants `(5.2)`–`(5.3)` -/

/-- Asymptotic global step-size scale $s_\infty := \min\{C / L, \widehat{C} / \widehat{L}\}$
(`Eq. (5.3)`, `main.tex:1164`). -/
def aducaStepInf (β γ ρ L hatL : ℝ) : ℝ :=
  min (aducaConstC β γ ρ / L) (aducaConstChat β γ ρ / hatL)

theorem aducaStepInf_def (β γ ρ L hatL : ℝ) :
    aducaStepInf β γ ρ L hatL =
      min (aducaConstC β γ ρ / L) (aducaConstChat β γ ρ / hatL) := by rfl

/-- Positivity $0 < s_\infty$ for valid hyperparameters and positive global Lipschitz bounds
$L, \widehat{L} > 0$. -/
theorem aducaStepInf_pos {β γ ρ L hatL : ℝ} (hp : ValidHyperparams β γ ρ)
    (hL : 0 < L) (hhatL : 0 < hatL) :
    0 < aducaStepInf β γ ρ L hatL :=
  lt_min (div_pos (aducaConstC_pos hp) hL) (div_pos (aducaConstChat_pos hp) hhatL)

/-- Monotonicity/antitonicity of `aducaStepInf` in the Lipschitz upper bounds: if $0 < L_1 \le L_2$
and $0 < \widehat{L}_1 \le \widehat{L}_2$, then $s_\infty(L_2, \widehat{L}_2) \le s_\infty(L_1,
\widehat{L}_1)$. -/
theorem aducaStepInf_anti {β γ ρ L₁ L₂ hatL₁ hatL₂ : ℝ} (hp : ValidHyperparams β γ ρ)
    (hL1 : 0 < L₁) (hL : L₁ ≤ L₂) (hhatL1 : 0 < hatL₁) (hhatL : hatL₁ ≤ hatL₂) :
    aducaStepInf β γ ρ L₂ hatL₂ ≤ aducaStepInf β γ ρ L₁ hatL₁ :=
  min_le_min
    (div_le_div_of_nonneg_left (aducaConstC_pos hp).le hL1 hL)
    (div_le_div_of_nonneg_left (aducaConstChat_pos hp).le hhatL1 hhatL)

/-- Lower comparison $s_\infty \ge \frac{\min\{C, \widehat{C}\}}{L + \widehat{L}}$ witnessing
$s_\infty = \Theta(1 / (L + \widehat{L}))$ (`Eq. (5.3)`, `main.tex:1164`). -/
theorem aducaStepInf_ge_div_add {β γ ρ L hatL : ℝ} (hp : ValidHyperparams β γ ρ)
    (hL : 0 < L) (hhatL : 0 < hatL) :
    min (aducaConstC β γ ρ) (aducaConstChat β γ ρ) / (L + hatL) ≤
      aducaStepInf β γ ρ L hatL := by
  have hm : 0 ≤ min (aducaConstC β γ ρ) (aducaConstChat β γ ρ) :=
    le_min (aducaConstC_pos hp).le (aducaConstChat_pos hp).le
  refine le_min ?_ ?_
  · exact le_trans (div_le_div_of_nonneg_left hm hL (by linarith))
      (div_le_div_of_nonneg_right (min_le_left _ _) hL.le)
  · exact le_trans (div_le_div_of_nonneg_left hm hhatL (by linarith))
      (div_le_div_of_nonneg_right (min_le_right _ _) hhatL.le)

/-- Upper comparison $s_\infty \le \frac{2 \max\{C, \widehat{C}\}}{L + \widehat{L}}$ witnessing
$s_\infty = \Theta(1 / (L + \widehat{L}))$ (`Eq. (5.3)`, `main.tex:1164`). -/
theorem aducaStepInf_le_div_add {β γ ρ L hatL : ℝ} (hp : ValidHyperparams β γ ρ)
    (hL : 0 < L) (hhatL : 0 < hatL) :
    aducaStepInf β γ ρ L hatL ≤
      2 * max (aducaConstC β γ ρ) (aducaConstChat β γ ρ) / (L + hatL) := by
  set M := max (aducaConstC β γ ρ) (aducaConstChat β γ ρ)
  have hM : 0 ≤ M := le_trans (aducaConstC_pos hp).le (le_max_left _ _)
  by_cases hcmp : L ≤ hatL
  · refine le_trans (min_le_right _ _) ?_
    calc aducaConstChat β γ ρ / hatL
        ≤ M / hatL := div_le_div_of_nonneg_right (le_max_right _ _) hhatL.le
      _ = 2 * M / (2 * hatL) := by field_simp [hhatL.ne']
      _ ≤ 2 * M / (L + hatL) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  · refine le_trans (min_le_left _ _) ?_
    calc aducaConstC β γ ρ / L
        ≤ M / L := div_le_div_of_nonneg_right (le_max_left _ _) hL.le
      _ = 2 * M / (2 * L) := by field_simp [hL.ne']
      _ ≤ 2 * M / (L + hatL) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- Lower bound and branch dichotomy for `aducaGlobalStepRule` (`Eq. (5.1)`,
`main.tex:1151-1165`): when $0 < L_k \le L$ and $0 < \widehat{L}_k \le
\widehat{L}$, rule `(5.1)` equals $\min\{\rho_0 a_{k-1}, s_k \sqrt{a_{k-1} / a_{k-2}}\}$ with
$s_k \ge s_\infty$; and for all $0 \le L_k \le L$ and $0 \le \widehat{L}_k \le \widehat{L}$
(including $L_k = 0$ or $\widehat{L}_k = 0$), rule `(5.1)` either takes the geometric growth branch
$\rho_0 a_{k-1}$ or equals $s_k \sqrt{a_{k-1} / a_{k-2}}$ for some $s_k \ge s_\infty$. -/
theorem aducaStepScale_ge_stepInf {β γ ρ aPrev aPrev2 Lk hatLk L hatL : ℝ}
    (hp : ValidHyperparams β γ ρ) (hLk : Lk ≤ L) (hhatLk : hatLk ≤ hatL) :
    (0 < Lk ∧ 0 < hatLk →
      aducaGlobalStepRule β γ ρ aPrev aPrev2 Lk hatLk =
        min (aducaRhoZero β γ ρ * aPrev)
          (min (aducaConstC β γ ρ / Lk) (aducaConstChat β γ ρ / hatLk) *
            Real.sqrt (aPrev / aPrev2)) ∧
      aducaStepInf β γ ρ L hatL ≤
        min (aducaConstC β γ ρ / Lk) (aducaConstChat β γ ρ / hatLk)) ∧
    (aducaGlobalStepRule β γ ρ aPrev aPrev2 Lk hatLk = aducaRhoZero β γ ρ * aPrev ∨
      ∃ sk : ℝ, aducaStepInf β γ ρ L hatL ≤ sk ∧
        aducaGlobalStepRule β γ ρ aPrev aPrev2 Lk hatLk =
          sk * Real.sqrt (aPrev / aPrev2)) := by
  set r := Real.sqrt (aPrev / aPrev2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hC : 0 < aducaConstC β γ ρ := aducaConstC_pos hp
  have hChat : 0 < aducaConstChat β γ ρ := aducaConstChat_pos hp
  constructor
  · rintro ⟨hLk_pos, hhatLk_pos⟩
    refine ⟨?_, aducaStepInf_anti hp hLk_pos hLk hhatLk_pos hhatLk⟩
    rw [aducaGlobalStepRule_def, minDivInf_def, minDivInf_def]
    simp only [hLk_pos, hhatLk_pos, ↓reduceIte]
    rw [min_assoc]
    congr 1
    rw [mul_div_right_comm, mul_div_right_comm, ← min_mul_of_nonneg _ _ hr]
  · rw [aducaGlobalStepRule_def, minDivInf_def, minDivInf_def]
    by_cases hLk_pos : 0 < Lk <;> by_cases hhatLk_pos : 0 < hatLk
    · simp only [hLk_pos, hhatLk_pos, ↓reduceIte]
      rw [min_assoc]
      rcases min_choice (aducaRhoZero β γ ρ * aPrev)
          (min (aducaConstC β γ ρ * r / Lk) (aducaConstChat β γ ρ * r / hatLk)) with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ⟨min (aducaConstC β γ ρ / Lk) (aducaConstChat β γ ρ / hatLk),
          aducaStepInf_anti hp hLk_pos hLk hhatLk_pos hhatLk, ?_⟩
        rw [h2, mul_div_right_comm, mul_div_right_comm, ← min_mul_of_nonneg _ _ hr]
    · simp only [hLk_pos, hhatLk_pos, ↓reduceIte]
      rcases min_choice (aducaRhoZero β γ ρ * aPrev) (aducaConstC β γ ρ * r / Lk) with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ⟨aducaConstC β γ ρ / Lk,
          le_trans (min_le_left _ _) (div_le_div_of_nonneg_left hC.le hLk_pos hLk), ?_⟩
        rw [h2, mul_div_right_comm]
    · simp only [hLk_pos, hhatLk_pos, ↓reduceIte]
      rcases min_choice (aducaRhoZero β γ ρ * aPrev)
          (aducaConstChat β γ ρ * r / hatLk) with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ⟨aducaConstChat β γ ρ / hatLk,
          le_trans (min_le_right _ _) (div_le_div_of_nonneg_left hChat.le hhatLk_pos hhatLk), ?_⟩
        rw [h2, mul_div_right_comm]
    · simp [hLk_pos, hhatLk_pos]

/-! ### Algorithm 2 (Backtracking Initialization) and Lemma 5.1 -/

section BacktrackingInit

variable {m : ℕ} {d : Fin m → ℕ}

/-- Trial proximal iterate $\mathbf{u}_1(a) = \mathrm{argmin}_{\mathbf{u}} \{ a\langle \mathbf{F}(
\mathbf{u}_0), \mathbf{u} \rangle + a g(\mathbf{u}) + \frac{1}{2}\|\mathbf{u} -
\mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2 \}$ inside Algorithm 2 (`main.tex:1183`). -/
def backtrackTrialU1 (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (a : ℝ) : TotalVec d :=
  proxLinearStep (concatDiag lam) a (F u₀) (blockSumEReal gBlock) u₀

theorem backtrackTrialU1_def (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (a : ℝ) :
    backtrackTrialU1 lam F gBlock u₀ a =
      proxLinearStep (concatDiag lam) a (F u₀) (blockSumEReal gBlock) u₀ := by rfl

/-- Trial local Lipschitz ratio $L_1(a) = \frac{\|\mathbf{F}(\mathbf{u}_1(a)) -
\mathbf{F}(\mathbf{u}_0)\|_{\boldsymbol{\Lambda}^{-1}}}{\|\mathbf{u}_1(a) -
\mathbf{u}_0\|_{\boldsymbol{\Lambda}}}$ inside Algorithm 2 (`main.tex:1184`). -/
def backtrackTrialL1 (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (a : ℝ) : ℝ :=
  localLipL lam F (backtrackTrialU1 lam F gBlock u₀ a) u₀

theorem backtrackTrialL1_def (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (a : ℝ) :
    backtrackTrialL1 lam F gBlock u₀ a =
      localLipL lam F (backtrackTrialU1 lam F gBlock u₀ a) u₀ := by rfl

/-- Stopping condition $\sqrt{2} a L_1(a) \le 1$ (equivalently $a \le \frac{1}{\sqrt{2} L_1(a)}$
under $x / 0 = +\infty$) of the repeat-until loop in Algorithm 2 (`main.tex:1186`). -/
def BacktrackStopCond (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (a : ℝ) : Prop :=
  Real.sqrt 2 * a * backtrackTrialL1 lam F gBlock u₀ a ≤ 1

theorem backtrackStopCond_def (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (a : ℝ) :
    BacktrackStopCond lam F gBlock u₀ a =
      (Real.sqrt 2 * a * backtrackTrialL1 lam F gBlock u₀ a ≤ 1) := by rfl

@[simp, grind =]
theorem backtrackStopCond_iff {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {u₀ : TotalVec d} {a : ℝ} :
    BacktrackStopCond lam F gBlock u₀ a ↔
      Real.sqrt 2 * a * backtrackTrialL1 lam F gBlock u₀ a ≤ 1 := by rfl

/-- Pre-loop initial step size $s_{\mathrm{pr}} := \min\{C / L_{\mathrm{pr}}, \widehat{C} /
\widehat{L}_{\mathrm{pr}}\}$ in Algorithm 2 (Lemma 5.1, `main.tex:648, 1180, 1198`), using the
paper's convention $x / 0 = +\infty$ when one of $L_{\mathrm{pr}}$ or $\widehat{L}_{\mathrm{pr}}$
vanishes while $L_{\mathrm{pr}} + \widehat{L}_{\mathrm{pr}} > 0$. -/
def backtrackStartStep (β γ ρ Lpr hatLpr : ℝ) : ℝ :=
  if 0 < Lpr then
    if 0 < hatLpr then min (aducaConstC β γ ρ / Lpr) (aducaConstChat β γ ρ / hatLpr)
    else aducaConstC β γ ρ / Lpr
  else if 0 < hatLpr then aducaConstChat β γ ρ / hatLpr
  else 0

theorem backtrackStartStep_def (β γ ρ Lpr hatLpr : ℝ) :
    backtrackStartStep β γ ρ Lpr hatLpr =
      if 0 < Lpr then
        if 0 < hatLpr then min (aducaConstC β γ ρ / Lpr) (aducaConstChat β γ ρ / hatLpr)
        else aducaConstC β γ ρ / Lpr
      else if 0 < hatLpr then aducaConstChat β γ ρ / hatLpr
      else 0 := by rfl

/-- When both pre-loop ratios are positive, `backtrackStartStep` equals
$\min\{C / L_{\mathrm{pr}}, \widehat{C} / \widehat{L}_{\mathrm{pr}}\}$. -/
theorem backtrackStartStep_of_pos {β γ ρ Lpr hatLpr : ℝ}
    (hLpr : 0 < Lpr) (hhatLpr : 0 < hatLpr) :
    backtrackStartStep β γ ρ Lpr hatLpr =
      min (aducaConstC β γ ρ / Lpr) (aducaConstChat β γ ρ / hatLpr) := by
  simp only [backtrackStartStep_def, hLpr, hhatLpr, ↓reduceIte]

/-- Lower bound $s_\infty \le s_{\mathrm{pr}}$ under $L_{\mathrm{pr}} \le L$,
$\widehat{L}_{\mathrm{pr}} \le \widehat{L}$, and $L_{\mathrm{pr}} +
\widehat{L}_{\mathrm{pr}} > 0$ (`main.tex:648, 1192, 1200`). -/
theorem aducaStepInf_le_backtrackStartStep {β γ ρ Lpr hatLpr L hatL : ℝ}
    (hp : ValidHyperparams β γ ρ) (hLpr : Lpr ≤ L) (hhatLpr : hatLpr ≤ hatL)
    (hsum : 0 < Lpr + hatLpr) :
    aducaStepInf β γ ρ L hatL ≤ backtrackStartStep β γ ρ Lpr hatLpr := by
  rw [backtrackStartStep_def]
  by_cases h1 : 0 < Lpr
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 0 < hatLpr
    · simp only [h2, ↓reduceIte, ← aducaStepInf_def]
      exact aducaStepInf_anti hp h1 hLpr h2 hhatLpr
    · simp only [h2, ↓reduceIte, aducaStepInf_def]
      exact le_trans (min_le_left _ _)
        (div_le_div_of_nonneg_left (aducaConstC_pos hp).le h1 hLpr)
  · have h2 : 0 < hatLpr := by linarith
    simp only [h1, h2, ↓reduceIte, aducaStepInf_def]
    exact le_trans (min_le_right _ _)
      (div_le_div_of_nonneg_left (aducaConstChat_pos hp).le h2 hhatLpr)

/-- Halving candidate step size $a_t = s_{\mathrm{pr}} / 2^t$ after $t$ halving updates in
Algorithm 2 (`main.tex:1182, 1226`). -/
def backtrackCandidate (sPr : ℝ) (t : ℕ) : ℝ := sPr / (2 : ℝ) ^ t

theorem backtrackCandidate_def (sPr : ℝ) (t : ℕ) :
    backtrackCandidate sPr t = sPr / (2 : ℝ) ^ t := by rfl

@[simp]
theorem backtrackCandidate_zero (sPr : ℝ) : backtrackCandidate sPr 0 = sPr := by
  simp [backtrackCandidate_def]

/-- Positivity of `backtrackCandidate sPr t` when $s_{\mathrm{pr}} > 0$. -/
theorem backtrackCandidate_pos {sPr : ℝ} (hs : 0 < sPr) (t : ℕ) :
    0 < backtrackCandidate sPr t :=
  div_pos hs (by positivity)

/-- Every trial step size $0 < a \le s_\infty$ satisfies `BacktrackStopCond` whenever
$L_1(a) \le L$ (`main.tex:1232-1236`). -/
theorem backtrackStopCond_of_le_stepInf {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {F : TotalVec d → TotalVec d} {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {u₀ : TotalVec d} {β γ ρ L hatL a : ℝ} (hp : ValidHyperparams β γ ρ)
    (hL : 0 < L) (ha : 0 < a) (hle : a ≤ aducaStepInf β γ ρ L hatL)
    (hLip : backtrackTrialL1 lam F gBlock u₀ a ≤ L) :
    BacktrackStopCond lam F gBlock u₀ a := by
  rw [backtrackStopCond_iff]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have haL : a * backtrackTrialL1 lam F gBlock u₀ a ≤ aducaConstC β γ ρ := by
    calc a * backtrackTrialL1 lam F gBlock u₀ a
        ≤ a * L := mul_le_mul_of_nonneg_left hLip ha.le
      _ ≤ (aducaConstC β γ ρ / L) * L :=
          mul_le_mul_of_nonneg_right (le_trans hle (min_le_left _ _)) hL.le
      _ = aducaConstC β γ ρ := div_mul_cancel₀ _ hL.ne'
  calc Real.sqrt 2 * a * backtrackTrialL1 lam F gBlock u₀ a
      = Real.sqrt 2 * (a * backtrackTrialL1 lam F gBlock u₀ a) := by ring
    _ ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left (le_trans haL (aducaConstC_le_one_div_sqrt_two hp)) hs2.le
    _ = 1 := mul_one_div_cancel hs2.ne'

/-- Finite termination of backtracking halving within $\lceil \log_2(s_{\mathrm{pr}} / s_\infty)
\rceil$ halving steps (`main.tex:1224-1241`). -/
theorem exists_backtrack_halving {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {F : TotalVec d → TotalVec d} {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {u₀ : TotalVec d} {β γ ρ L hatL sPr : ℝ} (hp : ValidHyperparams β γ ρ)
    (hL : 0 < L) (hhatL : 0 < hatL) (hsPr : 0 < sPr)
    (hLip : ∀ a : ℝ, 0 < a → backtrackTrialL1 lam F gBlock u₀ a ≤ L) :
    ∃ t : ℕ, t ≤ ⌈Real.logb 2 (sPr / aducaStepInf β γ ρ L hatL)⌉₊ ∧
      BacktrackStopCond lam F gBlock u₀ (backtrackCandidate sPr t) := by
  set sInf := aducaStepInf β γ ρ L hatL
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  let tStar : ℕ := ⌈Real.logb 2 (sPr / sInf)⌉₊
  refine ⟨tStar, le_rfl, ?_⟩
  have hcand_pos : 0 < backtrackCandidate sPr tStar := backtrackCandidate_pos hsPr tStar
  refine backtrackStopCond_of_le_stepInf (hatL := hatL) hp hL hcand_pos ?_ (hLip _ hcand_pos)
  rw [backtrackCandidate_def, div_le_iff₀ (by positivity)]
  have hlog : Real.logb 2 (sPr / sInf) ≤ (tStar : ℝ) := Nat.le_ceil _
  have hrpow : sPr / sInf ≤ (2 : ℝ) ^ (tStar : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hsPr hsInf)).mp hlog
  rw [Real.rpow_natCast] at hrpow
  simpa only [mul_comm] using (div_le_iff₀ hsInf).mp hrpow


/-- Number of halving updates performed by Algorithm 2 before `BacktrackStopCond` first holds
(`0` if no halving index exists). -/
def backtrackHalvingCount (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (sPr : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, BacktrackStopCond lam F gBlock u₀ (backtrackCandidate sPr t) then
    Nat.find h
  else 0

/-- Minimality and stopping specification of `backtrackHalvingCount` when a valid halving step
exists. -/
theorem backtrackHalvingCount_spec {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {F : TotalVec d → TotalVec d} {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {u₀ : TotalVec d} {sPr : ℝ}
    (hex : ∃ t : ℕ, BacktrackStopCond lam F gBlock u₀ (backtrackCandidate sPr t)) :
    BacktrackStopCond lam F gBlock u₀
        (backtrackCandidate sPr (backtrackHalvingCount lam F gBlock u₀ sPr)) ∧
      (∀ k < backtrackHalvingCount lam F gBlock u₀ sPr,
        ¬ BacktrackStopCond lam F gBlock u₀ (backtrackCandidate sPr k)) ∧
      ∀ t : ℕ, BacktrackStopCond lam F gBlock u₀ (backtrackCandidate sPr t) →
        backtrackHalvingCount lam F gBlock u₀ sPr ≤ t := by
  classical
  have heq : backtrackHalvingCount lam F gBlock u₀ sPr = Nat.find hex := by
    dsimp only [backtrackHalvingCount]
    simp only [hex, ↓reduceDIte]
  rw [heq]
  exact ⟨Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk, fun t ht ↦ Nat.find_min' hex ht⟩

/-- Step size $a_0$ returned by Algorithm 2 (`main.tex:1187`). -/
def backtrackOutputStep (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (sPr : ℝ) : ℝ :=
  backtrackCandidate sPr (backtrackHalvingCount lam F gBlock u₀ sPr)

theorem backtrackOutputStep_def (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (u₀ : TotalVec d) (sPr : ℝ) :
    backtrackOutputStep lam F gBlock u₀ sPr =
      backtrackCandidate sPr (backtrackHalvingCount lam F gBlock u₀ sPr) := by rfl

/-- Total number $N_{\mathrm{bt}} = t + 1$ of repeat-until loop body executions in Algorithm 2
(`main.tex:1181-1186, 1206`). -/
def backtrackRepeatIters (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u₀ : TotalVec d) (sPr : ℝ) : ℕ :=
  backtrackHalvingCount lam F gBlock u₀ sPr + 1

theorem backtrackRepeatIters_def (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (u₀ : TotalVec d) (sPr : ℝ) :
    backtrackRepeatIters lam F gBlock u₀ sPr =
      backtrackHalvingCount lam F gBlock u₀ sPr + 1 := by rfl

/-- **Lemma 5.1** (`main.tex:1192-1255`):
under $L_{\mathrm{pr}} \le L$, $\widehat{L}_{\mathrm{pr}} \le \widehat{L}$, and
$L_{\mathrm{pr}} + \widehat{L}_{\mathrm{pr}} > 0$ (with $L, \widehat{L} > 0$), Algorithm 2 starts
from $s_{\mathrm{pr}} \ge s_\infty$, terminates within $t \le \lceil \log_2(s_{\mathrm{pr}} /
s_\infty) \rceil$ halving updates (hence $N_{\mathrm{bt}} = t + 1 \le \lceil \log_2(s_{\mathrm{pr}}
/ s_\infty) \rceil + 1$ repeat-loop executions), and returns $a_0$ satisfying $s_\infty / 2 < a_0$
and $\sqrt{2} a_0 L_1(a_0) \le 1$. -/
theorem lemma_robust_initialization {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {F : TotalVec d → TotalVec d} {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {u₀ : TotalVec d} {β γ ρ Lpr hatLpr L hatL sPr : ℝ}
    (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLpr : Lpr ≤ L) (hhatLpr : hatLpr ≤ hatL) (hsum_pos : 0 < Lpr + hatLpr)
    (hsPr_eq : sPr = backtrackStartStep β γ ρ Lpr hatLpr)
    (hLip : ∀ a : ℝ, 0 < a → backtrackTrialL1 lam F gBlock u₀ a ≤ L) :
    aducaStepInf β γ ρ L hatL ≤ sPr ∧
      aducaStepInf β γ ρ L hatL / 2 < backtrackOutputStep lam F gBlock u₀ sPr ∧
      BacktrackStopCond lam F gBlock u₀ (backtrackOutputStep lam F gBlock u₀ sPr) ∧
      backtrackHalvingCount lam F gBlock u₀ sPr ≤
        ⌈Real.logb 2 (sPr / aducaStepInf β γ ρ L hatL)⌉₊ ∧
      (backtrackRepeatIters lam F gBlock u₀ sPr : ℤ) ≤
        Int.ceil (Real.logb 2 (sPr / aducaStepInf β γ ρ L hatL)) + 1 := by
  set sInf := aducaStepInf β γ ρ L hatL
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hsInf_le : sInf ≤ sPr := by
    rw [hsPr_eq]
    exact aducaStepInf_le_backtrackStartStep hp hLpr hhatLpr hsum_pos
  have hsPr : 0 < sPr := lt_of_lt_of_le hsInf hsInf_le
  obtain ⟨tStar, htStar_le, htStar_stop⟩ :=
    exists_backtrack_halving hp hL hhatL hsPr hLip
  have hex : ∃ t : ℕ, BacktrackStopCond lam F gBlock u₀ (backtrackCandidate sPr t) :=
    ⟨tStar, htStar_stop⟩
  obtain ⟨hstop_out, hmin_lt, hmin_le⟩ :=
    backtrackHalvingCount_spec (lam := lam) (F := F) (gBlock := gBlock) (u₀ := u₀) (sPr := sPr) hex
  set tOut := backtrackHalvingCount lam F gBlock u₀ sPr with htOut_def
  have hstop : BacktrackStopCond lam F gBlock u₀ (backtrackOutputStep lam F gBlock u₀ sPr) := by
    rwa [backtrackOutputStep_def, ← htOut_def]
  have htOut_le : tOut ≤ ⌈Real.logb 2 (sPr / sInf)⌉₊ :=
    le_trans (hmin_le tStar htStar_stop) htStar_le
  have hlb : sInf / 2 < backtrackOutputStep lam F gBlock u₀ sPr := by
    rw [backtrackOutputStep_def, ← htOut_def]
    rcases Nat.eq_zero_or_pos tOut with ht0 | htpos
    · rw [ht0, backtrackCandidate_zero]; linarith
    · obtain ⟨tPrev, htPrev⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
      have hfail : ¬ BacktrackStopCond lam F gBlock u₀ (backtrackCandidate sPr tPrev) :=
        hmin_lt tPrev (by omega)
      have hgt : sInf < backtrackCandidate sPr tPrev := by
        by_contra hle
        push Not at hle
        have hcpos : 0 < backtrackCandidate sPr tPrev := backtrackCandidate_pos hsPr tPrev
        exact hfail (backtrackStopCond_of_le_stepInf hp hL hcpos hle (hLip _ hcpos))
      have hhalf : backtrackCandidate sPr tOut = backtrackCandidate sPr tPrev / 2 := by
        rw [htPrev, backtrackCandidate_def, backtrackCandidate_def, pow_succ, div_div]
      linarith
  have hrep : (backtrackRepeatIters lam F gBlock u₀ sPr : ℤ) ≤
      Int.ceil (Real.logb 2 (sPr / sInf)) + 1 := by
    have hlog_nonneg : 0 ≤ Real.logb 2 (sPr / sInf) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hsInf).mpr hsInf_le)
    have hceil_eq : (⌈Real.logb 2 (sPr / sInf)⌉₊ : ℤ) = Int.ceil (Real.logb 2 (sPr / sInf)) :=
      Int.natCast_ceil_eq_ceil hlog_nonneg
    rw [backtrackRepeatIters_def, ← htOut_def, Nat.cast_add, Nat.cast_one, ← hceil_eq]
    exact Int.add_le_add_right (Int.ofNat_le.mpr htOut_le) 1
  exact ⟨hsInf_le, hlb, hstop, htOut_le, hrep⟩

/-- Domain specialization of Lemma 5.1 (`main.tex:1192-1255`)
under `GlobalDualLipschitz lam F L hatL` and the single condition $L_{\mathrm{pr}} +
\widehat{L}_{\mathrm{pr}} > 0$ at $a = 1$. -/
theorem lemma_robust_initialization_of_globalDualLipschitz {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {F : TotalVec d → TotalVec d} {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {u₀ : TotalVec d} {β γ ρ L hatL : ℝ}
    (hp : ValidHyperparams β γ ρ) (hG : GlobalDualLipschitz lam F L hatL)
    (hsum_pos :
      0 < localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀ +
        localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀) :
    let Lpr := localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let hatLpr := localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let sPr := backtrackStartStep β γ ρ Lpr hatLpr
    aducaStepInf β γ ρ L hatL ≤ sPr ∧
      aducaStepInf β γ ρ L hatL / 2 < backtrackOutputStep lam F gBlock u₀ sPr ∧
      BacktrackStopCond lam F gBlock u₀ (backtrackOutputStep lam F gBlock u₀ sPr) ∧
      backtrackHalvingCount lam F gBlock u₀ sPr ≤
        ⌈Real.logb 2 (sPr / aducaStepInf β γ ρ L hatL)⌉₊ ∧
      (backtrackRepeatIters lam F gBlock u₀ sPr : ℤ) ≤
        Int.ceil (Real.logb 2 (sPr / aducaStepInf β γ ρ L hatL)) + 1 :=
  lemma_robust_initialization hp hG.L_pos hG.hatL_pos
    (hG.localLipL_le _ _) (hG.localLipHatL_le _ _)
    hsum_pos rfl (fun _ _ ↦ hG.localLipL_le _ _)

end BacktrackingInit

/-! ### Claim 5.2 (AM–GM Step-Size Lower Bound) -/

/-- **Claim 5.2** (`main.tex:1263-1268`): if $a_k \le \rho_0 a_{k-1}$ and
$a_k = s_k \sqrt{a_{k-1} / a_{k-2}}$, then $a_k + a_{k-2} \ge 2 s_k / \sqrt{\rho_0}$.
(Note `main.tex:1264` states the true bound $2 s_k / \sqrt{\rho_0}$; the inline typo $s_k
\sqrt{\rho_0}$ in `main.tex:1267` is a clerical misprint in the intermediate line.) -/
theorem claim_am_gm {ak ak1 ak2 ρ₀ sk : ℝ}
    (hak : 0 < ak) (hak1 : 0 < ak1) (hak2 : 0 < ak2) (hρ0 : 0 < ρ₀) (hsk : 0 ≤ sk)
    (hle : ak ≤ ρ₀ * ak1) (heq : ak = sk * Real.sqrt (ak1 / ak2)) :
    2 * sk / Real.sqrt ρ₀ ≤ ak + ak2 := by
  have hsρ : 0 < Real.sqrt ρ₀ := Real.sqrt_pos.mpr hρ0
  have hprod_sq : sk ^ 2 ≤ ρ₀ * (ak * ak2) := by
    have hsq : ak ^ 2 = sk ^ 2 * (ak1 / ak2) := by
      rw [heq, mul_pow, Real.sq_sqrt (div_nonneg hak1.le hak2.le)]
    have h1 : sk ^ 2 * ak1 = ak ^ 2 * ak2 := by
      calc sk ^ 2 * ak1 = sk ^ 2 * (ak1 / ak2) * ak2 := by field_simp [hak2.ne']
        _ = ak ^ 2 * ak2 := by rw [← hsq]
    have h2 : ak ^ 2 * ak2 ≤ (ρ₀ * ak1) * (ak * ak2) := by
      calc ak ^ 2 * ak2 = ak * (ak * ak2) := by ring
        _ ≤ (ρ₀ * ak1) * (ak * ak2) :=
            mul_le_mul_of_nonneg_right hle (mul_pos hak hak2).le
    nlinarith [h1, h2]
  have hgm : sk / Real.sqrt ρ₀ ≤ Real.sqrt (ak * ak2) := by
    rw [div_le_iff₀ hsρ]
    have hmul : sk ≤ Real.sqrt (ρ₀ * (ak * ak2)) := by
      simpa only [Real.sqrt_sq hsk] using Real.sqrt_le_sqrt hprod_sq
    rwa [Real.sqrt_mul hρ0.le, mul_comm] at hmul
  have hamgm : 2 * Real.sqrt (ak * ak2) ≤ ak + ak2 := by
    have hsq : 0 ≤ (Real.sqrt ak - Real.sqrt ak2) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt ak - Real.sqrt ak2) ^ 2 =
        ak + ak2 - 2 * (Real.sqrt ak * Real.sqrt ak2) := by
      nlinarith [Real.sq_sqrt hak.le, Real.sq_sqrt hak2.le]
    rw [Real.sqrt_mul hak.le]
    linarith
  linarith [show 2 * sk / Real.sqrt ρ₀ = 2 * (sk / Real.sqrt ρ₀) by ring]


end Papers.arxiv_2603_29128

end
