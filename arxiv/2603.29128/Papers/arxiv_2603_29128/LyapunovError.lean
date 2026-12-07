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
public import Papers.arxiv_2603_29128.AdaptiveStepSize

/-!
# Extended Iterate History and Four-Step Lyapunov Error Bound (Lemma 4.3)

Formalization of the integer-indexed `ADUCA` iterate history, the residual error term
$\mathcal{E}_k$ `(4.11)`, and Lemma 4.3 (four-step Lyapunov control of $\theta_k \mathcal{E}_k$)
(`arXiv:2603.29128v1`, Section 4).

## Main declarations

- `Papers.arxiv_2603_29128.aducaUAt`, `Papers.arxiv_2603_29128.aducaFtildeAt`,
  `Papers.arxiv_2603_29128.aducaFbarAt`: integer-indexed iterate and delayed/extrapolated
  operator history (`u_i = u_0` for `i ≤ 0`, `Ftilde_i = Fbar_i = F u_0` for `i ≤ 0`).
- `Papers.arxiv_2603_29128.aducaError`, `Papers.arxiv_2603_29128.aducaError_of_pos`,
  `Papers.arxiv_2603_29128.aducaTheta_pred_mul_omega`: residual error term $\mathcal{E}_k$
  `(4.11)` and predecessor telescoping relation $\theta_j \omega_{j-1} = \theta_{j-1}$.
- `Papers.arxiv_2603_29128.lemma_error_k`: Lemma 4.3 (four-step Lyapunov bound on
  $\theta_k \mathcal{E}_k$).

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- `Eq. (4.11)` and Lemma 4.3 (`main.tex:991-1080`): `aducaUAt`,
  `aducaFtildeAt`, `aducaFbarAt`, `aducaError`, `lemma_error_k`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Extended Iterate History, Error Term `(4.11)`, and Lemma 4.3 -/

section ExtendedHistory

variable {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
  (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
  (β ρ μ : ℝ) (u₀ : TotalVec d) (a : ℕ → ℝ)

/-- Integer-indexed iterate lookup returning $\mathbf{u}_k$ for $k \ge 0$ and $\mathbf{u}_0$ for
$i < 0$ (`main.tex:1018`). -/
def aducaUAt : ℤ → TotalVec d
  | Int.ofNat k => aducaU lam F gBlock β ρ μ u₀ a k
  | Int.negSucc _ => u₀

@[simp] theorem aducaUAt_natCast (k : ℕ) :
    aducaUAt lam F gBlock β ρ μ u₀ a (k : ℤ) = aducaU lam F gBlock β ρ μ u₀ a k := by
  simp [aducaUAt]

@[simp] theorem aducaUAt_zero : aducaUAt lam F gBlock β ρ μ u₀ a 0 = u₀ := by
  simpa only [Nat.cast_zero, aducaU_zero] using aducaUAt_natCast lam F gBlock β ρ μ u₀ a 0

@[simp] theorem aducaUAt_of_lt_zero {i : ℤ} (hi : i < 0) :
    aducaUAt lam F gBlock β ρ μ u₀ a i = u₀ := by
  cases i with
  | ofNat k => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

theorem aducaUAt_of_le_zero {i : ℤ} (hi : i ≤ 0) :
    aducaUAt lam F gBlock β ρ μ u₀ a i = u₀ :=
  (lt_or_eq_of_le hi).elim (aducaUAt_of_lt_zero lam F gBlock β ρ μ u₀ a)
    (fun h ↦ h ▸ aducaUAt_zero lam F gBlock β ρ μ u₀ a)

/-- Integer-indexed delayed cyclic operator lookup returning $\widetilde{\mathbf{F}}_k$ for
$k \ge 0$ and $\mathbf{F}(\mathbf{u}_0)$ for $i < 0$ (`main.tex:1018`). -/
def aducaFtildeAt : ℤ → TotalVec d
  | Int.ofNat k => aducaFtilde lam F gBlock β ρ μ u₀ a k
  | Int.negSucc _ => F u₀

@[simp] theorem aducaFtildeAt_natCast (k : ℕ) :
    aducaFtildeAt lam F gBlock β ρ μ u₀ a (k : ℤ) = aducaFtilde lam F gBlock β ρ μ u₀ a k := by
  simp [aducaFtildeAt]

@[simp] theorem aducaFtildeAt_zero : aducaFtildeAt lam F gBlock β ρ μ u₀ a 0 = F u₀ := by
  simpa only [Nat.cast_zero, aducaFtilde_zero] using
    aducaFtildeAt_natCast lam F gBlock β ρ μ u₀ a 0

@[simp] theorem aducaFtildeAt_of_lt_zero {i : ℤ} (hi : i < 0) :
    aducaFtildeAt lam F gBlock β ρ μ u₀ a i = F u₀ := by
  cases i with
  | ofNat k => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

theorem aducaFtildeAt_of_le_zero {i : ℤ} (hi : i ≤ 0) :
    aducaFtildeAt lam F gBlock β ρ μ u₀ a i = F u₀ :=
  (lt_or_eq_of_le hi).elim (aducaFtildeAt_of_lt_zero lam F gBlock β ρ μ u₀ a)
    (fun h ↦ h ▸ aducaFtildeAt_zero lam F gBlock β ρ μ u₀ a)

/-- Integer-indexed extrapolated operator lookup returning $\overline{\mathbf{F}}_k$ for $k \ge 0$
and $\mathbf{F}(\mathbf{u}_0)$ for $i < 0$. -/
def aducaFbarAt : ℤ → TotalVec d
  | Int.ofNat k => aducaFbar lam F gBlock β ρ μ u₀ a k
  | Int.negSucc _ => F u₀

@[simp] theorem aducaFbarAt_natCast (k : ℕ) :
    aducaFbarAt lam F gBlock β ρ μ u₀ a (k : ℤ) = aducaFbar lam F gBlock β ρ μ u₀ a k := by
  simp [aducaFbarAt]

@[simp] theorem aducaFbarAt_zero : aducaFbarAt lam F gBlock β ρ μ u₀ a 0 = F u₀ := by
  simpa only [Nat.cast_zero, aducaFbar_zero] using aducaFbarAt_natCast lam F gBlock β ρ μ u₀ a 0

@[simp] theorem aducaFbarAt_of_lt_zero {i : ℤ} (hi : i < 0) :
    aducaFbarAt lam F gBlock β ρ μ u₀ a i = F u₀ := by
  cases i with
  | ofNat k => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

theorem aducaFbarAt_of_le_zero {i : ℤ} (hi : i ≤ 0) :
    aducaFbarAt lam F gBlock β ρ μ u₀ a i = F u₀ :=
  (lt_or_eq_of_le hi).elim (aducaFbarAt_of_lt_zero lam F gBlock β ρ μ u₀ a)
    (fun h ↦ h ▸ aducaFbarAt_zero lam F gBlock β ρ μ u₀ a)

private lemma aducaFbarAt_eq_extrap (aPrev : ℝ) (i : ℤ) :
    aducaFbarAt lam F gBlock β ρ μ u₀ a i =
      aducaFtildeAt lam F gBlock β ρ μ u₀ a i +
        ((stepAt aPrev a (i - 1) * aducaOmega ρ β μ (stepAt aPrev a (i - 1))) /
          stepAt aPrev a i) •
          (F (aducaUAt lam F gBlock β ρ μ u₀ a (i - 1)) -
            aducaFtildeAt lam F gBlock β ρ μ u₀ a (i - 1)) := by
  by_cases hi : i ≤ 0
  · rw [aducaFbarAt_of_le_zero _ _ _ _ _ _ _ _ hi, aducaFtildeAt_of_le_zero _ _ _ _ _ _ _ _ hi,
      aducaUAt_of_le_zero _ _ _ _ _ _ _ _ (by omega),
      aducaFtildeAt_of_le_zero _ _ _ _ _ _ _ _ (by omega), sub_self, smul_zero, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = ((k + 1 : ℕ) : ℤ) := ⟨(i - 1).toNat, by omega⟩
    rw [aducaFbarAt_natCast, aducaFtildeAt_natCast,
      show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega,
      stepAt_natCast, stepAt_natCast, aducaUAt_natCast, aducaFtildeAt_natCast, aducaFbar_succ]

end ExtendedHistory

/-- Residual error term $\mathcal{E}_k$ (`Eq. (4.11)`, `main.tex:993-995`) defined for
all $k \ge 0$ using `stepAt aPrev a ((k : ℤ) - 1)` and `aducaFbarAt ... ((k : ℤ) - 1)`. -/
def aducaError {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (β γ ρ μ aPrev : ℝ) (u₀ : TotalVec d) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  let uk := aducaU lam F gBlock β ρ μ u₀ a k
  let uk1 := aducaU lam F gBlock β ρ μ u₀ a (k + 1)
  let ak1 := stepAt aPrev a ((k : ℤ) - 1)
  let ωk1 := aducaOmega ρ β μ ak1
  a k * ⟪F uk - aducaFtilde lam F gBlock β ρ μ u₀ a k, uk - uk1⟫_ℝ +
    a k * ⟪aducaFbar lam F gBlock β ρ μ u₀ a k -
      aducaFbarAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1), uk - uk1⟫_ℝ -
    (γ * ωk1 * (1 + β) / (2 * (1 + ωk1) * (1 + β ^ 2)) +
      a k * (1 + β * μ * ak1) / (2 * β * ak1)) *
      Matrix.weightedNorm (concatDiag lam) (uk1 - uk) ^ 2

theorem aducaError_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (β γ ρ μ aPrev : ℝ) (u₀ : TotalVec d) (a : ℕ → ℝ) (k : ℕ) :
    aducaError lam F gBlock β γ ρ μ aPrev u₀ a k =
      a k * ⟪F (aducaU lam F gBlock β ρ μ u₀ a k) - aducaFtilde lam F gBlock β ρ μ u₀ a k,
          aducaU lam F gBlock β ρ μ u₀ a k - aducaU lam F gBlock β ρ μ u₀ a (k + 1)⟫_ℝ +
        a k * ⟪aducaFbar lam F gBlock β ρ μ u₀ a k -
            aducaFbarAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1),
          aducaU lam F gBlock β ρ μ u₀ a k - aducaU lam F gBlock β ρ μ u₀ a (k + 1)⟫_ℝ -
        (γ * aducaOmega ρ β μ (stepAt aPrev a ((k : ℤ) - 1)) * (1 + β) /
            (2 * (1 + aducaOmega ρ β μ (stepAt aPrev a ((k : ℤ) - 1))) * (1 + β ^ 2)) +
          a k * (1 + β * μ * stepAt aPrev a ((k : ℤ) - 1)) /
            (2 * β * stepAt aPrev a ((k : ℤ) - 1))) *
          Matrix.weightedNorm (concatDiag lam)
            (aducaU lam F gBlock β ρ μ u₀ a (k + 1) -
              aducaU lam F gBlock β ρ μ u₀ a k) ^ 2 := by
  dsimp only [aducaError]

/-- Specialization of `aducaError` for $k \ge 1$ (`Eq. (4.11)`, `main.tex:993-995`).
-/
theorem aducaError_of_pos {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (β γ ρ μ aPrev : ℝ) (u₀ : TotalVec d) (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    aducaError lam F gBlock β γ ρ μ aPrev u₀ a k =
      a k * ⟪F (aducaU lam F gBlock β ρ μ u₀ a k) - aducaFtilde lam F gBlock β ρ μ u₀ a k,
          aducaU lam F gBlock β ρ μ u₀ a k - aducaU lam F gBlock β ρ μ u₀ a (k + 1)⟫_ℝ +
        a k * ⟪aducaFbar lam F gBlock β ρ μ u₀ a k - aducaFbar lam F gBlock β ρ μ u₀ a (k - 1),
          aducaU lam F gBlock β ρ μ u₀ a k - aducaU lam F gBlock β ρ μ u₀ a (k + 1)⟫_ℝ -
        (γ * aducaOmega ρ β μ (a (k - 1)) * (1 + β) /
            (2 * (1 + aducaOmega ρ β μ (a (k - 1))) * (1 + β ^ 2)) +
          a k * (1 + β * μ * a (k - 1)) / (2 * β * a (k - 1))) *
          Matrix.weightedNorm (concatDiag lam)
            (aducaU lam F gBlock β ρ μ u₀ a (k + 1) -
              aducaU lam F gBlock β ρ μ u₀ a k) ^ 2 := by
  rw [aducaError_def, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, stepAt_natCast,
    aducaFbarAt_natCast]

/-- Predecessor telescoping relation $\theta_j \omega_{j-1} = \theta_{j-1}$ for $j \ge 1$
(`main.tex:916, 1049`). -/
theorem aducaTheta_pred_mul_omega {β γ ρ μ : ℝ} {a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (ha : ∀ j, 0 < a j) {j : ℕ} (hj : 1 ≤ j) :
    aducaTheta ρ β μ a j * aducaOmega ρ β μ (a (j - 1)) = aducaTheta ρ β μ a (j - 1) := by
  have h := aducaTheta_succ_mul_omega hp hμ ha (j - 1); rwa [show (j - 1) + 1 = j by omega] at h

private lemma inner_prod_quad_bound {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) {v w : TotalVec d} {p c B Dx Dz L : ℝ}
    (hp : 0 ≤ p) (hc : 0 < c)
    (hnorm_v : Matrix.weightedNorm (concatDiagInv lam) v = L * Dx)
    (hnorm_w : Matrix.weightedNorm (concatDiag lam) w = Dz)
    (hbound : (p * L) ^ 2 ≤ (c / 2) * B) :
    p * ⟪v, w⟫_ℝ ≤ (c / 8) * Dx ^ 2 + B * Dz ^ 2 := by
  have hcs := mul_le_mul_of_nonneg_left (inner_le_weightedNorm_concatDiagInv_mul hlam v w) hp
  rw [hnorm_v, hnorm_w] at hcs
  have hy : Dx * (p * L * Dz) ≤ (c / 8) * Dx ^ 2 + (2 / c) * (p * L * Dz) ^ 2 := by
    have hsq : 0 ≤ (c * Dx - 4 * (p * L * Dz)) ^ 2 / (8 * c) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith [show (c / 8) * Dx ^ 2 + (2 / c) * (p * L * Dz) ^ 2 - Dx * (p * L * Dz) =
      (c * Dx - 4 * (p * L * Dz)) ^ 2 / (8 * c) by field_simp [hc.ne']; ring]
  have hcoeff : (2 / c) * (p * L) ^ 2 ≤ B := by rw [div_mul_eq_mul_div, div_le_iff₀ hc]; linarith
  have hm := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg Dz)
  linarith [show p * (L * Dx * Dz) = Dx * (p * L * Dz) by ring,
    show (2 / c) * (p * L * Dz) ^ 2 = ((2 / c) * (p * L) ^ 2) * Dz ^ 2 by ring]

private lemma delayed_quad_of_lip {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    {F : TotalVec d → TotalVec d} {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ μ aPrev : ℝ} {a : ℕ → ℝ} {u₀ : TotalVec d}
    (hlam : IsPosBlockDiag lam) (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (haPrev : 0 < aPrev) (ha : ∀ j, 0 < a j) {j : ℕ} (hj : 1 ≤ j)
    {w : TotalVec d} {p B R Dz : ℝ} (hp_nn : 0 ≤ p)
    (hnorm_w : Matrix.weightedNorm (concatDiag lam) w = Dz)
    (hL_lip : p * localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
      (aducaU lam F gBlock β ρ μ u₀ a (j - 1)) ≤ R)
    (hR_sq : R ^ 2 ≤ (aducaCoeffC ρ β μ aPrev a ((j - 1 : ℕ) : ℤ) / 2) * B) :
    p * ⟪F (aducaU lam F gBlock β ρ μ u₀ a j) - aducaFtilde lam F gBlock β ρ μ u₀ a j, w⟫_ℝ ≤
      (aducaCoeffC ρ β μ aPrev a ((j - 1 : ℕ) : ℤ) / 8) *
        Matrix.weightedNorm (concatDiag lam)
          (aducaU lam F gBlock β ρ μ u₀ a j - aducaU lam F gBlock β ρ μ u₀ a (j - 1)) ^ 2 +
      B * Dz ^ 2 := by
  have hnorm_v : Matrix.weightedNorm (concatDiagInv lam)
      (F (aducaU lam F gBlock β ρ μ u₀ a j) - aducaFtilde lam F gBlock β ρ μ u₀ a j) =
      localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)) *
      Matrix.weightedNorm (concatDiag lam)
        (aducaU lam F gBlock β ρ μ u₀ a j - aducaU lam F gBlock β ρ μ u₀ a (j - 1)) := by
    rw [aducaFtilde_of_pos _ _ _ _ _ _ _ _ hj, weightedNorm_op_sub_delayed_eq_localLipHatL hlam]
  have hsq : (p * localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
      (aducaU lam F gBlock β ρ μ u₀ a (j - 1))) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hp_nn (localLipHatL_nonneg _ _ _ _)) hL_lip 2
  exact inner_prod_quad_bound hlam hp_nn (aducaCoeffC_pos hp hμ haPrev ha (j - 1))
    hnorm_v hnorm_w (le_trans hsq hR_sq)

/-- **Lemma 4.3** (`main.tex:999-1080`):
for all $k \ge 0$, under the complete adaptive step-size conditions `(3.7)`, the weighted error
$\theta_k \mathcal{E}_k$ is bounded above by a four-step telescoping combination of squared
Mahalanobis increments with coefficients $c_k$. -/
theorem lemma_error_k {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ τ μ aPrev : ℝ} {a : ℕ → ℝ} {u₀ : TotalVec d}
    (hlam : IsPosBlockDiag lam) (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (hStep : CompleteStepSizeCond β γ ρ τ μ aPrev
      (fun j ↦ localLipL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      (fun j ↦ localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a j)
        (aducaU lam F gBlock β ρ μ u₀ a (j - 1)))
      a) (k : ℕ) :
    aducaTheta ρ β μ a k * aducaError lam F gBlock β γ ρ μ aPrev u₀ a k ≤
      -(aducaCoeffC ρ β μ aPrev a (k : ℤ) / 2) *
          Matrix.weightedNorm (concatDiag lam)
            (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) + 1) -
              aducaUAt lam F gBlock β ρ μ u₀ a (k : ℤ)) ^ 2 +
        (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 1) / 8) *
          Matrix.weightedNorm (concatDiag lam)
            (aducaUAt lam F gBlock β ρ μ u₀ a (k : ℤ) -
              aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1)) ^ 2 +
        (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 2) / 4) *
          Matrix.weightedNorm (concatDiag lam)
            (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1) -
              aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 2)) ^ 2 +
        (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 3) / 8) *
          Matrix.weightedNorm (concatDiag lam)
            (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 2) -
              aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 3)) ^ 2 := by
  have ha := hStep.a_pos; have haPrev := hStep.aPrev_pos
  have hτ0 := hStep.tau_pos; have hτ1 := hStep.tau_lt_one
  let D : ℤ → ℝ := fun j ↦ Matrix.weightedNorm (concatDiag lam)
    (aducaUAt lam F gBlock β ρ μ u₀ a (j + 1) - aducaUAt lam F gBlock β ρ μ u₀ a j)
  have hD_sub (j1 j2 : ℤ) (hj : j2 + 1 = j1) : Matrix.weightedNorm (concatDiag lam)
      (aducaUAt lam F gBlock β ρ μ u₀ a j1 - aducaUAt lam F gBlock β ρ μ u₀ a j2) = D j2 := by
    dsimp only [D]; rw [hj]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [aducaTheta_zero, one_mul, aducaError_def, aducaU_zero, aducaFtilde_zero, aducaFbar_zero,
      aducaFbarAt_of_lt_zero _ _ _ _ _ _ _ _ (by omega), sub_self, inner_zero_left, mul_zero,
      add_zero, zero_add, aducaCoeffC_natCast, aducaTheta_zero, one_mul,
      aducaCoeffC_of_lt_zero _ _ _ _ _ (by omega : ((0 : ℕ) : ℤ) - 1 < 0),
      aducaCoeffC_of_lt_zero _ _ _ _ _ (by omega : ((0 : ℕ) : ℤ) - 2 < 0),
      aducaCoeffC_of_lt_zero _ _ _ _ _ (by omega : ((0 : ℕ) : ℤ) - 3 < 0)]
    simp only [zero_div, zero_mul, add_zero, Nat.cast_zero, zero_add, zero_sub]
    have haP : 0 < stepAt aPrev a (-1) := stepAt_pos haPrev ha _
    have hωP : 0 < aducaOmega ρ β μ (stepAt aPrev a (-1)) := aducaOmega_pos hp hμ haP
    have hγ_term : 0 ≤ (γ * aducaOmega ρ β μ (stepAt aPrev a (-1)) * (1 + β) /
        (2 * (1 + aducaOmega ρ β μ (stepAt aPrev a (-1))) * (1 + β ^ 2))) *
        Matrix.weightedNorm (concatDiag lam) (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀) ^ 2 := by
      have := hp.gamma_pos; have := hp.beta_pos
      have := sq_nonneg (Matrix.weightedNorm (concatDiag lam)
        (aducaU lam F gBlock β ρ μ u₀ a 1 - u₀)); positivity
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, aducaUAt_natCast, aducaUAt_zero]
    nlinarith [show (a 0 * (β * μ * stepAt aPrev a (-1) + 1) / (β * stepAt aPrev a (-1))) / 2 =
      a 0 * (1 + β * μ * stepAt aPrev a (-1)) / (2 * β * stepAt aPrev a (-1)) by ring]
  · rw [aducaError_of_pos lam F gBlock β γ ρ μ aPrev u₀ a hk1]
    change _ ≤ -(aducaCoeffC ρ β μ aPrev a (k : ℤ) / 2) * D (k : ℤ) ^ 2 +
      (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 1) / 8) *
        Matrix.weightedNorm (concatDiag lam) (aducaUAt lam F gBlock β ρ μ u₀ a (k : ℤ) -
          aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1)) ^ 2 +
      (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 2) / 4) *
        Matrix.weightedNorm (concatDiag lam) (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1) -
          aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 2)) ^ 2 +
      (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 3) / 8) *
        Matrix.weightedNorm (concatDiag lam) (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 2) -
          aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 3)) ^ 2
    rw [hD_sub (k : ℤ) ((k : ℤ) - 1) (by omega), hD_sub ((k : ℤ) - 1) ((k : ℤ) - 2) (by omega),
      hD_sub ((k : ℤ) - 2) ((k : ℤ) - 3) (by omega)]
    set θk := aducaTheta ρ β μ a k; set ωk1 := aducaOmega ρ β μ (a (k - 1))
    set η := aducaEta β γ
    have hθk : 0 < θk := aducaTheta_pos hp hμ ha k
    have hωk1 : 0 < ωk1 := aducaOmega_pos hp hμ (ha (k - 1))
    have hη_sq : η ^ 2 = γ * (1 + β) / (1 + β ^ 2) := aducaEta_sq hp
    have hθ_rel1 : θk * ωk1 = aducaTheta ρ β μ a (k - 1) :=
      aducaTheta_pred_mul_omega hp hμ ha hk1
    set Bavail := θk * η ^ 2 * ωk1 / (2 * (1 + ωk1))
    have hBavail_nn : 0 ≤ Bavail := by positivity
    set uk := aducaU lam F gBlock β ρ μ u₀ a k; set uk1 := aducaU lam F gBlock β ρ μ u₀ a (k + 1)
    set d1 := F (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1)) -
      aducaFtildeAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1)
    set d2 := F (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 2)) -
      aducaFtildeAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 2)
    set s2 := (stepAt aPrev a ((k : ℤ) - 2) *
      aducaOmega ρ β μ (stepAt aPrev a ((k : ℤ) - 2))) / a (k - 1)
    set J₁ := θk * a k * ⟪F uk - F (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1)), uk - uk1⟫_ℝ
    set J₂ := θk * a k * ⟪d1, uk - uk1⟫_ℝ
    set J₃ := θk * a (k - 1) * ωk1 * ⟪d1, uk - uk1⟫_ℝ
    set J₄ := θk * (a k * s2) * ⟪d2, uk1 - uk⟫_ℝ
    have hk_sub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
    have hsplit_inner :
        θk * (a k * ⟪F uk - aducaFtilde lam F gBlock β ρ μ u₀ a k, uk - uk1⟫_ℝ +
          a k * ⟪aducaFbar lam F gBlock β ρ μ u₀ a k -
            aducaFbar lam F gBlock β ρ μ u₀ a (k - 1), uk - uk1⟫_ℝ) = J₁ + J₂ + J₃ + J₄ := by
      have hfb_k : aducaFbar lam F gBlock β ρ μ u₀ a k =
          aducaFtilde lam F gBlock β ρ μ u₀ a k + ((a (k - 1) * ωk1) / a k) • d1 := by
        rw [aducaFbar_of_pos lam F gBlock β ρ μ u₀ a (by omega)]
        simp only [d1, ωk1, hk_sub, aducaUAt_natCast, aducaFtildeAt_natCast]
      have hfb_prev : aducaFbar lam F gBlock β ρ μ u₀ a (k - 1) =
          aducaFtildeAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1) + s2 • d2 := by
        have h := aducaFbarAt_eq_extrap lam F gBlock β ρ μ u₀ a aPrev ((k : ℤ) - 1)
        rw [show (((k : ℤ) - 1) - 1) = (k : ℤ) - 2 by omega, hk_sub, aducaFbarAt_natCast,
          stepAt_natCast] at h; rwa [← hk_sub] at h
      have hvec : (F uk - aducaFtilde lam F gBlock β ρ μ u₀ a k) +
          (aducaFbar lam F gBlock β ρ μ u₀ a k - aducaFbar lam F gBlock β ρ μ u₀ a (k - 1)) =
          (F uk - F (aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1))) + d1 +
            ((a (k - 1) * ωk1) / a k) • d1 - s2 • d2 := by
        rw [hfb_k, hfb_prev]; simp only [d1, d2]; abel
      rw [← mul_add, ← inner_add_left, hvec, inner_sub_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left,
        show ⟪d2, uk - uk1⟫_ℝ = -⟪d2, uk1 - uk⟫_ℝ by rw [← inner_neg_right, neg_sub]]
      have hs1 : a k * ((a (k - 1) * ωk1) / a k) = a (k - 1) * ωk1 := mul_div_cancel₀ _ (ha k).ne'
      dsimp only [J₁, J₂, J₃, J₄]; linear_combination (θk * ⟪d1, uk - uk1⟫_ℝ) * hs1
    have hDk_sym : Matrix.weightedNorm (concatDiag lam) (uk - uk1) = D (k : ℤ) := by
      rw [← neg_sub uk1 uk, Matrix.weightedNorm_neg]; dsimp only [D]
      rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega, aducaUAt_natCast, aducaUAt_natCast]
    have hDk_eq : Matrix.weightedNorm (concatDiag lam) (uk1 - uk) = D (k : ℤ) := by
      rw [← neg_sub uk uk1, Matrix.weightedNorm_neg, hDk_sym]
    have hJ1 : J₁ ≤ (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 1) / 8) * D ((k : ℤ) - 1) ^ 2 +
        ((τ / 3) * Bavail) * D (k : ℤ) ^ 2 := by
      have hu_prev : aducaUAt lam F gBlock β ρ μ u₀ a ((k : ℤ) - 1) =
          aducaU lam F gBlock β ρ μ u₀ a (k - 1) := by rw [hk_sub, aducaUAt_natCast]
      have hD_prev : Matrix.weightedNorm (concatDiag lam)
          (uk - aducaU lam F gBlock β ρ μ u₀ a (k - 1)) = D ((k : ℤ) - 1) := by
        dsimp only [D]; rw [hu_prev, show ((k : ℤ) - 1 + 1) = (k : ℤ) by omega, aducaUAt_natCast]
      set Lk := localLipL lam F uk (aducaU lam F gBlock β ρ μ u₀ a (k - 1))
      set ck1 := aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 1)
      have hck1_pos : 0 < ck1 := by
        dsimp only [ck1]; rw [hk_sub]; exact aducaCoeffC_pos hp hμ haPrev ha (k - 1)
      have hck1_eq : ck1 = aducaTheta ρ β μ a (k - 1) * aducaPhi β μ aPrev a (k - 1) ^ 2 := by
        dsimp only [ck1]; rw [hk_sub]
        exact aducaCoeffC_natCast_eq_theta_mul_phi_sq hp hμ haPrev ha (k - 1)
      have hsq_lip := pow_le_pow_left₀ (mul_nonneg (ha k).le (localLipL_nonneg _ _ _ _))
        (hStep.lip_L k hk1) 2
      have hbd : (θk * a k * Lk) ^ 2 ≤ (ck1 / 2) * ((τ / 3) * Bavail) := by
        have h1 : (θk * (a k * Lk)) ^ 2 ≤ θk ^ 2 * ((η / 2) *
            (Real.sqrt τ * ωk1 / (Real.sqrt 3 * Real.sqrt (1 + ωk1))) *
            aducaPhi β μ aPrev a (k - 1)) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsq_lip (sq_nonneg θk)
        have h2 : θk ^ 2 * ((η / 2) * (Real.sqrt τ * ωk1 / (Real.sqrt 3 * Real.sqrt (1 + ωk1))) *
            aducaPhi β μ aPrev a (k - 1)) ^ 2 = (ck1 / 2) * ((τ / 3) * Bavail) := by
          rw [hck1_eq, ← hθ_rel1]; dsimp only [Bavail]
          simp only [mul_pow, div_pow, Real.sq_sqrt hτ0.le,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by linarith : 0 ≤ 1 + ωk1)]
          field_simp [(by linarith : 1 + ωk1 ≠ 0)]
        linarith [show θk * a k * Lk = θk * (a k * Lk) by ring]
      exact inner_prod_quad_bound hlam (mul_nonneg hθk.le (ha k).le) hck1_pos
        (by rw [hu_prev, weightedNorm_op_sub_eq_localLipL hlam, hD_prev]) hDk_sym hbd
    have hJ23 : J₂ + J₃ ≤ (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 2) / 4) * D ((k : ℤ) - 2) ^ 2 +
        ((τ / 3 + (1 - τ)) * Bavail) * D (k : ℤ) ^ 2 := by
      rcases lt_or_ge k 2 with hk_lt2 | hk2
      · obtain rfl : k = 1 := by omega
        dsimp only [J₂, J₃, d1]
        rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega, aducaUAt_zero, aducaFtildeAt_zero, sub_self,
          inner_zero_left, aducaCoeffC_of_lt_zero _ _ _ _ _ (by omega : ((1 : ℕ) : ℤ) - 2 < 0)]
        simp only [mul_zero, add_zero, zero_div, zero_mul, zero_add]
        exact mul_nonneg (by nlinarith) (sq_nonneg _)
      · have hk2_sub : ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) := by omega
        set ωk2 := aducaOmega ρ β μ (a (k - 2))
        have hωk2 : 0 < ωk2 := aducaOmega_pos hp hμ (ha (k - 2))
        have hθ_rel2 : aducaTheta ρ β μ a (k - 1) * ωk2 = aducaTheta ρ β μ a (k - 2) :=
          aducaTheta_pred_mul_omega hp hμ ha (by omega : 1 ≤ k - 1)
        have hck2_eq : aducaCoeffC ρ β μ aPrev a ((k - 2 : ℕ) : ℤ) =
            aducaTheta ρ β μ a (k - 2) * aducaPhi β μ aPrev a (k - 2) ^ 2 :=
          aducaCoeffC_natCast_eq_theta_mul_phi_sq hp hμ haPrev ha (k - 2)
        have hD2_eq : Matrix.weightedNorm (concatDiag lam)
            (aducaU lam F gBlock β ρ μ u₀ a (k - 1) - aducaU lam F gBlock β ρ μ u₀ a (k - 2)) =
            D ((k : ℤ) - 2) := by
          dsimp only [D]; rw [show (k : ℤ) - 2 + 1 = ((k - 1 : ℕ) : ℤ) by omega, hk2_sub,
            aducaUAt_natCast, aducaUAt_natCast]
        have hJ2 : J₂ ≤ (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 2) / 8) * D ((k : ℤ) - 2) ^ 2 +
            ((τ / 3) * Bavail) * D (k : ℤ) ^ 2 := by
          have hlip := mul_le_mul_of_nonneg_left (hStep.lip_hatL_pred k hk2) hθk.le
          rw [show (k - 1) - 1 = k - 2 by omega, ← mul_assoc] at hlip
          have hsq : (θk * ((η * Real.sqrt τ / (2 * Real.sqrt 3)) *
              (ωk1 * Real.sqrt ωk2 / Real.sqrt (1 + ωk1)) * aducaPhi β μ aPrev a (k - 2))) ^ 2 =
              (aducaCoeffC ρ β μ aPrev a ((k - 2 : ℕ) : ℤ) / 2) * ((τ / 3) * Bavail) := by
            rw [hck2_eq, ← hθ_rel2, ← hθ_rel1]; dsimp only [Bavail]
            simp only [mul_pow, div_pow, Real.sq_sqrt hτ0.le,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hωk2.le,
              Real.sq_sqrt (by linarith : 0 ≤ 1 + ωk1)]
            field_simp [(by linarith : 1 + ωk1 ≠ 0)]
          have hq := delayed_quad_of_lip hlam hp hμ haPrev ha (j := k - 1) (by omega)
            (w := uk - uk1) (mul_nonneg hθk.le (ha k).le) hDk_sym hlip (le_of_eq hsq)
          simpa only [J₂, d1, hk_sub, hk2_sub, show (k - 1) - 1 = k - 2 by omega,
            aducaUAt_natCast, aducaFtildeAt_natCast, hD2_eq] using hq
        have hJ3 : J₃ ≤ (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 2) / 8) * D ((k : ℤ) - 2) ^ 2 +
            ((1 - τ) * Bavail) * D (k : ℤ) ^ 2 := by
          set θk1 := aducaTheta ρ β μ a (k - 1)
          have hθk1 : 0 < θk1 := aducaTheta_pos hp hμ ha (k - 1)
          have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1.le
          have hlip := mul_le_mul_of_nonneg_left (hStep.lip_hatL (k - 1) (by omega)) hθk1.le
          rw [show (k - 1) - 1 = k - 2 by omega, ← mul_assoc] at hlip
          have hω_le1 : ωk1 ≤ 1 := aducaOmega_le_one hp hμ (ha (k - 1))
          have hsq : (θk1 * ((η / 2) * (Real.sqrt ((1 - τ) * ωk2) / Real.sqrt 2) *
              aducaPhi β μ aPrev a (k - 2))) ^ 2 ≤
              (aducaCoeffC ρ β μ aPrev a ((k - 2 : ℕ) : ℤ) / 2) * ((1 - τ) * Bavail) := by
            have h2 : (θk1 * ((η / 2) * (Real.sqrt ((1 - τ) * ωk2) / Real.sqrt 2) *
                aducaPhi β μ aPrev a (k - 2))) ^ 2 =
                (aducaCoeffC ρ β μ aPrev a ((k - 2 : ℕ) : ℤ) / 2) *
                  ((1 - τ) * (θk * η ^ 2 * ωk1 / 4)) := by
              rw [hck2_eq, ← hθ_rel2, ← hθ_rel1]
              simp only [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg h1τ hωk2.le),
                Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
            have h3 : θk * η ^ 2 * ωk1 / 4 ≤ Bavail := by
              dsimp only [Bavail]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            rw [h2]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h1τ)
              (div_nonneg (aducaCoeffC_pos hp hμ haPrev ha (k - 2)).le zero_le_two)
          have hq := delayed_quad_of_lip hlam hp hμ haPrev ha (j := k - 1) (by omega)
            (w := uk - uk1) (mul_nonneg hθk1.le (ha (k - 1)).le) hDk_sym hlip hsq
          rw [show J₃ = θk1 * a (k - 1) * ⟪d1, uk - uk1⟫_ℝ by
            dsimp only [J₃]; rw [show θk * a (k - 1) * ωk1 = (θk * ωk1) * a (k - 1) by ring,
              hθ_rel1]]
          simpa only [d1, hk_sub, hk2_sub, show (k - 1) - 1 = k - 2 by omega,
            aducaUAt_natCast, aducaFtildeAt_natCast, hD2_eq] using hq
        linarith
    have hJ4 : J₄ ≤ (aducaCoeffC ρ β μ aPrev a ((k : ℤ) - 3) / 8) * D ((k : ℤ) - 3) ^ 2 +
        ((τ / 3) * Bavail) * D (k : ℤ) ^ 2 := by
      rcases lt_or_ge k 3 with hk_lt3 | hk3
      · have hle0 : (k : ℤ) - 2 ≤ 0 := by omega
        dsimp only [J₄, d2]
        rw [aducaUAt_of_le_zero _ _ _ _ _ _ _ _ hle0, aducaFtildeAt_of_le_zero _ _ _ _ _ _ _ _ hle0,
          sub_self, inner_zero_left,
          aducaCoeffC_of_lt_zero _ _ _ _ _ (by omega : (k : ℤ) - 3 < 0)]
        simp only [mul_zero, zero_div, zero_mul, zero_add]
        exact mul_nonneg (by positivity) (sq_nonneg _)
      · have hk2_sub : ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) := by omega
        have hk3_sub : ((k : ℤ) - 3) = ((k - 3 : ℕ) : ℤ) := by omega
        set ωk2 := aducaOmega ρ β μ (a (k - 2)); set ωk3 := aducaOmega ρ β μ (a (k - 3))
        have hωk2 : 0 < ωk2 := aducaOmega_pos hp hμ (ha (k - 2))
        have hωk3 : 0 < ωk3 := aducaOmega_pos hp hμ (ha (k - 3))
        have hθ_rel2 : aducaTheta ρ β μ a (k - 1) * ωk2 = aducaTheta ρ β μ a (k - 2) :=
          aducaTheta_pred_mul_omega hp hμ ha (by omega : 1 ≤ k - 1)
        have hθ_rel3 : aducaTheta ρ β μ a (k - 2) * ωk3 = aducaTheta ρ β μ a (k - 3) :=
          aducaTheta_pred_mul_omega hp hμ ha (by omega : 1 ≤ k - 2)
        have hck3_eq : aducaCoeffC ρ β μ aPrev a ((k - 3 : ℕ) : ℤ) =
            aducaTheta ρ β μ a (k - 3) * aducaPhi β μ aPrev a (k - 3) ^ 2 :=
          aducaCoeffC_natCast_eq_theta_mul_phi_sq hp hμ haPrev ha (k - 3)
        have hD3_eq : Matrix.weightedNorm (concatDiag lam)
            (aducaU lam F gBlock β ρ μ u₀ a (k - 2) - aducaU lam F gBlock β ρ μ u₀ a (k - 3)) =
            D ((k : ℤ) - 3) := by
          dsimp only [D]; rw [show (k : ℤ) - 3 + 1 = ((k - 2 : ℕ) : ℤ) by omega, hk3_sub,
            aducaUAt_natCast, aducaUAt_natCast]
        have hs2_eq : s2 = a (k - 2) * ωk2 / a (k - 1) := by
          dsimp only [s2, ωk2]; rw [hk2_sub, stepAt_natCast]
        have hlip := mul_le_mul_of_nonneg_left (hStep.lip_hatL_pred2 k hk3)
          (mul_nonneg hθk.le (div_nonneg (mul_nonneg (ha (k - 2)).le hωk2.le) (ha (k - 1)).le))
        rw [show (k - 2) - 1 = k - 3 by omega, show θk * (a (k - 2) * ωk2 / a (k - 1)) * (a k *
            localLipHatL lam F (aducaU lam F gBlock β ρ μ u₀ a (k - 2))
              (aducaU lam F gBlock β ρ μ u₀ a (k - 3))) = θk * (a k * s2) * localLipHatL lam F
            (aducaU lam F gBlock β ρ μ u₀ a (k - 2)) (aducaU lam F gBlock β ρ μ u₀ a (k - 3)) by
          rw [hs2_eq]; ring,
          show θk * (a (k - 2) * ωk2 / a (k - 1)) * ((η * Real.sqrt τ / (2 * Real.sqrt 3)) *
            (ωk1 / Real.sqrt (1 + ωk1)) * Real.sqrt (ωk3 / ωk2) * (a (k - 1) / a (k - 2)) *
            aducaPhi β μ aPrev a (k - 3)) = θk * ((η * Real.sqrt τ / (2 * Real.sqrt 3)) *
            (ωk1 / Real.sqrt (1 + ωk1)) * Real.sqrt (ωk3 / ωk2) * ωk2 *
            aducaPhi β μ aPrev a (k - 3)) by
          field_simp [(ha (k - 1)).ne', (ha (k - 2)).ne']] at hlip
        have hsq : (θk * ((η * Real.sqrt τ / (2 * Real.sqrt 3)) * (ωk1 / Real.sqrt (1 + ωk1)) *
            Real.sqrt (ωk3 / ωk2) * ωk2 * aducaPhi β μ aPrev a (k - 3))) ^ 2 =
            (aducaCoeffC ρ β μ aPrev a ((k - 3 : ℕ) : ℤ) / 2) * ((τ / 3) * Bavail) := by
          rw [hck3_eq, ← hθ_rel3, ← hθ_rel2, ← hθ_rel1]; dsimp only [Bavail]
          simp only [mul_pow, div_pow, Real.sq_sqrt hτ0.le,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sq_sqrt (by linarith : 0 ≤ 1 + ωk1), Real.sq_sqrt (div_nonneg hωk3.le hωk2.le)]
          field_simp [hωk2.ne', (by linarith : 1 + ωk1 ≠ 0)]
        have hp_nn : 0 ≤ θk * (a k * s2) := by
          rw [hs2_eq]; have := ha k; have := ha (k - 1); have := ha (k - 2); positivity
        have hq := delayed_quad_of_lip hlam hp hμ haPrev ha (j := k - 2) (by omega)
          (w := uk1 - uk) hp_nn hDk_eq hlip (le_of_eq hsq)
        simpa only [J₄, d2, hk2_sub, hk3_sub, show (k - 2) - 1 = k - 3 by omega,
          aducaUAt_natCast, aducaFtildeAt_natCast, hD3_eq] using hq
    have hneg_quad : θk * ((γ * ωk1 * (1 + β) / (2 * (1 + ωk1) * (1 + β ^ 2)) +
          a k * (1 + β * μ * a (k - 1)) / (2 * β * a (k - 1))) * D (k : ℤ) ^ 2) =
        (Bavail + aducaCoeffC ρ β μ aPrev a (k : ℤ) / 2) * D (k : ℤ) ^ 2 := by
      rw [aducaCoeffC_natCast, hk_sub, stepAt_natCast]; dsimp only [Bavail, θk, ωk1]; rw [hη_sq]
      field_simp [hp.beta_pos.ne', (ha (k - 1)).ne', (by linarith : 1 + ωk1 ≠ 0),
        (by positivity : 1 + β ^ 2 ≠ 0)]; ring
    rw [show θk * (a k * ⟪F uk - aducaFtilde lam F gBlock β ρ μ u₀ a k, uk - uk1⟫_ℝ +
        a k * ⟪aducaFbar lam F gBlock β ρ μ u₀ a k -
          aducaFbar lam F gBlock β ρ μ u₀ a (k - 1), uk - uk1⟫_ℝ -
        (γ * ωk1 * (1 + β) / (2 * (1 + ωk1) * (1 + β ^ 2)) +
          a k * (1 + β * μ * a (k - 1)) / (2 * β * a (k - 1))) *
          Matrix.weightedNorm (concatDiag lam) (uk1 - uk) ^ 2) =
        (J₁ + J₂ + J₃ + J₄) -
          (Bavail + aducaCoeffC ρ β μ aPrev a (k : ℤ) / 2) * D (k : ℤ) ^ 2 by
      rw [mul_sub, hsplit_inner, hDk_eq, hneg_quad]]
    linarith [show (τ / 3) * Bavail + (τ / 3 + (1 - τ)) * Bavail + (τ / 3) * Bavail =
      Bavail by ring]

end Papers.arxiv_2603_29128

end
