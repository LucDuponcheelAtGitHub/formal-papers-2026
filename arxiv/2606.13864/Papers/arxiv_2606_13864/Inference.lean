module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "The
   Generalized Fisher Transformation: Finite-Sample Properties and Inference", arXiv:2606.13864
   (v1), https://arxiv.org/abs/2606.13864. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13864.CovarianceAndInference
public import Papers.arxiv_2606_13864.LocalOrthogonality

/-!
# Asymptotic Correlation Matrices, Combined Corollary 1, and GFT Inference Statistics

This module completes the formalization of `arXiv:2606.13864v1` (*The Generalized Fisher
Transformation: Finite-Sample Properties and Inference* by Ilya Archakov and Peter Reinhard Hansen)
by establishing:

1. The asymptotic correlation matrices $R_\varrho(C)$, $R_\phi(C)$, and $R_\gamma(C)$ of the three
   coordinate vectors (Section 2, lines 170–171 and Section 3, lines 322–340), their equality
   $R_\phi(C) = R_\varrho(C)$, and their diagonalization $R_\varrho(I_n) = R_\phi(I_n) =
   R_\gamma(I_n) = I_d$ at the identity correlation matrix.
2. The combined three-part **Corollary 1** (`cor:secondorderorthogonality`, lines 646–656)
   contrasting the first-order triangle dependence $B_\Delta$ in $V_\varrho(I_n + \Delta)$ and
   $V_\phi(I_n + \Delta)$ with the second-order local orthogonality of $V_\gamma(I_n + \Delta)$.
3. The GFT standardized statistic $Z_{\gamma,T}$ (`eq:Zstats`, line 674) and Wald test
   statistic $W_{\gamma,T} = Z_{\gamma,T}' Z_{\gamma,T}$ (Section 5.4, line 710), together with
   its Mahalanobis quadratic-form representation and identity-matrix whitening/Stein-loss
   identities.

## Main declarations

* `Papers.«arxiv-2606.13864».acorrRho`, `Papers.«arxiv-2606.13864».acorrPhi`,
  `Papers.«arxiv-2606.13864».acorrGft`: asymptotic correlation matrices $R_\varrho(C)$,
  $R_\phi(C)$, $R_\gamma(C)$.
* `Papers.«arxiv-2606.13864».acorrPhi_eq_acorrRho`, `Papers.«arxiv-2606.13864».acorrGft_one`:
  invariance $R_\phi(C) = R_\varrho(C)$ and identity-matrix diagonalization $R_\gamma(I_n) = I_d$.
* `Papers.«arxiv-2606.13864».corollary_secondOrderOrthogonality`: combined three-part Corollary 1.
* `Papers.«arxiv-2606.13864».zStatGft`, `Papers.«arxiv-2606.13864».waldStatGft`,
  `Papers.«arxiv-2606.13864».waldStatGft_eq_mahalanobis`: GFT standardized estimation-error
  statistic and Wald test statistic.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 2 (lines 170–171), Section 3 (lines 322–340), and Supplement Section S.3.2
    (line 1066): asymptotic correlation matrices $R_\varrho(C)$, $R_\phi(C)$, $R_\gamma(C)$.
  * Section 4.2 (`cor:secondorderorthogonality`, lines 646–656): combined Corollary 1.
  * Section 5.1 (`eq:Zstats`, lines 669–676) and Section 5.4 (line 710): standardized
    statistic $Z_{\gamma,T}$ and Wald statistic $W_{\gamma,T}$.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology Asymptotics
open scoped MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_13864

/-! ### 1. Asymptotic Correlation Matrices $R_\varrho(C)$, $R_\phi(C)$, and $R_\gamma(C)$ -/

/-- Asymptotic correlation matrix $R_\varrho(C) = \mathrm{corr}(V_\varrho(C))$ of the raw sample
correlation vector $\sqrt{T}(\hat{\varrho} - \varrho)$. -/
@[expose]
def acorrRho {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  Matrix.covToCorr (avarRho C κ)

theorem acorrRho_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    acorrRho C κ = Matrix.covToCorr (avarRho C κ) :=
  rfl

/-- Asymptotic correlation matrix $R_\phi(C) = \mathrm{corr}(V_\phi(C))$ of the element-wise
Fisher-transformed sample correlation vector $\sqrt{T}(\hat{\phi} - \phi)$. -/
@[expose]
def acorrPhi {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  Matrix.covToCorr (avarPhi C κ)

theorem acorrPhi_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    acorrPhi C κ = Matrix.covToCorr (avarPhi C κ) :=
  rfl

/-- Asymptotic correlation matrix $R_\gamma(C) = \mathrm{corr}(V_\gamma(C))$ of the GFT coordinate
vector $\sqrt{T}(\hat{\gamma} - \gamma)$. -/
@[expose]
def acorrGft {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  Matrix.covToCorr (avarGft C κ)

theorem acorrGft_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    acorrGft C κ = Matrix.covToCorr (avarGft C κ) :=
  rfl

/-- **Equality of asymptotic correlation matrices $R_\phi(C) = R_\varrho(C)$**
(Section 3, line 254 and Supplement Section S.3.2, line 1066). -/
theorem acorrPhi_eq_acorrRho {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (κ : ℝ) :
    acorrPhi C κ = acorrRho C κ :=
  covToCorr_avarPhi_eq_covToCorr_avarRho hC κ

private lemma covToCorr_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 < c) :
    Matrix.covToCorr (c • (1 : Matrix ι ι ℝ)) = 1 := by
  ext p q
  rw [Matrix.covToCorr_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  · simp [Matrix.one_apply_ne hpq]

/-- At $C = I_n$, for $1 + \kappa > 0$, $R_\varrho(I_n) = I_d$. -/
@[simp, grind =]
theorem acorrRho_one (n : ℕ) {κ : ℝ} (hκ : 0 < 1 + κ) :
    acorrRho (1 : Matrix (Fin n) (Fin n) ℝ) κ = 1 := by
  rw [acorrRho_def, avarRho_one, covToCorr_smul_one hκ]

/-- At $C = I_n$, for $1 + \kappa > 0$, $R_\phi(I_n) = I_d$. -/
@[simp, grind =]
theorem acorrPhi_one (n : ℕ) {κ : ℝ} (hκ : 0 < 1 + κ) :
    acorrPhi (1 : Matrix (Fin n) (Fin n) ℝ) κ = 1 := by
  rw [acorrPhi_def, avarPhi_one, covToCorr_smul_one hκ]

/-- At $C = I_n$, for $1 + \kappa > 0$, $R_\gamma(I_n) = I_d$. -/
@[simp, grind =]
theorem acorrGft_one (n : ℕ) {κ : ℝ} (hκ : 0 < 1 + κ) :
    acorrGft (1 : Matrix (Fin n) (Fin n) ℝ) κ = 1 := by
  rw [acorrGft_def, avarGft_one, covToCorr_smul_one hκ]

/-! ### 2. Combined Corollary 1 (Section 4.2, lines 646–656) -/

/-- **Corollary 1 (`cor:secondorderorthogonality`, combined three-part asymptotic expansion)**:
for $C = I_n + \Delta$ with symmetric zero-diagonal perturbations $\Delta$ as $\|\Delta\|_2 \to 0$:
1. $V_\varrho(I_n + \Delta) = (1 + \kappa)(I_d + B_\Delta) + O(\|\Delta\|_2^2)$,
2. $V_\phi(I_n + \Delta) = (1 + \kappa)(I_d + B_\Delta) + O(\|\Delta\|_2^2)$,
3. $V_\gamma(I_n + \Delta) = (1 + \kappa) I_d + O(\|\Delta\|_2^2)$ in spectral norm. -/
theorem corollary_secondOrderOrthogonality (n : ℕ) (κ : ℝ) :
    ((fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        avarRho (1 + Δ.1) κ - (1 + κ) • (1 + triangleDepMatrix Δ.1))
        =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩]
        (fun Δ ↦ ‖Δ.1‖ ^ 2)) ∧
    ((fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        avarPhi (1 + Δ.1) κ - (1 + κ) • (1 + triangleDepMatrix Δ.1))
        =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩]
        (fun Δ ↦ ‖Δ.1‖ ^ 2)) ∧
    ((fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        avarGft (1 + Δ.1) κ -
          (1 + κ) • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ))
        =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩]
        (fun Δ ↦ ‖Δ.1‖ ^ 2)) :=
  ⟨isBigO_avarRho_one_add_sub n κ, isBigO_avarPhi_one_add_sub n κ, isBigO_avarGft_one_add_sub n κ⟩

/-! ### 3. Section 5: GFT Standardized Statistic $Z_{\gamma,T}$ and Wald Statistic $W_{\gamma,T}$ -/

/-- Standardized GFT estimation-error statistic
$Z_{\gamma,T} = \sqrt{T}\,[V_\gamma(\hat{C})]^{-1/2}(\hat{\gamma} - \gamma)$ (Eq. (3),
line 674). -/
@[expose]
def zStatGft {n : ℕ} (T : ℕ) (C_hat C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    StrictLowerTri n → ℝ :=
  standardizedStat T (avarGft C_hat κ) (gftVec C_hat) (gftVec C)

theorem zStatGft_def {n : ℕ} (T : ℕ) (C_hat C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    zStatGft T C_hat C κ =
      standardizedStat T (avarGft C_hat κ) (gftVec C_hat) (gftVec C) :=
  rfl

@[simp, grind =]
theorem zStatGft_apply {n : ℕ} (T : ℕ) (C_hat C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ)
    (p : StrictLowerTri n) :
    zStatGft T C_hat C κ p =
      Real.sqrt T * (Matrix.posDefInvSqrt (avarGft C_hat κ) *ᵥ (gftVec C_hat - gftVec C)) p :=
  rfl

@[simp, grind =]
theorem zStatGft_self {n : ℕ} (T : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    zStatGft T C C κ = 0 :=
  standardizedStat_self T (avarGft C κ) (gftVec C)

/-- Wald test statistic $W_{\gamma,T} = Z_{\gamma,T}' Z_{\gamma,T}$ for testing $H_0 : C = C_0$
in Generalized Fisher Transformation coordinates $\gamma$ (Section 5.4, line 710). -/
@[expose]
def waldStatGft {n : ℕ} (T : ℕ) (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) : ℝ :=
  waldStat T (avarGft C_hat κ) (gftVec C_hat) (gftVec C₀)

theorem waldStatGft_def {n : ℕ} (T : ℕ) (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    waldStatGft T C_hat C₀ κ =
      waldStat T (avarGft C_hat κ) (gftVec C_hat) (gftVec C₀) :=
  rfl

theorem waldStatGft_eq_dotProduct_zStatGft {n : ℕ} (T : ℕ)
    (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    waldStatGft T C_hat C₀ κ = zStatGft T C_hat C₀ κ ⬝ᵥ zStatGft T C_hat C₀ κ :=
  rfl

/-- The GFT Wald test statistic $W_{\gamma,T}$ is always nonnegative. -/
theorem waldStatGft_nonneg {n : ℕ} (T : ℕ) (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    0 ≤ waldStatGft T C_hat C₀ κ :=
  waldStat_nonneg T (avarGft C_hat κ) (gftVec C_hat) (gftVec C₀)

/-- Under the exact null plug-in $\hat{C} = C_0$, $W_{\gamma,T} = 0$. -/
@[simp, grind =]
theorem waldStatGft_self {n : ℕ} (T : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    waldStatGft T C C κ = 0 :=
  waldStat_self T (avarGft C κ) (gftVec C)

/-- **Mahalanobis quadratic-form representation of $W_{\gamma,T}$**: when $V_\gamma(\hat{C})$ is
positive definite,
$W_{\gamma,T} = T(\hat{\gamma} - \gamma_0)' [V_\gamma(\hat{C})]^{-1} (\hat{\gamma} - \gamma_0)$. -/
theorem waldStatGft_eq_mahalanobis {n : ℕ} (T : ℕ) {C_hat : Matrix (Fin n) (Fin n) ℝ}
    (C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (hV : (avarGft C_hat κ).PosDef) :
    waldStatGft T C_hat C₀ κ =
      (T : ℝ) * ((gftVec C_hat - gftVec C₀) ⬝ᵥ
        ((avarGft C_hat κ)⁻¹ *ᵥ (gftVec C_hat - gftVec C₀))) :=
  waldStat_eq_mahalanobis T hV (gftVec C_hat) (gftVec C₀)

/-- At $C = I_n$ with $1 + \kappa > 0$, $V_\gamma(I_n) = (1 + \kappa) I_d$ is positive definite. -/
theorem posDef_avarGft_one (n : ℕ) {κ : ℝ} (hκ : 0 < 1 + κ) :
    (avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ).PosDef := by
  rw [avarGft_one]
  exact Matrix.PosDef.one.smul hκ

/-- At $C = I_n$ with $1 + \kappa > 0$, $[V_\gamma(I_n)]^{-1/2}$ is a valid whitening matrix for
$V_\gamma(I_n)$. -/
theorem isWhiteningMatrix_avarGft_one (n : ℕ) {κ : ℝ} (hκ : 0 < 1 + κ) :
    Matrix.IsWhiteningMatrix
      (avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ)
      (Matrix.posDefInvSqrt (avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ)) :=
  isWhiteningMatrix_posDefInvSqrt (posDef_avarGft_one n hκ)

/-- At $C = I_n$ with $1 + \kappa > 0$, the Stein loss $L(V_\gamma(I_n), V_\gamma(I_n))$
vanishes. -/
theorem steinLoss_avarGft_one (n : ℕ) {κ : ℝ} (hκ : 0 < 1 + κ) :
    steinLoss
      (avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ)
      (avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ) = 0 :=
  steinLoss_self (posDef_avarGft_one n hκ)

end Papers.arxiv_2606_13864
