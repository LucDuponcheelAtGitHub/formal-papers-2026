module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25950.NonlinearExamples
public import Papers.arxiv_2607_25950.StochasticVariances
public import Papers.arxiv_2607_25950.TrapezoidDiscretization

/-!
# Stochastic Variance Errata Counterexamples and Discrete Additive Gaussian Noise

This module formalizes companion stochastic analysis results for Section 2.3 (ll. 367, 375) and
Section 3.1 (ll. 445–448, 481–484) of Christopher W. Curtis and David M. Bortz, *Weak-form
Extended Dynamic Mode Decomposition* (`arXiv:2607.25950v1`):

1. **Full-rank Wiener-space counterexamples to `main.tex` ll. 367 and 375**: constructs a genuine
   3-dimensional standard Brownian motion (`exists_isStandardBrownianVec 3`) with $\mathbf{A} = 0$,
   full-rank square $\mathbf{C} = \mathbf{I}_3$, $p = 2$, $r = 1$, $t_f = 1$, and $c_k = 1/2$,
   refuting both displayed variance formulas on ll. 367 and 375 (which omit the $1/4$ Jacobian
   square, integrate over $[0, 1]^2$ on l. 367, mix $c_k$ and $c_n$, and trace over all $d$
   coordinates instead of taking the $(n, n)$ entry).
2. **Discrete additive Gaussian noise on linear coordinate observables (`canonicalCoordDict ℝ`)**:
   for $\mathbf{y}_j = \mathbf{y}_j^{(\mathrm{tr})} + \sigma \boldsymbol{\epsilon}_j$ with
   independent $\mathcal{N}(0, 1)$ coordinate noise $\epsilon_{jn}$ (Section 3.1, l. 483), proves
   exact unbiasedness on `canonicalCoordDict ℝ` together with the exact Trapezoid-Rule variances
   $\mathrm{Var}((\mathbf{G}_d)_{kn}) = \sigma^2 \sum_j (\delta t\, w_j\, \psi_k(j\delta t))^2$
   and $\mathrm{Var}((\mathbf{D}_d)_{kn}) =
   \sigma^2 \sum_j (\delta t\, w_j\, \dot{\psi}_k(j\delta t))^2$, plus interior-sum forms.
3. **Section 3.1 nonlinear monomial dictionary bias (`bivarMonomialDict nOrd`,
   $2 \le n_{\mathrm{ord}}$)**: for Section 3.1's bivariate monomial dictionary (e.g.
   $N_{\mathrm{ord}} = 5$ on `main.tex` ll. 447, 481), proves that the quadratic observable
   `bivarMonomial 2 0` ($x_0^2$) acquires an additive-noise expectation shift
   $+\sigma^2 \sum_j \delta t\, w_j\, \psi_k(j\,\delta t)$ in `wedmdDiscreteGram` (strictly
   nonzero whenever $\sigma \ne 0$ and the nonnegative test-function weights have a positive
   sample), whereas `wedmdDiscreteDeriv` has expectation shift
   $+\sigma^2 \sum_j \delta t\, w_j\, \dot{\psi}_k(j\,\delta t)$, which cancels whenever the
   discrete derivative weights sum to zero.

## Main declarations

- `sdeLinear_variance_paper_formulas_counterexample`.
- `wedmdDiscreteGram_additiveNoise_expectation`, `wedmdDiscreteDeriv_additiveNoise_expectation`,
  `wedmdDiscreteGram_additiveNoise_variance`, `wedmdDiscreteDeriv_additiveNoise_variance`,
  `wedmdDiscreteGram_additiveNoise_variance_interior`,
  `wedmdDiscreteDeriv_additiveNoise_variance_interior`.
- `wedmdDiscreteGram_bivarMonomialDict_two_zero_expectation`,
  `wedmdDiscreteGram_bivarMonomialDict_two_zero_biased`,
  `wedmdDiscreteGram_bivarMonomialDict_two_zero_biased_of_pos_node`,
  `wedmdDiscreteDeriv_bivarMonomialDict_two_zero_expectation`,
  `wedmdDiscreteDeriv_bivarMonomialDict_two_zero_unbiased_of_sum_eq_zero`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2.3, counterexamples refuting the printed variance formulas (ll. 367, 375):
  `sdeLinear_variance_paper_formulas_counterexample`.
- Section 3.1, discrete additive Gaussian noise $\mathbf{y}_j = \mathbf{y}_j^{(\mathrm{tr})} +
  \sigma \boldsymbol{\epsilon}_j$, $\epsilon_{jn} \sim \mathcal{N}(0, 1)$, on linear vs.
  bivariate monomial observables (ll. 445–448, 481–484):
  `wedmdDiscreteGram_additiveNoise_expectation`, `wedmdDiscreteDeriv_additiveNoise_expectation`,
  `wedmdDiscreteGram_additiveNoise_variance`, `wedmdDiscreteDeriv_additiveNoise_variance`,
  `wedmdDiscreteGram_additiveNoise_variance_interior`,
  `wedmdDiscreteDeriv_additiveNoise_variance_interior`,
  `wedmdDiscreteGram_bivarMonomialDict_two_zero_expectation`,
  `wedmdDiscreteGram_bivarMonomialDict_two_zero_biased`,
  `wedmdDiscreteGram_bivarMonomialDict_two_zero_biased_of_pos_node`,
  `wedmdDiscreteDeriv_bivarMonomialDict_two_zero_expectation`,
  `wedmdDiscreteDeriv_bivarMonomialDict_two_zero_unbiased_of_sum_eq_zero`.

## Formalization Notes

- Refutes the printed formulas for $\mathrm{Var}(\mathbf{G}_{kn})$ (p. 7, l. 367) and
  $\mathrm{Var}(\mathbf{D}_{kn})$ (p. 7, l. 375) of `arXiv:2607.25950v1` on a genuine 3D standard
  Brownian motion with full-rank square $\mathbf{C} = \mathbf{I}_3$ in
  `sdeLinear_variance_paper_formulas_counterexample`.
-/

public section

namespace Papers.arxiv_2607_25950

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Full-Rank Wiener-Space Counterexample to `main.tex` ll. 367 and 375 -/

section VarianceErrataCounterexamples

/-- **Full-rank Wiener-space counterexample refuting `main.tex` ll. 367 and 375**:
on a genuine 3-dimensional standard Brownian motion (`exists_isStandardBrownianVec 3`) with
$\mathbf{A} = 0$, invertible (full-rank square) $\mathbf{C} = \mathbf{I}_3$, $p = 2$, $r = 1$,
$t_f = 1$, and $c_k = 1/2$ for all $k \in \mathrm{Fin}\,3$:
1. The exact entry variance $\mathrm{Var}(\mathbf{G}_{00})$ is strictly smaller than the
   displayed RHS on l. 367 ($r^2 \int_0^1 \int_0^1 \tilde{\psi}_2(\tau_1)\tilde{\psi}_2(\tau_2)
   \mathbb{E}[\tilde{\mathbf{y}}(c_0 + \frac{r}{2}\tau_1)^T
   \tilde{\mathbf{y}}(c_0 + \frac{r}{2}\tau_2)]\,d\tau_2\,d\tau_1$), refuting l. 367.
2. The exact entry variance $\mathrm{Var}(\mathbf{D}_{00})$ is strictly positive and strictly
   smaller than the displayed RHS on l. 375 (which equals $3\,\mathrm{Var}(\mathbf{D}_{00})$),
   refuting l. 375. -/
theorem sdeLinear_variance_paper_formulas_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin 3)),
      IsStandardBrownianVec W P ∧
      let A : Matrix (Fin 3) (Fin 3) ℝ := 0
      let C : Matrix (Fin 3) (Fin 3) ℝ := 1
      let x : EuclideanSpace ℝ (Fin 3) := 0
      let c : Fin 3 → ℝ := fun _ ↦ 1 / 2
      IsUnit C.det ∧
      Var[fun ω ↦ wedmdGramMatrix (1 : ℝ) (fun j ↦ wedmdTestFunc 2 1 (c j)) (canonicalCoordDict ℝ)
          (fun t ↦ sdeLinearFlow A C W x t ω) 0 0; P] ≠
        (1 : ℝ) ^ 2 * ∫ τ₁ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1,
          wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
            ∫ ω, dotProduct (sdeLinearFluct A C W x (c 0 + 1 / 2 * τ₁) ω)
              (sdeLinearFluct A C W x (c 0 + 1 / 2 * τ₂) ω) ∂P ∧
      Var[fun ω ↦ wedmdDerivMatrix (1 : ℝ) (fun j ↦ wedmdTestFunc 2 1 (c j)) (canonicalCoordDict ℝ)
          (fun t ↦ sdeLinearFlow A C W x t ω) 0 0; P] ≠
        ∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
          deriv (wedmdRefBump 2) τ₁ * deriv (wedmdRefBump 2) τ₂ *
            ∫ ω, dotProduct (sdeLinearFluct A C W x (c 0 + 1 / 2 * τ₁) ω)
              (sdeLinearFluct A C W x (c 0 + 1 / 2 * τ₂) ω) ∂P := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 3
  refine ⟨Ω, mΩ, P, W, hW, ?_⟩
  dsimp only
  let A0 : Matrix (Fin 3) (Fin 3) ℝ := 0
  let C1 : Matrix (Fin 3) (Fin 3) ℝ := 1
  let x0 : EuclideanSpace ℝ (Fin 3) := 0
  have hunit : IsUnit C1.det := by simp [C1]
  have hcov_coord : ∀ (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (n : Fin 3),
      ∫ ω, sdeLinearFluct A0 C1 W x0 t₁ ω n * sdeLinearFluct A0 C1 W x0 t₂ ω n ∂P =
        min t₁ t₂ := by
    intro t₁ t₂ ht₁ ht₂ n
    rw [integral_sdeLinearFluct_coord_mul hW A0 C1 x0 ht₁ ht₂ n n]
    simp [A0, C1]
  have hcov_dot : ∀ (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂),
      ∫ ω, dotProduct (sdeLinearFluct A0 C1 W x0 t₁ ω) (sdeLinearFluct A0 C1 W x0 t₂ ω) ∂P =
        3 * min t₁ t₂ := by
    intro t₁ t₂ ht₁ ht₂
    rw [integral_sdeLinearFluct_dotProduct_eq_trace hW A0 C1 x0 ht₁ ht₂]
    simp [A0, C1, Matrix.trace, Matrix.diag_apply, mul_comm]
  have hG_neq :
      Var[fun ω ↦ wedmdGramMatrix (1 : ℝ) (fun _ : Fin 3 ↦ wedmdTestFunc 2 1 (1 / 2))
          (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A0 C1 W x0 t ω) 0 0; P] ≠
        (1 : ℝ) ^ 2 * ∫ τ₁ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1,
          wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
            ∫ ω, dotProduct (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω)
              (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω) ∂P := by
    rw [variance_wedmdGramMatrix_testFunc_sdeLinearFlow hW A0 C1 x0 (by norm_num : (0 : ℝ) < 2)
      zero_lt_one zero_le_one (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 0 0]
    have hmass_pos : 0 < ∫ τ in (0 : ℝ)..1, wedmdRefBump 2 τ :=
      integral_wedmdRefBump_Icc_zero_one_pos (by norm_num)
    let M0 : ℝ := ∫ τ in (0 : ℝ)..1, wedmdRefBump 2 τ
    have hfull : ∫ τ in (-1 : ℝ)..1, wedmdRefBump 2 τ = 2 * M0 :=
      integral_wedmdRefBump_eq_two_mul (by norm_num : (0 : ℝ) ≤ 2)
    have hG_upper :
        (1 ^ 2 / 4 : ℝ) * ∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
          wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
            ∫ ω, sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω 0 *
              sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω 0 ∂P ≤ M0 ^ 2 := by
      have hle_inner : ∀ τ₁ ∈ Icc (-1 : ℝ) 1,
          (∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
            ∫ ω, sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω 0 *
              sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω 0 ∂P) ≤
          wedmdRefBump 2 τ₁ * (2 * M0) := by
        intro τ₁ hτ₁
        have ht1 : 0 ≤ 1 / 2 + 1 / 2 * τ₁ := by linarith [hτ₁.1]
        have hrew : (∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
            ∫ ω, sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω 0 *
              sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω 0 ∂P) =
            ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
              min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂) :=
          intervalIntegral.integral_congr fun τ₂ hτ₂ ↦ by
            rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ₂
            rw [hcov_coord _ _ ht1 (by linarith [hτ₂.1]) 0]
        rw [hrew, ← hfull, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun τ₂ hτ₂ ↦ ?_
        · exact ((continuous_const.mul (continuous_wedmdRefBump (by norm_num))).mul
            (continuous_const.min (by fun_prop))).intervalIntegrable (-1) 1
        · exact (continuous_const.mul
            (continuous_wedmdRefBump (by norm_num))).intervalIntegrable (-1) 1
        · have hmin_le : min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂) ≤ 1 :=
            (min_le_left _ _).trans (by linarith [hτ₁.2])
          have hnn : 0 ≤ wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ :=
            mul_nonneg (wedmdRefBump_nonneg 2 τ₁) (wedmdRefBump_nonneg 2 τ₂)
          nlinarith
      have houter_le :
          (∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
            ∫ ω, sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω 0 *
              sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω 0 ∂P) ≤
          ∫ τ₁ in (-1 : ℝ)..1, wedmdRefBump 2 τ₁ * (2 * M0) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ hle_inner
        · have hg_maps : MapsTo (fun τ : ℝ ↦ 1 / 2 + 1 / 2 * τ) (Icc (-1 : ℝ) 1) (Icc 0 1) :=
            fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have hrew : (fun τ₁ ↦ ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
              ∫ ω, sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω 0 *
                sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω 0 ∂P) =
              fun τ₁ ↦ wedmdRefBump 2 τ₁ * ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump 2 τ₂ *
                ∫ ω, sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω 0 *
                  sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω 0 ∂P := by
            ext τ₁; rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun τ₂ _ ↦ by ring
          rw [hrew]
          exact ((continuous_wedmdRefBump (by norm_num)).continuousOn.mul
            ((continuousOn_sdeCov_outer hW A0 C1 x0 zero_le_one (by norm_num : (-1 : ℝ) ≤ 1)
              (wedmdRefBump 2) (continuous_wedmdRefBump (by norm_num)).continuousOn
              (fun τ ↦ 1 / 2 + 1 / 2 * τ) (by fun_prop) hg_maps 0 0).comp
              (by fun_prop : ContinuousOn (fun τ ↦ 1 / 2 + 1 / 2 * τ) (Icc (-1 : ℝ) 1))
              hg_maps)).intervalIntegrable_of_Icc (by norm_num)
        · exact ((continuous_wedmdRefBump (by norm_num)).mul continuous_const).intervalIntegrable
            (-1) 1
      rw [intervalIntegral.integral_mul_const, hfull] at houter_le
      nlinarith
    have hpaper_lower :
        (3 / 2 : ℝ) * M0 ^ 2 ≤
          (1 : ℝ) ^ 2 * ∫ τ₁ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1,
            wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
              ∫ ω, dotProduct (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω)
                (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω) ∂P := by
      have hge_inner : ∀ τ₁ ∈ Icc (0 : ℝ) 1,
          (3 / 2 : ℝ) * wedmdRefBump 2 τ₁ * M0 ≤
            ∫ τ₂ in (0 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
              (3 * min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂)) := by
        intro τ₁ hτ₁
        rw [show (3 / 2 : ℝ) * wedmdRefBump 2 τ₁ * M0 =
            ∫ τ₂ in (0 : ℝ)..1, (3 / 2 : ℝ) * wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ by
              simp only [M0, ← intervalIntegral.integral_const_mul]]
        refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun τ₂ hτ₂ ↦ ?_
        · exact (continuous_const.mul
            (continuous_wedmdRefBump (by norm_num))).intervalIntegrable 0 1
        · exact ((continuous_const.mul (continuous_wedmdRefBump (by norm_num))).mul
            (continuous_const.mul (continuous_const.min (by fun_prop)))).intervalIntegrable 0 1
        · have hmin_ge : (1 / 2 : ℝ) ≤ min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂) :=
            le_min (by linarith [hτ₁.1]) (by linarith [hτ₂.1])
          have hnn : 0 ≤ wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ :=
            mul_nonneg (wedmdRefBump_nonneg 2 τ₁) (wedmdRefBump_nonneg 2 τ₂)
          nlinarith
      have hcongr_outer :
          (∫ τ₁ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
            ∫ ω, dotProduct (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω)
              (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω) ∂P) =
          ∫ τ₁ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
            (3 * min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂)) := by
        refine intervalIntegral.integral_congr fun τ₁ hτ₁ ↦
          intervalIntegral.integral_congr fun τ₂ hτ₂ ↦ ?_
        rw [uIcc_of_le zero_le_one] at hτ₁ hτ₂
        rw [hcov_dot _ _ (by linarith [hτ₁.1]) (by linarith [hτ₂.1])]
      have hge_outer :
          ∫ τ₁ in (0 : ℝ)..1, (3 / 2 : ℝ) * wedmdRefBump 2 τ₁ * M0 ≤
            ∫ τ₁ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
              (3 * min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂)) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ hge_inner
        · exact ((continuous_const.mul (continuous_wedmdRefBump (by norm_num))).mul
            continuous_const).intervalIntegrable 0 1
        · have hrew : (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..1, wedmdRefBump 2 τ₁ * wedmdRefBump 2 τ₂ *
              (3 * min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂))) =
              fun τ₁ ↦ wedmdRefBump 2 τ₁ * (3 * ∫ τ₂ in (0 : ℝ)..1, wedmdRefBump 2 τ₂ *
                min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂)) := by
            ext τ₁
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun τ₂ _ ↦ by ring
          rw [hrew]
          have hcont_min : Continuous (fun τ₁ : ℝ ↦ ∫ τ₂ in (0 : ℝ)..1, wedmdRefBump 2 τ₂ *
              min (1 / 2 + 1 / 2 * τ₁) (1 / 2 + 1 / 2 * τ₂)) := by
            refine Metric.continuous_iff.mpr fun t₀ ε hε ↦ ?_
            refine ⟨ε, hε, fun t ht ↦ ?_⟩
            have hc1 : Continuous (fun τ₂ ↦ wedmdRefBump 2 τ₂ *
                min (1 / 2 + 1 / 2 * t) (1 / 2 + 1 / 2 * τ₂)) :=
              (continuous_wedmdRefBump (by norm_num)).mul (continuous_const.min (by fun_prop))
            have hc0 : Continuous (fun τ₂ ↦ wedmdRefBump 2 τ₂ *
                min (1 / 2 + 1 / 2 * t₀) (1 / 2 + 1 / 2 * τ₂)) :=
              (continuous_wedmdRefBump (by norm_num)).mul (continuous_const.min (by fun_prop))
            rw [Real.dist_eq, ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
              (hc0.intervalIntegrable 0 1)]
            have hbd : ∀ τ₂ ∈ uIoc (0 : ℝ) 1,
                ‖wedmdRefBump 2 τ₂ * min (1 / 2 + 1 / 2 * t) (1 / 2 + 1 / 2 * τ₂) -
                  wedmdRefBump 2 τ₂ * min (1 / 2 + 1 / 2 * t₀) (1 / 2 + 1 / 2 * τ₂)‖ ≤
                  |t - t₀| / 2 := by
              intro τ₂ _
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
              have hb1 : |wedmdRefBump 2 τ₂| ≤ 1 := by
                rw [abs_of_nonneg (wedmdRefBump_nonneg 2 τ₂)]
                exact wedmdRefBump_le_one (by norm_num) τ₂
              have hb2 : |min (1 / 2 + 1 / 2 * t) (1 / 2 + 1 / 2 * τ₂) -
                  min (1 / 2 + 1 / 2 * t₀) (1 / 2 + 1 / 2 * τ₂)| ≤ |t - t₀| / 2 := by
                rw [abs_le]
                have hdt := le_abs_self (t - t₀)
                have hdt' := neg_abs_le (t - t₀)
                constructor
                · have h1 : min (1 / 2 + 1 / 2 * t₀) (1 / 2 + 1 / 2 * τ₂) - |t - t₀| / 2 ≤
                      min (1 / 2 + 1 / 2 * t) (1 / 2 + 1 / 2 * τ₂) :=
                    le_min (by linarith [min_le_left (1 / 2 + 1 / 2 * t₀) (1 / 2 + 1 / 2 * τ₂)])
                      (by linarith [min_le_right (1 / 2 + 1 / 2 * t₀) (1 / 2 + 1 / 2 * τ₂),
                        abs_nonneg (t - t₀)])
                  linarith
                · have h2 : min (1 / 2 + 1 / 2 * t) (1 / 2 + 1 / 2 * τ₂) - |t - t₀| / 2 ≤
                      min (1 / 2 + 1 / 2 * t₀) (1 / 2 + 1 / 2 * τ₂) :=
                    le_min (by linarith [min_le_left (1 / 2 + 1 / 2 * t) (1 / 2 + 1 / 2 * τ₂)])
                      (by linarith [min_le_right (1 / 2 + 1 / 2 * t) (1 / 2 + 1 / 2 * τ₂),
                        abs_nonneg (t - t₀)])
                  linarith
              calc |wedmdRefBump 2 τ₂| *
                  |min (1 / 2 + 1 / 2 * t) (1 / 2 + 1 / 2 * τ₂) -
                    min (1 / 2 + 1 / 2 * t₀) (1 / 2 + 1 / 2 * τ₂)|
                  ≤ 1 * (|t - t₀| / 2) := mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one
                _ = |t - t₀| / 2 := one_mul _
            have hn := intervalIntegral.norm_integral_le_of_norm_le_const hbd
            rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hn
            rw [Real.dist_eq] at ht
            linarith [abs_nonneg (t - t₀)]
          exact ((continuous_wedmdRefBump (by norm_num)).mul
            (continuous_const.mul hcont_min)).intervalIntegrable 0 1
      rw [hcongr_outer]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hge_outer
      nlinarith
    have hM0_sq_pos : 0 < M0 ^ 2 := sq_pos_of_pos hmass_pos
    linarith
  have hD_neq :
      Var[fun ω ↦ wedmdDerivMatrix (1 : ℝ) (fun _ : Fin 3 ↦ wedmdTestFunc 2 1 (1 / 2))
          (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A0 C1 W x0 t ω) 0 0; P] ≠
        ∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
          deriv (wedmdRefBump 2) τ₁ * deriv (wedmdRefBump 2) τ₂ *
            ∫ ω, dotProduct (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω)
              (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω) ∂P := by
    have hsum := sum_variance_wedmdDerivMatrix_testFunc_sdeLinearFlow
      (c := fun _ : Fin 3 ↦ 1 / 2) hW A0 C1 x0
      (by norm_num : (1 : ℝ) < 2) zero_lt_one zero_le_one (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (0 : Fin 3)
    have hvar_eq : ∀ n : Fin 3,
        Var[fun ω ↦ wedmdDerivMatrix (1 : ℝ) (fun _ : Fin 3 ↦ wedmdTestFunc 2 1 (1 / 2))
            (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A0 C1 W x0 t ω) 0 n; P] =
          Var[fun ω ↦ wedmdDerivMatrix (1 : ℝ) (fun _ : Fin 3 ↦ wedmdTestFunc 2 1 (1 / 2))
            (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A0 C1 W x0 t ω) 0 0; P] := by
      intro n
      rw [variance_wedmdDerivMatrix_testFunc_sdeLinearFlow hW A0 C1 x0 (by norm_num : (1 : ℝ) < 2)
        zero_lt_one zero_le_one (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 0 n,
        variance_wedmdDerivMatrix_testFunc_sdeLinearFlow hW A0 C1 x0 (by norm_num : (1 : ℝ) < 2)
        zero_lt_one zero_le_one (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 0 0]
      refine intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ intervalIntegral.integral_congr
        fun τ₂ hτ₂ ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ₁ hτ₂
      rw [hcov_coord _ _ (by linarith [hτ₁.1]) (by linarith [hτ₂.1]) n,
        hcov_coord _ _ (by linarith [hτ₁.1]) (by linarith [hτ₂.1]) 0]
    have hpaper_eq_three :
        (∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
          deriv (wedmdRefBump 2) τ₁ * deriv (wedmdRefBump 2) τ₂ *
            ∫ ω, dotProduct (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₁) ω)
              (sdeLinearFluct A0 C1 W x0 (1 / 2 + 1 / 2 * τ₂) ω) ∂P) =
        3 * Var[fun ω ↦ wedmdDerivMatrix (1 : ℝ) (fun _ : Fin 3 ↦ wedmdTestFunc 2 1 (1 / 2))
            (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A0 C1 W x0 t ω) 0 0; P] := by
      rw [← hsum, Fin.sum_univ_three, hvar_eq 1, hvar_eq 2]
      ring
    have hvar_pos :
        0 < Var[fun ω ↦ wedmdDerivMatrix (1 : ℝ) (fun _ : Fin 3 ↦ wedmdTestFunc 2 1 (1 / 2))
            (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A0 C1 W x0 t ω) 0 0; P] := by
      let ψ0 : ℝ → ℝ := wedmdTestFunc 2 1 (1 / 2)
      have hψ0_cd : ContDiff ℝ 1 ψ0 :=
        contDiff_one_wedmdTestFunc (by norm_num) 1 zero_lt_one (1 / 2)
      have hψ0_0 : ψ0 0 = 0 :=
        wedmdTestFunc_zero_of_mem_Icc (by norm_num) zero_lt_one (by norm_num)
      have hψ0_1 : ψ0 1 = 0 :=
        wedmdTestFunc_tf_of_mem_Icc (by norm_num) zero_lt_one (by norm_num)
      have hvar_eq_sq :
          Var[fun ω ↦ wedmdDerivMatrix (1 : ℝ) (fun _ : Fin 3 ↦ ψ0)
              (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A0 C1 W x0 t ω) 0 0; P] =
            ∫ s in (0 : ℝ)..1, (ψ0 s) ^ 2 := by
        rw [variance_wedmdDerivMatrix_sdeLinearFlow hW A0 C1 x0 zero_le_one (fun _ ↦ hψ0_cd) 0 0]
        have hinner_ibp : ∀ t₁ ∈ uIcc (0 : ℝ) 1,
            (∫ t₂ in (0 : ℝ)..1, deriv ψ0 t₁ * deriv ψ0 t₂ *
              ∫ ω, sdeLinearFluct A0 C1 W x0 t₁ ω 0 * sdeLinearFluct A0 C1 W x0 t₂ ω 0 ∂P) =
            -(deriv ψ0 t₁ * ∫ s in (0 : ℝ)..t₁, ψ0 s) := by
          intro t₁ ht₁
          rw [uIcc_of_le zero_le_one] at ht₁
          have hrew : (∫ t₂ in (0 : ℝ)..1, deriv ψ0 t₁ * deriv ψ0 t₂ *
              ∫ ω, sdeLinearFluct A0 C1 W x0 t₁ ω 0 * sdeLinearFluct A0 C1 W x0 t₂ ω 0 ∂P) =
              deriv ψ0 t₁ * ∫ t₂ in (0 : ℝ)..1, deriv ψ0 t₂ * min t₁ t₂ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t₂ ht₂ ↦ ?_
            rw [uIcc_of_le zero_le_one] at ht₂
            rw [hcov_coord t₁ t₂ ht₁.1 ht₂.1 0, mul_assoc]
          rw [hrew]
          have hcont_int : Continuous (fun t₂ : ℝ ↦ deriv ψ0 t₂ * min t₁ t₂) :=
            hψ0_cd.continuous_deriv_one.mul (continuous_const.min continuous_id)
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hcont_int.intervalIntegrable (μ := volume) 0 t₁)
            (hcont_int.intervalIntegrable (μ := volume) t₁ 1)
          have hleft : ∫ t₂ in (0 : ℝ)..t₁, deriv ψ0 t₂ * min t₁ t₂ =
              t₁ * ψ0 t₁ - ∫ s in (0 : ℝ)..t₁, ψ0 s := by
            have hc_eq : ∫ t₂ in (0 : ℝ)..t₁, deriv ψ0 t₂ * min t₁ t₂ =
                ∫ t₂ in (0 : ℝ)..t₁, t₂ * deriv ψ0 t₂ :=
              intervalIntegral.integral_congr fun t₂ ht₂ ↦ by
                rw [uIcc_of_le ht₁.1] at ht₂
                rw [min_eq_right ht₂.2, mul_comm]
            rw [hc_eq]
            have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
              (u := fun s : ℝ ↦ s) (u' := fun _ ↦ (1 : ℝ)) (v := ψ0) (v' := deriv ψ0)
              (fun s _ ↦ hasDerivAt_id s)
              (fun s _ ↦ (hψ0_cd.differentiable one_ne_zero s).hasDerivAt)
              intervalIntegrable_const (hψ0_cd.continuous_deriv_one.intervalIntegrable 0 t₁)
            simpa [zero_mul, one_mul, sub_zero] using hibp
          have hright : ∫ t₂ in t₁..1, deriv ψ0 t₂ * min t₁ t₂ = -(t₁ * ψ0 t₁) := by
            have hc_eq : ∫ t₂ in t₁..1, deriv ψ0 t₂ * min t₁ t₂ =
                t₁ * ∫ t₂ in t₁..1, deriv ψ0 t₂ := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun t₂ ht₂ ↦ by
                rw [uIcc_of_le ht₁.2] at ht₂
                rw [min_eq_left ht₂.1, mul_comm]
            rw [hc_eq, intervalIntegral.integral_deriv_eq_sub
              (fun s _ ↦ hψ0_cd.differentiable one_ne_zero s)
              (hψ0_cd.continuous_deriv_one.intervalIntegrable t₁ 1), hψ0_1]
            ring
          rw [← hsplit, hleft, hright]
          ring
        rw [intervalIntegral.integral_congr hinner_ibp, intervalIntegral.integral_neg]
        let F : ℝ → ℝ := fun t₁ ↦ ∫ s in (0 : ℝ)..t₁, ψ0 s
        have hF_deriv : ∀ t₁ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (ψ0 t₁) t₁ := fun t₁ _ ↦
          intervalIntegral.integral_hasDerivAt_right (hψ0_cd.continuous.intervalIntegrable 0 t₁)
            (hψ0_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
            hψ0_cd.continuous.continuousAt
        have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (u := F) (u' := ψ0) (v := ψ0) (v' := deriv ψ0) hF_deriv
          (fun t₁ _ ↦ (hψ0_cd.differentiable one_ne_zero t₁).hasDerivAt)
          (hψ0_cd.continuous.intervalIntegrable 0 1)
          (hψ0_cd.continuous_deriv_one.intervalIntegrable 0 1)
        have hswap : ∫ t₁ in (0 : ℝ)..1, deriv ψ0 t₁ * F t₁ =
            ∫ t₁ in (0 : ℝ)..1, F t₁ * deriv ψ0 t₁ :=
          intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
        rw [hswap, hibp2, hψ0_1, hψ0_0, mul_zero, mul_zero, sub_self, zero_sub, neg_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ (sq (ψ0 s)).symm
      rw [hvar_eq_sq, integral_sq_wedmdTestFunc_eq (by norm_num : (0 : ℝ) < 2) zero_lt_one
        (by norm_num) (by norm_num)]
      have hpos_int : 0 < ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * (2 : ℝ)) := by
        have hcongr : EqOn (fun τ : ℝ ↦ (1 - τ ^ 2) ^ (2 * (2 : ℝ))) (wedmdRefBump 4)
            (uIcc (-1 : ℝ) 1) := fun τ hτ ↦ by
          rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
          rw [wedmdRefBump_of_mem_Icc hτ]; norm_num
        rw [intervalIntegral.integral_congr hcongr]
        exact integral_wedmdRefBump_pos (by norm_num)
      exact mul_pos (by norm_num) hpos_int
    rw [hpaper_eq_three]
    linarith
  exact ⟨hunit, hG_neq, hD_neq⟩

end VarianceErrataCounterexamples

/-! ### 2. Discrete Additive Gaussian Noise on `canonicalCoordDict ℝ` (`main.tex` l. 483) -/

section DiscreteAdditiveGaussianNoise

/-- **Unbiasedness of `wedmdDiscreteGram` on `canonicalCoordDict ℝ` under additive Gaussian
noise**: for $\mathbf{y}_j(\omega) = \mathbf{y}_j^{(\mathrm{tr})} +
\sigma \boldsymbol{\epsilon}_j(\omega)$ with coordinate noise
$\epsilon_{jn} \sim \mathcal{N}(0, 1)$, $\mathbb{E}[(\mathbf{G}_d)_{kn}] =
(\mathbf{G}_d^{\mathrm{tr}})_{kn}$ on linear coordinate observables `canonicalCoordDict ℝ`. -/
theorem wedmdDiscreteGram_additiveNoise_expectation {d : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ) (dt σ : ℝ)
    (ψ : κ → ℝ → ℝ) (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hLaw : ∀ j n, HasLaw (fun ω ↦ eps j ω n) (gaussianReal 0 1) P)
    (k : κ) (n : Fin d) :
    ∫ ω, wedmdDiscreteGram N dt ψ (canonicalCoordDict ℝ)
        (fun j ↦ yTrue j + σ • eps j ω) k n ∂P =
      wedmdDiscreteGram N dt ψ (canonicalCoordDict ℝ) yTrue k n := by
  simp only [wedmdDiscreteGram_apply, canonicalCoordDict_real_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      Integrable (fun ω ↦
        dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt) * (yTrue j n + σ * eps j ω n)) P := by
    intro j _
    have hmem : MemLp (fun ω ↦ eps j ω n) 2 P := (hLaw j n).memLp (memLp_id_gaussianReal 2)
    exact ((integrable_const (yTrue j n)).add
      ((hmem.integrable one_le_two).const_mul σ)).const_mul _
  rw [integral_finsetSum Finset.univ hint_j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : MemLp (fun ω ↦ eps j ω n) 2 P := (hLaw j n).memLp (memLp_id_gaussianReal 2)
  rw [integral_const_mul, integral_add (integrable_const _)
    ((hmem.integrable one_le_two).const_mul σ), integral_const, probReal_univ, one_smul,
    integral_const_mul, (hLaw j n).integral_eq, integral_id_gaussianReal, mul_zero, add_zero]

/-- **Unbiasedness of `wedmdDiscreteDeriv` on `canonicalCoordDict ℝ` under additive Gaussian
noise**: $\mathbb{E}[(\mathbf{D}_d)_{kn}] = (\mathbf{D}_d^{\mathrm{tr}})_{kn}$ on linear coordinate
observables `canonicalCoordDict ℝ`. -/
theorem wedmdDiscreteDeriv_additiveNoise_expectation {d : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ) (dt σ : ℝ)
    (ψ : κ → ℝ → ℝ) (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hLaw : ∀ j n, HasLaw (fun ω ↦ eps j ω n) (gaussianReal 0 1) P)
    (k : κ) (n : Fin d) :
    ∫ ω, wedmdDiscreteDeriv N dt ψ (canonicalCoordDict ℝ)
        (fun j ↦ yTrue j + σ • eps j ω) k n ∂P =
      wedmdDiscreteDeriv N dt ψ (canonicalCoordDict ℝ) yTrue k n := by
  simp only [wedmdDiscreteDeriv_apply, canonicalCoordDict_real_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      Integrable (fun ω ↦
        dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt) *
          (yTrue j n + σ * eps j ω n)) P := by
    intro j _
    have hmem : MemLp (fun ω ↦ eps j ω n) 2 P := (hLaw j n).memLp (memLp_id_gaussianReal 2)
    exact ((integrable_const (yTrue j n)).add
      ((hmem.integrable one_le_two).const_mul σ)).const_mul _
  rw [integral_finsetSum Finset.univ hint_j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : MemLp (fun ω ↦ eps j ω n) 2 P := (hLaw j n).memLp (memLp_id_gaussianReal 2)
  rw [integral_const_mul, integral_add (integrable_const _)
    ((hmem.integrable one_le_two).const_mul σ), integral_const, probReal_univ, one_smul,
    integral_const_mul, (hLaw j n).integral_eq, integral_id_gaussianReal, mul_zero, add_zero]

/-- **Exact variance of `wedmdDiscreteGram` on `canonicalCoordDict ℝ` under independent additive
Gaussian noise (`main.tex` l. 483)**:
$\mathrm{Var}((\mathbf{G}_d)_{kn}) =
\sigma^2 \sum_{j=0}^{N} \bigl(\delta t\, w_j\, \psi_k(j\,\delta t)\bigr)^2$. -/
theorem wedmdDiscreteGram_additiveNoise_variance {d : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ) (dt σ : ℝ)
    (ψ : κ → ℝ → ℝ) (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hLaw : ∀ j n, HasLaw (fun ω ↦ eps j ω n) (gaussianReal 0 1) P)
    (hIndep : ∀ n, Pairwise fun j₁ j₂ ↦
      IndepFun (fun ω ↦ eps j₁ ω n) (fun ω ↦ eps j₂ ω n) P)
    (k : κ) (n : Fin d) :
    Var[fun ω ↦ wedmdDiscreteGram N dt ψ (canonicalCoordDict ℝ)
        (fun j ↦ yTrue j + σ • eps j ω) k n; P] =
      σ ^ 2 * ∑ j : Fin (N + 1), (dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)) ^ 2 := by
  let a : Fin (N + 1) → ℝ := fun j ↦ dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)
  let X : Fin (N + 1) → Ω → ℝ := fun j ω ↦ (a j * σ) * eps j ω n
  have hfun : (fun ω ↦ wedmdDiscreteGram N dt ψ (canonicalCoordDict ℝ)
      (fun j ↦ yTrue j + σ • eps j ω) k n) =
      fun ω ↦ (∑ j : Fin (N + 1), a j * yTrue j n) + (∑ j : Fin (N + 1), X j) ω := by
    ext ω
    simp only [wedmdDiscreteGram_apply, canonicalCoordDict_real_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply, a, X, mul_add, ← mul_assoc,
      Finset.sum_add_distrib]
  have hmem_X : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), MemLp (X j) 2 P := fun j _ ↦
    ((hLaw j n).memLp (memLp_id_gaussianReal 2)).const_mul (a j * σ)
  have hmem_sum : MemLp (∑ j : Fin (N + 1), X j) 2 P := by
    have hsum_fn : (∑ j : Fin (N + 1), X j) = fun ω ↦ ∑ j : Fin (N + 1), X j ω := by ext ω; simp
    rw [hsum_fn]
    exact memLp_finsetSum Finset.univ hmem_X
  have hind_X : Set.Pairwise (Finset.univ : Finset (Fin (N + 1))) fun j₁ j₂ ↦
      IndepFun (X j₁) (X j₂) P := by
    intro j₁ _ j₂ _ hne
    exact (hIndep n hne).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
  rw [hfun, variance_const_add hmem_sum.aestronglyMeasurable,
    IndepFun.variance_sum hmem_X hind_X]
  have hterm : ∀ j : Fin (N + 1), Var[X j; P] = σ ^ 2 * (a j) ^ 2 := fun j ↦ by
    dsimp only [X]
    rw [variance_const_mul, (hLaw j n).variance_eq, variance_id_gaussianReal]
    simp only [NNReal.coe_one, mul_one]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rfl

/-- **Exact variance of `wedmdDiscreteDeriv` on `canonicalCoordDict ℝ` under independent additive
Gaussian noise (`main.tex` l. 483)**:
$\mathrm{Var}((\mathbf{D}_d)_{kn}) =
\sigma^2 \sum_{j=0}^{N} \bigl(\delta t\, w_j\, \dot{\psi}_k(j\,\delta t)\bigr)^2$. -/
theorem wedmdDiscreteDeriv_additiveNoise_variance {d : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ) (dt σ : ℝ)
    (ψ : κ → ℝ → ℝ) (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hLaw : ∀ j n, HasLaw (fun ω ↦ eps j ω n) (gaussianReal 0 1) P)
    (hIndep : ∀ n, Pairwise fun j₁ j₂ ↦
      IndepFun (fun ω ↦ eps j₁ ω n) (fun ω ↦ eps j₂ ω n) P)
    (k : κ) (n : Fin d) :
    Var[fun ω ↦ wedmdDiscreteDeriv N dt ψ (canonicalCoordDict ℝ)
        (fun j ↦ yTrue j + σ • eps j ω) k n; P] =
      σ ^ 2 * ∑ j : Fin (N + 1), (dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)) ^ 2 := by
  let a : Fin (N + 1) → ℝ := fun j ↦ dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)
  let X : Fin (N + 1) → Ω → ℝ := fun j ω ↦ (a j * σ) * eps j ω n
  have hfun : (fun ω ↦ wedmdDiscreteDeriv N dt ψ (canonicalCoordDict ℝ)
      (fun j ↦ yTrue j + σ • eps j ω) k n) =
      fun ω ↦ (∑ j : Fin (N + 1), a j * yTrue j n) + (∑ j : Fin (N + 1), X j) ω := by
    ext ω
    simp only [wedmdDiscreteDeriv_apply, canonicalCoordDict_real_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply, a, X, mul_add, ← mul_assoc,
      Finset.sum_add_distrib]
  have hmem_X : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), MemLp (X j) 2 P := fun j _ ↦
    ((hLaw j n).memLp (memLp_id_gaussianReal 2)).const_mul (a j * σ)
  have hmem_sum : MemLp (∑ j : Fin (N + 1), X j) 2 P := by
    have hsum_fn : (∑ j : Fin (N + 1), X j) = fun ω ↦ ∑ j : Fin (N + 1), X j ω := by ext ω; simp
    rw [hsum_fn]
    exact memLp_finsetSum Finset.univ hmem_X
  have hind_X : Set.Pairwise (Finset.univ : Finset (Fin (N + 1))) fun j₁ j₂ ↦
      IndepFun (X j₁) (X j₂) P := by
    intro j₁ _ j₂ _ hne
    exact (hIndep n hne).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
  rw [hfun, variance_const_add hmem_sum.aestronglyMeasurable,
    IndepFun.variance_sum hmem_X hind_X]
  have hterm : ∀ j : Fin (N + 1), Var[X j; P] = σ ^ 2 * (a j) ^ 2 := fun j ↦ by
    dsimp only [X]
    rw [variance_const_mul, (hLaw j n).variance_eq, variance_id_gaussianReal]
    simp only [NNReal.coe_one, mul_one]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rfl

/-- **Interior-sum additive-noise variance for `wedmdDiscreteGram` on `canonicalCoordDict ℝ`** when
$\psi_k(0) = \psi_k(N\,\delta t) = 0$:
$\mathrm{Var}((\mathbf{G}_d)_{kn}) =
\sigma^2 \delta t^2 \sum_{0 < j < N} \psi_k(j\,\delta t)^2$. -/
theorem wedmdDiscreteGram_additiveNoise_variance_interior {d : ℕ} {κ Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ) (dt σ : ℝ)
    (ψ : κ → ℝ → ℝ) (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hLaw : ∀ j n, HasLaw (fun ω ↦ eps j ω n) (gaussianReal 0 1) P)
    (hIndep : ∀ n, Pairwise fun j₁ j₂ ↦
      IndepFun (fun ω ↦ eps j₁ ω n) (fun ω ↦ eps j₂ ω n) P)
    {k : κ} (h0 : ψ k 0 = 0) (hN : ψ k ((N : ℝ) * dt) = 0) (n : Fin d) :
    Var[fun ω ↦ wedmdDiscreteGram N dt ψ (canonicalCoordDict ℝ)
        (fun j ↦ yTrue j + σ • eps j ω) k n; P] =
      σ ^ 2 * dt ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
          (ψ k ((j : ℝ) * dt)) ^ 2 := by
  rw [wedmdDiscreteGram_additiveNoise_variance N dt σ ψ yTrue eps hLaw hIndep k n, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  calc
    ∑ j : Fin (N + 1), (dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)) ^ 2
      = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
          (dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt := j.isLt
        have hj_end : (j : ℕ) = 0 ∨ (j : ℕ) = N := by omega
        rcases hj_end with hj0 | hjN
        · simp [hj0, h0]
        · simp [hjN, hN]
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
          dt ^ 2 * (ψ k ((j : ℝ) * dt)) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        rw [trapezoidWeight_eq_one_of_interior hj.2.1 hj.2.2, mul_one, mul_pow]

/-- **Interior-sum additive-noise variance for `wedmdDiscreteDeriv` on `canonicalCoordDict ℝ`** when
$\dot{\psi}_k(0) = \dot{\psi}_k(N\,\delta t) = 0$:
$\mathrm{Var}((\mathbf{D}_d)_{kn}) =
\sigma^2 \delta t^2 \sum_{0 < j < N} \dot{\psi}_k(j\,\delta t)^2$. -/
theorem wedmdDiscreteDeriv_additiveNoise_variance_interior {d : ℕ} {κ Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ) (dt σ : ℝ)
    (ψ : κ → ℝ → ℝ) (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hLaw : ∀ j n, HasLaw (fun ω ↦ eps j ω n) (gaussianReal 0 1) P)
    (hIndep : ∀ n, Pairwise fun j₁ j₂ ↦
      IndepFun (fun ω ↦ eps j₁ ω n) (fun ω ↦ eps j₂ ω n) P)
    {k : κ} (h0 : deriv (ψ k) 0 = 0) (hN : deriv (ψ k) ((N : ℝ) * dt) = 0) (n : Fin d) :
    Var[fun ω ↦ wedmdDiscreteDeriv N dt ψ (canonicalCoordDict ℝ)
        (fun j ↦ yTrue j + σ • eps j ω) k n; P] =
      σ ^ 2 * dt ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
          (deriv (ψ k) ((j : ℝ) * dt)) ^ 2 := by
  rw [wedmdDiscreteDeriv_additiveNoise_variance N dt σ ψ yTrue eps hLaw hIndep k n, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  calc
    ∑ j : Fin (N + 1), (dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)) ^ 2
      = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
          (dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt := j.isLt
        have hj_end : (j : ℕ) = 0 ∨ (j : ℕ) = N := by omega
        rcases hj_end with hj0 | hjN
        · simp [hj0, h0]
        · simp [hjN, hN]
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
          dt ^ 2 * (deriv (ψ k) ((j : ℝ) * dt)) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        rw [trapezoidWeight_eq_one_of_interior hj.2.1 hj.2.2, mul_one, mul_pow]

end DiscreteAdditiveGaussianNoise

/-! ### 3. Section 3.1 Quadratic Monomial Expectation Shift on `bivarMonomialDict` -/

section BivarMonomialAdditiveNoiseBias

private lemma integral_add_gaussian_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m σ : ℝ) {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ (m + σ * Z ω) ^ 2) P ∧
      ∫ ω, (m + σ * Z ω) ^ 2 ∂P = m ^ 2 + σ ^ 2 := by
  have hmem : MemLp Z 2 P := hZ.memLp (memLp_id_gaussianReal 2)
  have hZ1 : Integrable Z P := hmem.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P := hmem.integrable_sq
  have hmean : ∫ ω, Z ω ∂P = 0 := by rw [hZ.integral_eq]; exact integral_id_gaussianReal
  have hsq : ∫ ω, Z ω ^ 2 ∂P = 1 := by
    have hvar := variance_eq_integral hmem.aemeasurable
    simp only [hmean, sub_zero] at hvar
    rw [← hvar, hZ.variance_eq, variance_id_gaussianReal]
    simp
  have h1 : Integrable (fun _ : Ω ↦ m ^ 2) P := integrable_const (m ^ 2)
  have h2 : Integrable (fun ω ↦ 2 * m * σ * Z ω) P := hZ1.const_mul (2 * m * σ)
  have h12 : Integrable (fun ω ↦ m ^ 2 + 2 * m * σ * Z ω) P := h1.add h2
  have h3 : Integrable (fun ω ↦ σ ^ 2 * Z ω ^ 2) P := hZ2.const_mul (σ ^ 2)
  have hexp : (fun ω ↦ (m + σ * Z ω) ^ 2) =
      fun ω ↦ (m ^ 2 + 2 * m * σ * Z ω) + σ ^ 2 * Z ω ^ 2 := funext fun ω ↦ by ring
  have hint : Integrable (fun ω ↦ (m + σ * Z ω) ^ 2) P := hexp ▸ h12.add h3
  refine ⟨hint, ?_⟩
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
    integral_const_mul, hmean, mul_zero, add_zero, integral_const_mul, hsq, mul_one]

/-- **Section 3.1 quadratic-monomial expectation shift in `wedmdDiscreteGram` under additive
Gaussian noise (`main.tex` ll. 447, 481–484)**: on `bivarMonomialDict nOrd`
($2 \le n_{\mathrm{ord}}$, such as the paper's $N_{\mathrm{ord}} = 5$), the column corresponding to
`bivarMonomial 2 0` ($x_0^2$) has expectation equal to the noise-free entry plus the quadratic
noise bias $\sigma^2 \sum_{j=0}^N \delta t\, w_j\, \psi_k(j\,\delta t)$. -/
theorem wedmdDiscreteGram_bivarMonomialDict_two_zero_expectation {nOrd : ℕ} (hn : 2 ≤ nOrd)
    {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : ℕ) (dt σ : ℝ) (ψ : κ → ℝ → ℝ)
    (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (hLaw : ∀ j, HasLaw (fun ω ↦ eps j ω 0) (gaussianReal 0 1) P) (k : κ) :
    (let idx := bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩)
     ∫ ω, wedmdDiscreteGram N dt ψ (bivarMonomialDict nOrd)
         (fun j ↦ yTrue j + σ • eps j ω) k idx ∂P =
       wedmdDiscreteGram N dt ψ (bivarMonomialDict nOrd) yTrue k idx +
         σ ^ 2 * ∑ j : Fin (N + 1), dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)) := by
  intro idx
  have hdict : ∀ z : EuclideanSpace ℝ (Fin 2), bivarMonomialDict nOrd z idx = (z 0) ^ 2 :=
    fun z ↦ by simp [idx]
  simp only [wedmdDiscreteGram_apply, hdict, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      Integrable (fun ω ↦
        dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt) * (yTrue j 0 + σ * eps j ω 0) ^ 2) P :=
    fun j _ ↦ (integral_add_gaussian_sq (yTrue j 0) σ (hLaw j)).1.const_mul _
  rw [integral_finsetSum Finset.univ hint_j]
  have hterm : ∀ j : Fin (N + 1),
      (∫ ω, dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt) * (yTrue j 0 + σ * eps j ω 0) ^ 2 ∂P) =
        dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt) * (yTrue j 0) ^ 2 +
          σ ^ 2 * (dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)) := fun j ↦ by
    rw [integral_const_mul, (integral_add_gaussian_sq (yTrue j 0) σ (hLaw j)).2]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Whenever $\sigma \ne 0$ and $\sum_j \delta t\, w_j\, \psi_k(j\,\delta t) \ne 0$, additive
Gaussian measurement noise makes `wedmdDiscreteGram` strictly biased on the quadratic column
`bivarMonomial 2 0` of `bivarMonomialDict nOrd`. -/
theorem wedmdDiscreteGram_bivarMonomialDict_two_zero_biased {nOrd : ℕ} (hn : 2 ≤ nOrd)
    {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : ℕ) (dt : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (ψ : κ → ℝ → ℝ)
    (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (hLaw : ∀ j, HasLaw (fun ω ↦ eps j ω 0) (gaussianReal 0 1) P) {k : κ}
    (hsum : ∑ j : Fin (N + 1), dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt) ≠ 0) :
    (let idx := bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩)
     ∫ ω, wedmdDiscreteGram N dt ψ (bivarMonomialDict nOrd)
         (fun j ↦ yTrue j + σ • eps j ω) k idx ∂P ≠
       wedmdDiscreteGram N dt ψ (bivarMonomialDict nOrd) yTrue k idx) := by
  intro idx
  rw [wedmdDiscreteGram_bivarMonomialDict_two_zero_expectation hn N dt σ ψ yTrue eps hLaw k]
  intro h
  exact mul_ne_zero (pow_ne_zero 2 hσ) hsum (by linarith)

/-- For $0 < N$, $0 < \delta t$, $\sigma \ne 0$, and any nonnegative test function $\psi_k$ with at
least one strictly positive grid sample $\psi_k(j_0\,\delta t) > 0$, the quadratic column
`bivarMonomial 2 0` of `wedmdDiscreteGram` has strictly positive expectation bias. -/
theorem wedmdDiscreteGram_bivarMonomialDict_two_zero_biased_of_pos_node {nOrd : ℕ} (hn : 2 ≤ nOrd)
    {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) {dt σ : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) (ψ : κ → ℝ → ℝ)
    (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (hLaw : ∀ j, HasLaw (fun ω ↦ eps j ω 0) (gaussianReal 0 1) P) {k : κ}
    (hψ_nn : ∀ j : Fin (N + 1), 0 ≤ ψ k ((j : ℝ) * dt))
    (hψ_pos : ∃ j : Fin (N + 1), 0 < ψ k ((j : ℝ) * dt)) :
    (let idx := bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩)
     ∫ ω, wedmdDiscreteGram N dt ψ (bivarMonomialDict nOrd)
         (fun j ↦ yTrue j + σ • eps j ω) k idx ∂P ≠
       wedmdDiscreteGram N dt ψ (bivarMonomialDict nOrd) yTrue k idx) := by
  obtain ⟨j₀, hj₀⟩ := hψ_pos
  have hsum_pos : 0 < ∑ j : Fin (N + 1), dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt) :=
    Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (mul_nonneg hdt.le (trapezoidWeight_nonneg N j)) (hψ_nn j))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos hdt (trapezoidWeight_pos hN j₀)) hj₀⟩
  exact wedmdDiscreteGram_bivarMonomialDict_two_zero_biased hn N dt hσ ψ yTrue eps hLaw hsum_pos.ne'

/-- **Section 3.1 quadratic-monomial expectation formula in `wedmdDiscreteDeriv` under additive
Gaussian noise**: on `bivarMonomialDict nOrd` ($2 \le n_{\mathrm{ord}}$), the column corresponding
to `bivarMonomial 2 0` ($x_0^2$) has expectation equal to the noise-free entry plus
$\sigma^2 \sum_{j=0}^N \delta t\, w_j\, \dot{\psi}_k(j\,\delta t)$. -/
theorem wedmdDiscreteDeriv_bivarMonomialDict_two_zero_expectation {nOrd : ℕ} (hn : 2 ≤ nOrd)
    {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : ℕ) (dt σ : ℝ) (ψ : κ → ℝ → ℝ)
    (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (hLaw : ∀ j, HasLaw (fun ω ↦ eps j ω 0) (gaussianReal 0 1) P) (k : κ) :
    (let idx := bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩)
     ∫ ω, wedmdDiscreteDeriv N dt ψ (bivarMonomialDict nOrd)
         (fun j ↦ yTrue j + σ • eps j ω) k idx ∂P =
       wedmdDiscreteDeriv N dt ψ (bivarMonomialDict nOrd) yTrue k idx +
         σ ^ 2 * ∑ j : Fin (N + 1), dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)) := by
  intro idx
  have hdict : ∀ z : EuclideanSpace ℝ (Fin 2), bivarMonomialDict nOrd z idx = (z 0) ^ 2 :=
    fun z ↦ by simp [idx]
  simp only [wedmdDiscreteDeriv_apply, hdict, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      Integrable (fun ω ↦
        dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt) *
          (yTrue j 0 + σ * eps j ω 0) ^ 2) P :=
    fun j _ ↦ (integral_add_gaussian_sq (yTrue j 0) σ (hLaw j)).1.const_mul _
  rw [integral_finsetSum Finset.univ hint_j]
  have hterm : ∀ j : Fin (N + 1),
      (∫ ω, dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt) *
          (yTrue j 0 + σ * eps j ω 0) ^ 2 ∂P) =
        dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt) * (yTrue j 0) ^ 2 +
          σ ^ 2 * (dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)) := fun j ↦ by
    rw [integral_const_mul, (integral_add_gaussian_sq (yTrue j 0) σ (hLaw j)).2]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Zero-sum cancellation of quadratic additive-noise bias in `wedmdDiscreteDeriv`.** Whenever the
discrete Trapezoid-Rule derivative weights sum to zero
($\sum_{j=0}^N \delta t\, w_j\, \dot{\psi}_k(j\,\delta t) = 0$, mirroring
$\int_0^{t_f} \dot{\psi}_k(t)\,dt = \psi_k(t_f) - \psi_k(0) = 0$), the quadratic column
`bivarMonomial 2 0` of `wedmdDiscreteDeriv` is strictly unbiased under additive Gaussian noise. -/
theorem wedmdDiscreteDeriv_bivarMonomialDict_two_zero_unbiased_of_sum_eq_zero {nOrd : ℕ}
    (hn : 2 ≤ nOrd) {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : ℕ) (dt σ : ℝ) (ψ : κ → ℝ → ℝ)
    (yTrue : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (eps : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (hLaw : ∀ j, HasLaw (fun ω ↦ eps j ω 0) (gaussianReal 0 1) P) {k : κ}
    (hsum0 : ∑ j : Fin (N + 1), dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt) = 0) :
    (let idx := bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩)
     ∫ ω, wedmdDiscreteDeriv N dt ψ (bivarMonomialDict nOrd)
         (fun j ↦ yTrue j + σ • eps j ω) k idx ∂P =
       wedmdDiscreteDeriv N dt ψ (bivarMonomialDict nOrd) yTrue k idx) := by
  intro idx
  rw [wedmdDiscreteDeriv_bivarMonomialDict_two_zero_expectation hn N dt σ ψ yTrue eps hLaw k,
    hsum0, mul_zero, add_zero]

end BivarMonomialAdditiveNoiseBias

end Papers.arxiv_2607_25950
