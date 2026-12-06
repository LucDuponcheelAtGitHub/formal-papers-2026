module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Mariela C. Olguin, Domingo
   A. Tarzia, "Explicit Discrete Solution for Some Optimization Problems and Estimations with
   Respect to the Exact Solution", arXiv:2603.11313 (v1), https://arxiv.org/abs/2603.11313, DOI:
   https://doi.org/10.3390/axioms15030190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Prod
public import Papers.arxiv_2603_11313.DistributedControl
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Separation.Hausdorff

/-!
# Convective Distributed Optimal Control $(P_{1\alpha})$, $(P_{1\alpha}^h)$, and Double Convergence

This module formalizes Subsection 3.2 of `arXiv:2603.11313v1` under standard Lean axioms:
explicit polynomial formulas and unique global minimizers $g_{\alpha,\mathrm{op}}$ and
$g_{\alpha,\mathrm{op}}^h$ for the convective Robin distributed control problems $(P_{1\alpha})$
and $(P_{1\alpha}^h)$ for all real data $q, b, z_d$, exact first-order convergence rates as
$h = x_0 / n \to 0$, asymptotic limits as $\alpha \to \infty$ toward $(P_1)$ and $(P_1^h)$,
compiling counterexamples documenting statement discrepancies in printed constants, and the
commutative diagram and joint double convergence as $(n, \alpha) \to (\infty, \infty)$.

## Main declarations

* `Papers.arxiv_2603_11313.gRobinOp`, `gRobinHop`: continuous and discrete optimal controls for
  $(P_{1\alpha})$ and $(P_{1\alpha}^h)$ in `q`-division-free form.
* `Papers.arxiv_2603_11313.a1RobinCoeff`–`a5RobinCoeff`: convective coefficients
  $A_{1\alpha}$–$A_{5\alpha}$ and their $\alpha \to \infty$ limits to $A_1$–$A_5$.
* `Papers.arxiv_2603_11313.c2RobinCorr`, `c3RobinStarCorr`, `c3RobinCorr`, `c4RobinCorr`,
  `c5RobinCorr`, `c6RobinCorr`: exact first-order rate constants and their $\alpha \to \infty$
  limits, paired with `c2RobinStated`–`c6RobinStated` and counterexamples.
* `Papers.arxiv_2603_11313.tendsto_gRobinHop_prod_gop`,
  `tendsto_discreteCostJ1Robin_opt_prod_costJ1_opt`,
  `tendsto_hNorm_discreteRobinState_opt_prod_zero`: joint double convergence along
  `Filter.atTop ×ˢ Filter.atTop` in $\mathbb{N} \times \mathbb{R}$.

## Source correspondence

* `arXiv:2603.11313v1`, Section 3, Subsection 3.2: Equations (39)–(48), Lemma 6, Lemma 7,
  Lemma 8, and Remarks 2–5 closing Section 3 (including the double-convergence commutative
  diagram).

## Formalization notes

* In $C_{2\alpha}$ (Lemma 6), a factor $|q|$ outside the outer absolute value is omitted
  (`counterexample_c2RobinStated`); `c2RobinCorr` restores it and converges to `c2Corr` as
  $\alpha \to \infty$.
* In Equation (48) ($C_{3\alpha}^*$) and $C_{4\alpha}$ (Lemma 7(b)), the term
  $\frac{2}{\alpha^2 x_0^2}$ from
  $-x_0 A'_{5\alpha}(0) = \frac{5}{24} + \frac{7}{6 \alpha x_0} + \frac{2}{\alpha^2 x_0^2}$ is
  omitted (`counterexample_c3RobinStated`, `counterexample_c4RobinStated`).
* In $C_{5\alpha}$ and $C_{6\alpha}$ (Lemma 8), the printed radicands use `c3RobinStarStated`
  (and in $C_{5\alpha}$ write $g_{\mathrm{op}}$ in place of $g_{\alpha,\mathrm{op}}$ twice and
  omit the exponent $2$ on $C_{3\alpha}^*$ in the $120$ and $80$ terms;
  `counterexample_c5RobinStated`, `counterexample_c6RobinStated`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_11313

open Filter MeasureTheory Set

/-! ### Convective auxiliary coefficients, optimal controls, and asymptotic constants -/

/-- Convective auxiliary coefficient $A_{1\alpha}$ for $(P_{1\alpha})$ and $(P_{1\alpha}^h)$. -/
@[nolint defsWithUnderscore] noncomputable def a1RobinCoeff (x₀ α q b zd : ℝ) : ℝ :=
  5 / 8 - (b - zd) / (q * x₀) +
    (1 / (α * x₀)) * (5 / 2 + 3 / (α * x₀) - 3 * (b - zd) / (q * x₀))

/-- Definitional expansion of `a1RobinCoeff`. -/
theorem a1RobinCoeff_def (x₀ α q b zd : ℝ) :
    a1RobinCoeff x₀ α q b zd =
      5 / 8 - (b - zd) / (q * x₀) +
        (1 / (α * x₀)) * (5 / 2 + 3 / (α * x₀) - 3 * (b - zd) / (q * x₀)) := by rfl

/-- Convective auxiliary coefficient $A_{2\alpha}$ for $(P_{1\alpha}^h)$. -/
@[nolint defsWithUnderscore] noncomputable def a2RobinCoeff (x₀ α q b zd : ℝ) : ℝ :=
  3 * (b - zd) / (4 * q * x₀) - 1 / 2 +
    (1 / (α * x₀)) * (-(9 / 4) - 3 / (α * x₀) + 3 * (b - zd) / (q * x₀))

/-- Definitional expansion of `a2RobinCoeff`. -/
theorem a2RobinCoeff_def (x₀ α q b zd : ℝ) :
    a2RobinCoeff x₀ α q b zd =
      3 * (b - zd) / (4 * q * x₀) - 1 / 2 +
        (1 / (α * x₀)) * (-(9 / 4) - 3 / (α * x₀) + 3 * (b - zd) / (q * x₀)) := by rfl

/-- Convective auxiliary coefficient
$A_{3\alpha} = \frac{b - z_d}{4 q x_0} - \frac{1}{8} - \frac{1}{4 \alpha x_0}$. -/
@[nolint defsWithUnderscore] noncomputable def a3RobinCoeff (x₀ α q b zd : ℝ) : ℝ :=
  (b - zd) / (4 * q * x₀) - 1 / 8 - 1 / (4 * α * x₀)

/-- Definitional expansion of `a3RobinCoeff`. -/
theorem a3RobinCoeff_def (x₀ α q b zd : ℝ) :
    a3RobinCoeff x₀ α q b zd = (b - zd) / (4 * q * x₀) - 1 / 8 - 1 / (4 * α * x₀) := by rfl

/-- Convective coercivity coefficient
$A_{4\alpha} = \frac{2}{15} + \frac{M_1}{x_0^4} +
  \frac{1}{\alpha x_0}\left(\frac{2}{3} + \frac{1}{\alpha x_0}\right)$. -/
@[nolint defsWithUnderscore] noncomputable def a4RobinCoeff (x₀ α M₁ : ℝ) : ℝ :=
  2 / 15 + M₁ / x₀ ^ 4 + (1 / (α * x₀)) * (2 / 3 + 1 / (α * x₀))

/-- Definitional expansion of `a4RobinCoeff`. -/
theorem a4RobinCoeff_def (x₀ α M₁ : ℝ) :
    a4RobinCoeff x₀ α M₁ = 2 / 15 + M₁ / x₀ ^ 4 + (1 / (α * x₀)) * (2 / 3 + 1 / (α * x₀)) := by rfl

/-- Convective discretization perturbation $A_{5\alpha}(h)$ of the quadratic coefficient. -/
@[nolint defsWithUnderscore] noncomputable def a5RobinCoeff (x₀ α h : ℝ) : ℝ :=
  a5Coeff x₀ h +
    (h / (α * x₀ ^ 2)) *
      (-(7 / 6) + h / (3 * x₀) + h ^ 2 / (6 * x₀ ^ 2) + (1 / (α * x₀)) * (-2 + h / x₀))

/-- Definitional expansion of `a5RobinCoeff`. -/
theorem a5RobinCoeff_def (x₀ α h : ℝ) :
    a5RobinCoeff x₀ α h =
      a5Coeff x₀ h +
        (h / (α * x₀ ^ 2)) *
          (-(7 / 6) + h / (3 * x₀) + h ^ 2 / (6 * x₀ ^ 2) + (1 / (α * x₀)) * (-2 + h / x₀)) := by
  rfl

/-- Positivity of $A_{4\alpha}$ for $x_0 > 0$, $\alpha > 0$, and $M_1 > 0$. -/
theorem a4RobinCoeff_pos {x₀ α M₁ : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) (hM₁ : 0 < M₁) :
    0 < a4RobinCoeff x₀ α M₁ := by rw [a4RobinCoeff_def]; positivity

/-- Positivity of $A_{4\alpha} + A_{5\alpha}(h)$ for all $n \ge 1$, $x_0 > 0$, $\alpha > 0$,
and $M_1 > 0$. -/
theorem a4RobinCoeff_add_a5RobinCoeff_pos {x₀ α M₁ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hα : 0 < α)
    (hM₁ : 0 < M₁) (hn : 0 < n) :
    0 < a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α (meshStep x₀ n) := by
  have hbase := a4Coeff_add_a5Coeff_pos hx₀ hM₁ hn
  let t := meshStep x₀ n / x₀
  let s := 1 / (α * x₀)
  have ht0 : 0 < t := div_pos (meshStep_pos hx₀ hn) hx₀
  have hs0 : 0 < s := by positivity
  have hdecomp : a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α (meshStep x₀ n) =
      (a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n)) +
        s * ((1 - t) ^ 2 * (4 + t) / 6) + s ^ 2 * (1 - t) ^ 2 := by
    rw [a4RobinCoeff_def, a5RobinCoeff_def, a4Coeff_def]; dsimp [t, s]
    field_simp [hx₀.ne', hα.ne']; ring
  have hextra : 0 ≤ s * ((1 - t) ^ 2 * (4 + t) / 6) + s ^ 2 * (1 - t) ^ 2 := by positivity
  linarith

/-- Continuous optimal distributed control $g_{\alpha,\mathrm{op}}$ for $(P_{1\alpha})$, defined
in `q`-division-free form for all $q, b, z_d \in \mathbb{R}$. -/
@[nolint defsWithUnderscore] noncomputable def gRobinOp (x₀ α q b zd M₁ : ℝ) : ℝ :=
  let s := 1 / (α * x₀)
  ((5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)) /
    (3 * x₀ * a4RobinCoeff x₀ α M₁)

/-- Definitional expansion of `gRobinOp`. -/
theorem gRobinOp_def (x₀ α q b zd M₁ : ℝ) :
    gRobinOp x₀ α q b zd M₁ =
      let s := 1 / (α * x₀)
      ((5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)) /
        (3 * x₀ * a4RobinCoeff x₀ α M₁) := by rfl

/-- Discrete optimal distributed control $g_{\alpha,\mathrm{op}}^h$ for $(P_{1\alpha}^h)$, defined
in `q`-division-free form for all $q, b, z_d \in \mathbb{R}$. -/
@[nolint defsWithUnderscore] noncomputable def gRobinHop (x₀ : ℝ) (n : ℕ) (α q b zd M₁ : ℝ) : ℝ :=
  let h := meshStep x₀ n
  let s := 1 / (α * x₀)
  let qA₁ := (5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)
  let qA₂ := 3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
    s * (-(9 / 4) * q - 3 * q * s + 3 * (b - zd) / x₀)
  let qA₃ := (b - zd) / (4 * x₀) - (1 / 8) * q - (1 / 4) * q * s
  (qA₁ + (h / x₀) * qA₂ + (h ^ 2 / x₀ ^ 2) * qA₃) /
    (3 * x₀ * (a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α h))

/-- Definitional expansion of `gRobinHop`. -/
theorem gRobinHop_def (x₀ : ℝ) (n : ℕ) (α q b zd M₁ : ℝ) :
    gRobinHop x₀ n α q b zd M₁ =
      let h := meshStep x₀ n
      let s := 1 / (α * x₀)
      let qA₁ := (5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)
      let qA₂ := 3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
        s * (-(9 / 4) * q - 3 * q * s + 3 * (b - zd) / x₀)
      let qA₃ := (b - zd) / (4 * x₀) - (1 / 8) * q - (1 / 4) * q * s
      (qA₁ + (h / x₀) * qA₂ + (h ^ 2 / x₀ ^ 2) * qA₃) /
        (3 * x₀ * (a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α h)) := by rfl

/-- Exact first-order convergence constant $C_{2\alpha}$ for
$|J_{1\alpha}^h(g) - J_{1\alpha}(g)| / h$, valid for all $q, b, z_d, g \in \mathbb{R}$. -/
@[nolint defsWithUnderscore] noncomputable def c2RobinCorr (x₀ y₀ α q b zd g : ℝ) : ℝ :=
  (1 / 2) * x₀ ^ 2 * y₀ * |g| *
    |g * x₀ ^ 2 * (-(5 / 24) - (7 / 6) / (α * x₀) - 2 / (α ^ 2 * x₀ ^ 2)) +
      q * x₀ * (1 / 3 + (3 / 2) / (α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) +
      (b - zd) * (-(1 / 2) - 2 / (α * x₀))|

/-- Literally printed constant $C_{2\alpha}$ omitting $|q|$ outside the outer absolute value. -/
@[nolint defsWithUnderscore] noncomputable def c2RobinStated (x₀ y₀ α q b zd g : ℝ) : ℝ :=
  (1 / 2) * x₀ ^ 3 * y₀ * |g| *
    |(g * x₀ / q) * (-(5 / 24) - (7 / 6) * (1 / (α * x₀)) - 2 / (α ^ 2 * x₀ ^ 2)) +
      1 / 3 + (3 / 2) * (1 / (α * x₀)) + 2 / (α ^ 2 * x₀ ^ 2) +
      ((b - zd) / (q * x₀)) * (-(1 / 2) - 2 / (α * x₀))|

/-- Definitional expansion of `c2RobinStated`. -/
theorem c2RobinStated_def (x₀ y₀ α q b zd g : ℝ) :
    c2RobinStated x₀ y₀ α q b zd g = (1 / 2) * x₀ ^ 3 * y₀ * |g| *
      |(g * x₀ / q) * (-(5 / 24) - (7 / 6) * (1 / (α * x₀)) - 2 / (α ^ 2 * x₀ ^ 2)) +
        1 / 3 + (3 / 2) * (1 / (α * x₀)) + 2 / (α ^ 2 * x₀ ^ 2) +
        ((b - zd) / (q * x₀)) * (-(1 / 2) - 2 / (α * x₀))| := by rfl

/-- Exact signed first-order slope $C_{3\alpha}^*$ of
$(g_{\alpha,\mathrm{op}}^h - g_{\alpha,\mathrm{op}}) / h$. -/
@[nolint defsWithUnderscore] noncomputable def c3RobinStarCorr (x₀ α q b zd M₁ : ℝ) : ℝ :=
  let s := 1 / (α * x₀)
  let qA₁ := (5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)
  let qA₂ := 3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
    s * (-(9 / 4) * q - 3 * q * s + 3 * (b - zd) / x₀)
  ((1 / (3 * x₀ ^ 2)) *
      (qA₂ * a4RobinCoeff x₀ α M₁ +
        (5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * qA₁)) /
    a4RobinCoeff x₀ α M₁ ^ 2

/-- Exact first-order rate $C_{3\alpha} = |C_{3\alpha}^*|$ for
$|g_{\alpha,\mathrm{op}} - g_{\alpha,\mathrm{op}}^h| / h$. -/
@[nolint defsWithUnderscore]
noncomputable def c3RobinCorr (x₀ α q b zd M₁ : ℝ) : ℝ := |c3RobinStarCorr x₀ α q b zd M₁|

/-- Definitional expansion of `c3RobinCorr`. -/
theorem c3RobinCorr_def (x₀ α q b zd M₁ : ℝ) :
    c3RobinCorr x₀ α q b zd M₁ = |c3RobinStarCorr x₀ α q b zd M₁| := by rfl

/-- Literally printed signed slope $C_{3\alpha}^*$ omitting $\frac{2}{\alpha^2 x_0^2}$. -/
@[nolint defsWithUnderscore] noncomputable def c3RobinStarStated (x₀ α q b zd M₁ : ℝ) : ℝ :=
  (q / (3 * x₀ ^ 2)) *
    ((a2RobinCoeff x₀ α q b zd * a4RobinCoeff x₀ α M₁ +
        (5 / 24 + 7 / (6 * α * x₀)) * a1RobinCoeff x₀ α q b zd) /
      a4RobinCoeff x₀ α M₁ ^ 2)

/-- Definitional expansion of `c3RobinStarStated`. -/
theorem c3RobinStarStated_def (x₀ α q b zd M₁ : ℝ) :
    c3RobinStarStated x₀ α q b zd M₁ = (q / (3 * x₀ ^ 2)) *
      ((a2RobinCoeff x₀ α q b zd * a4RobinCoeff x₀ α M₁ +
          (5 / 24 + 7 / (6 * α * x₀)) * a1RobinCoeff x₀ α q b zd) /
        a4RobinCoeff x₀ α M₁ ^ 2) := by rfl

/-- Literally printed constant $C_{3\alpha} = |C_{3\alpha}^{*,\mathrm{stated}}|$. -/
@[nolint defsWithUnderscore]
noncomputable def c3RobinStated (x₀ α q b zd M₁ : ℝ) : ℝ := |c3RobinStarStated x₀ α q b zd M₁|

/-- Definitional expansion of `c3RobinStated`. -/
theorem c3RobinStated_def (x₀ α q b zd M₁ : ℝ) :
    c3RobinStated x₀ α q b zd M₁ = |c3RobinStarStated x₀ α q b zd M₁| := by rfl

/-- Exact first-order optimal-cost convergence constant $C_{4\alpha}$ for
$|J_{1\alpha}(g_{\alpha,\mathrm{op}}) - J_{1\alpha}^h(g_{\alpha,\mathrm{op}}^h)| / h$. -/
@[nolint defsWithUnderscore] noncomputable def c4RobinCorr (x₀ y₀ α q b zd M₁ : ℝ) : ℝ :=
  let s := 1 / (α * x₀)
  let qA₂ := 3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
    s * (-(9 / 4) * q - 3 * q * s + 3 * (b - zd) / x₀)
  let G := gRobinOp x₀ α q b zd M₁
  (1 / 2) * x₀ ^ 2 * y₀ *
    |(5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * G ^ 2 * x₀ ^ 2 +
      (2 / 3) * qA₂ * G * x₀|

/-- Literally printed constant $C_{4\alpha}$ omitting
$\frac{2}{\alpha^2 x_0^2} g_{\alpha,\mathrm{op}}^2$ and using `c3RobinStarStated`. -/
@[nolint defsWithUnderscore] noncomputable def c4RobinStated (x₀ y₀ α q b zd M₁ : ℝ) : ℝ :=
  let G := gRobinOp x₀ α q b zd M₁
  let c := c3RobinStarStated x₀ α q b zd M₁
  (1 / 2) * x₀ ^ 2 * y₀ * q ^ 2 *
    |-2 * a4RobinCoeff x₀ α M₁ * c * G * x₀ ^ 3 / q ^ 2 +
      (5 / 24) * G ^ 2 * x₀ ^ 2 / q ^ 2 + (7 / 6) * G ^ 2 * x₀ / (α * q ^ 2) +
      (2 / 3) * a1RobinCoeff x₀ α q b zd * c * x₀ ^ 2 / q +
      (2 / 3) * a2RobinCoeff x₀ α q b zd * G * x₀ / q|

/-- Definitional expansion of `c4RobinStated`. -/
theorem c4RobinStated_def (x₀ y₀ α q b zd M₁ : ℝ) :
    c4RobinStated x₀ y₀ α q b zd M₁ =
      let G := gRobinOp x₀ α q b zd M₁; let c := c3RobinStarStated x₀ α q b zd M₁
      (1 / 2) * x₀ ^ 2 * y₀ * q ^ 2 *
        |-2 * a4RobinCoeff x₀ α M₁ * c * G * x₀ ^ 3 / q ^ 2 +
          (5 / 24) * G ^ 2 * x₀ ^ 2 / q ^ 2 + (7 / 6) * G ^ 2 * x₀ / (α * q ^ 2) +
          (2 / 3) * a1RobinCoeff x₀ α q b zd * c * x₀ ^ 2 / q +
          (2 / 3) * a2RobinCoeff x₀ α q b zd * G * x₀ / q| := by rfl

/-- Exact first-order $L^2(\Omega)$ state-error constant $C_{5\alpha}$ for
$\|u_{\alpha, g_{\alpha,\mathrm{op}}} - u_\alpha^h(g_{\alpha,\mathrm{op}}^h)\|_H / h$. -/
@[nolint defsWithUnderscore] noncomputable def c5RobinCorr (x₀ y₀ α q b zd M₁ : ℝ) : ℝ :=
  let G := gRobinOp x₀ α q b zd M₁
  let c := c3RobinStarCorr x₀ α q b zd M₁
  let s := 1 / (α * x₀)
  Real.sqrt ((1 / 120) * x₀ ^ 3 * y₀ *
    ((10 * G ^ 2 - 25 * x₀ * G * c + 16 * x₀ ^ 2 * c ^ 2) +
      s * (60 * G ^ 2 - 140 * x₀ * G * c + 80 * x₀ ^ 2 * c ^ 2) +
      s ^ 2 * (120 * G ^ 2 - 240 * x₀ * G * c + 120 * x₀ ^ 2 * c ^ 2)))

/-- Literally printed constant $C_{5\alpha}$. -/
@[nolint defsWithUnderscore] noncomputable def c5RobinStated (x₀ y₀ α q b zd M₁ : ℝ) : ℝ :=
  let G := gRobinOp x₀ α q b zd M₁
  let G₀ := gop x₀ q b zd M₁
  let c := c3RobinStarStated x₀ α q b zd M₁
  let s := 1 / (α * x₀)
  |G| * Real.sqrt ((1 / 120) * x₀ ^ 3 * y₀ *
    (10 - 25 * (x₀ * c / G₀) + 16 * (x₀ * c / G₀) ^ 2 +
      s * (60 + 120 * s - 240 * c / (α * G) + 120 * c * x₀ / (α * G ^ 2) -
        140 * c * x₀ / G + 80 * c * x₀ ^ 2 / G ^ 2)))

/-- Definitional expansion of `c5RobinStated`. -/
theorem c5RobinStated_def (x₀ y₀ α q b zd M₁ : ℝ) :
    c5RobinStated x₀ y₀ α q b zd M₁ =
      let G := gRobinOp x₀ α q b zd M₁; let G₀ := gop x₀ q b zd M₁
      let c := c3RobinStarStated x₀ α q b zd M₁; let s := 1 / (α * x₀)
      |G| * Real.sqrt ((1 / 120) * x₀ ^ 3 * y₀ *
        (10 - 25 * (x₀ * c / G₀) + 16 * (x₀ * c / G₀) ^ 2 +
          s * (60 + 120 * s - 240 * c / (α * G) + 120 * c * x₀ / (α * G ^ 2) -
            140 * c * x₀ / G + 80 * c * x₀ ^ 2 / G ^ 2))) := by rfl

/-- Exact first-order $L^2(\Omega)$ spatial-derivative error constant $C_{6\alpha}$ for
$\|\partial_x u_{\alpha, g_{\alpha,\mathrm{op}}} -
  \partial_x u_\alpha^h(g_{\alpha,\mathrm{op}}^h)\|_H / h$. -/
@[nolint defsWithUnderscore] noncomputable def c6RobinCorr (x₀ y₀ α q b zd M₁ : ℝ) : ℝ :=
  let G := gRobinOp x₀ α q b zd M₁
  let c := c3RobinStarCorr x₀ α q b zd M₁
  Real.sqrt ((x₀ * y₀ / 6) * (2 * G ^ 2 - 3 * x₀ * G * c + 2 * x₀ ^ 2 * c ^ 2))

/-- Literally printed constant $C_{6\alpha}$ evaluated with `c3RobinStarStated`. -/
@[nolint defsWithUnderscore] noncomputable def c6RobinStated (x₀ y₀ α q b zd M₁ : ℝ) : ℝ :=
  let G := gRobinOp x₀ α q b zd M₁
  let c := c3RobinStarStated x₀ α q b zd M₁
  |G| * Real.sqrt ((x₀ * y₀ / 6) * (2 - 3 * (x₀ * c / G) + 2 * (x₀ * c / G) ^ 2))

/-- Definitional expansion of `c6RobinStated`. -/
theorem c6RobinStated_def (x₀ y₀ α q b zd M₁ : ℝ) :
    c6RobinStated x₀ y₀ α q b zd M₁ =
      let G := gRobinOp x₀ α q b zd M₁; let c := c3RobinStarStated x₀ α q b zd M₁
      |G| * Real.sqrt ((x₀ * y₀ / 6) * (2 - 3 * (x₀ * c / G) + 2 * (x₀ * c / G) ^ 2)) := by rfl

/-! ### Factored-form bridge identities ($q \ne 0$ and $g_{\alpha,\mathrm{op}} \ne 0$) -/

/-- When $q \ne 0$, `gRobinOp` coincides with $\frac{q}{3 x_0} \frac{A_{1\alpha}}{A_{4\alpha}}$. -/
theorem gRobinOp_eq_factored {x₀ α q b zd M₁ : ℝ} (hq : q ≠ 0) :
    gRobinOp x₀ α q b zd M₁ =
      (q / (3 * x₀)) * (a1RobinCoeff x₀ α q b zd / a4RobinCoeff x₀ α M₁) := by
  dsimp [gRobinOp, a1RobinCoeff]
  by_cases hx : x₀ = 0
  · subst hx; simp
  · by_cases ha4 : a4RobinCoeff x₀ α M₁ = 0
    · rw [ha4]; simp
    · by_cases hα : α = 0
      · subst hα; simp only [zero_mul, div_zero, mul_zero, add_zero]; field_simp [hq, hx, ha4]
      · field_simp [hq, hx, hα, ha4]

/-- Explicit formula for the optimal continuous convective state
$u_{\alpha, g_{\alpha,\mathrm{op}}}(x, y)$. -/
theorem exactRobinState_gRobinOp_apply (x₀ α q b zd M₁ x y : ℝ) :
    exactRobinState x₀ α (gRobinOp x₀ α q b zd M₁) q b (x, y) =
      -(1 / 2) * gRobinOp x₀ α q b zd M₁ * x ^ 2 + (gRobinOp x₀ α q b zd M₁ * x₀ - q) * x +
        (gRobinOp x₀ α q b zd M₁ * x₀ - q) / α + b :=
  exactRobinState_apply _ _ _ _ _ _ _

/-- When $q \ne 0$, `gRobinHop` coincides with the $q$-factored quotient in terms of
$A_{1\alpha}$–$A_{5\alpha}$. -/
theorem gRobinHop_eq_factored {x₀ : ℝ} (n : ℕ) {α q b zd M₁ : ℝ} (hq : q ≠ 0) :
    gRobinHop x₀ n α q b zd M₁ =
      (q / (3 * x₀)) *
        ((a1RobinCoeff x₀ α q b zd + (meshStep x₀ n / x₀) * a2RobinCoeff x₀ α q b zd +
            (meshStep x₀ n ^ 2 / x₀ ^ 2) * a3RobinCoeff x₀ α q b zd) /
          (a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α (meshStep x₀ n))) := by
  dsimp [gRobinHop, a1RobinCoeff, a2RobinCoeff, a3RobinCoeff]
  by_cases hx : x₀ = 0
  · subst hx; simp
  · by_cases hden : a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α (meshStep x₀ n) = 0
    · rw [hden]; simp
    · by_cases hα : α = 0
      · subst hα; simp only [zero_mul, div_zero, mul_zero, add_zero, sub_zero]
        field_simp [hq, hx, hden]
      · field_simp [hq, hx, hα, hden]

/-- Relation $C_{2\alpha}^{\mathrm{corr}} = |q| C_{2\alpha}^{\mathrm{stated}}$ whenever
$x_0 \ge 0$ and $q \ne 0$. -/
theorem c2RobinCorr_eq_abs_q_mul_c2RobinStated {x₀ y₀ α q b zd g : ℝ} (hx₀ : 0 ≤ x₀)
    (hq : q ≠ 0) :
    c2RobinCorr x₀ y₀ α q b zd g = |q| * c2RobinStated x₀ y₀ α q b zd g := by
  dsimp [c2RobinCorr, c2RobinStated]
  by_cases hx : x₀ = 0
  · subst hx; simp
  · have hrew : |q| * ((1 / 2) * x₀ ^ 3 * y₀ * |g| *
          |(g * x₀ / q) * (-(5 / 24) - (7 / 6) * (1 / (α * x₀)) - 2 / (α ^ 2 * x₀ ^ 2)) +
            1 / 3 + (3 / 2) * (1 / (α * x₀)) + 2 / (α ^ 2 * x₀ ^ 2) +
            ((b - zd) / (q * x₀)) * (-(1 / 2) - 2 / (α * x₀))|) =
        (1 / 2) * x₀ ^ 2 * y₀ * |g| * (|q * x₀| *
          |(g * x₀ / q) * (-(5 / 24) - (7 / 6) * (1 / (α * x₀)) - 2 / (α ^ 2 * x₀ ^ 2)) +
            1 / 3 + (3 / 2) * (1 / (α * x₀)) + 2 / (α ^ 2 * x₀ ^ 2) +
            ((b - zd) / (q * x₀)) * (-(1 / 2) - 2 / (α * x₀))|) := by
      rw [abs_mul q x₀, abs_of_nonneg hx₀]; ring
    rw [hrew, ← abs_mul]; congr 2
    by_cases hα : α = 0
    · subst hα
      simp only [zero_mul, div_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero]
      field_simp [hq, hx]
    · field_simp [hq, hx, hα]; ring

/-- When $q \ne 0$, `c3RobinStarCorr` coincides with the $q$-factored formula containing
$\frac{5}{24} + \frac{7}{6 \alpha x_0} + \frac{2}{\alpha^2 x_0^2}$. -/
theorem c3RobinStarCorr_eq_factored {x₀ α q b zd M₁ : ℝ} (hq : q ≠ 0) :
    c3RobinStarCorr x₀ α q b zd M₁ =
      (q / (3 * x₀ ^ 2)) *
        ((a2RobinCoeff x₀ α q b zd * a4RobinCoeff x₀ α M₁ +
            (5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * a1RobinCoeff x₀ α q b zd) /
          a4RobinCoeff x₀ α M₁ ^ 2) := by
  dsimp [c3RobinStarCorr, a1RobinCoeff, a2RobinCoeff]
  by_cases hx : x₀ = 0
  · subst hx; simp
  · by_cases ha4 : a4RobinCoeff x₀ α M₁ = 0
    · rw [ha4]; simp
    · by_cases hα : α = 0
      · subst hα
        simp only [zero_mul, div_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, sub_zero]
        field_simp [hq, hx, ha4]
      · field_simp [hq, hx, hα, ha4]

/-- When $q \ne 0$ and $x_0, \alpha, M_1 > 0$, `c4RobinCorr` equals the $q^2$-factored expression
retaining the cancelling $C_{3\alpha}^*$ terms. -/
theorem c4RobinCorr_eq_factored {x₀ y₀ α q b zd M₁ : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α)
    (hM₁ : 0 < M₁) (hq : q ≠ 0) :
    c4RobinCorr x₀ y₀ α q b zd M₁ =
      let G := gRobinOp x₀ α q b zd M₁
      let c := c3RobinStarCorr x₀ α q b zd M₁
      (1 / 2) * x₀ ^ 2 * y₀ * q ^ 2 *
        |-2 * a4RobinCoeff x₀ α M₁ * c * G * x₀ ^ 3 / q ^ 2 +
          (5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * G ^ 2 * x₀ ^ 2 / q ^ 2 +
          (2 / 3) * a1RobinCoeff x₀ α q b zd * c * x₀ ^ 2 / q +
          (2 / 3) * a2RobinCoeff x₀ α q b zd * G * x₀ / q| := by
  have ha4 : 0 < a4RobinCoeff x₀ α M₁ := a4RobinCoeff_pos hx₀ hα hM₁
  dsimp only [c4RobinCorr]
  set G := gRobinOp x₀ α q b zd M₁; set c := c3RobinStarCorr x₀ α q b zd M₁
  have hcancel : -2 * a4RobinCoeff x₀ α M₁ * c * G * x₀ ^ 3 / q ^ 2 +
      (2 / 3) * a1RobinCoeff x₀ α q b zd * c * x₀ ^ 2 / q = 0 := by
    rw [show G = (q / (3 * x₀)) * (a1RobinCoeff x₀ α q b zd / a4RobinCoeff x₀ α M₁) from
      gRobinOp_eq_factored hq]
    field_simp [hq, hx₀.ne', ha4.ne']; ring
  have hmul : (5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * G ^ 2 * x₀ ^ 2 +
      (2 / 3) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
        (1 / (α * x₀)) * (-(9 / 4) * q - 3 * q * (1 / (α * x₀)) + 3 * (b - zd) / x₀)) * G * x₀ =
      q ^ 2 * (-2 * a4RobinCoeff x₀ α M₁ * c * G * x₀ ^ 3 / q ^ 2 +
        (5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * G ^ 2 * x₀ ^ 2 / q ^ 2 +
        (2 / 3) * a1RobinCoeff x₀ α q b zd * c * x₀ ^ 2 / q +
        (2 / 3) * a2RobinCoeff x₀ α q b zd * G * x₀ / q) := by
    have hlin : -2 * a4RobinCoeff x₀ α M₁ * c * G * x₀ ^ 3 / q ^ 2 +
        (5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * G ^ 2 * x₀ ^ 2 / q ^ 2 +
        (2 / 3) * a1RobinCoeff x₀ α q b zd * c * x₀ ^ 2 / q +
        (2 / 3) * a2RobinCoeff x₀ α q b zd * G * x₀ / q =
        (5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * G ^ 2 * x₀ ^ 2 / q ^ 2 +
        (2 / 3) * a2RobinCoeff x₀ α q b zd * G * x₀ / q := by linarith
    rw [hlin, a2RobinCoeff_def]; field_simp [hq, hx₀.ne', hα.ne']
  rw [hmul, abs_mul, abs_of_nonneg (sq_nonneg q)]; ring

/-- When $g_{\alpha,\mathrm{op}} \ne 0$, `c5RobinCorr` coincides with the
$|g_{\alpha,\mathrm{op}}|$-factored square-root expression. -/
theorem c5RobinCorr_eq_factored {x₀ y₀ α q b zd M₁ : ℝ}
    (hgop : gRobinOp x₀ α q b zd M₁ ≠ 0) :
    c5RobinCorr x₀ y₀ α q b zd M₁ =
      let G := gRobinOp x₀ α q b zd M₁; let c := c3RobinStarCorr x₀ α q b zd M₁
      let s := 1 / (α * x₀)
      |G| * Real.sqrt ((1 / 120) * x₀ ^ 3 * y₀ *
        ((10 - 25 * (x₀ * c / G) + 16 * (x₀ * c / G) ^ 2) +
          s * (60 - 140 * (x₀ * c / G) + 80 * (x₀ * c / G) ^ 2) +
          s ^ 2 * (120 - 240 * (x₀ * c / G) + 120 * (x₀ * c / G) ^ 2))) := by
  dsimp only [c5RobinCorr]
  set G := gRobinOp x₀ α q b zd M₁; set c := c3RobinStarCorr x₀ α q b zd M₁; set s := 1 / (α * x₀)
  have hrad : (1 / 120) * x₀ ^ 3 * y₀ *
        ((10 * G ^ 2 - 25 * x₀ * G * c + 16 * x₀ ^ 2 * c ^ 2) +
          s * (60 * G ^ 2 - 140 * x₀ * G * c + 80 * x₀ ^ 2 * c ^ 2) +
          s ^ 2 * (120 * G ^ 2 - 240 * x₀ * G * c + 120 * x₀ ^ 2 * c ^ 2)) =
      G ^ 2 * ((1 / 120) * x₀ ^ 3 * y₀ *
        ((10 - 25 * (x₀ * c / G) + 16 * (x₀ * c / G) ^ 2) +
          s * (60 - 140 * (x₀ * c / G) + 80 * (x₀ * c / G) ^ 2) +
          s ^ 2 * (120 - 240 * (x₀ * c / G) + 120 * (x₀ * c / G) ^ 2))) := by field_simp [hgop]
  rw [hrad, Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq_eq_abs]

/-- When $g_{\alpha,\mathrm{op}} \ne 0$, `c6RobinCorr` coincides with the
$|g_{\alpha,\mathrm{op}}|$-factored square-root expression. -/
theorem c6RobinCorr_eq_factored {x₀ y₀ α q b zd M₁ : ℝ}
    (hgop : gRobinOp x₀ α q b zd M₁ ≠ 0) :
    c6RobinCorr x₀ y₀ α q b zd M₁ =
      let G := gRobinOp x₀ α q b zd M₁; let c := c3RobinStarCorr x₀ α q b zd M₁
      |G| * Real.sqrt ((x₀ * y₀ / 6) * (2 - 3 * (x₀ * c / G) + 2 * (x₀ * c / G) ^ 2)) := by
  dsimp only [c6RobinCorr]
  set G := gRobinOp x₀ α q b zd M₁; set c := c3RobinStarCorr x₀ α q b zd M₁
  have hrad : (x₀ * y₀ / 6) * (2 * G ^ 2 - 3 * x₀ * G * c + 2 * x₀ ^ 2 * c ^ 2) =
      G ^ 2 * ((x₀ * y₀ / 6) * (2 - 3 * (x₀ * c / G) + 2 * (x₀ * c / G) ^ 2)) := by
    field_simp [hgop]
  rw [hrad, Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq_eq_abs]

/-! ### Explicit cost expansions and global optimality for $(P_{1\alpha})$ and $(P_{1\alpha}^h)$ -/

/-- Explicit `q`-division-free polynomial representation of $J_{1\alpha}(g)$. -/
theorem costJ1Robin_eq_explicit {x₀ y₀ α : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α)
    (q b zd M₁ g : ℝ) :
    costJ1Robin x₀ y₀ α q b zd M₁ g =
      costJ1 x₀ y₀ q b zd M₁ g +
        (x₀ ^ 2 * y₀ / (2 * α)) *
          (g ^ 2 * x₀ ^ 2 * (2 / 3 + 1 / (α * x₀)) +
            g * x₀ * ((-(5 / 3) - 2 / (α * x₀)) * q + 2 * (b - zd) / x₀) +
            q ^ 2 * (1 + 1 / (α * x₀)) - 2 * q * (b - zd) / x₀) := by
  rw [costJ1Robin_def, hNorm_sq_const hx₀.le hy₀ g, costJ1_eq_explicit hx₀ hy₀, a4Coeff_def]
  have hu := hNorm_sq_of_quad_cell (n := 1) hx₀ hy₀ Nat.one_pos
    (fun p ↦ exactRobinState x₀ α g q b p - zd) (-(1 / 2) * g) 0 (g * x₀ - q)
    (b - zd + (g * x₀ - q) / α) (fun _ _ x _ y _ ↦ by rw [exactRobinState_apply]; ring)
  rw [hu]; dsimp only; field_simp [hx₀.ne', hα.ne']; ring

/-- When $q \ne 0$, $J_{1\alpha}(g)$ coincides with the $q^2$-factored formula. -/
theorem costJ1Robin_eq_factored {x₀ y₀ α : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α)
    {q : ℝ} (hq : q ≠ 0) (b zd M₁ g : ℝ) :
    costJ1Robin x₀ y₀ α q b zd M₁ g =
      costJ1 x₀ y₀ q b zd M₁ g +
        (x₀ ^ 2 * y₀ * q ^ 2 / (2 * α)) *
          ((g ^ 2 * x₀ ^ 2 / q ^ 2) * (2 / 3 + 1 / (α * x₀)) +
            (g * x₀ / q) * (-(5 / 3) - 2 / (α * x₀) + 2 * (b - zd) / (q * x₀)) +
            1 + 1 / (α * x₀) - 2 * (b - zd) / (q * x₀)) := by
  rw [costJ1Robin_eq_explicit hx₀ hy₀ hα]; field_simp [hx₀.ne', hα.ne', hq]; ring

private noncomputable def rCost0 (x₀ y₀ α q b zd : ℝ) : ℝ :=
  (1 / 2) * x₀ * y₀ * ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2) +
    (x₀ ^ 2 * y₀ / (2 * α)) * (q ^ 2 * (1 + 1 / (α * x₀)) - 2 * q * (b - zd) / x₀)

private theorem costJ1Robin_quad {x₀ y₀ α : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α)
    (q b zd M₁ g : ℝ) :
    costJ1Robin x₀ y₀ α q b zd M₁ g =
      (1 / 2) * x₀ ^ 5 * y₀ * a4RobinCoeff x₀ α M₁ * g ^ 2 +
        (-(1 / 3) * x₀ ^ 4 * y₀ *
          ((5 / 8) * q - (b - zd) / x₀ +
            (1 / (α * x₀)) * ((5 / 2) * q + 3 * q * (1 / (α * x₀)) - 3 * (b - zd) / x₀))) * g +
        rCost0 x₀ y₀ α q b zd := by
  rw [costJ1Robin_eq_explicit hx₀ hy₀ hα, costJ1_eq_explicit hx₀ hy₀, a4RobinCoeff_def, a4Coeff_def]
  dsimp [rCost0]; field_simp [hx₀.ne', hα.ne']; ring

/-- Global optimality and uniqueness of $g_{\alpha,\mathrm{op}}$ as the minimizer of
$J_{1\alpha}$ over $\mathbb{R}$ for all real data $q, b, z_d$. -/
theorem costJ1Robin_gRobinOp_isLeast {x₀ y₀ α M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hα : 0 < α) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    IsLeast (range (costJ1Robin x₀ y₀ α q b zd M₁))
        (costJ1Robin x₀ y₀ α q b zd M₁ (gRobinOp x₀ α q b zd M₁)) ∧
      ∀ g, costJ1Robin x₀ y₀ α q b zd M₁ (gRobinOp x₀ α q b zd M₁) ≤
          costJ1Robin x₀ y₀ α q b zd M₁ g ∧
        (costJ1Robin x₀ y₀ α q b zd M₁ g =
            costJ1Robin x₀ y₀ α q b zd M₁ (gRobinOp x₀ α q b zd M₁) ↔
          g = gRobinOp x₀ α q b zd M₁) := by
  have ha4 : 0 < a4RobinCoeff x₀ α M₁ := a4RobinCoeff_pos hx₀ hα hM₁
  refine quadratic_unique_minimizer (A := (1 / 2) * x₀ ^ 5 * y₀ * a4RobinCoeff x₀ α M₁)
    (B := -(1 / 3) * x₀ ^ 4 * y₀ * ((5 / 8) * q - (b - zd) / x₀ +
      (1 / (α * x₀)) * ((5 / 2) * q + 3 * q * (1 / (α * x₀)) - 3 * (b - zd) / x₀)))
    (C := rCost0 x₀ y₀ α q b zd) (by positivity)
    (costJ1Robin_quad hx₀ hy₀.le hα q b zd M₁) ?_
  dsimp [gRobinOp]; field_simp [hx₀.ne', hy₀.ne', ha4.ne']

/-- Explicit `q`-division-free polynomial representation of $J_{1\alpha}^h(g)$. -/
theorem discreteCostJ1Robin_eq_explicit {x₀ y₀ α : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hn : 0 < n) (q b zd M₁ g : ℝ) :
    discreteCostJ1Robin x₀ y₀ n α q b zd M₁ g =
      let h := meshStep x₀ n; let t := h / x₀; let s := 1 / (α * x₀)
      costJ1Robin x₀ y₀ α q b zd M₁ g +
        (1 / 2) * x₀ ^ 2 * y₀ * g * h *
          (g * x₀ ^ 2 *
              (-(5 / 24) + (1 / 36) * t + (1 / 24) * t ^ 2 + (1 / 180) * t ^ 3 +
                s * (-(7 / 6) + (1 / 3) * t + (1 / 6) * t ^ 2) + s ^ 2 * (-2 + t)) +
            q * x₀ * (1 / 3 + (1 / 12) * t + s * (3 / 2 + (1 / 6) * t) + 2 * s ^ 2) +
            (b - zd) * (-(1 / 2) - (1 / 6) * t - 2 * s)) := by
  rw [discreteCostJ1Robin_def, hNorm_sq_const hx₀.le hy₀ g,
    costJ1Robin_eq_explicit hx₀ hy₀ hα, costJ1_eq_explicit hx₀ hy₀, a4Coeff_def]
  have hu := hNorm_sq_of_quad_cell hx₀ hy₀ hn (fun p ↦ discreteRobinState x₀ n α g q b p - zd)
    0 g (g * x₀ - q) (b - zd + (g * x₀ - q) / α - (g * meshStep x₀ n) / α)
    (fun k hk x hx y _ ↦ by
      rw [discreteRobinState_eq_on_Icc hx₀ hk α g q b ⟨hx.1.le, hx.2.le⟩ y]; push_cast; ring)
  rw [hu]; dsimp only; field_simp [hx₀.ne', hα.ne']; ring

/-- When $q \ne 0$, $J_{1\alpha}^h(g)$ coincides with the $q$-factored display. -/
theorem discreteCostJ1Robin_eq_factored {x₀ y₀ α : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hn : 0 < n) {q : ℝ} (hq : q ≠ 0) (b zd M₁ g : ℝ) :
    discreteCostJ1Robin x₀ y₀ n α q b zd M₁ g =
      let h := meshStep x₀ n
      costJ1Robin x₀ y₀ α q b zd M₁ g +
        (1 / 2) * x₀ ^ 3 * y₀ * g * q * h *
          ((g * x₀ / q) *
              (-(5 / 24) + (1 / 36) * (h / x₀) + (1 / 24) * (h ^ 2 / x₀ ^ 2) +
                (1 / 180) * (h ^ 3 / x₀ ^ 3) +
                (1 / (α * x₀)) * (-(7 / 6) + (1 / 3) * (h / x₀) + (1 / 6) * (h ^ 2 / x₀ ^ 2)) +
                (1 / (α ^ 2 * x₀ ^ 2)) * (-2 + h / x₀)) +
            1 / 3 + (1 / 12) * (h / x₀) +
            (1 / (α * x₀)) * (3 / 2 + (1 / 6) * (h / x₀)) + 2 / (α ^ 2 * x₀ ^ 2) +
            ((b - zd) / (q * x₀)) * (-(1 / 2) - (1 / 6) * (h / x₀) - 2 / (α * x₀))) := by
  rw [discreteCostJ1Robin_eq_explicit hx₀ hy₀ hα hn]; dsimp only
  field_simp [hx₀.ne', hα.ne', hq]; ring

private theorem discreteCostJ1Robin_quad {x₀ y₀ α : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hn : 0 < n) (q b zd M₁ g : ℝ) :
    discreteCostJ1Robin x₀ y₀ n α q b zd M₁ g =
      let h := meshStep x₀ n; let s := 1 / (α * x₀)
      let num := ((5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)) +
        (h / x₀) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
          s * (-(9 / 4) * q - 3 * q * s + 3 * (b - zd) / x₀)) +
        (h ^ 2 / x₀ ^ 2) * ((b - zd) / (4 * x₀) - (1 / 8) * q - (1 / 4) * q * s)
      (1 / 2) * x₀ ^ 5 * y₀ * (a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α h) * g ^ 2 +
        (-(1 / 3) * x₀ ^ 4 * y₀ * num) * g + rCost0 x₀ y₀ α q b zd := by
  rw [discreteCostJ1Robin_eq_explicit hx₀ hy₀ hα hn, costJ1Robin_quad hx₀ hy₀ hα]; dsimp only
  rw [a5RobinCoeff_def, a5Coeff_def]; field_simp [hx₀.ne', hα.ne']; ring

/-- Global optimality and uniqueness of $g_{\alpha,\mathrm{op}}^h$ as the minimizer of
$J_{1\alpha}^h$ over $\mathbb{R}$ for all $n \ge 1$ and all real data $q, b, z_d$. -/
theorem discreteCostJ1Robin_gRobinHop_isLeast {x₀ y₀ α M₁ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 < y₀) (hα : 0 < α) (hM₁ : 0 < M₁) (hn : 0 < n) (q b zd : ℝ) :
    IsLeast (range (discreteCostJ1Robin x₀ y₀ n α q b zd M₁))
        (discreteCostJ1Robin x₀ y₀ n α q b zd M₁ (gRobinHop x₀ n α q b zd M₁)) ∧
      ∀ g, discreteCostJ1Robin x₀ y₀ n α q b zd M₁ (gRobinHop x₀ n α q b zd M₁) ≤
          discreteCostJ1Robin x₀ y₀ n α q b zd M₁ g ∧
        (discreteCostJ1Robin x₀ y₀ n α q b zd M₁ g =
            discreteCostJ1Robin x₀ y₀ n α q b zd M₁ (gRobinHop x₀ n α q b zd M₁) ↔
          g = gRobinHop x₀ n α q b zd M₁) := by
  let h := meshStep x₀ n; let s := 1 / (α * x₀)
  have ha45 := a4RobinCoeff_add_a5RobinCoeff_pos hx₀ hα hM₁ hn
  let num := ((5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)) +
    (h / x₀) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
      s * (-(9 / 4) * q - 3 * q * s + 3 * (b - zd) / x₀)) +
    (h ^ 2 / x₀ ^ 2) * ((b - zd) / (4 * x₀) - (1 / 8) * q - (1 / 4) * q * s)
  refine quadratic_unique_minimizer
    (A := (1 / 2) * x₀ ^ 5 * y₀ * (a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α h))
    (B := -(1 / 3) * x₀ ^ 4 * y₀ * num) (C := rCost0 x₀ y₀ α q b zd) (by positivity)
    (discreteCostJ1Robin_quad hx₀ hy₀.le hα hn q b zd M₁) ?_
  dsimp [gRobinHop, num, s, h]; field_simp [hx₀.ne', hy₀.ne', ha45.ne']

/-! ### First-order convergence rates, $\alpha \to \infty$ limits, and counterexamples -/

private theorem tendsto_meshStep_div_x0 (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ meshStep x₀ n / x₀) atTop (nhds 0) := by
  simpa using (tendsto_meshStep_atTop_zero x₀).div_const x₀

private theorem tendsto_inv_alpha_mul (x₀ : ℝ) :
    Tendsto (fun α : ℝ ↦ 1 / (α * x₀)) atTop (nhds 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const x₀⁻¹
  rw [zero_mul] at h
  exact h.congr fun α ↦ by rw [one_div, mul_inv]

private theorem tendsto_inv_alpha_comp (x₀ : ℝ) {L : ℝ} {f : ℝ → ℝ} (F : ℝ → ℝ) (hF : Continuous F)
    (h0 : F 0 = L) (hf : ∀ α, F (1 / (α * x₀)) = f α) : Tendsto f atTop (nhds L) := by
  rw [← h0]; exact ((hF.tendsto 0).comp (tendsto_inv_alpha_mul x₀)).congr hf

private noncomputable def robinB5 (s t : ℝ) : ℝ :=
  (-(5 / 24) + (1 / 36) * t + (1 / 24) * t ^ 2 + (1 / 180) * t ^ 3) +
    s * (-(7 / 6) + t / 3 + t ^ 2 / 6 + s * (-2 + t))

private theorem a5RobinCoeff_eq_robinB5 {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) (h : ℝ) :
    a5RobinCoeff x₀ α h = (h / x₀) * robinB5 (1 / (α * x₀)) (h / x₀) := by
  rw [a5RobinCoeff_def, a5Coeff_def]; dsimp [robinB5]; field_simp [hx₀.ne', hα.ne']; ring

/-- Repaired first-order estimate
$\lim_{n \to \infty} |J_{1\alpha}^h(g) - J_{1\alpha}(g)| / h = C_{2\alpha}$ for all
$q, b, z_d, g \in \mathbb{R}$. -/
theorem tendsto_costJ1Robin_sub_discrete_div_meshStep {x₀ y₀ α : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : 0 < α) (q b zd M₁ g : ℝ) :
    Tendsto (fun n : ℕ ↦
        |discreteCostJ1Robin x₀ y₀ n α q b zd M₁ g - costJ1Robin x₀ y₀ α q b zd M₁ g| /
          meshStep x₀ n)
      atTop (nhds (c2RobinCorr x₀ y₀ α q b zd g)) := by
  let s := 1 / (α * x₀)
  let P : ℝ → ℝ := fun t ↦ (1 / 2) * x₀ ^ 2 * y₀ * g *
    (g * x₀ ^ 2 * robinB5 s t +
      q * x₀ * (1 / 3 + (1 / 12) * t + s * (3 / 2 + (1 / 6) * t) + 2 * s ^ 2) +
      (b - zd) * (-(1 / 2) - (1 / 6) * t - 2 * s))
  have hcont : Continuous (fun t ↦ |P t|) := continuous_abs.comp (by dsimp [P, robinB5]; fun_prop)
  have hlim := (hcont.tendsto 0).comp (tendsto_meshStep_div_x0 x₀)
  have hP0 : |P 0| = c2RobinCorr x₀ y₀ α q b zd g := by
    dsimp [P, robinB5, s, c2RobinCorr]
    have hnn : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀ := by positivity
    have heq : (1 / 2) * x₀ ^ 2 * y₀ * g *
        (g * x₀ ^ 2 * ((-(5 / 24) + (1 / 36) * 0 + (1 / 24) * 0 ^ 2 + (1 / 180) * 0 ^ 3) +
            (1 / (α * x₀)) * (-(7 / 6) + 0 / 3 + 0 ^ 2 / 6 + (1 / (α * x₀)) * (-2 + 0))) +
          q * x₀ * (1 / 3 + (1 / 12) * 0 + (1 / (α * x₀)) * (3 / 2 + (1 / 6) * 0) +
            2 * (1 / (α * x₀)) ^ 2) +
          (b - zd) * (-(1 / 2) - (1 / 6) * 0 - 2 * (1 / (α * x₀)))) =
        (1 / 2) * x₀ ^ 2 * y₀ * g *
          (g * x₀ ^ 2 * (-(5 / 24) - (7 / 6) / (α * x₀) - 2 / (α ^ 2 * x₀ ^ 2)) +
            q * x₀ * (1 / 3 + (3 / 2) / (α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) +
            (b - zd) * (-(1 / 2) - 2 / (α * x₀))) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg hnn]
  rw [← hP0]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  change |P (meshStep x₀ n / x₀)| = _
  rw [discreteCostJ1Robin_eq_explicit hx₀ hy₀ hα hn]
  have hsub : (let h := meshStep x₀ n; let t := h / x₀; let s := 1 / (α * x₀)
      costJ1Robin x₀ y₀ α q b zd M₁ g + (1 / 2) * x₀ ^ 2 * y₀ * g * h *
        (g * x₀ ^ 2 * (-(5 / 24) + (1 / 36) * t + (1 / 24) * t ^ 2 + (1 / 180) * t ^ 3 +
            s * (-(7 / 6) + (1 / 3) * t + (1 / 6) * t ^ 2) + s ^ 2 * (-2 + t)) +
          q * x₀ * (1 / 3 + (1 / 12) * t + s * (3 / 2 + (1 / 6) * t) + 2 * s ^ 2) +
          (b - zd) * (-(1 / 2) - (1 / 6) * t - 2 * s))) -
      costJ1Robin x₀ y₀ α q b zd M₁ g = meshStep x₀ n * P (meshStep x₀ n / x₀) := by
    dsimp [P, robinB5, s]; ring
  rw [hsub, abs_mul (meshStep x₀ n), abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']

/-- Asymptotic limit $\lim_{\alpha \to \infty} C_{2\alpha} = C_2$ for the repaired constants. -/
theorem tendsto_c2RobinCorr_atTop (x₀ y₀ q b zd g : ℝ) :
    Tendsto (fun α : ℝ ↦ c2RobinCorr x₀ y₀ α q b zd g) atTop (nhds (c2Corr x₀ y₀ q b zd g)) :=
  tendsto_inv_alpha_comp x₀
    (fun s ↦ (1 / 2) * x₀ ^ 2 * y₀ * |g| *
      |g * x₀ ^ 2 * (-(5 / 24) - (7 / 6) * s - 2 * s ^ 2) +
        q * x₀ * (1 / 3 + (3 / 2) * s + 2 * s ^ 2) + (b - zd) * (-(1 / 2) - 2 * s)|)
    (by fun_prop) (by rw [c2Corr_def]; congr 1; congr 1; ring)
    (fun α ↦ by dsimp [c2RobinCorr]; congr 2; ring)

/-- Counterexample on strictly positive parameters ($x_0 = y_0 = \alpha = M_1 = b = z_d = g = 1$,
$q = 2$) showing that `c2RobinStated` fails both the $h \to 0$ limit and the $\alpha \to \infty$
limit to $C_2$. -/
theorem counterexample_c2RobinStated :
    ¬ Tendsto (fun n : ℕ ↦
          |discreteCostJ1Robin 1 1 n 1 2 1 1 1 1 - costJ1Robin 1 1 1 2 1 1 1 1| / meshStep 1 n)
        atTop (nhds (c2RobinStated 1 1 1 2 1 1 1)) ∧
      ¬ Tendsto (fun α : ℝ ↦ c2RobinStated 1 1 α 2 1 1 1) atTop (nhds (c2Corr 1 1 2 1 1 1)) ∧
      ¬ Tendsto (fun α : ℝ ↦ c2RobinStated 1 1 α 2 1 1 1) atTop (nhds (c2Stated 1 1 2 1 1 1)) := by
  have hne1 : c2RobinStated 1 1 1 2 1 1 1 ≠ c2RobinCorr 1 1 1 2 1 1 1 := by
    dsimp [c2RobinStated, c2RobinCorr]; norm_num
  have hlim_st : Tendsto (fun α : ℝ ↦ c2RobinStated 1 1 α 2 1 1 1) atTop (nhds (11 / 96)) :=
    tendsto_inv_alpha_comp 1
      (fun s ↦ (1 / 2) * |(1 / 2) * (-(5 / 24) - (7 / 6) * s - 2 * s ^ 2) +
        1 / 3 + (3 / 2) * s + 2 * s ^ 2|)
      (by fun_prop) (by norm_num)
      (fun α ↦ by dsimp [c2RobinStated]; congr 1 <;> [norm_num; (congr 1; ring)])
  refine ⟨fun h ↦ hne1 (tendsto_nhds_unique h
      (tendsto_costJ1Robin_sub_discrete_div_meshStep (by norm_num) (by norm_num) (by norm_num)
        2 1 1 1 1)), fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := tendsto_nhds_unique hlim_st h; rw [c2Corr_def] at heq; norm_num at heq
  · have heq := tendsto_nhds_unique hlim_st h; rw [c2Stated_def] at heq; norm_num at heq

/-- Signed first-order convergence
$\lim_{n \to \infty} (g_{\alpha,\mathrm{op}}^h - g_{\alpha,\mathrm{op}}) / h = C_{3\alpha}^*$. -/
theorem tendsto_gRobinHop_sub_gRobinOp_div_meshStep {x₀ α M₁ : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ (gRobinHop x₀ n α q b zd M₁ - gRobinOp x₀ α q b zd M₁) / meshStep x₀ n)
      atTop (nhds (c3RobinStarCorr x₀ α q b zd M₁)) := by
  have ha4 : 0 < a4RobinCoeff x₀ α M₁ := a4RobinCoeff_pos hx₀ hα hM₁
  let s := 1 / (α * x₀)
  let qA₁ := (5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)
  let qA₂ := 3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
    s * (-(9 / 4) * q - 3 * q * s + 3 * (b - zd) / x₀)
  let qA₃ := (b - zd) / (4 * x₀) - (1 / 8) * q - (1 / 4) * q * s
  let numF : ℝ → ℝ := fun t ↦ (qA₂ + t * qA₃) * a4RobinCoeff x₀ α M₁ - qA₁ * robinB5 s t
  let denF : ℝ → ℝ := fun t ↦
    3 * x₀ ^ 2 * a4RobinCoeff x₀ α M₁ * (a4RobinCoeff x₀ α M₁ + t * robinB5 s t)
  have ht0 := tendsto_meshStep_div_x0 x₀
  have hnum := ((by dsimp [numF, robinB5]; fun_prop : Continuous numF).tendsto 0).comp ht0
  have hden := ((by dsimp [denF, robinB5]; fun_prop : Continuous denF).tendsto 0).comp ht0
  have hden0 : denF 0 ≠ 0 := by dsimp [denF]; rw [zero_mul, add_zero]; positivity
  have hquot := hnum.div hden hden0
  have hval : numF 0 / denF 0 = c3RobinStarCorr x₀ α q b zd M₁ := by
    dsimp [numF, denF, robinB5, qA₁, qA₂, s, c3RobinStarCorr]
    field_simp [hx₀.ne', hα.ne', ha4.ne']; ring
  rw [← hval]
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have ha45 := a4RobinCoeff_add_a5RobinCoeff_pos hx₀ hα hM₁ hn
  have ha5 := a5RobinCoeff_eq_robinB5 hx₀ hα (meshStep x₀ n)
  dsimp only [Pi.div_apply, Function.comp_apply, numF, denF, qA₁, qA₂, qA₃, s, gRobinHop, gRobinOp]
  rw [ha5]; rw [ha5] at ha45
  set t := meshStep x₀ n / x₀
  have htpos : 0 < t := div_pos hh hx₀
  have hhmul : meshStep x₀ n = t * x₀ := (div_mul_cancel₀ _ hx₀.ne').symm
  rw [hhmul]
  set b5 := robinB5 (1 / (α * x₀)) t
  field_simp [hx₀.ne', htpos.ne', ha4.ne', ha45.ne']; ring

/-- Convergence $\lim_{n \to \infty} g_{\alpha,\mathrm{op}}^h = g_{\alpha,\mathrm{op}}$. -/
theorem tendsto_gRobinHop_gRobinOp {x₀ α M₁ : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) (hM₁ : 0 < M₁)
    (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ gRobinHop x₀ n α q b zd M₁) atTop (nhds (gRobinOp x₀ α q b zd M₁)) := by
  have hprod := (tendsto_gRobinHop_sub_gRobinOp_div_meshStep hx₀ hα hM₁ q b zd).mul
    (tendsto_meshStep_atTop_zero x₀)
  have hsum := hprod.add (tendsto_const_nhds (x := gRobinOp x₀ α q b zd M₁))
  rw [mul_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  change (gRobinHop x₀ n α q b zd M₁ - gRobinOp x₀ α q b zd M₁) / meshStep x₀ n *
    meshStep x₀ n + gRobinOp x₀ α q b zd M₁ = gRobinHop x₀ n α q b zd M₁
  rw [div_mul_cancel₀ _ hh.ne', sub_add_cancel]

/-- Repaired first-order convergence rate
$\lim_{n \to \infty} |g_{\alpha,\mathrm{op}} - g_{\alpha,\mathrm{op}}^h| / h = C_{3\alpha}$. -/
theorem tendsto_gRobinOp_sub_gRobinHop_abs_div_meshStep {x₀ α M₁ : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ |gRobinOp x₀ α q b zd M₁ - gRobinHop x₀ n α q b zd M₁| / meshStep x₀ n)
      atTop (nhds (c3RobinCorr x₀ α q b zd M₁)) := by
  dsimp [c3RobinCorr]; refine ((continuous_abs.tendsto (c3RobinStarCorr x₀ α q b zd M₁)).comp
    (tendsto_gRobinHop_sub_gRobinOp_div_meshStep hx₀ hα hM₁ q b zd)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  dsimp only [Function.comp_apply]; rw [abs_div, abs_of_pos hh, abs_sub_comm]

private theorem costJ1Robin_opt_val {x₀ y₀ α M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    costJ1Robin x₀ y₀ α q b zd M₁ (gRobinOp x₀ α q b zd M₁) =
      rCost0 x₀ y₀ α q b zd -
        (1 / 2) * x₀ ^ 5 * y₀ * a4RobinCoeff x₀ α M₁ * gRobinOp x₀ α q b zd M₁ ^ 2 := by
  rcases eq_or_lt_of_le hy₀ with rfl | hypos
  · rw [costJ1Robin_quad hx₀ le_rfl hα]; dsimp [rCost0]; ring
  have ha4 : 0 < a4RobinCoeff x₀ α M₁ := a4RobinCoeff_pos hx₀ hα hM₁
  rw [costJ1Robin_quad hx₀ hy₀ hα, quadratic_eval_vertex (by positivity)]
  dsimp [gRobinOp]; field_simp [hx₀.ne', hypos.ne', ha4.ne']

private theorem discreteCostJ1Robin_opt_val {x₀ y₀ α M₁ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : 0 < α) (hM₁ : 0 < M₁) (hn : 0 < n) (q b zd : ℝ) :
    discreteCostJ1Robin x₀ y₀ n α q b zd M₁ (gRobinHop x₀ n α q b zd M₁) =
      rCost0 x₀ y₀ α q b zd -
        (1 / 2) * x₀ ^ 5 * y₀ *
          (a4RobinCoeff x₀ α M₁ + a5RobinCoeff x₀ α (meshStep x₀ n)) *
          gRobinHop x₀ n α q b zd M₁ ^ 2 := by
  rcases eq_or_lt_of_le hy₀ with rfl | hypos
  · rw [discreteCostJ1Robin_quad hx₀ le_rfl hα hn]; dsimp [rCost0]; ring
  have ha45 := a4RobinCoeff_add_a5RobinCoeff_pos hx₀ hα hM₁ hn
  rw [discreteCostJ1Robin_quad hx₀ hy₀ hα hn]; dsimp only
  rw [quadratic_eval_vertex (by positivity)]
  dsimp [gRobinHop]; field_simp [hx₀.ne', hypos.ne', ha45.ne']

/-- Repaired first-order optimal-cost convergence rate
$\lim_{n \to \infty} |J_{1\alpha}(g_{\alpha,\mathrm{op}}) -
  J_{1\alpha}^h(g_{\alpha,\mathrm{op}}^h)| / h = C_{4\alpha}$. -/
theorem tendsto_costJ1Robin_opt_sub_discrete_div_meshStep {x₀ y₀ α M₁ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : 0 < α) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦
        |costJ1Robin x₀ y₀ α q b zd M₁ (gRobinOp x₀ α q b zd M₁) -
            discreteCostJ1Robin x₀ y₀ n α q b zd M₁ (gRobinHop x₀ n α q b zd M₁)| / meshStep x₀ n)
      atTop (nhds (c4RobinCorr x₀ y₀ α q b zd M₁)) := by
  have ha4 : 0 < a4RobinCoeff x₀ α M₁ := a4RobinCoeff_pos hx₀ hα hM₁
  let s := 1 / (α * x₀)
  let G := gRobinOp x₀ α q b zd M₁
  let k5 := 5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)
  have hB5 : Tendsto (fun n : ℕ ↦ robinB5 s (meshStep x₀ n / x₀)) atTop (nhds (-k5)) := by
    have hc : Continuous fun t ↦ robinB5 s t := by dsimp [robinB5]; fun_prop
    have h0 : robinB5 s 0 = -k5 := by dsimp [robinB5, k5, s]; ring
    rw [← h0]; exact (hc.tendsto 0).comp (tendsto_meshStep_div_x0 x₀)
  have hgh := tendsto_gRobinHop_gRobinOp hx₀ hα hM₁ q b zd
  have hsl := tendsto_gRobinHop_sub_gRobinOp_div_meshStep hx₀ hα hM₁ q b zd
  let S : ℕ → ℝ := fun n ↦ (1 / 2) * x₀ ^ 5 * y₀ *
    (a4RobinCoeff x₀ α M₁ * (gRobinHop x₀ n α q b zd M₁ + G) *
        ((gRobinHop x₀ n α q b zd M₁ - G) / meshStep x₀ n) +
      (robinB5 s (meshStep x₀ n / x₀) / x₀) * gRobinHop x₀ n α q b zd M₁ ^ 2)
  let L := (1 / 2) * x₀ ^ 5 * y₀ *
    (a4RobinCoeff x₀ α M₁ * (G + G) * c3RobinStarCorr x₀ α q b zd M₁ + (-k5 / x₀) * G ^ 2)
  have hS : Tendsto S atTop (nhds L) := by
    dsimp [S, L]
    exact tendsto_const_nhds.mul
      (((tendsto_const_nhds.mul (hgh.add tendsto_const_nhds)).mul hsl).add
        ((hB5.div_const x₀).mul (hgh.pow 2)))
  have hL : |L| = c4RobinCorr x₀ y₀ α q b zd M₁ := by
    dsimp [L, G, k5, c4RobinCorr, c3RobinStarCorr]
    set Gv := gRobinOp x₀ α q b zd M₁
    have hGv : Gv * (3 * x₀ * a4RobinCoeff x₀ α M₁) = (5 / 8) * q - (b - zd) / x₀ +
        (1 / (α * x₀)) * ((5 / 2) * q + 3 * q * (1 / (α * x₀)) - 3 * (b - zd) / x₀) := by
      dsimp [Gv, gRobinOp]; exact div_mul_cancel₀ _ (by positivity)
    have hnn : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀ := by positivity
    have hrew : (1 / 2) * x₀ ^ 5 * y₀ * (a4RobinCoeff x₀ α M₁ * (Gv + Gv) *
          ((1 / (3 * x₀ ^ 2)) *
              ((3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
                  (1 / (α * x₀)) * (-(9 / 4) * q - 3 * q * (1 / (α * x₀)) + 3 * (b - zd) / x₀)) *
                a4RobinCoeff x₀ α M₁ +
                (5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) *
                  (Gv * (3 * x₀ * a4RobinCoeff x₀ α M₁))) / a4RobinCoeff x₀ α M₁ ^ 2) +
          (-(5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) / x₀) * Gv ^ 2) =
        (1 / 2) * x₀ ^ 2 * y₀ *
          ((5 / 24 + 7 / (6 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) * Gv ^ 2 * x₀ ^ 2 +
            (2 / 3) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
              (1 / (α * x₀)) * (-(9 / 4) * q - 3 * q * (1 / (α * x₀)) + 3 * (b - zd) / x₀)) *
              Gv * x₀) := by
      field_simp [hx₀.ne', ha4.ne']; ring
    rw [← hGv, hrew, abs_mul, abs_of_nonneg hnn]
  rw [← hL]
  refine ((continuous_abs.tendsto L).comp hS).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have ha5 := a5RobinCoeff_eq_robinB5 hx₀ hα (meshStep x₀ n)
  have hid : costJ1Robin x₀ y₀ α q b zd M₁ G -
      discreteCostJ1Robin x₀ y₀ n α q b zd M₁ (gRobinHop x₀ n α q b zd M₁) =
      meshStep x₀ n * S n := by
    rw [costJ1Robin_opt_val hx₀ hy₀ hα hM₁, discreteCostJ1Robin_opt_val hx₀ hy₀ hα hM₁ hn, ha5]
    dsimp only [S, G, s]
    set Gh := gRobinHop x₀ n α q b zd M₁
    set b5 := robinB5 (1 / (α * x₀)) (meshStep x₀ n / x₀)
    field_simp [hx₀.ne', hh.ne']; ring
  dsimp only [Function.comp_apply]
  rw [hid, abs_mul (meshStep x₀ n), abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']

/-- Counterexample on strictly positive parameters ($x_0 = \alpha = M_1 = q = b = z_d = 1$)
showing that `c3RobinStated` fails the $h \to 0$ limit of
$|g_{\alpha,\mathrm{op}} - g_{\alpha,\mathrm{op}}^h| / h$. -/
theorem counterexample_c3RobinStated :
    ¬ Tendsto (fun n : ℕ ↦ |gRobinOp 1 1 1 1 1 1 - gRobinHop 1 n 1 1 1 1 1| / meshStep 1 n)
      atTop (nhds (c3RobinStated 1 1 1 1 1 1)) := by
  have hne : c3RobinStated 1 1 1 1 1 1 ≠ c3RobinCorr 1 1 1 1 1 1 := by
    dsimp [c3RobinStated, c3RobinStarStated, c3RobinCorr, c3RobinStarCorr,
      a1RobinCoeff, a2RobinCoeff, a4RobinCoeff]; norm_num
  exact fun h ↦ hne (tendsto_nhds_unique h
    (tendsto_gRobinOp_sub_gRobinHop_abs_div_meshStep (by norm_num) (by norm_num) (by norm_num)
      1 1 1))

/-- Counterexample on strictly positive parameters ($x_0 = y_0 = \alpha = M_1 = q = b = z_d = 1$)
showing that `c4RobinStated` fails the $h \to 0$ limit of
$|J_{1\alpha}(g_{\alpha,\mathrm{op}}) - J_{1\alpha}^h(g_{\alpha,\mathrm{op}}^h)| / h$. -/
theorem counterexample_c4RobinStated :
    ¬ Tendsto (fun n : ℕ ↦
        |costJ1Robin 1 1 1 1 1 1 1 (gRobinOp 1 1 1 1 1 1) -
            discreteCostJ1Robin 1 1 n 1 1 1 1 1 (gRobinHop 1 n 1 1 1 1 1)| / meshStep 1 n)
      atTop (nhds (c4RobinStated 1 1 1 1 1 1 1)) := by
  have hne : c4RobinStated 1 1 1 1 1 1 1 ≠ c4RobinCorr 1 1 1 1 1 1 1 := by
    dsimp [c4RobinStated, c4RobinCorr, c3RobinStarStated, gRobinOp,
      a1RobinCoeff, a2RobinCoeff, a4RobinCoeff]; norm_num
  exact fun h ↦ hne (tendsto_nhds_unique h
    (tendsto_costJ1Robin_opt_sub_discrete_div_meshStep (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 1 1 1))

/-- Convergence $\lim_{\alpha \to \infty} A_{1\alpha} = A_1$. -/
theorem tendsto_a1RobinCoeff_atTop (x₀ q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ a1RobinCoeff x₀ α q b zd) atTop (nhds (a1Coeff x₀ q b zd)) :=
  tendsto_inv_alpha_comp x₀
    (fun s ↦ 5 / 8 - (b - zd) / (q * x₀) + s * (5 / 2 + 3 * s - 3 * (b - zd) / (q * x₀)))
    (by fun_prop) (by rw [a1Coeff_def]; ring) (fun α ↦ by dsimp [a1RobinCoeff]; ring)

/-- Convergence $\lim_{\alpha \to \infty} A_{2\alpha} = A_2$. -/
theorem tendsto_a2RobinCoeff_atTop (x₀ q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ a2RobinCoeff x₀ α q b zd) atTop (nhds (a2Coeff x₀ q b zd)) :=
  tendsto_inv_alpha_comp x₀
    (fun s ↦ 3 * (b - zd) / (4 * q * x₀) - 1 / 2 + s * (-(9 / 4) - 3 * s + 3 * (b - zd) / (q * x₀)))
    (by fun_prop) (by rw [a2Coeff_def]; ring) (fun α ↦ by dsimp [a2RobinCoeff]; ring)

/-- Convergence $\lim_{\alpha \to \infty} A_{3\alpha} = A_3$. -/
theorem tendsto_a3RobinCoeff_atTop (x₀ q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ a3RobinCoeff x₀ α q b zd) atTop (nhds (a3Coeff x₀ q b zd)) :=
  tendsto_inv_alpha_comp x₀ (fun s ↦ (b - zd) / (4 * q * x₀) - 1 / 8 - (1 / 4) * s)
    (by fun_prop) (by rw [a3Coeff_def]; ring) (fun α ↦ by dsimp [a3RobinCoeff]; ring)

/-- Convergence $\lim_{\alpha \to \infty} A_{4\alpha} = A_4$. -/
theorem tendsto_a4RobinCoeff_atTop (x₀ M₁ : ℝ) :
    Tendsto (fun α : ℝ ↦ a4RobinCoeff x₀ α M₁) atTop (nhds (a4Coeff x₀ M₁)) :=
  tendsto_inv_alpha_comp x₀ (fun s ↦ 2 / 15 + M₁ / x₀ ^ 4 + s * (2 / 3 + s))
    (by fun_prop) (by rw [a4Coeff_def]; ring) (fun α ↦ by dsimp [a4RobinCoeff])

/-- Convergence $\lim_{\alpha \to \infty} A_{5\alpha}(h) = A_5(h)$. -/
theorem tendsto_a5RobinCoeff_atTop (x₀ h : ℝ) :
    Tendsto (fun α : ℝ ↦ a5RobinCoeff x₀ α h) atTop (nhds (a5Coeff x₀ h)) :=
  tendsto_inv_alpha_comp x₀ (fun s ↦ a5Coeff x₀ h +
      (h / x₀) * s * (-(7 / 6) + h / (3 * x₀) + h ^ 2 / (6 * x₀ ^ 2) + s * (-2 + h / x₀)))
    (by fun_prop) (by ring) (fun α ↦ by dsimp [a5RobinCoeff]; ring)

/-- Convergence $\lim_{\alpha \to \infty} C_{3\alpha}^* = C_3^*$ for $x_0 > 0$ and $M_1 > 0$. -/
theorem tendsto_c3RobinStarCorr_atTop {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c3RobinStarCorr x₀ α q b zd M₁) atTop (nhds (c3Star x₀ q b zd M₁)) := by
  have ha4 : 0 < a4Coeff x₀ M₁ := a4Coeff_pos hx₀ hM₁
  let F : ℝ × ℝ → ℝ := fun p ↦ (1 / (3 * x₀ ^ 2)) *
    ((3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
        p.1 * (-(9 / 4) * q - 3 * q * p.1 + 3 * (b - zd) / x₀)) * p.2 +
      (5 / 24 + (7 / 6) * p.1 + 2 * p.1 ^ 2) *
        ((5 / 8) * q - (b - zd) / x₀ + p.1 * ((5 / 2) * q + 3 * q * p.1 - 3 * (b - zd) / x₀)))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hp := (tendsto_inv_alpha_mul x₀).prodMk_nhds (tendsto_a4RobinCoeff_atTop x₀ M₁)
  have hquot := ((hc.tendsto (0, a4Coeff x₀ M₁)).comp hp).div
    ((tendsto_a4RobinCoeff_atTop x₀ M₁).pow 2) (pow_ne_zero 2 ha4.ne')
  have hlim_eq : F (0, a4Coeff x₀ M₁) / a4Coeff x₀ M₁ ^ 2 = c3Star x₀ q b zd M₁ := by
    dsimp [F]; rw [c3Star_def]; ring
  rw [← hlim_eq]
  exact hquot.congr fun α ↦ by dsimp [Pi.div_apply, F, c3RobinStarCorr]; congr 2; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{3\alpha} = C_3$. -/
theorem tendsto_c3RobinCorr_atTop {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c3RobinCorr x₀ α q b zd M₁) atTop (nhds (c3 x₀ q b zd M₁)) := by
  dsimp [c3RobinCorr]; rw [c3_def]
  exact (continuous_abs.tendsto _).comp (tendsto_c3RobinStarCorr_atTop hx₀ hM₁ q b zd)

/-- Convergence $\lim_{\alpha \to \infty} g_{\alpha,\mathrm{op}} = g_{\mathrm{op}}$. -/
theorem tendsto_gRobinOp_atTop {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ gRobinOp x₀ α q b zd M₁) atTop (nhds (gop x₀ q b zd M₁)) := by
  have ha4 : 0 < a4Coeff x₀ M₁ := a4Coeff_pos hx₀ hM₁
  let F : ℝ → ℝ := fun s ↦
    (5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)
  have hnum := ((by dsimp [F]; fun_prop : Continuous F).tendsto 0).comp (tendsto_inv_alpha_mul x₀)
  have hden := (tendsto_const_nhds (x := 3 * x₀)).mul (tendsto_a4RobinCoeff_atTop x₀ M₁)
  have hquot := hnum.div hden (by positivity)
  have h0 : F 0 / (3 * x₀ * a4Coeff x₀ M₁) = gop x₀ q b zd M₁ := by dsimp [F]; rw [gop_def]; ring
  rw [← h0]; exact hquot.congr fun α ↦ by dsimp [Pi.div_apply, F, gRobinOp]

/-- Convergence $\lim_{\alpha \to \infty} C_{4\alpha} = C_4$. -/
theorem tendsto_c4RobinCorr_atTop {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (y₀ q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c4RobinCorr x₀ y₀ α q b zd M₁) atTop (nhds (c4 x₀ y₀ q b zd M₁)) := by
  have ha4 : 0 < a4Coeff x₀ M₁ := a4Coeff_pos hx₀ hM₁
  let F : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * x₀ ^ 2 * y₀ *
    |(5 / 24 + (7 / 6) * p.1 + 2 * p.1 ^ 2) * p.2 ^ 2 * x₀ ^ 2 +
      (2 / 3) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
        p.1 * (-(9 / 4) * q - 3 * q * p.1 + 3 * (b - zd) / x₀)) * p.2 * x₀|
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hp := (tendsto_inv_alpha_mul x₀).prodMk_nhds (tendsto_gRobinOp_atTop hx₀ hM₁ q b zd)
  have hF0 : F (0, gop x₀ q b zd M₁) = c4 x₀ y₀ q b zd M₁ := by
    dsimp [F]; rw [gop_def, c4_def]; dsimp only; congr 1; congr 1
    field_simp [hx₀.ne', ha4.ne']; ring
  rw [← hF0]
  exact ((hc.tendsto (0, gop x₀ q b zd M₁)).comp hp).congr fun α ↦ by
    dsimp [F, c4RobinCorr]; congr 2; ring

/-- Repaired first-order $L^2(\Omega)$ state-error rate
$\lim_{n \to \infty} \|u_{\alpha, g_{\alpha,\mathrm{op}}} -
  u_\alpha^h(g_{\alpha,\mathrm{op}}^h)\|_H / h = C_{5\alpha}$. -/
theorem tendsto_hNorm_robinState_opt_div_meshStep {x₀ y₀ α M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        hNorm x₀ y₀ (fun p ↦
            exactRobinState x₀ α (gRobinOp x₀ α q b zd M₁) q b p -
              discreteRobinState x₀ n α (gRobinHop x₀ n α q b zd M₁) q b p) /
          meshStep x₀ n)
      atTop (nhds (c5RobinCorr x₀ y₀ α q b zd M₁)) := by
  let G := gRobinOp x₀ α q b zd M₁; let c := c3RobinStarCorr x₀ α q b zd M₁
  dsimp [c5RobinCorr]; refine tendsto_hNorm_div_meshStep_of_sq hx₀ _ ?_
  let Q : ℝ × ℝ → ℝ := fun p ↦
    let h := p.1 * x₀
    let K := (p.2 * x₀ - (G + p.2 * h)) / α
    x₀ * y₀ *
      (G ^ 2 * x₀ ^ 2 * (1 / 12 + (1 / 24) * p.1 + (1 / 120) * p.1 ^ 2) +
        G * p.2 * x₀ ^ 3 * (-(5 / 24) + (1 / 9) * p.1 + (1 / 12) * p.1 ^ 2 + (1 / 72) * p.1 ^ 3) +
        p.2 ^ 2 * x₀ ^ 4 *
          (2 / 15 - (5 / 24) * p.1 + (1 / 36) * p.1 ^ 2 + (1 / 24) * p.1 ^ 3 +
            (1 / 180) * p.1 ^ 4) +
        K ^ 2 + K * ((2 / 3) * p.2 * x₀ ^ 2 - (G + p.2 * h) * x₀ * (1 / 2 + (1 / 6) * p.1)))
  have hQcont : Continuous Q := by dsimp [Q]; fun_prop
  have hpair := (tendsto_meshStep_div_x0 x₀).prodMk_nhds
    (tendsto_gRobinHop_sub_gRobinOp_div_meshStep hx₀ hα hM₁ q b zd)
  have hQ0 : Q (0, c) = (1 / 120) * x₀ ^ 3 * y₀ *
      ((10 * G ^ 2 - 25 * x₀ * G * c + 16 * x₀ ^ 2 * c ^ 2) +
        (1 / (α * x₀)) * (60 * G ^ 2 - 140 * x₀ * G * c + 80 * x₀ ^ 2 * c ^ 2) +
        (1 / (α * x₀)) ^ 2 * (120 * G ^ 2 - 240 * x₀ * G * c + 120 * x₀ ^ 2 * c ^ 2)) := by
    dsimp [Q]; field_simp [hx₀.ne', hα.ne']; ring
  rw [← hQ0]; refine ((hQcont.tendsto (0, c)).comp hpair).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  set Gh := gRobinHop x₀ n α q b zd M₁; set u := (Gh - G) / meshStep x₀ n
  rw [hNorm_fun_sub_comm x₀ y₀ (exactRobinState x₀ α G q b) (discreteRobinState x₀ n α Gh q b)]
  have hsh := hNorm_sq_state_shift_div_sq hx₀ hy₀ hn
    (fun p ↦ discreteRobinState x₀ n α Gh q b p - exactRobinState x₀ α G q b p)
    G Gh q b ((u * x₀ - Gh) / α) (fun p ↦ by
      rw [discreteRobinState_def, discreteState_def, exactRobinState_def, exactState_def]
      dsimp [u]; field_simp [hα.ne', hh.ne']; ring)
  rw [hsh]; dsimp only [Function.comp_apply, Q]
  have htx : meshStep x₀ n / x₀ * x₀ = meshStep x₀ n := div_mul_cancel₀ _ hx₀.ne'
  have hGh : G + u * meshStep x₀ n = Gh := by dsimp [u]; rw [div_mul_cancel₀ _ hh.ne']; ring
  rw [htx, hGh]

/-- Repaired first-order $L^2(\Omega)$ spatial-derivative error rate
$\lim_{n \to \infty}
  \|\partial_x u_{\alpha, g_{\alpha,\mathrm{op}}} -
    \partial_x u_\alpha^h(g_{\alpha,\mathrm{op}}^h)\|_H / h = C_{6\alpha}$. -/
theorem tendsto_hNorm_partialX_robinState_opt_div_meshStep {x₀ y₀ α M₁ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : 0 < α) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦
        hNorm x₀ y₀ (fun p ↦
            partialX (exactRobinState x₀ α (gRobinOp x₀ α q b zd M₁) q b) p -
              partialX (discreteRobinState x₀ n α (gRobinHop x₀ n α q b zd M₁) q b) p) /
          meshStep x₀ n)
      atTop (nhds (c6RobinCorr x₀ y₀ α q b zd M₁)) := by
  let G := gRobinOp x₀ α q b zd M₁; let c := c3RobinStarCorr x₀ α q b zd M₁
  dsimp [c6RobinCorr]; refine tendsto_hNorm_div_meshStep_of_sq hx₀ _ ?_
  have hgh := tendsto_gRobinHop_gRobinOp hx₀ hα hM₁ q b zd
  have hsl := tendsto_gRobinHop_sub_gRobinOp_div_meshStep hx₀ hα hM₁ q b zd
  let S : ℕ → ℝ := fun n ↦ (x₀ * y₀ / 6) *
    (2 * x₀ ^ 2 * ((gRobinHop x₀ n α q b zd M₁ - G) / meshStep x₀ n) ^ 2 -
      3 * x₀ * gRobinHop x₀ n α q b zd M₁ * ((gRobinHop x₀ n α q b zd M₁ - G) / meshStep x₀ n) +
      gRobinHop x₀ n α q b zd M₁ * (G + gRobinHop x₀ n α q b zd M₁))
  have hS : Tendsto S atTop
      (nhds ((x₀ * y₀ / 6) * (2 * G ^ 2 - 3 * x₀ * G * c + 2 * x₀ ^ 2 * c ^ 2))) := by
    have h1 : Tendsto S atTop
        (nhds ((x₀ * y₀ / 6) * (2 * x₀ ^ 2 * c ^ 2 - 3 * x₀ * G * c + G * (G + G)))) := by
      dsimp [S]
      exact tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul (hsl.pow 2)).sub
          ((tendsto_const_nhds.mul hgh).mul hsl)).add (hgh.mul (tendsto_const_nhds.add hgh)))
    convert h1 using 2; ring
  refine hS.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  set Gh := gRobinHop x₀ n α q b zd M₁
  have hcell := hNorm_sq_of_deriv_cell hx₀ hy₀ hn
    (fun p ↦
      partialX (exactRobinState x₀ α G q b) p - partialX (discreteRobinState x₀ n α Gh q b) p)
    G Gh (fun k hk x hx y _ ↦ by
      rw [partialX_exactRobinState_apply,
        partialX_discreteRobinState_of_mem_Ioo hx₀ hk α Gh q b hx y]; ring)
  rw [hcell]; dsimp [S]; field_simp [hh.ne']; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{5\alpha} = C_5$. -/
theorem tendsto_c5RobinCorr_atTop {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (y₀ q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c5RobinCorr x₀ y₀ α q b zd M₁) atTop (nhds (c5 x₀ y₀ q b zd M₁)) := by
  rw [c5_def]; dsimp [c5RobinCorr]
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ (1 / 120) * x₀ ^ 3 * y₀ *
    ((10 * p.2.1 ^ 2 - 25 * x₀ * p.2.1 * p.2.2 + 16 * x₀ ^ 2 * p.2.2 ^ 2) +
      p.1 * (60 * p.2.1 ^ 2 - 140 * x₀ * p.2.1 * p.2.2 + 80 * x₀ ^ 2 * p.2.2 ^ 2) +
      p.1 ^ 2 * (120 * p.2.1 ^ 2 - 240 * x₀ * p.2.1 * p.2.2 + 120 * x₀ ^ 2 * p.2.2 ^ 2))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hp := (tendsto_inv_alpha_mul x₀).prodMk_nhds
    ((tendsto_gRobinOp_atTop hx₀ hM₁ q b zd).prodMk_nhds
      (tendsto_c3RobinStarCorr_atTop hx₀ hM₁ q b zd))
  have hF0 : F (0, gop x₀ q b zd M₁, c3Star x₀ q b zd M₁) = (1 / 120) * x₀ ^ 3 * y₀ *
      (10 * gop x₀ q b zd M₁ ^ 2 - 25 * x₀ * gop x₀ q b zd M₁ * c3Star x₀ q b zd M₁ +
        16 * x₀ ^ 2 * c3Star x₀ q b zd M₁ ^ 2) := by dsimp [F]; ring
  rw [← hF0]; exact ((hc.tendsto (0, gop x₀ q b zd M₁, c3Star x₀ q b zd M₁)).comp hp).sqrt

/-- Convergence $\lim_{\alpha \to \infty} C_{6\alpha} = C_6$. -/
theorem tendsto_c6RobinCorr_atTop {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (y₀ q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c6RobinCorr x₀ y₀ α q b zd M₁) atTop (nhds (c6 x₀ y₀ q b zd M₁)) := by
  rw [c6_def]; dsimp [c6RobinCorr]
  let F : ℝ × ℝ → ℝ := fun p ↦
    (x₀ * y₀ / 6) * (2 * p.1 ^ 2 - 3 * x₀ * p.1 * p.2 + 2 * x₀ ^ 2 * p.2 ^ 2)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hp := (tendsto_gRobinOp_atTop hx₀ hM₁ q b zd).prodMk_nhds
    (tendsto_c3RobinStarCorr_atTop hx₀ hM₁ q b zd)
  exact ((hc.tendsto (gop x₀ q b zd M₁, c3Star x₀ q b zd M₁)).comp hp).sqrt

/-- Counterexample on strictly positive parameters ($x_0 = y_0 = \alpha = M_1 = q = b = z_d = 1$)
showing that `c5RobinStated` fails the $h \to 0$ state-error limit. -/
theorem counterexample_c5RobinStated :
    ¬ Tendsto (fun n : ℕ ↦
        hNorm 1 1 (fun p ↦ exactRobinState 1 1 (gRobinOp 1 1 1 1 1 1) 1 1 p -
          discreteRobinState 1 n 1 (gRobinHop 1 n 1 1 1 1 1) 1 1 p) / meshStep 1 n)
      atTop (nhds (c5RobinStated 1 1 1 1 1 1 1)) := by
  have hne : c5RobinStated 1 1 1 1 1 1 1 ≠ c5RobinCorr 1 1 1 1 1 1 1 := by
    intro heq; have hsq := congrArg (· ^ 2) heq
    dsimp [c5RobinStated, c5RobinCorr, gRobinOp, c3RobinStarStated, c3RobinStarCorr,
      a1RobinCoeff, a2RobinCoeff, a4RobinCoeff] at hsq
    rw [gop_def, a4Coeff_def, mul_pow, sq_abs, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact fun h ↦ hne (tendsto_nhds_unique h
    (tendsto_hNorm_robinState_opt_div_meshStep (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 1 1 1))

/-- Counterexample on strictly positive parameters ($x_0 = y_0 = \alpha = M_1 = q = b = z_d = 1$)
showing that `c6RobinStated` fails the $h \to 0$ spatial-derivative error limit. -/
theorem counterexample_c6RobinStated :
    ¬ Tendsto (fun n : ℕ ↦
        hNorm 1 1 (fun p ↦ partialX (exactRobinState 1 1 (gRobinOp 1 1 1 1 1 1) 1 1) p -
          partialX (discreteRobinState 1 n 1 (gRobinHop 1 n 1 1 1 1 1) 1 1) p) / meshStep 1 n)
      atTop (nhds (c6RobinStated 1 1 1 1 1 1 1)) := by
  have hne : c6RobinStated 1 1 1 1 1 1 1 ≠ c6RobinCorr 1 1 1 1 1 1 1 := by
    intro heq; have hsq := congrArg (· ^ 2) heq
    dsimp [c6RobinStated, c6RobinCorr, gRobinOp, c3RobinStarStated, c3RobinStarCorr,
      a1RobinCoeff, a2RobinCoeff, a4RobinCoeff] at hsq
    rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact fun h ↦ hne (tendsto_nhds_unique h
    (tendsto_hNorm_partialX_robinState_opt_div_meshStep (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 1 1 1))

/-! ### Commutative diagram edges and joint double convergence $(n, \alpha) \to (\infty, \infty)$ -/

private theorem tendsto_rCost0_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) (y₀ q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ rCost0 x₀ y₀ α q b zd) atTop
      (nhds ((1 / 2) * x₀ * y₀ *
        ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2))) := by
  set c0 := (1 / 2) * x₀ * y₀ * ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2)
  let F : ℝ → ℝ := fun s ↦ c0 + (x₀ ^ 3 * y₀ / 2) * s * (q ^ 2 * (1 + s) - 2 * q * (b - zd) / x₀)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 = c0 := by dsimp [F]; ring
  rw [← h0]
  refine ((hc.tendsto 0).comp (tendsto_inv_alpha_mul x₀)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  dsimp [F, c0, rCost0]; field_simp [hx₀.ne', hα.ne']

private theorem costJ1_gop_val {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hM₁ : 0 < M₁)
    (q b zd : ℝ) :
    costJ1 x₀ y₀ q b zd M₁ (gop x₀ q b zd M₁) =
      (1 / 2) * x₀ * y₀ * ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2) -
        (1 / 2) * x₀ ^ 5 * y₀ * a4Coeff x₀ M₁ * gop x₀ q b zd M₁ ^ 2 := by
  have ha4 : 0 < a4Coeff x₀ M₁ := a4Coeff_pos hx₀ hM₁
  rw [costJ1_eq_explicit hx₀ hy₀, gop_def]; field_simp [hx₀.ne', ha4.ne']; ring

/-- Continuous $\alpha \to \infty$ optimal-cost convergence
$\lim_{\alpha \to \infty} J_{1\alpha}(g_{\alpha,\mathrm{op}}) = J_1(g_{\mathrm{op}})$. -/
theorem tendsto_costJ1Robin_opt_atTop {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ costJ1Robin x₀ y₀ α q b zd M₁ (gRobinOp x₀ α q b zd M₁))
      atTop (nhds (costJ1 x₀ y₀ q b zd M₁ (gop x₀ q b zd M₁))) := by
  rw [costJ1_gop_val hx₀ hy₀ hM₁]
  have hlim := (tendsto_rCost0_atTop hx₀ y₀ q b zd).sub
    (((tendsto_const_nhds (x := (1 / 2) * x₀ ^ 5 * y₀)).mul
      (tendsto_a4RobinCoeff_atTop x₀ M₁)).mul ((tendsto_gRobinOp_atTop hx₀ hM₁ q b zd).pow 2))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  exact (costJ1Robin_opt_val hx₀ hy₀ hα hM₁ q b zd).symm

/-- Continuous $\alpha \to \infty$ $L^2(\Omega)$ state convergence
$\lim_{\alpha \to \infty} \|u_{\alpha, g_{\alpha,\mathrm{op}}} - u_{g_{\mathrm{op}}}\|_H = 0$. -/
theorem tendsto_hNorm_exactRobinState_opt_atTop {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ hNorm x₀ y₀ (fun z ↦
        exactRobinState x₀ α (gRobinOp x₀ α q b zd M₁) q b z -
          exactState x₀ (gop x₀ q b zd M₁) q b z))
      atTop (nhds 0) := by
  let G := gop x₀ q b zd M₁
  let F : ℝ × ℝ → ℝ := fun p ↦
    let a := -(1 / 2) * (p.2 - G) * x₀ ^ 2; let m := (p.2 - G) * x₀ ^ 2
    let c := (p.2 * x₀ - q) * x₀ * p.1
    x₀ * y₀ * ((1 / 5) * a ^ 2 + (1 / 3) * m ^ 2 + c ^ 2 + (1 / 2) * a * m +
      (2 / 3) * a * c + m * c)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hp := (tendsto_inv_alpha_mul x₀).prodMk_nhds (tendsto_gRobinOp_atTop hx₀ hM₁ q b zd)
  have hF0 : F (0, G) = 0 := by dsimp [F]; ring
  have hsq : Tendsto (fun α : ℝ ↦ hNorm x₀ y₀ (fun z ↦
        exactRobinState x₀ α (gRobinOp x₀ α q b zd M₁) q b z - exactState x₀ G q b z) ^ 2)
      atTop (nhds 0) := by
    rw [← hF0]
    refine ((hc.tendsto (0, G)).comp hp).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with α hα
    have hu := hNorm_sq_of_quad_cell (n := 1) hx₀ hy₀ Nat.one_pos
      (fun z ↦ exactRobinState x₀ α (gRobinOp x₀ α q b zd M₁) q b z - exactState x₀ G q b z)
      (-(1 / 2) * (gRobinOp x₀ α q b zd M₁ - G)) 0 ((gRobinOp x₀ α q b zd M₁ - G) * x₀)
      ((gRobinOp x₀ α q b zd M₁ * x₀ - q) / α) (fun _ _ _ _ _ _ ↦ by
        rw [exactRobinState_apply, exactState_apply]; ring)
    rw [hu]; dsimp [F]; field_simp [hx₀.ne', hα.ne']; ring
  simpa using (hsq.sqrt.congr fun α ↦ Real.sqrt_sq (hNorm_nonneg x₀ y₀ _))

/-- Discrete $\alpha \to \infty$ optimal-control convergence
$\lim_{\alpha \to \infty} g_{\alpha,\mathrm{op}}^h = g_{\mathrm{op}}^h$ at fixed $n \ge 1$. -/
theorem tendsto_gRobinHop_atTop {x₀ M₁ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (hn : 0 < n)
    (q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ gRobinHop x₀ n α q b zd M₁) atTop (nhds (ghop x₀ n q b zd M₁)) := by
  let h := meshStep x₀ n
  have ha45 : 0 < a4Coeff x₀ M₁ + a5Coeff x₀ h := a4Coeff_add_a5Coeff_pos hx₀ hM₁ hn
  let numF : ℝ → ℝ := fun s ↦
    ((5 / 8) * q - (b - zd) / x₀ + s * ((5 / 2) * q + 3 * q * s - 3 * (b - zd) / x₀)) +
      (h / x₀) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
        s * (-(9 / 4) * q - 3 * q * s + 3 * (b - zd) / x₀)) +
      (h ^ 2 / x₀ ^ 2) * ((b - zd) / (4 * x₀) - (1 / 8) * q - (1 / 4) * q * s)
  have hnum := ((by dsimp [numF]; fun_prop : Continuous numF).tendsto 0).comp
    (tendsto_inv_alpha_mul x₀)
  have hden := (tendsto_const_nhds (x := 3 * x₀)).mul
    ((tendsto_a4RobinCoeff_atTop x₀ M₁).add (tendsto_a5RobinCoeff_atTop x₀ h))
  have hquot := hnum.div hden (by positivity)
  have hval : numF 0 / (3 * x₀ * (a4Coeff x₀ M₁ + a5Coeff x₀ h)) = ghop x₀ n q b zd M₁ := by
    dsimp [numF, h]; rw [ghop_def]; ring
  rw [← hval]; exact hquot.congr fun α ↦ by dsimp [Pi.div_apply, numF, h, gRobinHop]

/-- Discrete $\alpha \to \infty$ optimal-cost convergence
$\lim_{\alpha \to \infty} J_{1\alpha}^h(g_{\alpha,\mathrm{op}}^h) = J_1^h(g_{\mathrm{op}}^h)$
at fixed $n \ge 1$. -/
theorem tendsto_discreteCostJ1Robin_opt_atTop {x₀ y₀ M₁ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hM₁ : 0 < M₁) (hn : 0 < n) (q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ discreteCostJ1Robin x₀ y₀ n α q b zd M₁ (gRobinHop x₀ n α q b zd M₁))
      atTop (nhds (discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁))) := by
  have hdh : discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁) =
      (1 / 2) * x₀ * y₀ * ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2) -
        (1 / 2) * x₀ ^ 5 * y₀ * (a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n)) *
          ghop x₀ n q b zd M₁ ^ 2 := by
    rcases eq_or_lt_of_le hy₀ with rfl | hypos
    · rw [discreteCostJ1_eq_explicit hx₀ le_rfl hn, costJ1_eq_explicit hx₀ le_rfl]; ring
    have ha45 := a4Coeff_add_a5Coeff_pos hx₀ hM₁ hn
    let h := meshStep x₀ n
    let num := ((5 / 8) * q - (b - zd) / x₀) +
      (h / x₀) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q) +
      (h ^ 2 / x₀ ^ 2) * ((b - zd) / (4 * x₀) - (1 / 8) * q)
    have hqform : discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁) =
        ((1 / 2) * x₀ ^ 5 * y₀ * (a4Coeff x₀ M₁ + a5Coeff x₀ h)) * ghop x₀ n q b zd M₁ ^ 2 +
          (-(1 / 3) * x₀ ^ 4 * y₀ * num) * ghop x₀ n q b zd M₁ +
          (1 / 2) * x₀ * y₀ * ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2) := by
      rw [discreteCostJ1_eq_explicit hx₀ hy₀ hn, costJ1_eq_explicit hx₀ hy₀, a5Coeff_def]
      dsimp [num, h]; field_simp [hx₀.ne']; ring
    rw [hqform, quadratic_eval_vertex (by positivity)]
    dsimp [num, h]; rw [ghop_def]; field_simp [hx₀.ne', hypos.ne', ha45.ne']
  rw [hdh]
  have hlim := (tendsto_rCost0_atTop hx₀ y₀ q b zd).sub
    (((tendsto_const_nhds (x := (1 / 2) * x₀ ^ 5 * y₀)).mul
      ((tendsto_a4RobinCoeff_atTop x₀ M₁).add
        (tendsto_a5RobinCoeff_atTop x₀ (meshStep x₀ n)))).mul
      ((tendsto_gRobinHop_atTop hx₀ hM₁ hn q b zd).pow 2))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  exact (discreteCostJ1Robin_opt_val hx₀ hy₀ hα hM₁ hn q b zd).symm

/-- Discrete $\alpha \to \infty$ $L^2(\Omega)$ state convergence
$\lim_{\alpha \to \infty} \|u_\alpha^h(g_{\alpha,\mathrm{op}}^h) - u^h(g_{\mathrm{op}}^h)\|_H = 0$
at fixed $n \ge 1$. -/
theorem tendsto_hNorm_discreteRobinState_opt_atTop {x₀ y₀ M₁ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hM₁ : 0 < M₁) (hn : 0 < n) (q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ hNorm x₀ y₀ (fun z ↦
        discreteRobinState x₀ n α (gRobinHop x₀ n α q b zd M₁) q b z -
          discreteState x₀ n (ghop x₀ n q b zd M₁) q b z))
      atTop (nhds 0) := by
  let h := meshStep x₀ n; let t := h / x₀; let G := ghop x₀ n q b zd M₁
  let F : ℝ × ℝ → ℝ := fun p ↦
    let gh := (p.2 - G) * x₀ ^ 2; let m := (p.2 - G) * x₀ ^ 2
    let c := (p.2 * x₀ - q - p.2 * h) * x₀ * p.1
    x₀ * y₀ *
      (gh ^ 2 * (1 / 20 + (1 / 8) * t + (1 / 9) * t ^ 2 + (1 / 24) * t ^ 3 + (1 / 180) * t ^ 4) +
        (1 / 3) * m ^ 2 + c ^ 2 + gh * m * (-(1 / 4) - (1 / 3) * t - (1 / 12) * t ^ 2) +
        gh * c * (-(1 / 3) - (1 / 2) * t - (1 / 6) * t ^ 2) + m * c)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hp := (tendsto_inv_alpha_mul x₀).prodMk_nhds (tendsto_gRobinHop_atTop hx₀ hM₁ hn q b zd)
  have hF0 : F (0, G) = 0 := by dsimp [F]; ring
  have hsq : Tendsto (fun α : ℝ ↦ hNorm x₀ y₀ (fun z ↦
        discreteRobinState x₀ n α (gRobinHop x₀ n α q b zd M₁) q b z -
          discreteState x₀ n G q b z) ^ 2) atTop (nhds 0) := by
    rw [← hF0]
    refine ((hc.tendsto (0, G)).comp hp).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with α hα
    have hu := hNorm_sq_of_quad_cell hx₀ hy₀ hn
      (fun z ↦
        discreteRobinState x₀ n α (gRobinHop x₀ n α q b zd M₁) q b z - discreteState x₀ n G q b z)
      0 (gRobinHop x₀ n α q b zd M₁ - G) ((gRobinHop x₀ n α q b zd M₁ - G) * x₀)
      ((gRobinHop x₀ n α q b zd M₁ * x₀ - q - gRobinHop x₀ n α q b zd M₁ * h) / α)
      (fun k hk x hx y _ ↦ by
        rw [discreteRobinState_eq_on_Icc hx₀ hk α _ q b ⟨hx.1.le, hx.2.le⟩ y,
          discreteState_eq_on_Icc hx₀ hk G q b ⟨hx.1.le, hx.2.le⟩ y]
        dsimp [h]; push_cast; ring)
    rw [hu]; dsimp [F, h, t]; field_simp [hx₀.ne', hα.ne']; ring
  simpa using (hsq.sqrt.congr fun α ↦ Real.sqrt_sq (hNorm_nonneg x₀ y₀ _))

private theorem tendsto_of_abs_sub_div_meshStep {x₀ L C : ℝ} (hx₀ : 0 < x₀) {f : ℕ → ℝ}
    (h : Tendsto (fun n ↦ |L - f n| / meshStep x₀ n) atTop (nhds C)) :
    Tendsto f atTop (nhds L) := by
  have habs := h.mul (tendsto_meshStep_atTop_zero x₀)
  rw [mul_zero] at habs; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine habs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  change |L - f n| / meshStep x₀ n * meshStep x₀ n = ‖f n - L‖
  rw [div_mul_cancel₀ _ hh.ne', Real.norm_eq_abs, abs_sub_comm]

private theorem tendsto_hNorm_zero_of_div_meshStep {x₀ y₀ C : ℝ} (hx₀ : 0 < x₀)
    {u : ℝ × ℝ → ℝ} {un : ℕ → ℝ × ℝ → ℝ}
    (h : Tendsto (fun n ↦ hNorm x₀ y₀ (fun z ↦ u z - un n z) / meshStep x₀ n) atTop (nhds C)) :
    Tendsto (fun n ↦ hNorm x₀ y₀ (fun z ↦ un n z - u z)) atTop (nhds 0) := by
  have hprod := h.mul (tendsto_meshStep_atTop_zero x₀)
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  change hNorm x₀ y₀ _ / meshStep x₀ n * meshStep x₀ n = _
  rw [div_mul_cancel₀ _ hh.ne', hNorm_fun_sub_comm]

/-- Dirichlet $n \to \infty$ optimal-cost convergence
$\lim_{n \to \infty} J_1^h(g_{\mathrm{op}}^h) = J_1(g_{\mathrm{op}})$. -/
theorem tendsto_discreteCostJ1_opt_costJ1_opt {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁))
      atTop (nhds (costJ1 x₀ y₀ q b zd M₁ (gop x₀ q b zd M₁))) :=
  tendsto_of_abs_sub_div_meshStep hx₀
    (tendsto_costJ1_gop_sub_discreteCostJ1_ghop_div_meshStep hx₀ hy₀ hM₁ q b zd)

/-- Dirichlet $n \to \infty$ $L^2(\Omega)$ state convergence
$\lim_{n \to \infty} \|u^h(g_{\mathrm{op}}^h) - u_{g_{\mathrm{op}}}\|_H = 0$. -/
theorem tendsto_hNorm_discreteState_opt_zero {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀ (fun z ↦
        discreteState x₀ n (ghop x₀ n q b zd M₁) q b z - exactState x₀ (gop x₀ q b zd M₁) q b z))
      atTop (nhds 0) :=
  tendsto_hNorm_zero_of_div_meshStep hx₀
    (tendsto_hNorm_state_gop_ghop_div_meshStep hx₀ hy₀ hM₁ q b zd)

/-- Convective $n \to \infty$ optimal-cost convergence
$\lim_{n \to \infty}
  J_{1\alpha}^h(g_{\alpha,\mathrm{op}}^h) = J_{1\alpha}(g_{\alpha,\mathrm{op}})$. -/
theorem tendsto_discreteCostJ1Robin_opt_costJ1Robin_opt {x₀ y₀ α M₁ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : 0 < α) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ discreteCostJ1Robin x₀ y₀ n α q b zd M₁ (gRobinHop x₀ n α q b zd M₁))
      atTop (nhds (costJ1Robin x₀ y₀ α q b zd M₁ (gRobinOp x₀ α q b zd M₁))) :=
  tendsto_of_abs_sub_div_meshStep hx₀
    (tendsto_costJ1Robin_opt_sub_discrete_div_meshStep hx₀ hy₀ hα hM₁ q b zd)

/-- Convective $n \to \infty$ $L^2(\Omega)$ state convergence
$\lim_{n \to \infty}
  \|u_\alpha^h(g_{\alpha,\mathrm{op}}^h) - u_{\alpha, g_{\alpha,\mathrm{op}}}\|_H = 0$. -/
theorem tendsto_hNorm_discreteRobinState_opt_zero {x₀ y₀ α M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀ (fun z ↦
        discreteRobinState x₀ n α (gRobinHop x₀ n α q b zd M₁) q b z -
          exactRobinState x₀ α (gRobinOp x₀ α q b zd M₁) q b z))
      atTop (nhds 0) :=
  tendsto_hNorm_zero_of_div_meshStep hx₀
    (tendsto_hNorm_robinState_opt_div_meshStep hx₀ hy₀ hα hM₁ q b zd)

private theorem tendsto_prod_ts (x₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ ↦ (meshStep x₀ p.1 / x₀, 1 / (p.2 * x₀)))
      (atTop ×ˢ atTop) (nhds (0, 0)) :=
  ((tendsto_meshStep_div_x0 x₀).comp tendsto_fst).prodMk_nhds
    ((tendsto_inv_alpha_mul x₀).comp tendsto_snd)

/-- Joint double convergence $\lim_{(n, \alpha) \to (\infty, \infty)} g_{\alpha,\mathrm{op}}^h =
g_{\mathrm{op}}$ of the discrete convective optimal control to the continuous Dirichlet optimal
control. -/
theorem tendsto_gRobinHop_prod_gop {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun p : ℕ × ℝ ↦ gRobinHop x₀ p.1 p.2 q b zd M₁)
      (atTop ×ˢ atTop) (nhds (gop x₀ q b zd M₁)) := by
  have ha4 : 0 < a4Coeff x₀ M₁ := a4Coeff_pos hx₀ hM₁
  let numF : ℝ × ℝ → ℝ := fun ts ↦
    ((5 / 8) * q - (b - zd) / x₀ + ts.2 * ((5 / 2) * q + 3 * q * ts.2 - 3 * (b - zd) / x₀)) +
      ts.1 * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q +
        ts.2 * (-(9 / 4) * q - 3 * q * ts.2 + 3 * (b - zd) / x₀)) +
      ts.1 ^ 2 * ((b - zd) / (4 * x₀) - (1 / 8) * q - (1 / 4) * q * ts.2)
  let denF : ℝ × ℝ → ℝ := fun ts ↦ 3 * x₀ *
    (a4Coeff x₀ M₁ + ts.2 * (2 / 3 + ts.2) +
      (ts.1 / 12) * (ts.1 ^ 3 / 15 + ts.1 ^ 2 / 2 + ts.1 / 3 - 5 / 2) +
      ts.1 * ts.2 * (-(7 / 6) + ts.1 / 3 + ts.1 ^ 2 / 6 + ts.2 * (-2 + ts.1)))
  have hnum := ((by dsimp [numF]; fun_prop : Continuous numF).tendsto (0, 0)).comp
    (tendsto_prod_ts x₀)
  have hden := ((by dsimp [denF]; fun_prop : Continuous denF).tendsto (0, 0)).comp
    (tendsto_prod_ts x₀)
  have hden0 : denF (0, 0) ≠ 0 := by
    have h0 : denF (0, 0) = 3 * x₀ * a4Coeff x₀ M₁ := by dsimp [denF]; ring
    rw [h0]; positivity
  have hquot := hnum.div hden hden0
  have hval : numF (0, 0) / denF (0, 0) = gop x₀ q b zd M₁ := by
    dsimp [numF, denF]; rw [gop_def]; ring
  rw [← hval]
  refine hquot.congr' ?_
  filter_upwards [prod_mem_prod (eventually_gt_atTop 0) (eventually_gt_atTop 0)] with p ⟨_, hα⟩
  dsimp [Pi.div_apply, numF, denF, gRobinHop]
  rw [a4RobinCoeff_def, a5RobinCoeff_def, a5Coeff_def, a4Coeff_def]
  congr 1; · ring
  · field_simp [hx₀.ne', hα.ne']; ring

/-- Joint double convergence
$\lim_{(n, \alpha) \to (\infty, \infty)} J_{1\alpha}^h(g_{\alpha,\mathrm{op}}^h) =
J_1(g_{\mathrm{op}})$ of the discrete convective optimal cost to the continuous Dirichlet optimal
cost. -/
theorem tendsto_discreteCostJ1Robin_opt_prod_costJ1_opt {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun p : ℕ × ℝ ↦
        discreteCostJ1Robin x₀ y₀ p.1 p.2 q b zd M₁ (gRobinHop x₀ p.1 p.2 q b zd M₁))
      (atTop ×ˢ atTop) (nhds (costJ1 x₀ y₀ q b zd M₁ (gop x₀ q b zd M₁))) := by
  rw [costJ1_gop_val hx₀ hy₀ hM₁]
  have hr0 := (tendsto_rCost0_atTop hx₀ y₀ q b zd).comp
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℝ)))
  let A45 : ℝ × ℝ → ℝ := fun ts ↦
    a4Coeff x₀ M₁ + ts.2 * (2 / 3 + ts.2) +
      (ts.1 / 12) * (ts.1 ^ 3 / 15 + ts.1 ^ 2 / 2 + ts.1 / 3 - 5 / 2) +
      ts.1 * ts.2 * (-(7 / 6) + ts.1 / 3 + ts.1 ^ 2 / 6 + ts.2 * (-2 + ts.1))
  have hA45 : Tendsto (fun p : ℕ × ℝ ↦ A45 (meshStep x₀ p.1 / x₀, 1 / (p.2 * x₀)))
      (atTop ×ˢ atTop) (nhds (a4Coeff x₀ M₁)) := by
    have hc : Continuous A45 := by dsimp [A45]; fun_prop
    have h0 : A45 (0, 0) = a4Coeff x₀ M₁ := by dsimp [A45]; ring
    rw [← h0]; exact (hc.tendsto (0, 0)).comp (tendsto_prod_ts x₀)
  have hlim := hr0.sub
    (((tendsto_const_nhds (x := (1 / 2) * x₀ ^ 5 * y₀)).mul hA45).mul
      ((tendsto_gRobinHop_prod_gop hx₀ hM₁ q b zd).pow 2))
  refine hlim.congr' ?_
  filter_upwards [prod_mem_prod (eventually_gt_atTop 0) (eventually_gt_atTop 0)] with p ⟨hn, hα⟩
  rw [discreteCostJ1Robin_opt_val hx₀ hy₀ hα hM₁ hn]; dsimp [A45]
  rw [a4RobinCoeff_def, a5RobinCoeff_def, a5Coeff_def, a4Coeff_def]
  field_simp [hx₀.ne', hα.ne']; ring

/-- Joint double $L^2(\Omega)$ state convergence
$\lim_{(n, \alpha) \to (\infty, \infty)}
  \|u_\alpha^h(g_{\alpha,\mathrm{op}}^h) - u_{g_{\mathrm{op}}}\|_H = 0$. -/
theorem tendsto_hNorm_discreteRobinState_opt_prod_zero {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun p : ℕ × ℝ ↦ hNorm x₀ y₀ (fun z ↦
        discreteRobinState x₀ p.1 p.2 (gRobinHop x₀ p.1 p.2 q b zd M₁) q b z -
          exactState x₀ (gop x₀ q b zd M₁) q b z))
      (atTop ×ˢ atTop) (nhds 0) := by
  let G := gop x₀ q b zd M₁
  let F : (ℝ × ℝ) × ℝ → ℝ := fun u ↦
    let a := (1 / 2) * G * x₀ ^ 2; let gh := u.2 * x₀ ^ 2; let m := (u.2 - G) * x₀ ^ 2
    let c := (u.2 * x₀ - q - u.2 * u.1.1 * x₀) * x₀ * u.1.2
    x₀ * y₀ * ((1 / 5) * a ^ 2 +
      gh ^ 2 * (1 / 20 + (1 / 8) * u.1.1 + (1 / 9) * u.1.1 ^ 2 + (1 / 24) * u.1.1 ^ 3 +
        (1 / 180) * u.1.1 ^ 4) +
      (1 / 3) * m ^ 2 + c ^ 2 +
      a * gh * (-(1 / 5) - (1 / 4) * u.1.1 - (1 / 18) * u.1.1 ^ 2 + (1 / 180) * u.1.1 ^ 4) +
      (1 / 2) * a * m + (2 / 3) * a * c +
      gh * m * (-(1 / 4) - (1 / 3) * u.1.1 - (1 / 12) * u.1.1 ^ 2) +
      gh * c * (-(1 / 3) - (1 / 2) * u.1.1 - (1 / 6) * u.1.1 ^ 2) + m * c)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hp := (tendsto_prod_ts x₀).prodMk_nhds (tendsto_gRobinHop_prod_gop hx₀ hM₁ q b zd)
  have hF0 : F ((0, 0), G) = 0 := by dsimp [F]; ring
  have hsq : Tendsto (fun p : ℕ × ℝ ↦ hNorm x₀ y₀ (fun z ↦
        discreteRobinState x₀ p.1 p.2 (gRobinHop x₀ p.1 p.2 q b zd M₁) q b z -
          exactState x₀ G q b z) ^ 2) (atTop ×ˢ atTop) (nhds 0) := by
    rw [← hF0]
    refine ((hc.tendsto ((0, 0), G)).comp hp).congr' ?_
    filter_upwards [prod_mem_prod (eventually_gt_atTop 0) (eventually_gt_atTop 0)] with p ⟨hn, hα⟩
    set Gh := gRobinHop x₀ p.1 p.2 q b zd M₁
    have hu := hNorm_sq_of_quad_cell hx₀ hy₀ hn
      (fun z ↦ discreteRobinState x₀ p.1 p.2 Gh q b z - exactState x₀ G q b z)
      ((1 / 2) * G) Gh ((Gh - G) * x₀) ((Gh * x₀ - q - Gh * meshStep x₀ p.1) / p.2)
      (fun k hk x hx y _ ↦ by
        rw [discreteRobinState_eq_on_Icc hx₀ hk p.2 Gh q b ⟨hx.1.le, hx.2.le⟩ y, exactState_apply]
        push_cast; ring)
    rw [hu]; dsimp [F]; field_simp [hx₀.ne', hα.ne']; ring
  simpa using (hsq.sqrt.congr fun p ↦ Real.sqrt_sq (hNorm_nonneg x₀ y₀ _))

end Papers.arxiv_2603_11313
