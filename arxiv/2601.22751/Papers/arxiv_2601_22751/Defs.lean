module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks",
   arXiv:2601.22751 (v1), https://arxiv.org/abs/2601.22751. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.MuntzSzasz
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Sign.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Müntz-Szász Network Ansatz, Analytical Derivatives, and PINN Losses

This module formalizes the core definitions and foundational calculus identities of Section 3
and Appendix G of Gnankan Landry Regis N'guessan and Bum Jun Kim,
*Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_22751.msnAnsatz`: the $K$-term Müntz-Szász Network (MSN) ansatz
  $u_{\mu, c}(x) = \sum_{k=1}^K c_k x^{\mu_k}$.
* `Papers.arxiv_2601_22751.msnContinuousMap`: bundled continuous-map realization of `msnAnsatz`
  on $[0, 1]$ for nonnegative exponents, expressed in terms of `ContinuousMap.muntzPower`.
* `Papers.arxiv_2601_22751.exact_representation_rpow`: exact zero-error representation of any
  target $f(x) = x^\alpha$ ($\alpha \in [\mu_{\min}, \mu_{\max}]$) by a single-term MSN ($K = 1$).
* `Papers.arxiv_2601_22751.signedMsnAnsatz`, `Papers.arxiv_2601_22751.evenOddMsnAnsatz`,
  `Papers.arxiv_2601_22751.sigmoidReparam`: signed-domain extensions and logistic box
  reparameterization via `Real.sigmoid` mapping $\mathbb{R}$ into $(\mu_{\min}, \mu_{\max})$.
* `Papers.arxiv_2601_22751.hasDerivAt_msnAnsatz`, `Papers.arxiv_2601_22751.deriv_msnAnsatz`,
  `Papers.arxiv_2601_22751.deriv_deriv_msnAnsatz`: exact closed-form first and second spatial
  derivatives of the MSN ansatz on $(0, \infty)$.
* `Papers.arxiv_2601_22751.msnResidualLoss`, `Papers.arxiv_2601_22751.msnBoundaryLoss`,
  `Papers.arxiv_2601_22751.msnSparsityLoss`, `Papers.arxiv_2601_22751.msnTotalLoss`,
  `Papers.arxiv_2601_22751.msnEmpiricalLoss`, `Papers.arxiv_2601_22751.twoTimescaleStep`:
  physics-informed collocation, $\ell_1$-sparsity, empirical data losses, and two-timescale
  gradient update built on `NeuralNetwork.physicsLoss`, `NeuralNetwork.boundaryLoss`, and
  `NeuralNetwork.dataLoss`.

## Source correspondence

* `msn_pinn_arxiv.tex`, Definition 3.1 and Eq. (2) (lines 361–369):
  `msnAnsatz`, `ExponentsInBox`.
* `msn_pinn_arxiv.tex`, Proposition 3.2 (Exact Representation, lines 372–374):
  `exact_representation_rpow`.
* `msn_pinn_arxiv.tex`, Section 3.2 (lines 380–384) and Appendix G
  (lines 967–990): `signedMsnAnsatz`, `evenOddMsnAnsatz`, `sigmoidReparam`,
  `deriv_msnAnsatz`, `deriv_deriv_msnAnsatz`.
* `msn_pinn_arxiv.tex`, Eq. (5) (lines 405–421) and Algorithm 1
  (lines 477–508): `msnResidualLoss`, `msnBoundaryLoss`, `msnSparsityLoss`, `msnTotalLoss`,
  `msnEmpiricalLoss`, `twoTimescaleStep`.
-/

public section

namespace Papers.arxiv_2601_22751

open scoped BigOperators

/-! ### 1. The MSN Power-Law Ansatz and Exact Single-Term Representation -/

section Ansatz

/-- Box constraint $\mu_k \in [\mu_{\min}, \mu_{\max}]$ for all $k \in \mathrm{Fin}\, K$ on the
exponent vector of a $K$-term Müntz-Szász Network. -/
@[nolint defsWithUnderscore]
def ExponentsInBox {K : ℕ} (μMin μMax : ℝ) (μ : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, μ k ∈ Set.Icc μMin μMax

/-- Definitional expansion of `ExponentsInBox`. -/
theorem exponentsInBox_def {K : ℕ} (μMin μMax : ℝ) (μ : Fin K → ℝ) :
    ExponentsInBox μMin μMax μ = ∀ k : Fin K, μ k ∈ Set.Icc μMin μMax := by
  rfl

@[simp]
theorem exponentsInBox_iff {K : ℕ} {μMin μMax : ℝ} {μ : Fin K → ℝ} :
    ExponentsInBox μMin μMax μ ↔ ∀ k : Fin K, μ k ∈ Set.Icc μMin μMax := by
  rfl

/-- A $K$-term Müntz-Szász Network (MSN) ansatz $u_{\mu, c}(x) = \sum_{k=1}^K c_k x^{\mu_k}$
with exponent vector $\mu : \mathrm{Fin}\, K \to \mathbb{R}$ and linear coefficients
$c : \mathrm{Fin}\, K \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def msnAnsatz {K : ℕ} (μ c : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin K, c k * x ^ μ k

/-- Definitional expansion of `msnAnsatz`. -/
theorem msnAnsatz_def {K : ℕ} (μ c : Fin K → ℝ) :
    msnAnsatz μ c = fun x ↦ ∑ k : Fin K, c k * x ^ μ k := by
  rfl

@[simp]
theorem msnAnsatz_apply {K : ℕ} (μ c : Fin K → ℝ) (x : ℝ) :
    msnAnsatz μ c x = ∑ k : Fin K, c k * x ^ μ k := by
  rfl

theorem msnAnsatz_zero_terms (μ c : Fin 0 → ℝ) (x : ℝ) :
    msnAnsatz μ c x = 0 := by
  simp [msnAnsatz]

theorem msnAnsatz_zero_coeff {K : ℕ} (μ : Fin K → ℝ) (x : ℝ) :
    msnAnsatz μ 0 x = 0 := by
  simp [msnAnsatz]

theorem msnAnsatz_add_coeff {K : ℕ} (μ c₁ c₂ : Fin K → ℝ) (x : ℝ) :
    msnAnsatz μ (c₁ + c₂) x = msnAnsatz μ c₁ x + msnAnsatz μ c₂ x := by
  simp [msnAnsatz, add_mul, Finset.sum_add_distrib]

theorem msnAnsatz_smul_coeff {K : ℕ} (a : ℝ) (μ c : Fin K → ℝ) (x : ℝ) :
    msnAnsatz μ (a • c) x = a * msnAnsatz μ c x := by
  simp [msnAnsatz, mul_assoc, Finset.mul_sum]

/-- Reordering both the exponent vector and the coefficient vector by any permutation
$\pi \in \mathrm{Perm}(\mathrm{Fin}\, K)$ leaves `msnAnsatz` invariant. -/
theorem msnAnsatz_comp_perm {K : ℕ} (μ c : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (x : ℝ) :
    msnAnsatz (μ ∘ π) (c ∘ π) x = msnAnsatz μ c x := by
  simpa [msnAnsatz] using Equiv.sum_comp π (fun k ↦ c k * x ^ μ k)

/-- At $x = 0$, an MSN ansatz with strictly positive exponents evaluates to $0$. -/
theorem msnAnsatz_eval_zero_of_pos {K : ℕ} {μ : Fin K → ℝ} (hμ : ∀ k, 0 < μ k)
    (c : Fin K → ℝ) : msnAnsatz μ c 0 = 0 := by
  simp only [msnAnsatz_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Real.zero_rpow (hμ k).ne', mul_zero]

/-- Bundled continuous-function realization of `msnAnsatz` on $[0, 1]$ when all exponents are
nonnegative, built as a linear combination of `ContinuousMap.muntzPower`. -/
@[nolint defsWithUnderscore]
noncomputable def msnContinuousMap {K : ℕ} (μ : Fin K → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (c : Fin K → ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ∑ k : Fin K, c k • ContinuousMap.muntzPower (μ k) (hμ k)

/-- Definitional expansion of `msnContinuousMap`. -/
theorem msnContinuousMap_def {K : ℕ} (μ : Fin K → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (c : Fin K → ℝ) :
    msnContinuousMap μ hμ c =
      ∑ k : Fin K, c k • ContinuousMap.muntzPower (μ k) (hμ k) := by
  rfl

@[simp]
theorem msnContinuousMap_apply {K : ℕ} (μ : Fin K → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (c : Fin K → ℝ) (x : Set.Icc (0 : ℝ) 1) :
    msnContinuousMap μ hμ c x = msnAnsatz μ c (x : ℝ) := by
  simp [msnContinuousMap, msnAnsatz, ContinuousMap.muntzPower_apply]

/-- Continuity of `msnAnsatz μ c` on $[0, 1]$ whenever all exponents are nonnegative. -/
theorem continuousOn_msnAnsatz_Icc {K : ℕ} {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (c : Fin K → ℝ) : ContinuousOn (msnAnsatz μ c) (Set.Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont := (msnContinuousMap μ hμ c).continuous
  exact hcont.congr fun x ↦ by simp

/-- Exact representation of a pure power law $f(x) = x^\alpha$ with
$\alpha \in [\mu_{\min}, \mu_{\max}]$ by a single-term MSN ($K = 1$) choosing $\mu_1 = \alpha$
and $c_1 = 1$, achieving zero pointwise approximation error across $\mathbb{R}$ and in particular
on $(0, 1]$. -/
theorem exact_representation_rpow {α μMin μMax : ℝ} (hα : α ∈ Set.Icc μMin μMax) :
    let μ : Fin 1 → ℝ := fun _ ↦ α
    let c : Fin 1 → ℝ := fun _ ↦ 1
    ExponentsInBox μMin μMax μ ∧
      (∀ x : ℝ, msnAnsatz μ c x - x ^ α = 0) ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) 1, msnAnsatz μ c x = x ^ α := by
  refine ⟨fun _ ↦ hα, fun x ↦ ?_, fun x _ ↦ ?_⟩ <;> simp [msnAnsatz]

end Ansatz

/-! ### 2. Signed-Domain Extensions, Sigmoid Reparameterization, and Analytical Derivatives -/

section ExtensionsAndDerivatives

/-- Signed-domain single Müntz expansion $u_{\mu, c}(x) = \sum_{k=1}^K c_k |x|^{\mu_k}$
for $x \in \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def signedMsnAnsatz {K : ℕ} (μ c : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin K, c k * |x| ^ μ k

/-- Definitional expansion of `signedMsnAnsatz`. -/
theorem signedMsnAnsatz_def {K : ℕ} (μ c : Fin K → ℝ) :
    signedMsnAnsatz μ c = fun x ↦ ∑ k : Fin K, c k * |x| ^ μ k := by
  rfl

@[simp]
theorem signedMsnAnsatz_apply {K : ℕ} (μ c : Fin K → ℝ) (x : ℝ) :
    signedMsnAnsatz μ c x = ∑ k : Fin K, c k * |x| ^ μ k := by
  rfl

/-- On $[0, \infty)$, `signedMsnAnsatz` agrees with `msnAnsatz`. -/
theorem signedMsnAnsatz_eq_msnAnsatz_of_nonneg {K : ℕ} (μ c : Fin K → ℝ) {x : ℝ}
    (hx : 0 ≤ x) : signedMsnAnsatz μ c x = msnAnsatz μ c x := by
  simp [signedMsnAnsatz, msnAnsatz, abs_of_nonneg hx]

/-- Parity-decomposed signed-domain MSN ansatz combining an even $|x|^{\mu_k}$ sum and an odd
$\mathrm{sign}(x) |x|^{\lambda_k}$ sum on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def evenOddMsnAnsatz {K : ℕ} (μ a lam b : Fin K → ℝ) (x : ℝ) : ℝ :=
  (∑ k : Fin K, a k * |x| ^ μ k) +
    ∑ k : Fin K, b k * (SignType.sign x : ℝ) * |x| ^ lam k

/-- Definitional expansion of `evenOddMsnAnsatz`. -/
theorem evenOddMsnAnsatz_def {K : ℕ} (μ a lam b : Fin K → ℝ) :
    evenOddMsnAnsatz μ a lam b =
      fun x ↦ (∑ k : Fin K, a k * |x| ^ μ k) +
        ∑ k : Fin K, b k * (SignType.sign x : ℝ) * |x| ^ lam k := by
  rfl

@[simp]
theorem evenOddMsnAnsatz_apply {K : ℕ} (μ a lam b : Fin K → ℝ) (x : ℝ) :
    evenOddMsnAnsatz μ a lam b x =
      (∑ k : Fin K, a k * |x| ^ μ k) +
        ∑ k : Fin K, b k * (SignType.sign x : ℝ) * |x| ^ lam k := by
  rfl

/-- Sigmoid exponent reparameterization
$\mu(z) = \mu_{\min} + (\mu_{\max} - \mu_{\min}) \sigma(z)$ mapping an unconstrained real
parameter $z \in \mathbb{R}$ into $(\mu_{\min}, \mu_{\max})$ via `Real.sigmoid`. -/
@[nolint defsWithUnderscore]
noncomputable def sigmoidReparam (μMin μMax z : ℝ) : ℝ :=
  μMin + (μMax - μMin) * Real.sigmoid z

/-- Definitional expansion of `sigmoidReparam`. -/
theorem sigmoidReparam_def (μMin μMax : ℝ) :
    sigmoidReparam μMin μMax = fun z ↦ μMin + (μMax - μMin) * Real.sigmoid z := by
  rfl

@[simp]
theorem sigmoidReparam_apply (μMin μMax z : ℝ) :
    sigmoidReparam μMin μMax z = μMin + (μMax - μMin) * Real.sigmoid z := by
  rfl

/-- Whenever $\mu_{\min} < \mu_{\max}$, `sigmoidReparam` maps every $z \in \mathbb{R}$ strictly
into $(\mu_{\min}, \mu_{\max})$ (and hence into $[\mu_{\min}, \mu_{\max}]$). -/
theorem sigmoidReparam_mem_Ioo {μMin μMax : ℝ} (hμ : μMin < μMax) (z : ℝ) :
    sigmoidReparam μMin μMax z ∈ Set.Ioo μMin μMax := by
  have hsig_pos : 0 < Real.sigmoid z := Real.sigmoid_pos z
  have hsig_lt_one : Real.sigmoid z < 1 := Real.sigmoid_lt_one z
  have hdiff : 0 < μMax - μMin := sub_pos.mpr hμ
  constructor
  · simpa [sigmoidReparam_apply] using mul_pos hdiff hsig_pos
  · have hlt : (μMax - μMin) * Real.sigmoid z < μMax - μMin := by
      simpa using mul_lt_mul_of_pos_left hsig_lt_one hdiff
    linarith [sigmoidReparam_apply μMin μMax z]

/-- Exact derivative of `sigmoidReparam` showing unobstructed positive gradient flow across
$\mathbb{R}$. -/
theorem hasDerivAt_sigmoidReparam (μMin μMax z : ℝ) :
    HasDerivAt (sigmoidReparam μMin μMax)
      ((μMax - μMin) * (Real.sigmoid z * (1 - Real.sigmoid z))) z := by
  unfold sigmoidReparam
  exact ((Real.hasDerivAt_sigmoid z).const_mul (μMax - μMin)).const_add μMin

/-- Exact closed-form first derivative of `msnAnsatz` at any $x > 0$:
$\frac{d}{dx} u_{\mu, c}(x) = \sum_{k=1}^K c_k \mu_k x^{\mu_k - 1}$. -/
theorem hasDerivAt_msnAnsatz {K : ℕ} (μ c : Fin K → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (msnAnsatz μ c) (∑ k : Fin K, c k * μ k * x ^ (μ k - 1)) x := by
  unfold msnAnsatz
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (c k)

/-- Analytical first derivative formula for `msnAnsatz` on $(0, \infty)$. -/
theorem deriv_msnAnsatz {K : ℕ} (μ c : Fin K → ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (msnAnsatz μ c) x = ∑ k : Fin K, c k * μ k * x ^ (μ k - 1) :=
  (hasDerivAt_msnAnsatz μ c hx).deriv

/-- Exact closed-form second derivative of `msnAnsatz` at any $x > 0$:
$\frac{d^2}{dx^2} u_{\mu, c}(x) = \sum_{k=1}^K c_k \mu_k (\mu_k - 1) x^{\mu_k - 2}$. -/
theorem hasDerivAt_deriv_msnAnsatz {K : ℕ} (μ c : Fin K → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (msnAnsatz μ c))
      (∑ k : Fin K, c k * μ k * (μ k - 1) * x ^ (μ k - 2)) x := by
  have heq : deriv (msnAnsatz μ c) =ᶠ[nhds x]
      fun y ↦ ∑ k : Fin K, c k * μ k * y ^ (μ k - 1) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_msnAnsatz μ c hy
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hsub : μ k - 1 - 1 = μ k - 2 := by ring
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (μ k - 1))
      ((μ k - 1) * x ^ (μ k - 2)) x := by
    simpa [hsub] using Real.hasDerivAt_rpow_const (p := μ k - 1) (Or.inl hx.ne')
  simpa [mul_assoc] using hrpow.const_mul (c k * μ k)

/-- Analytical second derivative formula for `msnAnsatz` on $(0, \infty)$. -/
theorem deriv_deriv_msnAnsatz {K : ℕ} (μ c : Fin K → ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (msnAnsatz μ c)) x =
      ∑ k : Fin K, c k * μ k * (μ k - 1) * x ^ (μ k - 2) :=
  (hasDerivAt_deriv_msnAnsatz μ c hx).deriv

end ExtensionsAndDerivatives

/-! ### 3. Physics-Informed MSN Loss Functionals and Two-Timescale Updates -/

section Losses

variable {X W B : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
variable {ι_r ι_b ι_d : Type*} [Fintype ι_r] [Fintype ι_b] [Fintype ι_d]

/-- Collated PDE residual loss $\mathcal{L}_{\mathrm{res}}(\theta)$ of a parameterized ansatz
family `ansatz : Θ → X → ℝ`, defined directly via `NeuralNetwork.physicsLoss`. -/
@[nolint defsWithUnderscore]
noncomputable def msnResidualLoss {Θ : Type*} (ansatz : Θ → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W) (pts_r : ι_r → X) (θ : Θ) : ℝ :=
  NeuralNetwork.physicsLoss D f pts_r (ansatz θ)

/-- Definitional expansion of `msnResidualLoss`. -/
theorem msnResidualLoss_def {Θ : Type*} (ansatz : Θ → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W) (pts_r : ι_r → X) (θ : Θ) :
    msnResidualLoss ansatz D f pts_r θ =
      NeuralNetwork.physicsLoss D f pts_r (ansatz θ) := by
  rfl

@[simp]
theorem msnResidualLoss_apply {Θ : Type*} (ansatz : Θ → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W) (pts_r : ι_r → X) (θ : Θ) :
    msnResidualLoss ansatz D f pts_r θ =
      (∑ i : ι_r, ‖D (ansatz θ) (pts_r i) - f (pts_r i)‖ ^ 2) /
        (Fintype.card ι_r : ℝ) := by
  rfl

/-- Collated boundary-condition loss $\mathcal{L}_{\mathrm{BC}}(\theta)$ of a parameterized
ansatz family `ansatz : Θ → X → ℝ`, defined directly via `NeuralNetwork.boundaryLoss`. -/
@[nolint defsWithUnderscore]
noncomputable def msnBoundaryLoss {Θ : Type*} (ansatz : Θ → X → ℝ)
    (B_op : (X → ℝ) → X → B) (g : X → B) (pts_b : ι_b → X) (θ : Θ) : ℝ :=
  NeuralNetwork.boundaryLoss B_op g pts_b (ansatz θ)

/-- Definitional expansion of `msnBoundaryLoss`. -/
theorem msnBoundaryLoss_def {Θ : Type*} (ansatz : Θ → X → ℝ)
    (B_op : (X → ℝ) → X → B) (g : X → B) (pts_b : ι_b → X) (θ : Θ) :
    msnBoundaryLoss ansatz B_op g pts_b θ =
      NeuralNetwork.boundaryLoss B_op g pts_b (ansatz θ) := by
  rfl

@[simp]
theorem msnBoundaryLoss_apply {Θ : Type*} (ansatz : Θ → X → ℝ)
    (B_op : (X → ℝ) → X → B) (g : X → B) (pts_b : ι_b → X) (θ : Θ) :
    msnBoundaryLoss ansatz B_op g pts_b θ =
      (∑ i : ι_b, ‖B_op (ansatz θ) (pts_b i) - g (pts_b i)‖ ^ 2) /
        (Fintype.card ι_b : ℝ) := by
  rfl

/-- Normalized $\ell_1$-sparsity regularization loss
$\mathcal{L}_{\mathrm{sparse}}(c) = \frac{1}{K} \sum_{k=1}^K |c_k|$ on MSN coefficients.
When $K = 0$, real division totalizes this quantity to $0$; meaningful averages use `0 < K`. -/
@[nolint defsWithUnderscore]
noncomputable def msnSparsityLoss {K : ℕ} (c : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, |c k|) / (K : ℝ)

/-- Definitional expansion of `msnSparsityLoss`. -/
theorem msnSparsityLoss_def {K : ℕ} (c : Fin K → ℝ) :
    msnSparsityLoss c = (∑ k : Fin K, |c k|) / (K : ℝ) := by
  rfl

@[simp]
theorem msnSparsityLoss_apply {K : ℕ} (c : Fin K → ℝ) :
    msnSparsityLoss c = (∑ k : Fin K, |c k|) / (K : ℝ) := by
  rfl

theorem msnSparsityLoss_nonneg {K : ℕ} (c : Fin K → ℝ) : 0 ≤ msnSparsityLoss c :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg K)

theorem msnSparsityLoss_eq_zero_iff {K : ℕ} [NeZero K] (c : Fin K → ℝ) :
    msnSparsityLoss c = 0 ↔ c = 0 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [msnSparsityLoss_apply, div_eq_zero_iff, or_iff_left hK,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [funext_iff]

/-- Combined MSN-PINN objective
$\mathcal{L}_{\mathrm{total}}(\mu, c) = w_r \mathcal{L}_{\mathrm{res}} +
w_b \mathcal{L}_{\mathrm{BC}} + w_s \mathcal{L}_{\mathrm{sparse}}$, built on
`NeuralNetwork.pinnLoss`. -/
@[nolint defsWithUnderscore]
noncomputable def msnTotalLoss {K : ℕ} (w_r w_b w_s : ℝ)
    (ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W)
    (B_op : (X → ℝ) → X → B) (g : X → B)
    (pts_r : ι_r → X) (pts_b : ι_b → X) (μ c : Fin K → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss w_r w_b D f B_op g pts_r pts_b (ansatz μ c) +
    w_s * msnSparsityLoss c

/-- Definitional expansion of `msnTotalLoss`. -/
theorem msnTotalLoss_def {K : ℕ} (w_r w_b w_s : ℝ)
    (ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W)
    (B_op : (X → ℝ) → X → B) (g : X → B)
    (pts_r : ι_r → X) (pts_b : ι_b → X) (μ c : Fin K → ℝ) :
    msnTotalLoss w_r w_b w_s ansatz D f B_op g pts_r pts_b μ c =
      w_r * msnResidualLoss (Function.uncurry ansatz) D f pts_r (μ, c) +
        w_b * msnBoundaryLoss (Function.uncurry ansatz) B_op g pts_b (μ, c) +
        w_s * msnSparsityLoss c := by
  rfl

theorem msnTotalLoss_nonneg {K : ℕ} {w_r w_b w_s : ℝ}
    (hwr : 0 ≤ w_r) (hwb : 0 ≤ w_b) (hws : 0 ≤ w_s)
    (ansatz : (Fin K → ℝ) → (Fin K → ℝ) → X → ℝ)
    (D : (X → ℝ) → X → W) (f : X → W)
    (B_op : (X → ℝ) → X → B) (g : X → B)
    (pts_r : ι_r → X) (pts_b : ι_b → X) (μ c : Fin K → ℝ) :
    0 ≤ msnTotalLoss w_r w_b w_s ansatz D f B_op g pts_r pts_b μ c :=
  add_nonneg (NeuralNetwork.pinnLoss_nonneg hwr hwb D f B_op g pts_r pts_b (ansatz μ c))
    (mul_nonneg hws (msnSparsityLoss_nonneg c))

/-- Empirical supervised mean-squared loss
$\hat{\mathcal{L}}(\mu, c) = \frac{1}{N} \sum_{i=1}^N (y_i - \sum_{k=1}^K c_k x_i^{\mu_k})^2$,
realized directly as `NeuralNetwork.dataLoss x y (msnAnsatz μ c)`. -/
@[nolint defsWithUnderscore]
noncomputable def msnEmpiricalLoss {K : ℕ} (x y : ι_d → ℝ) (μ c : Fin K → ℝ) : ℝ :=
  NeuralNetwork.dataLoss x y (msnAnsatz μ c)

/-- Definitional expansion of `msnEmpiricalLoss`. -/
theorem msnEmpiricalLoss_def {K : ℕ} (x y : ι_d → ℝ) (μ c : Fin K → ℝ) :
    msnEmpiricalLoss x y μ c = NeuralNetwork.dataLoss x y (msnAnsatz μ c) := by
  rfl

theorem msnEmpiricalLoss_eq_sum {K : ℕ} (x y : ι_d → ℝ) (μ c : Fin K → ℝ) :
    msnEmpiricalLoss x y μ c =
      (∑ i : ι_d, (y i - msnAnsatz μ c (x i)) ^ 2) / (Fintype.card ι_d : ℝ) := by
  simp only [msnEmpiricalLoss, NeuralNetwork.dataLoss_def, Real.norm_eq_abs, sq_abs]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem msnEmpiricalLoss_nonneg {K : ℕ} (x y : ι_d → ℝ) (μ c : Fin K → ℝ) :
    0 ≤ msnEmpiricalLoss x y μ c :=
  NeuralNetwork.dataLoss_nonneg x y (msnAnsatz μ c)

/-- For fixed exponents $\mu$, the empirical loss `c ↦ msnEmpiricalLoss x y μ c` is convex on
$\mathbb{R}^K$. -/
theorem convexOn_msnEmpiricalLoss_coeff {K : ℕ} (x y : ι_d → ℝ) (μ : Fin K → ℝ) :
    ConvexOn ℝ Set.univ (fun c : Fin K → ℝ ↦ msnEmpiricalLoss x y μ c) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
  simp only [msnEmpiricalLoss_eq_sum, smul_eq_mul]
  have hterm : ∀ i : ι_d,
      (y i - msnAnsatz μ (a • c₁ + b • c₂) (x i)) ^ 2 ≤
        a * (y i - msnAnsatz μ c₁ (x i)) ^ 2 + b * (y i - msnAnsatz μ c₂ (x i)) ^ 2 := by
    intro i
    have hlin : y i - msnAnsatz μ (a • c₁ + b • c₂) (x i) =
        a * (y i - msnAnsatz μ c₁ (x i)) + b * (y i - msnAnsatz μ c₂ (x i)) := by
      rw [msnAnsatz_add_coeff, msnAnsatz_smul_coeff, msnAnsatz_smul_coeff]
      calc
        y i - (a * msnAnsatz μ c₁ (x i) + b * msnAnsatz μ c₂ (x i))
            = (a + b) * y i - (a * msnAnsatz μ c₁ (x i) + b * msnAnsatz μ c₂ (x i)) := by
              rw [hab, one_mul]
        _ = a * (y i - msnAnsatz μ c₁ (x i)) + b * (y i - msnAnsatz μ c₂ (x i)) := by ring
    rw [hlin]
    have hdiff : 0 ≤ a * b * ((y i - msnAnsatz μ c₁ (x i)) -
        (y i - msnAnsatz μ c₂ (x i))) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  calc
    (∑ i : ι_d, (y i - msnAnsatz μ (a • c₁ + b • c₂) (x i)) ^ 2) / (Fintype.card ι_d : ℝ)
        ≤ (∑ i : ι_d, (a * (y i - msnAnsatz μ c₁ (x i)) ^ 2 +
            b * (y i - msnAnsatz μ c₂ (x i)) ^ 2)) / (Fintype.card ι_d : ℝ) := by
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hterm i)
            (Nat.cast_nonneg _)
    _ = a * ((∑ i : ι_d, (y i - msnAnsatz μ c₁ (x i)) ^ 2) / (Fintype.card ι_d : ℝ)) +
          b * ((∑ i : ι_d, (y i - msnAnsatz μ c₂ (x i)) ^ 2) / (Fintype.card ι_d : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring

/-- One iteration of two-timescale gradient descent updating exponents at slow step size
$\eta_\mu$ and linear coefficients at fast step size $\eta_c$. -/
@[nolint defsWithUnderscore]
def twoTimescaleStep {K : ℕ} (η_μ η_c : ℝ) (grad_μ grad_c : Fin K → ℝ)
    (μ c : Fin K → ℝ) : (Fin K → ℝ) × (Fin K → ℝ) :=
  (μ - η_μ • grad_μ, c - η_c • grad_c)

/-- Definitional expansion of `twoTimescaleStep`. -/
theorem twoTimescaleStep_def {K : ℕ} (η_μ η_c : ℝ) (grad_μ grad_c μ c : Fin K → ℝ) :
    twoTimescaleStep η_μ η_c grad_μ grad_c μ c =
      (μ - η_μ • grad_μ, c - η_c • grad_c) := by
  rfl

@[simp]
theorem twoTimescaleStep_fst {K : ℕ} (η_μ η_c : ℝ) (grad_μ grad_c μ c : Fin K → ℝ) :
    (twoTimescaleStep η_μ η_c grad_μ grad_c μ c).1 = μ - η_μ • grad_μ := by
  rfl

@[simp]
theorem twoTimescaleStep_snd {K : ℕ} (η_μ η_c : ℝ) (grad_μ grad_c μ c : Fin K → ℝ) :
    (twoTimescaleStep η_μ η_c grad_μ grad_c μ c).2 = c - η_c • grad_c := by
  rfl

end Losses

end Papers.arxiv_2601_22751
