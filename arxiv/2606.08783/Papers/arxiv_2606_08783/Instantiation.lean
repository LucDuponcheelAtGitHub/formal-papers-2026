module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_08783.OptMuonAConvergence
public import Papers.arxiv_2606_08783.OptMuonIConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Joint Intended-Domain Instantiation of OptMuon-A and OptMuon-I

Constructs a concrete non-convex, non-square ($3 \times 2$) matrix stochastic optimization problem
satisfying all standing hypotheses (`IsLowerBounded`, `TauCeti.HasLipschitzGrad`,
`IsIndividualSmooth`, `IsUnbiasedBoundedVar`, `IsBoundedStochGrad`, `IsPolarOrth polarOrth`,
`IsIIDSampleSeq`, and an independent uniform random iterate $R \sim \mathrm{Unif}\{1, \dots, T\}$)
simultaneously for both stochastic noise $\sigma \ge 0$ (including $\sigma = 1 > 0$ and the
zero-noise regime $\sigma = 0$), and instantiates all main convergence guarantees of
`arXiv:2606.08783` (v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.exampleObj`, `Papers.arxiv_2606_08783.exampleGrad`,
  `Papers.arxiv_2606_08783.exampleSGrad`, `Papers.arxiv_2606_08783.exampleX1`: smooth
  non-convex objective $f(X) = \sin X_{0,0} + \cos X_{1,1}$ on $\mathbb{R}^{3 \times 2}$, exact
  Fréchet gradient, and stochastic gradient oracle parameterized by $\sigma \ge 0$.
* `Papers.arxiv_2606_08783.exampleLaw`, `Papers.arxiv_2606_08783.exampleProb`,
  `Papers.arxiv_2606_08783.exampleXi`, `Papers.arxiv_2606_08783.exampleR`: Rademacher sample
  law on `Bool`, infinite product probability space with independent uniform iterate $R$, and i.i.d.
  sample stream.
* `Papers.arxiv_2606_08783.exampleObj_not_convexOn`,
  `Papers.arxiv_2606_08783.exampleGrad_exampleX1_ne_zero`,
  `Papers.arxiv_2606_08783.examplePolarOrth_isPolarOrth`: non-degeneracy, non-convexity, and
  canonical polar-factor checks.
* `Papers.arxiv_2606_08783.instantiated_optMuonA_convergence`,
  `Papers.arxiv_2606_08783.instantiated_optMuonA_uniform_output`,
  `Papers.arxiv_2606_08783.instantiated_optMuonI_convergence`,
  `Papers.arxiv_2606_08783.instantiated_optMuonI_uniform_output`,
  `Papers.arxiv_2606_08783.instantiated_zero_noise_rate`,
  `Papers.arxiv_2606_08783.instantiated_noisy_regime`: full end-to-end instantiations of
  Theorem 14, Theorem 23, noisy ($\sigma = 1$), and zero-noise ($\sigma = 0$) regimes.

## Source correspondence

* Standing Assumptions 1–4 (`main.tex:409-454`), polar operator `(P1)`–`(P3)` (`main.tex:393-406`),
  and main guarantees Theorem 14 and Theorem 23 (`main.tex:690-702`, `780-789`): jointly
  instantiated without free parameters.
-/

public section

namespace Papers.arxiv_2606_08783

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Non-Convex $3 \times 2$ Objective, Oracle, and Probability Space -/

private noncomputable def basisE00 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.single 0 0 1

private noncomputable def basisE11 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.single 1 1 1

private lemma norm_basisE00 : ‖basisE00‖ = 1 := by
  have hsq : ‖basisE00‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
    simp [basisE00, Matrix.single_apply]
  nlinarith [norm_nonneg basisE00]

private lemma norm_basisE11 : ‖basisE11‖ = 1 := by
  have hsq : ‖basisE11‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
    simp [basisE11, Matrix.single_apply]
  nlinarith [norm_nonneg basisE11]

private lemma inner_basisE00 (H : Matrix (Fin 3) (Fin 2) ℝ) : ⟪basisE00, H⟫_ℝ = H 0 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
  simp [basisE00, Matrix.single_apply]

private lemma inner_basisE11 (H : Matrix (Fin 3) (Fin 2) ℝ) : ⟪basisE11, H⟫_ℝ = H 1 1 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
  simp [basisE11, Matrix.single_apply]

private lemma norm_sq_basisE_lc (a b : ℝ) :
    ‖a • basisE00 + b • basisE11‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
  simp [basisE00, basisE11, Matrix.single_apply]
  ring

/-- Smooth non-convex objective $f(X) := \sin X_{0,0} + \cos X_{1,1}$ on $\mathbb{R}^{3 \times 2}$.
-/
noncomputable def exampleObj (X : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  Real.sin (X 0 0) + Real.cos (X 1 1)

/-- Unapplied unfolding equation for `exampleObj`. -/
theorem exampleObj_def :
    exampleObj = fun X ↦ Real.sin (X 0 0) + Real.cos (X 1 1) := by rfl

/-- Evaluation of `exampleObj`. -/
@[simp, grind =]
theorem exampleObj_apply (X : Matrix (Fin 3) (Fin 2) ℝ) :
    exampleObj X = Real.sin (X 0 0) + Real.cos (X 1 1) := by rfl

/-- Exact Fréchet gradient $\nabla f(X) = \cos(X_{0,0}) E_{0,0} - \sin(X_{1,1}) E_{1,1}$ of
`exampleObj`. -/
noncomputable def exampleGrad (X : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  (Real.cos (X 0 0)) • Matrix.single (0 : Fin 3) (0 : Fin 2) (1 : ℝ) +
    (-Real.sin (X 1 1)) • Matrix.single (1 : Fin 3) (1 : Fin 2) (1 : ℝ)

/-- Unapplied unfolding equation for `exampleGrad`. -/
theorem exampleGrad_def :
    exampleGrad = fun X ↦
      (Real.cos (X 0 0)) • Matrix.single (0 : Fin 3) (0 : Fin 2) (1 : ℝ) +
        (-Real.sin (X 1 1)) • Matrix.single (1 : Fin 3) (1 : Fin 2) (1 : ℝ) := by
  rfl

/-- Evaluation of `exampleGrad` at entry `(i, j)`. -/
@[simp, grind =]
theorem exampleGrad_apply (X : Matrix (Fin 3) (Fin 2) ℝ) (i : Fin 3) (j : Fin 2) :
    exampleGrad X i j =
      (if i = 0 ∧ j = 0 then Real.cos (X 0 0) else 0) +
        (if i = 1 ∧ j = 1 then -Real.sin (X 1 1) else 0) := by
  simp only [exampleGrad, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h0 : i = 0 ∧ j = 0 <;> by_cases h1 : i = 1 ∧ j = 1
  · omega
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · have h0' : ¬(0 = i ∧ 0 = j) := fun ⟨a, b⟩ ↦ h0 ⟨a.symm, b.symm⟩
    have h1' : ¬(1 = i ∧ 1 = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
    simp [h0, h1, h0', h1']

/-- Stochastic gradient oracle for `exampleObj` parameterized by $\sigma \ge 0$ and `z : Bool`:
$G(X; z) = (\cos X_{0,0} + \pm\sigma \sin X_{0,0}) E_{0,0} - \sin(X_{1,1}) E_{1,1}$. -/
noncomputable def exampleSGrad (σ : ℝ) (X : Matrix (Fin 3) (Fin 2) ℝ) (z : Bool) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  (Real.cos (X 0 0) + (if z then σ else -σ) * Real.sin (X 0 0)) •
      Matrix.single (0 : Fin 3) (0 : Fin 2) (1 : ℝ) +
    (-Real.sin (X 1 1)) • Matrix.single (1 : Fin 3) (1 : Fin 2) (1 : ℝ)

/-- Unapplied unfolding equation for `exampleSGrad`. -/
theorem exampleSGrad_def :
    exampleSGrad = fun σ X z ↦
      (Real.cos (X 0 0) + (if z then σ else -σ) * Real.sin (X 0 0)) •
          Matrix.single (0 : Fin 3) (0 : Fin 2) (1 : ℝ) +
        (-Real.sin (X 1 1)) • Matrix.single (1 : Fin 3) (1 : Fin 2) (1 : ℝ) := by
  rfl

/-- Evaluation of `exampleSGrad` at entry `(i, j)`. -/
@[simp, grind =]
theorem exampleSGrad_apply (σ : ℝ) (X : Matrix (Fin 3) (Fin 2) ℝ) (z : Bool)
    (i : Fin 3) (j : Fin 2) :
    exampleSGrad σ X z i j =
      (if i = 0 ∧ j = 0 then Real.cos (X 0 0) + (if z then σ else -σ) * Real.sin (X 0 0)
        else 0) +
        (if i = 1 ∧ j = 1 then -Real.sin (X 1 1) else 0) := by
  simp only [exampleSGrad, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h0 : i = 0 ∧ j = 0 <;> by_cases h1 : i = 1 ∧ j = 1
  · omega
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · have h0' : ¬(0 = i ∧ 0 = j) := fun ⟨a, b⟩ ↦ h0 ⟨a.symm, b.symm⟩
    have h1' : ¬(1 = i ∧ 1 = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
    simp [h0, h1, h0', h1']

/-- Non-zero rank-$2$ starting point $X_1 \in \mathbb{R}^{3 \times 2}$ with diagonal entries $1$. -/
noncomputable def exampleX1 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.single (0 : Fin 3) (0 : Fin 2) (1 : ℝ) + Matrix.single (1 : Fin 3) (1 : Fin 2) (1 : ℝ)

/-- Unfolding equation for `exampleX1`. -/
theorem exampleX1_def :
    exampleX1 =
      Matrix.single (0 : Fin 3) (0 : Fin 2) (1 : ℝ) +
        Matrix.single (1 : Fin 3) (1 : Fin 2) (1 : ℝ) := by
  rfl

/-- Entrywise evaluation of `exampleX1`. -/
@[simp, grind =]
theorem exampleX1_apply (i : Fin 3) (j : Fin 2) :
    exampleX1 i j = (if i = 0 ∧ j = 0 then 1 else 0) + (if i = 1 ∧ j = 1 then 1 else 0) := by
  simp only [exampleX1, Matrix.add_apply, Matrix.single_apply]
  by_cases h0 : i = 0 ∧ j = 0 <;> by_cases h1 : i = 1 ∧ j = 1
  · omega
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · have h0' : ¬(0 = i ∧ 0 = j) := fun ⟨a, b⟩ ↦ h0 ⟨a.symm, b.symm⟩
    have h1' : ¬(1 = i ∧ 1 = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
    simp [h0, h1, h0', h1']

/-- Fair Bernoulli sample distribution $\mathcal{D}$ on `Bool`. -/
noncomputable def exampleLaw : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Unfolding equation for `exampleLaw`. -/
theorem exampleLaw_def :
    exampleLaw = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by
  rfl

/-- `exampleLaw` is a probability measure. -/
instance instIsProbabilityMeasureExampleLaw : IsProbabilityMeasure exampleLaw := by
  refine ⟨?_⟩
  simp only [exampleLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma isProbabilityMeasure_uniformOfFinset_Icc {T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Icc 1 T)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hne : (Icc 1 T).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hcard : ((Icc 1 T).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hne))
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self hcard (ENNReal.natCast_ne_top _)

/-- Joint product probability measure `(infinitePi exampleLaw).prod (uniformOfFinset (Icc 1 T))`
on `(ℕ → Bool) × ℕ`, carrying an infinite i.i.d. sample stream and an independent uniform
iterate index $R \sim \mathrm{Unif}\{1, \dots, T\}$. -/
noncomputable def exampleProb (T : ℕ) : Measure ((ℕ → Bool) × ℕ) :=
  (Measure.infinitePi (fun _ : ℕ ↦ exampleLaw)).prod (Measure.uniformOfFinset (Icc 1 T))

/-- Unapplied unfolding equation for `exampleProb`. -/
theorem exampleProb_def :
    exampleProb = fun T ↦
      (Measure.infinitePi (fun _ : ℕ ↦ exampleLaw)).prod (Measure.uniformOfFinset (Icc 1 T)) := by
  rfl

/-- When `1 ≤ T`, `exampleProb T` is a probability measure. -/
lemma isProbabilityMeasure_exampleProb {T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (exampleProb T) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Icc 1 T)) :=
    isProbabilityMeasure_uniformOfFinset_Icc hT
  exact inferInstanceAs (IsProbabilityMeasure
    ((Measure.infinitePi (fun _ : ℕ ↦ exampleLaw)).prod (Measure.uniformOfFinset (Icc 1 T))))

/-- 1-indexed i.i.d. sample coordinate $\xi_t(\omega) := \omega_1(t - 1)$ on `(ℕ → Bool) × ℕ`. -/
def exampleXi (t : ℕ) (ω : (ℕ → Bool) × ℕ) : Bool :=
  ω.1 (t - 1)

/-- Unapplied unfolding equation for `exampleXi`. -/
theorem exampleXi_def : exampleXi = fun t ω ↦ ω.1 (t - 1) := by rfl

/-- Evaluation of `exampleXi`. -/
@[simp, grind =]
theorem exampleXi_apply (t : ℕ) (ω : (ℕ → Bool) × ℕ) : exampleXi t ω = ω.1 (t - 1) := by rfl

/-- Uniform random output index $R(\omega) := \omega_2$ on `(ℕ → Bool) × ℕ`. -/
def exampleR (ω : (ℕ → Bool) × ℕ) : ℕ :=
  ω.2

/-- Unapplied unfolding equation for `exampleR`. -/
theorem exampleR_def : exampleR = fun ω ↦ ω.2 := by rfl

/-- Evaluation of `exampleR`. -/
@[simp, grind =]
theorem exampleR_apply (ω : (ℕ → Bool) × ℕ) : exampleR ω = ω.2 := by rfl

/-! ### 2. Verification of Standing Hypotheses and Non-Degeneracy -/

/-- `exampleObj` is lower-bounded by `-2`. -/
theorem exampleObj_isLowerBounded : IsLowerBounded exampleObj (-2) := by
  rw [isLowerBounded_iff]
  intro X
  rw [exampleObj_apply]
  linarith [Real.neg_one_le_sin (X 0 0), Real.neg_one_le_cos (X 1 1)]

/-- `exampleObj` is genuinely non-convex on $\mathbb{R}^{3 \times 2}$. -/
theorem exampleObj_not_convexOn : ¬ ConvexOn ℝ Set.univ exampleObj := by
  intro hconv
  let A : Matrix (Fin 3) (Fin 2) ℝ := (-(Real.pi / 2)) • basisE00
  let B : Matrix (Fin 3) (Fin 2) ℝ := (3 * Real.pi / 2) • basisE00
  have h := hconv.2 (Set.mem_univ A) (Set.mem_univ B) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hA00 : A 0 0 = -(Real.pi / 2) := by simp [A, basisE00]
  have hA11 : A 1 1 = 0 := by simp [A, basisE00]
  have hB00 : B 0 0 = 3 * Real.pi / 2 := by simp [B, basisE00]
  have hB11 : B 1 1 = 0 := by simp [B, basisE00]
  have hM00 : ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) 0 0 = Real.pi / 2 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA00, hB00]; ring
  have hM11 : ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) 1 1 = 0 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA11, hB11]; ring
  have hsinB : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hfA : exampleObj A = 0 := by
    rw [exampleObj_apply, hA00, hA11, Real.sin_neg, Real.sin_pi_div_two, Real.cos_zero]; ring
  have hfB : exampleObj B = 0 := by
    rw [exampleObj_apply, hB00, hB11, hsinB, Real.cos_zero]; ring
  have hfM : exampleObj ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) = 2 := by
    rw [exampleObj_apply, hM00, hM11, Real.sin_pi_div_two, Real.cos_zero]; ring
  simp only [smul_eq_mul, hfA, hfB, mul_zero, add_zero, hfM] at h
  norm_num at h

/-- The initial gradient $\nabla f(X_1)$ is non-zero. -/
theorem exampleGrad_exampleX1_ne_zero : exampleGrad exampleX1 ≠ 0 := by
  intro h0
  have h11 := congr_arg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 1 1) h0
  have hx11 : exampleX1 1 1 = 1 := by simp
  simp only [exampleGrad_apply, Matrix.zero_apply, hx11, one_ne_zero, ↓reduceIte,
    and_self, zero_add, neg_eq_zero] at h11
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

/-- Measurability of `Function.uncurry (exampleSGrad σ)` on `(Matrix (Fin 3) (Fin 2) ℝ) × Bool`. -/
theorem measurable_exampleSGrad (σ : ℝ) : Measurable (Function.uncurry (exampleSGrad σ)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have h00 : Measurable (fun p : Matrix (Fin 3) (Fin 2) ℝ × Bool ↦ p.1 0 0) :=
    (measurable_pi_apply (0 : Fin 2)).comp ((measurable_pi_apply (0 : Fin 3)).comp measurable_fst)
  have h11 : Measurable (fun p : Matrix (Fin 3) (Fin 2) ℝ × Bool ↦ p.1 1 1) :=
    (measurable_pi_apply (1 : Fin 2)).comp ((measurable_pi_apply (1 : Fin 3)).comp measurable_fst)
  have hsign : Measurable (fun p : Matrix (Fin 3) (Fin 2) ℝ × Bool ↦ if p.2 then σ else -σ) :=
    Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const measurable_const
  have hc00 : Measurable (fun p : Matrix (Fin 3) (Fin 2) ℝ × Bool ↦
      Real.cos (p.1 0 0) + (if p.2 then σ else -σ) * Real.sin (p.1 0 0)) :=
    (Real.continuous_cos.measurable.comp h00).add
      (hsign.mul (Real.continuous_sin.measurable.comp h00))
  have hc11 : Measurable (fun p : Matrix (Fin 3) (Fin 2) ℝ × Bool ↦ -Real.sin (p.1 1 1)) :=
    (Real.continuous_sin.measurable.comp h11).neg
  dsimp only [Function.uncurry]
  simp only [exampleSGrad_apply]
  by_cases hi0 : i = 0 ∧ j = 0
  · rcases hi0 with ⟨rfl, rfl⟩
    simpa using hc00
  · by_cases hi1 : i = 1 ∧ j = 1
    · rcases hi1 with ⟨rfl, rfl⟩
      simpa using hc11
    · simp [hi0, hi1, measurable_const]

private lemma integral_exampleLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ z, g z ∂exampleLaw = (2 : ℝ)⁻¹ • g true + (2 : ℝ)⁻¹ • g false := by
  have hi1 : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hi2 : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [exampleLaw, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private lemma hasFDerivAt_sin_cos_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e00 e11 : E) (f : E → ℝ)
    (hf : ∀ Y, f Y = Real.sin ⟪e00, Y⟫_ℝ + Real.cos ⟪e11, Y⟫_ℝ) (X g : E)
    (hg : ∀ H, ⟪g, H⟫_ℝ =
      Real.cos ⟪e00, X⟫_ℝ * ⟪e00, H⟫_ℝ - Real.sin ⟪e11, X⟫_ℝ * ⟪e11, H⟫_ℝ) :
    HasFDerivAt f (innerSL ℝ g) X := by
  let f00 : E →L[ℝ] ℝ := innerSL ℝ e00
  let f11 : E →L[ℝ] ℝ := innerSL ℝ e11
  have h00 : HasFDerivAt (fun Y : E ↦ Real.sin ⟪e00, Y⟫_ℝ) (Real.cos ⟪e00, X⟫_ℝ • f00) X := by
    simpa only [f00, coe_innerSL_apply] using (f00.hasFDerivAt (x := X)).sin
  have h11 : HasFDerivAt (fun Y : E ↦ Real.cos ⟪e11, Y⟫_ℝ) ((-Real.sin ⟪e11, X⟫_ℝ) • f11) X := by
    simpa only [f11, coe_innerSL_apply] using (f11.hasFDerivAt (x := X)).cos
  have hf_eq : f = fun Y ↦ Real.sin ⟪e00, Y⟫_ℝ + Real.cos ⟪e11, Y⟫_ℝ := funext hf
  have heq : Real.cos ⟪e00, X⟫_ℝ • f00 + (-Real.sin ⟪e11, X⟫_ℝ) • f11 = innerSL ℝ g := by
    ext H
    simp only [add_apply, smul_apply, f00, f11, coe_innerSL_apply, smul_eq_mul, hg]
    ring
  rw [hf_eq, ← heq]
  exact h00.add h11

/-- Individual `(1 + σ)`-smoothness (Assumption 3(b)) of `exampleObj` and `exampleSGrad σ`. -/
theorem exampleSGrad_isIndividualSmooth {σ : ℝ} (hσ : 0 ≤ σ) :
    IsIndividualSmooth (1 + σ) exampleObj exampleGrad (exampleSGrad σ) := by
  rw [isIndividualSmooth_iff]
  refine ⟨by linarith, fun X ↦ hasFDerivAt_sin_cos_inner basisE00 basisE11 exampleObj
    (fun Y ↦ by rw [exampleObj_apply, inner_basisE00, inner_basisE11]) X (exampleGrad X)
    (fun H ↦ ?_), fun z X Y ↦ ?_⟩
  · rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two, exampleGrad_apply, inner_basisE00, inner_basisE11]
    norm_num
    ring
  · let s : ℝ := if z then σ else -σ
    have hs_abs : |s| = σ := by
      dsimp only [s]; split_ifs <;> simp [abs_of_nonneg hσ]
    have hdiff : exampleSGrad σ X z - exampleSGrad σ Y z =
        ((Real.cos (X 0 0) - Real.cos (Y 0 0)) + s * (Real.sin (X 0 0) - Real.sin (Y 0 0))) •
            basisE00 +
          (-(Real.sin (X 1 1) - Real.sin (Y 1 1))) • basisE11 := by
      dsimp only [exampleSGrad, s, basisE00, basisE11]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul]
      split_ifs <;> ring
    have hcos : |Real.cos (X 0 0) - Real.cos (Y 0 0)| ≤ |X 0 0 - Y 0 0| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_cos.dist_le_mul (X 0 0) (Y 0 0)
    have hsin0 : |Real.sin (X 0 0) - Real.sin (Y 0 0)| ≤ |X 0 0 - Y 0 0| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul (X 0 0) (Y 0 0)
    have hsin1 : |Real.sin (X 1 1) - Real.sin (Y 1 1)| ≤ |X 1 1 - Y 1 1| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul (X 1 1) (Y 1 1)
    have hc00 :
        |(Real.cos (X 0 0) - Real.cos (Y 0 0)) + s * (Real.sin (X 0 0) - Real.sin (Y 0 0))| ≤
          (1 + σ) * |X 0 0 - Y 0 0| := by
      calc |(Real.cos (X 0 0) - Real.cos (Y 0 0)) + s * (Real.sin (X 0 0) - Real.sin (Y 0 0))|
          ≤ |Real.cos (X 0 0) - Real.cos (Y 0 0)| +
              |s| * |Real.sin (X 0 0) - Real.sin (Y 0 0)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ |X 0 0 - Y 0 0| + σ * |X 0 0 - Y 0 0| := by
            rw [hs_abs]; linarith [mul_le_mul_of_nonneg_left hsin0 hσ]
        _ = (1 + σ) * |X 0 0 - Y 0 0| := by ring
    have hc11 : |-(Real.sin (X 1 1) - Real.sin (Y 1 1))| ≤ (1 + σ) * |X 1 1 - Y 1 1| := by
      rw [abs_neg]
      exact hsin1.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))
    have hc00_sq : ((Real.cos (X 0 0) - Real.cos (Y 0 0)) +
        s * (Real.sin (X 0 0) - Real.sin (Y 0 0))) ^ 2 ≤ (1 + σ) ^ 2 * (X 0 0 - Y 0 0) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hc00 2
      rwa [sq_abs, mul_pow, sq_abs] at hsq
    have hc11_sq : (-(Real.sin (X 1 1) - Real.sin (Y 1 1))) ^ 2 ≤
        (1 + σ) ^ 2 * (X 1 1 - Y 1 1) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hc11 2
      rwa [sq_abs, mul_pow, sq_abs] at hsq
    have hnorm_diff : (X 0 0 - Y 0 0) ^ 2 + (X 1 1 - Y 1 1) ^ 2 ≤ ‖X - Y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_three]
      simp only [Fin.sum_univ_two, Matrix.sub_apply]
      nlinarith [sq_nonneg (X 0 1 - Y 0 1), sq_nonneg (X 1 0 - Y 1 0),
        sq_nonneg (X 2 0 - Y 2 0), sq_nonneg (X 2 1 - Y 2 1)]
    have hsq : ‖exampleSGrad σ X z - exampleSGrad σ Y z‖ ^ 2 ≤ ((1 + σ) * ‖X - Y‖) ^ 2 := by
      rw [hdiff, norm_sq_basisE_lc, mul_pow]
      nlinarith [sq_nonneg (1 + σ)]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (by linarith) (norm_nonneg _)))

/-- Unbiasedness and bounded variance $\sigma^2$ (Assumption 2) of `exampleSGrad σ`. -/
theorem exampleSGrad_isUnbiasedBoundedVar {σ : ℝ} (hσ : 0 ≤ σ) :
    IsUnbiasedBoundedVar exampleLaw exampleGrad (exampleSGrad σ) σ := by
  rw [isUnbiasedBoundedVar_iff]
  refine ⟨hσ, fun X ↦ ?_, fun X ↦ ?_⟩
  · rw [integral_exampleLaw]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, exampleSGrad_apply,
      exampleGrad_apply, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> ring
  · rw [integral_exampleLaw]
    have hdiff_true :
        exampleSGrad σ X true - exampleGrad X = (σ * Real.sin (X 0 0)) • basisE00 := by
      ext i j
      simp only [exampleSGrad, exampleGrad, basisE00, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ↓reduceIte]
      ring
    have hdiff_false : exampleSGrad σ X false - exampleGrad X =
        (-(σ * Real.sin (X 0 0))) • basisE00 := by
      ext i j
      simp only [exampleSGrad, exampleGrad, basisE00, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.single_apply, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hdiff_true, hdiff_false, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_basisE00, mul_one, mul_one, sq_abs, abs_neg, sq_abs, smul_eq_mul]
    have hsin_sq : Real.sin (X 0 0) ^ 2 ≤ 1 := by
      simpa only [one_pow, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (X 0 0)) 2
    nlinarith [sq_nonneg σ]

/-- Uniform almost-sure stochastic gradient bound `2 + σ > 0` (Assumption 4) of `exampleSGrad σ`. -/
theorem exampleSGrad_isBoundedStochGrad {σ : ℝ} (hσ : 0 ≤ σ) :
    IsBoundedStochGrad exampleLaw (exampleSGrad σ) (2 + σ) := by
  rw [isBoundedStochGrad_iff]
  refine ⟨by linarith, Filter.Eventually.of_forall fun z X ↦ ?_⟩
  change ‖(Real.cos (X 0 0) + (if z then σ else -σ) * Real.sin (X 0 0)) • basisE00 +
    (-Real.sin (X 1 1)) • basisE11‖ ≤ 2 + σ
  have h1 := norm_add_le
    ((Real.cos (X 0 0) + (if z then σ else -σ) * Real.sin (X 0 0)) • basisE00)
    ((-Real.sin (X 1 1)) • basisE11)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_basisE00, norm_basisE11,
    mul_one, mul_one, abs_neg] at h1
  have hsign : |if z then σ else -σ| = σ := by split_ifs <;> simp [abs_of_nonneg hσ]
  have h00 : |Real.cos (X 0 0) + (if z then σ else -σ) * Real.sin (X 0 0)| ≤ 1 + σ := by
    calc |Real.cos (X 0 0) + (if z then σ else -σ) * Real.sin (X 0 0)|
        ≤ |Real.cos (X 0 0)| + |if z then σ else -σ| * |Real.sin (X 0 0)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ 1 + σ * 1 := by
          rw [hsign]
          linarith [Real.abs_cos_le_one (X 0 0),
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (X 0 0)) hσ]
      _ = 1 + σ := by ring
  exact h1.trans ((add_le_add h00 (Real.abs_sin_le_one (X 1 1))).trans_eq (by ring))

/-- Average `1`-smoothness (Assumption 3(a)) of `exampleObj` and `exampleGrad`. -/
theorem exampleObj_hasLipschitzGrad : TauCeti.HasLipschitzGrad 1 exampleObj exampleGrad := by
  have hs := exampleSGrad_isIndividualSmooth (σ := 0) le_rfl
  rw [add_zero] at hs
  exact hs.hasLipschitzGrad (measurable_exampleSGrad 0)
    (exampleSGrad_isUnbiasedBoundedVar le_rfl) (exampleSGrad_isBoundedStochGrad le_rfl)

/-- Canonical `polarOrth` on $3 \times 2$ matrices satisfies `(P1)`–`(P3)`. -/
theorem examplePolarOrth_isPolarOrth :
    IsPolarOrth (polarOrth : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ) :=
  isPolarOrth_polarOrth (by decide) (by decide)

/-- The coordinate sequence `exampleXi` is i.i.d. with marginal `exampleLaw` under `exampleProb T`.
-/
theorem exampleProb_isIIDSampleSeq {T : ℕ} (hT : 1 ≤ T) :
    IsIIDSampleSeq (exampleProb T) exampleLaw exampleXi := by
  have : IsProbabilityMeasure (exampleProb T) := isProbabilityMeasure_exampleProb hT
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Icc 1 T)) :=
    isProbabilityMeasure_uniformOfFinset_Icc hT
  have hm : ∀ t, 1 ≤ t → Measurable (exampleXi t) := fun t _ ↦
    (measurable_pi_apply (t - 1)).comp measurable_fst
  have hfst : (exampleProb T).map Prod.fst = Measure.infinitePi (fun _ : ℕ ↦ exampleLaw) := by
    rw [exampleProb, Measure.map_fst_prod]
    simp
  have hmap_k : ∀ k : ℕ, (exampleProb T).map (fun ω ↦ ω.1 k) = exampleLaw := fun k ↦ by
    rw [show (fun ω : (ℕ → Bool) × ℕ ↦ ω.1 k) = (fun f : ℕ → Bool ↦ f k) ∘ Prod.fst by rfl,
      ← Measure.map_map (measurable_pi_apply k) measurable_fst, hfst]
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ exampleLaw) k
  have hind : iIndepFun (fun k : ℕ ↦ exampleXi (k + 1)) (exampleProb T) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ hm (k + 1) (Nat.succ_le_succ k.zero_le))]
    have hfun : (fun ω (k : ℕ) ↦ exampleXi (k + 1) ω) = Prod.fst := rfl
    have hmap_eq : ∀ k : ℕ, (exampleProb T).map (fun ω ↦ exampleXi (k + 1) ω) = exampleLaw :=
      fun k ↦ hmap_k k
    simp only [hfun, hfst, hmap_eq]
  refine ⟨hm, hind, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact hmap_k k

/-- Measurability of `exampleR`. -/
theorem measurable_exampleR : Measurable exampleR := measurable_snd

/-- Marginal distribution of `exampleR` under `exampleProb T` is `uniformOfFinset (Icc 1 T)`. -/
theorem exampleProb_R_law {T : ℕ} (hT : 1 ≤ T) :
    Measure.map exampleR (exampleProb T) = Measure.uniformOfFinset (Icc 1 T) := by
  have : IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ exampleLaw)) := inferInstance
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Icc 1 T)) :=
    isProbabilityMeasure_uniformOfFinset_Icc hT
  rw [exampleProb]
  change Measure.map Prod.snd _ = _
  rw [Measure.map_snd_prod]
  simp

/-- Independence of `exampleR` from the sample filtration `sampleFiltration exampleXi _ T`. -/
theorem exampleProb_R_indep {T : ℕ} (hT : 1 ≤ T)
    (hIID : IsIIDSampleSeq (exampleProb T) exampleLaw exampleXi) :
    Indep (MeasurableSpace.comap exampleR inferInstance)
      (sampleFiltration exampleXi hIID.measurable T) (exampleProb T) := by
  have : IsProbabilityMeasure (exampleProb T) := isProbabilityMeasure_exampleProb hT
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Icc 1 T)) :=
    isProbabilityMeasure_uniformOfFinset_Icc hT
  have hprod : IndepFun Prod.snd Prod.fst (exampleProb T) :=
    (indepFun_prod measurable_id measurable_id).symm
  rw [IndepFun_iff_Indep] at hprod
  have hF_le : (sampleFiltration exampleXi hIID.measurable T :
      MeasurableSpace ((ℕ → Bool) × ℕ)) ≤
      MeasurableSpace.comap Prod.fst inferInstance := by
    rw [sampleFiltration_apply]
    refine iSup₂_le fun k _ ↦ ?_
    exact @Measurable.comap_le ((ℕ → Bool) × ℕ) Bool
      (MeasurableSpace.comap Prod.fst inferInstance) inferInstance
      (exampleXi (k + 1))
      ((measurable_pi_apply k).comp (comap_measurable Prod.fst))
  exact indep_of_indep_of_le hprod le_rfl hF_le

/-! ### 3. Joint Intended-Domain Theorem Instantiations -/

/-- End-to-end instantiation of Theorem 14 (averaged gradient norm) on the non-convex
$3 \times 2$ problem for all $\sigma \ge 0$, $\theta > 0$, and $T \ge 1$. -/
theorem instantiated_optMuonA_convergence {σ θ : ℝ} {T : ℕ} (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖exampleGrad (optMuonAX (exampleSGrad σ) polarOrth θ exampleX1 exampleXi t ω)‖
        ∂exampleProb T ≤
      optMuonACA1 2 1 θ (2 + σ) (exampleObj exampleX1 - (-2)) *
          Real.log (Real.exp 1 + T) ^ 2 / (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonACA2 2 1 θ (2 + σ) (exampleObj exampleX1 - (-2)) * σ ^ (1 / 2 : ℝ) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 4 : ℝ) := by
  have := isProbabilityMeasure_exampleProb hT
  exact optMuonA_convergence θ hθ exampleObj_isLowerBounded exampleObj_hasLipschitzGrad
    examplePolarOrth_isPolarOrth exampleX1 (measurable_exampleSGrad σ)
    (exampleSGrad_isUnbiasedBoundedVar hσ) (exampleSGrad_isBoundedStochGrad hσ)
    (exampleProb_isIIDSampleSeq hT) hT

/-- End-to-end instantiation of Theorem 14 (independent uniform output iterate $X_R$)
on the non-convex $3 \times 2$ problem for all $\sigma \ge 0$, $\theta > 0$, and $T \ge 1$. -/
theorem instantiated_optMuonA_uniform_output {σ θ : ℝ} {T : ℕ} (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hT : 1 ≤ T) :
    ∫ ω, ‖exampleGrad (optMuonAX (exampleSGrad σ) polarOrth θ exampleX1 exampleXi
        (exampleR ω) ω)‖ ∂exampleProb T ≤
      optMuonACA1 2 1 θ (2 + σ) (exampleObj exampleX1 - (-2)) *
          Real.log (Real.exp 1 + T) ^ 2 / (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonACA2 2 1 θ (2 + σ) (exampleObj exampleX1 - (-2)) * σ ^ (1 / 2 : ℝ) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 4 : ℝ) := by
  have := isProbabilityMeasure_exampleProb hT
  have hIID := exampleProb_isIIDSampleSeq hT
  exact optMuonA_convergence_uniform_output θ hθ exampleObj_isLowerBounded
    exampleObj_hasLipschitzGrad examplePolarOrth_isPolarOrth exampleX1
    (measurable_exampleSGrad σ) (exampleSGrad_isUnbiasedBoundedVar hσ)
    (exampleSGrad_isBoundedStochGrad hσ) hIID hT measurable_exampleR (exampleProb_R_law hT)
    (exampleProb_R_indep hT hIID)

/-- End-to-end instantiation of Theorem 23 (averaged gradient norm) on the non-convex
$3 \times 2$ problem for all $\sigma \ge 0$, $\theta > 0$, and $T \ge 1$. -/
theorem instantiated_optMuonI_convergence {σ θ : ℝ} {T : ℕ} (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖exampleGrad (optMuonIX (exampleSGrad σ) polarOrth θ exampleX1 exampleXi t ω)‖
        ∂exampleProb T ≤
      optMuonICA1 2 (1 + σ) θ (2 + σ) (exampleObj exampleX1 - (-2)) *
          Real.log (Real.exp 1 + T) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonICA2 2 (1 + σ) θ (2 + σ) (exampleObj exampleX1 - (-2)) * σ ^ (1 / 3 : ℝ) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 3 : ℝ) := by
  have := isProbabilityMeasure_exampleProb hT
  exact optMuonI_convergence hθ exampleObj_isLowerBounded (exampleSGrad_isIndividualSmooth hσ)
    (exampleSGrad_isUnbiasedBoundedVar hσ) (exampleSGrad_isBoundedStochGrad hσ)
    examplePolarOrth_isPolarOrth exampleX1 (measurable_exampleSGrad σ)
    (exampleProb_isIIDSampleSeq hT) hT

/-- End-to-end instantiation of Theorem 23 (independent uniform output iterate $X_R$)
on the non-convex $3 \times 2$ problem for all $\sigma \ge 0$, $\theta > 0$, and $T \ge 1$. -/
theorem instantiated_optMuonI_uniform_output {σ θ : ℝ} {T : ℕ} (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hT : 1 ≤ T) :
    ∫ ω, ‖exampleGrad (optMuonIX (exampleSGrad σ) polarOrth θ exampleX1 exampleXi
        (exampleR ω) ω)‖ ∂exampleProb T ≤
      optMuonICA1 2 (1 + σ) θ (2 + σ) (exampleObj exampleX1 - (-2)) *
          Real.log (Real.exp 1 + T) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonICA2 2 (1 + σ) θ (2 + σ) (exampleObj exampleX1 - (-2)) * σ ^ (1 / 3 : ℝ) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 3 : ℝ) := by
  have := isProbabilityMeasure_exampleProb hT
  have hIID := exampleProb_isIIDSampleSeq hT
  exact optMuonI_convergence_uniform_output hθ exampleObj_isLowerBounded
    (exampleSGrad_isIndividualSmooth hσ) (exampleSGrad_isUnbiasedBoundedVar hσ)
    (exampleSGrad_isBoundedStochGrad hσ) examplePolarOrth_isPolarOrth exampleX1
    (measurable_exampleSGrad σ) hIID hT measurable_exampleR (exampleProb_R_law hT)
    (exampleProb_R_indep hT hIID)

/-- Zero-noise optimality check ($\sigma = 0$): both OptMuon-A and OptMuon-I reduce cleanly to
their deterministic $\tilde{\mathcal{O}}(T^{-1/2})$ rates without retuning. -/
theorem instantiated_zero_noise_rate {θ : ℝ} {T : ℕ} (hθ : 0 < θ) (hT : 1 ≤ T) :
    (∫ ω, ‖exampleGrad (optMuonAX (exampleSGrad 0) polarOrth θ exampleX1 exampleXi
        (exampleR ω) ω)‖ ∂exampleProb T ≤
      optMuonACA1 2 1 θ 2 (exampleObj exampleX1 - (-2)) *
        Real.log (Real.exp 1 + T) ^ 2 / (T : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∫ ω, ‖exampleGrad (optMuonIX (exampleSGrad 0) polarOrth θ exampleX1 exampleXi
        (exampleR ω) ω)‖ ∂exampleProb T ≤
      optMuonICA1 2 1 θ 2 (exampleObj exampleX1 - (-2)) *
        Real.log (Real.exp 1 + T) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
  have hA := instantiated_optMuonA_uniform_output (σ := 0) le_rfl hθ hT
  have hI := instantiated_optMuonI_uniform_output (σ := 0) le_rfl hθ hT
  have hr2 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have hr3 : (0 : ℝ) ^ (1 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  simp only [add_zero, hr2, hr3, mul_zero, zero_mul, zero_div] at hA hI
  exact ⟨hA, hI⟩

/-- Noisy stochastic regime check ($\sigma = 1 > 0$, $\theta = 1 / 10$): concrete joint
instantiation of both OptMuon-A ($\tilde{\mathcal{O}}(T^{-1/2} + T^{-1/4})$) and OptMuon-I
($\tilde{\mathcal{O}}(T^{-1/2} + T^{-1/3})$). -/
theorem instantiated_noisy_regime {T : ℕ} (hT : 1 ≤ T) :
    (∫ ω, ‖exampleGrad (optMuonAX (exampleSGrad 1) polarOrth (1 / 10) exampleX1 exampleXi
        (exampleR ω) ω)‖ ∂exampleProb T ≤
      optMuonACA1 2 1 (1 / 10) 3 (exampleObj exampleX1 - (-2)) *
          Real.log (Real.exp 1 + T) ^ 2 / (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonACA2 2 1 (1 / 10) 3 (exampleObj exampleX1 - (-2)) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 4 : ℝ)) ∧
    (∫ ω, ‖exampleGrad (optMuonIX (exampleSGrad 1) polarOrth (1 / 10) exampleX1 exampleXi
        (exampleR ω) ω)‖ ∂exampleProb T ≤
      optMuonICA1 2 2 (1 / 10) 3 (exampleObj exampleX1 - (-2)) *
          Real.log (Real.exp 1 + T) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonICA2 2 2 (1 / 10) 3 (exampleObj exampleX1 - (-2)) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 3 : ℝ)) := by
  have hA := instantiated_optMuonA_uniform_output (σ := 1) (θ := (1 / 10 : ℝ)) zero_le_one
    (by norm_num) hT
  have hI := instantiated_optMuonI_uniform_output (σ := 1) (θ := (1 / 10 : ℝ)) zero_le_one
    (by norm_num) hT
  rw [show (2 + 1 : ℝ) = 3 by norm_num, Real.one_rpow, mul_one] at hA
  rw [show (1 + 1 : ℝ) = 2 by norm_num, show (2 + 1 : ℝ) = 3 by norm_num,
    Real.one_rpow, mul_one] at hI
  exact ⟨hA, hI⟩

end Papers.arxiv_2606_08783
