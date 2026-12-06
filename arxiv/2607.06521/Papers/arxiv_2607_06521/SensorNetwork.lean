module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Spencer, Kaiyan Shi, Emil T.
   Khabiboulline, Gorjan Alagic, Alexey V. Gorshkov, "Differentially private quantum sensor
   networks", arXiv:2607.06521 (v1), https://arxiv.org/abs/2607.06521. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Entangled Quantum Sensor Networks, Heisenberg Scaling, and Robust Phase Estimation

This module formalizes Section 1.1 (`main.tex:72-92`, Definition 1) and Section 2.1
(`main.tex:124-258`, Algorithm 1) of Spencer, Shi, Khabiboulline, Alagic, and Gorshkov,
*Differentially private quantum sensor networks* (`arXiv:2607.06521v1`).

## Main declarations

- `Papers.arxiv_2607_06521.avgQuery`, `Papers.arxiv_2607_06521.subsetAvgQuery`: network-wide and
  subset-restricted average parameter queries $q(\boldsymbol{\theta}) = \frac{1}{n}\sum_i \theta_i$
  and $q_S(\boldsymbol{\theta}) = \frac{1}{|S|}\sum_{i \in S} \theta_i$.
- `Papers.arxiv_2607_06521.ScalingRegime`, `Papers.arxiv_2607_06521.HasMseScaling`,
  `Papers.arxiv_2607_06521.OptimalityConditions`: MSE scaling regimes (standard quantum limit
  $\alpha = 1$, intermediate $1 < \alpha < 2$, Heisenberg limit $\alpha = 2$) and the three
  optimality criteria (correctness, locality, and $(\varepsilon, \delta)$-privacy).
- `Papers.arxiv_2607_06521.ghzState`, `Papers.arxiv_2607_06521.isNormalizedState_ghzState`:
  the $n$-qubit GHZ state $\frac{1}{\sqrt{2}}(|0\rangle^{\otimes n} + |1\rangle^{\otimes n})$ and
  its unit-norm proof for $n > 0$.
- `Papers.arxiv_2607_06521.sensingHamiltonian`, `Papers.arxiv_2607_06521.sensingUnitary`,
  `Papers.arxiv_2607_06521.sensingUnitary_ghzState`: the parameter-encoding Pauli-$Z$ sensing
  Hamiltonian $H = \frac{1}{2}\sum_i \theta_i \sigma_i^z$, its unitary time evolution $U(t)$, and
  phase imprinting onto the GHZ state.
- `Papers.arxiv_2607_06521.parityOp`,
  `Papers.arxiv_2607_06521.expectationValue_parityOp_evolvedGHZ`,
  `Papers.arxiv_2607_06521.variance_parityOp_evolvedGHZ`: the global parity observable
  $P = \bigotimes_{i=1}^n \sigma_i^x$, its expectation value $\cos(ntq)$, and its quantum
  variance $\sin^2(ntq)$.
- `Papers.arxiv_2607_06521.phaseEstOfParity`, `Papers.arxiv_2607_06521.sensingPhaseVariance`,
  `Papers.arxiv_2607_06521.multiShotPhaseVariance`,
  `Papers.arxiv_2607_06521.quantumParityEstimatorMeasure`: arccos phase inversion, $M$-shot
  quantum parity estimator law, and Heisenberg variance $\mathrm{Var}[Q] = 1 / (M n^2 t^2)$.
- `Papers.arxiv_2607_06521.rpeStageTime`, `Papers.arxiv_2607_06521.rpeLinearSchedule`,
  `Papers.arxiv_2607_06521.rpeTotalTime`, `Papers.arxiv_2607_06521.rpeProbX0`,
  `Papers.arxiv_2607_06521.rpeProbY0`, `Papers.arxiv_2607_06521.rpeStageEstimator`,
  `Papers.arxiv_2607_06521.rpeStageEstimatorModTwoPi`: bit-by-bit robust phase estimation
  schedule, $\sigma^x$/$\sigma^y$ outcome probabilities, and exact two-argument arctangent phase
  recovery on $(-\pi, \pi]$ and $[0, 2\pi)$.

## Source correspondence

- `main.tex`:
  - Definition 1 (`main.tex:75-92`): `ScalingRegime`, `IsScalingExponentFor`,
    `HasMseScaling`, `OptimalityConditions`, `exists_optimalityConditions`
  - Section 2.1 (`main.tex:147-168`): `avgQuery`, `subsetAvgQuery`, `ghzState`,
    `isNormalizedState_ghzState`, `sensingHamiltonian`, `sensingHamiltonian_eq_diagBasisOp`,
    `sensingUnitary`, `sensingUnitary_ghzState`
  - Section 2.1 Eqs. (13)–(22) and Algorithm 1 (`main.tex:169-223`): `parityOp`,
    `parityOp_ket`, `parityOp_comp_self`, `expectationValue_parityOp_evolvedGHZ`,
    `variance_parityOp_evolvedGHZ`, `phaseEstOfParity`, `phaseEstOfParity_cos`,
    `sampleParityMean`, `protocolEstimator`, `quantumParityEstimatorMeasure`,
    `quantumParityEstimatorMeasure_one`, `sensingPhaseVariance`,
    `sensingPhaseVariance_eq_inv_sq`, `multiShotPhaseVariance`, `multiShotPhaseVariance_eq_inv_sq`
  - Section 2.1 Eq. (25) and stage estimators (`main.tex:227-258`): `rpeStageMultiplier`,
    `rpeStageTime`, `rpeLinearSchedule`, `rpeTotalTime`, `rpeProbX0`, `rpeProbX1`, `rpeProbY0`,
    `rpeProbY1`, `rpeStageEstimator`, `rpeStageEstimator_exact_Ioc`, `rpeStageEstimatorModTwoPi`,
    `rpeStageEstimatorModTwoPi_mem_Ico`, `rpeStageEstimatorModTwoPi_exact_Ico`

## Formalization notes

See `README.md#formalization-notes` for formalization notes on `arXiv:2607.06521v1` (Sections
2.2, 3, and 4.3); Section 1 and Section 2.1 formalized in this module require no adjustments.
-/

public section

namespace Papers.arxiv_2607_06521

open scoped InnerProductSpace Matrix

section AverageQueries

/-- The network-wide average parameter query $q(\boldsymbol{\theta}) = \frac{1}{n}\sum_{i=1}^n
\theta_i$ on $n$ sensor parameters $\boldsymbol{\theta} \in \mathbb{R}^n$. -/
@[expose] noncomputable def avgQuery {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  (∑ i, θ i) / (n : ℝ)

lemma avgQuery_def {n : ℕ} (θ : Fin n → ℝ) :
    avgQuery θ = (∑ i, θ i) / (n : ℝ) :=
  rfl

/-- Multiplying the network-wide average query by $n$ recovers the parameter sum
$\sum_{i=1}^n \theta_i$ for all $n \in \mathbb{N}$. -/
lemma natCast_mul_avgQuery {n : ℕ} (θ : Fin n → ℝ) :
    (n : ℝ) * avgQuery θ = ∑ i, θ i := by
  by_cases hn : n = 0
  · subst hn; simp [avgQuery_def]
  · rw [avgQuery_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- When $n > 0$, the average of a constant parameter profile $\theta_i = c$ equals $c$. -/
lemma avgQuery_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    avgQuery (fun _ : Fin n ↦ c) = c := by
  rw [avgQuery_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- The subset-restricted average query $q_S(\boldsymbol{\theta}) = \frac{1}{|S|}\sum_{i \in S}
\theta_i$ over a finite subset $S \subseteq \{1, \dots, n\}$ of sensor nodes. -/
@[expose] noncomputable def subsetAvgQuery {n : ℕ} (S : Finset (Fin n)) (θ : Fin n → ℝ) : ℝ :=
  (∑ i ∈ S, θ i) / (S.card : ℝ)

lemma subsetAvgQuery_def {n : ℕ} (S : Finset (Fin n)) (θ : Fin n → ℝ) :
    subsetAvgQuery S θ = (∑ i ∈ S, θ i) / (S.card : ℝ) :=
  rfl

/-- Taking $S = \mathrm{univ}$ in `subsetAvgQuery` recovers the network-wide `avgQuery`. -/
@[simp]
lemma subsetAvgQuery_univ {n : ℕ} (θ : Fin n → ℝ) :
    subsetAvgQuery Finset.univ θ = avgQuery θ := by
  simp [subsetAvgQuery_def, avgQuery_def]

/-- Over a nonempty subset $S$, the subset average of a constant profile $\theta_i = c$ equals
$c$. -/
lemma subsetAvgQuery_const {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) (c : ℝ) :
    subsetAvgQuery S (fun _ : Fin n ↦ c) = c := by
  rw [subsetAvgQuery_def, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))]

end AverageQueries

section OptimalityCriteria

/-- The three mean-squared error scaling regimes $\varepsilon_{\mathrm{MSE}} = O(n^{-\alpha})$ in
quantum parameter estimation: standard quantum limit ($\alpha = 1$), intermediate
($1 < \alpha < 2$), and Heisenberg limit ($\alpha = 2$). -/
inductive ScalingRegime : Type
  | standardQuantumLimit
  | intermediate
  | heisenbergLimit
  deriving DecidableEq, Repr

/-- Predicate characterizing when a real exponent $\alpha$ falls into a given `ScalingRegime`. -/
def IsScalingExponentFor (r : ScalingRegime) (α : ℝ) : Prop :=
  match r with
  | .standardQuantumLimit => α = 1
  | .intermediate => 1 < α ∧ α < 2
  | .heisenbergLimit => α = 2

@[simp]
lemma isScalingExponentFor_standardQuantumLimit (α : ℝ) :
    IsScalingExponentFor .standardQuantumLimit α ↔ α = 1 :=
  Iff.rfl

@[simp]
lemma isScalingExponentFor_intermediate (α : ℝ) :
    IsScalingExponentFor .intermediate α ↔ 1 < α ∧ α < 2 :=
  Iff.rfl

@[simp]
lemma isScalingExponentFor_heisenbergLimit (α : ℝ) :
    IsScalingExponentFor .heisenbergLimit α ↔ α = 2 :=
  Iff.rfl

/-- Every exponent $\alpha \in [1, 2]$ belongs to a unique `ScalingRegime`. -/
theorem existsUnique_scalingRegime_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) :
    ∃! r : ScalingRegime, IsScalingExponentFor r α := by
  rcases eq_or_lt_of_le hα.1 with rfl | h1
  · refine ⟨.standardQuantumLimit, rfl, fun r hr ↦ ?_⟩
    cases r with
    | standardQuantumLimit => rfl
    | intermediate => simp at hr
    | heisenbergLimit => simp at hr
  · rcases eq_or_lt_of_le hα.2 with rfl | h2
    · refine ⟨.heisenbergLimit, rfl, fun r hr ↦ ?_⟩
      cases r with
      | standardQuantumLimit => simp at hr
      | intermediate => simp at hr
      | heisenbergLimit => rfl
    · refine ⟨.intermediate, ⟨h1, h2⟩, fun r hr ↦ ?_⟩
      cases r with
      | standardQuantumLimit => simp at hr; linarith
      | intermediate => rfl
      | heisenbergLimit => simp at hr; linarith

/-- Asymptotic power-law scaling $\varepsilon_{\mathrm{MSE}}(n) = O(n^{-\alpha})$ for a
non-negative MSE sequence $\mathrm{mse} : \mathbb{N} \to \mathbb{R}$. -/
@[expose] def HasMseScaling (mse : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 ≤ mse n ∧ mse n ≤ C / (n : ℝ) ^ α

/-- A sequence of the form $C / n^\alpha$ with $C > 0$ satisfies `HasMseScaling` at exponent
$\alpha$. -/
theorem hasMseScaling_const_div {C : ℝ} (hC : 0 < C) (α : ℝ) :
    HasMseScaling (fun n : ℕ ↦ C / (n : ℝ) ^ α) α := by
  refine ⟨C, hC, 1, fun n hn ↦ ⟨?_, le_rfl⟩⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  exact div_nonneg hC.le (Real.rpow_pos_of_pos hnPos α).le

/-- Monotonicity of `HasMseScaling` in the exponent: faster decay $\alpha_2 \ge \alpha_1$ implies
$O(n^{-\alpha_1})$ scaling. -/
theorem hasMseScaling_mono {mse : ℕ → ℝ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (hmse : HasMseScaling mse α₂) : HasMseScaling mse α₁ := by
  rcases hmse with ⟨C, hC, N₀, hbound⟩
  refine ⟨C, hC, max N₀ 1, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) hn
  have hrpow : (n : ℝ) ^ α₁ ≤ (n : ℝ) ^ α₂ := Real.rpow_le_rpow_of_exponent_le hn1 hα
  have hpos₁ : 0 < (n : ℝ) ^ α₁ := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hn1) α₁
  refine ⟨(hbound n hnN₀).1, le_trans (hbound n hnN₀).2 ?_⟩
  exact div_le_div_of_nonneg_left hC.le hpos₁ hrpow

/-- The sum of two MSE sequences scaling as $O(n^{-\alpha_1})$ and $O(n^{-\alpha_2})$ scales as
$O(n^{-\min(\alpha_1, \alpha_2)})$. -/
theorem hasMseScaling_add {mse₁ mse₂ : ℕ → ℝ} {α₁ α₂ : ℝ}
    (h₁ : HasMseScaling mse₁ α₁) (h₂ : HasMseScaling mse₂ α₂) :
    HasMseScaling (fun n ↦ mse₁ n + mse₂ n) (min α₁ α₂) := by
  rcases hasMseScaling_mono (min_le_left α₁ α₂) h₁ with ⟨C₁, hC₁, N₁, hb₁⟩
  rcases hasMseScaling_mono (min_le_right α₁ α₂) h₂ with ⟨C₂, hC₂, N₂, hb₂⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ := hb₁ n (le_trans (le_max_left _ _) hn)
  have hn₂ := hb₂ n (le_trans (le_max_right _ _) hn)
  refine ⟨add_nonneg hn₁.1 hn₂.1, ?_⟩
  rw [add_div]
  exact add_le_add hn₁.2 hn₂.2

/-- Optimality criteria for a differentially private quantum sensing protocol:
1. Honest-setting MSE achieves Heisenberg scaling $\varepsilon_{\mathrm{MSE}} = O(n^{-2})$;
2. The mechanism is locally implementable (`isLocal = true`) without a trusted curator;
3. The privacy budget satisfies $\varepsilon(n) = O(1)$ and $0 \le \delta(n) \le 1$. -/
structure OptimalityConditions (mse : ℕ → ℝ) (isLocal : Bool) (eps delta : ℕ → ℝ) : Prop where
  /-- Honest-setting mean-squared error achieves Heisenberg scaling $O(1/n^2)$. -/
  heisenbergCorrectness : HasMseScaling mse 2
  /-- The noise mechanism is implemented locally at each sensor node. -/
  localImplementation : isLocal = true
  /-- The privacy loss $\varepsilon(n)$ remains bounded by a constant $O(1)$ as $n$ grows. -/
  constantPrivacyBudget : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 ≤ eps n ∧ eps n ≤ C
  /-- Each failure probability $\delta(n)$ lies in $[0, 1]$. -/
  validDelta : ∀ n, 0 ≤ delta n ∧ delta n ≤ 1

/-- Non-vacuity witness showing that `OptimalityConditions` is jointly satisfied for
Heisenberg-scaled MSE sequences with local implementation and constant $(\varepsilon, \delta)$
budgets. -/
theorem exists_optimalityConditions {c ε δ : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    OptimalityConditions (fun n : ℕ ↦ c / (n : ℝ) ^ (2 : ℝ)) true (fun _ ↦ ε) (fun _ ↦ δ) where
  heisenbergCorrectness := hasMseScaling_const_div hc 2
  localImplementation := rfl
  constantPrivacyBudget := ⟨ε + 1, by linarith, 0, fun _ _ ↦ ⟨hε, by linarith⟩⟩
  validDelta := fun _ ↦ ⟨hδ0, hδ1⟩

end OptimalityCriteria

section GHZStateAndEvolution

/-- The $n$-qubit Greenberger–Horne–Zeilinger (GHZ) state
$|\psi_0\rangle = \frac{1}{\sqrt{2}}(|0\rangle^{\otimes n} + |1\rangle^{\otimes n})$ in
`QuantumInformation.QubitSpace n`. -/
@[expose] noncomputable def ghzState (n : ℕ) : QuantumInformation.QubitSpace n :=
  ((1 / √2 : ℝ) : ℂ) •
    (QuantumInformation.ket (fun _ ↦ false) + QuantumInformation.ket (fun _ ↦ true))

lemma ghzState_def (n : ℕ) :
    ghzState n = ((1 / √2 : ℝ) : ℂ) •
      (QuantumInformation.ket (fun _ ↦ false) + QuantumInformation.ket (fun _ ↦ true)) :=
  rfl

private lemma allFalse_ne_allTrue {n : ℕ} (hn : 0 < n) :
    (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp at h0

/-- For $n > 0$, the complex inner product $\langle \mathrm{GHZ}_n, \mathrm{GHZ}_n \rangle$
equals $1$. -/
lemma inner_ghzState_self {n : ℕ} (hn : 0 < n) :
    ⟪ghzState n, ghzState n⟫_ℂ = 1 := by
  have hne := allFalse_ne_allTrue hn
  rw [ghzState_def, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right, QuantumInformation.inner_ket_self, QuantumInformation.inner_ket_self,
    QuantumInformation.inner_ket_of_ne hne, QuantumInformation.inner_ket_of_ne hne.symm]
  simp only [Complex.conj_ofReal, add_zero, zero_add]
  have hsq : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hreal : (1 / √2 : ℝ) * ((1 / √2 : ℝ) * ((1 : ℝ) + 1)) = 1 := by
    calc
      (1 / √2 : ℝ) * ((1 / √2 : ℝ) * ((1 : ℝ) + 1))
        = ((1 / √2 : ℝ) * (1 / √2 : ℝ)) * 2 := by ring
      _ = (1 / 2 : ℝ) * 2 := by rw [hsq]
      _ = 1 := by norm_num
  exact_mod_cast hreal

/-- For every $n > 0$, `ghzState n` is a normalized quantum state. -/
theorem isNormalizedState_ghzState {n : ℕ} (hn : 0 < n) :
    QuantumInformation.IsNormalizedState (ghzState n) :=
  (QuantumInformation.isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ) _).mpr
    (inner_ghzState_self hn)

/-- The parameter-encoding Pauli-$Z$ sensing Hamiltonian
$H(\boldsymbol{\theta}) = \frac{1}{2}\sum_{i=1}^n \theta_i \sigma_i^z$ on
`QuantumInformation.QubitSpace n`. -/
noncomputable def sensingHamiltonian {n : ℕ} (θ : Fin n → ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ∑ i, ((θ i / 2 : ℝ) : ℂ) • QuantumInformation.pauliZOp i

/-- Representation of `sensingHamiltonian θ` as a diagonal computational-basis operator with
eigenvalue $\sum_{i=1}^n \frac{\theta_i}{2}\,\mathrm{bitSpin}(x_i)$ on $|x\rangle$. -/
theorem sensingHamiltonian_eq_diagBasisOp {n : ℕ} (θ : Fin n → ℝ) :
    sensingHamiltonian θ =
      QuantumInformation.diagBasisOp
        (fun x ↦ ∑ i, (θ i / 2) * QuantumInformation.bitSpin (x i)) := by
  ext ψ x
  simp [sensingHamiltonian, Finset.sum_mul, mul_assoc]

/-- The sensing Hamiltonian $H(\boldsymbol{\theta})$ is Hermitian (symmetric) on
`QuantumInformation.QubitSpace n`. -/
lemma isSymmetric_sensingHamiltonian {n : ℕ} (θ : Fin n → ℝ) :
    (sensingHamiltonian θ).IsSymmetric := by
  rw [sensingHamiltonian_eq_diagBasisOp]
  exact QuantumInformation.isSymmetric_diagBasisOp _

/-- The unitary time-evolution operator $U(t) = \exp(-it H(\boldsymbol{\theta}))$ generated by
the parameter-encoding Pauli-$Z$ sensing Hamiltonian for evolution time $t \in \mathbb{R}$. -/
@[expose] noncomputable def sensingUnitary {n : ℕ} (t : ℝ) (θ : Fin n → ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦
    Complex.exp (-Complex.I * (t : ℂ) *
      ((∑ i, (θ i / 2) * QuantumInformation.bitSpin (x i) : ℝ) : ℂ)) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

@[simp]
lemma sensingUnitary_apply {n : ℕ} (t : ℝ) (θ : Fin n → ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (sensingUnitary t θ ψ).ofLp x =
      Complex.exp (-Complex.I * (t : ℂ) *
        ((∑ i, (θ i / 2) * QuantumInformation.bitSpin (x i) : ℝ) : ℂ)) * ψ.ofLp x :=
  rfl

/-- Action of `sensingUnitary t θ` on a computational basis ket $|x\rangle$. -/
lemma sensingUnitary_ket {n : ℕ} (t : ℝ) (θ : Fin n → ℝ) (x : Fin n → Bool) :
    sensingUnitary t θ (QuantumInformation.ket x) =
      Complex.exp (-Complex.I * (t : ℂ) *
        ((∑ i, (θ i / 2) * QuantumInformation.bitSpin (x i) : ℝ) : ℂ)) •
        QuantumInformation.ket x := by
  ext y
  by_cases hy : y = x <;> simp [hy]

/-- Time evolution under `sensingUnitary` preserves the Hilbert-space norm of every state. -/
@[simp]
lemma norm_sensingUnitary {n : ℕ} (t : ℝ) (θ : Fin n → ℝ)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖sensingUnitary t θ ψ‖ = ‖ψ‖ := by
  have hsq : ‖sensingUnitary t θ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, sensingUnitary_apply, norm_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) *
        ((∑ i, (θ i / 2) * QuantumInformation.bitSpin (x i) : ℝ) : ℂ))‖ = 1 := by
      have harg : -Complex.I * (t : ℂ) *
          ((∑ i, (θ i / 2) * QuantumInformation.bitSpin (x i) : ℝ) : ℂ) =
          ((-(t * ∑ i, (θ i / 2) * QuantumInformation.bitSpin (x i)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  nlinarith [norm_nonneg (sensingUnitary t θ ψ), norm_nonneg ψ]

/-- Unitary evolution under `sensingUnitary` preserves normalized quantum states. -/
lemma isNormalizedState_sensingUnitary {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ)
    (t : ℝ) (θ : Fin n → ℝ) :
    QuantumInformation.IsNormalizedState (sensingUnitary t θ ψ) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_sensingUnitary, hψ.norm_eq_one]

/-- Unitary evolution of the $n$-qubit GHZ state imprints the network average
$q(\boldsymbol{\theta})$ as a relative phase:
$U(t)|\psi_0\rangle = \frac{1}{\sqrt{2}}(e^{-intq/2}|0\rangle^{\otimes n} +
e^{intq/2}|1\rangle^{\otimes n})$. -/
theorem sensingUnitary_ghzState {n : ℕ} (t : ℝ) (θ : Fin n → ℝ) :
    sensingUnitary t θ (ghzState n) =
      ((1 / √2 : ℝ) : ℂ) •
        (Complex.exp (-Complex.I * (((n : ℝ) * t * avgQuery θ : ℝ) : ℂ) / 2) •
            QuantumInformation.ket (fun _ ↦ false) +
          Complex.exp (Complex.I * (((n : ℝ) * t * avgQuery θ : ℝ) : ℂ) / 2) •
            QuantumInformation.ket (fun _ ↦ true)) := by
  have hsum : (n : ℝ) * avgQuery θ = ∑ i, θ i := natCast_mul_avgQuery θ
  have hfalse : -Complex.I * (t : ℂ) *
      ((∑ i, (θ i / 2) * QuantumInformation.bitSpin false : ℝ) : ℂ) =
      -Complex.I * (((n : ℝ) * t * avgQuery θ : ℝ) : ℂ) / 2 := by
    have h1 : (∑ i, (θ i / 2) * QuantumInformation.bitSpin false) =
        ((n : ℝ) * avgQuery θ) / 2 := by
      simp [← Finset.sum_div, hsum]
    rw [h1]
    push_cast
    ring
  have htrue : -Complex.I * (t : ℂ) *
      ((∑ i, (θ i / 2) * QuantumInformation.bitSpin true : ℝ) : ℂ) =
      Complex.I * (((n : ℝ) * t * avgQuery θ : ℝ) : ℂ) / 2 := by
    have h1 : (∑ i, (θ i / 2) * QuantumInformation.bitSpin true) =
        -((n : ℝ) * avgQuery θ) / 2 := by
      simp [← Finset.sum_div, hsum, neg_div]
    rw [h1]
    push_cast
    ring
  rw [ghzState_def, map_smul, map_add, sensingUnitary_ket, sensingUnitary_ket, hfalse, htrue]

/-- Single-qubit Pauli-$Z$ time evolution unitary $U_\theta = e^{-i\theta t \sigma^z / 2}$
(`main.tex:165,1223`). -/
@[expose] noncomputable def singleQubitZEvolution (t θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ) / 2),
    Complex.exp (Complex.I * (θ : ℂ) * (t : ℂ) / 2)]

lemma singleQubitZEvolution_def (t θ : ℝ) :
    singleQubitZEvolution t θ =
      Matrix.diagonal ![Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ) / 2),
        Complex.exp (Complex.I * (θ : ℂ) * (t : ℂ) / 2)] :=
  rfl

/-- `singleQubitZEvolution t θ` is unitary: $U_\theta^\dagger U_\theta = I_2$. -/
lemma singleQubitZEvolution_conjTranspose_mul_self (t θ : ℝ) :
    (singleQubitZEvolution t θ)ᴴ * singleQubitZEvolution t θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [singleQubitZEvolution, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, map_zero, mul_zero, zero_mul, add_zero, zero_add,
      Matrix.one_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  · rw [show (starRingEnd ℂ) (-Complex.I * (θ : ℂ) * (t : ℂ) / 2) +
        -Complex.I * (θ : ℂ) * (t : ℂ) / 2 = 0 by
      simp [Complex.conj_ofReal, Complex.conj_ofNat]; ring, Complex.exp_zero]
  · rw [show (starRingEnd ℂ) (Complex.I * (θ : ℂ) * (t : ℂ) / 2) +
        Complex.I * (θ : ℂ) * (t : ℂ) / 2 = 0 by
      simp [Complex.conj_ofReal, Complex.conj_ofNat]; ring, Complex.exp_zero]

end GHZStateAndEvolution

section ParityMeasurement

/-- The global parity observable $P = \bigotimes_{i=1}^n \sigma_i^x$ flipping every qubit in
the computational basis. -/
def parityOp (n : ℕ) : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (List.finRange n).foldr (fun i acc ↦ QuantumInformation.pauliXOp i ∘ₗ acc) LinearMap.id

private def flipOnList {n : ℕ} (l : List (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun j ↦ if j ∈ l then !(x j) else x j

private lemma parityOp_foldr_apply {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    ((l.foldr (fun i acc ↦ QuantumInformation.pauliXOp i ∘ₗ acc) LinearMap.id) ψ).ofLp x =
      ψ.ofLp (flipOnList l x) := by
  induction l generalizing ψ x with
  | nil =>
    rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldr_cons, LinearMap.comp_apply, QuantumInformation.pauliXOp_apply]
    rw [ih hl.2]
    refine congrArg ψ.ofLp (funext fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji
      simp [flipOnList, hl.1]
    · simp [flipOnList, QuantumInformation.bitFlip_ne x hji, hji]

/-- Coordinate action of the global parity observable $P = \bigotimes_{i=1}^n \sigma_i^x$:
$(P\psi)(x) = \psi(\neg x_1, \dots, \neg x_n)$. -/
@[simp]
lemma parityOp_apply (n : ℕ) (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (parityOp n ψ).ofLp x = ψ.ofLp (fun i ↦ !(x i)) := by
  rw [parityOp, parityOp_foldr_apply (List.finRange n) (List.nodup_finRange n)]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  simp [flipOnList]

/-- Action of the global parity operator $P$ on a computational basis ket:
$P|x\rangle = |\neg x\rangle$. -/
lemma parityOp_ket {n : ℕ} (x : Fin n → Bool) :
    parityOp n (QuantumInformation.ket x) = QuantumInformation.ket (fun i ↦ !(x i)) := by
  ext y
  simp only [parityOp_apply, QuantumInformation.ket_apply]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [Bool.not_eq_eq_eq_not] at hi
    exact hi
  · intro h
    subst h
    funext i
    simp

/-- The global parity operator is an involution: $P \circ P = \mathrm{id}$. -/
@[simp]
lemma parityOp_comp_self (n : ℕ) : parityOp n ∘ₗ parityOp n = LinearMap.id := by
  ext ψ x
  simp

private def bitNotPerm (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun x := fun i ↦ !(x i)
  invFun x := fun i ↦ !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- The global parity operator $P = \bigotimes_{i=1}^n \sigma_i^x$ is Hermitian (symmetric). -/
lemma isSymmetric_parityOp (n : ℕ) : (parityOp n).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, parityOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitNotPerm n) (fun _ ↦ by simp) fun x _ ↦ by
    simp [bitNotPerm]

/-- Expectation value of the global parity observable $P = \bigotimes_{i=1}^n \sigma_i^x$ in the
evolved GHZ state $U(t)|\psi_0\rangle$:
$\langle P \rangle = \langle \psi_f | P | \psi_f \rangle = \cos(n t q(\boldsymbol{\theta}))$. -/
theorem expectationValue_parityOp_evolvedGHZ {n : ℕ} (hn : 0 < n) (t : ℝ) (θ : Fin n → ℝ) :
    QuantumInformation.expectationValue (parityOp n) (sensingUnitary t θ (ghzState n)) =
      Real.cos ((n : ℝ) * t * avgQuery θ) := by
  set α : ℝ := (n : ℝ) * t * avgQuery θ
  set c : ℂ := ((1 / √2 : ℝ) : ℂ)
  set eMinus : ℂ := Complex.exp (-Complex.I * (α : ℂ) / 2)
  set ePlus : ℂ := Complex.exp (Complex.I * (α : ℂ) / 2)
  have hne := allFalse_ne_allTrue hn
  have hψf : sensingUnitary t θ (ghzState n) =
      c • (eMinus • QuantumInformation.ket (fun _ ↦ false) +
        ePlus • QuantumInformation.ket (fun _ ↦ true)) :=
    sensingUnitary_ghzState t θ
  have hPψf : parityOp n (sensingUnitary t θ (ghzState n)) =
      c • (eMinus • QuantumInformation.ket (fun _ ↦ true) +
        ePlus • QuantumInformation.ket (fun _ ↦ false)) := by
    rw [hψf, map_smul, map_add, map_smul, map_smul, parityOp_ket, parityOp_ket]
    simp
  have hinner :
      ⟪sensingUnitary t θ (ghzState n), parityOp n (sensingUnitary t θ (ghzState n))⟫_ℂ =
        (Real.cos α : ℂ) := by
    rw [hPψf, hψf, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      QuantumInformation.inner_ket_self, QuantumInformation.inner_ket_self,
      QuantumInformation.inner_ket_of_ne hne, QuantumInformation.inner_ket_of_ne hne.symm]
    simp only [mul_zero, add_zero, zero_add, mul_one]
    have hconjMinus : starRingEnd ℂ eMinus = ePlus := by
      simp only [eMinus, ePlus, ← Complex.exp_conj, map_div₀, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
      ring_nf
    have hconjPlus : starRingEnd ℂ ePlus = eMinus := by
      simp only [eMinus, ePlus, ← Complex.exp_conj, map_div₀, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    rw [hconjMinus, hconjPlus]
    have hexp1 : ePlus * ePlus = Complex.exp ((α : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hexp2 : eMinus * eMinus = Complex.exp (-(α : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hcos : (Real.cos α : ℂ) =
        (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
    rw [hexp1, hexp2, hcos]
    have hc : starRingEnd ℂ c * c = (1 / 2 : ℂ) := by
      have hreal : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      have hcomplex : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul, hreal, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat]
      simpa only [c, Complex.conj_ofReal] using hcomplex
    calc
      starRingEnd ℂ c * (c * (Complex.exp ((α : ℂ) * Complex.I) +
          Complex.exp (-(α : ℂ) * Complex.I)))
        = (starRingEnd ℂ c * c) *
            (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I)) := by ring
      _ = (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I)) / 2 := by
            rw [hc]; ring
  rw [QuantumInformation.expectationValue_apply, hinner, Complex.ofReal_re]

/-- Quantum variance of the global parity observable $P$ in the evolved GHZ state
$U(t)|\psi_0\rangle$:
$\mathrm{Var}[P] = \langle P^2 \rangle - \langle P \rangle^2 =
\sin^2(n t q(\boldsymbol{\theta}))$. -/
theorem variance_parityOp_evolvedGHZ {n : ℕ} (hn : 0 < n) (t : ℝ) (θ : Fin n → ℝ) :
    QuantumInformation.variance (parityOp n) (sensingUnitary t θ (ghzState n)) =
      Real.sin ((n : ℝ) * t * avgQuery θ) ^ 2 := by
  have hnorm : QuantumInformation.IsNormalizedState (sensingUnitary t θ (ghzState n)) :=
    isNormalizedState_sensingUnitary (isNormalizedState_ghzState hn) t θ
  rw [hnorm.variance_eq_expectationValue_comp_self_sub_sq (isSymmetric_parityOp n),
    parityOp_comp_self, hnorm.expectationValue_id, expectationValue_parityOp_evolvedGHZ hn t θ,
    Real.sin_sq]

end ParityMeasurement

section PhaseEstimationAndHeisenbergScaling

/-- Function estimator $Q = \frac{1}{n t}\arccos(\langle P \rangle_{\mathrm{est}})$ inverting
the parity expectation value $\langle P \rangle = \cos(n t q)$. -/
@[expose] noncomputable def phaseEstOfParity (n : ℕ) (t pEst : ℝ) : ℝ :=
  Real.arccos pEst / ((n : ℝ) * t)

lemma phaseEstOfParity_def (n : ℕ) (t pEst : ℝ) :
    phaseEstOfParity n t pEst = Real.arccos pEst / ((n : ℝ) * t) :=
  rfl

/-- Exact recovery of $q$ from `phaseEstOfParity` when $0 < n$, $t \ne 0$, and the accumulated
phase $n t q$ lies in the principal interval $[0, \pi]$. -/
theorem phaseEstOfParity_cos {n : ℕ} (hn : 0 < n) {t q : ℝ} (ht : t ≠ 0)
    (h0 : 0 ≤ (n : ℝ) * t * q) (hpi : (n : ℝ) * t * q ≤ Real.pi) :
    phaseEstOfParity n t (Real.cos ((n : ℝ) * t * q)) = q := by
  rw [phaseEstOfParity_def, Real.arccos_cos h0 hpi,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') ht)]

/-- Empirical parity expectation $\langle P \rangle_{\mathrm{est}} = \frac{1}{M}\sum_{m=1}^M p_m$
over $M$ repeated protocol runs. -/
noncomputable def sampleParityMean {M : ℕ} (p : Fin M → ℝ) : ℝ :=
  (∑ m, p m) / (M : ℝ)

/-- Full $M$-shot standard entangled sensing protocol estimator
$Q = \frac{1}{n t}\arccos\left(\frac{1}{M}\sum_{m=1}^M p_m\right)$. -/
noncomputable def protocolEstimator {n M : ℕ} (t : ℝ) (p : Fin M → ℝ) : ℝ :=
  phaseEstOfParity n t (sampleParityMean p)

/-- For $n > 0$ and $t > 0$, `phaseEstOfParity n t pEst` lies in $[0, \pi / (n t)]$ for every
$p_{\mathrm{est}} \in \mathbb{R}$. -/
theorem phaseEstOfParity_mem_Icc {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (pEst : ℝ) :
    phaseEstOfParity n t pEst ∈ Set.Icc 0 (Real.pi / ((n : ℝ) * t)) := by
  have hnt : 0 < (n : ℝ) * t := mul_pos (Nat.cast_pos.mpr hn) ht
  rw [phaseEstOfParity_def, Set.mem_Icc]
  exact ⟨div_nonneg (Real.arccos_nonneg pEst) hnt.le,
    div_le_div_of_nonneg_right (Real.arccos_le_pi pEst) hnt.le⟩

/-- For $n > 0$ and $t > 0$, the $M$-shot `protocolEstimator` always takes values in
$[0, \pi / (n t)]$. -/
theorem protocolEstimator_mem_Icc {n M : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (p : Fin M → ℝ) :
    protocolEstimator (n := n) t p ∈ Set.Icc 0 (Real.pi / ((n : ℝ) * t)) :=
  phaseEstOfParity_mem_Icc hn ht (sampleParityMean p)

/-- `protocolEstimator (n := n) t` is continuous on `Fin M → ℝ`. -/
lemma continuous_protocolEstimator (n M : ℕ) (t : ℝ) :
    Continuous (protocolEstimator (n := n) (M := M) t) := by
  unfold protocolEstimator phaseEstOfParity sampleParityMean
  fun_prop

/-- Theoretical parity expectation model $\langle P \rangle(q) = \cos(n t q)$ as a function of
the target average parameter $q$. -/
noncomputable def parityExpectationModel (n : ℕ) (t q : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * t * q)

/-- Sensitivity derivative $\frac{\partial \langle P \rangle}{\partial q} = -n t \sin(n t q)$. -/
lemma deriv_parityExpectationModel (n : ℕ) (t q : ℝ) :
    deriv (parityExpectationModel n t) q = -((n : ℝ) * t * Real.sin ((n : ℝ) * t * q)) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * t * x) ((n : ℝ) * t) q := by
    simpa using (hasDerivAt_id q).const_mul ((n : ℝ) * t)
  have hcos : HasDerivAt (parityExpectationModel n t)
      (-Real.sin ((n : ℝ) * t * q) * ((n : ℝ) * t)) q :=
    (Real.hasDerivAt_cos ((n : ℝ) * t * q)).comp q hlin
  rw [hcos.deriv]
  ring

/-- Single-shot error-propagation variance
$\mathrm{Var}[Q] = \mathrm{Var}[P] / (\partial \langle P \rangle / \partial q)^2$. -/
noncomputable def sensingPhaseVariance (n : ℕ) (t q : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * t * q) ^ 2 / deriv (parityExpectationModel n t) q ^ 2

/-- Single-shot Heisenberg variance $\mathrm{Var}[Q] = \frac{1}{n^2 t^2}$ whenever
$\sin(n t q) \ne 0$ (which implies $n > 0$ and $t \ne 0$). -/
theorem sensingPhaseVariance_eq_inv_sq {n : ℕ} {t q : ℝ}
    (hsin : Real.sin ((n : ℝ) * t * q) ≠ 0) :
    sensingPhaseVariance n t q = 1 / ((n : ℝ) ^ 2 * t ^ 2) := by
  rw [sensingPhaseVariance, deriv_parityExpectationModel]
  have hsq : (-((n : ℝ) * t * Real.sin ((n : ℝ) * t * q))) ^ 2 =
      Real.sin ((n : ℝ) * t * q) ^ 2 * ((n : ℝ) ^ 2 * t ^ 2) := by
    ring
  rw [hsq, ← div_div, div_self (pow_ne_zero 2 hsin)]

/-- $M$-shot error-propagation variance $\mathrm{Var}_M[Q] = \mathrm{Var}[Q] / M$. -/
noncomputable def multiShotPhaseVariance (n M : ℕ) (t q : ℝ) : ℝ :=
  sensingPhaseVariance n t q / (M : ℝ)

/-- $M$-shot Heisenberg scaling $\mathrm{Var}_M[Q] = \frac{1}{M n^2 t^2}$ whenever
$\sin(n t q) \ne 0$. -/
theorem multiShotPhaseVariance_eq_inv_sq {n M : ℕ} {t q : ℝ}
    (hsin : Real.sin ((n : ℝ) * t * q) ≠ 0) :
    multiShotPhaseVariance n M t q = 1 / ((M : ℝ) * (n : ℝ) ^ 2 * t ^ 2) := by
  rw [multiShotPhaseVariance, sensingPhaseVariance_eq_inv_sq hsin, div_div]
  ring

/-- The $M$-shot Heisenberg variance envelope $n \mapsto 1 / (M n^2 t^2)$ satisfies
`HasMseScaling` at the Heisenberg exponent $\alpha = 2$. -/
theorem hasMseScaling_heisenbergEnvelope {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : t ≠ 0) :
    HasMseScaling (fun n : ℕ ↦ 1 / ((M : ℝ) * (n : ℝ) ^ 2 * t ^ 2)) 2 := by
  have hpos : 0 < (M : ℝ) * t ^ 2 :=
    mul_pos (Nat.cast_pos.mpr hM) (sq_pos_of_ne_zero ht)
  have heq : (fun n : ℕ ↦ 1 / ((M : ℝ) * (n : ℝ) ^ 2 * t ^ 2)) =
      (fun n : ℕ ↦ (1 / ((M : ℝ) * t ^ 2)) / (n : ℝ) ^ (2 : ℝ)) := by
    funext n
    rw [Real.rpow_two, div_div]
    ring
  rw [heq]
  exact hasMseScaling_const_div (one_div_pos.mpr hpos) 2

end PhaseEstimationAndHeisenbergScaling

section RobustPhaseEstimation

/-- Stage evolution multiplier $M_j = 2^{j - 1}$ in bit-by-bit robust phase estimation for
stage $j \ge 1$. -/
def rpeStageMultiplier (j : ℕ) : ℕ :=
  2 ^ (j - 1)

/-- Single-copy interrogation time $t_j = M_j \, \delta t = 2^{j - 1} \delta t$ at stage $j$. -/
noncomputable def rpeStageTime (j : ℕ) (dt : ℝ) : ℝ :=
  (rpeStageMultiplier j : ℝ) * dt

/-- Linear shot-schedule profile $x_j = \frac{3}{\log_2 C}(K - j) + x_K$ used to determine
the per-stage measurement repetitions $\nu_j = \lfloor x_j \rceil$. -/
noncomputable def rpeLinearSchedule (C xK : ℝ) (K j : ℕ) : ℝ :=
  (3 / Real.logb 2 C) * ((K : ℝ) - (j : ℝ)) + xK

/-- At the final stage $j = K$, the linear shot schedule evaluates to $x_K$. -/
@[simp]
lemma rpeLinearSchedule_self (C xK : ℝ) (K : ℕ) :
    rpeLinearSchedule C xK K K = xK := by
  simp [rpeLinearSchedule]

/-- Total interrogation time $t = 2 \sum_{j=1}^K \nu_j M_j \delta t$ across all $K$ stages of
bit-by-bit robust phase estimation. -/
noncomputable def rpeTotalTime (K : ℕ) (nu : ℕ → ℕ) (dt : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.Icc 1 K, (nu j : ℝ) * rpeStageTime j dt

/-- Probability $p^{(x)}(0) = \frac{1 + \cos \varphi}{2}$ of obtaining outcome $0$ ($+1$) under
a $\sigma^x$ measurement on the post-evolution state
$\frac{1}{\sqrt{2}}(|0\rangle + e^{i\varphi}|1\rangle)$. -/
@[expose] noncomputable def rpeProbX0 (φ : ℝ) : ℝ :=
  (1 + Real.cos φ) / 2

lemma rpeProbX0_def (φ : ℝ) : rpeProbX0 φ = (1 + Real.cos φ) / 2 := rfl

/-- Probability $p^{(x)}(1) = 1 - p^{(x)}(0)$ of obtaining outcome $1$ ($-1$) under a $\sigma^x$
measurement. -/
@[expose] noncomputable def rpeProbX1 (φ : ℝ) : ℝ :=
  1 - rpeProbX0 φ

lemma rpeProbX1_def (φ : ℝ) : rpeProbX1 φ = 1 - rpeProbX0 φ := rfl

/-- Probability $p^{(y)}(0) = \frac{1 + \sin \varphi}{2}$ of obtaining outcome $0$ ($+1$) under
a $\sigma^y$ measurement on the post-evolution state
$\frac{1}{\sqrt{2}}(|0\rangle + e^{i\varphi}|1\rangle)$. -/
noncomputable def rpeProbY0 (φ : ℝ) : ℝ :=
  (1 + Real.sin φ) / 2

/-- Probability $p^{(y)}(1) = 1 - p^{(y)}(0)$ of obtaining outcome $1$ ($-1$) under a $\sigma^y$
measurement. -/
noncomputable def rpeProbY1 (φ : ℝ) : ℝ :=
  1 - rpeProbY0 φ

/-- The $\sigma^x$ outcome probabilities sum to $1$: $p^{(x)}(0) + p^{(x)}(1) = 1$. -/
@[simp]
lemma rpeProbX0_add_rpeProbX1 (φ : ℝ) : rpeProbX0 φ + rpeProbX1 φ = 1 :=
  add_sub_cancel _ _

/-- The $\sigma^y$ outcome probabilities sum to $1$: $p^{(y)}(0) + p^{(y)}(1) = 1$. -/
@[simp]
lemma rpeProbY0_add_rpeProbY1 (φ : ℝ) : rpeProbY0 φ + rpeProbY1 φ = 1 :=
  add_sub_cancel _ _

/-- Closed form $p^{(x)}(1) = \frac{1 - \cos \varphi}{2}$. -/
lemma rpeProbX1_eq (φ : ℝ) : rpeProbX1 φ = (1 - Real.cos φ) / 2 := by
  rw [rpeProbX1, rpeProbX0]
  ring

/-- Closed form $p^{(y)}(1) = \frac{1 - \sin \varphi}{2}$. -/
lemma rpeProbY1_eq (φ : ℝ) : rpeProbY1 φ = (1 - Real.sin φ) / 2 := by
  rw [rpeProbY1, rpeProbY0]
  ring

/-- Every $\sigma^x$ outcome probability $p^{(x)}(0)$ lies in $[0, 1]$. -/
lemma rpeProbX0_mem_Icc (φ : ℝ) : rpeProbX0 φ ∈ Set.Icc 0 1 := by
  rw [rpeProbX0, Set.mem_Icc]
  constructor <;> linarith [Real.neg_one_le_cos φ, Real.cos_le_one φ]

/-- Every $\sigma^y$ outcome probability $p^{(y)}(0)$ lies in $[0, 1]$. -/
lemma rpeProbY0_mem_Icc (φ : ℝ) : rpeProbY0 φ ∈ Set.Icc 0 1 := by
  rw [rpeProbY0, Set.mem_Icc]
  constructor <;> linarith [Real.neg_one_le_sin φ, Real.sin_le_one φ]

/-- Two-argument arctangent stage phase estimator
$\tilde{\varphi} = \mathrm{arctan2}(2 f_0^{(y)} - 1,\, 2 f_0^{(x)} - 1) \in (-\pi, \pi]$
reconstructing the accumulated stage phase $\varphi = M_j n q \delta t$ from empirical
$\sigma^x$ and $\sigma^y$ outcome frequencies. -/
noncomputable def rpeStageEstimator (fX0 fY0 : ℝ) : ℝ :=
  Real.arctan2 (2 * fY0 - 1) (2 * fX0 - 1)

/-- In the infinite-shot limit $f_0^{(x)} = p^{(x)}(0)$, $f_0^{(y)} = p^{(y)}(0)$,
`rpeStageEstimator` exactly recovers every phase $\varphi \in (-\pi, \pi]$. -/
theorem rpeStageEstimator_exact_Ioc {φ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    rpeStageEstimator (rpeProbX0 φ) (rpeProbY0 φ) = φ := by
  have hx : 2 * rpeProbX0 φ - 1 = Real.cos φ := by
    rw [rpeProbX0]
    ring
  have hy : 2 * rpeProbY0 φ - 1 = Real.sin φ := by
    rw [rpeProbY0]
    ring
  rw [rpeStageEstimator, hx, hy, Real.arctan2_sin_cos hφ]

/-- Exact phase recovery on the open interval $(-\pi, \pi)$. -/
theorem rpeStageEstimator_exact_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) :
    rpeStageEstimator (rpeProbX0 φ) (rpeProbY0 φ) = φ :=
  rpeStageEstimator_exact_Ioc ⟨hφ.1, hφ.2.le⟩

/-- Exact phase recovery on the closed upper half-interval $[0, \pi]$. -/
theorem rpeStageEstimator_exact_Icc_zero_pi {φ : ℝ} (hφ : φ ∈ Set.Icc 0 Real.pi) :
    rpeStageEstimator (rpeProbX0 φ) (rpeProbY0 φ) = φ :=
  rpeStageEstimator_exact_Ioc ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_pos) hφ.1, hφ.2⟩

/-- Two-argument arctangent stage phase estimator wrapped into $[0, 2\pi)$ (`main.tex:256`):
equals `rpeStageEstimator fX0 fY0` when nonnegative and adds $2\pi$ when negative. -/
noncomputable def rpeStageEstimatorModTwoPi (fX0 fY0 : ℝ) : ℝ :=
  if 0 ≤ rpeStageEstimator fX0 fY0 then rpeStageEstimator fX0 fY0
  else rpeStageEstimator fX0 fY0 + 2 * Real.pi

/-- Every output of `rpeStageEstimatorModTwoPi` lies in $[0, 2\pi)$ (`main.tex:256`). -/
theorem rpeStageEstimatorModTwoPi_mem_Ico (fX0 fY0 : ℝ) :
    rpeStageEstimatorModTwoPi fX0 fY0 ∈ Set.Ico 0 (2 * Real.pi) := by
  have hmem := Real.arctan2_mem_Ioc (2 * fY0 - 1) (2 * fX0 - 1)
  rw [← rpeStageEstimator] at hmem
  rw [rpeStageEstimatorModTwoPi]
  split_ifs with h0
  · exact ⟨h0, by linarith [hmem.2, Real.pi_pos]⟩
  · exact ⟨by linarith [hmem.1, Real.pi_pos], by linarith⟩

/-- In the infinite-shot limit $f_0^{(x)} = p^{(x)}(0)$, $f_0^{(y)} = p^{(y)}(0)$,
`rpeStageEstimatorModTwoPi` exactly recovers every stage phase $\varphi \in [0, 2\pi)$
(`main.tex:256`). -/
theorem rpeStageEstimatorModTwoPi_exact_Ico {φ : ℝ} (hφ : φ ∈ Set.Ico 0 (2 * Real.pi)) :
    rpeStageEstimatorModTwoPi (rpeProbX0 φ) (rpeProbY0 φ) = φ := by
  by_cases hle : φ ≤ Real.pi
  · have hex := rpeStageEstimator_exact_Icc_zero_pi ⟨hφ.1, hle⟩
    simp [rpeStageEstimatorModTwoPi, hex, hφ.1]
  · push Not at hle
    set ψ : ℝ := φ - 2 * Real.pi
    have hψ_Ioc : ψ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [hle], by linarith [hφ.2, Real.pi_pos]⟩
    have hψ_neg : ¬ (0 ≤ ψ) := not_le.mpr (by linarith [hφ.2])
    have hx : rpeProbX0 φ = rpeProbX0 ψ := by
      rw [rpeProbX0, rpeProbX0, show φ = ψ + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hy : rpeProbY0 φ = rpeProbY0 ψ := by
      rw [rpeProbY0, rpeProbY0, show φ = ψ + 2 * Real.pi by ring, Real.sin_add_two_pi]
    rw [hx, hy, rpeStageEstimatorModTwoPi, rpeStageEstimator_exact_Ioc hψ_Ioc]
    simp only [hψ_neg, ↓reduceIte, ψ]
    ring

end RobustPhaseEstimation

section FiniteShotParityMeasure

open MeasureTheory
open scoped BigOperators ENNReal

/-- Single-shot parity eigenvalue $+1$ (`true`) or $-1$ (`false`) mapping a binary parity bit to
its $\pm 1$ observable outcome (`main.tex` lines 180–183). -/
def parityOutcomeVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Single-shot Born-rule parity outcome measure on `Bool` for accumulated phase $\varphi = n t q$,
assigning probability $(1 + \cos \varphi) / 2$ to `true` ($+1$) and $(1 - \cos \varphi) / 2$ to
`false` ($-1$). -/
noncomputable def singleShotParityBoolMeasure (φ : ℝ) : Measure Bool :=
  ENNReal.ofReal (rpeProbX0 φ) • Measure.dirac true +
    ENNReal.ofReal (rpeProbX1 φ) • Measure.dirac false

/-- For every $\varphi \in \mathbb{R}$, `singleShotParityBoolMeasure φ` is a probability measure. -/
instance isProbabilityMeasure_singleShotParityBoolMeasure (φ : ℝ) :
    IsProbabilityMeasure (singleShotParityBoolMeasure φ) := by
  refine ⟨?_⟩
  have hp0 := rpeProbX0_mem_Icc φ
  have hp1 : 0 ≤ rpeProbX1 φ := by rw [rpeProbX1]; linarith [hp0.2]
  simp only [singleShotParityBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add hp0.1 hp1, rpeProbX0_add_rpeProbX1, ENNReal.ofReal_one]

/-- `singleShotParityBoolMeasure` depends measurably on the accumulated phase $\varphi$. -/
lemma measurable_singleShotParityBoolMeasure : Measurable singleShotParityBoolMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun E _ ↦ ?_
  classical
  have h0 : Measurable rpeProbX0 := by unfold rpeProbX0; fun_prop
  have h1 : Measurable rpeProbX1 := by unfold rpeProbX1 rpeProbX0; fun_prop
  have heq : (fun φ ↦ singleShotParityBoolMeasure φ E) = fun φ ↦
      ENNReal.ofReal (rpeProbX0 φ) * (if true ∈ E then 1 else 0) +
        ENNReal.ofReal (rpeProbX1 φ) * (if false ∈ E then 1 else 0) := by
    funext φ
    simp [singleShotParityBoolMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator]
  rw [heq]
  exact ((ENNReal.measurable_ofReal.comp h0).mul measurable_const).add
    ((ENNReal.measurable_ofReal.comp h1).mul measurable_const)

/-- $M$-shot quantum parity estimator law on $\mathbb{R}$ pushed forward through `protocolEstimator`
from $M$ independent parity shots at target average $q$ (`main.tex` Algorithm 1, lines 189–223). -/
@[expose] noncomputable def quantumParityEstimatorMeasure (n M : ℕ) (t q : ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin M ↦
    singleShotParityBoolMeasure ((n : ℝ) * t * q)).map
    (fun b : Fin M → Bool ↦ protocolEstimator (n := n) t (fun m ↦ parityOutcomeVal (b m)))

lemma quantumParityEstimatorMeasure_def (n M : ℕ) (t q : ℝ) :
    quantumParityEstimatorMeasure n M t q =
      (Measure.pi fun _ : Fin M ↦
        singleShotParityBoolMeasure ((n : ℝ) * t * q)).map
        (fun b : Fin M → Bool ↦ protocolEstimator (n := n) t (fun m ↦ parityOutcomeVal (b m))) :=
  rfl

/-- `quantumParityEstimatorMeasure n M t q` is a probability measure for all $n, M, t, q$. -/
instance isProbabilityMeasure_quantumParityEstimatorMeasure (n M : ℕ) (t q : ℝ) :
    IsProbabilityMeasure (quantumParityEstimatorMeasure n M t q) := by
  rw [quantumParityEstimatorMeasure]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
    inferInstance

/-- `quantumParityEstimatorMeasure n M t` is a measurable Markov kernel in $q \in \mathbb{R}$. -/
theorem measurable_quantumParityEstimatorMeasure (n M : ℕ) (t : ℝ) :
    Measurable (quantumParityEstimatorMeasure n M t) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  let g : (Fin M → Bool) → ℝ :=
    fun b ↦ protocolEstimator (n := n) t (fun m ↦ parityOutcomeVal (b m))
  let S_E : Finset (Fin M → Bool) := by classical exact Finset.univ.filter fun b ↦ g b ∈ E
  have hpre : g ⁻¹' E = ⋃ b ∈ S_E, ({b} : Set (Fin M → Bool)) := by
    ext b; simp [S_E]
  have heq : (fun q ↦ quantumParityEstimatorMeasure n M t q E) = fun q ↦
      ∑ b ∈ S_E, ∏ _m : Fin M,
        singleShotParityBoolMeasure ((n : ℝ) * t * q) {b _m} := by
    funext q
    rw [quantumParityEstimatorMeasure, Measure.map_apply (measurable_of_finite g) hE, hpre,
      measure_biUnion_finset
        (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ MeasurableSet.of_discrete)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsing : ({b} : Set (Fin M → Bool)) = Set.univ.pi fun m ↦ ({b m} : Set Bool) := by
      ext x; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
  rw [heq]
  refine Finset.measurable_sum S_E fun b _ ↦ Finset.measurable_prod Finset.univ fun m _ ↦ ?_
  exact (Measure.measurable_coe MeasurableSet.of_discrete).comp
    (measurable_singleShotParityBoolMeasure.comp (by fun_prop))

/-- Closed-form single-shot ($M = 1$) estimator distribution: outputs $0$ with probability
`rpeProbX0 (n * t * q)` and $\pi / (n t)$ with probability `rpeProbX1 (n * t * q)`. -/
theorem quantumParityEstimatorMeasure_one (n : ℕ) (t q : ℝ) :
    quantumParityEstimatorMeasure n 1 t q =
      ENNReal.ofReal (rpeProbX0 ((n : ℝ) * t * q)) • Measure.dirac 0 +
        ENNReal.ofReal (rpeProbX1 ((n : ℝ) * t * q)) • Measure.dirac (Real.pi / ((n : ℝ) * t)) := by
  classical
  ext E hE
  let g : (Fin 1 → Bool) → ℝ :=
    fun b ↦ protocolEstimator (n := n) t (fun m ↦ parityOutcomeVal (b m))
  have hg_t : g (fun _ ↦ true) = 0 := by
    simp [g, protocolEstimator, phaseEstOfParity, sampleParityMean, parityOutcomeVal]
  have hg_f : g (fun _ ↦ false) = Real.pi / ((n : ℝ) * t) := by
    simp [g, protocolEstimator, phaseEstOfParity, sampleParityMean, parityOutcomeVal]
  have hm_t : singleShotParityBoolMeasure ((n : ℝ) * t * q) {true} =
      ENNReal.ofReal (rpeProbX0 ((n : ℝ) * t * q)) := by
    simp [singleShotParityBoolMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hm_f : singleShotParityBoolMeasure ((n : ℝ) * t * q) {false} =
      ENNReal.ofReal (rpeProbX1 ((n : ℝ) * t * q)) := by
    simp [singleShotParityBoolMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hx : x 0 = true
    · left; ext i; rw [Fin.eq_zero i, hx]
    · right; ext i; rw [Fin.eq_zero i]; simpa using hx
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
    simpa using congrFun h 0
  have hpre : g ⁻¹' E =
      ⋃ x ∈ (Finset.univ.filter fun b ↦ g b ∈ E), ({x} : Set (Fin 1 → Bool)) := by
    ext x; simp
  rw [quantumParityEstimatorMeasure, Measure.map_apply (measurable_of_finite g) hE, hpre,
    measure_biUnion_finset (fun b₁ _ b₂ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    huniv, Finset.filter_insert, Finset.filter_singleton,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE, hg_t, hg_f]
  by_cases ht : (0 : ℝ) ∈ E <;> by_cases hf : Real.pi / ((n : ℝ) * t) ∈ E <;>
    simp [ht, hf, hne, hm_t, hm_f, Set.indicator]

end FiniteShotParityMeasure

end Papers.arxiv_2607_06521
