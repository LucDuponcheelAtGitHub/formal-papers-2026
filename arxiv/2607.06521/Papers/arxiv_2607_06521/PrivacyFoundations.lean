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

public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism
import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Classical and Quantum Differential Privacy Foundations for Quantum Sensor Networks

This module formalizes Section 2.2 (`main.tex:262-406`), Section 2.3 (`main.tex:407-480`),
and Section 2.4 (`main.tex:481-640`) of Daniel J. Spencer, Kaiyan Shi, Emil T. Khabiboulline,
Gorjan Alagic, and Alexey V. Gorshkov, *Differentially private quantum sensor networks*,
`arXiv:2607.06521v1`:

1. **Classical differential privacy (Section 2.2)**:
   - Global and local $\varepsilon$-differential privacy (`IsClassicalGlobalDP`,
     `IsClassicalLocalDP`, Definitions 2, 3, and 4, `main.tex:267-293`), with the $n = 1$
     equivalence bridging single-individual local privacy and global privacy.
   - Additive error with failure probability $\zeta$ (`HasAdditiveError`,
     Definition 5, `main.tex:301-307`).
   - Counting queries (`countingQueryFrac`, Definition 6, `main.tex:313-318`) and the
     randomized response mechanism (`randomizedResponseMeasure`,
     Definition 7, `main.tex:322-332`), with probability normalization,
     $\varepsilon$-local differential privacy, and $\varepsilon / 2$ sharpness.
   - Global and local Laplace mechanisms (`globalLaplaceMechanism`, `localLaplaceMechanism`,
     Definitions 8 and 9, `main.tex:338-357`), variance $2 b^2$, and pure
     $\varepsilon$-differential privacy (Theorem 1, `main.tex:361-363`).
   - Global Gaussian mechanism (`globalGaussianMechanism`,
     Definition 10, `main.tex:373-388`), $(\varepsilon, \delta)$-differential privacy for
     $\sigma = \kappa \cdot \mathrm{GS} / \varepsilon$ with $\kappa^2 \ge 2 \ln(1.25 / \delta)$
     in the small-budget regime $0 < \varepsilon \le 1$
     (`globalGaussianMechanism_isDifferentiallyPrivate`, Theorem 2, `main.tex:392-394`), and a
     formal counterexample refuting the unguarded $\varepsilon > 1$ claim
     (`globalGaussianMechanism_not_isDifferentiallyPrivate_gt_one`).
   - Sequential product composition (`composition_dp`, `composition_dp_const`,
     Theorem 3, `main.tex:398-403`) and Markov-kernel post-processing invariance
     (`isDifferentiallyPrivate_bind_kernel`).
2. **Quantum differential privacy (Section 2.3)**:
   - Two-stage global and local quantum mechanisms (`QuantumMechanism`, `LocalQuantumMechanism`,
     Definitions 11 and 13, `main.tex:410-439`) encoding classical inputs into density matrices
     followed by a quantum channel, together with $(\varepsilon, \delta)$-quantum global and local
     differential privacy (`IsQuantumGlobalDP`, `IsQuantumLocalDP`, Definitions 12 and 14,
     `main.tex:420-450`).
   - Equivalence with quantum hockey-stick divergence
     `Matrix.hockeyStickDiv (Real.exp ε) ρ σ ≤ δ` (`quantumDP_iff_hockeyStickDiv`,
     `quantumLocalDP_iff_hockeyStickDiv`, Definition 15, Theorem 4, `main.tex:454-471`),
     post-processing invariance under arbitrary quantum channels (`quantumDP_postProcessing`,
     `quantumLocalDP_postProcessing`, Theorem 5, `main.tex:475-477`), Laplace-averaged local
     quantum encodings (`laplaceAveragedEncoding`, `laplaceAveragedEncoding_isQuantumLocalDP`),
     and finite-dimensional rank-1 pure-state hockey-stick divergence
     (`pureStateHockeyStickFormula`, `rankOneFinTwo`, `hockeyStickDiv_rankOneFinTwo`,
     `hockeyStickDiv_vecMulVec_star`).
3. **Interpretation of differential privacy in sensing (Section 2.4)**:
   - Binary hypothesis distinguishing advantage `dp_event_diff_le` (`main.tex:611`), general
     $(\varepsilon, \delta)$ adversarial success probability bound `dp_hypothesis_succ_prob_le`
     (`main.tex:615`), pure $\varepsilon$-DP specialization `pure_dp_hypothesis_succ_prob_le`
     (`main.tex:621`), and $k$-query linear-sensitivity-scaled bound
     `multi_query_scaled_succ_prob_le` (`main.tex:637`).

## Formalization notes

See `README.md#formalization-notes` (Item 1: Theorem 2, `main.tex:392-394`, requires
$0 < \varepsilon \le 1$, refuted for $\varepsilon > 1$ by
`globalGaussianMechanism_not_isDifferentiallyPrivate_gt_one`).
-/

public section

namespace Papers.arxiv_2607_06521

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder MatrixOrder Matrix

/-! ### Section 2.2: Classical Differential Privacy -/

section ClassicalDP

/-- Classical $\varepsilon$-global differential privacy for a randomized mechanism
`M : (Fin n → X) → Measure Y` over $n$-row datasets `Fin n → X`
(Definitions 2 and 3, `main.tex:267-282`). -/
@[expose] def IsClassicalGlobalDP {X Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (M : (Fin n → X) → Measure Y) (ε : ℝ) : Prop :=
  InformationTheory.IsDifferentiallyPrivate M ε 0

/-- Characterization of `IsClassicalGlobalDP` via `InformationTheory.IsDifferentiallyPrivate`. -/
@[simp, grind =]
theorem isClassicalGlobalDP_iff {X Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → X) → Measure Y} {ε : ℝ} :
    IsClassicalGlobalDP M ε ↔ InformationTheory.IsDifferentiallyPrivate M ε 0 := Iff.rfl

/-- Eventwise likelihood-ratio inequality $\Pr[M(D) \in A] \le e^\varepsilon \Pr[M(D') \in A]$
for adjacent datasets $D, D'$. -/
theorem IsClassicalGlobalDP.measureReal_le {X Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → X) → Measure Y} {ε : ℝ} (hM : IsClassicalGlobalDP M ε)
    {D D' : Fin n → X} (hAdj : InformationTheory.AdjacentDatasets D D')
    {A : Set Y} (hA : MeasurableSet A) :
    (M D).real A ≤ Real.exp ε * (M D').real A := by
  have hInd := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hM D D' hAdj
  simpa using (hInd.approxIndistinguishableReal hA).1

/-- Construct `IsClassicalGlobalDP M ε` from finite output measures and the one-sided
likelihood-ratio bound across all adjacent datasets $D \sim D'$ and measurable events $A$. -/
theorem isClassicalGlobalDP_of_forall {X Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → X) → Measure Y} {ε : ℝ} (hfin : ∀ D, IsFiniteMeasure (M D))
    (h : ∀ D D' : Fin n → X, InformationTheory.AdjacentDatasets D D' →
      ∀ A : Set Y, MeasurableSet A → (M D).real A ≤ Real.exp ε * (M D').real A) :
    IsClassicalGlobalDP M ε := by
  rw [isClassicalGlobalDP_iff, InformationTheory.isDifferentiallyPrivate_iff]
  intro D D' hAdj
  have _ := hfin D
  have _ := hfin D'
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro A hA
  rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨h D D' hAdj A hA, h D' D hAdj.symm A hA⟩

/-- Classical $\varepsilon$-local differential privacy for a randomized mechanism
`M : X → Measure Y` with respect to a neighboring relation `adj : X → X → Prop` on individual
data points `X` (Definition 4, `main.tex:288-293`). -/
@[expose] def IsClassicalLocalDP {X Y : Type*} [MeasurableSpace Y]
    (adj : X → X → Prop) (M : X → Measure Y) (ε : ℝ) : Prop :=
  ∀ x x' : X, adj x x' → InformationTheory.IsApproxIndistinguishable ε 0 (M x) (M x')

/-- Characterization of `IsClassicalLocalDP`. -/
@[simp, grind =]
theorem isClassicalLocalDP_iff {X Y : Type*} [MeasurableSpace Y]
    {adj : X → X → Prop} {M : X → Measure Y} {ε : ℝ} :
    IsClassicalLocalDP adj M ε ↔
      ∀ x x' : X, adj x x' → InformationTheory.IsApproxIndistinguishable ε 0 (M x) (M x') :=
  Iff.rfl

/-- Eventwise likelihood-ratio inequality $\Pr[M(x) \in A] \le e^\varepsilon \Pr[M(x') \in A]$
for neighboring individual inputs $x \sim x'$. -/
theorem IsClassicalLocalDP.measureReal_le {X Y : Type*} [MeasurableSpace Y]
    {adj : X → X → Prop} {M : X → Measure Y} {ε : ℝ} (hM : IsClassicalLocalDP adj M ε)
    {x x' : X} (hadj : adj x x') {A : Set Y} (hA : MeasurableSet A) :
    (M x).real A ≤ Real.exp ε * (M x').real A := by
  simpa using ((hM x x' hadj).approxIndistinguishableReal hA).1

/-- Construct `IsClassicalLocalDP adj M ε` from finite output measures and the one-sided
likelihood-ratio bound for a symmetric neighboring relation `adj`. -/
theorem isClassicalLocalDP_of_forall {X Y : Type*} [MeasurableSpace Y]
    {adj : X → X → Prop} (hsymm : ∀ ⦃x x' : X⦄, adj x x' → adj x' x)
    {M : X → Measure Y} {ε : ℝ} (hfin : ∀ x, IsFiniteMeasure (M x))
    (h : ∀ x x' : X, adj x x' → ∀ A : Set Y, MeasurableSet A →
      (M x).real A ≤ Real.exp ε * (M x').real A) :
    IsClassicalLocalDP adj M ε := by
  intro x x' hadj
  have _ := hfin x
  have _ := hfin x'
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro A hA
  rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨h x x' hadj A hA, h x' x (hsymm hadj) A hA⟩

/-- Bridge between classical local DP on `X` (with universal neighboring relation) and classical
global DP on single-individual datasets `Fin 1 → X`. -/
theorem isClassicalLocalDP_iff_isClassicalGlobalDP_fin_one {X Y : Type*} [MeasurableSpace Y]
    (M : X → Measure Y) (ε : ℝ) :
    IsClassicalLocalDP (fun _ _ : X ↦ True) M ε ↔
      IsClassicalGlobalDP (fun D : Fin 1 → X ↦ M (D 0)) ε := by
  rw [isClassicalGlobalDP_iff, InformationTheory.isDifferentiallyPrivate_iff]
  refine ⟨fun hL D D' _ ↦ hL (D 0) (D' 0) trivial, fun hG x x' _ ↦ ?_⟩
  exact hG (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ x')
    ((InformationTheory.adjacentDatasets_iff _ _).mpr ⟨0, fun i hi ↦ absurd (Fin.eq_zero i) hi⟩)

/-- Additive error bound (Definition 5, `main.tex:301-307`): a real-valued mechanism
`M : X → Measure ℝ` has additive error at most `α` with probability `1 - ζ` on query `q` at `x`
if `ENNReal.ofReal (1 - ζ) ≤ M x {y | |y - q x| ≤ α}`. -/
def HasAdditiveError {X : Type*} (M : X → Measure ℝ) (q : X → ℝ) (x : X)
    (α ζ : ℝ) : Prop :=
  ENNReal.ofReal (1 - ζ) ≤ M x {y : ℝ | |y - q x| ≤ α}

/-- Characterization of `HasAdditiveError`. -/
@[simp, grind =]
theorem hasAdditiveError_iff {X : Type*} {M : X → Measure ℝ} {q : X → ℝ} {x : X}
    {α ζ : ℝ} :
    HasAdditiveError M q x α ζ ↔ ENNReal.ofReal (1 - ζ) ≤ M x {y : ℝ | |y - q x| ≤ α} := Iff.rfl

/-- Real-valued probability characterization of `HasAdditiveError` for a probability-measure-valued
mechanism when `ζ ≤ 1`. -/
theorem hasAdditiveError_iff_real {X : Type*} {M : X → Measure ℝ} {q : X → ℝ} {x : X}
    [IsProbabilityMeasure (M x)] {α ζ : ℝ} (hζ : ζ ≤ 1) :
    HasAdditiveError M q x α ζ ↔ 1 - ζ ≤ (M x).real {y : ℝ | |y - q x| ≤ α} := by
  have h1 : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ
  rw [hasAdditiveError_iff, measureReal_def]
  exact ⟨fun h ↦ by simpa [ENNReal.toReal_ofReal h1] using
      ENNReal.toReal_mono (measure_ne_top _ _) h,
    fun h ↦ by simpa [ENNReal.ofReal_toReal (measure_ne_top (M x) _)] using
      ENNReal.ofReal_le_ofReal h⟩

/-- Counting query fraction $C'(D) = \frac{1}{n} \sum_{i=1}^n C(D_i)$ on an $n$-row dataset
`D : Fin n → X` associated with a Boolean row predicate `C : X → Bool`
(Definition 6, `main.tex:313-318`). -/
noncomputable def countingQueryFrac {X : Type*} {n : ℕ} (C : X → Bool) (D : Fin n → X) : ℝ :=
  (∑ i : Fin n, if C (D i) then (1 : ℝ) else 0) / (n : ℝ)

/-- `countingQueryFrac C D` is always nonnegative. -/
theorem countingQueryFrac_nonneg {X : Type*} {n : ℕ} (C : X → Bool) (D : Fin n → X) :
    0 ≤ countingQueryFrac C D :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg n)

/-- `countingQueryFrac C D` is at most `1`. -/
theorem countingQueryFrac_le_one {X : Type*} {n : ℕ} (C : X → Bool) (D : Fin n → X) :
    countingQueryFrac C D ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [countingQueryFrac]
  · rw [countingQueryFrac, div_le_one (Nat.cast_pos.mpr hn)]
    calc
      (∑ i : Fin n, if C (D i) then (1 : ℝ) else 0) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
      _ = (n : ℝ) := by simp

/-- On adjacent $n$-row datasets, `countingQueryFrac C` changes by at most $1 / n$. -/
theorem abs_countingQueryFrac_sub_le_of_adjacentDatasets {X : Type*} {n : ℕ}
    (C : X → Bool) {D D' : Fin n → X} (hAdj : InformationTheory.AdjacentDatasets D D') :
    |countingQueryFrac C D - countingQueryFrac C D'| ≤ 1 / (n : ℝ) := by
  classical
  rw [InformationTheory.adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  rw [countingQueryFrac, countingQueryFrac, ← sub_div, abs_div,
    Nat.abs_cast, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ i : Fin n, ((if C (D i) then (1 : ℝ) else 0) - if C (D' i) then (1 : ℝ) else 0) =
        (if C (D i₀) then (1 : ℝ) else 0) - if C (D' i₀) then (1 : ℝ) else 0 := by
    refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
    rw [hEq i hi, sub_self]
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  cases C (D i₀) <;> cases C (D' i₀) <;> norm_num

/-- Randomized response distribution on `Bool` with privacy parameter `ε` and true bit `b`
(Definition 7, `main.tex:322-332`): outputs `b` with probability
`e^ε / (e^ε + 1)` and `!b` with probability `1 / (e^ε + 1)`. -/
noncomputable def randomizedResponseMeasure (ε : ℝ) (b : Bool) : Measure Bool :=
  ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) • Measure.dirac b +
    ENNReal.ofReal (1 / (Real.exp ε + 1)) • Measure.dirac (!b)

/-- For every `ε : ℝ` and `b : Bool`, `randomizedResponseMeasure ε b` is a probability measure. -/
instance isProbabilityMeasure_randomizedResponse (ε : ℝ) (b : Bool) :
    IsProbabilityMeasure (randomizedResponseMeasure ε b) := by
  refine ⟨?_⟩
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hp1 : 0 ≤ Real.exp ε / (Real.exp ε + 1) := div_nonneg (Real.exp_pos ε).le hden.le
  have hp2 : 0 ≤ 1 / (Real.exp ε + 1) := div_nonneg zero_le_one hden.le
  have hsum : Real.exp ε / (Real.exp ε + 1) + 1 / (Real.exp ε + 1) = 1 := by
    rw [← add_div, div_self hden.ne']
  simp only [randomizedResponseMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add hp1 hp2, hsum, ENNReal.ofReal_one]

/-- Real-valued probability of an event `E : Set Bool` under `randomizedResponseMeasure ε b`. -/
theorem measureReal_randomizedResponseMeasure (ε : ℝ) (b : Bool) (E : Set Bool)
    [DecidablePred (· ∈ E)] :
    (randomizedResponseMeasure ε b).real E =
      (if b ∈ E then Real.exp ε / (Real.exp ε + 1) else 0) +
        (if (!b) ∈ E then 1 / (Real.exp ε + 1) else 0) := by
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hp1 : 0 ≤ Real.exp ε / (Real.exp ε + 1) := div_nonneg (Real.exp_pos ε).le hden.le
  have hp2 : 0 ≤ (Real.exp ε + 1)⁻¹ := inv_nonneg.mpr hden.le
  rw [measureReal_def, randomizedResponseMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' b MeasurableSet.of_discrete,
    Measure.dirac_apply' (!b) MeasurableSet.of_discrete, smul_eq_mul, smul_eq_mul]
  by_cases hb : b ∈ E <;> by_cases hnb : (!b) ∈ E <;>
    simp [hb, hnb, ENNReal.toReal_add, hp1, hp2]

/-- For `0 ≤ ε`, the randomized response mechanism `x ↦ randomizedResponseMeasure ε (C x)` is
$\varepsilon$-locally differentially private (`main.tex:325-334`). -/
theorem randomizedResponse_isClassicalLocalDP {X : Type*} (adj : X → X → Prop)
    (C : X → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    IsClassicalLocalDP adj (fun x ↦ randomizedResponseMeasure ε (C x)) ε := by
  classical
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hp1 : 0 ≤ Real.exp ε / (Real.exp ε + 1) := div_nonneg (Real.exp_pos ε).le hden.le
  have hp2 : 0 ≤ 1 / (Real.exp ε + 1) := div_nonneg zero_le_one hden.le
  have hprob_le : ∀ b₁ b₂ : Bool, ∀ E : Set Bool,
      (randomizedResponseMeasure ε b₁).real E ≤
        Real.exp ε * (randomizedResponseMeasure ε b₂).real E := by
    intro b₁ b₂ E
    rw [measureReal_randomizedResponseMeasure, measureReal_randomizedResponseMeasure]
    have hq1 : Real.exp ε / (Real.exp ε + 1) ≤ Real.exp ε * (1 / (Real.exp ε + 1)) := by
      rw [mul_one_div]
    have hq2 : 1 / (Real.exp ε + 1) ≤ Real.exp ε * (Real.exp ε / (Real.exp ε + 1)) := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hden.le
      nlinarith
    cases b₁ <;> cases b₂ <;> by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
      simp only [Bool.not_true, Bool.not_false, ht, hf, ↓reduceIte] <;> nlinarith
  intro x x' _
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E _
  rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hprob_le (C x) (C x') E, hprob_le (C x') (C x) E⟩

/-- Sharpness witness: for `0 < ε`, randomized response on `id : Bool → Bool` fails
$(\varepsilon / 2)$-local differential privacy. -/
theorem randomizedResponse_not_isClassicalLocalDP_half {ε : ℝ} (hε : 0 < ε) :
    ¬ IsClassicalLocalDP (fun _ _ : Bool ↦ True) (randomizedResponseMeasure ε) (ε / 2) := by
  intro hDP
  have hle := hDP.measureReal_le (x := true) (x' := false) trivial (MeasurableSet.singleton true)
  rw [measureReal_randomizedResponseMeasure, measureReal_randomizedResponseMeasure] at hle
  simp only [Set.mem_singleton_iff, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
    Bool.not_false, add_zero, zero_add] at hle
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hnum : Real.exp ε ≤ Real.exp (ε / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hle hden.le
    rw [div_mul_cancel₀ _ hden.ne', mul_div_assoc', div_mul_cancel₀ _ hden.ne', mul_one] at h1
    exact h1
  linarith [Real.exp_lt_exp.mpr (half_lt_self hε)]

/-- Global Laplace mechanism $\mathcal{M}^{\mathrm{Lap}}_{c,\mathrm{GS}}(D) = q(D) +
\mathrm{Lap}(\mathrm{GS}/\varepsilon)$ (Definition 9, `main.tex:348-357`). -/
@[expose] noncomputable def globalLaplaceMechanism {X : Type*} {n : ℕ}
    (q : (Fin n → X) → ℝ) (gs ε : ℝ) (D : Fin n → X) : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure (q D) (gs / ε)

/-- Local Laplace mechanism $\mathcal{M}^{\mathrm{Lap},\ell}_{c,\mathrm{LS}}(x) = q(x) +
\mathrm{Lap}(\mathrm{LS}/\varepsilon)$ (Section 2.2, `main.tex:367`). -/
@[expose] noncomputable def localLaplaceMechanism {X : Type*}
    (q : X → ℝ) (ls ε : ℝ) (x : X) : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure (q x) (ls / ε)

/-- The variance of $\mathrm{Lap}(\mu, b)$ for $b > 0$ equals $2 b^2$
(Definition 8, `main.tex:338-344`). -/
theorem laplaceNoise_variance {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    ProbabilityTheory.variance id (TauCeti.Probability.laplaceMeasure μ b) = 2 * b ^ 2 :=
  TauCeti.Probability.variance_id_laplaceMeasure hb μ

/-- The second central moment $\mathbb{E}[(X - \mu)^2]$ of $\mathrm{Lap}(\mu, b)$ for $b > 0$
equals $2 b^2$. -/
theorem laplaceNoise_second_central_moment {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    ∫ x, (x - μ) ^ 2 ∂TauCeti.Probability.laplaceMeasure μ b = 2 * b ^ 2 :=
  InformationTheory.integral_sq_sub_laplaceMeasure hb μ

/-- Global Laplace mechanism is $\varepsilon$-globally differentially private
(Theorem 1, `main.tex:361-363`). -/
theorem globalLaplaceMechanism_isClassicalGlobalDP {X : Type*} {n : ℕ}
    {q : (Fin n → X) → ℝ} {gs ε : ℝ} (hgs : 0 < gs) (hε : 0 < ε)
    (hq : ∀ D D' : Fin n → X, InformationTheory.AdjacentDatasets D D' → |q D - q D'| ≤ gs) :
    IsClassicalGlobalDP (globalLaplaceMechanism q gs ε) ε :=
  InformationTheory.isDifferentiallyPrivate_laplaceScalar hgs hε hq

/-- Local Laplace mechanism is $\varepsilon$-locally differentially private
(Section 2.2, `main.tex:365-370`). -/
theorem localLaplaceMechanism_isClassicalLocalDP {X : Type*}
    {adj : X → X → Prop} {q : X → ℝ} {ls ε : ℝ} (hls : 0 < ls) (hε : 0 < ε)
    (hq : ∀ x x' : X, adj x x' → |q x - q x'| ≤ ls) :
    IsClassicalLocalDP adj (localLaplaceMechanism q ls ε) ε := by
  intro x x' hadj
  have hb : 0 < ls / ε := div_pos hls hε
  have hle : |q x - q x'| / (ls / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    calc
      |q x - q x'| ≤ ls := hq x x' hadj
      _ = ε * (ls / ε) := by field_simp [hε.ne']
  exact (InformationTheory.isApproxIndistinguishable_laplaceMeasure hb (q x) (q x')).mono hle le_rfl

/-- Global Gaussian mechanism $\mathcal{M}^{\mathrm{Gauss}}_{c,\mathrm{GS}}(D) = q(D) +
\mathcal{N}(0, \sigma^2)$ with $\sigma = \kappa \cdot \mathrm{GS} / \varepsilon$
(Definition 10, `main.tex:373-388`). -/
@[expose] noncomputable def globalGaussianMechanism {X : Type*} {n : ℕ}
    (q : (Fin n → X) → ℝ) (gs ε κ : ℝ) (D : Fin n → X) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (q D) ⟨(κ * gs / ε) ^ 2, sq_nonneg _⟩

/-- The second central moment of `globalGaussianMechanism q gs ε κ D` around `q D` equals
$(\kappa \cdot \mathrm{GS} / \varepsilon)^2$. -/
theorem globalGaussianMechanism_second_central_moment {X : Type*} {n : ℕ}
    (q : (Fin n → X) → ℝ) (gs ε κ : ℝ) (D : Fin n → X) :
    ∫ x, (x - q D) ^ 2 ∂globalGaussianMechanism q gs ε κ D = (κ * gs / ε) ^ 2 :=
  InformationTheory.integral_sq_sub_gaussianReal (q D) ⟨(κ * gs / ε) ^ 2, sq_nonneg _⟩

/-- Global Gaussian mechanism with $\sigma = \kappa \cdot \mathrm{GS} / \varepsilon$ and
$\kappa^2 \ge 2 \ln(1.25 / \delta)$ ($0 < \varepsilon \le 1$, $\delta > 0$) is
$(\varepsilon, \delta)$-differentially private
(Theorem 2, `main.tex:392-394`). -/
theorem globalGaussianMechanism_isDifferentiallyPrivate {X : Type*} {n : ℕ}
    {q : (Fin n → X) → ℝ} {gs ε δ κ : ℝ} (hgs : 0 < gs) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2)
    (hq : ∀ D D' : Fin n → X, InformationTheory.AdjacentDatasets D D' → |q D - q D'| ≤ gs) :
    InformationTheory.IsDifferentiallyPrivate (globalGaussianMechanism q gs ε κ) ε δ :=
  InformationTheory.isDifferentiallyPrivate_gaussianScalar hgs hε hε1 hδ hκ hκ2 le_rfl hq

/-- Formal counterexample refuting the unguarded $\varepsilon > 1$ claim in
Theorem 2 (`main.tex:373-395`): on `Fin 2 → Bool`,
the first-coordinate query $q(D) = \mathbf{1}_{D_0}$ has exact global sensitivity $\mathrm{GS} = 1$,
and for $\varepsilon = 16 > 1$, $\delta = 1/4 \in (0, 1)$, and $\kappa = 2$ satisfying
$\kappa^2 > 2 \ln(1.25 / \delta)$, `globalGaussianMechanism q 1 16 2` fails
$(16, 1/4)$-differential privacy. -/
theorem globalGaussianMechanism_not_isDifferentiallyPrivate_gt_one :
    let q : (Fin 2 → Bool) → ℝ := fun D ↦ if D 0 then 1 else 0
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 16 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      2 * Real.log (1.25 / (1 / 4 : ℝ)) < (2 : ℝ) ^ 2 ∧
      (∀ D D' : Fin 2 → Bool, InformationTheory.AdjacentDatasets D D' → |q D - q D'| ≤ 1) ∧
      (∃ D D' : Fin 2 → Bool, InformationTheory.AdjacentDatasets D D' ∧ |q D - q D'| = 1) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate
          (globalGaussianMechanism q 1 16 2) 16 (1 / 4) := by
  intro q
  have hneg := InformationTheory.not_isDifferentiallyPrivate_bool_gaussianScalar_gt_one
  refine ⟨zero_lt_one, by norm_num, hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2.1,
    fun D D' _ ↦ by dsimp [q]; cases D 0 <;> cases D' 0 <;> norm_num,
    ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 0 false,
      InformationTheory.adjacentDatasets_update _ 0 false, by simp [q]⟩, ?_⟩
  have heq : globalGaussianMechanism q 1 16 2 = fun x : Fin 2 → Bool ↦
      ProbabilityTheory.gaussianReal (if x 0 then (1 : ℝ) else 0)
        ⟨(1 / 8 : ℝ) ^ 2, sq_nonneg _⟩ := by
    funext x
    dsimp [globalGaussianMechanism, q]
    congr 1
    ext
    norm_num
  rw [heq]
  exact hneg.2.2.2.2

/-- Markov-kernel post-processing invariance for $(\varepsilon, \delta)$-differential privacy:
composing a probability-measure-valued $(\varepsilon, \delta)$-DP mechanism `M` with any measurable
dataset-independent probability kernel `K : Y → Measure Z` preserves
$(\varepsilon, \delta)$-differential privacy. -/
theorem isDifferentiallyPrivate_bind_kernel {X Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} {M : (Fin n → X) → Measure Y} {K : Y → Measure Z}
    {ε δ : ℝ} (hM_prob : ∀ D, IsProbabilityMeasure (M D)) (hK_meas : Measurable K)
    (hK_prob : ∀ y, IsProbabilityMeasure (K y))
    (hDP : InformationTheory.IsDifferentiallyPrivate M ε δ) :
    InformationTheory.IsDifferentiallyPrivate (fun D ↦ (M D).bind K) ε δ := by
  have hpair := InformationTheory.IsDifferentiallyPrivate.bindProd_of_isProbabilityMeasure
    (A₁ := M) (A₂ := fun _ y ↦ K y) (ε₁ := ε) (δ₁ := δ) (ε₂ := 0) (δ₂ := 0)
    hM_prob (fun _ ↦ hK_meas.aemeasurable) (fun _ y ↦ hK_prob y) hDP
    (fun y ↦ by
      have _ := hK_prob y
      exact InformationTheory.isDifferentiallyPrivate_const (K y))
  rw [add_zero, add_zero] at hpair
  have hmap := hpair.map measurable_snd
  have hm : Measurable (fun y : Y ↦ (K y).map (Prod.mk y)) := by
    let κ : ProbabilityTheory.Kernel Y Z := ⟨K, hK_meas⟩
    have _ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun y ↦ hK_prob y⟩
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hE]
    exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hE
  have heq : (fun D ↦ ((M D).bind fun y ↦ (K y).map (Prod.mk y)).map Prod.snd) =
      fun D ↦ (M D).bind K := by
    funext D
    rw [Measure.map_bind hm.aemeasurable measurable_snd.aemeasurable]
    refine Measure.bind_congr_right (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  rwa [heq] at hmap

/-- Sequential composition theorem (Theorem 3, `main.tex:398-403`): releasing $k$
independent mechanisms where each $M_j$ is $(\varepsilon_j, \delta_j)$-differentially private is
$(\sum_{j=1}^k \varepsilon_j, \sum_{j=1}^k \delta_j)$-differentially private. -/
theorem composition_dp {X : Type*} {k n : ℕ} {Y : Fin k → Type*}
    [∀ j, MeasurableSpace (Y j)]
    {M : ∀ j : Fin k, (Fin n → X) → Measure (Y j)} {ε δ : Fin k → ℝ}
    (hProb : ∀ j D, IsProbabilityMeasure (M j D))
    (hDP : ∀ j, InformationTheory.IsDifferentiallyPrivate (M j) (ε j) (δ j)) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D ↦ Measure.pi fun j ↦ M j D) (∑ j, ε j) (∑ j, δ j) :=
  InformationTheory.IsDifferentiallyPrivate.pi_of_isProbabilityMeasure hProb hDP

/-- Constant-budget sequential composition (Section 2.2, `main.tex:405`):
releasing $k$ mechanisms that are each $(\varepsilon_0, \delta_0)$-differentially private is
$(k \varepsilon_0, k \delta_0)$-differentially private. -/
theorem composition_dp_const {X : Type*} {k n : ℕ} {Y : Fin k → Type*}
    [∀ j, MeasurableSpace (Y j)]
    {M : ∀ j : Fin k, (Fin n → X) → Measure (Y j)} {ε₀ δ₀ : ℝ}
    (hProb : ∀ j D, IsProbabilityMeasure (M j D))
    (hDP : ∀ j, InformationTheory.IsDifferentiallyPrivate (M j) ε₀ δ₀) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D ↦ Measure.pi fun j ↦ M j D) (k * ε₀) (k * δ₀) :=
  InformationTheory.IsDifferentiallyPrivate.pi_const_of_isProbabilityMeasure hProb hDP

end ClassicalDP

/-! ### Section 2.3: Quantum Differential Privacy -/

section QuantumDP

/-- A global quantum mechanism (Definition 11, `main.tex:410-416`) encodes a
classical dataset `D : Fin n → X` into a density matrix `encode D` and applies a quantum channel
`channel` (CPTP map). -/
structure QuantumMechanism (X d m : Type*) [Fintype d] [Fintype m] (n : ℕ) where
  /-- Classical-to-quantum state encoding $D \mapsto \rho(D)$. -/
  encode : (Fin n → X) → Matrix d d ℂ
  /-- Every encoded state $\rho(D)$ is a density matrix. -/
  encode_isDensityMatrix : ∀ D, (encode D).IsDensityMatrix
  /-- Completely positive trace-preserving quantum channel applied to $\rho(D)$. -/
  channel : Matrix d d ℂ →ₗ[ℂ] Matrix m m ℂ
  /-- Proof that `channel` is a quantum channel. -/
  channel_isQuantumChannel : Matrix.IsQuantumChannel channel

/-- Output quantum state $\mathcal{M}^g(D) = \Phi(\rho(D))$ of a global quantum mechanism. -/
def QuantumMechanism.apply {X d m : Type*} [Fintype d] [Fintype m] {n : ℕ}
    (M : QuantumMechanism X d m n) (D : Fin n → X) : Matrix m m ℂ :=
  M.channel (M.encode D)

/-- Every output state `M.apply D` of a `QuantumMechanism` is a density matrix. -/
theorem QuantumMechanism.apply_isDensityMatrix {X d m : Type*} [Fintype d] [Fintype m] {n : ℕ}
    (M : QuantumMechanism X d m n) (D : Fin n → X) :
    (M.apply D).IsDensityMatrix :=
  M.channel_isQuantumChannel.isDensityMatrix (M.encode_isDensityMatrix D)

/-- Post-composing a `QuantumMechanism` with a quantum channel `N` yields a `QuantumMechanism`. -/
def QuantumMechanism.postProcess {X d m p : Type*} [Fintype d] [Fintype m] [Fintype p] {n : ℕ}
    (M : QuantumMechanism X d m n) {N : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ}
    (hN : Matrix.IsQuantumChannel N) : QuantumMechanism X d p n where
  encode := M.encode
  encode_isDensityMatrix := M.encode_isDensityMatrix
  channel := N.comp M.channel
  channel_isQuantumChannel := hN.comp M.channel_isQuantumChannel

/-- A local quantum mechanism (Definition 13, `main.tex:433-439`) encodes a single
individual's classical datum `x : X` into a density matrix `encode x` and applies a local quantum
channel `channel`. -/
structure LocalQuantumMechanism (X d m : Type*) [Fintype d] [Fintype m] where
  /-- Single-datum classical-to-quantum state encoding $x \mapsto \rho(x)$. -/
  encode : X → Matrix d d ℂ
  /-- Every encoded state $\rho(x)$ is a density matrix. -/
  encode_isDensityMatrix : ∀ x, (encode x).IsDensityMatrix
  /-- Completely positive trace-preserving local quantum channel applied to $\rho(x)$. -/
  channel : Matrix d d ℂ →ₗ[ℂ] Matrix m m ℂ
  /-- Proof that `channel` is a quantum channel. -/
  channel_isQuantumChannel : Matrix.IsQuantumChannel channel

/-- Output quantum state $\mathcal{M}^\ell(x) = \Phi(\rho(x))$ of a local quantum mechanism. -/
def LocalQuantumMechanism.apply {X d m : Type*} [Fintype d] [Fintype m]
    (M : LocalQuantumMechanism X d m) (x : X) : Matrix m m ℂ :=
  M.channel (M.encode x)

/-- Every output state `M.apply x` of a `LocalQuantumMechanism` is a density matrix. -/
theorem LocalQuantumMechanism.apply_isDensityMatrix {X d m : Type*} [Fintype d] [Fintype m]
    (M : LocalQuantumMechanism X d m) (x : X) :
    (M.apply x).IsDensityMatrix :=
  M.channel_isQuantumChannel.isDensityMatrix (M.encode_isDensityMatrix x)

/-- Quantum $(\varepsilon, \delta)$-global differential privacy (Definition 12, Eq. (47),
`main.tex:420-427`): for every pair of adjacent datasets $D \sim D'$ and every POVM $\{P_i\}$,
$\mathrm{Re}\,\mathrm{Tr}[P_i \mathcal{M}^g(D)] \le e^\varepsilon
\mathrm{Re}\,\mathrm{Tr}[P_i \mathcal{M}^g(D')] + \delta$. -/
@[expose] def IsQuantumGlobalDP {X m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (M : (Fin n → X) → Matrix m m ℂ) (ε δ : ℝ) : Prop :=
  ∀ D D' : Fin n → X, InformationTheory.AdjacentDatasets D D' →
    ∀ {ι : Type} [Fintype ι] (P : ι → Matrix m m ℂ), Matrix.IsPOVM P →
      ∀ i : ι, Complex.re (P i * M D).trace ≤ Real.exp ε * Complex.re (P i * M D').trace + δ

/-- Characterization of `IsQuantumGlobalDP`. -/
@[simp, grind =]
theorem isQuantumGlobalDP_iff {X m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    {M : (Fin n → X) → Matrix m m ℂ} {ε δ : ℝ} :
    IsQuantumGlobalDP M ε δ ↔
      ∀ D D' : Fin n → X, InformationTheory.AdjacentDatasets D D' →
        ∀ {ι : Type} [Fintype ι] (P : ι → Matrix m m ℂ), Matrix.IsPOVM P →
          ∀ i : ι, Complex.re (P i * M D).trace ≤
            Real.exp ε * Complex.re (P i * M D').trace + δ := Iff.rfl

/-- Quantum $(\varepsilon, \delta)$-local differential privacy (Definition 14, Eq. (48),
`main.tex:443-450`): for every pair of neighboring individual inputs $x \sim x'$ and every POVM
$\{P_i\}$, $\mathrm{Re}\,\mathrm{Tr}[P_i \mathcal{M}^\ell(x)] \le e^\varepsilon
\mathrm{Re}\,\mathrm{Tr}[P_i \mathcal{M}^\ell(x')] + \delta$. -/
@[expose] def IsQuantumLocalDP {X m : Type*} [Fintype m] [DecidableEq m]
    (adj : X → X → Prop) (M : X → Matrix m m ℂ) (ε δ : ℝ) : Prop :=
  ∀ x x' : X, adj x x' →
    ∀ {ι : Type} [Fintype ι] (P : ι → Matrix m m ℂ), Matrix.IsPOVM P →
      ∀ i : ι, Complex.re (P i * M x).trace ≤ Real.exp ε * Complex.re (P i * M x').trace + δ

/-- Characterization of `IsQuantumLocalDP`. -/
@[simp, grind =]
theorem isQuantumLocalDP_iff {X m : Type*} [Fintype m] [DecidableEq m]
    {adj : X → X → Prop} {M : X → Matrix m m ℂ} {ε δ : ℝ} :
    IsQuantumLocalDP adj M ε δ ↔
      ∀ x x' : X, adj x x' →
        ∀ {ι : Type} [Fintype ι] (P : ι → Matrix m m ℂ), Matrix.IsPOVM P →
          ∀ i : ι, Complex.re (P i * M x).trace ≤
            Real.exp ε * Complex.re (P i * M x').trace + δ := Iff.rfl

/-- Bridge between quantum local DP on `X` (with universal neighboring relation) and quantum
global DP on single-individual datasets `Fin 1 → X`. -/
theorem isQuantumLocalDP_iff_isQuantumGlobalDP_fin_one {X m : Type*} [Fintype m] [DecidableEq m]
    (M : X → Matrix m m ℂ) (ε δ : ℝ) :
    IsQuantumLocalDP (fun _ _ : X ↦ True) M ε δ ↔
      IsQuantumGlobalDP (fun D : Fin 1 → X ↦ M (D 0)) ε δ := by
  refine ⟨fun hL D D' _ ι _ P hP i ↦ hL (D 0) (D' 0) trivial P hP i,
    fun hG x x' _ ι _ P hP i ↦ ?_⟩
  exact hG (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ x')
    ((InformationTheory.adjacentDatasets_iff _ _).mpr ⟨0, fun i hi ↦ absurd (Fin.eq_zero i) hi⟩)
    P hP i

/-- Quantum differential privacy equivalence via quantum hockey-stick divergence
(Definition 15, Theorem 4, `main.tex:454-471`):
`M` is $(\varepsilon, \delta)$-quantum globally differentially private if and only if
$E_{e^\varepsilon}(M(D) \Vert M(D')) \le \delta$ for all adjacent datasets $D \sim D'$. -/
theorem quantumDP_iff_hockeyStickDiv {X m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    {M : (Fin n → X) → Matrix m m ℂ} (hM : ∀ D, (M D).IsDensityMatrix) (ε δ : ℝ) :
    IsQuantumGlobalDP M ε δ ↔
      ∀ D D' : Fin n → X, InformationTheory.AdjacentDatasets D D' →
        Matrix.hockeyStickDiv (Real.exp ε) (M D) (M D') ≤ δ := by
  refine ⟨fun hDP D D' hAdj ↦ ?_, fun hHS D D' hAdj ↦ ?_⟩
  · exact (Matrix.hockeyStickDiv_le_iff_isPOVM
      (hM D).isHermitian (hM D').isHermitian).mp (hDP D D' hAdj)
  · exact (Matrix.hockeyStickDiv_le_iff_isPOVM
      (hM D).isHermitian (hM D').isHermitian).mpr (hHS D D' hAdj)

/-- Local quantum differential privacy equivalence via quantum hockey-stick divergence
(Theorem 4, `main.tex:464-471`, local setting). -/
theorem quantumLocalDP_iff_hockeyStickDiv {X m : Type*} [Fintype m] [DecidableEq m]
    {adj : X → X → Prop} {M : X → Matrix m m ℂ} (hM : ∀ x, (M x).IsDensityMatrix) (ε δ : ℝ) :
    IsQuantumLocalDP adj M ε δ ↔
      ∀ x x' : X, adj x x' → Matrix.hockeyStickDiv (Real.exp ε) (M x) (M x') ≤ δ := by
  refine ⟨fun hDP x x' hadj ↦ ?_, fun hHS x x' hadj ↦ ?_⟩
  · exact (Matrix.hockeyStickDiv_le_iff_isPOVM
      (hM x).isHermitian (hM x').isHermitian).mp (hDP x x' hadj)
  · exact (Matrix.hockeyStickDiv_le_iff_isPOVM
      (hM x).isHermitian (hM x').isHermitian).mpr (hHS x x' hadj)

/-- Post-processing invariance of global quantum differential privacy under an arbitrary quantum
channel `N` (Theorem 5, `main.tex:475-477`). -/
theorem quantumDP_postProcessing {X m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] {n : ℕ}
    {M : (Fin n → X) → Matrix m m ℂ} (hM : ∀ D, (M D).IsDensityMatrix)
    {ε δ : ℝ} (hDP : IsQuantumGlobalDP M ε δ)
    {N : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ} (hN : Matrix.IsQuantumChannel N) :
    IsQuantumGlobalDP (fun D ↦ N (M D)) ε δ := by
  have hNM : ∀ D, (N (M D)).IsDensityMatrix := fun D ↦ hN.isDensityMatrix (hM D)
  rw [quantumDP_iff_hockeyStickDiv hNM]
  intro D D' hAdj
  exact (hN.hockeyStickDiv_le (Real.exp ε) (hM D).isHermitian (hM D').isHermitian).trans
    ((quantumDP_iff_hockeyStickDiv hM ε δ).mp hDP D D' hAdj)

/-- Post-processing invariance of local quantum differential privacy under an arbitrary quantum
channel `N` (Theorem 5, `main.tex:475-477`, local setting). -/
theorem quantumLocalDP_postProcessing {X m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {adj : X → X → Prop} {M : X → Matrix m m ℂ} (hM : ∀ x, (M x).IsDensityMatrix)
    {ε δ : ℝ} (hDP : IsQuantumLocalDP adj M ε δ)
    {N : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ} (hN : Matrix.IsQuantumChannel N) :
    IsQuantumLocalDP adj (fun x ↦ N (M x)) ε δ := by
  have hNM : ∀ x, (N (M x)).IsDensityMatrix := fun x ↦ hN.isDensityMatrix (hM x)
  rw [quantumLocalDP_iff_hockeyStickDiv hNM]
  intro x x' hadj
  exact (hN.hockeyStickDiv_le (Real.exp ε) (hM x).isHermitian (hM x').isHermitian).trans
    ((quantumLocalDP_iff_hockeyStickDiv hM ε δ).mp hDP x x' hadj)

/-! #### Laplace-Averaged Local Quantum Encodings -/

private lemma norm_entry_le_one_of_isDensityMatrix {d : Type*} [Fintype d]
    {B : Matrix d d ℂ} (hB : B.IsDensityMatrix) (i j : d) : ‖B i j‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hB.posSemidef
  have hcol (r : d) : ∑ k : d, ‖A k r‖ ^ 2 ≤ 1 := by
    have htr : ∑ s : d, ∑ k : d, ‖A k s‖ ^ 2 = 1 := by
      have h1 := hB.re_trace
      rw [RCLike.re_eq_complex_re] at h1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.star_def, mul_comm (starRingEnd ℂ _) _, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h1
      exact h1
    rw [← htr]
    exact Finset.single_le_sum (f := fun s : d ↦ ∑ k : d, ‖A k s‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
  calc ‖(Aᴴ * A) i j‖
    _ = ‖∑ k : d, star (A k i) * A k j‖ := by simp [Matrix.mul_apply]
    _ ≤ ∑ k : d, ‖star (A k i) * A k j‖ := norm_sum_le _ _
    _ = ∑ k : d, ‖A k i‖ * ‖A k j‖ := by simp
    _ ≤ ∑ k : d, (‖A k i‖ ^ 2 + ‖A k j‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun k _ ↦ by linarith [sq_nonneg (‖A k i‖ - ‖A k j‖)]
    _ = ((∑ k : d, ‖A k i‖ ^ 2) + ∑ k : d, ‖A k j‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ 1 := by linarith [hcol i, hcol j]

private lemma re_trace_mul_nonneg_of_isEffect {d : Type*} [Fintype d] [DecidableEq d]
    {P B : Matrix d d ℂ} (hP : P.IsEffect) (hB : B.IsDensityMatrix) :
    0 ≤ Complex.re (P * B).trace := by
  have hle := Matrix.re_trace_mul_le_posPartTrace hB.isHermitian hP.one_sub
  rw [hB.posSemidef.posPartTrace_eq, sub_mul, one_mul, Matrix.trace_sub] at hle
  simp only [RCLike.re_eq_complex_re, Complex.sub_re] at hle
  linarith

/-- Laplace-averaged local quantum state encoding
$\mathcal{E}_{\mathrm{Lap}}(\theta) = \int_{-\infty}^\infty \rho(u)\,d\mathrm{Lap}(\theta, b)(u)$
obtained by adding local Laplace noise $u = \theta + \eta \sim \mathrm{Lap}(\theta, b)$ and
preparing the density matrix $\rho(u)$ (Theorem 7, `main.tex:875-880`). -/
@[expose] noncomputable def laplaceAveragedEncoding {d : Type*} (ρ : ℝ → Matrix d d ℂ) (b θ : ℝ) :
    Matrix d d ℂ :=
  Matrix.of fun i j ↦ ∫ u : ℝ, ρ u i j ∂TauCeti.Probability.laplaceMeasure θ b

/-- For $b > 0$ and any entrywise-measurable density-matrix family $\rho : \mathbb{R} \to
\mathrm{Matrix}\,d\,d\,\mathbb{C}$, `laplaceAveragedEncoding ρ b θ` is a density matrix. -/
theorem isDensityMatrix_laplaceAveragedEncoding {d : Type*} [Fintype d]
    {ρ : ℝ → Matrix d d ℂ} (hρ_meas : ∀ i j, Measurable fun u ↦ ρ u i j)
    (hρ : ∀ u, (ρ u).IsDensityMatrix) {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    (laplaceAveragedEncoding ρ b θ).IsDensityMatrix := by
  let μ := TauCeti.Probability.laplaceMeasure θ b
  have _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb θ
  have hint (i j : d) : Integrable (fun u ↦ ρ u i j) μ :=
    Integrable.of_bound (hρ_meas i j).aestronglyMeasurable 1
      (ae_of_all μ fun u ↦ norm_entry_le_one_of_isDensityMatrix (hρ u) i j)
  have hherm : (laplaceAveragedEncoding ρ b θ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, laplaceAveragedEncoding, Matrix.of_apply,
      Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all μ fun u ↦ ?_)
    simpa [Complex.star_def] using congrFun (congrFun (hρ u).isHermitian.eq i) j
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_, ?_⟩
  · have hquad_exp (A : Matrix d d ℂ) :
        star v ⬝ᵥ (A *ᵥ v) = ∑ i : d, star (v i) * ∑ j : d, A i j * v j := rfl
    have hquad : star v ⬝ᵥ (laplaceAveragedEncoding ρ b θ *ᵥ v) =
        ∫ u : ℝ, (star v ⬝ᵥ (ρ u *ᵥ v)) ∂μ := by
      rw [hquad_exp]
      simp_rw [hquad_exp (ρ _)]
      have hrow (i : d) :
          star (v i) * (∑ j : d, laplaceAveragedEncoding ρ b θ i j * v j) =
            ∫ u, star (v i) * (∑ j : d, ρ u i j * v j) ∂μ := by
        have hsum : (∑ j : d, laplaceAveragedEncoding ρ b θ i j * v j) =
            ∫ u, ∑ j : d, ρ u i j * v j ∂μ := by
          trans (∑ j : d, ∫ u, ρ u i j * v j ∂μ)
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [laplaceAveragedEncoding, Matrix.of_apply]
            exact (MeasureTheory.integral_mul_const (v j) _).symm
          · exact (integral_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const (v j)).symm
        rw [hsum, ← MeasureTheory.integral_const_mul]
      trans (∑ i : d, ∫ u, star (v i) * (∑ j : d, ρ u i j * v j) ∂μ)
      · exact Finset.sum_congr rfl fun i _ ↦ hrow i
      · exact (integral_finsetSum Finset.univ fun i _ ↦
          (integrable_finsetSum Finset.univ fun j _ ↦
            (hint i j).mul_const (v j)).const_mul (star (v i))).symm
    have hquad_real (u : ℝ) : star v ⬝ᵥ (ρ u *ᵥ v) =
        ((Complex.re (star v ⬝ᵥ (ρ u *ᵥ v)) : ℝ) : ℂ) := by
      have h0 := Complex.nonneg_iff.mp ((hρ u).posSemidef.dotProduct_mulVec_nonneg v)
      exact Complex.ext rfl h0.2.symm
    have hint_re : Integrable (fun u : ℝ ↦ Complex.re (star v ⬝ᵥ (ρ u *ᵥ v))) μ := by
      have hint_c : Integrable (fun u : ℝ ↦ star v ⬝ᵥ (ρ u *ᵥ v)) μ := by
        simp_rw [hquad_exp (ρ _)]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          (integrable_finsetSum Finset.univ fun j _ ↦
            (hint i j).mul_const (v j)).const_mul (star (v i))
      exact Complex.reCLM.integrable_comp hint_c
    rw [hquad, integral_congr_ae (ae_of_all μ hquad_real)]
    change 0 ≤ ∫ u : ℝ, Complex.ofRealCLM (Complex.re (star v ⬝ᵥ (ρ u *ᵥ v))) ∂μ
    rw [Complex.ofRealCLM.integral_comp_comm hint_re]
    exact Complex.nonneg_iff.mpr
      ⟨integral_nonneg fun u ↦
        (Complex.nonneg_iff.mp ((hρ u).posSemidef.dotProduct_mulVec_nonneg v)).1, rfl⟩
  · simp only [Matrix.trace, Matrix.diag_apply, laplaceAveragedEncoding, Matrix.of_apply]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i i]
    have htr : (fun u : ℝ ↦ ∑ i : d, ρ u i i) = fun _ ↦ (1 : ℂ) :=
      funext fun u ↦ (hρ u).trace
    rw [htr, integral_const, probReal_univ, one_smul]

/-- Laplace-to-quantum local differential privacy bridge
(Theorem 7, `main.tex:875-880`): for any entrywise-measurable density-matrix family
$\rho : \mathbb{R} \to \mathrm{Matrix}\,d\,d\,\mathbb{C}$ and $b \ge (\theta_{\max} - \theta_{\min})
/ \varepsilon$, the Laplace-averaged local quantum encoding `x ↦ laplaceAveragedEncoding ρ b x.1`
is $(\varepsilon, 0)$-quantum locally differentially private on $[\theta_{\min}, \theta_{\max}]$. -/
theorem laplaceAveragedEncoding_isQuantumLocalDP {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : ℝ → Matrix d d ℂ} (hρ_meas : ∀ i j, Measurable fun u ↦ ρ u i j)
    (hρ : ∀ u, (ρ u).IsDensityMatrix) {θmin θmax ε b : ℝ}
    (hθ : θmin < θmax) (hε : 0 < ε) (hb : (θmax - θmin) / ε ≤ b) :
    IsQuantumLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
      (fun x : Set.Icc θmin θmax ↦ laplaceAveragedEncoding ρ b x.1) ε 0 := by
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos (sub_pos.mpr hθ) hε) hb
  intro x x' _ ι _ P hP k
  rw [add_zero]
  have htr_exp (A : Matrix d d ℂ) :
      Complex.re (P k * A).trace = ∑ r : d, ∑ s : d, Complex.re (P k r s * A s r) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hborn (ϑ : ℝ) : Complex.re (P k * laplaceAveragedEncoding ρ b ϑ).trace =
      ∫ u : ℝ, Complex.re (P k * ρ u).trace ∂TauCeti.Probability.laplaceMeasure ϑ b := by
    let μ := TauCeti.Probability.laplaceMeasure ϑ b
    have _ : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb_pos ϑ
    have hint (i j : d) : Integrable (fun u ↦ ρ u i j) μ :=
      Integrable.of_bound (hρ_meas i j).aestronglyMeasurable 1
        (ae_of_all μ fun u ↦ norm_entry_le_one_of_isDensityMatrix (hρ u) i j)
    rw [htr_exp]
    simp_rw [htr_exp (ρ _)]
    have hterm (r s : d) : Complex.re (P k r s * laplaceAveragedEncoding ρ b ϑ s r) =
        ∫ u, Complex.re (P k r s * ρ u s r) ∂μ := by
      simp only [laplaceAveragedEncoding, Matrix.of_apply]
      rw [← MeasureTheory.integral_const_mul]
      exact (Complex.reCLM.integral_comp_comm ((hint s r).const_mul (P k r s))).symm
    have hinner (r : d) : ∑ s : d, Complex.re (P k r s * laplaceAveragedEncoding ρ b ϑ s r) =
        ∫ u, ∑ s : d, Complex.re (P k r s * ρ u s r) ∂μ := by
      trans (∑ s : d, ∫ u, Complex.re (P k r s * ρ u s r) ∂μ)
      · exact Finset.sum_congr rfl fun s _ ↦ hterm r s
      · exact (integral_finsetSum Finset.univ fun s _ ↦
          Complex.reCLM.integrable_comp ((hint s r).const_mul (P k r s))).symm
    trans (∑ r : d, ∫ u, ∑ s : d, Complex.re (P k r s * ρ u s r) ∂μ)
    · exact Finset.sum_congr rfl fun r _ ↦ hinner r
    · exact (integral_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun s _ ↦
          Complex.reCLM.integrable_comp ((hint s r).const_mul (P k r s))).symm
  let g : ℝ → ℝ := fun u ↦ Complex.re (P k * ρ u).trace
  have hg_meas : Measurable g := by
    simp only [g, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.measurable_sum Finset.univ fun r _ ↦
      Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    exact Complex.continuous_re.measurable.comp ((measurable_const).mul (hρ_meas s r))
  have hg_int (ϑ : ℝ) :
      Integrable (fun u ↦ TauCeti.Probability.laplacePDFReal ϑ b u * g u) := by
    let μ := TauCeti.Probability.laplaceMeasure ϑ b
    have _ : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb_pos ϑ
    have hg_bdd : Integrable g μ := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all μ fun u ↦ ?_)
      have h0 : 0 ≤ g u := re_trace_mul_nonneg_of_isEffect (hP.isEffect k) (hρ u)
      have h1 : g u ≤ 1 := by
        have hsub := re_trace_mul_nonneg_of_isEffect (hP.isEffect k).one_sub (hρ u)
        rw [sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re] at hsub
        have htr : Complex.re (ρ u).trace = 1 := by
          simpa [RCLike.re_eq_complex_re] using (hρ u).re_trace
        dsimp [g]
        linarith
      rw [Real.norm_of_nonneg h0]
      exact h1
    simpa [smul_eq_mul] using (TauCeti.Probability.integrable_laplaceMeasure_iff ϑ b).mp hg_bdd
  have hdiff : |x.1 - x'.1| ≤ ε * b := by
    have h1 : |x.1 - x'.1| ≤ θmax - θmin := by
      rw [abs_sub_le_iff]
      exact ⟨by linarith [x.2.2, x'.2.1], by linarith [x'.2.2, x.2.1]⟩
    have h2 : θmax - θmin ≤ ε * b := by
      have := (div_le_iff₀ hε).mp hb
      linarith
    linarith
  rw [hborn x.1, hborn x'.1]
  change (∫ u, g u ∂TauCeti.Probability.laplaceMeasure x.1 b) ≤
    Real.exp ε * ∫ u, g u ∂TauCeti.Probability.laplaceMeasure x'.1 b
  rw [TauCeti.Probability.integral_laplaceMeasure_eq,
    TauCeti.Probability.integral_laplaceMeasure_eq]
  simp only [smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono (hg_int x.1) ((hg_int x'.1).const_mul (Real.exp ε)) fun u ↦ ?_
  have hg_nn : 0 ≤ g u := re_trace_mul_nonneg_of_isEffect (hP.isEffect k) (hρ u)
  have hpdf : TauCeti.Probability.laplacePDFReal x.1 b u ≤
      Real.exp ε * TauCeti.Probability.laplacePDFReal x'.1 b u := by
    rw [TauCeti.Probability.laplacePDFReal_of_pos hb_pos,
      TauCeti.Probability.laplacePDFReal_of_pos hb_pos]
    have hexp : -|u - x.1| / b ≤ ε + (-|u - x'.1| / b) := by
      have htri : |u - x'.1| ≤ |u - x.1| + |x.1 - x'.1| := abs_sub_le u x.1 x'.1
      have hnum : -|u - x.1| ≤ ε * b - |u - x'.1| := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum hb_pos.le
      have hsplit : (ε * b - |u - x'.1|) / b = ε + (-|u - x'.1| / b) := by
        field_simp [hb_pos.ne']
        ring
      linarith
    calc (2 * b)⁻¹ * Real.exp (-|u - x.1| / b)
      _ ≤ (2 * b)⁻¹ * Real.exp (ε + (-|u - x'.1| / b)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = Real.exp ε * ((2 * b)⁻¹ * Real.exp (-|u - x'.1| / b)) := by rw [Real.exp_add]; ring
  calc TauCeti.Probability.laplacePDFReal x.1 b u * g u
    _ ≤ (Real.exp ε * TauCeti.Probability.laplacePDFReal x'.1 b u) * g u :=
        mul_le_mul_of_nonneg_right hpdf hg_nn
    _ = Real.exp ε * (TauCeti.Probability.laplacePDFReal x'.1 b u * g u) := by ring

/-! #### Finite-Dimensional Rank-1 Pure-State Hockey-Stick Divergence -/

/-- Pure-state quantum hockey-stick divergence formula
$E_\gamma(|\psi\rangle\langle\psi| \,\|\, |\varphi\rangle\langle\varphi|) =
\max\bigl(0,\, \frac{1-\gamma}{2} + \frac{1}{2}\sqrt{(1-\gamma)^2 + 4\gamma(1 - |f|^2)}\bigr)$
for squared overlap $|f|^2 = |\langle \psi, \varphi \rangle|^2$ (`main.tex:1254`). -/
@[expose] noncomputable def pureStateHockeyStickFormula (γ ovSq : ℝ) : ℝ :=
  max 0 ((1 - γ) / 2 + (1 / 2) * √((1 - γ) ^ 2 + 4 * γ * (1 - ovSq)))

lemma pureStateHockeyStickFormula_def (γ ovSq : ℝ) :
    pureStateHockeyStickFormula γ ovSq =
      max 0 ((1 - γ) / 2 + (1 / 2) * √((1 - γ) ^ 2 + 4 * γ * (1 - ovSq))) :=
  rfl

/-- Rank-1 $2 \times 2$ outer product $|\psi\rangle\langle\psi|$ for $\psi : \mathrm{Fin}\,2 \to
\mathbb{C}$. -/
@[expose] def rankOneFinTwo (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ψ (star ψ)

lemma rankOneFinTwo_apply (ψ : Fin 2 → ℂ) (i j : Fin 2) :
    rankOneFinTwo ψ i j = ψ i * star (ψ j) :=
  rfl

/-- Every rank-1 matrix `rankOneFinTwo ψ` is Hermitian. -/
lemma isHermitian_rankOneFinTwo (ψ : Fin 2 → ℂ) : (rankOneFinTwo ψ).IsHermitian := by
  ext i j; simp [rankOneFinTwo, Matrix.vecMulVec_apply, mul_comm]

/-- When $\|\psi_0\|^2 + \|\psi_1\|^2 = 1$, `rankOneFinTwo ψ` is a $2 \times 2$ density matrix. -/
lemma isDensityMatrix_rankOneFinTwo {ψ : Fin 2 → ℂ}
    (hψ : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1) :
    (rankOneFinTwo ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  simp only [rankOneFinTwo, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, hψ, Complex.ofReal_one]

private lemma rankOneFinTwo_discriminant_eq {γ : ℝ} {ψ φ : Fin 2 → ℂ}
    (hψ : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1) (hφ : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1) :
    ((‖ψ 0‖ ^ 2 - γ * ‖φ 0‖ ^ 2) - (‖ψ 1‖ ^ 2 - γ * ‖φ 1‖ ^ 2)) ^ 2 +
        4 * ‖ψ 0 * star (ψ 1) - (γ : ℂ) * (φ 0 * star (φ 1))‖ ^ 2 =
      (1 - γ) ^ 2 + 4 * γ * (1 - ‖star (ψ 0) * φ 0 + star (ψ 1) * φ 1‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq] at hψ hφ ⊢
  have hb : Complex.normSq (ψ 0 * star (ψ 1) - (γ : ℂ) * (φ 0 * star (φ 1))) =
      Complex.normSq (ψ 0) * Complex.normSq (ψ 1) +
        γ ^ 2 * (Complex.normSq (φ 0) * Complex.normSq (φ 1)) -
        2 * γ * (ψ 0 * star (ψ 1) * star (φ 0) * φ 1).re := by
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal]
    simp only [Complex.star_def, Complex.normSq_conj]
    have hmul : ψ 0 * (starRingEnd ℂ) (ψ 1) *
          (starRingEnd ℂ) ((γ : ℂ) * (φ 0 * (starRingEnd ℂ) (φ 1))) =
        (γ : ℂ) * (ψ 0 * (starRingEnd ℂ) (ψ 1) * (starRingEnd ℂ) (φ 0) * φ 1) := by
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
      ring
    rw [hmul, Complex.re_ofReal_mul]; ring
  have hf : Complex.normSq (star (ψ 0) * φ 0 + star (ψ 1) * φ 1) =
      Complex.normSq (ψ 0) * Complex.normSq (φ 0) +
        Complex.normSq (ψ 1) * Complex.normSq (φ 1) +
        2 * (ψ 0 * star (ψ 1) * star (φ 0) * φ 1).re := by
    rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul]
    simp only [Complex.star_def, Complex.normSq_conj]
    have hconj : (starRingEnd ℂ) ((starRingEnd ℂ) (ψ 0) * φ 0 *
          (starRingEnd ℂ) ((starRingEnd ℂ) (ψ 1) * φ 1)) =
        ψ 0 * (starRingEnd ℂ) (ψ 1) * (starRingEnd ℂ) (φ 0) * φ 1 := by
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    rw [← hconj, Complex.conj_re]
  rw [hb, hf, show Complex.normSq (ψ 1) = 1 - Complex.normSq (ψ 0) by linarith,
    show Complex.normSq (φ 1) = 1 - Complex.normSq (φ 0) by linarith]
  ring

/-- Exact closed-form quantum hockey-stick divergence between two pure $2 \times 2$ states
`rankOneFinTwo ψ` and `rankOneFinTwo φ` (`main.tex:1254`). -/
theorem hockeyStickDiv_rankOneFinTwo {γ : ℝ} (hγ : 0 ≤ γ) {ψ φ : Fin 2 → ℂ}
    (hψ : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1) (hφ : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1) :
    Matrix.hockeyStickDiv γ (rankOneFinTwo ψ) (rankOneFinTwo φ) =
      pureStateHockeyStickFormula γ (‖star (ψ 0) * φ 0 + star (ψ 1) * φ 1‖ ^ 2) := by
  let a : ℝ := ‖ψ 0‖ ^ 2 - γ * ‖φ 0‖ ^ 2
  let d : ℝ := ‖ψ 1‖ ^ 2 - γ * ‖φ 1‖ ^ 2
  let b : ℂ := ψ 0 * star (ψ 1) - (γ : ℂ) * (φ 0 * star (φ 1))
  have hmat : rankOneFinTwo ψ - (γ : ℂ) • rankOneFinTwo φ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then if j = 0 then (a : ℂ) else b
        else if j = 0 then star b else (d : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rankOneFinTwo, Matrix.vecMulVec_apply, a, d, b, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    ring
  simp only [Matrix.hockeyStickDiv_def, RCLike.ofReal_eq_complex_ofReal, hmat]
  have hpos := Matrix.posPartTrace_fin_two a d b
  have had : a + d = 1 - γ := by dsimp [a, d]; linear_combination hψ - γ * hφ
  have hdisc := rankOneFinTwo_discriminant_eq (γ := γ) hψ hφ
  have hcs : ‖star (ψ 0) * φ 0 + star (ψ 1) * φ 1‖ ≤ 1 := by
    calc ‖star (ψ 0) * φ 0 + star (ψ 1) * φ 1‖
      _ ≤ ‖star (ψ 0) * φ 0‖ + ‖star (ψ 1) * φ 1‖ := norm_add_le _ _
      _ = ‖ψ 0‖ * ‖φ 0‖ + ‖ψ 1‖ * ‖φ 1‖ := by simp
      _ ≤ (‖ψ 0‖ ^ 2 + ‖φ 0‖ ^ 2) / 2 + (‖ψ 1‖ ^ 2 + ‖φ 1‖ ^ 2) / 2 := by
          linarith [sq_nonneg (‖ψ 0‖ - ‖φ 0‖), sq_nonneg (‖ψ 1‖ - ‖φ 1‖)]
      _ = 1 := by linarith
  have hcs_sq : ‖star (ψ 0) * φ 0 + star (ψ 1) * φ 1‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hcs
  have habs_le :
      |1 - γ| ≤ √((1 - γ) ^ 2 + 4 * γ * (1 - ‖star (ψ 0) * φ 0 + star (ψ 1) * φ 1‖ ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hγ) (sub_nonneg.mpr hcs_sq)])
  have hneg_branch : ((a + d) - √((a - d) ^ 2 + 4 * ‖b‖ ^ 2)) / 2 ≤ 0 := by
    rw [had, hdisc]; linarith [le_abs_self (1 - γ)]
  calc (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then if j = 0 then (a : ℂ) else b
          else if j = 0 then star b else (d : ℂ)).posPartTrace
    _ = max 0 (((a + d) + √((a - d) ^ 2 + 4 * ‖b‖ ^ 2)) / 2) +
          max 0 (((a + d) - √((a - d) ^ 2 + 4 * ‖b‖ ^ 2)) / 2) := hpos
    _ = pureStateHockeyStickFormula γ (‖star (ψ 0) * φ 0 + star (ψ 1) * φ 1‖ ^ 2) := by
        rw [max_eq_left hneg_branch, add_zero, had, hdisc, pureStateHockeyStickFormula]
        ring_nf

/-- General finite-dimensional rank-1 pure-state quantum hockey-stick divergence formula via a 2D
Gram–Schmidt isometry into `rankOneFinTwo`: for any normalized vectors $\psi, \varphi : d \to
\mathbb{C}$ and $\gamma \ge 0$,
$E_\gamma(|\psi\rangle\langle\psi| \,\|\, |\varphi\rangle\langle\varphi|) =
\mathrm{pureStateHockeyStickFormula}\,\gamma\,\|\sum_i \overline{\psi_i}\,\varphi_i\|^2$. -/
theorem hockeyStickDiv_vecMulVec_star {d : Type*} [Fintype d] [DecidableEq d] {γ : ℝ} (hγ : 0 ≤ γ)
    {ψ φ : d → ℂ} (hψ : ∑ i : d, ‖ψ i‖ ^ 2 = 1) (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) :
    Matrix.hockeyStickDiv γ (Matrix.vecMulVec ψ (star ψ)) (Matrix.vecMulVec φ (star φ)) =
      pureStateHockeyStickFormula γ (‖∑ i : d, star (ψ i) * φ i‖ ^ 2) := by
  set f : ℂ := ∑ i : d, star (ψ i) * φ i
  set r : d → ℂ := fun i ↦ φ i - f * ψ i
  have hstar_mul_self (v : d → ℂ) (i : d) : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hψ_c : ∑ i : d, star (ψ i) * ψ i = 1 := by
    simp_rw [hstar_mul_self ψ, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  have hφ_c : ∑ i : d, star (φ i) * φ i = 1 := by
    simp_rw [hstar_mul_self φ, ← Complex.ofReal_sum, hφ, Complex.ofReal_one]
  have horth : ∑ i : d, star (ψ i) * r i = 0 := by
    simp only [r, mul_sub, Finset.sum_sub_distrib]
    have hmul : ∑ i : d, star (ψ i) * (f * ψ i) = f * ∑ i : d, star (ψ i) * ψ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, hψ_c, mul_one]
    exact sub_self f
  have horth_symm : ∑ i : d, star (r i) * ψ i = 0 := by
    have hst : star (∑ i : d, star (ψ i) * r i) = 0 := by rw [horth, star_zero]
    simpa [star_sum, star_mul, mul_comm] using hst
  have hpyth : ‖f‖ ^ 2 + ∑ i : d, ‖r i‖ ^ 2 = 1 := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
    have hf_c : ((‖f‖ ^ 2 : ℝ) : ℂ) = star f * f := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hf_c]
    simp_rw [← hstar_mul_self r]
    have hexp (i : d) : star (φ i) * φ i =
        (star f * f) * (star (ψ i) * ψ i) + star f * (star (ψ i) * r i) +
          f * (star (r i) * ψ i) + star (r i) * r i := by
      have hφi : φ i = f * ψ i + r i := by simp [r]
      rw [hφi, star_add, star_mul]
      ring
    have hsum := hφ_c
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hψ_c, horth, horth_symm] at hsum
    simpa using hsum
  by_cases hr0 : ∑ i : d, ‖r i‖ ^ 2 = 0
  · have hr_zero : ∀ i : d, r i = 0 := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖r j‖)).mp hr0 i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hf1 : ‖f‖ ^ 2 = 1 := by linarith
    have hvec_eq : Matrix.vecMulVec φ (star φ) = Matrix.vecMulVec ψ (star ψ) := by
      ext i j
      have hφi : φ i = f * ψ i := sub_eq_zero.mp (hr_zero i)
      have hφj : φ j = f * ψ j := sub_eq_zero.mp (hr_zero j)
      have hff : f * star f = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf1, Complex.ofReal_one]
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, hφi, hφj, star_mul]
      calc f * ψ i * (star (ψ j) * star f) = (f * star f) * (ψ i * star (ψ j)) := by ring
        _ = ψ i * star (ψ j) := by rw [hff, one_mul]
    let V : Matrix d (Fin 1) ℂ := Matrix.of fun i _ ↦ ψ i
    have hV : Vᴴ * V = 1 := by
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simpa [V, Matrix.mul_apply, Complex.star_def] using hψ_c
    have hVV : V * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Vᴴ = Matrix.vecMulVec ψ (star ψ) := by
      ext i j
      simp [V, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [hvec_eq, ← hVV, Matrix.hockeyStickDiv_conj_of_conjTranspose_mul_self hV,
      Matrix.hockeyStickDiv_def]
    have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℂ) - (γ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        Matrix.diagonal fun _ : Fin 1 ↦ (RCLike.ofReal (1 - γ) : ℂ) := by
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simp
    rw [RCLike.ofReal_eq_complex_ofReal, hdiag,
      Matrix.posPartTrace_diagonal (fun _ : Fin 1 ↦ 1 - γ), Fin.sum_univ_one,
      hf1, pureStateHockeyStickFormula, sub_self, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (1 - γ) with hpos | hneg
    · rw [abs_of_nonneg hpos, max_comm]; ring_nf
    · rw [abs_of_neg hneg, max_comm]; ring_nf; rw [max_eq_left hneg.le, max_self]
  · have hr_pos : 0 < ∑ i : d, ‖r i‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hr0)
    set s : ℝ := √(∑ i : d, ‖r i‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
    have hs_sq : s ^ 2 = ∑ i : d, ‖r i‖ ^ 2 := Real.sq_sqrt hr_pos.le
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    let e₁ : d → ℂ := fun i ↦ r i / (s : ℂ)
    let W : Matrix d (Fin 2) ℂ := Matrix.of fun i k ↦ if k = 0 then ψ i else e₁ i
    have hW : Wᴴ * W = 1 := by
      ext a b
      fin_cases a <;> fin_cases b
      · simpa [W, Matrix.mul_apply, Complex.star_def] using hψ_c
      · simp only [W, e₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, ↓reduceIte, Matrix.one_apply]
        calc ∑ i : d, star (ψ i) * (r i / (s : ℂ))
          _ = (∑ i : d, star (ψ i) * r i) / (s : ℂ) := by
              simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
          _ = 0 := by rw [horth, zero_div]
      · simp only [W, e₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.one_apply]
        calc ∑ i : d, star (r i / (s : ℂ)) * ψ i
          _ = (∑ i : d, star (r i) * ψ i) / (s : ℂ) := by
              have hst (i : d) : star (r i / (s : ℂ)) * ψ i = (star (r i) * ψ i) / (s : ℂ) := by
                simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]; ring
              simp_rw [hst, ← Finset.sum_div]
          _ = 0 := by rw [horth_symm, zero_div]
      · simp only [W, e₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.one_apply]
        have hterm (i : d) : star (r i / (s : ℂ)) * (r i / (s : ℂ)) =
            ((‖r i‖ ^ 2 : ℝ) : ℂ) / ((s : ℂ) ^ 2) := by
          have hrr := hstar_mul_self r i
          simp only [Complex.star_def, map_div₀, Complex.conj_ofReal] at hrr ⊢
          calc (starRingEnd ℂ) (r i) / (s : ℂ) * (r i / (s : ℂ))
            _ = ((starRingEnd ℂ) (r i) * r i) / ((s : ℂ) ^ 2) := by ring
            _ = ((‖r i‖ ^ 2 : ℝ) : ℂ) / ((s : ℂ) ^ 2) := by rw [hrr]
        simp_rw [hterm, ← Finset.sum_div, ← Complex.ofReal_sum, ← hs_sq, Complex.ofReal_pow,
          div_self (pow_ne_zero 2 hs_ne)]
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := ![f, (s : ℂ)]
    have hu : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by simp [u]
    have hv : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, hs_sq, hpyth]
    have hWψ : Matrix.vecMulVec ψ (star ψ) = W * rankOneFinTwo u * Wᴴ := by
      ext i j
      simp only [W, rankOneFinTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      simp [u]
    have hWφ : Matrix.vecMulVec φ (star φ) = W * rankOneFinTwo v * Wᴴ := by
      have hφ_eq (i : d) : φ i = ψ i * f + e₁ i * (s : ℂ) := by
        simp only [e₁, div_mul_cancel₀ _ hs_ne, r]; ring
      ext i j
      simp only [W, v, rankOneFinTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [hφ_eq i, hφ_eq j, star_add, star_mul, star_mul]
      ring
    rw [hWψ, hWφ, Matrix.hockeyStickDiv_conj_of_conjTranspose_mul_self hW,
      hockeyStickDiv_rankOneFinTwo hγ hu hv]
    simp [u, v]

end QuantumDP

/-! ### Section 2.4: Interpretation of Differential Privacy in Sensing -/

section DPInSensing

private lemma probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    P.real Aᶜ = 1 - P.real A := by
  rw [measureReal_compl hA, probReal_univ]

/-- Adversarial hypothesis-testing success probability under equal prior $1/2$ on $H_0$ (transcript
law $P$) and $H_1$ (transcript law $Q$) with acceptance region $A_0$ for $H_0$
(Section 2.4, `main.tex:606`):
$p_{\mathrm{succ}} = \frac{1}{2} P(A_0) + \frac{1}{2} Q(A_0^c)$. -/
noncomputable def hypothesisSuccProb {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) (A₀ : Set Ω) : ℝ :=
  (1 / 2 : ℝ) * (P.real A₀ + Q.real A₀ᶜ)

/-- Equivalent form $p_{\mathrm{succ}} = \frac{1}{2}(1 + P(A_0) - Q(A_0))$ for a probability
measure $Q$ and measurable acceptance set $A_0$ (`main.tex:607`). -/
theorem hypothesisSuccProb_eq_half_add_sub {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure Q] {A₀ : Set Ω} (hA₀ : MeasurableSet A₀) :
    hypothesisSuccProb P Q A₀ = (1 / 2 : ℝ) * (1 + (P.real A₀ - Q.real A₀)) := by
  rw [hypothesisSuccProb, probReal_compl_eq Q hA₀]
  ring

/-- Distinguishing-advantage bound for $(\varepsilon, \delta)$-indistinguishable transcript
distributions $P, Q$ on any measurable decision region $A_0$ (`main.tex:611`):
$P(A_0) - Q(A_0) \le \frac{e^\varepsilon - 1 + 2\delta}{e^\varepsilon + 1}$. -/
theorem dp_event_diff_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hPQ : InformationTheory.IsApproxIndistinguishable ε δ P Q)
    {A₀ : Set Ω} (hA₀ : MeasurableSet A₀) :
    P.real A₀ - Q.real A₀ ≤ (Real.exp ε - 1 + 2 * δ) / (Real.exp ε + 1) := by
  have h1 : P.real A₀ ≤ Real.exp ε * Q.real A₀ + δ :=
    (hPQ.approxIndistinguishableReal hA₀).1
  have h2 : Q.real A₀ᶜ ≤ Real.exp ε * P.real A₀ᶜ + δ :=
    (hPQ.symm.approxIndistinguishableReal hA₀.compl).1
  rw [probReal_compl_eq Q hA₀, probReal_compl_eq P hA₀] at h2
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  rw [le_div_iff₀ hden]
  nlinarith

/-- Adversarial hypothesis-testing success probability bound under
$(\varepsilon, \delta)$-differential privacy (`main.tex:615`):
$p_{\mathrm{succ}} \le \frac{e^\varepsilon + \delta}{1 + e^\varepsilon}$. -/
theorem dp_hypothesis_succ_prob_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hPQ : InformationTheory.IsApproxIndistinguishable ε δ P Q)
    {A₀ : Set Ω} (hA₀ : MeasurableSet A₀) :
    hypothesisSuccProb P Q A₀ ≤ (Real.exp ε + δ) / (1 + Real.exp ε) := by
  rw [hypothesisSuccProb_eq_half_add_sub P Q hA₀]
  have hdiff := dp_event_diff_le hPQ hA₀
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hiden : 0 < 1 + Real.exp ε := by linarith [Real.exp_pos ε]
  have hcalc : (1 / 2 : ℝ) * (1 + (Real.exp ε - 1 + 2 * δ) / (Real.exp ε + 1)) =
      (Real.exp ε + δ) / (1 + Real.exp ε) := by
    field_simp [hden.ne', hiden.ne']
    ring
  linarith

/-- Specialization of `dp_hypothesis_succ_prob_le` to pure $\varepsilon$-differential privacy
($\delta = 0$, `main.tex:621`):
$p_{\mathrm{succ}} \le \frac{e^\varepsilon}{1 + e^\varepsilon}$. -/
theorem pure_dp_hypothesis_succ_prob_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hPQ : InformationTheory.IsApproxIndistinguishable ε 0 P Q)
    {A₀ : Set Ω} (hA₀ : MeasurableSet A₀) :
    hypothesisSuccProb P Q A₀ ≤ Real.exp ε / (1 + Real.exp ε) := by
  simpa using dp_hypothesis_succ_prob_le hPQ hA₀

/-- Multi-query scaled hypothesis-testing success probability bound (`main.tex:637`): if $k$
distinct queries $M_1, \dots, M_k$ are each $(\varepsilon_0 d / \Delta, \delta_0)$-differentially
private on neighboring datasets $D \sim D'$, then for any measurable transcript event $A_0$,
$p_{\mathrm{succ}} \le \frac{e^{k \varepsilon_0 d / \Delta} + k \delta_0}
{1 + e^{k \varepsilon_0 d / \Delta}}$. -/
theorem multi_query_scaled_succ_prob_le {X : Type*} {k n : ℕ} {Y : Fin k → Type*}
    [∀ j, MeasurableSpace (Y j)]
    {M : ∀ j : Fin k, (Fin n → X) → Measure (Y j)} {ε₀ δ₀ d Δ : ℝ}
    (hProb : ∀ j D, IsProbabilityMeasure (M j D))
    (hDP : ∀ j, InformationTheory.IsDifferentiallyPrivate (M j) (ε₀ * d / Δ) δ₀)
    {D D' : Fin n → X} (hAdj : InformationTheory.AdjacentDatasets D D')
    {A₀ : Set (∀ j, Y j)} (hA₀ : MeasurableSet A₀) :
    hypothesisSuccProb (Measure.pi fun j ↦ M j D) (Measure.pi fun j ↦ M j D') A₀ ≤
      (Real.exp ((k : ℝ) * ε₀ * d / Δ) + (k : ℝ) * δ₀) /
        (1 + Real.exp ((k : ℝ) * ε₀ * d / Δ)) := by
  have _ : ∀ j, IsProbabilityMeasure (M j D) := fun j ↦ hProb j D
  have _ : ∀ j, IsProbabilityMeasure (M j D') := fun j ↦ hProb j D'
  have hComp := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp
    (composition_dp_const hProb hDP) D D' hAdj
  have hEq : (k : ℝ) * (ε₀ * d / Δ) = (k : ℝ) * ε₀ * d / Δ := by ring
  rw [hEq] at hComp
  exact dp_hypothesis_succ_prob_le hComp hA₀

end DPInSensing

end Papers.arxiv_2607_06521
