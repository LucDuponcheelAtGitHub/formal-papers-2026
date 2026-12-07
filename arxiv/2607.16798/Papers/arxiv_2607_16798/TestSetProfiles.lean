module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Fasano, C. Piermarini, M. Roma,
   "Benchmarking Optimization Algorithms with Quality Profiles and Test Set Profiles",
   arXiv:2607.16798, https://arxiv.org/abs/2607.16798. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QualityProfile
public import PaperLib.Statistics.Resampling.Bootstrap
public import PaperLib.Probability.Concentration.MartingaleBernstein
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Test Set Profiles and Bootstrap Variance

Formalization of test set profiles for assessing benchmark suite reliability and solver
robustness via nonparametric bootstrap resampling (`arXiv:2607.16798`, Section 4), together with
the stochastic quality profile random variable (Section 5, Eq. (5.1)).

## Main declarations

- Indexed and power-scaled quality profiles for resampled problem suites:
  `Papers.arxiv_2607_16798.indexedQualityProfile`,
  `Papers.arxiv_2607_16798.indexedQualityProfile_eq_qualityProfile`,
  `Papers.arxiv_2607_16798.indexedScaledQualityProfile`.
- Empirical bootstrap variance (test set profile) and boundary vanishing results:
  `Papers.arxiv_2607_16798.testSetProfile`,
  `Papers.arxiv_2607_16798.testSetProfile_nonneg`,
  `Papers.arxiv_2607_16798.testSetProfile_eq_zero_of_const`,
  `Papers.arxiv_2607_16798.testSetProfile_eq_zero_at_one_of_all_solved`,
  `Papers.arxiv_2607_16798.testSetProfile_eq_zero_at_zero_of_none_optimal`.
- Exact nonparametric bootstrap expectation, variance `q * (1 - q) / m`, sample-size monotonicity,
  pairwise robustness comparison, and McDiarmid exponential tail bound:
  `Papers.arxiv_2607_16798.integral_bootstrap_indexedQualityProfile`,
  `Papers.arxiv_2607_16798.variance_bootstrap_indexedQualityProfile`,
  `Papers.arxiv_2607_16798.variance_bootstrap_indexedQualityProfile_le_quarter_div`,
  `Papers.arxiv_2607_16798.variance_bootstrap_indexedQualityProfile_antitone_card`,
  `Papers.arxiv_2607_16798.variance_bootstrap_indexedQualityProfile_lt_iff`,
  `Papers.arxiv_2607_16798.measureReal_bootstrap_indexedQualityProfile_tail_le`.
- Stochastic quality profile random variable (`N(0, 1)` Gaussian perturbation) and concrete
  witnesses:
  `Papers.arxiv_2607_16798.stochasticQualityProfile`,
  `Papers.arxiv_2607_16798.integral_stochasticQualityProfile_gaussian`,
  `Papers.arxiv_2607_16798.stochasticQualityProfile_gaussian_witness`,
  `Papers.arxiv_2607_16798.testSetProfile_fin2_witness`.

## Axiom footprint

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_16798

open Optimization ProbabilityTheory MeasureTheory

/-! ### Section 1: Indexed and Power-Scaled Quality Profiles -/

section IndexedQualityProfile

variable {σ ι κ : Type*} [Fintype κ] (prob : κ → ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)

/-- Quality profile of solver `s` at relative tolerance `τ` over an indexed problem suite
`prob : κ → ι` (allowing repeated problems under resampling with replacement). -/
noncomputable def indexedQualityProfile (s : σ) (τ : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun j : κ ↦ solves s (prob j) ∧
    fVal s (prob j) - fRef (prob j) ≤ τ * (fInit (prob j) - fRef (prob j)))).card : ℝ) /
    (Fintype.card κ : ℝ)

/-- Defining formula for `indexedQualityProfile`. -/
theorem indexedQualityProfile_def (s : σ) (τ : ℝ)
    [DecidablePred (fun j : κ ↦ solves s (prob j) ∧
      fVal s (prob j) - fRef (prob j) ≤ τ * (fInit (prob j) - fRef (prob j)))] :
    indexedQualityProfile prob solves fVal fInit fRef s τ =
      ((Finset.univ.filter (fun j : κ ↦ solves s (prob j) ∧
        fVal s (prob j) - fRef (prob j) ≤ τ * (fInit (prob j) - fRef (prob j)))).card : ℝ) /
        (Fintype.card κ : ℝ) := by
  unfold indexedQualityProfile
  congr 3; ext j; simp

/-- Nonnegativity of `indexedQualityProfile`. -/
theorem indexedQualityProfile_nonneg (s : σ) (τ : ℝ) :
    0 ≤ indexedQualityProfile prob solves fVal fInit fRef s τ := by
  classical
  rw [indexedQualityProfile_def]
  positivity

/-- Upper bound `indexedQualityProfile ≤ 1`. -/
theorem indexedQualityProfile_le_one (s : σ) (τ : ℝ) :
    indexedQualityProfile prob solves fVal fInit fRef s τ ≤ 1 := by
  classical
  rw [indexedQualityProfile_def]
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero, zero_le_one]
  · rw [div_le_one (Nat.cast_pos.2 hpos)]
    exact_mod_cast Finset.card_filter_le Finset.univ _

/-- Monotonicity of `indexedQualityProfile` in `τ` when `fRef (prob j) ≤ fInit (prob j)` for all
`j : κ`. -/
theorem indexedQualityProfile_mono {s : σ} (hgap : ∀ j : κ, fRef (prob j) ≤ fInit (prob j)) :
    Monotone (indexedQualityProfile prob solves fVal fInit fRef s) := by
  classical
  intro τ₁ τ₂ hτ
  rw [indexedQualityProfile_def, indexedQualityProfile_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun j hj ↦ ?_))
    (Nat.cast_nonneg _)
  rcases Finset.mem_filter.1 hj with ⟨hju, hsol, hle⟩
  exact Finset.mem_filter.2 ⟨hju, hsol, le_trans hle
    (mul_le_mul_of_nonneg_right hτ (sub_nonneg.2 (hgap j)))⟩

/-- When `κ` is nonempty and `s` solves every indexed problem with descent and
`fRef (prob j) ≤ fInit (prob j)`, `indexedQualityProfile ... s τ = 1` for all `τ ≥ 1`. -/
theorem indexedQualityProfile_eq_one_of_one_le [Nonempty κ] {s : σ} {τ : ℝ}
    (hsol : ∀ j : κ, solves s (prob j)) (hgap : ∀ j : κ, fRef (prob j) ≤ fInit (prob j))
    (hdesc : ∀ j : κ, fVal s (prob j) ≤ fInit (prob j)) (hτ : 1 ≤ τ) :
    indexedQualityProfile prob solves fVal fInit fRef s τ = 1 := by
  classical
  rw [indexedQualityProfile_def]
  have hfilt : (Finset.univ.filter (fun j : κ ↦ solves s (prob j) ∧
      fVal s (prob j) - fRef (prob j) ≤ τ * (fInit (prob j) - fRef (prob j)))) = Finset.univ := by
    refine Finset.filter_true_of_mem fun j _ ↦ ⟨hsol j, ?_⟩
    have h1 : fVal s (prob j) - fRef (prob j) ≤ 1 * (fInit (prob j) - fRef (prob j)) := by
      linarith [hdesc j]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hτ (sub_nonneg.2 (hgap j)))
  rw [hfilt, Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- At `τ = 0`, if `fRef (prob j) < fVal s (prob j)` on every solved problem, then
`indexedQualityProfile ... s 0 = 0`. -/
theorem indexedQualityProfile_zero_eq_zero {s : σ}
    (hstrict : ∀ j : κ, solves s (prob j) → fRef (prob j) < fVal s (prob j)) :
    indexedQualityProfile prob solves fVal fInit fRef s 0 = 0 := by
  classical
  rw [indexedQualityProfile_def]
  have hemp : (Finset.univ.filter (fun j : κ ↦ solves s (prob j) ∧
      fVal s (prob j) - fRef (prob j) ≤ 0 * (fInit (prob j) - fRef (prob j)))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ ⟨hsol, hle⟩
    have := hstrict j hsol
    linarith
  rw [hemp]
  simp

/-- Reindexing an indexed problem suite along an equivalence `e : κ' ≃ κ` leaves
`indexedQualityProfile` unchanged. -/
theorem indexedQualityProfile_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (s : σ) (τ : ℝ) :
    indexedQualityProfile (prob ∘ e) solves fVal fInit fRef s τ =
      indexedQualityProfile prob solves fVal fInit fRef s τ := by
  classical
  rw [indexedQualityProfile_def, indexedQualityProfile_def, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ by
      rcases Finset.mem_filter.1 hj with ⟨_, hp⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun k hk ↦ ⟨e.symm k, by
      rcases Finset.mem_filter.1 hk with ⟨_, hp⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hp⟩, e.apply_symm_apply k⟩)

/-- Connecting `indexedQualityProfile` over `Subtype.val : P → ι` to
`Optimization.qualityProfile P`. -/
theorem indexedQualityProfile_subtypeVal_eq_qualityProfile (P : Finset ι) (s : σ) (τ : ℝ) :
    indexedQualityProfile (Subtype.val : P → ι) solves fVal fInit fRef s τ =
      qualityProfile P solves fVal fInit fRef s τ := by
  classical
  rw [indexedQualityProfile_def, qualityProfile_def P solves fVal fInit fRef s τ, Fintype.card_coe]
  congr 2
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_filter.2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ by
      rcases Finset.mem_filter.1 hp with ⟨hpP, hcond⟩
      exact ⟨⟨p, hpP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcond⟩, rfl⟩)

/-- Connecting `indexedQualityProfile` over a bijective enumeration `e : κ ≃ P` to
`Optimization.qualityProfile P`. -/
theorem indexedQualityProfile_eq_qualityProfile (P : Finset ι) (e : κ ≃ P) (s : σ) (τ : ℝ) :
    indexedQualityProfile (fun j : κ ↦ (e j : ι)) solves fVal fInit fRef s τ =
      qualityProfile P solves fVal fInit fRef s τ := by
  have hcomp : (fun j : κ ↦ (e j : ι)) = (Subtype.val : P → ι) ∘ e := rfl
  rw [hcomp, indexedQualityProfile_comp_equiv, indexedQualityProfile_subtypeVal_eq_qualityProfile]

/-- Power-scaled quality profile `[Q_s(τ^{r₁})]^{r₂}` over an indexed problem suite
`prob : κ → ι`. -/
noncomputable def indexedScaledQualityProfile (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) : ℝ :=
  (indexedQualityProfile prob solves fVal fInit fRef s (τ ^ r₁)) ^ r₂

/-- Defining formula for `indexedScaledQualityProfile`. -/
theorem indexedScaledQualityProfile_def (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    indexedScaledQualityProfile prob solves fVal fInit fRef r₁ r₂ s τ =
      (indexedQualityProfile prob solves fVal fInit fRef s (τ ^ r₁)) ^ r₂ := by
  unfold indexedScaledQualityProfile; rfl

/-- Nonnegativity of `indexedScaledQualityProfile`. -/
theorem indexedScaledQualityProfile_nonneg (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    0 ≤ indexedScaledQualityProfile prob solves fVal fInit fRef r₁ r₂ s τ :=
  Real.rpow_nonneg (indexedQualityProfile_nonneg prob solves fVal fInit fRef s _) r₂

/-- Upper bound `indexedScaledQualityProfile ≤ 1` when `0 ≤ r₂`. -/
theorem indexedScaledQualityProfile_le_one {r₂ : ℝ} (hr₂ : 0 ≤ r₂) (r₁ : ℝ) (s : σ) (τ : ℝ) :
    indexedScaledQualityProfile prob solves fVal fInit fRef r₁ r₂ s τ ≤ 1 :=
  Real.rpow_le_one (indexedQualityProfile_nonneg prob solves fVal fInit fRef s _)
    (indexedQualityProfile_le_one prob solves fVal fInit fRef s _) hr₂

/-- Connecting `indexedScaledQualityProfile` along `e : κ ≃ P` to
`Optimization.scaledQualityProfile P`. -/
theorem indexedScaledQualityProfile_eq_scaledQualityProfile (P : Finset ι) (e : κ ≃ P)
    (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    indexedScaledQualityProfile (fun j : κ ↦ (e j : ι)) solves fVal fInit fRef r₁ r₂ s τ =
      scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ := by
  rw [indexedScaledQualityProfile_def, scaledQualityProfile_def,
    indexedQualityProfile_eq_qualityProfile]

end IndexedQualityProfile

/-! ### Section 2: Test Set Profiles (Empirical Bootstrap Variance) -/

section TestSetProfile

variable {σ ι β γ : Type*} [Fintype β]

/-- Test set profile `σ_s^2(τ)` of solver `s` at relative tolerance `τ`: empirical variance of
power-scaled quality profiles `{[Q_s^{(c)}(τ^{r₁})]^{r₂}}` across bootstrap resampling cycles
`c ∈ cycles`. -/
noncomputable def testSetProfile (cycles : Finset γ) (bootProb : γ → β → ι)
    (solves : σ → ι → Prop) (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)
    (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) : ℝ :=
  empiricalVariance cycles
    (fun c ↦ indexedScaledQualityProfile (bootProb c) solves fVal fInit fRef r₁ r₂ s τ)

/-- Defining formula for `testSetProfile`. -/
theorem testSetProfile_def (cycles : Finset γ) (bootProb : γ → β → ι)
    (solves : σ → ι → Prop) (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)
    (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    testSetProfile cycles bootProb solves fVal fInit fRef r₁ r₂ s τ =
      empiricalVariance cycles
        (fun c ↦ indexedScaledQualityProfile (bootProb c) solves fVal fInit fRef r₁ r₂ s τ) := by
  unfold testSetProfile; rfl

/-- Nonnegativity of `testSetProfile`. -/
theorem testSetProfile_nonneg (cycles : Finset γ) (bootProb : γ → β → ι)
    (solves : σ → ι → Prop) (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)
    (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    0 ≤ testSetProfile cycles bootProb solves fVal fInit fRef r₁ r₂ s τ := by
  rw [testSetProfile_def, empiricalVariance_def]
  positivity

/-- If all bootstrap cycles yield the same power-scaled quality profile value, then
`testSetProfile` vanishes identically. -/
theorem testSetProfile_eq_zero_of_const (cycles : Finset γ) (bootProb : γ → β → ι)
    (solves : σ → ι → Prop) (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)
    (r₁ r₂ : ℝ) (s : σ) (τ : ℝ)
    (hconst : ∀ c ∈ cycles, ∀ c' ∈ cycles,
      indexedScaledQualityProfile (bootProb c) solves fVal fInit fRef r₁ r₂ s τ =
        indexedScaledQualityProfile (bootProb c') solves fVal fInit fRef r₁ r₂ s τ) :
    testSetProfile cycles bootProb solves fVal fInit fRef r₁ r₂ s τ = 0 := by
  rw [testSetProfile_def, empiricalVariance_def]
  rcases cycles.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · simp
  · set g : γ → ℝ := fun c ↦
      indexedScaledQualityProfile (bootProb c) solves fVal fInit fRef r₁ r₂ s τ
    have hcard : (cycles.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.Nonempty.card_pos ⟨c₀, hc₀⟩).ne'
    have hmean : (∑ j ∈ cycles, g j) / (cycles.card : ℝ) = g c₀ := by
      have hsum : ∑ j ∈ cycles, g j = ∑ _ ∈ cycles, g c₀ :=
        Finset.sum_congr rfl fun j hj ↦ hconst j hj c₀ hc₀
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
    rw [hmean]
    have hsq : ∑ c ∈ cycles, (g c - g c₀) ^ 2 = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hc_eq : g c = g c₀ := hconst c hc c₀ hc₀
        rw [hc_eq, sub_self, sq, mul_zero]
    rw [hsq, zero_div]

/-- When solver `s` solves every problem in `P` with descent `fVal s p ≤ fInit p` and
`fRef p ≤ fInit p`, and every bootstrap sample `bootProb c` takes values in `P`, the test set
profile vanishes at `τ = 1`. -/
theorem testSetProfile_eq_zero_at_one_of_all_solved (P : Finset ι) (cycles : Finset γ)
    (bootProb : γ → β → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (r₁ r₂ : ℝ) (s : σ)
    (hmem : ∀ c ∈ cycles, ∀ i : β, bootProb c i ∈ P)
    (hsol : ∀ p ∈ P, solves s p) (hgap : ∀ p ∈ P, fRef p ≤ fInit p)
    (hdesc : ∀ p ∈ P, fVal s p ≤ fInit p) :
    testSetProfile cycles bootProb solves fVal fInit fRef r₁ r₂ s 1 = 0 := by
  classical
  refine testSetProfile_eq_zero_of_const cycles bootProb solves fVal fInit fRef r₁ r₂ s 1
    fun c hc c' hc' ↦ ?_
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp [indexedScaledQualityProfile_def, indexedQualityProfile_def, Fintype.card_eq_zero]
  · rw [indexedScaledQualityProfile_def, indexedScaledQualityProfile_def, Real.one_rpow,
      indexedQualityProfile_eq_one_of_one_le (bootProb c) solves fVal fInit fRef
        (fun i ↦ hsol _ (hmem c hc i)) (fun i ↦ hgap _ (hmem c hc i))
        (fun i ↦ hdesc _ (hmem c hc i)) le_rfl,
      indexedQualityProfile_eq_one_of_one_le (bootProb c') solves fVal fInit fRef
        (fun i ↦ hsol _ (hmem c' hc' i)) (fun i ↦ hgap _ (hmem c' hc' i))
        (fun i ↦ hdesc _ (hmem c' hc' i)) le_rfl]

/-- When `0 < r₁` and solver `s` never attains `fRef p` on any solved problem in `P`
(`fRef p < fVal s p`), and every bootstrap sample `bootProb c` takes values in `P`, the test set
profile vanishes at `τ = 0`. -/
theorem testSetProfile_eq_zero_at_zero_of_none_optimal (P : Finset ι) (cycles : Finset γ)
    (bootProb : γ → β → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) (s : σ)
    (hmem : ∀ c ∈ cycles, ∀ i : β, bootProb c i ∈ P)
    (hstrict : ∀ p ∈ P, solves s p → fRef p < fVal s p) :
    testSetProfile cycles bootProb solves fVal fInit fRef r₁ r₂ s 0 = 0 := by
  refine testSetProfile_eq_zero_of_const cycles bootProb solves fVal fInit fRef r₁ r₂ s 0
    fun c hc c' hc' ↦ ?_
  rw [indexedScaledQualityProfile_def, indexedScaledQualityProfile_def,
    Real.zero_rpow hr₁.ne',
    indexedQualityProfile_zero_eq_zero (bootProb c) solves fVal fInit fRef
      (fun i hsol ↦ hstrict _ (hmem c hc i) hsol),
    indexedQualityProfile_zero_eq_zero (bootProb c') solves fVal fInit fRef
      (fun i hsol ↦ hstrict _ (hmem c' hc' i) hsol)]

end TestSetProfile

/-! ### Section 3: Exact Theoretical Bootstrap Moments and Sample-Size Monotonicity -/

section BootstrapMoments

private noncomputable def solvedWithinIndicator {σ ι : Type*} (solves : σ → ι → Prop)
    (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) (p : ι) : ℝ := by
  classical
  exact if solves s p ∧ fVal s p - fRef p ≤ τ * (fInit p - fRef p) then 1 else 0

private lemma indexedQualityProfile_eq_inv_card_sum {σ ι κ : Type*} [Fintype κ]
    (prob : κ → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) :
    indexedQualityProfile prob solves fVal fInit fRef s τ =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ j : κ, solvedWithinIndicator solves fVal fInit fRef s τ (prob j) := by
  classical
  rw [indexedQualityProfile_def]
  unfold solvedWithinIndicator
  have hsum : (∑ j : κ,
      (if solves s (prob j) ∧ fVal s (prob j) - fRef (prob j) ≤ τ * (fInit (prob j) - fRef (prob j))
        then (1 : ℝ) else 0)) =
      ((Finset.univ.filter (fun j : κ ↦ solves s (prob j) ∧
        fVal s (prob j) - fRef (prob j) ≤ τ * (fInit (prob j) - fRef (prob j)))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, div_eq_inv_mul]

private lemma solvedWithinIndicator_sq {σ ι : Type*} (solves : σ → ι → Prop)
    (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) (p : ι) :
    (solvedWithinIndicator solves fVal fInit fRef s τ p) ^ 2 =
      solvedWithinIndicator solves fVal fInit fRef s τ p := by
  unfold solvedWithinIndicator
  split_ifs <;> norm_num

private lemma abs_solvedWithinIndicator_sub_le_one {σ ι : Type*} (solves : σ → ι → Prop)
    (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) (p q : ι) :
    |solvedWithinIndicator solves fVal fInit fRef s τ p -
      solvedWithinIndicator solves fVal fInit fRef s τ q| ≤ 1 := by
  unfold solvedWithinIndicator
  split_ifs <;> norm_num

variable {σ ι κ : Type*} [Fintype κ] [Nonempty κ]
  [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Under the nonparametric bootstrap sample law `bootstrapSampleLaw (Fin m) prob`, the
expected bootstrap quality profile equals the observed suite quality profile `Q_s(τ)`. -/
theorem integral_bootstrap_indexedQualityProfile {m : ℕ} (hm : 0 < m)
    (prob : κ → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) :
    ∫ y : Fin m → ι, indexedQualityProfile y solves fVal fInit fRef s τ
        ∂bootstrapSampleLaw (Fin m) prob =
      indexedQualityProfile prob solves fVal fInit fRef s τ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simp_rw [indexedQualityProfile_eq_inv_card_sum]
  exact integral_sampleMean_bootstrapSampleLaw Measurable.of_discrete prob

/-- Under `bootstrapSampleLaw (Fin m) prob`, the exact theoretical bootstrap variance of the
quality profile `Q_s(τ)` equals `q * (1 - q) / m`, where
`q = indexedQualityProfile prob solves fVal fInit fRef s τ`. -/
theorem variance_bootstrap_indexedQualityProfile {m : ℕ} (hm : 0 < m)
    (prob : κ → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) :
    Var[fun y : Fin m → ι ↦ indexedQualityProfile y solves fVal fInit fRef s τ;
        bootstrapSampleLaw (Fin m) prob] =
      let q := indexedQualityProfile prob solves fVal fInit fRef s τ
      q * (1 - q) / (m : ℝ) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  dsimp only
  simp_rw [indexedQualityProfile_eq_inv_card_sum]
  rw [variance_sampleMean_bootstrapSampleLaw Measurable.of_discrete prob]
  set g : ι → ℝ := solvedWithinIndicator solves fVal fInit fRef s τ
  set q : ℝ := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, g (prob l)
  have hκne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_g : ∑ j : κ, g (prob j) = (Fintype.card κ : ℝ) * q := by
    dsimp only [q]
    field_simp [hκne]
  have hterm : ∀ j : κ, (g (prob j) - q) ^ 2 = g (prob j) - 2 * q * g (prob j) + q ^ 2 := by
    intro j
    have hsq := solvedWithinIndicator_sq solves fVal fInit fRef s τ (prob j)
    calc (g (prob j) - q) ^ 2
        = (g (prob j)) ^ 2 - 2 * q * g (prob j) + q ^ 2 := by ring
      _ = g (prob j) - 2 * q * g (prob j) + q ^ 2 := by rw [hsq]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_g,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  field_simp [hκne, hmne]
  ring

/-- Universal upper bound `Var[...] ≤ 1 / (4 * m)` on the bootstrap variance of the quality
profile. -/
theorem variance_bootstrap_indexedQualityProfile_le_quarter_div {m : ℕ} (hm : 0 < m)
    (prob : κ → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) :
    Var[fun y : Fin m → ι ↦ indexedQualityProfile y solves fVal fInit fRef s τ;
        bootstrapSampleLaw (Fin m) prob] ≤ 1 / (4 * (m : ℝ)) := by
  rw [variance_bootstrap_indexedQualityProfile hm]
  dsimp only
  set q : ℝ := indexedQualityProfile prob solves fVal fInit fRef s τ
  have hq : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  rw [div_le_div_iff₀ hm_pos (by positivity)]
  nlinarith

/-- Sample-size monotonicity of the bootstrap quality-profile variance: larger benchmark resample
sizes `m₁ ≤ m₂` yield smaller or equal variance `Var_{m₂} ≤ Var_{m₁}`. -/
theorem variance_bootstrap_indexedQualityProfile_antitone_card {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂)
    (prob : κ → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) :
    Var[fun y : Fin m₂ → ι ↦ indexedQualityProfile y solves fVal fInit fRef s τ;
        bootstrapSampleLaw (Fin m₂) prob] ≤
      Var[fun y : Fin m₁ → ι ↦ indexedQualityProfile y solves fVal fInit fRef s τ;
          bootstrapSampleLaw (Fin m₁) prob] := by
  have hm₁_pos : 0 < m₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one hm₁
  have hm₂_pos : 0 < m₂ := Nat.lt_of_lt_of_le hm₁_pos hm
  rw [variance_bootstrap_indexedQualityProfile hm₁_pos,
    variance_bootstrap_indexedQualityProfile hm₂_pos]
  dsimp only
  set q : ℝ := indexedQualityProfile prob solves fVal fInit fRef s τ
  have hq_nonneg : 0 ≤ q * (1 - q) := mul_nonneg
    (indexedQualityProfile_nonneg prob solves fVal fInit fRef s τ)
    (sub_nonneg.2 (indexedQualityProfile_le_one prob solves fVal fInit fRef s τ))
  exact div_le_div_of_nonneg_left hq_nonneg (Nat.cast_pos.2 hm₁_pos) (Nat.cast_le.2 hm)

/-- Strict sample-size monotonicity when `0 < q < 1` and `1 ≤ m₁ < m₂`. -/
theorem variance_bootstrap_indexedQualityProfile_strictAnti_card {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂)
    (prob : κ → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ)
    (hq0 : 0 < indexedQualityProfile prob solves fVal fInit fRef s τ)
    (hq1 : indexedQualityProfile prob solves fVal fInit fRef s τ < 1) :
    Var[fun y : Fin m₂ → ι ↦ indexedQualityProfile y solves fVal fInit fRef s τ;
        bootstrapSampleLaw (Fin m₂) prob] <
      Var[fun y : Fin m₁ → ι ↦ indexedQualityProfile y solves fVal fInit fRef s τ;
          bootstrapSampleLaw (Fin m₁) prob] := by
  have hm₁_pos : 0 < m₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one hm₁
  have hm₂_pos : 0 < m₂ := Nat.lt_trans hm₁_pos hm
  rw [variance_bootstrap_indexedQualityProfile hm₁_pos,
    variance_bootstrap_indexedQualityProfile hm₂_pos]
  dsimp only
  have hq_pos : 0 < indexedQualityProfile prob solves fVal fInit fRef s τ *
      (1 - indexedQualityProfile prob solves fVal fInit fRef s τ) :=
    mul_pos hq0 (sub_pos.2 hq1)
  exact div_lt_div_of_pos_left hq_pos (Nat.cast_pos.2 hm₁_pos) (Nat.cast_lt.2 hm)

/-- Pairwise bootstrap variance comparison between solvers `s` and `t`:
`σ_s^2(τ) < σ_t^2(τ) ↔ q_s * (1 - q_s) < q_t * (1 - q_t)`. -/
theorem variance_bootstrap_indexedQualityProfile_lt_iff {m : ℕ} (hm : 0 < m)
    (prob : κ → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (s t : σ) (τ : ℝ) :
    Var[fun y : Fin m → ι ↦ indexedQualityProfile y solves fVal fInit fRef s τ;
        bootstrapSampleLaw (Fin m) prob] <
      Var[fun y : Fin m → ι ↦ indexedQualityProfile y solves fVal fInit fRef t τ;
          bootstrapSampleLaw (Fin m) prob] ↔
      let qs := indexedQualityProfile prob solves fVal fInit fRef s τ
      let qt := indexedQualityProfile prob solves fVal fInit fRef t τ
      qs * (1 - qs) < qt * (1 - qt) := by
  rw [variance_bootstrap_indexedQualityProfile hm, variance_bootstrap_indexedQualityProfile hm]
  exact div_lt_div_iff_of_pos_right (Nat.cast_pos.2 hm)

/-- Exponential concentration bound for the bootstrap quality profile deviation
`Q_s^*(τ) - Q_s(τ) ≥ ε` via bounded differences. -/
theorem measureReal_bootstrap_indexedQualityProfile_tail_le {m : ℕ} (hm : 0 < m)
    (prob : κ → ι) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)
    (fInit : ι → ℝ) (fRef : ι → ℝ) (s : σ) (τ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (bootstrapSampleLaw (Fin m) prob).real
        {y : Fin m → ι | ε ≤ indexedQualityProfile y solves fVal fInit fRef s τ -
          indexedQualityProfile prob solves fVal fInit fRef s τ} ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
  let T : (Fin m → ι) → ℝ := fun y ↦ indexedQualityProfile y solves fVal fInit fRef s τ
  let c : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hT_meas : Measurable T := by
    have hTeq : T = fun y : Fin m → ι ↦ ((Fintype.card (Fin m) : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin m, solvedWithinIndicator solves fVal fInit fRef s τ (y j) :=
      funext fun y ↦ indexedQualityProfile_eq_inv_card_sum y solves fVal fInit fRef s τ
    rw [hTeq]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ ↦
      (Measurable.of_discrete (f := solvedWithinIndicator solves fVal fInit fRef s τ)).comp
        (measurable_pi_apply j))
  have hbd : ∀ (i : Fin m) (y y' : Fin m → ι),
      (∀ l, l ≠ i → y l = y' l) → |T y - T y'| ≤ c i := by
    intro i y y' hy
    dsimp only [T, c]
    rw [indexedQualityProfile_eq_inv_card_sum, indexedQualityProfile_eq_inv_card_sum,
      Fintype.card_fin, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hm_pos)]
    have hdiff : ∑ j : Fin m, solvedWithinIndicator solves fVal fInit fRef s τ (y j) -
        ∑ j : Fin m, solvedWithinIndicator solves fVal fInit fRef s τ (y' j) =
        solvedWithinIndicator solves fVal fInit fRef s τ (y i) -
          solvedWithinIndicator solves fVal fInit fRef s τ (y' i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [hy j hji, sub_self]
    rw [hdiff]
    calc (m : ℝ)⁻¹ * |solvedWithinIndicator solves fVal fInit fRef s τ (y i) -
          solvedWithinIndicator solves fVal fInit fRef s τ (y' i)|
        ≤ (m : ℝ)⁻¹ * 1 := by
          gcongr
          exact abs_solvedWithinIndicator_sub_le_one solves fVal fInit fRef s τ (y i) (y' i)
      _ = (m : ℝ)⁻¹ := mul_one _
  have hc_sum : ∑ i : Fin m, (max (c i) 0) ^ 2 = (m : ℝ)⁻¹ := by
    have hmax : ∀ i : Fin m, (max (c i) 0) ^ 2 = ((m : ℝ)⁻¹) ^ 2 := fun i ↦ by
      dsimp only [c]
      rw [max_eq_left (inv_nonneg.2 hm_pos.le)]
    simp_rw [hmax, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmne]
  have hc_pos : 0 < ∑ i : Fin m, (max (c i) 0) ^ 2 := by
    rw [hc_sum]
    exact inv_pos.2 hm_pos
  have htail := measureReal_bootstrapSampleLaw_sub_integral_ge_le prob hT_meas c hbd hc_pos hε
  rw [integral_bootstrap_indexedQualityProfile hm] at htail
  have hexp : -ε ^ 2 / (2 * ((1 / 4 : ℝ) * ∑ i : Fin m, (max (c i) 0) ^ 2)) =
      -2 * (m : ℝ) * ε ^ 2 := by
    rw [hc_sum]
    field_simp [hmne]
    ring
  rwa [hexp] at htail

end BootstrapMoments

/-! ### Section 4: Stochastic Quality Profile Random Variable and Witnesses -/

section StochasticAndWitness

variable {σ ι Ω : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fMean : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ) (ξ : Ω → ℝ)

/-- Stochastic quality profile `Q̂_s(τ)` of Section 5 Eq. (5.1) as a random variable on sample
space `Ω`: for each outcome `ω : Ω`, the fraction of `p ∈ P` solved by `s` with perturbed
optimal objective `(fMean s p + ξ ω) - fRef p ≤ τ * (fInit p - fRef p)`. -/
noncomputable def stochasticQualityProfile (s : σ) (τ : ℝ) (ω : Ω) : ℝ :=
  qualityProfile P solves (fun s' p ↦ fMean s' p + ξ ω) fInit fRef s τ

/-- Defining formula for `stochasticQualityProfile`. -/
theorem stochasticQualityProfile_def (s : σ) (τ : ℝ) (ω : Ω)
    [DecidablePred (fun p ↦ solves s p ∧
      (fMean s p + ξ ω) - fRef p ≤ τ * (fInit p - fRef p))] :
    stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω =
      ((P.filter (fun p ↦ solves s p ∧
        (fMean s p + ξ ω) - fRef p ≤ τ * (fInit p - fRef p))).card : ℝ) / (P.card : ℝ) := by
  unfold stochasticQualityProfile
  exact qualityProfile_def P solves (fun s' p ↦ fMean s' p + ξ ω) fInit fRef s τ

/-- Pointwise nonnegativity of `stochasticQualityProfile`. -/
theorem stochasticQualityProfile_nonneg (s : σ) (τ : ℝ) (ω : Ω) :
    0 ≤ stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω :=
  qualityProfile_nonneg P solves (fun s' p ↦ fMean s' p + ξ ω) fInit fRef s τ

/-- Pointwise upper bound `stochasticQualityProfile ≤ 1`. -/
theorem stochasticQualityProfile_le_one (s : σ) (τ : ℝ) (ω : Ω) :
    stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω ≤ 1 :=
  qualityProfile_le_one P solves (fun s' p ↦ fMean s' p + ξ ω) fInit fRef s τ

/-- Samplewise monotonicity of `stochasticQualityProfile` in `τ` whenever `fRef p ≤ fInit p` on
`P`. -/
theorem stochasticQualityProfile_mono {s : σ} (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (ω : Ω) :
    Monotone (fun τ ↦ stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω) :=
  qualityProfile_mono P solves (fun s' p ↦ fMean s' p + ξ ω) fInit fRef hgap

/-- Larger noise realization `ξ ω₁ ≤ ξ ω₂` yields smaller or equal quality profile value. -/
theorem stochasticQualityProfile_antitone_noise {s : σ} {τ : ℝ} {ω₁ ω₂ : Ω}
    (hξ : ξ ω₁ ≤ ξ ω₂) :
    stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω₂ ≤
      stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω₁ := by
  classical
  rw [stochasticQualityProfile_def, stochasticQualityProfile_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun p hp ↦ ?_))
    (Nat.cast_nonneg _)
  rcases Finset.mem_filter.1 hp with ⟨hpP, hsol, hle⟩
  exact Finset.mem_filter.2 ⟨hpP, hsol, by linarith⟩

/-- At any outcome `ω` with `ξ ω = 0`, `stochasticQualityProfile` equals
`Optimization.qualityProfile`. -/
theorem stochasticQualityProfile_eq_of_noise_eq_zero {s : σ} {τ : ℝ} {ω : Ω} (hω : ξ ω = 0) :
    stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω =
      qualityProfile P solves fMean fInit fRef s τ := by
  unfold stochasticQualityProfile
  simp [hω]

/-- When the perturbation `ξ` vanishes identically, `stochasticQualityProfile` reduces to
`Optimization.qualityProfile`. -/
theorem stochasticQualityProfile_zero_noise (s : σ) (τ : ℝ) (ω : Ω) :
    stochasticQualityProfile P solves fMean fInit fRef (fun _ ↦ 0) s τ ω =
      qualityProfile P solves fMean fInit fRef s τ :=
  stochasticQualityProfile_eq_of_noise_eq_zero P solves fMean fInit fRef (fun _ ↦ 0) rfl

/-- Measurability of `stochasticQualityProfile` as a random variable on `Ω` whenever
`ξ : Ω → ℝ` is measurable. -/
theorem measurable_stochasticQualityProfile [MeasurableSpace Ω] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (s : σ) (τ : ℝ) :
    Measurable (stochasticQualityProfile P solves fMean fInit fRef ξ s τ) := by
  classical
  have hEq : stochasticQualityProfile P solves fMean fInit fRef ξ s τ =
      fun ω ↦ (P.card : ℝ)⁻¹ *
        ∑ p ∈ P, (if solves s p ∧ (fMean s p + ξ ω) - fRef p ≤ τ * (fInit p - fRef p)
          then (1 : ℝ) else 0) := by
    ext ω
    rw [stochasticQualityProfile_def, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [hEq]
  refine measurable_const.mul (Finset.measurable_sum P fun p _ ↦ ?_)
  by_cases hsol : solves s p
  · have hset : MeasurableSet
        {ω : Ω | solves s p ∧ (fMean s p + ξ ω) - fRef p ≤ τ * (fInit p - fRef p)} := by
      have heq_set :
          {ω : Ω | solves s p ∧ (fMean s p + ξ ω) - fRef p ≤ τ * (fInit p - fRef p)} =
            ξ ⁻¹' Set.Iic (τ * (fInit p - fRef p) - fMean s p + fRef p) := by
        ext ω
        change (solves s p ∧ (fMean s p + ξ ω) - fRef p ≤ τ * (fInit p - fRef p)) ↔
          ξ ω ≤ τ * (fInit p - fRef p) - fMean s p + fRef p
        simp only [hsol, true_and]
        constructor <;> intro h <;> linarith
      rw [heq_set]
      exact hξ measurableSet_Iic
    exact Measurable.ite hset measurable_const measurable_const
  · simp [hsol]

/-- Integrability of `stochasticQualityProfile` on any finite measure space whenever `ξ` is
measurable. -/
theorem integrable_stochasticQualityProfile [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hξ : Measurable ξ) (s : σ) (τ : ℝ) :
    Integrable (stochasticQualityProfile P solves fMean fInit fRef ξ s τ) μ :=
  Integrable.of_bound
    (measurable_stochasticQualityProfile P solves fMean fInit fRef hξ s τ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (stochasticQualityProfile_nonneg P solves fMean fInit fRef ξ s τ ω)]
      exact stochasticQualityProfile_le_one P solves fMean fInit fRef ξ s τ ω)

/-- On any probability space `(Ω, μ)`, the expected stochastic quality profile lies in `[0, 1]`. -/
theorem integral_stochasticQualityProfile_bounds [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hξ : Measurable ξ) (s : σ) (τ : ℝ) :
    0 ≤ ∫ ω, stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω ∂μ ∧
      ∫ ω, stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω ∂μ ≤ 1 := by
  refine ⟨integral_nonneg fun ω ↦
      stochasticQualityProfile_nonneg P solves fMean fInit fRef ξ s τ ω, ?_⟩
  calc ∫ ω, stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω ∂μ
      ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono (integrable_stochasticQualityProfile P solves fMean fInit fRef hξ s τ)
          (integrable_const 1)
          (fun ω ↦ stochasticQualityProfile_le_one P solves fMean fInit fRef ξ s τ ω)
    _ = 1 := by simp

/-- Section 5 Eq. (5.1) under standard Gaussian noise `ξ ~ N(0, 1)`
(`HasLaw ξ (gaussianReal 0 1) μ`): the perturbation has mean `0` and variance `1`, and the
expected stochastic quality profile equals the integral against `gaussianReal 0 1`. -/
theorem integral_stochasticQualityProfile_gaussian [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) (hξ : HasLaw ξ (gaussianReal 0 1) μ)
    (s : σ) (τ : ℝ) :
    ∫ ω, ξ ω ∂μ = 0 ∧
    Var[ξ; μ] = 1 ∧
    ∫ ω, stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω ∂μ =
      ∫ x, qualityProfile P solves (fun s' p ↦ fMean s' p + x) fInit fRef s τ
        ∂(gaussianReal 0 1) := by
  have hmean : ∫ ω, ξ ω ∂μ = 0 := by
    change ∫ ω, id (ξ ω) ∂μ = 0
    rw [← integral_map hξ_meas.aemeasurable measurable_id.aestronglyMeasurable, hξ.map_eq]
    simp [integral_id_gaussianReal]
  have hvar : Var[ξ; μ] = 1 := by
    rw [← variance_id_map hξ_meas.aemeasurable, hξ.map_eq, variance_id_gaussianReal]
    norm_num
  have hint : ∫ ω, stochasticQualityProfile P solves fMean fInit fRef ξ s τ ω ∂μ =
      ∫ x, qualityProfile P solves (fun s' p ↦ fMean s' p + x) fInit fRef s τ
        ∂(gaussianReal 0 1) := by
    let g : ℝ → ℝ := fun x ↦ qualityProfile P solves (fun s' p ↦ fMean s' p + x) fInit fRef s τ
    have hg_meas : Measurable g :=
      measurable_stochasticQualityProfile P solves fMean fInit fRef measurable_id s τ
    change ∫ ω, g (ξ ω) ∂μ = ∫ x, g x ∂(gaussianReal 0 1)
    rw [← integral_map hξ_meas.aemeasurable hg_meas.aestronglyMeasurable, hξ.map_eq]
  exact ⟨hmean, hvar, hint⟩

/-- Concrete non-vacuity witness for `stochasticQualityProfile` with standard Gaussian noise
`ξ = id` on `(ℝ, gaussianReal 0 1)`: `ξ ~ N(0, 1)` has mean `0` and variance `1`, the expected
stochastic quality profile lies in `[0, 1]`, and at `ω = 0` evaluates to `1 / 2`. -/
theorem stochasticQualityProfile_gaussian_witness :
    let P : Finset (Fin 2) := Finset.univ
    let solves : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
    let fInit : Fin 2 → ℝ := fun _ ↦ 10
    let fRef : Fin 2 → ℝ := fun _ ↦ 2
    let fMean : Fin 2 → Fin 2 → ℝ := fun s p ↦
      if p = 0 then (if s = 0 then 2 else 6) else (if s = 0 then 4 else 2)
    let μ : Measure ℝ := gaussianReal 0 1
    let ξ : ℝ → ℝ := id
    HasLaw ξ (gaussianReal 0 1) μ ∧
    ∫ ω, ξ ω ∂μ = 0 ∧
    Var[ξ; μ] = 1 ∧
    (0 ≤ ∫ ω, stochasticQualityProfile P solves fMean fInit fRef ξ 0 0 ω ∂μ ∧
      ∫ ω, stochasticQualityProfile P solves fMean fInit fRef ξ 0 0 ω ∂μ ≤ 1) ∧
    stochasticQualityProfile P solves fMean fInit fRef ξ 0 0 0 = 1 / 2 := by
  classical
  set P : Finset (Fin 2) := Finset.univ
  set solves : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
  set fInit : Fin 2 → ℝ := fun _ ↦ 10
  set fRef : Fin 2 → ℝ := fun _ ↦ 2
  set fMean : Fin 2 → Fin 2 → ℝ := fun s p ↦
    if p = 0 then (if s = 0 then 2 else 6) else (if s = 0 then 4 else 2)
  set μ : Measure ℝ := gaussianReal 0 1
  set ξ : ℝ → ℝ := id
  have hlaw : HasLaw ξ (gaussianReal 0 1) μ := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hgauss := integral_stochasticQualityProfile_gaussian P solves fMean fInit fRef
    measurable_id hlaw 0 0
  have hbounds := integral_stochasticQualityProfile_bounds P solves fMean fInit fRef
    measurable_id 0 0 (μ := μ)
  have hat0 : stochasticQualityProfile P solves fMean fInit fRef ξ 0 0 0 = 1 / 2 := by
    rw [stochasticQualityProfile_eq_of_noise_eq_zero P solves fMean fInit fRef ξ rfl,
      qualityProfile_def]
    have hf : P.filter (fun p ↦ solves 0 p ∧
        fMean 0 p - fRef p ≤ 0 * (fInit p - fRef p)) = {0} := by
      ext p; fin_cases p <;> simp [P, solves, fMean, fInit, fRef]; norm_num
    rw [hf]
    norm_num [P]
  exact ⟨hlaw, hgauss.1, hgauss.2.1, hbounds, hat0⟩

/-- Concrete `Fin 2` non-vacuity witness computing the exact theoretical bootstrap variance
`q * (1 - q) / 2 = 1 / 8 > 0`, the exact empirical bootstrap variance across all four two-draw
bootstrap resamples (`1 / 8`), and vanishing of `testSetProfile` at `τ = 1`. -/
theorem testSetProfile_fin2_witness :
    let prob : Fin 2 → Fin 2 := id
    let solves : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
    let fInit : Fin 2 → ℝ := fun _ ↦ 10
    let fRef : Fin 2 → ℝ := fun _ ↦ 2
    let fVal : Fin 2 → Fin 2 → ℝ := fun s p ↦
      if p = 0 then (if s = 0 then 2 else 6) else (if s = 0 then 4 else 2)
    let cycles : Finset (Fin 4) := Finset.univ
    let bootProb : Fin 4 → Fin 2 → Fin 2 := fun c ↦
      match c with
      | 0 => ![0, 0]
      | 1 => ![0, 1]
      | 2 => ![1, 0]
      | 3 => ![1, 1]
    indexedQualityProfile prob solves fVal fInit fRef 0 0 = 1 / 2 ∧
    Var[fun y : Fin 2 → Fin 2 ↦ indexedQualityProfile y solves fVal fInit fRef 0 0;
        bootstrapSampleLaw (Fin 2) prob] = 1 / 8 ∧
    testSetProfile cycles bootProb solves fVal fInit fRef 1 1 0 0 = 1 / 8 ∧
    testSetProfile cycles bootProb solves fVal fInit fRef 1 1 0 1 = 0 := by
  set prob : Fin 2 → Fin 2 := id
  set solves : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
  set fInit : Fin 2 → ℝ := fun _ ↦ 10
  set fRef : Fin 2 → ℝ := fun _ ↦ 2
  set fVal : Fin 2 → Fin 2 → ℝ := fun s p ↦
    if p = 0 then (if s = 0 then 2 else 6) else (if s = 0 then 4 else 2)
  set cycles : Finset (Fin 4) := Finset.univ
  set bootProb : Fin 4 → Fin 2 → Fin 2 := fun c ↦
    match c with
    | 0 => ![0, 0]
    | 1 => ![0, 1]
    | 2 => ![1, 0]
    | 3 => ![1, 1]
  have hq : indexedQualityProfile prob solves fVal fInit fRef 0 0 = 1 / 2 := by
    rw [indexedQualityProfile_def]
    have hf : (Finset.univ.filter (fun j : Fin 2 ↦ solves 0 (prob j) ∧
        fVal 0 (prob j) - fRef (prob j) ≤ 0 * (fInit (prob j) - fRef (prob j)))) = {0} := by
      ext j; fin_cases j <;> simp [prob, solves, fVal, fInit, fRef]; norm_num
    rw [hf]; norm_num
  have hvar : Var[fun y : Fin 2 → Fin 2 ↦ indexedQualityProfile y solves fVal fInit fRef 0 0;
      bootstrapSampleLaw (Fin 2) prob] = 1 / 8 := by
    rw [variance_bootstrap_indexedQualityProfile (by decide : 0 < 2), hq]
    norm_num
  have hb0 : indexedScaledQualityProfile (bootProb 0) solves fVal fInit fRef 1 1 0 0 = 1 := by
    rw [indexedScaledQualityProfile_def, Real.rpow_one, Real.rpow_one, indexedQualityProfile_def]
    have hf : (Finset.univ.filter (fun j : Fin 2 ↦ solves 0 (bootProb 0 j) ∧
        fVal 0 (bootProb 0 j) - fRef (bootProb 0 j) ≤
          0 * (fInit (bootProb 0 j) - fRef (bootProb 0 j)))) = Finset.univ := by
      ext j; fin_cases j <;> simp [bootProb, solves, fVal, fInit, fRef]
    rw [hf]; norm_num
  have hb1 : indexedScaledQualityProfile (bootProb 1) solves fVal fInit fRef 1 1 0 0 = 1 / 2 := by
    rw [indexedScaledQualityProfile_def, Real.rpow_one, Real.rpow_one, indexedQualityProfile_def]
    have hf : (Finset.univ.filter (fun j : Fin 2 ↦ solves 0 (bootProb 1 j) ∧
        fVal 0 (bootProb 1 j) - fRef (bootProb 1 j) ≤
          0 * (fInit (bootProb 1 j) - fRef (bootProb 1 j)))) = {0} := by
      ext j; fin_cases j <;> simp [bootProb, solves, fVal, fInit, fRef]; norm_num
    rw [hf]; norm_num
  have hb2 : indexedScaledQualityProfile (bootProb 2) solves fVal fInit fRef 1 1 0 0 = 1 / 2 := by
    rw [indexedScaledQualityProfile_def, Real.rpow_one, Real.rpow_one, indexedQualityProfile_def]
    have hf : (Finset.univ.filter (fun j : Fin 2 ↦ solves 0 (bootProb 2 j) ∧
        fVal 0 (bootProb 2 j) - fRef (bootProb 2 j) ≤
          0 * (fInit (bootProb 2 j) - fRef (bootProb 2 j)))) = {1} := by
      ext j; fin_cases j <;> simp [bootProb, solves, fVal, fInit, fRef]; norm_num
    rw [hf]; norm_num
  have hb3 : indexedScaledQualityProfile (bootProb 3) solves fVal fInit fRef 1 1 0 0 = 0 := by
    rw [indexedScaledQualityProfile_def, Real.rpow_one, Real.rpow_one, indexedQualityProfile_def]
    have hf : (Finset.univ.filter (fun j : Fin 2 ↦ solves 0 (bootProb 3 j) ∧
        fVal 0 (bootProb 3 j) - fRef (bootProb 3 j) ≤
          0 * (fInit (bootProb 3 j) - fRef (bootProb 3 j)))) = ∅ := by
      ext j; fin_cases j <;> simp [bootProb, solves, fVal, fInit, fRef] <;> norm_num
    rw [hf]; norm_num
  have hemp0 : testSetProfile cycles bootProb solves fVal fInit fRef 1 1 0 0 = 1 / 8 := by
    rw [testSetProfile_def, empiricalVariance_def]
    simp only [cycles, Fin.sum_univ_four, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
      hb0, hb1, hb2, hb3]
    norm_num
  have hemp1 : testSetProfile cycles bootProb solves fVal fInit fRef 1 1 0 1 = 0 := by
    refine testSetProfile_eq_zero_at_one_of_all_solved (Finset.univ : Finset (Fin 2))
      cycles bootProb solves fVal fInit fRef 1 1 0
      (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ trivial)
      (fun p _ ↦ by fin_cases p <;> norm_num [fRef, fInit])
      (fun p _ ↦ by fin_cases p <;> norm_num [fVal, fInit])
  exact ⟨hq, hvar, hemp0, hemp1⟩

end StochasticAndWitness

end Papers.arxiv_2607_16798
