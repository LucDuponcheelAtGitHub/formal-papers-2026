module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghwan Cho, Richard Sowers, "Koopman
   Representations for Non-Vanishing Time Intervals: An Optimization Approach and Sampling
   Effects", arXiv:2604.11715 (v1), https://arxiv.org/abs/2604.11715. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11715.CanonicalSystems
public import Papers.arxiv_2604_11715.LossLandscape

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Harmonic Oscillator Dictionaries: `λ_M` Symmetry, Aliasing, and De-Aliasing

This module formalizes the `λ_M(α, β)` landscape properties of the Section V.B harmonic oscillator
benchmark dictionaries in Cho and Sowers (`arXiv:2604.11715v1`, Section IV line 435 and
Section V.B lines 462–476):

1. **Linear dictionary `G(x₁, x₂) = (x₁, x₂)` (`harmonicLinearDict`)**:
   - Real-valuedness and `ℂ`-linear independence (`harmonicLinearDict_isReal`,
     `harmonicLinearDict_linearIndependent`).
   - `β`-reflection symmetry (`lambdaM_harmonicLinear_neg_beta`), vanishing `λ_M(0, ±ω) = 0`, and
     regular-sampling aliasing at `±ω + k (2π / δ)` (`lambdaM_harmonicLinear_regular_aliasing`).
   - Proof that any schedule with one coarse step `Δt_{n₀} = δ_coarse` (`sin(ω δ_coarse) ≠ 0`) and
     one fine step `Δt_{n₁} = δ_fine` (`0 < δ_fine < δ_coarse`) eliminates the coarse aliased zero
     of `λ_M` (`lambdaM_harmonicLinear_pos_of_irregular`).
2. **Hamiltonian-augmented dictionary `G(x₁, x₂) = (x₁, x₂, H(x₁, x₂))`
   (`harmonicLinearAndHamDict`)**:
   - Real-valuedness and `ℂ`-linear independence (`harmonicLinearAndHamDict_isReal`,
     `harmonicLinearAndHamDict_linearIndependent`).
   - `β`-reflection symmetry (`lambdaM_harmonicLinearAndHam_neg_beta`), vanishing
     `λ_M(0, 0) = λ_M(0, ±ω) = 0`, and regular-sampling aliasing at `{0, ±ω} + k (2π / δ)`
     (`lambdaM_harmonicLinearAndHam_regular_aliasing`).
   - Proof that adding irregular samples breaks the coarse alias at `ω + 2π / δ_coarse`
     (`lambdaM_harmonicLinearAndHam_pos_of_irregular`), plus the concrete Section V.B benchmark
     de-aliasing theorem (`lambdaM_harmonicBenchmark_pos`).

## Main declarations

- `Papers.arxiv_2604_11715.harmonicLinearDict`,
  `Papers.arxiv_2604_11715.harmonicLinearDict_isReal`,
  `Papers.arxiv_2604_11715.harmonicLinearDict_linearIndependent`,
  `Papers.arxiv_2604_11715.lambdaM_harmonicLinear_neg_beta`,
  `Papers.arxiv_2604_11715.lambdaM_harmonicLinear_regular_aliasing`,
  `Papers.arxiv_2604_11715.lambdaM_harmonicLinear_pos_of_irregular`.
- `Papers.arxiv_2604_11715.harmonicLinearAndHamDict`,
  `Papers.arxiv_2604_11715.harmonicLinearAndHamDict_isReal`,
  `Papers.arxiv_2604_11715.harmonicLinearAndHamDict_linearIndependent`,
  `Papers.arxiv_2604_11715.lambdaM_harmonicLinearAndHam_neg_beta`,
  `Papers.arxiv_2604_11715.lambdaM_harmonicLinearAndHam_regular_aliasing`,
  `Papers.arxiv_2604_11715.lambdaM_harmonicLinearAndHam_pos_of_irregular`,
  `Papers.arxiv_2604_11715.lambdaM_harmonicBenchmark_pos`.
-/

public section

namespace Papers.arxiv_2604_11715

open Filter Function MeasureTheory Matrix Set
open scoped BigOperators ComplexConjugate Matrix NNReal Topology

private lemma euclideanFin2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma unitize_ne_zero {M : ℕ} {a : Fin M → ℂ} (ha : a ≠ 0) :
    ∃ (b : Fin M → ℂ) (c : ℂ), star b ⬝ᵥ b = 1 ∧ c ≠ 0 ∧
      ∀ (X : Type*) (G : X → Fin M → ℂ), dictObservable G b = c • dictObservable G a := by
  set s : ℝ := ∑ m : Fin M, ‖a m‖ ^ 2
  have hs_pos : 0 < s := by
    have hex : ∃ m : Fin M, a m ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    rcases hex with ⟨m₀, hm₀⟩
    have hterm : 0 < ‖a m₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm₀)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun m _ ↦ sq_nonneg (‖a m‖))
      (Finset.mem_univ m₀))
  set r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  refine ⟨c • a, c, ?_, Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne'), fun X G ↦ ?_⟩
  · have hc_star : star c = c := by simp [c]
    have hdot : star a ⬝ᵥ a = (s : ℂ) := by
      simp [dotProduct, Pi.star_apply, Complex.conj_mul', s]
    calc star (c • a) ⬝ᵥ (c • a)
        = (star c * c) * (star a ⬝ᵥ a) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (((r⁻¹) ^ 2 * s : ℝ) : ℂ) := by
            rw [hc_star, hdot]
            dsimp only [c]
            push_cast
            ring
      _ = 1 := by
            have hreal : (r⁻¹) ^ 2 * s = 1 := by
              rw [← hr_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
            rw [hreal, Complex.ofReal_one]
  · ext x
    have hc_star : star c = c := by simp [c]
    simp [dictObservable_apply, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      hc_star, Finset.mul_sum, mul_assoc]

private lemma exp_two_pi_mul_I_ne_one_of_pos_of_lt_one {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) :
    Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) ≠ 1 := by
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hm_im := congrArg Complex.im hm
  simp only [Complex.mul_I_im, Complex.ofReal_re,
    show ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_im, Complex.ofReal_re]] at hm_im
  have hrm : r = (m : ℝ) := mul_left_cancel₀ hpi (by linarith)
  have hm_pos : (0 : ℤ) < m := Int.cast_pos.mp (hrm ▸ hr_pos)
  have hm_lt : m < 1 := Int.cast_lt.mp (by simpa [hrm] using hr_lt)
  omega

section HarmonicDictionaries

/-- The linear state dictionary `G(x₁, x₂) = (x₁, x₂)` on `EuclideanSpace ℝ (Fin 2)` for the
harmonic oscillator in Section V.B (spanning `z₊` and `z₋`). -/
@[nolint defsWithUnderscore]
def harmonicLinearDict (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  ![(x 0 : ℂ), (x 1 : ℂ)]

/-- Definitional unfolding of `harmonicLinearDict`. -/
lemma harmonicLinearDict_def (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicLinearDict x = ![(x 0 : ℂ), (x 1 : ℂ)] := by rfl

/-- First component of `harmonicLinearDict`. -/
@[simp, grind =]
lemma harmonicLinearDict_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicLinearDict x 0 = (x 0 : ℂ) := by rfl

/-- Second component of `harmonicLinearDict`. -/
@[simp, grind =]
lemma harmonicLinearDict_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicLinearDict x 1 = (x 1 : ℂ) := by rfl

/-- `harmonicLinearDict` is real-valued (`star (G x) = G x`). -/
theorem harmonicLinearDict_isReal (x : EuclideanSpace ℝ (Fin 2)) :
    star (harmonicLinearDict x) = harmonicLinearDict x := by
  ext i; fin_cases i <;> simp [harmonicLinearDict_def]

/-- `harmonicLinearDict` is `ℂ`-linearly independent on `EuclideanSpace ℝ (Fin 2)`. -/
theorem harmonicLinearDict_linearIndependent :
    LinearIndependent ℂ
      (fun m (x : EuclideanSpace ℝ (Fin 2)) ↦ harmonicLinearDict x m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have h0 := congrFun hc (WithLp.toLp 2 ![1, 0])
  have h1 := congrFun hc (WithLp.toLp 2 ![0, 1])
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    harmonicLinearDict_apply_zero, harmonicLinearDict_apply_one, Pi.zero_apply] at h0 h1
  norm_num at h0 h1
  fin_cases m
  · exact h0
  · exact h1

/-- `λ_M(α, β)` for `harmonicLinearDict` is symmetric in `β` (`main.tex`, line 476). -/
theorem lambdaM_harmonicLinear_neg_beta {N : ℕ} (x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    lambdaM harmonicLinearDict x t α (-β) = lambdaM harmonicLinearDict x t α β :=
  lambdaM_neg_beta_of_real harmonicLinearDict x t α β harmonicLinearDict_isReal

/-- For `harmonicLinearDict`, `λ_M(0, ω) = 0` along any sampled harmonic-oscillator trajectory. -/
theorem lambdaM_harmonicLinear_pos_eq_zero {N : ℕ} (ω : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (t : Fin (N + 1) → ℝ) :
    lambdaM harmonicLinearDict (fun k ↦ harmonicFlow ω (t k) x₀) t 0 ω = 0 := by
  set a : Fin 2 → ℂ := ![1, -Complex.I]
  have ha : a ≠ 0 := fun h ↦ by simpa [a] using congrFun h 0
  rcases unitize_ne_zero ha with ⟨b, c, hb, _, hobs⟩
  have heig : IsKoopmanEigenpair (harmonicFlow ω) (dictObservable harmonicLinearDict a)
      (complexEig 0 ω) := by
    have hfun : dictObservable harmonicLinearDict a = harmonicEigenfunctionPos := by
      ext x
      simp [dictObservable_apply, dotProduct, Fin.sum_univ_two, a, harmonicLinearDict_def,
        Complex.conj_I, harmonicEigenfunctionPos_apply]
    rw [hfun, show complexEig 0 ω = Complex.I * (ω : ℂ) by simp [complexEig_def, mul_comm]]
    exact isKoopmanEigenpair_harmonicEigenfunctionPos ω
  have heig_b : IsKoopmanEigenpair (harmonicFlow ω) (dictObservable harmonicLinearDict b)
      (complexEig 0 ω) := by
    rw [hobs _ harmonicLinearDict]; exact heig.smul c
  have hloss : paramLoss harmonicLinearDict (fun k ↦ harmonicFlow ω (t k) x₀) t 0 ω b = 0 := by
    rw [paramLoss_def]
    exact empiricalKoopmanLoss_eq_zero_of_trajectory (isFlowGroup_harmonicFlow ω) heig_b x₀ t
  exact le_antisymm
    ((lambdaM_le_paramLoss_of_unit _ _ _ 0 ω hb).trans_eq hloss)
    (lambdaM_nonneg _ _ _ _ _)

/-- For `harmonicLinearDict`, `λ_M(0, -ω) = 0` along any sampled harmonic-oscillator trajectory. -/
theorem lambdaM_harmonicLinear_neg_eq_zero {N : ℕ} (ω : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (t : Fin (N + 1) → ℝ) :
    lambdaM harmonicLinearDict (fun k ↦ harmonicFlow ω (t k) x₀) t 0 (-ω) = 0 := by
  rw [lambdaM_harmonicLinear_neg_beta]
  exact lambdaM_harmonicLinear_pos_eq_zero ω x₀ t

/-- Under regular sampling `Δt_n = δ > 0`, `harmonicLinearDict` has zero `λ_M` at every
aliased frequency `±ω + k (2π / δ)` (`k ∈ ℤ`) (Section V.B, lines 467–476). -/
theorem lambdaM_harmonicLinear_regular_aliasing {N : ℕ} (ω : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) {δ : ℝ}
    (ht : IsRegularSampling t δ) (k : ℤ) :
    lambdaM harmonicLinearDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0
        (ω + (k : ℝ) * (2 * Real.pi / δ)) = 0 ∧
      lambdaM harmonicLinearDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0
        (-ω + (k : ℝ) * (2 * Real.pi / δ)) = 0 :=
  ⟨by rw [lambdaM_add_int_mul_two_pi_div _ _ ht, lambdaM_harmonicLinear_pos_eq_zero],
   by rw [lambdaM_add_int_mul_two_pi_div _ _ ht, lambdaM_harmonicLinear_neg_eq_zero]⟩

/-- The augmented dictionary `G(x₁, x₂) = (x₁, x₂, H(x₁, x₂))` for the harmonic oscillator in
Section V.B (spanning `z₊`, `z₋`, and the conserved Hamiltonian `H` at `λ = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def harmonicLinearAndHamDict (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℂ :=
  ![(x 0 : ℂ), (x 1 : ℂ), harmonicHamiltonianObservable x]

/-- Definitional unfolding of `harmonicLinearAndHamDict`. -/
lemma harmonicLinearAndHamDict_def (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicLinearAndHamDict x =
      ![(x 0 : ℂ), (x 1 : ℂ), harmonicHamiltonianObservable x] := by
  rfl

/-- First component of `harmonicLinearAndHamDict`. -/
@[simp, grind =]
lemma harmonicLinearAndHamDict_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicLinearAndHamDict x 0 = (x 0 : ℂ) := by rfl

/-- Second component of `harmonicLinearAndHamDict`. -/
@[simp, grind =]
lemma harmonicLinearAndHamDict_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicLinearAndHamDict x 1 = (x 1 : ℂ) := by rfl

/-- Third component of `harmonicLinearAndHamDict`. -/
@[simp, grind =]
lemma harmonicLinearAndHamDict_apply_two (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicLinearAndHamDict x 2 = harmonicHamiltonianObservable x := by rfl

/-- `harmonicLinearAndHamDict` is real-valued (`star (G x) = G x`). -/
theorem harmonicLinearAndHamDict_isReal (x : EuclideanSpace ℝ (Fin 2)) :
    star (harmonicLinearAndHamDict x) = harmonicLinearAndHamDict x := by
  ext i; fin_cases i <;>
    simp [harmonicLinearAndHamDict_def, harmonicHamiltonianObservable_apply]

/-- `harmonicLinearAndHamDict` is `ℂ`-linearly independent on `EuclideanSpace ℝ (Fin 2)`. -/
theorem harmonicLinearAndHamDict_linearIndependent :
    LinearIndependent ℂ
      (fun m (x : EuclideanSpace ℝ (Fin 2)) ↦ harmonicLinearAndHamDict x m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have hp := congrFun hc (WithLp.toLp 2 ![1, 0])
  have hn := congrFun hc (WithLp.toLp 2 ![-1, 0])
  have hq := congrFun hc (WithLp.toLp 2 ![0, 1])
  simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    harmonicLinearAndHamDict_apply_zero, harmonicLinearAndHamDict_apply_one,
    harmonicLinearAndHamDict_apply_two, harmonicHamiltonianObservable_apply,
    harmonicHamiltonian_apply, Pi.zero_apply] at hp hn hq
  norm_num at hp hn hq
  fin_cases m
  · change c 0 = 0; linear_combination (hp - hn) / 2
  · change c 1 = 0; linear_combination hq - (hp + hn) / 2
  · change c 2 = 0; linear_combination hp + hn

/-- `λ_M(α, β)` for `harmonicLinearAndHamDict` is symmetric in `β` (`main.tex`, line 476). -/
theorem lambdaM_harmonicLinearAndHam_neg_beta {N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    lambdaM harmonicLinearAndHamDict x t α (-β) =
      lambdaM harmonicLinearAndHamDict x t α β :=
  lambdaM_neg_beta_of_real harmonicLinearAndHamDict x t α β harmonicLinearAndHamDict_isReal

/-- For `harmonicLinearAndHamDict`, `λ_M(0, ω) = 0` along any sampled harmonic-oscillator
trajectory. -/
theorem lambdaM_harmonicLinearAndHam_pos_eq_zero {N : ℕ} (ω : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) :
    lambdaM harmonicLinearAndHamDict (fun k ↦ harmonicFlow ω (t k) x₀) t 0 ω = 0 := by
  set a : Fin 3 → ℂ := ![1, -Complex.I, 0]
  have ha : a ≠ 0 := fun h ↦ by simpa [a] using congrFun h 0
  rcases unitize_ne_zero ha with ⟨b, c, hb, _, hobs⟩
  have heig : IsKoopmanEigenpair (harmonicFlow ω) (dictObservable harmonicLinearAndHamDict a)
      (complexEig 0 ω) := by
    have hfun : dictObservable harmonicLinearAndHamDict a = harmonicEigenfunctionPos := by
      ext x
      simp [dictObservable_apply, dotProduct, Fin.sum_univ_three, a,
        harmonicLinearAndHamDict_def, Complex.conj_I, harmonicEigenfunctionPos_apply]
    rw [hfun, show complexEig 0 ω = Complex.I * (ω : ℂ) by simp [complexEig_def, mul_comm]]
    exact isKoopmanEigenpair_harmonicEigenfunctionPos ω
  have heig_b : IsKoopmanEigenpair (harmonicFlow ω) (dictObservable harmonicLinearAndHamDict b)
      (complexEig 0 ω) := by
    rw [hobs _ harmonicLinearAndHamDict]; exact heig.smul c
  have hloss :
      paramLoss harmonicLinearAndHamDict (fun k ↦ harmonicFlow ω (t k) x₀) t 0 ω b = 0 := by
    rw [paramLoss_def]
    exact empiricalKoopmanLoss_eq_zero_of_trajectory (isFlowGroup_harmonicFlow ω) heig_b x₀ t
  exact le_antisymm
    ((lambdaM_le_paramLoss_of_unit _ _ _ 0 ω hb).trans_eq hloss)
    (lambdaM_nonneg _ _ _ _ _)

/-- For `harmonicLinearAndHamDict`, `λ_M(0, -ω) = 0` along any sampled harmonic-oscillator
trajectory. -/
theorem lambdaM_harmonicLinearAndHam_neg_eq_zero {N : ℕ} (ω : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) :
    lambdaM harmonicLinearAndHamDict (fun k ↦ harmonicFlow ω (t k) x₀) t 0 (-ω) = 0 := by
  rw [lambdaM_harmonicLinearAndHam_neg_beta]
  exact lambdaM_harmonicLinearAndHam_pos_eq_zero ω x₀ t

/-- For `harmonicLinearAndHamDict`, `λ_M(0, 0) = 0` (the conserved Hamiltonian eigenvalue). -/
theorem lambdaM_harmonicLinearAndHam_zero_eq_zero {N : ℕ} (ω : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) :
    lambdaM harmonicLinearAndHamDict (fun k ↦ harmonicFlow ω (t k) x₀) t 0 0 = 0 := by
  set a : Fin 3 → ℂ := ![0, 0, 1]
  have hb : star a ⬝ᵥ a = 1 := by simp [a, dotProduct, Fin.sum_univ_three]
  have heig : IsKoopmanEigenpair (harmonicFlow ω) (dictObservable harmonicLinearAndHamDict a)
      (complexEig 0 0) := by
    have hfun : dictObservable harmonicLinearAndHamDict a = harmonicHamiltonianObservable := by
      ext x; simp [dictObservable_apply, dotProduct, Fin.sum_univ_three, a]
    rw [hfun, show complexEig 0 0 = 0 by simp [complexEig_def]]
    exact isKoopmanEigenpair_harmonicHamiltonianObservable ω
  have hloss :
      paramLoss harmonicLinearAndHamDict (fun k ↦ harmonicFlow ω (t k) x₀) t 0 0 a = 0 := by
    rw [paramLoss_def]
    exact empiricalKoopmanLoss_eq_zero_of_trajectory (isFlowGroup_harmonicFlow ω) heig x₀ t
  exact le_antisymm
    ((lambdaM_le_paramLoss_of_unit _ _ _ 0 0 hb).trans_eq hloss)
    (lambdaM_nonneg _ _ _ _ _)

/-- Under regular sampling `Δt_n = δ > 0`, `harmonicLinearAndHamDict` has zero `λ_M` at
every aliased frequency `σ + k (2π / δ)` (`σ ∈ {0, ω, -ω}`, `k ∈ ℤ`). -/
theorem lambdaM_harmonicLinearAndHam_regular_aliasing {N : ℕ} (ω : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : Fin (N + 1) → ℝ) {δ : ℝ}
    (ht : IsRegularSampling t δ) (k : ℤ) :
    lambdaM harmonicLinearAndHamDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0
        (0 + (k : ℝ) * (2 * Real.pi / δ)) = 0 ∧
      lambdaM harmonicLinearAndHamDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0
        (ω + (k : ℝ) * (2 * Real.pi / δ)) = 0 ∧
      lambdaM harmonicLinearAndHamDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0
        (-ω + (k : ℝ) * (2 * Real.pi / δ)) = 0 :=
  ⟨by rw [lambdaM_add_int_mul_two_pi_div _ _ ht, lambdaM_harmonicLinearAndHam_zero_eq_zero],
   by rw [lambdaM_add_int_mul_two_pi_div _ _ ht, lambdaM_harmonicLinearAndHam_pos_eq_zero],
   by rw [lambdaM_add_int_mul_two_pi_div _ _ ht, lambdaM_harmonicLinearAndHam_neg_eq_zero]⟩

private lemma sum_sq_ne_zero_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by
  intro hzero
  apply hx
  apply euclideanFin2_ext
  · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])

private lemma harmonicEigenfunctionPos_mul_neg (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicEigenfunctionPos x * harmonicEigenfunctionNeg x =
      (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : ℂ) := by
  simp only [harmonicEigenfunctionPos_apply, harmonicEigenfunctionNeg_apply]
  push_cast
  linear_combination -((x 1 : ℂ) ^ 2) * Complex.I_sq

private lemma harmonicEigenfunctionPos_ne_zero_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : harmonicEigenfunctionPos x ≠ 0 := by
  have hmul : harmonicEigenfunctionPos x * harmonicEigenfunctionNeg x ≠ 0 := by
    rw [harmonicEigenfunctionPos_mul_neg]
    exact Complex.ofReal_ne_zero.mpr (sum_sq_ne_zero_of_ne_zero hx)
  exact left_ne_zero_of_mul hmul

private lemma harmonicEigenfunctionNeg_ne_zero_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : harmonicEigenfunctionNeg x ≠ 0 := by
  have hmul : harmonicEigenfunctionPos x * harmonicEigenfunctionNeg x ≠ 0 := by
    rw [harmonicEigenfunctionPos_mul_neg]
    exact Complex.ofReal_ne_zero.mpr (sum_sq_ne_zero_of_ne_zero hx)
  exact right_ne_zero_of_mul hmul

private lemma linear_combination_polar_identity (u v : ℂ) (y : EuclideanSpace ℝ (Fin 2)) :
    u * (y 0 : ℂ) + v * (y 1 : ℂ) =
      ((u - Complex.I * v) / 2) * harmonicEigenfunctionPos y +
        ((u + Complex.I * v) / 2) * harmonicEigenfunctionNeg y := by
  simp only [harmonicEigenfunctionPos_apply, harmonicEigenfunctionNeg_apply]
  linear_combination (v * (y 1 : ℂ)) * Complex.I_sq

private lemma harmonicLinear_dictObservable_decomp (a : Fin 2 → ℂ) (ω s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    dictObservable harmonicLinearDict a (harmonicFlow ω s x₀) =
      (((star (a 0) - Complex.I * star (a 1)) / 2) * harmonicEigenfunctionPos x₀) *
          Complex.exp (Complex.I * (ω * s : ℂ)) +
        (((star (a 0) + Complex.I * star (a 1)) / 2) * harmonicEigenfunctionNeg x₀) *
          Complex.exp (-Complex.I * (ω * s : ℂ)) := by
  rw [dictObservable_apply, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, harmonicLinearDict_apply_zero, harmonicLinearDict_apply_one]
  rw [linear_combination_polar_identity,
    isKoopmanEigenpair_iff.mp (isKoopmanEigenpair_harmonicEigenfunctionPos ω) s x₀,
    isKoopmanEigenpair_iff.mp (isKoopmanEigenpair_harmonicEigenfunctionNeg ω) s x₀]
  have h1 : Complex.I * (ω : ℂ) * (s : ℂ) = Complex.I * (ω * s : ℂ) := by ring
  have h2 : -Complex.I * (ω : ℂ) * (s : ℂ) = -Complex.I * (ω * s : ℂ) := by ring
  rw [h1, h2]
  ring

private lemma harmonicLinearAndHam_dictObservable_decomp (a : Fin 3 → ℂ) (ω s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    dictObservable harmonicLinearAndHamDict a (harmonicFlow ω s x₀) =
      (((star (a 0) - Complex.I * star (a 1)) / 2) * harmonicEigenfunctionPos x₀) *
          Complex.exp (Complex.I * (ω * s : ℂ)) +
        (((star (a 0) + Complex.I * star (a 1)) / 2) * harmonicEigenfunctionNeg x₀) *
          Complex.exp (-Complex.I * (ω * s : ℂ)) +
        star (a 2) * harmonicHamiltonianObservable x₀ := by
  rw [dictObservable_apply, dotProduct, Fin.sum_univ_three]
  simp only [Pi.star_apply, harmonicLinearAndHamDict_apply_zero,
    harmonicLinearAndHamDict_apply_one, harmonicLinearAndHamDict_apply_two,
    harmonicHamiltonianObservable_apply, harmonicHamiltonian_comp_flow]
  rw [linear_combination_polar_identity,
    isKoopmanEigenpair_iff.mp (isKoopmanEigenpair_harmonicEigenfunctionPos ω) s x₀,
    isKoopmanEigenpair_iff.mp (isKoopmanEigenpair_harmonicEigenfunctionNeg ω) s x₀,
    ← harmonicHamiltonianObservable_apply]
  have h1 : Complex.I * (ω : ℂ) * (s : ℂ) = Complex.I * (ω * s : ℂ) := by ring
  have h2 : -Complex.I * (ω : ℂ) * (s : ℂ) = -Complex.I * (ω * s : ℂ) := by ring
  rw [h1, h2]
  ring

private lemma exp_neg_I_sub_exp_I_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
  intro heq
  have him := congrArg Complex.im heq
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I] at him
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.sin_neg,
    Complex.zero_im] at him
  have : Real.sin θ = 0 := by linarith
  exact hsin this

private lemma one_sub_exp_I_ne_zero_of_sin_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    1 - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
  intro heq
  have him := congrArg Complex.im heq
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I] at him
  simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.zero_im] at him
  have : Real.sin θ = 0 := by linarith
  exact hsin this

private lemma exp_I_omega_fine_sub_alias_ne_zero (ω : ℝ) {δ_coarse δ_fine : ℝ}
    (hf_pos : 0 < δ_fine) (hf_lt : δ_fine < δ_coarse) :
    Complex.exp (Complex.I * (ω * δ_fine : ℂ)) -
      Complex.exp (Complex.I * ((ω + 2 * Real.pi / δ_coarse) * δ_fine : ℂ)) ≠ 0 := by
  have hc_pos : 0 < δ_coarse := lt_trans hf_pos hf_lt
  have hsplit : Complex.I * ((ω + 2 * Real.pi / δ_coarse) * δ_fine : ℂ) =
      Complex.I * (ω * δ_fine : ℂ) +
        ((2 * Real.pi * (δ_fine / δ_coarse) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add,
    show Complex.exp (Complex.I * (ω * δ_fine : ℂ)) -
        Complex.exp (Complex.I * (ω * δ_fine : ℂ)) *
          Complex.exp (((2 * Real.pi * (δ_fine / δ_coarse) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (ω * δ_fine : ℂ)) *
        (1 - Complex.exp (((2 * Real.pi * (δ_fine / δ_coarse) : ℝ) : ℂ) * Complex.I)) by ring]
  refine mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr ?_)
  exact (exp_two_pi_mul_I_ne_one_of_pos_of_lt_one (div_pos hf_pos hc_pos)
    ((div_lt_one hc_pos).mpr hf_lt)).symm

private lemma exp_I_omega_coarse_eq_alias (ω : ℝ) {δ_coarse : ℝ} (hc : δ_coarse ≠ 0) :
    Complex.exp (Complex.I * ((ω + 2 * Real.pi / δ_coarse) * δ_coarse : ℂ)) =
      Complex.exp (Complex.I * (ω * δ_coarse : ℂ)) := by
  have h1 : Complex.I * ((ω + 2 * Real.pi / δ_coarse) * δ_coarse : ℂ) =
      complexEig 0 (ω + 2 * Real.pi / δ_coarse) * (δ_coarse : ℂ) := by
    simp [complexEig_def]; ring
  have h2 : complexEig 0 ω * (δ_coarse : ℂ) = Complex.I * (ω * δ_coarse : ℂ) := by
    simp [complexEig_def]; ring
  rw [h1, exp_complexEig_add_two_pi_div 0 ω hc, h2]

private lemma sin_ten_ne_zero : Real.sin 10 ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro m hm
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hm_lt_4 : (m : ℝ) < 4 := by
    by_contra hge
    have h4 : (4 : ℝ) ≤ (m : ℝ) := not_lt.mp hge
    nlinarith
  have hm_gt_3 : (3 : ℝ) < (m : ℝ) := by
    by_contra hle
    have h3 : (m : ℝ) ≤ 3 := not_lt.mp hle
    nlinarith
  have hm_lt : m < 4 := Int.cast_lt.mp (by exact_mod_cast hm_lt_4)
  have hm_gt : 3 < m := Int.cast_lt.mp (by exact_mod_cast hm_gt_3)
  omega

/-- **Irregular sampling breaks aliasing for `λ_M` (`harmonicLinearDict`)** (Section V.B,
lines 467–476): if `x₀ ≠ 0` and a sampling schedule `t` contains one coarse step
`Δt_{n₀} = δ_coarse` (`sin(ω δ_coarse) ≠ 0`) and one finer step `Δt_{n₁} = δ_fine`
(`0 < δ_fine < δ_coarse`), then `0 < λ_M(0, ω + 2π / δ_coarse)`. -/
theorem lambdaM_harmonicLinear_pos_of_irregular {N : ℕ} {ω : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) (t : Fin (N + 1) → ℝ)
    {δ_coarse δ_fine : ℝ} (hf_pos : 0 < δ_fine) (hf_lt : δ_fine < δ_coarse)
    (hsin : Real.sin (ω * δ_coarse) ≠ 0) (n₀ n₁ : Fin N)
    (hn₀ : timeInterval t n₀ = δ_coarse) (hn₁ : timeInterval t n₁ = δ_fine) :
    0 < lambdaM harmonicLinearDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0
      (ω + 2 * Real.pi / δ_coarse) := by
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos n₀)⟩
  have hc_pos : 0 < δ_coarse := lt_trans hf_pos hf_lt
  set β : ℝ := ω + 2 * Real.pi / δ_coarse
  refine lt_of_le_of_ne (lambdaM_nonneg _ _ _ _ _) fun hzero ↦ ?_
  set a : Fin 2 → ℂ := uM harmonicLinearDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0 β
  have ha_unit : star a ⬝ᵥ a = 1 := star_dotProduct_uM _ _ _ _ _
  have ha_loss : paramLoss harmonicLinearDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0 β a = 0 := by
    rw [paramLoss_uM]; exact hzero.symm
  have ha_emp : empiricalKoopmanLoss (fun j ↦ harmonicFlow ω (t j) x₀) t
      (dictObservable harmonicLinearDict a) (complexEig 0 β) = 0 := by
    rw [← paramLoss_def]; exact ha_loss
  have hsteps := (empiricalKoopmanLoss_eq_zero_iff
    (fun j ↦ harmonicFlow ω (t j) x₀) t (dictObservable harmonicLinearDict a)
    (complexEig 0 β)).mp ha_emp
  set p : ℂ := ((star (a 0) - Complex.I * star (a 1)) / 2) * harmonicEigenfunctionPos x₀
  set q : ℂ := ((star (a 0) + Complex.I * star (a 1)) / 2) * harmonicEigenfunctionNeg x₀
  have hres_eq (n : Fin N) :
      p * Complex.exp (Complex.I * (ω * t n.castSucc : ℂ)) *
          (Complex.exp (Complex.I * (ω * timeInterval t n : ℂ)) -
            Complex.exp (Complex.I * (β * timeInterval t n : ℂ))) +
        q * Complex.exp (-Complex.I * (ω * t n.castSucc : ℂ)) *
          (Complex.exp (-Complex.I * (ω * timeInterval t n : ℂ)) -
            Complex.exp (Complex.I * (β * timeInterval t n : ℂ))) = 0 := by
    have hs := hsteps n
    have hsucc : t n.succ = t n.castSucc + timeInterval t n := by
      simp [timeInterval_def]
    rw [harmonicLinear_dictObservable_decomp, harmonicLinear_dictObservable_decomp, hsucc] at hs
    push_cast at hs
    have h_add1 : Complex.I * ((ω : ℂ) * ((t n.castSucc : ℂ) + (timeInterval t n : ℂ))) =
        Complex.I * (ω * t n.castSucc : ℂ) + Complex.I * (ω * timeInterval t n : ℂ) := by ring
    have h_add2 : -Complex.I * ((ω : ℂ) * ((t n.castSucc : ℂ) + (timeInterval t n : ℂ))) =
        -Complex.I * (ω * t n.castSucc : ℂ) + -Complex.I * (ω * timeInterval t n : ℂ) := by ring
    have h_eig : complexEig 0 β * (timeInterval t n : ℂ) =
        Complex.I * (β * timeInterval t n : ℂ) := by
      simp [complexEig_def]; ring
    rw [h_add1, h_add2, Complex.exp_add, Complex.exp_add, h_eig] at hs
    linear_combination hs
  have hq0 : q = 0 := by
    have h0 := hres_eq n₀
    rw [hn₀] at h0
    dsimp only [β] at h0
    push_cast at h0
    rw [exp_I_omega_coarse_eq_alias ω hc_pos.ne', sub_self, mul_zero, zero_add] at h0
    have hne : Complex.exp (-Complex.I * (ω * t n₀.castSucc : ℂ)) *
        (Complex.exp (-Complex.I * (ω * δ_coarse : ℂ)) -
          Complex.exp (Complex.I * (ω * δ_coarse : ℂ))) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (by
        rw [← Complex.ofReal_mul]; exact exp_neg_I_sub_exp_I_ne_zero hsin)
    rw [mul_assoc] at h0
    exact (mul_eq_zero.mp h0).resolve_right hne
  have hp0 : p = 0 := by
    have h1 := hres_eq n₁
    rw [hq0, zero_mul, zero_mul, add_zero, hn₁] at h1
    dsimp only [β] at h1
    push_cast at h1
    have hne := mul_ne_zero (Complex.exp_ne_zero (Complex.I * (ω * t n₁.castSucc : ℂ)))
      (exp_I_omega_fine_sub_alias_ne_zero ω hf_pos hf_lt)
    rw [mul_assoc] at h1
    exact (mul_eq_zero.mp h1).resolve_right hne
  have hp_uv : star (a 0) - Complex.I * star (a 1) = 0 := by
    have hne := harmonicEigenfunctionPos_ne_zero_of_ne_zero hx₀
    have hdiv : ((star (a 0) - Complex.I * star (a 1)) / 2) = 0 :=
      (mul_eq_zero.mp hp0).resolve_right hne
    linear_combination 2 * hdiv
  have hq_uv : star (a 0) + Complex.I * star (a 1) = 0 := by
    have hne := harmonicEigenfunctionNeg_ne_zero_of_ne_zero hx₀
    have hdiv : ((star (a 0) + Complex.I * star (a 1)) / 2) = 0 :=
      (mul_eq_zero.mp hq0).resolve_right hne
    linear_combination 2 * hdiv
  have ha0 : a 0 = 0 := star_injective (by
    rw [star_zero]; linear_combination (hp_uv + hq_uv) / 2)
  have ha1 : a 1 = 0 := star_injective (by
    rw [star_zero]
    have hI : Complex.I * star (a 1) = 0 := by linear_combination (hq_uv - hp_uv) / 2
    exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
  simp [dotProduct, Fin.sum_univ_two, ha0, ha1] at ha_unit

/-- **Irregular sampling breaks aliasing for `λ_M` (`harmonicLinearAndHamDict`)** (Section V.B,
lines 467–476): if `x₀ ≠ 0` and a sampling schedule `t` contains two coarse steps
`Δt_{n₀} = Δt_{n₁} = δ_coarse` with `sin(ω δ_coarse) ≠ 0` and distinct starting phases
`exp(-i ω t_{n₀}) ≠ exp(-i ω t_{n₁})`, plus one finer step `Δt_{n₂} = δ_fine`
(`0 < δ_fine < δ_coarse`), then `0 < λ_M(0, ω + 2π / δ_coarse)`. -/
theorem lambdaM_harmonicLinearAndHam_pos_of_irregular {N : ℕ} {ω : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) (t : Fin (N + 1) → ℝ)
    {δ_coarse δ_fine : ℝ} (hf_pos : 0 < δ_fine) (hf_lt : δ_fine < δ_coarse)
    (hsin : Real.sin (ω * δ_coarse) ≠ 0) (n₀ n₁ n₂ : Fin N)
    (hn₀ : timeInterval t n₀ = δ_coarse) (hn₁ : timeInterval t n₁ = δ_coarse)
    (hn₂ : timeInterval t n₂ = δ_fine)
    (hphase : Complex.exp (-Complex.I * (ω * t n₀.castSucc : ℂ)) ≠
      Complex.exp (-Complex.I * (ω * t n₁.castSucc : ℂ))) :
    0 < lambdaM harmonicLinearAndHamDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0
      (ω + 2 * Real.pi / δ_coarse) := by
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos n₀)⟩
  have hc_pos : 0 < δ_coarse := lt_trans hf_pos hf_lt
  set β : ℝ := ω + 2 * Real.pi / δ_coarse
  refine lt_of_le_of_ne (lambdaM_nonneg _ _ _ _ _) fun hzero ↦ ?_
  set a : Fin 3 → ℂ := uM harmonicLinearAndHamDict (fun j ↦ harmonicFlow ω (t j) x₀) t 0 β
  have ha_unit : star a ⬝ᵥ a = 1 := star_dotProduct_uM _ _ _ _ _
  have ha_loss : paramLoss harmonicLinearAndHamDict
      (fun j ↦ harmonicFlow ω (t j) x₀) t 0 β a = 0 := by
    rw [paramLoss_uM]; exact hzero.symm
  have ha_emp : empiricalKoopmanLoss (fun j ↦ harmonicFlow ω (t j) x₀) t
      (dictObservable harmonicLinearAndHamDict a) (complexEig 0 β) = 0 := by
    rw [← paramLoss_def]; exact ha_loss
  have hsteps := (empiricalKoopmanLoss_eq_zero_iff
    (fun j ↦ harmonicFlow ω (t j) x₀) t (dictObservable harmonicLinearAndHamDict a)
    (complexEig 0 β)).mp ha_emp
  set p : ℂ := ((star (a 0) - Complex.I * star (a 1)) / 2) * harmonicEigenfunctionPos x₀
  set q : ℂ := ((star (a 0) + Complex.I * star (a 1)) / 2) * harmonicEigenfunctionNeg x₀
  set h : ℂ := star (a 2) * harmonicHamiltonianObservable x₀
  have hres_eq (n : Fin N) :
      p * Complex.exp (Complex.I * (ω * t n.castSucc : ℂ)) *
          (Complex.exp (Complex.I * (ω * timeInterval t n : ℂ)) -
            Complex.exp (Complex.I * (β * timeInterval t n : ℂ))) +
        q * Complex.exp (-Complex.I * (ω * t n.castSucc : ℂ)) *
          (Complex.exp (-Complex.I * (ω * timeInterval t n : ℂ)) -
            Complex.exp (Complex.I * (β * timeInterval t n : ℂ))) +
        h * (1 - Complex.exp (Complex.I * (β * timeInterval t n : ℂ))) = 0 := by
    have hs := hsteps n
    have hsucc : t n.succ = t n.castSucc + timeInterval t n := by
      simp [timeInterval_def]
    rw [harmonicLinearAndHam_dictObservable_decomp, harmonicLinearAndHam_dictObservable_decomp,
      hsucc] at hs
    push_cast at hs
    have h_add1 : Complex.I * ((ω : ℂ) * ((t n.castSucc : ℂ) + (timeInterval t n : ℂ))) =
        Complex.I * (ω * t n.castSucc : ℂ) + Complex.I * (ω * timeInterval t n : ℂ) := by ring
    have h_add2 : -Complex.I * ((ω : ℂ) * ((t n.castSucc : ℂ) + (timeInterval t n : ℂ))) =
        -Complex.I * (ω * t n.castSucc : ℂ) + -Complex.I * (ω * timeInterval t n : ℂ) := by ring
    have h_eig : complexEig 0 β * (timeInterval t n : ℂ) =
        Complex.I * (β * timeInterval t n : ℂ) := by
      simp [complexEig_def]; ring
    rw [h_add1, h_add2, Complex.exp_add, Complex.exp_add, h_eig] at hs
    linear_combination hs
  have h_coarse0 := hres_eq n₀
  have h_coarse1 := hres_eq n₁
  rw [hn₀] at h_coarse0
  dsimp only [β] at h_coarse0
  push_cast at h_coarse0
  rw [exp_I_omega_coarse_eq_alias ω hc_pos.ne', sub_self, mul_zero, zero_add] at h_coarse0
  rw [hn₁] at h_coarse1
  dsimp only [β] at h_coarse1
  push_cast at h_coarse1
  rw [exp_I_omega_coarse_eq_alias ω hc_pos.ne', sub_self, mul_zero, zero_add] at h_coarse1
  have hq0 : q = 0 := by
    have hdiff : q * ((Complex.exp (-Complex.I * (ω * δ_coarse : ℂ)) -
        Complex.exp (Complex.I * (ω * δ_coarse : ℂ))) *
        (Complex.exp (-Complex.I * (ω * t n₀.castSucc : ℂ)) -
          Complex.exp (-Complex.I * (ω * t n₁.castSucc : ℂ)))) = 0 := by
      linear_combination h_coarse0 - h_coarse1
    exact (mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero
      (by rw [← Complex.ofReal_mul]; exact exp_neg_I_sub_exp_I_ne_zero hsin)
      (sub_ne_zero.mpr hphase))
  have hh0 : h = 0 := by
    rw [hq0, zero_mul, zero_mul, zero_add] at h_coarse0
    exact (mul_eq_zero.mp h_coarse0).resolve_right
      (by rw [← Complex.ofReal_mul]; exact one_sub_exp_I_ne_zero_of_sin_ne_zero hsin)
  have hp0 : p = 0 := by
    have h2 := hres_eq n₂
    rw [hq0, hh0, zero_mul, zero_mul, add_zero, zero_mul, add_zero, hn₂] at h2
    dsimp only [β] at h2
    push_cast at h2
    have hne := mul_ne_zero (Complex.exp_ne_zero (Complex.I * (ω * t n₂.castSucc : ℂ)))
      (exp_I_omega_fine_sub_alias_ne_zero ω hf_pos hf_lt)
    rw [mul_assoc] at h2
    exact (mul_eq_zero.mp h2).resolve_right hne
  have hp_uv : star (a 0) - Complex.I * star (a 1) = 0 := by
    have hdiv : ((star (a 0) - Complex.I * star (a 1)) / 2) = 0 :=
      (mul_eq_zero.mp hp0).resolve_right (harmonicEigenfunctionPos_ne_zero_of_ne_zero hx₀)
    linear_combination 2 * hdiv
  have hq_uv : star (a 0) + Complex.I * star (a 1) = 0 := by
    have hdiv : ((star (a 0) + Complex.I * star (a 1)) / 2) = 0 :=
      (mul_eq_zero.mp hq0).resolve_right (harmonicEigenfunctionNeg_ne_zero_of_ne_zero hx₀)
    linear_combination 2 * hdiv
  have ha0 : a 0 = 0 := star_injective (by
    rw [star_zero]; linear_combination (hp_uv + hq_uv) / 2)
  have ha1 : a 1 = 0 := star_injective (by
    rw [star_zero]
    have hI : Complex.I * star (a 1) = 0 := by linear_combination (hq_uv - hp_uv) / 2
    exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
  have ha2 : a 2 = 0 := star_injective (by
    rw [star_zero]
    have hH_ne : harmonicHamiltonianObservable x₀ ≠ 0 := by
      rw [harmonicHamiltonianObservable_apply, harmonicHamiltonian_apply]
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num)
        (sum_sq_ne_zero_of_ne_zero hx₀))
    exact (mul_eq_zero.mp hh0).resolve_right hH_ne)
  simp [dotProduct, Fin.sum_univ_three, ha0, ha1, ha2] at ha_unit

/-- **Benchmark irregular-sampling de-aliasing for `λ_M` (`harmonicLinearDict` and
`harmonicLinearAndHamDict`)** (Section V.B, lines 467–476): at `ω = 50`, `x₀ = (1, 0)`, and the
irregular schedule `t = ![0, 1/5, 2/5, 41/100]` combining coarse (`0.2`) and fine (`0.01`)
intervals, the coarse aliased frequency `β = 50 + 10 π = ω + 2π / δ_coarse` has strictly positive
`λ_M` for both dictionaries. -/
theorem lambdaM_harmonicBenchmark_pos :
    let t : Fin 4 → ℝ := ![0, 1 / 5, 2 / 5, 41 / 100]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    0 < lambdaM harmonicLinearDict (fun j ↦ harmonicFlow harmonicBenchmarkOmega (t j) x₀) t 0
        (harmonicBenchmarkOmega + 2 * Real.pi / harmonicBenchmarkCoarseStep) ∧
      0 < lambdaM harmonicLinearAndHamDict
        (fun j ↦ harmonicFlow harmonicBenchmarkOmega (t j) x₀) t 0
        (harmonicBenchmarkOmega + 2 * Real.pi / harmonicBenchmarkCoarseStep) := by
  dsimp only
  set t : Fin 4 → ℝ := ![0, 1 / 5, 2 / 5, 41 / 100]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x₀] at h0
  have hdt0 : timeInterval t 0 = harmonicBenchmarkCoarseStep := by
    simp [timeInterval_def, t, harmonicBenchmarkCoarseStep_def]
  have hdt1 : timeInterval t 1 = harmonicBenchmarkCoarseStep := by
    simp [timeInterval_def, t, harmonicBenchmarkCoarseStep_def]; norm_num
  have hdt2 : timeInterval t 2 = harmonicBenchmarkFineStep := by
    simp [timeInterval_def, t, harmonicBenchmarkFineStep_def]; norm_num
  have hsin : Real.sin (harmonicBenchmarkOmega * harmonicBenchmarkCoarseStep) ≠ 0 := by
    rw [harmonicBenchmarkOmega_def, harmonicBenchmarkCoarseStep_def]
    norm_num [sin_ten_ne_zero]
  have hphase :
      Complex.exp (-Complex.I * (harmonicBenchmarkOmega * t (0 : Fin 3).castSucc : ℂ)) ≠
        Complex.exp (-Complex.I * (harmonicBenchmarkOmega * t (1 : Fin 3).castSucc : ℂ)) := by
    intro heq
    have hdiv := congrArg (fun z ↦ z * Complex.exp (Complex.I *
      (harmonicBenchmarkOmega * t (1 : Fin 3).castSucc : ℂ))) heq
    have hprod0 : Complex.exp (-Complex.I *
        (harmonicBenchmarkOmega * t (0 : Fin 3).castSucc : ℂ)) *
        Complex.exp (Complex.I * (harmonicBenchmarkOmega * t (1 : Fin 3).castSucc : ℂ)) =
        Complex.exp (Complex.I * (10 : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      change (-Complex.I * (harmonicBenchmarkOmega * t 0 : ℂ) +
        Complex.I * (harmonicBenchmarkOmega * t 1 : ℂ)) = Complex.I * (10 : ℂ)
      simp only [t, harmonicBenchmarkOmega_def]
      norm_num
    have hprod1 : Complex.exp (-Complex.I *
        (harmonicBenchmarkOmega * t (1 : Fin 3).castSucc : ℂ)) *
        Complex.exp (Complex.I * (harmonicBenchmarkOmega * t (1 : Fin 3).castSucc : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hprod0, hprod1] at hdiv
    have h1 := sub_eq_zero.mpr hdiv.symm
    exact one_sub_exp_I_ne_zero_of_sin_ne_zero sin_ten_ne_zero h1
  refine ⟨lambdaM_harmonicLinear_pos_of_irregular hx₀ t
    (by norm_num [harmonicBenchmarkFineStep_def])
    (by norm_num [harmonicBenchmarkFineStep_def, harmonicBenchmarkCoarseStep_def])
    hsin 0 2 hdt0 hdt2,
    lambdaM_harmonicLinearAndHam_pos_of_irregular hx₀ t
      (by norm_num [harmonicBenchmarkFineStep_def])
      (by norm_num [harmonicBenchmarkFineStep_def, harmonicBenchmarkCoarseStep_def])
      hsin 0 1 2 hdt0 hdt1 hdt2 hphase⟩

end HarmonicDictionaries

end Papers.arxiv_2604_11715
