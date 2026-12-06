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

public import Papers.arxiv_2604_11715.EigenvalueGradient
public import Papers.arxiv_2604_11715.KoopmanFormulation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Loss Landscape Analysis: Symmetry, Periodicity, Aliasing, and Phase Alignment

This module formalizes the `β`-reflection symmetry from Section III (line 180) and Section V.B
(line 476), together with the global and local loss-landscape analysis in Section IV (*Loss
landscape analysis*, lines 259–436) of Cho and Sowers (`arXiv:2604.11715v1`):

1. **`β`-reflection symmetry for real-valued dictionaries (Section III, line 180; Section V.B,
   line 476)**: conjugation symmetry of `dictResidual` and `matC`, loss reflection symmetry
   `paramLoss G x t α (-β) (star a) = paramLoss G x t α β a`, evenness
   `lambdaM G x t α (-β) = lambdaM G x t α β` for real-valued `G`, and Formalization Note 1
   counterexamples showing that symmetry fails for complex-valued `G`.
2. **Sampled observable values `φ_n`, cross-terms `ψ_n`, and trigonometric expansion (Section IV,
   lines 264–332)**: `samplePhi`, `samplePsi`, `samplePsiInterval`, general and regular-sampling
   expansions, exact matrix expansion `koopmanLossMatrix_eq_expanded`, and Formalization Note 2
   counterexamples refuting `paperExpandedMatrixC` (`G^T` and `-2 Re(e^{λ Δt_n})`).
3. **Proposition 2 and Nyquist–Shannon aliasing (Section IV,
   lines 262–335)**: `IsRegularSampling t δ`, `2π / δ`-periodicity of `dictResidual`, `matC`,
   `paramLoss`, and `lambdaM` in `β`, Nyquist–Shannon frequency-band identifiability
   (`eq_of_mem_frequencyBand_of_aliased`), and in-band aliasing
   (`exists_aliased_frequencies_in_band`).
4. **Partial derivative formulas and phase alignment (Section IV,
   lines 399–432)**: closed-form partial derivatives `gradAlphaFormula` and `gradBetaFormula`
   for `paramLoss` and `lambdaM`, `Complex.arg` polar-branch phase alignment
   (`arg_succ_eq_add_two_pi_int_of_koopman_invariance`,
   `gradBetaFormula_eq_sin_sum_of_koopman_invariance`,
   `hasDerivAt_lambdaM_beta_of_koopman_invariance`), second derivative of `paramLoss` in `β` at
   `β = β^*` (`hasDerivAt_deriv_paramLoss_beta_at_true_freq`), and an explicit joint
   intended-domain non-vacuity witness.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_11715

open Filter Function MeasureTheory Matrix Set
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix NNReal Topology

variable {X : Type*} {N M : ℕ}

/-! ### 1. `β`-Reflection Symmetry for Real-Valued Dictionaries (Section III & Section V.B) -/

/-- Complex conjugation of `Complex.exp (complexEig α β * (Δt : ℂ))` negates the frequency `β`. -/
lemma star_exp_complexEig_mul_ofReal (α β Δt : ℝ) :
    star (Complex.exp (complexEig α β * (Δt : ℂ))) =
      Complex.exp (complexEig α (-β) * (Δt : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, ← Complex.star_def, star_complexEig,
    Complex.star_def, Complex.conj_ofReal]

/-- Decomposition `e^{(α + i β) Δt} = e^{α Δt} e^{i β Δt}` for real `α, β, Δt`. -/
lemma exp_complexEig_mul_ofReal (α β Δt : ℝ) :
    Complex.exp (complexEig α β * (Δt : ℂ)) =
      (Real.exp (α * Δt) : ℂ) * Complex.exp (Complex.I * (β * Δt : ℂ)) := by
  have hsplit : complexEig α β * (Δt : ℂ) =
      ((α * Δt : ℝ) : ℂ) + Complex.I * (β * Δt : ℂ) := by
    simp only [complexEig_def, Complex.ofReal_mul]; ring
  rw [hsplit, Complex.exp_add, Complex.ofReal_exp]

/-- Norm of `e^{(α + i β) Δt}` equals `e^{α Δt}`. -/
lemma norm_exp_complexEig_mul_ofReal (α β Δt : ℝ) :
    ‖Complex.exp (complexEig α β * (Δt : ℂ))‖ = Real.exp (α * Δt) := by
  rw [Complex.norm_exp]
  have hre : (complexEig α β * (Δt : ℂ)).re = α * Δt := by simp [complexEig_def]
  rw [hre]

/-- For a real-valued dictionary `G` (`∀ p, star (G p) = G p`), negating `β` conjugates the
dictionary residual vector `dictResidual` at every sample transition `n` (Section III, line 180). -/
theorem dictResidual_neg_beta_of_real (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (n : Fin N) (hG : ∀ p : X, star (G p) = G p) :
    dictResidual G x t (complexEig α (-β)) n = star (dictResidual G x t (complexEig α β) n) := by
  ext m
  have hG_succ : star (G (x n.succ) m) = G (x n.succ) m := congrFun (hG (x n.succ)) m
  have hG_cast : star (G (x n.castSucc) m) = G (x n.castSucc) m := congrFun (hG (x n.castSucc)) m
  simp only [dictResidual_apply, Pi.star_apply, star_sub, star_mul',
    star_exp_complexEig_mul_ofReal, hG_succ, hG_cast]

/-- For a real-valued dictionary `G`, negating `β` conjugates the matrix `C(α, β)` entrywise:
`C(α, -β) = conj(C(α, β))` (Section III, line 180). -/
theorem matC_neg_beta_of_real (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (hG : ∀ p : X, star (G p) = G p) :
    matC G x t α (-β) = (matC G x t α β).map star := by
  ext i j
  simp only [matC_def, koopmanLossMatrix_apply, Matrix.map_apply,
    dictResidual_neg_beta_of_real G x t α β _ hG, Pi.star_apply]
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul, ← Complex.star_def]

/-- For a real-valued dictionary `G`, the parameterized loss satisfies the reflection symmetry
`L(α, -β, conj(a)) = L(α, β, a)` (Section III, line 180). -/
theorem paramLoss_neg_beta_of_real (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (a : Fin M → ℂ) (hG : ∀ p : X, star (G p) = G p) :
    paramLoss G x t α (-β) (star a) = paramLoss G x t α β a := by
  simp only [paramLoss_def, empiricalKoopmanLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dictObservable_residual_eq_dotProduct, dictObservable_residual_eq_dotProduct,
    dictResidual_neg_beta_of_real G x t α β n hG]
  have hdot : star (star a) ⬝ᵥ star (dictResidual G x t (complexEig α β) n) =
      star (star a ⬝ᵥ dictResidual G x t (complexEig α β) n) := by
    rw [star_dotProduct, dotProduct_comm, star_star]
  rw [hdot, norm_star]

private lemma lambdaM_neg_beta_le_of_real [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (α β : ℝ) (hG : ∀ p : X, star (G p) = G p) :
    lambdaM G x t α (-β) ≤ lambdaM G x t α β := by
  have hunit : star (star (uM G x t α β)) ⬝ᵥ star (uM G x t α β) = 1 := by
    rw [star_star, dotProduct_comm, star_dotProduct_uM]
  calc lambdaM G x t α (-β)
      ≤ paramLoss G x t α (-β) (star (uM G x t α β)) :=
        lambdaM_le_paramLoss_of_unit G x t α (-β) hunit
    _ = paramLoss G x t α β (uM G x t α β) :=
        paramLoss_neg_beta_of_real G x t α β (uM G x t α β) hG
    _ = lambdaM G x t α β := paramLoss_uM G x t α β

/-- For a real-valued dictionary `G`, the reduced eigenvalue objective `λ_M(α, β)` is symmetric
with respect to `β`: `λ_M(α, -β) = λ_M(α, β)` (Section III, line 180; Section V.B, line 476). -/
theorem lambdaM_neg_beta_of_real [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (hG : ∀ p : X, star (G p) = G p) :
    lambdaM G x t α (-β) = lambdaM G x t α β :=
  le_antisymm (lambdaM_neg_beta_le_of_real G x t α β hG)
    (by simpa using lambdaM_neg_beta_le_of_real G x t α (-β) hG)

/-- Complex dictionary on `EuclideanSpace ℝ (Fin 1)` with `G(0) = ![1]` and `G(1) = ![i]`,
witnessing that `β`-reflection symmetry (`main.tex`, line 180) fails without real-valuedness. -/
@[nolint defsWithUnderscore]
noncomputable def complexSymmCounterexampleDict (p : EuclideanSpace ℝ (Fin 1)) : Fin 1 → ℂ :=
  ![((1 - p 0 : ℝ) : ℂ) + (p 0 : ℂ) * Complex.I]

/-- Definitional unfolding of `complexSymmCounterexampleDict`. -/
lemma complexSymmCounterexampleDict_def (p : EuclideanSpace ℝ (Fin 1)) :
    complexSymmCounterexampleDict p = ![((1 - p 0 : ℝ) : ℂ) + (p 0 : ℂ) * Complex.I] := by
  rfl

/-- Sample trajectory `x₀ = (0)`, `x₁ = (1)` in `EuclideanSpace ℝ (Fin 1)` for
`paramLoss_neg_beta_not_symmetric_complex`. -/
@[nolint defsWithUnderscore]
noncomputable def complexSymmCounterexampleTraj : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]

/-- Definitional unfolding of `complexSymmCounterexampleTraj`. -/
lemma complexSymmCounterexampleTraj_def :
    complexSymmCounterexampleTraj = ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]] := by
  rfl

/-- Standing-hypothesis admissibility check for the Formalization Note 1 and 2 counterexamples:
`t = ![0, 1]` is strictly increasing, `complexSymmCounterexampleDict` and the real dictionary
`![1 - p₀, p₀]` are both `ℂ`-linearly independent, and `complexSymmCounterexampleTraj` is sampled
along a genuine globally Lipschitz autonomous flow on `EuclideanSpace ℝ (Fin 1)`. -/
theorem complexSymmCounterexample_admissible :
    let t : Fin 2 → ℝ := ![0, 1]
    StrictMono t ∧
      LinearIndependent ℂ (fun m (p : EuclideanSpace ℝ (Fin 1)) ↦
        complexSymmCounterexampleDict p m) ∧
      LinearIndependent ℂ (fun m (p : EuclideanSpace ℝ (Fin 1)) ↦
        (![((1 - p 0 : ℝ) : ℂ), (p 0 : ℂ)] : Fin 2 → ℂ) m) ∧
      ∃ (V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (K : ℝ≥0)
        (_ : LipschitzWith K V) (Φ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (x₀ : EuclideanSpace ℝ (Fin 1)),
        IsIntegralFlow V Φ ∧ IsFlowGroup Φ ∧
          ∀ k : Fin 2, complexSymmCounterexampleTraj k = Φ (t k) x₀ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [linearIndependent_iff']
    intro s c hc i hi
    have hfin : i = 0 := Subsingleton.elim i 0
    subst hfin
    have hev := congrFun hc (WithLp.toLp 2 ![0])
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      complexSymmCounterexampleDict_def] at hev
    rw [Finset.sum_eq_single (0 : Fin 1) (fun j _ hj ↦ absurd (Subsingleton.elim j 0) hj)
      (fun hm ↦ absurd hi hm)] at hev
    simpa using hev
  · rw [linearIndependent_iff']
    intro s c hc i hi
    fin_cases i
    · have hev := congrFun hc (WithLp.toLp 2 ![0])
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      rw [Finset.sum_eq_single (0 : Fin 2)
        (fun j _ hj ↦ by fin_cases j <;> simp_all)
        (fun hm ↦ absurd hi hm)] at hev
      simpa using hev
    · have hev := congrFun hc (WithLp.toLp 2 ![1])
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      rw [Finset.sum_eq_single (1 : Fin 2)
        (fun j _ hj ↦ by fin_cases j <;> simp_all)
        (fun hm ↦ absurd hi hm)] at hev
      simpa using hev
  · set V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    set Φ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun s p ↦ p + s • WithLp.toLp 2 ![1]
    have hV : LipschitzWith 0 V := LipschitzWith.const _
    have hdiff : IsDifferentialFlow V Φ := by
      rw [isDifferentialFlow_iff]
      intro p
      refine ⟨by simp [Φ], fun s ↦ ?_⟩
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const
        (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))).const_add p
    have hgrp : IsFlowGroup Φ := by
      rw [isFlowGroup_iff]
      exact ⟨fun p ↦ by simp [Φ], fun s u p ↦ by ext j; simp [Φ]; ring⟩
    refine ⟨V, 0, hV, Φ, WithLp.toLp 2 ![0], hdiff.isIntegralFlow hV.continuous, hgrp, fun k ↦ ?_⟩
    fin_cases k
    · ext j; simp [complexSymmCounterexampleTraj_def, Φ]
    · ext j; simp [complexSymmCounterexampleTraj_def, Φ]

/-- **Formalization Note 1 (`main.tex:180`, complex-dictionary counterexample for `paramLoss`)**:
when `G : ℝ^1 → ℂ^1` is complex-valued (`G(x₀) = ![1]`, `G(x₁) = ![i]`, `t = ![0, 1]`, `α = 0`,
`β = π / 2`), reflecting `β ↦ -β` violates symmetry of `paramLoss` both at `a = ![1]` and
after arbitrary unit-vector reparameterization `b` (including `star a`):
`paramLoss ... 0 (π / 2) ![1] = 0` whereas `paramLoss ... 0 (-(π / 2)) b = 4`. -/
theorem paramLoss_neg_beta_not_symmetric_complex :
    let t : Fin 2 → ℝ := ![0, 1]
    paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 (Real.pi / 2)
        ![1] = 0 ∧
      paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 (-(Real.pi / 2))
        (star ![1]) = 4 ∧
      paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 (-(Real.pi / 2))
        ![1] ≠ paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0
          (Real.pi / 2) ![1] ∧
      ∀ b : Fin 1 → ℂ, star b ⬝ᵥ b = 1 →
        paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 (-(Real.pi / 2))
          b = 4 := by
  dsimp only
  set t : Fin 2 → ℝ := ![0, 1]
  have hG0 : complexSymmCounterexampleDict (complexSymmCounterexampleTraj 0) 0 = 1 := by
    simp [complexSymmCounterexampleDict_def, complexSymmCounterexampleTraj_def]
  have hG1 : complexSymmCounterexampleDict (complexSymmCounterexampleTraj 1) 0 = Complex.I := by
    simp [complexSymmCounterexampleDict_def, complexSymmCounterexampleTraj_def]
  have hexp_pos :
      Complex.exp (complexEig 0 (Real.pi / 2) * (timeInterval t 0 : ℂ)) = Complex.I := by
    have hdt : timeInterval t 0 = 1 := by simp [t]
    rw [hdt, complexEig_def]
    simp only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_ofNat, zero_add,
      Complex.ofReal_one, mul_one, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hexp_neg :
      Complex.exp (complexEig 0 (-(Real.pi / 2)) * (timeInterval t 0 : ℂ)) = -Complex.I := by
    have hdt : timeInterval t 0 = 1 := by simp [t]
    have heq : complexEig 0 (-(Real.pi / 2)) * ((1 : ℝ) : ℂ) =
        (-(Real.pi / 2 : ℂ)) * Complex.I := by
      rw [complexEig_def]; push_cast; ring
    rw [hdt, heq, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have h0s : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
  have hpos_val :
      paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0
        (Real.pi / 2) ![1] = 0 := by
    rw [paramLoss_def, empiricalKoopmanLoss_def, Fin.sum_univ_one,
      dictObservable_residual_eq_dotProduct]
    simp only [Nat.cast_one, one_div, inv_one, one_mul, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, dictResidual_apply, Fin.castSucc_zero, h0s,
      hG1, hG0, hexp_pos, mul_one, sub_self, mul_zero, norm_zero]
    norm_num
  have hneg_any : ∀ b : Fin 1 → ℂ, star b ⬝ᵥ b = 1 →
      paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0
        (-(Real.pi / 2)) b = 4 := by
    intro b hb
    have hb_norm : ‖b 0‖ ^ 2 = 1 := by
      have hc : ((‖b 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
        simpa [dotProduct, Complex.conj_mul'] using hb
      exact_mod_cast hc
    rw [paramLoss_def, empiricalKoopmanLoss_def, Fin.sum_univ_one,
      dictObservable_residual_eq_dotProduct]
    simp only [Nat.cast_one, one_div, inv_one, one_mul, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, dictResidual_apply, Fin.castSucc_zero,
      h0s, hG1, hG0, hexp_neg, mul_one, Pi.star_apply]
    have hres : Complex.I - -Complex.I = (2 : ℂ) * Complex.I := by ring
    have hnorm_res : ‖Complex.I - -Complex.I‖ = 2 := by
      rw [hres, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [norm_mul, norm_star, hnorm_res, mul_pow, mul_comm (‖b 0‖ ^ 2), hb_norm]
    norm_num
  have hstar_unit : star (![(1 : ℂ)]) ⬝ᵥ ![(1 : ℂ)] = 1 := by
    simp [dotProduct]
  have hneg_star :
      paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0
        (-(Real.pi / 2)) (star ![1]) = 4 := by
    have hunit : star (star (![(1 : ℂ)])) ⬝ᵥ star (![(1 : ℂ)]) = 1 := by
      simpa using hstar_unit
    exact hneg_any (star ![1]) hunit
  have hneg_one :
      paramLoss complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0
        (-(Real.pi / 2)) ![1] = 4 :=
    hneg_any ![1] hstar_unit
  refine ⟨hpos_val, hneg_star, ?_, hneg_any⟩
  rw [hpos_val, hneg_one]
  norm_num

/-- **Formalization Note 1 (`main.tex:180`, complex-dictionary counterexample for `lambdaM`)**:
the reduced objective `λ_M(α, β)` also fails `β`-reflection symmetry for complex dictionaries:
`λ_M(0, π / 2) = 0` while `λ_M(0, -(π / 2)) = 4`. -/
theorem lambdaM_neg_beta_not_symmetric_complex :
    let t : Fin 2 → ℝ := ![0, 1]
    lambdaM complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 (Real.pi / 2) = 0 ∧
      lambdaM complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0
        (-(Real.pi / 2)) = 4 ∧
      lambdaM complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 (-(Real.pi / 2)) ≠
        lambdaM complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 (Real.pi / 2) := by
  dsimp only
  set t : Fin 2 → ℝ := ![0, 1]
  rcases paramLoss_neg_beta_not_symmetric_complex with ⟨hpos, _, _, hneg⟩
  have hunit1 : star (![(1 : ℂ)]) ⬝ᵥ ![(1 : ℂ)] = 1 := by
    simp [dotProduct]
  have hlam_pos :
      lambdaM complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 (Real.pi / 2) = 0 :=
    le_antisymm
      ((lambdaM_le_paramLoss_of_unit _ _ _ _ _ hunit1).trans_eq hpos)
      (lambdaM_nonneg _ _ _ _ _)
  have hlam_neg :
      lambdaM complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0
        (-(Real.pi / 2)) = 4 := by
    rw [← paramLoss_uM complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0
      (-(Real.pi / 2))]
    exact hneg _ (star_dotProduct_uM _ _ _ _ _)
  refine ⟨hlam_pos, hlam_neg, ?_⟩
  rw [hlam_pos, hlam_neg]
  norm_num

/-! ### 2. Sampled Observables `φ_n`, Cross-Terms `ψ_n`, and Loss Expansions (Section IV) -/

/-- Sampled dictionary observable `φ_k = a† G(x(t_k))` at sample index `k ∈ {0, …, N}`
(Section IV, line 267). -/
@[nolint defsWithUnderscore]
def samplePhi (G : X → Fin M → ℂ) (x : Fin (N + 1) → X) (a : Fin M → ℂ)
    (k : Fin (N + 1)) : ℂ := dictObservable G a (x k)

/-- Definitional unfolding of `samplePhi`. -/
lemma samplePhi_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X) (a : Fin M → ℂ)
    (k : Fin (N + 1)) : samplePhi G x a k = dictObservable G a (x k) := by
  rfl

/-- Simp evaluation of `samplePhi`. -/
@[simp, grind =]
lemma samplePhi_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X) (a : Fin M → ℂ)
    (k : Fin (N + 1)) : samplePhi G x a k = star a ⬝ᵥ G (x k) := by
  rw [samplePhi_def, dictObservable_apply]

/-- Regular-sampling cross-term `ψ_n = e^{α δ} φ_n conj(φ_{n+1})` from Proposition 2
(Section IV, line 268). -/
@[nolint defsWithUnderscore]
noncomputable def samplePsi (G : X → Fin M → ℂ) (x : Fin (N + 1) → X) (a : Fin M → ℂ)
    (α δ : ℝ) (n : Fin N) : ℂ :=
  (Real.exp (α * δ) : ℂ) * samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)

/-- Definitional unfolding of `samplePsi`. -/
lemma samplePsi_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X) (a : Fin M → ℂ)
    (α δ : ℝ) (n : Fin N) : samplePsi G x a α δ n =
      (Real.exp (α * δ) : ℂ) * samplePhi G x a n.castSucc * star (samplePhi G x a n.succ) := by
  rfl

/-- Simp evaluation of `samplePsi`. -/
@[simp, grind =]
lemma samplePsi_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X) (a : Fin M → ℂ)
    (α δ : ℝ) (n : Fin N) : samplePsi G x a α δ n =
      (Real.exp (α * δ) : ℂ) * samplePhi G x a n.castSucc * star (samplePhi G x a n.succ) := by
  rfl

/-- General time-interval cross-term `ψ_n(Δt_n) = e^{α Δt_n} φ_n conj(φ_{n+1})` for arbitrary
sampling intervals `Δt_n = t_{n+1} - t_n` (Section IV, lines 268 and 405). -/
@[nolint defsWithUnderscore]
noncomputable def samplePsiInterval (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α : ℝ) (n : Fin N) : ℂ :=
  (Real.exp (α * timeInterval t n) : ℂ) *
    samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)

/-- Definitional unfolding of `samplePsiInterval`. -/
lemma samplePsiInterval_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α : ℝ) (n : Fin N) :
    samplePsiInterval G x t a α n = (Real.exp (α * timeInterval t n) : ℂ) *
      samplePhi G x a n.castSucc * star (samplePhi G x a n.succ) := by
  rfl

/-- Simp evaluation of `samplePsiInterval`. -/
@[simp, grind =]
lemma samplePsiInterval_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α : ℝ) (n : Fin N) :
    samplePsiInterval G x t a α n = (Real.exp (α * timeInterval t n) : ℂ) *
      samplePhi G x a n.castSucc * star (samplePhi G x a n.succ) := by
  rfl

/-- When `Δt_n = δ`, the general cross-term `samplePsiInterval` coincides with `samplePsi`. -/
lemma samplePsiInterval_eq_samplePsi (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α δ : ℝ) (n : Fin N) (hδ : timeInterval t n = δ) :
    samplePsiInterval G x t a α n = samplePsi G x a α δ n := by
  rw [samplePsiInterval_def, samplePsi_def, hδ]

private lemma norm_sub_sq_complex (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (v * star u).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Expansion of a single sample residual squared norm
`‖φ_{n+1} - e^{(α + i β) Δt_n} φ_n‖^2` into `‖φ_{n+1}‖^2 + e^{2 α Δt_n} ‖φ_n‖^2 -
2 Re(e^{i β Δt_n} ψ_n(Δt_n))` (Section IV, lines 298–320). -/
lemma norm_samplePhi_residual_sq (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (a : Fin M → ℂ) (n : Fin N) :
    ‖samplePhi G x a n.succ -
        Complex.exp (complexEig α β * (timeInterval t n : ℂ)) * samplePhi G x a n.castSucc‖ ^ 2 =
      ‖samplePhi G x a n.succ‖ ^ 2 +
        Real.exp (2 * α * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
        2 * (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
          samplePsiInterval G x t a α n).re := by
  rw [norm_sub_sq_complex, norm_mul, norm_exp_complexEig_mul_ofReal, mul_pow, ← Real.exp_nat_mul]
  have hexp2 : ((2 : ℕ) : ℝ) * (α * timeInterval t n) = 2 * α * timeInterval t n := by
    push_cast; ring
  have hcross : Complex.exp (complexEig α β * (timeInterval t n : ℂ)) *
      samplePhi G x a n.castSucc * star (samplePhi G x a n.succ) =
      Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) * samplePsiInterval G x t a α n := by
    rw [exp_complexEig_mul_ofReal, samplePsiInterval_def]; ring
  rw [hexp2, hcross]

/-- Trigonometric expansion of `paramLoss` for arbitrary sampling intervals `Δt_n`
(Section IV, lines 280–320):
`L(α, β, a) = (1 / N) ∑_{n=1}^N (‖φ_{n+1}‖^2 + e^{2 α Δt_n} ‖φ_n‖^2 -
2 Re(e^{i β Δt_n} ψ_n(Δt_n)))`. -/
theorem paramLoss_eq_sum_samplePhi_samplePsiInterval (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (α β : ℝ) (a : Fin M → ℂ) :
    paramLoss G x t α β a = (1 / (N : ℝ)) * ∑ n : Fin N,
      (‖samplePhi G x a n.succ‖ ^ 2 +
        Real.exp (2 * α * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
        2 * (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
          samplePsiInterval G x t a α n).re) := by
  rw [paramLoss_def, empiricalKoopmanLoss_def]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ norm_samplePhi_residual_sq G x t α β a n

/-- Trigonometric expansion of `paramLoss` under regular sampling `∀ n, Δt_n = δ`
(Section IV, lines 321–331):
`L(α, β, a) = (1 / N) ∑_{n=1}^N (‖φ_{n+1}‖^2 + e^{2 α δ} ‖φ_n‖^2) -
(2 / N) Re(∑_{n=1}^N e^{i β δ} ψ_n)`. -/
theorem paramLoss_eq_regular_expansion (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (α β δ : ℝ) (a : Fin M → ℂ)
    (hδ : ∀ n : Fin N, timeInterval t n = δ) :
    paramLoss G x t α β a =
      (1 / (N : ℝ)) * ∑ n : Fin N,
        (‖samplePhi G x a n.succ‖ ^ 2 + Real.exp (2 * α * δ) * ‖samplePhi G x a n.castSucc‖ ^ 2) -
      (2 / (N : ℝ)) * (∑ n : Fin N,
        Complex.exp (Complex.I * (β * δ : ℂ)) * samplePsi G x a α δ n).re := by
  rw [paramLoss_eq_sum_samplePhi_samplePsiInterval]
  have hcongr :
      (∑ n : Fin N, (‖samplePhi G x a n.succ‖ ^ 2 +
        Real.exp (2 * α * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
        2 * (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
          samplePsiInterval G x t a α n).re)) =
      (∑ n : Fin N, (‖samplePhi G x a n.succ‖ ^ 2 +
        Real.exp (2 * α * δ) * ‖samplePhi G x a n.castSucc‖ ^ 2)) -
      2 * (∑ n : Fin N, Complex.exp (Complex.I * (β * δ : ℂ)) * samplePsi G x a α δ n).re := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.re_sum]
    congr 1
    · exact Finset.sum_congr rfl fun n _ ↦ by rw [hδ n]
    · congr 1
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [samplePsiInterval_eq_samplePsi G x t a α δ n (hδ n), hδ n]
  rw [hcongr]; ring

/-- Exact Hermitian expansion of `koopmanLossMatrix`, repairing the
transpose and unsymmetrized real-part cross-term in `main.tex` lines 289–294 (Formalization Note 2):
`C(λ) = (1 / N) ∑_n (G(x_{n+1}) G(x_{n+1})† + e^{2 Re(λ) Δt_n} G(x_n) G(x_n)† -
(conj(e^{λ Δt_n}) G(x_{n+1}) G(x_n)† + e^{λ Δt_n} G(x_n) G(x_{n+1})†))`. -/
theorem koopmanLossMatrix_eq_expanded (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) :
    koopmanLossMatrix G x t lam = ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ n : Fin N,
      (Matrix.vecMulVec (G (x n.succ)) (star (G (x n.succ))) +
        (Real.exp (2 * lam.re * timeInterval t n) : ℂ) •
          Matrix.vecMulVec (G (x n.castSucc)) (star (G (x n.castSucc))) -
        (star (Complex.exp (lam * (timeInterval t n : ℂ))) •
          Matrix.vecMulVec (G (x n.succ)) (star (G (x n.castSucc))) +
          Complex.exp (lam * (timeInterval t n : ℂ)) •
            Matrix.vecMulVec (G (x n.castSucc)) (star (G (x n.succ))))) := by
  ext i j
  simp only [koopmanLossMatrix_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set z := Complex.exp (lam * (timeInterval t n : ℂ))
  have hz_norm : z * star z = (Real.exp (2 * lam.re * timeInterval t n) : ℂ) := by
    have hre : (lam * (timeInterval t n : ℂ)).re = lam.re * timeInterval t n := by simp
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp, hre,
      ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  simp only [dictResidual_apply, Pi.star_apply, star_sub, star_mul']
  linear_combination G (x n.castSucc) i * star (G (x n.castSucc) j) * hz_norm

/-- The literal expanded matrix formula written in the Section IV proof of Proposition 2
(`main.tex`, lines 289–294), using transpose `G^T` instead of `G†` and a single unsymmetrized
`-2 Re(e^{λ Δt_n}) G(x_{n+1}) G(x_n)^T` cross term. -/
@[nolint defsWithUnderscore]
noncomputable def paperExpandedMatrixC (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) •
    ((∑ n : Fin N, Matrix.vecMulVec (G (x n.succ)) (G (x n.succ))) +
      (∑ n : Fin N, (Real.exp (2 * lam.re * timeInterval t n) : ℂ) •
        Matrix.vecMulVec (G (x n.castSucc)) (G (x n.castSucc))) -
      (2 : ℂ) • ∑ n : Fin N,
        ((Complex.exp (lam * (timeInterval t n : ℂ))).re : ℂ) •
          Matrix.vecMulVec (G (x n.succ)) (G (x n.castSucc)))

/-- Definitional unfolding of `paperExpandedMatrixC`. -/
lemma paperExpandedMatrixC_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) :
    paperExpandedMatrixC G x t lam = ((1 / (N : ℝ) : ℝ) : ℂ) •
      ((∑ n : Fin N, Matrix.vecMulVec (G (x n.succ)) (G (x n.succ))) +
        (∑ n : Fin N, (Real.exp (2 * lam.re * timeInterval t n) : ℂ) •
          Matrix.vecMulVec (G (x n.castSucc)) (G (x n.castSucc))) -
        (2 : ℂ) • ∑ n : Fin N,
          ((Complex.exp (lam * (timeInterval t n : ℂ))).re : ℂ) •
            Matrix.vecMulVec (G (x n.succ)) (G (x n.castSucc))) := by
  rfl

/-- Entrywise evaluation of `paperExpandedMatrixC`. -/
lemma paperExpandedMatrixC_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) (i j : Fin M) :
    paperExpandedMatrixC G x t lam i j = ((1 / (N : ℝ) : ℝ) : ℂ) *
      ((∑ n : Fin N, G (x n.succ) i * G (x n.succ) j) +
        (∑ n : Fin N, (Real.exp (2 * lam.re * timeInterval t n) : ℂ) *
          (G (x n.castSucc) i * G (x n.castSucc) j)) -
        2 * ∑ n : Fin N,
          ((Complex.exp (lam * (timeInterval t n : ℂ))).re : ℂ) *
            (G (x n.succ) i * G (x n.castSucc) j)) := by
  simp [paperExpandedMatrixC_def, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- **Formalization Note 2 (`main.tex:289-294`, real-`G`, `M = 2, N = 1` counterexample)**:
even for real-valued `G` (`G(x₀) = ![1, 0]`, `G(x₁) = ![0, 1]`, `t = ![0, 1]`, `lam = 0`), the
literal expansion `paperExpandedMatrixC` is non-Hermitian (`![![1, 0], ![-2, 1]]`) whereas
`koopmanLossMatrix` is Hermitian (`![![1, -1], ![-1, 1]]`). -/
theorem koopmanLossMatrix_ne_paperExpandedMatrixC_real :
    let G : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℂ := fun p ↦ ![((1 - p 0 : ℝ) : ℂ), (p 0 : ℂ)]
    let t : Fin 2 → ℝ := ![0, 1]
    koopmanLossMatrix G complexSymmCounterexampleTraj t 0 = ![![1, -1], ![-1, 1]] ∧
      paperExpandedMatrixC G complexSymmCounterexampleTraj t 0 = ![![1, 0], ![-2, 1]] ∧
      ¬ (paperExpandedMatrixC G complexSymmCounterexampleTraj t 0).IsHermitian ∧
      koopmanLossMatrix G complexSymmCounterexampleTraj t 0 ≠
        paperExpandedMatrixC G complexSymmCounterexampleTraj t 0 := by
  dsimp only
  set G : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℂ := fun p ↦ ![((1 - p 0 : ℝ) : ℂ), (p 0 : ℂ)]
  set t : Fin 2 → ℝ := ![0, 1]
  have hC : koopmanLossMatrix G complexSymmCounterexampleTraj t 0 = ![![1, -1], ![-1, 1]] := by
    ext i j
    rw [koopmanLossMatrix_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;>
      simp [G, complexSymmCounterexampleTraj_def, dictResidual_apply, t]
  have hP : paperExpandedMatrixC G complexSymmCounterexampleTraj t 0 = ![![1, 0], ![-2, 1]] := by
    ext i j
    rw [paperExpandedMatrixC_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;>
      simp [G, complexSymmCounterexampleTraj_def, t]
  have hnonHerm : ¬ (paperExpandedMatrixC G complexSymmCounterexampleTraj t 0).IsHermitian := by
    intro hH
    have hent := hH.apply 0 1
    rw [hP] at hent
    norm_num at hent
  refine ⟨hC, hP, hnonHerm, ?_⟩
  intro hEq
  have hent := congrFun (congrFun hEq 0) 1
  rw [hC, hP] at hent
  norm_num at hent

/-- **Formalization Note 2 (`main.tex:289-294`, complex-`G`, `M = 1, N = 1` counterexample)**:
for complex `G` (`G(x₀) = ![1]`, `G(x₁) = ![i]`, `t = ![0, 1]`, `lam = 0`), the diagonal entry
of `koopmanLossMatrix` is `2`, whereas `paperExpandedMatrixC` gives `-2 i ≠ 2`. -/
theorem koopmanLossMatrix_ne_paperExpandedMatrixC_complex :
    let t : Fin 2 → ℝ := ![0, 1]
    koopmanLossMatrix complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 0 0 = 2 ∧
      paperExpandedMatrixC complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 0 0 =
        -2 * Complex.I ∧
      koopmanLossMatrix complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 ≠
        paperExpandedMatrixC complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 := by
  dsimp only
  set t : Fin 2 → ℝ := ![0, 1]
  have hG0 : complexSymmCounterexampleDict (complexSymmCounterexampleTraj 0) 0 = 1 := by
    simp [complexSymmCounterexampleDict_def, complexSymmCounterexampleTraj_def]
  have hG1 : complexSymmCounterexampleDict (complexSymmCounterexampleTraj 1) 0 = Complex.I := by
    simp [complexSymmCounterexampleDict_def, complexSymmCounterexampleTraj_def]
  have h0s : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
  have hC : koopmanLossMatrix complexSymmCounterexampleDict complexSymmCounterexampleTraj t 0 0 0 =
      2 := by
    rw [koopmanLossMatrix_apply, Fin.sum_univ_one]
    simp only [Nat.cast_one, one_div, inv_one, Complex.ofReal_one, one_mul, dictResidual_apply,
      Fin.castSucc_zero, h0s, hG0, hG1, zero_mul, Complex.exp_zero, star_sub,
      star_one, Complex.star_def, Complex.conj_I]
    linear_combination -Complex.I_sq
  have hP : paperExpandedMatrixC complexSymmCounterexampleDict complexSymmCounterexampleTraj
      t 0 0 0 = -2 * Complex.I := by
    rw [paperExpandedMatrixC_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Nat.cast_one, one_div, inv_one, Complex.ofReal_one, one_mul, Fin.castSucc_zero,
      h0s, hG0, hG1, zero_mul, Complex.exp_zero, Complex.zero_re, mul_zero,
      Real.exp_zero, Complex.one_re, mul_one]
    linear_combination Complex.I_sq
  refine ⟨hC, hP, ?_⟩
  intro hEq
  have hent := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hEq
  rw [hC, hP] at hent
  have him := congrArg Complex.im hent
  norm_num at him

/-! ### 3. Proposition 2: Periodicity and Aliasing Under Regular Sampling (Section IV) -/

/-- A timestamp sequence `t : Fin (N + 1) → ℝ` exhibits **regular sampling** with step `δ` if
`δ > 0` and `Δt_n = t_{n+1} - t_n = δ` for all `n ∈ {1, …, N}`
(Proposition 2, Section IV, line 263). -/
@[nolint defsWithUnderscore]
def IsRegularSampling (t : Fin (N + 1) → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ n : Fin N, timeInterval t n = δ

/-- Definitional unfolding of `IsRegularSampling`. -/
lemma isRegularSampling_def (t : Fin (N + 1) → ℝ) (δ : ℝ) :
    IsRegularSampling t δ = (0 < δ ∧ ∀ n : Fin N, timeInterval t n = δ) := by
  rfl

/-- Logical characterization of `IsRegularSampling`. -/
@[simp, grind =]
lemma isRegularSampling_iff {t : Fin (N + 1) → ℝ} {δ : ℝ} :
    IsRegularSampling t δ ↔ 0 < δ ∧ ∀ n : Fin N, timeInterval t n = δ := Iff.rfl

/-- Under `IsRegularSampling t δ`, the sampling interval `δ` is strictly positive. -/
theorem IsRegularSampling.pos {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) :
    0 < δ := ht.1

/-- Under `IsRegularSampling t δ`, the sampling interval `δ` is nonzero. -/
theorem IsRegularSampling.ne_zero {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) :
    δ ≠ 0 := ht.1.ne'

/-- Under `IsRegularSampling t δ`, every sample step `timeInterval t n` equals `δ`. -/
theorem IsRegularSampling.timeInterval_eq {t : Fin (N + 1) → ℝ} {δ : ℝ}
    (ht : IsRegularSampling t δ) (n : Fin N) : timeInterval t n = δ := ht.2 n

/-- Shifting the frequency `β` by `2π / δ` leaves `e^{(α + i β) δ}` invariant when `δ ≠ 0`. -/
theorem exp_complexEig_add_two_pi_div (α β : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    Complex.exp (complexEig α (β + 2 * Real.pi / δ) * (δ : ℂ)) =
      Complex.exp (complexEig α β * (δ : ℂ)) := by
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  have hsplit : complexEig α (β + 2 * Real.pi / δ) * (δ : ℂ) =
      complexEig α β * (δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
    simp only [complexEig_def, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    calc ((α : ℂ) + (β + 2 * ↑Real.pi / ↑δ) * Complex.I) * ↑δ
        = ((α : ℂ) + ↑β * Complex.I) * ↑δ + (2 * ↑Real.pi / ↑δ * ↑δ) * Complex.I := by ring
      _ = ((α : ℂ) + ↑β * Complex.I) * ↑δ + 2 * ↑Real.pi * Complex.I := by
          rw [div_mul_cancel₀ _ hδC]
  rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Under regular sampling with step `δ`, the dictionary residual vector `dictResidual` is
invariant under `β ↦ β + 2π / δ`. -/
theorem dictResidual_add_two_pi_div (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) (α β : ℝ) (n : Fin N) :
    dictResidual G x t (complexEig α (β + 2 * Real.pi / δ)) n =
      dictResidual G x t (complexEig α β) n := by
  simp only [dictResidual_def, ht.timeInterval_eq n, exp_complexEig_add_two_pi_div α β ht.ne_zero]

/-- Under regular sampling with step `δ`, the matrix `C(α, β)` is periodic in `β` with period
`2π / δ`: `C(α, β + 2π / δ) = C(α, β)`. -/
theorem matC_add_two_pi_div (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) (α β : ℝ) :
    matC G x t α (β + 2 * Real.pi / δ) = matC G x t α β := by
  simp only [matC_def, koopmanLossMatrix_def, dictResidual_add_two_pi_div G x ht α β]

/-- **Proposition 2** (Section IV, `main.tex:262-277`): under regular
sampling `Δt_n = δ > 0`, for every fixed `α` and `a`, the map `β ↦ L(α, β, a)` is periodic with
period `2π / δ`. -/
theorem paramLoss_periodic_beta (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) (α : ℝ) (a : Fin M → ℂ) :
    Function.Periodic (fun β ↦ paramLoss G x t α β a) (2 * Real.pi / δ) := by
  intro β; simp only [paramLoss_eq_quadForm, matC_add_two_pi_div G x ht α β]

/-- Pointwise form of Proposition 2:
`L(α, β + 2π / δ, a) = L(α, β, a)` for all `β ∈ ℝ`. -/
theorem paramLoss_add_two_pi_div (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) (α β : ℝ) (a : Fin M → ℂ) :
    paramLoss G x t α (β + 2 * Real.pi / δ) a = paramLoss G x t α β a :=
  paramLoss_periodic_beta G x ht α a β

/-- Integer-multiple periodicity of `paramLoss` under regular sampling (Section IV, line 335):
frequencies separated by integer multiples `k * (2π / δ)` have identical loss. -/
theorem paramLoss_add_int_mul_two_pi_div (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) (α β : ℝ) (a : Fin M → ℂ)
    (k : ℤ) : paramLoss G x t α (β + (k : ℝ) * (2 * Real.pi / δ)) a = paramLoss G x t α β a :=
  (paramLoss_periodic_beta G x ht α a).int_mul k β

/-- Under regular sampling `Δt_n = δ > 0`, the reduced smallest-eigenvalue objective
`β ↦ λ_M(α, β)` is periodic with period `2π / δ` (Section IV, lines 262–335; Section V.B,
line 476). -/
theorem lambdaM_periodic_beta [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) (α : ℝ) :
    Function.Periodic (fun β ↦ lambdaM G x t α β) (2 * Real.pi / δ) := by
  intro β
  apply le_antisymm
  · calc lambdaM G x t α (β + 2 * Real.pi / δ)
        ≤ paramLoss G x t α (β + 2 * Real.pi / δ) (uM G x t α β) :=
          lambdaM_le_paramLoss_of_unit G x t α (β + 2 * Real.pi / δ)
            (star_dotProduct_uM G x t α β)
      _ = paramLoss G x t α β (uM G x t α β) :=
          paramLoss_add_two_pi_div G x ht α β (uM G x t α β)
      _ = lambdaM G x t α β := paramLoss_uM G x t α β
  · calc lambdaM G x t α β
        ≤ paramLoss G x t α β (uM G x t α (β + 2 * Real.pi / δ)) :=
          lambdaM_le_paramLoss_of_unit G x t α β (star_dotProduct_uM G x t α (β + 2 * Real.pi / δ))
      _ = paramLoss G x t α (β + 2 * Real.pi / δ) (uM G x t α (β + 2 * Real.pi / δ)) :=
          (paramLoss_add_two_pi_div G x ht α β _).symm
      _ = lambdaM G x t α (β + 2 * Real.pi / δ) :=
          paramLoss_uM G x t α (β + 2 * Real.pi / δ)

/-- Pointwise `2π / δ`-periodicity of `λ_M(α, β)` under regular sampling. -/
theorem lambdaM_add_two_pi_div [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ) (α β : ℝ) :
    lambdaM G x t α (β + 2 * Real.pi / δ) = lambdaM G x t α β :=
  lambdaM_periodic_beta G x ht α β

/-- Integer-multiple periodicity of `λ_M(α, β)` under regular sampling:
`λ_M(α, β + k * (2π / δ)) = λ_M(α, β)` for every `k ∈ ℤ`. -/
theorem lambdaM_add_int_mul_two_pi_div [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) {t : Fin (N + 1) → ℝ} {δ : ℝ} (ht : IsRegularSampling t δ)
    (α β : ℝ) (k : ℤ) :
    lambdaM G x t α (β + (k : ℝ) * (2 * Real.pi / δ)) = lambdaM G x t α β :=
  (lambdaM_periodic_beta G x ht α).int_mul k β

/-- **Nyquist–Shannon frequency-band identifiability** (Section IV, line 335): when the sampling
rate satisfies `2π / δ > 2 β_M`, no two distinct frequencies `β₁, β₂ ∈ [-β_M, β_M]` can differ by
a nonzero integer multiple of the aliasing period `2π / δ`. -/
theorem eq_of_mem_frequencyBand_of_aliased {δ βM β₁ β₂ : ℝ} {k : ℤ}
    (h_nyquist : 2 * βM < 2 * Real.pi / δ)
    (hβ₁ : β₁ ∈ Set.Icc (-βM) βM) (hβ₂ : β₂ ∈ Set.Icc (-βM) βM)
    (h_alias : β₂ = β₁ + (k : ℝ) * (2 * Real.pi / δ)) :
    k = 0 ∧ β₁ = β₂ := by
  rcases hβ₁ with ⟨hβ₁_lo, hβ₁_hi⟩; rcases hβ₂ with ⟨hβ₂_lo, hβ₂_hi⟩
  have hP_pos : 0 < 2 * Real.pi / δ := by linarith
  have hk_zero : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      have hmul : (k : ℝ) * (2 * Real.pi / δ) ≤ -(2 * Real.pi / δ) := by nlinarith
      linarith
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hk_pos : 1 ≤ k)
      have hmul : 2 * Real.pi / δ ≤ (k : ℝ) * (2 * Real.pi / δ) := by nlinarith
      linarith
  refine ⟨hk_zero, ?_⟩; subst hk_zero; linarith

/-- **Nyquist–Shannon in-band aliasing** (Section IV, line 335): conversely, when regular sampling
violates the strict Nyquist condition (`2π / δ ≤ 2 β_M`), there exist distinct aliased frequencies
`β₁ ≠ β₂` inside `[-β_M, β_M]` separated by `2π / δ` that are indistinguishable to both
`paramLoss` and `lambdaM`. -/
theorem exists_aliased_frequencies_in_band [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) {t : Fin (N + 1) → ℝ} {δ βM : ℝ}
    (ht : IsRegularSampling t δ) (h_alias_band : 2 * Real.pi / δ ≤ 2 * βM) (α : ℝ) :
    ∃ β₁ ∈ Set.Icc (-βM) βM, ∃ β₂ ∈ Set.Icc (-βM) βM,
      β₁ ≠ β₂ ∧ β₂ = β₁ + 2 * Real.pi / δ ∧
      (∀ a : Fin M → ℂ, paramLoss G x t α β₂ a = paramLoss G x t α β₁ a) ∧
      lambdaM G x t α β₂ = lambdaM G x t α β₁ := by
  have hP_pos : 0 < 2 * Real.pi / δ := div_pos (by positivity) ht.pos
  refine ⟨-βM, ⟨le_rfl, by linarith⟩, -βM + 2 * Real.pi / δ, ⟨by linarith, by linarith⟩,
    by linarith, rfl, fun a ↦ paramLoss_add_two_pi_div G x ht α (-βM) a,
    lambdaM_add_two_pi_div G x ht α (-βM)⟩

/-! ### 4. Partial Derivative Formulas and Phase Alignment (Section IV) -/

/-- Closed-form partial derivative of `L(α, β, a)` with respect to `α` (Eq. (8),
`main.tex:401-404`):
`(2 / N) ∑_{n=1}^N Δt_n e^{α Δt_n} (e^{α Δt_n} ‖φ_n‖^2 - Re(e^{i β Δt_n} φ_n conj(φ_{n+1})))`. -/
@[nolint defsWithUnderscore]
noncomputable def gradAlphaFormula (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α β : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ∑ n : Fin N,
    timeInterval t n * Real.exp (α * timeInterval t n) *
      (Real.exp (α * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
        (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
          samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)).re)

/-- Definitional unfolding of `gradAlphaFormula`. -/
lemma gradAlphaFormula_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α β : ℝ) :
    gradAlphaFormula G x t a α β = (2 / (N : ℝ)) * ∑ n : Fin N,
      timeInterval t n * Real.exp (α * timeInterval t n) *
        (Real.exp (α * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
          (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
            samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)).re) := by
  rfl

/-- Closed-form partial derivative of `L(α, β, a)` with respect to `β` (Eq. (8),
`main.tex:405`):
`(2 / N) ∑_{n=1}^N Im(Δt_n ψ_n(Δt_n) e^{i β Δt_n})`. -/
@[nolint defsWithUnderscore]
noncomputable def gradBetaFormula (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α β : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ∑ n : Fin N,
    ((timeInterval t n : ℂ) * samplePsiInterval G x t a α n *
      Complex.exp (Complex.I * (β * timeInterval t n : ℂ))).im

/-- Definitional unfolding of `gradBetaFormula`. -/
lemma gradBetaFormula_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α β : ℝ) :
    gradBetaFormula G x t a α β = (2 / (N : ℝ)) * ∑ n : Fin N,
      ((timeInterval t n : ℂ) * samplePsiInterval G x t a α n *
        Complex.exp (Complex.I * (β * timeInterval t n : ℂ))).im := by
  rfl

private lemma exp_I_mul_ofReal_re_im (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ ∧
      (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  have h : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma re_exp_I_mul_ofReal_mul (β Δt : ℝ) (z : ℂ) :
    (Complex.exp (Complex.I * ((β : ℂ) * (Δt : ℂ))) * z).re =
      Real.cos (β * Δt) * z.re - Real.sin (β * Δt) * z.im := by
  rw [← Complex.ofReal_mul]
  rcases exp_I_mul_ofReal_re_im (β * Δt) with ⟨hre, him⟩
  rw [Complex.mul_re, hre, him]

private lemma im_ofReal_mul_mul_exp_I (Δt β : ℝ) (z : ℂ) :
    ((Δt : ℂ) * z * Complex.exp (Complex.I * ((β : ℂ) * (Δt : ℂ)))).im =
      Δt * (Real.sin (β * Δt) * z.re + Real.cos (β * Δt) * z.im) := by
  rw [← Complex.ofReal_mul]
  rcases exp_I_mul_ofReal_re_im (β * Δt) with ⟨hre, him⟩
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    hre, him, zero_mul, add_zero, sub_zero]; ring

/-- Partial derivative of `paramLoss` with respect to `α` (Eq. (8) (`main.tex:401-406`), Section IV,
lines 403–404). -/
theorem hasDerivAt_paramLoss_alpha (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α β : ℝ) :
    HasDerivAt (fun α' ↦ paramLoss G x t α' β a) (gradAlphaFormula G x t a α β) α := by
  have hfun : (fun α' ↦ paramLoss G x t α' β a) =
      fun α' ↦ (1 / (N : ℝ)) * ∑ n : Fin N,
        (‖samplePhi G x a n.succ‖ ^ 2 +
          Real.exp (2 * α' * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
          2 * Real.exp (α' * timeInterval t n) *
            (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
              samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)).re) := by
    ext α'; rw [paramLoss_eq_sum_samplePhi_samplePsiInterval]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hre : (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
        samplePsiInterval G x t a α' n).re =
        Real.exp (α' * timeInterval t n) *
          (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
            samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)).re := by
      rw [samplePsiInterval_def]
      have hcomm : Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
          ((Real.exp (α' * timeInterval t n) : ℂ) *
            samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)) =
          (Real.exp (α' * timeInterval t n) : ℂ) *
            (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
              samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)) := by ring
      rw [hcomm, Complex.re_ofReal_mul]
    rw [hre]; ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun α' ↦ ∑ n : Fin N, (‖samplePhi G x a n.succ‖ ^ 2 +
        Real.exp (2 * α' * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
        2 * Real.exp (α' * timeInterval t n) *
          (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
            samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)).re))
      (∑ n : Fin N, 2 * (timeInterval t n * Real.exp (α * timeInterval t n) *
        (Real.exp (α * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
          (Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) *
            samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)).re))) α := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    set Δt := timeInterval t n
    set c := (Complex.exp (Complex.I * (β * Δt : ℂ)) *
      samplePhi G x a n.castSucc * star (samplePhi G x a n.succ)).re
    have hid : HasDerivAt (fun α' : ℝ ↦ α') 1 α := hasDerivAt_id' α
    have hlin2 : HasDerivAt (fun α' : ℝ ↦ 2 * α' * Δt) (2 * Δt) α := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hid.const_mul (2 : ℝ)).mul_const Δt
    have hlin1 : HasDerivAt (fun α' : ℝ ↦ α' * Δt) Δt α := by simpa using hid.mul_const Δt
    have hterm1 : HasDerivAt
        (fun α' : ℝ ↦ ‖samplePhi G x a n.succ‖ ^ 2 +
          Real.exp (2 * α' * Δt) * ‖samplePhi G x a n.castSucc‖ ^ 2)
        (0 + Real.exp (2 * α * Δt) * (2 * Δt) * ‖samplePhi G x a n.castSucc‖ ^ 2) α :=
      (hasDerivAt_const α (‖samplePhi G x a n.succ‖ ^ 2)).add
        (hlin2.exp.mul_const (‖samplePhi G x a n.castSucc‖ ^ 2))
    have hterm2 : HasDerivAt (fun α' : ℝ ↦ 2 * Real.exp (α' * Δt) * c)
        (2 * (Real.exp (α * Δt) * Δt) * c) α := (hlin1.exp.const_mul 2).mul_const c
    convert hterm1.sub hterm2 using 1
    have h2 : 2 * α * Δt = α * Δt + α * Δt := by ring
    rw [h2, Real.exp_add]; ring
  convert hsum.const_mul (1 / (N : ℝ)) using 1
  rw [gradAlphaFormula_def, ← Finset.mul_sum]; ring

/-- Partial derivative of `paramLoss` with respect to `β` (Eq. (8) (`main.tex:401-406`), Section IV,
line 405). -/
theorem hasDerivAt_paramLoss_beta (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α β : ℝ) :
    HasDerivAt (fun β' ↦ paramLoss G x t α β' a) (gradBetaFormula G x t a α β) β := by
  have hfun : (fun β' ↦ paramLoss G x t α β' a) =
      fun β' ↦ (1 / (N : ℝ)) * ∑ n : Fin N,
        (‖samplePhi G x a n.succ‖ ^ 2 +
          Real.exp (2 * α * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
          2 * (Real.cos (β' * timeInterval t n) * (samplePsiInterval G x t a α n).re -
            Real.sin (β' * timeInterval t n) * (samplePsiInterval G x t a α n).im)) := by
    ext β'; rw [paramLoss_eq_sum_samplePhi_samplePsiInterval]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [re_exp_I_mul_ofReal_mul β' (timeInterval t n) (samplePsiInterval G x t a α n)]
  rw [hfun]
  have hsum : HasDerivAt
      (fun β' ↦ ∑ n : Fin N, (‖samplePhi G x a n.succ‖ ^ 2 +
        Real.exp (2 * α * timeInterval t n) * ‖samplePhi G x a n.castSucc‖ ^ 2 -
        2 * (Real.cos (β' * timeInterval t n) * (samplePsiInterval G x t a α n).re -
          Real.sin (β' * timeInterval t n) * (samplePsiInterval G x t a α n).im)))
      (∑ n : Fin N, 2 * ((timeInterval t n : ℂ) * samplePsiInterval G x t a α n *
        Complex.exp (Complex.I * (β * timeInterval t n : ℂ))).im) β := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    set Δt := timeInterval t n
    set ψ := samplePsiInterval G x t a α n
    have hlin : HasDerivAt (fun β' : ℝ ↦ β' * Δt) Δt β := by
      simpa using (hasDerivAt_id' β).mul_const Δt
    have hcos : HasDerivAt (fun β' : ℝ ↦ Real.cos (β' * Δt) * ψ.re)
        ((-Real.sin (β * Δt) * Δt) * ψ.re) β := hlin.cos.mul_const ψ.re
    have hsin : HasDerivAt (fun β' : ℝ ↦ Real.sin (β' * Δt) * ψ.im)
        ((Real.cos (β * Δt) * Δt) * ψ.im) β := hlin.sin.mul_const ψ.im
    have hconst := hasDerivAt_const β
      (‖samplePhi G x a n.succ‖ ^ 2 + Real.exp (2 * α * Δt) * ‖samplePhi G x a n.castSucc‖ ^ 2)
    convert hconst.sub ((hcos.sub hsin).const_mul 2) using 1
    rw [im_ofReal_mul_mul_exp_I Δt β ψ]; ring
  convert hsum.const_mul (1 / (N : ℝ)) using 1
  rw [gradBetaFormula_def, ← Finset.mul_sum]; ring

/-- Polar decomposition of `samplePsiInterval`:
`ψ_n(Δt_n) = ‖ψ_n(Δt_n)‖ e^{i (arg φ_n - arg φ_{n+1})}` (Section IV, lines 408–416). -/
lemma samplePsiInterval_eq_norm_mul_exp_arg (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α : ℝ) (n : Fin N) :
    samplePsiInterval G x t a α n =
      (‖samplePsiInterval G x t a α n‖ : ℂ) *
        Complex.exp (Complex.I *
          ((Complex.arg (samplePhi G x a n.castSucc) -
            Complex.arg (samplePhi G x a n.succ) : ℝ) : ℂ)) := by
  set φ₀ := samplePhi G x a n.castSucc
  set φ₁ := samplePhi G x a n.succ
  set eα : ℝ := Real.exp (α * timeInterval t n)
  have hnorm : ‖samplePsiInterval G x t a α n‖ = eα * ‖φ₀‖ * ‖φ₁‖ := by
    rw [samplePsiInterval_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le, norm_star]
  have hφ₀ := (Complex.norm_mul_exp_arg_mul_I φ₀).symm
  have hφ₁_star : star φ₁ =
      (‖φ₁‖ : ℂ) * Complex.exp (-(Complex.arg φ₁ : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I φ₁]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hnorm]
  conv_lhs =>
    rw [samplePsiInterval_def]
    change (eα : ℂ) * φ₀ * star φ₁
    rw [hφ₀, hφ₁_star]
  have hexp :
      Complex.exp ((Complex.arg φ₀ : ℂ) * Complex.I) *
          Complex.exp (-(Complex.arg φ₁ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((Complex.arg φ₀ - Complex.arg φ₁ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc (eα : ℂ) * ((‖φ₀‖ : ℂ) * Complex.exp ((Complex.arg φ₀ : ℂ) * Complex.I)) *
        ((‖φ₁‖ : ℂ) * Complex.exp (-(Complex.arg φ₁ : ℂ) * Complex.I))
      = ((eα * ‖φ₀‖ * ‖φ₁‖ : ℝ) : ℂ) *
          (Complex.exp ((Complex.arg φ₀ : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg φ₁ : ℂ) * Complex.I)) := by push_cast; ring
    _ = ((eα * ‖φ₀‖ * ‖φ₁‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Complex.arg φ₀ - Complex.arg φ₁ : ℝ) : ℂ)) := by
        rw [hexp]

/-- Polar-form representation of `gradBetaFormula` (Section IV, lines 408–416):
`gradBetaFormula = (2 / N) ∑_n Im(Δt_n ‖ψ_n‖ e^{i (β Δt_n + arg φ_n - arg φ_{n+1})})`. -/
theorem gradBetaFormula_eq_polar_sum (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α β : ℝ) :
    gradBetaFormula G x t a α β = (2 / (N : ℝ)) * ∑ n : Fin N,
      ((timeInterval t n : ℂ) * (‖samplePsiInterval G x t a α n‖ : ℂ) *
        Complex.exp (Complex.I *
          ((β * timeInterval t n + Complex.arg (samplePhi G x a n.castSucc) -
            Complex.arg (samplePhi G x a n.succ) : ℝ) : ℂ))).im := by
  rw [gradBetaFormula_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  conv_lhs => rw [samplePsiInterval_eq_norm_mul_exp_arg]
  have hexp :
      Complex.exp (Complex.I *
          ((Complex.arg (samplePhi G x a n.castSucc) -
            Complex.arg (samplePhi G x a n.succ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (β * timeInterval t n : ℂ)) =
        Complex.exp (Complex.I *
          ((β * timeInterval t n + Complex.arg (samplePhi G x a n.castSucc) -
            Complex.arg (samplePhi G x a n.succ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc ((timeInterval t n : ℂ) *
          ((‖samplePsiInterval G x t a α n‖ : ℂ) *
            Complex.exp (Complex.I *
              ((Complex.arg (samplePhi G x a n.castSucc) -
                Complex.arg (samplePhi G x a n.succ) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (β * timeInterval t n : ℂ))).im
      = ((timeInterval t n : ℂ) * (‖samplePsiInterval G x t a α n‖ : ℂ) *
          (Complex.exp (Complex.I *
              ((Complex.arg (samplePhi G x a n.castSucc) -
                Complex.arg (samplePhi G x a n.succ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (β * timeInterval t n : ℂ)))).im := by
        ring_nf
    _ = _ := by rw [hexp]

/-- **Polar-branch integer `k_n` under Koopman invariance** (Section IV, line 426):
when `φ_n ≠ 0` and `φ_{n+1} = e^{(α^* + i β^*) Δt_n} φ_n`, there exists a unique integer `k_n`
such that `arg φ_n + β^* Δt_n + 2π k_n ∈ (-π, π]`, and `arg φ_{n+1}` equals this value. -/
theorem existsUnique_int_arg_succ_of_koopman_invariance (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ)
    (α_star β_star : ℝ) (n : Fin N) (hφ₀ : samplePhi G x a n.castSucc ≠ 0)
    (h_inv : samplePhi G x a n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x a n.castSucc) :
    ∃! k : ℤ,
      Complex.arg (samplePhi G x a n.succ) =
        Complex.arg (samplePhi G x a n.castSucc) + β_star * timeInterval t n +
          2 * Real.pi * (k : ℝ) ∧
      Complex.arg (samplePhi G x a n.castSucc) + β_star * timeInterval t n +
          2 * Real.pi * (k : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := by
  set φ₀ := samplePhi G x a n.castSucc
  set φ₁ := samplePhi G x a n.succ
  set Δt := timeInterval t n
  set θ : ℝ := Complex.arg φ₀ + β_star * Δt
  have hr : 0 < Real.exp (α_star * Δt) * ‖φ₀‖ :=
    mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hφ₀)
  have hφ₁ : φ₁ = ((Real.exp (α_star * Δt) * ‖φ₀‖ : ℝ) : ℂ) *
      (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [h_inv, exp_complexEig_mul_ofReal]
    conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I φ₀]
    have hθ_exp :
        Complex.exp (Complex.I * (β_star * Δt : ℂ)) *
            Complex.exp ((Complex.arg φ₀ : ℂ) * Complex.I) =
          (Complex.cos θ + Complex.sin θ * Complex.I : ℂ) := by
      rw [← Complex.exp_add]
      have harg : Complex.I * (β_star * Δt : ℂ) + (Complex.arg φ₀ : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I := by
        simp only [θ]; push_cast; ring
      rw [harg, Complex.exp_mul_I]
    calc (Real.exp (α_star * Δt) : ℂ) * Complex.exp (Complex.I * (β_star * Δt : ℂ)) *
          ((‖φ₀‖ : ℂ) * Complex.exp ((Complex.arg φ₀ : ℂ) * Complex.I))
        = ((Real.exp (α_star * Δt) * ‖φ₀‖ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (β_star * Δt : ℂ)) *
              Complex.exp ((Complex.arg φ₀ : ℂ) * Complex.I)) := by push_cast; ring
      _ = ((Real.exp (α_star * Δt) * ‖φ₀‖ : ℝ) : ℂ) *
            (Complex.cos θ + Complex.sin θ * Complex.I) := by rw [hθ_exp]
  have hsub := Complex.arg_mul_cos_add_sin_mul_I_sub hr θ
  rw [← hφ₁] at hsub
  set k₀ : ℤ := ⌊(Real.pi - θ) / (2 * Real.pi)⌋
  have hk₀_eq : Complex.arg φ₁ = θ + 2 * Real.pi * (k₀ : ℝ) := by linarith
  have hk₀_mem : θ + 2 * Real.pi * (k₀ : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [← hk₀_eq]; exact Complex.arg_mem_Ioc φ₁
  refine ⟨k₀, ⟨hk₀_eq, hk₀_mem⟩, fun k ⟨hk_eq, _⟩ ↦ ?_⟩
  have hzero : 2 * Real.pi * ((k : ℝ) - (k₀ : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hpi | hkdiff
  · exact absurd hpi (by positivity)
  · exact sub_eq_zero.mp (by exact_mod_cast hkdiff)

/-- Existence form of `arg φ_{n+1} = arg φ_n + β^* Δt_n + 2π k_n` (`arg φ_{n+1} ∈ (-π, π]`)
under Koopman invariance when `φ_n ≠ 0` (Section IV, line 426). -/
theorem arg_succ_eq_add_two_pi_int_of_koopman_invariance (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ)
    (α_star β_star : ℝ) (n : Fin N) (hφ₀ : samplePhi G x a n.castSucc ≠ 0)
    (h_inv : samplePhi G x a n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x a n.castSucc) :
    ∃ k : ℤ,
      Complex.arg (samplePhi G x a n.succ) =
        Complex.arg (samplePhi G x a n.castSucc) + β_star * timeInterval t n +
          2 * Real.pi * (k : ℝ) ∧
      Complex.arg (samplePhi G x a n.succ) ∈ Set.Ioc (-Real.pi) Real.pi := by
  obtain ⟨k, ⟨hk_eq, _⟩, _⟩ :=
    existsUnique_int_arg_succ_of_koopman_invariance G x t a α_star β_star n hφ₀ h_inv
  exact ⟨k, hk_eq, Complex.arg_mem_Ioc _⟩

/-- Under Koopman invariance `φ_{n+1} = e^{(α^* + i β^*) Δt_n} φ_n` with true eigenvalue
`α^* + i β^*`, the cross-term `ψ_n(Δt_n)` simplifies to
`e^{(α + α^*) Δt_n} ‖φ_n‖^2 e^{-i β^* Δt_n}` (Section IV, lines 417–426). -/
theorem samplePsiInterval_of_koopman_invariance (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ)
    (α α_star β_star : ℝ) (n : Fin N)
    (h_inv : samplePhi G x a n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x a n.castSucc) :
    samplePsiInterval G x t a α n =
      ((Real.exp ((α + α_star) * timeInterval t n) *
        ‖samplePhi G x a n.castSucc‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (β_star * timeInterval t n : ℂ)) := by
  set Δt := timeInterval t n
  set φn := samplePhi G x a n.castSucc
  rw [samplePsiInterval_def, h_inv, star_mul', star_exp_complexEig_mul_ofReal,
    exp_complexEig_mul_ofReal α_star (-β_star) Δt]
  have hmul_conj : φn * star φn = ((‖φn‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexp_add : (Real.exp (α * Δt) : ℂ) * (Real.exp (α_star * Δt) : ℂ) =
      (Real.exp ((α + α_star) * Δt) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← add_mul]
  have hnegI :
      Complex.I * (((-β_star : ℝ) : ℂ) * (Δt : ℂ)) = -Complex.I * ((β_star : ℂ) * (Δt : ℂ)) := by
    push_cast; ring
  rw [hnegI, Complex.ofReal_mul]
  calc (Real.exp (α * Δt) : ℂ) * φn *
        ((Real.exp (α_star * Δt) : ℂ) * Complex.exp (-Complex.I * (↑β_star * ↑Δt)) * star φn)
      = ((Real.exp (α * Δt) : ℂ) * (Real.exp (α_star * Δt) : ℂ)) *
          (φn * star φn) * Complex.exp (-Complex.I * (↑β_star * ↑Δt)) := by ring
    _ = ((Real.exp ((α + α_star) * Δt) : ℂ) * ((‖φn‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (↑β_star * ↑Δt)) := by rw [hexp_add, hmul_conj]

/-- Adding an arbitrary integer multiple `2π k_n` to the phase `(β - β^*) Δt_n` leaves
`e^{i ((β - β^*) Δt_n + 2π k_n)}` invariant (Section IV, lines 420–426). -/
lemma exp_I_phase_add_two_pi_int (β β_star Δt : ℝ) (k : ℤ) :
    Complex.exp (Complex.I * (((β - β_star) * Δt + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((β - β_star) * Δt : ℝ) : ℂ)) := by
  have hsplit : Complex.I * (((β - β_star) * Δt + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
      Complex.I * (((β - β_star) * Δt : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Phase alignment identity under Koopman invariance** (Section IV, lines 412–425): when
`φ_{n+1} = e^{(α^* + i β^*) Δt_n} φ_n`, `gradBetaFormula` equals
`(2 / N) ∑_{n=1}^N Δt_n e^{(α + α^*) Δt_n} ‖φ_n‖^2 sin((β - β^*) Δt_n)`. -/
theorem gradBetaFormula_eq_sin_sum_of_koopman_invariance (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α β α_star β_star : ℝ)
    (h_inv : ∀ n : Fin N, samplePhi G x a n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x a n.castSucc) :
    gradBetaFormula G x t a α β = (2 / (N : ℝ)) * ∑ n : Fin N,
      timeInterval t n * Real.exp ((α + α_star) * timeInterval t n) *
        ‖samplePhi G x a n.castSucc‖ ^ 2 * Real.sin ((β - β_star) * timeInterval t n) := by
  rw [gradBetaFormula_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set Δt := timeInterval t n
  set φn := samplePhi G x a n.castSucc
  rw [samplePsiInterval_of_koopman_invariance G x t a α α_star β_star n (h_inv n)]
  have hexp : Complex.exp (-Complex.I * (β_star * Δt : ℂ)) *
      Complex.exp (Complex.I * (β * Δt : ℂ)) =
      Complex.exp (Complex.I * (((β - β_star) * Δt : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul : (Δt : ℂ) * (((Real.exp ((α + α_star) * Δt) * ‖φn‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (β_star * Δt : ℂ))) *
      Complex.exp (Complex.I * (β * Δt : ℂ)) =
      ((Δt * Real.exp ((α + α_star) * Δt) * ‖φn‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (β_star * Δt : ℂ)) *
          Complex.exp (Complex.I * (β * Δt : ℂ))) := by push_cast; ring
  rw [hmul, hexp, Complex.im_ofReal_mul, (exp_I_mul_ofReal_re_im ((β - β_star) * Δt)).2]

/-- Phase-branch formulation of `gradBetaFormula` (Section IV, lines 417–424): for any integer
branch sequence `k : Fin N → ℤ` (in particular, the unique `Complex.arg` wrap integers from
`arg_succ_eq_add_two_pi_int_of_koopman_invariance`), the branch-shifted imaginary-part sum equals
`gradBetaFormula`. -/
theorem gradBetaFormula_eq_phase_branch_sum_of_koopman_invariance (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ)
    (α β α_star β_star : ℝ) (k : Fin N → ℤ)
    (h_inv : ∀ n : Fin N, samplePhi G x a n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x a n.castSucc) :
    gradBetaFormula G x t a α β = (2 / (N : ℝ)) * ∑ n : Fin N,
      (((timeInterval t n * Real.exp ((α + α_star) * timeInterval t n) *
        ‖samplePhi G x a n.castSucc‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          (((β - β_star) * timeInterval t n + 2 * Real.pi * (k n : ℝ) : ℝ) : ℂ))).im := by
  rw [gradBetaFormula_eq_sin_sum_of_koopman_invariance G x t a α β α_star β_star h_inv]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [exp_I_phase_add_two_pi_int, Complex.im_ofReal_mul,
    (exp_I_mul_ofReal_re_im ((β - β_star) * timeInterval t n)).2]

/-- At the true Koopman frequency `β = β^*` (`Δβ = 0`), the `β`-gradient vanishes
(Section IV, lines 421–431). -/
theorem gradBetaFormula_eq_zero_at_true_freq (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α α_star β_star : ℝ)
    (h_inv : ∀ n : Fin N, samplePhi G x a n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x a n.castSucc) :
    gradBetaFormula G x t a α β_star = 0 := by
  rw [gradBetaFormula_eq_sin_sum_of_koopman_invariance G x t a α β_star α_star β_star h_inv]; simp

/-- **Local phase-alignment slope at `β = β^*`** (Section IV, lines 428–432): under Koopman
invariance, the derivative of `β ↦ gradBetaFormula G x t a α β` at `β = β^*` is
`(2 / N) ∑_{n=1}^N (Δt_n)^2 e^{(α + α^*) Δt_n} ‖φ_n‖^2`. -/
theorem hasDerivAt_gradBetaFormula_at_true_freq (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α α_star β_star : ℝ)
    (h_inv : ∀ n : Fin N, samplePhi G x a n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x a n.castSucc) :
    HasDerivAt (fun β ↦ gradBetaFormula G x t a α β)
      ((2 / (N : ℝ)) * ∑ n : Fin N,
        timeInterval t n ^ 2 * Real.exp ((α + α_star) * timeInterval t n) *
          ‖samplePhi G x a n.castSucc‖ ^ 2) β_star := by
  have hfun : (fun β ↦ gradBetaFormula G x t a α β) =
      fun β ↦ (2 / (N : ℝ)) * ∑ n : Fin N,
        timeInterval t n * Real.exp ((α + α_star) * timeInterval t n) *
          ‖samplePhi G x a n.castSucc‖ ^ 2 * Real.sin ((β - β_star) * timeInterval t n) := by
    ext β; exact gradBetaFormula_eq_sin_sum_of_koopman_invariance G x t a α β α_star β_star h_inv
  rw [hfun]
  have hsum : HasDerivAt
      (fun β ↦ ∑ n : Fin N, timeInterval t n * Real.exp ((α + α_star) * timeInterval t n) *
        ‖samplePhi G x a n.castSucc‖ ^ 2 * Real.sin ((β - β_star) * timeInterval t n))
      (∑ n : Fin N, timeInterval t n ^ 2 * Real.exp ((α + α_star) * timeInterval t n) *
        ‖samplePhi G x a n.castSucc‖ ^ 2) β_star := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    set Δt := timeInterval t n
    set w := Δt * Real.exp ((α + α_star) * Δt) * ‖samplePhi G x a n.castSucc‖ ^ 2
    have hlin : HasDerivAt (fun β : ℝ ↦ (β - β_star) * Δt) Δt β_star := by
      simpa using ((hasDerivAt_id' β_star).sub_const β_star).mul_const Δt
    convert hlin.sin.const_mul w using 1
    simp [w]; ring
  exact hsum.const_mul (2 / (N : ℝ))

/-- **Second derivative of `paramLoss` in `β` at `β = β^*`** (Section IV, lines 428–432):
`∂²L/∂β² (α, β^*, a) = (2 / N) ∑_{n=1}^N (Δt_n)^2 e^{(α + α^*) Δt_n} ‖φ_n‖^2`. -/
theorem hasDerivAt_deriv_paramLoss_beta_at_true_freq (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α α_star β_star : ℝ)
    (h_inv : ∀ n : Fin N, samplePhi G x a n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x a n.castSucc) :
    HasDerivAt (fun β ↦ deriv (fun β' ↦ paramLoss G x t α β' a) β)
      ((2 / (N : ℝ)) * ∑ n : Fin N,
        timeInterval t n ^ 2 * Real.exp ((α + α_star) * timeInterval t n) *
          ‖samplePhi G x a n.castSucc‖ ^ 2) β_star := by
  have hfun : (fun β ↦ deriv (fun β' ↦ paramLoss G x t α β' a) β) =
      fun β ↦ gradBetaFormula G x t a α β :=
    funext fun β ↦ (hasDerivAt_paramLoss_beta G x t a α β).deriv
  rw [hfun]
  exact hasDerivAt_gradBetaFormula_at_true_freq G x t a α α_star β_star h_inv

/-- The local phase-alignment slope `(2 / N) ∑_{n=1}^N (Δt_n)^2 e^{(α + α^*) Δt_n} ‖φ_n‖^2` at
`β = β^*` is always nonnegative. -/
theorem phase_alignment_slope_nonneg (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (α α_star : ℝ) :
    0 ≤ (2 / (N : ℝ)) * ∑ n : Fin N,
      timeInterval t n ^ 2 * Real.exp ((α + α_star) * timeInterval t n) *
        ‖samplePhi G x a n.castSucc‖ ^ 2 :=
  mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- **Eq. (8) (`main.tex:401-406`) for `∂λ_M/∂α` via Proposition 1** (Section IV, lines 399–404):
when `λ_M(α₀, β₀)` is simple and `u₀` is an associated unit eigenvector of `C(α₀, β₀)` (for example
`u₀ = uM G x t α₀ β₀`), `α ↦ λ_M(α, β₀)` has derivative `gradAlphaFormula G x t u₀ α₀ β₀` at
`α₀`. -/
theorem hasDerivAt_lambdaM_eq_gradAlphaFormula [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) {α₀ β₀ : ℝ}
    (hsimple : HasSimpleSmallestEigenvalue (isHermitian_matC G x t α₀ β₀))
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector (isHermitian_matC G x t α₀ β₀) u₀) :
    HasDerivAt (fun α ↦ lambdaM G x t α β₀) (gradAlphaFormula G x t u₀ α₀ β₀) α₀ := by
  have hC_alpha : ∀ i j : Fin M,
      HasDerivAt (fun α ↦ matC G x t α β₀ i j)
        (partialAlpha (fun p ↦ matC G x t p.1 p.2) α₀ β₀ i j) α₀ := fun i j ↦ by
    rw [partialAlpha_def]
    exact ((differentiable_matC_apply G x t i j (α₀, β₀)).comp α₀ (f := fun α ↦ (α, β₀))
      (differentiableAt_id.prodMk (differentiableAt_const β₀))).hasDerivAt
  have hquad_deriv :
      HasDerivAt (fun α ↦ (star u₀ ⬝ᵥ (matC G x t α β₀ *ᵥ u₀)).re)
        (star u₀ ⬝ᵥ (partialAlpha (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ u₀)).re α₀ := by
    simpa [minEigenvalueFDeriv_apply] using
      (hasFDerivAt_re_quadForm (fun i j ↦ (hC_alpha i j).hasFDerivAt) u₀).hasDerivAt
  have hparam_deriv :
      HasDerivAt (fun α ↦ (star u₀ ⬝ᵥ (matC G x t α β₀ *ᵥ u₀)).re)
        (gradAlphaFormula G x t u₀ α₀ β₀) α₀ := by
    simpa only [← paramLoss_eq_quadForm] using hasDerivAt_paramLoss_alpha G x t u₀ α₀ β₀
  rw [← hquad_deriv.unique hparam_deriv]
  simpa only [lambdaM_def] using
    hasDerivAt_minEigenvalue_fst (C := fun p ↦ matC G x t p.1 p.2)
      (fun p ↦ isHermitian_matC G x t p.1 p.2) (fun i j ↦ differentiable_matC_apply G x t i j _)
      hsimple hu₀

/-- **Eq. (8) (`main.tex:401-406`) for `∂λ_M/∂β` via Proposition 1** (Section IV, lines 399–406):
when `λ_M(α₀, β₀)` is simple and `u₀` is an associated unit eigenvector of `C(α₀, β₀)` (for example
`u₀ = uM G x t α₀ β₀`), `β ↦ λ_M(α₀, β)` has derivative `gradBetaFormula G x t u₀ α₀ β₀` at
`β₀`. -/
theorem hasDerivAt_lambdaM_eq_gradBetaFormula [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) {α₀ β₀ : ℝ}
    (hsimple : HasSimpleSmallestEigenvalue (isHermitian_matC G x t α₀ β₀))
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector (isHermitian_matC G x t α₀ β₀) u₀) :
    HasDerivAt (fun β ↦ lambdaM G x t α₀ β) (gradBetaFormula G x t u₀ α₀ β₀) β₀ := by
  have hC_beta : ∀ i j : Fin M,
      HasDerivAt (fun β ↦ matC G x t α₀ β i j)
        (partialBeta (fun p ↦ matC G x t p.1 p.2) α₀ β₀ i j) β₀ := fun i j ↦ by
    rw [partialBeta_def]
    exact ((differentiable_matC_apply G x t i j (α₀, β₀)).comp β₀ (f := fun β ↦ (α₀, β))
      ((differentiableAt_const α₀).prodMk differentiableAt_id)).hasDerivAt
  have hquad_deriv :
      HasDerivAt (fun β ↦ (star u₀ ⬝ᵥ (matC G x t α₀ β *ᵥ u₀)).re)
        (star u₀ ⬝ᵥ (partialBeta (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ u₀)).re β₀ := by
    simpa [minEigenvalueFDeriv_apply] using
      (hasFDerivAt_re_quadForm (fun i j ↦ (hC_beta i j).hasFDerivAt) u₀).hasDerivAt
  have hparam_deriv :
      HasDerivAt (fun β ↦ (star u₀ ⬝ᵥ (matC G x t α₀ β *ᵥ u₀)).re)
        (gradBetaFormula G x t u₀ α₀ β₀) β₀ := by
    simpa only [← paramLoss_eq_quadForm] using hasDerivAt_paramLoss_beta G x t u₀ α₀ β₀
  rw [← hquad_deriv.unique hparam_deriv]
  simpa only [lambdaM_def] using
    hasDerivAt_minEigenvalue_snd (C := fun p ↦ matC G x t p.1 p.2)
      (fun p ↦ isHermitian_matC G x t p.1 p.2) (fun i j ↦ differentiable_matC_apply G x t i j _)
      hsimple hu₀

/-- **Phase alignment of `∂λ_M/∂β` under Koopman invariance** (Section IV, lines 412–425):
combining Proposition 1 with Eq. (8) (`main.tex:401-406`) and
Koopman invariance `φ_{n+1} = e^{(α^* + i β^*) Δt_n} φ_n`. -/
theorem hasDerivAt_lambdaM_beta_of_koopman_invariance [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) {α₀ β₀ α_star β_star : ℝ}
    (hsimple : HasSimpleSmallestEigenvalue (isHermitian_matC G x t α₀ β₀))
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector (isHermitian_matC G x t α₀ β₀) u₀)
    (h_inv : ∀ n : Fin N, samplePhi G x u₀ n.succ =
      Complex.exp (complexEig α_star β_star * (timeInterval t n : ℂ)) *
        samplePhi G x u₀ n.castSucc) :
    HasDerivAt (fun β ↦ lambdaM G x t α₀ β)
      ((2 / (N : ℝ)) * ∑ n : Fin N,
        timeInterval t n * Real.exp ((α₀ + α_star) * timeInterval t n) *
          ‖samplePhi G x u₀ n.castSucc‖ ^ 2 * Real.sin ((β₀ - β_star) * timeInterval t n)) β₀ := by
  rw [← gradBetaFormula_eq_sin_sum_of_koopman_invariance G x t u₀ α₀ β₀ α_star β_star h_inv]
  exact hasDerivAt_lambdaM_eq_gradBetaFormula G x t hsimple hu₀

/-- Smooth real-valued `2`-observable dictionary on `ℝ^1` (`G(p) = (1, 2 cos(π p))`) used for
joint non-vacuity of `hasDerivAt_lambdaM_beta_of_koopman_invariance`. -/
@[nolint defsWithUnderscore]
noncomputable def landscapeWitnessDict (p : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℂ :=
  ![1, ((2 * Real.cos (Real.pi * p 0) : ℝ) : ℂ)]

/-- Definitional unfolding of `landscapeWitnessDict`. -/
lemma landscapeWitnessDict_def (p : EuclideanSpace ℝ (Fin 1)) :
    landscapeWitnessDict p = ![1, ((2 * Real.cos (Real.pi * p 0) : ℝ) : ℂ)] := by
  rfl

/-- Sample states `x_k = (k)` in `EuclideanSpace ℝ (Fin 1)` for `k ∈ {0, 1, 2}` where
`landscapeWitnessDict (x_k) = (1, (-1)^k * 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def landscapeWitnessTraj : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun k ↦ WithLp.toLp 2 ![(k : ℝ)]

/-- Definitional unfolding of `landscapeWitnessTraj`. -/
lemma landscapeWitnessTraj_def :
    landscapeWitnessTraj = fun k : Fin 3 ↦ WithLp.toLp 2 ![(k : ℝ)] := by
  rfl

private lemma landscapeWitnessTraj_apply (k : Fin 3) :
    landscapeWitnessTraj k 0 = (k : ℝ) := by
  simp [landscapeWitnessTraj_def]

/-- At `(α₀, β₀) = (0, π / 2)` and `t = ![0, 1, 2]`, `matC landscapeWitnessDict
landscapeWitnessTraj t 0 (π / 2)` equals `Matrix.diagonal ![2, 8]`. -/
theorem matC_landscapeWitness_eq_diagonal :
    let t : Fin 3 → ℝ := ![0, 1, 2]
    matC landscapeWitnessDict landscapeWitnessTraj t 0 (Real.pi / 2) =
      Matrix.diagonal (fun i : Fin 2 ↦ ((![(2 : ℝ), 8] i : ℝ) : ℂ)) := by
  dsimp only
  set t : Fin 3 → ℝ := ![0, 1, 2]
  have hcos1 : Real.cos (Real.pi * landscapeWitnessTraj 1 0) = -1 := by
    rw [landscapeWitnessTraj_apply]; norm_num
  have hcos2 : Real.cos (Real.pi * landscapeWitnessTraj 2 0) = 1 := by
    rw [landscapeWitnessTraj_apply]
    simpa [mul_comm] using Real.cos_two_pi
  have hG0 : landscapeWitnessDict (landscapeWitnessTraj 0) = ![1, 2] := by
    ext i; fin_cases i <;>
      simp [landscapeWitnessDict_def, landscapeWitnessTraj_apply]
  have hG1 : landscapeWitnessDict (landscapeWitnessTraj 1) = ![1, -2] := by
    ext i; fin_cases i <;>
      simp [landscapeWitnessDict_def, hcos1]
  have hG2 : landscapeWitnessDict (landscapeWitnessTraj 2) = ![1, 2] := by
    ext i; fin_cases i <;>
      simp [landscapeWitnessDict_def, hcos2]
  have hexp : Complex.exp (complexEig 0 (Real.pi / 2) * (1 : ℂ)) = Complex.I := by
    rw [complexEig_def]
    simp only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_ofNat, zero_add, mul_one,
      Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hdt0 : timeInterval t 0 = 1 := by simp [t]
  have hdt1 : timeInterval t 1 = 1 := by simp [t]; norm_num
  have h0s : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
  have h1s : (Fin.succ (1 : Fin 2) : Fin 3) = 2 := rfl
  ext i j
  rw [matC_def, koopmanLossMatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp only [dictResidual_apply, Fin.castSucc_zero, h0s, Fin.castSucc_one,
       h1s, hdt0, hdt1, Complex.ofReal_one, hexp, hG0, hG1, hG2]
     simp [Complex.conj_I]
     ring_nf) <;> norm_num [Complex.I_sq]

/-- **Joint intended-domain non-vacuity witness for
`hasDerivAt_lambdaM_beta_of_koopman_invariance`**: on the real `C^∞` dictionary
`landscapeWitnessDict` over `EuclideanSpace ℝ (Fin 1)` (`M = 2, N = 2`, `t = ![0, 1, 2]`), at
`(α₀, β₀) = (0, π / 2)` the matrix `C(0, π / 2) = diag(2, 8)` has simple spectrum `{2, 8}`,
`u₀ = ![1, 0]` is a smallest unit eigenvector with constant observable `φ_k = 1` (exact Koopman
invariance at `(α^*, β^*) = (0, 0)`), and `∂λ_M/∂β (0, π / 2) = 2 ≠ 0`. -/
theorem hasDerivAt_lambdaM_beta_of_koopman_invariance_witness :
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let u₀ : Fin 2 → ℂ := ![1, 0]
    HasSimpleSpectrum (isHermitian_matC landscapeWitnessDict landscapeWitnessTraj t 0
      (Real.pi / 2)) ∧
      IsSmallestUnitEigenvector (isHermitian_matC landscapeWitnessDict landscapeWitnessTraj t 0
        (Real.pi / 2)) u₀ ∧
      (∀ n : Fin 2, samplePhi landscapeWitnessDict landscapeWitnessTraj u₀ n.succ =
        Complex.exp (complexEig 0 0 * (timeInterval t n : ℂ)) *
          samplePhi landscapeWitnessDict landscapeWitnessTraj u₀ n.castSucc) ∧
      HasDerivAt (fun β ↦ lambdaM landscapeWitnessDict landscapeWitnessTraj t 0 β) 2
        (Real.pi / 2) := by
  dsimp only
  set t : Fin 3 → ℝ := ![0, 1, 2]
  set u₀ : Fin 2 → ℂ := ![1, 0]
  set d : Fin 2 → ℝ := ![(2 : ℝ), 8]
  have hd_strict : StrictMono d := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [d] at hab ⊢
    norm_num
  have hD : (Matrix.diagonal (fun i : Fin 2 ↦ (d i : ℂ))).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have heig_eq :
      (isHermitian_matC landscapeWitnessDict landscapeWitnessTraj t 0
          (Real.pi / 2)).eigenvaluesInc =
        fun i : Fin (Fintype.card (Fin 2)) ↦ d (Fin.cast (Fintype.card_fin 2) i) := by
    rw [IsHermitian.eigenvaluesInc_congr matC_landscapeWitness_eq_diagonal
      (isHermitian_matC landscapeWitnessDict landscapeWitnessTraj t 0 (Real.pi / 2)) hD]
    ext i
    exact IsHermitian.eigenvaluesInc_diagonal hd_strict.monotone hD i
  have hsimple_spec :
      HasSimpleSpectrum
        (isHermitian_matC landscapeWitnessDict landscapeWitnessTraj t 0 (Real.pi / 2)) := by
    rw [hasSimpleSpectrum_iff, heig_eq]
    intro i j hij
    exact hd_strict hij
  have hmin_val :
      (isHermitian_matC landscapeWitnessDict landscapeWitnessTraj t 0 (Real.pi / 2)).minEigenvalue =
        2 := by
    rw [IsHermitian.minEigenvalue_def, heig_eq]
    rfl
  have hu₀ : IsSmallestUnitEigenvector
      (isHermitian_matC landscapeWitnessDict landscapeWitnessTraj t 0 (Real.pi / 2)) u₀ := by
    rw [isSmallestUnitEigenvector_iff]
    refine ⟨?_, ?_⟩
    · ext i
      rw [hmin_val, matC_landscapeWitness_eq_diagonal]
      fin_cases i <;> simp [u₀, Matrix.mulVec_diagonal]
    · simp [u₀, dotProduct]
  have hphi (k : Fin 3) : samplePhi landscapeWitnessDict landscapeWitnessTraj u₀ k = 1 := by
    simp [samplePhi_apply, u₀, landscapeWitnessDict_def, dotProduct]
  have h_inv : ∀ n : Fin 2, samplePhi landscapeWitnessDict landscapeWitnessTraj u₀ n.succ =
      Complex.exp (complexEig 0 0 * (timeInterval t n : ℂ)) *
        samplePhi landscapeWitnessDict landscapeWitnessTraj u₀ n.castSucc := by
    intro n
    rw [hphi n.succ, hphi n.castSucc, complexEig_def]
    simp
  have hderiv := hasDerivAt_lambdaM_beta_of_koopman_invariance landscapeWitnessDict
    landscapeWitnessTraj t hsimple_spec.hasSimpleSmallestEigenvalue hu₀ h_inv
  have hslope : ((2 / ((2 : ℕ) : ℝ)) * ∑ n : Fin 2,
      timeInterval t n * Real.exp ((0 + 0) * timeInterval t n) *
        ‖samplePhi landscapeWitnessDict landscapeWitnessTraj u₀ n.castSucc‖ ^ 2 *
          Real.sin ((Real.pi / 2 - 0) * timeInterval t n)) = 2 := by
    have hdt0 : timeInterval t 0 = 1 := by simp [t]
    have hdt1 : timeInterval t 1 = 1 := by simp [t]; norm_num
    rw [Fin.sum_univ_two, hphi, hphi, hdt0, hdt1]
    simp only [zero_add, mul_one, Real.exp_zero, norm_one, one_pow, sub_zero,
      Real.sin_pi_div_two]
    norm_num
  rw [hslope] at hderiv
  exact ⟨hsimple_spec, hu₀, h_inv, hderiv⟩

end Papers.arxiv_2604_11715
