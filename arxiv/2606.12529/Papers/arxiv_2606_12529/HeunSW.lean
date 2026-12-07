module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v2), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Normal-Form Heun Equivalence, BILT Quantisation, and Quantum Seiberg-Witten Curve

Formalization of Sections 2, 3.1–3.2, and Appendix A of `arXiv:2606.12529v2` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **Section 2**: Heun/scalar QNM equivalence (`y = (1 - z) / 2`), `z ↦ -z, q ↦ i q` symmetry,
  indicial roots `1 / 2 ± a`, and 8-sign parameter invariance.
- **Sections 3.1–3.2**: BILT connection coefficient, exact quantisation `±a = 1/2 - a_t + a_0 - N`
  (`N ≥ 1`), AdS5 specialization, and Matone `a ↔ -a` symmetry.
- **Appendix A**: Shifted masses, quantum SW curve to Heun correspondence (normalizing the
  spurious leading `ℏ^2` in `\eqref{SWquantumODE}`), `ℏ = 1` dictionary, and `ℏ → 0` limit.
-/

namespace Papers.arxiv_2606_12529

open Complex Filter Topology

public section

/-! ### Section 2: Heun normal-form equivalence, symmetry, and indicial roots -/

private theorem deriv_comp_one_sub_div_two (f : ℂ → ℂ) (w : ℂ) :
    deriv (fun u ↦ f ((1 - u) / 2)) w = -(1 / 2 : ℂ) * deriv f ((1 - w) / 2) := by
  by_cases hf : DifferentiableAt ℂ f ((1 - w) / 2)
  · have hg : HasDerivAt (fun u : ℂ ↦ (1 - u) / 2) (-1 / 2 : ℂ) w :=
      ((hasDerivAt_id' w).const_sub (1 : ℂ)).div_const (2 : ℂ)
    have hfg : HasDerivAt (fun u ↦ f ((1 - u) / 2)) (deriv f ((1 - w) / 2) * (-1 / 2)) w :=
      hf.hasDerivAt.comp w hg
    rw [hfg.deriv]
    ring
  · have hnd : ¬ DifferentiableAt ℂ (fun u ↦ f ((1 - u) / 2)) w := by
      intro hc
      rw [show w = 1 - 2 * ((1 - w) / 2) by ring] at hc
      have hg : DifferentiableAt ℂ (fun v : ℂ ↦ 1 - 2 * v) ((1 - w) / 2) := by fun_prop
      have hcomp := hc.comp ((1 - w) / 2) hg
      dsimp only [Function.comp_def] at hcomp
      exact hf (by
        simpa [show ∀ v : ℂ, (1 - (1 - 2 * v)) / 2 = v from fun v ↦ by ring] using hcomp)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hf, mul_zero]

private theorem deriv_deriv_comp_one_sub_div_two (f : ℂ → ℂ) (w : ℂ) :
    deriv (deriv (fun u ↦ f ((1 - u) / 2))) w = (1 / 4 : ℂ) * deriv (deriv f) ((1 - w) / 2) := by
  rw [show deriv (fun u ↦ f ((1 - u) / 2)) = fun u ↦ -(1 / 2 : ℂ) * deriv f ((1 - u) / 2) from
    funext (deriv_comp_one_sub_div_two f), deriv_const_mul_field,
    deriv_comp_one_sub_div_two]
  ring

private theorem deriv_deriv_comp_neg (f : ℂ → ℂ) (w : ℂ) :
    deriv (deriv (fun u ↦ f (-u))) w = deriv (deriv f) (-w) := by
  rw [show deriv (fun u ↦ f (-u)) = fun u ↦ (-1 : ℂ) * deriv f (-u) from
      funext fun u ↦ by rw [_root_.deriv_comp_neg]; ring,
    deriv_const_mul_field, _root_.deriv_comp_neg]; ring

/-- Potential identity relating the normal-form Heun potential at `y = (1 - z) / 2` to
`-4 * scalarPotential q s z` for `z ∉ {0, 1, -1}`. -/
theorem heunNormalPotential_phys_eq_neg_four_mul_scalarPotential_z (q s z : ℂ)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    heunNormalPotential (qnmHeunA0 q s) (qnmHeunA1 q s) qnmHeunAt qnmHeunAInf
      qnmHeunT (qnmHeunC q s) ((1 - z) / 2) = -4 * scalarPotential q s z := by
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1pz : 1 + z ≠ 0 := fun h ↦ hzm1 (by linear_combination h)
  simp only [heunNormalPotential_apply, scalarPotential_apply, scalarV0_apply, scalarV2_apply,
    qnmHeunA0_apply, qnmHeunA1_apply, qnmHeunAt_eq, qnmHeunAInf_eq, qnmHeunT_eq, qnmHeunC_apply,
    mul_pow, div_pow, I_sq, show (1 - z) / 2 - 1 = -(1 + z) / 2 by ring,
    show (1 - z) / 2 - 1 / 2 = -z / 2 by ring, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
  field_simp [hz0, h1mz, h1pz]; ring

/-- Potential identity relating the normal-form Heun potential under the AdS5 scalar-channel
dictionary to `-4` times `scalarPotential` at `z = 1 - 2 * y`. -/
theorem heunNormalPotential_phys_eq_neg_four_mul_scalarPotential (q s y : ℂ)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyhalf : y ≠ 1 / 2) :
    heunNormalPotential (qnmHeunA0 q s) (qnmHeunA1 q s) qnmHeunAt qnmHeunAInf
      qnmHeunT (qnmHeunC q s) y = -4 * scalarPotential q s (1 - 2 * y) := by
  simpa only [show (1 - (1 - 2 * y)) / 2 = y by ring] using
    heunNormalPotential_phys_eq_neg_four_mul_scalarPotential_z q s (1 - 2 * y)
      (fun h ↦ hyhalf (by linear_combination -h / 2))
      (fun h ↦ hy0 (by linear_combination -h / 2)) (fun h ↦ hy1 (by linear_combination -h / 2))

/-- Pointwise ODE equivalence between the physical normal-form Heun equation at `y = (1 - z) / 2`
and the scalar-channel AdS5 QNM equation in `z` away from `z ∈ {0, 1, -1}`. -/
theorem isHeunNormalSolution_comp_iff_isScalarQNMSolution (q s : ℂ) (ψ : ℂ → ℂ) (z : ℂ)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    IsHeunNormalSolution (qnmHeunA0 q s) (qnmHeunA1 q s) qnmHeunAt qnmHeunAInf
      qnmHeunT (qnmHeunC q s) ψ ((1 - z) / 2) ↔
      IsScalarQNMSolution q s (fun w ↦ ψ ((1 - w) / 2)) z := by
  rw [isHeunNormalSolution_iff, isScalarQNMSolution_iff,
    heunNormalPotential_phys_eq_neg_four_mul_scalarPotential_z q s z hz0 hz1 hzm1,
    deriv_deriv_comp_one_sub_div_two,
    show (1 / 4 : ℂ) * deriv (deriv ψ) ((1 - z) / 2) - scalarPotential q s z * ψ ((1 - z) / 2) =
      (1 / 4 : ℂ) * (deriv (deriv ψ) ((1 - z) / 2) +
        (-4 * scalarPotential q s z) * ψ ((1 - z) / 2)) by ring, mul_eq_zero]
  simp

private theorem scalarV0_neg_aux (s z : ℂ) : scalarV0 s (-z) = -scalarV0 s z := by
  simp only [scalarV0_apply]
  rw [show 4 * (-z) * (1 - (-z) ^ 2) ^ 2 = -(4 * z * (1 - z ^ 2) ^ 2) by ring, div_neg]; ring

/-- Discrete frame symmetry `(z, q) ↦ (-z, i q)` of the full scalar QNM potential. -/
theorem scalarPotential_symmetry (q s z : ℂ) :
    scalarPotential (I * q) s (-z) = scalarPotential q s z := by
  simp only [scalarPotential_apply, scalarV0_neg_aux, scalarV2_apply, mul_pow, I_sq]; ring

/-- Pointwise equivalence of the scalar QNM ODE under the frame symmetry `z ↦ -z, q ↦ i q`. -/
theorem isScalarQNMSolution_symmetry_iff (q s : ℂ) (ψ : ℂ → ℂ) (z : ℂ) :
    IsScalarQNMSolution (I * q) s (fun w ↦ ψ (-w)) z ↔ IsScalarQNMSolution q s ψ (-z) := by
  rw [isScalarQNMSolution_iff, isScalarQNMSolution_iff, deriv_deriv_comp_neg,
    show scalarPotential (I * q) s z = scalarPotential q s (-z) by
      simpa using scalarPotential_symmetry q s (-z)]

/-- Forward invariance of scalar QNM ODE solutions under `z ↦ -z, q ↦ i q`. -/
theorem isScalarQNMSolution_symmetry (q s : ℂ) (ψ : ℂ → ℂ) (z : ℂ)
    (hψ : IsScalarQNMSolution q s ψ z) :
    IsScalarQNMSolution (I * q) s (fun w ↦ ψ (-w)) (-z) := by
  rw [isScalarQNMSolution_symmetry_iff, neg_neg]; exact hψ

/-- Frobenius indicial exponent `1 / 2 + θ * a` around a regular singular point. -/
noncomputable def heunIndicialExponent (a θ : ℂ) : ℂ := 1 / 2 + θ * a
theorem heunIndicialExponent_def : heunIndicialExponent = fun a θ ↦ 1 / 2 + θ * a := by rfl
@[simp] theorem heunIndicialExponent_apply (a θ : ℂ) :
    heunIndicialExponent a θ = 1 / 2 + θ * a := by rfl

/-- Characterization of the Frobenius indicial roots `ρ = 1 / 2 ± a` of the Heun equation. -/
theorem heunIndicialEq_iff (a ρ : ℂ) :
    ρ * (ρ - 1) + ((1 / 4 : ℂ) - a ^ 2) = 0 ↔ ρ = 1 / 2 + a ∨ ρ = 1 / 2 - a := by
  rw [show ρ * (ρ - 1) + ((1 / 4 : ℂ) - a ^ 2) = (ρ - (1 / 2 + a)) * (ρ - (1 / 2 - a)) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Leading power ansatz `(y - y₀)^ρ` applied to `(d^2/dy^2 + (1/4 - a^2)/(y - y₀)^2)`
multiplies `(y - y₀)^ρ` by the indicial polynomial `ρ (ρ - 1) + (1 / 4 - a^2)`. -/
theorem heunIndicial_cpow_ansatz (a ρ y y₀ : ℂ) (hy : y - y₀ ∈ slitPlane) :
    (y - y₀) ^ 2 * (deriv (deriv (fun w ↦ (w - y₀) ^ ρ)) y +
      ((1 / 4 : ℂ) - a ^ 2) / (y - y₀) ^ 2 * (y - y₀) ^ ρ) =
      (ρ * (ρ - 1) + ((1 / 4 : ℂ) - a ^ 2)) * (y - y₀) ^ ρ := by
  have hy_ne : y - y₀ ≠ 0 := slitPlane_ne_zero hy
  have hopen : ∀ᶠ w in 𝓝 y, w - y₀ ∈ slitPlane :=
    (continuous_id.sub continuous_const).continuousAt.eventually
      (isOpen_slitPlane.eventually_mem hy)
  have hd1_ev : deriv (fun u ↦ (u - y₀) ^ ρ) =ᶠ[𝓝 y] fun w ↦ ρ * (w - y₀) ^ (ρ - 1) := by
    filter_upwards [hopen] with w hw
    simpa using (((hasDerivAt_id w).sub_const y₀).cpow_const hw (c := ρ)).deriv
  have hd2_at : HasDerivAt (fun w ↦ ρ * (w - y₀) ^ (ρ - 1))
      (ρ * ((ρ - 1) * (y - y₀) ^ (ρ - 1 - 1) * 1)) y :=
    (((hasDerivAt_id' y).sub_const y₀).cpow_const hy (c := ρ - 1)).const_mul ρ
  have hd2 : deriv (deriv (fun w ↦ (w - y₀) ^ ρ)) y = ρ * (ρ - 1) * (y - y₀) ^ (ρ - 2) := by
    rw [hd1_ev.deriv_eq, hd2_at.deriv, show ρ - 1 - 1 = ρ - 2 by ring]
    ring
  have hsplit : (y - y₀) ^ 2 * (y - y₀) ^ (ρ - 2) = (y - y₀) ^ ρ := by
    rw [show (y - y₀) ^ 2 = (y - y₀) ^ (2 : ℂ) by norm_cast, ← cpow_add _ _ hy_ne]; congr 1; ring
  have hdiv : (y - y₀) ^ 2 * (((1 / 4 : ℂ) - a ^ 2) / (y - y₀) ^ 2 * (y - y₀) ^ ρ) =
      ((1 / 4 : ℂ) - a ^ 2) * (y - y₀) ^ ρ := by
    rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hy_ne)]
  rw [hd2, mul_add, ← mul_assoc, mul_comm ((y - y₀) ^ 2) (ρ * (ρ - 1)), mul_assoc, hsplit, hdiv,
    ← add_mul]

/-- Ingoing horizon exponent `1 / 2 - a_0 = 1 / 2 - i q s / 4` at `y = 0` (`z = 1`). -/
theorem heunIndicialExponent_qnm_horizon (q s : ℂ) :
    heunIndicialExponent (qnmHeunA0 q s) (-1) = 1 / 2 - I * q * s / 4 := by
  simp only [heunIndicialExponent_apply, qnmHeunA0_apply]; ring

/-- Normalizable AdS-boundary exponent `1 / 2 + a_t = 3 / 2` at `y = 1 / 2` (`z = 0`). -/
theorem heunIndicialExponent_qnm_boundary : heunIndicialExponent qnmHeunAt 1 = 3 / 2 := by
  simp only [heunIndicialExponent_apply, qnmHeunAt_eq]; norm_num

/-- Invariance of `heunNormalPotential` under independent sign choices `a_i ↦ ±a_i` (`σ_i^2 = 1`),
accounting for the 8 physical dictionaries with `a_∞ = 0`. -/
theorem heunNormalPotential_sign_inv (a₀ a₁ aₜ aInf σ₀ σ₁ σₜ σInf t c y : ℂ)
    (h₀ : σ₀ ^ 2 = 1) (h₁ : σ₁ ^ 2 = 1) (ht : σₜ ^ 2 = 1) (hInf : σInf ^ 2 = 1) :
    heunNormalPotential (σ₀ * a₀) (σ₁ * a₁) (σₜ * aₜ) (σInf * aInf) t c y =
      heunNormalPotential a₀ a₁ aₜ aInf t c y := by
  simp only [heunNormalPotential_apply, mul_pow, h₀, h₁, ht, hInf, one_mul]

/-! ### Sections 3.1–3.2: BILT connection formula, quantisation, and Matone symmetry -/

/-- Gamma ratio in the BILT connection formula connecting `y = t` (`θ`) and `y = 0` (`θ'`). -/
noncomputable def biltConnGammaFactor (a₀ aₜ a θ θ' : ℂ) : ℂ :=
  Complex.Gamma (1 + 2 * θ * aₜ) * Complex.Gamma (-2 * θ' * a₀) /
    (Complex.Gamma (1 / 2 + θ * aₜ - θ' * a₀ + a) * Complex.Gamma (1 / 2 + θ * aₜ - θ' * a₀ - a))
theorem biltConnGammaFactor_def : biltConnGammaFactor = fun a₀ aₜ a θ θ' ↦
    Complex.Gamma (1 + 2 * θ * aₜ) * Complex.Gamma (-2 * θ' * a₀) /
      (Complex.Gamma (1 / 2 + θ * aₜ - θ' * a₀ + a) *
        Complex.Gamma (1 / 2 + θ * aₜ - θ' * a₀ - a)) := by rfl
@[simp] theorem biltConnGammaFactor_apply (a₀ aₜ a θ θ' : ℂ) :
    biltConnGammaFactor a₀ aₜ a θ θ' =
      Complex.Gamma (1 + 2 * θ * aₜ) * Complex.Gamma (-2 * θ' * a₀) /
        (Complex.Gamma (1 / 2 + θ * aₜ - θ' * a₀ + a) *
          Complex.Gamma (1 / 2 + θ * aₜ - θ' * a₀ - a)) := by rfl

/-- Full BILT connection coefficient relating `ψ_θ^{(t)}` to `ψ_{θ'}^{(0)}`. -/
noncomputable def biltConnectionCoeff (a₀ aₜ a t dFₜ dF₀ θ θ' : ℂ) : ℂ :=
  Complex.exp (I * Real.pi * (1 / 2 + θ * aₜ)) * biltConnGammaFactor a₀ aₜ a θ θ' *
    t ^ (θ * aₜ - θ' * a₀) * Complex.exp ((θ / 2) * dFₜ - (θ' / 2) * dF₀)
theorem biltConnectionCoeff_def : biltConnectionCoeff = fun a₀ aₜ a t dFₜ dF₀ θ θ' ↦
    Complex.exp (I * Real.pi * (1 / 2 + θ * aₜ)) * biltConnGammaFactor a₀ aₜ a θ θ' *
      t ^ (θ * aₜ - θ' * a₀) * Complex.exp ((θ / 2) * dFₜ - (θ' / 2) * dF₀) := by rfl
@[simp] theorem biltConnectionCoeff_apply (a₀ aₜ a t dFₜ dF₀ θ θ' : ℂ) :
    biltConnectionCoeff a₀ aₜ a t dFₜ dF₀ θ θ' =
      Complex.exp (I * Real.pi * (1 / 2 + θ * aₜ)) * biltConnGammaFactor a₀ aₜ a θ θ' *
        t ^ (θ * aₜ - θ' * a₀) * Complex.exp ((θ / 2) * dFₜ - (θ' / 2) * dF₀) := by rfl

/-- Exact QNM quantisation condition from `\eqref{connformula}`: away from logarithmic values
(`1 + 2 aₜ ∉ ℤ_{≤ 0}`, `-2 a₀ ∉ ℤ_{≤ 0}`) and `t ≠ 0`, the discarded horizon coefficient
(`θ = 1, θ' = 1`) vanishes iff `±a = 1 / 2 - aₜ + a₀ - N` for some `N ≥ 1`. -/
theorem biltConn_vanishes_iff_quantCond (a₀ aₜ a t dFₜ dF₀ : ℂ) (ht : t ≠ 0)
    (hₜ : ∀ n : ℕ, 1 + 2 * aₜ ≠ -(n : ℂ)) (h₀ : ∀ n : ℕ, -2 * a₀ ≠ -(n : ℂ)) :
    biltConnectionCoeff a₀ aₜ a t dFₜ dF₀ 1 1 = 0 ↔
      ∃ N : ℕ, 1 ≤ N ∧ (a = 1 / 2 - aₜ + a₀ - (N : ℂ) ∨ -a = 1 / 2 - aₜ + a₀ - (N : ℂ)) := by
  have hnum : Complex.Gamma (1 + 2 * 1 * aₜ) * Complex.Gamma (-2 * 1 * a₀) ≠ 0 :=
    mul_ne_zero (Complex.Gamma_ne_zero (by simpa using hₜ))
      (Complex.Gamma_ne_zero (by simpa using h₀))
  rw [biltConnectionCoeff_apply]
  simp only [mul_eq_zero, Complex.exp_ne_zero, Complex.cpow_ne_zero_iff.mpr (Or.inl ht), false_or,
    or_false, biltConnGammaFactor_apply, div_eq_zero_iff, hnum, Complex.Gamma_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨N, hN, h⟩ ↦ ?_⟩
  · rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
    exacts [⟨m + 1, Nat.succ_pos m, Or.inl (by push_cast; linear_combination hm)⟩,
      ⟨m + 1, Nat.succ_pos m, Or.inr (by push_cast; linear_combination hm)⟩]
  · rcases h with hq | hq
    exacts [Or.inl ⟨N - 1, by rw [Nat.cast_sub hN, Nat.cast_one]; linear_combination hq⟩,
      Or.inr ⟨N - 1, by rw [Nat.cast_sub hN, Nat.cast_one]; linear_combination hq⟩]

/-- Specialization of the BILT quantisation condition to `aₜ = 1` and `a₀ = i q s / 4`,
yielding `±a = i q s / 4 - 1 / 2 - N` (`N ≥ 1`). -/
theorem biltConn_qnm_vanishes_iff_quantCond (q s a t dFₜ dF₀ : ℂ) (ht : t ≠ 0)
    (h₀ : ∀ n : ℕ, -(I * q * s / 2) ≠ -(n : ℂ)) :
    biltConnectionCoeff (qnmHeunA0 q s) qnmHeunAt a t dFₜ dF₀ 1 1 = 0 ↔
      ∃ N : ℕ, 1 ≤ N ∧
        (a = I * q * s / 4 - 1 / 2 - (N : ℂ) ∨ -a = I * q * s / 4 - 1 / 2 - (N : ℂ)) := by
  have hₜ : ∀ n : ℕ, 1 + 2 * qnmHeunAt ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [qnmHeunAt_eq, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₀' : ∀ n : ℕ, -2 * qnmHeunA0 q s ≠ -(n : ℂ) := fun n ↦ by
    rw [show -2 * qnmHeunA0 q s = -(I * q * s / 2) by simp only [qnmHeunA0_apply]; ring]
    exact h₀ n
  rw [biltConn_vanishes_iff_quantCond (qnmHeunA0 q s) qnmHeunAt a t dFₜ dF₀ ht hₜ h₀']
  simp only [qnmHeunAt_eq, qnmHeunA0_apply]
  rw [show (1 / 2 : ℂ) - 1 + I * q * s / 4 = I * q * s / 4 - 1 / 2 by ring]

/-- Matone relation expressing `c` in terms of `a`, `aₜ`, `a₀`, and `t ∂_t F(t)`. -/
noncomputable def matoneAccessory (a aₜ a₀ t dtF : ℂ) : ℂ :=
  -1 / 4 - a ^ 2 + aₜ ^ 2 + a₀ ^ 2 + t * dtF
theorem matoneAccessory_def :
    matoneAccessory = fun a aₜ a₀ t dtF ↦ -1 / 4 - a ^ 2 + aₜ ^ 2 + a₀ ^ 2 + t * dtF := by rfl
@[simp] theorem matoneAccessory_apply (a aₜ a₀ t dtF : ℂ) :
    matoneAccessory a aₜ a₀ t dtF = -1 / 4 - a ^ 2 + aₜ ^ 2 + a₀ ^ 2 + t * dtF := by rfl

/-- Invariance of the Matone accessory parameter under `a ↦ -a`. -/
theorem matoneAccessory_neg (a aₜ a₀ t dtF : ℂ) :
    matoneAccessory (-a) aₜ a₀ t dtF = matoneAccessory a aₜ a₀ t dtF := by
  simp only [matoneAccessory_apply, neg_sq]

/-! ### Appendix A: Quantum Seiberg-Witten curve, Heun dictionary, and classical limit -/

/-- Shifted hypermultiplet mass `M_i = m_i - t (∑_j m_j) / (2 (t + 1))`. -/
noncomputable def swShiftedMass (m : Fin 4 → ℂ) (t : ℂ) (i : Fin 4) : ℂ :=
  m i - t * (∑ j : Fin 4, m j) / (2 * (t + 1))
theorem swShiftedMass_def :
    swShiftedMass = fun m t i ↦ m i - t * (∑ j : Fin 4, m j) / (2 * (t + 1)) := by rfl
@[simp] theorem swShiftedMass_apply (m : Fin 4 → ℂ) (t : ℂ) (i : Fin 4) :
    swShiftedMass m t i = m i - t * (∑ j : Fin 4, m j) / (2 * (t + 1)) := by rfl

/-- Quartic denominator factor `4 y^2 (t - (t + 1) y + y^2)^2` in the quantum SW ODE. -/
noncomputable def swQuantumODEDenom (t y : ℂ) : ℂ := 4 * y ^ 2 * (t - (t + 1) * y + y ^ 2) ^ 2
theorem swQuantumODEDenom_def :
    swQuantumODEDenom = fun t y ↦ 4 * y ^ 2 * (t - (t + 1) * y + y ^ 2) ^ 2 := by rfl
@[simp] theorem swQuantumODEDenom_apply (t y : ℂ) :
    swQuantumODEDenom t y = 4 * y ^ 2 * (t - (t + 1) * y + y ^ 2) ^ 2 := by rfl

/-- Quartic numerator polynomial in `y` appearing in the quantum Seiberg-Witten ODE. -/
noncomputable def swQuantumODENum (M₁ M₂ M₃ M₄ t hbar lam y : ℂ) : ℂ :=
  y ^ 3 * ((4 * M₃ * M₄ + hbar ^ 2) * (t + 1) - 4 * lam ^ 2 * (t - 1)) +
    t ^ 2 * ((M₁ - M₂) ^ 2 - hbar ^ 2) + y ^ 4 * (M₃ ^ 2 - 2 * M₃ * M₄ + M₄ ^ 2 - hbar ^ 2) +
    t * y * (4 * M₁ * M₂ * (t + 1) - 4 * lam ^ 2 * (t - 1) + (t + 1) * hbar ^ 2) -
    y ^ 2 * (4 * lam ^ 2 + 2 * M₁ * t * (2 * M₂ - M₃ - M₄) - 2 * M₂ * t * (M₃ + M₄) +
      4 * M₃ * M₄ * t - 4 * lam ^ 2 * t ^ 2 + t ^ 2 * hbar ^ 2 + hbar ^ 2)
theorem swQuantumODENum_def : swQuantumODENum = fun M₁ M₂ M₃ M₄ t hbar lam y ↦
    y ^ 3 * ((4 * M₃ * M₄ + hbar ^ 2) * (t + 1) - 4 * lam ^ 2 * (t - 1)) +
      t ^ 2 * ((M₁ - M₂) ^ 2 - hbar ^ 2) + y ^ 4 * (M₃ ^ 2 - 2 * M₃ * M₄ + M₄ ^ 2 - hbar ^ 2) +
      t * y * (4 * M₁ * M₂ * (t + 1) - 4 * lam ^ 2 * (t - 1) + (t + 1) * hbar ^ 2) -
      y ^ 2 * (4 * lam ^ 2 + 2 * M₁ * t * (2 * M₂ - M₃ - M₄) - 2 * M₂ * t * (M₃ + M₄) +
        4 * M₃ * M₄ * t - 4 * lam ^ 2 * t ^ 2 + t ^ 2 * hbar ^ 2 + hbar ^ 2) := by rfl
@[simp] theorem swQuantumODENum_apply (M₁ M₂ M₃ M₄ t hbar lam y : ℂ) :
    swQuantumODENum M₁ M₂ M₃ M₄ t hbar lam y =
      y ^ 3 * ((4 * M₃ * M₄ + hbar ^ 2) * (t + 1) - 4 * lam ^ 2 * (t - 1)) +
        t ^ 2 * ((M₁ - M₂) ^ 2 - hbar ^ 2) + y ^ 4 * (M₃ ^ 2 - 2 * M₃ * M₄ + M₄ ^ 2 - hbar ^ 2) +
        t * y * (4 * M₁ * M₂ * (t + 1) - 4 * lam ^ 2 * (t - 1) + (t + 1) * hbar ^ 2) -
        y ^ 2 * (4 * lam ^ 2 + 2 * M₁ * t * (2 * M₂ - M₃ - M₄) - 2 * M₂ * t * (M₃ + M₄) +
          4 * M₃ * M₄ * t - 4 * lam ^ 2 * t ^ 2 + t ^ 2 * hbar ^ 2 + hbar ^ 2) := by rfl

/-- Potential in the normalized quantum Seiberg-Witten ODE `ψ''(y) + U_SW(y) ψ(y) = 0`. -/
noncomputable def swQuantumODEPotential (M₁ M₂ M₃ M₄ t hbar lam y : ℂ) : ℂ :=
  -swQuantumODENum M₁ M₂ M₃ M₄ t hbar lam y / (hbar ^ 2 * swQuantumODEDenom t y)
theorem swQuantumODEPotential_def : swQuantumODEPotential = fun M₁ M₂ M₃ M₄ t hbar lam y ↦
    -swQuantumODENum M₁ M₂ M₃ M₄ t hbar lam y / (hbar ^ 2 * swQuantumODEDenom t y) := by rfl
@[simp] theorem swQuantumODEPotential_apply (M₁ M₂ M₃ M₄ t hbar lam y : ℂ) :
    swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y =
      -swQuantumODENum M₁ M₂ M₃ M₄ t hbar lam y / (hbar ^ 2 * swQuantumODEDenom t y) := by rfl

/-- First-order quantum Seiberg-Witten shift operator `(ℏ ∂_x + c) f(x)`. -/
noncomputable def swShiftOp (hbar c : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ := hbar * deriv f x + c * f x
theorem swShiftOp_def : swShiftOp = fun hbar c f x ↦ hbar * deriv f x + c * f x := by rfl
@[simp] theorem swShiftOp_apply (hbar c : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    swShiftOp hbar c f x = hbar * deriv f x + c * f x := by rfl

/-- Pointwise `N_f = 4` quantum Seiberg-Witten curve differential equation for `Ψ(x)`. -/
def IsSWQuantumCurveSolution (M₁ M₂ M₃ M₄ st t hbar lam : ℂ) (Ψ : ℂ → ℂ) (x : ℂ) : Prop :=
  -(1 + t) * hbar ^ 2 * deriv (deriv Ψ) x + st * Complex.exp x *
      swShiftOp hbar (M₁ + hbar / 2) (swShiftOp hbar (M₂ + hbar / 2) Ψ) x +
    st * Complex.exp (-x) * swShiftOp hbar (M₃ - hbar / 2) (swShiftOp hbar (M₄ - hbar / 2) Ψ) x =
    (1 - t) * lam ^ 2 * Ψ x
theorem isSWQuantumCurveSolution_def :
    IsSWQuantumCurveSolution = fun M₁ M₂ M₃ M₄ st t hbar lam Ψ x ↦
      -(1 + t) * hbar ^ 2 * deriv (deriv Ψ) x + st * Complex.exp x *
          swShiftOp hbar (M₁ + hbar / 2) (swShiftOp hbar (M₂ + hbar / 2) Ψ) x +
        st * Complex.exp (-x) *
          swShiftOp hbar (M₃ - hbar / 2) (swShiftOp hbar (M₄ - hbar / 2) Ψ) x =
        (1 - t) * lam ^ 2 * Ψ x := by rfl
@[simp] theorem isSWQuantumCurveSolution_iff
    (M₁ M₂ M₃ M₄ st t hbar lam : ℂ) (Ψ : ℂ → ℂ) (x : ℂ) :
    IsSWQuantumCurveSolution M₁ M₂ M₃ M₄ st t hbar lam Ψ x ↔
      -(1 + t) * hbar ^ 2 * deriv (deriv Ψ) x + st * Complex.exp x *
          swShiftOp hbar (M₁ + hbar / 2) (swShiftOp hbar (M₂ + hbar / 2) Ψ) x +
        st * Complex.exp (-x) *
          swShiftOp hbar (M₃ - hbar / 2) (swShiftOp hbar (M₄ - hbar / 2) Ψ) x =
        (1 - t) * lam ^ 2 * Ψ x := by rfl

/-- Normalized quantum Seiberg-Witten ODE predicate `ψ''(y) + U_SW(y) ψ(y) = 0`. -/
def IsSWQuantumODESolution (M₁ M₂ M₃ M₄ t hbar lam : ℂ) (ψ : ℂ → ℂ) (y : ℂ) : Prop :=
  deriv (deriv ψ) y + swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y * ψ y = 0
theorem isSWQuantumODESolution_def :
    IsSWQuantumODESolution = fun M₁ M₂ M₃ M₄ t hbar lam ψ y ↦
      deriv (deriv ψ) y + swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y * ψ y = 0 := by rfl
@[simp] theorem isSWQuantumODESolution_iff (M₁ M₂ M₃ M₄ t hbar lam : ℂ) (ψ : ℂ → ℂ) (y : ℂ) :
    IsSWQuantumODESolution M₁ M₂ M₃ M₄ t hbar lam ψ y ↔
      deriv (deriv ψ) y + swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y * ψ y = 0 := by rfl

/-- Gauge factor transforming the quantum SW wavefunction `Ψ(x)` into `ψ(y)` (`y = √t e^{-x}`). -/
noncomputable def swGaugeFactor (M₁ M₂ M₃ M₄ st t hbar : ℂ) (x : ℂ) : ℂ :=
  Complex.exp (((1 / 2 : ℂ) * (1 - t * (M₁ + M₂ + M₃ + M₄) / ((t - 1) * hbar))) * x) *
    (1 - st * Complex.exp (-x)) ^
      ((1 / 2 : ℂ) * ((t * (M₁ + M₂) + M₃ + M₄) / (hbar - t * hbar) - 1)) *
    (1 - st * Complex.exp x) ^ ((M₁ + M₂ + t * (M₃ + M₄ - hbar) + hbar) / (2 * (t - 1) * hbar))
theorem swGaugeFactor_def : swGaugeFactor = fun M₁ M₂ M₃ M₄ st t hbar x ↦
    Complex.exp (((1 / 2 : ℂ) * (1 - t * (M₁ + M₂ + M₃ + M₄) / ((t - 1) * hbar))) * x) *
      (1 - st * Complex.exp (-x)) ^
        ((1 / 2 : ℂ) * ((t * (M₁ + M₂) + M₃ + M₄) / (hbar - t * hbar) - 1)) *
      (1 - st * Complex.exp x) ^
        ((M₁ + M₂ + t * (M₃ + M₄ - hbar) + hbar) / (2 * (t - 1) * hbar)) := by rfl
@[simp] theorem swGaugeFactor_apply (M₁ M₂ M₃ M₄ st t hbar x : ℂ) :
    swGaugeFactor M₁ M₂ M₃ M₄ st t hbar x =
      Complex.exp (((1 / 2 : ℂ) * (1 - t * (M₁ + M₂ + M₃ + M₄) / ((t - 1) * hbar))) * x) *
        (1 - st * Complex.exp (-x)) ^
          ((1 / 2 : ℂ) * ((t * (M₁ + M₂) + M₃ + M₄) / (hbar - t * hbar) - 1)) *
        (1 - st * Complex.exp x) ^
          ((M₁ + M₂ + t * (M₃ + M₄ - hbar) + hbar) / (2 * (t - 1) * hbar)) := by rfl

private theorem sw_y_sub_t_ne_zero (st t x : ℂ) (ht0 : t ≠ 0) (hst : st ^ 2 = t)
    (hs2 : 1 - st * Complex.exp x ≠ 0) : st * Complex.exp (-x) - t ≠ 0 := by
  have hexp : Complex.exp (-x) * Complex.exp x = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [show st * Complex.exp (-x) - t = st * Complex.exp (-x) * (1 - st * Complex.exp x) by
    rw [← hst, show st * Complex.exp (-x) * (1 - st * Complex.exp x) =
      st * Complex.exp (-x) - st ^ 2 * (Complex.exp (-x) * Complex.exp x) by ring, hexp, mul_one]]
  exact mul_ne_zero (mul_ne_zero (fun h0 ↦ ht0 (by rw [← hst, h0, zero_pow (by norm_num)]))
    (Complex.exp_ne_zero _)) hs2

private theorem gauge_prod_hasDerivAt (α β γ st t x : ℂ) (ht0 : t ≠ 0) (hst : st ^ 2 = t)
    (hs1 : 1 - st * Complex.exp (-x) ∈ slitPlane) (hs2 : 1 - st * Complex.exp x ∈ slitPlane) :
    HasDerivAt (fun u ↦ Complex.exp (α * u) * (1 - st * Complex.exp (-u)) ^ β *
        (1 - st * Complex.exp u) ^ γ)
      ((α + β * (st * Complex.exp (-x)) / (1 - st * Complex.exp (-x)) -
          γ * t / (st * Complex.exp (-x) - t)) *
        (Complex.exp (α * x) * (1 - st * Complex.exp (-x)) ^ β *
          (1 - st * Complex.exp x) ^ γ)) x := by
  have h1ne : 1 - st * Complex.exp (-x) ≠ 0 := slitPlane_ne_zero hs1
  have h2ne : 1 - st * Complex.exp x ≠ 0 := slitPlane_ne_zero hs2
  have hf1 : HasDerivAt (fun u : ℂ ↦ Complex.exp (α * u)) (Complex.exp (α * x) * α) x :=
    (by simpa using (hasDerivAt_id x).const_mul α : HasDerivAt (fun u ↦ α * u) α x).cexp
  have hf2 : HasDerivAt (fun u : ℂ ↦ (1 - st * Complex.exp (-u)) ^ β)
      (β * (1 - st * Complex.exp (-x)) ^ (β - 1) * (st * Complex.exp (-x))) x :=
    (by simpa using ((hasDerivAt_neg x).cexp.const_mul st).const_sub (1 : ℂ) :
      HasDerivAt (fun u ↦ 1 - st * Complex.exp (-u)) (st * Complex.exp (-x)) x).cpow_const hs1
  have hf3 : HasDerivAt (fun u : ℂ ↦ (1 - st * Complex.exp u) ^ γ)
      (γ * (1 - st * Complex.exp x) ^ (γ - 1) * -(st * Complex.exp x)) x :=
    ((Complex.hasDerivAt_exp x).const_mul st |>.const_sub (1 : ℂ)).cpow_const hs2
  refine ((hf1.mul hf2).mul hf3).congr_deriv ?_
  have hexp : Complex.exp (-x) * Complex.exp x = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hsub_ne : st * Complex.exp (-x) - t ≠ 0 := sw_y_sub_t_ne_zero st t x ht0 hst h2ne
  have hdiv2 : γ * t / (st * Complex.exp (-x) - t) =
      γ * (st * Complex.exp x) / (1 - st * Complex.exp x) := by
    rw [div_eq_iff hsub_ne, div_mul_eq_mul_div, eq_div_iff h2ne, ← hst]
    calc γ * st ^ 2 * (1 - st * Complex.exp x)
      _ = γ * st ^ 2 * 1 - γ * st ^ 3 * Complex.exp x := by ring
      _ = γ * st ^ 2 * (Complex.exp (-x) * Complex.exp x) - γ * st ^ 3 * Complex.exp x := by
          rw [hexp]
      _ = γ * (st * Complex.exp x) * (st * Complex.exp (-x) - st ^ 2) := by ring
  dsimp only [Pi.mul_apply]
  rw [cpow_sub _ _ h1ne, cpow_one, cpow_sub _ _ h2ne, cpow_one, hdiv2]
  field_simp [h1ne, h2ne]; ring

private theorem gauge_logDeriv_hasDerivAt (α β γ st t x : ℂ) (ht0 : t ≠ 0) (hst : st ^ 2 = t)
    (hs1 : 1 - st * Complex.exp (-x) ∈ slitPlane) (hs2 : 1 - st * Complex.exp x ∈ slitPlane) :
    HasDerivAt (fun u ↦ α + β * (st * Complex.exp (-u)) / (1 - st * Complex.exp (-u)) -
        γ * t / (st * Complex.exp (-u) - t))
      (-β * (st * Complex.exp (-x)) / (1 - st * Complex.exp (-x)) ^ 2 -
        γ * t * (st * Complex.exp (-x)) / (st * Complex.exp (-x) - t) ^ 2) x := by
  have hy : HasDerivAt (fun u : ℂ ↦ st * Complex.exp (-u)) (-(st * Complex.exp (-x))) x := by
    simpa using ((hasDerivAt_neg x).cexp.const_mul st)
  have h1y : HasDerivAt (fun u : ℂ ↦ 1 - st * Complex.exp (-u)) (st * Complex.exp (-x)) x := by
    simpa using hy.const_sub (1 : ℂ)
  have hq1 : HasDerivAt (fun u ↦ β * (st * Complex.exp (-u)) / (1 - st * Complex.exp (-u)))
      (-β * (st * Complex.exp (-x)) / (1 - st * Complex.exp (-x)) ^ 2) x := by
    convert (hy.const_mul β).fun_div h1y (slitPlane_ne_zero hs1) using 1; ring
  have hq2 : HasDerivAt (fun u ↦ γ * t / (st * Complex.exp (-u) - t))
      (γ * t * (st * Complex.exp (-x)) / (st * Complex.exp (-x) - t) ^ 2) x := by
    convert (hasDerivAt_const x (γ * t)).fun_div (hy.sub_const t)
      (sw_y_sub_t_ne_zero st t x ht0 hst (slitPlane_ne_zero hs2)) using 1; ring
  convert ((hasDerivAt_const x α).add hq1).sub hq2 using 1; ring

private theorem gauge_second_deriv (g L ψ : ℂ → ℂ) (st x L' : ℂ)
    (hg_ev : ∀ᶠ u in 𝓝 x, HasDerivAt g (L u * g u) u) (hL : HasDerivAt L L' x)
    (hψ1 : ∀ᶠ w in 𝓝 (st * Complex.exp (-x)), DifferentiableAt ℂ ψ w)
    (hψ2 : DifferentiableAt ℂ (deriv ψ) (st * Complex.exp (-x))) :
    let y : ℂ := st * Complex.exp (-x);
    let Ψ : ℂ → ℂ := fun u ↦ g u * ψ (st * Complex.exp (-u));
    HasDerivAt Ψ (g x * (L x * ψ y - y * deriv ψ y)) x ∧
      HasDerivAt (deriv Ψ) (g x * ((L' + L x ^ 2) * ψ y + (y - 2 * y * L x) * deriv ψ y +
        y ^ 2 * deriv (deriv ψ) y)) x := by
  intro y Ψ
  have hcont : Continuous (fun u : ℂ ↦ st * Complex.exp (-u)) := by fun_prop
  have hΨ_ev : ∀ᶠ u in 𝓝 x, HasDerivAt Ψ (g u * (L u * ψ (st * Complex.exp (-u)) -
      st * Complex.exp (-u) * deriv ψ (st * Complex.exp (-u)))) u := by
    filter_upwards [hg_ev, hcont.continuousAt.eventually hψ1] with u hgu hψu
    have hyu : HasDerivAt (fun v : ℂ ↦ st * Complex.exp (-v)) (-(st * Complex.exp (-u))) u := by
      simpa using ((hasDerivAt_neg u).cexp.const_mul st)
    refine (hgu.mul (hψu.hasDerivAt.comp u hyu)).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  refine ⟨hΨ_ev.self_of_nhds, ?_⟩
  have hy_at : HasDerivAt (fun v : ℂ ↦ st * Complex.exp (-v)) (-y) x := by
    simpa [y] using ((hasDerivAt_neg x).cexp.const_mul st)
  have hinner : HasDerivAt (fun u ↦ L u * ψ (st * Complex.exp (-u)) -
      st * Complex.exp (-u) * deriv ψ (st * Complex.exp (-u))) _ x :=
    (hL.mul ((hψ1.self_of_nhds).hasDerivAt.comp x hy_at)).sub
      (hy_at.mul (HasDerivAt.comp_of_eq x hψ2.hasDerivAt hy_at rfl))
  refine ((hg_ev.self_of_nhds.mul hinner).congr_of_eventuallyEq
    (hΨ_ev.mono fun u hu ↦ hu.deriv)).congr_deriv ?_
  dsimp only [y, Function.comp_apply]; ring

private theorem swShiftOp_comp (hbar c₁ c₂ : ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hf1 : DifferentiableAt ℂ f x) (hf2 : DifferentiableAt ℂ (deriv f) x) :
    swShiftOp hbar c₁ (swShiftOp hbar c₂ f) x =
      hbar ^ 2 * deriv (deriv f) x + hbar * (c₁ + c₂) * deriv f x + c₁ * c₂ * f x := by
  have hd : HasDerivAt (swShiftOp hbar c₂ f) (hbar * deriv (deriv f) x + c₂ * deriv f x) x := by
    rw [show swShiftOp hbar c₂ f = fun u ↦ hbar * deriv f u + c₂ * f u from
      funext (swShiftOp_apply hbar c₂ f)]
    exact (hf2.hasDerivAt.const_mul hbar).add (hf1.hasDerivAt.const_mul c₂)
  rw [swShiftOp_apply, swShiftOp_apply, hd.deriv]
  ring

private theorem sw_ode_alg_identity (M₁ M₂ M₃ M₄ t hbar lam y g v dv ddv : ℂ)
    (ht1 : t ≠ 1) (hhbar : hbar ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyt : y ≠ t) :
    let α : ℂ := (1 / 2 : ℂ) * (1 - t * (M₁ + M₂ + M₃ + M₄) / ((t - 1) * hbar));
    let β : ℂ := (1 / 2 : ℂ) * ((t * (M₁ + M₂) + M₃ + M₄) / (hbar - t * hbar) - 1);
    let γ : ℂ := (M₁ + M₂ + t * (M₃ + M₄ - hbar) + hbar) / (2 * (t - 1) * hbar);
    let L : ℂ := α + β * y / (1 - y) - γ * t / (y - t);
    let L' : ℂ := -β * y / (1 - y) ^ 2 - γ * t * y / (y - t) ^ 2;
    let d1 : ℂ := g * (L * v - y * dv);
    let d2 : ℂ := g * ((L' + L ^ 2) * v + (y - 2 * y * L) * dv + y ^ 2 * ddv);
    -(1 + t) * hbar ^ 2 * d2 + (t / y) * (hbar ^ 2 * d2 + hbar * (M₁ + M₂ + hbar) * d1 +
        (M₁ + hbar / 2) * (M₂ + hbar / 2) * (g * v)) +
      y * (hbar ^ 2 * d2 + hbar * (M₃ + M₄ - hbar) * d1 +
        (M₃ - hbar / 2) * (M₄ - hbar / 2) * (g * v)) - (1 - t) * lam ^ 2 * (g * v) =
      g * (hbar ^ 2 * y * (y - 1) * (y - t) *
        (ddv + swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y * v)) := by
  intro α β γ L L' d1 d2
  have ht_sub_1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hy_sub_1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hy_sub_t : y - t ≠ 0 := sub_ne_zero.mpr hyt
  have hhbar_t : hbar - t * hbar ≠ 0 := by
    rw [show hbar - t * hbar = -(t - 1) * hbar by ring]
    exact mul_ne_zero (neg_ne_zero.mpr ht_sub_1) hhbar
  have hL_simp : L = (hbar * (y - 1) * (y - t) - t * (M₁ + M₂ + hbar) -
      y ^ 2 * (M₃ + M₄ - hbar)) / (2 * hbar * (y - 1) * (y - t)) := by
    simp only [L, α, β, γ]; field_simp [ht_sub_1, hhbar, hhbar_t, h1y, hy_sub_1, hy_sub_t]; ring
  have hL'_simp : L' = -y * (-2 * y * (M₃ + M₄ - hbar) * (y - 1) * (y - t) +
      (t * (M₁ + M₂ + hbar) + y ^ 2 * (M₃ + M₄ - hbar)) * (2 * y - t - 1)) /
      (2 * hbar * (y - 1) ^ 2 * (y - t) ^ 2) := by
    simp only [L', β, γ]; field_simp [ht_sub_1, hhbar, hhbar_t, h1y, hy_sub_1, hy_sub_t]; ring
  dsimp only [d2, d1]
  rw [hL_simp, hL'_simp, swQuantumODEPotential_apply, swQuantumODENum_apply,
    swQuantumODEDenom_apply, show t - (t + 1) * y + y ^ 2 = (y - 1) * (y - t) by ring]
  field_simp [hhbar, hy0, hy_sub_1, hy_sub_t]; ring

/-- Gauge-transformation equivalence between `IsSWQuantumCurveSolution` for
`Ψ(x) = swGaugeFactor ... x * ψ(√t e^{-x})` and `IsSWQuantumODESolution` for `ψ(√t e^{-x})`. -/
theorem isSWQuantumCurveSolution_iff_isSWQuantumODESolution
    (M₁ M₂ M₃ M₄ st t hbar lam x : ℂ) (ψ : ℂ → ℂ)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hhbar : hbar ≠ 0) (hst : st ^ 2 = t)
    (hs1 : 1 - st * Complex.exp (-x) ∈ slitPlane) (hs2 : 1 - st * Complex.exp x ∈ slitPlane)
    (hψ1 : ∀ᶠ w in 𝓝 (st * Complex.exp (-x)), DifferentiableAt ℂ ψ w)
    (hψ2 : DifferentiableAt ℂ (deriv ψ) (st * Complex.exp (-x))) :
    IsSWQuantumCurveSolution M₁ M₂ M₃ M₄ st t hbar lam
      (fun u ↦ swGaugeFactor M₁ M₂ M₃ M₄ st t hbar u * ψ (st * Complex.exp (-u))) x ↔
      IsSWQuantumODESolution M₁ M₂ M₃ M₄ t hbar lam ψ (st * Complex.exp (-x)) := by
  set α : ℂ := (1 / 2 : ℂ) * (1 - t * (M₁ + M₂ + M₃ + M₄) / ((t - 1) * hbar))
  set β : ℂ := (1 / 2 : ℂ) * ((t * (M₁ + M₂) + M₃ + M₄) / (hbar - t * hbar) - 1)
  set γ : ℂ := (M₁ + M₂ + t * (M₃ + M₄ - hbar) + hbar) / (2 * (t - 1) * hbar)
  set g : ℂ → ℂ := swGaugeFactor M₁ M₂ M₃ M₄ st t hbar
  set L : ℂ → ℂ := fun u ↦ α + β * (st * Complex.exp (-u)) / (1 - st * Complex.exp (-u)) -
    γ * t / (st * Complex.exp (-u) - t)
  set Ψ : ℂ → ℂ := fun u ↦ g u * ψ (st * Complex.exp (-u))
  set y : ℂ := st * Complex.exp (-x)
  have hy_ne : y ≠ 0 := mul_ne_zero (fun h0 ↦ ht0 (by rw [← hst, h0, zero_pow (by norm_num)]))
    (Complex.exp_ne_zero _)
  have hy1_ne : y - 1 ≠ 0 := fun h ↦ slitPlane_ne_zero hs1 (by linear_combination -h)
  have hyt_ne : y - t ≠ 0 := sw_y_sub_t_ne_zero st t x ht0 hst (slitPlane_ne_zero hs2)
  have hg_ev : ∀ᶠ u in 𝓝 x, HasDerivAt g (L u * g u) u := by
    have h1 : ∀ᶠ u in 𝓝 x, 1 - st * Complex.exp (-u) ∈ slitPlane :=
      (by fun_prop : Continuous fun u : ℂ ↦ 1 - st * Complex.exp (-u)).continuousAt.eventually
        (isOpen_slitPlane.eventually_mem hs1)
    have h2 : ∀ᶠ u in 𝓝 x, 1 - st * Complex.exp u ∈ slitPlane :=
      (by fun_prop : Continuous fun u : ℂ ↦ 1 - st * Complex.exp u).continuousAt.eventually
        (isOpen_slitPlane.eventually_mem hs2)
    filter_upwards [h1, h2] with u hu1 hu2
    have hfun : (fun v ↦ Complex.exp (α * v) * (1 - st * Complex.exp (-v)) ^ β *
        (1 - st * Complex.exp v) ^ γ) = g := by ext v; simp [g, swGaugeFactor_apply, α, β, γ]
    have hd := gauge_prod_hasDerivAt α β γ st t u ht0 hst hu1 hu2
    rwa [hfun] at hd
  obtain ⟨hΨ_at, hdΨ_at⟩ := gauge_second_deriv g L ψ st x _ hg_ev
    (gauge_logDeriv_hasDerivAt α β γ st t x ht0 hst hs1 hs2) hψ1 hψ2
  have hstexp : st * Complex.exp x = t / y := by
    have hexp : Complex.exp x * Complex.exp (-x) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [eq_div_iff hy_ne, ← hst]
    calc st * Complex.exp x * y
      _ = st ^ 2 * (Complex.exp x * Complex.exp (-x)) := by dsimp only [y]; ring
      _ = st ^ 2 := by rw [hexp, mul_one]
  have hg_ne : g x ≠ 0 := by
    rw [show g x = swGaugeFactor M₁ M₂ M₃ M₄ st t hbar x from rfl, swGaugeFactor_apply]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs1))))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs2)))
  have halg := sw_ode_alg_identity M₁ M₂ M₃ M₄ t hbar lam y (g x) (ψ y) (deriv ψ y)
    (deriv (deriv ψ) y) ht1 hhbar hy_ne (sub_ne_zero.mp hy1_ne) (sub_ne_zero.mp hyt_ne)
  rw [isSWQuantumCurveSolution_iff, isSWQuantumODESolution_iff]
  change -(1 + t) * hbar ^ 2 * deriv (deriv Ψ) x + st * Complex.exp x *
      swShiftOp hbar (M₁ + hbar / 2) (swShiftOp hbar (M₂ + hbar / 2) Ψ) x +
      st * Complex.exp (-x) *
      swShiftOp hbar (M₃ - hbar / 2) (swShiftOp hbar (M₄ - hbar / 2) Ψ) x =
      (1 - t) * lam ^ 2 * Ψ x ↔ _
  rw [swShiftOp_comp hbar _ _ Ψ x hΨ_at.differentiableAt hdΨ_at.differentiableAt,
    swShiftOp_comp hbar _ _ Ψ x hΨ_at.differentiableAt hdΨ_at.differentiableAt,
    hΨ_at.deriv, hdΨ_at.deriv, hstexp, ← sub_eq_zero,
    show M₁ + hbar / 2 + (M₂ + hbar / 2) = M₁ + M₂ + hbar by ring,
    show M₃ - hbar / 2 + (M₄ - hbar / 2) = M₃ + M₄ - hbar by ring]
  dsimp only [Ψ]
  rw [show -(1 + t) * hbar ^ 2 * _ + t / y * _ + y * _ - (1 - t) * lam ^ 2 * (g x * ψ y) =
      g x * (hbar ^ 2 * y * (y - 1) * (y - t) *
        (deriv (deriv ψ) y + swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y * ψ y)) from halg,
    mul_eq_zero, mul_eq_zero]
  simp [hg_ne, mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hhbar) hy_ne) hy1_ne) hyt_ne]

/-- Square of `a_0 = (M_1 - M_2) / (2 ℏ)` in the quantum Seiberg-Witten dictionary. -/
noncomputable def swHeunA0Sq (M₁ M₂ hbar : ℂ) : ℂ := (M₁ - M₂) ^ 2 / (4 * hbar ^ 2)
theorem swHeunA0Sq_def : swHeunA0Sq = fun M₁ M₂ hbar ↦ (M₁ - M₂) ^ 2 / (4 * hbar ^ 2) := by rfl
@[simp] theorem swHeunA0Sq_apply (M₁ M₂ hbar : ℂ) :
    swHeunA0Sq M₁ M₂ hbar = (M₁ - M₂) ^ 2 / (4 * hbar ^ 2) := by rfl

/-- Square of `a_1` in the quantum Seiberg-Witten dictionary. -/
noncomputable def swHeunA1Sq (M₁ M₂ M₃ M₄ t hbar : ℂ) : ℂ :=
  (t * (M₁ + M₂) + M₃ + M₄) ^ 2 / (4 * (t - 1) ^ 2 * hbar ^ 2)
theorem swHeunA1Sq_def : swHeunA1Sq = fun M₁ M₂ M₃ M₄ t hbar ↦
    (t * (M₁ + M₂) + M₃ + M₄) ^ 2 / (4 * (t - 1) ^ 2 * hbar ^ 2) := by rfl
@[simp] theorem swHeunA1Sq_apply (M₁ M₂ M₃ M₄ t hbar : ℂ) :
    swHeunA1Sq M₁ M₂ M₃ M₄ t hbar =
      (t * (M₁ + M₂) + M₃ + M₄) ^ 2 / (4 * (t - 1) ^ 2 * hbar ^ 2) := by rfl

/-- Square of `a_t` in the quantum Seiberg-Witten dictionary. -/
noncomputable def swHeunAtSq (M₁ M₂ M₃ M₄ t hbar : ℂ) : ℂ :=
  (M₁ + M₂ + t * (M₃ + M₄)) ^ 2 / (4 * (t - 1) ^ 2 * hbar ^ 2)
theorem swHeunAtSq_def : swHeunAtSq = fun M₁ M₂ M₃ M₄ t hbar ↦
    (M₁ + M₂ + t * (M₃ + M₄)) ^ 2 / (4 * (t - 1) ^ 2 * hbar ^ 2) := by rfl
@[simp] theorem swHeunAtSq_apply (M₁ M₂ M₃ M₄ t hbar : ℂ) :
    swHeunAtSq M₁ M₂ M₃ M₄ t hbar =
      (M₁ + M₂ + t * (M₃ + M₄)) ^ 2 / (4 * (t - 1) ^ 2 * hbar ^ 2) := by rfl

/-- Square of `a_∞ = (M_3 - M_4) / (2 ℏ)` in the quantum Seiberg-Witten dictionary. -/
noncomputable def swHeunAInfSq (M₃ M₄ hbar : ℂ) : ℂ := (M₃ - M₄) ^ 2 / (4 * hbar ^ 2)
theorem swHeunAInfSq_def :
    swHeunAInfSq = fun M₃ M₄ hbar ↦ (M₃ - M₄) ^ 2 / (4 * hbar ^ 2) := by rfl
@[simp] theorem swHeunAInfSq_apply (M₃ M₄ hbar : ℂ) :
    swHeunAInfSq M₃ M₄ hbar = (M₃ - M₄) ^ 2 / (4 * hbar ^ 2) := by rfl

/-- Heun accessory parameter `c` in the quantum Seiberg-Witten mass dictionary. -/
noncomputable def swHeunC (M₁ M₂ M₃ M₄ t hbar lam : ℂ) : ℂ :=
  (1 / (4 * (t - 1) ^ 3 * hbar ^ 2)) * (M₁ ^ 2 * (4 * t - 2) + 4 * M₁ * t ^ 2 * (M₂ + M₃ + M₄) +
    M₂ ^ 2 * (4 * t - 2) + 4 * M₂ * t ^ 2 * (M₃ + M₄) + 4 * lam ^ 2 * (t - 1) ^ 3 +
    2 * t * (2 * M₃ * M₄ * t ^ 2 + t * (M₃ - M₄) ^ 2 + 2 * M₃ * M₄) - (t - 1) ^ 3 * hbar ^ 2)
theorem swHeunC_def : swHeunC = fun M₁ M₂ M₃ M₄ t hbar lam ↦
    (1 / (4 * (t - 1) ^ 3 * hbar ^ 2)) * (M₁ ^ 2 * (4 * t - 2) + 4 * M₁ * t ^ 2 * (M₂ + M₃ + M₄) +
      M₂ ^ 2 * (4 * t - 2) + 4 * M₂ * t ^ 2 * (M₃ + M₄) + 4 * lam ^ 2 * (t - 1) ^ 3 +
      2 * t * (2 * M₃ * M₄ * t ^ 2 + t * (M₃ - M₄) ^ 2 + 2 * M₃ * M₄) -
      (t - 1) ^ 3 * hbar ^ 2) := by
  rfl
@[simp] theorem swHeunC_apply (M₁ M₂ M₃ M₄ t hbar lam : ℂ) : swHeunC M₁ M₂ M₃ M₄ t hbar lam =
    (1 / (4 * (t - 1) ^ 3 * hbar ^ 2)) * (M₁ ^ 2 * (4 * t - 2) + 4 * M₁ * t ^ 2 * (M₂ + M₃ + M₄) +
      M₂ ^ 2 * (4 * t - 2) + 4 * M₂ * t ^ 2 * (M₃ + M₄) + 4 * lam ^ 2 * (t - 1) ^ 3 +
      2 * t * (2 * M₃ * M₄ * t ^ 2 + t * (M₃ - M₄) ^ 2 + 2 * M₃ * M₄) -
      (t - 1) ^ 3 * hbar ^ 2) := by
  rfl

/-- Exact equality between `heunNormalPotential` under the quantum Seiberg-Witten dictionary
and `swQuantumODEPotential`. -/
theorem heunNormalPotential_sw_eq (M₁ M₂ M₃ M₄ a₀ a₁ aₜ aInf t hbar lam y : ℂ)
    (ht1 : t ≠ 1) (hhbar : hbar ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyt : y ≠ t)
    (ha0 : a₀ ^ 2 = swHeunA0Sq M₁ M₂ hbar) (ha1 : a₁ ^ 2 = swHeunA1Sq M₁ M₂ M₃ M₄ t hbar)
    (hat : aₜ ^ 2 = swHeunAtSq M₁ M₂ M₃ M₄ t hbar) (haInf : aInf ^ 2 = swHeunAInfSq M₃ M₄ hbar) :
    heunNormalPotential a₀ a₁ aₜ aInf t (swHeunC M₁ M₂ M₃ M₄ t hbar lam) y =
      swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y := by
  have ht_sub_1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hy_sub_1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hy_sub_t : y - t ≠ 0 := sub_ne_zero.mpr hyt
  apply mul_right_cancel₀ (b := (4 * (t - 1) ^ 3 * hbar ^ 2 * y ^ 2 * (y - 1) ^ 2 * (y - t) ^ 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 3 ht_sub_1)) (pow_ne_zero 2 hhbar)) (pow_ne_zero 2 hy0))
      (pow_ne_zero 2 hy_sub_1)) (pow_ne_zero 2 hy_sub_t))
  rw [heunNormalPotential_apply, ha0, ha1, hat, haInf]
  simp only [swHeunA0Sq_apply, swHeunA1Sq_apply, swHeunAtSq_apply, swHeunAInfSq_apply,
    swHeunC_apply, swQuantumODEPotential_apply, swQuantumODENum_apply, swQuantumODEDenom_apply,
    show t - (t + 1) * y + y ^ 2 = (y - 1) * (y - t) by ring]
  field_simp [ht_sub_1, hhbar, hy0, hy_sub_1, hy_sub_t]; ring

/-- Pointwise equivalence between `IsSWQuantumODESolution` and `IsHeunNormalSolution` under the
quantum Seiberg-Witten dictionary. -/
theorem isSWQuantumODESolution_iff_isHeunNormalSolution
    (M₁ M₂ M₃ M₄ a₀ a₁ aₜ aInf t hbar lam y : ℂ) (ψ : ℂ → ℂ)
    (ht1 : t ≠ 1) (hhbar : hbar ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyt : y ≠ t)
    (ha0 : a₀ ^ 2 = swHeunA0Sq M₁ M₂ hbar) (ha1 : a₁ ^ 2 = swHeunA1Sq M₁ M₂ M₃ M₄ t hbar)
    (hat : aₜ ^ 2 = swHeunAtSq M₁ M₂ M₃ M₄ t hbar) (haInf : aInf ^ 2 = swHeunAInfSq M₃ M₄ hbar) :
    IsSWQuantumODESolution M₁ M₂ M₃ M₄ t hbar lam ψ y ↔
      IsHeunNormalSolution a₀ a₁ aₜ aInf t (swHeunC M₁ M₂ M₃ M₄ t hbar lam) ψ y := by
  rw [isSWQuantumODESolution_iff, isHeunNormalSolution_iff,
    heunNormalPotential_sw_eq M₁ M₂ M₃ M₄ a₀ a₁ aₜ aInf t hbar lam y
      ht1 hhbar hy0 hy1 hyt ha0 ha1 hat haInf]

/-- Heun accessory parameter `c` in terms of the fundamental masses `m_1, ..., m_4` at `ℏ = 1`. -/
noncomputable def swMassHeunC (m₁ m₂ m₃ m₄ t lam : ℂ) : ℂ :=
  (1 / (4 * (t ^ 2 - 1))) * (-4 * lam ^ 2 + m₁ ^ 2 * (t ^ 2 - 2) +
    2 * m₁ * t * (m₂ * (t + 2) + m₃ + m₄) + m₂ ^ 2 * (t ^ 2 - 2) + 2 * m₂ * t * (m₃ + m₄) -
    m₃ ^ 2 * t ^ 2 + 2 * m₃ * m₄ * t ^ 2 + 4 * m₃ * m₄ * t - m₄ ^ 2 * t ^ 2 +
    4 * lam ^ 2 * t ^ 2 - t ^ 2 + 1)
theorem swMassHeunC_def : swMassHeunC = fun m₁ m₂ m₃ m₄ t lam ↦
    (1 / (4 * (t ^ 2 - 1))) * (-4 * lam ^ 2 + m₁ ^ 2 * (t ^ 2 - 2) +
      2 * m₁ * t * (m₂ * (t + 2) + m₃ + m₄) + m₂ ^ 2 * (t ^ 2 - 2) + 2 * m₂ * t * (m₃ + m₄) -
      m₃ ^ 2 * t ^ 2 + 2 * m₃ * m₄ * t ^ 2 + 4 * m₃ * m₄ * t - m₄ ^ 2 * t ^ 2 +
      4 * lam ^ 2 * t ^ 2 - t ^ 2 + 1) := by rfl
@[simp] theorem swMassHeunC_apply (m₁ m₂ m₃ m₄ t lam : ℂ) : swMassHeunC m₁ m₂ m₃ m₄ t lam =
    (1 / (4 * (t ^ 2 - 1))) * (-4 * lam ^ 2 + m₁ ^ 2 * (t ^ 2 - 2) +
      2 * m₁ * t * (m₂ * (t + 2) + m₃ + m₄) + m₂ ^ 2 * (t ^ 2 - 2) + 2 * m₂ * t * (m₃ + m₄) -
      m₃ ^ 2 * t ^ 2 + 2 * m₃ * m₄ * t ^ 2 + 4 * m₃ * m₄ * t - m₄ ^ 2 * t ^ 2 +
      4 * lam ^ 2 * t ^ 2 - t ^ 2 + 1) := by rfl

/-- Substitution of shifted masses at `ℏ = 1` recovers `a_0^2 = (m_1 - m_2)^2 / 4`. -/
theorem swHeunA0Sq_shiftedMass (m : Fin 4 → ℂ) (t : ℂ) :
    swHeunA0Sq (swShiftedMass m t 0) (swShiftedMass m t 1) 1 = (m 0 - m 1) ^ 2 / 4 := by
  simp only [swHeunA0Sq_apply, swShiftedMass_apply]; ring

/-- Substitution of shifted masses at `ℏ = 1` recovers `a_1^2 = (m_3 + m_4)^2 / 4`. -/
theorem swHeunA1Sq_shiftedMass (m : Fin 4 → ℂ) (t : ℂ) (ht1 : t ≠ 1) (htp1 : t + 1 ≠ 0) :
    swHeunA1Sq (swShiftedMass m t 0) (swShiftedMass m t 1)
      (swShiftedMass m t 2) (swShiftedMass m t 3) t 1 = (m 2 + m 3) ^ 2 / 4 := by
  simp only [swHeunA1Sq_apply, swShiftedMass_apply, Fin.sum_univ_four]
  field_simp [sub_ne_zero.mpr ht1, htp1]; ring

/-- Substitution of shifted masses at `ℏ = 1` recovers `a_t^2 = (m_1 + m_2)^2 / 4`. -/
theorem swHeunAtSq_shiftedMass (m : Fin 4 → ℂ) (t : ℂ) (ht1 : t ≠ 1) (htp1 : t + 1 ≠ 0) :
    swHeunAtSq (swShiftedMass m t 0) (swShiftedMass m t 1)
      (swShiftedMass m t 2) (swShiftedMass m t 3) t 1 = (m 0 + m 1) ^ 2 / 4 := by
  simp only [swHeunAtSq_apply, swShiftedMass_apply, Fin.sum_univ_four]
  field_simp [sub_ne_zero.mpr ht1, htp1]; ring

/-- Substitution of shifted masses at `ℏ = 1` recovers `a_∞^2 = (m_3 - m_4)^2 / 4`. -/
theorem swHeunAInfSq_shiftedMass (m : Fin 4 → ℂ) (t : ℂ) :
    swHeunAInfSq (swShiftedMass m t 2) (swShiftedMass m t 3) 1 = (m 2 - m 3) ^ 2 / 4 := by
  simp only [swHeunAInfSq_apply, swShiftedMass_apply]; ring

/-- Substitution of shifted masses at `ℏ = 1` recovers `swMassHeunC`. -/
theorem swHeunC_shiftedMass (m : Fin 4 → ℂ) (t lam : ℂ) (ht1 : t ≠ 1) (htp1 : t + 1 ≠ 0) :
    swHeunC (swShiftedMass m t 0) (swShiftedMass m t 1)
      (swShiftedMass m t 2) (swShiftedMass m t 3) t 1 lam =
      swMassHeunC (m 0) (m 1) (m 2) (m 3) t lam := by
  have ht_sub_1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have ht2 : t ^ 2 - 1 ≠ 0 := by
    rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]; exact mul_ne_zero ht_sub_1 htp1
  simp only [swHeunC_apply, swMassHeunC_apply, swShiftedMass_apply, Fin.sum_univ_four]
  field_simp [ht_sub_1, htp1, ht2]; ring

/-- Classical `N_f = 4` Seiberg-Witten quartic curve polynomial in `y`. -/
noncomputable def swClassicalCurvePoly (M₁ M₂ M₃ M₄ t lam y : ℂ) : ℂ :=
  (M₃ - M₄) ^ 2 * y ^ 4 + (4 * M₃ * M₄ * (t + 1) - 4 * lam ^ 2 * (t - 1)) * y ^ 3 +
    4 * t * (M₁ * M₂ * (t + 1) - lam ^ 2 * (t - 1)) * y + t ^ 2 * (M₁ - M₂) ^ 2 +
    (2 * M₁ * t * (-2 * M₂ + M₃ + M₄) + 2 * M₂ * t * (M₃ + M₄) -
      4 * M₃ * M₄ * t + 4 * lam ^ 2 * (t ^ 2 - 1)) * y ^ 2
theorem swClassicalCurvePoly_def : swClassicalCurvePoly = fun M₁ M₂ M₃ M₄ t lam y ↦
    (M₃ - M₄) ^ 2 * y ^ 4 + (4 * M₃ * M₄ * (t + 1) - 4 * lam ^ 2 * (t - 1)) * y ^ 3 +
      4 * t * (M₁ * M₂ * (t + 1) - lam ^ 2 * (t - 1)) * y + t ^ 2 * (M₁ - M₂) ^ 2 +
      (2 * M₁ * t * (-2 * M₂ + M₃ + M₄) + 2 * M₂ * t * (M₃ + M₄) -
        4 * M₃ * M₄ * t + 4 * lam ^ 2 * (t ^ 2 - 1)) * y ^ 2 := by rfl
@[simp] theorem swClassicalCurvePoly_apply (M₁ M₂ M₃ M₄ t lam y : ℂ) :
    swClassicalCurvePoly M₁ M₂ M₃ M₄ t lam y =
      (M₃ - M₄) ^ 2 * y ^ 4 + (4 * M₃ * M₄ * (t + 1) - 4 * lam ^ 2 * (t - 1)) * y ^ 3 +
        4 * t * (M₁ * M₂ * (t + 1) - lam ^ 2 * (t - 1)) * y + t ^ 2 * (M₁ - M₂) ^ 2 +
        (2 * M₁ * t * (-2 * M₂ + M₃ + M₄) + 2 * M₂ * t * (M₃ + M₄) -
          4 * M₃ * M₄ * t + 4 * lam ^ 2 * (t ^ 2 - 1)) * y ^ 2 := by rfl

/-- Classical limit `ℏ → 0`: away from `y ∈ {0, 1, t}`, `ℏ^2 * swQuantumODEPotential ... y`
converges along `𝓝[≠] 0` to `swClassicalCurvePoly ... / (-4 * y^2 * (t - (t + 1)*y + y^2)^2)`. -/
theorem swQuantumODEPotential_tendsto_classical (M₁ M₂ M₃ M₄ t lam y : ℂ)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyt : y ≠ t) :
    Tendsto (fun hbar : ℂ ↦ hbar ^ 2 * swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (swClassicalCurvePoly M₁ M₂ M₃ M₄ t lam y /
        (-4 * y ^ 2 * (t - (t + 1) * y + y ^ 2) ^ 2))) := by
  have hden_poly : t - (t + 1) * y + y ^ 2 ≠ 0 := by
    rw [show t - (t + 1) * y + y ^ 2 = (y - 1) * (y - t) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hy1) (sub_ne_zero.mpr hyt)
  have hden : -4 * y ^ 2 * (t - (t + 1) * y + y ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)) (pow_ne_zero 2 hden_poly)
  have h0_eq : -swQuantumODENum M₁ M₂ M₃ M₄ t 0 lam y / swQuantumODEDenom t y =
      swClassicalCurvePoly M₁ M₂ M₃ M₄ t lam y /
        (-4 * y ^ 2 * (t - (t + 1) * y + y ^ 2) ^ 2) := by
    simp only [swQuantumODENum_apply, swQuantumODEDenom_apply, swClassicalCurvePoly_apply]
    field_simp [hden]; ring
  have hlim_fn : Continuous (fun hbar : ℂ ↦
      -swQuantumODENum M₁ M₂ M₃ M₄ t hbar lam y / swQuantumODEDenom t y) := by
    simp only [swQuantumODENum_apply]; fun_prop
  refine (h0_eq ▸ hlim_fn.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with hbar hbar_mem
  have hbar_ne : hbar ≠ 0 := hbar_mem
  rw [swQuantumODEPotential_apply, ← mul_div_assoc]
  exact (mul_div_mul_left (-swQuantumODENum M₁ M₂ M₃ M₄ t hbar lam y) (swQuantumODEDenom t y)
    (pow_ne_zero 2 hbar_ne)).symm

end

end Papers.arxiv_2606_12529
