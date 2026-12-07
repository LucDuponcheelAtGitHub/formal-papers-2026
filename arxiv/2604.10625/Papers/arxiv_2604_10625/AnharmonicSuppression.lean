module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Symplectic Constraints in
   Quantum Reaction Dynamics: Squeezed-State Suppression and Candidate Width Scales",
   arXiv:2604.10625 (v1), https://arxiv.org/abs/2604.10625. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2604_10625.QuadraticBaseline
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Moyal Dynamics, Truncated Anharmonic QNF, and Starvation Suppression

This module formalizes Sections 2, 4.2, and 5 (anharmonic QNF diagnostics and relative squeeze
suppression) of Stephen Wiggins, "Symplectic Constraints in Quantum Reaction Dynamics:
Squeezed-State Suppression and Candidate Width Scales" (`arXiv:2604.10625v2`).

## Main declarations

* `Papers.arxiv_2604_10625.symplecticBidiff`, `Papers.arxiv_2604_10625.moyalBracket`:
  symplectic bidifferential powers `Λ^n(H, W)` and the Moyal sine bracket `{H, W}_M`, connected
  to `TauCeti.stdSymplecticForm.poissonBracket` on quadratic Hamiltonians such as `ω₂ * J₂`.
* `Papers.arxiv_2604_10625.qnfWeylSymbol`, `Papers.arxiv_2604_10625.anharmonicQNF`: general
  `N`th-order quantum normal form (QNF) Weyl symbol and the truncated two-degree-of-freedom
  anharmonic specialization.
* `Papers.arxiv_2604_10625.anharmonicReactiveEnergy`,
  `Papers.arxiv_2604_10625.integral_prod_anharmonicQNF`,
  `Papers.arxiv_2604_10625.integral_prod_anharmonicQNF_eq_iff`: exact product-state Wigner
  integration over `μ_react.prod (squeezedWignerMeasure ħ s)`, deriving the closed-form effective
  reactive energy `⟨H_react⟩_s` from `⟨H_W⟩_s = E`.
* `Papers.arxiv_2604_10625.starveThreshold`: zero-point starvation threshold `s_starve` where
  `⟨H_react⟩_s` crosses `0`, together with strict anti-monotonicity and asymptotic `atBot` decay.
* `Papers.arxiv_2604_10625.qnfTransmission`, `Papers.arxiv_2604_10625.relSuppressionQNF`: QNF
  Kemble transmission diagnostic and relative squeeze suppression metric `S_QNF(E, s)`, with
  positivity, `< 1` bounds, strict anti-monotonicity, and exponential decay to `0`, plus concrete
  non-degenerate parameter witnesses.

## Source correspondence

Compiled source: `QM_symplectic_camel_Arxiv_resubmission.tex`
(`arXiv:2604.10625v2`):
* `\label{eq:Moyal}` (L208--L220): `symplecticBidiff`, `moyalTerm`, `moyalBracket`,
  `symplecticBidiff_one_eq_poissonBracket`, `moyalBracket_bathAction`.
* `\label{eq:QNF_symbol}` (L232--L239): `qnfWeylSymbol`, `qnfWeylSymbol_twoDof_orderTwo`.
* `\label{eq:HW}`, `\label{eq:H_react_exact}` (L459--L519): `anharmonicQNF`,
  `integrable_anharmonicQNF_prod`, `integral_prod_bathAction`, `integral_prod_anharmonicQNF`,
  `anharmonicReactiveEnergy`, `integral_prod_anharmonicQNF_eq_iff`,
  `exists_productState_anharmonicQNF_eq`.
* Fig. 1 / `\label{fig:blockade}` (L528--L558): `anharmonicReactiveEnergy_strictAntiOn`,
  `starveThreshold`, `anharmonicReactiveEnergy_starveThreshold`,
  `anharmonicReactiveEnergy_pos_iff`, `tendsto_anharmonicReactiveEnergy_atTop`.
* `\label{eq:T_QNF}`, Fig. 2 / `\label{fig:suppression}` (L588--L624): `qnfTransmission`,
  `relSuppressionQNF`, `qnfTransmission_strictAntiOn`, `relSuppressionQNF_strictAntiOn`,
  `tendsto_qnfTransmission_atTop`, `tendsto_relSuppressionQNF_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Nat

namespace Papers.arxiv_2604_10625

/-! ### 1. Moyal Bracket and Canonical Symplectic Poisson Bracket -/

section MoyalBracket

/-- Partial derivative with respect to position coordinate `q` on `ℝ × ℝ`. -/
def partialQ (f : (ℝ × ℝ) → ℝ) (q p : ℝ) : ℝ := deriv (fun q' ↦ f (q', p)) q

/-- Partial derivative with respect to momentum coordinate `p` on `ℝ × ℝ`. -/
def partialP (f : (ℝ × ℝ) → ℝ) (q p : ℝ) : ℝ := deriv (fun p' ↦ f (q, p')) p

/-- Mixed iterated partial derivative `∂_q^k ∂_p^l f(q, p)`. -/
def partialQPIter (k l : ℕ) (f : (ℝ × ℝ) → ℝ) (q p : ℝ) : ℝ :=
  iteratedDeriv k (fun q' ↦ iteratedDeriv l (fun p' ↦ f (q', p')) p) q

/-- Order-`n` symplectic bidifferential operator
`Λ^n(H, W) = ∑_{j=0}^n (-1)^j * C(n, j) * (∂_q^{n-j} ∂_p^j H) * (∂_p^{n-j} ∂_q^j W)`. -/
def symplecticBidiff (n : ℕ) (H W : (ℝ × ℝ) → ℝ) (q p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ j * (n.choose j : ℝ) *
      partialQPIter (n - j) j H q p * partialQPIter j (n - j) W q p

/-- `k`th odd-order term of the Moyal sine bracket `{H, W}_M`. -/
def moyalTerm (ħ : ℝ) (H W : (ℝ × ℝ) → ℝ) (q p : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((2 * k + 1)! : ℝ) * (ħ / 2) ^ (2 * k) *
    symplecticBidiff (2 * k + 1) H W q p

/-- Moyal bracket `{H, W}_M = (2 / ħ) H sin((ħ / 2) Λ) W` on two-dimensional phase space. -/
def moyalBracket (ħ : ℝ) (H W : (ℝ × ℝ) → ℝ) (q p : ℝ) : ℝ :=
  ∑' k : ℕ, moyalTerm ħ H W q p k

theorem partialQ_def (f : (ℝ × ℝ) → ℝ) (q p : ℝ) :
    partialQ f q p = deriv (fun q' ↦ f (q', p)) q := by
  rw [partialQ]

theorem partialP_def (f : (ℝ × ℝ) → ℝ) (q p : ℝ) :
    partialP f q p = deriv (fun p' ↦ f (q, p')) p := by
  rw [partialP]

theorem partialQPIter_def (k l : ℕ) (f : (ℝ × ℝ) → ℝ) (q p : ℝ) :
    partialQPIter k l f q p =
      iteratedDeriv k (fun q' ↦ iteratedDeriv l (fun p' ↦ f (q', p')) p) q := by
  rw [partialQPIter]

theorem symplecticBidiff_def (n : ℕ) (H W : (ℝ × ℝ) → ℝ) (q p : ℝ) :
    symplecticBidiff n H W q p =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * (n.choose j : ℝ) *
          partialQPIter (n - j) j H q p * partialQPIter j (n - j) W q p := by
  rw [symplecticBidiff]

theorem moyalTerm_def (ħ : ℝ) (H W : (ℝ × ℝ) → ℝ) (q p : ℝ) (k : ℕ) :
    moyalTerm ħ H W q p k =
      (-1 : ℝ) ^ k / ((2 * k + 1)! : ℝ) * (ħ / 2) ^ (2 * k) *
        symplecticBidiff (2 * k + 1) H W q p := by
  rw [moyalTerm]

theorem moyalBracket_def (ħ : ℝ) (H W : (ℝ × ℝ) → ℝ) (q p : ℝ) :
    moyalBracket ħ H W q p = ∑' k : ℕ, moyalTerm ħ H W q p k := by
  rw [moyalBracket]

@[simp]
theorem partialQPIter_one_zero (f : (ℝ × ℝ) → ℝ) (q p : ℝ) :
    partialQPIter 1 0 f q p = partialQ f q p := by
  simp [partialQPIter_def, partialQ_def, iteratedDeriv_one, iteratedDeriv_zero]

@[simp]
theorem partialQPIter_zero_one (f : (ℝ × ℝ) → ℝ) (q p : ℝ) :
    partialQPIter 0 1 f q p = partialP f q p := by
  simp [partialQPIter_def, partialP_def, iteratedDeriv_one, iteratedDeriv_zero]

@[simp]
theorem symplecticBidiff_one (H W : (ℝ × ℝ) → ℝ) (q p : ℝ) :
    symplecticBidiff 1 H W q p =
      partialQ H q p * partialP W q p - partialP H q p * partialQ W q p := by
  rw [symplecticBidiff_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg]

/-- For `ħ ≠ 0`, `moyalTerm` equals the explicit `(2 / ħ) * ((-1)^k / (2k+1)!) * (ħ / 2)^{2k+1}`
expansion of `(2 / ħ) H sin((ħ / 2) Λ) W`. -/
theorem moyalTerm_eq_sine_form {ħ : ℝ} (hħ : ħ ≠ 0) (H W : (ℝ × ℝ) → ℝ) (q p : ℝ) (k : ℕ) :
    moyalTerm ħ H W q p k =
      (2 / ħ) * ((-1 : ℝ) ^ k / ((2 * k + 1)! : ℝ) * (ħ / 2) ^ (2 * k + 1) *
        symplecticBidiff (2 * k + 1) H W q p) := by
  rw [moyalTerm_def, pow_succ]
  field_simp [hħ]

private lemma fderiv_apply_pair {f : (ℝ × ℝ) → ℝ} {q p : ℝ} (hf : DifferentiableAt ℝ f (q, p))
    (v : ℝ × ℝ) :
    fderiv ℝ f (q, p) v = v.1 * partialQ f q p + v.2 * partialP f q p := by
  have hq : partialQ f q p = fderiv ℝ f (q, p) (1, 0) := by
    rw [partialQ_def]
    exact (hf.hasFDerivAt.comp_hasDerivAt q
      ((hasDerivAt_id q).prodMk (hasDerivAt_const q p))).deriv
  have hp : partialP f q p = fderiv ℝ f (q, p) (0, 1) := by
    rw [partialP_def]
    exact (hf.hasFDerivAt.comp_hasDerivAt p
      ((hasDerivAt_const p q).prodMk (hasDerivAt_id p))).deriv
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hq, ← hp]

/-- First-order symplectic bidifferential `Λ^1(H, W)` agrees with the canonical `TauCeti` Poisson
bracket `(TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket H W`. -/
theorem symplecticBidiff_one_eq_poissonBracket {H W : (ℝ × ℝ) → ℝ} {q p : ℝ}
    (hH : DifferentiableAt ℝ H (q, p)) (hW : DifferentiableAt ℝ W (q, p)) :
    symplecticBidiff 1 H W q p =
      (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket H W (q, p) := by
  let ω := TauCeti.stdSymplecticForm (V := ℝ)
  let X := ω.hamiltonianVectorField W (q, p)
  have hX1 : X.1 = partialP W q p := by
    have h := ω.apply_hamiltonianVectorField W (q, p) (0, 1)
    change ω X (0, 1) = fderiv ℝ W (q, p) (0, 1) at h
    rw [TauCeti.stdSymplecticForm_apply, fderiv_apply_pair hW (0, 1)] at h
    simp only [Real.inner_apply] at h
    linarith
  have hX2 : X.2 = -partialQ W q p := by
    have h := ω.apply_hamiltonianVectorField W (q, p) (1, 0)
    change ω X (1, 0) = fderiv ℝ W (q, p) (1, 0) at h
    rw [TauCeti.stdSymplecticForm_apply, fderiv_apply_pair hW (1, 0)] at h
    simp only [Real.inner_apply] at h
    linarith
  change symplecticBidiff 1 H W q p = ω.poissonBracket H W (q, p)
  rw [ω.poissonBracket_eq_fderiv, fderiv_apply_pair hH]
  change symplecticBidiff 1 H W q p = X.1 * partialQ H q p + X.2 * partialP H q p
  rw [hX1, hX2, symplecticBidiff_one]
  ring

/-- When all mixed partial derivatives of `H` of order `≥ 3` vanish at `(q, p)`, the Moyal
bracket reduces exactly to the canonical `TauCeti` Poisson bracket. -/
theorem moyalBracket_eq_poissonBracket_of_quadratic (ħ : ℝ) {H W : (ℝ × ℝ) → ℝ} {q p : ℝ}
    (hH : DifferentiableAt ℝ H (q, p)) (hW : DifferentiableAt ℝ W (q, p))
    (hdeg : ∀ n : ℕ, 3 ≤ n → ∀ j ≤ n, partialQPIter (n - j) j H q p = 0) :
    moyalBracket ħ H W q p =
      (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket H W (q, p) := by
  rw [moyalBracket_def, tsum_eq_single 0]
  · simp [moyalTerm_def, symplecticBidiff_one_eq_poissonBracket hH hW]
  · intro k hk
    have hk3 : 3 ≤ 2 * k + 1 := by omega
    have hbidiff : symplecticBidiff (2 * k + 1) H W q p = 0 := by
      rw [symplecticBidiff_def]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjle : j ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hdeg (2 * k + 1) hk3 j hjle]
      ring
    simp [moyalTerm_def, hbidiff]

private lemma iteratedDeriv_const_add_zero {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    iteratedDeriv n (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    ext x
    rw [iteratedDeriv_one, deriv_const]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    ext x
    exact deriv_const x 0

private lemma iteratedDeriv_quadratic_ge_three (a b c : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    iteratedDeriv n (fun x : ℝ ↦ a * x ^ 2 + b) = fun _ ↦ c * 0 := by
  have h1 : iteratedDeriv 1 (fun x : ℝ ↦ a * x ^ 2 + b) = fun x ↦ 2 * a * x := by
    ext x
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b) (2 * a * x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert (hsq.const_mul a).add_const b using 1
      ring
    exact hd.deriv
  have h2 : iteratedDeriv 2 (fun x : ℝ ↦ a * x ^ 2 + b) = fun _ ↦ 2 * a := by
    rw [iteratedDeriv_succ, h1]
    ext x
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * a * t) (2 * a) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * a)
    exact hd.deriv
  have h3 : iteratedDeriv 3 (fun x : ℝ ↦ a * x ^ 2 + b) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, h2]
    ext x
    exact deriv_const x (2 * a)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 = (m + 1) + 2 by omega]
  have hm : ∀ k : ℕ, iteratedDeriv (k + 3) (fun x : ℝ ↦ a * x ^ 2 + b) = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => exact h3
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, iteratedDeriv_succ, ih]
      ext x
      exact deriv_const x 0
  simpa [mul_zero, add_assoc] using hm m

/-- For the harmonic bath Hamiltonian `H(q, p) = ω₂ * J₂(q, p)` and any differentiable test
function `W`, the Moyal bracket coincides exactly with the `TauCeti` Poisson bracket. -/
theorem moyalBracket_bathAction (ħ ω₂ : ℝ) {W : (ℝ × ℝ) → ℝ} {q p : ℝ}
    (hW : DifferentiableAt ℝ W (q, p)) :
    moyalBracket ħ (fun z ↦ ω₂ * bathAction z.1 z.2) W q p =
      (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun z ↦ ω₂ * bathAction z.1 z.2) W (q, p) := by
  have hH : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ ω₂ * bathAction z.1 z.2) (q, p) := by
    have heq : (fun z : ℝ × ℝ ↦ ω₂ * bathAction z.1 z.2) =
        fun z ↦ (ω₂ / 2) * (z.1 ^ 2 + z.2 ^ 2) := by
      ext z; rw [bathAction_def]; ring
    rw [heq]
    fun_prop
  refine moyalBracket_eq_poissonBracket_of_quadratic ħ hH hW fun n hn j hj ↦ ?_
  rw [partialQPIter_def]
  have hp_form : ∀ q' : ℝ,
      (fun p' : ℝ ↦ ω₂ * bathAction q' p') = fun p' ↦ (ω₂ / 2) * p' ^ 2 + (ω₂ / 2) * q' ^ 2 :=
    fun q' ↦ by ext p'; rw [bathAction_def]; ring
  rcases lt_or_ge j 3 with hj3 | hj3
  · interval_cases j
    · simp only [Nat.sub_zero, iteratedDeriv_zero]
      have hq_form : (fun q' : ℝ ↦ ω₂ * bathAction q' p) =
          fun q' ↦ (ω₂ / 2) * q' ^ 2 + (ω₂ / 2) * p ^ 2 := by
        ext q'; rw [bathAction_def]; ring
      rw [hq_form]
      simpa using congrFun (iteratedDeriv_quadratic_ge_three (ω₂ / 2) ((ω₂ / 2) * p ^ 2) 1 hn) q
    · have hp1 : ∀ q' : ℝ, iteratedDeriv 1 (fun p' : ℝ ↦ ω₂ * bathAction q' p') p = ω₂ * p := by
        intro q'
        rw [hp_form q', iteratedDeriv_one]
        have hd : HasDerivAt (fun p' : ℝ ↦ (ω₂ / 2) * p' ^ 2 + (ω₂ / 2) * q' ^ 2) (ω₂ * p) p := by
          have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
          convert (hsq.const_mul (ω₂ / 2)).add_const ((ω₂ / 2) * q' ^ 2) using 1
          ring
        exact hd.deriv
      simp_rw [hp1]
      rw [iteratedDeriv_const_add_zero (by omega : 1 ≤ n - 1)]
    · have hp2 : ∀ q' : ℝ, iteratedDeriv 2 (fun p' : ℝ ↦ ω₂ * bathAction q' p') p = ω₂ := by
        intro q'
        rw [hp_form q', show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ]
        have h1 : iteratedDeriv 1 (fun p' : ℝ ↦ (ω₂ / 2) * p' ^ 2 + (ω₂ / 2) * q' ^ 2) =
            fun t ↦ ω₂ * t := by
          ext t
          rw [iteratedDeriv_one]
          have hd : HasDerivAt (fun p' : ℝ ↦ (ω₂ / 2) * p' ^ 2 + (ω₂ / 2) * q' ^ 2) (ω₂ * t) t := by
            have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
              simpa using hasDerivAt_pow 2 t
            convert (hsq.const_mul (ω₂ / 2)).add_const ((ω₂ / 2) * q' ^ 2) using 1
            ring
          exact hd.deriv
        rw [h1]
        have hd2 : HasDerivAt (fun t : ℝ ↦ ω₂ * t) ω₂ p := by
          simpa using (hasDerivAt_id p).const_mul ω₂
        exact hd2.deriv
      simp_rw [hp2]
      rw [iteratedDeriv_const_add_zero (by omega : 1 ≤ n - 2)]
  · have hp_zero : ∀ q' : ℝ, iteratedDeriv j (fun p' : ℝ ↦ ω₂ * bathAction q' p') p = 0 := by
      intro q'
      rw [hp_form q']
      simpa using congrFun (iteratedDeriv_quadratic_ge_three (ω₂ / 2) ((ω₂ / 2) * q' ^ 2) 1 hj3) p
    simp_rw [hp_zero]
    rcases Nat.eq_zero_or_pos (n - j) with h0 | hpos
    · simp [h0]
    · rw [iteratedDeriv_const_add_zero hpos]

end MoyalBracket

/-! ### 2. General QNF Weyl Symbol and Truncated Anharmonic Model -/

section QNFSymbols

/-- General `N`th-order quantum normal form Weyl symbol
`K_QNF^(N)(I, J, ħ) = E₀ + λ * I + ∑ k, ω_k * J_k + ∑ m ∈ [2, N], P_m(I, J, ħ)`
with `d` transverse bath degrees of freedom. -/
def qnfWeylSymbol {d : ℕ} (N : ℕ) (E₀ lam : ℝ) (ω : Fin d → ℝ)
    (P : ℕ → ℝ → (Fin d → ℝ) → ℝ → ℝ) (I : ℝ) (J : Fin d → ℝ) (ħ : ℝ) : ℝ :=
  E₀ + lam * I + (∑ k : Fin d, ω k * J k) + ∑ m ∈ Finset.Icc 2 N, P m I J ħ

theorem qnfWeylSymbol_def {d : ℕ} (N : ℕ) (E₀ lam : ℝ) (ω : Fin d → ℝ)
    (P : ℕ → ℝ → (Fin d → ℝ) → ℝ → ℝ) (I : ℝ) (J : Fin d → ℝ) (ħ : ℝ) :
    qnfWeylSymbol N E₀ lam ω P I J ħ =
      E₀ + lam * I + (∑ k : Fin d, ω k * J k) + ∑ m ∈ Finset.Icc 2 N, P m I J ħ := by
  rw [qnfWeylSymbol]

/-- Truncated two-degree-of-freedom anharmonic QNF Weyl symbol
`H_W = E₀ + λ * I + ω₂ * J₂ + α * J₂² + b₂ * I * J₂`. -/
def anharmonicQNF (E₀ lam ω₂ α b₂ I J₂ : ℝ) : ℝ :=
  E₀ + lam * I + ω₂ * J₂ + α * J₂ ^ 2 + b₂ * I * J₂

theorem anharmonicQNF_def (E₀ lam ω₂ α b₂ I J₂ : ℝ) :
    anharmonicQNF E₀ lam ω₂ α b₂ I J₂ =
      E₀ + lam * I + ω₂ * J₂ + α * J₂ ^ 2 + b₂ * I * J₂ := by
  rw [anharmonicQNF]

/-- Consistency bridge: in one bath degree of freedom (`d = 1`) at order `N = 2` with
`P 2 I J _ = α * (J 0)² + b₂ * I * (J 0)`, `qnfWeylSymbol` reduces to `anharmonicQNF`. -/
theorem qnfWeylSymbol_twoDof_orderTwo (E₀ lam ω₂ α b₂ I J₂ ħ : ℝ) :
    qnfWeylSymbol (d := 1) 2 E₀ lam (fun _ ↦ ω₂)
      (fun m i j _ ↦ if m = 2 then α * (j 0) ^ 2 + b₂ * i * (j 0) else 0)
      I (fun _ ↦ J₂) ħ = anharmonicQNF E₀ lam ω₂ α b₂ I J₂ := by
  rw [qnfWeylSymbol_def, anharmonicQNF_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.Icc_self, ite_true]
  ring

end QNFSymbols

/-! ### 3. Product-State Expectation Integration and Reactive Energy -/

section ProductStateExpectation

/-- Closed-form effective reactive energy in the truncated anharmonic QNF model:
`⟨H_react⟩_s = λ * (E - E₀ - ω₂ * ⟨J₂⟩_s - α * ⟨J₂²⟩_s) / (λ + b₂ * ⟨J₂⟩_s)`. -/
def anharmonicReactiveEnergy (E E₀ ħ lam ω₂ α b₂ s : ℝ) : ℝ :=
  lam * (E - E₀ - ω₂ * expectedBathAction ħ s - α * expectedBathActionSq ħ s) /
    (lam + b₂ * expectedBathAction ħ s)

theorem anharmonicReactiveEnergy_def (E E₀ ħ lam ω₂ α b₂ s : ℝ) :
    anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s =
      lam * (E - E₀ - ω₂ * expectedBathAction ħ s - α * expectedBathActionSq ħ s) /
        (lam + b₂ * expectedBathAction ħ s) := by
  rw [anharmonicReactiveEnergy]

theorem integrable_anharmonicQNF_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ_react : Measure Ω} [IsProbabilityMeasure μ_react]
    {I : Ω → ℝ} (hI : Integrable I μ_react)
    (E₀ ħ lam ω₂ α b₂ s : ℝ) :
    Integrable (fun w : Ω × (ℝ × ℝ) ↦
      anharmonicQNF E₀ lam ω₂ α b₂ (I w.1) (bathAction w.2.1 w.2.2))
      (μ_react.prod (squeezedWignerMeasure ħ s)) := by
  have hc : Integrable (fun _ : Ω × (ℝ × ℝ) ↦ E₀)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := integrable_const E₀
  have h1 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ lam * I w.1)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := by
    simpa using (hI.const_mul lam).mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ ω₂ * bathAction w.2.1 w.2.2)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod
      ((integrable_bathAction_squeezedWigner ħ s).const_mul ω₂)
  have h3 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ α * (bathAction w.2.1 w.2.2) ^ 2)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod
      ((integrable_bathActionSq_squeezedWigner ħ s).const_mul α)
  have h4 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ b₂ * I w.1 * bathAction w.2.1 w.2.2)
      (μ_react.prod (squeezedWignerMeasure ħ s)) :=
    (hI.const_mul b₂).mul_prod (integrable_bathAction_squeezedWigner ħ s)
  have heq : (fun w : Ω × (ℝ × ℝ) ↦
      anharmonicQNF E₀ lam ω₂ α b₂ (I w.1) (bathAction w.2.1 w.2.2)) =
      fun w ↦ E₀ + lam * I w.1 + ω₂ * bathAction w.2.1 w.2.2 +
        α * (bathAction w.2.1 w.2.2) ^ 2 + b₂ * I w.1 * bathAction w.2.1 w.2.2 := by
    ext w
    rw [anharmonicQNF_def]
  rw [heq]
  exact (((hc.add h1).add h2).add h3).add h4

/-- Exact product-state factorization `⟨I * J₂⟩_s = ⟨I⟩ * ⟨J₂⟩_s` for any separable incoming
reactive probability measure `μ_react`. -/
theorem integral_prod_bathAction {Ω : Type*} [MeasurableSpace Ω]
    {μ_react : Measure Ω} [SFinite μ_react] (I : Ω → ℝ) (ħ s : ℝ) :
    ∫ w : Ω × (ℝ × ℝ), I w.1 * bathAction w.2.1 w.2.2
        ∂(μ_react.prod (squeezedWignerMeasure ħ s)) =
      (∫ x, I x ∂μ_react) * expectedBathAction ħ s := by
  rw [MeasureTheory.integral_prod_mul I (fun z : ℝ × ℝ ↦ bathAction z.1 z.2),
    expectedBathAction_def]

/-- Exact phase-space expectation of the truncated anharmonic QNF Weyl symbol against a separable
incoming product state `μ_react.prod (squeezedWignerMeasure ħ s)`. -/
theorem integral_prod_anharmonicQNF {Ω : Type*} [MeasurableSpace Ω]
    {μ_react : Measure Ω} [IsProbabilityMeasure μ_react]
    {I : Ω → ℝ} (hI : Integrable I μ_react) (E₀ ħ lam ω₂ α b₂ s : ℝ) :
    ∫ w : Ω × (ℝ × ℝ),
        anharmonicQNF E₀ lam ω₂ α b₂ (I w.1) (bathAction w.2.1 w.2.2)
        ∂(μ_react.prod (squeezedWignerMeasure ħ s)) =
      E₀ + lam * (∫ x, I x ∂μ_react) + ω₂ * expectedBathAction ħ s +
        α * expectedBathActionSq ħ s +
        b₂ * (∫ x, I x ∂μ_react) * expectedBathAction ħ s := by
  have hc : Integrable (fun _ : Ω × (ℝ × ℝ) ↦ E₀)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := integrable_const E₀
  have h1 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ lam * I w.1)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := by
    simpa using (hI.const_mul lam).mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ ω₂ * bathAction w.2.1 w.2.2)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod
      ((integrable_bathAction_squeezedWigner ħ s).const_mul ω₂)
  have h3 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ α * (bathAction w.2.1 w.2.2) ^ 2)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod
      ((integrable_bathActionSq_squeezedWigner ħ s).const_mul α)
  have h4 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ b₂ * I w.1 * bathAction w.2.1 w.2.2)
      (μ_react.prod (squeezedWignerMeasure ħ s)) :=
    (hI.const_mul b₂).mul_prod (integrable_bathAction_squeezedWigner ħ s)
  have h01 : Integrable (fun w : Ω × (ℝ × ℝ) ↦ E₀ + lam * I w.1)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := hc.add h1
  have h012 : Integrable
      (fun w : Ω × (ℝ × ℝ) ↦ E₀ + lam * I w.1 + ω₂ * bathAction w.2.1 w.2.2)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := h01.add h2
  have h0123 : Integrable
      (fun w : Ω × (ℝ × ℝ) ↦
        E₀ + lam * I w.1 + ω₂ * bathAction w.2.1 w.2.2 + α * (bathAction w.2.1 w.2.2) ^ 2)
      (μ_react.prod (squeezedWignerMeasure ħ s)) := h012.add h3
  have heq : (fun w : Ω × (ℝ × ℝ) ↦
      anharmonicQNF E₀ lam ω₂ α b₂ (I w.1) (bathAction w.2.1 w.2.2)) =
      fun w ↦ E₀ + lam * I w.1 + ω₂ * bathAction w.2.1 w.2.2 +
        α * (bathAction w.2.1 w.2.2) ^ 2 + b₂ * I w.1 * bathAction w.2.1 w.2.2 := by
    ext w
    rw [anharmonicQNF_def]
  rw [heq, integral_add h0123 h4, integral_add h012 h3, integral_add h01 h2, integral_add hc h1]
  have ic : ∫ _ : Ω × (ℝ × ℝ), E₀ ∂(μ_react.prod (squeezedWignerMeasure ħ s)) = E₀ := by
    simp
  have i1 : ∫ w : Ω × (ℝ × ℝ), lam * I w.1 ∂(μ_react.prod (squeezedWignerMeasure ħ s)) =
      lam * (∫ x, I x ∂μ_react) := by
    have := MeasureTheory.integral_prod_mul (μ := μ_react) (ν := squeezedWignerMeasure ħ s)
      (fun x ↦ lam * I x) (fun _ ↦ (1 : ℝ))
    simpa [integral_const_mul] using this
  have i2 : ∫ w : Ω × (ℝ × ℝ), ω₂ * bathAction w.2.1 w.2.2
      ∂(μ_react.prod (squeezedWignerMeasure ħ s)) = ω₂ * expectedBathAction ħ s := by
    have := MeasureTheory.integral_prod_mul (μ := μ_react) (ν := squeezedWignerMeasure ħ s)
      (fun _ ↦ (1 : ℝ)) (fun z : ℝ × ℝ ↦ ω₂ * bathAction z.1 z.2)
    simpa [integral_const_mul, expectedBathAction_def] using this
  have i3 : ∫ w : Ω × (ℝ × ℝ), α * (bathAction w.2.1 w.2.2) ^ 2
      ∂(μ_react.prod (squeezedWignerMeasure ħ s)) = α * expectedBathActionSq ħ s := by
    have := MeasureTheory.integral_prod_mul (μ := μ_react) (ν := squeezedWignerMeasure ħ s)
      (fun _ ↦ (1 : ℝ)) (fun z : ℝ × ℝ ↦ α * (bathAction z.1 z.2) ^ 2)
    simpa [integral_const_mul, expectedBathActionSq_def] using this
  have i4 : ∫ w : Ω × (ℝ × ℝ), b₂ * I w.1 * bathAction w.2.1 w.2.2
      ∂(μ_react.prod (squeezedWignerMeasure ħ s)) =
      b₂ * (∫ x, I x ∂μ_react) * expectedBathAction ħ s := by
    have hmul : (fun w : Ω × (ℝ × ℝ) ↦ b₂ * I w.1 * bathAction w.2.1 w.2.2) =
        fun w ↦ b₂ * (I w.1 * bathAction w.2.1 w.2.2) := by
      ext w; ring
    rw [hmul, integral_const_mul, integral_prod_bathAction, mul_assoc]
  rw [ic, i1, i2, i3, i4]

/-- Derivation of `⟨H_react⟩_s = λ * ⟨I⟩` from the total expectation-energy constraint
`⟨H_W⟩_s = E` under a separable incoming product state. -/
theorem integral_prod_anharmonicQNF_eq_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ_react : Measure Ω} [IsProbabilityMeasure μ_react]
    {I : Ω → ℝ} (hI : Integrable I μ_react) {E E₀ ħ lam ω₂ α b₂ s : ℝ}
    (hlam : lam ≠ 0) (hdenom : lam + b₂ * expectedBathAction ħ s ≠ 0) :
    (∫ w : Ω × (ℝ × ℝ),
        anharmonicQNF E₀ lam ω₂ α b₂ (I w.1) (bathAction w.2.1 w.2.2)
          ∂(μ_react.prod (squeezedWignerMeasure ħ s)) = E) ↔
      lam * (∫ x, I x ∂μ_react) = anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s := by
  rw [integral_prod_anharmonicQNF hI, anharmonicReactiveEnergy_def]
  set J := expectedBathAction ħ s
  set Jsq := expectedBathActionSq ħ s
  set mI := ∫ x, I x ∂μ_react
  constructor
  · intro hE
    have hmul : (lam + b₂ * J) * (lam * mI) =
        lam * (E - E₀ - ω₂ * J - α * Jsq) := by
      have h' : lam * (lam * mI + b₂ * J * mI) = lam * (E - E₀ - ω₂ * J - α * Jsq) := by
        congr 1
        linarith
      linarith
    exact eq_div_of_mul_eq hdenom (by linarith)
  · intro hreact
    have hmul : (lam + b₂ * J) * (lam * mI) = lam * (E - E₀ - ω₂ * J - α * Jsq) := by
      rw [hreact, mul_div_cancel₀ _ hdenom]
    have hsub : lam * (lam * mI + b₂ * J * mI - (E - E₀ - ω₂ * J - α * Jsq)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hsub with h0 | h1
    · exact (hlam h0).elim
    · linarith

/-- Realizability of the total expectation-energy constraint on the two-dimensional reactive phase
space `ℝ × ℝ` with hyperbolic action `I(q₁, p₁) = q₁ * p₁`. -/
theorem exists_productState_anharmonicQNF_eq {E E₀ ħ lam ω₂ α b₂ s : ℝ}
    (hlam : lam ≠ 0) (hdenom : lam + b₂ * expectedBathAction ħ s ≠ 0) :
    ∃ μ_react : Measure (ℝ × ℝ), IsProbabilityMeasure μ_react ∧
      Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ_react ∧
      (∫ w : (ℝ × ℝ) × (ℝ × ℝ),
          anharmonicQNF E₀ lam ω₂ α b₂ (w.1.1 * w.1.2) (bathAction w.2.1 w.2.2)
            ∂(μ_react.prod (squeezedWignerMeasure ħ s)) = E) ∧
      lam * (∫ z : ℝ × ℝ, z.1 * z.2 ∂μ_react) =
        anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s := by
  let H := anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s
  have hint : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) (Measure.dirac (H / lam, (1 : ℝ))) :=
    integrable_dirac (by simp)
  refine ⟨Measure.dirac (H / lam, (1 : ℝ)), inferInstance, hint, ?_, ?_⟩
  · refine (integral_prod_anharmonicQNF_eq_iff hint hlam hdenom).mpr ?_
    simp [H, integral_dirac, mul_div_cancel₀ _ hlam]
  · simp [H, integral_dirac, mul_div_cancel₀ _ hlam]

/-- Consistency with the quadratic model when `α = 0`, `b₂ = 0`, and `E₀ = 0`. -/
theorem anharmonicReactiveEnergy_linear {E ħ lam ω₂ s : ℝ} (hlam : lam ≠ 0) :
    anharmonicReactiveEnergy E 0 ħ lam ω₂ 0 0 s = quadEffectiveReactiveEnergy E ħ ω₂ s := by
  rw [anharmonicReactiveEnergy_def, quadEffectiveReactiveEnergy_def]
  simp only [sub_zero, zero_mul, add_zero]
  rw [mul_div_cancel_left₀ _ hlam]

end ProductStateExpectation

/-! ### 4. Monotonicity, Starvation Threshold, and Asymptotic Depletion -/

section MonotonicityAndStarvation

theorem expectedBathActionSq_neg {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    expectedBathActionSq ħ (-s) = expectedBathActionSq ħ s := by
  rw [expectedBathActionSq_eq_quadratic hħ (-s), expectedBathActionSq_eq_quadratic hħ s,
    expectedBathAction_neg]

theorem anharmonicReactiveEnergy_neg {E E₀ ħ lam ω₂ α b₂ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ (-s) =
      anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s := by
  rw [anharmonicReactiveEnergy_def, anharmonicReactiveEnergy_def, expectedBathAction_neg,
    expectedBathActionSq_neg hħ]

/-- Closed-form expression for `anharmonicReactiveEnergy` in terms of `J = expectedBathAction ħ s`
for `0 ≤ ħ`. -/
theorem anharmonicReactiveEnergy_eq {E E₀ ħ lam ω₂ α b₂ s : ℝ} (hħ : 0 ≤ ħ) :
    anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s =
      lam * ((E - E₀ + α * ħ ^ 2 / 4) - ω₂ * expectedBathAction ħ s -
          3 * α * (expectedBathAction ħ s) ^ 2) /
        (lam + b₂ * expectedBathAction ħ s) := by
  rw [anharmonicReactiveEnergy_def, expectedBathActionSq_eq_quadratic hħ s]
  ring

private lemma anharmonicReactiveEnergy_sub_eq {E E₀ ħ lam ω₂ α b₂ s₁ s₂ : ℝ} (hħ : 0 ≤ ħ) :
    (lam + b₂ * expectedBathAction ħ s₁) * (lam + b₂ * expectedBathAction ħ s₂) *
        (anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s₁ -
          anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s₂) =
      if (lam + b₂ * expectedBathAction ħ s₁) = 0 ∨
          (lam + b₂ * expectedBathAction ħ s₂) = 0 then
        (lam + b₂ * expectedBathAction ħ s₁) * (lam + b₂ * expectedBathAction ħ s₂) *
          (anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s₁ -
            anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s₂)
      else
        lam * (expectedBathAction ħ s₂ - expectedBathAction ħ s₁) *
          (lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4) +
            3 * α * lam * (expectedBathAction ħ s₁ + expectedBathAction ħ s₂) +
            3 * α * b₂ * expectedBathAction ħ s₁ * expectedBathAction ħ s₂) := by
  split_ifs with hd
  · rfl
  · push Not at hd
    have hd1 : lam + b₂ * expectedBathAction ħ s₁ ≠ 0 := hd.1
    have hd2 : lam + b₂ * expectedBathAction ħ s₂ ≠ 0 := hd.2
    rw [anharmonicReactiveEnergy_eq hħ, anharmonicReactiveEnergy_eq hħ]
    set D₁ := lam + b₂ * expectedBathAction ħ s₁
    set D₂ := lam + b₂ * expectedBathAction ħ s₂
    set N₁ := lam * ((E - E₀ + α * ħ ^ 2 / 4) - ω₂ * expectedBathAction ħ s₁ -
      3 * α * expectedBathAction ħ s₁ ^ 2)
    set N₂ := lam * ((E - E₀ + α * ħ ^ 2 / 4) - ω₂ * expectedBathAction ħ s₂ -
      3 * α * expectedBathAction ħ s₂ ^ 2)
    calc
      D₁ * D₂ * (N₁ / D₁ - N₂ / D₂) = D₂ * (D₁ * (N₁ / D₁)) - D₁ * (D₂ * (N₂ / D₂)) := by ring
      _ = D₂ * N₁ - D₁ * N₂ := by rw [mul_div_cancel₀ _ hd1, mul_div_cancel₀ _ hd2]
      _ = _ := by dsimp only [D₁, D₂, N₁, N₂]; ring

private lemma anharmonicReactiveEnergy_sub_pos_eq {E E₀ ħ lam ω₂ α b₂ s₁ s₂ : ℝ} (hħ : 0 ≤ ħ)
    (hd1 : lam + b₂ * expectedBathAction ħ s₁ ≠ 0)
    (hd2 : lam + b₂ * expectedBathAction ħ s₂ ≠ 0) :
    (lam + b₂ * expectedBathAction ħ s₁) * (lam + b₂ * expectedBathAction ħ s₂) *
        (anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s₁ -
          anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s₂) =
      lam * (expectedBathAction ħ s₂ - expectedBathAction ħ s₁) *
        (lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4) +
          3 * α * lam * (expectedBathAction ħ s₁ + expectedBathAction ħ s₂) +
          3 * α * b₂ * expectedBathAction ħ s₁ * expectedBathAction ħ s₂) := by
  have h := anharmonicReactiveEnergy_sub_eq (E := E) (E₀ := E₀) (lam := lam)
    (ω₂ := ω₂) (α := α) (b₂ := b₂) (s₁ := s₁) (s₂ := s₂) hħ
  rwa [ite_eq_right_iff.mpr fun hc ↦ (not_or.mpr ⟨hd1, hd2⟩ hc).elim] at h

private lemma expectedBathAction_pos {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) :
    0 < expectedBathAction ħ s := by
  rw [expectedBathAction_eq hħ.le s]
  exact mul_pos (half_pos hħ) (Real.cosh_pos _)

private lemma half_hbar_le_expectedBathAction {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    ħ / 2 ≤ expectedBathAction ħ s := by
  rw [expectedBathAction_eq hħ s]
  exact le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _)

/-- **Strict reactive-energy depletion under transverse squeezing**: under `0 < ħ`, `0 < lam`,
`0 ≤ α`, `0 ≤ b₂`, `0 ≤ lam * ω₂ + b₂ * (E - E₀ + α * ħ² / 4)`, and either `0 < α` or
`0 < lam * ω₂ + b₂ * (E - E₀ + α * ħ² / 4)`, `anharmonicReactiveEnergy` is strictly decreasing on
`[0, ∞)`. -/
theorem anharmonicReactiveEnergy_strictAntiOn {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hslope_nonneg : 0 ≤ lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4))
    (hstrict : 0 < α ∨ 0 < lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4)) :
    StrictAntiOn (fun s ↦ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only
  have hJ1 : 0 < expectedBathAction ħ s₁ := expectedBathAction_pos hħ s₁
  have hJ2 : 0 < expectedBathAction ħ s₂ := expectedBathAction_pos hħ s₂
  have hd1 : 0 < lam + b₂ * expectedBathAction ħ s₁ := by positivity
  have hd2 : 0 < lam + b₂ * expectedBathAction ħ s₂ := by positivity
  have hJlt : expectedBathAction ħ s₁ < expectedBathAction ħ s₂ :=
    expectedBathAction_strictMonoOn hħ hs₁ hs₂ hlt
  have hprod : 0 < (lam + b₂ * expectedBathAction ħ s₁) * (lam + b₂ * expectedBathAction ħ s₂) :=
    mul_pos hd1 hd2
  have hid := anharmonicReactiveEnergy_sub_pos_eq (E := E) (E₀ := E₀) (lam := lam)
    (ω₂ := ω₂) (α := α) (b₂ := b₂) hħ.le hd1.ne' hd2.ne'
  have hbracket : 0 < lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4) +
      3 * α * lam * (expectedBathAction ħ s₁ + expectedBathAction ħ s₂) +
      3 * α * b₂ * expectedBathAction ħ s₁ * expectedBathAction ħ s₂ := by
    have h3 : 0 ≤ 3 * α * lam * (expectedBathAction ħ s₁ + expectedBathAction ħ s₂) := by positivity
    have h4 : 0 ≤ 3 * α * b₂ * expectedBathAction ħ s₁ * expectedBathAction ħ s₂ := by positivity
    rcases hstrict with hα_pos | hslope_pos
    · have h3pos : 0 < 3 * α * lam * (expectedBathAction ħ s₁ + expectedBathAction ħ s₂) := by
        positivity
      linarith
    · linarith
  have hrhs_pos : 0 < lam * (expectedBathAction ħ s₂ - expectedBathAction ħ s₁) *
      (lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4) +
        3 * α * lam * (expectedBathAction ħ s₁ + expectedBathAction ħ s₂) +
        3 * α * b₂ * expectedBathAction ħ s₁ * expectedBathAction ħ s₂) :=
    mul_pos (mul_pos hlam (sub_pos.mpr hJlt)) hbracket
  have hsub_pos : 0 < anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s₁ -
      anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s₂ :=
    pos_of_mul_pos_right (hid.symm ▸ hrhs_pos) hprod.le
  linarith

/-- Convenient physical sufficiency criterion for strict depletion monotonicity: if the
unsqueezed initial reactive energy is nonnegative (`0 ≤ ⟨H_react⟩_0`) with `0 ≤ ω₂`, `0 ≤ α`,
`0 ≤ b₂`, and `0 < ω₂ ∨ 0 < α`, then `anharmonicReactiveEnergy` is strictly decreasing on
`[0, ∞)`. -/
private lemma init_num_nonneg {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hb₂ : 0 ≤ b₂)
    (hinit : 0 ≤ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0) :
    0 ≤ E - E₀ - ω₂ * (ħ / 2) - α * (ħ ^ 2 / 2) := by
  have hd0 : 0 < lam + b₂ * expectedBathAction ħ 0 := by
    have := expectedBathAction_pos hħ 0
    positivity
  rw [anharmonicReactiveEnergy_def] at hinit
  have hdiv : 0 ≤ (lam * (E - E₀ - ω₂ * expectedBathAction ħ 0 - α * expectedBathActionSq ħ 0)) /
      (lam + b₂ * expectedBathAction ħ 0) := hinit
  have hmul : 0 ≤ lam * (E - E₀ - ω₂ * expectedBathAction ħ 0 - α * expectedBathActionSq ħ 0) := by
    have := mul_nonneg hdiv hd0.le
    rwa [div_mul_cancel₀ _ hd0.ne'] at this
  have hnum0 : 0 ≤ E - E₀ - ω₂ * expectedBathAction ħ 0 - α * expectedBathActionSq ħ 0 :=
    (mul_nonneg_iff_of_pos_left hlam).mp hmul
  have hJ0 : expectedBathAction ħ 0 = ħ / 2 := by simp [expectedBathAction_eq hħ.le]
  have hJsq0 : expectedBathActionSq ħ 0 = ħ ^ 2 / 2 := by
    rw [expectedBathActionSq_eq_quadratic hħ.le, hJ0]
    ring
  rwa [hJ0, hJsq0] at hnum0

theorem anharmonicReactiveEnergy_strictAntiOn_of_nonneg_init {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hω : 0 ≤ ω₂) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hstrict : 0 < ω₂ ∨ 0 < α)
    (hinit : 0 ≤ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0) :
    StrictAntiOn (fun s ↦ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s) (Set.Ici 0) := by
  have hnum := init_num_nonneg hħ hlam hb₂ hinit
  have hC : 0 ≤ E - E₀ + α * ħ ^ 2 / 4 := by
    nlinarith [mul_nonneg hω (half_pos hħ).le, mul_nonneg hα (sq_nonneg ħ)]
  have hslope : 0 ≤ lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4) := by positivity
  refine anharmonicReactiveEnergy_strictAntiOn hħ hlam hα hb₂ hslope ?_
  rcases hstrict with hω_pos | hα_pos
  · right; positivity
  · left; exact hα_pos

/-- Critical bath action `J_starve` at which `E - E₀ - ω₂ * J - α * (3 * J² - ħ² / 4)` vanishes. -/
def starveAction (E E₀ ħ ω₂ α : ℝ) : ℝ :=
  if α = 0 then (E - E₀) / ω₂
  else (-ω₂ + Real.sqrt (ω₂ ^ 2 + 12 * α * (E - E₀ + α * ħ ^ 2 / 4))) / (6 * α)

/-- Zero-point starvation threshold `s_starve` (Fig. 1) where `⟨H_react⟩_s = 0`. -/
def starveThreshold (E E₀ ħ ω₂ α : ℝ) : ℝ :=
  Real.arcosh (2 * starveAction E E₀ ħ ω₂ α / ħ) / 2

theorem starveAction_def (E E₀ ħ ω₂ α : ℝ) :
    starveAction E E₀ ħ ω₂ α =
      if α = 0 then (E - E₀) / ω₂
      else (-ω₂ + Real.sqrt (ω₂ ^ 2 + 12 * α * (E - E₀ + α * ħ ^ 2 / 4))) / (6 * α) := by
  rw [starveAction]

theorem starveThreshold_def (E E₀ ħ ω₂ α : ℝ) :
    starveThreshold E E₀ ħ ω₂ α = Real.arcosh (2 * starveAction E E₀ ħ ω₂ α / ħ) / 2 := by
  rw [starveThreshold]

/-- In the harmonic limit `α = 0`, `E₀ = 0`, `starveThreshold` coincides with
`depletionThreshold`. -/
@[simp]
theorem starveThreshold_linear (E ħ ω₂ : ℝ) :
    starveThreshold E 0 ħ ω₂ 0 = depletionThreshold E ħ ω₂ := by
  rw [starveThreshold_def, starveAction_def, depletionThreshold_def]
  simp only [ite_true, sub_zero]
  congr 2
  ring

private lemma half_hbar_le_starveAction {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hstrict : 0 < ω₂ ∨ 0 < α)
    (hinit : 0 ≤ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0) :
    ħ / 2 ≤ starveAction E E₀ ħ ω₂ α := by
  have hnum := init_num_nonneg hħ hlam hb₂ hinit
  rw [starveAction_def]
  split_ifs with hα0
  · subst hα0
    have hω_pos : 0 < ω₂ := by simpa using hstrict
    rw [le_div_iff₀ hω_pos]
    linarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    rw [le_div_iff₀ (by positivity)]
    have hbound : (3 * α * ħ + ω₂) ^ 2 ≤ ω₂ ^ 2 + 12 * α * (E - E₀ + α * ħ ^ 2 / 4) := by
      nlinarith
    have hsqrt : 3 * α * ħ + ω₂ ≤ Real.sqrt (ω₂ ^ 2 + 12 * α * (E - E₀ + α * ħ ^ 2 / 4)) := by
      by_cases hsign : 0 ≤ 3 * α * ħ + ω₂
      · rw [← Real.sqrt_sq hsign]
        exact Real.sqrt_le_sqrt hbound
      · linarith [Real.sqrt_nonneg (ω₂ ^ 2 + 12 * α * (E - E₀ + α * ħ ^ 2 / 4))]
    linarith

theorem starveThreshold_nonneg {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hstrict : 0 < ω₂ ∨ 0 < α)
    (hinit : 0 ≤ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0) :
    0 ≤ starveThreshold E E₀ ħ ω₂ α := by
  have hge : 1 ≤ 2 * starveAction E E₀ ħ ω₂ α / ħ := by
    rw [one_le_div hħ]
    linarith [half_hbar_le_starveAction hħ hlam hα hb₂ hstrict hinit]
  rw [starveThreshold_def]
  exact div_nonneg (Real.arcosh_nonneg hge) (by norm_num)

/-- At the starvation threshold `s = starveThreshold E E₀ ħ ω₂ α`, the effective reactive energy
`⟨H_react⟩_s` vanishes exactly. -/
theorem anharmonicReactiveEnergy_starveThreshold {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hstrict : 0 < ω₂ ∨ 0 < α)
    (hinit : 0 ≤ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0) :
    anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ (starveThreshold E E₀ ħ ω₂ α) = 0 := by
  have hge_half := half_hbar_le_starveAction hħ hlam hα hb₂ hstrict hinit
  have hnum := init_num_nonneg hħ hlam hb₂ hinit
  have hge : 1 ≤ 2 * starveAction E E₀ ħ ω₂ α / ħ := by
    rw [one_le_div hħ]
    linarith
  have hJ : expectedBathAction ħ (starveThreshold E E₀ ħ ω₂ α) = starveAction E E₀ ħ ω₂ α := by
    rw [expectedBathAction_eq hħ.le, starveThreshold_def, mul_div_cancel₀ _ two_ne_zero,
      Real.cosh_arcosh hge]
    field_simp [hħ.ne']
  rw [anharmonicReactiveEnergy_eq hħ.le, hJ]
  have hroot : (E - E₀ + α * ħ ^ 2 / 4) - ω₂ * starveAction E E₀ ħ ω₂ α -
      3 * α * (starveAction E E₀ ħ ω₂ α) ^ 2 = 0 := by
    rw [starveAction_def]
    split_ifs with hα0
    · subst hα0
      have hω_pos : 0 < ω₂ := by simpa using hstrict
      field_simp [hω_pos.ne']
      ring
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hbound : (3 * α * ħ + ω₂) ^ 2 ≤ ω₂ ^ 2 + 12 * α * (E - E₀ + α * ħ ^ 2 / 4) := by
        nlinarith
      have hdisc_nonneg : 0 ≤ ω₂ ^ 2 + 12 * α * (E - E₀ + α * ħ ^ 2 / 4) :=
        (sq_nonneg (3 * α * ħ + ω₂)).trans hbound
      set D := ω₂ ^ 2 + 12 * α * (E - E₀ + α * ħ ^ 2 / 4)
      set S := Real.sqrt D
      have hsq : S ^ 2 = D := Real.sq_sqrt hdisc_nonneg
      calc
        E - E₀ + α * ħ ^ 2 / 4 - ω₂ * ((-ω₂ + S) / (6 * α)) -
            3 * α * ((-ω₂ + S) / (6 * α)) ^ 2 =
            (12 * α * (E - E₀ + α * ħ ^ 2 / 4) - 2 * ω₂ * (-ω₂ + S) - (-ω₂ + S) ^ 2) /
              (12 * α) := by
          field_simp [hα_pos.ne']
          ring
        _ = (D - S ^ 2) / (12 * α) := by dsimp only [D]; ring
        _ = 0 := by rw [hsq, sub_self, zero_div]
  rw [hroot, mul_zero, zero_div]

/-- Uniqueness of the nonnegative starvation threshold (`s_starve`): for `0 ≤ s`,
`⟨H_react⟩_s = 0 ↔ s = starveThreshold E E₀ ħ ω₂ α`. -/
theorem anharmonicReactiveEnergy_eq_zero_iff {E E₀ ħ lam ω₂ α b₂ s : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hω : 0 ≤ ω₂) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hstrict : 0 < ω₂ ∨ 0 < α)
    (hinit : 0 ≤ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0) (hs : 0 ≤ s) :
    anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s = 0 ↔
      s = starveThreshold E E₀ ħ ω₂ α := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h ▸ anharmonicReactiveEnergy_starveThreshold hħ hlam hα hb₂ hstrict hinit⟩
  exact (anharmonicReactiveEnergy_strictAntiOn_of_nonneg_init hħ hlam hω hα hb₂ hstrict
    hinit).injOn hs (starveThreshold_nonneg hħ hlam hα hb₂ hstrict hinit)
    (h.trans (anharmonicReactiveEnergy_starveThreshold hħ hlam hα hb₂ hstrict hinit).symm)

/-- Sign characterization below `s_starve`: for `0 ≤ s`, `0 < ⟨H_react⟩_s ↔ s < s_starve`. -/
theorem anharmonicReactiveEnergy_pos_iff {E E₀ ħ lam ω₂ α b₂ s : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hω : 0 ≤ ω₂) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hstrict : 0 < ω₂ ∨ 0 < α)
    (hinit : 0 ≤ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0) (hs : 0 ≤ s) :
    0 < anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s ↔
      s < starveThreshold E E₀ ħ ω₂ α := by
  have hanti := anharmonicReactiveEnergy_strictAntiOn_of_nonneg_init hħ hlam hω hα hb₂ hstrict hinit
  have hzero := anharmonicReactiveEnergy_starveThreshold hħ hlam hα hb₂ hstrict hinit
  have hs0 := starveThreshold_nonneg hħ hlam hα hb₂ hstrict hinit
  conv_lhs => rw [← hzero]
  exact hanti.lt_iff_gt (Set.mem_Ici.mpr hs0) (Set.mem_Ici.mpr hs)

/-- Sign characterization above `s_starve`: for `0 ≤ s`, `⟨H_react⟩_s < 0 ↔ s_starve < s`. -/
theorem anharmonicReactiveEnergy_neg_iff {E E₀ ħ lam ω₂ α b₂ s : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hω : 0 ≤ ω₂) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hstrict : 0 < ω₂ ∨ 0 < α)
    (hinit : 0 ≤ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0) (hs : 0 ≤ s) :
    anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s < 0 ↔
      starveThreshold E E₀ ħ ω₂ α < s := by
  have hanti := anharmonicReactiveEnergy_strictAntiOn_of_nonneg_init hħ hlam hω hα hb₂ hstrict hinit
  have hzero := anharmonicReactiveEnergy_starveThreshold hħ hlam hα hb₂ hstrict hinit
  have hs0 := starveThreshold_nonneg hħ hlam hα hb₂ hstrict hinit
  conv_lhs => rw [← hzero]
  exact hanti.lt_iff_gt (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr hs0)

private lemma tendsto_expectedBathAction_atTop {ħ : ℝ} (hħ : 0 < ħ) :
    Tendsto (expectedBathAction ħ) atTop atTop := by
  have h2 : Tendsto (fun s : ℝ ↦ 2 * s) atTop atTop := tendsto_id.const_mul_atTop zero_lt_two
  have h1 : Tendsto (fun s : ℝ ↦ Real.cosh (2 * s)) atTop atTop := Real.tendsto_cosh_atTop.comp h2
  have heq : expectedBathAction ħ = fun s : ℝ ↦ ħ / 2 * Real.cosh (2 * s) :=
    funext (expectedBathAction_eq hħ.le)
  rw [heq]
  exact h1.const_mul_atTop (half_pos hħ)

/-- Whenever `0 < α` (with `0 < ħ`, `0 < lam`, `0 ≤ b₂`), the effective reactive energy diverges
to `-∞` as `s → ∞`. -/
theorem tendsto_anharmonicReactiveEnergy_atTop {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 < α) (hb₂ : 0 ≤ b₂) :
    Tendsto (fun s ↦ anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s) atTop atBot := by
  let C := E - E₀ + α * ħ ^ 2 / 4
  let D := lam / (ħ / 2) + b₂
  have hD_pos : 0 < D := by positivity
  let c := lam * α / D
  have hc_pos : 0 < c := by positivity
  have hJ_tend := tendsto_expectedBathAction_atTop hħ
  rw [Filter.tendsto_atTop_atBot]
  intro b
  obtain ⟨S₁, hS₁⟩ := Filter.tendsto_atTop_atTop.mp hJ_tend (|C| / α + |ω₂| / α + 1)
  obtain ⟨S₂, hS₂⟩ := Filter.tendsto_atTop_atTop.mp hJ_tend ((-b) / c + 1)
  refine ⟨max S₁ S₂, fun s hs ↦ ?_⟩
  have hJ1 : |C| / α + |ω₂| / α + 1 ≤ expectedBathAction ħ s :=
    hS₁ s ((le_max_left S₁ S₂).trans hs)
  have hJ2 : (-b) / c + 1 ≤ expectedBathAction ħ s :=
    hS₂ s ((le_max_right S₁ S₂).trans hs)
  have hJ_pos : 0 < expectedBathAction ħ s := expectedBathAction_pos hħ s
  have hJ_half : ħ / 2 ≤ expectedBathAction ħ s := half_hbar_le_expectedBathAction hħ.le s
  have hC_le : C ≤ α * expectedBathAction ħ s ^ 2 := by
    have h1 : 1 ≤ expectedBathAction ħ s := by
      have : 0 ≤ |C| / α + |ω₂| / α := by positivity
      linarith
    have h2 : |C| / α ≤ expectedBathAction ħ s := by
      have : 0 ≤ |ω₂| / α := by positivity
      linarith
    have h3 : |C| ≤ α * expectedBathAction ħ s := (div_le_iff₀ hα).mp h2 |>.trans_eq (by ring)
    have h4 : α * expectedBathAction ħ s ≤ α * expectedBathAction ħ s ^ 2 := by
      nlinarith [mul_nonneg hα.le (by linarith : 0 ≤ expectedBathAction ħ s)]
    exact (le_abs_self C).trans (h3.trans h4)
  have hω_le : -ω₂ * expectedBathAction ħ s ≤ α * expectedBathAction ħ s ^ 2 := by
    have h1 : |ω₂| / α ≤ expectedBathAction ħ s := by
      have : 0 ≤ |C| / α := by positivity
      linarith
    have h2 : |ω₂| ≤ α * expectedBathAction ħ s := (div_le_iff₀ hα).mp h1 |>.trans_eq (by ring)
    have h3 : -ω₂ ≤ α * expectedBathAction ħ s := (neg_le_abs ω₂).trans h2
    nlinarith [hJ_pos]
  have hnum_le : C - ω₂ * expectedBathAction ħ s - 3 * α * expectedBathAction ħ s ^ 2 ≤
      -(α * expectedBathAction ħ s ^ 2) := by
    linarith
  have hdenom_pos : 0 < lam + b₂ * expectedBathAction ħ s := by positivity
  have hdenom_le : lam + b₂ * expectedBathAction ħ s ≤ D * expectedBathAction ħ s := by
    have hlam_le : lam ≤ lam / (ħ / 2) * expectedBathAction ħ s := by
      calc
        lam = lam / (ħ / 2) * (ħ / 2) := by field_simp [(half_pos hħ).ne']
        _ ≤ lam / (ħ / 2) * expectedBathAction ħ s :=
          mul_le_mul_of_nonneg_left hJ_half (by positivity)
    calc
      lam + b₂ * expectedBathAction ħ s ≤
          lam / (ħ / 2) * expectedBathAction ħ s + b₂ * expectedBathAction ħ s := by linarith
      _ = D * expectedBathAction ħ s := by dsimp only [D]; ring
  have hupper : anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s ≤
      -(c * expectedBathAction ħ s) := by
    rw [anharmonicReactiveEnergy_eq hħ.le]
    have hneg_num : lam * (C - ω₂ * expectedBathAction ħ s - 3 * α * expectedBathAction ħ s ^ 2) ≤
        -(lam * α * expectedBathAction ħ s ^ 2) := by
      nlinarith [hnum_le, hlam]
    have hdiv1 :
        lam * (C - ω₂ * expectedBathAction ħ s - 3 * α * expectedBathAction ħ s ^ 2) /
            (lam + b₂ * expectedBathAction ħ s) ≤
          (-(lam * α * expectedBathAction ħ s ^ 2)) / (lam + b₂ * expectedBathAction ħ s) :=
      div_le_div_of_nonneg_right hneg_num hdenom_pos.le
    have hdiv2 :
        (-(lam * α * expectedBathAction ħ s ^ 2)) / (lam + b₂ * expectedBathAction ħ s) ≤
          (-(lam * α * expectedBathAction ħ s ^ 2)) / (D * expectedBathAction ħ s) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
    have hdiv3 :
        (-(lam * α * expectedBathAction ħ s ^ 2)) / (D * expectedBathAction ħ s) =
          -(c * expectedBathAction ħ s) := by
      dsimp only [c]
      field_simp [hD_pos.ne', hJ_pos.ne']
    exact hdiv1.trans (hdiv2.trans_eq hdiv3)
  have hcb : -(c * expectedBathAction ħ s) ≤ b := by
    have : (-b) / c ≤ expectedBathAction ħ s := by linarith
    have : -b ≤ c * expectedBathAction ħ s := (div_le_iff₀ hc_pos).mp this |>.trans_eq (by ring)
    linarith
  exact hupper.trans hcb

/-- In the uncoupled harmonic limit (`α = 0`, `b₂ = 0`, `0 < ω₂`), `anharmonicReactiveEnergy`
also diverges to `-∞` as `s → ∞`. -/
theorem tendsto_anharmonicReactiveEnergy_atTop_of_linear {E E₀ ħ lam ω₂ : ℝ}
    (hħ : 0 < ħ) (hlam : lam ≠ 0) (hω : 0 < ω₂) :
    Tendsto (fun s ↦ anharmonicReactiveEnergy E E₀ ħ lam ω₂ 0 0 s) atTop atBot := by
  have heq : (fun s ↦ anharmonicReactiveEnergy E E₀ ħ lam ω₂ 0 0 s) =
      fun s ↦ (E - E₀) - ω₂ * expectedBathAction ħ s := by
    ext s
    rw [anharmonicReactiveEnergy_def]
    simp only [zero_mul, sub_zero, add_zero]
    rw [mul_div_cancel_left₀ _ hlam]
  rw [heq, Filter.tendsto_atTop_atBot]
  intro b
  have hJ_tend := tendsto_expectedBathAction_atTop hħ
  obtain ⟨S, hS⟩ := Filter.tendsto_atTop_atTop.mp hJ_tend ((E - E₀ - b) / ω₂)
  refine ⟨S, fun s hs ↦ ?_⟩
  have hmul : E - E₀ - b ≤ ω₂ * expectedBathAction ħ s := by
    calc
      E - E₀ - b = ω₂ * ((E - E₀ - b) / ω₂) := by field_simp [hω.ne']
      _ ≤ ω₂ * expectedBathAction ħ s := mul_le_mul_of_nonneg_left (hS s hs) hω.le
  linarith

end MonotonicityAndStarvation

/-! ### 5. Anharmonic QNF Transmission Diagnostic, Relative Suppression, and Physical Witness -/

section QNFTransmissionAndWitness

/-- Anharmonic QNF Kemble transmission diagnostic
`T_QNF(E, s) = [1 + exp (-(2π / (ħ * λ)) * ⟨H_react⟩_s)]⁻¹`. -/
def qnfTransmission (E E₀ ħ lam ω₂ α b₂ s : ℝ) : ℝ :=
  kembleFactor ħ lam (anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s)

theorem qnfTransmission_def (E E₀ ħ lam ω₂ α b₂ s : ℝ) :
    qnfTransmission E E₀ ħ lam ω₂ α b₂ s =
      kembleFactor ħ lam (anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s) := by
  rw [qnfTransmission]

theorem qnfTransmission_pos (E E₀ ħ lam ω₂ α b₂ s : ℝ) :
    0 < qnfTransmission E E₀ ħ lam ω₂ α b₂ s := by
  rw [qnfTransmission_def]
  exact kembleFactor_pos _ _ _

theorem qnfTransmission_lt_one (E E₀ ħ lam ω₂ α b₂ s : ℝ) :
    qnfTransmission E E₀ ħ lam ω₂ α b₂ s < 1 := by
  rw [qnfTransmission_def]
  exact kembleFactor_lt_one _ _ _

theorem qnfTransmission_neg {E E₀ ħ lam ω₂ α b₂ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    qnfTransmission E E₀ ħ lam ω₂ α b₂ (-s) = qnfTransmission E E₀ ħ lam ω₂ α b₂ s := by
  rw [qnfTransmission_def, qnfTransmission_def, anharmonicReactiveEnergy_neg hħ]

theorem qnfTransmission_le_exp (E E₀ ħ lam ω₂ α b₂ s : ℝ) :
    qnfTransmission E E₀ ħ lam ω₂ α b₂ s ≤
      Real.exp ((2 * Real.pi / (ħ * lam)) * anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ s) := by
  rw [qnfTransmission_def]
  exact kembleFactor_le_exp _ _ _

/-- **Strict squeezed-state suppression in the anharmonic QNF diagnostic**: `T_QNF(E, s)` is
strictly decreasing on `[0, ∞)` under the parameter assumptions of
`anharmonicReactiveEnergy_strictAntiOn`. -/
theorem qnfTransmission_strictAntiOn {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hslope_nonneg : 0 ≤ lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4))
    (hstrict : 0 < α ∨ 0 < lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4)) :
    StrictAntiOn (fun s ↦ qnfTransmission E E₀ ħ lam ω₂ α b₂ s) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only
  rw [qnfTransmission_def, qnfTransmission_def]
  exact kembleFactor_strictMono hħ hlam
    (anharmonicReactiveEnergy_strictAntiOn hħ hlam hα hb₂ hslope_nonneg hstrict hs₁ hs₂ hlt)

theorem tendsto_qnfTransmission_atTop {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 < α) (hb₂ : 0 ≤ b₂) :
    Tendsto (fun s ↦ qnfTransmission E E₀ ħ lam ω₂ α b₂ s) atTop (𝓝 0) :=
  (tendsto_kembleFactor_atBot hħ hlam).comp
    (tendsto_anharmonicReactiveEnergy_atTop hħ hlam hα hb₂)

theorem tendsto_qnfTransmission_atTop_of_linear {E E₀ ħ lam ω₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hω : 0 < ω₂) :
    Tendsto (fun s ↦ qnfTransmission E E₀ ħ lam ω₂ 0 0 s) atTop (𝓝 0) :=
  (tendsto_kembleFactor_atBot hħ hlam).comp
    (tendsto_anharmonicReactiveEnergy_atTop_of_linear hħ hlam.ne' hω)

/-- Relative squeeze suppression metric `S_QNF(E, s) = T_QNF(E, s) / T_QNF(E, 0)` (Fig. 2). -/
def relSuppressionQNF (E E₀ ħ lam ω₂ α b₂ s : ℝ) : ℝ :=
  relSuppression (fun E' s' ↦ qnfTransmission E' E₀ ħ lam ω₂ α b₂ s') E s

theorem relSuppressionQNF_def (E E₀ ħ lam ω₂ α b₂ s : ℝ) :
    relSuppressionQNF E E₀ ħ lam ω₂ α b₂ s =
      qnfTransmission E E₀ ħ lam ω₂ α b₂ s / qnfTransmission E E₀ ħ lam ω₂ α b₂ 0 := by
  rw [relSuppressionQNF, relSuppression_def]

@[simp]
theorem relSuppressionQNF_zero (E E₀ ħ lam ω₂ α b₂ : ℝ) :
    relSuppressionQNF E E₀ ħ lam ω₂ α b₂ 0 = 1 := by
  rw [relSuppressionQNF_def, div_self (qnfTransmission_pos _ _ _ _ _ _ _ _).ne']

theorem relSuppressionQNF_pos (E E₀ ħ lam ω₂ α b₂ s : ℝ) :
    0 < relSuppressionQNF E E₀ ħ lam ω₂ α b₂ s := by
  rw [relSuppressionQNF_def]
  exact div_pos (qnfTransmission_pos _ _ _ _ _ _ _ _) (qnfTransmission_pos _ _ _ _ _ _ _ _)

theorem relSuppressionQNF_neg {E E₀ ħ lam ω₂ α b₂ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    relSuppressionQNF E E₀ ħ lam ω₂ α b₂ (-s) = relSuppressionQNF E E₀ ħ lam ω₂ α b₂ s := by
  rw [relSuppressionQNF_def, relSuppressionQNF_def, qnfTransmission_neg hħ]

theorem relSuppressionQNF_strictAntiOn {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hslope_nonneg : 0 ≤ lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4))
    (hstrict : 0 < α ∨ 0 < lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4)) :
    StrictAntiOn (fun s ↦ relSuppressionQNF E E₀ ħ lam ω₂ α b₂ s) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only
  rw [relSuppressionQNF_def, relSuppressionQNF_def]
  exact div_lt_div_of_pos_right
    (qnfTransmission_strictAntiOn hħ hlam hα hb₂ hslope_nonneg hstrict hs₁ hs₂ hlt)
    (qnfTransmission_pos _ _ _ _ _ _ _ _)

theorem relSuppressionQNF_lt_one_of_ne_zero {E E₀ ħ lam ω₂ α b₂ s : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 ≤ α) (hb₂ : 0 ≤ b₂)
    (hslope_nonneg : 0 ≤ lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4))
    (hstrict : 0 < α ∨ 0 < lam * ω₂ + b₂ * (E - E₀ + α * ħ ^ 2 / 4)) (hs : s ≠ 0) :
    relSuppressionQNF E E₀ ħ lam ω₂ α b₂ s < 1 := by
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [← relSuppressionQNF_neg hħ.le]
    calc
      relSuppressionQNF E E₀ ħ lam ω₂ α b₂ (-s) < relSuppressionQNF E E₀ ħ lam ω₂ α b₂ 0 :=
        relSuppressionQNF_strictAntiOn hħ hlam hα hb₂ hslope_nonneg hstrict
          (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
      _ = 1 := relSuppressionQNF_zero _ _ _ _ _ _ _
  · calc
      relSuppressionQNF E E₀ ħ lam ω₂ α b₂ s < relSuppressionQNF E E₀ ħ lam ω₂ α b₂ 0 :=
        relSuppressionQNF_strictAntiOn hħ hlam hα hb₂ hslope_nonneg hstrict
          (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
      _ = 1 := relSuppressionQNF_zero _ _ _ _ _ _ _

theorem tendsto_relSuppressionQNF_atTop {E E₀ ħ lam ω₂ α b₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hα : 0 < α) (hb₂ : 0 ≤ b₂) :
    Tendsto (fun s ↦ relSuppressionQNF E E₀ ħ lam ω₂ α b₂ s) atTop (𝓝 0) := by
  simp_rw [relSuppressionQNF_def]
  simpa using (tendsto_qnfTransmission_atTop (E := E) (E₀ := E₀) (ω₂ := ω₂)
    hħ hlam hα hb₂).div_const (qnfTransmission E E₀ ħ lam ω₂ α b₂ 0)

theorem tendsto_relSuppressionQNF_atTop_of_linear {E E₀ ħ lam ω₂ : ℝ}
    (hħ : 0 < ħ) (hlam : 0 < lam) (hω : 0 < ω₂) :
    Tendsto (fun s ↦ relSuppressionQNF E E₀ ħ lam ω₂ 0 0 s) atTop (𝓝 0) := by
  simp_rw [relSuppressionQNF_def]
  simpa using (tendsto_qnfTransmission_atTop_of_linear (E := E) (E₀ := E₀)
    hħ hlam hω).div_const (qnfTransmission E E₀ ħ lam ω₂ 0 0 0)

/-- Non-vacuity witness on a non-degenerate anharmonic QNF parameter regime
(`ħ = 1, E₀ = 0, lam = 1, ω₂ = 1, α = 1 / 5, b₂ = 1 / 10, E = 10`) matching Figs. 1--2:
exhibiting strict positive initial reactive energy, positive starvation crossing `s_starve < 2`,
strictly negative reactive energy at `s = 2`, suppression `S_QNF(10, 2) < 1`, and a realizing
product-space phase-space state on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
theorem anharmonicSuppression_witness :
    let E : ℝ := 10
    let E₀ : ℝ := 0
    let ħ : ℝ := 1
    let lam : ℝ := 1
    let ω₂ : ℝ := 1
    let α : ℝ := 1 / 5
    let b₂ : ℝ := 1 / 10
    0 < anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0 ∧
    0 < starveThreshold E E₀ ħ ω₂ α ∧
    starveThreshold E E₀ ħ ω₂ α < 2 ∧
    anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ (starveThreshold E E₀ ħ ω₂ α) = 0 ∧
    anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 2 < 0 ∧
    relSuppressionQNF E E₀ ħ lam ω₂ α b₂ 2 < 1 ∧
    ∃ μ_react : Measure (ℝ × ℝ), IsProbabilityMeasure μ_react ∧
      Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ_react ∧
      (∫ w : (ℝ × ℝ) × (ℝ × ℝ),
          anharmonicQNF E₀ lam ω₂ α b₂ (w.1.1 * w.1.2) (bathAction w.2.1 w.2.2)
            ∂(μ_react.prod (squeezedWignerMeasure ħ 2)) = E) := by
  intro E E₀ ħ lam ω₂ α b₂
  have hħ : (0 : ℝ) < ħ := by norm_num [ħ]
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hω : (0 : ℝ) ≤ ω₂ := by norm_num [ω₂]
  have hα : (0 : ℝ) ≤ α := by norm_num [α]
  have hb₂ : (0 : ℝ) ≤ b₂ := by norm_num [b₂]
  have hinit_pos : 0 < anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 0 := by
    rw [anharmonicReactiveEnergy_eq hħ.le, expectedBathAction_eq hħ.le]
    norm_num [E, E₀, ħ, lam, ω₂, α, b₂]
  have hstarve0 : anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ (starveThreshold E E₀ ħ ω₂ α) = 0 :=
    anharmonicReactiveEnergy_starveThreshold hħ hlam hα hb₂ (Or.inr (by norm_num [α]))
      hinit_pos.le
  have hstarve_pos : 0 < starveThreshold E E₀ ħ ω₂ α := by
    exact (anharmonicReactiveEnergy_pos_iff hħ hlam hω hα hb₂ (Or.inr (by norm_num [α]))
      hinit_pos.le le_rfl).mp hinit_pos
  have h2_neg : anharmonicReactiveEnergy E E₀ ħ lam ω₂ α b₂ 2 < 0 := by
    rw [anharmonicReactiveEnergy_eq hħ.le, expectedBathAction_eq hħ.le]
    have h22 : (2 * (2 : ℝ)) = 4 := by norm_num
    rw [h22]
    have hexp4 : (20 : ℝ) < Real.exp 4 := by
      have he1 : (5 / 2 : ℝ) < Real.exp 1 := by
        calc
          (5 / 2 : ℝ) < 1 + 1 + 1 / 2 + 1 / 6 := by norm_num
          _ ≤ Real.exp 1 := by
            have := Real.sum_le_exp_of_nonneg (zero_le_one) 4
            simpa [Finset.sum_range_succ, Nat.factorial] using this
      have he2 : (25 / 4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      have he4_pow : (625 / 16 : ℝ) < Real.exp 1 ^ 4 := by nlinarith
      have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hcosh4 : (10 : ℝ) < Real.cosh 4 := by
      rw [Real.cosh_eq]
      have hpos_neg : 0 < Real.exp (-4) := Real.exp_pos _
      linarith
    have hden_pos : 0 < lam + b₂ * (ħ / 2 * Real.cosh 4) := by
      have hcosh_pos : 0 < Real.cosh 4 := Real.cosh_pos 4
      norm_num [lam, b₂, ħ]
      linarith
    refine div_neg_of_neg_of_pos ?_ hden_pos
    norm_num [E, E₀, ħ, lam, ω₂, α]
    nlinarith [sq_nonneg (Real.cosh 4 - 10)]
  have hstarve_lt2 : starveThreshold E E₀ ħ ω₂ α < 2 :=
    (anharmonicReactiveEnergy_neg_iff hħ hlam hω hα hb₂ (Or.inr (by norm_num [α]))
      hinit_pos.le (by norm_num)).mp h2_neg
  have hS_lt : relSuppressionQNF E E₀ ħ lam ω₂ α b₂ 2 < 1 :=
    relSuppressionQNF_lt_one_of_ne_zero hħ hlam hα hb₂
      (by norm_num [E, E₀, ħ, lam, ω₂, α, b₂]) (Or.inr (by norm_num [α])) two_ne_zero
  have hdenom2 : lam + b₂ * expectedBathAction ħ 2 ≠ 0 := by
    have := expectedBathAction_pos hħ 2
    positivity
  obtain ⟨μ, hprob, hint, hE, _⟩ :=
    exists_productState_anharmonicQNF_eq (E := E) (E₀ := E₀) (s := 2) hlam.ne' hdenom2
  exact ⟨hinit_pos, hstarve_pos, hstarve_lt2, hstarve0, h2_neg, hS_lt, μ, hprob, hint, hE⟩

end QNFTransmissionAndWitness

end Papers.arxiv_2604_10625
