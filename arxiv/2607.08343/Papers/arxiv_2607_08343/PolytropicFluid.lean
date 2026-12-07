module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Alexandre Landry,
  "Chaplygin and Polytropic Kantowski--Sachs Solutions in Teleparallel F(T) Gravity",
  arXiv:2607.08343 (v2), https://arxiv.org/abs/2607.08343v2.
Original paper copyright (c) 2026 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08343.FluidConservation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polytropic and Linear Barotropic Fluid Conservation Laws

Formalizes the polytropic fluid and linear barotropic limit from Section 3 (Subsection 3.2,
Eqs. (34)–(39), and Table 1) of `arXiv:2607.08343v2`.

## Main declarations

* `Papers.arxiv_2607_08343.polytropicPressure`,
  `Papers.arxiv_2607_08343.polytropicDensityV`,
  `Papers.arxiv_2607_08343.polytropicDensityIndexV`,
  `Papers.arxiv_2607_08343.polytropicSoundSpeedSq`: polytropic equation of state
  $p = K \rho^\Gamma$, volume-parameterized density profiles in $\Gamma$ and polytropic index
  $n = 1/(\Gamma - 1)$, and squared sound speed $c_s^2 = K \Gamma \rho^{\Gamma - 1}$.
* `Papers.arxiv_2607_08343.hasDerivAt_polytropicDensityV`,
  `Papers.arxiv_2607_08343.mul_deriv_polytropicDensityV`,
  `Papers.arxiv_2607_08343.isVolumeConservedOn_polytropicDensityV`,
  `Papers.arxiv_2607_08343.hasDerivAt_polytropicDensityV_two_sub`,
  `Papers.arxiv_2607_08343.mul_deriv_polytropicDensityV_two_sub`,
  `Papers.arxiv_2607_08343.isVolumeConservedOn_polytropicDensityV_two_sub`,
  `Papers.arxiv_2607_08343.mul_deriv_polytropicDensityV_ne_neg_add_polytropicPressure`:
  differential identities for the printed profile $[C V^{1-\Gamma} - K]^{1/(\Gamma-1)}$
  (satisfying the conjugate exponent $2 - \Gamma$) and the sign-corrected profile
  $[C V^{\Gamma-1} - K]^{1/(1-\Gamma)}$ (satisfying $\Gamma$), plus a concrete counterexample.
* `Papers.arxiv_2607_08343.barotropicPressure`,
  `Papers.arxiv_2607_08343.barotropicDensityV`,
  `Papers.arxiv_2607_08343.barotropicSoundSpeedSq`: linear barotropic limit $\Gamma = 1$,
  conservation proof, and gradient-stability criterion $c_s^2 \ge 0 \iff K\Gamma \ge 0$.

## Source correspondence

* Section 3, Subsection 3.2, Table 1:
  - Eq. (34) (`chaplygin_polytropic_KS_FTvarxiv.tex:539-542`): `polytropicPressure`,
    `polytropicSoundSpeedSq`, `hasDerivAt_polytropicPressure`, `deriv_polytropicPressure`,
    `polytropicSoundSpeedSq_nonneg_iff`.
  - Eqs. (35)--(36) (`chaplygin_polytropic_KS_FTvarxiv.tex:544-552`): `polytropicDensityV`,
    `polytropicDensityIndexV`, `polytropicDensityV_eq_polytropicDensityIndexV`,
    `polytropicDensityV_pos`, `hasDerivAt_polytropicDensityV`, `mul_deriv_polytropicDensityV`,
    `isVolumeConservedOn_polytropicDensityV`, `hasDerivAt_polytropicDensityV_two_sub`,
    `mul_deriv_polytropicDensityV_two_sub`, `isVolumeConservedOn_polytropicDensityV_two_sub`,
    `mul_deriv_polytropicDensityV_ne_neg_add_polytropicPressure`.
  - Eq. (37) (`chaplygin_polytropic_KS_FTvarxiv.tex:554-559`): `barotropicPressure`,
    `barotropicDensityV`, `barotropicSoundSpeedSq`, `polytropicPressure_one`,
    `polytropicSoundSpeedSq_one`, `hasDerivAt_barotropicDensityV`, `mul_deriv_barotropicDensityV`,
    `isVolumeConservedOn_barotropicDensityV`, `hasDerivAt_barotropicPressure`,
    `deriv_barotropicPressure`.

## Formalization Notes

* **Polytropic density exponent sign in Eqs. (35)--(36)**:
  The printed profile $\rho_{\mathrm{poly}}(V) = [C V^{1-\Gamma} - K]^{1/(\Gamma-1)} =
  [C V^{-1/n} - K]^n$ satisfies $V \rho'(V) = -(\rho + K \rho^{2-\Gamma})$ rather than
  $V \rho'(V) = -(\rho + K \rho^\Gamma)$ when $K \neq 0$ and $\Gamma \neq 1$
  (`mul_deriv_polytropicDensityV`, `mul_deriv_polytropicDensityV_ne_neg_add_polytropicPressure`).
  Replacing $\Gamma - 1$ by $1 - \Gamma$ in both exponents (equivalently evaluating
  `polytropicDensityV` at $2 - \Gamma$, yielding $[C V^{\Gamma-1} - K]^{1/(1-\Gamma)}$) recovers
  the exact solution of $V \rho'(V) = -(\rho + K \rho^\Gamma)$
  (`isVolumeConservedOn_polytropicDensityV_two_sub`).
-/

public section

namespace Papers.arxiv_2607_08343

/-! ### Polytropic Fluid and Linear Barotropic Limit -/

/-- Equation of state of a polytropic fluid with polytropic constant $K$ and adiabatic exponent
$\Gamma$: $p(\rho) = K \rho^\Gamma$. -/
noncomputable def polytropicPressure (K Γ ρ : ℝ) : ℝ :=
  K * ρ ^ Γ

theorem polytropicPressure_def (K Γ ρ : ℝ) :
    polytropicPressure K Γ ρ = K * ρ ^ Γ :=
  by rfl

@[simp, grind =]
theorem polytropicPressure_apply (K Γ ρ : ℝ) :
    polytropicPressure K Γ ρ = K * ρ ^ Γ :=
  by rfl

/-- Printed volume-parameterized polytropic density profile for $\Gamma \neq 1$:
$\rho_{\mathrm{poly}}(V) = [C V^{1-\Gamma} - K]^{1/(\Gamma-1)}$. -/
noncomputable def polytropicDensityV (C K Γ V : ℝ) : ℝ :=
  (C * V ^ (1 - Γ) - K) ^ (1 / (Γ - 1))

theorem polytropicDensityV_def (C K Γ V : ℝ) :
    polytropicDensityV C K Γ V = (C * V ^ (1 - Γ) - K) ^ (1 / (Γ - 1)) :=
  by rfl

@[simp, grind =]
theorem polytropicDensityV_apply (C K Γ V : ℝ) :
    polytropicDensityV C K Γ V = (C * V ^ (1 - Γ) - K) ^ (1 / (Γ - 1)) :=
  by rfl

/-- Volume-parameterized polytropic density profile expressed in terms of the polytropic index
$n = 1/(\Gamma - 1)$: $\rho_{\mathrm{poly}}(V) = [C V^{-1/n} - K]^n$. -/
noncomputable def polytropicDensityIndexV (C K n V : ℝ) : ℝ :=
  (C * V ^ (-1 / n) - K) ^ n

theorem polytropicDensityIndexV_def (C K n V : ℝ) :
    polytropicDensityIndexV C K n V = (C * V ^ (-1 / n) - K) ^ n :=
  by rfl

@[simp, grind =]
theorem polytropicDensityIndexV_apply (C K n V : ℝ) :
    polytropicDensityIndexV C K n V = (C * V ^ (-1 / n) - K) ^ n :=
  by rfl

/-- For $\Gamma = 1 + 1/n$ with $n \neq 0$, the $\Gamma$-parameterized polytropic density
`polytropicDensityV` coincides with the index-parameterized density `polytropicDensityIndexV`. -/
theorem polytropicDensityV_eq_polytropicDensityIndexV {C K n V : ℝ} (hn : n ≠ 0) :
    polytropicDensityV C K (1 + 1 / n) V = polytropicDensityIndexV C K n V := by
  have h1 : 1 - (1 + 1 / n) = -1 / n := by ring
  have h2 : 1 / (1 + 1 / n - 1) = n := by
    rw [add_sub_cancel_left, div_eq_iff (one_div_ne_zero hn), mul_one_div_cancel hn]
  rw [polytropicDensityV_apply, polytropicDensityIndexV_apply, h1, h2]

/-- On any local volume branch where $C V^{1-\Gamma} - K > 0$, the polytropic density
$\rho_{\mathrm{poly}}(V)$ is strictly positive. -/
theorem polytropicDensityV_pos {C K Γ V : ℝ} (hbranch : 0 < C * V ^ (1 - Γ) - K) :
    0 < polytropicDensityV C K Γ V :=
  Real.rpow_pos_of_pos hbranch (1 / (Γ - 1))

/-- Exact pointwise volume derivative of `polytropicDensityV C K Γ`: because the printed expression
$[C V^{1-\Gamma} - K]^{1/(\Gamma-1)}$ has $(1-\Gamma)$ inside and $1/(\Gamma-1)$ outside, it
satisfies the conservation ODE with conjugate polytropic exponent $2 - \Gamma$. -/
theorem hasDerivAt_polytropicDensityV {C K Γ V : ℝ}
    (hV : 0 < V) (hΓ : Γ ≠ 1) (hbranch : 0 < C * V ^ (1 - Γ) - K) :
    HasDerivAt (polytropicDensityV C K Γ)
      (-(polytropicDensityV C K Γ V +
        polytropicPressure K (2 - Γ) (polytropicDensityV C K Γ V)) / V) V := by
  have hΓ1 : Γ - 1 ≠ 0 := sub_ne_zero.mpr hΓ
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 - Γ)) ((1 - Γ) * V ^ (1 - Γ - 1)) V := by
    simpa using Real.hasDerivAt_rpow_const (x := V) (p := 1 - Γ) (Or.inl hV.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ C * x ^ (1 - Γ) - K)
      (C * ((1 - Γ) * V ^ (1 - Γ - 1))) V := by
    simpa using (h1.const_mul C).sub_const K
  have h3 := h2.rpow_const (p := 1 / (Γ - 1)) (Or.inl hbranch.ne')
  refine h3.congr_deriv ?_
  have hVpow : V ^ (1 - Γ - 1) = V ^ (1 - Γ) / V := by
    rw [Real.rpow_sub hV, Real.rpow_one]
  set u := C * V ^ (1 - Γ) - K
  have hu_mul : u ^ (1 / (Γ - 1) - 1) * u = u ^ (1 / (Γ - 1)) := by
    have h1' : u ^ (1 / (Γ - 1) - 1) * u = u ^ (1 / (Γ - 1) - 1) * u ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [h1', ← Real.rpow_add hbranch, sub_add_cancel]
  have hu_conj : u ^ (1 / (Γ - 1) - 1) = (u ^ (1 / (Γ - 1))) ^ (2 - Γ) := by
    have hexp : 1 / (Γ - 1) - 1 = (1 / (Γ - 1)) * (2 - Γ) := by
      field_simp [hΓ1]
      ring
    rw [hexp, Real.rpow_mul hbranch.le]
  have hlin : u ^ (1 / (Γ - 1) - 1) * (u + K) =
      u ^ (1 / (Γ - 1)) + K * (u ^ (1 / (Γ - 1))) ^ (2 - Γ) := by
    calc
      u ^ (1 / (Γ - 1) - 1) * (u + K)
        = u ^ (1 / (Γ - 1) - 1) * u + K * u ^ (1 / (Γ - 1) - 1) := by ring
      _ = u ^ (1 / (Γ - 1)) + K * (u ^ (1 / (Γ - 1))) ^ (2 - Γ) := by rw [hu_mul, hu_conj]
  rw [polytropicDensityV_apply, polytropicPressure_apply]
  change C * ((1 - Γ) * V ^ (1 - Γ - 1)) * (1 / (Γ - 1)) * u ^ (1 / (Γ - 1) - 1) =
    -(u ^ (1 / (Γ - 1)) + K * (u ^ (1 / (Γ - 1))) ^ (2 - Γ)) / V
  rw [hVpow, ← hlin]
  have huK : u + K = C * V ^ (1 - Γ) := sub_add_cancel (C * V ^ (1 - Γ)) K
  rw [huK]
  field_simp [hΓ1, hV.ne']
  ring

/-- Volume derivative relation for `polytropicDensityV C K Γ`:
$V \rho_{\mathrm{poly}}'(V) = -(\rho_{\mathrm{poly}}(V) + K \rho_{\mathrm{poly}}(V)^{2-\Gamma})$. -/
theorem mul_deriv_polytropicDensityV {C K Γ V : ℝ}
    (hV : 0 < V) (hΓ : Γ ≠ 1) (hbranch : 0 < C * V ^ (1 - Γ) - K) :
    V * deriv (polytropicDensityV C K Γ) V =
      -(polytropicDensityV C K Γ V +
        polytropicPressure K (2 - Γ) (polytropicDensityV C K Γ V)) := by
  rw [(hasDerivAt_polytropicDensityV hV hΓ hbranch).deriv, mul_div_cancel₀ _ hV.ne']

/-- The printed polytropic density `polytropicDensityV C K Γ` satisfies `IsVolumeConservedOn` with
conjugate polytropic pressure `polytropicPressure K (2 - Γ)` on any positive volume branch `U` with
$\Gamma \neq 1$. -/
theorem isVolumeConservedOn_polytropicDensityV {C K Γ : ℝ} {U : Set ℝ}
    (hΓ : Γ ≠ 1) (hU : ∀ V ∈ U, 0 < V ∧ 0 < C * V ^ (1 - Γ) - K) :
    IsVolumeConservedOn (polytropicDensityV C K Γ) (polytropicPressure K (2 - Γ)) U := by
  rw [isVolumeConservedOn_iff]
  intro V hV
  obtain ⟨hVpos, hbranch⟩ := hU V hV
  exact ⟨(hasDerivAt_polytropicDensityV hVpos hΓ hbranch).differentiableAt,
    mul_deriv_polytropicDensityV hVpos hΓ hbranch⟩

/-- Sign-corrected polytropic density profile `polytropicDensityV C K (2 - Γ)` (which equals
$[C V^{\Gamma-1} - K]^{1/(1-\Gamma)}$): its volume derivative satisfies the conservation ODE for
the original polytropic pressure $p(\rho) = K \rho^\Gamma$. -/
theorem hasDerivAt_polytropicDensityV_two_sub {C K Γ V : ℝ}
    (hV : 0 < V) (hΓ : Γ ≠ 1) (hbranch : 0 < C * V ^ (Γ - 1) - K) :
    HasDerivAt (polytropicDensityV C K (2 - Γ))
      (-(polytropicDensityV C K (2 - Γ) V +
        polytropicPressure K Γ (polytropicDensityV C K (2 - Γ) V)) / V) V := by
  have h2Γ : 2 - Γ ≠ 1 := by
    intro h
    apply hΓ
    linarith
  have h1 : 1 - (2 - Γ) = Γ - 1 := by ring
  have h2 : 2 - (2 - Γ) = Γ := by ring
  have hbranch' : 0 < C * V ^ (1 - (2 - Γ)) - K := by rwa [h1]
  simpa [h2] using hasDerivAt_polytropicDensityV hV h2Γ hbranch'

/-- Volume conservation identity $V \rho'(V) = -(\rho(V) + K \rho(V)^\Gamma)$ for the
sign-corrected polytropic density profile `polytropicDensityV C K (2 - Γ)`. -/
theorem mul_deriv_polytropicDensityV_two_sub {C K Γ V : ℝ}
    (hV : 0 < V) (hΓ : Γ ≠ 1) (hbranch : 0 < C * V ^ (Γ - 1) - K) :
    V * deriv (polytropicDensityV C K (2 - Γ)) V =
      -(polytropicDensityV C K (2 - Γ) V +
        polytropicPressure K Γ (polytropicDensityV C K (2 - Γ) V)) := by
  rw [(hasDerivAt_polytropicDensityV_two_sub hV hΓ hbranch).deriv, mul_div_cancel₀ _ hV.ne']

/-- The sign-corrected polytropic density `polytropicDensityV C K (2 - Γ)` satisfies
`IsVolumeConservedOn` for `polytropicPressure K Γ` on any volume domain `U` where $V > 0$ and
$C V^{\Gamma - 1} - K > 0$, provided $\Gamma \neq 1$. -/
theorem isVolumeConservedOn_polytropicDensityV_two_sub {C K Γ : ℝ} {U : Set ℝ}
    (hΓ : Γ ≠ 1) (hU : ∀ V ∈ U, 0 < V ∧ 0 < C * V ^ (Γ - 1) - K) :
    IsVolumeConservedOn (polytropicDensityV C K (2 - Γ)) (polytropicPressure K Γ) U := by
  rw [isVolumeConservedOn_iff]
  intro V hV
  obtain ⟨hVpos, hbranch⟩ := hU V hV
  exact ⟨(hasDerivAt_polytropicDensityV_two_sub hVpos hΓ hbranch).differentiableAt,
    mul_deriv_polytropicDensityV_two_sub hVpos hΓ hbranch⟩

/-- Explicit witness demonstrating that for $C = 3, K = 1, \Gamma = 2, V = 1$, all positivity and
nondegeneracy hypotheses ($V > 0$, $\Gamma \neq 1$, $C V^{1-\Gamma} - K > 0$) hold, yet the
printed profile `polytropicDensityV C K Γ` does not satisfy
$V \rho'(V) = -(\rho(V) + K \rho(V)^\Gamma)$. -/
theorem mul_deriv_polytropicDensityV_ne_neg_add_polytropicPressure :
    let C : ℝ := 3
    let K : ℝ := 1
    let Γ : ℝ := 2
    let V : ℝ := 1
    0 < V ∧ Γ ≠ 1 ∧ 0 < C * V ^ (1 - Γ) - K ∧
      V * deriv (polytropicDensityV C K Γ) V ≠
        -(polytropicDensityV C K Γ V +
          polytropicPressure K Γ (polytropicDensityV C K Γ V)) := by
  dsimp
  have hV : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (2 : ℝ) ≠ 1 := by norm_num
  have hbranch : (0 : ℝ) < 3 * (1 : ℝ) ^ (1 - (2 : ℝ)) - 1 := by norm_num
  refine ⟨hV, hΓ, hbranch, ?_⟩
  rw [mul_deriv_polytropicDensityV hV hΓ hbranch]
  norm_num [polytropicDensityV, polytropicPressure]

/-- Linear barotropic equation of state ($\Gamma = 1$ limit): $p(\rho) = K \rho$. -/
def barotropicPressure (K ρ : ℝ) : ℝ := K * ρ

theorem barotropicPressure_def (K ρ : ℝ) :
    barotropicPressure K ρ = K * ρ :=
  by rfl

@[simp, grind =]
theorem barotropicPressure_apply (K ρ : ℝ) :
    barotropicPressure K ρ = K * ρ :=
  by rfl

/-- Volume-parameterized conserved energy density in the linear barotropic limit $\Gamma = 1$:
$\rho(V) = \rho_0 V^{-(1 + K)}$. -/
noncomputable def barotropicDensityV (ρ₀ K V : ℝ) : ℝ :=
  ρ₀ * V ^ (-(1 + K))

theorem barotropicDensityV_def (ρ₀ K V : ℝ) :
    barotropicDensityV ρ₀ K V = ρ₀ * V ^ (-(1 + K)) :=
  by rfl

@[simp, grind =]
theorem barotropicDensityV_apply (ρ₀ K V : ℝ) :
    barotropicDensityV ρ₀ K V = ρ₀ * V ^ (-(1 + K)) :=
  by rfl

/-- At $\Gamma = 1$, the polytropic equation of state $p(\rho) = K \rho^\Gamma$ reduces to the
linear barotropic equation of state $p(\rho) = K \rho$ for all $\rho \ge 0$. -/
theorem polytropicPressure_one (K : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    polytropicPressure K 1 ρ = barotropicPressure K ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp [polytropicPressure, barotropicPressure]
  · rw [polytropicPressure, barotropicPressure, Real.rpow_def_of_pos hρ_pos, mul_one,
      Real.exp_log hρ_pos]

/-- Pointwise volume derivative of the linear barotropic density $\rho(V) = \rho_0 V^{-(1+K)}$ at
any $V > 0$. -/
theorem hasDerivAt_barotropicDensityV {ρ₀ K V : ℝ} (hV : 0 < V) :
    HasDerivAt (barotropicDensityV ρ₀ K)
      (-(barotropicDensityV ρ₀ K V + barotropicPressure K (barotropicDensityV ρ₀ K V)) / V) V := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 + K))) (-(1 + K) * V ^ (-(1 + K) - 1)) V := by
    simpa using Real.hasDerivAt_rpow_const (x := V) (p := -(1 + K)) (Or.inl hV.ne')
  have h2 : HasDerivAt (barotropicDensityV ρ₀ K) (ρ₀ * (-(1 + K) * V ^ (-(1 + K) - 1))) V :=
    h1.const_mul ρ₀
  refine h2.congr_deriv ?_
  rw [barotropicDensityV_apply, barotropicPressure_apply, Real.rpow_sub hV, Real.rpow_one]
  ring

/-- The linear barotropic density $\rho(V) = \rho_0 V^{-(1+K)}$ satisfies the autonomous volume
conservation equation $V \rho'(V) = -(\rho(V) + K \rho(V))$ for all $V > 0$. -/
theorem mul_deriv_barotropicDensityV {ρ₀ K V : ℝ} (hV : 0 < V) :
    V * deriv (barotropicDensityV ρ₀ K) V =
      -(barotropicDensityV ρ₀ K V + barotropicPressure K (barotropicDensityV ρ₀ K V)) := by
  rw [(hasDerivAt_barotropicDensityV hV).deriv, mul_div_cancel₀ _ hV.ne']

/-- The linear barotropic density satisfies `IsVolumeConservedOn` on any positive volume domain
`U`. -/
theorem isVolumeConservedOn_barotropicDensityV (ρ₀ K : ℝ) {U : Set ℝ}
    (hU : ∀ V ∈ U, 0 < V) :
    IsVolumeConservedOn (barotropicDensityV ρ₀ K) (barotropicPressure K) U := by
  rw [isVolumeConservedOn_iff]
  intro V hV
  have hVpos := hU V hV
  exact ⟨(hasDerivAt_barotropicDensityV hVpos).differentiableAt,
    mul_deriv_barotropicDensityV hVpos⟩

/-- Effective squared adiabatic sound speed of a polytropic fluid:
$c_s^2(\rho) = K \Gamma \rho^{\Gamma - 1}$. -/
noncomputable def polytropicSoundSpeedSq (K Γ ρ : ℝ) : ℝ :=
  K * Γ * ρ ^ (Γ - 1)

theorem polytropicSoundSpeedSq_def (K Γ ρ : ℝ) :
    polytropicSoundSpeedSq K Γ ρ = K * Γ * ρ ^ (Γ - 1) :=
  by rfl

@[simp, grind =]
theorem polytropicSoundSpeedSq_apply (K Γ ρ : ℝ) :
    polytropicSoundSpeedSq K Γ ρ = K * Γ * ρ ^ (Γ - 1) :=
  by rfl

/-- Effective squared adiabatic sound speed in the linear barotropic limit $\Gamma = 1$:
$c_s^2 = K$. -/
def barotropicSoundSpeedSq (K : ℝ) : ℝ := K

theorem barotropicSoundSpeedSq_def (K : ℝ) :
    barotropicSoundSpeedSq K = K :=
  by rfl

@[simp, grind =]
theorem barotropicSoundSpeedSq_apply (K : ℝ) :
    barotropicSoundSpeedSq K = K :=
  by rfl

/-- Pointwise derivative $dp/d\rho = c_s^2(\rho)$ of the polytropic pressure at any positive
density $\rho > 0$. -/
theorem hasDerivAt_polytropicPressure {K Γ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (polytropicPressure K Γ) (polytropicSoundSpeedSq K Γ ρ) ρ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ Γ) (Γ * ρ ^ (Γ - 1)) ρ := by
    simpa using Real.hasDerivAt_rpow_const (x := ρ) (p := Γ) (Or.inl hρ.ne')
  have h2 : HasDerivAt (polytropicPressure K Γ) (K * (Γ * ρ ^ (Γ - 1))) ρ :=
    h1.const_mul K
  refine h2.congr_deriv ?_
  rw [polytropicSoundSpeedSq_apply]
  ring

/-- The derivative of the polytropic pressure with respect to $\rho > 0$ equals
`polytropicSoundSpeedSq K Γ ρ`. -/
theorem deriv_polytropicPressure {K Γ ρ : ℝ} (hρ : 0 < ρ) :
    deriv (polytropicPressure K Γ) ρ = polytropicSoundSpeedSq K Γ ρ :=
  (hasDerivAt_polytropicPressure hρ).deriv

/-- Pointwise derivative $dp/d\rho = K$ of the linear barotropic pressure at any density $\rho$. -/
theorem hasDerivAt_barotropicPressure (K ρ : ℝ) :
    HasDerivAt (barotropicPressure K) (barotropicSoundSpeedSq K) ρ := by
  have h1 : HasDerivAt (barotropicPressure K) (K * 1) ρ :=
    (hasDerivAt_id ρ).const_mul K
  refine h1.congr_deriv ?_
  rw [barotropicSoundSpeedSq_apply, mul_one]

/-- The derivative of the linear barotropic pressure with respect to $\rho$ equals
`barotropicSoundSpeedSq K`. -/
theorem deriv_barotropicPressure (K ρ : ℝ) :
    deriv (barotropicPressure K) ρ = barotropicSoundSpeedSq K :=
  (hasDerivAt_barotropicPressure K ρ).deriv

/-- At $\Gamma = 1$, the polytropic squared sound speed reduces to the constant barotropic squared
sound speed $K$. -/
theorem polytropicSoundSpeedSq_one (K ρ : ℝ) :
    polytropicSoundSpeedSq K 1 ρ = barotropicSoundSpeedSq K := by
  simp [polytropicSoundSpeedSq, barotropicSoundSpeedSq]

/-- On any positive-density branch ($\rho > 0$), the polytropic squared sound speed is nonnegative
if and only if $K \Gamma \ge 0$. -/
theorem polytropicSoundSpeedSq_nonneg_iff {K Γ ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ polytropicSoundSpeedSq K Γ ρ ↔ 0 ≤ K * Γ := by
  rw [polytropicSoundSpeedSq_apply]
  exact mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hρ (Γ - 1))

end Papers.arxiv_2607_08343
