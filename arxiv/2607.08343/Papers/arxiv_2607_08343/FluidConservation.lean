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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chaplygin Fluid Conservation Laws in Kantowski–Sachs Geometry

Formalizes the autonomous Kantowski–Sachs perfect-fluid conservation law and the generalized
and modified Chaplygin gas sectors from Section 3 (Subsection 3.1, Eqs. (22)–(33), and Table 1)
of `arXiv:2607.08343v2`.

## Main declarations

* `Papers.arxiv_2607_08343.IsKSFluidConservedOn`: time-domain fluid conservation equation
  $\dot{\rho} + (\dot{A}_2 / A_2 + 2 \dot{A}_3 / A_3)(\rho + p(\rho)) = 0$.
* `Papers.arxiv_2607_08343.IsVolumeConservedOn`: autonomous volume conservation ODE
  $V \rho'(V) = -(\rho(V) + p(\rho(V)))$ in terms of the anisotropic volume $V = A_2 A_3^2$.
* `Papers.arxiv_2607_08343.hasDerivAt_comp_volume_conservation`,
  `Papers.arxiv_2607_08343.isKSFluidConservedOn_of_isVolumeConservedOn`,
  `Papers.arxiv_2607_08343.hasDerivAt_comp_exp_of_isVolumeConservedOn`: chain-rule reductions
  between time-domain, volume-domain, and logarithmic-volume conservation equations.
* `Papers.arxiv_2607_08343.chaplyginPressure`, `Papers.arxiv_2607_08343.chaplyginDensityV`,
  `Papers.arxiv_2607_08343.chaplyginSoundSpeedSq`: generalized Chaplygin equation of state
  $p = -A / \rho^\alpha$, conserved density
  $\rho_{\mathrm{Ch}}(V) = [A + B V^{-(1+\alpha)}]^{1/(1+\alpha)}$, small-volume dustlike and
  large-volume cosmological-constant asymptotics, and squared sound speed
  $c_s^2 = \alpha A \rho^{-(1+\alpha)}$.
* `Papers.arxiv_2607_08343.modChaplyginPressure`,
  `Papers.arxiv_2607_08343.modChaplyginDensityV`,
  `Papers.arxiv_2607_08343.modChaplyginSoundSpeedSq`: modified Chaplygin equation of state
  $p = C\rho - A / \rho^\alpha$, conserved density
  $\rho_{\mathrm{MCG}}(V) = [A/(1+C) + B V^{-(1+C)(1+\alpha)}]^{1/(1+\alpha)}$, squared sound
  speed $c_s^2 = C + \alpha A \rho^{-(1+\alpha)}$, and continuous $C \to 0$ reduction to the
  generalized Chaplygin gas.

## Source correspondence

* Section 3, Subsection 3.1, Table 1:
  - Eq. (22) (`chaplygin_polytropic_KS_FTvarxiv.tex:461-464`): `IsKSFluidConservedOn`.
  - Eq. (23) (`chaplygin_polytropic_KS_FTvarxiv.tex:466-469`): `IsVolumeConservedOn`,
    `hasDerivAt_comp_volume_conservation`, `isKSFluidConservedOn_of_isVolumeConservedOn`,
    `hasDerivAt_comp_exp_of_isVolumeConservedOn`.
  - Eq. (24) (`chaplygin_polytropic_KS_FTvarxiv.tex:478-481`): `chaplyginPressure`,
    `chaplyginPressure_one`, `chaplyginPressure_zero`.
  - Eq. (25) (`chaplygin_polytropic_KS_FTvarxiv.tex:483-486`): `chaplyginDensityV`,
    `chaplyginDensityV_pos`, `rpow_chaplyginDensityV`, `hasDerivAt_chaplyginDensityV`,
    `mul_deriv_chaplyginDensityV`, `isVolumeConservedOn_chaplyginDensityV`,
    `tendsto_mul_chaplyginDensityV_nhdsWithin_zero`, `tendsto_chaplyginDensityV_atTop`,
    `tendsto_chaplyginPressure_comp_chaplyginDensityV_atTop`, `chaplyginSoundSpeedSq`,
    `hasDerivAt_chaplyginPressure`, `deriv_chaplyginPressure`, `chaplyginSoundSpeedSq_nonneg`.
  - Eq. (30) (`chaplygin_polytropic_KS_FTvarxiv.tex:513-516`): `modChaplyginPressure`,
    `modChaplyginPressure_zero`, `tendsto_modChaplyginPressure_zero`,
    `tendsto_modChaplyginPressure_div_atTop`.
  - Eq. (32) (`chaplygin_polytropic_KS_FTvarxiv.tex:522-526`): `modChaplyginDensityV`,
    `modChaplyginDensityV_zero`, `tendsto_modChaplyginDensityV_zero`, `modChaplyginDensityV_pos`,
    `hasDerivAt_modChaplyginDensityV`, `mul_deriv_modChaplyginDensityV`,
    `isVolumeConservedOn_modChaplyginDensityV`, `modChaplyginSoundSpeedSq`,
    `modChaplyginSoundSpeedSq_zero`, `tendsto_modChaplyginSoundSpeedSq_zero`,
    `hasDerivAt_modChaplyginPressure`, `deriv_modChaplyginPressure`.
-/

public section

namespace Papers.arxiv_2607_08343

/-! ### 1. Autonomous Fluid Conservation Law in Kantowski–Sachs Geometry -/

/-- Time-domain perfect-fluid conservation equation in Kantowski–Sachs geometry on a time set `I`:
$\dot{\rho}(t) + \left(\frac{\dot{A}_2(t)}{A_2(t)} + 2\frac{\dot{A}_3(t)}{A_3(t)}\right)
(\rho(t) + p(\rho(t))) = 0$ for all $t \in I$. -/
def IsKSFluidConservedOn (A₂ A₃ ρ p : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, deriv ρ t + (deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) * (ρ t + p (ρ t)) = 0

theorem isKSFluidConservedOn_def (A₂ A₃ ρ p : ℝ → ℝ) (I : Set ℝ) :
    IsKSFluidConservedOn A₂ A₃ ρ p I =
      ∀ t ∈ I, deriv ρ t + (deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) * (ρ t + p (ρ t)) = 0 :=
  by rfl

@[simp, grind =]
theorem isKSFluidConservedOn_iff {A₂ A₃ ρ p : ℝ → ℝ} {I : Set ℝ} :
    IsKSFluidConservedOn A₂ A₃ ρ p I ↔
      ∀ t ∈ I, deriv ρ t + (deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) * (ρ t + p (ρ t)) = 0 :=
  Iff.rfl

/-- Autonomous volume-parameterized fluid conservation equation on a volume domain `U`:
$\rho_V$ is differentiable at every $V \in U$ and satisfies
$V \frac{d\rho_V}{dV}(V) = -(\rho_V(V) + p(\rho_V(V)))$. -/
def IsVolumeConservedOn (ρV p : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ V ∈ U, DifferentiableAt ℝ ρV V ∧ V * deriv ρV V = -(ρV V + p (ρV V))

theorem isVolumeConservedOn_def (ρV p : ℝ → ℝ) (U : Set ℝ) :
    IsVolumeConservedOn ρV p U =
      ∀ V ∈ U, DifferentiableAt ℝ ρV V ∧ V * deriv ρV V = -(ρV V + p (ρV V)) :=
  by rfl

@[simp, grind =]
theorem isVolumeConservedOn_iff {ρV p : ℝ → ℝ} {U : Set ℝ} :
    IsVolumeConservedOn ρV p U ↔
      ∀ V ∈ U, DifferentiableAt ℝ ρV V ∧ V * deriv ρV V = -(ρV V + p (ρV V)) :=
  Iff.rfl

/-- Chain-rule reduction of the time derivative of $\rho(t) = \rho_V(A_2(t) A_3(t)^2)$ when
$\rho_V$ satisfies the autonomous volume conservation relation
$V \rho_V'(V) = -(\rho_V(V) + p(\rho_V(V)))$ at $V = A_2(t) A_3(t)^2$. -/
theorem hasDerivAt_comp_volume_conservation {A₂ A₃ ρV p : ℝ → ℝ} {t : ℝ}
    (h₂ : DifferentiableAt ℝ A₂ t) (h₃ : DifferentiableAt ℝ A₃ t)
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0)
    (hρ : DifferentiableAt ℝ ρV (A₂ t * (A₃ t) ^ 2))
    (hcons : (A₂ t * (A₃ t) ^ 2) * deriv ρV (A₂ t * (A₃ t) ^ 2) =
      -(ρV (A₂ t * (A₃ t) ^ 2) + p (ρV (A₂ t * (A₃ t) ^ 2)))) :
    HasDerivAt (fun s ↦ ρV (A₂ s * (A₃ s) ^ 2))
      (-(deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) *
        (ρV (A₂ t * (A₃ t) ^ 2) + p (ρV (A₂ t * (A₃ t) ^ 2)))) t := by
  have hV : HasDerivAt (fun s ↦ A₂ s * (A₃ s) ^ 2)
      (deriv A₂ t * (A₃ t) ^ 2 + A₂ t * (2 * (A₃ t) ^ (2 - 1) * deriv A₃ t)) t :=
    h₂.hasDerivAt.mul (h₃.hasDerivAt.pow 2)
  have hcomp : HasDerivAt (fun s ↦ ρV (A₂ s * (A₃ s) ^ 2))
      (deriv ρV (A₂ t * (A₃ t) ^ 2) *
        (deriv A₂ t * (A₃ t) ^ 2 + A₂ t * (2 * (A₃ t) ^ (2 - 1) * deriv A₃ t))) t :=
    HasDerivAt.comp t hρ.hasDerivAt hV
  refine hcomp.congr_deriv ?_
  have hfactor : deriv A₂ t * (A₃ t) ^ 2 + A₂ t * (2 * (A₃ t) ^ (2 - 1) * deriv A₃ t) =
      (A₂ t * (A₃ t) ^ 2) * (deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) := by
    have hpow : (A₃ t) ^ (2 - 1) = A₃ t := pow_one (A₃ t)
    rw [hpow]
    field_simp [hA₂, hA₃]
  calc
    deriv ρV (A₂ t * (A₃ t) ^ 2) *
        (deriv A₂ t * (A₃ t) ^ 2 + A₂ t * (2 * (A₃ t) ^ (2 - 1) * deriv A₃ t))
      = deriv ρV (A₂ t * (A₃ t) ^ 2) *
          ((A₂ t * (A₃ t) ^ 2) * (deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t))) := by
        rw [hfactor]
    _ = (deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) *
          ((A₂ t * (A₃ t) ^ 2) * deriv ρV (A₂ t * (A₃ t) ^ 2)) := by ring
    _ = (deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) *
          (-(ρV (A₂ t * (A₃ t) ^ 2) + p (ρV (A₂ t * (A₃ t) ^ 2)))) := by rw [hcons]
    _ = -(deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) *
          (ρV (A₂ t * (A₃ t) ^ 2) + p (ρV (A₂ t * (A₃ t) ^ 2))) := by ring

/-- Every solution $\rho_V$ of the autonomous volume conservation ODE on `U` induces a conserved
fluid density $\rho(t) = \rho_V(A_2(t) A_3(t)^2)$ on `I` whenever $V(t) = A_2(t) A_3(t)^2 \in U$
and the directional scale factors $A_2, A_3$ are differentiable and nonvanishing on `I`. -/
theorem isKSFluidConservedOn_of_isVolumeConservedOn {A₂ A₃ ρV p : ℝ → ℝ} {I U : Set ℝ}
    (hU : ∀ t ∈ I, A₂ t * (A₃ t) ^ 2 ∈ U)
    (h₂ : ∀ t ∈ I, DifferentiableAt ℝ A₂ t ∧ A₂ t ≠ 0)
    (h₃ : ∀ t ∈ I, DifferentiableAt ℝ A₃ t ∧ A₃ t ≠ 0)
    (hcons : IsVolumeConservedOn ρV p U) :
    IsKSFluidConservedOn A₂ A₃ (fun t ↦ ρV (A₂ t * (A₃ t) ^ 2)) p I := by
  intro t ht
  obtain ⟨h₂d, h₂ne⟩ := h₂ t ht
  obtain ⟨h₃d, h₃ne⟩ := h₃ t ht
  obtain ⟨hρd, hρeq⟩ := hcons (A₂ t * (A₃ t) ^ 2) (hU t ht)
  have hd := (hasDerivAt_comp_volume_conservation h₂d h₃d h₂ne h₃ne hρd hρeq).deriv
  rw [hd]
  ring

/-- Logarithmic-volume form $\frac{d}{du}\rho_V(e^u) = -(\rho_V(e^u) + p(\rho_V(e^u)))$ of the
autonomous volume conservation equation `IsVolumeConservedOn` under $V = e^u$. -/
theorem hasDerivAt_comp_exp_of_isVolumeConservedOn {ρV p : ℝ → ℝ} {U : Set ℝ} {u : ℝ}
    (hu : Real.exp u ∈ U) (hcons : IsVolumeConservedOn ρV p U) :
    HasDerivAt (fun x ↦ ρV (Real.exp x)) (-(ρV (Real.exp u) + p (ρV (Real.exp u)))) u := by
  obtain ⟨hρd, hρeq⟩ := hcons (Real.exp u) hu
  have hcomp : HasDerivAt (fun x ↦ ρV (Real.exp x)) (deriv ρV (Real.exp u) * Real.exp u) u :=
    HasDerivAt.comp u hρd.hasDerivAt (Real.hasDerivAt_exp u)
  refine hcomp.congr_deriv ?_
  rw [mul_comm, hρeq]

/-! ### 2. Generalized Chaplygin Gas -/

/-- Equation of state of the generalized Chaplygin gas: $p(\rho) = -A / \rho^\alpha$. -/
noncomputable def chaplyginPressure (A α ρ : ℝ) : ℝ := -A / ρ ^ α

theorem chaplyginPressure_def (A α ρ : ℝ) :
    chaplyginPressure A α ρ = -A / ρ ^ α :=
  by rfl

@[simp, grind =]
theorem chaplyginPressure_apply (A α ρ : ℝ) :
    chaplyginPressure A α ρ = -A / ρ ^ α :=
  by rfl

/-- For $\alpha = 1$, the generalized Chaplygin equation of state reduces to the original
Chaplygin gas $p(\rho) = -A / \rho$. -/
theorem chaplyginPressure_one (A : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    chaplyginPressure A 1 ρ = -A / ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp [chaplyginPressure]
  · rw [chaplyginPressure, Real.rpow_def_of_pos hρ_pos, mul_one, Real.exp_log hρ_pos]

/-- For $\alpha = 0$, the generalized Chaplygin equation of state gives a constant negative
pressure $p(\rho) = -A$. -/
theorem chaplyginPressure_zero (A ρ : ℝ) :
    chaplyginPressure A 0 ρ = -A := by
  simp [chaplyginPressure]

/-- Volume-parameterized conserved energy density of the generalized Chaplygin gas:
$\rho_{\mathrm{Ch}}(V) = [A + B V^{-(1+\alpha)}]^{1/(1+\alpha)}$. -/
noncomputable def chaplyginDensityV (A B α V : ℝ) : ℝ :=
  (A + B * V ^ (-(1 + α))) ^ (1 / (1 + α))

theorem chaplyginDensityV_def (A B α V : ℝ) :
    chaplyginDensityV A B α V = (A + B * V ^ (-(1 + α))) ^ (1 / (1 + α)) :=
  by rfl

@[simp, grind =]
theorem chaplyginDensityV_apply (A B α V : ℝ) :
    chaplyginDensityV A B α V = (A + B * V ^ (-(1 + α))) ^ (1 / (1 + α)) :=
  by rfl

/-- On any local volume branch where $A + B V^{-(1+\alpha)} > 0$, the generalized Chaplygin
density $\rho_{\mathrm{Ch}}(V)$ is strictly positive. -/
theorem chaplyginDensityV_pos {A B α V : ℝ} (hbranch : 0 < A + B * V ^ (-(1 + α))) :
    0 < chaplyginDensityV A B α V :=
  Real.rpow_pos_of_pos hbranch (1 / (1 + α))

/-- Raising the generalized Chaplygin density $\rho_{\mathrm{Ch}}(V)$ to the power
$1 + \alpha \neq 0$ on a nonnegative branch recovers $A + B V^{-(1+\alpha)}$. -/
theorem rpow_chaplyginDensityV {A B α V : ℝ}
    (hbranch : 0 ≤ A + B * V ^ (-(1 + α))) (hα : 1 + α ≠ 0) :
    (chaplyginDensityV A B α V) ^ (1 + α) = A + B * V ^ (-(1 + α)) := by
  rw [chaplyginDensityV, ← Real.rpow_mul hbranch, one_div_mul_cancel hα, Real.rpow_one]

/-- Algebraic helper relating $(u^{1/(1+\alpha) - 1})((1+C)u - A)$ to
$u^{1/(1+\alpha)} + (C u^{1/(1+\alpha)} - A / (u^{1/(1+\alpha)})^\alpha)$ for $u > 0$ and
$1 + \alpha \neq 0$. -/
private lemma rpow_sub_one_mul_linear {u C A α : ℝ} (hu : 0 < u) (hα : 1 + α ≠ 0) :
    u ^ (1 / (1 + α) - 1) * ((1 + C) * u - A) =
      u ^ (1 / (1 + α)) + (C * u ^ (1 / (1 + α)) - A / (u ^ (1 / (1 + α))) ^ α) := by
  have hu_mul : u ^ (1 / (1 + α) - 1) * u = u ^ (1 / (1 + α)) := by
    have h1 : u ^ (1 / (1 + α) - 1) * u = u ^ (1 / (1 + α) - 1) * u ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hu, sub_add_cancel]
  have hu_neg_alpha : u ^ (1 / (1 + α) - 1) = ((u ^ (1 / (1 + α))) ^ α)⁻¹ := by
    have hexp : 1 / (1 + α) - 1 = (1 / (1 + α)) * (-α) := by
      field_simp [hα]
      ring
    rw [hexp, Real.rpow_mul hu.le, Real.rpow_neg (Real.rpow_nonneg hu.le _)]
  calc
    u ^ (1 / (1 + α) - 1) * ((1 + C) * u - A)
      = (1 + C) * (u ^ (1 / (1 + α) - 1) * u) - A * u ^ (1 / (1 + α) - 1) := by ring
    _ = (1 + C) * u ^ (1 / (1 + α)) - A * ((u ^ (1 / (1 + α))) ^ α)⁻¹ := by
        rw [hu_mul, hu_neg_alpha]
    _ = u ^ (1 / (1 + α)) + (C * u ^ (1 / (1 + α)) - A / (u ^ (1 / (1 + α))) ^ α) := by ring

/-- Pointwise volume derivative of the generalized Chaplygin gas density $\rho_{\mathrm{Ch}}(V)$ on
a positive-density branch $V > 0$, $A + B V^{-(1+\alpha)} > 0$ with $1 + \alpha \neq 0$. -/
theorem hasDerivAt_chaplyginDensityV {A B α V : ℝ}
    (hV : 0 < V) (hα : 1 + α ≠ 0) (hbranch : 0 < A + B * V ^ (-(1 + α))) :
    HasDerivAt (chaplyginDensityV A B α)
      (-(chaplyginDensityV A B α V + chaplyginPressure A α (chaplyginDensityV A B α V)) / V) V := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 + α))) (-(1 + α) * V ^ (-(1 + α) - 1)) V := by
    simpa using Real.hasDerivAt_rpow_const (x := V) (p := -(1 + α)) (Or.inl hV.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ A + B * x ^ (-(1 + α)))
      (B * (-(1 + α) * V ^ (-(1 + α) - 1))) V := by
    simpa using (h1.const_mul B).const_add A
  have h3 := h2.rpow_const (p := 1 / (1 + α)) (Or.inl hbranch.ne')
  refine h3.congr_deriv ?_
  have hVpow : V ^ (-(1 + α) - 1) = V ^ (-(1 + α)) / V := by
    rw [Real.rpow_sub hV, Real.rpow_one]
  have hlin := rpow_sub_one_mul_linear (u := A + B * V ^ (-(1 + α))) (C := 0) (A := A)
    hbranch hα
  rw [chaplyginDensityV_apply, chaplyginPressure_apply, hVpow]
  have hsub : -A / ((A + B * V ^ (-(1 + α))) ^ (1 / (1 + α))) ^ α =
      0 * (A + B * V ^ (-(1 + α))) ^ (1 / (1 + α)) -
        A / ((A + B * V ^ (-(1 + α))) ^ (1 / (1 + α))) ^ α := by ring
  rw [hsub, ← hlin]
  field_simp [hα, hV.ne']
  ring

/-- The generalized Chaplygin density $\rho_{\mathrm{Ch}}(V)$ satisfies the autonomous volume
conservation equation
$V \rho_{\mathrm{Ch}}'(V) = -(\rho_{\mathrm{Ch}}(V) + p(\rho_{\mathrm{Ch}}(V)))$
at every $V > 0$ on a positive branch with $1 + \alpha \neq 0$. -/
theorem mul_deriv_chaplyginDensityV {A B α V : ℝ}
    (hV : 0 < V) (hα : 1 + α ≠ 0) (hbranch : 0 < A + B * V ^ (-(1 + α))) :
    V * deriv (chaplyginDensityV A B α) V =
      -(chaplyginDensityV A B α V + chaplyginPressure A α (chaplyginDensityV A B α V)) := by
  rw [(hasDerivAt_chaplyginDensityV hV hα hbranch).deriv, mul_div_cancel₀ _ hV.ne']

/-- The generalized Chaplygin gas satisfies `IsVolumeConservedOn` on any volume domain `U` where
$V > 0$ and $A + B V^{-(1+\alpha)} > 0$, provided $1 + \alpha \neq 0$. -/
theorem isVolumeConservedOn_chaplyginDensityV {A B α : ℝ} {U : Set ℝ}
    (hα : 1 + α ≠ 0) (hU : ∀ V ∈ U, 0 < V ∧ 0 < A + B * V ^ (-(1 + α))) :
    IsVolumeConservedOn (chaplyginDensityV A B α) (chaplyginPressure A α) U := by
  intro V hV
  obtain ⟨hVpos, hbranch⟩ := hU V hV
  exact ⟨(hasDerivAt_chaplyginDensityV hVpos hα hbranch).differentiableAt,
    mul_deriv_chaplyginDensityV hVpos hα hbranch⟩

/-- Small-volume dustlike limit of the generalized Chaplygin gas: for $\alpha > -1$ and $B > 0$,
$V \rho_{\mathrm{Ch}}(V) \to B^{1/(1+\alpha)}$ as $V \to 0^+$. -/
theorem tendsto_mul_chaplyginDensityV_nhdsWithin_zero {A B α : ℝ}
    (hα : -1 < α) (hB : 0 < B) :
    Filter.Tendsto (fun V ↦ V * chaplyginDensityV A B α V)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (B ^ (1 / (1 + α)))) := by
  have h1α : 0 < 1 + α := by linarith
  have hpow0 : Filter.Tendsto (fun V : ℝ ↦ V ^ (1 + α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.zero_rpow h1α.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuousAt_rpow_const 0 (1 + α) (Or.inr h1α.le)).tendsto)
  have hlin0 : Filter.Tendsto (fun V : ℝ ↦ A * V ^ (1 + α) + B)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds B) := by
    simpa using (hpow0.const_mul A).add_const B
  have hrpow : Filter.Tendsto (fun V : ℝ ↦ (A * V ^ (1 + α) + B) ^ (1 / (1 + α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (B ^ (1 / (1 + α)))) :=
    (Real.continuousAt_rpow_const B (1 / (1 + α)) (Or.inl hB.ne')).tendsto.comp hlin0
  refine hrpow.congr' ?_
  have hpos_ev : ∀ᶠ V in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < A * V ^ (1 + α) + B :=
    hlin0.eventually (lt_mem_nhds hB)
  have hV_ev : ∀ᶠ V in nhdsWithin (0 : ℝ) (Set.Ioi 0), V ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  filter_upwards [hpos_ev, hV_ev] with V hAB hV
  have hVneg_pos : 0 < V ^ (-(1 + α)) := Real.rpow_pos_of_pos hV (-(1 + α))
  have hfactor : A + B * V ^ (-(1 + α)) = V ^ (-(1 + α)) * (A * V ^ (1 + α) + B) := by
    have hmul : V ^ (-(1 + α)) * V ^ (1 + α) = 1 := by
      rw [← Real.rpow_add hV, neg_add_cancel, Real.rpow_zero]
    calc
      A + B * V ^ (-(1 + α))
        = A * (V ^ (-(1 + α)) * V ^ (1 + α)) + B * V ^ (-(1 + α)) := by rw [hmul, mul_one]
      _ = V ^ (-(1 + α)) * (A * V ^ (1 + α) + B) := by ring
  have hVinv : (V ^ (-(1 + α))) ^ (1 / (1 + α)) = V⁻¹ := by
    rw [← Real.rpow_mul hV.le, neg_mul, mul_one_div_cancel h1α.ne', Real.rpow_neg_one]
  rw [chaplyginDensityV_apply]
  rw [hfactor, Real.mul_rpow hVneg_pos.le hAB.le, hVinv, ← mul_assoc, mul_inv_cancel₀ hV.ne',
    one_mul]

/-- Large-volume cosmological-constant limit of the generalized Chaplygin gas energy density:
for $A > 0$ and $\alpha > -1$, $\rho_{\mathrm{Ch}}(V) \to A^{1/(1+\alpha)}$ as $V \to +\infty$. -/
theorem tendsto_chaplyginDensityV_atTop {A B α : ℝ}
    (hA : 0 < A) (hα : -1 < α) :
    Filter.Tendsto (chaplyginDensityV A B α) Filter.atTop (nhds (A ^ (1 / (1 + α)))) := by
  have h1α : 0 < 1 + α := by linarith
  have hpow : Filter.Tendsto (fun V : ℝ ↦ V ^ (-(1 + α))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop h1α
  have hlin : Filter.Tendsto (fun V : ℝ ↦ A + B * V ^ (-(1 + α))) Filter.atTop (nhds A) := by
    simpa using (hpow.const_mul B).const_add A
  exact (Real.continuousAt_rpow_const A (1 / (1 + α)) (Or.inl hA.ne')).tendsto.comp hlin

/-- Large-volume cosmological-constant limit of the generalized Chaplygin gas pressure:
for $A > 0$ and $\alpha > -1$, $p(\rho_{\mathrm{Ch}}(V)) \to -A^{1/(1+\alpha)}$ as
$V \to +\infty$. -/
theorem tendsto_chaplyginPressure_comp_chaplyginDensityV_atTop {A B α : ℝ}
    (hA : 0 < A) (hα : -1 < α) :
    Filter.Tendsto (fun V ↦ chaplyginPressure A α (chaplyginDensityV A B α V))
      Filter.atTop (nhds (-(A ^ (1 / (1 + α))))) := by
  have h1α : 0 < 1 + α := by linarith
  have hA_rpow_pos : 0 < A ^ (1 / (1 + α)) := Real.rpow_pos_of_pos hA _
  have hρ := tendsto_chaplyginDensityV_atTop (B := B) hA hα
  have hρ_alpha : Filter.Tendsto (fun V ↦ (chaplyginDensityV A B α V) ^ α)
      Filter.atTop (nhds ((A ^ (1 / (1 + α))) ^ α)) :=
    (Real.continuousAt_rpow_const _ α (Or.inl hA_rpow_pos.ne')).tendsto.comp hρ
  have hA_alpha_pos : 0 < (A ^ (1 / (1 + α))) ^ α := Real.rpow_pos_of_pos hA_rpow_pos α
  have hdiv : Filter.Tendsto (fun V ↦ chaplyginPressure A α (chaplyginDensityV A B α V))
      Filter.atTop (nhds (-A / (A ^ (1 / (1 + α))) ^ α)) :=
    tendsto_const_nhds.div hρ_alpha hA_alpha_pos.ne'
  have htarget : -A / (A ^ (1 / (1 + α))) ^ α = -(A ^ (1 / (1 + α))) := by
    have hmul : A ^ (1 / (1 + α)) * (A ^ (1 / (1 + α))) ^ α = A := by
      rw [← Real.rpow_mul hA.le, ← Real.rpow_add hA]
      have hexp : 1 / (1 + α) + 1 / (1 + α) * α = 1 := by
        field_simp [h1α.ne']
      rw [hexp, Real.rpow_one]
    rw [div_eq_iff hA_alpha_pos.ne']
    linarith [hmul]
  rwa [htarget] at hdiv

/-- Effective squared adiabatic sound speed of the generalized Chaplygin gas:
$c_s^2(\rho) = \alpha A \rho^{-(1+\alpha)}$. -/
noncomputable def chaplyginSoundSpeedSq (A α ρ : ℝ) : ℝ :=
  α * A * ρ ^ (-(1 + α))

theorem chaplyginSoundSpeedSq_def (A α ρ : ℝ) :
    chaplyginSoundSpeedSq A α ρ = α * A * ρ ^ (-(1 + α)) :=
  by rfl

@[simp, grind =]
theorem chaplyginSoundSpeedSq_apply (A α ρ : ℝ) :
    chaplyginSoundSpeedSq A α ρ = α * A * ρ ^ (-(1 + α)) :=
  by rfl

/-- Pointwise derivative $dp/d\rho = c_s^2(\rho)$ of the generalized Chaplygin pressure at any
positive density $\rho > 0$. -/
theorem hasDerivAt_chaplyginPressure {A α ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (chaplyginPressure A α) (chaplyginSoundSpeedSq A α ρ) ρ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-α)) (-α * ρ ^ (-α - 1)) ρ := by
    simpa using Real.hasDerivAt_rpow_const (x := ρ) (p := -α) (Or.inl hρ.ne')
  have h2 := h1.const_mul (-A)
  have hcongr : chaplyginPressure A α =ᶠ[nhds ρ] fun x ↦ -A * x ^ (-α) := by
    filter_upwards [lt_mem_nhds hρ] with x hx
    rw [chaplyginPressure_apply, Real.rpow_neg hx.le, div_eq_mul_inv]
  refine (h2.congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [chaplyginSoundSpeedSq_apply]
  have hexp : -α - 1 = -(1 + α) := by ring
  rw [hexp]
  ring

/-- The derivative of the generalized Chaplygin pressure with respect to $\rho > 0$ equals
`chaplyginSoundSpeedSq A α ρ`. -/
theorem deriv_chaplyginPressure {A α ρ : ℝ} (hρ : 0 < ρ) :
    deriv (chaplyginPressure A α) ρ = chaplyginSoundSpeedSq A α ρ :=
  (hasDerivAt_chaplyginPressure hρ).deriv

/-- For $A > 0$, $\alpha \ge 0$, and $\rho > 0$, the generalized Chaplygin squared sound speed is
nonnegative. -/
theorem chaplyginSoundSpeedSq_nonneg {A α ρ : ℝ}
    (hA : 0 < A) (hα : 0 ≤ α) (hρ : 0 < ρ) :
    0 ≤ chaplyginSoundSpeedSq A α ρ := by
  rw [chaplyginSoundSpeedSq_apply]
  exact mul_nonneg (mul_nonneg hα hA.le) (Real.rpow_nonneg hρ.le _)

/-! ### 3. Modified Chaplygin Gas -/

/-- Equation of state of the modified Chaplygin gas: $p(\rho) = C \rho - A / \rho^\alpha$. -/
noncomputable def modChaplyginPressure (C A α ρ : ℝ) : ℝ :=
  C * ρ - A / ρ ^ α

theorem modChaplyginPressure_def (C A α ρ : ℝ) :
    modChaplyginPressure C A α ρ = C * ρ - A / ρ ^ α :=
  by rfl

@[simp, grind =]
theorem modChaplyginPressure_apply (C A α ρ : ℝ) :
    modChaplyginPressure C A α ρ = C * ρ - A / ρ ^ α :=
  by rfl

/-- At $C = 0$, the modified Chaplygin pressure reduces to the generalized Chaplygin pressure. -/
theorem modChaplyginPressure_zero (A α ρ : ℝ) :
    modChaplyginPressure 0 A α ρ = chaplyginPressure A α ρ := by
  rw [modChaplyginPressure_apply, chaplyginPressure_apply]
  ring

/-- Continuous recovery of the generalized Chaplygin pressure from the modified Chaplygin
pressure in the limit $C \to 0$. -/
theorem tendsto_modChaplyginPressure_zero (A α ρ : ℝ) :
    Filter.Tendsto (fun C ↦ modChaplyginPressure C A α ρ) (nhds 0)
      (nhds (chaplyginPressure A α ρ)) := by
  have hcont : Continuous fun C : ℝ ↦ C * ρ - A / ρ ^ α :=
    (continuous_id.mul continuous_const).sub continuous_const
  have hlim : Filter.Tendsto (fun C : ℝ ↦ C * ρ - A / ρ ^ α) (nhds 0)
      (nhds ((0 : ℝ) * ρ - A / ρ ^ α)) := hcont.continuousAt.tendsto
  have hfun : (fun C : ℝ ↦ modChaplyginPressure C A α ρ) = fun C ↦ C * ρ - A / ρ ^ α :=
    funext (fun C ↦ modChaplyginPressure_apply C A α ρ)
  rw [hfun, chaplyginPressure_apply]
  simpa [neg_div] using hlim

/-- High-density barotropic dominance of the modified Chaplygin gas: for $C \neq 0$ and
$\alpha > -1$, $p(\rho) / (C \rho) \to 1$ as $\rho \to +\infty$. -/
theorem tendsto_modChaplyginPressure_div_atTop {C A α : ℝ} (hC : C ≠ 0) (hα : -1 < α) :
    Filter.Tendsto (fun ρ ↦ modChaplyginPressure C A α ρ / (C * ρ)) Filter.atTop (nhds 1) := by
  have h1α : 0 < 1 + α := by linarith
  have hpow : Filter.Tendsto (fun ρ : ℝ ↦ ρ ^ (-(1 + α))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop h1α
  have hlim : Filter.Tendsto (fun ρ : ℝ ↦ 1 - (A / C) * ρ ^ (-(1 + α))) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hpow.const_mul (A / C))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [modChaplyginPressure_apply, Real.rpow_neg hρ.le]
  have hρa : ρ ^ α ≠ 0 := (Real.rpow_pos_of_pos hρ α).ne'
  have hρ1a : (ρ ^ (1 + α))⁻¹ = ρ⁻¹ * (ρ ^ α)⁻¹ := by
    rw [Real.rpow_add hρ, Real.rpow_one, mul_inv]
  rw [hρ1a]
  field_simp [hC, hρ.ne', hρa]

/-- Volume-parameterized conserved energy density of the modified Chaplygin gas for $C \neq -1$:
$\rho_{\mathrm{MCG}}(V) = [A / (1 + C) + B V^{-(1 + C)(1 + \alpha)}]^{1 / (1 + \alpha)}$. -/
noncomputable def modChaplyginDensityV (C A B α V : ℝ) : ℝ :=
  (A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) ^ (1 / (1 + α))

theorem modChaplyginDensityV_def (C A B α V : ℝ) :
    modChaplyginDensityV C A B α V =
      (A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) ^ (1 / (1 + α)) :=
  by rfl

@[simp, grind =]
theorem modChaplyginDensityV_apply (C A B α V : ℝ) :
    modChaplyginDensityV C A B α V =
      (A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) ^ (1 / (1 + α)) :=
  by rfl

/-- At $C = 0$, the modified Chaplygin volume density reduces to the generalized Chaplygin volume
density. -/
theorem modChaplyginDensityV_zero (A B α V : ℝ) :
    modChaplyginDensityV 0 A B α V = chaplyginDensityV A B α V := by
  simp [modChaplyginDensityV, chaplyginDensityV]

/-- Continuous recovery of the generalized Chaplygin volume density from the modified Chaplygin
volume density in the limit $C \to 0$ on any positive volume branch $V > 0$ with
$A + B V^{-(1+\alpha)} > 0$. -/
theorem tendsto_modChaplyginDensityV_zero {A B α V : ℝ}
    (hV : 0 < V) (hbranch : 0 < A + B * V ^ (-(1 + α))) :
    Filter.Tendsto (fun C ↦ modChaplyginDensityV C A B α V) (nhds 0)
      (nhds (chaplyginDensityV A B α V)) := by
  have h1 : ContinuousAt (fun C : ℝ ↦ A / (1 + C)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have h2 : ContinuousAt (fun C : ℝ ↦ B * V ^ (-(1 + C) * (1 + α))) 0 := by
    have hexp : Continuous (fun C : ℝ ↦ -(1 + C) * (1 + α)) :=
      (continuous_const.add continuous_id).neg.mul continuous_const
    exact continuousAt_const.mul (ContinuousAt.rpow continuousAt_const hexp.continuousAt
      (Or.inl hV.ne'))
  have hsum : ContinuousAt (fun C : ℝ ↦ A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) 0 :=
    h1.add h2
  have hpos : A / (1 + (0 : ℝ)) + B * V ^ (-(1 + 0) * (1 + α)) ≠ 0 := by
    simpa using hbranch.ne'
  have hrpow : ContinuousAt (fun C ↦ modChaplyginDensityV C A B α V) 0 := by
    have hfun : (fun C ↦ modChaplyginDensityV C A B α V) =
        fun C ↦ (A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) ^ (1 / (1 + α)) :=
      funext (fun C ↦ modChaplyginDensityV_apply C A B α V)
    rw [hfun]
    exact hsum.rpow continuousAt_const (Or.inl hpos)
  simpa [modChaplyginDensityV_zero] using hrpow.tendsto

/-- On any local volume branch where $A / (1 + C) + B V^{-(1 + C)(1 + \alpha)} > 0$, the modified
Chaplygin density $\rho_{\mathrm{MCG}}(V)$ is strictly positive. -/
theorem modChaplyginDensityV_pos {C A B α V : ℝ}
    (hbranch : 0 < A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) :
    0 < modChaplyginDensityV C A B α V :=
  Real.rpow_pos_of_pos hbranch (1 / (1 + α))

/-- Pointwise volume derivative of the modified Chaplygin gas density $\rho_{\mathrm{MCG}}(V)$ on a
positive branch $V > 0$, $A/(1+C) + B V^{-(1+C)(1+\alpha)} > 0$ with $C \neq -1$ and
$1 + \alpha \neq 0$. -/
theorem hasDerivAt_modChaplyginDensityV {C A B α V : ℝ}
    (hV : 0 < V) (hC : C ≠ -1) (hα : 1 + α ≠ 0)
    (hbranch : 0 < A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) :
    HasDerivAt (modChaplyginDensityV C A B α)
      (-(modChaplyginDensityV C A B α V +
        modChaplyginPressure C A α (modChaplyginDensityV C A B α V)) / V) V := by
  have h1C : 1 + C ≠ 0 := by
    intro h
    apply hC
    linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 + C) * (1 + α)))
      ((-(1 + C) * (1 + α)) * V ^ (-(1 + C) * (1 + α) - 1)) V := by
    simpa using Real.hasDerivAt_rpow_const (x := V) (p := -(1 + C) * (1 + α)) (Or.inl hV.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ A / (1 + C) + B * x ^ (-(1 + C) * (1 + α)))
      (B * ((-(1 + C) * (1 + α)) * V ^ (-(1 + C) * (1 + α) - 1))) V := by
    simpa using (h1.const_mul B).const_add (A / (1 + C))
  have h3 := h2.rpow_const (p := 1 / (1 + α)) (Or.inl hbranch.ne')
  refine h3.congr_deriv ?_
  have hVpow : V ^ (-(1 + C) * (1 + α) - 1) = V ^ (-(1 + C) * (1 + α)) / V := by
    rw [Real.rpow_sub hV, Real.rpow_one]
  have hlin := rpow_sub_one_mul_linear
    (u := A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) (C := C) (A := A) hbranch hα
  rw [modChaplyginDensityV_apply, modChaplyginPressure_apply, hVpow, ← hlin]
  have hinner : (1 + C) * (A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) - A =
      (1 + C) * B * V ^ (-(1 + C) * (1 + α)) := by
    field_simp [h1C]
    ring
  rw [hinner]
  field_simp [hα, hV.ne']

/-- The modified Chaplygin density $\rho_{\mathrm{MCG}}(V)$ satisfies the autonomous volume
conservation equation
$V \rho_{\mathrm{MCG}}'(V) = -(\rho_{\mathrm{MCG}}(V) + p(\rho_{\mathrm{MCG}}(V)))$
at every $V > 0$ on a positive branch with $C \neq -1$ and $1 + \alpha \neq 0$. -/
theorem mul_deriv_modChaplyginDensityV {C A B α V : ℝ}
    (hV : 0 < V) (hC : C ≠ -1) (hα : 1 + α ≠ 0)
    (hbranch : 0 < A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) :
    V * deriv (modChaplyginDensityV C A B α) V =
      -(modChaplyginDensityV C A B α V +
        modChaplyginPressure C A α (modChaplyginDensityV C A B α V)) := by
  rw [(hasDerivAt_modChaplyginDensityV hV hC hα hbranch).deriv, mul_div_cancel₀ _ hV.ne']

/-- The modified Chaplygin gas satisfies `IsVolumeConservedOn` on any volume domain `U` where
$V > 0$ and $A/(1+C) + B V^{-(1+C)(1+\alpha)} > 0$, provided $C \neq -1$ and $1 + \alpha \neq 0$. -/
theorem isVolumeConservedOn_modChaplyginDensityV {C A B α : ℝ} {U : Set ℝ}
    (hC : C ≠ -1) (hα : 1 + α ≠ 0)
    (hU : ∀ V ∈ U, 0 < V ∧ 0 < A / (1 + C) + B * V ^ (-(1 + C) * (1 + α))) :
    IsVolumeConservedOn (modChaplyginDensityV C A B α) (modChaplyginPressure C A α) U := by
  intro V hV
  obtain ⟨hVpos, hbranch⟩ := hU V hV
  exact ⟨(hasDerivAt_modChaplyginDensityV hVpos hC hα hbranch).differentiableAt,
    mul_deriv_modChaplyginDensityV hVpos hC hα hbranch⟩

/-- Effective squared adiabatic sound speed of the modified Chaplygin gas:
$c_s^2(\rho) = C + \alpha A \rho^{-(1+\alpha)}$. -/
noncomputable def modChaplyginSoundSpeedSq (C A α ρ : ℝ) : ℝ :=
  C + α * A * ρ ^ (-(1 + α))

theorem modChaplyginSoundSpeedSq_def (C A α ρ : ℝ) :
    modChaplyginSoundSpeedSq C A α ρ = C + α * A * ρ ^ (-(1 + α)) :=
  by rfl

@[simp, grind =]
theorem modChaplyginSoundSpeedSq_apply (C A α ρ : ℝ) :
    modChaplyginSoundSpeedSq C A α ρ = C + α * A * ρ ^ (-(1 + α)) :=
  by rfl

/-- At $C = 0$, the modified Chaplygin squared sound speed reduces to the generalized Chaplygin
squared sound speed. -/
theorem modChaplyginSoundSpeedSq_zero (A α ρ : ℝ) :
    modChaplyginSoundSpeedSq 0 A α ρ = chaplyginSoundSpeedSq A α ρ := by
  simp [modChaplyginSoundSpeedSq, chaplyginSoundSpeedSq]

/-- Continuous recovery of the generalized Chaplygin squared sound speed from the modified
Chaplygin squared sound speed in the limit $C \to 0$. -/
theorem tendsto_modChaplyginSoundSpeedSq_zero (A α ρ : ℝ) :
    Filter.Tendsto (fun C ↦ modChaplyginSoundSpeedSq C A α ρ) (nhds 0)
      (nhds (chaplyginSoundSpeedSq A α ρ)) := by
  have hcont : Continuous fun C : ℝ ↦ C + α * A * ρ ^ (-(1 + α)) :=
    continuous_id.add continuous_const
  have hlim : Filter.Tendsto (fun C : ℝ ↦ C + α * A * ρ ^ (-(1 + α))) (nhds 0)
      (nhds ((0 : ℝ) + α * A * ρ ^ (-(1 + α)))) := hcont.continuousAt.tendsto
  have hfun : (fun C : ℝ ↦ modChaplyginSoundSpeedSq C A α ρ) =
      fun C ↦ C + α * A * ρ ^ (-(1 + α)) :=
    funext (fun C ↦ modChaplyginSoundSpeedSq_apply C A α ρ)
  rw [hfun, chaplyginSoundSpeedSq_apply]
  simpa using hlim

/-- Pointwise derivative $dp/d\rho = c_s^2(\rho)$ of the modified Chaplygin pressure at any
positive density $\rho > 0$. -/
theorem hasDerivAt_modChaplyginPressure {C A α ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (modChaplyginPressure C A α) (modChaplyginSoundSpeedSq C A α ρ) ρ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ C * x) C ρ := by
    simpa using (hasDerivAt_id ρ).const_mul C
  have h2 : HasDerivAt (fun x : ℝ ↦ C * x + chaplyginPressure A α x)
      (C + chaplyginSoundSpeedSq A α ρ) ρ :=
    h1.add (hasDerivAt_chaplyginPressure hρ)
  have hfun : modChaplyginPressure C A α = fun x ↦ C * x + chaplyginPressure A α x := by
    ext x
    rw [modChaplyginPressure_apply, chaplyginPressure_apply]
    ring
  rw [hfun, modChaplyginSoundSpeedSq_apply, ← chaplyginSoundSpeedSq_apply]
  exact h2

/-- The derivative of the modified Chaplygin pressure with respect to $\rho > 0$ equals
`modChaplyginSoundSpeedSq C A α ρ`. -/
theorem deriv_modChaplyginPressure {C A α ρ : ℝ} (hρ : 0 < ρ) :
    deriv (modChaplyginPressure C A α) ρ = modChaplyginSoundSpeedSq C A α ρ :=
  (hasDerivAt_modChaplyginPressure hρ).deriv

end Papers.arxiv_2607_08343
