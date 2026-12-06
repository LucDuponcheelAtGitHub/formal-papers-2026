module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IsothermalFlow.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Isothermal Euler System and Lax Curve Definitions

Core definitions for the one-dimensional isothermal Euler system, distributional weak and
Lax-Kružkov entropy solutions, rarefaction and Hugoniot shock curves, forward and backward Lax
curves, and canonical phase-space intersection states, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».stateDomain`, `riemannDomain`: physical phase space
  $\Omega = \{(\rho, q) \in \mathbb{R}^2 : \rho > 0\}$ and $\mathsf{D} = \Omega \times \Omega$.
* `Papers.«arxiv-2610.18242».pressure`, `dynamicPressure`, `velocity`, `eulerFlux`,
  `charSpeed`: isothermal pressure $p(\rho) = a^2 \rho$, dynamic pressure
  $P(\rho, q) = q^2 / \rho + a^2 \rho$, velocity $v(\rho, q) = q / \rho$, flux $f$, and
  characteristic speeds $\lambda_i(u) = v(u) + (-1)^i a$.
* `Papers.«arxiv-2610.18242».IsWeakSolution`, `IsEntropySolution`: distributional weak and
  entropy solutions of the isothermal Euler Cauchy problem in
  $\mathbf{C^0}([0, +\infty); \mathbf{BV}_{\mathrm{loc}}(\mathbb{R}; \Omega))$.
* `Papers.«arxiv-2610.18242».rarefactionCurve`, `shockCurve`, `forwardLaxCurve`,
  `backwardLaxCurve`, `shockSpeed`: rarefaction, shock, and forward/backward Lax curves together
  with their phase-space graphs and intersection states (`maxFlowState`, `laxIntersectionState`,
  `hatState`, `checkState`, `sonicState`).

## Source correspondence

* `arXiv:2610.18242v1`, Section 2.1–2.2 (`\label{s:basic}`): `\label{e:system}`, `\label{e:v}`,
  `\label{d:weak}`, `\label{e:wcond}`, `\label{e:RH1}`, `\label{e:RH2}`, `\label{d:entro}`,
  `\label{e:econd}`, `\label{e:laxRS}`, `\label{d:notation}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff

/-! ### Section 2.1: Isothermal Euler system and weak/entropy solutions -/

/-- Physical state space $\Omega = \{(\rho, q) \in \mathbb{R}^2 : \rho > 0\}$ with positive gas
density $\rho$ and momentum $q$. -/
def stateDomain : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | 0 < u.1}

theorem stateDomain_def : stateDomain = {u : ℝ × ℝ | 0 < u.1} := by rfl

@[simp]
theorem mem_stateDomain_iff {u : ℝ × ℝ} : u ∈ stateDomain ↔ 0 < u.1 := by rfl

/-- Riemann data domain $\mathsf{D} = \Omega \times \Omega$. -/
def riemannDomain : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  stateDomain ×ˢ stateDomain

theorem riemannDomain_def : riemannDomain = stateDomain ×ˢ stateDomain := by rfl

@[simp]
theorem mem_riemannDomain_iff {p : (ℝ × ℝ) × (ℝ × ℝ)} :
    p ∈ riemannDomain ↔ p.1 ∈ stateDomain ∧ p.2 ∈ stateDomain := by rfl

/-- Isothermal pressure law $p(\rho) = a^2 \rho$ with sound speed $a$. -/
def pressure (a ρ : ℝ) : ℝ :=
  a ^ 2 * ρ

theorem pressure_def (a ρ : ℝ) : pressure a ρ = a ^ 2 * ρ := by rfl

@[simp]
theorem pressure_apply (a ρ : ℝ) : pressure a ρ = a ^ 2 * ρ := by rfl

/-- Dynamic pressure $P(\rho, q) = q^2 / \rho + a^2 \rho$. -/
def dynamicPressure (a : ℝ) (u : ℝ × ℝ) : ℝ :=
  u.2 ^ 2 / u.1 + pressure a u.1

theorem dynamicPressure_def (a : ℝ) (u : ℝ × ℝ) :
    dynamicPressure a u = u.2 ^ 2 / u.1 + pressure a u.1 := by rfl

@[simp]
theorem dynamicPressure_apply (a : ℝ) (u : ℝ × ℝ) :
    dynamicPressure a u = u.2 ^ 2 / u.1 + a ^ 2 * u.1 := by
  simp [dynamicPressure_def]

/-- Fluid velocity $v(\rho, q) = q / \rho$. -/
def velocity (u : ℝ × ℝ) : ℝ :=
  u.2 / u.1

theorem velocity_def (u : ℝ × ℝ) : velocity u = u.2 / u.1 := by rfl

@[simp]
theorem velocity_mk (ρ q : ℝ) : velocity (ρ, q) = q / ρ := by rfl

/-- Isothermal Euler flux map $f(\rho, q) = (q, P(\rho, q))$. -/
def eulerFlux (a : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.2, dynamicPressure a u)

theorem eulerFlux_def (a : ℝ) (u : ℝ × ℝ) : eulerFlux a u = (u.2, dynamicPressure a u) := by rfl

@[simp]
theorem eulerFlux_fst (a : ℝ) (u : ℝ × ℝ) : (eulerFlux a u).1 = u.2 := by rfl

@[simp]
theorem eulerFlux_snd (a : ℝ) (u : ℝ × ℝ) : (eulerFlux a u).2 = dynamicPressure a u := by rfl

/-- A fluid state $u$ is subsonic when $|v(u)| < a$. -/
def IsSubsonic (a : ℝ) (u : ℝ × ℝ) : Prop :=
  |velocity u| < a

@[simp]
theorem isSubsonic_iff (a : ℝ) (u : ℝ × ℝ) : IsSubsonic a u ↔ |velocity u| < a := by rfl

/-- A fluid state $u$ is sonic when $|v(u)| = a$. -/
def IsSonic (a : ℝ) (u : ℝ × ℝ) : Prop :=
  |velocity u| = a

@[simp]
theorem isSonic_iff (a : ℝ) (u : ℝ × ℝ) : IsSonic a u ↔ |velocity u| = a := by rfl

/-- A fluid state $u$ is supersonic when $|v(u)| > a$. -/
def IsSupersonic (a : ℝ) (u : ℝ × ℝ) : Prop :=
  a < |velocity u|

@[simp]
theorem isSupersonic_iff (a : ℝ) (u : ℝ × ℝ) : IsSupersonic a u ↔ a < |velocity u| := by rfl

/-- Characteristic speed $\lambda_i(u) = v(u) + (-1)^i a$ for wave family $i \in \{1, 2\}$. -/
def charSpeed (a : ℝ) (i : ℕ) (u : ℝ × ℝ) : ℝ :=
  velocity u + (-1 : ℝ) ^ i * a

theorem charSpeed_def (a : ℝ) (i : ℕ) (u : ℝ × ℝ) :
    charSpeed a i u = velocity u + (-1 : ℝ) ^ i * a := by rfl

@[simp]
theorem charSpeed_one (a : ℝ) (u : ℝ × ℝ) : charSpeed a 1 u = velocity u - a := by
  simp [charSpeed_def]
  ring

@[simp]
theorem charSpeed_two (a : ℝ) (u : ℝ × ℝ) : charSpeed a 2 u = velocity u + a := by
  simp [charSpeed_def]

/-- Rankine-Hugoniot jump conditions $(\rho^+ - \rho^-) \sigma = q^+ - q^-$ and
$(q^+ - q^-) \sigma = P(\rho^+, q^+) - P(\rho^-, q^-)$ across a discontinuity of speed $\sigma$. -/
def RankineHugoniot (a : ℝ) (uMinus uPlus : ℝ × ℝ) (σ : ℝ) : Prop :=
  (uPlus.1 - uMinus.1) * σ = uPlus.2 - uMinus.2 ∧
    (uPlus.2 - uMinus.2) * σ = dynamicPressure a uPlus - dynamicPressure a uMinus

@[simp]
theorem rankineHugoniot_iff (a : ℝ) (uMinus uPlus : ℝ × ℝ) (σ : ℝ) :
    RankineHugoniot a uMinus uPlus σ ↔
      (uPlus.1 - uMinus.1) * σ = uPlus.2 - uMinus.2 ∧
        (uPlus.2 - uMinus.2) * σ = dynamicPressure a uPlus - dynamicPressure a uMinus := by
  rfl

/-- Spatial profile belonging to $\mathbf{BV}_{\mathrm{loc}}(\mathbb{R}; \Omega)$. -/
def IsBVLocState (u₀ : ℝ → ℝ × ℝ) : Prop :=
  LocallyBoundedVariationOn u₀ univ ∧ ∀ x, u₀ x ∈ stateDomain

@[simp]
theorem isBVLocState_iff (u₀ : ℝ → ℝ × ℝ) :
    IsBVLocState u₀ ↔ LocallyBoundedVariationOn u₀ univ ∧ ∀ x, u₀ x ∈ stateDomain := by rfl

/-- Trajectory regularity $u \in \mathbf{C^0}([0, +\infty); \mathbf{BV}_{\mathrm{loc}}(\mathbb{R};
\Omega))$ with $\mathbf{L^1_{\mathrm{loc}}}(\mathbb{R})$ time continuity and local space-time
integrability of state and flux on $[0, +\infty) \times \mathbb{R}$. -/
def IsContinuousBVLocTrajectory (a : ℝ) (u : ℝ → ℝ → ℝ × ℝ) : Prop :=
  (∀ t ≥ 0, IsBVLocState (u t)) ∧
    (∀ t₀ ∈ Ici (0 : ℝ), ∀ R > 0,
      Tendsto (fun t ↦ ∫ x in -R..R, ‖u t x - u t₀ x‖) (𝓝[Ici 0] t₀) (𝓝 0)) ∧
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ eulerFlux a (u p.1 p.2))
      (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume

theorem isContinuousBVLocTrajectory_def (a : ℝ) (u : ℝ → ℝ → ℝ × ℝ) :
    IsContinuousBVLocTrajectory a u ↔
      (∀ t ≥ 0, IsBVLocState (u t)) ∧
        (∀ t₀ ∈ Ici (0 : ℝ), ∀ R > 0,
          Tendsto (fun t ↦ ∫ x in -R..R, ‖u t x - u t₀ x‖) (𝓝[Ici 0] t₀) (𝓝 0)) ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ eulerFlux a (u p.1 p.2))
          (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume := by
  rfl

/-- Distributional weak solution $u \in \mathbf{C^0}([0, +\infty);
\mathbf{BV}_{\mathrm{loc}}(\mathbb{R}; \Omega))$ of the isothermal Euler Cauchy problem with
initial datum $u_o$. -/
def IsWeakSolution (a : ℝ) (u₀ : ℝ → ℝ × ℝ) (u : ℝ → ℝ → ℝ × ℝ) : Prop :=
  IsContinuousBVLocTrajectory a u ∧
    (∀ x, u 0 x = u₀ x) ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
          ((u p.1 p.2).1 * deriv (fun t ↦ φ (t, p.2)) p.1 +
            (u p.1 p.2).2 * deriv (fun x ↦ φ (p.1, x)) p.2)) +
        (∫ x : ℝ, (u₀ x).1 * φ (0, x)) = 0 ∧
      (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
          ((u p.1 p.2).2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
            dynamicPressure a (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
        (∫ x : ℝ, (u₀ x).2 * φ (0, x)) = 0

theorem isWeakSolution_def (a : ℝ) (u₀ : ℝ → ℝ × ℝ) (u : ℝ → ℝ → ℝ × ℝ) :
    IsWeakSolution a u₀ u ↔
      IsContinuousBVLocTrajectory a u ∧
        (∀ x, u 0 x = u₀ x) ∧
        ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
              ((u p.1 p.2).1 * deriv (fun t ↦ φ (t, p.2)) p.1 +
                (u p.1 p.2).2 * deriv (fun x ↦ φ (p.1, x)) p.2)) +
            (∫ x : ℝ, (u₀ x).1 * φ (0, x)) = 0 ∧
          (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
              ((u p.1 p.2).2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
                dynamicPressure a (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
            (∫ x : ℝ, (u₀ x).2 * φ (0, x)) = 0 := by
  rfl

/-- Mathematical entropy-flux pair $(\mathcal{E}, \mathcal{Q})$ on $\Omega$ satisfying
$D_u \mathcal{Q} = D_u \mathcal{E} \circ D_u f$. -/
def IsEntropyPair (a : ℝ) (E Q : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 E stateDomain ∧
    ContDiffOn ℝ 1 Q stateDomain ∧
    ∀ u ∈ stateDomain, fderiv ℝ Q u = (fderiv ℝ E u).comp (fderiv ℝ (eulerFlux a) u)

theorem isEntropyPair_def (a : ℝ) (E Q : ℝ × ℝ → ℝ) :
    IsEntropyPair a E Q ↔
      ContDiffOn ℝ 1 E stateDomain ∧
        ContDiffOn ℝ 1 Q stateDomain ∧
        ∀ u ∈ stateDomain, fderiv ℝ Q u = (fderiv ℝ E u).comp (fderiv ℝ (eulerFlux a) u) := by
  rfl

/-- Convex entropy-flux pair $(\mathcal{E}, \mathcal{Q})$ on $\Omega$. -/
def IsConvexEntropyPair (a : ℝ) (E Q : ℝ × ℝ → ℝ) : Prop :=
  IsEntropyPair a E Q ∧ ConvexOn ℝ stateDomain E

@[simp]
theorem isConvexEntropyPair_iff (a : ℝ) (E Q : ℝ × ℝ → ℝ) :
    IsConvexEntropyPair a E Q ↔ IsEntropyPair a E Q ∧ ConvexOn ℝ stateDomain E := by rfl

/-- Entropy solution $u \in \mathbf{C^0}([0, +\infty); \mathbf{BV}_{\mathrm{loc}}(\mathbb{R};
\Omega))$ of the isothermal Euler Cauchy problem satisfying the distributional entropy inequality
for every convex entropy pair and every nonnegative smooth compactly supported test function on
$(0, +\infty) \times \mathbb{R}$. -/
def IsEntropySolution (a : ℝ) (u₀ : ℝ → ℝ × ℝ) (u : ℝ → ℝ → ℝ × ℝ) : Prop :=
  IsWeakSolution a u₀ u ∧
    ∀ E Q : ℝ × ℝ → ℝ, IsConvexEntropyPair a E Q →
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) → (∀ p, 0 ≤ φ p) →
          IntegrableOn
            (fun p : ℝ × ℝ ↦
              E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
          0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            (E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)

theorem isEntropySolution_def (a : ℝ) (u₀ : ℝ → ℝ × ℝ) (u : ℝ → ℝ → ℝ × ℝ) :
    IsEntropySolution a u₀ u ↔
      IsWeakSolution a u₀ u ∧
        ∀ E Q : ℝ × ℝ → ℝ, IsConvexEntropyPair a E Q →
          ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) → (∀ p, 0 ≤ φ p) →
              IntegrableOn
                (fun p : ℝ × ℝ ↦
                  E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                    Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)
                (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
              0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
                (E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                  Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) := by
  rfl

/-! ### Section 2.2: Rarefaction, shock, and Lax curves -/

/-- Rarefaction curve function $\mathcal{R}_i^{u_o}(\rho) = (v(u_o) + (-1)^i a \ln(\rho / \rho_o))
\rho$ for $i \in \{1, 2\}$. -/
def rarefactionCurve (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  (velocity u₀ + (-1 : ℝ) ^ i * a * Real.log (ρ / u₀.1)) * ρ

theorem rarefactionCurve_def (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    rarefactionCurve a i u₀ ρ =
      (velocity u₀ + (-1 : ℝ) ^ i * a * Real.log (ρ / u₀.1)) * ρ := by rfl

/-- Shock curve function $\mathcal{S}_i^{u_o}(\rho) = (v(u_o) + (-1)^i a (\sqrt{\rho / \rho_o} -
\sqrt{\rho_o / \rho})) \rho$ for $i \in \{1, 2\}$. -/
def shockCurve (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  (velocity u₀ + (-1 : ℝ) ^ i * a * (Real.sqrt (ρ / u₀.1) - Real.sqrt (u₀.1 / ρ))) * ρ

theorem shockCurve_def (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    shockCurve a i u₀ ρ =
      (velocity u₀ + (-1 : ℝ) ^ i * a * (Real.sqrt (ρ / u₀.1) - Real.sqrt (u₀.1 / ρ))) * ρ := by
  rfl

/-- Forward Lax curve function $\mathcal{FL}_i^{u_o} : (0, +\infty) \to \mathbb{R}$ for
$i \in \{1, 2\}$. -/
def forwardLaxCurve (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  if i = 1 then
    if ρ ≤ u₀.1 then rarefactionCurve a 1 u₀ ρ else shockCurve a 1 u₀ ρ
  else
    if ρ < u₀.1 then shockCurve a i u₀ ρ else rarefactionCurve a i u₀ ρ

theorem forwardLaxCurve_def (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    forwardLaxCurve a i u₀ ρ =
      if i = 1 then
        if ρ ≤ u₀.1 then rarefactionCurve a 1 u₀ ρ else shockCurve a 1 u₀ ρ
      else
        if ρ < u₀.1 then shockCurve a i u₀ ρ else rarefactionCurve a i u₀ ρ := by rfl

@[simp]
theorem forwardLaxCurve_one (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    forwardLaxCurve a 1 u₀ ρ =
      if ρ ≤ u₀.1 then rarefactionCurve a 1 u₀ ρ else shockCurve a 1 u₀ ρ := by rfl

@[simp]
theorem forwardLaxCurve_two (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    forwardLaxCurve a 2 u₀ ρ =
      if ρ < u₀.1 then shockCurve a 2 u₀ ρ else rarefactionCurve a 2 u₀ ρ := by rfl

/-- Backward Lax curve function $\mathcal{BL}_i^{u_o} : (0, +\infty) \to \mathbb{R}$ for
$i \in \{1, 2\}$. -/
def backwardLaxCurve (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  if i = 1 then
    if ρ < u₀.1 then shockCurve a 1 u₀ ρ else rarefactionCurve a 1 u₀ ρ
  else
    if ρ ≤ u₀.1 then rarefactionCurve a i u₀ ρ else shockCurve a i u₀ ρ

theorem backwardLaxCurve_def (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    backwardLaxCurve a i u₀ ρ =
      if i = 1 then
        if ρ < u₀.1 then shockCurve a 1 u₀ ρ else rarefactionCurve a 1 u₀ ρ
      else
        if ρ ≤ u₀.1 then rarefactionCurve a i u₀ ρ else shockCurve a i u₀ ρ := by rfl

@[simp]
theorem backwardLaxCurve_one (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    backwardLaxCurve a 1 u₀ ρ =
      if ρ < u₀.1 then shockCurve a 1 u₀ ρ else rarefactionCurve a 1 u₀ ρ := by rfl

@[simp]
theorem backwardLaxCurve_two (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    backwardLaxCurve a 2 u₀ ρ =
      if ρ ≤ u₀.1 then rarefactionCurve a 2 u₀ ρ else shockCurve a 2 u₀ ρ := by rfl

/-- Phase-space rarefaction curve $\mathsf{R}_i^{u_o} \subseteq \Omega$. -/
def rarefactionGraph (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {u ∈ stateDomain | u.2 = rarefactionCurve a i u₀ u.1}

@[simp]
theorem mem_rarefactionGraph_iff (a : ℝ) (i : ℕ) (u₀ u : ℝ × ℝ) :
    u ∈ rarefactionGraph a i u₀ ↔ 0 < u.1 ∧ u.2 = rarefactionCurve a i u₀ u.1 := by rfl

/-- Phase-space shock curve $\mathsf{S}_i^{u_o} \subseteq \Omega$. -/
def shockGraph (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {u ∈ stateDomain | u.2 = shockCurve a i u₀ u.1}

@[simp]
theorem mem_shockGraph_iff (a : ℝ) (i : ℕ) (u₀ u : ℝ × ℝ) :
    u ∈ shockGraph a i u₀ ↔ 0 < u.1 ∧ u.2 = shockCurve a i u₀ u.1 := by rfl

/-- Phase-space forward Lax curve $\mathsf{FL}_i^{u_o} \subseteq \Omega$. -/
def forwardLaxGraph (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {u ∈ stateDomain | u.2 = forwardLaxCurve a i u₀ u.1}

@[simp]
theorem mem_forwardLaxGraph_iff (a : ℝ) (i : ℕ) (u₀ u : ℝ × ℝ) :
    u ∈ forwardLaxGraph a i u₀ ↔ 0 < u.1 ∧ u.2 = forwardLaxCurve a i u₀ u.1 := by rfl

/-- Phase-space backward Lax curve $\mathsf{BL}_i^{u_o} \subseteq \Omega$. -/
def backwardLaxGraph (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {u ∈ stateDomain | u.2 = backwardLaxCurve a i u₀ u.1}

@[simp]
theorem mem_backwardLaxGraph_iff (a : ℝ) (i : ℕ) (u₀ u : ℝ × ℝ) :
    u ∈ backwardLaxGraph a i u₀ ↔ 0 < u.1 ∧ u.2 = backwardLaxCurve a i u₀ u.1 := by rfl

/-- Shock speed $s_i^{u_o}(\rho) = v(u_o) + (-1)^i a \sqrt{\rho / \rho_o}$ between $u_o$ and a
state of density $\rho$ on $\mathsf{S}_i^{u_o}$. -/
def shockSpeed (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  velocity u₀ + (-1 : ℝ) ^ i * a * Real.sqrt (ρ / u₀.1)

theorem shockSpeed_def (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    shockSpeed a i u₀ ρ = velocity u₀ + (-1 : ℝ) ^ i * a * Real.sqrt (ρ / u₀.1) := by rfl

/-- Density coordinate $\bar{\rho}(u_\ell)$ of the state on $\mathsf{FL}_1^{u_\ell}$ maximizing the
momentum coordinate $q$. -/
def maxFlowRho (a : ℝ) (uL : ℝ × ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ ∀ ρ' > 0, forwardLaxCurve a 1 uL ρ' ≤ forwardLaxCurve a 1 uL ρ}

theorem maxFlowRho_def (a : ℝ) (uL : ℝ × ℝ) :
    maxFlowRho a uL =
      sSup {ρ : ℝ | 0 < ρ ∧ ∀ ρ' > 0, forwardLaxCurve a 1 uL ρ' ≤ forwardLaxCurve a 1 uL ρ} := by
  rfl

/-- Maximum momentum coordinate $\bar{q}(u_\ell)$ along $\mathsf{FL}_1^{u_\ell}$. -/
def maxFlowQ (a : ℝ) (uL : ℝ × ℝ) : ℝ :=
  forwardLaxCurve a 1 uL (maxFlowRho a uL)

theorem maxFlowQ_def (a : ℝ) (uL : ℝ × ℝ) :
    maxFlowQ a uL = forwardLaxCurve a 1 uL (maxFlowRho a uL) := by rfl

/-- State $\bar{u}(u_\ell) = (\bar{\rho}(u_\ell), \bar{q}(u_\ell))$ on $\mathsf{FL}_1^{u_\ell}$
with maximum $q$-coordinate. -/
def maxFlowState (a : ℝ) (uL : ℝ × ℝ) : ℝ × ℝ :=
  (maxFlowRho a uL, maxFlowQ a uL)

@[simp]
theorem maxFlowState_fst (a : ℝ) (uL : ℝ × ℝ) : (maxFlowState a uL).1 = maxFlowRho a uL := by rfl

@[simp]
theorem maxFlowState_snd (a : ℝ) (uL : ℝ × ℝ) : (maxFlowState a uL).2 = maxFlowQ a uL := by rfl

/-- Density coordinate $\tilde{\rho}(u_\ell, u_r)$ of the intersection
$\mathsf{FL}_1^{u_\ell} \cap \mathsf{BL}_2^{u_r}$. -/
def laxIntersectionRho (a : ℝ) (uL uR : ℝ × ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = backwardLaxCurve a 2 uR ρ}

theorem laxIntersectionRho_def (a : ℝ) (uL uR : ℝ × ℝ) :
    laxIntersectionRho a uL uR =
      sSup {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = backwardLaxCurve a 2 uR ρ} := by rfl

/-- Momentum coordinate $\tilde{q}(u_\ell, u_r)$ of the intersection
$\mathsf{FL}_1^{u_\ell} \cap \mathsf{BL}_2^{u_r}$. -/
def laxIntersectionQ (a : ℝ) (uL uR : ℝ × ℝ) : ℝ :=
  forwardLaxCurve a 1 uL (laxIntersectionRho a uL uR)

theorem laxIntersectionQ_def (a : ℝ) (uL uR : ℝ × ℝ) :
    laxIntersectionQ a uL uR = forwardLaxCurve a 1 uL (laxIntersectionRho a uL uR) := by rfl

/-- Unique intermediate state $\tilde{u}(u_\ell, u_r)$ in
$\mathsf{FL}_1^{u_\ell} \cap \mathsf{BL}_2^{u_r}$. -/
def laxIntersectionState (a : ℝ) (uL uR : ℝ × ℝ) : ℝ × ℝ :=
  (laxIntersectionRho a uL uR, laxIntersectionQ a uL uR)

@[simp]
theorem laxIntersectionState_fst (a : ℝ) (uL uR : ℝ × ℝ) :
    (laxIntersectionState a uL uR).1 = laxIntersectionRho a uL uR := by rfl

@[simp]
theorem laxIntersectionState_snd (a : ℝ) (uL uR : ℝ × ℝ) :
    (laxIntersectionState a uL uR).2 = laxIntersectionQ a uL uR := by rfl

/-- Largest density coordinate $\hat{\rho}(q_o, u_\ell)$ in the intersection of
$\mathsf{FL}_1^{u_\ell}$ with the horizontal line $q = q_o$. -/
def hatRho (a q₀ : ℝ) (uL : ℝ × ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = q₀}

theorem hatRho_def (a q₀ : ℝ) (uL : ℝ × ℝ) :
    hatRho a q₀ uL = sSup {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = q₀} := by rfl

/-- State $\hat{u}(q_o, u_\ell) = (\hat{\rho}(q_o, u_\ell), q_o)$ on $\mathsf{FL}_1^{u_\ell}$. -/
def hatState (a q₀ : ℝ) (uL : ℝ × ℝ) : ℝ × ℝ :=
  (hatRho a q₀ uL, q₀)

@[simp]
theorem hatState_fst (a q₀ : ℝ) (uL : ℝ × ℝ) : (hatState a q₀ uL).1 = hatRho a q₀ uL := by rfl

@[simp]
theorem hatState_snd (a q₀ : ℝ) (uL : ℝ × ℝ) : (hatState a q₀ uL).2 = q₀ := by rfl

/-- Largest density coordinate $\check{\rho}(q_o, u_r)$ in the intersection of
$\mathsf{BL}_2^{u_r}$ with the horizontal line $q = q_o$. -/
def checkRho (a q₀ : ℝ) (uR : ℝ × ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 2 uR ρ = q₀}

theorem checkRho_def (a q₀ : ℝ) (uR : ℝ × ℝ) :
    checkRho a q₀ uR = sSup {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 2 uR ρ = q₀} := by rfl

/-- State $\check{u}(q_o, u_r) = (\check{\rho}(q_o, u_r), q_o)$ on $\mathsf{BL}_2^{u_r}$. -/
def checkState (a q₀ : ℝ) (uR : ℝ × ℝ) : ℝ × ℝ :=
  (checkRho a q₀ uR, q₀)

@[simp]
theorem checkState_fst (a q₀ : ℝ) (uR : ℝ × ℝ) :
    (checkState a q₀ uR).1 = checkRho a q₀ uR := by rfl

@[simp]
theorem checkState_snd (a q₀ : ℝ) (uR : ℝ × ℝ) : (checkState a q₀ uR).2 = q₀ := by rfl

/-- Density coordinate $\rho^a(u_r)$ of the intersection of $\mathsf{BL}_2^{u_r}$ with the sonic
line $q = a \rho$ in $\Omega$. -/
def sonicRho (a : ℝ) (uR : ℝ × ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 2 uR ρ = a * ρ}

theorem sonicRho_def (a : ℝ) (uR : ℝ × ℝ) :
    sonicRho a uR = sSup {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 2 uR ρ = a * ρ} := by rfl

/-- Momentum coordinate $q^a(u_r) = a \rho^a(u_r)$ of the sonic intersection on
$\mathsf{BL}_2^{u_r}$. -/
def sonicQ (a : ℝ) (uR : ℝ × ℝ) : ℝ :=
  a * sonicRho a uR

theorem sonicQ_def (a : ℝ) (uR : ℝ × ℝ) : sonicQ a uR = a * sonicRho a uR := by rfl

/-- Unique intersection state $u^a(u_r) = (\rho^a(u_r), q^a(u_r))$ of $\mathsf{BL}_2^{u_r}$ with
the sonic line $q = a \rho$ in $\Omega$. -/
def sonicState (a : ℝ) (uR : ℝ × ℝ) : ℝ × ℝ :=
  (sonicRho a uR, sonicQ a uR)

@[simp]
theorem sonicState_fst (a : ℝ) (uR : ℝ × ℝ) : (sonicState a uR).1 = sonicRho a uR := by rfl

@[simp]
theorem sonicState_snd (a : ℝ) (uR : ℝ × ℝ) : (sonicState a uR).2 = sonicQ a uR := by rfl

end Papers.arxiv_2610_18242

end
