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

public import Papers.arxiv_2610_18242.EulerDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Space

/-!
# Standard Riemann Solver, Demand Function, and Coupling Framework Definitions

Definitions for the right-continuous standard Riemann solver, upstream and downstream boundary
trace loci, demand function, pipe-valve-pipe coupled Cauchy problem, coupling functions, c-Riemann
solvers, and coherence/incoherence domains, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».standardRiemannSolver`, `gammaMinus`, `gammaPlus`, `demandFlow`:
  right-continuous standard Riemann solver $\mathcal{RS}_{\mathrm{s}}$, boundary trace loci
  $\Gamma^-(u_\ell)$ and $\Gamma^+(u_r)$, and demand function $\overline{Q}$.
* `Papers.«arxiv-2610.18242».IsGlobalCSolution`, `IsCouplingFunction`, `cRiemannSolver`,
  `IsCoherentAt`, `coherenceDomain`, `incoherenceDomain`, `IsCoherentCSolution`: coupled Cauchy
  and Riemann framework for pipe-valve-pipe flow and coherence/incoherence domains.

## Source correspondence

* `arXiv:2610.18242v1`, Section 2.3 (`\label{s:basic}`): `\label{e:iniRie}`, `\label{e:BMTH}`,
  `\label{e:RHp}`, `\label{e:Gammaum}`, `\label{e:Gammaup}`, `\label{e:SleepToken}`.
* `arXiv:2610.18242v1`, Section 3 (`\label{s:flowv}`): `\label{d:csol}`, `\label{e:csystem}`,
  `\label{e:csol-q}`, `\label{e:csol-h}`, `\label{d:RSV}`, `\label{e:C}`, `\label{e:RSV1}`,
  `\label{e:RSV2}`, `\label{e:ucpm}`, `\label{d:coherent}`, `\label{e:coherent}`,
  `\label{e:coCau}`.
* For `gammaPlus`, both the literal formula `gammaPlusLiteral` with `(0, \rho^a]` from item (I)
  of `\label{p:Loathe}` and the sharp set `gammaPlus` with `[\check{\rho}(0, u_r), \rho^a]`
  (matching Figure 4 and `\label{e:ucpm}`) are provided.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff

/-! ### Section 2.3: Standard Riemann solver, trace loci, and demand function -/

/-- Riemann step initial datum equal to $u_\ell$ for $x < 0$ and $u_r$ for $x \ge 0$. -/
def riemannInitialDatum (uL uR : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  if x < 0 then uL else uR

theorem riemannInitialDatum_def (uL uR : ℝ × ℝ) (x : ℝ) :
    riemannInitialDatum uL uR x = if x < 0 then uL else uR := by rfl

@[simp]
theorem riemannInitialDatum_of_lt {uL uR : ℝ × ℝ} {x : ℝ} (hx : x < 0) :
    riemannInitialDatum uL uR x = uL := by
  simp [riemannInitialDatum_def, hx]

@[simp]
theorem riemannInitialDatum_of_nonneg {uL uR : ℝ × ℝ} {x : ℝ} (hx : 0 ≤ x) :
    riemannInitialDatum uL uR x = uR := by
  simp [riemannInitialDatum_def, not_lt.mpr hx]

/-- Left spatial trace $g(x_0^-)$ defined as the limit along $(-\infty, x_0)$. -/
def leftTrace (g : ℝ → ℝ × ℝ) (x₀ : ℝ) : ℝ × ℝ :=
  limUnder (𝓝[Iio x₀] x₀) g

theorem leftTrace_def (g : ℝ → ℝ × ℝ) (x₀ : ℝ) :
    leftTrace g x₀ = limUnder (𝓝[Iio x₀] x₀) g := by rfl

/-- Right spatial trace $g(x_0^+)$ defined as the limit along $(x_0, +\infty)$. -/
def rightTrace (g : ℝ → ℝ × ℝ) (x₀ : ℝ) : ℝ × ℝ :=
  limUnder (𝓝[Ioi x₀] x₀) g

theorem rightTrace_def (g : ℝ → ℝ × ℝ) (x₀ : ℝ) :
    rightTrace g x₀ = limUnder (𝓝[Ioi x₀] x₀) g := by rfl

/-- Density along a 1-rarefaction fan emanating from $u_\ell$ at self-similar speed $\xi$. -/
def rarefactionFan1Rho (a : ℝ) (uL : ℝ × ℝ) (ξ : ℝ) : ℝ :=
  uL.1 * Real.exp ((velocity uL - a - ξ) / a)

theorem rarefactionFan1Rho_def (a : ℝ) (uL : ℝ × ℝ) (ξ : ℝ) :
    rarefactionFan1Rho a uL ξ = uL.1 * Real.exp ((velocity uL - a - ξ) / a) := by rfl

/-- State along a 1-rarefaction fan emanating from $u_\ell$ at self-similar speed $\xi$. -/
def rarefactionFan1State (a : ℝ) (uL : ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ :=
  (rarefactionFan1Rho a uL ξ, (ξ + a) * rarefactionFan1Rho a uL ξ)

theorem rarefactionFan1State_def (a : ℝ) (uL : ℝ × ℝ) (ξ : ℝ) :
    rarefactionFan1State a uL ξ =
      (rarefactionFan1Rho a uL ξ, (ξ + a) * rarefactionFan1Rho a uL ξ) := by rfl

/-- Density along a 2-rarefaction fan terminating at $u_r$ at self-similar speed $\xi$. -/
def rarefactionFan2Rho (a : ℝ) (uR : ℝ × ℝ) (ξ : ℝ) : ℝ :=
  uR.1 * Real.exp ((ξ - velocity uR - a) / a)

theorem rarefactionFan2Rho_def (a : ℝ) (uR : ℝ × ℝ) (ξ : ℝ) :
    rarefactionFan2Rho a uR ξ = uR.1 * Real.exp ((ξ - velocity uR - a) / a) := by rfl

/-- State along a 2-rarefaction fan terminating at $u_r$ at self-similar speed $\xi$. -/
def rarefactionFan2State (a : ℝ) (uR : ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ :=
  (rarefactionFan2Rho a uR ξ, (ξ - a) * rarefactionFan2Rho a uR ξ)

theorem rarefactionFan2State_def (a : ℝ) (uR : ℝ × ℝ) (ξ : ℝ) :
    rarefactionFan2State a uR ξ =
      (rarefactionFan2Rho a uR ξ, (ξ - a) * rarefactionFan2Rho a uR ξ) := by rfl

/-- Right-continuous 2-wave continuation connecting an intermediate state $\tilde{u}$ to $u_r$. -/
def standardRiemannWave2 (a : ℝ) (uMid uR : ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ :=
  if uMid.1 ≤ uR.1 then
    if ξ < charSpeed a 2 uMid then uMid
    else if ξ < charSpeed a 2 uR then rarefactionFan2State a uR ξ
    else uR
  else
    if ξ < shockSpeed a 2 uMid uR.1 then uMid else uR

theorem standardRiemannWave2_def (a : ℝ) (uMid uR : ℝ × ℝ) (ξ : ℝ) :
    standardRiemannWave2 a uMid uR ξ =
      if uMid.1 ≤ uR.1 then
        if ξ < charSpeed a 2 uMid then uMid
        else if ξ < charSpeed a 2 uR then rarefactionFan2State a uR ξ
        else uR
      else
        if ξ < shockSpeed a 2 uMid uR.1 then uMid else uR := by rfl

/-- Right-continuous standard Riemann solver $\mathcal{RS}_{\mathrm{s}}[u_\ell, u_r](\xi)$ of the
isothermal Euler system connecting $u_\ell$ to $\tilde{u}(u_\ell, u_r)$ by a 1-wave and
$\tilde{u}(u_\ell, u_r)$ to $u_r$ by a 2-wave. -/
def standardRiemannSolver (a : ℝ) (uL uR : ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ :=
  let uMid := laxIntersectionState a uL uR
  if uMid.1 ≤ uL.1 then
    if ξ < charSpeed a 1 uL then uL
    else if ξ < charSpeed a 1 uMid then rarefactionFan1State a uL ξ
    else standardRiemannWave2 a uMid uR ξ
  else
    if ξ < shockSpeed a 1 uL uMid.1 then uL
    else standardRiemannWave2 a uMid uR ξ

theorem standardRiemannSolver_def (a : ℝ) (uL uR : ℝ × ℝ) (ξ : ℝ) :
    standardRiemannSolver a uL uR ξ =
      let uMid := laxIntersectionState a uL uR
      if uMid.1 ≤ uL.1 then
        if ξ < charSpeed a 1 uL then uL
        else if ξ < charSpeed a 1 uMid then rarefactionFan1State a uL ξ
        else standardRiemannWave2 a uMid uR ξ
      else
        if ξ < shockSpeed a 1 uL uMid.1 then uL
        else standardRiemannWave2 a uMid uR ξ := by rfl

/-- Self-similar space-time evolution $(t, x) \mapsto \mathcal{RS}_{\mathrm{s}}[u_\ell, u_r](x / t)$
with the Riemann initial datum at $t = 0$. -/
def standardRiemannEvolution (a : ℝ) (uL uR : ℝ × ℝ) (t x : ℝ) : ℝ × ℝ :=
  if t ≤ 0 then riemannInitialDatum uL uR x else standardRiemannSolver a uL uR (x / t)

theorem standardRiemannEvolution_def (a : ℝ) (uL uR : ℝ × ℝ) (t x : ℝ) :
    standardRiemannEvolution a uL uR t x =
      if t ≤ 0 then riemannInitialDatum uL uR x else standardRiemannSolver a uL uR (x / t) := by
  rfl

/-- Common momentum trace $q_{\mathrm{s}}^0 = (\mathcal{RS}_{\mathrm{s}}[u_\ell, u_r](0^+))_2$ at
$\xi = 0$. -/
def standardZeroFlow (a : ℝ) (uL uR : ℝ × ℝ) : ℝ :=
  (standardRiemannSolver a uL uR 0).2

theorem standardZeroFlow_def (a : ℝ) (uL uR : ℝ × ℝ) :
    standardZeroFlow a uL uR = (standardRiemannSolver a uL uR 0).2 := by rfl

/-- Upstream non-positive-speed trace locus $\Gamma^-(u_\ell) \subseteq \mathsf{FL}_1^{u_\ell}$. -/
def gammaMinus (a : ℝ) (uL : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {uR ∈ forwardLaxGraph a 1 uL |
    (a < velocity uL ∧ (uR = uL ∨ uR.1 ∈ Ioc (hatRho a uL.2 uL) (hatRho a 0 uL))) ∨
      (velocity uL ≤ a ∧ uR.1 ∈ Icc (maxFlowRho a uL) (hatRho a 0 uL))}

theorem gammaMinus_def (a : ℝ) (uL : ℝ × ℝ) :
    gammaMinus a uL =
      {uR ∈ forwardLaxGraph a 1 uL |
        (a < velocity uL ∧ (uR = uL ∨ uR.1 ∈ Ioc (hatRho a uL.2 uL) (hatRho a 0 uL))) ∨
          (velocity uL ≤ a ∧ uR.1 ∈ Icc (maxFlowRho a uL) (hatRho a 0 uL))} := by rfl

/-- Literal un-repaired downstream set using $\rho_\ell \in (0, \rho^a(u_r)]$, retained to witness
the lower-endpoint discrepancy in `README.md#formalization-notes`. -/
def gammaPlusLiteral (a : ℝ) (uR : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {uL ∈ stateDomain |
    (uL.1 ∈ Ioc 0 (sonicRho a uR) ∧ uL.2 = backwardLaxCurve a 2 uR uL.1) ∨
      (sonicRho a uR < uL.1 ∧ uL.2 = a * uL.1)}

theorem gammaPlusLiteral_def (a : ℝ) (uR : ℝ × ℝ) :
    gammaPlusLiteral a uR =
      {uL ∈ stateDomain |
        (uL.1 ∈ Ioc 0 (sonicRho a uR) ∧ uL.2 = backwardLaxCurve a 2 uR uL.1) ∨
          (sonicRho a uR < uL.1 ∧ uL.2 = a * uL.1)} := by rfl

/-- Downstream non-negative-speed subsonic/sonic trace locus $\Gamma^+(u_r) \subseteq \Omega$,
using the sharp density range $[\check{\rho}(0, u_r), \rho^a(u_r)]$ where $v(u_\ell) \in [0, a]$. -/
def gammaPlus (a : ℝ) (uR : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {uL ∈ stateDomain |
    (uL.1 ∈ Icc (checkRho a 0 uR) (sonicRho a uR) ∧ uL.2 = backwardLaxCurve a 2 uR uL.1) ∨
      (sonicRho a uR < uL.1 ∧ uL.2 = a * uL.1)}

theorem gammaPlus_def (a : ℝ) (uR : ℝ × ℝ) :
    gammaPlus a uR =
      {uL ∈ stateDomain |
        (uL.1 ∈ Icc (checkRho a 0 uR) (sonicRho a uR) ∧ uL.2 = backwardLaxCurve a 2 uR uL.1) ∨
          (sonicRho a uR < uL.1 ∧ uL.2 = a * uL.1)} := by rfl

/-- Explicit subsonic demand expression $\frac{a \rho}{e} \exp(v(u) / a)$. -/
def subsonicDemand (a : ℝ) (u : ℝ × ℝ) : ℝ :=
  (a * u.1 / Real.exp 1) * Real.exp (velocity u / a)

theorem subsonicDemand_def (a : ℝ) (u : ℝ × ℝ) :
    subsonicDemand a u = (a * u.1 / Real.exp 1) * Real.exp (velocity u / a) := by rfl

/-- Demand function $\overline{Q} : \Omega \to \mathbb{R}$ giving the maximum achievable free flow
at $x = 0$ from an upstream state $u$. -/
def demandFlow (a : ℝ) (u : ℝ × ℝ) : ℝ :=
  if a ≤ velocity u then u.2 else subsonicDemand a u

theorem demandFlow_def (a : ℝ) (u : ℝ × ℝ) :
    demandFlow a u = if a ≤ velocity u then u.2 else subsonicDemand a u := by rfl

@[simp]
theorem demandFlow_of_ge {a : ℝ} {u : ℝ × ℝ} (h : a ≤ velocity u) :
    demandFlow a u = u.2 := by
  simp [demandFlow_def, h]

@[simp]
theorem demandFlow_of_lt {a : ℝ} {u : ℝ × ℝ} (h : velocity u < a) :
    demandFlow a u = subsonicDemand a u := by
  simp [demandFlow_def, not_le.mpr h]

/-! ### Section 3: Pipe-valve-pipe Cauchy problem, c-functions, and coherence -/

/-- Binary valve operating modes $\{0, 1\} \subseteq \mathbb{R}$, with $0$ closed and $1$ open. -/
def valveModes : Set ℝ :=
  {0, 1}

@[simp]
theorem mem_valveModes_iff {h : ℝ} : h ∈ valveModes ↔ h = 0 ∨ h = 1 := by rfl

/-- Two-dimensional local bounded variation of a space-time state field on $(0, +\infty) \times
\mathbb{R}$, requiring `TauCeti.MemBV` on every bounded open subset of $(0, +\infty) \times
\mathbb{R}$ identified with `EuclideanSpace ℝ (Fin 2)`. -/
def IsBV2DLocOnPosTime (u : ℝ → ℝ → ℝ × ℝ) : Prop :=
  ∀ U : Opens (EuclideanSpace ℝ (Fin 2)),
    Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2))) →
      (∀ p ∈ U, 0 < p 0) →
        TauCeti.MemBV volume U (fun p ↦ (u (p 0) (p 1)).1) ∧
          TauCeti.MemBV volume U (fun p ↦ (u (p 0) (p 1)).2)

theorem isBV2DLocOnPosTime_def (u : ℝ → ℝ → ℝ × ℝ) :
    IsBV2DLocOnPosTime u ↔
      ∀ U : Opens (EuclideanSpace ℝ (Fin 2)),
        Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2))) →
          (∀ p ∈ U, 0 < p 0) →
            TauCeti.MemBV volume U (fun p ↦ (u (p 0) (p 1)).1) ∧
              TauCeti.MemBV volume U (fun p ↦ (u (p 0) (p 1)).2) := by
  rfl

/-- Global c-solution $(u, h) \in \mathbf{BV}_{\mathrm{loc}}([0, +\infty) \times \mathbb{R}; \Omega)
\times \mathbf{L^\infty}([0, +\infty); \{0, 1\})$ of the coupled Cauchy problem with a valve at
$x = 0$: an entropy solution away from $x = 0$ satisfying mass conservation
$q(t, 0^-) = q(t, 0^+)$ and the closed-valve no-flow condition $h(t) = 0 \implies q^0(t) = 0$ for
almost every $t > 0$. -/
def IsGlobalCSolution (a : ℝ) (u₀ : ℝ → ℝ × ℝ) (h₀ : ℝ)
    (u : ℝ → ℝ → ℝ × ℝ) (h : ℝ → ℝ) : Prop :=
  IsBVLocState u₀ ∧
    h₀ ∈ valveModes ∧
    (∀ t ≥ 0, ∀ x, u t x ∈ stateDomain) ∧
    IsBV2DLocOnPosTime u ∧
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ eulerFlux a (u p.1 p.2))
      (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
    MemLp h ⊤ (volume.restrict (Ici (0 : ℝ))) ∧
    (∀ t ≥ 0, h t ∈ valveModes) ∧
    (∀ x, u 0 x = u₀ x) ∧
    h 0 = h₀ ∧
    (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (univ : Set ℝ) ×ˢ ({0} : Set ℝ)ᶜ →
        (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
            ((u p.1 p.2).1 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              (u p.1 p.2).2 * deriv (fun x ↦ φ (p.1, x)) p.2)) +
          (∫ x : ℝ, (u₀ x).1 * φ (0, x)) = 0 ∧
        (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
            ((u p.1 p.2).2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              dynamicPressure a (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
          (∫ x : ℝ, (u₀ x).2 * φ (0, x)) = 0) ∧
    (∀ E Q : ℝ × ℝ → ℝ, IsConvexEntropyPair a E Q →
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ)ᶜ → (∀ p, 0 ≤ φ p) →
          IntegrableOn
            (fun p : ℝ × ℝ ↦
              E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
          0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            (E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) ∧
    (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (∃ uMinus ∈ stateDomain, Tendsto (u t) (𝓝[Iio 0] 0) (𝓝 uMinus)) ∧
      (∃ uPlus ∈ stateDomain, Tendsto (u t) (𝓝[Ioi 0] 0) (𝓝 uPlus)) ∧
      (leftTrace (u t) 0).2 = (rightTrace (u t) 0).2 ∧
      (h t = 0 → (leftTrace (u t) 0).2 = 0))

theorem isGlobalCSolution_def (a : ℝ) (u₀ : ℝ → ℝ × ℝ) (h₀ : ℝ)
    (u : ℝ → ℝ → ℝ × ℝ) (h : ℝ → ℝ) :
    IsGlobalCSolution a u₀ h₀ u h ↔
      IsBVLocState u₀ ∧
        h₀ ∈ valveModes ∧
        (∀ t ≥ 0, ∀ x, u t x ∈ stateDomain) ∧
        IsBV2DLocOnPosTime u ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ eulerFlux a (u p.1 p.2))
          (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
        MemLp h ⊤ (volume.restrict (Ici (0 : ℝ))) ∧
        (∀ t ≥ 0, h t ∈ valveModes) ∧
        (∀ x, u 0 x = u₀ x) ∧
        h 0 = h₀ ∧
        (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (univ : Set ℝ) ×ˢ ({0} : Set ℝ)ᶜ →
            (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
                ((u p.1 p.2).1 * deriv (fun t ↦ φ (t, p.2)) p.1 +
                  (u p.1 p.2).2 * deriv (fun x ↦ φ (p.1, x)) p.2)) +
              (∫ x : ℝ, (u₀ x).1 * φ (0, x)) = 0 ∧
            (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
                ((u p.1 p.2).2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
                  dynamicPressure a (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
              (∫ x : ℝ, (u₀ x).2 * φ (0, x)) = 0) ∧
        (∀ E Q : ℝ × ℝ → ℝ, IsConvexEntropyPair a E Q →
          ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ)ᶜ → (∀ p, 0 ≤ φ p) →
              IntegrableOn
                (fun p : ℝ × ℝ ↦
                  E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                    Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)
                (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
              0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
                (E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                  Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
          (∃ uMinus ∈ stateDomain, Tendsto (u t) (𝓝[Iio 0] 0) (𝓝 uMinus)) ∧
          (∃ uPlus ∈ stateDomain, Tendsto (u t) (𝓝[Ioi 0] 0) (𝓝 uPlus)) ∧
          (leftTrace (u t) 0).2 = (rightTrace (u t) 0).2 ∧
          (h t = 0 → (leftTrace (u t) 0).2 = 0)) := by
  rfl

/-- Coupling function $C : \mathsf{D} \times \{0, 1\} \to \mathsf{D} \times \{0, 1\}$ assigning
traces $(u_{\mathrm{c}}^-(u_\ell, h_o), u_{\mathrm{c}}^+(u_\ell, u_r, h_o), h_{\mathrm{c}}(u_\ell,
h_o))$ across the valve. -/
def IsCouplingFunction (a : ℝ)
    (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ) : Prop :=
  ∃ (ρcMinus : (ℝ × ℝ) × ℝ → ℝ) (ρcPlus : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ)
    (qcZero : (ℝ × ℝ) × ℝ → ℝ) (hc : (ℝ × ℝ) × ℝ → ℝ),
    ∀ uL ∈ stateDomain, ∀ uR ∈ stateDomain, ∀ h₀ ∈ valveModes,
      0 < ρcMinus (uL, h₀) ∧
      0 < ρcPlus (uL, uR, h₀) ∧
      hc (uL, h₀) ∈ valveModes ∧
      C (uL, uR, h₀) =
        ((ρcMinus (uL, h₀), qcZero (uL, h₀)),
         (ρcPlus (uL, uR, h₀), qcZero (uL, h₀)),
         hc (uL, h₀)) ∧
      (ρcMinus (uL, h₀), qcZero (uL, h₀)) ∈ gammaMinus a uL ∧
      qcZero (uL, h₀) ∈ Icc 0 (demandFlow a uL) ∧
      (ρcPlus (uL, uR, h₀), qcZero (uL, h₀)) ∈ gammaPlus a uR ∧
      (hc (uL, h₀) = 0 → qcZero (uL, h₀) = 0)

theorem isCouplingFunction_def (a : ℝ)
    (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    IsCouplingFunction a C ↔
      ∃ (ρcMinus : (ℝ × ℝ) × ℝ → ℝ) (ρcPlus : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ)
        (qcZero : (ℝ × ℝ) × ℝ → ℝ) (hc : (ℝ × ℝ) × ℝ → ℝ),
        ∀ uL ∈ stateDomain, ∀ uR ∈ stateDomain, ∀ h₀ ∈ valveModes,
          0 < ρcMinus (uL, h₀) ∧
          0 < ρcPlus (uL, uR, h₀) ∧
          hc (uL, h₀) ∈ valveModes ∧
          C (uL, uR, h₀) =
            ((ρcMinus (uL, h₀), qcZero (uL, h₀)),
             (ρcPlus (uL, uR, h₀), qcZero (uL, h₀)),
             hc (uL, h₀)) ∧
          (ρcMinus (uL, h₀), qcZero (uL, h₀)) ∈ gammaMinus a uL ∧
          qcZero (uL, h₀) ∈ Icc 0 (demandFlow a uL) ∧
          (ρcPlus (uL, uR, h₀), qcZero (uL, h₀)) ∈ gammaPlus a uR ∧
          (hc (uL, h₀) = 0 → qcZero (uL, h₀) = 0) := by
  rfl

/-- Coupled Riemann solver $\mathcal{RS}_{\mathrm{c}}[u_\ell, u_r, h_o](\xi)$ associated to a
coupling function $C$. -/
def cRiemannSolver (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (uL uR : ℝ × ℝ) (h₀ ξ : ℝ) : (ℝ × ℝ) × ℝ :=
  let res := C (uL, uR, h₀)
  if ξ < 0 then
    (standardRiemannSolver a uL res.1 ξ, res.2.2)
  else
    (standardRiemannSolver a res.2.1 uR ξ, res.2.2)

theorem cRiemannSolver_def (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (uL uR : ℝ × ℝ) (h₀ ξ : ℝ) :
    cRiemannSolver a C uL uR h₀ ξ =
      let res := C (uL, uR, h₀)
      if ξ < 0 then
        (standardRiemannSolver a uL res.1 ξ, res.2.2)
      else
        (standardRiemannSolver a res.2.1 uR ξ, res.2.2) := by rfl

@[simp]
theorem cRiemannSolver_of_lt {a : ℝ} {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ}
    {uL uR : ℝ × ℝ} {h₀ ξ : ℝ} (hξ : ξ < 0) :
    cRiemannSolver a C uL uR h₀ ξ =
      (standardRiemannSolver a uL (C (uL, uR, h₀)).1 ξ, (C (uL, uR, h₀)).2.2) := by
  simp [cRiemannSolver_def, hξ]

@[simp]
theorem cRiemannSolver_of_nonneg {a : ℝ} {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ}
    {uL uR : ℝ × ℝ} {h₀ ξ : ℝ} (hξ : 0 ≤ ξ) :
    cRiemannSolver a C uL uR h₀ ξ =
      (standardRiemannSolver a (C (uL, uR, h₀)).2.1 uR ξ, (C (uL, uR, h₀)).2.2) := by
  simp [cRiemannSolver_def, not_lt.mpr hξ]

/-- Self-similar fluid evolution $(t, x) \mapsto (\mathcal{RS}_{\mathrm{c}}[u_\ell, u_r, h_o](x /
t))_1$ with the Riemann initial datum at $t = 0$. -/
def cRiemannFluidEvolution (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (uL uR : ℝ × ℝ) (h₀ t x : ℝ) : ℝ × ℝ :=
  if t ≤ 0 then riemannInitialDatum uL uR x else (cRiemannSolver a C uL uR h₀ (x / t)).1

theorem cRiemannFluidEvolution_def (a : ℝ)
    (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ) (uL uR : ℝ × ℝ) (h₀ t x : ℝ) :
    cRiemannFluidEvolution a C uL uR h₀ t x =
      if t ≤ 0 then riemannInitialDatum uL uR x else (cRiemannSolver a C uL uR h₀ (x / t)).1 := by
  rfl

/-- Valve mode evolution $t \mapsto h_{\mathrm{c}}(u_\ell, h_o)$ for $t > 0$ and $h_o$ at $t \le
0$. -/
def cRiemannModeEvolution (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (uL uR : ℝ × ℝ) (h₀ t : ℝ) : ℝ :=
  if t ≤ 0 then h₀ else (C (uL, uR, h₀)).2.2

theorem cRiemannModeEvolution_def (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (uL uR : ℝ × ℝ) (h₀ t : ℝ) :
    cRiemannModeEvolution C uL uR h₀ t =
      if t ≤ 0 then h₀ else (C (uL, uR, h₀)).2.2 := by rfl

/-- Coherence of a c-Riemann solver at $(u_\ell, u_r, h_o) \in \mathsf{D} \times \{0, 1\}$: its
traces $(u_{\mathrm{c}}^-, u_{\mathrm{c}}^+, h_{\mathrm{c}})$ at $\xi = 0$ belong to
$\mathsf{D} \times \{0, 1\}$ and form a fixed point of $C$. -/
def IsCoherentAt (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (uL uR : ℝ × ℝ) (h₀ : ℝ) : Prop :=
  let ucMinus := leftTrace (fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1) 0
  let ucPlus := rightTrace (fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1) 0
  let hc := (C (uL, uR, h₀)).2.2
  (ucMinus, ucPlus) ∈ riemannDomain ∧ C (ucMinus, ucPlus, hc) = (ucMinus, ucPlus, hc)

theorem isCoherentAt_def (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (uL uR : ℝ × ℝ) (h₀ : ℝ) :
    IsCoherentAt a C uL uR h₀ ↔
      let ucMinus := leftTrace (fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1) 0
      let ucPlus := rightTrace (fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1) 0
      let hc := (C (uL, uR, h₀)).2.2
      (ucMinus, ucPlus) ∈ riemannDomain ∧ C (ucMinus, ucPlus, hc) = (ucMinus, ucPlus, hc) := by
  rfl

/-- Coherence domain $\mathsf{CH} \subseteq \mathsf{D} \times \{0, 1\}$ of a c-Riemann solver. -/
def coherenceDomain (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
  {p | (p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 ∈ valveModes ∧ IsCoherentAt a C p.1 p.2.1 p.2.2}

@[simp]
theorem mem_coherenceDomain_iff (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    p ∈ coherenceDomain a C ↔
      (p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 ∈ valveModes ∧ IsCoherentAt a C p.1 p.2.1 p.2.2 := by
  rfl

/-- Incoherence domain $\mathsf{CH}^\complement = (\mathsf{D} \times \{0, 1\}) \setminus
\mathsf{CH}$. -/
def incoherenceDomain (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
  {p | (p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 ∈ valveModes} \ coherenceDomain a C

@[simp]
theorem mem_incoherenceDomain_iff (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    p ∈ incoherenceDomain a C ↔
      ((p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 ∈ valveModes) ∧ ¬ IsCoherentAt a C p.1 p.2.1 p.2.2 := by
  simp only [incoherenceDomain, Set.mem_sdiff, mem_ofPred_eq, mem_coherenceDomain_iff]
  tauto

/-- Coherent global c-solution of the Cauchy problem whose spatial traces at $x = 0$ are fixed
points of $C$ for almost every $t > 0$. -/
def IsCoherentCSolution (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (u₀ : ℝ → ℝ × ℝ) (h₀ : ℝ) (u : ℝ → ℝ → ℝ × ℝ) (h : ℝ → ℝ) : Prop :=
  IsGlobalCSolution a u₀ h₀ u h ∧
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (leftTrace (u t) 0, rightTrace (u t) 0) ∈ riemannDomain ∧
        C (leftTrace (u t) 0, rightTrace (u t) 0, h t) =
          (leftTrace (u t) 0, rightTrace (u t) 0, h t)

theorem isCoherentCSolution_def (a : ℝ) (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ)
    (u₀ : ℝ → ℝ × ℝ) (h₀ : ℝ) (u : ℝ → ℝ → ℝ × ℝ) (h : ℝ → ℝ) :
    IsCoherentCSolution a C u₀ h₀ u h ↔
      IsGlobalCSolution a u₀ h₀ u h ∧
        ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
          (leftTrace (u t) 0, rightTrace (u t) 0) ∈ riemannDomain ∧
            C (leftTrace (u t) 0, rightTrace (u t) 0, h t) =
              (leftTrace (u t) 0, rightTrace (u t) 0, h t) := by
  rfl

end Papers.arxiv_2610_18242

end
