module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# Coupled Hydraulic-Structural Offshore Drilling Model and Distributed Bristle Friction

This module formalizes Section 2 and the analytical signal-processing and
parameterization definitions of Section 4 of Luigi Romano and Ole Morten
Aamo, *"The role of distributed friction dynamics on heave-induced motion of offshore drilling
systems: modelling, analysis, and simulations"*, `arXiv:2610.22189v3`.

## Main declarations

* `Papers.arxiv_2610_22189.WellboreGeometry`: geometric and material medium of the coupled
  drillstring, annulus, and bottom-hole 1D transmission lines.
* `Papers.arxiv_2610_22189.WellboreGeometry.Ap`, `WellboreGeometry.Ai`, `WellboreGeometry.As`,
  `WellboreGeometry.dHydP`, `WellboreGeometry.dHydA`, `WellboreGeometry.dHydB`: cross-sectional
  areas and hydraulic diameters.
* `Papers.arxiv_2610_22189.WellboreGeometry.velPipe`, `WellboreGeometry.velAnnulus`,
  `WellboreGeometry.velBottom`, `WellboreGeometry.relVelPipe`,
  `WellboreGeometry.annulusClingingFactor`, `WellboreGeometry.relVelAnnulus`,
  `WellboreGeometry.fanningViscousDrag`, `WellboreGeometry.annulusInnerDrag`,
  `WellboreGeometry.annulusOuterDrag`, `WellboreGeometry.laminarFanningFactor`: fluid velocities,
  mud-clinging relative velocities, and Fanning viscous drag laws.
* `Papers.arxiv_2610_22189.FrBDIdx`, `KelvinVoigtRheology`, `regAbs`,
  `KelvinVoigtRheology.gRate`, `WellboreGeometry.effectiveTension`,
  `WellboreGeometry.normalContactLoad`, `WellboreGeometry.contactFrictionForce`: distributed
  Generalized Kelvin-Voigt bristle friction rheology.
* `Papers.arxiv_2610_22189.WellboreGeometry.sourcePipe`, `WellboreGeometry.sourceAnnulus`,
  `WellboreGeometry.sourceString`, `WellboreGeometry.sourceBottom`,
  `WellboreGeometry.IsPhysicalPDESolution`, `KelvinVoigtRheology.IsFrBDODESolution`: coupled
  hydraulic-structural PDEs and
  distributed FrBD ODEs.
* `Papers.arxiv_2610_22189.WellboreGeometry.SatisfiesCommonBC`,
  `WellboreGeometry.SatisfiesOpenPipeBC`, `WellboreGeometry.SatisfiesClosedBitBC`: physical
  boundary conditions.
* `Papers.arxiv_2610_22189.table1WellboreGeometry`, `piecewiseInclinationPipe`,
  `spatialFrictionCoeff`, `table1KelvinVoigtRheology`: nominal physical instantiation from Table 1.
* `Papers.arxiv_2610_22189.fundamentalHarmonicGain`, `totalHarmonicDistortion`,
  `raoWeightedSpectrum`, `spectralCoherenceSq`: frequency-domain amplification, total harmonic
  distortion, RAO spectrum, and spectral coherence.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 2 (lines 286–469) and Section 4
  (lines 800–1031).

## Formalization Notes

In `manuscript.tex:370`, the prose writes `θ_p(z)` as a minor slip for `θ_b(z)` in
Eq. (12) (`manuscript.tex:367`).

In `manuscript.tex:394`, the right-hand side writes `v_a(p_a, z)` as a typographical slip for
`v_a(q_a, z)` matching the left-hand side `v_{rel,a}(q_a, v, z)`.

In `manuscript.tex:812–814` (Eq. (60)), the nominal inclination profile `θ_p(z)` is continuous
and piecewise linear (`piecewiseInclinationPipe`), so `WellboreGeometry` only requires
`ContinuousOn θp (Icc 0 1)` (`hθp_cont`), matching `hθb_cont`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real
open scoped unitInterval NNReal

/-! ### 1. State index conventions and canonical norms -/

/-- Index type `Unit ⊕ Fin n₁ ⊕ Fin n₂` for the `n_X = n₁ + n₂ + 1` distributed FrBD internal
states `[f, x_{1,1}, ..., x_{n₁,1}, x_{1,2}, ..., x_{n₂,2}]^T`. -/
abbrev FrBDIdx (n₁ n₂ : ℕ) : Type := Unit ⊕ Fin n₁ ⊕ Fin n₂

/-- Cardinality of `FrBDIdx n₁ n₂` equals `n₁ + n₂ + 1`. -/
theorem card_frBDIdx (n₁ n₂ : ℕ) : Fintype.card (FrBDIdx n₁ n₂) = n₁ + n₂ + 1 := by
  simp [FrBDIdx, add_comm]

/-! ### 2. Wellbore and drillstring geometry -/

/-- Geometric and material medium of the coupled 1D offshore drilling transmission-line model,
comprising pipe/bottom-hole lengths `Ls, Lb > 0`, bulk modulus `β > 0`,
fluid density `ρ > 0`, Young's modulus `E > 0`, steel density `ρs > 0`, gravitational acceleration
`grav`, inner pipe diameter `dp`, inner/outer annulus diameters `dai, dao` with
`0 < dp z < dai z < dao z`, bottom-hole diameter `db > 0`, annulus flow area `Aa > 0`, bottom-hole
flow area `Ab > 0`, and inclination profiles `θp, θb` on `[0, 1]`. -/
@[ext]
structure WellboreGeometry where
  /-- Drillstring section length `L_s > 0`. -/
  Ls : ℝ
  /-- Bottom-hole section length `L_b > 0`. -/
  Lb : ℝ
  /-- Drilling mud bulk modulus `β > 0`. -/
  β : ℝ
  /-- Drilling mud density `ρ > 0`. -/
  ρ : ℝ
  /-- Drillstring Young's modulus `E > 0`. -/
  E : ℝ
  /-- Drillstring steel density `ρ_s > 0`. -/
  ρs : ℝ
  /-- Gravitational acceleration `g`. -/
  grav : ℝ
  /-- Inner drillstring pipe diameter `d_p(z)`. -/
  dp : ℝ → ℝ
  /-- Outer drillstring (inner annulus) diameter `d_{a,i}(z)`. -/
  dai : ℝ → ℝ
  /-- Wellbore wall (outer annulus) diameter `d_{a,o}(z)`. -/
  dao : ℝ → ℝ
  /-- Bottom-hole diameter `d_b(z)`. -/
  db : ℝ → ℝ
  /-- Annulus cross-sectional flow area `A_a(z)`. -/
  Aa : ℝ → ℝ
  /-- Bottom-hole cross-sectional flow area `A_b(z)`. -/
  Ab : ℝ → ℝ
  /-- Drillstring inclination angle `θ_p(z)` relative to gravity. -/
  θp : ℝ → ℝ
  /-- Bottom-hole inclination angle `θ_b(z)` relative to gravity. -/
  θb : ℝ → ℝ
  /-- Positivity of drillstring length `L_s`. -/
  hLs : 0 < Ls
  /-- Positivity of bottom-hole length `L_b`. -/
  hLb : 0 < Lb
  /-- Positivity of fluid bulk modulus `β`. -/
  hβ : 0 < β
  /-- Positivity of fluid density `ρ`. -/
  hρ : 0 < ρ
  /-- Positivity of Young's modulus `E`. -/
  hE : 0 < E
  /-- Positivity of steel density `ρ_s`. -/
  hρs : 0 < ρs
  /-- Strict positivity of inner pipe diameter `d_p` on `[0, 1]`. -/
  hdp_pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < dp z
  /-- Outer drillstring diameter exceeds inner pipe diameter (`d_p(z) < d_{a,i}(z)`). -/
  hdai_gt_dp : ∀ z ∈ Icc (0 : ℝ) 1, dp z < dai z
  /-- Wellbore wall diameter exceeds outer drillstring diameter (`d_{a,i}(z) < d_{a,o}(z)`). -/
  hdao_gt_dai : ∀ z ∈ Icc (0 : ℝ) 1, dai z < dao z
  /-- Strict positivity of bottom-hole diameter `d_b` on `[0, 1]`. -/
  hdb_pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < db z
  /-- Strict positivity of annulus flow area `A_a` on `[0, 1]`. -/
  hAa_pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < Aa z
  /-- Strict positivity of bottom-hole flow area `A_b` on `[0, 1]`. -/
  hAb_pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < Ab z
  /-- `C^1` regularity of `d_p` on `[0, 1]`. -/
  hdp_c1 : ContDiffOn ℝ 1 dp (Icc 0 1)
  /-- `C^1` regularity of `d_{a,i}` on `[0, 1]`. -/
  hdai_c1 : ContDiffOn ℝ 1 dai (Icc 0 1)
  /-- `C^1` regularity of `d_{a,o}` on `[0, 1]`. -/
  hdao_c1 : ContDiffOn ℝ 1 dao (Icc 0 1)
  /-- `C^1` regularity of `d_b` on `[0, 1]`. -/
  hdb_c1 : ContDiffOn ℝ 1 db (Icc 0 1)
  /-- `C^1` regularity of `A_a` on `[0, 1]`. -/
  hAa_c1 : ContDiffOn ℝ 1 Aa (Icc 0 1)
  /-- `C^1` regularity of `A_b` on `[0, 1]`. -/
  hAb_c1 : ContDiffOn ℝ 1 Ab (Icc 0 1)
  /-- Continuity of `θ_p` on `[0, 1]`. -/
  hθp_cont : ContinuousOn θp (Icc 0 1)
  /-- Continuity of `θ_b` on `[0, 1]`. -/
  hθb_cont : ContinuousOn θb (Icc 0 1)

namespace WellboreGeometry

variable (G : WellboreGeometry)

/-- Inner drillstring flow cross-sectional area `A_p(z) = (π / 4) d_p(z)^2`. -/
@[expose] def Ap (z : ℝ) : ℝ := (Real.pi / 4) * G.dp z ^ 2

/-- External drillstring pipe area `A_i(z) = (π / 4) d_{a,i}(z)^2`. -/
@[expose] def Ai (z : ℝ) : ℝ := (Real.pi / 4) * G.dai z ^ 2

/-- Drillstring steel cross-sectional area `A_s(z) = A_i(z) - A_p(z)`. -/
@[expose] def As (z : ℝ) : ℝ := G.Ai z - G.Ap z

/-- Hydraulic diameter `d_{hyd,p}(z) = d_p(z)` of the drillstring pipe. -/
@[expose] def dHydP (z : ℝ) : ℝ := G.dp z

/-- Hydraulic diameter `d_{hyd,a}(z) = d_{a,o}(z) - d_{a,i}(z)` of the annulus. -/
@[expose] def dHydA (z : ℝ) : ℝ := G.dao z - G.dai z

/-- Hydraulic diameter `d_{hyd,b}(z) = d_b(z)` of the bottom-hole section. -/
@[expose] def dHydB (z : ℝ) : ℝ := G.db z

/-- Strict positivity of outer drillstring diameter `d_{a,i}(z)` on `[0, 1]`. -/
theorem hdai_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < G.dai z :=
  lt_trans (G.hdp_pos z hz) (G.hdai_gt_dp z hz)

/-- Strict positivity of outer annulus diameter `d_{a,o}(z)` on `[0, 1]`. -/
theorem hdao_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < G.dao z :=
  lt_trans (G.hdai_pos hz) (G.hdao_gt_dai z hz)

/-- Strict positivity of inner drillstring area `A_p(z)` on `[0, 1]`. -/
theorem hAp_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < G.Ap z := by
  unfold Ap
  positivity [Real.pi_pos, G.hdp_pos z hz]

/-- Strict positivity of external drillstring pipe area `A_i(z)` on `[0, 1]`. -/
theorem hAi_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < G.Ai z := by
  unfold Ai
  positivity [Real.pi_pos, G.hdai_pos hz]

/-- Strict positivity of drillstring steel area `A_s(z) = A_i(z) - A_p(z)` on `[0, 1]`. -/
theorem hAs_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < G.As z := by
  unfold As Ai Ap
  have hpi : 0 < Real.pi / 4 := by positivity [Real.pi_pos]
  have hsq : G.dp z ^ 2 < G.dai z ^ 2 :=
    sq_lt_sq' (by linarith [G.hdp_pos z hz, G.hdai_pos hz]) (G.hdai_gt_dp z hz)
  nlinarith

/-- Strict positivity of annulus hydraulic diameter `d_{hyd,a}(z)` on `[0, 1]`. -/
theorem hdHydA_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < G.dHydA z :=
  sub_pos.mpr (G.hdao_gt_dai z hz)

/-- `C^1` regularity of `A_p` on `[0, 1]`. -/
theorem hAp_c1 : ContDiffOn ℝ 1 G.Ap (Icc 0 1) :=
  contDiffOn_const.mul (G.hdp_c1.pow 2)

/-- `C^1` regularity of `A_i` on `[0, 1]`. -/
theorem hAi_c1 : ContDiffOn ℝ 1 G.Ai (Icc 0 1) :=
  contDiffOn_const.mul (G.hdai_c1.pow 2)

/-- `C^1` regularity of `A_s` on `[0, 1]`. -/
theorem hAs_c1 : ContDiffOn ℝ 1 G.As (Icc 0 1) :=
  G.hAi_c1.sub G.hAp_c1

/-! ### 3. Fluid velocities, mud-clinging relative velocities, and viscous drag -/

/-- Drillstring fluid velocity `v_p(q_p, z) = q_p / A_p(z)`. -/
@[expose] def velPipe (qp z : ℝ) : ℝ := qp / G.Ap z

/-- Annulus fluid velocity `v_a(q_a, z) = q_a / A_a(z)`. -/
@[expose] def velAnnulus (qa z : ℝ) : ℝ := qa / G.Aa z

/-- Bottom-hole fluid velocity `v_b(q_b, z) = q_b / A_b(z)`. -/
@[expose] def velBottom (qb z : ℝ) : ℝ := qb / G.Ab z

/-- Relative velocity `v_{rel,p}(q_p, v, z) = v_p(q_p, z) - v` inside the drillstring. -/
@[expose] def relVelPipe (qp v z : ℝ) : ℝ := G.velPipe qp z - v

/-- Mud-clinging geometric factor
`1 / (2 ln(d_{a,o}(z) / d_{a,i}(z))) - d_{a,i}(z)^2 / (d_{a,o}(z)^2 - d_{a,i}(z)^2)`
multiplying the drillstring velocity in the annulus relative velocity. -/
@[expose] def annulusClingingFactor (z : ℝ) : ℝ :=
  1 / (2 * Real.log (G.dao z / G.dai z)) - G.dai z ^ 2 / (G.dao z ^ 2 - G.dai z ^ 2)

/-- Relative velocity `v_{rel,a}(q_a, v, z)` in the annulus accounting for mud clinging. -/
@[expose] def relVelAnnulus (qa v z : ℝ) : ℝ := G.velAnnulus qa z - G.annulusClingingFactor z * v

/-- Relative velocity `v_{rel,b}(q_b, z) = v_b(q_b, z)` in the bottom-hole section. -/
@[expose] def relVelBottom (qb z : ℝ) : ℝ := G.velBottom qb z

/-- Denominators in `annulusClingingFactor` are strictly positive for all `z ∈ [0, 1]`. -/
theorem annulusClinging_denoms_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < 2 * Real.log (G.dao z / G.dai z) ∧ 0 < G.dao z ^ 2 - G.dai z ^ 2 := by
  have hdai := G.hdai_pos hz
  have hgt := G.hdao_gt_dai z hz
  have hrat : 1 < G.dao z / G.dai z := (one_lt_div hdai).mpr hgt
  refine ⟨by positivity [Real.log_pos hrat], sub_pos.mpr ?_⟩
  exact sq_lt_sq' (by linarith) hgt

/-- Fanning viscous drag `D_k(v_{rel,k}, z) = 2 ρ v_{rel,k}^2 f_k(v_{rel,k}, z) / d_{hyd,k}(z)`. -/
def fanningViscousDrag (dHyd : ℝ → ℝ) (fanning : ℝ → ℝ → ℝ) (vRel z : ℝ) : ℝ :=
  2 * G.ρ * vRel ^ 2 * fanning vRel z / dHyd z

/-- Inner-wall share `D_{a,i}(v_{rel,a}, z) = d_{a,i}(z) / (d_{a,o}(z) + d_{a,i}(z)) D_a` of
annulus viscous drag. -/
@[expose] def annulusInnerDrag (Da : ℝ → ℝ → ℝ) (vRelA z : ℝ) : ℝ :=
  G.dai z / (G.dao z + G.dai z) * Da vRelA z

theorem annulusInnerDrag_def (Da : ℝ → ℝ → ℝ) (vRelA z : ℝ) :
    G.annulusInnerDrag Da vRelA z = G.dai z / (G.dao z + G.dai z) * Da vRelA z := rfl

/-- Outer-wall share `D_{a,o}(v_{rel,a}, z) = d_{a,o}(z) / (d_{a,o}(z) + d_{a,i}(z)) D_a` of
annulus viscous drag. -/
@[expose] def annulusOuterDrag (Da : ℝ → ℝ → ℝ) (vRelA z : ℝ) : ℝ :=
  G.dao z / (G.dao z + G.dai z) * Da vRelA z

theorem annulusOuterDrag_def (Da : ℝ → ℝ → ℝ) (vRelA z : ℝ) :
    G.annulusOuterDrag Da vRelA z = G.dao z / (G.dao z + G.dai z) * Da vRelA z := rfl

/-- The inner and outer annulus wall drags sum identically to total annulus drag `D_a` on
`[0, 1]`. -/
@[simp]
theorem annulusInnerDrag_add_annulusOuterDrag (Da : ℝ → ℝ → ℝ) (vRelA : ℝ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    G.annulusInnerDrag Da vRelA z + G.annulusOuterDrag Da vRelA z = Da vRelA z := by
  unfold annulusInnerDrag annulusOuterDrag
  have hsum : G.dao z + G.dai z ≠ 0 := ne_of_gt (add_pos (G.hdao_pos hz) (G.hdai_pos hz))
  calc
    G.dai z / (G.dao z + G.dai z) * Da vRelA z + G.dao z / (G.dao z + G.dai z) * Da vRelA z
        = (G.dao z + G.dai z) / (G.dao z + G.dai z) * Da vRelA z := by ring
    _ = Da vRelA z := by rw [div_self hsum, one_mul]

/-- Laminar Fanning friction factor `f_k(v_{rel,k}, z) = A_k(z) k_{fric} / (2 ρ d_{hyd,k}(z) v)`
from Section 4.1 (`v ≠ 0`), reducing `fanningViscousDrag` to the linear laminar drag
`A_k(z) k_{fric} v_{rel,k} / d_{hyd,k}(z)^2`. -/
def laminarFanningFactor (Ak dHyd : ℝ → ℝ) (kFric vRel z : ℝ) : ℝ :=
  Ak z * kFric / (2 * G.ρ * dHyd z * vRel)

/-- Laminar viscous drag `D_k^{lam}(v_{rel,k}, z) = A_k(z) k_{fric} v_{rel,k} / d_{hyd,k}(z)^2`,
agreeing with `fanningViscousDrag` for all `v_{rel,k} ≠ 0` and extending smoothly across `0`. -/
@[expose] def laminarViscousDrag (Ak dHyd : ℝ → ℝ) (kFric vRel z : ℝ) : ℝ :=
  Ak z * kFric * vRel / dHyd z ^ 2

/-- For nonzero relative velocity, `fanningViscousDrag` with `laminarFanningFactor` equals
`laminarViscousDrag`. -/
theorem fanningViscousDrag_laminar_eq (Ak dHyd : ℝ → ℝ) (kFric : ℝ) {vRel z : ℝ}
    (hv : vRel ≠ 0) (hd : dHyd z ≠ 0) :
    G.fanningViscousDrag dHyd (G.laminarFanningFactor Ak dHyd kFric) vRel z =
      laminarViscousDrag Ak dHyd kFric vRel z := by
  unfold fanningViscousDrag laminarFanningFactor laminarViscousDrag
  have hρ_ne : G.ρ ≠ 0 := ne_of_gt G.hρ
  field_simp [hv, hd, hρ_ne]

/-! ### 4. Effective tension, normal contact load, and coupled PDE source functions -/

/-- Effective axial tension `A_s(z) σ_e(u, z) = A_s(z) σ + A_i(z) p_a - A_p(z) p_p`, where `u =
[p_p, q_p, p_a, q_a, p_b, q_b, σ, v]^T`. -/
@[expose] def effectiveTension (u : Fin 8 → ℝ) (z : ℝ) : ℝ :=
  G.As z * u 6 + G.Ai z * u 2 - G.Ap z * u 0

/-- Normal contact load per unit length
`F_n(u, z) = (ρ_s - ρ) g A_s(z) sin θ_p(z) + (A_s(z) σ_e(u, z) / L_s) θ_p'(z)`. -/
@[expose] def normalContactLoad (u : Fin 8 → ℝ) (z : ℝ) : ℝ :=
  (G.ρs - G.ρ) * G.grav * G.As z * Real.sin (G.θp z) +
    G.effectiveTension u z / G.Ls * derivWithin G.θp (Icc 0 1) z

theorem normalContactLoad_def (u : Fin 8 → ℝ) (z : ℝ) : G.normalContactLoad u z =
    (G.ρs - G.ρ) * G.grav * G.As z * Real.sin (G.θp z) +
      G.effectiveTension u z / G.Ls * derivWithin G.θp (Icc 0 1) z := rfl

/-- Tangential drillstring-wellbore contact friction `F_s(X, u, z) = F_n(u, z) f`. -/
@[expose] def contactFrictionForce {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (u : Fin 8 → ℝ) (z : ℝ) :
    ℝ :=
  G.normalContactLoad u z * X (.inl ())

theorem contactFrictionForce_def {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (u : Fin 8 → ℝ) (z : ℝ) :
    G.contactFrictionForce X u z = G.normalContactLoad u z * X (.inl ()) := rfl

/-- Hydraulic source `f_p(X, u, z)` in the drillstring momentum equation. -/
@[expose] def sourcePipe (Dp : ℝ → ℝ → ℝ) (u : Fin 8 → ℝ) (z : ℝ) : ℝ :=
  G.Ap z * G.grav * Real.cos (G.θp z) - G.Ap z / G.ρ * Dp (G.relVelPipe (u 1) (u 7) z) z

theorem sourcePipe_def (Dp : ℝ → ℝ → ℝ) (u : Fin 8 → ℝ) (z : ℝ) : G.sourcePipe Dp u z =
    G.Ap z * G.grav * Real.cos (G.θp z) - G.Ap z / G.ρ * Dp (G.relVelPipe (u 1) (u 7) z) z :=
  rfl

/-- Hydraulic source `f_a(X, u, z)` in the annulus momentum equation. -/
@[expose] def sourceAnnulus (Da : ℝ → ℝ → ℝ) (u : Fin 8 → ℝ) (z : ℝ) : ℝ :=
  G.Aa z * G.grav * Real.cos (G.θp z) -
    G.Aa z / G.ρ *
      (G.annulusInnerDrag Da (G.relVelAnnulus (u 3) (u 7) z) z +
        G.annulusOuterDrag Da (G.relVelAnnulus (u 3) (u 7) z) z)

theorem sourceAnnulus_def (Da : ℝ → ℝ → ℝ) (u : Fin 8 → ℝ) (z : ℝ) : G.sourceAnnulus Da u z =
    G.Aa z * G.grav * Real.cos (G.θp z) -
      G.Aa z / G.ρ *
        (G.annulusInnerDrag Da (G.relVelAnnulus (u 3) (u 7) z) z +
          G.annulusOuterDrag Da (G.relVelAnnulus (u 3) (u 7) z) z) := rfl

/-- Structural source `f_s(X, u, z)` in the axial drillstring momentum equation. -/
@[expose] def sourceString {n₁ n₂ : ℕ} (Dp Da : ℝ → ℝ → ℝ) (X : FrBDIdx n₁ n₂ → ℝ) (u : Fin 8 → ℝ)
    (z : ℝ) : ℝ :=
  u 6 / (G.ρs * G.As z * G.Ls) * derivWithin G.As (Icc 0 1) z +
    G.contactFrictionForce X u z / (G.ρs * G.As z) +
    G.grav * Real.cos (G.θp z) +
    1 / (G.ρs * G.As z * G.Ls) *
      (u 2 * derivWithin G.Ai (Icc 0 1) z - u 0 * derivWithin G.Ap (Icc 0 1) z) +
    (G.Ap z * Dp (G.relVelPipe (u 1) (u 7) z) z +
        G.Aa z * G.annulusInnerDrag Da (G.relVelAnnulus (u 3) (u 7) z) z) /
      (G.As z * G.ρs)

theorem sourceString_def {n₁ n₂ : ℕ} (Dp Da : ℝ → ℝ → ℝ) (X : FrBDIdx n₁ n₂ → ℝ)
    (u : Fin 8 → ℝ) (z : ℝ) : G.sourceString Dp Da X u z =
    u 6 / (G.ρs * G.As z * G.Ls) * derivWithin G.As (Icc 0 1) z +
      G.contactFrictionForce X u z / (G.ρs * G.As z) +
      G.grav * Real.cos (G.θp z) +
      1 / (G.ρs * G.As z * G.Ls) *
        (u 2 * derivWithin G.Ai (Icc 0 1) z - u 0 * derivWithin G.Ap (Icc 0 1) z) +
      (G.Ap z * Dp (G.relVelPipe (u 1) (u 7) z) z +
          G.Aa z * G.annulusInnerDrag Da (G.relVelAnnulus (u 3) (u 7) z) z) /
        (G.As z * G.ρs) := rfl

/-- Hydraulic source `f_b(X, u, z)` in the bottom-hole momentum equation. -/
@[expose] def sourceBottom (Db : ℝ → ℝ → ℝ) (u : Fin 8 → ℝ) (z : ℝ) : ℝ :=
  G.Ab z * G.grav * Real.cos (G.θb z) - G.Ab z / G.ρ * Db (G.relVelBottom (u 5) z) z

theorem sourceBottom_def (Db : ℝ → ℝ → ℝ) (u : Fin 8 → ℝ) (z : ℝ) : G.sourceBottom Db u z =
    G.Ab z * G.grav * Real.cos (G.θb z) - G.Ab z / G.ρ * Db (G.relVelBottom (u 5) z) z :=
  rfl

/-- Classical pointwise satisfaction of the eight coupled physical PDEs on `(0, 1) × (0, T)`. -/
@[expose] def IsPhysicalPDESolution {n₁ n₂ : ℕ} (Dp Da Db : ℝ → ℝ → ℝ)
    (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (u : ℝ → ℝ → Fin 8 → ℝ) (T : ℝ) : Prop :=
  ∀ z ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
    (∀ m : Fin 8, DifferentiableAt ℝ (fun ζ ↦ u ζ t m) z) ∧
    (X z t (.inl ()) ≠ 0 → DifferentiableAt ℝ G.θp z) ∧
    HasDerivAt (fun s ↦ u z s 0)
      (-(G.β / (G.Ap z * G.Ls)) * deriv (fun ζ ↦ u ζ t 1) z) t ∧
    HasDerivAt (fun s ↦ u z s 1)
      (-(G.Ap z / (G.ρ * G.Ls)) * deriv (fun ζ ↦ u ζ t 0) z + G.sourcePipe Dp (u z t) z) t ∧
    HasDerivAt (fun s ↦ u z s 2)
      (-(G.β / (G.Aa z * G.Ls)) * deriv (fun ζ ↦ u ζ t 3) z) t ∧
    HasDerivAt (fun s ↦ u z s 3)
      (-(G.Aa z / (G.ρ * G.Ls)) * deriv (fun ζ ↦ u ζ t 2) z + G.sourceAnnulus Da (u z t) z) t ∧
    HasDerivAt (fun s ↦ u z s 4)
      (-(G.β / (G.Ab z * G.Lb)) * deriv (fun ζ ↦ u ζ t 5) z) t ∧
    HasDerivAt (fun s ↦ u z s 5)
      (-(G.Ab z / (G.ρ * G.Lb)) * deriv (fun ζ ↦ u ζ t 4) z + G.sourceBottom Db (u z t) z) t ∧
    HasDerivAt (fun s ↦ u z s 6)
      (G.E / G.Ls * deriv (fun ζ ↦ u ζ t 7) z) t ∧
    HasDerivAt (fun s ↦ u z s 7)
      (1 / (G.ρs * G.Ls) * deriv (fun ζ ↦ u ζ t 6) z + G.sourceString Dp Da (X z t) (u z t) z) t

/-! ### 5. Physical boundary conditions
-/

/-- Pressure drop `Δp(p_p, p_a) = p_p - p_a` across the drill bit. -/
@[expose] def bitPressureDrop (pp pa : ℝ) : ℝ := pp - pa

/-- The seven configuration-independent physical boundary conditions at time `t`
for exogenous input `U = [p_{ext}, v_{rig}, F_{bit}]^T` and bit-indicator `kBit ∈ {0, 1}`. -/
@[expose] def SatisfiesCommonBC (u : ℝ → Fin 8 → ℝ) (U : Fin 3 → ℝ) (kBit : ℝ) : Prop :=
  u 0 2 = U 0 ∧
  u 0 0 = U 0 ∧
  u 0 7 = U 1 ∧
  u 1 5 = 0 ∧
  u 0 4 = u 1 2 ∧
  u 1 6 = (kBit * U 2 - G.Ai 1 * u 1 2 + G.Ap 1 * u 1 0) / G.As 1 ∧
  u 0 5 = u 1 3 + u 1 1 + G.As 1 * u 1 7

/-- Full open-pipe physical boundary conditions ( together with `p_a(1) = p_p(1)`,
, where `k_{bit} = 0`). -/
@[expose] def SatisfiesOpenPipeBC (u : ℝ → Fin 8 → ℝ) (U : Fin 3 → ℝ) : Prop :=
  G.SatisfiesCommonBC u U 0 ∧ u 1 2 = u 1 0

/-- Full closed-pipe / bit physical boundary conditions ( together with
). For the closed pipe configuration, `kBit = 0` reduces the eighth boundary
condition to `q_p(1) = A_p(1) v(1)`. -/
@[expose] def SatisfiesClosedBitBC (u : ℝ → Fin 8 → ℝ) (U : Fin 3 → ℝ) (kBit Cd Abit : ℝ) : Prop :=
  G.SatisfiesCommonBC u U kBit ∧
    u 1 1 = G.Ap 1 * u 1 7 +
      kBit * Cd * Abit * Real.sqrt (2 * max (bitPressureDrop (u 1 0) (u 1 2)) 0 / G.ρ)

end WellboreGeometry

/-! ### 6. Distributed Generalized Kelvin-Voigt FrBD rheology -/

/-- Regularised absolute value `|v|_ε = √(v^2 + ε)`. -/
@[expose] def regAbs (ε v : ℝ) : ℝ := Real.sqrt (v ^ 2 + ε)

/-- At `ε = 0`, `regAbs` coincides with `abs`. -/
@[simp]
theorem regAbs_zero_left (v : ℝ) : regAbs 0 v = |v| := by
  simp [regAbs, Real.sqrt_sq_eq_abs]

/-- `|v| ≤ |v|_ε` for every `ε ≥ 0`. -/
theorem abs_le_regAbs {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) : |v| ≤ regAbs ε v := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Nonnegativity of `|v|_ε`. -/
theorem regAbs_nonneg (ε v : ℝ) : 0 ≤ regAbs ε v := Real.sqrt_nonneg _

/-- Upper bound `|v|_ε ≤ |v| + √ε` for `ε ≥ 0`. -/
theorem regAbs_le_abs_add_sqrt {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) :
    regAbs ε v ≤ |v| + Real.sqrt ε := by
  have h0 : 0 ≤ |v| + Real.sqrt ε := by positivity
  rw [regAbs, ← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  have hmul : 0 ≤ 2 * |v| * Real.sqrt ε := by positivity
  calc
    v ^ 2 + ε = |v| ^ 2 + (Real.sqrt ε) ^ 2 := by rw [sq_abs, Real.sq_sqrt hε]
    _ ≤ (|v| + Real.sqrt ε) ^ 2 := by linarith

/-- Uniform convergence bound `0 ≤ |v|_ε - |v| ≤ √ε` of `regAbs ε` to `abs` on `ℝ`. -/
theorem regAbs_sub_abs_bounds {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) :
    0 ≤ regAbs ε v - |v| ∧ regAbs ε v - |v| ≤ Real.sqrt ε :=
  ⟨sub_nonneg.mpr (abs_le_regAbs hε v), sub_le_iff_le_add'.mpr (regAbs_le_abs_add_sqrt hε v)⟩

/-- `regAbs ε` is globally `1`-Lipschitz on `ℝ` for every `ε ≥ 0`. -/
theorem lipschitzWith_one_regAbs {ε : ℝ} (hε : 0 ≤ ε) : LipschitzWith 1 (regAbs ε) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hcs : (x * y + ε) ^ 2 ≤ (x ^ 2 + ε) * (y ^ 2 + ε) := by
    have : 0 ≤ ε * (x - y) ^ 2 := by positivity
    nlinarith
  have hprod : x * y + ε ≤ regAbs ε x * regAbs ε y := by
    by_cases hxy : x * y + ε ≤ 0
    · exact hxy.trans (mul_nonneg (regAbs_nonneg ε x) (regAbs_nonneg ε y))
    · push Not at hxy
      rw [← Real.sqrt_sq hxy.le, regAbs, regAbs, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hcs
  have hsq : (regAbs ε x - regAbs ε y) ^ 2 ≤ (x - y) ^ 2 := by
    have hx2 : regAbs ε x ^ 2 = x ^ 2 + ε := Real.sq_sqrt (by positivity)
    have hy2 : regAbs ε y ^ 2 = y ^ 2 + ε := Real.sq_sqrt (by positivity)
    nlinarith
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- For `ε > 0`, `regAbs ε` is `C^1` on `ℝ` (`manuscript.tex:424`). -/
theorem contDiff_one_regAbs {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (regAbs ε) := by
  unfold regAbs
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun x ↦ ne_of_gt (by positivity)

/-- Spatially distributed Generalized Kelvin-Voigt bristle friction rheology,
with micro-stiffness `k₀(z) > 0`, relaxation times `τ₁, τ₂ > 0`, normalised branch dampings
`c₁, c₂ > 0`, regularisation parameter `ε ≥ 0`, and friction coefficient `μ(v, z) ≥ μMin > 0`. -/
@[ext]
structure KelvinVoigtRheology (n₁ n₂ : ℕ) where
  /-- Normalised micro-stiffness `k̄_0(z) > 0`. -/
  k₀ : ℝ → ℝ
  /-- Relaxation times `τ_{i,1}(z) > 0` of the first dissipative branch family. -/
  τ₁ : Fin n₁ → ℝ → ℝ
  /-- Normalised damping constants `c̄_{i,1}(z) > 0` of the first dissipative branch family. -/
  c₁ : Fin n₁ → ℝ → ℝ
  /-- Relaxation times `τ_{j,2}(z) > 0` of the second dissipative branch family. -/
  τ₂ : Fin n₂ → ℝ → ℝ
  /-- Normalised damping constants `c̄_{j,2}(z) > 0` of the second dissipative branch family. -/
  c₂ : Fin n₂ → ℝ → ℝ
  /-- Regularisation parameter `ε ≥ 0` in `|v|_ε = √(v^2 + ε)`. -/
  ε : ℝ
  /-- Minimum friction coefficient `μ_{min} > 0`. -/
  μMin : ℝ
  /-- Friction coefficient law `μ(v, z) ≥ μ_{min}`. -/
  μ : ℝ → ℝ → ℝ
  /-- Continuity of `k̄_0` on `[0, 1]`. -/
  hk₀_cont : ContinuousOn k₀ (Icc 0 1)
  /-- Continuity of `τ_{i,1}` on `[0, 1]`. -/
  hτ₁_cont : ∀ i, ContinuousOn (τ₁ i) (Icc 0 1)
  /-- Continuity of `c̄_{i,1}` on `[0, 1]`. -/
  hc₁_cont : ∀ i, ContinuousOn (c₁ i) (Icc 0 1)
  /-- Continuity of `τ_{j,2}` on `[0, 1]`. -/
  hτ₂_cont : ∀ j, ContinuousOn (τ₂ j) (Icc 0 1)
  /-- Continuity of `c̄_{j,2}` on `[0, 1]`. -/
  hc₂_cont : ∀ j, ContinuousOn (c₂ j) (Icc 0 1)
  /-- Strict positivity of `k̄_0` on `[0, 1]`. -/
  hk₀_pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < k₀ z
  /-- Strict positivity of `τ_{i,1}` on `[0, 1]`. -/
  hτ₁_pos : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1, 0 < τ₁ i z
  /-- Strict positivity of `c̄_{i,1}` on `[0, 1]`. -/
  hc₁_pos : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1, 0 < c₁ i z
  /-- Strict positivity of `τ_{j,2}` on `[0, 1]`. -/
  hτ₂_pos : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, 0 < τ₂ j z
  /-- Strict positivity of `c̄_{j,2}` on `[0, 1]`. -/
  hc₂_pos : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, 0 < c₂ j z
  /-- Nonnegativity of regularisation `ε`. -/
  hε_nonneg : 0 ≤ ε
  /-- Strict positivity of `μ_{min}`. -/
  hμMin_pos : 0 < μMin
  /-- Joint continuity of `μ` on `ℝ × [0, 1]`. -/
  hμ_cont : ContinuousOn (Function.uncurry μ) (univ ×ˢ Icc (0 : ℝ) 1)
  /-- Lower bound `μ_{min} ≤ μ(v, z)` on `ℝ × [0, 1]`. -/
  hμ_ge : ∀ v, ∀ z ∈ Icc (0 : ℝ) 1, μMin ≤ μ v z

namespace KelvinVoigtRheology

variable {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)

/-- Frictional rate function `g(v, z) = |v|_ε / μ(v, z)`. -/
@[expose] def gRate (v z : ℝ) : ℝ := regAbs R.ε v / R.μ v z

theorem gRate_def (v z : ℝ) : R.gRate v z = regAbs R.ε v / R.μ v z := rfl

/-- Strict positivity of `μ(v, z)` on `ℝ × [0, 1]`. -/
theorem hμ_pos (v : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 < R.μ v z :=
  lt_of_lt_of_le R.hμMin_pos (R.hμ_ge v z hz)

/-- Nonnegativity of `g(v, z)` on `ℝ × [0, 1]`. -/
theorem gRate_nonneg (v : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ R.gRate v z :=
  div_nonneg (regAbs_nonneg R.ε v) (R.hμ_pos v hz).le

/-- Right-hand side of the distributed FrBD ODE system driven by velocity `v`
at spatial location `z`. -/
@[expose] def odeRHS (X : FrBDIdx n₁ n₂ → ℝ) (v z : ℝ) : FrBDIdx n₁ n₂ → ℝ
  | .inl () =>
      -R.k₀ z * R.gRate v z * X (.inl ()) - R.k₀ z * v -
        R.k₀ z * ∑ i : Fin n₁, (-X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z) +
        R.k₀ z * ∑ j : Fin n₂, (-X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z)
  | .inr (.inl i) => -X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z
  | .inr (.inr j) => -X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z

theorem odeRHS_def (X : FrBDIdx n₁ n₂ → ℝ) (v z : ℝ) : R.odeRHS X v z = fun
    | .inl () =>
        -R.k₀ z * R.gRate v z * X (.inl ()) - R.k₀ z * v -
          R.k₀ z * ∑ i : Fin n₁, (-X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z) +
          R.k₀ z * ∑ j : Fin n₂, (-X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z)
    | .inr (.inl i) => -X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z
    | .inr (.inr j) => -X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z := by
  ext k; rcases k with ⟨⟩ | i | j <;> rfl

/-- Classical time-differentiable satisfaction of the distributed FrBD ODE system on `[0, 1] ×
[0, T]`. -/
@[expose] def IsFrBDODESolution (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (v : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ k : FrBDIdx n₁ n₂,
    HasDerivWithinAt (fun s ↦ X z s k) (R.odeRHS (X z t) (v z t) z k) (Icc 0 T) t

end KelvinVoigtRheology


/-! ### 7. Section 4 simulation profiles and Table 1 physical instantiation -/

/-- Inclination profile `θ_p(z)` of Eq. (60) (`manuscript.tex:812–814`, piecewise-linear
build-up from vertical to horizontal). -/
@[expose] def piecewiseInclinationPipe (Ls z : ℝ) : ℝ :=
  if Ls * z < 1500 then 0
  else if Ls * z < 1500 + Real.pi / 2 * 500 then (Ls * z - 1500) / 500
  else Real.pi / 2

/-- Closed-form clamping identity
`piecewiseInclinationPipe Ls z = min (π / 2) (max 0 ((Ls * z - 1500) / 500))`. -/
theorem piecewiseInclinationPipe_eq_min_max (Ls z : ℝ) :
    piecewiseInclinationPipe Ls z = min (Real.pi / 2) (max 0 ((Ls * z - 1500) / 500)) := by
  unfold piecewiseInclinationPipe
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  split_ifs with h1 h2
  · have hlt : (Ls * z - 1500) / 500 < 0 := by linarith
    rw [max_eq_left hlt.le, min_eq_right hpi]
  · have hge : 0 ≤ (Ls * z - 1500) / 500 := by linarith
    have hlt : (Ls * z - 1500) / 500 < Real.pi / 2 := by linarith
    rw [max_eq_right hge, min_eq_right hlt.le]
  · have hge : Real.pi / 2 ≤ (Ls * z - 1500) / 500 := by linarith
    rw [max_eq_right (hpi.trans hge), min_eq_left hge]

/-- `piecewiseInclinationPipe Ls` is globally continuous on `ℝ`. -/
theorem continuous_piecewiseInclinationPipe (Ls : ℝ) :
    Continuous (piecewiseInclinationPipe Ls) := by
  have heq : piecewiseInclinationPipe Ls =
      fun z ↦ min (Real.pi / 2) (max 0 ((Ls * z - 1500) / 500)) :=
    funext (piecewiseInclinationPipe_eq_min_max Ls)
  rw [heq]
  exact continuous_const.min (continuous_const.max
    (((continuous_const.mul continuous_id).sub continuous_const).div_const 500))

/-- Spatial tanh friction-coefficient profile
`μ(z) = μ_{min} + ((μ_{max} - μ_{min}) / 2) (1 - tanh((z - z_0) / δ))`. -/
@[expose] def spatialFrictionCoeff (μMin μMax z₀ δ z : ℝ) : ℝ :=
  μMin + (μMax - μMin) / 2 * (1 - Real.tanh ((z - z₀) / δ))

/-- `spatialFrictionCoeff` always lies strictly within `[μMin, μMax]` when `μMin ≤ μMax`. -/
theorem spatialFrictionCoeff_mem_Icc {μMin μMax z₀ δ : ℝ} (hμ : μMin ≤ μMax) (z : ℝ) :
    spatialFrictionCoeff μMin μMax z₀ δ z ∈ Icc μMin μMax := by
  unfold spatialFrictionCoeff
  have hlt := Real.abs_tanh_lt_one ((z - z₀) / δ)
  rw [abs_lt] at hlt
  constructor <;> nlinarith

/-- Nominal wellbore geometry with all physical constants from Table 1, piecewise-linear drillstring
inclination `θ_p(z) = piecewiseInclinationPipe 2500 z` (Eq. (60), `manuscript.tex:813`), and
horizontal bottom-hole inclination `θ_b(z) = π / 2` (Eq. (61), `manuscript.tex:817`). -/
@[expose] def table1WellboreGeometry : WellboreGeometry where
  Ls := 2500
  Lb := 1500
  β := 2e9
  ρ := 1200
  E := 2e11
  ρs := 7800
  grav := 981 / 100
  dp := fun _ ↦ 110 / 1000
  dai := fun _ ↦ 128 / 1000
  dao := fun _ ↦ 216 / 1000
  db := fun _ ↦ 216 / 1000
  Aa := fun _ ↦ Real.pi / 4 * ((216 / 1000 : ℝ) ^ 2 - (128 / 1000 : ℝ) ^ 2)
  Ab := fun _ ↦ Real.pi / 4 * (216 / 1000 : ℝ) ^ 2
  θp := piecewiseInclinationPipe 2500
  θb := fun _ ↦ Real.pi / 2
  hLs := by norm_num
  hLb := by norm_num
  hβ := by norm_num
  hρ := by norm_num
  hE := by norm_num
  hρs := by norm_num
  hdp_pos := fun _ _ ↦ by norm_num
  hdai_gt_dp := fun _ _ ↦ by norm_num
  hdao_gt_dai := fun _ _ ↦ by norm_num
  hdb_pos := fun _ _ ↦ by norm_num
  hAa_pos := fun _ _ ↦ by positivity [Real.pi_pos]
  hAb_pos := fun _ _ ↦ by positivity [Real.pi_pos]
  hdp_c1 := by exact contDiffOn_const
  hdai_c1 := by exact contDiffOn_const
  hdao_c1 := by exact contDiffOn_const
  hdb_c1 := by exact contDiffOn_const
  hAa_c1 := by exact contDiffOn_const
  hAb_c1 := by exact contDiffOn_const
  hθp_cont := (continuous_piecewiseInclinationPipe 2500).continuousOn
  hθb_cont := continuousOn_const

/-- Nominal distributed Generalized Kelvin-Voigt rheology with parameters from Table 1 and
spatial transition profile `spatialFrictionCoeff` (`manuscript.tex:820–823`). -/
@[expose] def table1KelvinVoigtRheology : KelvinVoigtRheology 1 1 where
  k₀ := fun _ ↦ 1e6
  τ₁ := fun _ _ ↦ 1 / 10
  c₁ := fun _ _ ↦ 100
  τ₂ := fun _ _ ↦ 1 / 10
  c₂ := fun _ _ ↦ 100
  ε := 1e-6
  μMin := 40 / 100
  μ := fun _ z ↦ spatialFrictionCoeff (40 / 100) (74 / 100) (80 / 100) (2 / 100) z
  hk₀_cont := continuousOn_const
  hτ₁_cont := fun _ ↦ continuousOn_const
  hc₁_cont := fun _ ↦ continuousOn_const
  hτ₂_cont := fun _ ↦ continuousOn_const
  hc₂_cont := fun _ ↦ continuousOn_const
  hk₀_pos := fun _ _ ↦ by norm_num
  hτ₁_pos := fun _ _ _ ↦ by norm_num
  hc₁_pos := fun _ _ _ ↦ by norm_num
  hτ₂_pos := fun _ _ _ ↦ by norm_num
  hc₂_pos := fun _ _ _ ↦ by norm_num
  hε_nonneg := by norm_num
  hμMin_pos := by norm_num
  hμ_cont := by
    have htanh : Continuous Real.tanh := by
      have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [heq]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
    have hcont : Continuous fun p : ℝ × ℝ ↦
        spatialFrictionCoeff (40 / 100) (74 / 100) (80 / 100) (2 / 100) p.2 := by
      unfold spatialFrictionCoeff
      exact continuous_const.add (continuous_const.mul
        (continuous_const.sub (htanh.comp ((continuous_snd.sub continuous_const).div_const _))))
    exact hcont.continuousOn
  hμ_ge := fun _ z _ ↦ (spatialFrictionCoeff_mem_Icc (by norm_num) z).1

/-! ### 8. Frequency-domain amplification, THD, RAO, and coherence -/

/-- Fundamental harmonic gain `G^{(1)}_{u → y} = ŷ_1 / û_1`. -/
def fundamentalHarmonicGain (uHat₁ yHat₁ : ℂ) : ℂ := yHat₁ / uHat₁

/-- Total harmonic distortion `THD = √(∑_{k=2}^K |ŷ_k|^2) / |ŷ_1|`,
indexed over higher harmonics `k ∈ Finset.Icc 2 K`. -/
def totalHarmonicDistortion (yHat : ℕ → ℂ) (K : ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.Icc 2 K, ‖yHat k‖ ^ 2) / ‖yHat 1‖

/-- Total harmonic distortion is nonnegative. -/
theorem totalHarmonicDistortion_nonneg (yHat : ℕ → ℂ) (K : ℕ) :
    0 ≤ totalHarmonicDistortion yHat K :=
  div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- RAO-weighted rig displacement spectrum `S_{rig}(f) = S_x(f) RAO(f)^2`.
-/
def raoWeightedSpectrum (Sx rao : ℝ → ℝ) (freq : ℝ) : ℝ := Sx freq * rao freq ^ 2

/-- RAO-weighted spectrum is nonnegative whenever the wave spectrum `S_x(f)` is nonnegative. -/
theorem raoWeightedSpectrum_nonneg {Sx : ℝ → ℝ} (rao : ℝ → ℝ) {freq : ℝ} (hS : 0 ≤ Sx freq) :
    0 ≤ raoWeightedSpectrum Sx rao freq :=
  mul_nonneg hS (sq_nonneg _)

/-- Squared spectral coherence `γ^2(f) = |S_{yu}(f)|^2 / (S_{yy}(f) S_{uu}(f))`
(Eq. (65), `manuscript.tex:1018`). -/
def spectralCoherenceSq (Syu : ℝ → ℂ) (Syy Suu : ℝ → ℝ) (freq : ℝ) : ℝ :=
  ‖Syu freq‖ ^ 2 / (Syy freq * Suu freq)

/-- Under positive auto-spectra `S_{yy}(f), S_{uu}(f) > 0` and the cross-spectral Cauchy-Schwarz
bound `|S_{yu}(f)|^2 ≤ S_{yy}(f) S_{uu}(f)`, the coherence index satisfies `0 ≤ γ^2(f) ≤ 1`. -/
theorem spectralCoherenceSq_mem_Icc {Syu : ℝ → ℂ} {Syy Suu : ℝ → ℝ} {freq : ℝ}
    (hSyy : 0 < Syy freq) (hSuu : 0 < Suu freq)
    (hcs : ‖Syu freq‖ ^ 2 ≤ Syy freq * Suu freq) :
    spectralCoherenceSq Syu Syy Suu freq ∈ Icc (0 : ℝ) 1 := by
  unfold spectralCoherenceSq
  have hden : 0 < Syy freq * Suu freq := mul_pos hSyy hSuu
  exact ⟨div_nonneg (sq_nonneg _) hden.le, (div_le_one hden).mpr hcs⟩

end Papers.arxiv_2610_22189
