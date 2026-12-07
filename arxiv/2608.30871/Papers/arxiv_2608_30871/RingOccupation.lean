module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Del Vecchio Del Vecchio, "On the
   relaxation problem in statistical mechanics", arXiv:2608.30871 (v2),
   https://arxiv.org/abs/2608.30871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30871.OccupationDynamics
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Measure.AddCircle
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Finite-Horizon Occupation Measure of a Free Particle on a Ring

Formalizes the single-particle ring model from *On the relaxation problem in statistical
mechanics* (`arXiv:2608.30871v2`, End Matter §2 and Supplementary Material §§1, 5): phase space
$\mathbb{T}_{2\pi} \times \mathbb{R}$, autonomous free-rotation flow, time reversal
$(\theta, \omega) \mapsto (\theta, -\omega)$, kinetic energy conservation, lap-count and
fractional-lap decomposition $T = (n + r)\tau$, finite-horizon joint and angular occupation
densities, uniform convergence to the stationary angular density $(2\pi)^{-1}$ as $T \to \infty$,
and forward-versus-backward reflection symmetry and finite-horizon asymmetry.

## Main declarations
- `Papers.arxiv_2608_30871.RingAngle`, `Papers.arxiv_2608_30871.RingState`: additive circle
  $\mathbb{R} / 2\pi\mathbb{Z}$ and ring phase space $\mathbb{T}_{2\pi} \times \mathbb{R}$.
- `Papers.arxiv_2608_30871.ringFlow`, `Papers.arxiv_2608_30871.ringTimeRev`: free-rotation
  autonomous flow and time-reversal involution $R(\theta, \omega) = (\theta, -\omega)$.
- `Papers.arxiv_2608_30871.ringPeriod`, `Papers.arxiv_2608_30871.ringLaps`,
  `Papers.arxiv_2608_30871.ringFract`: orbital period $\tau = 2\pi/\omega_0$, integer lap count
  $n = \lfloor T/\tau \rfloor$, and fractional lap $r = \{T/\tau\}$.
- `Papers.arxiv_2608_30871.ringForwardArc`, `Papers.arxiv_2608_30871.ringBackwardArc`:
  forward and backward swept arcs $I_r^+(\theta_0)$ and $I_r^-(\theta_0)$.
- `Papers.arxiv_2608_30871.ringAngularDensity`,
  `Papers.arxiv_2608_30871.ringBackwardAngularDensity`: finite-horizon angular occupation
  densities $\rho_T(\theta)$ and $\rho_{-T}(\theta)$.
- `Papers.arxiv_2608_30871.forwardOccupationMeasure_ringFlow_eq`: exact factorization
  $\mu_{T, (\theta_0, \omega_0)} = (\rho_T(\theta)\,d\theta) \otimes \delta_{\omega_0}$.
- `Papers.arxiv_2608_30871.tendsto_ringAngularDensity_uniform`: uniform convergence
  $\sup_\theta |\rho_T(\theta) - (2\pi)^{-1}| \to 0$ as $T \to \infty$.
- `Papers.arxiv_2608_30871.ringBackwardAngularDensity_reflect`,
  `Papers.arxiv_2608_30871.ringBackwardAngularDensity_ne_forward`: reflection identity
  $\rho_{-T}(2\theta_0 - \theta) = \rho_T(\theta)$ and strict asymmetry whenever $0 < r < 1$.

## Source correspondence
- End Matter §2: `ringFlow`, `ringEnergy`, `ringEnergy_ringFlow`, `ringPeriod`.
- SM §1 Eqs. (13)–(19) (`eq:rhoT_ring1`–`eq:rhoT_theta`): `ringHorizon_eq_laps_add_fract`,
  `ringForwardArc`, `ringAngularDensity`, `integral_ringAngularDensity_eq_one`,
  `forwardOccupationMeasure_ringFlow_eq`, `forwardOccupationMeasure_ringFlow_fst`.
- SM §1 Eq. (20) (`eq:rho_st_theta`): `abs_ringAngularDensity_sub_inv_two_pi_le`,
  `tendsto_ringAngularDensity_uniform`.
- SM §3 Eq. (24) (`eq:ab_definition`, `eq:ab_normalization`): `ringArcWeight`, `ringCompWeight`,
  `ringWeights_normalized`.
- SM §5 ("The ring"): `ringBackwardArc`, `ringBackwardArc_eq_preimage_reflect`,
  `ringBackwardAngularDensity`, `ringBackwardAngularDensity_reflect`,
  `backwardOccupationMeasure_ringFlow_eq`, `ringBackwardAngularDensity_ne_forward`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_30871

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section RingPhaseSpace

/-- Angle coordinate on the circle $\mathbb{T}_{2\pi} = \mathbb{R} / 2\pi\mathbb{Z}$. -/
abbrev RingAngle := AddCircle (2 * Real.pi)

/-- Phase space $(\theta, \omega) \in \mathbb{T}_{2\pi} \times \mathbb{R}$ on a ring. -/
abbrev RingState := RingAngle × ℝ

/-- Free-rotation autonomous flow $\Phi_t(\theta, \omega) = (\theta + \omega t \bmod 2\pi, \omega)$
(End Matter §2 and SM Eq. (14)). -/
@[expose] noncomputable def ringFlow (t : ℝ) (z : RingState) : RingState :=
  (z.1 + ((z.2 * t : ℝ) : RingAngle), z.2)

/-- Coordinate evaluation of `ringFlow`. -/
@[simp, grind =] theorem ringFlow_apply (t : ℝ) (θ : RingAngle) (ω : ℝ) :
    ringFlow t (θ, ω) = (θ + ((ω * t : ℝ) : RingAngle), ω) := rfl

/-- Time-reversal involution $R(\theta, \omega) = (\theta, -\omega)$ on the ring (SM §5). -/
@[expose] def ringTimeRev (z : RingState) : RingState := (z.1, -z.2)

/-- Coordinate evaluation of `ringTimeRev`. -/
@[simp, grind =] theorem ringTimeRev_apply (θ : RingAngle) (ω : ℝ) :
    ringTimeRev (θ, ω) = (θ, -ω) := rfl

/-- `ringFlow` is an autonomous one-parameter flow. -/
theorem isAutonomousFlow_ringFlow : IsAutonomousFlow ringFlow where
  map_zero z := by simp [ringFlow]
  map_add s t z := by
    simp only [ringFlow, mul_add, QuotientAddGroup.mk_add, add_comm (z.2 * s), add_assoc]

/-- `ringTimeRev` is a time-reversal symmetry of `ringFlow`. -/
theorem isTimeReversal_ringFlow : IsTimeReversal ringFlow ringTimeRev where
  involutive z := by simp [ringTimeRev]
  conj_flow t z := by simp only [ringTimeRev, ringFlow, neg_mul, mul_neg, neg_neg]

/-- Rotational kinetic energy $E(\theta, \omega) = \frac{1}{2} m \omega^2 R^2$ (End Matter §2). -/
@[expose] noncomputable def ringEnergy (m R : ℝ) (z : RingState) : ℝ :=
  (1 / 2) * m * z.2 ^ 2 * R ^ 2

/-- Coordinate evaluation of `ringEnergy`. -/
@[simp, grind =] theorem ringEnergy_apply (m R : ℝ) (θ : RingAngle) (ω : ℝ) :
    ringEnergy m R (θ, ω) = (1 / 2) * m * ω ^ 2 * R ^ 2 := rfl

/-- Kinetic energy is conserved along `ringFlow`. -/
@[simp, grind =] theorem ringEnergy_ringFlow (m R t : ℝ) (z : RingState) :
    ringEnergy m R (ringFlow t z) = ringEnergy m R z := rfl

/-- The forward ring trajectory $t \mapsto \Phi_t(z)$ is measurable. -/
theorem measurable_ringFlow (z : RingState) : Measurable fun t : ℝ ↦ ringFlow t z :=
  (measurable_const.add
    (AddCircle.measurable_mk'.comp (measurable_const.mul measurable_id))).prodMk measurable_const

end RingPhaseSpace

section RingPeriodAndArcs

/-- Orbital period $\tau = 2\pi / \omega_0$ (End Matter §2 and SM Eq. (13)). -/
noncomputable def ringPeriod (ω₀ : ℝ) : ℝ := 2 * Real.pi / ω₀

/-- Definitional unfolding of `ringPeriod`. -/
lemma ringPeriod_def (ω₀ : ℝ) : ringPeriod ω₀ = 2 * Real.pi / ω₀ := by rfl

/-- For $\omega_0 > 0$, the orbital period $\tau = 2\pi / \omega_0$ is strictly positive. -/
theorem ringPeriod_pos {ω₀ : ℝ} (hω : 0 < ω₀) : 0 < ringPeriod ω₀ := div_pos Real.two_pi_pos hω

/-- Completed lap count $n = \lfloor T / \tau \rfloor$ during horizon $T$ (SM Eq. (13)). -/
noncomputable def ringLaps (ω₀ T : ℝ) : ℕ := Int.toNat ⌊T / ringPeriod ω₀⌋

/-- Definitional unfolding of `ringLaps`. -/
lemma ringLaps_def (ω₀ T : ℝ) : ringLaps ω₀ T = Int.toNat ⌊T / ringPeriod ω₀⌋ := by rfl

/-- For $\omega_0 > 0$ and $T \ge 0$, `ringLaps ω₀ T = ⌊T / ringPeriod ω₀⌋₊`. -/
theorem ringLaps_eq_natFloor {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 ≤ T) :
    ringLaps ω₀ T = ⌊T / ringPeriod ω₀⌋₊ := by
  have hx : 0 ≤ T / ringPeriod ω₀ := div_nonneg hT (ringPeriod_pos hω).le
  refine Int.ofNat.inj ?_
  rw [ringLaps, Int.ofNat_eq_natCast, Int.ofNat_toNat, max_eq_left (Int.floor_nonneg.mpr hx)]
  exact (Int.natCast_floor_eq_floor hx).symm

/-- Fractional lap $r = \{T / \tau\} \in [0, 1)$ remaining after `ringLaps ω₀ T` laps
(SM Eq. (13)). -/
noncomputable def ringFract (ω₀ T : ℝ) : ℝ := Int.fract (T / ringPeriod ω₀)

/-- Definitional unfolding of `ringFract`. -/
lemma ringFract_def (ω₀ T : ℝ) : ringFract ω₀ T = Int.fract (T / ringPeriod ω₀) := by rfl

/-- The fractional lap $r = \{T / \tau\}$ is non-negative. -/
theorem ringFract_nonneg (ω₀ T : ℝ) : 0 ≤ ringFract ω₀ T := Int.fract_nonneg _

/-- The fractional lap $r = \{T / \tau\}$ is strictly less than $1$. -/
theorem ringFract_lt_one (ω₀ T : ℝ) : ringFract ω₀ T < 1 := Int.fract_lt_one _

/-- Decomposition $T = (n + r)\tau$ into integer laps $n$ and fractional lap $r$ (SM Eq. (16)). -/
theorem ringHorizon_eq_laps_add_fract {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 ≤ T) :
    T = ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T) * ringPeriod ω₀ := by
  have hτ : 0 < ringPeriod ω₀ := ringPeriod_pos hω
  have hx : 0 ≤ T / ringPeriod ω₀ := div_nonneg hT hτ.le
  rw [ringLaps, ← Int.cast_natCast, Int.ofNat_toNat, max_eq_left (Int.floor_nonneg.mpr hx),
    ringFract, Int.floor_add_fract, div_mul_cancel₀ T hτ.ne']

/-- For $\omega_0 > 0$ and $T > 0$, the normalized horizon $n + r = T / \tau$ is positive. -/
theorem ringLaps_add_fract_pos {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    0 < (ringLaps ω₀ T : ℝ) + ringFract ω₀ T := by
  have := ringPeriod_pos hω; have := ringHorizon_eq_laps_add_fract hω hT.le; nlinarith

/-- Forward swept arc $I_r^+(\theta_0) = \{\theta_0 + 2\pi u \bmod 2\pi : 0 \le u < r\}$
(SM Eq. (13)). -/
noncomputable def ringForwardArc (θ₀ : RingAngle) (r : ℝ) : Set RingAngle :=
  (fun u : ℝ ↦ θ₀ + ((2 * Real.pi * u : ℝ) : RingAngle)) '' Ico 0 r

/-- Backward swept arc $I_r^-(\theta_0) = \{\theta_0 - 2\pi u \bmod 2\pi : 0 \le u < r\}$
(SM §5). -/
noncomputable def ringBackwardArc (θ₀ : RingAngle) (r : ℝ) : Set RingAngle :=
  (fun u : ℝ ↦ θ₀ - ((2 * Real.pi * u : ℝ) : RingAngle)) '' Ico 0 r

/-- Chart characterization of `ringForwardArc θ₀ r` for $r \le 1$. -/
theorem ringForwardArc_eq_preimage {r : ℝ} (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    ringForwardArc θ₀ r =
      (fun θ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀) : ℝ)) ⁻¹'
        Ico 0 (2 * Real.pi * r) := by
  ext θ; simp only [ringForwardArc, mem_image, mem_Ico, mem_preimage]
  constructor
  · rintro ⟨u, ⟨hu0, hur⟩, rfl⟩
    have hmem : 2 * Real.pi * u ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [zero_add]; exact ⟨mul_nonneg Real.two_pi_pos.le hu0, by nlinarith [Real.two_pi_pos]⟩
    rw [add_sub_cancel_left, AddCircle.equivIco_coe_of_mem hmem]
    exact ⟨mul_nonneg Real.two_pi_pos.le hu0, mul_lt_mul_of_pos_left hur Real.two_pi_pos⟩
  · rintro ⟨hx0, hxr⟩
    refine ⟨(AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀) : ℝ) / (2 * Real.pi),
      ⟨div_nonneg hx0 Real.two_pi_pos.le, (div_lt_iff₀ Real.two_pi_pos).mpr (by linarith)⟩, ?_⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', AddCircle.coe_equivIco, add_sub_cancel]

/-- For $r \le 1$, `ringForwardArc θ₀ r` is Borel measurable. -/
theorem measurableSet_ringForwardArc {r : ℝ} (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    MeasurableSet (ringForwardArc θ₀ r) := by
  rw [ringForwardArc_eq_preimage hr1 θ₀]
  exact (measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable.comp (measurable_sub_const θ₀)))
    measurableSet_Ico

/-- For $r \le 1$, the Lebesgue volume of `ringForwardArc θ₀ r` is $2\pi r$. -/
theorem volume_ringForwardArc {r : ℝ} (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    volume (ringForwardArc θ₀ r) = ENNReal.ofReal (2 * Real.pi * r) := by
  rw [ringForwardArc_eq_preimage hr1 θ₀]
  have hm0 : Measurable fun ψ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 ψ : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  have hm : Measurable fun θ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀) : ℝ) :=
    hm0.comp (measurable_sub_const θ₀)
  rw [← Measure.map_apply hm measurableSet_Ico]
  change ((volume : Measure RingAngle).map
      ((fun ψ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 ψ : ℝ)) ∘ (· - θ₀)))
    (Ico 0 (2 * Real.pi * r)) = _
  rw [← Measure.map_map hm0 (measurable_sub_const θ₀),
    (measurePreserving_sub_right volume θ₀).map_eq, AddCircle.map_coe_equivIco_volume 0,
    Measure.restrict_apply measurableSet_Ico]
  have hsub : Ico 0 (2 * Real.pi * r) ⊆ Ico (0 : ℝ) (0 + 2 * Real.pi) := fun x hx ↦ by
    rw [zero_add]; exact ⟨hx.1, hx.2.trans_le (by nlinarith [Real.two_pi_pos])⟩
  rw [inter_eq_left.mpr hsub, Real.volume_Ico, sub_zero]

/-- Reflection $\theta \mapsto 2\theta_0 - \theta$ sends `ringForwardArc θ₀ r` preimage-wise onto
`ringBackwardArc θ₀ r` (SM §5). -/
theorem ringBackwardArc_eq_preimage_reflect (θ₀ : RingAngle) (r : ℝ) :
    (fun θ : RingAngle ↦ (2 : ℕ) • θ₀ - θ) ⁻¹' ringForwardArc θ₀ r = ringBackwardArc θ₀ r := by
  ext θ; simp only [mem_preimage, ringForwardArc, ringBackwardArc, mem_image]
  constructor
  · rintro ⟨u, hu, heq⟩
    refine ⟨u, hu, ?_⟩
    have h1 : θ = (2 : ℕ) • θ₀ - (θ₀ + ((2 * Real.pi * u : ℝ) : RingAngle)) := by rw [heq]; abel
    rw [h1]; abel
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by abel⟩

/-- Relative density weight $a = (n + 1)/(n + r)$ on $I_r^+(\theta_0)$ (SM Eq. (24)). -/
noncomputable def ringArcWeight (n : ℕ) (r : ℝ) : ℝ := (n + 1 : ℝ) / (n + r)

/-- Definitional unfolding of `ringArcWeight`. -/
lemma ringArcWeight_def (n : ℕ) (r : ℝ) : ringArcWeight n r = (n + 1 : ℝ) / (n + r) := by rfl

/-- Relative density weight $b = n/(n + r)$ off $I_r^+(\theta_0)$ (SM Eq. (24)). -/
noncomputable def ringCompWeight (n : ℕ) (r : ℝ) : ℝ := (n : ℝ) / (n + r)

/-- Definitional unfolding of `ringCompWeight`. -/
lemma ringCompWeight_def (n : ℕ) (r : ℝ) : ringCompWeight n r = (n : ℝ) / (n + r) := by rfl

/-- Normalization identity $r a + (1 - r) b = 1$ whenever $n + r \neq 0$ (SM Eq. (24)). -/
theorem ringWeights_normalized {n : ℕ} {r : ℝ} (hnr : (n : ℝ) + r ≠ 0) :
    r * ringArcWeight n r + (1 - r) * ringCompWeight n r = 1 := by
  dsimp [ringArcWeight, ringCompWeight]; field_simp [hnr]; ring

/-- Finite-horizon angular occupation density $\rho_T(\theta)$ (SM Eqs. (13) and (19)). -/
noncomputable def ringAngularDensity (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) : ℝ := by
  classical
  exact (2 * Real.pi)⁻¹ *
    if θ ∈ ringForwardArc θ₀ (ringFract ω₀ T) then
      ringArcWeight (ringLaps ω₀ T) (ringFract ω₀ T)
    else ringCompWeight (ringLaps ω₀ T) (ringFract ω₀ T)

/-- Piecewise formula for `ringAngularDensity` inside `ringForwardArc`. -/
lemma ringAngularDensity_of_mem {θ₀ : RingAngle} {ω₀ T : ℝ} {θ : RingAngle}
    (hθ : θ ∈ ringForwardArc θ₀ (ringFract ω₀ T)) :
    ringAngularDensity θ₀ ω₀ T θ =
      (2 * Real.pi)⁻¹ * (((ringLaps ω₀ T : ℝ) + 1) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) := by
  classical
  simp [ringAngularDensity, ringArcWeight, hθ]

/-- Piecewise formula for `ringAngularDensity` outside `ringForwardArc`. -/
lemma ringAngularDensity_of_not_mem {θ₀ : RingAngle} {ω₀ T : ℝ} {θ : RingAngle}
    (hθ : θ ∉ ringForwardArc θ₀ (ringFract ω₀ T)) :
    ringAngularDensity θ₀ ω₀ T θ =
      (2 * Real.pi)⁻¹ * ((ringLaps ω₀ T : ℝ) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) := by
  classical
  simp [ringAngularDensity, ringCompWeight, hθ]

/-- `ringAngularDensity` is everywhere non-negative. -/
theorem ringAngularDensity_nonneg (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) :
    0 ≤ ringAngularDensity θ₀ ω₀ T θ := by
  classical
  dsimp [ringAngularDensity, ringArcWeight, ringCompWeight]
  refine mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) ?_
  have hr : 0 ≤ ringFract ω₀ T := ringFract_nonneg ω₀ T
  split_ifs
  · exact div_nonneg (by positivity) (by positivity)
  · exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- `ringAngularDensity θ₀ ω₀ T` is Borel measurable. -/
theorem measurable_ringAngularDensity (θ₀ : RingAngle) (ω₀ T : ℝ) :
    Measurable (ringAngularDensity θ₀ ω₀ T) := by
  classical
  exact measurable_const.mul (Measurable.ite
    (measurableSet_ringForwardArc (ringFract_lt_one ω₀ T).le θ₀) measurable_const measurable_const)

private lemma volume_ringAngle_univ :
    (volume : Measure RingAngle) univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- The lower Lebesgue integral of `ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)` over
$\mathbb{T}_{2\pi}$ equals $1$ for $\omega_0 > 0$ and $T > 0$. -/
theorem lintegral_ringAngularDensity_eq_one (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    ∫⁻ θ : RingAngle, ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ) = 1 := by
  classical
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T; set A := ringForwardArc θ₀ r
  have hr0 : 0 ≤ r := ringFract_nonneg ω₀ T
  have hr1 : r ≤ 1 := (ringFract_lt_one ω₀ T).le
  have hA : MeasurableSet A := measurableSet_ringForwardArc hr1 θ₀
  have hvolA : volume A = ENNReal.ofReal (2 * Real.pi * r) := volume_ringForwardArc hr1 θ₀
  have hvolAc : volume Aᶜ = ENNReal.ofReal (2 * Real.pi * (1 - r)) := by
    rw [measure_compl hA (by rw [hvolA]; exact ENNReal.ofReal_ne_top),
      volume_ringAngle_univ, hvolA, ← ENNReal.ofReal_sub _ (mul_nonneg Real.two_pi_pos.le hr0)]
    congr 1; ring
  have hsplit : (fun θ : RingAngle ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)) =
      fun θ ↦ A.indicator (fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ringArcWeight n r)) θ +
        Aᶜ.indicator (fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ringCompWeight n r)) θ := by
    ext θ; dsimp [ringAngularDensity]; by_cases hθ : θ ∈ A <;> simp [A, n, r, hθ]
  have ha_nn : 0 ≤ (2 * Real.pi)⁻¹ * ringArcWeight n r :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (div_nonneg (by positivity) (by positivity))
  have hb_nn : 0 ≤ (2 * Real.pi)⁻¹ * ringCompWeight n r :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (div_nonneg (Nat.cast_nonneg n) (by positivity))
  rw [hsplit, lintegral_add_left (measurable_const.indicator hA),
    lintegral_indicator_const hA, lintegral_indicator_const hA.compl, hvolA, hvolAc,
    ← ENNReal.ofReal_mul ha_nn, ← ENNReal.ofReal_mul hb_nn,
    ← ENNReal.ofReal_add (mul_nonneg ha_nn (mul_nonneg Real.two_pi_pos.le hr0))
      (mul_nonneg hb_nn (mul_nonneg Real.two_pi_pos.le (sub_nonneg.mpr hr1)))]
  have halg : (2 * Real.pi)⁻¹ * ringArcWeight n r * (2 * Real.pi * r) +
      (2 * Real.pi)⁻¹ * ringCompWeight n r * (2 * Real.pi * (1 - r)) = 1 := by
    calc (2 * Real.pi)⁻¹ * ringArcWeight n r * (2 * Real.pi * r) +
          (2 * Real.pi)⁻¹ * ringCompWeight n r * (2 * Real.pi * (1 - r))
        = r * ringArcWeight n r + (1 - r) * ringCompWeight n r := by
          field_simp [Real.two_pi_pos.ne']
      _ = 1 := ringWeights_normalized (ringLaps_add_fract_pos hω hT).ne'
  rw [halg, ENNReal.ofReal_one]

/-- Normalization $\int_{\mathbb{T}_{2\pi}} \rho_T(\theta)\,d\theta = 1$ (SM Eq. (19)). -/
theorem integral_ringAngularDensity_eq_one (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    ∫ θ : RingAngle, ringAngularDensity θ₀ ω₀ T θ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun θ ↦ ringAngularDensity_nonneg θ₀ ω₀ T θ)
    (measurable_ringAngularDensity θ₀ ω₀ T).aestronglyMeasurable,
    lintegral_ringAngularDensity_eq_one θ₀ hω hT, ENNReal.toReal_one]

end RingPeriodAndArcs

section RingOccupationMeasure

private lemma isProbabilityMeasure_ringAngular (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    IsProbabilityMeasure
      (volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact lintegral_ringAngularDensity_eq_one θ₀ hω hT⟩

private lemma volume_image_mul_pos {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    volume ((fun x : ℝ ↦ c * x) '' s) = ENNReal.ofReal c * volume s := by
  change volume (c • s) = _
  rw [Measure.addHaar_smul volume c s, Module.finrank_self, pow_one, abs_of_pos hc]

private lemma map_div_period_uniformWindow {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    (uniformWindowMeasure T).map (fun t : ℝ ↦ t / ringPeriod ω₀) =
      volume.withDensity
        ((Ico (0 : ℝ) ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)).indicator
          fun _ ↦ (ENNReal.ofReal ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))⁻¹) := by
  set τ := ringPeriod ω₀; set L := (ringLaps ω₀ T : ℝ) + ringFract ω₀ T
  have hτ : 0 < τ := ringPeriod_pos hω
  have hL : 0 < L := ringLaps_add_fract_pos hω hT
  have hT_eq : T = L * τ := ringHorizon_eq_laps_add_fract hω hT.le
  ext S hS
  rw [Measure.map_apply (measurable_div_const τ) hS, uniformWindowMeasure_def, smul_apply,
    Measure.restrict_apply (measurable_div_const τ hS), smul_eq_mul,
    withDensity_apply _ hS, ← lintegral_indicator hS,
    indicator_indicator, inter_comm S, lintegral_indicator_const (measurableSet_Ico.inter hS)]
  have himg : ((fun t : ℝ ↦ t / τ) ⁻¹' S) ∩ Ioc 0 T = (fun u : ℝ ↦ τ * u) '' (Ioc 0 L ∩ S) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_image]
    constructor
    · rintro ⟨htS, ht0, htT⟩
      refine ⟨t / τ, ⟨⟨div_pos ht0 hτ, (div_le_iff₀ hτ).mpr (hT_eq ▸ htT)⟩, htS⟩,
        mul_div_cancel₀ t hτ.ne'⟩
    · rintro ⟨u, ⟨⟨hu0, huL⟩, huS⟩, rfl⟩
      exact ⟨by rwa [mul_div_cancel_left₀ u hτ.ne'], mul_pos hτ hu0,
        by rw [mul_comm τ u, hT_eq]; exact mul_le_mul_of_nonneg_right huL hτ.le⟩
  rw [himg, volume_image_mul_pos hτ, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le),
    hT_eq, mul_inv_rev, mul_right_comm τ⁻¹ L⁻¹ τ, inv_mul_cancel₀ hτ.ne', one_mul,
    ENNReal.ofReal_inv_of_pos hL, inter_comm (Ioc 0 L), inter_comm (Ico 0 L),
    ← Measure.restrict_apply hS, ← Measure.restrict_apply hS,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]

private lemma automorphize_indicator_laps_add_fract
    {n : ℕ} {r : ℝ} (hL : 0 < (n : ℝ) + r) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let L : ℝ := (n : ℝ) + r
    QuotientAddGroup.automorphize
        ((Ico (0 : ℝ) L).indicator fun _ ↦ (ENNReal.ofReal L)⁻¹)
        (x : AddCircle (1 : ℝ)) =
      ENNReal.ofReal (if x < r then ringArcWeight n r else ringCompWeight n r) := by
  intro L
  rw [AddCircle.automorphize_coe]
  let f : ℝ → ℝ≥0∞ := (Ico (0 : ℝ) L).indicator fun _ ↦ (ENNReal.ofReal L)⁻¹
  let S : Finset ℤ := (Finset.range (n + 1)).image (fun m : ℕ ↦ (m : ℤ))
  have hsupp : ∀ k : ℤ, k ∉ S → f (x + k • (1 : ℝ)) = 0 := by
    intro k hk; dsimp [f]; rw [indicator_of_notMem]
    simp only [mem_Ico, zsmul_eq_mul, mul_one, not_and, not_lt]; intro _
    by_cases hk0 : 0 ≤ k
    · have hge : n + 1 ≤ k.toNat := by
        by_contra hlt; push Not at hlt
        exact hk (Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr hlt, Int.toNat_of_nonneg hk0⟩)
      have hk_int : ((n + 1 : ℕ) : ℤ) ≤ k := by
        have := Int.ofNat_le.mpr hge; simpa only [Int.toNat_of_nonneg hk0] using this
      have hk_real : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_int
      dsimp [L]; linarith
    · push Not at hk0
      have hk_real : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      linarith
  have hinj : Set.InjOn (fun m : ℕ ↦ (m : ℤ)) (Finset.range (n + 1)) := fun _ _ _ _ h ↦
    Int.ofNat.inj h
  rw [tsum_eq_sum hsupp, Finset.sum_image hinj, Finset.sum_range_succ]
  have hmain : ∀ m ∈ Finset.range n, f (x + ((m : ℤ) • (1 : ℝ))) = (ENNReal.ofReal L)⁻¹ := by
    intro m hm; dsimp [f]; rw [indicator_of_mem]
    simp only [mem_Ico, zsmul_eq_mul, mul_one, Int.cast_natCast]
    have hm_real : (m : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by dsimp [L]; linarith⟩
  rw [Finset.sum_congr rfl hmain, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hxr : x < r
  · have hlast : f (x + ((n : ℤ) • (1 : ℝ))) = (ENNReal.ofReal L)⁻¹ := by
      dsimp [f]; rw [indicator_of_mem]
      simp only [mem_Ico, zsmul_eq_mul, mul_one, Int.cast_natCast]
      refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [L]; linarith⟩
    rw [hlast, ite_eq_left_iff.mpr (fun h ↦ absurd hxr h), ← add_one_mul,
      ringArcWeight, ENNReal.ofReal_div_of_pos hL, div_eq_mul_inv,
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  · have hlast : f (x + ((n : ℤ) • (1 : ℝ))) = 0 := by
      dsimp [f]; rw [indicator_of_notMem]
      simp only [mem_Ico, zsmul_eq_mul, mul_one, Int.cast_natCast, not_and, not_lt]
      intro _; dsimp [L]; linarith
    rw [hlast, add_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hxr),
      ringCompWeight, ENNReal.ofReal_div_of_pos hL, div_eq_mul_inv, ENNReal.ofReal_natCast]

private lemma measurable_equivAddCircle {p q : ℝ} [Fact (0 < p)]
    (hp : p ≠ 0) (hq : q ≠ 0) : Measurable (AddCircle.equivAddCircle p q hp hq) := by
  rw [AddCircle.equivAddCircle_eq p q hq]
  exact AddCircle.measurable_mk'.comp
    ((measurable_subtype_coe.comp (AddCircle.measurableEquivIco p 0).measurable).mul_const _)

private lemma map_rescale_addCircle_volume :
    let e := AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'
    (volume : Measure (AddCircle (1 : ℝ))).map e =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure RingAngle) := by
  intro e
  have he_meas : Measurable e :=
    measurable_equivAddCircle (q := 2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'
  have h1 : (volume.restrict (Ico (0 : ℝ) 1)).map ((↑) : ℝ → AddCircle (1 : ℝ)) =
      (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa only [zero_add] using (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq
  have h2 : (volume.restrict (Ico (0 : ℝ) (2 * Real.pi))).map ((↑) : ℝ → RingAngle) =
      (volume : Measure RingAngle) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa only [zero_add] using (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
  have hscale : (volume.restrict (Ico (0 : ℝ) 1)).map (fun x : ℝ ↦ 2 * Real.pi * x) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ico (0 : ℝ) (2 * Real.pi)) := by
    ext S hS
    rw [Measure.map_apply (measurable_const_mul _) hS, smul_apply,
      Measure.restrict_apply ((measurable_const_mul _) hS), Measure.restrict_apply hS, smul_eq_mul]
    have himg : ((fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' S) ∩ Ico 0 1 =
        (fun y : ℝ ↦ (2 * Real.pi)⁻¹ * y) '' (Ico 0 (2 * Real.pi) ∩ S) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_image]
      constructor
      · rintro ⟨hxS, hx0, hx1⟩
        refine ⟨2 * Real.pi * x, ⟨⟨mul_nonneg Real.two_pi_pos.le hx0,
          by nlinarith [Real.two_pi_pos]⟩, hxS⟩, inv_mul_cancel_left₀ Real.two_pi_pos.ne' x⟩
      · rintro ⟨y, ⟨⟨hy0, hy2pi⟩, hyS⟩, rfl⟩
        exact ⟨by rwa [mul_inv_cancel_left₀ Real.two_pi_pos.ne'],
          mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) hy0,
          (inv_mul_lt_one₀ Real.two_pi_pos).mpr hy2pi⟩
    rw [himg, volume_image_mul_pos (inv_pos.mpr Real.two_pi_pos),
      ENNReal.ofReal_inv_of_pos Real.two_pi_pos, inter_comm]
  have hcomp : (⇑e ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =
      ((↑) : ℝ → RingAngle) ∘ (fun x : ℝ ↦ 2 * Real.pi * x) := by
    ext x; simp [e, AddCircle.equivAddCircle_apply_mk, mul_comm x]
  rw [← h1, Measure.map_map he_meas AddCircle.measurable_mk', hcomp,
    ← Measure.map_map AddCircle.measurable_mk' (measurable_const_mul _), hscale,
    Measure.map_smul, h2]
  exact AddCircle.measurable_mk'.aemeasurable

private lemma map_ringFlow_fst_eq (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    (uniformWindowMeasure T).map (fun t : ℝ ↦ (ringFlow t (θ₀, ω₀)).1) =
      volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ) := by
  classical
  set τ := ringPeriod ω₀; set r := ringFract ω₀ T; set L := (ringLaps ω₀ T : ℝ) + r
  set f : ℝ → ℝ≥0∞ := (Ico (0 : ℝ) L).indicator fun _ ↦ (ENNReal.ofReal L)⁻¹
  let e := AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'
  let ψ : AddCircle (1 : ℝ) ≃ᵐ RingAngle :=
    MeasurableEquiv.mk (e.toEquiv.trans (Equiv.addLeft θ₀))
      ((measurable_const_add θ₀).comp
        (measurable_equivAddCircle (q := 2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'))
      ((measurable_equivAddCircle (q := 1) Real.two_pi_pos.ne' one_ne_zero).comp
        (measurable_const_add (-θ₀)))
  have htraj : (fun t : ℝ ↦ (ringFlow t (θ₀, ω₀)).1) =
      ψ ∘ (((↑) : ℝ → AddCircle (1 : ℝ)) ∘ (fun t : ℝ ↦ t / τ)) := by
    ext t; simp only [Function.comp_apply, ringFlow_apply]
    have hψ_eval : ψ ((t / τ : ℝ) : AddCircle (1 : ℝ)) =
        θ₀ + (((t / τ) * (2 * Real.pi) : ℝ) : RingAngle) := by
      simp [ψ, e, AddCircle.equivAddCircle_apply_mk]
    rw [hψ_eval]; congr 2; dsimp [τ, ringPeriod]; field_simp [hω.ne', Real.two_pi_pos.ne']
  have h1 : (uniformWindowMeasure T).map (fun t : ℝ ↦ (ringFlow t (θ₀, ω₀)).1) =
      (volume.withDensity (QuotientAddGroup.automorphize f)).map ψ := by
    rw [htraj, ← Measure.map_map ψ.measurable
        (AddCircle.measurable_mk'.comp (measurable_div_const τ)),
      ← Measure.map_map AddCircle.measurable_mk' (measurable_div_const τ),
      map_div_period_uniformWindow hω hT,
      AddCircle.map_coe_withDensity (measurable_const.indicator measurableSet_Ico)]
  have hvol_ψ : (volume : Measure (AddCircle (1 : ℝ))).map ψ =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure RingAngle) := by
    have hψ_eq : (ψ : AddCircle (1 : ℝ) → RingAngle) = (fun x ↦ θ₀ + x) ∘ e := rfl
    rw [hψ_eq, ← Measure.map_map (measurable_const_add θ₀)
        (measurable_equivAddCircle (q := 2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'),
      map_rescale_addCircle_volume, Measure.map_smul,
      (measurePreserving_add_left volume θ₀).map_eq]
    exact (measurable_const_add θ₀).aemeasurable
  have hcomp_g : QuotientAddGroup.automorphize f =
      (QuotientAddGroup.automorphize f ∘ ψ.symm) ∘ ψ := funext fun y ↦ by simp
  rw [h1, hcomp_g, ψ.measurableEmbedding.map_withDensity_comp _, hvol_ψ,
    withDensity_smul_measure,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (by simpa using Real.two_pi_pos))]
  congr 1; ext θ
  have hy : ψ.symm θ = ((AddCircle.equivIco (1 : ℝ) 0 (ψ.symm θ) : ℝ) : AddCircle (1 : ℝ)) := by
    simp [AddCircle.coe_equivIco]
  have hx_mem : (AddCircle.equivIco (1 : ℝ) 0 (ψ.symm θ) : ℝ) ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (ψ.symm θ)).2
  dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [hy, automorphize_indicator_laps_add_fract (ringLaps_add_fract_pos hω hT)
    (ringFract_nonneg ω₀ T) (ringFract_lt_one ω₀ T) hx_mem.1 hx_mem.2]
  have hiff : (AddCircle.equivIco (1 : ℝ) 0 (ψ.symm θ) : ℝ) < r ↔ θ ∈ ringForwardArc θ₀ r := by
    rw [ringForwardArc_eq_preimage (ringFract_lt_one ω₀ T).le θ₀, mem_preimage, mem_Ico]
    have hchart : (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀) : ℝ) =
        2 * Real.pi * (AddCircle.equivIco (1 : ℝ) 0 (ψ.symm θ) : ℝ) := by
      have hψsymm : θ - θ₀ = e (ψ.symm θ) := by
        simp [ψ, AddEquiv.apply_symm_apply, sub_eq_neg_add]
      rw [hψsymm, AddCircle.equivAddCircle_eq (1 : ℝ) (2 * Real.pi) Real.two_pi_pos.ne']
      dsimp only
      rw [inv_one, one_mul, mul_comm _ (2 * Real.pi), AddCircle.equivIco_coe_of_mem]
      rw [zero_add]
      exact ⟨mul_nonneg Real.two_pi_pos.le hx_mem.1,
        by nlinarith [hx_mem.2, Real.two_pi_pos]⟩
    rw [hchart]
    exact ⟨fun h ↦ ⟨mul_nonneg Real.two_pi_pos.le hx_mem.1,
        mul_lt_mul_of_pos_left h Real.two_pi_pos⟩,
      fun h ↦ lt_of_mul_lt_mul_left h.2 Real.two_pi_pos.le⟩
  dsimp [ringAngularDensity]
  by_cases hθ : θ ∈ ringForwardArc θ₀ r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hθ) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hθ h), ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hθ),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hθ), ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]

/-- Exact finite-horizon joint occupation measure on the ring (SM Eqs. (13) and (17)–(19)):
$\mu_{T, (\theta_0, \omega_0)} = (\rho_T(\theta)\,d\theta) \otimes \delta_{\omega_0}$. -/
theorem forwardOccupationMeasure_ringFlow_eq (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    forwardOccupationMeasure ringFlow (θ₀, ω₀) T =
      (volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)).prod
        (Measure.dirac ω₀) := by
  have : IsProbabilityMeasure
      (volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)) :=
    isProbabilityMeasure_ringAngular θ₀ hω hT
  have hmeas_fst : Measurable fun u : ℝ ↦ (ringFlow u (θ₀, ω₀)).1 :=
    measurable_fst.comp (measurable_ringFlow (θ₀, ω₀))
  symm
  refine Measure.prod_eq
    (μ := volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ))
    (ν := Measure.dirac ω₀) fun s t hs ht ↦ ?_
  rw [forwardOccupationMeasure_apply (measurable_ringFlow (θ₀, ω₀)) (hs.prod ht)]
  by_cases hωt : ω₀ ∈ t
  · have hpre : (fun u : ℝ ↦ ringFlow u (θ₀, ω₀)) ⁻¹' (s ×ˢ t) =
        (fun u : ℝ ↦ (ringFlow u (θ₀, ω₀)).1) ⁻¹' s := by ext u; simp [ringFlow_apply, hωt]
    rw [hpre, Measure.dirac_apply' _ ht, indicator_of_mem hωt]
    change ENNReal.ofReal T⁻¹ *
        volume (Ioc 0 T ∩ (fun u : ℝ ↦ (ringFlow u (θ₀, ω₀)).1) ⁻¹' s) =
      (volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)) s * 1
    rw [mul_one, ← map_ringFlow_fst_eq θ₀ hω hT, Measure.map_apply hmeas_fst hs,
      uniformWindowMeasure_def, smul_apply, Measure.restrict_apply (hmeas_fst hs),
      smul_eq_mul, inter_comm]
  · have hpre : (fun u : ℝ ↦ ringFlow u (θ₀, ω₀)) ⁻¹' (s ×ˢ t) = ∅ := by
      ext u; simp [ringFlow_apply, hωt]
    rw [hpre, inter_empty, measure_empty, mul_zero, Measure.dirac_apply' _ ht,
      indicator_of_notMem hωt, mul_zero]

/-- Angular marginal of the finite-horizon ring occupation measure (SM Eq. (19)). -/
theorem forwardOccupationMeasure_ringFlow_fst (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    (forwardOccupationMeasure ringFlow (θ₀, ω₀) T).fst =
      volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ) := by
  rw [forwardOccupationMeasure_ringFlow_eq θ₀ hω hT, Measure.fst_prod]

/-- Velocity marginal of the finite-horizon ring occupation measure (End Matter §2). -/
theorem forwardOccupationMeasure_ringFlow_snd (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    (forwardOccupationMeasure ringFlow (θ₀, ω₀) T).snd = Measure.dirac ω₀ := by
  have : IsProbabilityMeasure
      (volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)) :=
    isProbabilityMeasure_ringAngular θ₀ hω hT
  rw [forwardOccupationMeasure_ringFlow_eq θ₀ hω hT, Measure.snd_prod]

end RingOccupationMeasure

section RingStationaryConvergence

private lemma two_pi_mul_laps_add_fract {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 ≤ T) :
    2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T) = ω₀ * T := by
  have hT_eq := ringHorizon_eq_laps_add_fract hω hT
  dsimp [ringPeriod] at hT_eq; field_simp [hω.ne'] at hT_eq; linarith

/-- Uniform pointwise deviation bound $|\rho_T(\theta) - (2\pi)^{-1}| \le (2\pi(n + r))^{-1}$
for $\omega_0 > 0$ and $T > 0$ (SM Eq. (20)). -/
theorem abs_ringAngularDensity_sub_inv_two_pi_le (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) (θ : RingAngle) :
    |ringAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹| ≤
      (2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))⁻¹ := by
  classical
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T; set L := (n : ℝ) + r
  have hL : 0 < L := ringLaps_add_fract_pos hω hT
  have hr0 : 0 ≤ r := ringFract_nonneg ω₀ T
  have hr1 : r < 1 := ringFract_lt_one ω₀ T
  dsimp [ringAngularDensity, ringArcWeight, ringCompWeight]
  rw [mul_inv (2 * Real.pi) L, mul_comm (2 * Real.pi)⁻¹, mul_comm _ (2 * Real.pi)⁻¹]
  by_cases hθ : θ ∈ ringForwardArc θ₀ r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hθ h), ← mul_sub_one, div_sub_one hL.ne']
    have h1 : ((n + 1 : ℝ) - L) / L = (1 - r) / L := by dsimp [L]; ring
    rw [h1, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (div_nonneg (by linarith) hL.le))]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hL).mpr (by rw [inv_mul_cancel₀ hL.ne']; linarith))
      (inv_nonneg.mpr Real.two_pi_pos.le)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ), ← mul_sub_one, div_sub_one hL.ne']
    have h1 : ((n : ℝ) - L) / L = -(r / L) := by dsimp [L]; ring
    rw [h1, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (div_nonneg hr0 hL.le))]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hL).mpr (by rw [inv_mul_cancel₀ hL.ne']; linarith))
      (inv_nonneg.mpr Real.two_pi_pos.le)

/-- Uniform convergence $\sup_{\theta \in \mathbb{T}_{2\pi}} |\rho_T(\theta) - (2\pi)^{-1}| \to 0$
as $T \to \infty$ for fixed $\omega_0 > 0$ (SM Eq. (20)). -/
theorem tendsto_ringAngularDensity_uniform (θ₀ : RingAngle) {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun T : ℝ ↦ ⨆ θ : RingAngle, |ringAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹|)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ (ω₀ * T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hω)
  have hbound : ∀ T : ℝ, 0 < T → ∀ θ : RingAngle,
      |ringAngularDensity θ₀ ω₀ T θ - (2 * Real.pi)⁻¹| ≤ (ω₀ * T)⁻¹ := fun T hT θ ↦ by
    have hb := abs_ringAngularDensity_sub_inv_two_pi_le θ₀ hω hT θ
    rwa [two_pi_mul_laps_add_fract hω hT.le] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_of_mem (Ioi_mem_atTop 0) fun T hT ↦
      le_ciSup_of_le ⟨(ω₀ * T)⁻¹, forall_mem_range.mpr (hbound T hT)⟩
        (0 : RingAngle) (abs_nonneg _))
    (eventually_of_mem (Ioi_mem_atTop 0) fun T hT ↦ ciSup_le (hbound T hT))

end RingStationaryConvergence

section RingBackwardOccupation

/-- Finite-horizon backward angular occupation density $\rho_{-T}(\theta)$ (SM §5 "The ring"). -/
noncomputable def ringBackwardAngularDensity (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) : ℝ := by
  classical
  exact (2 * Real.pi)⁻¹ *
    if θ ∈ ringBackwardArc θ₀ (ringFract ω₀ T) then
      ringArcWeight (ringLaps ω₀ T) (ringFract ω₀ T)
    else ringCompWeight (ringLaps ω₀ T) (ringFract ω₀ T)

/-- Piecewise formula for `ringBackwardAngularDensity` inside `ringBackwardArc`. -/
lemma ringBackwardAngularDensity_of_mem {θ₀ : RingAngle} {ω₀ T : ℝ} {θ : RingAngle}
    (hθ : θ ∈ ringBackwardArc θ₀ (ringFract ω₀ T)) :
    ringBackwardAngularDensity θ₀ ω₀ T θ =
      (2 * Real.pi)⁻¹ * (((ringLaps ω₀ T : ℝ) + 1) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) := by
  classical
  simp [ringBackwardAngularDensity, ringArcWeight, hθ]

/-- Piecewise formula for `ringBackwardAngularDensity` outside `ringBackwardArc`. -/
lemma ringBackwardAngularDensity_of_not_mem {θ₀ : RingAngle} {ω₀ T : ℝ} {θ : RingAngle}
    (hθ : θ ∉ ringBackwardArc θ₀ (ringFract ω₀ T)) :
    ringBackwardAngularDensity θ₀ ω₀ T θ =
      (2 * Real.pi)⁻¹ * ((ringLaps ω₀ T : ℝ) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) := by
  classical
  simp [ringBackwardAngularDensity, ringCompWeight, hθ]

/-- Reflection symmetry $\rho_{-T}(2\theta_0 - \theta) = \rho_T(\theta)$ (SM §5 "The ring"). -/
theorem ringBackwardAngularDensity_reflect (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) :
    ringBackwardAngularDensity θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ) = ringAngularDensity θ₀ ω₀ T θ := by
  classical
  dsimp [ringBackwardAngularDensity, ringAngularDensity]
  have hmem : ((2 : ℕ) • θ₀ - θ) ∈ ringBackwardArc θ₀ (ringFract ω₀ T) ↔
      θ ∈ ringForwardArc θ₀ (ringFract ω₀ T) := by
    rw [← ringBackwardArc_eq_preimage_reflect θ₀ (ringFract ω₀ T), mem_preimage]
    have hinv : (2 : ℕ) • θ₀ - ((2 : ℕ) • θ₀ - θ) = θ := by abel
    rw [hinv]
  by_cases hθ : θ ∈ ringForwardArc θ₀ (ringFract ω₀ T)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem.mpr hθ) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hθ h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem.mp h) hθ),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hθ)]

/-- Exact finite-horizon backward joint occupation measure on the ring (SM §5 "The ring"):
$\mu_{-T, (\theta_0, \omega_0)} = (\rho_{-T}(\theta)\,d\theta) \otimes \delta_{\omega_0}$. -/
theorem backwardOccupationMeasure_ringFlow_eq (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    backwardOccupationMeasure ringFlow (θ₀, ω₀) T =
      (volume.withDensity fun θ ↦ ENNReal.ofReal (ringBackwardAngularDensity θ₀ ω₀ T θ)).prod
        (Measure.dirac ω₀) := by
  let reflAngle : RingAngle ≃ᵐ RingAngle :=
    (MeasurableEquiv.neg RingAngle).trans (MeasurableEquiv.addLeft ((2 : ℕ) • θ₀))
  let reflState : RingState ≃ᵐ RingState := reflAngle.prodCongr (MeasurableEquiv.refl ℝ)
  have hrefl_apply : ∀ θ : RingAngle, reflAngle θ = (2 : ℕ) • θ₀ - θ := fun _ ↦
    (sub_eq_add_neg _ _).symm
  have hrefl_symm : ∀ θ : RingAngle, reflAngle.symm θ = (2 : ℕ) • θ₀ - θ := fun θ ↦ by
    change -(-((2 : ℕ) • θ₀) + θ) = (2 : ℕ) • θ₀ - θ
    abel
  have htraj : (fun t : ℝ ↦ ringFlow (-t) (θ₀, ω₀)) =
      reflState ∘ fun t : ℝ ↦ ringFlow t (θ₀, ω₀) := by
    ext t
    · change (ringFlow (-t) (θ₀, ω₀)).1 = reflAngle (ringFlow t (θ₀, ω₀)).1
      rw [hrefl_apply, ringFlow_apply, ringFlow_apply, mul_neg, QuotientAddGroup.mk_neg,
        two_nsmul, add_sub_add_left_eq_sub, sub_eq_add_neg]
    · rfl
  have hbwd_map : backwardOccupationMeasure ringFlow (θ₀, ω₀) T =
      (forwardOccupationMeasure ringFlow (θ₀, ω₀) T).map reflState := by
    rw [backwardOccupationMeasure_def, forwardOccupationMeasure_def,
      Measure.map_map reflState.measurable (measurable_ringFlow (θ₀, ω₀)), htraj]
  have hrefl_mp : MeasurePreserving reflAngle volume volume :=
    (measurePreserving_add_left volume ((2 : ℕ) • θ₀)).comp volume.measurePreserving_neg
  have hrefl_ang :
      (volume.withDensity fun θ ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)).map reflAngle =
        volume.withDensity fun θ ↦ ENNReal.ofReal (ringBackwardAngularDensity θ₀ ω₀ T θ) := by
    have hcomp : (fun θ : RingAngle ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T θ)) =
        (fun θ : RingAngle ↦ ENNReal.ofReal (ringAngularDensity θ₀ ω₀ T (reflAngle.symm θ))) ∘
          reflAngle := funext fun θ ↦ by simp
    rw [hcomp, reflAngle.measurableEmbedding.map_withDensity_comp _, hrefl_mp.map_eq]
    congr 1; ext θ
    have hinv : (2 : ℕ) • θ₀ - ((2 : ℕ) • θ₀ - θ) = θ := by abel
    rw [hrefl_symm, ← ringBackwardAngularDensity_reflect, hinv]
  rw [hbwd_map, forwardOccupationMeasure_ringFlow_eq θ₀ hω hT]
  have : IsProbabilityMeasure
      (volume.withDensity fun θ ↦ ENNReal.ofReal (ringBackwardAngularDensity θ₀ ω₀ T θ)) := by
    rw [← hrefl_ang]
    exact (Measure.isProbabilityMeasure_map_iff reflAngle.measurable.aemeasurable).mpr
      (isProbabilityMeasure_ringAngular θ₀ hω hT)
  symm
  refine Measure.prod_eq
    (μ := volume.withDensity fun θ ↦ ENNReal.ofReal (ringBackwardAngularDensity θ₀ ω₀ T θ))
    (ν := Measure.dirac ω₀) fun s t hs ht ↦ ?_
  have hpre : reflState ⁻¹' (s ×ˢ t) = (reflAngle ⁻¹' s) ×ˢ t := rfl
  rw [Measure.map_apply reflState.measurable (hs.prod ht), hpre, Measure.prod_prod,
    ← hrefl_ang, Measure.map_apply reflAngle.measurable hs]

/-- Whenever $0 < r < 1$, the backward and forward finite-horizon angular densities on the ring
are distinct (SM §5 "The ring"). -/
theorem ringBackwardAngularDensity_ne_forward (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hr0 : 0 < ringFract ω₀ T) (hr1 : ringFract ω₀ T < 1) :
    ringBackwardAngularDensity θ₀ ω₀ T ≠ ringAngularDensity θ₀ ω₀ T := by
  classical
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T; set u := r * (1 - r) / 2
  set θ : RingAngle := θ₀ + ((2 * Real.pi * u : ℝ) : RingAngle)
  have hu0 : 0 < u := by dsimp [u]; nlinarith
  have hur : u < r := by dsimp [u]; nlinarith
  have hu1r : u < 1 - r := by dsimp [u]; nlinarith
  have hfwd_mem : θ ∈ ringForwardArc θ₀ r := ⟨u, ⟨hu0.le, hur⟩, rfl⟩
  have hbwd_nmem : θ ∉ ringBackwardArc θ₀ r := by
    rintro ⟨v, ⟨hv0, hvr⟩, hv_eq⟩; dsimp [ringBackwardArc] at hv_eq
    have hdiff_zero : ((2 * Real.pi * (u + v) : ℝ) : RingAngle) = 0 := by
      have hsub : (θ₀ + ((2 * Real.pi * u : ℝ) : RingAngle)) -
          (θ₀ - ((2 * Real.pi * v : ℝ) : RingAngle)) = 0 := by rw [hv_eq, sub_self]
      rw [mul_add, QuotientAddGroup.mk_add]
      convert hsub using 1; abel
    rw [AddCircle.coe_eq_zero_iff] at hdiff_zero
    obtain ⟨k, hk⟩ := hdiff_zero
    have hk_eq : (k : ℝ) = u + v := mul_right_cancel₀ Real.two_pi_pos.ne'
      ((zsmul_eq_mul _ _).symm.trans (hk.trans (mul_comm _ _)))
    have huv1 : u + v < 1 := by linarith
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_lt1_real : (k : ℝ) < 1 := by linarith
    have : 0 < k := by exact_mod_cast hk_pos_real
    have : k < 1 := by exact_mod_cast hk_lt1_real
    omega
  intro heq
  have hval := congrFun heq θ
  dsimp [ringBackwardAngularDensity, ringAngularDensity] at hval
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbwd_nmem),
    ite_eq_left_iff.mpr (fun h ↦ absurd hfwd_mem h)] at hval
  have hw_eq : ringCompWeight n r = ringArcWeight n r :=
    mul_left_cancel₀ (inv_ne_zero Real.two_pi_pos.ne') hval
  have hnr_pos : 0 < (n : ℝ) + r := by positivity
  dsimp [ringCompWeight, ringArcWeight] at hw_eq
  rw [div_eq_div_iff hnr_pos.ne' hnr_pos.ne'] at hw_eq
  linarith

end RingBackwardOccupation

end Papers.arxiv_2608_30871
