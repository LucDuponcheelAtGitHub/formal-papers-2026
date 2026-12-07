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

public import Papers.arxiv_2608_30871.RingOccupation
public import Papers.arxiv_2608_30871.InformationAndRelaxation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regularized Ring Entropy, Finite-Resolution Limit, and Generalization Gap

Formalizes the exact ring log-loss and entropy calculations from *On the relaxation problem in
statistical mechanics* (`arXiv:2608.30871v2`, Main Text Eq. (10), End Matter §2, and
Supplementary Material §§3, 5):
1. Closed-form regularized continuous angular entropy $S[\rho_T]$ on the ring and reflection
   invariance $S[\rho_{-T}] = S[\rho_T]$ under time reversal;
2. Uniform $K$-bin angular discretization of width $\Delta\theta = 2\pi / K$, the finite-resolution
   regularization limit $S_{\Delta\theta, \Delta\omega}[\rho_T] + \log\Delta\theta \to S[\rho_T]$
   as $K \to \infty$, and the unknown-sign $(\theta_0, E)$ mixture entropy shifting the plateau by
   $\chi = \log 2$;
3. The global Kullback–Leibler generalization gap $D_{\mathrm{KL}}(\rho_T \Vert \rho_{\mathrm{st}})
   = \log(2\pi) - S[\rho_T] \ge 0$, its vanishing iff $r = \{T/\tau\} = 0$, its $O(n^{-2})$
   envelope $\frac{r(1-r)}{2(n+r)^2} + O(n^{-3})$, and relaxation to $0$ as $T \to \infty$.

## Main declarations
- `Papers.arxiv_2608_30871.ringRegEntropy`, `Papers.arxiv_2608_30871.ringKnownEntropyFormula`,
  `Papers.arxiv_2608_30871.ringRegEntropy_eq`,
  `Papers.arxiv_2608_30871.ringBackwardRegEntropy`,
  `Papers.arxiv_2608_30871.ringBackwardRegEntropy_eq`: regularized forward/backward ring
  entropy and exact formula (Main Text Eq. (10) with $\chi = 0$; SM Eqs. (20)–(22), §5).
- `Papers.arxiv_2608_30871.ringAngleBin`, `Papers.arxiv_2608_30871.ringAnglePartition`,
  `Papers.arxiv_2608_30871.ringBinnedAngularProb`,
  `Papers.arxiv_2608_30871.ringBackwardBinnedAngularProb`,
  `Papers.arxiv_2608_30871.tendsto_ringBinnedEntropy_add_log_binWidth`,
  `Papers.arxiv_2608_30871.tendsto_ringBackwardBinnedEntropy_add_log_binWidth`: uniform angular
  binning and finite-resolution regularization limit (SM Eqs. (16)–(20)).
- `Papers.arxiv_2608_30871.ringUnknownSignBinnedProb`,
  `Papers.arxiv_2608_30871.discreteShannonEntropy_ringUnknownSignBinnedProb`,
  `Papers.arxiv_2608_30871.tendsto_ringUnknownSignBinnedEntropy_add_log_binWidth`: unknown-sign
  $(\theta_0, E)$ discrete mixture identity and $\chi = \log 2$ shift (Main Text Eq. (10);
  SM Eqs. (26)–(28)).
- `Papers.arxiv_2608_30871.ringStationaryKL`, `Papers.arxiv_2608_30871.ringStationaryKL_eq`,
  `Papers.arxiv_2608_30871.ringStationaryKL_eq_weights`,
  `Papers.arxiv_2608_30871.ringStationaryKL_nonneg`,
  `Papers.arxiv_2608_30871.ringStationaryKL_eq_zero_iff`,
  `Papers.arxiv_2608_30871.ringStationaryKL_asymptotic`,
  `Papers.arxiv_2608_30871.tendsto_ringStationaryKL_zero`,
  `Papers.arxiv_2608_30871.tendsto_ringRegEntropy`: global generalization gap and $O(n^{-2})$
  large-horizon decay (SM Eqs. (23)–(24)).

## Source correspondence
- Main Text Eq. (10) (`eq:ent_main`): `ringKnownEntropyFormula`, `ringRegEntropy_eq`,
  `tendsto_ringUnknownSignBinnedEntropy_add_log_binWidth`.
- SM §3 Eqs. (16)–(20) (`eq:joint_cell_probability`–`eq:entropy_continuous`): `ringAngleBin`,
  `ringBinnedAngularProb`, `tendsto_ringBinnedEntropy_add_log_binWidth`, `ringRegEntropy`.
- SM §3 Eqs. (21)–(22) (`eq:ab_definition`, `eq:entropy_ring`, `eq:ab_normalization`):
  `ringKnownEntropyFormula`, `ringRegEntropy_eq`.
- SM §3 Eqs. (23)–(24) (`eq:stationary_cell_probability`–`eq:dkl_asymptotic`):
  `ringStationaryKL`, `ringStationaryKL_eq`, `ringStationaryKL_eq_weights`,
  `ringStationaryKL_nonneg`, `ringStationaryKL_eq_zero_iff`, `ringStationaryKL_asymptotic`,
  `tendsto_ringStationaryKL_zero`, `tendsto_ringRegEntropy`.
- SM §3 Eqs. (26)–(28) (`eq:sign_branch_probability`–`eq:unknown_sign_entropy`):
  `ringUnknownSignBinnedProb`, `discreteShannonEntropy_ringUnknownSignBinnedProb`,
  `tendsto_ringUnknownSignBinnedEntropy_add_log_binWidth`.
- SM §5 ("The ring"): `ringBackwardRegEntropy`, `ringBackwardRegEntropy_eq`,
  `tendsto_ringBackwardBinnedEntropy_add_log_binWidth`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_30871

open MeasureTheory Set Filter
open scoped ENNReal Topology

local instance instFactTwoPiPosRingLogLoss : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section RegularizedRingEntropy

private lemma volume_ringAngle_univ :
    (volume : Measure RingAngle) univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, measure_univ, smul_eq_mul, mul_one]

private lemma volume_ringAngle_singleton (θ : RingAngle) : volume ({θ} : Set RingAngle) = 0 := by
  have hm : Measurable fun ψ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 ψ : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  have hpre : ((fun ψ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 ψ : ℝ)) ⁻¹'
      {(AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)}) = {θ} := by
    ext ψ; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ (AddCircle.equivIco (2 * Real.pi) 0).injective (Subtype.ext h),
      fun h ↦ by subst h; rfl⟩
  rw [← hpre, ← Measure.map_apply hm (measurableSet_singleton _),
    AddCircle.map_coe_equivIco_volume 0, Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma measureReal_ringForwardArc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    volume.real (ringForwardArc θ₀ r) = 2 * Real.pi * r := by
  rw [Measure.real, volume_ringForwardArc hr1 θ₀,
    ENNReal.toReal_ofReal (mul_nonneg Real.two_pi_pos.le hr0)]

private lemma volume_ringForwardArc_compl {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ₀ : RingAngle) :
    volume (ringForwardArc θ₀ r)ᶜ = ENNReal.ofReal (2 * Real.pi * (1 - r)) := by
  have hA := measurableSet_ringForwardArc hr1 θ₀
  have hvolA := volume_ringForwardArc hr1 θ₀
  rw [measure_compl hA (by rw [hvolA]; exact ENNReal.ofReal_ne_top),
    volume_ringAngle_univ, hvolA, ← ENNReal.ofReal_sub _ (mul_nonneg Real.two_pi_pos.le hr0)]
  congr 1; ring

private lemma measureReal_ringForwardArc_compl {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (θ₀ : RingAngle) :
    volume.real (ringForwardArc θ₀ r)ᶜ = 2 * Real.pi * (1 - r) := by
  rw [Measure.real, volume_ringForwardArc_compl hr0 hr1 θ₀,
    ENNReal.toReal_ofReal (mul_nonneg Real.two_pi_pos.le (sub_nonneg.mpr hr1))]

private lemma ringAngularDensity_le_upper (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) (θ : RingAngle) :
    ringAngularDensity θ₀ ω₀ T θ ≤
      (2 * Real.pi)⁻¹ + (2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))⁻¹ := by
  have hb := abs_le.mp (abs_ringAngularDensity_sub_inv_two_pi_le θ₀ hω hT θ)
  linarith [hb.2]

private lemma integrable_ringAngularDensity (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) : Integrable (ringAngularDensity θ₀ ω₀ T) := by
  have hfin : volume (univ : Set RingAngle) < ⊤ := by
    rw [volume_ringAngle_univ]; exact ENNReal.ofReal_lt_top
  refine Integrable.mono'
    (integrableOn_univ.mp (integrableOn_const (C := (2 * Real.pi)⁻¹ +
      (2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))⁻¹) hfin.ne))
    (measurable_ringAngularDensity θ₀ ω₀ T).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (ringAngularDensity_nonneg θ₀ ω₀ T θ)]
  exact ringAngularDensity_le_upper θ₀ hω hT θ

private lemma ae_ringAngularDensity_forwardArc (θ₀ : RingAngle) {ω₀ T : ℝ}
    (_hω : 0 < ω₀) (_hT : 0 < T) :
    ∀ᵐ θ ∂volume.restrict (ringForwardArc θ₀ (ringFract ω₀ T)),
      ringAngularDensity θ₀ ω₀ T θ =
        (2 * Real.pi)⁻¹ * (((ringLaps ω₀ T : ℝ) + 1) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) :=
  (ae_restrict_iff' (measurableSet_ringForwardArc (ringFract_lt_one ω₀ T).le θ₀)).mpr
    (ae_of_all _ fun _ hθ ↦ ringAngularDensity_of_mem hθ)

private lemma ae_ringAngularDensity_forwardArc_compl (θ₀ : RingAngle) {ω₀ T : ℝ}
    (_hω : 0 < ω₀) (_hT : 0 < T) :
    ∀ᵐ θ ∂volume.restrict (ringForwardArc θ₀ (ringFract ω₀ T))ᶜ,
      ringAngularDensity θ₀ ω₀ T θ =
        (2 * Real.pi)⁻¹ * ((ringLaps ω₀ T : ℝ) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) :=
  (ae_restrict_iff' (measurableSet_ringForwardArc (ringFract_lt_one ω₀ T).le θ₀).compl).mpr
    (ae_of_all _ fun _ hθ ↦ ringAngularDensity_of_not_mem hθ)

private lemma abs_negMulLog_le_sq_add_two {y c : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ c) :
    |Real.negMulLog y| ≤ c ^ 2 + 2 := by
  have hc0 : 0 ≤ c := hy0.trans hy1
  rw [abs_le]
  rcases eq_or_lt_of_le hy0 with hy_eq0 | hy_pos
  · rw [← hy_eq0, Real.negMulLog_zero]; constructor <;> nlinarith [sq_nonneg c]
  · have hlog_inv : -Real.log y ≤ y⁻¹ - 1 := by
      simpa [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
    have hmul : y * (-Real.log y) ≤ 1 - y := by
      have := mul_le_mul_of_nonneg_left hlog_inv hy_pos.le
      have hsimp : y * (y⁻¹ - 1) = 1 - y := by field_simp [hy_pos.ne']
      linarith
    have hupper : Real.negMulLog y ≤ c ^ 2 + 2 := by
      dsimp [Real.negMulLog]; nlinarith [sq_nonneg c]
    refine ⟨?_, hupper⟩
    by_cases hy_le1 : y ≤ 1
    · exact le_trans (by nlinarith [sq_nonneg c]) (Real.negMulLog_nonneg hy0 hy_le1)
    · have hy_gt1 : 1 < y := lt_of_not_ge hy_le1
      have hlog_le : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
      have hmul_ub : y * Real.log y ≤ y * (y - 1) := mul_le_mul_of_nonneg_left hlog_le hy_pos.le
      have hsq : y * (y - 1) ≤ c ^ 2 + 2 := by nlinarith [sq_nonneg y, sq_nonneg c]
      dsimp [Real.negMulLog]; linarith

/-- Regularized continuous angular entropy $S[\rho_T] = -\int_{\mathbb{T}_{2\pi}}
\rho_T(\theta)\log\rho_T(\theta)\,d\theta$ on the ring (Main Text Eq. (10) with $\chi = 0$ and
SM Eq. (20)). -/
@[expose] noncomputable def ringRegEntropy (θ₀ : RingAngle) (ω₀ T : ℝ) : ℝ :=
  ∫ θ : RingAngle, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)

/-- Definitional unfolding of `ringRegEntropy`. -/
lemma ringRegEntropy_def (θ₀ : RingAngle) (ω₀ T : ℝ) :
    ringRegEntropy θ₀ ω₀ T = ∫ θ : RingAngle, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ) := rfl

/-- Closed-form regularized ring entropy $S_{\mathrm{known}}(n, r) = \log(2\pi) -
r\frac{n+1}{n+r}\log\frac{n+1}{n+r} - (1-r)\frac{n}{n+r}\log\frac{n}{n+r}$ for integer laps $n$
and fractional lap $r$ (Main Text Eq. (10) with $\chi = 0$ and SM Eq. (22)). -/
@[expose] noncomputable def ringKnownEntropyFormula (n : ℕ) (r : ℝ) : ℝ :=
  Real.log (2 * Real.pi) -
    r * ((n + 1 : ℝ) / (n + r)) * Real.log ((n + 1 : ℝ) / (n + r)) -
    (1 - r) * ((n : ℝ) / (n + r)) * Real.log ((n : ℝ) / (n + r))

/-- Definitional unfolding of `ringKnownEntropyFormula`. -/
lemma ringKnownEntropyFormula_def (n : ℕ) (r : ℝ) :
    ringKnownEntropyFormula n r =
      Real.log (2 * Real.pi) -
        r * ((n + 1 : ℝ) / (n + r)) * Real.log ((n + 1 : ℝ) / (n + r)) -
        (1 - r) * ((n : ℝ) / (n + r)) * Real.log ((n : ℝ) / (n + r)) := rfl

private lemma ringKnownEntropyFormula_eq_negMulLog (n : ℕ) (r : ℝ) :
    ringKnownEntropyFormula n r =
      Real.log (2 * Real.pi) + r * Real.negMulLog (((n : ℝ) + 1) / ((n : ℝ) + r)) +
        (1 - r) * Real.negMulLog ((n : ℝ) / ((n : ℝ) + r)) := by
  rw [ringKnownEntropyFormula_def, Real.negMulLog, Real.negMulLog]; ring

private lemma two_pi_mul_negMulLog_inv_two_pi_mul {x : ℝ} (hx : 0 ≤ x) :
    2 * Real.pi * Real.negMulLog ((2 * Real.pi)⁻¹ * x) =
      x * Real.log (2 * Real.pi) + Real.negMulLog x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · dsimp [Real.negMulLog]
    rw [Real.log_mul (inv_ne_zero Real.two_pi_pos.ne') hx_pos.ne', Real.log_inv]
    field_simp [Real.two_pi_pos.ne']; ring

private lemma integrable_negMulLog_ringAngularDensity (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) :
    Integrable (fun θ : RingAngle ↦ Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)) := by
  set U := (2 * Real.pi)⁻¹ + (2 * Real.pi * ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T))⁻¹
  have hfin : volume (univ : Set RingAngle) < ⊤ := by
    rw [volume_ringAngle_univ]; exact ENNReal.ofReal_lt_top
  refine Integrable.mono'
    (integrableOn_univ.mp (integrableOn_const (C := U ^ 2 + 2) hfin.ne))
    (Real.continuous_negMulLog.measurable.comp
      (measurable_ringAngularDensity θ₀ ω₀ T)).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_negMulLog_le_sq_add_two (ringAngularDensity_nonneg θ₀ ω₀ T θ)
    (ringAngularDensity_le_upper θ₀ hω hT θ)

/-- **Exact regularized ring entropy formula** (Main Text Eq. (10) with $\chi = 0$ and
SM Eq. (22)): for $\omega_0 > 0$ and $T > 0$, $S[\rho_T] = S_{\mathrm{known}}(n, r)$ where
$n = \lfloor T / \tau \rfloor$ and $r = \{T / \tau\}$. -/
theorem ringRegEntropy_eq (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    ringRegEntropy θ₀ ω₀ T = ringKnownEntropyFormula (ringLaps ω₀ T) (ringFract ω₀ T) := by
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T; set L := (n : ℝ) + r
  set A := ringForwardArc θ₀ r
  set wa := ((n : ℝ) + 1) / L; set wb := (n : ℝ) / L
  have hr0 : 0 ≤ r := ringFract_nonneg ω₀ T
  have hr1 : r ≤ 1 := (ringFract_lt_one ω₀ T).le
  have hL : 0 < L := ringLaps_add_fract_pos hω hT
  have hwa0 : 0 ≤ wa := div_nonneg (by positivity) hL.le
  have hwb0 : 0 ≤ wb := div_nonneg (Nat.cast_nonneg n) hL.le
  have hA : MeasurableSet A := measurableSet_ringForwardArc hr1 θ₀
  have h_on : ∫ θ in A, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ) =
      2 * Real.pi * r * Real.negMulLog ((2 * Real.pi)⁻¹ * wa) := by
    calc ∫ θ in A, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)
        = ∫ _ in A, Real.negMulLog ((2 * Real.pi)⁻¹ * wa) :=
          setIntegral_congr_ae hA
            (((ae_restrict_iff' hA).mp (ae_ringAngularDensity_forwardArc θ₀ hω hT)).mono
              fun _ h hx ↦ congrArg Real.negMulLog (h hx))
      _ = 2 * Real.pi * r * Real.negMulLog ((2 * Real.pi)⁻¹ * wa) := by
          rw [setIntegral_const, measureReal_ringForwardArc hr0 hr1 θ₀, smul_eq_mul]
  have h_off : ∫ θ in Aᶜ, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ) =
      2 * Real.pi * (1 - r) * Real.negMulLog ((2 * Real.pi)⁻¹ * wb) := by
    calc ∫ θ in Aᶜ, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)
        = ∫ _ in Aᶜ, Real.negMulLog ((2 * Real.pi)⁻¹ * wb) :=
          setIntegral_congr_ae hA.compl
            (((ae_restrict_iff' hA.compl).mp
              (ae_ringAngularDensity_forwardArc_compl θ₀ hω hT)).mono
              fun _ h hx ↦ congrArg Real.negMulLog (h hx))
      _ = 2 * Real.pi * (1 - r) * Real.negMulLog ((2 * Real.pi)⁻¹ * wb) := by
          rw [setIntegral_const, measureReal_ringForwardArc_compl hr0 hr1 θ₀, smul_eq_mul]
  have hnorm : r * wa + (1 - r) * wb = 1 := by
    dsimp [wa, wb, L]; have hne : (n : ℝ) + r ≠ 0 := hL.ne'; field_simp [hne]; ring
  rw [ringRegEntropy_def,
    ← integral_add_compl hA (integrable_negMulLog_ringAngularDensity θ₀ hω hT),
    h_on, h_off,
    show 2 * Real.pi * r * Real.negMulLog ((2 * Real.pi)⁻¹ * wa) =
      r * (2 * Real.pi * Real.negMulLog ((2 * Real.pi)⁻¹ * wa)) by ring,
    show 2 * Real.pi * (1 - r) * Real.negMulLog ((2 * Real.pi)⁻¹ * wb) =
      (1 - r) * (2 * Real.pi * Real.negMulLog ((2 * Real.pi)⁻¹ * wb)) by ring,
    two_pi_mul_negMulLog_inv_two_pi_mul hwa0, two_pi_mul_negMulLog_inv_two_pi_mul hwb0,
    ringKnownEntropyFormula_eq_negMulLog]
  calc r * (wa * Real.log (2 * Real.pi) + Real.negMulLog wa) +
        (1 - r) * (wb * Real.log (2 * Real.pi) + Real.negMulLog wb)
      = (r * wa + (1 - r) * wb) * Real.log (2 * Real.pi) +
          r * Real.negMulLog wa + (1 - r) * Real.negMulLog wb := by ring
    _ = 1 * Real.log (2 * Real.pi) + r * Real.negMulLog wa + (1 - r) * Real.negMulLog wb := by
        rw [hnorm]
    _ = Real.log (2 * Real.pi) + r * Real.negMulLog wa + (1 - r) * Real.negMulLog wb := by ring

/-- Regularized continuous backward angular entropy
$S[\rho_{-T}] = -\int_{\mathbb{T}_{2\pi}} \rho_{-T}(\theta)\log\rho_{-T}(\theta)\,d\theta$
on the ring (SM §5 "The ring"). -/
@[expose] noncomputable def ringBackwardRegEntropy (θ₀ : RingAngle) (ω₀ T : ℝ) : ℝ :=
  ∫ θ : RingAngle, Real.negMulLog (ringBackwardAngularDensity θ₀ ω₀ T θ)

/-- Definitional unfolding of `ringBackwardRegEntropy`. -/
lemma ringBackwardRegEntropy_def (θ₀ : RingAngle) (ω₀ T : ℝ) :
    ringBackwardRegEntropy θ₀ ω₀ T =
      ∫ θ : RingAngle, Real.negMulLog (ringBackwardAngularDensity θ₀ ω₀ T θ) := rfl

private noncomputable def ringReflectEquiv (θ₀ : RingAngle) : RingAngle ≃ᵐ RingAngle :=
  (MeasurableEquiv.neg RingAngle).trans (MeasurableEquiv.addLeft ((2 : ℕ) • θ₀))

private lemma ringReflectEquiv_apply (θ₀ θ : RingAngle) :
    ringReflectEquiv θ₀ θ = (2 : ℕ) • θ₀ - θ :=
  (sub_eq_add_neg _ _).symm

private lemma measurePreserving_ringReflectEquiv (θ₀ : RingAngle) :
    MeasurePreserving (ringReflectEquiv θ₀) volume volume :=
  (measurePreserving_add_left volume ((2 : ℕ) • θ₀)).comp volume.measurePreserving_neg

private lemma ringBackwardAngularDensity_comp_ringReflect (θ₀ : RingAngle) (ω₀ T : ℝ) :
    ringBackwardAngularDensity θ₀ ω₀ T =
      ringAngularDensity θ₀ ω₀ T ∘ ringReflectEquiv θ₀ := by
  ext θ
  have hinv : (2 : ℕ) • θ₀ - ((2 : ℕ) • θ₀ - θ) = θ := by abel
  dsimp only [Function.comp_apply]
  rw [ringReflectEquiv_apply, ← ringBackwardAngularDensity_reflect θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ),
    hinv]

/-- Reflection symmetry of regularized ring entropy: $S[\rho_{-T}] = S[\rho_T]$
(SM §5 "The ring"). -/
theorem ringBackwardRegEntropy_eq (θ₀ : RingAngle) (ω₀ T : ℝ) :
    ringBackwardRegEntropy θ₀ ω₀ T = ringRegEntropy θ₀ ω₀ T := by
  rw [ringBackwardRegEntropy_def, ringRegEntropy_def,
    ← (measurePreserving_ringReflectEquiv θ₀).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ringReflectEquiv_apply, ringBackwardAngularDensity_reflect]

end RegularizedRingEntropy

section FiniteResolutionRingEntropy

/-- Uniform angular measurement bin $B_{K, j} = \{\theta \in \mathbb{T}_{2\pi} :
\theta \bmod 2\pi \in [j\Delta\theta, (j+1)\Delta\theta)\}$ of width $\Delta\theta = 2\pi / K$
(SM Eq. (16)). -/
noncomputable def ringAngleBin (K : ℕ) (j : Fin K) : Set RingAngle :=
  (fun θ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) ⁻¹'
    Ico ((j : ℝ) * (2 * Real.pi / K)) (((j : ℝ) + 1) * (2 * Real.pi / K))

/-- Every uniform angular bin `ringAngleBin K j` is Borel measurable. -/
theorem measurableSet_ringAngleBin (K : ℕ) (j : Fin K) : MeasurableSet (ringAngleBin K j) :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable)
    measurableSet_Ico

/-- Each uniform angular bin `ringAngleBin K j` has Lebesgue volume $2\pi / K$. -/
theorem volume_ringAngleBin (K : ℕ) (j : Fin K) :
    volume (ringAngleBin K j) = ENNReal.ofReal (2 * Real.pi / K) := by
  have hK : 0 < K := Fin.pos j
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hj_le : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
  have hm : Measurable fun θ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  rw [ringAngleBin, ← Measure.map_apply hm measurableSet_Ico,
    AddCircle.map_coe_equivIco_volume 0, Measure.restrict_apply measurableSet_Ico]
  have hsub : Ico ((j : ℝ) * (2 * Real.pi / K)) (((j : ℝ) + 1) * (2 * Real.pi / K)) ⊆
      Ico (0 : ℝ) (0 + 2 * Real.pi) := fun x hx ↦ by
    rw [zero_add]
    refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (div_nonneg Real.two_pi_pos.le hK_pos.le))
      hx.1, hx.2.trans_le ?_⟩
    calc ((j : ℝ) + 1) * (2 * Real.pi / K) ≤ (K : ℝ) * (2 * Real.pi / K) :=
          mul_le_mul_of_nonneg_right hj_le (div_nonneg Real.two_pi_pos.le hK_pos.le)
      _ = 2 * Real.pi := mul_div_cancel₀ _ hK_pos.ne'
  rw [inter_eq_left.mpr hsub, Real.volume_Ico]
  congr 1; ring

private lemma measureReal_ringAngleBin (K : ℕ) (j : Fin K) :
    volume.real (ringAngleBin K j) = 2 * Real.pi / K := by
  rw [Measure.real, volume_ringAngleBin K j,
    ENNReal.toReal_ofReal (div_nonneg Real.two_pi_pos.le (Nat.cast_nonneg K))]

/-- The uniform $K$-bin measurable partition of $\mathbb{T}_{2\pi}$ into angular intervals of
width $\Delta\theta = 2\pi / K$ (SM Eq. (16)). -/
noncomputable def ringAnglePartition (K : ℕ) [NeZero K] :
    MeasurablePartition RingAngle (Fin K) where
  bin := ringAngleBin K
  measurableSet_bin := measurableSet_ringAngleBin K
  pairwiseDisjoint i j hij := by
    refine Set.disjoint_left.mpr fun θ hi hj ↦ ?_
    simp only [ringAngleBin, mem_preimage, mem_Ico] at hi hj
    have hΔ : 0 < 2 * Real.pi / K :=
      div_pos Real.two_pi_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero K))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith [hi.2, hj.1]
    · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
      nlinarith [hj.2, hi.1]
  iUnion_eq_univ := by
    ext θ; simp only [mem_iUnion, mem_univ, iff_true]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero K)
    have hΔ : 0 < 2 * Real.pi / K := div_pos Real.two_pi_pos hK_pos
    set x : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)
    have hx0 : 0 ≤ x := (AddCircle.equivIco (2 * Real.pi) 0 θ).2.1
    have hx2pi : x < 2 * Real.pi := by
      simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 θ).2.2
    have hdiv_nn : 0 ≤ x / (2 * Real.pi / K) := div_nonneg hx0 hΔ.le
    have hdiv_lt : x / (2 * Real.pi / K) < (K : ℝ) := by
      rw [div_lt_iff₀ hΔ, mul_div_cancel₀ _ hK_pos.ne']; exact hx2pi
    refine ⟨⟨⌊x / (2 * Real.pi / K)⌋₊, (Nat.floor_lt hdiv_nn).mpr hdiv_lt⟩, ?_⟩
    simp only [ringAngleBin, mem_preimage, mem_Ico]
    exact ⟨(le_div_iff₀ hΔ).mp (Nat.floor_le hdiv_nn),
      (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)⟩

private lemma sum_setIntegral_ringAngleBin (K : ℕ) [NeZero K] {f : RingAngle → ℝ}
    (hf : Integrable f) :
    ∑ j : Fin K, ∫ θ in ringAngleBin K j, f θ = ∫ θ : RingAngle, f θ := by
  rw [← integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_ringAngleBin K i)
    (fun i _ j _ hij ↦ (ringAnglePartition K).pairwiseDisjoint hij)
    (fun i _ ↦ hf.integrableOn)]
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin K)), ringAngleBin K i) = univ := by
    simpa only [Finset.mem_univ, iUnion_true] using
      (by exact (ringAnglePartition K).iUnion_eq_univ :
        (⋃ i : Fin K, ringAngleBin K i) = univ)
  rw [huniv, setIntegral_univ]

/-- Forward angular bin probability $p_j(T) = \int_{B_{K, j}} \rho_T(\theta)\,d\theta$ for
bin $j \in \mathrm{Fin}\,K$ of width $\Delta\theta = 2\pi / K$ (SM Eq. (17)). -/
@[expose] noncomputable def ringBinnedAngularProb
    (θ₀ : RingAngle) (ω₀ T : ℝ) (K : ℕ) (j : Fin K) : ℝ :=
  ∫ θ in ringAngleBin K j, ringAngularDensity θ₀ ω₀ T θ

/-- Definitional unfolding of `ringBinnedAngularProb`. -/
lemma ringBinnedAngularProb_def (θ₀ : RingAngle) (ω₀ T : ℝ) (K : ℕ) (j : Fin K) :
    ringBinnedAngularProb θ₀ ω₀ T K j = ∫ θ in ringAngleBin K j, ringAngularDensity θ₀ ω₀ T θ := rfl

/-- Every forward angular bin probability is non-negative. -/
theorem ringBinnedAngularProb_nonneg (θ₀ : RingAngle) (ω₀ T : ℝ) (K : ℕ) (j : Fin K) :
    0 ≤ ringBinnedAngularProb θ₀ ω₀ T K j :=
  setIntegral_nonneg (measurableSet_ringAngleBin K j) fun θ _ ↦
    ringAngularDensity_nonneg θ₀ ω₀ T θ

/-- Forward angular bin probabilities sum to $1$: $\sum_{j \in \mathrm{Fin}\,K} p_j(T) = 1$
(SM Eq. (17)). -/
theorem sum_ringBinnedAngularProb_eq_one (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) (K : ℕ) [NeZero K] :
    ∑ j : Fin K, ringBinnedAngularProb θ₀ ω₀ T K j = 1 := by
  simp_rw [ringBinnedAngularProb_def]
  rw [sum_setIntegral_ringAngleBin K (integrable_ringAngularDensity θ₀ hω hT),
    integral_ringAngularDensity_eq_one θ₀ hω hT]

/-- Backward angular bin probability $p_j^{(-)}(T) = \int_{B_{K, j}} \rho_{-T}(\theta)\,d\theta$
for bin $j \in \mathrm{Fin}\,K$ of width $\Delta\theta = 2\pi / K$ (SM Eq. (26)). -/
@[expose] noncomputable def ringBackwardBinnedAngularProb
    (θ₀ : RingAngle) (ω₀ T : ℝ) (K : ℕ) (j : Fin K) : ℝ :=
  ∫ θ in ringAngleBin K j, ringBackwardAngularDensity θ₀ ω₀ T θ

/-- Definitional unfolding of `ringBackwardBinnedAngularProb`. -/
lemma ringBackwardBinnedAngularProb_def (θ₀ : RingAngle) (ω₀ T : ℝ) (K : ℕ) (j : Fin K) :
    ringBackwardBinnedAngularProb θ₀ ω₀ T K j =
      ∫ θ in ringAngleBin K j, ringBackwardAngularDensity θ₀ ω₀ T θ := rfl

private lemma ringBackwardAngularDensity_nonneg (θ₀ : RingAngle) (ω₀ T : ℝ) (θ : RingAngle) :
    0 ≤ ringBackwardAngularDensity θ₀ ω₀ T θ := by
  have hinv : (2 : ℕ) • θ₀ - ((2 : ℕ) • θ₀ - θ) = θ := by abel
  rw [← hinv, ringBackwardAngularDensity_reflect]
  exact ringAngularDensity_nonneg θ₀ ω₀ T _

/-- Every backward angular bin probability is non-negative. -/
theorem ringBackwardBinnedAngularProb_nonneg (θ₀ : RingAngle) (ω₀ T : ℝ) (K : ℕ) (j : Fin K) :
    0 ≤ ringBackwardBinnedAngularProb θ₀ ω₀ T K j :=
  setIntegral_nonneg (measurableSet_ringAngleBin K j) fun θ _ ↦
    ringBackwardAngularDensity_nonneg θ₀ ω₀ T θ

/-- Backward angular bin probabilities sum to $1$:
$\sum_{j \in \mathrm{Fin}\,K} p_j^{(-)}(T) = 1$ (SM Eq. (28)). -/
theorem sum_ringBackwardBinnedAngularProb_eq_one (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) (K : ℕ) [NeZero K] :
    ∑ j : Fin K, ringBackwardBinnedAngularProb θ₀ ω₀ T K j = 1 := by
  have hint_bwd : Integrable (ringBackwardAngularDensity θ₀ ω₀ T) := by
    rw [ringBackwardAngularDensity_comp_ringReflect]
    exact ((measurePreserving_ringReflectEquiv θ₀).integrable_comp_emb
      (ringReflectEquiv θ₀).measurableEmbedding).mpr (integrable_ringAngularDensity θ₀ hω hT)
  simp_rw [ringBackwardBinnedAngularProb_def]
  rw [sum_setIntegral_ringAngleBin K hint_bwd, ringBackwardAngularDensity_comp_ringReflect]
  dsimp only [Function.comp_apply]
  rw [(measurePreserving_ringReflectEquiv θ₀).integral_comp' (ringAngularDensity θ₀ ω₀ T),
    integral_ringAngularDensity_eq_one θ₀ hω hT]

private lemma coe_add_two_pi (x : ℝ) :
    ((x + 2 * Real.pi : ℝ) : RingAngle) = ((x : ℝ) : RingAngle) := by
  rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

private lemma coe_sub_two_pi (x : ℝ) :
    ((x - 2 * Real.pi : ℝ) : RingAngle) = ((x : ℝ) : RingAngle) := by
  rw [← coe_add_two_pi (x - 2 * Real.pi), sub_add_cancel]

private lemma sub_eq_mk_sub_of_coe {x y : ℝ} {θ ψ : RingAngle}
    (hx : ((x : ℝ) : RingAngle) = θ) (hy : ((y : ℝ) : RingAngle) = ψ) :
    θ - ψ = ((x - y : ℝ) : RingAngle) := by
  rw [← hx, ← hy, QuotientAddGroup.mk_sub]

private lemma ringForwardArc_chart_split (θ₀ : RingAngle) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ x₁ x₂ x₃ x₄ : ℝ, ∀ θ : RingAngle,
      (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) ∉ ({x₁, x₂, x₃, x₄} : Set ℝ) →
        (θ ∈ ringForwardArc θ₀ r ↔
          (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) ∈ Ioo x₁ x₂ ∪ Ioo x₃ x₄) := by
  set φ : RingAngle → ℝ := fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)
  set α : ℝ := φ θ₀
  have hα0 : 0 ≤ α := (AddCircle.equivIco (2 * Real.pi) 0 θ₀).2.1
  have hα2pi : α < 2 * Real.pi := by
    simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 θ₀).2.2
  have hθ₀ : ((α : ℝ) : RingAngle) = θ₀ := AddCircle.coe_equivIco
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine ⟨0, 0, 0, 0, fun θ _ ↦ ?_⟩
    simp only [Ioo_self, empty_union, mem_empty_iff_false,
      ringForwardArc_eq_preimage zero_le_one θ₀, mem_preimage, mul_zero, Ico_self]
  · set L : ℝ := 2 * Real.pi * r
    have hL_pos : 0 < L := mul_pos Real.two_pi_pos hr_pos
    have hL_lt : L < 2 * Real.pi := by nlinarith [Real.two_pi_pos]
    by_cases hwrap : α + L ≤ 2 * Real.pi
    · refine ⟨0, 0, α, α + L, fun θ hnot ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      change θ ∈ ringForwardArc θ₀ r ↔ φ θ ∈ Ioo 0 0 ∪ Ioo α (α + L)
      simp only [Ioo_self, empty_union, mem_Ioo,
        ringForwardArc_eq_preimage hr1.le θ₀, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨hu0, hur⟩
        set u : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀) : ℝ)
        have hθ_eq : θ = ((α + u : ℝ) : RingAngle) := by
          rw [QuotientAddGroup.mk_add, hθ₀, AddCircle.coe_equivIco, add_sub_cancel]
        have hmem : α + u ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
          rw [zero_add]; exact ⟨by linarith, by linarith⟩
        have hφ_eq : φ θ = α + u := by
          dsimp [φ]; rw [hθ_eq, AddCircle.equivIco_coe_of_mem hmem]
        rw [hφ_eq]; refine ⟨?_, by linarith⟩
        by_contra hle; exact hnot.2.2.1 (by linarith [hφ_eq])
      · rintro ⟨h1, h2⟩
        have hsub_mem : φ θ - α ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
          rw [zero_add]; exact ⟨by linarith, by linarith⟩
        rw [sub_eq_mk_sub_of_coe AddCircle.coe_equivIco hθ₀,
          AddCircle.equivIco_coe_of_mem hsub_mem]
        exact ⟨by linarith, by linarith⟩
    · push Not at hwrap
      set β : ℝ := α + L - 2 * Real.pi
      refine ⟨0, β, α, 2 * Real.pi, fun θ hnot ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      have hφ0 : 0 < φ θ :=
        lt_of_le_of_ne (AddCircle.equivIco (2 * Real.pi) 0 θ).2.1 (Ne.symm hnot.1)
      have hφ2pi : φ θ < 2 * Real.pi := by
        simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 θ).2.2
      change θ ∈ ringForwardArc θ₀ r ↔ φ θ ∈ Ioo 0 β ∪ Ioo α (2 * Real.pi)
      simp only [mem_union, mem_Ioo,
        ringForwardArc_eq_preimage hr1.le θ₀, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨hu0, hur⟩
        set u : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀) : ℝ)
        have hθ_eq : θ = ((α + u : ℝ) : RingAngle) := by
          rw [QuotientAddGroup.mk_add, hθ₀, AddCircle.coe_equivIco, add_sub_cancel]
        by_cases hcase : α + u < 2 * Real.pi
        · have hmem : α + u ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
            rw [zero_add]; exact ⟨by linarith, hcase⟩
          have hφ_eq : φ θ = α + u := by
            dsimp [φ]; rw [hθ_eq, AddCircle.equivIco_coe_of_mem hmem]
          right; rw [hφ_eq]; refine ⟨?_, hcase⟩
          by_contra hle; exact hnot.2.2.1 (by linarith [hφ_eq])
        · push Not at hcase
          have hmem : α + u - 2 * Real.pi ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
            rw [zero_add]; exact ⟨by linarith, by linarith⟩
          have hφ_eq : φ θ = α + u - 2 * Real.pi := by
            dsimp [φ]; rw [hθ_eq, ← coe_sub_two_pi, AddCircle.equivIco_coe_of_mem hmem]
          left; rw [hφ_eq]; exact ⟨by linarith, by dsimp [β]; linarith⟩
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · have hsub_mem : φ θ + 2 * Real.pi - α ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
            rw [zero_add]; dsimp [β] at h2; exact ⟨by linarith, by linarith⟩
          rw [sub_eq_mk_sub_of_coe (coe_add_two_pi (φ θ) |>.trans AddCircle.coe_equivIco) hθ₀,
            AddCircle.equivIco_coe_of_mem hsub_mem]
          dsimp [β] at h2; exact ⟨by linarith, by linarith⟩
        · have hsub_mem : φ θ - α ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
            rw [zero_add]; exact ⟨by linarith, by linarith⟩
          rw [sub_eq_mk_sub_of_coe AddCircle.coe_equivIco hθ₀,
            AddCircle.equivIco_coe_of_mem hsub_mem]
          exact ⟨by linarith, by linarith⟩

private lemma negMulLog_le_negMulLog_of_le_exp_neg_one {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.exp (-1)) :
    Real.negMulLog x ≤ Real.negMulLog y := by
  have hy1 : y ≤ 1 := hy.trans (Real.exp_le_one_iff.mpr (by norm_num))
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.negMulLog_zero]; exact Real.negMulLog_nonneg hxy hy1
  · have hderiv : ∀ t ∈ Icc x y, HasDerivAt Real.negMulLog (-Real.log t - 1) t := fun t ht ↦ by
      have ht0 : t ≠ 0 := (hx_pos.trans_le ht.1).ne'
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      change HasDerivAt (fun s : ℝ ↦ -s * Real.log s) (-Real.log t - 1) t
      convert h1.mul h2 using 1
      field_simp [ht0]; ring
    have hnonneg : ∀ t ∈ interior (Icc x y), 0 ≤ (-Real.log t - 1) := fun t ht ↦ by
      have ht_pos : 0 < t := hx_pos.trans_le (interior_subset ht).1
      have ht_le : t ≤ Real.exp (-1) := (interior_subset ht).2.trans hy
      have hlog : Real.log t ≤ -1 := by
        simpa using Real.log_le_log ht_pos ht_le
      linarith
    exact monotoneOn_of_deriv_nonneg (convex_Icc x y)
      Real.continuous_negMulLog.continuousOn
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hderiv t (interior_subset ht)).deriv]; exact hnonneg t ht)
      ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- **Finite-resolution regularization limit on the ring** (SM Eqs. (19)–(20)): for $\omega_0 > 0$
and $T > 0$, $S_{\Delta\theta, \Delta\omega}[\rho_T] + \log\Delta\theta \to S[\rho_T]$ as
$K \to \infty$ ($\Delta\theta = 2\pi / K$). -/
theorem tendsto_ringBinnedEntropy_add_log_binWidth
    (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    Tendsto (fun K : ℕ ↦
        discreteShannonEntropy (ringBinnedAngularProb θ₀ ω₀ T K) + Real.log (2 * Real.pi / K))
      atTop
      (𝓝 (ringRegEntropy θ₀ ω₀ T)) := by
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T; set L := (n : ℝ) + r
  set A := ringForwardArc θ₀ r
  set c₁ := (2 * Real.pi)⁻¹ * (((n : ℝ) + 1) / L)
  set c₂ := (2 * Real.pi)⁻¹ * ((n : ℝ) / L)
  set U := (2 * Real.pi)⁻¹ + (2 * Real.pi * L)⁻¹
  have hr0 : 0 ≤ r := ringFract_nonneg ω₀ T
  have hr1 : r < 1 := ringFract_lt_one ω₀ T
  have hL : 0 < L := ringLaps_add_fract_pos hω hT
  have hc₁ : 0 < c₁ := mul_pos (inv_pos.mpr Real.two_pi_pos) (div_pos (by positivity) hL)
  have hc₂ : 0 ≤ c₂ :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (div_nonneg (Nat.cast_nonneg n) hL.le)
  have hU_nonneg : 0 ≤ U :=
    add_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (inv_nonneg.mpr (by positivity))
  have hA : MeasurableSet A := measurableSet_ringForwardArc hr1.le θ₀
  obtain ⟨x₁, x₂, x₃, x₄, hS⟩ := ringForwardArc_chart_split θ₀ hr0 hr1
  let M : ℝ := U ^ 2 + 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hU_le_M : U ≤ M := by dsimp [M]; nlinarith [sq_nonneg (U - 1 / 2)]
  have hρ_int := integrable_ringAngularDensity θ₀ hω hT
  have hneg_int := integrable_negMulLog_ringAngularDensity θ₀ hω hT
  have hae_in := ae_ringAngularDensity_forwardArc θ₀ hω hT
  have hae_out := ae_ringAngularDensity_forwardArc_compl θ₀ hω hT
  have herr_pure : ∀ (K : ℕ) [NeZero K] (j : Fin K),
      (∀ y ∈ ({x₁, x₂, x₃, x₄} : Set ℝ),
        y ∉ Ioo ((j : ℝ) * (2 * Real.pi / K)) (((j : ℝ) + 1) * (2 * Real.pi / K))) →
      Real.negMulLog (ringBinnedAngularProb θ₀ ω₀ T K j) +
        ringBinnedAngularProb θ₀ ω₀ T K j * Real.log (2 * Real.pi / K) -
        ∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ) = 0 := by
    intro K _ j hx
    set Δ : ℝ := 2 * Real.pi / K
    have hΔ_pos : 0 < Δ := div_pos Real.two_pi_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero K))
    have hpure_step : ∀ {c : ℝ}, 0 ≤ c →
        (∀ᵐ θ ∂volume.restrict (ringAngleBin K j), ringAngularDensity θ₀ ω₀ T θ = c) →
        Real.negMulLog (ringBinnedAngularProb θ₀ ω₀ T K j) +
          ringBinnedAngularProb θ₀ ω₀ T K j * Real.log Δ -
          ∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ) = 0 := by
      intro c hc hae
      have hae' : ∀ᵐ θ, θ ∈ ringAngleBin K j → ringAngularDensity θ₀ ω₀ T θ = c :=
        (ae_restrict_iff' (measurableSet_ringAngleBin K j)).mp hae
      have hp : ringBinnedAngularProb θ₀ ω₀ T K j = Δ * c := by
        calc ringBinnedAngularProb θ₀ ω₀ T K j
            = ∫ θ in ringAngleBin K j, ringAngularDensity θ₀ ω₀ T θ :=
              ringBinnedAngularProb_def θ₀ ω₀ T K j
          _ = ∫ _ in ringAngleBin K j, c :=
              setIntegral_congr_ae (measurableSet_ringAngleBin K j) hae'
          _ = Δ * c := by rw [setIntegral_const, measureReal_ringAngleBin K j, smul_eq_mul]
      have hq : ∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ) =
          Δ * Real.negMulLog c := by
        calc ∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)
            = ∫ _ in ringAngleBin K j, Real.negMulLog c :=
              setIntegral_congr_ae (measurableSet_ringAngleBin K j)
                (hae'.mono fun _ h hx ↦ congrArg Real.negMulLog (h hx))
          _ = Δ * Real.negMulLog c := by
              rw [setIntegral_const, measureReal_ringAngleBin K j, smul_eq_mul]
      rw [hp, hq]
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · simp
      · dsimp [Real.negMulLog]; rw [Real.log_mul hΔ_pos.ne' hc_pos.ne']; ring
    set a := (j : ℝ) * Δ; set b := ((j : ℝ) + 1) * Δ
    set m := (a + b) / 2
    have hm_mem : m ∈ Ioo a b := ⟨by dsimp [m, a, b]; linarith, by dsimp [m, a, b]; linarith⟩
    have ha_null :
        volume ((fun θ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) ⁻¹' {a}) = 0 := by
      have hm : Measurable fun θ : RingAngle ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) :=
        measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
      rw [← Measure.map_apply hm (measurableSet_singleton a), AddCircle.map_coe_equivIco_volume 0,
        Measure.restrict_apply (measurableSet_singleton a)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    have hae_bin : ∀ᵐ θ ∂volume.restrict (ringAngleBin K j),
        (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) ∈ Ioo a b := by
      rw [ae_restrict_iff' (measurableSet_ringAngleBin K j)]
      filter_upwards [compl_mem_ae_iff.mpr ha_null] with θ hne hbin
      simp only [ringAngleBin, mem_preimage, mem_Ico] at hbin
      simp only [mem_compl_iff, mem_preimage, mem_singleton_iff] at hne
      exact ⟨lt_of_le_of_ne hbin.1 (Ne.symm hne), hbin.2⟩
    have hconn : ∀ (u v : ℝ), u ∉ Ioo a b → v ∉ Ioo a b →
        ∀ z ∈ Ioo a b, (z ∈ Ioo u v ↔ m ∈ Ioo u v) := by
      intro u v hu hv z hz
      simp only [mem_Ioo, not_and_or, not_lt] at hu hv
      rcases hu with hua | hub <;> rcases hv with hva | hvb <;>
        constructor <;> intro h <;> constructor <;>
        linarith [hz.1, hz.2, hm_mem.1, hm_mem.2, h.1, h.2]
    by_cases hmS : m ∈ Ioo x₁ x₂ ∪ Ioo x₃ x₄
    · refine hpure_step hc₁.le ?_
      rw [ae_restrict_iff' (measurableSet_ringAngleBin K j)] at hae_bin ⊢
      rw [ae_restrict_iff' hA] at hae_in
      filter_upwards [hae_bin, hae_in] with θ hθ hθ_in hbin
      have hθ_ab := hθ hbin
      have hnot : (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) ∉ ({x₁, x₂, x₃, x₄} : Set ℝ) :=
        fun hmem ↦ hx _ hmem hθ_ab
      have hmemA : θ ∈ A := (hS θ hnot).mpr (by
        simp only [mem_union] at hmS ⊢
        rwa [hconn x₁ x₂ (hx x₁ (by simp)) (hx x₂ (by simp)) _ hθ_ab,
          hconn x₃ x₄ (hx x₃ (by simp)) (hx x₄ (by simp)) _ hθ_ab])
      exact hθ_in hmemA
    · refine hpure_step hc₂ ?_
      rw [ae_restrict_iff' (measurableSet_ringAngleBin K j)] at hae_bin ⊢
      rw [ae_restrict_iff' hA.compl] at hae_out
      filter_upwards [hae_bin, hae_out] with θ hθ hθ_out hbin
      have hθ_ab := hθ hbin
      have hnot : (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) ∉ ({x₁, x₂, x₃, x₄} : Set ℝ) :=
        fun hmem ↦ hx _ hmem hθ_ab
      have hnmemA : θ ∈ Aᶜ := fun hmemA ↦ hmS (by
        have h := (hS θ hnot).mp hmemA
        simp only [mem_union] at h ⊢
        rwa [← hconn x₁ x₂ (hx x₁ (by simp)) (hx x₂ (by simp)) _ hθ_ab,
          ← hconn x₃ x₄ (hx x₃ (by simp)) (hx x₄ (by simp)) _ hθ_ab])
      exact hθ_out hnmemA
  have herr_any : ∀ (K : ℕ) [NeZero K] (j : Fin K),
      M * (2 * Real.pi / K) ≤ Real.exp (-1) →
      2 * Real.pi / K ≤ 1 →
      |Real.negMulLog (ringBinnedAngularProb θ₀ ω₀ T K j) +
        ringBinnedAngularProb θ₀ ω₀ T K j * Real.log (2 * Real.pi / K) -
        ∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)| ≤
        Real.negMulLog (M * (2 * Real.pi / K)) +
          M * Real.negMulLog (2 * Real.pi / K) + M * (2 * Real.pi / K) := by
    intro K _ j hMΔ hΔ1
    set Δ : ℝ := 2 * Real.pi / K
    have hΔ_pos : 0 < Δ := div_pos Real.two_pi_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero K))
    set p : ℝ := ringBinnedAngularProb θ₀ ω₀ T K j
    have hp0 : 0 ≤ p := ringBinnedAngularProb_nonneg θ₀ ω₀ T K j
    have hp_le : p ≤ M * Δ := by
      calc p ≤ ∫ _ in ringAngleBin K j, U :=
            setIntegral_mono_on hρ_int.integrableOn
              (integrableOn_const (by rw [volume_ringAngleBin K j]; exact ENNReal.ofReal_ne_top))
              (measurableSet_ringAngleBin K j) fun θ _ ↦ ringAngularDensity_le_upper θ₀ hω hT θ
        _ = Δ * U := by rw [setIntegral_const, measureReal_ringAngleBin K j, smul_eq_mul]
        _ ≤ M * Δ := by nlinarith
    have h1 : |Real.negMulLog p| ≤ Real.negMulLog (M * Δ) := by
      have hp1 : p ≤ 1 := hp_le.trans (hMΔ.trans (Real.exp_le_one_iff.mpr (by norm_num)))
      rw [abs_of_nonneg (Real.negMulLog_nonneg hp0 hp1)]
      exact negMulLog_le_negMulLog_of_le_exp_neg_one hp0 hp_le hMΔ
    have h2 : |p * Real.log Δ| ≤ M * Real.negMulLog Δ := by
      rw [abs_mul, abs_of_nonneg hp0, abs_of_nonpos (Real.log_nonpos hΔ_pos.le hΔ1)]
      calc p * -Real.log Δ ≤ (M * Δ) * -Real.log Δ :=
            mul_le_mul_of_nonneg_right hp_le (neg_nonneg.mpr (Real.log_nonpos hΔ_pos.le hΔ1))
        _ = M * Real.negMulLog Δ := by dsimp [Real.negMulLog]; ring
    have h3 : |∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)| ≤ M * Δ := by
      calc |∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)|
          ≤ ∫ θ in ringAngleBin K j, |Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in ringAngleBin K j, M :=
            setIntegral_mono_on hneg_int.abs.integrableOn
              (integrableOn_const (by rw [volume_ringAngleBin K j]; exact ENNReal.ofReal_ne_top))
              (measurableSet_ringAngleBin K j) fun θ _ ↦
                abs_negMulLog_le_sq_add_two (ringAngularDensity_nonneg θ₀ ω₀ T θ)
                  (ringAngularDensity_le_upper θ₀ hω hT θ)
        _ = M * Δ := by rw [setIntegral_const, measureReal_ringAngleBin K j, smul_eq_mul, mul_comm]
    have htri1 := abs_sub (Real.negMulLog p + p * Real.log Δ)
      (∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ))
    have htri2 := abs_add_le (Real.negMulLog p) (p * Real.log Δ)
    linarith [htri1, htri2, h1, h2, h3]
  have hΔ_lim : Tendsto (fun K : ℕ ↦ 2 * Real.pi / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbound_lim : Tendsto (fun K : ℕ ↦
      4 * (Real.negMulLog (M * (2 * Real.pi / K)) +
        M * Real.negMulLog (2 * Real.pi / K) + M * (2 * Real.pi / K))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ Real.negMulLog (M * (2 * Real.pi / K))) atTop (𝓝 0) := by
      have hm : Tendsto (fun K : ℕ ↦ M * (2 * Real.pi / K)) atTop (𝓝 (M * 0)) :=
        (tendsto_const_nhds (x := M)).mul hΔ_lim
      rw [mul_zero] at hm
      have hcomp := Real.continuous_negMulLog.continuousAt.tendsto.comp hm
      simpa only [Function.comp_def, Real.negMulLog_zero] using hcomp
    have h2 : Tendsto (fun K : ℕ ↦ M * Real.negMulLog (2 * Real.pi / K)) atTop (𝓝 0) := by
      have hn : Tendsto (fun K : ℕ ↦ Real.negMulLog (2 * Real.pi / K)) atTop (𝓝 0) := by
        have hcomp := Real.continuous_negMulLog.continuousAt.tendsto.comp hΔ_lim
        simpa only [Function.comp_def, Real.negMulLog_zero] using hcomp
      simpa using (tendsto_const_nhds (x := M)).mul hn
    have h3 : Tendsto (fun K : ℕ ↦ M * (2 * Real.pi / K)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul hΔ_lim
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul ((h1.add h2).add h3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (eventually_of_mem (Ici_mem_atTop 1) fun K _ ↦ norm_nonneg _) ?_
  have hev1 : ∀ᶠ K : ℕ in atTop, M * (2 * Real.pi / K) ≤ Real.exp (-1) :=
    (tendsto_const_nhds.mul hΔ_lim).eventually
      (Iic_mem_nhds (by simpa using Real.exp_pos (-1)))
  have hev2 : ∀ᶠ K : ℕ in atTop, 2 * Real.pi / (K : ℝ) ≤ 1 :=
    hΔ_lim.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [Ici_mem_atTop 1, hev1, hev2] with K hK1 hMΔ hΔ1
  simp only [mem_Ici] at hK1
  have : NeZero K := ⟨by omega⟩
  set Δ : ℝ := 2 * Real.pi / K
  let err : Fin K → ℝ := fun j ↦
    Real.negMulLog (ringBinnedAngularProb θ₀ ω₀ T K j) +
      ringBinnedAngularProb θ₀ ω₀ T K j * Real.log Δ -
      ∫ θ in ringAngleBin K j, Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ)
  have hdiff_eq : discreteShannonEntropy (ringBinnedAngularProb θ₀ ω₀ T K) +
      Real.log Δ - ringRegEntropy θ₀ ω₀ T = ∑ j : Fin K, err j := by
    rw [discreteShannonEntropy_def, ringRegEntropy_def,
      ← sum_setIntegral_ringAngleBin K hneg_int,
      show Real.log Δ = (∑ j : Fin K, ringBinnedAngularProb θ₀ ω₀ T K j) * Real.log Δ by
        rw [sum_ringBinnedAngularProb_eq_one θ₀ hω hT K, one_mul],
      Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Real.norm_eq_abs, hdiff_eq]
  let hit : ℝ → Finset (Fin K) := fun y ↦
    Finset.univ.filter fun j : Fin K ↦ y ∈ Ioo ((j : ℝ) * Δ) (((j : ℝ) + 1) * Δ)
  have hhit_card : ∀ y : ℝ, (hit y).card ≤ 1 := fun y ↦ by
    rw [Finset.card_le_one]; intro i hi j hj
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo] at hi hj
    by_contra hne
    have hΔ_pos : 0 < Δ := div_pos Real.two_pi_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero K))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith [hi.2, hj.1]
    · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
      nlinarith [hj.2, hi.1]
  let bad : Finset (Fin K) := hit x₁ ∪ (hit x₂ ∪ (hit x₃ ∪ hit x₄))
  have hbad_card : bad.card ≤ 4 := by
    dsimp [bad]
    have := Finset.card_union_le (hit x₁) (hit x₂ ∪ (hit x₃ ∪ hit x₄))
    have := Finset.card_union_le (hit x₂) (hit x₃ ∪ hit x₄)
    have := Finset.card_union_le (hit x₃) (hit x₄)
    have := hhit_card x₁; have := hhit_card x₂; have := hhit_card x₃; have := hhit_card x₄
    omega
  have hsum_bad : ∑ j : Fin K, err j = ∑ j ∈ bad, err j := by
    refine (Finset.sum_subset (Finset.subset_univ bad) fun j _ hj_not ↦ ?_).symm
    refine herr_pure K j fun y hy hmem ↦ hj_not ?_
    simp only [bad, hit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl hmem
    · exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr (Or.inl hmem))
    · exact Or.inr (Or.inr (Or.inr hmem))
  set B : ℝ := Real.negMulLog (M * Δ) + M * Real.negMulLog Δ + M * Δ
  have hB_nn : 0 ≤ B := by
    have hΔ_pos : 0 < Δ := div_pos Real.two_pi_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero K))
    have h1 : 0 ≤ Real.negMulLog (M * Δ) := Real.negMulLog_nonneg
      (mul_nonneg hM_pos.le hΔ_pos.le) (hMΔ.trans (Real.exp_le_one_iff.mpr (by norm_num)))
    have h2 : 0 ≤ Real.negMulLog Δ := Real.negMulLog_nonneg hΔ_pos.le hΔ1
    dsimp [B]; positivity
  rw [hsum_bad]
  calc |∑ j ∈ bad, err j| ≤ ∑ j ∈ bad, |err j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ bad, B := Finset.sum_le_sum fun j _ ↦ herr_any K j hMΔ hΔ1
    _ = (bad.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) hB_nn

private lemma ringBackwardBinnedAngularProb_eq_shift (θ₀ : RingAngle) {ω₀ T : ℝ}
    (hω : 0 < ω₀) (hT : 0 < T) (K : ℕ) (j : Fin K) :
    ringBackwardBinnedAngularProb θ₀ ω₀ T K j =
      ringBinnedAngularProb (θ₀ - ((2 * Real.pi * ringFract ω₀ T : ℝ) : RingAngle)) ω₀ T K j := by
  set r := ringFract ω₀ T
  set θ₀' : RingAngle := θ₀ - ((2 * Real.pi * r : ℝ) : RingAngle)
  have hr1 : r < 1 := ringFract_lt_one ω₀ T
  have hA : MeasurableSet (ringForwardArc θ₀ r) := measurableSet_ringForwardArc hr1.le θ₀
  have hA' : MeasurableSet (ringForwardArc θ₀' r) := measurableSet_ringForwardArc hr1.le θ₀'
  have hae_bwd : ringBackwardAngularDensity θ₀ ω₀ T =ᵐ[volume] ringAngularDensity θ₀' ω₀ T := by
    have hae_f1 := (ae_restrict_iff' hA).mp (ae_ringAngularDensity_forwardArc θ₀ hω hT)
    have hae_f2 := (ae_restrict_iff' hA.compl).mp (ae_ringAngularDensity_forwardArc_compl θ₀ hω hT)
    have hae_f1' := (ae_restrict_iff' hA').mp (ae_ringAngularDensity_forwardArc θ₀' hω hT)
    have hae_f2' :=
      (ae_restrict_iff' hA'.compl).mp (ae_ringAngularDensity_forwardArc_compl θ₀' hω hT)
    have hnull : volume ({θ₀, θ₀'} : Set RingAngle) = 0 :=
      measure_union_null (volume_ringAngle_singleton θ₀) (volume_ringAngle_singleton θ₀')
    filter_upwards [(measurePreserving_ringReflectEquiv θ₀).quasiMeasurePreserving.ae hae_f1,
      (measurePreserving_ringReflectEquiv θ₀).quasiMeasurePreserving.ae hae_f2,
      hae_f1', hae_f2', compl_mem_ae_iff.mpr hnull] with θ h1 h2 h1' h2' hnot
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hiff : θ ∈ ringBackwardArc θ₀ r ↔ θ ∈ ringForwardArc θ₀' r := by
      rw [← ringBackwardArc_eq_preimage_reflect θ₀ r, mem_preimage,
        ringForwardArc_eq_preimage hr1.le θ₀, ringForwardArc_eq_preimage hr1.le θ₀',
        mem_preimage, mem_preimage, mem_Ico, mem_Ico,
        show ((2 : ℕ) • θ₀ - θ) - θ₀ = θ₀ - θ by abel]
      set u : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (θ₀ - θ) : ℝ)
      set v : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀') : ℝ)
      have hu0 : 0 ≤ u := (AddCircle.equivIco (2 * Real.pi) 0 (θ₀ - θ)).2.1
      have hv0 : 0 ≤ v := (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀')).2.1
      have hsum_coe : ((u + v : ℝ) : RingAngle) = ((2 * Real.pi * r : ℝ) : RingAngle) := by
        rw [QuotientAddGroup.mk_add, AddCircle.coe_equivIco, AddCircle.coe_equivIco]
        dsimp [θ₀']; abel
      constructor
      · rintro ⟨_, hur⟩
        have hu_pos : 0 < u := lt_of_le_of_ne hu0 fun hu0' ↦ hnot.1 (by
          have h0 : ((0 : ℝ) : RingAngle) = θ₀ - θ := by
            simpa only [u, ← hu0'] using
              (AddCircle.coe_equivIco :
                ((AddCircle.equivIco (2 * Real.pi) 0 (θ₀ - θ) : ℝ) : RingAngle) = θ₀ - θ)
          rw [AddCircle.coe_zero] at h0
          exact (eq_of_sub_eq_zero h0.symm).symm)
        have hmem : 2 * Real.pi * r - u ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
          rw [zero_add]; exact ⟨by linarith, by nlinarith [Real.two_pi_pos]⟩
        have hv_eq : v = 2 * Real.pi * r - u := by
          have hcoe : ((2 * Real.pi * r - u : ℝ) : RingAngle) = θ - θ₀' := by
            rw [QuotientAddGroup.mk_sub, ← hsum_coe, QuotientAddGroup.mk_add]
            have hvcoe : ((v : ℝ) : RingAngle) = θ - θ₀' := AddCircle.coe_equivIco
            rw [hvcoe]
            have hucoe : ((u : ℝ) : RingAngle) = θ₀ - θ := AddCircle.coe_equivIco
            rw [hucoe]; abel
          calc v = (AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀') : ℝ) := rfl
            _ = (AddCircle.equivIco (2 * Real.pi) 0
                  ((2 * Real.pi * r - u : ℝ) : RingAngle) : ℝ) := by rw [hcoe]
            _ = 2 * Real.pi * r - u := by
                rw [AddCircle.equivIco_coe_of_mem hmem]
        exact ⟨hv0, by linarith⟩
      · rintro ⟨_, hvr⟩
        have hv_pos : 0 < v := lt_of_le_of_ne hv0 fun hv0' ↦ hnot.2 (by
          have h0 : ((0 : ℝ) : RingAngle) = θ - θ₀' := by
            simpa only [v, ← hv0'] using
              (AddCircle.coe_equivIco :
                ((AddCircle.equivIco (2 * Real.pi) 0 (θ - θ₀') : ℝ) : RingAngle) = θ - θ₀')
          rw [AddCircle.coe_zero] at h0
          exact eq_of_sub_eq_zero h0.symm)
        have hmem : 2 * Real.pi * r - v ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
          rw [zero_add]; exact ⟨by linarith, by nlinarith [Real.two_pi_pos]⟩
        have hu_eq : u = 2 * Real.pi * r - v := by
          have hcoe : ((2 * Real.pi * r - v : ℝ) : RingAngle) = θ₀ - θ := by
            rw [QuotientAddGroup.mk_sub, ← hsum_coe, QuotientAddGroup.mk_add]
            have hucoe : ((u : ℝ) : RingAngle) = θ₀ - θ := AddCircle.coe_equivIco
            rw [hucoe]
            have hvcoe : ((v : ℝ) : RingAngle) = θ - θ₀' := AddCircle.coe_equivIco
            rw [hvcoe]; abel
          calc u = (AddCircle.equivIco (2 * Real.pi) 0 (θ₀ - θ) : ℝ) := rfl
            _ = (AddCircle.equivIco (2 * Real.pi) 0
                  ((2 * Real.pi * r - v : ℝ) : RingAngle) : ℝ) := by rw [hcoe]
            _ = 2 * Real.pi * r - v := by
                rw [AddCircle.equivIco_coe_of_mem hmem]
        exact ⟨hu0, by linarith⟩
    have hbwd_eq : ringBackwardAngularDensity θ₀ ω₀ T θ =
        ringAngularDensity θ₀ ω₀ T (ringReflectEquiv θ₀ θ) := by
      have hinv : (2 : ℕ) • θ₀ - ((2 : ℕ) • θ₀ - θ) = θ := by abel
      rw [ringReflectEquiv_apply,
        ← ringBackwardAngularDensity_reflect θ₀ ω₀ T ((2 : ℕ) • θ₀ - θ), hinv]
    by_cases hθB : θ ∈ ringBackwardArc θ₀ r
    · have hmem_f : ringReflectEquiv θ₀ θ ∈ ringForwardArc θ₀ r := by
        rw [ringReflectEquiv_apply, ← mem_preimage, ringBackwardArc_eq_preimage_reflect]; exact hθB
      exact hbwd_eq.trans ((h1 hmem_f).trans (h1' (hiff.mp hθB)).symm)
    · have hmem_fc : ringReflectEquiv θ₀ θ ∈ (ringForwardArc θ₀ r)ᶜ := fun hm ↦ hθB (by
        rwa [← ringBackwardArc_eq_preimage_reflect θ₀ r, mem_preimage, ← ringReflectEquiv_apply])
      exact hbwd_eq.trans ((h2 hmem_fc).trans (h2' (fun hm' ↦ hθB (hiff.mpr hm'))).symm)
  rw [ringBackwardBinnedAngularProb_def, ringBinnedAngularProb_def]
  exact setIntegral_congr_ae (measurableSet_ringAngleBin K j) (hae_bwd.mono fun _ h _ ↦ h)

/-- **Finite-resolution regularization limit for the backward ring distribution** (SM §5
"The ring"): $S_{\Delta\theta, \Delta\omega}[\rho_{-T}] + \log\Delta\theta \to S[\rho_T]$ as
$K \to \infty$. -/
theorem tendsto_ringBackwardBinnedEntropy_add_log_binWidth
    (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    Tendsto (fun K : ℕ ↦
        discreteShannonEntropy (ringBackwardBinnedAngularProb θ₀ ω₀ T K) +
          Real.log (2 * Real.pi / K))
      atTop
      (𝓝 (ringRegEntropy θ₀ ω₀ T)) := by
  set θ₀' : RingAngle := θ₀ - ((2 * Real.pi * ringFract ω₀ T : ℝ) : RingAngle)
  have heq_fn : (fun K : ℕ ↦
      discreteShannonEntropy (ringBackwardBinnedAngularProb θ₀ ω₀ T K) +
        Real.log (2 * Real.pi / K)) =
      fun K : ℕ ↦ discreteShannonEntropy (ringBinnedAngularProb θ₀' ω₀ T K) +
        Real.log (2 * Real.pi / K) := by
    ext K; congr 2; ext j
    exact ringBackwardBinnedAngularProb_eq_shift θ₀ hω hT K j
  have hlim_eq : ringRegEntropy θ₀' ω₀ T = ringRegEntropy θ₀ ω₀ T := by
    rw [ringRegEntropy_eq θ₀' hω hT, ringRegEntropy_eq θ₀ hω hT]
  rw [heq_fn, ← hlim_eq]
  exact tendsto_ringBinnedEntropy_add_log_binWidth θ₀' hω hT

/-- Joint angular-and-sign bin probability $P_{j, \sigma}^{\mathrm{sign}}(T) =
\frac{1}{2} p_j^{(\sigma)}(T)$ for angular bin $j \in \mathrm{Fin}\,K$ and velocity sign
$\sigma \in \{\mathrm{inl}, \mathrm{inr}\}$ when $(\theta_0, E)$ is known and the two velocity
signs $\pm|\omega_0|$ occupy distinct velocity bins (SM Eq. (26)). -/
noncomputable def ringUnknownSignBinnedProb
    (θ₀ : RingAngle) (ω₀ T : ℝ) (K : ℕ) : Fin K ⊕ Fin K → ℝ
  | Sum.inl j => (1 / 2) * ringBinnedAngularProb θ₀ ω₀ T K j
  | Sum.inr j => (1 / 2) * ringBackwardBinnedAngularProb θ₀ ω₀ T K j

/-- Every unknown-sign joint bin probability is non-negative. -/
theorem ringUnknownSignBinnedProb_nonneg
    (θ₀ : RingAngle) (ω₀ T : ℝ) (K : ℕ) (x : Fin K ⊕ Fin K) :
    0 ≤ ringUnknownSignBinnedProb θ₀ ω₀ T K x := by
  cases x with
  | inl j => exact mul_nonneg (by norm_num) (ringBinnedAngularProb_nonneg θ₀ ω₀ T K j)
  | inr j => exact mul_nonneg (by norm_num) (ringBackwardBinnedAngularProb_nonneg θ₀ ω₀ T K j)

/-- Unknown-sign joint bin probabilities sum to $1$ (SM Eq. (26)). -/
theorem sum_ringUnknownSignBinnedProb_eq_one
    (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) (K : ℕ) [NeZero K] :
    ∑ x : Fin K ⊕ Fin K, ringUnknownSignBinnedProb θ₀ ω₀ T K x = 1 := by
  rw [Fintype.sum_sum_type]
  dsimp [ringUnknownSignBinnedProb]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_ringBinnedAngularProb_eq_one θ₀ hω hT K,
    sum_ringBackwardBinnedAngularProb_eq_one θ₀ hω hT K]
  norm_num

private lemma negMulLog_half_mul {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog ((1 / 2) * x) = (1 / 2) * Real.negMulLog x + ((1 / 2) * Real.log 2) * x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · dsimp [Real.negMulLog]
    rw [Real.log_mul (by norm_num) hx_pos.ne',
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring

/-- **Exact discrete Shannon entropy of the unknown-sign $(\theta_0, E)$ mixture** when the two
velocity signs occupy distinct velocity bins (SM Eq. (28), first equality). -/
theorem discreteShannonEntropy_ringUnknownSignBinnedProb
    (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) (K : ℕ) [NeZero K] :
    discreteShannonEntropy (ringUnknownSignBinnedProb θ₀ ω₀ T K) =
      Real.log 2 + (1 / 2) *
        (discreteShannonEntropy (ringBinnedAngularProb θ₀ ω₀ T K) +
         discreteShannonEntropy (ringBackwardBinnedAngularProb θ₀ ω₀ T K)) := by
  rw [discreteShannonEntropy_def, Fintype.sum_sum_type]
  dsimp [ringUnknownSignBinnedProb]
  simp_rw [fun j ↦ negMulLog_half_mul (ringBinnedAngularProb_nonneg θ₀ ω₀ T K j),
    fun j ↦ negMulLog_half_mul (ringBackwardBinnedAngularProb_nonneg θ₀ ω₀ T K j),
    Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_ringBinnedAngularProb_eq_one θ₀ hω hT K,
    sum_ringBackwardBinnedAngularProb_eq_one θ₀ hω hT K,
    ← discreteShannonEntropy_def]
  ring

/-- **Finite-resolution regularization limit for the unknown-sign $(\theta_0, E)$ mixture**:
$S_{\Delta\theta, \Delta\omega}^{\mathrm{sign}}[\rho_T] + \log\Delta\theta \to
S_{\mathrm{known}}(n, r) + \log 2$ as $K \to \infty$ (SM Eq. (28) and Main Text Eq. (10)
with $\chi = \log 2$). -/
theorem tendsto_ringUnknownSignBinnedEntropy_add_log_binWidth
    (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    Tendsto (fun K : ℕ ↦
        discreteShannonEntropy (ringUnknownSignBinnedProb θ₀ ω₀ T K) +
          Real.log (2 * Real.pi / K))
      atTop
      (𝓝 (ringKnownEntropyFormula (ringLaps ω₀ T) (ringFract ω₀ T) + Real.log 2)) := by
  have hev : ∀ᶠ K : ℕ in atTop,
      discreteShannonEntropy (ringUnknownSignBinnedProb θ₀ ω₀ T K) + Real.log (2 * Real.pi / K) =
        Real.log 2 + (1 / 2) *
          ((discreteShannonEntropy (ringBinnedAngularProb θ₀ ω₀ T K) + Real.log (2 * Real.pi / K)) +
           (discreteShannonEntropy (ringBackwardBinnedAngularProb θ₀ ω₀ T K) +
             Real.log (2 * Real.pi / K))) := by
    filter_upwards [Ici_mem_atTop 1] with K hK1
    simp only [mem_Ici] at hK1
    have : NeZero K := ⟨by omega⟩
    rw [discreteShannonEntropy_ringUnknownSignBinnedProb θ₀ hω hT K]; ring
  rw [tendsto_congr' hev,
    show ringKnownEntropyFormula (ringLaps ω₀ T) (ringFract ω₀ T) + Real.log 2 =
      Real.log 2 + (1 / 2) * (ringRegEntropy θ₀ ω₀ T + ringRegEntropy θ₀ ω₀ T) by
      rw [ringRegEntropy_eq θ₀ hω hT]; ring]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    ((tendsto_ringBinnedEntropy_add_log_binWidth θ₀ hω hT).add
     (tendsto_ringBackwardBinnedEntropy_add_log_binWidth θ₀ hω hT)))

end FiniteResolutionRingEntropy

section RingStationaryKL

/-- Kullback–Leibler divergence (generalization gap) $D_{\mathrm{KL}}(\rho_T \Vert
\rho_{\mathrm{st}}) = \int_{\mathbb{T}_{2\pi}} \rho_T(\theta)\log(2\pi\rho_T(\theta))\,d\theta$
between the finite-horizon ring density and the uniform stationary density $(2\pi)^{-1}$
(SM Eq. (23)). -/
@[expose] noncomputable def ringStationaryKL (θ₀ : RingAngle) (ω₀ T : ℝ) : ℝ :=
  ∫ θ : RingAngle,
    ringAngularDensity θ₀ ω₀ T θ * Real.log (2 * Real.pi * ringAngularDensity θ₀ ω₀ T θ)

/-- Definitional unfolding of `ringStationaryKL`. -/
lemma ringStationaryKL_def (θ₀ : RingAngle) (ω₀ T : ℝ) :
    ringStationaryKL θ₀ ω₀ T =
      ∫ θ : RingAngle,
        ringAngularDensity θ₀ ω₀ T θ * Real.log (2 * Real.pi * ringAngularDensity θ₀ ω₀ T θ) :=
  rfl

/-- **Relation between the stationary KL generalization gap and regularized ring entropy**:
$D_{\mathrm{KL}}(\rho_T \Vert \rho_{\mathrm{st}}) = \log(2\pi) - S[\rho_T]$ (SM Eq. (23)). -/
theorem ringStationaryKL_eq (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    ringStationaryKL θ₀ ω₀ T = Real.log (2 * Real.pi) - ringRegEntropy θ₀ ω₀ T := by
  have hint1 : Integrable (fun θ : RingAngle ↦
      ringAngularDensity θ₀ ω₀ T θ * Real.log (2 * Real.pi)) :=
    (integrable_ringAngularDensity θ₀ hω hT).mul_const _
  have hint2 := integrable_negMulLog_ringAngularDensity θ₀ hω hT
  have hpt : (fun θ : RingAngle ↦
      ringAngularDensity θ₀ ω₀ T θ * Real.log (2 * Real.pi * ringAngularDensity θ₀ ω₀ T θ)) =
      fun θ ↦ ringAngularDensity θ₀ ω₀ T θ * Real.log (2 * Real.pi) -
        Real.negMulLog (ringAngularDensity θ₀ ω₀ T θ) := by
    ext θ
    rcases eq_or_lt_of_le (ringAngularDensity_nonneg θ₀ ω₀ T θ) with h0 | hpos
    · simp [← h0]
    · dsimp [Real.negMulLog]
      rw [Real.log_mul Real.two_pi_pos.ne' hpos.ne']
      ring
  rw [ringStationaryKL_def, ringRegEntropy_def, hpt, integral_sub hint1 hint2,
    integral_mul_const, integral_ringAngularDensity_eq_one θ₀ hω hT, one_mul]

/-- **Closed-form weight expression for the stationary KL generalization gap**:
$D_{\mathrm{KL}}(\rho_T \Vert \rho_{\mathrm{st}}) = r\frac{n+1}{n+r}\log\frac{n+1}{n+r} +
(1 - r)\frac{n}{n+r}\log\frac{n}{n+r}$ (SM Eq. (23)). -/
theorem ringStationaryKL_eq_weights (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    ringStationaryKL θ₀ ω₀ T =
      ringFract ω₀ T * (((ringLaps ω₀ T : ℝ) + 1) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) *
        Real.log (((ringLaps ω₀ T : ℝ) + 1) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) +
      (1 - ringFract ω₀ T) * ((ringLaps ω₀ T : ℝ) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) *
        Real.log ((ringLaps ω₀ T : ℝ) / ((ringLaps ω₀ T : ℝ) + ringFract ω₀ T)) := by
  rw [ringStationaryKL_eq θ₀ hω hT, ringRegEntropy_eq θ₀ hω hT, ringKnownEntropyFormula_def]
  ring

private lemma sub_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h hx_pos.le
    have hsimp : x * (x⁻¹ - 1) = 1 - x := by field_simp [hx_pos.ne']
    linarith

private lemma sub_one_lt_mul_log {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : x - 1 < x * Real.log x := by
  have hexp : x⁻¹ < Real.exp (x⁻¹ - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_lt_exp (sub_ne_zero.mpr (inv_ne_one.mpr hx1))
  have hlog := Real.log_lt_log (inv_pos.mpr hx) hexp
  rw [Real.log_exp, Real.log_inv] at hlog
  have hmul := (mul_lt_mul_iff_of_pos_left hx).mpr hlog
  have hsimp : x * (x⁻¹ - 1) = 1 - x := by field_simp [hx.ne']
  linarith

/-- **Non-negativity of the stationary KL generalization gap**:
$D_{\mathrm{KL}}(\rho_T \Vert \rho_{\mathrm{st}}) \ge 0$ (SM Eq. (23)). -/
theorem ringStationaryKL_nonneg (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    0 ≤ ringStationaryKL θ₀ ω₀ T := by
  rw [ringStationaryKL_eq_weights θ₀ hω hT]
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T; set L := (n : ℝ) + r
  set a := ((n : ℝ) + 1) / L; set b := (n : ℝ) / L
  have hr0 : 0 ≤ r := ringFract_nonneg ω₀ T
  have hr1 : r ≤ 1 := (ringFract_lt_one ω₀ T).le
  have hL : 0 < L := ringLaps_add_fract_pos hω hT
  have ha0 : 0 ≤ a := div_nonneg (by positivity) hL.le
  have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg n) hL.le
  have h1 : r * (a - 1) ≤ r * a * Real.log a := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sub_one_le_mul_log ha0) hr0
  have h2 : (1 - r) * (b - 1) ≤ (1 - r) * b * Real.log b := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sub_one_le_mul_log hb0) (sub_nonneg.mpr hr1)
  have hnorm : r * a + (1 - r) * b = 1 := by
    dsimp [a, b, L]; have hne : (n : ℝ) + r ≠ 0 := hL.ne'; field_simp [hne]; ring
  linarith

/-- **Vanishing characterization of the stationary KL generalization gap**:
$D_{\mathrm{KL}}(\rho_T \Vert \rho_{\mathrm{st}}) = 0$ if and only if $r = \{T / \tau\} = 0$
(SM §3 below Eq. (23)). -/
theorem ringStationaryKL_eq_zero_iff (θ₀ : RingAngle) {ω₀ T : ℝ} (hω : 0 < ω₀) (hT : 0 < T) :
    ringStationaryKL θ₀ ω₀ T = 0 ↔ ringFract ω₀ T = 0 := by
  rw [ringStationaryKL_eq_weights θ₀ hω hT]
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T; set L := (n : ℝ) + r
  set a := ((n : ℝ) + 1) / L; set b := (n : ℝ) / L
  have hr0 : 0 ≤ r := ringFract_nonneg ω₀ T
  have hr1 : r < 1 := ringFract_lt_one ω₀ T
  have hL : 0 < L := ringLaps_add_fract_pos hω hT
  refine ⟨fun heq ↦ ?_, fun hr_zero ↦ ?_⟩
  · by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne)
    have ha_pos : 0 < a := div_pos (by positivity) hL
    have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg n) hL.le
    have ha_ne1 : a ≠ 1 := by
      intro ha1; dsimp [a, L] at ha1; rw [div_eq_one_iff_eq hL.ne'] at ha1; linarith
    have h1 : r * (a - 1) < r * a * Real.log a := by
      rw [mul_assoc]
      exact (mul_lt_mul_iff_of_pos_left hr_pos).mpr (sub_one_lt_mul_log ha_pos ha_ne1)
    have h2 : (1 - r) * (b - 1) ≤ (1 - r) * b * Real.log b := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sub_one_le_mul_log hb0) (sub_nonneg.mpr hr1.le)
    have hnorm : r * a + (1 - r) * b = 1 := by
      dsimp [a, b, L]; have hne : (n : ℝ) + r ≠ 0 := hL.ne'; field_simp [hne]; ring
    linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp [L] at hL; linarith
    have hb1 : b = 1 := by dsimp [b, L]; rw [hr_zero, add_zero, div_self hn_pos.ne']
    rw [hr_zero, hb1]; simp

private lemma abs_le_of_mem_Icc_min_max {s t : ℝ} (hs : s ∈ Icc (min 0 t) (max 0 t)) :
    |s| ≤ |t| := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [min_eq_right ht0.le, max_eq_left ht0.le] at hs
    rw [abs_le, abs_of_neg ht0]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · simp only [min_self, max_self, Icc_self, mem_singleton_iff] at hs; subst hs; simp
  · rw [min_eq_left ht0.le, max_eq_right ht0.le] at hs
    rw [abs_le, abs_of_pos ht0]; exact ⟨by linarith [hs.1], hs.2⟩

private lemma abs_one_add_mul_log_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have hu_bounds : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t
  have hg_deriv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt g ((1 + t)⁻¹ - 1) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using hd1.log h1t
    exact hd2.sub (hasDerivAt_id t)
  have hg_bound : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |g t| ≤ 2 * |t| ^ 2 := by
    intro t ht
    have hsub : Icc (min 0 t) (max 0 t) ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun s hs ↦
      ⟨by rcases min_le_iff.mp hs.1 with h0 | ht1 <;> linarith [ht.1],
       by rcases le_max_iff.mp hs.2 with h0 | ht2 <;> linarith [ht.2]⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun s ↦ (1 + s)⁻¹ - 1) (C := 2 * |t|)
      (fun s hs ↦ (hg_deriv s (hsub hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have h1s : (1 / 2 : ℝ) ≤ 1 + s := by linarith [(hsub hs).1]
        have hs_le : |s| ≤ |t| := abs_le_of_mem_Icc_min_max hs
        rw [Real.norm_eq_abs, show (1 + s)⁻¹ - 1 = (-s) / (1 + s) by
          field_simp [(show 1 + s ≠ 0 by linarith)]; ring,
          abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + s)]
        calc |s| / (1 + s) ≤ |s| / (1 / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg s) (by norm_num) h1s
          _ = 2 * |s| := by ring
          _ ≤ 2 * |t| := by linarith)
      (convex_Icc _ _) ⟨min_le_left 0 t, le_max_left 0 t⟩ ⟨min_le_right 0 t, le_max_right 0 t⟩
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |g t| ≤ 2 * |t| * |t| := hmvt
      _ = 2 * |t| ^ 2 := by ring
  let f : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - (t + t ^ 2 / 2)
  have hf_deriv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt f (g t) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using hd1.log h1t
    have hd3 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact (hasDerivAt_id t).add hp
    change HasDerivAt (fun s ↦ (1 + s) * Real.log (1 + s) - (s + s ^ 2 / 2)) (g t) t
    convert (hd1.mul hd2).sub hd3 using 1
    dsimp [g]; field_simp [h1t]; ring
  have hsub_u : Icc (min 0 u) (max 0 u) ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun s hs ↦
    ⟨by rcases min_le_iff.mp hs.1 with h0 | hu1 <;> linarith [hu_bounds.1],
     by rcases le_max_iff.mp hs.2 with h0 | hu2 <;> linarith [hu_bounds.2]⟩
  have hmvt_f := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := 2 * |u| ^ 2)
    (fun s hs ↦ (hf_deriv s (hsub_u hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      have hs_le : |s| ≤ |u| := abs_le_of_mem_Icc_min_max hs
      rw [Real.norm_eq_abs]
      calc |g s| ≤ 2 * |s| ^ 2 := hg_bound s (hsub_u hs)
        _ ≤ 2 * |u| ^ 2 := by nlinarith [abs_nonneg s, abs_nonneg u])
    (convex_Icc _ _) ⟨min_le_left 0 u, le_max_left 0 u⟩ ⟨min_le_right 0 u, le_max_right 0 u⟩
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt_f
  calc |f u| ≤ 2 * |u| ^ 2 * |u| := hmvt_f
    _ = 2 * |u| ^ 3 := by ring

/-- **Asymptotic $O(n^{-2})$ envelope for the stationary KL generalization gap** (SM Eq. (24)):
there exists $C > 0$ such that for all $n \ge 1$ and $r \in [0, 1)$,
$\left|r\frac{n+1}{n+r}\log\frac{n+1}{n+r} + (1 - r)\frac{n}{n+r}\log\frac{n}{n+r} -
\frac{r(1 - r)}{2(n + r)^2}\right| \le \frac{C}{n^3}$. -/
theorem ringStationaryKL_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ r ∈ Ico (0 : ℝ) 1,
      |r * (((n : ℝ) + 1) / ((n : ℝ) + r)) * Real.log (((n : ℝ) + 1) / ((n : ℝ) + r)) +
        (1 - r) * ((n : ℝ) / ((n : ℝ) + r)) * Real.log ((n : ℝ) / ((n : ℝ) + r)) -
        r * (1 - r) / (2 * ((n : ℝ) + r) ^ 2)| ≤ C / (n : ℝ) ^ 3 := by
  refine ⟨4, by norm_num, fun n hn r ⟨hr0, hr1⟩ ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1; simp only [Nat.cast_one, one_pow, div_one]
    have ha_ge : 1 ≤ ((1 : ℝ) + 1) / (1 + r) := by rw [one_le_div (by linarith)]; linarith
    have ha_le : ((1 : ℝ) + 1) / (1 + r) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hb_ge : 1 / 2 ≤ (1 : ℝ) / (1 + r) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hb_le : (1 : ℝ) / (1 + r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_log (by norm_num) hexp).trans (by rw [Real.log_exp])
    have hloga : |Real.log (((1 : ℝ) + 1) / (1 + r))| ≤ 1 := by
      rw [abs_of_nonneg (Real.log_nonneg ha_ge)]
      exact (Real.log_le_log (by linarith) ha_le).trans hlog2
    have hlogb : |Real.log ((1 : ℝ) / (1 + r))| ≤ 1 := by
      rw [abs_of_nonpos (Real.log_nonpos (by linarith) hb_le), ← Real.log_inv]
      have hinv_le : ((1 : ℝ) / (1 + r))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact (Real.log_le_log (inv_pos.mpr (by linarith)) hinv_le).trans hlog2
    have hprod_a : r * (((1 : ℝ) + 1) / (1 + r)) ≤ 2 := by nlinarith
    have hprod_b : (1 - r) * ((1 : ℝ) / (1 + r)) ≤ 1 := by nlinarith
    have ht1 : |r * (((1 : ℝ) + 1) / (1 + r)) * Real.log (((1 : ℝ) + 1) / (1 + r))| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (Real.log (((1 : ℝ) + 1) / (1 + r)))]
    have ht2 : |(1 - r) * ((1 : ℝ) / (1 + r)) * Real.log ((1 : ℝ) / (1 + r))| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (Real.log ((1 : ℝ) / (1 + r)))]
    have ht3 : |r * (1 - r) / (2 * (1 + r) ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hr0 (by linarith)) (by positivity)),
        div_le_one (by positivity)]; nlinarith
    set t1 := r * (((1 : ℝ) + 1) / (1 + r)) * Real.log (((1 : ℝ) + 1) / (1 + r))
    set t2 := (1 - r) * ((1 : ℝ) / (1 + r)) * Real.log ((1 : ℝ) / (1 + r))
    set t3 := r * (1 - r) / (2 * (1 + r) ^ 2)
    have htri1 := abs_sub (t1 + t2) t3; have htri2 := abs_add_le t1 t2
    linarith [htri1, htri2, ht1, ht2, ht3]
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    set x : ℝ := (n : ℝ) + r
    have hx_ge2 : 2 ≤ x := by dsimp [x]; linarith
    have hx_pos : 0 < x := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    set u₁ : ℝ := (1 - r) / x; set u₂ : ℝ := -r / x
    have ha_eq : ((n : ℝ) + 1) / x = 1 + u₁ := by dsimp [u₁, x]; field_simp [hx_pos.ne']; ring
    have hb_eq : (n : ℝ) / x = 1 + u₂ := by dsimp [u₂, x]; field_simp [hx_pos.ne']; ring
    have hu₁_abs : |u₁| ≤ 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) hx_pos.le), div_le_iff₀ hx_pos]; linarith
    have hu₂_abs : |u₂| ≤ 1 / 2 := by
      dsimp [u₂]; rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hr0 hx_pos.le),
        div_le_iff₀ hx_pos]; linarith
    have hquad_cancel : r * (u₁ + u₁ ^ 2 / 2) + (1 - r) * (u₂ + u₂ ^ 2 / 2) =
        r * (1 - r) / (2 * x ^ 2) := by dsimp [u₁, u₂]; field_simp [hx_pos.ne']; ring
    have hdecomp : r * (((n : ℝ) + 1) / x) * Real.log (((n : ℝ) + 1) / x) +
        (1 - r) * ((n : ℝ) / x) * Real.log ((n : ℝ) / x) -
        r * (1 - r) / (2 * x ^ 2) =
        r * ((1 + u₁) * Real.log (1 + u₁) - (u₁ + u₁ ^ 2 / 2)) +
        (1 - r) * ((1 + u₂) * Real.log (1 + u₂) - (u₂ + u₂ ^ 2 / 2)) := by
      rw [ha_eq, hb_eq, ← hquad_cancel]; ring
    have hinv_le : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → (c / x) ^ 3 ≤ (1 / (n : ℝ)) ^ 3 := fun c hc0 hc1 ↦ by
      have hle : c / x ≤ 1 / (n : ℝ) :=
        (div_le_div_of_nonneg_right hc1 hx_pos.le).trans
          (div_le_div_of_nonneg_left zero_le_one hn_pos (by dsimp [x]; linarith))
      gcongr
    have hu₁_cub : |u₁| ^ 3 ≤ (1 / (n : ℝ)) ^ 3 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) hx_pos.le)]
      exact hinv_le (1 - r) (by linarith) (by linarith)
    have hu₂_cub : |u₂| ^ 3 ≤ (1 / (n : ℝ)) ^ 3 := by
      dsimp [u₂]; rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hr0 hx_pos.le)]
      exact hinv_le r hr0 hr1.le
    change |r * (((n : ℝ) + 1) / x) * Real.log (((n : ℝ) + 1) / x) +
      (1 - r) * ((n : ℝ) / x) * Real.log ((n : ℝ) / x) -
      r * (1 - r) / (2 * x ^ 2)| ≤ 4 / (n : ℝ) ^ 3
    rw [hdecomp]
    set q₁ := (1 + u₁) * Real.log (1 + u₁) - (u₁ + u₁ ^ 2 / 2)
    set q₂ := (1 + u₂) * Real.log (1 + u₂) - (u₂ + u₂ ^ 2 / 2)
    calc |r * q₁ + (1 - r) * q₂|
        ≤ |r * q₁| + |(1 - r) * q₂| := abs_add_le _ _
      _ = r * |q₁| + (1 - r) * |q₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (sub_nonneg.mpr hr1.le)]
      _ ≤ r * (2 * |u₁| ^ 3) + (1 - r) * (2 * |u₂| ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_one_add_mul_log_sub_quad_le hu₁_abs) hr0)
            (mul_le_mul_of_nonneg_left (abs_one_add_mul_log_sub_quad_le hu₂_abs) (by linarith))
      _ ≤ r * (2 * (1 / (n : ℝ)) ^ 3) + (1 - r) * (2 * (1 / (n : ℝ)) ^ 3) := by gcongr
      _ = 2 / (n : ℝ) ^ 3 := by ring
      _ ≤ 4 / (n : ℝ) ^ 3 := by gcongr; norm_num

private lemma mul_log_le_mul_sub_one {x : ℝ} (hx : 0 ≤ x) : x * Real.log x ≤ x * (x - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx_pos) hx_pos.le

/-- **Relaxation of the stationary KL generalization gap**: for fixed $\omega_0 > 0$,
$D_{\mathrm{KL}}(\rho_T \Vert \rho_{\mathrm{st}}) \to 0$ as $T \to \infty$ (SM Eq. (24)). -/
theorem tendsto_ringStationaryKL_zero (θ₀ : RingAngle) {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun T : ℝ ↦ ringStationaryKL θ₀ ω₀ T) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ (ringPeriod ω₀ / T) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id (a := ringPeriod ω₀)).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_of_mem (Ioi_mem_atTop 0) fun T hT ↦ ringStationaryKL_nonneg θ₀ hω hT)
    (eventually_of_mem (Ioi_mem_atTop 0) fun T hT ↦ ?_)
  rw [ringStationaryKL_eq_weights θ₀ hω hT]
  set n := ringLaps ω₀ T; set r := ringFract ω₀ T; set L := (n : ℝ) + r
  set a := ((n : ℝ) + 1) / L; set b := (n : ℝ) / L
  have hr0 : 0 ≤ r := ringFract_nonneg ω₀ T
  have hr1 : r ≤ 1 := (ringFract_lt_one ω₀ T).le
  have hL : 0 < L := ringLaps_add_fract_pos hω hT
  have ha0 : 0 ≤ a := div_nonneg (by positivity) hL.le
  have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg n) hL.le
  have hL_eq : L = T / ringPeriod ω₀ :=
    eq_div_of_mul_eq (ringPeriod_pos hω).ne' (ringHorizon_eq_laps_add_fract hω hT.le).symm
  have hquad : r * (a * (a - 1)) + (1 - r) * (b * (b - 1)) = r * (1 - r) / L ^ 2 := by
    dsimp [a, b]; have hne : L ≠ 0 := hL.ne'; field_simp [hne]; dsimp [L]; ring
  calc r * a * Real.log a + (1 - r) * b * Real.log b
      = r * (a * Real.log a) + (1 - r) * (b * Real.log b) := by ring
    _ ≤ r * (a * (a - 1)) + (1 - r) * (b * (b - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_log_le_mul_sub_one ha0) hr0)
          (mul_le_mul_of_nonneg_left (mul_log_le_mul_sub_one hb0) (sub_nonneg.mpr hr1))
    _ = r * (1 - r) / L ^ 2 := hquad
    _ ≤ 1 / L ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg L)
    _ = (ringPeriod ω₀ / T) ^ 2 := by
        rw [hL_eq]; field_simp [(ringPeriod_pos hω).ne', hT.ne']

/-- **Convergence of regularized ring entropy to its stationary plateau**: for fixed $\omega_0 > 0$,
$S[\rho_T] \to \log(2\pi)$ as $T \to \infty$ (SM Eq. (20)). -/
theorem tendsto_ringRegEntropy (θ₀ : RingAngle) {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun T : ℝ ↦ ringRegEntropy θ₀ ω₀ T) atTop (𝓝 (Real.log (2 * Real.pi))) := by
  have hev : ∀ᶠ T : ℝ in atTop,
      ringRegEntropy θ₀ ω₀ T = Real.log (2 * Real.pi) - ringStationaryKL θ₀ ω₀ T := by
    filter_upwards [Ioi_mem_atTop 0] with T hT
    rw [ringStationaryKL_eq θ₀ hω hT]; ring
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub (tendsto_ringStationaryKL_zero θ₀ hω)

end RingStationaryKL

end Papers.arxiv_2608_30871
