module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_00291.ChannelTransport
public import Papers.arxiv_2610_00291.DirectBinary
public import Papers.arxiv_2610_00291.EntropyCalculus

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Physical Writing under a Finite Rate Cap and Thermodynamic Cost Bounds

Formalization of Section 7 and Section 10.3 of *When Information Is Not
Enough: Accuracy-Constrained Thermodynamic Costs of Binary Classification* (`arXiv:2610.00291v1`).

## Main declarations

- **Admissible protocols**: `IsAdmissibleProtocol`,
  `isEncoder_terminalTraj`, `localDetailedBalanceEnergy`,
  `rate_ratio_eq_exp_neg_localDetailedBalanceEnergy`.
- **Fluxes, entropy production, mobility & infima**: `fwdFlux`, `bwdFlux`, `netFlux`,
  `sectorEPDensity`, `sectorMobility`, `epRate`, `mobilityRate`, `totalEP`, `totalMobility`,
  `taskMinEP`, `infoMinEP`, `endpointMinEP`.
- **Discrete transport lower bound (Eq. (44))**: `discrete_transport_bound`
  ($\Sigma \mathcal{M} \ge q^2$ and $\Sigma \ge q^2 / \mathsf{B}$ when
  $\mathcal{M} \le \mathsf{B}$).
- **Theorem 5**: `regTraj`, `regRho`, `regRateMinus`, `regRatePlus`,
  and `explicit_finite_cap_protocol`
  ($\Sigma = q^2 / \mathsf{B} + \frac{q}{\tau \Lambda} \ln(1 + c)$).
- **Corollary 7 & numerical certificate**: `direct_finite_cap_physical_gap`
  and `direct_finite_cap_certificate_quarter`
  ($\varepsilon = 0.25, \tau = \mathsf{B} = 1, \Lambda = 30$).
- **Section 10.3 heat & mutual information identity**: `condMemoryEntropy`, `memoryEntropy`,
  `dataMemoryMI`, `targetMI_le_dataMemoryMI`, `entropy_production_heat_identity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Interval
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_00291

section AdmissibleProtocols

variable {D : Type*}

/-- Admissible physical memory-writing protocol over duration `τ > 0` with uniform rate cap
`Λ > 0`, conditional trajectories `x d t = \mathbb{P}(M_t = 1 \mid D = d)`, and measurable rates
`rPlus d t, rMinus d t ∈ [0, Λ]` solving the sectorwise integral master equation from `x d 0 = 0`.
-/
def IsAdmissibleProtocol (τ Λ : ℝ) (x rPlus rMinus : D → ℝ → ℝ) : Prop :=
  0 < τ ∧ 0 < Λ ∧ ∀ d : D,
    x d 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ x d t ∧ x d t ≤ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ rPlus d t ∧ rPlus d t ≤ Λ) ∧
    (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ rMinus d t ∧ rMinus d t ≤ Λ) ∧
    AEMeasurable (rPlus d) (volume.restrict (Ioc (0 : ℝ) τ)) ∧
    AEMeasurable (rMinus d) (volume.restrict (Ioc (0 : ℝ) τ)) ∧
    IntervalIntegrable (fun t ↦ (1 - x d t) * rPlus d t - x d t * rMinus d t) volume 0 τ ∧
    ∀ t ∈ Icc (0 : ℝ) τ,
      x d t = ∫ s in (0 : ℝ)..t, ((1 - x d s) * rPlus d s - x d s * rMinus d s)

/-- Definitional expansion of `IsAdmissibleProtocol`. -/
lemma isAdmissibleProtocol_def (τ Λ : ℝ) (x rPlus rMinus : D → ℝ → ℝ) :
    IsAdmissibleProtocol τ Λ x rPlus rMinus =
      (0 < τ ∧ 0 < Λ ∧ ∀ d : D,
        x d 0 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ x d t ∧ x d t ≤ 1) ∧
        (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ rPlus d t ∧ rPlus d t ≤ Λ) ∧
        (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ rMinus d t ∧ rMinus d t ≤ Λ) ∧
        AEMeasurable (rPlus d) (volume.restrict (Ioc (0 : ℝ) τ)) ∧
        AEMeasurable (rMinus d) (volume.restrict (Ioc (0 : ℝ) τ)) ∧
        IntervalIntegrable (fun t ↦ (1 - x d t) * rPlus d t - x d t * rMinus d t) volume 0 τ ∧
        ∀ t ∈ Icc (0 : ℝ) τ,
          x d t = ∫ s in (0 : ℝ)..t, ((1 - x d s) * rPlus d s - x d s * rMinus d s)) := by rfl

section Projections

variable {τ Λ : ℝ} {x rPlus rMinus : D → ℝ → ℝ}

lemma IsAdmissibleProtocol.duration_pos (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) : 0 < τ := h.1
lemma IsAdmissibleProtocol.traj_nonneg (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : 0 ≤ x d t := ((h.2.2 d).2.1 t ht).1
lemma IsAdmissibleProtocol.traj_le_one (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : x d t ≤ 1 := ((h.2.2 d).2.1 t ht).2
lemma IsAdmissibleProtocol.ratePlus_nonneg (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : 0 ≤ rPlus d t := ((h.2.2 d).2.2.1 t ht).1
lemma IsAdmissibleProtocol.ratePlus_le (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : rPlus d t ≤ Λ := ((h.2.2 d).2.2.1 t ht).2
lemma IsAdmissibleProtocol.rateMinus_nonneg (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : 0 ≤ rMinus d t := ((h.2.2 d).2.2.2.1 t ht).1
lemma IsAdmissibleProtocol.rateMinus_le (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : rMinus d t ≤ Λ := ((h.2.2 d).2.2.2.1 t ht).2
lemma IsAdmissibleProtocol.aemeasurable_ratePlus (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    (d : D) : AEMeasurable (rPlus d) (volume.restrict (Ioc (0 : ℝ) τ)) := (h.2.2 d).2.2.2.2.1
lemma IsAdmissibleProtocol.aemeasurable_rateMinus (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    (d : D) : AEMeasurable (rMinus d) (volume.restrict (Ioc (0 : ℝ) τ)) := (h.2.2 d).2.2.2.2.2.1
lemma IsAdmissibleProtocol.intervalIntegrable_rhs (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    (d : D) :
    IntervalIntegrable (fun t ↦ (1 - x d t) * rPlus d t - x d t * rMinus d t) volume 0 τ :=
  (h.2.2 d).2.2.2.2.2.2.1
lemma IsAdmissibleProtocol.master_eq (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    x d t = ∫ s in (0 : ℝ)..t, ((1 - x d s) * rPlus d s - x d s * rMinus d s) :=
  (h.2.2 d).2.2.2.2.2.2.2 t ht

/-- On `[0, τ]`, each conditional probability trajectory `x d` is continuous. -/
theorem IsAdmissibleProtocol.continuousOn_traj (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    (d : D) : ContinuousOn (x d) (Icc (0 : ℝ) τ) := by
  have hu : uIcc (0 : ℝ) τ = Icc (0 : ℝ) τ := uIcc_of_le h.duration_pos.le
  have hint : IntegrableOn (fun t ↦ (1 - x d t) * rPlus d t - x d t * rMinus d t) (uIcc 0 τ) := by
    rw [hu]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le h.duration_pos.le).mp
      (h.intervalIntegrable_rhs d)
  rw [← hu]
  exact (intervalIntegral.continuousOn_primitive_interval hint).congr fun t ht ↦
    h.master_eq d (hu ▸ ht)

/-- Terminal write probabilities `d ↦ x d τ` of an admissible protocol define a valid encoder. -/
theorem isEncoder_terminalTraj (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) :
    IsEncoder (fun d ↦ x d τ) := by
  rw [isEncoder_iff]
  exact fun d ↦
    ⟨h.traj_nonneg d ⟨h.duration_pos.le, le_rfl⟩, h.traj_le_one d ⟨h.duration_pos.le, le_rfl⟩⟩

end Projections

/-- Instantaneous local detailed balance energy difference
$E_{d,1}(t) - E_{d,0}(t) = -T \ln(r_d^+(t) / r_d^-(t))$ (in units $k_{\mathrm{B}} = 1$). -/
def localDetailedBalanceEnergy (T : ℝ) (rPlus rMinus : D → ℝ → ℝ) (d : D) (t : ℝ) : ℝ :=
  -T * Real.log (rPlus d t / rMinus d t)

/-- Definitional expansion of `localDetailedBalanceEnergy`. -/
lemma localDetailedBalanceEnergy_def (T : ℝ) (rPlus rMinus : D → ℝ → ℝ) (d : D) (t : ℝ) :
    localDetailedBalanceEnergy T rPlus rMinus d t = -T * Real.log (rPlus d t / rMinus d t) := by rfl

/-- On an active edge (`0 < rPlus d t` and `0 < rMinus d t`) at temperature `T > 0`,
`localDetailedBalanceEnergy` satisfies $r_d^+(t) / r_d^-(t) = \exp(-\Delta E_d(t) / T)$. -/
theorem rate_ratio_eq_exp_neg_localDetailedBalanceEnergy {T : ℝ}
    {rPlus rMinus : D → ℝ → ℝ} {d : D} {t : ℝ}
    (hT : 0 < T) (hp : 0 < rPlus d t) (hm : 0 < rMinus d t) :
    rPlus d t / rMinus d t = Real.exp (-(localDetailedBalanceEnergy T rPlus rMinus d t) / T) := by
  rw [localDetailedBalanceEnergy_def]
  have harg :
      -(-T * Real.log (rPlus d t / rMinus d t)) / T = Real.log (rPlus d t / rMinus d t) := by
    field_simp [hT.ne']
  rw [harg, Real.exp_log (div_pos hp hm)]

end AdmissibleProtocols

section FluxesAndProtocolInfima

variable {D : Type*}

/-- Joint forward probability flux $u_d(t) = w_d (1 - x_d(t)) r_d^+(t)$. -/
def fwdFlux (W : DiscreteChannel Bool D) (x rPlus : D → ℝ → ℝ) (d : D) (t : ℝ) : ℝ :=
  obsWeight W d * (1 - x d t) * rPlus d t
lemma fwdFlux_def (W : DiscreteChannel Bool D) (x rPlus : D → ℝ → ℝ) (d : D) (t : ℝ) :
    fwdFlux W x rPlus d t = obsWeight W d * (1 - x d t) * rPlus d t := by rfl

/-- Joint backward probability flux $v_d(t) = w_d x_d(t) r_d^-(t)$. -/
def bwdFlux (W : DiscreteChannel Bool D) (x rMinus : D → ℝ → ℝ) (d : D) (t : ℝ) : ℝ :=
  obsWeight W d * x d t * rMinus d t
lemma bwdFlux_def (W : DiscreteChannel Bool D) (x rMinus : D → ℝ → ℝ) (d : D) (t : ℝ) :
    bwdFlux W x rMinus d t = obsWeight W d * x d t * rMinus d t := by rfl

/-- Net probability flux $J_d(t) = u_d(t) - v_d(t)$ in sector `d`. -/
def netFlux (W : DiscreteChannel Bool D) (x rPlus rMinus : D → ℝ → ℝ) (d : D) (t : ℝ) : ℝ :=
  fwdFlux W x rPlus d t - bwdFlux W x rMinus d t
lemma netFlux_def (W : DiscreteChannel Bool D) (x rPlus rMinus : D → ℝ → ℝ) (d : D) (t : ℝ) :
    netFlux W x rPlus rMinus d t = fwdFlux W x rPlus d t - bwdFlux W x rMinus d t := by rfl

/-- `netFlux` equals `obsWeight W d` times the master-equation right-hand side. -/
theorem netFlux_eq_obsWeight_mul_rhs (W : DiscreteChannel Bool D) (x rPlus rMinus : D → ℝ → ℝ)
    (d : D) (t : ℝ) :
    netFlux W x rPlus rMinus d t =
      obsWeight W d * ((1 - x d t) * rPlus d t - x d t * rMinus d t) := by
  rw [netFlux_def, fwdFlux_def, bwdFlux_def]; ring

/-- Nonnegativity of `fwdFlux` on `[0, τ]` under an admissible protocol. -/
theorem fwdFlux_nonneg (W : DiscreteChannel Bool D) {τ Λ : ℝ} {x rPlus rMinus : D → ℝ → ℝ}
    (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    0 ≤ fwdFlux W x rPlus d t := by
  rw [fwdFlux_def]
  exact mul_nonneg (mul_nonneg (obsWeight_nonneg W d) (sub_nonneg.mpr (h.traj_le_one d ht)))
    (h.ratePlus_nonneg d ht)

/-- Nonnegativity of `bwdFlux` on `[0, τ]` under an admissible protocol. -/
theorem bwdFlux_nonneg (W : DiscreteChannel Bool D) {τ Λ : ℝ} {x rPlus rMinus : D → ℝ → ℝ}
    (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    0 ≤ bwdFlux W x rMinus d t := by
  rw [bwdFlux_def]
  exact mul_nonneg (mul_nonneg (obsWeight_nonneg W d) (h.traj_nonneg d ht))
    (h.rateMinus_nonneg d ht)

/-- Extended-real sector entropy-production density: `0` when `u = v`,
`(u - v) * log (u / v)` when `0 < u` and `0 < v`, and `⊤` when exactly one flux vanishes. -/
def sectorEPDensity (u v : ℝ) : ℝ≥0∞ :=
  if u = v then 0
  else if 0 < u ∧ 0 < v then ENNReal.ofReal ((u - v) * Real.log (u / v))
  else ⊤
lemma sectorEPDensity_def (u v : ℝ) :
    sectorEPDensity u v =
      if u = v then 0
      else if 0 < u ∧ 0 < v then ENNReal.ofReal ((u - v) * Real.log (u / v))
      else ⊤ := by rfl

@[simp, grind =]
theorem sectorEPDensity_self (u : ℝ) : sectorEPDensity u u = 0 := by simp [sectorEPDensity_def]

/-- Logarithmic-mean sector mobility: `u` when `u = v > 0`, `(u - v) / log (u / v)` when
`u ≠ v` and `u, v > 0`, and `0` otherwise. -/
def sectorMobility (u v : ℝ) : ℝ :=
  if u = v then (if 0 < u then u else 0)
  else if 0 < u ∧ 0 < v then (u - v) / Real.log (u / v)
  else 0
lemma sectorMobility_def (u v : ℝ) :
    sectorMobility u v =
      if u = v then (if 0 < u then u else 0)
      else if 0 < u ∧ 0 < v then (u - v) / Real.log (u / v)
      else 0 := by rfl

@[simp, grind =]
theorem sectorMobility_zero_left (v : ℝ) : sectorMobility 0 v = 0 := by
  rw [sectorMobility_def]; split_ifs <;> simp_all

@[simp, grind =]
theorem sectorMobility_zero_right (u : ℝ) : sectorMobility u 0 = 0 := by
  rw [sectorMobility_def]; split_ifs <;> simp_all

/-- Nonnegativity of `sectorMobility u v`. -/
theorem sectorMobility_nonneg (u v : ℝ) : 0 ≤ sectorMobility u v := by
  rw [sectorMobility_def]
  by_cases heq : u = v
  · simp only [heq, ↓reduceIte]; split_ifs <;> linarith
  · simp only [heq, ↓reduceIte]
    by_cases hpos : 0 < u ∧ 0 < v
    · simp only [hpos, and_self, ↓reduceIte]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · exact (div_pos_of_neg_of_neg (sub_neg.mpr hlt)
          (Real.log_neg (div_pos hpos.1 hpos.2) ((div_lt_one hpos.2).mpr hlt))).le
      · exact (div_pos (sub_pos.mpr hgt) (Real.log_pos ((one_lt_div hpos.2).mpr hgt))).le
    · simp [hpos]

/-- Symmetry of `sectorMobility` in its two flux arguments. -/
theorem sectorMobility_comm (u v : ℝ) : sectorMobility u v = sectorMobility v u := by
  rw [sectorMobility_def, sectorMobility_def]
  by_cases heq : u = v
  · rw [heq]
  · have hne : v ≠ u := Ne.symm heq
    simp only [heq, hne, ↓reduceIte]
    by_cases hpos : 0 < u ∧ 0 < v
    · simp only [hpos, and_self, ↓reduceIte]
      rw [← inv_div u v, Real.log_inv, div_neg, ← neg_div, neg_sub]
    · have hpos' : ¬(0 < v ∧ 0 < u) := fun h ↦ hpos ⟨h.2, h.1⟩
      simp [hpos, hpos']

/-- Logarithmic-mean upper bound: `sectorMobility u v ≤ max u v` for `0 ≤ u, 0 ≤ v`. -/
theorem sectorMobility_le_max {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    sectorMobility u v ≤ max u v := by
  suffices h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ a → sectorMobility a b ≤ a by
    rcases le_total v u with hvu | huv
    · exact (h u v hu hv hvu).trans (le_max_left u v)
    · rw [sectorMobility_comm]; exact (h v u hv hu huv).trans (le_max_right u v)
  intro a b ha hb hba
  rw [sectorMobility_def]
  by_cases heq : a = b
  · simp only [heq, ↓reduceIte]; split_ifs <;> linarith
  · simp only [heq, ↓reduceIte]
    by_cases hpos : 0 < a ∧ 0 < b
    · simp only [hpos, and_self, ↓reduceIte]
      have hlt : b < a := lt_of_le_of_ne hba (Ne.symm heq)
      have hlog_pos : 0 < Real.log (a / b) := Real.log_pos ((one_lt_div hpos.2).mpr hlt)
      have hlog_ge : (a - b) / a ≤ Real.log (a / b) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos.1 hpos.2)
        rw [inv_div] at h1
        have hid : 1 - b / a = (a - b) / a := by field_simp [hpos.1.ne']
        rwa [hid] at h1
      rw [div_le_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hpos.1.le
      rwa [mul_div_cancel₀ _ hpos.1.ne'] at hmul
    · simp [hpos, ha]

/-- Transport Cauchy-Schwarz inequality on positive fluxes:
`(u - v) ^ 2 ≤ sectorMobility u v * ((u - v) * Real.log (u / v))`. -/
theorem sq_sub_le_sectorMobility_mul_mul_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u - v) ^ 2 ≤ sectorMobility u v * ((u - v) * Real.log (u / v)) := by
  rw [sectorMobility_def]
  by_cases heq : u = v
  · rw [heq]; simp
  · simp only [heq, ↓reduceIte, hu, hv, and_self]
    have hlog_ne : Real.log (u / v) ≠ 0 := by
      intro h0
      have h1 : u / v = 1 := by rw [← Real.exp_log (div_pos hu hv), h0, Real.exp_zero]
      exact heq ((div_eq_one_iff_eq hv.ne').mp h1)
    have hcancel : (u - v) / Real.log (u / v) * ((u - v) * Real.log (u / v)) = (u - v) ^ 2 := by
      field_simp [hlog_ne]
    exact hcancel.ge

/-- Borel measurability of `sectorEPDensity` on `ℝ × ℝ`. -/
theorem measurable_sectorEPDensity :
    Measurable (fun p : ℝ × ℝ ↦ sectorEPDensity p.1 p.2) := by
  have heq_set : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpos_set : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).measurableSet
  have hlog : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((p.1 - p.2) * Real.log (p.1 / p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.sub measurable_snd).mul
        (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
  exact Measurable.ite heq_set measurable_const (Measurable.ite hpos_set hlog measurable_const)

/-- Borel measurability of `sectorMobility` on `ℝ × ℝ`. -/
theorem measurable_sectorMobility :
    Measurable (fun p : ℝ × ℝ ↦ sectorMobility p.1 p.2) := by
  have heq_set : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpos_set : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).measurableSet
  have h1 : Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then p.1 else 0) :=
    Measurable.ite (isOpen_lt continuous_const continuous_fst).measurableSet
      measurable_fst measurable_const
  have h2 : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) / Real.log (p.1 / p.2)) :=
    (measurable_fst.sub measurable_snd).div
      (Real.measurable_log.comp (measurable_fst.div measurable_snd))
  exact Measurable.ite heq_set h1 (Measurable.ite hpos_set h2 measurable_const)

/-- Instantaneous entropy production rate $\sigma(t) = \sum_d \sigma_d(t)$ in `ℝ≥0∞`. -/
def epRate [Fintype D] (W : DiscreteChannel Bool D) (x rPlus rMinus : D → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑ d : D, sectorEPDensity (fwdFlux W x rPlus d t) (bwdFlux W x rMinus d t)
lemma epRate_def [Fintype D] (W : DiscreteChannel Bool D) (x rPlus rMinus : D → ℝ → ℝ) (t : ℝ) :
    epRate W x rPlus rMinus t =
      ∑ d : D, sectorEPDensity (fwdFlux W x rPlus d t) (bwdFlux W x rMinus d t) := by rfl

/-- Instantaneous dynamical mobility rate $m(t) = \sum_d m_d(t)$. -/
def mobilityRate [Fintype D] (W : DiscreteChannel Bool D) (x rPlus rMinus : D → ℝ → ℝ) (t : ℝ) :
    ℝ :=
  ∑ d : D, sectorMobility (fwdFlux W x rPlus d t) (bwdFlux W x rMinus d t)
lemma mobilityRate_def [Fintype D] (W : DiscreteChannel Bool D) (x rPlus rMinus : D → ℝ → ℝ)
    (t : ℝ) :
    mobilityRate W x rPlus rMinus t =
      ∑ d : D, sectorMobility (fwdFlux W x rPlus d t) (bwdFlux W x rMinus d t) := by rfl

/-- Total entropy production $\Sigma = \int_0^\tau \sigma(t)\,dt \in [0, +\infty]$. -/
def totalEP [Fintype D] (W : DiscreteChannel Bool D) (τ : ℝ) (x rPlus rMinus : D → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) τ, epRate W x rPlus rMinus t
lemma totalEP_def [Fintype D] (W : DiscreteChannel Bool D) (τ : ℝ) (x rPlus rMinus : D → ℝ → ℝ) :
    totalEP W τ x rPlus rMinus = ∫⁻ t in Ioc (0 : ℝ) τ, epRate W x rPlus rMinus t := by rfl

/-- Integrated dynamical mobility $\mathcal{M} = \int_0^\tau m(t)\,dt$. -/
def totalMobility [Fintype D] (W : DiscreteChannel Bool D) (τ : ℝ)
    (x rPlus rMinus : D → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, mobilityRate W x rPlus rMinus t
lemma totalMobility_def [Fintype D] (W : DiscreteChannel Bool D) (τ : ℝ)
    (x rPlus rMinus : D → ℝ → ℝ) :
    totalMobility W τ x rPlus rMinus = ∫ t in (0 : ℝ)..τ, mobilityRate W x rPlus rMinus t := by rfl

/-- Nonnegativity of `mobilityRate` on `[0, τ]` under an admissible protocol. -/
theorem mobilityRate_nonneg [Fintype D] (W : DiscreteChannel Bool D) {τ Λ : ℝ}
    {x rPlus rMinus : D → ℝ → ℝ} (_ : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    {t : ℝ} (_ : t ∈ Icc (0 : ℝ) τ) : 0 ≤ mobilityRate W x rPlus rMinus t := by
  rw [mobilityRate_def]; exact Finset.sum_nonneg fun d _ ↦ sectorMobility_nonneg _ _

/-- Upper bound `mobilityRate W x rPlus rMinus t ≤ Λ` on `[0, τ]` under an admissible protocol. -/
theorem mobilityRate_le_rateCap [Fintype D] (W : DiscreteChannel Bool D) {τ Λ : ℝ}
    {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : mobilityRate W x rPlus rMinus t ≤ Λ := by
  rw [mobilityRate_def, ← one_mul Λ, ← obsWeight_sum_eq_one W, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hu : fwdFlux W x rPlus d t ≤ obsWeight W d * Λ := by
    rw [fwdFlux_def]
    have h1 : (1 - x d t) * rPlus d t ≤ 1 * Λ :=
      mul_le_mul (by linarith [h.traj_nonneg d ht]) (h.ratePlus_le d ht)
        (h.ratePlus_nonneg d ht) zero_le_one
    nlinarith [obsWeight_nonneg W d]
  have hv : bwdFlux W x rMinus d t ≤ obsWeight W d * Λ := by
    rw [bwdFlux_def]
    have h1 : x d t * rMinus d t ≤ 1 * Λ :=
      mul_le_mul (h.traj_le_one d ht) (h.rateMinus_le d ht) (h.rateMinus_nonneg d ht) zero_le_one
    nlinarith [obsWeight_nonneg W d]
  exact (sectorMobility_le_max (fwdFlux_nonneg W h d ht) (bwdFlux_nonneg W h d ht)).trans
    (max_le hu hv)

/-- Under an admissible protocol, `mobilityRate` is integrable on `Ioc 0 τ`. -/
theorem integrableOn_mobilityRate [Fintype D] (W : DiscreteChannel Bool D) {τ Λ : ℝ}
    {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) :
    IntegrableOn (mobilityRate W x rPlus rMinus) (Ioc (0 : ℝ) τ) := by
  let μ := volume.restrict (Ioc (0 : ℝ) τ)
  have hmeas_x : ∀ d : D, AEMeasurable (x d) μ := fun d ↦
    ((h.continuousOn_traj d).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have haes : AEStronglyMeasurable (mobilityRate W x rPlus rMinus) μ := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun d _ ↦ ?_
    have hu : AEMeasurable (fun t ↦ obsWeight W d * (1 - x d t) * rPlus d t) μ :=
      (((aemeasurable_const (b := (1 : ℝ))).sub (hmeas_x d)).const_mul (obsWeight W d)).mul
        (h.aemeasurable_ratePlus d)
    have hv : AEMeasurable (fun t ↦ obsWeight W d * x d t * rMinus d t) μ :=
      ((hmeas_x d).const_mul (obsWeight W d)).mul (h.aemeasurable_rateMinus d)
    exact (measurable_sectorMobility.comp_aemeasurable (hu.prodMk hv)).aestronglyMeasurable
  refine IntegrableOn.of_bound measure_Ioc_lt_top haes Λ ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
  have ht' : t ∈ Icc (0 : ℝ) τ := Ioc_subset_Icc_self ht
  rw [Real.norm_of_nonneg (mobilityRate_nonneg W h ht')]; exact mobilityRate_le_rateCap W h ht'

/-- Nonnegativity of `totalMobility` under an admissible protocol. -/
theorem totalMobility_nonneg [Fintype D] (W : DiscreteChannel Bool D) {τ Λ : ℝ}
    {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) :
    0 ≤ totalMobility W τ x rPlus rMinus := by
  rw [totalMobility_def, intervalIntegral.integral_of_le h.duration_pos.le]
  exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦
    mobilityRate_nonneg W h (Ioc_subset_Icc_self ht)

/-- Extended-real task-constrained minimum entropy production
$C_{T,\Lambda}(\varepsilon) = \inf_\Pi \{\Sigma[\Pi] : e(K_\Pi) \le \varepsilon,\
\mathcal{M}[\Pi] \le \mathsf{B}\}$ (equal to `⊤` when infeasible). -/
def taskMinEP [Fintype D] (W : DiscreteChannel Bool D) (τ B Λ ε : ℝ) : ℝ≥0∞ :=
  sInf {val : ℝ≥0∞ | ∃ (x rPlus rMinus : D → ℝ → ℝ) (h : IsAdmissibleProtocol τ Λ x rPlus rMinus),
    encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h) ∈ taskFeasible W ε ∧
      totalMobility W τ x rPlus rMinus ≤ B ∧ totalEP W τ x rPlus rMinus = val}
lemma taskMinEP_def [Fintype D] (W : DiscreteChannel Bool D) (τ B Λ ε : ℝ) :
    taskMinEP W τ B Λ ε = sInf {val : ℝ≥0∞ |
      ∃ (x rPlus rMinus : D → ℝ → ℝ) (h : IsAdmissibleProtocol τ Λ x rPlus rMinus),
        encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h) ∈ taskFeasible W ε ∧
          totalMobility W τ x rPlus rMinus ≤ B ∧ totalEP W τ x rPlus rMinus = val} := by rfl

/-- Extended-real information-constrained minimum entropy production
$C_{I,\Lambda}(R) = \inf_\Pi \{\Sigma[\Pi] : I(Y; M_\tau) \ge R,\ \mathcal{M}[\Pi] \le \mathsf{B}\}$
(equal to `⊤` when infeasible). -/
def infoMinEP [Fintype D] (W : DiscreteChannel Bool D) (τ B Λ R : ℝ) : ℝ≥0∞ :=
  sInf {val : ℝ≥0∞ | ∃ (x rPlus rMinus : D → ℝ → ℝ) (h : IsAdmissibleProtocol τ Λ x rPlus rMinus),
    encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h) ∈ infoFeasible W R ∧
      totalMobility W τ x rPlus rMinus ≤ B ∧ totalEP W τ x rPlus rMinus = val}
lemma infoMinEP_def [Fintype D] (W : DiscreteChannel Bool D) (τ B Λ R : ℝ) :
    infoMinEP W τ B Λ R = sInf {val : ℝ≥0∞ |
      ∃ (x rPlus rMinus : D → ℝ → ℝ) (h : IsAdmissibleProtocol τ Λ x rPlus rMinus),
        encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h) ∈ infoFeasible W R ∧
          totalMobility W τ x rPlus rMinus ≤ B ∧ totalEP W τ x rPlus rMinus = val} := by rfl

/-- Extended-real prescribed-endpoint minimum entropy production
$C_\Lambda(K) = \inf_\Pi \{\Sigma[\Pi] : K_\Pi = K,\ \mathcal{M}[\Pi] \le \mathsf{B}\}$
(equal to `⊤` when infeasible). -/
def endpointMinEP [Fintype D] (W : DiscreteChannel Bool D) (τ B Λ : ℝ) (k : D → ℝ) : ℝ≥0∞ :=
  sInf {val : ℝ≥0∞ | ∃ (x rPlus rMinus : D → ℝ → ℝ) (_ : IsAdmissibleProtocol τ Λ x rPlus rMinus),
    (fun d ↦ x d τ) = k ∧ totalMobility W τ x rPlus rMinus ≤ B ∧
      totalEP W τ x rPlus rMinus = val}
lemma endpointMinEP_def [Fintype D] (W : DiscreteChannel Bool D) (τ B Λ : ℝ) (k : D → ℝ) :
    endpointMinEP W τ B Λ k = sInf {val : ℝ≥0∞ |
      ∃ (x rPlus rMinus : D → ℝ → ℝ) (_ : IsAdmissibleProtocol τ Λ x rPlus rMinus),
        (fun d ↦ x d τ) = k ∧ totalMobility W τ x rPlus rMinus ≤ B ∧
          totalEP W τ x rPlus rMinus = val} := by rfl

/-- Upper bound on `taskMinEP` from any task-feasible admissible protocol within mobility budget. -/
theorem taskMinEP_le_of_feasible [Fintype D] {W : DiscreteChannel Bool D} {τ B Λ ε : ℝ}
    {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    (htask : encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h) ∈ taskFeasible W ε)
    (hmob : totalMobility W τ x rPlus rMinus ≤ B) :
    taskMinEP W τ B Λ ε ≤ totalEP W τ x rPlus rMinus :=
  sInf_le ⟨x, rPlus, rMinus, h, htask, hmob, rfl⟩

/-- Lower bound on `taskMinEP` from a uniform lower bound across all feasible protocols. -/
theorem le_taskMinEP [Fintype D] {W : DiscreteChannel Bool D} {τ B Λ ε : ℝ} {L : ℝ≥0∞}
    (hL : ∀ (x rPlus rMinus : D → ℝ → ℝ) (h : IsAdmissibleProtocol τ Λ x rPlus rMinus),
      encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h) ∈ taskFeasible W ε →
      totalMobility W τ x rPlus rMinus ≤ B → L ≤ totalEP W τ x rPlus rMinus) :
    L ≤ taskMinEP W τ B Λ ε := by
  rw [taskMinEP_def]; refine le_sInf (α := ℝ≥0∞) ?_
  rintro _ ⟨x, rPlus, rMinus, h, htask, hmob, rfl⟩; exact hL x rPlus rMinus h htask hmob

/-- Upper bound on `infoMinEP` from any information-feasible admissible protocol within budget. -/
theorem infoMinEP_le_of_feasible [Fintype D] {W : DiscreteChannel Bool D} {τ B Λ R : ℝ}
    {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    (hinfo : encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h) ∈ infoFeasible W R)
    (hmob : totalMobility W τ x rPlus rMinus ≤ B) :
    infoMinEP W τ B Λ R ≤ totalEP W τ x rPlus rMinus :=
  sInf_le ⟨x, rPlus, rMinus, h, hinfo, hmob, rfl⟩

/-- Upper bound on `endpointMinEP` from an admissible protocol reaching `k` within budget. -/
theorem endpointMinEP_le_of_feasible [Fintype D] {W : DiscreteChannel Bool D} {τ B Λ : ℝ}
    {k : D → ℝ} {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    (hend : (fun d ↦ x d τ) = k) (hmob : totalMobility W τ x rPlus rMinus ≤ B) :
    endpointMinEP W τ B Λ k ≤ totalEP W τ x rPlus rMinus :=
  sInf_le ⟨x, rPlus, rMinus, h, hend, hmob, rfl⟩

/-- Lower bound on `endpointMinEP` from a uniform lower bound across protocols reaching `k`. -/
theorem le_endpointMinEP [Fintype D] {W : DiscreteChannel Bool D} {τ B Λ : ℝ} {k : D → ℝ}
    {L : ℝ≥0∞} (hL : ∀ (x rPlus rMinus : D → ℝ → ℝ) (_ : IsAdmissibleProtocol τ Λ x rPlus rMinus),
      (fun d ↦ x d τ) = k → totalMobility W τ x rPlus rMinus ≤ B →
      L ≤ totalEP W τ x rPlus rMinus) : L ≤ endpointMinEP W τ B Λ k := by
  rw [endpointMinEP_def]; refine le_sInf (α := ℝ≥0∞) ?_
  rintro _ ⟨x, rPlus, rMinus, h, hend, hmob, rfl⟩; exact hL x rPlus rMinus h hend hmob

end FluxesAndProtocolInfima

section DiscreteTransportBound

variable {D : Type*}

private lemma sum_integrableOn {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) : IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_setIntegral {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∑ i ∈ s, ∫ t in S, f i t = ∫ t in S, ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      integral_add (hf a (Finset.mem_insert_self a s))
        (sum_integrableOn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma integrableOn_netFlux (W : DiscreteChannel Bool D) {τ Λ : ℝ}
    {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D) :
    IntegrableOn (netFlux W x rPlus rMinus d) (Ioc (0 : ℝ) τ) := by
  have h1 := (h.intervalIntegrable_rhs d).const_mul (obsWeight W d)
  have hfun : (fun t ↦ obsWeight W d * ((1 - x d t) * rPlus d t - x d t * rMinus d t)) =
      netFlux W x rPlus rMinus d :=
    funext fun t ↦ (netFlux_eq_obsWeight_mul_rhs W x rPlus rMinus d t).symm
  rwa [hfun, intervalIntegrable_iff_integrableOn_Ioc_of_le h.duration_pos.le] at h1

private lemma sum_sq_le_sum_mul_sum {ι : Type*} (s : Finset ι) {a b c : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hcs : ∀ i ∈ s, c i ^ 2 ≤ a i * b i) :
    (∑ i ∈ s, c i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := by
  set A := ∑ i ∈ s, a i; set B := ∑ i ∈ s, b i; set C := ∑ i ∈ s, c i
  have hA : 0 ≤ A := Finset.sum_nonneg ha; have hB : 0 ≤ B := Finset.sum_nonneg hb
  have hC : 0 ≤ C := Finset.sum_nonneg hc
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have ha0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    simp [C, Finset.sum_eq_zero fun i hi ↦
      sq_eq_zero_iff.mp (le_antisymm (by simpa [ha0 i hi] using hcs i hi) (sq_nonneg (c i))), ← hA0]
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm
      simp [C, Finset.sum_eq_zero fun i hi ↦
        sq_eq_zero_iff.mp (le_antisymm (by simpa [hb0 i hi] using hcs i hi) (sq_nonneg (c i))),
        ← hB0]
    · set R := Real.sqrt (A * B)
      have hRpos : 0 < R := Real.sqrt_pos.mpr (mul_pos hApos hBpos)
      have hRsq : R ^ 2 = A * B := Real.sq_sqrt (mul_pos hApos hBpos).le
      have hterm : ∀ i ∈ s, c i / R ≤ (a i / A + b i / B) / 2 := fun i hi ↦ by
        have h1 : (c i / R) ^ 2 ≤ ((a i / A + b i / B) / 2) ^ 2 := by
          calc (c i / R) ^ 2 = c i ^ 2 / (A * B) := by rw [div_pow, hRsq]
            _ ≤ (a i / A) * (b i / B) := by
              rw [div_mul_div_comm]
              exact div_le_div_of_nonneg_right (hcs i hi) (mul_pos hApos hBpos).le
            _ ≤ ((a i / A + b i / B) / 2) ^ 2 := by nlinarith [sq_nonneg (a i / A - b i / B)]
        have hnr : 0 ≤ (a i / A + b i / B) / 2 :=
          div_nonneg (add_nonneg (div_nonneg (ha i hi) hApos.le) (div_nonneg (hb i hi) hBpos.le))
            (by norm_num)
        nlinarith [div_nonneg (hc i hi) hRpos.le]
      have hsum : C / R ≤ (A / A + B / B) / 2 := by
        calc C / R = ∑ i ∈ s, c i / R := Finset.sum_div s c R
          _ ≤ ∑ i ∈ s, (a i / A + b i / B) / 2 := Finset.sum_le_sum hterm
          _ = ((∑ i ∈ s, a i / A) + ∑ i ∈ s, b i / B) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
          _ = (A / A + B / B) / 2 := by rw [← Finset.sum_div, ← Finset.sum_div]
      rw [div_self hApos.ne', div_self hBpos.ne'] at hsum
      have hCR : C ≤ R := (div_le_one hRpos).mp (by linarith)
      nlinarith

private lemma setIntegral_sq_le_mul_setIntegral {S : Set ℝ}
    {f g h : ℝ → ℝ} (hf_int : IntegrableOn f S) (hg_int : IntegrableOn g S)
    (hh_int : IntegrableOn h S)
    (hf : ∀ᵐ t ∂volume.restrict S, 0 ≤ f t) (hg : ∀ᵐ t ∂volume.restrict S, 0 ≤ g t)
    (hh : ∀ᵐ t ∂volume.restrict S, 0 ≤ h t)
    (hcs : ∀ᵐ t ∂volume.restrict S, h t ^ 2 ≤ f t * g t) :
    (∫ t in S, h t) ^ 2 ≤ (∫ t in S, f t) * (∫ t in S, g t) := by
  let μ := volume.restrict S
  set A := ∫ t in S, f t; set B := ∫ t in S, g t; set C := ∫ t in S, h t
  have hA : 0 ≤ A := integral_nonneg_of_ae hf; have hB : 0 ≤ B := integral_nonneg_of_ae hg
  have hC : 0 ≤ C := integral_nonneg_of_ae hh
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hf0 := (integral_eq_zero_iff_of_nonneg_ae hf hf_int).mp hA0.symm
    have hh0 : h =ᵐ[μ] 0 := by
      filter_upwards [hf0, hcs] with t hft hcst; simp only [Pi.zero_apply] at hft
      exact sq_eq_zero_iff.mp (le_antisymm (by simpa [hft] using hcst) (sq_nonneg (h t)))
    have hC0 : C = 0 := integral_eq_zero_of_ae hh0
    simp [hC0, ← hA0]
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have hg0 := (integral_eq_zero_iff_of_nonneg_ae hg hg_int).mp hB0.symm
      have hh0 : h =ᵐ[μ] 0 := by
        filter_upwards [hg0, hcs] with t hgt hcst; simp only [Pi.zero_apply] at hgt
        exact sq_eq_zero_iff.mp (le_antisymm (by simpa [hgt] using hcst) (sq_nonneg (h t)))
      have hC0 : C = 0 := integral_eq_zero_of_ae hh0
      simp [hC0, ← hB0]
    · set R := Real.sqrt (A * B)
      have hRpos : 0 < R := Real.sqrt_pos.mpr (mul_pos hApos hBpos)
      have hRsq : R ^ 2 = A * B := Real.sq_sqrt (mul_pos hApos hBpos).le
      have hae : (fun t ↦ h t / R) ≤ᵐ[μ] (fun t ↦ (f t / A + g t / B) / 2) := by
        filter_upwards [hf, hg, hh, hcs] with t hft hgt hht hcst
        have h1 : (h t / R) ^ 2 ≤ ((f t / A + g t / B) / 2) ^ 2 := by
          calc (h t / R) ^ 2 = h t ^ 2 / (A * B) := by rw [div_pow, hRsq]
            _ ≤ (f t / A) * (g t / B) := by
              rw [div_mul_div_comm]
              exact div_le_div_of_nonneg_right hcst (mul_pos hApos hBpos).le
            _ ≤ ((f t / A + g t / B) / 2) ^ 2 := by nlinarith [sq_nonneg (f t / A - g t / B)]
        have hnr : 0 ≤ (f t / A + g t / B) / 2 :=
          div_nonneg (add_nonneg (div_nonneg hft hApos.le) (div_nonneg hgt hBpos.le)) (by norm_num)
        nlinarith [div_nonneg hht hRpos.le]
      have hmono := integral_mono_ae (hh_int.div_const R)
        (((hf_int.div_const A).add (hg_int.div_const B)).div_const 2) hae
      simp only [integral_div, integral_add (hf_int.div_const A) (hg_int.div_const B),
        Pi.add_apply] at hmono
      change C / R ≤ (A / A + B / B) / 2 at hmono
      rw [div_self hApos.ne', div_self hBpos.ne'] at hmono
      have hCR : C ≤ R := (div_le_one hRpos).mp (by linarith)
      nlinarith

/-- Integrated mass conservation: terminal transported mass `q(x(τ))` is bounded above by the
time integral of total absolute flux $\int_0^\tau \sum_d |J_d(t)|\,dt$. -/
theorem encoderMass_terminalTraj_le_integral_abs_flux [Fintype D] (W : DiscreteChannel Bool D)
    {τ Λ : ℝ} {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) :
    encoderMass W (fun d ↦ x d τ) ≤
      ∫ t in Ioc (0 : ℝ) τ, ∑ d : D, |netFlux W x rPlus rMinus d t| := by
  have hmem : τ ∈ Icc (0 : ℝ) τ := ⟨h.duration_pos.le, le_rfl⟩
  have hmass_eq : encoderMass W (fun d ↦ x d τ) =
      ∫ t in Ioc (0 : ℝ) τ, ∑ d : D, netFlux W x rPlus rMinus d t := by
    rw [encoderMass_def]
    calc ∑ d : D, obsWeight W d * x d τ
        = ∑ d : D, ∫ t in Ioc (0 : ℝ) τ, netFlux W x rPlus rMinus d t := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [h.master_eq d hmem, ← intervalIntegral.integral_const_mul,
              intervalIntegral.integral_of_le h.duration_pos.le]
            exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
              (netFlux_eq_obsWeight_mul_rhs W x rPlus rMinus d t).symm
      _ = ∫ t in Ioc (0 : ℝ) τ, ∑ d : D, netFlux W x rPlus rMinus d t :=
            sum_setIntegral Finset.univ (fun d _ ↦ integrableOn_netFlux W h d)
  rw [hmass_eq]
  refine setIntegral_mono_on (sum_integrableOn Finset.univ (fun d _ ↦ integrableOn_netFlux W h d))
    (sum_integrableOn Finset.univ (fun d _ ↦ (integrableOn_netFlux W h d).norm)) measurableSet_Ioc
    fun t _ ↦ Finset.sum_le_sum fun d _ ↦ le_abs_self _

/-- **Discrete transport lower bound (Eq. (44))**: for any admissible protocol,
1. $\Sigma \mathcal{M} \ge q(x(\tau))^2$ whenever $\Sigma < \infty$ or $\mathcal{M} > 0$, and
2. $\Sigma \ge q(x(\tau))^2 / \mathsf{B}$ whenever $\mathsf{B} > 0$ and
$\mathcal{M} \le \mathsf{B}$. -/
theorem discrete_transport_bound [Fintype D] (W : DiscreteChannel Bool D) {τ Λ : ℝ}
    {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) :
    ((totalEP W τ x rPlus rMinus ≠ ⊤ ∨ 0 < totalMobility W τ x rPlus rMinus) →
      ENNReal.ofReal ((encoderMass W (fun d ↦ x d τ)) ^ 2) ≤
        totalEP W τ x rPlus rMinus * ENNReal.ofReal (totalMobility W τ x rPlus rMinus)) ∧
    (∀ {B : ℝ}, 0 < B → totalMobility W τ x rPlus rMinus ≤ B →
      ENNReal.ofReal ((encoderMass W (fun d ↦ x d τ)) ^ 2 / B) ≤ totalEP W τ x rPlus rMinus) := by
  have hfin_case : totalEP W τ x rPlus rMinus ≠ ⊤ →
      ENNReal.ofReal ((encoderMass W (fun d ↦ x d τ)) ^ 2) ≤
        totalEP W τ x rPlus rMinus * ENNReal.ofReal (totalMobility W τ x rPlus rMinus) := by
    intro hfin
    let μ := volume.restrict (Ioc (0 : ℝ) τ)
    have hmeas_x : ∀ d : D, AEMeasurable (x d) μ := fun d ↦
      ((h.continuousOn_traj d).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
    have haem_ep : AEMeasurable (epRate W x rPlus rMinus) μ := by
      change AEMeasurable (fun t ↦ ∑ d : D,
        sectorEPDensity (fwdFlux W x rPlus d t) (bwdFlux W x rMinus d t)) μ
      refine Finset.aemeasurable_fun_sum Finset.univ fun d _ ↦ ?_
      have hu : AEMeasurable (fun t ↦ obsWeight W d * (1 - x d t) * rPlus d t) μ :=
        (((aemeasurable_const (b := (1 : ℝ))).sub (hmeas_x d)).const_mul (obsWeight W d)).mul
          (h.aemeasurable_ratePlus d)
      have hv : AEMeasurable (fun t ↦ obsWeight W d * x d t * rMinus d t) μ :=
        ((hmeas_x d).const_mul (obsWeight W d)).mul (h.aemeasurable_rateMinus d)
      exact measurable_sectorEPDensity.comp_aemeasurable (hu.prodMk hv)
    have hae_lt_top : ∀ᵐ t ∂μ, epRate W x rPlus rMinus t < ⊤ :=
      ae_lt_top' haem_ep (by rwa [← totalEP_def])
    have hint_ep : IntegrableOn (fun t ↦ (epRate W x rPlus rMinus t).toReal) (Ioc (0 : ℝ) τ) :=
      integrable_toReal_of_lintegral_ne_top haem_ep (by rwa [← totalEP_def])
    have heq_ep : ENNReal.ofReal (∫ t in Ioc (0 : ℝ) τ, (epRate W x rPlus rMinus t).toReal) =
        totalEP W τ x rPlus rMinus := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_ep (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
        totalEP_def]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_lt_top] with t ht; exact ENNReal.ofReal_toReal ht.ne
    have hint_abs := sum_integrableOn Finset.univ (fun d _ ↦ (integrableOn_netFlux W h d).norm)
    have hpoint_cs : ∀ᵐ t ∂μ,
        (∑ d : D, |netFlux W x rPlus rMinus d t|) ^ 2 ≤
          mobilityRate W x rPlus rMinus t * (epRate W x rPlus rMinus t).toReal := by
      filter_upwards [hae_lt_top, ae_restrict_mem measurableSet_Ioc] with t ht_top _
      have hd_lt_top : ∀ d : D,
          sectorEPDensity (fwdFlux W x rPlus d t) (bwdFlux W x rMinus d t) ≠ ⊤ := fun d hd_top ↦ by
        have hle : sectorEPDensity (fwdFlux W x rPlus d t) (bwdFlux W x rMinus d t) ≤
            epRate W x rPlus rMinus t :=
          Finset.single_le_sum (f := fun d ↦ sectorEPDensity (fwdFlux W x rPlus d t)
            (bwdFlux W x rMinus d t)) (fun _ _ ↦ bot_le) (Finset.mem_univ d)
        rw [hd_top, top_le_iff] at hle; exact ht_top.ne hle
      rw [mobilityRate_def, epRate_def, ENNReal.toReal_sum (fun d _ ↦ hd_lt_top d)]
      refine sum_sq_le_sum_mul_sum Finset.univ (fun _ _ ↦ sectorMobility_nonneg _ _)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ abs_nonneg _) fun d _ ↦ ?_
      rw [netFlux_def, sq_abs]
      set u := fwdFlux W x rPlus d t; set v := bwdFlux W x rMinus d t
      have hd_ne : sectorEPDensity u v ≠ ⊤ := hd_lt_top d
      rw [sectorEPDensity_def] at hd_ne ⊢
      by_cases heq : u = v
      · rw [heq]; simp
      · simp only [heq, ↓reduceIte] at hd_ne ⊢
        by_cases hpos : 0 < u ∧ 0 < v
        · simp only [hpos, and_self, ↓reduceIte]
          have hnonneg_log : 0 ≤ (u - v) * Real.log (u / v) := by
            rcases lt_or_gt_of_ne heq with hlt | hgt
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
                (Real.log_nonpos (div_pos hpos.1 hpos.2).le ((div_le_one hpos.2).mpr hlt.le))
            · exact mul_nonneg (sub_nonneg.mpr hgt.le)
                (Real.log_nonneg ((one_le_div hpos.2).mpr hgt.le))
          rw [ENNReal.toReal_ofReal hnonneg_log]
          exact sq_sub_le_sectorMobility_mul_mul_log hpos.1 hpos.2
        · simp [hpos] at hd_ne
    have hint_cs := setIntegral_sq_le_mul_setIntegral
      (integrableOn_mobilityRate W h) hint_ep hint_abs
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        mobilityRate_nonneg W h (Ioc_subset_Icc_self ht))
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hpoint_cs
    have hq_sq : (encoderMass W (fun d ↦ x d τ)) ^ 2 ≤
        totalMobility W τ x rPlus rMinus *
          ∫ t in Ioc (0 : ℝ) τ, (epRate W x rPlus rMinus t).toReal := by
      rw [totalMobility_def, intervalIntegral.integral_of_le h.duration_pos.le]
      exact (pow_le_pow_left₀ (encoderMass_nonneg W (isEncoder_terminalTraj h))
        (encoderMass_terminalTraj_le_integral_abs_flux W h) 2).trans hint_cs
    calc ENNReal.ofReal ((encoderMass W (fun d ↦ x d τ)) ^ 2)
        ≤ ENNReal.ofReal (totalMobility W τ x rPlus rMinus *
            ∫ t in Ioc (0 : ℝ) τ, (epRate W x rPlus rMinus t).toReal) :=
          ENNReal.ofReal_le_ofReal hq_sq
      _ = ENNReal.ofReal (totalMobility W τ x rPlus rMinus) *
            ENNReal.ofReal (∫ t in Ioc (0 : ℝ) τ, (epRate W x rPlus rMinus t).toReal) :=
          ENNReal.ofReal_mul (totalMobility_nonneg W h)
      _ = totalEP W τ x rPlus rMinus * ENNReal.ofReal (totalMobility W τ x rPlus rMinus) := by
          rw [heq_ep, mul_comm]
  have h1 : totalEP W τ x rPlus rMinus ≠ ⊤ ∨ 0 < totalMobility W τ x rPlus rMinus →
      ENNReal.ofReal ((encoderMass W (fun d ↦ x d τ)) ^ 2) ≤
        totalEP W τ x rPlus rMinus * ENNReal.ofReal (totalMobility W τ x rPlus rMinus) := by
    rintro (hfin | hmob_pos)
    · exact hfin_case hfin
    · by_cases hfin : totalEP W τ x rPlus rMinus = ⊤
      · rw [hfin, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hmob_pos).ne']; exact le_top
      · exact hfin_case hfin
  refine ⟨h1, fun {B} hB hmob ↦ ?_⟩
  by_cases hfin : totalEP W τ x rPlus rMinus = ⊤
  · rw [hfin]; exact le_top
  · have hleB := (hfin_case hfin).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmob) bot_le)
    rw [ENNReal.ofReal_div_of_pos hB,
      ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top]
    exact hleB

end DiscreteTransportBound

section ExplicitFiniteCapProtocol

variable {D : Type*}

/-- Linear conditional probability trajectory $x_d(t) = k_d t / \tau$ (`0` when `k_d = 0`). -/
def regTraj (τ : ℝ) (k : D → ℝ) (d : D) (t : ℝ) : ℝ := if k d = 0 then 0 else k d * t / τ
lemma regTraj_def (τ : ℝ) (k : D → ℝ) (d : D) (t : ℝ) :
    regTraj τ k d t = if k d = 0 then 0 else k d * t / τ := by rfl

lemma regTraj_eq_mul_div (τ : ℝ) (k : D → ℝ) (d : D) (t : ℝ) :
    regTraj τ k d t = k d * t / τ := by rw [regTraj_def]; split_ifs with hk <;> simp [hk]

@[simp, grind =]
theorem regTraj_zero (τ : ℝ) (k : D → ℝ) (d : D) : regTraj τ k d 0 = 0 := by
  simp [regTraj_eq_mul_div]

@[simp, grind =]
theorem regTraj_right {τ : ℝ} (hτ : τ ≠ 0) (k : D → ℝ) (d : D) : regTraj τ k d τ = k d := by
  rw [regTraj_eq_mul_div, mul_div_cancel_right₀ _ hτ]

/-- Regularizing threshold function $\rho(t) = \min(\Lambda t, c)$. -/
def regRho (Λ c t : ℝ) : ℝ := min (Λ * t) c
lemma regRho_def (Λ c t : ℝ) : regRho Λ c t = min (Λ * t) c := by rfl

/-- Explicit backward transition rate $r_d^-(t)$ (`0` if `k_d = 0`, `Λ` if `t = 0`,
`\rho(t) / t` for `t > 0`). -/
def regRateMinus (Λ c : ℝ) (k : D → ℝ) (d : D) (t : ℝ) : ℝ :=
  if k d = 0 then 0 else if t = 0 then Λ else regRho Λ c t / t
lemma regRateMinus_def (Λ c : ℝ) (k : D → ℝ) (d : D) (t : ℝ) :
    regRateMinus Λ c k d t = if k d = 0 then 0 else if t = 0 then Λ else regRho Λ c t / t := by rfl

/-- Explicit forward transition rate
$r_d^+(t) = \frac{k_d}{\tau} \frac{1 + \rho(t)}{1 - k_d t / \tau}$ (`0` if `k_d = 0`). -/
def regRatePlus (τ Λ c : ℝ) (k : D → ℝ) (d : D) (t : ℝ) : ℝ :=
  if k d = 0 then 0 else (k d / τ) * (1 + regRho Λ c t) / (1 - k d * t / τ)
lemma regRatePlus_def (τ Λ c : ℝ) (k : D → ℝ) (d : D) (t : ℝ) :
    regRatePlus τ Λ c k d t =
      if k d = 0 then 0 else (k d / τ) * (1 + regRho Λ c t) / (1 - k d * t / τ) := by rfl

private lemma reg_rate_bounds {τ Λ c κ : ℝ} {k : D → ℝ}
    (hτ : 0 < τ) (hΛ : 0 < Λ) (hc : 0 < c) (hκ1 : κ < 1)
    (hk0 : ∀ d, 0 ≤ k d) (hkκ : ∀ d, k d ≤ κ)
    (hΛ_cap : κ * (1 + c) / (τ * (1 - κ)) ≤ Λ) (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    (0 ≤ regTraj τ k d t ∧ regTraj τ k d t ≤ 1) ∧
    (0 ≤ regRatePlus τ Λ c k d t ∧ regRatePlus τ Λ c k d t ≤ Λ) ∧
    (0 ≤ regRateMinus Λ c k d t ∧ regRateMinus Λ c k d t ≤ Λ) ∧
    ((1 - regTraj τ k d t) * regRatePlus τ Λ c k d t -
      regTraj τ k d t * regRateMinus Λ c k d t = k d / τ) := by
  have hkd0 := hk0 d; have hkd1 : k d < 1 := lt_of_le_of_lt (hkκ d) hκ1
  have hxt0 : 0 ≤ k d * t / τ := div_nonneg (mul_nonneg hkd0 ht.1) hτ.le
  have hxt_le_kd : k d * t / τ ≤ k d := by rw [div_le_iff₀ hτ]; nlinarith [ht.2]
  have hxt1 : k d * t / τ < 1 := lt_of_le_of_lt hxt_le_kd hkd1
  have h1mxt_pos : 0 < 1 - k d * t / τ := sub_pos.mpr hxt1
  have hρ0 : 0 ≤ regRho Λ c t := le_min (mul_nonneg hΛ.le ht.1) hc.le
  have hρc : regRho Λ c t ≤ c := min_le_right _ _
  have hρΛt : regRho Λ c t ≤ Λ * t := min_le_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [regTraj_eq_mul_div]; exact ⟨hxt0, hxt1.le⟩
  · rw [regRatePlus_def]; by_cases hkd_eq : k d = 0
    · rw [hkd_eq]; simp [hΛ.le]
    · simp only [hkd_eq, ↓reduceIte]
      have hkd_pos : 0 < k d := lt_of_le_of_ne hkd0 (Ne.symm hkd_eq)
      refine ⟨div_nonneg (mul_nonneg (div_nonneg hkd_pos.le hτ.le) (by linarith)) h1mxt_pos.le, ?_⟩
      have hnum : (k d / τ) * (1 + regRho Λ c t) ≤ (k d / τ) * (1 + c) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hkd_pos.le hτ.le)
      have h1kd_pos : 0 < 1 - k d := sub_pos.mpr hkd1; have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ1
      have hstep1 : (k d / τ) * (1 + regRho Λ c t) / (1 - k d * t / τ) ≤
          (k d / τ) * (1 + c) / (1 - k d) :=
        div_le_div₀ (mul_nonneg (div_nonneg hkd_pos.le hτ.le) (by linarith))
          hnum h1kd_pos (by linarith)
      have hstep2 : (k d / τ) * (1 + c) / (1 - k d) ≤ κ * (1 + c) / (τ * (1 - κ)) := by
        rw [show (k d / τ) * (1 + c) / (1 - k d) = (k d * (1 + c)) / (τ * (1 - k d)) by
          field_simp [hτ.ne'], div_le_div_iff₀ (mul_pos hτ h1kd_pos) (mul_pos hτ h1κ_pos)]
        nlinarith [mul_pos hτ (by linarith : 0 < 1 + c), hkκ d]
      exact hstep1.trans (hstep2.trans hΛ_cap)
  · rw [regRateMinus_def]; by_cases hkd_eq : k d = 0
    · rw [hkd_eq]; simp [hΛ.le]
    · simp only [hkd_eq, ↓reduceIte]; by_cases ht0 : t = 0
      · simp [ht0, hΛ.le]
      · simp only [ht0, ↓reduceIte]; have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        exact ⟨div_nonneg hρ0 ht_pos.le, (div_le_iff₀ ht_pos).mpr hρΛt⟩
  · rw [regTraj_eq_mul_div, regRatePlus_def, regRateMinus_def]; by_cases hkd_eq : k d = 0
    · rw [hkd_eq]; simp
    · simp only [hkd_eq, ↓reduceIte]
      have h1m : 1 - k d * t / τ = (τ - k d * t) / τ := by field_simp [hτ.ne']
      have hden_ne : τ - k d * t ≠ 0 := fun h0 ↦ by
        rw [h1m, h0, zero_div] at h1mxt_pos; exact lt_irrefl 0 h1mxt_pos
      by_cases ht0 : t = 0
      · rw [ht0]; simp [regRho_def, min_eq_left hc.le]
      · simp only [ht0, ↓reduceIte, h1m]
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        field_simp [hτ.ne', hden_ne, ht_pos.ne']; ring

/-- Admissibility and strict positivity on active sectors for the explicit finite-cap protocol. -/
theorem isAdmissibleProtocol_reg {τ Λ c κ : ℝ} {k : D → ℝ}
    (hτ : 0 < τ) (hΛ : 0 < Λ) (hc : 0 < c) (hκ1 : κ < 1)
    (hk0 : ∀ d, 0 ≤ k d) (hkκ : ∀ d, k d ≤ κ)
    (hΛ_cap : κ * (1 + c) / (τ * (1 - κ)) ≤ Λ) :
    IsAdmissibleProtocol τ Λ (regTraj τ k) (regRatePlus τ Λ c k) (regRateMinus Λ c k) ∧
    (∀ d : D, ∀ t ∈ Icc (0 : ℝ) τ, 0 < k d →
      0 < regRatePlus τ Λ c k d t ∧ 0 < regRateMinus Λ c k d t) := by
  refine ⟨⟨hτ, hΛ, fun d ↦ ?_⟩, fun d t ht hkd ↦ ?_⟩
  · have hb := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) ↦
      reg_rate_bounds hτ hΛ hc hκ1 hk0 hkκ hΛ_cap d ht
    have hρ_cont : Continuous (regRho Λ c) :=
      (continuous_const.mul continuous_id).min continuous_const
    have hmeas_p : Measurable (regRatePlus τ Λ c k d) := by
      rw [show regRatePlus τ Λ c k d = _ from funext (regRatePlus_def τ Λ c k d)]
      by_cases hkd : k d = 0
      · simp [hkd]
      · simp only [hkd, ↓reduceIte]
        exact (measurable_const.mul (measurable_const.add hρ_cont.measurable)).div
          (measurable_const.sub ((measurable_const.mul measurable_id).div_const τ))
    have hmeas_m : Measurable (regRateMinus Λ c k d) := by
      rw [show regRateMinus Λ c k d = _ from funext (regRateMinus_def Λ c k d)]
      by_cases hkd : k d = 0
      · simp [hkd]
      · simp only [hkd, ↓reduceIte]
        exact Measurable.ite (measurableSet_singleton 0) measurable_const
          (hρ_cont.measurable.div measurable_id)
    have hint_rhs : IntervalIntegrable (fun t ↦ (1 - regTraj τ k d t) * regRatePlus τ Λ c k d t -
        regTraj τ k d t * regRateMinus Λ c k d t) volume 0 τ :=
      (intervalIntegrable_const (c := k d / τ)).congr fun t ht ↦ by
        rw [uIoc_of_le hτ.le] at ht; exact ((hb t (Ioc_subset_Icc_self ht)).2.2.2).symm
    refine ⟨regTraj_zero τ k d, fun t ht ↦ (hb t ht).1, fun t ht ↦ (hb t ht).2.1,
      fun t ht ↦ (hb t ht).2.2.1, hmeas_p.aemeasurable, hmeas_m.aemeasurable, hint_rhs,
      fun t ht ↦ ?_⟩
    have heq_t : ∫ s in (0 : ℝ)..t, ((1 - regTraj τ k d s) * regRatePlus τ Λ c k d s -
        regTraj τ k d s * regRateMinus Λ c k d s) = ∫ _ in (0 : ℝ)..t, (k d / τ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; exact (hb s ⟨hs.1, hs.2.trans ht.2⟩).2.2.2
    rw [heq_t, intervalIntegral.integral_const, smul_eq_mul, sub_zero, regTraj_eq_mul_div]; ring
  · have h1mxt_pos : 0 < 1 - k d * t / τ := by
      have hxt_le_kd : k d * t / τ ≤ k d := by rw [div_le_iff₀ hτ]; nlinarith [ht.2]
      linarith [lt_of_le_of_lt (hkκ d) hκ1]
    have hρ0 : 0 ≤ regRho Λ c t := le_min (mul_nonneg hΛ.le ht.1) hc.le
    refine ⟨?_, ?_⟩
    · simp only [regRatePlus_def, hkd.ne', ↓reduceIte]
      exact div_pos (mul_pos (div_pos hkd hτ) (by linarith)) h1mxt_pos
    · simp only [regRateMinus_def, hkd.ne', ↓reduceIte]; by_cases ht0 : t = 0
      · simp [ht0, hΛ]
      · simp only [ht0, ↓reduceIte]; have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        exact div_pos (lt_min (mul_pos hΛ ht_pos) hc) ht_pos

private lemma log_one_add_inv_mul_props {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) :
    IntervalIntegrable (fun t ↦ Real.log (1 + 1 / (Λ * t))) volume 0 (c / Λ) ∧
    ∫ t in (0 : ℝ)..(c / Λ), Real.log (1 + 1 / (Λ * t)) =
      (c / Λ) * Real.log (1 + 1 / c) + (1 / Λ) * Real.log (1 + c) := by
  let F : ℝ → ℝ := fun t ↦ Λ⁻¹ * ((1 + Λ * t) * Real.log (1 + Λ * t) - (Λ * t) * Real.log (Λ * t))
  have hcont : ContinuousOn F (Icc (0 : ℝ) (c / Λ)) :=
    (continuous_const.mul ((Real.continuous_mul_log.comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub
      (Real.continuous_mul_log.comp (continuous_const.mul continuous_id)))).continuousOn
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (c / Λ), HasDerivAt F (Real.log (1 + 1 / (Λ * t))) t :=
    fun t ht ↦ by
      have hΛt_pos : 0 < Λ * t := mul_pos hΛ ht.1
      have h1Λt_pos : 0 < 1 + Λ * t := by linarith
      have hd1 := HasDerivAt.comp (h := fun s ↦ 1 + Λ * s) t
        (Real.hasDerivAt_mul_log h1Λt_pos.ne')
        (by simpa using ((hasDerivAt_id t).const_mul Λ).const_add (1 : ℝ))
      have hd2 := HasDerivAt.comp (h := fun s ↦ Λ * s) t (Real.hasDerivAt_mul_log hΛt_pos.ne')
        (by simpa using (hasDerivAt_id t).const_mul Λ)
      refine ((hd1.sub hd2).const_mul Λ⁻¹).congr_deriv ?_
      rw [show 1 + 1 / (Λ * t) = (1 + Λ * t) / (Λ * t) by
        field_simp [hΛ.ne', ht.1.ne']; ring, Real.log_div h1Λt_pos.ne' hΛt_pos.ne']
      field_simp [hΛ.ne', ht.1.ne']; ring
  have hint : IntervalIntegrable (fun t ↦ Real.log (1 + 1 / (Λ * t))) volume 0 (c / Λ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (div_nonneg hc.le hΛ.le)).mpr
      (intervalIntegral.integrableOn_deriv_right_of_nonneg hcont
        (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) fun t ht ↦
        Real.log_nonneg (by linarith [div_pos one_pos (mul_pos hΛ ht.1)]))
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (div_nonneg hc.le hΛ.le) hcont hderiv hint]
  have hlog_id : Real.log (1 + 1 / c) = Real.log (1 + c) - Real.log c := by
    rw [show 1 + 1 / c = (1 + c) / c by field_simp [hc.ne']; ring]
    exact Real.log_div (by linarith) hc.ne'
  simp only [F, mul_zero, add_zero, Real.log_one, zero_mul, sub_self, sub_zero,
    mul_div_cancel₀ _ hΛ.ne', hlog_id]; ring
private lemma reg_sector_terms {τ Λ c κ : ℝ} {k : D → ℝ}
    (hτ : 0 < τ) (hΛ : 0 < Λ) (hc : 0 < c) (hκ1 : κ < 1)
    (hk0 : ∀ d, 0 ≤ k d) (hkκ : ∀ d, k d ≤ κ)
    (W : DiscreteChannel Bool D) (d : D) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) τ) :
    sectorMobility (fwdFlux W (regTraj τ k) (regRatePlus τ Λ c k) d t)
        (bwdFlux W (regTraj τ k) (regRateMinus Λ c k) d t) =
      obsWeight W d * (k d / τ) / Real.log (1 + 1 / regRho Λ c t) ∧
    sectorEPDensity (fwdFlux W (regTraj τ k) (regRatePlus τ Λ c k) d t)
        (bwdFlux W (regTraj τ k) (regRateMinus Λ c k) d t) =
      ENNReal.ofReal (obsWeight W d * (k d / τ) * Real.log (1 + 1 / regRho Λ c t)) := by
  have hρ_pos : 0 < regRho Λ c t := lt_min (mul_pos hΛ ht.1) hc
  have hxt_le_kd : k d * t / τ ≤ k d := by rw [div_le_iff₀ hτ]; nlinarith [ht.2, hk0 d]
  have h1mxt_pos : 0 < 1 - k d * t / τ :=
    sub_pos.mpr (lt_of_le_of_lt (hxt_le_kd.trans (hkκ d)) hκ1)
  have h1m : 1 - k d * t / τ = (τ - k d * t) / τ := by field_simp [hτ.ne']
  have hden_ne : τ - k d * t ≠ 0 := by
    intro h0; rw [h1m, h0, zero_div] at h1mxt_pos; exact lt_irrefl 0 h1mxt_pos
  have hu_eq : fwdFlux W (regTraj τ k) (regRatePlus τ Λ c k) d t =
      obsWeight W d * (k d / τ) * (1 + regRho Λ c t) := by
    rw [fwdFlux_def, regTraj_eq_mul_div, regRatePlus_def]
    by_cases hkd_eq : k d = 0
    · rw [hkd_eq]; simp
    · simp only [hkd_eq, ↓reduceIte, h1m]; field_simp [hden_ne, hτ.ne']
  have hv_eq : bwdFlux W (regTraj τ k) (regRateMinus Λ c k) d t =
      obsWeight W d * (k d / τ) * regRho Λ c t := by
    rw [bwdFlux_def, regTraj_eq_mul_div, regRateMinus_def]
    by_cases hkd_eq : k d = 0
    · rw [hkd_eq]; simp
    · simp only [hkd_eq, ht.1.ne', ↓reduceIte]; field_simp [ht.1.ne', hτ.ne']
  rw [hu_eq, hv_eq]
  by_cases hhw : obsWeight W d * (k d / τ) = 0
  · simp [hhw]
  · have hhw_pos : 0 < obsWeight W d * (k d / τ) :=
      lt_of_le_of_ne (mul_nonneg (obsWeight_nonneg W d) (div_nonneg (hk0 d) hτ.le)) (Ne.symm hhw)
    have hw_ne : obsWeight W d ≠ 0 := left_ne_zero_of_mul hhw_pos.ne'
    have hk_ne : k d ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hhw_pos.ne')
    have hu_pos : 0 < obsWeight W d * (k d / τ) * (1 + regRho Λ c t) :=
      mul_pos hhw_pos (by linarith)
    have hv_pos : 0 < obsWeight W d * (k d / τ) * regRho Λ c t := mul_pos hhw_pos hρ_pos
    have hne : obsWeight W d * (k d / τ) * (1 + regRho Λ c t) ≠
        obsWeight W d * (k d / τ) * regRho Λ c t := by nlinarith
    have hdiv_arg : (obsWeight W d * (k d / τ) * (1 + regRho Λ c t)) /
        (obsWeight W d * (k d / τ) * regRho Λ c t) = 1 + 1 / regRho Λ c t := by
      field_simp [hw_ne, hk_ne, hρ_pos.ne', hτ.ne']; ring
    have hsub : obsWeight W d * (k d / τ) * (1 + regRho Λ c t) -
        obsWeight W d * (k d / τ) * regRho Λ c t = obsWeight W d * (k d / τ) := by ring
    simp only [sectorMobility_def, sectorEPDensity_def, hne, ↓reduceIte, hu_pos, hv_pos, and_self]
    rw [hsub, hdiv_arg]; exact ⟨rfl, rfl⟩

/-- **Theorem 5 (Explicit protocol under a uniform finite rate cap)**:
given $0 \le k_d \le \kappa < 1$, $q = q(k) > 0$, $F = q / \mathsf{B}$, $c = (e^F - 1)^{-1}$, and
$\Lambda > c / \tau$, $\Lambda \ge \frac{\kappa(1 + c)}{\tau(1 - \kappa)}$, the explicit linear
protocol `(regTraj τ k, regRatePlus τ Λ c k, regRateMinus Λ c k)` is admissible, reaches `k`
exactly at `τ`, has strictly positive finite rates on all active sectors, satisfies
$\mathcal{M} \le \mathsf{B}$ and $\Sigma = q^2 / \mathsf{B} + \frac{q}{\tau \Lambda} \ln(1 + c)$,
and bounds the endpoint protocol infimum $C_\Lambda(K)$. -/
theorem explicit_finite_cap_protocol [Fintype D] (W : DiscreteChannel Bool D) {τ B Λ κ : ℝ}
    {k : D → ℝ} (hτ : 0 < τ) (hB : 0 < B) (hκ1 : κ < 1)
    (hk0 : ∀ d : D, 0 ≤ k d) (hkκ : ∀ d : D, k d ≤ κ)
    (hq : 0 < encoderMass W k)
    (hΛ1 : (Real.exp (encoderMass W k / B) - 1)⁻¹ / τ < Λ)
    (hΛ2 : κ * (1 + (Real.exp (encoderMass W k / B) - 1)⁻¹) / (τ * (1 - κ)) ≤ Λ) :
    let q := encoderMass W k
    let F := q / B
    let c := (Real.exp F - 1)⁻¹
    let x := regTraj τ k
    let rPlus := regRatePlus τ Λ c k
    let rMinus := regRateMinus Λ c k
    IsAdmissibleProtocol τ Λ x rPlus rMinus ∧
      (∀ d : D, x d τ = k d) ∧
      (∀ d : D, ∀ t ∈ Icc (0 : ℝ) τ, 0 < k d → 0 < rPlus d t ∧ 0 < rMinus d t) ∧
      totalMobility W τ x rPlus rMinus ≤ B ∧
      totalEP W τ x rPlus rMinus =
        ENNReal.ofReal (q ^ 2 / B + q / (τ * Λ) * Real.log (1 + c)) ∧
      ENNReal.ofReal (q ^ 2 / B) ≤ endpointMinEP W τ B Λ k ∧
      endpointMinEP W τ B Λ k ≤ ENNReal.ofReal (q ^ 2 / B + q / (τ * Λ) * Real.log (1 + c)) := by
  dsimp only
  set q := encoderMass W k; set F := q / B; set c := (Real.exp F - 1)⁻¹
  set x := regTraj τ k; set rPlus := regRatePlus τ Λ c k; set rMinus := regRateMinus Λ c k
  have hF_pos : 0 < F := div_pos hq hB
  have hc_pos : 0 < c := inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hF_pos))
  have hΛ_pos : 0 < Λ := (div_pos hc_pos hτ).trans hΛ1
  obtain ⟨hadm, hactive⟩ := isAdmissibleProtocol_reg hτ hΛ_pos hc_pos hκ1 hk0 hkκ hΛ2
  have h1c_log : Real.log (1 + 1 / c) = F := by
    have h1c : 1 + 1 / c = Real.exp F := by dsimp [c]; rw [one_div, inv_inv]; ring
    rw [h1c, Real.log_exp]
  have hlog_force_ge_F : ∀ t ∈ Ioc (0 : ℝ) τ, F ≤ Real.log (1 + 1 / regRho Λ c t) := fun t ht ↦ by
    have hρ_pos : 0 < regRho Λ c t := lt_min (mul_pos hΛ_pos ht.1) hc_pos
    rw [← h1c_log]
    exact Real.log_le_log (by linarith [div_pos one_pos hc_pos])
      (by linarith [one_div_le_one_div_of_le hρ_pos (min_le_right (Λ * t) c)])
  have hmob_eq : ∀ t ∈ Ioc (0 : ℝ) τ,
      mobilityRate W x rPlus rMinus t = (q / τ) / Real.log (1 + 1 / regRho Λ c t) := fun t ht ↦ by
    rw [mobilityRate_def,
      Finset.sum_congr rfl fun d _ ↦ (reg_sector_terms hτ hΛ_pos hc_pos hκ1 hk0 hkκ W d ht).1]
    dsimp [q]; rw [encoderMass_def, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hmob_le_B : totalMobility W τ x rPlus rMinus ≤ B := by
    rw [totalMobility_def, intervalIntegral.integral_of_le hτ.le]
    have hconst : B = ∫ _ in Ioc (0 : ℝ) τ, (B / τ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hτ.le, smul_eq_mul]; field_simp [hτ.ne']
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_mobilityRate W hadm)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_
    rw [hmob_eq t ht]
    calc (q / τ) / Real.log (1 + 1 / regRho Λ c t)
        ≤ (q / τ) / F := div_le_div_of_nonneg_left (div_nonneg hq.le hτ.le) hF_pos
          (hlog_force_ge_F t ht)
      _ = B / τ := by dsimp [F]; field_simp [hq.ne', hB.ne', hτ.ne']
  have hep_point : ∀ t ∈ Ioc (0 : ℝ) τ,
      epRate W x rPlus rMinus t = ENNReal.ofReal ((q / τ) * Real.log (1 + 1 / regRho Λ c t)) :=
    fun t ht ↦ by
      have hf_nonneg := (hF_pos.trans_le (hlog_force_ge_F t ht)).le
      rw [epRate_def,
        Finset.sum_congr rfl fun d _ ↦ (reg_sector_terms hτ hΛ_pos hc_pos hκ1 hk0 hkκ W d ht).2,
        ← ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ mul_nonneg
          (mul_nonneg (obsWeight_nonneg W d) (div_nonneg (hk0 d) hτ.le)) hf_nonneg)]
      dsimp [q]; rw [encoderMass_def, Finset.sum_div, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun d _ ↦ by ring
  have ht0_lt_τ : c / Λ < τ :=
    (div_lt_iff₀ hΛ_pos).mpr (by have := (div_lt_iff₀ hτ).mp hΛ1; linarith)
  obtain ⟨hint_log1, hint_val1⟩ := log_one_add_inv_mul_props hΛ_pos hc_pos
  have hint_piece1 :
      IntervalIntegrable (fun t ↦ Real.log (1 + 1 / regRho Λ c t)) volume 0 (c / Λ) :=
    hint_log1.congr fun t ht ↦ by
      rw [uIoc_of_le (div_nonneg hc_pos.le hΛ_pos.le)] at ht
      rw [regRho_def, min_eq_left ((le_div_iff₀' hΛ_pos).mp ht.2)]
  have hint_piece2 :
      IntervalIntegrable (fun t ↦ Real.log (1 + 1 / regRho Λ c t)) volume (c / Λ) τ :=
    (intervalIntegrable_const (c := Real.log (1 + 1 / c))).congr fun t ht ↦ by
      rw [uIoc_of_le ht0_lt_τ.le] at ht
      rw [regRho_def, min_eq_right ((div_le_iff₀' hΛ_pos).mp ht.1.le)]
  have hint_all :
      IntegrableOn (fun t ↦ (q / τ) * Real.log (1 + 1 / regRho Λ c t)) (Ioc (0 : ℝ) τ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).mp
      ((hint_piece1.trans hint_piece2).const_mul (q / τ))
  have hep_eq : totalEP W τ x rPlus rMinus =
      ENNReal.ofReal (q ^ 2 / B + q / (τ * Λ) * Real.log (1 + c)) := by
    rw [totalEP_def, lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hep_point),
      ← ofReal_integral_eq_lintegral_ofReal hint_all ((ae_restrict_mem measurableSet_Ioc).mono
        fun t ht ↦ mul_nonneg (div_nonneg hq.le hτ.le) (hF_pos.trans_le (hlog_force_ge_F t ht)).le)]
    congr 1
    rw [← intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals hint_piece1 hint_piece2,
      intervalIntegral.integral_congr (f := fun t ↦ Real.log (1 + 1 / regRho Λ c t))
        (g := fun t ↦ Real.log (1 + 1 / (Λ * t))) fun t ht ↦ by
          dsimp only; rw [uIcc_of_le (div_nonneg hc_pos.le hΛ_pos.le)] at ht
          rw [regRho_def, min_eq_left ((le_div_iff₀' hΛ_pos).mp ht.2)],
      intervalIntegral.integral_congr (f := fun t ↦ Real.log (1 + 1 / regRho Λ c t))
        (g := fun _ ↦ F) fun t ht ↦ by
          dsimp only; rw [uIcc_of_le ht0_lt_τ.le] at ht
          rw [regRho_def, min_eq_right ((div_le_iff₀' hΛ_pos).mp ht.1), h1c_log],
      hint_val1, h1c_log, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [F]; field_simp [hτ.ne', hΛ_pos.ne', hB.ne']; ring
  exact ⟨hadm, fun d ↦ regTraj_right hτ.ne' k d, hactive, hmob_le_B, hep_eq,
    le_endpointMinEP fun _ _ _ hadm' hend' hmob' ↦ by
      have hbd := (discrete_transport_bound W hadm').2 hB hmob'; rwa [hend'] at hbd,
    hep_eq ▸ endpointMinEP_le_of_feasible hadm (funext fun d ↦ regTraj_right hτ.ne' k d) hmob_le_B⟩

end ExplicitFiniteCapProtocol

section DirectFiniteCapGap

private lemma bool_encoder_le_two_mul_mass {k : Bool → ℝ} (hk : IsEncoder k) (b : Bool) :
    k b ≤ 2 * encoderMass directObsChannel k := by
  rw [encoderMass_directObsChannel, directMass_def]
  have h0 := hk.nonneg false; have h1 := hk.nonneg true; cases b <;> linarith

private lemma exists_direct_reg_witness {τ B Λ q : ℝ} {k : Bool → ℝ}
    (hτ : 0 < τ) (hB : 0 < B) (hq0 : 0 < q) (hq_half : q < 1 / 2)
    (hk : IsEncoder k) (hmass : encoderMass directObsChannel k = q)
    (hΛ1 : (Real.exp (q / B) - 1)⁻¹ / τ < Λ)
    (hΛ2 : (2 * q) * (1 + (Real.exp (q / B) - 1)⁻¹) / (τ * (1 - 2 * q)) ≤ Λ) :
    ∃ (x rP rM : Bool → ℝ → ℝ) (hadm : IsAdmissibleProtocol τ Λ x rP rM),
      encoderChannel (fun b ↦ x b τ) (isEncoder_terminalTraj hadm) = encoderChannel k hk ∧
      totalMobility directObsChannel τ x rP rM ≤ B ∧
      totalEP directObsChannel τ x rP rM =
        ENNReal.ofReal (q ^ 2 / B + q / (τ * Λ) * Real.log (1 + (Real.exp (q / B) - 1)⁻¹)) := by
  obtain ⟨hadm, hend, _, hmob, hep, _, _⟩ := explicit_finite_cap_protocol
    directObsChannel hτ hB (by linarith : 2 * q < 1) hk.nonneg
    (fun b ↦ hmass ▸ bool_encoder_le_two_mul_mass hk b)
    (hmass.symm ▸ hq0) (hmass.symm ▸ hΛ1) (hmass.symm ▸ hΛ2)
  exact ⟨_, _, _, hadm, by congr 1; exact funext hend, hmob, hmass ▸ hep⟩

/-- **Corollary 7 (Finite-cap strict physical gap)**:
under direct observation $D = Y$ and $0 < \varepsilon < 1/2$, with $q_T = 1/2 - \varepsilon$,
$q_I = q_\varepsilon$, and $c_I = (e^{q_I / \mathsf{B}} - 1)^{-1}$, whenever the finite-rate
thresholds of Theorem 5 hold for both $(0, 2 q_I)$ and $(0, 2 q_T)$ and
$\Lambda > \frac{\mathsf{B} q_I \ln(1 + c_I)}{\tau (q_T^2 - q_I^2)}$, both task and information
control problems are feasible and
$C_{T,\Lambda}(\varepsilon) - C_{I,\Lambda}(R(\varepsilon)) \ge \frac{q_T^2 - q_I^2}{\mathsf{B}} -
\frac{q_I \ln(1 + c_I)}{\tau \Lambda} > 0$. -/
theorem direct_finite_cap_physical_gap {ε τ B Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hτ : 0 < τ) (hB : 0 < B)
    (hΛ_I1 : (Real.exp (directInfoOptCost ε / B) - 1)⁻¹ / τ < Λ)
    (hΛ_I2 : (2 * directInfoOptCost ε) * (1 + (Real.exp (directInfoOptCost ε / B) - 1)⁻¹) /
      (τ * (1 - 2 * directInfoOptCost ε)) ≤ Λ)
    (hΛ_T1 : (Real.exp ((1 / 2 - ε) / B) - 1)⁻¹ / τ < Λ)
    (hΛ_T2 : (2 * (1 / 2 - ε)) * (1 + (Real.exp ((1 / 2 - ε) / B) - 1)⁻¹) /
      (τ * (1 - 2 * (1 / 2 - ε))) ≤ Λ)
    (hΛ_strict : B * directInfoOptCost ε *
      Real.log (1 + (Real.exp (directInfoOptCost ε / B) - 1)⁻¹) /
      (τ * ((1 / 2 - ε) ^ 2 - (directInfoOptCost ε) ^ 2)) < Λ) :
    let qT := 1 / 2 - ε
    let qI := directInfoOptCost ε
    let cI := (Real.exp (qI / B) - 1)⁻¹
    let gap := (qT ^ 2 - qI ^ 2) / B - qI * Real.log (1 + cI) / (τ * Λ)
    taskMinEP directObsChannel τ B Λ ε < ⊤ ∧
      infoMinEP directObsChannel τ B Λ (rateDistortion ε) < ⊤ ∧
      ENNReal.ofReal (qT ^ 2 / B) ≤ taskMinEP directObsChannel τ B Λ ε ∧
      infoMinEP directObsChannel τ B Λ (rateDistortion ε) ≤
        ENNReal.ofReal (qI ^ 2 / B + qI / (τ * Λ) * Real.log (1 + cI)) ∧
      0 < gap ∧
      gap ≤ (taskMinEP directObsChannel τ B Λ ε).toReal -
        (infoMinEP directObsChannel τ B Λ (rateDistortion ε)).toReal ∧
      ENNReal.ofReal gap ≤
        taskMinEP directObsChannel τ B Λ ε -
          infoMinEP directObsChannel τ B Λ (rateDistortion ε) := by
  dsimp only
  set qT := 1 / 2 - ε; set qI := directInfoOptCost ε
  set cI := (Real.exp (qI / B) - 1)⁻¹; set cT := (Real.exp (qT / B) - 1)⁻¹
  have hε_mem : ε ∈ Icc (0 : ℝ) (1 / 2) := ⟨hε0.le, hε1.le⟩
  have hqI_oo := directInfoOptCost_mem_Ioo hε0 hε1
  have hqI_lt_qT := directInfoOptCost_lt_half_sub hε0 hε1
  have hqT_pos : 0 < qT := by dsimp [qT]; linarith
  have hqT_lt_half : qT < 1 / 2 := by dsimp [qT]; linarith
  have hdiff_pos : 0 < qT ^ 2 - qI ^ 2 := by
    change 0 < (1 / 2 - ε) ^ 2 - (directInfoOptCost ε) ^ 2; nlinarith [hqI_oo.1, hqI_lt_qT]
  have hΛ_pos : 0 < Λ :=
    (div_pos (inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hqT_pos hB)))) hτ).trans
      hΛ_T1
  have hI_props := directInfoOptEncoder_props hε_mem
  obtain ⟨_, _, _, hadm_I, hch_I, hmob_I, hep_I⟩ := exists_direct_reg_witness hτ hB
    hqI_oo.1 (hqI_lt_qT.trans hqT_lt_half) (isEncoder_directInfoOptEncoder hε_mem)
    hI_props.2.2 hΛ_I1 hΛ_I2
  have hinfo_upper : infoMinEP directObsChannel τ B Λ (rateDistortion ε) ≤
      ENNReal.ofReal (qI ^ 2 / B + qI / (τ * Λ) * Real.log (1 + cI)) :=
    hep_I ▸ infoMinEP_le_of_feasible hadm_I
      (by rw [mem_infoFeasible_iff, hch_I, hI_props.2.1]) hmob_I
  have hT_props := directTaskOptEncoder_props hε0.le hε1.le
  obtain ⟨_, _, _, hadm_T, hch_T, hmob_T, hep_T⟩ := exists_direct_reg_witness hτ hB
    hqT_pos hqT_lt_half (isEncoder_directTaskOptEncoder hε0.le hε1.le)
    hT_props.2.2 hΛ_T1 hΛ_T2
  have htask_upper : taskMinEP directObsChannel τ B Λ ε ≤
      ENNReal.ofReal (qT ^ 2 / B + qT / (τ * Λ) * Real.log (1 + cT)) :=
    hep_T ▸ taskMinEP_le_of_feasible hadm_T
      (by rw [mem_taskFeasible_iff, hch_T, hT_props.1]) hmob_T
  have htask_lower : ENNReal.ofReal (qT ^ 2 / B) ≤ taskMinEP directObsChannel τ B Λ ε := by
    refine le_taskMinEP fun x rP rM hadm htask hmob ↦ ?_
    rw [mem_taskFeasible_iff, bayesRisk_directObsChannel, directRisk_def,
      encoderProb_encoderChannel_apply, encoderProb_encoderChannel_apply] at htask
    have ha0 := hadm.traj_nonneg false ⟨hτ.le, le_rfl⟩
    have hb0 := hadm.traj_nonneg true ⟨hτ.le, le_rfl⟩
    have habs : 1 - 2 * ε ≤ |x true τ - x false τ| := by linarith
    have hab_le : |x true τ - x false τ| ≤ x false τ + x true τ := by
      rw [abs_le]; constructor <;> linarith
    have hmass_ge : qT ≤ encoderMass directObsChannel (fun b ↦ x b τ) := by
      rw [encoderMass_directObsChannel, directMass_def]; dsimp [qT]; linarith
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by nlinarith) hB.le)).trans
      ((discrete_transport_bound directObsChannel hadm).2 hB hmob)
  have htask_lt_top := htask_upper.trans_lt ENNReal.ofReal_lt_top
  have hinfo_lt_top := hinfo_upper.trans_lt ENNReal.ofReal_lt_top
  have hcI_pos : 0 < cI := inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hqI_oo.1 hB)))
  have hlog_pos : 0 < Real.log (1 + cI) := Real.log_pos (by linarith)
  have hgap_pos : 0 < (qT ^ 2 - qI ^ 2) / B - qI * Real.log (1 + cI) / (τ * Λ) := by
    have hmul := (div_lt_iff₀ (mul_pos hτ hdiff_pos)).mp hΛ_strict
    rw [sub_pos, div_lt_div_iff₀ (mul_pos hτ hΛ_pos) hB]; nlinarith
  have htoReal_T : qT ^ 2 / B ≤ (taskMinEP directObsChannel τ B Λ ε).toReal := by
    simpa [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg qT) hB.le)] using
      ENNReal.toReal_mono htask_lt_top.ne htask_lower
  have htoReal_I : (infoMinEP directObsChannel τ B Λ (rateDistortion ε)).toReal ≤
      qI ^ 2 / B + qI / (τ * Λ) * Real.log (1 + cI) := by
    have hpos : 0 ≤ qI ^ 2 / B + qI / (τ * Λ) * Real.log (1 + cI) :=
      add_nonneg (div_nonneg (sq_nonneg qI) hB.le)
        (mul_nonneg (div_nonneg hqI_oo.1.le (mul_pos hτ hΛ_pos).le) hlog_pos.le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinfo_upper).trans_eq
      (ENNReal.toReal_ofReal hpos)
  have hreal_gap : (qT ^ 2 - qI ^ 2) / B - qI * Real.log (1 + cI) / (τ * Λ) ≤
      (taskMinEP directObsChannel τ B Λ ε).toReal -
        (infoMinEP directObsChannel τ B Λ (rateDistortion ε)).toReal := by
    have halg : (qT ^ 2 - qI ^ 2) / B - qI * Real.log (1 + cI) / (τ * Λ) =
        qT ^ 2 / B - (qI ^ 2 / B + qI / (τ * Λ) * Real.log (1 + cI)) := by ring
    linarith
  have henn_gap : ENNReal.ofReal ((qT ^ 2 - qI ^ 2) / B - qI * Real.log (1 + cI) / (τ * Λ)) ≤
      taskMinEP directObsChannel τ B Λ ε - infoMinEP directObsChannel τ B Λ (rateDistortion ε) := by
    have hinfo_le_task :=
      (ENNReal.toReal_le_toReal hinfo_lt_top.ne htask_lt_top.ne).mp (by linarith)
    rw [← ENNReal.ofReal_toReal htask_lt_top.ne, ← ENNReal.ofReal_toReal hinfo_lt_top.ne,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hreal_gap
  exact ⟨htask_lt_top, hinfo_lt_top, htask_lower, hinfo_upper, hgap_pos, hreal_gap, henn_gap⟩

private lemma nonneg_at_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Icc 0 u)) (hderiv : ∀ x ∈ Ioo 0 u, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Ioo 0 u, 0 ≤ f' x) : 0 ≤ f u := by
  have hint : interior (Icc (0 : ℝ) u) = Ioo 0 u := interior_Icc
  have hmono : MonotoneOn f (Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
      (fun x hx ↦ (hderiv x (hint ▸ hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [hint] at hx; rw [(hderiv x hx).deriv]; exact hnonneg x hx
  linarith [hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0]

private lemma continuousOn_log_add_sub_log_sub {u : ℝ} (hu1 : u < 1) :
    ContinuousOn (fun x : ℝ ↦ Real.log (1 + x) - Real.log (1 - x)) (Icc 0 u) :=
  (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn fun x hx ↦ by
    rcases mem_Icc.mp hx with ⟨hx0, _⟩; exact (by linarith : (0 : ℝ) < 1 + x).ne').sub
    (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn fun x hx ↦ by
      rcases mem_Icc.mp hx with ⟨_, hxu⟩; exact (by linarith : (0 : ℝ) < 1 - x).ne')

private lemma two_mul_add_two_thirds_cube_le_log_div {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + 2 / 3 * u ^ 3 ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - (2 * x + 2 / 3 * x ^ 3)
  have h0 : 0 ≤ g u := nonneg_at_of_hasDerivAt_nonneg
    (f' := fun x ↦ 2 * x ^ 4 / ((1 + x) * (1 - x))) hu0 (by simp [g])
    ((continuousOn_log_add_sub_log_sub hu1).sub (by fun_prop))
    (fun x hx ↦ by
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have h1mx : 0 < 1 - x := by linarith [hx.2, hu1]
      have h1 := (Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_id x).const_add (1 : ℝ))
      have h2 := (Real.hasDerivAt_log h1mx.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
      have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t + 2 / 3 * t ^ 3) (2 + 2 * x ^ 2) x :=
        (((hasDerivAt_id x).const_mul 2).add ((hasDerivAt_pow 3 x).const_mul (2 / 3))).congr_deriv
          (by norm_num; ring)
      refine ((h1.sub h2).sub h3).congr_deriv ?_; field_simp [h1x.ne', h1mx.ne']; ring)
    (fun x hx ↦ div_nonneg (by positivity)
      (mul_pos (by linarith [hx.1]) (by linarith [hx.2, hu1])).le)
  dsimp [g] at h0; rw [Real.log_div (by linarith) (by linarith)]; linarith

private lemma log_div_le_five_term {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * u + 2 / 3 * u ^ 3 + 2 * u ^ 5 / (5 * (1 - u ^ 2)) := by
  let h : ℝ → ℝ := fun x ↦
    2 * x + 2 / 3 * x ^ 3 + 2 * x ^ 5 / (5 * (1 - x ^ 2)) - (Real.log (1 + x) - Real.log (1 - x))
  have h0 : 0 ≤ h u := nonneg_at_of_hasDerivAt_nonneg
    (f' := fun x ↦ 4 * x ^ 6 / (5 * (1 - x ^ 2) ^ 2)) hu0 (by simp [h])
    ((((by fun_prop : Continuous (fun x : ℝ ↦ 2 * x + 2 / 3 * x ^ 3)).continuousOn).add
      ((by fun_prop : Continuous (fun x : ℝ ↦ 2 * x ^ 5)).continuousOn.div
        (by fun_prop : Continuous (fun x : ℝ ↦ 5 * (1 - x ^ 2))).continuousOn fun x hx ↦ by
          rcases mem_Icc.mp hx with ⟨hx0, hxu⟩; have : x ^ 2 < 1 := by nlinarith
          exact (by linarith : (0 : ℝ) < 5 * (1 - x ^ 2)).ne')).sub
      (continuousOn_log_add_sub_log_sub hu1))
    (fun x hx ↦ by
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have h1mx : 0 < 1 - x := by linarith [hx.2, hu1]
      have hxsq : x ^ 2 < 1 := by nlinarith [hx.1, hx.2, hu1]
      have h1x2 : 1 - x ^ 2 ≠ 0 := by linarith
      have h5x2 : 5 * (1 - x ^ 2) ≠ 0 := by linarith
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t + 2 / 3 * t ^ 3) (2 + 2 * x ^ 2) x :=
        (((hasDerivAt_id x).const_mul 2).add ((hasDerivAt_pow 3 x).const_mul (2 / 3))).congr_deriv
          (by norm_num; ring)
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 5) (10 * x ^ 4) x :=
        ((hasDerivAt_pow 5 x).const_mul 2).congr_deriv (by norm_num; ring)
      have hb : HasDerivAt (fun t : ℝ ↦ 5 * (1 - t ^ 2)) (-10 * x) x :=
        (((hasDerivAt_pow 2 x).const_sub 1).const_mul 5).congr_deriv (by norm_num; ring)
      have h3 := (Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_id x).const_add (1 : ℝ))
      have h4 := (Real.hasDerivAt_log h1mx.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
      refine (((h1.add (ha.div hb (by positivity))).sub (h3.sub h4))).congr_deriv ?_
      field_simp [h1x.ne', h1mx.ne', h1x2, h5x2]; ring)
    (fun x _ ↦ div_nonneg (by positivity) (by positivity))
  dsimp [h] at h0; rw [Real.log_div (by linarith) (by linarith)]; linarith

private lemma log_rat_bounds {r : ℝ} (hr : 1 < r) :
    2 * ((r - 1) / (r + 1)) + 2 / 3 * ((r - 1) / (r + 1)) ^ 3 ≤ Real.log r ∧
      Real.log r ≤ 2 * ((r - 1) / (r + 1)) + 2 / 3 * ((r - 1) / (r + 1)) ^ 3 +
        2 * ((r - 1) / (r + 1)) ^ 5 / (5 * (1 - ((r - 1) / (r + 1)) ^ 2)) := by
  set u := (r - 1) / (r + 1)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr_eq : (1 + u) / (1 - u) = r := by dsimp [u]; field_simp [show r + 1 ≠ 0 by linarith]; ring
  rw [← hr_eq]
  exact ⟨two_mul_add_two_thirds_cube_le_log_div hu0 hu1, log_div_le_five_term hu0 hu1⟩

/-- **Concrete finite-cap certificate at $\varepsilon = 0.25$, $\tau = \mathsf{B} = 1$,
$\Lambda = 30$**: for direct observation at $\varepsilon = 1/4$, unit duration and mobility budget,
and rate cap $\Lambda = 30$, $q_I \in [0.1645, 0.1651]$, $C_{I,30}(R(1/4)) \le 0.0384$,
$C_{T,30}(1/4) \ge 0.0625$, and $C_{T,30}(1/4) - C_{I,30}(R(1/4)) \ge 0.0241 > 0$. -/
theorem direct_finite_cap_certificate_quarter :
    let qI := directInfoOptCost (1 / 4)
    (1645 / 10000 : ℝ) ≤ qI ∧ qI ≤ 1651 / 10000 ∧
      taskMinEP directObsChannel 1 1 30 (1 / 4) < ⊤ ∧
      infoMinEP directObsChannel 1 1 30 (rateDistortion (1 / 4)) < ⊤ ∧
      ENNReal.ofReal (1 / 16) ≤ taskMinEP directObsChannel 1 1 30 (1 / 4) ∧
      infoMinEP directObsChannel 1 1 30 (rateDistortion (1 / 4)) ≤
        ENNReal.ofReal (384 / 10000) ∧
      (241 / 10000 : ℝ) ≤ (taskMinEP directObsChannel 1 1 30 (1 / 4)).toReal -
        (infoMinEP directObsChannel 1 1 30 (rateDistortion (1 / 4))).toReal := by
  dsimp only
  have hl2_lo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl32 := log_rat_bounds (by norm_num : (1 : ℝ) < 3 / 2)
  have hl43 := log_rat_bounds (by norm_num : (1 : ℝ) < 4 / 3)
  norm_num at hl32 hl43
  have hl3_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hR_eq : rateDistortion (1 / 4) = 3 / 4 * Real.log 3 - Real.log 2 := by
    rw [rateDistortion_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hR_lo : (13071 / 100000 : ℝ) ≤ rateDistortion (1 / 4) := by linarith
  have hR_hi : rateDistortion (1 / 4) ≤ (13082 / 100000 : ℝ) := by linarith
  have hphi_formula : ∀ q : ℝ, 0 < q → q < 1 / 2 →
      directInfoBoundary q =
        q * Real.log 2 + (1 - q) * Real.log ((1 - q)⁻¹) -
          (1 / 2 - q) * Real.log ((1 - 2 * q)⁻¹) := fun q hq0 _ ↦ by
    rw [directInfoBoundary_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [Real.log_mul (by norm_num) hq0.ne', Real.log_inv, Real.log_inv]; ring
  have hphi_lo_hi : directInfoBoundary (1645 / 10000) ≤ rateDistortion (1 / 4) := by
    rw [hphi_formula (1645 / 10000) (by norm_num) (by norm_num)]
    have hb1 := log_rat_bounds (by norm_num : (1 : ℝ) < ((1 : ℝ) - 1645 / 10000)⁻¹)
    have hb2 := log_rat_bounds (by norm_num : (1 : ℝ) < ((1 : ℝ) - 2 * (1645 / 10000))⁻¹)
    norm_num at hb1 hb2; linarith
  have hphi_hi_lo : rateDistortion (1 / 4) ≤ directInfoBoundary (1651 / 10000) := by
    rw [hphi_formula (1651 / 10000) (by norm_num) (by norm_num)]
    have hb1 := log_rat_bounds (by norm_num : (1 : ℝ) < ((1 : ℝ) - 1651 / 10000)⁻¹)
    have hb2 := log_rat_bounds (by norm_num : (1 : ℝ) < ((1 : ℝ) - 2 * (1651 / 10000))⁻¹)
    norm_num at hb1 hb2; linarith
  have hε_mem : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  set qI := directInfoOptCost (1 / 4); have hqI_mem := directInfoOptCost_mem_Icc hε_mem
  have hqI_lo : (1645 / 10000 : ℝ) ≤ qI := by
    by_contra hlt; push Not at hlt
    have hst := directInfoBoundary_strictMonoOn ⟨hqI_mem.1, hlt.le.trans (by norm_num)⟩
      ⟨by norm_num, by norm_num⟩ hlt
    rw [directInfoBoundary_directInfoOptCost hε_mem] at hst; linarith
  have hqI_hi : qI ≤ (1651 / 10000 : ℝ) :=
    directInfoOptCost_le_of_rateDistortion_le hε_mem ⟨by norm_num, by norm_num⟩ hphi_hi_lo
  have hexp_qI_lo : (11645 / 10000 : ℝ) ≤ Real.exp qI := by linarith [Real.add_one_le_exp qI]
  have hcI_pos : 0 < (Real.exp (qI / 1) - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  have hcI_le : (Real.exp (qI / 1) - 1)⁻¹ ≤ 10000 / 1645 := by
    rw [div_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hexp_qT_lo : (5 / 4 : ℝ) ≤ Real.exp ((1 / 2 - 1 / 4) / 1) := by
    linarith [Real.add_one_le_exp ((1 / 2 - 1 / 4) / 1)]
  have hcT_le : (Real.exp ((1 / 2 - 1 / 4) / 1) - 1)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hlog1cI_le : Real.log (1 + (Real.exp (qI / 1) - 1)⁻¹) ≤ 7 * (2877 / 10000) := by
    calc Real.log (1 + (Real.exp (qI / 1) - 1)⁻¹) ≤ Real.log ((4 / 3 : ℝ) ^ 7) :=
          Real.log_le_log (by linarith) (by linarith)
      _ = 7 * Real.log (4 / 3) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 7 * (2877 / 10000) := by linarith [hl43.2]
  obtain ⟨ht_top, hi_top, ht_low, hi_up, _, hgap_real, _⟩ := direct_finite_cap_physical_gap
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by linarith : (Real.exp (qI / 1) - 1)⁻¹ / 1 < 30)
    (by rw [div_le_iff₀ (by nlinarith)]; nlinarith)
    (by linarith : (Real.exp ((1 / 2 - 1 / 4) / 1) - 1)⁻¹ / 1 < 30)
    (by rw [div_le_iff₀ (by norm_num)]; linarith)
    (by rw [div_lt_iff₀ (by nlinarith)]; nlinarith)
  have hupper_num : qI ^ 2 / 1 + qI / (1 * 30) * Real.log (1 + (Real.exp (qI / 1) - 1)⁻¹) ≤
      384 / 10000 := by nlinarith
  have hgap_num : (241 / 10000 : ℝ) ≤ ((1 / 2 - 1 / 4) ^ 2 - qI ^ 2) / 1 -
      qI * Real.log (1 + (Real.exp (qI / 1) - 1)⁻¹) / (1 * 30) := by nlinarith
  refine ⟨hqI_lo, hqI_hi, ht_top, hi_top, ?_, hi_up.trans (ENNReal.ofReal_le_ofReal hupper_num),
    hgap_num.trans hgap_real⟩
  convert ht_low using 2; norm_num

end DirectFiniteCapGap
section EntropyProductionAndHeat
variable {D : Type*}
/-- Conditional memory entropy $H(M \mid D) = \Delta H(D, M) = \sum_d w_d h_2(k_d)$ in nats. -/
def condMemoryEntropy [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) : ℝ :=
  ∑ d : D, obsWeight W d * Real.binEntropy (k d)
lemma condMemoryEntropy_def [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) :
    condMemoryEntropy W k = ∑ d : D, obsWeight W d * Real.binEntropy (k d) := by rfl
/-- Marginal memory entropy $H(M) = \Delta H(M) = h_2(q(k))$ in nats. -/
def memoryEntropy [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) : ℝ :=
  Real.binEntropy (encoderMass W k)
lemma memoryEntropy_def [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) :
    memoryEntropy W k = Real.binEntropy (encoderMass W k) := by rfl
/-- Data--memory mutual information $I(D; M) = H(M) - H(M \mid D)$ in nats. -/
def dataMemoryMI [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) : ℝ :=
  memoryEntropy W k - condMemoryEntropy W k
lemma dataMemoryMI_def [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) :
    dataMemoryMI W k = memoryEntropy W k - condMemoryEntropy W k := by rfl

/-- Nonnegativity of `condMemoryEntropy` for any valid encoder `k`. -/
theorem condMemoryEntropy_nonneg [Fintype D] (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : 0 ≤ condMemoryEntropy W k := Finset.sum_nonneg fun d _ ↦
  mul_nonneg (obsWeight_nonneg W d) (Real.binEntropy_nonneg (hk.nonneg d) (hk.le_one d))

/-- Nonnegativity of `dataMemoryMI`: $I(D; M) \ge 0$ by concavity of binary entropy. -/
theorem dataMemoryMI_nonneg [Fintype D] (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : 0 ≤ dataMemoryMI W k := by
  rw [dataMemoryMI_def, memoryEntropy_def, condMemoryEntropy_def, encoderMass_def]
  have hconc := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := Finset.univ)
    (w := obsWeight W) (p := k) (fun d _ ↦ obsWeight_nonneg W d) (obsWeight_sum_eq_one W)
    (fun d _ ↦ ⟨hk.nonneg d, hk.le_one d⟩)
  simp only [smul_eq_mul] at hconc; linarith

/-- Data processing inequality $I(Y; M) \le I(D; M)$ for the Markov chain $Y - D - M$. -/
theorem targetMI_le_dataMemoryMI [Fintype D] (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : targetMI W (encoderChannel k hk) ≤ dataMemoryMI W k := by
  rw [targetMI_encoderChannel, dataMemoryMI_def, memoryEntropy_def, condMemoryEntropy_def,
    encoderMass_sub_encoderContrast_eq, encoderMass_add_encoderContrast_eq]
  have hconc : ∀ b : Bool, ∑ d : D, (W b d).toReal * Real.binEntropy (k d) ≤
      Real.binEntropy (∑ d : D, (W b d).toReal * k d) := fun b ↦ by
    simpa [smul_eq_mul] using Real.strictConcave_binEntropy.concaveOn.le_map_sum
      (t := Finset.univ) (w := fun d ↦ (W b d).toReal) (p := k)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (W b).sum_toReal_eq_one
      (fun d _ ↦ ⟨hk.nonneg d, hk.le_one d⟩)
  have h0 := hconc false; have h1 := hconc true
  have havg : ∑ d : D, obsWeight W d * Real.binEntropy (k d) =
      ((∑ d : D, (W false d).toReal * Real.binEntropy (k d)) +
        ∑ d : D, (W true d).toReal * Real.binEntropy (k d)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ by rw [obsWeight_def]; ring
  linarith

/-- Under direct observation $D = Y$, `dataMemoryMI` coincides with `targetMI`. -/
theorem dataMemoryMI_directObsChannel {k : Bool → ℝ} (hk : IsEncoder k) :
    dataMemoryMI directObsChannel k = targetMI directObsChannel (encoderChannel k hk) := by
  rw [dataMemoryMI_def, memoryEntropy_def, condMemoryEntropy_def, targetMI_directObsChannel,
    encoderProb_encoderChannel, encoderMass_directObsChannel, directMass_def, directMI_def,
    Fintype.sum_bool, obsWeight_directObsChannel, obsWeight_directObsChannel]; ring

/-- **Section 10.3 entropy production, bath heat, and mutual information identity**:
for a bath at temperature $T > 0$ and heat $Q_{\mathrm{bath}}$ into the bath, if
$\Sigma = \Delta H(D, M) + Q_{\mathrm{bath}} / T$, then
$\Delta H(M) + Q_{\mathrm{bath}} / T = \Sigma + I(D; M)$. -/
theorem entropy_production_heat_identity [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ)
    {T ep Q_bath : ℝ} (hep : ep = condMemoryEntropy W k + Q_bath / T) :
    memoryEntropy W k + Q_bath / T = ep + dataMemoryMI W k := by rw [hep, dataMemoryMI_def]; ring

/-- Specialization of `entropy_production_heat_identity` to direct observation $D = Y$, where
$I(D; M) = I(Y; M)$. -/
theorem entropy_production_heat_identity_directObsChannel {k : Bool → ℝ} (hk : IsEncoder k)
    {T ep Q_bath : ℝ} (hep : ep = condMemoryEntropy directObsChannel k + Q_bath / T) :
    memoryEntropy directObsChannel k + Q_bath / T =
      ep + targetMI directObsChannel (encoderChannel k hk) := by
  rw [entropy_production_heat_identity directObsChannel k hep, dataMemoryMI_directObsChannel hk]

end EntropyProductionAndHeat

end Papers.arxiv_2610_00291
