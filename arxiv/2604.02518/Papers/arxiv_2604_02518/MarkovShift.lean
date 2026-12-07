module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.Filtration
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Probability.BrownianMotion.Basic
import Papers.arxiv_2604_02518.Boundary
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Markov Shift Operator, Cocycle Identity, and Filtered Brownian Property

Pathwise Markov time-shift operator `shiftSampleSpace s`, cocycle identity `capitalProcess_add_eq`,
independence from `riskFiltration s`, rational non-ruin discretization, and filtered Brownian law.

## Main declarations

* `Papers.«arxiv-2604.02518».shiftBrownian`, `shiftSampleSpace`, `shiftSampleSpace_def`,
  `brownianDriver_shiftSampleSpace`, `arrivalTime_shiftSampleSpace`,
  `arrivalTime_le_iff_lt_renewalCountNat`, `capitalProcess_add_eq`,
  `capitalProcess_pos_of_le_lt_ruinTime`, `ruinTime_eq_top_iff_shift_of_lt`.
* `Papers.«arxiv-2604.02518».measurePreserving_shiftBrownian`, `indepFun_shiftBrownian_history`,
  `restartedInterarrivals`, `measurable_restartedInterarrivals`,
  `measurePreserving_restartedInterarrivals`, `measurable_shiftSampleSpace`,
  `measure_inter_prod_eq_of_rect`, `measure_inter_inter_prod_eq_of_rect`, `indepFun_prod3_of_rect`,
  `shiftSampleSpace_rect_prob`, `shiftSampleSpace_rect_and_indep`.
* `Papers.«arxiv-2604.02518».jumpSum_eq_of_lt_nextArrival`, `ruinTime_eq_top_iff_rat_pos`,
  `isFilteredPreBrownianReal_brownianDriver_riskFiltration`.

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:existence}`):
  Markov time-shift cocycle identity, independence from $\mathcal{F}_s$, and filtered Brownian law.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

/-- Shifted sequence of unit-interval Brownian increments starting at deterministic time `s ≥ 0`. -/
def shiftBrownian (s : ℝ≥0) (x : ℕ → C(unitInterval, ℝ)) (k : ℕ) : C(unitInterval, ℝ) :=
  unitIntervalRestrict
    (fun r (y : ℕ → C(unitInterval, ℝ)) ↦
      gluedWienerProcess (s + (k : ℝ≥0) + r) y - gluedWienerProcess (s + (k : ℝ≥0)) y)
    (fun y ↦ ((continuous_gluedWienerProcess y).comp (continuous_const.add continuous_id)).sub
      continuous_const) x

/-- Shift `SampleSpace` at deterministic time `s ≥ 0`: shifted Brownian increments, restarted
exponential interarrivals, and unused jump sizes after `renewalCountNat nnInterarrival s ω`. -/
def shiftSampleSpace (s : ℝ≥0) (ω : SampleSpace) : SampleSpace :=
  (shiftBrownian s ω.1, (fun i ↦ (renewalRestart nnInterarrival s i ω : ℝ),
    fun i ↦ jumpSize ω (renewalCountNat nnInterarrival s ω + i)))

/-- Definitional unfolding of `shiftSampleSpace`. -/
theorem shiftSampleSpace_def (s : ℝ≥0) (ω : SampleSpace) :
    shiftSampleSpace s ω =
      (shiftBrownian s ω.1, (fun i ↦ (renewalRestart nnInterarrival s i ω : ℝ),
        fun i ↦ jumpSize ω (renewalCountNat nnInterarrival s ω + i))) := by rw [shiftSampleSpace]

/-- The shifted Brownian driver at `r` equals the increment `W_{s + r} - W_s`. -/
theorem brownianDriver_shiftSampleSpace (s r : ℝ≥0) (ω : SampleSpace) :
    brownianDriver (shiftSampleSpace s ω) r = brownianDriver ω (s + r) - brownianDriver ω s := by
  rw [brownianDriver_def, shiftSampleSpace_def, gluedWienerProcess_def, brownianDriver_def,
    brownianDriver_def]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (shiftBrownian s ω.1 k 1 - shiftBrownian s ω.1 k 0) =
      gluedWienerProcess (s + (N : ℝ≥0)) ω.1 - gluedWienerProcess s ω.1 := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1' : s + (N : ℝ≥0) + ⟨(1 : unitInterval).1, (1 : unitInterval).2.1⟩ =
          s + ((N + 1 : ℕ) : ℝ≥0) := by
        ext; change (s : ℝ) + (N : ℝ) + 1 = (s : ℝ) + ((N + 1 : ℕ) : ℝ); push_cast; ring
      have h0' : s + (N : ℝ≥0) + ⟨(0 : unitInterval).1, (0 : unitInterval).2.1⟩ =
          s + (N : ℝ≥0) := by ext; change (s : ℝ) + (N : ℝ) + 0 = (s : ℝ) + (N : ℝ); ring
      dsimp only [shiftBrownian]
      rw [unitIntervalRestrict_apply, unitIntervalRestrict_apply, h1', h0']; ring
  rw [hsum]
  let rem : unitInterval := ⟨(r : ℝ) - (⌊(r : ℝ)⌋₊ : ℝ),
    ⟨sub_nonneg.mpr (Nat.floor_le r.coe_nonneg),
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (r : ℝ)).le⟩⟩
  have hfl : s + (⌊(r : ℝ)⌋₊ : ℝ≥0) + ⟨rem.1, rem.2.1⟩ = s + r := by
    ext; change (s : ℝ) + (⌊(r : ℝ)⌋₊ : ℝ) + ((r : ℝ) - (⌊(r : ℝ)⌋₊ : ℝ)) = (s : ℝ) + (r : ℝ); ring
  have h0' : s + (⌊(r : ℝ)⌋₊ : ℝ≥0) + ⟨(0 : unitInterval).1, (0 : unitInterval).2.1⟩ =
      s + (⌊(r : ℝ)⌋₊ : ℝ≥0) := by
    ext; change (s : ℝ) + (⌊(r : ℝ)⌋₊ : ℝ) + 0 = (s : ℝ) + (⌊(r : ℝ)⌋₊ : ℝ); ring
  have htail : shiftBrownian s ω.1 ⌊(r : ℝ)⌋₊ rem - shiftBrownian s ω.1 ⌊(r : ℝ)⌋₊ 0 =
      gluedWienerProcess (s + r) ω.1 - gluedWienerProcess (s + (⌊(r : ℝ)⌋₊ : ℝ≥0)) ω.1 := by
    dsimp only [shiftBrownian]
    rw [unitIntervalRestrict_apply, unitIntervalRestrict_apply, hfl, h0']; ring
  rw [htail]; ring

/-- On a nonexplosive path, the `i`-th shifted arrival time satisfies `s + T'_i = T_{N_s + i}`. -/
theorem arrivalTime_shiftSampleSpace {s : ℝ≥0} {ω : SampleSpace}
    (hnonexp : Tendsto (fun n ↦ arrival nnInterarrival n ω) atTop atTop) (i : ℕ) :
    (s : ℝ) + arrivalTime (shiftSampleSpace s ω) i =
      arrivalTime ω (renewalCountNat nnInterarrival s ω + i) := by
  have harr_eq : arrivalTime (shiftSampleSpace s ω) i =
      ((arrival (renewalRestart nnInterarrival s) (i + 1) ω : ℝ≥0) : ℝ) := by
    rw [arrivalTime_def, arrival_def]; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [interarrivalTime_def, shiftSampleSpace_def]; exact max_eq_right (NNReal.coe_nonneg _)
  rw [harr_eq, ← NNReal.coe_add, add_arrival_renewalRestart hnonexp s i,
    coe_arrival_nnInterarrival_succ]

/-- On a nonexplosive path, `arrivalTime ω k ≤ s` iff `k < renewalCountNat nnInterarrival s ω`. -/
theorem arrivalTime_le_iff_lt_renewalCountNat {s : ℝ≥0} {ω : SampleSpace}
    (hnonexp : Tendsto (fun n ↦ arrival nnInterarrival n ω) atTop atTop) (k : ℕ) :
    arrivalTime ω k ≤ (s : ℝ) ↔ k < renewalCountNat nnInterarrival s ω := by
  rw [← coe_arrival_nnInterarrival_succ, NNReal.coe_le_coe, ← le_renewalCountNat_iff hnonexp,
    Nat.succ_le_iff]

/-- Pathwise flow / cocycle identity for `capitalProcess` at any deterministic time `s ≥ 0`. -/
theorem capitalProcess_add_eq (p : ModelParams) (u : ℝ) (s r : ℝ≥0) (ω : SampleSpace)
    (hnonexp : Tendsto (fun n ↦ arrival nnInterarrival n ω) atTop atTop) :
    capitalProcess p u ((s : ℝ) + (r : ℝ)) ω =
      capitalProcess p (capitalProcess p u (s : ℝ) ω) (r : ℝ) (shiftSampleSpace s ω) := by
  set ω' := shiftSampleSpace s ω
  have hgbm : ∀ v : ℝ≥0, gbmFactor p ((s : ℝ) + (v : ℝ)) ω =
      gbmFactor p (s : ℝ) ω * gbmFactor p (v : ℝ) ω' := fun v ↦ by
    rw [gbmFactor_def, gbmFactor_def, gbmFactor_def, ← Real.exp_add]; congr 1
    rw [show ((s : ℝ) + (v : ℝ)).toNNReal = s + v by ext; simp, Real.toNNReal_coe,
      Real.toNNReal_coe, brownianDriver_shiftSampleSpace s v ω]; ring
  have hint_split : ∫ v in (0 : ℝ)..((s : ℝ) + (r : ℝ)), (gbmFactor p v ω)⁻¹ =
      (∫ v in (0 : ℝ)..(s : ℝ), (gbmFactor p v ω)⁻¹) +
        (gbmFactor p (s : ℝ) ω)⁻¹ * ∫ w in (0 : ℝ)..(r : ℝ), (gbmFactor p w ω')⁻¹ := by
    have hcont : Continuous (fun v : ℝ ↦ (gbmFactor p v ω)⁻¹) :=
      (continuous_gbmFactor p ω).inv₀ fun v ↦ (gbmFactor_pos p v ω).ne'
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (s : ℝ))
      (hcont.intervalIntegrable (s : ℝ) ((s : ℝ) + (r : ℝ)))]; congr 1
    have hshift_int := intervalIntegral.integral_comp_add_right
      (fun v : ℝ ↦ (gbmFactor p v ω)⁻¹) (s : ℝ) (a := 0) (b := (r : ℝ))
    simp only [zero_add, add_comm (r : ℝ) (s : ℝ)] at hshift_int
    rw [← hshift_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [uIcc_of_le r.coe_nonneg] at hw; let w' : ℝ≥0 := ⟨w, hw.1⟩
    change (gbmFactor p ((w' : ℝ) + (s : ℝ)) ω)⁻¹ =
      (gbmFactor p (s : ℝ) ω)⁻¹ * (gbmFactor p (w' : ℝ) ω')⁻¹
    rw [add_comm (w' : ℝ) (s : ℝ), hgbm w', mul_inv]
  set n := renewalCountNat nnInterarrival s ω
  have hnonexp_real := tendsto_arrivalTime_of_nonexp hnonexp
  have hjump_split : jumpSum p ((s : ℝ) + (r : ℝ)) ω =
      jumpSum p (s : ℝ) ω + (gbmFactor p (s : ℝ) ω)⁻¹ * jumpSum p (r : ℝ) ω' := by
    have hsum1 := (summable_jumpTerm p ((s : ℝ) + (r : ℝ)) ω hnonexp_real).sum_add_tsum_nat_add n
    have hsum2 := (summable_jumpTerm p (s : ℝ) ω hnonexp_real).sum_add_tsum_nat_add n
    have hhead : (∑ k ∈ Finset.range n, if arrivalTime ω k ≤ (s : ℝ) + (r : ℝ) then
          (gbmFactor p (arrivalTime ω k) ω)⁻¹ * jumpSize ω k else 0) = jumpSum p (s : ℝ) ω := by
      rw [jumpSum_def, ← hsum2]
      have htail0 : (∑' i : ℕ, if arrivalTime ω (i + n) ≤ (s : ℝ) then
          (gbmFactor p (arrivalTime ω (i + n)) ω)⁻¹ * jumpSize ω (i + n) else 0) = 0 := by
        rw [show (fun i : ℕ ↦ if arrivalTime ω (i + n) ≤ (s : ℝ) then
            (gbmFactor p (arrivalTime ω (i + n)) ω)⁻¹ * jumpSize ω (i + n) else 0) = 0 from
          funext fun i ↦ by
            have hn : ¬ arrivalTime ω (i + n) ≤ (s : ℝ) := by
              rw [arrivalTime_le_iff_lt_renewalCountNat hnonexp]; omega
            simp [hn]]; exact tsum_zero
      rw [htail0, add_zero]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hks := (arrivalTime_le_iff_lt_renewalCountNat hnonexp k).mpr (Finset.mem_range.mp hk)
      simp [hks, hks.trans (le_add_of_nonneg_right r.coe_nonneg)]
    rw [jumpSum_def, ← hsum1, hhead]; congr 1; rw [jumpSum_def, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have harr_i : arrivalTime ω (i + n) = (s : ℝ) + arrivalTime ω' i := by
      rw [Nat.add_comm i n]; exact (arrivalTime_shiftSampleSpace hnonexp i).symm
    have hjs_i : jumpSize ω (i + n) = jumpSize ω' i := by
      simp only [ω', shiftSampleSpace_def, jumpSize_def, n, Nat.add_comm i]
    rw [harr_i, hjs_i]
    by_cases hle : arrivalTime ω' i ≤ (r : ℝ)
    · have hle' : (s : ℝ) + arrivalTime ω' i ≤ (s : ℝ) + (r : ℝ) := add_le_add_right hle _
      simp only [hle', hle, ite_true]; let ti : ℝ≥0 := ⟨arrivalTime ω' i, arrivalTime_nonneg ω' i⟩
      change (gbmFactor p ((s : ℝ) + (ti : ℝ)) ω)⁻¹ * jumpSize ω' i =
        (gbmFactor p (s : ℝ) ω)⁻¹ * ((gbmFactor p (ti : ℝ) ω')⁻¹ * jumpSize ω' i)
      rw [hgbm ti, mul_inv, mul_assoc]
    · simp [hle]
  rw [capitalProcess_def, capitalProcess_def, capitalProcess_def, ← jumpSum_def, ← jumpSum_def,
    ← jumpSum_def, hgbm r, hint_split, hjump_split]
  have hpos := (gbmFactor_pos p (s : ℝ) ω).ne'; field_simp [hpos]; ring

/-- Before `ruinTime p u ω`, `capitalProcess p u s ω` is strictly positive for all `s ≤ t`. -/
theorem capitalProcess_pos_of_le_lt_ruinTime (p : ModelParams) (u : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) (ω : SampleSpace) (ht : (t : WithTop ℝ≥0) < ruinTime p u ω) :
    0 < capitalProcess p u (s : ℝ) ω := by
  by_contra hle; push Not at hle
  have hruin_le : ruinTime p u ω ≤ (s : WithTop ℝ≥0) := by
    rw [ruinTime_def]; exact sInf_le ⟨s, rfl, hle⟩
  exact not_lt_of_ge (hruin_le.trans (WithTop.coe_le_coe.mpr hst)) ht

/-- When `s < ruinTime p u ω`, `X^u_s > 0` and non-ruin holds iff the shifted process avoids
ruin starting from `X^u_s`. -/
theorem ruinTime_eq_top_iff_shift_of_lt (p : ModelParams) (u : ℝ) (s : ℝ≥0) (ω : SampleSpace)
    (hnonexp : Tendsto (fun n ↦ arrival nnInterarrival n ω) atTop atTop)
    (hs : (s : WithTop ℝ≥0) < ruinTime p u ω) :
    0 < capitalProcess p u (s : ℝ) ω ∧
      (ruinTime p u ω = ⊤ ↔
        ruinTime p (capitalProcess p u (s : ℝ) ω) (shiftSampleSpace s ω) = ⊤) := by
  refine ⟨capitalProcess_pos_of_le_lt_ruinTime p u le_rfl ω hs, ?_⟩
  rw [ruinTime_eq_top_iff, ruinTime_eq_top_iff]; refine ⟨fun h r ↦ ?_, fun h t ↦ ?_⟩
  · have h1 := h (s + r); push_cast at h1; rwa [capitalProcess_add_eq p u s r ω hnonexp] at h1
  · rcases le_or_gt t s with hts | hst
    · exact capitalProcess_pos_of_le_lt_ruinTime p u hts ω hs
    · obtain ⟨r, rfl⟩ := exists_add_of_le hst.le; push_cast
      rw [capitalProcess_add_eq p u s r ω hnonexp]; exact h r

/-- `shiftBrownian s` preserves `stdWienerInfinitePi`. -/
theorem measurePreserving_shiftBrownian (s : ℝ≥0) :
    MeasurePreserving (shiftBrownian s) stdWienerInfinitePi stdWienerInfinitePi := by
  have hmeas : Measurable (shiftBrownian s) :=
    measurable_pi_iff.2 fun k ↦ measurable_unitIntervalRestrict _ fun _ ↦
      (measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)
  have hlaw_k : ∀ k : ℕ, HasLaw (fun x ↦ shiftBrownian s x k)
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) stdWienerInfinitePi := fun k ↦
    hasLaw_unitIntervalRestrict_stdWienerMeasure
      ((isBrownianReal_gluedWienerProcess.shift (s + (k : ℝ≥0))).toIsPreBrownianReal) _
  have hindep : iIndepFun (fun k x ↦ shiftBrownian s x k) stdWienerInfinitePi := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S B hB
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a S haS ih =>
      let pastProj : (ℕ → C(unitInterval, ℝ)) → Iic (s + (a : ℝ≥0)) → ℝ :=
        fun x u ↦ gluedWienerProcess u.1 x
      let mPast := MeasurableSpace.comap pastProj inferInstance
      have hpast : @MeasurableSet _ mPast (⋂ i ∈ S, (fun x ↦ shiftBrownian s x i) ⁻¹' B i) := by
        refine Finset.measurableSet_biInter S fun i hi ↦ ?_
        have hle_end : s + (i : ℝ≥0) + 1 ≤ s + (a : ℝ≥0) :=
          (add_assoc s (i : ℝ≥0) 1).le.trans (add_le_add_right
            (by exact_mod_cast Nat.succ_le_of_lt (haS i hi)) s)
        have hle_i : MeasurableSpace.comap (fun x ↦ shiftBrownian s x i) inferInstance ≤ mPast := by
          rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ,
            MeasurableSpace.comap_iSup, iSup_le_iff]; intro r; rw [MeasurableSpace.comap_comp]
          have h1 : s + (i : ℝ≥0) + ⟨r.1.1, r.1.2.1⟩ ≤ s + (a : ℝ≥0) :=
            (add_le_add_right r.1.2.2 _).trans hle_end
          have h2 : s + (i : ℝ≥0) ≤ s + (a : ℝ≥0) := by gcongr; exact (haS i hi).le
          let q : (Iic (s + (a : ℝ≥0)) → ℝ) → ℝ :=
            fun f ↦ f ⟨s + (i : ℝ≥0) + ⟨r.1.1, r.1.2.1⟩, h1⟩ - f ⟨s + (i : ℝ≥0), h2⟩
          have hq : Measurable q := (measurable_pi_apply _).sub (measurable_pi_apply _)
          rw [show (fun γ : C(unitInterval, ℝ) ↦ γ r.1) ∘ (fun x ↦ shiftBrownian s x i) =
              q ∘ pastProj from funext fun x ↦ by
                simp only [Function.comp_apply, shiftBrownian, unitIntervalRestrict_apply,
                  q, pastProj], ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono hq.comap_le
        exact hle_i _ ⟨B i, hB i (Finset.mem_insert_of_mem hi), rfl⟩
      let futProj : (ℕ → C(unitInterval, ℝ)) → ℝ≥0 → ℝ := fun x r ↦
        gluedWienerProcess (s + (a : ℝ≥0) + r) x - gluedWienerProcess (s + (a : ℝ≥0)) x
      let mFut := MeasurableSpace.comap futProj inferInstance
      have hfut : @MeasurableSet _ mFut ((fun x ↦ shiftBrownian s x a) ⁻¹' B a) := by
        have hle_a : MeasurableSpace.comap (fun x ↦ shiftBrownian s x a) inferInstance ≤ mFut := by
          rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ,
            MeasurableSpace.comap_iSup, iSup_le_iff]; intro r; rw [MeasurableSpace.comap_comp]
          rw [show (fun γ : C(unitInterval, ℝ) ↦ γ r.1) ∘ (fun x ↦ shiftBrownian s x a) =
              (fun f : ℝ≥0 → ℝ ↦ f ⟨r.1.1, r.1.2.1⟩) ∘ futProj from funext fun x ↦ by
                simp only [Function.comp_apply, shiftBrownian, unitIntervalRestrict_apply, futProj],
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
        exact hle_a _ ⟨B a, hB a (Finset.mem_insert_self a S), rfl⟩
      have hind_shift := (IndepFun_iff_Indep _ _ _).mp
        (isBrownianReal_gluedWienerProcess.toIsPreBrownianReal.indepFun_shift (s + (a : ℝ≥0)))
      rw [Finset.set_biInter_insert, Finset.prod_insert fun h ↦ lt_irrefl a (haS a h),
        (Indep_iff _ _ _).1 hind_shift _ _ hfut hpast,
        ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)]
  exact ⟨hmeas,
    (hindep.hasLaw_infinitePi hlaw_k hmeas.aemeasurable).map_eq.trans stdWienerInfinitePi_def.symm⟩

/-- `shiftBrownian s` is independent of the Brownian history on `[0, s]`. -/
theorem indepFun_shiftBrownian_history (s : ℝ≥0) :
    IndepFun (shiftBrownian s)
      (fun x (u : Iic s) ↦ gluedWienerProcess u.1 x) stdWienerInfinitePi := by
  let ds := TopologicalSpace.denseSeq unitInterval
  let Φ : (ℕ → C(unitInterval, ℝ)) → ℕ × ℕ → ℝ := fun f kn ↦ f kn.1 (ds kn.2)
  have hle_dom : (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) ≤
      MeasurableSpace.comap Φ inferInstance := by
    refine iSup_le fun k ↦ ?_
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense
      (TopologicalSpace.denseRange_denseSeq unitInterval), MeasurableSpace.comap_iSup, iSup_le_iff]
    rintro ⟨_, ⟨n, rfl⟩⟩; rw [MeasurableSpace.comap_comp]
    rw [show (fun γ : C(unitInterval, ℝ) ↦ γ (ds n)) ∘ (fun f : ℕ → C(unitInterval, ℝ) ↦ f k) =
        (fun g : ℕ × ℕ → ℝ ↦ g (k, n)) ∘ Φ from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (k, n)).comap_le
  let ψ : (ℝ≥0 → ℝ) → ℕ × ℕ → ℝ := fun z kn ↦
    z ((kn.1 : ℝ≥0) + ⟨(ds kn.2).1, (ds kn.2).2.1⟩) - z (kn.1 : ℝ≥0)
  have hcomp : Φ ∘ shiftBrownian s =
      ψ ∘ (fun x r ↦ gluedWienerProcess (s + r) x - gluedWienerProcess s x) := by
    ext x ⟨k, n⟩; simp [Φ, ψ, shiftBrownian, add_assoc]
  have hind : IndepFun (Φ ∘ shiftBrownian s)
      (fun x (u : Iic s) ↦ gluedWienerProcess u.1 x) stdWienerInfinitePi := by
    rw [hcomp]; exact (isBrownianReal_gluedWienerProcess.toIsPreBrownianReal.indepFun_shift s).comp
      (measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
      measurable_id
  rw [IndepFun_iff_Indep, Indep_iff] at hind ⊢
  have hle : MeasurableSpace.comap (shiftBrownian s) inferInstance ≤
      MeasurableSpace.comap (Φ ∘ shiftBrownian s) inferInstance := by
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hle_dom
  exact fun A B hA hB ↦ hind A B (hle _ hA) hB

/-- Real-valued restarted interarrival sequence at deterministic time `s` on `ℕ → ℝ`. -/
def restartedInterarrivals (s : ℝ≥0) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  (renewalRestart (fun k (z : ℕ → ℝ) ↦ clampNN (z k)) s i y : ℝ)

/-- Measurability of `restartedInterarrivals s`. -/
theorem measurable_restartedInterarrivals (s : ℝ≥0) : Measurable (restartedInterarrivals s) :=
  measurable_pi_iff.2 fun i ↦
    (measurable_renewalRestart (fun k ↦ measurable_clampNN.comp (measurable_pi_apply k)) s i)
      |>.coe_nnreal_real

/-- `restartedInterarrivals s` preserves `Measure.infinitePi (fun _ ↦ expMeasure p.lam)`. -/
theorem measurePreserving_restartedInterarrivals (p : ModelParams) (s : ℝ≥0) :
    MeasurePreserving (restartedInterarrivals s)
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam))
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)) := by
  rw [← p.coe_lamNN]
  have : IsProbabilityMeasure (expMeasure (p.lamNN : ℝ)) :=
    isProbabilityMeasure_expMeasure p.lamNN_pos
  obtain ⟨hT_meas, hT_indep, hT_law⟩ := iIndepFun_clampNN_expMeasure p.lamNN p.lamNN_pos
  have hid := identDistrib_renewalRestart_of_expMeasure hT_meas hT_indep hT_law s
  let toReal : (ℕ → ℝ≥0) → ℕ → ℝ := fun z n ↦ (z n : ℝ)
  have htoReal : Measurable toReal :=
    measurable_pi_iff.2 fun n ↦ (measurable_pi_apply n).coe_nnreal_real
  have hT_indep_real : iIndepFun (fun (n : ℕ) (y : ℕ → ℝ) ↦ (clampNN (y n) : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure (p.lamNN : ℝ)) :=
    hT_indep.comp (fun _ ↦ NNReal.toReal) (fun _ ↦ measurable_coe_nnreal_real)
  refine ⟨measurable_restartedInterarrivals s, ?_⟩
  have hcomp : restartedInterarrivals s =
      toReal ∘ fun y n ↦ renewalRestart (fun k (z : ℕ → ℝ) ↦ clampNN (z k)) s n y := rfl
  rw [hcomp,
    ← Measure.map_map htoReal (measurable_pi_iff.2 fun n ↦ measurable_renewalRestart hT_meas s n),
    hid.map_eq, Measure.map_map htoReal (measurable_pi_iff.2 hT_meas)]
  exact (hT_indep_real.hasLaw_infinitePi hT_law
    (measurable_pi_iff.2 fun n ↦ (hT_meas n).coe_nnreal_real).aemeasurable).map_eq

private lemma nnInterarrival_eq_clampNN :
    nnInterarrival = fun k (ω : SampleSpace) ↦ clampNN (ω.2.1 k) :=
  funext fun k ↦ funext fun ω ↦ Subtype.ext (by
    rw [nnInterarrival_def, clampNN_def]; exact interarrivalTime_def ω k)

private lemma measurable_nnInterarrival (k : ℕ) : Measurable (nnInterarrival k) := by
  rw [show nnInterarrival k = fun ω ↦ ⟨interarrivalTime ω k, interarrivalTime_nonneg ω k⟩ from
    funext (nnInterarrival_def k)]
  exact (measurable_interarrivalTime k).subtype_mk

/-- Measurability of `shiftSampleSpace s` on `SampleSpace`. -/
theorem measurable_shiftSampleSpace (s : ℝ≥0) : Measurable (shiftSampleSpace s) := by
  have h1 : Measurable (fun ω : SampleSpace ↦ shiftBrownian s ω.1) :=
    (measurePreserving_shiftBrownian s).measurable.comp measurable_fst
  have h2 : Measurable (fun ω : SampleSpace ↦
      fun i ↦ (renewalRestart nnInterarrival s i ω : ℝ)) := by
    have heq : (fun ω : SampleSpace ↦ fun i ↦ (renewalRestart nnInterarrival s i ω : ℝ)) =
        restartedInterarrivals s ∘ (fun ω : SampleSpace ↦ ω.2.1) := by
      ext ω i; rw [nnInterarrival_eq_clampNN,
        renewalRestart_comp (fun k (z : ℕ → ℝ) ↦ clampNN (z k)) (fun ω : SampleSpace ↦ ω.2.1)]; rfl
    rw [heq]; exact (measurable_restartedInterarrivals s).comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable (fun ω : SampleSpace ↦
      fun i ↦ jumpSize ω (renewalCountNat nnInterarrival s ω + i)) :=
    measurable_pi_iff.2 fun i ↦ (measurable_pi_iff.2 measurable_jumpSize).eval_index
      ((measurable_renewalCountNat measurable_nnInterarrival s).add_const i)
  exact h1.prodMk (h2.prodMk h3)

/-- Extending rectangle factorization `P (E ∩ F ∩ (X ⁻¹' A ∩ Y ⁻¹' B)) = P E * P (F ∩ ...)` to
arbitrary measurable sets in `α × β`. -/
theorem measure_inter_inter_prod_eq_of_rect {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {E F : Set Ω} {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B →
      P (E ∩ F ∩ (X ⁻¹' A ∩ Y ⁻¹' B)) = P E * P (F ∩ (X ⁻¹' A ∩ Y ⁻¹' B)))
    {AB : Set (α × β)} (hAB : MeasurableSet AB) :
    P (E ∩ F ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' AB) =
      P E * P (F ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' AB) := by
  let Z : Ω → α × β := fun ω ↦ (X ω, Y ω); have hZ : Measurable Z := hX.prodMk hY
  have heq : Measure.map Z (P.restrict (E ∩ F)) = P E • Measure.map Z (P.restrict F) := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply hZ (hA.prod hB), Measure.restrict_apply (hZ (hA.prod hB)),
      smul_apply, smul_eq_mul, Measure.map_apply hZ (hA.prod hB),
      Measure.restrict_apply (hZ (hA.prod hB)),
      inter_comm (Z ⁻¹' (A ×ˢ B)) (E ∩ F), inter_comm (Z ⁻¹' (A ×ˢ B)) F]
    exact h A B hA hB
  have h1 := congrArg (fun m ↦ m AB) heq
  rwa [Measure.map_apply hZ hAB, Measure.restrict_apply (hZ hAB), smul_apply, smul_eq_mul,
    Measure.map_apply hZ hAB, Measure.restrict_apply (hZ hAB),
    inter_comm (Z ⁻¹' AB) (E ∩ F), inter_comm (Z ⁻¹' AB) F] at h1

/-- Extending rectangle factorization `P (E ∩ (X ⁻¹' A ∩ Y ⁻¹' B)) = P E * P (X ⁻¹' A ∩ Y ⁻¹' B)`
to arbitrary measurable sets in `α × β`. -/
theorem measure_inter_prod_eq_of_rect {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B →
      P (E ∩ (X ⁻¹' A ∩ Y ⁻¹' B)) = P E * P (X ⁻¹' A ∩ Y ⁻¹' B))
    {AB : Set (α × β)} (hAB : MeasurableSet AB) :
    P (E ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' AB) = P E * P ((fun ω ↦ (X ω, Y ω)) ⁻¹' AB) := by
  simpa only [inter_univ, univ_inter] using
    measure_inter_inter_prod_eq_of_rect (E := E) (F := univ) hX hY
      (fun A B hA hB ↦ by simpa only [inter_univ, univ_inter] using h A B hA hB) hAB

/-- Independence of two nested 3-tuples of measurable maps from rectangle factorization. -/
theorem indepFun_prod3_of_rect {Ω α₁ α₂ α₃ β₁ β₂ β₃ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃]
    [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace β₃]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃} {Y₁ : Ω → β₁} {Y₂ : Ω → β₂} {Y₃ : Ω → β₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃)
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hY₃ : Measurable Y₃)
    (h : ∀ C₁ C₂ C₃ A₁ A₂ A₃, MeasurableSet C₁ → MeasurableSet C₂ → MeasurableSet C₃ →
      MeasurableSet A₁ → MeasurableSet A₂ → MeasurableSet A₃ →
      P ((X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)) ∩ (Y₁ ⁻¹' A₁ ∩ (Y₂ ⁻¹' A₂ ∩ Y₃ ⁻¹' A₃))) =
        P (X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)) * P (Y₁ ⁻¹' A₁ ∩ (Y₂ ⁻¹' A₂ ∩ Y₃ ⁻¹' A₃))) :
    IndepFun (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) (fun ω ↦ (Y₁ ω, (Y₂ ω, Y₃ ω))) P := by
  have stepY : ∀ C₁ C₂ C₃ A, MeasurableSet C₁ → MeasurableSet C₂ → MeasurableSet C₃ →
      MeasurableSet A →
      P ((X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)) ∩ (fun ω ↦ (Y₁ ω, (Y₂ ω, Y₃ ω))) ⁻¹' A) =
        P (X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)) * P ((fun ω ↦ (Y₁ ω, (Y₂ ω, Y₃ ω))) ⁻¹' A) := by
    intro C₁ C₂ C₃ A hC₁ hC₂ hC₃ hA
    refine measure_inter_prod_eq_of_rect hY₁ (hY₂.prodMk hY₃) (fun A₁ A₂₃ hA₁ hA₂₃ ↦ ?_) hA
    simpa only [← inter_assoc] using measure_inter_inter_prod_eq_of_rect hY₂ hY₃
      (fun A₂ A₃ hA₂ hA₃ ↦ by
        simpa only [← inter_assoc] using h C₁ C₂ C₃ A₁ A₂ A₃ hC₁ hC₂ hC₃ hA₁ hA₂ hA₃) hA₂₃
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro C A hC hA
  have hflip := measure_inter_prod_eq_of_rect (P := P)
    (E := (fun ω ↦ (Y₁ ω, (Y₂ ω, Y₃ ω))) ⁻¹' A) hX₁ (hX₂.prodMk hX₃)
    (fun C₁ C₂₃ hC₁ hC₂₃ ↦ ?_) hC
  · rwa [inter_comm, mul_comm] at hflip
  · simpa only [← inter_assoc] using measure_inter_inter_prod_eq_of_rect (P := P)
      (E := (fun ω ↦ (Y₁ ω, (Y₂ ω, Y₃ ω))) ⁻¹' A) (F := X₁ ⁻¹' C₁) hX₂ hX₃
      (fun C₂ C₃ hC₂ hC₃ ↦ by
        have hset : ((fun ω ↦ (Y₁ ω, (Y₂ ω, Y₃ ω))) ⁻¹' A ∩ X₁ ⁻¹' C₁) ∩
            (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃) =
          (X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)) ∩ (fun ω ↦ (Y₁ ω, (Y₂ ω, Y₃ ω))) ⁻¹' A := by
          ext ω; simp only [mem_inter_iff]; tauto
        rw [hset, stepY C₁ C₂ C₃ A hC₁ hC₂ hC₃ hA, mul_comm]) hC₂₃

/-- Rectangle factorization of the pre-`s` history and the post-`s` shifted coordinates under
`p.sampleMeasure`. -/
theorem shiftSampleSpace_rect_prob (p : ModelParams) (s : ℝ≥0)
    {C₁ : Set (Iic s → ℝ)} {C₂ : Set (Iic s → ℕ)} {C₃ : Set (ℕ → ℝ)}
    {A₁ : Set (ℕ → C(unitInterval, ℝ))} {A₂ A₃ : Set (ℕ → ℝ)}
    (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂) (hC₃ : MeasurableSet C₃)
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃) :
    let X₁ : SampleSpace → Iic s → ℝ := fun ω u ↦ brownianDriver ω u.1
    let X₂ : SampleSpace → Iic s → ℕ := fun ω u ↦ renewalCountNat nnInterarrival u.1 ω
    let X₃ : SampleSpace → ℕ → ℝ := fun ω k ↦
      if k < renewalCountNat nnInterarrival s ω then jumpSize ω k else 0
    let Y₁ : SampleSpace → ℕ → C(unitInterval, ℝ) := fun ω ↦ shiftBrownian s ω.1
    let Y₂ : SampleSpace → ℕ → ℝ := fun ω i ↦ (renewalRestart nnInterarrival s i ω : ℝ)
    let Y₃ : SampleSpace → ℕ → ℝ := fun ω i ↦ jumpSize ω (renewalCountNat nnInterarrival s ω + i)
    p.sampleMeasure ((X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)) ∩
        (Y₁ ⁻¹' A₁ ∩ (Y₂ ⁻¹' A₂ ∩ Y₃ ⁻¹' A₃))) =
      p.sampleMeasure (X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)) *
        (stdWienerInfinitePi A₁ * ((Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) A₂ *
          (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure) A₃)) := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have : IsProbabilityMeasure (expMeasure (p.lamNN : ℝ)) :=
    isProbabilityMeasure_expMeasure p.lamNN_pos
  have : IsProbabilityMeasure p.jumpMeasure := p.isProbabilityMeasure_jumpMeasure
  intro X₁ X₂ X₃ Y₁ Y₂ Y₃
  obtain ⟨hT_meas, hT_indep, hT_law⟩ := iIndepFun_clampNN_expMeasure p.lamNN p.lamNN_pos
  let N : SampleSpace → ℕ := fun ω ↦ renewalCountNat nnInterarrival s ω
  let N_lam : (ℕ → ℝ) → ℕ := fun y ↦ renewalCountNat (fun k z ↦ clampNN (z k)) s y
  have hN_meas : Measurable N := measurable_renewalCountNat measurable_nnInterarrival s
  let E := (X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)) ∩ (Y₁ ⁻¹' A₁ ∩ (Y₂ ⁻¹' A₂ ∩ Y₃ ⁻¹' A₃))
  let E_X := X₁ ⁻¹' C₁ ∩ (X₂ ⁻¹' C₂ ∩ X₃ ⁻¹' C₃)
  have hX₁ : Measurable X₁ := measurable_pi_iff.2 fun u ↦ measurable_brownianDriver u.1
  have hX₂ : Measurable X₂ :=
    measurable_pi_iff.2 fun u ↦ measurable_renewalCountNat measurable_nnInterarrival u.1
  have hX₃ : Measurable X₃ := measurable_pi_iff.2 fun k ↦
    Measurable.ite (measurableSet_lt measurable_const hN_meas)
      (measurable_jumpSize k) measurable_const
  have hY₁ : Measurable Y₁ := (measurePreserving_shiftBrownian s).measurable.comp measurable_fst
  have hY₂ : Measurable Y₂ :=
    measurable_fst.comp (measurable_snd.comp (measurable_shiftSampleSpace s))
  have hY₃ : Measurable Y₃ :=
    measurable_snd.comp (measurable_snd.comp (measurable_shiftSampleSpace s))
  have hW_factor : stdWienerInfinitePi ({x | (fun u : Iic s ↦ gluedWienerProcess u.1 x) ∈ C₁} ∩
        shiftBrownian s ⁻¹' A₁) =
      stdWienerInfinitePi {x | (fun u : Iic s ↦ gluedWienerProcess u.1 x) ∈ C₁} *
        stdWienerInfinitePi A₁ := by
    have hindW := (indepFun_iff_measure_inter_preimage_eq_mul.mp
      (indepFun_shiftBrownian_history s)) A₁ C₁ hA₁ hC₁
    rw [inter_comm]
    change stdWienerInfinitePi (shiftBrownian s ⁻¹' A₁ ∩
        (fun x (u : Iic s) ↦ gluedWienerProcess u.1 x) ⁻¹' C₁) = _
    rw [hindW, mul_comm, ← Measure.map_apply (measurePreserving_shiftBrownian s).measurable hA₁,
      (measurePreserving_shiftBrownian s).map_eq]; rfl
  have hlam_factor : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam)
        ({y | (fun u : Iic s ↦ renewalCountNat (fun k z ↦ clampNN (z k)) u.1 y) ∈ C₂ ∧
          N_lam y = n} ∩ restartedInterarrivals s ⁻¹' A₂) =
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam)
        {y | (fun u : Iic s ↦ renewalCountNat (fun k z ↦ clampNN (z k)) u.1 y) ∈ C₂ ∧
          N_lam y = n} * (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) A₂ := by
    intro n; rw [← p.coe_lamNN]
    let f_fut : ℝ × (ℕ → ℝ≥0) → ℕ → ℝ := fun q i ↦ Nat.rec q.1 (fun j _ ↦ (q.2 j : ℝ)) i
    have hf_fut : Measurable f_fut := measurable_pi_iff.2 fun i ↦ by
      cases i with
      | zero => exact measurable_fst
      | succ j => exact ((measurable_pi_apply j).comp measurable_snd).coe_nnreal_real
    have hind_lam := (indepFun_renewalExcess_renewalUnusedTail_history_of_expMeasure
      hT_meas hT_indep hT_law s).comp hf_fut measurable_id
    have hcomp_fut : f_fut ∘ (fun y ↦ ((renewalExcess (fun k z ↦ clampNN (z k)) s y : ℝ),
        renewalUnusedTail (fun k z ↦ clampNN (z k)) s y)) = restartedInterarrivals s := by
      ext y i; cases i <;> simp [f_fut, restartedInterarrivals, renewalRestart_zero,
        renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
    rw [hcomp_fut] at hind_lam
    let B₂ : Set (Iic s → ℕ) := C₂ ∩ {f | f ⟨s, le_rfl⟩ = n}
    have hB₂ : MeasurableSet B₂ :=
      hC₂.inter (measurableSet_eq_fun (measurable_pi_apply (⟨s, le_rfl⟩ : Iic s)) measurable_const)
    have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_lam) A₂ B₂ hA₂ hB₂
    dsimp only [Function.id_comp] at h1
    change (Measure.infinitePi fun _ : ℕ ↦ expMeasure (p.lamNN : ℝ))
      ((fun y (u : Iic s) ↦ renewalCountNat (fun k (z : ℕ → ℝ) ↦ clampNN (z k)) u.1 y) ⁻¹' B₂ ∩
        restartedInterarrivals s ⁻¹' A₂) = _
    rw [inter_comm, h1, mul_comm, ← Measure.map_apply (measurable_restartedInterarrivals s) hA₂,
      p.coe_lamNN, (measurePreserving_restartedInterarrivals p s).map_eq]; rfl
  have hξ_factor : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure)
        ({z | (fun k ↦ if k < n then z k else 0) ∈ C₃} ∩ {z | (fun i ↦ z (n + i)) ∈ A₃}) =
      (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure)
        {z | (fun k ↦ if k < n then z k else 0) ∈ C₃} *
        (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure) A₃ := by
    intro n; let g₁ : (Iio n → ℝ) → ℕ → ℝ := fun z k ↦ if hk : k < n then z ⟨k, hk⟩ else 0
    have hg₁ : Measurable g₁ := measurable_pi_iff.2 fun k ↦ by
      by_cases hk : k < n <;> simp only [g₁, hk, ↓reduceDIte]
      · exact measurable_pi_apply _
      · exact measurable_const
    let g₂ : (Ici n → ℝ) → ℕ → ℝ := fun z i ↦ z ⟨n + i, Nat.le_add_right n i⟩
    have hg₂ : Measurable g₂ :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply (⟨n + i, Nat.le_add_right n i⟩ : Ici n)
    have hind_ξ := (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ p.jumpMeasure)
      (S := (Iio n : Set ℕ)) (T := (Ici n : Set ℕ)) (disjoint_left.mpr fun k hk1 hk2 ↦
        not_lt_of_ge (mem_Ici.mp hk2) (mem_Iio.mp hk1))).comp hg₁ hg₂
    have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_ξ) C₃ A₃ hC₃ hA₃
    have hshift_ind := (iIndepFun_eval_infinitePi fun _ : ℕ ↦ p.jumpMeasure).precomp
      (add_right_injective n)
    have hshift_mp : MeasurePreserving (fun z : ℕ → ℝ ↦ fun i ↦ z (n + i))
        (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure)
        (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure) :=
      ⟨measurable_pi_iff.2 fun i ↦ measurable_pi_apply (n + i),
        (hshift_ind.hasLaw_infinitePi (fun i ↦
            (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ p.jumpMeasure) (n + i)).hasLaw)
          (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (n + i)).aemeasurable).map_eq⟩
    have hA₃_eq : (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure) {z | (fun i ↦ z (n + i)) ∈ A₃} =
        (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure) A₃ := by
      change (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure)
        ((fun z : ℕ → ℝ ↦ fun i ↦ z (n + i)) ⁻¹' A₃) = _
      rw [← Measure.map_apply hshift_mp.measurable hA₃, hshift_mp.map_eq]
    rw [← hA₃_eq]; exact h1
  have hslice : ∀ n : ℕ, p.sampleMeasure (E ∩ N ⁻¹' {n}) = p.sampleMeasure (E_X ∩ N ⁻¹' {n}) *
        (stdWienerInfinitePi A₁ * ((Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) A₂ *
          (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure) A₃)) := fun n ↦ by
    have hNx : ∀ x y z, N (x, y, z) = N_lam y := fun x y z ↦ by
      dsimp [N, N_lam]; rw [nnInterarrival_eq_clampNN]
      exact renewalCountNat_comp (fun k w ↦ clampNN (w k)) (fun ω : SampleSpace ↦ ω.2.1) s _
    have hN' : ∀ x y z, renewalCountNat nnInterarrival s (x, y, z) = N_lam y := hNx
    have hX₂x : ∀ x y z, X₂ (x, y, z) =
        fun u : Iic s ↦ renewalCountNat (fun k w ↦ clampNN (w k)) u.1 y := fun x y z ↦ by
      ext u; dsimp [X₂]; rw [nnInterarrival_eq_clampNN]
      exact renewalCountNat_comp (fun k w ↦ clampNN (w k)) (fun ω : SampleSpace ↦ ω.2.1) u.1 _
    have hY₂x : ∀ x y z, Y₂ (x, y, z) = restartedInterarrivals s y := fun x y z ↦ by
      ext i; dsimp [Y₂, restartedInterarrivals]; rw [nnInterarrival_eq_clampNN,
        renewalRestart_comp (fun k w ↦ clampNN (w k)) (fun ω : SampleSpace ↦ ω.2.1)]
    have hX₃x : ∀ x y z, X₃ (x, y, z) = fun k ↦ if k < N_lam y then z k else 0 := fun x y z ↦ by
      ext k; dsimp [X₃]; rw [jumpSize_def, ← hNx x y z]
    have hE_prod : E ∩ N ⁻¹' {n} =
        ({x | (fun u : Iic s ↦ gluedWienerProcess u.1 x) ∈ C₁} ∩ shiftBrownian s ⁻¹' A₁) ×ˢ
        (({y | (fun u : Iic s ↦ renewalCountNat (fun k z ↦ clampNN (z k)) u.1 y) ∈ C₂ ∧
            N_lam y = n} ∩ restartedInterarrivals s ⁻¹' A₂) ×ˢ
         ({z | (fun k ↦ if k < n then z k else 0) ∈ C₃} ∩ {z | (fun i ↦ z (n + i)) ∈ A₃})) := by
      ext ⟨x, y, z⟩; simp only [E, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod,
        X₁, brownianDriver_def, Y₁, Y₃, jumpSize_def, hNx, hN', hX₂x, hY₂x, hX₃x]
      by_cases hn : N_lam y = n <;> simp [hn]; tauto
    have hEX_prod : E_X ∩ N ⁻¹' {n} = {x | (fun u : Iic s ↦ gluedWienerProcess u.1 x) ∈ C₁} ×ˢ
        ({y | (fun u : Iic s ↦ renewalCountNat (fun k z ↦ clampNN (z k)) u.1 y) ∈ C₂ ∧
            N_lam y = n} ×ˢ {z | (fun k ↦ if k < n then z k else 0) ∈ C₃}) := by
      ext ⟨x, y, z⟩; simp only [E_X, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod,
        X₁, brownianDriver_def, hNx, hX₂x, hX₃x]
      by_cases hn : N_lam y = n <;> simp [hn]
    rw [ModelParams.sampleMeasure_def, hE_prod, hEX_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod, hW_factor, hlam_factor n, hξ_factor n]; ring
  have hpart : ∀ S : Set SampleSpace, MeasurableSet S →
      p.sampleMeasure S = ∑' n : ℕ, p.sampleMeasure (S ∩ N ⁻¹' {n}) := fun S hS ↦ by
    have hunion : S = ⋃ n : ℕ, S ∩ N ⁻¹' {n} := by ext ω; simp
    conv_lhs => rw [hunion]
    exact measure_iUnion (fun i j hij ↦ disjoint_left.2 fun _ hi hj ↦ hij (hi.2.symm.trans hj.2))
      fun n ↦ hS.inter (hN_meas (measurableSet_singleton n))
  rw [hpart E (((hX₁ hC₁).inter ((hX₂ hC₂).inter (hX₃ hC₃))).inter
      ((hY₁ hA₁).inter ((hY₂ hA₂).inter (hY₃ hA₃)))),
    hpart E_X ((hX₁ hC₁).inter ((hX₂ hC₂).inter (hX₃ hC₃)))]
  simp_rw [hslice]; exact ENNReal.tsum_mul_right

/-- `shiftSampleSpace s` preserves `p.sampleMeasure` and is independent of `riskFiltration s`. -/
theorem shiftSampleSpace_rect_and_indep (p : ModelParams) (s : ℝ≥0) :
    MeasurePreserving (shiftSampleSpace s) p.sampleMeasure p.sampleMeasure ∧
      Indep (MeasurableSpace.comap (shiftSampleSpace s) inferInstance)
        (riskFiltration s) p.sampleMeasure := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have : IsProbabilityMeasure p.jumpMeasure := p.isProbabilityMeasure_jumpMeasure
  let X₁ : SampleSpace → Iic s → ℝ := fun ω u ↦ brownianDriver ω u.1
  let X₂ : SampleSpace → Iic s → ℕ := fun ω u ↦ renewalCountNat nnInterarrival u.1 ω
  let X₃ : SampleSpace → ℕ → ℝ := fun ω k ↦
    if k < renewalCountNat nnInterarrival s ω then jumpSize ω k else 0
  let fX : SampleSpace → (Iic s → ℝ) × ((Iic s → ℕ) × (ℕ → ℝ)) := fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))
  let Y₁ : SampleSpace → ℕ → C(unitInterval, ℝ) := fun ω ↦ shiftBrownian s ω.1
  let Y₂ : SampleSpace → ℕ → ℝ := fun ω i ↦ (renewalRestart nnInterarrival s i ω : ℝ)
  let Y₃ : SampleSpace → ℕ → ℝ := fun ω i ↦ jumpSize ω (renewalCountNat nnInterarrival s ω + i)
  have hX₁ : Measurable X₁ := measurable_pi_iff.2 fun u ↦ measurable_brownianDriver u.1
  have hX₂ : Measurable X₂ :=
    measurable_pi_iff.2 fun u ↦ measurable_renewalCountNat measurable_nnInterarrival u.1
  have hX₃ : Measurable X₃ := measurable_pi_iff.2 fun k ↦
    Measurable.ite (measurableSet_lt measurable_const
      (measurable_renewalCountNat measurable_nnInterarrival s))
      (measurable_jumpSize k) measurable_const
  have hY₁ : Measurable Y₁ := (measurePreserving_shiftBrownian s).measurable.comp measurable_fst
  have hY₂ : Measurable Y₂ :=
    measurable_fst.comp (measurable_snd.comp (measurable_shiftSampleSpace s))
  have hY₃ : Measurable Y₃ :=
    measurable_snd.comp (measurable_snd.comp (measurable_shiftSampleSpace s))
  have hrect0 : ∀ {A₁ A₂ A₃}, MeasurableSet A₁ → MeasurableSet A₂ → MeasurableSet A₃ →
      p.sampleMeasure (Y₁ ⁻¹' A₁ ∩ (Y₂ ⁻¹' A₂ ∩ Y₃ ⁻¹' A₃)) =
        stdWienerInfinitePi A₁ * ((Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) A₂ *
          (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure) A₃) := fun hA₁ hA₂ hA₃ ↦ by
    have hr := shiftSampleSpace_rect_prob p s MeasurableSet.univ MeasurableSet.univ
      MeasurableSet.univ hA₁ hA₂ hA₃
    simpa only [preimage_univ, inter_univ, univ_inter, measure_univ, one_mul] using hr
  have hmp_shift : MeasurePreserving (shiftSampleSpace s) p.sampleMeasure p.sampleMeasure := by
    refine ⟨measurable_shiftSampleSpace s, ?_⟩
    rw [show Measure.map (shiftSampleSpace s) p.sampleMeasure =
        Measure.map (fun ω ↦ (Y₁ ω, (Y₂ ω, Y₃ ω))) p.sampleMeasure from rfl,
      ModelParams.sampleMeasure_def]
    refine Measure.ext_prod fun {A₁ A₂₃} hA₁ hA₂₃ ↦ ?_
    rw [Measure.prod_prod, ← ModelParams.sampleMeasure_def,
      Measure.map_apply (hY₁.prodMk (hY₂.prodMk hY₃)) (hA₁.prod hA₂₃)]
    have h23 : Measure.map (fun ω ↦ (Y₂ ω, Y₃ ω)) (p.sampleMeasure.restrict (Y₁ ⁻¹' A₁)) =
        stdWienerInfinitePi A₁ • ((Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam).prod
          (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure)) := by
      refine Measure.ext_prod fun {A₂ A₃} hA₂ hA₃ ↦ ?_
      rw [Measure.map_apply (hY₂.prodMk hY₃) (hA₂.prod hA₃),
        Measure.restrict_apply ((hY₂.prodMk hY₃) (hA₂.prod hA₃)), smul_apply, smul_eq_mul,
        Measure.prod_prod, inter_comm]
      exact hrect0 hA₁ hA₂ hA₃
    have h1 := congrArg (fun m ↦ m A₂₃) h23
    rwa [Measure.map_apply (hY₂.prodMk hY₃) hA₂₃,
      Measure.restrict_apply ((hY₂.prodMk hY₃) hA₂₃), smul_apply, smul_eq_mul, inter_comm] at h1
  refine ⟨hmp_shift, ?_⟩
  have hind3 : IndepFun fX (shiftSampleSpace s) p.sampleMeasure :=
    indepFun_prod3_of_rect hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ fun _ _ _ _ _ _ hC₁ hC₂ hC₃ hA₁ hA₂ hA₃ ↦ by
      rw [shiftSampleSpace_rect_prob p s hC₁ hC₂ hC₃ hA₁ hA₂ hA₃, hrect0 hA₁ hA₂ hA₃]
  have hind_mX : Indep (MeasurableSpace.comap (shiftSampleSpace s) inferInstance)
      (MeasurableSpace.comap fX inferInstance) p.sampleMeasure :=
    ((IndepFun_iff_Indep _ _ _).mp hind3).symm
  have hae_approx : ∀ A : Set SampleSpace, MeasurableSet[riskFiltration s] A →
      ∃ A', MeasurableSet[MeasurableSpace.comap fX inferInstance] A' ∧
        A =ᵐ[p.sampleMeasure] A' := by
    let G : MeasurableSpace SampleSpace :=
      { MeasurableSet' := fun A ↦
          ∃ A', MeasurableSet[MeasurableSpace.comap fX inferInstance] A' ∧ A =ᵐ[p.sampleMeasure] A'
        measurableSet_empty := ⟨∅, @MeasurableSet.empty _ (MeasurableSpace.comap fX inferInstance),
          Eventually.of_forall fun _ ↦ Iff.rfl⟩
        measurableSet_compl := fun _ ⟨A', hA', hae⟩ ↦ ⟨A'ᶜ, hA'.compl, hae.compl⟩
        measurableSet_iUnion := fun _ hf ↦ by
          choose A' hA' hae using hf
          exact ⟨⋃ n, A' n, MeasurableSet.iUnion hA', EventuallyEqSet.countable_iUnion hae⟩ }
    have hle : riskFiltration s ≤ G := by
      have hfX := @Measurable.of_comap_le _ _ (MeasurableSpace.comap fX inferInstance)
        inferInstance fX le_rfl
      rw [riskFiltration_def]; refine sup_le (sup_le ?_ ?_) ?_
      · refine iSup₂_le fun u hus ↦ ?_; rintro _ ⟨B, hB, rfl⟩
        exact ⟨(fun ω ↦ brownianDriver ω u) ⁻¹' B, ((measurable_pi_apply (⟨u, hus⟩ : Iic s)).comp
          (measurable_fst.comp hfX)) hB, Eventually.of_forall fun _ ↦ Iff.rfl⟩
      · refine iSup₂_le fun u hus ↦ iSup_le fun k ↦ MeasurableSpace.generateFrom_le ?_
        rintro _ rfl
        refine ⟨{ω : SampleSpace | k < X₂ ω ⟨u, hus⟩}, measurableSet_lt measurable_const
          ((measurable_pi_apply (⟨u, hus⟩ : Iic s)).comp
            (measurable_fst.comp (measurable_snd.comp hfX))), ?_⟩
        filter_upwards [ae_tendsto_arrival_nnInterarrival p] with ω hω
        exact arrivalTime_le_iff_lt_renewalCountNat hω k
      · refine iSup₂_le fun u hus ↦ iSup_le fun k ↦ ?_; rintro _ ⟨B, hB, rfl⟩
        refine ⟨{ω : SampleSpace | (if k < X₂ ω ⟨u, hus⟩ then X₃ ω k else 0) ∈ B}, ?_, ?_⟩
        · have hm2 : Measurable[MeasurableSpace.comap fX inferInstance]
              (fun ω : SampleSpace ↦ X₂ ω ⟨u, hus⟩) :=
            (measurable_pi_apply (⟨u, hus⟩ : Iic s)).comp
              (measurable_fst.comp (measurable_snd.comp hfX))
          have hm3 : Measurable[MeasurableSpace.comap fX inferInstance]
              (fun ω : SampleSpace ↦ X₃ ω k) :=
            (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp hfX))
          exact (Measurable.ite (measurableSet_lt measurable_const hm2) hm3 measurable_const) hB
        · filter_upwards [ae_tendsto_arrival_nnInterarrival p] with ω hω
          have hiff1 := @arrivalTime_le_iff_lt_renewalCountNat u ω hω k
          have hiff2 := @arrivalTime_le_iff_lt_renewalCountNat s ω hω k
          simp only [mem_preimage, X₂, X₃, hiff1]
          by_cases hk : k < renewalCountNat nnInterarrival u ω
          · simp [hk, hiff2.mp ((hiff1.mpr hk).trans (NNReal.coe_le_coe.mpr hus))]
          · simp [hk]
    exact fun A hA ↦ hle A hA
  rw [Indep_iff]; intro B A hB hA; obtain ⟨A', hA', hae⟩ := hae_approx A hA
  have hinter_ae : B ∩ A =ᵐ[p.sampleMeasure] B ∩ A' := hae.mono fun ω hω ↦ by simp [hω]
  rw [measure_congr hinter_ae, measure_congr hae]; exact (Indep_iff _ _ _).1 hind_mX B A' hB hA'

/-- Between `t` and the next arrival `arrivalTime ω (renewalCountNat nnInterarrival t ω)`, the
accumulated discounted jump sum is constant. -/
theorem jumpSum_eq_of_lt_nextArrival (p : ModelParams) {t : ℝ≥0} {r : ℝ} (htr : (t : ℝ) ≤ r)
    {ω : SampleSpace} (hnonexp : Tendsto (fun n ↦ arrival nnInterarrival n ω) atTop atTop)
    (hr_lt : r < arrivalTime ω (renewalCountNat nnInterarrival t ω)) :
    jumpSum p r ω = jumpSum p (t : ℝ) ω := by
  set k := renewalCountNat nnInterarrival t ω
  rw [jumpSum_def, jumpSum_def]; refine tsum_congr fun j ↦ ?_
  by_cases hj : j < k
  · have hjt := (arrivalTime_le_iff_lt_renewalCountNat hnonexp j).mpr hj; simp [hjt, hjt.trans htr]
  · push Not at hj
    have hle : arrivalTime ω k ≤ arrivalTime ω j := by
      rw [arrivalTime_def, arrivalTime_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hj 1)) fun _ _ _ ↦ interarrivalTime_nonneg ω _
    simp [not_le.mpr (htr.trans_lt (hr_lt.trans_le hle)), not_le.mpr (hr_lt.trans_le hle)]

/-- On a nonexplosive path, `ruinTime p v ω = ⊤` holds if and only if `capitalProcess p v q ω > 0`
for all nonnegative rationals `q : ℚ`. -/
theorem ruinTime_eq_top_iff_rat_pos (p : ModelParams) (v : ℝ) {ω : SampleSpace}
    (hnonexp : Tendsto (fun n ↦ arrival nnInterarrival n ω) atTop atTop) :
    ruinTime p v ω = ⊤ ↔ ∀ q : ℚ, 0 ≤ q → 0 < capitalProcess p v (q : ℝ) ω := by
  rw [ruinTime_eq_top_iff]; refine ⟨fun h q hq ↦ ?_, fun h t ↦ ?_⟩
  · have h1 := h (q : ℝ).toNNReal; rwa [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq)] at h1
  · by_contra hle; push Not at hle; set k := renewalCountNat nnInterarrival t ω
    have htk : (t : ℝ) < arrivalTime ω k := by
      by_contra hle2; push Not at hle2
      exact lt_irrefl k ((arrivalTime_le_iff_lt_renewalCountNat hnonexp k).mp hle2)
    obtain ⟨q, htq, hqk⟩ := exists_rat_btwn htk
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (t.coe_nonneg.trans htq.le)
    have hinv_cont : Continuous (fun w : ℝ ↦ (gbmFactor p w ω)⁻¹) :=
      (continuous_gbmFactor p ω).inv₀ fun w ↦ (gbmFactor_pos p w ω).ne'
    have hint_diff : (∫ z in (0 : ℝ)..(q : ℝ), (gbmFactor p z ω)⁻¹) -
        (∫ z in (0 : ℝ)..(t : ℝ), (gbmFactor p z ω)⁻¹) =
        ∫ z in (t : ℝ)..(q : ℝ), (gbmFactor p z ω)⁻¹ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hinv_cont.intervalIntegrable 0 (t : ℝ)) (hinv_cont.intervalIntegrable (t : ℝ) (q : ℝ)),
        add_sub_cancel_left]
    have hint_pos := intervalIntegral.integral_pos htq hinv_cont.continuousOn
      (fun z _ ↦ inv_nonneg.mpr (gbmFactor_pos p z ω).le)
      ⟨(t : ℝ), left_mem_Icc.mpr htq.le, inv_pos.mpr (gbmFactor_pos p (t : ℝ) ω)⟩
    have hc_eq : p.c * ((∫ z in (0 : ℝ)..(q : ℝ), (gbmFactor p z ω)⁻¹) -
          (∫ z in (0 : ℝ)..(t : ℝ), (gbmFactor p z ω)⁻¹)) =
        p.c * ∫ z in (t : ℝ)..(q : ℝ), (gbmFactor p z ω)⁻¹ := by rw [hint_diff]
    have hj_eq := jumpSum_eq_of_lt_nextArrival p htq.le hnonexp hqk
    have hq_pos := h q hq0; rw [capitalProcess_def, ← jumpSum_def] at hq_pos hle
    have hp1 := pos_of_mul_pos_right hq_pos (gbmFactor_pos p (q : ℝ) ω).le
    have hp2 := nonpos_of_mul_nonpos_right hle (gbmFactor_pos p (t : ℝ) ω)
    have hc_pos := mul_pos p.c_pos hint_pos; linarith

/-- `brownianDriver` is a pre-Brownian motion relative to `riskFiltration` under
`p.sampleMeasure`. -/
theorem isFilteredPreBrownianReal_brownianDriver_riskFiltration (p : ModelParams) :
    IsFilteredPreBrownianReal riskFiltration (fun t ω ↦ brownianDriver ω t) p.sampleMeasure := by
  refine MeasureTheory.Adapted.isFilteredPreBrownianReal
    (fun _ ↦ measurable_brownianDriver_riskFiltration le_rfl)
    (ae_of_all _ fun ω ↦ by rw [brownianDriver_def, gluedWienerProcess_zero])
    (fun _ _ hst ↦ (isBrownianReal_brownianDriver p).toIsPreBrownianReal.hasLaw_sub_of_le hst)
    fun s t hst ↦ indep_of_indep_of_le_left (shiftSampleSpace_rect_and_indep p s).2 ?_
  have heq : (fun ω ↦ brownianDriver ω t - brownianDriver ω s) =
      (fun ω' ↦ brownianDriver ω' (t - s)) ∘ shiftSampleSpace s := by
    ext ω; rw [Function.comp_apply, brownianDriver_shiftSampleSpace, add_tsub_cancel_of_le hst]
  change MeasurableSpace.comap (fun ω ↦ brownianDriver ω t - brownianDriver ω s) inferInstance ≤ _
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_brownianDriver (t - s)).comap_le

end Papers.arxiv_2604_02518
