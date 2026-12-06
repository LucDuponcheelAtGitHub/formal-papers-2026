module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Moreira, "An Alternative Settlement
   Rule for State-of-Charge-Limited Resources in Electricity Markets", arXiv:2610.39313v1
   (2026-10-29), https://arxiv.org/abs/2610.39313. Original paper copyright (c) 2026 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_39313.Defs
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Single-Period Storage LP Duality and SOC-Induced Negative Profit

Formalizes the single-period day-ahead (DA) and real-time (RT) energy storage linear programs,
Lagrangian and strong LP duality via `LinearProgramming.StandardForm`, SOC sensitivity,
two-settlement profit decomposition, and Proposition 1 (attainability of negative combined storage
profit when the DA-assumed and RT-realized initial states of charge diverge).

## Main declarations

- **Standard-form LP bridge**: `Papers.arxiv_2610_39313.storageMatrix`,
  `Papers.arxiv_2610_39313.storageRhs`, `Papers.arxiv_2610_39313.storageObjCoeff`,
  `Papers.arxiv_2610_39313.storageVec`, `Papers.arxiv_2610_39313.storageDualVec`,
  `Papers.arxiv_2610_39313.isPrimalFeasible_storageVec_iff`,
  `Papers.arxiv_2610_39313.isStorageOptimal_iff_isPrimalOptimal`,
  `Papers.arxiv_2610_39313.isStorageDualOptimal_iff_isDualOptimal`,
  `Papers.arxiv_2610_39313.dualSlack_storageDualVec`.
- **Lagrangian, weak duality, strong duality, and complementary slackness**:
  `Papers.arxiv_2610_39313.storageLagrangian_eq`,
  `Papers.arxiv_2610_39313.storageLagrangian_eq_neg_dualProfit_of_dualFeasible`,
  `Papers.arxiv_2610_39313.storage_weakDuality`,
  `Papers.arxiv_2610_39313.storage_complementary_slackness_iff`,
  `Papers.arxiv_2610_39313.exists_isStorageDualOptimal_of_isOptimal`,
  `Papers.arxiv_2610_39313.exists_isStorageOptimal_and_isDualOptimal`,
  `Papers.arxiv_2610_39313.storage_dual_nonneg_tail`,
  `Papers.arxiv_2610_39313.storage_profit_nonneg_of_feasible_init`.
- **High-price optimal profit and SOC sensitivity**:
  `Papers.arxiv_2610_39313.storageDischargeProfit`,
  `Papers.arxiv_2610_39313.storage_profit_eq_dischargeProfit_of_isOptimal`,
  `Papers.arxiv_2610_39313.storage_profit_mono_initSoc`,
  `Papers.arxiv_2610_39313.hasDerivAt_storageDischargeProfit_initSoc`,
  `Papers.arxiv_2610_39313.hasDerivAt_storageDischargeNegProfit_initSoc`.
- **Two-settlement profit and Proposition 1**:
  `Papers.arxiv_2610_39313.storageTwoSettlementProfit_eq_expanded`,
  `Papers.arxiv_2610_39313.storageTwoSettlementProfit_sub_da_eq`,
  `Papers.arxiv_2610_39313.storageTwoSettlementProfit_eq_da_diff_add_rt`,
  `Papers.arxiv_2610_39313.storage_discharge_sub_sq_charge_le`,
  `Papers.arxiv_2610_39313.storage_rt_charge_eq_zero_of_optimal`,
  `Papers.arxiv_2610_39313.storage_twoSettlementProfit_sub_da_le`,
  `Papers.arxiv_2610_39313.storage_rt_pi1_eq_of_interior_discharge`,
  `Papers.arxiv_2610_39313.storage_rt_pi1_eq_of_pos_initSoc`,
  `Papers.arxiv_2610_39313.storageTwoSettlementProfit_le_da_sub_pi1_mul_gap`,
  `Papers.arxiv_2610_39313.storageTwoSettlementProfit_neg_of_threshold`,
  `Papers.arxiv_2610_39313.storageTwoSettlementProfit_lt_zero_of_threshold`,
  `Papers.arxiv_2610_39313.exists_storage_negative_twoSettlementProfit`,
  `Papers.arxiv_2610_39313.storage_prop1_intendedDomain_witness`.

## Source correspondence

Section III-B of Alexandre Moreira, *An Alternative Settlement Rule for State-of-Charge-Limited
Resources in Electricity Markets* (`arXiv:2610.39313v1`, `2026-10-29`):
- Models in Eqs. (12)–(16), strong duality Eq. (17) and RT analogue Eq. (18),
  combined two-settlement profit Eqs. (19) and (21).
- Proposition 1, proof Steps 1–3 (Eqs. (23)–(28)), and sensitivity discussion.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_39313

/-! ### Standard-form LP embedding for single-period storage -/

/-- Constraint matrix `A : Matrix (Fin 4) (Fin 6) ℝ` for the standard-form storage LP on
`(p^{dis}, p^{ch}, v, s^{ch}, s^{dis}, s^v)`. -/
noncomputable def storageMatrix (s : StorageUnit) : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => s.efficiency⁻¹ | 0, 1 => -s.efficiency | 0, 2 => 1 | 0, _ => 0
    | 1, 1 => 1 | 1, 3 => 1 | 1, _ => 0
    | 2, 0 => 1 | 2, 4 => 1 | 2, _ => 0
    | 3, 2 => 1 | 3, 5 => 1 | 3, _ => 0

lemma storageMatrix_def (s : StorageUnit) :
    storageMatrix s =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => s.efficiency⁻¹ | 0, 1 => -s.efficiency | 0, 2 => 1 | 0, _ => 0
        | 1, 1 => 1 | 1, 3 => 1 | 1, _ => 0
        | 2, 0 => 1 | 2, 4 => 1 | 2, _ => 0
        | 3, 2 => 1 | 3, 5 => 1 | 3, _ => 0 := by rfl

/-- Right-hand side vector `(initSoc, chargeCap, dischargeCap, socCap)` for the storage LP. -/
def storageRhs (s : StorageUnit) (initSoc : ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i with | 0 => initSoc | 1 => s.chargeCap | 2 => s.dischargeCap | 3 => s.socCap

lemma storageRhs_def (s : StorageUnit) (initSoc : ℝ) :
    storageRhs s initSoc = fun i ↦ match i with
      | 0 => initSoc | 1 => s.chargeCap | 2 => s.dischargeCap | 3 => s.socCap := by rfl

/-- Objective cost vector `[-(price - degCost), price + degCost, 0, 0, 0, 0]` minimizing
negative single-period storage profit. -/
def storageObjCoeff (s : StorageUnit) (price : ℝ) : Fin 6 → ℝ :=
  fun j ↦ match j with | 0 => -(price - s.degCost) | 1 => price + s.degCost | _ => 0

lemma storageObjCoeff_def (s : StorageUnit) (price : ℝ) :
    storageObjCoeff s price =
      fun j ↦ match j with | 0 => -(price - s.degCost) | 1 => price + s.degCost | _ => 0 := by rfl

/-- Standard-form primal vector `(p^{dis}, p^{ch}, v, Pbar^{ch} - p^{ch}, Pbar^{dis} - p^{dis},
Vbar - v)`. -/
def storageVec (s : StorageUnit) (d : StorageSchedule) : Fin 6 → ℝ :=
  fun j ↦ match j with
    | 0 => d.discharge
    | 1 => d.charge
    | 2 => d.soc
    | 3 => s.chargeCap - d.charge
    | 4 => s.dischargeCap - d.discharge
    | 5 => s.socCap - d.soc

lemma storageVec_def (s : StorageUnit) (d : StorageSchedule) :
    storageVec s d = fun j ↦ match j with
      | 0 => d.discharge | 1 => d.charge | 2 => d.soc
      | 3 => s.chargeCap - d.charge | 4 => s.dischargeCap - d.discharge | 5 => s.socCap - d.soc :=
  by rfl

/-- Standard-form dual vector `(-pi1, -pi3, -pi5, -pi7)` corresponding to `StorageDual`. -/
def storageDualVec (μ : StorageDual) : Fin 4 → ℝ :=
  fun i ↦ match i with | 0 => -μ.pi1 | 1 => -μ.pi3 | 2 => -μ.pi5 | 3 => -μ.pi7

lemma storageDualVec_def (μ : StorageDual) :
    storageDualVec μ =
      fun i ↦ match i with | 0 => -μ.pi1 | 1 => -μ.pi3 | 2 => -μ.pi5 | 3 => -μ.pi7 := by rfl

private lemma storageVec_dotProduct (s : StorageUnit) (price : ℝ) (d : StorageSchedule) :
    storageObjCoeff s price ⬝ᵥ storageVec s d = storageNegProfit s price d := by
  rw [storageObjCoeff_def, storageVec_def, storageNegProfit_def, storageProfit_def]
  simp only [dotProduct, Fin.sum_univ_six, Fin.isValue]
  ring

private lemma storageDualVec_dotProduct (s : StorageUnit) (initSoc : ℝ) (μ : StorageDual) :
    storageRhs s initSoc ⬝ᵥ storageDualVec μ = -storageDualProfit s initSoc μ := by
  rw [storageRhs_def, storageDualVec_def, storageDualProfit_def]
  simp only [dotProduct, Fin.sum_univ_four]
  ring

private lemma storageVec_mulVec (s : StorageUnit) (initSoc : ℝ) (d : StorageSchedule)
    (hsoc : d.soc - initSoc = -(d.discharge / s.efficiency) + d.charge * s.efficiency) :
    storageMatrix s *ᵥ storageVec s d = storageRhs s initSoc := by
  ext i
  rw [storageMatrix_def, storageVec_def, storageRhs_def]
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    rw [div_eq_mul_inv] at hsoc
    linarith
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]

private lemma storageVec_eq_of_isPrimalFeasible {s : StorageUnit} {initSoc : ℝ} {x : Fin 6 → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (storageMatrix s) (storageRhs s initSoc) x) :
    let d : StorageSchedule := ⟨x 0, x 1, x 2⟩
    x = storageVec s d ∧ IsStorageFeasible s initSoc d := by
  let d : StorageSchedule := ⟨x 0, x 1, x 2⟩
  have h0 : s.efficiency⁻¹ * x 0 + (-s.efficiency) * x 1 + x 2 = initSoc := by
    have hr := congrFun hx.mulVec_eq 0
    simpa [storageMatrix_def, storageRhs_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] using hr
  have h1 : x 1 + x 3 = s.chargeCap := by
    have hr := congrFun hx.mulVec_eq 1
    simpa [storageMatrix_def, storageRhs_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] using hr
  have h2 : x 0 + x 4 = s.dischargeCap := by
    have hr := congrFun hx.mulVec_eq 2
    simpa [storageMatrix_def, storageRhs_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] using hr
  have h3 : x 2 + x 5 = s.socCap := by
    have hr := congrFun hx.mulVec_eq 3
    simpa [storageMatrix_def, storageRhs_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] using hr
  have hxEq : x = storageVec s d := funext fun j ↦ by
    rw [storageVec_def]
    fin_cases j <;> dsimp [d] <;> linarith
  have hsoc : d.soc - initSoc = -(d.discharge / s.efficiency) + d.charge * s.efficiency := by
    change x 2 - initSoc = -(x 0 / s.efficiency) + x 1 * s.efficiency
    rw [div_eq_mul_inv]
    linarith
  have hfeas : IsStorageFeasible s initSoc d := by
    rw [isStorageFeasible_iff]
    refine ⟨hsoc, hx.nonneg 1, ?_, hx.nonneg 0, ?_, hx.nonneg 2, ?_⟩ <;>
      linarith [hx.nonneg 3, hx.nonneg 4, hx.nonneg 5]
  exact ⟨hxEq, hfeas⟩

/-- Storage schedule feasibility is equivalent to standard-form primal feasibility of
`storageVec s d`. -/
theorem isPrimalFeasible_storageVec_iff (s : StorageUnit) (initSoc : ℝ) (d : StorageSchedule) :
    LinearProgramming.IsPrimalFeasible (storageMatrix s) (storageRhs s initSoc)
        (storageVec s d) ↔
      IsStorageFeasible s initSoc d := by
  refine ⟨fun hx ↦ ?_, fun hd ↦ ?_⟩
  · have h := (storageVec_eq_of_isPrimalFeasible hx).2
    simpa [storageVec_def] using h
  · rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨storageVec_mulVec s initSoc d hd.soc_eq, fun j ↦ ?_⟩
    rw [storageVec_def]
    fin_cases j
    · exact hd.discharge_nonneg
    · exact hd.charge_nonneg
    · exact hd.soc_nonneg
    · exact sub_nonneg.mpr hd.charge_le
    · exact sub_nonneg.mpr hd.discharge_le
    · exact sub_nonneg.mpr hd.soc_le

/-- Storage schedule optimality is equivalent to standard-form primal optimality of
`storageVec s d`. -/
theorem isStorageOptimal_iff_isPrimalOptimal (s : StorageUnit) (initSoc price : ℝ)
    (d : StorageSchedule) :
    IsStorageOptimal s initSoc price d ↔
      LinearProgramming.IsPrimalOptimal (storageMatrix s) (storageRhs s initSoc)
        (storageObjCoeff s price) (storageVec s d) := by
  rw [isStorageOptimal_iff, LinearProgramming.isPrimalOptimal_iff,
    isPrimalFeasible_storageVec_iff]
  refine and_congr_right fun _ ↦ ⟨fun hopt x hx ↦ ?_, fun hopt d' hd' ↦ ?_⟩
  · obtain ⟨hxeq, hd'⟩ := storageVec_eq_of_isPrimalFeasible hx
    rw [hxeq, storageVec_dotProduct, storageVec_dotProduct]
    exact hopt ⟨x 0, x 1, x 2⟩ hd'
  · rw [← storageVec_dotProduct s price d, ← storageVec_dotProduct s price d']
    exact hopt (storageVec s d') ((isPrimalFeasible_storageVec_iff s initSoc d').mpr hd')

/-- Dual slack coordinates of `storageDualVec μ` match the multiplier coordinates
`(pi4, pi2, pi6, pi3, pi5, pi7)` whenever `IsStorageDualFeasible s price μ` holds. -/
theorem dualSlack_storageDualVec {s : StorageUnit} {price : ℝ} {μ : StorageDual}
    (hμ : IsStorageDualFeasible s price μ) :
    let slack := LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
      (storageDualVec μ)
    slack 0 = μ.pi4 ∧ slack 1 = μ.pi2 ∧ slack 2 = μ.pi6 ∧
      slack 3 = μ.pi3 ∧ slack 4 = μ.pi5 ∧ slack 5 = μ.pi7 := by
  rw [isStorageDualFeasible_iff] at hμ
  obtain ⟨_, _, _, _, _, _, hpi4, hpi2, hpi6⟩ := hμ
  simp only [LinearProgramming.dualSlack_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_four, storageMatrix_def, storageObjCoeff_def, storageDualVec_def,
    Matrix.of_apply, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpi4, div_eq_mul_inv]; ring
  · rw [hpi2]; ring
  · rw [hpi6]; ring
  · ring
  · ring
  · ring

/-- Every `IsStorageDualFeasible` multiplier maps to standard-form dual feasibility at
`storageDualVec μ`. -/
theorem IsStorageDualFeasible.to_isDualFeasible {s : StorageUnit} {price : ℝ}
    {μ : StorageDual} (hμ : IsStorageDualFeasible s price μ) :
    LinearProgramming.IsDualFeasible (storageMatrix s) (storageObjCoeff s price)
      (storageDualVec μ) := by
  rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
  have hs := dualSlack_storageDualVec hμ
  rw [isStorageDualFeasible_iff] at hμ
  intro j
  fin_cases j
  · exact hs.1 ▸ hμ.2.2.1
  · exact hs.2.1 ▸ hμ.1
  · exact hs.2.2.1 ▸ hμ.2.2.2.2.1
  · exact hs.2.2.2.1 ▸ hμ.2.1
  · exact hs.2.2.2.2.1 ▸ hμ.2.2.2.1
  · exact hs.2.2.2.2.2 ▸ hμ.2.2.2.2.2.1

/-- Any standard-form dual feasible multiplier `z : Fin 4 → ℝ` lifts to a `StorageDual` satisfying
`IsStorageDualFeasible s price μ` with matching dual objective. -/
theorem exists_isStorageDualFeasible_of_isDualFeasible (s : StorageUnit) (initSoc price : ℝ)
    {z : Fin 4 → ℝ}
    (hz : LinearProgramming.IsDualFeasible (storageMatrix s) (storageObjCoeff s price) z) :
    ∃ μ : StorageDual, IsStorageDualFeasible s price μ ∧
      storageDualVec μ = z ∧ storageRhs s initSoc ⬝ᵥ z = -storageDualProfit s initSoc μ := by
  let pi1 : ℝ := -z 0
  let pi3 : ℝ := -z 1
  let pi5 : ℝ := -z 2
  let pi7 : ℝ := -z 3
  let pi4 : ℝ := pi1 / s.efficiency + pi5 - (price - s.degCost)
  let pi2 : ℝ := -s.efficiency * pi1 + pi3 + price + s.degCost
  let pi6 : ℝ := pi1 + pi7
  let μ : StorageDual := ⟨pi1, pi2, pi3, pi4, pi5, pi6, pi7⟩
  have hz_ge : ∀ j : Fin 6, 0 ≤ LinearProgramming.dualSlack (storageMatrix s)
      (storageObjCoeff s price) z j := fun j ↦ hz.dualSlack_nonneg j
  have hs_eval : ∀ i : Fin 4, z i = storageDualVec μ i := fun i ↦ by
    fin_cases i <;> simp [storageDualVec_def, μ, pi1, pi3, pi5, pi7]
  have hvec : storageDualVec μ = z := funext fun i ↦ (hs_eval i).symm
  have hslack := fun j ↦ hz_ge j
  have h0 := hslack 0
  have h1 := hslack 1
  have h2 := hslack 2
  have h3 := hslack 3
  have h4 := hslack 4
  have h5 := hslack 5
  simp only [LinearProgramming.dualSlack_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_four, storageMatrix_def, storageObjCoeff_def, Matrix.of_apply,
    Fin.isValue] at h0 h1 h2 h3 h4 h5
  have hpi2nn : 0 ≤ pi2 := by simp only [pi2, pi1, pi3]; linarith
  have hpi3nn : 0 ≤ pi3 := by simp only [pi3]; linarith
  have hpi4nn : 0 ≤ pi4 := by simp only [pi4, pi1, pi5, div_eq_mul_inv]; linarith
  have hpi5nn : 0 ≤ pi5 := by simp only [pi5]; linarith
  have hpi6nn : 0 ≤ pi6 := by simp only [pi6, pi1, pi7]; linarith
  have hpi7nn : 0 ≤ pi7 := by simp only [pi7]; linarith
  have hμ : IsStorageDualFeasible s price μ := by
    rw [isStorageDualFeasible_iff]
    exact ⟨hpi2nn, hpi3nn, hpi4nn, hpi5nn, hpi6nn, hpi7nn, rfl, rfl, rfl⟩
  refine ⟨μ, hμ, hvec, ?_⟩
  rw [← hvec, storageDualVec_dotProduct]

/-- Storage dual optimality is equivalent to `IsStorageDualFeasible s price μ` together with
standard-form dual optimality of `storageDualVec μ`. -/
theorem isStorageDualOptimal_iff_isDualOptimal (s : StorageUnit) (initSoc price : ℝ)
    (μ : StorageDual) :
    IsStorageDualOptimal s initSoc price μ ↔
      IsStorageDualFeasible s price μ ∧
        LinearProgramming.IsDualOptimal (storageMatrix s) (storageRhs s initSoc)
          (storageObjCoeff s price) (storageDualVec μ) := by
  rw [isStorageDualOptimal_iff, LinearProgramming.isDualOptimal_iff]
  constructor
  · rintro ⟨hμ, hmin⟩
    refine ⟨hμ, hμ.to_isDualFeasible, fun z hz ↦ ?_⟩
    obtain ⟨μ', hμ', -, hzeq⟩ := exists_isStorageDualFeasible_of_isDualFeasible s initSoc price hz
    rw [hzeq, storageDualVec_dotProduct]
    exact neg_le_neg (hmin μ' hμ')
  · rintro ⟨hμ, -, hmax⟩
    refine ⟨hμ, fun μ' hμ' ↦ ?_⟩
    have hle := hmax (storageDualVec μ') hμ'.to_isDualFeasible
    rw [storageDualVec_dotProduct, storageDualVec_dotProduct] at hle
    exact neg_le_neg_iff.mp hle

/-! ### Lagrangian, weak duality, strong duality, and complementary slackness -/

/-- Algebraic expansion of the storage Lagrangian into decision-variable terms and dual profit. -/
theorem storageLagrangian_eq (s : StorageUnit) (initSoc price : ℝ) (d : StorageSchedule)
    (μ : StorageDual) :
    storageLagrangian s initSoc price d μ =
      (μ.pi1 / s.efficiency + μ.pi5 - μ.pi4 - (price - s.degCost)) * d.discharge +
      (-s.efficiency * μ.pi1 + μ.pi3 - μ.pi2 + (price + s.degCost)) * d.charge +
      (μ.pi1 + μ.pi7 - μ.pi6) * d.soc -
      storageDualProfit s initSoc μ := by
  rw [storageLagrangian_def s initSoc price d μ, storageNegProfit_def s, storageProfit_def s,
    storageDualProfit_def s]
  ring

/-- For any dual feasible storage multiplier, the Lagrangian is constant in `(p^{dis}, p^{ch}, v)`
and equals `-storageDualProfit s initSoc μ`. -/
theorem storageLagrangian_eq_neg_dualProfit_of_dualFeasible {s : StorageUnit} {initSoc price : ℝ}
    {μ : StorageDual} (hμ : IsStorageDualFeasible s price μ) (d : StorageSchedule) :
    storageLagrangian s initSoc price d μ = -storageDualProfit s initSoc μ := by
  rw [isStorageDualFeasible_iff] at hμ
  obtain ⟨_, _, _, _, _, _, h4, h2, h6⟩ := hμ
  rw [storageLagrangian_eq, h4, h2, h6]
  ring

/-- Weak duality for the single-period storage LP: `storageProfit s price d ≤
storageDualProfit s initSoc μ`. -/
theorem storage_weakDuality {s : StorageUnit} {initSoc price : ℝ} {d : StorageSchedule}
    {μ : StorageDual} (hd : IsStorageFeasible s initSoc d)
    (hμ : IsStorageDualFeasible s price μ) :
    storageProfit s price d ≤ storageDualProfit s initSoc μ := by
  have hwd := LinearProgramming.weak_duality ((isPrimalFeasible_storageVec_iff s initSoc d).mpr hd)
    hμ.to_isDualFeasible
  rw [storageVec_dotProduct, storageNegProfit_def, storageDualVec_dotProduct] at hwd
  exact neg_le_neg_iff.mp hwd

/-- Complementary slackness characterization of zero duality gap for the single-period storage
linear program. -/
theorem storage_complementary_slackness_iff {s : StorageUnit} {initSoc price : ℝ}
    {d : StorageSchedule} {μ : StorageDual} (hd : IsStorageFeasible s initSoc d)
    (hμ : IsStorageDualFeasible s price μ) :
    storageProfit s price d = storageDualProfit s initSoc μ ↔
      μ.pi4 * d.discharge = 0 ∧ μ.pi2 * d.charge = 0 ∧ μ.pi6 * d.soc = 0 ∧
        μ.pi3 * (s.chargeCap - d.charge) = 0 ∧ μ.pi5 * (s.dischargeCap - d.discharge) = 0 ∧
        μ.pi7 * (s.socCap - d.soc) = 0 := by
  have hcs := LinearProgramming.complementary_slackness_iff
    ((isPrimalFeasible_storageVec_iff s initSoc d).mpr hd) hμ.to_isDualFeasible
  rw [storageVec_dotProduct, storageNegProfit_def, storageDualVec_dotProduct, neg_inj] at hcs
  have hslack := dualSlack_storageDualVec hμ
  rw [hcs]
  constructor
  · intro h
    have h0 : LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
        (storageDualVec μ) 0 * storageVec s d 0 = 0 := h 0
    have h1 : LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
        (storageDualVec μ) 1 * storageVec s d 1 = 0 := h 1
    have h2 : LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
        (storageDualVec μ) 2 * storageVec s d 2 = 0 := h 2
    have h3 : LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
        (storageDualVec μ) 3 * storageVec s d 3 = 0 := h 3
    have h4 : LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
        (storageDualVec μ) 4 * storageVec s d 4 = 0 := h 4
    have h5 : LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
        (storageDualVec μ) 5 * storageVec s d 5 = 0 := h 5
    rw [hslack.1, storageVec_def] at h0
    rw [hslack.2.1, storageVec_def] at h1
    rw [hslack.2.2.1, storageVec_def] at h2
    rw [hslack.2.2.2.1, storageVec_def] at h3
    rw [hslack.2.2.2.2.1, storageVec_def] at h4
    rw [hslack.2.2.2.2.2, storageVec_def] at h5
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ j
    fin_cases j
    · change LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
          (storageDualVec μ) 0 * storageVec s d 0 = 0
      rw [hslack.1, storageVec_def]; exact h0
    · change LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
          (storageDualVec μ) 1 * storageVec s d 1 = 0
      rw [hslack.2.1, storageVec_def]; exact h1
    · change LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
          (storageDualVec μ) 2 * storageVec s d 2 = 0
      rw [hslack.2.2.1, storageVec_def]; exact h2
    · change LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
          (storageDualVec μ) 3 * storageVec s d 3 = 0
      rw [hslack.2.2.2.1, storageVec_def]; exact h3
    · change LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
          (storageDualVec μ) 4 * storageVec s d 4 = 0
      rw [hslack.2.2.2.2.1, storageVec_def]; exact h4
    · change LinearProgramming.dualSlack (storageMatrix s) (storageObjCoeff s price)
          (storageDualVec μ) 5 * storageVec s d 5 = 0
      rw [hslack.2.2.2.2.2, storageVec_def]; exact h5

/-- **Storage strong LP duality**: every optimal single-period storage schedule admits an optimal
dual multiplier tuple achieving zero duality gap (`storageProfit = storageDualProfit`). -/
theorem exists_isStorageDualOptimal_of_isOptimal {s : StorageUnit} {initSoc price : ℝ}
    {d : StorageSchedule} (hd : IsStorageOptimal s initSoc price d) :
    ∃ μ : StorageDual, IsStorageDualOptimal s initSoc price μ ∧
      storageProfit s price d = storageDualProfit s initSoc μ := by
  have hd' := (isStorageOptimal_iff_isPrimalOptimal s initSoc price d).mp hd
  obtain ⟨z, hz, hEq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hd'
  obtain ⟨μ, hμ, hvec, hObj⟩ :=
    exists_isStorageDualFeasible_of_isDualFeasible s initSoc price hz.isDualFeasible
  refine ⟨μ, (isStorageDualOptimal_iff_isDualOptimal s initSoc price μ).mpr ⟨hμ, hvec.symm ▸ hz⟩,
    ?_⟩
  rw [storageVec_dotProduct, storageNegProfit_def] at hEq
  rw [hObj] at hEq
  exact neg_inj.mp hEq.symm

/-- Joint primal and dual attainment for the single-period storage LP whenever `0 ≤ initSoc ≤
s.socCap`. -/
theorem exists_isStorageOptimal_and_isDualOptimal (s : StorageUnit) {initSoc : ℝ}
    (hv0 : 0 ≤ initSoc) (hvCap : initSoc ≤ s.socCap) (price : ℝ) :
    ∃ d : StorageSchedule, ∃ μ : StorageDual,
      IsStorageOptimal s initSoc price d ∧ IsStorageDualOptimal s initSoc price μ ∧
        storageProfit s price d = storageDualProfit s initSoc μ := by
  let d0 : StorageSchedule := ⟨0, 0, initSoc⟩
  have hd0 : IsStorageFeasible s initSoc d0 := by
    rw [isStorageFeasible_iff]
    refine ⟨by simp [d0], le_rfl, s.chargeCap_nonneg, le_rfl, s.dischargeCap_nonneg, hv0, hvCap⟩
  have hP : ∃ x, LinearProgramming.IsPrimalFeasible (storageMatrix s) (storageRhs s initSoc) x :=
    ⟨storageVec s d0, (isPrimalFeasible_storageVec_iff s initSoc d0).mpr hd0⟩
  let pi3 := max (-(price + s.degCost)) 0
  let pi5 := max (price - s.degCost) 0
  let μ0 : StorageDual := ⟨0, pi3 + price + s.degCost, pi3, pi5 - (price - s.degCost), pi5, 0, 0⟩
  have hμ0 : IsStorageDualFeasible s price μ0 := by
    rw [isStorageDualFeasible_iff]
    refine ⟨?_, le_max_right _ _, ?_, le_max_right _ _, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · dsimp [μ0, pi3]; linarith [le_max_left (-(price + s.degCost)) 0]
    · dsimp [μ0, pi5]; linarith [le_max_left (price - s.degCost) 0]
    · simp [μ0]
    · simp [μ0]
    · simp [μ0]
  have hD : ∃ z, LinearProgramming.IsDualFeasible (storageMatrix s) (storageObjCoeff s price) z :=
    ⟨storageDualVec μ0, hμ0.to_isDualFeasible⟩
  obtain ⟨x, z, hx, hz, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  obtain ⟨hxeq, -⟩ := storageVec_eq_of_isPrimalFeasible hx.isPrimalFeasible
  obtain ⟨μ, hμ, hvec, hObj⟩ :=
    exists_isStorageDualFeasible_of_isDualFeasible s initSoc price hz.isDualFeasible
  let d : StorageSchedule := ⟨x 0, x 1, x 2⟩
  have hdOpt : IsStorageOptimal s initSoc price d :=
    (isStorageOptimal_iff_isPrimalOptimal s initSoc price d).mpr (hxeq ▸ hx)
  have hμOpt : IsStorageDualOptimal s initSoc price μ :=
    (isStorageDualOptimal_iff_isDualOptimal s initSoc price μ).mpr ⟨hμ, hvec.symm ▸ hz⟩
  refine ⟨d, μ, hdOpt, hμOpt, ?_⟩
  rw [hxeq, storageVec_dotProduct, storageNegProfit_def] at hEq
  rw [hObj] at hEq
  exact neg_inj.mp hEq

/-- In any dual feasible storage multiplier, the capacity-bound dual tail `pi3 * chargeCap +
pi5 * dischargeCap + pi7 * socCap` is nonnegative, so `pi1 * initSoc` is the only term in the
dual profit expression that can become negative. -/
theorem storage_dual_nonneg_tail {s : StorageUnit} {price : ℝ} {μ : StorageDual}
    (hμ : IsStorageDualFeasible s price μ) :
    0 ≤ μ.pi3 * s.chargeCap + μ.pi5 * s.dischargeCap + μ.pi7 * s.socCap := by
  rw [isStorageDualFeasible_iff] at hμ
  exact add_nonneg (add_nonneg (mul_nonneg hμ.2.1 s.chargeCap_nonneg)
    (mul_nonneg hμ.2.2.2.1 s.dischargeCap_nonneg)) (mul_nonneg hμ.2.2.2.2.2.1 s.socCap_nonneg)

/-- When initial SOC satisfies `0 ≤ initSoc ≤ s.socCap`, any optimal single-period storage
schedule earns nonnegative profit (`0 ≤ storageProfit s price d`). -/
theorem storage_profit_nonneg_of_feasible_init {s : StorageUnit} {initSoc price : ℝ}
    {d : StorageSchedule} (hv0 : 0 ≤ initSoc) (hvCap : initSoc ≤ s.socCap)
    (hd : IsStorageOptimal s initSoc price d) :
    0 ≤ storageProfit s price d := by
  have h0 : IsStorageFeasible s initSoc ⟨0, 0, initSoc⟩ := by
    rw [isStorageFeasible_iff]
    refine ⟨by simp, le_rfl, s.chargeCap_nonneg, le_rfl, s.dischargeCap_nonneg, hv0, hvCap⟩
  have hle := hd.le_profit h0
  rw [storageProfit_def] at hle
  simpa using hle

/-! ### High-price optimal profit and SOC sensitivity -/

private noncomputable def dischargeDualCert (s : StorageUnit) (price : ℝ) : StorageDual :=
  ⟨s.efficiency * (price - s.degCost),
    -s.efficiency * (s.efficiency * (price - s.degCost)) + price + s.degCost,
    0, 0, 0, s.efficiency * (price - s.degCost), 0⟩

private lemma isStorageDualFeasible_dischargeDualCert {s : StorageUnit} {price : ℝ}
    (hp : s.degCost ≤ price) :
    IsStorageDualFeasible s price (dischargeDualCert s price) := by
  rw [isStorageDualFeasible_iff]
  refine ⟨?_, le_rfl, le_rfl, le_rfl, mul_nonneg s.efficiency_pos.le (sub_nonneg.mpr hp),
    le_rfl, ?_, by simp [dischargeDualCert], by simp [dischargeDualCert]⟩
  · have hη1 : s.efficiency ^ 2 ≤ 1 := by nlinarith [s.efficiency_pos, s.efficiency_le_one]
    have h1 : s.efficiency ^ 2 * (price - s.degCost) ≤ price - s.degCost :=
      mul_le_of_le_one_left (sub_nonneg.mpr hp) hη1
    dsimp [dischargeDualCert]
    linarith [s.degCost_nonneg]
  · simp [dischargeDualCert, mul_div_cancel_left₀ _ s.efficiency_pos.ne']

private lemma isStorageOptimal_full_discharge {s : StorageUnit} {initSoc price : ℝ}
    (hv0 : 0 ≤ initSoc) (hcap : s.efficiency * initSoc ≤ s.dischargeCap)
    (hp : s.degCost ≤ price) :
    IsStorageOptimal s initSoc price ⟨s.efficiency * initSoc, 0, 0⟩ := by
  let d0 : StorageSchedule := ⟨s.efficiency * initSoc, 0, 0⟩
  have hd0 : IsStorageFeasible s initSoc d0 := by
    rw [isStorageFeasible_iff]
    refine ⟨?_, le_rfl, s.chargeCap_nonneg, mul_nonneg s.efficiency_pos.le hv0, hcap, le_rfl,
      s.socCap_nonneg⟩
    dsimp [d0]; rw [mul_div_cancel_left₀ _ s.efficiency_pos.ne']; ring
  rw [isStorageOptimal_iff]
  refine ⟨hd0, fun d' hd' ↦ ?_⟩
  rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff]
  have hwd := storage_weakDuality hd' (isStorageDualFeasible_dischargeDualCert hp)
  rw [storageDualProfit_def] at hwd
  have hprof : (dischargeDualCert s price).pi1 * initSoc +
      (dischargeDualCert s price).pi3 * s.chargeCap +
      (dischargeDualCert s price).pi5 * s.dischargeCap +
      (dischargeDualCert s price).pi7 * s.socCap = storageProfit s price d0 := by
    rw [storageProfit_def]
    simp only [dischargeDualCert, d0, zero_mul, add_zero, sub_zero]
    ring
  linarith

/-- Closed-form optimal single-period profit in the high-price discharging regime (`s.degCost ≤
price`): `min s.dischargeCap (s.efficiency * initSoc) * (price - s.degCost)`. -/
def storageDischargeProfit (s : StorageUnit) (price initSoc : ℝ) : ℝ :=
  min s.dischargeCap (s.efficiency * initSoc) * (price - s.degCost)

lemma storageDischargeProfit_def (s : StorageUnit) (price initSoc : ℝ) :
    storageDischargeProfit s price initSoc =
      min s.dischargeCap (s.efficiency * initSoc) * (price - s.degCost) := by rfl

/-- When `s.degCost ≤ price` and `0 ≤ initSoc ≤ s.socCap`, any optimal schedule achieves
`storageProfit s price d = storageDischargeProfit s price initSoc`. -/
theorem storage_profit_eq_dischargeProfit_of_isOptimal {s : StorageUnit} {initSoc price : ℝ}
    {d : StorageSchedule} (hv0 : 0 ≤ initSoc) (hvCap : initSoc ≤ s.socCap)
    (hp : s.degCost ≤ price) (hd : IsStorageOptimal s initSoc price d) :
    storageProfit s price d = storageDischargeProfit s price initSoc := by
  let pDis := min s.dischargeCap (s.efficiency * initSoc)
  let dW : StorageSchedule := ⟨pDis, 0, initSoc - pDis / s.efficiency⟩
  have hpDis_nn : 0 ≤ pDis := le_min s.dischargeCap_nonneg (mul_nonneg s.efficiency_pos.le hv0)
  have hsoc_eq : dW.soc - initSoc = -(dW.discharge / s.efficiency) + dW.charge * s.efficiency := by
    simp [dW]
  have hsoc_nn : 0 ≤ dW.soc := by
    have hmul : pDis ≤ initSoc * s.efficiency := by
      rw [mul_comm]; exact min_le_right s.dischargeCap (s.efficiency * initSoc)
    have hdiv : pDis / s.efficiency ≤ initSoc := (div_le_iff₀ s.efficiency_pos).mpr hmul
    dsimp [dW]; linarith
  have hsoc_le : dW.soc ≤ s.socCap := by
    have hnn : 0 ≤ pDis / s.efficiency := div_nonneg hpDis_nn s.efficiency_pos.le
    dsimp [dW]; linarith
  have hdW : IsStorageFeasible s initSoc dW := by
    rw [isStorageFeasible_iff]
    exact ⟨hsoc_eq, le_rfl, s.chargeCap_nonneg, hpDis_nn, min_le_left _ _, hsoc_nn, hsoc_le⟩
  have hprofW : storageProfit s price dW = storageDischargeProfit s price initSoc := by
    rw [storageProfit_def, storageDischargeProfit_def]
    dsimp [dW, pDis]
    ring
  have hge : storageDischargeProfit s price initSoc ≤ storageProfit s price d := by
    rw [← hprofW]; exact hd.le_profit hdW
  refine le_antisymm ?_ hge
  by_cases hcap : s.efficiency * initSoc ≤ s.dischargeCap
  · have hwd := storage_weakDuality hd.isStorageFeasible
      (isStorageDualFeasible_dischargeDualCert hp)
    rw [storageDualProfit_def] at hwd
    rw [storageDischargeProfit_def, min_eq_right hcap]
    have hEq : (dischargeDualCert s price).pi1 * initSoc +
        (dischargeDualCert s price).pi3 * s.chargeCap +
        (dischargeDualCert s price).pi5 * s.dischargeCap +
        (dischargeDualCert s price).pi7 * s.socCap =
        s.efficiency * initSoc * (price - s.degCost) := by
      simp only [dischargeDualCert, zero_mul, add_zero]; ring
    linarith
  · have hcap' : s.dischargeCap ≤ s.efficiency * initSoc := le_of_not_ge hcap
    let μ : StorageDual := ⟨0, price + s.degCost, 0, 0, price - s.degCost, 0, 0⟩
    have hμ : IsStorageDualFeasible s price μ := by
      rw [isStorageDualFeasible_iff]
      refine ⟨by linarith [s.degCost_nonneg, hp], le_rfl, le_rfl, sub_nonneg.mpr hp,
        le_rfl, le_rfl, by simp [μ], by simp [μ], by simp [μ]⟩
    have hwd := storage_weakDuality hd.isStorageFeasible hμ
    rw [storageDualProfit_def] at hwd
    rw [storageDischargeProfit_def, min_eq_left hcap']
    dsimp [μ] at hwd
    linarith

/-- In the high-price discharging regime (`s.degCost ≤ price`), optimal single-period profit is
monotone nondecreasing in initial SOC. -/
theorem storage_profit_mono_initSoc {s : StorageUnit} {price v1 v2 : ℝ}
    {d1 d2 : StorageSchedule} (hv1 : 0 ≤ v1) (hv1Cap : v1 ≤ s.socCap)
    (hv2 : 0 ≤ v2) (hv2Cap : v2 ≤ s.socCap) (hvle : v1 ≤ v2) (hp : s.degCost ≤ price)
    (hd1 : IsStorageOptimal s v1 price d1) (hd2 : IsStorageOptimal s v2 price d2) :
    storageProfit s price d1 ≤ storageProfit s price d2 := by
  rw [storage_profit_eq_dischargeProfit_of_isOptimal hv1 hv1Cap hp hd1,
    storage_profit_eq_dischargeProfit_of_isOptimal hv2 hv2Cap hp hd2,
    storageDischargeProfit_def, storageDischargeProfit_def]
  exact mul_le_mul_of_nonneg_right
    (min_le_min_left _ (mul_le_mul_of_nonneg_left hvle s.efficiency_pos.le)) (sub_nonneg.mpr hp)

/-- Sensitivity of high-price optimal storage profit with respect to initial SOC: when
`s.efficiency * v0 < s.dischargeCap`, the derivative of `storageDischargeProfit s price` at `v0`
is `+s.efficiency * (price - s.degCost)` (which equals `+\pi^{St,1}`). -/
theorem hasDerivAt_storageDischargeProfit_initSoc {s : StorageUnit} {price v0 : ℝ}
    (hlt : s.efficiency * v0 < s.dischargeCap) :
    HasDerivAt (fun v ↦ storageDischargeProfit s price v)
      (s.efficiency * (price - s.degCost)) v0 := by
  have hlin : HasDerivAt (fun v ↦ s.efficiency * v * (price - s.degCost))
      (s.efficiency * (price - s.degCost)) v0 := by
    have h1 : HasDerivAt (fun v ↦ s.efficiency * v) s.efficiency v0 := by
      simpa using (hasDerivAt_id v0).const_mul s.efficiency
    exact h1.mul_const (price - s.degCost)
  have hcont : Continuous (fun v : ℝ ↦ s.efficiency * v) :=
    continuous_const.mul continuous_id
  have hev : ∀ᶠ v in nhds v0, storageDischargeProfit s price v =
      s.efficiency * v * (price - s.degCost) := by
    have hopen : IsOpen {v : ℝ | s.efficiency * v < s.dischargeCap} :=
      (isOpen_gt' s.dischargeCap).preimage hcont
    filter_upwards [hopen.mem_nhds hlt] with v hv
    rw [storageDischargeProfit_def, min_eq_right (le_of_lt hv)]
  exact hlin.congr_of_eventuallyEq hev

/-- Derivative of the storage minimization objective `q^{St}` with respect to initial SOC is
`-s.efficiency * (price - s.degCost) = -\pi^{St,1}`. -/
theorem hasDerivAt_storageDischargeNegProfit_initSoc {s : StorageUnit} {price v0 : ℝ}
    (hlt : s.efficiency * v0 < s.dischargeCap) :
    HasDerivAt (fun v ↦ -storageDischargeProfit s price v)
      (-(s.efficiency * (price - s.degCost))) v0 := by
  have h : HasDerivAt (fun v ↦ (-1 : ℝ) * storageDischargeProfit s price v)
      ((-1 : ℝ) * (s.efficiency * (price - s.degCost))) v0 :=
    (hasDerivAt_storageDischargeProfit_initSoc hlt).const_mul (-1)
  simpa using h

/-! ### Two-settlement profit and Proposition 1 (negative combined storage profit) -/

/-- Full expansion of the standard two-settlement storage profit `TP^{St}_k`. -/
theorem storageTwoSettlementProfit_eq_expanded (s : StorageUnit) (priceDA priceRT : ℝ)
    (dDA dRT : StorageSchedule) :
    storageTwoSettlementProfit s priceDA priceRT dDA dRT =
      (dDA.discharge - dDA.charge) * priceDA - (dDA.discharge + dDA.charge) * s.degCost +
      ((dRT.discharge - dDA.discharge) - (dRT.charge - dDA.charge)) * priceRT -
      ((dRT.discharge - dDA.discharge) + (dRT.charge - dDA.charge)) * s.degCost := by
  rw [storageTwoSettlementProfit_def s, storageProfit_def s, storageIncrementalRTProfit_def s]
  ring

/-- Expression for `TP^{St}_k - \Pi^{DA}_k` (Step 2 of Proposition 1). -/
theorem storageTwoSettlementProfit_sub_da_eq (s : StorageUnit) (priceDA priceRT : ℝ)
    (dDA dRT : StorageSchedule) :
    storageTwoSettlementProfit s priceDA priceRT dDA dRT - storageProfit s priceDA dDA =
      (dRT.discharge - dDA.discharge) * (priceRT - s.degCost) -
      (dRT.charge - dDA.charge) * (priceRT + s.degCost) := by
  rw [storageTwoSettlementProfit_def s, storageIncrementalRTProfit_def s]
  ring

/-- Exact algebraic cancellation of DA degradation costs:
`TP^{St}_k = (p^{dis,DA}_k - p^{ch,DA}_k)(\lambda^{DA} - \lambda^{RT}) + \Pi^{RT-only}_k`. -/
theorem storageTwoSettlementProfit_eq_da_diff_add_rt (s : StorageUnit) (priceDA priceRT : ℝ)
    (dDA dRT : StorageSchedule) :
    storageTwoSettlementProfit s priceDA priceRT dDA dRT =
      (dDA.discharge - dDA.charge) * (priceDA - priceRT) + storageProfit s priceRT dRT := by
  rw [storageTwoSettlementProfit_def s, storageProfit_def s, storageProfit_def s,
    storageIncrementalRTProfit_def s]
  ring

/-- Unconditional discharge bound from SOC feasibility:
`d.discharge - s.efficiency ^ 2 * d.charge ≤ s.efficiency * initSoc`. -/
theorem storage_discharge_sub_sq_charge_le {s : StorageUnit} {initSoc : ℝ}
    {d : StorageSchedule} (hd : IsStorageFeasible s initSoc d) :
    d.discharge - s.efficiency ^ 2 * d.charge ≤ s.efficiency * initSoc := by
  have hsoc := hd.soc_eq
  have hvnn := hd.soc_nonneg
  have h1 : d.discharge / s.efficiency ≤ initSoc + d.charge * s.efficiency := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 s.efficiency_pos.le
  rw [mul_div_cancel₀ _ s.efficiency_pos.ne'] at h2
  linarith

/-- Whenever `price > -s.degCost` and `d.discharge = s.efficiency * initSoc`, any optimal schedule
has `d.charge = 0`. -/
theorem storage_charge_eq_zero_of_full_discharge {s : StorageUnit} {initSoc price : ℝ}
    {d : StorageSchedule} (hprice : -s.degCost < price)
    (hd : IsStorageOptimal s initSoc price d) (hfull : d.discharge = s.efficiency * initSoc) :
    d.charge = 0 := by
  have hfeas := hd.isStorageFeasible
  have hsoc : d.soc = d.charge * s.efficiency := by
    have h1 := hfeas.soc_eq
    rw [hfull, mul_div_cancel_left₀ _ s.efficiency_pos.ne'] at h1
    linarith
  have h0_soc : (0 : ℝ) ≤ s.socCap := s.socCap_nonneg
  let d' : StorageSchedule := ⟨d.discharge, 0, 0⟩
  have hd' : IsStorageFeasible s initSoc d' := by
    rw [isStorageFeasible_iff]
    refine ⟨?_, le_rfl, s.chargeCap_nonneg, hfeas.discharge_nonneg, hfeas.discharge_le,
      le_rfl, h0_soc⟩
    dsimp [d']
    rw [hfull, mul_div_cancel_left₀ _ s.efficiency_pos.ne', zero_mul, add_zero, zero_sub]
  have hle := hd.le_profit hd'
  rw [storageProfit_def, storageProfit_def] at hle
  have hterm : d.charge * (price + s.degCost) ≤ 0 := by
    dsimp [d'] at hle
    linarith
  have hpos : 0 < price + s.degCost := by linarith
  exact le_antisymm (nonpos_of_mul_nonpos_left hterm hpos) hfeas.charge_nonneg

/-- In the nondegenerate high-price regime (`s.degCost < price` and either `0 < s.degCost` or
`s.efficiency < 1`), any optimal schedule starting in `[0, s.socCap]` has zero charging
(`d.charge = 0`) and hence satisfies `d.discharge ≤ s.efficiency * initSoc`. -/
theorem storage_rt_charge_eq_zero_of_optimal {s : StorageUnit} {initSoc price : ℝ}
    {d : StorageSchedule} (hv0 : 0 ≤ initSoc) (hvCap : initSoc ≤ s.socCap)
    (hp : s.degCost < price) (hnd : 0 < s.degCost ∨ s.efficiency < 1)
    (hd : IsStorageOptimal s initSoc price d) :
    d.charge = 0 ∧ d.discharge ≤ s.efficiency * initSoc := by
  have hfeas := hd.isStorageFeasible
  have hc0 : d.charge = 0 := by
    by_contra hne
    have hc_pos : 0 < d.charge := lt_of_le_of_ne hfeas.charge_nonneg (Ne.symm hne)
    let pDis' := min d.discharge (s.efficiency * initSoc)
    have hpDis'_nn : 0 ≤ pDis' :=
      le_min hfeas.discharge_nonneg (mul_nonneg s.efficiency_pos.le hv0)
    let d' : StorageSchedule := ⟨pDis', 0, initSoc - pDis' / s.efficiency⟩
    have hd' : IsStorageFeasible s initSoc d' := by
      rw [isStorageFeasible_iff]
      have hmul : pDis' ≤ initSoc * s.efficiency := by
        rw [mul_comm]; exact min_le_right d.discharge (s.efficiency * initSoc)
      have hdiv : pDis' / s.efficiency ≤ initSoc := (div_le_iff₀ s.efficiency_pos).mpr hmul
      refine ⟨by simp [d'], le_rfl, s.chargeCap_nonneg, hpDis'_nn,
        (min_le_left _ _).trans hfeas.discharge_le, by dsimp [d']; linarith, ?_⟩
      have hnn : 0 ≤ pDis' / s.efficiency := div_nonneg hpDis'_nn s.efficiency_pos.le
      dsimp [d']; linarith
    have hgain : storageProfit s price d < storageProfit s price d' := by
      rw [storageProfit_def, storageProfit_def]
      dsimp [d']
      by_cases hbranch : d.discharge ≤ s.efficiency * initSoc
      · have hpDis_eq : pDis' = d.discharge := min_eq_left hbranch
        rw [hpDis_eq]
        have hpc : 0 < d.charge * (price + s.degCost) :=
          mul_pos hc_pos (by linarith [s.degCost_nonneg, hp])
        linarith
      · have hgt : s.efficiency * initSoc < d.discharge := lt_of_not_ge hbranch
        have hpDis_eq : pDis' = s.efficiency * initSoc := min_eq_right hgt.le
        rw [hpDis_eq]
        have hsq : d.discharge - s.efficiency * initSoc ≤ s.efficiency ^ 2 * d.charge := by
          have := storage_discharge_sub_sq_charge_le hfeas
          linarith
        have hcoef : s.efficiency ^ 2 * (price - s.degCost) < price + s.degCost := by
          rcases hnd with hdeg | heta
          · have hη1 : s.efficiency ^ 2 ≤ 1 := by
              nlinarith [s.efficiency_pos, s.efficiency_le_one]
            have h1 : s.efficiency ^ 2 * (price - s.degCost) ≤ price - s.degCost :=
              mul_le_of_le_one_left (sub_pos.mpr hp).le hη1
            linarith
          · have hη1 : s.efficiency ^ 2 < 1 := by nlinarith [s.efficiency_pos]
            have h1 : s.efficiency ^ 2 * (price - s.degCost) < price - s.degCost :=
              (mul_lt_iff_lt_one_left (sub_pos.mpr hp)).mpr hη1
            linarith [s.degCost_nonneg]
        have hstep1 : (d.discharge - s.efficiency * initSoc) * (price - s.degCost) ≤
            (s.efficiency ^ 2 * d.charge) * (price - s.degCost) :=
          mul_le_mul_of_nonneg_right hsq (sub_pos.mpr hp).le
        have hstep2 : d.charge * (s.efficiency ^ 2 * (price - s.degCost)) <
            d.charge * (price + s.degCost) :=
          mul_lt_mul_of_pos_left hcoef hc_pos
        linarith
    exact (not_lt.mpr (hd.le_profit hd')) hgain
  refine ⟨hc0, ?_⟩
  have hsub := storage_discharge_sub_sq_charge_le hfeas
  rw [hc0, mul_zero, sub_zero] at hsub
  exact hsub

/-- **Proposition 1, Step 2**: when `s.degCost ≤ priceRT`, `-s.degCost < priceDA`, and the DA
optimal dispatch discharges `dDA.discharge = s.efficiency * vDA0`, the RT two-settlement deviation
satisfies `TP^{St}_k - \Pi^{DA}_k ≤ -\eta_k \Delta v_{k,0} (\lambda^{RT} - C^{\mathrm{deg}}_k)`. -/
theorem storage_twoSettlementProfit_sub_da_le {s : StorageUnit}
    {vDA0 vRT0 priceDA priceRT : ℝ} {dDA dRT : StorageSchedule}
    (hDA_price : -s.degCost < priceDA) (hRT_price : s.degCost ≤ priceRT)
    (hdDA : IsStorageOptimal s vDA0 priceDA dDA)
    (hDA_full : dDA.discharge = s.efficiency * vDA0)
    (hdRT_feas : IsStorageFeasible s vRT0 dRT) :
    storageTwoSettlementProfit s priceDA priceRT dDA dRT - storageProfit s priceDA dDA ≤
      -(s.efficiency * socGap vDA0 vRT0 * (priceRT - s.degCost)) := by
  have hcDA : dDA.charge = 0 := storage_charge_eq_zero_of_full_discharge hDA_price hdDA hDA_full
  have hRT_dis := storage_discharge_sub_sq_charge_le hdRT_feas
  have hdis_diff : dRT.discharge - dDA.discharge ≤
      -(s.efficiency * socGap vDA0 vRT0) + s.efficiency ^ 2 * dRT.charge := by
    rw [socGap_def, hDA_full]; linarith
  have h1 : (dRT.discharge - dDA.discharge) * (priceRT - s.degCost) ≤
      (-(s.efficiency * socGap vDA0 vRT0) + s.efficiency ^ 2 * dRT.charge) *
        (priceRT - s.degCost) :=
    mul_le_mul_of_nonneg_right hdis_diff (sub_nonneg.mpr hRT_price)
  have h2 : s.efficiency ^ 2 * (priceRT - s.degCost) ≤ priceRT + s.degCost := by
    have hη1 : s.efficiency ^ 2 ≤ 1 := by nlinarith [s.efficiency_pos, s.efficiency_le_one]
    have hmul : s.efficiency ^ 2 * (priceRT - s.degCost) ≤ priceRT - s.degCost :=
      mul_le_of_le_one_left (sub_nonneg.mpr hRT_price) hη1
    linarith [s.degCost_nonneg]
  have h3 : dRT.charge * (s.efficiency ^ 2 * (priceRT - s.degCost)) ≤
      dRT.charge * (priceRT + s.degCost) :=
    mul_le_mul_of_nonneg_left h2 hdRT_feas.charge_nonneg
  rw [storageTwoSettlementProfit_sub_da_eq, hcDA, sub_zero]
  linarith

/-- **Proposition 1, Step 3 (interior RT discharge)**: whenever an optimal RT primal–dual pair
satisfies `0 < dRT.discharge < s.dischargeCap`, complementary slackness forces
`μRT.pi1 = s.efficiency * (priceRT - s.degCost)`. -/
theorem storage_rt_pi1_eq_of_interior_discharge {s : StorageUnit} {vRT0 priceRT : ℝ}
    {dRT : StorageSchedule} {μRT : StorageDual}
    (hdRT : IsStorageOptimal s vRT0 priceRT dRT)
    (hμRT : IsStorageDualOptimal s vRT0 priceRT μRT)
    (hpos : 0 < dRT.discharge) (hlt : dRT.discharge < s.dischargeCap) :
    μRT.pi1 = s.efficiency * (priceRT - s.degCost) := by
  obtain ⟨μ0, hμ0, hEq0⟩ := exists_isStorageDualOptimal_of_isOptimal hdRT
  have hdualEq : storageDualProfit s vRT0 μRT = storageDualProfit s vRT0 μ0 :=
    le_antisymm (hμRT.2 μ0 hμ0.1) (hμ0.2 μRT hμRT.1)
  have hEq : storageProfit s priceRT dRT = storageDualProfit s vRT0 μRT :=
    hEq0.trans hdualEq.symm
  have hcs := (storage_complementary_slackness_iff hdRT.isStorageFeasible hμRT.1).mp hEq
  have hpi4 : μRT.pi4 = 0 := (mul_eq_zero.mp hcs.1).resolve_right hpos.ne'
  have hpi5 : μRT.pi5 = 0 :=
    (mul_eq_zero.mp hcs.2.2.2.2.1).resolve_right (sub_pos.mpr hlt).ne'
  have hstat := hμRT.1.2.2.2.2.2.2.1
  rw [hpi4, hpi5, add_zero] at hstat
  have hdiv : μRT.pi1 / s.efficiency = priceRT - s.degCost := by linarith
  have hmul : μRT.pi1 = (priceRT - s.degCost) * s.efficiency :=
    (div_eq_iff s.efficiency_pos.ne').mp hdiv
  linarith

/-- Whenever initial RT SOC satisfies `0 < vRT0`, `s.efficiency * vRT0 < s.dischargeCap`, and
`s.degCost < priceRT`, any RT dual optimal multiplier has
`μRT.pi1 = s.efficiency * (priceRT - s.degCost)`. -/
theorem storage_rt_pi1_eq_of_pos_initSoc {s : StorageUnit} {vRT0 priceRT : ℝ}
    {μRT : StorageDual} (hvPos : 0 < vRT0)
    (hcap : s.efficiency * vRT0 < s.dischargeCap) (hp : s.degCost < priceRT)
    (hμRT : IsStorageDualOptimal s vRT0 priceRT μRT) :
    μRT.pi1 = s.efficiency * (priceRT - s.degCost) := by
  let d0 : StorageSchedule := ⟨s.efficiency * vRT0, 0, 0⟩
  have hopt0 : IsStorageOptimal s vRT0 priceRT d0 :=
    isStorageOptimal_full_discharge hvPos.le hcap.le hp.le
  exact storage_rt_pi1_eq_of_interior_discharge hopt0 hμRT (mul_pos s.efficiency_pos hvPos) hcap

/-- **Proposition 1 upper bound**: when `0 < vRT0`, `0 < socGap vDA0 vRT0`, `-s.degCost < priceDA`,
`s.degCost < priceRT`, `dDA` is DA-optimal with `dDA.discharge = s.efficiency * vDA0`, and `(dRT,
μRT)` is an RT optimal primal–dual pair, `TP^{St}_k ≤ \Pi^{DA}_k - \pi^{St,RT,1}_k \Delta v_{k,0}`
follows without any auxiliary hypothesis on `μRT.pi1`. -/
theorem storageTwoSettlementProfit_le_da_sub_pi1_mul_gap {s : StorageUnit}
    {vDA0 vRT0 priceDA priceRT : ℝ} {dDA dRT : StorageSchedule} {μRT : StorageDual}
    (hvRT_pos : 0 < vRT0) (hgap_pos : 0 < socGap vDA0 vRT0)
    (hDA_price : -s.degCost < priceDA) (hRT_price : s.degCost < priceRT)
    (hdDA : IsStorageOptimal s vDA0 priceDA dDA)
    (hDA_full : dDA.discharge = s.efficiency * vDA0)
    (hdRT : IsStorageOptimal s vRT0 priceRT dRT)
    (hμRT : IsStorageDualOptimal s vRT0 priceRT μRT) :
    storageTwoSettlementProfit s priceDA priceRT dDA dRT ≤
      storageProfit s priceDA dDA - μRT.pi1 * socGap vDA0 vRT0 := by
  have hvRT_lt : vRT0 < vDA0 := by
    rw [socGap_def] at hgap_pos
    linarith
  have hcap : s.efficiency * vRT0 < s.dischargeCap := by
    have hlt : s.efficiency * vRT0 < s.efficiency * vDA0 :=
      mul_lt_mul_of_pos_left hvRT_lt s.efficiency_pos
    linarith [hdDA.isStorageFeasible.discharge_le, hDA_full]
  have hpi1 : μRT.pi1 = s.efficiency * (priceRT - s.degCost) :=
    storage_rt_pi1_eq_of_pos_initSoc hvRT_pos hcap hRT_price hμRT
  have hstep2 := storage_twoSettlementProfit_sub_da_le hDA_price hRT_price.le hdDA hDA_full
    hdRT.isStorageFeasible
  rw [hpi1]
  linarith

/-- **Proposition 1 threshold corollary (scalar form)**: whenever `tp ≤ da - pi1 * gap`, `0 < pi1`,
and `da / pi1 < gap`, `tp < 0`. -/
theorem storageTwoSettlementProfit_neg_of_threshold {tp da pi1 gap : ℝ}
    (hle : tp ≤ da - pi1 * gap) (hpi1 : 0 < pi1) (hgap : da / pi1 < gap) :
    tp < 0 := by
  have hmul : da < pi1 * gap := by
    rwa [div_lt_iff₀ hpi1, mul_comm] at hgap
  linarith

/-- **Proposition 1 threshold criterion**: under `0 < vRT0`, `0 < socGap vDA0 vRT0`,
`-s.degCost < priceDA`, `s.degCost < priceRT`, optimal DA dispatch discharging
`dDA.discharge = s.efficiency * vDA0`, and RT optimal primal–dual pair `(dRT, μRT)`, exceeding
`\Pi^{DA}_k / \pi^{St,RT,1}_k < \Delta v_{k,0}` forces `TP^{St}_k < 0`. -/
theorem storageTwoSettlementProfit_lt_zero_of_threshold {s : StorageUnit}
    {vDA0 vRT0 priceDA priceRT : ℝ} {dDA dRT : StorageSchedule} {μRT : StorageDual}
    (hvRT_pos : 0 < vRT0) (hgap_pos : 0 < socGap vDA0 vRT0)
    (hDA_price : -s.degCost < priceDA) (hRT_price : s.degCost < priceRT)
    (hdDA : IsStorageOptimal s vDA0 priceDA dDA)
    (hDA_full : dDA.discharge = s.efficiency * vDA0)
    (hdRT : IsStorageOptimal s vRT0 priceRT dRT)
    (hμRT : IsStorageDualOptimal s vRT0 priceRT μRT)
    (hthr : storageProfit s priceDA dDA / μRT.pi1 < socGap vDA0 vRT0) :
    storageTwoSettlementProfit s priceDA priceRT dDA dRT < 0 := by
  have hvRT_lt : vRT0 < vDA0 := by
    rw [socGap_def] at hgap_pos
    linarith
  have hcap : s.efficiency * vRT0 < s.dischargeCap := by
    have hlt : s.efficiency * vRT0 < s.efficiency * vDA0 :=
      mul_lt_mul_of_pos_left hvRT_lt s.efficiency_pos
    linarith [hdDA.isStorageFeasible.discharge_le, hDA_full]
  have hpi1 : μRT.pi1 = s.efficiency * (priceRT - s.degCost) :=
    storage_rt_pi1_eq_of_pos_initSoc hvRT_pos hcap hRT_price hμRT
  have hpi1_pos : 0 < μRT.pi1 := by
    rw [hpi1]
    exact mul_pos s.efficiency_pos (sub_pos.mpr hRT_price)
  have hle := storageTwoSettlementProfit_le_da_sub_pi1_mul_gap hvRT_pos hgap_pos hDA_price
    hRT_price hdDA hDA_full hdRT hμRT
  exact storageTwoSettlementProfit_neg_of_threshold hle hpi1_pos hthr

/-- **Attainability of negative combined storage profit (Proposition 1)**: for any storage unit
with `0 < s.socCap`, `0 < s.dischargeCap`, any `vDA0` with `0 < vDA0 ≤ s.socCap` and
`s.efficiency * vDA0 ≤ s.dischargeCap`, and any prices `s.degCost < priceDA < priceRT`, there
exists a physically valid realized SOC `vRT0 ∈ (0, vDA0)` together with optimal DA and RT primal
and dual solutions satisfying `dDA.discharge = s.efficiency * vDA0`,
`TP^{St}_k ≤ \Pi^{DA}_k - \pi^{St,RT,1}_k \Delta v_{k,0}`, and `TP^{St}_k < 0`. -/
theorem exists_storage_negative_twoSettlementProfit {s : StorageUnit}
    {vDA0 priceDA priceRT : ℝ} (hvDA_pos : 0 < vDA0) (hvDA_cap : vDA0 ≤ s.socCap)
    (hvDA_dis : s.efficiency * vDA0 ≤ s.dischargeCap) (hDA_price : s.degCost < priceDA)
    (hspread : priceDA < priceRT) :
    ∃ vRT0 : ℝ, ∃ dDA dRT : StorageSchedule, ∃ μRT : StorageDual,
      0 < vRT0 ∧ vRT0 < vDA0 ∧ vRT0 ≤ s.socCap ∧
        IsStorageOptimal s vDA0 priceDA dDA ∧ dDA.discharge = s.efficiency * vDA0 ∧
        IsStorageOptimal s vRT0 priceRT dRT ∧ IsStorageDualOptimal s vRT0 priceRT μRT ∧
        storageProfit s priceDA dDA / μRT.pi1 < socGap vDA0 vRT0 ∧
        storageTwoSettlementProfit s priceDA priceRT dDA dRT ≤
          storageProfit s priceDA dDA - μRT.pi1 * socGap vDA0 vRT0 ∧
        storageTwoSettlementProfit s priceDA priceRT dDA dRT < 0 := by
  have hRT_price : s.degCost < priceRT := hDA_price.trans hspread
  let vRT0 : ℝ := vDA0 * (priceRT - priceDA) / (2 * (priceRT - s.degCost))
  have hden_pos : 0 < 2 * (priceRT - s.degCost) := by linarith
  have hnum_pos : 0 < vDA0 * (priceRT - priceDA) := mul_pos hvDA_pos (sub_pos.mpr hspread)
  have hvRT_pos : 0 < vRT0 := div_pos hnum_pos hden_pos
  have hvRT_lt : vRT0 < vDA0 := by
    rw [div_lt_iff₀ hden_pos]
    have hcmp : priceRT - priceDA < 2 * (priceRT - s.degCost) := by linarith
    nlinarith
  have hvRT_cap : vRT0 ≤ s.socCap := hvRT_lt.le.trans hvDA_cap
  let dDA : StorageSchedule := ⟨s.efficiency * vDA0, 0, 0⟩
  have hdDA_opt : IsStorageOptimal s vDA0 priceDA dDA :=
    isStorageOptimal_full_discharge hvDA_pos.le hvDA_dis hDA_price.le
  have hvRT_dis : s.efficiency * vRT0 < s.dischargeCap :=
    (mul_lt_mul_of_pos_left hvRT_lt s.efficiency_pos).trans_le hvDA_dis
  let dRT : StorageSchedule := ⟨s.efficiency * vRT0, 0, 0⟩
  have hdRT_opt : IsStorageOptimal s vRT0 priceRT dRT :=
    isStorageOptimal_full_discharge hvRT_pos.le hvRT_dis.le hRT_price.le
  obtain ⟨μRT, hμRT, -⟩ := exists_isStorageDualOptimal_of_isOptimal hdRT_opt
  have hpi1 : μRT.pi1 = s.efficiency * (priceRT - s.degCost) :=
    storage_rt_pi1_eq_of_pos_initSoc hvRT_pos hvRT_dis hRT_price hμRT
  have hgap_pos : 0 < socGap vDA0 vRT0 := by
    rw [socGap_def]
    linarith
  have hgap : storageProfit s priceDA dDA / μRT.pi1 < socGap vDA0 vRT0 := by
    rw [storageProfit_def, socGap_def, hpi1,
      div_lt_iff₀ (mul_pos s.efficiency_pos (sub_pos.mpr hRT_price))]
    have hcalc : (s.efficiency * vDA0 - 0) * priceDA - (s.efficiency * vDA0 + 0) * s.degCost =
        s.efficiency * (vDA0 * (priceDA - s.degCost)) := by ring
    dsimp [dDA]
    rw [hcalc]
    have hgap_eq : (vDA0 - vRT0) * (s.efficiency * (priceRT - s.degCost)) =
        s.efficiency * ((vDA0 - vRT0) * (priceRT - s.degCost)) := by ring
    rw [hgap_eq]
    refine mul_lt_mul_of_pos_left ?_ s.efficiency_pos
    have hsub : (vDA0 - vRT0) * (priceRT - s.degCost) =
        vDA0 * (priceRT - s.degCost) - vDA0 * (priceRT - priceDA) / 2 := by
      dsimp [vRT0]
      field_simp [(sub_pos.mpr hRT_price).ne']
    rw [hsub]
    have hdiff : 0 < vDA0 * (priceRT - priceDA) := mul_pos hvDA_pos (sub_pos.mpr hspread)
    linarith
  have hbound : storageTwoSettlementProfit s priceDA priceRT dDA dRT ≤
      storageProfit s priceDA dDA - μRT.pi1 * socGap vDA0 vRT0 :=
    storageTwoSettlementProfit_le_da_sub_pi1_mul_gap hvRT_pos hgap_pos
      (by linarith [s.degCost_nonneg, hDA_price]) hRT_price hdDA_opt rfl hdRT_opt hμRT
  have hneg : storageTwoSettlementProfit s priceDA priceRT dDA dRT < 0 :=
    storageTwoSettlementProfit_lt_zero_of_threshold hvRT_pos hgap_pos
      (by linarith [s.degCost_nonneg, hDA_price]) hRT_price hdDA_opt rfl hdRT_opt hμRT hgap
  exact ⟨vRT0, dDA, dRT, μRT, hvRT_pos, hvRT_lt, hvRT_cap, hdDA_opt, rfl, hdRT_opt, hμRT,
    hgap, hbound, hneg⟩

/-- Concrete non-degenerate intended-domain witness for Proposition 1 with `η = 9/10`,
`C^{deg} = 5`, `Pbar^{ch} = Pbar^{dis} = 20`, `Vbar = 15`, `v^{DA}_0 = 10`, `v^{RT}_0 = 1`,
`λ^{DA} = 10`, and `λ^{RT} = 30` (yielding `Π^{DA} = 45`, `π^{St,RT,1} = 22.5`, `Δv = 9`,
`TP^{St} = -157.5 < 0`). -/
theorem storage_prop1_intendedDomain_witness :
    let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let dDA : StorageSchedule := ⟨9, 0, 0⟩
    let dRT : StorageSchedule := ⟨9 / 10, 0, 0⟩
    let μRT : StorageDual := ⟨45 / 2, 1475 / 100, 0, 0, 0, 45 / 2, 0⟩
    IsStorageOptimal s 10 10 dDA ∧ IsStorageOptimal s 1 30 dRT ∧
      IsStorageDualOptimal s 1 30 μRT ∧
      storageProfit s 10 dDA = 45 ∧ μRT.pi1 = 45 / 2 ∧
      socGap 10 1 = 9 ∧
      storageTwoSettlementProfit s 10 30 dDA dRT = -(315 / 2) ∧
      storageTwoSettlementProfit s 10 30 dDA dRT ≤
        storageProfit s 10 dDA - μRT.pi1 * socGap 10 1 ∧
      storageTwoSettlementProfit s 10 30 dDA dRT < 0 := by
  let s : StorageUnit := ⟨20, 20, 15, 9 / 10, 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  let dDA : StorageSchedule := ⟨9, 0, 0⟩
  let dRT : StorageSchedule := ⟨9 / 10, 0, 0⟩
  let μDA : StorageDual := ⟨9 / 2, 1095 / 100, 0, 0, 0, 9 / 2, 0⟩
  let μRT : StorageDual := ⟨45 / 2, 1475 / 100, 0, 0, 0, 45 / 2, 0⟩
  have hμDA_feas : IsStorageDualFeasible s 10 μDA := by
    rw [isStorageDualFeasible_iff]
    refine ⟨by norm_num, le_rfl, le_rfl, le_rfl, by norm_num, le_rfl, ?_, ?_, ?_⟩ <;>
      norm_num [s, μDA]
  have hμRT_feas : IsStorageDualFeasible s 30 μRT := by
    rw [isStorageDualFeasible_iff]
    refine ⟨by norm_num, le_rfl, le_rfl, le_rfl, by norm_num, le_rfl, ?_, ?_, ?_⟩ <;>
      norm_num [s, μRT]
  have hdDA_feas : IsStorageFeasible s 10 dDA := by
    rw [isStorageFeasible_iff]
    refine ⟨by norm_num [s, dDA], le_rfl, by norm_num [s], by norm_num [dDA], by norm_num [s, dDA],
      le_rfl, by norm_num [s]⟩
  have hdRT_feas : IsStorageFeasible s 1 dRT := by
    rw [isStorageFeasible_iff]
    refine ⟨by norm_num [s, dRT], le_rfl, by norm_num [s], by norm_num [dRT], by norm_num [s, dRT],
      le_rfl, by norm_num [s]⟩
  have hEqDA : storageProfit s 10 dDA = storageDualProfit s 10 μDA := by
    rw [storageProfit_def, storageDualProfit_def]; norm_num [s, dDA, μDA]
  have hEqRT : storageProfit s 30 dRT = storageDualProfit s 1 μRT := by
    rw [storageProfit_def, storageDualProfit_def]; norm_num [s, dRT, μRT]
  have hdDA_opt : IsStorageOptimal s 10 10 dDA := by
    rw [isStorageOptimal_iff]
    refine ⟨hdDA_feas, fun d' hd' ↦ ?_⟩
    rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff, hEqDA]
    exact storage_weakDuality hd' hμDA_feas
  have hdRT_opt : IsStorageOptimal s 1 30 dRT := by
    rw [isStorageOptimal_iff]
    refine ⟨hdRT_feas, fun d' hd' ↦ ?_⟩
    rw [storageNegProfit_def, storageNegProfit_def, neg_le_neg_iff, hEqRT]
    exact storage_weakDuality hd' hμRT_feas
  have hμRT_opt : IsStorageDualOptimal s 1 30 μRT := by
    rw [isStorageDualOptimal_iff]
    refine ⟨hμRT_feas, fun μ' hμ' ↦ ?_⟩
    rw [← hEqRT]
    exact storage_weakDuality hdRT_feas hμ'
  have hprofDA : storageProfit s 10 dDA = 45 := by
    rw [storageProfit_def]; norm_num [s, dDA]
  have htp : storageTwoSettlementProfit s 10 30 dDA dRT = -(315 / 2) := by
    rw [storageTwoSettlementProfit_def, storageProfit_def, storageIncrementalRTProfit_def]
    norm_num [s, dDA, dRT]
  refine ⟨hdDA_opt, hdRT_opt, hμRT_opt, hprofDA, rfl, by rw [socGap_def]; norm_num, htp, ?_, ?_⟩
  · rw [htp, hprofDA, socGap_def]; norm_num [μRT]
  · rw [htp]; norm_num

end Papers.arxiv_2610_39313

end
