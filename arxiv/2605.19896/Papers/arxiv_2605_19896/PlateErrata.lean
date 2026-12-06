module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v1), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19896.DiscreteBochner
public import Papers.arxiv_2605_19896.ErrorEstimation
public import Papers.arxiv_2605_19896.FiniteElementModel
public import Papers.arxiv_2605_19896.StoredEnergy

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Concrete Counterexamples for Source Discrepancies (`arXiv:2605.19896v1`)

Constructive, genuine-carrier counterexamples witnessing the four verified mathematical errata in
`main.tex` (`arXiv:2605.19896v1`), under standard Lean axioms:

1. `erratum_garding_and_poincare_shear_counterexample`: pure shear displacement
   `shearStateV ∈ StateV unitBox3Config` (`v(x) = (0, x_0, 0)`) with isotropic elasticity
   `(\mu, \lambda) = (1, 1)` falsifies the Gårding inequality `\eqref{eq:garding}`
   (`main.tex:428`, `5/3 < 8/3`) and the omitted-Korn coercivity formula
   `a_{q_r} = \tilde{\kappa} / C_P^2` (`main.tex:1018`, `1693`).
2. `erratum_blockStep_dtSq_counterexample`: `IsWellPosedFOM` witness falsifying the `\zeta \Delta t`
   forcing factor in `main.tex:675` (`4 ≠ 2`; exact factor is `\zeta (\Delta t)^2`).
3. `erratum_discreteGrad_terminal_zero_counterexample`: one-step `IsWellPosedFOM` witness where
   the paper's `k = 1, ..., K` sum with terminal `p_h^K = 0` (`main.tex:719`, `734-738`) vanishes
   identically while `fderiv ℝ (fomJ F) q₀ ≠ 0` and `fomGradJ F q₀ ≠ 0`.
4. `erratum_errorEst_rho_init_dt_counterexample`: `IsWellPosedFOM` and `IsOrthonormalRB` witnesses
   falsifying `\eqref{eq:state_apost_error_est}` without `1 / \sqrt{\rho}`, without `\rho` in
   the energy norm, without `u_r^0 = u_h^0, \dot{u}_r^0 = \dot{u}_h^0`, and falsifying
   `\tilde{\Delta}^{\mathrm{pr}} \le \Delta^{\mathrm{pr}}` without `\sqrt{\Delta t / \rho}`
   (`main.tex:968-1014`, `1528`, `1644`).

## Formalization Notes

Matches `README.md#formalization-notes` Items 1--4.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open Matrix MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix

private lemma posDef_one_fin (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [star_trivial, one_mulVec, dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := posDef_one_fin 1

private lemma inv_one_fin (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
  (Matrix.one_mul (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹).symm.trans
    (Matrix.mul_nonsing_inv (1 : Matrix (Fin n) (Fin n) ℝ) (by simp))

private lemma inv_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := inv_one_fin 1

private lemma inv_one_of_eq_one {n : ℕ} (hn : n = 1) :
    (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := by
  subst hn; exact inv_one_fin1

private lemma posSemidef_smul_nonneg {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  let := Fintype.ofFinite n
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr ?_) fun x ↦ ?_
  · rw [Matrix.IsSymm, Matrix.transpose_smul, (isHermitian_iff_isSymm.mp hM.isHermitian).eq]
  · have hx := hM.dotProduct_mulVec_nonneg x
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_nonneg hc hx

private def idx0 {n : ℕ} (hn : n = 1) : Fin n := ⟨0, hn ▸ zero_lt_one⟩

private lemma idx0_castSucc {K : ℕ} (hK : K = 1) :
    (idx0 hK).castSucc = (0 : Fin (K + 1)) := by subst hK; rfl

private lemma idx0_succ {K : ℕ} (hK : K = 1) :
    (idx0 hK).succ = (1 : Fin (K + 1)) := by subst hK; rfl

private lemma one_eq_fin_last {K : ℕ} (hK : K = 1) :
    (1 : Fin (K + 1)) = Fin.last K := by subst hK; rfl

private lemma eq_idx0 {n : ℕ} (hn : n = 1) (k : Fin n) : k = idx0 hn := by
  subst hn; exact Fin.eq_zero k

private lemma sum_fin_one' {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) (hn : n = 1) : (∑ k : Fin n, f k) = f (idx0 hn) := by
  subst hn; exact Fin.sum_univ_one f

/-! ### 1. Pure-Shear Counterexample to the Gårding and Coercivity Claims (Item 1) -/

section GardingCounterexample

private lemma unitBox3_mem_Ioo {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))) (m : Fin 3) :
    x m ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitBox3Config_Ω] at hx
  exact TauCeti.mem_polyhedronBox_iff.mp hx m

private lemma setIntegral_unitBox3_coord0 {g : ℝ → ℝ} (_hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ∫ x in (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))), g (x 0) =
      ∫ t in (0 : ℝ)..1, g t := by
  let e : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have he_coe : (e : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 := rfl
  have hmp : MeasurePreserving (e : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) volume volume := by
    rw [he_coe]; exact PiLp.volume_preserving_toLp (Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1)
  have hpre : e ⁻¹' (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))) = box := by
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe, unitBox3Config_Ω, TauCeti.mem_polyhedronBox_iff,
      box, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies]
    exact ⟨fun h i ↦ h i, fun h m ↦ h m⟩
  have hint_mp :
      ∫ y in box, g (e y 0) =
        ∫ x in (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))), g (x 0) := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun x ↦ g (x 0))
      (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))
  have he0 : ∀ y : Fin 3 → ℝ, g (e y 0) = g (y 0) := fun _ ↦ rfl
  let f : Fin 3 → ℝ → ℝ := fun i t ↦
    if i = 0 then (Set.Ioo (0 : ℝ) 1).indicator g t
    else (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t
  have hind : ∀ y : Fin 3 → ℝ,
      box.indicator (fun y ↦ g (y 0)) y = ∏ i : Fin 3, f i (y i) := fun y ↦ by
    by_cases hy : y ∈ box
    · have hy' : ∀ i : Fin 3, y i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ hy i (Set.mem_univ i)
      rw [Set.indicator_of_mem hy, Fin.prod_univ_three]
      simp [f, Set.indicator_of_mem (hy' 0), Set.indicator_of_mem (hy' 1),
        Set.indicator_of_mem (hy' 2)]
    · rw [Set.indicator_of_notMem hy]
      have hex : ∃ i : Fin 3, y i ∉ Set.Ioo (0 : ℝ) 1 := by
        simpa [box, Set.mem_pi] using hy
      rcases hex with ⟨i, hi⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      dsimp [f]
      split_ifs <;> simp [Set.indicator_of_notMem hi]
  have hpi : ∫ y : Fin 3 → ℝ, ∏ i : Fin 3, f i (y i) =
      ∏ i : Fin 3, ∫ t, f i t ∂(volume : Measure ℝ) :=
    MeasureTheory.integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 ↦ ℝ) f
  have hbox_eq : ∫ y in box, g (e y 0) =
      ∫ y, box.indicator (fun y ↦ g (y 0)) y ∂(volume : Measure (Fin 3 → ℝ)) := by
    simp_rw [he0]
    exact (MeasureTheory.integral_indicator
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).symm
  have hf0 : ∫ t, f 0 t ∂(volume : Measure ℝ) = ∫ t in (0 : ℝ)..1, g t := by
    simp only [f, ↓reduceIte]
    rw [MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hf12 : ∀ i : Fin 3, i ≠ 0 → ∫ t, f i t ∂(volume : Measure ℝ) = 1 := fun i hi ↦ by
    simp only [f, hi, ↓reduceIte]
    rw [MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp
  rw [← hint_mp, hbox_eq]
  simp_rw [hind]
  rw [hpi, Fin.prod_univ_three, hf0, hf12 1 (by decide), hf12 2 (by decide), mul_one, mul_one]

private lemma setIntegral_unitBox3_one :
    ∫ _x in (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))), (1 : ℝ) = 1 := by
  have h := setIntegral_unitBox3_coord0 (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  simpa using h

private lemma setIntegral_unitBox3_coord0_sq :
    ∫ x in (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))), (x 0) ^ 2 = 1 / 3 := by
  have h := setIntegral_unitBox3_coord0 (g := fun t : ℝ ↦ t ^ 2)
    (continuous_pow 2).continuousOn
  have hid : ∫ t in (0 : ℝ)..1, t ^ 2 = (1 : ℝ) ^ 3 / 3 - 0 ^ 3 / 3 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ))
      ((continuous_pow 2).intervalIntegrable 0 1)
  rw [h, hid]
  norm_num

private def shearCoord0W1p :
    TauCeti.W1p volume unitBox3Config.Ω 2 :=
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let f₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ e₀
  let ν := volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))
  have : IsFiniteMeasure ν := unitBox3Config.isFiniteMeasure
  let gLp : Lp (EuclideanSpace ℝ (Fin 3)) 2 ν := Lp.const 2 ν e₀
  have hf_mem : MemLp (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 ν := by
    refine MemLp.mono' (memLp_const (1 : ℝ)) f₀.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem unitBox3Config.Ω.isOpen.measurableSet] with x hx
    have hx0 := unitBox3_mem_Ioo hx 0
    have hfval : f₀ x = x 0 := by
      simp [f₀, e₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [hfval, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx0.1], hx0.2.le⟩
  have hwf : TauCeti.HasWeakFDerivOn volume unitBox3Config.Ω
      (hf_mem.toLp (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)) (fun x ↦ innerSL ℝ (gLp x)) := by
    have hfd : ∀ x : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x = f₀ := fun _ ↦ f₀.hasFDerivAt.fderiv
    have hloc : LocallyIntegrableOn (fderiv ℝ (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ))
        (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))) volume := by
      rw [show fderiv ℝ (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ f₀ from funext hfd]
      exact locallyIntegrableOn_const f₀
    refine ((TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := unitBox3Config.Ω)
      hloc (fun _ _ ↦ f₀.differentiableAt)).congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_const 2 ν e₀] with x hx
    have hg : gLp x = e₀ := hx
    rw [hfd x, hg]
  TauCeti.W1p.mk (hf_mem.toLp (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)) gLp hwf

private lemma shearCoord0W1p_value_ae :
    TauCeti.W1p.value shearCoord0W1p =ᵐ[
      volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let f₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ e₀
  let ν := volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))
  have : IsFiniteMeasure ν := unitBox3Config.isFiniteMeasure
  have hf_mem : MemLp (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 ν := by
    refine MemLp.mono' (memLp_const (1 : ℝ)) f₀.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem unitBox3Config.Ω.isOpen.measurableSet] with x hx
    have hx0 := unitBox3_mem_Ioo hx 0
    have hfval : f₀ x = x 0 := by
      simp [f₀, e₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [hfval, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx0.1], hx0.2.le⟩
  change TauCeti.W1p.value (TauCeti.W1p.mk (hf_mem.toLp (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)) _ _)
    =ᵐ[ν] _
  rw [TauCeti.W1p.value_mk]
  filter_upwards [hf_mem.coeFn_toLp] with x hx
  rw [hx]
  simp [f₀, e₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]

private lemma shearCoord0W1p_gradient_ae :
    TauCeti.W1p.gradient shearCoord0W1p =ᵐ[
      volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let ν := volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))
  have : IsFiniteMeasure ν := unitBox3Config.isFiniteMeasure
  change TauCeti.W1p.gradient (TauCeti.W1p.mk _ (Lp.const 2 ν e₀) _) =ᵐ[ν] _
  rw [TauCeti.W1p.gradient_mk]
  exact Lp.coeFn_const 2 ν e₀

private lemma shearCoord0W1p_mem_mixedDirichlet :
    shearCoord0W1p ∈ TauCeti.PDE.scalarMixedDirichletSubmodule (by omega)
      unitBox3Config.hbdd_lipschitz unitBox3Config.ΓD := by
  rw [TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff, Lp.eq_zero_iff_ae_eq_zero]
  have htr := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn (by omega)
    unitBox3Config.hbdd_lipschitz
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).continuousOn) shearCoord0W1p_value_ae
  have hpart := TauCeti.PDE.partialBoundaryTraceL_ae_eq (by omega)
    unitBox3Config.hbdd_lipschitz unitBox3Config.ΓD shearCoord0W1p
  filter_upwards [hpart, ae_restrict_of_ae htr, ae_restrict_mem unitBox3Config.hΓD_meas]
    with x hx1 hx2 hx3
  have hx0 : x 0 = 0 := by
    rw [unitBox3Config_ΓD] at hx3
    exact hx3.2
  rw [hx1, hx2, hx0]; rfl

/-- Pure-shear clamped displacement field `v(x) = (0, x_0, 0)` on `(0, 1)^3` clamped at
`x_0 = 0` (`unitBox3Config`). -/
def shearStateV : StateV unitBox3Config :=
  ⟨WithLp.toLp 2 ![0, shearCoord0W1p, 0], by
    rw [TauCeti.PDE.mem_mixedDirichletSubmodule_iff]
    refine PiLp.ext fun i ↦ ?_
    rw [TauCeti.PDE.vecPartialBoundaryTraceL_apply, PiLp.zero_apply]
    fin_cases i
    · change TauCeti.PDE.partialBoundaryTraceL (by omega) unitBox3Config.hbdd_lipschitz
        unitBox3Config.ΓD 0 = 0
      exact map_zero _
    · exact (TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff (by omega)
        unitBox3Config.hbdd_lipschitz unitBox3Config.ΓD shearCoord0W1p).mp
        shearCoord0W1p_mem_mixedDirichlet
    · change TauCeti.PDE.partialBoundaryTraceL (by omega) unitBox3Config.hbdd_lipschitz
        unitBox3Config.ΓD 0 = 0
      exact map_zero _⟩

private lemma shearStateV_0 :
    (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) 0 = 0 := rfl

private lemma shearStateV_1 :
    (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) 1 = shearCoord0W1p := rfl

private lemma shearStateV_2 :
    (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) 2 = 0 := rfl

private lemma inner_L2_self_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} (f : Lp ℝ 2 ν) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma norm_pivotMap_shearStateV_1_sq :
    ‖pivotMap unitBox3Config shearStateV 1‖ ^ 2 = 1 / 3 := by
  rw [pivotMap_apply, shearStateV_1, inner_L2_self_eq]
  have hae : (fun x ↦ (TauCeti.W1p.value shearCoord0W1p x) ^ 2) =ᵐ[
      volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 0) ^ 2 := by
    filter_upwards [shearCoord0W1p_value_ae] with x hx; rw [hx]
  rw [integral_congr_ae hae, setIntegral_unitBox3_coord0_sq]

private lemma norm_pivotMap_shearStateV_sq :
    ‖pivotMap unitBox3Config shearStateV‖ ^ 2 = 1 / 3 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  have h0 : ‖pivotMap unitBox3Config shearStateV 0‖ ^ 2 = 0 := by
    rw [pivotMap_apply, shearStateV_0, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero,
      zero_pow two_ne_zero]
  have h2 : ‖pivotMap unitBox3Config shearStateV 2‖ ^ 2 = 0 := by
    rw [pivotMap_apply, shearStateV_2, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero,
      zero_pow two_ne_zero]
  rw [h0, norm_pivotMap_shearStateV_1_sq, h2]
  norm_num

private lemma norm_gradient_shearCoord0W1p_sq :
    ‖TauCeti.W1p.gradient shearCoord0W1p‖ ^ 2 = 1 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hnorm1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have hae : (fun x ↦ ‖TauCeti.W1p.gradient shearCoord0W1p x‖ ^ 2) =ᵐ[
      volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [shearCoord0W1p_gradient_ae] with x hx
    rw [hx, hnorm1]
  rw [integral_congr_ae hae, setIntegral_unitBox3_one]

private lemma norm_sobolevGradL_shearStateV_sq :
    ‖TauCeti.PDE.sobolevGradL (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω)‖ ^ 2 =
      1 := by
  rw [TauCeti.PDE.norm_sobolevGradL_sq_eq, Fin.sum_univ_three]
  have h0 :
      ‖TauCeti.W1p.gradient
          ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) 0)‖ ^ 2 = 0 := by
    rw [shearStateV_0, ← TauCeti.W1p.gradientL_apply, map_zero, norm_zero, zero_pow two_ne_zero]
  have h2 :
      ‖TauCeti.W1p.gradient
          ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) 2)‖ ^ 2 = 0 := by
    rw [shearStateV_2, ← TauCeti.W1p.gradientL_apply, map_zero, norm_zero, zero_pow two_ne_zero]
  have h1 :
      ‖TauCeti.W1p.gradient
          ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) 1)‖ ^ 2 = 1 := by
    rw [shearStateV_1]; exact norm_gradient_shearCoord0W1p_sq
  rw [h0, h1, h2]
  norm_num

private lemma norm_shearStateV_sq : ‖shearStateV‖ ^ 2 = 4 / 3 := by
  rw [← Submodule.norm_coe shearStateV, TauCeti.PDE.norm_sobolevH1Vec_sq_eq,
    ← pivotMap_eq_sobolevH1VecValueL unitBox3Config shearStateV,
    norm_pivotMap_shearStateV_sq, norm_sobolevGradL_shearStateV_sq]
  norm_num

private lemma shearCoord0W1p_partialDeriv (j : Fin 3) :
    (TauCeti.PDE.w1pPartialDerivL j shearCoord0W1p : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun _ ↦ if j = 0 then (1 : ℝ) else 0 := by
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j shearCoord0W1p,
    shearCoord0W1p_gradient_ae] with x hx1 hx2
  rw [hx1, hx2, EuclideanSpace.inner_single_right, one_mul, conj_trivial, PiLp.single_apply]

private lemma shearStateV_partialDeriv (i j : Fin 3) :
    (TauCeti.PDE.w1pPartialDerivL j
        ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) i) :
        EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun _ ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0 := by
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [shearStateV_0, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))))] with x hx
    rw [hx]; simp
  · rw [shearStateV_1]
    simpa using shearCoord0W1p_partialDeriv j
  · rw [shearStateV_2, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))))] with x hx
    rw [hx]; simp

private lemma norm_sobolevSymmStrainL_shearStateV_sq :
    ‖TauCeti.PDE.sobolevSymmStrainL
        (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω)‖ ^ 2 = 1 / 2 := by
  have heps : ∀ i j : Fin 3,
      ‖TauCeti.PDE.sobolevSymmStrainL
          (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) i j‖ ^ 2 =
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 4 : ℝ) else 0 := by
    intro i j
    rw [TauCeti.PDE.sobolevSymmStrainL_apply, inner_L2_self_eq]
    have hpt :
        ∀ᵐ x ∂volume.restrict (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (((1 / 2 : ℝ) •
            (TauCeti.PDE.w1pPartialDerivL j
                ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) i) +
              TauCeti.PDE.w1pPartialDerivL i
                ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) j))) x) ^ 2 =
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 4 : ℝ) else 0 := by
      have hae_sum := Lp.coeFn_add
        (TauCeti.PDE.w1pPartialDerivL j
          ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) i))
        (TauCeti.PDE.w1pPartialDerivL i
          ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) j))
      have hae_smul := Lp.coeFn_smul (1 / 2 : ℝ)
        (TauCeti.PDE.w1pPartialDerivL j
            ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) i) +
          TauCeti.PDE.w1pPartialDerivL i
            ((shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) j))
      filter_upwards [hae_smul, hae_sum, shearStateV_partialDeriv i j,
        shearStateV_partialDeriv j i] with x hsm hadd h1 h2
      rw [hsm, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, h1, h2]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [integral_congr_ae hpt, setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol : ((volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (unitBox3Config.Ω : Set (EuclideanSpace ℝ (Fin 3)))).toReal = 1 := by
      simpa [Measure.real_def] using setIntegral_unitBox3_one
    rw [hvol, one_mul]
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.norm_sq_eq_of_L2, heps, Fin.sum_univ_three]
  norm_num

private lemma sobolevDivL_shearStateV_eq_zero :
    TauCeti.PDE.sobolevDivL (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω) = 0 := by
  rw [TauCeti.PDE.sobolevDivL_apply, Fin.sum_univ_three]
  rw [shearStateV_0, shearStateV_1, shearStateV_2, map_zero, map_zero, zero_add, add_zero]
  exact Lp.eq_zero_iff_ae_eq_zero.mpr <|
    (shearCoord0W1p_partialDeriv 1).mono fun x hx ↦ by simp [hx]

private lemma isotropicC11_coercive (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) (hY : Yᵀ = Y) :
    2 * frobeniusNormSq Y ≤
      frobeniusInner ((isotropicStoredEnergyComponent unitBox3Config (μ := 1) (lam := 1)
        zero_le_one (by norm_num)).tensor x Y) Y := by
  simp only [isotropicStoredEnergyComponent_tensor, isotropicTensor_apply,
    frobeniusInner_add_left, frobeniusInner_smul_left, frobeniusInner_one_left,
    symPart3_eq_self_of_transpose_eq hY, ← frobeniusNormSq_def]
  nlinarith [sq_nonneg (Matrix.trace Y)]

private lemma elasticForm_isotropicC11_shearStateV :
    elasticForm unitBox3Config
      (isotropicStoredEnergyComponent unitBox3Config (μ := 1) (lam := 1)
        zero_le_one (by norm_num)) shearStateV shearStateV = 1 := by
  rw [elasticForm_isotropicStoredEnergyComponent_eq, TauCeti.PDE.isotropicElasticBilin_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sobolevSymmStrainL_shearStateV_sq, sobolevDivL_shearStateV_eq_zero, norm_zero]
  norm_num

private lemma lt_div_mul_of_eq {A α V C_P2 : ℝ}
    (hA : A = 1) (hα : α = 2) (hV : V = 4 / 3) (hCP : 0 < C_P2) (hCP2 : C_P2 < 8 / 3) :
    A < (α / C_P2) * V := by
  subst hA hα hV
  rw [div_mul_eq_mul_div, lt_div_iff₀ hCP]
  nlinarith

/-- **Erratum 1 counterexample (`main.tex:428, 1018, 1690-1700`)**: for isotropic linear elasticity
with `(\mu, \lambda) = (1, 1)` on `\Omega = (0, 1)^3` clamped at `x_0 = 0` (`unitBox3Config`),
Assumption 1 (`\eqref{eq:coercivity}`) holds on symmetric matrices with coercivity constant
`\alpha = 2`, yet the pure-shear displacement `shearStateV ∈ StateV unitBox3Config` has
`a(v, v) = 1`, `\|v\|_H^2 = 1/3`, `\|\nabla v\|_{L^2}^2 = 1`, and `\|v\|_V^2 = 4/3`. Hence
`\eqref{eq:garding}` fails (`1 + 2(1/3) = 5/3 < 8/3 = 2(4/3)`), and `a_{q_r} = \tilde{\kappa}/C_P^2`
fails for every Poincaré constant `C_P` with `C_P^2 < 8/3`. -/
theorem erratum_garding_and_poincare_shear_counterexample :
    let C := isotropicStoredEnergyComponent unitBox3Config (μ := 1) (lam := 1)
      zero_le_one (by norm_num)
    C.α = 2 ∧
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (Y : Matrix (Fin 3) (Fin 3) ℝ),
        Yᵀ = Y → 2 * frobeniusNormSq Y ≤ frobeniusInner (C.tensor x Y) Y) ∧
      elasticForm unitBox3Config C shearStateV shearStateV = 1 ∧
      ‖pivotMap unitBox3Config shearStateV‖ ^ 2 = 1 / 3 ∧
      ‖TauCeti.PDE.sobolevGradL
        (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω)‖ ^ 2 = 1 ∧
      ‖shearStateV‖ ^ 2 = 4 / 3 ∧
      elasticForm unitBox3Config C shearStateV shearStateV +
        C.α * ‖pivotMap unitBox3Config shearStateV‖ ^ 2 < C.α * ‖shearStateV‖ ^ 2 ∧
      ∀ C_P : ℝ, 0 < C_P → C_P ^ 2 < 8 / 3 →
        elasticForm unitBox3Config C shearStateV shearStateV <
          (C.α / C_P ^ 2) * ‖shearStateV‖ ^ 2 := by
  intro C
  have hα : C.α = 2 := by simp [C]
  have hcoerc : ∀ (x : EuclideanSpace ℝ (Fin 3)) (Y : Matrix (Fin 3) (Fin 3) ℝ),
      Yᵀ = Y → 2 * frobeniusNormSq Y ≤ frobeniusInner (C.tensor x Y) Y :=
    isotropicC11_coercive
  have ha : elasticForm unitBox3Config C shearStateV shearStateV = 1 :=
    elasticForm_isotropicC11_shearStateV
  have hH : ‖pivotMap unitBox3Config shearStateV‖ ^ 2 = 1 / 3 := norm_pivotMap_shearStateV_sq
  have hgrad : ‖TauCeti.PDE.sobolevGradL
      (shearStateV : TauCeti.PDE.SobolevH1Vec unitBox3Config.Ω)‖ ^ 2 = 1 :=
    norm_sobolevGradL_shearStateV_sq
  have hV : ‖shearStateV‖ ^ 2 = 4 / 3 := norm_shearStateV_sq
  refine ⟨hα, hcoerc, ha, hH, hgrad, hV, ?_, fun C_P hCP hCP2 ↦ ?_⟩
  · nlinarith [hα, ha, hH, hV]
  · exact lt_div_mul_of_eq ha hα hV (sq_pos_of_pos hCP) hCP2

end GardingCounterexample

/-! ### 2. Discrete Block-Step `\zeta (\Delta t)^2` Counterexample (Item 2) -/

section BlockStepCounterexample

/-- Scalar well-posed FOM witness with `\Delta t = 2`, `\zeta = 1`, `R = 1` for Item 2. -/
@[expose] def blockStepErrFOM : FOMData where
  N_Q := 1
  N_V := 1
  N_C := 1
  K := 1
  dt := 2
  ζ := 1
  ρ := 1
  M_Q := 1
  M_H := 1
  M_V := 1
  M_C := 1
  C_mat := 1
  A₀ := 1
  Ap _ := 0
  u₀ := 0
  v₀ := 0
  l_h _ _ := 1
  y_h_delta _ _ := 0

private lemma isWellPosedFOM_blockStepErrFOM : IsWellPosedFOM blockStepErrFOM := by
  rw [isWellPosedFOM_def]
  refine ⟨zero_lt_one, by norm_num [blockStepErrFOM],
    ⟨by norm_num [blockStepErrFOM], by norm_num [blockStepErrFOM]⟩,
    by norm_num [blockStepErrFOM],
    posDef_one_fin1, posDef_one_fin1, posDef_one_fin1, posDef_one_fin1,
    Matrix.isSymm_one, fun _ ↦ Matrix.isSymm_zero⟩

/-- **Erratum 2 counterexample (`main.tex:675, 731, 744, 752, 843`)**: on `blockStepErrFOM` with
`\Delta t = 2`, `\zeta = 1`, `\rho = 1`, `M_H = A_0 = 1`, `u_0 = \dot{u}_0 = 0`, and constant unit
load `R = 1`, the exact first displacement step `u^1` satisfies
`S_h(q, \zeta) u^1 = \zeta (\Delta t)^2 R = 4`, whereas the paper's stated forcing factor
`\zeta \Delta t R` evaluates to `2 ≠ 4`. -/
theorem erratum_blockStep_dtSq_counterexample :
    let q : Q_h blockStepErrFOM.N_Q := 0
    let k0 : Fin blockStepErrFOM.K := ⟨0, by decide⟩
    let i0 : Fin blockStepErrFOM.N_V := ⟨0, by decide⟩
    IsWellPosedFOM blockStepErrFOM ∧
      S_h blockStepErrFOM q.ofLp blockStepErrFOM.ζ *ᵥ fomPrimalU blockStepErrFOM q.ofLp k0.succ =
        S_h blockStepErrFOM q.ofLp (blockStepErrFOM.ζ - 1) *ᵥ
            fomPrimalU blockStepErrFOM q.ofLp k0.castSucc +
          (blockStepErrFOM.ρ * blockStepErrFOM.dt) • blockStepErrFOM.M_H *ᵥ
            fomPrimalV blockStepErrFOM q.ofLp k0.castSucc +
          (blockStepErrFOM.ζ * blockStepErrFOM.dt ^ 2) • fomPrimalForcing blockStepErrFOM k0 ∧
      (S_h blockStepErrFOM q.ofLp blockStepErrFOM.ζ *ᵥ
        fomPrimalU blockStepErrFOM q.ofLp k0.succ) i0 = 4 ∧
      (S_h blockStepErrFOM q.ofLp (blockStepErrFOM.ζ - 1) *ᵥ
          fomPrimalU blockStepErrFOM q.ofLp k0.castSucc +
        (blockStepErrFOM.ρ * blockStepErrFOM.dt) • blockStepErrFOM.M_H *ᵥ
          fomPrimalV blockStepErrFOM q.ofLp k0.castSucc +
        (blockStepErrFOM.ζ * blockStepErrFOM.dt) • fomPrimalForcing blockStepErrFOM k0)
        i0 = 2 ∧
      (S_h blockStepErrFOM q.ofLp blockStepErrFOM.ζ *ᵥ
          fomPrimalU blockStepErrFOM q.ofLp k0.succ) i0 ≠
        (S_h blockStepErrFOM q.ofLp (blockStepErrFOM.ζ - 1) *ᵥ
            fomPrimalU blockStepErrFOM q.ofLp k0.castSucc +
          (blockStepErrFOM.ρ * blockStepErrFOM.dt) • blockStepErrFOM.M_H *ᵥ
            fomPrimalV blockStepErrFOM q.ofLp k0.castSucc +
          (blockStepErrFOM.ζ * blockStepErrFOM.dt) • fomPrimalForcing blockStepErrFOM k0)
          i0 := by
  intro q k0 i0
  have hF : IsWellPosedFOM blockStepErrFOM := isWellPosedFOM_blockStepErrFOM
  have hq0 : q.ofLp = 0 := rfl
  have hAq : (A_h blockStepErrFOM q.ofLp).PosSemidef := by
    rw [hq0, A_h_zero]
    exact posDef_one_fin1.posSemidef
  have hS : IsUnit (S_h blockStepErrFOM q.ofLp blockStepErrFOM.ζ) :=
    (S_h_posDef zero_lt_one posDef_one_fin1 hAq (by simp [blockStepErrFOM])).isUnit
  have hode := isFOMPrimalODE_fomPrimal (F := blockStepErrFOM) (q := q)
    (by norm_num [blockStepErrFOM]) hS
  have hstep := (isPrimalODE_implies_u_step (by norm_num [blockStepErrFOM]) hode k0).2
  have hR0 : fomPrimalForcing blockStepErrFOM k0 i0 = 1 := by
    rw [fomPrimalForcing_def, show blockStepErrFOM.ζ = 1 from rfl, zetaStep_one]
    rfl
  have hcast : k0.castSucc = 0 := Fin.ext rfl
  have hu0 : fomPrimalU blockStepErrFOM q.ofLp k0.castSucc = 0 := by
    rw [hcast]; exact fomPrimalU_zero _ _
  have hv0 : fomPrimalV blockStepErrFOM q.ofLp k0.castSucc = 0 := by
    rw [hcast]; exact fomPrimalV_zero _ _
  have hlhs4 : (S_h blockStepErrFOM q.ofLp blockStepErrFOM.ζ *ᵥ
      fomPrimalU blockStepErrFOM q.ofLp k0.succ) i0 = 4 := by
    rw [hstep, hu0, hv0, mulVec_zero, mulVec_zero, smul_zero, add_zero, zero_add,
      Pi.smul_apply, smul_eq_mul, hR0,
      show blockStepErrFOM.ζ = 1 from rfl, show blockStepErrFOM.dt = 2 from rfl]
    norm_num
  have hrhs2 : (S_h blockStepErrFOM q.ofLp (blockStepErrFOM.ζ - 1) *ᵥ
        fomPrimalU blockStepErrFOM q.ofLp k0.castSucc +
      (blockStepErrFOM.ρ * blockStepErrFOM.dt) • blockStepErrFOM.M_H *ᵥ
        fomPrimalV blockStepErrFOM q.ofLp k0.castSucc +
      (blockStepErrFOM.ζ * blockStepErrFOM.dt) • fomPrimalForcing blockStepErrFOM k0)
      i0 = 2 := by
    rw [hu0, hv0, mulVec_zero, mulVec_zero, smul_zero, add_zero, zero_add,
      Pi.smul_apply, smul_eq_mul, hR0,
      show blockStepErrFOM.ζ = 1 from rfl, show blockStepErrFOM.dt = 2 from rfl]
    norm_num
  exact ⟨hF, hstep, hlhs4, hrhs2, by rw [hlhs4, hrhs2]; norm_num⟩

end BlockStepCounterexample

/-! ### 3. Discrete Gradient Terminal-Zero Counterexample (Item 3) -/

section DiscreteGradCounterexample

/-- One-step scalar well-posed FOM witness for Item 3. -/
@[expose] def discreteGradErrFOM : FOMData where
  N_Q := 1
  N_V := 1
  N_C := 1
  K := 1
  dt := 1
  ζ := 1
  ρ := 1
  M_Q := 1
  M_H := 1
  M_V := 1
  M_C := 1
  C_mat := 1
  A₀ := 1
  Ap _ := 1
  u₀ := 0
  v₀ := 0
  l_h _ _ := 1
  y_h_delta _ _ := 0

private lemma discreteGradErrFOM_NQ : discreteGradErrFOM.N_Q = 1 := rfl
private lemma discreteGradErrFOM_NV : discreteGradErrFOM.N_V = 1 := rfl
private lemma discreteGradErrFOM_NC : discreteGradErrFOM.N_C = 1 := rfl
private lemma discreteGradErrFOM_K : discreteGradErrFOM.K = 1 := rfl

private lemma discreteGradErrFOM_C_apply (x : Fin discreteGradErrFOM.N_V → ℝ) :
    (discreteGradErrFOM.C_mat *ᵥ x) (idx0 discreteGradErrFOM_NC) =
      x (idx0 discreteGradErrFOM_NV) := by
  change dotProduct (discreteGradErrFOM.C_mat (idx0 discreteGradErrFOM_NC)) x = _
  rw [dotProduct, sum_fin_one' _ discreteGradErrFOM_NV,
    show discreteGradErrFOM.C_mat (idx0 discreteGradErrFOM_NC) (idx0 discreteGradErrFOM_NV) = 1
      from rfl,
    one_mul]

private lemma discreteGradErrFOM_CT_apply (y : Fin discreteGradErrFOM.N_C → ℝ) :
    (discreteGradErrFOM.C_matᵀ *ᵥ y) (idx0 discreteGradErrFOM_NV) =
      y (idx0 discreteGradErrFOM_NC) := by
  change dotProduct (discreteGradErrFOM.C_matᵀ (idx0 discreteGradErrFOM_NV)) y = _
  rw [dotProduct, sum_fin_one' _ discreteGradErrFOM_NC, Matrix.transpose_apply,
    show discreteGradErrFOM.C_mat (idx0 discreteGradErrFOM_NC) (idx0 discreteGradErrFOM_NV) = 1
      from rfl,
    one_mul]

private lemma isWellPosedFOM_discreteGradErrFOM : IsWellPosedFOM discreteGradErrFOM := by
  rw [isWellPosedFOM_def]
  refine ⟨zero_lt_one, zero_lt_one,
    ⟨by norm_num [discreteGradErrFOM], by norm_num [discreteGradErrFOM]⟩,
    zero_lt_one, posDef_one_fin1, posDef_one_fin1, posDef_one_fin1, posDef_one_fin1,
    Matrix.isSymm_one, fun _ ↦ Matrix.isSymm_one⟩

/-- **Erratum 3 counterexample (`main.tex:719, 734-738, 784, 880, 932`)**: on `discreteGradErrFOM`
(`K = 1`, `\Delta t = 1`, `\zeta = 1`, `\rho = 1`, `A_0 = A_1 = M_* = C = 1`), the terminal
condition `p_h^K = 0` makes the paper's `k = 1, ..., K` sum
`\Delta t \sum_{k=1}^K M_Q^{-1} B_h(u_h^k)^\top p_h^k` vanish identically, whereas the true
derivative `D J_h(0)[1] = -1/8 ≠ 0` and `(\nabla J_h(0))_0 = -1/8 ≠ 0`. -/
theorem erratum_discreteGrad_terminal_zero_counterexample :
    let q₀ : Q_h discreteGradErrFOM.N_Q := 0
    let j0 : Fin discreteGradErrFOM.N_Q := ⟨0, by decide⟩
    let paperGrad : Q_h discreteGradErrFOM.N_Q :=
      WithLp.toLp 2 (discreteGradErrFOM.dt • ∑ k : Fin discreteGradErrFOM.K,
        (discreteGradErrFOM.M_Q⁻¹ *ᵥ (Matrix.of (fun (i : Fin discreteGradErrFOM.N_V)
            (j : Fin discreteGradErrFOM.N_Q) ↦
          (discreteGradErrFOM.Ap j *ᵥ fomPrimalU discreteGradErrFOM q₀.ofLp k.succ) i))ᵀ *ᵥ
            fomAdjointP discreteGradErrFOM q₀ k.succ))
    IsWellPosedFOM discreteGradErrFOM ∧
      paperGrad = 0 ∧
      (fderiv ℝ (fomJ discreteGradErrFOM) q₀)
        (WithLp.toLp 2 (fun _ : Fin discreteGradErrFOM.N_Q ↦ (1 : ℝ))) = -(1 / 8 : ℝ) ∧
      fomGradJ discreteGradErrFOM q₀ j0 = -(1 / 8 : ℝ) ∧
      paperGrad ≠ fomGradJ discreteGradErrFOM q₀ := by
  intro q₀ j0 paperGrad
  have hF := isWellPosedFOM_discreteGradErrFOM
  have hq0 : q₀.ofLp = 0 := rfl
  have hAq : (A_h discreteGradErrFOM q₀.ofLp).PosSemidef := by
    rw [hq0, A_h_zero]
    exact posDef_one_fin1.posSemidef
  have hS : IsUnit (S_h discreteGradErrFOM q₀.ofLp discreteGradErrFOM.ζ) :=
    (S_h_posDef zero_lt_one posDef_one_fin1 hAq (by simp [discreteGradErrFOM])).isUnit
  have hpaper : paperGrad = 0 := by
    have hsum0 : (∑ k : Fin discreteGradErrFOM.K,
        (discreteGradErrFOM.M_Q⁻¹ *ᵥ (Matrix.of (fun (i : Fin discreteGradErrFOM.N_V)
            (j : Fin discreteGradErrFOM.N_Q) ↦
          (discreteGradErrFOM.Ap j *ᵥ fomPrimalU discreteGradErrFOM q₀.ofLp k.succ) i))ᵀ *ᵥ
            fomAdjointP discreteGradErrFOM q₀ k.succ)) = 0 := by
      rw [sum_fin_one' _ discreteGradErrFOM_K, idx0_succ discreteGradErrFOM_K,
        one_eq_fin_last discreteGradErrFOM_K, fomAdjointP_last, mulVec_zero, mulVec_zero]
    dsimp only [paperGrad]
    rw [hsum0, smul_zero]
    rfl
  have hode := isFOMPrimalODE_fomPrimal (F := discreteGradErrFOM) (q := q₀) one_ne_zero hS
  have hu1 : fomPrimalU discreteGradErrFOM q₀.ofLp 1 (idx0 discreteGradErrFOM_NV) = 1 / 2 := by
    obtain ⟨h1, h2⟩ := hode.2.2 (idx0 discreteGradErrFOM_K)
    have hu0 : fomPrimalU discreteGradErrFOM q₀.ofLp 0 = 0 := fomPrimalU_zero _ _
    have hv0 : fomPrimalV discreteGradErrFOM q₀.ofLp 0 = 0 := fomPrimalV_zero _ _
    rw [idx0_castSucc discreteGradErrFOM_K, idx0_succ discreteGradErrFOM_K, hu0, hv0, hq0]
      at h1 h2
    rw [A_h_zero] at h1
    have h1' := congr_fun h1 (idx0 discreteGradErrFOM_NV)
    have h2' := congr_fun h2 (idx0 discreteGradErrFOM_NV)
    rw [fomPrimalForcing_def] at h1'
    rw [show discreteGradErrFOM.ζ = 1 from rfl] at h1' h2'
    rw [zetaStep_one, zetaStep_one] at h1'
    rw [zetaStep_one] at h2'
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show discreteGradErrFOM.M_H = 1 from rfl, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_zero,
      show discreteGradErrFOM.A₀ = 1 from rfl, one_mulVec, show discreteGradErrFOM.ρ = 1 from rfl,
      show discreteGradErrFOM.dt = 1 from rfl,
      show discreteGradErrFOM.l_h (idx0 discreteGradErrFOM_K).succ (idx0 discreteGradErrFOM_NV) =
        1 from rfl] at h1'
    rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, sub_zero,
      show discreteGradErrFOM.dt = 1 from rfl] at h2'
    rw [hq0]
    linarith
  have hadj := isAdjointODE_fomAdjoint (F := discreteGradErrFOM) one_ne_zero Matrix.isSymm_one hS
  have hp0 : fomAdjointP discreteGradErrFOM q₀ 0 (idx0 discreteGradErrFOM_NV) = 1 / 4 := by
    obtain ⟨h1, h2⟩ := hadj.2.2 (idx0 discreteGradErrFOM_K)
    have hp1 : fomAdjointP discreteGradErrFOM q₀ 1 = 0 := by
      rw [one_eq_fin_last discreteGradErrFOM_K]; exact fomAdjointP_last discreteGradErrFOM q₀
    have hw1 : fomAdjointW discreteGradErrFOM q₀ 1 = 0 := by
      rw [one_eq_fin_last discreteGradErrFOM_K]; exact fomAdjointW_last discreteGradErrFOM q₀
    have hg : adjointEndpointForcing discreteGradErrFOM.ζ
        (fomMisfitAdjointVec discreteGradErrFOM q₀) (idx0 discreteGradErrFOM_K)
          (idx0 discreteGradErrFOM_NV) = 1 / 2 := by
      let du : Fin (discreteGradErrFOM.K + 1) → (Fin discreteGradErrFOM.N_V → ℝ) :=
        fun j ↦ if j = 0 then 0 else fun _ ↦ 1
      have hdu0 : du 0 = 0 := rfl
      have hdu1 : du 1 = fun _ ↦ 1 := by
        have h10 : (idx0 discreteGradErrFOM_K).succ ≠ 0 := Fin.succ_ne_zero _
        rw [idx0_succ discreteGradErrFOM_K] at h10
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h)
      have hst := sum_zetaStep_adjointEndpointForcing (dt := discreteGradErrFOM.dt)
        (ζ := discreteGradErrFOM.ζ) one_ne_zero (fomMisfitAdjointVec discreteGradErrFOM q₀) hdu0
      rw [sum_fin_one' _ discreteGradErrFOM_K, sum_fin_one' _ discreteGradErrFOM_K,
        idx0_castSucc discreteGradErrFOM_K, idx0_succ discreteGradErrFOM_K, hdu0, hdu1,
        show discreteGradErrFOM.ζ = 1 from rfl, zetaStep_one,
        show discreteGradErrFOM.dt = 1 from rfl, one_mul, one_mul,
        dotProduct, dotProduct, sum_fin_one' _ discreteGradErrFOM_NV,
        sum_fin_one' _ discreteGradErrFOM_NV, one_mul, one_mul] at hst
      rw [show discreteGradErrFOM.ζ = 1 from rfl, hst, fomMisfitAdjointVec_def,
        discreteGradErrFOM_CT_apply, show discreteGradErrFOM.M_C = 1 from rfl, one_mulVec,
        fomMisfit_def, Pi.sub_apply, discreteGradErrFOM_C_apply,
        show discreteGradErrFOM.y_h_delta 1 (idx0 discreteGradErrFOM_NC) = 0 from rfl,
        sub_zero, hu1]
    rw [idx0_castSucc discreteGradErrFOM_K, idx0_succ discreteGradErrFOM_K, hp1, hw1] at h1 h2
    rw [hq0, A_h_zero] at h1
    have h1' := congr_fun h1 (idx0 discreteGradErrFOM_NV)
    have h2' := congr_fun h2 (idx0 discreteGradErrFOM_NV)
    rw [show discreteGradErrFOM.ζ = 1 from rfl, zetaStep_one] at h1' h2'
    rw [show discreteGradErrFOM.ζ = 1 from rfl] at hg
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show discreteGradErrFOM.M_H = 1 from rfl, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_zero,
      show discreteGradErrFOM.A₀ = 1 from rfl, Matrix.transpose_one,
      one_mulVec, show discreteGradErrFOM.ρ = 1 from rfl, show discreteGradErrFOM.dt = 1 from rfl,
      hg] at h1'
    rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, sub_zero,
      show discreteGradErrFOM.dt = 1 from rfl] at h2'
    linarith
  have hj0 : j0 = idx0 discreteGradErrFOM_NQ := eq_idx0 discreteGradErrFOM_NQ j0
  have hgrad0 : fomGradJ discreteGradErrFOM q₀ j0 = -(1 / 8 : ℝ) := by
    rw [hj0, fomGradJ_def,
      show (WithLp.toLp 2 (discreteGradErrFOM.M_Q⁻¹ *ᵥ fomGradJEuclid discreteGradErrFOM q₀)).ofLp =
        discreteGradErrFOM.M_Q⁻¹ *ᵥ fomGradJEuclid discreteGradErrFOM q₀ from rfl,
      show discreteGradErrFOM.M_Q = 1 from rfl, inv_one_of_eq_one discreteGradErrFOM_NQ,
      one_mulVec, fomGradJEuclid_def, sum_fin_one' _ discreteGradErrFOM_K,
      idx0_castSucc discreteGradErrFOM_K, idx0_succ discreteGradErrFOM_K,
      show discreteGradErrFOM.ζ = 1 from rfl, zetaStep_one, zetaStep_one,
      show discreteGradErrFOM.dt = 1 from rfl, one_mul,
      show discreteGradErrFOM.Ap (idx0 discreteGradErrFOM_NQ) = 1 from rfl, one_mulVec,
      dotProduct, sum_fin_one' _ discreteGradErrFOM_NV, hp0, hu1]
    norm_num
  have hfderiv : (fderiv ℝ (fomJ discreteGradErrFOM) q₀)
      (WithLp.toLp 2 (fun _ : Fin discreteGradErrFOM.N_Q ↦ (1 : ℝ))) = -(1 / 8 : ℝ) := by
    rw [← mInner_fomGradJ_eq_fderiv one_ne_zero one_ne_zero posDef_one_fin1 Matrix.isSymm_one
      Matrix.isSymm_one hS, mInner_def,
      show (WithLp.toLp 2 (fun _ : Fin discreteGradErrFOM.N_Q ↦ (1 : ℝ))).ofLp =
        fun _ ↦ (1 : ℝ) from rfl,
      show discreteGradErrFOM.M_Q = 1 from rfl, one_mulVec, dotProduct,
      sum_fin_one' _ discreteGradErrFOM_NQ, ← hj0, hgrad0, mul_one]
  refine ⟨hF, hpaper, hfderiv, hgrad0, fun heq ↦ ?_⟩
  have h0 := congrArg (fun q : Q_h discreteGradErrFOM.N_Q ↦ q j0) heq
  rw [hpaper, PiLp.zero_apply, hgrad0] at h0
  norm_num at h0

end DiscreteGradCounterexample

/-! ### 4. A Posteriori Error Estimator `\rho`, Initial Error & `\sqrt{\Delta t / \rho}` (Item 4) -/

section ErrorEstCounterexample

/-- Well-posed 2D-state FOM witness (`N_V = 2, N_C = 2`) with `\rho = 1/16`, `\Delta t = 4`,
`A_0 = (1/256) I_2`, and forcing supported on coordinate `1` for Item 4. -/
@[expose] def errEstRhoFOM : FOMData where
  N_Q := 1
  N_V := 2
  N_C := 2
  K := 1
  dt := 4
  ζ := 1
  ρ := 1 / 16
  M_Q := 1
  M_H := 1
  M_V := 1
  M_C := 1
  C_mat := 1
  A₀ := (1 / 256 : ℝ) • 1
  Ap _ := 0
  u₀ := 0
  v₀ := 0
  l_h _ i := if i.1 = 1 then 1 else 0
  y_h_delta _ _ := 0

/-- Non-degenerate rank-one orthonormal reduced basis (`n_V = 1, n_Q = 1`, `\Psi_V = [1, 0]^\top`)
for a 2D-state FOM. -/
@[expose] def errEstRankOneRB (F : FOMData) : RBData F where
  n_Q := 1
  n_V := 1
  Ψ_Q := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  Ψ_V := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  u0_r := 0
  v0_r := 0

/-- Unforced 2D-state FOM witness (`N_V = 2, N_C = 2`) with nonzero initial displacement
`u_h^0 = (0, 1)^\top` supported on coordinate `1` for Item 4. -/
@[expose] def errEstInitFOM : FOMData where
  N_Q := 1
  N_V := 2
  N_C := 2
  K := 1
  dt := 1
  ζ := 1
  ρ := 1
  M_Q := 1
  M_H := 1
  M_V := 1
  M_C := 1
  C_mat := 1
  A₀ := 1
  Ap _ := 0
  u₀ i := if i.1 = 1 then 1 else 0
  v₀ := 0
  l_h _ _ := 0
  y_h_delta _ _ := 0

private lemma errEstRhoFOM_NV : errEstRhoFOM.N_V = 2 := rfl
private lemma errEstRhoFOM_K : errEstRhoFOM.K = 1 := rfl
private lemma errEstInitFOM_NV : errEstInitFOM.N_V = 2 := rfl
private lemma errEstInitFOM_K : errEstInitFOM.K = 1 := rfl

private lemma sum_fin_two' {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) (hn : n = 2) :
    (∑ k : Fin n, f k) = f ⟨0, hn ▸ by decide⟩ + f ⟨1, hn ▸ by decide⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma eq_zero_or_one_of_eq_one {K : ℕ} (hK : K = 1) (k : Fin (K + 1)) :
    k = 0 ∨ k = 1 := by
  subst hK; fin_cases k <;> simp

private lemma isWellPosedFOM_errEstRhoFOM : IsWellPosedFOM errEstRhoFOM := by
  rw [isWellPosedFOM_def]
  refine ⟨zero_lt_one, by norm_num [errEstRhoFOM],
    ⟨by norm_num [errEstRhoFOM], by norm_num [errEstRhoFOM]⟩,
    by norm_num [errEstRhoFOM], posDef_one_fin 1, posDef_one_fin 2, posDef_one_fin 2,
    posDef_one_fin 2, by simp [errEstRhoFOM, IsSymm], fun _ ↦ Matrix.isSymm_zero⟩

private lemma isWellPosedFOM_errEstInitFOM : IsWellPosedFOM errEstInitFOM := by
  rw [isWellPosedFOM_def]
  refine ⟨zero_lt_one, zero_lt_one,
    ⟨by norm_num [errEstInitFOM], by norm_num [errEstInitFOM]⟩,
    zero_lt_one, posDef_one_fin 1, posDef_one_fin 2, posDef_one_fin 2, posDef_one_fin 2,
    Matrix.isSymm_one, fun _ ↦ Matrix.isSymm_zero⟩

private lemma isOrthonormalRB_rankOne {F : FOMData} (hNQ : F.N_Q = 1) (hNV : F.N_V = 2)
    (hMQ : F.M_Q = 1) (hMV : F.M_V = 1) :
    IsOrthonormalRB F (errEstRankOneRB F) := by
  rw [isOrthonormalRB_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    have hnV : (errEstRankOneRB F).n_V = 1 := rfl
    rw [eq_idx0 hnV i, eq_idx0 hnV j]
    change (∑ k : Fin F.N_V,
      (∑ m : Fin F.N_V, (errEstRankOneRB F).Ψ_V m (idx0 hnV) * F.M_V m k) *
        (errEstRankOneRB F).Ψ_V k (idx0 hnV)) = 1
    rw [hMV, sum_fin_two' _ hNV, sum_fin_two' _ hNV, sum_fin_two' _ hNV]
    have hne01 : (⟨0, hNV ▸ by decide⟩ : Fin F.N_V) ≠ ⟨1, hNV ▸ by decide⟩ :=
      fun h ↦ zero_ne_one (congrArg Fin.val h)
    simp [errEstRankOneRB, hne01, hne01.symm]
  · ext i j
    have hnQ : (errEstRankOneRB F).n_Q = 1 := rfl
    rw [eq_idx0 hnQ i, eq_idx0 hnQ j]
    change (∑ k : Fin F.N_Q,
      (∑ m : Fin F.N_Q, (errEstRankOneRB F).Ψ_Q m (idx0 hnQ) * F.M_Q m k) *
        (errEstRankOneRB F).Ψ_Q k (idx0 hnQ)) = 1
    rw [sum_fin_one' _ hNQ, sum_fin_one' _ hNQ, hMQ]
    have hQ0 : (errEstRankOneRB F).Ψ_Q (idx0 hNQ) (idx0 hnQ) = 1 := by
      simp [errEstRankOneRB, idx0]
    simp [hQ0]

private lemma romLifted_zero_of_rankOne {F : FOMData} (hK : F.K = 1) (hNV : F.N_V = 2)
    (hl0 : ∀ k : Fin (F.K + 1), F.l_h k ⟨0, hNV ▸ by decide⟩ = 0)
    (q_r : Q_h (errEstRankOneRB F).n_Q) :
    romLiftedU F (errEstRankOneRB F) q_r = 0 ∧
      romLiftedV F (errEstRankOneRB F) q_r = 0 := by
  let R := errEstRankOneRB F
  have hf0 : fomPrimalForcing (romAsFOM F R) (idx0 hK) = 0 := by
    rw [fomPrimalForcing_romAsFOM]
    ext i
    rw [Matrix.mulVec, dotProduct, sum_fin_two' _ hNV]
    have hΨ0 : R.Ψ_Vᵀ i ⟨0, hNV ▸ by decide⟩ = 1 := rfl
    have hΨ1 : R.Ψ_Vᵀ i ⟨1, hNV ▸ by decide⟩ = 0 := rfl
    rw [hΨ0, hΨ1, zero_mul, add_zero, one_mul, fomPrimalForcing_def, zetaStep_def]
    simp [hl0]
  have hU0 : romPrimalU F R q_r.ofLp 0 = 0 := romPrimalU_zero F R q_r.ofLp
  have hV0 : romPrimalV F R q_r.ofLp 0 = 0 := romPrimalV_zero F R q_r.ofLp
  have hV1 : romPrimalV F R q_r.ofLp 1 = 0 := by
    rw [← idx0_succ hK, romPrimalV_def, fomPrimalV_succ, idx0_castSucc hK,
      ← romPrimalV_def, ← romPrimalU_def, hV0, hU0, hf0]
    simp
  have hU1 : romPrimalU F R q_r.ofLp 1 = 0 := by
    rw [← idx0_succ hK, romPrimalU_def, fomPrimalU_succ, idx0_castSucc hK,
      ← romPrimalU_def, ← romPrimalV_def, hU0, hV0, idx0_succ hK, hV1]
    simp [zetaStep_self]
  have hU : ∀ k, romPrimalU F R q_r.ofLp k = 0 := fun k ↦ by
    rcases eq_zero_or_one_of_eq_one hK k with rfl | rfl <;> assumption
  have hV : ∀ k, romPrimalV F R q_r.ofLp k = 0 := fun k ↦ by
    rcases eq_zero_or_one_of_eq_one hK k with rfl | rfl <;> assumption
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · rw [romLiftedU_def, hU k, liftV_def, mulVec_zero]; rfl
  · rw [romLiftedV_def, hV k, liftV_def, mulVec_zero]; rfl

/-- **Erratum 4 counterexample (`main.tex:968-1014, 1528, 1644`)**:
1. On the 2D-state FOM `errEstRhoFOM` (`N_V = 2`, `\rho = 1/16`, `\Delta t = 4`,
   `A_0 = (1/256) I_2`, forcing `l = (0, 1)^\top`) with the non-degenerate rank-one orthonormal
   reduced basis `R = errEstRankOneRB errEstRhoFOM` (`n_V = 1 < 2 = N_V`, `\Psi_V = [1, 0]^\top`,
   exact initial reproduction `u_r^0 = u_h^0 = 0`), we have `\Delta^{\mathrm{pr}}(q_r) = 8`,
   whereas both the true `\rho`-weighted energy error `\sqrt{128} > 8` and the unweighted energy
   error `\sqrt{1088} > 8` exceed `\Delta^{\mathrm{pr}}(q_r)`, and
   `\tilde{\Delta}^{\mathrm{pr}}(q_r) = 16 > 8 = \Delta^{\mathrm{pr}}(q_r)`.
2. On the 2D-state FOM `errEstInitFOM` (`N_V = 2`) with `R_0 = errEstRankOneRB errEstInitFOM`
   (`n_V = 1 < 2 = N_V`) and nonzero initial error (`u_h^0 = (0, 1)^\top`, `u_r^0 = 0`, `l = 0`),
   `\Delta^{\mathrm{pr}}(q_r) = 0` while the true energy error is strictly positive. -/
theorem erratum_errorEst_rho_init_dt_counterexample :
    (let R := errEstRankOneRB errEstRhoFOM
    let q_r : Q_h R.n_Q := 0
    IsWellPosedFOM errEstRhoFOM ∧ IsOrthonormalRB errEstRhoFOM R ∧
      R.n_V = 1 ∧ 0 < R.n_V ∧ R.n_V < errEstRhoFOM.N_V ∧
      R.liftV R.u0_r = errEstRhoFOM.u₀ ∧ R.liftV R.v0_r = errEstRhoFOM.v₀ ∧
      stateErrorEst errEstRhoFOM R q_r = 8 ∧
      Real.sqrt (∑ k : Fin errEstRhoFOM.K, energyNormSq errEstRhoFOM (R.liftQ q_r).ofLp
        (primalErrorU errEstRhoFOM R q_r k.succ)
        (primalErrorV errEstRhoFOM R q_r k.succ)) = Real.sqrt 128 ∧
      stateErrorEst errEstRhoFOM R q_r <
        Real.sqrt (∑ k : Fin errEstRhoFOM.K, energyNormSq errEstRhoFOM (R.liftQ q_r).ofLp
          (primalErrorU errEstRhoFOM R q_r k.succ)
          (primalErrorV errEstRhoFOM R q_r k.succ)) ∧
      stateErrorEst errEstRhoFOM R q_r <
        Real.sqrt (∑ k : Fin errEstRhoFOM.K,
          (mNormSq errEstRhoFOM.M_H (primalErrorV errEstRhoFOM R q_r k.succ) +
            mNormSq (A_h errEstRhoFOM (R.liftQ q_r).ofLp)
              (primalErrorU errEstRhoFOM R q_r k.succ))) ∧
      tildeStateErrorEst errEstRhoFOM R q_r = 16 ∧
      stateErrorEst errEstRhoFOM R q_r < tildeStateErrorEst errEstRhoFOM R q_r) ∧
    (let R₀ := errEstRankOneRB errEstInitFOM
    let q_r0 : Q_h R₀.n_Q := 0
    IsWellPosedFOM errEstInitFOM ∧ IsOrthonormalRB errEstInitFOM R₀ ∧
      R₀.n_V = 1 ∧ 0 < R₀.n_V ∧ R₀.n_V < errEstInitFOM.N_V ∧
      stateErrorEst errEstInitFOM R₀ q_r0 = 0 ∧
      0 < Real.sqrt (∑ k : Fin errEstInitFOM.K, energyNormSq errEstInitFOM (R₀.liftQ q_r0).ofLp
        (primalErrorU errEstInitFOM R₀ q_r0 k.succ)
        (primalErrorV errEstInitFOM R₀ q_r0 k.succ))) := by
  refine ⟨?_, ?_⟩
  · intro R q_r
    have hF := isWellPosedFOM_errEstRhoFOM
    have hR : IsOrthonormalRB errEstRhoFOM R := isOrthonormalRB_rankOne rfl rfl rfl rfl
    have hu0 : R.liftV R.u0_r = errEstRhoFOM.u₀ := by
      ext i; simp [liftV_def, R, errEstRankOneRB, errEstRhoFOM]
    have hv0 : R.liftV R.v0_r = errEstRhoFOM.v₀ := by
      ext i; simp [liftV_def, R, errEstRankOneRB, errEstRhoFOM]
    have hql : (R.liftQ q_r).ofLp = 0 := by
      rw [ofLp_liftQ]; ext i; simp [q_r]
    have hAq : (A_h errEstRhoFOM (R.liftQ q_r).ofLp).PosSemidef := by
      rw [hql, A_h_zero, show errEstRhoFOM.A₀ = (1 / 256 : ℝ) • 1 from rfl]
      exact posSemidef_smul_nonneg (posDef_one_fin 2).posSemidef (by norm_num)
    have hS : IsUnit (S_h errEstRhoFOM (R.liftQ q_r).ofLp errEstRhoFOM.ζ) :=
      (S_h_posDef (by norm_num [errEstRhoFOM]) (posDef_one_fin 2) hAq
        (by simp [errEstRhoFOM])).isUnit
    obtain ⟨hromU, hromV⟩ := romLifted_zero_of_rankOne errEstRhoFOM_K errEstRhoFOM_NV
      (fun _ ↦ by simp [errEstRhoFOM]) q_r
    have hres0 : romPrimalResidual errEstRhoFOM R q_r (idx0 errEstRhoFOM_K) =
        fun i ↦ if i.1 = 1 then 1 else 0 := by
      ext i
      rw [romPrimalResidual_def, primalResidual_def, hromU, hromV]
      simp only [Pi.zero_apply, sub_self, mulVec_zero, smul_zero, sub_zero, zetaStep_self]
      rw [show errEstRhoFOM.ζ = 1 from rfl, zetaStep_one]
      rfl
    have hres_all : ∀ k : Fin errEstRhoFOM.K,
        romPrimalResidual errEstRhoFOM R q_r k = fun i ↦ if i.1 = 1 then 1 else 0 := fun k ↦ by
      rw [eq_idx0 errEstRhoFOM_K k]; exact hres0
    have hfilt : Finset.univ.filter (· ≤ idx0 errEstRhoFOM_K) = {idx0 errEstRhoFOM_K} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ eq_idx0 errEstRhoFOM_K j, fun hj ↦ by rw [hj]⟩
    have hdelta : stateErrorEst errEstRhoFOM R q_r = 8 := by
      rw [stateErrorEst_def, sum_fin_one' _ errEstRhoFOM_K, hfilt, Finset.sum_singleton,
        hres_all _, dualNormHh_def, mNormSq_def, mInner_def, show errEstRhoFOM.M_H = 1 from rfl,
        inv_one_fin errEstRhoFOM.N_V, one_mulVec, dotProduct,
        sum_fin_two' _ errEstRhoFOM_NV, show errEstRhoFOM.dt = 4 from rfl]
      norm_num [Real.sqrt_one]
      rw [show (16 : ℝ) = 4 ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hode := isFOMPrimalODE_fomPrimal (F := errEstRhoFOM) (q := R.liftQ q_r)
      (by norm_num [errEstRhoFOM]) hS
    have huv : (fomPrimalU errEstRhoFOM 0 1 ⟨0, by decide⟩ = 0 ∧
          fomPrimalV errEstRhoFOM 0 1 ⟨0, by decide⟩ = 0) ∧
        (fomPrimalU errEstRhoFOM 0 1 ⟨1, by decide⟩ = 128 ∧
          fomPrimalV errEstRhoFOM 0 1 ⟨1, by decide⟩ = 32) := by
      obtain ⟨h1, h2⟩ := hode.2.2 (idx0 errEstRhoFOM_K)
      have hu0_eq : fomPrimalU errEstRhoFOM (R.liftQ q_r).ofLp 0 = 0 := fomPrimalU_zero _ _
      have hv0_eq : fomPrimalV errEstRhoFOM (R.liftQ q_r).ofLp 0 = 0 := fomPrimalV_zero _ _
      rw [idx0_castSucc errEstRhoFOM_K, idx0_succ errEstRhoFOM_K, hu0_eq, hv0_eq, hql] at h1 h2
      rw [A_h_zero] at h1
      have hcoord (i : Fin errEstRhoFOM.N_V) :
          (1 / 16 : ℝ) * ((1 / 4 : ℝ) * fomPrimalV errEstRhoFOM 0 1 i) +
            (1 / 256 : ℝ) * fomPrimalU errEstRhoFOM 0 1 i = (if i.1 = 1 then 1 else 0) ∧
          (1 / 4 : ℝ) * fomPrimalU errEstRhoFOM 0 1 i = fomPrimalV errEstRhoFOM 0 1 i := by
        have h1' := congr_fun h1 i
        have h2' := congr_fun h2 i
        rw [fomPrimalForcing_def] at h1'
        rw [show errEstRhoFOM.ζ = 1 from rfl] at h1' h2'
        rw [zetaStep_one, zetaStep_one] at h1'
        rw [zetaStep_one] at h2'
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          show errEstRhoFOM.M_H = 1 from rfl, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_zero,
          show errEstRhoFOM.A₀ = (1 / 256 : ℝ) • 1 from rfl, smul_mulVec, one_mulVec,
          Pi.smul_apply, smul_eq_mul, show errEstRhoFOM.ρ = 1 / 16 from rfl,
          show errEstRhoFOM.dt = 4 from rfl] at h1'
        rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, sub_zero,
          show errEstRhoFOM.dt = 4 from rfl] at h2'
        exact ⟨by
          change _ = (if i.1 = 1 then (1 : ℝ) else 0) at h1'
          linarith, h2'⟩
      have hc0 := hcoord ⟨0, by decide⟩
      have hc1 := hcoord ⟨1, by decide⟩
      simp only [zero_ne_one, ↓reduceIte] at hc0
      simp only [↓reduceIte] at hc1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hesq : ∑ k : Fin errEstRhoFOM.K, energyNormSq errEstRhoFOM (R.liftQ q_r).ofLp
        (primalErrorU errEstRhoFOM R q_r k.succ)
        (primalErrorV errEstRhoFOM R q_r k.succ) = 128 := by
      rw [sum_fin_one' _ errEstRhoFOM_K, idx0_succ errEstRhoFOM_K, energyNormSq_def,
        primalErrorU_def, primalErrorV_def, hromU, hromV, hql, A_h_zero,
        Pi.zero_apply, sub_zero, sub_zero, mNormSq_def, mInner_def,
        mNormSq_def, mInner_def, show errEstRhoFOM.M_H = 1 from rfl, one_mulVec,
        show errEstRhoFOM.A₀ = (1 / 256 : ℝ) • 1 from rfl, smul_mulVec, one_mulVec,
        dotProduct, dotProduct, sum_fin_two' _ errEstRhoFOM_NV, sum_fin_two' _ errEstRhoFOM_NV,
        show errEstRhoFOM.ρ = 1 / 16 from rfl, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, huv.1.1, huv.1.2, huv.2.1, huv.2.2]
      norm_num
    have huns : ∑ k : Fin errEstRhoFOM.K,
        (mNormSq errEstRhoFOM.M_H (primalErrorV errEstRhoFOM R q_r k.succ) +
          mNormSq (A_h errEstRhoFOM (R.liftQ q_r).ofLp)
            (primalErrorU errEstRhoFOM R q_r k.succ)) = 1088 := by
      rw [sum_fin_one' _ errEstRhoFOM_K, idx0_succ errEstRhoFOM_K, primalErrorU_def,
        primalErrorV_def, hromU, hromV, hql, A_h_zero,
        Pi.zero_apply, sub_zero, sub_zero, mNormSq_def, mInner_def, mNormSq_def,
        mInner_def, show errEstRhoFOM.M_H = 1 from rfl, one_mulVec,
        show errEstRhoFOM.A₀ = (1 / 256 : ℝ) • 1 from rfl, smul_mulVec, one_mulVec, dotProduct,
        dotProduct, sum_fin_two' _ errEstRhoFOM_NV, sum_fin_two' _ errEstRhoFOM_NV,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        huv.1.1, huv.1.2, huv.2.1, huv.2.2]
      norm_num
    have htilde : tildeStateErrorEst errEstRhoFOM R q_r = 16 := by
      rw [tildeStateErrorEst_def, sum_fin_one' _ errEstRhoFOM_K, idx0_succ errEstRhoFOM_K,
        primalErrorU_def, hromU, hql, A_h_zero, Pi.zero_apply, sub_zero,
        mNormSq_def, mInner_def, show errEstRhoFOM.A₀ = (1 / 256 : ℝ) • 1 from rfl, smul_mulVec,
        one_mulVec, dotProduct, sum_fin_two' _ errEstRhoFOM_NV, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, huv.1.1, huv.2.1, show errEstRhoFOM.dt = 4 from rfl]
      norm_num
      rw [show (256 : ℝ) = 16 ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq_eq : Real.sqrt (∑ k : Fin errEstRhoFOM.K, energyNormSq errEstRhoFOM (R.liftQ q_r).ofLp
        (primalErrorU errEstRhoFOM R q_r k.succ)
        (primalErrorV errEstRhoFOM R q_r k.succ)) = Real.sqrt 128 := by
      rw [hesq]
    refine ⟨hF, hR, rfl, zero_lt_one, Nat.one_lt_two, hu0, hv0, hdelta, hsq_eq, ?_, ?_, htilde, ?_⟩
    · rw [hdelta, hsq_eq, Real.lt_sqrt (by norm_num)]; norm_num
    · rw [hdelta, huns, Real.lt_sqrt (by norm_num)]; norm_num
    · rw [hdelta, htilde]; norm_num
  · intro R₀ q_r0
    have hF₀ := isWellPosedFOM_errEstInitFOM
    have hR₀ : IsOrthonormalRB errEstInitFOM R₀ := isOrthonormalRB_rankOne rfl rfl rfl rfl
    have hql₀ : (R₀.liftQ q_r0).ofLp = 0 := by
      rw [ofLp_liftQ]; ext i; simp [q_r0]
    have hAq₀ : (A_h errEstInitFOM (R₀.liftQ q_r0).ofLp).PosSemidef := by
      rw [hql₀, A_h_zero]
      exact (posDef_one_fin 2).posSemidef
    have hS₀ : IsUnit (S_h errEstInitFOM (R₀.liftQ q_r0).ofLp errEstInitFOM.ζ) :=
      (S_h_posDef zero_lt_one (posDef_one_fin 2) hAq₀ (by simp [errEstInitFOM])).isUnit
    obtain ⟨hromU₀, hromV₀⟩ := romLifted_zero_of_rankOne errEstInitFOM_K errEstInitFOM_NV
      (fun _ ↦ rfl) q_r0
    have hres0 : romPrimalResidual errEstInitFOM R₀ q_r0 (idx0 errEstInitFOM_K) = 0 := by
      ext i
      rw [romPrimalResidual_def, primalResidual_def, hromU₀, hromV₀]
      simp only [Pi.zero_apply, sub_self, mulVec_zero, smul_zero, sub_zero, zetaStep_self]
      rw [show errEstInitFOM.ζ = 1 from rfl, zetaStep_one]
      rfl
    have hres_all₀ : ∀ k : Fin errEstInitFOM.K,
        romPrimalResidual errEstInitFOM R₀ q_r0 k = 0 := fun k ↦ by
      rw [eq_idx0 errEstInitFOM_K k]; exact hres0
    have hdelta0 : stateErrorEst errEstInitFOM R₀ q_r0 = 0 := by
      rw [stateErrorEst_def, sum_fin_one' _ errEstInitFOM_K]
      simp [hres_all₀]
    have hode₀ := isFOMPrimalODE_fomPrimal (F := errEstInitFOM) (q := R₀.liftQ q_r0)
      one_ne_zero hS₀
    have huv₀ : fomPrimalU errEstInitFOM 0 1 ⟨1, by decide⟩ = 1 / 2 := by
      obtain ⟨h1, h2⟩ := hode₀.2.2 (idx0 errEstInitFOM_K)
      have hu0_eq : fomPrimalU errEstInitFOM (R₀.liftQ q_r0).ofLp 0 =
          fun i ↦ if i.1 = 1 then 1 else 0 := fomPrimalU_zero _ _
      have hv0_eq : fomPrimalV errEstInitFOM (R₀.liftQ q_r0).ofLp 0 = 0 := fomPrimalV_zero _ _
      rw [idx0_castSucc errEstInitFOM_K, idx0_succ errEstInitFOM_K, hu0_eq, hv0_eq, hql₀]
        at h1 h2
      rw [A_h_zero] at h1
      have h1' := congr_fun h1 ⟨1, by decide⟩
      have h2' := congr_fun h2 ⟨1, by decide⟩
      rw [fomPrimalForcing_def] at h1'
      rw [show errEstInitFOM.ζ = 1 from rfl] at h1' h2'
      rw [zetaStep_one, zetaStep_one] at h1'
      rw [zetaStep_one] at h2'
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        show errEstInitFOM.M_H = 1 from rfl, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_zero,
        show errEstInitFOM.A₀ = 1 from rfl, one_mulVec, show errEstInitFOM.ρ = 1 from rfl,
        show errEstInitFOM.dt = 1 from rfl,
        show errEstInitFOM.l_h (idx0 errEstInitFOM_K).succ ⟨1, by decide⟩ = 0 from rfl]
        at h1'
      rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, show errEstInitFOM.dt = 1 from rfl] at h2'
      simp only [↓reduceIte] at h2'
      linarith
    have hesq₀ : 0 < ∑ k : Fin errEstInitFOM.K, energyNormSq errEstInitFOM (R₀.liftQ q_r0).ofLp
        (primalErrorU errEstInitFOM R₀ q_r0 k.succ)
        (primalErrorV errEstInitFOM R₀ q_r0 k.succ) := by
      rw [sum_fin_one' _ errEstInitFOM_K, idx0_succ errEstInitFOM_K, energyNormSq_def]
      have h0_nn : 0 ≤ errEstInitFOM.ρ *
          mNormSq errEstInitFOM.M_H (primalErrorV errEstInitFOM R₀ q_r0 1) :=
        mul_nonneg zero_le_one (mNormSq_nonneg (posDef_one_fin 2).posSemidef _)
      have h1_pos : 0 < mNormSq (A_h errEstInitFOM (R₀.liftQ q_r0).ofLp)
          (primalErrorU errEstInitFOM R₀ q_r0 1) := by
        rw [primalErrorU_def, hromU₀, hql₀, A_h_zero, Pi.zero_apply, sub_zero,
          mNormSq_def, mInner_def, show errEstInitFOM.A₀ = 1 from rfl, one_mulVec, dotProduct,
          sum_fin_two' _ errEstInitFOM_NV, huv₀]
        have hsq0 : 0 ≤ fomPrimalU errEstInitFOM 0 1 ⟨0, by decide⟩ *
            fomPrimalU errEstInitFOM 0 1 ⟨0, by decide⟩ := mul_self_nonneg _
        linarith
      linarith
    exact ⟨hF₀, hR₀, rfl, zero_lt_one, Nat.one_lt_two, hdelta0, Real.sqrt_pos.mpr hesq₀⟩

end ErrorEstCounterexample

end Papers.arxiv_2605_19896

end
