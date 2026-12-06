module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16191.CollocationHelpers
public import Papers.arxiv_2602_16191.GalerkinBounds
public import Papers.arxiv_2602_16191.GreensRegularity
public import Papers.arxiv_2602_16191.PiecewiseInterpolatoryProjections

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Superconvergence Bounds for Collocation Projections of Green's Kernels

Formalizes Section 4.2 (Proposition 4.6) and the uniform $O(h^2)$ operator-norm bound
$\|\mathcal{K}(I - Q_n)\mathcal{K}\| \le C h^2$
of `SKS-GR-ASR_v3.tex` (`arXiv:2602.16191v3`), together with
$L^\infty$ interpolation error helpers shared across modules.

* `abs_fredholmContOp_sub_interpProj_le`: pointwise `O(h^{2r+2})` bound on
  `K (I - Q_n) x` for `x ∈ C^{2r+2}([0, 1])`.
* `norm_fredholmLInfOp_sub_interpProj_le`: $L^\infty$ norm form of Proposition `pro2`.
* `norm_fredholmLInfOp_mul_sub_interpProj_le`: uniform `O(h^2)` operator-norm bound
  `‖K (I - Q_n) K‖ ≤ C h^2` on `L^\infty([0, 1])`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff BoundedContinuousFunction Interval ENNReal Real Polynomial

namespace Papers.arxiv_2602_16191

private lemma continuousOn_sum {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (S : Set X) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h3 : ContinuousOn (fun x ↦ f a x + ∑ i ∈ s, f i x) S := h1.add h2
    simpa [Finset.sum_insert ha] using h3

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum s f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ## 1. Proposition `pro2`: Superconvergence of `K (I - Q_n) x` -/

/-- Abbreviated interpolation projection on `UnitLInf`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev interpProjUnitLInf (n r : ℕ) (hn : 1 ≤ n) :
    UnitLInf →L[ℝ] UnitLInf :=
  interpProjLInf n r hn

/-- `L^∞([0, 1])` membership of the clamped continuous representative of `x : C(unitIcc, ℝ)`. -/
theorem memLp_cont_unitIcc (x : C(unitIcc, ℝ)) :
    MeasureTheory.MemLp (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) ⊤ unitMeasure :=
  memLp_top_of_bound (x.continuous.comp continuous_projIcc).aestronglyMeasurable ‖x‖
    (.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm x _)

/-- Operator-norm bound `‖fredholmLInfOp hκ‖ ≤ greensKernelConst r κ₁ κ₂`. -/
theorem norm_fredholmLInfOp_le_const {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    ‖fredholmLInfOp hκ‖ ≤ greensKernelConst r κ₁ κ₂ := by
  have hC1 : 0 ≤ greensKernelConst r κ₁ κ₂ := greensKernelConst_nonneg r κ₁ κ₂
  have hT_le : ‖fredholmLInfToCont hκ‖ ≤ greensKernelConst r κ₁ κ₂ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC1 fun u ↦ ?_
    exact (ContinuousMap.norm_le _ (mul_nonneg hC1 (norm_nonneg u))).mpr fun s ↦ by
      rw [fredholmLInfToCont_apply]
      have hbd0 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (by omega)
      have hc : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t) unitIcc :=
        (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
          (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨s.2, ht⟩
      have hu_int : IntervalIntegrable (u : ℝ → ℝ) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
          ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
        exact ((Lp.memLp u).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn
      have hi : IntervalIntegrable (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t * u t) volume 0 1 :=
        hu_int.continuousOn_mul (by simpa [Set.uIcc_of_le zero_le_one] using hc)
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hae_u : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), |u t| ≤ ‖u‖ :=
        ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (Lp.ae_norm_le_norm_top u)
      refine (integral_mono_ae hi.abs.1 (integrable_const (greensKernelConst r κ₁ κ₂ * ‖u‖))
        ?_).trans (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_u] with t ht htu
      rw [abs_mul]
      refine mul_le_mul ?_ htu (abs_nonneg _) hC1
      rcases le_total t s.1 with hts | hst
      · rw [greensPiecewiseKernel_of_le κ₁ κ₂ hts]
        simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (s.1, t) ⟨ht.1.le, hts, s.2.2⟩
      · rcases eq_or_lt_of_le hst with rfl | hlt
        · rw [greensPiecewiseKernel_diag]
          simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (s.1, s.1) ⟨s.2.1, le_rfl, s.2.2⟩
        · rw [greensPiecewiseKernel_of_gt κ₁ κ₂ hlt]
          simpa [partialDerivWithin2D_zero_zero] using hbd0.2 (s.1, t) ⟨s.2.1, hst, ht.2⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC1 fun u ↦ ?_
  rw [fredholmLInfOp_apply, norm_unitContToLInf]
  exact ((fredholmLInfToCont hκ).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hT_le (norm_nonneg u))

/-- A.e. representative of `(I - Q_n) x` on `[0, 1]` for `x : C(unitIcc, ℝ)`. -/
theorem unitContToLInf_sub_interpProj_ae_eq {n r : ℕ} (hn : 1 ≤ n) (x : C(unitIcc, ℝ)) :
    (((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) (unitContToLInf x) : ℝ → ℝ) =ᵐ[
      volume.restrict unitIcc]
      fun t ↦ x (Set.projIcc 0 1 zero_le_one t) -
        interpProjFun n r hn (fun w ↦ x (Set.projIcc 0 1 zero_le_one w)) t := by
  have hmemLp : MeasureTheory.MemLp (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) ⊤
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := memLp_cont_unitIcc x
  have hcoe_x : (unitContToLInf x : ℝ → ℝ) =ᵐ[volume.restrict unitIcc]
      fun t ↦ x (Set.projIcc 0 1 zero_le_one t) :=
    unitContToLInf_ae_eq x
  have htoLp_eq : unitContToLInf x = hmemLp.toLp (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) :=
    Lp.ext (hcoe_x.trans hmemLp.coeFn_toLp.symm)
  have hq_ae : (interpProjUnitLInf n r hn (unitContToLInf x) : ℝ → ℝ) =ᵐ[volume.restrict unitIcc]
      interpProjFun n r hn (fun w ↦ x (Set.projIcc 0 1 zero_le_one w)) := by
    rw [htoLp_eq]
    exact interpProjLInf_eq_of_continuousOn n r hn
      (x.continuous.comp continuous_projIcc).continuousOn hmemLp
  filter_upwards [Lp.coeFn_sub (unitContToLInf x) (interpProjUnitLInf n r hn (unitContToLInf x)),
    hcoe_x, hq_ae] with t hsub hx_coe hq_coe
  have h1 : (((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) (unitContToLInf x) :
      ℝ → ℝ) t =
      ((unitContToLInf x - interpProjUnitLInf n r hn (unitContToLInf x) : UnitLInf) : ℝ → ℝ) t :=
    rfl
  rw [h1, hsub, Pi.sub_apply, hx_coe, hq_coe]

/-- Derivative-supremum `L^∞` interpolation error bound on `unitContToLInf x`. -/
theorem norm_sub_interpProj_unitContToLInf_le {n r k : ℕ} (hn : 1 ≤ n)
    (_hk1 : 1 ≤ k) (_hkr : k ≤ 2 * r + 2) {C₄ : ℝ} (hC₄_pos : 0 < C₄)
    (hC₄ : ∀ (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ), ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1) →
      ∀ (hf : MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
        ‖hf.toLp f - interpProjLInf n r hn (hf.toLp f)‖ ≤
          C₄ * sSup ((fun s ↦ |iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) s|) ''
            Set.Icc (0 : ℝ) 1) * (meshStep n) ^ k)
    (x : C(unitIcc, ℝ))
    (hx : ContDiffOn ℝ k (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc)
    {B : ℝ} (hB : ∀ t ∈ unitIcc,
      |iteratedDerivWithin k (fun w ↦ x (Set.projIcc 0 1 zero_le_one w)) unitIcc t| ≤ B) :
    ‖((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) (unitContToLInf x)‖ ≤
      C₄ * B * (meshStep n) ^ k := by
  let f : ℝ → ℝ := fun t ↦ x (Set.projIcc 0 1 zero_le_one t)
  have hmemLp : MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_cont_unitIcc x
  have htoLp_eq : unitContToLInf x = hmemLp.toLp f :=
    Lp.ext ((unitContToLInf_ae_eq x).trans hmemLp.coeFn_toLp.symm)
  have hsup : sSup ((fun s ↦ |iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) s|) ''
      Set.Icc (0 : ℝ) 1) ≤ B := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, ⟨le_rfl, zero_le_one⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩; exact hB t ht
  rw [sub_apply, one_apply_eq_self, htoLp_eq]
  exact (hC₄ n hn f hx hmemLp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup hC₄_pos.le)
      (pow_nonneg (meshStep_nonneg n) k))

/-- **Proposition `pro2` (pointwise form):** for `x ∈ C^{2r+2}([0, 1])`,
`|(K (I - Q_n) x)(s)| ≤ 2 C_1 ‖x‖_{2r+2, ∞} h^{2r+2}` for all `s ∈ [0, 1]`. -/
theorem abs_fredholmContOp_sub_interpProj_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) (x : C(unitIcc, ℝ))
    (hx : ContDiffOn ℝ (2 * r + 2) (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |(fredholmContOp hκ x -
        fredholmLInfToCont hκ (interpProjUnitLInf n r hn (unitContToLInf x))) ⟨s, hs⟩| ≤
      2 * greensKernelConst r κ₁ κ₂ * normC2r2 r x * (meshStep n) ^ (2 * r + 2) := by
  let f : ℝ → ℝ := fun t ↦ x (Set.projIcc 0 1 zero_le_one t)
  have h_eval : (fredholmContOp hκ x -
      fredholmLInfToCont hκ (interpProjUnitLInf n r hn (unitContToLInf x))) ⟨s, hs⟩ =
      ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s t * (f t - interpProjFun n r hn f t) := by
    rw [ContinuousMap.sub_apply, fredholmContOp_apply, fredholmLInfToCont_apply]
    have hK_cont : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t) unitIcc :=
      (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs, ht⟩
    have hint1 : IntervalIntegrable (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t * f t) volume 0 1 :=
      (hK_cont.mul (x.continuous.comp continuous_projIcc).continuousOn).intervalIntegrable_of_Icc
        zero_le_one
    have hu_int : IntervalIntegrable
        ((interpProjUnitLInf n r hn (unitContToLInf x) : UnitLInf) : ℝ → ℝ) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
        ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
      exact ((Lp.memLp (interpProjUnitLInf n r hn (unitContToLInf x))).integrable
        (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn
    have hint2 : IntervalIntegrable
        (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t * (interpProjUnitLInf n r hn (unitContToLInf x)) t)
        volume 0 1 :=
      hu_int.continuousOn_mul (by simpa [Set.uIcc_of_le zero_le_one] using hK_cont)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr_ae ?_
    have hmemLp : MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      memLp_cont_unitIcc x
    have htoLp_eq : unitContToLInf x = hmemLp.toLp f :=
      Lp.ext ((unitContToLInf_ae_eq x).trans hmemLp.coeFn_toLp.symm)
    have hq_ae : (interpProjUnitLInf n r hn (unitContToLInf x) : ℝ → ℝ) =ᵐ[volume.restrict unitIcc]
        interpProjFun n r hn f := by
      rw [htoLp_eq]
      exact interpProjLInf_eq_of_continuousOn n r hn
        (x.continuous.comp continuous_projIcc).continuousOn hmemLp
    have hae_ioc := (ae_restrict_iff' measurableSet_Icc).mp hq_ae
    filter_upwards [hae_ioc] with t ht hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [ht (Set.Ioc_subset_Icc_self hmem), mul_sub]
  have hbd0 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (by omega)
  have hbd1 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 1) (by omega)
  rw [h_eval]
  exact abs_integral_greensPiecewiseKernel_sub_interpProj_le
    (hκ.1.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * r + 2)))
    (hκ.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * r + 2)))
    (greensKernelConst_nonneg r κ₁ κ₂)
    (fun p hp ↦ by simpa [partialDerivWithin2D_zero_zero] using hbd0.1 p hp)
    (fun p hp ↦ by simpa [partialDerivWithin2D_zero_zero] using hbd0.2 p hp)
    hbd1.1 hbd1.2 hn x hx hs

/-- **Proposition `pro2` ($L^\infty$ operator form):** for `x ∈ C^{2r+2}([0, 1])`,
`‖K (I - Q_n) x‖_{L^\infty} ≤ 2 C_1 ‖x‖_{2r+2, ∞} h^{2r+2}`. -/
theorem norm_fredholmLInfOp_sub_interpProj_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) (x : C(unitIcc, ℝ))
    (hx : ContDiffOn ℝ (2 * r + 2) (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc) :
    ‖fredholmLInfOp hκ (unitContToLInf x) -
        fredholmLInfOp hκ (interpProjUnitLInf n r hn (unitContToLInf x))‖ ≤
      2 * greensKernelConst r κ₁ κ₂ * normC2r2 r x * (meshStep n) ^ (2 * r + 2) := by
  have heq : fredholmLInfOp hκ (unitContToLInf x) -
      fredholmLInfOp hκ (interpProjUnitLInf n r hn (unitContToLInf x)) =
      unitContToLInf (fredholmContOp hκ x -
        fredholmLInfToCont hκ (interpProjUnitLInf n r hn (unitContToLInf x))) := by
    rw [fredholmLInfOp_unitContToLInf, fredholmLInfOp_apply, map_sub]
  have hnn : 0 ≤ 2 * greensKernelConst r κ₁ κ₂ * normC2r2 r x * (meshStep n) ^ (2 * r + 2) := by
    have := greensKernelConst_nonneg r κ₁ κ₂; have := normC2r2_nonneg r x
    have := meshStep_nonneg n; positivity
  rw [heq, norm_unitContToLInf, ContinuousMap.norm_le _ hnn]
  intro s
  exact abs_fredholmContOp_sub_interpProj_le hκ hn x hx s.2

private lemma eval_lagrange_basis_collocNode_bounds (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    (i : Fin (2 * r + 1)) (t : ℝ) :
    (Lagrange.basis Finset.univ (collocNode n r j) i).eval t =
      (Lagrange.basis Finset.univ (refNode r) i).eval (affineToUnit n j t) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, affineToUnit_def]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hne : refNode r i - refNode r k ≠ 0 :=
    sub_ne_zero.mpr ((refNode_injective r).ne (Finset.ne_of_mem_erase hk).symm)
  have hstep : meshStep n ≠ 0 := by
    rw [meshStep_def]; exact div_ne_zero one_ne_zero (by exact_mod_cast (by omega : n ≠ 0))
  have hsub : collocNode n r j i - collocNode n r j k =
      (refNode r i - refNode r k) * meshStep n := by
    simp only [collocNode_def, affineFromUnit_def]; ring
  rw [hsub, mul_inv]
  simp only [collocNode_def, affineFromUnit_def]
  field_simp [hne, hstep]
  ring

private lemma abs_interpProjFun_le_lebesgue (n r : ℕ) (hn : 1 ≤ n) (g : ℝ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ t ∈ unitIcc, |g t| ≤ B) {t : ℝ} (ht : t ∈ unitIcc) :
    |interpProjFun n r hn g t| ≤ Lagrange.lebesgueConstant 0 1 (refNode r) * B := by
  obtain ⟨j, hj, -⟩ := exists_unique_mem_subIntervalPart hn ht
  rw [interpProjFun_eq_eval_subInterpPoly g hj, subInterpPoly_def, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum]
  have hs_mem : affineToUnit n j t ∈ Set.Icc (0 : ℝ) 1 :=
    (affineToUnit_mem_Icc_iff hn j).mpr (subIntervalPart_subset_subInterval hn j hj)
  have hterm (i : Fin (2 * r + 1)) :
      |(Polynomial.C (g (collocNode n r j i)) *
          Lagrange.basis Finset.univ (collocNode n r j) i).eval t| ≤
        B * |(Lagrange.basis Finset.univ (refNode r) i).eval (affineToUnit n j t)| := by
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      eval_lagrange_basis_collocNode_bounds n r hn j i t, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg _ (collocNode_mem_Icc hn j i)) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
  rw [← Finset.mul_sum]
  let u : Set.Icc (0 : ℝ) 1 := ⟨affineToUnit n j t, hs_mem⟩
  change B * ∑ i, |(Lagrange.basis Finset.univ (refNode r) i).eval (u : ℝ)| ≤ _
  rw [← Lagrange.lebesgueFunction_apply, mul_comm]
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) hB
  simpa [Real.norm_eq_abs, Lagrange.lebesgueConstant_def] using
    ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction 0 1 (refNode r)) u

private lemma sum_lagrange_basis_collocNode_eq_one (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (t : ℝ) :
    (∑ i : Fin (2 * r + 1), (Lagrange.basis Finset.univ (collocNode n r j) i).eval t) = 1 := by
  have hdeg : (Polynomial.C (1 : ℝ)).degree < (Finset.univ : Finset (Fin (2 * r + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr (by omega))
  have hinterp := Lagrange.eq_interpolate (collocNode_injective hn j).injOn hdeg
  have h1 := congrArg (fun P : ℝ[X] ↦ P.eval t) hinterp
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm] using h1.symm

private lemma abs_sub_interpProjFun_lip_le {n r : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hg_lip : ∀ x y : ℝ, x ∈ unitIcc → y ∈ unitIcc → |g x - g y| ≤ L * |x - y|)
    {j : Fin n} {t : ℝ} (ht : t ∈ subIntervalPart n hn j) :
    |g t - interpProjFun n r hn g t| ≤
      (1 + Lagrange.lebesgueConstant 0 1 (refNode r)) * L * meshStep n := by
  let a : ℝ := gridPt n j.1; let b : ℝ := gridPt n (j.1 + 1)
  have ht_sub : t ∈ subInterval n j := subIntervalPart_subset_subInterval hn j ht
  have ht_icc : t ∈ unitIcc := subInterval_subset j ht_sub
  have ha_icc : a ∈ unitIcc := gridPt_mem_Icc j.2.le
  have hba : b - a = meshStep n := by simp [a, b, gridPt_succ]
  have hta : |t - a| ≤ meshStep n := by
    rw [abs_le]; constructor <;> linarith [ht_sub.1, ht_sub.2, hba]
  rw [interpProjFun_eq_eval_subInterpPoly g ht, subInterpPoly_def, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum]
  have hdecomp : g t - ∑ i : Fin (2 * r + 1),
      (Polynomial.C (g (collocNode n r j i)) *
        Lagrange.basis Finset.univ (collocNode n r j) i).eval t =
      (g t - g a) - ∑ i : Fin (2 * r + 1),
        (g (collocNode n r j i) - g a) *
          (Lagrange.basis Finset.univ (collocNode n r j) i).eval t := by
    have hsum1 := sum_lagrange_basis_collocNode_eq_one n r hn j t
    have hga : g a = ∑ i : Fin (2 * r + 1),
        g a * (Lagrange.basis Finset.univ (collocNode n r j) i).eval t := by
      rw [← Finset.mul_sum, hsum1, mul_one]
    calc g t - ∑ i : Fin (2 * r + 1),
          (Polynomial.C (g (collocNode n r j i)) *
            Lagrange.basis Finset.univ (collocNode n r j) i).eval t
        = g t - ∑ i : Fin (2 * r + 1),
            g (collocNode n r j i) *
              (Lagrange.basis Finset.univ (collocNode n r j) i).eval t := by
          simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
      _ = g t - g a -
            ((∑ i : Fin (2 * r + 1),
                g (collocNode n r j i) *
                  (Lagrange.basis Finset.univ (collocNode n r j) i).eval t) -
              ∑ i : Fin (2 * r + 1),
                g a * (Lagrange.basis Finset.univ (collocNode n r j) i).eval t) := by
          linarith [hga]
      _ = (g t - g a) - ∑ i : Fin (2 * r + 1),
            (g (collocNode n r j i) - g a) *
              (Lagrange.basis Finset.univ (collocNode n r j) i).eval t := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [← sub_mul]
  rw [hdecomp]
  have hterm (i : Fin (2 * r + 1)) :
      |(g (collocNode n r j i) - g a) *
          (Lagrange.basis Finset.univ (collocNode n r j) i).eval t| ≤
        (L * meshStep n) *
          |(Lagrange.basis Finset.univ (refNode r) i).eval (affineToUnit n j t)| := by
    rw [abs_mul, eval_lagrange_basis_collocNode_bounds n r hn j i t]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hci_sub := collocNode_mem_subInterval hn j i
    have hci_le : |collocNode n r j i - a| ≤ meshStep n := by
      rw [abs_le]; constructor <;> linarith [hci_sub.1, hci_sub.2, hba]
    exact (hg_lip _ _ (subInterval_subset j hci_sub) ha_icc).trans
      (mul_le_mul_of_nonneg_left hci_le hL)
  have hsum_le : |∑ i : Fin (2 * r + 1),
      (g (collocNode n r j i) - g a) *
        (Lagrange.basis Finset.univ (collocNode n r j) i).eval t| ≤
      Lagrange.lebesgueConstant 0 1 (refNode r) * (L * meshStep n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
    rw [← Finset.mul_sum]
    let u : Set.Icc (0 : ℝ) 1 := ⟨affineToUnit n j t, (affineToUnit_mem_Icc_iff hn j).mpr ht_sub⟩
    change (L * meshStep n) * ∑ i, |(Lagrange.basis Finset.univ (refNode r) i).eval (u : ℝ)| ≤ _
    rw [← Lagrange.lebesgueFunction_apply, mul_comm]
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (mul_nonneg hL (meshStep_nonneg n))
    simpa [Real.norm_eq_abs, Lagrange.lebesgueConstant_def] using
      ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction 0 1 (refNode r)) u
  refine (abs_sub _ _).trans ?_
  have h1 := (hg_lip t a ht_icc ha_icc).trans (mul_le_mul_of_nonneg_left hta hL)
  linarith

private lemma abs_integral_off_cell_kernel_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) {s τ : ℝ}
    (hs : s ∈ unitIcc) (hτ : τ ∈ unitIcc) (j : Fin n)
    (hs_not : s ∉ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)))
    (hτ_not : τ ∉ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1))) :
    let C₁ : ℝ := greensKernelConst r κ₁ κ₂
    let C_cell : ℝ := if hr0 : r = 0 then 2 else
      Classical.choose (exists_subInterpPoly_error_const r 2 (by norm_num) (by omega))
    |∫ t in gridPt n j.1..gridPt n (j.1 + 1), greensPiecewiseKernel κ₁ κ₂ s t *
        (greensPiecewiseKernel κ₁ κ₂ t τ -
          interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ) t)| ≤
      C_cell * C₁ ^ 2 * (meshStep n) ^ 3 := by
  intro C₁ C_cell
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  let a : ℝ := gridPt n j.1; let b : ℝ := gridPt n (j.1 + 1); let m : ℝ := (a + b) / 2
  have hab : a < b := gridPt_lt_succ hn j.1
  have hba : b - a = meshStep n := by simp [a, b, gridPt_succ]
  have hm_sub : m ∈ subInterval n j := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let g : ℝ → ℝ := fun t ↦ greensPiecewiseKernel κ₁ κ₂ t τ
  have hbd0 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (by omega)
  have hbd01 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 1) (by omega)
  have hbd10 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) (by omega)
  have hbd20 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 2) (k := 0) (by omega)
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hs_not hτ_not
  have hK_slice : ∃ κ_s κ_s' : ℝ → ℝ,
      (∀ t ∈ Ioo a b, greensPiecewiseKernel κ₁ κ₂ s t = κ_s t) ∧
      ContinuousOn κ_s (Icc a b) ∧
      (∀ t ∈ Icc a b, |κ_s t| ≤ C₁) ∧
      (∀ t ∈ Ioo a b, HasDerivAt κ_s (κ_s' t) t ∧ |κ_s' t| ≤ C₁) := by
    have hderiv_snd {F : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
        (hs_uniq : UniqueDiffOn ℝ S) (hF : ContDiffOn ℝ (2 * r + 2 : ℕ) F S)
        (hmem_open : ∀ w ∈ Ioo a b, (s, w) ∈ S) {t : ℝ} (ht : t ∈ Ioo a b) :
        HasDerivAt (fun w ↦ F (s, w)) (partialDerivWithin2D 0 1 F S (s, t)) t := by
      have hcurve : HasFDerivAt (fun w : ℝ ↦ (s, w))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
        (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)
      have hfderiv := hF.differentiableOn (by norm_num : ((2 * r + 2 : ℕ) : ℕ∞ω) ≠ 0)
        (s, t) (hmem_open t ht)
      have hcomp := (hfderiv.hasFDerivWithinAt.comp t
        hcurve.hasFDerivWithinAt hmem_open).hasFDerivAt (isOpen_Ioo.mem_nhds ht)
      refine hcomp.hasDerivAt.congr_deriv ?_
      rw [partialDerivWithin2D_zero_one hs_uniq (hmem_open t ht)]
      simp
    rcases hs_not with hs_le | hs_ge
    · have hmem_open : ∀ w ∈ Ioo a b, (s, w) ∈ omegaUpper :=
        fun w hw ↦ ⟨hs.1, hs_le.trans hw.1.le, (subInterval_subset j (Ioo_subset_Icc_self hw)).2⟩
      exact ⟨fun t ↦ κ₂ (s, t), fun t ↦ partialDerivWithin2D 0 1 κ₂ omegaUpper (s, t),
        fun t ht ↦ greensPiecewiseKernel_of_gt κ₁ κ₂ (hs_le.trans_lt ht.1),
        hκ.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hs.1, hs_le.trans ht.1, (subInterval_subset j ht).2⟩,
        fun t ht ↦ by
          simpa [partialDerivWithin2D_zero_zero] using
            hbd0.2 (s, t) ⟨hs.1, hs_le.trans ht.1, (subInterval_subset j ht).2⟩,
        fun t ht ↦ ⟨hderiv_snd uniqueDiffOn_omegaUpper hκ.2.1 hmem_open ht,
          hbd01.2 (s, t) (hmem_open t ht)⟩⟩
    · have hmem_open : ∀ w ∈ Ioo a b, (s, w) ∈ omegaLower :=
        fun w hw ↦ ⟨(subInterval_subset j (Ioo_subset_Icc_self hw)).1, hw.2.le.trans hs_ge, hs.2⟩
      exact ⟨fun t ↦ κ₁ (s, t), fun t ↦ partialDerivWithin2D 0 1 κ₁ omegaLower (s, t),
        fun t ht ↦ greensPiecewiseKernel_of_le κ₁ κ₂ ((Ioo_subset_Icc_self ht).2.trans hs_ge),
        hκ.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨(subInterval_subset j ht).1, ht.2.trans hs_ge, hs.2⟩,
        fun t ht ↦ by
          simpa [partialDerivWithin2D_zero_zero] using
            hbd0.1 (s, t) ⟨(subInterval_subset j ht).1, ht.2.trans hs_ge, hs.2⟩,
        fun t ht ↦ ⟨hderiv_snd uniqueDiffOn_omegaLower hκ.1 hmem_open ht,
          hbd01.1 (s, t) (hmem_open t ht)⟩⟩
  obtain ⟨κ_s, κ_s', hκs_eq, hκs_cont, hκs_bd, hκs_deriv⟩ := hK_slice
  have hg_slice : ∃ g_loc g_loc' g_loc'' : ℝ → ℝ,
      (∀ t ∈ Icc a b, g t = g_loc t) ∧
      ContDiffOn ℝ 2 g_loc (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt g_loc (g_loc' t) t ∧ |g_loc' t| ≤ C₁) ∧
      (∀ t ∈ Ioo a b, HasDerivAt g_loc' (g_loc'' t) t ∧ |g_loc'' t| ≤ C₁) ∧
      (∀ t ∈ Icc a b, |iteratedDerivWithin 2 g_loc (Icc a b) t| ≤ C₁) := by
    have hud := uniqueDiffOn_Icc hab
    have ha0 : 0 ≤ a := (gridPt_mem_Icc j.2.le).1
    have hb1 : b ≤ 1 := (gridPt_mem_Icc (by omega : j.1 + 1 ≤ n)).2
    rcases hτ_not with hτ_le | hτ_ge
    · have hmaps : MapsTo (fun t : ℝ ↦ (t, τ)) (Icc a b) omegaLower :=
        fun t ht ↦ ⟨hτ.1, hτ_le.trans ht.1, (subInterval_subset j ht).2⟩
      have hcd : ContDiffOn ℝ 2 (fun t ↦ κ₁ (t, τ)) (Icc a b) :=
        (hκ.1.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * r + 2))).comp
          (contDiffOn_id.prodMk contDiffOn_const) hmaps
      have hd1 : ∀ t ∈ Ioo a b, HasDerivAt (fun w ↦ κ₁ (w, τ))
          (partialDerivWithin2D 1 0 κ₁ omegaLower (t, τ)) t := fun t ht ↦ by
        simpa [partialDerivWithin2D_def] using hasDerivAt_partialDerivWithin2D_lower hκ
          (j := 0) (k := 0) (by omega) hτ.1 ⟨hτ_le.trans_lt ht.1, ht.2.trans_le hb1⟩
      have hd2 : ∀ t ∈ Ioo a b, HasDerivAt (fun w ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (w, τ))
          (partialDerivWithin2D 2 0 κ₁ omegaLower (t, τ)) t := fun t ht ↦
        hasDerivAt_partialDerivWithin2D_lower hκ (j := 1) (k := 0) (by omega) hτ.1
          ⟨hτ_le.trans_lt ht.1, ht.2.trans_le hb1⟩
      refine ⟨fun t ↦ κ₁ (t, τ), fun t ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (t, τ),
        fun t ↦ partialDerivWithin2D 2 0 κ₁ omegaLower (t, τ),
        fun t ht ↦ greensPiecewiseKernel_of_le κ₁ κ₂ (hτ_le.trans ht.1), hcd,
        fun t ht ↦ ⟨hd1 t ht, hbd10.1 (t, τ) (hmaps (Ioo_subset_Icc_self ht))⟩,
        fun t ht ↦ ⟨hd2 t ht, hbd20.1 (t, τ) (hmaps (Ioo_subset_Icc_self ht))⟩,
        fun t ht ↦ ?_⟩
      have h1_eq : EqOn (iteratedDerivWithin 1 (fun w ↦ κ₁ (w, τ)) (Icc a b))
          (fun w ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (w, τ)) (Icc a b) := by
        have hcont1 := (partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
          (by exact_mod_cast (by omega : 1 + 0 ≤ 2 * r + 2))).comp
          (continuous_id.prodMk continuous_const).continuousOn hmaps
        have hcont0 := hcd.continuousOn_iteratedDerivWithin one_le_two hud
        exact EqOn.of_subset_closure (fun w hw ↦ by
          rw [iteratedDerivWithin_one]
          exact (hd1 w hw).hasDerivWithinAt.derivWithin (hud w (Ioo_subset_Icc_self hw)))
          hcont0 hcont1 Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
      have h2_eq : EqOn (iteratedDerivWithin 2 (fun w ↦ κ₁ (w, τ)) (Icc a b))
          (fun w ↦ partialDerivWithin2D 2 0 κ₁ omegaLower (w, τ)) (Icc a b) := by
        have hcont2 := (partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
          (by exact_mod_cast (by omega : 2 + 0 ≤ 2 * r + 2))).comp
          (continuous_id.prodMk continuous_const).continuousOn hmaps
        have hcont0 := hcd.continuousOn_iteratedDerivWithin le_rfl hud
        exact EqOn.of_subset_closure (fun w hw ↦ by
          rw [iteratedDerivWithin_succ, derivWithin_congr h1_eq (h1_eq (Ioo_subset_Icc_self hw))]
          exact (hd2 w hw).hasDerivWithinAt.derivWithin (hud w (Ioo_subset_Icc_self hw)))
          hcont0 hcont2 Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
      rw [h2_eq ht]; exact hbd20.1 (t, τ) (hmaps ht)
    · have hmaps : MapsTo (fun t : ℝ ↦ (t, τ)) (Icc a b) omegaUpper :=
        fun t ht ↦ ⟨(subInterval_subset j ht).1, ht.2.trans hτ_ge, hτ.2⟩
      have hcd : ContDiffOn ℝ 2 (fun t ↦ κ₂ (t, τ)) (Icc a b) :=
        (hκ.2.1.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * r + 2))).comp
          (contDiffOn_id.prodMk contDiffOn_const) hmaps
      have hd1 : ∀ t ∈ Ioo a b, HasDerivAt (fun w ↦ κ₂ (w, τ))
          (partialDerivWithin2D 1 0 κ₂ omegaUpper (t, τ)) t := fun t ht ↦ by
        simpa [partialDerivWithin2D_def] using hasDerivAt_partialDerivWithin2D_upper hκ
          (j := 0) (k := 0) (by omega) hτ.2 ⟨ha0.trans_lt ht.1, ht.2.trans_le hτ_ge⟩
      have hd2 : ∀ t ∈ Ioo a b, HasDerivAt (fun w ↦ partialDerivWithin2D 1 0 κ₂ omegaUpper (w, τ))
          (partialDerivWithin2D 2 0 κ₂ omegaUpper (t, τ)) t := fun t ht ↦
        hasDerivAt_partialDerivWithin2D_upper hκ (j := 1) (k := 0) (by omega) hτ.2
          ⟨ha0.trans_lt ht.1, ht.2.trans_le hτ_ge⟩
      refine ⟨fun t ↦ κ₂ (t, τ), fun t ↦ partialDerivWithin2D 1 0 κ₂ omegaUpper (t, τ),
        fun t ↦ partialDerivWithin2D 2 0 κ₂ omegaUpper (t, τ),
        fun t ht ↦ ?_, hcd,
        fun t ht ↦ ⟨hd1 t ht, hbd10.2 (t, τ) (hmaps (Ioo_subset_Icc_self ht))⟩,
        fun t ht ↦ ⟨hd2 t ht, hbd20.2 (t, τ) (hmaps (Ioo_subset_Icc_self ht))⟩,
        fun t ht ↦ ?_⟩
      · rcases eq_or_lt_of_le (ht.2.trans hτ_ge) with hdiag | hlt
        · dsimp only [g]; rw [hdiag, greensPiecewiseKernel_diag, hκ.2.2 _ hτ]
        · exact greensPiecewiseKernel_of_gt κ₁ κ₂ hlt
      · have h1_eq : EqOn (iteratedDerivWithin 1 (fun w ↦ κ₂ (w, τ)) (Icc a b))
            (fun w ↦ partialDerivWithin2D 1 0 κ₂ omegaUpper (w, τ)) (Icc a b) := by
          have hcont1 := (partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1
            (by exact_mod_cast (by omega : 1 + 0 ≤ 2 * r + 2))).comp
            (continuous_id.prodMk continuous_const).continuousOn hmaps
          have hcont0 := hcd.continuousOn_iteratedDerivWithin one_le_two hud
          exact EqOn.of_subset_closure (fun w hw ↦ by
            rw [iteratedDerivWithin_one]
            exact (hd1 w hw).hasDerivWithinAt.derivWithin (hud w (Ioo_subset_Icc_self hw)))
            hcont0 hcont1 Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
        have h2_eq : EqOn (iteratedDerivWithin 2 (fun w ↦ κ₂ (w, τ)) (Icc a b))
            (fun w ↦ partialDerivWithin2D 2 0 κ₂ omegaUpper (w, τ)) (Icc a b) := by
          have hcont2 := (partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1
            (by exact_mod_cast (by omega : 2 + 0 ≤ 2 * r + 2))).comp
            (continuous_id.prodMk continuous_const).continuousOn hmaps
          have hcont0 := hcd.continuousOn_iteratedDerivWithin le_rfl hud
          exact EqOn.of_subset_closure (fun w hw ↦ by
            rw [iteratedDerivWithin_succ, derivWithin_congr h1_eq (h1_eq (Ioo_subset_Icc_self hw))]
            exact (hd2 w hw).hasDerivWithinAt.derivWithin (hud w (Ioo_subset_Icc_self hw)))
            hcont0 hcont2 Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
        rw [h2_eq ht]; exact hbd20.2 (t, τ) (hmaps ht)
  obtain ⟨g_loc, g_loc', g_loc'', hg_eq, hg_cd, hg_d1, hg_d2, hg_d2_bd⟩ := hg_slice
  have hm_oo : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hcl_oo : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  have h_ext_icc : ∀ {φ : ℝ → ℝ} {B : ℝ}, ContinuousOn φ (Icc a b) →
      (∀ t ∈ Ioo a b, φ t ≤ B) → ∀ t ∈ Icc a b, φ t ≤ B := by
    intro φ B hφ_cont hφ_oo t ht
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hcl_oo ht)
    exact le_of_tendsto_of_tendsto ((hφ_cont.continuousWithinAt ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (.of_forall fun k ↦ Ioo_subset_Icc_self (hu_mem k))))
      tendsto_const_nhds (.of_forall fun k ↦ hφ_oo (u k) (hu_mem k))
  have hκ_diff_m : ∀ t ∈ Icc a b, |κ_s t - κ_s m| ≤ C₁ * meshStep n :=
    h_ext_icc (hκs_cont.sub continuousOn_const).abs fun t ht ↦ by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := κ_s) (f' := κ_s')
        (fun w hw ↦ (hκs_deriv w hw).1.hasDerivWithinAt)
        (fun w hw ↦ by rw [Real.norm_eq_abs]; exact (hκs_deriv w hw).2)
        (convex_Ioo a b) hm_oo ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
      rw [abs_le]; constructor <;> dsimp [m] <;> linarith [ht.1, ht.2, hba]
  rcases eq_or_ne r 0 with rfl | hr0
  · dsimp only [C_cell]; split_ifs with h
    · have hg_diff_m : ∀ t ∈ Icc a b, |g_loc t - g_loc m| ≤ C₁ * meshStep n :=
        h_ext_icc (hg_cd.continuousOn.sub continuousOn_const).abs fun t ht ↦ by
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g_loc) (f' := g_loc')
            (fun w hw ↦ (hg_d1 w hw).1.hasDerivWithinAt)
            (fun w hw ↦ by rw [Real.norm_eq_abs]; exact (hg_d1 w hw).2)
            (convex_Ioo a b) hm_oo ht
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
          rw [abs_le]; constructor <;> dsimp [m] <;> linarith [ht.1, ht.2, hba]
      have hg'_diff_oo : ∀ w ∈ Ioo a b, |g_loc' w - g_loc' m| ≤ C₁ * meshStep n := fun w hw ↦ by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g_loc') (f' := g_loc'')
          (fun ξ hξ ↦ (hg_d2 ξ hξ).1.hasDerivWithinAt)
          (fun ξ hξ ↦ by rw [Real.norm_eq_abs]; exact (hg_d2 ξ hξ).2)
          (convex_Ioo a b) hm_oo hw
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
        rw [abs_le]; constructor <;> dsimp [m] <;> linarith [hw.1, hw.2, hba]
      let rem : ℝ → ℝ := fun w ↦ g_loc w - g_loc m - g_loc' m * (w - m)
      have hrem_oo : ∀ t ∈ Ioo a b, |rem t| ≤ C₁ * (meshStep n) ^ 2 := fun t ht ↦ by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := rem) (f' := fun w ↦ g_loc' w - g_loc' m)
          (fun w hw ↦ by
            have hd := ((hg_d1 w hw).1.sub_const (g_loc m)).sub
              (((hasDerivAt_id w).sub_const m).const_mul (g_loc' m))
            have hd1 : HasDerivAt (fun w ↦ g_loc w - g_loc m - g_loc' m * (w - m))
                (g_loc' w - g_loc' m * 1) w := hd
            have hd' : HasDerivAt rem (g_loc' w - g_loc' m) w := by
              simpa only [rem, mul_one] using hd1
            exact hd'.hasDerivWithinAt)
          (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hg'_diff_oo w hw)
          (convex_Ioo a b) hm_oo ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        have hrem_m : rem m = 0 := by simp [rem]
        rw [hrem_m, sub_zero] at hmv
        have htm : |t - m| ≤ meshStep n := by
          rw [abs_le]; constructor <;> dsimp [m] <;> linarith [ht.1, ht.2, hba]
        calc |rem t| ≤ C₁ * meshStep n * |t - m| := hmv
          _ ≤ C₁ * meshStep n * meshStep n := by gcongr
          _ = C₁ * (meshStep n) ^ 2 := by ring
      have hrem_cont : ContinuousOn (fun t ↦ |rem t|) (Icc a b) :=
        ((hg_cd.continuousOn.sub continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).abs
      have hrem_bd : ∀ t ∈ Icc a b, |rem t| ≤ C₁ * (meshStep n) ^ 2 :=
        h_ext_icc hrem_cont hrem_oo
      have hq_mid : ∀ t ∈ Ioo a b, interpProjFun n 0 hn g t = g_loc m := fun t ht ↦ by
        rw [interpProjFun_eq_eval_subInterpPoly g (Ioo_subset_subIntervalPart hn j ht),
          subInterpPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
          Finset.sum_eq_single (0 : Fin (2 * 0 + 1))
            (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        have herase : (Finset.univ.erase (0 : Fin (2 * 0 + 1))) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun k hk ↦
            Finset.ne_of_mem_erase hk (Fin.ext (by omega))
        simp only [Polynomial.eval_C, Lagrange.basis, herase, Finset.prod_empty, mul_one]
        have hm_eq : collocNode n 0 j 0 = m := by
          simp only [collocNode_def, affineFromUnit_def, refNode_zero, a, b, m, gridPt_succ]
          ring
        rw [hm_eq, hg_eq m hm_sub]
      have hcongr :
          ∫ t in a..b, greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t) =
          ∫ t in a..b, ((κ_s t - κ_s m) * (g_loc t - g_loc m) + κ_s m * rem t) +
            (κ_s m * g_loc' m) * (t - m) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne_a : ∀ᵐ t ∂volume, t ≠ a := ae_iff.mpr (by simp)
        have hne_b : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
        filter_upwards [hne_a, hne_b] with t hta htb ht
        rw [uIoc_of_le hab.le] at ht
        have ht_oo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1.le hta.symm, lt_of_le_of_ne ht.2 htb⟩
        rw [hκs_eq t ht_oo, hg_eq t (Ioo_subset_Icc_self ht_oo), hq_mid t ht_oo]
        dsimp only [rem]; ring
      have hint_main : IntervalIntegrable
          (fun t ↦ (κ_s t - κ_s m) * (g_loc t - g_loc m) + κ_s m * rem t) volume a b := by
        have h1 : ContinuousOn (fun t ↦ (κ_s t - κ_s m) * (g_loc t - g_loc m)) (Icc a b) :=
          (hκs_cont.sub continuousOn_const).mul (hg_cd.continuousOn.sub continuousOn_const)
        have h2 : ContinuousOn (fun t ↦ κ_s m * rem t) (Icc a b) :=
          continuousOn_const.mul ((hg_cd.continuousOn.sub continuousOn_const).sub
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        exact (h1.add h2).intervalIntegrable_of_Icc hab.le
      have hint_lin : IntervalIntegrable (fun t ↦ (κ_s m * g_loc' m) * (t - m)) volume a b :=
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable_of_Icc
          hab.le
      have hlin_zero : (∫ t in a..b, (κ_s m * g_loc' m) * (t - m)) = 0 := by
        have hint_id : IntervalIntegrable (fun t : ℝ ↦ t) volume a b :=
          continuous_id'.intervalIntegrable a b
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub hint_id intervalIntegrable_const,
          integral_id, intervalIntegral.integral_const, smul_eq_mul]
        have hzero : (b ^ 2 - a ^ 2) / 2 - (b - a) * m = 0 := by dsimp only [m]; ring
        rw [hzero, mul_zero]
      rw [hcongr, intervalIntegral.integral_add hint_main hint_lin, hlin_zero, add_zero,
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * C₁ ^ 2 * (meshStep n) ^ 2) fun t ht ↦ ?_).trans ?_
      · rw [uIoc_of_le hab.le] at ht
        have ht_icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (hκ_diff_m t ht_icc) (hg_diff_m t ht_icc)
          (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (hκs_bd m hm_sub) (hrem_bd t ht_icc) (abs_nonneg _) hC₁
        nlinarith [sq C₁, sq (meshStep n)]
      · rw [abs_of_pos (sub_pos.mpr hab), hba]
        exact le_of_eq (by rw [show (3 : ℕ) = 2 + 1 by omega, pow_succ]; ring)
    · exact absurd rfl h
  · dsimp only [C_cell]; split_ifs with h
    · exact absurd h hr0
    let C₄ := Classical.choose (exists_subInterpPoly_error_const r 2 (by norm_num) (by omega))
    have hC₄ :=
      Classical.choose_spec (exists_subInterpPoly_error_const r 2 (by norm_num) (by omega))
    let φ : ℝ → ℝ := fun u ↦ g_loc (affineFromUnit n j u)
    have hmaps_from : MapsTo (affineFromUnit n j) unitIcc (Icc a b) :=
      fun _ hu ↦ (affineFromUnit_mem_subInterval_iff hn j).mpr hu
    have hφ_cd : ContDiffOn ℝ 2 φ unitIcc :=
      hg_cd.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn hmaps_from
    obtain ⟨φ_ext, hφ_ext_cd, hφ_ext_iter⟩ := exists_contDiff_extend_unitIcc hφ_cd
    let g_ext : ℝ → ℝ := fun t ↦ φ_ext (affineToUnit n j t)
    have hg_ext_cd : ContDiff ℝ 2 g_ext :=
      hφ_ext_cd.comp ((contDiff_id.sub contDiff_const).div_const (meshStep n))
    have hg_ext_eq : ∀ t ∈ Icc a b, g_ext t = g t := fun t ht ↦ by
      have hu : affineToUnit n j t ∈ unitIcc := (affineToUnit_mem_Icc_iff hn j).mpr ht
      have h0 := hφ_ext_iter 0 (Nat.zero_le _) (affineToUnit n j t) hu
      rw [iteratedDeriv_zero, iteratedDerivWithin_zero] at h0
      dsimp only [g_ext, φ] at h0 ⊢
      rw [h0, affineFromUnit_affineToUnit hn j t, hg_eq t ht]
    have hg_ext_d2 : ∀ t ∈ subInterval n j,
        |iteratedDerivWithin 2 g_ext unitIcc t| ≤ C₁ := fun t ht ↦ by
      have h_eq_on : EqOn g_ext g_loc (Icc a b) := fun w hw ↦ (hg_ext_eq w hw).trans (hg_eq w hw)
      have hud_sub : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
      have h1 : iteratedDerivWithin 2 g_ext unitIcc t = iteratedDeriv 2 g_ext t :=
        iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_unitIcc hg_ext_cd.contDiffAt
          (subInterval_subset j ht)
      have h2 : iteratedDerivWithin 2 g_ext (Icc a b) t = iteratedDeriv 2 g_ext t :=
        iteratedDerivWithin_eq_iteratedDeriv hud_sub hg_ext_cd.contDiffAt ht
      rw [h1, ← h2, iteratedDerivWithin_congr h_eq_on ht]
      exact hg_d2_bd t ht
    have hsup_le :
        sSup ((fun w ↦ |iteratedDerivWithin 2 g_ext unitIcc w|) '' subInterval n j) ≤ C₁ := by
      refine csSup_le (Set.Nonempty.image _ ⟨a, le_rfl, hab.le⟩) ?_
      rintro _ ⟨w, hw, rfl⟩; exact hg_ext_d2 w hw
    have hcongr : ∫ t in a..b, greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n r hn g t) =
        ∫ t in a..b, κ_s t * (g_ext t - (subInterpPoly n r j g_ext).eval t) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne_a : ∀ᵐ t ∂volume, t ≠ a := ae_iff.mpr (by simp)
      have hne_b : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
      filter_upwards [hne_a, hne_b] with t hta htb ht
      rw [uIoc_of_le hab.le] at ht
      have ht_oo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1.le hta.symm, lt_of_le_of_ne ht.2 htb⟩
      have hpoly : subInterpPoly n r j g = subInterpPoly n r j g_ext := by
        rw [subInterpPoly_def, subInterpPoly_def]
        congr 1; funext i
        exact (hg_ext_eq _ (collocNode_mem_subInterval hn j i)).symm
      rw [hκs_eq t ht_oo, ← hg_ext_eq t (Ioo_subset_Icc_self ht_oo),
        interpProjFun_eq_eval_subInterpPoly g (Ioo_subset_subIntervalPart hn j ht_oo), hpoly]
    rw [hcongr, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₁ * (C₄ * C₁ * (meshStep n) ^ 2)) fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le hab.le] at ht
      have ht_icc : t ∈ subInterval n j := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hκs_bd t ht_icc) ?_ (abs_nonneg _) hC₁
      exact (hC₄.2 n hn g_ext hg_ext_cd.contDiffOn j t ht_icc).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_le hC₄.1.le)
          (pow_nonneg hh 2))
    · rw [abs_of_pos (sub_pos.mpr hab), hba]
      exact le_of_eq (by rw [show (3 : ℕ) = 2 + 1 by omega, pow_succ]; ring)

private lemma abs_integral_cell_kernel_comp_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) (u : UnitLInf) {s : ℝ}
    (hs : s ∈ unitIcc) (j : Fin n)
    (hs_not : s ∉ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1))) :
    let C₁ : ℝ := greensKernelConst r κ₁ κ₂
    let Λ : ℝ := Lagrange.lebesgueConstant 0 1 (refNode r)
    let C_cell : ℝ := if hr0 : r = 0 then 2 else
      Classical.choose (exists_subInterpPoly_error_const r 2 (by norm_num) (by omega))
    let f : ℝ → ℝ := fun t ↦ fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one t)
    |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁ κ₂ s t * (f t - interpProjFun n r hn f t)| ≤
      ((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 3 * ‖u‖ := by
  intro C₁ Λ C_cell f
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  have hΛ : 0 ≤ Λ := Lagrange.lebesgueConstant_nonneg 0 1 (refNode r)
  have hC_cell_nn : 0 ≤ C_cell := by
    dsimp only [C_cell]; split_ifs with hr0
    · norm_num
    · exact (Classical.choose_spec
        (exists_subInterpPoly_error_const r 2 (by norm_num) (by omega))).1.le
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  let a : ℝ := gridPt n j.1; let b : ℝ := gridPt n (j.1 + 1)
  have hab : a < b := gridPt_lt_succ hn j.1
  have hba : b - a = meshStep n := by simp [a, b, gridPt_succ]
  have hbd0 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (Nat.zero_le _)
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ greensPiecewiseKernel κ₁ κ₂ p.1 p.2)
      (unitIcc ×ˢ unitIcc) :=
    continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ
  have hK_bd : ∀ w τ : ℝ, w ∈ unitIcc → τ ∈ unitIcc →
      |greensPiecewiseKernel κ₁ κ₂ w τ| ≤ C₁ := by
    intro w τ hw hτ
    rcases le_total τ w with hτw | hwτ
    · rw [greensPiecewiseKernel_of_le κ₁ κ₂ hτw]
      simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (w, τ) ⟨hτ.1, hτw, hw.2⟩
    · rcases eq_or_lt_of_le hwτ with rfl | hlt
      · rw [greensPiecewiseKernel_diag]
        simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (w, w) ⟨hw.1, le_rfl, hw.2⟩
      · rw [greensPiecewiseKernel_of_gt κ₁ κ₂ hlt]
        simpa [partialDerivWithin2D_zero_zero] using hbd0.2 (w, τ) ⟨hw.1, hwτ, hτ.2⟩
  let Φ : ℝ → ℝ → ℝ := fun t τ ↦
    greensPiecewiseKernel κ₁ κ₂ s t *
      (greensPiecewiseKernel κ₁ κ₂ t τ -
        interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ) t)
  have hu_int : IntervalIntegrable (u : ℝ → ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
    exact ((Lp.memLp u).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn
  have hae_u : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) 1), |u τ| ≤ ‖u‖ :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (Lp.ae_norm_le_norm_top u)
  have hΦ_bd : ∀ t ∈ Ioc a b, ∀ τ ∈ Ioc (0 : ℝ) 1, |Φ t τ| ≤ C₁ * ((1 + Λ) * C₁) := by
    intro t ht τ hτ
    have ht_icc : t ∈ unitIcc := subInterval_subset j (Ioc_subset_Icc_self ht)
    have hτ_icc : τ ∈ unitIcc := Ioc_subset_Icc_self hτ
    dsimp only [Φ]
    rw [abs_mul]
    refine mul_le_mul (hK_bd s t hs ht_icc) ?_ (abs_nonneg _) hC₁
    refine (abs_sub _ _).trans ?_
    have hq : |interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ) t| ≤ Λ * C₁ :=
      abs_interpProjFun_le_lebesgue n r hn
        (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ) hC₁ (fun w hw ↦ hK_bd w τ hw hτ_icc) ht_icc
    linarith [hK_bd t τ ht_icc hτ_icc, hq]
  have hΦ_cont_pair : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Ioo a b ×ˢ unitIcc) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ greensPiecewiseKernel κ₁ κ₂ s p.1)
        (Ioo a b ×ˢ unitIcc) :=
      hK_cont.comp (continuous_const.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨hs, subInterval_subset j (Ioo_subset_Icc_self hp.1)⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ greensPiecewiseKernel κ₁ κ₂ p.1 p.2)
        (Ioo a b ×ˢ unitIcc) :=
      hK_cont.comp continuousOn_id
        fun p hp ↦ ⟨subInterval_subset j (Ioo_subset_Icc_self hp.1), hp.2⟩
    have h3 : ContinuousOn
        (fun p : ℝ × ℝ ↦ interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w p.2) p.1)
        (Ioo a b ×ˢ unitIcc) := by
      have heq : EqOn
          (fun p : ℝ × ℝ ↦ interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w p.2) p.1)
          (fun p : ℝ × ℝ ↦ ∑ i : Fin (2 * r + 1),
            greensPiecewiseKernel κ₁ κ₂ (collocNode n r j i) p.2 *
              (Lagrange.basis Finset.univ (collocNode n r j) i).eval p.1)
          (Ioo a b ×ˢ unitIcc) := fun p hp ↦ by
        dsimp only
        rw [interpProjFun_eq_eval_subInterpPoly _ (Ioo_subset_subIntervalPart hn j hp.1),
          subInterpPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
      refine ContinuousOn.congr ?_ heq
      refine continuousOn_sum Finset.univ
        (fun i (p : ℝ × ℝ) ↦ greensPiecewiseKernel κ₁ κ₂ (collocNode n r j i) p.2 *
          (Lagrange.basis Finset.univ (collocNode n r j) i).eval p.1)
        (Ioo a b ×ˢ unitIcc) fun i _ ↦ ?_
      exact (hK_cont.comp (continuous_const.prodMk continuous_snd).continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ Ioo a b ×ˢ unitIcc) ↦ ⟨collocNode_mem_Icc hn j i, hp.2⟩).mul
        ((Lagrange.basis Finset.univ (collocNode n r j) i).continuous.comp
          continuous_fst).continuousOn
    exact h1.mul (h2.sub h3)
  have hpt_fubini : ∀ t ∈ Ioo a b,
      greensPiecewiseKernel κ₁ κ₂ s t * (f t - interpProjFun n r hn f t) =
      ∫ τ in (0 : ℝ)..1, Φ t τ * u τ := by
    intro t ht
    have ht_icc : t ∈ unitIcc := subInterval_subset j (Ioo_subset_Icc_self ht)
    have h_diff : f t - interpProjFun n r hn f t =
        ∫ τ in (0 : ℝ)..1,
          (greensPiecewiseKernel κ₁ κ₂ t τ -
            interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ) t) * u τ := by
      have hf_t : f t = ∫ τ in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ t τ * u τ := by
        dsimp only [f]; rw [Set.projIcc_of_mem zero_le_one ht_icc, fredholmLInfToCont_apply]
      have hq_t : interpProjFun n r hn f t =
          ∫ τ in (0 : ℝ)..1,
            interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ) t * u τ := by
        rw [interpProjFun_eq_eval_subInterpPoly f (Ioo_subset_subIntervalPart hn j ht),
          subInterpPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        have hrhs : (∫ τ in (0 : ℝ)..1,
            interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ) t * u τ) =
            ∫ τ in (0 : ℝ)..1, ∑ i : Fin (2 * r + 1),
              (Polynomial.C (greensPiecewiseKernel κ₁ κ₂ (collocNode n r j i) τ) *
                Lagrange.basis Finset.univ (collocNode n r j) i).eval t * u τ := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [interpProjFun_eq_eval_subInterpPoly _ (Ioo_subset_subIntervalPart hn j ht),
            subInterpPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
            Finset.sum_mul]
        rw [hrhs]
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
        rw [intervalIntegral_finset_sum]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnode : f (collocNode n r j i) =
              ∫ τ in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ (collocNode n r j i) τ * u τ := by
            dsimp only [f]
            rw [Set.projIcc_of_mem zero_le_one (collocNode_mem_Icc hn j i),
              fredholmLInfToCont_apply]
          rw [hnode, ← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun τ _ ↦ by ring
        · intro i _
          have hKc : ContinuousOn (fun τ ↦ greensPiecewiseKernel κ₁ κ₂ (collocNode n r j i) τ)
              (uIcc 0 1) := by
            rw [uIcc_of_le zero_le_one]
            exact hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun τ hτ ↦ ⟨collocNode_mem_Icc hn j i, hτ⟩
          have hint_i : IntervalIntegrable
              (fun τ ↦ greensPiecewiseKernel κ₁ κ₂ (collocNode n r j i) τ * u τ *
                (Lagrange.basis Finset.univ (collocNode n r j) i).eval t) volume 0 1 :=
            (hu_int.continuousOn_mul hKc).mul_const _
          exact hint_i.congr fun τ _ ↦ by ring
      rw [hf_t, hq_t, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun τ _ ↦ by ring
      · have hKc : ContinuousOn (fun τ ↦ greensPiecewiseKernel κ₁ κ₂ t τ) (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          exact hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun τ hτ ↦ ⟨ht_icc, hτ⟩
        exact hu_int.continuousOn_mul hKc
      · have hKc : ContinuousOn
            (fun τ ↦ interpProjFun n r hn (fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ) t)
            (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          have hlin : ContinuousOn (fun τ ↦ ∑ i : Fin (2 * r + 1),
              greensPiecewiseKernel κ₁ κ₂ (collocNode n r j i) τ *
                (Lagrange.basis Finset.univ (collocNode n r j) i).eval t) unitIcc :=
            continuousOn_sum Finset.univ _ unitIcc fun i _ ↦
              (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
                fun τ hτ ↦ ⟨collocNode_mem_Icc hn j i, hτ⟩).mul continuousOn_const
          refine hlin.congr fun τ _ ↦ ?_
          rw [interpProjFun_eq_eval_subInterpPoly _ (Ioo_subset_subIntervalPart hn j ht),
            subInterpPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
        exact hu_int.continuousOn_mul hKc
    rw [h_diff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [Φ]; ring
  let μ_t : Measure ℝ := volume.restrict (Ioo a b)
  let μ_τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ Φ p.1 p.2 * u p.2) (μ_t.prod μ_τ) := by
    have hmeas1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (μ_t.prod μ_τ) := by
      rw [Measure.prod_restrict]
      have hsub_prod : Ioo a b ×ˢ Ioc (0 : ℝ) 1 ⊆ Ioo a b ×ˢ unitIcc :=
        Set.prod_mono Subset.rfl Ioc_subset_Icc_self
      exact (hΦ_cont_pair.mono hsub_prod).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioc)
    have hu_meas : AEStronglyMeasurable (u : ℝ → ℝ) μ_τ :=
      (Lp.aestronglyMeasurable u).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have haestr : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Φ p.1 p.2 * u p.2) (μ_t.prod μ_τ) :=
      hmeas1.mul hu_meas.comp_snd
    have hfin_t : IsFiniteMeasure μ_t := ⟨by simp [μ_t, Real.volume_Ioo]⟩
    have hfin_τ : IsFiniteMeasure μ_τ := ⟨by simp [μ_τ, Real.volume_Ioc]⟩
    refine Integrable.of_bound haestr (C₁ * ((1 + Λ) * C₁) * ‖u‖) ?_
    have hmk_meas : MeasurableSet {p : ℝ × ℝ | ‖haestr.mk _ p‖ ≤ C₁ * ((1 + Λ) * C₁) * ‖u‖} :=
      haestr.stronglyMeasurable_mk.norm.measurableSet_le stronglyMeasurable_const
    have hae_mk : ∀ᵐ p ∂(μ_t.prod μ_τ), ‖haestr.mk _ p‖ ≤ C₁ * ((1 + Λ) * C₁) * ‖u‖ := by
      rw [Measure.ae_prod_iff_ae_ae hmk_meas]
      have hae_eq := Measure.ae_ae_of_ae_prod haestr.ae_eq_mk
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_eq] with t ht hae_t
      have ht_ioc : t ∈ Ioc a b := Ioo_subset_Ioc_self ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_u, hae_t] with τ hτ htu heq
      rw [← heq, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hΦ_bd t ht_ioc τ hτ) htu (abs_nonneg _) (by positivity)
    filter_upwards [haestr.ae_eq_mk, hae_mk] with p heq hp
    rwa [heq]
  have hcell_eq :
      (∫ t in a..b, greensPiecewiseKernel κ₁ κ₂ s t * (f t - interpProjFun n r hn f t)) =
      ∫ τ in Ioc (0 : ℝ) 1, (∫ t in a..b, Φ t τ) * u τ := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    have hcongr1 :
        (∫ t in Ioo a b, greensPiecewiseKernel κ₁ κ₂ s t * (f t - interpProjFun n r hn f t)) =
        ∫ t in Ioo a b, ∫ τ in Ioc (0 : ℝ) 1, Φ t τ * u τ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hpt_fubini t ht, intervalIntegral.integral_of_le zero_le_one]
    rw [hcongr1, MeasureTheory.integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    rw [integral_mul_const, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hint_outer : Integrable (fun τ ↦ (∫ t in a..b, Φ t τ) * u τ) μ_τ := by
    refine hprod_int.integral_prod_right.congr (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [integral_mul_const, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  rw [hcell_eq, ← Real.norm_eq_abs,
    ← MeasureTheory.integral_add_compl (measurableSet_Ioo (a := a) (b := b)) hint_outer]
  have hstrip : ‖∫ τ in Ioo a b, (∫ t in a..b, Φ t τ) * u τ ∂μ_τ‖ ≤
      (1 + Λ) * C₁ ^ 2 * (meshStep n) ^ 3 * ‖u‖ := by
    rw [Measure.restrict_restrict measurableSet_Ioo]
    have hsub_meas : volume.real (Ioo a b ∩ Ioc (0 : ℝ) 1) ≤ meshStep n := by
      refine (measureReal_mono inter_subset_left (by simp [Real.volume_Ioo])).trans_eq ?_
      simp [Measure.real, Real.volume_Ioo, hba, hh]
    let m : ℝ := (a + b) / 2
    have hm_sub : m ∈ subInterval n j := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_icc : m ∈ unitIcc := subInterval_subset j hm_sub
    have hae_s : ∀ᵐ τ ∂volume.restrict (Ioo a b ∩ Ioc (0 : ℝ) 1),
        ‖(∫ t in a..b, Φ t τ) * u τ‖ ≤ ((1 + Λ) * C₁ ^ 2 * (meshStep n) ^ 2) * ‖u‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter measurableSet_Ioc),
        ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hae_u] with τ hτ htu
      have hτ_icc : τ ∈ unitIcc := Ioc_subset_Icc_self hτ.2
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ htu (abs_nonneg _) (by positivity)
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * ((1 + Λ) * C₁ * meshStep n)) fun t ht ↦ ?_).trans ?_
      · rw [uIoc_of_le hab.le] at ht
        have ht_icc : t ∈ unitIcc := subInterval_subset j (Ioc_subset_Icc_self ht)
        have ht_part : t ∈ subIntervalPart n hn j := Ioc_subset_subIntervalPart hn j ht
        rw [Real.norm_eq_abs]
        dsimp only [Φ]
        rw [abs_mul]
        refine mul_le_mul (hK_bd s t hs ht_icc) ?_ (abs_nonneg _) hC₁
        let g : ℝ → ℝ := fun w ↦ greensPiecewiseKernel κ₁ κ₂ w τ
        let g_cut : ℝ → ℝ := fun w ↦ g (Set.projIcc a b hab.le w) - g m
        have hg_cut_bd : ∀ w ∈ unitIcc, |g_cut w| ≤ C₁ * meshStep n := by
          intro w _
          have hw_sub : (Set.projIcc a b hab.le w : ℝ) ∈ subInterval n j :=
            (Set.projIcc a b hab.le w).2
          have hw_icc : (Set.projIcc a b hab.le w : ℝ) ∈ unitIcc := subInterval_subset j hw_sub
          refine (abs_greensKernel_fst_sub_le hκ hw_icc hm_icc hτ_icc).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hC₁
          rw [abs_le]; constructor <;> dsimp [m] <;> linarith [hw_sub.1, hw_sub.2, hba]
        have hq_cut : interpProjFun n r hn (fun w ↦ g w - g m) t =
            interpProjFun n r hn g_cut t := by
          rw [interpProjFun_eq_eval_subInterpPoly _ ht_part,
            interpProjFun_eq_eval_subInterpPoly _ ht_part,
            subInterpPoly_def, subInterpPoly_def]
          congr 2; funext i
          dsimp only [g_cut]
          rw [Set.projIcc_of_mem hab.le (collocNode_mem_subInterval hn j i)]
        have hconst_sub : g t - interpProjFun n r hn g t =
            (g t - g m) - interpProjFun n r hn g_cut t := by
          rw [← hq_cut, interpProjFun_eq_eval_subInterpPoly g ht_part,
            interpProjFun_eq_eval_subInterpPoly (fun w ↦ g w - g m) ht_part,
            subInterpPoly_def, subInterpPoly_def,
            Lagrange.interpolate_apply, Lagrange.interpolate_apply,
            Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
          simp_rw [Polynomial.eval_mul, Polynomial.eval_C, sub_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, sum_lagrange_basis_collocNode_eq_one n r hn j t, mul_one]
          ring
        have hgm_t : |g t - g m| ≤ C₁ * meshStep n := by
          refine (abs_greensKernel_fst_sub_le hκ ht_icc hm_icc hτ_icc).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hC₁
          rw [abs_le]; constructor <;> dsimp [m] <;> linarith [ht.1, ht.2, hba]
        have hq_bd : |interpProjFun n r hn g_cut t| ≤ Λ * (C₁ * meshStep n) :=
          abs_interpProjFun_le_lebesgue n r hn g_cut (by positivity) hg_cut_bd ht_icc
        change |g t - interpProjFun n r hn g t| ≤ _
        rw [hconst_sub]
        linarith [abs_sub (g t - g m) (interpProjFun n r hn g_cut t), hgm_t, hq_bd]
      · rw [abs_of_pos (sub_pos.mpr hab), hba]
        exact le_of_eq (by ring)
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Ioo])))
      hae_s).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    calc volume.real (Ioo a b ∩ Ioc (0 : ℝ) 1) * ((1 + Λ) * C₁ ^ 2 * (meshStep n) ^ 2 * ‖u‖)
        ≤ meshStep n * ((1 + Λ) * C₁ ^ 2 * (meshStep n) ^ 2 * ‖u‖) :=
          mul_le_mul_of_nonneg_right hsub_meas (by positivity)
      _ = (1 + Λ) * C₁ ^ 2 * (meshStep n) ^ 3 * ‖u‖ := by ring
  have hcompl : ‖∫ τ in (Ioo a b)ᶜ, (∫ t in a..b, Φ t τ) * u τ ∂μ_τ‖ ≤
      C_cell * C₁ ^ 2 * (meshStep n) ^ 3 * ‖u‖ := by
    rw [Measure.restrict_restrict measurableSet_Ioo.compl]
    have hsub_meas : volume.real ((Ioo a b)ᶜ ∩ Ioc (0 : ℝ) 1) ≤ 1 := by
      refine (measureReal_mono inter_subset_right (by simp [Real.volume_Ioc])).trans_eq ?_
      simp [Measure.real, Real.volume_Ioc]
    have hae_c : ∀ᵐ τ ∂volume.restrict ((Ioo a b)ᶜ ∩ Ioc (0 : ℝ) 1),
        ‖(∫ t in a..b, Φ t τ) * u τ‖ ≤ (C_cell * C₁ ^ 2 * (meshStep n) ^ 3) * ‖u‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.compl.inter measurableSet_Ioc),
        ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hae_u] with τ hτ htu
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ htu (abs_nonneg _) (by positivity)
      exact abs_integral_off_cell_kernel_le hκ hn hs (Ioc_subset_Icc_self hτ.2) j hs_not hτ.1
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Ioc])))
      hae_c).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    calc volume.real ((Ioo a b)ᶜ ∩ Ioc (0 : ℝ) 1) * (C_cell * C₁ ^ 2 * (meshStep n) ^ 3 * ‖u‖)
        ≤ 1 * (C_cell * C₁ ^ 2 * (meshStep n) ^ 3 * ‖u‖) :=
          mul_le_mul_of_nonneg_right hsub_meas (by positivity)
      _ = C_cell * C₁ ^ 2 * (meshStep n) ^ 3 * ‖u‖ := one_mul _
  refine (norm_add_le _ _).trans ((add_le_add hstrip hcompl).trans ?_)
  exact le_of_eq (by ring)

/-- Uniform `O(h^2)` operator-norm bound `‖K (I - Q_n) K‖ ≤ C h^2` on `L^\infty([0, 1])`. -/
theorem norm_fredholmLInfOp_mul_sub_interpProj_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    ∃ C_prod > 0, ∀ (n : ℕ) (hn : 1 ≤ n),
      ‖fredholmLInfOp hκ * ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) *
          fredholmLInfOp hκ‖ ≤ C_prod * (meshStep n) ^ 2 := by
  let C₁ : ℝ := greensKernelConst r κ₁ κ₂
  let Λ : ℝ := Lagrange.lebesgueConstant 0 1 (refNode r)
  let C_cell : ℝ := if hr0 : r = 0 then 2 else
    Classical.choose (exists_subInterpPoly_error_const r 2 (by norm_num) (by omega))
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  have hΛ : 0 ≤ Λ := Lagrange.lebesgueConstant_nonneg 0 1 (refNode r)
  have hC_cell_nn : 0 ≤ C_cell := by
    dsimp only [C_cell]; split_ifs with hr0
    · norm_num
    · exact (Classical.choose_spec
        (exists_subInterpPoly_error_const r 2 (by norm_num) (by omega))).1.le
  refine ⟨(1 + Λ) * C₁ ^ 2 + ((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) + 1, by positivity,
    fun n hn ↦ ?_⟩
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    fredholmLInfOp_apply, fredholmLInfOp_apply,
    norm_unitContToLInf, ContinuousMap.norm_le _ (by positivity)]
  intro s
  let x : C(unitIcc, ℝ) := fredholmLInfToCont hκ u
  let f : ℝ → ℝ := fun t ↦ x (Set.projIcc 0 1 zero_le_one t)
  have hu_int : IntervalIntegrable (u : ℝ → ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
    exact ((Lp.memLp u).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn
  have hae_u : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) 1), |u τ| ≤ ‖u‖ :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (Lp.ae_norm_le_norm_top u)
  have hf_lip : ∀ t₁ t₂ : ℝ, t₁ ∈ unitIcc → t₂ ∈ unitIcc →
      |f t₁ - f t₂| ≤ (C₁ * ‖u‖) * |t₁ - t₂| := by
    intro t₁ t₂ ht₁ ht₂
    have hK1 : ContinuousOn (fun τ ↦ greensPiecewiseKernel κ₁ κ₂ t₁ τ) unitIcc :=
      (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hτ ↦ ⟨ht₁, hτ⟩
    have hK2 : ContinuousOn (fun τ ↦ greensPiecewiseKernel κ₁ κ₂ t₂ τ) unitIcc :=
      (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hτ ↦ ⟨ht₂, hτ⟩
    have hsub_eq : f t₁ - f t₂ = ∫ τ in (0 : ℝ)..1,
        (greensPiecewiseKernel κ₁ κ₂ t₁ τ - greensPiecewiseKernel κ₁ κ₂ t₂ τ) * u τ := by
      dsimp only [f, x]
      rw [Set.projIcc_of_mem zero_le_one ht₁, Set.projIcc_of_mem zero_le_one ht₂,
        fredholmLInfToCont_apply, fredholmLInfToCont_apply,
        ← intervalIntegral.integral_sub
          (hu_int.continuousOn_mul (by simpa [uIcc_of_le zero_le_one] using hK1))
          (hu_int.continuousOn_mul (by simpa [uIcc_of_le zero_le_one] using hK2))]
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hsub_eq, ← Real.norm_eq_abs, intervalIntegral.integral_of_le zero_le_one]
    have hae : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖(greensPiecewiseKernel κ₁ κ₂ t₁ τ - greensPiecewiseKernel κ₁ κ₂ t₂ τ) * u τ‖ ≤
          (C₁ * |t₁ - t₂|) * ‖u‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_u] with τ hτ htu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_greensKernel_fst_sub_le hκ ht₁ ht₂ (Ioc_subset_Icc_self hτ))
        htu (abs_nonneg _) (mul_nonneg hC₁ (abs_nonneg _))
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
    exact le_of_eq (by ring)
  have heval : fredholmLInfToCont hκ
      (((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) (unitContToLInf x)) s =
      ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * (f t - interpProjFun n r hn f t) := by
    rw [fredholmLInfToCont_apply]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_sub := unitContToLInf_sub_interpProj_ae_eq (r := r) hn x
    have hae_ioc := (ae_restrict_iff' measurableSet_Icc).mp hae_sub
    filter_upwards [hae_ioc] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    rw [ht (Ioc_subset_Icc_self hmem)]
  have hK_bd : ∀ t ∈ unitIcc, |greensPiecewiseKernel κ₁ κ₂ s.1 t| ≤ C₁ := by
    intro t ht
    have hbd0 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (Nat.zero_le _)
    rcases le_total t s.1 with hts | hst
    · rw [greensPiecewiseKernel_of_le κ₁ κ₂ hts]
      simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (s.1, t) ⟨ht.1, hts, s.2.2⟩
    · rcases eq_or_lt_of_le hst with rfl | hlt
      · rw [greensPiecewiseKernel_diag]
        simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (s.1, s.1) ⟨s.2.1, le_rfl, s.2.2⟩
      · rw [greensPiecewiseKernel_of_gt κ₁ κ₂ hlt]
        simpa [partialDerivWithin2D_zero_zero] using hbd0.2 (s.1, t) ⟨s.2.1, hst, ht.2⟩
  have hint_tot : IntervalIntegrable
      (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t * (f t - interpProjFun n r hn f t))
      volume 0 1 := by
    have hK_cont : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t) unitIcc :=
      (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨s.2, ht⟩
    have hf_int : IntervalIntegrable f volume 0 1 :=
      (x.continuous.comp continuous_projIcc).intervalIntegrable 0 1
    have hmemLp := memLp_cont_unitIcc x
    have hq_ae := interpProjLInf_eq_of_continuousOn n r hn
      (x.continuous.comp continuous_projIcc).continuousOn hmemLp
    have hq_int : IntervalIntegrable (interpProjFun n r hn f) volume 0 1 := by
      have hu_int : IntervalIntegrable (interpProjLInf n r hn (hmemLp.toLp f)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
          ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
        exact ((Lp.memLp _).integrable le_top).integrableOn
      refine hu_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      have hae_ioc := (ae_restrict_iff' measurableSet_Icc).mp hq_ae
      filter_upwards [hae_ioc] with t ht hmem
      rw [uIoc_of_le zero_le_one] at hmem
      exact ht (Ioc_subset_Icc_self hmem)
    exact (hf_int.sub hq_int).continuousOn_mul (by simpa [uIcc_of_le zero_le_one] using hK_cont)
  rw [Real.norm_eq_abs, heval, integral_unitIcc_eq_sum_subInterval hn hint_tot]
  obtain ⟨i, hi, -⟩ := exists_unique_mem_subIntervalPart hn s.2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : |∫ t in gridPt n i.1..gridPt n (i.1 + 1),
      greensPiecewiseKernel κ₁ κ₂ s.1 t * (f t - interpProjFun n r hn f t)| ≤
      (1 + Λ) * C₁ ^ 2 * (meshStep n) ^ 2 * ‖u‖ := by
    have hle := (gridPt_lt_succ hn i.1).le
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₁ * ((1 + Λ) * (C₁ * ‖u‖) * meshStep n)) fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le hle] at ht
      have ht_part : t ∈ subIntervalPart n hn i := Ioc_subset_subIntervalPart hn i ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK_bd t (subInterval_subset i (Ioc_subset_Icc_self ht)))
        (abs_sub_interpProjFun_lip_le hn (by positivity) hf_lip ht_part)
        (abs_nonneg _) hC₁
    · rw [abs_of_pos (sub_pos.mpr (gridPt_lt_succ hn i.1)), gridPt_succ, add_sub_cancel_left]
      exact le_of_eq (by ring)
  have hoff : |∑ j ∈ Finset.univ.erase i, ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      greensPiecewiseKernel κ₁ κ₂ s.1 t * (f t - interpProjFun n r hn f t)| ≤
      ((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 2 * ‖u‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦
        ((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 3 * ‖u‖) fun j hj ↦ ?_).trans ?_)
    · have hs_not_part : s.1 ∉ subIntervalPart n hn j := Set.disjoint_left.mp
        (pairwiseDisjoint_subIntervalPart hn (mem_univ i) (mem_univ j)
          (Finset.ne_of_mem_erase hj).symm) hi
      have hs_not_oo : s.1 ∉ Ioo (gridPt n j.1) (gridPt n (j.1 + 1)) :=
        fun h ↦ hs_not_part (Ioo_subset_subIntervalPart hn j h)
      exact abs_integral_cell_kernel_comp_le hκ hn u s.2 j hs_not_oo
    · simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hn_mul : (n : ℝ) * meshStep n = 1 := by
        rw [meshStep_def]; exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))
      have h32 : (n : ℝ) * (((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 3 * ‖u‖) =
          ((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 2 * ‖u‖ := by
        calc (n : ℝ) * (((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 3 * ‖u‖)
            = ((n : ℝ) * meshStep n) *
                (((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 2 * ‖u‖) := by
              rw [show (3 : ℕ) = 2 + 1 by omega, pow_succ]; ring
          _ = 1 * (((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 2 * ‖u‖) := by
              rw [hn_mul]
          _ = ((1 + Λ) * C₁ ^ 2 + C_cell * C₁ ^ 2) * (meshStep n) ^ 2 * ‖u‖ := one_mul _
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq h32
  refine (abs_add_le _ _).trans ((add_le_add hdiag hoff).trans ?_)
  have hnonneg : 0 ≤ (meshStep n) ^ 2 * ‖u‖ := by positivity
  nlinarith

end Papers.arxiv_2602_16191

end
