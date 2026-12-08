module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.HydrodynamicIdentities
public import Papers.arxiv_2606_01358.LinearizedOperator

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.CollisionalClassification
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.KineticWaveProperties
import Papers.arxiv_2606_01358.ResonantSets
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# $L^2(\mathbb{T})$ Linearized FPUT Operator, Dirichlet Form, and Kernel

Formalizes the $L^2(\mathbb{T})$ theory of the linearized FPUT collision operator
$L = -A - K_1 + 2K_2$ from Section 8.3 (`\label{sectionfirstproperties}`, lines 2712–2753) of
Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory of oscillator
chains* (`arXiv:2606.01358v1`), under standard Lean axioms (see `LinearizedSemigroup` for the
semigroup $e^{tL}$ and the sign discrepancy in $F^-$):

* Public four-phonon involution identities (`lintegral_fputWeight_involution`,
  `integrable_fputWeight_involution_iff`, `integral_fputWeight_involution`) swapping
  $(\xi_0, \xi_2) \leftrightarrow (\xi_1, \xi_3)$.
* Bounded self-adjoint $L^2(\mathbb{T})$ realizations `fputLinearizedMultOpLp`,
  `fputLinearizedK2Lp`, `fputLinearizedK1Lp`, `fputLinearizedKLp`, and `fputLinearizedOpLp`,
  matching `fputLinearizedOp` almost everywhere.
* Exact four-way Dirichlet form `inner_fputLinearizedOpLp_eq`, nonpositivity
  `inner_fputLinearizedOpLp_nonpos`, and kernel characterization `ker_fputLinearizedOpLp_eq_span`.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal InnerProductSpace ContDiff

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosLinOpL2 : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoLinOpL2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Resonant Weight Involution $(\xi_0, \xi_2) \leftrightarrow (\xi_1, \xi_3)$ -/

section WeightInvolution

private def fputWeight (ξ₀ ξ₂ : T) : ℝ :=
  fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
    fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)

private lemma fputWeight_nonneg (ξ₀ ξ₂ : T) : 0 ≤ fputWeight ξ₀ ξ₂ := (fputWeight_le ξ₀ ξ₂).1
private lemma fputWeight_le_one (ξ₀ ξ₂ : T) : fputWeight ξ₀ ξ₂ ≤ 1 := (fputWeight_le ξ₀ ξ₂).2
private lemma fputWeight_comm (ξ₀ ξ₂ : T) : fputWeight ξ₀ ξ₂ = fputWeight ξ₂ ξ₀ := by
  dsimp only [fputWeight]
  rw [fputFourthFreq_eq_swap ξ₀ ξ₂, fputFourthFreq_eq_swap ξ₂ ξ₀, fputDenominatorPlus_comm ξ₀ ξ₂]
  ring

private lemma measurable_fputResonantMap_uncurry :
    Measurable (Function.uncurry fputResonantMap) :=
  measurable_uncurry_fputResonantMap

private lemma measurable_fputFourthFreq_uncurry :
    Measurable (Function.uncurry fputFourthFreq) :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    measurable_fputResonantMap_uncurry.comp measurable_swap

private lemma qmp_fputFourthFreq :
    QuasiMeasurePreserving (Function.uncurry fputFourthFreq) (Measure.prod μB μB) μB :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    quasiMeasurePreserving_fputResonantMap.comp
      Measure.measurePreserving_swap.quasiMeasurePreserving

private lemma measurable_fputWeight_uncurry : Measurable (Function.uncurry fputWeight) := by
  have hm1 := measurable_fputResonantMap_uncurry; have hm3 := measurable_fputFourthFreq_uncurry
  have hden : Measurable (Function.uncurry fputDenominatorPlus) := by
    have hm0 : Measurable (fun p : T × T ↦ toIcoTwoPi p.1 / 2) :=
      (measurable_toIcoTwoPi.comp measurable_fst).div_const 2
    have hm2 : Measurable (fun p : T × T ↦ toIcoTwoPi p.2 / 2) :=
      (measurable_toIcoTwoPi.comp measurable_snd).div_const 2
    rw [show Function.uncurry fputDenominatorPlus = fun p : T × T ↦
        (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 +
          4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
      funext fun ⟨_, _⟩ ↦ fputDenominatorPlus_def _ _]
    fun_prop
  have hmω := measurable_fputDispersion
  change Measurable fun p : T × T ↦ fputWeight p.1 p.2; dsimp only [fputWeight]; fun_prop

private def fputTri : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 2 * Real.pi}
private def fputTri' : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 2 * Real.pi}

private lemma fputTri_open : IsOpen fputTri :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))

private lemma fputTri'_open : IsOpen fputTri' :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

private lemma fputTri_union_eq :
    (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) =ᵐ[volume] fputTri ∪ fputTri' := by
  refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun q hq ↦ ?_) measure_empty⟩
  · have hsub : (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) \ (fputTri ∪ fputTri') ⊆
        {q : ℝ × ℝ | q.1 = q.2} := by
      rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
      rcases lt_trichotomy a b with h | h | h
      · exact absurd (Or.inr ⟨ha.1, h, hb.2⟩) hnot
      · exact h
      · exact absurd (Or.inl ⟨hb.1, h, ha.2⟩) hnot
    refine measure_mono_null hsub ?_
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    simp [Set.preimage]
  · rcases hq with ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, hnot⟩
    · exact hnot ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩
    · exact hnot ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩

private def fputPhi (q : ℝ × ℝ) : ℝ × ℝ :=
  (fputBranchGt q.1 q.2 + 2 * Real.pi, q.1 + fputBranchGt q.1 q.2 - q.2)

private def fputPhiDeriv (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (fderiv ℝ fputBranchGt.uncurry q).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ + fderiv ℝ fputBranchGt.uncurry q) -
      ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma fputPhi_tri_props {q : ℝ × ℝ} (hq : q ∈ fputTri) :
    fputPhi q ∈ fputTri ∧ fputPhi (fputPhi q) = q ∧
      HasFDerivWithinAt fputPhi (fputPhiDeriv q) fputTri q ∧
      |(fputPhiDeriv q).det| * fputWeight ((fputPhi q).1 : T) ((fputPhi q).2 : T) =
        fputWeight (q.1 : T) (q.2 : T) ∧
      fputResonantMap (q.1 : T) (q.2 : T) = ((fputPhi q).1 : T) ∧
      fputFourthFreq (q.1 : T) (q.2 : T) = ((fputPhi q).2 : T) ∧
      fputResonantMap ((fputPhi q).1 : T) ((fputPhi q).2 : T) = (q.1 : T) ∧
      fputFourthFreq ((fputPhi q).1 : T) ((fputPhi q).2 : T) = (q.2 : T) := by
  rcases q with ⟨x₀, x₂⟩
  set x₁ := fputBranchGt x₀ x₂ + 2 * Real.pi; set x₃ := x₀ + fputBranchGt x₀ x₂ - x₂
  have hb := fputBranchGt_bounds_on_triangle hq.1 hq.2.1 hq.2.2
  have hx₁ : x₁ ∈ Ioo 0 (2 * Real.pi) := ⟨hq.1.trans hb.1.1, hb.1.2⟩
  have hx₃ : x₃ ∈ Ioo 0 (2 * Real.pi) := ⟨hb.2.1, hb.2.2.trans hq.2.2⟩
  have hlt13 : x₃ < x₁ := by dsimp [x₁, x₃]; linarith [hq.1, hq.2.2]
  have hξ₀ : toIcoTwoPi (x₀ : T) = x₀ := toIcoTwoPi_coe_of_mem ⟨(hq.1.trans hq.2.1).le, hq.2.2⟩
  have hξ₂ : toIcoTwoPi (x₂ : T) = x₂ := toIcoTwoPi_coe_of_mem ⟨hq.1.le, hq.2.1.trans hq.2.2⟩
  have hξ₁ : toIcoTwoPi (x₁ : T) = x₁ := toIcoTwoPi_coe_of_mem ⟨hx₁.1.le, hx₁.2⟩
  have hξ₃ : toIcoTwoPi (x₃ : T) = x₃ := toIcoTwoPi_coe_of_mem ⟨hx₃.1.le, hx₃.2⟩
  have hm1 : fputResonantMap (x₀ : T) (x₂ : T) = (x₁ : T) := by
    rw [fputResonantMap_def, hξ₀, hξ₂, ← fputBranchGt_eq_fputResonantReal hq.2.1.le]
    dsimp only [x₁]; rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hm3 : fputFourthFreq (x₀ : T) (x₂ : T) = (x₃ : T) := by
    rw [fputFourthFreq_def, hm1]; dsimp only [x₁, x₃]
    simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have heff_inv : ((x₁ : T), (x₀ : T), (x₃ : T), (x₂ : T)) ∈
      effectiveCubicResonantSet fputDispersion := by
    rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet]
    simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
      one_smul, neg_one_mul, one_mul]
    have hcons := fputResonantMap_energy_conservation (x₀ : T) (x₂ : T); rw [hm1, hm3] at hcons
    refine ⟨⟨by
      dsimp only [x₁, x₃]
      simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      abel, by linarith⟩, ?_⟩
    rintro (⟨h31, _⟩ | ⟨h30, _⟩)
    · have := congrArg toIcoTwoPi h31; rw [hξ₃, hξ₁] at this; linarith
    · have := congrArg toIcoTwoPi h30; rw [hξ₃, hξ₀] at this; linarith [hb.2.2]
  have hm1' : fputResonantMap (x₁ : T) (x₃ : T) = (x₀ : T) := by
    rw [effectiveCubicResonantSet_fputDispersion_eq] at heff_inv
    rcases heff_inv with ⟨⟨p₀, p₂⟩, _, hEq⟩
    obtain ⟨rfl, h1, rfl, _⟩ := by simpa [Prod.ext_iff] using hEq
    exact h1
  have hm3' : fputFourthFreq (x₁ : T) (x₃ : T) = (x₂ : T) := by
    rw [fputFourthFreq_def, hm1']; dsimp only [x₁, x₃]
    simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
    abel
  have hb_inv := fputBranchGt_bounds_on_triangle hx₃.1 hlt13 hx₁.2
  have hinv1 : fputBranchGt x₁ x₃ + 2 * Real.pi = x₀ := by
    have hcoe : ((fputBranchGt x₁ x₃ + 2 * Real.pi : ℝ) : T) = (x₀ : T) := by
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero,
        fputBranchGt_eq_fputResonantReal hlt13.le, ← hξ₁, ← hξ₃, ← fputResonantMap_def, hm1']
    have ht := congrArg toIcoTwoPi hcoe
    rwa [toIcoTwoPi_coe_of_mem ⟨(hx₃.1.trans hb_inv.1.1).le, hb_inv.1.2⟩, hξ₀] at ht
  have hinv2 : x₁ + fputBranchGt x₁ x₃ - x₃ = x₂ := by dsimp [x₁, x₃] at hinv1 ⊢; linarith
  set A := (x₀ - x₂) / 4; set B := (x₀ + x₂) / 4; set u := Real.tan A * Real.cos B
  have hcA : 0 < Real.cos A :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [A]; linarith [Real.pi_pos], by dsimp [A]; linarith⟩
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi (by dsimp [A]; linarith)
    (by dsimp [A]; linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi (by dsimp [B]; linarith)
    (by dsimp [B]; linarith)
  have hhp := mem_fputSmoothDom_of_triangle hq.1 hq.2.1 hq.2.2
  have hu_lt : |u| < 1 := by
    have h := hhp; rw [fputSmoothDom_def, Set.mem_ofPred] at h; exact h.2.2
  have h1u : 1 - u ^ 2 = fputDenominatorPlus (x₀ : T) (x₂ : T) / (4 * Real.cos A ^ 2) := by
    rw [fputDenominatorPlus_eq_four_mul_cos_sq_sub, hξ₀, hξ₂,
      show (x₂ - x₀) / 4 = -A by dsimp [A]; ring, Real.cos_neg, Real.sin_neg, neg_sq]
    dsimp [u, B]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcA.ne']
  have hsq1u : Real.sqrt (1 - u ^ 2) =
      Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) / (2 * Real.cos A) := by
    rw [h1u, Real.sqrt_div (fputDenominatorPlus_pos _ _).le,
      show 4 * Real.cos A ^ 2 = (2 * Real.cos A) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hF13 : fputDenominatorPlus (x₁ : T) (x₃ : T) = 4 * Real.sin A ^ 2 * Real.sin B ^ 2 := by
    rw [fputDenominatorPlus_eq_four_mul_cos_sq_sub, hξ₁, hξ₃,
      show (x₃ - x₁) / 4 = A - Real.pi / 2 by dsimp [x₁, x₃, A]; ring,
      show (x₁ + x₃) / 4 = Real.arcsin u + Real.pi / 2 by
        dsimp [x₁, x₃, u, A, B]; rw [fputBranchGt_def]; ring,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_add_pi_div_two, neg_sq, neg_sq,
      Real.sin_arcsin (abs_le.mp hu_lt.le).1 (abs_le.mp hu_lt.le).2]
    dsimp [u]; rw [Real.tan_eq_sin_div_cos]
    rw [show 4 * Real.sin A ^ 2 - 4 * Real.cos A ^ 2 * (Real.sin A / Real.cos A * Real.cos B) ^ 2 =
        4 * Real.sin A ^ 2 * (1 - Real.cos B ^ 2) by field_simp [hcA.ne']]
    linear_combination -4 * Real.sin A ^ 2 * Real.sin_sq_add_cos_sq B
  have hcd := ((contDiffAt_fputBranchGt hhp 1).differentiableAt one_ne_zero).hasFDerivAt
  have hfd : HasFDerivWithinAt fputPhi (fputPhiDeriv (x₀, x₂)) fputTri (x₀, x₂) :=
    ((hcd.add_const (2 * Real.pi)).prodMk
      ((hasFDerivAt_fst.add hcd).sub hasFDerivAt_snd)).hasFDerivWithinAt
  have hd1 : fderiv ℝ fputBranchGt.uncurry (x₀, x₂) (1, 0) =
      deriv (fun x ↦ fputBranchGt x x₂) x₀ :=
    ((hcd.comp x₀ (hasFDerivAt_prodMk_left x₀ x₂)).hasDerivAt.congr_deriv (by simp)).deriv.symm
  have hd2 : fderiv ℝ fputBranchGt.uncurry (x₀, x₂) (0, 1) =
      deriv (fun y ↦ fputBranchGt x₀ y) x₂ :=
    ((hcd.comp x₂ (hasFDerivAt_prodMk_right x₀ x₂)).hasDerivAt.congr_deriv (by simp)).deriv.symm
  have hdet : (fputPhiDeriv (x₀, x₂)).det = -deriv (fun x ↦ fputBranchGt x x₂) x₀ -
      deriv (fun y ↦ fputBranchGt x₀ y) x₂ := by
    change LinearMap.det (fputPhiDeriv (x₀, x₂)).toLinearMap = _; rw [LinearMap.det_finTwoProd]
    simp only [ContinuousLinearMap.coe_coe, fputPhiDeriv, ContinuousLinearMap.prod_apply,
      sub_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hd1, hd2]
    ring
  have hF02_pos := Real.sqrt_pos.mpr (fputDenominatorPlus_pos (x₀ : T) (x₂ : T))
  have hF13_pos := Real.sqrt_pos.mpr (fputDenominatorPlus_pos (x₁ : T) (x₃ : T))
  have hjac : |(fputPhiDeriv (x₀, x₂)).det| =
      Real.sqrt (fputDenominatorPlus (x₁ : T) (x₃ : T)) /
        Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) := by
    have hmul : (fputPhiDeriv (x₀, x₂)).det * Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) =
        Real.sqrt (fputDenominatorPlus (x₁ : T) (x₃ : T)) := by
      rw [hdet, (hasDerivAt_fputBranchGt_fst hhp).deriv, (hasDerivAt_fputBranchGt_snd hhp).deriv]
      change (-(-1 / 2 + (Real.cos B / Real.cos A ^ 2 - Real.tan A * Real.sin B) /
          (2 * Real.sqrt (1 - u ^ 2))) -
        (1 / 2 + (-Real.cos B / Real.cos A ^ 2 - Real.tan A * Real.sin B) /
          (2 * Real.sqrt (1 - u ^ 2)))) * Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) = _
      rw [hsq1u, hF13, show 4 * Real.sin A ^ 2 * Real.sin B ^ 2 =
          (2 * Real.sin A * Real.sin B) ^ 2 by ring,
        Real.sqrt_sq (by positivity), Real.tan_eq_sin_div_cos]
      field_simp [hcA.ne', hF02_pos.ne']; ring
    rw [eq_div_iff hF02_pos.ne', abs_of_nonneg (div_nonneg hF13_pos.le hF02_pos.le |>.trans_eq
      ((eq_div_iff hF02_pos.ne').mpr hmul).symm)]; exact hmul
  have hw : |(fputPhiDeriv (x₀, x₂)).det| * fputWeight (x₁ : T) (x₃ : T) =
      fputWeight (x₀ : T) (x₂ : T) := by
    rw [hjac]; dsimp only [fputWeight]; rw [hm1', hm3', hm1, hm3]; field_simp [hF13_pos.ne']
  exact ⟨⟨hx₃.1, hlt13, hx₁.2⟩, Prod.ext hinv1 hinv2, hfd, hw, hm1, hm3, hm1', hm3'⟩

private lemma fputPhi_img_tri : fputPhi '' fputTri = fputTri :=
  Set.Subset.antisymm (by rintro _ ⟨q, hq, rfl⟩; exact (fputPhi_tri_props hq).1)
    fun q hq ↦ ⟨fputPhi q, (fputPhi_tri_props hq).1, (fputPhi_tri_props hq).2.1⟩

private lemma fputPhi_injOn_tri : InjOn fputPhi fputTri := fun q₁ hq₁ q₂ hq₂ heq ↦ by
  rw [← (fputPhi_tri_props hq₁).2.1, ← (fputPhi_tri_props hq₂).2.1, heq]

private lemma lintegral_fputWeight_tri (F : T × T × T × T → ℝ≥0∞) :
    ∫⁻ q in fputTri, F ((q.1 : T), fputResonantMap (q.1 : T) (q.2 : T), (q.2 : T),
        fputFourthFreq (q.1 : T) (q.2 : T)) * ENNReal.ofReal (fputWeight (q.1 : T) (q.2 : T)) =
      ∫⁻ q in fputTri, F (fputResonantMap (q.1 : T) (q.2 : T), (q.1 : T),
        fputFourthFreq (q.1 : T) (q.2 : T), (q.2 : T)) *
        ENNReal.ofReal (fputWeight (q.1 : T) (q.2 : T)) := by
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure volume volume
  conv_rhs => rw [← fputPhi_img_tri]
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    fputTri_open.measurableSet (fun q hq ↦ (fputPhi_tri_props hq).2.2.1) fputPhi_injOn_tri
    (fun q : ℝ × ℝ ↦ F (fputResonantMap (q.1 : T) (q.2 : T), (q.1 : T),
      fputFourthFreq (q.1 : T) (q.2 : T), (q.2 : T)) *
      ENNReal.ofReal (fputWeight (q.1 : T) (q.2 : T)))]
  refine setLIntegral_congr_fun fputTri_open.measurableSet fun q hq ↦ ?_
  have ⟨_, _, _, hw, hm1, hm3, hm1', hm3'⟩ := fputPhi_tri_props hq
  rw [← mul_assoc, mul_comm (ENNReal.ofReal |(fputPhiDeriv q).det|), mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), hw, hm1', hm3', hm1, hm3]

/-- Four-phonon resonant involution $(\xi_0, \xi_2) \leftrightarrow (\xi_1, \xi_3)$ for Lebesgue
integrals against the collision kernel weight. -/
theorem lintegral_fputWeight_involution
    {F : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) *
          ENNReal.ofReal (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) *
            fputDispersion p.2 * fputDispersion (fputFourthFreq p.1 p.2) /
            Real.sqrt (fputDenominatorPlus p.1 p.2)) ∂(Measure.prod μB μB) =
      ∫⁻ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) *
          ENNReal.ofReal (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) *
            fputDispersion p.2 * fputDispersion (fputFourthFreq p.1 p.2) /
            Real.sqrt (fputDenominatorPlus p.1 p.2)) ∂(Measure.prod μB μB) := by
  change ∫⁻ p : T × T, F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) *
      ENNReal.ofReal (fputWeight p.1 p.2) ∂(Measure.prod μB μB) =
    ∫⁻ p : T × T, F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) *
      ENNReal.ofReal (fputWeight p.1 p.2) ∂(Measure.prod μB μB)
  have hmL : Measurable (fun p : T × T ↦
      F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) *
        ENNReal.ofReal (fputWeight p.1 p.2)) :=
    (hF.comp (measurable_fst.prodMk (measurable_fputResonantMap_uncurry.prodMk
      (measurable_snd.prodMk measurable_fputFourthFreq_uncurry)))).mul
      (ENNReal.measurable_ofReal.comp measurable_fputWeight_uncurry)
  have hmR : Measurable (fun p : T × T ↦
      F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) *
        ENNReal.ofReal (fputWeight p.1 p.2)) :=
    (hF.comp (measurable_fputResonantMap_uncurry.prodMk (measurable_fst.prodMk
      (measurable_fputFourthFreq_uncurry.prodMk measurable_snd)))).mul
      (ENNReal.measurable_ofReal.comp measurable_fputWeight_uncurry)
  have hmp_prod := measurePreserving_coe_Ioo.prod measurePreserving_coe_Ioo
  have hdisj : Disjoint fputTri fputTri' :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2.1 h2.2.1
  have hpull : ∀ G : T × T → ℝ≥0∞, Measurable G →
      ∫⁻ p, G p ∂(Measure.prod μB μB) =
        (∫⁻ q in fputTri, G ((q.1 : T), (q.2 : T))) +
          ∫⁻ q in fputTri', G ((q.1 : T), (q.2 : T)) := fun G hGm ↦ by
    rw [← hmp_prod.map_eq, lintegral_map hGm hmp_prod.measurable, Measure.prod_restrict,
      ← Measure.volume_eq_prod, Measure.restrict_congr_set fputTri_union_eq,
      lintegral_union fputTri'_open.measurableSet hdisj]; rfl
  have hmp_sw :
      MeasurePreserving Prod.swap (volume.restrict fputTri) (volume.restrict fputTri') := by
    have hpre : Prod.swap ⁻¹' fputTri' = fputTri := by ext ⟨a, b⟩; simp [fputTri, fputTri']
    rw [← hpre]; exact Measure.measurePreserving_swap.restrict_preimage fputTri'_open.measurableSet
  have hsw : ∀ G : T × T → ℝ≥0∞, (∫⁻ q in fputTri', G ((q.1 : T), (q.2 : T))) =
      ∫⁻ q in fputTri, G ((q.2 : T), (q.1 : T)) := fun G ↦ by
    rw [← hmp_sw.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]; rfl
  let Fs : T × T × T × T → ℝ≥0∞ := fun q ↦ F (q.2.2.1, q.2.2.2, q.1, q.2.1)
  have h1 : ∫⁻ q in fputTri', F ((q.1 : T), fputResonantMap (q.1 : T) (q.2 : T), (q.2 : T),
        fputFourthFreq (q.1 : T) (q.2 : T)) * ENNReal.ofReal (fputWeight (q.1 : T) (q.2 : T)) =
      ∫⁻ q in fputTri, Fs ((q.1 : T), fputResonantMap (q.1 : T) (q.2 : T), (q.2 : T),
        fputFourthFreq (q.1 : T) (q.2 : T)) * ENNReal.ofReal (fputWeight (q.1 : T) (q.2 : T)) := by
    rw [hsw (fun p : T × T ↦ F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) *
      ENNReal.ofReal (fputWeight p.1 p.2))]
    refine setLIntegral_congr_fun fputTri_open.measurableSet fun q _ ↦ ?_
    simp only [Fs, fputFourthFreq_eq_swap (q.2 : T) (q.1 : T),
      fputFourthFreq_eq_swap (q.1 : T) (q.2 : T), fputWeight_comm (q.2 : T) (q.1 : T)]
  have h2 : ∫⁻ q in fputTri', F (fputResonantMap (q.1 : T) (q.2 : T), (q.1 : T),
        fputFourthFreq (q.1 : T) (q.2 : T), (q.2 : T)) *
        ENNReal.ofReal (fputWeight (q.1 : T) (q.2 : T)) =
      ∫⁻ q in fputTri, Fs (fputResonantMap (q.1 : T) (q.2 : T), (q.1 : T),
        fputFourthFreq (q.1 : T) (q.2 : T), (q.2 : T)) *
        ENNReal.ofReal (fputWeight (q.1 : T) (q.2 : T)) := by
    rw [hsw (fun p : T × T ↦ F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) *
      ENNReal.ofReal (fputWeight p.1 p.2))]
    refine setLIntegral_congr_fun fputTri_open.measurableSet fun q _ ↦ ?_
    simp only [Fs, fputFourthFreq_eq_swap (q.2 : T) (q.1 : T),
      fputFourthFreq_eq_swap (q.1 : T) (q.2 : T), fputWeight_comm (q.2 : T) (q.1 : T)]
  rw [hpull _ hmL, hpull _ hmR, lintegral_fputWeight_tri F, h1, h2, lintegral_fputWeight_tri Fs]

/-- Integrability invariance under $(\xi_0, \xi_2) \leftrightarrow (\xi_1, \xi_3)$. -/
theorem integrable_fputWeight_involution_iff
    {F : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ}
    (hF : Measurable F) :
    Integrable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) *
          (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
            fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2)))
        (Measure.prod μB μB) ↔
      Integrable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) *
          (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
            fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2)))
        (Measure.prod μB μB) := by
  change Integrable (fun p : T × T ↦
      F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) * fputWeight p.1 p.2)
      (Measure.prod μB μB) ↔
    Integrable (fun p : T × T ↦
      F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) * fputWeight p.1 p.2)
      (Measure.prod μB μB)
  have hmL : Measurable (fun p : T × T ↦
      F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) * fputWeight p.1 p.2) :=
    (hF.comp (measurable_fst.prodMk (measurable_fputResonantMap_uncurry.prodMk
      (measurable_snd.prodMk measurable_fputFourthFreq_uncurry)))).mul
      measurable_fputWeight_uncurry
  have hmR : Measurable (fun p : T × T ↦
      F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) * fputWeight p.1 p.2) :=
    (hF.comp (measurable_fputResonantMap_uncurry.prodMk (measurable_fst.prodMk
      (measurable_fputFourthFreq_uncurry.prodMk measurable_snd)))).mul
      measurable_fputWeight_uncurry
  have hlin := lintegral_fputWeight_involution (F := fun q ↦ ‖F q‖ₑ) hF.eNorm
  change ∫⁻ p : T × T, ‖F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2)‖ₑ *
      ENNReal.ofReal (fputWeight p.1 p.2) ∂(Measure.prod μB μB) =
    ∫⁻ p : T × T, ‖F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2)‖ₑ *
      ENNReal.ofReal (fputWeight p.1 p.2) ∂(Measure.prod μB μB) at hlin
  have heqL : (fun p : T × T ↦
      ‖F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) * fputWeight p.1 p.2‖ₑ) =
      fun p ↦ ‖F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2)‖ₑ *
        ENNReal.ofReal (fputWeight p.1 p.2) := funext fun p ↦ by
    rw [eNorm_mul, Real.eNorm_eq_ofReal (fputWeight_nonneg p.1 p.2)]
  have heqR : (fun p : T × T ↦
      ‖F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) * fputWeight p.1 p.2‖ₑ) =
      fun p ↦ ‖F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2)‖ₑ *
        ENNReal.ofReal (fputWeight p.1 p.2) := funext fun p ↦ by
    rw [eNorm_mul, Real.eNorm_eq_ofReal (fputWeight_nonneg p.1 p.2)]
  simp only [Integrable, hmL.aestronglyMeasurable, hmR.aestronglyMeasurable, true_and,
    HasFiniteIntegral, heqL, heqR, hlin]

/-- Four-phonon resonant involution $(\xi_0, \xi_2) \leftrightarrow (\xi_1, \xi_3)$ for Bochner
integrals against the collision kernel weight. -/
theorem integral_fputWeight_involution
    {F : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ}
    (hF : Measurable F) :
    ∫ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) *
          (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
            fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2))
        ∂(Measure.prod μB μB) =
      ∫ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) *
          (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
            fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2))
        ∂(Measure.prod μB μB) := by
  change ∫ p : T × T, F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) *
      fputWeight p.1 p.2 ∂(Measure.prod μB μB) =
    ∫ p : T × T, F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) *
      fputWeight p.1 p.2 ∂(Measure.prod μB μB)
  by_cases hIntL : Integrable (fun p : T × T ↦
      F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2) * fputWeight p.1 p.2)
      (Measure.prod μB μB)
  · have hIntR := (integrable_fputWeight_involution_iff hF).mp hIntL
    change Integrable (fun p : T × T ↦
      F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) * fputWeight p.1 p.2)
      (Measure.prod μB μB) at hIntR
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIntL,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIntR]
    have hpos_eq := lintegral_fputWeight_involution (F := fun q ↦ ENNReal.ofReal (F q))
      (ENNReal.measurable_ofReal.comp hF)
    have hneg_eq := lintegral_fputWeight_involution (F := fun q ↦ ENNReal.ofReal (-F q))
      (ENNReal.measurable_ofReal.comp hF.neg)
    change ∫⁻ p : T × T, ENNReal.ofReal (F (p.1, fputResonantMap p.1 p.2, p.2,
          fputFourthFreq p.1 p.2)) * ENNReal.ofReal (fputWeight p.1 p.2) ∂(Measure.prod μB μB) =
        ∫⁻ p : T × T, ENNReal.ofReal (F (fputResonantMap p.1 p.2, p.1,
          fputFourthFreq p.1 p.2, p.2)) * ENNReal.ofReal (fputWeight p.1 p.2)
          ∂(Measure.prod μB μB) at hpos_eq
    change ∫⁻ p : T × T, ENNReal.ofReal (-F (p.1, fputResonantMap p.1 p.2, p.2,
          fputFourthFreq p.1 p.2)) * ENNReal.ofReal (fputWeight p.1 p.2) ∂(Measure.prod μB μB) =
        ∫⁻ p : T × T, ENNReal.ofReal (-F (fputResonantMap p.1 p.2, p.1,
          fputFourthFreq p.1 p.2, p.2)) * ENNReal.ofReal (fputWeight p.1 p.2)
          ∂(Measure.prod μB μB) at hneg_eq
    simp_rw [← ENNReal.ofReal_mul' (fputWeight_nonneg _ _)] at hpos_eq hneg_eq
    simp_rw [neg_mul] at hneg_eq; rw [hpos_eq, hneg_eq]
  · have hNotR : ¬ Integrable (fun p : T × T ↦
        F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2) * fputWeight p.1 p.2)
        (Measure.prod μB μB) := fun hR ↦ hIntL ((integrable_fputWeight_involution_iff hF).mpr hR)
    rw [integral_undef hIntL, integral_undef hNotR]

end WeightInvolution

/-! ### 2. Bounded Self-Adjoint $L^2(\mathbb{T})$ Operators $A$, $K_2$, $K_1$, $K$, and $L$ -/

section BoundedOperators

private lemma memLp_fputLinearizedMultOp {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 μB) : MemLp (fputLinearizedMultOp β γ u) 2 μB := by
  obtain ⟨Ca, _, hbd⟩ := exists_bound_fputCollisionFreq hpos
  have hm : AEStronglyMeasurable (fputLinearizedMultOp β γ u) μB := by
    rw [show fputLinearizedMultOp β γ u = fun ξ ↦ fputCollisionFreq β γ ξ * u ξ from
      funext (fputLinearizedMultOp_apply β γ u)]
    exact ((fputCollisionFreq_continuous hpos).measurable.mul
      (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
  exact ((Lp.memLp u).norm.const_smul Ca).mono' hm (Eventually.of_forall fun ξ ↦ by
    rw [fputLinearizedMultOp_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (fputCollisionFreq_nonneg hpos ξ), Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbd ξ) (abs_nonneg (u ξ)))

/-- Multiplication operator $A u = a \, u$ on $L^2(\mathbb{T})$. -/
def fputLinearizedMultOpLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  let Ca := (exists_bound_fputCollisionFreq hpos).choose
  LinearMap.mkContinuous
    { toFun u := (memLp_fputLinearizedMultOp hpos u).toLp (fputLinearizedMultOp β γ u)
      map_add' u v := by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add u v] with ξ hξ
        simp only [Pi.add_apply, fputLinearizedMultOp_apply] at hξ ⊢; rw [hξ, mul_add]
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c u] with ξ hξ
        simp only [Pi.smul_apply, smul_eq_mul, fputLinearizedMultOp_apply] at hξ ⊢
        rw [hξ]; ring }
    Ca fun u ↦ by
      have hspec := (exists_bound_fputCollisionFreq hpos).choose_spec
      refine (Lp.norm_toLp _ (memLp_fputLinearizedMultOp hpos u)).trans_le ?_
      have he : eLpNorm (fputLinearizedMultOp β γ u) 2 μB ≤
          eLpNorm (Ca • (u : T → ℝ)) 2 μB :=
        eLpNorm_mono_ae (memLp_fputLinearizedMultOp hpos u).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            rw [fputLinearizedMultOp_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (fputCollisionFreq_nonneg hpos ξ),
              abs_of_pos hspec.1]
            exact mul_le_mul_of_nonneg_right (hspec.2 ξ) (abs_nonneg _))
      calc (eLpNorm (fputLinearizedMultOp β γ u) 2 μB).toReal
          ≤ (eLpNorm (Ca • (u : T → ℝ)) 2 μB).toReal :=
            ENNReal.toReal_mono ((Lp.memLp u).const_smul Ca).eLpNorm_lt_top.ne he
        _ = Ca * ‖u‖ := by
            rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hspec.1.le,
              ENNReal.toReal_ofReal hspec.1.le]; rfl

theorem fputLinearizedMultOpLp_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputLinearizedMultOpLp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fputLinearizedMultOp β γ u := MemLp.coeFn_toLp (memLp_fputLinearizedMultOp hpos u)

theorem inner_fputLinearizedMultOpLp_nonneg (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (u : Lp ℝ 2 brillouinMeasure) :
    0 ≤ ⟪fputLinearizedMultOpLp β γ hpos u, u⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  have heq : (fun ξ ↦ ⟪(fputLinearizedMultOpLp β γ hpos u : T → ℝ) ξ, (u : T → ℝ) ξ⟫_ℝ)
      =ᵐ[μB] fun ξ ↦ fputCollisionFreq β γ ξ * (u ξ) ^ 2 := by
    filter_upwards [fputLinearizedMultOpLp_coeFn β γ hpos u] with ξ hξ
    rw [RCLike.inner_apply, conj_trivial, hξ, fputLinearizedMultOp_apply]; ring
  rw [integral_congr_ae heq]
  exact integral_nonneg fun ξ ↦ mul_nonneg (fputCollisionFreq_nonneg hpos ξ) (sq_nonneg _)

theorem isSelfAdjoint_fputLinearizedMultOpLp (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    IsSelfAdjoint (fputLinearizedMultOpLp β γ hpos) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun u v ↦ ?_
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fputLinearizedMultOpLp_coeFn β γ hpos u,
    fputLinearizedMultOpLp_coeFn β γ hpos v] with ξ hu hv
  simp only [ContinuousLinearMap.coe_coe, RCLike.inner_apply, conj_trivial, hu, hv,
    fputLinearizedMultOp_apply]; ring

private def fputK2OpKernel (β γ : ℝ) : T → T → (ℝ →L[ℝ] ℝ) :=
  fun ξ₀ ξ₂ ↦ fputK2Kernel β γ ξ₀ ξ₂ • ContinuousLinearMap.id ℝ ℝ

private def fputK2Bound (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) : ℝ≥0 :=
  ⟨(exists_bound_fputK2Kernel hpos).choose * (2 * Real.pi),
    mul_nonneg (exists_bound_fputK2Kernel hpos).choose_spec.1.le Real.two_pi_pos.le⟩

private lemma aestronglyMeasurable_fputK2OpKernel {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    AEStronglyMeasurable (Function.uncurry (fputK2OpKernel β γ)) (Measure.prod μB μB) := by
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  have hk_m : Measurable (Function.uncurry (fputK2Kernel β γ)) := by
    rw [show Function.uncurry (fputK2Kernel β γ) = fun p : T × T ↦ fputWeight p.1 p.2 *
        (rayleighJeans fputDispersion β γ (fputResonantMap p.1 p.2) *
          rayleighJeans fputDispersion β γ (fputFourthFreq p.1 p.2)) from
      funext fun p ↦ fputK2Kernel_def β γ p.1 p.2]
    exact measurable_fputWeight_uncurry.mul
      ((hf_m.comp measurable_fputResonantMap_uncurry).mul
        (hf_m.comp measurable_fputFourthFreq_uncurry))
  exact (continuous_id.smul continuous_const).comp_aestronglyMeasurable hk_m.aestronglyMeasurable

private lemma bound_fputK2OpKernel {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (∀ᵐ ξ₀ ∂μB, ∫⁻ ξ₂, ‖fputK2OpKernel β γ ξ₀ ξ₂‖ₑ ∂μB ≤ fputK2Bound β γ hpos) ∧
      (∀ᵐ ξ₂ ∂μB, ∫⁻ ξ₀, ‖fputK2OpKernel β γ ξ₀ ξ₂‖ₑ ∂μB ≤ fputK2Bound β γ hpos) := by
  have hspec := (exists_bound_fputK2Kernel hpos).choose_spec
  have hpt : ∀ ξ₀ ξ₂,
      ‖fputK2OpKernel β γ ξ₀ ξ₂‖ₑ ≤ ENNReal.ofReal (exists_bound_fputK2Kernel hpos).choose :=
    fun ξ₀ ξ₂ ↦ by
      rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
      calc ‖fputK2OpKernel β γ ξ₀ ξ₂‖
          = ‖fputK2Kernel β γ ξ₀ ξ₂‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
        _ ≤ fputK2Kernel β γ ξ₀ ξ₂ * 1 := by
            rw [Real.norm_of_nonneg (fputK2Kernel_nonneg hpos ξ₀ ξ₂)]
            exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
              (fputK2Kernel_nonneg hpos ξ₀ ξ₂)
        _ ≤ _ := (mul_one _).trans_le (hspec.2 ξ₀ ξ₂)
  have hB_eq : ENNReal.ofReal (exists_bound_fputK2Kernel hpos).choose * μB Set.univ =
      fputK2Bound β γ hpos := by
    rw [brillouinMeasure_univ, ← ENNReal.ofReal_mul hspec.1.le, ← ENNReal.ofReal_coe_nnreal]; rfl
  exact ⟨Eventually.of_forall fun ξ₀ ↦
      (lintegral_mono (hpt ξ₀)).trans (by rw [lintegral_const, hB_eq]),
    Eventually.of_forall fun ξ₂ ↦
      (lintegral_mono (fun ξ₀ ↦ hpt ξ₀ ξ₂)).trans (by rw [lintegral_const, hB_eq])⟩

/-- Integral operator $K_2$ on $L^2(\mathbb{T})$, constructed via Schur's test. -/
def fputLinearizedK2Lp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  TauCeti.integralOperatorLp (fputK2OpKernel β γ) 2 (aestronglyMeasurable_fputK2OpKernel hpos)
    (bound_fputK2OpKernel hpos).1 (bound_fputK2OpKernel hpos).2

theorem fputLinearizedK2Lp_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputLinearizedK2Lp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fputLinearizedK2 β γ u := by
  rw [fputLinearizedK2Lp]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (𝕜 := ℝ) (K := fputK2OpKernel β γ)
    (hK := aestronglyMeasurable_fputK2OpKernel hpos) (hA := (bound_fputK2OpKernel hpos).1)
    (hB := (bound_fputK2OpKernel hpos).2) u] with ξ₀ hξ₀
  rw [hξ₀, fputLinearizedK2_def]
  exact integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ by simp [fputK2OpKernel])

theorem isSelfAdjoint_fputLinearizedK2Lp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    IsSelfAdjoint (fputLinearizedK2Lp β γ hpos) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, fputLinearizedK2Lp,
    TauCeti.adjoint_integralOperatorLp]
  ext1 u; rw [TauCeti.integralOperatorLp_eq_iff (𝕜 := ℝ)]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (𝕜 := ℝ) (K := fputK2OpKernel β γ)
    (hK := aestronglyMeasurable_fputK2OpKernel hpos) (hA := (bound_fputK2OpKernel hpos).1)
    (hB := (bound_fputK2OpKernel hpos).2) u] with ξ₀ hξ₀
  refine (integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ ?_)).trans hξ₀.symm
  dsimp only [fputK2OpKernel]
  have hadj : ∀ (a x : ℝ), ContinuousLinearMap.adjoint (a • ContinuousLinearMap.id ℝ ℝ) x =
      a * x := fun a x ↦ by
    have h1 := ContinuousLinearMap.adjoint_inner_right (a • ContinuousLinearMap.id ℝ ℝ) 1 x
    simp only [RCLike.inner_apply, conj_trivial, mul_one, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] at h1
    linarith
  rw [hadj, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, fputK2Kernel_symm]

private def fputK1Kernel (β γ : ℝ) (ξ₀ ξ₂ : T) : ℝ :=
  fputWeight ξ₀ ξ₂ *
    (rayleighJeans fputDispersion β γ ξ₂ * rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂))

private def fputK1Majorant (β γ : ℝ) (v : Lp ℝ 2 μB) (ξ₀ : T) : ℝ≥0∞ :=
  ∫⁻ ξ₂, ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) * ‖(v : T → ℝ) (fputResonantMap ξ₀ ξ₂)‖ₑ ∂μB

private lemma fputK1Kernel_bounds {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (ξ₀ ξ₂ : T) :
    let Cf := (exists_bounds_rayleighJeans_fput hpos).choose_spec.choose
    0 ≤ fputK1Kernel β γ ξ₀ ξ₂ ∧ fputK1Kernel β γ ξ₀ ξ₂ ≤ Cf ^ 2 := by
  obtain ⟨hcf, _, hb⟩ := (exists_bounds_rayleighJeans_fput hpos).choose_spec.choose_spec
  have hCf0 : 0 ≤ (exists_bounds_rayleighJeans_fput hpos).choose_spec.choose :=
    (hcf.trans_le (hb 0).1).le.trans (hb 0).2
  have hnn := fun x ↦ (rayleighJeans_fput_pos hpos x).le
  exact ⟨mul_nonneg (fputWeight_nonneg _ _) (mul_nonneg (hnn _) (hnn _)),
    (mul_le_mul (fputWeight_le_one _ _) (mul_le_mul (hb _).2 (hb _).2 (hnn _) hCf0)
      (mul_nonneg (hnn _) (hnn _)) zero_le_one).trans_eq (by rw [one_mul, sq])⟩

private lemma measurable_fputK1Kernel {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Measurable (Function.uncurry (fputK1Kernel β γ)) :=
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  measurable_fputWeight_uncurry.mul
    ((hf_m.comp measurable_snd).mul (hf_m.comp measurable_fputFourthFreq_uncurry))

private lemma lintegral_enorm_sq_lt_top (u : Lp ℝ 2 μB) :
    ∫⁻ ξ, ‖(u : T → ℝ) ξ‖ₑ ^ (2 : ℝ) ∂μB < ⊤ := by
  have he := (Lp.memLp u).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.memLp u).aestronglyMeasurable] at he
  have hfin := ENNReal.rpow_lt_top_of_nonneg zero_le_two he.ne
  rwa [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one] at hfin

private lemma fputK1Majorant_bound {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (v : Lp ℝ 2 μB) :
    let Cf := (exists_bounds_rayleighJeans_fput hpos).choose_spec.choose
    let M := Cf ^ 2 * (2 * Real.pi)
    Measurable (fputK1Majorant β γ v) ∧
      ∫⁻ ξ₀, fputK1Majorant β γ v ξ₀ ^ (2 : ℝ) ∂μB < ⊤ ∧
      eLpNorm (fputK1Majorant β γ v) 2 μB ≤ ENNReal.ofReal M * eLpNorm (v : T → ℝ) 2 μB := by
  intro Cf M
  have hv_m := (Lp.stronglyMeasurable v).measurable
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  have hk_m := measurable_fputK1Kernel hpos
  have hk_int : ∀ ξ₀, ∫⁻ ξ₂, ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) ∂μB ≤ ENNReal.ofReal M :=
    fun ξ₀ ↦ (lintegral_mono fun ξ₂ ↦ ENNReal.ofReal_le_ofReal
      (fputK1Kernel_bounds hpos ξ₀ ξ₂).2).trans (by
        rw [lintegral_const, brillouinMeasure_univ, ← ENNReal.ofReal_mul (sq_nonneg Cf)])
  have hH_m : Measurable (fputK1Majorant β γ v) :=
    ((ENNReal.measurable_ofReal.comp hk_m).mul
      (hv_m.eNorm.comp measurable_fputResonantMap_uncurry)).lintegral_prod_right'
  have hcs : ∀ ξ₀, fputK1Majorant β γ v ξ₀ ^ (2 : ℝ) ≤
      ENNReal.ofReal M * ∫⁻ ξ₂, ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) *
        ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ ^ (2 : ℝ) ∂μB := fun ξ₀ ↦ by
    have hm1 : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) ^ (2 : ℝ)⁻¹) :=
      (ENNReal.measurable_ofReal.comp
        (hk_m.comp (measurable_const.prodMk measurable_id))).pow_const _
    have hm2 : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) ^ (2 : ℝ)⁻¹ *
        ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ) :=
      hm1.mul (hv_m.eNorm.comp (measurable_fputResonantMap_uncurry.comp
        (measurable_const.prodMk measurable_id)))
    have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq μB Real.HolderConjugate.two_two
      hm1.aemeasurable hm2.aemeasurable
    simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      one_div, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one] at hho
    have hsplit : fputK1Majorant β γ v ξ₀ =
        ∫⁻ ξ₂, ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) ^ (2 : ℝ)⁻¹ *
          (ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) ^ (2 : ℝ)⁻¹ *
            ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ) ∂μB := lintegral_congr fun ξ₂ ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one]
    refine (ENNReal.rpow_le_rpow (hsplit ▸ hho) zero_le_two).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
    exact mul_le_mul_of_nonneg_right (hk_int ξ₀) zero_le
  have hm_prod : Measurable (fun p : T × T ↦
      ENNReal.ofReal (fputK1Kernel β γ p.1 p.2) * ‖v (fputResonantMap p.1 p.2)‖ₑ ^ (2 : ℝ)) :=
    (ENNReal.measurable_ofReal.comp hk_m).mul
      ((hv_m.eNorm.comp measurable_fputResonantMap_uncurry).pow_const 2)
  have hm_F : Measurable (fun q : T × T × T × T ↦ ENNReal.ofReal (rayleighJeans fputDispersion β γ
      q.2.2.1 * rayleighJeans fputDispersion β γ q.2.2.2) * ‖v q.2.1‖ₑ ^ (2 : ℝ)) :=
    (ENNReal.measurable_ofReal.comp ((hf_m.comp (measurable_fst.comp (measurable_snd.comp
      measurable_snd))).mul (hf_m.comp (measurable_snd.comp (measurable_snd.comp
      measurable_snd))))).mul ((hv_m.eNorm.comp (measurable_fst.comp measurable_snd)).pow_const 2)
  have hinv := lintegral_fputWeight_involution hm_F
  have hm_R : Measurable (fun p : T × T ↦
      ‖v p.1‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (fputK1Kernel β γ p.1 p.2)) :=
    ((hv_m.eNorm.comp measurable_fst).pow_const 2).mul (ENNReal.measurable_ofReal.comp hk_m)
  have hinv' : ∫⁻ p : T × T, ENNReal.ofReal (fputK1Kernel β γ p.1 p.2) *
        ‖v (fputResonantMap p.1 p.2)‖ₑ ^ (2 : ℝ) ∂(Measure.prod μB μB) =
      ∫⁻ p : T × T, ‖v p.1‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (fputK1Kernel β γ p.1 p.2)
        ∂(Measure.prod μB μB) := by
    have hL : (fun p : T × T ↦ ENNReal.ofReal (fputK1Kernel β γ p.1 p.2) *
          ‖v (fputResonantMap p.1 p.2)‖ₑ ^ (2 : ℝ)) = fun p ↦ (ENNReal.ofReal (rayleighJeans
          fputDispersion β γ p.2 * rayleighJeans fputDispersion β γ (fputFourthFreq p.1 p.2)) *
          ‖v (fputResonantMap p.1 p.2)‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (fputWeight p.1 p.2) :=
      funext fun p ↦ by
        dsimp only [fputK1Kernel]
        rw [ENNReal.ofReal_mul (fputWeight_nonneg _ _)]
        ac_rfl
    have hR : (fun p : T × T ↦ (ENNReal.ofReal (rayleighJeans fputDispersion β γ
          (fputFourthFreq p.1 p.2) * rayleighJeans fputDispersion β γ p.2) *
          ‖v p.1‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (fputWeight p.1 p.2)) =
        fun p ↦ ‖v p.1‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (fputK1Kernel β γ p.1 p.2) :=
      funext fun p ↦ by
        dsimp only [fputK1Kernel]
        rw [mul_comm (rayleighJeans _ _ _ (fputFourthFreq _ _)),
          ENNReal.ofReal_mul (fputWeight_nonneg _ _)]
        ac_rfl
    change ∫⁻ p : T × T, (ENNReal.ofReal (rayleighJeans fputDispersion β γ p.2 *
          rayleighJeans fputDispersion β γ (fputFourthFreq p.1 p.2)) *
        ‖v (fputResonantMap p.1 p.2)‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (fputWeight p.1 p.2)
        ∂(Measure.prod μB μB) =
      ∫⁻ p : T × T, (ENNReal.ofReal (rayleighJeans fputDispersion β γ
          (fputFourthFreq p.1 p.2) * rayleighJeans fputDispersion β γ p.2) *
        ‖v p.1‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (fputWeight p.1 p.2) ∂(Measure.prod μB μB) at hinv
    rw [← hL, hR] at hinv; exact hinv
  have hsq_le : ∫⁻ ξ₀, fputK1Majorant β γ v ξ₀ ^ (2 : ℝ) ∂μB ≤
      ENNReal.ofReal M ^ (2 : ℝ) * ∫⁻ ξ₀, ‖v ξ₀‖ₑ ^ (2 : ℝ) ∂μB := calc
    ∫⁻ ξ₀, fputK1Majorant β γ v ξ₀ ^ (2 : ℝ) ∂μB
      ≤ ∫⁻ ξ₀, ENNReal.ofReal M * ∫⁻ ξ₂, ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) *
          ‖v (fputResonantMap ξ₀ ξ₂)‖ₑ ^ (2 : ℝ) ∂μB ∂μB := lintegral_mono hcs
    _ = ENNReal.ofReal M * ∫⁻ p : T × T, ENNReal.ofReal (fputK1Kernel β γ p.1 p.2) *
          ‖v (fputResonantMap p.1 p.2)‖ₑ ^ (2 : ℝ) ∂(Measure.prod μB μB) := by
        rw [lintegral_const_mul _ hm_prod.lintegral_prod_right',
          lintegral_prod _ hm_prod.aemeasurable]
    _ = ENNReal.ofReal M * ∫⁻ p : T × T, ‖v p.1‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (fputK1Kernel β γ p.1 p.2) ∂(Measure.prod μB μB) := by rw [hinv']
    _ = ENNReal.ofReal M * ∫⁻ ξ₀, ‖v ξ₀‖ₑ ^ (2 : ℝ) *
          ∫⁻ ξ₂, ENNReal.ofReal (fputK1Kernel β γ ξ₀ ξ₂) ∂μB ∂μB := by
        rw [lintegral_prod _ hm_R.aemeasurable]; congr 1
        exact lintegral_congr fun ξ₀ ↦ lintegral_const_mul (‖(v : T → ℝ) ξ₀‖ₑ ^ (2 : ℝ))
          (ENNReal.measurable_ofReal.comp (hk_m.comp (measurable_const.prodMk measurable_id)))
    _ ≤ ENNReal.ofReal M * ∫⁻ ξ₀, ‖v ξ₀‖ₑ ^ (2 : ℝ) * ENNReal.ofReal M ∂μB :=
        mul_le_mul_of_nonneg_left (lintegral_mono fun ξ₀ ↦
          mul_le_mul_of_nonneg_left (hk_int ξ₀) zero_le) zero_le
    _ = ENNReal.ofReal M ^ (2 : ℝ) * ∫⁻ ξ₀, ‖v ξ₀‖ₑ ^ (2 : ℝ) ∂μB := by
        rw [lintegral_mul_const _ (hv_m.eNorm.pow_const 2), mul_left_comm,
          mul_comm _ (ENNReal.ofReal M * ENNReal.ofReal M), ENNReal.rpow_two, sq]
  refine ⟨hH_m, hsq_le.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)
    (lintegral_enorm_sq_lt_top v)), ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hH_m.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.memLp v).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow hsq_le (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one]

private lemma ae_integrable_and_memLp_fputLinearizedK1 {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (v : Lp ℝ 2 μB) :
    let Cf := (exists_bounds_rayleighJeans_fput hpos).choose_spec.choose
    let M := Cf ^ 2 * (2 * Real.pi)
    (∀ᵐ ξ₀ ∂μB, Integrable (fun ξ₂ ↦
        fputK1Kernel β γ ξ₀ ξ₂ * v (fputResonantMap ξ₀ ξ₂)) μB) ∧
      MemLp (fputLinearizedK1 β γ v) 2 μB ∧
      eLpNorm (fputLinearizedK1 β γ v) 2 μB ≤ ENNReal.ofReal M * eLpNorm (v : T → ℝ) 2 μB := by
  intro Cf M
  obtain ⟨hH_m, hH2_lt, heLp_H⟩ := fputK1Majorant_bound hpos v
  have hprod_m : Measurable (fun p : T × T ↦
      fputK1Kernel β γ p.1 p.2 * v (fputResonantMap p.1 p.2)) :=
    (measurable_fputK1Kernel hpos).mul
      ((Lp.stronglyMeasurable v).measurable.comp measurable_fputResonantMap_uncurry)
  have hH_ae : ∀ᵐ ξ₀ ∂μB, fputK1Majorant β γ v ξ₀ < ⊤ :=
    (ae_lt_top (hH_m.pow_const 2) hH2_lt.ne).mono fun ξ₀ hξ₀ ↦ by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos zero_lt_two] at hξ₀; exact lt_irrefl _ hξ₀
  have hae_int : ∀ᵐ ξ₀ ∂μB,
      Integrable (fun ξ₂ ↦ fputK1Kernel β γ ξ₀ ξ₂ * v (fputResonantMap ξ₀ ξ₂)) μB :=
    hH_ae.mono fun ξ₀ hH0 ↦
      ⟨(hprod_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
        (lintegral_mono fun ξ₂ ↦ by
          rw [eNorm_mul, Real.eNorm_eq_ofReal (fputK1Kernel_bounds hpos ξ₀ ξ₂).1]).trans_lt hH0⟩
  have hK1_aesm : AEStronglyMeasurable (fputLinearizedK1 β γ v) μB := by
    rw [show fputLinearizedK1 β γ v = fun ξ₀ ↦
        ∫ ξ₂, fputK1Kernel β γ ξ₀ ξ₂ * v (fputResonantMap ξ₀ ξ₂) ∂μB from
      funext fun ξ₀ ↦ fputLinearizedK1_def β γ v ξ₀]
    exact hprod_m.aestronglyMeasurable.integral_prod_right'
  have hK1_le : eLpNorm (fputLinearizedK1 β γ v) 2 μB ≤
      ENNReal.ofReal M * eLpNorm (v : T → ℝ) 2 μB :=
    (eLpNorm_mono_eNorm hK1_aesm fun ξ₀ ↦ by
      rw [fputLinearizedK1_def, eNorm_eq_self]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ξ₂ ↦ ?_)
      change ‖fputK1Kernel β γ ξ₀ ξ₂ * v (fputResonantMap ξ₀ ξ₂)‖ₑ ≤ _
      rw [eNorm_mul, Real.eNorm_eq_ofReal (fputK1Kernel_bounds hpos ξ₀ ξ₂).1]).trans heLp_H
  exact ⟨hae_int, hK1_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Lp.memLp v).eLpNorm_lt_top), hK1_le⟩

/-- Singular integral operator $K_1$ on $L^2(\mathbb{T})$, bounded via Cauchy–Schwarz and the
four-phonon involution. -/
def fputLinearizedK1Lp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  let Cf := (exists_bounds_rayleighJeans_fput hpos).choose_spec.choose
  let M := Cf ^ 2 * (2 * Real.pi)
  LinearMap.mkContinuous
    { toFun v := (ae_integrable_and_memLp_fputLinearizedK1 hpos v).2.1.toLp
        (fputLinearizedK1 β γ v)
      map_add' u v := by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        have hae := Measure.ae_ae_of_ae_prod
          (quasiMeasurePreserving_fputResonantMap.ae_eq_comp (Lp.coeFn_add u v))
        filter_upwards [(ae_integrable_and_memLp_fputLinearizedK1 hpos u).1,
          (ae_integrable_and_memLp_fputLinearizedK1 hpos v).1, hae] with ξ₀ hu hv hadd
        simp_rw [Pi.add_apply, fputLinearizedK1_def]
        dsimp only [fputK1Kernel, fputWeight] at hu hv
        rw [← integral_add hu hv]; refine integral_congr_ae (hadd.mono fun ξ₂ hξ₂ ↦ ?_)
        dsimp only [Function.comp_apply, Function.uncurry, Pi.add_apply] at hξ₂ ⊢
        rw [hξ₂, mul_add]
      map_smul' c v := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        have hae := Measure.ae_ae_of_ae_prod
          (quasiMeasurePreserving_fputResonantMap.ae_eq_comp (Lp.coeFn_smul c v))
        filter_upwards [hae] with ξ₀ hsm
        simp_rw [Pi.smul_apply, smul_eq_mul, fputLinearizedK1_def]
        rw [← smul_eq_mul c, ← integral_smul]
        refine integral_congr_ae (hsm.mono fun ξ₂ hξ₂ ↦ ?_)
        dsimp only [Function.comp_apply, Function.uncurry, Pi.smul_apply, smul_eq_mul] at hξ₂ ⊢
        rw [hξ₂]; ring }
    M fun v ↦ by
      refine (Lp.norm_toLp _ (ae_integrable_and_memLp_fputLinearizedK1 hpos v).2.1).trans_le ?_
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.memLp v).eLpNorm_lt_top.ne) (ae_integrable_and_memLp_fputLinearizedK1 hpos v).2.2
        ).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl)

theorem fputLinearizedK1Lp_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputLinearizedK1Lp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fputLinearizedK1 β γ u :=
  MemLp.coeFn_toLp (ae_integrable_and_memLp_fputLinearizedK1 hpos u).2.1

theorem isSelfAdjoint_fputLinearizedK1Lp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    IsSelfAdjoint (fputLinearizedK1Lp β γ hpos) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun u v ↦ ?_
  set f := rayleighJeans fputDispersion β γ
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  have hint : ∀ x y : Lp ℝ 2 μB, Integrable (fun p : T × T ↦
      (x p.1 * y (fputResonantMap p.1 p.2) * (f p.2 * f (fputFourthFreq p.1 p.2))) *
      fputWeight p.1 p.2) (Measure.prod μB μB) := fun x y ↦ by
    obtain ⟨hH_m, hH2_lt, _⟩ := fputK1Majorant_bound hpos y
    have hx_m := (Lp.stronglyMeasurable x).measurable
    have hm : Measurable (fun p : T × T ↦
        (x p.1 * y (fputResonantMap p.1 p.2) * (f p.2 * f (fputFourthFreq p.1 p.2))) *
        fputWeight p.1 p.2) :=
      (((hx_m.comp measurable_fst).mul ((Lp.stronglyMeasurable y).measurable.comp
        measurable_fputResonantMap_uncurry)).mul ((hf_m.comp measurable_snd).mul
        (hf_m.comp measurable_fputFourthFreq_uncurry))).mul measurable_fputWeight_uncurry
    have hm_prod : Measurable (fun p : T × T ↦ ‖x p.1‖ₑ *
        (ENNReal.ofReal (fputK1Kernel β γ p.1 p.2) * ‖y (fputResonantMap p.1 p.2)‖ₑ)) :=
      (hx_m.eNorm.comp measurable_fst).mul ((ENNReal.measurable_ofReal.comp
        (measurable_fputK1Kernel hpos)).mul
        ((Lp.stronglyMeasurable y).measurable.eNorm.comp measurable_fputResonantMap_uncurry))
    have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq μB Real.HolderConjugate.two_two
      hx_m.eNorm.aemeasurable hH_m.aemeasurable
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    calc ∫⁻ p : T × T, ‖(x p.1 * y (fputResonantMap p.1 p.2) *
          (f p.2 * f (fputFourthFreq p.1 p.2))) * fputWeight p.1 p.2‖ₑ ∂(Measure.prod μB μB)
        = ∫⁻ p : T × T, ‖x p.1‖ₑ * (ENNReal.ofReal (fputK1Kernel β γ p.1 p.2) *
            ‖y (fputResonantMap p.1 p.2)‖ₑ) ∂(Measure.prod μB μB) := lintegral_congr fun p ↦ by
          rw [show (x p.1 * y (fputResonantMap p.1 p.2) *
              (f p.2 * f (fputFourthFreq p.1 p.2))) * fputWeight p.1 p.2 =
              x p.1 * (fputK1Kernel β γ p.1 p.2 * y (fputResonantMap p.1 p.2)) by
              dsimp [fputK1Kernel]; ring,
            eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal (fputK1Kernel_bounds hpos p.1 p.2).1]
      _ = ∫⁻ ξ₀, ‖x ξ₀‖ₑ * fputK1Majorant β γ y ξ₀ ∂μB := by
          rw [lintegral_prod _ hm_prod.aemeasurable]
          exact lintegral_congr fun ξ₀ ↦ lintegral_const_mul (‖(x : T → ℝ) ξ₀‖ₑ)
            ((ENNReal.measurable_ofReal.comp
              ((measurable_fputK1Kernel hpos).comp (measurable_const.prodMk measurable_id))).mul
              ((Lp.stronglyMeasurable y).measurable.eNorm.comp
                (measurable_fputResonantMap_uncurry.comp (measurable_const.prodMk measurable_id))))
      _ ≤ (∫⁻ ξ₀, ‖x ξ₀‖ₑ ^ (2 : ℝ) ∂μB) ^ (2 : ℝ)⁻¹ *
            (∫⁻ ξ₀, fputK1Majorant β γ y ξ₀ ^ (2 : ℝ) ∂μB) ^ (2 : ℝ)⁻¹ := by
          simpa only [Pi.mul_apply, one_div] using hho
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) (lintegral_enorm_sq_lt_top x).ne)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hH2_lt.ne)
  have hpair : ∀ x y : Lp ℝ 2 μB, ⟪x, fputLinearizedK1Lp β γ hpos y⟫_ℝ =
      ∫ p : T × T, (x p.1 * y (fputResonantMap p.1 p.2) *
        (f p.2 * f (fputFourthFreq p.1 p.2))) * fputWeight p.1 p.2 ∂(Measure.prod μB μB) := by
    intro x y; rw [MeasureTheory.L2.inner_def]
    have heq : (fun ξ₀ ↦ ⟪(x : T → ℝ) ξ₀, (fputLinearizedK1Lp β γ hpos y : T → ℝ) ξ₀⟫_ℝ)
        =ᵐ[μB] fun ξ₀ ↦ ∫ ξ₂, (x ξ₀ * y (fputResonantMap ξ₀ ξ₂) *
          (f ξ₂ * f (fputFourthFreq ξ₀ ξ₂))) * fputWeight ξ₀ ξ₂ ∂μB := by
      filter_upwards [fputLinearizedK1Lp_coeFn β γ hpos y] with ξ₀ hξ₀
      rw [RCLike.inner_apply, conj_trivial, hξ₀, fputLinearizedK1_def, mul_comm,
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ by dsimp [fputWeight]; ring)
    rw [integral_congr_ae heq, MeasureTheory.integral_prod _ (hint x y)]
  have hm_F : Measurable (fun q : T × T × T × T ↦ u q.1 * v q.2.1 * (f q.2.2.1 * f q.2.2.2)) :=
    (((Lp.stronglyMeasurable u).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable v).measurable.comp (measurable_fst.comp measurable_snd))).mul
      ((hf_m.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
        (hf_m.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hinv := integral_fputWeight_involution hm_F
  change ⟪fputLinearizedK1Lp β γ hpos u, v⟫_ℝ = ⟪u, fputLinearizedK1Lp β γ hpos v⟫_ℝ
  rw [real_inner_comm, hpair v u, hpair u v]
  refine (congrArg _ ?_).trans hinv.symm
  ext p; dsimp only [fputWeight]; ring

/-- Compact-perturbation operator $K = -K_1 + 2K_2$ on $L^2(\mathbb{T})$. -/
def fputLinearizedKLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  -fputLinearizedK1Lp β γ hpos + (2 : ℝ) • fputLinearizedK2Lp β γ hpos

theorem fputLinearizedKLp_def (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    fputLinearizedKLp β γ hpos =
      -fputLinearizedK1Lp β γ hpos + (2 : ℝ) • fputLinearizedK2Lp β γ hpos := by rfl

/-- Linearized FPUT collision operator $L = -A + K = -A - K_1 + 2K_2$ on $L^2(\mathbb{T})$. -/
def fputLinearizedOpLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  -fputLinearizedMultOpLp β γ hpos + fputLinearizedKLp β γ hpos

theorem fputLinearizedOpLp_def (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    fputLinearizedOpLp β γ hpos =
      -fputLinearizedMultOpLp β γ hpos + fputLinearizedKLp β γ hpos := by rfl

theorem fputLinearizedOpLp_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputLinearizedOpLp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fputLinearizedOp β γ u := by
  have h1 : (fputLinearizedOpLp β γ hpos u : T → ℝ) =ᵐ[μB] fun ξ₀ ↦
      -fputLinearizedMultOp β γ u ξ₀ +
        (-fputLinearizedK1 β γ u ξ₀ + 2 * fputLinearizedK2 β γ u ξ₀) := by
    rw [fputLinearizedOpLp_def, fputLinearizedKLp_def]
    filter_upwards [Lp.coeFn_add (-fputLinearizedMultOpLp β γ hpos u)
        (-fputLinearizedK1Lp β γ hpos u + (2 : ℝ) • fputLinearizedK2Lp β γ hpos u),
      Lp.coeFn_neg (fputLinearizedMultOpLp β γ hpos u),
      Lp.coeFn_add (-fputLinearizedK1Lp β γ hpos u) ((2 : ℝ) • fputLinearizedK2Lp β γ hpos u),
      Lp.coeFn_neg (fputLinearizedK1Lp β γ hpos u),
      Lp.coeFn_smul (2 : ℝ) (fputLinearizedK2Lp β γ hpos u),
      fputLinearizedMultOpLp_coeFn β γ hpos u, fputLinearizedK1Lp_coeFn β γ hpos u,
      fputLinearizedK2Lp_coeFn β γ hpos u] with ξ₀ hA1 hnegA hK hnegK1 hsmK2 hA hK1 hK2
    simp only [add_apply, neg_apply, smul_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul] at hA1 hnegA hK hnegK1 hsmK2 ⊢
    rw [hA1, hnegA, hK, hnegK1, hsmK2, hA, hK1, hK2]
  have h2 : (fun ξ₀ ↦ -fputLinearizedMultOp β γ u ξ₀ +
      (-fputLinearizedK1 β γ u ξ₀ + 2 * fputLinearizedK2 β γ u ξ₀)) =ᵐ[μB]
      fputLinearizedOp β γ u := by
    filter_upwards [ae_ne_zero_brillouinMeasure,
      (ae_integrable_and_memLp_fputLinearizedK1 hpos u).1] with ξ₀ h₀ hk1
    rw [← fputLinearizedK_apply,
      ← fputLinearizedOp_eq_neg_mult_add_K_of_integrable hpos ((Lp.memLp u).integrable one_le_two)
        h₀]
    exact hk1
  exact h1.trans h2

theorem isSelfAdjoint_fputLinearizedOpLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    IsSelfAdjoint (fputLinearizedOpLp β γ hpos) := by
  rw [fputLinearizedOpLp_def, fputLinearizedKLp_def]
  show IsSelfAdjoint (-fputLinearizedMultOpLp β γ hpos +
    (-fputLinearizedK1Lp β γ hpos + (2 : ℝ) • fputLinearizedK2Lp β γ hpos))
  exact (isSelfAdjoint_fputLinearizedMultOpLp β γ hpos).neg.add
    ((isSelfAdjoint_fputLinearizedK1Lp β γ hpos).neg.add
      ((IsSelfAdjoint.all (2 : ℝ)).smul (isSelfAdjoint_fputLinearizedK2Lp β γ hpos)))

end BoundedOperators

/-! ### 3. Four-Way Dirichlet Form, Nonpositivity, and Kernel of $L$ -/

section DirichletAndKernel

private lemma fputDirichlet_integrable {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 μB) :
    let f := rayleighJeans fputDispersion β γ
    let g : T → ℝ := fun ξ ↦ (u : T → ℝ) ξ / f ξ
    let M : T × T → ℝ := fun p ↦ fputWeight p.1 p.2 *
      (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2))
    Integrable g μB ∧
      Integrable (fun p : T × T ↦ M p * g p.1 ^ 2) (Measure.prod μB μB) ∧
      Integrable (fun p : T × T ↦ M p * g (fputResonantMap p.1 p.2) ^ 2) (Measure.prod μB μB) ∧
      Integrable (fun p : T × T ↦ M p * g p.2 ^ 2) (Measure.prod μB μB) ∧
      Integrable (fun p : T × T ↦ M p * g (fputFourthFreq p.1 p.2) ^ 2) (Measure.prod μB μB) := by
  intro f g M
  obtain ⟨cf, Cf, hcf, _, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf0 : 0 < Cf := (hcf.trans_le (hb 0).1).trans_le (hb 0).2
  have hf_nn : ∀ ξ, 0 ≤ f ξ := fun ξ ↦ (rayleighJeans_fput_pos hpos ξ).le
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  have hg_m : Measurable g := (Lp.stronglyMeasurable u).measurable.div hf_m
  have hg_int : Integrable g μB :=
    (((Lp.memLp u).integrable one_le_two).norm.const_mul cf⁻¹).mono' hg_m.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_div,
          abs_of_pos (rayleighJeans_fput_pos hpos ξ), div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hcf (hb ξ).1) (abs_nonneg _))
  have hg2_int : Integrable (fun ξ ↦ g ξ ^ 2) μB :=
    ((Lp.memLp u).integrable_sq.const_mul (cf⁻¹ ^ 2)).mono'
      (hg_m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, div_eq_mul_inv, mul_comm, inv_pow]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (sq_pos_of_pos hcf) (pow_le_pow_left₀ hcf.le (hb ξ).1 2)) (sq_nonneg _))
  have hM_nn : ∀ p, 0 ≤ M p := fun p ↦
    mul_nonneg (fputWeight_nonneg _ _) (mul_nonneg (mul_nonneg (mul_nonneg (hf_nn _) (hf_nn _))
      (hf_nn _)) (hf_nn _))
  have hM_le : ∀ p, M p ≤ Cf ^ 4 := fun p ↦
    (mul_le_mul (fputWeight_le_one _ _) ((mul_le_mul (mul_le_mul (mul_le_mul (hb _).2 (hb _).2
      (hf_nn _) hCf0.le) (hb _).2 (hf_nn _) (mul_nonneg hCf0.le hCf0.le)) (hb _).2 (hf_nn _)
      (mul_nonneg (mul_nonneg hCf0.le hCf0.le) hCf0.le)).trans_eq (by ring))
      (mul_nonneg (mul_nonneg (mul_nonneg (hf_nn _) (hf_nn _)) (hf_nn _)) (hf_nn _))
      zero_le_one).trans_eq (one_mul _)
  have hM_m : Measurable M := measurable_fputWeight_uncurry.mul
    ((((hf_m.comp measurable_fst).mul (hf_m.comp measurable_fputResonantMap_uncurry)).mul
      (hf_m.comp measurable_snd)).mul (hf_m.comp measurable_fputFourthFreq_uncurry))
  have hi0 : Integrable (fun p : T × T ↦ M p * g p.1 ^ 2) (Measure.prod μB μB) :=
    ((hg2_int.const_mul (Cf ^ 4)).comp_fst (μ := μB) (ν := μB)).mono'
      (hM_m.mul ((hg_m.comp measurable_fst).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hM_nn p) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hM_le p) (sq_nonneg _))
  have hi1 : Integrable (fun p : T × T ↦ M p * g (fputResonantMap p.1 p.2) ^ 2)
      (Measure.prod μB μB) := by
    have hF : Measurable (fun q : T × T × T × T ↦
        (f q.1 * f q.2.1 * f q.2.2.1 * f q.2.2.2) * g q.2.1 ^ 2) := by fun_prop
    exact ((integrable_fputWeight_involution_iff hF).mpr
      (hi0.congr (Eventually.of_forall fun p ↦ by dsimp [M, fputWeight]; ring))).congr
      (Eventually.of_forall fun p ↦ by dsimp [M, fputWeight]; ring)
  have hsw : ∀ {H : T × T → ℝ}, Integrable (fun p : T × T ↦ M p * H p) (Measure.prod μB μB) →
      Integrable (fun p : T × T ↦ M p * H (p.2, p.1)) (Measure.prod μB μB) := fun {H} hH ↦
    hH.swap.congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_apply, Prod.swap, M]
      rw [fputWeight_comm p.2 p.1, fputFourthFreq_eq_swap p.2 p.1, fputFourthFreq_eq_swap p.1 p.2]
      ring)
  exact ⟨hg_int, hi0, hi1, hsw hi0,
    (hsw hi1).congr (Eventually.of_forall fun p ↦ by dsimp only; rw [fputFourthFreq_eq_swap])⟩

/-- Four-way Dirichlet form identity for `fputLinearizedOpLp`. -/
theorem inner_fputLinearizedOpLp_eq (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    -⟪fputLinearizedOpLp β γ hpos u, u⟫_ℝ =
      (1 / 4 : ℝ) * ∫ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        let f := rayleighJeans fputDispersion β γ
        (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
            fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2)) *
          (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2)) *
          (u (fputFourthFreq p.1 p.2) / f (fputFourthFreq p.1 p.2) + u p.2 / f p.2 -
            u p.1 / f p.1 - u (fputResonantMap p.1 p.2) / f (fputResonantMap p.1 p.2)) ^ 2
        ∂(Measure.prod μB μB) := by
  set f := rayleighJeans fputDispersion β γ
  set g : T → ℝ := fun ξ ↦ (u : T → ℝ) ξ / f ξ
  set M : T × T → ℝ := fun p ↦ fputWeight p.1 p.2 *
    (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2))
  have hf_nn : ∀ ξ, 0 ≤ f ξ := fun ξ ↦ (rayleighJeans_fput_pos hpos ξ).le
  have hf_ne : ∀ ξ, f ξ ≠ 0 := fun ξ ↦ (rayleighJeans_fput_pos hpos ξ).ne'
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  have hg_m : Measurable g := (Lp.stronglyMeasurable u).measurable.div hf_m
  have hM_nn : ∀ p, 0 ≤ M p := fun p ↦
    mul_nonneg (fputWeight_nonneg _ _) (mul_nonneg (mul_nonneg (mul_nonneg (hf_nn _) (hf_nn _))
      (hf_nn _)) (hf_nn _))
  have hM_m : Measurable M := measurable_fputWeight_uncurry.mul
    ((((hf_m.comp measurable_fst).mul (hf_m.comp measurable_fputResonantMap_uncurry)).mul
      (hf_m.comp measurable_snd)).mul (hf_m.comp measurable_fputFourthFreq_uncurry))
  obtain ⟨_, hi_00, hi_11, hi_22, hi_33⟩ := fputDirichlet_integrable hpos u
  have hpair_int : ∀ {a b : T × T → ℝ}, Measurable a → Measurable b →
      Integrable (fun p ↦ M p * a p ^ 2) (Measure.prod μB μB) →
      Integrable (fun p ↦ M p * b p ^ 2) (Measure.prod μB μB) →
      Integrable (fun p ↦ M p * (a p * b p)) (Measure.prod μB μB) := fun {a b} ham hbm ha hb ↦ by
    refine ((ha.add hb).const_mul (1 / 2 : ℝ)).mono'
      (hM_m.mul (ham.mul hbm)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nn p)]
    have hab : |a p * b p| ≤ (a p ^ 2 + b p ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_abs (a p), sq_abs (b p), sq_nonneg (|a p| - |b p|)]
    dsimp only [Pi.mul_apply, Pi.add_apply]; nlinarith [hM_nn p]
  set g₀ : T × T → ℝ := fun p ↦ g p.1
  set g₁ : T × T → ℝ := fun p ↦ g (fputResonantMap p.1 p.2)
  set g₂ : T × T → ℝ := fun p ↦ g p.2
  set g₃ : T × T → ℝ := fun p ↦ g (fputFourthFreq p.1 p.2)
  have hm0 : Measurable g₀ := hg_m.comp measurable_fst
  have hm1 : Measurable g₁ := hg_m.comp measurable_fputResonantMap_uncurry
  have hm2 : Measurable g₂ := hg_m.comp measurable_snd
  have hm3 : Measurable g₃ := hg_m.comp measurable_fputFourthFreq_uncurry
  have hi_01 := hpair_int hm0 hm1 hi_00 hi_11; have hi_23 := hpair_int hm2 hm3 hi_22 hi_33
  have hi_02 := hpair_int hm0 hm2 hi_00 hi_22; have hi_03 := hpair_int hm0 hm3 hi_00 hi_33
  have hi_12 := hpair_int hm1 hm2 hi_11 hi_22; have hi_13 := hpair_int hm1 hm3 hi_11 hi_33
  have hinv_eq : ∀ {F : T × T × T × T → ℝ}, Measurable F →
      ∫ p : T × T, M p * F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2)
          ∂(Measure.prod μB μB) =
        ∫ p : T × T, M p * F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2)
          ∂(Measure.prod μB μB) := fun {F} hF ↦ by
    have hFm : Measurable (fun q : T × T × T × T ↦
        (f q.1 * f q.2.1 * f q.2.2.1 * f q.2.2.2) * F q) := by fun_prop
    have hinv := integral_fputWeight_involution hFm
    change ∫ p : T × T,
        ((f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2)) *
          F (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2)) * fputWeight p.1 p.2
        ∂(Measure.prod μB μB) =
      ∫ p : T × T,
        ((f (fputResonantMap p.1 p.2) * f p.1 * f (fputFourthFreq p.1 p.2) * f p.2) *
          F (fputResonantMap p.1 p.2, p.1, fputFourthFreq p.1 p.2, p.2)) * fputWeight p.1 p.2
        ∂(Measure.prod μB μB) at hinv
    refine (integral_congr_ae (Eventually.of_forall fun p ↦ ?_)).trans
      (hinv.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_)))
    · dsimp only [M]; ring
    · dsimp only [M]; ring
  have hswap_eq : ∀ {G : T × T → ℝ},
      (∫ p : T × T, M p * G p ∂(Measure.prod μB μB)) =
        ∫ p : T × T, M p * G (p.2, p.1) ∂(Measure.prod μB μB) := fun {G} ↦ by
    rw [← MeasureTheory.integral_prod_swap (fun p : T × T ↦ M p * G p)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp [Prod.swap, M]
    rw [fputWeight_comm p.2 p.1, fputFourthFreq_eq_swap p.2 p.1, fputFourthFreq_eq_swap p.1 p.2]
    ring
  have hA : ⟪fputLinearizedMultOpLp β γ hpos u, u⟫_ℝ =
      ∫ p : T × T, M p * g₀ p ^ 2 ∂(Measure.prod μB μB) := by
    rw [MeasureTheory.L2.inner_def]
    have heq1 : (fun ξ₀ ↦ ⟪(fputLinearizedMultOpLp β γ hpos u : T → ℝ) ξ₀, (u : T → ℝ) ξ₀⟫_ℝ)
        =ᵐ[μB] fun ξ₀ ↦ ∫ ξ₂, M (ξ₀, ξ₂) * g₀ (ξ₀, ξ₂) ^ 2 ∂μB := by
      filter_upwards [fputLinearizedMultOpLp_coeFn β γ hpos u] with ξ₀ hξ₀
      rw [RCLike.inner_apply, conj_trivial, hξ₀, fputLinearizedMultOp_apply, fputCollisionFreq_def]
      dsimp only
      rw [show (u : T → ℝ) ξ₀ * ((fputDispersion ξ₀ / f ξ₀ * ∫ ξ₂,
          fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
            fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) *
            (f (fputResonantMap ξ₀ ξ₂) * f ξ₂ * f (fputFourthFreq ξ₀ ξ₂)) ∂μB) * (u : T → ℝ) ξ₀) =
          ((u : T → ℝ) ξ₀ * (fputDispersion ξ₀ / f ξ₀) * (u : T → ℝ) ξ₀) *
          ∫ ξ₂, fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
            fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) *
            (f (fputResonantMap ξ₀ ξ₂) * f ξ₂ * f (fputFourthFreq ξ₀ ξ₂)) ∂μB by ring,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ ?_)
      dsimp only [M, g₀, g, fputWeight]
      have ha0 : (u : T → ℝ) ξ₀ * (fputDispersion ξ₀ / f ξ₀) * (u : T → ℝ) ξ₀ =
          fputDispersion ξ₀ * f ξ₀ * ((u : T → ℝ) ξ₀ / f ξ₀) ^ 2 := by
        field_simp [hf_ne ξ₀]
      rw [ha0]; ring
    rw [integral_congr_ae heq1, ← MeasureTheory.integral_prod _ hi_00]
  have hK1 : ⟪fputLinearizedK1Lp β γ hpos u, u⟫_ℝ =
      ∫ p : T × T, M p * (g₀ p * g₁ p) ∂(Measure.prod μB μB) := by
    rw [real_inner_comm, MeasureTheory.L2.inner_def]
    have heq1 : (fun ξ₀ ↦ ⟪(u : T → ℝ) ξ₀, (fputLinearizedK1Lp β γ hpos u : T → ℝ) ξ₀⟫_ℝ)
        =ᵐ[μB] fun ξ₀ ↦ ∫ ξ₂, M (ξ₀, ξ₂) * (g₀ (ξ₀, ξ₂) * g₁ (ξ₀, ξ₂)) ∂μB := by
      filter_upwards [fputLinearizedK1Lp_coeFn β γ hpos u] with ξ₀ hξ₀
      rw [RCLike.inner_apply, conj_trivial, hξ₀, fputLinearizedK1_def, mul_comm,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ ?_)
      dsimp only [M, g₀, g₁, g, fputWeight]
      have hx0 : f ξ₀ * ((u : T → ℝ) ξ₀ / f ξ₀) = (u : T → ℝ) ξ₀ := mul_div_cancel₀ _ (hf_ne ξ₀)
      have hx1 : f (fputResonantMap ξ₀ ξ₂) *
          ((u : T → ℝ) (fputResonantMap ξ₀ ξ₂) / f (fputResonantMap ξ₀ ξ₂)) =
          (u : T → ℝ) (fputResonantMap ξ₀ ξ₂) := mul_div_cancel₀ _ (hf_ne _)
      conv_lhs => rw [← hx0, ← hx1]
      ring
    rw [integral_congr_ae heq1, ← MeasureTheory.integral_prod _ hi_01]
  have hK2 : ⟪fputLinearizedK2Lp β γ hpos u, u⟫_ℝ =
      ∫ p : T × T, M p * (g₀ p * g₂ p) ∂(Measure.prod μB μB) := by
    rw [MeasureTheory.L2.inner_def]
    have heq1 : (fun ξ₀ ↦ ⟪(fputLinearizedK2Lp β γ hpos u : T → ℝ) ξ₀, (u : T → ℝ) ξ₀⟫_ℝ)
        =ᵐ[μB] fun ξ₀ ↦ ∫ ξ₂, M (ξ₀, ξ₂) * (g₀ (ξ₀, ξ₂) * g₂ (ξ₀, ξ₂)) ∂μB := by
      filter_upwards [fputLinearizedK2Lp_coeFn β γ hpos u] with ξ₀ hξ₀
      rw [RCLike.inner_apply, conj_trivial, hξ₀, fputLinearizedK2_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ ?_)
      dsimp only [M, g₀, g₂, g, fputWeight]; rw [fputK2Kernel_def]; dsimp only [f]
      have hx0 : f ξ₀ * ((u : T → ℝ) ξ₀ / f ξ₀) = (u : T → ℝ) ξ₀ := mul_div_cancel₀ _ (hf_ne ξ₀)
      have hx2 : f ξ₂ * ((u : T → ℝ) ξ₂ / f ξ₂) = (u : T → ℝ) ξ₂ := mul_div_cancel₀ _ (hf_ne ξ₂)
      conv_lhs => rw [← hx0, ← hx2]
      ring
    rw [integral_congr_ae heq1, ← MeasureTheory.integral_prod _ hi_02]
  have h01_eq : ∫ p, M p * g₁ p ^ 2 ∂(Measure.prod μB μB) =
      ∫ p, M p * g₀ p ^ 2 ∂(Measure.prod μB μB) := by
    dsimp only [g₀, g₁]
    exact (hinv_eq (F := fun q ↦ g q.1 ^ 2) (hg_m.comp measurable_fst |>.pow_const 2)).symm
  have h02_eq : ∫ p, M p * g₂ p ^ 2 ∂(Measure.prod μB μB) =
      ∫ p, M p * g₀ p ^ 2 ∂(Measure.prod μB μB) := by
    dsimp only [g₀, g₂]; exact (hswap_eq (G := fun p ↦ g p.1 ^ 2)).symm
  have h13_eq : ∫ p, M p * g₃ p ^ 2 ∂(Measure.prod μB μB) =
      ∫ p, M p * g₁ p ^ 2 ∂(Measure.prod μB μB) := by
    dsimp only [g₁, g₃]
    simpa only [fputFourthFreq_eq_swap] using
      (hswap_eq (G := fun p ↦ g (fputResonantMap p.1 p.2) ^ 2)).symm
  have h23_eq : ∫ p, M p * (g₂ p * g₃ p) ∂(Measure.prod μB μB) =
      ∫ p, M p * (g₀ p * g₁ p) ∂(Measure.prod μB μB) := by
    dsimp only [g₀, g₁, g₂, g₃]
    simpa only [fputFourthFreq_eq_swap] using
      (hswap_eq (G := fun p ↦ g p.1 * g (fputResonantMap p.1 p.2))).symm
  have h03_eq : ∫ p, M p * (g₀ p * g₃ p) ∂(Measure.prod μB μB) =
      ∫ p, M p * (g₀ p * g₂ p) ∂(Measure.prod μB μB) := by
    rw [MeasureTheory.integral_prod _ hi_03, MeasureTheory.integral_prod _ hi_02]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_brillouinMeasure] with ξ₀ h₀
    have hs := (fputK2_swap_symm hpos ((Lp.memLp u).integrable one_le_two) h₀).2
    change (∫ ξ₂, fputWeight ξ₀ ξ₂ * (f (fputResonantMap ξ₀ ξ₂) * f ξ₂) *
        u (fputFourthFreq ξ₀ ξ₂) ∂μB) = fputLinearizedK2 β γ u ξ₀ at hs
    have h1 : ∫ ξ₂, M (ξ₀, ξ₂) * (g₀ (ξ₀, ξ₂) * g₃ (ξ₀, ξ₂)) ∂μB =
        u ξ₀ * ∫ ξ₂, fputWeight ξ₀ ξ₂ * (f (fputResonantMap ξ₀ ξ₂) * f ξ₂) *
          u (fputFourthFreq ξ₀ ξ₂) ∂μB := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ ?_)
      dsimp only [M, g₀, g₃, g]
      have hx0 : f ξ₀ * ((u : T → ℝ) ξ₀ / f ξ₀) = (u : T → ℝ) ξ₀ := mul_div_cancel₀ _ (hf_ne ξ₀)
      have hx3 : f (fputFourthFreq ξ₀ ξ₂) *
          ((u : T → ℝ) (fputFourthFreq ξ₀ ξ₂) / f (fputFourthFreq ξ₀ ξ₂)) =
          (u : T → ℝ) (fputFourthFreq ξ₀ ξ₂) := mul_div_cancel₀ _ (hf_ne _)
      calc fputWeight ξ₀ ξ₂ *
            (f ξ₀ * f (fputResonantMap ξ₀ ξ₂) * f ξ₂ * f (fputFourthFreq ξ₀ ξ₂)) *
            ((u : T → ℝ) ξ₀ / f ξ₀ *
              ((u : T → ℝ) (fputFourthFreq ξ₀ ξ₂) / f (fputFourthFreq ξ₀ ξ₂)))
          = fputWeight ξ₀ ξ₂ * (f (fputResonantMap ξ₀ ξ₂) * f ξ₂) *
              (f ξ₀ * ((u : T → ℝ) ξ₀ / f ξ₀)) *
              (f (fputFourthFreq ξ₀ ξ₂) *
                ((u : T → ℝ) (fputFourthFreq ξ₀ ξ₂) / f (fputFourthFreq ξ₀ ξ₂))) := by ring
        _ = _ := by rw [hx0, hx3]; ring
    have h2 : ∫ ξ₂, M (ξ₀, ξ₂) * (g₀ (ξ₀, ξ₂) * g₂ (ξ₀, ξ₂)) ∂μB =
        u ξ₀ * fputLinearizedK2 β γ u ξ₀ := by
      rw [fputLinearizedK2_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ ?_)
      dsimp only [M, g₀, g₂, g, fputWeight]; rw [fputK2Kernel_def]; dsimp only [f]
      have hx0 : f ξ₀ * ((u : T → ℝ) ξ₀ / f ξ₀) = (u : T → ℝ) ξ₀ := mul_div_cancel₀ _ (hf_ne ξ₀)
      have hx2 : f ξ₂ * ((u : T → ℝ) ξ₂ / f ξ₂) = (u : T → ℝ) ξ₂ := mul_div_cancel₀ _ (hf_ne ξ₂)
      conv_rhs => rw [← hx0, ← hx2]
      ring
    rw [h1, h2, hs]
  have h13_prod_eq : ∫ p, M p * (g₁ p * g₃ p) ∂(Measure.prod μB μB) =
      ∫ p, M p * (g₀ p * g₂ p) ∂(Measure.prod μB μB) := by
    have hm13 : Measurable (fun q : T × T × T × T ↦ g q.1 * g q.2.2.1) :=
      (hg_m.comp measurable_fst).mul (hg_m.comp (measurable_fst.comp (measurable_snd.comp
        measurable_snd)))
    dsimp only [g₀, g₁, g₂, g₃]; exact (hinv_eq (F := fun q ↦ g q.1 * g q.2.2.1) hm13).symm
  have h12_eq : ∫ p, M p * (g₁ p * g₂ p) ∂(Measure.prod μB μB) =
      ∫ p, M p * (g₀ p * g₃ p) ∂(Measure.prod μB μB) := by
    have hm12 : Measurable (fun q : T × T × T × T ↦ g q.1 * g q.2.2.2) :=
      (hg_m.comp measurable_fst).mul (hg_m.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd)))
    dsimp only [g₀, g₁, g₂, g₃]; exact (hinv_eq (F := fun q ↦ g q.1 * g q.2.2.2) hm12).symm
  have hL : -⟪fputLinearizedOpLp β γ hpos u, u⟫_ℝ =
      ⟪fputLinearizedMultOpLp β γ hpos u, u⟫_ℝ + ⟪fputLinearizedK1Lp β γ hpos u, u⟫_ℝ -
        2 * ⟪fputLinearizedK2Lp β γ hpos u, u⟫_ℝ := by
    rw [fputLinearizedOpLp_def, fputLinearizedKLp_def, add_apply, neg_apply, add_apply,
      neg_apply, smul_apply, inner_add_left, inner_neg_left, inner_add_left, inner_neg_left,
      inner_smul_left, conj_trivial]
    ring
  have hexp : (fun p : T × T ↦ M p * (g₃ p + g₂ p - g₀ p - g₁ p) ^ 2) =
      fun p ↦ (M p * g₀ p ^ 2 + M p * g₁ p ^ 2 + M p * g₂ p ^ 2 + M p * g₃ p ^ 2) +
        ((2 : ℝ) * (M p * (g₀ p * g₁ p)) + (2 : ℝ) * (M p * (g₂ p * g₃ p))) -
        ((2 : ℝ) * (M p * (g₀ p * g₂ p)) + (2 : ℝ) * (M p * (g₀ p * g₃ p)) +
          (2 : ℝ) * (M p * (g₁ p * g₂ p)) + (2 : ℝ) * (M p * (g₁ p * g₃ p))) :=
    funext fun p ↦ by ring
  have hi_01' : Integrable (fun p ↦ M p * g₀ p ^ 2 + M p * g₁ p ^ 2) (Measure.prod μB μB) :=
    hi_00.add hi_11
  have hi_012 : Integrable (fun p ↦ M p * g₀ p ^ 2 + M p * g₁ p ^ 2 + M p * g₂ p ^ 2)
      (Measure.prod μB μB) := hi_01'.add hi_22
  have hi_sq : Integrable (fun p ↦ M p * g₀ p ^ 2 + M p * g₁ p ^ 2 + M p * g₂ p ^ 2 +
      M p * g₃ p ^ 2) (Measure.prod μB μB) := hi_012.add hi_33
  have hi_pos : Integrable (fun p ↦ (2 : ℝ) * (M p * (g₀ p * g₁ p)) +
      (2 : ℝ) * (M p * (g₂ p * g₃ p))) (Measure.prod μB μB) :=
    (hi_01.const_mul 2).add (hi_23.const_mul 2)
  have hi_sq_pos : Integrable (fun p ↦ (M p * g₀ p ^ 2 + M p * g₁ p ^ 2 + M p * g₂ p ^ 2 +
      M p * g₃ p ^ 2) + ((2 : ℝ) * (M p * (g₀ p * g₁ p)) +
        (2 : ℝ) * (M p * (g₂ p * g₃ p)))) (Measure.prod μB μB) := hi_sq.add hi_pos
  have hi_n023 : Integrable (fun p ↦ (2 : ℝ) * (M p * (g₀ p * g₂ p)) +
      (2 : ℝ) * (M p * (g₀ p * g₃ p))) (Measure.prod μB μB) :=
    (hi_02.const_mul 2).add (hi_03.const_mul 2)
  have hi_n02312 : Integrable (fun p ↦ (2 : ℝ) * (M p * (g₀ p * g₂ p)) +
      (2 : ℝ) * (M p * (g₀ p * g₃ p)) + (2 : ℝ) * (M p * (g₁ p * g₂ p)))
      (Measure.prod μB μB) := hi_n023.add (hi_12.const_mul 2)
  have hi_neg : Integrable (fun p ↦ (2 : ℝ) * (M p * (g₀ p * g₂ p)) +
      (2 : ℝ) * (M p * (g₀ p * g₃ p)) + (2 : ℝ) * (M p * (g₁ p * g₂ p)) +
      (2 : ℝ) * (M p * (g₁ p * g₃ p))) (Measure.prod μB μB) := hi_n02312.add (hi_13.const_mul 2)
  change -⟪fputLinearizedOpLp β γ hpos u, u⟫_ℝ =
    (1 / 4 : ℝ) * ∫ p : T × T, M p * (g₃ p + g₂ p - g₀ p - g₁ p) ^ 2 ∂(Measure.prod μB μB)
  rw [hexp, integral_sub hi_sq_pos hi_neg, integral_add hi_sq hi_pos,
    integral_add hi_012 hi_33, integral_add hi_01' hi_22,
    integral_add hi_00 hi_11, integral_add (hi_01.const_mul 2) (hi_23.const_mul 2),
    integral_add hi_n02312 (hi_13.const_mul 2), integral_add hi_n023 (hi_12.const_mul 2),
    integral_add (hi_02.const_mul 2) (hi_03.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    h01_eq, h02_eq, h13_eq, h01_eq, h23_eq, h12_eq, h03_eq, h13_prod_eq, hL, hA, hK1, hK2]
  ring

/-- Nonpositivity of the linearized collision operator on $L^2(\mathbb{T})$. -/
theorem inner_fputLinearizedOpLp_nonpos (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) : ⟪fputLinearizedOpLp β γ hpos u, u⟫_ℝ ≤ 0 := by
  have h := inner_fputLinearizedOpLp_eq β γ hpos u
  have hnn : 0 ≤ -⟪fputLinearizedOpLp β γ hpos u, u⟫_ℝ := by
    rw [h]
    refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ ?_)
    exact mul_nonneg (mul_nonneg (fputWeight_nonneg _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg (rayleighJeans_fput_pos hpos _).le
        (rayleighJeans_fput_pos hpos _).le) (rayleighJeans_fput_pos hpos _).le)
        (rayleighJeans_fput_pos hpos _).le)) (sq_nonneg _)
  linarith

private lemma eq_zero_of_isSelfAdjoint_nonpos_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : H →L[ℝ] H}
    (hsym : IsSelfAdjoint L) (hnonpos : ∀ v : H, ⟪L v, v⟫_ℝ ≤ 0) {u : H}
    (hu : ⟪L u, u⟫_ℝ = 0) : L u = 0 := by
  by_contra hne
  have hb : 0 < ‖L u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hc : ⟪L (L u), L u⟫_ℝ ≤ 0 := hnonpos (L u)
  set t : ℝ := ‖L u‖ ^ 2 / (-⟪L (L u), L u⟫_ℝ + 1)
  have ht : 0 < t := div_pos hb (by linarith)
  have hadj : ⟪L (L u), u⟫_ℝ = ⟪L u, L u⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hsym]
  have hquad : ⟪L (u + t • L u), u + t • L u⟫_ℝ =
      ⟪L u, u⟫_ℝ + 2 * t * ‖L u‖ ^ 2 + t ^ 2 * ⟪L (L u), L u⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial, hadj]; ring
  have h1 : t * (-⟪L (L u), L u⟫_ℝ + 1) = ‖L u‖ ^ 2 := div_mul_cancel₀ _ (by linarith)
  nlinarith [mul_pos ht hb, hnonpos (u + t • L u)]

/-- Complete kernel characterization $\ker L = \mathrm{Span}\{\mathfrak{f}_{\beta,\gamma},
\omega \mathfrak{f}_{\beta,\gamma}\}$ inside $L^2(\mathbb{T})$. -/
theorem ker_fputLinearizedOpLp_eq_span (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    LinearMap.ker (fputLinearizedOpLp β γ hpos).toLinearMap = rayleighJeansSpanL2 β γ hpos := by
  set f := rayleighJeans fputDispersion β γ
  ext u; rw [LinearMap.mem_ker]; change fputLinearizedOpLp β γ hpos u = 0 ↔ _
  constructor
  · intro hLu
    have h0 : -⟪fputLinearizedOpLp β γ hpos u, u⟫_ℝ = 0 := by simp [hLu]
    rw [inner_fputLinearizedOpLp_eq β γ hpos u, mul_eq_zero,
      or_iff_right (by positivity : (1 / 4 : ℝ) ≠ 0)] at h0
    set g : T → ℝ := fun ξ ↦ (u : T → ℝ) ξ / f ξ
    set M : T × T → ℝ := fun p ↦ fputWeight p.1 p.2 *
      (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2))
    obtain ⟨hg_int, hi0, hi1, hi2, hi3⟩ := fputDirichlet_integrable hpos u
    have hf_nn : ∀ ξ, 0 ≤ f ξ := fun ξ ↦ (rayleighJeans_fput_pos hpos ξ).le
    have hf_m := (rayleighJeans_fput_continuous hpos).measurable
    have hg_m : Measurable g := (Lp.stronglyMeasurable u).measurable.div hf_m
    have hM_nn : ∀ p, 0 ≤ M p := fun p ↦
      mul_nonneg (fputWeight_nonneg _ _) (mul_nonneg (mul_nonneg (mul_nonneg (hf_nn _) (hf_nn _))
        (hf_nn _)) (hf_nn _))
    have hD_int : Integrable (fun p : T × T ↦
        M p * (g (fputFourthFreq p.1 p.2) + g p.2 - g p.1 - g (fputResonantMap p.1 p.2)) ^ 2)
        (Measure.prod μB μB) := by
      have hm1 := measurable_fputResonantMap_uncurry; have hm3 := measurable_fputFourthFreq_uncurry
      have hm_w := measurable_fputWeight_uncurry
      have hm_all : Measurable (fun p : T × T ↦ M p * (g (fputFourthFreq p.1 p.2) + g p.2 -
          g p.1 - g (fputResonantMap p.1 p.2)) ^ 2) := by
        dsimp only [M]; fun_prop
      refine ((((hi3.add hi2).add hi0).add hi1).const_mul (4 : ℝ)).mono' hm_all.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hM_nn p) (sq_nonneg _))]
      have hsq : (g (fputFourthFreq p.1 p.2) + g p.2 - g p.1 - g (fputResonantMap p.1 p.2)) ^ 2 ≤
          4 * (g (fputFourthFreq p.1 p.2) ^ 2 + g p.2 ^ 2 + g p.1 ^ 2 +
            g (fputResonantMap p.1 p.2) ^ 2) := by
        nlinarith [sq_nonneg (g (fputFourthFreq p.1 p.2) - g p.2),
          sq_nonneg (g (fputFourthFreq p.1 p.2) + g p.1),
          sq_nonneg (g (fputFourthFreq p.1 p.2) + g (fputResonantMap p.1 p.2)),
          sq_nonneg (g p.2 + g p.1), sq_nonneg (g p.2 + g (fputResonantMap p.1 p.2)),
          sq_nonneg (g p.1 - g (fputResonantMap p.1 p.2))]
      dsimp only [Pi.mul_apply, Pi.add_apply]; nlinarith [hM_nn p]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun p ↦ mul_nonneg (hM_nn p) (sq_nonneg _))
      hD_int).mp h0
    have hae_pos : ∀ᵐ p : T × T ∂(Measure.prod μB μB), 0 < M p := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μB)).ae
          ae_ne_zero_brillouinMeasure,
        (Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB)).ae ae_ne_zero_brillouinMeasure,
        quasiMeasurePreserving_fputResonantMap.ae ae_ne_zero_brillouinMeasure,
        qmp_fputFourthFreq.ae ae_ne_zero_brillouinMeasure] with p h0' h2' h1' h3'
      exact mul_pos (div_pos (mul_pos (mul_pos (mul_pos ((fputDispersion_pos_iff _).2 h0')
        ((fputDispersion_pos_iff _).2 h1')) ((fputDispersion_pos_iff _).2 h2'))
        ((fputDispersion_pos_iff _).2 h3')) (Real.sqrt_pos.mpr (fputDenominatorPlus_pos _ _)))
        (mul_pos (mul_pos (mul_pos (rayleighJeans_fput_pos hpos _) (rayleighJeans_fput_pos hpos _))
          (rayleighJeans_fput_pos hpos _)) (rayleighJeans_fput_pos hpos _))
    have hinv_ae : IsCollisionalInvariantAE fputResonantMap g := by
      rw [isCollisionalInvariantAE_def]
      filter_upwards [hae0, hae_pos] with p hp hpos_p
      dsimp only [Pi.zero_apply] at hp
      rw [mul_eq_zero, or_iff_right hpos_p.ne', sq_eq_zero_iff, fputFourthFreq_def] at hp
      linarith
    obtain ⟨c₀, c₁, hc⟩ := (fput_collisional_invariants_L1 hg_int).mp hinv_ae
    rw [mem_rayleighJeansSpanL2_iff]; refine ⟨c₀, c₁, Lp.ext_iff.mpr ?_⟩
    filter_upwards [Lp.coeFn_add (c₀ • rayleighJeansL2 β γ hpos)
        (c₁ • dispMulRayleighJeansL2 β γ hpos),
      Lp.coeFn_smul c₀ (rayleighJeansL2 β γ hpos),
      Lp.coeFn_smul c₁ (dispMulRayleighJeansL2 β γ hpos),
      rayleighJeansL2_coeFn β γ hpos, dispMulRayleighJeansL2_coeFn β γ hpos, hc]
      with ξ hadd hs1 hs2 hf1 hf2 hcg
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2
    have hcg' : (u : T → ℝ) ξ / f ξ = c₀ + c₁ * fputDispersion ξ := hcg
    rw [div_eq_iff (rayleighJeans_fput_pos hpos ξ).ne'] at hcg'
    rw [hadd, hs1, hs2, hf1, hf2, hcg']; ring
  · intro hu
    obtain ⟨c₀, c₁, rfl⟩ := mem_rayleighJeansSpanL2_iff.mp hu
    set v := c₀ • rayleighJeansL2 β γ hpos + c₁ • dispMulRayleighJeansL2 β γ hpos
    have hv_ae : (v : T → ℝ) =ᵐ[μB] fun ξ ↦ (c₀ + c₁ * fputDispersion ξ) * f ξ := by
      filter_upwards [Lp.coeFn_add (c₀ • rayleighJeansL2 β γ hpos)
          (c₁ • dispMulRayleighJeansL2 β γ hpos),
        Lp.coeFn_smul c₀ (rayleighJeansL2 β γ hpos),
        Lp.coeFn_smul c₁ (dispMulRayleighJeansL2 β γ hpos),
        rayleighJeansL2_coeFn β γ hpos, dispMulRayleighJeansL2_coeFn β γ hpos]
        with ξ hadd hs1 hs2 hf1 hf2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2
      rw [hadd, hs1, hs2, hf1, hf2]; ring
    have hae_zero : ∀ᵐ p : T × T ∂(Measure.prod μB μB),
        (v (fputFourthFreq p.1 p.2) / f (fputFourthFreq p.1 p.2) + v p.2 / f p.2 -
          v p.1 / f p.1 - v (fputResonantMap p.1 p.2) / f (fputResonantMap p.1 p.2)) = 0 := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μB)).ae hv_ae,
        (Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB)).ae hv_ae,
        quasiMeasurePreserving_fputResonantMap.ae hv_ae, qmp_fputFourthFreq.ae hv_ae]
        with p h0' h2' h1' h3'
      dsimp only [Function.comp_apply, Function.uncurry] at h1' h3'
      rw [h0', h1', h2', h3', mul_div_cancel_right₀ _ (rayleighJeans_fput_pos hpos _).ne',
        mul_div_cancel_right₀ _ (rayleighJeans_fput_pos hpos _).ne',
        mul_div_cancel_right₀ _ (rayleighJeans_fput_pos hpos _).ne',
        mul_div_cancel_right₀ _ (rayleighJeans_fput_pos hpos _).ne']
      linear_combination -c₁ * fputResonantMap_energy_conservation p.1 p.2
    have hinner0 : ⟪fputLinearizedOpLp β γ hpos v, v⟫_ℝ = 0 := by
      have hint0 : ∫ p : T × T,
          (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
            fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2)) *
          (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2)) *
          (v (fputFourthFreq p.1 p.2) / f (fputFourthFreq p.1 p.2) + v p.2 / f p.2 -
            v p.1 / f p.1 - v (fputResonantMap p.1 p.2) / f (fputResonantMap p.1 p.2)) ^ 2
          ∂(Measure.prod μB μB) = 0 := by
        trans ∫ _ : T × T, (0 : ℝ) ∂(Measure.prod μB μB)
        · exact integral_congr_ae (hae_zero.mono fun p hp ↦ by dsimp only; rw [hp]; ring)
        · simp
      have hneg0 : -⟪fputLinearizedOpLp β γ hpos v, v⟫_ℝ = 0 := by
        rw [inner_fputLinearizedOpLp_eq β γ hpos v, hint0, mul_zero]
      linarith
    exact eq_zero_of_isSelfAdjoint_nonpos_inner (isSelfAdjoint_fputLinearizedOpLp β γ hpos)
      (inner_fputLinearizedOpLp_nonpos β γ hpos) hinner0

@[simp, grind =] theorem mem_ker_fputLinearizedOpLp_iff {β γ : ℝ}
    {hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ} {u : Lp ℝ 2 brillouinMeasure} :
    fputLinearizedOpLp β γ hpos u = 0 ↔ u ∈ rayleighJeansSpanL2 β γ hpos := by
  change (fputLinearizedOpLp β γ hpos).toLinearMap u = 0 ↔ _
  rw [← LinearMap.mem_ker, ker_fputLinearizedOpLp_eq_span β γ hpos]

end DirichletAndKernel

end Papers.arxiv_2606_01358

end
end
