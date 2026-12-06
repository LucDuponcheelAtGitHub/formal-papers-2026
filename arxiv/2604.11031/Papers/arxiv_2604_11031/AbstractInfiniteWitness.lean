module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkDefs
public import Papers.arxiv_2604_11031.MainWellPosednessISS

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Infinite-Coupling Half-Line PDE Network Witness for Abstract Small-Gain ISS

Constructs an `ℕ`-indexed 1D damped half-line transport PDE boundary control network on
`X = ℓ¹(ℕ; L¹(0, ∞))` and `Y = ℓ¹(ℕ)` jointly inhabiting `BoundaryCouplingAssumptions` and all
hypotheses of Theorem 3.1, Theorem 3.2, eq. `(3.6)`, and Remark 3.2 in
`arXiv:2604.11031v1` under standard Lean axioms.

## Source correspondence
Reference: `Yassine_ISS.tex` (`arXiv:2604.11031v1`), Section 3
(Theorems 3.1–3.2, eq. `(3.6)`, Remark 3.2).
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal
namespace Papers.arxiv_2604_11031

/-! ### 1. Carriers, 1D Half-Line AC Domain, and Unbounded Trace / Coupling Operators -/

/-- Single half-line edge state space $L^1(0, \infty)$. -/
abbrev HalfLineEdge : Type := ↥(MeasureTheory.Lp ℝ 1 posRayMeasure)
/-- Infinite network state space $X := \ell^1(\mathbb{N}; L^1(0, \infty))$. -/
abbrev HalfLineNetworkState : Type := ↥(lp (fun _ : ℕ ↦ HalfLineEdge) 1)
/-- Infinite boundary and control space $Y := \ell^1(\mathbb{N})$. -/
abbrev HalfLineBoundary : Type := ↥(lp (fun _ : ℕ ↦ ℝ) 1)
private abbrev HlE := HalfLineEdge
private abbrev HlS := HalfLineNetworkState
private abbrev HlB := HalfLineBoundary
private abbrev pRM := posRayMeasure
private abbrev S1 := @lp.single
private abbrev ivInt := @intervalIntegral.integral_of_le
private abbrev pRM_res := intervalMeasure_eq_posRayMeasure_restrict
private abbrev eLp1 := @eLpNorm_one_eq_lintegral_eNorm
private abbrev intNorm := @integral_norm_eq_lintegral_eNorm
private lemma lp0 {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] (j : ℕ) :
    (0 : ↥(lp E 1)) j = 0 := rfl
private lemma lpA {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] (x y : ↥(lp E 1)) (j : ℕ) :
    (x + y) j = x j + y j := rfl
private lemma lpM {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (c : ℝ) (x : ↥(lp E 1)) (j : ℕ) : (c • x) j = c • x j := rfl
private lemma lpS {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] (x : ↥(lp E 1)) :
    HasSum (fun j : ℕ ↦ ‖x j‖) ‖x‖ := by
  simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x
private lemma fmcPR : IsFiniteMeasureOnCompacts pRM := by
  dsimp [pRM]; rw [posRayMeasure_def]; infer_instance
private lemma intIoc (u : HlE) (x : ℝ) : IntegrableOn u (Ioc 0 x) volume := by
  rw [IntegrableOn, ← intervalMeasure_def, pRM_res]; exact (L1.integrable_coeFn u).restrict
private lemma aePos : ∀ᵐ x ∂pRM, 0 < x := by
  dsimp [pRM]; rw [posRayMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
private lemma setIntCongr {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[pRM] u₂) (x : ℝ) :
    ∫ s in Ioc 0 x, u₁ s = ∫ s in Ioc 0 x, u₂ s := by
  rw [← intervalMeasure_def, pRM_res]; exact integral_congr_ae (ae_restrict_of_ae h)
private lemma coeAdd (u v : HlE) : ((u + v : HlE) : ℝ → ℝ) =ᵐ[pRM] fun s ↦ u s + v s :=
  (Lp.coeFn_add u v).mono fun _ h ↦ h ▸ rfl
private lemma coeSmul (c : ℝ) (u : HlE) : ((c • u : HlE) : ℝ → ℝ) =ᵐ[pRM] fun s ↦ c * u s :=
  (Lp.coeFn_smul c u).mono fun _ h ↦ h ▸ rfl
private lemma aeL1Norm {v : ℝ → ℝ} (hv : MemLp v 1 pRM) : ‖hv.toLp v‖ = ∫ x, ‖v x‖ ∂pRM := by
  rw [Lp.norm_toLp, eLp1 hv.aestronglyMeasurable, ← intNorm hv.aestronglyMeasurable]
private lemma lpSingleNe {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] {j k : ℕ}
    (h : k ≠ j) (v : E j) : S1 1 j v k = 0 := lp.single_apply_ne 1 j v h
/-- Coordinatewise 1D absolutely continuous representation on $(0, \infty)$. -/
@[expose] def IsHalfLineACRep (f : HalfLineNetworkState) (y : HalfLineBoundary)
    (df : HalfLineNetworkState) : Prop :=
  ∀ j : ℕ, ∀ᵐ x ∂posRayMeasure, (f j : ℝ → ℝ) x = y j + ∫ s in Ioc 0 x, (df j : ℝ → ℝ) s
/-- Definitional unfolding of `IsHalfLineACRep`. -/
theorem isHalfLineACRep_def (f : HalfLineNetworkState) (y : HalfLineBoundary)
    (df : HalfLineNetworkState) : IsHalfLineACRep f y df = ∀ j : ℕ, ∀ᵐ x ∂posRayMeasure,
      (f j : ℝ → ℝ) x = y j + ∫ s in Ioc 0 x, (df j : ℝ → ℝ) s := by rfl
/-- Logical equivalence for `IsHalfLineACRep`. -/
@[simp, grind =] theorem isHalfLineACRep_iff (f : HalfLineNetworkState) (y : HalfLineBoundary)
    (df : HalfLineNetworkState) : IsHalfLineACRep f y df ↔ ∀ j : ℕ, ∀ᵐ x ∂posRayMeasure,
      (f j : ℝ → ℝ) x = y j + ∫ s in Ioc 0 x, (df j : ℝ → ℝ) s := Iff.rfl
/-- Zero belongs to `IsHalfLineACRep`. -/
theorem IsHalfLineACRep.zero : IsHalfLineACRep 0 0 0 := fun j ↦ by
  have hz : ((0 : HlE) : ℝ → ℝ) =ᵐ[pRM] 0 := Lp.coeFn_zero ℝ 1 pRM
  filter_upwards [hz] with x hx; rw [lp0, lp0, hx, Pi.zero_apply, setIntCongr hz x]; simp
/-- Addition closure of `IsHalfLineACRep`. -/
theorem IsHalfLineACRep.add {f₁ f₂ : HalfLineNetworkState} {y₁ y₂ : HalfLineBoundary}
    {df₁ df₂ : HalfLineNetworkState} (h₁ : IsHalfLineACRep f₁ y₁ df₁)
    (h₂ : IsHalfLineACRep f₂ y₂ df₂) : IsHalfLineACRep (f₁ + f₂) (y₁ + y₂) (df₁ + df₂) := fun j ↦ by
  rw [lpA, lpA, lpA]; filter_upwards [Lp.coeFn_add (f₁ j) (f₂ j), h₁ j, h₂ j] with x hf a b
  rw [hf, Pi.add_apply, setIntCongr (coeAdd (df₁ j) (df₂ j)) x,
    integral_add (intIoc (df₁ j) x) (intIoc (df₂ j) x), a, b]; ring
/-- Scalar-multiplication closure of `IsHalfLineACRep`. -/
theorem IsHalfLineACRep.smul (c : ℝ) {f : HalfLineNetworkState} {y : HalfLineBoundary}
    {df : HalfLineNetworkState} (hf : IsHalfLineACRep f y df) :
    IsHalfLineACRep (c • f) (c • y) (c • df) := fun j ↦ by
  rw [lpM, lpM, lpM, smul_eq_mul]; filter_upwards [Lp.coeFn_smul c (f j), hf j] with x hfx hx
  rw [hfx, Pi.smul_apply, smul_eq_mul, setIntCongr (coeSmul c (df j)) x, integral_const_mul, hx]
  ring
private lemma hlPrim (c : ℝ) (u : HlE) :
    Continuous (fun x : ℝ ↦ c + ∫ s in (0 : ℝ)..x, (Ioi (0 : ℝ)).indicator u s) ∧ ∀ x > 0,
      c + (∫ s in (0 : ℝ)..x, (Ioi (0 : ℝ)).indicator u s) = c + ∫ s in Ioc 0 x, u s := by
  have hi : Integrable ((Ioi (0 : ℝ)).indicator u) volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]; change Integrable u (volume.restrict (Ioi 0))
    rw [← posRayMeasure_def]; exact L1.integrable_coeFn u
  refine ⟨continuous_const.add (hi.continuous_primitive 0), fun x hx ↦ congrArg (c + ·) ?_⟩
  rw [ivInt hx.le]; exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ indicator_of_mem hs.1 u
private lemma nnIci {F : ℝ → ℝ} (hF : Continuous F) (hae : ∀ᵐ x ∂pRM, 0 ≤ F x) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ F x := by
  have h1 : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))), ¬ F z < 0 := by
    dsimp [pRM] at hae; rw [posRayMeasure_def] at hae; exact hae.mono fun _ h ↦ not_lt.mpr h
  rw [ae_iff] at h1; simp only [not_not] at h1
  rw [Measure.restrict_apply (isOpen_lt hF continuous_const).measurableSet, inter_comm,
    (isOpen_Ioi.inter (isOpen_lt hF continuous_const)).measure_eq_zero_iff volume] at h1
  exact (isClosed_le continuous_const hF).closure_subset_iff.mpr (fun z hz ↦ not_lt.mp fun hlt ↦
    eq_empty_iff_forall_notMem.mp h1 z ⟨hz, hlt⟩) (by simpa [closure_Ioi] using hx)
private lemma eq0Ici {F : ℝ → ℝ} (hF : Continuous F) (hae : ∀ᵐ x ∂pRM, F x = 0) {x : ℝ}
    (hx : 0 ≤ x) : F x = 0 :=
  le_antisymm (neg_nonneg.mp (nnIci hF.neg (hae.mono fun _ h ↦ by simp [h]) hx))
    (nnIci hF (hae.mono fun _ h ↦ h.ge) hx)
/-- Uniqueness of trace `y` at `0` and weak derivative `df` in `IsHalfLineACRep`. -/
theorem isHalfLineACRep_unique {f : HalfLineNetworkState} {y₁ y₂ : HalfLineBoundary}
    {df₁ df₂ : HalfLineNetworkState} (h₁ : IsHalfLineACRep f y₁ df₁)
    (h₂ : IsHalfLineACRep f y₂ df₂) : y₁ = y₂ ∧ df₁ = df₂ := by
  have hj : ∀ j : ℕ, y₁ j = y₂ j ∧ df₁ j = df₂ j := fun j ↦ by
    let c := y₁ j - y₂ j; let u := df₁ j - df₂ j; obtain ⟨hFc, hFeq⟩ := hlPrim c u
    let F : ℝ → ℝ := fun x ↦ c + ∫ s in (0 : ℝ)..x, (Ioi (0 : ℝ)).indicator u s
    have hFa : ∀ᵐ x ∂pRM, F x = 0 := by
      have hsa : (u : ℝ → ℝ) =ᵐ[pRM] fun s ↦ (df₁ j : ℝ → ℝ) s - (df₂ j : ℝ → ℝ) s :=
        (Lp.coeFn_sub (df₁ j) (df₂ j)).mono fun _ hs ↦ by rw [hs, Pi.sub_apply]
      filter_upwards [aePos, h₁ j, h₂ j] with x hx a b
      dsimp [F]; rw [hFeq x hx, setIntCongr hsa x,
        integral_sub (intIoc (df₁ j) x) (intIoc (df₂ j) x)]; dsimp [c]; linarith
    have hc0 : c = 0 := by simpa [F] using eq0Ici hFc hFa le_rfl
    have hu0 : (u : ℝ → ℝ) =ᵐ[pRM] 0 := by
      let fn : ℝ → ℝ := u
      have hiU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1) := by
        ext x; exact ⟨fun hx ↦ mem_iUnion.mpr ⟨⌊x⌋₊, hx, by exact_mod_cast Nat.lt_floor_add_one x⟩,
          fun h ↦ let ⟨_, h, _⟩ := mem_iUnion.mp h; h⟩
      change ∀ᵐ x ∂pRM, fn x = 0; dsimp [pRM]; rw [posRayMeasure_def, hiU, ae_restrict_iUnion_iff]
      intro n; have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by positivity : (0 : ℝ) ≤ n + 1)).mpr (intIoc u (n + 1))
      rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
      filter_upwards [hh.ae_hasDerivAt_integral] with x hx hxm
      exact (hx (by rw [uIcc_of_le (by positivity)]; exact ⟨hxm.1.le, hxm.2.le⟩) 0
        left_mem_uIcc).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxm) fun z hz ↦ by
            have h1 := eq0Ici hFc hFa hz.1.le
            rwa [hFeq z hz.1, hc0, zero_add, ← ivInt hz.1.le] at h1))
    exact ⟨sub_eq_zero.mp hc0,
      sub_eq_zero.mp (Lp.ext_iff.mpr (hu0.trans (Lp.coeFn_zero ℝ 1 pRM).symm))⟩
  exact ⟨lp.ext (funext fun j ↦ (hj j).1), lp.ext (funext fun j ↦ (hj j).2)⟩
/-- Coordinatewise $W^{1, 1}(0, \infty)$ domain in `HalfLineNetworkState`. -/
def HalfLineACDomain : Submodule ℝ HalfLineNetworkState where
  carrier := {f | ∃ y df, IsHalfLineACRep f y df}
  zero_mem' := ⟨0, 0, IsHalfLineACRep.zero⟩
  add_mem' := fun ⟨y₁, df₁, h₁⟩ ⟨y₂, df₂, h₂⟩ ↦ ⟨y₁ + y₂, df₁ + df₂, h₁.add h₂⟩
  smul_mem' := fun c _ ⟨y, df, hf⟩ ↦ ⟨c • y, c • df, hf.smul c⟩
private lemma acSpec (f : HalfLineACDomain) :
    IsHalfLineACRep f.1 (Classical.choose f.2) (Classical.choose (Classical.choose_spec f.2)) :=
  Classical.choose_spec (Classical.choose_spec f.2)
private def hlDerivAux : HalfLineACDomain →ₗ[ℝ] HlS where
  toFun f := Classical.choose (Classical.choose_spec f.2)
  map_add' f₁ f₂ := (isHalfLineACRep_unique (acSpec (f₁ + f₂)) ((acSpec f₁).add (acSpec f₂))).2
  map_smul' c f := (isHalfLineACRep_unique (acSpec (c • f)) ((acSpec f).smul c)).2
/-- Maximal damped half-line transport operator $\tilde{A} f := -\partial_x f - f$. -/
def halfLineMaxOp : HalfLineNetworkState →ₗ.[ℝ] HalfLineNetworkState where
  domain := HalfLineACDomain; toFun := -hlDerivAux - HalfLineACDomain.subtype
private abbrev hlMax := halfLineMaxOp
/-- Membership characterization for `halfLineMaxOp.domain`. -/
@[simp, grind =] theorem mem_halfLineMaxOp_domain_iff (f : HalfLineNetworkState) :
    f ∈ halfLineMaxOp.domain ↔ ∃ y df, IsHalfLineACRep f y df := by rfl
/-- Unbounded boundary trace operator $G : D(\tilde{A}) \toₗ[\mathbb{R}] \ell^1(\mathbb{N})$. -/
def halfLineTraceZero : halfLineMaxOp.domain →ₗ[ℝ] HalfLineBoundary where
  toFun f := Classical.choose f.2
  map_add' f₁ f₂ := (isHalfLineACRep_unique (acSpec (f₁ + f₂)) ((acSpec f₁).add (acSpec f₂))).1
  map_smul' c f := (isHalfLineACRep_unique (acSpec (c • f)) ((acSpec f).smul c)).1
private abbrev hlTr := halfLineTraceZero
/-- Weak spatial derivative $\partial_x : D(\tilde{A}) \toₗ[\mathbb{R}] X$. -/
def halfLineDeriv : halfLineMaxOp.domain →ₗ[ℝ] HalfLineNetworkState := hlDerivAux
private abbrev hlDer := halfLineDeriv
/-- Action of `halfLineMaxOp`: $\tilde{A} f = -\partial_x f - f$. -/
@[simp, grind =] theorem halfLineMaxOp_apply (f : halfLineMaxOp.domain) :
    halfLineMaxOp f = -halfLineDeriv f - (f : HalfLineNetworkState) := by rfl
/-- Canonical AC representation of any `f : halfLineMaxOp.domain`. -/
theorem isHalfLineACRep_halfLineTraceZero_halfLineDeriv (f : halfLineMaxOp.domain) :
    IsHalfLineACRep (f : HalfLineNetworkState) (halfLineTraceZero f) (halfLineDeriv f) := acSpec f
/-- Identification of `halfLineTraceZero` and `halfLineDeriv` from `IsHalfLineACRep`. -/
theorem halfLineTraceZero_and_halfLineDeriv_eq_of_isHalfLineACRep {f : HalfLineNetworkState}
    {y : HalfLineBoundary} {df : HalfLineNetworkState} (h : IsHalfLineACRep f y df) :
    ∃ hf : f ∈ halfLineMaxOp.domain,
      halfLineTraceZero ⟨f, hf⟩ = y ∧ halfLineDeriv ⟨f, hf⟩ = df :=
  ⟨⟨y, df, h⟩, isHalfLineACRep_unique (acSpec ⟨f, ⟨y, df, h⟩⟩) h⟩
private abbrev acId := @halfLineTraceZero_and_halfLineDeriv_eq_of_isHalfLineACRep
private def int01CLM : HlE →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun u ↦ ∫ s in Ioc 0 1, u s
    map_add' := fun a b ↦
      (setIntCongr (coeAdd a b) 1).trans (integral_add (intIoc a 1) (intIoc b 1))
    map_smul' := fun c u ↦ by
      simpa only [RingHom.id_apply, smul_eq_mul] using
        (setIntCongr (coeSmul c u) 1).trans (integral_const_mul c _) }
  1 (fun u ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, ← intervalMeasure_def, pRM_res, Lp.norm_def,
      eLp1 (Lp.aestronglyMeasurable u), ← intNorm (Lp.aestronglyMeasurable u)]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
      (L1.integrable_coeFn u).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)))
private lemma norm_int01CLM : ‖int01CLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Unbounded interior point-evaluation map $f \mapsto (f_j(1))_{j \in \mathbb{N}}$. -/
def halfLineEvalOne : halfLineMaxOp.domain →ₗ[ℝ] HalfLineBoundary :=
  hlTr + (diagLpOneCLM (fun _ : ℕ ↦ int01CLM) 1 zero_le_one
    (fun _ ↦ norm_int01CLM)).toLinearMap.comp hlDer
private abbrev hlEv := halfLineEvalOne
/-- Coordinate evaluation of `halfLineEvalOne`. -/
@[simp, grind =] theorem halfLineEvalOne_apply (f : halfLineMaxOp.domain) (j : ℕ) :
    halfLineEvalOne f j =
      halfLineTraceZero f j + ∫ s in Ioc 0 1, (halfLineDeriv f j : ℝ → ℝ) s := by
  unfold halfLineEvalOne; rw [LinearMap.add_apply, lpA, LinearMap.comp_apply, coe_coe,
    diagLpOneCLM_apply]; rfl
/-- Positivity of `halfLineEvalOne`: if $0 \le f$ in $X$, then $0 \le f_j(1)$ for every $j$. -/
theorem halfLineEvalOne_nonneg {f : halfLineMaxOp.domain} (hf : 0 ≤ (f : HalfLineNetworkState)) :
    0 ≤ halfLineEvalOne f := by
  rw [lp.nonneg_iff] at hf ⊢; intro j; obtain ⟨hFc, hFeq⟩ := hlPrim (hlTr f j) (hlDer f j)
  have h1 := nnIci hFc (by
    filter_upwards [aePos, (Lp.coeFn_nonneg (f.1 j)).mpr (hf j),
      isHalfLineACRep_halfLineTraceZero_halfLineDeriv f j] with x hx hnn hr
    rw [hFeq x hx, ← hr]; exact hnn) zero_le_one
  rwa [hFeq 1 zero_lt_one, ← halfLineEvalOne_apply] at h1
/-- Strictly positive all-to-all infinite routing matrix $M_{ij} := \frac{1}{4}(1/2)^{i+j+2}$. -/
def halfLineRoutingMatrix (i j : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + j + 2)
/-- Definitional unfolding of `halfLineRoutingMatrix`. -/
theorem halfLineRoutingMatrix_def (i j : ℕ) :
    halfLineRoutingMatrix i j = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + j + 2) := by rfl
/-- Strict all-to-all positivity: `0 < halfLineRoutingMatrix i j` for every `i, j : ℕ`. -/
theorem halfLineRoutingMatrix_pos (i j : ℕ) : 0 < halfLineRoutingMatrix i j := by
  rw [halfLineRoutingMatrix_def]; positivity
private lemma hsHalf : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) 1 := by
  simpa only [pow_succ', show (1 / 2 : ℝ) * 2 = 1 by norm_num] using
    hasSum_geometric_two.mul_left (1 / 2 : ℝ)
private def routVec : HlB := ⟨fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1), memℓp_gen <| by
  simpa [ENNReal.toReal_one, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ (_ + 1))] using
    hsHalf.summable⟩
private lemma sumRoutFn (y : HlB) :
    Summable (fun j : ℕ ↦ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) * y j) ∧
      |∑' j : ℕ, ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) * y j| ≤ (1 / 8 : ℝ) * ‖y‖ := by
  have hy := lpS y
  have hdom : ∀ j : ℕ, |((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) * y j| ≤ (1 / 8 : ℝ) * ‖y j‖ :=
    fun j ↦ by
      rw [abs_mul, abs_of_pos (by positivity), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by
        linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          (by omega : 1 ≤ j + 1)]) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdom (hy.summable.mul_left (1 / 8 : ℝ))
  exact ⟨hs.of_abs, (le_of_tendsto_of_tendsto hs.of_abs.hasSum.norm hs.hasSum (Eventually.of_forall
    fun s ↦ (norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ Real.norm_eq_abs _))).trans
    (hasSum_le_of_le hs.hasSum (hy.mul_left (1 / 8 : ℝ)) hdom)⟩
private def routFnCLM : HlB →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun y ↦ ∑' j : ℕ, ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) * y j
    map_add' := fun a b ↦ by
      simp only [lpA, mul_add]; exact (sumRoutFn a).1.tsum_add (sumRoutFn b).1
    map_smul' := fun c y ↦ by
      simp only [lpM, smul_eq_mul, RingHom.id_apply]; rw [← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring } (1 / 8 : ℝ) (fun y ↦ (sumRoutFn y).2)
/-- Bounded positive all-to-all routing operator $M \in \mathcal{L}(\ell^1(\mathbb{N}))$. -/
def halfLineRoutingCLM : HalfLineBoundary →L[ℝ] HalfLineBoundary := routFnCLM.smulRight routVec
private abbrev hlM := halfLineRoutingCLM
/-- Coordinate evaluation of `halfLineRoutingCLM`. -/
@[simp, grind =] theorem halfLineRoutingCLM_apply (y : HalfLineBoundary) (i : ℕ) :
    halfLineRoutingCLM y i = ∑' j : ℕ, halfLineRoutingMatrix i j * y j := by
  change (∑' j : ℕ, ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) * y j) * (1 / 2 : ℝ) ^ (i + 1) = _
  rw [← tsum_mul_right]; refine tsum_congr fun j ↦ ?_
  rw [halfLineRoutingMatrix_def, show i + j + 2 = (i + 1) + (j + 1) by omega, pow_add]; ring
/-- Norm bound `‖halfLineRoutingCLM‖ ≤ 1 / 8`. -/
theorem norm_halfLineRoutingCLM_le : ‖halfLineRoutingCLM‖ ≤ (1 / 8 : ℝ) := by
  have hv : ‖routVec‖ = 1 := (lpS routVec).unique <| by
    simpa only [Real.norm_eq_abs, routVec,
      abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ (_ + 1))] using hsHalf
  rw [halfLineRoutingCLM, norm_smulRight_apply, hv, mul_one]
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
/-- Positivity of `halfLineRoutingCLM`. -/
theorem halfLineRoutingCLM_nonneg {y : HalfLineBoundary} (hy : 0 ≤ y) :
    0 ≤ halfLineRoutingCLM y := by
  rw [lp.nonneg_iff] at hy ⊢; intro i; rw [halfLineRoutingCLM_apply]
  exact tsum_nonneg fun j ↦ mul_nonneg (halfLineRoutingMatrix_pos i j).le (hy j)
/-- Unbounded coupling $P := M \circ \delta_1 : D(\tilde{A}) \toₗ[\mathbb{R}] Y$. -/
def halfLineCouplingP : halfLineMaxOp.domain →ₗ[ℝ] HalfLineBoundary := hlM.toLinearMap.comp hlEv
/-- Evaluation of `halfLineCouplingP`. -/
@[simp, grind =] theorem halfLineCouplingP_apply (f : halfLineMaxOp.domain) :
    halfLineCouplingP f = halfLineRoutingCLM (halfLineEvalOne f) := by rfl
/-- Cone positivity of `halfLineCouplingP` on `halfLineMaxOp.domain`. -/
theorem halfLineCouplingP_nonneg (z : halfLineMaxOp.domain) (hz : 0 ≤ (z : HalfLineNetworkState)) :
    0 ≤ halfLineCouplingP z := halfLineRoutingCLM_nonneg (halfLineEvalOne_nonneg hz)

/-! ### 2. Explicit Uncoupled Volterra Resolvent, Exact `AL`-Norm, and Spectral Bound -/

private lemma expAbsBound {c z r : ℝ} (hz0 : 0 ≤ z) (hzr : z ≤ r) :
    Real.exp (c * z) ≤ Real.exp (|c| * r) :=
  Real.exp_le_exp.mpr <| (le_abs_self _).trans <| (abs_mul c z).trans_le <| by
    rw [abs_of_nonneg hz0]; exact mul_le_mul_of_nonneg_left hzr (abs_nonneg c)
private lemma intExpMulEdge (c : ℝ) (u : HlE) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (c * y) * u y) (Ioc 0 x) volume := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Ioc_eq_empty (not_lt.mpr hx)]; exact integrableOn_empty
  · refine ((intIoc u x).norm.const_mul (Real.exp (|c| * x))).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul (intIoc u x).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (expAbsBound hy.1.le hy.2) (norm_nonneg _)
private lemma intExpShift {α : ℝ} (hα : 0 < α) (y : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-α * (x - y))) (Ioi y) volume ∧
      ∫ x : ℝ in Ioi y, Real.exp (-α * (x - y)) = α⁻¹ := by
  rw [show (fun x : ℝ ↦ Real.exp (-α * (x - y))) = fun x ↦ Real.exp (α * y) * Real.exp ((-α) * x)
    from funext fun _ ↦ by rw [← Real.exp_add]; congr 1; ring]
  refine ⟨(integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hα) y,
    show Real.exp (α * y) * (-Real.exp ((-α) * y) / -α) =
      (Real.exp (α * y) * Real.exp ((-α) * y)) / α by ring,
    ← Real.exp_add, show α * y + (-α) * y = 0 by ring, Real.exp_zero, one_div]
private lemma volterraProps {α : ℝ} (hα : 0 < α) (u : HlE) :
    let v : ℝ → ℝ := fun x ↦ ∫ y in Ioc 0 x, Real.exp (-α * (x - y)) * u y
    ∃ hm : MemLp v 1 pRM, ‖hm.toLp v‖ ≤ α⁻¹ * ‖u‖ ∧
      (0 ≤ u → 0 ≤ hm.toLp v ∧ ‖hm.toLp v‖ = α⁻¹ * ‖u‖) := by
  intro v; have : SigmaFinite pRM := by dsimp [pRM]; rw [posRayMeasure_def]; infer_instance
  let K : ℝ × ℝ → ℝ := {p | p.2 ≤ p.1}.indicator (fun p ↦ Real.exp (-α * (p.1 - p.2)) * u p.2)
  have hKm : AEStronglyMeasurable K (pRM.prod pRM) := ((Continuous.aestronglyMeasurable
    (by fun_prop)).mul (Lp.aestronglyMeasurable u).comp_snd).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hlint : ∫⁻ p, ‖K p‖ₑ ∂(pRM.prod pRM) = ENNReal.ofReal α⁻¹ * eLpNorm u 1 pRM := by
    rw [lintegral_prod_symm _ hKm.eNorm, eLp1 (Lp.aestronglyMeasurable u),
      ← lintegral_const_mul'' _ (Lp.aestronglyMeasurable u).eNorm]
    refine lintegral_congr_ae (aePos.mono fun y hy ↦ ?_)
    have hsl : (fun x : ℝ ↦ ‖K (x, y)‖ₑ) =
        (Ici y).indicator (fun x ↦ ENNReal.ofReal (Real.exp (-α * (x - y))) * ‖u y‖ₑ) := by
      ext x; by_cases hxy : y ≤ x <;>
        simp [K, hxy, eNorm_mul, Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
    have hrest : pRM.restrict (Ici y) = volume.restrict (Ioi y) := by
      dsimp [pRM]; rw [posRayMeasure_def, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.mpr fun _ hx ↦ hy.trans_le hx]
      exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
    dsimp only; rw [hsl, lintegral_indicator measurableSet_Ici, hrest,
      lintegral_mul_const'' _ (by measurability), ← ofReal_integral_eq_lintegral_ofReal
        (intExpShift hα y).1 (Eventually.of_forall fun _ ↦ Real.exp_nonneg _), (intExpShift hα y).2]
  have hKi : Integrable K (pRM.prod pRM) := ⟨hKm, (hasFiniteIntegral_iff_eNorm).mpr <|
    hlint ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_ne_top u).lt_top⟩
  have hveq : (fun x : ℝ ↦ ∫ y, K (x, y) ∂pRM) =ᵐ[pRM] v := aePos.mono fun x _ ↦ by
    have hfn : (fun y ↦ K (x, y)) = (Iic x).indicator (fun y ↦ Real.exp (-α * (x - y)) * u y) := by
      ext y; by_cases hyx : y ≤ x <;> simp [K, hyx]
    have hrest : pRM.restrict (Iic x) = volume.restrict (Ioc 0 x) := by
      dsimp [pRM]; rw [posRayMeasure_def, Measure.restrict_restrict measurableSet_Iic]
      exact Measure.restrict_congr_set <| Eventually.of_forall fun _ ↦ by simp [and_comm]
    dsimp only; rw [hfn, integral_indicator measurableSet_Iic, hrest]
  have hm : MemLp v 1 pRM := memLp_one_iff_integrable.mpr (hKi.integral_prod_left.congr hveq)
  have hpn : ∫ p, ‖K p‖ ∂(pRM.prod pRM) = α⁻¹ * ‖u‖ := by
    rw [intNorm hKm, hlint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hα.le),
      ← Lp.norm_def]
  refine ⟨hm, ?_, fun hunn ↦ ?_⟩
  · rw [aeL1Norm hm, ← hpn, integral_prod _ hKi.norm]
    exact integral_mono_ae (memLp_one_iff_integrable.mp hm).norm hKi.integral_norm_prod_left
      (hveq.symm.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx]; exact norm_integral_le_integral_norm _)
  · have hKnn : 0 ≤ᵐ[pRM.prod pRM] K :=
      (Measure.quasiMeasurePreserving_snd.ae ((Lp.coeFn_nonneg u).mpr hunn)).mono fun p hp ↦ by
        by_cases hpe : p.2 ≤ p.1 <;> [simpa [K, hpe] using mul_nonneg (Real.exp_nonneg _) hp;
          simp [K, hpe]]
    have hvnn : 0 ≤ hm.toLp v := (Lp.coeFn_nonneg _).mp <| hm.coeFn_toLp.mono fun x hx ↦ by
      rw [hx]; dsimp [v]; rw [← intervalMeasure_def, pRM_res]
      exact integral_nonneg_of_ae (ae_restrict_of_ae (((Lp.coeFn_nonneg u).mpr hunn).mono
        fun _ hy ↦ mul_nonneg (Real.exp_nonneg _) hy))
    refine ⟨hvnn, ?_⟩
    have hval : (fun x ↦ ‖(hm.toLp v : ℝ → ℝ) x‖) =ᵐ[pRM] fun x ↦ ∫ y, K (x, y) ∂pRM := by
      filter_upwards [(Lp.coeFn_nonneg _).mpr hvnn, hm.coeFn_toLp, hveq] with x hnn hto hve
      rw [Real.norm_of_nonneg hnn, hto, hve]
    calc ‖hm.toLp v‖ = ∫ x, ‖(hm.toLp v : ℝ → ℝ) x‖ ∂pRM := by
          rw [Lp.norm_def, eLp1 (Lp.aestronglyMeasurable _), ← intNorm (Lp.aestronglyMeasurable _)]
      _ = ∫ x, ∫ y, K (x, y) ∂pRM ∂pRM := integral_congr_ae hval
      _ = ∫ p, K p ∂(pRM.prod pRM) := (integral_prod _ hKi).symm
      _ = ∫ p, ‖K p‖ ∂(pRM.prod pRM) :=
          integral_congr_ae (hKnn.mono fun _ hp ↦ (Real.norm_of_nonneg hp).symm)
      _ = α⁻¹ * ‖u‖ := hpn
private lemma intExpKernel (μ : ℝ) (u : HlE) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-μ * (x - y)) * u y) (Ioc 0 x) volume :=
  IntegrableOn.congr_fun ((intExpMulEdge μ u x).const_mul (Real.exp (-μ * x)))
    (fun y _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioc
private noncomputable def edgeResFun {α : ℝ} (hα : 0 < α) (u : HlE) : HlE :=
  (volterraProps hα u).choose.toLp _
private lemma edgeResCoe {α : ℝ} (hα : 0 < α) (u : HlE) :
    (edgeResFun hα u : ℝ → ℝ) =ᵐ[pRM] fun x ↦ ∫ y in Ioc 0 x, Real.exp (-α * (x - y)) * u y :=
  (volterraProps hα u).choose.coeFn_toLp
private def edgeResCLM (μ : ℝ) (hμ : -1 < μ) : HlE →L[ℝ] HlE :=
  let hα : 0 < μ + 1 := neg_lt_iff_pos_add.mp hμ
  LinearMap.mkContinuous
    { toFun := edgeResFun hα
      map_add' := fun u₁ u₂ ↦ Lp.ext_iff.mpr <| by
        filter_upwards [edgeResCoe hα (u₁ + u₂), Lp.coeFn_add (edgeResFun hα u₁) (edgeResFun hα u₂),
          edgeResCoe hα u₁, edgeResCoe hα u₂] with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
        exact (setIntCongr ((coeAdd u₁ u₂).mono fun y hy ↦
          (congrArg (Real.exp (-(μ + 1) * (x - y)) * ·) hy).trans (mul_add _ _ _)) x).trans
          (integral_add (intExpKernel (μ + 1) u₁ x) (intExpKernel (μ + 1) u₂ x))
      map_smul' := fun c u ↦ Lp.ext_iff.mpr <| by
        simp only [RingHom.id_apply]
        filter_upwards [edgeResCoe hα (c • u), Lp.coeFn_smul c (edgeResFun hα u),
          edgeResCoe hα u] with x hcu hsm hu
        rw [hcu, hsm, Pi.smul_apply, hu, smul_eq_mul]
        exact (setIntCongr ((coeSmul c u).mono fun y hy ↦
          (congrArg (Real.exp (-(μ + 1) * (x - y)) * ·) hy).trans
            (mul_left_comm _ c _)) x).trans (integral_const_mul c _) }
    (μ + 1)⁻¹ (fun u ↦ (volterraProps hα u).choose_spec.1)
private lemma norm_edgeResCLM (μ : ℝ) (hμ : -1 < μ) : ‖edgeResCLM μ hμ‖ ≤ (μ + 1)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (neg_lt_iff_pos_add.mp hμ).le)
    fun u ↦ (volterraProps (neg_lt_iff_pos_add.mp hμ) u).choose_spec.1
/-- Explicit bounded uncoupled Volterra resolvent $R(\mu, A) \in \mathcal{L}(X)$ for $\mu > -1$. -/
def halfLineResolventCLM (μ : ℝ) (hμ : -1 < μ) :
    HalfLineNetworkState →L[ℝ] HalfLineNetworkState :=
  diagLpOneCLM (fun _ : ℕ ↦ edgeResCLM μ hμ) (μ + 1)⁻¹
    (inv_nonneg.mpr (neg_lt_iff_pos_add.mp hμ).le) (fun _ ↦ norm_edgeResCLM μ hμ)
private abbrev hlR := halfLineResolventCLM
/-- Almost-everywhere Volterra formula for `halfLineResolventCLM`. -/
theorem halfLineResolventCLM_coeFn (μ : ℝ) (hμ : -1 < μ) (g : HalfLineNetworkState) (j : ℕ) :
    (halfLineResolventCLM μ hμ g j : ℝ → ℝ) =ᵐ[posRayMeasure]
      fun x ↦ ∫ y in Ioc 0 x, Real.exp (-(μ + 1) * (x - y)) * g j y := by
  unfold halfLineResolventCLM; rw [diagLpOneCLM_apply]
  exact edgeResCoe (neg_lt_iff_pos_add.mp hμ) (g j)
/-- Norm bound `‖halfLineResolventCLM μ hμ‖ ≤ (μ + 1)⁻¹`. -/
theorem norm_halfLineResolventCLM_le (μ : ℝ) (hμ : -1 < μ) :
    ‖halfLineResolventCLM μ hμ‖ ≤ (μ + 1)⁻¹ := by
  unfold halfLineResolventCLM; exact norm_diagLpOneCLM_le _ _ _ _
/-- Positivity and exact `AL`-cone norm identity `‖R_μ g‖ = (μ + 1)⁻¹ * ‖g‖` for `0 ≤ g`. -/
theorem halfLineResolventCLM_nonneg_and_norm_eq (μ : ℝ) (hμ : -1 < μ)
    {g : HalfLineNetworkState} (hg : 0 ≤ g) :
    0 ≤ halfLineResolventCLM μ hμ g ∧ ‖halfLineResolventCLM μ hμ g‖ = (μ + 1)⁻¹ * ‖g‖ := by
  have hc : ∀ j : ℕ, 0 ≤ hlR μ hμ g j ∧ ‖hlR μ hμ g j‖ = (μ + 1)⁻¹ * ‖g j‖ := fun j ↦ by
    dsimp [hlR]; unfold halfLineResolventCLM; rw [diagLpOneCLM_apply]
    exact (volterraProps (neg_lt_iff_pos_add.mp hμ) (g j)).choose_spec.2 ((lp.nonneg_iff.mp hg) j)
  exact ⟨lp.nonneg_iff.mpr fun j ↦ (hc j).1, (lpS (hlR μ hμ g)).unique
    (((lpS g).mul_left (μ + 1)⁻¹).congr_fun fun j ↦ (hc j).2)⟩
private lemma derivExpMul (c z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (Real.exp (c * z) * c) z :=
  ((Real.hasDerivAt_exp (c * z)).comp z ((hasDerivAt_id z).const_mul c)).congr_deriv (by ring)
private lemma expMulPrim {r : ℝ} (hr : 0 ≤ r) (c : ℝ) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioc 0 r) volume) : Real.exp (c * r) * (∫ y in (0 : ℝ)..r, b y) =
      ∫ y in (0 : ℝ)..r, (c * Real.exp (c * y) * (∫ s in (0 : ℝ)..y, b s) +
        Real.exp (c * y) * b y) := by
  have hbi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr hb
  have hlip : LipschitzOnWith (Real.exp (|c| * r) * |c|).toNNReal
      (fun z ↦ Real.exp (c * z)) (uIcc 0 r) := by
    rw [uIcc_of_le hr]; refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun z _ ↦ (derivExpMul c z).differentiableAt) (fun z hz ↦ ?_) (convex_Icc 0 r)
    rw [← NNReal.coe_le_coe, (derivExpMul c z).deriv, coe_nnNorm,
      Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (expAbsBound hz.1 hz.2) (abs_nonneg c)
  have hftc := hlip.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub
    (hbi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  rw [show Real.exp (c * 0) * (∫ y in (0 : ℝ)..0, b y) = 0 by simp, sub_zero, ivInt hr] at hftc
  rw [← hftc, ivInt hr]; refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hbi.ae_hasDerivAt_integral] with y hyb hyi
  rw [(derivExpMul c y).deriv, (hyb (by rw [uIcc_of_le hr]; exact ⟨hyi.1.le, hyi.2⟩) 0
    left_mem_uIcc).deriv]; ring
private lemma expMulIntEq (μ z : ℝ) (hz : 0 ≤ z) (u : HlE) :
    Real.exp (-(μ + 1) * z) * (∫ y in (0 : ℝ)..z, Real.exp ((μ + 1) * y) * u y) =
      ∫ y in Ioc 0 z, Real.exp (-(μ + 1) * (z - y)) * u y := by
  rw [ivInt hz, ← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
/-- `halfLineResolventCLM μ hμ` is the resolvent of $A := \tilde{A}|_{\ker G}$ for $\mu > -1$. -/
theorem isResolventAt_halfLineUncoupledOp (μ : ℝ) (hμ : -1 < μ) :
    LinearPMap.IsResolventAt (kerOp halfLineMaxOp halfLineTraceZero) μ
      (halfLineResolventCLM μ hμ) := by
  let Rμ := hlR μ hμ
  have hrd : ∀ g : HlS, ∃ hdom : Rμ g ∈ (kerOp hlMax hlTr).domain,
      μ • Rμ g - kerOp hlMax hlTr ⟨Rμ g, hdom⟩ = g := fun g ↦ by
    let dg := g - (μ + 1) • Rμ g
    have hrep : IsHalfLineACRep (Rμ g) 0 dg := fun j ↦ by
      have hdga : (dg j : ℝ → ℝ) =ᵐ[pRM] fun s ↦ g j s - (μ + 1) * Rμ g j s :=
        ((Lp.coeFn_sub (g j) ((μ + 1) • Rμ g j)).and (coeSmul (μ + 1) (Rμ g j))).mono
          fun s ⟨hs, hsm⟩ ↦ by
            dsimp only [dg]; rw [show (g - (μ + 1) • Rμ g) j = g j - (μ + 1) • Rμ g j from rfl,
              hs, Pi.sub_apply, hsm]
      filter_upwards [halfLineResolventCLM_coeFn μ hμ g j, aePos] with x hRx hx
      rw [lp0, zero_add, hRx, ← expMulIntEq μ x hx.le (g j),
        expMulPrim hx.le (-(μ + 1)) (intExpMulEdge (μ + 1) (g j) x), ivInt hx.le,
        setIntCongr hdga x, ← intervalMeasure_def, pRM_res]
      refine integral_congr_ae (ae_restrict_of_ae <|
        ((halfLineResolventCLM_coeFn μ hμ g j).and aePos).mono fun y ⟨hRy, hy⟩ ↦ ?_)
      dsimp only [Rμ] at hRy ⊢
      rw [mul_assoc (-(μ + 1)), expMulIntEq μ y hy.le (g j), ← hRy, ← mul_assoc, ← Real.exp_add,
        show -(μ + 1) * y + (μ + 1) * y = 0 by ring, Real.exp_zero, one_mul]; ring
    obtain ⟨hRg, htr, hder⟩ := acId hrep
    exact ⟨(mem_kerOp_domain_iff hlMax hlTr).mpr ⟨hRg, htr⟩, by
      rw [kerOp_apply, halfLineMaxOp_apply, hder]; dsimp [dg]; module⟩
  refine ⟨fun g ↦ (hrd g).choose, fun g ↦ (hrd g).choose_spec, fun w ↦ ?_⟩
  obtain ⟨hw_ac, hw_tr⟩ := (mem_kerOp_domain_iff hlMax hlTr).mp w.2
  let w' : hlMax.domain := ⟨w.1, hw_ac⟩; let g : HlS := μ • w.1 - kerOp hlMax hlTr w
  have hgeq : g = hlDer w' + (μ + 1) • w.1 := by
    change μ • w.1 - hlMax w' = _; rw [halfLineMaxOp_apply]; module
  refine lp.ext <| funext fun j ↦ Lp.ext_iff.mpr ?_
  have hwrep : (w.1 j : ℝ → ℝ) =ᵐ[pRM] fun x ↦ ∫ s in Ioc 0 x, (hlDer w' j : ℝ → ℝ) s :=
    (isHalfLineACRep_halfLineTraceZero_halfLineDeriv w' j).mono fun x hx ↦ by
      rw [hx, hw_tr, lp0, zero_add]
  have hgae : (g j : ℝ → ℝ) =ᵐ[pRM] fun y ↦ hlDer w' j y + (μ + 1) * w.1 j y := by
    rw [congrArg (fun u : HlS ↦ u j) hgeq, lpA, lpM]
    filter_upwards [coeAdd (hlDer w' j) ((μ + 1) • w.1 j), coeSmul (μ + 1) (w.1 j)]
      with y ha hs; rw [ha, hs]
  filter_upwards [halfLineResolventCLM_coeFn μ hμ g j, hwrep, aePos] with x hRx hwx hx
  have hrhs : (∫ y in (0 : ℝ)..x, ((μ + 1) * Real.exp ((μ + 1) * y) *
      (∫ s in (0 : ℝ)..y, hlDer w' j s) + Real.exp ((μ + 1) * y) * hlDer w' j y)) =
      ∫ y in (0 : ℝ)..x, Real.exp ((μ + 1) * y) * g j y := by
    rw [ivInt hx.le, ivInt hx.le, ← intervalMeasure_def, pRM_res]
    refine integral_congr_ae (((ae_restrict_of_ae (hwrep.and hgae)).and
      (ae_restrict_mem measurableSet_Ioc)).mono fun y ⟨⟨hwy, hgy⟩, hyi⟩ ↦ ?_)
    dsimp only at hwy hgy ⊢; rw [ivInt hyi.1.le, ← hwy, hgy]; ring
  rw [hRx, ← expMulIntEq μ x hx.le (g j), ← hrhs,
    ← expMulPrim hx.le (μ + 1) (intIoc (hlDer w' j) x), ← mul_assoc, ← Real.exp_add,
    show -(μ + 1) * x + (μ + 1) * x = 0 by ring, Real.exp_zero, one_mul, ivInt hx.le, hwx]
/-- Every $\mu > -1$ lies in $\rho(A)$ with resolvent `halfLineResolventCLM μ hμ`. -/
theorem mem_resolventSet_and_resolvent_halfLineUncoupledOp {μ : ℝ} (hμ : -1 < μ) :
    μ ∈ (kerOp halfLineMaxOp halfLineTraceZero).resolventSet ∧
      (kerOp halfLineMaxOp halfLineTraceZero).resolvent μ = halfLineResolventCLM μ hμ :=
  ⟨(isResolventAt_halfLineUncoupledOp μ hμ).mem_resolventSet,
    LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_halfLineUncoupledOp μ hμ)⟩
private abbrev hlRes := @mem_resolventSet_and_resolvent_halfLineUncoupledOp
/-- Resolvent positivity of $A = \tilde{A}|_{\ker G}$. -/
theorem isResolventPositive_halfLineUncoupledOp :
    IsResolventPositive (kerOp halfLineMaxOp halfLineTraceZero) := by
  rw [isResolventPositive_iff]; exact ⟨-1, fun μ hμ ↦ ⟨(hlRes hμ).1, fun _ hx ↦
    (hlRes hμ).2 ▸ (halfLineResolventCLM_nonneg_and_norm_eq μ hμ hx).1⟩⟩
private lemma expEdgeMem {α : ℝ} (hα : 0 < α) : MemLp (fun x : ℝ ↦ Real.exp (-α * x)) 1 pRM := by
  dsimp [pRM]; rw [posRayMeasure_def, memLp_one_iff_integrable,
    show (fun x : ℝ ↦ Real.exp (-α * x)) = fun x ↦ Real.exp ((-α) * x) from funext fun _ ↦ by ring]
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0
/-- Exponential decay profile $x \mapsto e^{-\alpha x}$ in $L^1(0, \infty)$ for $\alpha > 0$. -/
def expEdgeElem (α : ℝ) (hα : 0 < α) : HalfLineEdge :=
  (expEdgeMem hα).toLp (fun x : ℝ ↦ Real.exp (-α * x))
private lemma expEdgeCoeFn (α : ℝ) (hα : 0 < α) :
    (expEdgeElem α hα : ℝ → ℝ) =ᵐ[pRM] fun x ↦ Real.exp (-α * x) := (expEdgeMem hα).coeFn_toLp
/-- Nonnegativity and exact $L^1(0, \infty)$ norm `‖expEdgeElem α hα‖ = α⁻¹`. -/
theorem expEdgeElem_nonneg_and_norm (α : ℝ) (hα : 0 < α) :
    0 ≤ expEdgeElem α hα ∧ ‖expEdgeElem α hα‖ = α⁻¹ := by
  refine ⟨(Lp.coeFn_nonneg _).mp ((expEdgeCoeFn α hα).mono fun _ hx ↦ hx ▸ Real.exp_nonneg _), ?_⟩
  rw [expEdgeElem, aeL1Norm (expEdgeMem hα)]; dsimp [pRM]
  rw [posRayMeasure_def, setIntegral_congr_fun measurableSet_Ioi
    (fun _ _ ↦ abs_of_pos (Real.exp_pos _)), integral_exp_mul_Ioi (neg_neg_of_pos hα) 0,
    mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
/-- Exact finite negative spectral bound $s(A) = -1$ for the uncoupled damped half-line operator. -/
theorem spectralBound_halfLineUncoupledOp :
    spectralBound (kerOp halfLineMaxOp halfLineTraceZero) = ((-1 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [spectralBound_def, sSup_le_iff]; rintro _ ⟨μ, hμ, rfl⟩; rw [EReal.coe_le_coe_iff]
    by_contra! hgt; exact (LinearPMap.mem_spectrum_iff _ μ).mp hμ (hlRes hgt).1
  · rw [spectralBound_def]; refine le_sSup ⟨-1, (LinearPMap.mem_spectrum_iff _ (-1)).mpr ?_, rfl⟩
    intro hrn1; let A₀ := kerOp hlMax hlTr; let g₀ : HlS := S1 1 0 (expEdgeElem 1 one_pos)
    have hgn : ‖g₀‖ = 1 := by
      rw [lp.norm_single zero_lt_one, (expEdgeElem_nonneg_and_norm 1 one_pos).2, inv_one]
    let B : ℝ := ‖A₀.resolvent (-1) g₀‖ + ‖A₀.resolvent (-1)‖ + 1
    have hBp : 0 < B := by dsimp [B]; positivity
    let μ : ℝ := -1 + B⁻¹; have hμ : -1 < μ := by dsimp [μ]; linarith [inv_pos.mpr hBp]
    obtain ⟨hμr, hμeq⟩ := hlRes hμ
    have hnRμ : ‖A₀.resolvent μ g₀‖ = B := by
      rw [hμeq, (halfLineResolventCLM_nonneg_and_norm_eq μ hμ
        (lp.single_nonneg_iff.mpr (expEdgeElem_nonneg_and_norm 1 one_pos).1)).2, hgn, mul_one]
      dsimp [μ]; rw [show -1 + B⁻¹ + 1 = B⁻¹ by ring, inv_inv]
    have hReq : A₀.resolvent μ g₀ =
        A₀.resolvent (-1) g₀ - (μ + 1) • A₀.resolvent (-1) (A₀.resolvent μ g₀) := by
      rw [← show μ - (-1 : ℝ) = μ + 1 by ring]
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp
        (LinearPMap.resolvent_sub_resolvent_apply hrn1 hμr g₀)).symm
    have h1 := norm_sub_le (A₀.resolvent (-1) g₀) ((μ + 1) • A₀.resolvent (-1) (A₀.resolvent μ g₀))
    rw [← hReq, hnRμ, norm_smul, Real.norm_eq_abs, abs_of_pos (neg_lt_iff_pos_add.mp hμ)] at h1
    have hbd := h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (((A₀.resolvent (-1)).le_opNorm _).trans_eq (by rw [hnRμ])) (neg_lt_iff_pos_add.mp hμ).le) _)
    rw [show (μ + 1) * (‖A₀.resolvent (-1)‖ * B) = ‖A₀.resolvent (-1)‖ by
      dsimp [μ]; rw [show -1 + B⁻¹ + 1 = B⁻¹ by ring, ← mul_assoc, mul_comm B⁻¹, mul_assoc,
        inv_mul_cancel₀ hBp.ne', mul_one]] at hbd
    linarith [show B = ‖A₀.resolvent (-1) g₀‖ + ‖A₀.resolvent (-1)‖ + 1 from rfl]
/-- Negative spectral bound corollary $s(A) < 0$. -/
theorem spectralBound_halfLineUncoupledOp_lt_zero :
    spectralBound (kerOp halfLineMaxOp halfLineTraceZero) < ((0 : ℝ) : EReal) := by
  rw [spectralBound_halfLineUncoupledOp]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-! ### 3. Explicit Dirichlet Operator, Domain Density, and `BoundaryCouplingAssumptions` -/

private lemma norm_dirEdgeCLM (μ : ℝ) (hμ : -1 < μ) :
    ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (expEdgeElem (μ + 1) (neg_lt_iff_pos_add.mp hμ))‖ ≤
      (μ + 1)⁻¹ := by
  rw [norm_smulRight_apply, norm_id, one_mul, (expEdgeElem_nonneg_and_norm _ _).2]
/-- Explicit bounded Dirichlet operator $D_\mu \in \mathcal{L}(Y, X)$ for $\mu > -1$. -/
def halfLineDirichletExplicitCLM (μ : ℝ) (hμ : -1 < μ) :
    HalfLineBoundary →L[ℝ] HalfLineNetworkState :=
  let hα : 0 < μ + 1 := neg_lt_iff_pos_add.mp hμ
  diagLpOneCLM (fun _ : ℕ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (expEdgeElem (μ + 1) hα))
    (μ + 1)⁻¹ (inv_nonneg.mpr hα.le) (fun _ ↦ norm_dirEdgeCLM μ hμ)
private abbrev hlD := halfLineDirichletExplicitCLM
/-- Coordinate evaluation of `halfLineDirichletExplicitCLM`. -/
@[simp, grind =] theorem halfLineDirichletExplicitCLM_apply (μ : ℝ) (hμ : -1 < μ)
    (y : HalfLineBoundary) (j : ℕ) :
    halfLineDirichletExplicitCLM μ hμ y j =
      y j • expEdgeElem (μ + 1) (neg_lt_iff_pos_add.mp hμ) := by
  unfold halfLineDirichletExplicitCLM; rw [diagLpOneCLM_apply]; rfl
/-- Nonnegativity and exact operator norm `‖halfLineDirichletExplicitCLM μ hμ‖ = (μ + 1)⁻¹`. -/
theorem halfLineDirichletExplicitCLM_nonneg_and_norm (μ : ℝ) (hμ : -1 < μ) :
    (∀ y : HalfLineBoundary, 0 ≤ y → 0 ≤ halfLineDirichletExplicitCLM μ hμ y) ∧
      ‖halfLineDirichletExplicitCLM μ hμ‖ = (μ + 1)⁻¹ := by
  have hα : 0 < μ + 1 := neg_lt_iff_pos_add.mp hμ
  refine ⟨fun y hy ↦ lp.nonneg_iff.mpr fun j ↦ by
    rw [halfLineDirichletExplicitCLM_apply]
    exact smul_nonneg (lp.nonneg_iff.mp hy j) (expEdgeElem_nonneg_and_norm (μ + 1) hα).1,
    le_antisymm (by unfold halfLineDirichletExplicitCLM; exact norm_diagLpOneCLM_le _ _ _ _) ?_⟩
  let e₀ : HlB := S1 1 0 1
  have hDe₀ : hlD μ hμ e₀ = S1 1 0 (expEdgeElem (μ + 1) hα) := lp.ext <| funext fun j ↦ by
    rw [halfLineDirichletExplicitCLM_apply]; by_cases hj : j = 0
    · subst hj; simp [e₀]
    · rw [lpSingleNe hj, lpSingleNe hj, zero_smul]
  have hlb := (hlD μ hμ).le_opNorm e₀
  rw [hDe₀, lp.norm_single zero_lt_one, (expEdgeElem_nonneg_and_norm (μ + 1) hα).2,
    lp.norm_single zero_lt_one, Real.norm_eq_abs, abs_one, mul_one] at hlb; exact hlb
/-- AC representation of `halfLineDirichletExplicitCLM`. -/
theorem isHalfLineACRep_halfLineDirichletExplicitCLM (μ : ℝ) (hμ : -1 < μ)
    (y : HalfLineBoundary) :
    IsHalfLineACRep (halfLineDirichletExplicitCLM μ hμ y) y
      (-(μ + 1) • halfLineDirichletExplicitCLM μ hμ y) := fun j ↦ by
  have hα : 0 < μ + 1 := neg_lt_iff_pos_add.mp hμ
  have hDa : (hlD μ hμ y j : ℝ → ℝ) =ᵐ[pRM] fun x ↦ y j * Real.exp (-(μ + 1) * x) := by
    rw [halfLineDirichletExplicitCLM_apply]
    filter_upwards [coeSmul (y j) (expEdgeElem (μ + 1) hα), expEdgeCoeFn (μ + 1) hα]
      with x hsm hexp; rw [hsm, hexp]
  have hdDa : ((-(μ + 1) • hlD μ hμ y) j : ℝ → ℝ) =ᵐ[pRM]
      fun s ↦ (y j * (-(μ + 1))) * Real.exp (-(μ + 1) * s) := by
    rw [lpM]; filter_upwards [coeSmul (-(μ + 1)) (hlD μ hμ y j), hDa] with s hsm hDs
    rw [hsm, hDs]; ring
  filter_upwards [hDa, aePos] with x hDx hx
  rw [hDx, setIntCongr hdDa x, ← ivInt hx.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ y j * Real.exp (-(μ + 1) * s))
    (fun s _ ↦ ((derivExpMul (-(μ + 1)) s).const_mul (y j)).congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]; simp
private lemma singleCDDom (j : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    let _ := fmcPR; let gm : MemLp g 1 pRM := hg.continuous.memLp_of_hasCompactSupport hs
    ∃ hf : S1 (E := fun _ : ℕ ↦ HlE) 1 j (gm.toLp g) ∈ hlMax.domain,
      hlTr ⟨_, hf⟩ = S1 1 j (g 0) ∧ hlEv ⟨_, hf⟩ = S1 1 j (g 1) := by
  have := fmcPR; intro _ gm
  have hdgm : MemLp (deriv g) 1 pRM :=
    (hg.continuous_deriv le_rfl).memLp_of_hasCompactSupport hs.deriv
  have hftc : ∀ x : ℝ, 0 ≤ x → g x = g 0 + ∫ s in Ioc 0 x, (hdgm.toLp (deriv g) : ℝ → ℝ) s :=
    fun x hx ↦ by
      rw [setIntCongr hdgm.coeFn_toLp x, ← ivInt hx, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt)
        ((hg.continuous_deriv le_rfl).intervalIntegrable 0 x)]; ring
  have hrep : IsHalfLineACRep (S1 1 j (gm.toLp g)) (S1 1 j (g 0))
      (S1 1 j (hdgm.toLp (deriv g))) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp only [lp.single_apply_self]
      filter_upwards [gm.coeFn_toLp, aePos] with x hgx hx; rw [hgx, hftc x hx.le]
    · rw [lpSingleNe hkj, lpSingleNe hkj, lpSingleNe hkj]
      simpa only [lp0] using IsHalfLineACRep.zero k
  obtain ⟨hf, htr, hder⟩ := acId hrep; refine ⟨hf, htr, lp.ext <| funext fun k ↦ ?_⟩
  rw [halfLineEvalOne_apply, htr, hder]; by_cases hkj : k = j
  · subst hkj; simp only [lp.single_apply_self]; exact (hftc 1 zero_le_one).symm
  · rw [lpSingleNe hkj, lpSingleNe hkj, lpSingleNe hkj, zero_add,
      setIntCongr (Lp.coeFn_zero ℝ 1 pRM) 1]; simp
/-- Density of `D(A) = D(kerOp halfLineMaxOp halfLineTraceZero)` in `HalfLineNetworkState`. -/
theorem dense_halfLineUncoupledOp_domain :
    Dense ((kerOp halfLineMaxOp halfLineTraceZero).domain : Set HalfLineNetworkState) := by
  have := fmcPR; let S := (kerOp hlMax hlTr).domain
  have hsingle : ∀ (j : ℕ) (h : HlE),
      S1 (E := fun _ : ℕ ↦ HlE) 1 j h ∈ (S.topologicalClosure : Set _) := by
    intro j h; rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨g, hgs, hgd, hge⟩ := MemLp.exist_eLpNorm_sub_le (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      le_rfl (Lp.memLp h) (by positivity : 0 < ε / 3)
    have hg1 : ContDiff ℝ 1 g := hgd.of_le (by simp)
    let gm : MemLp g 1 pRM := hg1.continuous.memLp_of_hasCompactSupport hgs
    obtain ⟨hg_dom, hg_tr, _⟩ := singleCDDom j hg1 hgs; let μ : ℝ := 3 * (|g 0| + 1) / ε
    have hμ : -1 < μ := by dsimp [μ]; linarith [show 0 < 3 * (|g 0| + 1) / ε by positivity]
    let y₀ : HlB := S1 1 j (g 0)
    obtain ⟨hDd, hDt, _⟩ := acId (isHalfLineACRep_halfLineDirichletExplicitCLM μ hμ y₀)
    let w : hlMax.domain := ⟨S1 1 j (gm.toLp g), hg_dom⟩ - ⟨_, hDd⟩
    refine ⟨w.1, (mem_kerOp_domain_iff hlMax hlTr).mpr
      ⟨w.2, by rw [map_sub, hg_tr, hDt, sub_self]⟩, ?_⟩
    have h_hg : ‖S1 (E := fun _ : ℕ ↦ HlE) 1 j h - S1 1 j (gm.toLp g)‖ ≤ ε / 3 := by
      rw [← lp.single_sub, lp.norm_single zero_lt_one, Lp.norm_def,
        eLpNorm_congr_ae ((Lp.coeFn_sub h (gm.toLp g)).trans (EventuallyEq.rfl.sub gm.coeFn_toLp))]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hge
    have h_tail : ‖hlD μ hμ y₀‖ < ε / 3 := by
      have h1 := ((hlD μ hμ).le_opNorm y₀).trans_eq (by
        rw [(halfLineDirichletExplicitCLM_nonneg_and_norm μ hμ).2, lp.norm_single zero_lt_one,
          Real.norm_eq_abs])
      have h2 : (μ + 1)⁻¹ * |g 0| ≤ μ⁻¹ * |g 0| := mul_le_mul_of_nonneg_right
        (inv_anti₀ (by dsimp [μ]; positivity) (by linarith)) (abs_nonneg _)
      have h3 : μ⁻¹ * |g 0| < ε / 3 := by
        rw [show μ⁻¹ * |g 0| = (ε / 3) * (|g 0| / (|g 0| + 1)) by dsimp [μ]; field_simp]
        exact (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
          (by positivity)).trans_eq (mul_one _)
      exact h1.trans_lt (h2.trans_lt h3)
    rw [dist_eq_norm, show S1 1 j h - w.1 = (S1 1 j h - S1 1 j (gm.toLp g)) + hlD μ hμ y₀ by
      dsimp [w]; abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt h_hg h_tail).trans (by linarith))
  intro f; rw [← Submodule.topologicalClosure_coe]
  exact S.isClosed_topologicalClosure.mem_of_tendsto
    (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) f)
    (Eventually.of_forall fun s ↦ S.topologicalClosure.sum_mem fun j _ ↦ hsingle j (f j))
/-- Surjectivity of the boundary trace operator `halfLineTraceZero`. -/
theorem surjective_halfLineTraceZero : Function.Surjective halfLineTraceZero := fun y ↦
  let ⟨hf, htr, _⟩ := acId (isHalfLineACRep_halfLineDirichletExplicitCLM 0 neg_one_lt_zero y)
  ⟨⟨_, hf⟩, htr⟩
/-- Identification of `dirichletLinearMapOfResolvent` with `halfLineDirichletExplicitCLM` and of
$P D_\mu$ with $e^{-(\mu + 1)} M$ for all $\mu > -1$. -/
theorem dirichlet_and_couplingP_eq (μ : ℝ) (hμ : -1 < μ) (y : HalfLineBoundary) :
    let hμr := (mem_resolventSet_and_resolvent_halfLineUncoupledOp hμ).1
    (dirichletLinearMapOfResolvent halfLineMaxOp halfLineTraceZero surjective_halfLineTraceZero
        μ hμr y : HalfLineNetworkState) = halfLineDirichletExplicitCLM μ hμ y ∧
      halfLineCouplingP (dirichletLinearMapOfResolvent halfLineMaxOp halfLineTraceZero
        surjective_halfLineTraceZero μ hμr y) = Real.exp (-(μ + 1)) • halfLineRoutingCLM y := by
  intro hμr; have hrep := isHalfLineACRep_halfLineDirichletExplicitCLM μ hμ y
  obtain ⟨hf, htr, hder⟩ := acId hrep
  have heig : hlMax ⟨_, hf⟩ = μ • hlD μ hμ y := by rw [halfLineMaxOp_apply, hder]; module
  have hDeq := eq_dirichletLinearMapOfResolvent_of_tildeA_eq_of_gamma_eq hlMax hlTr
    surjective_halfLineTraceZero hμr heig htr
  refine ⟨congrArg Subtype.val hDeq.symm, ?_⟩; rw [← hDeq, halfLineCouplingP_apply]
  have hev : hlEv ⟨hlD μ hμ y, hf⟩ = Real.exp (-(μ + 1)) • y := lp.ext <| funext fun j ↦ by
    have hα : 0 < μ + 1 := neg_lt_iff_pos_add.mp hμ
    obtain ⟨hFc, hFeq⟩ := hlPrim (y j) (hlDer ⟨_, hf⟩ j)
    let G : ℝ → ℝ := fun x ↦
      (y j + ∫ s in (0 : ℝ)..x, (Ioi (0 : ℝ)).indicator (hlDer ⟨_, hf⟩ j) s) -
        y j * Real.exp (-(μ + 1) * x)
    have hGa : ∀ᵐ x ∂pRM, G x = 0 := by
      filter_upwards [aePos, hrep j, coeSmul (y j) (expEdgeElem (μ + 1) hα),
        expEdgeCoeFn (μ + 1) hα] with x hx hrx hsm hexp
      dsimp [G]
      rw [hFeq x hx, hder, ← hrx, halfLineDirichletExplicitCLM_apply, hsm, hexp, sub_self]
    have hG1 := eq0Ici (hFc.sub (by fun_prop)) hGa zero_le_one
    dsimp [G] at hG1; rw [hFeq 1 zero_lt_one, sub_eq_zero] at hG1
    rw [halfLineEvalOne_apply, htr, hG1, lpM, smul_eq_mul, mul_one, mul_comm]
  rw [hev, map_smul]
private lemma hlDirNnegEv :
    ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp hlMax hlTr).resolventSet,
      ∀ y : HlB, 0 ≤ y →
        0 ≤ (dirichletLinearMapOfResolvent hlMax hlTr surjective_halfLineTraceZero μ hμ y : HlS) :=
  ⟨0, fun μ hμ ↦ ⟨(hlRes (by linarith)).1, fun y hy ↦
    (dirichlet_and_couplingP_eq μ (by linarith) y).1.symm ▸
      (halfLineDirichletExplicitCLM_nonneg_and_norm μ (by linarith)).1 y hy⟩⟩
/-- **Concrete infinite-coupling PDE witness for `BoundaryCouplingAssumptions`** (`(A1)`–`(A4)`). -/
theorem halfLineBoundaryCouplingAssumptions :
    BoundaryCouplingAssumptions halfLineMaxOp halfLineTraceZero halfLineCouplingP where
  dense_ker := dense_halfLineUncoupledOp_domain
  resolventPositive_ker := isResolventPositive_halfLineUncoupledOp
  resolvent_lower_bound := ⟨0, 1, spectralBound_halfLineUncoupledOp_lt_zero, zero_lt_one,
    fun _ hx ↦ by
      rw [(hlRes neg_one_lt_zero).2,
        (halfLineResolventCLM_nonneg_and_norm_eq 0 neg_one_lt_zero hx).2]; norm_num⟩
  surjective_G := surjective_halfLineTraceZero
  dirichlet_nonneg_eventually := hlDirNnegEv
  P_nonneg := halfLineCouplingP_nonneg
  gelfandRadius_PD_lt_one := by
    refine ⟨0, spectralBound_halfLineUncoupledOp_lt_zero, (gelfandRadius_le_norm _).trans_lt ?_⟩
    have heq : pdCLMOfBase isResolventPositive_halfLineUncoupledOp surjective_halfLineTraceZero
        hlDirNnegEv halfLineCouplingP_nonneg 0
        spectralBound_halfLineUncoupledOp_lt_zero = Real.exp (-1) • hlM :=
      ContinuousLinearMap.ext fun y ↦ by
        rw [pdCLMOfBase_apply, (dirichlet_and_couplingP_eq 0 neg_one_lt_zero y).2, zero_add,
          smul_apply]
    rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by norm_num)) norm_halfLineRoutingCLM_le
      (norm_nonneg _) zero_le_one).trans_lt (by norm_num)
  weak_tendsto_PD_zero := fun y y' ↦ by
    have hlim : Tendsto (fun μ : ℝ ↦ Real.exp (-(μ + 1)) * ‖y' (hlM y)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, zero_mul] using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))))).mul_const ‖y' (hlM y)‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ hμ; have hμ' : -1 < μ := by linarith
    rw [dirichletMapFun_of_mem_resolventSet _ _ _ (hlRes hμ').1,
      (dirichlet_and_couplingP_eq μ hμ' y).2, map_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]

/-! ### 4. Non-Degeneracy Benchmarks & Instantiated Main Well-Posedness / ISS Theorems -/

/-- `HalfLineBoundary = ℓ¹(ℕ)` is genuinely infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_halfLineBoundary : ¬ FiniteDimensional ℝ HalfLineBoundary := by
  intro hfd
  refine Infinite.not_finite (LinearIndependent.finite_of_isNoetherian (R := ℝ) (M := HlB)
    (v := fun n : ℕ ↦ S1 (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) ?_)
  rw [linearIndependent_iff']; intro s c hc i hi
  let ev : HlB →+ ℝ := ⟨⟨fun y ↦ y i, rfl⟩, fun _ _ ↦ rfl⟩
  have hv := congrArg ev hc; rw [map_sum, map_zero] at hv
  have hc' : ∀ j ∈ s, ev (c j • S1 (E := fun _ : ℕ ↦ ℝ) 1 j (1 : ℝ)) =
      if i = j then c j else 0 := fun j _ ↦ by
    change c j * S1 (E := fun _ : ℕ ↦ ℝ) 1 j (1 : ℝ) i = _; by_cases hij : i = j
    · subst hij; simp
    · rw [lpSingleNe hij, mul_zero, ite_eq_right hij]
  rwa [Finset.sum_congr rfl hc', Finset.sum_ite_eq s i c, ite_eq_left hi] at hv
/-- `HalfLineNetworkState = ℓ¹(ℕ; L¹(0, ∞))` is genuinely infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_halfLineNetworkState :
    ¬ FiniteDimensional ℝ HalfLineNetworkState := fun _ ↦
  not_finiteDimensional_halfLineBoundary <| FiniteDimensional.of_injective
    (hlD 0 neg_one_lt_zero).toLinearMap fun y₁ y₂ h ↦ lp.ext <| funext fun j ↦ by
      have hj := congrArg (fun f : HlS ↦ f j) (show hlD 0 neg_one_lt_zero y₁ =
        hlD 0 neg_one_lt_zero y₂ from h)
      rw [halfLineDirichletExplicitCLM_apply, halfLineDirichletExplicitCLM_apply, ← sub_eq_zero,
        ← sub_smul, smul_eq_zero] at hj
      exact sub_eq_zero.mp (hj.resolve_right fun he0 ↦ by
        have hn := (expEdgeElem_nonneg_and_norm (0 + 1) (neg_lt_iff_pos_add.mp neg_one_lt_zero)).2
        rw [he0, norm_zero] at hn; norm_num at hn)
/-- `halfLineTraceZero` ($G$) is unbounded with respect to the `HalfLineNetworkState` norm. -/
theorem halfLineTraceZero_unbounded (C : ℝ) (hC : 0 < C) :
    ∃ f : halfLineMaxOp.domain, C * ‖(f : HalfLineNetworkState)‖ < ‖halfLineTraceZero f‖ := by
  let μ : ℝ := C + 1; have hμ : -1 < μ := by dsimp [μ]; linarith
  let e₀ : HlB := S1 1 0 1
  obtain ⟨hf, htr, _⟩ := acId (isHalfLineACRep_halfLineDirichletExplicitCLM μ hμ e₀)
  refine ⟨⟨_, hf⟩, ?_⟩
  have he₀ : ‖e₀‖ = 1 := by rw [lp.norm_single zero_lt_one, Real.norm_eq_abs, abs_one]
  have hnf : ‖hlD μ hμ e₀‖ ≤ (μ + 1)⁻¹ := ((hlD μ hμ).le_opNorm e₀).trans_eq <| by
    rw [(halfLineDirichletExplicitCLM_nonneg_and_norm μ hμ).2, he₀, mul_one]
  rw [htr, he₀]; exact (mul_le_mul_of_nonneg_left hnf hC.le).trans_lt <| by
    dsimp [μ]; rw [← div_eq_mul_inv]; exact (div_lt_one (by linarith)).mpr (by linarith)
/-- `halfLineCouplingP` ($P$) is unbounded with respect to the `HalfLineNetworkState` norm. -/
theorem halfLineCouplingP_unbounded (C : ℝ) (hC : 0 < C) :
    ∃ f : halfLineMaxOp.domain, C * ‖(f : HalfLineNetworkState)‖ < ‖halfLineCouplingP f‖ := by
  have := fmcPR; let δ : ℝ := 1 / (128 * C + 4); have hδ : 0 < δ := by dsimp [δ]; positivity
  let b : ContDiffBump (1 : ℝ) := ⟨δ, 2 * δ, hδ, by linarith⟩
  have hbc : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  let bm : MemLp (b : ℝ → ℝ) 1 pRM := hbc.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  obtain ⟨hfa, _, hev⟩ := singleCDDom 0 hbc b.hasCompactSupport
  refine ⟨⟨S1 1 0 (bm.toLp b), hfa⟩, ?_⟩
  have hfn : ‖(⟨S1 1 0 (bm.toLp b), hfa⟩ : hlMax.domain).1‖ ≤ 4 * δ := by
    rw [lp.norm_single zero_lt_one, aeL1Norm bm,
      integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg b.nonneg)]
    dsimp [pRM]; rw [posRayMeasure_def]
    exact (setIntegral_le_integral b.integrable (Eventually.of_forall fun _ ↦ b.nonneg)).trans <|
      (b.integral_le_measure_closedBall volume).trans_eq <| by
        rw [Real.closedBall_eq_Icc, Measure.real_def, Real.volume_Icc,
          show (1 + 2 * δ) - (1 - 2 * δ) = 4 * δ by ring, ENNReal.toReal_ofReal (by positivity)]
  have hPlb : (1 / 16 : ℝ) ≤ ‖halfLineCouplingP ⟨S1 1 0 (bm.toLp b), hfa⟩‖ := by
    rw [halfLineCouplingP_apply, hev, b.one_of_mem_closedBall (Metric.mem_closedBall_self hδ.le)]
    have h0 : hlM (S1 1 0 1) 0 = 1 / 16 := by
      rw [halfLineRoutingCLM_apply, tsum_eq_single 0]
      · simp [halfLineRoutingMatrix_def]; norm_num
      · intro j hj; rw [lpSingleNe hj, mul_zero]
    have hs := lpS (hlM (S1 1 0 1)); have hle := hs.summable.le_tsum 0 fun _ _ ↦ norm_nonneg _
    rw [hs.tsum_eq, Real.norm_eq_abs, h0] at hle; norm_num at hle; exact hle
  have hlt : C * (4 * δ) < 1 / 16 := by
    rw [show C * (4 * δ) = (4 * C) / (128 * C + 4) by dsimp [δ]; ring]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact (mul_le_mul_of_nonneg_left hfn hC.le).trans_lt (hlt.trans_le hPlb)
/-- Strict non-triviality and small-gain bound `0 < ‖P D_0‖ < 1` at $\lambda = 0$. -/
theorem norm_halfLinePdCLM_zero_pos_and_lt_one :
    0 < ‖halfLineBoundaryCouplingAssumptions.pdCLM 0 spectralBound_halfLineUncoupledOp_lt_zero‖ ∧
      ‖halfLineBoundaryCouplingAssumptions.pdCLM 0 spectralBound_halfLineUncoupledOp_lt_zero‖ <
        1 := by
  let PD0 := halfLineBoundaryCouplingAssumptions.pdCLM 0 spectralBound_halfLineUncoupledOp_lt_zero
  have heq : PD0 = Real.exp (-1) • hlM := ContinuousLinearMap.ext fun y ↦ by
    dsimp [PD0]
    rw [BoundaryCouplingAssumptions.pdCLM_apply,
      (dirichlet_and_couplingP_eq 0 neg_one_lt_zero y).2, zero_add, smul_apply]
  refine ⟨?_, ?_⟩
  · let e₀ : HlB := S1 1 0 1
    have h0 : PD0 e₀ 0 = Real.exp (-1) * (1 / 16 : ℝ) := by
      rw [heq, smul_apply, lpM, smul_eq_mul, halfLineRoutingCLM_apply, tsum_eq_single 0]
      · simp [e₀, halfLineRoutingMatrix_def]; norm_num
      · intro j hj; rw [show e₀ j = 0 from lp.single_apply_ne 1 0 1 hj, mul_zero]
    have hs := lpS (PD0 e₀); have hle := hs.summable.le_tsum 0 fun _ _ ↦ norm_nonneg _
    rw [hs.tsum_eq, Real.norm_eq_abs, h0, abs_of_pos (by positivity)] at hle
    exact (lt_of_lt_of_le (by positivity) hle).trans_le ((PD0.le_opNorm e₀).trans_eq <| by
      rw [lp.norm_single zero_lt_one, Real.norm_eq_abs, abs_one, mul_one])
  · change ‖PD0‖ < 1; rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by norm_num)) norm_halfLineRoutingCLM_le
      (norm_nonneg _) zero_le_one).trans_lt (by norm_num)
/-- **Well-posedness instantiation (Theorem 3.1)** on the infinite half-line PDE network across
all $p \in [1, \infty]$ with identity boundary control $K = I_{\ell^1(\mathbb{N})}$. -/
theorem halfLine_main_wellPosedness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let hca := halfLineBoundaryCouplingAssumptions
    let K := ContinuousLinearMap.id ℝ HalfLineBoundary
    (∀ (z₀ : HalfLineNetworkState) {u : ℝ → HalfLineBoundary}, MemLpLoc p u →
      ∃ z : ℝ → HalfLineNetworkState, ContinuousOn z (Set.Ici 0) ∧ z 0 = z₀ ∧
        (∀ t : ℝ, 0 ≤ t → ExtrapolationSpace.embed hca.coupledSemigroup (z t) =
          mildTrajectoryExtrapolated hca.coupledSemigroup hca.coupledBoundaryControlOp K z₀ u t) ∧
        (∀ w : ℝ → HalfLineNetworkState,
          (∀ t : ℝ, 0 ≤ t → ExtrapolationSpace.embed hca.coupledSemigroup (w t) =
            mildTrajectoryExtrapolated hca.coupledSemigroup hca.coupledBoundaryControlOp K z₀ u t) →
          Set.EqOn w z (Set.Ici 0))) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∃ C : ℝ, 0 < C ∧
      ∀ (z₀ : HalfLineNetworkState) {u : ℝ → HalfLineBoundary}, MemLpLoc p u →
        ∀ (z : ℝ → HalfLineNetworkState),
          (∀ t : ℝ, 0 ≤ t → ExtrapolationSpace.embed hca.coupledSemigroup (z t) =
            mildTrajectoryExtrapolated hca.coupledSemigroup hca.coupledBoundaryControlOp K z₀ u t) →
          ‖z τ‖ ≤ C * (‖z₀‖ + lpNormOn p τ u)) :=
  main_wellPosedness halfLineBoundaryCouplingAssumptions
    (ContinuousLinearMap.id ℝ HalfLineBoundary) p
/-- **Exponential $L^p$-ISS instantiation (Theorem 3.2)** for every $p \in [1, \infty]$. -/
theorem halfLine_isExpLpISS (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsExpLpISS halfLineBoundaryCouplingAssumptions.coupledSemigroup
      halfLineBoundaryCouplingAssumptions.coupledBoundaryControlOp
      (ContinuousLinearMap.id ℝ HalfLineBoundary) p :=
  (main_isExpLpISS_iff halfLineBoundaryCouplingAssumptions
    (ContinuousLinearMap.id ℝ HalfLineBoundary) p).mpr ⟨spectralBound_halfLineUncoupledOp_lt_zero,
      (gelfandRadius_le_norm _).trans_lt norm_halfLinePdCLM_zero_pos_and_lt_one.2⟩
/-- **Exponential $L^\infty$-ISS instantiation (Theorem 3.2)**. -/
theorem halfLine_isExpISS :
    IsExpISS halfLineBoundaryCouplingAssumptions.coupledSemigroup
      halfLineBoundaryCouplingAssumptions.coupledBoundaryControlOp
      (ContinuousLinearMap.id ℝ HalfLineBoundary) := halfLine_isExpLpISS ⊤
/-- **Explicit ISS gain estimate (eq. `(3.6)`)** across all $p \in [1, \infty]$ on the
infinite half-line PDE network. -/
theorem halfLine_main_iss_estimate :
    let hca := halfLineBoundaryCouplingAssumptions
    let K := ContinuousLinearMap.id ℝ HalfLineBoundary
    let h0 := spectralBound_halfLineUncoupledOp_lt_zero
    ∃ N a : ℝ, 0 < N ∧ 0 < a ∧ hca.coupledSemigroup.HasGrowthBound (-a) N ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : HalfLineNetworkState)
        (u : Lp HalfLineBoundary p posRayMeasure) {t : ℝ}, 0 ≤ t →
        ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * ‖z₀‖ + (1 / (1 - ‖hca.pdCLM 0 h0‖)) *
            checkCp N a (zeroResolventLowerConst hca) p * ‖u‖ := by
  have : Nontrivial HalfLineBoundary := ⟨0, S1 1 0 (1 : ℝ), fun h ↦
    (one_ne_zero (α := ℝ)) <| by simpa [lp0] using (congrArg (fun y : HlB ↦ y 0) h).symm⟩
  let hca := halfLineBoundaryCouplingAssumptions; let K := ContinuousLinearMap.id ℝ HalfLineBoundary
  let h0 := spectralBound_halfLineUncoupledOp_lt_zero
  obtain ⟨N, a, hN, ha, hb, hbd⟩ := main_iss_estimate hca K h0
    norm_halfLinePdCLM_zero_pos_and_lt_one.2
  have hD0 : ‖hca.dirichletCLM 0 h0‖ = 1 := by
    have heq : hca.dirichletCLM 0 h0 = hlD 0 neg_one_lt_zero :=
      ContinuousLinearMap.ext fun y ↦ by
        rw [BoundaryCouplingAssumptions.dirichletCLM_apply]
        exact (dirichlet_and_couplingP_eq 0 neg_one_lt_zero y).1
    rw [heq, (halfLineDirichletExplicitCLM_nonneg_and_norm 0 neg_one_lt_zero).2]; norm_num
  exact ⟨N, a, hN, ha, hb, fun p _ z₀ u _ ht ↦ by
    simpa only [K, norm_id, hD0, mul_one] using hbd p z₀ u ht⟩
/-- **Explicit verbatim ISS gain estimate (eq. `(3.6)` with `c = 1` at `λ₀ = 0`)** across all
$p \in [1, \infty]$ on the infinite half-line PDE network, instantiating
`main_iss_estimate_of_nonneg_lambda0` with explicit `(lambda0, c) = (0, 1)`. -/
theorem halfLine_main_iss_estimate_of_nonneg_lambda0 :
    let hca := halfLineBoundaryCouplingAssumptions
    let K := ContinuousLinearMap.id ℝ HalfLineBoundary
    let h0 := spectralBound_halfLineUncoupledOp_lt_zero
    ∃ N a : ℝ, 0 < N ∧ 0 < a ∧ hca.coupledSemigroup.HasGrowthBound (-a) N ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : HalfLineNetworkState)
        (u : Lp HalfLineBoundary p posRayMeasure) {t : ℝ}, 0 ≤ t →
        ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * ‖z₀‖ + (1 / (1 - ‖hca.pdCLM 0 h0‖)) *
            checkCp N a 1 p * ‖u‖ := by
  have : Nontrivial HalfLineBoundary := ⟨0, S1 1 0 (1 : ℝ), fun h ↦
    (one_ne_zero (α := ℝ)) <| by simpa [lp0] using (congrArg (fun y : HlB ↦ y 0) h).symm⟩
  let K := ContinuousLinearMap.id ℝ HalfLineBoundary
  let h0 := spectralBound_halfLineUncoupledOp_lt_zero
  have hlb : ∀ x : HalfLineNetworkState, 0 ≤ x →
      (1 : ℝ) * ‖x‖ ≤ ‖(kerOp halfLineMaxOp halfLineTraceZero).resolvent 0 x‖ := fun _ hx ↦ by
    rw [(hlRes neg_one_lt_zero).2,
      (halfLineResolventCLM_nonneg_and_norm_eq 0 neg_one_lt_zero hx).2]
    norm_num
  obtain ⟨N, a, hN, ha, hb, hbd⟩ := main_iss_estimate_of_nonneg_lambda0
    halfLineBoundaryCouplingAssumptions K h0 norm_halfLinePdCLM_zero_pos_and_lt_one.2
    le_rfl one_pos hlb
  have hD0 : ‖halfLineBoundaryCouplingAssumptions.dirichletCLM 0 h0‖ = 1 := by
    have heq : halfLineBoundaryCouplingAssumptions.dirichletCLM 0 h0 = hlD 0 neg_one_lt_zero :=
      ContinuousLinearMap.ext fun y ↦ by
        rw [BoundaryCouplingAssumptions.dirichletCLM_apply]
        exact (dirichlet_and_couplingP_eq 0 neg_one_lt_zero y).1
    rw [heq, (halfLineDirichletExplicitCLM_nonneg_and_norm 0 neg_one_lt_zero).2]; norm_num
  exact ⟨N, a, hN, ha, hb, fun p _ z₀ u _ ht ↦ by
    simpa only [K, h0, norm_id, hD0, mul_one] using hbd p z₀ u ht⟩
/-- **Infinite-time $L^p$-admissibility instantiation (Remark 3.2)** for all $p \in [1, \infty]$. -/
theorem halfLine_isInfiniteTimeLpAdmissible (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsInfiniteTimeLpAdmissible halfLineBoundaryCouplingAssumptions.coupledSemigroup
      halfLineBoundaryCouplingAssumptions.coupledBoundaryControlOp p :=
  isInfiniteTimeLpAdmissible_coupledBoundaryControlOp_of_smallGain
    halfLineBoundaryCouplingAssumptions spectralBound_halfLineUncoupledOp_lt_zero
    ((gelfandRadius_le_norm _).trans_lt norm_halfLinePdCLM_zero_pos_and_lt_one.2) p

end Papers.arxiv_2604_11031
end
