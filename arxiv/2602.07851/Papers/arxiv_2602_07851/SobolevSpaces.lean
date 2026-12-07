module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Sobolev Space $W^{1,2}([0, 1]; \mathbb{R}^q)$ and Control Space $L^2([0, 1]; \mathbb{R}^m)$

Foundational Hilbert spaces on the compact time horizon `[0, 1]` from Section 2.1
(lines 219–229) of Burachik--Caldwell--Kaya--Moursi
(*Best Approximation Optimal Control for Infeasible Double Integrator and Douglas--Rachford
Algorithm*, `arXiv:2602.07851v2`):

1. `unitIntervalMeasure` and `L2Control m`: the Lebesgue measure restricted to `[0, 1]` and the
   real Hilbert space $L^2([0, 1]; \mathbb{R}^m)$.
2. `SobolevW12 q`: the Sobolev Hilbert space $W^{1,2}([0, 1]; \mathbb{R}^q)$ of absolutely
   continuous curves on `[0, 1]` with square-integrable weak derivative, equipped with its
   `NormedAddCommGroup`, `InnerProductSpace ℝ`, and `CompleteSpace` instances, exact norm identity
   `‖z‖ ^ 2 = ‖z.toL2‖ ^ 2 + ‖z.derivLp‖ ^ 2`, continuous point evaluation `SobolevW12.eval`,
   and converse lifting `exists_sobolevW12_of_absolutelyContinuousOnInterval`.

## Main declarations

* `Papers.arxiv_2602_07851.unitIntervalMeasure`
* `Papers.arxiv_2602_07851.L2Control`
* `Papers.arxiv_2602_07851.SobolevW12`
* `Papers.arxiv_2602_07851.SobolevW12.norm_sq_eq`, `Papers.arxiv_2602_07851.SobolevW12.norm_eq`,
  `Papers.arxiv_2602_07851.SobolevW12.inner_eq`, `Papers.arxiv_2602_07851.SobolevW12.eval`
* `Papers.arxiv_2602_07851.exists_sobolevW12_of_absolutelyContinuousOnInterval`

## Source correspondence

* `infeasible_DI.tex`, Section 2.1 (lines 219–229):
  definition of $\mathcal{L}^2([0, 1]; \mathbb{R}^m)$ and $W^{1,2}([0, 1]; \mathbb{R}^q)$ with
  norm $\|z\|_{W^{1,2}} := (\|z\|_{\mathcal{L}^2}^2 + \|\dot{z}\|_{\mathcal{L}^2}^2)^{1/2}$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2602_07851

/-! ### 1. Unit Interval Measure and $L^2([0, 1]; \mathbb{R}^m)$ -/

section UnitIntervalAndL2

/-- Lebesgue measure restricted to the compact time horizon `[0, 1]`. -/
@[expose] noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIntervalMeasure`. -/
lemma unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure]⟩

instance instNeZeroUnitIntervalMeasure : NeZero unitIntervalMeasure := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : unitIntervalMeasure (Icc (0 : ℝ) 1) = 0 := by simp [h]
  simp [unitIntervalMeasure, Real.volume_Icc] at h1

@[simp]
lemma unitIntervalMeasure_univ : unitIntervalMeasure univ = 1 := by
  simp [unitIntervalMeasure, Real.volume_Icc]

@[simp]
lemma unitIntervalMeasure_real_univ : unitIntervalMeasure.real univ = 1 := by
  simp [Measure.real]

/-- The Hilbert space `L²([0, 1]; EuclideanSpace ℝ (Fin m))` of square-integrable controls. -/
abbrev L2Control (m : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 unitIntervalMeasure

/-- Equivalence between integration against `unitIntervalMeasure` and interval integration on
`0..1`. -/
lemma integral_unitIntervalMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t, f t ∂unitIntervalMeasure = ∫ t in (0 : ℝ)..1, f t := by
  rw [unitIntervalMeasure_def, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Inner product in `L2Control m` expressed as an interval integral on `0..1`. -/
lemma l2Control_inner_eq_intervalIntegral {m : ℕ} (u v : L2Control m) :
    ⟪u, v⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪u t, v t⟫_ℝ := by
  rw [L2.inner_def, integral_unitIntervalMeasure_eq_intervalIntegral]

/-- Squared norm in `L2Control m` expressed as an interval integral on `0..1`. -/
lemma l2Control_norm_sq_eq_intervalIntegral {m : ℕ} (u : L2Control m) :
    ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, l2Control_inner_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

/-- Any `MemLp f 2 unitIntervalMeasure` function is interval-integrable on `0..1`. -/
lemma intervalIntegrable_of_memLp_unitIntervalMeasure {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f 2 unitIntervalMeasure) :
    IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (hf.integrable one_le_two)

/-- Every `u : L2Control m` is interval-integrable on `0..1`. -/
lemma intervalIntegrable_l2Control {m : ℕ} (u : L2Control m) :
    IntervalIntegrable u volume 0 1 :=
  intervalIntegrable_of_memLp_unitIntervalMeasure (Lp.memLp u)

/-- Any function continuous on `[0, 1]` belongs to `MemLp · 2 unitIntervalMeasure`. -/
lemma memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 unitIntervalMeasure := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hM t ht).trans (le_max_left M 0)

/-- Cauchy--Schwarz bound for `‖∫ s in a..b, g s‖` in terms of the `L²([0, 1])` energy of `g`. -/
lemma l2_norm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : MemLp g 2 unitIntervalMeasure) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ‖∫ s in a..b, g s‖ ≤ √(b - a) * √(∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2) := by
  have hg_sq : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg.norm.integrable_sq
  have hg_sq_sub : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume a b :=
    hg_sq.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2)
  calc
    ‖∫ s in a..b, g s‖ ≤ ∫ s in a..b, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ √(b - a) * √(∫ s in a..b, ‖g s‖ ^ 2) :=
        TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab hg_sq_sub
    _ ≤ √(b - a) * √(∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2) := by
        gcongr
        exact intervalIntegral.integral_mono_interval ha.1 hab hb.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_sq

end UnitIntervalAndL2

/-! ### 2. Sobolev Hilbert Space $W^{1,2}([0, 1]; \mathbb{R}^q)$ -/

section SobolevSpace

/-- The Sobolev Hilbert space `W^{1,2}([0, 1]; EuclideanSpace ℝ (Fin q))` of absolutely
continuous functions on `[0, 1]` with square-integrable derivative, normed by
`‖z‖ = √(‖z‖_{L²}² + ‖z'‖_{L²}²)`. -/
structure SobolevW12 (q : ℕ) where
  /-- Continuous representative on the compact horizon `[0, 1]`. -/
  toContinuousMap : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin q))
  /-- Weak derivative in `L²([0, 1]; ℝ^q)`. -/
  derivLp : L2Control q
  /-- Integral representation on `[0, 1]` from the left endpoint and weak derivative. -/
  eq_integral : ∀ t ∈ Icc (0 : ℝ) 1,
    IccExtend zero_le_one toContinuousMap t =
      IccExtend zero_le_one toContinuousMap 0 + ∫ s in (0 : ℝ)..t, derivLp s

noncomputable instance instCoeFunSobolevW12 (q : ℕ) :
    CoeFun (SobolevW12 q) (fun _ ↦ ℝ → EuclideanSpace ℝ (Fin q)) where
  coe z := IccExtend zero_le_one z.toContinuousMap

namespace SobolevW12

variable {q : ℕ}

lemma coe_def (z : SobolevW12 q) :
    (z : ℝ → EuclideanSpace ℝ (Fin q)) = IccExtend zero_le_one z.toContinuousMap := rfl

lemma coe_apply_mem (z : SobolevW12 q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z t = z.toContinuousMap ⟨t, ht⟩ :=
  IccExtend_of_mem zero_le_one z.toContinuousMap ht

lemma continuous (z : SobolevW12 q) : Continuous (z : ℝ → EuclideanSpace ℝ (Fin q)) :=
  z.toContinuousMap.continuous.comp continuous_projIcc

lemma continuousOn (z : SobolevW12 q) :
    ContinuousOn (z : ℝ → EuclideanSpace ℝ (Fin q)) (Icc 0 1) :=
  z.continuous.continuousOn

lemma eq_add_intervalIntegral (z : SobolevW12 q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z t = z 0 + ∫ s in (0 : ℝ)..t, z.derivLp s :=
  z.eq_integral t ht

lemma absolutelyContinuousOnInterval (z : SobolevW12 q) :
    AbsolutelyContinuousOnInterval (z : ℝ → EuclideanSpace ℝ (Fin q)) 0 1 :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one ((Lp.memLp z.derivLp).integrable one_le_two)).mpr z.eq_integral).1

lemma ae_hasDerivAt (z : SobolevW12 q) :
    ∀ᵐ t ∂unitIntervalMeasure, HasDerivAt (z : ℝ → EuclideanSpace ℝ (Fin q)) (z.derivLp t) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one ((Lp.memLp z.derivLp).integrable one_le_two)).mpr z.eq_integral).2

@[ext]
theorem ext {z₁ z₂ : SobolevW12 q} (h : ∀ t ∈ Icc (0 : ℝ) 1, z₁ t = z₂ t) : z₁ = z₂ := by
  have hmap : z₁.toContinuousMap = z₂.toContinuousMap := by
    ext ⟨t, ht⟩ i
    have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i) (h t ht)
    rwa [coe_apply_mem z₁ ht, coe_apply_mem z₂ ht] at hpt
  have hderiv : z₁.derivLp = z₂.derivLp := by
    refine Lp.ext ?_
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    have hIoo : ∀ᵐ t ∂unitIntervalMeasure, t ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0,
        ae_restrict_of_ae hne1] with t ht h0 h1
      exact ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩
    filter_upwards [z₁.ae_hasDerivAt, z₂.ae_hasDerivAt, hIoo] with t hd₁ hd₂ ht
    have hev : (z₁ : ℝ → EuclideanSpace ℝ (Fin q)) =ᶠ[𝓝 t] z₂ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact h s (Ioo_subset_Icc_self hs)
    exact (hd₁.congr_of_eventuallyEq hev.symm).unique hd₂
  cases z₁; cases z₂; simp only [mk.injEq]; exact ⟨hmap, hderiv⟩

/-- The canonical `L²` embedding of `z : SobolevW12 q` into `L2Control q`. -/
noncomputable def toL2 (z : SobolevW12 q) : L2Control q :=
  (memLp_of_continuousOn_Icc z.continuousOn).toLp z

lemma toL2_ae_eq (z : SobolevW12 q) : z.toL2 =ᵐ[unitIntervalMeasure] z :=
  (memLp_of_continuousOn_Icc z.continuousOn).coeFn_toLp

private lemma eq_of_continuous_ae_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[unitIntervalMeasure] g) : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t := by
  let S : Set ℝ := {t | f t = g t}
  have hS_closed : IsClosed S := isClosed_eq hf hg
  have hIoo_sub : Ioo (0 : ℝ) 1 ⊆ closure S := by
    intro t ht
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a := max 0 (t - ε / 2)
    let b := min 1 (t + ε / 2)
    have hab : a < b := by
      refine lt_min (max_lt zero_lt_one (by linarith [ht.2]))
        (max_lt (by linarith [ht.1]) (by linarith [hε]))
    have hvol_pos : 0 < unitIntervalMeasure (Ioo a b) := by
      rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_max_left _ _)
          (min_le_left _ _)))]
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr hab
    have hnonempty : (Ioo a b ∩ S).Nonempty := by
      by_contra hmt
      rw [not_nonempty_iff_eq_empty] at hmt
      have hzero : unitIntervalMeasure (Ioo a b) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hae
        intro hfx
        exact absurd ⟨hx, hfx⟩ (hmt ▸ notMem_empty x)
      exact hvol_pos.ne' hzero
    obtain ⟨y, hyIoo, hyS⟩ := hnonempty
    refine ⟨y, hyS, ?_⟩
    have ha_lt : t - ε < y :=
      lt_of_le_of_lt (by linarith [le_max_right (0 : ℝ) (t - ε / 2)]) hyIoo.1
    have hb_lt : y < t + ε :=
      lt_of_lt_of_le hyIoo.2 (by linarith [min_le_right (1 : ℝ) (t + ε / 2)])
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  intro t ht
  have ht_cl : t ∈ closure S :=
    closure_minimal hIoo_sub isClosed_closure (closure_Ioo (zero_ne_one' ℝ) ▸ ht)
  rwa [hS_closed.closure_eq] at ht_cl

noncomputable instance instZero : Zero (SobolevW12 q) where
  zero :=
    { toContinuousMap := 0
      derivLp := 0
      eq_integral := fun t _ ↦ by
        change (0 : EuclideanSpace ℝ (Fin q)) = 0 + ∫ s in (0 : ℝ)..t, (0 : L2Control q) s
        simp }

noncomputable instance instAdd : Add (SobolevW12 q) where
  add z₁ z₂ :=
    { toContinuousMap := z₁.toContinuousMap + z₂.toContinuousMap
      derivLp := z₁.derivLp + z₂.derivLp
      eq_integral := fun t ht ↦ by
        have hsum : ∀ r, IccExtend zero_le_one (z₁.toContinuousMap + z₂.toContinuousMap) r =
            z₁ r + z₂ r := fun _ ↦ rfl
        rw [hsum t, hsum 0, z₁.eq_add_intervalIntegral ht, z₂.eq_add_intervalIntegral ht]
        have hint : (∫ s in (0 : ℝ)..t, (z₁.derivLp + z₂.derivLp) s) =
            (∫ s in (0 : ℝ)..t, z₁.derivLp s) + ∫ s in (0 : ℝ)..t, z₂.derivLp s := by
          have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
            Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
          have hae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
              (z₁.derivLp + z₂.derivLp) s = z₁.derivLp s + z₂.derivLp s := by
            rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
            exact ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add z₁.derivLp z₂.derivLp)
          rw [intervalIntegral.integral_congr_ae hae,
            intervalIntegral.integral_add ((intervalIntegrable_l2Control z₁.derivLp).mono_set
              (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
              ((intervalIntegrable_l2Control z₂.derivLp).mono_set
              (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))]
        rw [hint]; abel }

noncomputable instance instNeg : Neg (SobolevW12 q) where
  neg z :=
    { toContinuousMap := -z.toContinuousMap
      derivLp := -z.derivLp
      eq_integral := fun t ht ↦ by
        have hneg : ∀ r, IccExtend zero_le_one (-z.toContinuousMap) r = -z r := fun _ ↦ rfl
        rw [hneg t, hneg 0, z.eq_add_intervalIntegral ht]
        have hint : (∫ s in (0 : ℝ)..t, (-z.derivLp) s) = -∫ s in (0 : ℝ)..t, z.derivLp s := by
          have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
            Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
          have hae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t → (-z.derivLp) s = -z.derivLp s := by
            rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
            exact ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_neg z.derivLp)
          rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg]
        rw [hint]; abel }

noncomputable instance instSMul : SMul ℝ (SobolevW12 q) where
  smul c z :=
    { toContinuousMap := c • z.toContinuousMap
      derivLp := c • z.derivLp
      eq_integral := fun t ht ↦ by
        have hsmul : ∀ r, IccExtend zero_le_one (c • z.toContinuousMap) r = c • z r := fun _ ↦ rfl
        rw [hsmul t, hsmul 0, z.eq_add_intervalIntegral ht]
        have hint : (∫ s in (0 : ℝ)..t, (c • z.derivLp) s) =
            c • ∫ s in (0 : ℝ)..t, z.derivLp s := by
          have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
            Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
          have hae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
              (c • z.derivLp) s = c • z.derivLp s := by
            rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
            exact ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c z.derivLp)
          rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_smul]
        rw [hint, smul_add] }

@[simp] lemma zero_apply (t : ℝ) : (0 : SobolevW12 q) t = 0 := rfl
@[simp] lemma add_apply (z₁ z₂ : SobolevW12 q) (t : ℝ) : (z₁ + z₂) t = z₁ t + z₂ t := rfl
@[simp] lemma neg_apply (z : SobolevW12 q) (t : ℝ) : (-z) t = -z t := rfl
@[simp] lemma smul_apply (c : ℝ) (z : SobolevW12 q) (t : ℝ) : (c • z) t = c • z t := rfl
@[simp] lemma add_derivLp (z₁ z₂ : SobolevW12 q) :
    (z₁ + z₂).derivLp = z₁.derivLp + z₂.derivLp := rfl
@[simp] lemma neg_derivLp (z : SobolevW12 q) : (-z).derivLp = -z.derivLp := rfl
@[simp] lemma zero_derivLp : (0 : SobolevW12 q).derivLp = 0 := rfl
@[simp] lemma smul_derivLp (c : ℝ) (z : SobolevW12 q) : (c • z).derivLp = c • z.derivLp := rfl

noncomputable instance instAddCommGroup : AddCommGroup (SobolevW12 q) where
  add_assoc a b c := by ext t _; simp [add_assoc]
  zero_add a := by ext t _; simp
  add_zero a := by ext t _; simp
  neg_add_cancel a := by ext t _; simp
  add_comm a b := by ext t _; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma sub_apply (z₁ z₂ : SobolevW12 q) (t : ℝ) : (z₁ - z₂) t = z₁ t - z₂ t := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

@[simp] lemma sub_derivLp (z₁ z₂ : SobolevW12 q) : (z₁ - z₂).derivLp = z₁.derivLp - z₂.derivLp := by
  rw [sub_eq_add_neg, add_derivLp, neg_derivLp, sub_eq_add_neg]

noncomputable instance instModule : Module ℝ (SobolevW12 q) where
  one_smul a := by ext t _; simp
  mul_smul c d a := by ext t _; simp [mul_smul]
  smul_zero c := by ext t _; simp
  smul_add c a b := by ext t _; simp [smul_add]
  add_smul c d a := by ext t _; simp [add_smul]
  zero_smul a := by ext t _; simp

@[simp]
lemma toL2_zero : (0 : SobolevW12 q).toL2 = 0 := by
  refine Lp.ext ?_
  filter_upwards [toL2_ae_eq (0 : SobolevW12 q), Lp.coeFn_zero (EuclideanSpace ℝ (Fin q)) 2
    unitIntervalMeasure] with t ht h0
  rw [ht, h0, Pi.zero_apply, zero_apply]

@[simp]
lemma toL2_add (z₁ z₂ : SobolevW12 q) : (z₁ + z₂).toL2 = z₁.toL2 + z₂.toL2 := by
  refine Lp.ext ?_
  filter_upwards [toL2_ae_eq (z₁ + z₂), toL2_ae_eq z₁, toL2_ae_eq z₂,
    Lp.coeFn_add z₁.toL2 z₂.toL2] with t h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2, add_apply]

@[simp]
lemma toL2_neg (z : SobolevW12 q) : (-z).toL2 = -z.toL2 := by
  refine Lp.ext ?_
  filter_upwards [toL2_ae_eq (-z), toL2_ae_eq z, Lp.coeFn_neg z.toL2] with t hnz hz hneg
  rw [hnz, hneg, Pi.neg_apply, hz, neg_apply]

@[simp]
lemma toL2_sub (z₁ z₂ : SobolevW12 q) : (z₁ - z₂).toL2 = z₁.toL2 - z₂.toL2 := by
  rw [sub_eq_add_neg, toL2_add, toL2_neg, sub_eq_add_neg]

@[simp]
lemma toL2_smul (c : ℝ) (z : SobolevW12 q) : (c • z).toL2 = c • z.toL2 := by
  refine Lp.ext ?_
  filter_upwards [toL2_ae_eq (c • z), toL2_ae_eq z, Lp.coeFn_smul c z.toL2] with t hcz hz hsmul
  rw [hcz, hsmul, Pi.smul_apply, hz, smul_apply]

/-- Linear embedding of `SobolevW12 q` into `WithLp 2 (L2Control q × L2Control q)`. -/
@[expose] noncomputable def toL2Prod (z : SobolevW12 q) :
    WithLp 2 (L2Control q × L2Control q) :=
  WithLp.toLp 2 (z.toL2, z.derivLp)

lemma toL2Prod_def (z : SobolevW12 q) :
    toL2Prod z = WithLp.toLp 2 (z.toL2, z.derivLp) := rfl

/-- Linear map version of `SobolevW12.toL2Prod`. -/
@[expose] noncomputable def toL2ProdLinearMap :
    SobolevW12 q →ₗ[ℝ] WithLp 2 (L2Control q × L2Control q) where
  toFun := toL2Prod
  map_add' z₁ z₂ := by
    apply WithLp.ofLp_injective
    ext <;> simp [toL2Prod]
  map_smul' c z := by
    apply WithLp.ofLp_injective
    ext <;> simp [toL2Prod]

lemma toL2Prod_injective : Function.Injective (toL2Prod (q := q)) := by
  intro z₁ z₂ h
  have hl2 : z₁.toL2 = z₂.toL2 := congrArg (fun p ↦ (WithLp.ofLp p).1) h
  have hae : (z₁ : ℝ → EuclideanSpace ℝ (Fin q)) =ᵐ[unitIntervalMeasure] z₂ := by
    filter_upwards [z₁.toL2_ae_eq, z₂.toL2_ae_eq] with t h1 h2
    rw [← h1, ← h2, hl2]
  exact ext (eq_of_continuous_ae_eq z₁.continuous z₂.continuous hae)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SobolevW12 q) :=
  NormedAddCommGroup.induced (SobolevW12 q) (WithLp 2 (L2Control q × L2Control q))
    toL2ProdLinearMap toL2Prod_injective

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (SobolevW12 q) where
  norm_smul_le c z := by
    change ‖toL2Prod (c • z)‖ ≤ ‖c‖ * ‖toL2Prod z‖
    rw [show toL2Prod (c • z) = c • toL2Prod z from toL2ProdLinearMap.map_smul c z]
    exact norm_smul_le c (toL2Prod z)
  inner z₁ z₂ := ⟪z₁.toL2, z₂.toL2⟫_ℝ + ⟪z₁.derivLp, z₂.derivLp⟫_ℝ
  norm_sq_eq_re_inner z := by
    change ‖toL2Prod z‖ ^ 2 = RCLike.re (⟪z.toL2, z.toL2⟫_ℝ + ⟪z.derivLp, z.derivLp⟫_ℝ)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [toL2Prod]
  conj_inner_symm z₁ z₂ := by
    simp [real_inner_comm]
  add_left z₁ z₂ z₃ := by
    simp only [toL2_add, add_derivLp, inner_add_left]
    ring
  smul_left z₁ z₂ c := by
    simp only [toL2_smul, smul_derivLp, inner_smul_left, RCLike.conj_to_real]
    ring

/-- Exact squared Sobolev norm identity `‖z‖² = ‖z‖_{L²}² + ‖z'‖_{L²}²`. -/
theorem norm_sq_eq (z : SobolevW12 q) :
    ‖z‖ ^ 2 = ‖z.toL2‖ ^ 2 + ‖z.derivLp‖ ^ 2 := by
  change ‖toL2Prod z‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Exact Sobolev norm formula `‖z‖ = √(‖z‖_{L²}² + ‖z'‖_{L²}²)`. -/
theorem norm_eq (z : SobolevW12 q) :
    ‖z‖ = √(‖z.toL2‖ ^ 2 + ‖z.derivLp‖ ^ 2) := by
  rw [← norm_sq_eq, Real.sqrt_sq (norm_nonneg z)]

/-- Exact Sobolev inner product formula. -/
theorem inner_eq (z₁ z₂ : SobolevW12 q) :
    ⟪z₁, z₂⟫_ℝ = ⟪z₁.toL2, z₂.toL2⟫_ℝ + ⟪z₁.derivLp, z₂.derivLp⟫_ℝ :=
  rfl

lemma norm_derivLp_le (z : SobolevW12 q) : ‖z.derivLp‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [norm_sq_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma norm_toL2_le (z : SobolevW12 q) : ‖z.toL2‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [norm_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma norm_eval_le (z : SobolevW12 q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖z t‖ ≤ √2 * ‖z‖ := by
  have hdiff : ∀ s ∈ Icc (0 : ℝ) 1, ‖z t - z s‖ ≤ ‖z.derivLp‖ := by
    intro s hs
    have heq : z t - z s = ∫ r in s..t, z.derivLp r := by
      rw [z.eq_add_intervalIntegral ht, z.eq_add_intervalIntegral hs, add_sub_add_left_eq_sub]
      have h0s : IntervalIntegrable (z.derivLp : ℝ → EuclideanSpace ℝ (Fin q)) volume 0 s :=
        (intervalIntegrable_l2Control z.derivLp).mono_set
          (by rw [uIcc_of_le zero_le_one, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
      have hst : IntervalIntegrable (z.derivLp : ℝ → EuclideanSpace ℝ (Fin q)) volume s t :=
        (intervalIntegrable_l2Control z.derivLp).mono_set
          (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hs ht)
      rw [← intervalIntegral.integral_add_adjacent_intervals h0s hst]
      abel
    rw [heq]
    rcases le_total s t with hst | hts
    · have hle := l2_norm_integral_le (Lp.memLp z.derivLp) hs ht hst
      have hsqrt_le : √(t - s) ≤ 1 := by
        calc √(t - s) ≤ √1 := Real.sqrt_le_sqrt (by linarith [hs.1, ht.2])
          _ = 1 := Real.sqrt_one
      have hsq_eq : √(∫ r in (0 : ℝ)..1, ‖z.derivLp r‖ ^ 2) = ‖z.derivLp‖ := by
        rw [← l2Control_norm_sq_eq_intervalIntegral, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq_eq] at hle
      exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hsqrt_le)
    · rw [intervalIntegral.integral_symm t s, norm_neg]
      have hle := l2_norm_integral_le (Lp.memLp z.derivLp) ht hs hts
      have hsqrt_le : √(s - t) ≤ 1 := by
        calc √(s - t) ≤ √1 := Real.sqrt_le_sqrt (by linarith [ht.1, hs.2])
          _ = 1 := Real.sqrt_one
      have hsq_eq : √(∫ r in (0 : ℝ)..1, ‖z.derivLp r‖ ^ 2) = ‖z.derivLp‖ := by
        rw [← l2Control_norm_sq_eq_intervalIntegral, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq_eq] at hle
      exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hsqrt_le)
  have hint_pt : ∀ s ∈ Icc (0 : ℝ) 1, ‖z t‖ ≤ ‖z s‖ + ‖z.derivLp‖ := fun s hs ↦ by
    calc ‖z t‖ = ‖(z t - z s) + z s‖ := by abel_nf
      _ ≤ ‖z t - z s‖ + ‖z s‖ := norm_add_le _ _
      _ ≤ ‖z s‖ + ‖z.derivLp‖ := by linarith [hdiff s hs]
  have hint_s : ‖z t‖ ≤ ∫ s in (0 : ℝ)..1, (‖z s‖ + ‖z.derivLp‖) := by
    have h1 : (∫ _s in (0 : ℝ)..1, ‖z t‖) = ‖z t‖ := by simp
    rw [← h1]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ?_ hint_pt
    exact (z.continuousOn.norm.add continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hint_z : (∫ s in (0 : ℝ)..1, ‖z s‖) ≤ ‖z.toL2‖ := by
    have hcongr : (∫ s in (0 : ℝ)..1, ‖z s‖) = ∫ s in (0 : ℝ)..1, ‖z.toL2 s‖ := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [z.toL2_ae_eq] with s hs
      rw [hs]
    rw [hcongr]
    have hcs := l2_norm_integral_le (g := fun s ↦ ‖z.toL2 s‖)
      ((Lp.memLp z.toL2).norm) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one
    have hnonneg : (∫ s in (0 : ℝ)..1, ‖z.toL2 s‖) = ‖∫ s in (0 : ℝ)..1, ‖z.toL2 s‖‖ :=
      (Real.norm_of_nonneg
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)).symm
    rw [hnonneg]
    refine hcs.trans_eq ?_
    simp only [sub_zero, Real.sqrt_one, one_mul, Real.norm_eq_abs, sq_abs]
    rw [← l2Control_norm_sq_eq_intervalIntegral, Real.sqrt_sq (norm_nonneg _)]
  have hint_sum : (∫ s in (0 : ℝ)..1, (‖z s‖ + ‖z.derivLp‖)) =
      (∫ s in (0 : ℝ)..1, ‖z s‖) + ‖z.derivLp‖ := by
    rw [intervalIntegral.integral_add (z.continuousOn.norm.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hsum_le : ‖z.toL2‖ + ‖z.derivLp‖ ≤ √2 * ‖z‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_sq_eq]
    nlinarith [sq_nonneg (‖z.toL2‖ - ‖z.derivLp‖)]
  linarith

/-- Continuous point evaluation `z ↦ z t` on `SobolevW12 q` for `t ∈ [0, 1]`. -/
noncomputable def eval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    SobolevW12 q →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  ({ toFun := fun z ↦ z t
     map_add' := fun z₁ z₂ ↦ add_apply z₁ z₂ t
     map_smul' := fun c z ↦ smul_apply c z t } :
     SobolevW12 q →ₗ[ℝ] EuclideanSpace ℝ (Fin q)).mkContinuous
    √2 (fun z ↦ norm_eval_le z ht)

@[simp]
lemma eval_apply (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : SobolevW12 q) :
    eval t ht z = z t := by
  have h : eval t ht z = z.toContinuousMap ⟨t, ht⟩ := by
    unfold eval
    exact coe_apply_mem z ht
  exact h.trans (coe_apply_mem z ht).symm

noncomputable instance instCompleteSpace : CompleteSpace (SobolevW12 q) :=
  UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have h0_cauchy : CauchySeq fun k ↦ u k 0 := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← sub_apply]
      calc
        ‖(u m - u n) 0‖ ≤ √2 * ‖u m - u n‖ := norm_eval_le _ (left_mem_Icc.mpr zero_le_one)
        _ < √2 * (ε / 2) := by
            gcongr
            simpa [dist_eq_norm] using hN m hm n hn
        _ < ε := by
            have hsq2 : √2 < 2 := by
              rw [Real.sqrt_lt' zero_lt_two]
              norm_num
            nlinarith
    have hd_cauchy : CauchySeq fun k ↦ (u k).derivLp := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← sub_derivLp]
      exact (norm_derivLp_le _).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete h0_cauchy
    obtain ⟨gLim, hgLim⟩ := cauchySeq_tendsto_of_complete hd_cauchy
    let fLim : ℝ → EuclideanSpace ℝ (Fin q) := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, gLim s
    have hfLim_cont : ContinuousOn fLim (Icc 0 1) := by
      refine continuousOn_const.add ?_
      rw [← uIcc_of_le zero_le_one]
      refine intervalIntegral.continuousOn_primitive_interval
        (f := (gLim : ℝ → EuclideanSpace ℝ (Fin q))) (μ := volume) (a := 0) (b := 1) ?_
      rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
        (intervalIntegrable_l2Control gLim)
    let cMap : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin q)) :=
      ⟨fun t ↦ fLim t.1, continuousOn_iff_continuous_domRestrict.mp hfLim_cont⟩
    let zLim : SobolevW12 q :=
      { toContinuousMap := cMap
        derivLp := gLim
        eq_integral := fun t ht ↦ by
          rw [IccExtend_of_mem zero_le_one _ ht,
            IccExtend_of_mem zero_le_one _ (left_mem_Icc.mpr zero_le_one)]
          change x₀ + ∫ s in (0 : ℝ)..t, gLim s =
            (x₀ + ∫ s in (0 : ℝ)..0, gLim s) + ∫ s in (0 : ℝ)..t, gLim s
          rw [intervalIntegral.integral_same, add_zero] }
    have hz_unif : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖u k t - zLim t‖ ≤ ‖u k 0 - x₀‖ + ‖(u k).derivLp - gLim‖ := by
      intro k t ht
      have hdiff : u k t - zLim t =
          (u k 0 - x₀) + ∫ s in (0 : ℝ)..t, ((u k).derivLp - gLim) s := by
        rw [coe_apply_mem zLim ht, show cMap ⟨t, ht⟩ = x₀ + ∫ s in (0 : ℝ)..t, gLim s from rfl,
          (u k).eq_add_intervalIntegral ht]
        have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
        have hae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
            ((u k).derivLp - gLim) s = (u k).derivLp s - gLim s := by
          rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
          exact ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub (u k).derivLp gLim)
        have hint_sub : (∫ s in (0 : ℝ)..t, ((u k).derivLp - gLim) s) =
            (∫ s in (0 : ℝ)..t, (u k).derivLp s) - ∫ s in (0 : ℝ)..t, gLim s := by
          rw [intervalIntegral.integral_congr_ae hae,
            intervalIntegral.integral_sub ((intervalIntegrable_l2Control _).mono_set
              (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
              ((intervalIntegrable_l2Control _).mono_set
              (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))]
        rw [hint_sub]; abel
      have hint_le := l2_norm_integral_le (Lp.memLp ((u k).derivLp - gLim))
        (left_mem_Icc.mpr zero_le_one) ht ht.1
      have hsqrt_le : √(t - 0) ≤ 1 := by
        calc √(t - 0) ≤ √1 := Real.sqrt_le_sqrt (by linarith [ht.2])
          _ = 1 := Real.sqrt_one
      have hsq_eq : √(∫ s in (0 : ℝ)..1, ‖((u k).derivLp - gLim) s‖ ^ 2) =
          ‖(u k).derivLp - gLim‖ := by
        rw [← l2Control_norm_sq_eq_intervalIntegral, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq_eq] at hint_le
      calc
        ‖u k t - zLim t‖ ≤ ‖u k 0 - x₀‖ + ‖∫ s in (0 : ℝ)..t, ((u k).derivLp - gLim) s‖ := by
            rw [hdiff]; exact norm_add_le _ _
        _ ≤ ‖u k 0 - x₀‖ + ‖(u k).derivLp - gLim‖ := by
            gcongr; exact hint_le.trans (mul_le_of_le_one_left (norm_nonneg _) hsqrt_le)
    have htoL2_le : ∀ k, ‖(u k).toL2 - zLim.toL2‖ ≤ ‖u k 0 - x₀‖ + ‖(u k).derivLp - gLim‖ := by
      intro k
      set C := ‖u k 0 - x₀‖ + ‖(u k).derivLp - gLim‖
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [← toL2_sub, l2Control_norm_sq_eq_intervalIntegral]
      have hcongr : (∫ t in (0 : ℝ)..1, ‖(u k - zLim).toL2 t‖ ^ 2) =
          ∫ t in (0 : ℝ)..1, ‖u k t - zLim t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        refine integral_congr_ae ?_
        filter_upwards [(u k - zLim).toL2_ae_eq] with t ht
        rw [ht, sub_apply]
      rw [hcongr]
      calc
        (∫ t in (0 : ℝ)..1, ‖u k t - zLim t‖ ^ 2) ≤ ∫ _t in (0 : ℝ)..1, C ^ 2 := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const ?_
            · exact (((u k).continuousOn.sub zLim.continuousOn).norm.pow
                2).intervalIntegrable_of_Icc zero_le_one
            · intro t ht
              exact pow_le_pow_left₀ (norm_nonneg _) (hz_unif k t ht) 2
        _ = C ^ 2 := by simp
    have hx0_lim : Tendsto (fun k ↦ ‖u k 0 - x₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hx₀
    have hg_lim : Tendsto (fun k ↦ ‖(u k).derivLp - gLim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hgLim
    have hbound_lim : Tendsto (fun k ↦ √((‖u k 0 - x₀‖ + ‖(u k).derivLp - gLim‖) ^ 2 +
        ‖(u k).derivLp - gLim‖ ^ 2)) atTop (𝓝 0) := by
      have hsq := (((hx0_lim.add hg_lim).pow 2).add (hg_lim.pow 2)).sqrt
      simpa using hsq
    have hu_lim : Tendsto u atTop (𝓝 zLim) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound_lim
      rw [norm_eq (u k - zLim), sub_derivLp, toL2_sub]
      change √(‖(u k).toL2 - zLim.toL2‖ ^ 2 + ‖(u k).derivLp - gLim‖ ^ 2) ≤ _
      exact Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (htoL2_le k) 2) _)
    exact ⟨zLim, hu_lim⟩

end SobolevW12

/-- Converse equivalence: every absolutely continuous curve `x` on `[0, 1]` whose classical
derivative `deriv x` belongs to `L²([0, 1])` lifts to `SobolevW12 q` with matching values on
`[0, 1]` and matching derivative a.e. -/
theorem exists_sobolevW12_of_absolutelyContinuousOnInterval {q : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin q)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 1)
    (hdx : MemLp (deriv x) 2 unitIntervalMeasure) :
    ∃ z : SobolevW12 q, EqOn z x (Icc 0 1) ∧ z.derivLp =ᵐ[unitIntervalMeasure] deriv x := by
  let gLp : L2Control q := hdx.toLp (deriv x)
  have hg_ae : gLp =ᵐ[unitIntervalMeasure] deriv x := hdx.coeFn_toLp
  have hcongr_int : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, gLp s) = ∫ s in (0 : ℝ)..t, deriv x s := by
    intro t ht
    have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hg_ae)
  have hx_eq : ∀ t ∈ Icc (0 : ℝ) 1, x t = x 0 + ∫ s in (0 : ℝ)..t, gLp s := by
    intro t ht
    rw [hcongr_int t ht]
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2
    rw [(hx_ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional, add_sub_cancel]
  let cMap : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin q)) :=
    ⟨fun t ↦ x t.1, continuousOn_iff_continuous_domRestrict.mp
      (by simpa [uIcc_of_le zero_le_one] using hx_ac.continuousOn)⟩
  let z : SobolevW12 q :=
    { toContinuousMap := cMap
      derivLp := gLp
      eq_integral := fun t ht ↦ by
        simp only [cMap, IccExtend_of_mem zero_le_one _ ht,
          IccExtend_of_mem zero_le_one _ (left_mem_Icc.mpr zero_le_one)]
        exact hx_eq t ht }
  refine ⟨z, fun t ht ↦ ?_, hg_ae⟩
  exact IccExtend_of_mem zero_le_one cMap ht

end SobolevSpace

end Papers.arxiv_2602_07851
