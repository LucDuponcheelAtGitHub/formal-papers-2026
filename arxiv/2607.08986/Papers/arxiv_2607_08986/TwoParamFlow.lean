module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2607_08986.NewtonEvolution

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Parameter Characteristic Flow and Short-Window Excursion Bounds

This module defines the short-window Picard--Lindelöf buffer predicate `LocalSmallness_PL_buffer`,
clamps the time variable to $[0, T]$ (`clampedTime`, `clampedVlasovField`), constructs the
two-parameter characteristic flow `twoParamFlow` ($\Phi_{s \to t}(z)$), proves its cocycle,
inversion, exponential Lipschitz, and joint continuity properties, and establishes the quadratic
short-window spatial excursion bound `norm_twoParamFlow_le_of_localSmallness` under $L T^2 < 1$
from Joseph K. Miller, *A Formalization of the Mean-Field Derivation of the Vlasov Equation*
(`arXiv:2607.08986v2`).

## Main declarations

* `Papers.arxiv_2607_08986.LocalSmallness_PL_buffer`: short-window buffer condition
  $(L : \mathbb{R}) T^2 < 1$.
* `Papers.arxiv_2607_08986.clampedTime` and
  `Papers.arxiv_2607_08986.clampedVlasovField`: time clamping to $[0, T]$ and the globally
  extended Vlasov phase-space vector field.
* `Papers.arxiv_2607_08986.twoParamFlow` and
  `Papers.arxiv_2607_08986.twoParamFlowHomeomorph`: the two-parameter characteristic flow
  $\Phi_{s \to t}(z)$ and its homeomorphism packaging, with `twoParamFlow_self`,
  `hasDerivAt_twoParamFlow`, `twoParamFlow_comp`, `twoParamFlow_inv`, `dist_twoParamFlow_le`,
  `lipschitzWith_twoParamFlow`, and `continuous_twoParamFlow`.
* `Papers.arxiv_2607_08986.norm_twoParamFlow_le_of_localSmallness`: short-window phase-space
  excursion bound under `LocalSmallness_PL_buffer L T`.

## Source correspondence

* Section 1.3 (`\label{thm:superposition}`), Section 3.4 (`\label{ssec:superposition}`), and
  Appendix A lines 1319–1338 -> `LocalSmallness_PL_buffer`, `clampedTime`, `clampedVlasovField`,
  `twoParamFlow`, `norm_twoParamFlow_le_of_localSmallness`
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08986

/-! ### Short-Window Buffer Predicate -/

/-- The short-window Picard--Lindelöf buffer condition $(L : \mathbb{R}) T^2 < 1$ controlling
characteristic excursions over $[0, T]$. -/
def LocalSmallness_PL_buffer (L : NNReal) (T : ℝ) : Prop := (L : ℝ) * T ^ 2 < 1

/-- Definitional unfolding of `LocalSmallness_PL_buffer`. -/
theorem localSmallness_PL_buffer_def (L : NNReal) (T : ℝ) :
    LocalSmallness_PL_buffer L T ↔ (L : ℝ) * T ^ 2 < 1 := by rfl

/-- Characterization of `LocalSmallness_PL_buffer`. -/
@[simp, grind =]
theorem localSmallness_PL_buffer_iff {L : NNReal} {T : ℝ} :
    LocalSmallness_PL_buffer L T ↔ (L : ℝ) * T ^ 2 < 1 := by rfl

/-! ### Clamped Vlasov Field and Two-Parameter Characteristic Flow -/

/-- Clamping time $t \in \mathbb{R}$ to the interval $[0, T]$ via $\max(0, \min(T, t))$. -/
def clampedTime (T t : ℝ) : ℝ := max 0 (min T t)

/-- Unfolding lemma for `clampedTime`. -/
theorem clampedTime_def (T t : ℝ) : clampedTime T t = max 0 (min T t) := by rfl

/-- `clampedTime T` is continuous on $\mathbb{R}$. -/
theorem continuous_clampedTime (T : ℝ) : Continuous (clampedTime T) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- For $0 \le T$, `clampedTime T t` always lies in $[0, T]$. -/
theorem clampedTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampedTime T t ∈ Set.Icc 0 T :=
  ⟨le_max_left 0 (min T t), max_le hT (min_le_left T t)⟩

/-- For $t \in [0, T]$, `clampedTime T t = t`. -/
@[simp]
theorem clampedTime_eq_self {T t : ℝ} (ht : t ∈ Set.Icc 0 T) : clampedTime T t = t := by
  rw [clampedTime_def, min_eq_right ht.2, max_eq_right ht.1]

/-- The Vlasov phase-space vector field with time clamped to $[0, T]$:
$v(t, z) = (z.2, -(\nabla W * \rho_{\mathrm{clamp}(t)})(z.1))$. -/
def clampedVlasovField {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  (z.2, -convolveFunctionMeasure gradW (spatialMarginal (f (clampedTime T t))) z.1)

/-- Unfolding lemma for `clampedVlasovField`. -/
theorem clampedVlasovField_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (t : ℝ) (z : PhaseSpace d) :
    clampedVlasovField gradW f T t z =
      (z.2, -convolveFunctionMeasure gradW (spatialMarginal (f (clampedTime T t))) z.1) := by rfl

/-- First (spatial velocity) component of `clampedVlasovField`. -/
@[simp]
theorem clampedVlasovField_fst {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (t : ℝ) (z : PhaseSpace d) :
    (clampedVlasovField gradW f T t z).1 = z.2 := by
  rw [clampedVlasovField_def]

/-- Second (acceleration) component of `clampedVlasovField`. -/
@[simp]
theorem clampedVlasovField_snd {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (t : ℝ) (z : PhaseSpace d) :
    (clampedVlasovField gradW f T t z).2 =
      -convolveFunctionMeasure gradW (spatialMarginal (f (clampedTime T t))) z.1 := by
  rw [clampedVlasovField_def]

/-- On $[0, T]$, `clampedVlasovField` agrees with `vlasovField`. -/
theorem clampedVlasovField_eq_vlasovField {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (z : PhaseSpace d) :
    clampedVlasovField gradW f T t z =
      vlasovField gradW (fun s ↦ spatialMarginal (f s)) t z := by
  rw [clampedVlasovField_def, vlasovField_def, clampedTime_eq_self ht]

/-- **Two-parameter characteristic flow $\Phi_{s \to t}(z)$.** -/
def twoParamFlow {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (s t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  ODE.nonautFlowGlobal (clampedVlasovField gradW f T) s z t

/-- Unfolding lemma for `twoParamFlow`. -/
theorem twoParamFlow_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (s t : ℝ) (z : PhaseSpace d) :
    twoParamFlow gradW f T s t z =
      ODE.nonautFlowGlobal (clampedVlasovField gradW f T) s z t := by rfl

/-- At coinciding times $t = s$, the two-parameter characteristic flow is the identity. -/
@[simp, grind =]
theorem twoParamFlow_self {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (s : ℝ) (z : PhaseSpace d) :
    twoParamFlow gradW f T s s z = z := by
  rw [twoParamFlow_def]
  exact ODE.nonautFlowGlobal_init (clampedVlasovField gradW f T) s z

section FlowProperties

variable {d : ℕ} {gradW : PhysSpace d → PhysSpace d} {L : NNReal}
  (hL : LipschitzWith L gradW) {f : ℝ → Measure (PhaseSpace d)} {T : ℝ} (hT : 0 ≤ T)
  (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))

include hL hT hf_mom in
/-- For every $t \in \mathbb{R}$, `clampedVlasovField gradW f T t` is $\max(1, L)$-Lipschitz in
$z$. -/
theorem lipschitzWith_clampedVlasovField (t : ℝ) :
    LipschitzWith (max 1 L) (clampedVlasovField gradW f T t) := by
  have hmom := hf_mom (clampedTime T t) (clampedTime_mem_Icc hT t)
  have : IsProbabilityMeasure (spatialMarginal (f (clampedTime T t))) :=
    hmom.isProbabilityMeasure_spatialMarginal
  have hfn : clampedVlasovField gradW f T t =
      vlasovField gradW (fun s ↦ spatialMarginal (f (clampedTime T s))) t := by
    funext z; rw [clampedVlasovField_def, vlasovField_def]
  rw [hfn]
  exact lipschitzWith_vlasovField_of_isProbabilityMeasure hL
    (fun s ↦ spatialMarginal (f (clampedTime T s))) t

include hL hT hf_mom in
/-- Pointwise norm bound on the spatial Lipschitz difference of `clampedVlasovField`. -/
theorem norm_clampedVlasovField_sub_le (t : ℝ) (z₁ z₂ : PhaseSpace d) :
    ‖clampedVlasovField gradW f T t z₁ - clampedVlasovField gradW f T t z₂‖ ≤
      ((max 1 L : NNReal) : ℝ) * ‖z₁ - z₂‖ := by
  simpa only [dist_eq_norm] using
    (lipschitzWith_clampedVlasovField hL hT hf_mom t).dist_le_mul z₁ z₂

variable
  (hf_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x))

include hL hT hf_mom hf_cont in
/-- Joint continuity of `uncurry (clampedVlasovField gradW f T)`. -/
theorem continuous_uncurry_clampedVlasovField :
    Continuous (uncurry (clampedVlasovField gradW f T)) := by
  refine continuous_iff_continuousAt.mpr fun ⟨t₀, z₀⟩ ↦ ?_
  have hfn : uncurry (clampedVlasovField gradW f T) = fun p : ℝ × PhaseSpace d ↦
      (p.2.2, -convolveFunctionMeasure gradW (spatialMarginal (f (clampedTime T p.1))) p.2.1) := by
    funext ⟨t, z⟩; rw [uncurry_apply_pair, clampedVlasovField_def]
  rw [hfn]
  refine ((continuous_snd.comp continuous_snd).continuousAt).prodMk (ContinuousAt.neg ?_)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, ht_close⟩ := Metric.continuousAt_iff.mp
    (((hf_cont z₀.1).comp (continuous_clampedTime T)).continuousAt (x := t₀))
    (ε / 2) (half_pos hε)
  set δ₂ : ℝ := (ε / 2) / ((L : ℝ) + 1)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun p hp ↦ ?_⟩
  have hp₁ : dist p.1 t₀ < δ₁ := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have hp₂ : dist p.2.1 z₀.1 < δ₂ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hp.trans_le (min_le_right _ _))
  have hmom := hf_mom (clampedTime T p.1) (clampedTime_mem_Icc hT p.1)
  have : IsProbabilityMeasure (spatialMarginal (f (clampedTime T p.1))) :=
    hmom.isProbabilityMeasure_spatialMarginal
  have hlip := (convolveFunctionMeasure_lipschitz_in_x hL
    hmom.integrable_norm_spatialMarginal).dist_le_mul p.2.1 z₀.1
  have hL_bound : (L : ℝ) * dist p.2.1 z₀.1 < ε / 2 := by
    calc (L : ℝ) * dist p.2.1 z₀.1 ≤ (L : ℝ) * δ₂ := mul_le_mul_of_nonneg_left hp₂.le L.coe_nonneg
      _ = (L : ℝ) / ((L : ℝ) + 1) * (ε / 2) := by simp only [δ₂]; ring
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (by linarith)) (half_pos hε)
      _ = ε / 2 := one_mul _
  refine (dist_triangle _
    (convolveFunctionMeasure gradW (spatialMarginal (f (clampedTime T p.1))) z₀.1) _).trans_lt ?_
  exact (add_lt_add (hlip.trans_lt hL_bound) (ht_close hp₁)).trans_eq (add_halves ε)

include hL hT hf_mom hf_cont in
/-- Agreement of `twoParamFlow` with `ODE.nonautFlow` on any compact time window $[a, b]$. -/
theorem twoParamFlow_eq_nonautFlow {a b s t : ℝ}
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (z : PhaseSpace d) :
    twoParamFlow gradW f T s t z =
      ODE.nonautFlow (clampedVlasovField gradW f T) a b s z t := by
  rw [twoParamFlow_def]
  exact ODE.nonautFlowGlobal_eq_nonautFlow hs ht
    (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont).continuousOn
    (fun τ _ ↦ norm_clampedVlasovField_sub_le hL hT hf_mom τ) z

include hL hT hf_mom hf_cont in
/-- **Forward ODE derivative of `twoParamFlow`.** -/
theorem hasDerivAt_twoParamFlow (s t : ℝ) (z : PhaseSpace d) :
    HasDerivAt (fun u ↦ twoParamFlow gradW f T s u z)
      (clampedVlasovField gradW f T t (twoParamFlow gradW f T s t z)) t := by
  simp only [twoParamFlow_def]
  exact ODE.hasDerivAt_nonautFlowGlobal
    (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont)
    (norm_clampedVlasovField_sub_le hL hT hf_mom) s z t

include hL hT hf_mom hf_cont in
/-- Continuity of $t \mapsto \Phi_{s \to t}(z)$ for fixed $s$ and $z$. -/
theorem continuous_twoParamFlow_target (s : ℝ) (z : PhaseSpace d) :
    Continuous (fun t ↦ twoParamFlow gradW f T s t z) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_twoParamFlow hL hT hf_mom hf_cont s t z).continuousAt

include hL hT hf_mom hf_cont in
/-- On $[0, T]$, `twoParamFlow` satisfies the Vlasov characteristic ODE with `vlasovField`. -/
theorem hasDerivWithinAt_twoParamFlow_Icc (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z : PhaseSpace d) :
    HasDerivWithinAt (fun u ↦ twoParamFlow gradW f T s u z)
      (vlasovField gradW (fun τ ↦ spatialMarginal (f τ)) t (twoParamFlow gradW f T s t z))
      (Set.Icc 0 T) t := by
  rw [← clampedVlasovField_eq_vlasovField gradW f ht]
  exact (hasDerivAt_twoParamFlow hL hT hf_mom hf_cont s t z).hasDerivWithinAt

include hL hT hf_mom hf_cont in
/-- Integral equation for `twoParamFlow`:
$\Phi_{s \to t}(z) = z + \int_s^t v(\tau, \Phi_{s \to \tau}(z))\,d\tau$. -/
theorem twoParamFlow_eq_integral (s t : ℝ) (z : PhaseSpace d) :
    twoParamFlow gradW f T s t z =
      z + ∫ τ in s..t, clampedVlasovField gradW f T τ (twoParamFlow gradW f T s τ z) := by
  have hcont : Continuous
      (fun τ ↦ clampedVlasovField gradW f T τ (twoParamFlow gradW f T s τ z)) :=
    (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont).comp
      (continuous_id.prodMk (continuous_twoParamFlow_target hL hT hf_mom hf_cont s z))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_twoParamFlow hL hT hf_mom hf_cont s τ z)
    (hcont.intervalIntegrable s t)
  rw [twoParamFlow_self] at hftc
  exact eq_add_of_sub_eq' hftc.symm

include hL hT hf_mom hf_cont in
/-- **Flow group (cocycle) property:** $\Phi_{u \to t}(\Phi_{s \to u}(z)) = \Phi_{s \to t}(z)$. -/
theorem twoParamFlow_comp (s u t : ℝ) (z : PhaseSpace d) :
    twoParamFlow gradW f T u t (twoParamFlow gradW f T s u z) =
      twoParamFlow gradW f T s t z := by
  rw [twoParamFlow_def (s := u)]
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt
    (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont)
    (norm_clampedVlasovField_sub_le hL hT hf_mom) rfl
    (fun τ ↦ hasDerivAt_twoParamFlow hL hT hf_mom hf_cont s τ z) t).symm

include hL hT hf_mom hf_cont in
/-- **Flow inversion law:** $\Phi_{t \to s}(\Phi_{s \to t}(z)) = z$. -/
theorem twoParamFlow_inv (s t : ℝ) (z : PhaseSpace d) :
    twoParamFlow gradW f T t s (twoParamFlow gradW f T s t z) = z := by
  rw [twoParamFlow_comp hL hT hf_mom hf_cont s t s z, twoParamFlow_self]

include hL hT hf_mom hf_cont in
/-- **Exponential Lipschitz bound in the initial point.** -/
theorem dist_twoParamFlow_le (s t : ℝ) (z₁ z₂ : PhaseSpace d) :
    dist (twoParamFlow gradW f T s t z₁) (twoParamFlow gradW f T s t z₂) ≤
      dist z₁ z₂ * Real.exp (((max 1 L : NNReal) : ℝ) * |t - s|) := by
  have hs : s ∈ Set.Icc (min s t) (max s t) := ⟨min_le_left s t, le_max_left s t⟩
  have ht : t ∈ Set.Icc (min s t) (max s t) := ⟨min_le_right s t, le_max_right s t⟩
  rw [twoParamFlow_eq_nonautFlow hL hT hf_mom hf_cont hs ht z₁,
    twoParamFlow_eq_nonautFlow hL hT hf_mom hf_cont hs ht z₂]
  exact ODE.dist_nonautFlow_self_le hs ht
    (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont).continuousOn
    (fun τ _ ↦ norm_clampedVlasovField_sub_le hL hT hf_mom τ) z₁ z₂

include hL hT hf_mom hf_cont in
/-- Spatial Lipschitz continuity of $z \mapsto \Phi_{s \to t}(z)$. -/
theorem lipschitzWith_twoParamFlow (s t : ℝ) :
    LipschitzWith (Real.exp (((max 1 L : NNReal) : ℝ) * |t - s|)).toNNReal
      (twoParamFlow gradW f T s t) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  exact dist_twoParamFlow_le hL hT hf_mom hf_cont s t z₁ z₂

/-- The time-$s$-to-$t$ flow packaged as a homeomorphism of `PhaseSpace d`. -/
def twoParamFlowHomeomorph (s t : ℝ) : PhaseSpace d ≃ₜ PhaseSpace d where
  toFun := twoParamFlow gradW f T s t
  invFun := twoParamFlow gradW f T t s
  left_inv z := twoParamFlow_inv hL hT hf_mom hf_cont s t z
  right_inv z := twoParamFlow_inv hL hT hf_mom hf_cont t s z
  continuous_toFun := (lipschitzWith_twoParamFlow hL hT hf_mom hf_cont s t).continuous
  continuous_invFun := (lipschitzWith_twoParamFlow hL hT hf_mom hf_cont t s).continuous

/-- Pointwise evaluation of `twoParamFlowHomeomorph`. -/
@[simp]
theorem twoParamFlowHomeomorph_apply (s t : ℝ) (z : PhaseSpace d) :
    twoParamFlowHomeomorph hL hT hf_mom hf_cont s t z = twoParamFlow gradW f T s t z := by
  rfl

/-- Pointwise evaluation of `(twoParamFlowHomeomorph ...).symm`. -/
@[simp]
theorem twoParamFlowHomeomorph_symm_apply (s t : ℝ) (z : PhaseSpace d) :
    (twoParamFlowHomeomorph hL hT hf_mom hf_cont s t).symm z =
      twoParamFlow gradW f T t s z := by
  rfl

include hL hT hf_mom hf_cont in
/-- Joint continuity of `(s, t, z) ↦ twoParamFlow gradW f T s t z`. -/
theorem continuous_twoParamFlow :
    Continuous (fun p : (ℝ × ℝ) × PhaseSpace d ↦ twoParamFlow gradW f T p.1.1 p.1.2 p.2) := by
  set K : ℝ := ((max 1 L : NNReal) : ℝ)
  refine continuous_iff_continuousAt.mpr fun ⟨⟨s₀, t₀⟩, z₀⟩ ↦ ?_
  have hcont_t := continuous_twoParamFlow_target hL hT hf_mom hf_cont s₀ z₀
  let B : (ℝ × ℝ) × PhaseSpace d → ℝ := fun p ↦
    dist (twoParamFlow gradW f T s₀ t₀ z₀) (twoParamFlow gradW f T s₀ p.1.2 z₀) +
      dist (twoParamFlow gradW f T s₀ p.1.1 z₀) p.2 * Real.exp (K * |p.1.2 - p.1.1|)
  have hB_cont : Continuous B := by
    have h1 : Continuous (fun p : (ℝ × ℝ) × PhaseSpace d ↦
        twoParamFlow gradW f T s₀ p.1.2 z₀) := hcont_t.comp continuous_fst.snd
    have h2 : Continuous (fun p : (ℝ × ℝ) × PhaseSpace d ↦
        twoParamFlow gradW f T s₀ p.1.1 z₀) := hcont_t.comp continuous_fst.fst
    have h3 : Continuous (fun p : (ℝ × ℝ) × PhaseSpace d ↦ Real.exp (K * |p.1.2 - p.1.1|)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_abs.comp (continuous_fst.snd.sub continuous_fst.fst)))
    exact (continuous_const.dist h1).add ((h2.dist continuous_snd).mul h3)
  have hB0 : B ((s₀, t₀), z₀) = 0 := by
    change dist (twoParamFlow gradW f T s₀ t₀ z₀) (twoParamFlow gradW f T s₀ t₀ z₀) +
      dist (twoParamFlow gradW f T s₀ s₀ z₀) z₀ * Real.exp (K * |t₀ - s₀|) = 0
    rw [twoParamFlow_self, dist_self, dist_self, zero_mul, add_zero]
  have hbound : Tendsto B (𝓝 ((s₀, t₀), z₀)) (𝓝 0) := by
    rw [← hB0]; exact (hB_cont.continuousAt (x := ((s₀, t₀), z₀))).tendsto
  refine tendsto_const_nhds.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) hbound)
  calc dist (twoParamFlow gradW f T s₀ t₀ z₀) (twoParamFlow gradW f T p.1.1 p.1.2 p.2)
      ≤ dist (twoParamFlow gradW f T s₀ t₀ z₀) (twoParamFlow gradW f T s₀ p.1.2 z₀) +
        dist (twoParamFlow gradW f T s₀ p.1.2 z₀) (twoParamFlow gradW f T p.1.1 p.1.2 p.2) :=
        dist_triangle _ _ _
    _ = dist (twoParamFlow gradW f T s₀ t₀ z₀) (twoParamFlow gradW f T s₀ p.1.2 z₀) +
        dist (twoParamFlow gradW f T p.1.1 p.1.2 (twoParamFlow gradW f T s₀ p.1.1 z₀))
          (twoParamFlow gradW f T p.1.1 p.1.2 p.2) := by
        rw [twoParamFlow_comp hL hT hf_mom hf_cont s₀ p.1.1 p.1.2 z₀]
    _ ≤ B p := add_le_add le_rfl (dist_twoParamFlow_le hL hT hf_mom hf_cont p.1.1 p.1.2 _ _)

end FlowProperties

/-- **Short-window characteristic excursion bound on $[0, T]$.** -/
theorem norm_twoParamFlow_le_of_localSmallness {d : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (L : NNReal) (hL : LipschitzWith L gradW)
    (f : ℝ → Measure (PhaseSpace d)) {T : ℝ} (hT : 0 < T)
    (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
    (hf_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x))
    (M_ρ : ℝ) (hM_ρ_nn : 0 ≤ M_ρ)
    (hM_ρ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ y, ‖y‖ ∂(spatialMarginal (f t)) ≤ M_ρ)
    (hTL_PL : LocalSmallness_PL_buffer L T)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) (w : PhaseSpace d) :
    ‖twoParamFlow gradW f T t s w‖ ≤
      ((‖w.1‖ + T * ‖w.2‖ + (L : ℝ) * T ^ 2 * M_ρ) / (1 - (L : ℝ) * T ^ 2)) +
      (‖w.2‖ + T * (L : ℝ) *
        (((‖w.1‖ + T * ‖w.2‖ + (L : ℝ) * T ^ 2 * M_ρ) / (1 - (L : ℝ) * T ^ 2)) + M_ρ)) := by
  have h1_sub_pos : 0 < 1 - (L : ℝ) * T ^ 2 := sub_pos.mpr hTL_PL
  have hgradW0 : gradW 0 = 0 := by rw [hgradW 0, AssW.gradient_zero W]
  let γ : ℝ → PhaseSpace d := fun τ ↦ twoParamFlow gradW f T t τ w
  have hγ_cont : Continuous γ := continuous_twoParamFlow_target hL hT.le hf_mom hf_cont t w
  have hγ_t : γ t = w := twoParamFlow_self gradW f T t w
  have hderiv_X (τ : ℝ) : HasDerivAt (fun r ↦ (γ r).1) (γ τ).2 τ :=
    (ContinuousLinearMap.fst ℝ (PhysSpace d) (PhysSpace d)).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_twoParamFlow hL hT.le hf_mom hf_cont t τ w)
  have hderiv_V (τ : ℝ) :
      HasDerivAt (fun r ↦ (γ r).2) (clampedVlasovField gradW f T τ (γ τ)).2 τ :=
    (ContinuousLinearMap.snd ℝ (PhysSpace d) (PhysSpace d)).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_twoParamFlow hL hT.le hf_mom hf_cont t τ w)
  obtain ⟨τ₀, hτ₀_mem, hτ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
      (continuous_norm.comp (continuous_fst.comp hγ_cont)).continuousOn
  set R_X : ℝ := ‖(γ τ₀).1‖
  have hR_X_nn : 0 ≤ R_X := norm_nonneg _
  have hX_le (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) : ‖(γ τ).1‖ ≤ R_X := hτ₀_max hτ
  have hforce_le (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) :
      ‖(clampedVlasovField gradW f T τ (γ τ)).2‖ ≤ (L : ℝ) * R_X + (L : ℝ) * M_ρ := by
    have hmom := hf_mom τ hτ
    have : IsProbabilityMeasure (spatialMarginal (f τ)) := hmom.isProbabilityMeasure_spatialMarginal
    rw [clampedVlasovField_snd, clampedTime_eq_self hτ, norm_neg]
    exact (norm_convolveFunctionMeasure_le hL hgradW0 hmom.integrable_norm_spatialMarginal
      (γ τ).1).trans (add_le_add (mul_le_mul_of_nonneg_left (hX_le τ hτ) L.coe_nonneg)
        (mul_le_mul_of_nonneg_left (hM_ρ τ hτ) L.coe_nonneg))
  have hV_le (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
      ‖(γ r).2‖ ≤ ‖w.2‖ + T * ((L : ℝ) * R_X + (L : ℝ) * M_ρ) := by
    have hcomp_cont : Continuous (fun τ ↦ (clampedVlasovField gradW f T τ (γ τ)).2) :=
      continuous_snd.comp
        ((continuous_uncurry_clampedVlasovField hL hT.le hf_mom hf_cont).comp
          (continuous_id.prodMk hγ_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv_V τ) (hcomp_cont.intervalIntegrable t r)
    rw [hγ_t] at hftc
    have hint_le : ‖∫ τ in t..r, (clampedVlasovField gradW f T τ (γ τ)).2‖ ≤
        ((L : ℝ) * R_X + (L : ℝ) * M_ρ) * |r - t| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
        hforce_le τ (uIcc_subset_Icc ht hr (uIoc_subset_uIcc hτ))
    have hrt : |r - t| ≤ T := abs_le.mpr ⟨by linarith [hr.1, ht.2], by linarith [hr.2, ht.1]⟩
    have hmul_le : ((L : ℝ) * R_X + (L : ℝ) * M_ρ) * |r - t| ≤
        ((L : ℝ) * R_X + (L : ℝ) * M_ρ) * T :=
      mul_le_mul_of_nonneg_left hrt (by positivity)
    rw [eq_add_of_sub_eq' hftc.symm]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl (hint_le.trans hmul_le)).trans_eq (by ring))
  have hX_step (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) :
      ‖(γ τ).1‖ ≤ ‖w.1‖ + T * (‖w.2‖ + T * ((L : ℝ) * R_X + (L : ℝ) * M_ρ)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hderiv_X r) ((continuous_snd.comp hγ_cont).intervalIntegrable t τ)
    rw [hγ_t] at hftc
    have hint_le : ‖∫ r in t..τ, (γ r).2‖ ≤
        (‖w.2‖ + T * ((L : ℝ) * R_X + (L : ℝ) * M_ρ)) * |τ - t| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
        hV_le r (uIcc_subset_Icc ht hτ (uIoc_subset_uIcc hr))
    have hτt : |τ - t| ≤ T := abs_le.mpr ⟨by linarith [hτ.1, ht.2], by linarith [hτ.2, ht.1]⟩
    have hmul_le : (‖w.2‖ + T * ((L : ℝ) * R_X + (L : ℝ) * M_ρ)) * |τ - t| ≤
        (‖w.2‖ + T * ((L : ℝ) * R_X + (L : ℝ) * M_ρ)) * T :=
      mul_le_mul_of_nonneg_left hτt (by positivity)
    rw [eq_add_of_sub_eq' hftc.symm]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl (hint_le.trans hmul_le)).trans_eq (by ring))
  have hR_X_bound :
      R_X ≤ (‖w.1‖ + T * ‖w.2‖ + (L : ℝ) * T ^ 2 * M_ρ) / (1 - (L : ℝ) * T ^ 2) := by
    have h0 := hX_step τ₀ hτ₀_mem
    rw [le_div_iff₀ h1_sub_pos]; nlinarith
  have hs_X : ‖(γ s).1‖ ≤
      (‖w.1‖ + T * ‖w.2‖ + (L : ℝ) * T ^ 2 * M_ρ) / (1 - (L : ℝ) * T ^ 2) :=
    (hX_le s hs).trans hR_X_bound
  have hs_V : ‖(γ s).2‖ ≤
      ‖w.2‖ + T * (L : ℝ) *
        (((‖w.1‖ + T * ‖w.2‖ + (L : ℝ) * T ^ 2 * M_ρ) / (1 - (L : ℝ) * T ^ 2)) + M_ρ) := by
    calc ‖(γ s).2‖ ≤ ‖w.2‖ + T * ((L : ℝ) * R_X + (L : ℝ) * M_ρ) := hV_le s hs
      _ ≤ ‖w.2‖ + T * ((L : ℝ) *
            ((‖w.1‖ + T * ‖w.2‖ + (L : ℝ) * T ^ 2 * M_ρ) / (1 - (L : ℝ) * T ^ 2)) +
            (L : ℝ) * M_ρ) := by gcongr
      _ = _ := by ring
  calc ‖twoParamFlow gradW f T t s w‖ = max ‖(γ s).1‖ ‖(γ s).2‖ := Prod.norm_def (γ s)
    _ ≤ ‖(γ s).1‖ + ‖(γ s).2‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    _ ≤ _ := add_le_add hs_X hs_V

end Papers.arxiv_2607_08986

end
