module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00091.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Empirical Riesz–Markov–Kakutani Measures Along Conservative Polynomial Flows

This module develops continuous-time trajectory averages (`funTimeAvg`, `sublevelTimeAvg'`),
uniform density extension on $C(K, \mathbb{R})$ (`exists_tendsto_extDomainMap_of_dense`),
and Riesz–Markov–Kakutani empirical limit measures (`empMeasure`) invariant under the flow
(`measurePreserving_empMeasure`), together with polynomial smoothness helpers for
$Q(x) = \det M(x)$.

## Source correspondence

Supports `EmpiricalMeasure.lean` and `SingularAndErgodic.lean` for `main_34_.tex`, Proposition 8,
Eq. (14) (lines 445–452).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2607_00091

section EmpiricalRieszMeasure

variable {n : ℕ}

lemma contDiff_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ x i) :=
      contDiff_pi.mp contDiff_id i
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

lemma continuous_observabilityDet' (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x) :
    Continuous (observabilityDet sys.polyField) := by
  have heq : observabilityDet sys.polyField = fun y ↦ MvPolynomial.eval y Qpoly :=
    funext fun y ↦ (hQ y).symm
  rw [heq]
  exact (contDiff_mvPolynomial_eval Qpoly).continuous

lemma measurableSet_singularSublevel' (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (δ : ℝ) :
    MeasurableSet (singularSublevel sys.polyField sys.domain δ) :=
  sys.isCompact_domain.measurableSet.inter
    ((continuous_observabilityDet' sys Qpoly hQ).norm.measurable measurableSet_Iio)

/-- Finite-horizon time average $\frac{1}{T}\int_0^T g(\Phi^t x)\,\mathrm{d}t$ along the flow of
`sys`. -/
noncomputable def funTimeAvg (sys : ConservativePolyODESystem n)
    (g : (Fin n → ℝ) → ℝ) (T : ℝ) (x : Fin n → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, g (sys.flow t x)

lemma funTimeAvg_eq (sys : ConservativePolyODESystem n)
    (g : (Fin n → ℝ) → ℝ) (T : ℝ) (x : Fin n → ℝ) :
    funTimeAvg sys g T x = T⁻¹ * ∫ t in (0 : ℝ)..T, g (sys.flow t x) := by rfl

/-- Finite-horizon time average of the indicator of the singular sublevel set $W_r = \{y \in K :
|Q(y)| < r\}$ along the flow of `sys`. -/
noncomputable def sublevelTimeAvg' (sys : ConservativePolyODESystem n) (r T : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  funTimeAvg sys
    ((singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ))) T x

lemma sublevelTimeAvg'_eq (sys : ConservativePolyODESystem n) (r T : ℝ) (x : Fin n → ℝ) :
    sublevelTimeAvg' sys r T x =
      T⁻¹ * ∫ t in (0 : ℝ)..T,
        (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ))
          (sys.flow t x) := by rfl

lemma sublevelTimeAvg'_eq_funTimeAvg (sys : ConservativePolyODESystem n) (r T : ℝ)
    (x : Fin n → ℝ) :
    sublevelTimeAvg' sys r T x =
      funTimeAvg sys
        ((singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ))) T x := by rfl

lemma intervalIntegrable_fun_flow (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    (a b : ℝ) (x : Fin n → ℝ) :
    IntervalIntegrable (fun t ↦ g (sys.flow t x)) volume a b := by
  have hg_comp : Measurable (fun t : ℝ ↦ g (sys.flow t x)) :=
    hg.comp (sys.continuous_flow.measurable.comp (measurable_id.prodMk measurable_const))
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
    hg_comp.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ ?_
  simpa only [Real.norm_eq_abs] using hbdd (sys.flow t x)

lemma abs_funTimeAvg_le (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    |funTimeAvg sys g T x| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd x)
  rw [funTimeAvg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT.le)]
  have hint :
      |∫ t in (0 : ℝ)..T, g (sys.flow t x)| ≤ ∫ _t in (0 : ℝ)..T, M := by
    calc
      |∫ t in (0 : ℝ)..T, g (sys.flow t x)|
        ≤ ∫ t in (0 : ℝ)..T, ‖g (sys.flow t x)‖ := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ g (sys.flow t x)) hT.le
      _ ≤ ∫ _t in (0 : ℝ)..T, M :=
          intervalIntegral.integral_mono_on hT.le
            (intervalIntegrable_fun_flow sys hg hbdd 0 T x).norm intervalIntegrable_const
            fun t _ ↦ by simpa only [Real.norm_eq_abs] using hbdd (sys.flow t x)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  calc
    T⁻¹ * |∫ t in (0 : ℝ)..T, g (sys.flow t x)|
      ≤ T⁻¹ * (T * M) := by gcongr
    _ = M := by field_simp [hT.ne']

private lemma abs_funTimeAvg_sub_floor_le (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    {T : ℝ} (hT : 1 ≤ T) (x : Fin n → ℝ) :
    |funTimeAvg sys g T x - funTimeAvg sys g (⌊T⌋₊ : ℝ) x| ≤ 2 * M / T := by
  set N : ℝ := (⌊T⌋₊ : ℝ)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd x)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.floor_pos.mpr hT)
  have hNT : N ≤ T := Nat.floor_le hT_pos.le
  have hTN1 : T - N ≤ 1 := by linarith [Nat.lt_floor_add_one T]
  let φ : ℝ → ℝ := fun t ↦ g (sys.flow t x)
  have hsplit :
      (∫ t in (0 : ℝ)..T, φ t) = (∫ t in (0 : ℝ)..N, φ t) + ∫ t in N..T, φ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_fun_flow sys hg hbdd 0 N x)
      (intervalIntegrable_fun_flow sys hg hbdd N T x)).symm
  have hrem : |∫ t in N..T, φ t| ≤ M := by
    calc
      |∫ t in N..T, φ t|
        ≤ ∫ t in N..T, ‖φ t‖ := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := φ) hNT
      _ ≤ ∫ _t in N..T, M :=
          intervalIntegral.integral_mono_on hNT
            (intervalIntegrable_fun_flow sys hg hbdd N T x).norm intervalIntegrable_const
            fun t _ ↦ by simpa only [Real.norm_eq_abs] using hbdd (sys.flow t x)
      _ = (T - N) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 1 * M := by gcongr
      _ = M := one_mul M
  have hmain_le : |∫ t in (0 : ℝ)..N, φ t| ≤ N * M := by
    calc
      |∫ t in (0 : ℝ)..N, φ t|
        ≤ ∫ t in (0 : ℝ)..N, ‖φ t‖ := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := φ) hN_pos.le
      _ ≤ ∫ _t in (0 : ℝ)..N, M :=
          intervalIntegral.integral_mono_on hN_pos.le
            (intervalIntegrable_fun_flow sys hg hbdd 0 N x).norm intervalIntegrable_const
            fun t _ ↦ by simpa only [Real.norm_eq_abs] using hbdd (sys.flow t x)
      _ = N * M := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hdiff_eq : funTimeAvg sys g T x - funTimeAvg sys g N x =
      (T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, φ t) + T⁻¹ * (∫ t in N..T, φ t) := by
    simp only [funTimeAvg, φ]
    rw [hsplit]
    ring
  rw [hdiff_eq]
  have hterm1 : |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, φ t)| ≤ M / T := by
    rw [abs_mul]
    have hinv_diff : |T⁻¹ - N⁻¹| = (T - N) / (T * N) := by
      have hle_inv : T⁻¹ ≤ N⁻¹ := inv_anti₀ hN_pos hNT
      rw [abs_of_nonpos (sub_nonpos.mpr hle_inv)]
      field_simp [hT_pos.ne', hN_pos.ne']
      ring
    rw [hinv_diff]
    calc
      (T - N) / (T * N) * |∫ t in (0 : ℝ)..N, φ t|
        ≤ 1 / (T * N) * (N * M) := by gcongr
      _ = M / T := by field_simp [hT_pos.ne', hN_pos.ne']
  have hterm2 : |T⁻¹ * (∫ t in N..T, φ t)| ≤ M / T := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le), inv_eq_one_div]
    calc
      1 / T * |∫ t in N..T, φ t| ≤ 1 / T * M := by gcongr
      _ = M / T := by ring
  calc
    |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, φ t) + T⁻¹ * (∫ t in N..T, φ t)|
      ≤ |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, φ t)| + |T⁻¹ * (∫ t in N..T, φ t)| :=
        abs_add_le _ _
    _ ≤ M / T + M / T := add_le_add hterm1 hterm2
    _ = 2 * M / T := by ring

private lemma tendsto_funTimeAvg_iff_nat (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    (x : Fin n → ℝ) (b : ℝ) :
    Tendsto (fun T : ℝ ↦ funTimeAvg sys g T x) atTop (𝓝 b) ↔
      Tendsto (fun m : ℕ ↦ funTimeAvg sys g ((m + 1 : ℕ) : ℝ) x) atTop (𝓝 b) := by
  constructor
  · exact fun h ↦ h.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  · intro h
    have hfloor :
        Tendsto (fun T : ℝ ↦ funTimeAvg sys g (⌊T⌋₊ : ℝ) x) atTop (𝓝 b) := by
      have hsub :
          (fun T : ℝ ↦ funTimeAvg sys g (⌊T⌋₊ : ℝ) x) =ᶠ[atTop]
            (fun T : ℝ ↦ funTimeAvg sys g (((⌊T⌋₊ - 1) + 1 : ℕ) : ℝ) x) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hpos : 1 ≤ ⌊T⌋₊ := Nat.floor_pos.mpr hT
        simp [Nat.sub_add_cancel hpos]
      rw [tendsto_congr' hsub]
      exact h.comp ((tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop)
    have hdiff :
        Tendsto (fun T : ℝ ↦ funTimeAvg sys g T x - funTimeAvg sys g (⌊T⌋₊ : ℝ) x)
          atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        ((eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦
          abs_funTimeAvg_sub_floor_le sys hg hbdd hT x)
        (tendsto_const_nhds.div_atTop tendsto_id)
    simpa only [_root_.sub_add_cancel, zero_add] using hdiff.add hfloor

private lemma limsup_le_limsup_of_tendsto_sub_zero {α : Type*} {l : Filter α} [NeBot l]
    {u v : α → ℝ} {M : ℝ} (hu_bdd : ∀ᶠ a in l, |u a| ≤ M)
    (hv_bdd : ∀ᶠ a in l, |v a| ≤ M)
    (hdiff : Tendsto (fun a ↦ u a - v a) l (𝓝 0)) :
    Filter.limsup u l ≤ Filter.limsup v l := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have huv : ∀ᶠ a in l, u a ≤ v a + ε := by
    filter_upwards [Metric.tendsto_nhds.mp hdiff ε hε] with a ha
    rw [Real.dist_eq, sub_zero] at ha
    linarith [(abs_lt.mp ha).2]
  have hne_v : {b : ℝ | ∀ᶠ a in l, v a ≤ b}.Nonempty :=
    ⟨M, hv_bdd.mono fun _ ha ↦ (abs_le.mp ha).2⟩
  rw [Filter.limsup_eq, Filter.limsup_eq, ← sub_le_iff_le_add]
  refine le_csInf hne_v fun b hb ↦ ?_
  rw [sub_le_iff_le_add]
  refine csInf_le ⟨-M, fun c hc ↦ ?_⟩ ?_
  · obtain ⟨a, ha1, ha2⟩ := (hu_bdd.and hc).exists
    linarith [(abs_le.mp ha1).1]
  · filter_upwards [huv, hb] with a ha1 ha2
    linarith

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    [NeBot l₁] {u : β → ℝ} {g : α → β} {M : ℝ}
    (hu_bdd : ∀ᶠ y in l₂, |u y| ≤ M) (hg : Tendsto g l₁ l₂) :
    Filter.limsup (u ∘ g) l₁ ≤ Filter.limsup u l₂ := by
  have hne_u : {b : ℝ | ∀ᶠ y in l₂, u y ≤ b}.Nonempty :=
    ⟨M, hu_bdd.mono fun _ hy ↦ (abs_le.mp hy).2⟩
  have hbd_ug : BddBelow {b : ℝ | ∀ᶠ x in l₁, (u ∘ g) x ≤ b} := by
    refine ⟨-M, fun b hb ↦ ?_⟩
    obtain ⟨x, hx1, hx2⟩ := ((hg.eventually hu_bdd).and hb).exists
    dsimp only [Function.comp_apply] at hx2
    linarith [(abs_le.mp hx1).1]
  rw [Filter.limsup_eq, Filter.limsup_eq]
  refine le_csInf hne_u fun b hb ↦ ?_
  exact csInf_le hbd_ug (hg.eventually hb)

lemma limsup_funTimeAvg_eq_nat (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    (x : Fin n → ℝ) :
    Filter.limsup (fun T : ℝ ↦ funTimeAvg sys g T x) atTop =
      Filter.limsup (fun m : ℕ ↦ funTimeAvg sys g ((m + 1 : ℕ) : ℝ) x) atTop := by
  let u : ℝ → ℝ := fun T ↦ funTimeAvg sys g T x
  let v : ℝ → ℝ := fun T ↦ funTimeAvg sys g (⌊T⌋₊ : ℝ) x
  have hu_bdd : ∀ᶠ T : ℝ in atTop, |u T| ≤ M :=
    (eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦
      abs_funTimeAvg_le sys hg hbdd (by linarith) x
  have hv_bdd : ∀ᶠ T : ℝ in atTop, |v T| ≤ M :=
    (eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦ by
      have hN : (1 : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hT
      exact abs_funTimeAvg_le sys hg hbdd (by linarith) x
  have hdiff : Tendsto (fun T : ℝ ↦ u T - v T) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      ((eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦
        abs_funTimeAvg_sub_floor_le sys hg hbdd hT x) ?_
    exact tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Filter.limsup u atTop ≤ Filter.limsup v atTop :=
    limsup_le_limsup_of_tendsto_sub_zero hu_bdd hv_bdd hdiff
  have hnat_ge :
      Filter.limsup (fun m : ℕ ↦ funTimeAvg sys g ((m + 1 : ℕ) : ℝ) x) atTop ≤
        Filter.limsup u atTop :=
    limsup_comp_le_of_tendsto hu_bdd
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hnat_le :
      Filter.limsup v atTop ≤
        Filter.limsup (fun m : ℕ ↦ funTimeAvg sys g ((m + 1 : ℕ) : ℝ) x) atTop := by
    have hsub :
        (fun T : ℝ ↦ v T) =ᶠ[atTop]
          (fun T : ℝ ↦ funTimeAvg sys g (((⌊T⌋₊ - 1) + 1 : ℕ) : ℝ) x) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hpos : 1 ≤ ⌊T⌋₊ := Nat.floor_pos.mpr hT
      simp [v, Nat.sub_add_cancel hpos]
    rw [Filter.limsup_congr hsub]
    have hnat_bdd : ∀ᶠ m : ℕ in atTop, |funTimeAvg sys g ((m + 1 : ℕ) : ℝ) x| ≤ M :=
      Eventually.of_forall fun m ↦ abs_funTimeAvg_le sys hg hbdd (by positivity) x
    exact limsup_comp_le_of_tendsto hnat_bdd
      ((tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop)
  exact le_antisymm (h1.trans hnat_le) hnat_ge

lemma measurable_funTimeAvg_nat (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) (m : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ funTimeAvg sys g ((m + 1 : ℕ) : ℝ) x) := by
  set N : ℝ := ((m + 1 : ℕ) : ℝ)
  have heq : (fun x : Fin n → ℝ ↦ funTimeAvg sys g N x) =
      fun x : Fin n → ℝ ↦ N⁻¹ • ∫ t in Ioc (0 : ℝ) N, g (sys.flow t x) := by
    ext x
    change N⁻¹ * ∫ t in (0 : ℝ)..N, g (sys.flow t x) =
      N⁻¹ • ∫ t in Ioc (0 : ℝ) N, g (sys.flow t x)
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _), smul_eq_mul]
  rw [heq]
  have hjoint :
      StronglyMeasurable (Function.uncurry fun t (x : Fin n → ℝ) ↦ g (sys.flow t x)) :=
    hg.stronglyMeasurable.comp_measurable sys.continuous_flow.measurable
  exact ((hjoint.integral_prod_left
    (μ := volume.restrict (Ioc (0 : ℝ) N))).const_smul N⁻¹).measurable

lemma measurableSet_exists_tendsto_funTimeAvg (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M) :
    MeasurableSet
      {x : Fin n → ℝ |
        ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys g T x) atTop (𝓝 b)} := by
  let u : ℕ → (Fin n → ℝ) → ℝ := fun m x ↦ funTimeAvg sys g ((m + 1 : ℕ) : ℝ) x
  have heq :
      {x : Fin n → ℝ |
          ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys g T x) atTop (𝓝 b)} =
        ⋂ m : ℕ, ⋃ K : ℕ, ⋂ i : ℕ, ⋂ (_ : K ≤ i), ⋂ j : ℕ, ⋂ (_ : K ≤ j),
          {x : Fin n → ℝ | |u i x - u j x| < 1 / ((m : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩ m
      have hc : CauchySeq (fun k ↦ u k x) :=
        ((tendsto_funTimeAvg_iff_nat sys hg hbdd x b).mp hb).cauchySeq
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨K, fun i hi j hj ↦ by simpa [Real.dist_eq] using hK i hi j hj⟩
    · intro h
      have hc : CauchySeq (fun k ↦ u k x) := by
        refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨K, hK⟩ := h m
        exact ⟨K, fun i hi j hj ↦ by
          simpa [Real.dist_eq] using (hK i hi j hj).trans hm⟩
      obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨b, (tendsto_funTimeAvg_iff_nat sys hg hbdd x b).mpr hb⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        ((measurable_funTimeAvg_nat sys hg i).sub
          (measurable_funTimeAvg_nat sys hg j)).norm measurableSet_Iio

private lemma funTimeAvg_flow_sub_tendsto_zero (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    (t : ℝ) (x : Fin n → ℝ) :
    Tendsto (fun T : ℝ ↦
      funTimeAvg sys g T (sys.flow t x) - funTimeAvg sys g (T + t) x) atTop (𝓝 0) := by
  let φ : ℝ → ℝ := fun u ↦ g (sys.flow u x)
  let C : ℝ := ∫ u in (0 : ℝ)..t, φ u
  have hshift_eq :
      (fun T : ℝ ↦ funTimeAvg sys g T (sys.flow t x)) =ᶠ[atTop]
        (fun T : ℝ ↦ ((T + t) / T) * funTimeAvg sys g (T + t) x - T⁻¹ * C) := by
    filter_upwards [eventually_gt_atTop (max 0 (-t) + 1)] with T hT
    have hT_pos : 0 < T := by linarith [le_max_left (0 : ℝ) (-t)]
    have hTt_pos : 0 < T + t := by linarith [le_max_right (0 : ℝ) (-t)]
    have hcomp : (∫ s in (0 : ℝ)..T, φ (t + s)) = ∫ u in t..(t + T), φ u := by
      simpa only [add_zero] using
        intervalIntegral.integral_comp_add_left φ t (a := 0) (b := T)
    have hadj : (∫ u in (0 : ℝ)..t, φ u) + (∫ u in t..(t + T), φ u) =
        ∫ u in (0 : ℝ)..(T + t), φ u := by
      rw [add_comm t T]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_fun_flow sys hg hbdd 0 t x)
        (intervalIntegrable_fun_flow sys hg hbdd t (T + t) x)
    have hint_flow :
        (∫ s in (0 : ℝ)..T, g (sys.flow s (sys.flow t x))) =
          (∫ u in (0 : ℝ)..(T + t), φ u) - C := by
      have hflow_eq : (fun s ↦ g (sys.flow s (sys.flow t x))) = fun s ↦ φ (t + s) :=
        funext fun s ↦ by simp only [φ, sys.flow_add t s x]
      rw [hflow_eq, hcomp]
      linarith [hadj]
    simp only [funTimeAvg, φ, C] at hint_flow ⊢
    rw [hint_flow]
    field_simp [hT_pos.ne', hTt_pos.ne']
  have hrewrite :
      (fun T : ℝ ↦
          funTimeAvg sys g T (sys.flow t x) - funTimeAvg sys g (T + t) x) =ᶠ[atTop]
        (fun T : ℝ ↦ (t / T) * funTimeAvg sys g (T + t) x - T⁻¹ * C) := by
    filter_upwards [hshift_eq, eventually_gt_atTop (0 : ℝ)] with T hT hTpos
    rw [hT]
    field_simp [hTpos.ne']
    ring
  rw [tendsto_congr' hrewrite]
  have hu₂_bdd : ∀ᶠ T : ℝ in atTop, |funTimeAvg sys g (T + t) x| ≤ M :=
    (eventually_gt_atTop (-t)).mono fun T hT ↦
      abs_funTimeAvg_le sys hg hbdd (by linarith) x
  have htT_abs : Tendsto (fun T : ℝ ↦ |t / T| * M) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun T : ℝ ↦ t / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hnorm : Tendsto (fun T : ℝ ↦ |t / T|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, abs_zero] using hdiv.norm
    simpa only [zero_mul] using hnorm.mul_const M
  have hprod :
      Tendsto (fun T : ℝ ↦ (t / T) * funTimeAvg sys g (T + t) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (hu₂_bdd.mono fun T hT ↦ ?_) htT_abs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  have hrem : Tendsto (fun T : ℝ ↦ T⁻¹ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x := C))
  simpa only [sub_zero] using hprod.sub hrem

lemma tendsto_funTimeAvg_flow_of_tendsto (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    (t : ℝ) {x : Fin n → ℝ} {b : ℝ}
    (hb : Tendsto (fun T : ℝ ↦ funTimeAvg sys g T x) atTop (𝓝 b)) :
    Tendsto (fun T : ℝ ↦ funTimeAvg sys g T (sys.flow t x)) atTop (𝓝 b) := by
  have hshift : Tendsto (fun T : ℝ ↦ funTimeAvg sys g (T + t) x) atTop (𝓝 b) :=
    hb.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  simpa only [_root_.sub_add_cancel, zero_add] using
    (funTimeAvg_flow_sub_tendsto_zero sys hg hbdd t x).add hshift

lemma exists_tendsto_funTimeAvg_flow (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    (t : ℝ) (x : Fin n → ℝ) :
    (∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys g T (sys.flow t x)) atTop (𝓝 b)) ↔
      (∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys g T x) atTop (𝓝 b)) := by
  constructor
  · rintro ⟨b, hb⟩
    have hshift : Tendsto (fun T : ℝ ↦ funTimeAvg sys g (T + t) x) atTop (𝓝 b) := by
      simpa only [_root_.sub_sub_cancel, sub_zero] using
        hb.sub (funTimeAvg_flow_sub_tendsto_zero sys hg hbdd t x)
    refine ⟨b, ?_⟩
    have hcomp : (fun T : ℝ ↦ funTimeAvg sys g T x) =
        fun T : ℝ ↦ funTimeAvg sys g ((T - t) + t) x :=
      funext fun T ↦ by simp
    rw [hcomp]
    exact hshift.comp (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
  · rintro ⟨b, hb⟩
    exact ⟨b, tendsto_funTimeAvg_flow_of_tendsto sys hg hbdd t hb⟩

lemma limsup_funTimeAvg_flow (sys : ConservativePolyODESystem n)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ y, |g y| ≤ M)
    (t : ℝ) (x : Fin n → ℝ) :
    Filter.limsup (fun T : ℝ ↦ funTimeAvg sys g T (sys.flow t x)) atTop =
      Filter.limsup (fun T : ℝ ↦ funTimeAvg sys g T x) atTop := by
  let u₁ : ℝ → ℝ := fun T ↦ funTimeAvg sys g T (sys.flow t x)
  let u₂ : ℝ → ℝ := fun T ↦ funTimeAvg sys g (T + t) x
  have hu₁_bdd : ∀ᶠ T : ℝ in atTop, |u₁ T| ≤ M :=
    (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ abs_funTimeAvg_le sys hg hbdd hT _
  have hu₂_bdd : ∀ᶠ T : ℝ in atTop, |u₂ T| ≤ M :=
    (eventually_gt_atTop (-t)).mono fun T hT ↦
      abs_funTimeAvg_le sys hg hbdd (by linarith) x
  have hu_bdd : ∀ᶠ T : ℝ in atTop, |funTimeAvg sys g T x| ≤ M :=
    (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ abs_funTimeAvg_le sys hg hbdd hT x
  have hdiff := funTimeAvg_flow_sub_tendsto_zero sys hg hbdd t x
  have hlim_eq : Filter.limsup u₁ atTop = Filter.limsup u₂ atTop :=
    le_antisymm (limsup_le_limsup_of_tendsto_sub_zero hu₁_bdd hu₂_bdd hdiff)
      (limsup_le_limsup_of_tendsto_sub_zero hu₂_bdd hu₁_bdd
        (by simpa only [neg_sub, neg_zero] using hdiff.neg))
  have hshift_top :
      Filter.limsup u₂ atTop =
        Filter.limsup (fun T : ℝ ↦ funTimeAvg sys g T x) atTop := by
    have h1 :
        Filter.limsup u₂ atTop ≤
          Filter.limsup (fun T : ℝ ↦ funTimeAvg sys g T x) atTop :=
      limsup_comp_le_of_tendsto hu_bdd (tendsto_atTop_add_const_right atTop t tendsto_id)
    have h2 :
        Filter.limsup (fun T : ℝ ↦ funTimeAvg sys g T x) atTop ≤
          Filter.limsup u₂ atTop := by
      have hcomp : (fun T : ℝ ↦ funTimeAvg sys g T x) = fun T : ℝ ↦ u₂ (T - t) :=
        funext fun T ↦ by simp [u₂]
      rw [hcomp]
      exact limsup_comp_le_of_tendsto hu₂_bdd
        (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
    exact le_antisymm h1 h2
  exact hlim_eq.trans hshift_top

lemma sublevelTimeAvg'_nonneg (sys : ConservativePolyODESystem n) (r : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (x : Fin n → ℝ) :
    0 ≤ sublevelTimeAvg' sys r T x := by
  rw [sublevelTimeAvg'_eq sys r T x]
  refine mul_nonneg (inv_nonneg.mpr hT) ?_
  exact intervalIntegral.integral_nonneg hT fun t _ ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) _

lemma sublevelTimeAvg'_le_one (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (r : ℝ) {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    sublevelTimeAvg' sys r T x ≤ 1 := by
  let ind := (singularSublevel sys.polyField sys.domain r).indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))
  have hg : Measurable ind :=
    measurable_const.indicator (measurableSet_singularSublevel' sys Qpoly hQ r)
  have hbdd : ∀ y : Fin n → ℝ, |ind y| ≤ (1 : ℝ) := fun y ↦ by
    rw [abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  exact (le_abs_self _).trans (abs_funTimeAvg_le sys hg hbdd hT x)

lemma sublevelTimeAvg'_mono (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    {r₁ r₂ T : ℝ} (hT : 0 ≤ T) (hr : r₁ ≤ r₂) (x : Fin n → ℝ) :
    sublevelTimeAvg' sys r₁ T x ≤ sublevelTimeAvg' sys r₂ T x := by
  dsimp only [sublevelTimeAvg', funTimeAvg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT)
  let ind₁ :=
    (singularSublevel sys.polyField sys.domain r₁).indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))
  let ind₂ :=
    (singularSublevel sys.polyField sys.domain r₂).indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))
  have hg1 : Measurable ind₁ :=
    measurable_const.indicator (measurableSet_singularSublevel' sys Qpoly hQ r₁)
  have hg2 : Measurable ind₂ :=
    measurable_const.indicator (measurableSet_singularSublevel' sys Qpoly hQ r₂)
  have hbdd1 : ∀ y : Fin n → ℝ, |ind₁ y| ≤ (1 : ℝ) := fun y ↦ by
    rw [abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  have hbdd2 : ∀ y : Fin n → ℝ, |ind₂ y| ≤ (1 : ℝ) := fun y ↦ by
    rw [abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  refine intervalIntegral.integral_mono_on hT
    (intervalIntegrable_fun_flow sys hg1 hbdd1 0 T x)
    (intervalIntegrable_fun_flow sys hg2 hbdd2 0 T x)
    fun s _ ↦ indicator_le_indicator_of_subset
      (fun y hy ↦ (mem_singularSublevel_iff _ _ _ _).mpr
        ⟨((mem_singularSublevel_iff _ _ _ _).mp hy).1,
          ((mem_singularSublevel_iff _ _ _ _).mp hy).2.trans_le hr⟩)
      (fun _ ↦ zero_le_one) _

lemma sublevelTimeAvg'_limsup_nonneg (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (r : ℝ) (x : Fin n → ℝ) :
    0 ≤ Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg' sys r T x) atTop := by
  refine le_csInf ⟨1, eventually_map.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
    sublevelTimeAvg'_le_one sys Qpoly hQ r hT x)⟩ ?_
  rintro b hb
  obtain ⟨T, hT1, hTb⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_map.mp hb)).exists
  exact (sublevelTimeAvg'_nonneg sys r hT1.le x).trans hTb

lemma sublevelTimeAvg'_limsup_mono (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (x : Fin n → ℝ) :
    Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg' sys r₁ T x) atTop ≤
      Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg' sys r₂ T x) atTop := by
  have hcobdd :
      IsCoboundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ sublevelTimeAvg' sys r₁ T x) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨T, hT1, hTa⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_map.mp ha)).exists
    exact (sublevelTimeAvg'_nonneg sys r₁ hT1.le x).trans hTa
  have hbdd :
      IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ sublevelTimeAvg' sys r₂ T x) :=
    ⟨1, eventually_map.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
      sublevelTimeAvg'_le_one sys Qpoly hQ r₂ hT x)⟩
  exact Filter.limsup_le_limsup
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
      sublevelTimeAvg'_mono sys Qpoly hQ hT.le hr x)
    hcobdd hbdd

lemma sublevelTimeAvg'_limsup_isBoundedUnder (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (r : ℝ) (x : Fin n → ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ sublevelTimeAvg' sys r T x) :=
  ⟨1, eventually_map.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
    sublevelTimeAvg'_le_one sys Qpoly hQ r hT x)⟩

lemma sublevelTimeAvg'_const_of_flow_eq (sys : ConservativePolyODESystem n)
    {r T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hxK : x ∈ sys.domain)
    (hQflow : ∀ t : ℝ, observabilityDet sys.polyField (sys.flow t x) =
      observabilityDet sys.polyField x) :
    sublevelTimeAvg' sys r T x =
      (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ)) x := by
  dsimp only [sublevelTimeAvg', funTimeAvg]
  have hcon :
      (fun t ↦ (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ))
        (sys.flow t x)) =
        fun _ ↦
          (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext t
    have htx : sys.flow t x ∈ sys.domain := sys.mapsTo_flow t hxK
    by_cases hxW : x ∈ singularSublevel sys.polyField sys.domain r
    · have htxW : sys.flow t x ∈ singularSublevel sys.polyField sys.domain r := by
        refine (mem_singularSublevel_iff _ _ _ _).mpr ⟨htx, ?_⟩
        rw [hQflow t]
        exact hxW.2
      simp [hxW, htxW]
    · have htxW : sys.flow t x ∉ singularSublevel sys.polyField sys.domain r := by
        intro hmem
        apply hxW
        refine (mem_singularSublevel_iff _ _ _ _).mpr ⟨hxK, ?_⟩
        rw [← hQflow t]
        exact hmem.2
      simp [hxW, htxW]
  rw [hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
    inv_mul_cancel₀ hT.ne', one_mul]

/-- Extension by zero to $\mathbb{R}^n$ of a continuous observable $g \in C(K, \mathbb{R})$ on the
compact invariant domain $K$. -/
noncomputable def extDomainMap (sys : ConservativePolyODESystem n)
    (g : C(sys.domain, ℝ)) (y : Fin n → ℝ) : ℝ :=
  Function.extend Subtype.val g (fun _ ↦ 0) y

lemma extDomainMap_of_mem (sys : ConservativePolyODESystem n) (g : C(sys.domain, ℝ))
    {y : Fin n → ℝ} (hy : y ∈ sys.domain) :
    extDomainMap sys g y = g ⟨y, hy⟩ :=
  Subtype.val_injective.extend_apply g (fun _ ↦ 0) ⟨y, hy⟩

lemma extDomainMap_of_notMem (sys : ConservativePolyODESystem n) (g : C(sys.domain, ℝ))
    {y : Fin n → ℝ} (hy : y ∉ sys.domain) :
    extDomainMap sys g y = 0 :=
  Function.extend_apply' g (fun _ ↦ 0) y (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hy hz)

lemma measurable_extDomainMap (sys : ConservativePolyODESystem n)
    (g : C(sys.domain, ℝ)) : Measurable (extDomainMap sys g) := by
  classical
  intro U hU
  have heq : (extDomainMap sys g) ⁻¹' U =
      (Subtype.val '' (g ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then sys.domainᶜ else ∅) := by
    ext y
    by_cases hy : y ∈ sys.domain
    · rw [mem_preimage, extDomainMap_of_mem sys g hy]
      simp only [mem_union, mem_image, mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · intro h
        exact Or.inl ⟨hy, h⟩
      · rintro (⟨_, h⟩ | h)
        · exact h
        · split_ifs at h
          · exact False.elim (h hy)
          · exact False.elim h
    · rw [mem_preimage, extDomainMap_of_notMem sys g hy]
      simp only [mem_union, mem_image, mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · intro h0
        exact Or.inr (by simp [h0, hy])
      · rintro (⟨hy', _⟩ | h)
        · exact False.elim (hy hy')
        · split_ifs at h with h0
          · exact h0
          · exact False.elim h
  rw [heq]
  have hME : MeasurableEmbedding (Subtype.val : sys.domain → Fin n → ℝ) :=
    (IsClosed.isClosedEmbedding_subtypeVal sys.isCompact_domain.isClosed).measurableEmbedding
  refine (hME.measurableSet_image.mpr (g.continuous.measurable hU)).union ?_
  split_ifs
  · exact sys.isCompact_domain.measurableSet.compl
  · exact MeasurableSet.empty

lemma exists_abs_extDomainMap_le (sys : ConservativePolyODESystem n)
    (g : C(sys.domain, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Fin n → ℝ, |extDomainMap sys g y| ≤ M := by
  have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
  refine ⟨‖g‖, norm_nonneg g, fun y ↦ ?_⟩
  by_cases hy : y ∈ sys.domain
  · rw [extDomainMap_of_mem sys g hy]
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g ⟨y, hy⟩
  · rw [extDomainMap_of_notMem sys g hy, abs_zero]
    exact norm_nonneg g

lemma integrable_extDomainMap (sys : ConservativePolyODESystem n)
    (g : C(sys.domain, ℝ)) : Integrable (extDomainMap sys g) sys.measure := by
  have hp := sys.isProbabilityMeasure
  obtain ⟨M, _, hM⟩ := exists_abs_extDomainMap_le sys g
  exact Integrable.of_bound (measurable_extDomainMap sys g).aestronglyMeasurable M
    (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hM y)

lemma funTimeAvg_extDomainMap_le_sublevelTimeAvg' (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (g : C(sys.domain, ℝ)) (δ : ℝ)
    (hle : ∀ y : Fin n → ℝ, extDomainMap sys g y ≤
      (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) y)
    {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    funTimeAvg sys (extDomainMap sys g) T x ≤ sublevelTimeAvg' sys δ T x := by
  dsimp only [sublevelTimeAvg', funTimeAvg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
  obtain ⟨Mg, _, hMg⟩ := exists_abs_extDomainMap_le sys g
  let ind := (singularSublevel sys.polyField sys.domain δ).indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))
  have hgW : Measurable ind :=
    measurable_const.indicator (measurableSet_singularSublevel' sys Qpoly hQ δ)
  have hbddW : ∀ y : Fin n → ℝ, |ind y| ≤ (1 : ℝ) := fun y ↦ by
    rw [abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  exact intervalIntegral.integral_mono_on hT.le
    (intervalIntegrable_fun_flow sys (measurable_extDomainMap sys g) hMg 0 T x)
    (intervalIntegrable_fun_flow sys hgW hbddW 0 T x)
    fun t _ ↦ hle (sys.flow t x)

lemma sublevelTimeAvg'_le_funTimeAvg_extDomainMap (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (g : C(sys.domain, ℝ)) (δ : ℝ)
    (hle : ∀ y : Fin n → ℝ,
      (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) y ≤
        extDomainMap sys g y)
    {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    sublevelTimeAvg' sys δ T x ≤ funTimeAvg sys (extDomainMap sys g) T x := by
  dsimp only [sublevelTimeAvg', funTimeAvg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
  obtain ⟨Mg, _, hMg⟩ := exists_abs_extDomainMap_le sys g
  let ind := (singularSublevel sys.polyField sys.domain δ).indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))
  have hgW : Measurable ind :=
    measurable_const.indicator (measurableSet_singularSublevel' sys Qpoly hQ δ)
  have hbddW : ∀ y : Fin n → ℝ, |ind y| ≤ (1 : ℝ) := fun y ↦ by
    rw [abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  exact intervalIntegral.integral_mono_on hT.le
    (intervalIntegrable_fun_flow sys hgW hbddW 0 T x)
    (intervalIntegrable_fun_flow sys (measurable_extDomainMap sys g) hMg 0 T x)
    fun t _ ↦ hle (sys.flow t x)

lemma funTimeAvg_extDomainMap_const_one (sys : ConservativePolyODESystem n)
    (g : C(sys.domain, ℝ)) {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ)
    (h1 : ∀ t : ℝ, extDomainMap sys g (sys.flow t x) = 1) :
    funTimeAvg sys (extDomainMap sys g) T x = 1 := by
  dsimp only [funTimeAvg]
  have hcon : (fun t ↦ extDomainMap sys g (sys.flow t x)) = fun _ ↦ (1 : ℝ) := funext h1
  rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
    inv_mul_cancel₀ hT.ne']

lemma exists_tendsto_extDomainMap_of_dense (sys : ConservativePolyODESystem n)
    {D : Set C(sys.domain, ℝ)} (hD : Dense D) {x : Fin n → ℝ}
    (hx : ∀ g ∈ D, ∃ b : ℝ,
      Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys g) T x) atTop (𝓝 b))
    (f : C(sys.domain, ℝ)) :
    ∃ b : ℝ,
      Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b) := by
  have hc_dom : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
  obtain ⟨Mf, _, hMf⟩ := exists_abs_extDomainMap_le sys f
  let u : ℕ → ℝ := fun m ↦ funTimeAvg sys (extDomainMap sys f) ((m + 1 : ℕ) : ℝ) x
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨g, hfg_ball, hgD⟩ := Metric.dense_iff.mp hD f (ε / 3) (by positivity)
    have hfg : dist f g < ε / 3 := Metric.mem_ball'.mp hfg_ball
    obtain ⟨Mg, _, hMg⟩ := exists_abs_extDomainMap_le sys g
    obtain ⟨bg, hbg⟩ := hx g hgD
    have hc_g :
        CauchySeq (fun m : ℕ ↦ funTimeAvg sys (extDomainMap sys g) ((m + 1 : ℕ) : ℝ) x) :=
      ((tendsto_funTimeAvg_iff_nat sys (measurable_extDomainMap sys g) hMg x bg).mp hbg).cauchySeq
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc_g (ε / 3) (by positivity)
    refine ⟨K, fun i hi j hj ↦ ?_⟩
    have hdiff_bound : ∀ m : ℕ,
        |u m - funTimeAvg sys (extDomainMap sys g) ((m + 1 : ℕ) : ℝ) x| ≤ dist f g := by
      intro m
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hfg_pt : ∀ y : Fin n → ℝ,
          |extDomainMap sys f y - extDomainMap sys g y| ≤ dist f g := fun y ↦ by
        by_cases hy : y ∈ sys.domain
        · rw [extDomainMap_of_mem sys f hy, extDomainMap_of_mem sys g hy]
          simpa only [Real.dist_eq] using
            ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨y, hy⟩
        · rw [extDomainMap_of_notMem sys f hy, extDomainMap_of_notMem sys g hy, sub_zero, abs_zero]
          exact dist_nonneg
      have hsub :
          u m - funTimeAvg sys (extDomainMap sys g) ((m + 1 : ℕ) : ℝ) x =
            funTimeAvg sys (fun y ↦ extDomainMap sys f y - extDomainMap sys g y)
              ((m + 1 : ℕ) : ℝ) x := by
        dsimp only [u, funTimeAvg]
        rw [← mul_sub, ← intervalIntegral.integral_sub
          (intervalIntegrable_fun_flow sys (measurable_extDomainMap sys f) hMf 0 _ x)
          (intervalIntegrable_fun_flow sys (measurable_extDomainMap sys g) hMg 0 _ x)]
      rw [hsub]
      exact abs_funTimeAvg_le sys
        ((measurable_extDomainMap sys f).sub (measurable_extDomainMap sys g)) hfg_pt hm_pos x
    have hi_dist := hdiff_bound i
    have hj_dist := hdiff_bound j
    have hij_g : dist (funTimeAvg sys (extDomainMap sys g) ((i + 1 : ℕ) : ℝ) x)
        (funTimeAvg sys (extDomainMap sys g) ((j + 1 : ℕ) : ℝ) x) < ε / 3 := hK i hi j hj
    rw [Real.dist_eq] at hij_g ⊢
    linarith [abs_sub_le (u i) (funTimeAvg sys (extDomainMap sys g) ((i + 1 : ℕ) : ℝ) x) (u j),
      abs_sub_le (funTimeAvg sys (extDomainMap sys g) ((i + 1 : ℕ) : ℝ) x)
        (funTimeAvg sys (extDomainMap sys g) ((j + 1 : ℕ) : ℝ) x) (u j),
      abs_sub_comm (u j) (funTimeAvg sys (extDomainMap sys g) ((j + 1 : ℕ) : ℝ) x)]
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨b, (tendsto_funTimeAvg_iff_nat sys (measurable_extDomainMap sys f) hMf x b).mpr hb⟩

/-- Asymptotic empirical time-average limit $\lim_{T \to \infty} \frac{1}{T}\int_0^T f(\Phi^t x)\,
\mathrm{d}t$ for a continuous observable $f \in C(K, \mathbb{R})$. -/
noncomputable def empLim (sys : ConservativePolyODESystem n) (x : Fin n → ℝ)
    (f : C(sys.domain, ℝ)) : ℝ :=
  limUnder atTop (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x)

lemma tendsto_empLim (sys : ConservativePolyODESystem n) {x : Fin n → ℝ}
    (hx : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b))
    (f : C(sys.domain, ℝ)) :
    Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop
      (𝓝 (empLim sys x f)) := by
  obtain ⟨b, hb⟩ := hx f
  simpa only [empLim, hb.limUnder_eq] using hb

private noncomputable def empPosLinearMap (sys : ConservativePolyODESystem n)
    (x : Fin n → ℝ)
    (hx : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b)) :
    CompactlySupportedContinuousMap sys.domain ℝ →ₚ[ℝ] ℝ where
  toFun f := empLim sys x f.toContinuousMap
  map_add' f g := by
    obtain ⟨Mf, _, hMf⟩ := exists_abs_extDomainMap_le sys f.toContinuousMap
    obtain ⟨Mg, _, hMg⟩ := exists_abs_extDomainMap_le sys g.toContinuousMap
    have hf := tendsto_empLim sys hx f.toContinuousMap
    have hg := tendsto_empLim sys hx g.toContinuousMap
    have hfg := tendsto_empLim sys hx (f + g).toContinuousMap
    have heq :
        (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys (f + g).toContinuousMap) T x) =
          fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f.toContinuousMap) T x +
            funTimeAvg sys (extDomainMap sys g.toContinuousMap) T x := by
      ext T
      dsimp only [funTimeAvg]
      have hsub :
          (fun t ↦ extDomainMap sys (f + g).toContinuousMap (sys.flow t x)) =
            fun t ↦ extDomainMap sys f.toContinuousMap (sys.flow t x) +
              extDomainMap sys g.toContinuousMap (sys.flow t x) := by
        ext t
        by_cases hy : sys.flow t x ∈ sys.domain
        · rw [extDomainMap_of_mem sys _ hy, extDomainMap_of_mem sys _ hy,
            extDomainMap_of_mem sys _ hy]
          rfl
        · rw [extDomainMap_of_notMem sys _ hy, extDomainMap_of_notMem sys _ hy,
            extDomainMap_of_notMem sys _ hy, add_zero]
      rw [hsub, intervalIntegral.integral_add
        (intervalIntegrable_fun_flow sys (measurable_extDomainMap sys f.toContinuousMap) hMf 0 T x)
        (intervalIntegrable_fun_flow sys (measurable_extDomainMap sys g.toContinuousMap) hMg 0 T x),
        mul_add]
    rw [heq] at hfg
    exact tendsto_nhds_unique hfg (hf.add hg)
  map_smul' c f := by
    have hf := tendsto_empLim sys hx f.toContinuousMap
    have hcf := tendsto_empLim sys hx (c • f).toContinuousMap
    have heq :
        (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys (c • f).toContinuousMap) T x) =
          fun T : ℝ ↦ c * funTimeAvg sys (extDomainMap sys f.toContinuousMap) T x := by
      ext T
      dsimp only [funTimeAvg]
      have hsub :
          (fun t ↦ extDomainMap sys (c • f).toContinuousMap (sys.flow t x)) =
            fun t ↦ c * extDomainMap sys f.toContinuousMap (sys.flow t x) := by
        ext t
        by_cases hy : sys.flow t x ∈ sys.domain
        · rw [extDomainMap_of_mem sys _ hy, extDomainMap_of_mem sys _ hy]
          rfl
        · rw [extDomainMap_of_notMem sys _ hy, extDomainMap_of_notMem sys _ hy, mul_zero]
      rw [hsub, intervalIntegral.integral_const_mul]
      ring
    rw [heq] at hcf
    simpa only [RingHom.id_apply, smul_eq_mul] using tendsto_nhds_unique hcf (hf.const_mul c)
  monotone' f g hfg := by
    have hf := tendsto_empLim sys hx f.toContinuousMap
    have hg := tendsto_empLim sys hx g.toContinuousMap
    refine le_of_tendsto_of_tendsto hf hg ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    dsimp only [funTimeAvg]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
    obtain ⟨Mf, _, hMf⟩ := exists_abs_extDomainMap_le sys f.toContinuousMap
    obtain ⟨Mg, _, hMg⟩ := exists_abs_extDomainMap_le sys g.toContinuousMap
    refine intervalIntegral.integral_mono_on hT.le
      (intervalIntegrable_fun_flow sys (measurable_extDomainMap sys f.toContinuousMap) hMf 0 T x)
      (intervalIntegrable_fun_flow sys (measurable_extDomainMap sys g.toContinuousMap) hMg 0 T x)
      fun t _ ↦ ?_
    by_cases hy : sys.flow t x ∈ sys.domain
    · rw [extDomainMap_of_mem sys _ hy, extDomainMap_of_mem sys _ hy]
      exact hfg ⟨sys.flow t x, hy⟩
    · rw [extDomainMap_of_notMem sys _ hy, extDomainMap_of_notMem sys _ hy]

/-- Empirical Riesz–Markov–Kakutani Borel measure $\nu_x$ on $K$ representing the asymptotic
trajectory time-average functional `empLim sys x`. -/
noncomputable def empMeasure (sys : ConservativePolyODESystem n)
    (x : Fin n → ℝ)
    (hx : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b)) :
    Measure sys.domain :=
  let _ : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
  RealRMK.rieszMeasure (empPosLinearMap sys x hx)

lemma isFiniteMeasure_empMeasure (sys : ConservativePolyODESystem n)
    (x : Fin n → ℝ)
    (hx : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b)) :
    IsFiniteMeasure (empMeasure sys x hx) := by
  have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
  dsimp only [empMeasure]
  infer_instance

lemma integral_empMeasure (sys : ConservativePolyODESystem n)
    (x : Fin n → ℝ)
    (hx : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b))
    (f : C(sys.domain, ℝ)) :
    ∫ y : sys.domain, f y ∂(empMeasure sys x hx) = empLim sys x f := by
  have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
  let fc : CompactlySupportedContinuousMap sys.domain ℝ :=
    CompactlySupportedContinuousMap.continuousMapEquiv f
  rw [empMeasure]
  exact RealRMK.integral_rieszMeasure (empPosLinearMap sys x hx) fc

lemma isProbabilityMeasure_empMeasure (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hxK : x ∈ sys.domain)
    (hx : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b)) :
    IsProbabilityMeasure (empMeasure sys x hx) := by
  have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
  have h1 : empLim sys x (1 : C(sys.domain, ℝ)) = 1 := by
    have ht := tendsto_empLim sys hx (1 : C(sys.domain, ℝ))
    have hev :
        (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys (1 : C(sys.domain, ℝ))) T x) =ᶠ[atTop]
          fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact funTimeAvg_extDomainMap_const_one sys (1 : C(sys.domain, ℝ)) hT x fun t ↦ by
        rw [extDomainMap_of_mem sys _ (sys.mapsTo_flow t hxK)]
        rfl
    rw [tendsto_congr' hev] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hint := integral_empMeasure sys x hx (1 : C(sys.domain, ℝ))
  rw [h1] at hint
  simp only [ContinuousMap.coe_one, Pi.one_apply, integral_const, smul_eq_mul, mul_one,
    measureReal_def] at hint
  refine ⟨?_⟩
  exact (ENNReal.toReal_eq_one_iff _).mp hint

/-- Restriction of the flow map $\Phi^s$ to the compact invariant domain $K$, as a continuous
self-map $K \to K$. -/
noncomputable def domainFlow (sys : ConservativePolyODESystem n) (s : ℝ) :
    C(sys.domain, sys.domain) where
  toFun y := ⟨sys.flow s y.1, sys.mapsTo_flow s y.2⟩
  continuous_toFun :=
    (sys.continuous_flow.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

lemma domainFlow_coe (sys : ConservativePolyODESystem n) (s : ℝ) (y : sys.domain) :
    (domainFlow sys s y).1 = sys.flow s y.1 := by
  dsimp only [domainFlow]
  rfl

lemma continuous_domainFlow (sys : ConservativePolyODESystem n) :
    Continuous (fun p : ℝ × sys.domain ↦ domainFlow sys p.1 p.2) := by
  change Continuous (fun p : ℝ × sys.domain ↦
    (⟨sys.flow p.1 p.2.1, sys.mapsTo_flow p.1 p.2.2⟩ : sys.domain))
  exact (sys.continuous_flow.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

lemma measurePreserving_empMeasure (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hxK : x ∈ sys.domain)
    (hx : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b))
    (s : ℝ) :
    MeasurePreserving (domainFlow sys s) (empMeasure sys x hx) (empMeasure sys x hx) := by
  have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
  have hp : IsProbabilityMeasure (empMeasure sys x hx) :=
    isProbabilityMeasure_empMeasure sys hxK hx
  have hmeas : Measurable (domainFlow sys s) := (domainFlow sys s).continuous.measurable
  have hf_map : IsFiniteMeasure ((empMeasure sys x hx).map (domainFlow sys s)) :=
    Measure.isFiniteMeasure_map (empMeasure sys x hx) (domainFlow sys s)
  refine ⟨hmeas, ?_⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hmap :
      ∫ y : sys.domain, f y ∂((empMeasure sys x hx).map (domainFlow sys s)) =
        ∫ y : sys.domain, f (domainFlow sys s y) ∂(empMeasure sys x hx) :=
    integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable
  rw [hmap]
  have h1 : ∫ y : sys.domain, f (domainFlow sys s y) ∂(empMeasure sys x hx) =
      empLim sys x (f.toContinuousMap.comp (domainFlow sys s)) :=
    integral_empMeasure sys x hx (f.toContinuousMap.comp (domainFlow sys s))
  have h2 : ∫ y : sys.domain, f y ∂(empMeasure sys x hx) =
      empLim sys x f.toContinuousMap :=
    integral_empMeasure sys x hx f.toContinuousMap
  rw [h1, h2]
  obtain ⟨Mf, _, hMf⟩ := exists_abs_extDomainMap_le sys f.toContinuousMap
  have heq :
      (fun T : ℝ ↦ funTimeAvg sys
          (extDomainMap sys (f.toContinuousMap.comp (domainFlow sys s))) T x) =
        fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f.toContinuousMap) T (sys.flow s x) := by
    ext T
    dsimp only [funTimeAvg]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have htx : sys.flow t x ∈ sys.domain := sys.mapsTo_flow t hxK
    have hstx : sys.flow s (sys.flow t x) ∈ sys.domain := sys.mapsTo_flow s htx
    have hcomm : sys.flow s (sys.flow t x) = sys.flow t (sys.flow s x) := by
      rw [← sys.flow_add t s x, add_comm t s, sys.flow_add s t x]
    have htsx : sys.flow t (sys.flow s x) ∈ sys.domain := by
      rw [← hcomm]
      exact hstx
    rw [extDomainMap_of_mem sys _ htx, extDomainMap_of_mem sys _ htsx]
    simp only [ContinuousMap.comp_apply, domainFlow]
    congr 1
    exact Subtype.ext hcomm
  have hconv := tendsto_empLim sys hx (f.toContinuousMap.comp (domainFlow sys s))
  rw [heq] at hconv
  have hconv2 := tendsto_funTimeAvg_flow_of_tendsto sys
    (measurable_extDomainMap sys f.toContinuousMap) hMf s
    (tendsto_empLim sys hx f.toContinuousMap)
  exact tendsto_nhds_unique hconv hconv2

end EmpiricalRieszMeasure

end Papers.arxiv_2607_00091
