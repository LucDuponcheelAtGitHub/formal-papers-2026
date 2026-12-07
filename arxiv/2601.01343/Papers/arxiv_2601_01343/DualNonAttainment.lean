module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01343.DualAscentConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Erratum 4: Empty Dual Optimal Set Despite Zero Duality Gap

Constructs an explicit `VariationalBaseline 0 1` instance (`erratum4Baseline`, built via
`VariationalBaseline.ofH2Spectrum` with constant `α ≡ 1`, `β ≡ 11664`, smooth `C²` strictly
positive spectrum `e4F` satisfying `1 ≤ e4F x` on `[0, 1]`, and clamped boundary conditions
`bc = h2ClampedTraceL zero_lt_one e4F = ((1, 1), (0, 0))` matching `(\ref{con})`) that satisfies
**all** standing assumptions of the paper (`f > 0` in `H²(0, 1)`, `α, β > 0` constant/smooth,
`(\ref{con})`, and zero duality gap `sSup (G '' nonnegCone) = P.primalObj P.primalMinimizer`
unconditionally by `strongDuality_dualFun`), yet admits **no** `L²` dual maximizer:
`erratum4Baseline.dualOptSet = ∅` (`erratum4_dualOptSet_empty`).

Mathematically, the target spectrum equals `2` on the plateau `[1/3, 2/3]` and lifts smoothly
strictly above `1 + e4G` on `(0, 1/3) ∪ (2/3, 1)` while matching `((1, 1), (0, 0))` at `{0, 1}`.
The exact primal minimizer `g* = 1 + e4G` equals `2` on `[1/3, 2/3]` with two symmetric quartic
transition arcs on `[0, 1/3]` and `[2/3, 1]` whose third derivatives jump by `±648` at `x = 1/3`
and `x = 2/3`. The optimal dual multiplier `(λ*, 0)` is therefore a positive Radon measure
containing Dirac point masses `1296 δ_{1/3} + 1296 δ_{2/3} + 11664 · 1_{[1/3, 2/3]}` and cannot
belong to `L²(0, 1) × L²(0, 1)`. Testing the dual Euler–Lagrange functional against shrinking
`C²` bump functions centered at `x = 1/3` yields a quantitative Cauchy–Schwarz contradiction.

## Main declarations

* `Papers.arxiv_2601_01343.erratum4Baseline`: smooth `ofH2Spectrum` `VariationalBaseline 0 1`
  witnessing Erratum 4 under all standing assumptions including `(\ref{con})`.
* `Papers.arxiv_2601_01343.erratum4_dualOptSet_empty`: proof that
  `erratum4Baseline.dualOptSet = ∅`, while strong duality (`strongDuality_dualFun`) and
  unconditional convergence `G(z_k) → O(g*)` (`tendsto_dualFun_dualAscentSeq`) still hold.

## Source correspondence

* `ex_supplement.tex`:
  * Section 2.3 (lines 171–176): claim that dual attainment follows in function space.
* `main.tex` (`arXiv:2601.01343v3`):
  * Eq. `(\ref{con})` (lines 198, 619): standing clamped boundary condition `g = f, g' = f'` at
    endpoints.
  * Theorem 2 (`\label{lambda_mu}`, lines 421–545): dual-optimizer arguments assuming
    `P.dualOptSet.Nonempty`.

## Formalization Notes

Documents Erratum 4: strong duality (`sSup (G '' nonnegCone) = O(g*)`) holds unconditionally via
`strongDuality_dualFun`, and `G(z_k) → O(g*)` holds unconditionally via
`tendsto_dualFun_dualAscentSeq`, even when `P.dualOptSet = ∅` (`erratum4_dualOptSet_empty`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

section Erratum4Counterexample

private def e4L (x : ℝ) : ℝ := max (1 / 3 - x) 0
private def e4R (x : ℝ) : ℝ := max (x - 2 / 3) 0

private def e4G (x : ℝ) : ℝ :=
  1 - 108 * e4L x ^ 3 + 243 * e4L x ^ 4 - 108 * e4R x ^ 3 + 243 * e4R x ^ 4

private def e4G1 (x : ℝ) : ℝ :=
  324 * e4L x ^ 2 - 972 * e4L x ^ 3 - 324 * e4R x ^ 2 + 972 * e4R x ^ 3

private def e4G2 (x : ℝ) : ℝ :=
  -648 * e4L x + 2916 * e4L x ^ 2 - 648 * e4R x + 2916 * e4R x ^ 2

private lemma e4G_cont : Continuous e4G := by
  unfold e4G e4L e4R
  fun_prop

private lemma e4G1_cont : Continuous e4G1 := by
  unfold e4G1 e4L e4R
  fun_prop

private lemma e4G2_cont : Continuous e4G2 := by
  unfold e4G2 e4L e4R
  fun_prop

private def e4P (x : ℝ) : ℝ :=
  1 - 108 * (1 / 3 - x) ^ 3 + 243 * (1 / 3 - x) ^ 4

private def e4P1 (x : ℝ) : ℝ :=
  324 * (1 / 3 - x) ^ 2 - 972 * (1 / 3 - x) ^ 3

private def e4P2 (x : ℝ) : ℝ :=
  -648 * (1 / 3 - x) + 2916 * (1 / 3 - x) ^ 2

private def e4P3 (x : ℝ) : ℝ :=
  648 - 5832 * (1 / 3 - x)

private def e4Q (x : ℝ) : ℝ :=
  1 - 108 * (x - 2 / 3) ^ 3 + 243 * (x - 2 / 3) ^ 4

private def e4Q1 (x : ℝ) : ℝ :=
  -324 * (x - 2 / 3) ^ 2 + 972 * (x - 2 / 3) ^ 3

private def e4Q2 (x : ℝ) : ℝ :=
  -648 * (x - 2 / 3) + 2916 * (x - 2 / 3) ^ 2

private def e4Q3 (x : ℝ) : ℝ :=
  -648 + 5832 * (x - 2 / 3)

private lemma hasDerivAt_e4P (x : ℝ) : HasDerivAt e4P (e4P1 x) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ 1 / 3 - t) (-1) x :=
    (hasDerivAt_id x).const_sub (1 / 3 : ℝ)
  have hd3 := (hu.pow 3).const_mul 108
  have hd4 := (hu.pow 4).const_mul 243
  have hsum := ((hasDerivAt_const x (1 : ℝ)).sub hd3).add hd4
  exact hsum.congr_deriv (by dsimp only [e4P1]; ring)

private lemma hasDerivAt_e4P1 (x : ℝ) : HasDerivAt e4P1 (e4P2 x) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ 1 / 3 - t) (-1) x :=
    (hasDerivAt_id x).const_sub (1 / 3 : ℝ)
  have hd2 := (hu.pow 2).const_mul 324
  have hd3 := (hu.pow 3).const_mul 972
  exact (hd2.sub hd3).congr_deriv (by dsimp only [e4P2]; ring)

private lemma hasDerivAt_e4P2 (x : ℝ) : HasDerivAt e4P2 (e4P3 x) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ 1 / 3 - t) (-1) x :=
    (hasDerivAt_id x).const_sub (1 / 3 : ℝ)
  have hd1 := hu.const_mul (-648 : ℝ)
  have hd2 := (hu.pow 2).const_mul 2916
  exact (hd1.add hd2).congr_deriv (by dsimp only [e4P3]; ring)

private lemma hasDerivAt_e4P3 (x : ℝ) : HasDerivAt e4P3 5832 x := by
  have hu : HasDerivAt (fun t : ℝ ↦ 1 / 3 - t) (-1) x :=
    (hasDerivAt_id x).const_sub (1 / 3 : ℝ)
  exact ((hasDerivAt_const x (648 : ℝ)).sub (hu.const_mul 5832)).congr_deriv (by ring)

private lemma hasDerivAt_e4Q (x : ℝ) : HasDerivAt e4Q (e4Q1 x) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ t - 2 / 3) 1 x := (hasDerivAt_id x).sub_const (2 / 3 : ℝ)
  have hd3 := (hu.pow 3).const_mul 108
  have hd4 := (hu.pow 4).const_mul 243
  exact (((hasDerivAt_const x (1 : ℝ)).sub hd3).add hd4).congr_deriv
    (by dsimp only [e4Q1]; ring)

private lemma hasDerivAt_e4Q1 (x : ℝ) : HasDerivAt e4Q1 (e4Q2 x) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ t - 2 / 3) 1 x := (hasDerivAt_id x).sub_const (2 / 3 : ℝ)
  have hd2 := (hu.pow 2).const_mul (-324 : ℝ)
  have hd3 := (hu.pow 3).const_mul 972
  exact (hd2.add hd3).congr_deriv (by dsimp only [e4Q2]; ring)

private lemma hasDerivAt_e4Q2 (x : ℝ) : HasDerivAt e4Q2 (e4Q3 x) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ t - 2 / 3) 1 x := (hasDerivAt_id x).sub_const (2 / 3 : ℝ)
  have hd1 := hu.const_mul (-648 : ℝ)
  have hd2 := (hu.pow 2).const_mul 2916
  exact (hd1.add hd2).congr_deriv (by dsimp only [e4Q3]; ring)

private lemma hasDerivAt_e4Q3 (x : ℝ) : HasDerivAt e4Q3 5832 x := by
  have hu : HasDerivAt (fun t : ℝ ↦ t - 2 / 3) 1 x := (hasDerivAt_id x).sub_const (2 / 3 : ℝ)
  exact ((hasDerivAt_const x (-648 : ℝ)).add (hu.const_mul 5832)).congr_deriv (by ring)

private lemma e4G_eqOn_left {x : ℝ} (hx : x ≤ 1 / 3) :
    e4G x = e4P x ∧ e4G1 x = e4P1 x ∧ e4G2 x = e4P2 x := by
  have hL : e4L x = 1 / 3 - x := max_eq_left (by linarith)
  have hR : e4R x = 0 := max_eq_right (by linarith)
  simp only [e4G, e4G1, e4G2, e4P, e4P1, e4P2, hL, hR]
  refine ⟨by ring, by ring, by ring⟩

private lemma e4G_eqOn_mid {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    e4G x = 1 ∧ e4G1 x = 0 ∧ e4G2 x = 0 := by
  have hL : e4L x = 0 := max_eq_right (by linarith)
  have hR : e4R x = 0 := max_eq_right (by linarith)
  simp only [e4G, e4G1, e4G2, hL, hR]
  refine ⟨by ring, by ring, by ring⟩

private lemma e4G_eqOn_right {x : ℝ} (hx : 2 / 3 ≤ x) :
    e4G x = e4Q x ∧ e4G1 x = e4Q1 x ∧ e4G2 x = e4Q2 x := by
  have hL : e4L x = 0 := max_eq_right (by linarith)
  have hR : e4R x = x - 2 / 3 := max_eq_left (by linarith)
  simp only [e4G, e4G1, e4G2, e4Q, e4Q1, e4Q2, hL, hR]
  refine ⟨by ring, by ring, by ring⟩

private lemma e4G_hasDerivAt_off {x : ℝ} (hx : x ∉ ({1 / 3, 2 / 3} : Set ℝ)) :
    HasDerivAt e4G (e4G1 x) x ∧ HasDerivAt e4G1 (e4G2 x) x := by
  have hne1 : x ≠ 1 / 3 := fun h ↦ hx (Or.inl h)
  have hne2 : x ≠ 2 / 3 := fun h ↦ hx (Or.inr h)
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
  · have hmem : Iio (1 / 3 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hlt1
    have h0 : e4G =ᶠ[𝓝 x] e4P :=
      Filter.eventually_of_mem hmem fun t ht ↦ (e4G_eqOn_left ht.le).1
    have h1 : e4G1 =ᶠ[𝓝 x] e4P1 :=
      Filter.eventually_of_mem hmem fun t ht ↦ (e4G_eqOn_left ht.le).2.1
    have h2 := (e4G_eqOn_left hlt1.le).2
    rw [h2.1, h2.2]
    exact ⟨(hasDerivAt_e4P x).congr_of_eventuallyEq h0,
      (hasDerivAt_e4P1 x).congr_of_eventuallyEq h1⟩
  · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
    · have hmem : Ioo (1 / 3 : ℝ) (2 / 3) ∈ 𝓝 x := Ioo_mem_nhds hgt1 hlt2
      have h0 : e4G =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem hmem fun t ht ↦ (e4G_eqOn_mid ht.1.le ht.2.le).1
      have h1 : e4G1 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem hmem fun t ht ↦ (e4G_eqOn_mid ht.1.le ht.2.le).2.1
      have h2 := (e4G_eqOn_mid hgt1.le hlt2.le).2
      rw [h2.1, h2.2]
      exact ⟨(hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq h0,
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h1⟩
    · have hmem : Ioi (2 / 3 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hgt2
      have h0 : e4G =ᶠ[𝓝 x] e4Q :=
        Filter.eventually_of_mem hmem fun t ht ↦ (e4G_eqOn_right ht.le).1
      have h1 : e4G1 =ᶠ[𝓝 x] e4Q1 :=
        Filter.eventually_of_mem hmem fun t ht ↦ (e4G_eqOn_right ht.le).2.1
      have h2 := (e4G_eqOn_right hgt2.le).2
      rw [h2.1, h2.2]
      exact ⟨(hasDerivAt_e4Q x).congr_of_eventuallyEq h0,
        (hasDerivAt_e4Q1 x).congr_of_eventuallyEq h1⟩

private lemma e4G_bounds (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ e4G x ∧ e4G x ≤ 1 := by
  rcases le_total x (1 / 3) with h1 | h1
  · rw [(e4G_eqOn_left h1).1]
    set t : ℝ := 1 / 3 - x
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : t ≤ 1 / 3 := by dsimp only [t]; linarith [hx.1]
    have hlo : e4P x = (1 - 3 * t) ^ 2 * (1 + 6 * t + 27 * t ^ 2) := by
      dsimp only [e4P, t]; ring
    have hhi : 1 - e4P x = 27 * t ^ 3 * (4 - 9 * t) := by
      dsimp only [e4P, t]; ring
    refine ⟨?_, ?_⟩
    · rw [hlo]; positivity
    · have : 0 ≤ 27 * t ^ 3 * (4 - 9 * t) := by
        exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht0 3)) (by linarith)
      linarith
  · rcases le_total x (2 / 3) with h2 | h2
    · rw [(e4G_eqOn_mid h1 h2).1]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(e4G_eqOn_right h2).1]
      set t : ℝ := x - 2 / 3
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ 1 / 3 := by dsimp only [t]; linarith [hx.2]
      have hlo : e4Q x = (1 - 3 * t) ^ 2 * (1 + 6 * t + 27 * t ^ 2) := by
        dsimp only [e4Q, t]; ring
      have hhi : 1 - e4Q x = 27 * t ^ 3 * (4 - 9 * t) := by
        dsimp only [e4Q, t]; ring
      refine ⟨?_, ?_⟩
      · rw [hlo]; positivity
      · have : 0 ≤ 27 * t ^ 3 * (4 - 9 * t) := by
          exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht0 3)) (by linarith)
        linarith

private lemma exists_h2_of_c2_off {φ φ1 φ2 : ℝ → ℝ} (hc0 : Continuous φ)
    (hc1 : Continuous φ1) (hc2 : Continuous φ2)
    (hd : ∀ ⦃x : ℝ⦄, x ∉ ({1 / 3, 2 / 3} : Set ℝ) →
      HasDerivAt φ (φ1 x) x ∧ HasDerivAt φ1 (φ2 x) x) :
    ∃ u : H2Interval 0 1,
      (h2ValL 0 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ ∧
      (h2D1L 0 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ1 ∧
      (h2D2L 0 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ2 ∧
      (∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one u x = φ x) ∧
      (∀ x : Icc (0 : ℝ) 1, h2DerivRepL zero_lt_one u x = φ1 x) := by
  have hs : ({1 / 3, 2 / 3} : Set ℝ).Countable :=
    (Set.toFinite ({1 / 3, 2 / 3} : Set ℝ)).countable
  have h0_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      hc0.continuousOn hs (fun _ ht ↦ (hd ht.2).1) (hc1.intervalIntegrable 0 1)
  have h1_ac : AbsolutelyContinuousOnInterval φ1 0 1 :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      hc1.continuousOn hs (fun _ ht ↦ (hd ht.2).2) (hc2.intervalIntegrable 0 1)
  have hd0_ae : (deriv φ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ1 := by
    have hae : ∀ᵐ x ∂volume, x ∉ ({1 / 3, 2 / 3} : Set ℝ) := by
      filter_upwards [volume.ae_ne (1 / 3 : ℝ), volume.ae_ne (2 / 3 : ℝ)] with x h1 h2 hx
      exact hx.elim h1 h2
    filter_upwards [ae_restrict_of_ae hae] with x hx
    exact (hd hx).1.deriv
  have hd1_ae : (deriv φ1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ2 := by
    have hae : ∀ᵐ x ∂volume, x ∉ ({1 / 3, 2 / 3} : Set ℝ) := by
      filter_upwards [volume.ae_ne (1 / 3 : ℝ), volume.ae_ne (2 / 3 : ℝ)] with x h1 h2 hx
      exact hx.elim h1 h2
    filter_upwards [ae_restrict_of_ae hae] with x hx
    exact (hd hx).2.deriv
  have hw0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ φ φ1 1 :=
    h0_ac.hasWeakLineDerivOn.congr_ae_deriv hd0_ae
  have hw1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ φ1 φ2 1 :=
    h1_ac.hasWeakLineDerivOn.congr_ae_deriv hd1_ae
  have hm0 : MemLp φ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hc0.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm1 : MemLp φ1 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hc1.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm2 : MemLp φ2 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hc2.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨u, hv0, hv1, hv2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hm0 hm1 hm2 hw0 hw1
  have hv0' : (h2ValL 0 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ := by
    rw [h2ValL_apply]; exact hv0
  have hv1' : (h2D1L 0 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ1 := by
    rw [h2D1L_apply]; exact hv1
  have hv2' : (h2D2L 0 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ2 := by
    filter_upwards [h2D2L_ae_eq_iteratedGradient 0 1 u, hv2] with x h1 h2
    rw [h1, h2]
  let c0 : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ φ x.1, hc0.comp continuous_subtype_val⟩
  let c1 : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ φ1 x.1, hc1.comp continuous_subtype_val⟩
  have hrep0 : ∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one u x = φ x := by
    let u1_w1 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrderL 1 u
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one u1_w1 = c0 := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
      have hval1 : TauCeti.W1p.value u1_w1 = TauCeti.Wkp.value 2 u := by
        dsimp only [u1_w1]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.value_lowerOrder_one]
      rw [hval1]
      refine hv0.trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
      rfl
    intro x
    have hrep0' : h2RepL zero_lt_one u =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one u1_w1 := rfl
    rw [hrep0', heq]
    rfl
  have hrep1 : ∀ x : Icc (0 : ℝ) 1, h2DerivRepL zero_lt_one u x = φ1 x := by
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.derivW1pL 0 1 2 u) = c1 := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_derivW1pL]
      refine hv1.trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
      rfl
    intro x
    have hdef : h2DerivRepL zero_lt_one u =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.derivW1pL 0 1 2 u) :=
      TauCeti.Wkp.derivIntervalRepresentativeL_def zero_lt_one u
    rw [hdef, heq]
    rfl
  exact ⟨u, hv0', hv1', hv2', hrep0, hrep1⟩

private def wPoly (u : ℝ) : ℝ := 729 * u ^ 3 * (1 / 3 - u) ^ 3

private def wPoly1 (u : ℝ) : ℝ := 9 * (3 * u) ^ 2 * (1 - 3 * u) ^ 2 * (1 - 6 * u)

private def wPoly2 (u : ℝ) : ℝ := 54 * (3 * u) * (1 - 3 * u) * (1 - 15 * u + 45 * u ^ 2)

private lemma hasDerivAt_wPoly (u : ℝ) : HasDerivAt wPoly (wPoly1 u) u := by
  have hu : HasDerivAt (fun t : ℝ ↦ 1 / 3 - t) (-1) u :=
    (hasDerivAt_id u).const_sub (1 / 3 : ℝ)
  have h1 := (hasDerivAt_pow 3 u).const_mul (729 : ℝ)
  have h2 := hu.pow 3
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [wPoly1]
  simp only [Nat.cast_ofNat]
  norm_num
  ring

private lemma hasDerivAt_wPoly1 (u : ℝ) : HasDerivAt wPoly1 (wPoly2 u) u := by
  have h1 := (((hasDerivAt_id u).const_mul 3).pow 2).const_mul 9
  have h2 := (((hasDerivAt_id u).const_mul 3).const_sub (1 : ℝ)).pow 2
  have h3 := ((hasDerivAt_id u).const_mul 6).const_sub (1 : ℝ)
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  dsimp only [wPoly2, id]
  simp only [Pi.mul_apply, Nat.cast_ofNat]
  norm_num
  ring

private def e4Wing (x : ℝ) : ℝ := wPoly (e4L x) + wPoly (e4R x)
private def e4Wing1 (x : ℝ) : ℝ := -wPoly1 (e4L x) + wPoly1 (e4R x)
private def e4Wing2 (x : ℝ) : ℝ := wPoly2 (e4L x) + wPoly2 (e4R x)

private lemma e4Wing_cont : Continuous e4Wing := by
  unfold e4Wing wPoly e4L e4R; fun_prop

private lemma e4Wing1_cont : Continuous e4Wing1 := by
  unfold e4Wing1 wPoly1 e4L e4R; fun_prop

private lemma e4Wing2_cont : Continuous e4Wing2 := by
  unfold e4Wing2 wPoly2 e4L e4R; fun_prop

private lemma e4Wing_eqOn_left {x : ℝ} (hx : x ≤ 1 / 3) :
    e4Wing x = wPoly (1 / 3 - x) ∧ e4Wing1 x = -wPoly1 (1 / 3 - x) ∧
      e4Wing2 x = wPoly2 (1 / 3 - x) := by
  have hL : e4L x = 1 / 3 - x := max_eq_left (by linarith)
  have hR : e4R x = 0 := max_eq_right (by linarith)
  simp [e4Wing, e4Wing1, e4Wing2, hL, hR, wPoly, wPoly1, wPoly2]

private lemma e4Wing_eqOn_mid {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    e4Wing x = 0 ∧ e4Wing1 x = 0 ∧ e4Wing2 x = 0 := by
  have hL : e4L x = 0 := max_eq_right (by linarith)
  have hR : e4R x = 0 := max_eq_right (by linarith)
  simp [e4Wing, e4Wing1, e4Wing2, hL, hR, wPoly, wPoly1, wPoly2]

private lemma e4Wing_eqOn_right {x : ℝ} (hx : 2 / 3 ≤ x) :
    e4Wing x = wPoly (x - 2 / 3) ∧ e4Wing1 x = wPoly1 (x - 2 / 3) ∧
      e4Wing2 x = wPoly2 (x - 2 / 3) := by
  have hL : e4L x = 0 := max_eq_right (by linarith)
  have hR : e4R x = x - 2 / 3 := max_eq_left (by linarith)
  simp [e4Wing, e4Wing1, e4Wing2, hL, hR, wPoly, wPoly1, wPoly2]

private lemma e4Wing_hasDerivAt_off {x : ℝ} (hx : x ∉ ({1 / 3, 2 / 3} : Set ℝ)) :
    HasDerivAt e4Wing (e4Wing1 x) x ∧ HasDerivAt e4Wing1 (e4Wing2 x) x := by
  have hne1 : x ≠ 1 / 3 := fun h ↦ hx (Or.inl h)
  have hne2 : x ≠ 2 / 3 := fun h ↦ hx (Or.inr h)
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
  · have hmem : Iio (1 / 3 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hlt1
    have h0 : e4Wing =ᶠ[𝓝 x] (wPoly ∘ fun t : ℝ ↦ 1 / 3 - id t) :=
      Filter.eventually_of_mem hmem fun t ht ↦ (e4Wing_eqOn_left ht.le).1
    have h1 : e4Wing1 =ᶠ[𝓝 x] -(wPoly1 ∘ fun t : ℝ ↦ 1 / 3 - id t) :=
      Filter.eventually_of_mem hmem fun t ht ↦ (e4Wing_eqOn_left ht.le).2.1
    have h2 := (e4Wing_eqOn_left hlt1.le).2
    rw [h2.1, h2.2]
    have hu : HasDerivAt (fun t : ℝ ↦ 1 / 3 - id t) (-1) x :=
      (hasDerivAt_id x).const_sub (1 / 3 : ℝ)
    have hd0 : HasDerivAt (wPoly ∘ fun t : ℝ ↦ 1 / 3 - id t) (-wPoly1 (1 / 3 - x)) x :=
      ((hasDerivAt_wPoly (1 / 3 - x)).comp x hu).congr_deriv (by ring)
    have hd1 : HasDerivAt (-(wPoly1 ∘ fun t : ℝ ↦ 1 / 3 - id t)) (wPoly2 (1 / 3 - x)) x :=
      (((hasDerivAt_wPoly1 (1 / 3 - x)).comp x hu).neg).congr_deriv (by ring)
    exact ⟨hd0.congr_of_eventuallyEq h0, hd1.congr_of_eventuallyEq h1⟩
  · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
    · have hmem : Ioo (1 / 3 : ℝ) (2 / 3) ∈ 𝓝 x := Ioo_mem_nhds hgt1 hlt2
      have h0 : e4Wing =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem hmem fun t ht ↦ (e4Wing_eqOn_mid ht.1.le ht.2.le).1
      have h1 : e4Wing1 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem hmem fun t ht ↦ (e4Wing_eqOn_mid ht.1.le ht.2.le).2.1
      have h2 := (e4Wing_eqOn_mid hgt1.le hlt2.le).2
      rw [h2.1, h2.2]
      exact ⟨(hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0,
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h1⟩
    · have hmem : Ioi (2 / 3 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hgt2
      have h0 : e4Wing =ᶠ[𝓝 x] (wPoly ∘ fun t : ℝ ↦ id t - 2 / 3) :=
        Filter.eventually_of_mem hmem fun t ht ↦ (e4Wing_eqOn_right ht.le).1
      have h1 : e4Wing1 =ᶠ[𝓝 x] (wPoly1 ∘ fun t : ℝ ↦ id t - 2 / 3) :=
        Filter.eventually_of_mem hmem fun t ht ↦ (e4Wing_eqOn_right ht.le).2.1
      have h2 := (e4Wing_eqOn_right hgt2.le).2
      rw [h2.1, h2.2]
      have hu : HasDerivAt (fun t : ℝ ↦ id t - 2 / 3) 1 x :=
        (hasDerivAt_id x).sub_const (2 / 3 : ℝ)
      have hd0 : HasDerivAt (wPoly ∘ fun t : ℝ ↦ id t - 2 / 3) (wPoly1 (x - 2 / 3)) x :=
        ((hasDerivAt_wPoly (x - 2 / 3)).comp x hu).congr_deriv (by ring)
      have hd1 : HasDerivAt (wPoly1 ∘ fun t : ℝ ↦ id t - 2 / 3) (wPoly2 (x - 2 / 3)) x :=
        ((hasDerivAt_wPoly1 (x - 2 / 3)).comp x hu).congr_deriv (by ring)
      exact ⟨hd0.congr_of_eventuallyEq h0, hd1.congr_of_eventuallyEq h1⟩

private lemma e4Wing_nonneg_on_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ e4Wing x := by
  have hL0 : 0 ≤ e4L x := le_max_right _ _
  have hL1 : e4L x ≤ 1 / 3 := max_le (by linarith [hx.1]) (by norm_num)
  have hR0 : 0 ≤ e4R x := le_max_right _ _
  have hR1 : e4R x ≤ 1 / 3 := max_le (by linarith [hx.2]) (by norm_num)
  have hwL : 0 ≤ wPoly (e4L x) := by
    dsimp only [wPoly]; exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL0 3))
      (pow_nonneg (by linarith) 3)
  have hwR : 0 ≤ wPoly (e4R x) := by
    dsimp only [wPoly]; exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hR0 3))
      (pow_nonneg (by linarith) 3)
  exact add_nonneg hwL hwR

private def e4Sol (x : ℝ) : ℝ := 1 + e4G x
private def e4F (x : ℝ) : ℝ := 1 + e4G x + e4Wing x
private def e4F1 (x : ℝ) : ℝ := e4G1 x + e4Wing1 x
private def e4F2 (x : ℝ) : ℝ := e4G2 x + e4Wing2 x

private lemma e4F_cont : Continuous e4F :=
  (continuous_const.add e4G_cont).add e4Wing_cont

private lemma exists_e4Sol_sob :
    ∃ gStar : H2Interval 0 1,
      (h2ValL 0 1 gStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4Sol ∧
      (h2D1L 0 1 gStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4G1 ∧
      (h2D2L 0 1 gStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4G2 ∧
      (∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one gStar x = e4Sol x) ∧
      (∀ x : Icc (0 : ℝ) 1, h2DerivRepL zero_lt_one gStar x = e4G1 x) :=
  exists_h2_of_c2_off (continuous_const.add e4G_cont) e4G1_cont e4G2_cont fun x hx ↦
    ⟨((hasDerivAt_const x (1 : ℝ)).add (e4G_hasDerivAt_off hx).1).congr_deriv (by ring),
      (e4G_hasDerivAt_off hx).2⟩

private lemma exists_e4F_sob :
    ∃ fSob : H2Interval 0 1,
      (h2ValL 0 1 fSob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4F ∧
      (h2D1L 0 1 fSob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4F1 ∧
      (h2D2L 0 1 fSob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4F2 ∧
      (∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one fSob x = e4F x) ∧
      (∀ x : Icc (0 : ℝ) 1, h2DerivRepL zero_lt_one fSob x = e4F1 x) :=
  exists_h2_of_c2_off e4F_cont (e4G1_cont.add e4Wing1_cont) (e4G2_cont.add e4Wing2_cont)
    fun x hx ↦
      ⟨(((hasDerivAt_const x (1 : ℝ)).add (e4G_hasDerivAt_off hx).1).add
          (e4Wing_hasDerivAt_off hx).1).congr_deriv (by dsimp only [e4F1]; ring),
        (e4G_hasDerivAt_off hx).2.add (e4Wing_hasDerivAt_off hx).2⟩

private def e4F_sob : H2Interval 0 1 :=
  exists_e4F_sob.choose

private lemma e4F_sob_nonneg : 0 ≤ h2ValL 0 1 e4F_sob := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [exists_e4F_sob.choose_spec.1, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
    ae_restrict_mem measurableSet_Ioo] with x hx _ hxI
  have hx01 := Ioo_subset_Icc_self hxI
  have hf_ge1 : 1 ≤ e4F x := by
    dsimp only [e4F]
    linarith [(e4G_bounds x hx01).1, e4Wing_nonneg_on_Icc hx01]
  change 0 ≤ (h2ValL 0 1 e4F_sob : ℝ → ℝ) x
  dsimp only [e4F_sob]
  rw [hx]
  linarith

/-- Concrete `VariationalBaseline 0 1` constructed via `VariationalBaseline.ofH2Spectrum`
(`α ≡ 1`, `β ≡ 11664`, smooth `C²` spectrum `e4F ≥ 1 > 0` on `[0, 1]`, and clamped boundary
conditions `bc = h2ClampedTraceL zero_lt_one e4F_sob = ((1, 1), (0, 0))` satisfying `(\ref{con})`),
used to witness `dualOptSet = ∅` while satisfying all standing assumptions of the paper. -/
def erratum4Baseline : VariationalBaseline 0 1 :=
  VariationalBaseline.ofH2Spectrum zero_lt_one e4F_sob e4F_sob_nonneg
    (fun _ ↦ 1) 1 1 zero_lt_one aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (11664 : ℝ))
    (by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (11664 : ℝ)] with x hx
      rw [hx]
      norm_num)

private lemma erratum4Baseline_bc : erratum4Baseline.bc = ((1, 1), (0, 0)) := by
  change h2ClampedTraceL zero_lt_one e4F_sob = ((1, 1), (0, 0))
  have hs := exists_e4F_sob.choose_spec
  have hrep0 : ∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one e4F_sob x = e4F x := hs.2.2.2.1
  have hrep1 : ∀ x : Icc (0 : ℝ) 1, h2DerivRepL zero_lt_one e4F_sob x = e4F1 x := hs.2.2.2.2
  rw [h2ClampedTraceL_apply, h2TraceValL_eq_pair, h2TraceDerivL_eq_pair, hrep0, hrep0, hrep1, hrep1]
  have hL0 := e4G_eqOn_left (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hWL0 := e4Wing_eqOn_left (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hR1 := e4G_eqOn_right (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hWR1 := e4Wing_eqOn_right (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have he0 : e4F 0 = 1 ∧ e4F1 0 = 0 := by
    simp only [e4F, e4F1, hL0.1, hL0.2.1, hWL0.1, hWL0.2.1]
    norm_num [e4P, e4P1, wPoly, wPoly1]
  have he1 : e4F 1 = 1 ∧ e4F1 1 = 0 := by
    simp only [e4F, e4F1, hR1.1, hR1.2.1, hWR1.1, hWR1.2.1]
    norm_num [e4Q, e4Q1, wPoly, wPoly1]
  simp [he0.1, he0.2, he1.1, he1.2]

private lemma ac_interval_of_hasDerivAt {f f' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b :=
  ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    hf.continuousOn countable_empty (fun t _ ↦ hd t) (hf'.intervalIntegrable a b)

private lemma e4_euler_identity {gStar : H2Interval 0 1}
    (hg2 : (h2D2L 0 1 gStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4G2)
    {v : H2Interval 0 1} (hv : v ∈ clampedSet zero_lt_one ((0, 0), (0, 0))) :
    let v₀ : ℝ → ℝ := fun t ↦ h2RepL zero_lt_one v (projIcc 0 1 zero_le_one t)
    2 * erratum4Baseline.curvatureBilin gStar v - ⟪erratum4Baseline.β, h2ValL 0 1 v⟫ =
      -1296 * v₀ (1 / 3) - 1296 * v₀ (2 / 3) - 11664 * ∫ t in (1 / 3 : ℝ)..(2 / 3), v₀ t := by
  intro v₀
  let v₁ : ℝ → ℝ := fun t ↦ h2DerivRepL zero_lt_one v (projIcc 0 1 zero_le_one t)
  rw [mem_clampedSet_iff, h2ClampedTraceL_apply, h2TraceValL_eq_pair, h2TraceDerivL_eq_pair] at hv
  have hv_0 : h2RepL zero_lt_one v ⟨0, by norm_num⟩ = 0 := congrArg (fun p ↦ p.1.1) hv
  have hv_1 : h2RepL zero_lt_one v ⟨1, by norm_num⟩ = 0 := congrArg (fun p ↦ p.1.2) hv
  have hv1_0 : h2DerivRepL zero_lt_one v ⟨0, by norm_num⟩ = 0 := congrArg (fun p ↦ p.2.1) hv
  have hv1_1 : h2DerivRepL zero_lt_one v ⟨1, by norm_num⟩ = 0 := congrArg (fun p ↦ p.2.2) hv
  have hv₀_0 : v₀ 0 = 0 := by
    dsimp only [v₀]; rw [projIcc_of_mem zero_le_one (by norm_num)]; exact hv_0
  have hv₀_1 : v₀ 1 = 0 := by
    dsimp only [v₀]; rw [projIcc_of_mem zero_le_one (by norm_num)]; exact hv_1
  have hv₁_0 : v₁ 0 = 0 := by
    dsimp only [v₁]; rw [projIcc_of_mem zero_le_one (by norm_num)]; exact hv1_0
  have hv₁_1 : v₁ 1 = 0 := by
    dsimp only [v₁]; rw [projIcc_of_mem zero_le_one (by norm_num)]; exact hv1_1
  have hv₀_ac : AbsolutelyContinuousOnInterval v₀ 0 1 := by
    let v1_w1 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrderL 1 v
    have hrep0 : h2RepL zero_lt_one v =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one v1_w1 := rfl
    simpa only [v₀, hrep0] using
      TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one v1_w1
  have hv₁_ac : AbsolutelyContinuousOnInterval v₁ 0 1 := by
    have hdef : h2DerivRepL zero_lt_one v =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.derivW1pL 0 1 2 v) :=
      TauCeti.Wkp.derivIntervalRepresentativeL_def zero_lt_one v
    simpa only [v₁, hdef] using
      TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.derivW1pL 0 1 2 v)
  have hv₀_der : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v₀ (v₁ x) x := fun x hx ↦ by
    simpa only [v₀, v₁, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)] using
      hasDerivAt_h2RepL zero_lt_one v hx
  have hv₁_der : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt v₁ (h2D2L 0 1 v t) t := by
    have hdef : h2DerivRepL zero_lt_one v =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.derivW1pL 0 1 2 v) :=
      TauCeti.Wkp.derivIntervalRepresentativeL_def zero_lt_one v
    have hae := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.derivW1pL 0 1 2 v)
    filter_upwards [hae] with t ht hmem
    have hpt := ht hmem
    rw [← hdef, ← h2D2L_apply] at hpt
    exact hpt
  have hv₀_cont : Continuous v₀ := (h2RepL zero_lt_one v).continuous.comp continuous_projIcc
  have hv₁_cont : Continuous v₁ :=
    (h2DerivRepL zero_lt_one v).continuous.comp continuous_projIcc
  have hp2_cont : Continuous e4P2 := by unfold e4P2; fun_prop
  have hp3_cont : Continuous e4P3 := by unfold e4P3; fun_prop
  have hq2_cont : Continuous e4Q2 := by unfold e4Q2; fun_prop
  have hq3_cont : Continuous e4Q3 := by unfold e4Q3; fun_prop
  have hp2_ac : AbsolutelyContinuousOnInterval e4P2 0 (1 / 3) :=
    ac_interval_of_hasDerivAt hp2_cont hp3_cont hasDerivAt_e4P2 0 (1 / 3)
  have hp3_ac : AbsolutelyContinuousOnInterval e4P3 0 (1 / 3) :=
    ac_interval_of_hasDerivAt hp3_cont continuous_const hasDerivAt_e4P3 0 (1 / 3)
  have hq2_ac : AbsolutelyContinuousOnInterval e4Q2 (2 / 3) 1 :=
    ac_interval_of_hasDerivAt hq2_cont hq3_cont hasDerivAt_e4Q2 (2 / 3) 1
  have hq3_ac : AbsolutelyContinuousOnInterval e4Q3 (2 / 3) 1 :=
    ac_interval_of_hasDerivAt hq3_cont continuous_const hasDerivAt_e4Q3 (2 / 3) 1
  have hsub0 : uIcc (0 : ℝ) (1 / 3) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (by norm_num)
  have hsub2 : uIcc (2 / 3 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (by norm_num)
  have hibp_L1 : ∫ t in (0 : ℝ)..(1 / 3), e4P2 t * h2D2L 0 1 v t =
      -∫ t in (0 : ℝ)..(1 / 3), e4P3 t * v₁ t := by
    have h0 := hp2_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hv₁_ac.mono hsub0)
      (Eventually.of_forall fun t _ ↦ hasDerivAt_e4P2 t)
      (by
        filter_upwards [hv₁_der] with t ht hmem
        rw [uIoc_of_le (by norm_num)] at hmem
        exact ht (by rw [uIoc_of_le zero_le_one]; exact ⟨hmem.1, hmem.2.trans (by norm_num)⟩))
    have hp2_t : e4P2 (1 / 3) = 0 := by norm_num [e4P2]
    rw [hp2_t, zero_mul, hv₁_0, mul_zero, sub_self, zero_sub] at h0
    exact h0
  have hibp_L2 : ∫ t in (0 : ℝ)..(1 / 3), e4P3 t * v₁ t =
      648 * v₀ (1 / 3) - ∫ t in (0 : ℝ)..(1 / 3), 5832 * v₀ t := by
    have h0 := hp3_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hv₀_ac.mono hsub0)
      (Eventually.of_forall fun t _ ↦ hasDerivAt_e4P3 t)
      (Eventually.of_forall fun t ht ↦ hv₀_der t (by
        rw [uIoc_of_le (by norm_num)] at ht; exact ⟨ht.1, ht.2.trans_lt (by norm_num)⟩))
    have hp3_t : e4P3 (1 / 3) = 648 := by norm_num [e4P3]
    rw [hp3_t, hv₀_0, mul_zero, sub_zero] at h0
    exact h0
  have hibp_R1 : ∫ t in (2 / 3 : ℝ)..1, e4Q2 t * h2D2L 0 1 v t =
      -∫ t in (2 / 3 : ℝ)..1, e4Q3 t * v₁ t := by
    have h0 := hq2_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hv₁_ac.mono hsub2)
      (Eventually.of_forall fun t _ ↦ hasDerivAt_e4Q2 t)
      (by
        filter_upwards [hv₁_der] with t ht hmem
        rw [uIoc_of_le (by norm_num)] at hmem
        exact ht (by
          rw [uIoc_of_le zero_le_one]
          exact ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans_lt hmem.1, hmem.2⟩))
    have hq2_t : e4Q2 (2 / 3) = 0 := by norm_num [e4Q2]
    rw [hv₁_1, mul_zero, hq2_t, zero_mul, sub_self, zero_sub] at h0
    exact h0
  have hibp_R2 : ∫ t in (2 / 3 : ℝ)..1, e4Q3 t * v₁ t =
      648 * v₀ (2 / 3) - ∫ t in (2 / 3 : ℝ)..1, 5832 * v₀ t := by
    have h0 := hq3_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hv₀_ac.mono hsub2)
      (Eventually.of_forall fun t _ ↦ hasDerivAt_e4Q3 t)
      (by
        filter_upwards [volume.ae_ne (1 : ℝ)] with t ht1 hmem
        rw [uIoc_of_le (by norm_num)] at hmem
        exact hv₀_der t ⟨(by norm_num : (0 : ℝ) < 2 / 3).trans hmem.1,
          lt_of_le_of_ne hmem.2 ht1⟩)
    have hq3_t : e4Q3 (2 / 3) = -648 := by norm_num [e4Q3]
    rw [hv₀_1, mul_zero, hq3_t, zero_sub, neg_mul, neg_neg] at h0
    have h0' : ∫ t in (2 / 3 : ℝ)..1, e4Q3 t * v₁ t =
        648 * v₀ (2 / 3) - ∫ t in (2 / 3 : ℝ)..1, 5832 * v₀ t := by linarith
    exact h0'
  have hint_full : IntervalIntegrable (fun t ↦ e4G2 t * h2D2L 0 1 v t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hmul := erratum4Baseline.integrable_α_mul (h2D2L 0 1 gStar) (h2D2L 0 1 v)
    refine hmul.congr ?_
    filter_upwards [hg2] with x hx
    change (1 : ℝ) * (h2D2L 0 1 gStar x * h2D2L 0 1 v x) = e4G2 x * h2D2L 0 1 v x
    rw [one_mul, hx]
  have hint_01 : IntervalIntegrable (fun t ↦ e4G2 t * h2D2L 0 1 v t) volume 0 (1 / 3) :=
    hint_full.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
                           exact Icc_subset_Icc_right (by norm_num))
  have hint_12 : IntervalIntegrable (fun t ↦ e4G2 t * h2D2L 0 1 v t) volume (1 / 3) (2 / 3) :=
    hint_full.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
                           exact Icc_subset_Icc (by norm_num) (by norm_num))
  have hint_23 : IntervalIntegrable (fun t ↦ e4G2 t * h2D2L 0 1 v t) volume (2 / 3) 1 :=
    hint_full.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
                           exact Icc_subset_Icc_left (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_01.trans hint_12) hint_23
  have hcurv : erratum4Baseline.curvatureBilin gStar v =
      ∫ t in (0 : ℝ)..1, e4G2 t * h2D2L 0 1 v t := by
    rw [VariationalBaseline.curvatureBilin_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg2] with x hx
    change (1 : ℝ) * (h2D2L 0 1 gStar x * h2D2L 0 1 v x) = e4G2 x * h2D2L 0 1 v x
    rw [one_mul, hx]
  have hL_eq : ∫ t in (0 : ℝ)..(1 / 3), e4G2 t * h2D2L 0 1 v t =
      ∫ t in (0 : ℝ)..(1 / 3), e4P2 t * h2D2L 0 1 v t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [(e4G_eqOn_left ht.2).2.2]
  have hM_eq : ∫ t in (1 / 3 : ℝ)..(2 / 3), e4G2 t * h2D2L 0 1 v t = 0 := by
    have h0 : ∫ t in (1 / 3 : ℝ)..(2 / 3), e4G2 t * h2D2L 0 1 v t =
        ∫ _ in (1 / 3 : ℝ)..(2 / 3), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le (by norm_num)] at ht
      rw [(e4G_eqOn_mid ht.1.le ht.2).2.2, zero_mul]
    rw [h0, intervalIntegral.integral_zero]
  have hR_eq : ∫ t in (2 / 3 : ℝ)..1, e4G2 t * h2D2L 0 1 v t =
      ∫ t in (2 / 3 : ℝ)..1, e4Q2 t * h2D2L 0 1 v t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [(e4G_eqOn_right ht.1.le).2.2]
  have hv_int_01 : IntervalIntegrable v₀ volume 0 (1 / 3) := hv₀_cont.intervalIntegrable _ _
  have hv_int_12 : IntervalIntegrable v₀ volume (1 / 3) (2 / 3) := hv₀_cont.intervalIntegrable _ _
  have hv_int_23 : IntervalIntegrable v₀ volume (2 / 3) 1 := hv₀_cont.intervalIntegrable _ _
  have hv_split := intervalIntegral.integral_add_adjacent_intervals hv_int_01 hv_int_12
  have hv_split2 :=
    intervalIntegral.integral_add_adjacent_intervals (hv_int_01.trans hv_int_12) hv_int_23
  have hbeta : ⟪erratum4Baseline.β, h2ValL 0 1 v⟫ = 11664 * ∫ t in (0 : ℝ)..1, v₀ t := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (11664 : ℝ),
      h2ValL_ae_eq_h2RepL zero_lt_one v] with t hbt hvt
    dsimp only [v₀]
    change ⟪(MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (11664 : ℝ) : ℝ → ℝ) t,
      h2ValL 0 1 v t⟫ = _
    rw [RCLike.inner_apply, conj_trivial, hbt, Function.const_apply, hvt, mul_comm]
  have hmul_01 : ∫ t in (0 : ℝ)..(1 / 3), (5832 : ℝ) * v₀ t =
      5832 * ∫ t in (0 : ℝ)..(1 / 3), v₀ t := intervalIntegral.integral_const_mul 5832 v₀
  have hmul_23 : ∫ t in (2 / 3 : ℝ)..1, (5832 : ℝ) * v₀ t =
      5832 * ∫ t in (2 / 3 : ℝ)..1, v₀ t := intervalIntegral.integral_const_mul 5832 v₀
  linarith

private lemma h2RepL_le_e4F_of_le_f {w : H2Interval 0 1}
    (hw : h2ValL 0 1 w ≤ erratum4Baseline.f) :
    ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1), h2RepL zero_lt_one w ⟨x, hx⟩ ≤ e4F x := by
  intro x hx
  by_contra hlt
  have hlt' : e4F x < h2RepL zero_lt_one w ⟨x, hx⟩ := lt_of_not_ge hlt
  let φ : ℝ → ℝ := fun t ↦ h2RepL zero_lt_one w (projIcc 0 1 zero_le_one t)
  have hcont : Continuous φ := (h2RepL zero_lt_one w).continuous.comp continuous_projIcc
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {t | e4F t < φ t}) :=
    isOpen_Ioo.inter (isOpen_lt e4F_cont hcont)
  have hne : (Ioo (0 : ℝ) 1 ∩ {t | e4F t < φ t}).Nonempty := by
    have hφx : e4F x < φ x := by simpa only [φ, projIcc_of_mem zero_le_one hx] using hlt'
    have hnhds : {t | e4F t < φ t} ∈ 𝓝 x := (isOpen_lt e4F_cont hcont).mem_nhds hφx
    have hx_clo : x ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_lt_one.ne]; exact hx
    obtain ⟨t, ht1, ht2⟩ := mem_closure_iff_nhds.1 hx_clo _ hnhds
    exact ⟨t, ht2, ht1⟩
  have hpos : 0 < volume (Ioo (0 : ℝ) 1 ∩ {t | e4F t < φ t}) := hopen.measure_pos volume hne
  have hae : φ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (h2ValL 0 1 w : ℝ → ℝ) :=
    (h2ValL_ae_eq_h2RepL zero_lt_one w).symm
  have hle_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), φ t ≤ e4F t := by
    filter_upwards [hae, (Lp.coeFn_le _ _).2 hw, exists_e4F_sob.choose_spec.1] with t ht1 ht2 hft
    change (h2ValL 0 1 w : ℝ → ℝ) t ≤ (h2ValL 0 1 e4F_sob : ℝ → ℝ) t at ht2
    dsimp only [e4F_sob] at ht2
    rw [ht1]
    exact ht2.trans_eq hft
  have hzero : volume (Ioo (0 : ℝ) 1 ∩ {t | e4F t < φ t}) = 0 := by
    have hvol : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ¬ (e4F t < φ t) := by
      filter_upwards [hle_ae] with t ht
      exact not_lt.2 ht
    have hmeas : (volume.restrict (Ioo (0 : ℝ) 1)) {t | e4F t < φ t} = 0 := by
      simpa only [not_not] using ae_iff.1 hvol
    rwa [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hmeas
  exact hpos.ne' hzero

private lemma h2RepL_le_two_on_mid_of_le_f {w : H2Interval 0 1}
    (hw : h2ValL 0 1 w ≤ erratum4Baseline.f)
    {x : ℝ} (hx : x ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    h2RepL zero_lt_one w ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩ ≤ 2 := by
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle := h2RepL_le_e4F_of_le_f hw x hx01
  have hmid : e4F x = 2 := by
    dsimp only [e4F]
    rw [(e4G_eqOn_mid hx.1 hx.2).1, (e4Wing_eqOn_mid hx.1 hx.2).1]
    norm_num
  linarith

private lemma erratum4_primalMinimizer_eq :
    ∃ gStar ∈ erratum4Baseline.feasibleSet,
      gStar = erratum4Baseline.primalMinimizer ∧
      (h2D2L 0 1 gStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4G2 := by
  obtain ⟨gStar, hv0, _, hv2, hrep0, hrep1⟩ := exists_e4Sol_sob
  have hg_clamped : gStar ∈ clampedSet zero_lt_one erratum4Baseline.bc := by
    rw [mem_clampedSet_iff, erratum4Baseline_bc, h2ClampedTraceL_apply, h2TraceValL_eq_pair,
      h2TraceDerivL_eq_pair, hrep0, hrep0, hrep1, hrep1]
    have h0 : e4Sol 0 = 1 ∧ e4G1 0 = 0 := by
      have h0L := e4G_eqOn_left (by norm_num : (0 : ℝ) ≤ 1 / 3)
      dsimp only [e4Sol]
      rw [h0L.1, h0L.2.1]
      exact ⟨by norm_num [e4P], by norm_num [e4P1]⟩
    have h1 : e4Sol 1 = 1 ∧ e4G1 1 = 0 := by
      have h1R := e4G_eqOn_right (by norm_num : (2 / 3 : ℝ) ≤ 1)
      dsimp only [e4Sol]
      rw [h1R.1, h1R.2.1]
      exact ⟨by norm_num [e4Q], by norm_num [e4Q1]⟩
    simp [h0.1, h0.2, h1.1, h1.2]
  have hg_nn : 0 ≤ h2ValL 0 1 gStar := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hv0, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    have hx0 := (e4G_bounds x (Ioo_subset_Icc_self hxI)).1
    dsimp only [e4Sol] at hx
    change (0 : ℝ) ≤ (h2ValL 0 1 gStar : ℝ → ℝ) x
    rw [hx]
    linarith
  have hg_lef : h2ValL 0 1 gStar ≤ erratum4Baseline.f := by
    rw [← Lp.coeFn_le]
    filter_upwards [hv0, exists_e4F_sob.choose_spec.1,
      ae_restrict_mem measurableSet_Ioo] with x hx hf hxI
    change (h2ValL 0 1 gStar : ℝ → ℝ) x ≤ (h2ValL 0 1 e4F_sob : ℝ → ℝ) x
    dsimp only [e4F_sob]
    rw [hx, hf]
    dsimp only [e4Sol, e4F]
    linarith [e4Wing_nonneg_on_Icc (Ioo_subset_Icc_self hxI)]
  have hg_feas : gStar ∈ erratum4Baseline.feasibleSet := ⟨hg_clamped, hg_nn, hg_lef⟩
  have hmin : IsMinOn erratum4Baseline.primalObj erratum4Baseline.feasibleSet gStar := by
    intro w hw
    change erratum4Baseline.primalObj gStar ≤ erratum4Baseline.primalObj w
    have hw_clamped : w ∈ clampedSet zero_lt_one erratum4Baseline.bc := hw.1
    set v : H2Interval 0 1 := w - gStar
    have hv_clamped : v ∈ clampedSet zero_lt_one ((0, 0), (0, 0)) := by
      rw [mem_clampedSet_iff, map_sub]
      rw [mem_clampedSet_iff] at hg_clamped hw_clamped
      rw [hw_clamped, hg_clamped, sub_self]
      rfl
    have hid := e4_euler_identity hv2 hv_clamped
    have hw_eq : gStar + (1 : ℝ) • v = w := by simp [v]
    have hquad := erratum4Baseline.clampedQuadratic_add_smul_sub erratum4Baseline.β gStar v 1
    rw [hw_eq, one_mul, one_pow, one_mul, ← VariationalBaseline.primalObj_eq_clampedQuadratic,
      ← VariationalBaseline.primalObj_eq_clampedQuadratic] at hquad
    have hcurv_nn : 0 ≤ erratum4Baseline.curvatureBilin v v :=
      erratum4Baseline.curvatureBilin_nonneg v
    have hv_mid_le : ∀ x ∈ Icc (1 / 3 : ℝ) (2 / 3),
        h2RepL zero_lt_one v (projIcc 0 1 zero_le_one x) ≤ 0 := by
      intro x hx
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [projIcc_of_mem zero_le_one hx01]
      have hlin : h2RepL zero_lt_one (w - gStar) ⟨x, hx01⟩ =
          h2RepL zero_lt_one w ⟨x, hx01⟩ - h2RepL zero_lt_one gStar ⟨x, hx01⟩ := by
        rw [map_sub]; rfl
      change h2RepL zero_lt_one (w - gStar) ⟨x, hx01⟩ ≤ 0
      rw [hlin, hrep0 ⟨x, hx01⟩]
      dsimp only [e4Sol]
      rw [(e4G_eqOn_mid hx.1 hx.2).1]
      have hw2 := h2RepL_le_two_on_mid_of_le_f hw.2.2 hx
      linarith
    have hv_at13 : h2RepL zero_lt_one v (projIcc 0 1 zero_le_one (1 / 3)) ≤ 0 :=
      hv_mid_le (1 / 3) ⟨le_rfl, by norm_num⟩
    have hv_at23 : h2RepL zero_lt_one v (projIcc 0 1 zero_le_one (2 / 3)) ≤ 0 :=
      hv_mid_le (2 / 3) ⟨by norm_num, le_rfl⟩
    have hv_cont : Continuous (fun t : ℝ ↦ h2RepL zero_lt_one v (projIcc 0 1 zero_le_one t)) :=
      (h2RepL zero_lt_one v).continuous.comp continuous_projIcc
    have hv_int_le : ∫ t in (1 / 3 : ℝ)..(2 / 3),
        h2RepL zero_lt_one v (projIcc 0 1 zero_le_one t) ≤ 0 :=
      (intervalIntegral.integral_mono_on (by norm_num) (hv_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht ↦ hv_mid_le t ht).trans_eq intervalIntegral.integral_zero
    dsimp only at hid
    linarith
  exact ⟨gStar, hg_feas, erratum4Baseline.existsUnique_primalMinimizer.unique
    ⟨hg_feas, hmin⟩
    ⟨erratum4Baseline.primalMinimizer_mem_feasibleSet, erratum4Baseline.isMinOn_primalMinimizer⟩,
    hv2⟩

private def e4Bump (r x : ℝ) : ℝ :=
  (max (1 - ((x - 1 / 3) / r) ^ 2) 0) ^ 3

private def e4Bump1 (r x : ℝ) : ℝ :=
  (-6 * (x - 1 / 3) / r ^ 2) * (max (1 - ((x - 1 / 3) / r) ^ 2) 0) ^ 2

private def e4Bump2 (r x : ℝ) : ℝ :=
  (6 / r ^ 2) * (max (1 - ((x - 1 / 3) / r) ^ 2) 0) * (5 * ((x - 1 / 3) / r) ^ 2 - 1)

private lemma e4Bump_cont (r : ℝ) : Continuous (e4Bump r) := by
  unfold e4Bump; fun_prop

private lemma e4Bump1_cont (r : ℝ) : Continuous (e4Bump1 r) := by
  unfold e4Bump1; fun_prop

private lemma e4Bump2_cont (r : ℝ) : Continuous (e4Bump2 r) := by
  unfold e4Bump2; fun_prop

private lemma e4Bump_hasDerivAt_off {r : ℝ} (hr : 0 < r) {x : ℝ}
    (hx : x ∉ ({1 / 3 - r, 1 / 3 + r} : Set ℝ)) :
    HasDerivAt (e4Bump r) (e4Bump1 r x) x ∧ HasDerivAt (e4Bump1 r) (e4Bump2 r x) x := by
  have hneL : x ≠ 1 / 3 - r := fun h ↦ hx (Or.inl h)
  have hneR : x ≠ 1 / 3 + r := fun h ↦ hx (Or.inr h)
  rcases lt_or_gt_of_ne hneL with hltL | hgtL
  · have hmem : Iio (1 / 3 - r) ∈ 𝓝 x := Iio_mem_nhds hltL
    have hout : ∀ t ∈ Iio (1 / 3 - r), 1 - ((t - 1 / 3) / r) ^ 2 ≤ 0 := by
      intro t ht
      have hs : (t - 1 / 3) / r < -1 := by rw [div_lt_iff₀ hr]; linarith [mem_Iio.1 ht]
      have hsq : 1 ≤ ((t - 1 / 3) / r) ^ 2 := by nlinarith
      linarith
    have h0 : e4Bump r =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun t ht ↦ by
      change e4Bump r t = 0
      rw [e4Bump, max_eq_right (hout t ht)]
      ring
    have h1 : e4Bump1 r =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun t ht ↦ by
      change e4Bump1 r t = 0
      rw [e4Bump1, max_eq_right (hout t ht)]
      ring
    have h2 : e4Bump1 r x = 0 := by
      rw [e4Bump1, max_eq_right (hout x hltL)]
      ring
    have h3 : e4Bump2 r x = 0 := by
      rw [e4Bump2, max_eq_right (hout x hltL)]
      ring
    rw [h2, h3]
    exact ⟨(hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0,
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h1⟩
  · rcases lt_or_gt_of_ne hneR with hltR | hgtR
    · have hmem : Ioo (1 / 3 - r) (1 / 3 + r) ∈ 𝓝 x := Ioo_mem_nhds hgtL hltR
      have hin : ∀ t ∈ Ioo (1 / 3 - r) (1 / 3 + r), 0 ≤ 1 - ((t - 1 / 3) / r) ^ 2 := by
        intro t ht
        have hlo : -1 < (t - 1 / 3) / r := by rw [lt_div_iff₀ hr]; linarith [ht.1]
        have hhi : (t - 1 / 3) / r < 1 := by rw [div_lt_iff₀ hr]; linarith [ht.2]
        have hsq : ((t - 1 / 3) / r) ^ 2 ≤ 1 := by nlinarith
        linarith
      let p0 : ℝ → ℝ := fun t ↦ (1 - ((t - 1 / 3) / r) ^ 2) ^ 3
      let p1 : ℝ → ℝ := fun t ↦ (-6 * (t - 1 / 3) / r ^ 2) * (1 - ((t - 1 / 3) / r) ^ 2) ^ 2
      let p2 : ℝ → ℝ := fun t ↦
        (6 / r ^ 2) * (1 - ((t - 1 / 3) / r) ^ 2) * (5 * ((t - 1 / 3) / r) ^ 2 - 1)
      have h0 : e4Bump r =ᶠ[𝓝 x] p0 := Filter.eventually_of_mem hmem fun t ht ↦ by
        rw [e4Bump, max_eq_left (hin t ht)]
      have h1 : e4Bump1 r =ᶠ[𝓝 x] p1 := Filter.eventually_of_mem hmem fun t ht ↦ by
        rw [e4Bump1, max_eq_left (hin t ht)]
      have hx_in : 0 ≤ 1 - ((x - 1 / 3) / r) ^ 2 := hin x ⟨hgtL, hltR⟩
      have he1 : e4Bump1 r x = p1 x := by
        rw [e4Bump1, max_eq_left hx_in]
      have he2 : e4Bump2 r x = p2 x := by
        rw [e4Bump2, max_eq_left hx_in]
      have hs : HasDerivAt (fun t ↦ (t - 1 / 3) / r) (1 / r) x :=
        ((hasDerivAt_id x).sub_const (1 / 3 : ℝ)).div_const r
      have hq : HasDerivAt (fun t ↦ 1 - ((t - 1 / 3) / r) ^ 2)
          (-2 * ((x - 1 / 3) / r) * (1 / r)) x := by
        have hs2 := hs.pow 2
        exact ((hasDerivAt_const x (1 : ℝ)).sub hs2).congr_deriv (by ring)
      have hp0_d : HasDerivAt p0 (p1 x) x := by
        have hp := hq.pow 3
        refine hp.congr_deriv ?_
        dsimp only [p1]
        simp only [div_eq_mul_inv, ← inv_pow]
        ring
      have hp1_d : HasDerivAt p1 (p2 x) x := by
        have hf1 : HasDerivAt (fun t ↦ -6 * (t - 1 / 3) / r ^ 2) (-6 / r ^ 2) x := by
          have hd := ((((hasDerivAt_id x).sub_const (1 / 3 : ℝ)).const_mul (-6 : ℝ)).div_const
            (r ^ 2))
          exact hd.congr_deriv (by ring)
        have hf2 : HasDerivAt (fun t ↦ (1 - ((t - 1 / 3) / r) ^ 2) ^ 2)
            (2 * (1 - ((x - 1 / 3) / r) ^ 2) * (-2 * ((x - 1 / 3) / r) * (1 / r))) x := by
          have hp := hq.pow 2
          exact hp.congr_deriv (by ring)
        refine (hf1.mul hf2).congr_deriv ?_
        dsimp only [p2]
        simp only [div_eq_mul_inv, ← inv_pow]
        ring
      rw [he1, he2]
      exact ⟨hp0_d.congr_of_eventuallyEq h0, hp1_d.congr_of_eventuallyEq h1⟩
    · have hmem : Ioi (1 / 3 + r) ∈ 𝓝 x := Ioi_mem_nhds hgtR
      have hout : ∀ t ∈ Ioi (1 / 3 + r), 1 - ((t - 1 / 3) / r) ^ 2 ≤ 0 := by
        intro t ht
        have hs : 1 < (t - 1 / 3) / r := by rw [lt_div_iff₀ hr]; linarith [mem_Ioi.1 ht]
        have hsq : 1 ≤ ((t - 1 / 3) / r) ^ 2 := by nlinarith
        linarith
      have h0 : e4Bump r =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun t ht ↦ by
        change e4Bump r t = 0
        rw [e4Bump, max_eq_right (hout t ht)]
        ring
      have h1 : e4Bump1 r =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun t ht ↦ by
        change e4Bump1 r t = 0
        rw [e4Bump1, max_eq_right (hout t ht)]
        ring
      have h2 : e4Bump1 r x = 0 := by
        rw [e4Bump1, max_eq_right (hout x hgtR)]
        ring
      have h3 : e4Bump2 r x = 0 := by
        rw [e4Bump2, max_eq_right (hout x hgtR)]
        ring
      rw [h2, h3]
      exact ⟨(hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0,
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h1⟩

private lemma exists_e4Bump_sob {r : ℝ} (hr : 0 < r) (hr6 : r ≤ 1 / 6) :
    ∃ b : H2Interval 0 1,
      b ∈ clampedSet zero_lt_one ((0, 0), (0, 0)) ∧
      (∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one b x = e4Bump r x) ∧
      (h2ValL 0 1 b : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4Bump r ∧
      ‖h2ValL 0 1 b‖ ^ 2 ≤ 2 * r := by
  have hs : ({1 / 3 - r, 1 / 3 + r} : Set ℝ).Countable :=
    (Set.toFinite ({1 / 3 - r, 1 / 3 + r} : Set ℝ)).countable
  have h0_ac : AbsolutelyContinuousOnInterval (e4Bump r) 0 1 :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (e4Bump_cont r).continuousOn hs
      (fun t ht ↦ (e4Bump_hasDerivAt_off hr ht.2).1)
      ((e4Bump1_cont r).intervalIntegrable 0 1)
  have h1_ac : AbsolutelyContinuousOnInterval (e4Bump1 r) 0 1 :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (e4Bump1_cont r).continuousOn hs
      (fun t ht ↦ (e4Bump_hasDerivAt_off hr ht.2).2)
      ((e4Bump2_cont r).intervalIntegrable 0 1)
  have hd0_ae : (deriv (e4Bump r)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4Bump1 r := by
    have hae : ∀ᵐ x ∂volume, x ∉ ({1 / 3 - r, 1 / 3 + r} : Set ℝ) := by
      filter_upwards [volume.ae_ne (1 / 3 - r), volume.ae_ne (1 / 3 + r)] with x h1 h2 hx
      exact hx.elim h1 h2
    filter_upwards [ae_restrict_of_ae hae] with x hx
    exact (e4Bump_hasDerivAt_off hr hx).1.deriv
  have hd1_ae : (deriv (e4Bump1 r)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4Bump2 r := by
    have hae : ∀ᵐ x ∂volume, x ∉ ({1 / 3 - r, 1 / 3 + r} : Set ℝ) := by
      filter_upwards [volume.ae_ne (1 / 3 - r), volume.ae_ne (1 / 3 + r)] with x h1 h2 hx
      exact hx.elim h1 h2
    filter_upwards [ae_restrict_of_ae hae] with x hx
    exact (e4Bump_hasDerivAt_off hr hx).2.deriv
  have hw0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ (e4Bump r) (e4Bump1 r) 1 :=
    h0_ac.hasWeakLineDerivOn.congr_ae_deriv hd0_ae
  have hw1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ (e4Bump1 r) (e4Bump2 r) 1 :=
    h1_ac.hasWeakLineDerivOn.congr_ae_deriv hd1_ae
  have hm0 : MemLp (e4Bump r) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (e4Bump_cont r).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm1 : MemLp (e4Bump1 r) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (e4Bump1_cont r).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm2 : MemLp (e4Bump2 r) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (e4Bump2_cont r).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨b, hv0, hv1, -⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hm0 hm1 hm2 hw0 hw1
  have hv0' : (h2ValL 0 1 b : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] e4Bump r := by
    rw [h2ValL_apply]; exact hv0
  let c0 : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ e4Bump r x.1, (e4Bump_cont r).comp continuous_subtype_val⟩
  let c1 : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ e4Bump1 r x.1, (e4Bump1_cont r).comp continuous_subtype_val⟩
  have hrep0 : ∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one b x = e4Bump r x := by
    let b1_w1 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrderL 1 b
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one b1_w1 = c0 := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
      have hval1 : TauCeti.W1p.value b1_w1 = TauCeti.Wkp.value 2 b := by
        dsimp only [b1_w1]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.value_lowerOrder_one]
      rw [hval1]
      refine hv0.trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
      rfl
    intro x
    have hrep0' : h2RepL zero_lt_one b = TauCeti.W1p.intervalRepresentativeL zero_lt_one b1_w1 :=
      rfl
    rw [hrep0', heq]
    rfl
  have hrep1 : ∀ x : Icc (0 : ℝ) 1, h2DerivRepL zero_lt_one b x = e4Bump1 r x := by
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.derivW1pL 0 1 2 b) = c1 := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_derivW1pL]
      refine hv1.trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
      rfl
    intro x
    have hdef : h2DerivRepL zero_lt_one b =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.derivW1pL 0 1 2 b) :=
      TauCeti.Wkp.derivIntervalRepresentativeL_def zero_lt_one b
    rw [hdef, heq]
    rfl
  have hzero0 : 1 - ((0 - 1 / 3) / r) ^ 2 ≤ 0 := by
    have hs0 : (0 - 1 / 3) / r ≤ -2 := by rw [div_le_iff₀ hr]; linarith
    nlinarith
  have hzero1 : 1 - ((1 - 1 / 3) / r) ^ 2 ≤ 0 := by
    have hs1 : 4 ≤ (1 - 1 / 3) / r := by rw [le_div_iff₀ hr]; linarith
    nlinarith
  have hclamped : b ∈ clampedSet zero_lt_one ((0, 0), (0, 0)) := by
    rw [mem_clampedSet_iff, h2ClampedTraceL_apply, h2TraceValL_eq_pair, h2TraceDerivL_eq_pair,
      hrep0, hrep0, hrep1, hrep1]
    simp only [e4Bump, e4Bump1, max_eq_right hzero0, max_eq_right hzero1]
    norm_num
  have hnorm_sq : ‖h2ValL 0 1 b‖ ^ 2 ≤ 2 * r := by
    have hsq := Lp.integral_norm_sq_eq_norm_sq (h2ValL 0 1 b)
    have hle_ind : ∫ t in (0 : ℝ)..1, e4Bump r t ^ 2 ≤
        ∫ t in (0 : ℝ)..1, Set.indicator (Icc (1 / 3 - r) (1 / 3 + r)) (fun _ ↦ (1 : ℝ)) t := by
      have hint_L : IntervalIntegrable (fun t ↦ e4Bump r t ^ 2) volume 0 1 :=
        ((e4Bump_cont r).pow 2).intervalIntegrable 0 1
      have hint_R : IntervalIntegrable
          (Set.indicator (Icc (1 / 3 - r) (1 / 3 + r)) (fun _ ↦ (1 : ℝ))) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact (integrableOn_const (C := (1 : ℝ)) (by simp)).indicator measurableSet_Icc
      refine intervalIntegral.integral_mono_on zero_le_one hint_L hint_R fun t _ ↦ ?_
      by_cases ht : t ∈ Icc (1 / 3 - r) (1 / 3 + r)
      · rw [Set.indicator_of_mem ht]
        have hm0 : 0 ≤ max (1 - ((t - 1 / 3) / r) ^ 2) 0 := le_max_right _ _
        have hm1 : max (1 - ((t - 1 / 3) / r) ^ 2) 0 ≤ 1 := by
          refine max_le ?_ zero_le_one
          linarith [sq_nonneg ((t - 1 / 3) / r)]
        have hp3 : e4Bump r t ≤ 1 := pow_le_one₀ hm0 hm1
        have hp0 : 0 ≤ e4Bump r t := pow_nonneg hm0 3
        nlinarith
      · rw [Set.indicator_of_notMem ht]
        have hout : 1 - ((t - 1 / 3) / r) ^ 2 ≤ 0 := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with hlt | hgt
          · have hs : (t - 1 / 3) / r < -1 := by rw [div_lt_iff₀ hr]; linarith
            nlinarith
          · have hs : 1 < (t - 1 / 3) / r := by rw [lt_div_iff₀ hr]; linarith
            nlinarith
        rw [e4Bump, max_eq_right hout]
        norm_num
    have hsplit : ∫ t in (0 : ℝ)..1,
        Set.indicator (Icc (1 / 3 - r) (1 / 3 + r)) (fun _ ↦ (1 : ℝ)) t = 2 * r := by
      have hsub : Icc (1 / 3 - r) (1 / 3 + r) ⊆ Ioc (0 : ℝ) 1 := by
        intro t ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub,
        setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    have heq_l2 : ∫ t in (0 : ℝ)..1, e4Bump r t ^ 2 = ‖h2ValL 0 1 b‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← hsq]
      refine integral_congr_ae ?_
      filter_upwards [hv0'] with t ht
      rw [ht, Real.norm_eq_abs, sq_abs]
    linarith
  exact ⟨b, hclamped, hrep0, hv0', hnorm_sq⟩

/-- **Erratum 4 (`main.tex:198, 421–545`, `ex_supplement.tex:171–176`)**: `erratum4Baseline`
is built via `VariationalBaseline.ofH2Spectrum` (`bc = h2ClampedTraceL zero_lt_one e4F_sob =
((1, 1), (0, 0))`, `f ≥ 1 > 0` on `[0, 1]`), satisfies every standing assumption of the paper
including `(\ref{con})`, has zero duality gap (`strongDuality_dualFun`), and obeys unconditional
dual objective convergence (`tendsto_dualFun_dualAscentSeq`) as well as strong primal convergence
of `dualSubproblemSol`, **yet its `L²` dual optimal set is empty (`dualOptSet = ∅`)**. -/
theorem erratum4_dualOptSet_empty :
    erratum4Baseline.dualOptSet = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro zStar hzStar
  obtain ⟨gStar, hg_feas, hg_min, hg2⟩ := erratum4_primalMinimizer_eq
  rw [erratum4Baseline.mem_dualOptSet_iff] at hzStar
  obtain ⟨hz_cone, hz_val⟩ := hzStar
  have hlag_le : erratum4Baseline.dualFun zStar ≤ erratum4Baseline.lagrangian gStar zStar :=
    erratum4Baseline.dualFun_le_lagrangian zStar hg_feas.1
  have hlag_le2 : erratum4Baseline.lagrangian gStar zStar ≤ erratum4Baseline.primalObj gStar :=
    erratum4Baseline.lagrangian_le_primalObj_of_feasible hg_feas hz_cone
  have hlag_eq : erratum4Baseline.lagrangian gStar zStar = erratum4Baseline.dualFun zStar := by
    rw [← hg_min] at hz_val
    linarith
  have hcurv0 : erratum4Baseline.curvatureBilin
      (gStar - erratum4Baseline.dualSubproblemSol zStar)
      (gStar - erratum4Baseline.dualSubproblemSol zStar) = 0 := by
    have hdiff := erratum4Baseline.clampedQuadratic_sub_min_eq
      (erratum4Baseline.dualTilt zStar) hg_feas.1
    rw [VariationalBaseline.lagrangian_eq_clampedQuadratic, VariationalBaseline.dualFun_def,
      VariationalBaseline.lagrangian_eq_clampedQuadratic] at hlag_eq
    change erratum4Baseline.clampedQuadratic (erratum4Baseline.dualTilt zStar) gStar -
        erratum4Baseline.clampedQuadratic (erratum4Baseline.dualTilt zStar)
          (erratum4Baseline.clampedQuadraticMin (erratum4Baseline.dualTilt zStar)) = _ at hdiff
    change _ = erratum4Baseline.clampedQuadratic (erratum4Baseline.dualTilt zStar)
        (erratum4Baseline.dualSubproblemSol zStar) - _ at hlag_eq
    have hsub : erratum4Baseline.dualSubproblemSol zStar =
        erratum4Baseline.clampedQuadraticMin (erratum4Baseline.dualTilt zStar) := rfl
    rw [hsub] at hlag_eq ⊢
    linarith
  have hg_sub_clamped : gStar - erratum4Baseline.dualSubproblemSol zStar ∈
      clampedSet zero_lt_one ((0, 0), (0, 0)) := by
    rw [mem_clampedSet_iff, map_sub]
    have h1 : h2ClampedTraceL zero_lt_one gStar = erratum4Baseline.bc :=
      (mem_clampedSet_iff _ _).1 hg_feas.1
    have h2 : h2ClampedTraceL zero_lt_one (erratum4Baseline.dualSubproblemSol zStar) =
        erratum4Baseline.bc :=
      (mem_clampedSet_iff _ _).1
        (erratum4Baseline.clampedQuadraticMin_mem_clampedSet (erratum4Baseline.dualTilt zStar))
    rw [h1, h2, sub_self]
    rfl
  have hcoerc := wirtinger_mul_norm_sq_le_h2D2L_sq zero_lt_one
    ((mem_clampedSet_iff _ _).1 hg_sub_clamped)
  have hlo := (erratum4Baseline.curvatureBilin_bounds
    (gStar - erratum4Baseline.dualSubproblemSol zStar)).1
  have hα0 : erratum4Baseline.α₀ = 1 := rfl
  rw [hα0, one_mul, hcurv0] at hlo
  have hnsq0 : wirtingerCoercivityConst 0 1 *
      ‖gStar - erratum4Baseline.dualSubproblemSol zStar‖ ^ 2 ≤ 0 := by linarith
  have hcw := wirtingerCoercivityConst_pos 0 1
  have hnorm0 : ‖gStar - erratum4Baseline.dualSubproblemSol zStar‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right hnsq0 hcw) (sq_nonneg _))
  have hg_eq_sub : gStar = erratum4Baseline.dualSubproblemSol zStar :=
    sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have heuler : ∀ v ∈ clampedSet zero_lt_one ((0, 0), (0, 0)),
      ⟪(WithLp.ofLp zStar).1 - (WithLp.ofLp zStar).2, h2ValL 0 1 v⟫ =
        1296 * h2RepL zero_lt_one v (projIcc 0 1 zero_le_one (1 / 3)) +
          1296 * h2RepL zero_lt_one v (projIcc 0 1 zero_le_one (2 / 3)) +
          11664 * ∫ t in (1 / 3 : ℝ)..(2 / 3),
            h2RepL zero_lt_one v (projIcc 0 1 zero_le_one t) := by
    intro v hv
    have hel := (erratum4Baseline.isMinOn_clampedQuadratic_iff_euler
      (erratum4Baseline.dualTilt zStar) hg_feas.1).1
      (hg_eq_sub ▸ erratum4Baseline.isMinOn_clampedQuadraticMin (erratum4Baseline.dualTilt zStar))
      v hv
    have htilt : ⟪erratum4Baseline.dualTilt zStar, h2ValL 0 1 v⟫ =
        ⟪erratum4Baseline.β, h2ValL 0 1 v⟫ -
          ⟪(WithLp.ofLp zStar).1 - (WithLp.ofLp zStar).2, h2ValL 0 1 v⟫ := by
      simp only [VariationalBaseline.dualTilt_def, inner_add_left, inner_sub_left]
      ring
    have hid := e4_euler_identity hg2 hv
    linarith
  set R : ℝ := ‖(WithLp.ofLp zStar).1 - (WithLp.ofLp zStar).2‖
  obtain ⟨n, hn⟩ := exists_nat_gt (R ^ 2 / (3 * 1296 ^ 2))
  let r : ℝ := (6 * ((n : ℝ) + 1))⁻¹
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr6 : r ≤ 1 / 6 := by
    have h6 : (6 : ℝ) ≤ 6 * ((n : ℝ) + 1) := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    dsimp only [r]
    exact (inv_anti₀ (by norm_num) h6).trans_eq (one_div 6).symm
  obtain ⟨b, hb_clamped, hb_rep, -, hb_norm⟩ := exists_e4Bump_sob hr_pos hr6
  have hb_at13 : h2RepL zero_lt_one b (projIcc 0 1 zero_le_one (1 / 3)) = 1 := by
    rw [projIcc_of_mem zero_le_one (by norm_num), hb_rep]
    norm_num [e4Bump]
  have hb_nonneg : ∀ t : ℝ, 0 ≤ h2RepL zero_lt_one b (projIcc 0 1 zero_le_one t) := by
    intro t
    rw [hb_rep]
    exact pow_nonneg (le_max_right _ _) 3
  have hb_int_nn : 0 ≤ ∫ t in (1 / 3 : ℝ)..(2 / 3),
      h2RepL zero_lt_one b (projIcc 0 1 zero_le_one t) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hb_nonneg t
  have hge1296 : (1296 : ℝ) ≤
      ⟪(WithLp.ofLp zStar).1 - (WithLp.ofLp zStar).2, h2ValL 0 1 b⟫ := by
    rw [heuler b hb_clamped, hb_at13]
    linarith [hb_nonneg (2 / 3)]
  have hcs : (1296 : ℝ) ≤ R * ‖h2ValL 0 1 b‖ :=
    hge1296.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  have hsq : (1296 : ℝ) ^ 2 ≤ R ^ 2 * (2 * r) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1296) hcs 2
    rw [mul_pow] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left hb_norm (sq_nonneg R))
  have hr_eq : 2 * r = (3 * ((n : ℝ) + 1))⁻¹ := by
    dsimp only [r]
    field_simp
    ring
  rw [hr_eq] at hsq
  have hmul : 3 * ((n : ℝ) + 1) * 1296 ^ 2 ≤ R ^ 2 := by
    have hpos : (0 : ℝ) < 3 * ((n : ℝ) + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsq hpos.le
    calc 3 * ((n : ℝ) + 1) * 1296 ^ 2
        ≤ 3 * ((n : ℝ) + 1) * (R ^ 2 * (3 * ((n : ℝ) + 1))⁻¹) := h1
      _ = R ^ 2 := by field_simp [hpos.ne']
  have hlt : R ^ 2 < 3 * ((n : ℝ) + 1) * 1296 ^ 2 := by
    have hpos : (0 : ℝ) < 3 * 1296 ^ 2 := by positivity
    have hn' := (div_lt_iff₀ hpos).1 hn
    nlinarith
  linarith

end Erratum4Counterexample

end Papers.arxiv_2601_01343

