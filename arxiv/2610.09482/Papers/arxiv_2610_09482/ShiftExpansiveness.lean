module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriel Lacerda, "Typical expansive measures for
infinite-dimensional maps", arXiv:2610.09482 (v1), https://arxiv.org/abs/2610.09482. Original paper
copyright (c) 2026 Gabriel Lacerda, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Dynamics.Topological.MeasureExpansive.Basic
public import Papers.arxiv_2610_09482.Defs

/-!
# Measure-Expansiveness of the Hilbert Cube Shift

This module formalizes the dynamical-ball sandwiching estimates and measure-expansiveness theorems
for the two-sided shift $\sigma$ on the Hilbert cube $\mathbf{Q} = [0, 1]^{\mathbb{Z}}$
(`ℤ → unitInterval`) and on general compact metric product shifts $X^{\mathbb{Z}}$.

Specifically, we prove:
1. Coordinate cylinder sandwiching of bi-infinite closed dynamical balls $\Gamma_\varepsilon(\xi)$
   on $\mathbf{Q}$
   (`Papers.«arxiv-2610.09482».hilbertCube_pi_Icc_div_three_subset_twoSidedBowenClosedBall`,
   `Papers.«arxiv-2610.09482».hilbertCube_twoSidedBowenClosedBall_subset_pi_Icc`,
   `Papers.«arxiv-2610.09482».hilbertCube_twoSidedBowenClosedBall_sandwiched`) and on
   $X^{\mathbb{Z}}$ for an
   arbitrary compact metric space $X$ equipped with `Dynamics.shiftWeightedMetricSpace X`, together
   with boundary sharpness of the closed-ball upper bound and recovery of classical topological
   two-sided expansivity when $X$ is finite.
2. Direct measure-expansiveness of $\sigma : \mathbf{Q} \simeq_t \mathbf{Q}$ with respect to the
   product Lebesgue measure $\mathfrak{L} = \mathrm{Leb}^{\mathbb{Z}}$ at every constant
   $\varepsilon \in (0, 1 / 2)$
   (`Papers.«arxiv-2610.09482».isMeasureExpansiveWith_hilbertCubeShift_lebesgue`,
   `Papers.«arxiv-2610.09482».isMeasureExpansive_hilbertCubeShift_lebesgue`) and with respect to the
   product measure
   $\mathfrak{N} = \nu^{\mathbb{Z}}$ of any Oxtoby–Ulam good measure $\nu$ on $[0, 1]$
   (`IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product`),
   plus invariance
   of measure-expansiveness across compatible metrics on compact spaces and the resulting
   infinite-dimensional compact witness admitting a full-support invariant expansive probability
   measure
   (`exists_infiniteDim_compact_homeomorph_invariant_fullSupport_expansiveMeasure`).
3. Measure-expansiveness for non-identically distributed infinite product measures
   $\mathfrak{N}_* = \bigotimes_{i \in \mathbb{Z}} \nu_i$ induced by an equicontinuous family of
   self-homeomorphisms of $[0, 1]$
   (`Papers.«arxiv-2610.09482».isMeasureExpansive_hilbertCubeShift_infinitePi_of_equicontinuous`),
   together with a
   concrete non-shift-invariant expansive probability measure for $\sigma$
   (`Papers.«arxiv-2610.09482».exists_isMeasureExpansive_hilbertCubeShift_not_measurePreserving`).

## Main declarations

- `Papers.«arxiv-2610.09482».unitInterval_closedBall_eq_Icc_slice`,
  `Papers.«arxiv-2610.09482».image_coe_unitInterval_Icc_slice`,
  `Papers.«arxiv-2610.09482».hilbertCube_pi_Icc_div_three_subset_twoSidedBowenClosedBall`,
  `Papers.«arxiv-2610.09482».hilbertCube_twoSidedBowenClosedBall_subset_pi_Icc`,
  `Papers.«arxiv-2610.09482».hilbertCube_twoSidedBowenClosedBall_sandwiched`,
  `Papers.«arxiv-2610.09482».hilbertCube_twoSidedBowenClosedBall_sandwiched_closedBall`.
- `Papers.«arxiv-2610.09482».shiftWeighted_pi_closedBall_div_three_subset_twoSidedBowenClosedBall`,
  `Papers.«arxiv-2610.09482».shiftWeighted_pi_ball_div_three_subset_twoSidedBowenClosedBall`,
  `Papers.«arxiv-2610.09482».shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall`,
  `Papers.«arxiv-2610.09482».exists_mem_twoSidedBowenClosedBall_notMem_pi_ball`,
  `Papers.«arxiv-2610.09482».not_hilbertCube_twoSidedBowenClosedBall_subset_pi_ball`,
  `exists_pos_twoSidedBowenClosedBall_shiftWeighted_eq_singleton_of_finite`,
  `Papers.«arxiv-2610.09482».isTwoSidedExpansive_twoSidedShift_shiftWeighted_of_finite`.
- `Papers.«arxiv-2610.09482».isMeasureExpansiveWith_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».isMeasureExpansive_hilbertCubeShift_lebesgue`,
  `IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product`,
  `IsMeasureExpansive.of_compactSpace_compatible_metric`,
  `Papers.«arxiv-2610.09482».isMeasureExpansive_iff_of_compactSpace_compatible_metric`,
  `Papers.«arxiv-2610.09482».isMeasureExpansive_hilbertCubeShift_of_compatible_metric`,
  `exists_infiniteDim_compact_homeomorph_invariant_fullSupport_expansiveMeasure`.
- `Papers.«arxiv-2610.09482».isMeasureExpansive_hilbertCubeShift_infinitePi_of_equicontinuous`,
  `Papers.«arxiv-2610.09482».exists_isMeasureExpansive_hilbertCubeShift_not_measurePreserving`.

## Source correspondence

Corresponds to Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*,
`arXiv:2610.09482v1`:

- Section 2, Lemma 2.1 (`\label{lemma:caracterization-epsilon-close-orbit}`):
  `Papers.«arxiv-2610.09482».unitInterval_closedBall_eq_Icc_slice`,
  `Papers.«arxiv-2610.09482».image_coe_unitInterval_Icc_slice`,
  `Papers.«arxiv-2610.09482».hilbertCube_pi_Icc_div_three_subset_twoSidedBowenClosedBall`,
  `Papers.«arxiv-2610.09482».hilbertCube_twoSidedBowenClosedBall_subset_pi_Icc`,
  `Papers.«arxiv-2610.09482».hilbertCube_twoSidedBowenClosedBall_sandwiched`,
  `Papers.«arxiv-2610.09482».hilbertCube_twoSidedBowenClosedBall_sandwiched_closedBall`.
- Section 2, Remark 2.1:
  `Papers.«arxiv-2610.09482».shiftWeighted_pi_closedBall_div_three_subset_twoSidedBowenClosedBall`,
  `Papers.«arxiv-2610.09482».shiftWeighted_pi_ball_div_three_subset_twoSidedBowenClosedBall`,
  `Papers.«arxiv-2610.09482».shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall`,
  `Papers.«arxiv-2610.09482».exists_mem_twoSidedBowenClosedBall_notMem_pi_ball`,
  `Papers.«arxiv-2610.09482».not_hilbertCube_twoSidedBowenClosedBall_subset_pi_ball`,
  `exists_pos_twoSidedBowenClosedBall_shiftWeighted_eq_singleton_of_finite`,
  `Papers.«arxiv-2610.09482».isTwoSidedExpansive_twoSidedShift_shiftWeighted_of_finite`.
- Section 1 and Section 2, Theorem A (`\label{theo:shift-map-measure-expansive}`, Parts 1 and 2):
  `Papers.«arxiv-2610.09482».isMeasureExpansiveWith_hilbertCubeShift_lebesgue`,
  `Papers.«arxiv-2610.09482».isMeasureExpansive_hilbertCubeShift_lebesgue`,
  `IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product`,
  `IsMeasureExpansive.of_compactSpace_compatible_metric`,
  `Papers.«arxiv-2610.09482».isMeasureExpansive_iff_of_compactSpace_compatible_metric`,
  `Papers.«arxiv-2610.09482».isMeasureExpansive_hilbertCubeShift_of_compatible_metric`,
  `exists_infiniteDim_compact_homeomorph_invariant_fullSupport_expansiveMeasure`.
- Section 2, Remark 2.2:
  `Papers.«arxiv-2610.09482».isMeasureExpansive_hilbertCubeShift_infinitePi_of_equicontinuous`,
  `Papers.«arxiv-2610.09482».exists_isMeasureExpansive_hilbertCubeShift_not_measurePreserving`.

## Formalization notes

- Formalization note on Section 2, Remark 2.1 (`arXiv:2610.09482v1`, lines 195–198): the displayed
  inclusion writes open coordinate balls
  $B_\varepsilon(x_i) = \{y \in X : d(x_i, y) < \varepsilon\}$ on the right-hand side of
  $\Gamma_\varepsilon(\hat{x}) \subseteq \bigotimes_{i \in \mathbb{Z}} B_\varepsilon(x_i)$, whereas
  $\Gamma_\varepsilon(\hat{x})$ is defined with the non-strict bound
  $\rho(\sigma^k(\hat{x}), \sigma^k(\hat{y})) \le \varepsilon$. At a single-coordinate boundary
  perturbation ($X = [0, 1]$, $\varepsilon = 1 / 2$, $\hat{x} = \xi_*$, $\eta_0 = 1 / 2$, and
  $\eta_i = 0$ for $i \ne 0$), one has $\eta \in \Gamma_{1 / 2}(\xi_*)$ while
  $d(\xi_{*, 0}, \eta_0) = 1 / 2$, so
  $\eta \notin \bigotimes_{i \in \mathbb{Z}} B_{1 / 2}(\xi_{*, i})$
  (`Papers.«arxiv-2610.09482».exists_mem_twoSidedBowenClosedBall_notMem_pi_ball`,
  `Papers.«arxiv-2610.09482».not_hilbertCube_twoSidedBowenClosedBall_subset_pi_ball`). Replacing the
  right-hand
  side by closed balls $\overline{B}_\varepsilon(x_i)$ restores the inclusion in full generality
  (`Papers.«arxiv-2610.09482».shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall`), matching
  Lemma 2.1 on
  $[0, 1]^{\mathbb{Z}}$.
-/

@[expose] public section

namespace Papers.arxiv_2610_09482

open Dynamics PaperLib.Dynamics Set Filter Topology MeasureTheory
open scoped Papers.arxiv_2610_09482 ENNReal unitInterval

/-! ### Section 1: Dynamical-ball sandwiching on weighted shifts and the Hilbert cube -/

section DynamicalBallSandwiching

private lemma hasSum_inv_two_pow_nat : HasSum (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) 2 := by
  simpa only [one_div, inv_pow] using hasSum_geometric_two

private lemma summable_inv_two_pow_int :
    Summable (fun i : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ i.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable,
    by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable⟩

private lemma tsum_inv_two_pow_int : (∑' i : ℤ, (1 : ℝ) / (2 : ℝ) ^ i.natAbs) = 3 := by
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable
  have hneg : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) := by
    have heq : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
        fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n + 1) := by
      funext n
      have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [hna]
    rw [heq]
    exact (summable_nat_add_iff 1).mpr hasSum_inv_two_pow_nat.summable
  rw [tsum_of_nat_of_neg_add_one (f := fun i : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ i.natAbs) hnat hneg]
  have h1 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) = 2 := by
    simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.tsum_eq
  have h2 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) = 1 := by
    have hshift : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := by
      funext n
      have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [hna, pow_succ']; ring
    rw [hshift, tsum_mul_left, hasSum_inv_two_pow_nat.tsum_eq]; norm_num
  rw [h1, h2]; norm_num

/-- On `unitInterval`, the closed metric ball `Metric.closedBall z r` coincides with the coordinate
interval slice `{u : unitInterval | (z : ℝ) - r ≤ (u : ℝ) ∧ (u : ℝ) ≤ (z : ℝ) + r}`. -/
theorem unitInterval_closedBall_eq_Icc_slice (z : unitInterval) (r : ℝ) :
    Metric.closedBall z r =
      {u : unitInterval | (z : ℝ) - r ≤ (u : ℝ) ∧ (u : ℝ) ≤ (z : ℝ) + r} := by
  ext u
  simp only [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le, Set.mem_ofPred_eq]
  constructor <;> intro h <;> constructor <;> linarith

/-- Coercing `{u : unitInterval | (z : ℝ) - r ≤ (u : ℝ) ∧ (u : ℝ) ≤ (z : ℝ) + r}` into `ℝ` yields
the intersection `[(z : ℝ) - r, (z : ℝ) + r] ∩ [0, 1]`. -/
theorem image_coe_unitInterval_Icc_slice (z : unitInterval) (r : ℝ) :
    (Subtype.val : unitInterval → ℝ) ''
      {u : unitInterval | (z : ℝ) - r ≤ (u : ℝ) ∧ (u : ℝ) ≤ (z : ℝ) + r} =
        Set.Icc ((z : ℝ) - r) ((z : ℝ) + r) ∩ Set.Icc 0 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc]
  refine ⟨?_, fun ⟨htr, ht01⟩ ↦ ⟨⟨t, ht01⟩, htr, rfl⟩⟩
  rintro ⟨u, hur, rfl⟩
  exact ⟨hur, u.2⟩

section CompactWeightedShift

variable (X : Type*) [MetricSpace X] [CompactSpace X]

attribute [local instance] shiftWeightedMetricSpace

/-- Over a compact metric space `X`, equipping `ℤ → X` with `Dynamics.shiftWeightedMetricSpace X`,
the infinite product of closed `(ε / 3)`-balls around the coordinates of `x` is contained in the
bi-infinite closed dynamical `ε`-ball `twoSidedBowenClosedBall (twoSidedShift X) ε x`. -/
theorem shiftWeighted_pi_closedBall_div_three_subset_twoSidedBowenClosedBall {ε : ℝ}
    (x : ℤ → X) :
    (Set.univ.pi fun i : ℤ ↦ Metric.closedBall (x i) (ε / 3)) ⊆
      twoSidedBowenClosedBall (twoSidedShift X) ε x := by
  intro y hy k
  change shiftWeightedDist ((twoSidedShift X ^ k) x) ((twoSidedShift X ^ k) y) ≤ ε
  have hterm : ∀ i : ℤ,
      dist (((twoSidedShift X ^ k) x) i) (((twoSidedShift X ^ k) y) i) / (2 : ℝ) ^ i.natAbs ≤
        (ε / 3) * ((1 : ℝ) / (2 : ℝ) ^ i.natAbs) := fun i ↦ by
    rw [twoSidedShift_zpow_apply, twoSidedShift_zpow_apply, dist_comm]
    have hyi : dist (y (i + k)) (x (i + k)) ≤ ε / 3 :=
      Metric.mem_closedBall.mp (hy (i + k) (Set.mem_univ _))
    calc dist (y (i + k)) (x (i + k)) / (2 : ℝ) ^ i.natAbs
        ≤ (ε / 3) / (2 : ℝ) ^ i.natAbs := div_le_div_of_nonneg_right hyi (by positivity)
      _ = (ε / 3) * ((1 : ℝ) / (2 : ℝ) ^ i.natAbs) := by ring
  calc shiftWeightedDist ((twoSidedShift X ^ k) x) ((twoSidedShift X ^ k) y)
      ≤ ∑' i : ℤ, (ε / 3) * ((1 : ℝ) / (2 : ℝ) ^ i.natAbs) :=
        (shiftWeightedDist_summable _ _).tsum_le_tsum hterm
          (summable_inv_two_pow_int.mul_left (ε / 3))
    _ = (ε / 3) * ∑' i : ℤ, (1 : ℝ) / (2 : ℝ) ^ i.natAbs := tsum_mul_left
    _ = ε := by rw [tsum_inv_two_pow_int]; ring

/-- Over a compact metric space `X`, equipping `ℤ → X` with `Dynamics.shiftWeightedMetricSpace X`,
the infinite product of open `(ε / 3)`-balls around the coordinates of `x` is contained in the
bi-infinite closed dynamical `ε`-ball `twoSidedBowenClosedBall (twoSidedShift X) ε x`. -/
theorem shiftWeighted_pi_ball_div_three_subset_twoSidedBowenClosedBall {ε : ℝ} (x : ℤ → X) :
    (Set.univ.pi fun i : ℤ ↦ Metric.ball (x i) (ε / 3)) ⊆
      twoSidedBowenClosedBall (twoSidedShift X) ε x :=
  (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall).trans
    (shiftWeighted_pi_closedBall_div_three_subset_twoSidedBowenClosedBall X x)

/-- Over a compact metric space `X`, equipping `ℤ → X` with `Dynamics.shiftWeightedMetricSpace X`,
the bi-infinite closed dynamical `ε`-ball `twoSidedBowenClosedBall (twoSidedShift X) ε x` is
contained in the infinite product of closed `ε`-balls around the coordinates of `x`. -/
theorem shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall {ε : ℝ} (x : ℤ → X) :
    twoSidedBowenClosedBall (twoSidedShift X) ε x ⊆
      Set.univ.pi fun i : ℤ ↦ Metric.closedBall (x i) ε := by
  intro y hy k _
  rw [Metric.mem_closedBall, dist_comm]
  have h0 := (div_two_pow_le_shiftWeightedDist ((twoSidedShift X ^ k) x)
    ((twoSidedShift X ^ k) y) 0).trans (hy k)
  simpa only [Int.natAbs_zero, pow_zero, div_one, twoSidedShift_zpow_apply, zero_add] using h0

end CompactWeightedShift

section HilbertCubeSandwich

attribute [local instance] hilbertCubeMetricSpace

/-- On the Hilbert cube `ℤ → unitInterval`, the coordinate product of closed `ε / 3`-slices around
`ξ` is contained in the bi-infinite closed dynamical ball
`twoSidedBowenClosedBall hilbertCubeShift ε ξ`. -/
theorem hilbertCube_pi_Icc_div_three_subset_twoSidedBowenClosedBall {ε : ℝ}
    (ξ : ℤ → unitInterval) :
    (Set.univ.pi fun i : ℤ ↦
      {u : unitInterval | (ξ i : ℝ) - ε / 3 ≤ (u : ℝ) ∧ (u : ℝ) ≤ (ξ i : ℝ) + ε / 3}) ⊆
        twoSidedBowenClosedBall hilbertCubeShift ε ξ := by
  have hpi : (Set.univ.pi fun i : ℤ ↦
      {u : unitInterval | (ξ i : ℝ) - ε / 3 ≤ (u : ℝ) ∧ (u : ℝ) ≤ (ξ i : ℝ) + ε / 3}) =
        Set.univ.pi fun i : ℤ ↦ Metric.closedBall (ξ i) (ε / 3) := by
    refine Set.pi_congr rfl fun i _ ↦ ?_
    rw [unitInterval_closedBall_eq_Icc_slice]
  rw [hpi, hilbertCubeShift_def]
  exact shiftWeighted_pi_closedBall_div_three_subset_twoSidedBowenClosedBall unitInterval ξ

/-- On the Hilbert cube `ℤ → unitInterval`, the bi-infinite closed dynamical ball
`twoSidedBowenClosedBall hilbertCubeShift ε ξ` is contained in the coordinate product of closed
`ε`-slices around `ξ`. -/
theorem hilbertCube_twoSidedBowenClosedBall_subset_pi_Icc {ε : ℝ} (ξ : ℤ → unitInterval) :
    twoSidedBowenClosedBall hilbertCubeShift ε ξ ⊆
      Set.univ.pi fun i : ℤ ↦
        {u : unitInterval | (ξ i : ℝ) - ε ≤ (u : ℝ) ∧ (u : ℝ) ≤ (ξ i : ℝ) + ε} := by
  have hpi : (Set.univ.pi fun i : ℤ ↦
      {u : unitInterval | (ξ i : ℝ) - ε ≤ (u : ℝ) ∧ (u : ℝ) ≤ (ξ i : ℝ) + ε}) =
        Set.univ.pi fun i : ℤ ↦ Metric.closedBall (ξ i) ε := by
    refine Set.pi_congr rfl fun i _ ↦ ?_
    rw [unitInterval_closedBall_eq_Icc_slice]
  rw [hpi, hilbertCubeShift_def]
  exact shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall unitInterval ξ

/-- Combined coordinate-slice sandwiching of `twoSidedBowenClosedBall hilbertCubeShift ε ξ` on the
Hilbert cube `ℤ → unitInterval`. -/
theorem hilbertCube_twoSidedBowenClosedBall_sandwiched {ε : ℝ} (ξ : ℤ → unitInterval) :
    ((Set.univ.pi fun i : ℤ ↦
        {u : unitInterval | (ξ i : ℝ) - ε / 3 ≤ (u : ℝ) ∧ (u : ℝ) ≤ (ξ i : ℝ) + ε / 3}) ⊆
      twoSidedBowenClosedBall hilbertCubeShift ε ξ) ∧
    (twoSidedBowenClosedBall hilbertCubeShift ε ξ ⊆
      Set.univ.pi fun i : ℤ ↦
        {u : unitInterval | (ξ i : ℝ) - ε ≤ (u : ℝ) ∧ (u : ℝ) ≤ (ξ i : ℝ) + ε}) :=
  ⟨hilbertCube_pi_Icc_div_three_subset_twoSidedBowenClosedBall ξ,
    hilbertCube_twoSidedBowenClosedBall_subset_pi_Icc ξ⟩

/-- Closed-ball reformulation of the two-sided dynamical-ball sandwiching on the Hilbert cube
`ℤ → unitInterval`. -/
theorem hilbertCube_twoSidedBowenClosedBall_sandwiched_closedBall {ε : ℝ}
    (ξ : ℤ → unitInterval) :
    ((Set.univ.pi fun i : ℤ ↦ Metric.closedBall (ξ i) (ε / 3)) ⊆
      twoSidedBowenClosedBall hilbertCubeShift ε ξ) ∧
    (twoSidedBowenClosedBall hilbertCubeShift ε ξ ⊆
      Set.univ.pi fun i : ℤ ↦ Metric.closedBall (ξ i) ε) := by
  rw [hilbertCubeShift_def]
  exact ⟨shiftWeighted_pi_closedBall_div_three_subset_twoSidedBowenClosedBall unitInterval ξ,
    shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall unitInterval ξ⟩

/-- **Boundary sharpness witness**: at radius `ε = 1 / 2` around `hilbertCubeZero`, the single-site
perturbation `η` with `η 0 = 1 / 2` and `η i = 0` for `i ≠ 0` lies in the closed dynamical ball
`twoSidedBowenClosedBall hilbertCubeShift (1 / 2) hilbertCubeZero` yet fails to lie in the product
of strict open coordinate balls `Set.univ.pi (fun i ↦ Metric.ball (hilbertCubeZero i) (1 / 2))`. -/
theorem exists_mem_twoSidedBowenClosedBall_notMem_pi_ball :
    ∃ η : ℤ → unitInterval,
      η ∈ twoSidedBowenClosedBall hilbertCubeShift (1 / 2) hilbertCubeZero ∧
      η ∉ Set.univ.pi fun i : ℤ ↦ Metric.ball (hilbertCubeZero i) (1 / 2) := by
  let halfPt : unitInterval := ⟨1 / 2, by norm_num⟩
  let η : ℤ → unitInterval := fun i ↦ if i = 0 then halfPt else 0
  refine ⟨η, ?_, ?_⟩
  · intro k
    rw [hilbertCubeShift_zpow_hilbertCubeZero, hilbertCube_dist_eq]
    have hsingle : (∑' i : ℤ,
        |(hilbertCubeZero i : ℝ) - (((hilbertCubeShift ^ k) η) i : ℝ)| / (2 : ℝ) ^ i.natAbs) =
        |(hilbertCubeZero (-k) : ℝ) - (((hilbertCubeShift ^ k) η) (-k) : ℝ)| /
          (2 : ℝ) ^ (-k).natAbs := by
      refine tsum_eq_single (-k) fun i hi ↦ ?_
      have hik : i + k ≠ 0 := by omega
      simp [hilbertCubeShift_zpow_apply, η, hik]
    rw [hsingle, hilbertCubeShift_zpow_apply, neg_add_cancel, coe_hilbertCubeZero_apply]
    simp only [η, ↓reduceIte, halfPt, zero_sub, abs_neg]
    have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  · intro hmem
    have h0 := Metric.mem_ball.mp (hmem 0 (Set.mem_univ _))
    simp only [η, ↓reduceIte, hilbertCubeZero_apply, Subtype.dist_eq, Icc.coe_zero,
      Real.dist_0_eq_abs, halfPt] at h0
    norm_num at h0

/-- The bi-infinite closed dynamical `(1 / 2)`-ball around `hilbertCubeZero` is not contained in the
product of strict open `(1 / 2)`-balls around the coordinates of `hilbertCubeZero`. -/
theorem not_hilbertCube_twoSidedBowenClosedBall_subset_pi_ball :
    ¬ (twoSidedBowenClosedBall hilbertCubeShift (1 / 2) hilbertCubeZero ⊆
        Set.univ.pi fun i : ℤ ↦ Metric.ball (hilbertCubeZero i) (1 / 2)) := by
  obtain ⟨η, hη_in, hη_out⟩ := exists_mem_twoSidedBowenClosedBall_notMem_pi_ball
  exact fun hsub ↦ hη_out (hsub hη_in)

end HilbertCubeSandwich

section FiniteAlphabetWeightedShift

variable (X : Type*) [MetricSpace X] [Finite X]

attribute [local instance] shiftWeightedMetricSpace

/-- Over a finite metric space `X`, equipping `ℤ → X` with `Dynamics.shiftWeightedMetricSpace X`,
there exists a positive radius `ε > 0` for which every bi-infinite closed dynamical `ε`-ball
`twoSidedBowenClosedBall (twoSidedShift X) ε x` reduces to the singleton `{x}`. -/
theorem exists_pos_twoSidedBowenClosedBall_shiftWeighted_eq_singleton_of_finite :
    ∃ ε > 0, ∀ x : ℤ → X, twoSidedBowenClosedBall (twoSidedShift X) ε x = {x} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let S : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
  have hex_sep : ∃ ε > 0, ∀ a b : X, dist a b ≤ ε → a = b := by
    by_cases hS : S.Nonempty
    · let m : ℝ := S.inf' hS fun p ↦ dist p.1 p.2
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hS).mpr fun p hp ↦
        dist_pos.mpr (Finset.mem_filter.mp hp).2
      refine ⟨m / 2, half_pos hm_pos, fun a b hab ↦ ?_⟩
      by_contra hne
      have hmem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hne⟩
      have hle : m ≤ dist a b := Finset.inf'_le (fun p : X × X ↦ dist p.1 p.2) hmem
      linarith
    · refine ⟨1, zero_lt_one, fun a b _ ↦ ?_⟩
      by_contra hne
      exact hS ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  obtain ⟨ε, hε_pos, hsep⟩ := hex_sep
  refine ⟨ε, hε_pos, fun x ↦ Set.Subset.antisymm (fun y hy ↦ ?_)
    (Set.singleton_subset_iff.mpr (mem_twoSidedBowenClosedBall_self hε_pos.le))⟩
  have hpi := shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall X x hy
  exact Set.mem_singleton_iff.mpr (funext fun i ↦
    hsep (y i) (x i) (Metric.mem_closedBall.mp (hpi i (Set.mem_univ _))))

/-- Over a finite metric space `X`, the bilateral full shift `Dynamics.twoSidedShift X` on `ℤ → X`
equipped with `Dynamics.shiftWeightedMetricSpace X` is topologically two-sided expansive. -/
theorem isTwoSidedExpansive_twoSidedShift_shiftWeighted_of_finite :
    IsTwoSidedExpansive (twoSidedShift X) := by
  obtain ⟨ε, hε_pos, hsing⟩ :=
    exists_pos_twoSidedBowenClosedBall_shiftWeighted_eq_singleton_of_finite X
  exact ⟨ε, isTwoSidedExpansiveWith_iff_twoSidedBowenClosedBall_eq_singleton.mpr ⟨hε_pos, hsing⟩⟩

end FiniteAlphabetWeightedShift

end DynamicalBallSandwiching

/-! ### Section 2: Measure-expansiveness of the Hilbert cube shift and infinite dimension -/

section MeasureExpansivenessHilbertCube

section DirectHilbertCubeProofs

attribute [local instance] hilbertCubeMetricSpace

private lemma volume_closedBall_unitInterval_le (z : unitInterval) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.closedBall z r) ≤ ENNReal.ofReal (2 * r) := by
  have hz0 : 0 ≤ (z : ℝ) := _root_.unitInterval.nonneg z
  have hz1 : (z : ℝ) ≤ 1 := _root_.unitInterval.le_one z
  let a : unitInterval :=
    ⟨max ((z : ℝ) - r) 0, le_max_right _ _, max_le (by linarith) zero_le_one⟩
  let b : unitInterval :=
    ⟨min ((z : ℝ) + r) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
  have hsub : Metric.closedBall z r ⊆ Set.Icc a b := by
    rw [unitInterval_closedBall_eq_Icc_slice]
    intro u ⟨hu1, hu2⟩
    exact ⟨Subtype.coe_le_coe.mp (max_le hu1 (_root_.unitInterval.nonneg u)),
      Subtype.coe_le_coe.mp (le_min hu2 (_root_.unitInterval.le_one u))⟩
  have hab_diff : (b : ℝ) - (a : ℝ) ≤ 2 * r := by
    have ha : (z : ℝ) - r ≤ (a : ℝ) := le_max_left _ _
    have hb : (b : ℝ) ≤ (z : ℝ) + r := min_le_left _ _
    linarith
  calc MeasureTheory.volume (Metric.closedBall z r)
      ≤ MeasureTheory.volume (Set.Icc a b) := measure_mono hsub
    _ = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := _root_.unitInterval.volume_Icc a b
    _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal hab_diff

private lemma isMeasureExpansiveWith_hilbertCubeShift_infinitePi_of_closedBall_le
    (μ : ℤ → MeasureTheory.Measure unitInterval)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    {r : ℝ} (hr : 0 < r) {q : ℝ≥0∞} (hq : q < 1)
    (hball : ∀ (i : ℤ) (z : unitInterval), μ i (Metric.closedBall z r) ≤ q) :
    IsMeasureExpansiveWith r hilbertCubeShift (MeasureTheory.Measure.infinitePi μ) := by
  refine ⟨hr, fun ξ ↦ nonpos_iff_eq_zero.mp ?_⟩
  have hpi_sub : twoSidedBowenClosedBall hilbertCubeShift r ξ ⊆
      Set.univ.pi fun i : ℤ ↦ Metric.closedBall (ξ i) r :=
    (hilbertCube_twoSidedBowenClosedBall_sandwiched_closedBall ξ).2
  have hle : ∀ N : ℕ,
      (Measure.infinitePi μ) (twoSidedBowenClosedBall hilbertCubeShift r ξ) ≤ q ^ N := fun N ↦ by
    let S : Finset ℤ := (Finset.range N).map ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩
    have hsubS : twoSidedBowenClosedBall hilbertCubeShift r ξ ⊆
        (S : Set ℤ).pi fun i ↦ Metric.closedBall (ξ i) r :=
      fun η hη i _ ↦ hpi_sub hη i (Set.mem_univ _)
    have hcyl : (Measure.infinitePi μ) ((S : Set ℤ).pi fun i ↦ Metric.closedBall (ξ i) r) ≤
        q ^ N := by
      rw [Measure.infinitePi_pi μ (fun i _ ↦ Metric.isClosed_closedBall.measurableSet)]
      calc ∏ i ∈ S, μ i (Metric.closedBall (ξ i) r)
          ≤ ∏ _i ∈ S, q := Finset.prod_le_prod fun i _ ↦ hball i (ξ i)
        _ = q ^ S.card := Finset.prod_const q
        _ = q ^ N := by rw [Finset.card_map, Finset.card_range]
    exact (measure_mono hsubS).trans hcyl
  have htend : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
  exact ge_of_tendsto htend (Eventually.of_forall hle)

/-- For every constant `ε > 0` satisfying `2 * ε < 1`, the Hilbert cube shift `hilbertCubeShift` is
`ε`-expansive with respect to the product Lebesgue measure `hilbertCubeLebesgue`. -/
theorem isMeasureExpansiveWith_hilbertCubeShift_lebesgue {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : 2 * ε < 1) :
    IsMeasureExpansiveWith ε hilbertCubeShift hilbertCubeLebesgue := by
  rw [hilbertCubeLebesgue_def]
  exact isMeasureExpansiveWith_hilbertCubeShift_infinitePi_of_closedBall_le
    (fun _ : ℤ ↦ MeasureTheory.volume) hε0 (ENNReal.ofReal_lt_one.mpr hε1)
    (fun _ z ↦ volume_closedBall_unitInterval_le z hε0.le)

/-- The Hilbert cube shift `hilbertCubeShift` is measure-expansive with respect to the product
Lebesgue measure `hilbertCubeLebesgue`. -/
theorem isMeasureExpansive_hilbertCubeShift_lebesgue :
    IsMeasureExpansive hilbertCubeShift hilbertCubeLebesgue :=
  ⟨1 / 4, isMeasureExpansiveWith_hilbertCubeShift_lebesgue (by norm_num) (by norm_num)⟩

/-- For any Oxtoby–Ulam good measure `ν` on `unitInterval`, the Hilbert cube shift
`hilbertCubeShift` is measure-expansive with respect to the product measure
`hilbertCubeProductMeasure ν`. -/
theorem IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product
    {ν : MeasureTheory.Measure unitInterval} (hν : IsGoodIntervalMeasure ν) :
    IsMeasureExpansive hilbertCubeShift (hilbertCubeProductMeasure ν) := by
  have hprob : MeasureTheory.IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨φ, hφ_vol⟩ := hν.exists_homeomorph_apply_eq_volume_image
  have huc : UniformContinuous ⇑φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (1 / 4) (by norm_num)
  refine ⟨δ / 2, ?_⟩
  rw [hilbertCubeProductMeasure_def]
  refine isMeasureExpansiveWith_hilbertCubeShift_infinitePi_of_closedBall_le
    (fun _ : ℤ ↦ ν) (half_pos hδ_pos) (ENNReal.ofReal_lt_one.mpr (by norm_num : (1 / 2 : ℝ) < 1))
    fun _ z ↦ ?_
  rw [hφ_vol]
  have himg : ⇑φ '' Metric.closedBall z (δ / 2) ⊆ Metric.closedBall (φ z) (1 / 4) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall] at hu ⊢
    exact (hδ (hu.trans_lt (half_lt_self hδ_pos))).le
  exact (measure_mono himg).trans <|
    (volume_closedBall_unitInterval_le (φ z) (by norm_num)).trans_eq (by norm_num)

end DirectHilbertCubeProofs

section CompatibleMetricInvariance

private lemma homeomorph_zpow_apply_eq_of_forall_eq {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (htop : t₁ = t₂) {f₁ : @Homeomorph X X t₁ t₁} {f₂ : @Homeomorph X X t₂ t₂}
    (hf : ∀ x : X, f₁ x = f₂ x) (i : ℤ) (x : X) :
    (f₁ ^ i) x = (f₂ ^ i) x := by
  cases htop
  obtain rfl : f₁ = f₂ := Homeomorph.ext hf
  rfl

/-- **Compatible-metric invariance of measure-expansiveness on compact spaces**: if two
pseudometrics `m₁, m₂` on `X` induce the same compact topology and `f₁, f₂` agree pointwise on `X`,
then measure-expansiveness under `m₁` implies measure-expansiveness under `m₂`. -/
theorem IsMeasureExpansive.of_compactSpace_compatible_metric {X : Type*}
    {m₁ m₂ : PseudoMetricSpace X}
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    [hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace]
    [MeasurableSpace X]
    {f₁ : @Homeomorph X X m₁.toUniformSpace.toTopologicalSpace
      m₁.toUniformSpace.toTopologicalSpace}
    {f₂ : @Homeomorph X X m₂.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace}
    (hf : ∀ x : X, f₁ x = f₂ x) {μ : MeasureTheory.Measure X}
    (hexp : @IsMeasureExpansive X m₁ _ f₁ μ) :
    @IsMeasureExpansive X m₂ _ f₂ μ := by
  obtain ⟨δ₁, hδ₁_pos, hnull₁⟩ := hexp
  have hcomp₂ : @CompactSpace X m₂.toUniformSpace.toTopologicalSpace := htop ▸ hcomp
  have hcont_id : @Continuous X X m₂.toUniformSpace.toTopologicalSpace
      m₁.toUniformSpace.toTopologicalSpace id :=
    @continuous_def X X m₂.toUniformSpace.toTopologicalSpace
      m₁.toUniformSpace.toTopologicalSpace id |>.mpr fun U hU ↦ htop ▸ hU
  have huc_id : @UniformContinuous X X m₂.toUniformSpace m₁.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous X X m₂.toUniformSpace m₁.toUniformSpace
      hcomp₂ id hcont_id
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    (@Metric.uniformContinuous_iff X X m₂ m₁ id).mp huc_id δ₁ hδ₁_pos
  refine ⟨δ₂ / 2, half_pos hδ₂_pos, fun x ↦ ?_⟩
  have hsub : @twoSidedBowenClosedBall X m₂ f₂ (δ₂ / 2) x ⊆
      @twoSidedBowenClosedBall X m₁ f₁ δ₁ x := fun y hy i ↦ by
    have hyi : @dist X m₂.toDist ((f₂ ^ i) x) ((f₂ ^ i) y) < δ₂ :=
      (hy i).trans_lt (half_lt_self hδ₂_pos)
    have h1 := (hδ₂ hyi).le
    rwa [id_eq, id_eq, ← homeomorph_zpow_apply_eq_of_forall_eq htop hf i x,
      ← homeomorph_zpow_apply_eq_of_forall_eq htop hf i y] at h1
  exact measure_mono_null hsub (hnull₁ x)

/-- Equivalence of `Dynamics.IsMeasureExpansive` across any two topologically compatible
pseudometrics on a compact space. -/
theorem isMeasureExpansive_iff_of_compactSpace_compatible_metric {X : Type*}
    {m₁ m₂ : PseudoMetricSpace X}
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    [hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace]
    [MeasurableSpace X]
    {f₁ : @Homeomorph X X m₁.toUniformSpace.toTopologicalSpace
      m₁.toUniformSpace.toTopologicalSpace}
    {f₂ : @Homeomorph X X m₂.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace}
    (hf : ∀ x : X, f₁ x = f₂ x) {μ : MeasureTheory.Measure X} :
    @IsMeasureExpansive X m₁ _ f₁ μ ↔ @IsMeasureExpansive X m₂ _ f₂ μ := by
  have hcomp₂ : @CompactSpace X m₂.toUniformSpace.toTopologicalSpace := htop ▸ hcomp
  exact ⟨fun h ↦ IsMeasureExpansive.of_compactSpace_compatible_metric htop hf h,
    fun h ↦ @IsMeasureExpansive.of_compactSpace_compatible_metric X m₂ m₁ htop.symm hcomp₂ _
      f₂ f₁ (fun x ↦ (hf x).symm) μ h⟩

/-- For any metric `m` on `ℤ → unitInterval` inducing the Tychonoff product topology
`Pi.topologicalSpace`, the two-sided shift on the Hilbert cube is measure-expansive with respect to
`Papers.«arxiv-2610.09482».hilbertCubeLebesgue`. -/
theorem isMeasureExpansive_hilbertCubeShift_of_compatible_metric
    (m : MetricSpace (ℤ → unitInterval))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) :
    @IsMeasureExpansive (ℤ → unitInterval) m.toPseudoMetricSpace _
      (@Homeomorph.mk (ℤ → unitInterval) (ℤ → unitInterval)
        m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace
        hilbertCubeShift.toEquiv
        (by rw [hm]; exact hilbertCubeShift.continuous)
        (by rw [hm]; exact hilbertCubeShift.symm.continuous))
      hilbertCubeLebesgue := by
  let t₁ : TopologicalSpace (ℤ → unitInterval) :=
    hilbertCubeMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hcomp₁ : @CompactSpace (ℤ → unitInterval) t₁ := Pi.compactSpace
  let f₁ : @Homeomorph (ℤ → unitInterval) (ℤ → unitInterval) t₁ t₁ := hilbertCubeShift
  let f₂ : @Homeomorph (ℤ → unitInterval) (ℤ → unitInterval)
      m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace :=
    @Homeomorph.mk (ℤ → unitInterval) (ℤ → unitInterval)
      m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace
      hilbertCubeShift.toEquiv
      (by rw [hm]; exact hilbertCubeShift.continuous)
      (by rw [hm]; exact hilbertCubeShift.symm.continuous)
  have hexp₁ : @IsMeasureExpansive (ℤ → unitInterval) hilbertCubeMetricSpace.toPseudoMetricSpace _
      f₁ hilbertCubeLebesgue := isMeasureExpansive_hilbertCubeShift_lebesgue
  exact @IsMeasureExpansive.of_compactSpace_compatible_metric (ℤ → unitInterval)
    hilbertCubeMetricSpace.toPseudoMetricSpace m.toPseudoMetricSpace
    (hilbertCubeMetricSpace_toTopologicalSpace.trans hm.symm) hcomp₁ _ f₁ f₂
    (fun _ ↦ rfl) hilbertCubeLebesgue hexp₁

end CompatibleMetricInvariance

/-- **Infinite-dimensional measure-expansive dynamical system**: there exists a compact metric
space `X` of infinite Lebesgue covering dimension (`¬ HasFiniteCoveringDim X`), equipped with its
Borel σ-algebra, a self-homeomorphism `f : X ≃ₜ X`, and an `f`-invariant Borel probability measure
`μ` of full topological support (`μ.support = Set.univ`) such that `f` is measure-expansive with
respect to `μ`. -/
theorem exists_infiniteDim_compact_homeomorph_invariant_fullSupport_expansiveMeasure :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (f : X ≃ₜ X) (μ : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure μ),
      ¬ HasFiniteCoveringDim X ∧
      MeasureTheory.MeasurePreserving f μ μ ∧
      μ.support = Set.univ ∧
      IsMeasureExpansive f μ :=
  ⟨ℤ → unitInterval, hilbertCubeMetricSpace, inferInstance, inferInstance, inferInstance,
    hilbertCubeShift, hilbertCubeLebesgue, inferInstance,
    not_hasFiniteCoveringDim_hilbertCube,
    measurePreserving_hilbertCubeShift_lebesgue,
    support_hilbertCubeLebesgue,
    isMeasureExpansive_hilbertCubeShift_lebesgue⟩

end MeasureExpansivenessHilbertCube

/-! ### Section 3: Equicontinuous families and non-invariant expansive product measures -/

section EquicontinuousAndNonInvariant

attribute [local instance] hilbertCubeMetricSpace

/-- If `φ : ℤ → (unitInterval ≃ₜ unitInterval)` is an equicontinuous family of self-homeomorphisms
of `[0, 1]`, then the Hilbert cube shift `hilbertCubeShift` is measure-expansive with respect to the
non-stationary infinite product measure
`MeasureTheory.Measure.infinitePi (fun i ↦ Measure.map (φ i).symm volume)`. -/
theorem isMeasureExpansive_hilbertCubeShift_infinitePi_of_equicontinuous
    {φ : ℤ → unitInterval ≃ₜ unitInterval}
    (hequi : Equicontinuous (fun i : ℤ ↦ (φ i : unitInterval → unitInterval))) :
    IsMeasureExpansive hilbertCubeShift
      (MeasureTheory.Measure.infinitePi fun i : ℤ ↦
        MeasureTheory.Measure.map (φ i).symm MeasureTheory.volume) := by
  let ν : ℤ → MeasureTheory.Measure unitInterval :=
    fun i ↦ MeasureTheory.Measure.map (φ i).symm MeasureTheory.volume
  have hgood : ∀ i : ℤ, IsGoodIntervalMeasure (ν i) := fun i ↦ ⟨φ i, rfl⟩
  have hprob : ∀ i : ℤ, MeasureTheory.IsProbabilityMeasure (ν i) :=
    fun i ↦ (hgood i).isProbabilityMeasure
  have huequi : UniformEquicontinuous (fun i : ℤ ↦ (φ i : unitInterval → unitInterval)) :=
    CompactSpace.uniformEquicontinuous_of_equicontinuous hequi
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformEquicontinuous_iff.mp huequi (1 / 4) (by norm_num)
  refine ⟨δ / 2, isMeasureExpansiveWith_hilbertCubeShift_infinitePi_of_closedBall_le ν
    (half_pos hδ_pos) (ENNReal.ofReal_lt_one.mpr (by norm_num : (1 / 2 : ℝ) < 1)) fun i z ↦ ?_⟩
  have hvol_eq : ν i (Metric.closedBall z (δ / 2)) =
      MeasureTheory.volume (⇑(φ i) '' Metric.closedBall z (δ / 2)) := by
    dsimp only [ν]
    rw [Measure.map_apply (φ i).symm.continuous.measurable Metric.isClosed_closedBall.measurableSet,
      ← (φ i).image_eq_preimage_symm]
  rw [hvol_eq]
  have himg : ⇑(φ i) '' Metric.closedBall z (δ / 2) ⊆ Metric.closedBall (φ i z) (1 / 4) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall] at hu ⊢
    exact (hδ u z (hu.trans_lt (half_lt_self hδ_pos)) i).le
  exact (measure_mono himg).trans <|
    (volume_closedBall_unitInterval_le (φ i z) (by norm_num)).trans_eq (by norm_num)

private noncomputable def unitIntervalSqHomeomorph : unitInterval ≃ₜ unitInterval := by
  let sqReal : ℝ → ℝ := fun t ↦ t ^ 2
  have hmem : ∀ t : unitInterval, sqReal t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    have ht0 : 0 ≤ (t : ℝ) := _root_.unitInterval.nonneg t
    have ht1 : (t : ℝ) ≤ 1 := _root_.unitInterval.le_one t
    exact ⟨sq_nonneg (t : ℝ), by dsimp only [sqReal]; nlinarith⟩
  let sqMap : unitInterval → unitInterval := fun t ↦ ⟨sqReal t, hmem t⟩
  have hcont : Continuous sqMap :=
    Continuous.subtype_mk (by dsimp only [sqReal]; fun_prop) hmem
  have hmono : StrictMono sqMap := fun s t hst ↦ by
    have hst' : (s : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mpr hst
    exact pow_lt_pow_left₀ hst' (_root_.unitInterval.nonneg s) two_ne_zero
  have hsurj : Function.Surjective sqMap := fun y ↦ by
    have hcontR : Continuous sqReal := by dsimp only [sqReal]; fun_prop
    have hy_mem : (y : ℝ) ∈ Set.Icc (sqReal 0) (sqReal 1) := by
      have h0 : sqReal 0 = 0 := by dsimp only [sqReal]; ring
      have h1 : sqReal 1 = 1 := by dsimp only [sqReal]; ring
      exact h0.symm ▸ h1.symm ▸ y.2
    obtain ⟨x, hxIcc, hxy⟩ := intermediate_value_Icc zero_le_one hcontR.continuousOn hy_mem
    exact ⟨⟨x, hxIcc⟩, Subtype.ext hxy⟩
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective sqMap ⟨hmono.injective, hsurj⟩)

private lemma unitIntervalSqHomeomorph_coe (t : unitInterval) :
    ((unitIntervalSqHomeomorph t : unitInterval) : ℝ) = (t : ℝ) ^ 2 := rfl

/-- **Non-invariant expansive product measure on the Hilbert cube**: there exists an equicontinuous
family `φ : ℤ → (unitInterval ≃ₜ unitInterval)` such that the infinite product measure
`μ = Measure.infinitePi (fun i ↦ Measure.map (φ i).symm volume)` is a probability measure whose
coordinate marginals are Oxtoby–Ulam good measures, `hilbertCubeShift` is measure-expansive with
respect to `μ`, and `μ` is **not** preserved by `hilbertCubeShift`. -/
theorem exists_isMeasureExpansive_hilbertCubeShift_not_measurePreserving :
    ∃ φ : ℤ → unitInterval ≃ₜ unitInterval,
      let μ := MeasureTheory.Measure.infinitePi fun i : ℤ ↦
        MeasureTheory.Measure.map (φ i).symm MeasureTheory.volume
      Equicontinuous (fun i : ℤ ↦ (φ i : unitInterval → unitInterval)) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ i : ℤ, IsGoodIntervalMeasure
        (MeasureTheory.Measure.map (φ i).symm MeasureTheory.volume)) ∧
      IsMeasureExpansive hilbertCubeShift μ ∧
      ¬ MeasureTheory.MeasurePreserving hilbertCubeShift μ μ := by
  let φ : ℤ → unitInterval ≃ₜ unitInterval :=
    fun i ↦ if i = 0 then unitIntervalSqHomeomorph else Homeomorph.refl unitInterval
  let ν : ℤ → MeasureTheory.Measure unitInterval :=
    fun i ↦ MeasureTheory.Measure.map (φ i).symm MeasureTheory.volume
  let μ : MeasureTheory.Measure (ℤ → unitInterval) := MeasureTheory.Measure.infinitePi ν
  have hgood : ∀ i : ℤ, IsGoodIntervalMeasure (ν i) := fun i ↦ ⟨φ i, rfl⟩
  have hprob_ν : ∀ i : ℤ, MeasureTheory.IsProbabilityMeasure (ν i) :=
    fun i ↦ (hgood i).isProbabilityMeasure
  have hequi : Equicontinuous (fun i : ℤ ↦ (φ i : unitInterval → unitInterval)) := by
    let F : ℤ → unitInterval → unitInterval := fun i ↦ ⇑(φ i)
    have hrange_sub : Set.range F ⊆
        {⇑unitIntervalSqHomeomorph, (id : unitInterval → unitInterval)} := by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = 0
      · exact Set.mem_insert_iff.mpr (Or.inl (by simp [F, φ, hi]))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by simp [F, φ, hi])))
    have hfin_set : (Set.range F).Finite :=
      ((Set.finite_singleton _).insert _).subset hrange_sub
    have hfin_type : Finite (Set.range F) := hfin_set.to_subtype
    rw [equicontinuous_iff_range]
    exact equicontinuous_finite.mpr fun ⟨_, i, rfl⟩ ↦ (φ i).continuous
  refine ⟨φ, hequi, inferInstance, hgood,
    isMeasureExpansive_hilbertCubeShift_infinitePi_of_equicontinuous hequi, fun hmp ↦ ?_⟩
  let q : unitInterval := ⟨1 / 2, by norm_num⟩
  let r : unitInterval := ⟨1 / 4, by norm_num⟩
  have himg_sq : ⇑unitIntervalSqHomeomorph '' Set.Iic q = Set.Iic r := by
    ext y
    simp only [Set.mem_image, Set.mem_Iic]
    refine ⟨?_, fun hyr ↦ ?_⟩
    · rintro ⟨t, htq, rfl⟩
      have ht0 : 0 ≤ (t : ℝ) := _root_.unitInterval.nonneg t
      have ht_half : (t : ℝ) ≤ 1 / 2 := Subtype.coe_le_coe.mpr htq
      have hr_eq : (r : ℝ) = 1 / 4 := rfl
      exact Subtype.coe_le_coe.mp (by rw [unitIntervalSqHomeomorph_coe, hr_eq]; nlinarith)
    · have hy0 : 0 ≤ (y : ℝ) := _root_.unitInterval.nonneg y
      have hy_quarter : (y : ℝ) ≤ 1 / 4 := Subtype.coe_le_coe.mpr hyr
      have hcontR : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
      have hy_mem : (y : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) := by
        constructor <;> linarith
      obtain ⟨x, hxIcc, hxy⟩ :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcontR.continuousOn hy_mem
      refine ⟨⟨x, ⟨hxIcc.1, by linarith [hxIcc.2]⟩⟩,
        Subtype.coe_le_coe.mp hxIcc.2, Subtype.ext hxy⟩
  have hν0 : ν 0 (Set.Iic q) = ENNReal.ofReal (1 / 4) := by
    dsimp only [ν, φ]
    simp only [↓reduceIte]
    rw [Measure.map_apply unitIntervalSqHomeomorph.symm.continuous.measurable measurableSet_Iic,
      ← unitIntervalSqHomeomorph.image_eq_preimage_symm, himg_sq, _root_.unitInterval.volume_Iic r]
  have hν1 : ν 1 (Set.Iic q) = ENNReal.ofReal (1 / 2) := by
    dsimp only [ν, φ]
    have h10 : (1 : ℤ) ≠ 0 := one_ne_zero
    simp only [ite_eq_right h10]
    rw [Measure.map_apply (Homeomorph.refl unitInterval).symm.continuous.measurable
      measurableSet_Iic]
    exact _root_.unitInterval.volume_Iic q
  let E : Set (ℤ → unitInterval) := (({0} : Finset ℤ) : Set ℤ).pi fun _ ↦ Set.Iic q
  have hE_meas : MeasurableSet E :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_Iic
  have hpre_eq : hilbertCubeShift ⁻¹' E = (({1} : Finset ℤ) : Set ℤ).pi fun _ ↦ Set.Iic q := by
    ext ξ
    simp [E]
  have hμE : μ E = ENNReal.ofReal (1 / 4) := by
    dsimp only [μ, E]
    rw [Measure.infinitePi_pi ν (fun _ _ ↦ measurableSet_Iic), Finset.prod_singleton, hν0]
  have hμ_pre : μ (hilbertCubeShift ⁻¹' E) = ENNReal.ofReal (1 / 2) := by
    rw [hpre_eq]
    dsimp only [μ]
    rw [Measure.infinitePi_pi ν (fun _ _ ↦ measurableSet_Iic), Finset.prod_singleton, hν1]
  have heq : ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) := by
    rw [← hμ_pre, ← hμE]
    exact hmp.measure_preimage hE_meas.nullMeasurableSet
  have hreal : (1 / 2 : ℝ) = 1 / 4 := by
    have h := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  norm_num at hreal

end EquicontinuousAndNonInvariant

end Papers.arxiv_2610_09482
