module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Marchesi, "Beyond Murray's Law:
   Non-Universal Branching Exponents from Vessel-Wall Metabolic Costs", arXiv:2603.13687 (v3),
   https://arxiv.org/abs/2603.13687v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2603_13687.Basic
public import Papers.arxiv_2603_13687.BoundsAndStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Branching Number, Static Insufficiency, and Cross-Network Limits

This module formalizes Sections 5 and 6 (and the numerical predictions of Sections 2, 6, and 7)
of `arXiv:2603.13687v3`:

1. **Optimal branching number (`thm:Nstar`)**: Murray's topological degeneracy at `p = 1` is
   broken for `p ∈ (0, 1)`, yielding continuity, coercivity as `N → ∞`, strict unimodality on
   `[2, ∞)`, a unique real minimizer `N* ≥ 2`, and a finite integer minimizer `N* ≥ 2`.
2. **Shallow junction gradient (`cor:noise`)**: Mean-value bounds on the incremental junction
   cost `K₂ ((N + 1)^{α₂} - N^{α₂})` and the `< 0.017` relative gap at `p = 0.77, N = 2`.
3. **Static binary selection threshold & insufficiency (`prop:keff`, `cor:static_insufficiency`)**:
   Binary branching `N = 2` is the unique integer optimum iff `τ(p) < K₂ / K₁`, whereas coronary
   parameters yield `K₂ / K₁ < 1 < 100 < τ(0.77)`.
4. **Non-isometric length scaling & cross-network limits (`sec:non-isometric`, `tab:materials`)**:
   Binary stability under `L = k r^β` holds iff `β < (3 - p) / 2` (`1.115` at `p = 0.77`), and
   wall-dominated limits evaluate to `2.885` (coronary), `2.800` (pulmonary), and `3` (xylem).
5. **Coronary numerical predictions (`sec:setup`, `rem:tone`, `tab:results`, `sec:predictions`)**:
   Rigorous enclosures for histological wall thickness ratios, optimal coronary radii `r*(Q)`,
   and local branching exponents `α*(Q)` across vascular tone `m_w ∈ [5000, 35000]` and four
   decades of flow `Q ∈ [10⁻⁸, 10⁻⁴]`.

## Source correspondence

- `alpha1`, `alpha2`, `networkTopoCost`, `murray_topological_degeneracy`,
  `networkTopoCost_murray_limit_strictAnti`, `networkTopoCost_murray_limit_counterexample`,
  `networkTopoCost_coercive_and_unimodal`: Section 5, Theorem `thm:Nstar`.
- `junction_cost_shallow_gradient`: Section 5, Corollary `cor:noise`.
- `binarySelectionThreshold`, `binary_branching_unique_iff`: Section 5, Proposition `prop:keff`.
- `coronary_static_insufficiency`: Section 5, Corollary `cor:static_insufficiency`.
- `non_isometric_binary_stability`, `cross_network_exponent_bounds`: Subsection 5.1
  (`sec:non-isometric`) and Section 6 (`tab:materials`).
- `coronary_table2_predictions`: Section 2 (`sec:setup`), Remark `rem:tone`, Section 6
  (`tab:results`), and Section 7 (`sec:predictions`, Prediction 1).

## Formalization Notes

1. `thm:Nstar` (`main.tex:793-794, 830-834`): at `p = 1`, the junction exponent vanishes
   (`α₂(1) = 0`, `murray_topological_degeneracy`), whereas under the infinite-series
   `networkTopoCost` formula (`main.tex:806, 900`), `α₁(1) = 1/3 > 0`, so
   `networkTopoCost K₁ K₂ 1` is strictly decreasing on `(1, ∞)` for `K₁ > 0`
   (`networkTopoCost_murray_limit_strictAnti`, `networkTopoCost_murray_limit_counterexample`).
2. `prop:keff` (`main.tex:893-895`): the prose sentence asserting that physiological transport
   networks strongly satisfy `K₂ / K₁ > τ(p)` contradicts its own proof (`main.tex:934-946`)
   and Corollary `cor:static_insufficiency` (`main.tex:949-960`); `binary_branching_unique_iff`
   proves the valid equivalence and `coronary_static_insufficiency` proves
   `K₂ / K₁ < 1 < 100 < τ(0.77)`.
-/

public section

namespace Papers.arxiv_2603_13687

open Filter Set Topology

/-- Tube-cost geometric-series exponent `α₁(p) = (1 + p) / (5 + p)`. -/
@[expose] noncomputable def alpha1 (p : ℝ) : ℝ :=
  (1 + p) / (5 + p)

/-- Junction-cost scaling exponent `α₂(p) = (1 - p) / (5 + p)`. -/
@[expose] noncomputable def alpha2 (p : ℝ) : ℝ :=
  (1 - p) / (5 + p)

/-- Macroscopic network topological cost `C_tot(N) = K₁ (1 - N^(-α₁))⁻¹ + K₂ N^(α₂)`. -/
@[expose] noncomputable def networkTopoCost (K1 K2 p N : ℝ) : ℝ :=
  K1 * (1 - N ^ (-alpha1 p))⁻¹ + K2 * N ^ (alpha2 p)

/-- **Theorem 12 (`thm:Nstar`, Murray degeneracy at `p = 1`)**: At `p = 1`, `α₂(1) = 0` and the
junction cost `K₂ N^(α₂(1))` is independent of `N > 0`. -/
theorem murray_topological_degeneracy :
    alpha2 1 = 0 ∧ ∀ K2 N : ℝ, 0 < N → K2 * N ^ (alpha2 1) = K2 := by
  have ha : alpha2 1 = 0 := by simp [alpha2]
  exact ⟨ha, fun K2 N _ ↦ by simp [ha]⟩

/-- **Theorem `thm:Nstar` (`p = 1` tube-cost strict anti-monotonicity)**: At `p = 1`,
`α₂(1) = 0` makes the junction cost `N`-independent, whereas `α₁(1) = 1 / 3 > 0`, so
`networkTopoCost K₁ K₂ 1` is strictly decreasing on `(1, ∞)` whenever `0 < K₁`. -/
theorem networkTopoCost_murray_limit_strictAnti {K1 : ℝ} (hK1 : 0 < K1) (K2 : ℝ) :
    StrictAntiOn (networkTopoCost K1 K2 1) (Ioi (1 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have ha1 : alpha1 1 = 1 / 3 := by dsimp [alpha1]; norm_num
  have ha2 : alpha2 1 = 0 := by simp [alpha2]
  have hrpow_lt : y ^ (-(1 / 3 : ℝ)) < x ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hy0.le, Real.rpow_neg hx0.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx0 _)
      (Real.rpow_lt_rpow hx0.le hxy (by norm_num))
  have hsub_pos : 0 < 1 - x ^ (-(1 / 3 : ℝ)) := by
    have hlt : x ^ (-(1 / 3 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
    linarith
  have hinv_lt : (1 - y ^ (-(1 / 3 : ℝ)))⁻¹ < (1 - x ^ (-(1 / 3 : ℝ)))⁻¹ :=
    inv_strictAnti₀ hsub_pos (by linarith)
  have hmul_lt : K1 * (1 - y ^ (-(1 / 3 : ℝ)))⁻¹ < K1 * (1 - x ^ (-(1 / 3 : ℝ)))⁻¹ :=
    mul_lt_mul_of_pos_left hinv_lt hK1
  dsimp [networkTopoCost]
  rw [ha1, ha2, Real.rpow_zero, Real.rpow_zero]
  linarith

/-- **Theorem `thm:Nstar` (`p = 1` counterexample)**: Under `networkTopoCost`, `p = 1` is not
flat across branching numbers: `networkTopoCost 1 1 1 3 < networkTopoCost 1 1 1 2`. -/
theorem networkTopoCost_murray_limit_counterexample :
    networkTopoCost 1 1 1 3 < networkTopoCost 1 1 1 2 :=
  networkTopoCost_murray_limit_strictAnti zero_lt_one 1
    (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) < 3)

private lemma one_sub_rpow_neg_pos {p N : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hN : 1 < N) :
    0 < 1 - N ^ (-alpha1 p) := by
  have ha1 : 0 < alpha1 p := by
    dsimp [alpha1]
    exact div_pos (by linarith [hp.1]) (by linarith [hp.1])
  have hlt : N ^ (-alpha1 p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith)
  linarith

private lemma hasDerivAt_networkTopoCost {K1 K2 p N : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hN : 1 < N) :
    HasDerivAt (networkTopoCost K1 K2 p)
      (-K1 * alpha1 p * N ^ (-alpha1 p - 1) * (1 - N ^ (-alpha1 p)) ^ (-2 : ℝ) +
        K2 * alpha2 p * N ^ (alpha2 p - 1)) N := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hden : 1 - N ^ (-alpha1 p) ≠ 0 := (one_sub_rpow_neg_pos hp hN).ne'
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ (-alpha1 p)) (alpha1 p * N ^ (-alpha1 p - 1)) N := by
    convert ((Real.hasDerivAt_rpow_const (p := -alpha1 p) (Or.inl hN0.ne')).const_sub 1) using 1
    ring
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 - x ^ (-alpha1 p))⁻¹)
      (-(alpha1 p * N ^ (-alpha1 p - 1)) / (1 - N ^ (-alpha1 p)) ^ 2) N :=
    hd1.inv hden
  have hterm1 : HasDerivAt (fun x : ℝ ↦ K1 * (1 - x ^ (-alpha1 p))⁻¹)
      (-K1 * alpha1 p * N ^ (-alpha1 p - 1) * (1 - N ^ (-alpha1 p)) ^ (-2 : ℝ)) N := by
    convert hinv.const_mul K1 using 1
    have hneg2 : (1 - N ^ (-alpha1 p)) ^ (-2 : ℝ) = ((1 - N ^ (-alpha1 p)) ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (one_sub_rpow_neg_pos hp hN).le, Real.rpow_natCast]
    rw [hneg2]
    ring
  have hterm2 : HasDerivAt (fun x : ℝ ↦ K2 * x ^ (alpha2 p))
      (K2 * alpha2 p * N ^ (alpha2 p - 1)) N := by
    convert ((Real.hasDerivAt_rpow_const (p := alpha2 p) (Or.inl hN0.ne')).const_mul K2) using 1
    ring
  exact hterm1.add hterm2

private noncomputable def criticalBalanceRatio (p N : ℝ) : ℝ :=
  (N ^ (1 / (5 + p)) - N ^ (-p / (5 + p))) ^ (-2 : ℝ)

private lemma criticalBalanceRatio_eq {p N : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hN : 1 < N) :
    N ^ (alpha2 p - 1) * criticalBalanceRatio p N =
      N ^ (-alpha1 p - 1) * (1 - N ^ (-alpha1 p)) ^ (-2 : ℝ) := by
  have hp0 : 0 < p := hp.1
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hsp : (5 + p) ≠ 0 := by linarith
  have hfac : N ^ (1 / (5 + p)) - N ^ (-p / (5 + p)) =
      N ^ (1 / (5 + p)) * (1 - N ^ (-alpha1 p)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hN0]
    congr 2
    dsimp [alpha1]
    field_simp [hsp]
    ring
  have hsub_pos : 0 < 1 - N ^ (-alpha1 p) := one_sub_rpow_neg_pos hp hN
  have hpow_pos : 0 < N ^ (1 / (5 + p)) := Real.rpow_pos_of_pos hN0 _
  dsimp [criticalBalanceRatio]
  rw [hfac, Real.mul_rpow hpow_pos.le hsub_pos.le, ← Real.rpow_mul hN0.le, ← mul_assoc,
    ← Real.rpow_add hN0]
  congr 2
  dsimp [alpha1, alpha2]
  field_simp [hsp]
  ring

private lemma deriv_networkTopoCost_eq {K1 K2 p N : ℝ}
    (hK1 : 0 < K1) (hp : p ∈ Ioo (0 : ℝ) 1) (hN : 1 < N) :
    deriv (networkTopoCost K1 K2 p) N =
      K1 * alpha1 p * N ^ (alpha2 p - 1) *
        ((K2 * alpha2 p) / (K1 * alpha1 p) - criticalBalanceRatio p N) := by
  rw [(hasDerivAt_networkTopoCost hp hN).deriv]
  have ha1 : 0 < alpha1 p := by
    dsimp [alpha1]; exact div_pos (by linarith [hp.1]) (by linarith [hp.1])
  have hrel := criticalBalanceRatio_eq hp hN
  calc -K1 * alpha1 p * N ^ (-alpha1 p - 1) * (1 - N ^ (-alpha1 p)) ^ (-2 : ℝ) +
          K2 * alpha2 p * N ^ (alpha2 p - 1)
      = K2 * alpha2 p * N ^ (alpha2 p - 1) -
          K1 * alpha1 p * (N ^ (-alpha1 p - 1) * (1 - N ^ (-alpha1 p)) ^ (-2 : ℝ)) := by ring
    _ = K2 * alpha2 p * N ^ (alpha2 p - 1) -
          K1 * alpha1 p * (N ^ (alpha2 p - 1) * criticalBalanceRatio p N) := by rw [← hrel]
    _ = K1 * alpha1 p * N ^ (alpha2 p - 1) *
          ((K2 * alpha2 p) / (K1 * alpha1 p) - criticalBalanceRatio p N) := by
        field_simp [hK1.ne', ha1.ne']

private lemma rpow_lt_rpow_of_neg_topo {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hz : z < 0) :
    y ^ z < x ^ z := by
  have hy : 0 < y := lt_trans hx hxy
  rw [show z = -(-z) by ring, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_lt_rpow hx.le hxy (by linarith))

private lemma strictAntiOn_criticalBalanceRatio {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (criticalBalanceRatio p) (Ioi (1 : ℝ)) := by
  have hp0 : 0 < p := hp.1
  have hsp : 0 < 5 + p := by linarith
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hg1 : x ^ (1 / (5 + p)) < y ^ (1 / (5 + p)) :=
    Real.rpow_lt_rpow hx0.le hxy (by positivity)
  have hg2 : y ^ (-p / (5 + p)) < x ^ (-p / (5 + p)) :=
    rpow_lt_rpow_of_neg_topo hx0 hxy (div_neg_of_neg_of_pos (by linarith) hsp)
  have hgx_pos : 0 < x ^ (1 / (5 + p)) - x ^ (-p / (5 + p)) := by
    have h1 : 1 < x ^ (1 / (5 + p)) := Real.one_lt_rpow hx (by positivity)
    have h2 : x ^ (-p / (5 + p)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hx (div_neg_of_neg_of_pos (by linarith) hsp)
    linarith
  dsimp [criticalBalanceRatio]
  exact rpow_lt_rpow_of_neg_topo hgx_pos (by linarith) (by norm_num)

private lemma continuousOn_criticalBalanceRatio {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (criticalBalanceRatio p) (Ioi (1 : ℝ)) := by
  have hp0 : 0 < p := hp.1
  have hsp : 0 < 5 + p := by linarith
  intro N hN
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hg_pos : 0 < N ^ (1 / (5 + p)) - N ^ (-p / (5 + p)) := by
    have h1 : 1 < N ^ (1 / (5 + p)) := Real.one_lt_rpow hN (by positivity)
    have h2 : N ^ (-p / (5 + p)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hN (div_neg_of_neg_of_pos (by linarith) hsp)
    linarith
  have hc1 : ContinuousAt (fun x : ℝ ↦ x ^ (1 / (5 + p))) N :=
    Real.continuousAt_rpow_const _ _ (Or.inl hN0.ne')
  have hc2 : ContinuousAt (fun x : ℝ ↦ x ^ (-p / (5 + p))) N :=
    Real.continuousAt_rpow_const _ _ (Or.inl hN0.ne')
  have hsub : ContinuousAt (fun x : ℝ ↦ x ^ (1 / (5 + p)) - x ^ (-p / (5 + p))) N :=
    hc1.sub hc2
  have hcr : ContinuousAt (fun y : ℝ ↦ y ^ (-2 : ℝ)) (N ^ (1 / (5 + p)) - N ^ (-p / (5 + p))) :=
    Real.continuousAt_rpow_const _ _ (Or.inl hg_pos.ne')
  exact (ContinuousAt.comp (f := fun x : ℝ ↦ x ^ (1 / (5 + p)) - x ^ (-p / (5 + p)))
    hcr hsub).continuousWithinAt

private lemma tendsto_criticalBalanceRatio_atTop {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (criticalBalanceRatio p) atTop (nhds 0) := by
  have hp0 : 0 < p := hp.1
  have hsp : 0 < 5 + p := by linarith
  have h1 : Tendsto (fun N : ℝ ↦ N ^ (1 / (5 + p))) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have h2 : Tendsto (fun N : ℝ ↦ N ^ (-(p / (5 + p)))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (div_pos hp0 hsp)
  have hg : Tendsto (fun N : ℝ ↦ N ^ (1 / (5 + p)) - N ^ (-p / (5 + p))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Filter.tendsto_atTop_add_const_right atTop (-1) h1)
    filter_upwards [h2.eventually (Iio_mem_nhds zero_lt_one)] with N hN
    have heq : -p / (5 + p) = -(p / (5 + p)) := by ring
    rw [heq]
    linarith
  have hsq : Tendsto (fun N : ℝ ↦ (N ^ (1 / (5 + p)) - N ^ (-p / (5 + p))) ^ (2 : ℕ))
      atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hg
  refine hsq.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hg_pos : 0 < N ^ (1 / (5 + p)) - N ^ (-p / (5 + p)) := by
    have ha : 1 < N ^ (1 / (5 + p)) := Real.one_lt_rpow hN (by positivity)
    have hb : N ^ (-p / (5 + p)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hN (div_neg_of_neg_of_pos (by linarith) hsp)
    linarith
  dsimp [criticalBalanceRatio]
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hg_pos.le, Real.rpow_natCast]

/-- **Theorem 12 (`thm:Nstar`, coercivity, strict unimodality, and integer/real minimizers)**:
For `p ∈ (0, 1)` and `K₁, K₂ > 0`, `networkTopoCost K₁ K₂ p` is continuous on `[2, ∞)`, coercive
as `N → ∞`, strictly unimodal on `[2, ∞)`, attains a minimum over integers `N ≥ 2`, and admits a
unique real minimizer on `[2, ∞)`. -/
theorem networkTopoCost_coercive_and_unimodal {K1 K2 p : ℝ}
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (networkTopoCost K1 K2 p) (Ici (2 : ℝ)) ∧
      Tendsto (networkTopoCost K1 K2 p) atTop atTop ∧
      (∃ Nreal ∈ Ici (2 : ℝ),
        StrictAntiOn (networkTopoCost K1 K2 p) (Icc (2 : ℝ) Nreal) ∧
        StrictMonoOn (networkTopoCost K1 K2 p) (Ici Nreal)) ∧
      (∃ Nstar : ℕ, 2 ≤ Nstar ∧
        ∀ N : ℕ, 2 ≤ N → networkTopoCost K1 K2 p Nstar ≤ networkTopoCost K1 K2 p N) ∧
      (∃! Nreal ∈ Ici (2 : ℝ), IsMinOn (networkTopoCost K1 K2 p) (Ici (2 : ℝ)) Nreal) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have ha1 : 0 < alpha1 p := by
    dsimp [alpha1]; exact div_pos (by linarith) (by linarith)
  have ha2 : 0 < alpha2 p := by
    dsimp [alpha2]; exact div_pos (by linarith) (by linarith)
  have hcont_ioi : ContinuousOn (networkTopoCost K1 K2 p) (Ioi (1 : ℝ)) := fun x hx ↦
    (hasDerivAt_networkTopoCost hp hx).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (networkTopoCost K1 K2 p) (Ici (2 : ℝ)) :=
    hcont_ioi.mono (fun _ hx ↦ lt_of_lt_of_le one_lt_two hx)
  have hcoerc : Tendsto (networkTopoCost K1 K2 p) atTop atTop := by
    have h2 : Tendsto (fun N : ℝ ↦ K2 * N ^ (alpha2 p)) atTop atTop :=
      Tendsto.const_mul_atTop hK2 (tendsto_rpow_atTop ha2)
    refine tendsto_atTop_mono' atTop ?_ h2
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hpos1 : 0 < 1 - N ^ (-alpha1 p) := one_sub_rpow_neg_pos hp hN
    have hterm1 : 0 ≤ K1 * (1 - N ^ (-alpha1 p))⁻¹ := by positivity
    dsimp [networkTopoCost]
    linarith
  set c : ℝ := (K2 * alpha2 p) / (K1 * alpha1 p)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hunim : ∃ Nreal ∈ Ici (2 : ℝ),
      StrictAntiOn (networkTopoCost K1 K2 p) (Icc (2 : ℝ) Nreal) ∧
      StrictMonoOn (networkTopoCost K1 K2 p) (Ici Nreal) := by
    by_cases hH2 : criticalBalanceRatio p 2 ≤ c
    · refine ⟨2, (le_rfl : (2 : ℝ) ≤ 2), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases hx with ⟨_, hx2⟩
        rcases hy with ⟨hy1, _⟩
        exfalso
        linarith
      · refine strictMonoOn_of_deriv_pos (convex_Ici 2) hcont fun x hx ↦ ?_
        rw [interior_Ici] at hx
        have hx1 : 1 < x := lt_trans one_lt_two hx
        rw [deriv_networkTopoCost_eq hK1 hp hx1]
        have hHlt : criticalBalanceRatio p x < criticalBalanceRatio p 2 :=
          strictAntiOn_criticalBalanceRatio hp one_lt_two hx1 hx
        have hx0 : 0 < x := lt_trans zero_lt_one hx1
        have hpref : 0 < K1 * alpha1 p * x ^ (alpha2 p - 1) := by positivity
        exact mul_pos hpref (by linarith)
    · push Not at hH2
      obtain ⟨M, hMc⟩ := ((tendsto_criticalBalanceRatio_atTop hp).eventually
        (Iio_mem_nhds hc_pos)).exists_forall_of_atTop
      set M' := max 2 M
      have h2M' : (2 : ℝ) ≤ M' := le_max_left 2 M
      have hMM' : M ≤ M' := le_max_right 2 M
      have hHM' : criticalBalanceRatio p M' < c := hMc M' hMM'
      have hcontH : ContinuousOn (criticalBalanceRatio p) (Icc 2 M') :=
        (continuousOn_criticalBalanceRatio hp).mono (fun _ hx ↦ lt_of_lt_of_le one_lt_two hx.1)
      obtain ⟨Nreal, hNmem, hHN⟩ :=
        intermediate_value_Icc' h2M' hcontH ⟨hHM'.le, hH2.le⟩
      refine ⟨Nreal, hNmem.1, ?_, ?_⟩
      · refine strictAntiOn_of_deriv_neg (convex_Icc 2 Nreal)
          (hcont.mono Set.Icc_subset_Ici_self) fun x hx ↦ ?_
        rw [interior_Icc] at hx
        have hx1 : 1 < x := lt_trans one_lt_two hx.1
        have hN1 : 1 < Nreal := lt_of_lt_of_le one_lt_two hNmem.1
        rw [deriv_networkTopoCost_eq hK1 hp hx1]
        have hHgt : criticalBalanceRatio p Nreal < criticalBalanceRatio p x :=
          strictAntiOn_criticalBalanceRatio hp hx1 hN1 hx.2
        have hx0 : 0 < x := lt_trans zero_lt_one hx1
        have hpref : 0 < K1 * alpha1 p * x ^ (alpha2 p - 1) := by positivity
        exact mul_neg_of_pos_of_neg hpref (by linarith)
      · refine strictMonoOn_of_deriv_pos (convex_Ici Nreal)
          (hcont.mono (Set.Ici_subset_Ici.mpr hNmem.1)) fun x hx ↦ ?_
        rw [interior_Ici] at hx
        have hN1 : 1 < Nreal := lt_of_lt_of_le one_lt_two hNmem.1
        have hx1 : 1 < x := lt_trans hN1 hx
        rw [deriv_networkTopoCost_eq hK1 hp hx1]
        have hHlt : criticalBalanceRatio p x < criticalBalanceRatio p Nreal :=
          strictAntiOn_criticalBalanceRatio hp hN1 hx1 hx
        have hx0 : 0 < x := lt_trans zero_lt_one hx1
        have hpref : 0 < K1 * alpha1 p * x ^ (alpha2 p - 1) := by positivity
        exact mul_pos hpref (by linarith)
  have hnat_min : ∃ Nstar : ℕ, 2 ≤ Nstar ∧
      ∀ N : ℕ, 2 ≤ N → networkTopoCost K1 K2 p Nstar ≤ networkTopoCost K1 K2 p N := by
    obtain ⟨M, hM⟩ :=
      (hcoerc.eventually (eventually_ge_atTop (networkTopoCost K1 K2 p 2))).exists_forall_of_atTop
    set B : ℕ := max 2 (Nat.ceil M)
    have h2B : 2 ≤ B := le_max_left 2 _
    have hne : (Finset.Icc 2 B).Nonempty := Finset.nonempty_Icc.mpr h2B
    obtain ⟨Nstar, hNstar_mem, hNstar_min⟩ :=
      Finset.exists_min_image (Finset.Icc 2 B) (fun n : ℕ ↦ networkTopoCost K1 K2 p n) hne
    refine ⟨Nstar, (Finset.mem_Icc.mp hNstar_mem).1, fun N hN ↦ ?_⟩
    by_cases hNB : N ≤ B
    · exact hNstar_min N (Finset.mem_Icc.mpr ⟨hN, hNB⟩)
    · push Not at hNB
      have h2_min : networkTopoCost K1 K2 p Nstar ≤ networkTopoCost K1 K2 p 2 := by
        simpa using hNstar_min 2 (Finset.mem_Icc.mpr ⟨le_rfl, h2B⟩)
      have hMN : M ≤ (N : ℝ) := by
        have hceil : Nat.ceil M ≤ N := le_trans (le_max_right 2 _) hNB.le
        exact le_trans (Nat.le_ceil M) (Nat.cast_le.mpr hceil)
      exact le_trans h2_min (hM N hMN)
  have hreal_min : ∃! Nreal ∈ Ici (2 : ℝ),
    IsMinOn (networkTopoCost K1 K2 p) (Ici (2 : ℝ)) Nreal := by
    obtain ⟨Nreal, hN2, hanti, hmono⟩ := hunim
    have hstrict : ∀ x ∈ Ici (2 : ℝ), x ≠ Nreal →
        networkTopoCost K1 K2 p Nreal < networkTopoCost K1 K2 p x := by
      intro x hx hne
      rcases lt_trichotomy x Nreal with hlt | rfl | hgt
      · exact hanti ⟨hx, hlt.le⟩ ⟨hN2, le_rfl⟩ hlt
      · exact (hne rfl).elim
      · exact hmono le_rfl hgt.le hgt
    refine ⟨Nreal, ⟨hN2, fun x hx ↦ ?_⟩, fun y ⟨hy2, hy_min⟩ ↦ ?_⟩
    · by_cases hxy : x = Nreal
      · subst hxy; exact le_rfl
      · exact (hstrict x hx hxy).le
    · by_contra hne
      have h1 := hstrict y hy2 hne
      have h2 : networkTopoCost K1 K2 p y ≤ networkTopoCost K1 K2 p Nreal := hy_min hN2
      linarith
  exact ⟨hcont, hcoerc, hunim, hnat_min, hreal_min⟩

private lemma alpha2_p077_bounds :
    (3 : ℝ) ^ (alpha2 0.77) < 41797 / 40000 ∧
      (10277 / 10000 : ℝ) < (2 : ℝ) ^ (alpha2 0.77) := by
  have ha2 : alpha2 0.77 = 23 / 577 := by dsimp [alpha2]; norm_num
  rw [ha2]
  constructor
  · have h1 : (3 : ℝ) ^ (23 / 577 : ℝ) < (3 : ℝ) ^ (1 / 25 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (by norm_num)
    have h2 : (3 : ℝ) ^ (1 / 25 : ℝ) < 41797 / 40000 := by
      have hpow : ((3 : ℝ) ^ (1 / 25 : ℝ)) ^ (25 : ℕ) < (41797 / 40000 : ℝ) ^ (25 : ℕ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 25 : ℝ)) 25, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 25 (by norm_num) hpow
    linarith
  · have h1 : (2 : ℝ) ^ (3 / 76 : ℝ) < (2 : ℝ) ^ (23 / 577 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    have h2 : (10277 / 10000 : ℝ) < (2 : ℝ) ^ (3 / 76 : ℝ) := by
      have hpow : (10277 / 10000 : ℝ) ^ (76 : ℕ) < ((2 : ℝ) ^ (3 / 76 : ℝ)) ^ (76 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 76 : ℝ)) 76, ← Real.rpow_mul zero_le_two]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 76 (by positivity) hpow
    linarith

/-- **Corollary 13 (`cor:noise`, shallow gradient of junction cost)**: Mean-value bounds for
the incremental junction cost `K₂ ((N + 1)^(α₂) - N^(α₂))` and the `< 0.017` relative gap at
`p = 0.77, N = 2`. -/
theorem junction_cost_shallow_gradient {K2 p N : ℝ}
    (hK2 : 0 < K2) (hp : p ∈ Ioo (0 : ℝ) 1) (hN : 2 ≤ N) :
    (K2 * alpha2 p * (N + 1) ^ (alpha2 p - 1) < K2 * ((N + 1) ^ (alpha2 p) - N ^ (alpha2 p)) ∧
      K2 * ((N + 1) ^ (alpha2 p) - N ^ (alpha2 p)) < K2 * alpha2 p * N ^ (alpha2 p - 1)) ∧
      ((3 : ℝ) ^ (alpha2 0.77) - (2 : ℝ) ^ (alpha2 0.77)) / (2 : ℝ) ^ (alpha2 0.77) < 0.017 := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have ha2_pos : 0 < alpha2 p := by
    dsimp [alpha2]; exact div_pos (by linarith) (by linarith)
  have ha2_lt_one : alpha2 p < 1 := by
    dsimp [alpha2]; rw [div_lt_one (by linarith)]; linarith
  have hN0 : 0 < N := by linarith
  have hNN1 : N < N + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (alpha2 p)) (Icc N (N + 1)) := fun x hx ↦
    (Real.continuousAt_rpow_const x (alpha2 p)
      (Or.inl (lt_of_lt_of_le hN0 hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo N (N + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (alpha2 p)) (alpha2 p * x ^ (alpha2 p - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_trans hN0 hx.1).ne')
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (alpha2 p))
    (fun x : ℝ ↦ alpha2 p * x ^ (alpha2 p - 1)) hNN1 hcont hderiv
  have hsub1 : (N + 1) - N = 1 := by ring
  rw [hsub1, div_one] at hc_eq
  have hlo : (N + 1) ^ (alpha2 p - 1) < c ^ (alpha2 p - 1) :=
    rpow_lt_rpow_of_neg_topo (lt_trans hN0 hc_mem.1) hc_mem.2 (by linarith)
  have hhi : c ^ (alpha2 p - 1) < N ^ (alpha2 p - 1) :=
    rpow_lt_rpow_of_neg_topo hN0 hc_mem.1 (by linarith)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1 : alpha2 p * (N + 1) ^ (alpha2 p - 1) < alpha2 p * c ^ (alpha2 p - 1) :=
      mul_lt_mul_of_pos_left hlo ha2_pos
    have h2 : K2 * (alpha2 p * (N + 1) ^ (alpha2 p - 1)) < K2 * (alpha2 p * c ^ (alpha2 p - 1)) :=
      mul_lt_mul_of_pos_left h1 hK2
    rw [hc_eq] at h2
    linarith
  · have h1 : alpha2 p * c ^ (alpha2 p - 1) < alpha2 p * N ^ (alpha2 p - 1) :=
      mul_lt_mul_of_pos_left hhi ha2_pos
    have h2 : K2 * (alpha2 p * c ^ (alpha2 p - 1)) < K2 * (alpha2 p * N ^ (alpha2 p - 1)) :=
      mul_lt_mul_of_pos_left h1 hK2
    rw [hc_eq] at h2
    linarith
  · obtain ⟨h3, h2⟩ := alpha2_p077_bounds
    rw [div_lt_iff₀ (by positivity)]
    linarith

/-- Critical junction-to-tube cost ratio threshold `τ(p)` selecting binary branching `N = 2`
(`prop:keff`). -/
@[expose] noncomputable def binarySelectionThreshold (p : ℝ) : ℝ :=
  ((1 - 2 ^ (-alpha1 p))⁻¹ - (1 - 3 ^ (-alpha1 p))⁻¹) / (3 ^ (alpha2 p) - 2 ^ (alpha2 p))

/-- **Proposition 14 (`prop:keff`, static uniqueness of binary branching)**: For `p ∈ (0, 1)`
and `K₁, K₂ > 0`, `N = 2` strictly beats every integer `N ≥ 3` if and only if
`binarySelectionThreshold p < K₂ / K₁`. -/
theorem binary_branching_unique_iff {K1 K2 p : ℝ}
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∀ N : ℕ, 3 ≤ N → networkTopoCost K1 K2 p 2 < networkTopoCost K1 K2 p N) ↔
      binarySelectionThreshold p < K2 / K1 := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have ha2 : 0 < alpha2 p := by
    dsimp [alpha2]; exact div_pos (by linarith) (by linarith)
  have hden_pos : 0 < (3 : ℝ) ^ (alpha2 p) - (2 : ℝ) ^ (alpha2 p) := by
    have hlt := Real.rpow_lt_rpow (by norm_num) (by norm_num : (2 : ℝ) < 3) ha2
    linarith
  have h23_iff : networkTopoCost K1 K2 p 2 < networkTopoCost K1 K2 p 3 ↔
      binarySelectionThreshold p < K2 / K1 := by
    dsimp [networkTopoCost, binarySelectionThreshold]
    rw [div_lt_div_iff₀ hden_pos hK1]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro hall
    have h3 := hall 3 le_rfl
    norm_num at h3
    exact h23_iff.mp h3
  · intro hthresh
    have h23 : networkTopoCost K1 K2 p 2 < networkTopoCost K1 K2 p 3 := h23_iff.mpr hthresh
    obtain ⟨_, _, ⟨Nreal, hN2, hanti, hmono⟩, _⟩ :=
      networkTopoCost_coercive_and_unimodal hK1 hK2 hp
    have hNlt3 : Nreal < 3 := by
      by_contra hle
      push Not at hle
      have hcontra := hanti ⟨le_rfl, hN2⟩ ⟨by norm_num, hle⟩ (by norm_num : (2 : ℝ) < 3)
      linarith
    intro N hN
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have h3N : networkTopoCost K1 K2 p 3 ≤ networkTopoCost K1 K2 p N :=
      hmono.monotoneOn (le_of_lt hNlt3) (le_trans (le_of_lt hNlt3) hN3) hN3
    exact lt_of_lt_of_le h23 h3N

/-- **Corollary 15 (`cor:static_insufficiency`)**: Under empirical coronary parameters
(`p = 0.77`, `m_w = 20000`, `b = 1500`, `c₀ = 0.041`, `λ = 10`, `Ω_junc = 2.4`, `r₀ = 0.0015`),
`K₂ / K₁ < 1 < 100 < τ(0.77)`, so purely steady-flow optimization fails to select `N = 2`. -/
theorem coronary_static_insufficiency :
    let p : ℝ := 0.77
    let mw : ℝ := 20000
    let b : ℝ := 1500
    let c0 : ℝ := 0.041
    let lam : ℝ := 10
    let omegaJunc : ℝ := 2.4
    let r0 : ℝ := 0.0015
    let ratio : ℝ := (mw * omegaJunc * c0) / (Real.pi * lam * b) * r0 ^ (p - 1)
    ratio < 1 ∧ 100 < binarySelectionThreshold p ∧ ¬ (binarySelectionThreshold p < ratio) ∧
      ∃ N : ℕ, 3 ≤ N ∧ networkTopoCost 1 ratio p N ≤ networkTopoCost 1 ratio p 2 := by
  dsimp only
  set ratio : ℝ := (20000 * 2.4 * 0.041) / (Real.pi * 10 * 1500) * (0.0015 : ℝ) ^ ((0.77 : ℝ) - 1)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrpow_pos : 0 < (0.0015 : ℝ) ^ ((0.77 : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hratio_pos : 0 < ratio := by dsimp [ratio]; positivity
  have hratio_lt1 : ratio < 1 := by
    have hrpow_lt5 : (0.0015 : ℝ) ^ ((0.77 : ℝ) - 1) < 5 := by
      have hexp : ((0.77 : ℝ) - 1) = -23 / 100 := by norm_num
      rw [hexp]
      have hpow : ((0.0015 : ℝ) ^ (-23 / 100 : ℝ)) ^ (100 : ℕ) < (5 : ℝ) ^ (100 : ℕ) := by
        rw [← Real.rpow_natCast ((0.0015 : ℝ) ^ (-23 / 100 : ℝ)) 100,
          ← Real.rpow_mul (by norm_num)]
        have h23 : (0.0015 : ℝ) ^ (-23 / 100 * (100 : ℕ) : ℝ) = ((0.0015 : ℝ) ^ (23 : ℕ))⁻¹ := by
          rw [show (-23 / 100 * (100 : ℕ) : ℝ) = -((23 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by norm_num), Real.rpow_natCast]
        rw [h23]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 100 (by norm_num) hpow
    have hcoeff : (20000 * 2.4 * 0.041) / (Real.pi * 10 * 1500) < 1 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp [ratio]
    nlinarith
  have hthresh : 100 < binarySelectionThreshold 0.77 := by
    obtain ⟨h3_a2, h2_a2⟩ := alpha2_p077_bounds
    have ha1 : alpha1 0.77 = 177 / 577 := by dsimp [alpha1]; norm_num
    have h2_a1 : (40421 / 50000 : ℝ) < (2 : ℝ) ^ (-alpha1 0.77) := by
      rw [ha1]
      have hstep1 : (2 : ℝ) ^ (-27 / 88 : ℝ) < (2 : ℝ) ^ (-(177 / 577 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
      have hstep2 : (40421 / 50000 : ℝ) < (2 : ℝ) ^ (-27 / 88 : ℝ) := by
        have hpow : (40421 / 50000 : ℝ) ^ (88 : ℕ) < ((2 : ℝ) ^ (-27 / 88 : ℝ)) ^ (88 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-27 / 88 : ℝ)) 88, ← Real.rpow_mul zero_le_two]
          have h27 : (2 : ℝ) ^ (-27 / 88 * (88 : ℕ) : ℝ) = ((2 : ℝ) ^ (27 : ℕ))⁻¹ := by
            rw [show (-27 / 88 * (88 : ℕ) : ℝ) = -((27 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg zero_le_two, Real.rpow_natCast]
          rw [h27]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 88 (by positivity) hpow
      linarith
    have h3_a1 : (3 : ℝ) ^ (-alpha1 0.77) < 714 / 1000 := by
      rw [ha1]
      have hstep1 : (3 : ℝ) ^ (-(177 / 577 : ℝ)) < (3 : ℝ) ^ (-23 / 75 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (by norm_num)
      have hstep2 : (3 : ℝ) ^ (-23 / 75 : ℝ) < 714 / 1000 := by
        have hpow : ((3 : ℝ) ^ (-23 / 75 : ℝ)) ^ (75 : ℕ) < (714 / 1000 : ℝ) ^ (75 : ℕ) := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ (-23 / 75 : ℝ)) 75, ← Real.rpow_mul (by norm_num)]
          have h23 : (3 : ℝ) ^ (-23 / 75 * (75 : ℕ) : ℝ) = ((3 : ℝ) ^ (23 : ℕ))⁻¹ := by
            rw [show (-23 / 75 * (75 : ℕ) : ℝ) = -((23 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg (by norm_num), Real.rpow_natCast]
          rw [h23]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 75 (by norm_num) hpow
      linarith
    have h2_a1_lt1 : (2 : ℝ) ^ (-alpha1 0.77) < 1 := by
      rw [ha1]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have h3_a1_lt1 : (3 : ℝ) ^ (-alpha1 0.77) < 1 := by
      rw [ha1]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) (by norm_num)
    have hinv2 : (50000 / 9579 : ℝ) < (1 - (2 : ℝ) ^ (-alpha1 0.77))⁻¹ := by
      rw [show (50000 / 9579 : ℝ) = (1 - 40421 / 50000)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by linarith) (by linarith)
    have hinv3 : (1 - (3 : ℝ) ^ (-alpha1 0.77))⁻¹ < 500 / 143 := by
      rw [show (500 / 143 : ℝ) = (1 - 714 / 1000)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by linarith) (by linarith)
    have hden_pos : 0 < (3 : ℝ) ^ (alpha2 0.77) - (2 : ℝ) ^ (alpha2 0.77) := by
      have ha2_pos : 0 < alpha2 0.77 := by dsimp [alpha2]; norm_num
      have hlt := Real.rpow_lt_rpow (by norm_num) (by norm_num : (2 : ℝ) < 3) ha2_pos
      linarith
    dsimp [binarySelectionThreshold]
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hnot : ¬ (binarySelectionThreshold 0.77 < ratio) := by linarith
  have hp : (0.77 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hiff := binary_branching_unique_iff zero_lt_one hratio_pos hp
  rw [div_one] at hiff
  have hex : ∃ N : ℕ, 3 ≤ N ∧ networkTopoCost 1 ratio 0.77 N ≤ networkTopoCost 1 ratio 0.77 2 := by
    by_contra hall
    push Not at hall
    exact hnot (hiff.mp hall)
  exact ⟨hratio_lt1, hthresh, hnot, hex⟩

/-- **Subsection 5.1 (`sec:non-isometric`)**: Under non-isometric length scaling `L = k r^β`, the
wall-dominated daughter cost exponent `1 - 2 (1 + p + β) / (5 + p)` is positive iff
`β < (3 - p) / 2`, which evaluates to `1.115` at `p = 0.77`, and the `N`-furcation daughter cost
scales as `N^(1 - 2 (1 + p + β) / (5 + p)) r₀^(1 + p + β)`. -/
theorem non_isometric_binary_stability {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    (0 < 1 - 2 * (1 + p + β) / (5 + p) ↔ β < (3 - p) / 2) ∧
      (3 - (0.77 : ℝ)) / 2 = 1.115 ∧
      ∀ N r₀ : ℝ, 0 < N → 0 < r₀ →
        N * (N ^ (-2 / (5 + p)) * r₀) ^ (1 + p + β) =
          N ^ (1 - 2 * (1 + p + β) / (5 + p)) * r₀ ^ (1 + p + β) := by
  have hsp : 0 < 5 + p := by linarith [hp.1]
  refine ⟨?_, by norm_num, ?_⟩
  · rw [sub_pos, div_lt_one hsp, lt_div_iff₀ zero_lt_two]
    constructor <;> intro h <;> linarith
  · intro N r₀ hN hr₀
    rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) hr₀.le, ← Real.rpow_mul hN.le, ← mul_assoc]
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 2
    field_simp [hsp.ne']
    ring

/-- **Section 6 (`tab:materials`)**: Single-term wall-dominated branching exponent `(5 + p) / 2`
across coronary (`p = 0.77`), pulmonary (`p = 0.60`), and xylem/pressure-pipe (`p = 1.00`)
networks. -/
theorem cross_network_exponent_bounds :
    (5 + (0.77 : ℝ)) / 2 = 2.885 ∧
      (5 + (0.60 : ℝ)) / 2 = 2.800 ∧
      (5 + (1.00 : ℝ)) / 2 = 3 := by
  norm_num

private lemma rpow100_eval {v : ℝ} (hv : 0 < v) :
    (v ^ (100 : ℕ)) ^ (6 : ℝ) = (v ^ (100 : ℕ)) ^ (6 : ℕ) ∧
      (v ^ (100 : ℕ)) ^ (5 + (0.77 : ℝ)) = (v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ) ∧
      (v ^ (100 : ℕ)) ^ (0.77 : ℝ) = v ^ (77 : ℕ) ∧
      (v ^ (100 : ℕ)) ^ ((0.77 : ℝ) - 1) = (v ^ (23 : ℕ))⁻¹ := by
  have hbase : ((v ^ (100 : ℕ)) : ℝ) = v ^ ((100 : ℕ) : ℝ) := (Real.rpow_natCast v 100).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · nth_rw 1 [hbase]
    rw [← Real.rpow_mul hv.le]
    push_cast
    rw [show (100 : ℝ) * (5 + 0.77) = ((5 * 100 + 77 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, pow_add, mul_comm 5 100, pow_mul]
  · rw [hbase, ← Real.rpow_mul hv.le]
    push_cast
    rw [show (100 : ℝ) * 0.77 = ((77 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · rw [hbase, ← Real.rpow_mul hv.le]
    push_cast
    rw [show (100 : ℝ) * (0.77 - 1) = -((23 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hv.le, Real.rpow_natCast]

private lemma pi_sq_bounds :
    (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 ∧ Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by linarith [Real.pi_lt_d6]
  exact ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩

private lemma optimalRadius_gt_pow100 {μ b mw c0 Q v : ℝ}
    (hμ : 0 < μ) (hb : 0 < b) (hmw : 0 < mw) (hc0 : 0 < c0) (hQ : 0 < Q) (hv : 0 < v)
    (hnum : (3.1416 : ℝ) ^ 2 *
        (2 * b * (v ^ (100 : ℕ)) ^ (6 : ℕ) +
          (1 + 0.77) * 2 * mw * c0 * ((v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ))) <
      32 * μ * Q ^ 2) :
    v ^ (100 : ℕ) <
      optimalRadius (8 * μ / Real.pi) (b * Real.pi) (2 * Real.pi * mw * c0) 0.77 Q := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < 8 * μ / Real.pi := by positivity
  have hB : 0 < b * Real.pi := by positivity
  have hC : 0 < 2 * Real.pi * mw * c0 := by positivity
  have hBC : 0 < b * Real.pi + 2 * Real.pi * mw * c0 := add_pos hB hC
  have hp : (0 : ℝ) < 0.77 := by norm_num
  have hr_pos := optimalRadius_pos ha hB.le hC.le hBC hp hQ
  have hchar := optimalRadius_char ha hB.le hC.le hBC hp hQ
  obtain ⟨h6, h577, _, _⟩ := rpow100_eval hv
  have hpi_hi := pi_sq_bounds.2
  have hpos_sum : 0 < 2 * b * (v ^ (100 : ℕ)) ^ (6 : ℕ) +
      (1 + 0.77) * 2 * mw * c0 * ((v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ)) := by
    positivity
  have hpi_mul : Real.pi * maintenanceMarginal (b * Real.pi) (2 * Real.pi * mw * c0) 0.77
      (v ^ (100 : ℕ)) < Real.pi * (4 * (8 * μ / Real.pi) * Q ^ 2) := by
    rw [maintenanceMarginal_def, h6, h577]
    have h1 : Real.pi * (2 * (b * Real.pi) * (v ^ (100 : ℕ)) ^ (6 : ℕ) +
        (1 + 0.77) * (2 * Real.pi * mw * c0) * ((v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ))) =
      Real.pi ^ 2 * (2 * b * (v ^ (100 : ℕ)) ^ (6 : ℕ) +
        (1 + 0.77) * 2 * mw * c0 * ((v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ))) := by ring
    have h2 : Real.pi * (4 * (8 * μ / Real.pi) * Q ^ 2) = 32 * μ * Q ^ 2 := by
      field_simp [hpi.ne']
      ring
    rw [h1, h2]
    nlinarith
  have hmarg : maintenanceMarginal (b * Real.pi) (2 * Real.pi * mw * c0) 0.77 (v ^ (100 : ℕ)) <
      maintenanceMarginal (b * Real.pi) (2 * Real.pi * mw * c0) 0.77
        (optimalRadius (8 * μ / Real.pi) (b * Real.pi) (2 * Real.pi * mw * c0) 0.77 Q) := by
    rw [hchar]
    exact lt_of_mul_lt_mul_left hpi_mul hpi.le
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [heq] at hmarg; exact lt_irrefl _ hmarg
  · have := strictMonoOn_maintenanceMarginal hB.le hC.le hBC hp hr_pos (pow_pos hv 100) hgt
    linarith

private lemma optimalRadius_lt_pow100 {μ b mw c0 Q v : ℝ}
    (hμ : 0 < μ) (hb : 0 < b) (hmw : 0 < mw) (hc0 : 0 < c0) (hQ : 0 < Q) (hv : 0 < v)
    (hnum : 32 * μ * Q ^ 2 <
      (3.1415 : ℝ) ^ 2 *
        (2 * b * (v ^ (100 : ℕ)) ^ (6 : ℕ) +
          (1 + 0.77) * 2 * mw * c0 * ((v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ)))) :
    optimalRadius (8 * μ / Real.pi) (b * Real.pi) (2 * Real.pi * mw * c0) 0.77 Q <
      v ^ (100 : ℕ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < 8 * μ / Real.pi := by positivity
  have hB : 0 < b * Real.pi := by positivity
  have hC : 0 < 2 * Real.pi * mw * c0 := by positivity
  have hBC : 0 < b * Real.pi + 2 * Real.pi * mw * c0 := add_pos hB hC
  have hp : (0 : ℝ) < 0.77 := by norm_num
  have hr_pos := optimalRadius_pos ha hB.le hC.le hBC hp hQ
  have hchar := optimalRadius_char ha hB.le hC.le hBC hp hQ
  obtain ⟨h6, h577, _, _⟩ := rpow100_eval hv
  have hpi_lo := pi_sq_bounds.1
  have hpos_sum : 0 < 2 * b * (v ^ (100 : ℕ)) ^ (6 : ℕ) +
      (1 + 0.77) * 2 * mw * c0 * ((v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ)) := by
    positivity
  have hpi_mul : Real.pi * (4 * (8 * μ / Real.pi) * Q ^ 2) <
      Real.pi * maintenanceMarginal (b * Real.pi) (2 * Real.pi * mw * c0) 0.77
        (v ^ (100 : ℕ)) := by
    rw [maintenanceMarginal_def, h6, h577]
    have h1 : Real.pi * (2 * (b * Real.pi) * (v ^ (100 : ℕ)) ^ (6 : ℕ) +
        (1 + 0.77) * (2 * Real.pi * mw * c0) * ((v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ))) =
      Real.pi ^ 2 * (2 * b * (v ^ (100 : ℕ)) ^ (6 : ℕ) +
        (1 + 0.77) * 2 * mw * c0 * ((v ^ (100 : ℕ)) ^ (5 : ℕ) * v ^ (77 : ℕ))) := by ring
    have h2 : Real.pi * (4 * (8 * μ / Real.pi) * Q ^ 2) = 32 * μ * Q ^ 2 := by
      field_simp [hpi.ne']
      ring
    rw [h1, h2]
    nlinarith
  have hmarg : maintenanceMarginal (b * Real.pi) (2 * Real.pi * mw * c0) 0.77
        (optimalRadius (8 * μ / Real.pi) (b * Real.pi) (2 * Real.pi * mw * c0) 0.77 Q) <
      maintenanceMarginal (b * Real.pi) (2 * Real.pi * mw * c0) 0.77 (v ^ (100 : ℕ)) := by
    rw [hchar]
    exact lt_of_mul_lt_mul_left hpi_mul hpi.le
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [heq] at hmarg; exact lt_irrefl _ hmarg
  · have := strictMonoOn_maintenanceMarginal hB.le hC.le hBC hp (pow_pos hv 100) hr_pos hgt
    linarith

private lemma optimalRadius_anti_wallCost {a B C₁ C₂ p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hp : 0 < p) (hQ : 0 < Q) :
    optimalRadius a B C₂ p Q ≤ optimalRadius a B C₁ p Q := by
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hC₁₂
  have hBC₁ : 0 < B + C₁ := add_pos hB hC₁
  have hBC₂ : 0 < B + C₂ := add_pos hB hC₂
  set r₁ := optimalRadius a B C₁ p Q
  set r₂ := optimalRadius a B C₂ p Q
  have hr₁ := optimalRadius_pos ha hB.le hC₁.le hBC₁ hp hQ
  have hr₂ := optimalRadius_pos ha hB.le hC₂.le hBC₂ hp hQ
  have hc₁ := optimalRadius_char ha hB.le hC₁.le hBC₁ hp hQ
  have hc₂ := optimalRadius_char ha hB.le hC₂.le hBC₂ hp hQ
  have hmarg : maintenanceMarginal B C₁ p r₂ ≤ maintenanceMarginal B C₁ p r₁ := by
    rw [hc₁, ← hc₂, maintenanceMarginal_def, maintenanceMarginal_def]
    have hp1 : 0 < 1 + p := by linarith
    have hrp : 0 < r₂ ^ (5 + p) := Real.rpow_pos_of_pos hr₂ _
    have hmul : (1 + p) * C₁ * r₂ ^ (5 + p) ≤ (1 + p) * C₂ * r₂ ^ (5 + p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁₂ hp1.le) hrp.le
    linarith
  by_contra hlt
  push Not at hlt
  have := strictMonoOn_maintenanceMarginal hB.le hC₁.le hBC₁ hp hr₁ hr₂ hlt
  linarith

private lemma lam_bounds_of_pow100 {b mw c0 r₀ v_r_lo v_r_hi : ℝ}
    (hb : 0 < b) (hmw : 0 < mw) (hc0 : 0 < c0)
    (hv_r_lo : 0 < v_r_lo) (hv_r_hi : 0 < v_r_hi) (hr₀ : 0 < r₀)
    (hr_lo : v_r_lo ^ (100 : ℕ) < r₀) (hr_hi : r₀ < v_r_hi ^ (100 : ℕ)) :
    (1 + 0.77) * mw * c0 / (b * v_r_hi ^ (23 : ℕ)) <
        (1 + 0.77) * (2 * Real.pi * mw * c0) * r₀ ^ ((0.77 : ℝ) - 1) / (2 * (b * Real.pi)) ∧
      (1 + 0.77) * (2 * Real.pi * mw * c0) * r₀ ^ ((0.77 : ℝ) - 1) / (2 * (b * Real.pi)) <
        (1 + 0.77) * mw * c0 / (b * v_r_lo ^ (23 : ℕ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlam_simp :
      (1 + 0.77) * (2 * Real.pi * mw * c0) * r₀ ^ ((0.77 : ℝ) - 1) / (2 * (b * Real.pi)) =
        (1 + 0.77) * mw * c0 / b * r₀ ^ ((0.77 : ℝ) - 1) := by
    field_simp [hpi.ne', hb.ne']
  rw [hlam_simp]
  have hr_lo_neg : r₀ ^ ((0.77 : ℝ) - 1) < (v_r_lo ^ (100 : ℕ)) ^ ((0.77 : ℝ) - 1) :=
    rpow_lt_rpow_of_neg_topo (pow_pos hv_r_lo 100) hr_lo (by norm_num)
  have hr_hi_neg : (v_r_hi ^ (100 : ℕ)) ^ ((0.77 : ℝ) - 1) < r₀ ^ ((0.77 : ℝ) - 1) :=
    rpow_lt_rpow_of_neg_topo hr₀ hr_hi (by norm_num)
  rw [(rpow100_eval hv_r_lo).2.2.2] at hr_lo_neg
  rw [(rpow100_eval hv_r_hi).2.2.2] at hr_hi_neg
  constructor
  · rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) hb]
    calc (1 + 0.77) * mw * c0 * b
        = ((1 + 0.77) * mw * c0 * b) * ((v_r_hi ^ (23 : ℕ))⁻¹ * v_r_hi ^ (23 : ℕ)) := by
            rw [inv_mul_cancel₀ (pow_pos hv_r_hi 23).ne', mul_one]
      _ < ((1 + 0.77) * mw * c0 * b) * (r₀ ^ ((0.77 : ℝ) - 1) * v_r_hi ^ (23 : ℕ)) := by
            gcongr
      _ = (1 + 0.77) * mw * c0 * r₀ ^ ((0.77 : ℝ) - 1) * (b * v_r_hi ^ (23 : ℕ)) := by ring
  · rw [div_mul_eq_mul_div, div_lt_div_iff₀ hb (by positivity)]
    calc (1 + 0.77) * mw * c0 * r₀ ^ ((0.77 : ℝ) - 1) * (b * v_r_lo ^ (23 : ℕ))
        = ((1 + 0.77) * mw * c0 * b) * (r₀ ^ ((0.77 : ℝ) - 1) * v_r_lo ^ (23 : ℕ)) := by ring
      _ < ((1 + 0.77) * mw * c0 * b) * ((v_r_lo ^ (23 : ℕ))⁻¹ * v_r_lo ^ (23 : ℕ)) := by
            gcongr
      _ = (1 + 0.77) * mw * c0 * b := by
            rw [inv_mul_cancel₀ (pow_pos hv_r_lo 23).ne', mul_one]

private lemma poly_signs_of_lam_bounds {lam lam_lo lam_hi v_lo v_hi : ℝ}
    (hlam_lo : 0 < lam_lo) (hlam1 : lam_lo < lam) (hlam2 : lam < lam_hi)
    (hv_lo0 : 0 < v_lo) (hv_hi0 : 0 < v_hi) (hv_hi1 : v_hi < 1)
    (h4p577_lo : 1 ≤ 4 * ((v_lo ^ (100 : ℕ)) ^ (5 : ℕ) * v_lo ^ (77 : ℕ)))
    (hpoly_lo : 4 * (v_lo ^ (100 : ℕ)) ^ (6 : ℕ) +
        4 * lam_hi * ((v_lo ^ (100 : ℕ)) ^ (5 : ℕ) * v_lo ^ (77 : ℕ)) - 1 - lam_hi < 0)
    (hpoly_hi : 0 < 4 * (v_hi ^ (100 : ℕ)) ^ (6 : ℕ) +
        4 * lam_lo * ((v_hi ^ (100 : ℕ)) ^ (5 : ℕ) * v_hi ^ (77 : ℕ)) - 1 - lam_lo) :
    branchingRatioPoly 0.77 lam (v_lo ^ (100 : ℕ)) < 0 ∧
      0 < branchingRatioPoly 0.77 lam (v_hi ^ (100 : ℕ)) := by
  constructor
  · rw [branchingRatioPoly_def]
    obtain ⟨h6, h577, _, _⟩ := rpow100_eval hv_lo0
    rw [h6, h577]
    set p6 := (v_lo ^ (100 : ℕ)) ^ (6 : ℕ)
    set p577 := (v_lo ^ (100 : ℕ)) ^ (5 : ℕ) * v_lo ^ (77 : ℕ)
    have hp577_nonneg : 0 ≤ 4 * p577 - 1 := by linarith
    have hmul : lam * (4 * p577 - 1) ≤ lam_hi * (4 * p577 - 1) :=
      mul_le_mul_of_nonneg_right hlam2.le hp577_nonneg
    linarith
  · rw [branchingRatioPoly_def]
    obtain ⟨h6, h577, _, _⟩ := rpow100_eval hv_hi0
    rw [h6, h577]
    set p6 := (v_hi ^ (100 : ℕ)) ^ (6 : ℕ)
    set p577 := (v_hi ^ (100 : ℕ)) ^ (5 : ℕ) * v_hi ^ (77 : ℕ)
    have hp6_lt : p6 < p577 := by
      dsimp [p6, p577]
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right_of_lt_one₀ hv_hi0 hv_hi1 (by norm_num)
    have hp577_pos : 0 < 4 * p577 - 1 := by
      by_cases h : 4 * p6 < 1
      · exact pos_of_mul_pos_right (by linarith) hlam_lo.le
      · linarith
    have hmul : lam_lo * (4 * p577 - 1) < lam * (4 * p577 - 1) :=
      mul_lt_mul_of_pos_right hlam1 hp577_pos
    linarith

private lemma exponent_bounds_of_inv_pow100 {inv_ρ v_lo v_hi : ℝ} {u_lo d_lo u_hi d_hi : ℕ}
    (hinv_gt1 : 1 < inv_ρ)
    (hv_lo0 : 0 < v_lo) (_hv_lo1 : v_lo < 1) (hv_hi0 : 0 < v_hi) (_hv_hi1 : v_hi < 1)
    (hu_lo : 0 < u_lo) (hd_lo : 0 < d_lo) (hu_hi : 0 < u_hi) (hd_hi : 0 < d_hi)
    (hinv_lo : (v_hi⁻¹) ^ (100 : ℕ) < inv_ρ) (hinv_hi : inv_ρ < (v_lo⁻¹) ^ (100 : ℕ))
    (hexp_lo : 1 < (2 : ℝ) ^ d_lo * (v_lo ^ (100 : ℕ)) ^ u_lo)
    (hexp_hi : (2 : ℝ) ^ d_hi * (v_hi ^ (100 : ℕ)) ^ u_hi < 1) :
    (u_lo : ℝ) / d_lo < Real.log 2 / Real.log inv_ρ ∧
      Real.log 2 / Real.log inv_ρ < (u_hi : ℝ) / d_hi := by
  have hlog_den : 0 < Real.log inv_ρ := Real.log_pos hinv_gt1
  have hu_lo_pos : (0 : ℝ) < u_lo := Nat.cast_pos.mpr hu_lo
  have hd_lo_pos : (0 : ℝ) < d_lo := Nat.cast_pos.mpr hd_lo
  have hu_hi_pos : (0 : ℝ) < u_hi := Nat.cast_pos.mpr hu_hi
  have hd_hi_pos : (0 : ℝ) < d_hi := Nat.cast_pos.mpr hd_hi
  constructor
  · rw [div_lt_div_iff₀ hd_lo_pos hlog_den]
    have hlog1 : Real.log inv_ρ < (100 : ℝ) * Real.log v_lo⁻¹ := by
      have hl := Real.log_lt_log (lt_trans zero_lt_one hinv_gt1) hinv_hi
      rw [Real.log_pow] at hl
      push_cast at hl
      exact hl
    have hlog1' : (u_lo : ℝ) * Real.log inv_ρ < (100 : ℝ) * u_lo * Real.log v_lo⁻¹ := by
      have hm := mul_lt_mul_of_pos_left hlog1 hu_lo_pos
      linarith
    have hpow_lt : (v_lo⁻¹) ^ (100 * u_lo : ℕ) < (2 : ℝ) ^ d_lo := by
      rw [inv_pow, inv_lt_comm₀ (pow_pos hv_lo0 _) (by positivity), pow_mul, ← one_div,
        div_lt_iff₀' (by positivity)]
      linarith
    have hlog2 : (100 : ℝ) * u_lo * Real.log v_lo⁻¹ < (d_lo : ℝ) * Real.log 2 := by
      have hl := Real.log_lt_log (pow_pos (inv_pos.mpr hv_lo0) _) hpow_lt
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      exact hl
    linarith
  · rw [div_lt_div_iff₀ hlog_den hd_hi_pos]
    have hlog1 : (100 : ℝ) * Real.log v_hi⁻¹ < Real.log inv_ρ := by
      have hl := Real.log_lt_log (pow_pos (inv_pos.mpr hv_hi0) 100) hinv_lo
      rw [Real.log_pow] at hl
      push_cast at hl
      exact hl
    have hlog1' : (100 : ℝ) * u_hi * Real.log v_hi⁻¹ < (u_hi : ℝ) * Real.log inv_ρ := by
      have hm := mul_lt_mul_of_pos_left hlog1 hu_hi_pos
      linarith
    have hpow_lt : (2 : ℝ) ^ d_hi < (v_hi⁻¹) ^ (100 * u_hi : ℕ) := by
      rw [inv_pow, lt_inv_comm₀ (by positivity) (pow_pos hv_hi0 _), pow_mul, ← one_div,
        lt_div_iff₀' (by positivity)]
      linarith
    have hlog2 : (d_hi : ℝ) * Real.log 2 < (100 : ℝ) * u_hi * Real.log v_hi⁻¹ := by
      have hl := Real.log_lt_log (by positivity) hpow_lt
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      exact hl
    linarith

private lemma localBranchingExponent_bounds_of_pow100
    {b mw c0 Q v_r_lo v_r_hi v_rho_lo v_rho_hi : ℝ} {u_lo d_lo u_hi d_hi : ℕ}
    (hb : 0 < b) (hmw : 0 < mw) (hc0 : 0 < c0) (hQ : 0 < Q)
    (hv_r_lo : 0 < v_r_lo) (hv_r_hi : 0 < v_r_hi)
    (hv_rho_lo0 : 0 < v_rho_lo) (hv_rho_lo1 : v_rho_lo < 1)
    (hv_rho_hi0 : 0 < v_rho_hi) (hv_rho_hi1 : v_rho_hi < 1)
    (hu_lo : 0 < u_lo) (hd_lo : 0 < d_lo) (hu_hi : 0 < u_hi) (hd_hi : 0 < d_hi)
    (hr_lo : v_r_lo ^ (100 : ℕ) <
      optimalRadius (8 * 0.0035 / Real.pi) (b * Real.pi) (2 * Real.pi * mw * c0) 0.77 Q)
    (hr_hi : optimalRadius (8 * 0.0035 / Real.pi) (b * Real.pi) (2 * Real.pi * mw * c0) 0.77 Q <
      v_r_hi ^ (100 : ℕ))
    (h4p577_lo : 1 ≤ 4 * ((v_rho_lo ^ (100 : ℕ)) ^ (5 : ℕ) * v_rho_lo ^ (77 : ℕ)))
    (hpoly_lo : 4 * (v_rho_lo ^ (100 : ℕ)) ^ (6 : ℕ) +
        4 * ((1 + 0.77) * mw * c0 / (b * v_r_lo ^ (23 : ℕ))) *
          ((v_rho_lo ^ (100 : ℕ)) ^ (5 : ℕ) * v_rho_lo ^ (77 : ℕ)) -
        1 - (1 + 0.77) * mw * c0 / (b * v_r_lo ^ (23 : ℕ)) < 0)
    (hpoly_hi : 0 < 4 * (v_rho_hi ^ (100 : ℕ)) ^ (6 : ℕ) +
        4 * ((1 + 0.77) * mw * c0 / (b * v_r_hi ^ (23 : ℕ))) *
          ((v_rho_hi ^ (100 : ℕ)) ^ (5 : ℕ) * v_rho_hi ^ (77 : ℕ)) -
        1 - (1 + 0.77) * mw * c0 / (b * v_r_hi ^ (23 : ℕ)))
    (hexp_lo : 1 < (2 : ℝ) ^ d_lo * (v_rho_lo ^ (100 : ℕ)) ^ u_lo)
    (hexp_hi : (2 : ℝ) ^ d_hi * (v_rho_hi ^ (100 : ℕ)) ^ u_hi < 1) :
    (u_lo : ℝ) / d_lo <
        localBranchingExponent (8 * 0.0035 / Real.pi) (b * Real.pi)
          (2 * Real.pi * mw * c0) 0.77 Q ∧
      localBranchingExponent (8 * 0.0035 / Real.pi) (b * Real.pi)
          (2 * Real.pi * mw * c0) 0.77 Q < (u_hi : ℝ) / d_hi := by
  set a : ℝ := 8 * 0.0035 / Real.pi
  set B : ℝ := b * Real.pi
  set C : ℝ := 2 * Real.pi * mw * c0
  have ha : 0 < a := by dsimp [a]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : 0 < B + C := add_pos hB hC
  have hp : (0.77 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set r₀ := optimalRadius a B C 0.77 Q
  set r₁ := optimalRadius a B C 0.77 (Q / 2)
  have hr₀ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
  have hr₁ := optimalRadius_pos ha hB.le hC.le hBC hp.1 (half_pos hQ)
  set ρ := r₁ / r₀
  have hρ_pos : 0 < ρ := div_pos hr₁ hr₀
  set lam : ℝ := (1 + 0.77) * C * r₀ ^ ((0.77 : ℝ) - 1) / (2 * B)
  have hlam_pos : 0 < lam := by
    dsimp [lam]; have : 0 < r₀ ^ ((0.77 : ℝ) - 1) := Real.rpow_pos_of_pos hr₀ _; positivity
  have hroot : branchingRatioPoly 0.77 lam ρ = 0 := branchingRatioPoly_eq_zero ha hB hC hp hQ
  have hlam_bounds := lam_bounds_of_pow100 hb hmw hc0 hv_r_lo hv_r_hi hr₀ hr_lo hr_hi
  obtain ⟨hpoly_lo', hpoly_hi'⟩ := poly_signs_of_lam_bounds
    (by positivity) hlam_bounds.1 hlam_bounds.2 hv_rho_lo0 hv_rho_hi0 hv_rho_hi1
    h4p577_lo hpoly_lo hpoly_hi
  change branchingRatioPoly 0.77 lam (v_rho_lo ^ (100 : ℕ)) < 0 at hpoly_lo'
  change 0 < branchingRatioPoly 0.77 lam (v_rho_hi ^ (100 : ℕ)) at hpoly_hi'
  have hmono_poly : StrictMonoOn (branchingRatioPoly 0.77 lam) (Ioi 0) := by
    intro x hx y _ hxy
    rw [branchingRatioPoly_def, branchingRatioPoly_def]
    have h1 := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hx.le hxy (by norm_num : (0 : ℝ) < 6)) (by norm_num : (0 : ℝ) < 4)
    have h2 := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hx.le hxy (by norm_num : (0 : ℝ) < 5 + 0.77)) (by positivity : 0 < 4 * lam)
    linarith
  have hρ_gt : v_rho_lo ^ (100 : ℕ) < ρ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hpoly_lo'; linarith
    · have := hmono_poly hρ_pos (pow_pos hv_rho_lo0 100) hlt; linarith
  have hρ_lt : ρ < v_rho_hi ^ (100 : ℕ) := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hpoly_hi'; linarith
    · have := hmono_poly (pow_pos hv_rho_hi0 100) hρ_pos hlt; linarith
  have hinv_eq : r₀ / r₁ = ρ⁻¹ := (inv_div r₁ r₀).symm
  have hinv_gt1 : 1 < ρ⁻¹ := by
    have hlt1 : ρ < 1 := lt_trans hρ_lt (pow_lt_one₀ hv_rho_hi0.le hv_rho_hi1 (by norm_num))
    exact (one_lt_inv₀ hρ_pos).mpr hlt1
  have hinv_bounds : (v_rho_hi⁻¹) ^ (100 : ℕ) < ρ⁻¹ ∧ ρ⁻¹ < (v_rho_lo⁻¹) ^ (100 : ℕ) := by
    rw [inv_pow, inv_pow]
    exact ⟨(inv_lt_inv₀ (pow_pos hv_rho_hi0 100) hρ_pos).mpr hρ_lt,
      (inv_lt_inv₀ hρ_pos (pow_pos hv_rho_lo0 100)).mpr hρ_gt⟩
  have hinv_eq' : optimalRadius (8 * 0.0035 / Real.pi) (b * Real.pi)
      (2 * Real.pi * mw * c0) 0.77 Q /
      optimalRadius (8 * 0.0035 / Real.pi) (b * Real.pi)
        (2 * Real.pi * mw * c0) 0.77 (Q / 2) = ρ⁻¹ := hinv_eq
  rw [localBranchingExponent_def, hinv_eq']
  exact exponent_bounds_of_inv_pow100 hinv_gt1 hv_rho_lo0 hv_rho_lo1 hv_rho_hi0 hv_rho_hi1
    hu_lo hd_lo hu_hi hd_hi hinv_bounds.1 hinv_bounds.2 hexp_lo hexp_hi

/-- **Section 2 (`sec:setup`), Remark `rem:tone`, Section 6 (`tab:results`), and Section 7
(`sec:predictions`, Prediction 1)**: Quantitative coronary predictions under baseline parameters
(`μ = 0.0035`, `b = 1500`, `c₀ = 0.041`, `p = 0.77`, `Q = 1.3 × 10⁻⁶ m³/s`) across smooth-muscle
vascular tone `m_w ∈ [5000, 35000]` and four decades of flow `Q ∈ [10⁻⁸, 10⁻⁴]`. -/
theorem coronary_table2_predictions :
    let μ : ℝ := 0.0035
    let b : ℝ := 1500
    let c0 : ℝ := 0.041
    let p : ℝ := 0.77
    let r₀ : ℝ := 0.0015
    let r_art : ℝ := 0.00004
    let Q : ℝ := 0.0000013
    let Q_lo : ℝ := 1e-8
    let Q_hi : ℝ := 1e-4
    let a : ℝ := 8 * μ / Real.pi
    let B : ℝ := b * Real.pi
    let C : ℝ → ℝ := fun mw ↦ 2 * Real.pi * mw * c0
    (0.00027 < wallThickness c0 p r₀ ∧ wallThickness c0 p r₀ < 0.00028) ∧
      (0.18 < wallThickness c0 p r₀ / r₀ ∧ wallThickness c0 p r₀ / r₀ < 0.19) ∧
      (0.41 < wallThickness c0 p r_art / r_art ∧ wallThickness c0 p r_art / r_art < 0.43) ∧
      (0.00117 < optimalRadius a B (C 5000) p Q ∧
        optimalRadius a B (C 5000) p Q < 0.00123) ∧
      (2.93 < localBranchingExponent a B (C 5000) p Q ∧
        localBranchingExponent a B (C 5000) p Q < 2.95) ∧
      (0.00100 < optimalRadius a B (C 20000) p Q ∧
        optimalRadius a B (C 20000) p Q < 0.00104) ∧
      (2.895 < localBranchingExponent a B (C 20000) p Q ∧
        localBranchingExponent a B (C 20000) p Q < 2.915) ∧
      (0.00091 < optimalRadius a B (C 35000) p Q ∧
        optimalRadius a B (C 35000) p Q < 0.00096) ∧
      (2.89 < localBranchingExponent a B (C 35000) p Q ∧
        localBranchingExponent a B (C 35000) p Q < 2.905) ∧
      (∀ mw ∈ Icc (5000 : ℝ) 35000,
        (0.00091 < optimalRadius a B (C mw) p Q ∧
          optimalRadius a B (C mw) p Q < 0.00123) ∧
        (2.89 < localBranchingExponent a B (C mw) p Q ∧
          localBranchingExponent a B (C mw) p Q < 2.95)) ∧
      (0 < localBranchingExponent a B (C 20000) p Q_hi -
          localBranchingExponent a B (C 20000) p Q_lo ∧
        localBranchingExponent a B (C 20000) p Q_hi -
          localBranchingExponent a B (C 20000) p Q_lo < 0.015) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < 8 * (0.0035 : ℝ) / Real.pi := by positivity
  have hB : 0 < (1500 : ℝ) * Real.pi := by positivity
  have hp : (0.77 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hwall_r0 : (0.00027 < wallThickness 0.041 0.77 0.0015 ∧
      wallThickness 0.041 0.77 0.0015 < 0.00028) ∧
      (0.18 < wallThickness 0.041 0.77 0.0015 / 0.0015 ∧
      wallThickness 0.041 0.77 0.0015 / 0.0015 < 0.19) := by
    rw [wallThickness_def]
    have hv1 : (431 / 460 : ℝ) ^ (100 : ℕ) < 0.0015 := by norm_num
    have hv2 : (0.0015 : ℝ) < (164 / 175 : ℝ) ^ (100 : ℕ) := by norm_num
    have hpow_lo : (431 / 460 : ℝ) ^ (77 : ℕ) < (0.0015 : ℝ) ^ (0.77 : ℝ) := by
      rw [← (rpow100_eval (by norm_num : (0 : ℝ) < 431 / 460)).2.2.1]
      exact Real.rpow_lt_rpow (by positivity) hv1 (by norm_num)
    have hpow_hi : (0.0015 : ℝ) ^ (0.77 : ℝ) < (164 / 175 : ℝ) ^ (77 : ℕ) := by
      rw [← (rpow100_eval (by norm_num : (0 : ℝ) < 164 / 175)).2.2.1]
      exact Real.rpow_lt_rpow (by norm_num) hv2 (by norm_num)
    have hnum_lo : (0.00027 : ℝ) < 0.041 * (431 / 460 : ℝ) ^ (77 : ℕ) := by norm_num
    have hnum_hi : (0.041 : ℝ) * (164 / 175 : ℝ) ^ (77 : ℕ) < 0.00028 := by norm_num
    have hrat_lo : (0.18 : ℝ) * 0.0015 < 0.041 * (431 / 460 : ℝ) ^ (77 : ℕ) := by norm_num
    have hrat_hi : (0.041 : ℝ) * (164 / 175 : ℝ) ^ (77 : ℕ) < 0.19 * 0.0015 := by norm_num
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have hwall_art : 0.41 < wallThickness 0.041 0.77 0.00004 / 0.00004 ∧
      wallThickness 0.041 0.77 0.00004 / 0.00004 < 0.43 := by
    rw [wallThickness_def, mul_div_assoc]
    have hsub : (0.00004 : ℝ) ^ (0.77 : ℝ) / 0.00004 = (0.00004 : ℝ) ^ ((0.77 : ℝ) - 1) := by
      nth_rw 2 [← Real.rpow_one (0.00004 : ℝ)]
      rw [← Real.rpow_sub (by norm_num)]
    rw [hsub]
    have hv1 : (28 / 31 : ℝ) ^ (100 : ℕ) < 0.00004 := by norm_num
    have hv2 : (0.00004 : ℝ) < (349 / 386 : ℝ) ^ (100 : ℕ) := by norm_num
    have hneg_lo : ((349 / 386 : ℝ) ^ (23 : ℕ))⁻¹ < (0.00004 : ℝ) ^ ((0.77 : ℝ) - 1) := by
      rw [← (rpow100_eval (by norm_num : (0 : ℝ) < 349 / 386)).2.2.2]
      exact rpow_lt_rpow_of_neg_topo (by norm_num) hv2 (by norm_num)
    have hneg_hi : (0.00004 : ℝ) ^ ((0.77 : ℝ) - 1) < ((28 / 31 : ℝ) ^ (23 : ℕ))⁻¹ := by
      rw [← (rpow100_eval (by norm_num : (0 : ℝ) < 28 / 31)).2.2.2]
      exact rpow_lt_rpow_of_neg_topo (by positivity) hv1 (by norm_num)
    have hrat_lo : (0.41 : ℝ) < 0.041 * ((349 / 386 : ℝ) ^ (23 : ℕ))⁻¹ := by norm_num
    have hrat_hi : (0.041 : ℝ) * ((28 / 31 : ℝ) ^ (23 : ℕ))⁻¹ < 0.43 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hr5000_lo : (330 / 353 : ℝ) ^ (100 : ℕ) <
      optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 5000 * 0.041) 0.77 0.0000013 :=
    optimalRadius_gt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr5000_hi : optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 5000 * 0.041) 0.77 0.0000013 <
      (72 / 77 : ℝ) ^ (100 : ℕ) :=
    optimalRadius_lt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr5000 : 0.00117 < optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 5000 * 0.041) 0.77 0.0000013 ∧
      optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 5000 * 0.041) 0.77 0.0000013 < 0.00123 :=
    ⟨lt_trans (by norm_num) hr5000_lo, lt_trans hr5000_hi (by norm_num)⟩
  have ha5000_raw := localBranchingExponent_bounds_of_pow100
    (b := 1500) (mw := 5000) (c0 := 0.041) (Q := 0.0000013)
    (v_r_lo := 330 / 353) (v_r_hi := 72 / 77)
    (v_rho_lo := 1691 / 1695) (v_rho_hi := 1697 / 1701)
    (u_lo := 88) (d_lo := 30) (u_hi := 59) (d_hi := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr5000_lo hr5000_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha5000 : 2.93 < localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 5000 * 0.041) 0.77 0.0000013 ∧
      localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 5000 * 0.041) 0.77 0.0000013 < 2.95 :=
    ⟨lt_trans (by norm_num) ha5000_raw.1, lt_of_lt_of_le ha5000_raw.2 (by norm_num)⟩
  have hr20000_lo : (14 / 15 : ℝ) ^ (100 : ℕ) <
      optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 0.0000013 :=
    optimalRadius_gt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr20000_hi : optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 0.0000013 <
      (323 / 346 : ℝ) ^ (100 : ℕ) :=
    optimalRadius_lt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr20000 : 0.00100 < optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 0.0000013 ∧
      optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 0.0000013 < 0.00104 :=
    ⟨lt_trans (by norm_num) hr20000_lo, lt_trans hr20000_hi (by norm_num)⟩
  have ha20000_raw := localBranchingExponent_bounds_of_pow100
    (b := 1500) (mw := 20000) (c0 := 0.041) (Q := 0.0000013)
    (v_r_lo := 14 / 15) (v_r_hi := 323 / 346)
    (v_rho_lo := 1671 / 1675) (v_rho_hi := 1258 / 1261)
    (u_lo := 84) (d_lo := 29) (u_hi := 102) (d_hi := 35)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr20000_lo hr20000_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha20000 : 2.895 < localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 0.0000013 ∧
      localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 0.0000013 < 2.915 :=
    ⟨lt_trans (by norm_num) ha20000_raw.1, lt_trans ha20000_raw.2 (by norm_num)⟩
  have hr35000_lo : (152 / 163 : ℝ) ^ (100 : ℕ) <
      optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 35000 * 0.041) 0.77 0.0000013 :=
    optimalRadius_gt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr35000_hi : optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 35000 * 0.041) 0.77 0.0000013 <
      (430 / 461 : ℝ) ^ (100 : ℕ) :=
    optimalRadius_lt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr35000 : 0.00091 < optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 35000 * 0.041) 0.77 0.0000013 ∧
      optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 35000 * 0.041) 0.77 0.0000013 < 0.00096 :=
    ⟨lt_trans (by norm_num) hr35000_lo, lt_trans hr35000_hi (by norm_num)⟩
  have ha35000_raw := localBranchingExponent_bounds_of_pow100
    (b := 1500) (mw := 35000) (c0 := 0.041) (Q := 0.0000013)
    (v_r_lo := 152 / 163) (v_r_hi := 430 / 461)
    (v_rho_lo := 417 / 418) (v_rho_hi := 418 / 419)
    (u_lo := 107) (d_lo := 37) (u_hi := 61) (d_hi := 21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr35000_lo hr35000_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha35000 : 2.89 < localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 35000 * 0.041) 0.77 0.0000013 ∧
      localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 35000 * 0.041) 0.77 0.0000013 < 2.905 :=
    ⟨lt_trans (by norm_num) ha35000_raw.1, lt_trans ha35000_raw.2 (by norm_num)⟩
  have hinterval : ∀ mw ∈ Icc (5000 : ℝ) 35000,
      (0.00091 < optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
          (2 * Real.pi * mw * 0.041) 0.77 0.0000013 ∧
        optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
          (2 * Real.pi * mw * 0.041) 0.77 0.0000013 < 0.00123) ∧
      (2.89 < localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
          (2 * Real.pi * mw * 0.041) 0.77 0.0000013 ∧
        localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
          (2 * Real.pi * mw * 0.041) 0.77 0.0000013 < 2.95) := by
    intro mw hmw
    have hC5 : 0 < 2 * Real.pi * 5000 * 0.041 := by positivity
    have hC35 : 0 < 2 * Real.pi * 35000 * 0.041 := by positivity
    have hCmw : 0 < 2 * Real.pi * mw * 0.041 := by
      have : (0 : ℝ) < mw := lt_of_lt_of_le (by norm_num) hmw.1
      positivity
    have hC_le1 : 2 * Real.pi * 5000 * 0.041 ≤ 2 * Real.pi * mw * 0.041 := by
      nlinarith [hmw.1]
    have hC_le2 : 2 * Real.pi * mw * 0.041 ≤ 2 * Real.pi * 35000 * 0.041 := by
      nlinarith [hmw.2]
    have hQpos : (0 : ℝ) < 0.0000013 := by norm_num
    have hr_up := optimalRadius_anti_wallCost ha hB hC5 hC_le1 hp.1 hQpos
    have hr_dn := optimalRadius_anti_wallCost ha hB hCmw hC_le2 hp.1 hQpos
    have hanti := strictAntiOn_localBranchingExponent_wallCost ha hB hp hQpos
    have ha_up := hanti.antitoneOn hC5 hCmw hC_le1
    have ha_dn := hanti.antitoneOn hCmw hC35 hC_le2
    exact ⟨⟨lt_of_lt_of_le hr35000.1 hr_dn, lt_of_le_of_lt hr_up hr5000.2⟩,
      ⟨lt_of_lt_of_le ha35000.1 ha_dn, lt_of_le_of_lt ha_up ha5000.2⟩⟩
  have hr_qlo_lo : (78 / 85 : ℝ) ^ (100 : ℕ) <
      optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 1e-8 :=
    optimalRadius_gt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr_qlo_hi : optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 1e-8 <
      (157 / 171 : ℝ) ^ (100 : ℕ) :=
    optimalRadius_lt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have ha_qlo := localBranchingExponent_bounds_of_pow100
    (b := 1500) (mw := 20000) (c0 := 0.041) (Q := 1e-8)
    (v_r_lo := 78 / 85) (v_r_hi := 157 / 171)
    (v_rho_lo := 1253 / 1256) (v_rho_hi := 418 / 419)
    (u_lo := 142) (d_lo := 49) (u_hi := 61) (d_hi := 21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr_qlo_lo hr_qlo_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_qhi_lo : (18 / 19 : ℝ) ^ (100 : ℕ) <
      optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 1e-4 :=
    optimalRadius_gt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr_qhi_hi : optimalRadius (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 1e-4 <
      (452 / 477 : ℝ) ^ (100 : ℕ) :=
    optimalRadius_lt_pow100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hexp_qhi_hi : (2 : ℝ) ^ (125 : ℕ) * ((839 / 841 : ℝ) ^ (100 : ℕ)) ^ (364 : ℕ) < 1 := by
    rw [show (364 : ℕ) = 2 * 182 by norm_num, pow_mul]
    norm_num
  have ha_qhi := localBranchingExponent_bounds_of_pow100
    (b := 1500) (mw := 20000) (c0 := 0.041) (Q := 1e-4)
    (v_r_lo := 18 / 19) (v_r_hi := 452 / 477)
    (v_rho_lo := 1677 / 1681) (v_rho_hi := 839 / 841)
    (u_lo := 29) (d_lo := 10) (u_hi := 364) (d_hi := 125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr_qhi_lo hr_qhi_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hexp_qhi_hi
  have hQ_mono :=
    strictMonoOn_localBranchingExponent ha hB (by positivity : 0 < 2 * Real.pi * 20000 * 0.041) hp
    (by norm_num : (0 : ℝ) < 1e-8) (by norm_num : (0 : ℝ) < 1e-4) (by norm_num : (1e-8 : ℝ) < 1e-4)
  have hQ_diff : 0 < localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 1e-4 -
      localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 1e-8 ∧
      localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 1e-4 -
      localBranchingExponent (8 * 0.0035 / Real.pi) (1500 * Real.pi)
        (2 * Real.pi * 20000 * 0.041) 0.77 1e-8 < 0.015 :=
    ⟨sub_pos.mpr hQ_mono, by linarith [ha_qlo.1, ha_qhi.2]⟩
  exact ⟨hwall_r0.1, hwall_r0.2, hwall_art, hr5000, ha5000, hr20000, ha20000,
    hr35000, ha35000, hinterval, hQ_diff⟩

end Papers.arxiv_2603_13687
