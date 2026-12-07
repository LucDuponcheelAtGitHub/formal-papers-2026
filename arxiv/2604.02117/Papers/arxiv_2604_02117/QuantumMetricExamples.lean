module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2604_02117.QuantumMetricBase
public import Papers.arxiv_2604_02117.UnitizationTrace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Topology.JordanCurve.OnePoint

/-!
# Commutative Quantum Locally Compact Metric Space Counterexamples on $C_0(\mathbb{R}, \mathbb{C})$

This module formalizes the commutative examples from Section 4 of `arXiv:2604.02117v2` on
$(C_0(\mathbb{R}, \mathbb{C}), L_{d_1}, C_0(\mathbb{R}, \mathbb{C}))$, where
$L_{d_1}(f) = \sup_{x \ne y} |f(x) - f(y)| / |x - y|$ is the Lipschitz extended Lip-seminorm:

1. For the Cauchy probability measure $\lambda_h$ with density $h(x) = (\pi (1 + x^2))^{-1}$ and
   faithful tracial state `cauchyState`, together with `diracZeroState`, the Monge–Kantorovich
   extended distance satisfies $\rho_{L_{d_1}}(\tau_{\lambda_h}, \delta_0) = \infty$.
2. The triple $(C_0(\mathbb{R}, \mathbb{C}), L_{d_1}, \top)$ is a quantum locally compact metric
   space (`isQuantumLocallyCompactMetricSpace_real_lipschitz`) — local multipliers in
   $C_0(\mathbb{R}, \mathbb{C})$ are precisely the compactly supported functions — yet is not a
   quantum Lipschitz triple (`not_isQuantumLipschitzTriple_real_lipschitz`), and `slowDecayFun`
   shows sharpness of the local-multiplier restriction.
3. For any unbounded metric space $(X, d)$ — in particular $(\mathbb{R}, d_1)$, whose one-point
   compactification `OnePoint ℝ` is metrizable (`metrizableSpace_onePoint_real`) — no metric on
   `OnePoint X` extending $d$ on $X$ can induce the compact Alexandroff topology
   (`not_exists_metricSpace_onePoint_extending_dist`,
   `not_exists_metricSpace_onePoint_real_extending_dist`).

The companion noncommutative counterexample on $\mathcal{K}(\ell^2(\mathbb{N}, \mathbb{C}))$ is in
`Papers/arxiv_2604_02117/CompactOperatorExample.lean`.

## Main declarations

* `lipschitzLipSeminorm`, `lipschitzLipSeminormUnitize`, `lipschitzLipSeminorm_le_iff`,
  `isLipschitzTriple_real_lipschitz`
* `cauchyMeasure`, `cauchyState`, `cauchyTrace`, `diracZeroState`, `cauchyTestFun`,
  `mongeKantorovichEDist_cauchy_dirac_eq_top`
* `isLocalMultiplier_top_iff_hasCompactSupport`,
  `totallyBounded_mul_real_lipschitz_of_hasCompactSupport`,
  `isQuantumLocallyCompactMetricSpace_real_lipschitz`,
  `not_isQuantumLipschitzTriple_real_lipschitz`, `slowDecayFun`,
  `not_isBounded_mul_real_lipschitz_slowDecayFun`,
  `not_totallyBounded_mul_real_lipschitz_slowDecayFun`
* `metrizableSpace_onePoint_real`, `not_exists_metricSpace_onePoint_extending_dist`,
  `not_exists_metricSpace_onePoint_real_extending_dist`

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* `\label{e:extended}`: `lipschitzLipSeminorm`, `cauchyMeasure`, `cauchyState`, `diracZeroState`,
  `cauchyTestFun`, `cauchyTestFun_lip_le_one`, `diracZeroState_cauchyTestFun`,
  `cauchyState_cauchyTestFun_ge`, `mongeKantorovichEDist_cauchy_dirac_eq_top`.
* Remark after Proposition `\label{p:comm-ex}`: `metrizableSpace_onePoint_real`,
  `not_exists_metricSpace_onePoint_extending_dist`,
  `not_exists_metricSpace_onePoint_real_extending_dist`.
* `\label{e:non-qlt-comm}`: `isLipschitzTriple_real_lipschitz`,
  `isLocalMultiplier_top_iff_hasCompactSupport`,
  `totallyBounded_mul_real_lipschitz_of_hasCompactSupport`,
  `isQuantumLocallyCompactMetricSpace_real_lipschitz`,
  `not_isCompactQuantumMetric_real_lipschitz`, `not_isQuantumLipschitzTriple_real_lipschitz`,
  `not_isBounded_mul_real_lipschitz_slowDecayFun`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology WeakDual CStarAlgebra
open scoped BoundedContinuousFunction CStarAlgebra ENNReal NNReal ZeroAtInfty ComplexOrder
  ComplexStarModule

namespace Papers.arxiv_2604_02117

namespace RealLipschitz

/-- Scoped spectral partial order on $C_0(\mathbb{R}, \mathbb{C})$. -/
scoped instance instPartialOrderZeroAtInftyRealComplex : PartialOrder C₀(ℝ, ℂ) :=
  CStarAlgebra.spectralOrder C₀(ℝ, ℂ)

/-- Scoped `StarOrderedRing` structure on $C_0(\mathbb{R}, \mathbb{C})$. -/
scoped instance instStarOrderedRingZeroAtInftyRealComplex : StarOrderedRing C₀(ℝ, ℂ) :=
  CStarAlgebra.spectralOrderedRing C₀(ℝ, ℂ)

end RealLipschitz

open scoped RealLipschitz

section RealLipschitzSeminorm

/-- Classical Lipschitz extended Lip-seminorm on `C₀(ℝ, ℂ)` for $d_1(x, y) = |x - y|$. -/
def lipschitzLipSeminorm : ExtendedLipSeminorm C₀(ℝ, ℂ) where
  toFun f := ⨆ (x : ℝ) (y : ℝ), ENNReal.ofReal (‖f x - f y‖ / |x - y|)
  map_zero' := by simp
  map_add_le' f g := iSup₂_le fun x y ↦ by
    have htri : ‖(f + g) x - (f + g) y‖ / |x - y| ≤
        ‖f x - f y‖ / |x - y| + ‖g x - g y‖ / |x - y| := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      change ‖(f x + g x) - (f y + g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖
      rw [add_sub_add_comm]; exact norm_add_le _ _
    have h1 := le_iSup₂ (f := fun a b : ℝ ↦ ENNReal.ofReal (‖f a - f b‖ / |a - b|)) x y
    have h2 := le_iSup₂ (f := fun a b : ℝ ↦ ENNReal.ofReal (‖g a - g b‖ / |a - b|)) x y
    exact (ENNReal.ofReal_le_ofReal htri).trans ((ENNReal.ofReal_add (by positivity)
      (by positivity)).le.trans (add_le_add h1 h2))
  map_smul_eq_mul' c f := by
    have hterm : ∀ x y : ℝ, ENNReal.ofReal (‖(c • f) x - (c • f) y‖ / |x - y|) =
        (‖c‖₊ : ℝ≥0∞) * ENNReal.ofReal (‖f x - f y‖ / |x - y|) := fun x y ↦ by
      change ENNReal.ofReal (‖c * f x - c * f y‖ / |x - y|) = _
      rw [← mul_sub, norm_mul, mul_div_assoc, ENNReal.ofReal_mul (norm_nonneg c),
        ENNReal.coe_nnreal_eq, coe_nnNorm]
    simp_rw [hterm, ← ENNReal.mul_iSup]
  map_star' f := iSup_congr fun x ↦ iSup_congr fun y ↦ by
    change ENNReal.ofReal (‖star (f x) - star (f y)‖ / |x - y|) = _; rw [← star_sub, norm_star]

@[simp, grind =]
theorem lipschitzLipSeminorm_apply (f : C₀(ℝ, ℂ)) :
    lipschitzLipSeminorm f = ⨆ (x : ℝ) (y : ℝ), ENNReal.ofReal (‖f x - f y‖ / |x - y|) := rfl

/-- The Lipschitz seminorm equals the supremum restricted to pairs of distinct real numbers. -/
theorem lipschitzLipSeminorm_eq_iSup_ne (f : C₀(ℝ, ℂ)) :
    lipschitzLipSeminorm f = ⨆ (p : {p : ℝ × ℝ // p.1 ≠ p.2}),
      ENNReal.ofReal (‖f p.1.1 - f p.1.2‖ / |p.1.1 - p.1.2|) := by
  refine le_antisymm (iSup₂_le fun x y ↦ ?_) (iSup_le fun ⟨⟨x, y⟩, _⟩ ↦
    le_iSup₂ (f := fun a b : ℝ ↦ ENNReal.ofReal (‖f a - f b‖ / |a - b|)) x y)
  rcases eq_or_ne x y with rfl | hne
  · simp
  · exact le_iSup (fun p : {p : ℝ × ℝ // p.1 ≠ p.2} ↦
      ENNReal.ofReal (‖f p.1.1 - f p.1.2‖ / |p.1.1 - p.1.2|)) ⟨(x, y), hne⟩

/-- Characterization of the Lipschitz bound `lipschitzLipSeminorm f ≤ C` for `C : ℝ≥0`. -/
theorem lipschitzLipSeminorm_le_iff (f : C₀(ℝ, ℂ)) (C : ℝ≥0) :
    lipschitzLipSeminorm f ≤ C ↔ ∀ x y : ℝ, ‖f x - f y‖ ≤ C * |x - y| := by
  simp only [lipschitzLipSeminorm_apply, iSup_le_iff, ENNReal.coe_nnreal_eq]; constructor
  · intro h x y; rcases eq_or_ne x y with rfl | hne
    · simp
    · exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp
        ((ENNReal.ofReal_le_ofReal_iff C.2).mp (by simpa using h x y))
  · intro h x y; refine ENNReal.ofReal_le_ofReal ?_; rcases eq_or_ne x y with rfl | hne
    · simp
    · exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr (h x y)

/-- `lipschitzLipSeminorm` satisfies the Leibniz inequality on $C_0(\mathbb{R}, \mathbb{C})$. -/
theorem lipschitzLipSeminorm_isLeibniz : lipschitzLipSeminorm.IsLeibniz := by
  intro f g; refine iSup₂_le fun x y ↦ ?_
  have hprod : ‖(f * g) x - (f * g) y‖ ≤ ‖f‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g‖ := by
    change ‖f x * g x - f y * g y‖ ≤ _
    rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right
        (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f) ▸ f.toBCF.norm_coe_le_norm x)
        (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left
        (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g) ▸ g.toBCF.norm_coe_le_norm y)
        (norm_nonneg _)
  have hdiv : ‖(f * g) x - (f * g) y‖ / |x - y| ≤
      ‖f‖ * (‖g x - g y‖ / |x - y|) + (‖f x - f y‖ / |x - y|) * ‖g‖ :=
    (div_le_div_of_nonneg_right hprod (abs_nonneg _)).trans_eq (by rw [add_div]; ring)
  have hg_le := le_iSup₂ (f := fun a b : ℝ ↦ ENNReal.ofReal (‖g a - g b‖ / |a - b|)) x y
  have hf_le := le_iSup₂ (f := fun a b : ℝ ↦ ENNReal.ofReal (‖f a - f b‖ / |a - b|)) x y
  calc ENNReal.ofReal (‖(f * g) x - (f * g) y‖ / |x - y|)
      ≤ ENNReal.ofReal (‖f‖ * (‖g x - g y‖ / |x - y|) + (‖f x - f y‖ / |x - y|) * ‖g‖) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = (‖f‖₊ : ℝ≥0∞) * ENNReal.ofReal (‖g x - g y‖ / |x - y|) +
          ENNReal.ofReal (‖f x - f y‖ / |x - y|) * (‖g‖₊ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
          ENNReal.ofReal_mul (by positivity), ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
          coe_nnNorm, coe_nnNorm]
    _ ≤ (‖f‖₊ : ℝ≥0∞) * lipschitzLipSeminorm g + lipschitzLipSeminorm f * (‖g‖₊ : ℝ≥0∞) :=
        add_le_add (mul_le_mul_right hg_le _) (mul_le_mul_left hf_le _)

/-- The only element of $C_0(\mathbb{R}, \mathbb{C})$ with zero Lipschitz seminorm is $0$. -/
theorem lipschitzLipSeminorm_eq_zero_iff (f : C₀(ℝ, ℂ)) : lipschitzLipSeminorm f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ lipschitzLipSeminorm.map_zero⟩
  have hconst : ∀ x y : ℝ, f x = f y := fun x y ↦ by
    have hle := (lipschitzLipSeminorm_le_iff f 0).mp h0.le x y
    rw [NNReal.coe_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle
  ext x; exact tendsto_nhds_unique tendsto_const_nhds (f.zero_at_infty'.congr fun y ↦ hconst y x)

/-- The extension of `lipschitzLipSeminorm` to `C₀(ℝ, ℂ)⁺¹`. -/
def lipschitzLipSeminormUnitize : ExtendedLipSeminorm C₀(ℝ, ℂ)⁺¹ :=
  extendUnitizationLip lipschitzLipSeminorm
@[simp, grind =]
theorem lipschitzLipSeminormUnitize_apply (x : C₀(ℝ, ℂ)⁺¹) :
    lipschitzLipSeminormUnitize x = lipschitzLipSeminorm x.snd := rfl
end RealLipschitzSeminorm

section RealLipschitzTriple

private lemma hat_lipschitz (u v : ℝ) :
    |max (0 : ℝ) (1 - |u|) - max (0 : ℝ) (1 - |v|)| ≤ |u - v| := by
  refine (abs_max_sub_max_le_max 0 (1 - |u|) 0 (1 - |v|)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
    show (1 - |u|) - (1 - |v|) = |v| - |u| by ring, abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub u v
private lemma sum_hat_eq_one {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ N) :
    ∑ k ∈ Finset.range (N + 1), max (0 : ℝ) (1 - |t - k|) = 1 := by
  rcases eq_or_lt_of_le htN with rfl | ht_lt
  · rw [Finset.sum_eq_single N]
    · simp
    · intro k hk _; have hk1 : (k : ℝ) + 1 ≤ N := by
        exact_mod_cast (show k + 1 ≤ N by have := Finset.mem_range.mp hk; omega)
      simp [max_eq_left (sub_nonpos.mpr (by rw [abs_of_nonneg (by linarith)]; linarith :
        1 ≤ |(N : ℝ) - k|))]
    · intro hN; exact False.elim (hN (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  · set j : ℕ := ⌊t⌋₊
    have hj_le : (j : ℝ) ≤ t := Nat.floor_le ht0
    have ht_lt_j1 : t < j + 1 := Nat.lt_floor_add_one t
    have hj_lt_N : j < N := Nat.floor_lt ht0 |>.mpr ht_lt
    have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair (by omega : j ≠ j + 1)]
    have hzero : ∑ k ∈ Finset.range (N + 1) \ {j, j + 1}, max (0 : ℝ) (1 - |t - k|) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hge : 1 ≤ |t - k| := by
        rcases lt_or_gt_of_ne hk.2.1 with hlt | hgt
        · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (j : ℝ) + 2 ≤ k := by exact_mod_cast (show j + 2 ≤ k by have := hk.2.2; omega)
          rw [abs_of_nonpos (by linarith)]; linarith
      exact max_eq_left (sub_nonpos.mpr hge)
    have h1 : |t - j| = t - j := abs_of_nonneg (by linarith)
    have h2 : |t - (j + 1 : ℕ)| = (j : ℝ) + 1 - t := by
      push_cast; rw [abs_of_nonpos (by linarith)]; ring
    rw [hzero, zero_add, h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
private def hatBump (c s : ℝ) (hs : 0 < s) : C₀(ℝ, ℂ) where
  toFun x := ((max (0 : ℝ) (1 - |(x - c) / s|) : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := tendsto_nhds.mpr fun U _ h0U ↦ by
    filter_upwards [(isCompact_Icc (a := c - s) (b := c + s)).compl_mem_cocompact] with x hx
    have hge : 1 ≤ |(x - c) / s| := by
      rw [abs_div, abs_of_pos hs, one_le_div hs]; by_contra hlt; push Not at hlt
      exact hx (abs_lt.mp hlt |> fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
    simpa [max_eq_left (sub_nonpos.mpr hge)] using h0U
private lemma hatBump_mem_lipschitzSubmodule (c s : ℝ) (hs : 0 < s) :
    hatBump c s hs ∈ lipschitzLipSeminorm.lipschitzSubmodule := by
  rw [ExtendedLipSeminorm.mem_lipschitzSubmodule_iff]
  refine lt_of_le_of_lt ((lipschitzLipSeminorm_le_iff _ ⟨s⁻¹, (inv_pos.mpr hs).le⟩).mpr
    fun x y ↦ ?_) ENNReal.coe_lt_top
  change ‖((max (0 : ℝ) (1 - |(x - c) / s|) : ℝ) : ℂ) -
    ((max (0 : ℝ) (1 - |(y - c) / s|) : ℝ) : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (hat_lipschitz _ _).trans_eq
    (by rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hs, div_eq_inv_mul]; rfl)
private def realCutoffFun (R : ℝ) : C₀(ℝ, ℂ) where
  toFun x := ((max (0 : ℝ) (min 1 (R + 1 - |x|)) : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := tendsto_nhds.mpr fun U _ h0U ↦ by
    filter_upwards [(isCompact_Icc (a := -(R + 1)) (b := R + 1)).compl_mem_cocompact] with x hx
    have hle : R + 1 - |x| ≤ 0 := by
      by_contra hgt; push Not at hgt; exact hx (abs_le.mp (show |x| ≤ R + 1 by linarith))
    simpa [max_eq_left (min_le_of_right_le hle)] using h0U
private lemma norm_realCutoffFun_le_one (R : ℝ) : ‖realCutoffFun R‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le zero_le_one]
  intro x; change ‖((max (0 : ℝ) (min 1 (R + 1 - |x|)) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left 0 _)]
  exact max_le zero_le_one (min_le_left _ _)
private lemma zeroAtInfty_sum_apply {ι : Type*} (s : Finset ι) (F : ι → C₀(ℝ, ℂ)) (x : ℝ) :
    (∑ k ∈ s, F k) x = ∑ k ∈ s, F k x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hks ih => simp [Finset.sum_insert hks, ih]

/-- The Lipschitz domain of `lipschitzLipSeminorm` is norm-dense in `C₀(ℝ, ℂ)`. -/
theorem dense_lipschitzSubmodule_real_lipschitz :
    Dense (lipschitzLipSeminorm.lipschitzSubmodule : Set C₀(ℝ, ℂ)) := by
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
    ((Metric.tendsto_nhds.mp f.zero_at_infty') (ε / 4) (by positivity))
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ); set R : ℝ := max R₀ 1
  have hf_tail : ∀ x : ℝ, R < |x| → ‖f x‖ < ε / 4 := fun x hx ↦ by
    have hxK : x ∉ K := fun hxK ↦ by
      have hmem : |x| ≤ R₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ hxK
      linarith [le_max_left R₀ 1]
    simpa [Metric.mem_ball, dist_zero_right] using hK_sub hxK
  let h : C₀(ℝ, ℂ) := realCutoffFun R * f
  have hfh : ∀ x : ℝ, ‖h x - f x‖ ≤ ε / 4 := fun x ↦ by
    change ‖((max (0 : ℝ) (min 1 (R + 1 - |x|)) : ℝ) : ℂ) * f x - f x‖ ≤ ε / 4
    by_cases hxR : |x| ≤ R
    · rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one, one_mul,
        sub_self, norm_zero]; positivity
    · have hcut_nn : 0 ≤ max (0 : ℝ) (min 1 (R + 1 - |x|)) := le_max_left 0 _
      have hcut_le1 : max (0 : ℝ) (min 1 (R + 1 - |x|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [show ((max (0 : ℝ) (min 1 (R + 1 - |x|)) : ℝ) : ℂ) * f x - f x =
          ((max (0 : ℝ) (min 1 (R + 1 - |x|)) - 1 : ℝ) : ℂ) * f x by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
      have h1 : 1 - max (0 : ℝ) (min 1 (R + 1 - |x|)) ≤ 1 := by linarith
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
        (by simpa using (hf_tail x (lt_of_not_ge hxR)).le)
  have hh_supp : ∀ x : ℝ, R + 1 ≤ |x| → h x = 0 := fun x hx ↦ by
    change ((max (0 : ℝ) (min 1 (R + 1 - |x|)) : ℝ) : ℂ) * f x = 0
    rw [max_eq_left (min_le_of_right_le (by linarith)), Complex.ofReal_zero, zero_mul]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous h) (ε / 4) (by positivity)
  set δ' : ℝ := min δ 1; have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  set M : ℝ := R + 2; have hM_pos : 0 < M := by linarith [le_max_right R₀ 1]
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / δ')
  have hN_pos : 0 < N := by
    by_contra hle; have hN0 : N = 0 := by omega
    linarith [show (0 : ℝ) < 4 * M / δ' by positivity, show 4 * M / δ' < 0 by simpa [hN0] using hN]
  set s : ℝ := 2 * M / N; have hs_pos : 0 < s := by positivity
  have hs_lt_δ : s < δ := lt_of_lt_of_le (by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]; linarith [(div_lt_iff₀ hδ'_pos).mp hN])
    (min_le_left δ 1)
  set a : ℝ := -M
  let g : C₀(ℝ, ℂ) := ∑ k ∈ Finset.range (N + 1), h (a + k * s) • hatBump (a + k * s) s hs_pos
  have hgh : ∀ x : ℝ, ‖g x - h x‖ ≤ ε / 4 := fun x ↦ by
    have hg_eval : g x = ∑ k ∈ Finset.range (N + 1),
        ((max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) : ℝ) : ℂ) * h (a + k * s) := by
      dsimp [g]; rw [zeroAtInfty_sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
        change h (a + k * s) *
          ((max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) : ℝ) : ℂ) = _; rw [mul_comm]
    by_cases hx_in : x ∈ Set.Icc (-M) M
    · have ht0 : 0 ≤ (x - a) / s := div_nonneg (by linarith [hx_in.1]) hs_pos.le
      have htN : (x - a) / s ≤ N := by
        rw [div_le_iff₀ hs_pos, show (N : ℝ) * s = 2 * M from by dsimp [s]; field_simp]
        linarith [hx_in.2]
      have hrew : ∀ k : ℕ, (x - (a + k * s)) / s = (x - a) / s - k := fun k ↦ by
        field_simp [hs_pos.ne']; ring
      have hsum1 : ∑ k ∈ Finset.range (N + 1),
          ((max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) : ℝ) : ℂ) = 1 := by
        simp_rw [hrew]; exact_mod_cast sum_hat_eq_one ht0 htN
      rw [hg_eval, show h x = (∑ k ∈ Finset.range (N + 1),
          ((max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) : ℝ) : ℂ)) * h x by rw [hsum1, one_mul],
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range (N + 1),
            (((max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) : ℝ) : ℂ) * h (a + k * s) -
              ((max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) : ℝ) : ℂ) * h x)‖
          ≤ ∑ k ∈ Finset.range (N + 1),
              ‖((max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) : ℝ) : ℂ) *
                (h (a + k * s) - h x)‖ := by simp_rw [← mul_sub]; exact norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1), max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) * (ε / 4) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left 0 _)]
            by_cases hw : max (0 : ℝ) (1 - |(x - (a + k * s)) / s|) = 0
            · simp [hw]
            · have hpos : 0 < 1 - |(x - (a + k * s)) / s| := by
                by_contra hle; push Not at hle; exact hw (max_eq_left hle)
              have hlt1 : |(x - (a + k * s)) / s| < 1 := by linarith
              rw [abs_div, abs_of_pos hs_pos, div_lt_one hs_pos] at hlt1
              have hfx := (hδ (show dist (a + k * s) x < δ by
                rw [Real.dist_eq, abs_sub_comm]; exact hlt1.trans hs_lt_δ)).le
              rw [dist_eq_norm] at hfx; exact mul_le_mul_of_nonneg_left hfx (le_max_left 0 _)
        _ = ε / 4 := by rw [← Finset.sum_mul]; simp_rw [hrew, sum_hat_eq_one ht0 htN, one_mul]
    · have hx_out : M < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx_in
        rcases hx_in with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hs1 : s < 1 := by
        have h1 : 4 * M < N * δ' := (div_lt_iff₀ hδ'_pos).mp hN
        dsimp [s]; rw [div_lt_one (Nat.cast_pos.mpr hN_pos)]; nlinarith [min_le_right δ 1]
      have hg0 : g x = 0 := by
        rw [hg_eval]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : |x - (a + k * s)| < s
        · have := abs_sub_abs_le_abs_sub x (a + k * s)
          rw [hh_supp (a + k * s) (by linarith), mul_zero]
        · have hge : 1 ≤ |(x - (a + k * s)) / s| := by
            rw [abs_div, abs_of_pos hs_pos, one_le_div hs_pos]; exact le_of_not_gt hk
          rw [max_eq_left (sub_nonpos.mpr hge), Complex.ofReal_zero, zero_mul]
      rw [hg0, hh_supp x (by linarith), sub_zero, norm_zero]; positivity
  refine ⟨g, ?_, Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (hatBump_mem_lipschitzSubmodule (a + k * s) s hs_pos)⟩
  rw [Metric.mem_ball, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  have hle_half : ‖(g - f).toBCF‖ ≤ ε / 2 := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]; intro x; change ‖g x - f x‖ ≤ ε / 2
    calc ‖g x - f x‖ = ‖(g x - h x) + (h x - f x)‖ := by ring_nf
      _ ≤ ‖g x - h x‖ + ‖h x - f x‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (hgh x) (hfh x)
      _ = ε / 2 := by ring
  linarith

/-- The Lipschitz domain of `lipschitzLipSeminormUnitize` is norm-dense in `C₀(ℝ, ℂ)⁺¹`. -/
theorem dense_lipschitzSubmodule_real_lipschitzUnitize :
    Dense (lipschitzLipSeminormUnitize.lipschitzSubmodule : Set C₀(ℝ, ℂ)⁺¹) := by
  rw [Metric.dense_iff]; intro x r hr
  obtain ⟨g, hg_dist, hg_mem⟩ :=
    Metric.dense_iff.mp dense_lipschitzSubmodule_real_lipschitz x.snd r hr
  refine ⟨Unitization.inl x.fst + (g : C₀(ℝ, ℂ)⁺¹), ?_, ?_⟩
  · have hsub : Unitization.inl x.fst + (g : C₀(ℝ, ℂ)⁺¹) - x =
        ((g - x.snd : C₀(ℝ, ℂ)) : C₀(ℝ, ℂ)⁺¹) := by apply Unitization.ext <;> simp
    rw [Metric.mem_ball, dist_eq_norm, hsub, Unitization.norm_inr]
    simpa [Metric.mem_ball, dist_eq_norm] using hg_dist
  · change lipschitzLipSeminormUnitize (Unitization.inl x.fst + (g : C₀(ℝ, ℂ)⁺¹)) < ⊤
    rw [lipschitzLipSeminormUnitize_apply, Unitization.snd_add, Unitization.snd_inl,
      Unitization.snd_inr, zero_add]; exact hg_mem

/-- `(C₀(ℝ, ℂ)⁺¹, lipschitzLipSeminormUnitize)` is a Lipschitz pair. -/
theorem isLipschitzPair_real_lipschitz : IsLipschitzPair lipschitzLipSeminormUnitize := by
  refine ⟨dense_lipschitzSubmodule_real_lipschitzUnitize, fun x hx ↦ ⟨fun h0 ↦ ?_, ?_⟩⟩
  · have hsnd0 : x.snd = 0 := (lipschitzLipSeminorm_eq_zero_iff x.snd).mp h0
    have hfst : star x.fst = x.fst := by
      simpa [Unitization.fst_star] using congrArg (fun z : C₀(ℝ, ℂ)⁺¹ ↦ z.fst) hx.star_eq
    refine ⟨x.fst.re, ?_⟩
    conv_lhs =>
      rw [← Unitization.inl_fst_add_inr_snd_eq x, hsnd0, Unitization.inr_zero, add_zero,
        (Complex.conj_eq_iff_re.mp hfst).symm, ← Unitization.algebraMap_eq_inl,
        Algebra.algebraMap_eq_smul_one]
  · rintro ⟨r, rfl⟩
    rw [lipschitzLipSeminormUnitize_apply, Unitization.snd_smul, Unitization.snd_one, smul_zero,
      lipschitzLipSeminorm.map_zero]

/-- `(C₀(ℝ, ℂ), lipschitzLipSeminormUnitize, ⊤)` is a Lipschitz triple. -/
theorem isLipschitzTriple_real_lipschitz :
    IsLipschitzTriple lipschitzLipSeminormUnitize (⊤ : NonUnitalStarSubalgebra ℂ C₀(ℝ, ℂ)) where
  isLipschitzPair := isLipschitzPair_real_lipschitz
  isClosed := isClosed_univ
  isMulCommutative := inferInstance
  containsApproximateUnit := ⟨CStarAlgebra.approximateUnit C₀(ℝ, ℂ),
    CStarAlgebra.increasingApproximateUnit C₀(ℝ, ℂ), Eventually.of_forall fun _ ↦ trivial⟩
end RealLipschitzTriple

section CauchyAndDiracStates

private def evalNonUnitalStarAlgHom (x : ℝ) : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] ℂ where
  toFun f := f x; map_smul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; map_mul' _ _ := rfl; map_star' _ := rfl

private lemma apply_nonneg_of_nonneg {f : C₀(ℝ, ℂ)} (hf : 0 ≤ f) (x : ℝ) : 0 ≤ f x :=
  map_nonneg (evalNonUnitalStarAlgHom x) hf

/-- Cauchy density $h(x) = \frac{1}{\pi (1 + x^2)}$ on $\mathbb{R}$ in $\mathbb{R}_{\ge 0}$. -/
def cauchyDensity (x : ℝ) : ℝ≥0 := ⟨(Real.pi * (1 + x ^ 2))⁻¹, by positivity⟩

/-- Real coercion formula for `cauchyDensity`. -/
theorem cauchyDensity_apply (x : ℝ) : (cauchyDensity x : ℝ) = (Real.pi * (1 + x ^ 2))⁻¹ := rfl

private lemma continuous_cauchyDensity : Continuous cauchyDensity := by
  refine Continuous.subtype_mk ?_ _; fun_prop (disch := intro x; positivity)

private lemma integrable_cauchyDensity : Integrable (fun x : ℝ ↦ (cauchyDensity x : ℝ)) := by
  have heq : (fun x : ℝ ↦ (cauchyDensity x : ℝ)) = fun x : ℝ ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
    ext x; rw [cauchyDensity_apply, mul_inv]
  rw [heq]; exact integrable_inv_one_add_sq.const_mul Real.pi⁻¹

private lemma integral_cauchyDensity : ∫ x : ℝ, (cauchyDensity x : ℝ) = 1 := by
  have heq : (fun x : ℝ ↦ (cauchyDensity x : ℝ)) = fun x : ℝ ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
    ext x; rw [cauchyDensity_apply, mul_inv]
  rw [heq, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

/-- Cauchy probability measure $\lambda_h$ on $\mathbb{R}$ with density $(\pi(1+x^2))^{-1}$. -/
def cauchyMeasure : Measure ℝ := volume.withDensity (fun x ↦ (cauchyDensity x : ℝ≥0∞))

/-- `cauchyMeasure` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_cauchyMeasure : IsProbabilityMeasure cauchyMeasure where
  measure_univ := by
    rw [cauchyMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcoe : (fun x : ℝ ↦ (cauchyDensity x : ℝ≥0∞)) =
        fun x : ℝ ↦ ENNReal.ofReal (cauchyDensity x : ℝ) :=
      funext fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe, ← ofReal_integral_eq_lintegral_ofReal integrable_cauchyDensity
      (Eventually.of_forall fun x ↦ (cauchyDensity x).2), integral_cauchyDensity,
      ENNReal.ofReal_one]

/-- Every $f \in C_0(\mathbb{R}, \mathbb{C})$ is integrable with respect to `cauchyMeasure`. -/
theorem integrable_cauchyMeasure (f : C₀(ℝ, ℂ)) : Integrable f cauchyMeasure :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun x ↦ by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact f.toBCF.norm_coe_le_norm x)

/-- Integration against `cauchyMeasure` as a continuous linear functional on `C₀(ℝ, ℂ)`. -/
def cauchyFunctional : C₀(ℝ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂cauchyMeasure
      map_add' := fun f g ↦ integral_add (integrable_cauchyMeasure f) (integrable_cauchyMeasure g)
      map_smul' := fun c f ↦ integral_const_mul c f } 1 fun f ↦ by
      rw [one_mul]; refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖f‖)
        (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp))
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact f.toBCF.norm_coe_le_norm x

@[simp, grind =]
theorem cauchyFunctional_apply (f : C₀(ℝ, ℂ)) : cauchyFunctional f = ∫ x, f x ∂cauchyMeasure := rfl

private lemma cauchyFunctional_integrable_complex (f : C₀(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ ((cauchyDensity x : ℝ) : ℂ) * f x) := by
  have h := integrable_cauchyMeasure f
  rw [cauchyMeasure, integrable_withDensity_iff_integrable_smul
    continuous_cauchyDensity.measurable] at h
  exact h.congr (Eventually.of_forall fun x ↦ by
    change (cauchyDensity x : ℝ) • f x = _; rw [Complex.real_smul])

private lemma cauchyFunctional_re_eq_integral (f : C₀(ℝ, ℂ)) :
    (cauchyFunctional f).re = ∫ x : ℝ, (cauchyDensity x : ℝ) * (f x).re := by
  rw [cauchyFunctional_apply, cauchyMeasure,
    integral_withDensity_eq_integral_smul continuous_cauchyDensity.measurable]
  have h1 : ∫ x : ℝ, cauchyDensity x • f x = ∫ x : ℝ, ((cauchyDensity x : ℝ) : ℂ) * f x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      change (cauchyDensity x : ℝ) • f x = _; rw [Complex.real_smul])
  rw [h1, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (cauchyFunctional_integrable_complex f)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.reCLM_apply])

private lemma opNorm_cauchyFunctional_eq_one : ‖cauchyFunctional‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have hlim : Tendsto (fun R : ℝ ↦ (Real.arctan R - Real.arctan (-R)) / Real.pi) atTop (𝓝 1) := by
    have hval : (Real.pi / 2 - -(Real.pi / 2)) / Real.pi = 1 := by
      field_simp [Real.pi_ne_zero]; ring
    exact hval ▸ (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).sub
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        tendsto_neg_atTop_atBot)).div_const Real.pi)
  refine le_of_tendsto hlim (Eventually.of_forall fun R : ℝ ↦ ?_)
  by_cases hR : 0 ≤ R
  · have hint_vol : Integrable (fun x : ℝ ↦ (cauchyDensity x : ℝ) * (realCutoffFun R x).re) := by
      simpa [Complex.reCLM_apply] using
        Complex.reCLM.integrable_comp (cauchyFunctional_integrable_complex (realCutoffFun R))
    have hnonneg : ∀ x : ℝ, 0 ≤ (cauchyDensity x : ℝ) * (realCutoffFun R x).re := fun x ↦ by
      change 0 ≤ (cauchyDensity x : ℝ) * ((max (0 : ℝ) (min 1 (R + 1 - |x|)) : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; exact mul_nonneg (cauchyDensity x).2 (le_max_left 0 _)
    have hset : ∫ x in Set.Ioc (-R) R, (cauchyDensity x : ℝ) * (realCutoffFun R x).re ≤
        (cauchyFunctional (realCutoffFun R)).re :=
      cauchyFunctional_re_eq_integral (realCutoffFun R) ▸
        setIntegral_le_integral hint_vol (Eventually.of_forall hnonneg)
    have heq_on : Set.EqOn (fun x ↦ (cauchyDensity x : ℝ) * (realCutoffFun R x).re)
        (fun x ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹) (Set.Ioc (-R) R) := fun x hx ↦ by
      have habs : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2⟩
      have hcut : realCutoffFun R x = 1 := by
        change ((max (0 : ℝ) (min 1 (R + 1 - |x|)) : ℝ) : ℂ) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]
      dsimp only; rw [hcut, Complex.one_re, mul_one, cauchyDensity_apply, mul_inv]
    have hIoc : ∫ x in Set.Ioc (-R) R, (cauchyDensity x : ℝ) * (realCutoffFun R x).re =
        (Real.arctan R - Real.arctan (-R)) / Real.pi := by
      rw [setIntegral_congr_fun measurableSet_Ioc heq_on,
        ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
        integral_inv_one_add_sq]; ring
    have hle_norm : (cauchyFunctional (realCutoffFun R)).re ≤ ‖cauchyFunctional‖ :=
      (Complex.re_le_norm _).trans ((cauchyFunctional.le_opNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_left (norm_realCutoffFun_le_one R) (norm_nonneg _)))
    exact (hIoc ▸ hset).trans hle_norm
  · push Not at hR; have h1 := Real.arctan_lt_zero.mpr hR
    have h2 := Real.arctan_pos.mpr (by linarith : 0 < -R)
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le).trans
      (norm_nonneg cauchyFunctional)

/-- The Cauchy state $\tau_{\lambda_h}$ on $C_0(\mathbb{R}, \mathbb{C})$. -/
def cauchyState : WeakDual ℂ C₀(ℝ, ℂ) := StrongDual.toWeakDual cauchyFunctional

@[simp, grind =]
theorem cauchyState_apply (f : C₀(ℝ, ℂ)) : cauchyState f = cauchyFunctional f := rfl

/-- `cauchyState` belongs to `TauCeti.stateSpace C₀(ℝ, ℂ)`. -/
theorem cauchyState_mem_stateSpace : cauchyState ∈ TauCeti.stateSpace C₀(ℝ, ℂ) := by
  refine TauCeti.mem_stateSpace_iff.mpr ⟨fun f hf ↦ ?_, ?_⟩
  · have hpos : ∀ x : ℝ, 0 ≤ f x := apply_nonneg_of_nonneg hf
    have hre_eq : ∀ x : ℝ, f x = ((f x).re : ℂ) := fun x ↦
      Complex.ext rfl (Complex.nonneg_iff.mp (hpos x)).2.symm
    have hint_eq : cauchyState f = ((∫ x, (f x).re ∂cauchyMeasure : ℝ) : ℂ) := by
      rw [cauchyState_apply, cauchyFunctional_apply]
      conv_lhs => arg 2; ext x; rw [hre_eq x]
      exact integral_ofReal
    rw [hint_eq, Complex.nonneg_iff]
    exact ⟨integral_nonneg fun x ↦ (Complex.nonneg_iff.mp (hpos x)).1, (Complex.ofReal_im _).symm⟩
  · simpa [cauchyState] using opNorm_cauchyFunctional_eq_one

/-- `cauchyFunctional` bundled as a positive continuous linear functional. -/
def cauchyTrace : C₀(ℝ, ℂ) →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀ cauchyFunctional fun _ hf ↦
    TauCeti.map_nonneg_of_mem_stateSpace cauchyState_mem_stateSpace hf

/-- `cauchyTrace` is a faithful trace on $C_0(\mathbb{R}, \mathbb{C})$. -/
theorem isFaithfulTrace_cauchyTrace : IsFaithfulTrace cauchyTrace := by
  refine ⟨fun a b ↦ by rw [mul_comm], fun f hf h0 ↦ ?_⟩
  have hpos : ∀ x : ℝ, 0 ≤ f x := apply_nonneg_of_nonneg hf
  let g : ℝ → ℝ := fun x ↦ (cauchyDensity x : ℝ) * (f x).re
  have hg_cont : Continuous g := (continuous_subtype_val.comp continuous_cauchyDensity).mul
    (Complex.continuous_re.comp f.continuous)
  have hg_nonneg : 0 ≤ g := fun x ↦
    mul_nonneg (cauchyDensity x).2 (Complex.nonneg_iff.mp (hpos x)).1
  have hg_int : Integrable g := by
    simpa [g, Complex.reCLM_apply] using
      Complex.reCLM.integrable_comp (cauchyFunctional_integrable_complex f)
  have hg_integral : ∫ x, g x = 0 := by
    have hre0 : (cauchyFunctional f).re = 0 := by
      have h1 : cauchyFunctional f = cauchyTrace f := rfl; rw [h1, h0, Complex.zero_re]
    rwa [cauchyFunctional_re_eq_integral] at hre0
  have hae : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_integral
  have hg_zero : ∀ x : ℝ, g x = 0 := fun x ↦ by
    by_contra hne
    exact ((isOpen_ne.preimage hg_cont).measure_pos volume ⟨x, hne⟩).ne' (ae_iff.mp hae)
  ext x; have hd_ne : (cauchyDensity x : ℝ) ≠ 0 := inv_ne_zero (by positivity)
  exact Complex.ext ((mul_eq_zero.mp (hg_zero x)).resolve_left hd_ne)
    (Complex.nonneg_iff.mp (hpos x)).2.symm

/-- Point evaluation at $0$ on $C_0(\mathbb{R}, \mathbb{C})$ as a continuous linear functional. -/
def diracZeroFunctional : C₀(ℝ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact f.toBCF.norm_coe_le_norm 0

@[simp, grind =]
theorem diracZeroFunctional_apply (f : C₀(ℝ, ℂ)) : diracZeroFunctional f = f 0 := rfl

private lemma opNorm_diracZeroFunctional_eq_one : ‖diracZeroFunctional‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have heval : ‖diracZeroFunctional (realCutoffFun 1)‖ = 1 := by
    change ‖((max (0 : ℝ) (min 1 (1 + 1 - |(0 : ℝ)|)) : ℝ) : ℂ)‖ = 1; norm_num
  calc (1 : ℝ) = ‖diracZeroFunctional (realCutoffFun 1)‖ := heval.symm
    _ ≤ ‖diracZeroFunctional‖ * ‖realCutoffFun 1‖ := diracZeroFunctional.le_opNorm _
    _ ≤ ‖diracZeroFunctional‖ * 1 := by gcongr; exact norm_realCutoffFun_le_one 1
    _ = ‖diracZeroFunctional‖ := mul_one _

/-- The Dirac point-mass state $\delta_0(f) = f(0)$ on $C_0(\mathbb{R}, \mathbb{C})$. -/
def diracZeroState : WeakDual ℂ C₀(ℝ, ℂ) := StrongDual.toWeakDual diracZeroFunctional

@[simp, grind =]
theorem diracZeroState_apply (f : C₀(ℝ, ℂ)) : diracZeroState f = f 0 := rfl

/-- `diracZeroState` belongs to `TauCeti.stateSpace C₀(ℝ, ℂ)`. -/
theorem diracZeroState_mem_stateSpace : diracZeroState ∈ TauCeti.stateSpace C₀(ℝ, ℂ) :=
  TauCeti.mem_stateSpace_iff.mpr ⟨fun f hf ↦ apply_nonneg_of_nonneg hf 0,
    by simpa [diracZeroState] using opNorm_diracZeroFunctional_eq_one⟩

/-- The unitization extension of `cauchyState` is a state on $C_0(\mathbb{R}, \mathbb{C})^{+1}$. -/
theorem unitizeState_cauchyState_mem_stateSpace :
    unitizeState cauchyState ∈ TauCeti.stateSpace C₀(ℝ, ℂ)⁺¹ :=
  unitizeState_mem_stateSpace cauchyState_mem_stateSpace

/-- The unitization extension of `diracZeroState` is a state on `C₀(ℝ, ℂ)⁺¹`. -/
theorem unitizeState_diracZeroState_mem_stateSpace :
    unitizeState diracZeroState ∈ TauCeti.stateSpace C₀(ℝ, ℂ)⁺¹ :=
  unitizeState_mem_stateSpace diracZeroState_mem_stateSpace

/-- Cutoff radius $R_n = \tan\bigl(\frac{\pi}{2}(1 - 2^{-(n+1)})\bigr) > 0$. -/
def cauchyCutoff (n : ℕ) : ℝ := Real.tan (Real.pi / 2 * (1 - (2 : ℝ) ^ (-((n : ℤ) + 1))))

private lemma cauchyCutoff_angle_bounds (n : ℕ) :
    Real.pi / 4 ≤ Real.pi / 2 * (1 - (2 : ℝ) ^ (-((n : ℤ) + 1))) ∧
      Real.pi / 2 * (1 - (2 : ℝ) ^ (-((n : ℤ) + 1))) < Real.pi / 2 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((n : ℤ) + 1)) := by positivity
  have hpow_le : (2 : ℝ) ^ (-((n : ℤ) + 1)) ≤ 2⁻¹ := by
    have h1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    calc (2 : ℝ) ^ (-((n : ℤ) + 1)) = 2⁻¹ * (2 : ℝ) ^ (-(n : ℤ)) := by
          rw [show (-((n : ℤ) + 1) : ℤ) = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add₀ two_ne_zero,
            zpow_neg_one]
      _ ≤ 2⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2⁻¹ := mul_one _
  constructor <;> nlinarith [Real.pi_pos]

/-- `cauchyCutoff n` is strictly positive for every `n : ℕ`. -/
theorem cauchyCutoff_pos (n : ℕ) : 0 < cauchyCutoff n := by
  obtain ⟨h1, h2⟩ := cauchyCutoff_angle_bounds n
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) h2

/-- `cauchyCutoff n` diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_cauchyCutoff_atTop : Tendsto cauchyCutoff atTop atTop := by
  let θ : ℕ → ℝ := fun n ↦ Real.pi / 2 * (1 - (2 : ℝ) ^ (-((n : ℤ) + 1)))
  have hθ_lim : Tendsto θ atTop (𝓝 (Real.pi / 2)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℤ) + 1))) atTop (𝓝 0) :=
      hpow.congr fun n ↦ by rw [← zpow_natCast, inv_zpow, ← zpow_neg, Nat.cast_add, Nat.cast_one]
    simpa [θ] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).const_mul (Real.pi / 2)
  have hsin : Tendsto (fun n ↦ Real.sin (θ n)) atTop (𝓝 1) := by
    change Tendsto (Real.sin ∘ θ) atTop (𝓝 1)
    simpa [Real.sin_pi_div_two] using (Real.continuous_sin.tendsto _).comp hθ_lim
  have hcos_gt : Tendsto (fun n ↦ Real.cos (θ n)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · change Tendsto (Real.cos ∘ θ) atTop (𝓝 0)
      simpa [Real.cos_pi_div_two] using (Real.continuous_cos.tendsto _).comp hθ_lim
    · obtain ⟨h1, h2⟩ := cauchyCutoff_angle_bounds n
      dsimp [θ]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  refine (hsin.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos_gt)).congr fun n ↦ ?_
  rw [cauchyCutoff, Real.tan_eq_sin_div_cos]; simp only [Function.comp_def, θ, div_eq_mul_inv]

/-- Explicit test function $f_n(x) = \max(0, \min(x, 2 R_n - x))$ in `C₀(ℝ, ℂ)`. -/
def cauchyTestFun (n : ℕ) : C₀(ℝ, ℂ) where
  toFun x := ((max (0 : ℝ) (min x (2 * cauchyCutoff n - x)) : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := tendsto_nhds.mpr fun U _ h0U ↦ by
    filter_upwards [(isCompact_Icc (a := (0 : ℝ)) (b := 2 * cauchyCutoff n)).compl_mem_cocompact]
      with x hx
    have hle : min x (2 * cauchyCutoff n - x) ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hx ⟨(lt_min_iff.mp hgt).1.le, by linarith [(lt_min_iff.mp hgt).2]⟩
    simpa [max_eq_left hle] using h0U

@[simp, grind =]
theorem cauchyTestFun_apply (n : ℕ) (x : ℝ) :
    cauchyTestFun n x = ((max (0 : ℝ) (min x (2 * cauchyCutoff n - x)) : ℝ) : ℂ) := rfl

/-- Each test function `cauchyTestFun n` is self-adjoint. -/
theorem cauchyTestFun_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (cauchyTestFun n) := by
  ext x; simp [ZeroAtInftyContinuousMap.star_apply]

/-- Each test function `cauchyTestFun n` has Lipschitz seminorm at most `1`. -/
theorem cauchyTestFun_lip_le_one (n : ℕ) : lipschitzLipSeminorm (cauchyTestFun n) ≤ 1 := by
  refine (lipschitzLipSeminorm_le_iff _ 1).mpr fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, cauchyTestFun_apply, cauchyTestFun_apply,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set R := cauchyCutoff n
  refine (abs_max_sub_max_le_max 0 (min x (2 * R - x)) 0 (min y (2 * R - y))).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max x (2 * R - x) y (2 * R - y)).trans (max_le le_rfl ?_)
  rw [show (2 * R - x) - (2 * R - y) = y - x by ring, abs_sub_comm]

/-- The Dirac state at `0` vanishes on every test function `cauchyTestFun n`. -/
theorem diracZeroState_cauchyTestFun (n : ℕ) : diracZeroState (cauchyTestFun n) = 0 := by
  have hpos : 0 < 2 * cauchyCutoff n := mul_pos two_pos (cauchyCutoff_pos n); simp [hpos.le]

/-- Explicit logarithmic lower bound on `cauchyState (cauchyTestFun n)`. -/
theorem cauchyState_cauchyTestFun_ge (n : ℕ) :
    (1 / (2 * Real.pi)) * Real.log (cauchyCutoff n ^ 2 + 1) ≤
      (cauchyState (cauchyTestFun n)).re := by
  set R := cauchyCutoff n; have hR : 0 < R := cauchyCutoff_pos n
  have hint_vol : Integrable (fun x : ℝ ↦ (cauchyDensity x : ℝ) * (cauchyTestFun n x).re) := by
    simpa [Complex.reCLM_apply] using
      Complex.reCLM.integrable_comp (cauchyFunctional_integrable_complex (cauchyTestFun n))
  have hnonneg : ∀ x : ℝ, 0 ≤ (cauchyDensity x : ℝ) * (cauchyTestFun n x).re := fun x ↦ by
    rw [cauchyTestFun_apply, Complex.ofReal_re]
    exact mul_nonneg (cauchyDensity x).2 (le_max_left 0 _)
  have hset : ∫ x in Set.Ioc 0 R, (cauchyDensity x : ℝ) * (cauchyTestFun n x).re ≤
      (cauchyState (cauchyTestFun n)).re := by
    rw [cauchyState_apply, cauchyFunctional_re_eq_integral]
    exact setIntegral_le_integral hint_vol (Eventually.of_forall hnonneg)
  have heq_on : Set.EqOn (fun x ↦ (cauchyDensity x : ℝ) * (cauchyTestFun n x).re)
      (fun x ↦ Real.pi⁻¹ * (x / (1 ^ 2 + x ^ 2))) (Set.Ioc 0 R) := fun x hx ↦ by
    have hfun : (cauchyTestFun n x).re = x := by
      rw [cauchyTestFun_apply, Complex.ofReal_re, min_eq_left (by linarith [hx.2]),
        max_eq_right hx.1.le]
    dsimp only; rw [hfun, cauchyDensity_apply, mul_inv, one_pow]; ring
  have hIoc : ∫ x in Set.Ioc 0 R, (cauchyDensity x : ℝ) * (cauchyTestFun n x).re =
      (1 / (2 * Real.pi)) * Real.log (R ^ 2 + 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioc heq_on, ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_const_mul, integral_id_div_sq_add_sq one_ne_zero]
    simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.log_one, sub_zero]
    rw [add_comm (1 : ℝ) (R ^ 2)]; ring
  exact hIoc ▸ hset

/-- The Monge–Kantorovich extended distance for `lipschitzLipSeminorm` between `cauchyState` and
`diracZeroState` on $C_0(\mathbb{R}, \mathbb{C})$ is `⊤`. -/
theorem mongeKantorovichEDist_cauchy_dirac_eq_top :
    lipschitzLipSeminorm.mongeKantorovichEDist cauchyState diracZeroState = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun c hc_lt ↦ ?_
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hc_lt.ne
  have hlim : Tendsto (fun n : ℕ ↦ (1 / (2 * Real.pi)) * Real.log (cauchyCutoff n ^ 2 + 1))
      atTop atTop :=
    (Real.tendsto_log_atTop.comp (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_cauchyCutoff_atTop).atTop_add tendsto_const_nhds)).const_mul_atTop (by positivity)
  obtain ⟨n, hn⟩ := (hlim.eventually_ge_atTop (M : ℝ)).exists
  have hge_norm : (M : ℝ) ≤ ‖cauchyState (cauchyTestFun n) - diracZeroState (cauchyTestFun n)‖ := by
    rw [diracZeroState_cauchyTestFun, sub_zero]
    exact (hn.trans (cauchyState_cauchyTestFun_ge n)).trans (Complex.re_le_norm _)
  have hge_enn : (M : ℝ≥0∞) ≤
      (‖cauchyState (cauchyTestFun n) - diracZeroState (cauchyTestFun n)‖₊ : ℝ≥0∞) := by
    simpa [ENNReal.coe_nnreal_eq, coe_nnNorm] using ENNReal.ofReal_le_ofReal hge_norm
  exact hM.le.trans (hge_enn.trans (lipschitzLipSeminorm.nnnorm_sub_apply_le_mongeKantorovichEDist
    (φ := cauchyState) (ψ := diracZeroState) (cauchyTestFun_lip_le_one n)))

/-- The unitized Monge–Kantorovich distance between `unitizeState cauchyState` and
`unitizeState diracZeroState` is `⊤`. -/
theorem mongeKantorovichEDist_unitize_cauchy_dirac_eq_top :
    lipschitzLipSeminormUnitize.mongeKantorovichEDist
      (unitizeState cauchyState) (unitizeState diracZeroState) = ⊤ := by
  have hvan : lipschitzLipSeminormUnitize.VanishesOnScalars :=
    vanishesOnScalars_extendUnitizationLip lipschitzLipSeminorm
  rw [← mongeKantorovichEDist_restrictInrLip_eq hvan (fun _ ↦ rfl) (fun _ ↦ rfl)]
  simpa [lipschitzLipSeminormUnitize] using mongeKantorovichEDist_cauchy_dirac_eq_top

/-- `(C₀(ℝ, ℂ)⁺¹, lipschitzLipSeminormUnitize)` is not a compact quantum metric space. -/
theorem not_isCompactQuantumMetric_real_lipschitz :
    ¬ lipschitzLipSeminormUnitize.IsCompactQuantumMetric := fun ⟨hfin, _⟩ ↦
  (lt_irrefl ⊤) (mongeKantorovichEDist_unitize_cauchy_dirac_eq_top ▸
    hfin _ unitizeState_cauchyState_mem_stateSpace _ unitizeState_diracZeroState_mem_stateSpace)

/-- `(C₀(ℝ, ℂ), lipschitzLipSeminormUnitize, ⊤)` is not a quantum Lipschitz triple. -/
theorem not_isQuantumLipschitzTriple_real_lipschitz :
    ¬ IsQuantumLipschitzTriple lipschitzLipSeminormUnitize
      (⊤ : NonUnitalStarSubalgebra ℂ C₀(ℝ, ℂ)) :=
  fun h ↦ not_isCompactQuantumMetric_real_lipschitz h.isCompactQuantumMetric
end CauchyAndDiracStates

section RealLipschitzArzelaAscoli

/-- Every element of $C_0(\mathbb{R}, \mathbb{C})$ admitting a right local unit has compact
support. -/
theorem hasCompactSupport_of_mul_eq {a u : C₀(ℝ, ℂ)} (hau : a * u = a) : HasCompactSupport a := by
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
    ((Metric.tendsto_nhds.mp u.zero_at_infty') (1 / 2) (by positivity))
  have hsupp : Function.support a ⊆ K := fun x hx ↦ by
    by_contra hxK
    have hlt : ‖u x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hxK
    have heval : a x * u x = a x := congrArg (fun f : C₀(ℝ, ℂ) ↦ f x) hau
    have hu1 : u x = 1 := mul_left_cancel₀ hx (heval.trans (mul_one (a x)).symm)
    rw [hu1, norm_one] at hlt; linarith
  exact hK_comp.of_isClosed_subset (isClosed_tsupport a) (closure_minimal hsupp hK_comp.isClosed)

/-- Every compactly supported element of $C_0(\mathbb{R}, \mathbb{C})$ admits a self-adjoint
two-sided local unit in $C_0(\mathbb{R}, \mathbb{C})$. -/
theorem exists_isSelfAdjoint_mul_eq_of_hasCompactSupport {a : C₀(ℝ, ℂ)} (ha : HasCompactSupport a) :
    ∃ u : C₀(ℝ, ℂ), IsSelfAdjoint u ∧ a * u = a ∧ u * a = a := by
  obtain ⟨R₀, hR₀⟩ := ha.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hsa : IsSelfAdjoint (realCutoffFun R₀) := by
    ext x; simp [realCutoffFun, ZeroAtInftyContinuousMap.star_apply]
  have hau : a * realCutoffFun R₀ = a := by
    ext x; change a x * ((max (0 : ℝ) (min 1 (R₀ + 1 - |x|)) : ℝ) : ℂ) = a x
    by_cases hx : a x = 0
    · rw [hx, zero_mul]
    · have habs : |x| ≤ R₀ := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using
          hR₀ (subset_tsupport a (Function.mem_support.mpr hx))
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one, mul_one]
  exact ⟨realCutoffFun R₀, hsa, hau, mul_comm (realCutoffFun R₀) a ▸ hau⟩

/-- Local multipliers of `⊤` in $C_0(\mathbb{R}, \mathbb{C})$ are precisely the compactly supported
continuous functions. -/
theorem isLocalMultiplier_top_iff_hasCompactSupport (a : C₀(ℝ, ℂ)) :
    IsLocalMultiplier (⊤ : NonUnitalStarSubalgebra ℂ C₀(ℝ, ℂ)) a ↔ HasCompactSupport a :=
  ⟨fun ⟨_, _, _, _, hau, _⟩ ↦ hasCompactSupport_of_mul_eq hau, fun ha ↦
    let ⟨u, hsa, hau, hua⟩ := exists_isSelfAdjoint_mul_eq_of_hasCompactSupport ha
    ⟨trivial, u, trivial, hsa, hau, hua⟩⟩

private lemma dist_diff_lt_of_continuousAt_ball {f : C₀(ℝ, ℂ)} {t : ℝ} {δ η : ℝ}
    (hf : ∀ ⦃x : ℝ⦄, dist x t < δ → dist (f x) (f t) < η)
    {s₁ s₂ : ℝ} (h1 : dist s₁ t < δ) (h2 : dist s₂ t < δ) : ‖f s₁ - f s₂‖ < 2 * η := by
  have htri := dist_triangle_right (f s₁) (f s₂) (f t)
  rw [dist_eq_norm] at htri; linarith [hf h1, hf h2]

/-- Arzelà–Ascoli total boundedness for left compactly supported multipliers in
`(C₀(ℝ, ℂ), lipschitzLipSeminormUnitize)`. -/
theorem totallyBounded_mul_real_lipschitz_of_hasCompactSupport {a : C₀(ℝ, ℂ)}
    (ha : HasCompactSupport a) (b : C₀(ℝ, ℂ)) :
    TotallyBounded ((fun x : C₀(ℝ, ℂ)⁺¹ ↦ (a : C₀(ℝ, ℂ)⁺¹) * x * (b : C₀(ℝ, ℂ)⁺¹)) ''
      {x : C₀(ℝ, ℂ)⁺¹ | IsSelfAdjoint x ∧ lipschitzLipSeminormUnitize x ≤ 1 ∧
        unitizeState diracZeroState x = 0}) := by
  obtain ⟨R₀, hR₀⟩ := ha.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have ha_zero : ∀ t : ℝ, R < |t| → a t = 0 := fun t ht ↦ by
    by_contra hne; have hmem : |t| ≤ R₀ := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using
        hR₀ (subset_tsupport a (Function.mem_support.mpr hne))
    linarith [le_max_left R₀ 1]
  let I : Type := Set.Icc (-R) R
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let S₀ : Set C₀(ℝ, ℂ) := {g : C₀(ℝ, ℂ) | (∀ t : ℝ, R < |t| → g t = 0) ∧
    ∃ f : C₀(ℝ, ℂ), (∀ t s : ℝ, ‖f t - f s‖ ≤ |t - s|) ∧ ∀ t : ℝ, g t = a t * (f t - f 0) * b t}
  have hS_sub : (fun x : C₀(ℝ, ℂ)⁺¹ ↦ (a : C₀(ℝ, ℂ)⁺¹) * x * (b : C₀(ℝ, ℂ)⁺¹)) ''
      {x : C₀(ℝ, ℂ)⁺¹ | IsSelfAdjoint x ∧ lipschitzLipSeminormUnitize x ≤ 1 ∧
        unitizeState diracZeroState x = 0} ⊆ Unitization.inr '' S₀ := by
    rintro _ ⟨x, ⟨_, hx_lip, hx_dirac⟩, rfl⟩
    have hfst : x.fst = -x.snd 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [diracZeroState_apply] using hx_dirac)
    have hmul : (a : C₀(ℝ, ℂ)⁺¹) * x * (b : C₀(ℝ, ℂ)⁺¹) =
        ((a * (x.fst • b + x.snd * b) : C₀(ℝ, ℂ)) : C₀(ℝ, ℂ)⁺¹) := by
      have hx : x = Unitization.inl x.fst + (x.snd : C₀(ℝ, ℂ)⁺¹) :=
        (Unitization.inl_fst_add_inr_snd_eq x).symm
      conv_lhs => rw [hx]
      apply Unitization.ext <;> simp [mul_add, add_mul, mul_assoc, mul_smul_comm]
    dsimp only; rw [hmul]
    refine ⟨a * (x.fst • b + x.snd * b), ⟨fun t ht ↦ ?_, x.snd, ?_, fun t ↦ ?_⟩, rfl⟩
    · change a t * (x.fst * b t + x.snd t * b t) = 0; rw [ha_zero t ht, zero_mul]
    · intro t s; simpa using (lipschitzLipSeminorm_le_iff x.snd 1).mp hx_lip t s
    · change a t * (x.fst * b t + x.snd t * b t) = a t * (x.snd t - x.snd 0) * b t; rw [hfst]; ring
  let rest : C₀(ℝ, ℂ) → (I →ᵇ ℂ) := fun g ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I ↦ g t.1, g.continuous.comp continuous_subtype_val⟩
  have hrest_iso : ∀ g₁ ∈ S₀, ∀ g₂ ∈ S₀, dist (rest g₁) (rest g₂) = dist g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂; refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.dist_le dist_nonneg]; intro t
      change dist (g₁.toBCF t.1) (g₂.toBCF t.1) ≤ dist g₁.toBCF g₂.toBCF
      exact BoundedContinuousFunction.dist_coe_le_dist t.1
    · rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist,
        BoundedContinuousFunction.dist_le dist_nonneg]
      intro t; by_cases ht : |t| ≤ R
      · exact BoundedContinuousFunction.dist_coe_le_dist (f := rest g₁) (g := rest g₂)
          (⟨t, abs_le.mp ht⟩ : I)
      · change dist (g₁ t) (g₂ t) ≤ _
        rw [hg₁.1 t (lt_of_not_ge ht), hg₂.1 t (lt_of_not_ge ht), dist_self]; exact dist_nonneg
  let M : ℝ := ‖a‖ * R * ‖b‖
  have hin_ball : ∀ (h : I →ᵇ ℂ) (t : I), h ∈ rest '' S₀ → h t ∈ Metric.closedBall (0 : ℂ) M := by
    rintro _ t ⟨g, ⟨_, f, hf_lip, hg_eq⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]; change ‖g t.1‖ ≤ M
    rw [hg_eq t.1, norm_mul, norm_mul]
    have ha_le : ‖a t.1‖ ≤ ‖a‖ :=
      ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := a) ▸ a.toBCF.norm_coe_le_norm t.1
    have hb_le : ‖b t.1‖ ≤ ‖b‖ :=
      ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := b) ▸ b.toBCF.norm_coe_le_norm t.1
    have hf_le : ‖f t.1 - f 0‖ ≤ R := by
      have h1 := hf_lip t.1 0; rw [sub_zero] at h1; exact h1.trans (abs_le.mpr t.2)
    exact mul_le_mul (mul_le_mul ha_le hf_le (norm_nonneg _) (norm_nonneg _)) hb_le
      (norm_nonneg _) (by positivity)
  have hequi : Equicontinuous ((↑) : (rest '' S₀) → I → ℂ) := by
    intro t; rw [Metric.equicontinuousAt_iff_pair]; intro ε hε
    set C₁ : ℝ := R * ‖b‖ + 1; set C₂ : ℝ := ‖a‖ * ‖b‖ + 1; set C₃ : ℝ := ‖a‖ * R + 1
    have hC₁ : 0 < C₁ := by positivity
    have hC₂ : 0 < C₂ := by positivity
    have hC₃ : 0 < C₃ := by positivity
    obtain ⟨δa, _, hδa⟩ := Metric.continuousAt_iff.mp (a.continuous.continuousAt (x := t.1))
      (ε / (6 * C₁)) (by positivity)
    obtain ⟨δb, _, hδb⟩ := Metric.continuousAt_iff.mp (b.continuous.continuousAt (x := t.1))
      (ε / (6 * C₃)) (by positivity)
    refine ⟨Metric.ball t (min (δa / 2) (min (δb / 2) (ε / (6 * C₂)))),
      Metric.ball_mem_nhds t (by positivity), ?_⟩
    rintro s₁ hs₁ s₂ hs₂ ⟨_, g, ⟨_, f, hf_lip, hg_eq⟩, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq] at hs₁ hs₂
    have hs12 : dist s₁.1 s₂.1 < ε / (3 * C₂) := by
      have h1 := hs₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := hs₂.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact (dist_triangle_right s₁.1 s₂.1 t.1).trans_lt
        ((add_lt_add h1 h2).trans_eq (by field_simp [hC₂.ne']; ring))
    have ha_diff : ‖a s₁.1 - a s₂.1‖ < ε / (3 * C₁) :=
      (dist_diff_lt_of_continuousAt_ball hδa
        (hs₁.trans_le ((min_le_left _ _).trans (by linarith)))
        (hs₂.trans_le ((min_le_left _ _).trans (by linarith)))).trans_eq
          (by field_simp [hC₁.ne']; ring)
    have hb_diff : ‖b s₁.1 - b s₂.1‖ < ε / (3 * C₃) :=
      (dist_diff_lt_of_continuousAt_ball hδb
        (hs₁.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)))
        (hs₂.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)))).trans_eq
          (by field_simp [hC₃.ne']; ring)
    have hf_diff : ‖f s₁.1 - f s₂.1‖ ≤ dist s₁.1 s₂.1 := by
      simpa [Real.dist_eq] using hf_lip s₁.1 s₂.1
    have hfs1 : ‖f s₁.1 - f 0‖ ≤ R := by
      have h1 := hf_lip s₁.1 0; rw [sub_zero] at h1; exact h1.trans (abs_le.mpr s₁.2)
    have hfs2 : ‖f s₂.1 - f 0‖ ≤ R := by
      have h1 := hf_lip s₂.1 0; rw [sub_zero] at h1; exact h1.trans (abs_le.mpr s₂.2)
    have has2 : ‖a s₂.1‖ ≤ ‖a‖ :=
      ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := a) ▸ a.toBCF.norm_coe_le_norm s₂.1
    have hbs1 : ‖b s₁.1‖ ≤ ‖b‖ :=
      ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := b) ▸ b.toBCF.norm_coe_le_norm s₁.1
    change dist (g s₁.1) (g s₂.1) < ε
    rw [dist_eq_norm, hg_eq s₁.1, hg_eq s₂.1, show a s₁.1 * (f s₁.1 - f 0) * b s₁.1 -
      a s₂.1 * (f s₂.1 - f 0) * b s₂.1 = (a s₁.1 - a s₂.1) * (f s₁.1 - f 0) * b s₁.1 +
      a s₂.1 * (f s₁.1 - f s₂.1) * b s₁.1 + a s₂.1 * (f s₂.1 - f 0) * (b s₁.1 - b s₂.1) by ring]
    have t1 : ‖(a s₁.1 - a s₂.1) * (f s₁.1 - f 0) * b s₁.1‖ < ε / 3 := by
      rw [norm_mul, norm_mul]
      calc ‖a s₁.1 - a s₂.1‖ * ‖f s₁.1 - f 0‖ * ‖b s₁.1‖ ≤ ‖a s₁.1 - a s₂.1‖ * R * ‖b‖ := by gcongr
        _ ≤ ‖a s₁.1 - a s₂.1‖ * C₁ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by dsimp [C₁]; linarith)
              (norm_nonneg _)
        _ < (ε / (3 * C₁)) * C₁ := mul_lt_mul_of_pos_right ha_diff hC₁
        _ = ε / 3 := by field_simp [hC₁.ne']
    have t2 : ‖a s₂.1 * (f s₁.1 - f s₂.1) * b s₁.1‖ < ε / 3 := by
      rw [norm_mul, norm_mul]
      calc ‖a s₂.1‖ * ‖f s₁.1 - f s₂.1‖ * ‖b s₁.1‖ ≤ ‖a‖ * dist s₁.1 s₂.1 * ‖b‖ := by gcongr
        _ = dist s₁.1 s₂.1 * (‖a‖ * ‖b‖) := by ring
        _ ≤ dist s₁.1 s₂.1 * C₂ := mul_le_mul_of_nonneg_left (by dsimp [C₂]; linarith) dist_nonneg
        _ < (ε / (3 * C₂)) * C₂ := mul_lt_mul_of_pos_right hs12 hC₂
        _ = ε / 3 := by field_simp [hC₂.ne']
    have t3 : ‖a s₂.1 * (f s₂.1 - f 0) * (b s₁.1 - b s₂.1)‖ < ε / 3 := by
      rw [norm_mul, norm_mul]
      calc ‖a s₂.1‖ * ‖f s₂.1 - f 0‖ * ‖b s₁.1 - b s₂.1‖ ≤ ‖a‖ * R * ‖b s₁.1 - b s₂.1‖ := by gcongr
        _ ≤ C₃ * ‖b s₁.1 - b s₂.1‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [C₃]; linarith) (norm_nonneg _)
        _ < C₃ * (ε / (3 * C₃)) := mul_lt_mul_of_pos_left hb_diff hC₃
        _ = ε / 3 := by field_simp [hC₃.ne']
    calc ‖_ + _ + _‖ ≤ (‖_‖ + ‖_‖) + ‖_‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add t1 t2) t3
      _ = ε := by ring
  have hcomp_cl : IsCompact (closure (rest '' S₀)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) M)
      (isCompact_closedBall 0 M) (rest '' S₀) hin_ball hequi
  have hrest_iso' : Isometry (S₀.domRestrict rest) :=
    Isometry.of_dist_eq fun g₁ g₂ ↦ hrest_iso g₁ g₁.2 g₂ g₂.2
  have htb_S0 : TotallyBounded S₀ := by
    have htb_univ : TotallyBounded (univ : Set S₀) :=
      (totallyBounded_image_iff hrest_iso'.isUniformInducing).mp (by
        have himg : (S₀.domRestrict rest) '' univ = rest '' S₀ := by ext h; simp [Set.domRestrict]
        rw [himg]; exact hcomp_cl.totallyBounded.subset subset_closure)
    simpa using htb_univ.image isUniformEmbedding_subtype_val.uniformContinuous
  exact (htb_S0.image (Unitization.isometry_inr (𝕜 := ℂ) (A := C₀(ℝ, ℂ))).uniformContinuous).subset
    hS_sub

/-- `(C₀(ℝ, ℂ), lipschitzLipSeminormUnitize, ⊤)` is a quantum locally compact metric space. -/
theorem isQuantumLocallyCompactMetricSpace_real_lipschitz :
    IsQuantumLocallyCompactMetricSpace lipschitzLipSeminormUnitize
      (⊤ : NonUnitalStarSubalgebra ℂ C₀(ℝ, ℂ)) where
  isLipschitzTriple := isLipschitzTriple_real_lipschitz
  exists_state_totallyBounded :=
    ⟨unitizeState diracZeroState, unitizeState_diracZeroState_mem_stateSpace,
      fun _ ha b _ ↦ totallyBounded_mul_real_lipschitz_of_hasCompactSupport
        ((isLocalMultiplier_top_iff_hasCompactSupport _).mp ha) b⟩

/-- Non-local function $\psi(x) = (1 + x^2)^{-1/8}$ in $C_0(\mathbb{R}, \mathbb{C})$. -/
def slowDecayFun : C₀(ℝ, ℂ) where
  toFun x := (((Real.sqrt (Real.sqrt (Real.sqrt (1 + x ^ 2))))⁻¹ : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun x ↦
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))).ne')
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set B : ℝ := ε⁻¹ + 1; have hB_pos : 0 < B := by positivity
    set R : ℝ := B ^ 4
    filter_upwards [(isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact] with x hx
    have hxR : R < |x| := by by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
    have hR_pos : 0 < R := by positivity
    have hsq : (B ^ 4) ^ 2 < 1 + x ^ 2 := by
      have h1 : R ^ 2 < |x| ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hR_pos, abs_abs]; exact hxR)
      rw [sq_abs] at h1; linarith [show (B ^ 4) ^ 2 = R ^ 2 from rfl]
    have hs1 : B ^ 4 < Real.sqrt (1 + x ^ 2) := by
      simpa [Real.sqrt_sq (show 0 ≤ B ^ 4 by positivity)] using
        Real.sqrt_lt_sqrt (sq_nonneg (B ^ 4)) hsq
    have hs2 : B ^ 2 < Real.sqrt (Real.sqrt (1 + x ^ 2)) := by
      simpa [Real.sqrt_sq (sq_nonneg B)] using Real.sqrt_lt_sqrt (sq_nonneg (B ^ 2))
        (show (B ^ 2) ^ 2 < Real.sqrt (1 + x ^ 2) by convert hs1 using 1; ring)
    have hs3 : B < Real.sqrt (Real.sqrt (Real.sqrt (1 + x ^ 2))) := by
      simpa [Real.sqrt_sq hB_pos.le] using Real.sqrt_lt_sqrt (sq_nonneg B) hs2
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (inv_strictAnti₀ hB_pos hs3).trans ((inv_lt_comm₀ hB_pos hε).mpr (by dsimp [B]; linarith))

@[simp, grind =]
theorem slowDecayFun_apply (x : ℝ) :
    slowDecayFun x = (((Real.sqrt (Real.sqrt (Real.sqrt (1 + x ^ 2))))⁻¹ : ℝ) : ℂ) := rfl

/-- Sharpness of Latrémolière's local-multiplier restriction: for the non-compactly-supported
element `slowDecayFun` of $C_0(\mathbb{R}, \mathbb{C})$, two-sided multiplication of the
`diracZeroState`-centered self-adjoint Lip-unit ball by `slowDecayFun` is norm-unbounded. -/
theorem not_isBounded_mul_real_lipschitz_slowDecayFun :
    ¬ Bornology.IsBounded ((fun x : C₀(ℝ, ℂ)⁺¹ ↦
      (slowDecayFun : C₀(ℝ, ℂ)⁺¹) * x * (slowDecayFun : C₀(ℝ, ℂ)⁺¹)) ''
        {x : C₀(ℝ, ℂ)⁺¹ | IsSelfAdjoint x ∧ lipschitzLipSeminormUnitize x ≤ 1 ∧
          unitizeState diracZeroState x = 0}) := by
  intro hBdd; obtain ⟨C, hC⟩ := hBdd.subset_closedBall (0 : C₀(ℝ, ℂ)⁺¹)
  set B : ℝ := max C 1 + 1
  have hB1 : 1 < B := by dsimp [B]; linarith [le_max_right C 1]
  have hCB : C < B := by dsimp [B]; linarith [le_max_left C 1]
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  obtain ⟨n, hn⟩ := (tendsto_cauchyCutoff_atTop.eventually_ge_atTop (2 * B ^ 2)).exists
  set R : ℝ := cauchyCutoff n
  have hR2 : 2 < R := by nlinarith
  have hR_pos : 0 < R := by positivity
  let x : C₀(ℝ, ℂ)⁺¹ := (cauchyTestFun n : C₀(ℝ, ℂ)⁺¹)
  have hx_mem : x ∈ {x : C₀(ℝ, ℂ)⁺¹ | IsSelfAdjoint x ∧ lipschitzLipSeminormUnitize x ≤ 1 ∧
      unitizeState diracZeroState x = 0} :=
    ⟨by rw [IsSelfAdjoint, ← Unitization.inr_star, (cauchyTestFun_isSelfAdjoint n).star_eq],
      cauchyTestFun_lip_le_one n, by rw [unitizeState_inr, diracZeroState_cauchyTestFun]⟩
  have hnorm_le_C : ‖slowDecayFun * cauchyTestFun n * slowDecayFun‖ ≤ C := by
    have hin := hC ⟨x, hx_mem, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hin
    simpa [x, ← Unitization.inr_mul, Unitization.norm_inr] using hin
  have heval_le : ‖(slowDecayFun * cauchyTestFun n * slowDecayFun) R‖ ≤ C :=
    (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
      (f := slowDecayFun * cauchyTestFun n * slowDecayFun) ▸
      (slowDecayFun * cauchyTestFun n * slowDecayFun).toBCF.norm_coe_le_norm R).trans hnorm_le_C
  set s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (1 + R ^ 2)))
  have hs_pos : 0 < s :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hs_sq : s ^ 2 = Real.sqrt (Real.sqrt (1 + R ^ 2)) := Real.sq_sqrt (by positivity)
  have heval_eq : ‖(slowDecayFun * cauchyTestFun n * slowDecayFun) R‖ = R / s ^ 2 := by
    have htest : cauchyTestFun n R = (R : ℂ) := by
      rw [cauchyTestFun_apply, show cauchyCutoff n = R from rfl,
        min_eq_left (by linarith), max_eq_right hR_pos.le]
    change ‖slowDecayFun R * cauchyTestFun n R * slowDecayFun R‖ = R / s ^ 2
    rw [htest, slowDecayFun_apply, show Real.sqrt (Real.sqrt (Real.sqrt (1 + R ^ 2))) = s from rfl]
    have hc : ((s⁻¹ : ℝ) : ℂ) * (R : ℂ) * ((s⁻¹ : ℝ) : ℂ) = ((R / s ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hs_pos.ne']
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hs2_le : s ^ 2 ≤ R / B := by
    have hpoly : (1 + R ^ 2) * B ^ 4 ≤ R ^ 4 := by
      have h1 : 1 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
      have h2 : 4 * B ^ 4 ≤ R ^ 2 := by nlinarith
      nlinarith [sq_nonneg R, sq_nonneg B]
    have hdiv : 1 + R ^ 2 ≤ ((R / B) ^ 2) ^ 2 := by
      rw [← pow_mul, div_pow, le_div_iff₀ (by positivity)]; exact hpoly
    have hsq1 : Real.sqrt (1 + R ^ 2) ≤ (R / B) ^ 2 := by
      simpa [Real.sqrt_sq (sq_nonneg (R / B))] using Real.sqrt_le_sqrt hdiv
    rw [hs_sq]
    simpa [Real.sqrt_sq (div_nonneg hR_pos.le hB_pos.le)] using Real.sqrt_le_sqrt hsq1
  have hB_le : B ≤ R / s ^ 2 := by
    have h := (div_le_div_iff_of_pos_left hR_pos (div_pos hR_pos hB_pos)
      (sq_pos_of_pos hs_pos)).mpr hs2_le
    rwa [div_div_cancel₀ hR_pos.ne'] at h
  rw [heval_eq] at heval_le; linarith

/-- Two-sided multiplication of the `diracZeroState`-centered self-adjoint Lip-unit ball by the
non-local element `slowDecayFun` is not totally bounded in $C_0(\mathbb{R}, \mathbb{C})^{+1}$. -/
theorem not_totallyBounded_mul_real_lipschitz_slowDecayFun :
    ¬ TotallyBounded ((fun x : C₀(ℝ, ℂ)⁺¹ ↦
      (slowDecayFun : C₀(ℝ, ℂ)⁺¹) * x * (slowDecayFun : C₀(ℝ, ℂ)⁺¹)) ''
        {x : C₀(ℝ, ℂ)⁺¹ | IsSelfAdjoint x ∧ lipschitzLipSeminormUnitize x ≤ 1 ∧
          unitizeState diracZeroState x = 0}) :=
  fun h ↦ not_isBounded_mul_real_lipschitz_slowDecayFun h.isBounded

end RealLipschitzArzelaAscoli

section UnboundedOnePointCompactification

/-- The Alexandroff one-point compactification `OnePoint ℝ` is metrizable (since it is homeomorphic
to the circle), contrasting with `not_exists_metricSpace_onePoint_real_extending_dist`. -/
theorem metrizableSpace_onePoint_real : TopologicalSpace.MetrizableSpace (OnePoint ℝ) :=
  TauCeti.onePointRealHomeomorphCircle.isEmbedding.metrizableSpace

/-- If a pseudometric space `(X, d)` is unbounded, then no metric on its Alexandroff one-point
compactification `OnePoint X` extending `d` on `X` can induce the compact Alexandroff topology on
`OnePoint X`: any compact metric space is bounded, contradicting unboundedness of `X`. -/
theorem not_exists_metricSpace_onePoint_extending_dist {X : Type*} [PseudoMetricSpace X]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set X)) :
    ¬ ∃ m : MetricSpace (OnePoint X),
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (OnePoint X)) ∧
      ∀ x y : X, @dist (OnePoint X) m.toDist (x : OnePoint X) (y : OnePoint X) = dist x y := by
  rintro ⟨m, htop, hext⟩
  have hcomp : @IsCompact (OnePoint X) m.toUniformSpace.toTopologicalSpace Set.univ := by
    rw [htop]
    exact isCompact_univ
  have hbdd :
      @Bornology.IsBounded (OnePoint X) m.toPseudoMetricSpace.toBornology Set.univ :=
    @IsCompact.isBounded (OnePoint X) m.toPseudoMetricSpace Set.univ hcomp
  obtain ⟨C, hC⟩ :=
    (@Metric.isBounded_iff (OnePoint X) m.toPseudoMetricSpace Set.univ).mp hbdd
  apply hunb
  refine Metric.isBounded_iff.mpr ⟨C, fun x _ y _ ↦ ?_⟩
  rw [← hext x y]
  exact hC (Set.mem_univ (x : OnePoint X)) (Set.mem_univ (y : OnePoint X))

/-- No metric on the Alexandroff one-point compactification `OnePoint ℝ` extending the usual
absolute-value metric `dist` on `ℝ` can induce the compact Alexandroff topology on `OnePoint ℝ`. -/
theorem not_exists_metricSpace_onePoint_real_extending_dist :
    ¬ ∃ m : MetricSpace (OnePoint ℝ),
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (OnePoint ℝ)) ∧
      ∀ x y : ℝ, @dist (OnePoint ℝ) m.toDist (x : OnePoint ℝ) (y : OnePoint ℝ) = dist x y := by
  refine not_exists_metricSpace_onePoint_extending_dist fun hbdd ↦ ?_
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  have hle := hC (Set.mem_univ (max C 0 + 1)) (Set.mem_univ (0 : ℝ))
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [le_max_right C 0])] at hle
  linarith [le_max_left C 0]

end UnboundedOnePointCompactification

end Papers.arxiv_2604_02117

end
