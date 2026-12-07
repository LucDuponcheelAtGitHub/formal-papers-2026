module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaku Omiya, Pierre-Louis Poirion, Akiko
   Takeda, "Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed
   Noise", arXiv:2601.20399 (v2), https://arxiv.org/abs/2601.20399. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20399.Defs

import PaperLib.Probability.Concentration.BoundedMomentsMGF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Sub-Gaussian Minibatch Concentration (`lem:norm-to-mgf`, `lem:mgf-to-norm`, `prop:minibatch`)

Formalization of the norm-sub-Gaussian to directional MGF equivalence, volumetric `(1/2)`-net
covering bound, and independent minibatch variance-reduction bounds from Section 3 and Appendix A
(`app:rsgd-hp`) of `arXiv:2601.20399v2` under standard Lean axioms.

## Main declarations

- `exists_half_net_card_le`: volumetric `(1/2)`-net bound `N.card ≤ 5 ^ d` on the Euclidean unit
  closed ball in `EuclideanSpace ℝ (Fin d)`.
- `lem_norm_to_mgf` (`lem:norm-to-mgf`): norm-sub-Gaussianity implies directional sub-Gaussian MGF.
- `lem_mgf_to_norm` (`lem:mgf-to-norm`): directional MGF bound implies norm-sub-Gaussianity with
  exponential prefactor `5 ^ d` and scale `24 * √e * σ'`.
- `prop_minibatch` (`prop:minibatch`): averaging `n` independent zero-mean `σ`-norm-sub-Gaussian
  vectors scales the parameter by `alphaConst / √n` up to `5 ^ d`.
- `lem_subgauss_minibatch` (`lem:subgauss_minibatch`): specialization of `prop_minibatch` to i.i.d.
  stochastic gradient samples satisfying `IsUnbiasedGrad` and `HasSubgaussianGrad`.

## Source correspondence

- `arxiv.tex:459-479` (`lem:subgauss_minibatch`)
- `arxiv.tex:1064-1136` (`lem:norm-to-mgf`)
- `arxiv.tex:1140-1351` (`lem:mgf-to-norm`)
- `arxiv.tex:1354-1409` (`prop:minibatch`)
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2601_20399

/-! ### 1. Volumetric `(1/2)`-Net Bound on the Unit Closed Ball -/

private lemma finset_separated_half_card_le {d : ℕ} (hd : 1 ≤ d)
    (T : Finset (EuclideanSpace ℝ (Fin d)))
    (hT_sub : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 1)
    (hT_sep : Metric.IsSeparated (ENNReal.ofReal (1 / 2 : ℝ))
      (T : Set (EuclideanSpace ℝ (Fin d)))) :
    T.card ≤ 5 ^ d := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hsub : ∀ z ∈ T, Metric.ball z (1 / 4 : ℝ) ⊆ Metric.closedBall (0 : _) (5 / 4 : ℝ) := by
    intro z hz w hw
    rw [Metric.mem_closedBall]
    have hzd : dist z 0 ≤ 1 := Metric.mem_closedBall.mp (hT_sub hz)
    have hwd : dist w z < 1 / 4 := Metric.mem_ball.mp hw
    linarith [dist_triangle w z 0]
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun z ↦ Metric.ball z (1 / 4 : ℝ)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro w hwx hwy
    have hsep := hT_sep hx hy hxy
    have hhalf : (1 / 2 : ℝ) < dist x y := by
      dsimp only at hsep
      rw [edist_dist] at hsep
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mp hsep
    have hxw : dist x w < 1 / 4 := by rw [dist_comm]; exact Metric.mem_ball.mp hwx
    have hwy' : dist w y < 1 / 4 := Metric.mem_ball.mp hwy
    linarith [dist_triangle x w y]
  have hvol_le : ∑ z ∈ T, volume (Metric.ball z (1 / 4 : ℝ)) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (5 / 4 : ℝ)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono (Set.iUnion₂_subset hsub)
  let c : ℝ≥0∞ :=
    ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
  have hc_pos_real : 0 < Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos_real).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol_ball (z : EuclideanSpace ℝ (Fin d)) :
      volume (Metric.ball z (1 / 4 : ℝ)) = ENNReal.ofReal (1 / 4 : ℝ) ^ d * c := by
    simpa [c, Fintype.card_fin] using EuclideanSpace.volume_ball (Fin d) z (1 / 4 : ℝ)
  have hvol_closed :
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (5 / 4 : ℝ)) =
        ENNReal.ofReal (5 / 4 : ℝ) ^ d * c := by
    simpa [c, Fintype.card_fin] using
      EuclideanSpace.volume_closedBall (Fin d) (0 : EuclideanSpace ℝ (Fin d)) (5 / 4 : ℝ)
  rw [Finset.sum_congr rfl fun z _ ↦ hvol_ball z, Finset.sum_const, nsmul_eq_mul, hvol_closed]
    at hvol_le
  have h54 : ENNReal.ofReal (5 / 4 : ℝ) = (5 : ℝ≥0∞) * ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = (5 : ℝ) * (1 / 4 : ℝ) by norm_num,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
    simp
  rw [h54, mul_pow, mul_assoc] at hvol_le
  let a : ℝ≥0∞ := ENNReal.ofReal (1 / 4 : ℝ) ^ d * c
  have hq0 : ENNReal.ofReal (1 / 4 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hq_top : ENNReal.ofReal (1 / 4 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha0 : a ≠ 0 := mul_ne_zero (pow_ne_zero d hq0) hc0
  have ha_top : a ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hq_top) hc_top
  have hmul := mul_le_mul_left hvol_le a⁻¹
  change (T.card : ℝ≥0∞) * a * a⁻¹ ≤ (5 : ℝ≥0∞) ^ d * a * a⁻¹ at hmul
  rw [mul_assoc (T.card : ℝ≥0∞) a a⁻¹, mul_assoc ((5 : ℝ≥0∞) ^ d) a a⁻¹,
    ENNReal.mul_inv_cancel ha0 ha_top, mul_one, mul_one] at hmul
  exact_mod_cast hmul

/-- Volumetric `(1/2)`-net bound: for every dimension `d : ℕ`, there exists a finite `(1/2)`-net
`N` of the Euclidean unit closed ball in `EuclideanSpace ℝ (Fin d)` of cardinality at most
`5 ^ d`. -/
theorem exists_half_net_card_le (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      N.card ≤ 5 ^ d ∧
      (∀ z ∈ N, ‖z‖ ≤ 1) ∧
      (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 → ∃ z ∈ N, ‖v - z‖ ≤ 1 / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨{0}, by simp, fun z hz ↦ by simp at hz; simp [hz], fun v _ ↦ ?_⟩
    refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 i
    simp [hv0]
  · let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
    let ε : ℝ≥0 := Real.toNNReal (1 / 2 : ℝ)
    have hε_eq : (ε : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := rfl
    have hsep_encard : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        S ⊆ B₁ → Metric.IsSeparated (ε : ℝ≥0∞) S → S.encard ≤ (5 ^ d : ℕ) := by
      intro S hS_sub hS_sep
      by_cases hfin : S.Finite
      · rw [hfin.encard_eq_coe_toFinset_card]
        refine Nat.cast_le.mpr (finset_separated_half_card_le hd hfin.toFinset ?_ ?_)
        · intro x hx
          exact hS_sub (hfin.mem_toFinset.mp hx)
        · rw [← hε_eq]
          exact hS_sep.subset (fun x hx ↦ hfin.mem_toFinset.mp hx)
      · exfalso
        obtain ⟨T, hTS, hTcard⟩ := (Set.not_finite.mp hfin).exists_subset_card_eq (5 ^ d + 1)
        have hle := finset_separated_half_card_le hd T (hTS.trans hS_sub)
          (hε_eq ▸ hS_sep.subset hTS)
        omega
    have hpack_le : Metric.packingNumber ε B₁ ≤ (5 ^ d : ℕ) := by
      simp only [Metric.packingNumber, iSup_le_iff]
      intro S hS_sub hS_sep
      exact hsep_encard S hS_sub hS_sep
    have hpack_ne_top : Metric.packingNumber ε B₁ ≠ ⊤ :=
      (hpack_le.trans_lt (ENat.natCast_lt_top (5 ^ d))).ne
    let M : Set (EuclideanSpace ℝ (Fin d)) := Metric.maximalSeparatedSet ε B₁
    have hM_encard : M.encard ≤ (5 ^ d : ℕ) :=
      (Metric.encard_maximalSeparatedSet hpack_ne_top).trans_le hpack_le
    have hM_fin : M.Finite := Set.encard_lt_top_iff.mp (hM_encard.trans_lt (ENat.natCast_lt_top _))
    let N : Finset (EuclideanSpace ℝ (Fin d)) := hM_fin.toFinset
    refine ⟨N, ?_, ?_, ?_⟩
    · rw [hM_fin.encard_eq_coe_toFinset_card] at hM_encard
      exact Nat.cast_le.mp hM_encard
    · intro z hz
      have hzB : z ∈ B₁ := Metric.maximalSeparatedSet_subset (hM_fin.mem_toFinset.mp hz)
      simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hzB
    · intro v hv
      have hvB : v ∈ B₁ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hv
      obtain ⟨z, hzM, hdist⟩ := Metric.isCover_maximalSeparatedSet hpack_ne_top hvB
      refine ⟨z, hM_fin.mem_toFinset.mpr hzM, ?_⟩
      change edist v z ≤ (ε : ℝ≥0∞) at hdist
      rw [edist_dist, dist_eq_norm, hε_eq] at hdist
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hdist

/-! ### 2. Norm-Sub-Gaussian to Directional MGF (`lem:norm-to-mgf`) -/

private lemma exp_le_one_add_add_sq_mul_exp_abs (t : ℝ) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 * Real.exp |t| := by
  have hsum_t : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hsum_abs : HasSum (fun n : ℕ ↦ |t| ^ n / (n.factorial : ℝ)) (Real.exp |t|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp |t|
  have hsplit := hsum_t.summable.sum_add_tsum_nat_add 2
  rw [hsum_t.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one] at hsplit
  have hterm : ∀ n : ℕ, t ^ (n + 2) / ((n + 2).factorial : ℝ) ≤
      (t ^ 2 / 2) * (|t| ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hnum : t ^ (n + 2) ≤ t ^ 2 * |t| ^ n := by
      calc t ^ (n + 2) ≤ |t ^ (n + 2)| := le_abs_self _
        _ = |t| ^ (n + 2) := abs_pow t (n + 2)
        _ = |t| ^ 2 * |t| ^ n := by rw [pow_add, mul_comm]
        _ = t ^ 2 * |t| ^ n := by rw [sq_abs]
    have hden : 2 * (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
      have h1 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 hfac_pos.le
    calc t ^ (n + 2) / ((n + 2).factorial : ℝ)
        ≤ (t ^ 2 * |t| ^ n) / (2 * (n.factorial : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (t ^ 2 / 2) * (|t| ^ n / (n.factorial : ℝ)) := by ring
  have hs1 : Summable (fun n : ℕ ↦ t ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr hsum_t.summable
  have hs2 : Summable (fun n : ℕ ↦ (t ^ 2 / 2) * (|t| ^ n / (n.factorial : ℝ))) :=
    hsum_abs.summable.mul_left (t ^ 2 / 2)
  have htsum_le := hs1.tsum_le_tsum hterm hs2
  rw [tsum_mul_left, hsum_abs.tsum_eq] at htsum_le
  linarith

private lemma two_mul_le_exp_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 2 * y ≤ Real.exp y := by
  calc 2 * y ≤ Real.exp 1 * y := mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le hy
    _ ≤ Real.exp 1 * Real.exp (y - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y - 1)]) (Real.exp_pos 1).le
    _ = Real.exp y := by rw [← Real.exp_add, add_sub_cancel]

/-- **Lemma `lem:norm-to-mgf`** (`arxiv.tex:1064-1136`): a zero-mean `σ`-norm-sub-Gaussian
random vector `X` in `EuclideanSpace ℝ (Fin d)` satisfies the directional exponential moment bound
`∫ exp ⟪u, X⟫ ≤ exp ((e + 1) / 2 * ‖u‖ ^ 2 * σ ^ 2)` for every `u`. -/
theorem lem_norm_to_mgf {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hXm : AEStronglyMeasurable X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hnsg : IsNormSubgaussian X σ P) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ Real.exp ⟪u, X ω⟫_ℝ) P ∧
      ∫ ω, Real.exp ⟪u, X ω⟫_ℝ ∂P ≤ Real.exp ((Real.exp 1 + 1) / 2 * ‖u‖ ^ 2 * σ ^ 2) := by
  have hnsg' := hnsg.to_hasNormSubgaussian
  have hσ : 0 < σ := hnsg.pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hX_int : Integrable X P := hnsg'.integrable hXm
  have hinner_int : Integrable (fun ω ↦ ⟪u, X ω⟫_ℝ) P := (innerSL ℝ u).integrable_comp hX_int
  have hinner_mean : ∫ ω, ⟪u, X ω⟫_ℝ ∂P = 0 := by
    rw [integral_inner hX_int u, hmean, inner_zero_right]
  let C : ℝ := ‖u‖ ^ 2 * σ ^ 2 / 2 * Real.exp (σ ^ 2 * ‖u‖ ^ 2 / 2)
  have hC_nn : 0 ≤ C := by positivity
  let g : Ω → ℝ := fun ω ↦ 1 + ⟪u, X ω⟫_ℝ + C * Real.exp (‖X ω‖ ^ 2 / σ ^ 2)
  have hg_int : Integrable g P :=
    ((integrable_const (1 : ℝ)).add hinner_int).add (hnsg'.integrable_exp.const_mul C)
  have hexp_le : ∀ ω, Real.exp ⟪u, X ω⟫_ℝ ≤ g ω := fun ω ↦ by
    have h1 := exp_le_one_add_add_sq_mul_exp_abs ⟪u, X ω⟫_ℝ
    have hcs : |⟪u, X ω⟫_ℝ| ≤ ‖u‖ * ‖X ω‖ := abs_real_inner_le_norm u (X ω)
    have hsq : ⟪u, X ω⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖X ω‖ ^ 2 := by
      calc ⟪u, X ω⟫_ℝ ^ 2 = |⟪u, X ω⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖u‖ * ‖X ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖u‖ ^ 2 * ‖X ω‖ ^ 2 := mul_pow _ _ 2
    have hyoung : ‖u‖ * ‖X ω‖ ≤ σ ^ 2 * ‖u‖ ^ 2 / 2 + ‖X ω‖ ^ 2 / (2 * σ ^ 2) := by
      have h0 : 0 ≤ (σ * ‖u‖ - ‖X ω‖ / σ) ^ 2 / 2 := by positivity
      have hσne : σ ≠ 0 := hσ.ne'
      have hexp : (σ * ‖u‖ - ‖X ω‖ / σ) ^ 2 / 2 =
          σ ^ 2 * ‖u‖ ^ 2 / 2 + ‖X ω‖ ^ 2 / (2 * σ ^ 2) - ‖u‖ * ‖X ω‖ := by
        field_simp
        ring
      linarith
    have hexp_abs : Real.exp |⟪u, X ω⟫_ℝ| ≤
        Real.exp (σ ^ 2 * ‖u‖ ^ 2 / 2) * Real.exp (‖X ω‖ ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (hcs.trans hyoung)
    have hquad : ‖X ω‖ ^ 2 / σ ^ 2 ≤ Real.exp (‖X ω‖ ^ 2 / (2 * σ ^ 2)) := by
      have hy := two_mul_le_exp_of_nonneg
        (by positivity : 0 ≤ ‖X ω‖ ^ 2 / (2 * σ ^ 2))
      have heq : 2 * (‖X ω‖ ^ 2 / (2 * σ ^ 2)) = ‖X ω‖ ^ 2 / σ ^ 2 := by ring
      linarith
    have h2 : ⟪u, X ω⟫_ℝ ^ 2 / 2 * Real.exp |⟪u, X ω⟫_ℝ| ≤
        C * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
      calc ⟪u, X ω⟫_ℝ ^ 2 / 2 * Real.exp |⟪u, X ω⟫_ℝ|
          ≤ (‖u‖ ^ 2 * ‖X ω‖ ^ 2 / 2) *
              (Real.exp (σ ^ 2 * ‖u‖ ^ 2 / 2) * Real.exp (‖X ω‖ ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul (div_le_div_of_nonneg_right hsq zero_le_two) hexp_abs
              (Real.exp_pos _).le (by positivity)
        _ = C * ((‖X ω‖ ^ 2 / σ ^ 2) * Real.exp (‖X ω‖ ^ 2 / (2 * σ ^ 2))) := by
            dsimp only [C]
            field_simp [hσ2.ne']
        _ ≤ C * (Real.exp (‖X ω‖ ^ 2 / (2 * σ ^ 2)) *
              Real.exp (‖X ω‖ ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le) hC_nn
        _ = C * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
            rw [← Real.exp_add, show ‖X ω‖ ^ 2 / (2 * σ ^ 2) + ‖X ω‖ ^ 2 / (2 * σ ^ 2) =
              ‖X ω‖ ^ 2 / σ ^ 2 by ring]
    dsimp only [g]
    linarith
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp ⟪u, X ω⟫_ℝ) P :=
    (Real.continuous_exp.comp (innerSL ℝ u).continuous).comp_aestronglyMeasurable hXm
  have hint : Integrable (fun ω ↦ Real.exp ⟪u, X ω⟫_ℝ) P := by
    refine hg_int.mono' hmeas (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hexp_le ω
  refine ⟨hint, ?_⟩
  have hint_g_eq : ∫ ω, g ω ∂P = 1 + C * ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P := by
    have h1 := integral_add ((integrable_const (1 : ℝ)).add hinner_int)
      (hnsg'.integrable_exp.const_mul C)
    have h2 := integral_add (integrable_const (1 : ℝ)) hinner_int
    simp only [g, Pi.add_apply] at h1 ⊢
    rw [h1, h2, integral_const, probReal_univ, smul_eq_mul, mul_one, hinner_mean, add_zero,
      integral_const_mul]
  have hbound : ∫ ω, Real.exp ⟪u, X ω⟫_ℝ ∂P ≤ 1 + C * Real.exp 1 := by
    calc ∫ ω, Real.exp ⟪u, X ω⟫_ℝ ∂P
        ≤ ∫ ω, g ω ∂P := integral_mono hint hg_int hexp_le
      _ = 1 + C * ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P := hint_g_eq
      _ ≤ 1 + C * Real.exp 1 := by
          gcongr
          exact hnsg'.integral_exp_le
  let a : ℝ := Real.exp 1 / 2 * ‖u‖ ^ 2 * σ ^ 2
  let b : ℝ := Real.exp (σ ^ 2 * ‖u‖ ^ 2 / 2)
  have hb1 : 1 ≤ b := Real.one_le_exp (by positivity)
  have ha_nn : 0 ≤ a := by positivity
  have hCab : C * Real.exp 1 = a * b := by
    dsimp only [C, a, b]
    ring
  calc ∫ ω, Real.exp ⟪u, X ω⟫_ℝ ∂P
      ≤ 1 + a * b := by rw [← hCab]; exact hbound
    _ ≤ b * (1 + a) := by nlinarith [hb1, ha_nn]
    _ ≤ b * Real.exp a := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp a])
        (Real.exp_pos _).le
    _ = Real.exp ((Real.exp 1 + 1) / 2 * ‖u‖ ^ 2 * σ ^ 2) := by
        dsimp only [a, b]
        rw [← Real.exp_add]
        congr 1
        ring

/-! ### 3. Directional MGF to Norm-Sub-Gaussian (`lem:mgf-to-norm`) -/

private lemma integral_inner_sq_pow_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} {σ' : ℝ} (hσ' : 0 < σ')
    (hmgf : ∀ u : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω ↦ Real.exp ⟪u, X ω⟫_ℝ) P ∧
      ∫ ω, Real.exp ⟪u, X ω⟫_ℝ ∂P ≤ Real.exp (‖u‖ ^ 2 * σ' ^ 2))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun ω ↦ (⟪u, X ω⟫_ℝ ^ 2) ^ m) P ∧
      ∫ ω, (⟪u, X ω⟫_ℝ ^ 2) ^ m ∂P ≤ 2 * (m.factorial : ℝ) * (4 * σ' ^ 2) ^ m := by
  let Z : Ω → ℝ := fun ω ↦ ⟪u, X ω⟫_ℝ
  let σ_bd : ℝ := 2 * Real.sqrt 2 * ‖u‖ * σ'
  have hσ_bd_nn : 0 ≤ σ_bd := by positivity
  have hσ_bd_sq : σ_bd ^ 2 = 8 * ‖u‖ ^ 2 * σ' ^ 2 := by
    dsimp only [σ_bd]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hZ : ProbabilityTheory.HasSubgaussianMGF Z (Real.toNNReal (σ_bd ^ 2 / 4)) P := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have heq : (fun ω ↦ Real.exp (t * Z ω)) = fun ω ↦ Real.exp ⟪t • u, X ω⟫_ℝ := by
        ext ω
        simp [Z, inner_smul_left]
      rw [heq]
      exact (hmgf (t • u)).1
    · change ∫ ω, Real.exp (t * Z ω) ∂P ≤
        Real.exp ((Real.toNNReal (σ_bd ^ 2 / 4) : ℝ) * t ^ 2 / 2)
      have heq : (fun ω ↦ Real.exp (t * Z ω)) = fun ω ↦ Real.exp ⟪t • u, X ω⟫_ℝ := by
        ext ω
        simp [Z, inner_smul_left]
      rw [heq, Real.coe_toNNReal _ (by positivity), hσ_bd_sq]
      refine (hmgf (t • u)).2.trans_eq ?_
      congr 1
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  have hp_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hrpow := hZ.integrable_abs_rpow_and_integral_le hσ_bd_nn hp_pos
  have heq_pow : (fun ω ↦ (Z ω ^ 2) ^ m) = fun ω ↦ |Z ω| ^ (2 * (m : ℝ)) := by
    ext ω
    rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, sq_abs]
  rw [← heq_pow] at hrpow
  refine ⟨hrpow.1, hrpow.2.trans ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hgam : Real.Gamma (2 * ((k + 1 : ℕ) : ℝ) / 2) = (k.factorial : ℝ) := by
    rw [show 2 * ((k + 1 : ℕ) : ℝ) / 2 = ((k : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have h2pow : (2 : ℝ) ^ (-(2 * ((k + 1 : ℕ) : ℝ)) / 2) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
    rw [show -(2 * ((k + 1 : ℕ) : ℝ)) / 2 = -((k + 1 : ℕ) : ℝ) by ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have hσpow : σ_bd ^ (2 * ((k + 1 : ℕ) : ℝ)) = (σ_bd ^ 2) ^ (k + 1) := by
    rw [show 2 * ((k + 1 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
  rw [hgam, h2pow, hσpow, hσ_bd_sq]
  have hsimpl : ((2 : ℝ) ^ (k + 1))⁻¹ * (2 * ((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ) *
      (8 * ‖u‖ ^ 2 * σ' ^ 2) ^ (k + 1) =
      2 * (((k + 1).factorial : ℕ) : ℝ) * (4 * ‖u‖ ^ 2 * σ' ^ 2) ^ (k + 1) := by
    have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul,
      show 8 * ‖u‖ ^ 2 * σ' ^ 2 = 2 * (4 * ‖u‖ ^ 2 * σ' ^ 2) by ring, mul_pow]
    field_simp
  rw [hsimpl]
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by
    simpa [one_pow] using pow_le_pow_left₀ (norm_nonneg u) hu 2
  have hu4 : 4 * ‖u‖ ^ 2 * σ' ^ 2 ≤ 4 * σ' ^ 2 := by nlinarith [hu2, sq_nonneg σ']
  gcongr

private lemma integrable_and_integral_exp_inner_sq_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : AEStronglyMeasurable X P) {σ' : ℝ} (hσ' : 0 < σ')
    (hmgf : ∀ u : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω ↦ Real.exp ⟪u, X ω⟫_ℝ) P ∧
      ∫ ω, Real.exp ⟪u, X ω⟫_ℝ ∂P ≤ Real.exp (‖u‖ ^ 2 * σ' ^ 2))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1)
    {lam : ℝ} (hlam : |lam| ≤ 1 / (12 * Real.sqrt (Real.exp 1) * σ')) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * ⟪u, X ω⟫_ℝ ^ 2)) P ∧
      ∫ ω, Real.exp (lam ^ 2 * ⟪u, X ω⟫_ℝ ^ 2) ∂P ≤
        Real.exp (lam ^ 2 * (12 * Real.sqrt (Real.exp 1) * σ') ^ 2) := by
  let Z : Ω → ℝ := fun ω ↦ ⟪u, X ω⟫_ℝ
  have hZ_meas : AEStronglyMeasurable Z P := (innerSL ℝ u).continuous.comp_aestronglyMeasurable hXm
  let f : ℕ → Ω → ℝ := fun m ω ↦ (lam ^ 2 * Z ω ^ 2) ^ m / (m.factorial : ℝ)
  have hf_nn : ∀ m ω, 0 ≤ f m ω := fun m ω ↦ by positivity
  have htsum_eq : ∀ ω, ENNReal.ofReal (Real.exp (lam ^ 2 * Z ω ^ 2)) =
      ∑' m : ℕ, ENNReal.ofReal (f m ω) := fun ω ↦ by
    have hs : HasSum (fun m : ℕ ↦ f m ω) (Real.exp (lam ^ 2 * Z ω ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (lam ^ 2 * Z ω ^ 2)
    rw [← hs.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hf_nn m ω) hs.summable
  have hf_meas : ∀ m : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal (f m ω)) P := fun m ↦ by
    have hcont : Continuous fun z : ℝ ↦
        ENNReal.ofReal ((lam ^ 2 * z ^ 2) ^ m / (m.factorial : ℝ)) :=
      ENNReal.continuous_ofReal.comp
        (((continuous_const.mul (continuous_id.pow 2)).pow m).div_const _)
    exact hcont.measurable.comp_aemeasurable hZ_meas.aemeasurable
  let x : ℝ := 4 * lam ^ 2 * σ' ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / (36 * Real.exp 1) := by
    have hlam_sq : lam ^ 2 ≤ (1 / (12 * Real.sqrt (Real.exp 1) * σ')) ^ 2 := by
      rw [← sq_abs lam]
      exact pow_le_pow_left₀ (abs_nonneg lam) hlam 2
    have he1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    calc x = 4 * lam ^ 2 * σ' ^ 2 := rfl
      _ ≤ 4 * (1 / (12 * Real.sqrt (Real.exp 1) * σ')) ^ 2 * σ' ^ 2 := by gcongr
      _ = 1 / (36 * Real.exp 1) := by
          have hsq : Real.sqrt (Real.exp 1) ^ 2 = Real.exp 1 := Real.sq_sqrt he1.le
          field_simp [hσ'.ne']
          rw [hsq]
          ring
  have hx_half : x ≤ 1 / 2 := by
    have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have h72 : (2 : ℝ) ≤ 36 * Real.exp 1 := by linarith
    exact hx_le.trans (one_div_le_one_div_of_le zero_lt_two h72)
  have hx_lt_one : x < 1 := hx_half.trans_lt (by norm_num)
  let b : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 2 * x ^ m
  have hb_term : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (f m ω) ∂P ≤ ENNReal.ofReal (b m) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [f, b, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte,
        ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one, le_refl]
    · have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
      have hpow := integral_inner_sq_pow_le hσ' hmgf hu hm
      have hf_eq : f m = fun ω ↦ (lam ^ (2 * m) / (m.factorial : ℝ)) * (Z ω ^ 2) ^ m := by
        ext ω
        simp only [f, mul_pow, ← pow_mul]
        ring
      have hf_int : Integrable (f m) P := by
        rw [hf_eq]
        exact hpow.1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all P (hf_nn m))]
      apply ENNReal.ofReal_le_ofReal
      simp only [b, hm_ne, ↓reduceIte]
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hcoeff_nn : 0 ≤ lam ^ (2 * m) / (m.factorial : ℝ) := by
        rw [pow_mul]
        positivity
      calc ∫ ω, f m ω ∂P
          = (lam ^ (2 * m) / (m.factorial : ℝ)) * ∫ ω, (Z ω ^ 2) ^ m ∂P := by
            rw [hf_eq, integral_const_mul]
        _ ≤ (lam ^ (2 * m) / (m.factorial : ℝ)) * (2 * (m.factorial : ℝ) * (4 * σ' ^ 2) ^ m) :=
            mul_le_mul_of_nonneg_left hpow.2 hcoeff_nn
        _ = 2 * x ^ m := by
            dsimp only [x]
            rw [mul_pow, mul_pow, pow_mul, mul_pow (4 : ℝ) (lam ^ 2), mul_comm (4 ^ m) _]
            field_simp [hfac_pos.ne']
  have hb_shift_sum : HasSum (fun k : ℕ ↦ b (k + 1)) (2 * x * (1 - x)⁻¹) := by
    have hg := (hasSum_geometric_of_lt_one hx_nn hx_lt_one).mul_left (2 * x)
    refine hg.congr_fun fun k ↦ ?_
    simp [b, pow_succ, mul_assoc, mul_comm]
  have hb_sum : Summable b := (summable_nat_add_iff 1).mp hb_shift_sum.summable
  have hb_tsum_le :
      ∑' m : ℕ, b m ≤ Real.exp (lam ^ 2 * (12 * Real.sqrt (Real.exp 1) * σ') ^ 2) := by
    rw [hb_sum.tsum_eq_zero_add, hb_shift_sum.tsum_eq]
    simp only [b, ↓reduceIte]
    have h1x : 1 / 2 ≤ 1 - x := by linarith
    have hdiv : 2 * x * (1 - x)⁻¹ ≤ 4 * x := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 1 - x)]
      nlinarith [hx_nn, h1x]
    have hexp_arg : 4 * x ≤ lam ^ 2 * (12 * Real.sqrt (Real.exp 1) * σ') ^ 2 := by
      have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have h4_36 : (4 : ℝ) ≤ 36 * Real.exp 1 := by linarith [Real.exp_one_gt_two]
      have hsq : Real.sqrt (Real.exp 1) ^ 2 = Real.exp 1 := Real.sq_sqrt he1
      have hcalc : lam ^ 2 * (12 * Real.sqrt (Real.exp 1) * σ') ^ 2 = 36 * Real.exp 1 * x := by
        dsimp only [x]
        rw [mul_pow, mul_pow, hsq]
        ring
      rw [hcalc]
      exact mul_le_mul_of_nonneg_right h4_36 hx_nn
    calc 1 + 2 * x * (1 - x)⁻¹
        ≤ 1 + 4 * x := by linarith
      _ ≤ Real.exp (4 * x) := by linarith [Real.add_one_le_exp (4 * x)]
      _ ≤ Real.exp (lam ^ 2 * (12 * Real.sqrt (Real.exp 1) * σ') ^ 2) :=
          Real.exp_le_exp.mpr hexp_arg
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam ^ 2 * Z ω ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * (12 * Real.sqrt (Real.exp 1) * σ') ^ 2)) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam ^ 2 * Z ω ^ 2)) ∂P
        = ∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (f m ω) ∂P := lintegral_congr htsum_eq
      _ = ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (f m ω) ∂P := lintegral_tsum hf_meas
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (b m) := tsum_le_tsum hb_term
      _ = ENNReal.ofReal (∑' m : ℕ, b m) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ by dsimp only [b]; split_ifs <;> positivity) hb_sum).symm
      _ ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * (12 * Real.sqrt (Real.exp 1) * σ') ^ 2)) :=
          ENNReal.ofReal_le_ofReal hb_tsum_le
  have hmeas_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ 2 * Z ω ^ 2)) P :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2))).comp_aestronglyMeasurable hZ_meas
  have hfin : ∫⁻ ω, ‖Real.exp (lam ^ 2 * Z ω ^ 2)‖ₑ ∂P < ⊤ := by
    have heq : (fun ω ↦ ‖Real.exp (lam ^ 2 * Z ω ^ 2)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Real.exp (lam ^ 2 * Z ω ^ 2)) := by
      ext ω
      exact Real.eNorm_eq_ofReal (Real.exp_pos _).le
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas_exp, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ (Real.exp_pos _).le) hmeas_exp]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hlint_le

/-- **Lemma `lem:mgf-to-norm`** (`arxiv.tex:1140-1351`): if `X` in `EuclideanSpace ℝ (Fin d)`
satisfies the directional MGF bound `∫ exp ⟪u, X⟫ ≤ exp (‖u‖^2 * σ'^2)` for all `u`, then for
all `|lam| ≤ 1 / (24 * √e * σ')`, `exp (lam^2 * ‖X‖^2)` is integrable with expectation at most
`5^d * exp (lam^2 * (24 * √e * σ')^2)`. -/
theorem lem_mgf_to_norm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : AEStronglyMeasurable X P) {σ' : ℝ} (hσ' : 0 < σ')
    (hmgf : ∀ u : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω ↦ Real.exp ⟪u, X ω⟫_ℝ) P ∧
      ∫ ω, Real.exp ⟪u, X ω⟫_ℝ ∂P ≤ Real.exp (‖u‖ ^ 2 * σ' ^ 2))
    {lam : ℝ} (hlam : |lam| ≤ 1 / (24 * Real.sqrt (Real.exp 1) * σ')) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P ∧
      ∫ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ∂P ≤
        (5 : ℝ) ^ d * Real.exp (lam ^ 2 * (24 * Real.sqrt (Real.exp 1) * σ') ^ 2) := by
  obtain ⟨N, hN_card, hN_norm, hN_cover⟩ := exists_half_net_card_le d
  have h2lam : |2 * lam| ≤ 1 / (12 * Real.sqrt (Real.exp 1) * σ') := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |lam| ≤ 2 * (1 / (24 * Real.sqrt (Real.exp 1) * σ')) :=
          mul_le_mul_of_nonneg_left hlam zero_le_two
      _ = 1 / (12 * Real.sqrt (Real.exp 1) * σ') := by ring
  have hnet_bd : ∀ z ∈ N,
      Integrable (fun ω ↦ Real.exp ((2 * lam) ^ 2 * ⟪z, X ω⟫_ℝ ^ 2)) P ∧
      ∫ ω, Real.exp ((2 * lam) ^ 2 * ⟪z, X ω⟫_ℝ ^ 2) ∂P ≤
        Real.exp (lam ^ 2 * (24 * Real.sqrt (Real.exp 1) * σ') ^ 2) := fun z hz ↦ by
    have hres := integrable_and_integral_exp_inner_sq_le hXm hσ' hmgf (hN_norm z hz) h2lam
    refine ⟨hres.1, hres.2.trans_eq ?_⟩
    congr 1
    ring
  have hnorm_pt : ∀ y : EuclideanSpace ℝ (Fin d), ∃ z ∈ N, ‖y‖ ^ 2 ≤ 4 * ⟪z, y⟫_ℝ ^ 2 := by
    intro y
    by_cases hy : y = 0
    · obtain ⟨z, hz, _⟩ := hN_cover 0 (by simp)
      exact ⟨z, hz, by simp [hy]⟩
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let v : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
      have hv_norm : ‖v‖ ≤ 1 := by
        simp [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
      obtain ⟨z, hz, hdiff⟩ := hN_cover v hv_norm
      have hvy : ⟪v, y⟫_ℝ = ‖y‖ := by
        rw [inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        field_simp [hyn.ne']
      have hcs : ⟪v - z, y⟫_ℝ ≤ 1 / 2 * ‖y‖ :=
        (real_inner_le_norm (v - z) y).trans (mul_le_mul_of_nonneg_right hdiff hyn.le)
      have hzy : ‖y‖ ≤ 2 * ⟪z, y⟫_ℝ := by
        have hsplit : ⟪v, y⟫_ℝ = ⟪v - z, y⟫_ℝ + ⟪z, y⟫_ℝ := by
          rw [inner_sub_left]
          ring
        linarith
      refine ⟨z, hz, ?_⟩
      calc ‖y‖ ^ 2 ≤ (2 * ⟪z, y⟫_ℝ) ^ 2 := pow_le_pow_left₀ hyn.le hzy 2
        _ = 4 * ⟪z, y⟫_ℝ ^ 2 := by ring
  let G : Ω → ℝ := fun ω ↦ ∑ z ∈ N, Real.exp ((2 * lam) ^ 2 * ⟪z, X ω⟫_ℝ ^ 2)
  have hG_int : Integrable G P := integrable_finsetSum N fun z hz ↦ (hnet_bd z hz).1
  have hexp_pt : ∀ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ≤ G ω := fun ω ↦ by
    obtain ⟨z, hz, hsq⟩ := hnorm_pt (X ω)
    calc Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)
        ≤ Real.exp ((2 * lam) ^ 2 * ⟪z, X ω⟫_ℝ ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [show (2 * lam) ^ 2 * ⟪z, X ω⟫_ℝ ^ 2 = lam ^ 2 * (4 * ⟪z, X ω⟫_ℝ ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
      _ ≤ G ω :=
          Finset.single_le_sum
            (f := fun w ↦ Real.exp ((2 * lam) ^ 2 * ⟪w, X ω⟫_ℝ ^ 2))
            (fun w _ ↦ (Real.exp_pos _).le) hz
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).comp_aestronglyMeasurable hXm
  have hint : Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P := by
    refine hG_int.mono' hmeas (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hexp_pt ω
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ∂P
      ≤ ∫ ω, G ω ∂P := integral_mono hint hG_int hexp_pt
    _ = ∑ z ∈ N, ∫ ω, Real.exp ((2 * lam) ^ 2 * ⟪z, X ω⟫_ℝ ^ 2) ∂P :=
        MeasureTheory.integral_finsetSum N fun z hz ↦ (hnet_bd z hz).1
    _ ≤ ∑ _z ∈ N, Real.exp (lam ^ 2 * (24 * Real.sqrt (Real.exp 1) * σ') ^ 2) :=
        Finset.sum_le_sum fun z hz ↦ (hnet_bd z hz).2
    _ = (N.card : ℝ) * Real.exp (lam ^ 2 * (24 * Real.sqrt (Real.exp 1) * σ') ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 : ℝ) ^ d * Real.exp (lam ^ 2 * (24 * Real.sqrt (Real.exp 1) * σ') ^ 2) := by
        have hcard_r : (N.card : ℝ) ≤ (5 : ℝ) ^ d := by exact_mod_cast hN_card
        exact mul_le_mul_of_nonneg_right hcard_r (Real.exp_pos _).le

/-! ### 4. Minibatch Sub-Gaussian Bounds (`prop:minibatch`, `lem:subgauss_minibatch`) -/

/-- **Proposition `prop:minibatch`** (`arxiv.tex:1354-1409`): averaging `n ≥ 1` independent
zero-mean `σ`-norm-sub-Gaussian random vectors reduces the scale by `alphaConst / √n` up to
the `5 ^ d` dimension prefactor. -/
theorem prop_minibatch {d n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, AEStronglyMeasurable (X i) P) (hindep : ProbabilityTheory.iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) {σ : ℝ} (hnsg : ∀ i, IsNormSubgaussian (X i) σ P)
    {lam : ℝ} (hlam : |lam| ≤ 1 / (alphaConst * σ / Real.sqrt (n : ℝ))) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ^ 2)) P ∧
      ∫ ω, Real.exp (lam ^ 2 * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ^ 2) ∂P ≤
        (5 : ℝ) ^ d * Real.exp (lam ^ 2 * (alphaConst * σ / Real.sqrt (n : ℝ)) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ : 0 < σ := (hnsg ⟨0, hn⟩).pos
  let Xbar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω
  have hXbar_meas : AEStronglyMeasurable Xbar P :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hXm i).const_smul ((n : ℝ)⁻¹)
  let σ' : ℝ := Real.sqrt ((Real.exp 1 + 1) / (2 * (n : ℝ))) * σ
  have hσ'_pos : 0 < σ' := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  have hσ_eq : 24 * Real.sqrt (Real.exp 1) * σ' = alphaConst * σ / Real.sqrt (n : ℝ) := by
    have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    rw [alphaConst_def]
    calc 24 * Real.sqrt (Real.exp 1) * (Real.sqrt ((Real.exp 1 + 1) / (2 * (n : ℝ))) * σ)
        = 24 * (Real.sqrt (Real.exp 1) * Real.sqrt ((Real.exp 1 + 1) / (2 * (n : ℝ)))) * σ := by
          ring
      _ = 24 * Real.sqrt (Real.exp 1 * ((Real.exp 1 + 1) / (2 * (n : ℝ)))) * σ := by
          rw [← Real.sqrt_mul he_nn]
      _ = 24 * Real.sqrt ((Real.exp 1 * (Real.exp 1 + 1) / 2) / (n : ℝ)) * σ := by
          rw [show Real.exp 1 * ((Real.exp 1 + 1) / (2 * (n : ℝ))) =
            (Real.exp 1 * (Real.exp 1 + 1) / 2) / (n : ℝ) by ring]
      _ = 24 * (Real.sqrt (Real.exp 1 * (Real.exp 1 + 1) / 2) / Real.sqrt (n : ℝ)) * σ := by
          rw [Real.sqrt_div (by positivity)]
      _ = 24 * Real.sqrt (Real.exp 1 * (Real.exp 1 + 1) / 2) * σ / Real.sqrt (n : ℝ) := by ring
  have hmgf : ∀ u : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω ↦ Real.exp ⟪u, Xbar ω⟫_ℝ) P ∧
      ∫ ω, Real.exp ⟪u, Xbar ω⟫_ℝ ∂P ≤ Real.exp (‖u‖ ^ 2 * σ' ^ 2) := by
    intro u
    let un : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • u
    let f : Fin n → Ω → ℝ := fun i ω ↦ Real.exp ⟪un, X i ω⟫_ℝ
    have hf_bd : ∀ i, Integrable (f i) P ∧
        ∫ ω, f i ω ∂P ≤ Real.exp ((Real.exp 1 + 1) / 2 * ‖un‖ ^ 2 * σ ^ 2) :=
      fun i ↦ lem_norm_to_mgf (hXm i) (hmean i) (hnsg i) un
    have hf_meas : ∀ i, AEStronglyMeasurable (f i) P :=
      fun i ↦ (hf_bd i).1.aestronglyMeasurable
    have hf_indep : ProbabilityTheory.iIndepFun f P := by
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ Real.exp ⟪un, v⟫_ℝ
      have hg : Measurable g := (Real.continuous_exp.comp (innerSL ℝ un).continuous).measurable
      exact hindep.comp (fun _ ↦ g) (fun _ ↦ hg)
    have hprod_eq : (fun ω ↦ Real.exp ⟪u, Xbar ω⟫_ℝ) = fun ω ↦ ∏ i : Fin n, f i ω := by
      ext ω
      have hinner : ⟪u, Xbar ω⟫_ℝ = ∑ i : Fin n, ⟪un, X i ω⟫_ℝ := by
        simp only [Xbar, un, inner_smul_right, inner_smul_left, conj_trivial, inner_sum,
          Finset.mul_sum]
      rw [hinner, Real.exp_sum]
    have hprod_int : ∀ s : Finset (Fin n), Integrable (fun ω ↦ ∏ i ∈ s, f i ω) P := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s his ih =>
          have h_ind : ProbabilityTheory.IndepFun (f i) (fun ω ↦ ∏ j ∈ s, f j ω) P := by
            have h1 := (hf_indep.indepFun_finsetProd_of_notMem₀
              (fun k ↦ (hf_meas k).aemeasurable) his).symm
            have hprod_fn : (∏ j ∈ s, f j) = fun ω ↦ ∏ j ∈ s, f j ω :=
              funext fun ω ↦ Finset.prod_apply ω s f
            rwa [hprod_fn] at h1
          have hmul_eq : (fun ω ↦ ∏ j ∈ insert i s, f j ω) =
              (f i) * (fun ω ↦ ∏ j ∈ s, f j ω) := by
            ext ω
            simp [Finset.prod_insert his]
          rw [hmul_eq]
          exact h_ind.integrable_mul (hf_bd i).1 ih
    refine ⟨hprod_eq ▸ hprod_int Finset.univ, ?_⟩
    rw [hprod_eq, hf_indep.integral_fun_prod_eq_prod_integral hf_meas]
    have hexp_eq :
        (Real.exp ((Real.exp 1 + 1) / 2 * ‖un‖ ^ 2 * σ ^ 2)) ^ n =
          Real.exp (‖u‖ ^ 2 * σ' ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hun_norm : ‖un‖ = (n : ℝ)⁻¹ * ‖u‖ := by
        simp [un, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hsqrt_sq : Real.sqrt ((Real.exp 1 + 1) / (2 * (n : ℝ))) ^ 2 =
          (Real.exp 1 + 1) / (2 * (n : ℝ)) :=
        Real.sq_sqrt (by positivity)
      rw [hun_norm, mul_pow]
      dsimp only [σ']
      rw [mul_pow, hsqrt_sq]
      field_simp [hn_pos.ne']
    calc ∏ i : Fin n, ∫ ω, f i ω ∂P
        ≤ ∏ _i : Fin n, Real.exp ((Real.exp 1 + 1) / 2 * ‖un‖ ^ 2 * σ ^ 2) :=
          Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            fun i _ ↦ (hf_bd i).2
      _ = (Real.exp ((Real.exp 1 + 1) / 2 * ‖un‖ ^ 2 * σ ^ 2)) ^ n := by
          simp [Finset.prod_const]
      _ = Real.exp (‖u‖ ^ 2 * σ' ^ 2) := hexp_eq
  have hlam' : |lam| ≤ 1 / (24 * Real.sqrt (Real.exp 1) * σ') := by
    rwa [hσ_eq]
  have hres := lem_mgf_to_norm hXbar_meas hσ'_pos hmgf hlam'
  simpa only [Xbar, hσ_eq] using hres

/-- **Lemma `lem:subgauss_minibatch`** (`arxiv.tex:459-479`): for an unbiased `σ`-sub-Gaussian
stochastic gradient `gradf` and `BBar ≥ 1` i.i.d. samples `xi`, the centered minibatch estimator
satisfies the norm-sub-Gaussian bound with scale `alphaConst * σ / √BBar` and prefactor `5 ^ d`. -/
theorem lem_subgauss_minibatch {d BBar : ℕ} (hB : 1 ≤ BBar) {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hunb : IsUnbiasedGrad gradf gradF D) (hsub : HasSubgaussianGrad gradf gradF σ D)
    (x : EuclideanSpace ℝ (Fin d))
    {xi : Fin BBar → Ω → Ξ} (hxi_meas : ∀ j, Measurable (xi j))
    (hxi_law : ∀ j, ProbabilityTheory.HasLaw (xi j) D P)
    (hxi_indep : ProbabilityTheory.iIndepFun xi P)
    {lam : ℝ} (hlam : |lam| ≤ 1 / (alphaConst * σ / Real.sqrt (BBar : ℝ))) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 *
      ‖(BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (xi j ω) - gradF x‖ ^ 2)) P ∧
    ∫ ω, Real.exp (lam ^ 2 *
      ‖(BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (xi j ω) - gradF x‖ ^ 2) ∂P ≤
      (5 : ℝ) ^ d * Real.exp (lam ^ 2 * (alphaConst * σ / Real.sqrt (BBar : ℝ)) ^ 2) := by
  let g : Ξ → EuclideanSpace ℝ (Fin d) := fun ξ ↦ gradf x ξ - gradF x
  have hg_meas : AEStronglyMeasurable g D :=
    (hunb.integrable x).aestronglyMeasurable.sub aestronglyMeasurable_const
  let X : Fin BBar → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ g (xi j ω)
  have hXm : ∀ j, AEStronglyMeasurable (X j) P := fun j ↦ by
    have hmap : AEStronglyMeasurable g (P.map (xi j)) := by
      rwa [(hxi_law j).map_eq]
    exact hmap.comp_measurable (hxi_meas j)
  have hindep : ProbabilityTheory.iIndepFun X P :=
    hxi_indep.comp₀ (fun _ ↦ g) (fun j ↦ (hxi_law j).aemeasurable) fun j ↦ by
      rw [(hxi_law j).map_eq]
      exact hg_meas.aemeasurable
  have hmean : ∀ j, ∫ ω, X j ω ∂P = 0 := fun j ↦ by
    change ∫ ω, (g ∘ xi j) ω ∂P = 0
    rw [(hxi_law j).integral_comp hg_meas,
      integral_sub (hunb.integrable x) (integrable_const (gradF x)),
      hunb.integral_eq x, integral_const, probReal_univ, one_smul, sub_self]
  have hnsg : ∀ j, IsNormSubgaussian (X j) σ P := by
    have hg_nsg : IsNormSubgaussian g σ D := hasSubgaussianGrad_iff.mp hsub x
    rw [isNormSubgaussian_iff] at hg_nsg
    intro j
    rw [isNormSubgaussian_iff]
    refine ⟨hg_nsg.1, fun lam' hlam' ↦ ?_⟩
    have hD := hg_nsg.2 lam' hlam'
    let h : Ξ → ℝ := fun ξ ↦ Real.exp (lam' ^ 2 * ‖g ξ‖ ^ 2)
    refine ⟨(hxi_law j).integrable_comp hD.1, ?_⟩
    change ∫ ω, (h ∘ xi j) ω ∂P ≤ Real.exp (lam' ^ 2 * σ ^ 2)
    rw [(hxi_law j).integral_comp hD.1.aestronglyMeasurable]
    exact hD.2
  have hprop := prop_minibatch hB hXm hindep hmean hnsg hlam
  have hBne : (BBar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ∀ ω, (BBar : ℝ)⁻¹ • ∑ j : Fin BBar, X j ω =
      (BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (xi j ω) - gradF x := fun ω ↦ by
    simp only [X, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ BBar (gradF x), smul_smul, inv_mul_cancel₀ hBne, one_smul]
  simpa only [hdiff] using hprop

end Papers.arxiv_2601_20399

end
