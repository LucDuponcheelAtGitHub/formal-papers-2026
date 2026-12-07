module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.ModelSelection
public import Papers.arxiv_2605_09471.Setup

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MetricAssouad
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import PaperLib.Statistics.HighDimensional.SpherePacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Papers.arxiv_2605_09471.FixedMAdaptation
import Papers.arxiv_2605_09471.GrowingMLowerBound
import Papers.arxiv_2605_09471.OracleRate
import Papers.arxiv_2605_09471.OrderedBias

/-!
# General Growing-m Adaptation Lower Bounds, Regime Implications, and Witnesses

Formalizes the main theorems, corollaries, omitted-`m` counterexample, standing-assumption
necessity witnesses, and Gaussian non-vacuity witness of Section 3.2.1
(`JMLR-sections/adapt-temp.tex`, lines 553–746, 792–807) and
Appendix C.2 (`JMLR-supp/supp-sec-3.tex`, lines 346–660) under
standard Lean axioms:

1. **Two-point and Fano lower bounds**:
   `growingM_balanced_two_point_lower_bound`, `growingM_fano_first_term_lower_bound`, and
   `intrinsicCost_unitCubeBiasClass_ge`.
2. **Transfer-regime, equal-sample, and scaling implications**:
   `intrinsicCost_unitCubeBiasClass_transferRegime_ge`,
   `intrinsicCost_unitCubeBiasClass_equalSample_ge`,
   `growingM_implications_regime_bounds`, and `standing_qual_implies_growingM_small_signal`.
3. **Omitted-`m` counterexample, standing-assumption necessity witnesses, and Gaussian witness**:
   `growingM_m_eq_one_counterexample` (omitted `2 ≤ m` hypothesis in Theorem 8),
   `growingM_large_tau_counterexample` and `growingM_fixed_tau_high_dim_counterexample` (necessity
   of the global standing assumption `d * τ ^ 2 / n₀ ≤ 1` from `setup_v3.tex:69`),
   `growingM_implications_boundary_counterexample` (necessity of carrying the standing
   transfer-relevant regime `n₀ ≪ m n` from `adapt-temp.tex:720` into Case (1) of Corollary 13),
   and `growingM_gaussian_witness` at `d = 6, m = 12, n₀ = 4, n_src = 8, τ = 1, Cτ = 1`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

private lemma nat_le_fin_cases {m a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ k : Fin (m + 1), 1 ≤ Fin.cases a (fun _ : Fin m ↦ b) k :=
  Fin.cases ha (fun _ ↦ hb)

private lemma base_one_div_eighty {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) :
    ENNReal.ofReal (1 / 80 : ℝ) ≤
      intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ :=
  one_div_eighty_le_intrinsicCost hd (by omega)
    ((mem_unitCubeBiasClass_iff m 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (nat_le_fin_cases (m := m) hn₀ hn_src) hτ hCτ

private lemma targetMean_pi_gaussian_gm {d m : ℕ}
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) :
    targetMean (Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) = θ 0 := by
  have hmp := measurePreserving_eval (fun k ↦ multivariateGaussian (θ k) (S k)) 0
  have heq : (∫ ω, ω 0 ∂Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) =
      ∫ x, x ∂(Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)).map (Function.eval 0) :=
    (integral_map (μ := Measure.pi fun k ↦ multivariateGaussian (θ k) (S k))
      (φ := Function.eval 0) (f := id)
      (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
  rw [targetMean_def, heq, hmp.map_eq]; exact integral_id_multivariateGaussian

/-! ### 1. Step 2: Balanced Two-Cluster Two-Point Lower Bound -/

section BalancedTwoPoint

private lemma posDef_smul_one_gm {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hdiag : c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ : Fin d ↦ c := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ hc

private lemma inv_smul_one_gm {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma card_filter_lt_half_gm (m : ℕ) :
    (Finset.univ.filter fun k : Fin m ↦ k.val < m / 2).card = m / 2 := by
  refine (Finset.card_bij
      (fun (i : Fin (m / 2)) _ ↦ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.div_le_self m 2)⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ hij ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) hij))
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _,
        Fin.ext rfl⟩)).symm.trans (by simp)

private lemma card_filter_half_le_gm (m : ℕ) :
    (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val).card = m - m / 2 := by
  have hnot : (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val) =
      Finset.univ.filter fun k : Fin m ↦ ¬ (k.val < m / 2) := by ext k; simp [not_lt]
  have hsum : (Finset.univ.filter fun k : Fin m ↦ k.val < m / 2).card +
      (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val).card = m := by
    rw [hnot]; simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun k : Fin m ↦ k.val < m / 2)
  rw [card_filter_lt_half_gm m] at hsum; omega

private lemma oracleRate_balancedCluster_le {d m n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀) (τ : ℝ)
    {h : Fin m → ℝ} (A : Finset (Fin m)) (hA_zero : ∀ k ∈ A, h k = 0)
    (hA_card : m ≤ 3 * A.card) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    oracleRate d m h n_vec τ ≤ 3 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) := by
  intro n_vec
  let S : Finset (Fin (m + 1)) := insert 0 (A.image Fin.succ)
  have hsup : (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) (by simp [padBias_zero])
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self 0 _)] at hk
    rcases Finset.mem_insert.mp hk with rfl | hkA
    · simp [padBias_zero]
    · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hkA; rw [padBias_succ, hA_zero j hjA]
  have hS_sum : ∑ k ∈ S, (n_vec k : ℝ) = (n₀ : ℝ) + (A.card : ℝ) * (n_src : ℝ) := by
    rw [Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq)]
    simp [n_vec, Finset.sum_const, nsmul_eq_mul]
  have hN_pos : 0 < (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by
    have : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀; positivity
  have hm_le_card : (m : ℝ) ≤ 3 * (A.card : ℝ) := by exact_mod_cast hA_card
  have hden_le : ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / 3 ≤ ∑ k ∈ S, (n_vec k : ℝ) := by
    rw [hS_sum]
    linarith [mul_le_mul_of_nonneg_right hm_le_card (Nat.cast_nonneg (α := ℝ) n_src),
      Nat.cast_nonneg (α := ℝ) n₀]
  refine (oracleRate_le d m h n_vec τ
    ((mem_sourceSubsets_iff m S).mpr (Finset.mem_insert_self 0 _))).trans ?_
  rw [oracleRateTerm_def, hsup, zero_pow two_ne_zero, add_zero]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans_eq
    (by field_simp [hN_pos.ne'])

private lemma two_point_cost_branch {d m n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hn_all : ∀ k : Fin (m + 1), 1 ≤ Fin.cases n₀ (fun _ : Fin m ↦ n_src) k)
    {τ Cτ r : ℝ} (hτ : 0 < τ)
    (est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    {h : Fin m → ℝ} (hh : h ∈ unitCubeBiasClass m)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ)
    (hrate : oracleRate d m h (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ ≤
      3 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)))
    (hcost_le : (1 / 128 : ℝ) * (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ))) =
      ((3 / 32 : ℝ) * r ^ 2) / (3 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))))
    (hlow : ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) ≤ transferSqRisk est (targetMean P) P) :
    ENNReal.ofReal ((1 / 128 : ℝ) *
        (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ)))) ≤
      adaptationCost d m (unitCubeBiasClass m)
        (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ est := by
  let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
  have hor_pos := oracleRate_pos hd h hn_all hτ
  have hratio : ENNReal.ofReal ((1 / 128 : ℝ) *
        (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ)))) ≤
      ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) / ENNReal.ofReal (oracleRate d m h n_vec τ) := by
    rw [← ENNReal.ofReal_div_of_pos hor_pos, hcost_le]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hor_pos hrate)
  have hsup := hlow.trans (le_iSup (fun Q : transferClass d m h n_vec τ Cτ ↦
    transferSqRisk est (targetMean Q.1) Q.1) ⟨P, hP⟩)
  exact (hratio.trans (ENNReal.div_le_div_right hsup _)).trans (le_adaptationCost hh)

/-- **Step 2 of Theorem 8 (`supp-sec-3.tex:573-641`)**:
balanced two-cluster two-point lower bound giving
`(1 / 128) * ((n₀ + m * n_src) / (d * n₀)) ≤ intrinsicCost ...` whenever `2 ≤ m` and
`τ ≤ 2 * √n₀`. -/
theorem growingM_balanced_two_point_lower_bound {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hτ_small : τ ≤ 2 * Real.sqrt n₀) :
    ENNReal.ofReal ((1 / 128 : ℝ) *
        (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ)))) ≤
      intrinsicCost d m (unitCubeBiasClass m)
        (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hN_pos : 0 < (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by positivity
  have hn_all := nat_le_fin_cases (m := m) hn₀ hn_src
  let r : ℝ := τ / (2 * Real.sqrt n₀)
  have hr_pos : 0 < r := div_pos hτ (by positivity)
  have hr_le_one : r ≤ 1 := (div_le_one (by positivity)).mpr hτ_small
  let hA : Fin m → ℝ := fun k ↦ if k.val < m / 2 then 0 else r
  let hB : Fin m → ℝ := fun k ↦ if k.val < m / 2 then r else 0
  have hhA_mem : hA ∈ unitCubeBiasClass m := (mem_unitCubeBiasClass_iff m hA).mpr fun k ↦
    by dsimp [hA]; split_ifs <;> constructor <;> linarith
  have hhB_mem : hB ∈ unitCubeBiasClass m := (mem_unitCubeBiasClass_iff m hB).mpr fun k ↦
    by dsimp [hB]; split_ifs <;> constructor <;> linarith
  let v : EuclideanSpace ℝ (Fin d) := r • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hv_norm : ‖v‖ = r := by simp [v, norm_smul, PiLp.norm_single, abs_of_nonneg hr_pos.le]
  let θA : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases v (fun k : Fin m ↦ if k.val < m / 2 then v else 0)
  let θB : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases 0 (fun k : Fin m ↦ if k.val < m / 2 then v else 0)
  have hθA_ball : θA ∈ biasBall d m hA := by
    rw [mem_biasBall_iff]; intro k
    simp only [θA, hA, Fin.cases_succ, Fin.cases_zero]; split_ifs <;> simp [hv_norm]
  have hθB_ball : θB ∈ biasBall d m hB := by
    rw [mem_biasBall_iff]; intro k
    simp only [θB, hB, Fin.cases_succ, Fin.cases_zero, sub_zero]; split_ifs <;> simp [hv_norm]
  let S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (τ ^ 2 / (n_vec k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  let PA := Measure.pi fun k ↦ multivariateGaussian (θA k) (S k)
  let PB := Measure.pi fun k ↦ multivariateGaussian (θB k) (S k)
  have hPA_mem := multivariateGaussian_pi_mem_transferClass hθA_ball hτ hCτ hn_all
  have hPB_mem := multivariateGaussian_pi_mem_transferClass hθB_ball hτ hCτ hn_all
  have hkl : klDiv PA PB ≤ ENNReal.ofReal (1 / 8) := by
    have hS0_pos : (S 0).PosDef := posDef_smul_one_gm (div_pos (sq_pos_of_pos hτ) hn₀_pos)
    rw [klDiv_pi_eq_sum _ _, Fin.sum_univ_succ]
    have hsrc_zero : ∀ k : Fin m, klDiv (multivariateGaussian (θA k.succ) (S k.succ))
        (multivariateGaussian (θB k.succ) (S k.succ)) = 0 := fun k ↦ by
      dsimp only [θA, θB]; simp only [Fin.cases_succ, klDiv_self]
    simp_rw [hsrc_zero, Finset.sum_const_zero, add_zero, θA, θB, Fin.cases_zero]
    rw [klDiv_multivariateGaussian_same_cov v 0 hS0_pos]
    have hS0_inv : (S 0)⁻¹ = ((n₀ : ℝ) / τ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      dsimp only [S, n_vec]; simp only [Fin.cases_zero]
      rw [inv_smul_one_gm (div_pos (sq_pos_of_pos hτ) hn₀_pos).ne', inv_div]
    have hquad : ⟪(0 : EuclideanSpace ℝ (Fin d)) - v, (S 0)⁻¹.toEuclideanLin (0 - v)⟫_ℝ =
        ((n₀ : ℝ) / τ ^ 2) * r ^ 2 := by
      rw [hS0_inv, map_smul, LinearMap.smul_apply,
        show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
        LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, zero_sub,
        norm_neg, hv_norm]
    have hr_sq : r ^ 2 = τ ^ 2 / (4 * (n₀ : ℝ)) := by
      dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt hn₀_pos.le]; ring
    rw [hquad, hr_sq]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); field_simp [hn₀_pos.ne', hτ.ne']; ring
  have hA_rate := oracleRate_balancedCluster_le (d := d) (n_src := n_src) (h := hA) hn₀ τ
    (Finset.univ.filter fun k : Fin m ↦ k.val < m / 2)
    (fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; dsimp only [hA]; split_ifs; rfl)
    (by rw [card_filter_lt_half_gm]; omega)
  have hB_rate := oracleRate_balancedCluster_le (d := d) (n_src := n_src) (h := hB) hn₀ τ
    (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val)
    (fun k hk ↦ by
      have hnot := not_lt.mpr (Finset.mem_filter.mp hk).2
      dsimp only [hB]; split_ifs <;> [exact absurd ‹_› hnot; rfl])
    (by rw [card_filter_half_le_gm]; omega)
  refine le_intrinsicCost fun est hest ↦ ?_
  let QA := PA.map est; let QB := PB.map est
  have _ : IsProbabilityMeasure QA :=
    ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure QB :=
    ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let K : Kernel Bool (EuclideanSpace ℝ (Fin d)) := Kernel.piecewise (s := {true})
    (measurableSet_singleton true) (Kernel.const Bool QA) (Kernel.const Bool QB)
  have hK_true : K true = QA := by simp [K, Kernel.piecewise_apply]
  have hK_false : K false = QB := by simp [K, Kernel.piecewise_apply]
  let ψ : Bool → EuclideanSpace ℝ (Fin d) := fun b ↦ if b then v else 0
  let ℓ : Bool → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun b y ↦ ENNReal.ofReal (‖y - ψ b‖ ^ 2)
  have hsep : IsLossSeparated ℓ (ENNReal.ofReal ((r / 2) ^ 2)) true false :=
    isLossSeparated_of_two_mul_le_dist (ψ := ψ) (Φ := fun u : ℝ≥0 ↦ ENNReal.ofReal ((u : ℝ) ^ 2))
      (δ := ⟨r / 2, by positivity⟩)
      (fun a b hab ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ a.2 hab 2))
      (fun b y ↦ by dsimp only [ℓ]; rw [coe_nndist, dist_eq_norm, norm_sub_rev])
      (by
        simp only [ψ, ↓reduceIte, Bool.false_eq_true, dist_zero_right, hv_norm]
        change 2 * (r / 2) ≤ r; linarith)
  have hmeas_ℓ : Measurable (ℓ true) := by dsimp [ℓ, ψ]; fun_prop
  have hmeas_ℓf : Measurable (ℓ false) := by dsimp [ℓ, ψ]; fun_prop
  have hkl_K : klDiv (K true) (K false) ≤ ENNReal.ofReal (1 / 8) := by
    rw [hK_true, hK_false]; exact (klDiv_map_le PA PB hest).trans hkl
  have hlecam := le_cam_estimatorRisk_add_ge_of_klDiv_le (P := K) (κ := Kernel.id)
    (L := (r / 2) ^ 2) (sq_nonneg _) hsep hmeas_ℓ (by norm_num : (0 : ℝ) ≤ 1 / 8) hkl_K
  have hert : estimatorRisk ℓ K Kernel.id true = transferSqRisk est (targetMean PA) PA := by
    rw [estimatorRisk_id_right, hK_true, lintegral_map hmeas_ℓ hest, transferSqRisk_def,
      targetMean_pi_gaussian_gm]; rfl
  have herf : estimatorRisk ℓ K Kernel.id false = transferSqRisk est (targetMean PB) PB := by
    rw [estimatorRisk_id_right, hK_false, lintegral_map hmeas_ℓf hest, transferSqRisk_def,
      targetMean_pi_gaussian_gm]; rfl
  have hsqrt : (1 : ℝ) - √((1 / 8 : ℝ) / 2) = 3 / 4 := by
    rw [show (1 / 8 : ℝ) / 2 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hlhs : (r / 2) ^ 2 * max (1 - √((1 / 8 : ℝ) / 2)) 0 = 2 * ((3 / 32 : ℝ) * r ^ 2) := by
    rw [hsqrt, max_eq_left (by norm_num)]; ring
  rw [hert, herf, hlhs, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hlecam
  set M := max (transferSqRisk est (targetMean PA) PA) (transferSqRisk est (targetMean PB) PB)
  have hmax := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp
    (hlecam.trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul M).symm))
  have hr_val : (3 / 32 : ℝ) * r ^ 2 = (3 / 128 : ℝ) * τ ^ 2 / (n₀ : ℝ) := by
    dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt hn₀_pos.le]; ring
  have hcost_le :
      (1 / 128 : ℝ) * (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ))) =
        ((3 / 32 : ℝ) * r ^ 2) / (3 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) := by
    rw [hr_val]; field_simp [hτ.ne', hd_pos.ne', hn₀_pos.ne', hN_pos.ne']
  rcases le_max_iff.mp hmax with h1 | h2
  · exact two_point_cost_branch hd hn_all hτ est hhA_mem hPA_mem hA_rate hcost_le h1
  · exact two_point_cost_branch hd hn_all hτ est hhB_mem hPB_mem hB_rate hcost_le h2

end BalancedTwoPoint

/-! ### 2. Step 1: Rademacher Mixture Fano First-Term Lower Bound -/

section FanoFirstTerm

private lemma two_mul_le_two_pow {m : ℕ} (hm : 2 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le hm with h2 | hk
      · rw [← h2]; norm_num
      · have ih' := ih (by omega); rw [pow_succ']; omega

private lemma log_two_le_one_gm : Real.log 2 ≤ 1 :=
  (Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])).trans_eq (Real.log_exp 1)

private lemma fano_first_term_fano_regime {d m n₀ n_src : ℕ} (hd16 : 16 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hsmall_m : (2 : ℝ)⁻¹ ^ m * ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) ≤ (n₀ : ℝ))
    (hα_small : τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1)
    (hAB : min ((d : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) (Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1) :
    ENNReal.ofReal ((1 / 5120 : ℝ) * (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
        min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)))) ≤
      intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  have hd : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hns_pos : (0 : ℝ) < n_src := Nat.cast_pos.mpr hn_src
  have hN_pos : 0 < (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by positivity
  let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
  let μ_min := min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)))
  have hμ_pos : 0 < μ_min := lt_min (div_pos hd_pos hn₀_pos)
    (mul_pos (one_div_pos.mpr hns_pos) (Real.sqrt_pos.mpr (div_pos hd_pos hm_pos)))
  let α : ℝ := Real.sqrt ((1 / 32 : ℝ) * τ ^ 2 * μ_min)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = (1 / 32 : ℝ) * τ ^ 2 * μ_min := Real.sq_sqrt (by positivity)
  have h2α_le : 2 * |α| ≤ 1 := by
    rw [abs_of_pos hα_pos]; refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, hα_sq, one_pow]; nlinarith [hα_small]
  have hns_μ_eq : (n_src : ℝ) * μ_min =
      min ((d : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) (Real.sqrt ((d : ℝ) / (m : ℝ))) := by
    dsimp only [μ_min]; rw [mul_min_of_nonneg _ _ hns_pos.le]
    congr 1; · ring
    · rw [← mul_assoc, mul_one_div_cancel hns_pos.ne', one_mul]
  have hns_α : (n_src : ℝ) * α ^ 2 ≤ τ ^ 2 := by
    have hle : (n_src : ℝ) * μ_min ≤ 1 := hns_μ_eq ▸ hAB
    rw [hα_sq]; nlinarith [sq_nonneg τ, mul_nonneg hns_pos.le hμ_pos.le]
  have hkl_real_bound :
      (n₀ : ℝ) * α ^ 2 / (2 * τ ^ 2) + (m : ℝ) * ((n_src : ℝ) * α ^ 2 / τ ^ 2) ^ 2 ≤
        (17 / 1024 : ℝ) * (d : ℝ) := by
    have hn₀_μ : (n₀ : ℝ) * μ_min ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hn₀_pos.le).trans_eq
        (mul_div_cancel₀ _ hn₀_pos.ne')
    have hns_μ_sq : ((n_src : ℝ) * μ_min) ^ 2 ≤ (d : ℝ) / (m : ℝ) :=
      (pow_le_pow_left₀ (mul_nonneg hns_pos.le hμ_pos.le)
        (by rw [hns_μ_eq]; exact min_le_right _ _) 2).trans_eq
        (Real.sq_sqrt (div_nonneg hd_pos.le hm_pos.le))
    have ht1 : (n₀ : ℝ) * α ^ 2 / (2 * τ ^ 2) ≤ (16 / 1024 : ℝ) * (d : ℝ) := by
      rw [show (n₀ : ℝ) * α ^ 2 / (2 * τ ^ 2) = (1 / 64 : ℝ) * ((n₀ : ℝ) * μ_min) from by
        rw [hα_sq]; field_simp [hτ.ne']; ring]; linarith
    have ht2 : (m : ℝ) * ((n_src : ℝ) * α ^ 2 / τ ^ 2) ^ 2 ≤ (1 / 1024 : ℝ) * (d : ℝ) := by
      have hm_mul : (m : ℝ) * ((n_src : ℝ) * μ_min) ^ 2 ≤ (d : ℝ) :=
        (mul_le_mul_of_nonneg_left hns_μ_sq hm_pos.le).trans_eq (mul_div_cancel₀ _ hm_pos.ne')
      rw [show (m : ℝ) * ((n_src : ℝ) * α ^ 2 / τ ^ 2) ^ 2 =
          (1 / 1024 : ℝ) * ((m : ℝ) * ((n_src : ℝ) * μ_min) ^ 2) from by
        rw [hα_sq]; field_simp [hτ.ne']; ring]; linarith
    linarith
  obtain ⟨M, v, hM, hlogM, hv_norm, hv_dist⟩ :=
    PaperLib.ProbabilityTheory.exists_sphere_packing_fin_half hd
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  let Pbar := fun j : Fin M ↦ rademacherTwoClusterMixture d m α (v j) n₀ n_src τ
  let Q₀ := rademacherRefGaussian d m n₀ n_src τ
  refine le_intrinsicCost fun est hest ↦ ?_
  let C : ℝ≥0∞ := adaptationCost d m (unitCubeBiasClass m) n_vec τ Cτ est
  let P_kern : Kernel (Fin M) (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun j ↦ (Pbar j).map est, .of_discrete⟩
  have _ : IsMarkovKernel P_kern := ⟨fun j ↦ ⟨by
    change ((Pbar j).map est) Set.univ = 1
    rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  let Q_push := Q₀.map est
  have _ : IsProbabilityMeasure Q_push :=
    ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let ℓ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun j y ↦ ENNReal.ofReal (‖y - α • v j‖ ^ 2)
  have hmeas_ℓ : ∀ j ∈ (Finset.univ : Finset (Fin M)), Measurable (ℓ j) := fun j _ ↦ by
    dsimp only [ℓ]; fun_prop
  have hsep : IsPairwiseLossSeparated ℓ (ENNReal.ofReal ((α / 4) ^ 2))
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)) := by
    refine isPairwiseLossSeparated_of_two_mul_le_dist (ψ := fun j : Fin M ↦ α • v j)
      (Φ := fun u : ℝ≥0 ↦ ENNReal.ofReal ((u : ℝ) ^ 2)) (δ := ⟨α / 4, by positivity⟩)
      (fun a b hab ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ a.2 hab 2))
      (fun j y ↦ by dsimp only [ℓ]; rw [coe_nndist, dist_eq_norm, norm_sub_rev])
      fun j _ k _ hjk ↦ ?_
    have hdist_eq : dist (α • v j) (α • v k) = α * dist (v j) (v k) := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    change 2 * (α / 4) ≤ dist (α • v j) (α • v k)
    rw [hdist_eq]; nlinarith [hα_pos, hv_dist j k hjk]
  have hkl_kern : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      klDiv (P_kern j) Q_push ≤ ENNReal.ofReal ((17 / 1024 : ℝ) * (d : ℝ)) := fun j _ ↦ by
    change klDiv ((Pbar j).map est) (Q₀.map est) ≤ ENNReal.ofReal ((17 / 1024 : ℝ) * (d : ℝ))
    exact (klDiv_map_le (Pbar j) Q₀ hest).trans
      ((klDiv_rademacherTwoClusterMixture_le (hv_norm j) hn₀ hn_src hτ hns_α).trans
        (ENNReal.ofReal_le_ofReal hkl_real_bound))
  have hfano := fano_minimaxRisk_lower_bound (S := Finset.univ) (P := P_kern) (ℓ := ℓ)
    (L := (α / 4) ^ 2) (by simpa using hM) (sq_nonneg _) hsep hmeas_ℓ Q_push
    (fun j hj ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl_kern j hj))
  have havg_kl :
      (∑ j ∈ (Finset.univ : Finset (Fin M)), (klDiv (P_kern j) Q_push).toReal) / M ≤
        (17 / 1024 : ℝ) * (d : ℝ) := by
    rw [div_le_iff₀ hM_pos]
    exact (Finset.sum_le_sum fun j hj ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hkl_kern j hj)).trans_eq (ENNReal.toReal_ofReal (by positivity))).trans_eq
      (by simp [mul_comm])
  have hd16_r : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
  have hratio_kl :
      ((∑ j ∈ (Finset.univ : Finset (Fin M)), (klDiv (P_kern j) Q_push).toReal) /
          ((Finset.univ : Finset (Fin M)).card : ℝ) + Real.log 2) /
        Real.log ((Finset.univ : Finset (Fin M)).card : ℝ) ≤ 1 / 2 := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have hlog2 : Real.log 2 ≤ (64 / 1024 : ℝ) * (d : ℝ) := by linarith [log_two_le_one_gm]
    rw [div_le_iff₀ hlogM_pos]; linarith
  have hhalf_fano : ENNReal.ofReal ((1 / 1024 : ℝ) * τ ^ 2 * μ_min) ≤ minimaxRisk ℓ P_kern := by
    have hmax_ge : (1 / 2 : ℝ) ≤ max (1 - (((∑ j ∈ (Finset.univ : Finset (Fin M)),
        (klDiv (P_kern j) Q_push).toReal) / ((Finset.univ : Finset (Fin M)).card : ℝ) +
        Real.log 2) / Real.log ((Finset.univ : Finset (Fin M)).card : ℝ))) 0 :=
      le_max_of_le_left (by linarith)
    exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hmax_ge
      (sq_nonneg (α / 4))).trans_eq' (by rw [div_pow, hα_sq]; ring))).trans hfano
  have hminimax_le :
      minimaxRisk ℓ P_kern ≤ ⨆ j : Fin M, transferSqRisk est (α • v j) (Pbar j) := by
    refine (minimaxRisk_le_iSup_estimatorRisk ℓ P_kern Kernel.id).trans (iSup_le fun j ↦ ?_)
    have her : estimatorRisk ℓ P_kern Kernel.id j = transferSqRisk est (α • v j) (Pbar j) := by
      rw [estimatorRisk_id_right]
      change ∫⁻ x, ℓ j x ∂((Pbar j).map est) = transferSqRisk est (α • v j) (Pbar j)
      rw [lintegral_map (hmeas_ℓ j (Finset.mem_univ j)) hest, transferSqRisk_def]
    exact her ▸ le_iSup (fun i : Fin M ↦ transferSqRisk est (α • v i) (Pbar i)) j
  have hsup_le : (⨆ j : Fin M, transferSqRisk est (α • v j) (Pbar j)) ≤
      C * ENNReal.ofReal (5 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) := by
    refine iSup_le fun j ↦ ?_
    rw [transferSqRisk_def, lintegral_rademacherTwoClusterMixture]
    have hterm_le : ∀ ξ : Fin m → Bool,
        (∫⁻ ω, ENNReal.ofReal (‖est ω - α • v j‖ ^ 2) ∂rademacherSignLaw d m α (v j) n₀ n_src τ ξ) ≤
          C * ENNReal.ofReal (oracleRate d m (rademacherBiasVec α ξ) n_vec τ) := fun ξ ↦ by
      have hrisk := worstCaseRisk_le_adaptationCost_mul_oracleRate (est := est)
        (rademacherBiasVec_mem_unitCubeBiasClass h2α_le ξ)
        (oracleRate_pos hd (rademacherBiasVec α ξ) (nat_le_fin_cases (m := m) hn₀ hn_src) hτ)
        (rademacherSignLaw_mem_transferClass α (hv_norm j).le hn₀ hn_src hτ hCτ ξ)
      rwa [targetMean_rademacherSignLaw, transferSqRisk_def] at hrisk
    have hsum_le : ((2 : ℝ≥0∞) ^ m)⁻¹ * ∑ ξ : Fin m → Bool,
          ∫⁻ ω, ENNReal.ofReal (‖est ω - α • v j‖ ^ 2)
            ∂rademacherSignLaw d m α (v j) n₀ n_src τ ξ ≤
        C * (((2 : ℝ≥0∞) ^ m)⁻¹ * ∑ ξ : Fin m → Bool,
          ENNReal.ofReal (oracleRate d m (rademacherBiasVec α ξ) n_vec τ)) := by
      refine (mul_le_mul_right (Finset.sum_le_sum fun ξ _ ↦ hterm_le ξ) _).trans_eq ?_
      rw [← Finset.mul_sum, mul_left_comm]
    have havg_enn : ((2 : ℝ≥0∞) ^ m)⁻¹ * ∑ ξ : Fin m → Bool,
          ENNReal.ofReal (oracleRate d m (rademacherBiasVec α ξ) n_vec τ) ≤
        ENNReal.ofReal (5 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ ↦ oracleRate_nonneg _ _ _ _ _,
        show ((2 : ℝ≥0∞) ^ m)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) from by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (avg_oracleRate_rademacherBiasVec_le hn₀ hsmall_m α τ)
    exact hsum_le.trans (mul_le_mul_right havg_enn C)
  have hprod := hhalf_fano.trans (hminimax_le.trans hsup_le)
  let b : ℝ := 5 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))
  have hsplit_eq : ENNReal.ofReal ((1 / 1024 : ℝ) * τ ^ 2 * μ_min) =
      ENNReal.ofReal ((1 / 5120 : ℝ) * (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) * μ_min) *
        ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [b]
    field_simp [hd_pos.ne', hN_pos.ne']; ring
  rw [hsplit_eq] at hprod
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr (by dsimp only [b]; positivity)).ne'
    ENNReal.ofReal_ne_top).mp hprod

/-- **Step 1 of Theorem 8 (`supp-sec-3.tex:346-571`)**:
Rademacher two-cluster mixture Fano lower bound on the first term of `intrinsicCost` over
`unitCubeBiasClass m`. -/
theorem growingM_fano_first_term_lower_bound {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hα_small : τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1)
    (hτ_small : τ ^ 2 ≤ (n₀ : ℝ)) :
    ENNReal.ofReal ((1 / 5120 : ℝ) * (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
        min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)))) ≤
      intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hns_pos : (0 : ℝ) < n_src := Nat.cast_pos.mpr hn_src
  have hτ_le_two_sqrt : τ ≤ 2 * Real.sqrt n₀ := by
    linarith [Real.le_sqrt_of_sq_le hτ_small, Real.sqrt_nonneg (n₀ : ℝ)]
  have htwo_pt := growingM_balanced_two_point_lower_bound hd hm hn₀ hn_src hτ hCτ hτ_le_two_sqrt
  have hbase := base_one_div_eighty hd hm hn₀ hn_src hτ hCτ
  let T₁ := (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
    min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)))
  by_cases hd15 : d ≤ 15
  · have hT₁_le : T₁ ≤ 15 * (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left ((d : ℝ) / n₀)
        ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / m)))
        (by positivity : 0 ≤ ((n₀ : ℝ) + m * n_src) / d)
      have h2 : (((n₀ : ℝ) + m * n_src) / d) * ((d : ℝ) / n₀) =
          (d : ℝ) * (((n₀ : ℝ) + m * n_src) / ((d : ℝ) * n₀)) := by
        field_simp [hd_pos.ne', hn₀_pos.ne']
      have h3 := mul_le_mul_of_nonneg_right (by exact_mod_cast hd15 : (d : ℝ) ≤ 15)
        (by positivity : 0 ≤ ((n₀ : ℝ) + m * n_src) / ((d : ℝ) * n₀))
      dsimp only [T₁]; linarith
    let Q : ℝ := ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ))
    have hgoal : (1 / 5120 : ℝ) * T₁ ≤ 1 / 128 * Q := by
      calc (1 / 5120 : ℝ) * T₁
          ≤ (1 / 5120 : ℝ) * (15 * Q) := mul_le_mul_of_nonneg_left hT₁_le (by norm_num)
        _ = (15 / 5120 : ℝ) * Q := by ring
        _ ≤ 1 / 128 * Q := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact hgoal)).trans htwo_pt
  · push Not at hd15
    by_cases hsmall_m : (2 : ℝ)⁻¹ ^ m * ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) ≤ (n₀ : ℝ)
    · let A : ℝ := (d : ℝ) * (n_src : ℝ) / (n₀ : ℝ)
      let B : ℝ := Real.sqrt ((d : ℝ) / (m : ℝ))
      by_cases hAB : min A B ≤ 1
      · exact fano_first_term_fano_regime hd15 hm hn₀ hn_src hτ hCτ hsmall_m hα_small hAB
      · push Not at hAB
        obtain ⟨hA_gt, hB_gt⟩ := lt_min_iff.mp hAB
        have hB_pos : 0 < B := by positivity
        have hB_sq : B ^ 2 = (d : ℝ) / (m : ℝ) := Real.sq_sqrt (div_nonneg hd_pos.le hm_pos.le)
        have hbranch1 : T₁ ≤ 1 + A / B ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left (min_le_left ((d : ℝ) / n₀)
            ((1 / (n_src : ℝ)) * B)) (by positivity : 0 ≤ ((n₀ : ℝ) + m * n_src) / d)
          have h2 : (((n₀ : ℝ) + m * n_src) / d) * ((d : ℝ) / n₀) = 1 + A / B ^ 2 := by
            dsimp only [A]; rw [hB_sq]; field_simp [hd_pos.ne', hn₀_pos.ne', hm_pos.ne']
          dsimp only [T₁]; linarith
        have hbranch2 : T₁ ≤ B / A + 1 / B := by
          have hle := mul_le_mul_of_nonneg_left (min_le_right ((d : ℝ) / n₀)
            ((1 / (n_src : ℝ)) * B)) (by positivity : 0 ≤ ((n₀ : ℝ) + m * n_src) / d)
          have hprod_B : ((m : ℝ) / (d : ℝ)) * B = 1 / B := by
            rw [show (m : ℝ) / (d : ℝ) = (B ^ 2)⁻¹ by rw [hB_sq, inv_div]]; field_simp [hB_pos.ne']
          have heq : (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) * ((1 / (n_src : ℝ)) * B) =
              ((n₀ : ℝ) / ((d : ℝ) * (n_src : ℝ))) * B + ((m : ℝ) / (d : ℝ)) * B := by
            field_simp [hd_pos.ne', hns_pos.ne']
          have heq2 : ((n₀ : ℝ) / ((d : ℝ) * (n_src : ℝ))) * B = B / A := by
            dsimp only [A]; field_simp [hd_pos.ne', hn₀_pos.ne', hns_pos.ne']
          dsimp only [T₁]; linarith
        have hT₁_le_two : T₁ ≤ 2 := by
          rcases le_total A (B ^ 2) with hAB2 | hB2A
          · linarith [(div_le_one (sq_pos_of_pos hB_pos)).mpr hAB2]
          · have hB_lt_A : B < A := by nlinarith
            linarith [(div_le_one (by linarith : 0 < A)).mpr hB_lt_A.le,
              (div_le_one hB_pos).mpr hB_gt.le]
        have hgoal : (1 / 5120 : ℝ) * T₁ ≤ 1 / 80 := by linarith
        exact (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact hgoal)).trans hbase
    · push Not at hsmall_m
      have hn₀_lt_pow : (2 : ℝ) ^ m * (n₀ : ℝ) < (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by
        rw [inv_pow, inv_mul_eq_div, lt_div_iff₀' (by positivity)] at hsmall_m; exact hsmall_m
      have h4n₀ : 4 * (n₀ : ℝ) ≤ (2 : ℝ) ^ m * (n₀ : ℝ) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm : 2 ^ 2 ≤ 2 ^ m)) hn₀_pos.le
      have hn₀_lt_mns : (n₀ : ℝ) < (m : ℝ) * (n_src : ℝ) := by linarith
      have hsqrt_md_eq : ((m : ℝ) / (d : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)) =
          Real.sqrt ((m : ℝ) / (d : ℝ)) := by
        refine sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _) |>.mp ?_
        rw [mul_pow, Real.sq_sqrt (div_nonneg hd_pos.le hm_pos.le),
          Real.sq_sqrt (div_nonneg hm_pos.le hd_pos.le)]; field_simp [hd_pos.ne', hm_pos.ne']
      have hT₁_le_sqrt : T₁ ≤ 2 * Real.sqrt ((m : ℝ) / (d : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (min_le_right ((d : ℝ) / n₀)
          ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / m)))
          (by positivity : 0 ≤ ((n₀ : ℝ) + m * n_src) / d)
        have h2 : (((n₀ : ℝ) + m * n_src) / d) * ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / m)) ≤
            (2 * ((m : ℝ) * n_src) / d) * ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / m)) := by
          gcongr; linarith
        have h3 : (2 * ((m : ℝ) * n_src) / d) * ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / m)) =
            2 * Real.sqrt ((m : ℝ) / d) := by
          rw [← hsqrt_md_eq]; field_simp [hd_pos.ne', hns_pos.ne']
        dsimp only [T₁]; linarith
      rcases le_total m d with hmd | hdm
      · have hsqrt_le_one : Real.sqrt ((m : ℝ) / (d : ℝ)) ≤ 1 :=
          Real.sqrt_le_one.mpr ((div_le_one hd_pos).mpr (by exact_mod_cast hmd))
        have hgoal : (1 / 5120 : ℝ) * T₁ ≤ 1 / 80 := by linarith
        exact (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact hgoal)).trans hbase
      · have h1_le : 1 ≤ (m : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdm)
        have hsqrt_le : Real.sqrt ((m : ℝ) / (d : ℝ)) ≤ (m : ℝ) / (d : ℝ) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        have h2m_pow_r : 2 * (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast two_mul_le_two_pow hm
        have hT₁_le_term2 : T₁ ≤ ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ)) := by
          have h1 : 2 * ((m : ℝ) / d) = (2 * (m : ℝ)) * n₀ / ((d : ℝ) * n₀) := by
            field_simp [hd_pos.ne', hn₀_pos.ne']
          have h2 : (2 * (m : ℝ)) * n₀ / ((d : ℝ) * n₀) ≤
              ((2 : ℝ) ^ m * n₀) / ((d : ℝ) * n₀) := by gcongr
          have h3 : ((2 : ℝ) ^ m * n₀) / ((d : ℝ) * n₀) ≤
              ((n₀ : ℝ) + m * n_src) / ((d : ℝ) * n₀) := by gcongr
          linarith
        let Q : ℝ := ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ))
        have hgoal : (1 / 5120 : ℝ) * T₁ ≤ 1 / 128 * Q :=
          (mul_le_mul_of_nonneg_left hT₁_le_term2 (by norm_num)).trans
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        exact (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact hgoal)).trans htwo_pt

end FanoFirstTerm

/-! ### 3. Main General-m Lower Bound and Regime Implications -/

section MainLowerBounds

/-- **General-$m$ intrinsic adaptation cost lower bound**:
for `1 ≤ d`, `2 ≤ m`, `1 ≤ n₀`, `1 ≤ n_src`, `0 < τ`, `1 / 2 ≤ Cτ`, and the small-signal bounds
`τ ^ 2 * min (d / n₀) ((1 / n_src) * √(d / m)) ≤ 1` and `τ ^ 2 ≤ n₀`,
`intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ ↦ n_src)) τ Cτ` is bounded below
by `(1 / 5120) * max (((n₀ + m * n_src) / d) * min (d / n₀) ((1 / n_src) * √(d / m)))
((n₀ + m * n_src) / (d * n₀))`. -/
theorem intrinsicCost_unitCubeBiasClass_ge {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hα_small : τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1)
    (hτ_small : τ ^ 2 ≤ (n₀ : ℝ)) :
    ENNReal.ofReal ((1 / 5120 : ℝ) * max
        ((((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
          min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))))
        (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ)))) ≤
      intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  have hτ_le : τ ≤ 2 * Real.sqrt n₀ := by
    linarith [Real.le_sqrt_of_sq_le hτ_small, Real.sqrt_nonneg (n₀ : ℝ)]
  have h1 := growingM_fano_first_term_lower_bound hd hm hn₀ hn_src hτ hCτ hα_small hτ_small
  have h2 := growingM_balanced_two_point_lower_bound hd hm hn₀ hn_src hτ hCτ hτ_le
  let T₁ := (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
    min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)))
  let T₂ := ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ))
  rcases le_total T₁ T₂ with hle | hge
  · rw [show max T₁ T₂ = T₂ from max_eq_right hle]
    exact (ENNReal.ofReal_le_ofReal (by
      have hnn : 0 ≤ T₂ := by dsimp only [T₂]; positivity
      dsimp only [T₂]; linarith)).trans h2
  · rw [show max T₁ T₂ = T₁ from max_eq_left hge]; simpa only [mul_assoc] using h1

/-- **Transfer-relevant regime lower bound**:
when `n₀ ≤ m * n_src` (in addition to the hypotheses of `intrinsicCost_unitCubeBiasClass_ge`),
`intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ ↦ n_src)) τ Cτ` is bounded below
by `(1 / 5120) * max (max (min (m * n_src / n₀) √(m / d)) (m * n_src / (d * n₀))) 1`. -/
theorem intrinsicCost_unitCubeBiasClass_transferRegime_ge {d m n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hm : 2 ≤ m) (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) (_hn₀_le : n₀ ≤ m * n_src)
    {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hα_small : τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1)
    (hτ_small : τ ^ 2 ≤ (n₀ : ℝ)) :
    ENNReal.ofReal ((1 / 5120 : ℝ) * max
        (max (min ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) (Real.sqrt ((m : ℝ) / (d : ℝ))))
          ((m : ℝ) * (n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)))) 1) ≤
      intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hns_pos : (0 : ℝ) < n_src := Nat.cast_pos.mpr hn_src
  have hbase := base_one_div_eighty hd hm hn₀ hn_src hτ hCτ
  have hge := intrinsicCost_unitCubeBiasClass_ge hd hm hn₀ hn_src hτ hCτ hα_small hτ_small
  let T₁ := (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
    min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)))
  let T₂ := ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ))
  have hmin_le_T₁ :
      min ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) (Real.sqrt ((m : ℝ) / (d : ℝ))) ≤ T₁ := by
    have hsqrt_eq :
        ((m : ℝ) * (n_src : ℝ) / (d : ℝ)) * ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) =
          Real.sqrt ((m : ℝ) / (d : ℝ)) := by
      refine sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _) |>.mp ?_
      rw [mul_pow, mul_pow, one_div_pow, Real.sq_sqrt (div_nonneg hd_pos.le hm_pos.le),
        Real.sq_sqrt (div_nonneg hm_pos.le hd_pos.le)]
      field_simp [hd_pos.ne', hm_pos.ne', hns_pos.ne']
    have hleft_eq : ((m : ℝ) * (n_src : ℝ) / (d : ℝ)) * ((d : ℝ) / (n₀ : ℝ)) =
        (m : ℝ) * (n_src : ℝ) / (n₀ : ℝ) := by field_simp [hd_pos.ne', hn₀_pos.ne']
    rw [show min ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) (Real.sqrt ((m : ℝ) / (d : ℝ))) =
        ((m : ℝ) * (n_src : ℝ) / (d : ℝ)) *
          min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) from by
      rw [mul_min_of_nonneg _ _ (by positivity), hleft_eq, hsqrt_eq]]
    dsimp only [T₁]; gcongr; linarith
  have hdiv_le_T₂ : (m : ℝ) * (n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)) ≤ T₂ := by
    dsimp only [T₂]; gcongr; linarith
  have hmax_le := max_le (hmin_le_T₁.trans (le_max_left _ _)) (hdiv_le_T₂.trans (le_max_right _ _))
  let M := max (min ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) (Real.sqrt ((m : ℝ) / (d : ℝ))))
    ((m : ℝ) * (n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)))
  rcases le_total M 1 with hle1 | hge1
  · rw [show max M 1 = 1 from max_eq_right hle1, mul_one]
    exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans hbase
  · rw [show max M 1 = M from max_eq_left hge1]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmax_le (by norm_num))).trans hge

/-- **Equal-sample specialization**: when `n_src = n₀`,
`intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ ↦ n₀)) τ Cτ` is bounded below
by `(1 / 5120) * max (m / d) 1`. -/
theorem intrinsicCost_unitCubeBiasClass_equalSample_ge {d m n₀ : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hα_small : τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n₀ : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1)
    (hτ_small : τ ^ 2 ≤ (n₀ : ℝ)) :
    ENNReal.ofReal ((1 / 5120 : ℝ) * max ((m : ℝ) / (d : ℝ)) 1) ≤
      intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n₀)) τ Cτ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have htr := intrinsicCost_unitCubeBiasClass_transferRegime_ge hd hm hn₀ hn₀
    (Nat.le_mul_of_pos_left n₀ (by omega)) hτ hCτ hα_small hτ_small
  have h1 : (m : ℝ) * (n₀ : ℝ) / (n₀ : ℝ) = (m : ℝ) := mul_div_cancel_right₀ _ hn₀_pos.ne'
  have h2 : (m : ℝ) * (n₀ : ℝ) / ((d : ℝ) * (n₀ : ℝ)) = (m : ℝ) / (d : ℝ) := by
    field_simp [hd_pos.ne', hn₀_pos.ne']
  have hmax_eq : max (max (min ((m : ℝ) * (n₀ : ℝ) / (n₀ : ℝ)) (Real.sqrt ((m : ℝ) / (d : ℝ))))
      ((m : ℝ) * (n₀ : ℝ) / ((d : ℝ) * (n₀ : ℝ)))) 1 = max ((m : ℝ) / (d : ℝ)) 1 := by
    rw [h1, h2]
    rcases le_total (m : ℝ) (d : ℝ) with hmd | hdm
    · have hmd_le : (m : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hmd
      have hmin_le := (min_le_right (m : ℝ) _).trans
        ((Real.sqrt_le_sqrt hmd_le).trans_eq Real.sqrt_one)
      rw [max_eq_right hmd_le, max_eq_right (max_le hmin_le hmd_le)]
    · have h1_le : 1 ≤ (m : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hdm
      have hmin_le : min (m : ℝ) (Real.sqrt ((m : ℝ) / (d : ℝ))) ≤ (m : ℝ) / (d : ℝ) :=
        (min_le_right _ _).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
      rw [max_eq_right hmin_le, max_eq_left h1_le]
  rwa [hmax_eq] at htr

private lemma growingM_upper_regime_aux {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ C₁ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    (hm_le : (m : ℝ) ≤ C₁ * min (d : ℝ) (Real.sqrt ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ)))) :
    intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ ≤
      ENNReal.ofReal (unsplitCostConst Cτ * max (C₁ ^ 2) 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hns_pos : (0 : ℝ) < n_src := Nat.cast_pos.mpr hn_src
  have hmin_pos : 0 < min (d : ℝ) (Real.sqrt ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ))) :=
    lt_min hd_pos (Real.sqrt_pos.mpr (by positivity))
  have hC₁_nn : 0 ≤ C₁ := by by_contra! hneg; linarith [mul_neg_of_neg_of_pos hneg hmin_pos]
  have hm_sqrt := hm_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁_nn)
  have hm_sq : (m : ℝ) ^ 2 ≤ C₁ ^ 2 * ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ)) :=
    (pow_le_pow_left₀ hm_pos.le hm_sqrt 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)])
  have hprod_le : min 1 ((m : ℝ) / (d : ℝ)) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) ≤ C₁ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) ((m : ℝ) / (d : ℝ)))
      (by positivity : 0 ≤ (m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))
    have h2 : ((m : ℝ) / (d : ℝ)) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) =
        (m : ℝ) ^ 2 * ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) := by ring
    have h3 := mul_le_mul_of_nonneg_right hm_sq (by positivity : 0 ≤ (n_src : ℝ) / ((d : ℝ) * n₀))
    have h4 : (C₁ ^ 2 * ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ))) *
        ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) = C₁ ^ 2 := by
      field_simp [hd_pos.ne', hn₀_pos.ne', hns_pos.ne']
    linarith
  exact (intrinsicCost_unitCubeBiasClass_le hd hm hn₀ hn_src hτ hCτ).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (max_le_max_right 1 hprod_le) (unsplitCostConst_pos hCτ).le))

private lemma growingM_lower_regime_aux {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ C₀ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hC₀ : 0 < C₀)
    (hα_small : τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1)
    (hτ_small : τ ^ 2 ≤ (n₀ : ℝ))
    (hm_ge : C₀ * min (d : ℝ) ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ)) ≤ (m : ℝ))
    (hmn_ge : C₀ * (n₀ : ℝ) ≤ (m : ℝ) * (n_src : ℝ)) :
    ENNReal.ofReal ((1 / 5120 : ℝ) * min C₀ (Real.sqrt C₀)) ≤
      intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hns_pos : (0 : ℝ) < n_src := Nat.cast_pos.mpr hn_src
  rcases le_total C₀ 1 with hC₀_le | hC₀_ge
  · exact (ENNReal.ofReal_le_ofReal (by linarith [min_le_left C₀ (Real.sqrt C₀)])).trans
      (base_one_div_eighty hd hm hn₀ hn_src hτ hCτ)
  · have hn₀_le_nat : n₀ ≤ m * n_src :=
      (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul]; nlinarith)
    have htr := intrinsicCost_unitCubeBiasClass_transferRegime_ge hd hm hn₀ hn_src hn₀_le_nat
      hτ hCτ hα_small hτ_small
    have hsqrt_le_C₀ : Real.sqrt C₀ ≤ C₀ := Real.sqrt_le_iff.mpr ⟨hC₀.le, by nlinarith⟩
    have hsqrt_le_max : Real.sqrt C₀ ≤ max (max (min ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))
        (Real.sqrt ((m : ℝ) / (d : ℝ)))) ((m : ℝ) * (n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)))) 1 := by
      rcases le_total (d : ℝ) ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ)) with hd_le | hdiv_le
      · rw [min_eq_left hd_le] at hm_ge
        exact (le_min (hsqrt_le_C₀.trans ((le_div_iff₀ hn₀_pos).mpr hmn_ge))
          (Real.sqrt_le_sqrt ((le_div_iff₀ hd_pos).mpr hm_ge))).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      · rw [min_eq_right hdiv_le] at hm_ge
        have hC₀_le_div : C₀ ≤ (m : ℝ) * (n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)) := by
          rw [le_div_iff₀ (mul_pos hd_pos hn₀_pos)]
          have hm_ge' := mul_le_mul_of_nonneg_right hm_ge hns_pos.le
          have heq : C₀ * ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ)) * (n_src : ℝ) =
              C₀ * ((d : ℝ) * (n₀ : ℝ)) := by field_simp [hns_pos.ne']
          linarith
        exact (hsqrt_le_C₀.trans hC₀_le_div).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact (ENNReal.ofReal_le_ofReal (by linarith [min_le_right C₀ (Real.sqrt C₀)])).trans htr

/-- **Regime implications of the general-$m$ bounds**:
proves the general upper and lower regime implications together with explicit Case (1)
(`d ≤ n₀ / n_src`) and Case (2) (`n₀ / n_src ≤ d`) bounds. -/
theorem growingM_implications_regime_bounds :
    (∀ {d m n₀ n_src : ℕ}, 1 ≤ d → 1 ≤ m → 1 ≤ n₀ → 1 ≤ n_src →
      ∀ {τ Cτ C₁ : ℝ}, 0 < τ → 0 < Cτ →
        (m : ℝ) ≤ C₁ * min (d : ℝ) (Real.sqrt ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ))) →
        intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ ≤
          ENNReal.ofReal (unsplitCostConst Cτ * max (C₁ ^ 2) 1)) ∧
    (∀ {d m n₀ n_src : ℕ}, 1 ≤ d → 2 ≤ m → 1 ≤ n₀ → 1 ≤ n_src →
      ∀ {τ Cτ C₀ : ℝ}, 0 < τ → 1 / 2 ≤ Cτ → 0 < C₀ →
        τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 →
        τ ^ 2 ≤ (n₀ : ℝ) → C₀ * min (d : ℝ) ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ)) ≤ (m : ℝ) →
        C₀ * (n₀ : ℝ) ≤ (m : ℝ) * (n_src : ℝ) →
        ENNReal.ofReal ((1 / 5120 : ℝ) * min C₀ (Real.sqrt C₀)) ≤
          intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ) ∧
    (∀ {d m n₀ n_src : ℕ}, 1 ≤ d → 1 ≤ m → 1 ≤ n₀ → 1 ≤ n_src →
      (d : ℝ) ≤ (n₀ : ℝ) / (n_src : ℝ) →
      (∀ {τ Cτ C₁ : ℝ}, 0 < τ → 0 < Cτ → (m : ℝ) ≤ C₁ * (d : ℝ) →
        intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ ≤
          ENNReal.ofReal (unsplitCostConst Cτ * max (C₁ ^ 2) 1)) ∧
      (2 ≤ m → ∀ {τ Cτ C₀ : ℝ}, 0 < τ → 1 / 2 ≤ Cτ → 0 < C₀ →
        τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 →
        τ ^ 2 ≤ (n₀ : ℝ) → C₀ * (d : ℝ) ≤ (m : ℝ) → C₀ * (n₀ : ℝ) ≤ (m : ℝ) * (n_src : ℝ) →
        ENNReal.ofReal ((1 / 5120 : ℝ) * min C₀ (Real.sqrt C₀)) ≤
          intrinsicCost d m (unitCubeBiasClass m)
            (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ)) ∧
    (∀ {d m n₀ n_src : ℕ}, 1 ≤ d → 1 ≤ m → 1 ≤ n₀ → 1 ≤ n_src →
      (n₀ : ℝ) / (n_src : ℝ) ≤ (d : ℝ) →
      (∀ {τ Cτ C₁ : ℝ}, 0 < τ → 0 < Cτ →
        (m : ℝ) ≤ C₁ * Real.sqrt ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ)) →
        intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ ≤
          ENNReal.ofReal (unsplitCostConst Cτ * max (C₁ ^ 2) 1)) ∧
      (2 ≤ m → ∀ {τ Cτ C₀ : ℝ}, 0 < τ → 1 / 2 ≤ Cτ → 0 < C₀ →
        τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 →
        τ ^ 2 ≤ (n₀ : ℝ) → C₀ * min (d : ℝ) ((d : ℝ) * (n₀ : ℝ) / (n_src : ℝ)) ≤ (m : ℝ) →
        C₀ * (n₀ : ℝ) ≤ (m : ℝ) * (n_src : ℝ) →
        ENNReal.ofReal ((1 / 5120 : ℝ) * min C₀ (Real.sqrt C₀)) ≤
          intrinsicCost d m (unitCubeBiasClass m)
            (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ)) := by
  refine ⟨fun {d m n₀ n_src} hd hm hn₀ hn_src {τ Cτ C₁} hτ hCτ hm_le ↦
      growingM_upper_regime_aux hd hm hn₀ hn_src hτ hCτ hm_le,
    fun {d m n₀ n_src} hd hm hn₀ hn_src {τ Cτ C₀} hτ hCτ hC₀ hα hτ2 hm_ge hmn_ge ↦
      growingM_lower_regime_aux hd hm hn₀ hn_src hτ hCτ hC₀ hα hτ2 hm_ge hmn_ge, ?_, ?_⟩
  · intro d m n₀ n_src hd hm hn₀ hn_src hd_le
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd_sq : (d : ℝ) ^ 2 ≤ (d : ℝ) * (n₀ : ℝ) / (n_src : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hd_le hd_pos.le; rwa [← sq, ← mul_div_assoc] at h
    have hd_div : (d : ℝ) ≤ (d : ℝ) * (n₀ : ℝ) / (n_src : ℝ) := by
      have h := mul_le_mul_of_nonneg_left ((by exact_mod_cast hd : (1 : ℝ) ≤ d).trans hd_le)
        hd_pos.le
      rwa [mul_one, ← mul_div_assoc] at h
    refine ⟨fun {τ Cτ C₁} hτ hCτ hm_le ↦ ?_,
        fun hm2 {τ Cτ C₀} hτ hCτ hC₀ hα hτ2 hm_ge hmn_ge ↦ ?_⟩
    · rw [← min_eq_left (Real.le_sqrt_of_sq_le hd_sq)] at hm_le
      exact growingM_upper_regime_aux hd hm hn₀ hn_src hτ hCτ hm_le
    · rw [← min_eq_left hd_div] at hm_ge
      exact growingM_lower_regime_aux hd hm2 hn₀ hn_src hτ hCτ hC₀ hα hτ2 hm_ge hmn_ge
  · intro d m n₀ n_src hd hm hn₀ hn_src hle_d
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hdiv_sq : (d : ℝ) * (n₀ : ℝ) / (n_src : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hle_d hd_pos.le; rwa [← mul_div_assoc, ← sq] at h
    have hsqrt_le := Real.sqrt_le_iff.mpr ⟨hd_pos.le, hdiv_sq⟩
    refine ⟨fun {τ Cτ C₁} hτ hCτ hm_le ↦ ?_,
        fun hm2 {τ Cτ C₀} hτ hCτ hC₀ hα hτ2 hm_ge hmn_ge ↦
      growingM_lower_regime_aux hd hm2 hn₀ hn_src hτ hCτ hC₀ hα hτ2 hm_ge hmn_ge⟩
    rw [← min_eq_right hsqrt_le] at hm_le
    exact growingM_upper_regime_aux hd hm hn₀ hn_src hτ hCτ hm_le

/-- The global standing target-noise assumption `(d : ℝ) * τ ^ 2 / (n₀ : ℝ) ≤ 1`
(`JMLR-sections/setup_v3.tex:69`) strictly implies both small-signal hypotheses
`τ ^ 2 ≤ (n₀ : ℝ)` and
`τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1`. -/
theorem standing_qual_implies_growingM_small_signal {d m n₀ n_src : ℕ}
    (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀) {τ : ℝ} (_hτ : 0 < τ)
    (hqual : (d : ℝ) * τ ^ 2 / (n₀ : ℝ) ≤ 1) :
    τ ^ 2 ≤ (n₀ : ℝ) ∧
      τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
        ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hdτ : (d : ℝ) * τ ^ 2 ≤ (n₀ : ℝ) := (div_le_one hn₀_pos).mp hqual
  have hτ2 : τ ^ 2 ≤ (n₀ : ℝ) := (le_mul_of_one_le_left (sq_nonneg τ) hd1).trans hdτ
  have hmin_le : min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ (d : ℝ) / (n₀ : ℝ) := min_le_left _ _
  have hprod : τ ^ 2 * ((d : ℝ) / (n₀ : ℝ)) ≤ 1 := by
    rw [mul_div_assoc', mul_comm (τ ^ 2) (d : ℝ)]; exact hqual
  exact ⟨hτ2, (mul_le_mul_of_nonneg_left hmin_le (sq_nonneg τ)).trans hprod⟩

end MainLowerBounds

/-! ### 4. Omitted-`m` Counterexample, Standing-Assumption Witnesses, and Non-Vacuity Witness -/

section CounterexamplesAndWitness

private lemma sqrt_gt_of_sq_lt {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b) :
    a < Real.sqrt b := by
  by_contra! hle
  linarith [(Real.sq_sqrt hb).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg b) hle 2)]

/-- **Necessity of `2 ≤ m` for Term 2 in Theorem 8**:
at `d = 1, m = 1, n₀ = 1, τ = 1, Cτ = 1` (satisfying the standing assumption
`d * τ ^ 2 / n₀ = 1 ≤ 1` from `setup_v3.tex:69`), `OrderedBias.intrinsicCost_fin_one_le` shows
that `intrinsicCost 1 1 (unitCubeBiasClass 1) (Fin.cases 1 (fun _ ↦ n_src)) 1 1` grows at most
logarithmically in `n_src`, so for every `c_L > 0` there exists `n_src ≥ 1` where it is strictly
less than `c_L * (1 + n_src)`. -/
theorem growingM_m_eq_one_counterexample :
    ∀ c_L : ℝ, 0 < c_L →
      ∃ n_src : ℕ, 1 ≤ n_src ∧
        intrinsicCost 1 1 (unitCubeBiasClass 1) (Fin.cases 1 (fun _ : Fin 1 ↦ n_src)) 1 1 <
          ENNReal.ofReal (c_L * (1 + (n_src : ℝ))) := by
  intro c_L hc_L
  let K : ℝ := 8400000
  let n_src : ℕ := Nat.ceil (2 * K ^ 2 / c_L ^ 2) + 1
  have hn_src : 1 ≤ n_src := Nat.le_add_left 1 _
  let n_vec : Fin 2 → ℕ := Fin.cases 1 (fun _ : Fin 1 ↦ n_src)
  have hfin1 := intrinsicCost_fin_one_le (d := 1) le_rfl
    (nat_le_fin_cases (m := 1) le_rfl hn_src) zero_lt_one zero_lt_one
    (by simp [n_vec] : ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 / ((n_vec 0 : ℕ) : ℝ) ≤ 1)
  have hn1_eq : (n_vec 1 : ℝ) = (n_src : ℝ) := by
    dsimp only [n_vec]; rw [← Fin.succ_zero_eq_one, Fin.cases_succ]
  rw [← unitCubeBiasClass_def, show (n_vec 0 : ℝ) = 1 by simp [n_vec], hn1_eq] at hfin1
  let x : ℝ := 1 + (n_src : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_gt : 2 * K ^ 2 / c_L ^ 2 < x := by
    have hceil := Nat.le_ceil (2 * K ^ 2 / c_L ^ 2); dsimp only [x, n_src]; push_cast; linarith
  have hsq_lt : (K * Real.sqrt (2 * x)) ^ 2 < (c_L * x) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hmul : 2 * K ^ 2 < x * c_L ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc_L)).mp hx_gt; nlinarith
  have hsqrt_lt : K * Real.sqrt (2 * x) < c_L * x := by
    by_contra! hge; linarith [pow_le_pow_left₀ (mul_pos hc_L hx_pos).le hge 2]
  have hlog_lt : 4200000 * Real.log (2 * x) < c_L * x := by
    let u : ℝ := Real.sqrt (2 * x)
    have hlog_u := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * x))
    have hlog_2x : Real.log (2 * x) < 2 * u := by
      rw [(Real.sq_sqrt (by positivity : 0 ≤ 2 * x)).symm, Real.log_pow, Nat.cast_ofNat]
      dsimp only [u]; linarith
    have hK_eq : (4200000 : ℝ) * (2 * u) = K * Real.sqrt (2 * x) := by dsimp only [K, u]; ring
    nlinarith
  rw [show 1400000 * (1 + 2 * (1 : ℝ)) * Real.log (2 * (1 +
    (n_src : ℝ)) / ((1 : ℕ) * (1 : ℝ) ^ 2)) =
    4200000 * Real.log (2 * x) by dsimp only [x]; norm_num] at hfin1
  exact ⟨n_src, hn_src, hfin1.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hc_L hx_pos)).mpr hlog_lt)⟩

/-- **Necessity of the standing target-noise assumption `d * τ ^ 2 / n₀ ≤ 1` in Theorem 8**:
`.source/JMLR-sections/setup_v3.tex:69` assumes globally that `τ` is fixed and
`d * τ ^ 2 / n₀ ≤ 1`, which strictly implies `τ ^ 2 ≤ n₀` (via
`standing_qual_implies_growingM_small_signal`). If this standing condition is dropped locally
at `d = 1, m = 2, n₀ = 1, Cτ = 1, τ = √(1 + 2 * n_src)` (violating `d * τ ^ 2 / n₀ ≤ 1`),
`intrinsicCost ≤ ENNReal.ofReal 8` holds uniformly in `n_src ≥ 1`, confirming that Theorem 8
cannot hold without carrying `d * τ ^ 2 / n₀ ≤ 1` (or `τ ^ 2 ≤ n₀`). -/
theorem growingM_large_tau_counterexample :
    (∀ n_src : ℕ, 1 ≤ n_src →
      intrinsicCost 1 2 (unitCubeBiasClass 2) (Fin.cases 1 (fun _ : Fin 2 ↦ n_src))
        (Real.sqrt (1 + 2 * (n_src : ℝ))) 1 ≤ ENNReal.ofReal 8) ∧
    ¬ ∃ c_L : ℝ, 0 < c_L ∧
      ∀ (d m n₀ n_src : ℕ), 1 ≤ d → 2 ≤ m → 1 ≤ n₀ → 1 ≤ n_src →
        ∀ (τ Cτ : ℝ), 0 < τ → 1 / 2 ≤ Cτ →
          ENNReal.ofReal (c_L * max
              ((((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
                min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))))
              (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * (n₀ : ℝ)))) ≤
            intrinsicCost d m (unitCubeBiasClass m)
              (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  refine ⟨fun n_src hn_src ↦ fixedM_large_tau_counterexample hn_src, ?_⟩
  rintro ⟨c_L, hc_L, hbound⟩
  let n_src : ℕ := Nat.ceil (16 / c_L) + 1
  have hn_src : 1 ≤ n_src := Nat.le_add_left 1 _
  have hlow := (hbound 1 2 1 n_src le_rfl le_rfl le_rfl hn_src
    (Real.sqrt (1 + 2 * (n_src : ℝ))) 1 (Real.sqrt_pos.mpr (by positivity)) (by norm_num)).trans
    (fixedM_large_tau_counterexample hn_src)
  have hns_real : 16 / c_L < (n_src : ℝ) := by
    have hceil := Nat.le_ceil (16 / c_L); push_cast [n_src]; linarith
  have hprod : 16 < c_L * (n_src : ℝ) := (div_lt_iff₀ hc_L).mp hns_real |>.trans_eq (mul_comm _ _)
  have hmax_ge : (n_src : ℝ) ≤ max
      (((((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (n_src : ℝ)) / ((1 : ℕ) : ℝ)) *
        min (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
          ((1 / (n_src : ℝ)) * Real.sqrt (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))))
      ((((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (n_src : ℝ)) / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) :=
    (by norm_num; linarith : (n_src : ℝ) ≤
      (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (n_src : ℝ)) / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))).trans
      (le_max_right _ _)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlow; nlinarith

private lemma high_dim_counterexample_point {k : ℕ} (hk : 2 ≤ k) :
    let d : ℕ := k; let m : ℕ := k ^ 2; let n₀ : ℕ := k; let n_src : ℕ := 1
    let τ : ℝ := Real.sqrt k
    τ ^ 2 = (n₀ : ℝ) ∧
      Real.sqrt k ≤ (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
        min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ∧
      intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ 1 ≤
        ENNReal.ofReal 12 := by
  intro d m n₀ n_src τ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hτ_sq : τ ^ 2 = (n₀ : ℝ) := Real.sq_sqrt hk_pos.le
  have hsqrt_le1 : Real.sqrt ((k : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (sq_pos_of_pos hk_pos)).mpr (by nlinarith))
  have hmin_eq : min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) = 1 / Real.sqrt k := by
    dsimp only [d, m, n₀, n_src]; push_cast
    rw [div_self hk_pos.ne', one_div_one, one_mul, min_eq_right hsqrt_le1,
      show (k : ℝ) / (k : ℝ) ^ 2 = (1 / Real.sqrt k) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne'],
      Real.sqrt_sq (by positivity)]
  have hterm1_ge : Real.sqrt k ≤ (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
      min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) := by
    rw [hmin_eq]; dsimp only [d, m, n₀, n_src]; push_cast
    have hdiv_ge : (k : ℝ) ≤ ((k : ℝ) + (k : ℝ) ^ 2 * 1) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; nlinarith
    exact ((mul_one_div (k : ℝ) (Real.sqrt k)).trans div_sqrt).symm.trans_le
      (mul_le_mul_of_nonneg_right hdiv_ge (by positivity))
  have hpool : intrinsicCost d m (unitCubeBiasClass m)
      (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ 1 ≤ ENNReal.ofReal 12 := by
    refine (allPooled_adaptationCost_unitCube_le (d := d) (m := m) (n₀ := n₀) (n_src := n_src)
      (by omega) (by omega) le_rfl (Real.sqrt_pos.mpr hk_pos) 1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hτ_sq, show max (4 * (1 : ℝ)) 1 = 4 by norm_num]; dsimp only [d, m, n₀, n_src]
    have hfrac : ((k : ℝ) + ((k ^ 2 : ℕ) : ℝ) * 1) / ((k : ℝ) * (k : ℝ)) ≤ 2 := by
      push_cast; rw [div_le_iff₀ (mul_pos hk_pos hk_pos)]; nlinarith
    linarith
  exact ⟨hτ_sq, hterm1_ge, hpool⟩

/-- **Necessity of the full standing condition `d * τ ^ 2 / n₀ ≤ 1` (not merely `τ ^ 2 ≤ n₀`)**:
for every `k ≥ 2`, taking `d = k, m = k^2, n₀ = k, n_src = 1, τ = √k, Cτ = 1` satisfies
`τ ^ 2 = n₀` (yet violates the global standing assumption `d * τ ^ 2 / n₀ ≤ 1` from
`setup_v3.tex:69`, since `d * τ ^ 2 / n₀ = k ≥ 2 > 1` and `τ = √k` scales with `k`). Here Term 1
is at least `√k`, yet `intrinsicCost ≤ ENNReal.ofReal 12`, showing `τ ^ 2 ≤ n₀` alone is strictly
weaker than `setup_v3.tex:69` and insufficient without
`τ ^ 2 * min (d / n₀) ((1 / n_src) * √(d / m)) ≤ 1`. -/
theorem growingM_fixed_tau_high_dim_counterexample :
    (∀ k : ℕ, 2 ≤ k →
      let d : ℕ := k; let m : ℕ := k ^ 2; let n₀ : ℕ := k; let n_src : ℕ := 1
      let τ : ℝ := Real.sqrt k
      τ ^ 2 = (n₀ : ℝ) ∧
        Real.sqrt k ≤ (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
          min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ∧
        intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ 1 ≤
          ENNReal.ofReal 12) ∧
    ¬ ∃ c_L : ℝ, 0 < c_L ∧
      ∀ (d m n₀ n_src : ℕ), 1 ≤ d → 2 ≤ m → 1 ≤ n₀ → 1 ≤ n_src →
        ∀ (τ Cτ : ℝ), 0 < τ → 1 / 2 ≤ Cτ → τ ^ 2 ≤ (n₀ : ℝ) →
          ENNReal.ofReal (c_L *
              ((((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / (d : ℝ)) *
                min ((d : ℝ) / (n₀ : ℝ))
                  ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))))) ≤
            intrinsicCost d m (unitCubeBiasClass m)
              (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  refine ⟨fun k hk ↦ high_dim_counterexample_point hk, ?_⟩
  rintro ⟨c_L, hc_L, hbound⟩
  let k : ℕ := Nat.ceil ((13 / c_L) ^ 2) + 2
  have hk : 2 ≤ k := Nat.le_add_left 2 _
  obtain ⟨hτ_sq, hterm1_ge, hpool⟩ := high_dim_counterexample_point hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlow := (hbound k (k ^ 2) k 1 (by omega) (by nlinarith) (by omega) le_rfl (Real.sqrt k) 1
    (Real.sqrt_pos.mpr hk_pos) (by norm_num) hτ_sq.le).trans hpool
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlow
  have hsqrt_gt : 13 / c_L < Real.sqrt k := sqrt_gt_of_sq_lt (by positivity) hk_pos.le (by
    have hceil := Nat.le_ceil ((13 / c_L) ^ 2); push_cast [k]; linarith)
  have hprod : 13 < c_L * Real.sqrt k := (div_lt_iff₀ hc_L).mp hsqrt_gt |>.trans_eq (mul_comm _ _)
  nlinarith

private lemma targetOnly_adaptationCost_unitCube_le {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ : ℝ} (hτ : 0 < τ) (Cτ : ℝ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ≤
      ENNReal.ofReal (max (4 * Cτ) 1 * (1 + (m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) := by
  intro n_vec
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hN_pos : 0 < (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by positivity
  refine (intrinsicCost_le (measurable_oracleSubsetWeightedEstimator n_vec {0})).trans
    (adaptationCost_le fun h _ ↦ ?_)
  have hr_pos := oracleRate_pos hd h (nat_le_fin_cases (m := m) hn₀ hn_src) hτ
  refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hr_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg ((le_max_right (4 * Cτ) 1).trans' zero_le_one)
    (by positivity))]
  refine iSup_le fun P ↦ ?_
  rw [transferSqRisk_eq_ofReal_transferRiskReal
    (integrable_norm_sub_sq_oracleSubsetWeightedEstimator P.2 {0})]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmse := oracleSubsetWeightedEstimator_transferRiskReal_le P.2
    ((mem_sourceSubsets_iff m {0}).mpr (Finset.mem_singleton_self 0))
  have hterm0 : oracleRateTerm d m h n_vec τ {0} = (d : ℝ) * τ ^ 2 / (n₀ : ℝ) := by
    rw [oracleRateTerm_def]
    have hsup : (insert 0 ({0} : Finset (Fin (m + 1)))).sup'
        (Finset.insert_nonempty 0 {0}) (padBias h) = 0 := by simp [padBias_zero]
    rw [hsup, zero_pow two_ne_zero, add_zero, Finset.sum_singleton]; simp [n_vec]
  have hr_ge : (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) ≤ oracleRate d m h n_vec τ := by
    have hsum_n : ∑ k : Fin (m + 1), (n_vec k : ℝ) = (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by
      rw [Fin.sum_univ_succ]; simp [n_vec, Finset.sum_const, nsmul_eq_mul]
    exact hsum_n ▸ oracleRate_ge_allPooled d m h (nat_le_fin_cases (m := m) hn₀ hn_src) τ
  have hratio_eq : (d : ℝ) * τ ^ 2 / (n₀ : ℝ) = (1 + (m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) *
      ((d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) := by
    field_simp [hn₀_pos.ne', hN_pos.ne']
  rw [hterm0, hratio_eq] at hmse
  have hcomb := mul_le_mul_of_nonneg_left hr_ge
    (by positivity : 0 ≤ 1 + (m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))
  exact hmse.trans ((mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring))

/-- **Necessity of carrying the standing transfer-relevant regime `n₀ ≪ m n` into Case (1) of
Corollary 13**:
`JMLR-sections/adapt-temp.tex:720` restricts the entire regime-implications subsection (and
Corollaries 11–12, from which Corollary 13 is deduced) to `n₀ ≪ m n`. At
`d = 2, n₀ = 100, n_src = 1, τ = 1, Cτ = 1, m = 20` (and scaled family `n₀ = 100 * k, m = 20 * k`),
`d * τ ^ 2 / n₀ ≤ 1`, `d ≤ n₀ / n_src`, and `m = 10 * d` all hold, yet `m * n_src ≤ n₀` (violating
`adapt-temp.tex:720`) and the target-only estimator gives `intrinsicCost ≤ ENNReal.ofReal 10`.
This proves that Case (1) of Corollary 13 (`growingM_implications_regime_bounds`) must carry the
standing assumption `n₀ ≪ m n` explicitly as `C₀ * n₀ ≤ m * n_src` alongside `C₀ * d ≤ m`. -/
theorem growingM_implications_boundary_counterexample :
    (let d : ℕ := 2; let m : ℕ := 20; let n₀ : ℕ := 100; let n_src : ℕ := 1
      let τ : ℝ := 1; let Cτ : ℝ := 1
      (d : ℝ) ≤ (n₀ : ℝ) / (n_src : ℝ) ∧ (m : ℝ) = 10 * (d : ℝ) ∧
        (m : ℝ) * (n_src : ℝ) ≤ (n₀ : ℝ) ∧ τ ^ 2 ≤ (n₀ : ℝ) ∧
        τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 ∧
        intrinsicCost d m (unitCubeBiasClass m)
          (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ ≤ ENNReal.ofReal 10) ∧
    ¬ ∃ c_L : ℝ, 0 < c_L ∧
      ∀ (d m n₀ n_src : ℕ), 1 ≤ d → 2 ≤ m → 1 ≤ n₀ → 1 ≤ n_src →
        (d : ℝ) ≤ (n₀ : ℝ) / (n_src : ℝ) →
        ∀ (τ Cτ C₀ : ℝ), 0 < τ → 1 / 2 ≤ Cτ → 0 < C₀ →
          τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 →
          τ ^ 2 ≤ (n₀ : ℝ) → C₀ * (d : ℝ) ≤ (m : ℝ) →
          ENNReal.ofReal (c_L * min C₀ (Real.sqrt C₀)) ≤
            intrinsicCost d m (unitCubeBiasClass m)
              (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  refine ⟨?_, ?_⟩
  · intro d m n₀ n_src τ Cτ
    have hα : τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
        ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 := by
      have hle := min_le_left ((2 : ℝ) / 100) ((1 / (1 : ℝ)) * Real.sqrt ((2 : ℝ) / 20))
      dsimp only [d, m, n₀, n_src, τ]; linarith
    have hcost : intrinsicCost d m (unitCubeBiasClass m)
        (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ ≤ ENNReal.ofReal 10 :=
      (targetOnly_adaptationCost_unitCube_le (d := 2) (m := 20) (n₀ := 100)
        (n_src := 1) (by decide) (by decide) le_rfl zero_lt_one 1).trans
        (ENNReal.ofReal_le_ofReal (by norm_num))
    exact ⟨by norm_num [d, n₀, n_src], by norm_num [d, m], by norm_num [m, n₀, n_src],
      by norm_num [τ, n₀], hα, hcost⟩
  · rintro ⟨c_L, hc_L, hbound⟩
    let k : ℕ := Nat.ceil ((11 / c_L) ^ 2) + 1
    have hk : 1 ≤ k := Nat.le_add_left 1 _
    let d : ℕ := 2; let m : ℕ := 20 * k; let n₀ : ℕ := 100 * k; let n_src : ℕ := 1
    let C₀ : ℝ := 10 * (k : ℝ)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hC₀_pos : 0 < C₀ := by positivity
    have hd_le : (d : ℝ) ≤ (n₀ : ℝ) / (n_src : ℝ) := by
      dsimp only [d, n₀, n_src]; norm_num; exact_mod_cast (by omega : 2 ≤ 100 * k)
    have hα : (1 : ℝ) ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
        ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 := by
      have hdiv : (d : ℝ) / (n₀ : ℝ) ≤ 1 := by
        dsimp only [d, n₀]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 2 ≤ 100 * k)
      linarith [min_le_left ((d : ℝ) / (n₀ : ℝ))
        ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)))]
    have hτ2 : (1 : ℝ) ^ 2 ≤ (n₀ : ℝ) := by
      dsimp only [n₀]; norm_num; exact_mod_cast (by omega : 1 ≤ 100 * k)
    have hm_ge : C₀ * (d : ℝ) ≤ (m : ℝ) := by dsimp only [C₀, d, m]; push_cast; linarith
    have hcost : intrinsicCost d m (unitCubeBiasClass m)
        (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) 1 1 ≤ ENNReal.ofReal 10 := by
      refine (targetOnly_adaptationCost_unitCube_le (d := d) (m := m) (n₀ := n₀) (n_src := n_src)
        (by decide) (by omega) le_rfl zero_lt_one 1).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [d, m, n₀, n_src]; push_cast
      rw [show (20 * (k : ℝ)) * 1 / (100 * (k : ℝ)) = 1 / 5 by field_simp [hk_pos.ne']; ring]
      norm_num
    have hlow := (hbound d m n₀ n_src (by decide) (by omega) (by omega) le_rfl hd_le 1 1 C₀
      zero_lt_one (by norm_num) hC₀_pos hα hτ2 hm_ge).trans hcost
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlow
    have hC₀_ge1 : 1 ≤ C₀ := by dsimp only [C₀]; exact_mod_cast (by omega : 1 ≤ 10 * k)
    rw [min_eq_right (Real.sqrt_le_iff.mpr ⟨hC₀_pos.le, by nlinarith⟩)] at hreal
    have hsqrt_gt : 11 / c_L < Real.sqrt C₀ := sqrt_gt_of_sq_lt (by positivity) hC₀_pos.le (by
      have hceil := Nat.le_ceil ((11 / c_L) ^ 2); dsimp only [C₀, k]; push_cast; linarith)
    have hprod : 11 < c_L * Real.sqrt C₀ :=
      (div_lt_iff₀ hc_L).mp hsqrt_gt |>.trans_eq (mul_comm _ _)
    linarith

/-- **Gaussian non-vacuity witness for growing-$m$ adaptation**: at
`d = 6, m = 12, n₀ = 4, n_src = 8, τ = 1, Cτ = 1`, all hypotheses of
`intrinsicCost_unitCubeBiasClass_ge`, `intrinsicCost_unitCubeBiasClass_transferRegime_ge`, and
`ModelSelection.intrinsicCost_unitCubeBiasClass_le` hold jointly with a concrete product
Gaussian distribution `P ∈ transferClass 6 12 h n_vec 1 1` and heterogeneous biases
`h k = if k.val < 6 then 0 else 1 / 2`, yielding explicit two-sided bounds on `intrinsicCost`. -/
theorem growingM_gaussian_witness :
    let d : ℕ := 6; let m : ℕ := 12; let n₀ : ℕ := 4; let n_src : ℕ := 8
    let τ : ℝ := 1; let Cτ : ℝ := 1
    let h : Fin m → ℝ := fun k ↦ if k.val < 6 then 0 else 1 / 2
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    let θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
      Fin.cases 0 (fun k : Fin m ↦
        if k.val < 6 then 0 else EuclideanSpace.single ⟨0, by decide⟩ (1 / 2 : ℝ))
    let P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun k ↦ multivariateGaussian (θ k)
        ((τ ^ 2 / (n_vec k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (1 ≤ d ∧ 2 ≤ m ∧ 1 ≤ n₀ ∧ 1 ≤ n_src ∧ n₀ ≤ m * n_src ∧ 0 < τ ∧ 1 / 2 ≤ Cτ ∧
      τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ)) ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 ∧
      τ ^ 2 ≤ (n₀ : ℝ)) ∧
      h ∈ unitCubeBiasClass m ∧ θ ∈ biasBall d m h ∧
      P ∈ transferClass d m h n_vec τ Cτ ∧ targetMean P = 0 ∧
      ENNReal.ofReal (1 / 1280 : ℝ) ≤ intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ∧
      intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ≤
        ENNReal.ofReal (24 * unsplitCostConst 1) := by
  intro d m n₀ n_src τ Cτ h n_vec θ P
  have hh : h ∈ unitCubeBiasClass m :=
    (mem_unitCubeBiasClass_iff m h).mpr fun k ↦ by dsimp only [h]; split_ifs <;> norm_num
  have hθ : θ ∈ biasBall d m h := by
    rw [mem_biasBall_iff]; intro k; dsimp only [θ, h]
    simp only [Fin.cases_succ, Fin.cases_zero]; split_ifs <;> simp [PiLp.norm_single]
  have hP := multivariateGaussian_pi_mem_transferClass hθ
    (by norm_num : (0 : ℝ) < τ) (by norm_num : (1 / 2 : ℝ) ≤ Cτ)
    (nat_le_fin_cases (m := 12) (by decide : 1 ≤ 4) (by decide : 1 ≤ 8))
  have hmean : targetMean P = 0 := by rw [targetMean_pi_gaussian_gm]; rfl
  have hα_small : τ ^ 2 * min ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ))) ≤ 1 := by
    have hsqrt_le : Real.sqrt ((d : ℝ) / (m : ℝ)) ≤ 1 :=
      Real.sqrt_le_one.mpr (by norm_num [d, m])
    have hmin_le := min_le_right ((d : ℝ) / (n₀ : ℝ))
      ((1 / (n_src : ℝ)) * Real.sqrt ((d : ℝ) / (m : ℝ)))
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le
      (by norm_num [n_src] : (0 : ℝ) ≤ 1 / (n_src : ℝ))
    norm_num [τ, n_src] at hmin_le hmul ⊢; linarith
  have hlow_raw := intrinsicCost_unitCubeBiasClass_transferRegime_ge (d := d) (m := m) (n₀ := n₀)
    (n_src := n_src) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < τ) (by norm_num : (1 / 2 : ℝ) ≤ Cτ) hα_small (by norm_num [τ, n₀])
  have hlow : ENNReal.ofReal (1 / 1280 : ℝ) ≤
      intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlow_raw
    have h4 : (4 : ℝ) ≤ (m : ℝ) * (n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)) := by
      norm_num [d, m, n₀, n_src]
    linarith [h4.trans ((le_max_right
      (min ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) (Real.sqrt ((m : ℝ) / (d : ℝ))))
      ((m : ℝ) * (n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)))).trans (le_max_left _ 1))]
  have hup_raw := intrinsicCost_unitCubeBiasClass_le (d := d) (m := m) (n₀ := n₀) (n_src := n_src)
    (by decide) (by decide) (by decide) (by decide) zero_lt_one zero_lt_one
  have hup : intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ≤
      ENNReal.ofReal (24 * unsplitCostConst 1) := by
    refine hup_raw.trans (ENNReal.ofReal_le_ofReal ?_)
    have hmin1 : min 1 ((m : ℝ) / (d : ℝ)) = 1 := min_eq_left (by norm_num [d, m])
    have hprod : (min 1 ((m : ℝ) / (d : ℝ))) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) = 24 := by
      rw [hmin1]; norm_num [m, n₀, n_src]
    rw [hprod, show max (24 : ℝ) 1 = 24 by norm_num]; exact (mul_comm _ _).le
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, zero_lt_one, by norm_num,
    hα_small, by norm_num [τ, n₀]⟩, hh, hθ, hP, hmean, hlow, hup⟩

end CounterexamplesAndWitness

end Papers.arxiv_2605_09471

end
