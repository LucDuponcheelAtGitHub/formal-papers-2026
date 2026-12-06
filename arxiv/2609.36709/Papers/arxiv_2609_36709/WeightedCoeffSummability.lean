module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.AbstractAnchoredSummability
public import Papers.arxiv_2609_36709.AbstractSummability
public import Papers.arxiv_2609_36709.CauchyLegendreBounds

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Weighted Legendre Coefficient Summability and Pointwise Expansion (`arXiv:2609.36709`)

Establishes the weighted summability and weighted/anchored $k$-term approximation theorems for
Legendre coefficients of $(\bm{b}, \varepsilon; \mathcal{Y})$-holomorphic functions, together with
pointwise convergence of the tensor Legendre series on the out-of-distribution hyperrectangle
$D_{\bm{\omega}}$:

- `extrapCondMain_strict_enlargement`: strict enlargement
  $\bm{\omega} < \bm{\omega}_{\mathrm{big}}$ preserving `ExtrapCondMain` and yielding an
  admissible Bernstein polyellipse strictly containing $D_{\bm{\omega}}$.
- `exists_uniform_weighted_coeff_envelope` and `weighted_summability_coeffics_1`: uniform weighted
  envelope and weighted Stechkin $k$-term decay (`thm:weighted-summability-coeffics-1`), using the
  repaired Cauchy coefficient bound (`norm_legCoeff_le_of_mem_UnitHoloBall`) and
  `exists_lp_majorant_of_cauchy_bound`.
- `weighted_summability_coeffics_2`: anchored weighted $s$-term decay under `ExtrapCondMonotone`
  (`thm:weighted-summability-coeffics-2`) via `exists_anchored_majorant_of_cauchy_bound` and
  `weightedLpwNorm_sub_truncSeq_anchoredStechkin_le`.
- `hasSum_legCoeff_tensorLegPoly_of_mem_UnitHoloBall`: pointwise unconditional summability
  $\sum_{\bm{n} \in \mathcal{F}} c_{\bm{n}}(f) \Psi_{\bm{n}}(\bm{x}) = f(\bm{x})$ on every
  $\bm{x} \in D_{\bm{\omega}}$ via $L^2(\varrho; \mathcal{Y})$ completeness, finite-coordinate
  analytic continuation across Bernstein ellipses, and continuity along coordinate truncations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (`§A.2`, Theorems
`thm:weighted-summability-coeffics-1` and `thm:weighted-summability-coeffics-2`).
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

@[expose] public section

/-! ### 1. Strict Enlargement Under `ExtrapCondMain` -/

section StrictEnlargement

private lemma joukowskyReal_strictMono {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) :
    (u + u⁻¹) / 2 < (v + v⁻¹) / 2 := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hv0 : 0 < v := hu0.trans huv
  have huv1 : 1 < u * v := by nlinarith
  have hdiff : (v + v⁻¹) / 2 - (u + u⁻¹) / 2 = (v - u) * (u * v - 1) / (2 * u * v) := by
    field_simp [hu0.ne', hv0.ne']
    ring
  have hpos : 0 < (v - u) * (u * v - 1) / (2 * u * v) :=
    div_pos (mul_pos (sub_pos.mpr huv) (sub_pos.mpr huv1)) (by positivity)
  linarith

/-- Under `ExtrapCondMain b ω ε p`, there exists a strictly larger coordinate bound
`ω_big > ω` that still satisfies `ExtrapCondMain b ω_big ε p`, makes `zeta ∘ ω_big` admissible
for `b, ε`, and embeds `[-ω j, ω j]` inside the open Bernstein ellipse
`Complex.bernsteinEllipse (zeta (ω_big j))` for every `j`. -/
theorem extrapCondMain_strict_enlargement {b ω : ℕ → ℝ} {ε p : ℝ}
    (hcond : ExtrapCondMain b ω ε p) :
    ∃ ω_big : ℕ → ℝ,
      (∀ j, ω j < ω_big j) ∧
      (∀ j, 1 < ω_big j) ∧
      (∀ j, 1 < zeta (ω_big j)) ∧
      ExtrapCondMain b ω_big ε p ∧
      IsAdmissibleRho b ε (fun j ↦ zeta (ω_big j)) ∧
      ∀ j, ∀ t ∈ Set.Icc (-ω j) (ω j),
        (t : ℂ) ∈ Complex.bernsteinEllipse (zeta (ω_big j)) := by
  rcases extrapCondMain_iff.mp hcond with
    ⟨hp0, hp1, hε, hb, hω, hbr_lp, hbr_l1_sum, hbr_l1_lt⟩
  let α : ℝ := 2 / p - 1
  have hα_gt1 : 1 < α := by
    dsimp only [α]
    have h2p : 2 < 2 / p := by rw [lt_div_iff₀ hp0]; linarith
    linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  let gap : ℝ := ε - ∑' i : ℕ, b i * (extrapScale ω p i - 1)
  have hgap_pos : 0 < gap := sub_pos.mpr hbr_l1_lt
  let t : ℕ → ℝ := fun j ↦ gap / (2 : ℝ) ^ (j + 2)
  have ht_pos : ∀ j, 0 < t j := fun j ↦ div_pos hgap_pos (by positivity)
  let s_big : ℕ → ℝ := fun j ↦ (extrapScale ω p j + t j / (b j + 1)) ^ (1 / α)
  let ω_big : ℕ → ℝ := fun j ↦ (s_big j + (s_big j)⁻¹) / 2
  have hζ_lt_s : ∀ j, zeta (ω j) < s_big j := fun j ↦ by
    have hζ1 : 1 ≤ zeta (ω j) := one_le_zeta (hω j)
    have hζ0 : 0 < zeta (ω j) := zero_lt_one.trans_le hζ1
    have hexp_inv : (extrapScale ω p j) ^ (1 / α) = zeta (ω j) := by
      rw [extrapScale_def, ← Real.rpow_mul hζ0.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one]
    have hadd_pos : 0 < t j / (b j + 1) := div_pos (ht_pos j) (by linarith [hb j])
    have hscale_nn : 0 ≤ extrapScale ω p j := by
      rw [extrapScale_def]; exact Real.rpow_nonneg hζ0.le _
    rw [← hexp_inv]
    exact Real.rpow_lt_rpow hscale_nn (lt_add_of_pos_right _ hadd_pos) (one_div_pos.mpr hα_pos)
  have hs_gt1 : ∀ j, 1 < s_big j := fun j ↦ (one_le_zeta (hω j)).trans_lt (hζ_lt_s j)
  have hω_lt : ∀ j, ω j < ω_big j := fun j ↦ by
    rw [← joukowskyReal_zeta (hω j)]
    exact joukowskyReal_strictMono (one_le_zeta (hω j)) (hζ_lt_s j)
  have hω_gt1 : ∀ j, 1 < ω_big j := fun j ↦ (hω j).trans_lt (hω_lt j)
  have hζ_eq : ∀ j, zeta (ω_big j) = s_big j := fun j ↦
    zeta_joukowskyReal (hs_gt1 j).le
  have hζ_gt1 : ∀ j, 1 < zeta (ω_big j) := fun j ↦ (hζ_eq j).symm ▸ hs_gt1 j
  have hscale_big : ∀ j, extrapScale ω_big p j = extrapScale ω p j + t j / (b j + 1) := fun j ↦ by
    rw [extrapScale_def, hζ_eq j]
    have hbase_nn : 0 ≤ extrapScale ω p j + t j / (b j + 1) := by
      have hscale_nn : 0 ≤ extrapScale ω p j := by
        rw [extrapScale_def]; exact Real.rpow_nonneg (zeta_pos (hω j)).le _
      exact add_nonneg hscale_nn (div_nonneg (ht_pos j).le (by linarith [hb j]))
    dsimp only [s_big]
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hbt_le : ∀ j, b j * (t j / (b j + 1)) ≤ t j := fun j ↦ by
    have hb1 : 0 < b j + 1 := by linarith [hb j]
    have hfrac : b j / (b j + 1) ≤ 1 := (div_le_one hb1).mpr (by linarith)
    calc b j * (t j / (b j + 1)) = (b j / (b j + 1)) * t j := by ring
      _ ≤ 1 * t j := mul_le_mul_of_nonneg_right hfrac (ht_pos j).le
      _ = t j := one_mul _
  have ht_eq : ∀ j, t j = (gap / 4) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    dsimp only [t]
    rw [pow_add, pow_two]
    simp only [one_div, inv_pow]
    ring
  have ht_summ : Summable t := by
    have heq : t = fun j ↦ (gap / 4) * (1 / 2 : ℝ) ^ j := funext ht_eq
    rw [heq]
    exact summable_geometric_two.mul_left _
  have ht_tsum : ∑' j : ℕ, t j = gap / 2 := by
    have heq : t = fun j ↦ (gap / 4) * (1 / 2 : ℝ) ^ j := funext ht_eq
    rw [heq, tsum_mul_left, tsum_geometric_two]
    ring
  have htp_summ : Summable (fun j : ℕ ↦ (t j) ^ p) := by
    have heq : (fun j : ℕ ↦ (t j) ^ p) =
        fun j ↦ (gap / 4) ^ p * ((1 / 2 : ℝ) ^ p) ^ j := by
      ext j
      rw [ht_eq j, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((1 / 2 : ℝ)) j, ← Real.rpow_mul (by norm_num),
        mul_comm (j : ℝ) p, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [heq]
    have hr_nn : 0 ≤ (1 / 2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    have hr_lt : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp0
    exact (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hbig_lp : InLpSeq p (fun j ↦ b j * extrapScale ω_big p j) := by
    rw [inLpSeq_iff]
    refine ((inLpSeq_iff.mp hbr_lp).add htp_summ).of_nonneg_of_le
      (fun j ↦ Real.rpow_nonneg (abs_nonneg _) p) fun j ↦ ?_
    have h1_nn : 0 ≤ b j * extrapScale ω p j := by
      rw [extrapScale_def]
      exact mul_nonneg (hb j) (Real.rpow_nonneg (zeta_pos (hω j)).le _)
    have h2_nn : 0 ≤ b j * (t j / (b j + 1)) :=
      mul_nonneg (hb j) (div_nonneg (ht_pos j).le (by linarith [hb j]))
    have hsum_eq : b j * extrapScale ω_big p j =
        b j * extrapScale ω p j + b j * (t j / (b j + 1)) := by
      rw [hscale_big j]; ring
    rw [hsum_eq, abs_of_nonneg (add_nonneg h1_nn h2_nn)]
    calc (b j * extrapScale ω p j + b j * (t j / (b j + 1))) ^ p
      _ ≤ (b j * extrapScale ω p j + t j) ^ p :=
          Real.rpow_le_rpow (add_nonneg h1_nn h2_nn) (add_le_add_right (hbt_le j) _) hp0.le
      _ ≤ (b j * extrapScale ω p j) ^ p + (t j) ^ p :=
          Real.rpow_add_le_add_rpow h1_nn (ht_pos j).le hp0.le hp1.le
      _ = |b j * extrapScale ω p j| ^ p + (t j) ^ p := by rw [abs_of_nonneg h1_nn]
  have hbt_summ : Summable (fun j : ℕ ↦ b j * (t j / (b j + 1))) :=
    ht_summ.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hb j) (div_nonneg (ht_pos j).le (by linarith [hb j]))) hbt_le
  have hbig_l1_summ : Summable (fun j : ℕ ↦ b j * (extrapScale ω_big p j - 1)) := by
    have heq : (fun j : ℕ ↦ b j * (extrapScale ω_big p j - 1)) =
        fun j ↦ b j * (extrapScale ω p j - 1) + b j * (t j / (b j + 1)) := by
      ext j; rw [hscale_big j]; ring
    rw [heq]
    exact hbr_l1_sum.add hbt_summ
  have hbig_l1_lt : (∑' j : ℕ, b j * (extrapScale ω_big p j - 1)) < ε := by
    have heq : (fun j : ℕ ↦ b j * (extrapScale ω_big p j - 1)) =
        fun j ↦ b j * (extrapScale ω p j - 1) + b j * (t j / (b j + 1)) := by
      ext j; rw [hscale_big j]; ring
    rw [heq, hbr_l1_sum.tsum_add hbt_summ]
    have hbt_tsum : (∑' j : ℕ, b j * (t j / (b j + 1))) ≤ gap / 2 :=
      (hbt_summ.tsum_le_tsum hbt_le ht_summ).trans_eq ht_tsum
    dsimp only [gap] at hbt_tsum hgap_pos
    linarith
  have hcond_big : ExtrapCondMain b ω_big ε p :=
    extrapCondMain_iff.mpr
      ⟨hp0, hp1, hε, hb, fun j ↦ (hω_gt1 j).le, hbig_lp, hbig_l1_summ, hbig_l1_lt⟩
  have hadm_big : IsAdmissibleRho b ε (fun j ↦ zeta (ω_big j)) := by
    rw [isAdmissibleRho_iff]
    have hterm_le : ∀ j : ℕ,
        ((zeta (ω_big j) + (zeta (ω_big j))⁻¹) / 2 - 1) * b j ≤
          b j * (extrapScale ω_big p j - 1) := fun j ↦ by
      rw [joukowskyReal_zeta (hω_gt1 j).le]
      have hω_le_ζ : ω_big j ≤ zeta (ω_big j) := self_le_zeta (ω_big j)
      have hζ_le_scale : zeta (ω_big j) ≤ extrapScale ω_big p j := by
        rw [extrapScale_def]
        conv_lhs => rw [← Real.rpow_one (zeta (ω_big j))]
        exact Real.rpow_le_rpow_of_exponent_le (hζ_gt1 j).le hα_gt1.le
      nlinarith [hb j]
    have hterm_nn : ∀ j : ℕ, 0 ≤ ((zeta (ω_big j) + (zeta (ω_big j))⁻¹) / 2 - 1) * b j :=
      fun j ↦ by
        rw [joukowskyReal_zeta (hω_gt1 j).le]
        exact mul_nonneg (by linarith [hω_gt1 j]) (hb j)
    have hadm_sum : Summable (fun j ↦ ((zeta (ω_big j) + (zeta (ω_big j))⁻¹) / 2 - 1) * b j) :=
      hbig_l1_summ.of_nonneg_of_le hterm_nn hterm_le
    refine ⟨fun j ↦ (hζ_gt1 j).le, hadm_sum, ?_⟩
    exact (hadm_sum.tsum_le_tsum hterm_le hbig_l1_summ).trans hbig_l1_lt.le
  refine ⟨ω_big, hω_lt, hω_gt1, hζ_gt1, hcond_big, hadm_big, fun j t ht ↦ ?_⟩
  rw [Complex.mem_bernsteinEllipse_iff (hζ_gt1 j), Complex.bernsteinSemiMajor_def,
    joukowskyReal_zeta (hω_gt1 j).le]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  have hω_pos : 0 < ω_big j := zero_lt_one.trans (hω_gt1 j)
  have ht_abs : |t| ≤ ω j := abs_le.mpr ht
  have ht_lt : t ^ 2 < (ω_big j) ^ 2 := by
    rw [← sq_abs t]
    exact pow_lt_pow_left₀ (ht_abs.trans_lt (hω_lt j)) (abs_nonneg t) two_ne_zero
  rw [div_pow, div_lt_one (sq_pos_of_pos hω_pos)]
  exact ht_lt

end StrictEnlargement

/-! ### 2. Uniform Envelope and Weighted/Anchored Summability Theorems -/

section WeightedCoeffSummabilityTheorems

private noncomputable def cauchyXi (t : ℝ) : ℝ := 2 * t / (t - 1)

private lemma cauchyXi_nonneg : ∀ t : ℝ, 1 < t → 0 ≤ cauchyXi t := fun t ht ↦
  div_nonneg (by linarith) (by linarith)

private lemma continuousOn_cauchyXi : ContinuousOn cauchyXi (Set.Ioi 1) :=
  (continuousOn_const.mul continuousOn_id).div (continuousOn_id.sub continuousOn_const)
    fun _ ht ↦ sub_ne_zero.mpr (ne_of_gt ht)

private lemma cauchyXi_bdd : ∃ R M : ℝ, 1 < R ∧ ∀ t ≥ R, cauchyXi t ≤ M := by
  refine ⟨2, 4, by norm_num, fun t ht ↦ ?_⟩
  dsimp only [cauchyXi]
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The constant radius vector `ρ ≡ 1` is always admissible whenever `ε > 0`. -/
theorem isAdmissibleRho_one {b : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    IsAdmissibleRho b ε (fun _ ↦ 1) := by
  rw [isAdmissibleRho_iff]
  refine ⟨fun _ ↦ le_rfl, ?_, ?_⟩ <;> simp [hε.le]

private lemma extrapScale_ge_one {ω : ℕ → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hω : ∀ j, 1 ≤ ω j) (j : ℕ) : 1 ≤ extrapScale ω p j := by
  rw [extrapScale_def]
  have h2p : 0 ≤ 2 / p - 1 := by
    have : 2 < 2 / p := by rw [lt_div_iff₀ hp0]; linarith
    linarith
  exact Real.one_le_rpow (one_le_zeta (hω j)) h2p

private lemma weighted_legCoeff_satisfies_cauchy_bound
    {b ω : ℕ → ℝ} {ε p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hω : ∀ j, 1 ≤ ω j)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b ε Y) :
    let d : (ℕ →₀ ℕ) → ℝ := fun n ↦ (oodWeight ω n) ^ (2 / p - 1) * ‖legCoeff f n‖
    |d 0| ≤ 2 ∧
      ∀ (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ), n ≠ 0 → IsAdmissibleRho b ε ρ →
        (∀ k ∈ n.support, 1 < ρ k) →
        |d n| ≤ ∏ k ∈ n.support,
          cauchyXi (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (extrapScale ω p k) ^ (n k) *
            ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / p - 1 / 2) := by
  intro d
  have hd_nn : ∀ n : ℕ →₀ ℕ, 0 ≤ d n := fun n ↦
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_oodWeight hω n)) _) (norm_nonneg _)
  have hbd_gen : ∀ (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ), IsAdmissibleRho b ε ρ →
      (∀ k ∈ n.support, 1 < ρ k) →
      |d n| ≤ ∏ k ∈ n.support,
        cauchyXi (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (extrapScale ω p k) ^ (n k) *
          ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / p - 1 / 2) := by
    intro n ρ hρ hn
    rw [abs_of_nonneg (hd_nn n)]
    have hcauchy := norm_legCoeff_le_of_mem_UnitHoloBall hf hρ n hn
    have h2p_pos : 0 < 2 / p - 1 := by
      have : 2 < 2 / p := by rw [lt_div_iff₀ hp0]; linarith
      linarith
    have hweight_pow : (oodWeight ω n) ^ (2 / p - 1) =
        ∏ k ∈ n.support,
          (extrapScale ω p k) ^ (n k) * ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / p - 1 / 2) := by
      rw [oodWeight_def, ← Real.finsetProd_rpow _ _ (fun k _ ↦ by
        exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (zeta_pos (hω k)).le _))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsq_nn : 0 ≤ Real.sqrt (2 * (n k : ℝ) + 1) := Real.sqrt_nonneg _
      have hζ_nn : 0 ≤ zeta (ω k) := (zeta_pos (hω k)).le
      have hpow_nn : 0 ≤ (zeta (ω k)) ^ (n k) := pow_nonneg hζ_nn _
      rw [Real.mul_rpow hsq_nn hpow_nn, mul_comm]
      congr 1
      · rw [extrapScale_def, ← Real.rpow_natCast (zeta (ω k)) (n k),
          ← Real.rpow_mul hζ_nn, mul_comm ((n k : ℝ)) (2 / p - 1),
          Real.rpow_mul hζ_nn, Real.rpow_natCast]
      · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
    calc (oodWeight ω n) ^ (2 / p - 1) * ‖legCoeff f n‖
      _ ≤ (∏ k ∈ n.support,
              (extrapScale ω p k) ^ (n k) * ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / p - 1 / 2)) *
            (∏ k ∈ n.support, (2 * ρ k / (ρ k - 1)) * (ρ k) ^ (-(n k : ℤ))) :=
          mul_le_mul hweight_pow.le hcauchy (norm_nonneg _)
            (Finset.prod_nonneg fun k _ ↦
              mul_nonneg (pow_nonneg (zero_le_one.trans (extrapScale_ge_one hp0 hp1 hω k)) _)
                (by positivity))
      _ = ∏ k ∈ n.support,
            cauchyXi (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (extrapScale ω p k) ^ (n k) *
              ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / p - 1 / 2) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          dsimp only [cauchyXi]
          ring
  refine ⟨?_, fun n ρ _ hρ hn ↦ hbd_gen n ρ hρ hn⟩
  have h0 := hbd_gen 0 (fun _ ↦ 1) (isAdmissibleRho_one hε) fun _ hk ↦ by simp at hk
  simp only [Finsupp.support_zero, Finset.prod_empty] at h0
  linarith

/-- Uniform weighted $\ell^p_{\bm{w}}$-envelope for Legendre coefficients of all functions in
`UnitHoloBall b ε Y` across arbitrary complete normed spaces `Y`. -/
theorem exists_uniform_weighted_coeff_envelope {b ω : ℕ → ℝ} {ε p : ℝ}
    (hcond : ExtrapCondMain b ω ε p) :
    ∃ e : (ℕ →₀ ℕ) → ℝ,
      (∀ n, 0 ≤ e n) ∧
      InWeightedLpw p (oodWeight ω) e ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
        ∀ n : ℕ →₀ ℕ, ‖legCoeff f n‖ ≤ e n := by
  rcases extrapCondMain_iff.mp hcond with
    ⟨hp0, hp1, hε, hb, hω, hbr_lp, hbr_l1_sum, hbr_l1_lt⟩
  have hγ : 0 < 1 / p - 1 / 2 := by
    have h1p : 1 < 1 / p := one_lt_one_div hp0 hp1
    linarith
  obtain ⟨B, hB_nn, hB_sum, hB_bd⟩ := exists_lp_majorant_of_cauchy_bound
    hp0 hp1 hε (by norm_num : (0 : ℝ) < 2) hγ
    cauchyXi_nonneg continuousOn_cauchyXi cauchyXi_bdd
    (extrapScale_ge_one hp0 hp1 hω) hb hbr_lp hbr_l1_sum hbr_l1_lt
  let e : (ℕ →₀ ℕ) → ℝ := fun n ↦ B n * (oodWeight ω n) ^ (1 - 2 / p)
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦
    mul_nonneg (hB_nn n) (Real.rpow_nonneg (zero_le_one.trans (one_le_oodWeight hω n)) _)
  have he_lpw : InWeightedLpw p (oodWeight ω) e := by
    rw [inWeightedLpw_iff]
    have heq : (fun n : ℕ →₀ ℕ ↦ oodWeight ω n ^ (2 - p) * ‖e n‖ ^ p) = fun n ↦ B n ^ p := by
      ext n
      have hw_pos : 0 < oodWeight ω n := zero_lt_one.trans_le (one_le_oodWeight hω n)
      rw [Real.norm_eq_abs, abs_of_nonneg (he_nn n)]
      dsimp only [e]
      rw [Real.mul_rpow (hB_nn n) (Real.rpow_nonneg hw_pos.le _), ← Real.rpow_mul hw_pos.le]
      calc oodWeight ω n ^ (2 - p) * (B n ^ p * oodWeight ω n ^ ((1 - 2 / p) * p))
        _ = (oodWeight ω n ^ (2 - p) * oodWeight ω n ^ ((1 - 2 / p) * p)) * B n ^ p := by ring
        _ = oodWeight ω n ^ (2 - p + (1 - 2 / p) * p) * B n ^ p := by
            rw [← Real.rpow_add hw_pos]
        _ = oodWeight ω n ^ (0 : ℝ) * B n ^ p := by
            congr 2; field_simp [hp0.ne']; ring
        _ = B n ^ p := by rw [Real.rpow_zero, one_mul]
    rw [heq]
    exact hB_sum
  refine ⟨e, he_nn, he_lpw, fun {Y} _ _ _ {f} hf n ↦ ?_⟩
  have hd := weighted_legCoeff_satisfies_cauchy_bound hp0 hp1 hε hω hf
  have hdn : (oodWeight ω n) ^ (2 / p - 1) * ‖legCoeff f n‖ ≤ B n := by
    have hd_abs := hB_bd _ hd.1 hd.2 n
    have hnn : 0 ≤ (oodWeight ω n) ^ (2 / p - 1) * ‖legCoeff f n‖ :=
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_oodWeight hω n)) _) (norm_nonneg _)
    simpa only [abs_of_nonneg hnn] using hd_abs
  have hw_pos : 0 < oodWeight ω n := zero_lt_one.trans_le (one_le_oodWeight hω n)
  have hmul := mul_le_mul_of_nonneg_left hdn (Real.rpow_nonneg hw_pos.le (1 - 2 / p))
  have hexp : oodWeight ω n ^ (1 - 2 / p) * (oodWeight ω n ^ (2 / p - 1) * ‖legCoeff f n‖) =
      ‖legCoeff f n‖ := by
    rw [← mul_assoc, ← Real.rpow_add hw_pos, show (1 - 2 / p) + (2 / p - 1) = (0 : ℝ) by ring,
      Real.rpow_zero, one_mul]
  calc ‖legCoeff f n‖
    _ = oodWeight ω n ^ (1 - 2 / p) * (oodWeight ω n ^ (2 / p - 1) * ‖legCoeff f n‖) :=
        hexp.symm
    _ ≤ oodWeight ω n ^ (1 - 2 / p) * B n := hmul
    _ = e n := by dsimp only [e]; ring

/-- **Weighted summability and weighted $k$-term approximation with exponential weights**
(`arXiv_supplement_renamed.tex`, Theorem `thm:weighted-summability-coeffics-1`): under
`ExtrapCondMain b ω ε p`, there exist `C ≥ 0` and, for every `k > 0`, a finite index set `S`
depending only on `(b, ω, ε, p, k)` with `|S|_{w} ≤ k` such that every `f ∈ UnitHoloBall b ε Y`
has `legCoeff f ∈ ℓ^p_w(F; Y)` with `‖c(f)‖_{p, w} ≤ C` and
`‖c(f) - c(f)_S‖_{q, w} ≤ C k^{1/q - 1/p}` for all `q ≥ p`. -/
theorem weighted_summability_coeffics_1 {b ω : ℕ → ℝ} {ε p : ℝ}
    (hcond : ExtrapCondMain b ω ε p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℝ), 0 < k →
        ∃ S : Finset (ℕ →₀ ℕ),
          weightedCard (oodWeight ω) S ≤ k ∧
          ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
            {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
            InWeightedLpw p (oodWeight ω) (legCoeff f) ∧
            weightedLpwNorm p (oodWeight ω) (legCoeff f) ≤ C ∧
            ∀ (q : ℝ), p ≤ q →
              InWeightedLpw q (oodWeight ω) (legCoeff f - truncSeq S (legCoeff f)) ∧
              weightedLpwNorm q (oodWeight ω) (legCoeff f - truncSeq S (legCoeff f)) ≤
                C * k ^ (1 / q - 1 / p) := by
  have hp0 : 0 < p := hcond.1
  have hω : ∀ j, 1 ≤ ω j := hcond.2.2.2.2.1
  have hw1 : ∀ n : ℕ →₀ ℕ, 1 ≤ oodWeight ω n := one_le_oodWeight hω
  have hw0 : ∀ n : ℕ →₀ ℕ, 0 ≤ oodWeight ω n := fun n ↦ zero_le_one.trans (hw1 n)
  obtain ⟨e, he_nn, he_lpw, he_bd⟩ := exists_uniform_weighted_coeff_envelope hcond
  refine ⟨weightedLpwNorm p (oodWeight ω) e,
    weightedLpwNorm_nonneg p (oodWeight ω) e hw0, fun k hk ↦ ?_⟩
  refine ⟨weightedStechkinFinset p (oodWeight ω) e k,
    weightedStechkinFinset_weightedCard_le hp0 hw1 he_lpw hk, fun {Y} _ _ _ {f} hf ↦ ?_⟩
  have hc_lpw : InWeightedLpw p (oodWeight ω) (legCoeff f) :=
    (weightedStechkin_envelope_bound hp0 le_rfl hw1 he_nn he_lpw hk (he_bd hf)).2.1
  have hc_norm_le : weightedLpwNorm p (oodWeight ω) (legCoeff f) ≤
      weightedLpwNorm p (oodWeight ω) e := by
    rw [weightedLpwNorm_def, weightedLpwNorm_def]
    have hterm_le : ∀ n : ℕ →₀ ℕ,
        oodWeight ω n ^ (2 - p) * ‖legCoeff f n‖ ^ p ≤
          oodWeight ω n ^ (2 - p) * ‖e n‖ ^ p := fun n ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hw0 n) _)
      rw [Real.norm_eq_abs, abs_of_nonneg (he_nn n)]
      exact Real.rpow_le_rpow (norm_nonneg _) (he_bd hf n) hp0.le
    exact Real.rpow_le_rpow (tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (hw0 n) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (hc_lpw.tsum_le_tsum hterm_le he_lpw) (one_div_nonneg.mpr hp0.le)
  refine ⟨hc_lpw, hc_norm_le, fun q hpq ↦ ?_⟩
  have hst := weightedStechkin_envelope_bound hp0 hpq hw1 he_nn he_lpw hk (he_bd hf)
  exact ⟨hst.2.2.1, hst.2.2.2⟩

/-- **Weighted summability and anchored $s$-term approximation with exponential weights**
(`arXiv_supplement_renamed.tex`, Theorem `thm:weighted-summability-coeffics-2`): under
`ExtrapCondMonotone b ω ε p`, there exist `C ≥ 0` and, for every `s : ℕ` with `1 ≤ s`, an
anchored index set `S` depending only on `(b, ω, ε, p, s)` with `S.card ≤ s` such that every
`f ∈ UnitHoloBall b ε Y` satisfies `legCoeff f ∈ ℓ^p_w(F; Y)` with `‖c(f)‖_{p, w} ≤ C` and
`‖c(f) - c(f)_S‖_{q, w} ≤ C s^{1/q - 1/p}` for all `q ≥ p`. -/
theorem weighted_summability_coeffics_2 {b ω : ℕ → ℝ} {ε p : ℝ}
    (hcond : ExtrapCondMonotone b ω ε p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (s : ℕ), 1 ≤ s →
        ∃ S : Finset (ℕ →₀ ℕ),
          IsAnchoredIndexSet (S : Set (ℕ →₀ ℕ)) ∧
          S.card ≤ s ∧
          ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
            {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
            InWeightedLpw p (oodWeight ω) (legCoeff f) ∧
            weightedLpwNorm p (oodWeight ω) (legCoeff f) ≤ C ∧
            ∀ (q : ℝ), p ≤ q →
              InWeightedLpw q (oodWeight ω) (legCoeff f - truncSeq S (legCoeff f)) ∧
              weightedLpwNorm q (oodWeight ω) (legCoeff f - truncSeq S (legCoeff f)) ≤
                C * (s : ℝ) ^ (1 / q - 1 / p) := by
  rcases extrapCondMonotone_iff.mp hcond with
    ⟨hp0, hp1, hε, hb, hω, hbr_mon, hbr_l1_sum, hbr_l1_lt⟩
  have hγ : 0 < 1 / p - 1 / 2 := by
    have h1p : 1 < 1 / p := one_lt_one_div hp0 hp1
    linarith
  obtain ⟨B, hB_nn, hB_anch, hB_sum, hB_bd⟩ := exists_anchored_majorant_of_cauchy_bound
    hp0 hp1 hε (by norm_num : (0 : ℝ) < 2) hγ
    cauchyXi_nonneg continuousOn_cauchyXi cauchyXi_bdd
    (extrapScale_ge_one hp0 hp1 hω) hb hbr_mon hbr_l1_sum hbr_l1_lt
  have hw1 : ∀ n : ℕ →₀ ℕ, 1 ≤ oodWeight ω n := one_le_oodWeight hω
  have hw0 : ∀ n : ℕ →₀ ℕ, 0 ≤ oodWeight ω n := fun n ↦ zero_le_one.trans (hw1 n)
  let C : ℝ := (∑' n : ℕ →₀ ℕ, B n ^ p) ^ (1 / p)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (hB_nn n) p) _
  refine ⟨C, hC_nn, fun s hs ↦ ?_⟩
  let S : Finset (ℕ →₀ ℕ) := anchoredStechkinFinset p B s
  refine ⟨S, isAnchoredIndexSet_anchoredStechkinFinset hp0 hB_nn hB_anch hB_sum s,
    card_anchoredStechkinFinset_le hp0 hB_nn hB_sum s, fun {Y} _ _ _ {f} hf ↦ ?_⟩
  have hbd_c : ∀ n : ℕ →₀ ℕ, ‖legCoeff f n‖ ≤ oodWeight ω n ^ (1 - 2 / p) * B n := fun n ↦ by
    have hd := weighted_legCoeff_satisfies_cauchy_bound hp0 hp1 hε hω hf
    have hdn : (oodWeight ω n) ^ (2 / p - 1) * ‖legCoeff f n‖ ≤ B n := by
      have hd_abs := hB_bd _ hd.1 hd.2 n
      have hnn : 0 ≤ (oodWeight ω n) ^ (2 / p - 1) * ‖legCoeff f n‖ :=
        mul_nonneg (Real.rpow_nonneg (hw0 n) _) (norm_nonneg _)
      simpa only [abs_of_nonneg hnn] using hd_abs
    have hw_pos : 0 < oodWeight ω n := zero_lt_one.trans_le (hw1 n)
    have hmul := mul_le_mul_of_nonneg_left hdn (Real.rpow_nonneg hw_pos.le (1 - 2 / p))
    have hexp : oodWeight ω n ^ (1 - 2 / p) * (oodWeight ω n ^ (2 / p - 1) * ‖legCoeff f n‖) =
        ‖legCoeff f n‖ := by
      rw [← mul_assoc, ← Real.rpow_add hw_pos, show (1 - 2 / p) + (2 / p - 1) = (0 : ℝ) by ring,
        Real.rpow_zero, one_mul]
    exact hexp ▸ hmul
  have hst0 :=
    weightedLpwNorm_sub_truncSeq_anchoredStechkin_le hp0 le_rfl hw1 hB_nn hB_anch hB_sum hbd_c hs
  have hc_lpw : InWeightedLpw p (oodWeight ω) (legCoeff f) := hst0.2.2.1
  have hc_norm_le : weightedLpwNorm p (oodWeight ω) (legCoeff f) ≤ C := by
    rw [weightedLpwNorm_def]
    have hterm_le : ∀ n : ℕ →₀ ℕ, oodWeight ω n ^ (2 - p) * ‖legCoeff f n‖ ^ p ≤ B n ^ p :=
      fun n ↦ by
        have hw_pos : 0 < oodWeight ω n := zero_lt_one.trans_le (hw1 n)
        have hpow := Real.rpow_le_rpow (norm_nonneg _) (hbd_c n) hp0.le
        rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) (hB_nn n),
          ← Real.rpow_mul hw_pos.le] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hw_pos.le (2 - p))
        have hexp : oodWeight ω n ^ (2 - p) * (oodWeight ω n ^ ((1 - 2 / p) * p) * B n ^ p) =
            B n ^ p := by
          rw [← mul_assoc, ← Real.rpow_add hw_pos,
            show (2 - p) + (1 - 2 / p) * p = (0 : ℝ) by field_simp [hp0.ne']; ring,
            Real.rpow_zero, one_mul]
        exact hmul.trans_eq hexp
    exact Real.rpow_le_rpow (tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (hw0 n) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (hc_lpw.tsum_le_tsum hterm_le hB_sum) (one_div_nonneg.mpr hp0.le)
  refine ⟨hc_lpw, hc_norm_le, fun q hpq ↦ ?_⟩
  have hst := weightedLpwNorm_sub_truncSeq_anchoredStechkin_le hp0 hpq hw1 hB_nn hB_anch hB_sum
    hbd_c hs
  exact ⟨hst.2.2.2.1, hst.2.2.2.2⟩

end WeightedCoeffSummabilityTheorems

/-! ### 3. Complex Tensor Legendre Series and Pointwise `HasSum` on `hyperrectBox ω` -/

section PointwiseHasSum

/-- Complexified tensor-product Legendre polynomial
$\Psi_{\bm{n}}(\bm{z}) = \prod_{j \in \mathrm{supp}(\bm{n})} \sqrt{2 n_j + 1}\, P_{n_j}(z_j)$
for $\bm{z} \in \mathbb{C}^{\mathbb{N}}$. -/
noncomputable def tensorLegPolyC (n : ℕ →₀ ℕ) (z : ℕ → ℂ) : ℂ :=
  ∏ j ∈ n.support,
    Real.sqrt (2 * (n j : ℝ) + 1) • Polynomial.aeval (z j) (PaperLib.Polynomial.legendre (n j))

/-- Definitional expansion of `tensorLegPolyC`. -/
theorem tensorLegPolyC_def (n : ℕ →₀ ℕ) (z : ℕ → ℂ) :
    tensorLegPolyC n z =
      ∏ j ∈ n.support,
        Real.sqrt (2 * (n j : ℝ) + 1) •
          Polynomial.aeval (z j) (PaperLib.Polynomial.legendre (n j)) := rfl

/-- On real sequences, `tensorLegPolyC` agrees with `tensorLegPoly`. -/
theorem tensorLegPolyC_ofReal (n : ℕ →₀ ℕ) (x : ℕ → ℝ) :
    tensorLegPolyC n (fun i ↦ (x i : ℂ)) = (tensorLegPoly n x : ℂ) := by
  rw [tensorLegPolyC_def, tensorLegPoly_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [univLegPoly_def, Complex.ofReal_mul, Complex.real_smul, ← Complex.coe_algebraMap,
    Polynomial.aeval_algebraMap_apply ℂ (x j) (PaperLib.Polynomial.legendre (n j)),
    Complex.coe_algebraMap]

/-- Uniform bound `‖tensorLegPolyC n z‖ ≤ oodWeight ω n` on the Bernstein polyellipse
`bernsteinPolyEllipse (zeta ∘ ω)` whenever `∀ j, 1 < ω j`. -/
theorem norm_tensorLegPolyC_le_oodWeight {ω : ℕ → ℝ} (hω : ∀ j, 1 < ω j) (n : ℕ →₀ ℕ)
    {z : ℕ → ℂ} (hz : z ∈ bernsteinPolyEllipse (fun j ↦ zeta (ω j))) :
    ‖tensorLegPolyC n z‖ ≤ oodWeight ω n := by
  rw [tensorLegPolyC_def, oodWeight_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  have hζ : 1 < zeta (ω j) := one_lt_zeta (hω j)
  have hzj : z j ∈ Complex.bernsteinEllipse (zeta (ω j)) := by
    have hmem := (mem_bernsteinPolyEllipse_iff.mp hz) j
    rwa [bernsteinSlice_def, ite_eq_left_iff.mpr (fun h ↦ absurd hζ h)] at hmem
  rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (norm_aeval_legendre_complex_le_of_mem_bernsteinEllipse (n j) hζ hzj) (Real.sqrt_nonneg _)

/-- Every function in `UnitHoloBall b ε Y` (`ε > 0`) is continuous on `unitCube` and belongs to
`L²(uniformProdMeasure; Y)`. -/
theorem memLp_two_of_mem_UnitHoloBall {b : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b ε Y) :
    MemLp f 2 uniformProdMeasure := by
  obtain ⟨F, hF, hbd⟩ := hf
  have hρ1 : IsAdmissibleRho b ε (fun _ ↦ 1) := isAdmissibleRho_one hε
  have hF_cont := (hF.2 _ hρ1).1
  have hf_cont_cube : ContinuousOn f unitCube := by
    let g_real : (ℕ → ℝ) → Y := fun x ↦
      TauCeti.Complexification.reCLM Y (F (fun i ↦ (x i : ℂ)))
    have hg_cont : ContinuousOn g_real unitCube :=
      (TauCeti.Complexification.reCLM Y).continuous.comp_continuousOn
        (hF_cont.comp (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
          (continuous_apply i)).continuousOn
          fun x hx ↦ unitCube_subset_bernsteinPolyEllipse (fun _ ↦ 1) hx)
    refine hg_cont.congr fun x hx ↦ ?_
    have hholo : (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε :=
      mem_holoDomain_iff.mpr ⟨_, hρ1, unitCube_subset_bernsteinPolyEllipse (fun _ ↦ 1) hx⟩
    dsimp only [g_real]
    rw [TauCeti.Complexification.reCLM_apply, hF.1 x hholo, TauCeti.Complexification.ofReal_re]
  have hunit_meas : MeasurableSet unitCube := by
    have heq : unitCube = Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1 := by
      ext x
      simp only [mem_unitCube_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hf_meas : AEStronglyMeasurable f uniformProdMeasure :=
    (Measure.restrict_eq_self_of_ae_mem ae_mem_unitCube_uniformProdMeasure) ▸
      hf_cont_cube.aestronglyMeasurable_of_isCompact (μ := uniformProdMeasure)
        isCompact_unitCube hunit_meas
  refine MemLp.of_bound hf_meas 1 (ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ ?_)
  have hholo : (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε :=
    mem_holoDomain_iff.mpr ⟨_, hρ1, unitCube_subset_bernsteinPolyEllipse (fun _ ↦ 1) hx⟩
  rw [← TauCeti.Complexification.norm_ofReal (f x), ← hF.1 x hholo]
  exact hbd _ hholo

/-- Every function in `UnitHoloBall b ε Y` is continuous on `hyperrectBox ω` whenever
`ExtrapCondMain b ω ε p` holds. -/
theorem continuousOn_hyperrectBox_of_mem_UnitHoloBall {b ω : ℕ → ℝ} {ε p : ℝ}
    (hcond : ExtrapCondMain b ω ε p) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b ε Y) :
    ContinuousOn f (hyperrectBox ω) := by
  obtain ⟨ω_big, _, _, hζ_gt1, _, hadm_big, hbox_sub⟩ := extrapCondMain_strict_enlargement hcond
  obtain ⟨F, hF, _⟩ := hf
  have hF_cont := (hF.2 _ hadm_big).1
  have hmaps : Set.MapsTo (fun (x : ℕ → ℝ) i ↦ (x i : ℂ)) (hyperrectBox ω)
      (bernsteinPolyEllipse (fun j ↦ zeta (ω_big j))) := fun x hx j ↦ by
    rw [bernsteinSlice_def, ite_eq_left_iff.mpr (fun h ↦ absurd (hζ_gt1 j) h)]
    exact hbox_sub j (x j) (abs_le.mp (hx j))
  let g_real : (ℕ → ℝ) → Y := fun x ↦
    TauCeti.Complexification.reCLM Y (F (fun i ↦ (x i : ℂ)))
  have hg_cont : ContinuousOn g_real (hyperrectBox ω) :=
    (TauCeti.Complexification.reCLM Y).continuous.comp_continuousOn
      (hF_cont.comp (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
        (continuous_apply i)).continuousOn hmaps)
  refine hg_cont.congr fun x hx ↦ ?_
  have hholo : (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε :=
    mem_holoDomain_iff.mpr ⟨_, hadm_big, hmaps hx⟩
  dsimp only [g_real]
  rw [TauCeti.Complexification.reCLM_apply, hF.1 x hholo, TauCeti.Complexification.ofReal_re]

/-- The open Bernstein ellipse `Complex.bernsteinEllipse ρ` (`ρ > 1`) is convex in `ℂ`. -/
theorem convex_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) : Convex ℝ (Complex.bernsteinEllipse ρ) := by
  intro x hx y hy u v hu hv huv
  rw [Complex.mem_bernsteinEllipse_iff hρ] at hx hy ⊢
  set a : ℝ := Complex.bernsteinSemiMajor ρ
  set b : ℝ := Complex.bernsteinSemiMinor ρ
  have hre : (u • x + v • y).re / a = u * (x.re / a) + v * (y.re / a) := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have him : (u • x + v • y).im / b = u * (x.im / b) + v * (y.im / b) := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hsq_re : (u * (x.re / a) + v * (y.re / a)) ^ 2 ≤
      u * (x.re / a) ^ 2 + v * (y.re / a) ^ 2 := by
    have hid : u * (x.re / a) ^ 2 + v * (y.re / a) ^ 2 -
        (u * (x.re / a) + v * (y.re / a)) ^ 2 =
        u * v * ((x.re / a) - (y.re / a)) ^ 2 := by
      calc u * (x.re / a) ^ 2 + v * (y.re / a) ^ 2 -
            (u * (x.re / a) + v * (y.re / a)) ^ 2
        _ = (u + v) * (u * (x.re / a) ^ 2 + v * (y.re / a) ^ 2) -
              (u * (x.re / a) + v * (y.re / a)) ^ 2 := by rw [huv, one_mul]
        _ = u * v * ((x.re / a) - (y.re / a)) ^ 2 := by ring
    have hnn : 0 ≤ u * v * ((x.re / a) - (y.re / a)) ^ 2 :=
      mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
    linarith
  have hsq_im : (u * (x.im / b) + v * (y.im / b)) ^ 2 ≤
      u * (x.im / b) ^ 2 + v * (y.im / b) ^ 2 := by
    have hid : u * (x.im / b) ^ 2 + v * (y.im / b) ^ 2 -
        (u * (x.im / b) + v * (y.im / b)) ^ 2 =
        u * v * ((x.im / b) - (y.im / b)) ^ 2 := by
      calc u * (x.im / b) ^ 2 + v * (y.im / b) ^ 2 -
            (u * (x.im / b) + v * (y.im / b)) ^ 2
        _ = (u + v) * (u * (x.im / b) ^ 2 + v * (y.im / b) ^ 2) -
              (u * (x.im / b) + v * (y.im / b)) ^ 2 := by rw [huv, one_mul]
        _ = u * v * ((x.im / b) - (y.im / b)) ^ 2 := by ring
    have hnn : 0 ≤ u * v * ((x.im / b) - (y.im / b)) ^ 2 :=
      mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
    linarith
  have hcomb : u * ((x.re / a) ^ 2 + (x.im / b) ^ 2) +
      v * ((y.re / a) ^ 2 + (y.im / b) ^ 2) < 1 := by
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      simpa [hu0, hv1] using hy
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      nlinarith
  rw [hre, him]
  linarith

private lemma coeFn_sum_memLp_partialLegTerm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (S : Finset (ℕ →₀ ℕ)) :
    ⇑(∑ n ∈ S, (memLp_partialLegTerm (legCoeff f n) n).toLp _) =ᵐ[uniformProdMeasure]
      partialLegExpansion f S := by
  classical
  induction S using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero Y 2 uniformProdMeasure] with x hx
      rw [Finset.sum_empty, hx, Pi.zero_apply, partialLegExpansion_def, Finset.sum_empty]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add ((memLp_partialLegTerm (legCoeff f a) a).toLp _)
        (∑ n ∈ s, (memLp_partialLegTerm (legCoeff f n) n).toLp _),
        (memLp_partialLegTerm (legCoeff f a) a).coeFn_toLp, ih] with x hadd hta hfs
      rw [hadd, Pi.add_apply, hta, hfs, partialLegExpansion_def, partialLegExpansion_def,
        Finset.sum_insert ha]

private lemma eq_of_continuousOn_unitCube_of_ae_eq {Y : Type*} [NormedAddCommGroup Y]
    {f g : (ℕ → ℝ) → Y} (hf : ContinuousOn f unitCube) (hg : ContinuousOn g unitCube)
    (hae : f =ᵐ[uniformProdMeasure] g) : ∀ x ∈ unitCube, g x = f x := by
  intro x₀ hx₀
  by_contra hne
  have hne_sub : g x₀ - f x₀ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨U, hU_open, hx₀_U, hU_sub⟩ :=
    continuousOn_iff.mp (hg.sub hf) x₀ hx₀ ({0}ᶜ) isOpen_compl_singleton hne_sub
  obtain ⟨I, V, hV, hpi_sub⟩ := isOpen_pi_iff.mp hU_open x₀ hx₀_U
  have hr_ex : ∀ i : ℕ, ∃ ri : ℝ, 0 < ri ∧ (i ∈ I → Metric.ball (x₀ i) ri ⊆ V i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨ri, hri_pos, hri_sub⟩ :=
        Metric.isOpen_iff.mp (hV i hi).1 (x₀ i) (hV i hi).2
      exact ⟨ri, hri_pos, fun _ ↦ hri_sub⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hi⟩
  choose r hr_pos hr_sub using hr_ex
  let a : ℕ → ℝ := fun i ↦ max (-1 : ℝ) (x₀ i - r i)
  let b : ℕ → ℝ := fun i ↦ min (1 : ℝ) (x₀ i + r i)
  have hab_lt : ∀ i ∈ I, a i < b i := fun i _ ↦ by
    have hri_pos : 0 < r i := hr_pos i
    have hx_le : |x₀ i| ≤ 1 := hx₀ i
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx_le
    dsimp only [a, b]
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let C : Set (ℕ → ℝ) := Set.pi (I : Set ℕ) (fun i ↦ Set.Ioo (a i) (b i))
  have hC_sub_U : C ⊆ U := by
    intro y hy
    refine hpi_sub fun i hi ↦ ?_
    have hyi : y i ∈ Set.Ioo (a i) (b i) := hy i hi
    dsimp only [a, b] at hyi
    refine hr_sub i hi ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (-1 : ℝ) (x₀ i - r i), hyi.1],
      by linarith [min_le_right (1 : ℝ) (x₀ i + r i), hyi.2]⟩
  have hC_pos : 0 < uniformProdMeasure C := by
    dsimp only [C]
    rw [uniformProdMeasure_def, Measure.infinitePi_pi _ fun i _ ↦ measurableSet_Ioo,
      pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i hi
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hIoo_sub : Set.Ioo (a i) (b i) ⊆ Set.Ioc (-1 : ℝ) 1 := by
      intro t ht
      dsimp only [a, b] at ht
      exact ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, (ht.2.trans_le (min_le_left _ _)).le⟩
    rw [Set.inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab_lt i hi))).ne'
  have hcompl0 : uniformProdMeasure unitCubeᶜ = 0 :=
    ae_iff.mp ae_mem_unitCube_uniformProdMeasure
  have hC_cube_pos : 0 < uniformProdMeasure (C ∩ unitCube) := by
    rwa [MeasureTheory.measure_inter_conull hcompl0]
  have hae_null : uniformProdMeasure {y : ℕ → ℝ | f y ≠ g y} = 0 :=
    ae_iff.mp hae
  have hsub_null : C ∩ unitCube ⊆ {y : ℕ → ℝ | f y ≠ g y} := fun y ⟨hyC, hy_cube⟩ hfg ↦ by
    have hmem := hU_sub ⟨hC_sub_U hyC, hy_cube⟩
    change g y - f y ≠ 0 at hmem
    exact hmem (sub_eq_zero.mpr hfg.symm)
  have hzero : uniformProdMeasure (C ∩ unitCube) = 0 :=
    measure_mono_null hsub_null hae_null
  exact hC_cube_pos.ne' hzero

/-- **Pointwise unconditional Legendre series convergence on `hyperrectBox ω`**: under
`ExtrapCondMain b ω ε p`, for any Hilbert space `Y` and `f ∈ UnitHoloBall b ε Y`,
`HasSum (fun n ↦ tensorLegPoly n x • legCoeff f n) (f x)` holds at every `x ∈ hyperrectBox ω`. -/
theorem hasSum_legCoeff_tensorLegPoly_of_mem_UnitHoloBall
    {b ω : ℕ → ℝ} {ε p : ℝ} (hcond : ExtrapCondMain b ω ε p)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b ε Y) :
    ∀ x ∈ hyperrectBox ω,
      HasSum (fun n : ℕ →₀ ℕ ↦ tensorLegPoly n x • legCoeff f n) (f x) := by
  have hp0 : 0 < p := hcond.1
  have hp1 : p < 1 := hcond.2.1
  have hε : 0 < ε := hcond.2.2.1
  have hω : ∀ j, 1 ≤ ω j := hcond.2.2.2.2.1
  have hf_memLp : MemLp f 2 uniformProdMeasure := memLp_two_of_mem_UnitHoloBall hε hf
  have hf_cont_box : ContinuousOn f (hyperrectBox ω) :=
    continuousOn_hyperrectBox_of_mem_UnitHoloBall hcond hf
  have hf_cont_cube : ContinuousOn f unitCube :=
    hf_cont_box.mono (unitCube_subset_hyperrectBox hω)
  obtain ⟨ω_big, hω_lt, hω_gt1, hζ_gt1, hcond_big, hadm_big, hbox_sub⟩ :=
    extrapCondMain_strict_enlargement hcond
  obtain ⟨C, _, hC⟩ := weighted_summability_coeffics_1 hcond_big
  obtain ⟨S₀, _, hS₀⟩ := hC 1 one_pos
  obtain ⟨hc_lpw, _, hq_fn⟩ := hS₀ hf
  have hc_l1 : InWeightedLpw 1 (oodWeight ω_big) (legCoeff f) :=
    inWeightedLpw_of_le hp0 hp1.le (one_le_oodWeight fun j ↦ (hω_gt1 j).le) hc_lpw
  have hsumm_w : Summable (fun n : ℕ →₀ ℕ ↦ oodWeight ω_big n * ‖legCoeff f n‖) := by
    simpa only [inWeightedLpw_iff, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hc_l1
  let G : (ℕ → ℂ) → TauCeti.Complexification Y := fun z ↦
    ∑' n : ℕ →₀ ℕ, tensorLegPolyC n z • TauCeti.Complexification.ofReal (legCoeff f n)
  let g : (ℕ → ℝ) → Y := fun x ↦
    ∑' n : ℕ →₀ ℕ, tensorLegPoly n x • legCoeff f n
  let E_big : Set (ℕ → ℂ) := bernsteinPolyEllipse (fun j ↦ zeta (ω_big j))
  have hG_summ_norm : ∀ z ∈ E_big, ∀ n : ℕ →₀ ℕ,
      ‖tensorLegPolyC n z • TauCeti.Complexification.ofReal (legCoeff f n)‖ ≤
        oodWeight ω_big n * ‖legCoeff f n‖ := fun z hz n ↦ by
    rw [norm_smul, TauCeti.Complexification.norm_ofReal]
    exact mul_le_mul_of_nonneg_right
      (norm_tensorLegPolyC_le_oodWeight hω_gt1 n hz) (norm_nonneg _)
  have hg_summ_norm : ∀ x ∈ hyperrectBox ω, ∀ n : ℕ →₀ ℕ,
      ‖tensorLegPoly n x • legCoeff f n‖ ≤ oodWeight ω_big n * ‖legCoeff f n‖ := fun x hx n ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have hle_ood : oodWeight ω n ≤ oodWeight ω_big n := by
      rw [oodWeight_def, oodWeight_def]
      refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _)
          (pow_nonneg (zeta_pos (hω j)).le _)) fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zeta_pos (hω j)).le
        (monotoneOn_zeta (hω j) (hω_gt1 j).le (hω_lt j).le) _) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right
      ((abs_tensorLegPoly_le_oodWeight hω n hx).trans hle_ood) (norm_nonneg _)
  have hg_summ : ∀ x ∈ hyperrectBox ω,
      Summable (fun n : ℕ →₀ ℕ ↦ tensorLegPoly n x • legCoeff f n) :=
    fun x hx ↦ (hsumm_w.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hg_summ_norm x hx)).of_norm
  have hg_unif : TendstoUniformlyOn (partialLegExpansion f) g atTop (hyperrectBox ω) := by
    have heq : (fun S : Finset (ℕ →₀ ℕ) ↦ fun x ↦
        ∑ n ∈ S, tensorLegPoly n x • legCoeff f n) = partialLegExpansion f := rfl
    rw [← heq]
    exact tendstoUniformlyOn_tsum hsumm_w fun n x hx ↦ hg_summ_norm x hx n
  have hg_unif_cube : TendstoUniformlyOn (partialLegExpansion f) g atTop unitCube :=
    hg_unif.mono (unitCube_subset_hyperrectBox hω)
  have hg_cont_box : ContinuousOn g (hyperrectBox ω) := by
    refine hg_unif.continuousOn (Frequently.of_forall fun S ↦ ?_)
    have hcont : Continuous (partialLegExpansion f S) := by
      induction S using Finset.induction with
      | empty =>
          have heq : partialLegExpansion f ∅ = fun _ ↦ (0 : Y) := by
            ext x; rw [partialLegExpansion_def, Finset.sum_empty]
          rw [heq]
          exact continuous_const
      | @insert a s ha ih =>
          have heq : partialLegExpansion f (insert a s) =
              fun x ↦ (tensorLegPoly a x • legCoeff f a) + partialLegExpansion f s x := by
            ext x
            rw [partialLegExpansion_def, partialLegExpansion_def, Finset.sum_insert ha]
          rw [heq]
          exact ((continuous_tensorLegPoly a).smul continuous_const).add ih
    exact hcont.continuousOn
  have hg_cont_cube : ContinuousOn g unitCube :=
    hg_cont_box.mono (unitCube_subset_hyperrectBox hω)
  have hg_memLp : MemLp g 2 uniformProdMeasure := by
    have hunit_meas : MeasurableSet unitCube := by
      have heq : unitCube = Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1 := by
        ext x; simp only [mem_unitCube_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]
      rw [heq]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hg_meas : AEStronglyMeasurable g uniformProdMeasure :=
      (Measure.restrict_eq_self_of_ae_mem ae_mem_unitCube_uniformProdMeasure) ▸
        hg_cont_cube.aestronglyMeasurable_of_isCompact (μ := uniformProdMeasure)
          isCompact_unitCube hunit_meas
    refine MemLp.of_bound hg_meas (∑' n : ℕ →₀ ℕ, oodWeight ω_big n * ‖legCoeff f n‖)
      (ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ ?_)
    have hx_box : x ∈ hyperrectBox ω := unitCube_subset_hyperrectBox hω hx
    calc ‖g x‖
      _ ≤ ∑' n : ℕ →₀ ℕ, ‖tensorLegPoly n x • legCoeff f n‖ :=
          norm_tsum_le_tsum_norm (hsumm_w.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (hg_summ_norm x hx_box))
      _ ≤ ∑' n : ℕ →₀ ℕ, oodWeight ω_big n * ‖legCoeff f n‖ :=
          (hsumm_w.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (hg_summ_norm x hx_box)).tsum_le_tsum (hg_summ_norm x hx_box) hsumm_w
  have hfg_ae : f =ᵐ[uniformProdMeasure] g := by
    have hL2_f := hasSum_partialLegExpansion_Lp hf_memLp
    have hL2_g : Filter.Tendsto
        (fun S : Finset (ℕ →₀ ℕ) ↦ ∑ n ∈ S, (memLp_partialLegTerm (legCoeff f n) n).toLp _)
        Filter.atTop (𝓝 (hg_memLp.toLp g)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hev := (Metric.tendstoUniformlyOn_iff.mp hg_unif_cube) (δ / 2) (half_pos hδ)
      obtain ⟨S₀, hS₀_ev⟩ := Filter.eventually_atTop.mp hev
      refine ⟨S₀, fun S hS ↦ ?_⟩
      let u : Lp Y 2 uniformProdMeasure :=
        ∑ n ∈ S, (memLp_partialLegTerm (legCoeff f n) n).toLp _
      have hu_ae : ⇑u =ᵐ[uniformProdMeasure] partialLegExpansion f S :=
        coeFn_sum_memLp_partialLegTerm f S
      have hdiff_ae : ⇑(u - hg_memLp.toLp g) =ᵐ[uniformProdMeasure]
          fun x ↦ partialLegExpansion f S x - g x := by
        filter_upwards [Lp.coeFn_sub u (hg_memLp.toLp g), hu_ae, hg_memLp.coeFn_toLp]
          with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      have hbd_ae : ∀ᵐ x ∂uniformProdMeasure, ‖partialLegExpansion f S x - g x‖ ≤ δ / 2 :=
        ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ by
          have hlt := hS₀_ev S hS x hx
          rw [dist_comm, dist_eq_norm] at hlt
          exact hlt.le
      have hmeas_diff : AEStronglyMeasurable (fun x ↦ partialLegExpansion f S x - g x)
          uniformProdMeasure :=
        (memLp_partialLegExpansion f S).aestronglyMeasurable.sub hg_memLp.aestronglyMeasurable
      have heLp : MeasureTheory.eLpNorm (fun x ↦ partialLegExpansion f S x - g x) 2
          uniformProdMeasure ≤ ENNReal.ofReal (δ / 2) := by
        have h := MeasureTheory.eLpNorm_le_of_ae_bound hmeas_diff hbd_ae (p := 2)
        simpa [measure_univ] using h
      have hdist_le : dist u (hg_memLp.toLp g) ≤ δ / 2 := by
        rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
        have htoReal := (ENNReal.toReal_le_toReal
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top heLp) ENNReal.ofReal_ne_top).mpr heLp
        rwa [ENNReal.toReal_ofReal (half_pos hδ).le] at htoReal
      exact hdist_le.trans_lt (half_lt_self hδ)
    have hLp_eq : hf_memLp.toLp f = hg_memLp.toLp g := tendsto_nhds_unique hL2_f hL2_g
    filter_upwards [hf_memLp.coeFn_toLp, hg_memLp.coeFn_toLp] with x hx1 hx2
    rw [← hx1, hLp_eq, hx2]
  have hstepA : ∀ x ∈ unitCube, g x = f x :=
    eq_of_continuousOn_unitCube_of_ae_eq hf_cont_cube hg_cont_cube hfg_ae
  obtain ⟨F, hF, _⟩ := hf
  have hG_ofReal : ∀ x ∈ hyperrectBox ω,
      G (fun i ↦ (x i : ℂ)) = TauCeti.Complexification.ofReal (g x) := fun x hx ↦ by
    have hhas : HasSum (fun n : ℕ →₀ ℕ ↦ tensorLegPoly n x • legCoeff f n) (g x) :=
      (hg_summ x hx).hasSum
    have hmap := (TauCeti.Complexification.ofRealLI Y).toContinuousLinearMap.hasSum hhas
    have hcongr : (fun n : ℕ →₀ ℕ ↦
        (TauCeti.Complexification.ofRealLI Y).toContinuousLinearMap
          (tensorLegPoly n x • legCoeff f n)) =
        fun n ↦ tensorLegPolyC n (fun i ↦ (x i : ℂ)) •
          TauCeti.Complexification.ofReal (legCoeff f n) := by
      funext n
      rw [LinearIsometry.coe_toContinuousLinearMap, TauCeti.Complexification.ofRealLI_apply,
        tensorLegPolyC_ofReal]
      apply TauCeti.Complexification.ext <;> simp
    rw [hcongr] at hmap
    simpa only [LinearIsometry.coe_toContinuousLinearMap,
      TauCeti.Complexification.ofRealLI_apply] using hmap.tsum_eq
  have hmaps_box : Set.MapsTo (fun (x : ℕ → ℝ) i ↦ (x i : ℂ)) (hyperrectBox ω) E_big :=
    fun x hx j ↦ by
      dsimp only [E_big]
      rw [bernsteinSlice_def, ite_eq_left_iff.mpr (fun h ↦ absurd (hζ_gt1 j) h)]
      exact hbox_sub j (x j) (abs_le.mp (hx j))
  have hstepB : ∀ (N : ℕ) (x : ℕ → ℝ), x ∈ hyperrectBox ω → (∀ i ≥ N, |x i| ≤ 1) →
      G (fun i ↦ (x i : ℂ)) = F (fun i ↦ (x i : ℂ)) := by
    intro N
    induction N with
    | zero =>
        intro x hx htail
        have hx_cube : x ∈ unitCube := fun i ↦ htail i (Nat.zero_le i)
        have hholo : (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε :=
          mem_holoDomain_iff.mpr ⟨_, hadm_big, hmaps_box hx⟩
        rw [hG_ofReal x hx, hstepA x hx_cube, hF.1 x hholo]
    | succ N ih =>
        intro x hx htail
        let z₀ : ℕ → ℂ := fun i ↦ (x i : ℂ)
        let U : Set ℂ := Complex.bernsteinEllipse (zeta (ω_big N))
        have hU_open : IsOpen U := Complex.isOpen_bernsteinEllipse (hζ_gt1 N)
        have hU_preconn : IsPreconnected U := (convex_bernsteinEllipse (hζ_gt1 N)).isPreconnected
        have hupd_mem : ∀ w ∈ U, Function.update z₀ N w ∈ E_big := fun w hw j ↦ by
          dsimp only [E_big]
          rw [bernsteinSlice_def, ite_eq_left_iff.mpr (fun h ↦ absurd (hζ_gt1 j) h)]
          by_cases hj : j = N
          · subst hj; simpa using hw
          · simpa [hj, z₀] using hbox_sub j (x j) (abs_le.mp (hx j))
        let Φ_G : ℂ → TauCeti.Complexification Y := fun w ↦ G (Function.update z₀ N w)
        let Φ_F : ℂ → TauCeti.Complexification Y := fun w ↦ F (Function.update z₀ N w)
        have hΦ_G_diff : DifferentiableOn ℂ Φ_G U := by
          refine Complex.differentiableOn_tsum_of_summable_norm hsumm_w (fun n ↦ ?_) hU_open
            fun n w hw ↦ hG_summ_norm _ (hupd_mem w hw) n
          have hpoly_diff : Differentiable ℂ (fun w : ℂ ↦
              tensorLegPolyC n (Function.update z₀ N w)) := by
            have hprod : ∀ s : Finset ℕ, Differentiable ℂ (fun w : ℂ ↦
                ∏ j ∈ s, Real.sqrt (2 * (n j : ℝ) + 1) •
                  Polynomial.aeval (Function.update z₀ N w j)
                    (PaperLib.Polynomial.legendre (n j))) := by
              intro s
              induction s using Finset.induction with
              | empty =>
                  simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
              | @insert a t ha ih =>
                  simp only [Finset.prod_insert ha]
                  refine Differentiable.mul ?_ ih
                  by_cases haN : a = N
                  · subst haN
                    simp_rw [Function.update_self, Complex.real_smul]
                    exact (Polynomial.differentiable_aeval (𝕜 := ℂ)
                      (q := PaperLib.Polynomial.legendre (n a))).const_mul _
                  · simp_rw [Function.update_of_ne haN]
                    exact differentiable_const _
            simpa only [tensorLegPolyC_def] using hprod n.support
          exact (hpoly_diff.smul_const
            (TauCeti.Complexification.ofReal (legCoeff f n))).differentiableOn
        have hΦ_F_diff : DifferentiableOn ℂ Φ_F U :=
          (hF.2 _ hadm_big).2 z₀ (hmaps_box hx) N (hζ_gt1 N)
        have hΦ_G_an : AnalyticOnNhd ℂ Φ_G U := hΦ_G_diff.analyticOnNhd hU_open
        have hΦ_F_an : AnalyticOnNhd ℂ Φ_F U := hΦ_F_diff.analyticOnNhd hU_open
        have h0_mem : (0 : ℂ) ∈ U := Complex.zero_mem_bernsteinEllipse (hζ_gt1 N)
        have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), Φ_G w = Φ_F w := by
          let seq : ℕ → ℂ := fun k ↦ Complex.ofReal ((k + 2 : ℕ) : ℝ)⁻¹
          have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun k ↦ ?_⟩
            · have hr : Filter.Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹)
                  Filter.atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
              have hcomp_t := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
              rw [Complex.ofReal_zero] at hcomp_t
              exact hcomp_t
            · dsimp only [seq, Set.mem_compl_iff, Set.mem_singleton_iff]
              exact Complex.ofReal_ne_zero.mpr (by positivity)
          refine (hseq_lim.frequently (Frequently.of_forall fun k ↦ ?_))
          let t_k : ℝ := ((k + 2 : ℕ) : ℝ)⁻¹
          have htk_le : |t_k| ≤ 1 := by
            rw [abs_of_pos (by positivity)]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2))
          let x' : ℕ → ℝ := Function.update x N t_k
          have hx'_box : x' ∈ hyperrectBox ω := fun i ↦ by
            dsimp only [x']
            by_cases hi : i = N
            · subst hi; simpa using htk_le.trans (hω i)
            · simpa [hi] using hx i
          have hx'_tail : ∀ i ≥ N, |x' i| ≤ 1 := fun i hi ↦ by
            dsimp only [x']
            rcases eq_or_lt_of_le hi with rfl | hgt
            · simpa using htk_le
            · simpa [hgt.ne'] using htail i (by omega)
          have hupd_eq : (fun i ↦ (x' i : ℂ)) = Function.update z₀ N (seq k) := by
            ext i
            dsimp only [x', z₀, seq]
            by_cases hi : i = N
            · subst hi; simp [t_k]
            · simp [hi]
          dsimp only [Φ_G, Φ_F]
          rw [← hupd_eq]
          exact ih x' hx'_box hx'_tail
        have heqOn :=
          hΦ_G_an.eqOn_of_preconnected_of_frequently_eq hΦ_F_an hU_preconn h0_mem hfreq
        have hxN_mem : (x N : ℂ) ∈ U := hbox_sub N (x N) (abs_le.mp (hx N))
        have hres := heqOn hxN_mem
        have hz_upd : Function.update z₀ N (x N : ℂ) = z₀ := Function.update_eq_self N z₀
        dsimp only [Φ_G, Φ_F] at hres
        rwa [hz_upd] at hres
  intro x hx
  let xN : ℕ → ℕ → ℝ := fun N i ↦ if i < N then x i else 0
  have hxN_box : ∀ N, xN N ∈ hyperrectBox ω := fun N i ↦ by
    dsimp only [xN]
    split_ifs
    · exact hx i
    · simpa using zero_le_one.trans (hω i)
  have hxN_tail : ∀ N, ∀ i ≥ N, |xN N i| ≤ 1 := fun N i hi ↦ by
    dsimp only [xN]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hi))]
    norm_num
  have hgf_N : ∀ N : ℕ, g (xN N) = f (xN N) := fun N ↦ by
    have hGF := hstepB N (xN N) (hxN_box N) (hxN_tail N)
    have hholo : (fun i ↦ (xN N i : ℂ)) ∈ holoDomain b ε :=
      mem_holoDomain_iff.mpr ⟨_, hadm_big, hmaps_box (hxN_box N)⟩
    rw [hG_ofReal (xN N) (hxN_box N), hF.1 (xN N) hholo] at hGF
    simpa only [TauCeti.Complexification.ofReal_re] using congrArg TauCeti.Complexification.re hGF
  have hxN_lim : Filter.Tendsto xN Filter.atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨i + 1, fun N hN ↦ ?_⟩)
    dsimp only [xN]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i < N) h)]
  have hxN_within : Filter.Tendsto xN Filter.atTop (𝓝[hyperrectBox ω] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxN_lim, Filter.Eventually.of_forall hxN_box⟩
  have hg_lim : Filter.Tendsto (fun N ↦ g (xN N)) Filter.atTop (𝓝 (g x)) :=
    (hg_cont_box x hx).tendsto.comp hxN_within
  have hf_lim : Filter.Tendsto (fun N ↦ f (xN N)) Filter.atTop (𝓝 (f x)) :=
    (hf_cont_box x hx).tendsto.comp hxN_within
  have hgf_eq : g x = f x := tendsto_nhds_unique hg_lim
    (hf_lim.congr' (Filter.Eventually.of_forall fun N ↦ (hgf_N N).symm))
  rw [← hgf_eq]
  exact (hg_summ x hx).hasSum

end PointwiseHasSum

end

end Papers.arxiv_2609_36709
