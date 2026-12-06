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

public import Papers.arxiv_2609_36709.SummabilityTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Abstract Exponentially-Weighted $\ell^p$ Summability (`arXiv:2609.36709`)

Formalizes Lemma `lem:abstract-summability-1` from
`arXiv_supplement_renamed.tex` (`§A.2`):

- `exists_lp_majorant_of_cauchy_bound`: constructs a single nonnegative $\ell^p(\mathcal{F})$
  majorant $B$ depending only on $(p, \varepsilon, c, \gamma, \xi, \bm{r}, \bm{b})$ (independent
  of the coefficient sequence $d$) dominating every sequence $d$ obeying Cauchy-type
  admissible-$\bm{\rho}$ bounds.
- `abstract_summability_lp` (`lem:abstract-summability-1`): deduces $d \in \ell^p(\mathcal{F})$
  with uniform bound $\|d\|_p \le C$.

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (`§A.2`, Lemma
`lem:abstract-summability-1`). See `AbstractAnchoredSummability.lean` for Lemma
`lem:abstract-summability-2`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

/-! ### Abstract $\ell^p$ Summability Lemma (`lem:abstract-summability-1`) -/

section AbstractSummabilityLp

/-- Uniform $\ell^p$-summable majorant for sequences obeying Cauchy-type admissible-$\bm{\rho}$
bounds (`arXiv_supplement_renamed.tex` Lemma `lem:abstract-summability-1`). The majorant `B`
depends only on `(p, ε, c, γ, ξ, r, b)` and not on the sequence `d`. -/
theorem exists_lp_majorant_of_cauchy_bound
    {p ε c γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hc : 0 < c) (hγ : 0 < γ)
    {ξ : ℝ → ℝ} (hξ_nn : ∀ t, 1 < t → 0 ≤ ξ t)
    (hξ_cont : ContinuousOn ξ (Set.Ioi 1))
    (hξ_bdd : ∃ R M : ℝ, 1 < R ∧ ∀ t ≥ R, ξ t ≤ M)
    {r b : ℕ → ℝ} (hr : ∀ j, 1 ≤ r j) (hb : ∀ j, 0 ≤ b j)
    (hbr_lp : InLpSeq p (fun j ↦ b j * r j))
    (hbr_l1_sum : Summable (fun j ↦ b j * (r j - 1)))
    (hbr_l1_lt : (∑' j : ℕ, b j * (r j - 1)) < ε) :
    ∃ B : (ℕ →₀ ℕ) → ℝ,
      (∀ n, 0 ≤ B n) ∧
      Summable (fun n : ℕ →₀ ℕ ↦ B n ^ p) ∧
      ∀ (d : (ℕ →₀ ℕ) → ℝ),
        |d 0| ≤ c →
        (∀ (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ), n ≠ 0 → IsAdmissibleRho b ε ρ →
          (∀ k ∈ n.support, 1 < ρ k) →
          |d n| ≤ ∏ k ∈ n.support,
            ξ (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ) →
        ∀ n : ℕ →₀ ℕ, |d n| ≤ B n := by
  have hbr_sum : Summable (fun j ↦ b j * r j) :=
    summable_of_inLpSeq hp0 hp1 (fun j ↦ mul_nonneg (hb j) (by linarith [hr j])) hbr_lp
  have hb_sum : Summable b :=
    hbr_sum.of_nonneg_of_le hb fun j ↦ le_mul_of_one_le_right (hb j) (hr j)
  by_cases hB1_zero : (∑' j : ℕ, b j) = 0
  · have hb_all_zero : ∀ j : ℕ, b j = 0 := fun j ↦ by
      have hle : b j ≤ 0 := hB1_zero ▸ hb_sum.le_tsum j fun k _ ↦ hb k
      exact le_antisymm hle (hb j)
    refine ⟨fun n ↦ if n = 0 then c else 0, fun n ↦ by dsimp only; split_ifs <;> linarith,
        ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [hn, Real.zero_rpow hp0.ne']
    · intro d hd0 hd_bd n
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hd0
      · obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hn0
        have hdn0 : d n = 0 :=
          eq_zero_of_exists_b_eq_zero hε hc hγ hξ_nn hξ_cont hξ_bdd hr hb hd_bd hn0 hk₀
            (hb_all_zero k₀)
        simp [hn0, hdn0]
  · set B1 : ℝ := ∑' j : ℕ, b j
    have hB1_nn : 0 ≤ B1 := tsum_nonneg hb
    have hB1_pos : 0 < B1 := lt_of_le_of_ne hB1_nn (Ne.symm hB1_zero)
    set T : ℝ := ∑' j : ℕ, b j * (r j - 1)
    have hT_nn : 0 ≤ T := tsum_nonneg fun j ↦ mul_nonneg (hb j) (sub_nonneg.mpr (hr j))
    let s : ℝ := (Real.sqrt (T / ε) + 1) / 2
    have hTε_lt : T / ε < 1 := (div_lt_one hε).mpr hbr_l1_lt
    have hsqrt_lt : Real.sqrt (T / ε) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by simpa using hTε_lt)
    have hs_pos : 0 < s := by
      have : 0 ≤ Real.sqrt (T / ε) := Real.sqrt_nonneg _
      dsimp only [s]; linarith
    have hs_lt : s < 1 := by dsimp only [s]; linarith
    have h1ms_pos : 0 < 1 - s := sub_pos.mpr hs_lt
    have hTs2 : T ≤ s ^ 2 * ε := by
      have hsqrt_le_s : Real.sqrt (T / ε) ≤ s := by dsimp only [s]; linarith
      have hsq : T / ε ≤ s ^ 2 := by
        calc T / ε = (Real.sqrt (T / ε)) ^ 2 := (Real.sq_sqrt (div_nonneg hT_nn hε.le)).symm
          _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_s 2
      exact (div_le_iff₀ hε).mp hsq
    let κ : ℝ := 1 + (1 - s) * s * ε / (2 * B1)
    have hκ_gt : 1 < κ := by
      have : 0 < (1 - s) * s * ε / (2 * B1) :=
        div_pos (mul_pos (mul_pos h1ms_pos hs_pos) hε) (by linarith)
      dsimp only [κ]; linarith
    let a : ℕ → ℝ := fun j ↦
      1 + max (((1 + s) / (2 * s)) * (r j - 1)) ((1 - s) * s * ε / (2 * B1))
    have hκ_le_a : ∀ j, κ ≤ a j := fun j ↦ by
      dsimp only [κ, a]
      linarith [le_max_right (((1 + s) / (2 * s)) * (r j - 1)) ((1 - s) * s * ε / (2 * B1))]
    have hr_lt_a : ∀ j, r j < a j := fun j ↦ by
      by_cases hr1 : r j = 1
      · rw [hr1]; exact hκ_gt.trans_le (hκ_le_a j)
      · have hr_gt1 : 1 < r j := lt_of_le_of_ne (hr j) (Ne.symm hr1)
        have hcoef : 1 < (1 + s) / (2 * s) := by
          rw [one_lt_div (by linarith)]; linarith
        have h1 : r j < 1 + ((1 + s) / (2 * s)) * (r j - 1) := by
          nlinarith [sub_pos.mpr hr_gt1]
        have h2 : 1 + ((1 + s) / (2 * s)) * (r j - 1) ≤ a j := by
          dsimp only [a]; linarith [le_max_left (((1 + s) / (2 * s)) * (r j - 1))
            ((1 - s) * s * ε / (2 * B1))]
        exact h1.trans_le h2
    have ha_sum_le :
        Summable (fun j ↦ (a j - 1) * b j) ∧ (∑' j : ℕ, (a j - 1) * b j) ≤ s * ε := by
      have hterm_nn : ∀ j, 0 ≤ (a j - 1) * b j := fun j ↦
        mul_nonneg (by linarith [hκ_gt.trans_le (hκ_le_a j)]) (hb j)
      have hterm_le : ∀ j, (a j - 1) * b j ≤
          ((1 + s) / (2 * s)) * (b j * (r j - 1)) + ((1 - s) * s * ε / (2 * B1)) * b j := by
        intro j
        have hmax_le : a j - 1 ≤
            ((1 + s) / (2 * s)) * (r j - 1) + (1 - s) * s * ε / (2 * B1) := by
          have hx1 : 0 ≤ ((1 + s) / (2 * s)) * (r j - 1) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr (hr j))
          have hx2 : 0 ≤ (1 - s) * s * ε / (2 * B1) := by positivity
          dsimp only [a]
          linarith [max_le_add_of_nonneg hx1 hx2]
        nlinarith [hb j]
      have hrhs_sum : Summable (fun j ↦
          ((1 + s) / (2 * s)) * (b j * (r j - 1)) + ((1 - s) * s * ε / (2 * B1)) * b j) :=
        (hbr_l1_sum.mul_left _).add (hb_sum.mul_left _)
      have ha_summ : Summable (fun j ↦ (a j - 1) * b j) :=
        hrhs_sum.of_nonneg_of_le hterm_nn hterm_le
      refine ⟨ha_summ, ?_⟩
      calc ∑' j : ℕ, (a j - 1) * b j
        _ ≤ ∑' j : ℕ, (((1 + s) / (2 * s)) * (b j * (r j - 1)) +
              ((1 - s) * s * ε / (2 * B1)) * b j) :=
            ha_summ.tsum_le_tsum hterm_le hrhs_sum
        _ = ((1 + s) / (2 * s)) * T + ((1 - s) * s * ε / (2 * B1)) * B1 := by
            rw [(hbr_l1_sum.mul_left _).tsum_add (hb_sum.mul_left _), tsum_mul_left, tsum_mul_left]
        _ ≤ ((1 + s) / (2 * s)) * (s ^ 2 * ε) + ((1 - s) * s * ε / (2 * B1)) * B1 := by
            gcongr
        _ = s * ε := by
            field_simp [hs_pos.ne', hB1_pos.ne']
            ring
    obtain ⟨Cξ, hCξ_nn, hCξ⟩ := exists_bound_on_Ici_of_continuousOn hξ_cont hξ_bdd hκ_gt
    let c_tilde : ℝ := max Cξ c
    let γ_tilde : ℝ := γ + 1
    have hct_pos : 0 < c_tilde := lt_of_lt_of_le hc (le_max_right _ _)
    obtain ⟨A, hA1, hpoly⟩ := exists_poly_le_two_pow c_tilde γ_tilde hct_pos.le (by linarith)
    let z : ℕ → ℝ := fun j ↦
      ((2 * A * Real.exp 1 * (b j * r j)) / ((1 - s) * ε)) ^ p
    have hz_nn : ∀ j, 0 ≤ z j := fun j ↦
      Real.rpow_nonneg (div_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (hb j) (by linarith [hr j]))) (mul_nonneg h1ms_pos.le hε.le)) p
    have hz_sum : Summable z := by
      let K_const : ℝ := ((2 * A * Real.exp 1) / ((1 - s) * ε)) ^ p
      have heq : z = fun j ↦ K_const * |(b j * r j)| ^ p := by
        ext j
        have hbr_nn : 0 ≤ b j * r j := mul_nonneg (hb j) (by linarith [hr j])
        rw [abs_of_nonneg hbr_nn]
        dsimp only [z, K_const]
        rw [show (2 * A * Real.exp 1 * (b j * r j)) / ((1 - s) * ε) =
            ((2 * A * Real.exp 1) / ((1 - s) * ε)) * (b j * r j) by ring]
        rw [Real.mul_rpow (div_nonneg (by positivity) (mul_nonneg h1ms_pos.le hε.le)) hbr_nn]
      rw [heq]
      exact (inLpSeq_iff.mp hbr_lp).mul_left K_const
    obtain ⟨d, _, hd_tail⟩ := exists_tail_tsum_le hz_nn hz_sum (by norm_num : (0 : ℝ) < 1 / 2)
    let B_E : {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d} → ℝ := fun n ↦
      ∏ j ∈ Finset.range d, (r j / a j) ^ (n.1 j) * (c_tilde * (n.1 j : ℝ) + 1) ^ γ_tilde
    let B_F : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} → ℝ := fun n ↦
      if _ : ∃ j ∈ n.1.support, b j = 0 then 0 else
      ∏ j ∈ n.1.support,
        (c_tilde * (n.1 j : ℝ) + 1) ^ γ_tilde *
          ((b j * r j) * (∑ i ∈ n.1.support, (n.1 i : ℝ)) /
            ((1 - s) * ε * (n.1 j : ℝ))) ^ (n.1 j)
    let B : (ℕ →₀ ℕ) → ℝ := fun n ↦
      max 1 c *
        (B_E ⟨splitHead d n, splitHead_support_subset d n⟩ *
          B_F ⟨splitTail d n, splitTail_support_subset d n⟩)
    have hBE_nn : ∀ n, 0 ≤ B_E n := fun n ↦
      Finset.prod_nonneg fun j _ ↦ mul_nonneg
        (pow_nonneg (div_nonneg (by linarith [hr j]) (by linarith [hκ_gt.trans_le (hκ_le_a j)])) _)
        (by positivity)
    have hBF_nn : ∀ n, 0 ≤ B_F n := fun n ↦ by
      dsimp only [B_F]
      split_ifs
      · exact le_rfl
      · refine Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity) ?_
        exact pow_nonneg (div_nonneg
          (mul_nonneg (mul_nonneg (hb j) (by linarith [hr j]))
            (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg h1ms_pos.le hε.le) (Nat.cast_nonneg _))) _
    have hBE_sum : Summable (fun n ↦ B_E n ^ p) := by
      let fac : ℕ → ℕ → ℝ := fun j m ↦
        ((r j / a j) ^ m * (c_tilde * (m : ℝ) + 1) ^ γ_tilde) ^ p
      have hfac_eq : (fun n ↦ B_E n ^ p) =
          fun n ↦ ∏ j ∈ Finset.range d, fac j (n.1 j) := by
        ext n
        dsimp only [B_E, fac]
        exact (Real.finsetProd_rpow _ _ (fun j _ ↦ mul_nonneg
          (pow_nonneg (div_nonneg (by linarith [hr j])
            (by linarith [hκ_gt.trans_le (hκ_le_a j)])) _) (by positivity)) p).symm
      rw [hfac_eq]
      refine (tsum_headSubtype_prod_eq (f := fac) (fun j m ↦ Real.rpow_nonneg (by
        exact mul_nonneg (pow_nonneg (div_nonneg (by linarith [hr j])
          (by linarith [hκ_gt.trans_le (hκ_le_a j)])) _) (by positivity)) p) fun j _ ↦ ?_).1
      have hfac_simp : fac j = fun m : ℕ ↦
          ((r j / a j) ^ p) ^ m * (c_tilde * (m : ℝ) + 1) ^ (γ_tilde * p) := by
        ext m
        dsimp only [fac]
        have hfrac_nn : 0 ≤ r j / a j :=
          div_nonneg (by linarith [hr j]) (by linarith [hκ_gt.trans_le (hκ_le_a j)])
        rw [Real.mul_rpow (pow_nonneg hfrac_nn m) (by positivity),
          ← Real.rpow_natCast (r j / a j) m, ← Real.rpow_mul hfrac_nn, mul_comm (m : ℝ) p,
          Real.rpow_mul hfrac_nn, Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [hfac_simp]
      have ha_pos : 0 < a j := by linarith [hκ_gt.trans_le (hκ_le_a j)]
      have hratio_lt1 : (r j / a j) ^ p < 1 :=
        Real.rpow_lt_one (div_nonneg (by linarith [hr j]) ha_pos.le)
          ((div_lt_one ha_pos).mpr (hr_lt_a j)) hp0
      exact summable_pow_mul_poly (Real.rpow_nonneg
        (div_nonneg (by linarith [hr j]) ha_pos.le) p) hratio_lt1 hct_pos.le (by positivity)
    have hBF_sum : Summable (fun n ↦ B_F n ^ p) := by
      obtain ⟨htail_sum, _⟩ := summable_multinomial_tail hz_nn hz_sum hd_tail
      refine htail_sum.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hBF_nn n) p) fun n ↦ ?_
      dsimp only [B_F]
      split_ifs with h0
      · rw [Real.zero_rpow hp0.ne']
        exact mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hz_nn j) _)
      · have hle := multinomial_tail_rpow_le hp0 hp1 hs_lt hε hA1 hCξ_nn hc hγ
          (t := fun j ↦ b j * r j)
          (fun j ↦ mul_nonneg (hb j) (zero_le_one.trans (hr j))) hpoly n.1
        simpa only [c_tilde, γ_tilde, z] using hle
    have hmc_nn : 0 ≤ max 1 c := by positivity
    refine ⟨B, fun n ↦ mul_nonneg hmc_nn (mul_nonneg (hBE_nn _) (hBF_nn _)), ?_, ?_⟩
    · have hB_pow : (fun n : ℕ →₀ ℕ ↦ B n ^ p) = fun n ↦
          (max 1 c) ^ p *
            (B_E ⟨splitHead d n, splitHead_support_subset d n⟩ ^ p *
              B_F ⟨splitTail d n, splitTail_support_subset d n⟩ ^ p) := by
        ext n
        dsimp only [B]
        rw [Real.mul_rpow hmc_nn (mul_nonneg (hBE_nn _) (hBF_nn _)),
          Real.mul_rpow (hBE_nn _) (hBF_nn _)]
      rw [hB_pow]
      exact (summable_split_mul (fun n ↦ Real.rpow_nonneg (hBE_nn n) p)
        (fun n ↦ Real.rpow_nonneg (hBF_nn n) p) hBE_sum hBF_sum).1.mul_left _
    · intro seq hd0 hd_bd n
      have hB_nn : ∀ m, 0 ≤ B m := fun m ↦ mul_nonneg hmc_nn (mul_nonneg (hBE_nn _) (hBF_nn _))
      rcases eq_or_ne n 0 with rfl | hn0
      · have hB0 : B 0 = max 1 c := by
          dsimp only [B, B_E, B_F]
          simp [splitHead_apply, splitTail_apply]
        rw [hB0]
        exact hd0.trans (le_max_right _ _)
      · by_cases hb_zero : ∃ k₀ ∈ n.support, b k₀ = 0
        · obtain ⟨k₀, hk₀, hbk₀⟩ := hb_zero
          have h0 := eq_zero_of_exists_b_eq_zero hε hc hγ hξ_nn hξ_cont hξ_bdd hr hb hd_bd hn0
            hk₀ hbk₀
          simpa [h0] using hB_nn n
        · push Not at hb_zero
          have hb_pos : ∀ k ∈ n.support, 0 < b k := fun k hk ↦
            lt_of_le_of_ne (hb k) (Ne.symm (hb_zero k hk))
          let nF : ℕ →₀ ℕ := splitTail d n
          let K : ℕ := nF.support.sum nF
          let ω_tilde : ℕ → ℝ := fun j ↦
            if j ∈ n.support then
              if j < d then a j else a j + (1 - s) * ε * (n j : ℝ) / (b j * (K : ℝ))
            else 1
          let ρ_tilde : ℕ → ℝ := fun j ↦ zeta (ω_tilde j)
          have hω_ge1 : ∀ j, 1 ≤ ω_tilde j := fun j ↦ by
            dsimp only [ω_tilde]
            split_ifs
            · exact (hκ_gt.trans_le (hκ_le_a j)).le
            · have hextra : 0 ≤ (1 - s) * ε * (n j : ℝ) / (b j * (K : ℝ)) :=
                div_nonneg (mul_nonneg (mul_nonneg h1ms_pos.le hε.le)
                  (Nat.cast_nonneg _)) (mul_nonneg (hb j) (Nat.cast_nonneg _))
              linarith [hκ_gt.trans_le (hκ_le_a j)]
            · exact le_rfl
          have hρ_ge1 : ∀ j, 1 ≤ ρ_tilde j := fun j ↦ one_le_zeta (hω_ge1 j)
          have hρ_gt : ∀ k ∈ n.support, 1 < ρ_tilde k := fun k hk ↦ by
            refine one_lt_zeta ?_
            dsimp only [ω_tilde]
            rw [ite_eq_left hk]
            split_ifs
            · exact hκ_gt.trans_le (hκ_le_a k)
            · have hextra : 0 ≤ (1 - s) * ε * (n k : ℝ) / (b k * (K : ℝ)) :=
                div_nonneg (mul_nonneg (mul_nonneg h1ms_pos.le hε.le)
                  (Nat.cast_nonneg _)) (mul_nonneg (hb k) (Nat.cast_nonneg _))
              linarith [hκ_gt.trans_le (hκ_le_a k)]
          have hterm_adm : ∀ j : ℕ, ((ρ_tilde j + (ρ_tilde j)⁻¹) / 2 - 1) * b j =
              if j ∈ n.support then
                if j < d then (a j - 1) * b j
                else (a j - 1) * b j + (1 - s) * ε * (nF j : ℝ) / (K : ℝ)
              else 0 := fun j ↦ by
            dsimp only [ρ_tilde]
            rw [joukowskyReal_zeta (hω_ge1 j)]
            dsimp only [ω_tilde]
            split_ifs with hj hjd
            · rfl
            · have hbj : 0 < b j := hb_pos j hj
              have hj_nF : j ∈ nF.support := by
                rw [Finsupp.mem_support_iff] at hj ⊢
                simpa [nF, splitTail_apply, not_lt.mp hjd] using hj
              have hK_pos : 0 < K :=
                Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                  ⟨j, hj_nF, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_nF)⟩
              have hnF_eq : nF j = n j := by
                dsimp only [nF]
                rw [splitTail_apply, ite_eq_left (not_lt.mp hjd)]
              have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
              rw [hnF_eq]
              field_simp [hbj.ne', hK_real]
              ring
            · ring
          have hρ_adm : IsAdmissibleRho b ε ρ_tilde := by
            rw [isAdmissibleRho_iff]
            refine ⟨hρ_ge1, ?_, ?_⟩
            · refine summable_of_ne_finset_zero (s := n.support) fun j hj ↦ ?_
              rw [hterm_adm, ite_eq_right hj]
            · rw [tsum_eq_sum (s := n.support) fun j hj ↦ by rw [hterm_adm, ite_eq_right hj]]
              have hsum_split : (∑ j ∈ n.support, ((ρ_tilde j + (ρ_tilde j)⁻¹) / 2 - 1) * b j) =
                  (∑ j ∈ n.support, (a j - 1) * b j) +
                    ∑ j ∈ n.support,
                      (if j < d then 0 else (1 - s) * ε * (nF j : ℝ) / (K : ℝ)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [hterm_adm, ite_eq_left hj]
                split_ifs <;> ring
              have hpart1 : (∑ j ∈ n.support, (a j - 1) * b j) ≤ s * ε := by
                calc ∑ j ∈ n.support, (a j - 1) * b j
                  _ ≤ ∑' j : ℕ, (a j - 1) * b j :=
                      ha_sum_le.1.sum_le_tsum _ fun j _ ↦
                        mul_nonneg (by linarith [hκ_gt.trans_le (hκ_le_a j)]) (hb j)
                  _ ≤ s * ε := ha_sum_le.2
              have hpart2 :
                  (∑ j ∈ n.support,
                      if j < d then (0 : ℝ) else (1 - s) * ε * (nF j : ℝ) / (K : ℝ)) ≤
                    (1 - s) * ε := by
                have hfilt : (∑ j ∈ n.support,
                      if j < d then (0 : ℝ) else (1 - s) * ε * (nF j : ℝ) / (K : ℝ)) =
                    ∑ j ∈ nF.support, (1 - s) * ε * (nF j : ℝ) / (K : ℝ) := by
                  have hsub : nF.support = n.support.filter (d ≤ ·) :=
                    splitTail_support_eq_filter d n
                  rw [hsub, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  split_ifs with h1 h2 <;> first | omega | rfl
                rw [hfilt]
                rcases eq_or_ne K 0 with hK0 | hKne
                · have hsub0 : ∀ j ∈ nF.support, (1 - s) * ε * (nF j : ℝ) / (K : ℝ) = 0 := by
                    intro j _; simp [hK0]
                  rw [Finset.sum_eq_zero hsub0]
                  exact mul_nonneg h1ms_pos.le hε.le
                · have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKne
                  have hfac_sum :
                      (∑ j ∈ nF.support, (1 - s) * ε * (nF j : ℝ) / (K : ℝ)) =
                        ((1 - s) * ε / (K : ℝ)) * ∑ j ∈ nF.support, (nF j : ℝ) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ ↦ by ring
                  rw [hfac_sum]
                  have hsumK : (∑ j ∈ nF.support, (nF j : ℝ)) = (K : ℝ) := by exact_mod_cast rfl
                  rw [hsumK, div_mul_cancel₀ _ hK_real]
              rw [hsum_split]
              linarith
          have hd_raw := hd_bd n ρ_tilde hn0 hρ_adm hρ_gt
          have hξ_step : ∀ k ∈ n.support,
              ξ (ρ_tilde k) * (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ ≤
                (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) *
                  (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by
            intro k hk
            have hk_ge_κ : κ ≤ ρ_tilde k := by
              have hωk : κ ≤ ω_tilde k := by
                dsimp only [ω_tilde]
                rw [ite_eq_left hk]
                split_ifs
                · exact hκ_le_a k
                · have hextra : 0 ≤ (1 - s) * ε * (n k : ℝ) / (b k * (K : ℝ)) :=
                    div_nonneg (mul_nonneg (mul_nonneg h1ms_pos.le hε.le)
                      (Nat.cast_nonneg _)) (mul_nonneg (hb k) (Nat.cast_nonneg _))
                  linarith [hκ_le_a k]
              exact hωk.trans (self_le_zeta (ω_tilde k))
            have hξ_le : ξ (ρ_tilde k) ≤ c_tilde * (n k : ℝ) + 1 := by
              have hnk1 : (1 : ℝ) ≤ (n k : ℝ) := by
                exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
              calc ξ (ρ_tilde k) ≤ Cξ := hCξ _ hk_ge_κ
                _ ≤ c_tilde := le_max_left _ _
                _ ≤ c_tilde * (n k : ℝ) := le_mul_of_one_le_right hct_pos.le hnk1
                _ ≤ c_tilde * (n k : ℝ) + 1 := by linarith
            have hc_le : c * (n k : ℝ) + 1 ≤ c_tilde * (n k : ℝ) + 1 := by
              have : c ≤ c_tilde := le_max_right _ _
              gcongr
            have hc_pow_le : (c * (n k : ℝ) + 1) ^ γ ≤ (c_tilde * (n k : ℝ) + 1) ^ γ :=
              Real.rpow_le_rpow (by positivity) hc_le hγ.le
            have hcomb : ξ (ρ_tilde k) * (c * (n k : ℝ) + 1) ^ γ ≤
                (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by
              have h1 : ξ (ρ_tilde k) * (c * (n k : ℝ) + 1) ^ γ ≤
                  (c_tilde * (n k : ℝ) + 1) ^ (1 : ℝ) * (c_tilde * (n k : ℝ) + 1) ^ γ := by
                rw [Real.rpow_one]
                exact mul_le_mul hξ_le hc_pow_le (by positivity) (by positivity)
              have hgt0 : 0 < c_tilde * (n k : ℝ) + 1 := by positivity
              calc ξ (ρ_tilde k) * (c * (n k : ℝ) + 1) ^ γ
                _ ≤ (c_tilde * (n k : ℝ) + 1) ^ (1 : ℝ) * (c_tilde * (n k : ℝ) + 1) ^ γ := h1
                _ = (c_tilde * (n k : ℝ) + 1) ^ (1 + γ) := (Real.rpow_add hgt0 1 γ).symm
                _ = (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by dsimp only [γ_tilde]; ring_nf
            have hmid_nn : 0 ≤ (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) :=
              mul_nonneg (zpow_nonneg (zero_le_one.trans (hρ_ge1 k)) _)
                (pow_nonneg (zero_le_one.trans (hr k)) _)
            calc ξ (ρ_tilde k) * (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) *
                    (c * (n k : ℝ) + 1) ^ γ
              _ = ((ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k)) *
                    (ξ (ρ_tilde k) * (c * (n k : ℝ) + 1) ^ γ) := by ring
              _ ≤ ((ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k)) *
                    (c_tilde * (n k : ℝ) + 1) ^ γ_tilde :=
                  mul_le_mul_of_nonneg_left hcomb hmid_nn
              _ = (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) *
                    (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by ring
          have hd_step : |seq n| ≤ ∏ k ∈ n.support,
              (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by
            refine hd_raw.trans (Finset.prod_le_prod₀ (fun k hk ↦ ?_) hξ_step)
            exact mul_nonneg (mul_nonneg (mul_nonneg (hξ_nn _ (hρ_gt k hk))
              (zpow_nonneg (zero_le_one.trans (hρ_ge1 k)) _))
              (pow_nonneg (zero_le_one.trans (hr k)) _)) (by positivity)
          rw [prod_support_eq_splitHead_mul_splitTail d n (fun j m ↦
            (ρ_tilde j) ^ (-(m : ℤ)) * (r j) ^ m * (c_tilde * (m : ℝ) + 1) ^ γ_tilde)] at hd_step
          have hhead_bd :
              (∏ j ∈ (splitHead d n).support,
                (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                  (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde) ≤
                B_E ⟨splitHead d n, splitHead_support_subset d n⟩ := by
            have hsub : (splitHead d n).support ⊆ Finset.range d := splitHead_support_subset d n
            have hprod_expand :
                (∏ j ∈ (splitHead d n).support,
                  (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                    (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde) =
                  ∏ j ∈ Finset.range d,
                    (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                      (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde := by
              refine Finset.prod_subset hsub fun j _ hj ↦ ?_
              have h0 : splitHead d n j = 0 := Finsupp.notMem_support_iff.mp hj
              simp [h0]
            rw [hprod_expand]
            dsimp only [B_E]
            refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (mul_nonneg
              (zpow_nonneg (zero_le_one.trans (hρ_ge1 j)) _)
              (pow_nonneg (zero_le_one.trans (hr j)) _)) (by positivity)) fun j hj ↦ ?_
            have hjd : j < d := Finset.mem_range.mp hj
            by_cases hjs : j ∈ n.support
            · have ha_le_ρ : a j ≤ ρ_tilde j := by
                have hωj : a j = ω_tilde j := by
                  dsimp only [ω_tilde]; rw [ite_eq_left hjs, ite_eq_left hjd]
                exact hωj.le.trans (self_le_zeta (ω_tilde j))
              have ha_pos : 0 < a j := zero_lt_one.trans (hκ_gt.trans_le (hκ_le_a j))
              have hinv_le : (ρ_tilde j)⁻¹ ≤ (a j)⁻¹ := inv_anti₀ ha_pos ha_le_ρ
              have hzpow_le : (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) ≤
                  (a j)⁻¹ ^ (splitHead d n j) := by
                rw [zpow_neg, zpow_natCast, ← inv_pow]
                exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans (hρ_ge1 j))) hinv_le _
              calc (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                    (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde
                _ ≤ (a j)⁻¹ ^ (splitHead d n j) * (r j) ^ (splitHead d n j) *
                      (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hzpow_le
                        (pow_nonneg (zero_le_one.trans (hr j)) _))
                      (by positivity)
                _ = (r j / a j) ^ (splitHead d n j) *
                      (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde := by
                    rw [div_eq_mul_inv, mul_pow]; ring
            · have hj0 : splitHead d n j = 0 := by
                rw [splitHead_apply, ite_eq_left hjd]
                exact Finsupp.notMem_support_iff.mp hjs
              simp [hj0]
          have htail_bd :
              (∏ j ∈ (splitTail d n).support,
                (ρ_tilde j) ^ (-(splitTail d n j : ℤ)) * (r j) ^ (splitTail d n j) *
                  (c_tilde * (splitTail d n j : ℝ) + 1) ^ γ_tilde) ≤
                B_F ⟨splitTail d n, splitTail_support_subset d n⟩ := by
            have hno0 : ¬ ∃ j ∈ nF.support, b j = 0 := by
              rintro ⟨j, hj, hbj⟩
              have hj_n : j ∈ n.support := by
                have := splitTail_support_eq_filter d n ▸ hj
                exact (Finset.mem_filter.mp this).1
              exact hb_zero j hj_n hbj
            have hBF_eq : B_F ⟨splitTail d n, splitTail_support_subset d n⟩ =
                ∏ j ∈ nF.support,
                  (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde *
                    ((b j * r j) * (∑ i ∈ nF.support, (nF i : ℝ)) /
                      ((1 - s) * ε * (nF j : ℝ))) ^ (nF j) := by
              dsimp only [B_F]
              exact dite_eq_right hno0
            change (∏ j ∈ nF.support,
              (ρ_tilde j) ^ (-(nF j : ℤ)) * (r j) ^ (nF j) *
                (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde) ≤
              B_F ⟨splitTail d n, splitTail_support_subset d n⟩
            rw [hBF_eq]
            refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (mul_nonneg
              (zpow_nonneg (zero_le_one.trans (hρ_ge1 j)) _)
              (pow_nonneg (zero_le_one.trans (hr j)) _)) (by positivity)) fun j hj ↦ ?_
            have hj_filt := splitTail_support_eq_filter d n ▸ hj
            obtain ⟨hj_n, hdj⟩ := Finset.mem_filter.mp hj_filt
            have hnF_eq : nF j = n j := by
              dsimp only [nF]; rw [splitTail_apply, ite_eq_left hdj]
            have hbj : 0 < b j := hb_pos j hj_n
            have hK_pos : 0 < K :=
              Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                ⟨j, hj, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)⟩
            have hnj_pos : 0 < nF j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            have hfrac_pos : 0 < (1 - s) * ε * (nF j : ℝ) / (b j * (K : ℝ)) := by positivity
            have hlow_le_ρ : (1 - s) * ε * (nF j : ℝ) / (b j * (K : ℝ)) ≤ ρ_tilde j := by
              have hωj : ω_tilde j = a j + (1 - s) * ε * (n j : ℝ) / (b j * (K : ℝ)) := by
                dsimp only [ω_tilde]
                rw [ite_eq_left hj_n, ite_eq_right (not_lt.mpr hdj)]
              have ha_nn : 0 ≤ a j := by linarith [hκ_gt.trans_le (hκ_le_a j)]
              calc (1 - s) * ε * (nF j : ℝ) / (b j * (K : ℝ))
                _ = (1 - s) * ε * (n j : ℝ) / (b j * (K : ℝ)) := by rw [hnF_eq]
                _ ≤ ω_tilde j := by rw [hωj]; linarith
                _ ≤ ρ_tilde j := self_le_zeta _
            have hinv_le : (ρ_tilde j)⁻¹ ≤ (b j * (K : ℝ)) / ((1 - s) * ε * (nF j : ℝ)) := by
              simpa [inv_div] using inv_anti₀ hfrac_pos hlow_le_ρ
            have hzpow_le : (ρ_tilde j) ^ (-(nF j : ℤ)) ≤
                ((b j * (K : ℝ)) / ((1 - s) * ε * (nF j : ℝ))) ^ (nF j) := by
              rw [zpow_neg, zpow_natCast, ← inv_pow]
              exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans (hρ_ge1 j))) hinv_le _
            have hK_real : (∑ i ∈ nF.support, (nF i : ℝ)) = (K : ℝ) := by
              dsimp only [K]; norm_cast
            rw [hK_real]
            calc (ρ_tilde j) ^ (-(nF j : ℤ)) * (r j) ^ (nF j) *
                  (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde
              _ ≤ ((b j * (K : ℝ)) / ((1 - s) * ε * (nF j : ℝ))) ^ (nF j) * (r j) ^ (nF j) *
                    (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hzpow_le (pow_nonneg (zero_le_one.trans (hr j)) _))
                    (by positivity)
              _ = (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde *
                    ((b j * r j) * (K : ℝ) / ((1 - s) * ε * (nF j : ℝ))) ^ (nF j) := by
                  rw [mul_comm (((b j * (K : ℝ)) / ((1 - s) * ε * (nF j : ℝ))) ^ (nF j) *
                    (r j) ^ (nF j)) ((c_tilde * (nF j : ℝ) + 1) ^ γ_tilde), ← mul_pow]
                  congr 2; ring
          have htail_nn : 0 ≤ ∏ j ∈ (splitTail d n).support,
              (ρ_tilde j) ^ (-(splitTail d n j : ℤ)) * (r j) ^ (splitTail d n j) *
                (c_tilde * (splitTail d n j : ℝ) + 1) ^ γ_tilde :=
            Finset.prod_nonneg fun j _ ↦ mul_nonneg (mul_nonneg
              (zpow_nonneg (zero_le_one.trans (hρ_ge1 j)) _)
              (pow_nonneg (zero_le_one.trans (hr j)) _)) (by positivity)
          have hprod_le :
              (∏ j ∈ (splitHead d n).support,
                (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                  (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde) *
                (∏ j ∈ (splitTail d n).support,
                  (ρ_tilde j) ^ (-(splitTail d n j : ℤ)) * (r j) ^ (splitTail d n j) *
                    (c_tilde * (splitTail d n j : ℝ) + 1) ^ γ_tilde) ≤
                B n := by
            calc _ ≤ B_E ⟨splitHead d n, splitHead_support_subset d n⟩ *
                    B_F ⟨splitTail d n, splitTail_support_subset d n⟩ :=
                  mul_le_mul hhead_bd htail_bd htail_nn (hBE_nn _)
              _ ≤ max 1 c * (B_E ⟨splitHead d n, splitHead_support_subset d n⟩ *
                    B_F ⟨splitTail d n, splitTail_support_subset d n⟩) :=
                  le_mul_of_one_le_left (mul_nonneg (hBE_nn _) (hBF_nn _)) (le_max_left _ _)
          exact hd_step.trans hprod_le

/-- **Abstract $\ell^p$ summability lemma** (`arXiv_supplement_renamed.tex` Lemma
`lem:abstract-summability-1`): under `0 < p < 1`, `ε > 0`, `r ≥ 1`, `b ≥ 0`, `b ⊙ r ∈ ℓ^p`, and
`‖b ⊙ (r - 1)‖_1 < ε`, there exists a constant `C ≥ 0` depending only on `(p, ε, c, γ, ξ, r, b)`
such that every sequence `d` satisfying the admissible-$\bm{\rho}$ Cauchy-type bounds belongs to
`InLpSeq p d` with `lpQuasiNorm p d ≤ C`. -/
theorem abstract_summability_lp
    {p ε c γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hc : 0 < c) (hγ : 0 < γ)
    {ξ : ℝ → ℝ} (hξ_nn : ∀ t, 1 < t → 0 ≤ ξ t)
    (hξ_cont : ContinuousOn ξ (Set.Ioi 1))
    (hξ_bdd : ∃ R M : ℝ, 1 < R ∧ ∀ t ≥ R, ξ t ≤ M)
    {r b : ℕ → ℝ} (hr : ∀ j, 1 ≤ r j) (hb : ∀ j, 0 ≤ b j)
    (hbr_lp : InLpSeq p (fun j ↦ b j * r j))
    (hbr_l1_sum : Summable (fun j ↦ b j * (r j - 1)))
    (hbr_l1_lt : (∑' j : ℕ, b j * (r j - 1)) < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : (ℕ →₀ ℕ) → ℝ),
        |d 0| ≤ c →
        (∀ (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ), n ≠ 0 → IsAdmissibleRho b ε ρ →
          (∀ k ∈ n.support, 1 < ρ k) →
          |d n| ≤ ∏ k ∈ n.support,
            ξ (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ) →
        InLpSeq p d ∧ lpQuasiNorm p d ≤ C := by
  obtain ⟨B, hB_nn, hB_sum, hB_bd⟩ := exists_lp_majorant_of_cauchy_bound hp0 hp1 hε hc hγ
    hξ_nn hξ_cont hξ_bdd hr hb hbr_lp hbr_l1_sum hbr_l1_lt
  refine ⟨(∑' n : ℕ →₀ ℕ, B n ^ p) ^ (1 / p),
    Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (hB_nn n) p) _,
    fun d hd0 hd_bd ↦ ?_⟩
  have hd_le : ∀ n : ℕ →₀ ℕ, |d n| ^ p ≤ B n ^ p := fun n ↦
    Real.rpow_le_rpow (abs_nonneg _) (hB_bd d hd0 hd_bd n) hp0.le
  have hd_sum : Summable (fun n : ℕ →₀ ℕ ↦ |d n| ^ p) :=
    hB_sum.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (abs_nonneg _) p) hd_le
  refine ⟨inLpSeq_iff.mpr hd_sum, ?_⟩
  rw [lpQuasiNorm_def]
  exact Real.rpow_le_rpow (tsum_nonneg fun n ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (hd_sum.tsum_le_tsum hd_le hB_sum) (one_div_nonneg.mpr hp0.le)

end AbstractSummabilityLp

end Papers.arxiv_2609_36709
