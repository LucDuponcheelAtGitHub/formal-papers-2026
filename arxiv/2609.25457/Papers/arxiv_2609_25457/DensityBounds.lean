module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.Constants
public import Papers.arxiv_2609_25457.RepresentativeDensity
public import Papers.arxiv_2609_25457.Shell

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_25457.AllocationSharp
import Papers.arxiv_2609_25457.Capacity
import Papers.arxiv_2609_25457.CentreUpperBase
import Papers.arxiv_2609_25457.PatternCovering
import Papers.arxiv_2609_25457.PrimeEstimates
import Papers.arxiv_2609_25457.SurvivorsSharp

/-!
# Upper and Lower Density Bounds

Formalizes the sharp fixed-dimension density bounds from Francesco Cellarosi, *Density of large
holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- `exists_centre_upper`: upper bound for the density $\eta_{d,r,q}(R)$ of $R$-deep points
  (`prop:centre-upper`, `eq:centre-upper`).
- `representative_transfer_bound`: confinement and stationarity transfer
  $\mathbb{P}(\mathcal{E}(P_{d,q}(R), \Sigma)) \le (2L - 1)^d \lambda_{d,r,q}(R)$
  (`eq:representative-transfer`).
- `exists_representative_lower`: lower bound for the density $\lambda_{d,r,q}(R)$ of
  $R$-large component representatives (`prop:representative-lower`, `eq:representative-lower`).

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{prop:centre-upper}` (`\label{eq:centre-upper}`, lines 2551–2654): `exists_centre_upper`.
- `\label{eq:representative-event-count}`–`\label{eq:representative-transfer}` (lines 2989–3010):
  `representative_transfer_bound`.
- `\label{prop:representative-lower}` (`\label{eq:representative-lower}`, lines 2892–3154):
  `exists_representative_lower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal

/-! ### Elementary error-scale and survivor-stability helpers -/

section Helpers

private lemma uncoveredCount_le_windowCount (d r : ℕ) (q : ℝ≥0∞) (R u : ℝ)
    (v : ModelSpace d r) :
    uncoveredCount d r q R u v ≤ windowCount d q R := by
  rw [uncoveredCount_def, uncoveredFinset_def, windowCount_def]
  exact Finset.card_filter_le _ _

private lemma minUncoveredCount_le_windowCount (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    minUncoveredCount d r q R ≤ windowCount d q R :=
  (minUncoveredCount_le_uncoveredCount d r q R (fun _ ↦ 0)).trans
    (uncoveredCount_le_windowCount d r q R _ _)

private lemma log_ge_twenty_of_exp_exp_three {x : ℝ} (hx : Real.exp (Real.exp 3) ≤ x) :
    20 ≤ Real.log x := by
  have h1 : Real.exp 3 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 3)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have h2 : (20 : ℝ) ≤ Real.exp 3 := by
    have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hcube : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hcube]
    nlinarith [sq_nonneg (Real.exp 1)]
  linarith

private lemma log_log_ge_three_of_exp_exp_three {x : ℝ} (hx : Real.exp (Real.exp 3) ≤ x) :
    3 ≤ Real.log (Real.log x) := by
  have h1 : Real.exp 3 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 3)]
    exact Real.log_le_log (Real.exp_pos _) hx
  rw [← Real.log_exp 3]
  exact Real.log_le_log (Real.exp_pos 3) h1

private lemma errScale_le_four_mul_errScale {K N : ℝ}
    (hN : Real.exp (Real.exp 3) ≤ N) (hlo : N / 3 ≤ K) (hhi : K ≤ N) :
    errScale K ≤ 4 * errScale N := by
  have hN_pos : 0 < N := (Real.exp_pos _).trans_le hN
  have hK_pos : 0 < K := by linarith
  have hlogN20 : 20 ≤ Real.log N := log_ge_twenty_of_exp_exp_three hN
  have hlog3 : Real.log 3 ≤ 2 := by
    have h : (3 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith
    rw [← Real.log_exp 2]
    exact Real.log_le_log (by norm_num) h
  have hlogK_ge : Real.log N / 2 ≤ Real.log K := by
    have h1 : Real.log (N / 3) ≤ Real.log K := Real.log_le_log (by positivity) hlo
    rw [Real.log_div hN_pos.ne' (by norm_num)] at h1
    linarith
  have hlogK_le : Real.log K ≤ Real.log N := Real.log_le_log hK_pos hhi
  have hlogK_pos : 0 < Real.log K := by linarith
  have hlogN_pos : 0 < Real.log N := by linarith
  have hloglogK_nn : 0 ≤ Real.log (Real.log K) := Real.log_nonneg (by linarith)
  have hloglogK_le : Real.log (Real.log K) ≤ Real.log (Real.log N) :=
    Real.log_le_log hlogK_pos hlogK_le
  rw [errScale_def, errScale_def]
  have hnum : K * (Real.log (Real.log K)) ^ 2 ≤ N * (Real.log (Real.log N)) ^ 2 :=
    mul_le_mul hhi (pow_le_pow_left₀ hloglogK_nn hloglogK_le 2) (sq_nonneg _) hN_pos.le
  have hden : (Real.log N / 2) ^ 2 ≤ (Real.log K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlogK_ge 2
  calc K * (Real.log (Real.log K)) ^ 2 / (Real.log K) ^ 2
      ≤ N * (Real.log (Real.log N)) ^ 2 / (Real.log N / 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 * (N * (Real.log (Real.log N)) ^ 2 / (Real.log N) ^ 2) := by ring

private lemma div_log_cube_le_errScale {N : ℝ} (hN : Real.exp (Real.exp 3) ≤ N) :
    N / (Real.log N) ^ 3 ≤ errScale N := by
  have hN_pos : 0 < N := (Real.exp_pos _).trans_le hN
  have hlogN : 20 ≤ Real.log N := log_ge_twenty_of_exp_exp_three hN
  have hloglogN : 3 ≤ Real.log (Real.log N) := log_log_ge_three_of_exp_exp_three hN
  rw [errScale_def]
  have h1 : (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := by
    have : 1 ≤ Real.log N := by linarith
    nlinarith [sq_nonneg (Real.log N)]
  have h2 : N / (Real.log N) ^ 3 ≤ N / (Real.log N) ^ 2 :=
    div_le_div_of_nonneg_left hN_pos.le (by positivity) h1
  have h3 : (1 : ℝ) ≤ (Real.log (Real.log N)) ^ 2 := by nlinarith
  have h4 : N / (Real.log N) ^ 2 ≤ N * (Real.log (Real.log N)) ^ 2 / (Real.log N) ^ 2 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  exact h2.trans h4

private lemma rpow_cutoff_le_mul_rpow {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {c_d R K a : ℝ} (hc_d : 0 < c_d) (ha : 0 < a) (hR : 0 ≤ R)
    (hK : (c_d / 3) * R ^ d ≤ K) :
    (a * R) ^ (1 / (r : ℝ)) ≤
      (a ^ d * 3 / c_d) ^ (1 / ((d * r : ℕ) : ℝ)) * K ^ (1 / ((d * r : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) := by positivity
  have hK_nn : 0 ≤ K := le_trans (by positivity) hK
  have hpow : (a * R) ^ d ≤ (a ^ d * 3 / c_d) * K := by
    rw [mul_pow]
    have hR_le : R ^ d ≤ (3 / c_d) * K := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_d]
      linarith
    calc a ^ d * R ^ d ≤ a ^ d * ((3 / c_d) * K) :=
          mul_le_mul_of_nonneg_left hR_le (pow_nonneg ha.le d)
      _ = (a ^ d * 3 / c_d) * K := by ring
  have h1 := Real.rpow_le_rpow (pow_nonneg (mul_nonneg ha.le hR) d) hpow
    (by positivity : (0 : ℝ) ≤ 1 / ((d * r : ℕ) : ℝ))
  have hlhs : ((a * R) ^ d) ^ (1 / ((d * r : ℕ) : ℝ)) = (a * R) ^ (1 / (r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg ha.le hR)]
    congr 1
    push_cast
    field_simp [hd_pos.ne', hr_pos.ne']
  rw [hlhs, Real.mul_rpow (by positivity) hK_nn] at h1
  exact h1

private lemma abs_Psi_sub_K0_le {d r : ℕ} (hdr : 1 < d * r)
    {C_psi C₁ N K : ℝ} (hC_psi : 0 < C_psi) (hC₁ : 0 < C₁)
    (hPsi : ∀ {x E : ℝ}, 3 ≤ x → |E| ≤ x / 2 →
      |Psi ((d * r : ℕ) : ℝ) (x + E) - Psi ((d * r : ℕ) : ℝ) x| ≤
        C_psi * |E| * Real.log x)
    (hN : Real.exp (Real.exp 3) ≤ N)
    (hlogN : 6 * C₁ ≤ (Real.log N) ^ 4)
    {q : ℝ≥0∞} {R : ℝ} (hN_eq : N = (windowCount d q R : ℝ))
    (hdiff : |K - K0Const d r q R| ≤ C₁ * N / (Real.log N) ^ 4) :
    N / 3 ≤ K ∧
      |Psi ((d * r : ℕ) : ℝ) K - Psi ((d * r : ℕ) : ℝ) (K0Const d r q R)| ≤
        (C_psi * C₁) * errScale N := by
  have hs2 : (2 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hz1 : 1 < zetaReal ((d * r : ℕ) : ℝ) := one_lt_zetaReal (by linarith)
  have hz2 : zetaReal ((d * r : ℕ) : ℝ) < 2 := zetaReal_lt_two hs2
  have hz_pos : 0 < zetaReal ((d * r : ℕ) : ℝ) := by linarith
  have hN_pos : 0 < N := (Real.exp_pos _).trans_le hN
  have hlogN20 : 20 ≤ Real.log N := log_ge_twenty_of_exp_exp_three hN
  have hN_ge6 : 6 ≤ N := by
    have hlog6 : Real.log 6 ≤ 20 := by
      have : (6 : ℝ) ≤ Real.exp 20 := by
        have h20 : (20 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
        linarith
      rw [← Real.log_exp 20]
      exact Real.log_le_log (by norm_num) this
    exact (Real.log_le_log_iff (by norm_num) hN_pos).mp (hlog6.trans hlogN20)
  set K₀ := K0Const d r q R
  have hK₀_eq : K₀ = N / zetaReal ((d * r : ℕ) : ℝ) := by
    dsimp only [K₀]; rw [K0Const_def, hN_eq]
  have hK₀_lo : N / 2 ≤ K₀ := by
    rw [hK₀_eq]
    exact div_le_div_of_nonneg_left hN_pos.le hz_pos hz2.le
  have hK₀_hi : K₀ ≤ N := by
    rw [hK₀_eq]
    exact div_le_self hN_pos.le hz1.le
  have hK₀_ge3 : 3 ≤ K₀ := by linarith
  have hdiff_sixth : |K - K₀| ≤ N / 6 := by
    have h1 : C₁ * N / (Real.log N) ^ 4 ≤ C₁ * N / (6 * C₁) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogN
    have h2 : C₁ * N / (6 * C₁) = N / 6 := by field_simp [hC₁.ne']
    exact hdiff.trans (h1.trans_eq h2)
  have hK_ge : N / 3 ≤ K := by
    have := (abs_le.mp hdiff_sixth).1
    linarith
  have hdiff_half : |K - K₀| ≤ K₀ / 2 := by linarith
  have hPsi_diff : |Psi ((d * r : ℕ) : ℝ) K - Psi ((d * r : ℕ) : ℝ) K₀| ≤
      C_psi * |K - K₀| * Real.log K₀ := by
    simpa [add_sub_cancel] using hPsi hK₀_ge3 hdiff_half
  have hlogK₀_le : Real.log K₀ ≤ Real.log N := Real.log_le_log (by linarith) hK₀_hi
  have hlogK₀_nn : 0 ≤ Real.log K₀ := Real.log_nonneg (by linarith)
  have hstep : C_psi * |K - K₀| * Real.log K₀ ≤ (C_psi * C₁) * (N / (Real.log N) ^ 3) := by
    calc C_psi * |K - K₀| * Real.log K₀
        ≤ C_psi * (C₁ * N / (Real.log N) ^ 4) * Real.log N := by
          refine mul_le_mul ?_ hlogK₀_le hlogK₀_nn (by positivity)
          exact mul_le_mul_of_nonneg_left hdiff hC_psi.le
      _ = (C_psi * C₁) * (N / (Real.log N) ^ 3) := by
          have hne : Real.log N ≠ 0 := by linarith
          field_simp [hne]
  exact ⟨hK_ge, hPsi_diff.trans (hstep.trans
    (mul_le_mul_of_nonneg_left (div_log_cube_le_errScale hN) (by positivity)))⟩

private lemma exists_avoiding_primeCoord {d r : ℕ} (T : Finset (Fin d → ℤ)) (p : Nat.Primes)
    (hlt : patternModCount d r T p < (p : ℕ) ^ (d * r)) :
    ∃ w : PrimeCoord d r p, ∀ m ∈ T, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ w := by
  classical
  have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  let img : Finset (PrimeCoord d r p) := T.image (fun m i ↦ (m i : ZMod ((p : ℕ) ^ r)))
  have hcard_lt : img.card < (Finset.univ : Finset (PrimeCoord d r p)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [ZMod.card, ← pow_mul, mul_comm r d]
    simpa [img, patternModCount_def] using hlt
  have hne : ((Finset.univ : Finset (PrimeCoord d r p)) \ img).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact (Finset.card_le_card hsub).not_gt hcard_lt
  obtain ⟨w, hw⟩ := hne
  refine ⟨w, fun m hm heq ↦ (Finset.mem_sdiff.mp hw).2 ?_⟩
  exact Finset.mem_image.mpr ⟨m, hm, heq⟩

private lemma neg_log_one_sub_le_four_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 3 / 4) :
    -Real.log (1 - u) ≤ 4 * u := by
  have hpos : 0 < 1 - u := by linarith
  rw [← Real.log_inv]
  calc Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    _ = u / (1 - u) := by field_simp [hpos.ne']; ring
    _ ≤ u / (1 / 4) := div_le_div_of_nonneg_left hu0 (by norm_num) (by linarith)
    _ = 4 * u := by ring

private lemma exists_log_pow_le_rpow (r : ℕ) (hr : 1 ≤ r) :
    ∃ R_a : ℝ, 3 ≤ R_a ∧ ∀ {R : ℝ}, R_a ≤ R →
      (Real.log R) ^ 6 ≤ R ∧ (Real.log R) ^ 2 ≤ R ^ (1 / (r : ℝ)) := by
  have h1 : ∀ᶠ R : ℝ in atTop, (Real.log R) ^ 6 ≤ R := by
    have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)
    filter_upwards [ho.bound (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (1 : ℝ)]
      with R hR hR1
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
    have hrpow_nn : 0 ≤ R ^ (1 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn, one_mul] at hR
    calc (Real.log R) ^ 6 ≤ (R ^ (1 / 6 : ℝ)) ^ 6 := pow_le_pow_left₀ hlog_nn hR 6
      _ = (R ^ (1 / 6 : ℝ)) ^ ((6 : ℕ) : ℝ) := (Real.rpow_natCast _ 6).symm
      _ = R ^ ((1 / 6 : ℝ) * (6 : ℕ)) := (Real.rpow_mul (by linarith) _ _).symm
      _ = R := by norm_num
  have h2 : ∀ᶠ R : ℝ in atTop, (Real.log R) ^ 2 ≤ R ^ (1 / (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (2 * (r : ℝ)) by positivity)
    filter_upwards [ho.bound (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (1 : ℝ)]
      with R hR hR1
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
    have hrpow_nn : 0 ≤ R ^ (1 / (2 * (r : ℝ))) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn, one_mul] at hR
    have hexp : 1 / (2 * (r : ℝ)) * ((2 : ℕ) : ℝ) = 1 / (r : ℝ) := by
      push_cast; field_simp [hr_pos.ne']
    calc (Real.log R) ^ 2 ≤ (R ^ (1 / (2 * (r : ℝ)))) ^ 2 := pow_le_pow_left₀ hlog_nn hR 2
      _ = (R ^ (1 / (2 * (r : ℝ)))) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = R ^ (1 / (2 * (r : ℝ)) * ((2 : ℕ) : ℝ)) := (Real.rpow_mul (by linarith) _ _).symm
      _ = R ^ (1 / (r : ℝ)) := by rw [hexp]
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (h1.and h2)
  exact ⟨max 3 R₀, le_max_left _ _, fun {R} hR ↦ hR₀ R ((le_max_right _ _).trans hR)⟩

end Helpers

/-! ### Upper bound for the density of $R$-deep points -/

section CentreUpper

/-- Proposition `\label{prop:centre-upper}`: for fixed integers
$d, r \ge 1$ with $s = dr > 1$, there exist constants $C^{\mathrm{up}}_{d,r} > 0$ and
$R_1(d, r) \ge 3$ such that for all $R \ge R_1(d, r)$ and $1 \le q \le \infty$,
$-\log \eta_{d,r,q}(R) \ge \Psi_s(K^0_{d,r,q}(R)) - C^{\mathrm{up}}_{d,r} \mathcal{R}(N_{d,q}(R))$.
-/
theorem exists_centre_upper {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r) :
    ∃ C_up > 0, ∃ R₁ : ℝ, 3 ≤ R₁ ∧ ∀ {R : ℝ}, R₁ ≤ R → ∀ {q : ℝ≥0∞}, 1 ≤ q →
      Psi ((d * r : ℕ) : ℝ) (K0Const d r q R) - C_up * errScale (windowCount d q R : ℝ) ≤
        -Real.log (deepDensity d r q R) := by
  have hs2 : 2 ≤ d * r := by omega
  obtain ⟨R_win, c_d, _C_d, hR_win, hc_d_pos, _, hwin⟩ := exists_windowCount_asymp hd
  obtain ⟨R_surv, C₁, hR_surv, hC₁_pos, hsurv⟩ := exists_survivors_sharp hd hr hs2
  obtain ⟨C_psi, hC_psi_pos, hPsi_stab⟩ := exists_abs_Psi_add_sub_Psi_le hs2
  let B : ℝ := ((2 : ℝ) ^ d * 3 / c_d) ^ (1 / ((d * r : ℕ) : ℝ))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨K₀, _hK₀, M, hM_pos, halloc⟩ := exists_neg_log_totalAllocWeight_psi hs2 hB_pos
  let R₁ : ℝ := max (max R_win R_surv)
    (max (Real.exp (Real.exp 3))
      (max (Real.exp (6 * C₁ + 1)) (max (3 * (K₀ : ℝ)) ((2 : ℝ) ^ r))))
  have hR₁_ge3 : 3 ≤ R₁ :=
    hR_win.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨4 * M + C_psi * C₁, by positivity, R₁, hR₁_ge3, fun {R} hR {q} hq ↦ ?_⟩
  have hR_win_le : R_win ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR_surv_le : R_surv ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hR_exp3 : Real.exp (Real.exp 3) ≤ R :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_expC : Real.exp (6 * C₁ + 1) ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
  have hR_K0 : 3 * (K₀ : ℝ) ≤ R :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hR
  have hR_2r : (2 : ℝ) ^ r ≤ R :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hR
  have hR0 : 0 ≤ R := by linarith [hR₁_ge3.trans hR]
  have hwin_R := hwin hR_win_le hq
  set N : ℝ := (windowCount d q R : ℝ)
  set K : ℕ := minUncoveredCount d r q R
  set z : ℝ := (2 * R) ^ (1 / (r : ℝ))
  have hN_exp3 : Real.exp (Real.exp 3) ≤ N := hR_exp3.trans hwin_R.2.2.1
  have hlogN_ge : 6 * C₁ ≤ (Real.log N) ^ 4 := by
    have hlogR : 6 * C₁ + 1 ≤ Real.log R := by
      rw [← Real.log_exp (6 * C₁ + 1)]
      exact Real.log_le_log (Real.exp_pos _) hR_expC
    have hlogN1 : 1 ≤ Real.log N := by linarith [hwin_R.2.2.2.1, hC₁_pos]
    have hpow : Real.log N ≤ (Real.log N) ^ 4 := by
      have hsq : Real.log N ≤ (Real.log N) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log N)]
    linarith [hwin_R.2.2.2.1]
  have hsurv_K : |(K : ℝ) - K0Const d r q R| ≤ C₁ * N / (Real.log N) ^ 4 :=
    (hsurv hR_surv_le hq).2.2
  obtain ⟨hK_ge_N3, hPsi_diff⟩ :=
    abs_Psi_sub_K0_le hdr hC_psi_pos hC₁_pos hPsi_stab hN_exp3 hlogN_ge rfl hsurv_K
  have hK_le_N : (K : ℝ) ≤ N := Nat.cast_le.mpr (minUncoveredCount_le_windowCount d r q R)
  have hK_ge_K0 : K₀ ≤ K := by
    have : (K₀ : ℝ) ≤ (K : ℝ) := by linarith [hwin_R.2.2.1]
    exact_mod_cast this
  have hz_ge2 : 2 ≤ z := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have h2r_le : (2 : ℝ) ^ r ≤ 2 * R := by linarith
    have h1 := Real.rpow_le_rpow (by positivity) h2r_le (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr_pos.ne',
      Real.rpow_one] at h1
    exact h1
  have hK_ge_cd : (c_d / 3) * R ^ d ≤ (K : ℝ) := by linarith [hwin_R.1]
  have hz_le : z ≤ B * (K : ℝ) ^ (1 / ((d * r : ℕ) : ℝ)) :=
    rpow_cutoff_le_mul_rpow hd hr hc_d_pos two_pos hR0 hK_ge_cd
  have halloc_K := halloc K hK_ge_K0 z hz_ge2 hz_le
  have hdeep_le := deepDensity_le_totalAllocWeight hr hdr hq hR0
  have hdeep_pos := deepDensity_pos hdr (q := q) (R := R)
  have hlog_le : -Real.log (totalAllocWeight ((d * r : ℕ) : ℝ) K z) ≤
      -Real.log (deepDensity d r q R) :=
    neg_le_neg (Real.log_le_log hdeep_pos hdeep_le)
  have herr_le : errScale (K : ℝ) ≤ 4 * errScale N :=
    errScale_le_four_mul_errScale hN_exp3 hK_ge_N3 hK_le_N
  have h1 := (abs_le.mp halloc_K).1
  have h2 := (abs_le.mp hPsi_diff).1
  nlinarith

end CentreUpper

/-! ### Confinement transfer and lower bound for the representative density -/

section RepresentativeLower

/-- Confinement and stationarity transfer (`\label{eq:representative-event-count}`–
`\label{eq:representative-transfer}`): if $P_{d,q}(R)$ is contained in the shell interior
$I = \{m : \|m - z\|_\infty < L\}$ with $L \ge 1$, then
$\mathbb{P}(\mathcal{E}(P_{d,q}(R), \Sigma)) \le (2L - 1)^d \lambda_{d,r,q}(R)$. -/
theorem representative_transfer_bound {d r : ℕ} (hdr : 1 < d * r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {z : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L)
    (hsub : windowFinset d q R ⊆ shellInteriorFinset d z L) :
    (modelProb d r).real (patternEvent d r (shellFinset d z L) (windowFinset d q R)) ≤
      (((2 * L - 1) ^ d : ℕ) : ℝ) * repDensity d r q R := by
  let I := shellInteriorFinset d z L
  let E := patternEvent d r (shellFinset d z L) (windowFinset d q R)
  have hE_sub : E ⊆ ⋃ t ∈ I, {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} := by
    intro ω hω
    rw [mem_patternEvent_iff] at hω
    let W := randomNonRFree d r ω
    have h0P : (0 : Fin d → ℤ) ∈ windowFinset d q R := zero_mem_windowFinset hR
    have h0W : (0 : Fin d → ℤ) ∈ W := hω.2 0 h0P
    have h0I : (0 : Fin d → ℤ) ∈ shellInterior d z L := by
      simpa [shellInterior_def] using hsub h0P
    have hdisj : Disjoint W (shellSet d z L) := by
      rw [Set.disjoint_left]
      intro m hmW hmS
      have hmS' : m ∈ shellFinset d z L := by simpa [shellSet_def] using hmS
      rcases mem_randomNonRFree_iff.mp hmW with ⟨p, hp⟩
      obtain ⟨i, hi⟩ := (mem_randomRFree_iff.mp (hω.1 m hmS')) p
      exact hi (hp i)
    let H := (inducedLatticeGraph W).connectedComponentMk ⟨0, h0W⟩
    have h0H : (0 : Fin d → ℤ) ∈ Subtype.val '' H.supp :=
      ⟨⟨0, h0W⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    obtain ⟨hH_sub, hH_fin⟩ := connectedComponent_subset_shellInterior hL hdisj h0H h0I
    have h0_core : (0 : Fin d → ℤ) ∈ coreSetFor d q R W H := by
      rw [mem_coreSetFor_iff_window_subset hq hR h0H]
      rintro _ ⟨n, hn, rfl⟩
      dsimp only
      rw [zero_add]
      exact hω.2 n (by simpa [window_def] using hn)
    have hcore_ne : (coreSetFor d q R W H).Nonempty := ⟨0, h0_core⟩
    let hcore_fin : (coreSetFor d q R W H).Finite :=
      (hH_fin.image Subtype.val).subset (coreSetFor_subset_verts d q R W H)
    let t := lexMin (coreSetFor d q R W H) hcore_fin hcore_ne
    have htI : t ∈ I := by
      have ht_core : t ∈ coreSetFor d q R W H := lexMin_mem hcore_fin hcore_ne
      have ht_int : t ∈ shellInterior d z L := hH_sub (coreSetFor_subset_verts d q R W H ht_core)
      rw [mem_shellInteriorFinset_iff]
      exact mem_shellInterior_iff.mp ht_int
    have ht_rep : t ∈ randomRepSet d r q R ω := by
      rw [randomRepSet_def, mem_repSetFor_iff]
      exact ⟨H, hH_fin, lexMin_mem hcore_fin hcore_ne, fun y hy ↦ lexMin_le hcore_fin hcore_ne hy⟩
    exact Set.mem_iUnion₂.mpr ⟨t, htI, ht_rep⟩
  have hmeas_le : modelProb d r E ≤
      ∑ t ∈ I, modelProb d r {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} :=
    (measure_mono hE_sub).trans (measure_biUnion_finset_le I _)
  have hreal_le : (modelProb d r).real E ≤
      ∑ t ∈ I, (modelProb d r).real {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} := by
    rw [measureReal_def]
    have hfin : ∑ t ∈ I, modelProb d r {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
    calc (modelProb d r E).toReal
        ≤ (∑ t ∈ I, modelProb d r {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω}).toReal :=
          ENNReal.toReal_mono hfin hmeas_le
      _ = ∑ t ∈ I, (modelProb d r).real {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} := by
          rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hsum_eq : ∑ t ∈ I, (modelProb d r).real {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} =
      (((2 * L - 1) ^ d : ℕ) : ℝ) * repDensity d r q R := by
    have hstat : ∀ t ∈ I,
        (modelProb d r).real {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} =
          repDensity d r q R := fun t _ ↦ by
      rw [measureReal_modelProb_mem_randomRepSet, ← repDensity_eq_modelProb hdr]
    rw [Finset.sum_congr rfl hstat, Finset.sum_const, nsmul_eq_mul,
      card_shellInteriorFinset d z hL]
  exact hreal_le.trans_eq hsum_eq

private lemma sharp_lower_positivity_bound {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 16 * (d : ℝ) ≤ R)
    {S : Finset (Fin d → ℤ)}
    (hc : ∀ p : Nat.Primes, patternModCount d r S p ≤ 2 * d * (p : ℕ) ^ (r * (d - 1)))
    {K : ℕ} (hK_le : K ≤ windowCount d q R)
    {p : Nat.Primes} (hp : (3 * R) ^ (1 / (r : ℝ)) < (p : ℝ)) :
    (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)) ≤ 3 / 4 ∧
      K + patternModCount d r S p < (p : ℕ) ^ (d * r) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hR_pos : 0 < R := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hpr : 3 * R < ((p : ℕ) : ℝ) ^ r := by
    have h1 := pow_lt_pow_left₀ hp (Real.rpow_nonneg (by positivity) _) (by omega : r ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne',
      Real.rpow_one] at h1
    exact h1
  have hps : (3 * R) ^ d < ((p : ℕ) : ℝ) ^ (d * r) := by
    rw [mul_comm d r, pow_mul]
    exact pow_lt_pow_left₀ hpr (by positivity) (by omega)
  have hsplit : ((p : ℕ) : ℝ) ^ (d * r) =
      ((p : ℕ) : ℝ) ^ (r * (d - 1)) * ((p : ℕ) : ℝ) ^ r := by
    rw [← pow_add]; congr 1; zify [hd]; ring
  have hc_ratio : (patternModCount d r S p : ℝ) ≤ ((p : ℕ) : ℝ) ^ (d * r) / 24 := by
    have hc_r : (patternModCount d r S p : ℝ) ≤
        2 * (d : ℝ) * ((p : ℕ) : ℝ) ^ (r * (d - 1)) := by exact_mod_cast hc p
    have h48d : 48 * (d : ℝ) ≤ ((p : ℕ) : ℝ) ^ r := by linarith
    rw [hsplit]
    have : 2 * (d : ℝ) ≤ ((p : ℕ) : ℝ) ^ r / 24 := by linarith
    calc (patternModCount d r S p : ℝ)
        ≤ 2 * (d : ℝ) * ((p : ℕ) : ℝ) ^ (r * (d - 1)) := hc_r
      _ ≤ (((p : ℕ) : ℝ) ^ r / 24) * ((p : ℕ) : ℝ) ^ (r * (d - 1)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ((p : ℕ) : ℝ) ^ (r * (d - 1)) * ((p : ℕ) : ℝ) ^ r / 24 := by ring
  have hden_ge : (23 / 24 : ℝ) * (3 * R) ^ d <
      ((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ) := by
    have h1 : (23 / 24 : ℝ) * ((p : ℕ) : ℝ) ^ (d * r) ≤
        ((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ) := by linarith
    nlinarith
  have hden_pos : 0 < ((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ) :=
    lt_trans (by positivity) hden_ge
  have hK_ub : (K : ℝ) ≤ (33 / 16 : ℝ) ^ d * R ^ d := by
    have hsand := (lattice_sandwich (d := d) hq hR_pos.le).2
    have hvol := unitBallVol_le_two_pow d hq
    have hδ := deltaConst_le_half_dim hd hq
    have hRδ_nn : 0 ≤ R + deltaConst d q := add_nonneg hR_pos.le (deltaConst_nonneg d q)
    have hRδ : R + deltaConst d q ≤ (33 / 32 : ℝ) * R := by linarith
    calc (K : ℝ) ≤ (windowCount d q R : ℝ) := Nat.cast_le.mpr hK_le
      _ ≤ unitBallVol d q * (R + deltaConst d q) ^ d := hsand
      _ ≤ (2 : ℝ) ^ d * ((33 / 32 : ℝ) * R) ^ d :=
          mul_le_mul hvol (pow_le_pow_left₀ hRδ_nn hRδ d) (pow_nonneg hRδ_nn d) (by positivity)
      _ = (33 / 16 : ℝ) ^ d * R ^ d := by
          rw [mul_pow (33 / 32 : ℝ) R d, ← mul_assoc, ← mul_pow (2 : ℝ) (33 / 32 : ℝ) d]
          norm_num
  have hpow_le : (11 / 16 : ℝ) ^ d ≤ 11 / 16 := by
    calc (11 / 16 : ℝ) ^ d ≤ (11 / 16 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = 11 / 16 := pow_one _
  have hratio : (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)) ≤ 3 / 4 := by
    rw [div_le_iff₀ hden_pos]
    have h1 : (33 / 16 : ℝ) ^ d * R ^ d = (11 / 16 : ℝ) ^ d * (3 * R) ^ d := by
      rw [mul_pow (3 : ℝ) R d, ← mul_assoc, ← mul_pow (11 / 16 : ℝ) 3 d]
      norm_num
    have h2 : (11 / 16 : ℝ) ^ d * (3 * R) ^ d ≤ (11 / 16 : ℝ) * (3 * R) ^ d :=
      mul_le_mul_of_nonneg_right hpow_le (by positivity)
    have h3 : (11 / 16 : ℝ) * (3 * R) ^ d ≤ (3 / 4 : ℝ) * ((23 / 24 : ℝ) * (3 * R) ^ d) := by
      have : (0 : ℝ) ≤ (3 * R) ^ d := by positivity
      nlinarith
    linarith [hK_ub, h1, h2, h3, hden_ge]
  have hlt_real : (K : ℝ) + (patternModCount d r S p : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := by
    have hK_lt : (K : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ) := by
      have := (div_le_iff₀ hden_pos).mp hratio
      linarith
    linarith
  exact ⟨hratio, by exact_mod_cast hlt_real⟩

private lemma shell_tail_sum_le {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r)
    {R Y C₃ : ℝ} (hC₃ : 0 < C₃) (hR3 : shellR3 d r ≤ R) (hlogR20 : 20 ≤ Real.log R)
    (hshellY_le_Y : shellY r R ≤ Y)
    {S : Finset (Fin d → ℤ)}
    (hc_face : ∀ p : Nat.Primes, patternModCount d r S p ≤ 2 * d * (p : ℕ) ^ (r * (d - 1)))
    (hc_lt : ∀ p : Nat.Primes, Y < (p : ℝ) → patternModCount d r S p < (p : ℕ) ^ (d * r))
    (hsum_shell : Summable (fun p : Nat.Primes ↦
      if shellY r R < (p : ℝ) then
        -Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
      else 0))
    (hbound_shell : (∑' p : Nat.Primes,
      if shellY r R < (p : ℝ) then
        -Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
      else 0) ≤ C₃ * Real.log (Real.log R)) :
    -(∑' p : Nat.Primes,
      if Y < (p : ℝ) then
        Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
      else 0) ≤ C₃ * (Real.log R) ^ 4 := by
  have hsum_Y : Summable (fun p : Nat.Primes ↦
      if Y < (p : ℝ) then
        -Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
      else 0) :=
    (summable_log_one_sub_patternModCount hdr S Y hc_lt).neg.congr fun p ↦ by
      split_ifs <;> simp
  have hneg_eq : -(∑' p : Nat.Primes,
      if Y < (p : ℝ) then
        Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
      else 0) =
      ∑' p : Nat.Primes,
        if Y < (p : ℝ) then
          -Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
        else 0 := by
    rw [← tsum_neg]; congr 1; funext p; split_ifs <;> simp
  rw [hneg_eq]
  have hle_shell : (∑' p : Nat.Primes,
      if Y < (p : ℝ) then
        -Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
      else 0) ≤
      ∑' p : Nat.Primes,
        if shellY r R < (p : ℝ) then
          -Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
        else 0 := by
    refine hsum_Y.tsum_le_tsum (fun p ↦ ?_) hsum_shell
    by_cases h1 : Y < (p : ℝ) <;> by_cases h2 : shellY r R < (p : ℝ)
    · simp [h1, h2]
    · exact absurd (hshellY_le_Y.trans_lt h1) h2
    · simp only [h1, h2, ↓reduceIte]
      have hrat := shell_ratio_le_half hd hr hR3 hc_face h2
      have hu_nn : 0 ≤ (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) := by positivity
      have h1u : 1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) ≤ 1 := by linarith
      have h1u_pos : 0 < 1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) := by linarith
      linarith [Real.log_nonpos h1u_pos.le h1u]
    · simp [h1, h2]
  have hloglog_le : Real.log (Real.log R) ≤ (Real.log R) ^ 4 := by
    have h1 : Real.log (Real.log R) ≤ Real.log R :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : Real.log R ≤ (Real.log R) ^ 4 := le_self_pow₀ (by linarith) (by norm_num : 4 ≠ 0)
    exact h1.trans h2
  exact (hle_shell.trans hbound_shell).trans (mul_le_mul_of_nonneg_left hloglog_le hC₃.le)

private lemma exact_once_tail_sum_le {d r K : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r)
    {R C_d : ℝ} (hR3 : shellR3 d r ≤ R) (hR_ge3 : 3 ≤ R) (hC_d : 0 < C_d)
    (hK_Cd : (K : ℝ) ≤ C_d * R ^ d)
    (hshellY_le_t : shellY r R ≤ (3 * R) ^ (1 / (r : ℝ)))
    {S : Finset (Fin d → ℤ)}
    (hc_face : ∀ p : Nat.Primes, patternModCount d r S p ≤ 2 * d * (p : ℕ) ^ (r * (d - 1)))
    (hKc_ratio : ∀ p : Nat.Primes, (3 * R) ^ (1 / (r : ℝ)) < (p : ℝ) →
      (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)) ≤ 3 / 4 ∧
      K + patternModCount d r S p < (p : ℕ) ^ (d * r)) :
    let t : ℝ := (3 * R) ^ (1 / (r : ℝ));
    -(∑' p : Nat.Primes,
      if t < (p : ℝ) then
        Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)))
      else 0) ≤ 48 * C_d * R ^ (1 / (r : ℝ)) := by
  dsimp only
  set t : ℝ := (3 * R) ^ (1 / (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_gt1 : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hs_real2 : (2 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hR_pos : 0 < R := by linarith
  have hKc : ∀ p : Nat.Primes, t < (p : ℝ) → K + patternModCount d r S p < (p : ℕ) ^ (d * r) :=
    fun p hp ↦ (hKc_ratio p hp).2
  have hsum_K : Summable (fun p : Nat.Primes ↦
      if t < (p : ℝ) then
        -Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)))
      else 0) :=
    (summable_log_one_sub_card_div_sub hdr K S t hKc).neg.congr fun p ↦ by
      split_ifs <;> simp
  have hneg_eq : -(∑' p : Nat.Primes,
      if t < (p : ℝ) then
        Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)))
      else 0) =
      ∑' p : Nat.Primes,
        if t < (p : ℝ) then
          -Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)))
        else 0 := by
    rw [← tsum_neg]; congr 1; funext p; split_ifs <;> simp
  rw [hneg_eq]
  have hsum_rhs : Summable (fun p : Nat.Primes ↦
      (8 * (K : ℝ)) * if t < (p : ℝ) then (((p : ℝ) ^ ((d * r : ℕ) : ℝ)))⁻¹ else 0) :=
    (summable_prime_gt_rpow_inv t hs_gt1).mul_left (8 * (K : ℝ))
  have hpt : ∀ p : Nat.Primes,
      (if t < (p : ℝ) then
        -Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)))
      else 0) ≤
      (8 * (K : ℝ)) * if t < (p : ℝ) then (((p : ℝ) ^ ((d * r : ℕ) : ℝ)))⁻¹ else 0 := by
    intro p
    split_ifs with hp
    · have hrat_shell := shell_ratio_le_half hd hr hR3 hc_face (hshellY_le_t.trans_lt hp)
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
      have hps_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := pow_pos hp_pos (d * r)
      have hden_ge : ((p : ℕ) : ℝ) ^ (d * r) / 2 ≤
          ((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ) := by
        have := (div_le_iff₀ hps_pos).mp hrat_shell
        linarith
      have hden_pos : 0 < ((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ) := by linarith
      have hu0 : 0 ≤ (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)) :=
        div_nonneg (Nat.cast_nonneg _) hden_pos.le
      have hlog4 := neg_log_one_sub_le_four_mul hu0 (hKc_ratio p hp).1
      have hdiv : (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)) ≤
          2 * (K : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) := by
        calc (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ))
            ≤ (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) / 2) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_ge
          _ = 2 * (K : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) := by ring
      rw [Real.rpow_natCast]
      calc -Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ)))
          ≤ 4 * ((K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r S p : ℝ))) := hlog4
        _ ≤ 4 * (2 * (K : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) := by linarith
        _ = 8 * (K : ℝ) * (((p : ℕ) : ℝ) ^ (d * r))⁻¹ := by ring
    · simp
  have htsum_le := (hsum_K.tsum_le_tsum hpt hsum_rhs).trans_eq tsum_mul_left
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by positivity)
  have htail := tsum_prime_gt_rpow_inv_le_two_mul ht_ge1 hs_real2
  have hstep1 : (8 * (K : ℝ)) *
      (∑' p : Nat.Primes, if t < (p : ℝ) then ((p : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0) ≤
      16 * (K : ℝ) * t ^ (1 - ((d * r : ℕ) : ℝ)) := by
    calc (8 * (K : ℝ)) * _
        ≤ (8 * (K : ℝ)) * (2 * t ^ (1 - ((d * r : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 16 * (K : ℝ) * t ^ (1 - ((d * r : ℕ) : ℝ)) := by ring
  have ht_rpow : t ^ (1 - ((d * r : ℕ) : ℝ)) ≤ 3 * R ^ (1 / (r : ℝ)) / R ^ d := by
    have h3R_pos : 0 < 3 * R := by positivity
    have hexp : 1 / (r : ℝ) * (1 - ((d * r : ℕ) : ℝ)) = 1 / (r : ℝ) - (d : ℝ) := by
      push_cast; field_simp [hr_pos.ne']
    rw [show t = (3 * R) ^ (1 / (r : ℝ)) from rfl, ← Real.rpow_mul h3R_pos.le, hexp,
      Real.rpow_sub h3R_pos, Real.rpow_natCast, Real.mul_rpow (by norm_num) hR_pos.le, mul_pow]
    have h3r : (3 : ℝ) ^ (1 / (r : ℝ)) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / (r : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le)
        _ = 3 := Real.rpow_one 3
    have h3d : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    calc (3 : ℝ) ^ (1 / (r : ℝ)) * R ^ (1 / (r : ℝ)) / ((3 : ℝ) ^ d * R ^ d)
        ≤ 3 * R ^ (1 / (r : ℝ)) / (1 * R ^ d) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h3r (by positivity))
            (by positivity) (mul_le_mul_of_nonneg_right h3d (by positivity))
      _ = 3 * R ^ (1 / (r : ℝ)) / R ^ d := by rw [one_mul]
  calc _ ≤ 16 * (K : ℝ) * t ^ (1 - ((d * r : ℕ) : ℝ)) := htsum_le.trans hstep1
    _ ≤ 16 * (C_d * R ^ d) * (3 * R ^ (1 / (r : ℝ)) / R ^ d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hK_Cd (by norm_num)) ht_rpow
          (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = 48 * C_d * R ^ (1 / (r : ℝ)) := by
        have hRd_ne : R ^ d ≠ 0 := (pow_pos hR_pos d).ne'
        field_simp [hRd_ne]; ring

private lemma absorb_poly_into_errScale {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r)
    {c_d R N : ℝ} (hc_d : 0 < c_d) (hR_exp3 : Real.exp (Real.exp 3) ≤ R)
    (hlogR6 : (Real.log R) ^ 6 ≤ R) (hlogR2 : (Real.log R) ^ 2 ≤ R ^ (1 / (r : ℝ)))
    (hN_lo : c_d * R ^ d ≤ N) (hlogN_lo : Real.log R ≤ Real.log N)
    (hlogN_hi : Real.log N ≤ 3 * (d : ℝ) * Real.log R) :
    (Real.log R) ^ 4 ≤ (9 * (d : ℝ) ^ 2 / c_d) * errScale N ∧
      R ^ (1 / (r : ℝ)) ≤ (9 * (d : ℝ) ^ 2 / c_d) * errScale N := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogR20 : 20 ≤ Real.log R := log_ge_twenty_of_exp_exp_three hR_exp3
  have hloglogR3 : 3 ≤ Real.log (Real.log R) := log_log_ge_three_of_exp_exp_three hR_exp3
  have hR_pos : 0 < R := (Real.exp_pos _).trans_le hR_exp3
  have hR_ge1 : 1 ≤ R := by
    have : 1 ≤ Real.exp (Real.exp 3) := Real.one_le_exp (Real.exp_pos 3).le
    linarith
  have herr_N_lb : (c_d / (9 * (d : ℝ) ^ 2)) * (R ^ d / (Real.log R) ^ 2) ≤ errScale N := by
    have hlogN_pos : 0 < Real.log N := by linarith
    have hloglogN_ge1 : 1 ≤ Real.log (Real.log N) := by
      have : Real.log (Real.log R) ≤ Real.log (Real.log N) :=
        Real.log_le_log (by linarith) hlogN_lo
      linarith
    have hsq1 : (1 : ℝ) ≤ (Real.log (Real.log N)) ^ 2 := by nlinarith
    rw [errScale_def]
    have hden : (Real.log N) ^ 2 ≤ (3 * (d : ℝ) * Real.log R) ^ 2 :=
      pow_le_pow_left₀ hlogN_pos.le hlogN_hi 2
    have hnum : c_d * R ^ d ≤ N * (Real.log (Real.log N)) ^ 2 := by
      calc c_d * R ^ d ≤ N := hN_lo
        _ = N * 1 := (mul_one N).symm
        _ ≤ N * (Real.log (Real.log N)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq1 (by linarith [show 0 ≤ c_d * R ^ d by positivity])
    calc (c_d / (9 * (d : ℝ) ^ 2)) * (R ^ d / (Real.log R) ^ 2)
        = (c_d * R ^ d) / (3 * (d : ℝ) * Real.log R) ^ 2 := by ring
      _ ≤ N * (Real.log (Real.log N)) ^ 2 / (Real.log N) ^ 2 :=
          div_le_div₀ (mul_nonneg (by linarith [show 0 ≤ c_d * R ^ d by positivity]) (sq_nonneg _))
            hnum (by positivity) hden
  have hinv : R ^ d / (Real.log R) ^ 2 ≤ (9 * (d : ℝ) ^ 2 / c_d) * errScale N := by
    have hmul := mul_le_mul_of_nonneg_left herr_N_lb (by positivity : 0 ≤ 9 * (d : ℝ) ^ 2 / c_d)
    have hcancel : (9 * (d : ℝ) ^ 2 / c_d) * (c_d / (9 * (d : ℝ) ^ 2)) = 1 := by
      field_simp [hc_d.ne', hd_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  have hlogR4_le : (Real.log R) ^ 4 ≤ (9 * (d : ℝ) ^ 2 / c_d) * errScale N := by
    have h6 : (Real.log R) ^ 6 ≤ R ^ d := by
      calc (Real.log R) ^ 6 ≤ R := hlogR6
        _ = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ d := pow_le_pow_right₀ hR_ge1 hd
    have hdiv : (Real.log R) ^ 4 ≤ R ^ d / (Real.log R) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show (Real.log R) ^ 4 * (Real.log R) ^ 2 = (Real.log R) ^ 6 by ring]
    exact hdiv.trans hinv
  have hRr_le : R ^ (1 / (r : ℝ)) ≤ (9 * (d : ℝ) ^ 2 / c_d) * errScale N := by
    have hexp_le : 1 / (r : ℝ) ≤ (d : ℝ) - 1 / (r : ℝ) := by
      have h2le : (2 : ℝ) ≤ (d : ℝ) * (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ d * r)
      rw [le_sub_iff_add_le, ← two_mul, mul_one_div, div_le_iff₀ hr_pos]
      linarith
    have hpow2 : (Real.log R) ^ 2 ≤ R ^ ((d : ℝ) - 1 / (r : ℝ)) :=
      hlogR2.trans (Real.rpow_le_rpow_of_exponent_le hR_ge1 hexp_le)
    have hmul_le : R ^ (1 / (r : ℝ)) * (Real.log R) ^ 2 ≤ R ^ d := by
      calc R ^ (1 / (r : ℝ)) * (Real.log R) ^ 2
          ≤ R ^ (1 / (r : ℝ)) * R ^ ((d : ℝ) - 1 / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ = R ^ (1 / (r : ℝ) + ((d : ℝ) - 1 / (r : ℝ))) := (Real.rpow_add hR_pos _ _).symm
        _ = R ^ d := by rw [add_sub_cancel, Real.rpow_natCast]
    exact ((le_div_iff₀ (by positivity)).mpr hmul_le).trans hinv
  exact ⟨hlogR4_le, hRr_le⟩

/-- Proposition `\label{prop:representative-lower}`: for fixed
integers $d, r \ge 1$ with $s = dr > 1$, there exist constants $R_4(d, r) \ge R_3(d, r)$ and
$C^{\mathrm{low}}_{d,r} > 0$ such that for all $R \ge R_4(d, r)$ and $1 \le q \le \infty$,
$\lambda_{d,r,q}(R) > 0$ and
$-\log \lambda_{d,r,q}(R) \le \Psi_s(K^0_{d,r,q}(R)) + C^{\mathrm{low}}_{d,r}
\mathcal{R}(N_{d,q}(R))$. -/
theorem exists_representative_lower {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r) :
    ∃ R₄ : ℝ, shellR3 d r ≤ R₄ ∧ ∃ C_low > 0,
      ∀ {R : ℝ}, R₄ ≤ R → ∀ {q : ℝ≥0∞}, 1 ≤ q →
        0 < repDensity d r q R ∧
        -Real.log (repDensity d r q R) ≤
          Psi ((d * r : ℕ) : ℝ) (K0Const d r q R) +
            C_low * errScale (windowCount d q R : ℝ) := by
  have hs2 : 2 ≤ d * r := by omega
  have hs_gt1 : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  obtain ⟨R_win, c_d, C_d, hR_win, hc_d_pos, hC_d_pos, hwin⟩ := exists_windowCount_asymp hd
  obtain ⟨R_surv, C₁, hR_surv, hC₁_pos, hsurv⟩ := exists_survivors_sharp hd hr hs2
  obtain ⟨C₃, hC₃_pos, hshell_cost⟩ := exists_shell_cost_bound hd
  obtain ⟨C_psi, hC_psi_pos, hPsi_stab⟩ := exists_abs_Psi_add_sub_Psi_le hs2
  obtain ⟨R_a, hR_a, hasymp⟩ := exists_log_pow_le_rpow r hr
  let B : ℝ := ((3 : ℝ) ^ d * 3 / c_d) ^ (1 / ((d * r : ℕ) : ℝ))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨K₀, _hK₀, M, hM_pos, halloc⟩ := exists_neg_log_totalAllocWeight_psi hs2 hB_pos
  let R₄ : ℝ := max (max (shellR3 d r) (max R_win R_surv))
    (max (max (Real.exp (Real.exp 3)) R_a)
      (max (Real.exp (6 * C₁ + 1)) (max (3 * (K₀ : ℝ)) (max (16 * (d : ℝ)) ((2 : ℝ) ^ r)))))
  let C_poly : ℝ := 2 * ((d * r : ℕ) : ℝ) + C₃ + 2 * (d : ℝ) + 48 * C_d
  let C_low : ℝ := 4 * M + C_psi * C₁ + C_poly * (9 * (d : ℝ) ^ 2 / c_d)
  refine ⟨R₄, (le_max_left _ _).trans (le_max_left _ _), C_low, by positivity,
    fun {R} hR {q} hq ↦ ?_⟩
  have hR3 : shellR3 d r ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR2 : shellR2 r ≤ R := (shellR2_le_shellR3 d r).trans hR3
  have hR_win_le : R_win ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR
  have hR_surv_le : R_surv ≤ R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR
  have hR_exp3 : Real.exp (Real.exp 3) ≤ R :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hR
  have hR_a_le : R_a ≤ R :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hR
  have hR_expC : Real.exp (6 * C₁ + 1) ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
  have hR_K0 : 3 * (K₀ : ℝ) ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hR
  have hR_16d : 16 * (d : ℝ) ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hR
  have hR_2r : (2 : ℝ) ^ r ≤ R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hR
  have hR_ge3 : 3 ≤ R := hR_win.trans hR_win_le
  have hR_pos : 0 < R := by linarith
  have hlogR20 : 20 ≤ Real.log R := log_ge_twenty_of_exp_exp_three hR_exp3
  -- Build shell from an arbitrary small-prime family on `p ≤ shellY r R`
  let v₀ : ∀ p : Nat.Primes, (p : ℝ) ≤ shellY r R → PrimeCoord d r p := fun _ _ ↦ 0
  obtain ⟨z, L, hRL, _hL_quarter, hL2R, hsub_all, hv₀_avoid, hc_shell, hlarge⟩ :=
    exists_shell hr hR2 v₀
  have hL_ge1 : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := (by linarith : (1 : ℝ) < R).trans hRL
    exact_mod_cast this.le
  have hc_face : ∀ p : Nat.Primes,
      patternModCount d r (shellFinset d z L) p ≤ 2 * d * (p : ℕ) ^ (r * (d - 1)) :=
    fun p ↦ (hc_shell p).trans (min_le_left _ _)
  have havoid_gt : ∀ (p : Nat.Primes), shellY r R < (p : ℝ) →
      ∃ w : PrimeCoord d r p,
        ∀ m ∈ shellFinset d z L, (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ w := by
    intro p hp
    have hrat := shell_ratio_le_half hd hr hR3 hc_face hp
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hps_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := pow_pos hp_pos (d * r)
    have hlt_r : (patternModCount d r (shellFinset d z L) p : ℝ) <
        ((p : ℕ) : ℝ) ^ (d * r) := by
      have := (div_le_iff₀ hps_pos).mp hrat
      linarith
    exact exists_avoiding_primeCoord (shellFinset d z L) p (by exact_mod_cast hlt_r)
  let v : ModelSpace d r := fun p ↦
    if hp : (p : ℝ) ≤ shellY r R then v₀ p hp
    else (havoid_gt p (lt_of_not_ge hp)).choose
  have hv_avoid : ∀ (p : Nat.Primes) (m : Fin d → ℤ),
      m ∈ shellFinset d z L → (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p := by
    intro p m hm
    dsimp only [v]
    split_ifs with hp
    · intro heq
      obtain ⟨i, hi⟩ := hv₀_avoid p hp m hm
      exact hi (congrFun heq i)
    · exact (havoid_gt p (lt_of_not_ge hp)).choose_spec m hm
  set Y : ℝ := (Real.log R) ^ 4
  set t : ℝ := (3 * R) ^ (1 / (r : ℝ))
  set N : ℝ := (windowCount d q R : ℝ)
  set S_unc : Finset (Fin d → ℤ) := patternUncoveredFinset d r (windowFinset d q R) Y v
  set K : ℕ := S_unc.card
  have hS_eq : S_unc = uncoveredFinset d r q R Y v :=
    patternUncoveredFinset_windowFinset d r q R Y v
  have hK_eq : K = uncoveredCount d r q R Y v := by rw [uncoveredCount_def, ← hS_eq]
  have hwin_R := hwin hR_win_le hq
  have hsurv_R := hsurv hR_surv_le hq
  have hY_le_t : Y ≤ t := by
    have h2le3 : (2 * R) ^ (1 / (r : ℝ)) ≤ (3 * R) ^ (1 / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    exact hsurv_R.1.2.trans h2le3
  have hshellY_le_Y : shellY r R ≤ Y := by
    rw [shellY_def]
    have h8r : (1 : ℝ) ≤ 8 * (r : ℝ) := by linarith only [hr1]
    have h1 : Real.log R / (8 * (r : ℝ)) ≤ Real.log R :=
      div_le_self (by linarith only [hlogR20]) h8r
    have h2 : Real.log R ≤ (Real.log R) ^ 4 :=
      le_self_pow₀ (by linarith only [hlogR20]) (by norm_num : 4 ≠ 0)
    exact h1.trans h2
  have hN_exp3 : Real.exp (Real.exp 3) ≤ N := hR_exp3.trans hwin_R.2.2.1
  have hlogN_ge : 6 * C₁ ≤ (Real.log N) ^ 4 := by
    have hlogR : 6 * C₁ + 1 ≤ Real.log R := by
      rw [← Real.log_exp (6 * C₁ + 1)]
      exact Real.log_le_log (Real.exp_pos _) hR_expC
    have hlogN1 : 1 ≤ Real.log N := by linarith only [hlogR, hwin_R.2.2.2.1, hC₁_pos]
    have hpow : Real.log N ≤ (Real.log N) ^ 4 := le_self_pow₀ hlogN1 (by norm_num : 4 ≠ 0)
    linarith only [hlogR, hwin_R.2.2.2.1, hpow]
  have hsurv_K : |(K : ℝ) - K0Const d r q R| ≤ C₁ * N / (Real.log N) ^ 4 := by
    rw [hK_eq]
    exact (le_max_left _ _).trans (hsurv_R.2.1 v)
  obtain ⟨hK_ge_N3, hPsi_diff⟩ :=
    abs_Psi_sub_K0_le hdr hC_psi_pos hC₁_pos hPsi_stab hN_exp3 hlogN_ge rfl hsurv_K
  have hK_le_N_nat : K ≤ windowCount d q R := by
    rw [hK_eq]; exact uncoveredCount_le_windowCount d r q R Y v
  have hK_le_N : (K : ℝ) ≤ N := Nat.cast_le.mpr hK_le_N_nat
  have hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ n₁ ∈ S_unc, ∀ n₂ ∈ S_unc,
        (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
          (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂ := by
    intro p hp n₁ hn₁ n₂ hn₂ heq
    have hpr : 3 * R < ((p : ℕ) : ℝ) ^ r := by
      have h1 := pow_lt_pow_left₀ hp (Real.rpow_nonneg (by positivity) _) (by omega : r ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne',
        Real.rpow_one] at h1
      exact h1
    have hn₁' : n₁ ∈ window d q R := by
      simpa [window_def] using patternUncoveredFinset_subset d r _ Y v hn₁
    have hn₂' : n₂ ∈ window d q R := by
      simpa [window_def] using patternUncoveredFinset_subset d r _ Y v hn₂
    exact (hlarge p hpr q hq).1 n₁ hn₁' n₂ hn₂' (fun i ↦ congrFun heq i)
  have hST : ∀ p : Nat.Primes, t < (p : ℝ) → ∀ n ∈ S_unc, ∀ m ∈ shellFinset d z L,
      (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))) := by
    intro p hp n hn m hm heq
    have hpr : 3 * R < ((p : ℕ) : ℝ) ^ r := by
      have h1 := pow_lt_pow_left₀ hp (Real.rpow_nonneg (by positivity) _) (by omega : r ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne',
        Real.rpow_one] at h1
      exact h1
    have hn' : n ∈ window d q R := by
      simpa [window_def] using patternUncoveredFinset_subset d r _ Y v hn
    obtain ⟨i, hi⟩ := (hlarge p hpr q hq).2 n hn' m hm
    exact hi (congrFun heq i).symm
  have hc_lt : ∀ p : Nat.Primes, Y < (p : ℝ) →
      patternModCount d r (shellFinset d z L) p < (p : ℕ) ^ (d * r) := by
    intro p hp
    have hrat := shell_ratio_le_half hd hr hR3 hc_face (hshellY_le_Y.trans_lt hp)
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hps_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := pow_pos hp_pos (d * r)
    have hlt_r : (patternModCount d r (shellFinset d z L) p : ℝ) <
        ((p : ℕ) : ℝ) ^ (d * r) := by
      have := (div_le_iff₀ hps_pos).mp hrat
      linarith
    exact_mod_cast hlt_r
  have hKc_and_ratio : ∀ p : Nat.Primes, t < (p : ℝ) →
      (K : ℝ) / (((p : ℕ) : ℝ) ^ (d * r) - (patternModCount d r (shellFinset d z L) p : ℝ)) ≤
        3 / 4 ∧
      K + patternModCount d r (shellFinset d z L) p < (p : ℕ) ^ (d * r) :=
    fun p hp ↦ sharp_lower_positivity_bound hd hr hq hR_16d hc_face hK_le_N_nat hp
  have hKc : ∀ p : Nat.Primes, t < (p : ℝ) →
      K + patternModCount d r (shellFinset d z L) p < (p : ℕ) ^ (d * r) :=
    fun p hp ↦ (hKc_and_ratio p hp).2
  have hprob_ge := modelProb_patternEvent_ge_totalAllocWeight hdr hY_le_t v
    (fun p _ m hm ↦ hv_avoid p m hm) hS_inj hST hc_lt hKc
  have hprob_pos : 0 < (modelProb d r).real
      (patternEvent d r (shellFinset d z L) (windowFinset d q R)) :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (totalAllocWeight_pos hs_gt1 K t)
      (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _)) hprob_ge
  have htransfer := representative_transfer_bound hdr hq hR_pos.le hL_ge1 (hsub_all q hq)
  have hIcard_pos : (0 : ℝ) < (((2 * L - 1) ^ d : ℕ) : ℝ) := by
    have : 0 < (2 * L - 1) ^ d := pow_pos (by omega) d
    exact_mod_cast this
  have hrep_pos : 0 < repDensity d r q R := by
    by_contra hle
    push Not at hle
    have : (((2 * L - 1) ^ d : ℕ) : ℝ) * repDensity d r q R ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hIcard_pos.le hle
    linarith
  refine ⟨hrep_pos, ?_⟩
  have hneg_log_E := neg_log_modelProb_patternEvent_le_totalAllocWeight hdr hY_le_t v
    (fun p _ m hm ↦ hv_avoid p m hm) hS_inj hST hc_lt hKc
  dsimp only at hneg_log_E
  have hneg_log_rep : -Real.log (repDensity d r q R) ≤
      -Real.log ((modelProb d r).real
        (patternEvent d r (shellFinset d z L) (windowFinset d q R))) +
      Real.log (((2 * L - 1) ^ d : ℕ) : ℝ) := by
    have hlog := Real.log_le_log hprob_pos htransfer
    rw [Real.log_mul hIcard_pos.ne' hrep_pos.ne'] at hlog
    linarith
  have htheta : ((d * r : ℕ) : ℝ) * Chebyshev.theta Y ≤
      2 * ((d * r : ℕ) : ℝ) * (Real.log R) ^ 4 := by
    have hth := theta_le_two_mul (by positivity : (0 : ℝ) ≤ Y)
    have : ((d * r : ℕ) : ℝ) * Chebyshev.theta Y ≤ ((d * r : ℕ) : ℝ) * (2 * Y) :=
      mul_le_mul_of_nonneg_left hth (by positivity)
    linarith
  have hsc := hshell_cost hr hdr hR3 hRL hL2R hc_shell
  have hshell_term := shell_tail_sum_le hd hr hdr hC₃_pos hR3 hlogR20 hshellY_le_Y
    hc_face hc_lt hsc.2.2.2.1 hsc.2.2.2.2
  have hexact_once := exact_once_tail_sum_le hd hr hdr hR3 hR_ge3 hC_d_pos
    (hK_le_N.trans hwin_R.2.1) (hshellY_le_Y.trans hY_le_t) hc_face hKc_and_ratio
  have hIlog : Real.log (((2 * L - 1) ^ d : ℕ) : ℝ) ≤ 2 * (d : ℝ) * (Real.log R) ^ 4 := by
    have h2L1_le : (((2 * L - 1 : ℕ) : ℝ)) ≤ 4 * R := by
      have h1 : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
        have : 2 * L - 1 ≤ 2 * L := Nat.sub_le _ _
        exact_mod_cast this
      linarith only [h1, hL2R]
    have h4R_le : 4 * R ≤ R ^ 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h4 : (4 : ℝ) ≤ R := by linarith only [hR_16d, hd1]
      nlinarith only [h4, hR_pos]
    have hlog4R : Real.log (4 * R) ≤ 2 * Real.log R := by
      calc Real.log (4 * R) ≤ Real.log (R ^ 2) := Real.log_le_log (by positivity) h4R_le
        _ = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
    have h2L1_pos : (0 : ℝ) < ((2 * L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * L - 1)
    have hpow_log : Real.log (((2 * L - 1) ^ d : ℕ) : ℝ) =
        (d : ℝ) * Real.log ((2 * L - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hlog_pow4 : Real.log R ≤ (Real.log R) ^ 4 :=
      le_self_pow₀ (by linarith only [hlogR20]) (by norm_num : 4 ≠ 0)
    rw [hpow_log]
    calc (d : ℝ) * Real.log ((2 * L - 1 : ℕ) : ℝ)
        ≤ (d : ℝ) * Real.log (4 * R) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log h2L1_pos h2L1_le) hd_pos.le
      _ ≤ (d : ℝ) * (2 * Real.log R) := mul_le_mul_of_nonneg_left hlog4R hd_pos.le
      _ ≤ (d : ℝ) * (2 * (Real.log R) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlog_pow4]) hd_pos.le
      _ = 2 * (d : ℝ) * (Real.log R) ^ 4 := by ring
  have hK_ge_K0 : K₀ ≤ K := by
    have : (K₀ : ℝ) ≤ (K : ℝ) := by linarith only [hR_K0, hwin_R.2.2.1, hK_ge_N3]
    exact_mod_cast this
  have ht_ge2 : 2 ≤ t := by
    have h2r_le : (2 : ℝ) ^ r ≤ 3 * R := by linarith only [hR_2r, hR_pos]
    have h1 := Real.rpow_le_rpow (by positivity) h2r_le (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr_pos.ne',
      Real.rpow_one] at h1
    exact h1
  have hK_ge_cd : (c_d / 3) * R ^ d ≤ (K : ℝ) := by linarith only [hwin_R.1, hK_ge_N3]
  have ht_le : t ≤ B * (K : ℝ) ^ (1 / ((d * r : ℕ) : ℝ)) :=
    rpow_cutoff_le_mul_rpow hd hr hc_d_pos (by norm_num) hR_pos.le hK_ge_cd
  have halloc_K := halloc K hK_ge_K0 t ht_ge2 ht_le
  have herr_K : errScale (K : ℝ) ≤ 4 * errScale N :=
    errScale_le_four_mul_errScale hN_exp3 hK_ge_N3 hK_le_N
  obtain ⟨hlogR4_le, hRr_le⟩ := absorb_poly_into_errScale hd hr hdr hc_d_pos hR_exp3
    (hasymp hR_a_le).1 (hasymp hR_a_le).2 hwin_R.1 hwin_R.2.2.2.1 hwin_R.2.2.2.2
  have halloc_hi := (abs_le.mp halloc_K).2
  have hPsi_hi := (abs_le.mp hPsi_diff).2
  have herr_aux :
      2 * ((d * r : ℕ) : ℝ) * (Real.log R) ^ 4 + C₃ * (Real.log R) ^ 4 +
        2 * (d : ℝ) * (Real.log R) ^ 4 + 48 * C_d * R ^ (1 / (r : ℝ)) ≤
        C_poly * ((9 * (d : ℝ) ^ 2 / c_d) * errScale N) := by
    have hcoeff1 : (0 : ℝ) ≤ 2 * ((d * r : ℕ) : ℝ) + C₃ + 2 * (d : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hlogR4_le hcoeff1
    have h2 := mul_le_mul_of_nonneg_left hRr_le (by positivity : (0 : ℝ) ≤ 48 * C_d)
    dsimp only [C_poly]
    linarith only [h1, h2]
  have hfinal_err :
      M * errScale (K : ℝ) + (C_psi * C₁) * errScale N +
        C_poly * ((9 * (d : ℝ) ^ 2 / c_d) * errScale N) ≤
        C_low * errScale N := by
    have hM := mul_le_mul_of_nonneg_left herr_K hM_pos.le
    dsimp only [C_low]
    linarith only [hM]
  linarith only [hneg_log_rep, hneg_log_E, htheta, hshell_term, hexact_once, hIlog,
    halloc_hi, hPsi_hi, herr_aux, hfinal_err]

end RepresentativeLower

end Papers.arxiv_2609_25457
