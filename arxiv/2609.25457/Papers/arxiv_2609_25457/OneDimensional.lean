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
public import Papers.arxiv_2609_25457.Cores

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_25457.AllocationSharp
import Papers.arxiv_2609_25457.JiangComments
import Papers.arxiv_2609_25457.MainTheorem
import Papers.arxiv_2609_25457.PatternCovering
import Papers.arxiv_2609_25457.PatternDensity
import Papers.arxiv_2609_25457.PrimeEstimates
import Papers.arxiv_2609_25457.RepresentativeDensity
import Papers.arxiv_2609_25457.Survivors
import Papers.arxiv_2609_25457.SurvivorsInterval

/-!
# Gaps Between $r$-Free Integers in Dimension One

Formalizes the one-dimensional gap asymptotics (`thm:one-dimensional`, `eq:exact-gap-intro`) and
the endpoint-preserving lower bound (`prop:endpoints`, `eq:exact-gap-upper`), the representative
identity (`eq:one-dimensional-representative-identity`), and the $\Psi_r(g/\zeta(r))$ expansions
(`eq:at-least-gap-Psi`, `eq:exact-gap-Psi`, `eq:one-dimensional-Psi-expansion`) from Francesco
Cellarosi, *Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- `exists_exact_gap_upper`: endpoint-preserving upper bound on $-\log D_r(g)$ (`prop:endpoints`,
  `eq:exact-gap-upper`).
- `repDensity_one_dim_eq_gapAtLeastDensity`: exact identity
  $\lambda_{1,r,q}(m) = D_r^{\ge}(2m + 2)$ (`eq:one-dimensional-representative-identity`).
- `exists_gapAtLeastDensity_psi`, `exists_gapExactDensity_psi`, `exists_one_dimensional_psi`:
  $\Psi_r(g/\zeta(r))$ asymptotics for $D_r^{\ge}(g)$ and $D_r(g)$ (`eq:at-least-gap-Psi`,
  `eq:exact-gap-Psi`).
- `exists_one_dimensional_psi_expansion`: explicit five-term expansion of $\Psi_r(g/\zeta(r))$
  (`eq:one-dimensional-Psi-expansion`).
- `exists_one_dimensional_theorem`, `exists_one_dimensional_theorem_div`: Theorem
  `thm:one-dimensional` (`eq:exact-gap-intro`) for both $-\log D_r^{\ge}(g)$ and $-\log D_r(g)$.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{prop:endpoints}` (`\label{eq:exact-gap-upper}`, lines 3339–3513):
  `exists_exact_gap_upper`.
- `\label{eq:one-dimensional-representative-identity}` (lines 3519–3531):
  `repDensity_one_dim_eq_gapAtLeastDensity`.
- `\label{eq:at-least-gap-Psi}`, `\label{eq:exact-gap-Psi}` (lines 3532–3570):
  `exists_gapAtLeastDensity_psi`, `exists_gapExactDensity_psi`, `exists_one_dimensional_psi`.
- `\label{eq:one-dimensional-Psi-expansion}` (lines 3571–3604):
  `exists_one_dimensional_psi_expansion`.
- `\label{thm:one-dimensional}` (`\label{eq:exact-gap-intro}`, lines 676–691 and 3517–3609):
  `exists_one_dimensional_theorem`, `exists_one_dimensional_theorem_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal

/-! ### Elementary embedding and analytic helpers -/

section Helpers

private def embed1 (a : ℤ) : Fin 1 → ℤ := fun _ ↦ a

private lemma embed1_injective : Function.Injective embed1 := fun _ _ h ↦ congrFun h 0

private lemma embed1_add (a b : ℤ) : embed1 a + embed1 b = embed1 (a + b) := by
  ext i; simp [embed1]

private lemma eq_embed1 (x : Fin 1 → ℤ) : x = embed1 (x 0) := by
  ext i; fin_cases i; rfl

private lemma twenty_le_exp_three : (20 : ℝ) ≤ Real.exp 3 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
  nlinarith [sq_nonneg (Real.exp 1)]

private lemma log_ge_twenty_of_exp_exp_three {x : ℝ} (hx : Real.exp (Real.exp 3) ≤ x) :
    20 ≤ Real.log x := by
  have h1 : Real.exp 3 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) hx
  linarith [twenty_le_exp_three]

private lemma log_log_ge_three_of_exp_exp_three {x : ℝ} (hx : Real.exp (Real.exp 3) ≤ x) :
    3 ≤ Real.log (Real.log x) := by
  have h1 : Real.exp 3 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) hx
  rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) h1

private lemma six_le_of_exp_exp_three {x : ℝ} (hx : Real.exp (Real.exp 3) ≤ x) : 6 ≤ x := by
  linarith [twenty_le_exp_three, Real.add_one_le_exp (Real.exp 3), hx]

private lemma four_le_prime_pow {r : ℕ} (hr : 2 ≤ r) (p : Nat.Primes) : 4 ≤ (p : ℕ) ^ r := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (p : ℕ) ^ 2 := Nat.pow_le_pow_left p.prop.two_le 2
    _ ≤ (p : ℕ) ^ r := Nat.pow_le_pow_right p.prop.pos hr

private lemma errScale_le_of_ratio {x y : ℝ} (hy : Real.exp (Real.exp 3) ≤ y)
    (hlo : y / 3 ≤ x) (hhi : x ≤ 2 * y) : errScale x ≤ 32 * errScale y := by
  have hy_pos : 0 < y := (Real.exp_pos _).trans_le hy
  have hx_pos : 0 < x := by linarith
  have hlog_y : 20 ≤ Real.log y := log_ge_twenty_of_exp_exp_three hy
  have hloglog_y : 3 ≤ Real.log (Real.log y) := log_log_ge_three_of_exp_exp_three hy
  have hlog3 : Real.log 3 ≤ 2 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
    rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) h3
  have hlog2 : Real.log 2 ≤ 2 :=
    (Real.log_le_log two_pos (by norm_num : (2 : ℝ) ≤ 3)).trans hlog3
  have hlogx_lo : Real.log y / 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity) hlo
    rw [Real.log_div hy_pos.ne' (by norm_num)] at h1; linarith
  have hlogx_hi : Real.log x ≤ 2 * Real.log y := by
    have h1 := Real.log_le_log hx_pos hhi
    rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1; linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  have hloglogx_hi : Real.log (Real.log x) ≤ 2 * Real.log (Real.log y) := by
    have h1 := Real.log_le_log hlogx_pos hlogx_hi
    rw [Real.log_mul two_ne_zero (by linarith : Real.log y ≠ 0)] at h1; linarith
  rw [errScale_def, errScale_def]
  have hnum : x * (Real.log (Real.log x)) ^ 2 ≤ (2 * y) * (2 * Real.log (Real.log y)) ^ 2 :=
    mul_le_mul hhi (pow_le_pow_left₀ hloglogx_nn hloglogx_hi 2) (sq_nonneg _) (by positivity)
  have hden : (Real.log y / 2) ^ 2 ≤ (Real.log x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlogx_lo 2
  calc x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2
      ≤ (2 * y) * (2 * Real.log (Real.log y)) ^ 2 / (Real.log y / 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 32 * (y * (Real.log (Real.log y)) ^ 2 / (Real.log y) ^ 2) := by ring

private lemma div_log_cube_le_errScale {x : ℝ} (hx : Real.exp (Real.exp 3) ≤ x) :
    x / (Real.log x) ^ 3 ≤ errScale x := by
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
  have hlog : 20 ≤ Real.log x := log_ge_twenty_of_exp_exp_three hx
  have hloglog : 3 ≤ Real.log (Real.log x) := log_log_ge_three_of_exp_exp_three hx
  rw [errScale_def]
  have h1 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by nlinarith [sq_nonneg (Real.log x)]
  have h2 : x / (Real.log x) ^ 3 ≤ x / (Real.log x) ^ 2 :=
    div_le_div_of_nonneg_left hx_pos.le (by positivity) h1
  have h4 : x / (Real.log x) ^ 2 ≤ x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have hsq : 1 ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith
    nlinarith
  exact h2.trans h4

private lemma neg_log_one_sub_le_div {u θ : ℝ} (hu0 : 0 ≤ u) (huθ : u ≤ θ) (hθ1 : θ < 1) :
    -Real.log (1 - u) ≤ u / (1 - θ) := by
  have hpos : 0 < 1 - u := by linarith
  rw [← Real.log_inv]
  calc Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    _ = u / (1 - u) := by field_simp [hpos.ne']; ring
    _ ≤ u / (1 - θ) := div_le_div_of_nonneg_left hu0 (by linarith) (by linarith)

private lemma exists_log_pow_bounds_1d (r : ℕ) (hr : 2 ≤ r) :
    ∃ g_a : ℕ, 4 ≤ g_a ∧ ∀ {g : ℕ}, g_a ≤ g →
      (Real.log (g : ℝ)) ^ 6 ≤ (g : ℝ) ∧
      (Real.log (g : ℝ)) ^ 4 ≤ (g : ℝ) ^ (1 / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpow : ∀ (k : ℕ) {α : ℝ}, 0 < α → ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ x ^ (α * k) := by
    intro k α hα
    filter_upwards [(isLittleO_log_rpow_atTop hα).bound one_pos, eventually_ge_atTop (1 : ℝ)]
      with x hx hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      one_mul] at hx
    calc (Real.log x) ^ k ≤ (x ^ α) ^ k := pow_le_pow_left₀ hlog_nn hx k
      _ = (x ^ α) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
      _ = x ^ (α * k) := (Real.rpow_mul (by linarith) _ _).symm
  have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 6 ≤ x := by
    filter_upwards [hpow 6 (show (0 : ℝ) < 1 / 6 by norm_num)] with x hx; simpa using hx
  have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 4 ≤ x ^ (1 / (r : ℝ)) := by
    filter_upwards [hpow 4 (show (0 : ℝ) < 1 / (4 * (r : ℝ)) by positivity)] with x hx
    rwa [show 1 / (4 * (r : ℝ)) * (4 : ℕ) = 1 / (r : ℝ) by push_cast; field_simp [hr_pos.ne']] at hx
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.and h2)
  exact ⟨max 4 ⌈X₀⌉₊, le_max_left _ _, fun {g} hg ↦
    hX₀ (g : ℝ) ((Nat.le_ceil X₀).trans (Nat.cast_le.mpr ((le_max_right 4 _).trans hg)))⟩

private lemma exists_avoiding_primeCoord_1d (r : ℕ) (hr : 2 ≤ r) (T : Finset (Fin 1 → ℤ))
    (hcard : T.card ≤ 2) (p : Nat.Primes) :
    ∃ w : PrimeCoord 1 r p, ∀ m ∈ T, (fun i : Fin 1 ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ w := by
  classical
  have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  have hpr_ge4 : 4 ≤ (p : ℕ) ^ r := four_le_prime_pow hr p
  let img : Finset (PrimeCoord 1 r p) := T.image (fun m i ↦ (m i : ZMod ((p : ℕ) ^ r)))
  have hcard_lt : img.card < (Finset.univ : Finset (PrimeCoord 1 r p)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one]
    exact lt_of_le_of_lt (Finset.card_image_le.trans hcard) (by omega)
  have hne : ((Finset.univ : Finset (PrimeCoord 1 r p)) \ img).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ (Finset.card_le_card hsub).not_gt hcard_lt
  obtain ⟨w, hw⟩ := hne
  exact ⟨w, fun m hm heq ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨m, hm, heq⟩)⟩

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  refine abs_le.mpr ⟨?_, by nlinarith only [Real.log_le_sub_one_of_pos h1u_pos, sq_nonneg u]⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  rw [Real.log_inv] at hinv
  have h1 : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
  have h2 : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp [h1u_pos.ne']; ring
  have h3 : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    calc u ^ 2 / (1 + u) ≤ u ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) h1u_ge
      _ = 2 * u ^ 2 := by ring
  linarith only [hinv, h1, h2, h3]

end Helpers

/-! ### Proposition `prop:endpoints`: Endpoint-preserving upper bound for $-\log D_r(g)$ -/

section EndpointsUpper

private lemma embed1_gapExactSet_eq_patternSet (r g : ℕ) :
    embed1 '' gapExactSet r g =
      patternSet 1 r {0, embed1 (g : ℤ)}
        ((Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ))) := by
  ext x
  simp only [Set.mem_image, mem_gapExactSet_iff, mem_patternSet_iff, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, add_zero, Finset.mem_image, Finset.mem_Ico]
  refine ⟨fun ⟨a, ⟨ha0, hag, hamid⟩, hx⟩ ↦
      ⟨⟨hx ▸ ha0, by rw [← hx, embed1_add]; exact hag⟩,
        fun _ ⟨j, ⟨hj1, hjg⟩, hy⟩ ↦ by rw [← hx, ← hy, embed1_add]; exact hamid j hj1 hjg⟩,
    fun ⟨⟨hx0, hxg⟩, hxmid⟩ ↦
      ⟨x 0, ⟨eq_embed1 x ▸ hx0, by rwa [eq_embed1 x, embed1_add] at hxg, fun j hj1 hjg ↦ ?_⟩,
        (eq_embed1 x).symm⟩⟩
  have hmem := hxmid (embed1 (j : ℤ)) ⟨j, ⟨hj1, hjg⟩, rfl⟩
  rwa [eq_embed1 x, embed1_add] at hmem

private lemma gapExactDensity_eq_modelProb_patternEvent {r : ℕ} (hr : 2 ≤ r) (g : ℕ) :
    gapExactDensity r g =
      (modelProb 1 r).real
        (patternEvent 1 r {0, embed1 (g : ℤ)}
          ((Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ)))) := by
  have h := (hasLatDensity_patternSet_and_eq_modelProb (by omega : 1 < 1 * r)
    {0, embed1 (g : ℤ)} ((Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ)))).1
  rw [← embed1_gapExactSet_eq_patternSet] at h
  rw [gapExactDensity_def]
  exact h.latDensity_eq

private lemma endpoint_avoidance_sum_le {r : ℕ} (hr : 2 ≤ r) {Y : ℝ} (hY : 1 ≤ Y)
    {T : Finset (Fin 1 → ℤ)} (hT_card : T.card ≤ 2) :
    -(∑' p : Nat.Primes,
      if Y < (p : ℝ) then
        Real.log (1 - (patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ (1 * r))
      else 0) ≤ 8 := by
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc_lt : ∀ p : Nat.Primes, Y < (p : ℝ) → patternModCount 1 r T p < (p : ℕ) ^ (1 * r) := by
    intro p _; have := four_le_prime_pow hr p
    have := (patternModCount_le_card 1 r T p).trans hT_card; rw [one_mul]; omega
  have hsum_L : Summable (fun p : Nat.Primes ↦
      if Y < (p : ℝ) then
        -Real.log (1 - (patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ (1 * r))
      else 0) :=
    (summable_log_one_sub_patternModCount (by omega : 1 < 1 * r) T Y hc_lt).neg.congr fun p ↦ by
      split_ifs <;> simp
  rw [show -(∑' p : Nat.Primes,
      if Y < (p : ℝ) then
        Real.log (1 - (patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ (1 * r))
      else 0) =
      ∑' p : Nat.Primes,
        if Y < (p : ℝ) then
          -Real.log (1 - (patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ (1 * r))
        else 0 by rw [← tsum_neg]; congr 1; funext p; split_ifs <;> simp]
  have hsum_rhs : Summable (fun p : Nat.Primes ↦
      (4 : ℝ) * if Y < (p : ℝ) then (((p : ℝ) ^ (r : ℝ)))⁻¹ else 0) :=
    (summable_prime_gt_rpow_inv Y hr_gt1).mul_left 4
  have hpt : ∀ p : Nat.Primes,
      (if Y < (p : ℝ) then
        -Real.log (1 - (patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ (1 * r))
      else 0) ≤ (4 : ℝ) * if Y < (p : ℝ) then (((p : ℝ) ^ (r : ℝ)))⁻¹ else 0 := by
    intro p; split_ifs with hp
    · have hc2 : (patternModCount 1 r T p : ℝ) ≤ 2 :=
        Nat.cast_le.mpr ((patternModCount_le_card 1 r T p).trans hT_card)
      have hpr4 : (4 : ℝ) ≤ ((p : ℕ) : ℝ) ^ r := by exact_mod_cast four_le_prime_pow hr p
      have hpr_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ r := by linarith
      have hu_le : (patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ (1 * r) ≤ 1 / 2 := by
        rw [one_mul, div_le_iff₀ hpr_pos]; linarith
      have hlog := neg_log_one_sub_le_div (by positivity) hu_le (by norm_num : (1 / 2 : ℝ) < 1)
      rw [one_mul] at hlog ⊢
      rw [Real.rpow_natCast]
      calc -Real.log (1 - (patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ r)
          ≤ ((patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ r) / (1 - 1 / 2) := hlog
        _ = 2 * (patternModCount 1 r T p : ℝ) / ((p : ℕ) : ℝ) ^ r := by ring
        _ ≤ 2 * 2 / ((p : ℕ) : ℝ) ^ r := div_le_div_of_nonneg_right (by linarith) hpr_pos.le
        _ = 4 * (((p : ℕ) : ℝ) ^ r)⁻¹ := by ring
    · simp
  have htsum := (hsum_L.tsum_le_tsum hpt hsum_rhs).trans_eq tsum_mul_left
  have htail := tsum_prime_gt_rpow_inv_le_two_mul hY hr_ge2
  have hYpow : Y ^ (1 - (r : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
  calc _ ≤ 4 * (2 * Y ^ (1 - (r : ℝ))) :=
        htsum.trans (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ ≤ 4 * (2 * 1) := by linarith
    _ = 8 := by norm_num

private lemma endpoint_exact_once_sum_le {r g K : ℕ} (hr : 2 ≤ r) (hg : 2 ≤ g)
    (hK_le : K ≤ g) {θ : ℝ} (hθ1 : θ < 1) {T : Finset (Fin 1 → ℤ)} (hT_card : T.card ≤ 2)
    (hKc_ratio : ∀ p : Nat.Primes, (g : ℝ) ^ (1 / (r : ℝ)) < (p : ℝ) →
      (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ)) ≤ θ ∧
      K + patternModCount 1 r T p < (p : ℕ) ^ (1 * r)) :
    let t : ℝ := (g : ℝ) ^ (1 / (r : ℝ));
    -(∑' p : Nat.Primes,
      if t < (p : ℝ) then
        Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ)))
      else 0) ≤ (4 / (1 - θ)) * (g : ℝ) ^ (1 / (r : ℝ)) := by
  dsimp only; set t : ℝ := (g : ℝ) ^ (1 / (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hθ_pos : 0 < 1 - θ := by linarith
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hsum_K : Summable (fun p : Nat.Primes ↦
      if t < (p : ℝ) then
        -Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ)))
      else 0) :=
    (summable_log_one_sub_card_div_sub (by omega : 1 < 1 * r) K T t
      (fun p hp ↦ (hKc_ratio p hp).2)).neg.congr fun p ↦ by split_ifs <;> simp
  rw [show -(∑' p : Nat.Primes,
      if t < (p : ℝ) then
        Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ)))
      else 0) =
      ∑' p : Nat.Primes,
        if t < (p : ℝ) then
          -Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ)))
        else 0 by rw [← tsum_neg]; congr 1; funext p; split_ifs <;> simp]
  have hsum_rhs : Summable (fun p : Nat.Primes ↦
      (2 * (K : ℝ) / (1 - θ)) * if t < (p : ℝ) then (((p : ℝ) ^ (r : ℝ)))⁻¹ else 0) :=
    (summable_prime_gt_rpow_inv t hr_gt1).mul_left _
  have hpt : ∀ p : Nat.Primes,
      (if t < (p : ℝ) then
        -Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ)))
      else 0) ≤
      (2 * (K : ℝ) / (1 - θ)) * if t < (p : ℝ) then (((p : ℝ) ^ (r : ℝ)))⁻¹ else 0 := by
    intro p; split_ifs with hp
    · have hc2 : (patternModCount 1 r T p : ℝ) ≤ 2 :=
        Nat.cast_le.mpr ((patternModCount_le_card 1 r T p).trans hT_card)
      have hpr4 : (4 : ℝ) ≤ ((p : ℕ) : ℝ) ^ r := by exact_mod_cast four_le_prime_pow hr p
      have hpr_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ r := by linarith
      have hden_ge : ((p : ℕ) : ℝ) ^ r / 2 ≤
          ((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ) := by rw [one_mul]; linarith
      have hden_pos : 0 < ((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ) := by linarith
      have hlog := neg_log_one_sub_le_div (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
        (hKc_ratio p hp).1 hθ1
      have hdiv : (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ)) ≤
          2 * (K : ℝ) / ((p : ℕ) : ℝ) ^ r := by
        calc (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ))
            ≤ (K : ℝ) / (((p : ℕ) : ℝ) ^ r / 2) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_ge
          _ = 2 * (K : ℝ) / ((p : ℕ) : ℝ) ^ r := by ring
      rw [Real.rpow_natCast]
      calc -Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ)))
          ≤ ((K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r T p : ℝ))) / (1 - θ) := hlog
        _ ≤ (2 * (K : ℝ) / ((p : ℕ) : ℝ) ^ r) / (1 - θ) :=
            div_le_div_of_nonneg_right hdiv hθ_pos.le
        _ = (2 * (K : ℝ) / (1 - θ)) * (((p : ℕ) : ℝ) ^ r)⁻¹ := by ring
    · simp
  have htsum := (hsum_K.tsum_le_tsum hpt hsum_rhs).trans_eq tsum_mul_left
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ g)) (by positivity)
  have htail := tsum_prime_gt_rpow_inv_le_two_mul ht_ge1 hr_ge2
  have ht_rpow : t ^ (1 - (r : ℝ)) = (g : ℝ) ^ (1 / (r : ℝ)) / (g : ℝ) := by
    rw [show t = (g : ℝ) ^ (1 / (r : ℝ)) from rfl, ← Real.rpow_mul hg_pos.le,
      show 1 / (r : ℝ) * (1 - (r : ℝ)) = 1 / (r : ℝ) - 1 by field_simp [hr_pos.ne'],
      Real.rpow_sub hg_pos, Real.rpow_one]
  calc _ ≤ (2 * (K : ℝ) / (1 - θ)) * (2 * t ^ (1 - (r : ℝ))) :=
        htsum.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = (4 / (1 - θ)) * (K : ℝ) * ((g : ℝ) ^ (1 / (r : ℝ)) / (g : ℝ)) := by rw [ht_rpow]; ring
    _ ≤ (4 / (1 - θ)) * (g : ℝ) * ((g : ℝ) ^ (1 / (r : ℝ)) / (g : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK_le) (by positivity)) (by positivity)
    _ = (4 / (1 - θ)) * (g : ℝ) ^ (1 / (r : ℝ)) := by field_simp [hg_pos.ne']

private lemma absorb_terms_into_errScale {r g : ℕ} (hr : 2 ≤ r) (hg4 : 4 ≤ g)
    (hg_exp3 : Real.exp (Real.exp 3) ≤ (g : ℝ)) (hlog6 : (Real.log (g : ℝ)) ^ 6 ≤ (g : ℝ)) :
    (Real.log (g : ℝ)) ^ 4 ≤ errScale (g : ℝ) ∧
      1 ≤ errScale (g : ℝ) ∧
      (g : ℝ) ^ (1 / (r : ℝ)) ≤ errScale (g : ℝ) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hlogg20 : 20 ≤ Real.log (g : ℝ) := log_ge_twenty_of_exp_exp_three hg_exp3
  have hloglogg3 : 3 ≤ Real.log (Real.log (g : ℝ)) := log_log_ge_three_of_exp_exp_three hg_exp3
  have herr_lb : (g : ℝ) / (Real.log (g : ℝ)) ^ 2 ≤ errScale (g : ℝ) := by
    rw [errScale_def, div_le_div_iff_of_pos_right (sq_pos_of_pos (by linarith only [hlogg20]))]
    have hsq : 1 ≤ (Real.log (Real.log (g : ℝ))) ^ 2 := by nlinarith only [hloglogg3]
    nlinarith only [hsq, hg_pos]
  have hlogg4_le : (Real.log (g : ℝ)) ^ 4 ≤ errScale (g : ℝ) := by
    have h1 : (Real.log (g : ℝ)) ^ 4 ≤ (g : ℝ) / (Real.log (g : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith only [hlogg20]))]
      linarith only [hlog6, show (Real.log (g : ℝ)) ^ 4 * (Real.log (g : ℝ)) ^ 2 =
        (Real.log (g : ℝ)) ^ 6 by ring]
    exact h1.trans herr_lb
  have hone_le : 1 ≤ errScale (g : ℝ) :=
    (one_le_pow₀ (by linarith only [hlogg20]) : (1 : ℝ) ≤ (Real.log (g : ℝ)) ^ 4).trans hlogg4_le
  have hgr_le : (g : ℝ) ^ (1 / (r : ℝ)) ≤ errScale (g : ℝ) := by
    have hlog2_le : (Real.log (g : ℝ)) ^ 2 ≤ (g : ℝ) ^ (1 - 1 / (r : ℝ)) := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
        linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr_ge2]
      have h4_le_g : (Real.log (g : ℝ)) ^ 4 ≤ (g : ℝ) := by
        have hsq : 1 ≤ (Real.log (g : ℝ)) ^ 2 := by nlinarith only [hlogg20]
        nlinarith only [hlog6, hsq, show (Real.log (g : ℝ)) ^ 4 *
          (Real.log (g : ℝ)) ^ 2 = (Real.log (g : ℝ)) ^ 6 by ring]
      have hsqrt : (Real.log (g : ℝ)) ^ 2 ≤ (g : ℝ) ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) h4_le_g (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hlogg20]),
          show ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
        exact h
      exact hsqrt.trans (Real.rpow_le_rpow_of_exponent_le
        (by linarith only [show (4 : ℝ) ≤ (g : ℝ) by exact_mod_cast hg4]) h12)
    have hmul : (g : ℝ) ^ (1 / (r : ℝ)) * (Real.log (g : ℝ)) ^ 2 ≤ (g : ℝ) := by
      calc (g : ℝ) ^ (1 / (r : ℝ)) * (Real.log (g : ℝ)) ^ 2
          ≤ (g : ℝ) ^ (1 / (r : ℝ)) * (g : ℝ) ^ (1 - 1 / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2_le (by positivity)
        _ = (g : ℝ) ^ (1 / (r : ℝ) + (1 - 1 / (r : ℝ))) := (Real.rpow_add hg_pos _ _).symm
        _ = (g : ℝ) := by rw [add_sub_cancel, Real.rpow_one]
    exact ((le_div_iff₀ (sq_pos_of_pos (by linarith only [hlogg20]))).mpr hmul).trans herr_lb
  exact ⟨hlogg4_le, hone_le, hgr_le⟩

private lemma endpoint_prime_separation {r g K : ℕ} {Y C' : ℝ}
    (hr : 2 ≤ r) (hg4 : 4 ≤ g) (hC'_pos : 0 < C')
    (hlogg20 : 20 ≤ Real.log (g : ℝ))
    (hg_expδ : Real.exp (C' / (((1 + (zetaReal (r : ℝ))⁻¹) / 2 - (zetaReal (r : ℝ))⁻¹) / 2) + 1) ≤
      (g : ℝ))
    (hg_2δ : ⌈2 / (((1 + (zetaReal (r : ℝ))⁻¹) / 2 - (zetaReal (r : ℝ))⁻¹) / 2)⌉₊ + 2 ≤ g)
    (hK_diff : |(K : ℝ) - (g : ℝ) / zetaReal (r : ℝ)| ≤
      C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4)
    (v : ModelSpace 1 r) :
    let P : Finset (Fin 1 → ℤ) := (Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ))
    let E : Finset (Fin 1 → ℤ) := {0, embed1 (g : ℤ)}
    let t : ℝ := (g : ℝ) ^ (1 / (r : ℝ))
    let S_unc := patternUncoveredFinset 1 r P Y v
    let θ : ℝ := (1 + (zetaReal (r : ℝ))⁻¹) / 2
    (∀ p : Nat.Primes, t < (p : ℝ) → ∀ n₁ ∈ S_unc, ∀ n₂ ∈ S_unc,
      (fun i : Fin 1 ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
        (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂) ∧
    (∀ p : Nat.Primes, t < (p : ℝ) → ∀ x ∈ S_unc, ∀ m ∈ E,
      (fun i : Fin 1 ↦ (x i : ZMod ((p : ℕ) ^ r))) ≠
        (fun i ↦ (m i : ZMod ((p : ℕ) ^ r)))) ∧
    (∀ p : Nat.Primes, Y < (p : ℝ) → patternModCount 1 r E p < (p : ℕ) ^ (1 * r)) ∧
    (∀ p : Nat.Primes, t < (p : ℝ) →
      (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r E p : ℝ)) ≤ θ ∧
      K + patternModCount 1 r E p < (p : ℕ) ^ (1 * r)) := by
  intro P E t S_unc θ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hz1 : 1 < zetaReal (r : ℝ) := one_lt_zetaReal hr_gt1
  have hinv_lt1 : (zetaReal (r : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz1
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith only [hinv_lt1]
  let δ : ℝ := (θ - (zetaReal (r : ℝ))⁻¹) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ, θ]; linarith only [hinv_lt1]
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  set n : ℕ := g - 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_cast : (n : ℝ) = (g : ℝ) - 1 := by
    dsimp only [n]; rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  have hE_card : E.card ≤ 2 := Finset.card_le_two
  have hpr_gt_g : ∀ p : Nat.Primes, t < (p : ℝ) → g < (p : ℕ) ^ r := by
    intro p hp
    have h1 := pow_lt_pow_left₀ hp (Real.rpow_nonneg hg_pos.le _) (by omega : r ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le, one_div_mul_cancel hr_pos.ne',
      Real.rpow_one] at h1
    exact_mod_cast h1
  have hinj_Icc : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ a b : ℕ, a ≤ g → b ≤ g → ((a : ℤ) : ZMod ((p : ℕ) ^ r)) = ((b : ℤ) : ZMod ((p : ℕ) ^ r)) →
        a = b := by
    intro p hp a b ha hb heq
    have hpg := hpr_gt_g p hp
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub (b : ℤ) (a : ℤ) ((p : ℕ) ^ r)).mp heq.symm
      with ⟨k, hk⟩
    have haZ : (a : ℤ) ≤ (g : ℤ) := by exact_mod_cast ha
    have hbZ : (b : ℤ) ≤ (g : ℤ) := by exact_mod_cast hb
    have hpgZ : (g : ℤ) < (((p : ℕ) ^ r : ℕ) : ℤ) := by exact_mod_cast hpg
    have hk0 : k = 0 := by nlinarith
    have habZ : (a : ℤ) = (b : ℤ) := by rw [hk0, mul_zero] at hk; omega
    exact_mod_cast habZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp n₁ hn₁ n₂ hn₂ heq
    rcases Finset.mem_image.mp (patternUncoveredFinset_subset 1 r P Y v hn₁) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (patternUncoveredFinset_subset 1 r P Y v hn₂) with ⟨b, hb, rfl⟩
    rw [hinj_Icc p hp a b (by have := (Finset.mem_Ico.mp ha).2; omega)
      (by have := (Finset.mem_Ico.mp hb).2; omega) (congrFun heq 0)]
  · intro p hp x hx m hm heq
    rcases Finset.mem_image.mp (patternUncoveredFinset_subset 1 r P Y v hx) with ⟨a, ha, rfl⟩
    have ⟨ha1, hag⟩ := Finset.mem_Ico.mp ha
    rcases Finset.mem_insert.mp hm with rfl | hm2
    · have := hinj_Icc p hp a 0 (by omega) (by omega) (by simpa [embed1] using congrFun heq 0)
      omega
    · rw [Finset.mem_singleton] at hm2; subst hm2
      have := hinj_Icc p hp a g (by omega) le_rfl (by simpa [embed1] using congrFun heq 0)
      omega
  · intro p _; have := four_le_prime_pow hr p
    have := (patternModCount_le_card 1 r E p).trans hE_card; rw [one_mul]; omega
  · intro p hp
    have hpg : g + 1 ≤ (p : ℕ) ^ r := hpr_gt_g p hp
    have hc2 : patternModCount 1 r E p ≤ 2 := (patternModCount_le_card 1 r E p).trans hE_card
    have hden_ge : (n : ℝ) ≤ ((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r E p : ℝ) := by
      rw [one_mul]
      have h2 : (n : ℝ) + (patternModCount 1 r E p : ℝ) ≤ ((p : ℕ) : ℝ) ^ r := by
        exact_mod_cast (by omega : n + patternModCount 1 r E p ≤ (p : ℕ) ^ r)
      linarith only [h2]
    have hK_le_θn : (K : ℝ) ≤ θ * (n : ℝ) := by
      have hlog_δ : C' / δ ≤ (Real.log (g : ℝ)) ^ 4 := by
        have h1 : C' / δ + 1 ≤ Real.log (g : ℝ) := by
          rw [← Real.log_exp (C' / δ + 1)]; exact Real.log_le_log (Real.exp_pos _) hg_expδ
        have hpow : Real.log (g : ℝ) ≤ (Real.log (g : ℝ)) ^ 4 :=
          le_self_pow₀ (by linarith only [hlogg20]) (by norm_num : 4 ≠ 0)
        linarith only [h1, hpow]
      have hC_term : C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 ≤ δ * (g : ℝ) := by
        calc C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 ≤ C' * (g : ℝ) / (C' / δ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_δ
          _ = δ * (g : ℝ) := by field_simp [hC'_pos.ne', hδ_pos.ne']
      have h2_le_δn : 2 ≤ δ * (n : ℝ) := by
        have h2δ : ⌈2 / δ⌉₊ + 2 ≤ g := hg_2δ
        have h1 : 2 / δ ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : ⌈2 / δ⌉₊ ≤ n))
        linarith only [(div_le_iff₀ hδ_pos).mp h1]
      have hK_hi : (K : ℝ) ≤ ((zetaReal (r : ℝ))⁻¹ + δ) * (g : ℝ) := by
        have h1 := (abs_le.mp hK_diff).2
        rw [div_eq_mul_inv (g : ℝ) (zetaReal (r : ℝ))] at h1; linarith only [h1, hC_term]
      have hθ_eq : θ = (zetaReal (r : ℝ))⁻¹ + 2 * δ := by dsimp only [δ]; ring
      have hinv_le1 : (zetaReal (r : ℝ))⁻¹ + δ ≤ 1 := by dsimp only [δ, θ]; linarith only [hinv_lt1]
      rw [hθ_eq]
      rw [show (g : ℝ) = (n : ℝ) + 1 by linarith only [hn_cast]] at hK_hi
      nlinarith only [hK_hi, h2_le_δn, hinv_le1, hδ_pos]
    have hratio : (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r E p : ℝ)) ≤ θ :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_pos hden_ge).trans
        ((div_le_iff₀ hn_pos).mpr hK_le_θn)
    have hden_pos : 0 < ((p : ℕ) : ℝ) ^ (1 * r) - (patternModCount 1 r E p : ℝ) := by
      linarith only [hden_ge, hn_pos]
    have hlt_real : (K : ℝ) + (patternModCount 1 r E p : ℝ) < ((p : ℕ) : ℝ) ^ (1 * r) := by
      nlinarith only [(div_le_iff₀ hden_pos).mp hratio, hθ_lt1, hden_pos]
    exact ⟨hratio, by exact_mod_cast hlt_real⟩

/-- Proposition `\label{prop:endpoints}`: for any integer $r \ge 2$,
there exist $C_4(r) > 0$ and $g_0(r) \ge 3$ such that for all integers $g \ge g_0(r)$,
$D_r(g) > 0$ and $-\log D_r(g) \le \Psi_r(g/\zeta(r)) + C_4(r)\mathcal{R}(g)$. -/
theorem exists_exact_gap_upper {r : ℕ} (hr : 2 ≤ r) :
    ∃ (C₄ : ℝ) (g₀ : ℕ), 0 < C₄ ∧ 3 ≤ g₀ ∧ ∀ {g : ℕ}, g₀ ≤ g →
      0 < gapExactDensity r g ∧
      -Real.log (gapExactDensity r g) ≤
        Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ)) + C₄ * errScale (g : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hz1 : 1 < zetaReal (r : ℝ) := one_lt_zetaReal hr_gt1
  have hz2 : zetaReal (r : ℝ) < 2 := zetaReal_lt_two hr_ge2
  have hz_pos : 0 < zetaReal (r : ℝ) := by linarith only [hz1]
  let θ : ℝ := (1 + (zetaReal (r : ℝ))⁻¹) / 2
  have hinv_lt1 : (zetaReal (r : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz1
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith only [hinv_lt1]
  have hθ_pos : 0 < 1 - θ := by linarith only [hθ_lt1]
  obtain ⟨n₀, C_int, _hn₀, hC_int, hint⟩ := exists_sharp_interval_count_Ico hr
  obtain ⟨C_psi, hC_psi, hPsi_stab⟩ := exists_abs_Psi_add_sub_Psi_le hr
  obtain ⟨g_a, _hg_a, ha_bound⟩ := exists_log_pow_bounds_1d r hr
  let B : ℝ := (3 : ℝ) ^ (1 / (r : ℝ))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨K₀, _hK₀, M, hM_pos, halloc⟩ := exists_neg_log_totalAllocWeight_psi hr hB_pos
  let C' : ℝ := 16 * C_int + 1
  have hC'_pos : 0 < C' := by positivity
  let δ : ℝ := (θ - (zetaReal (r : ℝ))⁻¹) / 2
  let g₀ : ℕ := max (max (max (n₀ + 1) g_a) (max (3 * K₀) (2 ^ r)))
    (max (max ⌈Real.exp (Real.exp 3)⌉₊ ⌈Real.exp (6 * C' + 1)⌉₊)
      (max ⌈Real.exp (C' / δ + 1)⌉₊ (⌈2 / δ⌉₊ + 2)))
  let C₄ : ℝ := 32 * M + C_psi * C' + 2 * (r : ℝ) + 8 + 4 / (1 - θ)
  have hg₀_ge3 : 3 ≤ g₀ := by
    have : 3 ≤ n₀ + 1 := by omega
    exact this.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨C₄, g₀, by positivity, hg₀_ge3, fun {g} hg ↦ ?_⟩
  simp only [g₀, max_le_iff] at hg
  rcases hg with ⟨⟨⟨hg_n0, hg_a_le⟩, ⟨hg_K0, hg_2r⟩⟩, ⟨⟨hg_e3, hg_eC⟩, ⟨hg_eδ, hg_2δ⟩⟩⟩
  have hg_exp3 : Real.exp (Real.exp 3) ≤ (g : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hg_e3)
  have hg_expC : Real.exp (6 * C' + 1) ≤ (g : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hg_eC)
  have hg_expδ : Real.exp (C' / δ + 1) ≤ (g : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hg_eδ)
  have hg4 : 4 ≤ g := by omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hlogg20 : 20 ≤ Real.log (g : ℝ) := log_ge_twenty_of_exp_exp_three hg_exp3
  set n : ℕ := g - 1
  have hn_ge_n0 : n₀ ≤ n := by omega
  have hn_ge3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_cast : (n : ℝ) = (g : ℝ) - 1 := by
    dsimp only [n]; rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  set P : Finset (Fin 1 → ℤ) := (Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ))
  set E : Finset (Fin 1 → ℤ) := {0, embed1 (g : ℤ)}
  have hE_card : E.card ≤ 2 := Finset.card_le_two
  let v : ModelSpace 1 r := fun p ↦ (exists_avoiding_primeCoord_1d r hr E hE_card p).choose
  have hv_avoid : ∀ (p : Nat.Primes) (m : Fin 1 → ℤ),
      m ∈ E → (fun i : Fin 1 ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ v p :=
    fun p m hm ↦ (exists_avoiding_primeCoord_1d r hr E hE_card p).choose_spec m hm
  set Y : ℝ := (Real.log (n : ℝ)) ^ 4
  set t : ℝ := (g : ℝ) ^ (1 / (r : ℝ))
  set S_unc : Finset (Fin 1 → ℤ) := patternUncoveredFinset 1 r P Y v
  set K : ℕ := S_unc.card
  -- Identify `K` with the 1D interval survivor count on `Ico 1 (1 + n)`
  have hK_eq_ico : K = ((Finset.Ico (1 : ℤ) (1 + (n : ℤ))).filter fun j : ℤ ↦
      ∀ p ∈ primesUpTo ⌊Y⌋₊, (j : ZMod ((p : ℕ) ^ r)) ≠ v p 0).card := by
    let e : ℤ ↪ (Fin 1 → ℤ) := ⟨embed1, embed1_injective⟩
    have hmap : ((Finset.Ico (1 : ℤ) (1 + (n : ℤ))).filter fun j : ℤ ↦
        ∀ p ∈ primesUpTo ⌊Y⌋₊, (j : ZMod ((p : ℕ) ^ r)) ≠ v p 0).map e = S_unc := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_Ico, S_unc,
        mem_patternUncoveredFinset_iff, P, Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨⟨hj1, hjn⟩, hav⟩, rfl⟩
        exact ⟨⟨j.toNat, ⟨by omega, by omega⟩, by dsimp only [e]; congr 1; omega⟩,
          fun p hp heq ↦ hav p hp (congrFun heq 0)⟩
      · rintro ⟨⟨j, ⟨hj1, hjg⟩, rfl⟩, hav⟩
        exact ⟨(j : ℤ), ⟨⟨by omega, by omega⟩, fun p hp heq ↦ hav p hp (by
          ext i; rw [Fin.eq_zero i]; exact heq)⟩, rfl⟩
    rw [show K = S_unc.card from rfl, ← hmap, Finset.card_map]
  -- Survivor count estimate `|K - g / ζ(r)| ≤ C' * g / (log g)^4`
  have hlogg_le_2logn : Real.log (g : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hgn2_nat : g ≤ n ^ 2 := by
      have hgn1 : g = n + 1 := by omega
      nlinarith [hn_ge3, hgn1]
    have hgn2 : (g : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hgn2_nat
    calc Real.log (g : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hg_pos hgn2
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogg20, hlogg_le_2logn]
  have hlogn_le_logg : Real.log (n : ℝ) ≤ Real.log (g : ℝ) :=
    Real.log_le_log hn_pos (by linarith only [hn_cast])
  have hK_diff :
      |(K : ℝ) - (g : ℝ) / zetaReal (r : ℝ)| ≤ C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 := by
    have h1 := hint hn_ge_n0 1 (fun p ↦ v p 0); rw [← hK_eq_ico] at h1
    have hpow4 : (Real.log (g : ℝ)) ^ 4 ≤ 16 * (Real.log (n : ℝ)) ^ 4 := by
      calc (Real.log (g : ℝ)) ^ 4 ≤ (2 * Real.log (n : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by linarith only [hlogg20]) hlogg_le_2logn 4
        _ = 16 * (Real.log (n : ℝ)) ^ 4 := by ring
    have hterm1 : C_int * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 ≤
        16 * C_int * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hlogn_pos 4) (pow_pos (by linarith only [hlogg20]) 4)]
      calc C_int * (n : ℝ) * (Real.log (g : ℝ)) ^ 4
          ≤ C_int * (g : ℝ) * (16 * (Real.log (n : ℝ)) ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hn_cast]) hC_int.le)
              hpow4 (pow_nonneg (by linarith only [hlogg20]) 4) (by positivity)
        _ = 16 * C_int * (g : ℝ) * (Real.log (n : ℝ)) ^ 4 := by ring
    have hterm2 : |(n : ℝ) / zetaReal (r : ℝ) - (g : ℝ) / zetaReal (r : ℝ)| ≤
        (g : ℝ) / (Real.log (g : ℝ)) ^ 4 := by
      rw [show (n : ℝ) / zetaReal (r : ℝ) - (g : ℝ) / zetaReal (r : ℝ) =
        -(1 / zetaReal (r : ℝ)) by rw [hn_cast]; ring, abs_neg,
        abs_of_pos (one_div_pos.mpr hz_pos)]
      have h1z : 1 / zetaReal (r : ℝ) ≤ 1 := (div_le_one hz_pos).mpr hz1.le
      have h46 : (Real.log (g : ℝ)) ^ 4 ≤ (Real.log (g : ℝ)) ^ 6 := by
        have hsq : 1 ≤ (Real.log (g : ℝ)) ^ 2 := by nlinarith only [hlogg20]
        nlinarith only [hsq, show 0 ≤ (Real.log (g : ℝ)) ^ 4 by positivity,
          show (Real.log (g : ℝ)) ^ 4 * (Real.log (g : ℝ)) ^ 2 = (Real.log (g : ℝ)) ^ 6 by ring]
      have h1g : 1 ≤ (g : ℝ) / (Real.log (g : ℝ)) ^ 4 :=
        (one_le_div (pow_pos (by linarith only [hlogg20]) 4)).mpr (h46.trans (ha_bound hg_a_le).1)
      linarith only [h1z, h1g]
    have htri := abs_sub_le (K : ℝ) ((n : ℝ) / zetaReal (r : ℝ)) ((g : ℝ) / zetaReal (r : ℝ))
    have hC'_split : C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 =
        16 * C_int * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 + (g : ℝ) / (Real.log (g : ℝ)) ^ 4 := by
      dsimp only [C']; ring
    linarith only [htri, h1, hterm1, hterm2, hC'_split]
  have hK_le_g : K ≤ g :=
    (Finset.card_le_card (patternUncoveredFinset_subset 1 r P Y v)).trans
      ((Finset.card_image_le.trans (by rw [Nat.card_Ico])).trans (Nat.sub_le g 1))
  have hC'_div : C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 ≤ (g : ℝ) / 6 := by
    have hlogg_6C : 6 * C' ≤ (Real.log (g : ℝ)) ^ 4 := by
      have h1 : 6 * C' + 1 ≤ Real.log (g : ℝ) := by
        rw [← Real.log_exp (6 * C' + 1)]; exact Real.log_le_log (Real.exp_pos _) hg_expC
      have hpow : Real.log (g : ℝ) ≤ (Real.log (g : ℝ)) ^ 4 :=
        le_self_pow₀ (by linarith only [hlogg20]) (by norm_num : 4 ≠ 0)
      linarith only [h1, hpow]
    calc C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 ≤ C' * (g : ℝ) / (6 * C') :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogg_6C
      _ = (g : ℝ) / 6 := by field_simp [hC'_pos.ne']
  have hK_ge_g3 : (g : ℝ) / 3 ≤ (K : ℝ) := by
    have h2 : (g : ℝ) / 2 ≤ (g : ℝ) / zetaReal (r : ℝ) :=
      div_le_div_of_nonneg_left hg_pos.le hz_pos hz2.le
    linarith only [(abs_le.mp hK_diff).1, hC'_div, h2]
  have hPsi_diff : |Psi (r : ℝ) (K : ℝ) - Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤
      (C_psi * C') * errScale (g : ℝ) := by
    set K₀_r : ℝ := (g : ℝ) / zetaReal (r : ℝ)
    have hK₀_lo : (g : ℝ) / 2 ≤ K₀_r := div_le_div_of_nonneg_left hg_pos.le hz_pos hz2.le
    have hK₀_hi : K₀_r ≤ (g : ℝ) := div_le_self hg_pos.le hz1.le
    have hK₀_ge3 : 3 ≤ K₀_r := by linarith only [hK₀_lo, six_le_of_exp_exp_three hg_exp3]
    have hdiff_half : |(K : ℝ) - K₀_r| ≤ K₀_r / 2 := by
      have hK_diff' : |(K : ℝ) - K₀_r| ≤ C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4 := hK_diff
      linarith only [hK_diff', hC'_div, hK₀_lo, hg_pos]
    have hstab : |Psi (r : ℝ) (K : ℝ) - Psi (r : ℝ) K₀_r| ≤
        C_psi * |(K : ℝ) - K₀_r| * Real.log K₀_r := by
      simpa [add_sub_cancel] using hPsi_stab hK₀_ge3 hdiff_half
    have hlogK₀_le : Real.log K₀_r ≤ Real.log (g : ℝ) :=
      Real.log_le_log (by linarith only [hK₀_ge3]) hK₀_hi
    have hlogK₀_nn : 0 ≤ Real.log K₀_r := Real.log_nonneg (by linarith only [hK₀_ge3])
    have hstep : C_psi * |(K : ℝ) - K₀_r| * Real.log K₀_r ≤
        (C_psi * C') * ((g : ℝ) / (Real.log (g : ℝ)) ^ 3) := by
      calc C_psi * |(K : ℝ) - K₀_r| * Real.log K₀_r
          ≤ C_psi * (C' * (g : ℝ) / (Real.log (g : ℝ)) ^ 4) * Real.log (g : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK_diff hC_psi.le) hlogK₀_le hlogK₀_nn
              (by positivity)
        _ = (C_psi * C') * ((g : ℝ) / (Real.log (g : ℝ)) ^ 3) := by
            have hne : Real.log (g : ℝ) ≠ 0 := by linarith only [hlogg20]
            field_simp [hne]
    exact hstab.trans (hstep.trans
      (mul_le_mul_of_nonneg_left (div_log_cube_le_errScale hg_exp3) (by positivity)))
  have hY_le_t : Y ≤ t := (pow_le_pow_left₀ hlogn_pos.le hlogn_le_logg 4).trans (ha_bound hg_a_le).2
  have hY_ge1 : 1 ≤ Y := one_le_pow₀ (by linarith only [hlogg20, hlogg_le_2logn])
  obtain ⟨hS_inj, hST, hc_lt, hKc_ratio⟩ :=
    endpoint_prime_separation hr hg4 hC'_pos hlogg20 hg_expδ hg_2δ hK_diff v
  have hKc : ∀ p : Nat.Primes, t < (p : ℝ) → K + patternModCount 1 r E p < (p : ℕ) ^ (1 * r) :=
    fun p hp ↦ (hKc_ratio p hp).2
  have hprob_eq := gapExactDensity_eq_modelProb_patternEvent hr g
  have hprob_ge := modelProb_patternEvent_ge_totalAllocWeight (by omega : 1 < 1 * r) hY_le_t v
    (fun p _ m hm ↦ hv_avoid p m hm) hS_inj hST hc_lt hKc
  have hgap_pos' : 0 < gapExactDensity r g := by
    rw [hprob_eq]
    exact lt_of_lt_of_le (mul_pos (mul_pos (mul_pos
      (totalAllocWeight_pos (by exact_mod_cast (by omega : 1 < 1 * r)) K t)
      (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _)) hprob_ge
  refine ⟨hgap_pos', ?_⟩
  have hneg_log := neg_log_modelProb_patternEvent_le_totalAllocWeight (by omega : 1 < 1 * r)
    hY_le_t v (fun p _ m hm ↦ hv_avoid p m hm) hS_inj hST hc_lt hKc
  dsimp only at hneg_log
  change -Real.log ((modelProb 1 r).real (patternEvent 1 r E P)) ≤
    -Real.log (totalAllocWeight ((1 * r : ℕ) : ℝ) K t) +
      ((1 * r : ℕ) : ℝ) * Chebyshev.theta Y -
      (∑' p : Nat.Primes, if Y < (p : ℝ) then
        Real.log (1 - (patternModCount 1 r E p : ℝ) / ((p : ℕ) : ℝ) ^ (1 * r)) else 0) -
      (∑' p : Nat.Primes, if t < (p : ℝ) then
        Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) -
          (patternModCount 1 r E p : ℝ))) else 0) at hneg_log
  rw [← hprob_eq, show ((1 * r : ℕ) : ℝ) = (r : ℝ) by rw [one_mul]] at hneg_log
  have htheta : (r : ℝ) * Chebyshev.theta Y ≤ 2 * (r : ℝ) * (Real.log (g : ℝ)) ^ 4 := by
    have h1 := theta_le_two_mul (by positivity : (0 : ℝ) ≤ Y)
    have h2 : Y ≤ (Real.log (g : ℝ)) ^ 4 := pow_le_pow_left₀ hlogn_pos.le hlogn_le_logg 4
    have h3 : (r : ℝ) * Chebyshev.theta Y ≤ (r : ℝ) * (2 * (Real.log (g : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_left (h1.trans (by linarith only [h2])) hr_pos.le
    linarith only [h3, show (r : ℝ) * (2 * (Real.log (g : ℝ)) ^ 4) =
      2 * (r : ℝ) * (Real.log (g : ℝ)) ^ 4 by ring]
  have havoid_sum := endpoint_avoidance_sum_le hr hY_ge1 hE_card
  have hexact_sum := endpoint_exact_once_sum_le hr (by omega) hK_le_g hθ_lt1 hE_card hKc_ratio
  have hK_ge_K0 : K₀ ≤ K := by
    exact_mod_cast (show (K₀ : ℝ) ≤ (K : ℝ) by
      linarith only [show 3 * (K₀ : ℝ) ≤ (g : ℝ) by exact_mod_cast hg_K0, hK_ge_g3])
  have ht_ge2 : 2 ≤ t := by
    dsimp only [t]
    have h2r : (2 : ℝ) ^ r ≤ (g : ℝ) := by exact_mod_cast hg_2r
    have h1 := Real.rpow_le_rpow (by positivity) h2r (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr_pos.ne',
      Real.rpow_one] at h1; exact h1
  have ht_le : t ≤ B * (K : ℝ) ^ (1 / (r : ℝ)) := by
    dsimp only [t, B]
    have h2 := Real.rpow_le_rpow hg_pos.le (by linarith only [hK_ge_g3] : (g : ℝ) ≤ 3 * (K : ℝ))
      (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg K)] at h2; exact h2
  have halloc_K := halloc K hK_ge_K0 t ht_ge2 ht_le
  have herr_K : errScale (K : ℝ) ≤ 32 * errScale (g : ℝ) :=
    errScale_le_of_ratio hg_exp3 hK_ge_g3
      (by linarith only [show (K : ℝ) ≤ (g : ℝ) from Nat.cast_le.mpr hK_le_g, hg_pos])
  obtain ⟨hlogg4_le, hone_le, hgr_le⟩ :=
    absorb_terms_into_errScale hr hg4 hg_exp3 (ha_bound hg_a_le).1
  have hcomb : M * errScale (K : ℝ) + (C_psi * C') * errScale (g : ℝ) +
      2 * (r : ℝ) * (Real.log (g : ℝ)) ^ 4 + 8 + (4 / (1 - θ)) * (g : ℝ) ^ (1 / (r : ℝ)) ≤
      C₄ * errScale (g : ℝ) := by
    have hM := mul_le_mul_of_nonneg_left herr_K hM_pos.le
    have h2r := mul_le_mul_of_nonneg_left hlogg4_le (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))
    have h8 := mul_le_mul_of_nonneg_left hone_le (by norm_num : (0 : ℝ) ≤ 8)
    have h4θ := mul_le_mul_of_nonneg_left hgr_le (by positivity : (0 : ℝ) ≤ 4 / (1 - θ))
    dsimp only [C₄]; linarith only [hM, h2r, h8, h4θ]
  have hexact_sum' :
      -(∑' p : Nat.Primes, if t < (p : ℝ) then
        Real.log (1 - (K : ℝ) / (((p : ℕ) : ℝ) ^ (1 * r) -
          (patternModCount 1 r E p : ℝ))) else 0) ≤
      (4 / (1 - θ)) * (g : ℝ) ^ (1 / (r : ℝ)) := hexact_sum
  linarith only [hneg_log, htheta, havoid_sum, hexact_sum', (abs_le.mp halloc_K).2,
    (abs_le.mp hPsi_diff).2, hcomb]

end EndpointsUpper

/-! ### One-dimensional representative identity $\lambda_{1,r,q}(m) = D_r^{\ge}(2m + 2)$ -/

section RepresentativeIdentity

private lemma lqNorm_one_dim {q : ℝ≥0∞} (hq : 1 ≤ q) (y : Fin 1 → ℝ) :
    lqNorm 1 q y = |y 0| := by
  have hlo : |y 0| ≤ lqNorm 1 q y := by
    have htop := lqNorm_top_le_lqNorm hq y
    rw [lqNorm_top] at htop
    simpa using (le_ciSup (f := fun i : Fin 1 ↦ |y i|) (Set.finite_range _).bddAbove 0).trans htop
  have hhi : lqNorm 1 q y ≤ |y 0| := by
    have h1 := lqNorm_le_one hq y
    rwa [lqNorm_one, Fin.sum_univ_one] at h1
  exact le_antisymm hhi hlo

private lemma mem_window_one_dim_iff {q : ℝ≥0∞} (hq : 1 ≤ q) (m : ℕ) (n : Fin 1 → ℤ) :
    n ∈ window 1 q (m : ℝ) ↔ -(m : ℤ) ≤ n 0 ∧ n 0 ≤ (m : ℤ) := by
  rw [mem_window_iff hq, lqNorm_one_dim hq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

private lemma windowCount_one_dim {q : ℝ≥0∞} (hq : 1 ≤ q) (m : ℕ) :
    windowCount 1 q (m : ℝ) = 2 * m + 1 := by
  let e : ℤ ↪ (Fin 1 → ℤ) := ⟨embed1, embed1_injective⟩
  have hmap : (Finset.Icc (-(m : ℤ)) (m : ℤ)).map e = windowFinset 1 q (m : ℝ) := by
    ext x
    rw [Finset.mem_map, ← Finset.mem_coe, ← window_def, mem_window_one_dim_iff hq]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ by rw [← hx]; exact Finset.mem_Icc.mp hj,
      fun hx ↦ ⟨x 0, Finset.mem_Icc.mpr hx, (eq_embed1 x).symm⟩⟩
  rw [windowCount_def, ← hmap, Finset.card_map, Int.card_Icc]
  omega

private lemma prime_mem_rFreeSet_one_dim {r : ℕ} (hr : 2 ≤ r) {p : ℕ} (hp : p.Prime) :
    embed1 (p : ℤ) ∈ rFreeSet 1 r ∧ embed1 (-(p : ℤ)) ∈ rFreeSet 1 r := by
  have hcore : ∀ (z : ℤ), z.natAbs = p → embed1 z ∈ rFreeSet 1 r := by
    intro z hz
    rw [mem_rFreeSet_iff]
    intro q hq
    refine ⟨0, fun hdvd ↦ ?_⟩
    have hnat : q ^ r ∣ p := by
      rw [← hz]; exact Int.natCast_dvd.mp (by simpa [embed1] using hdvd)
    have hq_eq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp ((dvd_pow_self q (by omega : r ≠ 0)).trans hnat)
    rw [hq_eq] at hnat
    have h2 : p ^ 2 ≤ p := (Nat.pow_le_pow_right hp.pos hr).trans (Nat.le_of_dvd hp.pos hnat)
    have h2' : 2 ≤ p := hp.two_le
    nlinarith
  exact ⟨hcore (p : ℤ) (Int.natAbs_natCast p),
    hcore (-(p : ℤ)) (by rw [Int.natAbs_neg, Int.natAbs_natCast])⟩

private lemma walk_cannot_cross_rFree {r : ℕ} {c : ℤ} (hc : embed1 c ∈ rFreeSet 1 r)
    {u v : nonRFreeSet 1 r} (w : (inducedLatticeGraph (nonRFreeSet 1 r)).Walk u v) :
    (u.1 0 < c → v.1 0 < c) ∧ (c < u.1 0 → c < v.1 0) := by
  induction w with
  | nil => exact ⟨id, id⟩
  | @cons a b d hab _ ih =>
    have hstep : a.1 0 - b.1 0 = 1 ∨ b.1 0 - a.1 0 = 1 := by
      rw [inducedLatticeGraph_adj, latticeGraph_adj_iff_pm_single] at hab
      rcases hab with ⟨i, h | h⟩
      · have hi := congrFun h 0; rw [Fin.eq_zero i] at hi
        simp only [Pi.sub_apply, Pi.single_eq_same] at hi; exact Or.inl hi
      · have hi := congrFun h 0; rw [Fin.eq_zero i] at hi
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.single_eq_same] at hi; exact Or.inr (by omega)
    have hb_ne : b.1 0 ≠ c := fun h ↦
      (notMem_rFreeSet_iff.mpr b.2) (by rw [eq_embed1 b.1, h]; exact hc)
    exact ⟨fun ha ↦ ih.1 (by omega), fun ha ↦ ih.2 (by omega)⟩

private lemma connectedComponent_finite_one_dim {r : ℕ} (hr : 2 ≤ r)
    (H : (inducedLatticeGraph (nonRFreeSet 1 r)).ConnectedComponent) :
    H.supp.Finite := by
  obtain ⟨u, hu⟩ := H.nonempty_supp
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (u.1 0).natAbs.succ
  obtain ⟨hp_pos, hp_neg⟩ := prime_mem_rFreeSet_one_dim hr hp_prime
  have hsub : Subtype.val '' H.supp ⊆
      ((Finset.Icc (-(p : ℤ)) (p : ℤ)).image embed1 : Set (Fin 1 → ℤ)) := by
    rintro x ⟨v, hv, rfl⟩
    have hreach : (inducedLatticeGraph (nonRFreeSet 1 r)).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact (by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv; exact hu.trans hv.symm)
    obtain ⟨w⟩ := hreach
    have hlt := (walk_cannot_cross_rFree hp_pos w).1 (by omega)
    have hgt := (walk_cannot_cross_rFree hp_neg w).2 (by omega)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨v.1 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (eq_embed1 v.1).symm⟩
  exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub)
    (Subtype.val_injective.injOn)

private lemma repSet_one_dim_eq_translate {r : ℕ} (hr : 2 ≤ r) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {m : ℕ} (hm : 1 ≤ m) :
    repSet 1 r q (m : ℝ) =
      (fun y : Fin 1 → ℤ ↦ embed1 ((m : ℤ) + 1) + y) ''
        (embed1 '' gapAtLeastSet r (2 * m + 2)) := by
  ext x
  rw [mem_repSet_iff]
  simp only [Set.mem_image, mem_gapAtLeastSet_iff]
  constructor
  · rintro ⟨H, _hfin, hx_core, hmin⟩
    have hx_vert : x ∈ Subtype.val '' H.supp := coreSet_subset_verts 1 r q (m : ℝ) H hx_core
    have hx_win : (fun n ↦ x + n) '' window 1 q (m : ℝ) ⊆ nonRFreeSet 1 r :=
      (mem_coreSet_iff_window_subset_W hq (Nat.cast_nonneg m) hx_vert).mp hx_core
    let a : ℤ := x 0 - ((m : ℤ) + 1)
    have hmid : ∀ j : ℕ, 1 ≤ j → j < 2 * m + 2 → embed1 (a + (j : ℤ)) ∈ nonRFreeSet 1 r := by
      intro j hj1 hjlt
      let n : Fin 1 → ℤ := embed1 ((j : ℤ) - ((m : ℤ) + 1))
      have hn : n ∈ window 1 q (m : ℝ) := by
        rw [mem_window_one_dim_iff hq]; dsimp only [n, embed1]; omega
      convert hx_win ⟨n, hn, rfl⟩ using 1
      ext i; rw [Fin.eq_zero i]; simp only [Pi.add_apply, embed1, a, n]; ring
    have ha_free : embed1 a ∈ rFreeSet 1 r := by
      by_contra ha_not
      have ha_W : embed1 a ∈ nonRFreeSet 1 r := notMem_rFreeSet_iff.mp ha_not
      let y : Fin 1 → ℤ := embed1 (x 0 - 1)
      have hy_W : y ∈ nonRFreeSet 1 r := by
        convert hmid m hm (by omega) using 1
        ext i; rw [Fin.eq_zero i]; simp only [y, embed1, a]; ring
      obtain ⟨⟨x₀, hx₀W⟩, hx₀H, rfl⟩ := hx_vert
      have hadj : (inducedLatticeGraph (nonRFreeSet 1 r)).Adj ⟨x₀, hx₀W⟩ ⟨y, hy_W⟩ := by
        rw [inducedLatticeGraph_adj, latticeGraph_adj_iff_pm_single]
        refine ⟨0, Or.inl ?_⟩
        ext i; rw [Fin.eq_zero i]; simp only [Pi.sub_apply, y, embed1, Pi.single_eq_same]; omega
      have hy_vert : y ∈ Subtype.val '' H.supp := by
        refine ⟨⟨y, hy_W⟩, ?_, rfl⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀H ⊢
        exact (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans hx₀H
      have hy_core : y ∈ coreSet 1 r q (m : ℝ) H := by
        rw [mem_coreSet_iff_window_subset_W hq (Nat.cast_nonneg m) hy_vert]
        rintro _ ⟨n, hn, rfl⟩
        rw [mem_window_one_dim_iff hq] at hn
        rcases eq_or_lt_of_le hn.1 with hne | hgt
        · convert ha_W using 1
          ext i; rw [Fin.eq_zero i]; simp only [Pi.add_apply, y, embed1, a]; omega
        · let n' : Fin 1 → ℤ := embed1 (n 0 - 1)
          have hn' : n' ∈ window 1 q (m : ℝ) := by
            rw [mem_window_one_dim_iff hq]; dsimp only [n', embed1]; omega
          convert hx_win ⟨n', hn', rfl⟩ using 1
          ext i; rw [Fin.eq_zero i]; simp only [Pi.add_apply, y, embed1, n']; omega
      have hle := hmin y hy_core
      have h0 : x₀ 0 ≤ y 0 := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hle (⟨0, fun j hj ↦ absurd hj (by omega), hlt⟩ : toLex y < toLex x₀)
      dsimp only [y, embed1] at h0; omega
    refine ⟨embed1 a, ⟨a, ⟨ha_free, hmid⟩, rfl⟩, ?_⟩
    ext i; rw [Fin.eq_zero i]; simp only [Pi.add_apply, embed1, a]; ring
  · rintro ⟨_, ⟨a, ⟨ha_free, hmid⟩, rfl⟩, rfl⟩
    let x : Fin 1 → ℤ := embed1 ((m : ℤ) + 1) + embed1 a
    have hx0 : x 0 = a + ((m : ℤ) + 1) := by simp only [x, Pi.add_apply, embed1]; ring
    have hx_win : (fun n ↦ x + n) '' window 1 q (m : ℝ) ⊆ nonRFreeSet 1 r := by
      rintro _ ⟨n, hn, rfl⟩
      rw [mem_window_one_dim_iff hq] at hn
      let j : ℕ := (n 0 + (m : ℤ) + 1).toNat
      have hj1 : 1 ≤ j := by dsimp only [j]; omega
      have hjlt : j < 2 * m + 2 := by dsimp only [j]; omega
      convert hmid j hj1 hjlt using 1
      ext i; rw [Fin.eq_zero i]; simp only [Pi.add_apply, x, embed1, j]; omega
    have hx_W : x ∈ nonRFreeSet 1 r := by
      simpa using hx_win ⟨0, zero_mem_windowFinset (Nat.cast_nonneg m), rfl⟩
    let H := (inducedLatticeGraph (nonRFreeSet 1 r)).connectedComponentMk ⟨x, hx_W⟩
    have hx_vert : x ∈ Subtype.val '' H.supp :=
      ⟨⟨x, hx_W⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    refine ⟨H, connectedComponent_finite_one_dim hr H,
      (mem_coreSet_iff_window_subset_W hq (Nat.cast_nonneg m) hx_vert).mpr hx_win, fun y hy ↦ ?_⟩
    obtain ⟨⟨y₀, hy₀W⟩, hy₀H, rfl⟩ := coreSet_subset_verts 1 r q (m : ℝ) H hy
    have hreach : (inducedLatticeGraph (nonRFreeSet 1 r)).Reachable ⟨x, hx_W⟩ ⟨y₀, hy₀W⟩ :=
      SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hy₀H).symm
    obtain ⟨w⟩ := hreach
    have ha_lt_y : a < y₀ 0 := (walk_cannot_cross_rFree ha_free w).2 (by change a < x 0; omega)
    have hx_le_y : x 0 ≤ y₀ 0 := by
      by_contra hlt; push Not at hlt
      have hy_win := (mem_coreSet_iff_window_subset_W hq (Nat.cast_nonneg m)
        ⟨⟨y₀, hy₀W⟩, hy₀H, rfl⟩).mp hy
      let n : Fin 1 → ℤ := embed1 (a - y₀ 0)
      have hn : n ∈ window 1 q (m : ℝ) := by
        rw [mem_window_one_dim_iff hq]; dsimp only [n, embed1]; omega
      have ha_W : embed1 a ∈ nonRFreeSet 1 r := by
        convert hy_win ⟨n, hn, rfl⟩ using 1
        ext i; rw [Fin.eq_zero i]; simp only [Pi.add_apply, n, embed1]; ring
      exact (notMem_rFreeSet_iff.mpr ha_W) ha_free
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨i, _, hi⟩
    rw [Fin.eq_zero i] at hi
    exact not_lt_of_ge hx_le_y hi

/-- Exact one-dimensional representative identity: for every integer $r \ge 2$,
$1 \le q \le \infty$, and integer $m \ge 1$, $\lambda_{1,r,q}(m) = D_r^{\ge}(2m + 2)$. -/
theorem repDensity_one_dim_eq_gapAtLeastDensity {r : ℕ} (hr : 2 ≤ r) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {m : ℕ} (hm : 1 ≤ m) :
    repDensity 1 r q (m : ℝ) = gapAtLeastDensity r (2 * m + 2) := by
  have htr : HasLatDensity 1 (repSet 1 r q (m : ℝ)) (gapAtLeastDensity r (2 * m + 2)) := by
    rw [repSet_one_dim_eq_translate hr hq hm]
    exact (hasLatDensity_gapAtLeastSet hr (2 * m + 2)).translate (embed1 ((m : ℤ) + 1))
  rw [repDensity_def]; exact htr.latDensity_eq

end RepresentativeIdentity

/-! ### $\Psi_r(g/\zeta(r))$ asymptotics for $D_r^{\ge}(g)$ and $D_r(g)$ -/

section GapPsiAsymptotics

private lemma gapAtLeastDensity_antitone_step {r g : ℕ} (hr : 2 ≤ r) (hg : 1 ≤ g) :
    gapAtLeastDensity r (g + 1) ≤ gapAtLeastDensity r g := by
  linarith [gapExactDensity_eq_gapAtLeastDensity_sub hr hg, (hasLatDensity_gapExactSet hr g).nonneg]

private lemma gapExactDensity_le_gapAtLeastDensity {r g : ℕ} (hr : 2 ≤ r) (hg : 1 ≤ g) :
    gapExactDensity r g ≤ gapAtLeastDensity r g := by
  linarith [gapExactDensity_eq_gapAtLeastDensity_sub hr hg,
    (hasLatDensity_gapAtLeastSet hr (g + 1)).nonneg]

private lemma psi_shift_by_one_div_zeta {r : ℕ} (hr : 2 ≤ r) {C_psi : ℝ} (hC_psi : 0 < C_psi)
    (hPsi_stab : ∀ {K E : ℝ}, 3 ≤ K → |E| ≤ K / 2 →
      |Psi (r : ℝ) (K + E) - Psi (r : ℝ) K| ≤ C_psi * |E| * Real.log K)
    {x y : ℝ} (hy : Real.exp (Real.exp 3) ≤ y) (hlog6 : (Real.log y) ^ 6 ≤ y)
    (hxy : |x - y| ≤ 1) :
    |Psi (r : ℝ) (x / zetaReal (r : ℝ)) - Psi (r : ℝ) (y / zetaReal (r : ℝ))| ≤
      C_psi * errScale y := by
  have hz1 : 1 < zetaReal (r : ℝ) := one_lt_zetaReal (by exact_mod_cast (by omega : 1 < r))
  have hz2 : zetaReal (r : ℝ) < 2 := zetaReal_lt_two (by exact_mod_cast hr)
  have hz_pos : 0 < zetaReal (r : ℝ) := by linarith only [hz1]
  have hy_pos : 0 < y := (Real.exp_pos _).trans_le hy
  have hlogy20 : 20 ≤ Real.log y := log_ge_twenty_of_exp_exp_three hy
  have hloglogy3 : 3 ≤ Real.log (Real.log y) := log_log_ge_three_of_exp_exp_three hy
  set K : ℝ := y / zetaReal (r : ℝ)
  set E : ℝ := (x - y) / zetaReal (r : ℝ)
  have hK_lo : y / 2 ≤ K := div_le_div_of_nonneg_left hy_pos.le hz_pos hz2.le
  have hK_hi : K ≤ y := div_le_self hy_pos.le hz1.le
  have hK_ge3 : 3 ≤ K := by linarith only [hK_lo, six_le_of_exp_exp_three hy]
  have hE_le1 : |E| ≤ 1 := by
    dsimp only [E]; rw [abs_div, abs_of_pos hz_pos]
    exact (div_le_self (abs_nonneg _) hz1.le).trans hxy
  have hstab := hPsi_stab hK_ge3 (by linarith only [hE_le1, hK_ge3] : |E| ≤ K / 2)
  rw [show K + E = x / zetaReal (r : ℝ) by dsimp only [K, E]; ring] at hstab
  have hlogK_le : Real.log K ≤ Real.log y := Real.log_le_log (by linarith only [hK_ge3]) hK_hi
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (by linarith only [hK_ge3])
  have hlog_le_err : Real.log y ≤ errScale y := by
    rw [errScale_def, le_div_iff₀ (sq_pos_of_pos (by linarith only [hlogy20]))]
    have hcube : (Real.log y) ^ 3 ≤ y := by
      have h3 : 1 ≤ (Real.log y) ^ 3 := one_le_pow₀ (by linarith only [hlogy20])
      have hpow6 : (Real.log y) ^ 3 * (Real.log y) ^ 3 = (Real.log y) ^ 6 := by ring
      nlinarith only [h3, hlog6, hpow6, show 0 ≤ (Real.log y) ^ 3 by positivity]
    have hsq1 : 1 ≤ (Real.log (Real.log y)) ^ 2 := by nlinarith only [hloglogy3]
    calc Real.log y * (Real.log y) ^ 2 = (Real.log y) ^ 3 := by ring
      _ ≤ y := hcube
      _ ≤ y * (Real.log (Real.log y)) ^ 2 := by nlinarith only [hsq1, hy_pos]
  calc |Psi (r : ℝ) (x / zetaReal (r : ℝ)) - Psi (r : ℝ) K|
      ≤ C_psi * |E| * Real.log K := hstab
    _ ≤ C_psi * 1 * Real.log y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE_le1 hC_psi.le) hlogK_le hlogK_nn (by positivity)
    _ = C_psi * Real.log y := by ring
    _ ≤ C_psi * errScale y := mul_le_mul_of_nonneg_left hlog_le_err hC_psi.le

/-- Asymptotic in terms of $\Psi_r(g/\zeta(r))$ for $D_r^{\ge}(g)$:
for $r \ge 2$, there exist $g_0 \ge 3$ and $C > 0$ such that for all $g \ge g_0$,
$D_r^{\ge}(g) > 0$ and $|-\log D_r^{\ge}(g) - \Psi_r(g/\zeta(r))| \le C \mathcal{R}(g)$. -/
theorem exists_gapAtLeastDensity_psi {r : ℕ} (hr : 2 ≤ r) :
    ∃ (g₀ : ℕ) (C : ℝ), 3 ≤ g₀ ∧ 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      0 < gapAtLeastDensity r g ∧
      |-Real.log (gapAtLeastDensity r g) - Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤
        C * errScale (g : ℝ) := by
  obtain ⟨R_main, hR_main, C_main, hC_main, hmain⟩ :=
    exists_main_cell (d := 1) (r := r) le_rfl (by omega) (by omega)
  obtain ⟨C_psi, hC_psi, hPsi_stab⟩ := exists_abs_Psi_add_sub_Psi_le hr
  obtain ⟨g_a, _hg_a, ha_bound⟩ := exists_log_pow_bounds_1d r hr
  let g_even : ℕ := max (max (2 * ⌈R_main⌉₊ + 4) g_a) (⌈Real.exp (Real.exp 3)⌉₊ + 2)
  let C_even : ℝ := 32 * C_main + C_psi
  have heven : ∀ {g : ℕ}, g_even ≤ g → Even g →
      0 < gapAtLeastDensity r g ∧
      |-Real.log (gapAtLeastDensity r g) - Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤
        C_even * errScale (g : ℝ) := by
    intro g hg hev
    have hg_main : 2 * ⌈R_main⌉₊ + 4 ≤ g := ((le_max_left _ _).trans (le_max_left _ _)).trans hg
    have hg_a_le : g_a ≤ g := ((le_max_right _ _).trans (le_max_left _ _)).trans hg
    have hg_exp3 : Real.exp (Real.exp 3) ≤ (g : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by have := (le_max_right _ _).trans hg; omega))
    set m : ℕ := (g - 2) / 2
    have hm_ge1 : 1 ≤ m := by omega
    have hg_eq : 2 * m + 2 = g := by rcases hev with ⟨k, rfl⟩; omega
    have hm_R : R_main ≤ (m : ℝ) := (Nat.le_ceil R_main).trans (Nat.cast_le.mpr (by omega))
    obtain ⟨hrep_pos, _, _, hcell_m⟩ := hmain hm_R (le_rfl : (1 : ℝ≥0∞) ≤ 1)
    have hid := repDensity_one_dim_eq_gapAtLeastDensity hr (le_rfl : (1 : ℝ≥0∞) ≤ 1) hm_ge1
    rw [hg_eq] at hid
    have hgap_pos : 0 < gapAtLeastDensity r g := hid ▸ hrep_pos
    have hcell_rep := hcell_m (repDensity 1 r 1 (m : ℝ)) (by simp)
    rw [hid, K0Const_def, windowCount_one_dim (le_rfl : (1 : ℝ≥0∞) ≤ 1) m, one_mul] at hcell_rep
    have h2m1_cast : ((2 * m + 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [show 2 * m + 1 = g - 1 by omega, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    have hPsi_shift : |Psi (r : ℝ) (((2 * m + 1 : ℕ) : ℝ) / zetaReal (r : ℝ)) -
        Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤ C_psi * errScale (g : ℝ) :=
      psi_shift_by_one_div_zeta hr hC_psi hPsi_stab hg_exp3 (ha_bound hg_a_le).1
        (by rw [h2m1_cast]; norm_num)
    have hg4 : (4 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 4 ≤ g)
    have herr_cmp : errScale ((2 * m + 1 : ℕ) : ℝ) ≤ 32 * errScale (g : ℝ) :=
      errScale_le_of_ratio hg_exp3 (by rw [h2m1_cast]; linarith) (by rw [h2m1_cast]; linarith)
    have htri := abs_sub_le (-Real.log (gapAtLeastDensity r g))
      (Psi (r : ℝ) (((2 * m + 1 : ℕ) : ℝ) / zetaReal (r : ℝ)))
      (Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ)))
    refine ⟨hgap_pos, ?_⟩
    dsimp only [C_even]
    linarith only [htri, hcell_rep, hPsi_shift, mul_le_mul_of_nonneg_left herr_cmp hC_main.le]
  let g₀ : ℕ := g_even + 1
  let C : ℝ := 32 * C_even + C_psi
  have hg₀_ge3 : 3 ≤ g₀ := by dsimp only [g₀, g_even]; omega
  refine ⟨g₀, C, hg₀_ge3, by positivity, fun {g} hg ↦ ?_⟩
  rcases Nat.even_or_odd g with hev | hodd
  · obtain ⟨hpos, hbound⟩ := heven (by omega) hev
    have herr_nn : 0 ≤ errScale (g : ℝ) := by rw [errScale_def]; positivity
    refine ⟨hpos, hbound.trans ?_⟩
    dsimp only [C]
    nlinarith only [herr_nn, hC_main, hC_psi]
  · have hg_a_le : g_a ≤ g := by
      have : g_a ≤ g_even := (le_max_right _ _).trans (le_max_left _ _)
      omega
    have hg_exp3 : Real.exp (Real.exp 3) ≤ (g : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
        have : ⌈Real.exp (Real.exp 3)⌉₊ + 2 ≤ g_even := le_max_right _ _
        omega))
    have hev_prev : Even (g - 1) := by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    have hev_next : Even (g + 1) := by rcases hodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
    obtain ⟨hpos_prev, hbd_prev⟩ := heven (by omega) hev_prev
    obtain ⟨hpos_next, hbd_next⟩ := heven (by omega) hev_next
    have hle_prev : gapAtLeastDensity r g ≤ gapAtLeastDensity r (g - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ g)] using
        gapAtLeastDensity_antitone_step hr (g := g - 1) (by omega)
    have hge_next : gapAtLeastDensity r (g + 1) ≤ gapAtLeastDensity r g :=
      gapAtLeastDensity_antitone_step hr (by omega)
    have hpos_g : 0 < gapAtLeastDensity r g := hpos_next.trans_le hge_next
    have hlog_lo : -Real.log (gapAtLeastDensity r (g - 1)) ≤ -Real.log (gapAtLeastDensity r g) :=
      neg_le_neg (Real.log_le_log hpos_g hle_prev)
    have hlog_hi : -Real.log (gapAtLeastDensity r g) ≤ -Real.log (gapAtLeastDensity r (g + 1)) :=
      neg_le_neg (Real.log_le_log hpos_next hge_next)
    have hg1_prev : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    have hg1_next : ((g + 1 : ℕ) : ℝ) = (g : ℝ) + 1 := by push_cast; rfl
    have hPsi_prev : |Psi (r : ℝ) (((g - 1 : ℕ) : ℝ) / zetaReal (r : ℝ)) -
        Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤ C_psi * errScale (g : ℝ) :=
      psi_shift_by_one_div_zeta hr hC_psi hPsi_stab hg_exp3 (ha_bound hg_a_le).1
        (by rw [hg1_prev]; norm_num)
    have hPsi_next : |Psi (r : ℝ) (((g + 1 : ℕ) : ℝ) / zetaReal (r : ℝ)) -
        Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤ C_psi * errScale (g : ℝ) :=
      psi_shift_by_one_div_zeta hr hC_psi hPsi_stab hg_exp3 (ha_bound hg_a_le).1
        (by rw [hg1_next]; norm_num)
    have hg4 : (4 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 4 ≤ g)
    have herr_prev : errScale ((g - 1 : ℕ) : ℝ) ≤ 32 * errScale (g : ℝ) :=
      errScale_le_of_ratio hg_exp3 (by rw [hg1_prev]; linarith) (by rw [hg1_prev]; linarith)
    have herr_next : errScale ((g + 1 : ℕ) : ℝ) ≤ 32 * errScale (g : ℝ) :=
      errScale_le_of_ratio hg_exp3 (by rw [hg1_next]; linarith) (by rw [hg1_next]; linarith)
    have hC_even_pos : 0 < C_even := by positivity
    have hprev_e := mul_le_mul_of_nonneg_left herr_prev hC_even_pos.le
    have hnext_e := mul_le_mul_of_nonneg_left herr_next hC_even_pos.le
    refine ⟨hpos_g, abs_le.mpr ⟨?_, ?_⟩⟩
    · dsimp only [C]
      linarith only [hlog_lo, (abs_le.mp hbd_prev).1, (abs_le.mp hPsi_prev).1, hprev_e]
    · dsimp only [C]
      linarith only [hlog_hi, (abs_le.mp hbd_next).2, (abs_le.mp hPsi_next).2, hnext_e]

/-- Asymptotic in terms of $\Psi_r(g/\zeta(r))$ for $D_r(g)$: for
$r \ge 2$, there exist $g_0 \ge 3$ and $C > 0$ such that for all $g \ge g_0$, $D_r(g) > 0$ and
$|-\log D_r(g) - \Psi_r(g/\zeta(r))| \le C \mathcal{R}(g)$. -/
theorem exists_gapExactDensity_psi {r : ℕ} (hr : 2 ≤ r) :
    ∃ (g₀ : ℕ) (C : ℝ), 3 ≤ g₀ ∧ 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      0 < gapExactDensity r g ∧
      |-Real.log (gapExactDensity r g) - Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤
        C * errScale (g : ℝ) := by
  obtain ⟨g₁, C₁, hg₁, hC₁, hge⟩ := exists_gapAtLeastDensity_psi hr
  obtain ⟨C₄, g₂, hC₄, _hg₂, hup⟩ := exists_exact_gap_upper hr
  refine ⟨max g₁ g₂, max C₁ C₄, hg₁.trans (le_max_left _ _),
    lt_of_lt_of_le hC₁ (le_max_left _ _), fun {g} hg ↦ ?_⟩
  obtain ⟨_hpos_ge, hbd_ge⟩ := hge ((le_max_left _ _).trans hg)
  obtain ⟨hpos_ex, hbd_up⟩ := hup ((le_max_right _ _).trans hg)
  have hle : gapExactDensity r g ≤ gapAtLeastDensity r g :=
    gapExactDensity_le_gapAtLeastDensity hr (by omega)
  have hlog_ge : -Real.log (gapAtLeastDensity r g) ≤ -Real.log (gapExactDensity r g) :=
    neg_le_neg (Real.log_le_log hpos_ex hle)
  have herr_nn : 0 ≤ errScale (g : ℝ) := by rw [errScale_def]; positivity
  have hC1_le : C₁ * errScale (g : ℝ) ≤ max C₁ C₄ * errScale (g : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) herr_nn
  have hC4_le : C₄ * errScale (g : ℝ) ≤ max C₁ C₄ * errScale (g : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) herr_nn
  refine ⟨hpos_ex, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlog_ge, (abs_le.mp hbd_ge).1, hC1_le]
  · linarith only [hbd_up, hC4_le]

/-- Simultaneous $\Psi_r(g/\zeta(r))$ asymptotics (`\label{eq:at-least-gap-Psi}` and
`\label{eq:exact-gap-Psi}`) for $D_r^{\ge}(g)$ and $D_r(g)$. -/
theorem exists_one_dimensional_psi {r : ℕ} (hr : 2 ≤ r) :
    ∃ (g₀ : ℕ) (C : ℝ), 3 ≤ g₀ ∧ 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      0 < gapAtLeastDensity r g ∧
      0 < gapExactDensity r g ∧
      |-Real.log (gapAtLeastDensity r g) - Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤
        C * errScale (g : ℝ) ∧
      |-Real.log (gapExactDensity r g) - Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ))| ≤
        C * errScale (g : ℝ) := by
  obtain ⟨g₁, C₁, hg₁, hC₁, h1⟩ := exists_gapAtLeastDensity_psi hr
  obtain ⟨g₂, C₂, _hg₂, _hC₂, h2⟩ := exists_gapExactDensity_psi hr
  refine ⟨max g₁ g₂, max C₁ C₂, hg₁.trans (le_max_left _ _),
    lt_of_lt_of_le hC₁ (le_max_left _ _), fun {g} hg ↦ ?_⟩
  obtain ⟨hpos1, hbd1⟩ := h1 ((le_max_left _ _).trans hg)
  obtain ⟨hpos2, hbd2⟩ := h2 ((le_max_right _ _).trans hg)
  have herr_nn : 0 ≤ errScale (g : ℝ) := by rw [errScale_def]; positivity
  exact ⟨hpos1, hpos2,
    hbd1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) herr_nn),
    hbd2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) herr_nn)⟩

end GapPsiAsymptotics

/-! ### Expansion of $\Psi_r(g/\zeta(r))$ and Theorem `thm:one-dimensional` -/

section OneDimMainTheorem

private lemma upsilonHat_eq_betaconst_add {r : ℕ} :
    upsilonHat r = betaconst (r : ℝ) + ((r : ℝ) - 1) * Real.log (zetaReal (r : ℝ)) := by
  rw [upsilonHat_def, betaconst_def, Iconst_def]
  ring

private lemma lambdaHat_eq_r_mul_add {r : ℕ} (hr : 2 ≤ r) :
    lambdaHat r = (r : ℝ) * (1 + bconst (r : ℝ) + Real.log (Iconst (r : ℝ)) +
      Real.log (zetaReal (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hI_pos := Iconst_pos hr_gt1
  have hz_pos := zetaReal_pos hr_gt1
  have hcot : Real.pi * Real.cot (Real.pi / (r : ℝ)) = (r : ℝ) * bconst (r : ℝ) := by
    rw [bconst_def]; field_simp [hr_pos.ne']
  have harg : Real.pi * zetaReal (r : ℝ) / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ))) =
      Iconst (r : ℝ) * zetaReal (r : ℝ) := by
    rw [Iconst_def]; ring
  rw [lambdaHat_def, hcot, harg, Real.log_mul hI_pos.ne' hz_pos.ne']
  ring

/-- Expansion of $\Psi_r(g/\zeta(r))$ in terms of $g$:
for $r \ge 2$, there exist $g_0 \ge 3$ and $C > 0$ such that for all $g \ge g_0$,
$|\Psi_r(g/\zeta(r)) / (g/\zeta(r)) - ((r-1)\log g + r\log\log g - \widehat{\Upsilon}_r +
r\frac{\log\log g}{\log g} - \frac{\widehat{\Lambda}_r}{\log g})| \le
C \frac{(\log\log g)^2}{(\log g)^2}$. -/
theorem exists_one_dimensional_psi_expansion {r : ℕ} (hr : 2 ≤ r) :
    ∃ (g₀ : ℕ) (C : ℝ), 3 ≤ g₀ ∧ 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      |Psi (r : ℝ) ((g : ℝ) / zetaReal (r : ℝ)) / ((g : ℝ) / zetaReal (r : ℝ)) -
        (((r : ℝ) - 1) * Real.log (g : ℝ) + (r : ℝ) * Real.log (Real.log (g : ℝ)) - upsilonHat r +
          (r : ℝ) * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) -
          lambdaHat r / Real.log (g : ℝ))| ≤
        C * ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hz1 : 1 < zetaReal (r : ℝ) := one_lt_zetaReal hr_gt1
  have hz_pos : 0 < zetaReal (r : ℝ) := by linarith only [hz1]
  set A : ℝ := Real.log (zetaReal (r : ℝ)) + 1
  have hlogz_nn : 0 ≤ Real.log (zetaReal (r : ℝ)) := Real.log_nonneg hz1.le
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; linarith only [hlogz_nn]
  let C_exp : ℝ := 2 * (r : ℝ) * A ^ 2 +
    2 * (r : ℝ) * A * (2 + |Real.log (Iconst (r : ℝ))| + |bconst (r : ℝ)|) +
    2 * (r : ℝ) * (A + 2 * A ^ 2)
  let g₀ : ℕ := max 3 ⌈Real.exp (max (2 * A) (Real.exp 1))⌉₊
  refine ⟨g₀, C_exp, le_max_left _ _, by positivity, fun {g} hg ↦ ?_⟩
  have hg3 : 3 ≤ g := (le_max_left 3 _).trans hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg_exp : Real.exp (max (2 * A) (Real.exp 1)) ≤ (g : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 3 _).trans hg))
  have hlogg_ge : max (2 * A) (Real.exp 1) ≤ Real.log (g : ℝ) := by
    rw [← Real.log_exp (max (2 * A) (Real.exp 1))]
    exact Real.log_le_log (Real.exp_pos _) hg_exp
  have hlogg_A : 2 * A ≤ Real.log (g : ℝ) := (le_max_left _ _).trans hlogg_ge
  have hlogg_e : Real.exp 1 ≤ Real.log (g : ℝ) := (le_max_right _ _).trans hlogg_ge
  have hlogg_pos : 0 < Real.log (g : ℝ) := (Real.exp_pos 1).trans_le hlogg_e
  have hlogg_ge1 : 1 ≤ Real.log (g : ℝ) := by linarith only [hlogg_e, Real.add_one_le_exp (1 : ℝ)]
  have hloglogg_ge1 : 1 ≤ Real.log (Real.log (g : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hlogg_e
  have hloglogg_sq : 1 ≤ (Real.log (Real.log (g : ℝ))) ^ 2 := by nlinarith only [hloglogg_ge1]
  have hloglogg_le_sq : Real.log (Real.log (g : ℝ)) ≤ (Real.log (Real.log (g : ℝ))) ^ 2 := by
    nlinarith only [hloglogg_ge1]
  set K : ℝ := (g : ℝ) / zetaReal (r : ℝ)
  have hK_pos : 0 < K := div_pos hg_pos hz_pos
  set u : ℝ := -Real.log (zetaReal (r : ℝ)) / Real.log (g : ℝ)
  have hu_abs : |u| ≤ A / Real.log (g : ℝ) := by
    dsimp only [u]
    rw [abs_div, abs_neg, abs_of_nonneg hlogz_nn, abs_of_pos hlogg_pos]
    exact div_le_div_of_nonneg_right (by dsimp only [A]; linarith only []) hlogg_pos.le
  have hu_half : |u| ≤ 1 / 2 := by
    have : A / Real.log (g : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hlogg_pos]; linarith only [hlogg_A]
    exact hu_abs.trans this
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by linarith only [(abs_le.mp hu_half).1]
  have h1u_pos : 0 < 1 + u := by linarith only [h1u_ge]
  have hlogK_eq : Real.log K = Real.log (g : ℝ) - Real.log (zetaReal (r : ℝ)) :=
    Real.log_div hg_pos.ne' hz_pos.ne'
  have hlogK_fac : Real.log K = Real.log (g : ℝ) * (1 + u) := by
    rw [hlogK_eq]; dsimp only [u]; field_simp [hlogg_pos.ne']; ring
  have hlogK_ge : Real.log (g : ℝ) / 2 ≤ Real.log K := by
    rw [hlogK_fac]; nlinarith only [hlogg_pos, h1u_ge]
  have hlogK_pos : 0 < Real.log K := by linarith only [hlogK_ge, hlogg_pos]
  set e₁ : ℝ := Real.log (1 + u) - u
  set e₂ : ℝ := (Real.log K)⁻¹ - (Real.log (g : ℝ))⁻¹
  set e₃ : ℝ := u + e₁
  set L_main : ℝ := Real.log (Real.log (g : ℝ)) - Real.log (Iconst (r : ℝ)) - 1 - bconst (r : ℝ)
  have hloglogK_e : Real.log (Real.log K) = Real.log (Real.log (g : ℝ)) + u + e₁ := by
    rw [hlogK_fac, Real.log_mul hlogg_pos.ne' h1u_pos.ne']
    dsimp only [e₁]; ring
  have hident : Psi (r : ℝ) K / K -
      (((r : ℝ) - 1) * Real.log (g : ℝ) + (r : ℝ) * Real.log (Real.log (g : ℝ)) - upsilonHat r +
        (r : ℝ) * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) -
        lambdaHat r / Real.log (g : ℝ)) =
      (r : ℝ) * e₁ + (r : ℝ) * e₂ * L_main + ((r : ℝ) / Real.log K) * e₃ := by
    have hdivK : Psi (r : ℝ) K / K =
        ((r : ℝ) - 1) * Real.log K + (r : ℝ) * Real.log (Real.log K) - betaconst (r : ℝ) +
          ((r : ℝ) / Real.log K) * (Real.log (Real.log K) - Real.log (Iconst (r : ℝ)) - 1 -
            bconst (r : ℝ)) := by
      rw [Psi_def, Phi_def]; field_simp [hK_pos.ne', hlogK_pos.ne']
    have hinv_K : (Real.log K)⁻¹ = (Real.log (g : ℝ))⁻¹ + e₂ := by dsimp only [e₂]; ring
    have hcorr_arg : Real.log (Real.log K) - Real.log (Iconst (r : ℝ)) - 1 - bconst (r : ℝ) =
        L_main + e₃ := by rw [hloglogK_e]; dsimp only [L_main, e₃]; ring
    have hcorr_split : ((r : ℝ) / Real.log K) * (L_main + e₃) =
        (r : ℝ) * (L_main / Real.log (g : ℝ)) + (r : ℝ) * e₂ * L_main +
          ((r : ℝ) / Real.log K) * e₃ := by
      rw [mul_add, div_eq_mul_inv (r : ℝ) (Real.log K), hinv_K]; ring
    rw [hdivK, hcorr_arg, hcorr_split, hloglogK_e, hlogK_eq,
      upsilonHat_eq_betaconst_add, lambdaHat_eq_r_mul_add hr]
    dsimp only [u, L_main]
    ring
  rw [hident]
  have he₁_bound : |e₁| ≤ 2 * A ^ 2 / (Real.log (g : ℝ)) ^ 2 := by
    have h1 := abs_log_one_add_sub_le hu_half
    have h2 : u ^ 2 ≤ (A / Real.log (g : ℝ)) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    calc |e₁| ≤ 2 * u ^ 2 := h1
      _ ≤ 2 * (A / Real.log (g : ℝ)) ^ 2 := by linarith only [h2]
      _ = 2 * A ^ 2 / (Real.log (g : ℝ)) ^ 2 := by ring
  have he₂_bound : |e₂| ≤ 2 * A / (Real.log (g : ℝ)) ^ 2 := by
    have he₂_eq : e₂ = -u / (Real.log (g : ℝ) * (1 + u)) := by
      dsimp only [e₂]; rw [hlogK_fac]; field_simp [hlogg_pos.ne', h1u_pos.ne']; ring
    rw [he₂_eq, abs_div, abs_neg, abs_of_pos (mul_pos hlogg_pos h1u_pos)]
    have hden_ge : Real.log (g : ℝ) / 2 ≤ Real.log (g : ℝ) * (1 + u) := by
      nlinarith only [hlogg_pos, h1u_ge]
    calc |u| / (Real.log (g : ℝ) * (1 + u))
        ≤ (A / Real.log (g : ℝ)) / (Real.log (g : ℝ) / 2) :=
          div_le_div₀ (by positivity) hu_abs (by positivity) hden_ge
      _ = 2 * A / (Real.log (g : ℝ)) ^ 2 := by field_simp [hlogg_pos.ne']
  have he₃_bound : |e₃| ≤ (A + 2 * A ^ 2) / Real.log (g : ℝ) := by
    have htri : |e₃| ≤ |u| + |e₁| := abs_add_le u e₁
    have hsq : Real.log (g : ℝ) ≤ (Real.log (g : ℝ)) ^ 2 := by nlinarith only [hlogg_ge1]
    have he₁_div : 2 * A ^ 2 / (Real.log (g : ℝ)) ^ 2 ≤ 2 * A ^ 2 / Real.log (g : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlogg_pos hsq
    calc |e₃| ≤ |u| + |e₁| := htri
      _ ≤ A / Real.log (g : ℝ) + 2 * A ^ 2 / Real.log (g : ℝ) :=
          by linarith only [hu_abs, he₁_bound, he₁_div]
      _ = (A + 2 * A ^ 2) / Real.log (g : ℝ) := by ring
  have hL_bound : |L_main| ≤
      (2 + |Real.log (Iconst (r : ℝ))| + |bconst (r : ℝ)|) * Real.log (Real.log (g : ℝ)) := by
    have htri : |L_main| ≤ Real.log (Real.log (g : ℝ)) +
        |Real.log (Iconst (r : ℝ))| + 1 + |bconst (r : ℝ)| := by
      dsimp only [L_main]
      have h1 := abs_sub (Real.log (Real.log (g : ℝ)) - Real.log (Iconst (r : ℝ)) - 1)
        (bconst (r : ℝ))
      have h2 := abs_sub (Real.log (Real.log (g : ℝ)) - Real.log (Iconst (r : ℝ))) 1
      have h3 := abs_sub (Real.log (Real.log (g : ℝ))) (Real.log (Iconst (r : ℝ)))
      rw [abs_one] at h2
      rw [abs_of_pos (show 0 < Real.log (Real.log (g : ℝ)) by linarith only [hloglogg_ge1])] at h3
      linarith only [h1, h2, h3]
    have hconst_nn : 0 ≤ 1 + |Real.log (Iconst (r : ℝ))| + |bconst (r : ℝ)| := by positivity
    nlinarith only [htri, hconst_nn, hloglogg_ge1]
  have hterm1 : |(r : ℝ) * e₁| ≤ (2 * (r : ℝ) * A ^ 2) *
      ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by
    rw [abs_mul, abs_of_pos hr_pos]
    calc (r : ℝ) * |e₁| ≤ (r : ℝ) * (2 * A ^ 2 / (Real.log (g : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left he₁_bound hr_pos.le
      _ = (2 * (r : ℝ) * A ^ 2) * (1 / (Real.log (g : ℝ)) ^ 2) := by ring
      _ ≤ (2 * (r : ℝ) * A ^ 2) *
            ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hloglogg_sq (sq_nonneg _)) (by positivity)
  have hterm2 : |(r : ℝ) * e₂ * L_main| ≤
      (2 * (r : ℝ) * A * (2 + |Real.log (Iconst (r : ℝ))| + |bconst (r : ℝ)|)) *
        ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hr_pos]
    calc (r : ℝ) * |e₂| * |L_main|
        ≤ (r : ℝ) * (2 * A / (Real.log (g : ℝ)) ^ 2) *
            ((2 + |Real.log (Iconst (r : ℝ))| + |bconst (r : ℝ)|) *
              Real.log (Real.log (g : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he₂_bound hr_pos.le) hL_bound
            (abs_nonneg _) (by positivity)
      _ = (2 * (r : ℝ) * A * (2 + |Real.log (Iconst (r : ℝ))| + |bconst (r : ℝ)|)) *
            (Real.log (Real.log (g : ℝ)) / (Real.log (g : ℝ)) ^ 2) := by ring
      _ ≤ (2 * (r : ℝ) * A * (2 + |Real.log (Iconst (r : ℝ))| + |bconst (r : ℝ)|)) *
            ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hloglogg_le_sq (sq_nonneg _)) (by positivity)
  have hterm3 : |((r : ℝ) / Real.log K) * e₃| ≤
      (2 * (r : ℝ) * (A + 2 * A ^ 2)) *
        ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by
    rw [abs_mul, abs_of_pos (div_pos hr_pos hlogK_pos)]
    have hr_div : (r : ℝ) / Real.log K ≤ 2 * (r : ℝ) / Real.log (g : ℝ) := by
      calc (r : ℝ) / Real.log K ≤ (r : ℝ) / (Real.log (g : ℝ) / 2) :=
            div_le_div_of_nonneg_left hr_pos.le (by positivity) hlogK_ge
        _ = 2 * (r : ℝ) / Real.log (g : ℝ) := by ring
    calc ((r : ℝ) / Real.log K) * |e₃|
        ≤ (2 * (r : ℝ) / Real.log (g : ℝ)) * ((A + 2 * A ^ 2) / Real.log (g : ℝ)) :=
          mul_le_mul hr_div he₃_bound (abs_nonneg _) (by positivity)
      _ = (2 * (r : ℝ) * (A + 2 * A ^ 2)) * (1 / (Real.log (g : ℝ)) ^ 2) := by ring
      _ ≤ (2 * (r : ℝ) * (A + 2 * A ^ 2)) *
            ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hloglogg_sq (sq_nonneg _)) (by positivity)
  have htri1 := abs_add_le ((r : ℝ) * e₁ + (r : ℝ) * e₂ * L_main) (((r : ℝ) / Real.log K) * e₃)
  have htri2 := abs_add_le ((r : ℝ) * e₁) ((r : ℝ) * e₂ * L_main)
  dsimp only [C_exp]
  linarith only [htri1, htri2, hterm1, hterm2, hterm3]

/-- Theorem `\label{thm:one-dimensional}`: for any integer $r \ge 2$,
there exist $g_0 \ge 3$ and $C > 0$ such that for all integers $g \ge g_0$, both $D_r^{\ge}(g)$ and
$D_r(g)$ are positive and both $-\log D_r^{\ge}(g)$ and $-\log D_r(g)$ satisfy the five-term
asymptotic expansion with constants $\widehat{\Upsilon}_r$ and $\widehat{\Lambda}_r$ up to
$C (g / \zeta(r)) (\log\log g)^2 / (\log g)^2$. -/
theorem exists_one_dimensional_theorem {r : ℕ} (hr : 2 ≤ r) :
    ∃ (g₀ : ℕ) (C : ℝ), 3 ≤ g₀ ∧ 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      0 < gapAtLeastDensity r g ∧
      0 < gapExactDensity r g ∧
      |-Real.log (gapAtLeastDensity r g) - ((g : ℝ) / zetaReal (r : ℝ)) *
        (((r : ℝ) - 1) * Real.log (g : ℝ) + (r : ℝ) * Real.log (Real.log (g : ℝ)) - upsilonHat r +
          (r : ℝ) * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) -
          lambdaHat r / Real.log (g : ℝ))| ≤
        C * ((g : ℝ) / zetaReal (r : ℝ)) *
          ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) ∧
      |-Real.log (gapExactDensity r g) - ((g : ℝ) / zetaReal (r : ℝ)) *
        (((r : ℝ) - 1) * Real.log (g : ℝ) + (r : ℝ) * Real.log (Real.log (g : ℝ)) - upsilonHat r +
          (r : ℝ) * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) -
          lambdaHat r / Real.log (g : ℝ))| ≤
        C * ((g : ℝ) / zetaReal (r : ℝ)) *
          ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by
  have hz_pos : 0 < zetaReal (r : ℝ) := zetaReal_pos (by exact_mod_cast (by omega : 1 < r))
  obtain ⟨g₁, C₁, hg₁, hC₁, hpsi⟩ := exists_one_dimensional_psi hr
  obtain ⟨g₂, C₂, _hg₂, hC₂, hexp⟩ := exists_one_dimensional_psi_expansion hr
  refine ⟨max g₁ g₂, C₁ * zetaReal (r : ℝ) + C₂, hg₁.trans (le_max_left _ _), by positivity,
    fun {g} hg ↦ ?_⟩
  have hg3 : 3 ≤ g := (hg₁.trans (le_max_left _ _)).trans hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  set K : ℝ := (g : ℝ) / zetaReal (r : ℝ)
  have hK_pos : 0 < K := div_pos hg_pos hz_pos
  obtain ⟨hpos1, hpos2, hbd1, hbd2⟩ := hpsi ((le_max_left _ _).trans hg)
  have hexp_g := hexp ((le_max_right _ _).trans hg)
  set M : ℝ := ((r : ℝ) - 1) * Real.log (g : ℝ) + (r : ℝ) * Real.log (Real.log (g : ℝ)) -
    upsilonHat r + (r : ℝ) * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) -
    lambdaHat r / Real.log (g : ℝ)
  have hPsi_mul : |Psi (r : ℝ) K - K * M| ≤
      C₂ * K * ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by
    have hmul : |K * (Psi (r : ℝ) K / K - M)| ≤
        K * (C₂ * ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2)) := by
      rw [abs_mul, abs_of_pos hK_pos]
      exact mul_le_mul_of_nonneg_left hexp_g hK_pos.le
    have hlhs : K * (Psi (r : ℝ) K / K - M) = Psi (r : ℝ) K - K * M := by
      field_simp [hK_pos.ne']
    rw [hlhs] at hmul
    linarith only [hmul, show K * (C₂ * ((Real.log (Real.log (g : ℝ))) ^ 2 /
      (Real.log (g : ℝ)) ^ 2)) =
      C₂ * K * ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) by ring]
  have herr_eq : C₁ * errScale (g : ℝ) =
      (C₁ * zetaReal (r : ℝ)) * K *
        ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by
    rw [errScale_def]; dsimp only [K]; field_simp [hz_pos.ne']
  refine ⟨hpos1, hpos2, ?_, ?_⟩
  · have htri := abs_sub_le (-Real.log (gapAtLeastDensity r g)) (Psi (r : ℝ) K) (K * M)
    linarith only [htri, hbd1, herr_eq, hPsi_mul]
  · have htri := abs_sub_le (-Real.log (gapExactDensity r g)) (Psi (r : ℝ) K) (K * M)
    linarith only [htri, hbd2, herr_eq, hPsi_mul]

/-- Normalized form of Theorem `\label{thm:one-dimensional}`,
divided by $g / \zeta(r)$. -/
theorem exists_one_dimensional_theorem_div {r : ℕ} (hr : 2 ≤ r) :
    ∃ (g₀ : ℕ) (C : ℝ), 3 ≤ g₀ ∧ 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      |-Real.log (gapAtLeastDensity r g) / ((g : ℝ) / zetaReal (r : ℝ)) -
        (((r : ℝ) - 1) * Real.log (g : ℝ) + (r : ℝ) * Real.log (Real.log (g : ℝ)) - upsilonHat r +
          (r : ℝ) * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) -
          lambdaHat r / Real.log (g : ℝ))| ≤
        C * ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) ∧
      |-Real.log (gapExactDensity r g) / ((g : ℝ) / zetaReal (r : ℝ)) -
        (((r : ℝ) - 1) * Real.log (g : ℝ) + (r : ℝ) * Real.log (Real.log (g : ℝ)) - upsilonHat r +
          (r : ℝ) * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) -
          lambdaHat r / Real.log (g : ℝ))| ≤
        C * ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by
  have hz_pos : 0 < zetaReal (r : ℝ) := zetaReal_pos (by exact_mod_cast (by omega : 1 < r))
  obtain ⟨g₀, C, hg₀, hC, hthm⟩ := exists_one_dimensional_theorem hr
  refine ⟨g₀, C, hg₀, hC, fun {g} hg ↦ ?_⟩
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  set K : ℝ := (g : ℝ) / zetaReal (r : ℝ)
  have hK_pos : 0 < K := div_pos hg_pos hz_pos
  obtain ⟨_, _, h1, h2⟩ := hthm hg
  set M : ℝ := ((r : ℝ) - 1) * Real.log (g : ℝ) + (r : ℝ) * Real.log (Real.log (g : ℝ)) -
    upsilonHat r + (r : ℝ) * (Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) -
    lambdaHat r / Real.log (g : ℝ)
  have hdiv : ∀ y : ℝ, |y / K - M| = |y - K * M| / K := fun y ↦ by
    calc |y / K - M| = |(y - K * M) / K| := by congr 1; field_simp [hK_pos.ne']
      _ = |y - K * M| / K := by rw [abs_div, abs_of_pos hK_pos]
  rw [hdiv, hdiv, div_le_iff₀ hK_pos, div_le_iff₀ hK_pos]
  have hrhs : C * ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) * K =
      C * K * ((Real.log (Real.log (g : ℝ))) ^ 2 / (Real.log (g : ℝ)) ^ 2) := by ring
  exact ⟨by linarith only [h1, hrhs], by linarith only [h2, hrhs]⟩

end OneDimMainTheorem

end Papers.arxiv_2609_25457
