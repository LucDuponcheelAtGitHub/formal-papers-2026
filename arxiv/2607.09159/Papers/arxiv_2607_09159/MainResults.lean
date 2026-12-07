module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Barman, Kamalakshya Mahatab,
   "Asymptotic Formula for Multipartitions", arXiv:2607.09159, https://arxiv.org/abs/2607.09159v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_09159.MainTermReduction
public import Papers.arxiv_2607_09159.Multipartitions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2607_09159.EtaMomentBounds
import Papers.arxiv_2607_09159.SaddlePoint
import Papers.arxiv_2607_09159.SaddlePointBounds

/-!
# Main Asymptotic Theorem for Multipartitions and Rademacher / Murty Corollaries

This module formalizes the main asymptotic formula for $p_t(N)$ across $t \ll N^{1 - \epsilon}$
(Theorem 1.2), Rademacher's asymptotic formula for $p(N)$ (Corollary 1.3), and Murty's asymptotic
formula for fixed $t$ (Corollary 1.4) in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2607_09159.exists_multipartitionCount_asymptotic_of_lt`,
  `Papers.arxiv_2607_09159.exists_multipartitionCount_asymptotic`: Theorem 1.2 for $p_t(N)$
  when $t \le C_0 N^{1 - \epsilon}$ ($\epsilon, C_0 > 0$).
* `Papers.arxiv_2607_09159.murtyMain`, `Papers.arxiv_2607_09159.murtyMain_def`,
  `Papers.arxiv_2607_09159.murtyMain_pos`: explicit main term in Corollary 1.4.
* `Papers.arxiv_2607_09159.rademacherMain`, `Papers.arxiv_2607_09159.rademacherMain_def`,
  `Papers.arxiv_2607_09159.rademacherMain_pos`,
  `Papers.arxiv_2607_09159.murtyMain_one_left`: explicit main term in Corollary 1.3 and
  identification `murtyMain 1 N = rademacherMain N`.
* `Papers.arxiv_2607_09159.exists_multipartitionCount_fixed_relError`,
  `Papers.arxiv_2607_09159.multipartitionCount_fixed_isBigO`: Corollary 1.4 (Murty's
  asymptotic formula for fixed $t \ge 1$).
* `Papers.arxiv_2607_09159.exists_partition_rademacher_relError`,
  `Papers.arxiv_2607_09159.partition_rademacher_isBigO`: Corollary 1.3 (Rademacher's
  asymptotic formula for $p(N) = \mathrm{Fintype.card}\,(N.\mathrm{Partition})$).

## Source correspondence

Corresponds to `VERSION-4.tex` (`arXiv:2607.09159`):
* Theorem 1.2 (`\label{theorem-1.1}`, lines 155–160; Section 4 proof lines 588–592):
  `exists_multipartitionCount_asymptotic_of_lt`, `exists_multipartitionCount_asymptotic`.
* Corollary 1.3 (`\label{corollary-1.3}`, lines 163–169):
  `rademacherMain`, `exists_partition_rademacher_relError`, `partition_rademacher_isBigO`.
* Corollary 1.4 (`\label{corollary-1.4}`, lines 170–177):
  `murtyMain`, `exists_multipartitionCount_fixed_relError`, `multipartitionCount_fixed_isBigO`.

## Formalization Notes

None (all results proved directly; the Section 4 line 521 sign erratum in the proof of Theorem
1.1(i) is documented in `Papers/arxiv_2607_09159/SaddlePoint.lean` and
`README.md#formalization-notes`).
-/

public section

open Filter Set
open scoped Real Topology Asymptotics

namespace Papers.arxiv_2607_09159

/-! ### 1. Main asymptotic theorem for `p_t(N)` (Theorem 1.2) -/

/-- Explicit asymptotic formula for $p_t(N)$ uniformly over all `0 < t < N` satisfying
`t ≤ C₀ * N ^ (1 - ε)`:
$$p_t(N) = \left(\frac{t}{24}\right)^{\frac{t+1}{4}}
  \frac{\exp\!\left(\frac{2\pi}{\sqrt{6}} \sqrt{t} \sqrt{N - \frac{t}{24}}\right)
    \exp(E_1)}{\sqrt{2}\left(N - \frac{t}{24}\right)^{\frac{t+3}{4}}} (1 + E_2)$$
with $|E_1| \le K_1 t^{3/2} / \sqrt{N}$ and $|E_2| \le K_2 / \sqrt{N t}$. -/
theorem exists_multipartitionCount_asymptotic_of_lt {ε C₀ : ℝ}
    (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ), ∀ {t N : ℕ},
      0 < t → t < N → (t : ℝ) ≤ C₀ * (N : ℝ) ^ (1 - ε) →
        ∃ E₁ E₂ : ℝ,
          |E₁| ≤ K₁ * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) ∧
          |E₂| ≤ K₂ / Real.sqrt ((N : ℝ) * t) ∧
          (multipartitionCount t N : ℝ) =
            multipartitionMain t N * Real.exp E₁ * (1 + E₂) := by
  obtain ⟨C_sad, hC_sad, hrel_sad⟩ := exists_multipartitionCount_saddlePoint_relError
  obtain ⟨K_eta, hK_eta, heta⟩ := exists_eta_tail_bound_of_rpow_le hε hC₀
  refine ⟨10, by norm_num, K_eta + C_sad + K_eta * C_sad, by positivity, ?_⟩
  intro t N ht htN ht_le
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let y : ℝ := saddlePoint t N
  have hy0 : 0 < y := saddlePoint_pos ht hN
  have hy_lt : y < Real.sqrt ((t : ℝ) / (23 * N)) := by
    have h1 := saddlePoint_lt_saddleLeading ht htN
    rw [saddleLeading_def] at h1
    have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
    have hM_N := shiftedWeight_gt_mul_N hN htN
    have h2 : (t : ℝ) / (24 * shiftedWeight t N) < (t : ℝ) / (23 * N) :=
      div_lt_div_of_pos_left ht_pos (by positivity) (by linarith)
    exact h1.trans (Real.sqrt_lt_sqrt (div_pos ht_pos (mul_pos (by norm_num) hM_pos)).le h2)
  have hyt_bound : y / (t : ℝ) ≤ 1 / Real.sqrt ((N : ℝ) * t) := by
    have hyt_sq : (y / (t : ℝ)) ^ 2 ≤ 1 / ((N : ℝ) * t) := by
      have hy2 : y ^ 2 ≤ (t : ℝ) / (23 * N) := by
        calc y ^ 2 ≤ (Real.sqrt ((t : ℝ) / (23 * N))) ^ 2 :=
              pow_le_pow_left₀ hy0.le hy_lt.le 2
          _ = (t : ℝ) / (23 * N) := Real.sq_sqrt (by positivity)
      calc (y / (t : ℝ)) ^ 2 = y ^ 2 / (t : ℝ) ^ 2 := div_pow _ _ _
        _ ≤ ((t : ℝ) / (23 * N)) / (t : ℝ) ^ 2 := by gcongr
        _ = 1 / (23 * ((N : ℝ) * t)) := by field_simp [ht_pos.ne', hN_pos.ne']
        _ ≤ 1 / ((N : ℝ) * t) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            nlinarith [mul_pos hN_pos ht_pos]
    have hsqrt := Real.sqrt_le_sqrt hyt_sq
    rw [Real.sqrt_sq (div_pos hy0 ht_pos).le, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
    exact hsqrt
  let S : ℝ := y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * shiftedWeight t N * y) *
    (aCoeff t (Complex.I * y)).re / Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re)
  have hS_pos : 0 < S := by
    dsimp [S]
    have ha := aCoeff_mul_I_re_pos t hy0
    have hm2 := re_mu_two_pos hy0
    positivity
  let E_sad : ℝ := (multipartitionCount t N : ℝ) / S - 1
  have hE_sad : |E_sad| ≤ C_sad / Real.sqrt ((N : ℝ) * t) := by
    have h1 : |E_sad| ≤ C_sad * (y / (t : ℝ)) := hrel_sad ht htN
    calc |E_sad| ≤ C_sad * (y / (t : ℝ)) := h1
      _ ≤ C_sad * (1 / Real.sqrt ((N : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hyt_bound hC_sad.le
      _ = C_sad / Real.sqrt ((N : ℝ) * t) := by ring
  obtain ⟨v, E₁, hv1, hv2, hE₁, hS_eq⟩ := exists_saddle_main_expansion ht htN
  change S = multipartitionMain t N * Real.exp E₁ *
    Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) at hS_eq
  let E_eta : ℝ := Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) - 1
  have hE_eta : |E_eta| ≤ K_eta / Real.sqrt ((N : ℝ) * t) :=
    heta ht htN ht_le (by linarith) hv2.le
  let E₂ : ℝ := E_eta + E_sad + E_eta * E_sad
  have hNt1 : 1 ≤ Real.sqrt ((N : ℝ) * t) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hE₂ : |E₂| ≤ (K_eta + C_sad + K_eta * C_sad) / Real.sqrt ((N : ℝ) * t) := by
    have hprod : |E_eta * E_sad| ≤ (K_eta * C_sad) / Real.sqrt ((N : ℝ) * t) := by
      have hsq_ge : Real.sqrt ((N : ℝ) * t) ≤ Real.sqrt ((N : ℝ) * t) * Real.sqrt ((N : ℝ) * t) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _) hNt1
      calc |E_eta * E_sad| = |E_eta| * |E_sad| := abs_mul _ _
        _ ≤ (K_eta / Real.sqrt ((N : ℝ) * t)) * (C_sad / Real.sqrt ((N : ℝ) * t)) :=
            mul_le_mul hE_eta hE_sad (abs_nonneg _) (by positivity)
        _ = (K_eta * C_sad) / (Real.sqrt ((N : ℝ) * t) * Real.sqrt ((N : ℝ) * t)) := by ring
        _ ≤ (K_eta * C_sad) / Real.sqrt ((N : ℝ) * t) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (mul_pos hN_pos ht_pos))
              hsq_ge
    calc |E_eta + E_sad + E_eta * E_sad|
        ≤ |E_eta| + |E_sad| + |E_eta * E_sad| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ K_eta / Real.sqrt ((N : ℝ) * t) + C_sad / Real.sqrt ((N : ℝ) * t) +
            (K_eta * C_sad) / Real.sqrt ((N : ℝ) * t) :=
          add_le_add (add_le_add hE_eta hE_sad) hprod
      _ = (K_eta + C_sad + K_eta * C_sad) / Real.sqrt ((N : ℝ) * t) := by ring
  refine ⟨E₁, E₂, hE₁, hE₂, ?_⟩
  have hpt : (multipartitionCount t N : ℝ) = S * (1 + E_sad) := by
    dsimp [E_sad]
    field_simp [hS_pos.ne']
    ring
  rw [hpt, hS_eq]
  have heta1 : Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) = 1 + E_eta := by
    dsimp [E_eta]; ring
  rw [heta1]
  dsimp [E₂]
  ring

/-- Explicit asymptotic formula for $p_t(N)$ for all sufficiently large $N \ge N_0$ and
$0 < t \le C_0 N^{1 - \epsilon}$ ($\epsilon, C_0 > 0$). -/
theorem exists_multipartitionCount_asymptotic {ε C₀ : ℝ}
    (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ N₀ : ℕ, ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ), ∀ {t N : ℕ},
      N₀ ≤ N → 0 < t → (t : ℝ) ≤ C₀ * (N : ℝ) ^ (1 - ε) →
        ∃ E₁ E₂ : ℝ,
          |E₁| ≤ K₁ * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) ∧
          |E₂| ≤ K₂ / Real.sqrt ((N : ℝ) * t) ∧
          (multipartitionCount t N : ℝ) =
            multipartitionMain t N * Real.exp E₁ * (1 + E₂) := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hlt⟩ := exists_multipartitionCount_asymptotic_of_lt hε hC₀
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hε).eventually (Filter.Ici_mem_atTop (C₀ + 1)))
  let M₀ : ℝ := max X (1 : ℝ)
  refine ⟨Nat.ceil M₀ + 1, K₁, hK₁, K₂, hK₂, ?_⟩
  intro t N hN_ge ht ht_le
  have hM0_N : M₀ ≤ (N : ℝ) := by
    have h2 : M₀ ≤ (Nat.ceil M₀ : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hN_ge)
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := (le_max_right X (1 : ℝ)).trans hM0_N
  have hNX : X ≤ (N : ℝ) := (le_max_left X (1 : ℝ)).trans hM0_N
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hC0_lt : C₀ < (N : ℝ) ^ ε := by linarith [hX (N : ℝ) hNX]
  have ht_lt_real : (t : ℝ) < (N : ℝ) := by
    have hpow_pos : 0 < (N : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hN_pos _
    have hprod : C₀ * (N : ℝ) ^ (1 - ε) < (N : ℝ) ^ ε * (N : ℝ) ^ (1 - ε) :=
      mul_lt_mul_of_pos_right hC0_lt hpow_pos
    rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one] at hprod
    exact ht_le.trans_lt hprod
  have htN : t < N := Nat.cast_lt.mp ht_lt_real
  exact hlt ht htN ht_le

/-! ### 2. Murty and Rademacher asymptotics for fixed `t` and `t = 1` -/

/-- Explicit asymptotic main term in Murty's formula:
$$\left(\frac{t}{24}\right)^{\frac{t+1}{4}}
  \frac{\exp\!\left(\frac{2\pi}{\sqrt{6}} \sqrt{N t}\right)}
  {\sqrt{2}\, N^{\frac{t+3}{4}}}.$$ -/
noncomputable def murtyMain (t N : ℕ) : ℝ :=
  ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
    Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t)) /
    (Real.sqrt 2 * (N : ℝ) ^ (((t : ℝ) + 3) / 4))

/-- Definitional unfolding of `murtyMain`. -/
theorem murtyMain_def (t N : ℕ) :
    murtyMain t N =
      ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
        Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t)) /
        (Real.sqrt 2 * (N : ℝ) ^ (((t : ℝ) + 3) / 4)) := by
  rfl

/-- Positivity of `murtyMain t N` whenever `0 < t` and `0 < N`. -/
theorem murtyMain_pos {t N : ℕ} (ht : 0 < t) (hN : 0 < N) : 0 < murtyMain t N := by
  rw [murtyMain_def]
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  positivity

/-- Explicit asymptotic main term in Rademacher's formula for $p(N)$:
$$\frac{1}{4\sqrt{3} N} \exp\!\left(\frac{2\pi}{\sqrt{6}} \sqrt{N}\right).$$ -/
noncomputable def rademacherMain (N : ℕ) : ℝ :=
  1 / (4 * Real.sqrt 3 * (N : ℝ)) *
    Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt N)

/-- Definitional unfolding of `rademacherMain`. -/
theorem rademacherMain_def (N : ℕ) :
    rademacherMain N =
      1 / (4 * Real.sqrt 3 * (N : ℝ)) *
        Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt N) := by
  rfl

/-- Positivity of `rademacherMain N` for all `0 < N`. -/
theorem rademacherMain_pos {N : ℕ} (hN : 0 < N) : 0 < rademacherMain N := by
  rw [rademacherMain_def]
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  positivity

/-- At `t = 1`, `murtyMain 1 N` coincides identically with `rademacherMain N`. -/
theorem murtyMain_one_left (N : ℕ) : murtyMain 1 N = rademacherMain N := by
  rw [murtyMain_def, rademacherMain_def]
  simp only [Nat.cast_one, mul_one]
  have h24 : ((1 : ℝ) / 24) ^ (((1 : ℝ) + 1) / 4) = (Real.sqrt 24)⁻¹ := by
    rw [show (((1 : ℝ) + 1) / 4) = (1 / 2 : ℝ) by norm_num, one_div,
      Real.inv_rpow (by norm_num), Real.sqrt_eq_rpow]
  have hsqrt48 : Real.sqrt 24 * Real.sqrt 2 = 4 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
      show (24 : ℝ) * 2 = 16 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 16 = 4 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  have hN_exp : (N : ℝ) ^ (((1 : ℝ) + 3) / 4) = (N : ℝ) := by
    rw [show (((1 : ℝ) + 3) / 4) = (1 : ℝ) by norm_num, Real.rpow_one]
  rw [h24, hN_exp]
  have h24_ne : Real.sqrt 24 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  by_cases hN0 : (N : ℝ) = 0
  · simp [hN0]
  · calc (Real.sqrt 24)⁻¹ * Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt N) /
          (Real.sqrt 2 * (N : ℝ))
        = 1 / (Real.sqrt 24 * Real.sqrt 2 * (N : ℝ)) *
            Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt N) := by
          field_simp [h24_ne, h2_ne, hN0]
      _ = 1 / (4 * Real.sqrt 3 * (N : ℝ)) *
            Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt N) := by rw [hsqrt48]

private lemma abs_log_div_le_of_le {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) :
    |Real.log (v / u)| ≤ (v - u) / u := by
  have hv0 : 0 < v := hu0.trans_le huv
  rw [Real.log_div hv0.ne' hu0.ne', ← neg_sub (Real.log u) (Real.log v), abs_neg,
    ← Real.log_div hu0.ne' hv0.ne', abs_of_nonpos (Real.log_nonpos (by positivity)
      ((div_le_one hv0).mpr huv)), ← Real.log_inv, inv_div]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  have heq : v / u - 1 = (v - u) / u := by field_simp [hu0.ne']
  linarith

/-- Murty's asymptotic formula in explicit relative-error form: for every fixed integer `t ≥ 1`,
there exists `K > 0` such that for all `N ≥ 1`, `|p_t(N) / murtyMain t N - 1| ≤ K * N ^ (-1/2)`. -/
theorem exists_multipartitionCount_fixed_relError {t : ℕ} (ht : 0 < t) :
    ∃ K > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N →
      |(multipartitionCount t N : ℝ) / murtyMain t N - 1| ≤
        K * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨N₀, K₁, hK₁, K₂, hK₂, hasym⟩ :=
    exists_multipartitionCount_asymptotic (by norm_num : (0 : ℝ) < 1 / 2) ht_pos
  let C_e : ℝ := K₁ * (t : ℝ) ^ ((3 : ℝ) / 2) +
    (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * ((t : ℝ) / 24) +
    (((t : ℝ) + 3) / 4) * ((t : ℝ) / 23)
  have hCe_pos : 0 < C_e := by positivity
  let Ncut : ℕ := max N₀ (max (t + 1) (Nat.ceil (C_e ^ 2) + 1))
  let S : Set ℕ := Set.Ico 1 Ncut
  have hS_fin : S.Finite := Set.finite_Ico 1 Ncut
  let errFn : ℕ → ℝ := fun N ↦
    |(multipartitionCount t N : ℝ) / murtyMain t N - 1| / (N : ℝ) ^ (-(1 / 2 : ℝ))
  obtain ⟨B, hB⟩ := (hS_fin.image errFn).bddAbove
  refine ⟨max (2 * C_e + 3 * K₂) B + 1, by positivity, ?_⟩
  intro N hN1
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN1
  by_cases hN_large : Ncut ≤ N
  · have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN_large
    have htN : t < N := by
      have h1 : t + 1 ≤ Ncut := (le_max_left _ _).trans (le_max_right _ _)
      omega
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have ht_le : (t : ℝ) ≤ (t : ℝ) * (N : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
      have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
        Real.one_le_rpow hN_ge1 (by norm_num)
      exact le_mul_of_one_le_right ht_pos.le hpow
    obtain ⟨E₁, E₂, hE₁, hE₂, hpt⟩ := hasym hN0 ht ht_le
    let M : ℝ := shiftedWeight t N
    have hM_pos : 0 < M := shiftedWeight_pos ht htN
    have hM_N : (23 / 24 : ℝ) * (N : ℝ) < M := shiftedWeight_gt_mul_N hN1 htN
    have hM_lt_N : M ≤ (N : ℝ) := by
      dsimp [M]; rw [shiftedWeight_def]; linarith
    let Δ_exp : ℝ := (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * (Real.sqrt M - Real.sqrt N)
    let Δ_pow : ℝ := (((t : ℝ) + 3) / 4) * Real.log ((N : ℝ) / M)
    have h_ratio : multipartitionMain t N / murtyMain t N = Real.exp (Δ_exp + Δ_pow) := by
      rw [multipartitionMain_def, murtyMain_def]
      have hA_ne : ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) ≠ 0 := by positivity
      have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hMpow_ne : M ^ (((t : ℝ) + 3) / 4) ≠ 0 := by positivity
      have hNpow_ne : (N : ℝ) ^ (((t : ℝ) + 3) / 4) ≠ 0 := by positivity
      have hexp_ratio :
          Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M) /
            Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t)) =
          Real.exp Δ_exp := by
        rw [← Real.exp_sub, mul_comm (N : ℝ) t, Real.sqrt_mul ht_pos.le]
        congr 1; dsimp [Δ_exp]; ring
      have hpow_ratio : (N : ℝ) ^ (((t : ℝ) + 3) / 4) / M ^ (((t : ℝ) + 3) / 4) =
          Real.exp Δ_pow := by
        rw [← Real.div_rpow hN_pos.le hM_pos.le, Real.rpow_def_of_pos (div_pos hN_pos hM_pos)]
        congr 1; dsimp [Δ_pow]; ring
      rw [Real.exp_add, ← hexp_ratio, ← hpow_ratio]
      change (((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
          Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M) /
          (Real.sqrt 2 * M ^ (((t : ℝ) + 3) / 4))) /
        (((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
          Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t)) /
          (Real.sqrt 2 * (N : ℝ) ^ (((t : ℝ) + 3) / 4))) = _
      field_simp [hA_ne, hrt2_ne, hMpow_ne, hNpow_ne]
    have hΔ_exp_abs : |Δ_exp| ≤
        (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * ((t : ℝ) / 24) / Real.sqrt N := by
      have hdiff : Real.sqrt M - Real.sqrt N = -((t : ℝ) / 24) / (Real.sqrt M + Real.sqrt N) := by
        have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
        apply eq_div_of_mul_eq (by positivity)
        have hsq : Real.sqrt M ^ 2 - Real.sqrt N ^ 2 = -((t : ℝ) / 24) := by
          rw [Real.sq_sqrt hM_pos.le, Real.sq_sqrt hN_pos.le]
          dsimp [M]; rw [shiftedWeight_def]; ring
        linear_combination hsq
      have habs_diff : |Real.sqrt M - Real.sqrt N| ≤ ((t : ℝ) / 24) / Real.sqrt N := by
        rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hN_pos)
          (le_add_of_nonneg_left (Real.sqrt_nonneg M))
      dsimp [Δ_exp]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * |Real.sqrt M - Real.sqrt N|
          ≤ (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * (((t : ℝ) / 24) / Real.sqrt N) := by
            gcongr
        _ = (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * ((t : ℝ) / 24) / Real.sqrt N := by ring
    have hΔ_pow_abs : |Δ_pow| ≤ (((t : ℝ) + 3) / 4) * ((t : ℝ) / 23) / Real.sqrt N := by
      have hlog_le : |Real.log ((N : ℝ) / M)| ≤ ((t : ℝ) / 23) / Real.sqrt N := by
        have hdiff_M : (N : ℝ) - M = (t : ℝ) / 24 := by
          dsimp [M]; rw [shiftedWeight_def]; ring
        have hN_sqrt : Real.sqrt N ≤ (N : ℝ) := by
          calc Real.sqrt N ≤ Real.sqrt ((N : ℝ) * (N : ℝ)) :=
                Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hN_ge1)
            _ = (N : ℝ) := Real.sqrt_mul_self hN_pos.le
        calc |Real.log ((N : ℝ) / M)| ≤ ((N : ℝ) - M) / M := abs_log_div_le_of_le hM_pos hM_lt_N
          _ = ((t : ℝ) / 24) / M := by rw [hdiff_M]
          _ ≤ ((t : ℝ) / 24) / ((23 / 24 : ℝ) * (N : ℝ)) := by gcongr
          _ = ((t : ℝ) / 23) / (N : ℝ) := by ring
          _ ≤ ((t : ℝ) / 23) / Real.sqrt N := by gcongr
      dsimp [Δ_pow]
      rw [abs_mul, abs_of_pos (by positivity)]
      calc (((t : ℝ) + 3) / 4) * |Real.log ((N : ℝ) / M)|
          ≤ (((t : ℝ) + 3) / 4) * (((t : ℝ) / 23) / Real.sqrt N) := by gcongr
        _ = (((t : ℝ) + 3) / 4) * ((t : ℝ) / 23) / Real.sqrt N := by ring
    let E_tot : ℝ := E₁ + Δ_exp + Δ_pow
    have hE_tot_bound : |E_tot| ≤ C_e / Real.sqrt N := by
      calc |E₁ + Δ_exp + Δ_pow|
          ≤ |E₁| + |Δ_exp| + |Δ_pow| :=
            (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ K₁ * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) +
              (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * ((t : ℝ) / 24) / Real.sqrt N +
              (((t : ℝ) + 3) / 4) * ((t : ℝ) / 23) / Real.sqrt N :=
            add_le_add (add_le_add hE₁ hΔ_exp_abs) hΔ_pow_abs
        _ = C_e / Real.sqrt N := by dsimp [C_e]; ring
    have hCe_le : C_e ≤ Real.sqrt N := by
      have hceil_le : Nat.ceil (C_e ^ 2) + 1 ≤ Ncut :=
        (le_max_right (t + 1) _).trans (le_max_right N₀ _)
      have hN_sq : C_e ^ 2 ≤ (N : ℝ) := by
        have h1 : C_e ^ 2 ≤ (Nat.ceil (C_e ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (C_e ^ 2) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Nat.le_of_succ_le (hceil_le.trans hN_large))
        linarith
      exact Real.le_sqrt_of_sq_le hN_sq
    have hE_tot_le1 : |E_tot| ≤ 1 := by
      refine hE_tot_bound.trans ?_
      rw [div_le_one (Real.sqrt_pos.mpr hN_pos)]
      exact hCe_le
    have hexp_sub : |Real.exp E_tot - 1| ≤ 2 * C_e / Real.sqrt N := by
      calc |Real.exp E_tot - 1| ≤ 2 * |E_tot| := Real.abs_exp_sub_one_le hE_tot_le1
        _ ≤ 2 * (C_e / Real.sqrt N) := by gcongr
        _ = 2 * C_e / Real.sqrt N := by ring
    have hexp_le2 : |Real.exp E_tot - 1| ≤ 2 := by
      calc |Real.exp E_tot - 1| ≤ 2 * |E_tot| := Real.abs_exp_sub_one_le hE_tot_le1
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := by norm_num
    have hE₂_sqrtN : |E₂| ≤ K₂ / Real.sqrt N := by
      have hsqrt_le : Real.sqrt N ≤ Real.sqrt ((N : ℝ) * t) := by
        apply Real.sqrt_le_sqrt
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        exact le_mul_of_one_le_right hN_pos.le ht1
      calc |E₂| ≤ K₂ / Real.sqrt ((N : ℝ) * t) := hE₂
        _ ≤ K₂ / Real.sqrt N := by gcongr
    have hmul_eq : (multipartitionCount t N : ℝ) / murtyMain t N - 1 =
        (Real.exp E_tot - 1) + E₂ + (Real.exp E_tot - 1) * E₂ := by
      calc (multipartitionCount t N : ℝ) / murtyMain t N - 1
          = (multipartitionMain t N / murtyMain t N) * Real.exp E₁ * (1 + E₂) - 1 := by
            rw [hpt]; ring
        _ = (Real.exp (Δ_exp + Δ_pow) * Real.exp E₁) * (1 + E₂) - 1 := by rw [h_ratio]
        _ = Real.exp E_tot * (1 + E₂) - 1 := by
            rw [← Real.exp_add]; congr 3; dsimp [E_tot]; ring
        _ = (Real.exp E_tot - 1) + E₂ + (Real.exp E_tot - 1) * E₂ := by ring
    have hrpow_inv : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
      rw [Real.rpow_neg hN_pos.le, Real.sqrt_eq_rpow]
    rw [hmul_eq, hrpow_inv]
    calc |(Real.exp E_tot - 1) + E₂ + (Real.exp E_tot - 1) * E₂|
        ≤ |Real.exp E_tot - 1| + |E₂| + |Real.exp E_tot - 1| * |E₂| := by
          rw [← abs_mul]; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 2 * C_e / Real.sqrt N + K₂ / Real.sqrt N + 2 * (K₂ / Real.sqrt N) :=
          add_le_add (add_le_add hexp_sub hE₂_sqrtN)
            (mul_le_mul hexp_le2 hE₂_sqrtN (abs_nonneg _) (by norm_num))
      _ = (2 * C_e + 3 * K₂) * (Real.sqrt N)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ (max (2 * C_e + 3 * K₂) B + 1) * (Real.sqrt N)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [le_max_left (2 * C_e + 3 * K₂) B]
  · push Not at hN_large
    have hmem : N ∈ S := ⟨hN1, hN_large⟩
    have hsup : errFn N ≤ B := hB (Set.mem_image_of_mem errFn hmem)
    have hr_pos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
    dsimp only [errFn] at hsup
    rw [div_le_iff₀ hr_pos] at hsup
    calc |(multipartitionCount t N : ℝ) / murtyMain t N - 1|
        ≤ B * (N : ℝ) ^ (-(1 / 2 : ℝ)) := hsup
      _ ≤ (max (2 * C_e + 3 * K₂) B + 1) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr; linarith [le_max_right (2 * C_e + 3 * K₂) B]

/-- `Asymptotics.IsBigO` formulation of Murty's asymptotic for fixed `t ≥ 1`. -/
theorem multipartitionCount_fixed_isBigO {t : ℕ} (ht : 0 < t) :
    (fun N : ℕ ↦ (multipartitionCount t N : ℝ) / murtyMain t N - 1)
      =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨K, _, hK⟩ := exists_multipartitionCount_fixed_relError ht
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  exact hK hN

/-- Rademacher's asymptotic formula for `p(N) = Fintype.card (Nat.Partition N)` derived by
specializing `murtyMain` to `t = 1`. -/
theorem exists_partition_rademacher_relError :
    ∃ K > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N →
      |(Fintype.card (Nat.Partition N) : ℝ) / rademacherMain N - 1| ≤
        K * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK, hrel⟩ := exists_multipartitionCount_fixed_relError (t := 1) Nat.one_pos
  refine ⟨K, hK, fun {N} hN ↦ ?_⟩
  rw [← multipartitionCount_one_left N, ← murtyMain_one_left N]
  exact hrel hN

/-- `Asymptotics.IsBigO` formulation of Rademacher's asymptotic formula for `p(N)`. -/
theorem partition_rademacher_isBigO :
    (fun N : ℕ ↦ (Fintype.card (Nat.Partition N) : ℝ) / rademacherMain N - 1)
      =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨K, _, hK⟩ := exists_partition_rademacher_relError
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  exact hK hN

end Papers.arxiv_2607_09159
