module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katelynn Huneycutt, Samantha
   Sandberg-Clark, Liz Vivas, "A Non-Autonomous Model for Parabolic Implosion",
   arXiv:2601.16311, https://arxiv.org/abs/2601.16311. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16311.PerturbedPolyLimits
public import Papers.arxiv_2601_16311.AdditiveChebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Non-Autonomous Parabolic Implosion: Theorems A and B

Section 4 main convergence theorems for `arXiv:2601.16311v1` (*A Non-Autonomous Model for
Parabolic Implosion*, by Katelynn Huneycutt, Samantha Sandberg-Clark, and Liz Vivas), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_16311.thm_A_1`, `Papers.arxiv_2601_16311.thm_A_2`,
  `Papers.arxiv_2601_16311.thm_A_3`, `Papers.arxiv_2601_16311.thm_A`:
  purely multiplicative parabolic implosion.
* `Papers.arxiv_2601_16311.thm_B_1`, `Papers.arxiv_2601_16311.thm_B_2`,
  `Papers.arxiv_2601_16311.thm_B_3`, `Papers.arxiv_2601_16311.thm_B_4`,
  `Papers.arxiv_2601_16311.thm_B_5`, `Papers.arxiv_2601_16311.thm_B`:
  combined multiplicative and additive parabolic implosion.
* `Papers.arxiv_2601_16311.polyQ_one_eq_addPertQ`,
  `Papers.arxiv_2601_16311.polyR_one_eq_addPertR`:
  identifications with `addPertQ 2` and `addPertR 2` when `ρ ≡ 1`.
* `Papers.arxiv_2601_16311.thm_A_1_autonomous_witness`,
  `Papers.arxiv_2601_16311.thm_B_4_critical_witness`:
  concrete non-vacuity instantiations (`θ = 1 / N`, and `θ = 0, ε = π / N`).

## Source correspondence

`arXiv:2601.16311v1`, Introduction and Section 4:

* `thm_A_1`, `thm_A_2`, `thm_A_3`, `thm_A`: `\label{thm:A}` (cases 1–3).
* `thm_B_1`, `thm_B_2`, `thm_B_3`, `thm_B_4`, `thm_B_5`, `thm_B`: `\label{thm:B}` (cases 1–5).

## Formalization Notes

None. Formalization note: in Section 4 (`\label{thm:A}` item 2, `\label{thm:B}` items 2 and 5),
uniform boundedness of `c N k` is included as a standing hypothesis, matching the Introduction
statement of `\label{thm:A}`(2) and `\label{thm:B}`(2) and the `[Viv20]` hypotheses cited for
`\label{thm:B}`(5).
-/

public section

namespace Papers.arxiv_2601_16311

open Complex Filter Finset Topology
open scoped OnePoint

/-! ### Auxiliary perturbation bounds and congruence bridges -/

private lemma exp_sub_exp_root (N : ℕ) (θ : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * θ) - Complex.exp (2 * Real.pi * Complex.I / N) =
      Complex.exp (2 * Real.pi * Complex.I / N) *
        (Complex.exp (2 * Real.pi * Complex.I * (θ - (N : ℂ)⁻¹)) - 1) := by
  have harg : 2 * Real.pi * Complex.I * θ =
      2 * Real.pi * Complex.I / N + 2 * Real.pi * Complex.I * (θ - (N : ℂ)⁻¹) := by
    rw [div_eq_mul_inv]
    ring
  rw [harg, Complex.exp_add]
  ring

private lemma b_bound_cubic (θ : ℕ → ℕ → ℂ) {C : ℝ}
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, ‖θ N k - (N : ℂ)⁻¹‖ ≤ C / (N : ℝ) ^ 3) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    let b : ℕ → ℕ → ℂ := fun N k ↦ Complex.exp (2 * Real.pi * Complex.I * θ N k) - ρ₀ N
    ∀ᶠ N in atTop, 1 ≤ N ∧
      ∀ k ∈ Finset.Icc 1 N, ‖b N k‖ ≤ 4 * Real.pi * C / (N : ℝ) ^ 3 := by
  intro ρ₀ b
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop (2 * Real.pi * C), hθ] with
    N hN1 hNpow hθN
  refine ⟨hN1, fun k hk ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set x : ℂ := 2 * Real.pi * Complex.I * (θ N k - (N : ℂ)⁻¹)
  have hx_norm : ‖x‖ ≤ 2 * Real.pi * C / (N : ℝ) ^ 3 := by
    rw [show x = 2 * Real.pi * Complex.I * (θ N k - (N : ℂ)⁻¹) from rfl, norm_two_pi_I_mul]
    calc
      2 * Real.pi * ‖θ N k - (N : ℂ)⁻¹‖
        ≤ 2 * Real.pi * (C / (N : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (hθN k hk) (by positivity)
      _ = 2 * Real.pi * C / (N : ℝ) ^ 3 := by ring
  have hx1 : ‖x‖ ≤ 1 := hx_norm.trans ((div_le_one (by positivity)).mpr hNpow)
  change ‖Complex.exp (2 * Real.pi * Complex.I * θ N k) -
    Complex.exp (2 * Real.pi * Complex.I / N)‖ ≤ 4 * Real.pi * C / (N : ℝ) ^ 3
  rw [exp_sub_exp_root, norm_mul, norm_exp_two_pi_mul_I_div, one_mul]
  calc
    ‖Complex.exp x - 1‖ ≤ 2 * ‖x‖ := Complex.norm_exp_sub_one_le hx1
    _ ≤ 2 * (2 * Real.pi * C / (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hx_norm (by positivity)
    _ = 4 * Real.pi * C / (N : ℝ) ^ 3 := by ring

private lemma b_decomp_paired (θ c : ℕ → ℕ → ℂ) {C : ℝ} (hC : 0 < C)
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      θ N k = (N : ℂ)⁻¹ + c N k / (N : ℂ) ^ 2)
    (hc : ∀ᶠ N in atTop,
      (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
      (∀ k ∈ Finset.Icc 1 (N - 2), Odd k → ‖c N k + c N (k + 1)‖ ≤ C / N)) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    let b : ℕ → ℕ → ℂ := fun N k ↦ Complex.exp (2 * Real.pi * Complex.I * θ N k) - ρ₀ N
    let E : ℕ → ℕ → ℂ := fun N k ↦ b N k - 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 2
    ∃ C' > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 2 + E N k ∧
      ‖2 * Real.pi * Complex.I * c N k‖ ≤ C' ∧
      ‖c N k‖ ≤ C' ∧
      ‖E N k‖ ≤ C' / (N : ℝ) ^ 3 ∧
      (Odd k → k + 1 ≤ N - 1 →
        ‖2 * Real.pi * Complex.I * c N k + 2 * Real.pi * Complex.I * c N (k + 1)‖ ≤
          C' / (N : ℝ)) ∧
      (Odd k → k + 1 ≤ N - 1 → ‖c N k + c N (k + 1)‖ ≤ C' / (N : ℝ)) := by
  intro ρ₀ b E
  let C' : ℝ := max (max (2 * Real.pi * C) C) (8 * Real.pi ^ 2 * C + 4 * Real.pi ^ 2 * C ^ 2)
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C', hC', ?_⟩
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * Real.pi), hpow.eventually_ge_atTop (2 * Real.pi * C), hθ, hc] with
    N hN1 hN2pi hNpow hθN ⟨hc_bd, hc_pair⟩ k hk
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hρ_diff : ‖ρ₀ N - 1‖ ≤ 4 * Real.pi / N := by
    have h2pi := norm_two_pi_I_mul (1 : ℂ)
    rw [mul_one, norm_one, mul_one] at h2pi
    have hy1 : ‖2 * Real.pi * Complex.I / (N : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, h2pi, div_le_one hNpos]
      exact hN2pi
    calc
      ‖ρ₀ N - 1‖ ≤ 2 * ‖2 * Real.pi * Complex.I / (N : ℂ)‖ := Complex.norm_exp_sub_one_le hy1
      _ = 4 * Real.pi / N := by rw [norm_div, Complex.norm_natCast, h2pi]; ring
  set x : ℂ := 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 2
  have hx_norm : ‖x‖ ≤ 2 * Real.pi * C / (N : ℝ) ^ 2 := by
    rw [show x = 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 2 from rfl, norm_div, norm_pow,
      Complex.norm_natCast, norm_two_pi_I_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc_bd k hk) (by positivity)) (by positivity)
  have hx1 : ‖x‖ ≤ 1 := hx_norm.trans ((div_le_one (by positivity)).mpr hNpow)
  have hE_eq : E N k = (ρ₀ N - 1) * x + ρ₀ N * (Complex.exp x - 1 - x) := by
    have hb_eq : b N k = ρ₀ N * (Complex.exp x - 1) := by
      change Complex.exp (2 * Real.pi * Complex.I * θ N k) -
        Complex.exp (2 * Real.pi * Complex.I / N) =
        Complex.exp (2 * Real.pi * Complex.I / N) * (Complex.exp x - 1)
      rw [exp_sub_exp_root, hθN k hk]
      have hx_arg : 2 * Real.pi * Complex.I * ((N : ℂ)⁻¹ + c N k / (N : ℂ) ^ 2 - (N : ℂ)⁻¹) =
          x := by
        dsimp only [x]; ring
      rw [hx_arg]
    change b N k - 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 2 =
      (ρ₀ N - 1) * x + ρ₀ N * (Complex.exp x - 1 - x)
    rw [hb_eq]
    dsimp only [x]
    ring
  have hE_le : ‖E N k‖ ≤ C' / (N : ℝ) ^ 3 := by
    have h1 : ‖(ρ₀ N - 1) * x‖ ≤ 8 * Real.pi ^ 2 * C / (N : ℝ) ^ 3 := by
      rw [norm_mul]
      calc
        ‖ρ₀ N - 1‖ * ‖x‖ ≤ (4 * Real.pi / N) * (2 * Real.pi * C / (N : ℝ) ^ 2) :=
            mul_le_mul hρ_diff hx_norm (norm_nonneg _) (by positivity)
        _ = 8 * Real.pi ^ 2 * C / (N : ℝ) ^ 3 := by ring
    have h2 : ‖ρ₀ N * (Complex.exp x - 1 - x)‖ ≤ 4 * Real.pi ^ 2 * C ^ 2 / (N : ℝ) ^ 3 := by
      rw [norm_mul, show ‖ρ₀ N‖ = 1 from norm_exp_two_pi_mul_I_div N, one_mul]
      calc
        ‖Complex.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hx1
        _ ≤ (2 * Real.pi * C / (N : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
        _ = 4 * Real.pi ^ 2 * C ^ 2 / (N : ℝ) ^ 4 := by ring
        _ ≤ 4 * Real.pi ^ 2 * C ^ 2 / (N : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ hN1r (by omega))
    calc
      ‖E N k‖ = ‖(ρ₀ N - 1) * x + ρ₀ N * (Complex.exp x - 1 - x)‖ := by rw [hE_eq]
      _ ≤ ‖(ρ₀ N - 1) * x‖ + ‖ρ₀ N * (Complex.exp x - 1 - x)‖ := norm_add_le _ _
      _ ≤ 8 * Real.pi ^ 2 * C / (N : ℝ) ^ 3 + 4 * Real.pi ^ 2 * C ^ 2 / (N : ℝ) ^ 3 :=
          add_le_add h1 h2
      _ = (8 * Real.pi ^ 2 * C + 4 * Real.pi ^ 2 * C ^ 2) / (N : ℝ) ^ 3 := by ring
      _ ≤ C' / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hc_le : ‖c N k‖ ≤ C' :=
    (hc_bd k hk).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hc_pi_le : ‖2 * Real.pi * Complex.I * c N k‖ ≤ C' := by
    rw [norm_two_pi_I_mul]
    exact (mul_le_mul_of_nonneg_left (hc_bd k hk) (by positivity)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨by ring, hc_pi_le, hc_le, hE_le, fun hodd hlt ↦ ?_,
    fun hodd hlt ↦ ?_⟩
  · have hk_sub : k ∈ Finset.Icc 1 (N - 2) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩
    rw [show 2 * Real.pi * Complex.I * c N k + 2 * Real.pi * Complex.I * c N (k + 1) =
        2 * Real.pi * Complex.I * (c N k + c N (k + 1)) by ring, norm_two_pi_I_mul]
    calc
      2 * Real.pi * ‖c N k + c N (k + 1)‖ ≤ 2 * Real.pi * (C / N) :=
          mul_le_mul_of_nonneg_left (hc_pair k hk_sub hodd) (by positivity)
      _ = 2 * Real.pi * C / N := by ring
      _ ≤ C' / N := div_le_div_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
  · have hk_sub : k ∈ Finset.Icc 1 (N - 2) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩
    exact (hc_pair k hk_sub hodd).trans
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))

private lemma b_decomp_exp_seq (θ : ℕ → ℕ → ℂ) (C : ℂ)
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      θ N k = (N : ℂ)⁻¹ + C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    let b : ℕ → ℕ → ℂ := fun N k ↦ Complex.exp (2 * Real.pi * Complex.I * θ N k) - ρ₀ N
    let C₀ : ℕ → ℂ := fun N ↦ 2 * Real.pi * Complex.I * C * ρ₀ N
    let E : ℕ → ℕ → ℂ := fun N k ↦
      b N k - C₀ N * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2
    (∃ M₀ ≥ 0, ∀ᶠ N in atTop, ‖C₀ N‖ ≤ M₀) ∧
      (∃ C' > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = C₀ N * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2 + E N k ∧
        ‖E N k‖ ≤ C' / (N : ℝ) ^ 4) := by
  intro ρ₀ b C₀ E
  refine ⟨⟨2 * Real.pi * ‖C‖, by positivity, Eventually.of_forall fun N ↦ ?_⟩, ?_⟩
  · change ‖2 * Real.pi * Complex.I * C * ρ₀ N‖ ≤ 2 * Real.pi * ‖C‖
    rw [norm_mul, norm_two_pi_I_mul, show ‖ρ₀ N‖ = 1 from norm_exp_two_pi_mul_I_div N, mul_one]
  · refine ⟨4 * Real.pi ^ 2 * ‖C‖ ^ 2 + 1, by positivity, ?_⟩
    have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop (2 * Real.pi * ‖C‖), hθ] with
      N hN1 hNpow hθN k hk
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    set x : ℂ :=
      2 * Real.pi * Complex.I * (C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2)
    have hx_norm : ‖x‖ ≤ 2 * Real.pi * ‖C‖ / (N : ℝ) ^ 2 := by
      rw [show x = 2 * Real.pi * Complex.I *
          (C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) from rfl,
        norm_two_pi_I_mul, norm_div, norm_mul, norm_exp_two_pi_mul_I_mul_div, mul_one,
        norm_pow, Complex.norm_natCast]
      exact le_of_eq (by ring)
    have hx1 : ‖x‖ ≤ 1 := hx_norm.trans ((div_le_one (by positivity)).mpr hNpow)
    have hE_eq : E N k = ρ₀ N * (Complex.exp x - 1 - x) := by
      have hb_eq : b N k = ρ₀ N * (Complex.exp x - 1) := by
        change Complex.exp (2 * Real.pi * Complex.I * θ N k) -
          Complex.exp (2 * Real.pi * Complex.I / N) =
          Complex.exp (2 * Real.pi * Complex.I / N) * (Complex.exp x - 1)
        rw [exp_sub_exp_root, hθN k hk]
        have hx_arg : 2 * Real.pi * Complex.I * ((N : ℂ)⁻¹ +
            C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2 - (N : ℂ)⁻¹) = x := by
          dsimp only [x]; ring
        rw [hx_arg]
      change b N k - (2 * Real.pi * Complex.I * C * ρ₀ N) *
        Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2 =
        ρ₀ N * (Complex.exp x - 1 - x)
      rw [hb_eq]
      dsimp only [x]
      ring
    refine ⟨by ring, ?_⟩
    rw [hE_eq, norm_mul, show ‖ρ₀ N‖ = 1 from norm_exp_two_pi_mul_I_div N, one_mul]
    calc
      ‖Complex.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hx1
      _ ≤ (2 * Real.pi * ‖C‖ / (N : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
      _ = 4 * Real.pi ^ 2 * ‖C‖ ^ 2 / (N : ℝ) ^ 4 := by ring
      _ ≤ (4 * Real.pi ^ 2 * ‖C‖ ^ 2 + 1) / (N : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma polyQ_congr_of_Icc {ρ₁ ρ₂ ε₁ ε₂ : ℕ → ℂ} {N m : ℕ} (hm : m ≤ N + 1)
    (hρ : ∀ k ∈ Finset.Icc 1 N, ρ₁ k = ρ₂ k) (hε : ∀ k ∈ Finset.Icc 1 N, ε₁ k = ε₂ k) :
    polyQ ρ₁ ε₁ m = polyQ ρ₂ ε₂ m := by
  rw [polyQ_def, polyQ_def]
  refine pertRec_congr (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hjN : j ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega) hj
    rw [hρ j hjN, hε j hjN]
  · exact hρ j (Finset.Icc_subset_Icc_right (by omega) hj)

private lemma polyR_congr_of_Icc {ρ₁ ρ₂ ε₁ ε₂ : ℕ → ℂ} {N m : ℕ} (hm : m ≤ N + 1)
    (hρ : ∀ k ∈ Finset.Icc 1 N, ρ₁ k = ρ₂ k) (hε : ∀ k ∈ Finset.Icc 1 N, ε₁ k = ε₂ k) :
    polyR ρ₁ ε₁ m = polyR ρ₂ ε₂ m := by
  rw [polyR_def, polyR_def]
  refine pertRec_congr (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hjN : j ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega) hj
    rw [hρ j hjN, hε j hjN]
  · exact hρ j (Finset.Icc_subset_Icc_right (by omega) hj)

/-- Bridge between `polyQ` at `ρ ≡ 1` and the additive recurrence `addPertQ 2`. -/
theorem polyQ_one_eq_addPertQ (e : ℕ → ℂ) (k : ℕ) :
    polyQ (fun _ ↦ 1) e k = addPertQ 2 (fun j ↦ -(e j) ^ 2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [polyQ_add_two, addPertQ_add_two, ih0, ih1]
    ring

/-- Bridge between `polyR` at `ρ ≡ 1` and the additive recurrence `addPertR 2`. -/
theorem polyR_one_eq_addPertR (e : ℕ → ℂ) (k : ℕ) :
    polyR (fun _ ↦ 1) e k = addPertR 2 (fun j ↦ -(e j) ^ 2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [polyR_add_two, addPertR_add_two, ih0, ih1]
    ring

private lemma tendstoUniformlyOn_of_shifted_polyQ {θ b : ℕ → ℕ → ℂ}
    (hb : ∀ N k, b N k =
      Complex.exp (2 * Real.pi * Complex.I * θ N k) -
        Complex.exp (2 * Real.pi * Complex.I / N))
    (hq :
      let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) 0 (N - 1) + (ρ₀ N)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) 0 N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) 0 (N + 1)) atTop (𝓝 1))
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
    (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart
      (parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ)))
      id atTop K := by
  intro ρ
  dsimp only at hq
  have hρ_eq : ∀ (N : ℕ), (fun k ↦ Complex.exp (2 * Real.pi * Complex.I / N) + b N k) = ρ N :=
    fun N ↦ by ext k; rw [hb N k]; dsimp only [ρ]; ring
  have hqN : Tendsto (fun N ↦ polyQ (ρ N) 0 N) atTop (𝓝 0) := by
    simpa only [hρ_eq, Pi.zero_apply] using hq.2.1
  have hqN1 : Tendsto (fun N ↦ polyQ (ρ N) 0 (N + 1)) atTop (𝓝 1) := by
    simpa only [hρ_eq, Pi.zero_apply] using hq.2.2
  have hrN : Tendsto (fun N ↦ polyR (ρ N) 0 N) atTop (𝓝 1) := by simp [polyR_zero_eps]
  have hrN1 : Tendsto (fun N ↦ polyR (ρ N) 0 (N + 1)) atTop (𝓝 1) := by simp [polyR_zero_eps]
  exact tendstoUniformlyOn_id_of_polyQ_polyR ρ 0 (fun _ _ ↦ Complex.exp_ne_zero _)
    one_ne_zero hqN hqN1 hrN hrN1 hK

private lemma tendstoUniformlyOn_of_shifted_polyQR {θ ε b : ℕ → ℕ → ℂ}
    (hb : ∀ N k, b N k =
      Complex.exp (2 * Real.pi * Complex.I * θ N k) -
        Complex.exp (2 * Real.pi * Complex.I / N))
    (hq :
      let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N - 1) + (ρ₀ N)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1))
    (hr :
      let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
      Tendsto (fun N ↦ polyR (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ polyR (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1))
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
    (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart
      (parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ)))
      id atTop K := by
  intro ρ
  dsimp only at hq hr
  have hρ_eq : ∀ (N : ℕ), (fun k ↦ Complex.exp (2 * Real.pi * Complex.I / N) + b N k) = ρ N :=
    fun N ↦ by ext k; rw [hb N k]; dsimp only [ρ]; ring
  have hqN : Tendsto (fun N ↦ polyQ (ρ N) (ε N) N) atTop (𝓝 0) := by
    simpa only [hρ_eq] using hq.2.1
  have hqN1 : Tendsto (fun N ↦ polyQ (ρ N) (ε N) (N + 1)) atTop (𝓝 1) := by
    simpa only [hρ_eq] using hq.2.2
  have hrN : Tendsto (fun N ↦ polyR (ρ N) (ε N) N) atTop (𝓝 1) := by
    simpa only [hρ_eq] using hr.1
  have hrN1 : Tendsto (fun N ↦ polyR (ρ N) (ε N) (N + 1)) atTop (𝓝 1) := by
    simpa only [hρ_eq] using hr.2
  exact tendstoUniformlyOn_id_of_polyQ_polyR ρ ε (fun _ _ ↦ Complex.exp_ne_zero _)
    one_ne_zero hqN hqN1 hrN hrN1 hK

private lemma tendstoUniformlyOn_of_addPert_congr {θ ε ε' : ℕ → ℕ → ℂ}
    (hcongr : ∀ᶠ N in atTop,
      (∀ k ∈ Finset.Icc 1 N, θ N k = 0) ∧ (∀ k ∈ Finset.Icc 1 N, ε N k = ε' N k))
    (hlim :
      Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε' N k) ^ 2) N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε' N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) ∧
      Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε' N k) ^ 2) N) atTop (𝓝 (-1)) ∧
      Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε' N k) ^ 2) (N + 1)) atTop (𝓝 (-1)))
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
    (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart
      (parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ)))
      id atTop K := by
  intro ρ
  rcases hlim with ⟨hqN_add, hqN1_add, hrN_add, hrN1_add⟩
  have hρ_ε : ∀ᶠ N in atTop,
      (∀ k ∈ Finset.Icc 1 N, (1 : ℂ) = ρ N k) ∧ (∀ k ∈ Finset.Icc 1 N, ε' N k = ε N k) :=
    hcongr.mono fun N ⟨hθN, hεN⟩ ↦
      ⟨fun k hk ↦ by simp [ρ, hθN k hk], fun k hk ↦ (hεN k hk).symm⟩
  have hqN : Tendsto (fun N ↦ polyQ (ρ N) (ε N) N) atTop (𝓝 0) :=
    hqN_add.congr' (hρ_ε.mono fun N ⟨hρN, hεN⟩ ↦ by
      rw [← polyQ_one_eq_addPertQ, polyQ_congr_of_Icc (by omega) hρN hεN])
  have hqN1 : Tendsto (fun N ↦ polyQ (ρ N) (ε N) (N + 1)) atTop (𝓝 (-1)) :=
    hqN1_add.congr' (hρ_ε.mono fun N ⟨hρN, hεN⟩ ↦ by
      rw [← polyQ_one_eq_addPertQ, polyQ_congr_of_Icc le_rfl hρN hεN])
  have hrN : Tendsto (fun N ↦ polyR (ρ N) (ε N) N) atTop (𝓝 (-1)) :=
    hrN_add.congr' (hρ_ε.mono fun N ⟨hρN, hεN⟩ ↦ by
      rw [← polyR_one_eq_addPertR, polyR_congr_of_Icc (by omega) hρN hεN])
  have hrN1 : Tendsto (fun N ↦ polyR (ρ N) (ε N) (N + 1)) atTop (𝓝 (-1)) :=
    hrN1_add.congr' (hρ_ε.mono fun N ⟨hρN, hεN⟩ ↦ by
      rw [← polyR_one_eq_addPertR, polyR_congr_of_Icc le_rfl hρN hεN])
  exact tendstoUniformlyOn_id_of_polyQ_polyR ρ ε (fun _ _ ↦ Complex.exp_ne_zero _)
    (by norm_num) hqN hqN1 hrN hrN1 hK

/-! ### Theorem A: Purely Multiplicative Perturbations -/

/-- **Theorem A, Case (1)**:
when `θ N k = 1 / N + O(1 / N ^ 3)` uniformly for `1 ≤ k ≤ N`, the purely multiplicative
composition `f_N ∘ ⋯ ∘ f_1` with `f_k(z) = exp(2πi θ_k) z / (1 - z)` converges to the identity
uniformly on compact subsets of `ℂ`. -/
theorem thm_A_1 (θ : ℕ → ℕ → ℂ)
    (hθ : ∃ C > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      ‖θ N k - (N : ℂ)⁻¹‖ ≤ C / (N : ℝ) ^ 3)
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) 0
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  rcases hθ with ⟨C, hC, hθ_ev⟩
  let b : ℕ → ℕ → ℂ := fun N k ↦ ρ N k - Complex.exp (2 * Real.pi * Complex.I / N)
  have hb_bd := b_bound_cubic θ hθ_ev
  dsimp only at hb_bd
  have hcond : ∃ C' > 0, ∃ c E : ℕ → ℕ → ℂ, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = c N k / (N : ℂ) ^ 3 + E N k ∧ ‖c N k‖ ≤ C' ∧ ‖E N k‖ ≤ C' / (N : ℝ) ^ 4 := by
    refine ⟨4 * Real.pi * C, by positivity, fun N k ↦ (N : ℂ) ^ 3 * b N k, 0, ?_⟩
    filter_upwards [hb_bd] with N ⟨hN1, hbN⟩ k hk
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨by simp only [Pi.zero_apply, add_zero]; field_simp [hNc], ?_,
      by simp only [Pi.zero_apply, norm_zero]; positivity⟩
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc
      (N : ℝ) ^ 3 * ‖b N k‖ ≤ (N : ℝ) ^ 3 * (4 * Real.pi * C / (N : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (hbN k hk) (by positivity)
      _ = 4 * Real.pi * C := by field_simp [hNpos.ne']
  exact tendstoUniformlyOn_of_shifted_polyQ (fun _ _ ↦ rfl)
    (polyQ_limits_of_pert b 0 ⟨1, one_pos, Eventually.of_forall fun _ _ _ ↦ by simp⟩
      (Or.inl hcond)) hK

/-- **Theorem A, Case (2)**:
when `θ N k = 1 / N + c N k / N ^ 2` with `c N k` uniformly bounded and
`c N k + c N (k + 1) = O(1 / N)` for odd `k`, the purely multiplicative composition
`f_N ∘ ⋯ ∘ f_1` converges to the identity uniformly on compact subsets of `ℂ`. -/
theorem thm_A_2 (θ c : ℕ → ℕ → ℂ)
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, θ N k = (N : ℂ)⁻¹ + c N k / (N : ℂ) ^ 2)
    (hc : ∃ C > 0, ∀ᶠ N in atTop,
      (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
      (∀ k ∈ Finset.Icc 1 (N - 2), Odd k → ‖c N k + c N (k + 1)‖ ≤ C / N))
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) 0
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  rcases hc with ⟨C, hC, hc_ev⟩
  let b : ℕ → ℕ → ℂ := fun N k ↦ ρ N k - Complex.exp (2 * Real.pi * Complex.I / N)
  let E : ℕ → ℕ → ℂ := fun N k ↦ b N k - 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 2
  obtain ⟨C', hC', hdecomp⟩ := b_decomp_paired θ c hC hθ hc_ev
  have hcond : ∃ C' > 0, ∃ c' E' : ℕ → ℕ → ℂ, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = c' N k / (N : ℂ) ^ 2 + E' N k ∧ ‖c' N k‖ ≤ C' ∧ ‖E' N k‖ ≤ C' / (N : ℝ) ^ 3 ∧
      (Odd k → k + 1 ≤ N - 1 → ‖c' N k + c' N (k + 1)‖ ≤ C' / (N : ℝ)) := by
    refine ⟨C', hC', fun N k ↦ 2 * Real.pi * Complex.I * c N k, E, ?_⟩
    filter_upwards [hdecomp] with N hN k hk
    rcases hN k hk with ⟨hb_eq, hc_pi, _, hE_le, hpair_pi, _⟩
    exact ⟨hb_eq, hc_pi, hE_le, hpair_pi⟩
  exact tendstoUniformlyOn_of_shifted_polyQ (fun _ _ ↦ rfl)
    (polyQ_limits_of_pert b 0 ⟨1, one_pos, Eventually.of_forall fun _ _ _ ↦ by simp⟩
      (Or.inr (Or.inl hcond))) hK

/-- **Theorem A, Case (3)**:
when `θ N k = 1 / N + C * exp(2πi k / N) / N ^ 2` for a constant `C : ℂ`, the purely
multiplicative composition `f_N ∘ ⋯ ∘ f_1` converges to the identity uniformly on compact subsets
of `ℂ`. -/
theorem thm_A_3 (θ : ℕ → ℕ → ℂ) (C : ℂ)
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      θ N k = (N : ℂ)⁻¹ + C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2)
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) 0
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  let b : ℕ → ℕ → ℂ := fun N k ↦ ρ N k - Complex.exp (2 * Real.pi * Complex.I / N)
  let C₀ : ℕ → ℂ := fun N ↦
    2 * Real.pi * Complex.I * C * Complex.exp (2 * Real.pi * Complex.I / N)
  let E : ℕ → ℕ → ℂ := fun N k ↦
    b N k - C₀ N * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2
  obtain ⟨hC₀, C', hC', hE⟩ := b_decomp_exp_seq θ C hθ
  exact tendstoUniformlyOn_of_shifted_polyQ (fun _ _ ↦ rfl)
    (polyQ_limits_of_exp_seq b 0 C₀
      ⟨1, one_pos, Eventually.of_forall fun _ _ _ ↦ by simp⟩ hC₀ ⟨C', hC', E, hE⟩) hK

/-- **Theorem A**:
under any of the three purely multiplicative perturbation regimes (1)–(3), the composition
`f_N ∘ ⋯ ∘ f_1` with `f_k(z) = exp(2πi θ_k) z / (1 - z)` converges to the identity uniformly on
compact subsets of `ℂ`. -/
theorem thm_A (θ : ℕ → ℕ → ℂ)
    (hθ :
      (∃ C > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
        ‖θ N k - (N : ℂ)⁻¹‖ ≤ C / (N : ℝ) ^ 3) ∨
      (∃ c : ℕ → ℕ → ℂ,
        (∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          θ N k = (N : ℂ)⁻¹ + c N k / (N : ℂ) ^ 2) ∧
        (∃ C > 0, ∀ᶠ N in atTop,
          (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
          (∀ k ∈ Finset.Icc 1 (N - 2), Odd k → ‖c N k + c N (k + 1)‖ ≤ C / N))) ∨
      (∃ C : ℂ, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
        θ N k = (N : ℂ)⁻¹ + C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2))
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) 0
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  rcases hθ with h1 | ⟨c, hθ2, hc2⟩ | ⟨C, h3⟩
  · exact thm_A_1 θ h1 hK
  · exact thm_A_2 θ c hθ2 hc2 hK
  · exact thm_A_3 θ C h3 hK

/-! ### Theorem B: Combined Multiplicative and Additive Perturbations -/

/-- **Theorem B, Case (1)**:
when `θ N k = 1 / N + O(1 / N ^ 3)` and `ε N k = O(1 / N ^ 2)`, the composition `f_N ∘ ⋯ ∘ f_1`
with `f_k(z) = exp(2πi θ_k) z / (1 - z) + ε_k^2` converges to the identity uniformly on compact
subsets of `ℂ`. -/
theorem thm_B_1 (θ ε : ℕ → ℕ → ℂ)
    (hθ : ∃ C > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      ‖θ N k - (N : ℂ)⁻¹‖ ≤ C / (N : ℝ) ^ 3)
    (hε : ∃ Cε > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  rcases hθ with ⟨C, hC, hθ_ev⟩
  let b : ℕ → ℕ → ℂ := fun N k ↦ ρ N k - Complex.exp (2 * Real.pi * Complex.I / N)
  have hb_bd := b_bound_cubic θ hθ_ev
  dsimp only at hb_bd
  have hcondQ : ∃ C' > 0, ∃ c E : ℕ → ℕ → ℂ, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = c N k / (N : ℂ) ^ 3 + E N k ∧ ‖c N k‖ ≤ C' ∧ ‖E N k‖ ≤ C' / (N : ℝ) ^ 4 := by
    refine ⟨4 * Real.pi * C, by positivity, fun N k ↦ (N : ℂ) ^ 3 * b N k, 0, ?_⟩
    filter_upwards [hb_bd] with N ⟨hN1, hbN⟩ k hk
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨by simp only [Pi.zero_apply, add_zero]; field_simp [hNc], ?_,
      by simp only [Pi.zero_apply, norm_zero]; positivity⟩
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc
      (N : ℝ) ^ 3 * ‖b N k‖ ≤ (N : ℝ) ^ 3 * (4 * Real.pi * C / (N : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (hbN k hk) (by positivity)
      _ = 4 * Real.pi * C := by field_simp [hNpos.ne']
  have hcondR : ∃ C' > 0, ∃ c E : ℕ → ℕ → ℂ, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 3 + E N k ∧
      ‖c N k‖ ≤ C' ∧ ‖E N k‖ ≤ C' / (N : ℝ) ^ 4 := by
    refine ⟨2 * C, by positivity,
      fun N k ↦ (N : ℂ) ^ 3 * b N k / (2 * Real.pi * Complex.I), 0, ?_⟩
    filter_upwards [hb_bd] with N ⟨hN1, hbN⟩ k hk
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    refine ⟨by simp only [Pi.zero_apply, add_zero]; field_simp [hNc, h2pi_ne], ?_,
      by simp only [Pi.zero_apply, norm_zero]; positivity⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h2pi := norm_two_pi_I_mul (1 : ℂ)
    rw [mul_one, norm_one, mul_one] at h2pi
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, h2pi]
    calc
      (N : ℝ) ^ 3 * ‖b N k‖ / (2 * Real.pi)
        ≤ (N : ℝ) ^ 3 * (4 * Real.pi * C / (N : ℝ) ^ 3) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbN k hk) (by positivity)) (by positivity)
      _ = 2 * C := by field_simp [hNpos.ne', Real.pi_ne_zero]; ring
  exact tendstoUniformlyOn_of_shifted_polyQR (fun _ _ ↦ rfl)
    (polyQ_limits_of_pert b ε hε (Or.inl hcondQ))
    (polyR_limits_of_pert b ε hε (Or.inl hcondR)) hK

/-- **Theorem B, Case (2)**:
when `θ N k = 1 / N + c N k / N ^ 2` with `c N k` uniformly bounded and
`c N k + c N (k + 1) = O(1 / N)` for odd `k`, and `ε N k = O(1 / N ^ 2)`, the composition
`f_N ∘ ⋯ ∘ f_1` converges to the identity uniformly on compact subsets of `ℂ`. -/
theorem thm_B_2 (θ ε c : ℕ → ℕ → ℂ)
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, θ N k = (N : ℂ)⁻¹ + c N k / (N : ℂ) ^ 2)
    (hc : ∃ C > 0, ∀ᶠ N in atTop,
      (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
      (∀ k ∈ Finset.Icc 1 (N - 2), Odd k → ‖c N k + c N (k + 1)‖ ≤ C / N))
    (hε : ∃ Cε > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  rcases hc with ⟨C, hC, hc_ev⟩
  let b : ℕ → ℕ → ℂ := fun N k ↦ ρ N k - Complex.exp (2 * Real.pi * Complex.I / N)
  let E : ℕ → ℕ → ℂ := fun N k ↦ b N k - 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 2
  obtain ⟨C', hC', hdecomp⟩ := b_decomp_paired θ c hC hθ hc_ev
  have hcondQ : ∃ C' > 0, ∃ c' E' : ℕ → ℕ → ℂ, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = c' N k / (N : ℂ) ^ 2 + E' N k ∧ ‖c' N k‖ ≤ C' ∧ ‖E' N k‖ ≤ C' / (N : ℝ) ^ 3 ∧
      (Odd k → k + 1 ≤ N - 1 → ‖c' N k + c' N (k + 1)‖ ≤ C' / (N : ℝ)) := by
    refine ⟨C', hC', fun N k ↦ 2 * Real.pi * Complex.I * c N k, E, ?_⟩
    filter_upwards [hdecomp] with N hN k hk
    rcases hN k hk with ⟨hb_eq, hc_pi, _, hE_le, hpair_pi, _⟩
    exact ⟨hb_eq, hc_pi, hE_le, hpair_pi⟩
  have hcondR : ∃ C' > 0, ∃ c' E' : ℕ → ℕ → ℂ, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = 2 * Real.pi * Complex.I * c' N k / (N : ℂ) ^ 2 + E' N k ∧
      ‖c' N k‖ ≤ C' ∧ ‖E' N k‖ ≤ C' / (N : ℝ) ^ 3 ∧
      (Odd k → k + 1 ≤ N - 1 → ‖c' N k + c' N (k + 1)‖ ≤ C' / (N : ℝ)) := by
    refine ⟨C', hC', c, E, ?_⟩
    filter_upwards [hdecomp] with N hN k hk
    rcases hN k hk with ⟨hb_eq, _, hc_le, hE_le, _, hpair⟩
    exact ⟨hb_eq, hc_le, hE_le, hpair⟩
  exact tendstoUniformlyOn_of_shifted_polyQR (fun _ _ ↦ rfl)
    (polyQ_limits_of_pert b ε hε (Or.inr (Or.inl hcondQ)))
    (polyR_limits_of_pert b ε hε (Or.inr (Or.inl hcondR))) hK

/-- **Theorem B, Case (3)**:
when `θ N k = 1 / N + C * exp(2πi k / N) / N ^ 2` for a constant `C : ℂ` and
`ε N k = O(1 / N ^ 2)`, the composition `f_N ∘ ⋯ ∘ f_1` converges to the identity uniformly on
compact subsets of `ℂ`. -/
theorem thm_B_3 (θ ε : ℕ → ℕ → ℂ) (C : ℂ)
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      θ N k = (N : ℂ)⁻¹ + C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2)
    (hε : ∃ Cε > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  let b : ℕ → ℕ → ℂ := fun N k ↦ ρ N k - Complex.exp (2 * Real.pi * Complex.I / N)
  let C₀ : ℕ → ℂ := fun N ↦
    2 * Real.pi * Complex.I * C * Complex.exp (2 * Real.pi * Complex.I / N)
  let E : ℕ → ℕ → ℂ := fun N k ↦
    b N k - C₀ N * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2
  obtain ⟨hC₀, C', hC', hE⟩ := b_decomp_exp_seq θ C hθ
  exact tendstoUniformlyOn_of_shifted_polyQR (fun _ _ ↦ rfl)
    (polyQ_limits_of_exp_seq b ε C₀ hε hC₀ ⟨C', hC', E, hE⟩)
    (polyR_limits_of_exp_seq b ε C₀ hε hC₀ ⟨C', hC', E, hE⟩) hK

/-- **Theorem B, Case (4)**:
in the purely additive regime `θ N k = 0` (`ρ = 1`) with `ε N k = π / N + O(1 / N ^ 3)`, the
composition `f_N ∘ ⋯ ∘ f_1` converges to the identity uniformly on compact subsets of `ℂ`. -/
theorem thm_B_4 (θ ε : ℕ → ℕ → ℂ)
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, θ N k = 0)
    (hε : ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      ‖ε N k - Real.pi / N‖ ≤ C / (N : ℝ) ^ 3)
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K :=
  tendstoUniformlyOn_of_addPert_congr (hθ.mono fun _ hN ↦ ⟨hN, fun _ _ ↦ rfl⟩)
    (tendsto_addPertQ_R_of_additive_cubic ε hε) hK

/-- **Theorem B, Case (5)**:
in the purely additive regime `θ N k = 0` (`ρ = 1`) with `ε N k = π / N + c N k / N ^ 2`, `c N k`
uniformly bounded, and `c N k + c N (N - k) = O(1 / N)`, the composition `f_N ∘ ⋯ ∘ f_1`
converges to the identity uniformly on compact subsets of `ℂ`. -/
theorem thm_B_5 (θ ε c : ℕ → ℕ → ℂ)
    (hθ : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, θ N k = 0)
    (hε : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      ε N k = (Real.pi / N : ℂ) + c N k / (N : ℂ) ^ 2)
    (hc : ∃ C ≥ 0, ∀ᶠ N in atTop,
      (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
      (∀ k ∈ Finset.Icc 1 (N - 1), ‖c N k + c N (N - k)‖ ≤ C / N))
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  rcases hc with ⟨C, hC, hc_ev⟩
  let ε' : ℕ → ℕ → ℂ := fun N k ↦ (Real.pi / N : ℂ) + c N k / (N : ℂ) ^ 2
  exact tendstoUniformlyOn_of_addPert_congr (hθ.and hε)
    (tendsto_addPertQ_R_of_additive_paired ε' c (fun _ _ ↦ rfl)
      ⟨C, hC, hc_ev.mono fun N hN ↦ ⟨0, hN.1, fun k hk _ ↦ hN.2 k hk⟩⟩) hK

/-- **Theorem B**:
under any of the five combined multiplicative and additive perturbation regimes (1)–(5), the
composition `f_N ∘ ⋯ ∘ f_1` with `f_k(z) = exp(2πi θ_k) z / (1 - z) + ε_k^2` converges to the
identity uniformly on compact subsets of `ℂ`. -/
theorem thm_B (θ ε : ℕ → ℕ → ℂ)
    (h_cond :
      ((∃ C > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          ‖θ N k - (N : ℂ)⁻¹‖ ≤ C / (N : ℝ) ^ 3) ∧
        (∃ Cε > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)) ∨
      (∃ c : ℕ → ℕ → ℂ,
        (∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          θ N k = (N : ℂ)⁻¹ + c N k / (N : ℂ) ^ 2) ∧
        (∃ C > 0, ∀ᶠ N in atTop,
          (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
          (∀ k ∈ Finset.Icc 1 (N - 2), Odd k → ‖c N k + c N (k + 1)‖ ≤ C / N)) ∧
        (∃ Cε > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)) ∨
      (∃ C : ℂ,
        (∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          θ N k = (N : ℂ)⁻¹ + C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) ∧
        (∃ Cε > 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)) ∨
      ((∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, θ N k = 0) ∧
        (∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          ‖ε N k - Real.pi / N‖ ≤ C / (N : ℝ) ^ 3)) ∨
      (∃ c : ℕ → ℕ → ℂ,
        (∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, θ N k = 0) ∧
        (∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
          ε N k = (Real.pi / N : ℂ) + c N k / (N : ℂ) ^ 2) ∧
        (∃ C ≥ 0, ∀ᶠ N in atTop,
          (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
          (∀ k ∈ Finset.Icc 1 (N - 1), ‖c N k + c N (N - k)‖ ≤ C / N))))
    {K : Set ℂ} (hK : IsCompact K) :
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k); (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K := by
  intro ρ
  rcases h_cond with ⟨hθ, hε⟩ | ⟨c, hθ, hc, hε⟩ | ⟨C, hθ, hε⟩ | ⟨hθ, hε⟩ | ⟨c, hθ, hε, hc⟩
  · exact thm_B_1 θ ε hθ hε hK
  · exact thm_B_2 θ ε c hθ hc hε hK
  · exact thm_B_3 θ ε C hθ hε hK
  · exact thm_B_4 θ ε hθ hε hK
  · exact thm_B_5 θ ε c hθ hε hc hK

/-! ### Non-vacuity sanity witnesses -/

/-- Concrete non-vacuity instantiation of `thm_A_1` on the autonomous rotation `θ N k = 1 / N`. -/
theorem thm_A_1_autonomous_witness {K : Set ℂ} (hK : IsCompact K) :
    let θ : ℕ → ℕ → ℂ := fun N _ ↦ (N : ℂ)⁻¹
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
    (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) 0
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K :=
  thm_A_1 (fun N _ ↦ (N : ℂ)⁻¹) ⟨1, one_pos, Eventually.of_forall fun _ _ _ ↦ by simp⟩ hK

/-- Concrete non-vacuity instantiation of `thm_B_4` on the critical additive sequence
`θ N k = 0` and `ε N k = π / N`. -/
theorem thm_B_4_critical_witness {K : Set ℂ} (hK : IsCompact K) :
    let θ : ℕ → ℕ → ℂ := 0
    let ε : ℕ → ℕ → ℂ := fun N _ ↦ (Real.pi / N : ℂ)
    let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
    (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
    TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
      (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ))) id atTop K :=
  thm_B_4 0 (fun N _ ↦ (Real.pi / N : ℂ)) (Eventually.of_forall fun _ _ _ ↦ rfl)
    ⟨0, le_rfl, Eventually.of_forall fun N _ _ ↦ by simp⟩ hK

end Papers.arxiv_2601_16311

end
