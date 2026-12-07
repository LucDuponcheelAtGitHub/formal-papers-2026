module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain-Sol Sznitman, Klaus Widmayer, "On
   Large Drift Enhancement for the Relaxation Time of Averages", arXiv:2610.12425,
   https://arxiv.org/abs/2610.12425v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Non-Ergodic Liouville Flow on `𝕋³` (Example 2)

Formalizes Example 2 (`(2.2)`, `(2.4)`–`(2.13)`, `(2.15)`–`(2.16)`) of Section 2 of Alain-Sol
Sznitman and Klaus Widmayer, *On Large Drift Enhancement for the Relaxation Time of Averages*
(`arXiv:2610.12425`, 2026):

On the three-dimensional torus `𝕋³ = 𝕋¹ × 𝕋²` with a Liouville irrational number `α > 0`
(`Liouville α`, witnessed concretely by `Real.liouvilleNumber 2`), the `(2πℤ)³`-periodic
incompressible vector field `b(x, y) = (v(y), 1, -α)` generates a flow admitting the
`(2πℤ)³`-periodic continuous non-constant invariant function `F(x, y) = exp(i (x - u(y)))` with
`u ∈ C(𝕋²) \ H¹(𝕋²)`. We also formalize the integrating-factor transport identity
`(2.15)`–`(2.16)` along `y_0 = (1, -α)`, Fourier-mode rigidity `(k₁ - α k₂) \hat{h}_m(k) = 0`,
and the `H¹(𝕋²)` mode-coefficient vanishing (`g_m(y) = c_m e^{-i m u(y)} ∈ H¹(𝕋²) → c_m = 0` for
`m ≠ 0`); the `L²(𝕋³)` Fourier-series expansion `(2.14)` and `L²(𝕋²)` irrational-rotation
ergodicity step reducing `G ∈ H¹(𝕋³), b · ∇ G = 0` (`(2.3)`) to `g_m(y) = c_m e^{-i m u(y)}`
are outside the scope of this formalization.

## Main declarations

- `Papers.arxiv_2610_12425.exists_liouville_approx_seq`: Diophantine approximation sequence
  `(2.4)`–`(2.5)` for any positive Liouville number.
- `Papers.arxiv_2610_12425.liouvillePotentialU`,
  `Papers.arxiv_2610_12425.liouvilleDriftV`: `(2πℤ)²`-periodic functions `u(y)` `(2.6)` and
  `v(y)` `(2.7)`.
- `Papers.arxiv_2610_12425.hasDerivAt_liouvillePotentialU_dir`,
  `Papers.arxiv_2610_12425.hasDerivAt_liouvillePotentialU_dir_at`,
  `Papers.arxiv_2610_12425.contDiff_liouvilleDriftV`: directional derivative of `u` along
  `y_0 = (1, -α)` and `C^∞` smoothness of `v` `(2.10)`.
- `Papers.arxiv_2610_12425.liouvilleVectorField`,
  `Papers.arxiv_2610_12425.contDiff_liouvilleVectorField`, `liouvilleFlow`,
  `liouvilleInvariant`: the smooth incompressible drift `b(x, y)` `(2.11)`, its flow, and its
  `(2πℤ)³`-periodic continuous non-constant invariant `F(x, y)` `(2.13)`.
- `Papers.arxiv_2610_12425.liouvilleFlow_zero`, `Papers.arxiv_2610_12425.liouvilleFlow_add`,
  `Papers.arxiv_2610_12425.hasDerivAt_liouvilleFlow`,
  `Papers.arxiv_2610_12425.liouvilleFlow_eq_of_hasDerivAt`,
  `Papers.arxiv_2610_12425.liouvilleInvariant_eq_const_of_hasDerivAt`: group law, ODE generation
  and uniqueness for `Φ_t` `(2.2)`, `(2.13)`, and invariance of `F` along every ODE trajectory.
- `Papers.arxiv_2610_12425.hasDerivAt_exp_mul_liouvilleMode`,
  `Papers.arxiv_2610_12425.liouville_fourier_mode_vanish`,
  `Papers.arxiv_2610_12425.liouville_mode_coeff_eq_zero_of_H1`: integrating-factor identity,
  Fourier-mode non-resonance, and `H¹(𝕋²)` mode-coefficient vanishing `(2.15)`–`(2.16)`.

## Source correspondence

- Equations `(2.2)` and `(2.4)`–`(2.13)`: `exists_liouville_approx_seq`,
  `continuous_liouvillePotentialU`, `liouvillePotentialU_not_H1`,
  `hasDerivAt_liouvillePotentialU_dir`, `hasDerivAt_liouvillePotentialU_dir_at`,
  `contDiff_liouvilleDriftV`, `contDiff_liouvilleVectorField`,
  `liouvilleVectorField_div_free`, `liouvilleFlow_zero`, `liouvilleFlow_add`,
  `hasDerivAt_liouvilleFlow`, `liouvilleFlow_eq_of_hasDerivAt`,
  `continuous_liouvilleInvariant`, `liouvilleInvariant_not_const`,
  `liouvilleInvariant_flow_invariant`, `liouvilleInvariant_eq_const_of_hasDerivAt`,
  `liouvilleInvariant_periodic`.
- Equations `(2.15)`–`(2.16)`: `hasDerivAt_exp_mul_liouvilleMode`, `liouville_fourier_mode_vanish`,
  `liouville_mode_coeff_eq_zero_of_H1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2610_12425

/-- `liouvilleNumber 2` is a concrete positive Liouville irrational number. -/
lemma liouvilleNumber_two_pos : 0 < liouvilleNumber 2 := by
  have h1 : (1 : ℝ) < 2 := by norm_num
  have hsplit := LiouvilleNumber.partialSum_add_remainder h1 0
  have hrem := LiouvilleNumber.remainder_pos h1 0
  simp only [LiouvilleNumber.partialSum, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero] at hsplit
  linarith

lemma liouville_liouvilleNumber_two : Liouville (liouvilleNumber 2) :=
  liouville_liouvilleNumber (by norm_num : 2 ≤ 2)

private lemma exists_liouville_approx_pair {α : ℝ} (hα_pos : 0 < α) (hα : Liouville α)
    (n M : ℕ) :
    ∃ pq : ℕ × ℕ, 1 ≤ pq.1 ∧ M ≤ pq.2 ∧
      |(pq.1 : ℝ) - α * (pq.2 : ℝ)| ≤ 1 / ((pq.2 : ℝ) ^ (n + 1)) := by
  let B : ℤ := ⌈(α + 1) * (M : ℝ)⌉
  let S_bad : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (2 : ℤ) (M : ℤ)
  let f_dist : ℤ × ℤ → ℝ := fun ab ↦ |α - (ab.1 : ℝ) / (ab.2 : ℝ)|
  have hf_pos : ∀ ab ∈ S_bad, 0 < f_dist ab := by
    intro ab hab
    have hb2 : (2 : ℤ) ≤ ab.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hab).2).1
    have hb0 : (ab.2 : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (ab.2 : ℝ) := by exact_mod_cast hb2
      linarith
    have hne : α ≠ (ab.1 : ℝ) / (ab.2 : ℝ) := by
      intro heq
      exact hα.irrational ⟨(ab.1 : ℚ) / (ab.2 : ℚ), by push_cast; exact heq.symm⟩
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ_bad : ℝ := if hne : S_bad.Nonempty then S_bad.inf' hne f_dist else 1
  have hδ_bad_pos : 0 < δ_bad := by
    dsimp [δ_bad]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr hf_pos
    · exact zero_lt_one
  let δ : ℝ := min δ_bad (min α 1)
  have hδ_pos : 0 < δ := lt_min hδ_bad_pos (lt_min hα_pos zero_lt_one)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let m : ℕ := max m₀ (n + 3)
  obtain ⟨a, b, hb1, _hne, hab⟩ := hα m
  have hb_pos : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr (zero_lt_one.trans hb1)
  have hb2_R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ b by omega)
  have hpow2 : 1 / (b : ℝ) ^ m < δ := by
    have h1 : (2 : ℝ) ^ m ≤ (b : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hb2_R m
    have h2 : 1 / (b : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ m :=
      one_div_le_one_div_of_le (by positivity) h1
    have h3 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left m₀ (n + 3))
    rw [one_div_pow] at h3
    linarith
  have hab_lt_δ : |α - (a : ℝ) / (b : ℝ)| < δ := hab.trans hpow2
  have ha_pos : 0 < a := by
    by_contra ha_le
    push Not at ha_le
    have ha_nonpos : (a : ℝ) ≤ 0 := Int.cast_nonpos.mpr ha_le
    have hdiv_nonpos : (a : ℝ) / (b : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg ha_nonpos hb_pos.le
    have hdist_ge : α ≤ |α - (a : ℝ) / (b : ℝ)| := by
      rw [abs_of_pos (by linarith)]
      linarith
    have hδ_le_α : δ ≤ α := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hb_gt : (M : ℤ) < b := by
    by_contra hb_le
    push Not at hb_le
    have ha_lt_B : a ≤ B := by
      have h1 : (a : ℝ) / (b : ℝ) < α + 1 := by
        have := (abs_lt.mp hab_lt_δ).1
        have : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have h2 : (a : ℝ) < (α + 1) * (b : ℝ) := (div_lt_iff₀ hb_pos).mp h1
      have hb_le_R : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hb_le
      have h3 : (a : ℝ) ≤ (α + 1) * (M : ℝ) := by nlinarith
      exact Int.cast_le.mp (h3.trans (Int.le_ceil _))
    have ha_ge_negB : -B ≤ a := by
      have ha_nonneg_Z : (0 : ℤ) ≤ a := ha_pos.le
      have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) :=
        (mul_nonneg (by linarith) (Nat.cast_nonneg M)).trans (Int.le_ceil _)
      have : (0 : ℤ) ≤ B := by exact_mod_cast hB_nonneg
      omega
    have hmem : (a, b) ∈ S_bad :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_ge_negB, ha_lt_B⟩,
        Finset.mem_Icc.mpr ⟨hb1, hb_le⟩⟩
    have hle_inf : δ ≤ f_dist (a, b) :=
      (min_le_left _ _).trans (by
        dsimp [δ_bad]
        split_ifs with hne
        · exact Finset.inf'_le f_dist hmem
        · exact absurd ⟨(a, b), hmem⟩ hne)
    linarith
  let p₀ : ℕ := a.toNat
  let q₀ : ℕ := b.toNat
  have hp₀_eq : (p₀ : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have hq₀_eq : (q₀ : ℤ) = b := Int.toNat_of_nonneg (zero_lt_one.trans hb1).le
  have hp₀_R : (p₀ : ℝ) = (a : ℝ) := by exact_mod_cast hp₀_eq
  have hq₀_R : (q₀ : ℝ) = (b : ℝ) := by exact_mod_cast hq₀_eq
  have hq₀_ge_M : M ≤ q₀ := by
    have : ((M : ℕ) : ℤ) < (q₀ : ℤ) := by omega
    exact (Int.ofNat_lt.mp this).le
  have hp₀_ge1 : 1 ≤ p₀ := by
    have : (1 : ℤ) ≤ (p₀ : ℤ) := by omega
    exact Int.ofNat_le.mp this
  refine ⟨(p₀, q₀), hp₀_ge1, hq₀_ge_M, ?_⟩
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by
    rw [hq₀_R]; exact hb_pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by
    rw [hq₀_R]; linarith
  have h1 : |(p₀ : ℝ) - α * (q₀ : ℝ)| = (q₀ : ℝ) * |α - (p₀ : ℝ) / (q₀ : ℝ)| := by
    calc |(p₀ : ℝ) - α * (q₀ : ℝ)|
        = |(q₀ : ℝ) * (α - (p₀ : ℝ) / (q₀ : ℝ))| := by
            rw [mul_sub, mul_div_cancel₀ _ hq₀_pos.ne', abs_sub_comm, mul_comm α]
      _ = |(q₀ : ℝ)| * |α - (p₀ : ℝ) / (q₀ : ℝ)| := abs_mul _ _
      _ = (q₀ : ℝ) * |α - (p₀ : ℝ) / (q₀ : ℝ)| := by rw [abs_of_pos hq₀_pos]
  have h2 : |α - (p₀ : ℝ) / (q₀ : ℝ)| ≤ 1 / (q₀ : ℝ) ^ (n + 2) := by
    rw [hp₀_R, hq₀_R]
    refine hab.le.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
    exact pow_le_pow_right₀ hb_ge1 (Nat.le_trans (by omega) (le_max_right m₀ (n + 3)))
  calc |(p₀ : ℝ) - α * (q₀ : ℝ)|
      ≤ (q₀ : ℝ) * (1 / (q₀ : ℝ) ^ (n + 2)) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left h2 hq₀_pos.le
    _ = 1 / (q₀ : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        field_simp [hq₀_pos.ne']

/-- **Example 2 (`(2.4)`–`(2.5)`)**: Any positive Liouville number `α > 0` admits sequences of
positive integers `(p_n, q_n)` (`n ≥ 1`) with `q_n ≥ n²` (hence `|k_n| ≥ n²`), strictly
increasing `q_n < q_{n+1}`, and `|p_n - α q_n| ≤ q_n^{-(n + 1)}`, so
`p_n - α q_n = o(|k_n|^{-M})` for every `M ≥ 1`. -/
theorem exists_liouville_approx_seq {α : ℝ} (hα_pos : 0 < α) (hα : Liouville α) :
    ∃ p q : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n →
      1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1))) ∧
      (∀ n : ℕ, 1 ≤ n → q n < q (n + 1)) := by
  let pq : ℕ → ℕ × ℕ := Nat.rec (1, 1) fun k prev ↦
    Classical.choose (exists_liouville_approx_pair hα_pos hα (k + 1)
      (max ((k + 1) ^ 2) (prev.2 + 1)))
  have hstep : ∀ k : ℕ,
      1 ≤ (pq (k + 1)).1 ∧ max ((k + 1) ^ 2) ((pq k).2 + 1) ≤ (pq (k + 1)).2 ∧
        |((pq (k + 1)).1 : ℝ) - α * ((pq (k + 1)).2 : ℝ)| ≤
          1 / (((pq (k + 1)).2 : ℝ) ^ (k + 2)) := fun k ↦
    Classical.choose_spec (exists_liouville_approx_pair hα_pos hα (k + 1)
      (max ((k + 1) ^ 2) ((pq k).2 + 1)))
  refine ⟨fun n ↦ (pq n).1, fun n ↦ (pq n).2, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨hp1, hq_max, hdiff⟩ := hstep k
    exact ⟨hp1, (le_max_left _ _).trans hq_max, hdiff⟩
  · intro n _hn
    exact Nat.lt_of_succ_le ((le_max_right _ _).trans (hstep n).2.1)

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 2)) := by
  have h1 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ))
  refine (h1.comp_injective Nat.succ_injective).congr fun n ↦ ?_
  simp [one_div]

/-- Squared Euclidean norm `|k_n|² = p_n² + q_n²` of the `n`-th Liouville mode. -/
def liouvilleModeNormSq (p q : ℕ → ℕ) (n : ℕ) : ℝ :=
  (p n : ℝ) ^ 2 + (q n : ℝ) ^ 2

lemma liouvilleModeNorm_ge {p q : ℕ → ℕ} {n : ℕ} (hq : n ^ 2 ≤ q n) :
    (n : ℝ) ^ 2 ≤ Real.sqrt (liouvilleModeNormSq p q n) := by
  have h1 : (n : ℝ) ^ 2 ≤ (q n : ℝ) := by exact_mod_cast hq
  rw [← Real.sqrt_sq (sq_nonneg (n : ℝ))]
  refine Real.sqrt_le_sqrt ?_
  dsimp [liouvilleModeNormSq]
  nlinarith [sq_nonneg (p n : ℝ)]

/-- **Example 2 (`(2.6)`)**: Continuous potential `u(y) = ∑_{n ≥ 1} n^{-2} cos(k_n · y)` on `ℝ²`
(periodic with respect to `(2πℤ)²`). -/
def liouvillePotentialU (p q : ℕ → ℕ) (y : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, (1 / ((n + 1 : ℝ) ^ 2)) *
    Real.cos ((p (n + 1) : ℝ) * y.1 + (q (n + 1) : ℝ) * y.2)

/-- **Example 2 (`(2.7)`)**: Smooth shear profile
`v(y) = - ∑_{n ≥ 1} n^{-2} (p_n - α q_n) sin(k_n · y)` on `ℝ²`. -/
def liouvilleDriftV (α : ℝ) (p q : ℕ → ℕ) (y : ℝ × ℝ) : ℝ :=
  - ∑' n : ℕ, (1 / ((n + 1 : ℝ) ^ 2)) * ((p (n + 1) : ℝ) - α * (q (n + 1) : ℝ)) *
    Real.sin ((p (n + 1) : ℝ) * y.1 + (q (n + 1) : ℝ) * y.2)

/-- **Example 2 (`(2.8)`, part 1)**: `u` is continuous on `ℝ²` (and hence on `𝕋²`). -/
theorem continuous_liouvillePotentialU (p q : ℕ → ℕ) :
    Continuous (liouvillePotentialU p q) := by
  refine continuous_tsum (fun n ↦ ?_) summable_one_div_nat_add_one_sq (fun n y ↦ ?_)
  · fun_prop
  · rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- **Example 2 (`(2.8)`, part 2)**: The `H¹` Sobolev energy `∑_{n ≥ 1} |k_n|² (n^{-2})²` of `u`
diverges, so `u ∉ H¹(𝕋²)`. -/
theorem liouvillePotentialU_not_H1 {p q : ℕ → ℕ}
    (hq : ∀ n : ℕ, 1 ≤ n → n ^ 2 ≤ q n) :
    ¬ Summable (fun n : ℕ ↦ liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2) := by
  intro hsum
  have hge1 : ∀ n : ℕ, 1 ≤ liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 := by
    intro n
    have hq_ge : ((n + 1 : ℝ) ^ 2) ≤ (q (n + 1) : ℝ) := by
      exact_mod_cast hq (n + 1) (Nat.succ_pos n)
    have hnorm : ((n + 1 : ℝ) ^ 2) ^ 2 ≤ liouvilleModeNormSq p q (n + 1) := by
      dsimp [liouvilleModeNormSq]
      nlinarith [sq_nonneg (p (n + 1) : ℝ)]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
    calc (1 : ℝ) = ((n + 1 : ℝ) ^ 2) ^ 2 * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 := by
          field_simp [hpos.ne']
      _ ≤ liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
  have htend := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((zero_le_one).trans (hge1 N))] at h1
  linarith [hge1 N]

/-- **Example 2 (`(2.9)`–`(2.10)`)**: `v(y)` is the directional derivative of `u(y)` in the
direction `y_0 = (1, -α)`. -/
theorem hasDerivAt_liouvillePotentialU_dir {α : ℝ} {p q : ℕ → ℕ}
    (happrox : ∀ n : ℕ, 1 ≤ n → 1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1)))
    (y : ℝ × ℝ) :
    HasDerivAt (fun t ↦ liouvillePotentialU p q (y.1 + t, y.2 - α * t))
      (liouvilleDriftV α p q y) 0 := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (1 / ((n + 1 : ℝ) ^ 2)) *
      Real.cos ((p (n + 1) : ℝ) * (y.1 + t) + (q (n + 1) : ℝ) * (y.2 - α * t))
  let F' : ℕ → ℝ → ℝ := fun n t ↦
    -((1 / ((n + 1 : ℝ) ^ 2)) * ((p (n + 1) : ℝ) - α * (q (n + 1) : ℝ)) *
      Real.sin ((p (n + 1) : ℝ) * (y.1 + t) + (q (n + 1) : ℝ) * (y.2 - α * t)))
  have hderiv : ∀ n : ℕ, ∀ t : ℝ, HasDerivAt (F n) (F' n t) t := by
    intro n t
    have hlin : HasDerivAt
        (fun s ↦ (p (n + 1) : ℝ) * (y.1 + s) + (q (n + 1) : ℝ) * (y.2 - α * s))
        ((p (n + 1) : ℝ) - α * (q (n + 1) : ℝ)) t := by
      have h1 : HasDerivAt (fun s ↦ (p (n + 1) : ℝ) * (y.1 + s)) (p (n + 1) : ℝ) t := by
        simpa using ((hasDerivAt_id t).const_add y.1).const_mul (p (n + 1) : ℝ)
      have h2 : HasDerivAt (fun s ↦ (q (n + 1) : ℝ) * (y.2 - α * s))
          (-((q (n + 1) : ℝ) * α)) t := by
        have ha : HasDerivAt (fun s ↦ y.2 - α * s) (-α) t := by
          simpa using ((hasDerivAt_id t).const_mul α).const_sub y.2
        simpa using ha.const_mul (q (n + 1) : ℝ)
      convert h1.add h2 using 1
      ring
    have hcos := (Real.hasDerivAt_cos _).comp t hlin
    exact (hcos.const_mul (1 / ((n + 1 : ℝ) ^ 2))).congr_deriv (by dsimp [F']; ring)
  have hbound : ∀ n : ℕ, ∀ t : ℝ, ‖F' n t‖ ≤ 1 / ((n + 1 : ℝ) ^ 2) := by
    intro n t
    obtain ⟨_, hq_ge, hdiff_le⟩ := happrox (n + 1) (Nat.succ_pos n)
    have hq_ge1 : (1 : ℝ) ≤ (q (n + 1) : ℝ) := by
      have h1 : 1 ≤ (n + 1) ^ 2 := by have : 1 ≤ n + 1 := Nat.succ_pos n; nlinarith
      have : 1 ≤ q (n + 1) := h1.trans hq_ge
      exact_mod_cast this
    have hdiff_le1 : |(p (n + 1) : ℝ) - α * (q (n + 1) : ℝ)| ≤ 1 := by
      refine hdiff_le.trans ?_
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ hq_ge1
    dsimp [F']
    rw [abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℝ) ^ 2))]
    calc (1 / ((n + 1 : ℝ) ^ 2)) * |(p (n + 1) : ℝ) - α * (q (n + 1) : ℝ)| * |Real.sin _|
        ≤ (1 / ((n + 1 : ℝ) ^ 2)) * 1 * 1 := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = 1 / ((n + 1 : ℝ) ^ 2) := by ring
  have hsum0 : Summable (fun n ↦ F n 0) := by
    refine Summable.of_norm_bounded summable_one_div_nat_add_one_sq fun n ↦ ?_
    dsimp [F]
    rw [abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℝ) ^ 2))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have htsum := hasDerivAt_tsum summable_one_div_nat_add_one_sq hderiv hbound hsum0 0
  have hF'_eq : (∑' n : ℕ, F' n 0) = liouvilleDriftV α p q y := by
    dsimp [F', liouvilleDriftV]
    rw [tsum_neg]
    simp
  rw [hF'_eq] at htsum
  exact htsum

/-- **Example 2 (`(2.9)`–`(2.10)`)**: `v` is the directional derivative of `u` along the
line `s ↦ y + s y_0` at every `t : ℝ`. -/
theorem hasDerivAt_liouvillePotentialU_dir_at {α : ℝ} {p q : ℕ → ℕ}
    (happrox : ∀ n : ℕ, 1 ≤ n → 1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1)))
    (y : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ liouvillePotentialU p q (y.1 + s, y.2 - α * s))
      (liouvilleDriftV α p q (y.1 + t, y.2 - α * t)) t := by
  have h0 := hasDerivAt_liouvillePotentialU_dir happrox (y.1 + t, y.2 - α * t)
  let g : ℝ → ℝ := fun s ↦ s - t
  have hg : HasDerivAt g 1 t := by simpa [g] using (hasDerivAt_id t).sub_const t
  have h0' : HasDerivAt (fun s ↦ liouvillePotentialU p q (y.1 + t + s, y.2 - α * t - α * s))
      (liouvilleDriftV α p q (y.1 + t, y.2 - α * t)) (g t) := by
    simpa [g, sub_self] using h0
  have hshift := h0'.comp t hg
  have hfun : (fun s ↦ liouvillePotentialU p q (y.1 + t + (s - t), y.2 - α * t - α * (s - t))) =
      fun s ↦ liouvillePotentialU p q (y.1 + s, y.2 - α * s) := by
    ext s
    congr 2 <;> ring
  rw [← hfun]
  simpa [Function.comp_def, g] using hshift

/-- **Example 2 (`(2.10)`, smoothness of `v`)**: Under the Diophantine approximation bound
`(2.4)`–`(2.5)`, `v` is `C^∞` on `ℝ²` (and hence on `𝕋²`). -/
theorem contDiff_liouvilleDriftV {α : ℝ} {p q : ℕ → ℕ}
    (happrox : ∀ n : ℕ, 1 ≤ n → 1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1))) :
    ContDiff ℝ (⊤ : ℕ∞) (liouvilleDriftV α p q) := by
  let term : ℕ → ℝ × ℝ → ℝ := fun n y ↦
    (1 / ((n + 1 : ℝ) ^ 2)) * ((p (n + 1) : ℝ) - α * (q (n + 1) : ℝ)) *
      Real.sin ((p (n + 1) : ℝ) * y.1 + (q (n + 1) : ℝ) * y.2)
  change ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ -∑' n : ℕ, term n y)
  refine ContDiff.neg (contDiff_tsum_of_eventually (f := term) (N := (⊤ : ℕ∞))
    (v := fun k n ↦ (|α| + 2) ^ k / ((n + 1 : ℝ) ^ 2)) ?_ ?_ ?_)
  · intro n
    dsimp [term]
    fun_prop
  · intro k _
    refine (summable_one_div_nat_add_one_sq.mul_left ((|α| + 2) ^ k)).congr fun n ↦ ?_
    ring
  · intro k _
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨k, fun n hn y ↦ ?_⟩
    let c : ℝ := (1 / ((n + 1 : ℝ) ^ 2)) * ((p (n + 1) : ℝ) - α * (q (n + 1) : ℝ))
    let L : (ℝ × ℝ) →L[ℝ] ℝ :=
      (p (n + 1) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q (n + 1) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hcomp : term n = (fun t ↦ c * Real.sin t) ∘ L := by
      ext z
      simp [term, c, L]
    have hf_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ c * Real.sin t) := by fun_prop
    have hle1 : ‖iteratedFDeriv ℝ k (term n) y‖ ≤
        ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ c * Real.sin t) (L y)‖ * ‖L‖ ^ k := by
      rw [hcomp]
      exact L.norm_iteratedFDeriv_comp_right_le hf_smooth y le_top
    have hderiv_bound : ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ c * Real.sin t) (L y)‖ ≤ |c| := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_const_mul_field, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_iteratedDeriv_sin_le_one k (L y))
    obtain ⟨_, hq_ge, hdiff_le⟩ := happrox (n + 1) (Nat.succ_pos n)
    have hq_ge1 : (1 : ℝ) ≤ (q (n + 1) : ℝ) := by
      have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
      exact_mod_cast this.trans hq_ge
    have hq_pos : (0 : ℝ) < (q (n + 1) : ℝ) := by linarith
    have hc_le : |c| ≤ (1 / ((n + 1 : ℝ) ^ 2)) * (1 / ((q (n + 1) : ℝ) ^ (n + 2))) := by
      dsimp [c]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℝ) ^ 2))]
      exact mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    have hdiff_le1 : |(p (n + 1) : ℝ) - α * (q (n + 1) : ℝ)| ≤ 1 := by
      refine hdiff_le.trans ?_
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ hq_ge1
    have hp_le : |(p (n + 1) : ℝ)| ≤ (|α| + 1) * (q (n + 1) : ℝ) := by
      have htri : |(p (n + 1) : ℝ)| ≤
          |(p (n + 1) : ℝ) - α * (q (n + 1) : ℝ)| + |α * (q (n + 1) : ℝ)| := by
        simpa [sub_add_cancel] using abs_add_le ((p (n + 1) : ℝ) - α * (q (n + 1) : ℝ))
          (α * (q (n + 1) : ℝ))
      rw [abs_mul, abs_of_pos hq_pos] at htri
      linarith [hq_ge1]
    have hL_le : ‖L‖ ≤ (|α| + 2) * (q (n + 1) : ℝ) := by
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [Prod.norm_def]
      have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [Prod.norm_def]
      calc ‖L‖ ≤ ‖(p (n + 1) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖(q (n + 1) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
        _ = |(p (n + 1) : ℝ)| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            |(q (n + 1) : ℝ)| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ |(p (n + 1) : ℝ)| * 1 + (q (n + 1) : ℝ) * 1 := by
              rw [abs_of_pos hq_pos]
              gcongr
        _ ≤ (|α| + 1) * (q (n + 1) : ℝ) + (q (n + 1) : ℝ) := by linarith
        _ = (|α| + 2) * (q (n + 1) : ℝ) := by ring
    have hq_pow : (q (n + 1) : ℝ) ^ k ≤ (q (n + 1) : ℝ) ^ (n + 2) :=
      pow_le_pow_right₀ hq_ge1 (by omega)
    have hLk : ‖L‖ ^ k ≤ (|α| + 2) ^ k * (q (n + 1) : ℝ) ^ (n + 2) := by
      calc ‖L‖ ^ k ≤ ((|α| + 2) * (q (n + 1) : ℝ)) ^ k :=
            pow_le_pow_left₀ (norm_nonneg L) hL_le k
        _ = (|α| + 2) ^ k * (q (n + 1) : ℝ) ^ k := mul_pow _ _ _
        _ ≤ (|α| + 2) ^ k * (q (n + 1) : ℝ) ^ (n + 2) := by gcongr
    calc ‖iteratedFDeriv ℝ k (term n) y‖
        ≤ ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ c * Real.sin t) (L y)‖ * ‖L‖ ^ k := hle1
      _ ≤ |c| * ‖L‖ ^ k := mul_le_mul_of_nonneg_right hderiv_bound (by positivity)
      _ ≤ ((1 / ((n + 1 : ℝ) ^ 2)) * (1 / ((q (n + 1) : ℝ) ^ (n + 2)))) *
            ((|α| + 2) ^ k * (q (n + 1) : ℝ) ^ (n + 2)) := by
            gcongr
      _ = (|α| + 2) ^ k / ((n + 1 : ℝ) ^ 2) := by
            have hq_pow_ne : (q (n + 1) : ℝ) ^ (n + 2) ≠ 0 := by positivity
            field_simp [hq_pow_ne]

/-- **Example 2 (`(2.11)`)**: The smooth vector field `b(x, y) = (v(y), 1, -α)` on `𝕋³`. -/
def liouvilleVectorField (α : ℝ) (p q : ℕ → ℕ) (xy : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (liouvilleDriftV α p q xy.2, 1, -α)

/-- **Example 2 (`(2.11)`, smoothness of `b`)**: Under the Diophantine approximation bound
`(2.4)`–`(2.5)`, the vector field `b(x, y) = (v(y), 1, -α)` is `C^∞` on `ℝ³` (and hence on
`𝕋³`). -/
theorem contDiff_liouvilleVectorField {α : ℝ} {p q : ℕ → ℕ}
    (happrox : ∀ n : ℕ, 1 ≤ n → 1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1))) :
    ContDiff ℝ (⊤ : ℕ∞) (liouvilleVectorField α p q) := by
  have hv : ContDiff ℝ (⊤ : ℕ∞) (liouvilleDriftV α p q) := contDiff_liouvilleDriftV happrox
  change ContDiff ℝ (⊤ : ℕ∞) (fun xy : ℝ × ℝ × ℝ ↦ (liouvilleDriftV α p q xy.2, (1 : ℝ), -α))
  exact (hv.comp contDiff_snd).prodMk (contDiff_const.prodMk contDiff_const)

/-- **Example 2 (`(2.12)`)**: `b(x, y) = (v(y), 1, -α)` is divergence-free (`div b = 0`), since
`b_1` depends only on `y` and `b_2, b_3` are constant. -/
theorem liouvilleVectorField_div_free (α : ℝ) (p q : ℕ → ℕ) (xy : ℝ × ℝ × ℝ) :
    deriv (fun x ↦ (liouvilleVectorField α p q (x, xy.2)).1) xy.1 +
    deriv (fun y₁ ↦ (liouvilleVectorField α p q (xy.1, y₁, xy.2.2)).2.1) xy.2.1 +
    deriv (fun y₂ ↦ (liouvilleVectorField α p q (xy.1, xy.2.1, y₂)).2.2) xy.2.2 = 0 := by
  simp [liouvilleVectorField]

/-- Explicit flow `Φ_t(x, y) = (x + u(y + t y_0) - u(y), y + t y_0)` generated by `b`. -/
def liouvilleFlow (α : ℝ) (p q : ℕ → ℕ) (t : ℝ) (xy : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (xy.1 + liouvillePotentialU p q (xy.2.1 + t, xy.2.2 - α * t) - liouvillePotentialU p q xy.2,
    xy.2.1 + t, xy.2.2 - α * t)

/-- Identity at `t = 0` for the flow `Φ_t`. -/
theorem liouvilleFlow_zero (α : ℝ) (p q : ℕ → ℕ) (xy : ℝ × ℝ × ℝ) :
    liouvilleFlow α p q 0 xy = xy := by
  simp [liouvilleFlow]

/-- Group law `Φ_s ∘ Φ_t = Φ_{t + s}` for the flow `Φ_t`. -/
theorem liouvilleFlow_add (α : ℝ) (p q : ℕ → ℕ) (s t : ℝ) (xy : ℝ × ℝ × ℝ) :
    liouvilleFlow α p q s (liouvilleFlow α p q t xy) = liouvilleFlow α p q (t + s) xy := by
  dsimp [liouvilleFlow]
  ext <;> ring_nf

/-- **Example 2 (`(2.2)`, `(2.13)`)**: `t ↦ Φ_t(x, y)` solves the ODE `d/dt Φ_t = b(Φ_t)`. -/
theorem hasDerivAt_liouvilleFlow {α : ℝ} {p q : ℕ → ℕ}
    (happrox : ∀ n : ℕ, 1 ≤ n → 1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1)))
    (xy : ℝ × ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ liouvilleFlow α p q s xy)
      (liouvilleVectorField α p q (liouvilleFlow α p q t xy)) t := by
  have h1 : HasDerivAt
      (fun s ↦ xy.1 + liouvillePotentialU p q (xy.2.1 + s, xy.2.2 - α * s) -
        liouvillePotentialU p q xy.2)
      (liouvilleDriftV α p q (xy.2.1 + t, xy.2.2 - α * t)) t :=
    ((hasDerivAt_liouvillePotentialU_dir_at happrox xy.2 t).const_add xy.1).sub_const _
  have h2 : HasDerivAt (fun s ↦ xy.2.1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add xy.2.1
  have h3 : HasDerivAt (fun s ↦ xy.2.2 - α * s) (-α) t := by
    simpa using ((hasDerivAt_id t).const_mul α).const_sub xy.2.2
  exact h1.prodMk (h2.prodMk h3)

private lemma eq_of_hasDerivAt_eq {f g f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (f' s) s)
    (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  have hd : ∀ s, HasDerivAt (f - g) 0 s := fun s ↦ by
    simpa [sub_self] using (hf s).sub (hg s)
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  simp only [Pi.sub_apply] at hconst
  linarith

/-- **Example 2 (`(2.2)`, `(2.13)`)**: Uniqueness of ODE trajectories for `b(x, y)`: every
solution `γ` of `γ' = b(γ)` with `γ 0 = xy` coincides with `liouvilleFlow α p q · xy`. -/
theorem liouvilleFlow_eq_of_hasDerivAt {α : ℝ} {p q : ℕ → ℕ}
    (happrox : ∀ n : ℕ, 1 ≤ n → 1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1)))
    {xy : ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ0 : γ 0 = xy)
    (hγ : ∀ t : ℝ, HasDerivAt γ (liouvilleVectorField α p q (γ t)) t) (t : ℝ) :
    γ t = liouvilleFlow α p q t xy := by
  have hflow := hasDerivAt_liouvilleFlow happrox xy
  let hfst_L := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let hsnd_L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let h21_L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp hsnd_L
  let h22_L := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp hsnd_L
  have hy1 : ∀ s, (γ s).2.1 = xy.2.1 + s := fun s ↦
    eq_of_hasDerivAt_eq (f' := fun _ ↦ (1 : ℝ))
      (fun r ↦ h21_L.hasFDerivAt.comp_hasDerivAt r (hγ r))
      (fun r ↦ h21_L.hasFDerivAt.comp_hasDerivAt r (hflow r))
      (by simp [h21_L, hsnd_L, hγ0, liouvilleFlow]) s
  have hy2 : ∀ s, (γ s).2.2 = xy.2.2 - α * s := fun s ↦
    eq_of_hasDerivAt_eq (f' := fun _ ↦ -α)
      (fun r ↦ h22_L.hasFDerivAt.comp_hasDerivAt r (hγ r))
      (fun r ↦ h22_L.hasFDerivAt.comp_hasDerivAt r (hflow r))
      (by simp [h22_L, hsnd_L, hγ0, liouvilleFlow]) s
  have hy_eq : ∀ s, (γ s).2 = (xy.2.1 + s, xy.2.2 - α * s) := fun s ↦
    Prod.ext (hy1 s) (hy2 s)
  have hx : (γ t).1 = (liouvilleFlow α p q t xy).1 :=
    eq_of_hasDerivAt_eq (f' := fun r ↦ liouvilleDriftV α p q (xy.2.1 + r, xy.2.2 - α * r))
      (fun r ↦ by
        have hr := hfst_L.hasFDerivAt.comp_hasDerivAt r (hγ r)
        simpa [hfst_L, liouvilleVectorField, hy_eq r] using hr)
      (fun r ↦ by
        have hr := hfst_L.hasFDerivAt.comp_hasDerivAt r (hflow r)
        simpa [hfst_L, liouvilleVectorField, liouvilleFlow] using hr)
      (by simp [hγ0]) t
  exact Prod.ext hx (Prod.ext (hy1 t) (by simpa [liouvilleFlow] using hy2 t))

/-- **Example 2 (`(2.13)`)**: The continuous function `F(x, y) = exp(i (x - u(y)))` on `𝕋³`. -/
def liouvilleInvariant (p q : ℕ → ℕ) (xy : ℝ × ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((xy.1 - liouvillePotentialU p q xy.2 : ℝ) : ℂ))

theorem continuous_liouvilleInvariant (p q : ℕ → ℕ) :
    Continuous (liouvilleInvariant p q) := by
  unfold liouvilleInvariant
  have hu := continuous_liouvillePotentialU p q
  fun_prop

theorem liouvilleInvariant_not_const (p q : ℕ → ℕ) :
    liouvilleInvariant p q (0, 0, 0) ≠ liouvilleInvariant p q (Real.pi, 0, 0) := by
  simp only [liouvilleInvariant, zero_sub]
  intro h
  have hmul := congr_arg
    (fun z ↦ z * Complex.exp (Complex.I * (liouvillePotentialU p q (0, 0) : ℂ))) h
  simp only [← Complex.exp_add, ← mul_add, Complex.ofReal_sub, Complex.ofReal_neg,
    neg_add_cancel, sub_add_cancel, mul_zero, Complex.exp_zero] at hmul
  rw [mul_comm Complex.I, Complex.exp_pi_mul_I] at hmul
  norm_num at hmul

/-- **Example 2 (`(2.2)` and `(2.13)`)**: `F(x, y) = exp(i (x - u(y)))` is preserved along every
trajectory of the flow generated by `b(x, y)`. -/
theorem liouvilleInvariant_flow_invariant (α : ℝ) (p q : ℕ → ℕ) (t : ℝ) (xy : ℝ × ℝ × ℝ) :
    liouvilleInvariant p q (liouvilleFlow α p q t xy) = liouvilleInvariant p q xy := by
  dsimp [liouvilleInvariant, liouvilleFlow]
  congr 2
  push_cast
  ring

/-- **Example 2 (`(2.2)` and `(2.13)`)**: `F(x, y) = exp(i (x - u(y)))` is constant along every
trajectory solving the ODE `γ'(t) = b(γ(t))`. -/
theorem liouvilleInvariant_eq_const_of_hasDerivAt {α : ℝ} {p q : ℕ → ℕ}
    (happrox : ∀ n : ℕ, 1 ≤ n → 1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1)))
    {xy : ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ0 : γ 0 = xy)
    (hγ : ∀ t : ℝ, HasDerivAt γ (liouvilleVectorField α p q (γ t)) t) (t : ℝ) :
    liouvilleInvariant p q (γ t) = liouvilleInvariant p q xy := by
  rw [liouvilleFlow_eq_of_hasDerivAt happrox hγ0 hγ t, liouvilleInvariant_flow_invariant]

/-- Periodicity of `u(y)` with respect to `(2πℤ)²`, so `u` descends to `𝕋²`. -/
theorem liouvillePotentialU_periodic (p q : ℕ → ℕ) (y : ℝ × ℝ) (m₁ m₂ : ℤ) :
    liouvillePotentialU p q (y.1 + 2 * Real.pi * m₁, y.2 + 2 * Real.pi * m₂) =
      liouvillePotentialU p q y := by
  dsimp [liouvillePotentialU]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have harg : (p (n + 1) : ℝ) * (y.1 + 2 * Real.pi * m₁) +
      (q (n + 1) : ℝ) * (y.2 + 2 * Real.pi * m₂) =
      ((p (n + 1) : ℝ) * y.1 + (q (n + 1) : ℝ) * y.2) +
        (((p (n + 1) : ℤ) * m₁ + (q (n + 1) : ℤ) * m₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- Periodicity of `v(y)` with respect to `(2πℤ)²`, so `v` descends to `𝕋²`. -/
theorem liouvilleDriftV_periodic (α : ℝ) (p q : ℕ → ℕ) (y : ℝ × ℝ) (m₁ m₂ : ℤ) :
    liouvilleDriftV α p q (y.1 + 2 * Real.pi * m₁, y.2 + 2 * Real.pi * m₂) =
      liouvilleDriftV α p q y := by
  dsimp [liouvilleDriftV]
  congr 1
  refine tsum_congr fun n ↦ ?_
  congr 1
  have harg : (p (n + 1) : ℝ) * (y.1 + 2 * Real.pi * m₁) +
      (q (n + 1) : ℝ) * (y.2 + 2 * Real.pi * m₂) =
      ((p (n + 1) : ℝ) * y.1 + (q (n + 1) : ℝ) * y.2) +
        (((p (n + 1) : ℤ) * m₁ + (q (n + 1) : ℤ) * m₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Periodicity of `F(x, y) = exp(i (x - u(y)))` with respect to `(2πℤ)³`, so `F` descends
to `𝕋³`. -/
theorem liouvilleInvariant_periodic (p q : ℕ → ℕ) (xy : ℝ × ℝ × ℝ) (m₀ m₁ m₂ : ℤ) :
    liouvilleInvariant p q
      (xy.1 + 2 * Real.pi * m₀, xy.2.1 + 2 * Real.pi * m₁, xy.2.2 + 2 * Real.pi * m₂) =
      liouvilleInvariant p q xy := by
  dsimp [liouvilleInvariant]
  rw [liouvillePotentialU_periodic p q xy.2 m₁ m₂]
  have harg : Complex.I *
      ((xy.1 + 2 * Real.pi * m₀ - liouvillePotentialU p q xy.2 : ℝ) : ℂ) =
      Complex.I * ((xy.1 - liouvillePotentialU p q xy.2 : ℝ) : ℂ) +
        (m₀ : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Example 2 (`(2.15)`–`(2.16)`)**: Integrating-factor identity along `y_0 = (1, -α)`.
If `g : ℝ × ℝ → ℂ` has directional derivative `Dg_y` at `y` in the direction `y_0 = (1, -α)`,
then `h_m(y) = exp(i m u(y)) g(y)` has directional derivative
`exp(i m u(y)) (v(y) i m g(y) + Dg_y)`. When `(2.15)` holds (`v(y) i m g(y) + Dg_y = 0`),
the directional derivative of `h_m` along `y_0` vanishes (`(2.16)`). -/
theorem hasDerivAt_exp_mul_liouvilleMode {α : ℝ} {p q : ℕ → ℕ}
    (happrox : ∀ n : ℕ, 1 ≤ n → 1 ≤ p n ∧ n ^ 2 ≤ q n ∧
      |(p n : ℝ) - α * (q n : ℝ)| ≤ 1 / ((q n : ℝ) ^ (n + 1)))
    (m : ℤ) (y : ℝ × ℝ) {g : ℝ × ℝ → ℂ} {Dg_y : ℂ}
    (hg : HasDerivAt (fun t ↦ g (y.1 + t, y.2 - α * t)) Dg_y 0) :
    HasDerivAt
      (fun t ↦
        Complex.exp (Complex.I * (m : ℂ) *
          (liouvillePotentialU p q (y.1 + t, y.2 - α * t) : ℂ)) *
          g (y.1 + t, y.2 - α * t))
      (Complex.exp (Complex.I * (m : ℂ) * (liouvillePotentialU p q y : ℂ)) *
        ((liouvilleDriftV α p q y : ℂ) * (Complex.I * (m : ℂ)) * g y + Dg_y)) 0 := by
  have hu := hasDerivAt_liouvillePotentialU_dir happrox y
  have huC : HasDerivAt
      (fun t ↦ (liouvillePotentialU p q (y.1 + t, y.2 - α * t) : ℂ))
      (liouvilleDriftV α p q y : ℂ) 0 :=
    hu.ofReal_comp
  have hexp_arg : HasDerivAt
      (fun t ↦ Complex.I * (m : ℂ) *
        (liouvillePotentialU p q (y.1 + t, y.2 - α * t) : ℂ))
      (Complex.I * (m : ℂ) * (liouvilleDriftV α p q y : ℂ)) 0 :=
    huC.const_mul (Complex.I * (m : ℂ))
  have hexp := (Complex.hasDerivAt_exp _).comp 0 hexp_arg
  have hprod := hexp.mul hg
  refine hprod.congr_deriv ?_
  simp only [add_zero, mul_zero, sub_zero, Function.comp_apply]
  ring

/-- **Example 2 (`(2.16)`)**: For irrational `α`, any Fourier mode `k = (k₁, k₂) ∈ ℤ²` of
`h_m(y) = e^{i m u(y)} g_m(y)` satisfying `(k₁ - α k₂) \hat{h}_m(k) = 0` vanishes for all
`k ≠ (0, 0)`. -/
theorem liouville_fourier_mode_vanish {α : ℝ} (hα : Irrational α)
    (k : ℤ × ℤ) (c : ℂ) (hmode : (((k.1 : ℝ) - α * (k.2 : ℝ)) : ℂ) * c = 0) :
    k = (0, 0) ∨ c = 0 := by
  rcases mul_eq_zero.mp hmode with hfreq | hc
  · left
    have hfreq' : (((k.1 : ℝ) - α * (k.2 : ℝ) : ℝ) : ℂ) = 0 := by
      push_cast
      exact hfreq
    have hfreqR : (k.1 : ℝ) - α * (k.2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp hfreq'
    by_cases hk2 : k.2 = 0
    · simp only [hk2, Int.cast_zero, mul_zero, sub_zero, Int.cast_eq_zero] at hfreqR
      exact Prod.ext hfreqR hk2
    · exfalso
      have hk2_ne : ((k.2 : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hk2
      have hq : α = (k.1 : ℝ) / (k.2 : ℝ) := by
        rw [eq_div_iff hk2_ne]
        linarith
      exact hα ⟨(k.1 : ℚ) / (k.2 : ℚ), by push_cast; exact hq.symm⟩
  · exact Or.inr hc

private lemma abs_sin_ge_half_of_abs_le_one {θ : ℝ} (hθ : |θ| ≤ 1) :
    (1 / 2) * |θ| ≤ |Real.sin θ| := by
  rcases le_or_gt 0 θ with h0 | hneg
  · rw [abs_of_nonneg h0] at hθ ⊢
    rcases h0.eq_or_lt with rfl | hpos
    · simp
    · have hgt := Real.sin_gt_sub_cube hpos
      have hcube : θ ^ 3 ≤ θ := by
        have hsq : θ ^ 2 ≤ 1 := by nlinarith
        calc θ ^ 3 = θ * θ ^ 2 := by ring
          _ ≤ θ * 1 := mul_le_mul_of_nonneg_left hsq hpos.le
          _ = θ := mul_one θ
      have hsin_pos : 0 < Real.sin θ := by linarith
      rw [abs_of_pos hsin_pos]
      linarith
  · have hpos : 0 < -θ := neg_pos.mpr hneg
    have hθ' : |-θ| ≤ 1 := by rwa [abs_neg]
    have hgt := Real.sin_gt_sub_cube hpos
    have hcube : (-θ) ^ 3 ≤ -θ := by
      rw [abs_of_pos hpos] at hθ'
      have hsq : (-θ) ^ 2 ≤ 1 := by nlinarith
      calc (-θ) ^ 3 = (-θ) * (-θ) ^ 2 := by ring
        _ ≤ (-θ) * 1 := mul_le_mul_of_nonneg_left hsq hpos.le
        _ = -θ := mul_one (-θ)
    have habs : |θ| = -θ := abs_of_neg hneg
    have hsin_abs : |Real.sin θ| = Real.sin (-θ) := by
      rw [← abs_neg, ← Real.sin_neg, abs_of_pos (by linarith)]
    linarith

private lemma norm_exp_neg_I_mul_sub_one_ge {θ : ℝ} (hθ : |θ| ≤ 1) :
    (1 / 2) * |θ| ≤ ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ := by
  have him : |(Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - 1).im| ≤
      ‖Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - 1‖ :=
    Complex.abs_im_le_norm _
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero,
    Real.sin_neg, abs_neg] at him
  have heq : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact (abs_sin_ge_half_of_abs_le_one hθ).trans him

private lemma integral_cos_add_int_mul (c : ℝ) {d : ℤ} (hd : d ≠ 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (c + (d : ℝ) * x)) = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin (c + (d : ℝ) * t) / (d : ℝ))
        (Real.cos (c + (d : ℝ) * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t ↦ c + (d : ℝ) * t) (d : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (d : ℝ)).const_add c
    have hsin := (Real.hasDerivAt_sin (c + (d : ℝ) * x)).comp x hlin
    exact (hsin.div_const (d : ℝ)).congr_deriv (by field_simp [hd_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  have hper : c + (d : ℝ) * (2 * Real.pi) = c + (d : ℝ) * (2 * Real.pi) := rfl
  rw [hper, Real.sin_add_int_mul_two_pi]
  simp

private lemma integral_sin_mul_sin_two_pi {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (α β : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.sin (α + (a : ℝ) * x) * Real.sin (β + (b : ℝ) * x)) =
      if a = b then Real.pi * Real.cos (α - β) else 0 := by
  have htrig : ∀ x : ℝ, Real.sin (α + (a : ℝ) * x) * Real.sin (β + (b : ℝ) * x) =
      (1 / 2) * Real.cos ((α - β) + ((a - b : ℤ) : ℝ) * x) -
        (1 / 2) * Real.cos ((α + β) + ((a + b : ℤ) : ℝ) * x) := by
    intro x
    have hc1 := Real.cos_sub (α + (a : ℝ) * x) (β + (b : ℝ) * x)
    have hc2 := Real.cos_add (α + (a : ℝ) * x) (β + (b : ℝ) * x)
    have h1 : (α + (a : ℝ) * x) - (β + (b : ℝ) * x) =
        (α - β) + ((a - b : ℤ) : ℝ) * x := by
      push_cast
      ring
    have h2 : (α + (a : ℝ) * x) + (β + (b : ℝ) * x) =
        (α + β) + ((a + b : ℤ) : ℝ) * x := by
      push_cast
      ring
    rw [h1] at hc1
    rw [h2] at hc2
    linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_sub
    ((Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)))
    ((Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_add_int_mul (α + β) (by omega : a + b ≠ 0)]
  split_ifs with hab
  · subst hab
    simp [sub_self, intervalIntegral.integral_const]
    ring
  · rw [integral_cos_add_int_mul (α - β) (sub_ne_zero.mpr hab)]
    ring

private lemma intervalIntegrable_integral_of_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    IntervalIntegrable (fun y₁ : ℝ ↦ ∫ y₂ in (0 : ℝ)..(2 * Real.pi), F (y₁, y₂))
      MeasureTheory.volume 0 (2 * Real.pi) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Metric.continuousOn_iff]
  intro y₁ hy₁ ε hε
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have huc : UniformContinuousOn F K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF.continuousOn
  let M : ℝ := ε / (2 * Real.pi + 1)
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc M hM_pos
  refine ⟨δ, hδ_pos, fun y₁' hy₁' hdist ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (f := fun y₂ ↦ F (y₁', y₂)) (g := fun y₂ ↦ F (y₁, y₂))
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  have hpt : ∀ y₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      -M ≤ F (y₁', y₂) - F (y₁, y₂) ∧ F (y₁', y₂) - F (y₁, y₂) ≤ M := by
    intro y₂ hy₂
    have hd : dist (y₁', y₂) (y₁, y₂) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hdist, by simp [hδ_pos]⟩
    have hlt := hδ (y₁', y₂) ⟨hy₁', hy₂⟩ (y₁, y₂) ⟨hy₁, hy₂⟩ hd
    rw [Real.dist_eq, abs_lt] at hlt
    exact ⟨hlt.1.le, hlt.2.le⟩
  have hupper := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    (intervalIntegrable_const (μ := MeasureTheory.volume)) fun y₂ hy₂ ↦ (hpt y₂ hy₂).2
  have hlower := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    fun y₂ hy₂ ↦ (hpt y₂ hy₂).1
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hupper hlower
  have habs_le : |∫ y₂ in (0 : ℝ)..(2 * Real.pi), (F (y₁', y₂) - F (y₁, y₂))| ≤
      2 * Real.pi * M :=
    abs_le.mpr ⟨by linarith, hupper⟩
  have hmul_lt : 2 * Real.pi * M < ε := by
    dsimp [M]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact habs_le.trans_lt hmul_lt

private lemma intervalIntegral_sum_range {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ n, Continuous (f n)) (N : ℕ) :
    (∫ x in a..b, ∑ n ∈ Finset.range N, f n x) =
      ∑ n ∈ Finset.range N, ∫ x in a..b, f n x := by
  have hboth : Continuous (fun x ↦ ∑ n ∈ Finset.range N, f n x) ∧
      (∫ x in a..b, ∑ n ∈ Finset.range N, f n x) =
        ∑ n ∈ Finset.range N, ∫ x in a..b, f n x := by
    induction N with
    | zero => simp [continuous_const]
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      refine ⟨ih.1.add (hf N), ?_⟩
      rw [intervalIntegral.integral_add (ih.1.intervalIntegrable a b)
        ((hf N).intervalIntegrable a b), ih.2]
  exact hboth.2

/-- **Example 2 (`(2.16)` and `(2.3)`)**: If `m ≠ 0` and a mode coefficient
`g(y) = c exp(-i m u(y))` satisfies the `H¹(𝕋²)` difference-quotient bound on `[0, 2π]²`,
then `c = 0`, because `u ∉ H¹(𝕋²)` (`liouvillePotentialU_not_H1`). -/
theorem liouville_mode_coeff_eq_zero_of_H1 {p q : ℕ → ℕ}
    (hq : ∀ n : ℕ, 1 ≤ n → n ^ 2 ≤ q n)
    (hq_mono : ∀ n : ℕ, 1 ≤ n → q n < q (n + 1))
    {m : ℤ} (hm : m ≠ 0) {c : ℂ} {g : ℝ × ℝ → ℂ}
    (hg_eq : ∀ y : ℝ × ℝ,
      g y = c * Complex.exp (-Complex.I * (m : ℂ) * (liouvillePotentialU p q y : ℂ)))
    (hg_H1 : ∃ C : ℝ, ∀ h : ℝ × ℝ,
      (∫ y₁ in (0 : ℝ)..(2 * Real.pi), ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
        ‖g (y₁ + h.1, y₂ + h.2) - g (y₁, y₂)‖ ^ 2) ≤ C * (h.1 ^ 2 + h.2 ^ 2)) :
    c = 0 := by
  by_contra hc
  obtain ⟨C, hC⟩ := hg_H1
  have hmR : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let κ : ℝ := (‖c‖ * |(m : ℝ)| / 2) ^ 2
  have hκ_pos : 0 < κ := by positivity
  let K_box : Set (ℝ × ℝ) :=
    Set.Icc (0 : ℝ) (2 * Real.pi + 1) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi + 1)
  have hu_uc : UniformContinuousOn (liouvillePotentialU p q) K_box :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_liouvillePotentialU p q).continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hu_uc
    (1 / |(m : ℝ)|) (one_div_pos.mpr hmR)
  have hu_diff_le : ∀ (h : ℝ × ℝ),
      0 ≤ h.1 → h.1 ≤ min (δ₀ / 2) 1 → 0 ≤ h.2 → h.2 ≤ min (δ₀ / 2) 1 →
      κ * (∫ y₁ in (0 : ℝ)..(2 * Real.pi), ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
        (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
          liouvillePotentialU p q (y₁, y₂)) ^ 2) ≤ C * (h.1 ^ 2 + h.2 ^ 2) := by
    intro h hh1_0 hh1 hh2_0 hh2
    have hpt : ∀ y₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∀ y₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          κ * (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
            liouvillePotentialU p q (y₁, y₂)) ^ 2 ≤
          ‖g (y₁ + h.1, y₂ + h.2) - g (y₁, y₂)‖ ^ 2 := by
      intro y₁ hy₁ y₂ hy₂
      have hy_mem : (y₁, y₂) ∈ K_box :=
        ⟨⟨hy₁.1, by linarith [hy₁.2]⟩, ⟨hy₂.1, by linarith [hy₂.2]⟩⟩
      have hyh_mem : (y₁ + h.1, y₂ + h.2) ∈ K_box :=
        ⟨⟨by linarith [hy₁.1], by linarith [hy₁.2, (le_min_iff.mp hh1).2]⟩,
         ⟨by linarith [hy₂.1], by linarith [hy₂.2, (le_min_iff.mp hh2).2]⟩⟩
      have hdist : dist (y₁ + h.1, y₂ + h.2) (y₁, y₂) < δ₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        dsimp only
        rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left,
          abs_of_nonneg hh1_0, abs_of_nonneg hh2_0]
        exact ⟨by linarith [(le_min_iff.mp hh1).1], by linarith [(le_min_iff.mp hh2).1]⟩
      have hudist := hδ₀ (y₁ + h.1, y₂ + h.2) hyh_mem (y₁, y₂) hy_mem hdist
      rw [Real.dist_eq] at hudist
      let Δu : ℝ := liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
        liouvillePotentialU p q (y₁, y₂)
      have hθ : |(m : ℝ) * Δu| ≤ 1 := by
        rw [abs_mul, ← le_div_iff₀' hmR]
        exact hudist.le
      have hdiff_g : g (y₁ + h.1, y₂ + h.2) - g (y₁, y₂) =
          c * Complex.exp (-Complex.I * (m : ℂ) * (liouvillePotentialU p q (y₁, y₂) : ℂ)) *
            (Complex.exp (-Complex.I * (((m : ℝ) * Δu : ℝ) : ℂ)) - 1) := by
        rw [hg_eq, hg_eq]
        have hexp_split :
            Complex.exp (-Complex.I * (m : ℂ) *
              (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) : ℂ)) =
            Complex.exp (-Complex.I * (m : ℂ) * (liouvillePotentialU p q (y₁, y₂) : ℂ)) *
              Complex.exp (-Complex.I * (((m : ℝ) * Δu : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          dsimp [Δu]
          push_cast
          ring
        rw [hexp_split]
        ring
      have hnorm_unit :
          ‖Complex.exp (-Complex.I * (m : ℂ) *
            (liouvillePotentialU p q (y₁, y₂) : ℂ))‖ = 1 := by
        have harg : -Complex.I * (m : ℂ) * (liouvillePotentialU p q (y₁, y₂) : ℂ) =
            ((-(m : ℝ) * liouvillePotentialU p q (y₁, y₂) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hnorm_ge : (‖c‖ * |(m : ℝ)| / 2) * |Δu| ≤
          ‖g (y₁ + h.1, y₂ + h.2) - g (y₁, y₂)‖ := by
        rw [hdiff_g, norm_mul, norm_mul, hnorm_unit, mul_one]
        have h1 := norm_exp_neg_I_mul_sub_one_ge hθ
        rw [abs_mul] at h1
        calc (‖c‖ * |(m : ℝ)| / 2) * |Δu|
            = ‖c‖ * ((1 / 2) * (|(m : ℝ)| * |Δu|)) := by ring
          _ ≤ ‖c‖ * ‖Complex.exp (-Complex.I * (((m : ℝ) * Δu : ℝ) : ℂ)) - 1‖ :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
      have hsq_le : ((‖c‖ * |(m : ℝ)| / 2) * |Δu|) ^ 2 ≤
          ‖g (y₁ + h.1, y₂ + h.2) - g (y₁, y₂)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnorm_ge 2
      have hsq_eq : ((‖c‖ * |(m : ℝ)| / 2) * |Δu|) ^ 2 = κ * Δu ^ 2 := by
        dsimp [κ]
        rw [mul_pow, sq_abs]
      linarith
    have hcont_g : Continuous g := by
      have hg_fun : g = fun y ↦
          c * Complex.exp (-Complex.I * (m : ℂ) * (liouvillePotentialU p q y : ℂ)) :=
        funext hg_eq
      rw [hg_fun]
      have hu := continuous_liouvillePotentialU p q
      fun_prop
    have hu := continuous_liouvillePotentialU p q
    have houter : (∫ y₁ in (0 : ℝ)..(2 * Real.pi),
        κ * ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
          (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
            liouvillePotentialU p q (y₁, y₂)) ^ 2) ≤
        ∫ y₁ in (0 : ℝ)..(2 * Real.pi), ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
          ‖g (y₁ + h.1, y₂ + h.2) - g (y₁, y₂)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by positivity)
        ((intervalIntegrable_integral_of_continuous
          (F := fun y : ℝ × ℝ ↦ (liouvillePotentialU p q (y.1 + h.1, y.2 + h.2) -
            liouvillePotentialU p q (y.1, y.2)) ^ 2) (by fun_prop)).const_mul κ)
        (intervalIntegrable_integral_of_continuous
          (F := fun y : ℝ × ℝ ↦ ‖g (y.1 + h.1, y.2 + h.2) - g (y.1, y.2)‖ ^ 2) (by fun_prop))
        fun y₁ hy₁ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by positivity)
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        fun y₂ hy₂ ↦ hpt y₁ hy₁ y₂ hy₂
    rw [intervalIntegral.integral_const_mul] at houter
    exact houter.trans (hC h)
  have hq_strict : StrictMono (fun n : ℕ ↦ q (n + 1)) :=
    strictMono_nat_of_lt_succ fun n ↦ hq_mono (n + 1) (Nat.succ_pos n)
  have hmode_orth : ∀ (h : ℝ × ℝ) (N : ℕ),
      (2 * Real.pi ^ 2) * ∑ n ∈ Finset.range N,
        (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
          (2 * Real.sin (((p (n + 1) : ℝ) * h.1 + (q (n + 1) : ℝ) * h.2) / 2)) ^ 2 ≤
      ∫ y₁ in (0 : ℝ)..(2 * Real.pi), ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
        (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
          liouvillePotentialU p q (y₁, y₂)) ^ 2 := by
    intro h N
    let δn : ℕ → ℝ := fun n ↦ (p (n + 1) : ℝ) * h.1 + (q (n + 1) : ℝ) * h.2
    let term : ℕ → ℝ → ℝ → ℝ := fun n y₁ y₂ ↦
      (1 / ((n + 1 : ℝ) ^ 2)) * (-2 * Real.sin (δn n / 2)) *
        Real.sin (((p (n + 1) : ℝ) * y₁ + δn n / 2) + ((q (n + 1) : ℤ) : ℝ) * y₂)
    have hdiff_tsum : ∀ y₁ y₂ : ℝ,
        liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) - liouvillePotentialU p q (y₁, y₂) =
          ∑' n : ℕ, term n y₁ y₂ := by
      intro y₁ y₂
      dsimp [liouvillePotentialU]
      have hs1 : Summable fun n : ℕ ↦
          (1 / ((n + 1 : ℝ) ^ 2)) *
            Real.cos ((p (n + 1) : ℝ) * (y₁ + h.1) + (q (n + 1) : ℝ) * (y₂ + h.2)) :=
        Summable.of_norm_bounded summable_one_div_nat_add_one_sq fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      have hs2 : Summable fun n : ℕ ↦
          (1 / ((n + 1 : ℝ) ^ 2)) *
            Real.cos ((p (n + 1) : ℝ) * y₁ + (q (n + 1) : ℝ) * y₂) :=
        Summable.of_norm_bounded summable_one_div_nat_add_one_sq fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun n ↦ ?_
      dsimp [term, δn]
      have hcos_sub := Real.cos_sub_cos
        ((p (n + 1) : ℝ) * (y₁ + h.1) + (q (n + 1) : ℝ) * (y₂ + h.2))
        ((p (n + 1) : ℝ) * y₁ + (q (n + 1) : ℝ) * y₂)
      have ha1 : (((p (n + 1) : ℝ) * (y₁ + h.1) + (q (n + 1) : ℝ) * (y₂ + h.2)) +
          ((p (n + 1) : ℝ) * y₁ + (q (n + 1) : ℝ) * y₂)) / 2 =
          ((p (n + 1) : ℝ) * y₁ + ((p (n + 1) : ℝ) * h.1 + (q (n + 1) : ℝ) * h.2) / 2) +
            ((q (n + 1) : ℤ) : ℝ) * y₂ := by
        push_cast
        ring
      have ha2 : (((p (n + 1) : ℝ) * (y₁ + h.1) + (q (n + 1) : ℝ) * (y₂ + h.2)) -
          ((p (n + 1) : ℝ) * y₁ + (q (n + 1) : ℝ) * y₂)) / 2 =
          ((p (n + 1) : ℝ) * h.1 + (q (n + 1) : ℝ) * h.2) / 2 := by
        ring
      rw [ha1, ha2] at hcos_sub
      calc (1 / ((n + 1 : ℝ) ^ 2)) *
              Real.cos ((p (n + 1) : ℝ) * (y₁ + h.1) + (q (n + 1) : ℝ) * (y₂ + h.2)) -
            (1 / ((n + 1 : ℝ) ^ 2)) *
              Real.cos ((p (n + 1) : ℝ) * y₁ + (q (n + 1) : ℝ) * y₂)
          = (1 / ((n + 1 : ℝ) ^ 2)) *
              (Real.cos ((p (n + 1) : ℝ) * (y₁ + h.1) + (q (n + 1) : ℝ) * (y₂ + h.2)) -
                Real.cos ((p (n + 1) : ℝ) * y₁ + (q (n + 1) : ℝ) * y₂)) := by ring
        _ = (1 / ((n + 1 : ℝ) ^ 2)) * (-2 *
              Real.sin (((p (n + 1) : ℝ) * y₁ +
                ((p (n + 1) : ℝ) * h.1 + (q (n + 1) : ℝ) * h.2) / 2) +
                ((q (n + 1) : ℤ) : ℝ) * y₂) *
              Real.sin (((p (n + 1) : ℝ) * h.1 + (q (n + 1) : ℝ) * h.2) / 2)) := by
            rw [hcos_sub]
        _ = (1 / ((n + 1 : ℝ) ^ 2)) *
              (-2 * Real.sin (((p (n + 1) : ℝ) * h.1 + (q (n + 1) : ℝ) * h.2) / 2)) *
              Real.sin (((p (n + 1) : ℝ) * y₁ +
                ((p (n + 1) : ℝ) * h.1 + (q (n + 1) : ℝ) * h.2) / 2) +
                ((q (n + 1) : ℤ) : ℝ) * y₂) := by ring
    have horth_y2 : ∀ (j l : ℕ) (y₁ : ℝ),
        (∫ y₂ in (0 : ℝ)..(2 * Real.pi), term j y₁ y₂ * term l y₁ y₂) =
          if j = l then
            Real.pi * ((1 / ((j + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn j / 2)) ^ 2)
          else 0 := by
      intro j l y₁
      have hfactor : ∀ y₂ : ℝ, term j y₁ y₂ * term l y₁ y₂ =
          ((1 / ((j + 1 : ℝ) ^ 2)) * (-2 * Real.sin (δn j / 2)) *
            ((1 / ((l + 1 : ℝ) ^ 2)) * (-2 * Real.sin (δn l / 2)))) *
          (Real.sin (((p (j + 1) : ℝ) * y₁ + δn j / 2) + ((q (j + 1) : ℤ) : ℝ) * y₂) *
            Real.sin (((p (l + 1) : ℝ) * y₁ + δn l / 2) + ((q (l + 1) : ℤ) : ℝ) * y₂)) := by
        intro y₂
        dsimp [term]
        ring
      simp_rw [hfactor]
      rw [intervalIntegral.integral_const_mul]
      have hqj_pos : (0 : ℤ) < (q (j + 1) : ℤ) := by
        have h1 : 1 ≤ q (j + 1) :=
          le_trans (by have : 1 ≤ j + 1 := Nat.succ_pos j; nlinarith)
            (hq (j + 1) (Nat.succ_pos j))
        exact_mod_cast h1
      have hql_pos : (0 : ℤ) < (q (l + 1) : ℤ) := by
        have h1 : 1 ≤ q (l + 1) :=
          le_trans (by have : 1 ≤ l + 1 := Nat.succ_pos l; nlinarith)
            (hq (l + 1) (Nat.succ_pos l))
        exact_mod_cast h1
      rw [integral_sin_mul_sin_two_pi hqj_pos hql_pos]
      by_cases hjl : j = l
      · subst hjl
        simp only [↓reduceIte, sub_self, Real.cos_zero, mul_one]
        field_simp
      · have hq_ne : (q (j + 1) : ℤ) ≠ (q (l + 1) : ℤ) := by
          intro heq
          exact hjl (hq_strict.injective (Int.ofNat.inj heq))
        simp [hjl, hq_ne]
    have hinner_proj : ∀ (k : ℕ) (y₁ : ℝ),
        (∫ y₂ in (0 : ℝ)..(2 * Real.pi),
          (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
            liouvillePotentialU p q (y₁, y₂)) * term k y₁ y₂) =
        Real.pi * ((1 / ((k + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn k / 2)) ^ 2) := by
      intro k y₁
      have hrew : ∀ y₂ : ℝ,
          (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
            liouvillePotentialU p q (y₁, y₂)) * term k y₁ y₂ =
          ∑' n : ℕ, term n y₁ y₂ * term k y₁ y₂ := by
        intro y₂
        rw [hdiff_tsum y₁ y₂, ← tsum_mul_right]
      simp_rw [hrew]
      rw [intervalIntegral.integral_of_le (by positivity),
        ← MeasureTheory.integral_tsum_of_summable_integral_norm]
      · have horth_ioc : ∀ n : ℕ,
            (∫ y₂ in Set.Ioc (0 : ℝ) (2 * Real.pi), term n y₁ y₂ * term k y₁ y₂) =
              if n = k then
                Real.pi * ((1 / ((n + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn n / 2)) ^ 2)
              else 0 := fun n ↦ by
          rw [← intervalIntegral.integral_of_le (by positivity)]
          exact horth_y2 n k y₁
        simp_rw [horth_ioc]
        rw [tsum_eq_single k]
        · simp only [↓reduceIte]
        · intro n hnk
          simp [hnk]
      · intro n
        exact (Continuous.integrableOn_Ioc (by fun_prop))
      · refine Summable.of_nonneg_of_le
          (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (summable_one_div_nat_add_one_sq.mul_left (2 * Real.pi * 4))
        have hpt_bound : ∀ y₂ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖term n y₁ y₂ * term k y₁ y₂‖ ≤ 4 * (1 / ((n + 1 : ℝ) ^ 2)) := by
          intro y₂ _
          dsimp [term]
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℝ) ^ 2)),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℝ) ^ 2))]
          have hsin_le : ∀ x : ℝ, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
          have hk_le : 1 / ((k + 1 : ℝ) ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
            exact one_le_pow₀ this
          have h1 := hsin_le (δn n / 2)
          have h2 := hsin_le (((p (n + 1) : ℝ) * y₁ + δn n / 2) + ((q (n + 1) : ℤ) : ℝ) * y₂)
          have h3 := hsin_le (δn k / 2)
          have h4 := hsin_le (((p (k + 1) : ℝ) * y₁ + δn k / 2) + ((q (k + 1) : ℤ) : ℝ) * y₂)
          have h2n : |(-2 : ℝ)| * |Real.sin (δn n / 2)| ≤ 2 := by
            rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          have habs2k : |-2 * Real.sin (δn k / 2)| ≤ 2 := by
            rw [abs_mul]; norm_num; linarith
          calc (1 / ((n + 1 : ℝ) ^ 2)) * (|(-2 : ℝ)| * |Real.sin (δn n / 2)|) *
                  |Real.sin (((p (n + 1) : ℝ) * y₁ + δn n / 2) + ((q (n + 1) : ℤ) : ℝ) * y₂)| *
                  ((1 / ((k + 1 : ℝ) ^ 2)) * |-2 * Real.sin (δn k / 2)| *
                    |Real.sin (((p (k + 1) : ℝ) * y₁ + δn k / 2) + ((q (k + 1) : ℤ) : ℝ) * y₂)|)
              ≤ (1 / ((n + 1 : ℝ) ^ 2)) * 2 * 1 * (1 * 2 * 1) := by
                  gcongr
            _ = 4 * (1 / ((n + 1 : ℝ) ^ 2)) := by ring
        calc ∫ y₂ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖term n y₁ y₂ * term k y₁ y₂‖
            ≤ ∫ _y₂ in Set.Ioc (0 : ℝ) (2 * Real.pi), 4 * (1 / ((n + 1 : ℝ) ^ 2)) := by
              refine MeasureTheory.setIntegral_mono_on
                (Continuous.integrableOn_Ioc (by fun_prop))
                (MeasureTheory.integrableOn_const (hs := by simp [ENNReal.mul_eq_top]))
                measurableSet_Ioc hpt_bound
          _ = 2 * Real.pi * 4 * (1 / ((n + 1 : ℝ) ^ 2)) := by
              rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real,
                Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
              ring
    have houter_bessel :
        (2 * Real.pi ^ 2) * ∑ n ∈ Finset.range N,
          (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn n / 2)) ^ 2 ≤
        ∫ y₁ in (0 : ℝ)..(2 * Real.pi), ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
          (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
            liouvillePotentialU p q (y₁, y₂)) ^ 2 := by
      let S_N : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ ∑ n ∈ Finset.range N, term n y₁ y₂
      have hu := continuous_liouvillePotentialU p q
      have h_bessel_y1 : ∀ y₁ : ℝ,
          Real.pi * ∑ n ∈ Finset.range N,
            (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn n / 2)) ^ 2 ≤
          ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
            (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
              liouvillePotentialU p q (y₁, y₂)) ^ 2 := by
        intro y₁
        have hnonneg : 0 ≤ ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
            ((liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
              liouvillePotentialU p q (y₁, y₂)) - S_N y₁ y₂) ^ 2 :=
          intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
        have hexp : ∀ y₂ : ℝ,
            ((liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
              liouvillePotentialU p q (y₁, y₂)) - S_N y₁ y₂) ^ 2 =
            (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
              liouvillePotentialU p q (y₁, y₂)) ^ 2 -
            2 * ((liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
              liouvillePotentialU p q (y₁, y₂)) * S_N y₁ y₂) +
            (S_N y₁ y₂) ^ 2 := fun _ ↦ by ring
        simp_rw [hexp] at hnonneg
        rw [intervalIntegral.integral_add
          ((Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)).sub
            ((Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)).const_mul 2))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
          intervalIntegral.integral_sub
            (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
            ((Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)).const_mul 2),
          intervalIntegral.integral_const_mul] at hnonneg
        have hcross_eq : (∫ y₂ in (0 : ℝ)..(2 * Real.pi),
            (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
              liouvillePotentialU p q (y₁, y₂)) * S_N y₁ y₂) =
            Real.pi * ∑ n ∈ Finset.range N,
              (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn n / 2)) ^ 2 := by
          simp_rw [S_N, Finset.mul_sum]
          rw [intervalIntegral_sum_range (fun _ ↦ by fun_prop) N]
          simp_rw [hinner_proj]
        have hSN_sq : (∫ y₂ in (0 : ℝ)..(2 * Real.pi), (S_N y₁ y₂) ^ 2) =
            Real.pi * ∑ n ∈ Finset.range N,
              (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn n / 2)) ^ 2 := by
          simp_rw [S_N, sq, Finset.sum_mul]
          rw [intervalIntegral_sum_range (fun _ ↦ by fun_prop) N]
          have hrow : ∀ j ∈ Finset.range N,
              (∫ y₂ in (0 : ℝ)..(2 * Real.pi),
                term j y₁ y₂ * ∑ l ∈ Finset.range N, term l y₁ y₂) =
              Real.pi * ((1 / ((j + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn j / 2)) ^ 2) := by
            intro j hj
            simp_rw [Finset.mul_sum]
            rw [intervalIntegral_sum_range (fun _ ↦ by fun_prop) N]
            simp_rw [horth_y2]
            simp [hj]
          rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ by ring
        linarith
      have hconst_int :
          (∫ _y₁ in (0 : ℝ)..(2 * Real.pi),
            Real.pi * ∑ n ∈ Finset.range N,
              (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn n / 2)) ^ 2) ≤
          ∫ y₁ in (0 : ℝ)..(2 * Real.pi), ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
            (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
              liouvillePotentialU p q (y₁, y₂)) ^ 2 :=
        intervalIntegral.integral_mono_on (by positivity)
          intervalIntegrable_const
          (intervalIntegrable_integral_of_continuous
            (F := fun y : ℝ × ℝ ↦ (liouvillePotentialU p q (y.1 + h.1, y.2 + h.2) -
              liouvillePotentialU p q (y.1, y.2)) ^ 2) (by fun_prop))
          fun y₁ _ ↦ h_bessel_y1 y₁
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hconst_int
      calc (2 * Real.pi ^ 2) * ∑ n ∈ Finset.range N,
              (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn n / 2)) ^ 2
          = 2 * Real.pi * (Real.pi * ∑ n ∈ Finset.range N,
              (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 * (2 * Real.sin (δn n / 2)) ^ 2) := by ring
        _ ≤ ∫ y₁ in (0 : ℝ)..(2 * Real.pi), ∫ y₂ in (0 : ℝ)..(2 * Real.pi),
              (liouvillePotentialU p q (y₁ + h.1, y₂ + h.2) -
                liouvillePotentialU p q (y₁, y₂)) ^ 2 := hconst_int
    exact houter_bessel
  have hpartial_bound : ∀ N : ℕ,
      ∑ n ∈ Finset.range N,
        liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 ≤
      (2 * max C 0) / (κ * (Real.pi ^ 2 / 2)) := by
    intro N
    let M_N : ℝ := 1 + ∑ n ∈ Finset.range N, ((p (n + 1) : ℝ) + (q (n + 1) : ℝ))
    have hMN_ge1 : 1 ≤ M_N := by
      have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N, ((p (n + 1) : ℝ) + (q (n + 1) : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    let t : ℝ := min (min (δ₀ / 2) 1) (1 / M_N)
    have ht_pos : 0 < t :=
      lt_min (lt_min (half_pos hδ₀_pos) zero_lt_one) (one_div_pos.mpr (by linarith))
    have ht_le_min : t ≤ min (δ₀ / 2) 1 := min_le_left _ _
    have ht_le_inv : t ≤ 1 / M_N := min_le_right _ _
    have h1 := hu_diff_le (t, 0) ht_pos.le ht_le_min le_rfl
      (le_min (half_pos hδ₀_pos).le zero_le_one)
    have h2 := hu_diff_le (0, t) le_rfl
      (le_min (half_pos hδ₀_pos).le zero_le_one) ht_pos.le ht_le_min
    have ho1 := hmode_orth (t, 0) N
    have ho2 := hmode_orth (0, t) N
    dsimp only at h1 h2 ho1 ho2
    have hp_sin : ∀ n ∈ Finset.range N,
        ((p (n + 1) : ℝ) * t) ^ 2 / 4 ≤
          (2 * Real.sin (((p (n + 1) : ℝ) * t + (q (n + 1) : ℝ) * 0) / 2)) ^ 2 := by
      intro n hn
      simp only [mul_zero, add_zero]
      have hp_le_MN : (p (n + 1) : ℝ) ≤ M_N := by
        have hmem := Finset.single_le_sum
          (f := fun k ↦ (p (k + 1) : ℝ) + (q (k + 1) : ℝ))
          (fun _ _ ↦ by positivity) hn
        linarith [Nat.cast_nonneg (α := ℝ) (q (n + 1))]
      have harg_le : |(p (n + 1) : ℝ) * t / 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]
        calc (p (n + 1) : ℝ) * t ≤ M_N * (1 / M_N) :=
              mul_le_mul hp_le_MN ht_le_inv ht_pos.le (by linarith)
          _ = 1 := mul_one_div_cancel (by linarith)
          _ ≤ 2 := by norm_num
      have hsin := abs_sin_ge_half_of_abs_le_one harg_le
      rw [abs_of_nonneg (by positivity)] at hsin
      have hlin : (p (n + 1) : ℝ) * t / 2 ≤ 2 * |Real.sin ((p (n + 1) : ℝ) * t / 2)| := by
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hlin 2
      rw [mul_pow, sq_abs] at hsq
      linarith
    have hq_sin : ∀ n ∈ Finset.range N,
        ((q (n + 1) : ℝ) * t) ^ 2 / 4 ≤
          (2 * Real.sin (((p (n + 1) : ℝ) * 0 + (q (n + 1) : ℝ) * t) / 2)) ^ 2 := by
      intro n hn
      simp only [mul_zero, zero_add]
      have hq_le_MN : (q (n + 1) : ℝ) ≤ M_N := by
        have hmem := Finset.single_le_sum
          (f := fun k ↦ (p (k + 1) : ℝ) + (q (k + 1) : ℝ))
          (fun _ _ ↦ by positivity) hn
        linarith [Nat.cast_nonneg (α := ℝ) (p (n + 1))]
      have harg_le : |(q (n + 1) : ℝ) * t / 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]
        calc (q (n + 1) : ℝ) * t ≤ M_N * (1 / M_N) :=
              mul_le_mul hq_le_MN ht_le_inv ht_pos.le (by linarith)
          _ = 1 := mul_one_div_cancel (by linarith)
          _ ≤ 2 := by norm_num
      have hsin := abs_sin_ge_half_of_abs_le_one harg_le
      rw [abs_of_nonneg (by positivity)] at hsin
      have hlin : (q (n + 1) : ℝ) * t / 2 ≤ 2 * |Real.sin ((q (n + 1) : ℝ) * t / 2)| := by
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hlin 2
      rw [mul_pow, sq_abs] at hsq
      linarith
    have hcomb :
        t ^ 2 * (κ * (Real.pi ^ 2 / 2) * ∑ n ∈ Finset.range N,
          liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2) ≤
        t ^ 2 * (2 * max C 0) := by
      have hsum_combine :
          (t ^ 2 / 4) * ∑ n ∈ Finset.range N,
            liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 ≤
          (∑ n ∈ Finset.range N,
            (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
              (2 * Real.sin (((p (n + 1) : ℝ) * t + (q (n + 1) : ℝ) * 0) / 2)) ^ 2) +
          (∑ n ∈ Finset.range N,
            (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
              (2 * Real.sin (((p (n + 1) : ℝ) * 0 + (q (n + 1) : ℝ) * t) / 2)) ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have h1n := hp_sin n hn
        have h2n := hq_sin n hn
        have hw : 0 ≤ (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 := sq_nonneg _
        dsimp [liouvilleModeNormSq]
        calc (t ^ 2 / 4) * (((p (n + 1) : ℝ) ^ 2 + (q (n + 1) : ℝ) ^ 2) *
                (1 / ((n + 1 : ℝ) ^ 2)) ^ 2)
            = (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
                (((p (n + 1) : ℝ) * t) ^ 2 / 4 + ((q (n + 1) : ℝ) * t) ^ 2 / 4) := by ring
          _ ≤ (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
                ((2 * Real.sin (((p (n + 1) : ℝ) * t + (q (n + 1) : ℝ) * 0) / 2)) ^ 2 +
                 (2 * Real.sin (((p (n + 1) : ℝ) * 0 + (q (n + 1) : ℝ) * t) / 2)) ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add h1n h2n) hw
          _ = (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
                (2 * Real.sin (((p (n + 1) : ℝ) * t + (q (n + 1) : ℝ) * 0) / 2)) ^ 2 +
              (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
                (2 * Real.sin (((p (n + 1) : ℝ) * 0 + (q (n + 1) : ℝ) * t) / 2)) ^ 2 := by ring
      have hκ_ho1 := mul_le_mul_of_nonneg_left ho1 hκ_pos.le
      have hκ_ho2 := mul_le_mul_of_nonneg_left ho2 hκ_pos.le
      calc t ^ 2 * (κ * (Real.pi ^ 2 / 2) * ∑ n ∈ Finset.range N,
              liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2)
          = κ * (2 * Real.pi ^ 2 * ((t ^ 2 / 4) * ∑ n ∈ Finset.range N,
              liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2)) := by ring
        _ ≤ κ * (2 * Real.pi ^ 2 *
              ((∑ n ∈ Finset.range N, (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
                  (2 * Real.sin (((p (n + 1) : ℝ) * t + (q (n + 1) : ℝ) * 0) / 2)) ^ 2) +
               (∑ n ∈ Finset.range N, (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
                  (2 * Real.sin (((p (n + 1) : ℝ) * 0 + (q (n + 1) : ℝ) * t) / 2)) ^ 2))) := by
              gcongr
        _ = κ * (2 * Real.pi ^ 2 * ∑ n ∈ Finset.range N,
              (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
                (2 * Real.sin (((p (n + 1) : ℝ) * t + (q (n + 1) : ℝ) * 0) / 2)) ^ 2) +
            κ * (2 * Real.pi ^ 2 * ∑ n ∈ Finset.range N,
              (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 *
                (2 * Real.sin (((p (n + 1) : ℝ) * 0 + (q (n + 1) : ℝ) * t) / 2)) ^ 2) := by ring
        _ ≤ C * (t ^ 2 + 0 ^ 2) + C * (0 ^ 2 + t ^ 2) :=
              add_le_add (hκ_ho1.trans h1) (hκ_ho2.trans h2)
        _ = t ^ 2 * (2 * C) := by ring
        _ ≤ t ^ 2 * (2 * max C 0) := by
              gcongr
              exact le_max_left C 0
    have hdiv : κ * (Real.pi ^ 2 / 2) * ∑ n ∈ Finset.range N,
        liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 ≤ 2 * max C 0 :=
      le_of_mul_le_mul_left hcomb (sq_pos_of_pos ht_pos)
    rw [le_div_iff₀' (by positivity)]
    exact hdiv
  have hsum : Summable fun n : ℕ ↦
      liouvilleModeNormSq p q (n + 1) * (1 / ((n + 1 : ℝ) ^ 2)) ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ by dsimp [liouvilleModeNormSq]; positivity) hpartial_bound
  exact liouvillePotentialU_not_H1 hq hsum

end Papers.arxiv_2610_12425
