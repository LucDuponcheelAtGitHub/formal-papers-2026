module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2608_07198.ArithAppTools
public import Papers.arxiv_2608_07198.FractionalDivisor

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Papers.arxiv_2608_07198.AnalyticKernelTools
import Papers.arxiv_2608_07198.ExpSumTools
import Papers.arxiv_2608_07198.MainMinorArcs
import Papers.arxiv_2608_07198.MajorArcs
import Papers.arxiv_2608_07198.SelbergDelangeInput

/-!
# Uniform Supremum Bounds for Fractional-Divisor Exponential Sums

Formalizes Section 5.4 and Theorem 1.6 (`thm:sup`, together with the local-factor comparison
in Remark 5.11, `rem:not-at-zero`) of Nicolas Robles, "Heath-Brown identities for fractional
powers of $\zeta$" (`arXiv:2608.07198`).

## Main declarations

- `bddAbove_norm_expSum`: Uniform boundedness of $\alpha \mapsto \|S_z(x, \alpha)\|$.
- `iSup_norm_expSum_pos`, `norm_expSum_pos_zero_eq_iSup`: Exact supremum identity at $\alpha = 0$
  for positive rational exponents $z = a/b \in (0, 1)$.
- `thm_sup_pos_asymptotic`, `thm_sup_half_asymptotic`: Selberg–Delange asymptotic for the
  positive-exponent supremum and its $z = 1/2$ specialization $x / \sqrt{\pi \log x}$.
- `one_le_iSup_norm_expSum`: Parseval lower bound $\sup_\alpha \|S_z(x, \alpha)\| \ge 1$.
- `thm_sup_neg_lower`, `thm_sup_neg_upper`: Two-sided order $\asymp_{a,b} x (\log x)^{-(1+a/b)}$
  for negative rational exponents $z = -a/b \in (-1, 0)$, proved via Dirichlet dissection into
  minor arcs (`cor_minor`) and major arcs (`thm_major`).
- `thm_sup`: Combined statement of Theorem 1.6 (`thm:sup`) parts (i) and (ii).
- `localFactor_neg_half_two`, `one_lt_abs_localFactor_neg_half_two`: Evaluation
  $g_{-1/2}(2) = 1 - 2^{3/2}$ illustrating that the negative-exponent supremum need not sit at
  $\alpha = 0$.
-/

public section

namespace Papers.arxiv_2608_07198

open Complex Finset MeasureTheory Real Set

/-! ### Auxiliary elementary bounds and Selberg–Delange at $q = 1$ -/

private lemma rat_pos_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    0 < (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) < 1 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_real : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  exact ⟨div_pos ha_pos hb_pos, (div_lt_one hb_pos).mpr hab_real⟩

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx)

private lemma exists_log_rpow_le_self {E : ℝ} (hE : 0 < E) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → (Real.log x) ^ E ≤ x := by
  set δ : ℝ := 1 / (2 * E)
  have hδ : 0 < δ := by positivity
  set K : ℝ := (δ⁻¹) ^ E
  have hK : 0 < K := by positivity
  refine ⟨max 4 (K ^ 2), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxK : K ^ 2 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlin : δ * Real.log x ≤ x ^ δ := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
    linarith [Real.add_one_le_exp (δ * Real.log x)]
  have hlog_le : Real.log x ≤ δ⁻¹ * x ^ δ := by
    have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hδ.le)
    simpa [← mul_assoc, inv_mul_cancel₀ hδ.ne'] using hmul
  have hpow : (Real.log x) ^ E ≤ K * x ^ ((1 : ℝ) / 2) := by
    calc (Real.log x) ^ E
        ≤ (δ⁻¹ * x ^ δ) ^ E := Real.rpow_le_rpow hlog_nn hlog_le hE.le
      _ = K * (x ^ δ) ^ E := Real.mul_rpow (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg hx_pos.le δ)
      _ = K * x ^ (δ * E) := by rw [← Real.rpow_mul hx_pos.le]
      _ = K * x ^ ((1 : ℝ) / 2) := by congr 2; dsimp only [δ]; field_simp [hE.ne']
  have hK_le : K ≤ x ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq hK.le).symm.trans_le (Real.sqrt_le_sqrt hxK)
  calc (Real.log x) ^ E
      ≤ K * x ^ ((1 : ℝ) / 2) := hpow
    _ ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hx_pos.le _)
    _ = x := by
        rw [← Real.rpow_add hx_pos]
        norm_num

private lemma realGeneralizedDivisor_sum_asymptotic {z : ℝ} (hz : |z| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n) -
        x * (Real.log x) ^ (z - 1) / Real.Gamma z| ≤
        C * x * (Real.log x) ^ (z - 2) := by
  obtain ⟨C, hC, _, hsd⟩ := prop_LSD (c₀ := 1 / 4) (δ := 1) (by norm_num) zero_lt_one le_rfl 1
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hL_pos : 0 < Real.log x := (one_lt_log_of_three_le hx).trans_le' zero_le_one
  have hP := lem_propertyP hz 1 le_rfl
  have hM : (3 : ℝ) ^ (1 : ℕ).primeFactors.card = 1 := by simp
  have hbound := hsd (coprimeDivisorCoeff z 1) (coprimeEulerCorrection z 1) (z : ℂ)
    ((3 : ℝ) ^ (1 : ℕ).primeFactors.card)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hz)
    (by rw [hM])
    (fun n _ ↦ by
      rw [coprimeDivisorCoeff_def, ite_eq_left_iff.mpr (fun h ↦ (h (Nat.coprime_one_right n)).elim)]
      exact norm_generalizedDivisor_le_one hz n)
    hP x hx
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coprimeDivisorCoeff z 1 n) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coprimeDivisorCoeff_def, ite_eq_left_iff.mpr (fun h ↦ (h (Nat.coprime_one_right n)).elim),
      generalizedDivisor_ofReal]
  have hG1 : coprimeEulerCorrection z 1 1 = 1 := by
    rw [coprimeEulerCorrection_def]
    simp
  have hmain : (x : ℂ) * ∑ j ∈ Finset.range 1,
      AnalyticNumberTheory.selbergDelangeMu (coprimeEulerCorrection z 1) (z : ℂ) j *
        ((Real.log x : ℂ) ^ ((z : ℂ) - 1 - (j : ℂ))) =
      ((x * (Real.log x) ^ (z - 1) / Real.Gamma z : ℝ) : ℂ) := by
    rw [Finset.range_one, Finset.sum_singleton, AnalyticNumberTheory.selbergDelangeMu_zero, hG1,
      Nat.cast_zero, sub_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hL_pos.le, Complex.Gamma_ofReal]
    push_cast
    ring
  rw [hsum, hmain, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hM, mul_one,
    Complex.ofReal_re, Nat.cast_one] at hbound
  simpa only [show z - 1 - 1 = z - 2 by ring] using hbound

/-! ### Part (i): Positivity, exact supremum at $\alpha = 0$, and asymptotic -/

/-- For every complex exponent $z$ and $x \in \mathbb{R}$, the norm of the fractional-divisor
exponential sum $\alpha \mapsto \|S_z(x, \alpha)\|$ is bounded above on $\mathbb{R}$. -/
theorem bddAbove_norm_expSum (z : ℂ) (x : ℝ) :
    BddAbove (Set.range fun α : ℝ ↦ ‖expSum z x α‖) := by
  refine ⟨∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖generalizedDivisor z n‖, ?_⟩
  rintro _ ⟨α, rfl⟩
  dsimp only
  rw [expSum_def]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor z n * CircleMethod.stdExp ((n : ℝ) * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖generalizedDivisor z n * CircleMethod.stdExp ((n : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖generalizedDivisor z n‖ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one]

private lemma norm_expSum_zero_of_pos {z : ℝ} (hz₀ : 0 < z) (x : ℝ) :
    ‖expSum (z : ℂ) x 0‖ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n := by
  rw [expSum_zero_freq]
  have hcast : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor (z : ℂ) n) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ ↦ generalizedDivisor_ofReal z n
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun n hn ↦
    (realGeneralizedDivisor_pos hz₀ (Finset.mem_Icc.mp hn).1).le

/-- For $1 \le a < b$ and $x \in \mathbb{R}$, the supremum over $\alpha \in \mathbb{R}$ of
$\|S_{a/b}(x, \alpha)\|$ equals the partial sum $\sum_{1 \le n \le x} d_{a/b}(n)$. -/
theorem iSup_norm_expSum_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (x : ℝ) :
    (⨆ α : ℝ, ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor ((a : ℝ) / (b : ℝ)) n := by
  obtain ⟨hz₀, _⟩ := rat_pos_bounds ha hab
  set z : ℝ := (a : ℝ) / (b : ℝ)
  apply le_antisymm
  · refine ciSup_le fun α ↦ ?_
    rw [expSum_def]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            generalizedDivisor (z : ℂ) n * CircleMethod.stdExp ((n : ℝ) * α)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ‖generalizedDivisor (z : ℂ) n * CircleMethod.stdExp ((n : ℝ) * α)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [norm_mul, CircleMethod.norm_stdExp, mul_one, generalizedDivisor_ofReal,
            Complex.norm_real,
            Real.norm_of_nonneg (realGeneralizedDivisor_pos hz₀ (Finset.mem_Icc.mp hn).1).le]
  · rw [← norm_expSum_zero_of_pos hz₀ x]
    exact le_ciSup (bddAbove_norm_expSum (z : ℂ) x) 0

/-- For $1 \le a < b$ and $x \in \mathbb{R}$, the supremum $\sup_\alpha \|S_{a/b}(x, \alpha)\|$ is
attained at $\alpha = 0$. -/
theorem norm_expSum_pos_zero_eq_iSup {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (x : ℝ) :
    ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x 0‖ =
      ⨆ α : ℝ, ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖ := by
  obtain ⟨hz₀, _⟩ := rat_pos_bounds ha hab
  rw [iSup_norm_expSum_pos ha hab x, norm_expSum_zero_of_pos hz₀ x]

/-- Asymptotic formula for the positive-exponent supremum $\sup_\alpha \|S_{a/b}(x, \alpha)\|$
for $1 \le a < b$ and $x \ge 3$, obtained from the Selberg–Delange expansion at $q = 1$. -/
theorem thm_sup_pos_asymptotic {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |(⨆ α : ℝ, ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖) -
        x * (Real.log x) ^ ((a : ℝ) / (b : ℝ) - 1) / Real.Gamma ((a : ℝ) / (b : ℝ))| ≤
        C * (x * (Real.log x) ^ ((a : ℝ) / (b : ℝ) - 1) / Real.Gamma ((a : ℝ) / (b : ℝ))) /
          Real.log x := by
  obtain ⟨hz₀, hz₁⟩ := rat_pos_bounds ha hab
  set z : ℝ := (a : ℝ) / (b : ℝ)
  have hz : |z| ≤ 1 := by rw [abs_of_pos hz₀]; exact hz₁.le
  obtain ⟨C, hC, hsd⟩ := realGeneralizedDivisor_sum_asymptotic hz
  have hΓ : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hz₀
  refine ⟨C * Real.Gamma z, mul_pos hC hΓ, fun x hx ↦ ?_⟩
  have hL_pos : 0 < Real.log x := (one_lt_log_of_three_le hx).trans_le' zero_le_one
  rw [iSup_norm_expSum_pos ha hab x]
  refine (hsd x hx).trans_eq ?_
  have hrpow : (Real.log x) ^ (z - 2) = (Real.log x) ^ (z - 1) / Real.log x := by
    rw [show z - 2 = (z - 1) - 1 by ring, Real.rpow_sub hL_pos, Real.rpow_one]
  rw [hrpow]
  field_simp [hΓ.ne', hL_pos.ne']

/-- Specialization of the positive-exponent supremum asymptotic to $z = 1/2$, with leading term
$x / \sqrt{\pi \log x}$. -/
theorem thm_sup_half_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |(⨆ α : ℝ, ‖expSum (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) x α‖) -
        x / Real.sqrt (Real.pi * Real.log x)| ≤
        C * (x / Real.sqrt (Real.pi * Real.log x)) / Real.log x := by
  obtain ⟨C, hC, hpos⟩ := thm_sup_pos_asymptotic (a := 1) (b := 2) le_rfl (by omega)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hL_pos : 0 < Real.log x := (one_lt_log_of_three_le hx).trans_le' zero_le_one
  have hlead : x * (Real.log x) ^ ((1 : ℝ) / (2 : ℝ) - 1) / Real.Gamma ((1 : ℝ) / (2 : ℝ)) =
      x / Real.sqrt (Real.pi * Real.log x) := by
    rw [Real.Gamma_one_half_eq, show (1 : ℝ) / (2 : ℝ) - 1 = -((1 : ℝ) / 2) by norm_num,
      Real.rpow_neg hL_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv, mul_assoc, mul_comm (Real.sqrt (Real.log x))⁻¹]
  simpa only [Nat.cast_one, Nat.cast_ofNat, hlead] using hpos x hx

/-! ### Part (ii): Parseval lower bound and negative-exponent lower bound -/

/-- Parseval lower bound $\sup_\alpha \|S_z(x, \alpha)\| \ge 1$ for every $z \in \mathbb{C}$ and
$x \ge 1$. -/
theorem one_le_iSup_norm_expSum (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ⨆ α : ℝ, ‖expSum z x α‖ := by
  set M : ℝ := ⨆ α : ℝ, ‖expSum z x α‖
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (le_ciSup (bddAbove_norm_expSum z x) 0)
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast hx)⟩
  have hsum_ge : (1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖generalizedDivisor z n‖ ^ 2 := by
    have h1 := Finset.single_le_sum (f := fun n ↦ ‖generalizedDivisor z n‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) h1_mem
    simpa [generalizedDivisor_apply_one] using h1
  have hint_le : ∫ α in (0 : ℝ)..1, ‖expSum z x α‖ ^ 2 ≤ M ^ 2 := by
    have hcont : Continuous fun α : ℝ ↦ ‖expSum z x α‖ ^ 2 :=
      (continuous_expSum z x).norm.pow 2
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hcont.intervalIntegrable 0 1) (intervalIntegrable_const (μ := MeasureTheory.volume))
      (fun α _ ↦ pow_le_pow_left₀ (norm_nonneg _) (le_ciSup (bddAbove_norm_expSum z x) α) 2)
    simpa using hmono
  have hsq : (1 : ℝ) ≤ M ^ 2 :=
    hsum_ge.trans ((integral_norm_expSum_sq z x).symm.trans_le hint_le)
  nlinarith

/-- Lower bound $\sup_\alpha \|S_{-a/b}(x, \alpha)\| \gg_{a,b} x (\log x)^{-(1+a/b)}$ for
$1 \le a < b$ and all $x \ge 3$, proved by combining Selberg–Delange at $\alpha = 0$ for large $x$
with Parseval on the remaining compact range. -/
theorem thm_sup_neg_lower {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 3 ≤ x →
      c * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) ≤
        ⨆ α : ℝ, ‖expSum ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖ := by
  obtain ⟨hr₀, hr₁⟩ := rat_pos_bounds ha hab
  set z : ℝ := -(a : ℝ) / (b : ℝ)
  have hz_eq : z = -((a : ℝ) / (b : ℝ)) := neg_div _ _
  have hz_neg : z < 0 := by linarith
  have hz_gt : -1 < z := by linarith
  have hz : |z| ≤ 1 := by rw [abs_of_neg hz_neg]; linarith
  have hΓ_ne : Real.Gamma z ≠ 0 := by
    refine Real.Gamma_ne_zero fun m hm ↦ ?_
    rcases m with _ | m
    · simp only [Nat.cast_zero, neg_zero] at hm; linarith
    · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
  have hΓ_pos : 0 < |Real.Gamma z| := abs_pos.mpr hΓ_ne
  obtain ⟨C, hC, hsd⟩ := realGeneralizedDivisor_sum_asymptotic hz
  set x₂ : ℝ := max 3 (Real.exp (2 * C * |Real.Gamma z|))
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set c : ℝ := min ((2 * |Real.Gamma z|)⁻¹) (1 / x₂)
  refine ⟨c, lt_min (by positivity) (by positivity), fun x hx ↦ ?_⟩
  have hL_gt1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hL_pos : 0 < Real.log x := by linarith
  have hexp : x * (Real.log x) ^ (z - 1) = x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) := by
    rw [show z - 1 = -(1 + (a : ℝ) / (b : ℝ)) by rw [hz_eq]; ring,
      Real.rpow_neg hL_pos.le, ← div_eq_mul_inv]
  rcases le_or_gt x₂ x with hx_big | hx_small
  · have hlog_big : 2 * C * |Real.Gamma z| ≤ Real.log x := by
      have hexp_le : Real.exp (2 * C * |Real.Gamma z|) ≤ x := (le_max_right _ _).trans hx_big
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    have hnorm0 : ‖expSum (z : ℂ) x 0‖ = |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n| := by
      rw [expSum_zero_freq]
      have hcast : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor (z : ℂ) n) =
          ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun n _ ↦ generalizedDivisor_ofReal z n
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hlead_abs : |x * (Real.log x) ^ (z - 1) / Real.Gamma z| =
        x * (Real.log x) ^ (z - 1) / |Real.Gamma z| := by
      rw [abs_div, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hL_pos.le _))]
    have herr : C * x * (Real.log x) ^ (z - 2) ≤
        x * (Real.log x) ^ (z - 1) / (2 * |Real.Gamma z|) := by
      rw [show z - 2 = (z - 1) - 1 by ring, Real.rpow_sub hL_pos, Real.rpow_one]
      have hC_div : C / Real.log x ≤ (2 * |Real.Gamma z|)⁻¹ := by
        rw [div_le_iff₀ hL_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      calc C * x * ((Real.log x) ^ (z - 1) / Real.log x)
          = (C / Real.log x) * (x * (Real.log x) ^ (z - 1)) := by ring
        _ ≤ (2 * |Real.Gamma z|)⁻¹ * (x * (Real.log x) ^ (z - 1)) :=
            mul_le_mul_of_nonneg_right hC_div
              (mul_nonneg (by linarith) (Real.rpow_nonneg hL_pos.le _))
        _ = x * (Real.log x) ^ (z - 1) / (2 * |Real.Gamma z|) := by ring
    have htri : |x * (Real.log x) ^ (z - 1) / Real.Gamma z| -
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n| ≤
        C * x * (Real.log x) ^ (z - 2) := by
      have hrev := abs_sub_abs_le_abs_sub (x * (Real.log x) ^ (z - 1) / Real.Gamma z)
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor z n)
      rw [abs_sub_comm] at hrev
      exact hrev.trans (hsd x hx)
    have hlow0 : (2 * |Real.Gamma z|)⁻¹ * (x * (Real.log x) ^ (z - 1)) ≤
        ‖expSum (z : ℂ) x 0‖ := by
      rw [hnorm0]
      rw [hlead_abs] at htri
      have hhalf : x * (Real.log x) ^ (z - 1) / |Real.Gamma z| -
          x * (Real.log x) ^ (z - 1) / (2 * |Real.Gamma z|) =
          (2 * |Real.Gamma z|)⁻¹ * (x * (Real.log x) ^ (z - 1)) := by
        field_simp [hΓ_pos.ne']
        ring
      linarith
    calc c * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)))
        ≤ (2 * |Real.Gamma z|)⁻¹ * (x * (Real.log x) ^ (z - 1)) := by
          rw [← hexp]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _)
            (mul_nonneg (by linarith) (Real.rpow_nonneg hL_pos.le _))
      _ ≤ ‖expSum (z : ℂ) x 0‖ := hlow0
      _ ≤ ⨆ α : ℝ, ‖expSum (z : ℂ) x α‖ := le_ciSup (bddAbove_norm_expSum (z : ℂ) x) 0
  · have hpow_ge1 : (1 : ℝ) ≤ (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) :=
      Real.one_le_rpow hL_gt1.le (by linarith)
    have hfrac_le : x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) ≤ x₂ :=
      (div_le_self (by linarith) hpow_ge1).trans hx_small.le
    calc c * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)))
        ≤ (1 / x₂) * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _)
            (div_nonneg (by linarith) (Real.rpow_nonneg hL_pos.le _))
      _ ≤ (1 / x₂) * x₂ := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = 1 := by field_simp [hx₂_pos.ne']
      _ ≤ ⨆ α : ℝ, ‖expSum (z : ℂ) x α‖ := one_le_iSup_norm_expSum (z : ℂ) (by linarith)

/-! ### Part (ii): Dirichlet dissection and negative-exponent upper bound -/

/-- Upper bound $\sup_\alpha \|S_{-a/b}(x, \alpha)\| \ll_{a,b} x (\log x)^{-(1+a/b)}$ for
$1 \le a < b$ and all $x \ge 3$, proved by Dirichlet's approximation theorem together with the
minor-arc bound (`cor_minor`) and the major-arc expansion (`thm_major`). -/
theorem thm_sup_neg_upper {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      (⨆ α : ℝ, ‖expSum ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖) ≤
        C * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) := by
  obtain ⟨hr₀, hr₁⟩ := rat_pos_bounds ha hab
  set z : ℝ := -(a : ℝ) / (b : ℝ)
  have hz_eq : z = -((a : ℝ) / (b : ℝ)) := neg_div _ _
  have hz_neg : z < 0 := by linarith
  have hz_gt : -1 < z := by linarith
  have hz0 : 0 < |z| := abs_pos.mpr hz_neg.ne
  have hz1 : |z| < 1 := by rw [abs_of_neg hz_neg]; linarith
  set B : ℝ := 4 + 2 * mainLogExp a b
  have hB : 0 < B := by linarith [mainLogExp_pos a b]
  set J : ℕ := Nat.ceil (2 * B + 2)
  have hJ_real : 2 * B + 2 ≤ (J : ℝ) := Nat.le_ceil _
  have hJ : 1 ≤ J := by
    have h0 : (0 : ℝ) < (J : ℝ) := by linarith
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp h0)
  obtain ⟨x₀, M_min, hx₀, hM_min, hminor⟩ := cor_minor ha hab (A := 2) (by norm_num)
  obtain ⟨C_maj, hC_maj, hmajor⟩ := thm_major hz0 hz1 hB J hJ
  choose C_lam hC_lam_pos hC_lam_bd using fun j : ℕ ↦
    exists_norm_majorArcCoeff_le hz1 j (ε := 1 / 2) (by norm_num)
  choose C_W hC_W_pos hC_W_bd using fun j : ℕ ↦
    exists_norm_logOscIntegral_le_all (w := z - 1 - (j : ℝ)) (by
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith)
  obtain ⟨X_pow, hX_pow4, hpow_le⟩ := exists_log_rpow_le_self (E := 2 * B) (by linarith)
  set x₁ : ℝ := max x₀ X_pow
  have hx₁4 : 4 ≤ x₁ := hX_pow4.trans (le_max_right _ _)
  have hLx₁_pos : 0 < Real.log x₁ := Real.log_pos (by linarith)
  set C_main : ℝ := ∑ j ∈ Finset.range J, C_lam j * C_W j
  have hC_main_nn : 0 ≤ C_main :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC_lam_pos j).le (hC_W_pos j).le
  set C_comp : ℝ := (Real.log x₁) ^ (1 + (a : ℝ) / (b : ℝ))
  have hC_comp_pos : 0 < C_comp := Real.rpow_pos_of_pos hLx₁_pos _
  set C : ℝ := max (max M_min (C_maj + C_main)) C_comp
  refine ⟨C, lt_of_lt_of_le hC_comp_pos (le_max_right _ _), fun x hx ↦ ?_⟩
  have hL_gt1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hL_pos : 0 < Real.log x := by linarith
  have hexp : x * (Real.log x) ^ (z - 1) = x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) := by
    rw [show z - 1 = -(1 + (a : ℝ) / (b : ℝ)) by rw [hz_eq]; ring,
      Real.rpow_neg hL_pos.le, ← div_eq_mul_inv]
  have htarget_nn : 0 ≤ x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) :=
    div_nonneg (by linarith) (Real.rpow_nonneg hL_pos.le _)
  refine ciSup_le fun α ↦ ?_
  rcases le_or_gt x₁ x with hx_big | hx_small
  · have hx4 : 4 ≤ x := hx₁4.trans hx_big
    have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx_big
    have hx_pow : (Real.log x) ^ (2 * B) ≤ x := hpow_le x ((le_max_right _ _).trans hx_big)
    set Q : ℝ := x / (Real.log x) ^ B
    have hLB_pos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hL_pos B
    have hLB_ge1 : (1 : ℝ) ≤ (Real.log x) ^ B := Real.one_le_rpow hL_gt1.le hB.le
    have hLB_le_Q : (Real.log x) ^ B ≤ Q := by
      dsimp only [Q]
      rw [le_div_iff₀ hLB_pos, ← Real.rpow_add hL_pos, show B + B = 2 * B by ring]
      exact hx_pow
    have hQ1 : 1 ≤ Q := hLB_ge1.trans hLB_le_Q
    obtain ⟨r, q, hq1, hqQ, hcop, happrox1, happrox2⟩ := exists_coprime_rat_approx α hQ1
    rcases lt_or_ge ((Real.log x) ^ B) (q : ℝ) with hq_minor | hq_major
    · -- Case 1: minor arcs `(log x)^B < q ≤ Q`
      have hB_eq : 2 * (2 : ℝ) + 2 * mainLogExp a b = B := by dsimp only [B]; ring
      have hmin := (hminor x α r q hx_x₀ hq1 hcop happrox2
        (by rw [hB_eq]; exact hq_minor.le)
        (by rw [hB_eq]; exact hqQ)).2
      have hlog_cmp : (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) ≤ (Real.log x) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
      have hdiv_le : x / (Real.log x) ^ (2 : ℝ) ≤ x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hL_pos _) hlog_cmp
      calc ‖expSum (z : ℂ) x α‖
          ≤ M_min * x / (Real.log x) ^ (2 : ℝ) := hmin
        _ = M_min * (x / (Real.log x) ^ (2 : ℝ)) := by ring
        _ ≤ M_min * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le hM_min.le
        _ ≤ C * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) htarget_nn
    · -- Case 2: major arcs `q ≤ (log x)^B`
      set β : ℝ := α - (r : ℝ) / (q : ℝ)
      have hα_eq : (r : ℝ) / (q : ℝ) + β = α := by dsimp only [β]; ring
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
      have hβ : |β| ≤ (Real.log x) ^ B / x := by
        have h1 : |β| ≤ 1 / ((q : ℝ) * Q) := happrox1
        have h2 : 1 / ((q : ℝ) * Q) ≤ 1 / Q :=
          one_div_le_one_div_of_le (by linarith) (by nlinarith)
        have h3 : 1 / Q = (Real.log x) ^ B / x := by
          dsimp only [Q]; rw [one_div_div]
        exact (h1.trans h2).trans_eq h3
      have hmaj := hmajor x β r q hx hq1 hq_major hcop hβ
      rw [hα_eq] at hmaj
      have herr_le : C_maj * x * (Real.log x) ^ (-(J : ℝ) - 1 + z + 2 * B) ≤
          C_maj * (x * (Real.log x) ^ (z - 1)) := by
        have hpow : (Real.log x) ^ (-(J : ℝ) - 1 + z + 2 * B) ≤ (Real.log x) ^ (z - 1) :=
          Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
        calc C_maj * x * (Real.log x) ^ (-(J : ℝ) - 1 + z + 2 * B)
            ≤ C_maj * x * (Real.log x) ^ (z - 1) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hC_maj.le (by linarith))
          _ = C_maj * (x * (Real.log x) ^ (z - 1)) := by ring
      have hmain_le : ‖∑ j ∈ Finset.range J,
          majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖ ≤
          C_main * (x * (Real.log x) ^ (z - 1)) := by
        calc ‖∑ j ∈ Finset.range J,
                majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖
            ≤ ∑ j ∈ Finset.range J,
                ‖majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range J, (C_lam j * C_W j) * (x * (Real.log x) ^ (z - 1)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul]
              have hlam : ‖majorArcCoeff z q j‖ ≤ C_lam j := by
                have hqpow : (q : ℝ) ^ (-(1 : ℝ) + 1 / 2) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by norm_num)
                calc ‖majorArcCoeff z q j‖
                    ≤ C_lam j * (q : ℝ) ^ (-(1 : ℝ) + 1 / 2) := hC_lam_bd j q hq1
                  _ ≤ C_lam j * 1 := mul_le_mul_of_nonneg_left hqpow (hC_lam_pos j).le
                  _ = C_lam j := mul_one _
              have hW : ‖logOscIntegral (z - 1 - (j : ℝ)) x β‖ ≤
                  C_W j * (x * (Real.log x) ^ (z - 1)) := by
                have hpow : (Real.log x) ^ (z - 1 - (j : ℝ)) ≤ (Real.log x) ^ (z - 1) :=
                  Real.rpow_le_rpow_of_exponent_le hL_gt1.le
                    (by linarith [Nat.cast_nonneg (α := ℝ) j])
                calc ‖logOscIntegral (z - 1 - (j : ℝ)) x β‖
                    ≤ C_W j * x * (Real.log x) ^ (z - 1 - (j : ℝ)) := hC_W_bd j x hx4 β
                  _ ≤ C_W j * x * (Real.log x) ^ (z - 1) :=
                      mul_le_mul_of_nonneg_left hpow (mul_nonneg (hC_W_pos j).le (by linarith))
                  _ = C_W j * (x * (Real.log x) ^ (z - 1)) := by ring
              calc ‖majorArcCoeff z q j‖ * ‖logOscIntegral (z - 1 - (j : ℝ)) x β‖
                  ≤ C_lam j * (C_W j * (x * (Real.log x) ^ (z - 1))) :=
                    mul_le_mul hlam hW (norm_nonneg _) (hC_lam_pos j).le
                _ = (C_lam j * C_W j) * (x * (Real.log x) ^ (z - 1)) := by ring
          _ = C_main * (x * (Real.log x) ^ (z - 1)) := by rw [← Finset.sum_mul]
      have htri : ‖expSum (z : ℂ) x α‖ ≤
          ‖expSum (z : ℂ) x α - ∑ j ∈ Finset.range J,
            majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖ +
          ‖∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖ :=
        norm_le_norm_sub_add _ _
      calc ‖expSum (z : ℂ) x α‖
          ≤ (C_maj + C_main) * (x * (Real.log x) ^ (z - 1)) := by
            linarith [hmaj.trans herr_le, hmain_le, htri]
        _ = (C_maj + C_main) * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) := by rw [hexp]
        _ ≤ C * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) htarget_nn
  · -- Compact range `3 ≤ x < x₁`
    have hlog_le : (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) ≤ C_comp :=
      Real.rpow_le_rpow hL_pos.le (Real.log_le_log (by linarith) hx_small.le) (by linarith)
    have htriv : ‖expSum (z : ℂ) x α‖ ≤ x :=
      (norm_expSum_le_of_abs_le_one hz1.le x α).trans (Nat.floor_le (by linarith))
    have hx_eq : x = (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) *
        (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) := by
      have hpow_ne : (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hL_pos _).ne'
      field_simp [hpow_ne]
    calc ‖expSum (z : ℂ) x α‖
        ≤ (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)) *
            (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) := htriv.trans_eq hx_eq
      _ ≤ C_comp * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) :=
          mul_le_mul_of_nonneg_right hlog_le htarget_nn
      _ ≤ C * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) htarget_nn

/-! ### Combined supremum theorem and negative-exponent local-factor comparison -/

/-- Uniform supremum estimates for the fractional-divisor exponential sums $S_{\pm a/b}(x, \alpha)$
with $1 \le a < b$: exact attainment at $\alpha = 0$ and Selberg–Delange asymptotic for $z = a/b$,
and two-sided order $\asymp_{a,b} x (\log x)^{-(1+a/b)}$ for $z = -a/b$. -/
theorem thm_sup {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (∀ x : ℝ, 1 ≤ x →
      (⨆ α : ℝ, ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, realGeneralizedDivisor ((a : ℝ) / (b : ℝ)) n ∧
      ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x 0‖ =
        ⨆ α : ℝ, ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |(⨆ α : ℝ, ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖) -
        x * (Real.log x) ^ ((a : ℝ) / (b : ℝ) - 1) / Real.Gamma ((a : ℝ) / (b : ℝ))| ≤
        C * (x * (Real.log x) ^ ((a : ℝ) / (b : ℝ) - 1) / Real.Gamma ((a : ℝ) / (b : ℝ))) /
          Real.log x) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      c * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ))) ≤
        (⨆ α : ℝ, ‖expSum ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖) ∧
      (⨆ α : ℝ, ‖expSum ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖) ≤
        C * (x / (Real.log x) ^ (1 + (a : ℝ) / (b : ℝ)))) := by
  refine ⟨fun x _ ↦ ⟨iSup_norm_expSum_pos ha hab x, norm_expSum_pos_zero_eq_iSup ha hab x⟩,
    thm_sup_pos_asymptotic ha hab, ?_⟩
  obtain ⟨c, hc, hlow⟩ := thm_sup_neg_lower ha hab
  obtain ⟨C, hC, hup⟩ := thm_sup_neg_upper ha hab
  exact ⟨c, C, hc, hC, fun x hx ↦ ⟨hlow x hx, hup x hx⟩⟩

/-- Evaluation $g_{-1/2}(2) = 1 - 2^{3/2}$ of the major-arc local factor at $q = 2$. -/
theorem localFactor_neg_half_two :
    localFactor (-(1 : ℝ) / 2) 2 = 1 - (2 : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [localFactor_prime (by norm_num) Nat.prime_two]
  have h12 : (1 - (1 : ℝ) / (2 : ℝ)) ^ (-(1 : ℝ) / 2 - 1) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (1 : ℝ) - 1 / (2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      show -(1 : ℝ) / 2 - 1 = -((3 : ℝ) / 2) by norm_num,
      Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  rw [Nat.cast_ofNat, h12]

/-- The major-arc local factor at $q = 2$ for $z = -1/2$ satisfies
$|g_{-1/2}(2)| > 1 = g_{-1/2}(1)$, showing that the leading major-arc amplitude at $\alpha = 1/2$
exceeds that at $\alpha = 0$. -/
theorem one_lt_abs_localFactor_neg_half_two : 1 < |localFactor (-(1 : ℝ) / 2) 2| := by
  rw [localFactor_neg_half_two]
  have h2lt : (2 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    have hsq : ((2 : ℝ)) ^ (2 : ℕ) < ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) := by
      rw [← Real.rpow_mul_natCast zero_le_two]
      norm_num
    nlinarith [Real.rpow_nonneg zero_le_two ((3 : ℝ) / 2)]
  rw [abs_of_neg (by linarith)]
  linarith

end Papers.arxiv_2608_07198
