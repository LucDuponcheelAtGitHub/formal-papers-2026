module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2606_11011.GeneratingFunctions
public import Papers.arxiv_2606_11011.BivariateSeries
import Mathlib.Algebra.Polynomial.Roots

/-!
# Interval-Restricted Weighted Partitions: Analytic Proof of the Master Identity

Analytic closed forms for the bivariate generating functions $\mathcal{A}(z, q)$ and
$\mathcal{B}(z, q)$, the bivariate master identity in both convergent analytic and formal power
series forms, and the $z = -1$ signed generating function identity and coefficient recurrence
from Sections 1 and 2 of Andrews, El Bachraoui, Dhar, Goswami, and Li (arXiv:2606.11011).

## Main declarations

* **Analytic closed forms and bivariate master identity**: `mainTheorem_calA`,
  `mainTheorem_calB_reg`, `mainTheorem_calB`, `mainTheorem_master_analytic`,
  `mainTheorem_master_formal`, `mainTheorem_master_formal_inv`.
* **Signed $z = -1$ specialization and recurrence**: `weighted_relation_analytic`,
  `weighted_relation_formal`, `weighted_relation_formal_inv`, `weighted_relation_coeff`.

## Source correspondence

* Section 1 (Eqs. (1.6)--(1.10) of arXiv:2606.11011):
  `mainTheorem_calA`, `mainTheorem_calB_reg`, `mainTheorem_calB`, `mainTheorem_master_analytic`,
  `mainTheorem_master_formal`, `mainTheorem_master_formal_inv`, `weighted_relation_analytic`,
  `weighted_relation_formal`, `weighted_relation_formal_inv`, `weighted_relation_coeff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Local norm and nonvanishing helpers -/

section AnalyticHelpers

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_sq_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma norm_pow_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {d : ℕ} (hd : d ≠ 0) : ‖q ^ d‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd

private lemma one_sub_pow_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {d : ℕ} (hd : d ≠ 0) :
    1 - q ^ d ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ (norm_pow_lt_one hq hd).ne' (by rw [← h, norm_one])

private lemma one_sub_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : 1 - q ≠ 0 := by
  simpa using one_sub_pow_ne_zero hq one_ne_zero

private lemma one_add_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : 1 + q ≠ 0 := fun h ↦ by
  have hlt := hq; rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma norm_zq_sq_lt_one {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    ‖z * q ^ 2‖ < 1 := by
  rw [sq, ← mul_assoc, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hq.le).trans_lt hzq

private lemma mul_pow_sq_ne_one_of_zq_sq {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1)
    {m : ℕ} (hm : 2 ≤ m) (j : ℕ) : z * q ^ m * (q ^ 2) ^ j ≠ 1 := fun h ↦ by
  have hlt : ‖z * q ^ m * (q ^ 2) ^ j‖ < 1 := by
    rw [show z * q ^ m * (q ^ 2) ^ j = (z * q ^ 2) * q ^ (m - 2 + 2 * j) by
      rw [← pow_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega,
      norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq2
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma neg_z_odd_ne_one {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : -z * q ^ m * (q ^ 2) ^ j ≠ 1 := fun h ↦ by
  have hlt : ‖-z * q ^ m * (q ^ 2) ^ j‖ < 1 := by
    have hexp : -z * q ^ m * (q ^ 2) ^ j = -(z * q) * q ^ (m - 1 + 2 * j) := by
      have hm_eq : m = 1 + (m - 1) := by omega
      calc -z * q ^ m * (q ^ 2) ^ j = -z * q ^ (1 + (m - 1)) * q ^ (2 * j) := by
            rw [← hm_eq, pow_mul]
        _ = -z * (q * q ^ (m - 1)) * q ^ (2 * j) := by rw [pow_add, pow_one]
        _ = -(z * q) * (q ^ (m - 1) * q ^ (2 * j)) := by ring
        _ = -(z * q) * q ^ (m - 1 + 2 * j) := by rw [pow_add]
    rw [hexp, norm_mul, norm_neg, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma neg_zq_ne_one {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (j : ℕ) :
    -z * q * (q ^ 2) ^ j ≠ 1 := by
  simpa using neg_z_odd_ne_one hq hzq (le_refl 1) j

private lemma one_sub_neg_zq_pow_sq (z q : 𝕜) (k : ℕ) :
    1 - -z * q * (q ^ 2) ^ k = 1 + z * q ^ (2 * k + 1) := by
  rw [← pow_mul, pow_succ q (2 * k)]; ring

private lemma summable_norm_mul_pow_of_tendsto {f : ℕ → 𝕜} {L q : 𝕜}
    (hq : ‖q‖ < 1) (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
    Summable fun n : ℕ ↦ ‖f n * q ^ n‖ := by
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖L‖ + 1)) ?_
  filter_upwards [hf.eventually (Metric.ball_mem_nhds L one_pos)] with n hn
  rw [dist_eq_norm] at hn; rw [norm_norm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_le_norm_sub_add (f n) L])
    (pow_nonneg (norm_nonneg q) n)

end AnalyticHelpers

/-! ### Analytic closed forms and bivariate master identity (eqs. (1.4)–(1.6)) -/

section AnalyticClosedForms

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma summable_norm_qPochhammer_ratio {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ j : ℕ, b * (q ^ 2) ^ j ≠ 1) :
    Summable fun n : ℕ ↦
      ‖TauCeti.qPochhammer a (q ^ 2) n * q ^ n / TauCeti.qPochhammer b (q ^ 2) n‖ := by
  have hq2 := norm_sq_lt_one hq
  refine (summable_norm_mul_pow_of_tendsto hq
    ((TauCeti.tendsto_qPochhammer hq2 a).div (TauCeti.tendsto_qPochhammer hq2 b)
      (TauCeti.qPochhammerInf_ne_zero hq2 hb))).congr fun n ↦ ?_
  change ‖TauCeti.qPochhammer a (q ^ 2) n / TauCeti.qPochhammer b (q ^ 2) n * q ^ n‖ = _
  rw [div_mul_eq_mul_div]

private lemma qPochhammer_ne_zero_of_forall {b p : 𝕜} (hp : ‖p‖ < 1)
    (hb : ∀ j : ℕ, b * p ^ j ≠ 1) (n : ℕ) : TauCeti.qPochhammer b p n ≠ 0 := by
  have hinf := TauCeti.qPochhammerInf_ne_zero hp hb
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hp b n] at hinf
  exact left_ne_zero_of_mul hinf

private lemma qPochhammerInf_shift_neg_odd {z q : 𝕜} (hq2 : ‖q ^ 2‖ < 1) (j : ℕ) :
    TauCeti.qPochhammerInf (-z * q ^ (2 * j + 1)) (q ^ 2) =
      (1 + z * q ^ (2 * j + 1)) * TauCeti.qPochhammerInf (-z * q ^ (2 * j + 3)) (q ^ 2) := by
  have h := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-z * q ^ (2 * j + 1))
  have h1 : 1 - -z * q ^ (2 * j + 1) = 1 + z * q ^ (2 * j + 1) := by ring
  have h2 : -z * q ^ (2 * j + 1) * q ^ 2 = -z * q ^ (2 * j + 3) := by rw [mul_assoc, ← pow_add]
  rwa [h1, h2] at h

private lemma exists_bound_inv_qPochhammer {a p : 𝕜} (hp : ‖p‖ < 1)
    (ha : TauCeti.qPochhammerInf a p ≠ 0) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖(TauCeti.qPochhammer a p n)⁻¹‖ ≤ C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((TauCeti.tendsto_qPochhammer hp a).inv₀ ha).eventually
      (Metric.ball_mem_nhds (TauCeti.qPochhammerInf a p)⁻¹ one_pos))
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun n ↦ ‖(TauCeti.qPochhammer a p n)⁻¹‖
  refine ⟨max M (‖(TauCeti.qPochhammerInf a p)⁻¹‖ + 1) + 1, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · linarith [Finset.le_sup' (f := fun j ↦ ‖(TauCeti.qPochhammer a p j)⁻¹‖)
      (Finset.mem_range.mpr hn), le_max_left M (‖(TauCeti.qPochhammerInf a p)⁻¹‖ + 1)]
  · have hball := hN n (by omega); rw [dist_eq_norm] at hball
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammer a p n)⁻¹ (TauCeti.qPochhammerInf a p)⁻¹,
      le_max_right M (‖(TauCeti.qPochhammerInf a p)⁻¹‖ + 1)]

omit [CompleteSpace 𝕜] in
private lemma norm_inv_qPochhammer_shift_bound {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    ∃ C > (0 : ℝ), ∀ (j n : ℕ),
      ‖(TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) n)⁻¹‖ ≤ C := by
  have hq2r : ‖(‖q‖ ^ 2 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  set r := ‖z * q‖
  have hzr : ‖r‖ < 1 := by simpa [r, Real.norm_of_nonneg (norm_nonneg _)] using hzq
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_inv_qPochhammer hq2r
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2r hzr)
  refine ⟨C, hC_pos, fun j n ↦ ?_⟩
  have hw : ‖-z * q ^ (2 * j + 1)‖ ≤ r := by
    dsimp [r]
    rw [show -z * q ^ (2 * j + 1) = -(z * q) * q ^ (2 * j) by
      rw [_root_.pow_succ', neg_mul, neg_mul, mul_assoc], norm_mul, norm_neg, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hle : TauCeti.qPochhammer r (‖q‖ ^ 2) n ≤
      ‖TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) n‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, norm_mul]
      have h1 : 0 ≤ 1 - r * (‖q‖ ^ 2) ^ n := by
        have hk : r * (‖q‖ ^ 2) ^ n ≤ r :=
          mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le))
        linarith [show r < 1 from hzq]
      have h2 : 1 - r * (‖q‖ ^ 2) ^ n ≤ ‖1 - -z * q ^ (2 * j + 1) * (q ^ 2) ^ n‖ := by
        have hlt : ‖-z * q ^ (2 * j + 1) * (q ^ 2) ^ n‖ ≤ r * (‖q‖ ^ 2) ^ n := by
          rw [norm_mul, norm_pow, norm_pow]; gcongr
        linarith [norm_le_norm_sub_add (1 : 𝕜) (-z * q ^ (2 * j + 1) * (q ^ 2) ^ n),
          norm_one (α := 𝕜)]
      exact mul_le_mul ih h2 h1 (norm_nonneg _)
  have hpos : 0 < TauCeti.qPochhammer r (‖q‖ ^ 2) n :=
    TauCeti.qPochhammer_pos hzq (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le) n
  rw [norm_inv]
  have hC' := hC n
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hC'
  exact (inv_anti₀ hpos hle).trans hC'

private def triangleEquiv : (Σ k : ℕ, {j : ℕ // j ∈ Finset.Icc 1 (k + 1)}) ≃ ℕ × ℕ where
  toFun p := (p.2.1 - 1, p.1 + 1 - p.2.1)
  invFun jm := ⟨jm.1 + jm.2, ⟨jm.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨j, hj⟩⟩; have := Finset.mem_Icc.mp hj; ext <;> dsimp <;> omega
  right_inv jm := Prod.ext (by dsimp) (by dsimp; omega)

private lemma triangleEquiv_fst (k : ℕ) (j : {j : ℕ // j ∈ Finset.Icc 1 (k + 1)}) :
    (triangleEquiv ⟨k, j⟩).1 = j.1 - 1 := rfl

private lemma triangleEquiv_snd (k : ℕ) (j : {j : ℕ // j ∈ Finset.Icc 1 (k + 1)}) :
    (triangleEquiv ⟨k, j⟩).2 = k + 1 - j.1 := rfl

omit [CompleteSpace 𝕜] in
private lemma triangle_row_eq {z q : 𝕜} (e top k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (k + 1),
        q ^ (2 * k + j + 1) *
          (TauCeti.qPochhammer (z * q ^ (2 * (j - 1) + e)) (q ^ 2) (k + 1 - j + top) /
            TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1))) =
      ∑ j : {j : ℕ // j ∈ Finset.Icc 1 (k + 1)},
        (Function.uncurry (fun j m : ℕ ↦
          q ^ (3 * j + 2 * m + 2) *
            (TauCeti.qPochhammer (z * q ^ (2 * j + e)) (q ^ 2) (m + top) /
              TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) ∘
          triangleEquiv) ⟨k, j⟩ := by
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := Finset.mem_Icc.mp j.2
  simp only [Function.comp_def, Function.uncurry, triangleEquiv_fst, triangleEquiv_snd]
  rw [show 2 * k + j.1 + 1 = 3 * (j.1 - 1) + 2 * (k + 1 - j.1) + 2 by omega,
    show 2 * j.1 - 1 = 2 * (j.1 - 1) + 1 by omega]

private lemma summable_double_triangle {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (e top : ℕ) :
    Summable (Function.uncurry fun j m : ℕ ↦
      q ^ (3 * j + 2 * m + 2) *
        (TauCeti.qPochhammer (z * q ^ (2 * j + e)) (q ^ 2) (m + top) /
          TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) := by
  have hq2 := norm_sq_lt_one hq
  have hq2_real : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq3 : ‖q‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by decide)
  obtain ⟨C, hC_pos, hC⟩ := norm_inv_qPochhammer_shift_bound hq hzq
  let K : ℝ := ‖q‖ ^ 2 * Real.exp (‖z * q ^ e‖ / (1 - ‖q ^ 2‖)) * C
  have hdom : Summable fun p : ℕ × ℕ ↦ (K * (‖q‖ ^ 3) ^ p.1) * (1 * (‖q‖ ^ 2) ^ p.2) :=
    ((summable_geometric_of_lt_one (by positivity) hq3).mul_left K).mul_of_nonneg
      ((summable_geometric_of_lt_one (by positivity) hq2_real).mul_left 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_norm_bounded hdom fun p ↦ ?_
  change ‖q ^ (3 * p.1 + 2 * p.2 + 2) * _‖ ≤ _
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow,
    show 3 * p.1 + 2 * p.2 + 2 = 2 + 3 * p.1 + 2 * p.2 by omega,
    pow_add, pow_add, pow_mul, pow_mul]
  have hnum : ‖TauCeti.qPochhammer (z * q ^ (2 * p.1 + e)) (q ^ 2) (p.2 + top)‖ ≤
      Real.exp (‖z * q ^ e‖ / (1 - ‖q ^ 2‖)) := by
    refine (QCalculus.norm_qPochhammer_le_exp _ hq2 (p.2 + top)).trans (Real.exp_le_exp.mpr ?_)
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq2).le
    rw [show z * q ^ (2 * p.1 + e) = (z * q ^ e) * q ^ (2 * p.1) by
      rw [mul_assoc, ← pow_add, add_comm], norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hden := hC p.1 (p.2 + 1)
  calc ‖q‖ ^ 2 * (‖q‖ ^ 3) ^ p.1 * (‖q‖ ^ 2) ^ p.2 *
        (‖TauCeti.qPochhammer (z * q ^ (2 * p.1 + e)) (q ^ 2) (p.2 + top)‖ *
          ‖(TauCeti.qPochhammer (-z * q ^ (2 * p.1 + 1)) (q ^ 2) (p.2 + 1))⁻¹‖)
      ≤ ‖q‖ ^ 2 * (‖q‖ ^ 3) ^ p.1 * (‖q‖ ^ 2) ^ p.2 *
          (Real.exp (‖z * q ^ e‖ / (1 - ‖q ^ 2‖)) * C) := by gcongr
    _ = (K * (‖q‖ ^ 3) ^ p.1) * (1 * (‖q‖ ^ 2) ^ p.2) := by dsimp only [K]; ring

private lemma summable_single_head {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (e top : ℕ) :
    Summable fun k : ℕ ↦ q ^ (2 * (k + 1)) *
      (TauCeti.qPochhammer (z * q ^ e) (q ^ 2) (k + top) /
        TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)) := by
  have hq2 := norm_sq_lt_one hq
  have hq2_real : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨C, hC_pos, hC⟩ := norm_inv_qPochhammer_shift_bound hq hzq
  let K : ℝ := ‖q‖ ^ 2 * Real.exp (‖z * q ^ e‖ / (1 - ‖q ^ 2‖)) * C
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hq2_real).mul_left K) fun k ↦ ?_
  rw [div_eq_mul_inv, show 2 * (k + 1) = 2 + 2 * k by ring, pow_add, pow_mul,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have hnum := QCalculus.norm_qPochhammer_le_exp (z * q ^ e) hq2 (k + top)
  have hden := hC 0 (k + 1)
  simp only [mul_zero, zero_add, pow_one] at hden
  calc ‖q‖ ^ 2 * (‖q‖ ^ 2) ^ k *
        (‖TauCeti.qPochhammer (z * q ^ e) (q ^ 2) (k + top)‖ *
          ‖(TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1))⁻¹‖)
      ≤ ‖q‖ ^ 2 * (‖q‖ ^ 2) ^ k *
          (Real.exp (‖z * q ^ e‖ / (1 - ‖q ^ 2‖)) * C) := by gcongr
    _ = K * (‖q‖ ^ 2) ^ k := by dsimp only [K]; ring

private lemma tsum_triangle_swap {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (e top : ℕ) :
    (∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (k + 1),
        q ^ (2 * k + j + 1) *
          (TauCeti.qPochhammer (z * q ^ (2 * (j - 1) + e)) (q ^ 2) (k + 1 - j + top) /
            TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1))) =
      ∑' j : ℕ, ∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
        (TauCeti.qPochhammer (z * q ^ (2 * j + e)) (q ^ 2) (m + top) /
          TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1)) := by
  let G : ℕ → ℕ → 𝕜 := fun j m ↦
    q ^ (3 * j + 2 * m + 2) *
      (TauCeti.qPochhammer (z * q ^ (2 * j + e)) (q ^ 2) (m + top) /
        TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))
  have hG_sum : Summable (Function.uncurry G) := summable_double_triangle hq hzq e top
  have hsig_sum : Summable (Function.uncurry G ∘ triangleEquiv) :=
    triangleEquiv.summable_iff.mpr hG_sum
  calc _ = ∑' k : ℕ, ∑' j : {j : ℕ // j ∈ Finset.Icc 1 (k + 1)},
             (Function.uncurry G ∘ triangleEquiv) ⟨k, j⟩ :=
        tsum_congr fun k ↦ (triangle_row_eq e top k).trans (tsum_fintype _).symm
    _ = ∑' p : (Σ k : ℕ, {j : ℕ // j ∈ Finset.Icc 1 (k + 1)}),
          Function.uncurry G (triangleEquiv p) :=
        (hsig_sum.tsum_sigma' fun _ ↦ Summable.of_finite).symm
    _ = ∑' p : ℕ × ℕ, Function.uncurry G p := triangleEquiv.tsum_eq (Function.uncurry G)
    _ = _ := hG_sum.tsum_prod' fun _ ↦ hG_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2

private lemma summable_triangle_row {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (e top : ℕ) :
    Summable fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 (k + 1),
      q ^ (2 * k + j + 1) *
        (TauCeti.qPochhammer (z * q ^ (2 * (j - 1) + e)) (q ^ 2) (k + 1 - j + top) /
          TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1)) := by
  let G : ℕ → ℕ → 𝕜 := fun j m ↦
    q ^ (3 * j + 2 * m + 2) *
      (TauCeti.qPochhammer (z * q ^ (2 * j + e)) (q ^ 2) (m + top) /
        TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))
  have hsig_sum : Summable (Function.uncurry G ∘ triangleEquiv) :=
    triangleEquiv.summable_iff.mpr (summable_double_triangle hq hzq e top)
  have hfib : ∀ k : ℕ, HasSum (fun j : {j : ℕ // j ∈ Finset.Icc 1 (k + 1)} ↦
      (Function.uncurry G ∘ triangleEquiv) ⟨k, j⟩)
      (∑ j : {j : ℕ // j ∈ Finset.Icc 1 (k + 1)},
        (Function.uncurry G ∘ triangleEquiv) ⟨k, j⟩) :=
    fun _ ↦ hasSum_fintype _
  exact (hsig_sum.hasSum.sigma hfib).summable.congr fun k ↦ (triangle_row_eq e top k).symm

private lemma asv_step_shifted {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (hz0 : z ≠ 0)
    (hq0 : q ≠ 0) (j : ℕ) :
    (∑' m : ℕ, TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m /
        TauCeti.qPochhammer (-z * q ^ (2 * j + 3)) (q ^ 2) m * (q ^ 2) ^ m) =
      -TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2) /
          (z * q ^ (2 * j + 1) * (1 + q) *
            TauCeti.qPochhammerInf (-z * q ^ (2 * j + 3)) (q ^ 2)) +
        (1 + z * q ^ (2 * j + 1)) / (z * q ^ (2 * j + 1) * (1 + q)) := by
  have hq2 := norm_sq_lt_one hq
  have h1q := one_add_ne_zero hq
  set a := z * q ^ (2 * j + 2)
  set b := -z * q ^ (2 * j + 3)
  have hb0 : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hz0) (pow_ne_zero _ hq0)
  have hratio : a * q ^ 2 / b = -q := by
    dsimp [a, b]
    rw [show 2 * j + 3 = (2 * j + 2) + 1 by omega, pow_succ q (2 * j + 2)]
    have hp : q ^ (2 * j + 2) ≠ 0 := pow_ne_zero _ hq0
    field_simp [hz0, hq0, hp]
  have hab : a * q ^ 2 ≠ b := fun h ↦
    h1q (by linear_combination (hratio.symm.trans (div_self hb0 ▸ congrArg (· / b) h)).symm)
  have hb_inf := TauCeti.qPochhammerInf_ne_zero hq2
    (neg_z_odd_ne_one hq hzq (m := 2 * j + 3) (by omega))
  rw [QCalculus.tsum_andrewsSubbaraoVidyasagar hq2 hb0 hab hb_inf, hratio,
    show 1 - -q = 1 + q by ring]
  have hqb : q ^ 2 / b = -(1 / (z * q ^ (2 * j + 1))) := by
    dsimp [b]; rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, pow_add]
    have hp1 : q ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hq0
    have hp2 : q ^ 2 ≠ 0 := pow_ne_zero _ hq0
    field_simp [hz0, hp1, hp2]
  have hq2b : q ^ 2 * TauCeti.qPochhammerInf a (q ^ 2) /
      (b * TauCeti.qPochhammerInf b (q ^ 2) * (1 + q)) =
      -TauCeti.qPochhammerInf a (q ^ 2) /
        (z * q ^ (2 * j + 1) * (1 + q) * TauCeti.qPochhammerInf b (q ^ 2)) := by
    set Ia := TauCeti.qPochhammerInf a (q ^ 2)
    set Ib := TauCeti.qPochhammerInf b (q ^ 2)
    have hb_eq : b = -z * q ^ (2 * j + 1) * q ^ 2 := by
      dsimp [b]; rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, pow_add]; ring
    rw [hb_eq]
    have hp1 : q ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hq0
    have hp2 : q ^ 2 ≠ 0 := pow_ne_zero _ hq0
    field_simp [hz0, hp1, hp2, h1q, hb_inf]
  rw [hq2b, hqb]
  have hp1 : q ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hq0
  field_simp [hz0, hp1, h1q]; ring

private lemma inf_ratio_term_F {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (j : ℕ) :
    TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2) /
        TauCeti.qPochhammerInf (-z * q ^ (2 * j + 1)) (q ^ 2) * q ^ j =
      TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
        TauCeti.qPochhammerInf (-z * q) (q ^ 2) *
        (TauCeti.qPochhammer (-z * q) (q ^ 2) j * q ^ j /
          TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) j) := by
  have hq2 := norm_sq_lt_one hq
  have hzq2 := norm_zq_sq_lt_one hq hzq
  have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (z * q ^ 2) j
  have h2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-z * q) j
  rw [show z * q ^ 2 * (q ^ 2) ^ j = z * q ^ (2 * j + 2) by
    rw [← pow_mul, mul_assoc, ← pow_add, add_comm]] at h1
  rw [show -z * q * (q ^ 2) ^ j = -z * q ^ (2 * j + 1) by
    rw [← pow_mul, mul_assoc, ← _root_.pow_succ']] at h2
  have hd1 := qPochhammer_ne_zero_of_forall hq2 (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2)) j
  have hd2_inf := TauCeti.qPochhammerInf_ne_zero hq2
    (neg_z_odd_ne_one hq hzq (m := 2 * j + 1) (by omega))
  have hd2 := qPochhammer_ne_zero_of_forall hq2 (neg_zq_ne_one hq hzq) j
  rw [h1, h2]
  set P1 := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) j
  set I1 := TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2)
  set P2 := TauCeti.qPochhammer (-z * q) (q ^ 2) j
  set I2 := TauCeti.qPochhammerInf (-z * q ^ (2 * j + 1)) (q ^ 2)
  field_simp [hd1, hd2, hd2_inf]

private lemma sum_first_calA {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (hz0 : z ≠ 0)
    (hq0 : q ≠ 0) :
    (∑' k : ℕ, q ^ (2 * (k + 1)) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
        TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1))) =
      -q * TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
          (z * (1 + q) * TauCeti.qPochhammerInf (-z * q) (q ^ 2)) +
        q / (z * (1 + q)) := by
  have hq2 := norm_sq_lt_one hq
  have h1q := one_add_ne_zero hq
  have h1zq : 1 + z * q ≠ 0 := by
    simpa [one_sub_neg_zq_pow_sq] using sub_ne_zero.mpr (neg_zq_ne_one hq hzq 0).symm
  have hpull : (∑' k : ℕ, q ^ (2 * (k + 1)) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
        TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1))) =
      q ^ 2 / (1 + z * q) *
        ∑' k : ℕ, TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
          TauCeti.qPochhammer (-z * q ^ 3) (q ^ 2) k * (q ^ 2) ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [TauCeti.qPochhammer_succ_left (-z * q) (q ^ 2) k,
      show -z * q * q ^ 2 = -z * q ^ 3 by ring,
      show 1 - -z * q = 1 + z * q by ring,
      show 2 * (k + 1) = 2 + 2 * k by ring, pow_add, pow_mul]
    have hdk := qPochhammer_ne_zero_of_forall hq2
      (neg_z_odd_ne_one hq hzq (m := 3) (by omega)) k
    set A := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k
    set B := TauCeti.qPochhammer (-z * q ^ 3) (q ^ 2) k
    field_simp [h1zq, hdk]
  rw [hpull, asv_step_shifted hq hzq hz0 hq0 0]
  simp only [mul_zero, zero_add, pow_one]
  have hd_inf3 := TauCeti.qPochhammerInf_ne_zero hq2
    (neg_z_odd_ne_one hq hzq (m := 3) (by omega))
  have hinf_eq : TauCeti.qPochhammerInf (-z * q) (q ^ 2) =
      (1 + z * q) * TauCeti.qPochhammerInf (-z * q ^ 3) (q ^ 2) := by
    simpa using qPochhammerInf_shift_neg_odd hq2 (z := z) 0
  rw [hinf_eq]
  set I2 := TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2)
  set I3 := TauCeti.qPochhammerInf (-z * q ^ 3) (q ^ 2)
  set s := 1 + z * q
  field_simp [hz0, hq0, h1q, h1zq, hd_inf3]

private lemma sum_second_calA {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (hz0 : z ≠ 0)
    (hq0 : q ≠ 0) :
    (∑' j : ℕ, ∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
        (TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m /
          TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) =
      -q * TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
          (z * (1 + q) * TauCeti.qPochhammerInf (-z * q) (q ^ 2)) * seriesF z q +
        q / (z * (1 - q ^ 2)) := by
  have hq2 := norm_sq_lt_one hq
  have hzq2 := norm_zq_sq_lt_one hq hzq
  have h1q := one_add_ne_zero hq
  have h1mq := one_sub_ne_zero hq
  have h1q2 := one_sub_pow_ne_zero hq two_ne_zero
  have hd_inf1 := TauCeti.qPochhammerInf_ne_zero hq2 (neg_zq_ne_one hq hzq)
  have hinner : ∀ j : ℕ,
      (∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
        (TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m /
          TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) =
      (-q / (z * (1 + q))) *
        (TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2) /
          TauCeti.qPochhammerInf (-z * q ^ (2 * j + 1)) (q ^ 2) * q ^ j) +
      q / (z * (1 + q)) * q ^ j := fun j ↦ by
    have h1z_odd : 1 + z * q ^ (2 * j + 1) ≠ 0 := by
      have := neg_z_odd_ne_one hq hzq (m := 2 * j + 1) (by omega) 0
      simpa [show 1 - -z * q ^ (2 * j + 1) = 1 + z * q ^ (2 * j + 1) by ring] using
        sub_ne_zero.mpr this.symm
    have hpull : (∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
          (TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m /
            TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) =
        q ^ (3 * j + 2) / (1 + z * q ^ (2 * j + 1)) *
          ∑' m : ℕ, TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m /
            TauCeti.qPochhammer (-z * q ^ (2 * j + 3)) (q ^ 2) m * (q ^ 2) ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_succ_left (-z * q ^ (2 * j + 1)) (q ^ 2) m,
        show -z * q ^ (2 * j + 1) * q ^ 2 = -z * q ^ (2 * j + 3) by rw [mul_assoc, ← pow_add],
        show 1 - -z * q ^ (2 * j + 1) = 1 + z * q ^ (2 * j + 1) by ring,
        show 3 * j + 2 * m + 2 = (3 * j + 2) + 2 * m by omega, pow_add, pow_mul]
      have hdm := qPochhammer_ne_zero_of_forall hq2
        (neg_z_odd_ne_one hq hzq (m := 2 * j + 3) (by omega)) m
      set A := TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m
      set B := TauCeti.qPochhammer (-z * q ^ (2 * j + 3)) (q ^ 2) m
      field_simp [h1z_odd, hdm]
    rw [hpull, asv_step_shifted hq hzq hz0 hq0 j, qPochhammerInf_shift_neg_odd hq2 j,
      show 3 * j + 2 = (2 * j + 1) + j + 1 by omega,
      pow_add q ((2 * j + 1) + j) 1, pow_add q (2 * j + 1) j, pow_one]
    have hp_odd : q ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hq0
    have hd_inf3 := TauCeti.qPochhammerInf_ne_zero hq2
      (neg_z_odd_ne_one hq hzq (m := 2 * j + 3) (by omega))
    set p_odd := q ^ (2 * j + 1)
    set I_num := TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2)
    set I_den := TauCeti.qPochhammerInf (-z * q ^ (2 * j + 3)) (q ^ 2)
    set s := 1 + z * p_odd
    field_simp [hz0, hp_odd, h1q, h1z_odd, hd_inf3]
  have hinner' : ∀ j : ℕ,
      (∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
        (TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m /
          TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) =
      (-q * TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
          (z * (1 + q) * TauCeti.qPochhammerInf (-z * q) (q ^ 2))) *
        (TauCeti.qPochhammer (-z * q) (q ^ 2) j * q ^ j /
          TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) j) +
      q / (z * (1 + q)) * q ^ j := fun j ↦ by
    rw [hinner j, inf_ratio_term_F hq hzq j]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [tsum_congr hinner']
  have hs1 := (summable_seriesF hq hzq2).mul_left
    (-q * TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
      (z * (1 + q) * TauCeti.qPochhammerInf (-z * q) (q ^ 2)))
  have hs2 := (summable_geometric_of_norm_lt_one hq).mul_left (q / (z * (1 + q)))
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, ← seriesF_def,
    tsum_geometric_of_norm_lt_one hq]
  congr 1
  rw [← one_div]
  field_simp [hz0, h1q, h1mq, h1q2]; ring

/-- Closed form for $z \mathcal{A}(z, q)$ (`eq zA-closed`, eq. (1.4) of the Main Theorem):
for $\lVert q \rVert < 1$ and $\lVert z q \rVert < 1$ over any complete normed field `𝕜`,
$z \mathcal{A}(z, q) = \frac{q}{1 + q} F(z, q) - \frac{q}{1 - q^2}$. -/
theorem mainTheorem_calA {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    z * calAEval z q = q / (1 + q) * seriesF z q - q / (1 - q ^ 2) := by
  have h1q := one_add_ne_zero hq
  have h1mq := one_sub_ne_zero hq
  have h1q2 := one_sub_pow_ne_zero hq two_ne_zero
  have hq2 := norm_sq_lt_one hq
  have hzq2 := norm_zq_sq_lt_one hq hzq
  by_cases hq0 : q = 0
  · subst hq0; rw [calAEval_eq_tsum hq hzq2]; simp
  by_cases hz0 : z = 0
  · subst hz0; simp only [zero_mul]
    have hF0 : seriesF (0 : 𝕜) q = 1 / (1 - q) := by
      rw [seriesF_def]
      have heq : (fun n : ℕ ↦ TauCeti.qPochhammer (-(0 : 𝕜) * q) (q ^ 2) n * q ^ n /
          TauCeti.qPochhammer ((0 : 𝕜) * q ^ 2) (q ^ 2) n) = fun n ↦ q ^ n := by ext n; simp
      rw [heq, tsum_geometric_of_norm_lt_one hq, one_div]
    rw [hF0]; field_simp [h1q, h1q2, h1mq]; ring
  have hrow_eq : ∀ k : ℕ,
      (∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) m /
        TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) (m + 1) * q ^ (3 * (k + 1) + m)) =
      q ^ (2 * (k + 1)) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
        TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)) * seriesF z q -
      ∑ j ∈ Finset.Icc 1 (k + 1),
        q ^ (2 * k + j + 1) *
          (TauCeti.qPochhammer (z * q ^ (2 * (j - 1) + 2)) (q ^ 2) (k + 1 - j) /
            TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1)) := fun k ↦ by
    have h1zk : 1 - z * q ^ (2 * (k + 1)) ≠ 0 := by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add, ← mul_assoc, pow_mul]
      exact sub_ne_zero.mpr (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2) k).symm
    have hpull : (∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) m /
          TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) (m + 1) * q ^ (3 * (k + 1) + m)) =
        q ^ (3 * (k + 1)) / (1 - z * q ^ (2 * (k + 1))) *
          ∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) m * q ^ m /
            TauCeti.qPochhammer (z * q ^ (2 * (k + 1) + 2)) (q ^ 2) m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_succ_left (z * q ^ (2 * (k + 1))) (q ^ 2) m,
        show z * q ^ (2 * (k + 1)) * q ^ 2 = z * q ^ (2 * (k + 1) + 2) by rw [mul_assoc, ← pow_add],
        pow_add q (3 * (k + 1)) m]
      have hdm := qPochhammer_ne_zero_of_forall hq2
        (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (m := 2 * (k + 1) + 2) (by omega)) m
      set A := TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) m
      set B := TauCeti.qPochhammer (z * q ^ (2 * (k + 1) + 2)) (q ^ 2) m
      field_simp [h1zk, hdm]
    have hden_k1 := qPochhammer_ne_zero_of_forall hq2 (neg_zq_ne_one hq hzq) (k + 1)
    rw [hpull, ziterate1 (k + 1) hq hzq2 hq0 hden_k1, mul_sub]
    congr 1
    · rw [TauCeti.qPochhammer_succ (z * q ^ 2) (q ^ 2) k,
        show z * q ^ 2 * (q ^ 2) ^ k = z * q ^ (2 * (k + 1)) by
          rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; omega,
        show 3 * (k + 1) = 2 * (k + 1) + (k + 1) by omega, pow_add q (2 * (k + 1)) (k + 1)]
      have hqk1 : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
      set A := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k
      set B := TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)
      set t := 1 - z * q ^ (2 * (k + 1))
      field_simp [h1zk, hqk1, hden_k1]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk := Finset.mem_Icc.mp hj
      rw [show 2 * (j - 1) + 2 = 2 * j by omega,
        TauCeti.qPochhammer_succ (z * q ^ (2 * j)) (q ^ 2) (k + 1 - j),
        show z * q ^ (2 * j) * (q ^ 2) ^ (k + 1 - j) = z * q ^ (2 * (k + 1)) by
          rw [← pow_mul, mul_assoc, ← pow_add, show 2 * j + 2 * (k + 1 - j) = 2 * (k + 1) by omega],
        show 3 * (k + 1) = (2 * k + j + 1) + (k + 1 - j + 1) by omega,
        pow_add q (2 * k + j + 1) (k + 1 - j + 1)]
      have hqp : q ^ (k + 1 - j + 1) ≠ 0 := pow_ne_zero _ hq0
      have hd_sub := qPochhammer_ne_zero_of_forall hq2
        (neg_z_odd_ne_one hq hzq (m := 2 * j - 1) (by omega)) (k + 1 - j + 1)
      set A := TauCeti.qPochhammer (z * q ^ (2 * j)) (q ^ 2) (k + 1 - j)
      set B := TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1)
      set t := 1 - z * q ^ (2 * (k + 1))
      field_simp [h1zk, hqp, hd_sub]
  rw [calAEval_eq_tsum hq hzq2, tsum_congr hrow_eq]
  have hs_head := (summable_single_head hq hzq 2 0).mul_right (seriesF z q)
  have hs_tri := summable_triangle_row hq hzq 2 0
  simp only [add_zero] at hs_head hs_tri
  rw [hs_head.tsum_sub hs_tri, tsum_mul_right, sum_first_calA hq hzq hz0 hq0]
  have hswap := tsum_triangle_swap hq hzq 2 0
  simp only [add_zero] at hswap
  rw [hswap, sum_second_calA hq hzq hz0 hq0]
  have hd_inf1 := TauCeti.qPochhammerInf_ne_zero hq2 (neg_zq_ne_one hq hzq)
  set I2 := TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2)
  set I1 := TauCeti.qPochhammerInf (-z * q) (q ^ 2)
  field_simp [hz0, h1q, h1q2, hd_inf1]; ring

private lemma inf_ratio_term_HReg {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (j : ℕ) :
    TauCeti.qPochhammerInf (z * q ^ (2 * j)) (q ^ 2) /
        TauCeti.qPochhammerInf (-z * q ^ (2 * j + 1)) (q ^ 2) * q ^ j =
      TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
        TauCeti.qPochhammerInf (-z * q) (q ^ 2) *
        ((1 - z * q ^ (2 * j)) *
          (TauCeti.qPochhammer (-z * q) (q ^ 2) j * q ^ j /
            TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) j)) := by
  have hq2 := norm_sq_lt_one hq
  have hinf_num : TauCeti.qPochhammerInf (z * q ^ (2 * j)) (q ^ 2) =
      (1 - z * q ^ (2 * j)) * TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq2 (z * q ^ (2 * j))
    simpa [show z * q ^ (2 * j) * q ^ 2 = z * q ^ (2 * j + 2) by rw [mul_assoc, ← pow_add]] using h
  rw [hinf_num, show (1 - z * q ^ (2 * j)) * TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2) /
        TauCeti.qPochhammerInf (-z * q ^ (2 * j + 1)) (q ^ 2) * q ^ j =
      (1 - z * q ^ (2 * j)) * (TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2) /
        TauCeti.qPochhammerInf (-z * q ^ (2 * j + 1)) (q ^ 2) * q ^ j) by ring,
    inf_ratio_term_F hq hzq j]
  ring

private lemma sum_second_calB_reg {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (hz0 : z ≠ 0)
    (hq0 : q ≠ 0) :
    1 / q * (∑' j : ℕ, ∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
        (TauCeti.qPochhammer (z * q ^ (2 * j)) (q ^ 2) (m + 1) /
          TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) =
      -TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
          (z * (1 + q) * TauCeti.qPochhammerInf (-z * q) (q ^ 2)) * seriesHReg z q +
        1 / (z * (1 - q ^ 2)) - 1 / ((1 + q) * (1 - q ^ 3)) := by
  have hq2 := norm_sq_lt_one hq
  have hzq2 := norm_zq_sq_lt_one hq hzq
  have h1q := one_add_ne_zero hq
  have h1mq := one_sub_ne_zero hq
  have h1q2 := one_sub_pow_ne_zero hq two_ne_zero
  have h1q3 := one_sub_pow_ne_zero hq (by decide : 3 ≠ 0)
  have hq3_lt := norm_pow_lt_one hq (by decide : 3 ≠ 0)
  have hinner : ∀ j : ℕ,
      1 / q * (∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
        (TauCeti.qPochhammer (z * q ^ (2 * j)) (q ^ 2) (m + 1) /
          TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) =
      (-1 / (z * (1 + q))) *
        (TauCeti.qPochhammerInf (z * q ^ (2 * j)) (q ^ 2) /
          TauCeti.qPochhammerInf (-z * q ^ (2 * j + 1)) (q ^ 2) * q ^ j) +
      1 / (z * (1 + q)) * q ^ j - 1 / (1 + q) * (q ^ 3) ^ j := fun j ↦ by
    have h1z_odd : 1 + z * q ^ (2 * j + 1) ≠ 0 := by
      have := neg_z_odd_ne_one hq hzq (m := 2 * j + 1) (by omega) 0
      simpa [show 1 - -z * q ^ (2 * j + 1) = 1 + z * q ^ (2 * j + 1) by ring] using
        sub_ne_zero.mpr this.symm
    have hpull : (∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
          (TauCeti.qPochhammer (z * q ^ (2 * j)) (q ^ 2) (m + 1) /
            TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) =
        q ^ (3 * j + 2) * (1 - z * q ^ (2 * j)) / (1 + z * q ^ (2 * j + 1)) *
          ∑' m : ℕ, TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m /
            TauCeti.qPochhammer (-z * q ^ (2 * j + 3)) (q ^ 2) m * (q ^ 2) ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_succ_left (z * q ^ (2 * j)) (q ^ 2) m,
        TauCeti.qPochhammer_succ_left (-z * q ^ (2 * j + 1)) (q ^ 2) m,
        show z * q ^ (2 * j) * q ^ 2 = z * q ^ (2 * j + 2) by rw [mul_assoc, ← pow_add],
        show -z * q ^ (2 * j + 1) * q ^ 2 = -z * q ^ (2 * j + 3) by rw [mul_assoc, ← pow_add],
        show 1 - -z * q ^ (2 * j + 1) = 1 + z * q ^ (2 * j + 1) by ring,
        show 3 * j + 2 * m + 2 = (3 * j + 2) + 2 * m by omega, pow_add, pow_mul]
      have hdm := qPochhammer_ne_zero_of_forall hq2
        (neg_z_odd_ne_one hq hzq (m := 2 * j + 3) (by omega)) m
      set A := TauCeti.qPochhammer (z * q ^ (2 * j + 2)) (q ^ 2) m
      set B := TauCeti.qPochhammer (-z * q ^ (2 * j + 3)) (q ^ 2) m
      field_simp [h1z_odd, hdm]
    rw [hpull, asv_step_shifted hq hzq hz0 hq0 j, qPochhammerInf_shift_neg_odd hq2 j]
    have hinf_num : TauCeti.qPochhammerInf (z * q ^ (2 * j)) (q ^ 2) =
        (1 - z * q ^ (2 * j)) * TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hq2 (z * q ^ (2 * j))
      simpa [show z * q ^ (2 * j) * q ^ 2 = z * q ^ (2 * j + 2) by rw [mul_assoc, ← pow_add]]
        using h
    rw [hinf_num, ← pow_mul q 3 j,
      show 3 * j + 2 = (2 * j + 1) + j + 1 by omega,
      pow_add q ((2 * j + 1) + j) 1, pow_add q (2 * j + 1) j, pow_one,
      show 3 * j = 2 * j + j by omega, pow_add q (2 * j) j]
    have hp_odd : q ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hq0
    have hd_inf3 := TauCeti.qPochhammerInf_ne_zero hq2
      (neg_z_odd_ne_one hq hzq (m := 2 * j + 3) (by omega))
    set p_odd := q ^ (2 * j + 1)
    set p_even := q ^ (2 * j)
    set I_num := TauCeti.qPochhammerInf (z * q ^ (2 * j + 2)) (q ^ 2)
    set I_den := TauCeti.qPochhammerInf (-z * q ^ (2 * j + 3)) (q ^ 2)
    set s := 1 + z * p_odd
    field_simp [hz0, hq0, hp_odd, h1q, h1z_odd, hd_inf3]
    ring
  have hinner' : ∀ j : ℕ,
      1 / q * (∑' m : ℕ, q ^ (3 * j + 2 * m + 2) *
        (TauCeti.qPochhammer (z * q ^ (2 * j)) (q ^ 2) (m + 1) /
          TauCeti.qPochhammer (-z * q ^ (2 * j + 1)) (q ^ 2) (m + 1))) =
      (-TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
          (z * (1 + q) * TauCeti.qPochhammerInf (-z * q) (q ^ 2))) *
        ((1 - z * q ^ (2 * j)) *
          (TauCeti.qPochhammer (-z * q) (q ^ 2) j * q ^ j /
            TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) j)) +
      1 / (z * (1 + q)) * q ^ j - 1 / (1 + q) * (q ^ 3) ^ j := fun j ↦ by
    rw [hinner j, inf_ratio_term_HReg hq hzq j]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [← tsum_mul_left, tsum_congr hinner']
  have hs1 := (summable_seriesHReg hq hzq2).mul_left
    (-TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2) /
      (z * (1 + q) * TauCeti.qPochhammerInf (-z * q) (q ^ 2)))
  have hs2 := (summable_geometric_of_norm_lt_one hq).mul_left (1 / (z * (1 + q)))
  have hs3 := (summable_geometric_of_norm_lt_one hq3_lt).mul_left (1 / (1 + q))
  rw [(hs1.add hs2).tsum_sub hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    ← seriesHReg_def, tsum_geometric_of_norm_lt_one hq, tsum_geometric_of_norm_lt_one hq3_lt,
    ← one_div (1 - q), ← one_div (1 - q ^ 3), add_sub_assoc, add_sub_assoc]
  congr 1
  field_simp [hz0, h1q, h1mq, h1q2, h1q3]; ring

/-- Closed form for $z \mathcal{B}(z, q)$ (`eq zB-closed`, eq. (1.5) of the Main Theorem) in
regularized `seriesHReg` form valid for all $z$ (including $z = 1$) whenever $\lVert q \rVert < 1$
and $\lVert z q \rVert < 1$:
$z \mathcal{B}(z, q) = \frac{\mathrm{seriesHReg}(z, q)}{1 + q} - \frac{1}{1 - q^2}
+ \frac{z}{(1 + q)(1 - q^3)} - \frac{z q^2}{1 - q^3}$. -/
theorem mainTheorem_calB_reg {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    z * calBEval z q = seriesHReg z q / (1 + q) - 1 / (1 - q ^ 2) +
      z / ((1 + q) * (1 - q ^ 3)) - z * q ^ 2 / (1 - q ^ 3) := by
  have h1q := one_add_ne_zero hq
  have h1mq := one_sub_ne_zero hq
  have h1q2 := one_sub_pow_ne_zero hq two_ne_zero
  have h1q3 := one_sub_pow_ne_zero hq (by decide : 3 ≠ 0)
  have hq3_lt := norm_pow_lt_one hq (by decide : 3 ≠ 0)
  have hq2 := norm_sq_lt_one hq
  have hzq2 := norm_zq_sq_lt_one hq hzq
  by_cases hq0 : q = 0
  · subst hq0; rw [calBEval_eq_tsum hq hzq2]
    have hH0 : seriesHReg z (0 : 𝕜) = 1 - z := by
      rw [seriesHReg_def, tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow hn]
    rw [hH0]; simp
  by_cases hz0 : z = 0
  · subst hz0; simp only [zero_mul, zero_div, add_zero]
    have hH0 : seriesHReg (0 : 𝕜) q = 1 / (1 - q) := by
      rw [seriesHReg_def]
      have heq : (fun n : ℕ ↦ (1 - (0 : 𝕜) * q ^ (2 * n)) *
          (TauCeti.qPochhammer (-(0 : 𝕜) * q) (q ^ 2) n * q ^ n /
            TauCeti.qPochhammer ((0 : 𝕜) * q ^ 2) (q ^ 2) n)) = fun n ↦ q ^ n := by ext n; simp
      rw [heq, tsum_geometric_of_norm_lt_one hq, one_div]
    rw [hH0]; field_simp [h1q, h1mq, h1q2]; ring
  have hrow_eq : ∀ k : ℕ,
      (∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) (m + 1) /
        TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) (m + 1) * q ^ (3 * (k + 1) + m)) =
      (1 / q * seriesHReg z q) * (q ^ (2 * (k + 1)) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
        TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1))) -
      1 / q * (∑ j ∈ Finset.Icc 1 (k + 1),
        q ^ (2 * k + j + 1) *
          (TauCeti.qPochhammer (z * q ^ (2 * (j - 1))) (q ^ 2) (k + 1 - j + 1) /
            TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1))) -
      q ^ 2 * (q ^ 3) ^ k := fun k ↦ by
    have hs_m := (summable_norm_qPochhammer_ratio (a := -z * q ^ (2 * (k + 1) + 1)) hq
      (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (m := 2 * (k + 1)) (by omega))).of_norm
    have hsplit_m : (∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) (m + 1) /
          TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) (m + 1) * q ^ (3 * (k + 1) + m)) =
        q ^ (3 * k + 2) *
          ((∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) m * q ^ m /
              TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) m) - 1) := by
      conv_rhs => rw [hs_m.tsum_eq_zero_add]
      simp only [TauCeti.qPochhammer_zero, pow_zero, mul_one, div_one, add_sub_cancel_left]
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      rw [show 3 * (k + 1) + m = (3 * k + 2) + (m + 1) by omega, pow_add]; ring
    have hden_k1 := qPochhammer_ne_zero_of_forall hq2 (neg_zq_ne_one hq hzq) (k + 1)
    rw [hsplit_m, ziterate2_succ_reg k hq hzq2 hq0 hden_k1]
    have h1_term : q ^ (3 * k + 2) *
        (1 / q ^ (k + 1) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
          TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)) * seriesHReg z q) =
        (1 / q * seriesHReg z q) * (q ^ (2 * (k + 1)) *
          (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
            TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1))) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ q (2 * k + 1),
        show 3 * k + 2 = (2 * k + 1) + (k + 1) by omega, pow_add q (2 * k + 1) (k + 1)]
      have hqk1 : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
      set A := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k
      set B := TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)
      field_simp [hq0, hqk1, hden_k1]
    have h2_term : q ^ (3 * k + 2) *
          (∑ j ∈ Finset.Icc 1 (k + 1), 1 / q ^ (k + 1 - j + 1) *
            (TauCeti.qPochhammer (z * q ^ (2 * j - 2)) (q ^ 2) (k + 1 - j + 1) /
              TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1))) =
        1 / q * (∑ j ∈ Finset.Icc 1 (k + 1),
          q ^ (2 * k + j + 1) *
            (TauCeti.qPochhammer (z * q ^ (2 * (j - 1))) (q ^ 2) (k + 1 - j + 1) /
              TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk := Finset.mem_Icc.mp hj
      rw [show 2 * j - 2 = 2 * (j - 1) by omega,
        show 2 * k + j + 1 = (2 * k + j) + 1 by omega, pow_succ q (2 * k + j),
        show 3 * k + 2 = (2 * k + j) + (k + 1 - j + 1) by omega,
        pow_add q (2 * k + j) (k + 1 - j + 1)]
      have hqp : q ^ (k + 1 - j + 1) ≠ 0 := pow_ne_zero _ hq0
      have hd_sub := qPochhammer_ne_zero_of_forall hq2
        (neg_z_odd_ne_one hq hzq (m := 2 * j - 1) (by omega)) (k + 1 - j + 1)
      set A := TauCeti.qPochhammer (z * q ^ (2 * (j - 1))) (q ^ 2) (k + 1 - j + 1)
      set B := TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1)
      field_simp [hq0, hqp, hd_sub]
    have h3_term : q ^ (3 * k + 2) * 1 = q ^ 2 * (q ^ 3) ^ k := by
      rw [← pow_mul, add_comm (3 * k) 2, pow_add]; ring
    linear_combination h1_term - h2_term - h3_term
  rw [calBEval_eq_tsum hq hzq2, tsum_congr hrow_eq]
  have hs_head := (summable_single_head hq hzq 2 0).mul_left (1 / q * seriesHReg z q)
  simp only [add_zero] at hs_head
  have hs_tri := (summable_triangle_row hq hzq 0 1).mul_left (1 / q)
  simp only [add_zero] at hs_tri
  have hs_geom := (summable_geometric_of_norm_lt_one hq3_lt).mul_left (q ^ 2)
  rw [(hs_head.sub hs_tri).tsum_sub hs_geom, hs_head.tsum_sub hs_tri,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one hq3_lt,
    ← one_div (1 - q ^ 3), sum_first_calA hq hzq hz0 hq0]
  have hswap := tsum_triangle_swap hq hzq 0 1
  simp only [add_zero] at hswap
  rw [hswap, sum_second_calB_reg hq hzq hz0 hq0]
  have hd_inf1 := TauCeti.qPochhammerInf_ne_zero hq2 (neg_zq_ne_one hq hzq)
  set I2 := TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2)
  set I1 := TauCeti.qPochhammerInf (-z * q) (q ^ 2)
  field_simp [hz0, hq0, h1q, h1q2, h1q3, hd_inf1]; ring

/-- Closed form for $z \mathcal{B}(z, q)$ (`eq zB-closed`, eq. (1.5) of the Main Theorem):
for $\lVert q \rVert < 1$, $\lVert z q \rVert < 1$, and $z \ne 1$ over any complete normed field
`𝕜`,
$z \mathcal{B}(z, q) = \frac{1 - z}{1 + q} H(z, q) - \frac{1}{1 - q^2}
+ \frac{z}{(1 + q)(1 - q^3)} - \frac{z q^2}{1 - q^3}$. -/
theorem mainTheorem_calB {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (hz1 : z ≠ 1) :
    z * calBEval z q = (1 - z) / (1 + q) * seriesH z q - 1 / (1 - q ^ 2) +
      z / ((1 + q) * (1 - q ^ 3)) - z * q ^ 2 / (1 - q ^ 3) := by
  rw [mainTheorem_calB_reg hq hzq,
    ← one_sub_mul_seriesH_eq_seriesHReg hq (norm_zq_sq_lt_one hq hzq) hz1, mul_div_right_comm]

private lemma calBEval_zero_sub_calAEval_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    (1 + q ^ 2) * calBEval (0 : 𝕜) q - (1 + q) * calAEval (0 : 𝕜) q = -(q ^ 4 / (1 - q ^ 3)) := by
  have hzq2 : ‖(0 : 𝕜) * q ^ 2‖ < 1 := by simp
  have h1mq := one_sub_ne_zero hq
  have h1q3 := one_sub_pow_ne_zero hq (by decide : 3 ≠ 0)
  have hq3_lt := norm_pow_lt_one hq (by decide : 3 ≠ 0)
  have h0_eval : ∀ (f : ℕ → ℕ → 𝕜),
      (∀ k m, f k m = q ^ (3 * (k + 1) + m)) →
      (∑' k : ℕ, ∑' m : ℕ, f k m) = q ^ 3 / ((1 - q) * (1 - q ^ 3)) := fun f hf ↦ by
    have hrow : ∀ k : ℕ, (∑' m : ℕ, f k m) = q ^ 3 * (1 - q)⁻¹ * (q ^ 3) ^ k := fun k ↦ by
      have hm : (fun m : ℕ ↦ f k m) = fun m ↦ q ^ (3 * (k + 1)) * q ^ m := by
        ext m; rw [hf k m, pow_add]
      rw [hm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq,
        show 3 * (k + 1) = 3 + 3 * k by ring, pow_add, pow_mul]; ring
    rw [tsum_congr hrow, tsum_mul_left, tsum_geometric_of_norm_lt_one hq3_lt,
      ← one_div (1 - q), ← one_div (1 - q ^ 3)]
    field_simp [h1mq, h1q3]
  have hA0 : calAEval (0 : 𝕜) q = q ^ 3 / ((1 - q) * (1 - q ^ 3)) := by
    rw [calAEval_eq_tsum hq hzq2]; exact h0_eval _ fun _ _ ↦ by simp
  have hB0 : calBEval (0 : 𝕜) q = q ^ 3 / ((1 - q) * (1 - q ^ 3)) := by
    rw [calBEval_eq_tsum hq hzq2]; exact h0_eval _ fun _ _ ↦ by simp
  rw [hA0, hB0]; field_simp [h1mq, h1q3]; ring

/-- Analytic bivariate master identity (`eq master bivariate`, eq. (1.6) of the Main Theorem):
for $\lVert q \rVert < 1$ and $\lVert z q \rVert < 1$ over any complete normed field `𝕜`,
$(1 + q^2) \mathcal{B}(z, q) - (1 + q) \mathcal{A}(z, q) = -\frac{q^4}{1 - q^3}$. -/
theorem mainTheorem_master_analytic {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    (1 + q ^ 2) * calBEval z q - (1 + q) * calAEval z q = -(q ^ 4 / (1 - q ^ 3)) := by
  by_cases hz0 : z = 0
  · subst hz0; exact calBEval_zero_sub_calAEval_zero hq
  have h1q := one_add_ne_zero hq
  have h1mq := one_sub_ne_zero hq
  have h1q2 := one_sub_pow_ne_zero hq two_ne_zero
  have h1q3 := one_sub_pow_ne_zero hq (by decide : 3 ≠ 0)
  have hzq2 := norm_zq_sq_lt_one hq hzq
  have hFH := seriesHReg_sub_seriesF_eq hq hzq2
  refine mul_left_cancel₀ hz0 ?_
  calc z * ((1 + q ^ 2) * calBEval z q - (1 + q) * calAEval z q)
      = (1 + q ^ 2) * (z * calBEval z q) - (1 + q) * (z * calAEval z q) := by ring
    _ = z * (-(q ^ 4 / (1 - q ^ 3))) := by
        rw [mainTheorem_calB_reg hq hzq, mainTheorem_calA hq hzq]
        field_simp [h1q, h1mq, h1q2, h1q3]
        linear_combination (1 - q ^ 2) * (1 - q ^ 3) * hFH

end AnalyticClosedForms

/-! ### Formal power series master identity and $z = -1$ specialization (eqs. (1.6)–(1.8)) -/

section FormalAndSignedSpecialization

private lemma summable_norm_mul_X_pow (f : PowerSeries ℤ) {r : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) (k : ℕ) :
    Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.X ^ k * f) : ℤ) : ℝ)‖ * r ^ n := by
  have hshift : Summable fun m : ℕ ↦
      ‖((PowerSeries.coeff m f : ℤ) : ℝ)‖ * r ^ (m + k) := by
    simpa [pow_add, mul_assoc, mul_comm (r ^ k)] using hf.mul_left (r ^ k)
  exact (summable_nat_add_iff k).mp (hshift.congr fun m ↦ by rw [PowerSeries.coeff_X_pow_mul])

private lemma tsum_X_pow_mul_int (f : PowerSeries ℤ) {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) (k : ℕ) :
    (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.X ^ k * f) : ℤ) : ℝ) * q ^ n) =
      q ^ k * ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n := by
  have hfq : Summable fun n : ℕ ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n :=
    Summable.of_norm_bounded hf fun n ↦ by
      rw [norm_mul, Real.norm_eq_abs (q ^ n), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg q) hq.le n) (norm_nonneg _)
  refine HasSum.tsum_eq ?_
  rw [← hasSum_nat_add_iff' k]
  have hinit : (∑ i ∈ Finset.range k,
      ((PowerSeries.coeff i (PowerSeries.X ^ k * f) : ℤ) : ℝ) * q ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.mp hi; omega)]
      simp
  rw [hinit, sub_zero]
  refine (hfq.hasSum.mul_left (q ^ k)).congr_fun fun m ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul, pow_add]; ring

private lemma eval_int_master_formal (m : ℤ) :
    PowerSeries.map (Polynomial.evalRingHom m)
      ((1 - PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA)) =
      -(PowerSeries.X ^ 4 : PowerSeries ℤ) := by
  let ψ := PowerSeries.map (Polynomial.evalRingHom m)
  let A_m : PowerSeries ℤ := ψ calA
  let B_m : PowerSeries ℤ := ψ calB
  have hmap : ψ ((1 - PowerSeries.X ^ 3) *
      ((1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA)) =
      (1 - PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 2) * B_m - (1 + PowerSeries.X) * A_m) := by
    simp [ψ, A_m, B_m]
  rw [hmap]
  set r : ℝ := 1 / (2 * (|(m : ℝ)| + 1))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [div_lt_one (by positivity)]; linarith [abs_nonneg (m : ℝ)]
  have hmr_lt1 : ‖(m : ℝ) * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]; dsimp [r]
    rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg (m : ℝ)]
  have hmr2_lt1 := norm_zq_sq_lt_one (by rwa [Real.norm_of_nonneg hr_pos.le]) hmr_lt1
  have hcoeff_A : ∀ n : ℕ, ((PowerSeries.coeff n A_m : ℤ) : ℝ) =
      Polynomial.aeval (m : ℝ) (PowerSeries.coeff n calA) := fun n ↦ by
    rw [Polynomial.aeval_def, ← eq_intCast (algebraMap ℤ ℝ) m, Polynomial.eval₂_hom, eq_intCast]
    simp [A_m, ψ]
  have hcoeff_B : ∀ n : ℕ, ((PowerSeries.coeff n B_m : ℤ) : ℝ) =
      Polynomial.aeval (m : ℝ) (PowerSeries.coeff n calB) := fun n ↦ by
    rw [Polynomial.aeval_def, ← eq_intCast (algebraMap ℤ ℝ) m, Polynomial.eval₂_hom, eq_intCast]
    simp [B_m, ψ]
  have hsA : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n A_m : ℤ) : ℝ)‖ * r ^ n :=
    (summable_norm_calAEval (z := (m : ℝ)) (q := r)
      (by rwa [Real.norm_of_nonneg hr_pos.le]) hmr2_lt1).congr fun n ↦ by
      rw [hcoeff_A, norm_mul, norm_pow, Real.norm_of_nonneg hr_pos.le]
  have hsB : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n B_m : ℤ) : ℝ)‖ * r ^ n :=
    (summable_norm_calBEval (z := (m : ℝ)) (q := r)
      (by rwa [Real.norm_of_nonneg hr_pos.le]) hmr2_lt1).congr fun n ↦ by
      rw [hcoeff_B, norm_mul, norm_pow, Real.norm_of_nonneg hr_pos.le]
  have hs_add {f g : PowerSeries ℤ}
      (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
      (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
      Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (f + g) : ℤ) : ℝ)‖ * r ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      rw [map_add, Int.cast_add]
      exact (mul_le_mul_of_nonneg_right (norm_add_le _ _)
        (pow_nonneg hr_pos.le n)).trans_eq (add_mul _ _ _)) (hf.add hg)
  have hs_sub {f g : PowerSeries ℤ}
      (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
      (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
      Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (f - g) : ℤ) : ℝ)‖ * r ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      rw [map_sub, Int.cast_sub]
      exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
        (pow_nonneg hr_pos.le n)).trans_eq (add_mul _ _ _)) (hf.add hg)
  set D_m : PowerSeries ℤ := (1 + PowerSeries.X ^ 2) * B_m - (1 + PowerSeries.X) * A_m
  have hsB1 : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 + PowerSeries.X ^ 2) * B_m) : ℤ) : ℝ)‖ * r ^ n := by
    rw [add_mul, one_mul]; exact hs_add hsB (summable_norm_mul_X_pow B_m hsB 2)
  have hsA1 : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 + PowerSeries.X) * A_m) : ℤ) : ℝ)‖ * r ^ n := by
    rw [add_mul, one_mul, show PowerSeries.X * A_m = PowerSeries.X ^ 1 * A_m by rw [pow_one]]
    exact hs_add hsA (summable_norm_mul_X_pow A_m hsA 1)
  have hsD : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n D_m : ℤ) : ℝ)‖ * r ^ n :=
    hs_sub hsB1 hsA1
  have hsL : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 - PowerSeries.X ^ 3) * D_m) : ℤ) : ℝ)‖ * r ^ n := by
    rw [sub_mul, one_mul]; exact hs_sub hsD (summable_norm_mul_X_pow D_m hsD 3)
  have hsR : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (-(PowerSeries.X ^ 4 : PowerSeries ℤ)) : ℤ) : ℝ)‖ * r ^ n :=
    summable_of_ne_finset_zero (s := {4}) fun n hn ↦ by
      simp [PowerSeries.coeff_X_pow, Finset.notMem_singleton.mp hn]
  refine powerSeries_int_eq_of_tsum_eq hr_pos hsL hsR fun q hq ↦ ?_
  have hq_lt1 : ‖q‖ < 1 := by rw [Real.norm_eq_abs]; exact hq.trans hr_lt1
  have hmq_lt1 : ‖(m : ℝ) * q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left hq.le (abs_nonneg _)).trans_lt
      (by simpa [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos] using hmr_lt1)
  have hsum_q {f : PowerSeries ℤ}
      (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) :
      Summable fun n : ℕ ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n :=
    Summable.of_norm_bounded hf fun n ↦ by
      rw [norm_mul, Real.norm_eq_abs (q ^ n), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg q) hq.le n) (norm_nonneg _)
  have htsum_sub {f g : PowerSeries ℤ}
      (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
      (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
      (∑' n : ℕ, ((PowerSeries.coeff n (f - g) : ℤ) : ℝ) * q ^ n) =
        (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n) -
        (∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n) := by
    rw [show (fun n : ℕ ↦ ((PowerSeries.coeff n (f - g) : ℤ) : ℝ) * q ^ n) =
        fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n -
          ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n from
      funext fun n ↦ by rw [map_sub, Int.cast_sub, sub_mul], (hsum_q hf).tsum_sub (hsum_q hg)]
  have htsum_add {f g : PowerSeries ℤ}
      (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
      (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
      (∑' n : ℕ, ((PowerSeries.coeff n (f + g) : ℤ) : ℝ) * q ^ n) =
        (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n) +
        (∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n) := by
    rw [show (fun n : ℕ ↦ ((PowerSeries.coeff n (f + g) : ℤ) : ℝ) * q ^ n) =
        fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n +
          ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n from
      funext fun n ↦ by rw [map_add, Int.cast_add, add_mul], (hsum_q hf).tsum_add (hsum_q hg)]
  have hL : (∑' n : ℕ, ((PowerSeries.coeff n ((1 - PowerSeries.X ^ 3) * D_m) : ℤ) : ℝ) * q ^ n) =
      (1 - q ^ 3) * ((1 + q ^ 2) * calBEval (m : ℝ) q - (1 + q) * calAEval (m : ℝ) q) := by
    rw [sub_mul, one_mul, htsum_sub hsD (summable_norm_mul_X_pow D_m hsD 3),
      tsum_X_pow_mul_int D_m hq hsD 3]
    dsimp only [D_m]; rw [htsum_sub hsB1 hsA1]
    have hB_part : (∑' n : ℕ, ((PowerSeries.coeff n ((1 + PowerSeries.X ^ 2) * B_m) : ℤ) : ℝ) *
        q ^ n) = (1 + q ^ 2) * calBEval (m : ℝ) q := by
      rw [add_mul, one_mul, htsum_add hsB (summable_norm_mul_X_pow B_m hsB 2),
        tsum_X_pow_mul_int B_m hq hsB 2, calBEval_def, tsum_congr fun n ↦ by rw [hcoeff_B]]
      ring
    have hA_part : (∑' n : ℕ, ((PowerSeries.coeff n ((1 + PowerSeries.X) * A_m) : ℤ) : ℝ) *
        q ^ n) = (1 + q) * calAEval (m : ℝ) q := by
      rw [add_mul, one_mul, show PowerSeries.X * A_m = PowerSeries.X ^ 1 * A_m by rw [pow_one],
        htsum_add hsA (summable_norm_mul_X_pow A_m hsA 1), tsum_X_pow_mul_int A_m hq hsA 1,
        pow_one, calAEval_def, tsum_congr fun n ↦ by rw [hcoeff_A]]
      ring
    rw [hB_part, hA_part]; ring
  have hR : (∑' n : ℕ,
      ((PowerSeries.coeff n (-(PowerSeries.X ^ 4 : PowerSeries ℤ)) : ℤ) : ℝ) * q ^ n) = -q ^ 4 := by
    rw [tsum_eq_single 4]
    · simp
    · intro n hn; simp [PowerSeries.coeff_X_pow, hn]
  rw [hL, hR, mainTheorem_master_analytic hq_lt1 hmq_lt1]
  have h1q3 := one_sub_pow_ne_zero hq_lt1 (by decide : 3 ≠ 0)
  field_simp [h1q3]

/-- Formal power series bivariate master identity (`eq master bivariate`, eq. (1.6),
cleared-denominator form in $\mathbb{Z}[z]\llbracket q \rrbracket$):
$(1 - q^3) \big((1 + q^2) \mathcal{B}(z, q) - (1 + q) \mathcal{A}(z, q)\big) = -q^4$. -/
theorem mainTheorem_master_formal :
    (1 - PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA) =
      -PowerSeries.X ^ 4 := by
  refine PowerSeries.ext fun n ↦ Polynomial.funext fun m : ℤ ↦ ?_
  have h := eval_int_master_formal m
  rw [show -(PowerSeries.X ^ 4 : PowerSeries ℤ) =
      PowerSeries.map (Polynomial.evalRingHom m) (-PowerSeries.X ^ 4) by simp] at h
  simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] using
    congrArg (PowerSeries.coeff n) h

/-- Formal power series bivariate master identity (`eq master bivariate`, eq. (1.6), unit-inverse
form in $\mathbb{Z}[z]\llbracket q \rrbracket$):
$(1 + q^2) \mathcal{B}(z, q) - (1 + q) \mathcal{A}(z, q) = -q^4 (1 - q^3)^{-1}$. -/
theorem mainTheorem_master_formal_inv :
    (1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA =
      -(PowerSeries.X ^ 4 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1) := by
  have hinv := PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ 3 : PowerSeries (Polynomial ℤ)) 1
    (by simp)
  calc (1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA
      = (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * (1 - PowerSeries.X ^ 3)) *
          ((1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA) := by rw [hinv, one_mul]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * (-PowerSeries.X ^ 4) := by
          rw [mul_assoc, mainTheorem_master_formal]
    _ = -(PowerSeries.X ^ 4 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1) := by ring

/-- Analytic specialization of the master identity at $z = -1$ (`eq weighted relation`, eq. (1.7)):
for $\lVert q \rVert < 1$ over any complete normed field `𝕜`,
$(1 + q^2) \mathcal{B}(-1, q) - (1 + q) \mathcal{A}(-1, q) = -\frac{q^4}{1 - q^3}$. -/
theorem weighted_relation_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (1 + q ^ 2) * calBEval (-1 : 𝕜) q - (1 + q) * calAEval (-1 : 𝕜) q =
      -(q ^ 4 / (1 - q ^ 3)) :=
  mainTheorem_master_analytic hq (by simpa using hq)

/-- Formal signed generating function relation (`eq weighted relation`, eq. (1.7),
cleared-denominator form in $\mathbb{Z}\llbracket q \rrbracket$):
$(1 - q^3) \big((1 + q^2) B(q) - (1 + q) A(q)\big) = -q^4$. -/
theorem weighted_relation_formal :
    (1 - PowerSeries.X ^ 3) *
        ((1 + PowerSeries.X ^ 2) * genB2Signed - (1 + PowerSeries.X) * genA2Signed) =
      -PowerSeries.X ^ 4 := by
  simpa only [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_X,
    map_eval_neg_one_calA, map_eval_neg_one_calB] using eval_int_master_formal (-1)

/-- Formal signed generating function relation (`eq weighted relation`, eq. (1.7), unit-inverse
form in $\mathbb{Z}\llbracket q \rrbracket$):
$(1 + q^2) B(q) - (1 + q) A(q) = -q^4 (1 - q^3)^{-1}$. -/
theorem weighted_relation_formal_inv :
    (1 + PowerSeries.X ^ 2) * genB2Signed - (1 + PowerSeries.X) * genA2Signed =
      -(PowerSeries.X ^ 4 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1) := by
  have hinv := PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 (by simp)
  calc (1 + PowerSeries.X ^ 2) * genB2Signed - (1 + PowerSeries.X) * genA2Signed
      = (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * (1 - PowerSeries.X ^ 3)) *
          ((1 + PowerSeries.X ^ 2) * genB2Signed - (1 + PowerSeries.X) * genA2Signed) := by
            rw [hinv, one_mul]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * (-PowerSeries.X ^ 4) := by
          rw [mul_assoc, weighted_relation_formal]
    _ = -(PowerSeries.X ^ 4 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1) := by ring

private lemma coeff_invOfUnit_one_sub_X_cube (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1) =
      if n % 3 = 0 then 1 else 0 := by
  set g : PowerSeries ℤ := PowerSeries.mk fun m ↦ if m % 3 = 0 then 1 else 0
  suffices h : PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 = g by
    rw [h]; simp [g]
  have hmul : (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) * g = 1 := by
    ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [g, PowerSeries.coeff_mk]
    by_cases hm3 : 3 ≤ m
    · rw [ite_eq_left hm3, ite_eq_right (by omega : m ≠ 0),
        show (m - 3) % 3 = m % 3 by omega, sub_self]
    · rw [ite_eq_right hm3, sub_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [ite_eq_right hm0, ite_eq_right (by omega)]
  calc PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1
      = PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 *
          ((1 - PowerSeries.X ^ 3) * g) := by rw [hmul, mul_one]
    _ = (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * (1 - PowerSeries.X ^ 3)) * g := by
          rw [mul_assoc]
    _ = g := by rw [PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

/-- Exact coefficient recurrence between $b_2''(n)$ and $a_2''(n)$
(`eq weighted relation coeff`, eq. (1.8)): for every $n \in \mathbb{N}$,
$b_2''(n) + b_2''(n - 2) = a_2''(n) + a_2''(n - 1) -
\mathbf{1}_{\{n \ge 4,\, n \equiv 1 \pmod 3\}}$, with negative-index values equal to $0$. -/
theorem weighted_relation_coeff (n : ℕ) :
    b2Signed n + (if 2 ≤ n then b2Signed (n - 2) else 0) =
      a2Signed n + (if 1 ≤ n then a2Signed (n - 1) else 0) -
        (if 4 ≤ n ∧ n % 3 = 1 then 1 else 0) := by
  have hc := congrArg (PowerSeries.coeff n) weighted_relation_formal_inv
  have hB : PowerSeries.coeff n ((1 + PowerSeries.X ^ 2) * genB2Signed) =
      b2Signed n + (if 2 ≤ n then b2Signed (n - 2) else 0) := by
    rw [add_mul, one_mul, map_add, coeff_genB2Signed, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  have hA : PowerSeries.coeff n ((1 + PowerSeries.X) * genA2Signed) =
      a2Signed n + (if 1 ≤ n then a2Signed (n - 1) else 0) := by
    rw [add_mul, one_mul, show PowerSeries.X * genA2Signed = PowerSeries.X ^ 1 * genA2Signed by
      rw [pow_one], map_add, coeff_genA2Signed, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  have hR : PowerSeries.coeff n
      (-(PowerSeries.X ^ 4 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1)) =
      -(if 4 ≤ n ∧ n % 3 = 1 then (1 : ℤ) else 0) := by
    rw [map_neg, PowerSeries.coeff_X_pow_mul']
    by_cases hn4 : 4 ≤ n
    · rw [ite_eq_left hn4, coeff_invOfUnit_one_sub_X_cube]
      have hmod : (n - 4) % 3 = 0 ↔ n % 3 = 1 := by omega
      by_cases hm : n % 3 = 1
      · rw [ite_eq_left (hmod.mpr hm), ite_eq_left ⟨hn4, hm⟩]
      · rw [ite_eq_right (fun h ↦ hm (hmod.mp h)), ite_eq_right (fun h ↦ hm h.2)]
    · rw [ite_eq_right hn4, ite_eq_right (fun h ↦ hn4 h.1)]
  rw [map_sub, hB, hA, hR] at hc
  omega

end FormalAndSignedSpecialization

end Papers.arxiv_2606_11011
