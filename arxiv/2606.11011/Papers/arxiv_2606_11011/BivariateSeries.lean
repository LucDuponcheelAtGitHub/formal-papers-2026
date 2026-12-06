module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.RogersFine

/-!
# Interval-Restricted Weighted Partitions: Auxiliary $q$-Series and Shift Identities

Auxiliary $q$-series $F(z, q)$, $H(z, q)$, and the regularized product $(1 - z) H(z, q)$,
their summability and telescoping relation, the Dixit--Goswami three-parameter specialization
remark, and the shift and $k$-step iteration identities from Section 2 of Andrews, El Bachraoui,
Dhar, Goswami, and Li (arXiv:2606.11011).

## Main declarations

* **Auxiliary $q$-series and telescoping relation**: `seriesF`, `seriesH`, `seriesHReg`,
  `seriesF_def`, `seriesH_def`, `seriesHReg_def`, `summable_seriesF`, `summable_seriesH`,
  `summable_seriesHReg`, `one_sub_mul_seriesH_eq_seriesHReg`, `seriesHReg_sub_seriesF_eq`,
  `one_sub_mul_seriesH_sub_seriesF_eq`.
* **Dixit--Goswami specialization remark**: `remark_dixitGoswami_specialization`.
* **Shift and $k$-step iteration identities**: `zshift1`, `zshift2`, `ziterate1`, `ziterate2`,
  `ziterate2_succ_reg`.

## Source correspondence

* Section 1 (Eqs. (1.6) and (1.7) of arXiv:2606.11011):
  `seriesF`, `seriesH`, `seriesHReg`, `one_sub_mul_seriesH_eq_seriesHReg`.
* Section 2 (Remark 1 and Eqs. (2.1)--(2.7) of arXiv:2606.11011):
  `remark_dixitGoswami_specialization`, `zshift1`, `zshift2`, `ziterate1`, `ziterate2`,
  `ziterate2_succ_reg`, `seriesHReg_sub_seriesF_eq`, `one_sub_mul_seriesH_sub_seriesF_eq`.

-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Auxiliary $q$-series $F(z, q)$, $H(z, q)$, and $(1 - z) H(z, q)$ -/

section AuxiliarySeries

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The auxiliary $q$-series $F(z, q) = \sum_{n \ge 0} \frac{(-z q; q^2)_n q^n}{(z q^2; q^2)_n}$
over a normed field `𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def seriesF (z q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
    TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n

/-- The auxiliary $q$-series $H(z, q) = \sum_{n \ge 0} \frac{(-z q; q^2)_n q^n}{(z; q^2)_n}$
over a normed field `𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def seriesH (z q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
    TauCeti.qPochhammer z (q ^ 2) n

/-- The regularized product
$(1 - z) H(z, q) = \sum_{n \ge 0} (1 - z q^{2n}) \frac{(-z q; q^2)_n q^n}{(z q^2; q^2)_n}$,
analytic at $z = 1$, over a normed field `𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def seriesHReg (z q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (1 - z * q ^ (2 * n)) *
    (TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
      TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n)

theorem seriesF_def (z q : 𝕜) :
    seriesF z q = ∑' n : ℕ, TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
      TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n := by rfl

theorem seriesH_def (z q : 𝕜) :
    seriesH z q = ∑' n : ℕ, TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
      TauCeti.qPochhammer z (q ^ 2) n := by rfl

theorem seriesHReg_def (z q : 𝕜) :
    seriesHReg z q = ∑' n : ℕ, (1 - z * q ^ (2 * n)) *
      (TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n) := by rfl

private lemma norm_sq_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma mul_pow_sq_ne_one_of_zq_sq {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1)
    {m : ℕ} (hm : 2 ≤ m) (j : ℕ) : z * q ^ m * (q ^ 2) ^ j ≠ 1 := fun h ↦ by
  have hlt : ‖z * q ^ m * (q ^ 2) ^ j‖ < 1 := by
    rw [show z * q ^ m * (q ^ 2) ^ j = (z * q ^ 2) * q ^ (m - 2 + 2 * j) by
      rw [← pow_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega,
      norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq2
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma z_mul_sq_pow_ne_one {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1)
    (hz1 : z ≠ 1) (j : ℕ) : z * (q ^ 2) ^ j ≠ 1 := by
  cases j with
  | zero => simpa using hz1
  | succ j =>
    rw [_root_.pow_succ', ← mul_assoc]
    exact mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2) j

private lemma one_sub_neg_zq_pow_sq (z q : 𝕜) (k : ℕ) :
    1 - -z * q * (q ^ 2) ^ k = 1 + z * q ^ (2 * k + 1) := by
  rw [← pow_mul, pow_succ q (2 * k)]; ring

private lemma neg_zq_mul_pow_sq_sub {z q : 𝕜} {j : ℕ} (hj : 1 ≤ j) :
    -z * q * (q ^ 2) ^ (j - 1) = -z * q ^ (2 * j - 1) := by
  rw [← pow_mul, show 2 * j - 1 = 1 + 2 * (j - 1) by omega, pow_add, pow_one]; ring

private lemma iterate_sum_step {z q : 𝕜} (e : ℕ) (he : e ≤ 2) (k : ℕ) (hq0 : q ≠ 0)
    (hden_k : TauCeti.qPochhammer (-z * q) (q ^ 2) k ≠ 0)
    (hlast_ne : 1 + z * q ^ (2 * k + 1) ≠ 0) :
    (1 - z * q ^ (2 * k + e)) / (q * (1 + z * q ^ (2 * k + 1))) *
        (∑ j ∈ Finset.Icc 1 k, 1 / q ^ (k - j + 1) *
          (TauCeti.qPochhammer (z * q ^ (2 * j + e - 2)) (q ^ 2) (k - j + 1) /
            TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k - j + 1))) +
        (1 - z * q ^ (2 * k + e)) / (q * (1 + z * q ^ (2 * k + 1))) =
      ∑ j ∈ Finset.Icc 1 (k + 1), 1 / q ^ (k + 1 - j + 1) *
        (TauCeti.qPochhammer (z * q ^ (2 * j + e - 2)) (q ^ 2) (k + 1 - j + 1) /
          TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1)) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := Finset.mem_Icc.mp hj
    have hsub_ne : TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k - j + 1) ≠ 0 := by
      have hadd := TauCeti.qPochhammer_add (-z * q) (q ^ 2) (j - 1) (k - j + 1)
      rw [show j - 1 + (k - j + 1) = k by omega, neg_zq_mul_pow_sq_sub hjk.1] at hadd
      exact right_ne_zero_of_mul (hadd ▸ hden_k)
    have h1_odd :
        1 - -z * q ^ (2 * j - 1) * (q ^ 2) ^ (k - j + 1) = 1 + z * q ^ (2 * k + 1) := by
      rw [← pow_mul, neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_add,
        show 2 * j - 1 + 2 * (k - j + 1) = 2 * k + 1 by omega]
    rw [show k + 1 - j + 1 = (k - j + 1) + 1 by omega, pow_succ q (k - j + 1),
      TauCeti.qPochhammer_succ (z * q ^ (2 * j + e - 2)) (q ^ 2) (k - j + 1),
      TauCeti.qPochhammer_succ (-z * q ^ (2 * j - 1)) (q ^ 2) (k - j + 1),
      show z * q ^ (2 * j + e - 2) * (q ^ 2) ^ (k - j + 1) = z * q ^ (2 * k + e) by
        rw [← pow_mul, mul_assoc, ← pow_add,
          show 2 * j + e - 2 + 2 * (k - j + 1) = 2 * k + e by omega],
      h1_odd]
    set A := TauCeti.qPochhammer (z * q ^ (2 * j + e - 2)) (q ^ 2) (k - j + 1)
    set B := TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k - j + 1)
    field_simp [hq0, hsub_ne, hlast_ne]
  · rw [Nat.sub_self, zero_add, pow_one, TauCeti.qPochhammer_one, TauCeti.qPochhammer_one,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) + e - 2 = 2 * k + e by omega,
      show 1 - -z * q ^ (2 * k + 1) = 1 + z * q ^ (2 * k + 1) by ring]
    field_simp [hq0, hlast_ne]

private lemma summable_norm_mul_pow_of_tendsto {f : ℕ → 𝕜} {L q : 𝕜}
    (hq : ‖q‖ < 1) (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
    Summable fun n : ℕ ↦ ‖f n * q ^ n‖ := by
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖L‖ + 1)) ?_
  filter_upwards [hf.eventually (Metric.ball_mem_nhds L one_pos)] with n hn
  rw [dist_eq_norm] at hn; rw [norm_norm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_le_norm_sub_add (f n) L])
    (pow_nonneg (norm_nonneg q) n)

end NormedField

section CompleteField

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

/-- Summability of `seriesF z q` for $\lVert q \rVert < 1$ and $\lVert z q^2 \rVert < 1$. -/
theorem summable_seriesF {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
      TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n :=
  (summable_norm_qPochhammer_ratio hq (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2))).of_norm

/-- Summability of `seriesH z q` for $\lVert q \rVert < 1$, $\lVert z q^2 \rVert < 1$, and
$z \ne 1$. -/
theorem summable_seriesH {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1) (hz1 : z ≠ 1) :
    Summable fun n : ℕ ↦ TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
      TauCeti.qPochhammer z (q ^ 2) n :=
  (summable_norm_qPochhammer_ratio hq (z_mul_sq_pow_ne_one hq hzq2 hz1)).of_norm

private lemma summable_norm_seriesHReg {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ ‖(1 - z * q ^ (2 * n)) *
      (TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n)‖ := by
  have hq2 := norm_sq_lt_one hq
  have hlim_q : Filter.Tendsto (fun n : ℕ ↦ 1 - z * q ^ (2 * n)) Filter.atTop (nhds 1) := by
    have hp : Filter.Tendsto (fun n : ℕ ↦ z * (q ^ 2) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2).const_mul z
    simpa [pow_mul] using tendsto_const_nhds.sub hp
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.qPochhammer (-z * q) (q ^ 2) n /
        TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n)
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf (-z * q) (q ^ 2) /
        TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 2))) :=
    (TauCeti.tendsto_qPochhammer hq2 (-z * q)).div
      (TauCeti.tendsto_qPochhammer hq2 (z * q ^ 2))
      (TauCeti.qPochhammerInf_ne_zero hq2 (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2)))
  exact (summable_norm_mul_pow_of_tendsto hq (hlim_q.mul hratio)).congr fun n ↦ by congr 1; ring

/-- Summability of `seriesHReg z q` for $\lVert q \rVert < 1$ and $\lVert z q^2 \rVert < 1$. -/
theorem summable_seriesHReg {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ (1 - z * q ^ (2 * n)) *
      (TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n) :=
  (summable_norm_seriesHReg hq hzq2).of_norm

/-- For $\lVert q \rVert < 1$, $\lVert z q^2 \rVert < 1$, and $z \ne 1$,
$(1 - z) H(z, q) = \mathrm{seriesHReg}(z, q)$. -/
theorem one_sub_mul_seriesH_eq_seriesHReg {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1)
    (hz1 : z ≠ 1) :
    (1 - z) * seriesH z q = seriesHReg z q := by
  have hq2 := norm_sq_lt_one hq
  rw [seriesH_def, seriesHReg_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hzq2n := qPochhammer_ne_zero_of_forall hq2 (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2)) n
  have hzn := qPochhammer_ne_zero_of_forall hq2 (z_mul_sq_pow_ne_one hq hzq2 hz1) n
  have hshift : TauCeti.qPochhammer z (q ^ 2) n * (1 - z * q ^ (2 * n)) =
      (1 - z) * TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n := by
    have h1 := TauCeti.qPochhammer_succ z (q ^ 2) n
    rw [← pow_mul] at h1
    exact h1.symm.trans (TauCeti.qPochhammer_succ_left z (q ^ 2) n)
  set A := TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n
  set B := TauCeti.qPochhammer z (q ^ 2) n
  set C := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n
  refine mul_right_cancel₀ (mul_ne_zero hzn hzq2n) ?_
  calc (1 - z) * (A / B) * (B * C) = A / B * B * ((1 - z) * C) := by ring
    _ = A * (B * (1 - z * q ^ (2 * n))) := by rw [div_mul_cancel₀ _ hzn, ← hshift]
    _ = (1 - z * q ^ (2 * n)) * (A / C * C) * B := by rw [div_mul_cancel₀ _ hzq2n]; ring
    _ = (1 - z * q ^ (2 * n)) * (A / C) * (B * C) := by ring

/-- Telescoping relation (`eq FH-relation`, eq. (2.7)) in regularized form valid for all $z$ with
$\lVert q \rVert < 1$ and $\lVert z q^2 \rVert < 1$:
$(1 + q^2) \, \mathrm{seriesHReg}(z, q) - q (1 + q) F(z, q) = 1 - z$. -/
theorem seriesHReg_sub_seriesF_eq {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1) :
    (1 + q ^ 2) * seriesHReg z q - q * (1 + q) * seriesF z q = 1 - z := by
  have hq2 := norm_sq_lt_one hq
  let ν : ℕ → 𝕜 := fun n ↦
    TauCeti.qPochhammer (-z * q) (q ^ 2) n * q ^ n / TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n
  let u : ℕ → 𝕜 := fun n ↦ (1 - z * q ^ (2 * n)) * ν n
  have hu_sum : Summable u := summable_seriesHReg hq hzq2
  have hF_sum : Summable ν := summable_seriesF hq hzq2
  have hstep : ∀ n : ℕ, u n - u (n + 1) = (1 + q ^ 2) * u n - q * (1 + q) * ν n := fun n ↦ by
    have hden_n := qPochhammer_ne_zero_of_forall hq2
      (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2)) n
    have h1_next : 1 - z * q ^ (2 * (n + 1)) ≠ 0 := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, ← mul_assoc, pow_mul]
      exact sub_ne_zero.mpr (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2) n).symm
    have hu_succ : u (n + 1) = q * (1 + z * q ^ (2 * n + 1)) * ν n := by
      dsimp only [u, ν]
      rw [TauCeti.qPochhammer_succ (-z * q) (q ^ 2) n,
        TauCeti.qPochhammer_succ (z * q ^ 2) (q ^ 2) n, pow_succ q n,
        show z * q ^ 2 * (q ^ 2) ^ n = z * q ^ (2 * (n + 1)) by
          rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; omega,
        one_sub_neg_zq_pow_sq z q n]
      set A := TauCeti.qPochhammer (-z * q) (q ^ 2) n
      set B := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n
      field_simp [hden_n, h1_next]
    rw [hu_succ]; dsimp only [u]; rw [pow_succ q (2 * n)]; ring
  have htel : HasSum (fun n ↦ u n - u (n + 1)) (u 0) := by
    have hshift : Summable (fun n ↦ u (n + 1)) := hu_sum.comp_injective Nat.succ_injective
    have heq : (∑' n, u n) - (∑' n, u (n + 1)) = u 0 := by rw [hu_sum.tsum_eq_zero_add]; ring
    exact heq ▸ hu_sum.hasSum.sub hshift.hasSum
  have hlin : HasSum (fun n ↦ (1 + q ^ 2) * u n - q * (1 + q) * ν n)
      ((1 + q ^ 2) * seriesHReg z q - q * (1 + q) * seriesF z q) :=
    (hu_sum.hasSum.mul_left (1 + q ^ 2)).sub (hF_sum.hasSum.mul_left (q * (1 + q)))
  have hu0 : u 0 = 1 - z := by simp [u, ν]
  exact hu0 ▸ hlin.unique (htel.congr_fun fun n ↦ (hstep n).symm)

/-- Telescoping relation (`eq FH-relation`, eq. (2.7)) for $z \ne 1$:
$(1 + q^2)(1 - z) H(z, q) - q (1 + q) F(z, q) = 1 - z$. -/
theorem one_sub_mul_seriesH_sub_seriesF_eq {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1)
    (hz1 : z ≠ 1) :
    (1 + q ^ 2) * ((1 - z) * seriesH z q) - q * (1 + q) * seriesF z q = 1 - z := by
  rw [one_sub_mul_seriesH_eq_seriesHReg hq hzq2 hz1]; exact seriesHReg_sub_seriesF_eq hq hzq2

end CompleteField

end AuxiliarySeries

/-! ### Remark 1: Dixit--Goswami three-parameter specialization -/

section DixitGoswamiRemark

/-- Specialization of the three-parameter Dixit--Goswami identity (`eq DG three parameter`) at
$\gamma = 0$ recovers the Andrews--Subbarao--Vidyasagar summation (`Andr-Subb-Vidy`,
`rem DG specialization`). -/
theorem remark_dixitGoswami_specialization {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x y q : 𝕜} (hq : ‖q‖ < 1) (hy0 : y ≠ 0) (hxy : x * q ≠ y)
    (hy : TauCeti.qPochhammerInf y q ≠ 0) :
    (∑' n : ℕ,
        TauCeti.qPochhammer x q n * TauCeti.qPochhammer (0 : 𝕜) q n /
          (TauCeti.qPochhammer y q n * TauCeti.qPochhammer (x * 0 * q ^ 2 / y) q n) * q ^ n) =
      (∑' n : ℕ, TauCeti.qPochhammer x q n / TauCeti.qPochhammer y q n * q ^ n) ∧
    (∑' n : ℕ, TauCeti.qPochhammer x q n / TauCeti.qPochhammer y q n * q ^ n) =
      q * TauCeti.qPochhammerInf x q / (y * TauCeti.qPochhammerInf y q * (1 - x * q / y)) +
        (1 - q / y) / (1 - x * q / y) :=
  ⟨tsum_congr fun _ ↦ by simp, QCalculus.tsum_dixitGoswami_zero_right hq hy0 hxy hy⟩

end DixitGoswamiRemark

/-! ### Shift and iteration identities (eqs. (2.3)–(2.6)) -/

section ShiftAndIterate

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma q_shift_step {a b q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : 1 - a ≠ 0)
    (hb : ∀ j : ℕ, b * (q ^ 2) ^ j ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (a * q ^ 2) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (b * q ^ 2) (q ^ 2) n) =
      (1 - b) / (q * (1 - a)) *
        (∑' n : ℕ, TauCeti.qPochhammer a (q ^ 2) n * q ^ n /
          TauCeti.qPochhammer b (q ^ 2) n) -
      (1 - b) / (q * (1 - a)) := by
  have hq2 := norm_sq_lt_one hq
  have hb_shift : ∀ j : ℕ, b * q ^ 2 * (q ^ 2) ^ j ≠ 1 := fun j ↦ by
    rw [mul_assoc, ← _root_.pow_succ']; exact hb (j + 1)
  have hs := (summable_norm_qPochhammer_ratio (a := a) hq hb).of_norm
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr (by simpa using (hb 0).symm)
  rw [hs.tsum_eq_zero_add]
  simp only [TauCeti.qPochhammer_zero, pow_zero, mul_one, div_one]
  rw [mul_add, mul_one, add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hbn := qPochhammer_ne_zero_of_forall hq2 hb_shift n
  rw [TauCeti.qPochhammer_succ_left a (q ^ 2) n, TauCeti.qPochhammer_succ_left b (q ^ 2) n,
    pow_succ q n]
  set A := TauCeti.qPochhammer (a * q ^ 2) (q ^ 2) n
  set B := TauCeti.qPochhammer (b * q ^ 2) (q ^ 2) n
  field_simp [hq0, ha, h1b, hbn]

/-- First shift identity (`eq zshift1`, eq. (2.3)): for $k \ge 1$, $\lVert q \rVert < 1$,
$\lVert z q^2 \rVert < 1$, $q \ne 0$, and $1 + z q^{2k - 1} \ne 0$. -/
theorem zshift1 {z q : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1)
    (hq0 : q ≠ 0) (hden : 1 + z * q ^ (2 * k - 1) ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * k + 1)) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ (2 * k + 2)) (q ^ 2) n) =
      (1 - z * q ^ (2 * k)) / (q * (1 + z * q ^ (2 * k - 1))) *
        (∑' n : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * k - 1)) (q ^ 2) n * q ^ n /
          TauCeti.qPochhammer (z * q ^ (2 * k)) (q ^ 2) n) -
      (1 - z * q ^ (2 * k)) / (q * (1 + z * q ^ (2 * k - 1))) := by
  have ha : -z * q ^ (2 * k - 1) * q ^ 2 = -z * q ^ (2 * k + 1) := by
    rw [mul_assoc, ← pow_add, show 2 * k - 1 + 2 = 2 * k + 1 by omega]
  have hb : z * q ^ (2 * k) * q ^ 2 = z * q ^ (2 * k + 2) := by rw [mul_assoc, ← pow_add]
  have h1a : 1 - (-z * q ^ (2 * k - 1)) = 1 + z * q ^ (2 * k - 1) := by ring
  simpa only [ha, hb, h1a] using q_shift_step (a := -z * q ^ (2 * k - 1)) (b := z * q ^ (2 * k))
    hq hq0 (h1a.symm ▸ hden) (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (by omega))

/-- Second shift identity (`eq zshift2`, eq. (2.4)): for $k \ge 1$, $\lVert q \rVert < 1$,
$\lVert z q^2 \rVert < 1$, $q \ne 0$, $1 + z q^{2k - 1} \ne 0$, and ($k = 1 \Rightarrow z \ne 1$).
-/
theorem zshift2 {z q : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1)
    (hq0 : q ≠ 0) (hden : 1 + z * q ^ (2 * k - 1) ≠ 0) (hz1 : k = 1 → z ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * k + 1)) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ (2 * k)) (q ^ 2) n) =
      (1 - z * q ^ (2 * k - 2)) / (q * (1 + z * q ^ (2 * k - 1))) *
        (∑' n : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * k - 1)) (q ^ 2) n * q ^ n /
          TauCeti.qPochhammer (z * q ^ (2 * k - 2)) (q ^ 2) n) -
      (1 - z * q ^ (2 * k - 2)) / (q * (1 + z * q ^ (2 * k - 1))) := by
  have ha : -z * q ^ (2 * k - 1) * q ^ 2 = -z * q ^ (2 * k + 1) := by
    rw [mul_assoc, ← pow_add, show 2 * k - 1 + 2 = 2 * k + 1 by omega]
  have hb : z * q ^ (2 * k - 2) * q ^ 2 = z * q ^ (2 * k) := by
    rw [mul_assoc, ← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
  have h1a : 1 - (-z * q ^ (2 * k - 1)) = 1 + z * q ^ (2 * k - 1) := by ring
  have hb_ne : ∀ j : ℕ, z * q ^ (2 * k - 2) * (q ^ 2) ^ j ≠ 1 := by
    by_cases hk1 : k = 1
    · subst hk1; simpa using z_mul_sq_pow_ne_one hq hzq2 (hz1 rfl)
    · exact mul_pow_sq_ne_one_of_zq_sq hq hzq2 (by omega)
  simpa only [ha, hb, h1a] using q_shift_step (a := -z * q ^ (2 * k - 1))
    (b := z * q ^ (2 * k - 2)) hq hq0 (h1a.symm ▸ hden) hb_ne

/-- First $k$-step iteration identity (`eq ziterate1`, eq. (2.5)) for $k \in \mathbb{N}$,
$\lVert q \rVert < 1$, $\lVert z q^2 \rVert < 1$, $q \ne 0$, and $(-z q; q^2)_k \ne 0$. -/
theorem ziterate1 {z q : 𝕜} (k : ℕ) (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1) (hq0 : q ≠ 0)
    (hden : TauCeti.qPochhammer (-z * q) (q ^ 2) k ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * k + 1)) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ (2 * k + 2)) (q ^ 2) n) =
      1 / q ^ k * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
        TauCeti.qPochhammer (-z * q) (q ^ 2) k) * seriesF z q -
      ∑ j ∈ Finset.Icc 1 k, 1 / q ^ (k - j + 1) *
        (TauCeti.qPochhammer (z * q ^ (2 * j)) (q ^ 2) (k - j + 1) /
          TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k - j + 1)) := by
  induction k with
  | zero => simp [seriesF_def]
  | succ k ih =>
    have hsplit_den := TauCeti.qPochhammer_succ (-z * q) (q ^ 2) k
    have hden_k := left_ne_zero_of_mul (hsplit_den ▸ hden)
    have hlast_ne : 1 + z * q ^ (2 * k + 1) ≠ 0 :=
      one_sub_neg_zq_pow_sq z q k ▸ right_ne_zero_of_mul (hsplit_den ▸ hden)
    rw [zshift1 (Nat.succ_pos k) hq hzq2 hq0
      (by simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hlast_ne),
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by ring, ih hden_k]
    have hc_head : (1 - z * q ^ (2 * k + 2)) / (q * (1 + z * q ^ (2 * k + 1))) *
        (1 / q ^ k * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
          TauCeti.qPochhammer (-z * q) (q ^ 2) k) * seriesF z q) =
        1 / q ^ (k + 1) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) (k + 1) /
          TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)) * seriesF z q := by
      rw [TauCeti.qPochhammer_succ (z * q ^ 2) (q ^ 2) k, hsplit_den, pow_succ q k,
        show z * q ^ 2 * (q ^ 2) ^ k = z * q ^ (2 * k + 2) by
          rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; omega, one_sub_neg_zq_pow_sq z q k]
      set A := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k
      set B := TauCeti.qPochhammer (-z * q) (q ^ 2) k
      field_simp [hq0, hden_k, hlast_ne]
    have hc_sum := iterate_sum_step 2 (le_refl 2) k hq0 hden_k hlast_ne
    simp only [Nat.add_sub_cancel] at hc_sum
    linear_combination hc_head - hc_sum

/-- Second $k$-step iteration identity (`eq ziterate2`, eq. (2.6)) for $k \in \mathbb{N}$,
$\lVert q \rVert < 1$, $\lVert z q^2 \rVert < 1$, $q \ne 0$, $z \ne 1$, and
$(-z q; q^2)_k \ne 0$. -/
theorem ziterate2 {z q : 𝕜} (k : ℕ) (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1) (hq0 : q ≠ 0)
    (hz1 : z ≠ 1) (hden : TauCeti.qPochhammer (-z * q) (q ^ 2) k ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * k + 1)) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ (2 * k)) (q ^ 2) n) =
      1 / q ^ k * (TauCeti.qPochhammer z (q ^ 2) k /
        TauCeti.qPochhammer (-z * q) (q ^ 2) k) * seriesH z q -
      ∑ j ∈ Finset.Icc 1 k, 1 / q ^ (k - j + 1) *
        (TauCeti.qPochhammer (z * q ^ (2 * j - 2)) (q ^ 2) (k - j + 1) /
          TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k - j + 1)) := by
  induction k with
  | zero => simp [seriesH_def]
  | succ k ih =>
    have hsplit_den := TauCeti.qPochhammer_succ (-z * q) (q ^ 2) k
    have hden_k := left_ne_zero_of_mul (hsplit_den ▸ hden)
    have hlast_ne : 1 + z * q ^ (2 * k + 1) ≠ 0 :=
      one_sub_neg_zq_pow_sq z q k ▸ right_ne_zero_of_mul (hsplit_den ▸ hden)
    rw [zshift2 (Nat.succ_pos k) hq hzq2 hq0
      (by simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hlast_ne) (fun _ ↦ hz1),
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega, ih hden_k]
    have hc_head : (1 - z * q ^ (2 * k)) / (q * (1 + z * q ^ (2 * k + 1))) *
        (1 / q ^ k * (TauCeti.qPochhammer z (q ^ 2) k /
          TauCeti.qPochhammer (-z * q) (q ^ 2) k) * seriesH z q) =
        1 / q ^ (k + 1) * (TauCeti.qPochhammer z (q ^ 2) (k + 1) /
          TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)) * seriesH z q := by
      rw [TauCeti.qPochhammer_succ z (q ^ 2) k, hsplit_den, pow_succ q k,
        one_sub_neg_zq_pow_sq z q k, ← pow_mul]
      set A := TauCeti.qPochhammer z (q ^ 2) k
      set B := TauCeti.qPochhammer (-z * q) (q ^ 2) k
      field_simp [hq0, hden_k, hlast_ne]
    have hc_sum := iterate_sum_step 0 (Nat.zero_le 2) k hq0 hden_k hlast_ne
    simp only [add_zero] at hc_sum
    linear_combination hc_head - hc_sum

private lemma zshift2_one_reg {z q : 𝕜} (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1) (hq0 : q ≠ 0)
    (hden : 1 + z * q ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer (-z * q ^ 3) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n) =
      1 / (q * (1 + z * q)) * seriesHReg z q - (1 - z) / (q * (1 + z * q)) := by
  have hq2 := norm_sq_lt_one hq
  have hs := summable_seriesHReg hq hzq2
  rw [seriesHReg_def, hs.tsum_eq_zero_add]
  simp only [mul_zero, pow_zero, mul_one, TauCeti.qPochhammer_zero, div_one]
  rw [mul_add, one_div_mul_eq_div, add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_succ_left (-z * q) (q ^ 2) n,
    TauCeti.qPochhammer_succ (z * q ^ 2) (q ^ 2) n,
    show -z * q * q ^ 2 = -z * q ^ 3 by ring,
    show 1 - -z * q = 1 + z * q by ring,
    show z * q ^ 2 * (q ^ 2) ^ n = z * q ^ (2 * (n + 1)) by
      rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; omega,
    pow_succ q n]
  have h1_next : 1 - z * q ^ (2 * (n + 1)) ≠ 0 := by
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, ← mul_assoc, pow_mul]
    exact sub_ne_zero.mpr (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2) n).symm
  have hdn := qPochhammer_ne_zero_of_forall hq2 (mul_pow_sq_ne_one_of_zq_sq hq hzq2 (le_refl 2)) n
  set A := TauCeti.qPochhammer (-z * q ^ 3) (q ^ 2) n
  set B := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) n
  set t := 1 - z * q ^ (2 * (n + 1))
  set s := 1 + z * q
  field_simp [hq0, hden, h1_next, hdn]

/-- Regularized $(k + 1)$-step form of the second iteration identity (`eq ziterate2`, eq. (2.6))
using `seriesHReg`, valid for all $z$ (including $z = 1$) whenever $\lVert q \rVert < 1$,
$\lVert z q^2 \rVert < 1$, $q \ne 0$, and $(-z q; q^2)_{k + 1} \ne 0$. -/
theorem ziterate2_succ_reg {z q : 𝕜} (k : ℕ) (hq : ‖q‖ < 1) (hzq2 : ‖z * q ^ 2‖ < 1)
    (hq0 : q ≠ 0) (hden : TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1) ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) n * q ^ n /
        TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) n) =
      1 / q ^ (k + 1) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
        TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)) * seriesHReg z q -
      ∑ j ∈ Finset.Icc 1 (k + 1), 1 / q ^ (k + 1 - j + 1) *
        (TauCeti.qPochhammer (z * q ^ (2 * j - 2)) (q ^ 2) (k + 1 - j + 1) /
          TauCeti.qPochhammer (-z * q ^ (2 * j - 1)) (q ^ 2) (k + 1 - j + 1)) := by
  induction k with
  | zero =>
    have h1zq : 1 + z * q ≠ 0 := by
      simpa [TauCeti.qPochhammer_one, show 1 - -z * q = 1 + z * q by ring] using hden
    simp only [zero_add, pow_one, mul_one, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, pow_zero]
    rw [zshift2_one_reg hq hzq2 hq0 h1zq, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
      show 1 - -z * q = 1 + z * q by ring]
    set s := 1 + z * q
    field_simp [hq0, h1zq]
  | succ k ih =>
    have hsplit_den := TauCeti.qPochhammer_succ (-z * q) (q ^ 2) (k + 1)
    have hden_k := left_ne_zero_of_mul (hsplit_den ▸ hden)
    have hlast_ne : 1 + z * q ^ (2 * (k + 1) + 1) ≠ 0 :=
      one_sub_neg_zq_pow_sq z q (k + 1) ▸ right_ne_zero_of_mul (hsplit_den ▸ hden)
    rw [zshift2 (by omega : 1 ≤ k + 2) hq hzq2 hq0
      (by simpa [show 2 * (k + 2) - 1 = 2 * (k + 1) + 1 by omega] using hlast_ne) (by omega),
      show 2 * (k + 2) - 1 = 2 * (k + 1) + 1 by omega,
      show 2 * (k + 2) - 2 = 2 * (k + 1) by omega, ih hden_k]
    have hc_head : (1 - z * q ^ (2 * (k + 1))) / (q * (1 + z * q ^ (2 * (k + 1) + 1))) *
        (1 / q ^ (k + 1) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k /
          TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)) * seriesHReg z q) =
        1 / q ^ (k + 2) * (TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) (k + 1) /
          TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 2)) * seriesHReg z q := by
      rw [TauCeti.qPochhammer_succ (z * q ^ 2) (q ^ 2) k, hsplit_den, pow_succ q (k + 1),
        one_sub_neg_zq_pow_sq z q (k + 1),
        show z * q ^ 2 * (q ^ 2) ^ k = z * q ^ (2 * (k + 1)) by
          rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; omega]
      set A := TauCeti.qPochhammer (z * q ^ 2) (q ^ 2) k
      set B := TauCeti.qPochhammer (-z * q) (q ^ 2) (k + 1)
      set t := 1 - z * q ^ (2 * (k + 1))
      field_simp [hq0, hden_k, hlast_ne]
    have hc_sum := iterate_sum_step 0 (Nat.zero_le 2) (k + 1) hq0 hden_k hlast_ne
    simp only [add_zero] at hc_sum
    linear_combination hc_head - hc_sum

end ShiftAndIterate

end Papers.arxiv_2606_11011
