module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v2), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.Defs
public import Papers.arxiv_2606_12529.FaaDiBrunoBell
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# Double-Scaling Expansion, Perturbative `E_n` Recurrence, and Bell Transseries

Formalization of Sections 4.5, 5.3, and 5.4 of `arXiv:2606.12529v2` under standard Lean axioms,
building on the Section 4.4 and Appendix E.1 Bell-polynomial machinery in
`Papers.arxiv_2606_12529.FaaDiBrunoBell`:

1. **Section 4.5**: double-scaling identities (`E * ℰ = q (1 - s^2)^{3/4}`,
   `ℏ^3 E^4 = (1 - s^2)^3`, `s^2 = 1 - ℏ E^{4/3}`), formal Laurent series `wkbSeriesT` for
   `T_n(x)`, formal Taylor jet composition `compWithScaledE` for `T_k(E * ℰ)`, exact Bell formula
   `factorial_mul_seriesD_compWithScaledE` for `n! D_n(T_k(E * ℰ))`, `wkbAlphaCoeff`, and the
   existence and uniqueness of `wkbESeries` solving `α_n = 0` (`n ≥ 1`).
2. **Sections 5.3–5.4**: non-perturbative `β_n`, `exp β`, `wkbEta`, `log(1 + e^β)` starting at
   `n = 1`, `wkbTransseriesSectorCoeff` (`T_n^{(k)}`), `wkbTransseriesT` (`𝒯_n^±`), and the
   resummed `E_n` recurrence `wkbESeries_resummed_recurrence`.

## Source correspondence

- `article.tex` (`arXiv:2606.12529v2`): `\label{E defn}`, `\label{resummed E recursion}`.

## Formalization notes

- Sections 4.5 (line 1021) and 5.4 (line 1263) write `D_1(T_0(E ℰ))` (resp.
  `D_1(S_±[T_0^±](E ℰ))`) in the denominator of `E_n`; since
  `D_1(T_0(E ℰ)) = ℰ T_0'(ℰ) E_1` (`seriesD_one_compWithScaledE`), that expression carries an
  extraneous factor `ℰ E_1`. The true denominator is `ℰ (ν + T_0'(ℰ))`.
- Section 5.3 (line 1179) starts the sum inside `log(1 + η ∑ ...)` at `n = 0` instead of `n = 1`.
-/

namespace Papers.arxiv_2606_12529

open Complex Polynomial Finset
open scoped Real

public section

/-! ### Section 4.5: Double scaling, `T_n(x)`, and perturbative `E_n` recurrence -/

/-- Double-scaling relation `E * ℰ = q * (1 - s^2)^{3/4}`. -/
theorem double_scaling_mul_eps (q s eps : ℂ) (heps : eps ≠ 0) :
    (q * (1 - s ^ 2) ^ (3 / 4 : ℂ) / eps) * eps = q * (1 - s ^ 2) ^ (3 / 4 : ℂ) :=
  div_mul_cancel₀ _ heps

/-- Principal-branch power identity `(z^{3/4})^{4/3} = z` for all `z : ℂ`. -/
theorem cpow_three_fourths_four_thirds (z : ℂ) :
    (z ^ (3 / 4 : ℂ)) ^ (4 / 3 : ℂ) = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have harg : -Real.pi < (Complex.log z * (3 / 4 : ℂ)).im ∧
        (Complex.log z * (3 / 4 : ℂ)).im ≤ Real.pi := by
      have h1 : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
      have h2 : z.arg ≤ Real.pi := Complex.arg_le_pi z
      have him : (Complex.log z * (3 / 4 : ℂ)).im = z.arg * (3 / 4 : ℝ) := by
        simp [Complex.log_im]
      rw [him]
      constructor <;> linarith [Real.pi_pos]
    rw [← Complex.cpow_mul (4 / 3 : ℂ) harg.1 harg.2]
    norm_num

/-- Unconditional fourth-power double-scaling identity `ℏ^3 E^4 = (1 - s^2)^3`. -/
theorem double_scaling_cube_pow_eq {q s eps : ℂ} (hq : q ≠ 0) (heps : eps ≠ 0) :
    ((q / eps) ^ (-4 / 3 : ℂ)) ^ 3 * (q * (1 - s ^ 2) ^ (3 / 4 : ℂ) / eps) ^ 4 =
      (1 - s ^ 2) ^ 3 := by
  have hw : q / eps ≠ 0 := div_ne_zero hq heps
  have hhbar : ((q / eps) ^ (-4 / 3 : ℂ)) ^ 3 = (q / eps) ^ (-4 : ℂ) := by
    rw [← Complex.cpow_mul_nat, show (-4 / 3 : ℂ) * (3 : ℕ) = (-4 : ℂ) by norm_num]
  have h1s : ((1 - s ^ 2) ^ (3 / 4 : ℂ)) ^ 4 = (1 - s ^ 2) ^ 3 := by
    by_cases h0 : 1 - s ^ 2 = 0
    · simp [h0]
    · rw [← Complex.cpow_mul_nat,
        show (3 / 4 : ℂ) * (4 : ℕ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hsplit : (q * (1 - s ^ 2) ^ (3 / 4 : ℂ) / eps) ^ 4 =
      (q / eps) ^ 4 * ((1 - s ^ 2) ^ (3 / 4 : ℂ)) ^ 4 := by ring
  have hw4 : (q / eps) ^ (-4 : ℂ) * (q / eps) ^ 4 = 1 := by
    rw [show (-4 : ℂ) = -((4 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero 4 hw)]
  rw [hhbar, hsplit, h1s, ← mul_assoc, hw4, one_mul]

/-- Branch-consistent double-scaling relation `s^2 = 1 - ℏ E^{4/3}`. -/
theorem double_scaling_s_sq_eq {q s eps : ℂ} (hq : q ≠ 0) (heps : eps ≠ 0)
    (harg1 : -Real.pi < (q / eps).arg + ((1 - s ^ 2) ^ (3 / 4 : ℂ)).arg)
    (harg2 : (q / eps).arg + ((1 - s ^ 2) ^ (3 / 4 : ℂ)).arg ≤ Real.pi) :
    s ^ 2 =
      1 - ((q / eps) ^ (-4 / 3 : ℂ)) *
        (q * (1 - s ^ 2) ^ (3 / 4 : ℂ) / eps) ^ (4 / 3 : ℂ) := by
  have hw : q / eps ≠ 0 := div_ne_zero hq heps
  by_cases h0 : 1 - s ^ 2 = 0
  · have hs2 : s ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    simp [hs2]
  · have hmul : ((q / eps) * (1 - s ^ 2) ^ (3 / 4 : ℂ)) ^ (4 / 3 : ℂ) =
        (q / eps) ^ (4 / 3 : ℂ) * ((1 - s ^ 2) ^ (3 / 4 : ℂ)) ^ (4 / 3 : ℂ) :=
      TauCeti.mul_cpow_of_arg_add_mem ⟨harg1, harg2⟩ (4 / 3 : ℂ)
    have hrewrite : q * (1 - s ^ 2) ^ (3 / 4 : ℂ) / eps =
        (q / eps) * (1 - s ^ 2) ^ (3 / 4 : ℂ) := by ring
    rw [hrewrite, hmul, cpow_three_fourths_four_thirds]
    have hcancel : (q / eps) ^ (-4 / 3 : ℂ) * (q / eps) ^ (4 / 3 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hw]
      norm_num
    calc
      s ^ 2 = 1 - (1 - s ^ 2) := by ring
      _ = 1 - ((q / eps) ^ (-4 / 3 : ℂ) * (q / eps) ^ (4 / 3 : ℂ)) * (1 - s ^ 2) := by
            rw [hcancel, one_mul]
      _ = 1 - (q / eps) ^ (-4 / 3 : ℂ) * ((q / eps) ^ (4 / 3 : ℂ) * (1 - s ^ 2)) := by ring

/-- Formal power series in `u = x⁻¹` representing the asymptotic expansion
`T_n(x) = ∑_{m ≥ ⌈(n+1)/2⌉} c_{m, 2m - n} x^{1 - 2m}`. -/
noncomputable def wkbSeriesT (c : ℕ → ℕ → ℂ) (n : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun r ↦
    if Odd r ∧ n / 2 + 1 ≤ (r + 1) / 2 then c ((r + 1) / 2) ((r + 1) - n) else 0

theorem wkbSeriesT_def :
    wkbSeriesT = fun c n ↦ PowerSeries.mk fun r ↦
      if Odd r ∧ n / 2 + 1 ≤ (r + 1) / 2 then c ((r + 1) / 2) ((r + 1) - n) else 0 := by
  rfl

@[simp]
theorem constantCoeff_wkbSeriesT (c : ℕ → ℕ → ℂ) (n : ℕ) :
    PowerSeries.constantCoeff (wkbSeriesT c n) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, wkbSeriesT_def, PowerSeries.coeff_mk]
  simp

theorem coeff_odd_wkbSeriesT (c : ℕ → ℕ → ℂ) (n m : ℕ) (hm : n / 2 + 1 ≤ m) :
    PowerSeries.coeff (2 * m - 1) (wkbSeriesT c n) = c m (2 * m - n) := by
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 (n / 2)) hm
  have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
  have hsub : 2 * m - 1 + 1 - n = 2 * m - n := by omega
  rw [wkbSeriesT_def, PowerSeries.coeff_mk,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hodd, by omega⟩ h, hdiv, hsub]

/-- Partial sum agreement: evaluating the `2M`-truncation of `wkbSeriesT c n` at `x⁻¹` recovers
the finite Laurent sum `∑_{m = ⌈(n+1)/2⌉}^{M} c_{m, 2m-n} x^{1 - 2m}`. -/
theorem eval_trunc_wkbSeriesT_inv (c : ℕ → ℕ → ℂ) (n M : ℕ) {x : ℂ} (hx : x ≠ 0) :
    (PowerSeries.trunc (2 * M) (wkbSeriesT c n)).eval x⁻¹ =
      ∑ m ∈ Finset.Icc (n / 2 + 1) M, c m (2 * m - n) * x ^ (1 - 2 * (m : ℤ)) := by
  rw [← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply]
  refine Finset.sum_bij_ne_zero (fun r _ _ ↦ (r + 1) / 2) ?_ ?_ ?_ ?_
  · intro r hr hne
    rw [Finset.mem_range] at hr
    rw [wkbSeriesT_def, PowerSeries.coeff_mk] at hne
    split_ifs at hne with hcond
    · rw [Finset.mem_Icc]
      obtain ⟨k, hk⟩ := hcond.1
      omega
    · exact absurd (zero_mul _) hne
  · intro r₁ _ hne₁ r₂ _ hne₂ heq
    rw [wkbSeriesT_def, PowerSeries.coeff_mk] at hne₁ hne₂
    split_ifs at hne₁ with hc₁
    · split_ifs at hne₂ with hc₂
      · obtain ⟨k₁, hk₁⟩ := hc₁.1
        obtain ⟨k₂, hk₂⟩ := hc₂.1
        omega
      · exact absurd (zero_mul _) hne₂
    · exact absurd (zero_mul _) hne₁
  · intro m hm hne
    rw [Finset.mem_Icc] at hm
    have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 (n / 2)) hm.1
    refine ⟨2 * m - 1, Finset.mem_range.mpr (by omega), ?_, by omega⟩
    rw [coeff_odd_wkbSeriesT c n m hm.1]
    have hxpow : (x⁻¹) ^ (2 * m - 1) = x ^ (1 - 2 * (m : ℤ)) := by
      have hexp : (1 - 2 * (m : ℤ)) = -((2 * m - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, inv_pow]
    rw [hxpow]
    exact hne
  · intro r _ hne
    rw [wkbSeriesT_def, PowerSeries.coeff_mk] at hne ⊢
    split_ifs with hc
    · obtain ⟨k, hk⟩ := hc.1
      have hsub : r + 1 - n = 2 * ((r + 1) / 2) - n := by omega
      have hpow : (x⁻¹) ^ r = x ^ (1 - 2 * (((r + 1) / 2 : ℕ) : ℤ)) := by
        have hexp : (1 : ℤ) - 2 * (((r + 1) / 2 : ℕ) : ℤ) = 1 - ((r + 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_sub₀ hx, zpow_one, zpow_natCast, pow_succ', div_mul_eq_div_div,
          div_self hx, one_div, inv_pow]
      rw [hsub, hpow]
    · exfalso; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, zero_mul] at hne; exact hne rfl

/-- Formal Taylor series around a base point `ℰ` generated by a derivative jet `d : ℕ → ℂ`
(where `d i` represents `∂^i T_k(x) / ∂x^i |_{x = ℰ}`). -/
noncomputable def taylorSeriesOfDeriv (d : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun i ↦ ((i.factorial : ℂ)⁻¹) * d i

theorem taylorSeriesOfDeriv_def :
    taylorSeriesOfDeriv = fun d ↦ PowerSeries.mk fun i ↦ ((i.factorial : ℂ)⁻¹) * d i := by
  rfl

@[simp]
theorem coeff_taylorSeriesOfDeriv (d : ℕ → ℂ) (i : ℕ) :
    PowerSeries.coeff i (taylorSeriesOfDeriv d) = ((i.factorial : ℂ)⁻¹) * d i := by
  rw [taylorSeriesOfDeriv_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_taylorSeriesOfDeriv (d : ℕ → ℂ) :
    PowerSeries.constantCoeff (taylorSeriesOfDeriv d) = d 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorSeriesOfDeriv]
  simp

/-- Formal composition `T_k(E * ℰ)` around `E = 1`: substituting
`E * ℰ - ℰ = ℰ • (E - 1)` into `taylorSeriesOfDeriv d`. -/
noncomputable def compWithScaledE (d : ℕ → ℂ) (eps : ℂ) (E : PowerSeries ℂ) : PowerSeries ℂ :=
  (taylorSeriesOfDeriv d).subst (eps • (E - 1))

theorem compWithScaledE_def :
    compWithScaledE = fun d eps E ↦ (taylorSeriesOfDeriv d).subst (eps • (E - 1)) := by
  rfl

theorem compWithScaledE_apply (d : ℕ → ℂ) (eps : ℂ) (E : PowerSeries ℂ) :
    compWithScaledE d eps E = (taylorSeriesOfDeriv d).subst (eps • (E - 1)) := by
  rfl

@[simp]
theorem constantCoeff_compWithScaledE (d : ℕ → ℂ) (eps : ℂ) {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    PowerSeries.constantCoeff (compWithScaledE d eps E) = d 0 := by
  rw [compWithScaledE_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_subst_zero_of_constantCoeff_zero (by simp [hE]), constantCoeff_taylorSeriesOfDeriv]

theorem seriesD_zero_compWithScaledE (d : ℕ → ℂ) (eps : ℂ) {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    seriesD 0 (compWithScaledE d eps E) = d 0 := by
  rw [seriesD_eq_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_compWithScaledE d eps hE]

/-- Exact Bell formula for `n! D_n(T_k(E * ℰ))` (line 1012 of `article.tex`):
`n! D_n(T_k(E * ℰ)) = ∑_{i=1}^n ℰ^i (∂^i T_k(ℰ)) B_{n, i}(1! E_1, ..., n! E_n)`. -/
theorem factorial_mul_seriesD_compWithScaledE {d : ℕ → ℂ} {eps : ℂ} {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℂ) * seriesD n (compWithScaledE d eps E) =
      ∑ i ∈ Finset.Icc 1 n,
        eps ^ i * d i *
          Combinatorics.incompleteBellPoly n i
            (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j E) := by
  have hsub0 : PowerSeries.constantCoeff (eps • (E - 1)) = 0 := by simp [hE]
  rw [seriesD_eq_coeff, compWithScaledE_apply, faa_di_bruno_coeff_subst hsub0 hn]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hci : PowerSeries.coeff i (taylorSeriesOfDeriv d) * (i.factorial : ℂ) = d i := by
    rw [coeff_taylorSeriesOfDeriv]
    field_simp
  have hcongr : Combinatorics.incompleteBellPoly n i
        (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j (eps • (E - 1))) =
      Combinatorics.incompleteBellPoly n i
        (fun j ↦ eps * ((j.factorial : ℂ) * PowerSeries.coeff j E)) := by
    refine Combinatorics.incompleteBellPoly_congr fun j hj1 _ ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub,
      show PowerSeries.coeff j (1 : PowerSeries ℂ) = 0 from by
        rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hj1)],
      sub_zero]
    ring
  rw [hci, hcongr, Combinatorics.incompleteBellPoly_smul]
  ring

/-- First-order derivative identity `D_1(T_k(E * ℰ)) = ℰ T_k'(ℰ) E_1`, showing why writing
`D_1(T_0(E ℰ))` in the denominator of `\label{E recur}` / `\label{resummed E recursion}` introduces
an extraneous `ℰ E_1` factor. -/
theorem seriesD_one_compWithScaledE (d : ℕ → ℂ) (eps : ℂ) {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    seriesD 1 (compWithScaledE d eps E) = eps * d 1 * PowerSeries.coeff 1 E := by
  have h := factorial_mul_seriesD_compWithScaledE (d := d) (eps := eps) hE le_rfl
  simpa [Finset.Icc_self] using h

/-- Pochhammer ratio `(1/4)_k / (7/4)_k` appearing in `\label{alpha period with T}`. -/
noncomputable def wkbPochRatio (k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval (1 / 4 : ℂ) / (ascPochhammer ℂ k).eval (7 / 4 : ℂ)

theorem wkbPochRatio_def :
    wkbPochRatio = fun k ↦
      (ascPochhammer ℂ k).eval (1 / 4 : ℂ) / (ascPochhammer ℂ k).eval (7 / 4 : ℂ) := by
  rfl

@[simp]
theorem wkbPochRatio_zero : wkbPochRatio 0 = 1 := by
  simp [wkbPochRatio_def]

/-- `n`-th coefficient `α_n` of the small-`ℏ` expansion of the `α` period
(`\label{alphanexpanded}`, line 997). -/
noncomputable def wkbAlphaCoeff (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ)
    (E : PowerSeries ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
    seriesD l (seriesPow (4 * (k : ℂ) / 3) E) *
      seriesD (n - k - l)
        (PowerSeries.C (nu * wkbPochRatio k * eps) * E + compWithScaledE (tDeriv k) eps E)

theorem wkbAlphaCoeff_def :
    wkbAlphaCoeff = fun nu eps tDeriv E n ↦
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        seriesD l (seriesPow (4 * (k : ℂ) / 3) E) *
          seriesD (n - k - l)
            (PowerSeries.C (nu * wkbPochRatio k * eps) * E + compWithScaledE (tDeriv k) eps E) := by
  rfl

@[simp]
theorem wkbAlphaCoeff_zero (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ)
    {E : PowerSeries ℂ} (hE : PowerSeries.constantCoeff E = 1) :
    wkbAlphaCoeff nu eps tDeriv E 0 = nu * eps + tDeriv 0 0 := by
  simp [wkbAlphaCoeff_def, hE]

/-- Higher-order terms `k ≥ 1` and `i ≥ 2` in the `E_n` recurrence (`\label{E recur}` /
`\label{resummed E recursion}`, lines 1023–1027 & 1265–1269). -/
noncomputable def wkbERecurRest (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ)
    (E : PowerSeries ℂ) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.range (n - k + 1),
    seriesD l (seriesPow (4 * (k : ℂ) / 3) E) *
      seriesD (n - k - l)
        (PowerSeries.C (nu * wkbPochRatio k * eps) * E + compWithScaledE (tDeriv k) eps E))
  + (1 / (n.factorial : ℂ)) * ∑ i ∈ Finset.Icc 2 n,
      eps ^ i * tDeriv 0 i *
        Combinatorics.incompleteBellPoly n i
          (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j E)

theorem wkbERecurRest_def :
    wkbERecurRest = fun nu eps tDeriv E n ↦
      (∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.range (n - k + 1),
        seriesD l (seriesPow (4 * (k : ℂ) / 3) E) *
          seriesD (n - k - l)
            (PowerSeries.C (nu * wkbPochRatio k * eps) * E + compWithScaledE (tDeriv k) eps E))
      + (1 / (n.factorial : ℂ)) * ∑ i ∈ Finset.Icc 2 n,
          eps ^ i * tDeriv 0 i *
            Combinatorics.incompleteBellPoly n i
              (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j E) := by
  rfl

theorem wkbERecurRest_eq_trunc (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ)
    {E : PowerSeries ℂ} (hE : PowerSeries.constantCoeff E = 1) (n : ℕ) :
    wkbERecurRest nu eps tDeriv E n =
      wkbERecurRest nu eps tDeriv ((PowerSeries.trunc n E : Polynomial ℂ) : PowerSeries ℂ) n := by
  cases n with
  | zero =>
    simp [wkbERecurRest_def]
  | succ n =>
    let E' : PowerSeries ℂ := (PowerSeries.trunc (n + 1) E : Polynomial ℂ)
    have hE' : PowerSeries.constantCoeff E' = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_pos n) h,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hE]
    have hagree : ∀ m, m ≤ n → PowerSeries.coeff m E = PowerSeries.coeff m E' := fun m hm ↦ by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le hm) h]
    rw [wkbERecurRest_def]
    dsimp only
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hln : l ≤ n := by rw [Finset.mem_range] at hl; omega
      have hmn : n + 1 - k - l ≤ n := by omega
      have hpow : seriesD l (seriesPow (4 * (k : ℂ) / 3) E) =
          seriesD l (seriesPow (4 * (k : ℂ) / 3) E') := by
        rw [seriesD_eq_coeff, seriesD_eq_coeff, seriesPow_apply, seriesPow_apply]
        exact coeff_subst_congr_trunc (by simp [hE]) (by simp [hE']) fun m hm ↦ by
          simp [hagree m (le_trans hm hln)]
      have hcomp : seriesD (n + 1 - k - l)
            (PowerSeries.C (nu * wkbPochRatio k * eps) * E + compWithScaledE (tDeriv k) eps E) =
          seriesD (n + 1 - k - l)
            (PowerSeries.C (nu * wkbPochRatio k * eps) * E' +
              compWithScaledE (tDeriv k) eps E') := by
        rw [seriesD_eq_coeff, seriesD_eq_coeff, map_add, map_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_C_mul, hagree _ hmn, compWithScaledE_apply, compWithScaledE_apply]
        congr 1
        exact coeff_subst_congr_trunc (by simp [hE]) (by simp [hE']) fun m hm ↦ by
          simp [hagree m (le_trans hm hmn)]
      rw [hpow, hcomp]
    · congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n + 1 := (Finset.mem_Icc.mp hi).2
      congr 1
      refine Combinatorics.incompleteBellPoly_congr_sub (by omega) hin fun j hj1 hj2 ↦ ?_
      rw [hagree j (by omega)]

/-- Exact linear decomposition of `α_n` for `n ≥ 1`, isolating the true leading coefficient
`ℰ * (ν + T₀'(ℰ))` of `E_n` (correcting `\label{E recur}` / `\label{resummed E recursion}`). -/
theorem wkbAlphaCoeff_eq_linear_add_rest (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ)
    {E : PowerSeries ℂ} (hE : PowerSeries.constantCoeff E = 1) {n : ℕ} (hn : 1 ≤ n) :
    wkbAlphaCoeff nu eps tDeriv E n =
      eps * (nu + tDeriv 0 1) * PowerSeries.coeff n E + wkbERecurRest nu eps tDeriv E n := by
  rw [wkbAlphaCoeff_def]
  dsimp only
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext; simp
  rw [hIco]
  have hk0 :
      (∑ l ∈ Finset.range (n - 0 + 1),
        seriesD l (seriesPow (4 * ((0 : ℕ) : ℂ) / 3) E) *
          seriesD (n - 0 - l)
            (PowerSeries.C (nu * wkbPochRatio 0 * eps) * E +
              compWithScaledE (tDeriv 0) eps E)) =
        eps * (nu + tDeriv 0 1) * PowerSeries.coeff n E +
          (1 / (n.factorial : ℂ)) * ∑ i ∈ Finset.Icc 2 n,
            eps ^ i * tDeriv 0 i *
              Combinatorics.incompleteBellPoly n i
                (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j E) := by
    have hpow0 : seriesPow (4 * ((0 : ℕ) : ℂ) / 3) E = 1 := by simp
    rw [hpow0]
    have hsum0 :
        (∑ l ∈ Finset.range (n - 0 + 1),
          seriesD l (1 : PowerSeries ℂ) *
            seriesD (n - 0 - l)
              (PowerSeries.C (nu * wkbPochRatio 0 * eps) * E +
                compWithScaledE (tDeriv 0) eps E)) =
          seriesD n (PowerSeries.C (nu * eps) * E + compWithScaledE (tDeriv 0) eps E) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl0
        rw [seriesD_eq_coeff, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h hl0, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    rw [hsum0, seriesD_eq_coeff, map_add, PowerSeries.coeff_C_mul]
    have hcomp := factorial_mul_seriesD_compWithScaledE (d := tDeriv 0) (eps := eps) hE hn
    rw [seriesD_eq_coeff] at hcomp
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcomp' : PowerSeries.coeff n (compWithScaledE (tDeriv 0) eps E) =
        (1 / (n.factorial : ℂ)) * ∑ i ∈ Finset.Icc 1 n,
          eps ^ i * tDeriv 0 i *
            Combinatorics.incompleteBellPoly n i
              (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j E) := by
      rw [← hcomp]
      field_simp
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hcomp', hIcc, Finset.sum_insert (by simp), Combinatorics.incompleteBellPoly_one hn,
      mul_add, pow_one]
    have hi1 : (1 / (n.factorial : ℂ)) *
        (eps * tDeriv 0 1 * ((n.factorial : ℂ) * PowerSeries.coeff n E)) =
        eps * tDeriv 0 1 * PowerSeries.coeff n E := by field_simp
    rw [hi1]
    ring
  rw [hk0, wkbERecurRest_def]
  ring

/-- Equivalence between `α_n = 0` (`n ≥ 1`) and the corrected `E_n` recurrence with denominator
`ℰ * (ν + T₀'(ℰ))`. -/
theorem wkbAlphaCoeff_eq_zero_iff_recur (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ)
    {E : PowerSeries ℂ} (hE : PowerSeries.constantCoeff E = 1)
    (hdenom : eps * (nu + tDeriv 0 1) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    wkbAlphaCoeff nu eps tDeriv E n = 0 ↔
      PowerSeries.coeff n E =
        -wkbERecurRest nu eps tDeriv E n / (eps * (nu + tDeriv 0 1)) := by
  rw [wkbAlphaCoeff_eq_linear_add_rest nu eps tDeriv hE hn]
  constructor
  · intro h
    apply eq_div_of_mul_eq hdenom
    linear_combination h
  · intro h
    have hmul : eps * (nu + tDeriv 0 1) * PowerSeries.coeff n E =
        -wkbERecurRest nu eps tDeriv E n := by
      rw [h, mul_div_cancel₀ _ hdenom]
    rw [hmul, neg_add_cancel]

/-- Truncated polynomials generating the unique perturbative solution `E = 1 + ∑_{n≥1} E_n ℏ^n`
to `α_n = 0` (`n ≥ 1`). -/
noncomputable def wkbETrunc (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 =>
      let T := wkbETrunc nu eps tDeriv n
      T + Polynomial.C
        (-wkbERecurRest nu eps tDeriv (T : PowerSeries ℂ) (n + 1) / (eps * (nu + tDeriv 0 1))) *
        Polynomial.X ^ (n + 1)

/-- The formal power series `E(ℏ) = 1 + ∑_{n≥1} E_n ℏ^n` determined by the corrected
`E_n` recurrence. -/
noncomputable def wkbESeries (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (wkbETrunc nu eps tDeriv n).coeff n

theorem wkbESeries_def :
    wkbESeries = fun nu eps tDeriv ↦
      PowerSeries.mk fun n ↦ (wkbETrunc nu eps tDeriv n).coeff n := by
  rfl

private lemma coeff_wkbETrunc_of_le (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ) :
    ∀ {m n : ℕ}, m ≤ n → (wkbETrunc nu eps tDeriv n).coeff m = (wkbETrunc nu eps tDeriv m).coeff m
  | m, n, hmn => by
    induction n with
    | zero =>
      have : m = 0 := Nat.le_zero.mp hmn
      subst this; rfl
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        rw [wkbETrunc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero, ih hle]
      · rfl

@[simp]
theorem constantCoeff_wkbESeries (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ) :
    PowerSeries.constantCoeff (wkbESeries nu eps tDeriv) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, wkbESeries_def, PowerSeries.coeff_mk,
    wkbETrunc, AddMonoidAlgebra.coeff_one_zero]

private lemma trunc_wkbESeries (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ) (n : ℕ) :
    PowerSeries.trunc (n + 1) (wkbESeries nu eps tDeriv) = wkbETrunc nu eps tDeriv n := by
  ext m
  rw [PowerSeries.coeff_trunc]
  split_ifs with hm
  · rw [wkbESeries_def, PowerSeries.coeff_mk]
    exact (coeff_wkbETrunc_of_le nu eps tDeriv (by omega)).symm
  · have hdeg : (wkbETrunc nu eps tDeriv n).natDegree ≤ n := by
      induction n with
      | zero => simp [wkbETrunc]
      | succ k _ =>
        rw [wkbETrunc]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) le_rfl
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- `wkbESeries` satisfies `α_n = 0` for all `n ≥ 1` whenever `ℰ * (ν + T₀'(ℰ)) ≠ 0`. -/
theorem wkbAlphaCoeff_wkbESeries (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ)
    (hdenom : eps * (nu + tDeriv 0 1) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    wkbAlphaCoeff nu eps tDeriv (wkbESeries nu eps tDeriv) n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [wkbAlphaCoeff_eq_zero_iff_recur nu eps tDeriv
    (constantCoeff_wkbESeries nu eps tDeriv) hdenom hn]
  conv_lhs => rw [wkbESeries_def]; dsimp only; rw [PowerSeries.coeff_mk]
  rw [wkbETrunc, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hmdeg : (wkbETrunc nu eps tDeriv m).natDegree ≤ m := by
    induction m with
    | zero => simp [wkbETrunc]
    | succ k _ =>
      rw [wkbETrunc]
      exact le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (by omega) (Polynomial.natDegree_C_mul_X_pow_le _ _))
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_add,
    wkbERecurRest_eq_trunc nu eps tDeriv (constantCoeff_wkbESeries nu eps tDeriv) (m + 1),
    trunc_wkbESeries]

/-- Existence and uniqueness of the perturbative `E`-series solution to `α_0 = ν ℰ + T_0(ℰ)`
and `α_n = 0` (`n ≥ 1`) when `ℰ (ν + T_0'(ℰ)) ≠ 0`. -/
theorem wkbESeries_exists_unique (nu eps : ℂ) (tDeriv : ℕ → ℕ → ℂ)
    (hdenom : eps * (nu + tDeriv 0 1) ≠ 0) :
    ∃! E : PowerSeries ℂ,
      PowerSeries.constantCoeff E = 1 ∧ ∀ n, 1 ≤ n → wkbAlphaCoeff nu eps tDeriv E n = 0 := by
  refine ⟨wkbESeries nu eps tDeriv,
    ⟨constantCoeff_wkbESeries nu eps tDeriv, fun n hn ↦
      wkbAlphaCoeff_wkbESeries nu eps tDeriv hdenom hn⟩, ?_⟩
  rintro E ⟨hE0, hEsol⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hE0, constantCoeff_wkbESeries]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have h1 := (wkbAlphaCoeff_eq_zero_iff_recur nu eps tDeriv hE0 hdenom hm1).mp
        (hEsol (m + 1) hm1)
      have h2 := (wkbAlphaCoeff_eq_zero_iff_recur nu eps tDeriv
        (constantCoeff_wkbESeries nu eps tDeriv) hdenom hm1).mp
        (wkbAlphaCoeff_wkbESeries nu eps tDeriv hdenom hm1)
      rw [h1, h2, wkbERecurRest_eq_trunc nu eps tDeriv hE0 (m + 1),
        wkbERecurRest_eq_trunc nu eps tDeriv (constantCoeff_wkbESeries nu eps tDeriv) (m + 1)]
      have htrunc : PowerSeries.trunc (m + 1) E =
          PowerSeries.trunc (m + 1) (wkbESeries nu eps tDeriv) := by
        ext j
        rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
        split_ifs with hj
        · exact ih j hj
        · rfl
      rw [htrunc]

/-! ### Sections 5.3–5.4: Non-perturbative `β_n`, `𝒯_n^±`, and resummed `E_n` recurrence -/

/-- `n`-th coefficient `β_n = i ν ((1/4)_n / (7/4)_n) x + T_n(i x)` (evaluated at `x = E ℰ`,
line 1169). -/
noncomputable def wkbBetaTerm (nu : ℂ) (T : ℕ → ℂ → ℂ) (x : ℂ) (n : ℕ) : ℂ :=
  Complex.I * nu * wkbPochRatio n * x + T n (Complex.I * x)

theorem wkbBetaTerm_def :
    wkbBetaTerm = fun nu T x n ↦ Complex.I * nu * wkbPochRatio n * x + T n (Complex.I * x) := by
  rfl

theorem wkbBetaTerm_apply (nu : ℂ) (T : ℕ → ℂ → ℂ) (x : ℂ) (n : ℕ) :
    wkbBetaTerm nu T x n = Complex.I * nu * wkbPochRatio n * x + T n (Complex.I * x) := by
  rfl

/-- Formal series `β - β₀ = ∑_{n=1}^∞ β_n u^n` in `u = ℏ E^{4/3}` (holding `x = E ℰ` fixed). -/
noncomputable def wkbBetaSubZeroSeries (β : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.expGenSeries (fun m ↦ (m.factorial : ℂ) * β m)

theorem wkbBetaSubZeroSeries_def :
    wkbBetaSubZeroSeries = fun β ↦ PowerSeries.expGenSeries (fun m ↦ (m.factorial : ℂ) * β m) := by
  rfl

@[simp]
theorem constantCoeff_wkbBetaSubZeroSeries (β : ℕ → ℂ) :
    PowerSeries.constantCoeff (wkbBetaSubZeroSeries β) = 0 :=
  PowerSeries.constantCoeff_expGenSeries _

/-- Complete Bell expansion `\label{exp beta expansion}` (line 1173):
`exp(β) = exp(β₀) ∑_{n=0}^∞ (u^n / n!) B_n(β₁, ..., n! β_n)`. -/
theorem exp_beta_eq_smul_completeBellSeries (β : ℕ → ℂ) :
    PowerSeries.C (Complex.exp (β 0)) * (PowerSeries.exp ℂ).subst (wkbBetaSubZeroSeries β) =
      PowerSeries.C (Complex.exp (β 0)) *
        PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) := by
  rw [wkbBetaSubZeroSeries_def, PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries]

/-- Transseries correction coefficient `T_n^{(k)}` (`\label{eq:Tnpcorrection}`, line 1199):
`T_n^{(k)} = ((-1)^{k+1} (k - 1)! / n!) B_{n, k}(B₁, ..., B_n)`. -/
noncomputable def wkbTransseriesSectorCoeff (B : ℕ → ℂ) (n k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (k + 1) * ((k - 1).factorial : ℂ) / (n.factorial : ℂ)) *
    Combinatorics.incompleteBellPoly n k B

theorem wkbTransseriesSectorCoeff_def :
    wkbTransseriesSectorCoeff = fun B n k ↦
      ((-1 : ℂ) ^ (k + 1) * ((k - 1).factorial : ℂ) / (n.factorial : ℂ)) *
        Combinatorics.incompleteBellPoly n k B := by
  rfl

/-- Exact algebraic factorization of `1 + e^β` (corrected line 1179 with the sum inside
`1 + η (...)` starting at `n = 1` rather than `n = 0`). -/
theorem one_add_exp_beta_factorization (β : ℕ → ℂ) (hdenom : 1 + Complex.exp (β 0) ≠ 0) :
    1 + PowerSeries.C (Complex.exp (β 0)) *
        PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) =
      PowerSeries.C (1 + Complex.exp (β 0)) *
        (1 + PowerSeries.C (Complex.exp (β 0) / (1 + Complex.exp (β 0))) *
          (PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) - 1)) := by
  have h1 : PowerSeries.C (1 + Complex.exp (β 0)) *
      PowerSeries.C (Complex.exp (β 0) / (1 + Complex.exp (β 0))) =
      PowerSeries.C (Complex.exp (β 0)) := by
    rw [← map_mul, mul_div_cancel₀ _ hdenom]
  calc
    1 + PowerSeries.C (Complex.exp (β 0)) *
        PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m)
      = PowerSeries.C (1 + Complex.exp (β 0)) +
          PowerSeries.C (Complex.exp (β 0)) *
            (PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) - 1) := by
          rw [map_add, map_one]; ring
    _ = PowerSeries.C (1 + Complex.exp (β 0)) *
          (1 + PowerSeries.C (Complex.exp (β 0) / (1 + Complex.exp (β 0))) *
            (PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) - 1)) := by
          rw [mul_add, mul_one, ← mul_assoc, h1]

/-- Expansion of `log(1 + η ∑_{n=1}^∞ (u^n / n!) B_n)` into `∑_{n=1}^∞ u^n ∑_{k=1}^n η^k T_n^{(k)}`
(`\label{T transseries}` & `\label{eq:Tnpcorrection}`, lines 1180 & 1194). -/
theorem coeff_logOf_one_add_eta_completeBell (β : ℕ → ℂ) (η : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.logOf
        (1 + PowerSeries.C η *
          (PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) - 1))) =
      ∑ k ∈ Finset.Icc 1 n,
        η ^ k * wkbTransseriesSectorCoeff
          (fun m ↦ Combinatorics.completeBellPoly m (fun j ↦ (j.factorial : ℂ) * β j)) n k := by
  let B : ℕ → ℂ := fun m ↦ Combinatorics.completeBellPoly m (fun j ↦ (j.factorial : ℂ) * β j)
  let f : PowerSeries ℂ :=
    PowerSeries.C η * (PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) - 1)
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hlog : PowerSeries.logOf (1 + f) = (PowerSeries.log ℂ).subst f := by
    rw [PowerSeries.logOf_eq]; simp
  rw [show PowerSeries.logOf
      (1 + PowerSeries.C η *
        (PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) - 1)) =
      (PowerSeries.log ℂ).subst f from hlog,
    faa_di_bruno_coeff_subst hf0 hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [PowerSeries.coeff_log, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
  have hfac : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast; ring
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbell : Combinatorics.incompleteBellPoly n k
        (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j f) =
      η ^ k * Combinatorics.incompleteBellPoly n k B := by
    have hcongr : Combinatorics.incompleteBellPoly n k
          (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j f) =
        Combinatorics.incompleteBellPoly n k (fun j ↦ η * B j) := by
      refine Combinatorics.incompleteBellPoly_congr fun j hj1 _ ↦ ?_
      have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have h1j : PowerSeries.coeff j (1 : PowerSeries ℂ) = 0 := by
        rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hj1)]
      simp only [f, PowerSeries.coeff_C_mul, map_sub, h1j, sub_zero,
        PowerSeries.coeff_completeBellSeries, map_inv₀, map_natCast, B]
      field_simp
    rw [hcongr, Combinatorics.incompleteBellPoly_smul]
  rw [hbell, wkbTransseriesSectorCoeff_def]
  dsimp only [B]
  push_cast [hfac]
  field_simp

/-- Non-perturbative transseries expansion parameter `η(x) = exp(β₀(x)) / (1 + exp(β₀(x)))`
(`\label{eq:eta}`, line 1184). -/
noncomputable def wkbEta (beta0 : ℂ) : ℂ :=
  Complex.exp beta0 / (1 + Complex.exp beta0)

theorem wkbEta_def :
    wkbEta = fun beta0 ↦ Complex.exp beta0 / (1 + Complex.exp beta0) := by
  rfl

@[simp]
theorem wkbEta_apply (beta0 : ℂ) :
    wkbEta beta0 = Complex.exp beta0 / (1 + Complex.exp beta0) := by
  rfl

/-- Non-perturbative transseries coefficient `𝒯_n^±` (`\label{T transseries}`, line 1191, with
`sign = 1` for `+` and `sign = -1` for `-`): `T_0 + sign * log(1 + exp β₀)` for `n = 0` and
`T_n + sign * ∑_{k=1}^n η^k T_n^{(k)}` for `n ≥ 1`. -/
noncomputable def wkbTransseriesT (Tval : ℕ → ℂ) (beta0 : ℂ) (β : ℕ → ℂ)
    (sign : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then
    Tval 0 + sign * Complex.log (1 + Complex.exp beta0)
  else
    Tval n + sign * ∑ k ∈ Finset.Icc 1 n,
      wkbEta beta0 ^ k * wkbTransseriesSectorCoeff
        (fun m ↦ Combinatorics.completeBellPoly m (fun j ↦ (j.factorial : ℂ) * β j)) n k

theorem wkbTransseriesT_def :
    wkbTransseriesT = fun Tval beta0 β sign n ↦
      if n = 0 then
        Tval 0 + sign * Complex.log (1 + Complex.exp beta0)
      else
        Tval n + sign * ∑ k ∈ Finset.Icc 1 n,
          wkbEta beta0 ^ k * wkbTransseriesSectorCoeff
            (fun m ↦ Combinatorics.completeBellPoly m (fun j ↦ (j.factorial : ℂ) * β j))
            n k := by
  rfl

@[simp]
theorem wkbTransseriesT_zero (Tval : ℕ → ℂ) (beta0 : ℂ) (β : ℕ → ℂ) (sign : ℂ) :
    wkbTransseriesT Tval beta0 β sign 0 = Tval 0 + sign * Complex.log (1 + Complex.exp beta0) := by
  rw [wkbTransseriesT_def]
  simp

theorem wkbTransseriesT_of_pos (Tval : ℕ → ℂ) (beta0 : ℂ) (β : ℕ → ℂ) (sign : ℂ)
    {n : ℕ} (hn : 1 ≤ n) :
    wkbTransseriesT Tval beta0 β sign n =
      Tval n + sign * ∑ k ∈ Finset.Icc 1 n,
        wkbEta beta0 ^ k * wkbTransseriesSectorCoeff
          (fun m ↦ Combinatorics.completeBellPoly m (fun j ↦ (j.factorial : ℂ) * β j)) n k := by
  rw [wkbTransseriesT_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

theorem wkbTransseriesT_succ (Tval : ℕ → ℂ) (beta0 : ℂ) (β : ℕ → ℂ) (sign : ℂ) (n : ℕ) :
    wkbTransseriesT Tval beta0 β sign (n + 1) =
      Tval (n + 1) + sign * ∑ k ∈ Finset.Icc 1 (n + 1),
        wkbEta beta0 ^ k * wkbTransseriesSectorCoeff
          (fun m ↦ Combinatorics.completeBellPoly m (fun j ↦ (j.factorial : ℂ) * β j))
          (n + 1) k :=
  wkbTransseriesT_of_pos Tval beta0 β sign (Nat.succ_pos n)

/-- Connection between `wkbTransseriesT` (`n ≥ 1`) and the formal `PowerSeries.logOf` expansion
of `log(1 + η ∑_{m=1}^∞ (u^m / m!) B_m)`. -/
theorem wkbTransseriesT_eq_add_coeff_logOf (Tval : ℕ → ℂ) (beta0 : ℂ) (β : ℕ → ℂ)
    (sign : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    wkbTransseriesT Tval beta0 β sign n =
      Tval n + sign * PowerSeries.coeff n (PowerSeries.logOf
        (1 + PowerSeries.C (wkbEta beta0) *
          (PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m) - 1))) := by
  rw [wkbTransseriesT_of_pos Tval beta0 β sign hn,
    coeff_logOf_one_add_eta_completeBell β (wkbEta beta0) hn]

/-- Under the resummed derivative jet `tResumDeriv i j` representing `(∂^j S_±[T_i^±])|_{x=ℰ}`,
`wkbESeries nu eps tResumDeriv` solves `α_n = 0` (`n ≥ 1`) and satisfies the corrected resummed
recurrence (`\label{resummed E recursion}`, line 1263) with denominator
`ℰ * (ν + S_±[T₀^±]'(ℰ))`. -/
theorem wkbESeries_resummed_recurrence (nu eps : ℂ) (tResumDeriv : ℕ → ℕ → ℂ)
    (hdenom : eps * (nu + tResumDeriv 0 1) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    wkbAlphaCoeff nu eps tResumDeriv (wkbESeries nu eps tResumDeriv) n = 0 ∧
      PowerSeries.coeff n (wkbESeries nu eps tResumDeriv) =
        -((∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.range (n - k + 1),
              seriesD l (seriesPow (4 * (k : ℂ) / 3) (wkbESeries nu eps tResumDeriv)) *
                seriesD (n - k - l)
                  (PowerSeries.C (nu * wkbPochRatio k * eps) * wkbESeries nu eps tResumDeriv +
                    compWithScaledE (tResumDeriv k) eps (wkbESeries nu eps tResumDeriv)))
          + (1 / (n.factorial : ℂ)) * ∑ i ∈ Finset.Icc 2 n,
              eps ^ i * tResumDeriv 0 i *
                Combinatorics.incompleteBellPoly n i
                  (fun j ↦ (j.factorial : ℂ) *
                    PowerSeries.coeff j (wkbESeries nu eps tResumDeriv))) /
          (eps * (nu + tResumDeriv 0 1)) := by
  have hzero := wkbAlphaCoeff_wkbESeries nu eps tResumDeriv hdenom hn
  have hrec := (wkbAlphaCoeff_eq_zero_iff_recur nu eps tResumDeriv
    (constantCoeff_wkbESeries nu eps tResumDeriv) hdenom hn).mp hzero
  rw [wkbERecurRest_def] at hrec
  exact ⟨hzero, hrec⟩

end

end Papers.arxiv_2606_12529
