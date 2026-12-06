module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v1), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_26737.Defs

import Mathlib.RingTheory.Ideal.Int
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField

/-!
# Local Logarithmic Separation and Multiplicative Translate Separation

This module establishes the local Diophantine separation estimates at arbitrary places of a fixed
number field $F$ for multiplicative combinations and low-height multiplicative lattice translates.

At a finite place $\mathfrak{q}$ of $F$, the lower bound on $|\prod_i \alpha_i^{b_i} - 1|_v$ is
derived from Kunrui Yu's explicit $\mathfrak{p}$-adic linear forms in logarithms bound
(`NumberField.yu_padicLogarithms_bound`). At an infinite place $w$ of $F$, the lower bound is
derived from the multiplicative Baker–Wüstholz lower bound
(`NumberField.bakerWustholz_norm_prod_zpow_sub_one`, derived in `PaperLib` from Matveev's linear
forms in logarithms bound `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`). Combining
this fixed-field logarithmic separation estimate with the torsion-times-basis decomposition of a
subgroup $\Gamma \le F^\times$ yields a uniform $v$-adic separation bound for distinct ratios $(m g)
/ (m' g')$ drawn from a low-ratio-height coefficient set $P$ and a bounded-exponent multiplicative
lattice subset $G \subseteq \Gamma$.

## Main declarations

* `Papers.arxiv_2610_26737.exists_local_logarithmic_separation`: at any fixed place $v$ of $F$, for
  $s \ge 1$ and $C_0 > 0$, there exists $C_{\mathrm{loc}} > 0$ such that any nonzero multiplicative
  form $\Theta = \prod_{i=1}^s \alpha_i^{b_i} - 1 \ne 0$ with $h(\alpha_i) \le C_0 \log Y$ and
  $|b_i| \le C_0 Y$ ($Y \ge 2$) satisfies $|\Theta|_v \ge \exp\bigl(-C_{\mathrm{loc}} (\log Y)^{s +
  3}\bigr)$.
* `Papers.arxiv_2610_26737.exists_bounded_translate_separation`: given a subgroup $\Gamma \le
  F^\times$ with torsion-free quotient isomorphism $\psi : \Gamma / \Gamma_{\mathrm{tors}} \simeq
  \mathbb{Z}^\rho$, a place $v$ of $F$, and constants $C_h > 0$, $C_G \ge 1$, there exists
  $C_{\mathrm{sep}} > 0$ such that for any finite $P \subseteq F$ with $R(P) \le C_h \log Y$ and any
  $(c_G, C_G, Y)$-lattice set $G \subseteq \Gamma$ ($Y \ge 2$), distinct nonzero translates $m g \ne
  m' g'$ satisfy $|(m g) / (m' g') - 1|_v \ge \exp\bigl(-C_{\mathrm{sep}} (\log Y)^{\rho +
  4}\bigr)$.

## Source correspondence

Anchored to `arXiv:2610.26737v1` (`main.tex`):
* Section 3.2, Corollary 3.5 (`\label{cor:local-separation}`):
  `Papers.arxiv_2610_26737.exists_local_logarithmic_separation`.
* Section 3.2, Lemma 3.6 (`\label{lem:bounded-separation}`):
  `Papers.arxiv_2610_26737.exists_bounded_translate_separation`.

## Formalization notes

None.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace Papers.arxiv_2610_26737

open NumberField

section Helpers

/-- Monotonicity absorption for powers of $\log Y$ when $Y \ge 2$:
$(\log Y)^m \le (\log 2)^{-k} (\log Y)^{m + k}$. -/
private lemma log_pow_le_div_log_two_pow_mul {Y : ℝ} (hY : 2 ≤ Y) (m k : ℕ) :
    (Real.log Y) ^ m ≤ (1 / (Real.log 2) ^ k) * (Real.log Y) ^ (m + k) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hpow : (Real.log 2) ^ k ≤ (Real.log Y) ^ k := pow_le_pow_left₀ hlog2.le hle k
  have h1 : 1 ≤ (1 / (Real.log 2) ^ k) * (Real.log Y) ^ k := by
    rw [one_div_mul_eq_div, one_le_div (pow_pos hlog2 k)]
    exact hpow
  calc (Real.log Y) ^ m
      = 1 * (Real.log Y) ^ m := (one_mul _).symm
    _ ≤ ((1 / (Real.log 2) ^ k) * (Real.log Y) ^ k) * (Real.log Y) ^ m :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (hlog2.le.trans hle) m)
    _ = (1 / (Real.log 2) ^ k) * (Real.log Y) ^ (m + k) := by
        rw [pow_add]
        ring

/-- Every height-one prime ideal $\mathfrak{q}$ of $\mathcal{O}_F$ lies over a rational prime $p$
such that $\mathfrak{q} \cap \mathbb{Z} = (p)$. -/
private lemma exists_rat_prime_under {F : Type*} [Field F] (q : HeightOneSpectrum (𝓞 F)) :
    ∃ p : ℕ, p.Prime ∧ Ideal.under ℤ q.asIdeal = Ideal.span {(p : ℤ)} := by
  have hprime : q.asIdeal.IsPrime := q.isPrime
  have hne : NeZero q.asIdeal := ⟨q.ne_bot⟩
  refine ⟨Ideal.absNorm (Ideal.under ℤ q.asIdeal), Nat.absNorm_under_prime q.asIdeal, ?_⟩
  exact (Int.ideal_span_absNorm_eq_self (Ideal.under ℤ q.asIdeal)).symm

/-- Upper bound on $\sup_j |b_j|$ as a natural number cast to $\mathbb{R}$ when $s \ge 1$ and each
$|b_j| \le B$. -/
private lemma sup_natAbs_le_of_forall_abs_le {s : ℕ} (hs : 1 ≤ s) {b : Fin s → ℤ} {B : ℝ}
    (hb : ∀ i, |(b i : ℝ)| ≤ B) :
    ((Finset.univ.sup fun i : Fin s ↦ (b i).natAbs : ℕ) : ℝ) ≤ B := by
  have hne : (Finset.univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin s ↦ (b i).natAbs)
  rw [hi₀, Nat.cast_natAbs, Int.cast_abs]
  exact hb i₀

end Helpers

section LocalSeparation

variable {F : Type*} [Field F] [NumberField F]

/-- Finite-place case of `exists_local_logarithmic_separation` via Kunrui Yu's $p$-adic linear forms
in logarithms estimate. -/
private lemma exists_local_logarithmic_separation_inl
    (q : HeightOneSpectrum (𝓞 F)) {s : ℕ} (hs : 1 ≤ s) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C_loc > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ (α : Fin s → F) (b : Fin s → ℤ),
      (∀ i, α i ≠ 0) →
      (∏ i, α i ^ b i) - 1 ≠ 0 →
      (∀ i, absLogHeight₁ (α i) ≤ C₀ * Real.log Y) →
      (∀ i, |(b i : ℝ)| ≤ C₀ * Y) →
      Real.exp (-C_loc * (Real.log Y) ^ (s + 3)) ≤
        placeAbsVal (Sum.inl q) ((∏ i, α i ^ b i) - 1) := by
  obtain ⟨p, hp, hq_under⟩ := exists_rat_prime_under q
  have hprime_q : q.asIdeal.IsPrime := q.isPrime
  have hprime_p : (q.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ q.asIdeal
  have hlo : q.asIdeal.LiesOver (q.asIdeal.under ℤ) := ⟨rfl⟩
  set d : ℕ := Module.finrank ℚ F
  set e : ℕ := q.asIdeal.ramificationIdx ℤ
  set f : ℕ := q.asIdeal.inertiaDeg ℤ
  have hd : 1 ≤ d := Module.finrank_pos
  have he : 1 ≤ e := q.asIdeal.ramificationIdx_pos ℤ
  have hf : 1 ≤ f := q.asIdeal.inertiaDeg_pos ℤ
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  set K_B : ℝ := Real.log (C₀ + 2) / Real.log 2 + 1
  have hlogC02_pos : 0 < Real.log (C₀ + 2) := Real.log_pos (by linarith)
  have hKB_pos : 0 < K_B := by positivity
  set c_p : ℝ := (f : ℝ) * Real.log (p : ℝ) / (d : ℝ) + 1 / (d : ℝ)
  have hcp_pos : 0 < c_p := by positivity
  set K_H : ℝ := C₀ + c_p / Real.log 2
  have hKH_pos : 0 < K_H := by positivity
  have hCYu_pos : 0 < yuPadicConst s d e f p := yuPadicConst_pos hd he hp.pos
  set K₃ : ℝ := yuPadicConst s d e f p * K_B * K_H ^ s
  set K₄ : ℝ := K₃ * (1 / (Real.log 2) ^ 2)
  set C_loc : ℝ := (Real.log (p : ℝ) / (e : ℝ)) * K₄
  refine ⟨C_loc, by positivity, ?_⟩
  intro Y hY α b hα hΘ hht hb_le
  have hlogY_ge : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hlogY_pos : 0 < Real.log Y := hlog2_pos.trans_le hlogY_ge
  have hb_ne : b ≠ 0 := by
    rintro rfl
    simp at hΘ
  have hyu := yu_padicLogarithms_bound q hp hq_under hs α hα b hb_ne hΘ
  have hB_le : (yuMaxExponent b : ℝ) ≤ (C₀ + 2) * Y := by
    rw [yuMaxExponent_def, Nat.cast_max]
    refine max_le ?_ (by norm_cast; nlinarith)
    exact (sup_natAbs_le_of_forall_abs_le hs hb_le).trans (by nlinarith)
  have hB_pos : (0 : ℝ) < yuMaxExponent b := by
    exact_mod_cast ( Nat.zero_lt_succ 2 ).trans_le (three_le_yuMaxExponent b)
  have hlogB_le : Real.log (yuMaxExponent b : ℝ) ≤ K_B * Real.log Y := by
    have h1 := Real.log_le_log hB_pos hB_le
    rw [Real.log_mul (by linarith) (by linarith)] at h1
    have hscale : Real.log (C₀ + 2) ≤ (Real.log (C₀ + 2) / Real.log 2) * Real.log Y := by
      calc Real.log (C₀ + 2)
          = (Real.log (C₀ + 2) / Real.log 2) * Real.log 2 :=
            (div_mul_cancel₀ _ hlog2_pos.ne').symm
        _ ≤ (Real.log (C₀ + 2) / Real.log 2) * Real.log Y :=
            mul_le_mul_of_nonneg_left hlogY_ge (by positivity)
    calc Real.log (yuMaxExponent b : ℝ)
        ≤ Real.log (C₀ + 2) + Real.log Y := h1
      _ ≤ (Real.log (C₀ + 2) / Real.log 2) * Real.log Y + Real.log Y := by linarith
      _ = K_B * Real.log Y := by ring
  have hH_each : ∀ j : Fin s, yuModifiedLogHeight d f p (α j) ≤ K_H * Real.log Y := by
    intro j
    have hcp_scale : c_p ≤ (c_p / Real.log 2) * Real.log Y := by
      calc c_p = (c_p / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2_pos.ne').symm
        _ ≤ (c_p / Real.log 2) * Real.log Y :=
            mul_le_mul_of_nonneg_left hlogY_ge (by positivity)
    have hsum : C₀ * Real.log Y + c_p ≤ K_H * Real.log Y := by
      calc C₀ * Real.log Y + c_p
          ≤ C₀ * Real.log Y + (c_p / Real.log 2) * Real.log Y := by linarith
        _ = K_H * Real.log Y := by ring
    have hflog_pos : 0 < (f : ℝ) * Real.log (p : ℝ) / (d : ℝ) := by positivity
    have h1d_pos : 0 < 1 / (d : ℝ) := by positivity
    have hC0L_pos : 0 < C₀ * Real.log Y := mul_pos hC₀ hlogY_pos
    exact yuModifiedLogHeight_le_iff.mpr
      ⟨(hht j).trans (by linarith), by linarith, by linarith⟩
  have hprod_le : (∏ j : Fin s, yuModifiedLogHeight d f p (α j)) ≤
      K_H ^ s * (Real.log Y) ^ s := by
    calc (∏ j : Fin s, yuModifiedLogHeight d f p (α j))
        ≤ ∏ _j : Fin s, (K_H * Real.log Y) :=
          Finset.prod_le_prod₀ (fun j _ ↦ yuModifiedLogHeight_nonneg d f p (α j))
            (fun j _ ↦ hH_each j)
      _ = (K_H * Real.log Y) ^ s := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = K_H ^ s * (Real.log Y) ^ s := mul_pow _ _ _
  have hord_s1 : (padicOrder q ((∏ i, α i ^ b i) - 1) : ℝ) ≤ K₃ * (Real.log Y) ^ (s + 1) := by
    have hprod_nonneg : 0 ≤ ∏ j : Fin s, yuModifiedLogHeight d f p (α j) :=
      Finset.prod_nonneg fun j _ ↦ yuModifiedLogHeight_nonneg d f p (α j)
    have h1 : yuPadicConst s d e f p * Real.log (yuMaxExponent b : ℝ) ≤
        yuPadicConst s d e f p * (K_B * Real.log Y) :=
      mul_le_mul_of_nonneg_left hlogB_le hCYu_pos.le
    have h2 : yuPadicConst s d e f p * Real.log (yuMaxExponent b : ℝ) *
          (∏ j : Fin s, yuModifiedLogHeight d f p (α j)) ≤
        (yuPadicConst s d e f p * (K_B * Real.log Y)) * (K_H ^ s * (Real.log Y) ^ s) :=
      mul_le_mul h1 hprod_le hprod_nonneg (by positivity)
    refine hyu.trans (h2.trans_eq ?_)
    rw [pow_succ']
    ring
  have hord_s3 : (padicOrder q ((∏ i, α i ^ b i) - 1) : ℝ) ≤ K₄ * (Real.log Y) ^ (s + 3) := by
    calc (padicOrder q ((∏ i, α i ^ b i) - 1) : ℝ)
        ≤ K₃ * (Real.log Y) ^ (s + 1) := hord_s1
      _ ≤ K₃ * ((1 / (Real.log 2) ^ 2) * (Real.log Y) ^ ((s + 1) + 2)) :=
          mul_le_mul_of_nonneg_left (log_pow_le_div_log_two_pow_mul hY (s + 1) 2) (by positivity)
      _ = K₄ * (Real.log Y) ^ (s + 3) := by ring
  have hplog := placeLog_inl_eq_neg_div_mul_padicOrder q hp hq_under hΘ
  have hlog_ge : -C_loc * (Real.log Y) ^ (s + 3) ≤
      placeLog (Sum.inl q) ((∏ i, α i ^ b i) - 1) := by
    rw [hplog]
    have hfac_nonneg : 0 ≤ Real.log (p : ℝ) / (e : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hord_s3 hfac_nonneg
    linarith
  have habs_pos : 0 < placeAbsVal (Sum.inl q) ((∏ i, α i ^ b i) - 1) :=
    AbsoluteValue.pos _ hΘ
  rw [← Real.exp_log habs_pos, ← placeLog_def]
  exact Real.exp_le_exp.mpr hlog_ge

private lemma bakerWustholzMultConst_le_mul_log_pow
    (σ : F →+* ℂ) {s : ℕ} {C₀ Y : ℝ} (hC₀ : 0 < C₀) (hY : 2 ≤ Y)
    {α : Fin s → F} (hα : ∀ i, α i ≠ 0) (hht : ∀ i, absLogHeight₁ (α i) ≤ C₀ * Real.log Y) :
    bakerWustholzMultConst σ α ≤
      (1 / (Real.log 2) ^ s +
        bakerWustholzConst (s + 1) (Module.finrank ℚ F) * bakerModifiedHeight σ (-1) *
          (C₀ + (Real.pi / (Module.finrank ℚ F : ℝ) + 1 / (Module.finrank ℚ F : ℝ)) /
            Real.log 2) ^ s * (Real.log (s + 1 : ℝ) + 1)) *
        (Real.log Y) ^ s := by
  set d : ℕ := Module.finrank ℚ F
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlogY_ge : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hlogY_pos : 0 < Real.log Y := hlog2_pos.trans_le hlogY_ge
  set c_inf : ℝ := Real.pi / (d : ℝ) + 1 / (d : ℝ)
  have hc_pos : 0 < c_inf := by positivity
  set K_M : ℝ := C₀ + c_inf / Real.log 2
  have hKM_pos : 0 < K_M := by positivity
  have hBW_pos : 0 < bakerWustholzConst (s + 1) d :=
    bakerWustholzConst_pos (Nat.le_add_left 1 s) hd
  have hm1_pos : 0 < bakerModifiedHeight σ (-1) := bakerModifiedHeight_pos σ (-1)
  have hlogs1_pos : 0 < Real.log (s + 1 : ℝ) + 1 := by
    have h0 : 0 ≤ Real.log (s + 1 : ℝ) := Real.log_nonneg (by norm_cast; omega)
    linarith
  have hM_each : ∀ i : Fin s, bakerModifiedHeight σ (α i) ≤ K_M * Real.log Y := by
    intro i
    rw [bakerModifiedHeight_def, max_le_iff, max_le_iff]
    have hc_scale : c_inf ≤ (c_inf / Real.log 2) * Real.log Y := by
      calc c_inf = (c_inf / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2_pos.ne').symm
        _ ≤ (c_inf / Real.log 2) * Real.log Y :=
            mul_le_mul_of_nonneg_left hlogY_ge (by positivity)
    have hsum : C₀ * Real.log Y + c_inf ≤ K_M * Real.log Y := by
      calc C₀ * Real.log Y + c_inf
          ≤ C₀ * Real.log Y + (c_inf / Real.log 2) * Real.log Y := by linarith
        _ = K_M * Real.log Y := by ring
    obtain ⟨hcl1, hcl2⟩ := norm_complexLog_embedding_le (hα i) σ
    have hcl_div : ‖Complex.log (σ (α i))‖ / (d : ℝ) ≤ absLogHeight₁ (α i) + Real.pi / (d : ℝ) := by
      calc ‖Complex.log (σ (α i))‖ / (d : ℝ)
          ≤ ((d : ℝ) * absLogHeight₁ (α i) + Real.pi) / (d : ℝ) :=
            div_le_div_of_nonneg_right (hcl1.trans hcl2) hd_pos.le
        _ = absLogHeight₁ (α i) + Real.pi / (d : ℝ) := by
            rw [add_div, mul_div_cancel_left₀ _ hd_pos.ne']
    have hpi_d_pos : 0 < Real.pi / (d : ℝ) := by positivity
    have h1d_pos : 0 < 1 / (d : ℝ) := by positivity
    have hC0L_pos : 0 < C₀ * Real.log Y := mul_pos hC₀ hlogY_pos
    have hht_i := hht i
    exact ⟨by linarith, by linarith, by linarith⟩
  have hprodM_le : (∏ i : Fin s, bakerModifiedHeight σ (α i)) ≤ K_M ^ s * (Real.log Y) ^ s := by
    calc (∏ i : Fin s, bakerModifiedHeight σ (α i))
        ≤ ∏ _i : Fin s, (K_M * Real.log Y) :=
          Finset.prod_le_prod₀ (fun i _ ↦ bakerModifiedHeight_nonneg σ (α i)) (fun i _ ↦ hM_each i)
      _ = K_M ^ s * (Real.log Y) ^ s := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  rw [bakerWustholzMultConst_def]
  have h1_le : (1 : ℝ) ≤ (1 / (Real.log 2) ^ s) * (Real.log Y) ^ s := by
    simpa using log_pow_le_div_log_two_pow_mul hY 0 s
  have hterm_le :
      bakerWustholzConst (s + 1) d *
          (bakerModifiedHeight σ (-1) * ∏ i, bakerModifiedHeight σ (α i)) *
          (Real.log (s + 1 : ℝ) + 1) ≤
        (bakerWustholzConst (s + 1) d * bakerModifiedHeight σ (-1) * K_M ^ s *
          (Real.log (s + 1 : ℝ) + 1)) * (Real.log Y) ^ s := by
    calc bakerWustholzConst (s + 1) d *
            (bakerModifiedHeight σ (-1) * ∏ i, bakerModifiedHeight σ (α i)) *
            (Real.log (s + 1 : ℝ) + 1)
        = (bakerWustholzConst (s + 1) d * bakerModifiedHeight σ (-1) *
            (Real.log (s + 1 : ℝ) + 1)) * ∏ i, bakerModifiedHeight σ (α i) := by ring
      _ ≤ (bakerWustholzConst (s + 1) d * bakerModifiedHeight σ (-1) *
            (Real.log (s + 1 : ℝ) + 1)) * (K_M ^ s * (Real.log Y) ^ s) :=
          mul_le_mul_of_nonneg_left hprodM_le (by positivity)
      _ = (bakerWustholzConst (s + 1) d * bakerModifiedHeight σ (-1) * K_M ^ s *
            (Real.log (s + 1 : ℝ) + 1)) * (Real.log Y) ^ s := by ring
  linarith

/-- Infinite-place case of `exists_local_logarithmic_separation` via the multiplicative
Baker–Wüstholz lower bound. -/
private lemma exists_local_logarithmic_separation_inr
    (w : InfinitePlace F) {s : ℕ} (hs : 1 ≤ s) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C_loc > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ (α : Fin s → F) (b : Fin s → ℤ),
      (∀ i, α i ≠ 0) →
      (∏ i, α i ^ b i) - 1 ≠ 0 →
      (∀ i, absLogHeight₁ (α i) ≤ C₀ * Real.log Y) →
      (∀ i, |(b i : ℝ)| ≤ C₀ * Y) →
      Real.exp (-C_loc * (Real.log Y) ^ (s + 3)) ≤
        placeAbsVal (Sum.inr w) ((∏ i, α i ^ b i) - 1) := by
  set σ : F →+* ℂ := w.embedding
  set d : ℕ := Module.finrank ℚ F
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set c_inf : ℝ := Real.pi / (d : ℝ) + 1 / (d : ℝ)
  have hc_pos : 0 < c_inf := by positivity
  set K_M : ℝ := C₀ + c_inf / Real.log 2
  have hKM_pos : 0 < K_M := by positivity
  have hlogE_const_pos : 0 < Real.log (Real.exp 1 * (C₀ + 1)) := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact Real.log_pos (by nlinarith)
  set K_E : ℝ := Real.log (Real.exp 1 * (C₀ + 1)) / Real.log 2 + 1
  have hKE_pos : 0 < K_E := by positivity
  have hBW_pos : 0 < bakerWustholzConst (s + 1) d :=
    bakerWustholzConst_pos (Nat.le_add_left 1 s) hd
  have hm1_pos : 0 < bakerModifiedHeight σ (-1) := bakerModifiedHeight_pos σ (-1)
  have hlogs1_pos : 0 < Real.log (s + 1 : ℝ) + 1 := by
    have h0 : 0 ≤ Real.log (s + 1 : ℝ) := Real.log_nonneg (by norm_cast; omega)
    linarith
  set K_BW : ℝ := 1 / (Real.log 2) ^ s +
    bakerWustholzConst (s + 1) d * bakerModifiedHeight σ (-1) * K_M ^ s *
      (Real.log (s + 1 : ℝ) + 1)
  have hKBW_pos : 0 < K_BW := by positivity
  set C_loc : ℝ := K_BW * K_E * (1 / (Real.log 2) ^ 2)
  refine ⟨C_loc, by positivity, ?_⟩
  intro Y hY α b hα hΘ hht hb_le
  have hlogY_ge : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hlogY_pos : 0 < Real.log Y := hlog2_pos.trans_le hlogY_ge
  have hσ_map : σ ((∏ i, α i ^ b i) - 1) = (∏ i, σ (α i) ^ b i) - 1 := by
    simp [map_sub, map_prod, map_zpow₀]
  have hprod_ne1 : (∏ i, σ (α i) ^ b i) ≠ 1 := fun h1 ↦
    ((map_ne_zero σ).mpr hΘ) (by rw [hσ_map, h1, sub_self])
  have hbw := bakerWustholz_norm_prod_zpow_sub_one σ α hα b hprod_ne1
  set E : ℝ := Real.exp 1 * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ)
  have hE_ge_e : Real.exp 1 ≤ E :=
    le_mul_of_one_le_right (Real.exp_pos 1).le (le_max_left 1 _)
  have hE_pos : 0 < E := (Real.exp_pos 1).trans_le hE_ge_e
  have hlogE_nonneg : 0 ≤ Real.log E :=
    (zero_le_one.trans_eq (Real.log_exp 1).symm).trans (Real.log_le_log (Real.exp_pos 1) hE_ge_e)
  have hE_le : E ≤ (Real.exp 1 * (C₀ + 1)) * Y := by
    have hmax_le : max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ (C₀ + 1) * Y :=
      max_le (by nlinarith) ((sup_natAbs_le_of_forall_abs_le hs hb_le).trans (by nlinarith))
    calc E = Real.exp 1 * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) := rfl
      _ ≤ Real.exp 1 * ((C₀ + 1) * Y) := mul_le_mul_of_nonneg_left hmax_le (Real.exp_pos 1).le
      _ = (Real.exp 1 * (C₀ + 1)) * Y := by ring
  have hlogE_le : Real.log E ≤ K_E * Real.log Y := by
    have hscale : Real.log (Real.exp 1 * (C₀ + 1)) ≤
        (Real.log (Real.exp 1 * (C₀ + 1)) / Real.log 2) * Real.log Y := by
      calc Real.log (Real.exp 1 * (C₀ + 1))
          = (Real.log (Real.exp 1 * (C₀ + 1)) / Real.log 2) * Real.log 2 :=
            (div_mul_cancel₀ _ hlog2_pos.ne').symm
        _ ≤ (Real.log (Real.exp 1 * (C₀ + 1)) / Real.log 2) * Real.log Y :=
            mul_le_mul_of_nonneg_left hlogY_ge (by positivity)
    calc Real.log E
        ≤ Real.log ((Real.exp 1 * (C₀ + 1)) * Y) := Real.log_le_log hE_pos hE_le
      _ = Real.log (Real.exp 1 * (C₀ + 1)) + Real.log Y :=
          Real.log_mul (by positivity) (by linarith)
      _ ≤ (Real.log (Real.exp 1 * (C₀ + 1)) / Real.log 2) * Real.log Y + Real.log Y := by linarith
      _ = K_E * Real.log Y := by ring
  have hmult_le : bakerWustholzMultConst σ α ≤ K_BW * (Real.log Y) ^ s :=
    bakerWustholzMultConst_le_mul_log_pow σ hC₀ hY hα hht
  have hexp_bound : bakerWustholzMultConst σ α * Real.log E ≤ C_loc * (Real.log Y) ^ (s + 3) := by
    calc bakerWustholzMultConst σ α * Real.log E
        ≤ (K_BW * (Real.log Y) ^ s) * (K_E * Real.log Y) :=
          mul_le_mul hmult_le hlogE_le hlogE_nonneg (by positivity)
      _ = (K_BW * K_E) * (Real.log Y) ^ (s + 1) := by
          rw [pow_succ]
          ring
      _ ≤ (K_BW * K_E) * ((1 / (Real.log 2) ^ 2) * (Real.log Y) ^ ((s + 1) + 2)) :=
          mul_le_mul_of_nonneg_left (log_pow_le_div_log_two_pow_mul hY (s + 1) 2) (by positivity)
      _ = C_loc * (Real.log Y) ^ (s + 3) := by ring
  have hrpow_eq : E ^ (-bakerWustholzMultConst σ α) =
      Real.exp (-(bakerWustholzMultConst σ α * Real.log E)) := by
    rw [Real.rpow_def_of_pos hE_pos]
    congr 1
    ring
  have hnorm_eq : ‖(∏ i, σ (α i) ^ b i) - 1‖ =
      placeAbsVal (Sum.inr w) ((∏ i, α i ^ b i) - 1) := by
    rw [← hσ_map, placeAbsVal_inr_apply, InfinitePlace.norm_embedding_eq]
  rw [← hnorm_eq]
  refine (Real.exp_le_exp.mpr ?_).trans (hrpow_eq ▸ hbw)
  linarith

/-- **Fixed-field local logarithmic separation**: for any place $v$ of a number field $F$, any
$s \ge 1$, and any constant $C_0 > 0$, there exists a constant $C_{\mathrm{loc}} > 0$ such that
whenever $Y \ge 2$, $\alpha_1, \dots, \alpha_s \in F^\times$, and $b_1, \dots, b_s \in \mathbb{Z}$
satisfy $\prod_{i=1}^s \alpha_i^{b_i} - 1 \ne 0$, $h(\alpha_i) \le C_0 \log Y$, and
$|b_i| \le C_0 Y$ for all $i$, we have
$\exp\bigl(-C_{\mathrm{loc}} (\log Y)^{s + 3}\bigr) \le
\bigl|\prod_{i=1}^s \alpha_i^{b_i} - 1\bigr|_v$. -/
theorem exists_local_logarithmic_separation
    (v : TauCeti.GlobalNumberFields.Place F) {s : ℕ} (hs : 1 ≤ s) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C_loc > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ (α : Fin s → F) (b : Fin s → ℤ),
      (∀ i, α i ≠ 0) →
      (∏ i, α i ^ b i) - 1 ≠ 0 →
      (∀ i, absLogHeight₁ (α i) ≤ C₀ * Real.log Y) →
      (∀ i, |(b i : ℝ)| ≤ C₀ * Y) →
      Real.exp (-C_loc * (Real.log Y) ^ (s + 3)) ≤ placeAbsVal v ((∏ i, α i ^ b i) - 1) := by
  cases v with
  | inl q => exact exists_local_logarithmic_separation_inl q hs hC₀
  | inr w => exact exists_local_logarithmic_separation_inr w hs hC₀

/-- **Separation of low-height multiplicative translates**: given a subgroup $\Gamma \le F^\times$
with torsion-free quotient isomorphism $\psi : \Gamma / \Gamma_{\mathrm{tors}} \simeq
\mathbb{Z}^\rho$, a place $v$ of $F$, and constants $C_h > 0$ and $C_G \ge 1$, there exists
$C_{\mathrm{sep}} > 0$ such that for any $Y \ge 2$, any finite coefficient set $P \subseteq F$ with
$R(P) \le C_h \log Y$, any $(c_G, C_G, Y)$-lattice subset $G \subseteq \Gamma$, and any
$m, m' \in P \setminus \{0\}$ and $g, g' \in G$ with $m g \ne m' g'$, we have
$\exp\bigl(-C_{\mathrm{sep}} (\log Y)^{\rho + 4}\bigr) \le \bigl|(m g) / (m' g') - 1\bigr|_v$. -/
theorem exists_bounded_translate_separation
    {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    (v : TauCeti.GlobalNumberFields.Place F)
    {C_h c_G C_G : ℝ} (hCh : 0 < C_h) (hCG : 1 ≤ C_G) :
    ∃ C_sep > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ {P : Set F} {G : Set Γ},
      P.Finite →
      ratioHeight P ≤ C_h * Real.log Y →
      IsMulLatticeSetAt ψ c_G C_G Y G →
      ∀ {m m' : F}, m ∈ P \ {0} → m' ∈ P \ {0} →
      ∀ {g g' : Γ}, g ∈ G → g' ∈ G →
      m * (((g : Γ) : Fˣ) : F) ≠ m' * (((g' : Γ) : Fˣ) : F) →
      Real.exp (-C_sep * (Real.log Y) ^ (ρ + 4)) ≤
        placeAbsVal v ((m * (((g : Γ) : Fˣ) : F)) / (m' * (((g' : Γ) : Fˣ) : F)) - 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set S_γ : ℝ := ∑ i : Fin ρ, absLogHeight₁ (((latticeBasisGen ψ i : Γ) : Fˣ) : F)
  have hSγ_nonneg : 0 ≤ S_γ := Finset.sum_nonneg fun i _ ↦ zero_le_absLogHeight₁ _
  set C₀ : ℝ := C_h + 2 * C_G + S_γ / Real.log 2
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨C_sep, hCsep_pos, hloc⟩ :=
    exists_local_logarithmic_separation v (Nat.le_add_left 1 ρ) hC₀
  refine ⟨C_sep, hCsep_pos, ?_⟩
  intro Y hY P G hP hratio hG m m' hm hm' g g' hg hg' hne
  have hlogY_ge : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hlogY_pos : 0 < Real.log Y := hlog2_pos.trans_le hlogY_ge
  have hbox := ((isMulLatticeSetAt_iff ψ).mp hG).2.1
  let coeF : Γ →* F := (Units.coeHom F).comp Γ.subtype
  have hcoeF_apply (x : Γ) : coeF x = (((x : Γ) : Fˣ) : F) := rfl
  have hcoeF_ne_zero (x : Γ) : coeF x ≠ 0 := (x : Fˣ).ne_zero
  have hcoeF_zpow (x : Γ) (k : ℤ) : coeF (x ^ k) = (coeF x) ^ k := by
    simp [coeF]
  have hcoeF_div (x y : Γ) : coeF (x / y) = coeF x / coeF y := by
    simp [coeF, div_eq_mul_inv]
  set ζ : F := coeF (latticeTorsionPart ψ (g / g') : Γ)
  have hζ_fin : IsOfFinOrder ζ := isOfFinOrder_latticeTorsionPart ψ (g / g')
  have hζ_ne : ζ ≠ 0 := hcoeF_ne_zero _
  let α : Fin (ρ + 1) → F :=
    Fin.cons ((m / m') * ζ) (fun i : Fin ρ ↦ coeF (latticeBasisGen ψ i))
  let c : Fin (ρ + 1) → ℤ :=
    Fin.cons 1 (fun i : Fin ρ ↦ latticeExp ψ g i - latticeExp ψ g' i)
  have hprod_eq : (∏ j : Fin (ρ + 1), α j ^ c j) =
      (m * (((g : Γ) : Fˣ) : F)) / (m' * (((g' : Γ) : Fˣ) : F)) := by
    rw [Fin.prod_univ_succ]
    simp only [α, c, Fin.cons_zero, Fin.cons_succ, zpow_one]
    have hdecomp := congrArg coeF (eq_latticeTorsionPart_mul_prod_zpow ψ (g / g'))
    rw [map_mul, map_prod, hcoeF_div] at hdecomp
    have hprod_zpow :
        (∏ i : Fin ρ, coeF (latticeBasisGen ψ i ^ latticeExp ψ (g / g') i)) =
          ∏ i : Fin ρ, (coeF (latticeBasisGen ψ i)) ^ (latticeExp ψ g i - latticeExp ψ g' i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hcoeF_zpow, latticeExp_div, Pi.sub_apply]
    rw [hprod_zpow] at hdecomp
    calc ((m / m') * ζ) *
            ∏ i : Fin ρ, (coeF (latticeBasisGen ψ i)) ^ (latticeExp ψ g i - latticeExp ψ g' i)
        = (m / m') * (ζ *
            ∏ i : Fin ρ, (coeF (latticeBasisGen ψ i)) ^ (latticeExp ψ g i - latticeExp ψ g' i)) :=
          mul_assoc _ _ _
      _ = (m / m') * (coeF g / coeF g') := by rw [← hdecomp]
      _ = (m * (((g : Γ) : Fˣ) : F)) / (m' * (((g' : Γ) : Fˣ) : F)) := by
          rw [hcoeF_apply, hcoeF_apply, mul_div_mul_comm]
  have hα_ne : ∀ j : Fin (ρ + 1), α j ≠ 0 := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [α, Fin.cons_zero]
      exact mul_ne_zero (div_ne_zero hm.2 hm'.2) hζ_ne
    · intro i
      simp only [α, Fin.cons_succ]
      exact hcoeF_ne_zero _
  have hΘ_ne : (∏ j : Fin (ρ + 1), α j ^ c j) - 1 ≠ 0 := by
    rw [hprod_eq, sub_ne_zero]
    exact (div_eq_one_iff_eq (mul_ne_zero hm'.2 (g' : Fˣ).ne_zero)).not.mpr hne
  have hα_ht : ∀ j : Fin (ρ + 1), absLogHeight₁ (α j) ≤ C₀ * Real.log Y := by
    intro j
    have hSγ_scale : S_γ ≤ (S_γ / Real.log 2) * Real.log Y := by
      calc S_γ = (S_γ / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2_pos.ne').symm
        _ ≤ (S_γ / Real.log 2) * Real.log Y :=
            mul_le_mul_of_nonneg_left hlogY_ge (by positivity)
    refine Fin.cases ?_ ?_ j
    · simp only [α, Fin.cons_zero]
      rw [mul_comm, absLogHeight₁_mul_of_isOfFinOrder hζ_fin]
      have hdiv_le : absLogHeight₁ (m / m') ≤ C_h * Real.log Y :=
        (absLogHeight₁_div_le_ratioHeight hP hm hm').trans hratio
      have hextra : 0 ≤ (2 * C_G + S_γ / Real.log 2) * Real.log Y := by positivity
      calc absLogHeight₁ (m / m')
          ≤ C_h * Real.log Y := hdiv_le
        _ ≤ C_h * Real.log Y + (2 * C_G + S_γ / Real.log 2) * Real.log Y := by linarith
        _ = C₀ * Real.log Y := by ring
    · intro i
      simp only [α, Fin.cons_succ, hcoeF_apply]
      have hi_le : absLogHeight₁ (((latticeBasisGen ψ i : Γ) : Fˣ) : F) ≤ S_γ :=
        Finset.single_le_sum
          (f := fun k : Fin ρ ↦ absLogHeight₁ (((latticeBasisGen ψ k : Γ) : Fˣ) : F))
          (fun _ _ ↦ zero_le_absLogHeight₁ _) (Finset.mem_univ i)
      have hextra : 0 ≤ (C_h + 2 * C_G) * Real.log Y := by positivity
      calc absLogHeight₁ (((latticeBasisGen ψ i : Γ) : Fˣ) : F)
          ≤ S_γ := hi_le
        _ ≤ (S_γ / Real.log 2) * Real.log Y := hSγ_scale
        _ ≤ (C_h + 2 * C_G) * Real.log Y + (S_γ / Real.log 2) * Real.log Y := by linarith
        _ = C₀ * Real.log Y := by ring
  have hc_le : ∀ j : Fin (ρ + 1), |(c j : ℝ)| ≤ C₀ * Y := by
    intro j
    have hSγ_div_nonneg : 0 ≤ S_γ / Real.log 2 := by positivity
    refine Fin.cases ?_ ?_ j
    · simp only [c, Fin.cons_zero, Int.cast_one, abs_one]
      nlinarith
    · intro i
      simp only [c, Fin.cons_succ, Int.cast_sub]
      calc |(latticeExp ψ g i : ℝ) - (latticeExp ψ g' i : ℝ)|
          ≤ |(latticeExp ψ g i : ℝ)| + |(latticeExp ψ g' i : ℝ)| := abs_sub _ _
        _ ≤ C_G * Y + C_G * Y := add_le_add (hbox g hg i) (hbox g' hg' i)
        _ ≤ C₀ * Y := by nlinarith
  have hres := hloc hY α c hα_ne hΘ_ne hα_ht hc_le
  rwa [hprod_eq] at hres

end LocalSeparation

end Papers.arxiv_2610_26737
