module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import PaperLib.NumberTheory.Farey.Dissection
import PaperLib.NumberTheory.LSeries.DirichletOrdered
import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import TauCeti.Data.ZMod.Count

/-!
# Auxiliary Lemmas for Exponential Sums over Squarefree Integers

This module formalizes in Lean with standard axioms all eight auxiliary lemmas of Section 2 of
Nicolas Robles, Alexandru Zaharescu, and Dirk Zeindler, *On the exponential sum over squarefree
integers* (`arXiv:2609.03961v1`):

1. Geometric-progression bound for exponential sums over consecutive integers;
2. Rational-approximation spacing bound for $\sum_{1 \le h \le H} \min(K, (2\|\alpha h\|)^{-1})$;
3. Explicit finite Fejér trigonometric polynomial majorant `fejerMajorant` of degree at most $M/2$
   with nonnegative symmetric coefficients bounded by $12 \log(2M)$;
4. Dirichlet's simultaneous rational approximation lemma with coprime denominator;
5. Dyadic prime-counting lower bound $\pi(2y) - \pi(y) \gg y / \log y$ from the Prime Number
   Theorem;
6. CRT factorization, norm bound, and vanishing criterion for the quadratic product Gauss sum;
7. Non-principal Pólya--Vinogradov bound for the quadratic product character $\chi_{pp'}$;
8. Completion modulo $pp'r$ of a quadratic character sum twisted by an additive character mod $r$.

## Main declarations

- `Papers.arxiv_2609_03961.norm_sum_Icc_stdExp_le_min_inv_two_distInt`,
  `Papers.arxiv_2609_03961.norm_sum_stdExp_le_min_inv_two_distInt`: geometric-progression cap.
- `Papers.arxiv_2609_03961.sum_min_inv_two_distInt_le`,
  `Papers.arxiv_2609_03961.exists_sum_min_inv_two_distInt_le`: spacing estimate for
  $\sum_{1 \le h \le H} \min(K, (2\|\alpha h\|)^{-1})$.
- `Papers.arxiv_2609_03961.fejerDeg`, `Papers.arxiv_2609_03961.fejerCoeff`,
  `Papers.arxiv_2609_03961.fejerMajorant`,
  `Papers.arxiv_2609_03961.exists_trigPoly_majorant`: finite Fejér majorant construction.
- `Papers.arxiv_2609_03961.exists_coprime_rat_approx`: Dirichlet rational approximation.
- `Papers.arxiv_2609_03961.exists_primeCounting_two_mul_sub_ge`,
  `Papers.arxiv_2609_03961.exists_card_primes_Ioc_two_mul_ge`: dyadic prime lower bound.
- `Papers.arxiv_2609_03961.norm_gaussSum_legendre_prod_le`,
  `Papers.arxiv_2609_03961.gaussSum_legendre_prod_eq_zero_of_gcd_gt_one`: quadratic product
  Gauss sum bounds.
- `Papers.arxiv_2609_03961.chiQuadProd`,
  `Papers.arxiv_2609_03961.exists_norm_sum_legendre_prod_le`: non-principal real Dirichlet
  character $\chi_{pp'}$ and Pólya--Vinogradov bound.
- `Papers.arxiv_2609_03961.norm_sum_Icc_legendre_prod_mul_stdExp_le`,
  `Papers.arxiv_2609_03961.exists_norm_sum_legendre_prod_mul_stdExp_le`: completed mixed
  character sum bound modulo $pp'r$.

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 2, `sec:lemmas`):
  - `lem:geometric`: `norm_sum_Icc_stdExp_le_min_inv_two_distInt`,
    `norm_sum_stdExp_le_min_inv_two_distInt`, `norm_sum_Ioc_stdExp_le_min_inv_two_distInt`,
    `norm_sum_nat_Icc_stdExp_le_min_inv_two_distInt`,
    `norm_sum_nat_Ioc_stdExp_le_min_inv_two_distInt`.
  - `lem:spacing`: `sum_min_inv_two_distInt_le`, `exists_sum_min_inv_two_distInt_le`.
  - `lem:majorant`: `fejerKernel`, `fejerDeg`, `fejerCoeff`, `fejerMajorant`,
    `fejerDeg_le_half`, `fejerCoeff_neg`, `fejerCoeff_nonneg`, `fejerCoeff_le`,
    `fejerMajorant_eq_sum`, `fejerMajorant_nonneg`, `min_inv_two_distInt_le_fejerMajorant`,
    `exists_trigPoly_majorant`.
  - `lem:Dirichlet`: `exists_coprime_rat_approx`.
  - `lem:primes`: `exists_primeCounting_two_mul_sub_ge`, `exists_card_primes_Ioc_two_mul_ge`.
  - `lem:Gauss`: `norm_gaussSum_legendre_prod_le`,
    `gaussSum_legendre_prod_eq_zero_of_gcd_gt_one`, `norm_gaussSum_range_legendre_prod_le`,
    `gaussSum_range_legendre_prod_eq_zero_of_gcd_gt_one`.
  - `lem:PV`: `chiQuadProd`, `chiQuadProd_apply_intCast`, `chiQuadProd_ne_one`,
    `norm_sum_Icc_legendre_prod_le`, `exists_norm_sum_legendre_prod_le`.
  - `lem:completion`: `norm_sum_Icc_legendre_prod_mul_stdExp_le`,
    `exists_norm_sum_legendre_prod_mul_stdExp_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

/-! ### Private helper lemmas for caps and nearest-integer distance -/

private noncomputable def halfCap (Y θ : ℝ) : ℝ :=
  if Real.distInt θ = 0 then Y else min Y (1 / (2 * Real.distInt θ))

private lemma halfCap_eq_half_expSumCap (Y θ : ℝ) :
    halfCap Y θ = (1 / 2 : ℝ) * Real.expSumCap (2 * Y) θ := by
  by_cases h0 : Real.distInt θ = 0
  · rw [halfCap, ite_eq_left h0, Real.expSumCap_of_distInt_eq_zero h0]; ring
  · have hpos : 0 < Real.distInt θ := lt_of_le_of_ne (Real.distInt_nonneg θ) (Ne.symm h0)
    rw [halfCap, ite_eq_right h0, Real.expSumCap_of_distInt_pos hpos,
      mul_min_of_nonneg _ _ (by norm_num)]
    congr 1
    · ring
    · field_simp [hpos.ne']

private lemma distInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.distInt x = |x| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int x 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  rw [hm]
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
    have hx_lo : -(1 / 2) ≤ x := (abs_le.mp hx).1
    calc |x| ≤ 1 / 2 := hx
      _ ≤ x - (m : ℝ) := by linarith
      _ ≤ |x - (m : ℝ)| := le_abs_self _
  · simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2
    calc |x| ≤ 1 / 2 := hx
      _ ≤ (m : ℝ) - x := by linarith
      _ = -(x - (m : ℝ)) := by ring
      _ ≤ |x - (m : ℝ)| := neg_le_abs _

/-! ### Geometric-progression bound for exponential sums -/

private lemma sum_Icc_stdExp_eq_geom (θ : ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, CircleMethod.stdExp (θ * (n : ℝ)) =
      CircleMethod.stdExp (θ * (a : ℝ)) *
        ∑ j ∈ Finset.range (Finset.Icc a b).card, CircleMethod.stdExp θ ^ j := by
  set N : ℕ := (Finset.Icc a b).card
  have hN_cast : (N : ℤ) = b + 1 - a := by
    rw [show N = (Finset.Icc a b).card from rfl, Int.card_Icc]
    exact Int.toNat_of_nonneg (by omega)
  rw [Finset.mul_sum]; symm
  refine Finset.sum_nbij' (fun j : ℕ ↦ a + (j : ℤ)) (fun n : ℤ ↦ (n - a).toNat)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
    (fun _ _ ↦ by simp)
    (fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; rw [Int.toNat_of_nonneg (by omega)]; ring)
    (fun j _ ↦ by
      rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add]; congr 1; push_cast; ring)

/-- Geometric-progression bound on a closed integer interval `[a, b]` of at most `Y ≥ 1`
elements: `‖∑ n ∈ Finset.Icc a b, e(θ n)‖ ≤ min(Y, (2‖θ‖)⁻¹)` (interpreted as `Y` when
`‖θ‖ = 0`). -/
theorem norm_sum_Icc_stdExp_le_min_inv_two_distInt {Y : ℝ} (hY : 1 ≤ Y) (θ : ℝ)
    (a b : ℤ) (hcard : ((Finset.Icc a b).card : ℝ) ≤ Y) :
    ‖∑ n ∈ Finset.Icc a b, CircleMethod.stdExp (θ * (n : ℝ))‖ ≤
      if Real.distInt θ = 0 then Y else min Y (1 / (2 * Real.distInt θ)) := by
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have htriv : ‖∑ n ∈ Finset.Icc a b, CircleMethod.stdExp (θ * (n : ℝ))‖ ≤ Y := by
    calc ‖∑ n ∈ Finset.Icc a b, CircleMethod.stdExp (θ * (n : ℝ))‖
        ≤ ∑ n ∈ Finset.Icc a b, ‖CircleMethod.stdExp (θ * (n : ℝ))‖ := norm_sum_le _ _
      _ = ((Finset.Icc a b).card : ℝ) := by
          simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ Y := hcard
  by_cases h0 : Real.distInt θ = 0
  · rwa [ite_eq_left h0]
  · rw [ite_eq_right h0]
    refine le_min htriv ?_
    have hpos : 0 < Real.distInt θ := lt_of_le_of_ne (Real.distInt_nonneg θ) (Ne.symm h0)
    rcases le_or_gt a b with hab | hba
    · have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one θ
      have hne1 : CircleMethod.stdExp θ ≠ 1 := fun heq ↦ by
        rw [heq, sub_self, norm_zero] at h4; linarith
      rw [sum_Icc_stdExp_eq_geom θ hab, geom_sum_eq hne1, norm_mul, CircleMethod.norm_stdExp,
        one_mul, norm_div]
      have hnum : ‖CircleMethod.stdExp θ ^ (Finset.Icc a b).card - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by norm_num [norm_pow])
      calc ‖CircleMethod.stdExp θ ^ (Finset.Icc a b).card - 1‖ / ‖CircleMethod.stdExp θ - 1‖
          ≤ 2 / (4 * Real.distInt θ) := div_le_div₀ zero_le_two hnum (by positivity) h4
        _ = 1 / (2 * Real.distInt θ) := by ring
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity

/-- Geometric-progression bound for any finite set `I : Finset ℤ` of at most `Y ≥ 1` consecutive
integers. -/
theorem norm_sum_stdExp_le_min_inv_two_distInt {Y : ℝ} (hY : 1 ≤ Y) (θ : ℝ)
    {I : Finset ℤ} (hI_int : ∃ a b : ℤ, I = Finset.Icc a b) (hI_card : (I.card : ℝ) ≤ Y) :
    ‖∑ n ∈ I, CircleMethod.stdExp (θ * (n : ℝ))‖ ≤
      if Real.distInt θ = 0 then Y else min Y (1 / (2 * Real.distInt θ)) := by
  rcases hI_int with ⟨a, b, rfl⟩
  exact norm_sum_Icc_stdExp_le_min_inv_two_distInt hY θ a b hI_card

/-- Geometric-progression bound on a half-open integer interval `(a, b]` of at most `Y ≥ 1`
elements. -/
theorem norm_sum_Ioc_stdExp_le_min_inv_two_distInt {Y : ℝ} (hY : 1 ≤ Y) (θ : ℝ)
    (a b : ℤ) (hcard : ((Finset.Ioc a b).card : ℝ) ≤ Y) :
    ‖∑ n ∈ Finset.Ioc a b, CircleMethod.stdExp (θ * (n : ℝ))‖ ≤
      if Real.distInt θ = 0 then Y else min Y (1 / (2 * Real.distInt θ)) := by
  have hI : Finset.Ioc a b = Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hI] at hcard ⊢
  exact norm_sum_Icc_stdExp_le_min_inv_two_distInt hY θ (a + 1) b hcard

/-- Natural-number closed-interval specialization of the geometric-progression bound. -/
theorem norm_sum_nat_Icc_stdExp_le_min_inv_two_distInt {Y : ℝ} (hY : 1 ≤ Y) (θ : ℝ)
    (a b : ℕ) (hcard : ((Finset.Icc a b).card : ℝ) ≤ Y) :
    ‖∑ n ∈ Finset.Icc a b, CircleMethod.stdExp (θ * (n : ℝ))‖ ≤
      if Real.distInt θ = 0 then Y else min Y (1 / (2 * Real.distInt θ)) := by
  have hbij : ∑ n ∈ Finset.Icc a b, CircleMethod.stdExp (θ * (n : ℝ)) =
      ∑ n ∈ Finset.Icc (a : ℤ) b, CircleMethod.stdExp (θ * (n : ℝ)) :=
    Finset.sum_nbij' (Nat.cast : ℕ → ℤ) Int.toNat
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
      (fun z hz ↦ by rw [Finset.mem_Icc] at hz ⊢; omega)
      (fun _ _ ↦ rfl)
      (fun z hz ↦ by rw [Finset.mem_Icc] at hz; exact Int.toNat_of_nonneg (by omega))
      (fun _ _ ↦ by simp)
  rw [hbij]
  exact norm_sum_Icc_stdExp_le_min_inv_two_distInt hY θ a b (by
    rwa [show (Finset.Icc (a : ℤ) b).card = (Finset.Icc a b).card by
      simp only [Int.card_Icc, Nat.card_Icc]; omega])

/-- Natural-number half-open-interval specialization of the geometric-progression bound. -/
theorem norm_sum_nat_Ioc_stdExp_le_min_inv_two_distInt {Y : ℝ} (hY : 1 ≤ Y) (θ : ℝ)
    (a b : ℕ) (hcard : ((Finset.Ioc a b).card : ℝ) ≤ Y) :
    ‖∑ n ∈ Finset.Ioc a b, CircleMethod.stdExp (θ * (n : ℝ))‖ ≤
      if Real.distInt θ = 0 then Y else min Y (1 / (2 * Real.distInt θ)) := by
  have hI : Finset.Ioc a b = Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hI] at hcard ⊢
  exact norm_sum_nat_Icc_stdExp_le_min_inv_two_distInt hY θ (a + 1) b hcard

/-! ### Rational-approximation spacing bound -/

/-- Explicit-constant rational-approximation spacing bound: for $H, K \ge 1$, $(b, r) = 1$ with
$r \ge 1$, and $\alpha = b/r + \beta$ with $|\beta| \le r^{-2}$,
$\sum_{1 \le h \le H} \min(K, (2\|\alpha h\|)^{-1}) \le 12 (HK/r + H + K + r) \log(2r)$. -/
theorem sum_min_inv_two_distInt_le {H K : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (b : ℤ) {r : ℕ} (hr : 1 ≤ r) (hcop : IsCoprime b (r : ℤ)) {α β : ℝ}
    (hα : α = (b : ℝ) / r + β) (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) :
    ∑ h ∈ Finset.Icc 1 ⌊H⌋₊,
        (if Real.distInt (α * h) = 0 then K else min K (1 / (2 * Real.distInt (α * h)))) ≤
      12 * (H * K / r + H + K + r) * Real.log (2 * r) := by
  have hM : 1 ≤ ⌊H⌋₊ := Nat.floor_pos.mpr hH
  have hbase := CircleMethod.sum_Icc_expSumCap_const_le hr hM (by linarith : 0 ≤ 2 * K) hcop
    (by rwa [hα, add_sub_cancel_left] : |α - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2)
  have hsum_eq :
      ∑ h ∈ Finset.Icc 1 ⌊H⌋₊,
          (if Real.distInt (α * h) = 0 then K else min K (1 / (2 * Real.distInt (α * h)))) =
        (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, Real.expSumCap (2 * K) (h * α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [mul_comm α (h : ℝ)]
    exact halfCap_eq_half_expSumCap K ((h : ℝ) * α)
  have hfloor : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le (by linarith)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog_r_nn : 0 ≤ Real.log r := Real.log_nonneg (Nat.one_le_cast.mpr hr)
  have hlog2r_eq : Real.log (2 * (r : ℝ)) = Real.log 2 + Real.log r :=
    Real.log_mul two_ne_zero hr_pos.ne'
  have hlog2 := Real.log_two_gt_d9
  have hone_le_two_log2r : 1 ≤ 2 * Real.log (2 * (r : ℝ)) := by linarith
  have hlog_cmp : 1 + Real.log r ≤ 2 * Real.log (2 * (r : ℝ)) := by linarith
  have hlog2r_pos : 0 < Real.log (2 * (r : ℝ)) := by linarith
  have hstep1 :
      (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, Real.expSumCap (2 * K) (h * α) ≤
        (3 * H / r + 1) * (2 * K + 4 * r * Real.log (2 * r)) := by
    have hfac1 : 3 * (⌊H⌋₊ : ℝ) / r + 1 ≤ 3 * H / r + 1 := by gcongr
    have hfac2 : 2 * (2 * K) + 4 * r * (1 + Real.log r) =
        2 * (2 * K + 2 * r * (1 + Real.log r)) := by ring
    calc (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, Real.expSumCap (2 * K) (h * α)
        ≤ (1 / 2 : ℝ) * ((3 * (⌊H⌋₊ : ℝ) / r + 1) * (2 * (2 * K) + 4 * r * (1 + Real.log r))) :=
          mul_le_mul_of_nonneg_left hbase (by norm_num)
      _ = (3 * (⌊H⌋₊ : ℝ) / r + 1) * (2 * K + 2 * r * (1 + Real.log r)) := by rw [hfac2]; ring
      _ ≤ (3 * H / r + 1) * (2 * K + 2 * r * (1 + Real.log r)) :=
          mul_le_mul_of_nonneg_right hfac1 (by positivity)
      _ ≤ (3 * H / r + 1) * (2 * K + 4 * r * Real.log (2 * r)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hexpand :
      (3 * H / r + 1) * (2 * K + 4 * r * Real.log (2 * r)) =
        6 * (H * K / r) + 12 * H * Real.log (2 * r) + 2 * K + 4 * r * Real.log (2 * r) := by
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'; field_simp; ring
  have h1 : 6 * (H * K / r) ≤ 12 * (H * K / r) * Real.log (2 * r) := by
    calc 6 * (H * K / r) = 6 * (H * K / r) * 1 := by ring
      _ ≤ 6 * (H * K / r) * (2 * Real.log (2 * r)) :=
          mul_le_mul_of_nonneg_left hone_le_two_log2r (by positivity)
      _ = 12 * (H * K / r) * Real.log (2 * r) := by ring
  have h2 : 2 * K ≤ 12 * K * Real.log (2 * r) := by
    calc 2 * K = 2 * K * 1 := by ring
      _ ≤ 2 * K * (2 * Real.log (2 * r)) :=
          mul_le_mul_of_nonneg_left hone_le_two_log2r (by positivity)
      _ ≤ 12 * K * Real.log (2 * r) := by nlinarith
  rw [hsum_eq]
  calc (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, Real.expSumCap (2 * K) (h * α)
      ≤ 6 * (H * K / r) + 12 * H * Real.log (2 * r) + 2 * K + 4 * r * Real.log (2 * r) :=
        hstep1.trans_eq hexpand
    _ ≤ 12 * (H * K / r) * Real.log (2 * r) + 12 * H * Real.log (2 * r) +
          12 * K * Real.log (2 * r) + 12 * r * Real.log (2 * r) := by nlinarith
    _ = 12 * (H * K / r + H + K + r) * Real.log (2 * r) := by ring

/-- Existential rational-approximation spacing bound with an absolute implied constant. -/
theorem exists_sum_min_inv_two_distInt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (H K : ℝ), 1 ≤ H → 1 ≤ K → ∀ (b : ℤ) (r : ℕ), 1 ≤ r →
      IsCoprime b (r : ℤ) → ∀ α β : ℝ, α = (b : ℝ) / r + β → |β| ≤ 1 / (r : ℝ) ^ 2 →
      ∑ h ∈ Finset.Icc 1 ⌊H⌋₊,
          (if Real.distInt (α * h) = 0 then K else min K (1 / (2 * Real.distInt (α * h)))) ≤
        C * (H * K / r + H + K + r) * Real.log (2 * r) :=
  ⟨12, by norm_num, fun _ _ hH hK b _ hr hcop _ _ hα hβ ↦
    sum_min_inv_two_distInt_le hH hK b hr hcop hα hβ⟩

/-! ### Finite Fejér trigonometric polynomial majorant -/

/-- The Fejér kernel $F_H(x) = \frac{1}{H} \left|\sum_{0 \le n < H} e(nx)\right|^2$. -/
@[expose] noncomputable def fejerKernel (H : ℕ) (x : ℝ) : ℝ :=
  (1 / (H : ℝ)) * ‖∑ n ∈ Finset.range H, CircleMethod.stdExp ((n : ℝ) * x)‖ ^ 2

/-- Definitional equality for `fejerKernel`. -/
theorem fejerKernel_def (H : ℕ) (x : ℝ) :
    fejerKernel H x =
      (1 / (H : ℝ)) * ‖∑ n ∈ Finset.range H, CircleMethod.stdExp ((n : ℝ) * x)‖ ^ 2 := rfl

/-- Nonnegativity of the Fejér kernel `fejerKernel`. -/
theorem fejerKernel_nonneg (H : ℕ) (x : ℝ) : 0 ≤ fejerKernel H x := by
  rw [fejerKernel_def]; positivity

private lemma card_range_prod_filter_sub_eq {H : ℕ} {h : ℤ} (hh : h.natAbs ≤ H) :
    ((Finset.range H ×ˢ Finset.range H).filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = h)).card =
      H - h.natAbs := by
  rw [← Finset.card_range (H - h.natAbs)]; symm
  rcases le_or_gt 0 h with hh0 | hh0
  · have h_eq : (h.natAbs : ℤ) = h := Int.natAbs_of_nonneg hh0
    refine Finset.card_bij (fun n _ ↦ (n + h.natAbs, n))
      (fun n hn ↦ by
        rw [Finset.mem_range] at hn
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp heq).2)
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩)
  · have h_eq : -(h.natAbs : ℤ) = h := by linarith [Int.ofNat_natAbs_of_nonpos hh0.le]
    refine Finset.card_bij (fun m _ ↦ (m, m + h.natAbs))
      (fun m hm ↦ by
        rw [Finset.mem_range] at hm
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp heq).1)
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩)

private lemma fejerKernel_eq_sum {H : ℕ} (hH : 1 ≤ H) (x : ℝ) :
    (fejerKernel H x : ℂ) =
      ∑ h ∈ Finset.Icc (-((H - 1 : ℕ) : ℤ)) ((H - 1 : ℕ) : ℤ),
        ((1 - (h.natAbs : ℝ) / H : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
  have hH_ne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : ℂ := ∑ n ∈ Finset.range H, CircleMethod.stdExp ((n : ℝ) * x)
  have hconj : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    rw [← Complex.normSq_eq_norm_sq S, ← Complex.mul_conj S]; rfl
  have hprod : S * star S = ∑ p ∈ Finset.range H ×ˢ Finset.range H,
      CircleMethod.stdExp ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * x) := by
    rw [show star S = ∑ n ∈ Finset.range H, CircleMethod.stdExp (-((n : ℝ) * x)) by
      simp only [S, star_sum, CircleMethod.star_stdExp], Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range H ×ˢ Finset.range H)
    (t := Finset.Icc (-((H - 1 : ℕ) : ℤ)) ((H - 1 : ℕ) : ℤ))
    (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2)
    (fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Icc]; omega)
    (fun p : ℕ × ℕ ↦ CircleMethod.stdExp ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * x))
  have hnormSq : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-((H - 1 : ℕ) : ℤ)) ((H - 1 : ℕ) : ℤ),
        (((H - h.natAbs : ℕ) : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
    rw [hconj, hprod, ← hfib]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [Finset.mem_Icc] at hh
    calc ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.1 : ℤ) - p.2 = h),
            CircleMethod.stdExp ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * x)
        = ∑ _p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.1 : ℤ) - p.2 = h),
            CircleMethod.stdExp ((h : ℝ) * x) :=
          Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      _ = (((H - h.natAbs : ℕ) : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_range_prod_filter_sub_eq (by omega)]; simp
  rw [fejerKernel_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, hnormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_Icc] at hh; rw [← mul_assoc]; congr 1
  push_cast [Nat.cast_sub (show h.natAbs ≤ H by omega)]; field_simp

private lemma norm_stdExp_sub_one_eq_two_mul_abs_sin (t : ℝ) :
    ‖CircleMethod.stdExp t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hexp : CircleMethod.stdExp t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    rw [CircleMethod.stdExp_def]; push_cast; ring_nf
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * t) / 2 = Real.pi * t by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos two_pos]

private lemma fejerKernel_ge_of_distInt_le {H : ℕ} (hH : 1 ≤ H) {x : ℝ}
    (hx : Real.distInt x ≤ 1 / (4 * (H : ℝ))) :
    4 * (H : ℝ) / Real.pi ^ 2 ≤ fejerKernel H x := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hpi_ge : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  by_cases h0 : Real.distInt x = 0
  · obtain ⟨m, rfl⟩ := Real.distInt_eq_zero_iff.mp h0
    have hsum : ∑ n ∈ Finset.range H, CircleMethod.stdExp ((n : ℝ) * (m : ℤ)) = H := by
      have hterm : ∀ n ∈ Finset.range H, CircleMethod.stdExp ((n : ℝ) * (m : ℤ)) = 1 := fun n _ ↦ by
        rw [show (n : ℝ) * (m : ℝ) = (((n : ℤ) * m : ℤ) : ℝ) by push_cast; ring,
          CircleMethod.stdExp_intCast]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [fejerKernel_def, hsum, Complex.norm_natCast]
    rw [show (1 / (H : ℝ)) * (H : ℝ) ^ 2 = H by field_simp, div_le_iff₀ (by positivity)]
    nlinarith
  · have hpos : 0 < Real.distInt x := lt_of_le_of_ne (Real.distInt_nonneg x) (Ne.symm h0)
    set δ : ℝ := x - round x
    have hδ_abs : |δ| = Real.distInt x := (Real.distInt_def x).symm
    have hδ_pos : 0 < |δ| := hδ_abs.symm ▸ hpos
    have hδ_ub : |δ| ≤ 1 / (4 * (H : ℝ)) := hδ_abs.symm ▸ hx
    have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one δ
    have hne1 : CircleMethod.stdExp δ ≠ 1 := fun heq ↦ by
      have hround : round δ = 0 := by
        rw [show δ = x - round x from rfl, round_sub_intCast, sub_self]
      rw [heq, sub_self, norm_zero, Real.distInt_def, hround, Int.cast_zero, sub_zero] at h4
      linarith
    have hsum_δ : ∑ n ∈ Finset.range H, CircleMethod.stdExp ((n : ℝ) * x) =
        (CircleMethod.stdExp ((H : ℝ) * δ) - 1) / (CircleMethod.stdExp δ - 1) := by
      have hx_eq : ∀ n ∈ Finset.range H,
          CircleMethod.stdExp ((n : ℝ) * x) = CircleMethod.stdExp δ ^ n := fun n _ ↦ by
        rw [show (n : ℝ) * x = (n : ℝ) * δ + (((n : ℤ) * round x : ℤ) : ℝ) by
          dsimp [δ]; push_cast; ring, CircleMethod.stdExp_add_intCast,
          CircleMethod.stdExp_nat_mul]
      rw [Finset.sum_congr rfl hx_eq, geom_sum_eq hne1, ← CircleMethod.stdExp_nat_mul]
    have hnum : 4 * (H : ℝ) * |δ| ≤ ‖CircleMethod.stdExp ((H : ℝ) * δ) - 1‖ := by
      rw [norm_stdExp_sub_one_eq_two_mul_abs_sin]
      have harg_le : |Real.pi * ((H : ℝ) * δ)| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hH_pos]
        calc Real.pi * ((H : ℝ) * |δ|)
            ≤ Real.pi * ((H : ℝ) * (1 / (4 * (H : ℝ)))) := by gcongr
          _ = Real.pi / 4 := by field_simp
          _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hj := Real.mul_abs_le_abs_sin harg_le
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hH_pos] at hj
      have h2 : 2 * (H : ℝ) * |δ| ≤ |Real.sin (Real.pi * ((H : ℝ) * δ))| := by
        calc 2 * (H : ℝ) * |δ|
            = 2 / Real.pi * (Real.pi * ((H : ℝ) * |δ|)) := by field_simp [Real.pi_ne_zero]
          _ ≤ |Real.sin (Real.pi * ((H : ℝ) * δ))| := hj
      linarith
    have hden_ub : ‖CircleMethod.stdExp δ - 1‖ ≤ 2 * Real.pi * |δ| := by
      rw [norm_stdExp_sub_one_eq_two_mul_abs_sin]
      calc 2 * |Real.sin (Real.pi * δ)| ≤ 2 * |Real.pi * δ| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
        _ = 2 * Real.pi * |δ| := by rw [abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
    have hden_pos : 0 < ‖CircleMethod.stdExp δ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    have hquot : 2 * (H : ℝ) / Real.pi ≤
        ‖∑ n ∈ Finset.range H, CircleMethod.stdExp ((n : ℝ) * x)‖ := by
      rw [hsum_δ, norm_div]
      calc 2 * (H : ℝ) / Real.pi = (4 * (H : ℝ) * |δ|) / (2 * Real.pi * |δ|) := by
            field_simp [Real.pi_ne_zero, hδ_pos.ne']; norm_num
        _ ≤ ‖CircleMethod.stdExp ((H : ℝ) * δ) - 1‖ / ‖CircleMethod.stdExp δ - 1‖ :=
            div_le_div₀ (by positivity) hnum hden_pos hden_ub
    have hsq := pow_le_pow_left₀ (by positivity) hquot 2
    rw [fejerKernel_def]
    calc 4 * (H : ℝ) / Real.pi ^ 2 = (1 / (H : ℝ)) * (2 * (H : ℝ) / Real.pi) ^ 2 := by
          field_simp; norm_num
      _ ≤ (1 / (H : ℝ)) * ‖∑ n ∈ Finset.range H, CircleMethod.stdExp ((n : ℝ) * x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Degree parameter $H_M \le M / 2$ of the explicit Fejér majorant `fejerMajorant`. -/
@[expose] noncomputable def fejerDeg (M : ℝ) : ℕ :=
  if M < 8 then 0 else 2 ^ (Nat.clog 2 ⌈M⌉₊ - 2) - 1

/-- Definitional equality for `fejerDeg`. -/
theorem fejerDeg_def (M : ℝ) :
    fejerDeg M = if M < 8 then 0 else 2 ^ (Nat.clog 2 ⌈M⌉₊ - 2) - 1 := rfl

/-- Real Fourier coefficients $c_h$ of the explicit Fejér majorant `fejerMajorant`. -/
noncomputable def fejerCoeff (M : ℝ) (h : ℤ) : ℝ :=
  if M < 8 then
    if h = 0 then 8 else 0
  else
    (if h = 0 then 2 else 0) +
      (Real.pi ^ 2 / 2) *
        ∑ j ∈ Finset.Icc 2 (Nat.clog 2 ⌈M⌉₊),
          if h.natAbs < 2 ^ (j - 2) then
            1 - (h.natAbs : ℝ) / ((2 ^ (j - 2) : ℕ) : ℝ)
          else 0

/-- Explicit finite Fejér trigonometric polynomial majorant $G_M(x)$ for $\min(M, (2\|x\|)^{-1})$.
-/
noncomputable def fejerMajorant (M x : ℝ) : ℝ :=
  if M < 8 then 8
  else
    2 + (Real.pi ^ 2 / 2) *
      ∑ j ∈ Finset.Icc 2 (Nat.clog 2 ⌈M⌉₊), fejerKernel (2 ^ (j - 2)) x

private lemma three_le_clog_ceil {M : ℝ} (hM : 8 ≤ M) : 3 ≤ Nat.clog 2 ⌈M⌉₊ := by
  have hceil : 8 ≤ ⌈M⌉₊ := by exact_mod_cast hM.trans (Nat.le_ceil M)
  by_contra! hlt
  have hpow := (Nat.le_pow_clog (by norm_num) ⌈M⌉₊).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : Nat.clog 2 ⌈M⌉₊ ≤ 2))
  omega

private lemma two_pow_clog_pred_lt {M : ℝ} (hM : 8 ≤ M) :
    (2 : ℝ) ^ (Nat.clog 2 ⌈M⌉₊ - 1) < M := by
  set J : ℕ := Nat.clog 2 ⌈M⌉₊
  have hJ : 3 ≤ J := three_le_clog_ceil hM
  have hceil_lt : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnot : ¬ (⌈M⌉₊ ≤ 2 ^ (J - 1)) := fun hle ↦ by
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle; omega
  have hpow_real : ((2 ^ (J - 1) : ℕ) : ℝ) + 1 ≤ (⌈M⌉₊ : ℝ) := by
    exact_mod_cast (by omega : 2 ^ (J - 1) + 1 ≤ ⌈M⌉₊)
  push_cast at hpow_real; linarith

/-- The degree `fejerDeg M` of the Fejér majorant satisfies `fejerDeg M ≤ M / 2` for $M \ge 1$.
-/
theorem fejerDeg_le_half {M : ℝ} (hM : 1 ≤ M) : (fejerDeg M : ℝ) ≤ M / 2 := by
  by_cases hlt : M < 8
  · rw [fejerDeg_def, ite_eq_left hlt, Nat.cast_zero]; linarith
  · have hM8 : 8 ≤ M := not_lt.mp hlt
    rw [fejerDeg_def, ite_eq_right hlt]
    have hJ : 3 ≤ Nat.clog 2 ⌈M⌉₊ := three_le_clog_ceil hM8
    have hpow := two_pow_clog_pred_lt hM8
    have h2 : 2 * ((2 : ℝ) ^ (Nat.clog 2 ⌈M⌉₊ - 2)) = (2 : ℝ) ^ (Nat.clog 2 ⌈M⌉₊ - 1) := by
      exact_mod_cast (show 2 * 2 ^ (Nat.clog 2 ⌈M⌉₊ - 2) = 2 ^ (Nat.clog 2 ⌈M⌉₊ - 1) by
        rw [← pow_succ']; congr 1; omega)
    have hle : ((2 ^ (Nat.clog 2 ⌈M⌉₊ - 2) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈M⌉₊ - 2) := by
      exact_mod_cast Nat.sub_le _ 1
    linarith

/-- Symmetry $c_{-h} = c_h$ of the Fejér majorant coefficients. -/
theorem fejerCoeff_neg (M : ℝ) (h : ℤ) : fejerCoeff M (-h) = fejerCoeff M h := by
  simp [fejerCoeff, Int.natAbs_neg]

/-- Nonnegativity of the Fejér majorant coefficients. -/
theorem fejerCoeff_nonneg (M : ℝ) (h : ℤ) : 0 ≤ fejerCoeff M h := by
  by_cases hlt : M < 8
  · simp only [fejerCoeff, hlt, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [fejerCoeff, hlt, ↓reduceIte]
    refine add_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by positivity) ?_)
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hlt2
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hlt2.le))
    · exact le_rfl

/-- Upper bound `fejerCoeff M h ≤ 12 * Real.log (2 * M)` for $M \ge 1$. -/
theorem fejerCoeff_le {M : ℝ} (hM : 1 ≤ M) (h : ℤ) :
    fejerCoeff M h ≤ 12 * Real.log (2 * M) := by
  have hlog2 := Real.log_two_gt_d9
  have hlog2M : Real.log 2 ≤ Real.log (2 * M) := Real.log_le_log two_pos (by linarith)
  by_cases hlt : M < 8
  · simp only [fejerCoeff, hlt, ↓reduceIte]; split_ifs <;> linarith
  · have hM8 : 8 ≤ M := not_lt.mp hlt
    simp only [fejerCoeff, hlt, ↓reduceIte]
    have hpow := two_pow_clog_pred_lt hM8
    have hlog_pow : ((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log M := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow.le
    have hsum_le :
        ∑ j ∈ Finset.Icc 2 (Nat.clog 2 ⌈M⌉₊),
          (if h.natAbs < 2 ^ (j - 2) then
            1 - (h.natAbs : ℝ) / ((2 ^ (j - 2) : ℕ) : ℝ)
          else 0) ≤ ((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ) := by
      calc ∑ j ∈ Finset.Icc 2 (Nat.clog 2 ⌈M⌉₊), _
          ≤ ∑ _j ∈ Finset.Icc 2 (Nat.clog 2 ⌈M⌉₊), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · linarith [show (0 : ℝ) ≤ (h.natAbs : ℝ) / ((2 ^ (j - 2) : ℕ) : ℝ) by positivity]
            · norm_num
        _ = ((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ) := by
            have hJ := three_le_clog_ceil hM8
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
              show Nat.clog 2 ⌈M⌉₊ + 1 - 2 = Nat.clog 2 ⌈M⌉₊ - 1 by omega]
    have hpi_sq : Real.pi ^ 2 / 2 < 8 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hterm1 : (if h = 0 then (2 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
    have hterm2 :
        (Real.pi ^ 2 / 2) * ((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ) ≤ 12 * Real.log M := by
      calc (Real.pi ^ 2 / 2) * ((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ)
          ≤ 8 * ((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hpi_sq.le (Nat.cast_nonneg _)
        _ ≤ (12 * Real.log 2) * ((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ) := by nlinarith
        _ = 12 * (((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ) * Real.log 2) := by ring
        _ ≤ 12 * Real.log M := by nlinarith
    have hlog_mul : Real.log (2 * M) = Real.log 2 + Real.log M :=
      Real.log_mul two_ne_zero (by linarith)
    have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
    calc (if h = 0 then (2 : ℝ) else 0) + (Real.pi ^ 2 / 2) * _
        ≤ 2 + (Real.pi ^ 2 / 2) * ((Nat.clog 2 ⌈M⌉₊ - 1 : ℕ) : ℝ) := by gcongr
      _ ≤ 2 + 12 * Real.log M := by linarith
      _ ≤ 12 * Real.log (2 * M) := by linarith

/-- Explicit trigonometric polynomial expansion of `fejerMajorant`. -/
theorem fejerMajorant_eq_sum (M x : ℝ) :
    (fejerMajorant M x : ℂ) =
      ∑ h ∈ Finset.Icc (-(fejerDeg M : ℤ)) (fejerDeg M),
        (fejerCoeff M h : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
  by_cases hlt : M < 8
  · simp [fejerMajorant, fejerDeg, fejerCoeff, hlt]
  · have hM8 : 8 ≤ M := not_lt.mp hlt
    set J : ℕ := Nat.clog 2 ⌈M⌉₊
    have hJ : 3 ≤ J := three_le_clog_ceil hM8
    set D : ℕ := fejerDeg M
    have hD_eq : D = 2 ^ (J - 2) - 1 := by simp [D, fejerDeg, hlt, J]
    have htwo :
        (2 : ℂ) = ∑ h ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
          ((if h = 0 then (2 : ℝ) else 0 : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro h _ hh0; simp [hh0]
      · intro h0'; exact absurd (by rw [Finset.mem_Icc]; omega) h0'
    have hker_j : ∀ j ∈ Finset.Icc 2 J,
        (fejerKernel (2 ^ (j - 2)) x : ℂ) =
          ∑ h ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            ((if h.natAbs < 2 ^ (j - 2) then
                1 - (h.natAbs : ℝ) / ((2 ^ (j - 2) : ℕ) : ℝ)
              else 0 : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      set H : ℕ := 2 ^ (j - 2)
      have hH_pos : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
      have hH_le_D : H - 1 ≤ D := hD_eq ▸
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1
      have hsub : Finset.Icc (-((H - 1 : ℕ) : ℤ)) ((H - 1 : ℕ) : ℤ) ⊆
          Finset.Icc (-(D : ℤ)) (D : ℤ) := Finset.Icc_subset_Icc (by omega) (by omega)
      rw [fejerKernel_eq_sum hH_pos x, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun h hh ↦ ?_
        rw [Finset.mem_Icc] at hh; simp [show h.natAbs < H by omega]
      · intro h _ hh_nmem
        rw [Finset.mem_Icc] at hh_nmem; simp [show ¬ h.natAbs < H by omega]
    have hsum_swap :
        ∑ j ∈ Finset.Icc 2 J, (fejerKernel (2 ^ (j - 2)) x : ℂ) =
          ∑ h ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            ((∑ j ∈ Finset.Icc 2 J,
                if h.natAbs < 2 ^ (j - 2) then
                  1 - (h.natAbs : ℝ) / ((2 ^ (j - 2) : ℕ) : ℝ)
                else 0 : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
      rw [Finset.sum_congr rfl hker_j, Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [show (fejerMajorant M x : ℂ) =
        2 + ((Real.pi ^ 2 / 2 : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 2 J, (fejerKernel (2 ^ (j - 2)) x : ℂ)
      by simp [fejerMajorant, hlt, J], htwo, hsum_swap, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by simp [fejerCoeff, hlt, J, add_mul, mul_assoc]

/-- Nonnegativity of `fejerMajorant M x` for all real $M$ and $x$. -/
theorem fejerMajorant_nonneg (M x : ℝ) : 0 ≤ fejerMajorant M x := by
  dsimp only [fejerMajorant]
  split_ifs
  · norm_num
  · exact add_nonneg (by norm_num) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ fejerKernel_nonneg _ _))

private lemma sum_Icc_two_pow_pred_eq (k : ℕ) (hk : 2 ≤ k) :
    2 + ∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with h2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1; norm_num
    · have hins : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.add_sub_cancel]
      linarith [ih (by omega), show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]

/-- Pointwise majorization: `fejerMajorant M x` dominates $\min(M, (2\|x\|)^{-1})$ for all
$M, x \in \mathbb{R}$. -/
theorem min_inv_two_distInt_le_fejerMajorant (M x : ℝ) :
    (if Real.distInt x = 0 then M else min M (1 / (2 * Real.distInt x))) ≤ fejerMajorant M x := by
  by_cases hlt : M < 8
  · simp only [fejerMajorant, hlt, ↓reduceIte]
    split_ifs
    · linarith
    · exact (min_le_left _ _).trans hlt.le
  · have hM8 : 8 ≤ M := not_lt.mp hlt
    set J : ℕ := Nat.clog 2 ⌈M⌉₊
    have hJ : 3 ≤ J := three_le_clog_ceil hM8
    set δ : ℝ := Real.distInt x
    have hmaj_dyadic :
        2 + ∑ j ∈ Finset.Icc 2 J, (if δ ≤ 1 / (2 : ℝ) ^ j then (2 : ℝ) ^ (j - 1) else 0) ≤
          fejerMajorant M x := by
      simp only [fejerMajorant, hlt, ↓reduceIte]
      refine add_le_add_right ?_ 2
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      split_ifs with hδj
      · have hH_pos : 1 ≤ 2 ^ (j - 2) := Nat.one_le_pow _ _ (by norm_num)
        have h4H : 4 * ((2 ^ (j - 2) : ℕ) : ℝ) = (2 : ℝ) ^ j := by
          push_cast; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]; congr 1; omega
        have hker := fejerKernel_ge_of_distInt_le hH_pos (h4H ▸ hδj)
        calc (2 : ℝ) ^ (j - 1) = 2 * (2 : ℝ) ^ (j - 2) := by
              rw [← pow_succ']; congr 1; omega
          _ = (Real.pi ^ 2 / 2) * (4 * ((2 ^ (j - 2) : ℕ) : ℝ) / Real.pi ^ 2) := by
              push_cast; field_simp [Real.pi_ne_zero]; norm_num
          _ ≤ (Real.pi ^ 2 / 2) * fejerKernel (2 ^ (j - 2)) x :=
              mul_le_mul_of_nonneg_left hker (by positivity)
      · exact mul_nonneg (by positivity) (fejerKernel_nonneg _ _)
    refine le_trans ?_ hmaj_dyadic
    by_cases h14 : 1 / 4 < δ
    · have hδ_pos : 0 < δ := by linarith
      rw [ite_eq_right hδ_pos.ne']
      have hterm_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 J,
          (if δ ≤ 1 / (2 : ℝ) ^ j then (2 : ℝ) ^ (j - 1) else 0) :=
        Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
      exact (min_le_right _ _).trans (by
        have : 1 / (2 * δ) < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
        linarith)
    · have hδ_14 : δ ≤ 1 / 4 := not_lt.mp h14
      by_cases hJ_le : δ ≤ 1 / (2 : ℝ) ^ J
      · have hall : ∀ j ∈ Finset.Icc 2 J, δ ≤ 1 / (2 : ℝ) ^ j := fun j hj ↦
          hJ_le.trans (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hj).2))
        have hsum_eq :
            2 + ∑ j ∈ Finset.Icc 2 J, (if δ ≤ 1 / (2 : ℝ) ^ j then (2 : ℝ) ^ (j - 1) else 0) =
              (2 : ℝ) ^ J := by
          rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left (hall j hj)]
          exact sum_Icc_two_pow_pred_eq J (by omega)
        have hM_le_2J : M ≤ (2 : ℝ) ^ J := by
          calc M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
            _ ≤ ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog (by norm_num) ⌈M⌉₊
            _ = (2 : ℝ) ^ J := by push_cast; rfl
        rw [hsum_eq]
        split_ifs
        · exact hM_le_2J
        · exact (min_le_left _ _).trans hM_le_2J
      · have h2J_lt : 1 / (2 : ℝ) ^ J < δ := not_le.mp hJ_le
        have hδ_pos : 0 < δ := lt_trans (by positivity) h2J_lt
        rw [ite_eq_right hδ_pos.ne']
        set S : Finset ℕ := (Finset.Icc 2 (J - 1)).filter (fun j ↦ δ ≤ 1 / (2 : ℝ) ^ j)
        have h2_mem : 2 ∈ S := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨le_rfl, by omega⟩, by norm_num; exact hδ_14⟩
        set k : ℕ := S.max' ⟨2, h2_mem⟩
        have hk_mem := Finset.mem_filter.mp (S.max'_mem ⟨2, h2_mem⟩)
        have hk_Icc := Finset.mem_Icc.mp hk_mem.1
        have hk1_lt : 1 / (2 : ℝ) ^ (k + 1) < δ := by
          by_cases hkJ : k + 1 = J
          · exact hkJ ▸ h2J_lt
          · by_contra! hle
            exact Nat.not_succ_le_self k (S.le_max' (k + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩))
        have hsum_lb : (2 : ℝ) ^ k ≤
            2 + ∑ j ∈ Finset.Icc 2 J,
              (if δ ≤ 1 / (2 : ℝ) ^ j then (2 : ℝ) ^ (j - 1) else 0) := by
          have hk_sum : 2 + ∑ j ∈ Finset.Icc 2 k,
              (if δ ≤ 1 / (2 : ℝ) ^ j then (2 : ℝ) ^ (j - 1) else 0) = (2 : ℝ) ^ k := by
            have hall_k : ∀ j ∈ Finset.Icc 2 k, δ ≤ 1 / (2 : ℝ) ^ j := fun j hj ↦
              hk_mem.2.trans (one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hj).2))
            rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left (hall_k j hj)]
            exact sum_Icc_two_pow_pred_eq k hk_Icc.1
          rw [← hk_sum]
          exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ ↦ by split_ifs <;> positivity) 2
        have hdiv : 1 / (2 * δ) ≤ (2 : ℝ) ^ k := (div_le_iff₀ (by positivity)).mpr <| by
          calc (1 : ℝ) = 2 * (1 / (2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ k := by
                rw [pow_succ']; field_simp
            _ ≤ 2 * δ * (2 : ℝ) ^ k := by gcongr
            _ = (2 : ℝ) ^ k * (2 * δ) := by ring
        exact (min_le_right _ _).trans (hdiv.trans hsum_lb)

/-- Existential formulation of the finite Fejér majorant lemma: for $M \ge 1$, there exists a
trigonometric polynomial $G_M(x) = \sum_{|h| \le H_M} c_h e(hx)$ with $H_M \le M / 2$, real
symmetric coefficients $0 \le c_h \le 12 \log(2M)$, and $\min(M, (2\|x\|)^{-1}) \le G_M(x)$. -/
theorem exists_trigPoly_majorant {M : ℝ} (hM : 1 ≤ M) :
    ∃ (H : ℕ) (c : ℤ → ℝ) (G : ℝ → ℝ),
      (H : ℝ) ≤ M / 2 ∧
      (∀ h, c (-h) = c h) ∧
      (∀ h, 0 ≤ c h ∧ c h ≤ 12 * Real.log (2 * M)) ∧
      (∀ x, (G x : ℂ) = ∑ h ∈ Finset.Icc (-(H : ℤ)) H,
        (c h : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)) ∧
      (∀ x, 0 ≤ G x) ∧
      (∀ x, (if Real.distInt x = 0 then M else min M (1 / (2 * Real.distInt x))) ≤ G x) :=
  ⟨fejerDeg M, fejerCoeff M, fejerMajorant M, fejerDeg_le_half hM, fejerCoeff_neg M,
    fun h ↦ ⟨fejerCoeff_nonneg M h, fejerCoeff_le hM h⟩,
    fejerMajorant_eq_sum M, fejerMajorant_nonneg M, min_inv_two_distInt_le_fejerMajorant M⟩

/-! ### Dirichlet's rational approximation lemma -/

/-- Dirichlet's approximation theorem: for $\alpha \in \mathbb{R}$ and $H \ge 1$, there exist
coprime integers $b \in \mathbb{Z}$ and $r \in \mathbb{N}$ with $1 \le r \le H$ and
$|r \alpha - b| \le 1 / H$. -/
theorem exists_coprime_rat_approx (α : ℝ) {H : ℝ} (hH : 1 ≤ H) :
    ∃ (b : ℤ) (r : ℕ), IsCoprime b (r : ℤ) ∧ 1 ≤ r ∧ (r : ℝ) ≤ H ∧
      |(r : ℝ) * α - (b : ℝ)| ≤ 1 / H := by
  set N : ℕ := ⌊H⌋₊
  obtain ⟨q, hq_den, hq_approx, -⟩ :=
    Rat.exists_rat_den_le_and_abs_sub_le_and_lt_one_div_den_sq (Nat.floor_pos.mpr hH) α
  refine ⟨q.num, q.den,
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q.den ▸ q.reduced), q.pos,
    (Nat.cast_le.mpr hq_den).trans (Nat.floor_le (by linarith)), ?_⟩
  have hq_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  have hq_cast : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [show (q.den : ℝ) * α - (q.num : ℝ) = (q.den : ℝ) * (α - (q : ℝ)) by
    rw [hq_cast]; field_simp, abs_mul, abs_of_pos hq_pos]
  calc (q.den : ℝ) * |α - (q : ℝ)|
      ≤ (q.den : ℝ) * (1 / ((q.den : ℝ) * ((N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hq_approx hq_pos.le
    _ = 1 / ((N : ℝ) + 1) := by field_simp
    _ ≤ 1 / H := one_div_le_one_div_of_le (by linarith) (Nat.lt_floor_add_one H).le

/-! ### Dyadic prime-counting lower bound -/

/-- Dyadic prime-counting lower bound: there exist absolute constants $c > 0$ and $y_0 \ge 2$
such that $\pi(2y) - \pi(y) \ge c y / \log y$ for all $y \ge y_0$. -/
theorem exists_primeCounting_two_mul_sub_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ y₀ : ℝ, 2 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      c * y / Real.log y ≤ (Nat.primeCounting ⌊2 * y⌋₊ : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  obtain ⟨X₀, hX₀, hbound⟩ := Nat.isShortIntervalPrimeAsymptotic_one (1 / 2) (by norm_num)
  refine ⟨1 / 2, by norm_num, X₀, hX₀, fun y hy ↦ ?_⟩
  have hb := (abs_le.mp (hbound y hy y (Real.rpow_one y).le le_rfl)).1
  rw [Nat.cast_card_primes_Ioc_floor_eq_primeCounting_sub y (by linarith), ← two_mul] at hb
  linarith [show 1 / 2 * (y / Real.log y) = 1 / 2 * y / Real.log y by ring]

/-- Interval-card form of the dyadic prime-counting lower bound on `(⌊y⌋₊, ⌊2y⌋₊]`. -/
theorem exists_card_primes_Ioc_two_mul_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ y₀ : ℝ, 2 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      c * y / Real.log y ≤ (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) := by
  obtain ⟨c, hc, y₀, hy₀, hbound⟩ := exists_primeCounting_two_mul_sub_ge
  refine ⟨c, hc, y₀, hy₀, fun y hy ↦ ?_⟩
  have heq := Nat.cast_card_primes_Ioc_floor_eq_primeCounting_sub y (by linarith [hy₀.trans hy])
  rw [← two_mul] at heq; exact heq ▸ hbound y hy

/-! ### Quadratic product Gauss sum -/

private lemma legendreSym_crtCrossMap_left {p p' : ℕ} [Fact p.Prime] (v : ZMod p) (w : ZMod p') :
    legendreSym p ((ZMod.crtCrossMap p p' (v, w)).val : ℤ) =
      legendreSym p (p' : ℤ) * legendreSym p (v.val : ℤ) := by
  have hmod : (ZMod.crtCrossMap p p' (v, w)).val % p = (p' * v.val) % p := by
    rw [ZMod.crtCrossMap_def, ZMod.val_natCast, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left]
  have hcast : (((ZMod.crtCrossMap p p' (v, w)).val : ℤ) : ZMod p) =
      (((p' : ℤ) * (v.val : ℤ) : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod, hmod, ZMod.natCast_mod, Nat.cast_mul]; push_cast; rfl
  rw [legendreSym, legendreSym, legendreSym, hcast, Int.cast_mul, map_mul]

private lemma legendreSym_crtCrossMap_right {p p' : ℕ} [Fact p'.Prime] (v : ZMod p)
    (w : ZMod p') :
    legendreSym p' ((ZMod.crtCrossMap p p' (v, w)).val : ℤ) =
      legendreSym p' (p : ℤ) * legendreSym p' (w.val : ℤ) := by
  have hmod : (ZMod.crtCrossMap p p' (v, w)).val % p' = (p * w.val) % p' := by
    rw [ZMod.crtCrossMap_def, ZMod.val_natCast, Nat.mod_mul_left_mod, Nat.mul_add_mod_self_left]
  have hcast : (((ZMod.crtCrossMap p p' (v, w)).val : ℤ) : ZMod p') =
      (((p : ℤ) * (w.val : ℤ) : ℤ) : ZMod p') := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod, hmod, ZMod.natCast_mod, Nat.cast_mul]; push_cast; rfl
  rw [legendreSym, legendreSym, legendreSym, hcast, Int.cast_mul, map_mul]

private lemma stdExp_crtCrossMap_div_mul {p p' : ℕ} [NeZero p] [NeZero p'] (t : ℤ)
    (v : ZMod p) (w : ZMod p') :
    CircleMethod.stdExp
        ((t : ℝ) * ((ZMod.crtCrossMap p p' (v, w)).val : ℝ) / ((p * p' : ℕ) : ℝ)) =
      ZMod.stdAddChar ((t : ZMod p) * v) * ZMod.stdAddChar ((t : ZMod p') * w) := by
  set u := ZMod.crtCrossMap p p' (v, w)
  have hmod : u.val % (p * p') = (p' * v.val + p * w.val) % (p * p') := by
    rw [show u = ZMod.crtCrossMap p p' (v, w) from rfl, ZMod.crtCrossMap_def, ZMod.val_natCast,
      Nat.mod_mod]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (u.val : ℤ) = (p' * v.val + p * w.val : ℕ) - q * (p * p' : ℕ) := by
    refine ⟨((p' * v.val + p * w.val) / (p * p') : ℕ), ?_⟩
    have hdiv := Nat.div_add_mod (p' * v.val + p * w.val) (p * p')
    rw [← hmod, Nat.mod_eq_of_lt u.val_lt] at hdiv; zify [hdiv]; linarith
  have hqR : (u.val : ℝ) = (p' : ℝ) * v.val + (p : ℝ) * w.val - q * ((p : ℝ) * p') := by
    exact_mod_cast hq
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp'_ne : (p' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p')
  rw [show (t : ℝ) * (u.val : ℝ) / ((p * p' : ℕ) : ℝ) =
      ((t * (v.val : ℤ) : ℤ) : ℝ) / p + ((t * (w.val : ℤ) : ℤ) : ℝ) / p' -
        ((t * q : ℤ) : ℝ) by rw [hqR]; push_cast; field_simp,
    CircleMethod.stdExp_sub_intCast, CircleMethod.stdExp_add,
    CircleMethod.stdExp_div_eq_stdAddChar, CircleMethod.stdExp_div_eq_stdAddChar]
  congr 2 <;> simp

private lemma gaussSum_legendre_prod_factorization {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    [NeZero p] [NeZero p'] [NeZero (p * p')] (hpp' : p ≠ p') (t : ℤ) :
    ∑ u : ZMod (p * p'),
        ((legendreSym p u.val * legendreSym p' u.val : ℤ) : ℂ) *
          CircleMethod.stdExp ((t : ℝ) * u.val / (p * p' : ℝ)) =
      (legendreSym p p' : ℂ) * (legendreSym p' p : ℂ) *
        (∑ v : ZMod p, (legendreSym p v.val : ℂ) * ZMod.stdAddChar ((t : ZMod p) * v)) *
        (∑ w : ZMod p', (legendreSym p' w.val : ℂ) * ZMod.stdAddChar ((t : ZMod p') * w)) := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  rw [← (ZMod.bijective_crtCrossMap ((Nat.coprime_primes hp hp').mpr hpp')).sum_comp]
  have hterm (pair : ZMod p × ZMod p') :
      ((legendreSym p (ZMod.crtCrossMap p p' pair).val *
          legendreSym p' (ZMod.crtCrossMap p p' pair).val : ℤ) : ℂ) *
          CircleMethod.stdExp
            ((t : ℝ) * (ZMod.crtCrossMap p p' pair).val / (p * p' : ℝ)) =
        (legendreSym p p' : ℂ) * (legendreSym p' p : ℂ) *
          (((legendreSym p pair.1.val : ℂ) * ZMod.stdAddChar ((t : ZMod p) * pair.1)) *
            ((legendreSym p' pair.2.val : ℂ) * ZMod.stdAddChar ((t : ZMod p') * pair.2))) := by
    rw [legendreSym_crtCrossMap_left pair.1 pair.2, legendreSym_crtCrossMap_right pair.1 pair.2,
      ← Nat.cast_mul p p', stdExp_crtCrossMap_div_mul t pair.1 pair.2]
    push_cast; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  ring

private lemma sum_legendreSym_mul_stdAddChar_prime_eq_zero_of_dvd {p : ℕ} [Fact p.Prime]
    [NeZero p] (hp2 : p ≠ 2) {t : ℤ} (hpt : (p : ℤ) ∣ t) :
    ∑ v : ZMod p, (legendreSym p v.val : ℂ) * ZMod.stdAddChar ((t : ZMod p) * v) = 0 := by
  have ht0 : (t : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mpr hpt
  have hterm : ∀ v : ZMod p,
      (legendreSym p v.val : ℂ) * ZMod.stdAddChar ((t : ZMod p) * v) =
        ((quadraticChar (ZMod p) v : ℤ) : ℂ) := fun v ↦ by
    rw [ht0, zero_mul, AddChar.map_zero_eq_one, mul_one, legendreSym, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hne1 : quadraticChar (ZMod p) ≠ 1 := by
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    intro h1; rw [h1, MulChar.one_apply u.isUnit] at hu; norm_num at hu
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, ← Int.cast_sum (R := ℂ),
    MulChar.sum_eq_zero_of_ne_one hne1, Int.cast_zero]

private lemma norm_sum_legendreSym_mul_stdAddChar_prime_le {p : ℕ} [Fact p.Prime] [NeZero p]
    (hp2 : p ≠ 2) (t : ℤ) :
    ‖∑ v : ZMod p, (legendreSym p v.val : ℂ) * ZMod.stdAddChar ((t : ZMod p) * v)‖ ≤
      Real.sqrt p := by
  by_cases hpt : (p : ℤ) ∣ t
  · rw [sum_legendreSym_mul_stdAddChar_prime_eq_zero_of_dvd hp2 hpt, norm_zero]
    exact Real.sqrt_nonneg _
  · have ha : (t : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp hpt
    rw [ZMod.sum_legendreSym_mul_stdAddChar_prime_eq hp2 ha, norm_mul, norm_mul, norm_pow,
      Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hleg : ‖(legendreSym p t : ℂ)‖ = 1 := by
      rcases legendreSym.eq_one_or_neg_one p ha with h | h <;> simp [h]
    rw [hleg, one_mul]

private lemma norm_legendreSym_prime_eq_one {p p' : ℕ} [Fact p.Prime] (hp' : p'.Prime)
    (hpp' : p ≠ p') : ‖(legendreSym p p' : ℂ)‖ = 1 := by
  have hne : ((p' : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ hpp' ((Nat.prime_dvd_prime_iff_eq Fact.out hp').mp
    (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd p' p).mp h0)))
  rcases legendreSym.eq_one_or_neg_one p hne with h | h <;> simp [h]

/-- Norm bound for the quadratic product Gauss sum $G_{pp'}(t)$ over `ZMod (p * p')`:
`‖G_{pp'}(t)‖ ≤ √(pp')` for every `t : ℤ`. -/
theorem norm_gaussSum_legendre_prod_le {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    (hodd : Odd p) (hodd' : Odd p') (hpp' : p ≠ p') (t : ℤ) :
    ‖∑ u : ZMod (p * p'),
        ((legendreSym p u.val * legendreSym p' u.val : ℤ) : ℂ) *
          CircleMethod.stdExp ((t : ℝ) * u.val / (p * p' : ℝ))‖ ≤ Real.sqrt (p * p' : ℕ) := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero p' := ⟨hp'.ne_zero⟩
  have : NeZero (p * p') := ⟨Nat.mul_ne_zero hp.ne_zero hp'.ne_zero⟩
  have hp2 : p ≠ 2 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hp'2 : p' ≠ 2 := by obtain ⟨k, rfl⟩ := hodd'; omega
  rw [gaussSum_legendre_prod_factorization hpp' t, norm_mul, norm_mul, norm_mul,
    norm_legendreSym_prime_eq_one hp' hpp', norm_legendreSym_prime_eq_one hp hpp'.symm,
    one_mul, one_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
  exact mul_le_mul (norm_sum_legendreSym_mul_stdAddChar_prime_le hp2 t)
    (norm_sum_legendreSym_mul_stdAddChar_prime_le hp'2 t) (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Vanishing criterion for the quadratic product Gauss sum $G_{pp'}(t)$ over `ZMod (p * p')`:
if `1 < Int.gcd t (p * p')`, then `G_{pp'}(t) = 0`. -/
theorem gaussSum_legendre_prod_eq_zero_of_gcd_gt_one {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    (hodd : Odd p) (hodd' : Odd p') (hpp' : p ≠ p') {t : ℤ}
    (hgcd : 1 < Int.gcd t (p * p')) :
    ∑ u : ZMod (p * p'),
        ((legendreSym p u.val * legendreSym p' u.val : ℤ) : ℂ) *
          CircleMethod.stdExp ((t : ℝ) * u.val / (p * p' : ℝ)) = 0 := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero p' := ⟨hp'.ne_zero⟩
  have : NeZero (p * p') := ⟨Nat.mul_ne_zero hp.ne_zero hp'.ne_zero⟩
  have hp2 : p ≠ 2 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hp'2 : p' ≠ 2 := by obtain ⟨k, rfl⟩ := hodd'; omega
  set g : ℕ := Int.gcd t (p * p')
  set q : ℕ := g.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqg : q ∣ g := Nat.minFac_dvd g
  have hqtZ : (q : ℤ) ∣ t := Int.natCast_dvd.mpr (hqg.trans (Nat.gcd_dvd_left _ _))
  rw [gaussSum_legendre_prod_factorization hpp' t]
  rcases hq.dvd_mul.mp (hqg.trans (Nat.gcd_dvd_right _ _)) with hqp | hqp'
  · have hqtP : (p : ℤ) ∣ t :=
      (congrArg (Nat.cast : ℕ → ℤ) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)) ▸ hqtZ
    rw [sum_legendreSym_mul_stdAddChar_prime_eq_zero_of_dvd hp2 hqtP, mul_zero, zero_mul]
  · have hqtP' : (p' : ℤ) ∣ t :=
      (congrArg (Nat.cast : ℕ → ℤ) ((Nat.prime_dvd_prime_iff_eq hq hp').mp hqp')) ▸ hqtZ
    rw [sum_legendreSym_mul_stdAddChar_prime_eq_zero_of_dvd hp'2 hqtP', mul_zero]

/-- Equivalence between `ZMod (p * p')` and `Finset.range (p * p')` forms of $G_{pp'}(t)$. -/
theorem gaussSum_zmod_eq_range {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] (t : ℤ) :
    ∑ u : ZMod (p * p'),
        ((legendreSym p u.val * legendreSym p' u.val : ℤ) : ℂ) *
          CircleMethod.stdExp ((t : ℝ) * u.val / (p * p' : ℝ)) =
      ∑ u ∈ Finset.range (p * p'),
        ((legendreSym p u * legendreSym p' u : ℤ) : ℂ) *
          CircleMethod.stdExp ((t : ℝ) * u / (p * p' : ℝ)) := by
  have : NeZero (p * p') := ⟨Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero
    (Fact.out : p'.Prime).ne_zero⟩
  refine Finset.sum_nbij' ZMod.val (Nat.cast : ℕ → ZMod (p * p'))
    (fun u _ ↦ Finset.mem_range.mpr u.val_lt)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ ZMod.natCast_zmod_val _)
    (fun k hk ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hk))
    (fun _ _ ↦ rfl)

/-- `Finset.range (p * p')` norm bound for the quadratic product Gauss sum $G_{pp'}(t)$. -/
theorem norm_gaussSum_range_legendre_prod_le {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    (hodd : Odd p) (hodd' : Odd p') (hpp' : p ≠ p') (t : ℤ) :
    ‖∑ u ∈ Finset.range (p * p'),
        ((legendreSym p u * legendreSym p' u : ℤ) : ℂ) *
          CircleMethod.stdExp ((t : ℝ) * u / (p * p' : ℝ))‖ ≤ Real.sqrt (p * p' : ℕ) :=
  (gaussSum_zmod_eq_range (p := p) (p' := p') t) ▸
    norm_gaussSum_legendre_prod_le hodd hodd' hpp' t

/-- `Finset.range (p * p')` vanishing criterion for the quadratic product Gauss sum $G_{pp'}(t)$.
-/
theorem gaussSum_range_legendre_prod_eq_zero_of_gcd_gt_one {p p' : ℕ}
    [Fact p.Prime] [Fact p'.Prime] (hodd : Odd p) (hodd' : Odd p') (hpp' : p ≠ p') {t : ℤ}
    (hgcd : 1 < Int.gcd t (p * p')) :
    ∑ u ∈ Finset.range (p * p'),
        ((legendreSym p u * legendreSym p' u : ℤ) : ℂ) *
          CircleMethod.stdExp ((t : ℝ) * u / (p * p' : ℝ)) = 0 :=
  (gaussSum_zmod_eq_range (p := p) (p' := p') t) ▸
    gaussSum_legendre_prod_eq_zero_of_gcd_gt_one hodd hodd' hpp' hgcd

/-! ### Non-principal Pólya--Vinogradov inequality for $\chi_{pp'}$ -/

/-- Canonical complex Dirichlet character $\chi_{pp'}$ modulo $pp'$ defined by lifting the
quadratic characters modulo $p$ and $p'$ to level $pp'$ and multiplying them. -/
noncomputable def chiQuadProd (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime] :
    DirichletCharacter ℂ (p * p') :=
  DirichletCharacter.changeLevel (dvd_mul_right p p')
      ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) *
    DirichletCharacter.changeLevel (dvd_mul_left p' p)
      ((quadraticChar (ZMod p')).ringHomComp (Int.castRingHom ℂ))

/-- Evaluation of `chiQuadProd p p'` on every integer residue `(n : ZMod (p * p'))`. -/
theorem chiQuadProd_apply_intCast {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] (n : ℤ) :
    chiQuadProd p p' (n : ZMod (p * p')) = ((legendreSym p n * legendreSym p' n : ℤ) : ℂ) := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  by_cases hcop : IsCoprime n ((p * p' : ℕ) : ℤ)
  · simp [chiQuadProd, MulChar.mul_apply,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop, legendreSym]
  · rw [(DirichletCharacter.apply_eq_zero_iff (chiQuadProd p p') n).mpr hcop]
    have hnot_cop : n.natAbs.gcd (p * p') ≠ 1 :=
      fun h1 ↦ hcop (Int.isCoprime_iff_nat_coprime.mpr h1)
    set q : ℕ := (n.natAbs.gcd (p * p')).minFac
    have hq : q.Prime := Nat.minFac_prime hnot_cop
    have hqg : q ∣ n.natAbs.gcd (p * p') := Nat.minFac_dvd _
    have hqn : (q : ℤ) ∣ n := Int.natCast_dvd.mpr (hqg.trans (Nat.gcd_dvd_left _ _))
    rcases hq.dvd_mul.mp (hqg.trans (Nat.gcd_dvd_right _ _)) with hqp | hqp'
    · have hpn : (p : ℤ) ∣ n :=
        (congrArg (Nat.cast : ℕ → ℤ) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)) ▸ hqn
      have hleg0 : legendreSym p n = 0 := by
        rw [legendreSym, (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hpn, quadraticChar_zero]
      simp [hleg0]
    · have hp'n : (p' : ℤ) ∣ n :=
        (congrArg (Nat.cast : ℕ → ℤ) ((Nat.prime_dvd_prime_iff_eq hq hp').mp hqp')) ▸ hqn
      have hleg0 : legendreSym p' n = 0 := by
        rw [legendreSym, (ZMod.intCast_zmod_eq_zero_iff_dvd n p').mpr hp'n, quadraticChar_zero]
      simp [hleg0]

/-- For distinct odd primes `p ≠ p'`, `chiQuadProd p p'` is non-principal. -/
theorem chiQuadProd_ne_one {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] (hodd : Odd p)
    (hpp' : p ≠ p') : chiQuadProd p p' ≠ 1 := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  have hp2 : p ≠ 2 := by obtain ⟨k, rfl⟩ := hodd; omega
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨k, hk_p, hk_p'⟩ := Nat.chineseRemainder ((Nat.coprime_primes hp hp').mpr hpp') u.1.val 1
  have hu_ne : (u : ZMod p) ≠ 0 := u.ne_zero
  have hkp : ((k : ℤ) : ZMod p) = (u : ZMod p) := by
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff k u.1.val p).mpr hk_p, ZMod.natCast_zmod_val]
  have hkp' : ((k : ℤ) : ZMod p') = 1 := by
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff k 1 p').mpr hk_p', Nat.cast_one]
  have hk_leg_p : legendreSym p k = -1 := by rw [legendreSym, hkp, hu]
  have hk_leg_p' : legendreSym p' k = 1 := by rw [legendreSym, hkp', map_one]
  have hk_cop : IsCoprime (k : ℤ) ((p * p' : ℕ) : ℤ) := by
    refine Int.isCoprime_iff_nat_coprime.mpr ?_
    simp only [Int.natAbs_natCast]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hdvd
      exact hu_ne (hkp ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr
        (Int.natCast_dvd_natCast.mpr hdvd))
    · rw [Nat.coprime_comm, hp'.coprime_iff_not_dvd]; intro hdvd
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p').mpr (Int.natCast_dvd_natCast.mpr hdvd)
      rw [hkp'] at h0; exact one_ne_zero h0
  intro h1
  have heval := congrArg (fun ψ : DirichletCharacter ℂ (p * p') ↦ ψ ((k : ℤ) : ZMod (p * p'))) h1
  rw [chiQuadProd_apply_intCast k, hk_leg_p, hk_leg_p',
    MulChar.one_apply ((ZMod.isUnit_intCast_iff_isCoprime k (p * p')).mpr hk_cop.symm)] at heval
  norm_num at heval

/-- Explicit-constant Pólya--Vinogradov inequality for $\chi_{pp'}$ on any integer interval
`[a, b]`: `‖∑ n ∈ Finset.Icc a b, χ_{pp'}(n)‖ ≤ 4 √(pp') log(pp')`. -/
theorem norm_sum_Icc_legendre_prod_le {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    (hodd : Odd p) (hodd' : Odd p') (hpp' : p ≠ p') (a b : ℤ) :
    ‖∑ n ∈ Finset.Icc a b, ((legendreSym p n * legendreSym p' n : ℤ) : ℂ)‖ ≤
      4 * Real.sqrt (p * p' : ℕ) * Real.log (p * p' : ℕ) := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  have : NeZero (p * p') := ⟨Nat.mul_ne_zero hp.ne_zero hp'.ne_zero⟩
  have hp3 : 3 ≤ p := by obtain ⟨k, rfl⟩ := hodd; have := hp.two_le; omega
  have hp'3 : 3 ≤ p' := by obtain ⟨k, rfl⟩ := hodd'; have := hp'.two_le; omega
  have hlog_ge : 1 ≤ Real.log (p * p' : ℕ) := by
    have hlog4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
      (by exact_mod_cast (by nlinarith : 4 ≤ p * p') : (4 : ℝ) ≤ ((p * p' : ℕ) : ℝ))
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hpv := DirichletCharacter.norm_sum_Ioc_le_polyaVinogradov
    (chiQuadProd_ne_one hodd hpp') (a - 1) b
  have hI : Finset.Icc a b = Finset.Ioc (a - 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI, Finset.sum_congr rfl fun n _ ↦ (chiQuadProd_apply_intCast n).symm]
  calc ‖∑ n ∈ Finset.Ioc (a - 1) b, chiQuadProd p p' n‖
      ≤ 2 * Real.sqrt (p * p' : ℕ) * (1 + Real.log (p * p' : ℕ)) := hpv
    _ ≤ 2 * Real.sqrt (p * p' : ℕ) * (2 * Real.log (p * p' : ℕ)) := by gcongr; linarith
    _ = 4 * Real.sqrt (p * p' : ℕ) * Real.log (p * p' : ℕ) := by ring

/-- Existential Pólya--Vinogradov inequality for $\chi_{pp'}$ over any set `I` of consecutive
integers. -/
theorem exists_norm_sum_legendre_prod_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime],
      Odd p → Odd p' → p ≠ p' → ∀ (I : Finset ℤ), (∃ a b : ℤ, I = Finset.Icc a b) →
        ‖∑ n ∈ I, ((legendreSym p n * legendreSym p' n : ℤ) : ℂ)‖ ≤
          C * Real.sqrt (p * p' : ℕ) * Real.log (p * p' : ℕ) :=
  ⟨4, by norm_num, fun _ _ _ _ hodd hodd' hpp' _ ⟨a, b, hab⟩ ↦
    hab ▸ norm_sum_Icc_legendre_prod_le hodd hodd' hpp' a b⟩

/-! ### Completion modulo $pp'r$ of twisted quadratic character sums -/

private noncomputable def completionMixedChar (p p' r : ℕ) [Fact p.Prime] [Fact p'.Prime]
    (b h : ℤ) (x : ZMod (p * p' * r)) : ℂ :=
  ((legendreSym p x.val * legendreSym p' x.val : ℤ) : ℂ) *
    CircleMethod.stdExp ((b : ℝ) * h * x.val / r)

private lemma completionMixedChar_intCast {p p' r : ℕ} [Fact p.Prime] [Fact p'.Prime]
    (hr : 1 ≤ r) (b h k : ℤ) :
    completionMixedChar p p' r b h (k : ZMod (p * p' * r)) =
      ((legendreSym p k * legendreSym p' k : ℤ) : ℂ) *
        CircleMethod.stdExp ((b : ℝ) * h * k / r) := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  set R : ℕ := p * p' * r
  have : NeZero R := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hp'.ne_zero) (by omega)⟩
  set x : ZMod R := (k : ZMod R)
  obtain ⟨q, hq⟩ : ∃ q : ℤ, k = (x.val : ℤ) + q * R := by
    have hmod : ((x.val : ℤ) : ZMod R) = (k : ZMod R) := by simp [x]
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (x.val : ℤ) k R).mp hmod
    exact ⟨q, by linarith⟩
  have hleg_p : legendreSym p x.val = legendreSym p k := by
    rw [legendreSym, legendreSym]; congr 1
    rw [hq, Int.cast_add, Int.cast_mul, show ((R : ℤ) : ZMod p) = 0 by dsimp [R]; simp,
      mul_zero, add_zero]
  have hleg_p' : legendreSym p' x.val = legendreSym p' k := by
    rw [legendreSym, legendreSym]; congr 1
    rw [hq, Int.cast_add, Int.cast_mul, show ((R : ℤ) : ZMod p') = 0 by dsimp [R]; simp,
      mul_zero, add_zero]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqR : (k : ℝ) = (x.val : ℝ) + q * ((p * p' : ℕ) : ℝ) * r := by
    have hR : (R : ℤ) = ((p * p' : ℕ) : ℤ) * r := Nat.cast_mul (p * p') r
    rw [hq, hR]; push_cast; ring
  rw [completionMixedChar, hleg_p, hleg_p', show (b : ℝ) * h * (k : ℝ) / r =
      (b : ℝ) * h * (x.val : ℝ) / r + ((b * h * (q * (p * p' : ℕ)) : ℤ) : ℝ) by
    rw [hqR]; push_cast; field_simp, CircleMethod.stdExp_add_intCast]

private lemma completion_fourier_inversion {p p' r : ℕ} [Fact p.Prime] [Fact p'.Prime]
    [NeZero (p * p' * r)] (hr : 1 ≤ r) (b h k : ℤ) :
    ((p * p' * r : ℕ) : ℂ) *
        completionMixedChar p p' r b h (k : ZMod (p * p' * r)) =
      ∑ s ∈ Finset.Ioc ((((p * p' * r : ℕ) : ℤ) / 2) - ((p * p' * r : ℕ) : ℤ))
          (((p * p' * r : ℕ) : ℤ) / 2),
        (∑ x : ZMod (p * p' * r), completionMixedChar p p' r b h x *
            CircleMethod.stdExp ((s : ℝ) * x.val / (p * p' * r : ℕ))) *
          CircleMethod.stdExp (-(s : ℝ) * k / (p * p' * r : ℕ)) := by
  set R : ℕ := p * p' * r
  have hR : 1 ≤ R := Nat.mul_pos (Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : p'.Prime).pos) hr
  set S : Finset ℤ := Finset.Ioc (((R : ℤ) / 2) - R) ((R : ℤ) / 2)
  have hS_inj : Set.InjOn (Int.cast : ℤ → ZMod R) S := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Ioc] at hs₁ hs₂
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub s₁ s₂ R).mp heq
    have hdiff : -(R : ℤ) < s₂ - s₁ ∧ s₂ - s₁ < R := by omega
    rw [hq] at hdiff
    have hR_pos : (0 : ℤ) < R := by exact_mod_cast hR
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have himg : S.image (Int.cast : ℤ → ZMod R) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hS_inj, Int.card_Ioc, ZMod.card]; omega
  have hexpand :
      ∑ s ∈ S, (∑ x : ZMod R, completionMixedChar p p' r b h x *
          CircleMethod.stdExp ((s : ℝ) * x.val / (R : ℝ))) *
          CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ)) =
        ∑ x : ZMod R, completionMixedChar p p' r b h x *
          ∑ s ∈ S, CircleMethod.stdExp ((s : ℝ) * x.val / (R : ℝ)) *
            CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ)) := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  have hinner : ∀ x : ZMod R,
      (∑ s ∈ S, CircleMethod.stdExp ((s : ℝ) * x.val / (R : ℝ)) *
          CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ))) =
        if x = (k : ZMod R) then (R : ℂ) else 0 := fun x ↦ by
    have hterm : ∀ s : ℤ,
        CircleMethod.stdExp ((s : ℝ) * x.val / (R : ℝ)) *
            CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ)) =
          ZMod.stdAddChar ((s : ZMod R) * (x - (k : ZMod R))) := fun s ↦ by
      rw [← CircleMethod.stdExp_add, show (s : ℝ) * x.val / (R : ℝ) + -(s : ℝ) * k / (R : ℝ) =
          ((s * ((x.val : ℤ) - k) : ℤ) : ℝ) / R by push_cast; ring,
        CircleMethod.stdExp_div_eq_stdAddChar]
      congr 1; push_cast; rw [ZMod.natCast_zmod_val]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s,
      ← Finset.sum_image (f := fun z : ZMod R ↦ ZMod.stdAddChar (z * (x - (k : ZMod R))))
        hS_inj, himg, AddChar.sum_mulShift (x - (k : ZMod R)) (ZMod.isPrimitive_stdAddChar R),
      ZMod.card]
    simp [sub_eq_zero]
  change ((R : ℕ) : ℂ) * completionMixedChar p p' r b h (k : ZMod R) =
    ∑ s ∈ S, (∑ x : ZMod R, completionMixedChar p p' r b h x *
        CircleMethod.stdExp ((s : ℝ) * x.val / (R : ℝ))) *
      CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ))
  rw [hexpand]; simp_rw [hinner, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (k : ZMod R)]; simp [mul_comm]

private lemma norm_completion_fHat_le {p p' r : ℕ} [Fact p.Prime] [Fact p'.Prime]
    [NeZero (p * p' * r)] (hodd : Odd p) (hodd' : Odd p') (hpp' : p ≠ p') (hr : 1 ≤ r)
    (b h : ℤ) (hmr : Nat.Coprime (p * p') r) (s : ℤ) :
    ‖∑ x : ZMod (p * p' * r), completionMixedChar p p' r b h x *
        CircleMethod.stdExp ((s : ℝ) * x.val / (p * p' * r : ℕ))‖ ≤
      if (r : ℤ) ∣ s + b * h * ((p * p' : ℕ) : ℤ) then
        (r : ℝ) * Real.sqrt (p * p' : ℕ)
      else 0 := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  set m : ℕ := p * p'
  have : NeZero m := ⟨Nat.mul_ne_zero hp.ne_zero hp'.ne_zero⟩
  have : NeZero r := ⟨by omega⟩
  have hreidx :
      ∑ x : ZMod (m * r), completionMixedChar p p' r b h x *
          CircleMethod.stdExp ((s : ℝ) * x.val / ((m * r : ℕ) : ℝ)) =
        ∑ pair : ZMod m × ZMod r,
          completionMixedChar p p' r b h (ZMod.crtCrossMap m r pair) *
            CircleMethod.stdExp ((s : ℝ) * (ZMod.crtCrossMap m r pair).val / ((m * r : ℕ) : ℝ)) :=
    (ZMod.bijective_crtCrossMap hmr).sum_comp _ |>.symm
  have hterm : ∀ pair : ZMod m × ZMod r,
      completionMixedChar p p' r b h (ZMod.crtCrossMap m r pair) *
          CircleMethod.stdExp ((s : ℝ) * (ZMod.crtCrossMap m r pair).val / ((m * r : ℕ) : ℝ)) =
        ((legendreSym p r * legendreSym p' r : ℤ) : ℂ) *
          (((legendreSym p pair.1.val * legendreSym p' pair.1.val : ℤ) : ℂ) *
            CircleMethod.stdExp ((s : ℝ) * pair.1.val / (m : ℝ))) *
          ZMod.stdAddChar (pair.2 * ((s + b * h * (m : ℤ) : ℤ) : ZMod r)) := by
    intro ⟨u, v⟩
    set x := ZMod.crtCrossMap m r (u, v)
    have hx_mod : x.val % (m * r) = (r * u.val + m * v.val) % (m * r) := by
      rw [show x = ZMod.crtCrossMap m r (u, v) from rfl, ZMod.crtCrossMap_def, ZMod.val_natCast,
        Nat.mod_mod]
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (x.val : ℤ) = (r * u.val + m * v.val : ℕ) - q * (m * r : ℕ) := by
      refine ⟨((r * u.val + m * v.val) / (m * r) : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod (r * u.val + m * v.val) (m * r)
      rw [← hx_mod, Nat.mod_eq_of_lt x.val_lt] at hdiv; zify [hdiv]; linarith
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqR : (x.val : ℝ) = (r : ℝ) * u.val + (m : ℝ) * v.val - q * ((m : ℝ) * r) := by
      exact_mod_cast hq
    have hleg_p : legendreSym p x.val = legendreSym p r * legendreSym p u.val := by
      have hm0 : (m : ZMod p) = 0 := by dsimp [m]; simp
      have hcast : ((x.val : ℤ) : ZMod p) = (((r : ℤ) * (u.val : ℤ) : ℤ) : ZMod p) := by
        rw [hq]; push_cast; rw [hm0]; ring
      rw [legendreSym, legendreSym, legendreSym, hcast, Int.cast_mul, map_mul]
    have hleg_p' : legendreSym p' x.val = legendreSym p' r * legendreSym p' u.val := by
      have hm0 : (m : ZMod p') = 0 := by dsimp [m]; simp
      have hcast : ((x.val : ℤ) : ZMod p') = (((r : ℤ) * (u.val : ℤ) : ℤ) : ZMod p') := by
        rw [hq]; push_cast; rw [hm0]; ring
      rw [legendreSym, legendreSym, legendreSym, hcast, Int.cast_mul, map_mul]
    have hexp1 : CircleMethod.stdExp ((b : ℝ) * h * x.val / r) =
        CircleMethod.stdExp ((b : ℝ) * h * m * v.val / r) := by
      rw [hqR, show (b : ℝ) * h * ((r : ℝ) * u.val + (m : ℝ) * v.val - q * ((m : ℝ) * r)) / r =
          (b : ℝ) * h * m * v.val / r + ((b * h * u.val - b * h * q * m : ℤ) : ℝ) by
        push_cast; field_simp; ring, CircleMethod.stdExp_add_intCast]
    have hexp2 : CircleMethod.stdExp ((s : ℝ) * x.val / ((m * r : ℕ) : ℝ)) =
        CircleMethod.stdExp ((s : ℝ) * u.val / m) *
          CircleMethod.stdExp ((s : ℝ) * v.val / r) := by
      rw [hqR, show (s : ℝ) * ((r : ℝ) * u.val + (m : ℝ) * v.val - q * ((m : ℝ) * r)) /
            ((m * r : ℕ) : ℝ) =
          (s : ℝ) * u.val / m + (s : ℝ) * v.val / r - ((s * q : ℤ) : ℝ) by
        push_cast; field_simp, CircleMethod.stdExp_sub_intCast, CircleMethod.stdExp_add]
    have hexp_v : CircleMethod.stdExp ((b : ℝ) * h * m * v.val / r) *
          CircleMethod.stdExp ((s : ℝ) * v.val / r) =
        ZMod.stdAddChar (v * ((s + b * h * (m : ℤ) : ℤ) : ZMod r)) := by
      rw [← CircleMethod.stdExp_add, show (b : ℝ) * h * m * v.val / r + (s : ℝ) * v.val / r =
          (((v.val : ℤ) * (s + b * h * (m : ℤ)) : ℤ) : ℝ) / r by push_cast; ring,
        CircleMethod.stdExp_div_eq_stdAddChar]
      congr 1; push_cast; rw [ZMod.natCast_zmod_val]
    rw [completionMixedChar, hleg_p, hleg_p', hexp1, hexp2, ← hexp_v]; push_cast; ring
  have hfactor :
      ∑ x : ZMod (m * r), completionMixedChar p p' r b h x *
          CircleMethod.stdExp ((s : ℝ) * x.val / ((m * r : ℕ) : ℝ)) =
        ((legendreSym p r * legendreSym p' r : ℤ) : ℂ) *
          (∑ u : ZMod m, ((legendreSym p u.val * legendreSym p' u.val : ℤ) : ℂ) *
            CircleMethod.stdExp ((s : ℝ) * u.val / (m : ℝ))) *
          (∑ v : ZMod r, ZMod.stdAddChar (v * ((s + b * h * (m : ℤ) : ℤ) : ZMod r))) := by
    rw [hreidx, Finset.sum_congr rfl fun pair _ ↦ hterm pair, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfactor, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar r), ZMod.card]
  by_cases hdvd : (r : ℤ) ∣ s + b * h * (m : ℤ)
  · have h0 : ((s + b * h * (m : ℤ) : ℤ) : ZMod r) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hdvd
    rw [ite_eq_left h0, ite_eq_left hdvd, norm_mul, norm_mul, Complex.norm_natCast]
    have hleg_p_ne : ((r : ℤ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; intro hd
      exact hp.not_dvd_one (hmr.of_dvd_left (dvd_mul_right p p') ▸
        Nat.dvd_gcd (dvd_refl p) (Int.natCast_dvd_natCast.mp hd))
    have hleg_p'_ne : ((r : ℤ) : ZMod p') ≠ 0 := by
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; intro hd
      exact hp'.not_dvd_one (hmr.of_dvd_left (dvd_mul_left p' p) ▸
        Nat.dvd_gcd (dvd_refl p') (Int.natCast_dvd_natCast.mp hd))
    have hnorm_leg : ‖((legendreSym p r * legendreSym p' r : ℤ) : ℂ)‖ = 1 := by
      have hp1 : ‖(legendreSym p r : ℂ)‖ = 1 := by
        rcases legendreSym.eq_one_or_neg_one p hleg_p_ne with h1 | h1 <;> simp [h1]
      have hp'1 : ‖(legendreSym p' r : ℂ)‖ = 1 := by
        rcases legendreSym.eq_one_or_neg_one p' hleg_p'_ne with h1 | h1 <;> simp [h1]
      rw [Int.cast_mul, norm_mul, hp1, hp'1, mul_one]
    rw [hnorm_leg, one_mul, mul_comm (r : ℝ) _]
    exact mul_le_mul_of_nonneg_right
      (by simpa [m] using norm_gaussSum_legendre_prod_le hodd hodd' hpp' s) (Nat.cast_nonneg r)
  · have hne : ((s + b * h * (m : ℤ) : ℤ) : ZMod r) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hdvd
    rw [ite_eq_right hne, ite_eq_right hdvd]; simp

/-- Explicit-constant completion bound modulo $pp'r$: for distinct odd primes $p \ne p'$,
$m = pp'$, $r \ge 1$ with $(m, r) = 1$ and $(b, r) = 1$, $1 \le |h| < r$, and any interval
`Finset.Icc a₁ a₂`,
$\left\|\sum_{k \in [a_1, a_2]} \chi_{pp'}(k) e(bhk/r)\right\|
  \le \frac{1}{2} r \sqrt{m} \sum |s|^{-1}$
over $0 < |s| \le mr/2$ with $s + bhm \equiv 0 \pmod r$. -/
theorem norm_sum_Icc_legendre_prod_mul_stdExp_le {p p' r : ℕ}
    [Fact p.Prime] [Fact p'.Prime] (hodd : Odd p) (hodd' : Odd p') (hpp' : p ≠ p')
    (hr : 1 ≤ r) (b : ℤ) (hmr : Nat.Coprime (p * p') r) (hbr : IsCoprime b (r : ℤ))
    {h : ℤ} (hh1 : 1 ≤ h.natAbs) (hhr : h.natAbs < r) (a₁ a₂ : ℤ) :
    ‖∑ k ∈ Finset.Icc a₁ a₂,
        ((legendreSym p k * legendreSym p' k : ℤ) : ℂ) *
          CircleMethod.stdExp ((b : ℝ) * h * k / r)‖ ≤
      (1 / 2 : ℝ) * (r : ℝ) * Real.sqrt (p * p' : ℕ) *
        ∑ s ∈ (Finset.Icc (-((((p * p' * r) / 2 : ℕ) : ℤ)))
            ((((p * p' * r) / 2 : ℕ) : ℤ))).filter
            (fun s ↦ s ≠ 0 ∧ (r : ℤ) ∣ s + b * h * ((p * p' : ℕ) : ℤ)),
          (1 / |(s : ℝ)|) := by
  have hp : p.Prime := Fact.out; have hp' : p'.Prime := Fact.out
  set m : ℕ := p * p'; set R : ℕ := m * r
  have hR_pos : 1 ≤ R := Nat.mul_pos (Nat.mul_pos hp.pos hp'.pos) hr
  have : NeZero R := ⟨by omega⟩
  have hR_posR : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
  have hR_neC : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : Finset ℤ := Finset.Ioc (((R : ℤ) / 2) - R) ((R : ℤ) / 2)
  set fHat : ℤ → ℂ := fun s ↦ ∑ x : ZMod R, completionMixedChar p p' r b h x *
    CircleMethod.stdExp ((s : ℝ) * x.val / (R : ℝ))
  have hinv_sum :
      ∑ k ∈ Finset.Icc a₁ a₂, ((legendreSym p k * legendreSym p' k : ℤ) : ℂ) *
          CircleMethod.stdExp ((b : ℝ) * h * k / r) =
        (1 / (R : ℂ)) * ∑ s ∈ S, fHat s *
          ∑ k ∈ Finset.Icc a₁ a₂, CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ)) := by
    have hinner : ∀ k ∈ Finset.Icc a₁ a₂,
        ((legendreSym p k * legendreSym p' k : ℤ) : ℂ) *
            CircleMethod.stdExp ((b : ℝ) * h * k / r) =
          (1 / (R : ℂ)) * ∑ s ∈ S, fHat s * CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ)) := by
      intro k _
      have hfi : ((R : ℕ) : ℂ) * completionMixedChar p p' r b h (k : ZMod R) =
          ∑ s ∈ S, fHat s * CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ)) := by
        simpa [R, m, S, fHat] using
          completion_fourier_inversion (p := p) (p' := p') (r := r) hr b h k
      rw [← completionMixedChar_intCast hr b h k, ← hfi]
      field_simp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  set S_filt : Finset ℤ := S.filter (fun s ↦ s ≠ 0 ∧ (r : ℤ) ∣ s + b * h * (m : ℤ))
  have hs0_ndvd : ¬ ((r : ℤ) ∣ 0 + b * h * (m : ℤ)) := fun hdvd ↦ by
    rw [zero_add, mul_comm b h, mul_assoc] at hdvd
    have hbm_cop : IsCoprime (b * (m : ℤ)) (r : ℤ) :=
      hbr.mul_left (Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hmr))
    have hrh : (r : ℤ) ∣ h := hbm_cop.symm.dvd_of_dvd_mul_right hdvd
    have hrh_nat : r ∣ h.natAbs := by simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hrh
    have := Nat.le_of_dvd hh1 hrh_nat; omega
  have hS_split :
      ∑ s ∈ S, ‖fHat s‖ *
          ‖∑ k ∈ Finset.Icc a₁ a₂, CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ))‖ ≤
        ∑ s ∈ S_filt, ((r : ℝ) * Real.sqrt m) * ((R : ℝ) / (2 * |(s : ℝ)|)) := by
    have hnon_filt : ∀ s ∈ S, s ∉ S_filt →
        ‖fHat s‖ * ‖∑ k ∈ Finset.Icc a₁ a₂, CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ))‖ = 0 := by
      intro s hs hns
      rw [Finset.mem_filter, not_and, not_and] at hns
      have hndvd : ¬ ((r : ℤ) ∣ s + b * h * (m : ℤ)) := by
        rcases eq_or_ne s 0 with rfl | hs0
        · exact hs0_ndvd
        · exact hns hs hs0
      have hfb := norm_completion_fHat_le hodd hodd' hpp' hr b h hmr s
      rw [ite_eq_right hndvd] at hfb; rw [le_antisymm hfb (norm_nonneg _), zero_mul]
    rw [← Finset.sum_subset (Finset.filter_subset _ S) hnon_filt]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioc] at hs
    obtain ⟨hs_Ioc, hs0, hdvd⟩ := hs
    have hfb := norm_completion_fHat_le hodd hodd' hpp' hr b h hmr s
    rw [ite_eq_left hdvd] at hfb
    set Y : ℝ := max 1 ((Finset.Icc a₁ a₂).card : ℝ)
    have hgeom := norm_sum_Icc_stdExp_le_min_inv_two_distInt (le_max_left _ _) (-(s : ℝ) / R)
      a₁ a₂ (le_max_right _ _)
    have hs_abs_le : |(s : ℝ)| ≤ (R : ℝ) / 2 := by
      have hs_int : 2 * s.natAbs ≤ R := by
        have h1 : -((R : ℤ) / 2) ≤ s := by omega
        have h2 : s ≤ (R : ℤ) / 2 := hs_Ioc.2
        rcases Int.natAbs_eq s with heq | heq <;> omega
      have h2abs : (2 : ℝ) * |(s : ℝ)| ≤ R := by
        rw [show |(s : ℝ)| = (s.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast]]
        exact_mod_cast hs_int
      linarith
    have hdist_eq : Real.distInt (-(s : ℝ) / R) = |(s : ℝ)| / R := by
      have h_le : |-(s : ℝ) / R| ≤ 1 / 2 := by
        rw [abs_div, abs_neg, abs_of_pos hR_posR, div_le_iff₀ hR_posR]; linarith
      rw [distInt_eq_abs_of_abs_le_half h_le, abs_div, abs_neg, abs_of_pos hR_posR]
    have hdist_pos : 0 < Real.distInt (-(s : ℝ) / R) := by
      rw [hdist_eq]; exact div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hs0)) hR_posR
    rw [ite_eq_right hdist_pos.ne'] at hgeom
    rw [show ∑ k ∈ Finset.Icc a₁ a₂, CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ)) =
        ∑ k ∈ Finset.Icc a₁ a₂, CircleMethod.stdExp ((-(s : ℝ) / R) * (k : ℝ)) from
      Finset.sum_congr rfl fun k _ ↦ by congr 1; ring]
    refine mul_le_mul hfb (hgeom.trans ((min_le_right _ _).trans_eq ?_)) (norm_nonneg _)
      (by positivity)
    rw [hdist_eq]; field_simp
  have hS_filt_sub : S_filt ⊆ (Finset.Icc (-((R / 2 : ℕ) : ℤ)) ((R / 2 : ℕ) : ℤ)).filter
      (fun s ↦ s ≠ 0 ∧ (r : ℤ) ∣ s + b * h * (m : ℤ)) := fun s hs ↦ by
    rw [Finset.mem_filter, Finset.mem_Ioc] at hs; rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by exact_mod_cast (by omega : -((R : ℤ) / 2) ≤ s),
      by exact_mod_cast (hs.1.2 : s ≤ (R : ℤ) / 2)⟩, hs.2⟩
  calc ‖∑ k ∈ Finset.Icc a₁ a₂, ((legendreSym p k * legendreSym p' k : ℤ) : ℂ) *
          CircleMethod.stdExp ((b : ℝ) * h * k / r)‖
      = (1 / (R : ℝ)) * ‖∑ s ∈ S, fHat s *
          ∑ k ∈ Finset.Icc a₁ a₂, CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ))‖ := by
        rw [hinv_sum, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    _ ≤ (1 / (R : ℝ)) * ∑ s ∈ S, ‖fHat s‖ *
          ‖∑ k ∈ Finset.Icc a₁ a₂, CircleMethod.stdExp (-(s : ℝ) * k / (R : ℝ))‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun s _ ↦ (norm_mul _ _).le)) (by positivity)
    _ ≤ (1 / (R : ℝ)) * ∑ s ∈ S_filt, ((r : ℝ) * Real.sqrt m) * ((R : ℝ) / (2 * |(s : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hS_split (by positivity)
    _ = (1 / 2 : ℝ) * (r : ℝ) * Real.sqrt m * ∑ s ∈ S_filt, (1 / |(s : ℝ)|) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by field_simp [hR_posR.ne']
    _ ≤ (1 / 2 : ℝ) * (r : ℝ) * Real.sqrt m *
          ∑ s ∈ (Finset.Icc (-((R / 2 : ℕ) : ℤ)) ((R / 2 : ℕ) : ℤ)).filter
              (fun s ↦ s ≠ 0 ∧ (r : ℤ) ∣ s + b * h * (m : ℤ)), (1 / |(s : ℝ)|) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hS_filt_sub fun _ _ _ ↦ by positivity)
          (by positivity)

/-- Existential completion bound modulo $pp'r$ with an absolute implied constant over any set `I`
of consecutive integers. -/
theorem exists_norm_sum_legendre_prod_mul_stdExp_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p p' r : ℕ) [Fact p.Prime] [Fact p'.Prime],
      Odd p → Odd p' → p ≠ p' → 1 ≤ r →
      ∀ (b : ℤ), Nat.Coprime (p * p') r → IsCoprime b (r : ℤ) →
      ∀ (I : Finset ℤ), (∃ a₁ a₂ : ℤ, I = Finset.Icc a₁ a₂) →
      ∀ (h : ℤ), 1 ≤ h.natAbs → h.natAbs < r →
      ‖∑ k ∈ I, ((legendreSym p k * legendreSym p' k : ℤ) : ℂ) *
          CircleMethod.stdExp ((b : ℝ) * h * k / r)‖ ≤
        C * (r : ℝ) * Real.sqrt (p * p' : ℕ) *
          ∑ s ∈ (Finset.Icc (-((((p * p' * r) / 2 : ℕ) : ℤ)))
              ((((p * p' * r) / 2 : ℕ) : ℤ))).filter
              (fun s ↦ s ≠ 0 ∧ (r : ℤ) ∣ s + b * h * ((p * p' : ℕ) : ℤ)),
            (1 / |(s : ℝ)|) :=
  ⟨1 / 2, by norm_num, fun _ _ _ _ _ hodd hodd' hpp' hr b hmr hbr _ ⟨a₁, a₂, hab⟩ _ hh1 hhr ↦
    hab ▸ norm_sum_Icc_legendre_prod_mul_stdExp_le hodd hodd' hpp' hr b hmr hbr hh1 hhr a₁ a₂⟩

end Papers.arxiv_2609_03961
