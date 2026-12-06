module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v1), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_26737.BoxAdmissibility

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2610_26737.Factorizations
import Papers.arxiv_2610_26737.MaximalSumset
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-!
# The Fixed-Field Sum–Product Obstruction and Application to Fixed-Field Boxes

This module completes the proof of the fixed-field sum–product obstruction for lattice product sets
$A_n = P_n G_n \subseteq F$ in a fixed number field $F$, deduces the unconditional sum–product
growth and conditional asymptotically maximal sumset laws for fixed-field
Bloom–Sawin–Schildkraut–Zhelezov (BSSZ) additive-and-unit boxes in totally real number fields of
degree $d \ge 2$, records the irregular-subset admissibility extension, and exhibits an explicit
joint non-vacuity witness on $\mathbb{Q}(\sqrt{2})$:

1. **Fixed-field obstruction**: for any admissible coefficient family $(P_n)$ and any
   full-dimensional multiplicative lattice family $(G_n)$ of rank $\rho \ge 1$ and scales $(Y_n)$
   with $|A_n| \to \infty$:
   * Under any fixed multiplicative power saving $|A_n A_n| \le |A_n|^{2 - \delta}$
     ($\delta \in (0, 1]$), scale forcing implies $Y_n \to \infty$ and logarithmic ratio height
     $R(P_n) \ll_\delta \log Y_n$, yielding
     $|A_n + A_n| / |A_n|^2 = 1 / 2 + O_\delta\bigl((\log Y_n)^C / Y_n\bigr)$ with exponent
     $C = 3\rho + 4 > 0$ independent of $\delta$
     (`Papers.arxiv_2610_26737.maximal_sumset_of_product_saving`), and the same conclusion holds
     when the product bound is weakened to $|A_n A_n| = O(|A_n|^{2 - \delta})$
     (`Papers.arxiv_2610_26737.maximal_sumset_of_isBigO_product_saving`).
   * Extracting a subsequence and applying the maximal-sumset dichotomy yields
     $\max\{|A_n + A_n|, |A_n A_n|\} \ge |A_n|^{2 - \varepsilon}$ eventually for every
     $\varepsilon > 0$ (`Papers.arxiv_2610_26737.sum_product_growth_of_admissible_mulLattice`,
     `Papers.arxiv_2610_26737.fixed_field_obstruction`).
2. **Fixed-field BSSZ boxes and irregular subsets**: for a totally real number field $F$ of degree
   $[F : \mathbb{Q}] \ge 2$, fixed $\varepsilon \in (0, 1)$, positive integers $X_n \ge 1$, and real
   scales $Y_n \ge 2$ with $|A_{X_n, Y_n}| \to \infty$, the product sets
   $A_{X_n, Y_n} = (X_n + B_F^+(\varepsilon X_n)) B_F^\times(Y_n)$ satisfy both the
   $|A_{X_n, Y_n}|^{2 - o(1)}$ sum–product growth bound and the product-saving maximal-sumset
   dichotomy (`Papers.arxiv_2610_26737.bssz_sum_product_growth`,
   `Papers.arxiv_2610_26737.bssz_maximal_sumset_of_product_saving`,
   `Papers.arxiv_2610_26737.bssz_fixed_field_obstruction`), and polynomial-density subsets
   $\widetilde{P}_n \subseteq P_{X_n}$ together with positive-density subsets
   $\widetilde{G}_n \subseteq B_F^\times(C_0 Y_n)$ remain admissible
   (`Papers.arxiv_2610_26737.irregular_bssz_subset_admissible`).
3. **Concrete joint non-vacuity witness on $\mathbb{Q}(\sqrt{2})$**: the concrete quadratic number
   field `AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)` is totally real of degree $2$, and at
   $\varepsilon = 1 / 2$, $X_n = n + 1$, $Y_n = n + 2$ satisfies $|A_{X_n, Y_n}| \to \infty$
   together with all hypotheses and conclusions of the fixed-field BSSZ obstruction
   (`Papers.arxiv_2610_26737.bssz_fixed_field_obstruction_adjoinRoot_X_sq_sub_two`,
   `Papers.arxiv_2610_26737.exists_totallyReal_deg_two_bssz_witness`).

## Main declarations

* `Papers.arxiv_2610_26737.maximal_sumset_of_product_saving`: product-saving scale forcing $Y_n \to
  \infty$ and asymptotically maximal sumset $|A_n + A_n| / |A_n|^2 - 1 / 2 = O_\delta((\log Y_n)^C /
  Y_n)$ with uniform exponent $C > 0$.
* `Papers.arxiv_2610_26737.sum_product_growth_of_admissible_mulLattice`: near-quadratic sum–product
  lower bound $\max\{|A_n + A_n|, |A_n A_n|\} \ge |A_n|^{2 - \varepsilon}$ eventually for every
  $\varepsilon > 0$.
* `Papers.arxiv_2610_26737.fixed_field_obstruction`: combined fixed-field sum–product growth and
  product-saving maximal-sumset theorem for lattice product families.
* `Papers.arxiv_2610_26737.maximal_sumset_of_isBigO_product_saving`: extension of the maximal-sumset
  conclusion to big-$O$ multiplicative power savings $|A_n A_n| = O(|A_n|^{2 - \delta})$.
* `Papers.arxiv_2610_26737.bssz_sum_product_growth`,
  `Papers.arxiv_2610_26737.bssz_maximal_sumset_of_product_saving`,
  `Papers.arxiv_2610_26737.bssz_fixed_field_obstruction`: fixed-field sum–product growth and
  maximal-sumset obstruction for BSSZ additive-and-unit box products in totally real number fields
  of degree at least $2$.
* `Papers.arxiv_2610_26737.irregular_bssz_subset_admissible`: coefficient and multiplicative-lattice
  admissibility for polynomial-density subsets $\widetilde{P}_n \subseteq P_{X_n}$ and
  positive-density subsets $\widetilde{G}_n \subseteq B_F^\times(C_0 Y_n)$.
* `Papers.arxiv_2610_26737.tendsto_ncard_bsszSet_of_tendsto_left`,
  `Papers.arxiv_2610_26737.instFactIrreducibleXSqSubTwo`,
  `Papers.arxiv_2610_26737.finrank_adjoinRoot_X_sq_sub_two`,
  `Papers.arxiv_2610_26737.instIsTotallyRealAdjoinRootXSqSubTwo`,
  `Papers.arxiv_2610_26737.tendsto_ncard_bsszSet_adjoinRoot_X_sq_sub_two`,
  `Papers.arxiv_2610_26737.bssz_fixed_field_obstruction_adjoinRoot_X_sq_sub_two`,
  `Papers.arxiv_2610_26737.exists_totallyReal_deg_two_bssz_witness`: divergence of $|A_{X_n, Y_n}|$
  when $X_n \to \infty$ and concrete intended-domain joint non-vacuity witnesses on
  $\mathbb{Q}(\sqrt{2})$.

## Source correspondence

Anchored to `arXiv:2610.26737v1` (`main.tex`):
* Section 1.2, Theorem 1.3 (`\label{thm:main}`, `\label{eq:main-growth}`,
  `\label{eq:product-saving}`, `\label{eq:main-maximal}`, lines 249–270) & Section 4.3
  (lines 1573–1628): `Papers.arxiv_2610_26737.maximal_sumset_of_product_saving`,
  `Papers.arxiv_2610_26737.sum_product_growth_of_admissible_mulLattice`,
  `Papers.arxiv_2610_26737.fixed_field_obstruction`.
* Section 4.3, big-$O$ product-saving remark (lines 1629–1638):
  `Papers.arxiv_2610_26737.maximal_sumset_of_isBigO_product_saving`.
* Section 1.2, Corollary 1.4 (`\label{cor:BSSZ}`, lines 300–317) & Section 5.1 (lines 1757–1763):
  `Papers.arxiv_2610_26737.bssz_sum_product_growth`,
  `Papers.arxiv_2610_26737.bssz_maximal_sumset_of_product_saving`,
  `Papers.arxiv_2610_26737.bssz_fixed_field_obstruction`.
* Section 5.1, irregular-subset admissibility remark (lines 1765–1770):
  `Papers.arxiv_2610_26737.irregular_bssz_subset_admissible`.

## Formalization notes

None.
-/

public section

open scoped NumberField Pointwise

namespace Papers.arxiv_2610_26737

open NumberField

/-! ### Private analytic and cardinality helpers -/

section Helpers

private lemma ncard_mul_le_mul {F : Type*} [Field F] {S T : Set F} (hS : S.Finite)
    (hT : T.Finite) :
    (S * T).ncard ≤ S.ncard * T.ncard := by
  have heq : S * T = (fun p : F × F ↦ p.1 * p.2) '' (S ×ˢ T) := by
    ext x
    simp [Set.mem_mul]
  rw [heq, ← Set.ncard_prod]
  exact Set.ncard_image_le (hS.prod hT)

private lemma ncard_le_add_self {F : Type*} [Field F] {A : Set F} (hfin : A.Finite)
    (hne : A.Nonempty) :
    A.ncard ≤ (A + A).ncard := by
  obtain ⟨a₀, ha₀⟩ := hne
  have hsub : (fun x : F ↦ a₀ + x) '' A ⊆ A + A := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.add_mem_add ha₀ hx
  calc A.ncard
      = ((fun x : F ↦ a₀ + x) '' A).ncard :=
        (Set.ncard_image_of_injective A (add_right_injective a₀)).symm
    _ ≤ (A + A).ncard := Set.ncard_le_ncard hsub (hfin.add hfin)

private lemma tendsto_atTop_of_rpow_upper_bound {A : ℕ → ℕ} {Y : ℕ → ℝ} {K E : ℝ}
    (hK : 0 < K) (hE : 0 < E) (hY_pos : ∀ n, 0 < Y n)
    (hA : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hub : ∀ᶠ n in Filter.atTop, (A n : ℝ) ≤ K * (Y n) ^ E) :
    Filter.Tendsto Y Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  set B' : ℝ := max 1 B
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hA_real : Filter.Tendsto (fun n ↦ (A n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hA
  have hev_lb : ∀ᶠ n in Filter.atTop, K * B' ^ E ≤ (A n : ℝ) :=
    hA_real.eventually_ge_atTop (K * B' ^ E)
  refine (hev_lb.and hub).mono fun n ⟨hlb, hn⟩ ↦ ?_
  have hpow_le : B' ^ E ≤ (Y n) ^ E :=
    le_of_mul_le_mul_left (hlb.trans hn) hK
  have hB'_le : B' ≤ Y n := by
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_le (one_div_pos.mpr hE).le
    rwa [← Real.rpow_mul hB'_pos.le, ← Real.rpow_mul (hY_pos n).le, mul_one_div_cancel hE.ne',
      Real.rpow_one, Real.rpow_one] at hrpow
  exact (le_max_right 1 B).trans hB'_le

private lemma tendsto_rpow_log_div_atTop_nhds_zero (C : ℝ) :
    Filter.Tendsto (fun y : ℝ ↦ (Real.log y) ^ C / y) Filter.atTop (nhds 0) := by
  set N : ℕ := ⌈C⌉₊
  have hCN : C ≤ (N : ℝ) := Nat.le_ceil C
  have hpowN : Filter.Tendsto (fun y : ℝ ↦ (Real.log y) ^ N / y) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero
  refine squeeze_zero' ?_ ?_ hpowN
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with y hy
    have hy_pos : 0 < y := (Real.exp_pos 1).trans_le hy
    have hlog_ge1 : 1 ≤ Real.log y := by
      simpa using Real.log_le_log (Real.exp_pos 1) hy
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans hlog_ge1) C) hy_pos.le
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with y hy
    have hy_pos : 0 < y := (Real.exp_pos 1).trans_le hy
    have hlog_ge1 : 1 ≤ Real.log y := by
      simpa using Real.log_le_log (Real.exp_pos 1) hy
    rw [← Real.rpow_natCast (Real.log y) N]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlog_ge1 hCN) hy_pos.le

end Helpers

/-! ### Fixed-field obstruction for lattice product families -/

section FixedFieldObstruction

variable {F : Type*} [Field F] [NumberField F]

/-- **Asymptotically maximal sumset under multiplicative power saving**: for an admissible
coefficient family $(P_n)$ in $F$ and a full-dimensional multiplicative lattice family $(G_n)$ of
rank $\rho \ge 1$ and scales $(Y_n)$ such that $A_n = P_n G_n$ satisfies $|A_n| \to \infty$, there
exists a constant $C > 0$ independent of $\delta$ such that for every $\delta \in (0, 1]$, if
$|A_n A_n| \le |A_n|^{2 - \delta}$ eventually, then $Y_n \to \infty$ and
$|A_n + A_n| / |A_n|^2 - 1 / 2 = O_\delta\bigl((\log Y_n)^C / Y_n\bigr)$. -/
theorem maximal_sumset_of_product_saving
    {Γ : Subgroup Fˣ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {P : ℕ → Set F} {Y : ℕ → ℝ} {G : ℕ → Set Γ}
    (hP : IsAdmissibleCoeffFamily P)
    (hG : IsFullDimMulLatticeFamily ψ Y G)
    (hA : Filter.Tendsto (fun n ↦ (mulLatticeProd (P n) (G n)).ncard) Filter.atTop Filter.atTop) :
    ∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∀ᶠ n in Filter.atTop,
        ((mulLatticeProd (P n) (G n) * mulLatticeProd (P n) (G n)).ncard : ℝ) ≤
          ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (2 - δ)) →
      Filter.Tendsto Y Filter.atTop Filter.atTop ∧
        Asymptotics.IsBigO Filter.atTop
          (fun n ↦
            (((mulLatticeProd (P n) (G n) + mulLatticeProd (P n) (G n)).ncard : ℝ) /
              ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ 2) - 1 / 2)
          (fun n ↦ (Real.log (Y n)) ^ C / Y n) := by
  obtain ⟨C_P, hCP, κ, hκ, hPn⟩ := isAdmissibleCoeffFamily_iff.mp hP
  obtain ⟨hY2, c_G, hcG, C_G, hCG, hGn⟩ := (isFullDimMulLatticeFamily_iff ψ).mp hG
  have _ : Finite (CommGroup.torsion Γ) := finite_torsion_subgroup Γ
  have htor_pos : 0 < (Nat.card (CommGroup.torsion Γ) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let K_G : ℝ := (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G) ^ ρ
  have hKG_pos : 0 < K_G := by positivity
  refine ⟨((3 * ρ + 4 : ℕ) : ℝ), by positivity, fun {δ} hδ0 hδ1 hprod ↦ ?_⟩
  obtain ⟨C_M, hCM_pos, C_h, hCh_pos, hforced⟩ :=
    exists_forced_scales_of_isMulLatticeSetAt ψ hCP hκ hcG hCG hδ0 hδ1
  let E₁ : ℝ := 2 * (ρ : ℝ) * (2 - δ) / δ
  let E : ℝ := E₁ + (ρ : ℝ)
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hρ)
  have h2d_pos : 0 < 2 - δ := by linarith
  have hE_pos : 0 < E := by positivity
  have hA_ub : ∀ᶠ n in Filter.atTop,
      ((mulLatticeProd (P n) (G n)).ncard : ℝ) ≤ (2 * C_M * K_G) * (Y n) ^ E := by
    refine hprod.mono fun n hn ↦ ?_
    obtain ⟨hM_le, -⟩ := hforced (hY2 n) (hPn n) (hGn n) hn
    obtain ⟨hP_fin, hM1, -⟩ := isAdmissibleCoeffSet_iff.mp (hPn n)
    obtain ⟨hG_fin, -, -⟩ := (isMulLatticeSetAt_iff ψ).mp (hGn n)
    have hY_pos : 0 < Y n := lt_of_lt_of_le two_pos (hY2 n)
    have hP_le : (P n).ncard ≤ 2 * (P n \ {0}).ncard := by
      have hcov : P n ⊆ (P n \ {0}) ∪ {0} := fun x hx ↦ by
        by_cases hx0 : x = 0
        · exact Or.inr hx0
        · exact Or.inl ⟨hx, hx0⟩
      calc (P n).ncard
          ≤ ((P n \ {0}) ∪ {0}).ncard :=
            Set.ncard_le_ncard hcov (hP_fin.sdiff.union (Set.finite_singleton 0))
        _ ≤ (P n \ {0}).ncard + ({0} : Set F).ncard := Set.ncard_union_le _ _
        _ = (P n \ {0}).ncard + 1 := by rw [Set.ncard_singleton]
        _ ≤ 2 * (P n \ {0}).ncard := by omega
    have hAn_nat : (mulLatticeProd (P n) (G n)).ncard ≤ 2 * (P n \ {0}).ncard * (G n).ncard := by
      rw [mulLatticeProd_def]
      calc (P n * mulLatticeSet (G n)).ncard
          ≤ (P n).ncard * (mulLatticeSet (G n)).ncard :=
            ncard_mul_le_mul hP_fin (finite_mulLatticeSet hG_fin)
        _ = (P n).ncard * (G n).ncard := by rw [ncard_mulLatticeSet]
        _ ≤ 2 * (P n \ {0}).ncard * (G n).ncard := Nat.mul_le_mul_right _ hP_le
    have hG_ub : ((G n).ncard : ℝ) ≤ K_G * (Y n) ^ ρ := by
      calc ((G n).ncard : ℝ)
          ≤ (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G * Y n) ^ ρ :=
            ncard_le_of_isMulLatticeSetAt ψ hCG (hY2 n) (hGn n)
        _ = K_G * (Y n) ^ ρ := by dsimp [K_G]; rw [mul_pow, mul_assoc]
    calc ((mulLatticeProd (P n) (G n)).ncard : ℝ)
        ≤ 2 * ((P n \ {0}).ncard : ℝ) * ((G n).ncard : ℝ) := by
          exact_mod_cast hAn_nat
      _ ≤ 2 * (C_M * (Y n) ^ E₁) * (K_G * (Y n) ^ ρ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hM_le two_pos.le) hG_ub
            (Nat.cast_nonneg _) (by positivity)
      _ = (2 * C_M * K_G) * ((Y n) ^ E₁ * (Y n) ^ (ρ : ℝ)) := by
          rw [Real.rpow_natCast]
          ring
      _ = (2 * C_M * K_G) * (Y n) ^ E := by
          rw [← Real.rpow_add hY_pos]
  have hY_tendsto : Filter.Tendsto Y Filter.atTop Filter.atTop :=
    tendsto_atTop_of_rpow_upper_bound (by positivity) hE_pos
      (fun n ↦ lt_of_lt_of_le two_pos (hY2 n)) hA hA_ub
  obtain ⟨K, hK_pos, hmax⟩ :=
    exists_maximal_sumset_of_low_ratioHeight_explicit hρ ψ hCh_pos hcG hCG
  refine ⟨hY_tendsto, Asymptotics.IsBigO.of_bound K (hprod.mono fun n hn ↦ ?_)⟩
  obtain ⟨-, hRP⟩ := hforced (hY2 n) (hPn n) (hGn n) hn
  obtain ⟨hP_fin, hM1, -⟩ := isAdmissibleCoeffSet_iff.mp (hPn n)
  have hP_ne : (P n \ {0}).Nonempty :=
    (Set.ncard_pos hP_fin.sdiff).mp (Nat.lt_of_lt_of_le zero_lt_one hM1)
  have hY_pos : 0 < Y n := lt_of_lt_of_le two_pos (hY2 n)
  have hlogY_pos : 0 < Real.log (Y n) :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log two_pos (hY2 n))
  have hbound := hmax (hY2 n) hP_fin hP_ne hRP (hGn n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast,
    abs_of_pos (div_pos (pow_pos hlogY_pos _) hY_pos), ← mul_div_assoc]
  exact hbound

/-- **Sum–product growth for fixed-field lattice product families**: for an admissible coefficient
family $(P_n)$ in $F$, a full-dimensional multiplicative lattice family $(G_n)$ of rank
$\rho \ge 1$ and scales $(Y_n)$ with $|A_n| \to \infty$ ($A_n = P_n G_n$), and any
$\varepsilon > 0$, $\max\{|A_n + A_n|, |A_n A_n|\} \ge |A_n|^{2 - \varepsilon}$ holds for all
sufficiently large $n$. -/
theorem sum_product_growth_of_admissible_mulLattice
    {Γ : Subgroup Fˣ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {P : ℕ → Set F} {Y : ℕ → ℝ} {G : ℕ → Set Γ}
    (hP : IsAdmissibleCoeffFamily P)
    (hG : IsFullDimMulLatticeFamily ψ Y G)
    (hA : Filter.Tendsto (fun n ↦ (mulLatticeProd (P n) (G n)).ncard) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (2 - ε) ≤
        max (((mulLatticeProd (P n) (G n) + mulLatticeProd (P n) (G n)).ncard : ℝ))
          (((mulLatticeProd (P n) (G n) * mulLatticeProd (P n) (G n)).ncard : ℝ)) := by
  obtain ⟨C_P, hCP, κ, hκ, hPn⟩ := isAdmissibleCoeffFamily_iff.mp hP
  obtain ⟨hY2, c_G, hcG, C_G, hCG, hGn⟩ := (isFullDimMulLatticeFamily_iff ψ).mp hG
  by_cases hε1 : 1 ≤ ε
  · refine (hA.eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
    have hP_fin : (P n).Finite := (isAdmissibleCoeffSet_iff.mp (hPn n)).1
    have hG_fin : (G n).Finite := ((isMulLatticeSetAt_iff ψ).mp (hGn n)).1
    have hA_fin : (mulLatticeProd (P n) (G n)).Finite := finite_mulLatticeProd hP_fin hG_fin
    have hA_ne : (mulLatticeProd (P n) (G n)).Nonempty :=
      (Set.ncard_pos hA_fin).mp (Nat.lt_of_lt_of_le zero_lt_one hn1)
    have hA1_real : (1 : ℝ) ≤ ((mulLatticeProd (P n) (G n)).ncard : ℝ) :=
      Nat.one_le_cast.mpr hn1
    calc ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (2 - ε)
        ≤ ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1_real (by linarith)
      _ = ((mulLatticeProd (P n) (G n)).ncard : ℝ) := Real.rpow_one _
      _ ≤ ((mulLatticeProd (P n) (G n) + mulLatticeProd (P n) (G n)).ncard : ℝ) := by
          exact_mod_cast ncard_le_add_self hA_fin hA_ne
      _ ≤ max (((mulLatticeProd (P n) (G n) + mulLatticeProd (P n) (G n)).ncard : ℝ))
            (((mulLatticeProd (P n) (G n) * mulLatticeProd (P n) (G n)).ncard : ℝ)) :=
          le_max_left _ _
  · push Not at hε1
    by_contra hnot
    have hfreq : ∃ᶠ n in Filter.atTop,
        max (((mulLatticeProd (P n) (G n) + mulLatticeProd (P n) (G n)).ncard : ℝ))
          (((mulLatticeProd (P n) (G n) * mulLatticeProd (P n) (G n)).ncard : ℝ)) <
          ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (2 - ε) := by
      simpa only [not_le] using Filter.not_eventually.mp hnot
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hP_sub : IsAdmissibleCoeffFamily (fun k ↦ P (φ k)) :=
      isAdmissibleCoeffFamily_iff.mpr ⟨C_P, hCP, κ, hκ, fun k ↦ hPn (φ k)⟩
    have hG_sub : IsFullDimMulLatticeFamily ψ (fun k ↦ Y (φ k)) (fun k ↦ G (φ k)) :=
      (isFullDimMulLatticeFamily_iff ψ).mpr
        ⟨fun k ↦ hY2 (φ k), c_G, hcG, C_G, hCG, fun k ↦ hGn (φ k)⟩
    have hA_sub : Filter.Tendsto
        (fun k ↦ (mulLatticeProd (P (φ k)) (G (φ k))).ncard) Filter.atTop Filter.atTop :=
      hA.comp hφ_mono.tendsto_atTop
    have hprod_sub : ∀ᶠ k in Filter.atTop,
        ((mulLatticeProd (P (φ k)) (G (φ k)) * mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) ≤
          ((mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) ^ (2 - ε) :=
      Filter.Eventually.of_forall fun k ↦ (le_max_right _ _).trans (hφ_lt k).le
    obtain ⟨C, _, hmax_sub⟩ := maximal_sumset_of_product_saving hρ ψ hP_sub hG_sub hA_sub
    obtain ⟨hY_sub, hbigO⟩ := hmax_sub hε hε1.le hprod_sub
    have herr_zero : Filter.Tendsto (fun k ↦ (Real.log (Y (φ k))) ^ C / Y (φ k))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_log_div_atTop_nhds_zero C).comp hY_sub
    have hdiff_zero : Filter.Tendsto
        (fun k ↦ (((mulLatticeProd (P (φ k)) (G (φ k)) +
            mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) /
          ((mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) ^ 2) - 1 / 2)
        Filter.atTop (nhds 0) :=
      hbigO.trans_tendsto herr_zero
    have hto_half : Filter.Tendsto
        (fun k ↦ (((mulLatticeProd (P (φ k)) (G (φ k)) +
            mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) /
          ((mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) ^ 2))
        Filter.atTop (nhds (1 / 2)) := by
      simpa using hdiff_zero.add_const (1 / 2 : ℝ)
    have hrpow_zero : Filter.Tendsto
        (fun k ↦ ((mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) ^ (-ε))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hε).comp (tendsto_natCast_atTop_atTop.comp hA_sub)
    have hto_zero : Filter.Tendsto
        (fun k ↦ (((mulLatticeProd (P (φ k)) (G (φ k)) +
            mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) /
          ((mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) ^ 2))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_
        hrpow_zero
      refine (hA_sub.eventually_ge_atTop 1).mono fun k hk1 ↦ ?_
      set M_k : ℝ := ((mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ)
      have hMk_pos : 0 < M_k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hk1)
      have hsum_le : ((mulLatticeProd (P (φ k)) (G (φ k)) +
          mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) ≤ M_k ^ (2 - ε) :=
        (le_max_left _ _).trans (hφ_lt k).le
      calc (((mulLatticeProd (P (φ k)) (G (φ k)) +
              mulLatticeProd (P (φ k)) (G (φ k))).ncard : ℝ) / M_k ^ 2)
          ≤ M_k ^ (2 - ε) / M_k ^ 2 := div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
        _ = M_k ^ (2 - ε) / M_k ^ (2 : ℝ) := by rw [← Real.rpow_natCast M_k 2, Nat.cast_ofNat]
        _ = M_k ^ (-ε) := by
            rw [← Real.rpow_sub hMk_pos]
            ring_nf
    have hhalf_eq_zero : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique hto_half hto_zero
    norm_num at hhalf_eq_zero

/-- **Fixed-field sum–product obstruction**: for an admissible coefficient family $(P_n)$ in $F$ and
a full-dimensional multiplicative lattice family $(G_n)$ of rank $\rho \ge 1$ and scales $(Y_n)$
with $|A_n| \to \infty$ ($A_n = P_n G_n$), both
$\max\{|A_n + A_n|, |A_n A_n|\} \ge |A_n|^{2 - \varepsilon}$ holds eventually for every
$\varepsilon > 0$ and there exists $C > 0$ independent of $\delta$ such that any multiplicative
power saving $|A_n A_n| \le |A_n|^{2 - \delta}$ ($\delta \in (0, 1]$) forces $Y_n \to \infty$ and
$|A_n + A_n| / |A_n|^2 - 1 / 2 = O_\delta\bigl((\log Y_n)^C / Y_n\bigr)$. -/
theorem fixed_field_obstruction
    {Γ : Subgroup Fˣ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {P : ℕ → Set F} {Y : ℕ → ℝ} {G : ℕ → Set Γ}
    (hP : IsAdmissibleCoeffFamily P)
    (hG : IsFullDimMulLatticeFamily ψ Y G)
    (hA : Filter.Tendsto (fun n ↦ (mulLatticeProd (P n) (G n)).ncard) Filter.atTop Filter.atTop) :
    (∀ ε > (0 : ℝ),
      ∀ᶠ n in Filter.atTop,
        ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (2 - ε) ≤
          max (((mulLatticeProd (P n) (G n) + mulLatticeProd (P n) (G n)).ncard : ℝ))
            (((mulLatticeProd (P n) (G n) * mulLatticeProd (P n) (G n)).ncard : ℝ))) ∧
      (∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        (∀ᶠ n in Filter.atTop,
          ((mulLatticeProd (P n) (G n) * mulLatticeProd (P n) (G n)).ncard : ℝ) ≤
            ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (2 - δ)) →
        Filter.Tendsto Y Filter.atTop Filter.atTop ∧
          Asymptotics.IsBigO Filter.atTop
            (fun n ↦
              (((mulLatticeProd (P n) (G n) + mulLatticeProd (P n) (G n)).ncard : ℝ) /
                ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ 2) - 1 / 2)
            (fun n ↦ (Real.log (Y n)) ^ C / Y n)) :=
  ⟨fun _ hε ↦ sum_product_growth_of_admissible_mulLattice hρ ψ hP hG hA hε,
    maximal_sumset_of_product_saving hρ ψ hP hG hA⟩

/-- **Maximal sumset under big-$O$ multiplicative power saving**: the product-saving conclusion of
`Papers.arxiv_2610_26737.maximal_sumset_of_product_saving` remains valid when $|A_n A_n| \le
|A_n|^{2 - \delta}$ is weakened to $|A_n A_n| = O(|A_n|^{2 - \delta})$, since $|A_n| \to \infty$
absorbs the implied
constant into $|A_n|^{\delta / 2}$ eventually. -/
theorem maximal_sumset_of_isBigO_product_saving
    {Γ : Subgroup Fˣ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {P : ℕ → Set F} {Y : ℕ → ℝ} {G : ℕ → Set Γ}
    (hP : IsAdmissibleCoeffFamily P)
    (hG : IsFullDimMulLatticeFamily ψ Y G)
    (hA : Filter.Tendsto (fun n ↦ (mulLatticeProd (P n) (G n)).ncard) Filter.atTop Filter.atTop) :
    ∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      Asymptotics.IsBigO Filter.atTop
        (fun n ↦ ((mulLatticeProd (P n) (G n) * mulLatticeProd (P n) (G n)).ncard : ℝ))
        (fun n ↦ ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (2 - δ)) →
      Filter.Tendsto Y Filter.atTop Filter.atTop ∧
        Asymptotics.IsBigO Filter.atTop
          (fun n ↦
            (((mulLatticeProd (P n) (G n) + mulLatticeProd (P n) (G n)).ncard : ℝ) /
              ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ 2) - 1 / 2)
          (fun n ↦ (Real.log (Y n)) ^ C / Y n) := by
  obtain ⟨C, hC, hmain⟩ := maximal_sumset_of_product_saving hρ ψ hP hG hA
  refine ⟨C, hC, fun {δ} hδ0 hδ1 hbigO ↦ ?_⟩
  obtain ⟨K, hK_ev⟩ := Asymptotics.isBigO_iff.mp hbigO
  set K' : ℝ := max 1 K
  have hA_rpow : Filter.Tendsto
      (fun n ↦ ((mulLatticeProd (P n) (G n)).ncard : ℝ) ^ (δ / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (half_pos hδ0)).comp (tendsto_natCast_atTop_atTop.comp hA)
  refine hmain (half_pos hδ0) (by linarith) ?_
  refine ((hA.eventually_ge_atTop 1).and ((hA_rpow.eventually_ge_atTop K').and hK_ev)).mono
    fun n ⟨hn1, hK'_le, hnorm⟩ ↦ ?_
  set M_n : ℝ := ((mulLatticeProd (P n) (G n)).ncard : ℝ)
  have hMn_pos : 0 < M_n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn1)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hMn_pos _)] at hnorm
  calc ((mulLatticeProd (P n) (G n) * mulLatticeProd (P n) (G n)).ncard : ℝ)
      ≤ K * M_n ^ (2 - δ) := hnorm
    _ ≤ K' * M_n ^ (2 - δ) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 K) (Real.rpow_nonneg hMn_pos.le _)
    _ ≤ M_n ^ (δ / 2) * M_n ^ (2 - δ) :=
        mul_le_mul_of_nonneg_right hK'_le (Real.rpow_nonneg hMn_pos.le _)
    _ = M_n ^ (2 - δ / 2) := by
        rw [← Real.rpow_add hMn_pos]
        ring_nf

end FixedFieldObstruction

/-! ### Fixed-field BSSZ additive-and-unit boxes and irregular subsets -/

section BSSZObstruction

variable {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]

/-- **Fixed-field sum–product obstruction for BSSZ boxes**: in a totally real number field $F$ of
degree $[F : \mathbb{Q}] \ge 2$, for fixed $\varepsilon \in (0, 1)$ and any sequences $X_n \ge 1$
and $Y_n \ge 2$ along which $A_{X_n, Y_n} = (X_n + B_F^+(\varepsilon X_n)) B_F^\times(Y_n)$
satisfies $|A_{X_n, Y_n}| \to \infty$, both
$\max\{|A_{X_n, Y_n} + A_{X_n, Y_n}|, |A_{X_n, Y_n} A_{X_n, Y_n}|\} \ge |A_{X_n, Y_n}|^{2 - \eta}$
holds eventually for every $\eta > 0$ and any fixed product saving
$|A_{X_n, Y_n} A_{X_n, Y_n}| \le |A_{X_n, Y_n}|^{2 - \delta}$ ($\delta \in (0, 1]$) forces
$Y_n \to \infty$ and
$|A_{X_n, Y_n} + A_{X_n, Y_n}| / |A_{X_n, Y_n}|^2 - 1 / 2 = O_\delta\bigl((\log Y_n)^C / Y_n\bigr)$
with $C > 0$ independent of $\delta$. -/
theorem bssz_fixed_field_obstruction
    (hd : 2 ≤ Module.finrank ℚ F)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {X : ℕ → ℕ} {Y : ℕ → ℝ} (hX : ∀ n, 1 ≤ X n) (hY : ∀ n, 2 ≤ Y n)
    (hA : Filter.Tendsto (fun n ↦ (bsszSet F ε (X n) (Y n)).ncard) Filter.atTop Filter.atTop) :
    (∀ η > (0 : ℝ),
      ∀ᶠ n in Filter.atTop,
        ((bsszSet F ε (X n) (Y n)).ncard : ℝ) ^ (2 - η) ≤
          max (((bsszSet F ε (X n) (Y n) + bsszSet F ε (X n) (Y n)).ncard : ℝ))
            (((bsszSet F ε (X n) (Y n) * bsszSet F ε (X n) (Y n)).ncard : ℝ))) ∧
      (∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        (∀ᶠ n in Filter.atTop,
          ((bsszSet F ε (X n) (Y n) * bsszSet F ε (X n) (Y n)).ncard : ℝ) ≤
            ((bsszSet F ε (X n) (Y n)).ncard : ℝ) ^ (2 - δ)) →
        Filter.Tendsto Y Filter.atTop Filter.atTop ∧
          Asymptotics.IsBigO Filter.atTop
            (fun n ↦
              (((bsszSet F ε (X n) (Y n) + bsszSet F ε (X n) (Y n)).ncard : ℝ) /
                ((bsszSet F ε (X n) (Y n)).ncard : ℝ) ^ 2) - 1 / 2)
            (fun n ↦ (Real.log (Y n)) ^ C / Y n)) := by
  have hρ : 1 ≤ NumberField.Units.rank F := one_le_units_rank_of_isTotallyReal hd
  have hP : IsAdmissibleCoeffFamily (fun n ↦ bsszCoeffSet F ε (X n)) :=
    isAdmissibleCoeffFamily_bsszCoeffSet hε0 hε1 hX
  have hG : IsFullDimMulLatticeFamily (unitSubgroupModTorsionEquiv F) Y
      (fun n ↦ bsszUnitGroupBox F (Y n)) :=
    isFullDimMulLatticeFamily_bsszUnitGroupBox hY
  simp_rw [bsszSet_eq_mulLatticeProd] at hA ⊢
  exact fixed_field_obstruction hρ (unitSubgroupModTorsionEquiv F) hP hG hA

/-- **Sum–product growth for fixed-field BSSZ boxes**: in a totally real number field $F$ of degree
$[F : \mathbb{Q}] \ge 2$, for fixed $\varepsilon \in (0, 1)$, sequences $X_n \ge 1$ and $Y_n \ge 2$
with $|A_{X_n, Y_n}| \to \infty$, and any $\eta > 0$,
$\max\{|A_{X_n, Y_n} + A_{X_n, Y_n}|, |A_{X_n, Y_n} A_{X_n, Y_n}|\} \ge |A_{X_n, Y_n}|^{2 - \eta}$
eventually. -/
theorem bssz_sum_product_growth
    (hd : 2 ≤ Module.finrank ℚ F)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {X : ℕ → ℕ} {Y : ℕ → ℝ} (hX : ∀ n, 1 ≤ X n) (hY : ∀ n, 2 ≤ Y n)
    (hA : Filter.Tendsto (fun n ↦ (bsszSet F ε (X n) (Y n)).ncard) Filter.atTop Filter.atTop)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      ((bsszSet F ε (X n) (Y n)).ncard : ℝ) ^ (2 - η) ≤
        max (((bsszSet F ε (X n) (Y n) + bsszSet F ε (X n) (Y n)).ncard : ℝ))
          (((bsszSet F ε (X n) (Y n) * bsszSet F ε (X n) (Y n)).ncard : ℝ)) :=
  (bssz_fixed_field_obstruction hd hε0 hε1 hX hY hA).1 η hη

/-- **Asymptotically maximal sumset under product saving for fixed-field BSSZ boxes**: in a totally
real number field $F$ of degree $[F : \mathbb{Q}] \ge 2$, for fixed $\varepsilon \in (0, 1)$ and
sequences $X_n \ge 1$ and $Y_n \ge 2$ with $|A_{X_n, Y_n}| \to \infty$, there exists $C > 0$
independent of $\delta$ such that whenever
$|A_{X_n, Y_n} A_{X_n, Y_n}| \le |A_{X_n, Y_n}|^{2 - \delta}$ eventually ($\delta \in (0, 1]$),
one has $Y_n \to \infty$ and
$|A_{X_n, Y_n} + A_{X_n, Y_n}| / |A_{X_n, Y_n}|^2 - 1 / 2 =
O_\delta\bigl((\log Y_n)^C / Y_n\bigr)$. -/
theorem bssz_maximal_sumset_of_product_saving
    (hd : 2 ≤ Module.finrank ℚ F)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {X : ℕ → ℕ} {Y : ℕ → ℝ} (hX : ∀ n, 1 ≤ X n) (hY : ∀ n, 2 ≤ Y n)
    (hA : Filter.Tendsto (fun n ↦ (bsszSet F ε (X n) (Y n)).ncard) Filter.atTop Filter.atTop) :
    ∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∀ᶠ n in Filter.atTop,
        ((bsszSet F ε (X n) (Y n) * bsszSet F ε (X n) (Y n)).ncard : ℝ) ≤
          ((bsszSet F ε (X n) (Y n)).ncard : ℝ) ^ (2 - δ)) →
      Filter.Tendsto Y Filter.atTop Filter.atTop ∧
        Asymptotics.IsBigO Filter.atTop
          (fun n ↦
            (((bsszSet F ε (X n) (Y n) + bsszSet F ε (X n) (Y n)).ncard : ℝ) /
              ((bsszSet F ε (X n) (Y n)).ncard : ℝ) ^ 2) - 1 / 2)
          (fun n ↦ (Real.log (Y n)) ^ C / Y n) :=
  (bssz_fixed_field_obstruction hd hε0 hε1 hX hY hA).2

/-- **Admissibility of irregular polynomial-density BSSZ box subsets**: in a totally real number
field $F$, if $\widetilde{P}_n \subseteq X_n + B_F^+(\varepsilon X_n)$ ($\varepsilon \in (0, 1)$,
$X_n \ge 1$) satisfies $|\widetilde{P}_n| \ge c_P X_n^\beta$ ($\beta > 0$, $c_P > 0$) and
$\widetilde{G}_n \subseteq B_F^\times(C_0 Y_n)$ ($C_0 > 0$, $Y_n \ge 2$) satisfies
$|\widetilde{G}_n| \ge c_G Y_n^{\mathrm{rank}(\mathcal{O}_F^\times)}$ ($c_G > 0$), then
$(\widetilde{P}_n)$ satisfies the admissible coefficient condition at explicit exponent
$\kappa = 1 / \beta$ (and hence `IsAdmissibleCoeffFamily Ptilde`) and $(\widetilde{G}_n)$ is a
full-dimensional multiplicative lattice family at scales $(Y_n)$. -/
theorem irregular_bssz_subset_admissible
    {ε β c_P C_0 c_G : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hβ : 0 < β) (hcP : 0 < c_P) (hC0 : 0 < C_0) (hcG : 0 < c_G)
    {X : ℕ → ℕ} {Y : ℕ → ℝ} (hX : ∀ n, 1 ≤ X n) (hY : ∀ n, 2 ≤ Y n)
    {Ptilde : ℕ → Set F} {Gtilde : ℕ → Set (unitSubgroup F)}
    (hPsub : ∀ n, Ptilde n ⊆ bsszCoeffSet F ε (X n))
    (hPcard : ∀ n, c_P * (X n : ℝ) ^ β ≤ ((Ptilde n).ncard : ℝ))
    (hGsub : ∀ n, Gtilde n ⊆ bsszUnitGroupBox F (C_0 * Y n))
    (hGcard : ∀ n, c_G * (Y n) ^ (NumberField.Units.rank F) ≤ ((Gtilde n).ncard : ℝ)) :
    (∃ C_P ≥ 1, ∀ n, IsAdmissibleCoeffSet C_P (1 / β) (Ptilde n)) ∧
      IsAdmissibleCoeffFamily Ptilde ∧
      IsFullDimMulLatticeFamily (unitSubgroupModTorsionEquiv F) Y Gtilde := by
  have hCoeff : ∃ C_P ≥ 1, ∀ n, IsAdmissibleCoeffSet C_P (1 / β) (Ptilde n) := by
    let κ : ℝ := 1 / β
    have hκ : 0 < κ := one_div_pos.mpr hβ
    have hcP_rpow : 0 < c_P ^ κ := Real.rpow_pos_of_pos hcP κ
    let K_P : ℝ := max 1 ((1 + ε) / c_P ^ κ)
    refine ⟨K_P, le_max_left _ _, fun n ↦ ?_⟩
    rw [isAdmissibleCoeffSet_iff]
    have hfin : (Ptilde n).Finite := (finite_bsszCoeffSet ε (X n)).subset (hPsub n)
    have h0_notMem : (0 : F) ∉ Ptilde n :=
      fun h0 ↦ zero_notMem_bsszCoeffSet hε1 (hX n) (hPsub n h0)
    have hsdiff : Ptilde n \ {0} = Ptilde n :=
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h0_notMem)
    have hXn_pos : (0 : ℝ) < (X n : ℝ) := Nat.cast_pos.mpr (hX n)
    have hcard_pos : (0 : ℝ) < ((Ptilde n).ncard : ℝ) :=
      lt_of_lt_of_le (mul_pos hcP (Real.rpow_pos_of_pos hXn_pos β)) (hPcard n)
    have hncard_ge1 : 1 ≤ (Ptilde n \ {0}).ncard := by
      rw [hsdiff]
      exact Nat.cast_pos.mp hcard_pos
    refine ⟨hfin, hncard_ge1, 1, fun p hp ↦ ?_⟩
    obtain ⟨α, hα, hsum⟩ := mem_bsszCoeffSet_iff.mp (hPsub n hp.1)
    rw [mem_bsszAddBox_iff] at hα
    have hintX : IsIntegral ℤ (X n : F) := by
      simpa only [map_natCast] using (X n : 𝓞 F).isIntegral_coe
    have hp_eq : ((1 : Fˣ) : F) * p = (X n : F) + α := by simp [hsum]
    rw [hp_eq]
    refine ⟨hintX.add hα.1, fun φ ↦ ?_⟩
    have hφ := IsTotallyReal.complexEmbedding_isReal φ
    have hnorm : ‖φ ((X n : F) + α)‖ = |hφ.embedding ((X n : F) + α)| := by
      rw [← hφ.coe_embedding_apply, Complex.norm_real, Real.norm_eq_abs]
    have hconj : |hφ.embedding ((X n : F) + α)| ≤ (1 + ε) * (X n : ℝ) := by
      rw [map_add, map_natCast]
      calc |(X n : ℝ) + hφ.embedding α|
          ≤ |(X n : ℝ)| + |hφ.embedding α| := abs_add_le _ _
        _ ≤ (X n : ℝ) + ε * (X n : ℝ) := by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            linarith [hα.2 hφ.embedding]
        _ = (1 + ε) * (X n : ℝ) := by ring
    have hM_ge : c_P * (X n : ℝ) ^ β ≤ (max 2 (Ptilde n \ {0}).ncard : ℝ) := by
      rw [hsdiff]
      exact (hPcard n).trans (by exact_mod_cast le_max_right 2 _)
    have hX_le : c_P ^ κ * (X n : ℝ) ≤ (max 2 (Ptilde n \ {0}).ncard : ℝ) ^ κ := by
      have hrpow := Real.rpow_le_rpow (by positivity) hM_ge hκ.le
      rwa [Real.mul_rpow hcP.le (by positivity), ← Real.rpow_mul hXn_pos.le,
        mul_one_div_cancel hβ.ne', Real.rpow_one] at hrpow
    rw [hnorm]
    calc |hφ.embedding ((X n : F) + α)|
        ≤ (1 + ε) * (X n : ℝ) := hconj
      _ = ((1 + ε) / c_P ^ κ) * (c_P ^ κ * (X n : ℝ)) := by field_simp
      _ ≤ K_P * (max 2 (Ptilde n \ {0}).ncard : ℝ) ^ κ :=
          mul_le_mul (le_max_right _ _) hX_le (by positivity) (by positivity)
  refine ⟨hCoeff, ?_, ?_⟩
  · obtain ⟨K_P, hKP, hall⟩ := hCoeff
    exact (isAdmissibleCoeffFamily_iff).mpr ⟨K_P, hKP, 1 / β, one_div_pos.mpr hβ, hall⟩
  · rw [isFullDimMulLatticeFamily_iff]
    obtain ⟨_, -, _, -, C_G, hCG, hunit⟩ :=
      exists_bsszUnitBox_bounds_and_isMulLatticeSetAt (F := F)
    have hC1 : 1 ≤ 1 + C_0 := by linarith [hC0]
    refine ⟨hY, c_G, hcG, C_G * (1 + C_0), one_le_mul_of_one_le_of_one_le hCG hC1, fun n ↦ ?_⟩
    have hYn : 2 ≤ Y n := hY n
    have hC1Y : 2 ≤ (1 + C_0) * Y n := by nlinarith
    obtain ⟨hbig_fin, hbig_exp, -⟩ :=
      (isMulLatticeSetAt_iff (unitSubgroupModTorsionEquiv F)).mp (hunit ((1 + C_0) * Y n) hC1Y).2
    have hsub_ext : Gtilde n ⊆ bsszUnitGroupBox F ((1 + C_0) * Y n) := by
      intro g hg
      have hg0 := (mem_bsszUnitGroupBox_iff).mp (hGsub n hg)
      exact (mem_bsszUnitGroupBox_iff).mpr fun σ ↦ (hg0 σ).trans (by nlinarith)
    rw [isMulLatticeSetAt_iff]
    refine ⟨hbig_fin.subset hsub_ext, fun g hg i ↦ ?_, hGcard n⟩
    calc |(latticeExp (unitSubgroupModTorsionEquiv F) g i : ℝ)|
        ≤ C_G * ((1 + C_0) * Y n) := hbig_exp g (hsub_ext hg) i
      _ = C_G * (1 + C_0) * Y n := (mul_assoc _ _ _).symm

/-- Whenever $X_n \to \infty$ and $Y_n \ge 0$ in a totally real number field $F$, the BSSZ box
product sets $A_{X_n, Y_n} = (X_n + B_F^+(\varepsilon X_n)) B_F^\times(Y_n)$ ($\varepsilon > 0$)
satisfy $|A_{X_n, Y_n}| \to \infty$ since $1 \in B_F^\times(Y_n)$ embeds $P_{X_n}$ into
$A_{X_n, Y_n}$. -/
theorem tendsto_ncard_bsszSet_of_tendsto_left
    {ε : ℝ} (hε0 : 0 < ε) {X : ℕ → ℕ} {Y : ℕ → ℝ}
    (hX_top : Filter.Tendsto X Filter.atTop Filter.atTop) (hY0 : ∀ n, 0 ≤ Y n) :
    Filter.Tendsto (fun n ↦ (bsszSet F ε (X n) (Y n)).ncard) Filter.atTop Filter.atTop := by
  obtain ⟨c_pos, hc_pos, _, -, hcoeff⟩ := exists_bsszCoeffSet_ncard_bounds (F := F) hε0
  have hd_pos : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  rw [Filter.tendsto_atTop]
  intro B
  have hX_real : Filter.Tendsto (fun n ↦ (X n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hX_top
  refine ((hX_top.eventually_ge_atTop 1).and
    (hX_real.eventually_ge_atTop ((B : ℝ) / c_pos))).mono fun n ⟨hX1, hXB⟩ ↦ ?_
  have hsub : bsszCoeffSet F ε (X n) ⊆ bsszSet F ε (X n) (Y n) := by
    intro p hp
    rw [bsszSet_def]
    simpa using Set.mul_mem_mul hp (one_mem_bsszUnitBox (F := F) (hY0 n))
  have hP_le_A : (bsszCoeffSet F ε (X n)).ncard ≤ (bsszSet F ε (X n) (Y n)).ncard :=
    Set.ncard_le_ncard hsub (finite_bsszSet ε (X n) (Y n))
  have hX1_real : (1 : ℝ) ≤ (X n : ℝ) := Nat.one_le_cast.mpr hX1
  have hpow_ge : (X n : ℝ) ≤ (X n : ℝ) ^ (Module.finrank ℚ F) := by
    simpa using pow_le_pow_right₀ hX1_real hd_pos
  have hreal_le : (B : ℝ) ≤ ((bsszSet F ε (X n) (Y n)).ncard : ℝ) := by
    calc (B : ℝ)
        = c_pos * ((B : ℝ) / c_pos) := (mul_div_cancel₀ _ hc_pos.ne').symm
      _ ≤ c_pos * (X n : ℝ) := mul_le_mul_of_nonneg_left hXB hc_pos.le
      _ ≤ c_pos * (X n : ℝ) ^ (Module.finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hpow_ge hc_pos.le
      _ ≤ ((bsszCoeffSet F ε (X n)).ncard : ℝ) := (hcoeff (X n) hX1).1
      _ ≤ ((bsszSet F ε (X n) (Y n)).ncard : ℝ) := by exact_mod_cast hP_le_A
  exact_mod_cast hreal_le

end BSSZObstruction

/-! ### Concrete joint non-vacuity witness on $\mathbb{Q}(\sqrt{2})$ -/

section SqrtTwoWitness

private lemma not_isSquare_two_rat : ¬ IsSquare ((2 : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  exact Int.prime_two.not_isSquare

/-- The polynomial $X^2 - 2 \in \mathbb{Q}[X]$ is irreducible over $\mathbb{Q}$, equipping
`AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)` with its canonical `Field` and `NumberField`
structures. -/
scoped instance instFactIrreducibleXSqSubTwo :
    Fact (Irreducible (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) := ⟨by
  rw [← map_ofNat Polynomial.C 2]
  refine (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun q hq ↦ ?_
  exact not_isSquare_two_rat ⟨q, by push_cast; rw [← hq]; ring⟩⟩

private lemma exists_integral_gen_adjoinRoot_X_sq_sub_two :
    ∃ θ : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)),
      minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (2 : ℤ) ∧
        Algebra.adjoin ℚ {(θ : AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ))} = ⊤ := by
  let K := AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)
  let x : K := AdjoinRoot.root (Polynomial.X ^ 2 - 2 : Polynomial ℚ)
  have hx : x ^ 2 = algebraMap ℤ K (2 : ℤ) := by
    have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - 2 : Polynomial ℚ)
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_ofNat] at h0
    rw [map_ofNat]
    exact sub_eq_zero.mp h0
  refine ⟨integralSqrt hx, minpoly_integralSqrt hx not_isSquare_two_rat, ?_⟩
  have hθx : ((integralSqrt hx : 𝓞 K) : K) = x := algebraMap_integralSqrt hx
  rw [hθx]
  exact AdjoinRoot.adjoinRoot_eq_top

/-- The concrete quadratic number field $\mathbb{Q}[X] / (X^2 - 2) \cong \mathbb{Q}(\sqrt{2})$ has
degree $2$ over $\mathbb{Q}$. -/
theorem finrank_adjoinRoot_X_sq_sub_two :
    Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) = 2 := by
  obtain ⟨θ, hmin, hgen⟩ := exists_integral_gen_adjoinRoot_X_sq_sub_two
  exact finrank_rat_eq_two hmin hgen

/-- The concrete quadratic number field $\mathbb{Q}[X] / (X^2 - 2) \cong \mathbb{Q}(\sqrt{2})$ is
totally real. -/
scoped instance instIsTotallyRealAdjoinRootXSqSubTwo :
    IsTotallyReal (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) := by
  obtain ⟨θ, hmin, hgen⟩ := exists_integral_gen_adjoinRoot_X_sq_sub_two
  exact isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by norm_num)

/-- On $\mathbb{Q}(\sqrt{2})$ with $\varepsilon = 1 / 2$, $X_n = n + 1$, and $Y_n = n + 2$, the
BSSZ box product sets satisfy $|A_{n + 1, n + 2}| \to \infty$ as $n \to \infty$. -/
theorem tendsto_ncard_bsszSet_adjoinRoot_X_sq_sub_two :
    Filter.Tendsto
      (fun n : ℕ ↦
        (bsszSet (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ))
          (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard)
      Filter.atTop Filter.atTop :=
  tendsto_ncard_bsszSet_of_tendsto_left (by norm_num)
    (Filter.tendsto_add_atTop_nat 1) (fun n ↦ by positivity)

/-- **Concrete instantiation of the fixed-field BSSZ obstruction on $\mathbb{Q}(\sqrt{2})$**: at
$\varepsilon = 1 / 2$, $X_n = n + 1$, and $Y_n = n + 2$, the BSSZ box product sets in
$\mathbb{Q}(\sqrt{2}) = \mathbb{Q}[X] / (X^2 - 2)$ simultaneously satisfy near-quadratic
sum–product growth and the product-saving maximal-sumset law. -/
theorem bssz_fixed_field_obstruction_adjoinRoot_X_sq_sub_two :
    let F := AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)
    (∀ η > (0 : ℝ),
      ∀ᶠ n in Filter.atTop,
        ((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) ^ (2 - η) ≤
          max (((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2) +
              bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ))
            (((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2) *
              bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ))) ∧
      (∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        (∀ᶠ n in Filter.atTop,
          ((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2) *
              bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) ≤
            ((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) ^ (2 - δ)) →
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop ∧
          Asymptotics.IsBigO Filter.atTop
            (fun n : ℕ ↦
              (((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2) +
                  bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) /
                ((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) ^ 2) - 1 / 2)
            (fun n : ℕ ↦ (Real.log ((n : ℝ) + 2)) ^ C / ((n : ℝ) + 2))) :=
  bssz_fixed_field_obstruction
    (by rw [finrank_adjoinRoot_X_sq_sub_two])
    (by norm_num) (by norm_num)
    (fun n ↦ Nat.le_add_left 1 n)
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    tendsto_ncard_bsszSet_adjoinRoot_X_sq_sub_two

/-- **Joint intended-domain non-vacuity witness**: there exists a totally real quadratic number
field $F$ ($[F : \mathbb{Q}] = 2$, witnessed by $\mathbb{Q}(\sqrt{2})$) for which the scales
$\varepsilon = 1 / 2$, $X_n = n + 1 \ge 1$, and $Y_n = n + 2 \ge 2$ satisfy all hypotheses of
`Papers.arxiv_2610_26737.bssz_fixed_field_obstruction` simultaneously — including
$|A_{X_n, Y_n}| \to \infty$ — together with both the $|A_{X_n, Y_n}|^{2 - o(1)}$ sum–product growth
conclusion and the product-saving maximal-sumset conclusion. -/
theorem exists_totallyReal_deg_two_bssz_witness :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F),
      Module.finrank ℚ F = 2 ∧
        (∀ n : ℕ, 1 ≤ n + 1) ∧
        (∀ n : ℕ, (2 : ℝ) ≤ (n : ℝ) + 2) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ (bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard)
          Filter.atTop Filter.atTop ∧
        (∀ η > (0 : ℝ),
          ∀ᶠ n in Filter.atTop,
            ((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) ^ (2 - η) ≤
              max (((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2) +
                  bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ))
                (((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2) *
                  bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ))) ∧
        (∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
          (∀ᶠ n in Filter.atTop,
            ((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2) *
                bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) ≤
              ((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) ^ (2 - δ)) →
          Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop ∧
            Asymptotics.IsBigO Filter.atTop
              (fun n : ℕ ↦
                (((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2) +
                    bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) /
                  ((bsszSet F (1 / 2) (n + 1) ((n : ℝ) + 2)).ncard : ℝ) ^ 2) - 1 / 2)
              (fun n : ℕ ↦ (Real.log ((n : ℝ) + 2)) ^ C / ((n : ℝ) + 2))) :=
  ⟨AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ), inferInstance, inferInstance, inferInstance,
    finrank_adjoinRoot_X_sq_sub_two,
    fun n ↦ Nat.le_add_left 1 n,
    fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n],
    tendsto_ncard_bsszSet_adjoinRoot_X_sq_sub_two,
    bssz_fixed_field_obstruction_adjoinRoot_X_sq_sub_two.1,
    bssz_fixed_field_obstruction_adjoinRoot_X_sq_sub_two.2⟩

end SqrtTwoWitness

end Papers.arxiv_2610_26737
