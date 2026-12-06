module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anjelin Mariya Johnson and S. N. Fathima,
"On Congruences modulo powers of 3 for Simultaneously l-Regular and t-Distinct Partitions in
k-Colors", arXiv:2607.11499v3, https://arxiv.org/abs/2607.11499.
Original paper copyright (c) 2026 Anjelin Mariya Johnson and S. N. Fathima, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2607_11499.HuffingOperator
public import Papers.arxiv_2607_11499.Matrices
public import Papers.arxiv_2607_11499.Partitions

/-!
# Generating Function Identities and Power-of-$3$ Congruences for $RD_3^{3,3}$ and $RD_3^{3,27}$

Main generating-function dissections and infinite families of congruences modulo powers of $3$
from Sections 1–4 of Anjelin Mariya Johnson and S. N. Fathima, *On Congruences modulo powers of 3
for Simultaneously $l$-Regular and $t$-Distinct Partitions in $k$-Colors* (`arXiv:2607.11499v3`,
https://arxiv.org/abs/2607.11499). All declarations live in `namespace Papers.arxiv_2607_11499`.

1. **Laurent-series fraction-field generating functions**: quotient identities for
   $\sum_{n=0}^{\infty} RD^{l,t}(n) q^n$ and $\sum_{n=0}^{\infty} RD_k^{l,t}(n) q^n$ in
   $K(\!(X)\!)$.
2. **Huffing matrix expansion, uniqueness, and $3$-dissection transitions**: expansion
   $H_3(\zeta^{-i}) = \sum_{j=1}^i m_{i,j} / T^j$ (Eq. (2.9)), linear-independence uniqueness of
   $m_{i,j}$ over $\mathbb{Q}$, the shifted Huffing operator identities for
   $q^{i+1} E_3^{12i-6} / E_1^{12i-6}$ and $q^{i-2} E_3^{12i-6} / E_1^{12i-6}$ (Lemma 2.1,
   Eqs. (2.10)–(2.11)), and the resulting integral $(3, 1)$-dissection law in
   $\mathbb{Z}\llbracket X \rrbracket$.
3. **Generating functions and power-of-$3$ congruences for $RD_3^{3,3}(n)$ and $RD_3^{3,27}(n)$**:
   integral $\mathbb{Z}\llbracket X \rrbracket$ (`Ring.inverse`), Laurent $K(\!(X)\!)$ (`/`),
   and modular $(\mathbb{Z} / 3^{k+1}\mathbb{Z})\llbracket X \rrbracket$ series identities,
   pointwise congruences, divisibility theorems, and concrete non-vacuity evaluations
   $RD_3^{3,3}(5) = 54$, $RD_3^{3,27}(2) = 9$, and $RD_3^{3,27}(20) = 91935$.

## Main declarations

- **Fraction-field generating functions**: `rdSeries_coe_eq_div`, `rdColoredSeries_coe_eq_div`.
- **Huffing matrix expansion and dissection lemmas**: `huffingThree_inv_zetaMod_pow`,
  `eq_huffingMatrixM_of_huffingThree_inv_zetaMod_pow`,
  `huffingThree_qVar_pow_add_one_mul_eulerProd_div`,
  `huffingThree_qVar_zpow_sub_two_mul_eulerProd_div`, `dissect_three_one_X_pow_mul_eulerProd`.
- **Main results for $RD_3^{3,3}(n)$**: `rdColored_three_three_three_mul_add_two`,
  `rdColored_three_three_three_mul_add_two_laurent`, `rdColored_three_three_generating`,
  `rdColored_three_three_generating_laurent`, `rdColored_three_three_nine_mul_add_five`,
  `rdColored_three_three_nine_mul_add_five_laurent`, `rdColored_three_three_series_mod_eq_zero`,
  `rdColored_three_three_modEq_zero`, `three_pow_dvd_rdColored_three_three`,
  `rdColored_three_three_three_five`.
- **Main results for $RD_3^{3,27}(n)$**: `rdColored_three_twentySeven_three_mul_add_two`,
  `rdColored_three_twentySeven_three_mul_add_two_laurent`,
  `rdColored_three_twentySeven_nine_mul_add_two`,
  `rdColored_three_twentySeven_nine_mul_add_two_laurent`,
  `rdColored_three_twentySeven_three_mul_add_two_series_mod_eq_zero`,
  `rdColored_three_twentySeven_three_mul_add_two_modEq_zero`,
  `nine_dvd_rdColored_three_twentySeven_three_mul_add_two`,
  `rdColored_three_twentySeven_generating`, `rdColored_three_twentySeven_generating_laurent`,
  `rdColored_three_twentySeven_series_mod_eq_zero`, `rdColored_three_twentySeven_modEq_zero`,
  `three_pow_dvd_rdColored_three_twentySeven`, `rdColored_three_three_twentySeven_two`,
  `rdColored_three_three_twentySeven_twenty`.

## Source correspondence

Source file: `Huffing-s_regular_t_distinct_in_3_colors.tex`
(`arXiv:2607.11499v3`, Sections 1–4, lines 144–308 and 413–611):
- Section 1, lines 147–150 and Eq. (1.1) (lines 171–173): `rdSeries_coe_eq_div`,
  `rdColoredSeries_coe_eq_div`.
- Section 1, Theorem 1.1 (lines 183–216) and Section 3 proof (lines 498–531):
  `rdColored_three_three_generating`, `rdColored_three_three_generating_laurent`.
- Section 1, Eqs. (1.4)–(1.5) (lines 218–228): `rdColored_three_three_three_mul_add_two`,
  `rdColored_three_three_three_mul_add_two_laurent`, `rdColored_three_three_nine_mul_add_five`,
  `rdColored_three_three_nine_mul_add_five_laurent`, `rdColored_three_three_three_five`.
- Section 1, Corollary 1.2 / Eq. (1.6) (lines 248–253) and Section 4 proof (lines 586–611):
  `rdColored_three_three_series_mod_eq_zero`, `rdColored_three_three_modEq_zero`,
  `three_pow_dvd_rdColored_three_three`.
- Section 1, Theorem 1.3 / Eqs. (1.7)–(1.8) (lines 260–272) and Section 3 proof (lines 532–552):
  `rdColored_three_twentySeven_three_mul_add_two`,
  `rdColored_three_twentySeven_three_mul_add_two_laurent`,
  `rdColored_three_twentySeven_nine_mul_add_two`,
  `rdColored_three_twentySeven_nine_mul_add_two_laurent`, `rdColored_three_three_twentySeven_two`.
- Section 1, Corollary 1.4 (lines 274–280):
  `rdColored_three_twentySeven_three_mul_add_two_series_mod_eq_zero`,
  `rdColored_three_twentySeven_three_mul_add_two_modEq_zero`,
  `nine_dvd_rdColored_three_twentySeven_three_mul_add_two`.
- Section 1, Theorem 1.5 (lines 281–302) and Section 3 proof (lines 553–584):
  `rdColored_three_twentySeven_generating`, `rdColored_three_twentySeven_generating_laurent`,
  `rdColored_three_three_twentySeven_twenty`.
- Section 1, Corollary 1.6 (lines 303–308) and Section 4 proof (lines 606–611):
  `rdColored_three_twentySeven_series_mod_eq_zero`, `rdColored_three_twentySeven_modEq_zero`,
  `three_pow_dvd_rdColored_three_twentySeven`.
- Section 2, Eq. (2.9) (lines 413–416) and Lemma 2.1 / Eqs. (2.10)–(2.11) (lines 444–491):
  `huffingThree_inv_zetaMod_pow`, `eq_huffingMatrixM_of_huffingThree_inv_zetaMod_pow`,
  `huffingThree_qVar_pow_add_one_mul_eulerProd_div`,
  `huffingThree_qVar_zpow_sub_two_mul_eulerProd_div`, `dissect_three_one_X_pow_mul_eulerProd`.
-/

public section

namespace Papers.arxiv_2607_11499

open scoped Finset LaurentSeries PowerSeries

/-! ### 1. Laurent-Series Fraction-Field Generating Functions -/

private lemma ringHom_apply_ringInverse_of_isUnit {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {u : A} (hu : IsUnit u) :
    φ (Ring.inverse u) = Ring.inverse (φ u) := by
  apply (hu.map φ).mul_left_cancel
  rw [← map_mul, Ring.mul_inverse_cancel u hu, map_one, Ring.mul_inverse_cancel _ (hu.map φ)]

private lemma coe_eulerProd_ne_zero (K : Type*) [Field K] (r : ℕ) (hr : 1 ≤ r) :
    ((eulerProd K r hr : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
  intro h
  have hc : ((eulerProd K r hr : K⟦X⟧) : K⸨X⸩).coeff 0 = 0 := by
    rw [h, HahnSeries.coeff_zero]
  have h1 : ((eulerProd K r hr : K⟦X⟧) : K⸨X⸩).coeff 0 = 1 := by
    simpa [constantCoeff_eulerProd] using
      HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (eulerProd K r hr) 0
  exact one_ne_zero (h1.symm.trans hc)

private lemma coe_ringInverse_eulerProd (K : Type*) [Field K] (r : ℕ) (hr : 1 ≤ r) :
    ((Ring.inverse (eulerProd K r hr) : K⟦X⟧) : K⸨X⸩) =
      ((eulerProd K r hr : K⟦X⟧) : K⸨X⸩)⁻¹ := by
  have he := coe_eulerProd_ne_zero K r hr
  apply mul_left_cancel₀ he
  rw [← PowerSeries.coe_mul, eulerProd_mul_ringInverse, PowerSeries.coe_one,
    mul_inv_cancel₀ he]

private lemma coe_ringInverse_eulerProd_pow (K : Type*) [Field K] (r : ℕ) (hr : 1 ≤ r) (m : ℕ) :
    ((Ring.inverse (eulerProd K r hr ^ m) : K⟦X⟧) : K⸨X⸩) =
      (((eulerProd K r hr : K⟦X⟧) : K⸨X⸩) ^ m)⁻¹ := by
  have hu := (isUnit_eulerProd K r hr).pow m
  have he := pow_ne_zero m (coe_eulerProd_ne_zero K r hr)
  apply mul_left_cancel₀ he
  rw [← PowerSeries.coe_pow, ← PowerSeries.coe_mul, Ring.mul_inverse_cancel _ hu,
    PowerSeries.coe_one, PowerSeries.coe_pow, mul_inv_cancel₀ he]

private lemma map_intCast_ringInverse_eulerProd {R : Type*} [CommRing R] (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.map (Int.castRingHom R) (Ring.inverse (eulerProd ℤ r hr)) =
      Ring.inverse (eulerProd R r hr) := by
  rw [ringHom_apply_ringInverse_of_isUnit _ (isUnit_eulerProd ℤ r hr),
    map_eulerProd]

private lemma map_intCast_ringInverse_eulerProd_pow {R : Type*} [CommRing R] (r : ℕ) (hr : 1 ≤ r)
    (m : ℕ) :
    PowerSeries.map (Int.castRingHom R) (Ring.inverse (eulerProd ℤ r hr ^ m)) =
      Ring.inverse (eulerProd R r hr ^ m) := by
  rw [ringHom_apply_ringInverse_of_isUnit _ ((isUnit_eulerProd ℤ r hr).pow m),
    map_pow, map_eulerProd]

private lemma expand_three_ringInverse_eulerProd (K : Type*) [Field K] (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.expand 3 (by decide) (Ring.inverse (eulerProd K r hr)) =
      Ring.inverse (eulerProd K (3 * r) (Nat.mul_pos (by decide) hr)) := by
  have hu := isUnit_eulerProd K r hr
  have hexp := expand_eulerProd K (m := 3) (r := r) (by decide) hr
  have h1 := ringHom_apply_ringInverse_of_isUnit
    (PowerSeries.expand 3 (by decide) : K⟦X⟧ →ₐ[K] K⟦X⟧).toRingHom hu
  change PowerSeries.expand 3 (by decide) (Ring.inverse (eulerProd K r hr)) =
    Ring.inverse (PowerSeries.expand 3 (by decide) (eulerProd K r hr)) at h1
  rwa [hexp] at h1

private lemma expand_three_ringInverse_eulerProd_pow (K : Type*) [Field K] (r : ℕ) (hr : 1 ≤ r)
    (m : ℕ) :
    PowerSeries.expand 3 (by decide) (Ring.inverse (eulerProd K r hr ^ m)) =
      Ring.inverse (eulerProd K (3 * r) (Nat.mul_pos (by decide) hr) ^ m) := by
  have hu := (isUnit_eulerProd K r hr).pow m
  have hexp := expand_eulerProd K (m := 3) (r := r) (by decide) hr
  have h1 := ringHom_apply_ringInverse_of_isUnit
    (PowerSeries.expand 3 (by decide) : K⟦X⟧ →ₐ[K] K⟦X⟧).toRingHom hu
  change PowerSeries.expand 3 (by decide) (Ring.inverse (eulerProd K r hr ^ m)) =
    Ring.inverse (PowerSeries.expand 3 (by decide) (eulerProd K r hr ^ m)) at h1
  rwa [map_pow, hexp] at h1

/-- **Keith's generating function in `K⸨X⸩`**: over any field $K$ and for $l, t \ge 1$,
$\sum_{n=0}^{\infty} RD^{l,t}(n) q^n = \frac{E_l(q) E_t(q)}{E_1(q) E_{lt}(q)}$. -/
theorem rdSeries_coe_eq_div (K : Type*) [Field K] {l t : ℕ} (hl : 1 ≤ l) (ht : 1 ≤ t) :
    ((rdSeries K l t : K⟦X⟧) : K⸨X⸩) =
      ((eulerProd K l hl : K⸨X⸩) * (eulerProd K t ht : K⸨X⸩)) /
        ((eulerProd K 1 : K⸨X⸩) *
          (eulerProd K (l * t) (Nat.mul_pos hl ht) : K⸨X⸩)) := by
  have hden := mul_ne_zero (coe_eulerProd_ne_zero K 1 (by decide))
    (coe_eulerProd_ne_zero K (l * t) (Nat.mul_pos hl ht))
  rw [eq_div_iff hden]
  simpa only [PowerSeries.coe_mul] using
    congrArg (HahnSeries.ofPowerSeries ℤ K) (rdSeries_mul_eulerProd K hl ht)

/-- **Generating function for $RD_k^{l,t}(n)$ in `K⸨X⸩`**: over any field $K$ and for $l, t \ge 1$,
$\sum_{n=0}^{\infty} RD_k^{l,t}(n) q^n = \left(\frac{E_l(q) E_t(q)}{E_1(q) E_{lt}(q)}\right)^k$. -/
theorem rdColoredSeries_coe_eq_div (K : Type*) [Field K] (k : ℕ) {l t : ℕ} (hl : 1 ≤ l)
    (ht : 1 ≤ t) :
    ((rdColoredSeries K k l t : K⟦X⟧) : K⸨X⸩) =
      (((eulerProd K l hl : K⸨X⸩) * (eulerProd K t ht : K⸨X⸩)) /
        ((eulerProd K 1 : K⸨X⸩) *
          (eulerProd K (l * t) (Nat.mul_pos hl ht) : K⸨X⸩))) ^ k := by
  rw [rdColoredSeries_eq_pow, PowerSeries.coe_pow, rdSeries_coe_eq_div K hl ht]

/-! ### 2. Huffing Matrix Expansion, Uniqueness, and Dissection Identities -/

private lemma inv_zetaMod_eq_eulerProd (K : Type*) [Field K] :
    (zetaMod K)⁻¹ =
      qVar K * (eulerProd K 9 : K⸨X⸩) ^ 3 /
        (eulerProd K 1 : K⸨X⸩) ^ 3 := by
  rw [zetaMod_def, eulerProd_one, eulerProd_def K 9 (by decide), inv_div]

private lemma inv_modularT_eq_eulerProd (K : Type*) [Field K] :
    (modularT K)⁻¹ =
      qVar K ^ 3 * (eulerProd K 9 : K⸨X⸩) ^ 12 /
        (eulerProd K 3 : K⸨X⸩) ^ 12 := by
  rw [modularT_def, eulerProd_def K 3 (by decide),
    eulerProd_def K 9 (by decide), inv_div]

private lemma suppThreeDvd_coe_eulerProd_of_dvd (K : Type*) [Field K] {r : ℕ} (hr : 1 ≤ r)
    (hdvd : 3 ∣ r) :
    SuppThreeDvd ((eulerProd K r hr : K⟦X⟧) : K⸨X⸩) := by
  rw [eulerProd_def K r hr]
  exact suppThreeDvd_coe_expand (Nat.one_le_iff_ne_zero.mp hr) hdvd _

/-- **Huffing matrix expansion of $H_3(\zeta^{-i})$**: over any field $K$ and for every $i \ge 1$,
$H_3(\zeta^{-i}) = \sum_{j=1}^i \frac{m_{i,j}}{T^j}$. -/
theorem huffingThree_inv_zetaMod_pow (K : Type*) [Field K] {i : ℕ} (hi : 1 ≤ i) :
    huffingThree ((zetaMod K)⁻¹ ^ i) =
      ∑ j ∈ Finset.Icc 1 i, (huffingMatrixM i j : K⸨X⸩) / (modularT K) ^ j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _ | _ | _ | _ | m
    · omega
    · rw [show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton, pow_one, pow_one,
        huffingMatrixM_one_one, Int.cast_ofNat, huffingThree_inv_zetaMod]
    · rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one,
        huffingMatrixM_two_one, huffingMatrixM_two_two,
        Int.cast_ofNat, Int.cast_ofNat, huffingThree_inv_zetaMod_sq]
    · rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), pow_one,
        huffingMatrixM_three_one, huffingMatrixM_three_two,
        huffingMatrixM_three_three, Int.cast_one, Int.cast_ofNat, Int.cast_ofNat,
        huffingThree_inv_zetaMod_cube, add_assoc]
    · have hrec := huffingThree_inv_zetaMod_zpow_rec K ((m + 4 : ℕ) : ℤ)
      have hz0 : (zetaMod K)⁻¹ ^ ((m + 4 : ℕ) : ℤ) = (zetaMod K)⁻¹ ^ (m + 4) :=
        zpow_natCast _ (m + 4)
      have hz1 : (zetaMod K)⁻¹ ^ (((m + 4 : ℕ) : ℤ) - 1) = (zetaMod K)⁻¹ ^ (m + 3) := by
        rw [show ((m + 4 : ℕ) : ℤ) - 1 = ((m + 3 : ℕ) : ℤ) by omega, zpow_natCast]
      have hz2 : (zetaMod K)⁻¹ ^ (((m + 4 : ℕ) : ℤ) - 2) = (zetaMod K)⁻¹ ^ (m + 2) := by
        rw [show ((m + 4 : ℕ) : ℤ) - 2 = ((m + 2 : ℕ) : ℤ) by omega, zpow_natCast]
      have hz3 : (zetaMod K)⁻¹ ^ (((m + 4 : ℕ) : ℤ) - 3) = (zetaMod K)⁻¹ ^ (m + 1) := by
        rw [show ((m + 4 : ℕ) : ℤ) - 3 = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      rw [hz0, hz1, hz2, hz3, ih (m + 3) (by omega) (by omega),
        ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)] at hrec
      have hext : ∀ k : ℕ, k ≤ m + 3 →
          (∑ l ∈ Finset.Icc 1 k, (huffingMatrixM k l : K⸨X⸩) / (modularT K) ^ l) =
            ∑ l ∈ Finset.Icc 1 (m + 3),
              (huffingMatrixM k l : K⸨X⸩) / (modularT K) ^ l := fun k hk ↦
        Finset.sum_subset (Finset.Icc_subset_Icc_right hk) fun l hl hlk ↦ by
          rw [Finset.mem_Icc] at hl hlk
          rw [huffingMatrixM_eq_zero_of_lt (by omega : k < l), Int.cast_zero, zero_div]
      rw [hext (m + 2) (by omega), hext (m + 1) (by omega), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum] at hrec
      rw [hrec, show Finset.Icc 1 (m + 4) = insert 1 (Finset.Icc 2 (m + 4)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp),
        huffingMatrixM_eq_zero_of_three_mul_lt (by omega : 3 * 1 < m + 4),
        Int.cast_zero, zero_div, zero_add]
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro _ _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro l hl
        rw [Finset.mem_Icc] at hl
        have hmrec := huffingMatrixM_rec (i := m + 4) (j := l + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hmrec
        rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
          show m + 4 - 3 = m + 1 by omega] at hmrec
        rw [hmrec, pow_succ]
        push_cast
        simp only [div_eq_mul_inv, mul_inv]
        ring

/-- **Uniqueness of the Huffing matrix entries $m_{i,j}$**: since $(T^{-1})^1, \dots, (T^{-1})^i$
have strictly increasing $q$-adic orders $3, 6, \dots, 3i$ in $\mathbb{Q}(\!(X)\!)$, the integer
coefficients in $H_3(\zeta^{-i}) = \sum_{j=1}^i c_j / T^j$ are uniquely determined as
$c_j = m_{i,j}$. -/
theorem eq_huffingMatrixM_of_huffingThree_inv_zetaMod_pow {i : ℕ} (hi : 1 ≤ i) {c : ℕ → ℤ}
    (hc : huffingThree ((zetaMod ℚ)⁻¹ ^ i) =
      ∑ j ∈ Finset.Icc 1 i, (c j : ℚ⸨X⸩) / (modularT ℚ) ^ j)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 i) : c j = huffingMatrixM i j := by
  set u : ℚ⸨X⸩ := (modularT ℚ)⁻¹
  have hu_ne : u ≠ 0 := inv_ne_zero (modularT_ne_zero ℚ)
  have hu_ord : u.order = 3 := order_modularT_inv ℚ
  have hdiff : ∑ k ∈ Finset.Icc 1 i,
      ((c k - huffingMatrixM i k : ℤ) : ℚ) • u ^ k = 0 := by
    have h0 : (∑ k ∈ Finset.Icc 1 i, (c k : ℚ⸨X⸩) / (modularT ℚ) ^ k) -
        (∑ k ∈ Finset.Icc 1 i, (huffingMatrixM i k : ℚ⸨X⸩) / (modularT ℚ) ^ k) = 0 := by
      rw [← hc, huffingThree_inv_zetaMod_pow ℚ hi, sub_self]
    rw [← Finset.sum_sub_distrib] at h0
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h0
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul, Int.cast_sub]
    simp only [u, div_eq_mul_inv, inv_pow, sub_mul]
  rw [Finset.mem_Icc] at hj
  suffices hd : ∀ m : ℕ, 1 ≤ m → m ≤ i → c m - huffingMatrixM i m = 0 by
    exact sub_eq_zero.mp (hd j hj.1 hj.2)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hmi
    have hcoeff := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff (3 * (m : ℤ))) hdiff
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single m] at hcoeff
    · have hum_ne : u ^ m ≠ 0 := pow_ne_zero m hu_ne
      have hum_ord : (u ^ m).order = 3 * (m : ℤ) := by
        rw [HahnSeries.order_pow, hu_ord, nsmul_eq_mul]; ring
      have hum_coeff_ne : (u ^ m).coeff (3 * (m : ℤ)) ≠ 0 := by
        rw [← hum_ord]
        exact HahnSeries.coeff_order_eq_zero.not.mpr hum_ne
      rcases mul_eq_zero.mp hcoeff with hc0 | hbad
      · exact Int.cast_eq_zero.mp hc0
      · exact absurd hbad hum_coeff_ne
    · intro k hk hkm
      rw [Finset.mem_Icc] at hk
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · rw [ih k hlt hk.1 (by omega), Int.cast_zero, zero_mul]
      · have huk_ord : (u ^ k).order = 3 * (k : ℤ) := by
          rw [HahnSeries.order_pow, hu_ord, nsmul_eq_mul]; ring
        have hlt_ord : 3 * (m : ℤ) < (u ^ k).order := by rw [huk_ord]; omega
        rw [HahnSeries.coeff_eq_zero_of_lt_order hlt_ord, mul_zero]
    · intro hm_not
      exact absurd (Finset.mem_Icc.mpr ⟨hm1, hmi⟩) hm_not

/-- **Shifted Huffing identity for $q^{i+1} E_3^{12i-6} / E_1^{12i-6}$**: over any field $K$ and
for every $i \ge 1$,
$$H_3\!\left(q^{i+1} \frac{E_3^{12i-6}}{E_1^{12i-6}}\right)
  = \sum_{j=1}^{3i-1} a_{i,j} \, q^{3j} \frac{E_9^{12j-6}}{E_3^{12j-6}}.$$ -/
theorem huffingThree_qVar_pow_add_one_mul_eulerProd_div (K : Type*) [Field K] {i : ℕ}
    (hi : 1 ≤ i) :
    huffingThree
        (qVar K ^ (i + 1) *
          (((eulerProd K 3 : K⸨X⸩) ^ (12 * i - 6)) /
            ((eulerProd K 1 : K⸨X⸩) ^ (12 * i - 6)))) =
      ∑ j ∈ Finset.Icc 1 (3 * i - 1),
        (huffingMatrixA i j : K⸨X⸩) *
          (qVar K ^ (3 * j) *
            (((eulerProd K 9 : K⸨X⸩) ^ (12 * j - 6)) /
              ((eulerProd K 3 : K⸨X⸩) ^ (12 * j - 6)))) := by
  set E1 : K⸨X⸩ := ((eulerProd K 1 : K⟦X⟧) : K⸨X⸩)
  set E3 : K⸨X⸩ := ((eulerProd K 3 : K⟦X⟧) : K⸨X⸩)
  set E9 : K⸨X⸩ := ((eulerProd K 9 : K⟦X⟧) : K⸨X⸩)
  have hq : qVar K ≠ 0 := qVar_ne_zero
  have hE1 : E1 ≠ 0 := coe_eulerProd_ne_zero K 1 (by decide)
  have hE3 : E3 ≠ 0 := coe_eulerProd_ne_zero K 3 (by decide)
  have hE9 : E9 ≠ 0 := coe_eulerProd_ne_zero K 9 (by decide)
  set g : K⸨X⸩ := (qVar K ^ (3 * (i - 1)))⁻¹ * (E3 ^ (12 * i - 6) / E9 ^ (12 * i - 6))
  have hg : SuppThreeDvd g :=
    (suppThreeDvd_qVar_pow_three_mul (i - 1)).inv.mul
      (((suppThreeDvd_coe_eulerProd_of_dvd K (by decide) (dvd_refl 3)).pow (12 * i - 6)).div
        ((suppThreeDvd_coe_eulerProd_of_dvd K (by decide) ⟨3, rfl⟩).pow (12 * i - 6)))
  have hLHS_rew : qVar K ^ (i + 1) * (E3 ^ (12 * i - 6) / E1 ^ (12 * i - 6)) =
      g * ((zetaMod K)⁻¹ ^ (4 * i - 2)) := by
    have hzeta : (zetaMod K)⁻¹ = qVar K * E9 ^ 3 / E1 ^ 3 := inv_zetaMod_eq_eulerProd K
    rw [hzeta, div_pow, mul_pow, ← pow_mul, ← pow_mul,
      show 3 * (4 * i - 2) = 12 * i - 6 by omega,
      show 4 * i - 2 = 3 * (i - 1) + (i + 1) by omega,
      pow_add (qVar K) (3 * (i - 1)) (i + 1)]
    dsimp only [g]
    field_simp
  rw [hLHS_rew, hg.huffingThree_mul_left,
    huffingThree_inv_zetaMod_pow K (by omega : 1 ≤ 4 * i - 2), Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left hi) fun k hk hki ↦ by
    rw [Finset.mem_Icc] at hk hki
    rw [huffingMatrixM_eq_zero_of_three_mul_lt (by omega : 3 * k < 4 * i - 2),
      Int.cast_zero, zero_div, mul_zero]]
  refine Finset.sum_nbij' (fun k ↦ k - i + 1) (fun j ↦ i + j - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    set j := k - i + 1
    have hj1 : 1 ≤ j := by omega
    have hk_eq : k = i + j - 1 := by omega
    rw [hk_eq, ← huffingMatrixA_of_one_le hi hj1]
    have hT : 1 / (modularT K) ^ (i + j - 1) =
        qVar K ^ (3 * (i + j - 1)) * E9 ^ (12 * (i + j - 1)) / E3 ^ (12 * (i + j - 1)) := by
      rw [one_div, ← inv_pow, inv_modularT_eq_eulerProd K, div_pow, mul_pow, ← pow_mul,
        ← pow_mul, ← pow_mul]
    have hmul_term : g * ((huffingMatrixA i j : K⸨X⸩) / (modularT K) ^ (i + j - 1)) =
        (huffingMatrixA i j : K⸨X⸩) * (g * (1 / (modularT K) ^ (i + j - 1))) := by ring
    rw [hmul_term, hT]
    congr 1
    rw [show 3 * (i + j - 1) = 3 * (i - 1) + 3 * j by omega,
      show 12 * (i + j - 1) = (12 * i - 6) + (12 * j - 6) by omega,
      pow_add, pow_add, pow_add]
    dsimp only [g]
    field_simp

/-- **Shifted Huffing identity for $q^{i-2} E_3^{12i-6} / E_1^{12i-6}$**: over any field $K$ and
for every $i \ge 1$ (with signed exponent $(i : \mathbb{Z}) - 2$ in $K(\!(X)\!)$),
$$H_3\!\left(q^{i-2} \frac{E_3^{12i-6}}{E_1^{12i-6}}\right)
  = \sum_{j=1}^{3i-1} a_{i,j} \, q^{3j-3} \frac{E_9^{12j-6}}{E_3^{12j-6}}.$$ -/
theorem huffingThree_qVar_zpow_sub_two_mul_eulerProd_div (K : Type*) [Field K] {i : ℕ}
    (hi : 1 ≤ i) :
    huffingThree
        (qVar K ^ ((i : ℤ) - 2) *
          (((eulerProd K 3 : K⸨X⸩) ^ (12 * i - 6)) /
            ((eulerProd K 1 : K⸨X⸩) ^ (12 * i - 6)))) =
      ∑ j ∈ Finset.Icc 1 (3 * i - 1),
        (huffingMatrixA i j : K⸨X⸩) *
          (qVar K ^ (3 * j - 3) *
            (((eulerProd K 9 : K⸨X⸩) ^ (12 * j - 6)) /
              ((eulerProd K 3 : K⸨X⸩) ^ (12 * j - 6)))) := by
  have hq : qVar K ≠ 0 := qVar_ne_zero
  have hq_shift : qVar K ^ ((i : ℤ) - 2) = (qVar K ^ 3)⁻¹ * qVar K ^ (i + 1) := by
    rw [← zpow_natCast (qVar K) 3, ← zpow_neg, ← zpow_natCast (qVar K) (i + 1), ← zpow_add₀ hq]
    congr 1; omega
  have h3 : SuppThreeDvd (qVar K ^ 3)⁻¹ := by
    simpa only [mul_one] using (suppThreeDvd_qVar_pow_three_mul (R := K) 1).inv
  rw [hq_shift, mul_assoc, h3.huffingThree_mul_left,
    huffingThree_qVar_pow_add_one_mul_eulerProd_div K hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hqj : qVar K ^ (3 * j) = qVar K ^ 3 * qVar K ^ (3 * j - 3) := by
    rw [← pow_add, show 3 + (3 * j - 3) = 3 * j by omega]
  rw [hqj]
  field_simp

/-- **Integral $(3, 1)$-dissection law for $X^{i-1} E_3^{3(4i-2)} E_1^{-3(4i-2)}$**: for every
$i \ge 1$, applying `PowerSeries.dissect 3 1` in $\mathbb{Z}\llbracket X \rrbracket$ transforms
$X^{i-1} E_3^{3(4i-2)} E_1^{-3(4i-2)}$ into the finite $\mathbb{Z}$-linear combination
$\sum_{j=1}^{3i-1} a_{i,j} X^{j-1} E_3^{3(4j-2)} E_1^{-3(4j-2)}$. -/
theorem dissect_three_one_X_pow_mul_eulerProd {i : ℕ} (hi : 1 ≤ i) :
    PowerSeries.dissect 3 1
        (PowerSeries.X ^ (i - 1) * eulerProd ℤ 3 ^ (3 * (4 * i - 2)) *
          Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * i - 2)))) =
      ∑ j ∈ Finset.Icc 1 (3 * i - 1),
        huffingMatrixA i j •
          (PowerSeries.X ^ (j - 1) * eulerProd ℤ 3 ^ (3 * (4 * j - 2)) *
            Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * j - 2)))) := by
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← PowerSeries.dissect_map]
  apply ofPowerSeries_expand_injective (m := 3) (by decide)
  dsimp only
  set Fℚ : ℕ → ℚ⟦X⟧ := fun r ↦
    PowerSeries.X ^ (r - 1) * eulerProd ℚ 3 ^ (3 * (4 * r - 2)) *
      Ring.inverse (eulerProd ℚ 1 ^ (3 * (4 * r - 2)))
  have hmap : ∀ r : ℕ,
      PowerSeries.map (Int.castRingHom ℚ)
        (PowerSeries.X ^ (r - 1) * eulerProd ℤ 3 ^ (3 * (4 * r - 2)) *
          Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * r - 2)))) = Fℚ r := fun r ↦ by
    simp only [Fℚ, map_mul, map_pow, PowerSeries.map_X, map_eulerProd,
      map_intCast_ringInverse_eulerProd_pow]
  rw [hmap i, ← huffingThree_qVar_inv_mul_coe]
  have hq : qVar ℚ ≠ 0 := qVar_ne_zero
  have hLHS_arg : (qVar ℚ)⁻¹ * (Fℚ i : ℚ⸨X⸩) =
      qVar ℚ ^ ((i : ℤ) - 2) *
        (((eulerProd ℚ 3 : ℚ⸨X⸩) ^ (12 * i - 6)) /
          ((eulerProd ℚ 1 : ℚ⸨X⸩) ^ (12 * i - 6))) := by
    dsimp only [Fℚ]
    rw [PowerSeries.coe_mul, PowerSeries.coe_mul, coe_X_pow, PowerSeries.coe_pow,
      coe_ringInverse_eulerProd_pow, show 3 * (4 * i - 2) = 12 * i - 6 by omega]
    have hqpow : (qVar ℚ)⁻¹ * qVar ℚ ^ (i - 1) =
        qVar ℚ ^ ((i : ℤ) - 2) := by
      rw [← zpow_neg_one, ← zpow_natCast _ (i - 1), ← zpow_add₀ hq]; congr 1; omega
    rw [← mul_assoc, ← mul_assoc, hqpow, mul_assoc, ← div_eq_mul_inv]
  rw [hLHS_arg, huffingThree_qVar_zpow_sub_two_mul_eulerProd_div ℚ hi,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [zsmul_eq_mul, map_mul, map_intCast, hmap j, map_mul, map_intCast, PowerSeries.coe_mul,
    map_intCast]
  congr 1
  dsimp only [Fℚ]
  have hinv3 := coe_ringInverse_eulerProd_pow ℚ 3 (by decide) (3 * (4 * j - 2))
  simp only [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
    expand_eulerProd ℚ (m := 3) (r := 3) (by decide) (by decide),
    expand_three_ringInverse_eulerProd_pow, HahnSeries.ofPowerSeries_X, ← qVar_def]
  rw [show (HahnSeries.ofPowerSeries ℤ ℚ)
        (Ring.inverse (eulerProd ℚ 3 (by decide) ^ (3 * (4 * j - 2))))
      = (((eulerProd ℚ 3 (by decide) : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (3 * (4 * j - 2)))⁻¹ from hinv3,
    show 3 * (j - 1) = 3 * j - 3 by omega,
    show 3 * (4 * j - 2) = 12 * j - 6 by omega, mul_assoc, ← div_eq_mul_inv]

/-! ### 3. Main Generating Functions and Congruences for $RD_3^{3,3}(n)$ and $RD_3^{3,27}(n)$ -/

private lemma dissect_three_one_linear_comb_eulerProd (N : ℕ) (v : ℕ → ℤ) :
    PowerSeries.dissect 3 1
        (∑ i ∈ Finset.Icc 1 N,
          v i • (PowerSeries.X ^ (i - 1) * eulerProd ℤ 3 ^ (3 * (4 * i - 2)) *
            Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * i - 2))))) =
      ∑ j ∈ Finset.Icc 1 (3 * N - 1),
        (∑ i ∈ Finset.Icc 1 N, v i * huffingMatrixA i j) •
          (PowerSeries.X ^ (j - 1) * eulerProd ℤ 3 ^ (3 * (4 * j - 2)) *
            Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * j - 2)))) := by
  set F : ℕ → ℤ⟦X⟧ := fun r ↦
    PowerSeries.X ^ (r - 1) * eulerProd ℤ 3 ^ (3 * (4 * r - 2)) *
      Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * r - 2)))
  have hdissect_sum : ∀ s : Finset ℕ, ∀ g : ℕ → ℤ⟦X⟧,
      PowerSeries.dissect 3 1 (∑ x ∈ s, g x) = ∑ x ∈ s, PowerSeries.dissect 3 1 (g x) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PowerSeries.dissect_add, ih, Finset.sum_insert ha]
  rw [hdissect_sum]
  have hstep : ∑ i ∈ Finset.Icc 1 N, PowerSeries.dissect 3 1 (v i • F i) =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (3 * N - 1),
        (v i * huffingMatrixA i j) • F j := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hzsmul : ∀ c : ℤ, ∀ f : ℤ⟦X⟧,
        PowerSeries.dissect 3 1 (c • f) = c • PowerSeries.dissect 3 1 f := fun c f ↦ by
      ext n; simp [PowerSeries.coeff_dissect]
    rw [hzsmul, dissect_three_one_X_pow_mul_eulerProd hi.1, Finset.smul_sum]
    rw [Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 3 * i - 1 ≤ 3 * N - 1))
      fun j hj hji ↦ by
        rw [Finset.mem_Icc] at hj hji
        rw [huffingMatrixA_eq_zero_of_gt hi.1 (by omega), zero_smul, smul_zero]]
    exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  rw [hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul).symm

private lemma laurent_sum_of_int_generating (K : Type*) [Field K] {N : ℕ} (a : ℕ → ℕ)
    (v : ℕ → ℤ)
    (hgen : (PowerSeries.mk fun n ↦ (a n : ℤ)) =
      ∑ i ∈ Finset.Icc 1 N,
        v i • (PowerSeries.X ^ (i - 1) * eulerProd ℤ 3 ^ (3 * (4 * i - 2)) *
          Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * i - 2))))) :
    (((PowerSeries.mk fun n ↦ (a n : K)) : K⟦X⟧) : K⸨X⸩) =
      ∑ i ∈ Finset.Icc 1 N,
        (v i : K⸨X⸩) *
          (qVar K ^ (i - 1) *
            (((eulerProd K 3 : K⸨X⸩) ^ (3 * (4 * i - 2))) /
              ((eulerProd K 1 : K⸨X⸩) ^ (3 * (4 * i - 2))))) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom K)) hgen
  have hLHS : PowerSeries.map (Int.castRingHom K) (PowerSeries.mk fun n ↦ (a n : ℤ)) =
      PowerSeries.mk fun n ↦ (a n : K) := by
    ext n; simp
  rw [hLHS, map_sum] at hmap
  have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hmap
  rw [map_sum] at hcoe
  refine hcoe.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hinv := coe_ringInverse_eulerProd_pow K 1 (by decide) (3 * (4 * i - 2))
  simp only [zsmul_eq_mul, map_mul, map_pow, map_intCast, PowerSeries.map_X,
    map_eulerProd, map_intCast_ringInverse_eulerProd_pow,
    HahnSeries.ofPowerSeries_X, ← qVar_def]
  rw [hinv, mul_assoc, ← div_eq_mul_inv]

private lemma constantCoeff_ringInverse_eulerProd_pow (r : ℕ) (hr : 1 ≤ r) (m : ℕ) :
    PowerSeries.constantCoeff (Ring.inverse (eulerProd ℤ r hr ^ m)) = 1 := by
  have hu := (isUnit_eulerProd ℤ r hr).pow m
  simpa [constantCoeff_eulerProd] using
    congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hu)

private lemma series_mod_eq_zero_of_dvd_coeffVec {M N : ℕ} (a : ℕ → ℕ) (v : ℕ → ℤ)
    (F : ℕ → ℤ⟦X⟧)
    (hgen : (PowerSeries.mk fun n ↦ (a n : ℤ)) = ∑ i ∈ Finset.Icc 1 N, v i • F i)
    (hdvd : ∀ i ∈ Finset.Icc 1 N, (M : ℤ) ∣ v i) :
    (PowerSeries.mk fun n ↦ (a n : ZMod M)) = 0 := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom (ZMod M))) hgen
  have hLHS : PowerSeries.map (Int.castRingHom (ZMod M)) (PowerSeries.mk fun n ↦ (a n : ℤ)) =
      PowerSeries.mk fun n ↦ (a n : ZMod M) := by
    ext n; simp
  rw [hLHS, map_sum] at hmap
  rw [hmap]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [zsmul_eq_mul, map_mul, map_intCast, ← map_intCast (PowerSeries.C : ZMod M →+* (ZMod M)⟦X⟧),
    (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) M).mpr (hdvd i hi), map_zero, zero_mul]

/-- **Ramanujan-type $(3, 3)$-partition generating function at $3n + 2$ in $\mathbb{Z}\llbracket X
\rrbracket$**: $\sum_{n=0}^{\infty} RD_3^{3,3}(3n + 2) X^n = 9 E_3^6 E_1^{-6}$. -/
theorem rdColored_three_three_three_mul_add_two :
    (PowerSeries.mk fun n ↦ (rdColored 3 3 3 (3 * n + 2) : ℤ)) =
      9 * (eulerProd ℤ 3 ^ 6 * Ring.inverse (eulerProd ℤ 1 ^ 6)) := by
  have hdis : (PowerSeries.mk fun n ↦ (rdColored 3 3 3 (3 * n + 2) : ℤ)) =
      PowerSeries.dissect 3 2 (rdColoredSeries ℤ 3 3 3) := by
    ext n; simp
  rw [hdis]
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← PowerSeries.dissect_map, map_rdColoredSeries]
  apply ofPowerSeries_expand_injective (m := 3) (by decide)
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 3 (qVar_ne_zero (R := ℚ)))
  rw [← huffingThree_qVar_mul_coe,
    rdColoredSeries_coe_eq_div ℚ 3 (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)]
  set E1 : ℚ⸨X⸩ := ((eulerProd ℚ 1 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E3 : ℚ⸨X⸩ := ((eulerProd ℚ 3 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E9 : ℚ⸨X⸩ := ((eulerProd ℚ 9 : ℚ⟦X⟧) : ℚ⸨X⸩)
  have hq : qVar ℚ ≠ 0 := qVar_ne_zero
  have hE1 : E1 ≠ 0 := coe_eulerProd_ne_zero ℚ 1 (by decide)
  have hE3 : E3 ≠ 0 := coe_eulerProd_ne_zero ℚ 3 (by decide)
  have hE9 : E9 ≠ 0 := coe_eulerProd_ne_zero ℚ 9 (by decide)
  have hzeta : (zetaMod ℚ)⁻¹ = qVar ℚ * E9 ^ 3 / E1 ^ 3 :=
    inv_zetaMod_eq_eulerProd ℚ
  have hT : (modularT ℚ)⁻¹ = qVar ℚ ^ 3 * E9 ^ 12 / E3 ^ 12 :=
    inv_modularT_eq_eulerProd ℚ
  have hLHS : qVar ℚ * ((E3 * E3) / (E1 * E9)) ^ 3 =
      (E3 ^ 6 / E9 ^ 6) * (zetaMod ℚ)⁻¹ := by
    rw [hzeta]; field_simp
  have hg : SuppThreeDvd (E3 ^ 6 / E9 ^ 6) :=
    ((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) (dvd_refl 3)).pow 6).div
      ((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) ⟨3, rfl⟩).pow 6)
  rw [hLHS, hg.huffingThree_mul_left, huffingThree_inv_zetaMod ℚ,
    show (9 : ℚ⸨X⸩) / modularT ℚ = 9 * (modularT ℚ)⁻¹ from
      div_eq_mul_inv _ _, hT]
  have hinv3 := coe_ringInverse_eulerProd_pow ℚ 3 (by decide) 6
  simp only [map_mul, map_ofNat, map_pow, map_eulerProd,
    map_intCast_ringInverse_eulerProd_pow,
    expand_eulerProd ℚ (m := 3) (r := 3) (by decide) (by decide),
    expand_three_ringInverse_eulerProd_pow]
  rw [show (HahnSeries.ofPowerSeries ℤ ℚ) (Ring.inverse (eulerProd ℚ 3 (by decide) ^ 6))
      = (E3 ^ 6)⁻¹ from hinv3]
  change (E3 ^ 6 / E9 ^ 6) * (9 * (qVar ℚ ^ 3 * E9 ^ 12 / E3 ^ 12)) =
    qVar ℚ ^ 3 * (9 * (E9 ^ 6 * (E3 ^ 6)⁻¹))
  field_simp

/-- **Laurent-series form of the $(3, 3)$-partition generating function at $3n + 2$**: over any
field $K$, $\sum_{n=0}^{\infty} RD_3^{3,3}(3n + 2) q^n = 9 \frac{E_3(q)^6}{E_1(q)^6}$. -/
theorem rdColored_three_three_three_mul_add_two_laurent (K : Type*) [Field K] :
    (((PowerSeries.mk fun n ↦ (rdColored 3 3 3 (3 * n + 2) : K)) : K⟦X⟧) : K⸨X⸩) =
      9 * (((eulerProd K 3 : K⸨X⸩) ^ 6) /
        ((eulerProd K 1 : K⸨X⸩) ^ 6)) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom K))
    rdColored_three_three_three_mul_add_two
  have hLHS : PowerSeries.map (Int.castRingHom K)
      (PowerSeries.mk fun n ↦ (rdColored 3 3 3 (3 * n + 2) : ℤ)) =
      PowerSeries.mk fun n ↦ (rdColored 3 3 3 (3 * n + 2) : K) := by
    ext n; simp
  rw [hLHS] at hmap
  have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hmap
  have hinv := coe_ringInverse_eulerProd_pow K 1 (by decide) 6
  simp only [map_mul, map_ofNat, map_pow, map_eulerProd,
    map_intCast_ringInverse_eulerProd_pow] at hcoe
  rw [hcoe, hinv, ← div_eq_mul_inv]

/-- **Generating function for $RD_3^{3,3}(3^k n + (3^k + 1)/2)$ in $\mathbb{Z}\llbracket X
\rrbracket$**: for every $k \ge 1$,
$$\sum_{n=0}^{\infty} RD_3^{3,3}\!\left(3^k n + \frac{3^k + 1}{2}\right) X^n
  = \sum_{i=1}^{(3^{k-1}+1)/2} x_{k,i} X^{i-1} E_3^{3(4i-2)} E_1^{-3(4i-2)}.$$ -/
theorem rdColored_three_three_generating {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.mk fun n ↦ (rdColored 3 3 3 (3 ^ k * n + (3 ^ k + 1) / 2) : ℤ)) =
      ∑ i ∈ Finset.Icc 1 ((3 ^ (k - 1) + 1) / 2),
        coeffVecX k i •
          (PowerSeries.X ^ (i - 1) * eulerProd ℤ 3 ^ (3 * (4 * i - 2)) *
            Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * i - 2)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, pow_one,
      show (1 + 1) / 2 = 1 by decide, show (3 + 1) / 2 = 2 by decide,
      show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton, one_mul,
      coeffVecX_one_one, show 3 * (4 * 1 - 2) = 6 by decide]
    rw [rdColored_three_three_three_mul_add_two, zsmul_eq_mul, Int.cast_ofNat]
  | succ m ih =>
    have htwo : ∀ r : ℕ, 2 * ((3 ^ r + 1) / 2) = 3 ^ r + 1 := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ihr =>
        have hp : 3 ^ (r + 1) = 3 * 3 ^ r := by ring
        omega
    have hstep_series :
        (PowerSeries.mk fun n ↦
          (rdColored 3 3 3 (3 ^ (m + 2) * n + (3 ^ (m + 2) + 1) / 2) : ℤ)) =
        PowerSeries.dissect 3 1
          (PowerSeries.mk fun n ↦
            (rdColored 3 3 3 (3 ^ (m + 1) * n + (3 ^ (m + 1) + 1) / 2) : ℤ)) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_dissect, PowerSeries.coeff_mk]
      have h1 := htwo (m + 1)
      have h2 := htwo (m + 2)
      have hp1 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
      have hp2 : 3 ^ (m + 1) * (3 * n + 1) = 3 ^ (m + 2) * n + 3 ^ (m + 1) := by ring
      congr 2; omega
    have hbound : 3 * ((3 ^ m + 1) / 2) - 1 = (3 ^ (m + 1) + 1) / 2 := by
      have h1 := htwo m
      have h2 := htwo (m + 1)
      have hp : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      omega
    rw [hstep_series, ih, dissect_three_one_linear_comb_eulerProd, Nat.add_sub_cancel, hbound]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrec := coeffVecX_succ_eq_sum_Icc (k := m + 1) (by omega) j
    rw [Nat.add_sub_cancel] at hrec
    rw [← hrec]

/-- **Laurent-series generating function for $RD_3^{3,3}(3^k n + (3^k + 1)/2)$**: over any field
$K$ and for every $k \ge 1$,
$$\sum_{n=0}^{\infty} RD_3^{3,3}\!\left(3^k n + \frac{3^k + 1}{2}\right) q^n
  = \sum_{i=1}^{(3^{k-1}+1)/2} x_{k,i} \, q^{i-1} \frac{E_3(q)^{3(4i-2)}}{E_1(q)^{3(4i-2)}}.$$ -/
theorem rdColored_three_three_generating_laurent (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    (((PowerSeries.mk fun n ↦ (rdColored 3 3 3 (3 ^ k * n + (3 ^ k + 1) / 2) : K)) :
        K⟦X⟧) : K⸨X⸩) =
      ∑ i ∈ Finset.Icc 1 ((3 ^ (k - 1) + 1) / 2),
        (coeffVecX k i : K⸨X⸩) *
          (qVar K ^ (i - 1) *
            (((eulerProd K 3 : K⸨X⸩) ^ (3 * (4 * i - 2))) /
              ((eulerProd K 1 : K⸨X⸩) ^ (3 * (4 * i - 2))))) :=
  laurent_sum_of_int_generating K _ _ (rdColored_three_three_generating hk)

/-- **Ramanujan-type $(3, 3)$-partition generating function at $9n + 5$ in $\mathbb{Z}\llbracket X
\rrbracket$**: $\sum_{n=0}^{\infty} RD_3^{3,3}(9n + 5) X^n = 54 E_3^6 E_1^{-6} + 2187 X E_3^{18}
E_1^{-18}$. -/
theorem rdColored_three_three_nine_mul_add_five :
    (PowerSeries.mk fun n ↦ (rdColored 3 3 3 (9 * n + 5) : ℤ)) =
      54 * (eulerProd ℤ 3 ^ 6 * Ring.inverse (eulerProd ℤ 1 ^ 6)) +
        2187 * PowerSeries.X *
          (eulerProd ℤ 3 ^ 18 * Ring.inverse (eulerProd ℤ 1 ^ 18)) := by
  have h2 := rdColored_three_three_generating (k := 2) (by decide)
  simp only [show (3 : ℕ) ^ 2 = 9 by decide, show (9 + 1) / 2 = 5 by decide,
    show 2 - 1 = 1 by decide, pow_one, show (3 + 1) / 2 = 2 by decide,
    show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), coeffVecX_two_one,
    coeffVecX_two_two, Nat.sub_self, pow_zero, one_mul,
    show 3 * (4 * 1 - 2) = 6 by decide, show 3 * (4 * 2 - 2) = 18 by decide] at h2
  rw [h2, zsmul_eq_mul, zsmul_eq_mul, Int.cast_ofNat, Int.cast_ofNat]
  ring

/-- **Laurent-series form of the $(3, 3)$-partition generating function at $9n + 5$**: over any
field $K$, $\sum_{n=0}^{\infty} RD_3^{3,3}(9n + 5) q^n = 54 \frac{E_3(q)^6}{E_1(q)^6} + 2187 q
\frac{E_3(q)^{18}}{E_1(q)^{18}}$. -/
theorem rdColored_three_three_nine_mul_add_five_laurent (K : Type*) [Field K] :
    (((PowerSeries.mk fun n ↦ (rdColored 3 3 3 (9 * n + 5) : K)) : K⟦X⟧) : K⸨X⸩) =
      54 * (((eulerProd K 3 : K⸨X⸩) ^ 6) /
          ((eulerProd K 1 : K⸨X⸩) ^ 6)) +
        2187 * qVar K *
          (((eulerProd K 3 : K⸨X⸩) ^ 18) /
            ((eulerProd K 1 : K⸨X⸩) ^ 18)) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom K))
    rdColored_three_three_nine_mul_add_five
  have hLHS : PowerSeries.map (Int.castRingHom K)
      (PowerSeries.mk fun n ↦ (rdColored 3 3 3 (9 * n + 5) : ℤ)) =
      PowerSeries.mk fun n ↦ (rdColored 3 3 3 (9 * n + 5) : K) := by
    ext n; simp
  rw [hLHS] at hmap
  have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hmap
  have hinv6 := coe_ringInverse_eulerProd_pow K 1 (by decide) 6
  have hinv18 := coe_ringInverse_eulerProd_pow K 1 (by decide) 18
  simp only [map_add, map_mul, map_ofNat, map_pow, PowerSeries.map_X, map_eulerProd,
    map_intCast_ringInverse_eulerProd_pow, HahnSeries.ofPowerSeries_X,
    ← qVar_def] at hcoe
  rw [hcoe, hinv6, hinv18, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- **Power-series congruence modulo $3^{k+1}$ for $RD_3^{3,3}(3^k n + (3^k + 1)/2)$**: for every
$k \ge 1$, the generating series vanishes identically in
$(\mathbb{Z} / 3^{k+1}\mathbb{Z})\llbracket X \rrbracket$. -/
theorem rdColored_three_three_series_mod_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.mk fun n ↦
      (rdColored 3 3 3 (3 ^ k * n + (3 ^ k + 1) / 2) : ZMod (3 ^ (k + 1)))) = 0 := by
  refine series_mod_eq_zero_of_dvd_coeffVec _ _ _ (rdColored_three_three_generating hk)
    fun i hi ↦ ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact three_pow_dvd_coeffVecX hk (Finset.mem_Icc.mp hi).1

/-- **Power-of-$3$ divisibility for $RD_3^{3,3}(3^k n + (3^k + 1)/2)$**: for every $k \ge 1$ and
$n \ge 0$, $3^{k+1} \mid RD_3^{3,3}(3^k n + (3^k + 1)/2)$. -/
theorem three_pow_dvd_rdColored_three_three {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    3 ^ (k + 1) ∣ rdColored 3 3 3 (3 ^ k * n + (3 ^ k + 1) / 2) := by
  have hc := congrArg (PowerSeries.coeff n) (rdColored_three_three_series_mod_eq_zero hk)
  rw [PowerSeries.coeff_mk, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

/-- **Infinite family of congruences modulo $3^{k+1}$ for $RD_3^{3,3}$**: for every $k \ge 1$ and
$n \ge 0$, $RD_3^{3,3}(3^k n + (3^k + 1)/2) \equiv 0 \pmod{3^{k+1}}$. -/
theorem rdColored_three_three_modEq_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    rdColored 3 3 3 (3 ^ k * n + (3 ^ k + 1) / 2) ≡ 0 [MOD 3 ^ (k + 1)] :=
  Nat.modEq_zero_iff_dvd.mpr (three_pow_dvd_rdColored_three_three hk n)

/-- **Generating function for $RD_3^{3,27}(3n + 2)$ in $\mathbb{Z}\llbracket X \rrbracket$**:
$\sum_{n=0}^{\infty} RD_3^{3,27}(3n + 2) X^n = 9 (E_3 E_1^{-1})^9 (E_9 E_{27}^{-1})^3$. -/
theorem rdColored_three_twentySeven_three_mul_add_two :
    (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 * n + 2) : ℤ)) =
      9 * (eulerProd ℤ 3 * Ring.inverse (eulerProd ℤ 1)) ^ 9 *
        (eulerProd ℤ 9 * Ring.inverse (eulerProd ℤ 27)) ^ 3 := by
  have hdis : (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 * n + 2) : ℤ)) =
      PowerSeries.dissect 3 2 (rdColoredSeries ℤ 3 3 27) := by
    ext n; simp
  rw [hdis]
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← PowerSeries.dissect_map, map_rdColoredSeries]
  apply ofPowerSeries_expand_injective (m := 3) (by decide)
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 3 (qVar_ne_zero (R := ℚ)))
  rw [← huffingThree_qVar_mul_coe,
    rdColoredSeries_coe_eq_div ℚ 3 (by decide : 1 ≤ 3) (by decide : 1 ≤ 27)]
  set E1 : ℚ⸨X⸩ := ((eulerProd ℚ 1 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E3 : ℚ⸨X⸩ := ((eulerProd ℚ 3 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E9 : ℚ⸨X⸩ := ((eulerProd ℚ 9 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E27 : ℚ⸨X⸩ := ((eulerProd ℚ 27 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E81 : ℚ⸨X⸩ := ((eulerProd ℚ 81 : ℚ⟦X⟧) : ℚ⸨X⸩)
  have hq : qVar ℚ ≠ 0 := qVar_ne_zero
  have hE1 : E1 ≠ 0 := coe_eulerProd_ne_zero ℚ 1 (by decide)
  have hE3 : E3 ≠ 0 := coe_eulerProd_ne_zero ℚ 3 (by decide)
  have hE9 : E9 ≠ 0 := coe_eulerProd_ne_zero ℚ 9 (by decide)
  have hE27 : E27 ≠ 0 := coe_eulerProd_ne_zero ℚ 27 (by decide)
  have hE81 : E81 ≠ 0 := coe_eulerProd_ne_zero ℚ 81 (by decide)
  have hzeta : (zetaMod ℚ)⁻¹ = qVar ℚ * E9 ^ 3 / E1 ^ 3 :=
    inv_zetaMod_eq_eulerProd ℚ
  have hT : (modularT ℚ)⁻¹ = qVar ℚ ^ 3 * E9 ^ 12 / E3 ^ 12 :=
    inv_modularT_eq_eulerProd ℚ
  have hLHS : qVar ℚ * ((E3 * E27) / (E1 * E81)) ^ 3 =
      ((E3 ^ 3 * E27 ^ 3) / (E9 ^ 3 * E81 ^ 3)) * (zetaMod ℚ)⁻¹ := by
    rw [hzeta]; field_simp
  have hg : SuppThreeDvd ((E3 ^ 3 * E27 ^ 3) / (E9 ^ 3 * E81 ^ 3)) :=
    (((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) (dvd_refl 3)).pow 3).mul
      ((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) ⟨9, rfl⟩).pow 3)).div
      ((((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) ⟨3, rfl⟩).pow 3)).mul
        ((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) ⟨27, rfl⟩).pow 3))
  rw [hLHS, hg.huffingThree_mul_left, huffingThree_inv_zetaMod ℚ,
    show (9 : ℚ⸨X⸩) / modularT ℚ = 9 * (modularT ℚ)⁻¹ from
      div_eq_mul_inv _ _, hT]
  have hinv3 := coe_ringInverse_eulerProd ℚ 3 (by decide)
  have hinv81 := coe_ringInverse_eulerProd ℚ 81 (by decide)
  simp only [map_mul, map_ofNat, map_pow, map_eulerProd,
    map_intCast_ringInverse_eulerProd,
    expand_eulerProd ℚ (m := 3) (r := 3) (by decide) (by decide),
    expand_eulerProd ℚ (m := 3) (r := 9) (by decide) (by decide),
    expand_three_ringInverse_eulerProd]
  rw [show (HahnSeries.ofPowerSeries ℤ ℚ) (Ring.inverse (eulerProd ℚ 3 (by decide)))
      = E3⁻¹ from hinv3,
    show (HahnSeries.ofPowerSeries ℤ ℚ) (Ring.inverse (eulerProd ℚ 81 (by decide)))
      = E81⁻¹ from hinv81]
  change ((E3 ^ 3 * E27 ^ 3) / (E9 ^ 3 * E81 ^ 3)) *
      (9 * (qVar ℚ ^ 3 * E9 ^ 12 / E3 ^ 12)) =
    qVar ℚ ^ 3 * (9 * (E9 * E3⁻¹) ^ 9 * (E27 * E81⁻¹) ^ 3)
  field_simp

/-- **Laurent-series generating function for $RD_3^{3,27}(3n + 2)$**: over any field $K$,
$\sum_{n=0}^{\infty} RD_3^{3,27}(3n + 2) q^n = 9 \left(\frac{E_3(q)}{E_1(q)}\right)^9
\left(\frac{E_9(q)}{E_{27}(q)}\right)^3$. -/
theorem rdColored_three_twentySeven_three_mul_add_two_laurent (K : Type*) [Field K] :
    (((PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 * n + 2) : K)) : K⟦X⟧) : K⸨X⸩) =
      9 * (((eulerProd K 3 : K⸨X⸩) / (eulerProd K 1 : K⸨X⸩)) ^ 9) *
        (((eulerProd K 9 : K⸨X⸩) / (eulerProd K 27 : K⸨X⸩)) ^ 3) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom K))
    rdColored_three_twentySeven_three_mul_add_two
  have hLHS : PowerSeries.map (Int.castRingHom K)
      (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 * n + 2) : ℤ)) =
      PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 * n + 2) : K) := by
    ext n; simp
  rw [hLHS] at hmap
  have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hmap
  have hinv1 := coe_ringInverse_eulerProd K 1 (by decide)
  have hinv27 := coe_ringInverse_eulerProd K 27 (by decide)
  simp only [map_mul, map_ofNat, map_pow, map_eulerProd,
    map_intCast_ringInverse_eulerProd] at hcoe
  rw [hcoe, hinv1, hinv27, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- **Generating function for $RD_3^{3,27}(9n + 2)$ in $\mathbb{Z}\llbracket X \rrbracket$**:
$\sum_{n=0}^{\infty} RD_3^{3,27}(9n + 2) X^n = \sum_{i=1}^3 y_{2,i} X^{i-1} (E_3^{3(4i-2)}
E_9^{-3(4i-2)}) (E_9^3 E_1^{-3})^{4i-3}$. -/
theorem rdColored_three_twentySeven_nine_mul_add_two :
    (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (9 * n + 2) : ℤ)) =
      ∑ i ∈ Finset.Icc 1 3,
        coeffVecY 2 i •
          (PowerSeries.X ^ (i - 1) *
            (eulerProd ℤ 3 ^ (3 * (4 * i - 2)) *
              Ring.inverse (eulerProd ℤ 9 ^ (3 * (4 * i - 2)))) *
            (eulerProd ℤ 9 ^ 3 *
              Ring.inverse (eulerProd ℤ 1 ^ 3)) ^ (4 * i - 3)) := by
  have hdis : (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (9 * n + 2) : ℤ)) =
      PowerSeries.dissect 3 0 (PowerSeries.mk fun m ↦ (rdColored 3 3 27 (3 * m + 2) : ℤ)) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_dissect, add_zero, PowerSeries.coeff_mk,
      show 3 * (3 * n) + 2 = 9 * n + 2 by ring]
  rw [hdis]
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← PowerSeries.dissect_map]
  have hmap_lhs : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun m ↦ (rdColored 3 3 27 (3 * m + 2) : ℤ)) =
      PowerSeries.mk fun m ↦ (rdColored 3 3 27 (3 * m + 2) : ℚ) := by
    ext m; simp
  rw [hmap_lhs]
  apply ofPowerSeries_expand_injective (m := 3) (by decide)
  dsimp only
  rw [← huffingThree_coe, rdColored_three_twentySeven_three_mul_add_two_laurent ℚ]
  set E1 : ℚ⸨X⸩ := ((eulerProd ℚ 1 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E3 : ℚ⸨X⸩ := ((eulerProd ℚ 3 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E9 : ℚ⸨X⸩ := ((eulerProd ℚ 9 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E27 : ℚ⸨X⸩ := ((eulerProd ℚ 27 : ℚ⟦X⟧) : ℚ⸨X⸩)
  have hq : qVar ℚ ≠ 0 := qVar_ne_zero
  have hE1 : E1 ≠ 0 := coe_eulerProd_ne_zero ℚ 1 (by decide)
  have hE3 : E3 ≠ 0 := coe_eulerProd_ne_zero ℚ 3 (by decide)
  have hE9 : E9 ≠ 0 := coe_eulerProd_ne_zero ℚ 9 (by decide)
  have hE27 : E27 ≠ 0 := coe_eulerProd_ne_zero ℚ 27 (by decide)
  have hzeta : (zetaMod ℚ)⁻¹ = qVar ℚ * E9 ^ 3 / E1 ^ 3 :=
    inv_zetaMod_eq_eulerProd ℚ
  set g : ℚ⸨X⸩ := 9 * (qVar ℚ ^ 3)⁻¹ * (E3 ^ 9 / (E9 ^ 6 * E27 ^ 3))
  have hg : SuppThreeDvd g :=
    ((suppThreeDvd_ofNat 9).mul
      (suppThreeDvd_qVar_pow_three_mul 1).inv).mul
      (((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) (dvd_refl 3)).pow 9).div
        (((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) ⟨3, rfl⟩).pow 6).mul
          ((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) ⟨9, rfl⟩).pow 3)))
  have hLHS : 9 * (E3 / E1) ^ 9 * (E9 / E27) ^ 3 = g * ((zetaMod ℚ)⁻¹ ^ 3) := by
    rw [hzeta]; dsimp only [g]; field_simp
  rw [hLHS, hg.huffingThree_mul_left,
    huffingThree_inv_zetaMod_pow ℚ (by decide : 1 ≤ 3), Finset.mul_sum,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hy2 : (9 : ℚ⸨X⸩) * (huffingMatrixM 3 i : ℚ⸨X⸩) = (coeffVecY 2 i : ℚ⸨X⸩) := by
    have hi123 : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi123 with rfl | rfl | rfl <;> norm_num
  have hT : 1 / (modularT ℚ) ^ i =
      qVar ℚ ^ (3 * i) * E9 ^ (12 * i) / E3 ^ (12 * i) := by
    rw [one_div, ← inv_pow, inv_modularT_eq_eulerProd ℚ, div_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul]
  have hLHS_i : g * ((huffingMatrixM 3 i : ℚ⸨X⸩) / (modularT ℚ) ^ i) =
      (coeffVecY 2 i : ℚ⸨X⸩) *
        ((qVar ℚ ^ 3)⁻¹ * (E3 ^ 9 / (E9 ^ 6 * E27 ^ 3)) *
          (1 / (modularT ℚ) ^ i)) := by
    rw [← hy2]; dsimp only [g]; ring
  rw [hLHS_i, hT, zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast, PowerSeries.coe_mul,
    map_intCast]
  congr 1
  have hinv27 := coe_ringInverse_eulerProd_pow ℚ 27 (by decide) (3 * (4 * i - 2))
  have hinv3 := coe_ringInverse_eulerProd_pow ℚ 3 (by decide) 3
  simp only [map_mul, map_pow, PowerSeries.map_X, map_eulerProd,
    map_intCast_ringInverse_eulerProd_pow, PowerSeries.expand_X, ← pow_mul,
    expand_eulerProd ℚ (m := 3) (r := 3) (by decide) (by decide),
    expand_eulerProd ℚ (m := 3) (r := 9) (by decide) (by decide),
    expand_three_ringInverse_eulerProd_pow,
    HahnSeries.ofPowerSeries_X, ← qVar_def]
  rw [show (HahnSeries.ofPowerSeries ℤ ℚ)
        (Ring.inverse (eulerProd ℚ 27 (by decide) ^ (3 * (4 * i - 2))))
      = (E27 ^ (3 * (4 * i - 2)))⁻¹ from hinv27,
    show (HahnSeries.ofPowerSeries ℤ ℚ)
        (Ring.inverse (eulerProd ℚ 3 (by decide) ^ 3))
      = (E3 ^ 3)⁻¹ from hinv3]
  change (qVar ℚ ^ 3)⁻¹ * (E3 ^ 9 / (E9 ^ 6 * E27 ^ 3)) *
      (qVar ℚ ^ (3 * i) * E9 ^ (12 * i) / E3 ^ (12 * i)) =
    qVar ℚ ^ (3 * (i - 1)) * (E9 ^ (3 * (4 * i - 2)) * (E27 ^ (3 * (4 * i - 2)))⁻¹) *
      (E27 ^ 3 * (E3 ^ 3)⁻¹) ^ (4 * i - 3)
  have hE9p : E9 ^ (12 * i) = E9 ^ 6 * E9 ^ (3 * (4 * i - 2)) := by
    rw [← pow_add, show 6 + 3 * (4 * i - 2) = 12 * i by omega]
  have hE3p : E3 ^ (12 * i) = E3 ^ 9 * E3 ^ (12 * i - 9) := by
    rw [← pow_add, show 9 + (12 * i - 9) = 12 * i by omega]
  have hE27p : E27 ^ (3 * (4 * i - 2)) = E27 ^ 3 * E27 ^ (12 * i - 9) := by
    rw [← pow_add, show 3 + (12 * i - 9) = 3 * (4 * i - 2) by omega]
  have h27_3 : (E27 ^ 3 * (E3 ^ 3)⁻¹) ^ (4 * i - 3) =
      E27 ^ (12 * i - 9) * (E3 ^ (12 * i - 9))⁻¹ := by
    rw [mul_pow, ← pow_mul, inv_pow, ← pow_mul, show 3 * (4 * i - 3) = 12 * i - 9 by omega]
  rw [show 3 * i = 3 + 3 * (i - 1) by omega, pow_add (qVar ℚ),
    hE9p, hE3p, hE27p, h27_3]
  field_simp

/-- **Laurent-series generating function for $RD_3^{3,27}(9n + 2)$**: over any field $K$,
$$\sum_{n=0}^{\infty} RD_3^{3,27}(9n + 2) q^n
  = \sum_{i=1}^3 y_{2,i} \, q^{i-1} \frac{E_3(q)^{3(4i-2)}}{E_9(q)^{3(4i-2)}}
    \left(\frac{E_9(q)^3}{E_1(q)^3}\right)^{4i-3}.$$ -/
theorem rdColored_three_twentySeven_nine_mul_add_two_laurent (K : Type*) [Field K] :
    (((PowerSeries.mk fun n ↦ (rdColored 3 3 27 (9 * n + 2) : K)) : K⟦X⟧) : K⸨X⸩) =
      ∑ i ∈ Finset.Icc 1 3,
        (coeffVecY 2 i : K⸨X⸩) *
          (qVar K ^ (i - 1) *
            (((eulerProd K 3 : K⸨X⸩) ^ (3 * (4 * i - 2))) /
              ((eulerProd K 9 : K⸨X⸩) ^ (3 * (4 * i - 2)))) *
            ((((eulerProd K 9 : K⸨X⸩) ^ 3) /
              ((eulerProd K 1 : K⸨X⸩) ^ 3)) ^ (4 * i - 3))) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom K))
    rdColored_three_twentySeven_nine_mul_add_two
  have hLHS : PowerSeries.map (Int.castRingHom K)
      (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (9 * n + 2) : ℤ)) =
      PowerSeries.mk fun n ↦ (rdColored 3 3 27 (9 * n + 2) : K) := by
    ext n; simp
  rw [hLHS, map_sum] at hmap
  have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hmap
  rw [map_sum] at hcoe
  refine hcoe.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast]
  congr 1
  have hinv9 := coe_ringInverse_eulerProd_pow K 9 (by decide) (3 * (4 * i - 2))
  have hinv1 := coe_ringInverse_eulerProd_pow K 1 (by decide) 3
  simp only [map_mul, map_pow, PowerSeries.map_X, map_eulerProd,
    map_intCast_ringInverse_eulerProd_pow, HahnSeries.ofPowerSeries_X, ← qVar_def]
  rw [hinv9, hinv1, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- **Power-series congruence modulo $9$ for $RD_3^{3,27}(3n + 2)$**: the generating series
$\sum_{n=0}^{\infty} RD_3^{3,27}(3n + 2) X^n$ vanishes identically in
$(\mathbb{Z} / 3^2 \mathbb{Z})\llbracket X \rrbracket$. -/
theorem rdColored_three_twentySeven_three_mul_add_two_series_mod_eq_zero :
    (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 * n + 2) : ZMod (3 ^ 2))) = 0 := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom (ZMod (3 ^ 2))))
    rdColored_three_twentySeven_three_mul_add_two
  have hLHS : PowerSeries.map (Int.castRingHom (ZMod (3 ^ 2)))
      (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 * n + 2) : ℤ)) =
      PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 * n + 2) : ZMod (3 ^ 2)) := by
    ext n; simp
  have h9 : (9 : (ZMod (3 ^ 2))⟦X⟧) = 0 := by
    rw [← Nat.cast_ofNat (n := 9),
      ← map_natCast (PowerSeries.C : ZMod (3 ^ 2) →+* (ZMod (3 ^ 2))⟦X⟧),
      (ZMod.natCast_eq_zero_iff 9 (3 ^ 2)).mpr (by decide), map_zero]
  rw [hLHS, map_mul, map_mul, map_ofNat, h9, zero_mul, zero_mul] at hmap
  exact hmap

/-- **Divisibility by $3^2$ for $RD_3^{3,27}(3n + 2)$**: for every $n \ge 0$,
$3^2 \mid RD_3^{3,27}(3n + 2)$. -/
theorem nine_dvd_rdColored_three_twentySeven_three_mul_add_two (n : ℕ) :
    3 ^ 2 ∣ rdColored 3 3 27 (3 * n + 2) := by
  have hc := congrArg (PowerSeries.coeff n)
    rdColored_three_twentySeven_three_mul_add_two_series_mod_eq_zero
  rw [PowerSeries.coeff_mk, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

/-- **Congruence modulo $3^2$ for $RD_3^{3,27}(3n + 2)$**: for every $n \ge 0$,
$RD_3^{3,27}(3n + 2) \equiv 0 \pmod{3^2}$. -/
theorem rdColored_three_twentySeven_three_mul_add_two_modEq_zero (n : ℕ) :
    rdColored 3 3 27 (3 * n + 2) ≡ 0 [MOD 3 ^ 2] :=
  Nat.modEq_zero_iff_dvd.mpr (nine_dvd_rdColored_three_twentySeven_three_mul_add_two n)

private lemma rdColored_three_twentySeven_generating_three :
    (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (27 * n + 20) : ℤ)) =
      ∑ j ∈ Finset.Icc 1 7,
        coeffVecY 3 j •
          (PowerSeries.X ^ (j - 1) * eulerProd ℤ 3 ^ (3 * (4 * j - 2)) *
            Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * j - 2)))) := by
  have hdis : (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (27 * n + 20) : ℤ)) =
      PowerSeries.dissect 3 2 (PowerSeries.mk fun m ↦ (rdColored 3 3 27 (9 * m + 2) : ℤ)) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_dissect, PowerSeries.coeff_mk,
      show 9 * (3 * n + 2) + 2 = 27 * n + 20 by ring]
  rw [hdis]
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← PowerSeries.dissect_map]
  have hmap_lhs : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun m ↦ (rdColored 3 3 27 (9 * m + 2) : ℤ)) =
      PowerSeries.mk fun m ↦ (rdColored 3 3 27 (9 * m + 2) : ℚ) := by
    ext m; simp
  rw [hmap_lhs]
  apply ofPowerSeries_expand_injective (m := 3) (by decide)
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 3 (qVar_ne_zero (R := ℚ)))
  rw [← huffingThree_qVar_mul_coe,
    rdColored_three_twentySeven_nine_mul_add_two_laurent ℚ, Finset.mul_sum, map_sum]
  set E1 : ℚ⸨X⸩ := ((eulerProd ℚ 1 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E3 : ℚ⸨X⸩ := ((eulerProd ℚ 3 : ℚ⟦X⟧) : ℚ⸨X⸩)
  set E9 : ℚ⸨X⸩ := ((eulerProd ℚ 9 : ℚ⟦X⟧) : ℚ⸨X⸩)
  have hq : qVar ℚ ≠ 0 := qVar_ne_zero
  have hE1 : E1 ≠ 0 := coe_eulerProd_ne_zero ℚ 1 (by decide)
  have hE3 : E3 ≠ 0 := coe_eulerProd_ne_zero ℚ 3 (by decide)
  have hE9 : E9 ≠ 0 := coe_eulerProd_ne_zero ℚ 9 (by decide)
  have hzeta : (zetaMod ℚ)⁻¹ = qVar ℚ * E9 ^ 3 / E1 ^ 3 :=
    inv_zetaMod_eq_eulerProd ℚ
  have hterm : ∀ i ∈ Finset.Icc 1 3,
      huffingThree
          (qVar ℚ *
            ((coeffVecY 2 i : ℚ⸨X⸩) *
              (qVar ℚ ^ (i - 1) * (E3 ^ (3 * (4 * i - 2)) / E9 ^ (3 * (4 * i - 2))) *
                ((E9 ^ 3 / E1 ^ 3) ^ (4 * i - 3))))) =
        ∑ j ∈ Finset.Icc 1 7,
          ((coeffVecY 2 i * huffingMatrixB i j : ℤ) : ℚ⸨X⸩) *
            (qVar ℚ ^ 3 *
              (qVar ℚ ^ (3 * (j - 1)) *
                (E9 ^ (12 * j - 6) / E3 ^ (12 * j - 6)))) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    set g : ℚ⸨X⸩ := (coeffVecY 2 i : ℚ⸨X⸩) * (qVar ℚ ^ (3 * (i - 1)))⁻¹ *
      (E3 ^ (12 * i - 6) / E9 ^ (12 * i - 6))
    have hg : SuppThreeDvd g :=
      ((suppThreeDvd_intCast _).mul
        (suppThreeDvd_qVar_pow_three_mul (i - 1)).inv).mul
        (((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide)
          (dvd_refl 3)).pow _).div
          ((suppThreeDvd_coe_eulerProd_of_dvd ℚ (by decide) ⟨3, rfl⟩).pow _))
    have hrew : qVar ℚ *
        ((coeffVecY 2 i : ℚ⸨X⸩) *
          (qVar ℚ ^ (i - 1) * (E3 ^ (3 * (4 * i - 2)) / E9 ^ (3 * (4 * i - 2))) *
            ((E9 ^ 3 / E1 ^ 3) ^ (4 * i - 3)))) =
        g * ((zetaMod ℚ)⁻¹ ^ (4 * i - 3)) := by
      have hzpow : (zetaMod ℚ)⁻¹ ^ (4 * i - 3) =
          qVar ℚ ^ (4 * i - 3) * (E9 ^ 3) ^ (4 * i - 3) /
            (E1 ^ 3) ^ (4 * i - 3) := by
        rw [hzeta, div_pow, mul_pow]
      rw [hzpow, div_pow (E9 ^ 3),
        show 3 * (4 * i - 2) = 12 * i - 6 by omega,
        show 4 * i - 3 = 3 * (i - 1) + (1 + (i - 1)) by omega,
        pow_add (qVar ℚ) (3 * (i - 1)) (1 + (i - 1)),
        pow_add (qVar ℚ) 1 (i - 1), pow_one]
      dsimp only [g]
      field_simp
    rw [hrew, hg.huffingThree_mul_left,
      huffingThree_inv_zetaMod_pow ℚ (by omega : 1 ≤ 4 * i - 3), Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left hi.1) fun k hk hki ↦ by
      rw [Finset.mem_Icc] at hk hki
      rw [huffingMatrixM_eq_zero_of_three_mul_lt (by omega : 3 * k < 4 * i - 3),
        Int.cast_zero, zero_div, mul_zero]]
    have hbij : (∑ k ∈ Finset.Icc i (4 * i - 3),
        g * ((huffingMatrixM (4 * i - 3) k : ℚ⸨X⸩) / (modularT ℚ) ^ k)) =
        ∑ j ∈ Finset.Icc 1 (3 * i - 2),
          ((coeffVecY 2 i * huffingMatrixB i j : ℤ) : ℚ⸨X⸩) *
            (qVar ℚ ^ 3 *
              (qVar ℚ ^ (3 * (j - 1)) *
                (E9 ^ (12 * j - 6) / E3 ^ (12 * j - 6)))) := by
      refine Finset.sum_nbij' (fun k ↦ k - i + 1) (fun j ↦ i + j - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        set j := k - i + 1
        have hj1 : 1 ≤ j := by omega
        have hk_eq : k = i + j - 1 := by omega
        rw [hk_eq, ← huffingMatrixB_of_one_le hi.1 hj1, Int.cast_mul]
        have hT : 1 / (modularT ℚ) ^ (i + j - 1) =
            qVar ℚ ^ (3 * (i + j - 1)) * E9 ^ (12 * (i + j - 1)) /
              E3 ^ (12 * (i + j - 1)) := by
          rw [one_div, ← inv_pow, inv_modularT_eq_eulerProd ℚ, div_pow, mul_pow,
            ← pow_mul, ← pow_mul, ← pow_mul]
        have hmul_j : g * ((huffingMatrixB i j : ℚ⸨X⸩) /
            (modularT ℚ) ^ (i + j - 1)) =
            ((coeffVecY 2 i : ℚ⸨X⸩) * (huffingMatrixB i j : ℚ⸨X⸩)) *
              ((qVar ℚ ^ (3 * (i - 1)))⁻¹ *
                (E3 ^ (12 * i - 6) / E9 ^ (12 * i - 6)) *
                (1 / (modularT ℚ) ^ (i + j - 1))) := by
          dsimp only [g]; ring
        rw [hmul_j, hT]
        congr 1
        rw [show 3 * (i + j - 1) = 3 * (i - 1) + (3 + 3 * (j - 1)) by omega,
          show 12 * (i + j - 1) = (12 * i - 6) + (12 * j - 6) by omega,
          pow_add, pow_add (qVar ℚ) 3 (3 * (j - 1)), pow_add, pow_add]
        field_simp
    rw [hbij]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 3 * i - 2 ≤ 7))
      fun j hj hji ↦ ?_
    rw [Finset.mem_Icc] at hj hji
    rw [huffingMatrixB_eq_zero_of_gt hi.1 (by omega), mul_zero, Int.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hsum_y : (∑ i ∈ Finset.Icc 1 3,
      ((coeffVecY 2 i * huffingMatrixB i j : ℤ) : ℚ⸨X⸩) *
        (qVar ℚ ^ 3 *
          (qVar ℚ ^ (3 * (j - 1)) * (E9 ^ (12 * j - 6) / E3 ^ (12 * j - 6))))) =
      qVar ℚ ^ 3 *
        ((coeffVecY 3 j : ℚ⸨X⸩) *
          (qVar ℚ ^ (3 * (j - 1)) * (E9 ^ (12 * j - 6) / E3 ^ (12 * j - 6)))) := by
    rw [← Finset.sum_mul, coeffVecY_three_eq_sum_Icc j, Int.cast_sum]; ring
  rw [hsum_y]
  congr 1
  rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast, PowerSeries.coe_mul, map_intCast]
  congr 1
  have hinv3 := coe_ringInverse_eulerProd_pow ℚ 3 (by decide) (3 * (4 * j - 2))
  simp only [map_mul, map_pow, PowerSeries.map_X, map_eulerProd,
    map_intCast_ringInverse_eulerProd_pow, PowerSeries.expand_X, ← pow_mul,
    expand_eulerProd ℚ (m := 3) (r := 3) (by decide) (by decide),
    expand_three_ringInverse_eulerProd_pow,
    HahnSeries.ofPowerSeries_X, ← qVar_def]
  rw [show (HahnSeries.ofPowerSeries ℤ ℚ)
        (Ring.inverse (eulerProd ℚ 3 (by decide) ^ (3 * (4 * j - 2))))
      = (E3 ^ (3 * (4 * j - 2)))⁻¹ from hinv3,
    show 3 * (4 * j - 2) = 12 * j - 6 by omega]
  change qVar ℚ ^ (3 * (j - 1)) * (E9 ^ (12 * j - 6) / E3 ^ (12 * j - 6)) =
    qVar ℚ ^ (3 * (j - 1)) * E9 ^ (12 * j - 6) * (E3 ^ (12 * j - 6))⁻¹
  rw [mul_assoc, ← div_eq_mul_inv]

/-- **Generating function for $RD_3^{3,27}(3^k n + (3^k + 13)/2)$ in $\mathbb{Z}\llbracket X
\rrbracket$**: for every $k \ge 3$,
$$\sum_{n=0}^{\infty} RD_3^{3,27}\!\left(3^k n + \frac{3^k + 13}{2}\right) X^n
  = \sum_{i=1}^{(3^{k-3} \cdot 13 + 1)/2} y_{k,i} X^{i-1} E_3^{3(4i-2)} E_1^{-3(4i-2)}.$$ -/
theorem rdColored_three_twentySeven_generating {k : ℕ} (hk : 3 ≤ k) :
    (PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 ^ k * n + (3 ^ k + 13) / 2) : ℤ)) =
      ∑ i ∈ Finset.Icc 1 ((3 ^ (k - 3) * 13 + 1) / 2),
        coeffVecY k i •
          (PowerSeries.X ^ (i - 1) * eulerProd ℤ 3 ^ (3 * (4 * i - 2)) *
            Ring.inverse (eulerProd ℤ 1 ^ (3 * (4 * i - 2)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  clear hk
  induction m with
  | zero =>
    simpa only [Nat.zero_add, Nat.sub_self, pow_zero, one_mul,
      show (3 : ℕ) ^ 3 = 27 by decide, show (27 + 13) / 2 = 20 by decide,
      show (13 + 1) / 2 = 7 by decide] using rdColored_three_twentySeven_generating_three
  | succ m ih =>
    have htwo_shift : ∀ r : ℕ, 2 * ((3 ^ r + 13) / 2) = 3 ^ r + 13 := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ihr =>
        have hp : 3 ^ (r + 1) = 3 * 3 ^ r := by ring
        omega
    have htwo_len : ∀ r : ℕ, 2 * ((3 ^ r * 13 + 1) / 2) = 3 ^ r * 13 + 1 := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ihr =>
        have hp : 3 ^ (r + 1) * 13 = 3 * (3 ^ r * 13) := by ring
        omega
    have hstep_series :
        (PowerSeries.mk fun n ↦
          (rdColored 3 3 27 (3 ^ (m + 4) * n + (3 ^ (m + 4) + 13) / 2) : ℤ)) =
        PowerSeries.dissect 3 1
          (PowerSeries.mk fun n ↦
            (rdColored 3 3 27 (3 ^ (m + 3) * n + (3 ^ (m + 3) + 13) / 2) : ℤ)) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_dissect, PowerSeries.coeff_mk]
      have h1 := htwo_shift (m + 3)
      have h2 := htwo_shift (m + 4)
      have hp1 : 3 ^ (m + 4) = 3 * 3 ^ (m + 3) := by ring
      have hp2 : 3 ^ (m + 3) * (3 * n + 1) = 3 ^ (m + 4) * n + 3 ^ (m + 3) := by ring
      congr 2; omega
    have hbound : 3 * ((3 ^ m * 13 + 1) / 2) - 1 = (3 ^ (m + 1) * 13 + 1) / 2 := by
      have h1 := htwo_len m
      have h2 := htwo_len (m + 1)
      have hp : 3 ^ (m + 1) * 13 = 3 * (3 ^ m * 13) := by ring
      omega
    rw [hstep_series, ih, dissect_three_one_linear_comb_eulerProd, Nat.add_sub_cancel,
      show m + 4 - 3 = m + 1 by omega, hbound]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrec := coeffVecY_succ_eq_sum_Icc (k := m + 3) (by omega) j
    rw [Nat.add_sub_cancel] at hrec
    rw [← hrec]

/-- **Laurent-series generating function for $RD_3^{3,27}(3^k n + (3^k + 13)/2)$**: over any field
$K$ and for every $k \ge 3$,
$$\sum_{n=0}^{\infty} RD_3^{3,27}\!\left(3^k n + \frac{3^k + 13}{2}\right) q^n
  = \sum_{i=1}^{(3^{k-3} \cdot 13 + 1)/2} y_{k,i} \, q^{i-1}
    \frac{E_3(q)^{3(4i-2)}}{E_1(q)^{3(4i-2)}}.$$ -/
theorem rdColored_three_twentySeven_generating_laurent (K : Type*) [Field K] {k : ℕ}
    (hk : 3 ≤ k) :
    (((PowerSeries.mk fun n ↦ (rdColored 3 3 27 (3 ^ k * n + (3 ^ k + 13) / 2) : K)) :
        K⟦X⟧) : K⸨X⸩) =
      ∑ i ∈ Finset.Icc 1 ((3 ^ (k - 3) * 13 + 1) / 2),
        (coeffVecY k i : K⸨X⸩) *
          (qVar K ^ (i - 1) *
            (((eulerProd K 3 : K⸨X⸩) ^ (3 * (4 * i - 2))) /
              ((eulerProd K 1 : K⸨X⸩) ^ (3 * (4 * i - 2))))) :=
  laurent_sum_of_int_generating K _ _ (rdColored_three_twentySeven_generating hk)

/-- **Power-series congruence modulo $3^{k+1}$ for $RD_3^{3,27}(3^k n + (3^k + 13)/2)$**: for
every $k \ge 3$, the generating series vanishes identically in
$(\mathbb{Z} / 3^{k+1}\mathbb{Z})\llbracket X \rrbracket$. -/
theorem rdColored_three_twentySeven_series_mod_eq_zero {k : ℕ} (hk : 3 ≤ k) :
    (PowerSeries.mk fun n ↦
      (rdColored 3 3 27 (3 ^ k * n + (3 ^ k + 13) / 2) : ZMod (3 ^ (k + 1)))) = 0 := by
  refine series_mod_eq_zero_of_dvd_coeffVec _ _ _ (rdColored_three_twentySeven_generating hk)
    fun i hi ↦ ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact three_pow_dvd_coeffVecY hk (Finset.mem_Icc.mp hi).1

/-- **Power-of-$3$ divisibility for $RD_3^{3,27}(3^k n + (3^k + 13)/2)$**: for every $k \ge 3$ and
$n \ge 0$, $3^{k+1} \mid RD_3^{3,27}(3^k n + (3^k + 13)/2)$. -/
theorem three_pow_dvd_rdColored_three_twentySeven {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    3 ^ (k + 1) ∣ rdColored 3 3 27 (3 ^ k * n + (3 ^ k + 13) / 2) := by
  have hc := congrArg (PowerSeries.coeff n) (rdColored_three_twentySeven_series_mod_eq_zero hk)
  rw [PowerSeries.coeff_mk, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

/-- **Infinite family of congruences modulo $3^{k+1}$ for $RD_3^{3,27}$**: for every $k \ge 3$ and
$n \ge 0$, $RD_3^{3,27}(3^k n + (3^k + 13)/2) \equiv 0 \pmod{3^{k+1}}$. -/
theorem rdColored_three_twentySeven_modEq_zero {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    rdColored 3 3 27 (3 ^ k * n + (3 ^ k + 13) / 2) ≡ 0 [MOD 3 ^ (k + 1)] :=
  Nat.modEq_zero_iff_dvd.mpr (three_pow_dvd_rdColored_three_twentySeven hk n)

/-! ### 4. Concrete Intended-Domain Evaluations -/

/-- Concrete evaluation $RD_3^{3,3}(5) = 54$ ($= 2 \cdot 3^3$, witnessing a nonzero multiple of
$3^3$ at $k = 2, n = 0$ in `three_pow_dvd_rdColored_three_three`). -/
theorem rdColored_three_three_three_five : rdColored 3 3 3 5 = 54 := by
  have hc := congrArg PowerSeries.constantCoeff rdColored_three_three_nine_mul_add_five
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero, zero_add]
    at hc
  simp only [map_add, map_mul, map_ofNat, map_pow, PowerSeries.constantCoeff_X,
    constantCoeff_eulerProd, constantCoeff_ringInverse_eulerProd_pow, one_pow,
    mul_one, mul_zero, add_zero] at hc
  exact_mod_cast hc

/-- Concrete evaluation $RD_3^{3,27}(2) = 9$ ($= 3^2$, witnessing a nonzero multiple of $3^2$ at
$n = 0$ in `nine_dvd_rdColored_three_twentySeven_three_mul_add_two`). -/
theorem rdColored_three_three_twentySeven_two : rdColored 3 3 27 2 = 9 := by
  have hc := congrArg PowerSeries.constantCoeff rdColored_three_twentySeven_three_mul_add_two
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero, zero_add]
    at hc
  have hi1 := constantCoeff_ringInverse_eulerProd_pow 1 (by decide) 1
  have hi27 := constantCoeff_ringInverse_eulerProd_pow 27 (by decide) 1
  rw [pow_one] at hi1 hi27
  simp only [map_mul, map_ofNat, map_pow, constantCoeff_eulerProd, hi1, hi27,
    mul_one, one_pow] at hc
  exact_mod_cast hc

/-- Concrete evaluation $RD_3^{3,27}(20) = 91935$ ($= 1135 \cdot 3^4$, witnessing a nonzero
multiple of $3^4$ at $k = 3, n = 0$ in `three_pow_dvd_rdColored_three_twentySeven`). -/
theorem rdColored_three_three_twentySeven_twenty : rdColored 3 3 27 20 = 91935 := by
  have hc := congrArg PowerSeries.constantCoeff rdColored_three_twentySeven_generating_three
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero, zero_add,
    map_sum] at hc
  rw [Finset.sum_eq_single 1] at hc
  · simp only [Nat.sub_self, pow_zero, one_mul, zsmul_eq_mul, map_mul, map_intCast, map_pow,
      constantCoeff_eulerProd, constantCoeff_ringInverse_eulerProd_pow, one_pow,
      mul_one, coeffVecY_three_one, Int.cast_id] at hc
    exact_mod_cast hc
  · intro i hi hi1
    rw [Finset.mem_Icc] at hi
    obtain ⟨d, hd⟩ : ∃ d, i - 1 = d + 1 := ⟨i - 2, by omega⟩
    rw [zsmul_eq_mul, hd, pow_succ, map_mul, map_mul, map_mul, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, zero_mul, zero_mul, mul_zero]
  · intro h1
    exact absurd (Finset.mem_Icc.mpr ⟨le_refl 1, by decide⟩) h1

end Papers.arxiv_2607_11499
