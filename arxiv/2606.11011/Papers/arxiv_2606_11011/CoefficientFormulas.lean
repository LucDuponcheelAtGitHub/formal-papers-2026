module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11011.FalseThetaFormula

/-!
# Interval-Restricted Weighted Partitions: Coefficient Formulas and Corollaries

Proof of Lemma 1, Theorem 2 (Conjecture 2), and Corollaries 2, 3, and 4 from Sections 4.3 and 5
of Andrews, El Bachraoui, Dhar, Goswami, and Li (arXiv:2606.11011), under standard Lean axioms.

## Main declarations

* **Lemma 1 (false theta block series)**: `falseThetaBlockSeries`,
  `one_add_X_sq_mul_falseThetaBlockSeries`, `blockPoly`, `one_add_X_sq_mul_blockPoly`,
  `blockPoly_coeff_eq_zero_of_notMem`, `falseThetaBlockSeries_coeff_zero`,
  `falseThetaBlockSeries_coeff_eq_blockPoly`, `falseThetaBlockSeries_coeff_eq`,
  `falseThetaBlockSeries_coeff_eq_zero_of_u8`, `falseThetaBlockSeries_coeff_mem_mod4`.
* **Theorem 2 (generating function, rational part, and Conjecture 2 range)**: `thm_main2_formal`,
  `thm_main2_formal_inv`, `thm_main2_analytic`, `rationalPartB`,
  `one_sub_X_pow_twelve_mul_rationalPartB`, `coeff_rationalPartB_eq_rho`,
  `genB2Signed_eq_rationalPartB_add`, `b2Signed_mem_range`.
* **Section 5 corollaries**: `cor_ordinary_relation_analytic`, `cor_ordinary_relation_formal`,
  `cor_ordinary_relation_formal_inv`, `cor_ordinary_relation_coeff`, `cor_fixed_r_zero`,
  `cor_fixed_r_pos`, `cor_fixed_r_coeff`, `cor_b2Signed_exact`.

## Source correspondence

* Section 4.3 (Lemma 1, Eqs. (4.10)--(4.13), Theorem 2, Eq. (1.11), Conjecture 2 of
  arXiv:2606.11011):
  `falseThetaBlockSeries`, `blockPoly`, `falseThetaBlockSeries_coeff_eq`,
  `falseThetaBlockSeries_coeff_eq_zero_of_u8`, `falseThetaBlockSeries_coeff_mem_mod4`,
  `thm_main2_formal`, `thm_main2_formal_inv`, `thm_main2_analytic`, `rationalPartB`,
  `coeff_rationalPartB_eq_rho`, `b2Signed_mem_range`.
* Section 5 (Corollaries 2--4, Eqs. (1.12)--(1.16) of arXiv:2606.11011):
  `cor_ordinary_relation_analytic`, `cor_ordinary_relation_formal`,
  `cor_ordinary_relation_formal_inv`, `cor_ordinary_relation_coeff`, `cor_fixed_r_zero`,
  `cor_fixed_r_pos`, `cor_fixed_r_coeff`, `cor_b2Signed_exact`.

-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Lemma 1: False theta block decomposition and exact block coefficients -/

section FalseThetaBlock

/-- The false theta block series
$C(q) = \frac{q}{1 + q^2} \sum_{n \ge 0} \chi(n) q^{\binom{n+1}{2}} \in
\mathbb{Z}\llbracket q \rrbracket$. -/
@[nolint defsWithUnderscore]
noncomputable def falseThetaBlockSeries : PowerSeries ℤ :=
  PowerSeries.X * falseThetaSeries * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1

theorem falseThetaBlockSeries_def :
    falseThetaBlockSeries =
      PowerSeries.X * falseThetaSeries * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1 := by
  rfl

/-- Clearing the denominator $(1 + q^2)$ from `falseThetaBlockSeries`:
$(1 + q^2) C(q) = q \sum_{n \ge 0} \chi(n) q^{T_n}$. -/
theorem one_add_X_sq_mul_falseThetaBlockSeries :
    (1 + PowerSeries.X ^ 2) * falseThetaBlockSeries = PowerSeries.X * falseThetaSeries := by
  rw [falseThetaBlockSeries_def]
  have hinv := PowerSeries.invOfUnit_mul (1 + PowerSeries.X ^ 2 : PowerSeries ℤ) 1 (by simp)
  calc (1 + PowerSeries.X ^ 2) *
        (PowerSeries.X * falseThetaSeries * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1)
      = (PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1 * (1 + PowerSeries.X ^ 2)) *
          (PowerSeries.X * falseThetaSeries) := by ring
    _ = PowerSeries.X * falseThetaSeries := by rw [hinv, one_mul]

/-- The $m$-th finite block polynomial $t(m)$ isolating $C(q)$ on $(T_{8m}, T_{8m+8}]$. -/
@[nolint defsWithUnderscore]
noncomputable def blockPoly (m : ℕ) : PowerSeries ℤ :=
  ∑ s ∈ Finset.range 4,
    PowerSeries.C (chi (8 * m + s)) * PowerSeries.X ^ (tri (8 * m + s) + 1) *
      ∑ t ∈ Finset.range (2 * (8 * m + s) + 5), (-1 : ℤ) ^ t • PowerSeries.X ^ (2 * t)

theorem blockPoly_def (m : ℕ) :
    blockPoly m =
      ∑ s ∈ Finset.range 4,
        PowerSeries.C (chi (8 * m + s)) * PowerSeries.X ^ (tri (8 * m + s) + 1) *
          ∑ t ∈ Finset.range (2 * (8 * m + s) + 5),
            (-1 : ℤ) ^ t • PowerSeries.X ^ (2 * t) := by
  rfl

private lemma one_add_X_sq_mul_altSum (j : ℕ) :
    (1 + PowerSeries.X ^ 2) *
        (∑ t ∈ Finset.range (2 * j + 5),
          (-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * t)) =
      1 + PowerSeries.X ^ (4 * j + 10) := by
  set M := 2 * j + 4
  have hM : 2 * j + 5 = M + 1 := rfl
  rw [hM, add_mul, one_mul, Finset.mul_sum]
  have hshift :
      ∑ t ∈ Finset.range (M + 1),
          PowerSeries.X ^ 2 * ((-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * t)) =
        ∑ t ∈ Finset.range (M + 1),
          (-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * (t + 1)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_smul_comm, ← pow_add, show 2 + 2 * t = 2 * (t + 1) by ring]
  rw [hshift]
  conv_lhs => arg 1; rw [Finset.sum_range_succ']
  conv_lhs => arg 2; rw [Finset.sum_range_succ]
  rw [pow_zero, mul_zero, pow_zero, one_smul, ← add_assoc,
    add_right_comm _ (1 : PowerSeries ℤ), ← Finset.sum_add_distrib]
  have hzero :
      ∑ t ∈ Finset.range M,
          ((-1 : ℤ) ^ (t + 1) • (PowerSeries.X : PowerSeries ℤ) ^ (2 * (t + 1)) +
            (-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * (t + 1))) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      rw [← add_smul, pow_succ, show (-1 : ℤ) ^ t * -1 + (-1 : ℤ) ^ t = 0 by ring, zero_smul]
  have htop : (-1 : ℤ) ^ M = 1 := by
    dsimp only [M]; rw [show 2 * j + 4 = 2 * (j + 2) by ring, pow_mul]; norm_num
  rw [hzero, zero_add, htop, one_smul, show 2 * (M + 1) = 4 * j + 10 by dsimp [M]; omega]

/-- Clearing the denominator $(1 + q^2)$ from `blockPoly m` (`id lem main-2`):
$(1 + q^2) t(m) = \sum_{j = 8m}^{8m + 7} \chi(j) q^{T_j + 1}$. -/
theorem one_add_X_sq_mul_blockPoly (m : ℕ) :
    (1 + PowerSeries.X ^ 2) * blockPoly m =
      ∑ j ∈ Finset.Icc (8 * m) (8 * m + 7),
        PowerSeries.C (chi j) * PowerSeries.X ^ (tri j + 1) := by
  rw [blockPoly_def, Finset.mul_sum]
  have hpair :
      (∑ s ∈ Finset.range 4,
          (1 + PowerSeries.X ^ 2) *
            (PowerSeries.C (chi (8 * m + s)) * PowerSeries.X ^ (tri (8 * m + s) + 1) *
              ∑ t ∈ Finset.range (2 * (8 * m + s) + 5),
                (-1 : ℤ) ^ t • PowerSeries.X ^ (2 * t))) =
        ∑ s ∈ Finset.range 4,
          (PowerSeries.C (chi (8 * m + s)) * PowerSeries.X ^ (tri (8 * m + s) + 1) +
            PowerSeries.C (chi (8 * m + s + 4)) * PowerSeries.X ^ (tri (8 * m + s + 4) + 1)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hre : (1 + PowerSeries.X ^ 2) *
        (PowerSeries.C (chi (8 * m + s)) * PowerSeries.X ^ (tri (8 * m + s) + 1) *
          ∑ t ∈ Finset.range (2 * (8 * m + s) + 5),
            (-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * t)) =
        PowerSeries.C (chi (8 * m + s)) * PowerSeries.X ^ (tri (8 * m + s) + 1) *
          ((1 + PowerSeries.X ^ 2) *
            ∑ t ∈ Finset.range (2 * (8 * m + s) + 5),
              (-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * t)) := by ring
    rw [hre, one_add_X_sq_mul_altSum (8 * m + s), mul_add, mul_one, mul_assoc, ← pow_add,
      show tri (8 * m + s) + 1 + (4 * (8 * m + s) + 10) = tri (8 * m + s + 4) + 1 by
        have := tri_add_four_sub (8 * m + s)
        have hlt := tri_strictMono (show 8 * m + s < 8 * m + s + 4 by omega)
        omega,
      chi_add_four]
  rw [hpair, Finset.sum_add_distrib]
  have hIcc : Finset.Icc (8 * m) (8 * m + 7) =
      (Finset.range 4).image (fun s ↦ 8 * m + s) ∪
        (Finset.range 4).image (fun s ↦ 8 * m + s + 4) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hlt : j < 8 * m + 4
      · exact Or.inl ⟨j - 8 * m, by omega, by omega⟩
      · exact Or.inr ⟨j - 8 * m - 4, by omega, by omega⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range 4).image (fun s ↦ 8 * m + s))
      ((Finset.range 4).image (fun s ↦ 8 * m + s + 4)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨s₂, hs₂, h⟩
    rw [Finset.mem_range] at hs₁ hs₂; omega
  rw [hIcc, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]

private lemma coeff_zsmul_X_pow_sum (M d : ℕ) :
    PowerSeries.coeff d
        (∑ t ∈ Finset.range M, (-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * t)) =
      if d % 2 = 0 ∧ d / 2 < M then (-1 : ℤ) ^ (d / 2) else 0 := by
  rw [map_sum]
  by_cases h : d % 2 = 0 ∧ d / 2 < M
  · rw [ite_eq_left h, Finset.sum_eq_single (d / 2)]
    · rw [map_zsmul, PowerSeries.coeff_X_pow, ite_eq_left (by omega), smul_eq_mul, mul_one]
    · intro t _ ht
      rw [map_zsmul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), smul_eq_mul, mul_zero]
    · intro hm; exact absurd (Finset.mem_range.mpr h.2) hm
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht
      rw [map_zsmul, PowerSeries.coeff_X_pow, ite_eq_right (by intro heq; apply h; omega),
        smul_eq_mul, mul_zero]

private lemma coeff_blockPoly_term (m s n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.C (chi (8 * m + s)) * PowerSeries.X ^ (tri (8 * m + s) + 1) *
          ∑ t ∈ Finset.range (2 * (8 * m + s) + 5),
            (-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * t)) =
      if tri (8 * m + s) < n ∧ n < tri (8 * m + s + 4) ∧
          n % 2 = (tri (8 * m + s) + 1) % 2 then
        chi (8 * m + s) * (-1 : ℤ) ^ ((n - (tri (8 * m + s) + 1)) / 2)
      else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  have hsub := tri_add_four_sub (8 * m + s)
  have hlt4 := tri_strictMono (show 8 * m + s < 8 * m + s + 4 by omega)
  by_cases ha : tri (8 * m + s) + 1 ≤ n
  · rw [ite_eq_left ha, coeff_zsmul_X_pow_sum]
    have hcond : ((n - (tri (8 * m + s) + 1)) % 2 = 0 ∧
          (n - (tri (8 * m + s) + 1)) / 2 < 2 * (8 * m + s) + 5) ↔
        (tri (8 * m + s) < n ∧ n < tri (8 * m + s + 4) ∧
          n % 2 = (tri (8 * m + s) + 1) % 2) := by
      omega
    rw [if_congr hcond rfl rfl]
    split_ifs <;> simp
  · rw [ite_eq_right ha, mul_zero, ite_eq_right (fun h ↦ ha (Nat.succ_le_of_lt h.1))]

private lemma blockPoly_coeff_eq_zero_of_lt_or_ge {m n : ℕ}
    (hn : n < tri (8 * m) + 1 ∨ tri (8 * m + 7) ≤ n) :
    PowerSeries.coeff n (blockPoly m) = 0 := by
  rw [blockPoly_def, map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs4 := Finset.mem_range.mp hs
  rw [coeff_blockPoly_term, ite_eq_right]
  intro ⟨h1, h2, _⟩
  have hlo := tri_strictMono.monotone (show 8 * m ≤ 8 * m + s by omega)
  have hhi := tri_strictMono.monotone (show 8 * m + s + 4 ≤ 8 * m + 7 by omega)
  omega

/-- The support of `blockPoly m` lies in `[T_{8m} + 1, T_{8m+8} - 1]`. -/
theorem blockPoly_coeff_eq_zero_of_notMem {m n : ℕ}
    (hn : n ∉ Finset.Icc (tri (8 * m) + 1) (tri (8 * m + 8) - 1)) :
    PowerSeries.coeff n (blockPoly m) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  have hlt := tri_strictMono (show 8 * m + 7 < 8 * m + 8 by omega)
  exact blockPoly_coeff_eq_zero_of_lt_or_ge (hn.elim Or.inl fun h ↦ Or.inr (by omega))

private lemma eq_coeff_of_one_add_X_sq_mul_eq_le {f g : PowerSeries ℤ} {N : ℕ}
    (h : ∀ k ≤ N,
      PowerSeries.coeff k ((1 + PowerSeries.X ^ 2) * f) =
        PowerSeries.coeff k ((1 + PowerSeries.X ^ 2) * g)) :
    ∀ k ≤ N, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  set d := f - g
  have hd0 : ∀ k ≤ N, PowerSeries.coeff k ((1 + PowerSeries.X ^ 2) * d) = 0 := fun k hk ↦ by
    rw [mul_sub, map_sub, h k hk, sub_self]
  have hd : ∀ k, k ≤ N → PowerSeries.coeff k d = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hck := hd0 k hk
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul'] at hck
      by_cases hk2 : 2 ≤ k
      · rw [ite_eq_left hk2, ih (k - 2) (by omega) (by omega), add_zero] at hck
        exact hck
      · rw [ite_eq_right hk2, add_zero] at hck
        exact hck
  intro k hk
  exact sub_eq_zero.mp (hd k hk)

/-- The constant coefficient of `falseThetaBlockSeries` is zero (`c(0) = 0`). -/
theorem falseThetaBlockSeries_coeff_zero :
    PowerSeries.coeff 0 falseThetaBlockSeries = 0 := by
  have h0 := congrArg (PowerSeries.coeff 0) one_add_X_sq_mul_falseThetaBlockSeries
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide),
    add_zero, show PowerSeries.X * falseThetaSeries = PowerSeries.X ^ 1 * falseThetaSeries by
      rw [pow_one], PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)] at h0
  exact h0

/-- On the block `T_{8m} < n ≤ T_{8m+8}`, `c(n) = [q^n] t(m)`. -/
theorem falseThetaBlockSeries_coeff_eq_blockPoly {m n : ℕ}
    (h1 : tri (8 * m) < n) (h2 : n ≤ tri (8 * m + 8)) :
    PowerSeries.coeff n falseThetaBlockSeries = PowerSeries.coeff n (blockPoly m) := by
  set S : PowerSeries ℤ := ∑ k ∈ Finset.range (m + 1), blockPoly k
  have hmul : ∀ k ≤ tri (8 * m + 8),
      PowerSeries.coeff k ((1 + PowerSeries.X ^ 2) * falseThetaBlockSeries) =
        PowerSeries.coeff k ((1 + PowerSeries.X ^ 2) * S) := by
    intro k hk
    rw [one_add_X_sq_mul_falseThetaBlockSeries]
    have hS : (1 + PowerSeries.X ^ 2) * S =
        ∑ j ∈ Finset.range (8 * m + 8),
          PowerSeries.C (chi j) * (PowerSeries.X : PowerSeries ℤ) ^ (tri j + 1) := by
      dsimp only [S]
      rw [Finset.mul_sum]
      simp_rw [one_add_X_sq_mul_blockPoly]
      have hbi :
          Finset.biUnion (Finset.range (m + 1)) (fun i ↦ Finset.Icc (8 * i) (8 * i + 7)) =
            Finset.range (8 * m + 8) := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨i, hi, _, hhi⟩; omega
        · intro hj
          exact ⟨j / 8, by omega, by omega, by omega⟩
      have hdisj : Set.PairwiseDisjoint ↑(Finset.range (m + 1))
          (fun i ↦ Finset.Icc (8 * i) (8 * i + 7)) := by
        intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_Icc] at hj1 hj2
        exact hne (by omega)
      rw [← Finset.sum_biUnion hdisj, hbi]
    rw [hS, map_sum]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rcases k with _ | k'
    · rw [show PowerSeries.X * falseThetaSeries = PowerSeries.X ^ 1 * falseThetaSeries by
        rw [pow_one], PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
      exact (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)).symm
    · rw [show PowerSeries.X * falseThetaSeries = PowerSeries.X ^ 1 * falseThetaSeries by
        rw [pow_one], PowerSeries.coeff_X_pow_mul, coeff_falseThetaSeries]
      symm
      by_cases hex : ∃ j, tri j = k'
      · obtain ⟨j, hj⟩ := hex
        have hj_lt1 : j < 8 * m + 8 := by
          by_contra hge
          have hmono := tri_strictMono.monotone (show 8 * m + 8 ≤ j by omega)
          omega
        have hj_lt2 : j < k' + 1 := by have := le_tri j; omega
        rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right fun h ↦ hij (tri_strictMono.injective
              (by omega))) (fun hm ↦ absurd (Finset.mem_range.mpr hj_lt1) hm),
          Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right fun h ↦ hij (tri_strictMono.injective
              (by omega))) (fun hm ↦ absurd (Finset.mem_range.mpr hj_lt2) hm),
          ite_eq_left (by omega), ite_eq_left hj]
      · push Not at hex
        rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ hex j (by omega)),
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right (hex j)]
  have hcoeff := eq_coeff_of_one_add_X_sq_mul_eq_le hmul n h2
  rw [hcoeff]
  dsimp only [S]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  intro k hk
  rw [Finset.mem_range] at hk
  refine blockPoly_coeff_eq_zero_of_lt_or_ge (Or.inr ?_)
  exact (tri_strictMono.monotone (show 8 * k + 7 ≤ 8 * m by omega)).trans_lt h1 |>.le

private lemma tri_eight_mul_add_mod_four (m s : ℕ) :
    tri (8 * m + s) % 4 =
      match s % 8 with
      | 0 | 7 => 0
      | 1 | 6 => 1
      | 3 | 4 => 2
      | 2 | 5 => 3
      | _ => 0 := by
  have hq : 8 * m + s = 8 * (m + s / 8) + s % 8 := by omega
  have hmul : (8 * m + s) * (8 * m + s + 1) =
      2 * (4 * (8 * (m + s / 8) ^ 2 + (m + s / 8) * (2 * (s % 8) + 1))) +
        (s % 8) * (s % 8 + 1) := by
    conv_lhs => rw [hq]
    ring
  rw [tri_eq_mul_div, hmul, Nat.mul_add_div two_pos, Nat.add_mod, Nat.mul_mod_right,
    zero_add, Nat.mod_mod]
  have hr : s % 8 = 0 ∨ s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨
      s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h <;> simp [h]

private lemma tri_eight_mul_add_mod_two (m s : ℕ) :
    tri (8 * m + s) % 2 = if s % 4 = 0 ∨ s % 4 = 3 then 0 else 1 := by
  have h4 := tri_eight_mul_add_mod_four m s
  have h2 : tri (8 * m + s) % 2 = (tri (8 * m + s) % 4) % 2 := by omega
  have hs4 : s % 4 = (s % 8) % 4 := by omega
  rw [h2, h4, hs4]
  rcases (by omega : s % 8 = 0 ∨ s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨
      s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7) with
    hr | hr | hr | hr | hr | hr | hr | hr <;> simp [hr]

private lemma neg_one_pow_eq_ite (k : ℕ) :
    (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by
  have hq : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hr with h | h
  · rw [ite_eq_left h]
    conv_lhs => rw [hq, h, add_zero, pow_mul]
    norm_num
  · rw [ite_eq_right (by omega)]
    conv_lhs => rw [hq, h, pow_add, pow_mul]
    norm_num

private lemma sign_mod4_aux {a n : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) (hpar : (n - a) % 2 = 0) :
    (if a % 4 = 1 ∨ a % 4 = 2 then (-1 : ℤ) else 1) *
        (if ((n - a) / 2) % 2 = 0 then 1 else -1) =
      if (n - 1) % 4 < 2 then -1 else 1 := by
  have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases ha4 with ha4 | ha4 | ha4 | ha4 <;> rcases hn4 with hn4 | hn4 | hn4 | hn4
  all_goals
    split_ifs <;> first | (norm_num; done) | omega

private lemma sign_blockPoly_term {m s n : ℕ} (hs : s < 4) (h1 : tri (8 * m + s) < n)
    (hpar : n % 2 = (tri (8 * m + s) + 1) % 2) :
    chi (8 * m + s) * (-1 : ℤ) ^ ((n - (tri (8 * m + s) + 1)) / 2) = chi (n - 1) := by
  set a := tri (8 * m + s) + 1
  have ha1 : 1 ≤ a := Nat.succ_pos _
  have han : a ≤ n := h1
  have hsub_par : (n - a) % 2 = 0 := by omega
  have hmod4 : a % 4 = if s = 0 then 1 else if s = 1 then 2 else if s = 2 then 0 else 3 := by
    have h4 := tri_eight_mul_add_mod_four m s
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;>
      simp [a] at h4 ⊢ <;> omega
  have hchi_s : chi (8 * m + s) = if a % 4 = 1 ∨ a % 4 = 2 then -1 else 1 := by
    rw [chi_def, show (8 * m + s) % 4 = s by omega, hmod4]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> simp
  rw [neg_one_pow_eq_ite, hchi_s, chi_def]
  exact sign_mod4_aux ha1 han hsub_par

/-- Exact coefficient formula for $C(q)$ on each triangular block (Lemma 1, Eq. (4.10)):
for $m \ge 0$, $1 \le u \le 8$, and $T_{8m+u-1} < n \le T_{8m+u}$,
$c(n) = \mu_u(n) \chi(n - 1)$. -/
theorem falseThetaBlockSeries_coeff_eq {m u n : ℕ} (hu1 : 1 ≤ u) (hu8 : u ≤ 8)
    (h1 : tri (8 * m + u - 1) < n) (h2 : n ≤ tri (8 * m + u)) :
    PowerSeries.coeff n falseThetaBlockSeries = muU u n * chi (n - 1) := by
  have hlo : tri (8 * m) < n :=
    lt_of_le_of_lt (tri_strictMono.monotone (by omega)) h1
  have hhi : n ≤ tri (8 * m + 8) :=
    le_trans h2 (tri_strictMono.monotone (by omega))
  rw [falseThetaBlockSeries_coeff_eq_blockPoly hlo hhi, blockPoly_def, map_sum]
  have hterm : ∀ s ∈ Finset.range 4,
      PowerSeries.coeff n
          (PowerSeries.C (chi (8 * m + s)) * PowerSeries.X ^ (tri (8 * m + s) + 1) *
            ∑ t ∈ Finset.range (2 * (8 * m + s) + 5),
              (-1 : ℤ) ^ t • (PowerSeries.X : PowerSeries ℤ) ^ (2 * t)) =
        (if tri (8 * m + s) < n ∧ n < tri (8 * m + s + 4) ∧
            n % 2 = (tri (8 * m + s) + 1) % 2 then (1 : ℤ) else 0) * chi (n - 1) := by
    intro s hs
    rw [coeff_blockPoly_term]
    split_ifs with h
    · rw [one_mul]
      exact sign_blockPoly_term (Finset.mem_range.mp hs) h.1 h.2.2
    · rw [zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hsp0 : (tri (8 * m) + 1) % 2 = 1 := by
    have h := tri_eight_mul_add_mod_two m 0; simp at h; omega
  have hsp1 : (tri (8 * m + 1) + 1) % 2 = 0 := by
    have h := tri_eight_mul_add_mod_two m 1; simp at h; omega
  have hsp2 : (tri (8 * m + 2) + 1) % 2 = 0 := by
    have h := tri_eight_mul_add_mod_two m 2; simp at h; omega
  have hsp3 : (tri (8 * m + 3) + 1) % 2 = 1 := by
    have h := tri_eight_mul_add_mod_two m 3; simp at h; omega
  have hp4 : tri (8 * m + 4) % 2 = 0 := by rw [tri_eight_mul_add_mod_two]; simp
  have hp5 : tri (8 * m + 5) % 2 = 1 := by rw [tri_eight_mul_add_mod_two]; simp
  have hp6 : tri (8 * m + 6) % 2 = 1 := by rw [tri_eight_mul_add_mod_two]; simp
  have hp7 : tri (8 * m + 7) % 2 = 0 := by rw [tri_eight_mul_add_mod_two]; simp
  have ht_le : ∀ a b, a ≤ b → tri a ≤ tri b := fun a b h ↦ tri_strictMono.monotone h
  have hlo : tri (8 * m) < n := lt_of_le_of_lt (ht_le _ _ (by omega)) h1
  have hs0 :
      (if tri (8 * m + 0) < n ∧ n < tri (8 * m + 0 + 4) ∧
          n % 2 = (tri (8 * m + 0) + 1) % 2 then (1 : ℤ) else 0) =
        if u ≤ 4 ∧ n % 2 = 1 then 1 else 0 := by
    simp only [Nat.add_zero, hsp0]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨_, _, hpar⟩
      refine ⟨?_, hpar⟩
      by_contra hu5
      have := ht_le (8 * m + 4) (8 * m + u - 1) (by omega)
      omega
    · rintro ⟨hu4, hpar⟩
      refine ⟨hlo, ?_, hpar⟩
      have hle : n ≤ tri (8 * m + 4) := h2.trans (ht_le _ _ (by omega))
      exact lt_of_le_of_ne hle fun heq ↦ by rw [heq, hp4] at hpar; exact absurd hpar (by decide)
  have hs1 :
      (if tri (8 * m + 1) < n ∧ n < tri (8 * m + 1 + 4) ∧
          n % 2 = (tri (8 * m + 1) + 1) % 2 then (1 : ℤ) else 0) =
        if 2 ≤ u ∧ u ≤ 5 ∧ n % 2 = 0 then 1 else 0 := by
    rw [show 8 * m + 1 + 4 = 8 * m + 5 by ring, hsp1]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hgt, _, hpar⟩
      refine ⟨?_, ?_, hpar⟩
      · by_contra hu2
        have := ht_le (8 * m + u) (8 * m + 1) (by omega)
        omega
      · by_contra hu6
        have := ht_le (8 * m + 5) (8 * m + u - 1) (by omega)
        omega
    · rintro ⟨hu2, hu5, hpar⟩
      refine ⟨lt_of_le_of_lt (ht_le _ _ (by omega)) h1, ?_, hpar⟩
      have hle : n ≤ tri (8 * m + 5) := h2.trans (ht_le _ _ (by omega))
      exact lt_of_le_of_ne hle fun heq ↦ by rw [heq, hp5] at hpar; exact absurd hpar (by decide)
  have hs2 :
      (if tri (8 * m + 2) < n ∧ n < tri (8 * m + 2 + 4) ∧
          n % 2 = (tri (8 * m + 2) + 1) % 2 then (1 : ℤ) else 0) =
        if 3 ≤ u ∧ u ≤ 6 ∧ n % 2 = 0 then 1 else 0 := by
    rw [show 8 * m + 2 + 4 = 8 * m + 6 by ring, hsp2]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hgt, _, hpar⟩
      refine ⟨?_, ?_, hpar⟩
      · by_contra hu3
        have := ht_le (8 * m + u) (8 * m + 2) (by omega)
        omega
      · by_contra hu7
        have := ht_le (8 * m + 6) (8 * m + u - 1) (by omega)
        omega
    · rintro ⟨hu3, hu6, hpar⟩
      refine ⟨lt_of_le_of_lt (ht_le _ _ (by omega)) h1, ?_, hpar⟩
      have hle : n ≤ tri (8 * m + 6) := h2.trans (ht_le _ _ (by omega))
      exact lt_of_le_of_ne hle fun heq ↦ by rw [heq, hp6] at hpar; exact absurd hpar (by decide)
  have hs3 :
      (if tri (8 * m + 3) < n ∧ n < tri (8 * m + 3 + 4) ∧
          n % 2 = (tri (8 * m + 3) + 1) % 2 then (1 : ℤ) else 0) =
        if 4 ≤ u ∧ u ≤ 7 ∧ n % 2 = 1 then 1 else 0 := by
    rw [show 8 * m + 3 + 4 = 8 * m + 7 by ring, hsp3]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hgt, _, hpar⟩
      refine ⟨?_, ?_, hpar⟩
      · by_contra hu4
        have := ht_le (8 * m + u) (8 * m + 3) (by omega)
        omega
      · by_contra hu8'
        have := ht_le (8 * m + 7) (8 * m + u - 1) (by omega)
        omega
    · rintro ⟨hu4, hu7, hpar⟩
      refine ⟨lt_of_le_of_lt (ht_le _ _ (by omega)) h1, ?_, hpar⟩
      have hle : n ≤ tri (8 * m + 7) := h2.trans (ht_le _ _ (by omega))
      exact lt_of_le_of_ne hle fun heq ↦ by rw [heq, hp7] at hpar; exact absurd hpar (by decide)
  rw [hs0, hs1, hs2, hs3]
  have hneg : (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := neg_one_pow_eq_ite n
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hpar with hn | hn <;>
    simp [muU_one, muU_two, muU_three, muU_four, muU_five, muU_six, muU_seven, muU_eight,
      hneg, hn]

/-- Vanishing of $c(n)$ on every $u = 8$ block $T_{8m+7} < n \le T_{8m+8}$ (Lemma 1). -/
theorem falseThetaBlockSeries_coeff_eq_zero_of_u8 {m n : ℕ}
    (h1 : tri (8 * m + 7) < n) (h2 : n ≤ tri (8 * m + 8)) :
    PowerSeries.coeff n falseThetaBlockSeries = 0 := by
  rw [falseThetaBlockSeries_coeff_eq (m := m) (u := 8) (by decide) (le_refl 8) h1 h2,
    muU_eight, zero_mul]

private lemma muU_mem_range {u n : ℕ} (hu1 : 1 ≤ u) (hu8 : u ≤ 8) :
    muU u n ∈ ({0, 1, 2} : Set ℤ) := by
  have hneg : (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := neg_one_pow_eq_ite n
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hpar with hn | hn <;>
    simp [muU_one, muU_two, muU_three, muU_four, muU_five, muU_six, muU_seven, muU_eight, hneg, hn]

/-- Sign-and-magnitude bounds on $c(n) = [q^n] C(q)$ modulo $4$ (`coeff-C`):
$c(n) \in \{0, 1, 2\}$ if $n \equiv 0, 3 \pmod{4}$ and
$c(n) \in \{0, -1, -2\}$ if $n \equiv 1, 2 \pmod{4}$. -/
theorem falseThetaBlockSeries_coeff_mem_mod4 (n : ℕ) :
    (n % 4 = 0 ∨ n % 4 = 3 →
      PowerSeries.coeff n falseThetaBlockSeries ∈ ({0, 1, 2} : Set ℤ)) ∧
    (n % 4 = 1 ∨ n % 4 = 2 →
      PowerSeries.coeff n falseThetaBlockSeries ∈ ({0, -1, -2} : Set ℤ)) := by
  rcases n with _ | n'
  · refine ⟨fun _ ↦ by simp [falseThetaBlockSeries_coeff_zero], fun h ↦ by omega⟩
  · set s := triIndex (n' + 1)
    set m := s / 8
    set u := s % 8 + 1
    have hu1 : 1 ≤ u := by omega
    have hu8 : u ≤ 8 := by omega
    have h1 : tri (8 * m + u - 1) < n' + 1 := by
      rw [show 8 * m + u - 1 = s by dsimp [m, u]; omega]
      exact tri_triIndex_lt (Nat.succ_pos n')
    have h2 : n' + 1 ≤ tri (8 * m + u) := by
      rw [show 8 * m + u = s + 1 by dsimp [m, u]; omega]
      exact le_tri_triIndex_succ (n' + 1)
    have hcoeff := falseThetaBlockSeries_coeff_eq hu1 hu8 h1 h2
    have hmu := muU_mem_range (n := n' + 1) hu1 hu8
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmu ⊢
    have hchi_pos : (n' + 1) % 4 = 0 ∨ (n' + 1) % 4 = 3 → chi ((n' + 1) - 1) = 1 := by
      rintro (h | h)
      · simp [chi_def, show n' % 4 = 3 by omega]
      · simp [chi_def, show n' % 4 = 2 by omega]
    have hchi_neg : (n' + 1) % 4 = 1 ∨ (n' + 1) % 4 = 2 → chi ((n' + 1) - 1) = -1 := by
      rintro (h | h)
      · simp [chi_def, show n' % 4 = 0 by omega]
      · simp [chi_def, show n' % 4 = 1 by omega]
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rw [hcoeff, hchi_pos hm, mul_one]; exact hmu
    · rw [hcoeff, hchi_neg hm, mul_neg_one]; rcases hmu with h | h | h <;> simp [h]

end FalseThetaBlock

/-! ### Theorem 2: Exact formula for $B(q)$ and Conjecture 2 range assertion -/

section TheoremTwo

/-- Theorem 2 (`thm main-2`, `conj2-id`), cleared-denominator formal power series form in
$\mathbb{Z}\llbracket q \rrbracket$:
$(1 - q)(1 + q^2)(1 + q + q^2) B(q) =
(q + q^2 + q^3 - q^4) + (1 - q)(1 + q + q^2) q \sum_{n \ge 0} \chi(n) q^{T_n}$. -/
theorem thm_main2_formal :
    (1 - PowerSeries.X) * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        genB2Signed =
      (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4) +
        (1 - PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          (PowerSeries.X * falseThetaSeries) := by
  have hw := weighted_relation_formal
  have ha := congrArg (fun p ↦ (1 + PowerSeries.X + PowerSeries.X ^ 2) * p)
    thm_main1_formal_reduced
  linear_combination hw + ha

/-- Theorem 2 (`thm main-2`, `conj2-id`), unit-inverse formal power series form in
$\mathbb{Z}\llbracket q \rrbracket$:
$B(q) = (q + q^2 + q^3 - q^4)\big((1 - q)(1 + q^2)(1 + q + q^2)\big)^{-1} + C(q)$. -/
theorem thm_main2_formal_inv :
    genB2Signed =
      (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4) *
          PowerSeries.invOfUnit
            ((1 - PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
              (1 + PowerSeries.X + PowerSeries.X ^ 2)) 1 +
        falseThetaBlockSeries := by
  set D : PowerSeries ℤ :=
    (1 - PowerSeries.X) * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)
  have hD0 : D.constantCoeff = (1 : ℤˣ) := by simp [D]
  have hinv := PowerSeries.invOfUnit_mul D 1 hD0
  have hrhs :
      (1 - PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          (PowerSeries.X * falseThetaSeries) =
        D * falseThetaBlockSeries := by
    dsimp only [D]
    rw [← one_add_X_sq_mul_falseThetaBlockSeries]
    ring
  have h := congrArg (fun p ↦ PowerSeries.invOfUnit D 1 * p) thm_main2_formal
  change PowerSeries.invOfUnit D 1 * (D * genB2Signed) = _ at h
  rw [← mul_assoc, hinv, one_mul, hrhs, mul_add, mul_comm (PowerSeries.invOfUnit D 1),
    ← mul_assoc, hinv, one_mul] at h
  exact h

/-- Theorem 2 (`thm main-2`, `conj2-id`), analytic form over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$,
$B(q) = \frac{q + q^2 + q^3 - q^4}{(1 - q)(1 + q^2)(1 + q + q^2)} +
\frac{q}{1 + q^2} \sum_{s \ge 0} \chi(s) q^{T_s}$. -/
theorem thm_main2_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    calBEval (-1 : 𝕜) q =
      (q + q ^ 2 + q ^ 3 - q ^ 4) / ((1 - q) * (1 + q ^ 2) * (1 + q + q ^ 2)) +
        (q / (1 + q ^ 2)) * ∑' s : ℕ, (chi s : 𝕜) * q ^ tri s := by
  have h1q : 1 + q ≠ 0 := fun h ↦ by
    have hlt := hq; rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := hq; rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1pq2 : 1 + q ^ 2 ≠ 0 := fun h ↦ by
    have hlt : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1q3 : 1 - q ^ 3 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q ^ 3‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hcyc : 1 + q + q ^ 2 ≠ 0 := fun h ↦ h1q3 (by linear_combination (1 - q) * h)
  have hw := weighted_relation_analytic hq
  have ha := thm_main1_analytic hq
  have hshift : (∑' s : ℕ, (chi s : 𝕜) * q ^ (tri s + 1)) =
      q * ∑' s : ℕ, (chi s : 𝕜) * q ^ tri s := by
    rw [← tsum_mul_left]; exact tsum_congr fun s ↦ by rw [pow_succ']; ring
  have hcancel : (1 + q) * (q / (1 - q ^ 2) +
        (1 / (1 + q)) * (q * ∑' s : ℕ, (chi s : 𝕜) * q ^ tri s)) =
      q / (1 - q) + q * ∑' s : ℕ, (chi s : 𝕜) * q ^ tri s := by
    rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]
    field_simp [h1q, h1mq]
  rw [ha, hshift, hcancel] at hw
  have hrat : q / (1 - q) - q ^ 4 / (1 - q ^ 3) =
      (q + q ^ 2 + q ^ 3 - q ^ 4) / ((1 - q) * (1 + q + q ^ 2)) := by
    field_simp [h1mq, h1q3, hcyc]; ring
  have hw' : (1 + q ^ 2) * calBEval (-1 : 𝕜) q =
      (q / (1 - q) - q ^ 4 / (1 - q ^ 3)) + q * ∑' s : ℕ, (chi s : 𝕜) * q ^ tri s := by
    linear_combination hw
  rw [hrat] at hw'
  field_simp [h1mq, h1pq2, hcyc] at hw' ⊢
  linear_combination hw'

/-- The rational part $R(q) = \frac{q + q^2 + q^3 - q^4}{(1 - q)(1 + q^2)(1 + q + q^2)}$
of $B(q)$ in $\mathbb{Z}\llbracket q \rrbracket$. -/
@[nolint defsWithUnderscore]
noncomputable def rationalPartB : PowerSeries ℤ :=
  (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4) *
    PowerSeries.invOfUnit
      ((1 - PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2)) 1

theorem rationalPartB_def :
    rationalPartB =
      (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) 1 := by
  rfl

/-- Clearing the $12$-periodic denominator $(1 - q^{12})$ from `rationalPartB`:
$(1 - q^{12}) R(q) = q + q^2 - q^4 + q^5 + 2 q^6 - q^7 - q^8 + 2 q^9 + q^{10} - q^{11}$. -/
theorem one_sub_X_pow_twelve_mul_rationalPartB :
    (1 - PowerSeries.X ^ 12) * rationalPartB =
      PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + PowerSeries.X ^ 5 +
        2 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7 - PowerSeries.X ^ 8 +
          2 * PowerSeries.X ^ 9 + PowerSeries.X ^ 10 - PowerSeries.X ^ 11 := by
  set D : PowerSeries ℤ :=
    (1 - PowerSeries.X) * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)
  set N : PowerSeries ℤ :=
    PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4
  set P : PowerSeries ℤ :=
    PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + PowerSeries.X ^ 5 +
      2 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7 - PowerSeries.X ^ 8 +
        2 * PowerSeries.X ^ 9 + PowerSeries.X ^ 10 - PowerSeries.X ^ 11
  have hfac : 1 - (PowerSeries.X : PowerSeries ℤ) ^ 12 =
      D * ((1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 4)) := by
    dsimp only [D]; ring
  have hpoly : N * ((1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 4)) = P := by
    dsimp only [N, P]; ring
  have hinv := PowerSeries.invOfUnit_mul D 1 (by simp [D])
  rw [rationalPartB_def]
  change (1 - PowerSeries.X ^ 12) * (N * PowerSeries.invOfUnit D 1) = P
  rw [hfac, ← hpoly]
  calc D * ((1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 4)) *
        (N * PowerSeries.invOfUnit D 1)
      = (PowerSeries.invOfUnit D 1 * D) *
          (N * ((1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 4))) := by ring
    _ = N * ((1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 4)) := by
          rw [hinv, one_mul]

/-- Exact $12$-periodic coefficient formula for `rationalPartB`:
$[q^n] R(q) = \rho(n)$ for all $n \in \mathbb{N}$. -/
theorem coeff_rationalPartB_eq_rho (n : ℕ) :
    PowerSeries.coeff n rationalPartB = rho n := by
  set P : PowerSeries ℤ :=
    PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + PowerSeries.X ^ 5 +
      2 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7 - PowerSeries.X ^ 8 +
        2 * PowerSeries.X ^ 9 + PowerSeries.X ^ 10 - PowerSeries.X ^ 11
  set Rrho : PowerSeries ℤ := PowerSeries.mk rho
  have hRrho : (1 - PowerSeries.X ^ 12) * Rrho = P := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp only [Rrho, PowerSeries.coeff_mk]
    by_cases hk : 12 ≤ k
    · rw [ite_eq_left hk, show rho (k - 12) = rho k by rw [← rho_add_twelve, Nat.sub_add_cancel hk],
        sub_self]
      dsimp only [P]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, show k ≠ 1 by omega,
        show k ≠ 2 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega,
        show k ≠ 7 by omega, show k ≠ 8 by omega, show k ≠ 9 by omega, show k ≠ 10 by omega,
        show k ≠ 11 by omega]
    · rw [ite_eq_right hk, sub_zero]
      have hk12 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
          k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
      dsimp only [P]
      rcases hk12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hinv := PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ 12 : PowerSeries ℤ) 1 (by simp)
  have heq : rationalPartB = Rrho := by
    calc rationalPartB
        = (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 12) 1 * (1 - PowerSeries.X ^ 12)) *
            rationalPartB := by rw [hinv, one_mul]
      _ = PowerSeries.invOfUnit (1 - PowerSeries.X ^ 12) 1 *
            ((1 - PowerSeries.X ^ 12) * rationalPartB) := by rw [mul_assoc]
      _ = PowerSeries.invOfUnit (1 - PowerSeries.X ^ 12) 1 * ((1 - PowerSeries.X ^ 12) * Rrho) := by
            rw [one_sub_X_pow_twelve_mul_rationalPartB, hRrho]
      _ = (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 12) 1 * (1 - PowerSeries.X ^ 12)) * Rrho := by
            rw [← mul_assoc]
      _ = Rrho := by rw [hinv, one_mul]
  rw [heq]; simp [Rrho]

/-- Decomposition of $B(q)$ into its $12$-periodic rational part $R(q)$ and false theta block
series $C(q)$: $B(q) = R(q) + C(q)$. -/
theorem genB2Signed_eq_rationalPartB_add :
    genB2Signed = rationalPartB + falseThetaBlockSeries :=
  thm_main2_formal_inv

private lemma rho_mem_mod4 (n : ℕ) :
    (n % 4 = 0 ∨ n % 4 = 3 → rho n ∈ ({0, -1} : Set ℤ)) ∧
    (n % 4 = 1 ∨ n % 4 = 2 → rho n ∈ ({1, 2} : Set ℤ)) := by
  have hm : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨
      n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨
      n % 12 = 10 ∨ n % 12 = 11 := by omega
  rw [rho_mod_twelve]
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [h]
    exact ⟨fun hm4 ↦ by first | (simp; done) | (exfalso; omega),
      fun hm4 ↦ by first | (simp; done) | (exfalso; omega)⟩

/-- Theorem 2 / Conjecture 2 (`thm main-2`, `conj2`):
for every positive integer $n \ge 1$, $b_2''(n) \in \{-1, 0, 1, 2\}$. -/
theorem b2Signed_mem_range {n : ℕ} (hn : 1 ≤ n) :
    b2Signed n ∈ ({-1, 0, 1, 2} : Set ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc : b2Signed (k + 1) =
      rho (k + 1) + PowerSeries.coeff (k + 1) falseThetaBlockSeries := by
    have h := congrArg (PowerSeries.coeff (k + 1)) genB2Signed_eq_rationalPartB_add
    rwa [coeff_genB2Signed, map_add, coeff_rationalPartB_eq_rho] at h
  rw [hc]
  have hR := rho_mem_mod4 (k + 1)
  have hC := falseThetaBlockSeries_coeff_mem_mod4 (k + 1)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR hC ⊢
  rcases (by omega : ((k + 1) % 4 = 0 ∨ (k + 1) % 4 = 3) ∨
      ((k + 1) % 4 = 1 ∨ (k + 1) % 4 = 2)) with h03 | h12
  · rcases hR.1 h03 with hR' | hR' <;> rcases hC.1 h03 with hC' | hC' | hC' <;>
      simp [hR', hC']
  · rcases hR.2 h12 with hR' | hR' <;> rcases hC.2 h12 with hC' | hC' | hC' <;>
      simp [hR', hC']

end TheoremTwo

/-! ### Section 5: Ordinary, fixed-refinement, and exact coefficient corollaries -/

section SectionFiveCorollaries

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
      = PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * ((1 - PowerSeries.X ^ 3) * g) := by
          rw [hmul, mul_one]
    _ = (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * (1 - PowerSeries.X ^ 3)) * g := by
          rw [mul_assoc]
    _ = g := by rw [PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

/-- Corollary 2 (`cor ordinary relation`, `eq ordinary relation`), analytic form over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$,
$(1 + q^2) \sum_{n \ge 0} b_2(n) q^n - (1 + q) \sum_{n \ge 0} a_2(n) q^n = -\frac{q^4}{1 - q^3}$. -/
theorem cor_ordinary_relation_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (1 + q ^ 2) * (∑' n : ℕ, (b2 n : 𝕜) * q ^ n) -
        (1 + q) * (∑' n : ℕ, (a2 n : 𝕜) * q ^ n) =
      -(q ^ 4 / (1 - q ^ 3)) := by
  rw [← calBEval_one, ← calAEval_one]
  exact mainTheorem_master_analytic hq (by simpa using hq)

/-- Corollary 2 (`cor ordinary relation`, `eq ordinary relation`), cleared-denominator formal
power series form in $\mathbb{Z}\llbracket q \rrbracket$:
$(1 - q^3)\big((1 + q^2) \sum_{n \ge 0} b_2(n) q^n -
(1 + q) \sum_{n \ge 0} a_2(n) q^n\big) = -q^4$. -/
theorem cor_ordinary_relation_formal :
    (1 - PowerSeries.X ^ 3) *
        ((1 + PowerSeries.X ^ 2) * genB2 - (1 + PowerSeries.X) * genA2) =
      -PowerSeries.X ^ 4 := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))) mainTheorem_master_formal
  simpa only [map_mul, map_sub, map_add, map_neg, map_one, map_pow, PowerSeries.map_X,
    map_eval_one_calA, map_eval_one_calB] using h

/-- Corollary 2 (`cor ordinary relation`, `eq ordinary relation`), unit-inverse formal power
series form in $\mathbb{Z}\llbracket q \rrbracket$:
$(1 + q^2) \sum_{n \ge 0} b_2(n) q^n - (1 + q) \sum_{n \ge 0} a_2(n) q^n = -q^4 (1 - q^3)^{-1}$. -/
theorem cor_ordinary_relation_formal_inv :
    (1 + PowerSeries.X ^ 2) * genB2 - (1 + PowerSeries.X) * genA2 =
      -(PowerSeries.X ^ 4 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1) := by
  have hinv := PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 (by simp)
  calc (1 + PowerSeries.X ^ 2) * genB2 - (1 + PowerSeries.X) * genA2
      = (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * (1 - PowerSeries.X ^ 3)) *
          ((1 + PowerSeries.X ^ 2) * genB2 - (1 + PowerSeries.X) * genA2) := by
            rw [hinv, one_mul]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1 * (-PowerSeries.X ^ 4) := by
          rw [mul_assoc, cor_ordinary_relation_formal]
    _ = -(PowerSeries.X ^ 4 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1) := by ring

/-- Exact coefficient recurrence implied by Corollary 2 (`cor ordinary relation`):
$b_2(n) + b_2(n - 2) = a_2(n) + a_2(n - 1) - \mathbf{1}_{\{n \ge 4,\, n \equiv 1 \pmod 3\}}$,
with negative-index values equal to $0$. -/
theorem cor_ordinary_relation_coeff (n : ℕ) :
    (b2 n : ℤ) + (if 2 ≤ n then (b2 (n - 2) : ℤ) else 0) =
      (a2 n : ℤ) + (if 1 ≤ n then (a2 (n - 1) : ℤ) else 0) -
        (if 4 ≤ n ∧ n % 3 = 1 then 1 else 0) := by
  have hc := congrArg (PowerSeries.coeff n) cor_ordinary_relation_formal_inv
  have hB : PowerSeries.coeff n ((1 + PowerSeries.X ^ 2) * genB2) =
      (b2 n : ℤ) + (if 2 ≤ n then (b2 (n - 2) : ℤ) else 0) := by
    rw [add_mul, one_mul, map_add, coeff_genB2, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  have hA : PowerSeries.coeff n ((1 + PowerSeries.X) * genA2) =
      (a2 n : ℤ) + (if 1 ≤ n then (a2 (n - 1) : ℤ) else 0) := by
    rw [add_mul, one_mul, show PowerSeries.X * genA2 = PowerSeries.X ^ 1 * genA2 by rw [pow_one],
      map_add, coeff_genA2, PowerSeries.coeff_X_pow_mul']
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

private lemma a2Refined_zero_eq_div_three (n : ℕ) :
    (a2Refined n 0 : ℤ) = (n / 3 : ℤ) ∧ (b2Refined n 0 : ℤ) = (n / 3 : ℤ) := by
  have hevalA : ∀ l k, 2 ≤ l → 1 ≤ k → k ≤ l - 1 →
      PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)) (sliceSeriesA l k) =
        PowerSeries.X ^ (2 * k + l - 1) := fun l k hl hk hkl ↦ by
    have hmul := congrArg (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)))
      (sliceSeriesA_mul_qPochhammer hl hk hkl)
    simp only [map_mul, map_pow, PowerSeries.map_X, TauCeti.map_qPochhammer,
      PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero, zero_mul,
      map_neg, neg_zero, TauCeti.qPochhammer_zero_left, mul_one] at hmul
    exact hmul
  have hevalB : ∀ l k, 2 ≤ l → 1 ≤ k → k ≤ l - 1 →
      PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)) (sliceSeriesB l k) =
        PowerSeries.X ^ (2 * k + l - 1) := fun l k hl hk hkl ↦ by
    have hmul := congrArg (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)))
      (sliceSeriesB_mul_qPochhammer hl hk hkl)
    simp only [map_mul, map_pow, PowerSeries.map_X, TauCeti.map_qPochhammer,
      PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero, zero_mul,
      map_neg, neg_zero, TauCeti.qPochhammer_zero_left, mul_one] at hmul
    exact hmul
  have hsum : (∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1),
      PowerSeries.coeff n (PowerSeries.X ^ (2 * k + l - 1) : PowerSeries ℤ)) = (n / 3 : ℤ) := by
    simp_rw [PowerSeries.coeff_X_pow]
    have hswap : (∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1),
          if n = 2 * k + l - 1 then (1 : ℤ) else 0) =
        ∑ k ∈ Finset.Icc 1 (n / 3),
          ∑ l ∈ Finset.Icc 2 n, if n = 2 * k + l - 1 then (1 : ℤ) else 0 := by
      have hexp :
          (∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1),
            if n = 2 * k + l - 1 then (1 : ℤ) else 0) =
          ∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
            if k ≤ l - 1 ∧ n = 2 * k + l - 1 then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
      rw [hexp, Finset.sum_comm]
      have hcut :
          (∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 2 n,
            if k ≤ l - 1 ∧ n = 2 * k + l - 1 then (1 : ℤ) else 0) =
          ∑ k ∈ Finset.Icc 1 (n / 3), ∑ l ∈ Finset.Icc 2 n,
            if k ≤ l - 1 ∧ n = 2 * k + l - 1 then (1 : ℤ) else 0 := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self n 3))
          fun k hk hnot ↦ ?_
        rw [Finset.mem_Icc] at hk hnot
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Finset.mem_Icc] at hl
        exact ite_eq_right fun ⟨hkl, hnl⟩ ↦ hnot ⟨hk.1, by omega⟩
      rw [hcut]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases heq : n = 2 * k + l - 1
      · simp [heq, show k ≤ l - 1 by omega]
      · simp [heq]
    have hinner : ∀ k ∈ Finset.Icc 1 (n / 3),
        (∑ l ∈ Finset.Icc 2 n, if n = 2 * k + l - 1 then (1 : ℤ) else 0) = 1 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Finset.sum_eq_single (n + 1 - 2 * k)
        (fun l _ hl ↦ ite_eq_right fun h ↦ hl (by omega))
        (fun hm ↦ absurd (Finset.mem_Icc.mpr (by omega)) hm),
        ite_eq_left (by omega)]
    rw [hswap, Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    omega
  have hA : (a2Refined n 0 : ℤ) = (n / 3 : ℤ) := by
    rw [← coeff_coeff_calA, Polynomial.coeff_zero_eq_eval_zero, coeff_calA_eq_sum_slices,
      ← Polynomial.coe_evalRingHom, map_sum]
    refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans hsum
    rw [Finset.mem_Icc] at hl
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hm := congrArg (PowerSeries.coeff n) (hevalA l k hl.1 hk.1 hk.2)
    simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] using hm
  have hB : (b2Refined n 0 : ℤ) = (n / 3 : ℤ) := by
    rw [← coeff_coeff_calB, Polynomial.coeff_zero_eq_eval_zero, coeff_calB_eq_sum_slices,
      ← Polynomial.coe_evalRingHom, map_sum]
    refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans hsum
    rw [Finset.mem_Icc] at hl
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hm := congrArg (PowerSeries.coeff n) (hevalB l k hl.1 hk.1 hk.2)
    simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] using hm
  exact ⟨hA, hB⟩

/-- Corollary 3 (`cor fixed-r`), $r = 0$ case:
$A_0(q) = B_0(q) = \frac{q^3}{(1 - q)(1 - q^3)}$ in cleared-denominator and unit-inverse forms. -/
theorem cor_fixed_r_zero :
    genA2Refined 0 = genB2Refined 0 ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3) * genA2Refined 0 = PowerSeries.X ^ 3 ∧
      genA2Refined 0 =
        PowerSeries.X ^ 3 *
          PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3)) 1 := by
  have heq : genA2Refined 0 = genB2Refined 0 := by
    ext n; rw [coeff_genA2Refined, coeff_genB2Refined, (a2Refined_zero_eq_div_three n).1,
      (a2Refined_zero_eq_div_three n).2]
  have hmul : (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3) * genA2Refined 0 =
      PowerSeries.X ^ 3 := by
    have hstep : (1 - PowerSeries.X) * genA2Refined 0 =
        PowerSeries.mk fun n ↦ if 1 ≤ n ∧ n % 3 = 0 then (1 : ℤ) else 0 := by
      ext n
      rw [sub_mul, one_mul, map_sub,
        show PowerSeries.X * genA2Refined 0 = PowerSeries.X ^ 1 * genA2Refined 0 by rw [pow_one],
        PowerSeries.coeff_X_pow_mul', coeff_genA2Refined, PowerSeries.coeff_mk,
        (a2Refined_zero_eq_div_three n).1]
      by_cases hn1 : 1 ≤ n
      · rw [ite_eq_left hn1, coeff_genA2Refined, (a2Refined_zero_eq_div_three (n - 1)).1]
        by_cases h3 : n % 3 = 0
        · rw [ite_eq_left ⟨hn1, h3⟩]; omega
        · rw [ite_eq_right (fun h ↦ h3 h.2)]; omega
      · rw [ite_eq_right hn1, ite_eq_right (fun h ↦ hn1 h.1)]; omega
    rw [mul_comm (1 - PowerSeries.X) (1 - PowerSeries.X ^ 3), mul_assoc, hstep]
    ext n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    by_cases hn3 : 3 ≤ n
    · rw [ite_eq_left hn3]
      by_cases h3 : n % 3 = 0
      · have hne : n - 3 ≠ 0 → (n - 3) % 3 = 0 := fun _ ↦ by omega
        by_cases hn30 : n = 3
        · subst hn30; simp
        · rw [ite_eq_left ⟨by omega, h3⟩, ite_eq_left ⟨by omega, by omega⟩,
            ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (fun h ↦ h3 h.2), ite_eq_right (fun h ↦ h3 (by omega)),
          ite_eq_right (by omega)]; ring
    · rw [ite_eq_right hn3, sub_zero, ite_eq_right (fun h ↦ hn3 (by omega)),
        ite_eq_right (by omega)]
  have hinv : genA2Refined 0 =
      PowerSeries.X ^ 3 *
        PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3)) 1 := by
    have hu := PowerSeries.invOfUnit_mul
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3) : PowerSeries ℤ) 1 (by simp)
    calc genA2Refined 0
        = (PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3)) 1 *
              ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3))) * genA2Refined 0 := by
            rw [hu, one_mul]
      _ = PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3)) 1 *
            PowerSeries.X ^ 3 := by rw [mul_assoc, hmul]
      _ = PowerSeries.X ^ 3 *
            PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3)) 1 := mul_comm _ _
  exact ⟨heq, hmul, hinv⟩

/-- Corollary 3 (`cor fixed-r`, `eq fixed-r relation`), formal power series relation for every
$r \ge 1$: $(1 + q^2) B_r(q) = (1 + q) A_r(q)$. -/
theorem cor_fixed_r_pos {r : ℕ} (hr : 1 ≤ r) :
    (1 + PowerSeries.X ^ 2) * genB2Refined r = (1 + PowerSeries.X) * genA2Refined r := by
  let extractR (f : PowerSeries (Polynomial ℤ)) : PowerSeries ℤ :=
    PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).coeff r
  have hextract_sub : ∀ f g, extractR (f - g) = extractR f - extractR g := fun f g ↦ by
    ext n; simp [extractR]
  have hextract_add : ∀ f g, extractR (f + g) = extractR f + extractR g := fun f g ↦ by
    ext n; simp [extractR]
  have hextract_X_pow : ∀ (k : ℕ) (f : PowerSeries (Polynomial ℤ)),
      extractR (PowerSeries.X ^ k * f) = PowerSeries.X ^ k * extractR f := fun k f ↦ by
    ext n
    simp only [extractR, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with h <;> simp
  have hextract_A : extractR calA = genA2Refined r := by
    ext n; simp [extractR]
  have hextract_B : extractR calB = genB2Refined r := by
    ext n; simp [extractR]
  have hzero : extractR (-PowerSeries.X ^ 4) = 0 := by
    ext n
    simp only [extractR, PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_X_pow, map_zero]
    split_ifs with h
    · simp [Polynomial.coeff_one, show r ≠ 0 by omega]
    · simp
  have hm := congrArg extractR mainTheorem_master_formal
  set D : PowerSeries (Polynomial ℤ) :=
    (1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA
  have hL1 : extractR ((1 - PowerSeries.X ^ 3) * D) =
      (1 - PowerSeries.X ^ 3) * extractR D := by
    rw [sub_mul, one_mul, hextract_sub, hextract_X_pow, sub_mul, one_mul]
  have hD : extractR D =
      (1 + PowerSeries.X ^ 2) * genB2Refined r - (1 + PowerSeries.X) * genA2Refined r := by
    dsimp only [D]
    rw [hextract_sub, add_mul, one_mul, hextract_add, hextract_X_pow, hextract_B,
      add_mul, one_mul, hextract_add,
      show PowerSeries.X * calA = PowerSeries.X ^ 1 * calA by rw [pow_one],
      hextract_X_pow, pow_one, hextract_A, add_mul, one_mul, add_mul, one_mul]
  rw [hL1, hD, hzero] at hm
  have hinv := PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 (by simp)
  have hmul := congrArg
    (fun p ↦ PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 * p) hm
  rw [← mul_assoc, hinv, one_mul, mul_zero] at hmul
  exact sub_eq_zero.mp hmul

/-- Corollary 3 (`cor fixed-r`, `eq fixed-r coeff relation`), exact coefficient recurrence for
every $r \ge 1$ and $n \in \mathbb{N}$:
$b_2(n; r) + b_2(n - 2; r) = a_2(n; r) + a_2(n - 1; r)$,
with negative-index values equal to $0$. -/
theorem cor_fixed_r_coeff {r n : ℕ} (hr : 1 ≤ r) :
    b2Refined n r + (if 2 ≤ n then b2Refined (n - 2) r else 0) =
      a2Refined n r + (if 1 ≤ n then a2Refined (n - 1) r else 0) := by
  have hc := congrArg (PowerSeries.coeff n) (cor_fixed_r_pos hr)
  rw [add_mul, one_mul, add_mul, one_mul, map_add, map_add, coeff_genB2Refined,
    coeff_genA2Refined, PowerSeries.coeff_X_pow_mul',
    show PowerSeries.X * genA2Refined r = PowerSeries.X ^ 1 * genA2Refined r by rw [pow_one],
    PowerSeries.coeff_X_pow_mul'] at hc
  split_ifs <;> simp only [coeff_genB2Refined, coeff_genA2Refined] at hc <;> omega

/-- Corollary 4 (`cor exact formula for bpp`, `eq exact bpp`):
$b_2''(0) = 0$, and for every $m \ge 0$, $1 \le u \le 8$, and $T_{8m + u - 1} < n \le T_{8m + u}$,
$b_2''(n) = \rho(n) + \mu_u(n) \chi(n - 1)$. -/
theorem cor_b2Signed_exact :
    b2Signed 0 = 0 ∧
      ∀ m u n, 1 ≤ u → u ≤ 8 → tri (8 * m + u - 1) < n → n ≤ tri (8 * m + u) →
        b2Signed n = rho n + muU u n * chi (n - 1) := by
  refine ⟨b2Signed_zero, fun m u n hu1 hu8 h1 h2 ↦ ?_⟩
  have h := congrArg (PowerSeries.coeff n) genB2Signed_eq_rationalPartB_add
  rw [coeff_genB2Signed, map_add, coeff_rationalPartB_eq_rho,
    falseThetaBlockSeries_coeff_eq hu1 hu8 h1 h2] at h
  exact h

end SectionFiveCorollaries

end Papers.arxiv_2606_11011
