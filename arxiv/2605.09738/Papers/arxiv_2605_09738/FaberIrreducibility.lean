module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liubomir Chiriac and Andrei Jorza,
"Lacunary recurrences and 2-adic properties of Eisenstein series", arXiv:2605.09738
(2026-06-02), https://arxiv.org/abs/2605.09738v2. Original paper copyright (c) 2026 Liubomir
Chiriac and Andrei Jorza, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Papers.arxiv_2605_09738.LowerBoundAndMin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Irreducibility of Faber Polynomials of Dyadic Eisenstein Combinations

This module formalizes Section 5 of the paper, proving Theorem
`FaberIrred` and Theorem `t:linearcombo` on canonical level-one modular forms
`ModularForm 𝒮ℒ` and their rational Faber polynomials `ModularForm.ratLevelOneFaberPoly` in
$\mathbb{Q}[X]$.

## Main declarations

- `eisensteinFaberPoly`, `monic_eisensteinFaberPoly`, `natDegree_eisensteinFaberPoly`,
  `coeff_eisensteinFaberPoly_lt`: the rational Faber polynomial $T_D(X) \in \mathbb{Q}[X]$ of
  $E_{12 D}$ ($D \ge 1$) and its explicit binomial-rational coefficient formula $t_{12 D, r}$
  for $0 \le r < D$.
- `v2_coeff_zero_eisensteinFaberPoly`, `v2_coeff_eisensteinFaberPoly_ge`: when $D$ is a power of
  $2$, $v_2(t_{12 D, 0}) = 8 D - 1$ and $v_2(t_{12 D, r}) \ge 8(D - r) + 1$ for $0 < r < D$.
- `eisensteinSqAdd`, `eisensteinSqAdd_apply`, `eisensteinSqAdd_mem_ratModularForms`,
  `monicEisensteinSqAddFaberPoly`, `v2_coeff_zero_monicEisensteinSqAddFaberPoly`,
  `v2_coeff_lt_monicEisensteinSqAddFaberPoly`, `v2_coeff_mid_monicEisensteinSqAddFaberPoly`,
  `v2_coeff_gt_monicEisensteinSqAddFaberPoly`, `faber_irred`: the weight-$2k$ modular form
  $E_k^2 + E_{2k}$, its three-range Faber coefficient valuation bounds, and
  **Theorem `FaberIrred`**.
- `dyadicEisensteinCombo`, `dyadicEisensteinCombo_apply`,
  `dyadicEisensteinCombo_mem_ratModularForms`, `faber_irred_linear_combo`,
  `faber_irred_linear_combo_Icc`: the weight-$(2^\ell k)$ dyadic linear combination
  $\sum_{j = 1}^t m_j E_{2^{a_j} k}^{2^{\ell - a_j}}$ and **Theorem `t:linearcombo`**.
- `faber_irred_twelve`, `faber_irred_linear_combo_witness`: unconditional concrete instantiations
  on $E_{12}^2 + E_{24}$ (weight $24$) and $3 E_{12}^4 - E_{24}^2 + 4 E_{48}$ (weight $48$).

## Source correspondence

- `EisenRecCoefv3.tex`:
  - Section 1 (`\label{FaberIrred}`, lines 84–86; `\label{t:linearcombo}`, lines 96–98).
  - Section 5 (`\label{application}`, lines 397–595): explicit formula for $t_{k, r}$ (line 420),
    $2$-adic valuation bounds (lines 425–434), three-range analysis for $E_k^2 + E_{2k}$
    (lines 435–453), Newton polygon interpretation (lines 457–466), and trinomial valuation proof
    of Theorem `t:linearcombo` (lines 472–595).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_09738

open UpperHalfPlane _root_.ModularForm
open _root_.Polynomial hiding bernoulli
open scoped MatrixGroups ModularForm Papers.arxiv_2605_09738

/-! ### 1. Arithmetic and Valuation Helpers -/

private lemma zero_le_v2_natCast (n : ℕ) : ((0 : ℤ) : WithTop ℤ) ≤ v2 (n : ℚ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [v2_natCast hn]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.zero_le _)

private lemma zero_le_v2_intCast (z : ℤ) : ((0 : ℤ) : WithTop ℤ) ≤ v2 (z : ℚ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [v2_intCast hz]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.zero_le _)

private lemma v2_intCast_of_odd {z : ℤ} (hz : Odd z) : v2 (z : ℚ) = 0 := by
  have hz_ne : z ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℤ)) hz
  have hnot : ¬ 2 ∣ z.natAbs := by
    intro h
    have h2 : (2 : ℤ) ∣ z := Int.natCast_dvd.mpr h
    rcases hz with ⟨k, rfl⟩; omega
  have hm0 : multiplicity 2 z.natAbs = 0 := by
    by_contra hne
    have hdvd : 2 ^ 1 ∣ z.natAbs :=
      (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hz_ne)).mpr (Nat.pos_of_ne_zero hne)
    exact hnot (by simpa using hdvd)
  rw [v2_intCast hz_ne, hm0]; rfl

private lemma v2_intCast_of_even_half_odd {M : ℤ} (heven : Even M) (hodd : Odd (M / 2)) :
    M ≠ 0 ∧ v2 (M : ℚ) = 1 := by
  rcases heven with ⟨u, hu⟩
  have hu_eq : M / 2 = u := by omega
  rw [hu_eq] at hodd
  have hM : (M : ℚ) = 2 * (u : ℚ) := by rw [hu]; push_cast; ring
  have hM0 : M ≠ 0 := by
    intro h0; rw [h0] at hu
    have hu0 : u = 0 := by omega
    rw [hu0] at hodd
    exact (by decide : ¬ Odd (0 : ℤ)) hodd
  refine ⟨hM0, ?_⟩
  rw [hM, v2_mul, v2_two, v2_intCast_of_odd hodd, add_zero]

private lemma v2_two_pow (n : ℕ) : v2 ((2 : ℚ) ^ n) = ((n : ℤ) : WithTop ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [v2_pow_of_ne_zero two_ne_zero, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.self one_lt_two, mul_one]

private lemma v2_odd_nat_pow {p : ℕ} (hp : Odd p) (n : ℕ) : v2 ((p : ℚ) ^ n) = 0 := by
  have hv : v2 (p : ℚ) = 0 := by
    simpa using v2_intCast_of_odd (z := (p : ℤ))
      (by rcases hp with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩)
  obtain ⟨hp0, hvp⟩ := v2_eq_coe_iff.mp hv
  rw [v2_pow_of_ne_zero hp0, hvp, mul_zero]; rfl

private lemma v2_neg_one_pow (n : ℕ) : v2 ((-1 : ℚ) ^ n) = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, v2_one]
  · rw [ho.neg_one_pow, v2_neg, v2_one]

private lemma ceil_div_spec {A d : ℤ} (hd : 0 < d) :
    let q := (A + d - 1) / d
    A ≤ d * q ∧ ∀ v : ℤ, A ≤ d * v → q ≤ v := by
  intro q
  have hdiv : d * q + (A + d - 1) % d = A + d - 1 := Int.mul_ediv_add_emod (A + d - 1) d
  have hrem0 : 0 ≤ (A + d - 1) % d := Int.emod_nonneg _ hd.ne'
  have hremlt : (A + d - 1) % d < d := Int.emod_lt_of_pos _ hd
  refine ⟨by linarith, fun v hv ↦ ?_⟩
  by_contra hlt
  have hvq : v + 1 ≤ q := by omega
  have hmul : d * (v + 1) ≤ d * q := mul_le_mul_of_nonneg_left hvq hd.le
  linarith

private lemma coprime_natAbs_of_odd_two_pow {h : ℤ} (hh : Odd h) (m : ℕ) :
    h.natAbs.Coprime (2 ^ m) := by
  refine (Nat.Coprime.pow_left m ?_).symm
  refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd ↦ ?_
  have h2 : (2 : ℤ) ∣ h := Int.natCast_dvd.mpr hdvd
  rcases hh with ⟨k, rfl⟩
  omega

private lemma v2_div_two {q : ℚ} {m : ℤ} (hq : ((m + 1 : ℤ) : WithTop ℤ) ≤ v2 q) :
    (m : WithTop ℤ) ≤ v2 ((1 / 2 : ℚ) * q) := by
  have hv_half : v2 (1 / 2 : ℚ) = ((-1 : ℤ) : WithTop ℤ) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [v2_div_of_ne_zero one_ne_zero two_ne_zero, padicValRat.one,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self one_lt_two]
    rfl
  rw [v2_mul, hv_half]
  have hsum : (m : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) + ((m + 1 : ℤ) : WithTop ℤ) := by
    rw [← WithTop.coe_add]; congr 1; ring
  rw [hsum]
  exact add_le_add (le_refl _) hq

/-! ### 2. Rational Faber Polynomial $T_D(X)$ of $E_{12 D}$ and Coefficients $t_{12 D, r}$ -/

private lemma even_twelve_mul (D : ℕ) : Even (12 * D) := ⟨6 * D, by ring⟩

private lemma even_two_mul_nat (n : ℕ) : Even (2 * n) := ⟨n, by ring⟩

private lemma coeff_pow_zero (P : ℚ[X]) (n : ℕ) : (P ^ n).coeff 0 = (P.coeff 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_coeff_zero, ih, pow_succ]

/-- The normalized Eisenstein series $E_{12 D}$ ($D \ge 1$) packaged as an element of
`ModularForm.ratModularForms (12 * D)`. -/
def eisensteinRatForm (D : ℕ) (hD : 1 ≤ D) : ModularForm.ratModularForms (12 * D) :=
  ⟨_root_.ModularForm.E (by omega : 3 ≤ 12 * D),
    ModularForm.E_mem_ratModularForms (by omega) (even_twelve_mul D)⟩

private lemma eisensteinRatForm_def (D : ℕ) (hD : 1 ≤ D) :
    eisensteinRatForm D hD =
      ⟨_root_.ModularForm.E (by omega : 3 ≤ 12 * D),
        ModularForm.E_mem_ratModularForms (by omega) (even_twelve_mul D)⟩ := by
  rw [eisensteinRatForm]

/-- The rational Faber polynomial $T_D(X) \in \mathbb{Q}[X]$ associated to $E_{12 D}$ ($D \ge 1$),
satisfying $T_D(j(\tau)) = E_{12 D}(\tau) / \Delta(\tau)^D$. -/
def eisensteinFaberPoly (D : ℕ) (hD : 1 ≤ D) : ℚ[X] :=
  ModularForm.ratLevelOneFaberPoly (even_twelve_mul D) (by omega : 4 ≤ 12 * D)
    (eisensteinRatForm D hD)

private lemma eisensteinFaberPoly_def (D : ℕ) (hD : 1 ≤ D) :
    eisensteinFaberPoly D hD =
      ModularForm.ratLevelOneFaberPoly (even_twelve_mul D) (by omega : 4 ≤ 12 * D)
        (eisensteinRatForm D hD) := by
  rw [eisensteinFaberPoly]

/-- `eisensteinFaberPoly D hD` is monic in $\mathbb{Q}[X]$. -/
theorem monic_eisensteinFaberPoly (D : ℕ) (hD : 1 ≤ D) :
    (eisensteinFaberPoly D hD).Monic := by
  rw [eisensteinFaberPoly_def, eisensteinRatForm_def]
  exact ModularForm.monic_ratLevelOneFaberPoly_E (k := 12 * D) (even_twelve_mul D)
    (by omega) (by omega)

/-- `eisensteinFaberPoly D hD` has degree $D$. -/
@[simp]
theorem natDegree_eisensteinFaberPoly (D : ℕ) (hD : 1 ≤ D) :
    (eisensteinFaberPoly D hD).natDegree = D := by
  rw [eisensteinFaberPoly_def, eisensteinRatForm_def]
  exact ModularForm.natDegree_ratLevelOneFaberPoly_twelve_mul_E (D := D) (even_twelve_mul D)
    (by omega) (by omega)

/-- The degree-$D$ coefficient of `eisensteinFaberPoly D hD` is $1$. -/
@[simp]
theorem coeff_self_eisensteinFaberPoly (D : ℕ) (hD : 1 ≤ D) :
    (eisensteinFaberPoly D hD).coeff D = 1 := by
  have hdeg := natDegree_eisensteinFaberPoly D hD
  have hmon := (monic_eisensteinFaberPoly D hD).coeff_natDegree
  rwa [hdeg] at hmon

/-- Pointwise evaluation $T_D(j(\tau)) = E_{12 D}(\tau) / \Delta(\tau)^D$ on $\mathbb{H}$. -/
theorem aeval_j_eisensteinFaberPoly (D : ℕ) (hD : 1 ≤ D) (τ : ℍ) :
    aeval (TauCeti.ModularForm.j τ) (eisensteinFaberPoly D hD) =
      _root_.ModularForm.E (by omega : 3 ≤ 12 * D) τ / discriminant τ ^ D := by
  rw [eisensteinFaberPoly_def, ModularForm.aeval_j_ratLevelOneFaberPoly_twelve_mul,
    eisensteinRatForm_def]

/-- Explicit binomial-rational formula for the $X^r$-coefficient $t_{12 D, r}$ ($0 \le r < D$) of
$E_{12 D} / \Delta^D$. -/
theorem coeff_eisensteinFaberPoly_lt {D r : ℕ} (hD : 1 ≤ D) (hr : r < D) :
    (eisensteinFaberPoly D hD).coeff r =
      ModularForm.piPowDivZetaTwelve D * (-1 : ℚ) ^ (D - r) *
        ∑ a ∈ Finset.Icc 0 r,
          wCoeff (3 * a) (12 * D) *
            ((2 : ℚ) ^ (8 * D - 6 * r - 2 * a - 1) /
              ((3 : ℚ) ^ (3 * D + 3 * r) * (5 : ℚ) ^ (2 * D + a) *
                (7 : ℚ) ^ (2 * D - 2 * a))) *
            ((D - a).choose (D - r) : ℚ) := by
  rw [eisensteinFaberPoly_def, ModularForm.ratLevelOneFaberPoly_eq_sum,
    ModularForm.faberQuotientD_twelve_mul, finsetSum_coeff]
  have hbij : (∑ ab : _root_.ModularForm.monomialBasisFinset (12 * D),
        (C (ModularForm.ratEisensteinRepr (12 * D) ab (eisensteinRatForm D hD)) *
          ((X : ℚ[X]) ^ (ab.1.1 / 3) * (X - C 1728) ^ (D - ab.1.1 / 3))).coeff r) =
      ∑ a ∈ Finset.Icc 0 D,
        if ha : a ≤ D then
          (C (ModularForm.ratEisensteinRepr (12 * D)
              ⟨(3 * a, 2 * (D - a)),
                _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by omega)⟩
              (eisensteinRatForm D hD)) *
            ((X : ℚ[X]) ^ a * (X - C 1728) ^ (D - a))).coeff r
        else 0 := by
    symm
    refine Finset.sum_bij (fun a ha ↦
        ⟨(3 * a, 2 * (D - a)),
          _root_.ModularForm.mem_monomialBasisFinset_iff.mpr
            (by have := Finset.mem_Icc.mp ha; omega)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ heq ↦ by
        have h1 := congrArg (fun x : _root_.ModularForm.monomialBasisFinset (12 * D) ↦ x.1.1) heq
        dsimp only at h1; omega)
      (fun ab _ ↦ by
        have hab := _root_.ModularForm.mem_monomialBasisFinset_iff.mp ab.2
        refine ⟨ab.1.1 / 3, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
        exact Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
      (fun a ha ↦ by
        have haD : a ≤ D := (Finset.mem_Icc.mp ha).2
        rw [dite_eq_left haD]
        have hdiv3 : 3 * a / 3 = a := by omega
        simp only [hdiv3])
  rw [hbij]
  have hsub : Finset.Icc 0 r ⊆ Finset.Icc 0 D :=
    Finset.Icc_subset_Icc_right hr.le
  rw [← Finset.sum_subset hsub]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have har : a ≤ r := (Finset.mem_Icc.mp ha).2
    have haD : a ≤ D := le_trans har hr.le
    rw [dite_eq_left haD, coeff_C_mul, eisensteinRatForm_def,
      ratEisensteinRepr_E_twelve_mul hD haD,
      ModularForm.coeff_X_pow_mul_X_sub_C_1728_pow haD r,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨har, hr.le⟩ h)]
    have h1728 : (-1728 : ℚ) ^ (D - r) =
        (-1 : ℚ) ^ (D - r) * (2 : ℚ) ^ (6 * (D - r)) * (3 : ℚ) ^ (3 * (D - r)) := by
      rw [show (-1728 : ℚ) = (-1 : ℚ) * (2 : ℚ) ^ 6 * (3 : ℚ) ^ 3 by norm_num,
        mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h45 : (45 : ℚ) ^ (3 * a) = (3 : ℚ) ^ (6 * a) * (5 : ℚ) ^ (3 * a) := by
      rw [show (45 : ℚ) = (3 : ℚ) ^ 2 * 5 by norm_num, mul_pow, ← pow_mul,
        show 2 * (3 * a) = 6 * a by ring]
    have h945 : (945 : ℚ) ^ (2 * (D - a)) =
        (3 : ℚ) ^ (6 * (D - a)) * (5 : ℚ) ^ (2 * (D - a)) * (7 : ℚ) ^ (2 * (D - a)) := by
      rw [show (945 : ℚ) = (3 : ℚ) ^ 3 * 5 * 7 by norm_num, mul_pow, mul_pow, ← pow_mul,
        show 3 * (2 * (D - a)) = 6 * (D - a) by ring]
    have hpow2 : (2 : ℚ) ^ (2 * D - 2 * a) * (2 : ℚ) ^ (6 * (D - r)) =
        2 * (2 : ℚ) ^ (8 * D - 6 * r - 2 * a - 1) := by
      rw [← pow_add, ← pow_succ',
        show 8 * D - 6 * r - 2 * a - 1 + 1 = (2 * D - 2 * a) + 6 * (D - r) by omega]
    have hpow3 : (3 : ℚ) ^ (6 * a) * (3 : ℚ) ^ (6 * (D - a)) =
        (3 : ℚ) ^ (3 * (D - r)) * (3 : ℚ) ^ (3 * D + 3 * r) := by
      rw [← pow_add, ← pow_add, show 6 * a + 6 * (D - a) = 3 * (D - r) + (3 * D + 3 * r) by omega]
    have hpow5 : (5 : ℚ) ^ (3 * a) * (5 : ℚ) ^ (2 * (D - a)) = (5 : ℚ) ^ (2 * D + a) := by
      rw [← pow_add, show 3 * a + 2 * (D - a) = 2 * D + a by omega]
    have h3ne : (3 : ℚ) ^ (3 * (D - r)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3Dne : (3 : ℚ) ^ (3 * D + 3 * r) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h5ne : (5 : ℚ) ^ (2 * D + a) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h7ne : (7 : ℚ) ^ (2 * D - 2 * a) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h1728, h45, h945, show 2 * (D - a) = 2 * D - 2 * a by omega]
    have hden : (3 : ℚ) ^ (6 * a) * (5 : ℚ) ^ (3 * a) *
          ((3 : ℚ) ^ (6 * (D - a)) * (5 : ℚ) ^ (2 * D - 2 * a) * (7 : ℚ) ^ (2 * D - 2 * a)) =
        (3 : ℚ) ^ (3 * (D - r)) *
          ((3 : ℚ) ^ (3 * D + 3 * r) * (5 : ℚ) ^ (2 * D + a) * (7 : ℚ) ^ (2 * D - 2 * a)) := by
      calc (3 : ℚ) ^ (6 * a) * (5 : ℚ) ^ (3 * a) *
            ((3 : ℚ) ^ (6 * (D - a)) * (5 : ℚ) ^ (2 * D - 2 * a) * (7 : ℚ) ^ (2 * D - 2 * a))
        _ = ((3 : ℚ) ^ (6 * a) * (3 : ℚ) ^ (6 * (D - a))) *
              ((5 : ℚ) ^ (3 * a) * (5 : ℚ) ^ (2 * (D - a))) * (7 : ℚ) ^ (2 * D - 2 * a) := by
            rw [show 2 * D - 2 * a = 2 * (D - a) by omega]; ring
        _ = (3 : ℚ) ^ (3 * (D - r)) *
              ((3 : ℚ) ^ (3 * D + 3 * r) * (5 : ℚ) ^ (2 * D + a) * (7 : ℚ) ^ (2 * D - 2 * a)) := by
            rw [hpow3, hpow5]; ring
    have h2r_ne : (2 : ℚ) ^ (6 * (D - r)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpow2' : (2 : ℚ) ^ (2 * D - 2 * a) =
        2 * (2 : ℚ) ^ (8 * D - 6 * r - 2 * a - 1) / (2 : ℚ) ^ (6 * (D - r)) := by
      rw [eq_div_iff h2r_ne, hpow2]
    rw [hden, hpow2']
    field_simp [h2r_ne, h3ne, h3Dne, h5ne, h7ne]
  · intro a ha hnot
    have haD : a ≤ D := (Finset.mem_Icc.mp ha).2
    have hnot_ar : ¬ (a ≤ r ∧ r ≤ D) := fun h ↦ hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le _, h.1⟩)
    rw [dite_eq_left haD, coeff_C_mul, ModularForm.coeff_X_pow_mul_X_sub_C_1728_pow haD r,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_ar), mul_zero]

private lemma v2_piPowDivZetaTwelve_of_isPowerOfTwo {D : ℕ} (hD : IsPowerOfTwo D) :
    v2 (ModularForm.piPowDivZetaTwelve D) = 0 := by
  rcases (isPowerOfTwo_def D).mp hD with ⟨m, rfl⟩
  rw [v2_of_ne_zero (ModularForm.piPowDivZetaTwelve_ne_zero _),
    ModularForm.padicValRat_two_piPowDivZetaTwelve_two_pow m]
  rfl

private lemma v2_wCoeff_twelve_mul_of_isPowerOfTwo {D : ℕ} (hD : IsPowerOfTwo D) :
    v2 (wCoeff 0 (12 * D)) = 0 ∧
      v2 (wCoeff (3 * D) (12 * D)) = 1 ∧
      ∀ a : ℕ, 1 ≤ a → a < D → ((2 : ℤ) : WithTop ℤ) ≤ v2 (wCoeff (3 * a) (12 * D)) := by
  have hD1 : 1 ≤ D := hD.pos
  have h2D_pow : IsPowerOfTwo (2 * D) := isPowerOfTwo_two_mul_iff.mpr hD
  obtain ⟨h_n, h_0, h_other⟩ := min_witness_part_b (n := 2 * D) (by omega) h2D_pow
  have h12 : 12 * D = 6 * (2 * D) := by ring
  refine ⟨?_, ?_, fun a ha1 haD ↦ ?_⟩
  · rw [wCoeff_eq_WCoeff (a := 0) (b := 2 * D) (k := 12 * D) (by omega), h12]
    exact h_n
  · rw [wCoeff_eq_WCoeff (a := 3 * D) (b := 0) (k := 12 * D) (by omega), h12]
    exact h_0
  · rw [wCoeff_eq_WCoeff (a := 3 * a) (b := 2 * (D - a)) (k := 12 * D) (by omega), h12]
    have hgt := h_other (2 * (D - a)) (by omega) (by omega)
    rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, coe_lt_v2_iff] at hgt
    rw [coe_le_v2_iff]
    rcases hgt with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (by omega)

private lemma v2_odd_denom (e3 e5 e7 : ℕ) :
    v2 ((3 : ℚ) ^ e3 * (5 : ℚ) ^ e5 * (7 : ℚ) ^ e7) = 0 := by
  rw [v2_mul, v2_mul,
    show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, v2_odd_nat_pow ⟨1, by norm_num⟩,
    show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, v2_odd_nat_pow ⟨2, by norm_num⟩,
    show (7 : ℚ) = ((7 : ℕ) : ℚ) by norm_num, v2_odd_nat_pow ⟨3, by norm_num⟩,
    add_zero, add_zero]

private lemma v2_div_odd_denom (x : ℚ) (e3 e5 e7 : ℕ) :
    v2 (x / ((3 : ℚ) ^ e3 * (5 : ℚ) ^ e5 * (7 : ℚ) ^ e7)) = v2 x := by
  obtain ⟨hne, hpad⟩ := v2_eq_coe_iff.mp (v2_odd_denom e3 e5 e7)
  rw [v2_div x hne, hpad, neg_zero, WithTop.coe_zero, add_zero]

/-- When $D$ is a power of $2$, the constant coefficient $t_{12 D, 0}$ of `eisensteinFaberPoly`
satisfies $v_2(t_{12 D, 0}) = 8 D - 1$. -/
theorem v2_coeff_zero_eisensteinFaberPoly {D : ℕ} (hD : IsPowerOfTwo D) :
    v2 ((eisensteinFaberPoly D hD.pos).coeff 0) = ((8 * (D : ℤ) - 1 : ℤ) : WithTop ℤ) := by
  have hD1 : 1 ≤ D := hD.pos
  rw [coeff_eisensteinFaberPoly_lt hD1 (by omega : 0 < D),
    show Finset.Icc 0 0 = ({0} : Finset ℕ) from rfl, Finset.sum_singleton]
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.choose_self, Nat.cast_one, mul_one]
  rw [v2_mul, v2_mul, v2_piPowDivZetaTwelve_of_isPowerOfTwo hD, v2_neg_one_pow,
    v2_mul, (v2_wCoeff_twelve_mul_of_isPowerOfTwo hD).1, v2_div_odd_denom,
    v2_two_pow]
  simp only [zero_add]
  congr 1
  omega

/-- When $D$ is a power of $2$ and $0 < r < D$, the $X^r$-coefficient $t_{12 D, r}$ of
`eisensteinFaberPoly` satisfies $v_2(t_{12 D, r}) \ge 8(D - r) + 1$. -/
theorem v2_coeff_eisensteinFaberPoly_ge {D r : ℕ} (hD : IsPowerOfTwo D)
    (hr0 : 0 < r) (hrD : r < D) :
    ((8 * ((D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
      v2 ((eisensteinFaberPoly D hD.pos).coeff r) := by
  have hD1 : 1 ≤ D := hD.pos
  obtain ⟨hw0, _, hw_ge⟩ := v2_wCoeff_twelve_mul_of_isPowerOfTwo hD
  rw [coeff_eisensteinFaberPoly_lt hD1 hrD, v2_mul, v2_mul,
    v2_piPowDivZetaTwelve_of_isPowerOfTwo hD, v2_neg_one_pow, zero_add, zero_add]
  refine v2_sum_ge _ _ fun a ha ↦ ?_
  have har : a ≤ r := (Finset.mem_Icc.mp ha).2
  rw [v2_mul, v2_mul, v2_div_odd_denom, v2_two_pow]
  have hch : ((0 : ℤ) : WithTop ℤ) ≤ v2 (((D - a).choose (D - r) : ℚ)) :=
    zero_le_v2_natCast _
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [Nat.mul_zero, Nat.sub_zero, hw0, zero_add]
    have hle : ((8 * ((D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
        ((((8 * D - 6 * r - 1 : ℕ) : ℤ) + 0 : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by omega)
    exact le_trans hle (by rw [WithTop.coe_add]; exact add_le_add (le_refl _) hch)
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have hw_a := hw_ge a ha1 (lt_of_le_of_lt har hrD)
    have hle : ((8 * ((D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
        (((2 : ℤ) + ((8 * D - 6 * r - 2 * a - 1 : ℕ) : ℤ) + 0 : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by omega)
    refine le_trans hle ?_
    rw [WithTop.coe_add, WithTop.coe_add]
    exact add_le_add (add_le_add hw_a (le_refl _)) hch

/-! ### 3. Trinomial Power Coefficient Bound for $T_{D'}(X)^N$ -/

private def faberMidPoly (D' : ℕ) (hD' : 1 ≤ D') : ℚ[X] :=
  ∑ v ∈ Finset.Ioo 0 D', C ((eisensteinFaberPoly D' hD').coeff v) * X ^ v

private lemma eisensteinFaberPoly_eq_trinomial (D' : ℕ) (hD' : 1 ≤ D') :
    eisensteinFaberPoly D' hD' =
      (C ((eisensteinFaberPoly D' hD').coeff 0) + X ^ D') + faberMidPoly D' hD' := by
  ext u
  rw [coeff_add, coeff_add, coeff_C, coeff_X_pow, faberMidPoly, finsetSum_coeff]
  have hsum : (∑ x ∈ Finset.Ioo 0 D',
        (C ((eisensteinFaberPoly D' hD').coeff x) * (X : ℚ[X]) ^ x).coeff u) =
      if 0 < u ∧ u < D' then (eisensteinFaberPoly D' hD').coeff u else 0 := by
    split_ifs with hu
    · rw [Finset.sum_eq_single u]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro v _ hvu
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right hvu.symm, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Ioo.mpr hu) hnot
    · refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_ioo := Finset.mem_Ioo.mp hv
      have hne : u ≠ v := fun huv ↦ hu (huv ▸ hv_ioo)
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
  rw [hsum]
  rcases eq_or_ne u 0 with rfl | hu0
  · have h0D : ¬ (0 = D') := by omega
    simp [h0D]
  · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
    rcases lt_trichotomy u D' with hlt | heq | hgt
    · simp [hu0, hlt.ne, hu_pos, hlt]
    · subst heq
      simp [hu0, coeff_self_eisensteinFaberPoly u hD']
    · have h0 : (eisensteinFaberPoly D' hD').coeff u = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_eisensteinFaberPoly D' hD'])
      have hnot : ¬ (0 < u ∧ u < D') := by omega
      simp [hu0, hgt.ne', hnot, h0]

private lemma faberMidPoly_pow_coeff_spec {D' : ℕ} (hD' : IsPowerOfTwo D') (c_cnt s : ℕ) :
    (((faberMidPoly D' hD'.pos ^ c_cnt).coeff s ≠ 0 → s ≤ c_cnt * (D' - 1)) ∧
      (((8 * (c_cnt : ℤ) * (D' : ℤ) - 8 * (s : ℤ) + (c_cnt : ℤ)) : ℤ) : WithTop ℤ) ≤
        v2 ((faberMidPoly D' hD'.pos ^ c_cnt).coeff s)) := by
  induction c_cnt generalizing s with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs with hs0
    · subst hs0; simp
    · refine ⟨fun h ↦ absurd rfl h, by simp⟩
  | succ c_cnt ih =>
    have hpow_eq : (faberMidPoly D' hD'.pos ^ (c_cnt + 1)).coeff s =
        ∑ v ∈ Finset.Ioo 0 D',
          if v ≤ s then
            (faberMidPoly D' hD'.pos ^ c_cnt).coeff (s - v) *
              (eisensteinFaberPoly D' hD'.pos).coeff v
          else 0 := by
      rw [pow_succ, faberMidPoly, Finset.mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← mul_assoc, mul_comm _ (C _), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
      split_ifs with hvs
      · ring
      · exact mul_zero _
    rw [hpow_eq]
    refine ⟨fun hnz ↦ ?_, ?_⟩
    · obtain ⟨v, hv_mem, hv_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hv_ioo := Finset.mem_Ioo.mp hv_mem
      split_ifs at hv_nz with hvs
      · have hsv_le := (ih (s - v)).1 (left_ne_zero_of_mul hv_nz)
        have h1 : s - v + v ≤ c_cnt * (D' - 1) + (D' - 1) :=
          Nat.add_le_add hsv_le (by omega)
        calc s = s - v + v := (Nat.sub_add_cancel hvs).symm
          _ ≤ c_cnt * (D' - 1) + (D' - 1) := h1
          _ = (c_cnt + 1) * (D' - 1) := by ring
      · exact absurd rfl hv_nz
    · refine v2_sum_ge _ _ fun v hv_mem ↦ ?_
      have hv_ioo := Finset.mem_Ioo.mp hv_mem
      split_ifs with hvs
      · have h1 := (ih (s - v)).2
        have h2 := v2_coeff_eisensteinFaberPoly_ge hD' hv_ioo.1 hv_ioo.2
        rw [v2_mul]
        have hsum_eq :
            (8 * ((c_cnt + 1 : ℕ) : ℤ) * (D' : ℤ) - 8 * (s : ℤ) + ((c_cnt + 1 : ℕ) : ℤ)) =
            (8 * (c_cnt : ℤ) * (D' : ℤ) - 8 * ((s - v : ℕ) : ℤ) + (c_cnt : ℤ)) +
              (8 * ((D' : ℤ) - (v : ℤ)) + 1) := by
          rw [Nat.cast_sub hvs]; push_cast; ring
        rw [hsum_eq, WithTop.coe_add]
        exact add_le_add h1 h2
      · simp

private lemma one_le_multiplicity_two_choose_of_two_pow {m A : ℕ}
    (hA0 : 0 < A) (hAN : A < 2 ^ m) :
    1 ≤ multiplicity 2 ((2 ^ m).choose A) := by
  have hkum := Nat.popcount_add_add_multiplicity_two_choose A (2 ^ m - A)
  rw [Nat.add_sub_cancel' hAN.le, Nat.popcount_two_pow] at hkum
  have hp1 : 1 ≤ A.popcount := Nat.popcount_pos_iff.mpr hA0
  have hp2 : 1 ≤ (2 ^ m - A).popcount := Nat.popcount_pos_iff.mpr (by omega)
  omega

private lemma v2_coeff_eisensteinFaberPoly_pow_ge {D' N d N₁ r : ℕ}
    (hD' : IsPowerOfTwo D') (hN : IsPowerOfTwo N) (hd : N * D' = d)
    (hN_le : N ≤ N₁) (hr0 : 0 < r) (hrd : r < d) :
    let h : ℤ := 8 * (d : ℤ) - (N₁ : ℤ) - 1
    let q : ℤ := (h * ((d - r : ℕ) : ℤ) + (d : ℤ) - 1) / (d : ℤ)
    ((q + 1 : ℤ) : WithTop ℤ) ≤ v2 (((eisensteinFaberPoly D' hD'.pos) ^ N).coeff r) := by
  intro h q
  have hD'1 : 1 ≤ D' := hD'.pos
  have hN1 : 1 ≤ N := hN.pos
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  let t₀ : ℚ := (eisensteinFaberPoly D' hD'1).coeff 0
  have ht₀_v2 : v2 t₀ = ((8 * (D' : ℤ) - 1 : ℤ) : WithTop ℤ) :=
    v2_coeff_zero_eisensteinFaberPoly hD'
  obtain ⟨ht₀_ne, ht₀_pad⟩ := v2_eq_coe_iff.mp ht₀_v2
  let P_mid : ℚ[X] := faberMidPoly D' hD'1
  have htri : (eisensteinFaberPoly D' hD'1 ^ N).coeff r =
      ∑ C_idx ∈ Finset.range (N + 1),
        ∑ A ∈ Finset.range (N - C_idx + 1),
          if (N - C_idx - A) * D' ≤ r then
            ((N.choose C_idx * (N - C_idx).choose A : ℕ) : ℚ) * t₀ ^ A *
              (P_mid ^ C_idx).coeff (r - (N - C_idx - A) * D')
          else 0 := by
    conv_lhs =>
      rw [eisensteinFaberPoly_eq_trinomial D' hD'1,
        add_comm (C t₀ + X ^ D') P_mid, add_pow]
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun C_idx hC ↦ ?_
    have hC_le : C_idx ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hC)
    rw [add_pow, Finset.mul_sum, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hA_le : A ≤ N - C_idx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
    set B : ℕ := N - C_idx - A
    have hpoly : P_mid ^ C_idx *
          (C t₀ ^ A * ((X : ℚ[X]) ^ D') ^ B * ((N - C_idx).choose A : ℚ[X])) *
          (N.choose C_idx : ℚ[X]) =
        C (((N.choose C_idx * (N - C_idx).choose A : ℕ) : ℚ) * t₀ ^ A) *
          (P_mid ^ C_idx * X ^ (B * D')) := by
      rw [← C_pow, ← pow_mul (X : ℚ[X]) D' B, mul_comm D' B, ← C_eq_natCast, ← C_eq_natCast,
        C_mul, Nat.cast_mul, C_mul]
      ring
    rw [hpoly, coeff_C_mul, coeff_mul_X_pow']
    split_ifs <;> ring
  rw [htri]
  refine v2_sum_ge _ _ fun C_idx hC ↦ v2_sum_ge _ _ fun A hA ↦ ?_
  have hC_le : C_idx ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hC)
  have hA_le : A ≤ N - C_idx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
  set B : ℕ := N - C_idx - A
  have hABC : A + B + C_idx = N := by omega
  split_ifs with hBD
  · by_cases hmid0 : (P_mid ^ C_idx).coeff (r - B * D') = 0
    · simp [hmid0]
    · have hs_le := (faberMidPoly_pow_coeff_spec hD' C_idx (r - B * D')).1 hmid0
      have hr_le_BC : r ≤ (B + C_idx) * D' := by
        have h1 : r - B * D' ≤ C_idx * D' := le_trans hs_le (Nat.mul_le_mul_left _ (by omega))
        calc r = B * D' + (r - B * D') := (Nat.add_sub_cancel' hBD).symm
          _ ≤ B * D' + C_idx * D' := Nat.add_le_add_left h1 _
          _ = (B + C_idx) * D' := by ring
      set mNat : ℕ := N.choose C_idx * (N - C_idx).choose A
      have hmNat_pos : 0 < mNat :=
        Nat.mul_pos (Nat.choose_pos hC_le) (Nat.choose_pos hA_le)
      set w : ℕ := multiplicity 2 mNat
      have hw_v2 : v2 (mNat : ℚ) = ((w : ℤ) : WithTop ℤ) := v2_natCast hmNat_pos.ne'
      have hwC_pos : 1 ≤ w + C_idx := by
        rcases eq_or_ne C_idx 0 with rfl | hC0
        · rw [add_zero]
          have hs0 : r - B * D' = 0 := by omega
          have hr_eq : r = B * D' := by omega
          have hB0 : 0 < B := by
            by_contra hB
            have hBz : B = 0 := by omega
            rw [hBz, zero_mul] at hr_eq
            omega
          have hBN : B < N := by
            by_contra hB
            have hBeq : B = N := by omega
            rw [hBeq, hd] at hr_eq
            omega
          have hA0 : 0 < A := by omega
          have hAN : A < N := by omega
          rcases (isPowerOfTwo_def N).mp hN with ⟨m, hm_eq⟩
          have hmNat_eq : mNat = N.choose A := by simp [mNat]
          dsimp [w]
          rw [hmNat_eq, hm_eq]
          exact one_le_multiplicity_two_choose_of_two_pow hA0 (hm_eq ▸ hAN)
        · omega
      have htA_v2 : v2 (t₀ ^ A) = (((A : ℤ) * (8 * (D' : ℤ) - 1) : ℤ) : WithTop ℤ) := by
        rw [v2_pow_of_ne_zero ht₀_ne, ht₀_pad]
      have hmid_v2 := (faberMidPoly_pow_coeff_spec hD' C_idx (r - B * D')).2
      set V : ℤ := (w : ℤ) + (A : ℤ) * (8 * (D' : ℤ) - 1) +
        (8 * (C_idx : ℤ) * (D' : ℤ) - 8 * ((r - B * D' : ℕ) : ℤ) + (C_idx : ℤ))
      have hterm_ge : (V : WithTop ℤ) ≤
          v2 ((mNat : ℚ) * t₀ ^ A * (P_mid ^ C_idx).coeff (r - B * D')) := by
        rw [v2_mul, v2_mul, hw_v2, htA_v2,
          show V = (w : ℤ) + (A : ℤ) * (8 * (D' : ℤ) - 1) +
            (8 * (C_idx : ℤ) * (D' : ℤ) - 8 * ((r - B * D' : ℕ) : ℤ) + (C_idx : ℤ)) from rfl,
          WithTop.coe_add, WithTop.coe_add]
        exact add_le_add (le_refl _) hmid_v2
      have hV_simp : V = 8 * ((d : ℤ) - (r : ℤ)) - (N : ℤ) + ((B + C_idx : ℕ) : ℤ) +
          ((w + C_idx : ℕ) : ℤ) := by
        dsimp [V]
        have hd_cast : (N : ℤ) * (D' : ℤ) = (d : ℤ) := by exact_mod_cast hd
        have hABC_cast : (A : ℤ) + (B : ℤ) + (C_idx : ℤ) = (N : ℤ) := by exact_mod_cast hABC
        rw [Nat.cast_sub hBD]
        push_cast
        linear_combination (8 * (D' : ℤ) - 1) * hABC_cast + 8 * hd_cast
      have hdV : (d : ℤ) + h * ((d - r : ℕ) : ℤ) ≤ (d : ℤ) * V := by
        have hd_cast : (N : ℤ) * (D' : ℤ) = (d : ℤ) := by exact_mod_cast hd
        have hr_BC_cast : (r : ℤ) ≤ ((B + C_idx : ℕ) : ℤ) * (D' : ℤ) := by
          exact_mod_cast hr_le_BC
        have hwC_cast : (1 : ℤ) ≤ ((w + C_idx : ℕ) : ℤ) := by exact_mod_cast hwC_pos
        have hN_le_cast : (N : ℤ) ≤ (N₁ : ℤ) := by exact_mod_cast hN_le
        have hdr_cast : ((d - r : ℕ) : ℤ) = (d : ℤ) - (r : ℤ) := Nat.cast_sub hrd.le
        have hdr_pos : (1 : ℤ) ≤ (d : ℤ) - (r : ℤ) := by omega
        have hN_nonneg : (0 : ℤ) ≤ (N : ℤ) := by positivity
        dsimp [h]
        rw [hdr_cast, hV_simp]
        have hmul_BC : (N : ℤ) * (r : ℤ) ≤ (d : ℤ) * ((B + C_idx : ℕ) : ℤ) := by
          calc (N : ℤ) * (r : ℤ)
            _ ≤ (N : ℤ) * (((B + C_idx : ℕ) : ℤ) * (D' : ℤ)) :=
                mul_le_mul_of_nonneg_left hr_BC_cast hN_nonneg
            _ = ((N : ℤ) * (D' : ℤ)) * ((B + C_idx : ℕ) : ℤ) := by ring
            _ = (d : ℤ) * ((B + C_idx : ℕ) : ℤ) := by rw [hd_cast]
        have hmul_wC : (d : ℤ) ≤ (d : ℤ) * ((w + C_idx : ℕ) : ℤ) := by nlinarith
        have hmul_N : (N : ℤ) * ((d : ℤ) - (r : ℤ)) ≤ (N₁ : ℤ) * ((d : ℤ) - (r : ℤ)) :=
          mul_le_mul_of_nonneg_right hN_le_cast (by linarith)
        nlinarith
      have hq_le : q ≤ V - 1 :=
        (ceil_div_spec hd_pos).2 (V - 1) (by linarith)
      exact le_trans (WithTop.coe_le_coe.mpr (by omega : q + 1 ≤ V)) hterm_ge
  · simp

/-! ### 4. Dyadic Linear Combinations and Theorem `t:linearcombo` -/

private lemma coe_pow_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne] {k : ℤ}
    (f : ModularForm Γ k) (N : ℕ) (τ : ℍ) :
    (f.pow N) τ = (f τ) ^ N :=
  congrFun (_root_.ModularForm.coe_pow f N) τ

private lemma rat_smul_modularForm_apply {k : ℤ} (q : ℚ) (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    (q • f) τ = (q : ℂ) * f τ := by
  simp [Algebra.smul_def]

private lemma zsmul_modularForm_apply {k : ℤ} (z : ℤ) (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    (z • f) τ = (z : ℂ) * f τ := by
  simp [zsmul_eq_mul]

private lemma E_congr_apply {k₁ k₂ : ℕ} (h1 : 3 ≤ k₁) (h2 : 3 ≤ k₂) (h : k₁ = k₂) (τ : ℍ) :
    _root_.ModularForm.E h1 τ = _root_.ModularForm.E h2 τ := by
  subst h; rfl

/-- The weight-$(2^\ell k)$ level-one modular form $\sum_{j} m_j E_{2^{a_j} k}^{2^{\ell - a_j}}$
($k \ge 3$, $a_j \le \ell$, $m_j \in \mathbb{Z}$). -/
def dyadicEisensteinCombo {k : ℕ} (hk3 : 3 ≤ k) (ℓ : ℕ) {t : ℕ}
    (a : Fin t → ℕ) (ha_le : ∀ j : Fin t, a j ≤ ℓ) (m : Fin t → ℤ) :
    ModularForm 𝒮ℒ (2 ^ ℓ * k : ℕ) :=
  ∑ j : Fin t, m j • ModularForm.mcast
    (by
      have hpow : 2 ^ (ℓ - a j) * 2 ^ a j = 2 ^ ℓ := by
        rw [← pow_add, Nat.sub_add_cancel (ha_le j)]
      exact_mod_cast (calc 2 ^ (ℓ - a j) * (2 ^ a j * k)
        _ = (2 ^ (ℓ - a j) * 2 ^ a j) * k := by ring
        _ = 2 ^ ℓ * k := by rw [hpow]))
    ((_root_.ModularForm.E (by
      have : 1 ≤ 2 ^ a j := Nat.one_le_pow _ 2 (by decide)
      nlinarith : 3 ≤ 2 ^ a j * k)).pow (2 ^ (ℓ - a j)))

/-- Pointwise evaluation of `dyadicEisensteinCombo` on $\mathbb{H}$. -/
@[simp]
theorem dyadicEisensteinCombo_apply {k : ℕ} (hk3 : 3 ≤ k) (ℓ : ℕ) {t : ℕ}
    (a : Fin t → ℕ) (ha_le : ∀ j : Fin t, a j ≤ ℓ) (m : Fin t → ℤ) (τ : ℍ) :
    dyadicEisensteinCombo hk3 ℓ a ha_le m τ =
      ∑ j : Fin t, (m j : ℂ) *
        (_root_.ModularForm.E (by
          have : 1 ≤ 2 ^ a j := Nat.one_le_pow _ 2 (by decide)
          nlinarith : 3 ≤ 2 ^ a j * k) τ) ^ (2 ^ (ℓ - a j)) := by
  simp only [dyadicEisensteinCombo, sum_apply, zsmul_modularForm_apply, ModularForm.mcast_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coe_pow_apply]

/-- Every `dyadicEisensteinCombo` of even base weight $k \ge 3$ has rational $q$-expansion
coefficients (`ModularForm.ratModularForms`). -/
theorem dyadicEisensteinCombo_mem_ratModularForms {k : ℕ} (hk : Even k) (hk3 : 3 ≤ k)
    (ℓ : ℕ) {t : ℕ} (a : Fin t → ℕ) (ha_le : ∀ j : Fin t, a j ≤ ℓ) (m : Fin t → ℤ) :
    dyadicEisensteinCombo hk3 ℓ a ha_le m ∈ ModularForm.ratModularForms (2 ^ ℓ * k) := by
  rw [dyadicEisensteinCombo]
  refine ModularForm.sum_mem_ratModularForms Finset.univ fun j _ ↦ ?_
  refine ModularForm.zsmul_mem_ratModularForms (m j) ?_
  refine ModularForm.pow_mem_ratModularForms (2 ^ (ℓ - a j)) _ ?_
  exact ModularForm.E_mem_ratModularForms _
    (by rcases hk with ⟨u, rfl⟩; exact ⟨2 ^ a j * u, by ring⟩)

private lemma even_two_pow_twelve_mul (ℓ D : ℕ) : Even (2 ^ ℓ * (12 * D)) :=
  ⟨2 ^ ℓ * (6 * D), by ring⟩

private lemma ratFaberPoly_dyadicEisensteinCombo_eq {D : ℕ} (hD : 1 ≤ D) (ℓ : ℕ) {t : ℕ}
    (a : Fin t → ℕ) (ha_le : ∀ j : Fin t, a j ≤ ℓ) (m : Fin t → ℤ) :
    ModularForm.ratLevelOneFaberPoly
        (even_two_pow_twelve_mul ℓ D)
        (by have := Nat.one_le_pow ℓ 2 (by decide); nlinarith : 4 ≤ 2 ^ ℓ * (12 * D))
        ⟨dyadicEisensteinCombo (by omega : 3 ≤ 12 * D) ℓ a ha_le m,
          dyadicEisensteinCombo_mem_ratModularForms (even_twelve_mul D) (by omega) ℓ a ha_le m⟩ =
      ∑ j : Fin t, C (m j : ℚ) *
        eisensteinFaberPoly (2 ^ a j * D)
          (by have := Nat.one_le_pow (a j) 2 (by decide); nlinarith) ^ (2 ^ (ℓ - a j)) := by
  let d : ℕ := 2 ^ ℓ * D
  have hw_eq : (2 ^ ℓ * (12 * D) : ℕ) = 12 * d := by dsimp [d]; ring
  have hcast_top : ((2 ^ ℓ * (12 * D) : ℕ) : ℤ) = ((12 * d : ℕ) : ℤ) := by exact_mod_cast hw_eq
  rw [← ModularForm.ratLevelOneFaberPoly_mcast hcast_top
    (even_two_pow_twelve_mul ℓ D)
    (by have := Nat.one_le_pow ℓ 2 (by decide); nlinarith)
    (even_twelve_mul d)
    (by have := Nat.one_le_pow ℓ 2 (by decide); dsimp [d]; nlinarith)]
  have hsum_cast : (⟨ModularForm.mcast hcast_top
        (dyadicEisensteinCombo (by omega : 3 ≤ 12 * D) ℓ a ha_le m),
      ModularForm.mcast_mem_ratModularForms hcast_top
        (dyadicEisensteinCombo_mem_ratModularForms (even_twelve_mul D) (by omega) ℓ a ha_le m)⟩ :
        ModularForm.ratModularForms (12 * d)) =
      ∑ j : Fin t, (m j : ℚ) • ⟨ModularForm.mcast
        (by
          have hpow : 2 ^ (ℓ - a j) * 2 ^ a j = 2 ^ ℓ := by
            rw [← pow_add, Nat.sub_add_cancel (ha_le j)]
          exact_mod_cast (calc 2 ^ (ℓ - a j) * (12 * (2 ^ a j * D))
            _ = 12 * ((2 ^ (ℓ - a j) * 2 ^ a j) * D) := by ring
            _ = 12 * d := by rw [hpow]))
        ((eisensteinRatForm (2 ^ a j * D)
          (by have := Nat.one_le_pow (a j) 2 (by decide); nlinarith)).1.pow (2 ^ (ℓ - a j))),
        ModularForm.pow_mem_ratModularForms (2 ^ (ℓ - a j)) _
          (eisensteinRatForm (2 ^ a j * D) _).2⟩ := by
    apply Subtype.ext
    ext τ
    simp only [ModularForm.mcast_apply, dyadicEisensteinCombo_apply, Submodule.coe_sum,
      SetLike.val_smul, sum_apply, rat_smul_modularForm_apply, Rat.cast_intCast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coe_pow_apply, eisensteinRatForm_def]
    dsimp only
    congr 2
    exact E_congr_apply _ _ (by ring) τ
  rw [hsum_cast, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ModularForm.ratLevelOneFaberPoly_twelve_mul_pow
    (D := 2 ^ a j * D) (N := 2 ^ (ℓ - a j)) (d := d)
    (by
      dsimp [d]
      calc 2 ^ (ℓ - a j) * (2 ^ a j * D)
        _ = (2 ^ (ℓ - a j) * 2 ^ a j) * D := by ring
        _ = 2 ^ ℓ * D := by rw [← pow_add, Nat.sub_add_cancel (ha_le j)])
    (even_twelve_mul (2 ^ a j * D))
    (by have := Nat.one_le_pow (a j) 2 (by decide); nlinarith),
    ← eisensteinFaberPoly_def, smul_eq_C_mul]

/-- **Theorem `t:linearcombo`**: let $k = 12 D$ where $D$ is a power of $2$. Suppose
$0 \le a_1 < a_2 < \cdots < a_t \le \ell$ and $m_1, \dots, m_t \in \mathbb{Z}$ are such that
$m_1$ and $\frac{1}{2} \sum_{j = 1}^t m_j$ are odd integers. Then the rational Faber polynomial
associated to $\sum_{j = 1}^t m_j E_{2^{a_j} k}^{2^{\ell - a_j}}$ is irreducible in
$\mathbb{Q}[X]$. -/
theorem faber_irred_linear_combo {k D : ℕ} (hD : IsPowerOfTwo D) (hk : k = 12 * D)
    {t : ℕ} (ht : 1 ≤ t) (ℓ : ℕ) (a : Fin t → ℕ) (ha_mono : StrictMono a)
    (ha_le : ∀ j : Fin t, a j ≤ ℓ) (m : Fin t → ℤ)
    (hm_first : Odd (m ⟨0, ht⟩))
    (hM_even : Even (∑ j : Fin t, m j))
    (hM_half_odd : Odd ((∑ j : Fin t, m j) / 2)) :
    Irreducible (ModularForm.ratLevelOneFaberPoly
      (by subst hk; exact ⟨2 ^ ℓ * (6 * D), by ring⟩ : Even (2 ^ ℓ * k))
      (by have := hD.pos; have := Nat.one_le_pow ℓ 2 (by decide); subst hk; nlinarith :
        4 ≤ 2 ^ ℓ * k)
      ⟨dyadicEisensteinCombo (by have := hD.pos; omega) ℓ a ha_le m,
        dyadicEisensteinCombo_mem_ratModularForms (by subst hk; exact ⟨6 * D, by ring⟩)
          (by have := hD.pos; omega) ℓ a ha_le m⟩) := by
  subst hk
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    subst ht1
    have hsum1 : (∑ j : Fin 1, m j) = m ⟨0, Nat.zero_lt_one⟩ := Fin.sum_univ_one m
    rw [hsum1] at hM_even
    rcases hm_first with ⟨u, hu⟩
    rcases hM_even with ⟨v, hv⟩
    omega
  let j₀ : Fin t := ⟨0, ht⟩
  let j₁ : Fin t := ⟨1, ht2⟩
  have ha0_lt_ℓ : a j₀ < ℓ := lt_of_lt_of_le (ha_mono (show j₀ < j₁ from Fin.mk_lt_mk.mpr one_pos))
    (ha_le j₁)
  let M : ℤ := ∑ j : Fin t, m j
  obtain ⟨hM_ne_int, hv2_M⟩ := v2_intCast_of_even_half_odd hM_even hM_half_odd
  have hM_ne : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne_int
  have hpad_M : padicValRat 2 (M : ℚ) = 1 := (v2_eq_coe_iff.mp hv2_M).2
  have hD1 : 1 ≤ D := hD.pos
  let d : ℕ := 2 ^ ℓ * D
  have hd_pos : 1 ≤ d := by have := Nat.one_le_pow ℓ 2 (by decide); dsimp [d]; nlinarith
  let D_j : Fin t → ℕ := fun j ↦ 2 ^ a j * D
  let N_j : Fin t → ℕ := fun j ↦ 2 ^ (ℓ - a j)
  have hND : ∀ j : Fin t, N_j j * D_j j = d := fun j ↦ by
    dsimp [N_j, D_j, d]
    calc 2 ^ (ℓ - a j) * (2 ^ a j * D)
      _ = (2 ^ (ℓ - a j) * 2 ^ a j) * D := by ring
      _ = 2 ^ ℓ * D := by rw [← pow_add, Nat.sub_add_cancel (ha_le j)]
  have hD_j_pos : ∀ j : Fin t, 1 ≤ D_j j := fun j ↦ by
    have := Nat.one_le_pow (a j) 2 (by decide); dsimp [D_j]; nlinarith
  have hD_j_pow : ∀ j : Fin t, IsPowerOfTwo (D_j j) := fun j ↦ by
    rcases (isPowerOfTwo_def D).mp hD with ⟨mD, rfl⟩
    rw [show D_j j = 2 ^ (a j + mD) by dsimp [D_j]; rw [pow_add]]
    exact isPowerOfTwo_two_pow (a j + mD)
  have hN_j_pow : ∀ j : Fin t, IsPowerOfTwo (N_j j) := fun j ↦ isPowerOfTwo_two_pow (ℓ - a j)
  let T_j : Fin t → ℚ[X] := fun j ↦ eisensteinFaberPoly (D_j j) (hD_j_pos j)
  let P_raw : ℚ[X] := ∑ j : Fin t, C (m j : ℚ) * T_j j ^ N_j j
  let F_monic : ℚ[X] := C ((M : ℚ)⁻¹) * P_raw
  have hP_eq : P_raw = C (M : ℚ) * F_monic := by
    dsimp [F_monic]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hM_ne, C_1, one_mul]
  have hgoal_eq : ModularForm.ratLevelOneFaberPoly
      (⟨2 ^ ℓ * (6 * D), by ring⟩ : Even (2 ^ ℓ * (12 * D)))
      (by have := hD.pos; have := Nat.one_le_pow ℓ 2 (by decide); nlinarith : 4 ≤ 2 ^ ℓ * (12 * D))
      ⟨dyadicEisensteinCombo (by have := hD.pos; omega) ℓ a ha_le m,
        dyadicEisensteinCombo_mem_ratModularForms ⟨6 * D, by ring⟩
          (by have := hD.pos; omega) ℓ a ha_le m⟩ = P_raw :=
    ratFaberPoly_dyadicEisensteinCombo_eq hD1 ℓ a ha_le m
  refine (congrArg Irreducible (hgoal_eq.trans hP_eq)).mpr ?_
  have hTj_pow_monic : ∀ j : Fin t, (T_j j ^ N_j j).Monic :=
    fun j ↦ (monic_eisensteinFaberPoly (D_j j) (hD_j_pos j)).pow (N_j j)
  have hTj_pow_deg : ∀ j : Fin t, (T_j j ^ N_j j).natDegree = d := fun j ↦ by
    have hlead : (T_j j).leadingCoeff ^ N_j j ≠ 0 := by
      rw [(monic_eisensteinFaberPoly _ _).leadingCoeff]
      exact pow_ne_zero _ one_ne_zero
    rw [natDegree_pow' hlead, natDegree_eisensteinFaberPoly, hND j]
  have hF_deg_le : F_monic.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (natDegree_C_mul_le _ _).trans (hTj_pow_deg j).le
  have hF_top_coeff : F_monic.coeff d = 1 := by
    dsimp [F_monic, P_raw]
    rw [coeff_C_mul, finsetSum_coeff]
    have hsum_top : (∑ j : Fin t, (C (m j : ℚ) * T_j j ^ N_j j).coeff d) = (M : ℚ) := by
      dsimp [M]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htop : (T_j j ^ N_j j).coeff d = 1 := by
        rw [← hTj_pow_deg j]
        exact (hTj_pow_monic j).coeff_natDegree
      rw [coeff_C_mul, htop, mul_one]
    rw [hsum_top, inv_mul_cancel₀ hM_ne]
  have hF_monic : F_monic.Monic :=
    monic_of_natDegree_le_of_coeff_eq_one d hF_deg_le hF_top_coeff
  have hF_deg : F_monic.natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero hF_deg_le (hF_top_coeff ▸ one_ne_zero)
  let N₁ : ℕ := N_j j₀
  have hN₁_even : Even (N₁ : ℤ) := by
    have hpos : 1 ≤ ℓ - a j₀ := by omega
    refine ⟨((2 ^ (ℓ - a j₀ - 1) : ℕ) : ℤ), ?_⟩
    have hpow : N₁ = 2 ^ (ℓ - a j₀ - 1) + 2 ^ (ℓ - a j₀ - 1) := by
      dsimp [N₁, N_j]
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hpos]
    exact_mod_cast hpow
  let h_val : ℤ := 8 * (d : ℤ) - (N₁ : ℤ) - 1
  have hc0_v2 : v2 (F_monic.coeff 0) = (h_val : WithTop ℤ) := by
    have hP0 : P_raw.coeff 0 = ∑ j : Fin t, (m j : ℚ) * (T_j j ^ N_j j).coeff 0 := by
      simp only [P_raw, finsetSum_coeff, coeff_C_mul]
    have hTj0_v2 : ∀ j : Fin t,
        v2 ((T_j j ^ N_j j).coeff 0) = ((8 * (d : ℤ) - (N_j j : ℤ) : ℤ) : WithTop ℤ) := fun j ↦ by
      rw [coeff_pow_zero]
      obtain ⟨hne, hpad⟩ := v2_eq_coe_iff.mp (v2_coeff_zero_eisensteinFaberPoly (hD_j_pow j))
      rw [v2_pow_of_ne_zero hne, hpad]
      congr 1
      have hND_cast : (N_j j : ℤ) * (D_j j : ℤ) = (d : ℤ) := by exact_mod_cast hND j
      linear_combination 8 * hND_cast
    have hP0_v2 : v2 (P_raw.coeff 0) = ((8 * (d : ℤ) - (N₁ : ℤ) : ℤ) : WithTop ℤ) := by
      rw [hP0]
      refine v2_sum_eq_of_unique_min Finset.univ _ (Finset.mem_univ j₀) ?_ ?_
      · rw [v2_mul, v2_intCast_of_odd hm_first, hTj0_v2 j₀, zero_add]
      · intro j _ hjne
        have hj_pos : j₀ < j :=
          Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hjne (Fin.ext h0))
        have ha_lt : a j₀ < a j := ha_mono hj_pos
        have hNj_lt : N_j j < N₁ := by
          dsimp [N_j, N₁]
          exact Nat.pow_lt_pow_right one_lt_two (by omega)
        have h1 : ((0 : ℤ) : WithTop ℤ) ≤ v2 (m j : ℚ) := zero_le_v2_intCast _
        have h2 : ((8 * (d : ℤ) - (N_j j : ℤ) : ℤ) : WithTop ℤ) ≤
            v2 ((T_j j ^ N_j j).coeff 0) := le_of_eq (hTj0_v2 j).symm
        have hle := add_le_add h1 h2
        rw [← v2_mul, ← WithTop.coe_add, zero_add] at hle
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hle
    have hF0 : F_monic.coeff 0 = P_raw.coeff 0 / (M : ℚ) := by
      dsimp [F_monic]; rw [coeff_C_mul, div_eq_inv_mul]
    rw [hF0, v2_div _ hM_ne, hP0_v2, hpad_M, ← WithTop.coe_add]
    congr 1
  obtain ⟨hc0_ne, hpad_c0⟩ := v2_eq_coe_iff.mp hc0_v2
  have hh_odd : Odd h_val := by
    rcases hN₁_even with ⟨u, hu⟩
    refine ⟨4 * (d : ℤ) - u - 1, ?_⟩
    dsimp [h_val]; rw [hu]; ring
  have hcop : (padicValRat 2 (F_monic.coeff 0)).natAbs.Coprime F_monic.natDegree := by
    rw [hpad_c0, hF_deg]
    rcases (isPowerOfTwo_def D).mp hD with ⟨mD, hmD⟩
    have hd_pow : d = 2 ^ (ℓ + mD) := by dsimp [d]; rw [hmD, pow_add]
    rw [hd_pow]
    exact coprime_natAbs_of_odd_two_pow hh_odd (ℓ + mD)
  refine Polynomial.irreducible_C_mul_of_twoAdic_dumas hM_ne hF_monic
    (by rw [hF_deg]; exact hd_pos) hc0_ne hcop fun r hr0 hrd hcr_ne ↦ ?_
  rw [hF_deg] at hrd ⊢
  rw [hpad_c0]
  let q_r : ℤ := (h_val * ((d - r : ℕ) : ℤ) + (d : ℤ) - 1) / (d : ℤ)
  have hP_r_ge : ((q_r + 1 : ℤ) : WithTop ℤ) ≤ v2 (P_raw.coeff r) := by
    dsimp [P_raw]
    rw [finsetSum_coeff]
    refine v2_sum_ge _ _ fun j _ ↦ ?_
    rw [coeff_C_mul, v2_mul]
    have hmj : ((0 : ℤ) : WithTop ℤ) ≤ v2 (m j : ℚ) := zero_le_v2_intCast _
    have hN_le : N_j j ≤ N₁ := by
      dsimp [N_j, N₁]
      have ha_ge : a j₀ ≤ a j := by
        rcases eq_or_ne j j₀ with rfl | hjne
        · exact le_rfl
        · exact (ha_mono (Fin.mk_lt_mk.mpr
            (Nat.pos_of_ne_zero fun h0 ↦ hjne (Fin.ext h0)))).le
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_ge := v2_coeff_eisensteinFaberPoly_pow_ge (hD_j_pow j) (hN_j_pow j) (hND j)
      hN_le hr0 hrd
    simpa [zero_add] using add_le_add hmj hpow_ge
  have hF_r : F_monic.coeff r = P_raw.coeff r / (M : ℚ) := by
    dsimp [F_monic]; rw [coeff_C_mul, div_eq_inv_mul]
  have hF_r_v2 : (q_r : WithTop ℤ) ≤ v2 (F_monic.coeff r) := by
    rw [hF_r, v2_div _ hM_ne, hpad_M]
    have hsum : (q_r : WithTop ℤ) = ((q_r + 1 : ℤ) : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]; congr 1; ring
    rw [hsum]
    exact add_le_add hP_r_ge (le_refl _)
  rw [v2_of_ne_zero hcr_ne, WithTop.coe_le_coe] at hF_r_v2
  have hd_pos_int : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have hceil := (ceil_div_spec (A := h_val * ((d - r : ℕ) : ℤ)) hd_pos_int).1
  have hd_pos_rat : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  rw [div_le_iff₀ hd_pos_rat]
  have hceil_q : (h_val : ℚ) * ((d - r : ℕ) : ℚ) ≤ (q_r : ℚ) * (d : ℚ) := by
    have hc : ((h_val * ((d - r : ℕ) : ℤ) : ℤ) : ℚ) ≤ (((d : ℤ) * q_r : ℤ) : ℚ) := by
      exact_mod_cast hceil
    push_cast at hc
    linarith
  have hqr_le : (q_r : ℚ) * (d : ℚ) ≤ (padicValRat 2 (F_monic.coeff r) : ℚ) * (d : ℚ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hF_r_v2) hd_pos_rat.le
  exact le_trans hceil_q hqr_le

/-- `Finset.Icc 1 t` index formulation of **Theorem `t:linearcombo`**. -/
theorem faber_irred_linear_combo_Icc {k D : ℕ} (hD : IsPowerOfTwo D) (hk : k = 12 * D)
    {t : ℕ} (ht : 1 ≤ t) (ℓ : ℕ) (a : ℕ → ℕ)
    (ha_mono : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ t → a i < a j)
    (ha_le : ∀ j ∈ Finset.Icc 1 t, a j ≤ ℓ) (m : ℕ → ℤ)
    (hm_first : Odd (m 1))
    (hM_even : Even (∑ j ∈ Finset.Icc 1 t, m j))
    (hM_half_odd : Odd ((∑ j ∈ Finset.Icc 1 t, m j) / 2)) :
    Irreducible (ModularForm.ratLevelOneFaberPoly
      (by subst hk; exact ⟨2 ^ ℓ * (6 * D), by ring⟩ : Even (2 ^ ℓ * k))
      (by have := hD.pos; have := Nat.one_le_pow ℓ 2 (by decide); subst hk; nlinarith :
        4 ≤ 2 ^ ℓ * k)
      ⟨∑ j ∈ (Finset.Icc 1 t).attach, m j.1 • ModularForm.mcast
          (by
            have hj_le := ha_le j.1 j.2
            have hpow : 2 ^ (ℓ - a j.1) * 2 ^ a j.1 = 2 ^ ℓ := by
              rw [← pow_add, Nat.sub_add_cancel hj_le]
            exact_mod_cast (calc 2 ^ (ℓ - a j.1) * (2 ^ a j.1 * k)
              _ = (2 ^ (ℓ - a j.1) * 2 ^ a j.1) * k := by ring
              _ = 2 ^ ℓ * k := by rw [hpow]))
          ((_root_.ModularForm.E (by
            have := hD.pos
            have : 1 ≤ 2 ^ a j.1 := Nat.one_le_pow _ 2 (by decide)
            subst hk; nlinarith : 3 ≤ 2 ^ a j.1 * k)).pow (2 ^ (ℓ - a j.1))),
        ModularForm.sum_mem_ratModularForms _ fun j _ ↦
          ModularForm.zsmul_mem_ratModularForms (m j.1)
            (ModularForm.pow_mem_ratModularForms _ _
              (ModularForm.E_mem_ratModularForms _
                (by subst hk; exact ⟨2 ^ a j.1 * (6 * D), by ring⟩)))⟩) := by
  let a' : Fin t → ℕ := fun i ↦ a (i.1 + 1)
  let m' : Fin t → ℤ := fun i ↦ m (i.1 + 1)
  have ha'_le : ∀ i : Fin t, a' i ≤ ℓ := fun i ↦
    ha_le (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have ha'_mono : StrictMono a' := fun i j hij ↦
    ha_mono (i.1 + 1) (j.1 + 1) (by omega) (by exact Nat.add_lt_add_right hij 1) (by omega)
  have hsum_m : (∑ i : Fin t, m' i) = ∑ j ∈ Finset.Icc 1 t, m j := by
    refine Finset.sum_bij (fun (i : Fin t) _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj
        exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  have hirr := faber_irred_linear_combo hD hk ht ℓ a' ha'_mono ha'_le m'
    (by simpa [m'] using hm_first) (hsum_m ▸ hM_even) (hsum_m ▸ hM_half_odd)
  refine (congrArg Irreducible ?_).mp hirr
  congr 1
  apply Subtype.ext
  ext τ
  simp only [dyadicEisensteinCombo_apply, sum_apply, zsmul_modularForm_apply,
    ModularForm.mcast_apply]
  refine Finset.sum_bij (fun (i : Fin t) _ ↦
      ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega))
    (fun j _ ↦ by
      have hj' := Finset.mem_Icc.mp j.2
      refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Subtype.ext (by dsimp only; omega)⟩)
    (fun i _ ↦ by dsimp only [a', m']; rw [coe_pow_apply])

/-! ### 5. Explicit Three-Range Analysis and Theorem `FaberIrred` for $E_k^2 + E_{2k}$ -/

/-- The weight-$2k$ level-one modular form $E_k^2 + E_{2k}$ ($k \ge 3$). -/
def eisensteinSqAdd (k : ℕ) (hk3 : 3 ≤ k) : ModularForm 𝒮ℒ (2 * k : ℕ) :=
  ModularForm.mcast (by push_cast; rfl) ((_root_.ModularForm.E hk3).pow 2) +
    _root_.ModularForm.E (by omega : 3 ≤ 2 * k)

/-- Pointwise evaluation `(eisensteinSqAdd k hk3) τ = E_k(τ)^2 + E_{2k}(τ)` on $\mathbb{H}$. -/
@[simp]
theorem eisensteinSqAdd_apply (k : ℕ) (hk3 : 3 ≤ k) (τ : ℍ) :
    eisensteinSqAdd k hk3 τ =
      (_root_.ModularForm.E hk3 τ) ^ 2 + _root_.ModularForm.E (by omega : 3 ≤ 2 * k) τ := by
  simp only [eisensteinSqAdd, add_apply, ModularForm.mcast_apply]
  rw [coe_pow_apply]

/-- For even $k \ge 3$, `eisensteinSqAdd k hk3` belongs to `ModularForm.ratModularForms (2 * k)`. -/
theorem eisensteinSqAdd_mem_ratModularForms {k : ℕ} (hk : Even k) (hk3 : 3 ≤ k) :
    eisensteinSqAdd k hk3 ∈ ModularForm.ratModularForms (2 * k) :=
  (ModularForm.ratModularForms (2 * k)).add_mem
    (ModularForm.pow_mem_ratModularForms 2 _ (ModularForm.E_mem_ratModularForms hk3 hk))
    (ModularForm.E_mem_ratModularForms (by omega) ⟨k, by ring⟩)

/-- The monic-normalized rational Faber polynomial $\frac{1}{2} P_{E_{12 D}^2 + E_{24 D}}(X)
= \frac{1}{2}(T_D(X)^2 + T_{2 D}(X))$ of degree $2 D$ ($D \ge 1$). -/
def monicEisensteinSqAddFaberPoly (D : ℕ) (hD : 1 ≤ D) : ℚ[X] :=
  C (1 / 2 : ℚ) * ModularForm.ratLevelOneFaberPoly
    (even_two_mul_nat (12 * D))
    (by omega : 4 ≤ 2 * (12 * D))
    ⟨eisensteinSqAdd (12 * D) (by omega),
      eisensteinSqAdd_mem_ratModularForms (even_twelve_mul D) (by omega)⟩

/-- Expansion `monicEisensteinSqAddFaberPoly D hD = (1 / 2) * (T_D^2 + T_{2D})`. -/
theorem monicEisensteinSqAddFaberPoly_eq (D : ℕ) (hD : 1 ≤ D) :
    monicEisensteinSqAddFaberPoly D hD =
      C (1 / 2 : ℚ) *
        (eisensteinFaberPoly D hD ^ 2 + eisensteinFaberPoly (2 * D) (by omega)) := by
  rw [monicEisensteinSqAddFaberPoly]
  congr 1
  have hcast_top : ((2 * (12 * D) : ℕ) : ℤ) = ((12 * (2 * D) : ℕ) : ℤ) := by push_cast; ring
  rw [← ModularForm.ratLevelOneFaberPoly_mcast hcast_top
    (even_two_mul_nat (12 * D)) (by omega) (even_twelve_mul (2 * D)) (by omega)]
  have hsplit : (⟨ModularForm.mcast hcast_top (eisensteinSqAdd (12 * D) (by omega)),
      ModularForm.mcast_mem_ratModularForms hcast_top
        (eisensteinSqAdd_mem_ratModularForms (even_twelve_mul D) (by omega))⟩ :
        ModularForm.ratModularForms (12 * (2 * D))) =
      ⟨ModularForm.mcast (by push_cast; ring) ((eisensteinRatForm D hD).1.pow 2),
        ModularForm.pow_mem_ratModularForms 2 _ (eisensteinRatForm D hD).2⟩ +
        eisensteinRatForm (2 * D) (by omega) := by
    apply Subtype.ext; ext τ
    simp only [ModularForm.mcast_apply, eisensteinSqAdd_apply, Submodule.coe_add, add_apply]
    rw [coe_pow_apply, eisensteinRatForm_def, eisensteinRatForm_def]
    dsimp only
    congr 1
    exact E_congr_apply _ _ (by ring) τ
  rw [hsplit, map_add, ModularForm.ratLevelOneFaberPoly_twelve_mul_pow
    (D := D) (N := 2) (d := 2 * D) rfl (even_twelve_mul D) (by omega),
    ← eisensteinFaberPoly_def, ← eisensteinFaberPoly_def]

/-- Constant-coefficient valuation $v_2(c_{12 D, 0}) = 16 D - 3$ when $D$ is a power of $2$. -/
theorem v2_coeff_zero_monicEisensteinSqAddFaberPoly {D : ℕ} (hD : IsPowerOfTwo D) :
    v2 ((monicEisensteinSqAddFaberPoly D hD.pos).coeff 0) =
      ((16 * (D : ℤ) - 3 : ℤ) : WithTop ℤ) := by
  have hD1 : 1 ≤ D := hD.pos
  have h2D : IsPowerOfTwo (2 * D) := isPowerOfTwo_two_mul_iff.mpr hD
  rw [monicEisensteinSqAddFaberPoly_eq, coeff_C_mul, coeff_add, coeff_pow_zero]
  have ht2k : v2 ((eisensteinFaberPoly (2 * D) (by omega)).coeff 0) =
      ((16 * (D : ℤ) - 1 : ℤ) : WithTop ℤ) := by
    have h := v2_coeff_zero_eisensteinFaberPoly h2D
    convert h using 2; push_cast; ring
  obtain ⟨hne, hpad⟩ := v2_eq_coe_iff.mp (v2_coeff_zero_eisensteinFaberPoly hD)
  have htk_sq : v2 (((eisensteinFaberPoly D hD1).coeff 0) ^ 2) =
      ((16 * (D : ℤ) - 2 : ℤ) : WithTop ℤ) := by
    rw [v2_pow_of_ne_zero hne, hpad]; congr 1; ring
  have hsum : v2 (((eisensteinFaberPoly D hD1).coeff 0) ^ 2 +
      (eisensteinFaberPoly (2 * D) (by omega)).coeff 0) =
      ((16 * (D : ℤ) - 2 : ℤ) : WithTop ℤ) := by
    rw [v2_add_eq_min_of_lt (by rw [htk_sq, ht2k, WithTop.coe_lt_coe]; omega), htk_sq]
  have hv_half : v2 (1 / 2 : ℚ) = ((-1 : ℤ) : WithTop ℤ) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [v2_div_of_ne_zero one_ne_zero two_ne_zero, padicValRat.one,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self one_lt_two]
    rfl
  rw [v2_mul, hv_half, add_comm (((eisensteinFaberPoly D hD1).coeff 0) ^ 2),
    add_comm _ (((eisensteinFaberPoly D hD1).coeff 0) ^ 2), hsum, ← WithTop.coe_add]
  congr 1; ring

/-- Range 1 ($0 < r < D$): $v_2(c_{12 D, r}) \ge 8(2 D - r)$ when $D$ is a power of $2$. -/
theorem v2_coeff_lt_monicEisensteinSqAddFaberPoly {D r : ℕ} (hD : IsPowerOfTwo D)
    (hr0 : 0 < r) (hrD : r < D) :
    ((8 * (2 * (D : ℤ) - (r : ℤ)) : ℤ) : WithTop ℤ) ≤
      v2 ((monicEisensteinSqAddFaberPoly D hD.pos).coeff r) := by
  have hD1 : 1 ≤ D := hD.pos
  have h2D : IsPowerOfTwo (2 * D) := isPowerOfTwo_two_mul_iff.mpr hD
  rw [monicEisensteinSqAddFaberPoly_eq, coeff_C_mul, coeff_add]
  refine v2_div_two ?_
  have ht2k : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
      v2 ((eisensteinFaberPoly (2 * D) (by omega)).coeff r) := by
    simpa [Nat.cast_mul] using v2_coeff_eisensteinFaberPoly_ge h2D hr0 (by omega : r < 2 * D)
  have hsq : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
      v2 ((eisensteinFaberPoly D hD1 ^ 2).coeff r) := by
    let M := Finset.HasAntidiagonal.antidiagonal r
    let f : ℕ × ℕ → ℚ := fun uv ↦
      (eisensteinFaberPoly D hD1).coeff uv.1 * (eisensteinFaberPoly D hD1).coeff uv.2
    have hpair : ∑ uv ∈ M, f uv =
        2 * f (0, r) + ∑ uv ∈ (M.erase (0, r)).erase (r, 0), f uv := by
      have h0r : (0, r) ∈ M := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add r)
      have hr0_mem : (r, 0) ∈ M.erase (0, r) :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; dsimp at this; omega,
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero r)⟩
      rw [← Finset.add_sum_erase M f h0r, ← Finset.add_sum_erase _ f hr0_mem]
      have hsym : f (r, 0) = f (0, r) := by dsimp [f]; ring
      rw [hsym]; ring
    rw [sq, coeff_mul]
    change ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤ v2 (∑ uv ∈ M, f uv)
    rw [hpair]
    have hend : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤ v2 (2 * f (0, r)) := by
      dsimp [f]
      rw [v2_mul, v2_two, v2_mul, v2_coeff_zero_eisensteinFaberPoly hD]
      have h2 := v2_coeff_eisensteinFaberPoly_ge hD hr0 hrD
      have hle : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
          ((1 : WithTop ℤ) + (((8 * (D : ℤ) - 1) +
            (8 * ((D : ℤ) - (r : ℤ)) + 1) : ℤ) : WithTop ℤ)) := by
        rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add,
          WithTop.coe_le_coe]
        omega
      refine le_trans hle (add_le_add (le_refl _) ?_)
      rw [WithTop.coe_add]
      exact add_le_add (le_refl _) h2
    have hrest : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
        v2 (∑ uv ∈ (M.erase (0, r)).erase (r, 0), f uv) := by
      refine v2_sum_ge _ _ fun uv huv ↦ ?_
      have hner0 := (Finset.mem_erase.mp huv).1
      have hne0r := (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).1
      have huv_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).2
      have hu_pos : 0 < uv.1 := by
        by_contra h0; apply hne0r; exact Prod.ext (by omega) (by omega)
      have hv_pos : 0 < uv.2 := by
        by_contra h0; apply hner0; exact Prod.ext (by omega) (by omega)
      have h1 := v2_coeff_eisensteinFaberPoly_ge hD hu_pos (by omega)
      have h2 := v2_coeff_eisensteinFaberPoly_ge hD hv_pos (by omega)
      dsimp [f]; rw [v2_mul]
      have hle : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
          (((8 * ((D : ℤ) - (uv.1 : ℤ)) + 1) +
            (8 * ((D : ℤ) - (uv.2 : ℤ)) + 1) : ℤ) : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr (by omega)
      exact le_trans hle (by rw [WithTop.coe_add]; exact add_le_add h1 h2)
    exact le_trans (le_min hend hrest) (min_v2_le_v2_add _ _)
  exact le_trans (le_min hsq ht2k) (min_v2_le_v2_add _ _)

/-- Range 2 ($r = D$): $v_2(c_{12 D, D}) \ge 8 D - 1$ when $D$ is a power of $2$. -/
theorem v2_coeff_mid_monicEisensteinSqAddFaberPoly {D : ℕ} (hD : IsPowerOfTwo D) :
    ((8 * (D : ℤ) - 1 : ℤ) : WithTop ℤ) ≤
      v2 ((monicEisensteinSqAddFaberPoly D hD.pos).coeff D) := by
  have hD1 : 1 ≤ D := hD.pos
  have h2D : IsPowerOfTwo (2 * D) := isPowerOfTwo_two_mul_iff.mpr hD
  rw [monicEisensteinSqAddFaberPoly_eq, coeff_C_mul, coeff_add]
  have hrw : (8 * (D : ℤ) - 1 + 1 : ℤ) = 8 * (D : ℤ) := by ring
  refine v2_div_two ?_
  rw [hrw]
  have ht2k : ((8 * (D : ℤ) : ℤ) : WithTop ℤ) ≤
      v2 ((eisensteinFaberPoly (2 * D) (by omega)).coeff D) := by
    refine le_trans (WithTop.coe_le_coe.mpr (by omega : 8 * (D : ℤ) ≤
      8 * (((2 * D : ℕ) : ℤ) - (D : ℤ)) + 1)) ?_
    exact v2_coeff_eisensteinFaberPoly_ge h2D hD1 (by omega : D < 2 * D)
  have hsq : ((8 * (D : ℤ) : ℤ) : WithTop ℤ) ≤
      v2 ((eisensteinFaberPoly D hD1 ^ 2).coeff D) := by
    let M := Finset.HasAntidiagonal.antidiagonal D
    let f : ℕ × ℕ → ℚ := fun uv ↦
      (eisensteinFaberPoly D hD1).coeff uv.1 * (eisensteinFaberPoly D hD1).coeff uv.2
    have hpair : ∑ uv ∈ M, f uv =
        2 * f (0, D) + ∑ uv ∈ (M.erase (0, D)).erase (D, 0), f uv := by
      have h0D : (0, D) ∈ M := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add D)
      have hD0 : (D, 0) ∈ M.erase (0, D) :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; dsimp at this; omega,
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero D)⟩
      rw [← Finset.add_sum_erase M f h0D, ← Finset.add_sum_erase _ f hD0]
      have hsym : f (D, 0) = f (0, D) := by dsimp [f]; ring
      rw [hsym]; ring
    rw [sq, coeff_mul]
    change ((8 * (D : ℤ) : ℤ) : WithTop ℤ) ≤ v2 (∑ uv ∈ M, f uv)
    rw [hpair]
    have hend : v2 (2 * f (0, D)) = ((8 * (D : ℤ) : ℤ) : WithTop ℤ) := by
      dsimp [f]
      rw [coeff_self_eisensteinFaberPoly D hD1, mul_one, v2_mul, v2_two,
        v2_coeff_zero_eisensteinFaberPoly hD,
        show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add]
      congr 1; ring
    have hrest : ((8 * (D : ℤ) : ℤ) : WithTop ℤ) ≤
        v2 (∑ uv ∈ (M.erase (0, D)).erase (D, 0), f uv) := by
      refine v2_sum_ge _ _ fun uv huv ↦ ?_
      have hneD0 := (Finset.mem_erase.mp huv).1
      have hne0D := (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).1
      have huv_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).2
      have hu_pos : 0 < uv.1 := by
        by_contra h0; apply hne0D; exact Prod.ext (by omega) (by omega)
      have hv_pos : 0 < uv.2 := by
        by_contra h0; apply hneD0; exact Prod.ext (by omega) (by omega)
      have h1 := v2_coeff_eisensteinFaberPoly_ge hD hu_pos (by omega)
      have h2 := v2_coeff_eisensteinFaberPoly_ge hD hv_pos (by omega)
      dsimp [f]; rw [v2_mul]
      have hle : ((8 * (D : ℤ) : ℤ) : WithTop ℤ) ≤
          (((8 * ((D : ℤ) - (uv.1 : ℤ)) + 1) +
            (8 * ((D : ℤ) - (uv.2 : ℤ)) + 1) : ℤ) : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr (by omega)
      exact le_trans hle (by rw [WithTop.coe_add]; exact add_le_add h1 h2)
    exact le_trans (le_min (le_of_eq hend.symm) hrest) (min_v2_le_v2_add _ _)
  exact le_trans (le_min hsq ht2k) (min_v2_le_v2_add _ _)

/-- Range 3 ($D < r < 2 D$): $v_2(c_{12 D, r}) \ge 8(2 D - r)$ when $D$ is a power of $2$. -/
theorem v2_coeff_gt_monicEisensteinSqAddFaberPoly {D r : ℕ} (hD : IsPowerOfTwo D)
    (hrD : D < r) (hr2D : r < 2 * D) :
    ((8 * (2 * (D : ℤ) - (r : ℤ)) : ℤ) : WithTop ℤ) ≤
      v2 ((monicEisensteinSqAddFaberPoly D hD.pos).coeff r) := by
  have hD1 : 1 ≤ D := hD.pos
  have h2D : IsPowerOfTwo (2 * D) := isPowerOfTwo_two_mul_iff.mpr hD
  rw [monicEisensteinSqAddFaberPoly_eq, coeff_C_mul, coeff_add]
  refine v2_div_two ?_
  have ht2k : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
      v2 ((eisensteinFaberPoly (2 * D) (by omega)).coeff r) := by
    simpa [Nat.cast_mul] using v2_coeff_eisensteinFaberPoly_ge h2D (by omega) hr2D
  have hsq : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
      v2 ((eisensteinFaberPoly D hD1 ^ 2).coeff r) := by
    let M := Finset.HasAntidiagonal.antidiagonal r
    let f : ℕ × ℕ → ℚ := fun uv ↦
      (eisensteinFaberPoly D hD1).coeff uv.1 * (eisensteinFaberPoly D hD1).coeff uv.2
    let p₁ : ℕ × ℕ := (D, r - D)
    let p₂ : ℕ × ℕ := (r - D, D)
    have hp_ne : p₂ ≠ p₁ := by
      intro h; have := congrArg Prod.fst h; dsimp [p₁, p₂] at this; omega
    have hp₁ : p₁ ∈ M := Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp [p₁]; omega)
    have hp₂ : p₂ ∈ M.erase p₁ := Finset.mem_erase.mpr ⟨hp_ne,
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp [p₂]; omega)⟩
    have hpair : ∑ uv ∈ M, f uv = 2 * f p₁ + ∑ uv ∈ (M.erase p₁).erase p₂, f uv := by
      rw [← Finset.add_sum_erase M f hp₁, ← Finset.add_sum_erase _ f hp₂]
      have hsym : f p₂ = f p₁ := by dsimp [f, p₁, p₂]; ring
      rw [hsym]; ring
    rw [sq, coeff_mul]
    change ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤ v2 (∑ uv ∈ M, f uv)
    rw [hpair]
    have hend : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤ v2 (2 * f p₁) := by
      dsimp [f, p₁]
      rw [coeff_self_eisensteinFaberPoly D hD1, one_mul, v2_mul, v2_two]
      have h1 := v2_coeff_eisensteinFaberPoly_ge hD (by omega : 0 < r - D) (by omega : r - D < D)
      have hle : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
          ((1 : WithTop ℤ) + ((8 * ((D : ℤ) - ((r - D : ℕ) : ℤ)) + 1 : ℤ) : WithTop ℤ)) := by
        rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add,
          WithTop.coe_le_coe, Nat.cast_sub hrD.le]
        omega
      exact le_trans hle (add_le_add (le_refl _) h1)
    have hrest : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
        v2 (∑ uv ∈ (M.erase p₁).erase p₂, f uv) := by
      refine v2_sum_ge _ _ fun uv huv ↦ ?_
      have hnep₂ := (Finset.mem_erase.mp huv).1
      have hnep₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).1
      have huv_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).2
      by_cases hgt1 : D < uv.1
      · have h0 : (eisensteinFaberPoly D hD1).coeff uv.1 = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_eisensteinFaberPoly D hD1])
        dsimp [f]; simp [h0]
      · by_cases hgt2 : D < uv.2
        · have h0 : (eisensteinFaberPoly D hD1).coeff uv.2 = 0 :=
            coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_eisensteinFaberPoly D hD1])
          dsimp [f]; simp [h0]
        · have hu_lt : uv.1 < D := by
            by_contra heq; apply hnep₁; dsimp [p₁]; exact Prod.ext (by omega) (by omega)
          have hv_lt : uv.2 < D := by
            by_contra heq; apply hnep₂; dsimp [p₂]; exact Prod.ext (by omega) (by omega)
          have h1 := v2_coeff_eisensteinFaberPoly_ge hD (by omega) hu_lt
          have h2 := v2_coeff_eisensteinFaberPoly_ge hD (by omega) hv_lt
          dsimp [f]; rw [v2_mul]
          have hle : ((8 * (2 * (D : ℤ) - (r : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
              (((8 * ((D : ℤ) - (uv.1 : ℤ)) + 1) +
                (8 * ((D : ℤ) - (uv.2 : ℤ)) + 1) : ℤ) : WithTop ℤ) :=
            WithTop.coe_le_coe.mpr (by omega)
          exact le_trans hle (by rw [WithTop.coe_add]; exact add_le_add h1 h2)
    exact le_trans (le_min hend hrest) (min_v2_le_v2_add _ _)
  exact le_trans (le_min hsq ht2k) (min_v2_le_v2_add _ _)

/-- **Theorem `FaberIrred`**: let $k = 12 D$ with $D$ a power of $2$. Then the rational Faber
polynomial associated to $E_k^2 + E_{2k}$ is irreducible over $\mathbb{Q}$. -/
theorem faber_irred {k D : ℕ} (hD : IsPowerOfTwo D) (hk : k = 12 * D) :
    Irreducible (ModularForm.ratLevelOneFaberPoly
      (by subst hk; exact ⟨12 * D, by ring⟩ : Even (2 * k))
      (by have := hD.pos; omega : 4 ≤ 2 * k)
      ⟨eisensteinSqAdd k (by have := hD.pos; omega),
        eisensteinSqAdd_mem_ratModularForms (by subst hk; exact ⟨6 * D, by ring⟩)
          (by have := hD.pos; omega)⟩) := by
  let a : Fin 2 → ℕ := ![0, 1]
  let m : Fin 2 → ℤ := ![1, 1]
  have ha_mono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have ha_le : ∀ j : Fin 2, a j ≤ 1 := fun j ↦ by fin_cases j <;> decide
  have hm_sum : (∑ j : Fin 2, m j) = 2 := by decide
  have hirr := faber_irred_linear_combo hD hk (by decide : 1 ≤ 2) 1 a ha_mono ha_le m
    (by decide) (by rw [hm_sum]; exact ⟨1, rfl⟩) (by rw [hm_sum]; decide)
  have hpow1 : 2 ^ 1 * k = 2 * k := by ring
  have hsub : (⟨eisensteinSqAdd k (by have := hD.pos; omega),
      eisensteinSqAdd_mem_ratModularForms (by subst hk; exact ⟨6 * D, by ring⟩)
        (by have := hD.pos; omega)⟩ : ModularForm.ratModularForms (2 * k)) =
      ⟨dyadicEisensteinCombo (by have := hD.pos; omega) 1 a ha_le m,
        dyadicEisensteinCombo_mem_ratModularForms (by subst hk; exact ⟨6 * D, by ring⟩)
          (by have := hD.pos; omega) 1 a ha_le m⟩ := by
    apply Subtype.ext; ext τ
    rw [eisensteinSqAdd_apply, dyadicEisensteinCombo_apply, Fin.sum_univ_two]
    simp only [a, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_one, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero]
    congr 1
    · congr 1
      have hc : ∀ {k₁ k₂ : ℕ} (h1 : 3 ≤ k₁) (h2 : 3 ≤ k₂), k₁ = k₂ →
          _root_.ModularForm.E h1 τ = _root_.ModularForm.E h2 τ :=
        fun _ _ h ↦ by subst h; rfl
      exact hc _ _ (one_mul k).symm
  simpa [hpow1, hsub] using hirr

/-! ### 6. Unconditional Non-Vacuity Witnesses -/

/-- Concrete weight-$24$ non-vacuity witness for **Theorem `FaberIrred`**: the rational Faber
polynomial of $E_{12}^2 + E_{24}$ ($D = 1 = 2^0$, $k = 12$) is irreducible in $\mathbb{Q}[X]$. -/
theorem faber_irred_twelve :
    Irreducible (ModularForm.ratLevelOneFaberPoly
      (by decide : Even (2 * 12)) (by decide : 4 ≤ 2 * 12)
      ⟨eisensteinSqAdd 12 (by decide),
        eisensteinSqAdd_mem_ratModularForms ⟨6, rfl⟩ (by decide)⟩) :=
  faber_irred (isPowerOfTwo_two_pow 0) rfl

/-- Concrete $3$-term weight-$48$ non-vacuity witness for **Theorem `t:linearcombo`**: for
$D = 1$, $k = 12$, $t = 3$, $\ell = 2$, $a = (0, 1, 2)$, and $m = (3, -1, 4)$ ($m_1 = 3$ odd and
$\frac{1}{2}(3 - 1 + 4) = 3$ odd), the rational Faber polynomial of
$3 E_{12}^4 - E_{24}^2 + 4 E_{48}$ is irreducible in $\mathbb{Q}[X]$. -/
theorem faber_irred_linear_combo_witness :
    let a : Fin 3 → ℕ := ![0, 1, 2]
    let m : Fin 3 → ℤ := ![3, -1, 4]
    StrictMono a ∧ (∀ j : Fin 3, a j ≤ 2) ∧ Odd (m ⟨0, by decide⟩) ∧
      Even (∑ j : Fin 3, m j) ∧ Odd ((∑ j : Fin 3, m j) / 2) ∧
      Irreducible (ModularForm.ratLevelOneFaberPoly
        (by decide : Even (2 ^ 2 * 12)) (by decide : 4 ≤ 2 ^ 2 * 12)
        ⟨dyadicEisensteinCombo (by decide : 3 ≤ 12) 2 a
            (fun j ↦ by fin_cases j <;> decide) m,
          dyadicEisensteinCombo_mem_ratModularForms ⟨6, rfl⟩ (by decide) 2 a
            (fun j ↦ by fin_cases j <;> decide) m⟩) := by
  intro a m
  have ha_mono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have ha_le : ∀ j : Fin 3, a j ≤ 2 := fun j ↦ by fin_cases j <;> decide
  have hm_first : Odd (m ⟨0, by decide⟩) := ⟨1, by decide⟩
  have hm_sum : (∑ j : Fin 3, m j) = 6 := by decide
  have hM_even : Even (∑ j : Fin 3, m j) := by rw [hm_sum]; exact ⟨3, rfl⟩
  have hM_half : Odd ((∑ j : Fin 3, m j) / 2) := by rw [hm_sum]; exact ⟨1, rfl⟩
  exact ⟨ha_mono, ha_le, hm_first, hM_even, hM_half,
    faber_irred_linear_combo (isPowerOfTwo_two_pow 0) rfl (by decide : 1 ≤ 3) 2 a ha_mono ha_le m
      hm_first hM_even hM_half⟩

end Papers.arxiv_2605_09738

end
