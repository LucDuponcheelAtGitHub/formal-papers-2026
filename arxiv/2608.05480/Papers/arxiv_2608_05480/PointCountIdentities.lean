module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Ken Ono, "Modularity of Point
   Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities", arXiv:2608.05480,
   https://arxiv.org/abs/2608.05480. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2608_05480.ChargeModularity
public import Papers.arxiv_2608_05480.MasterTransformation

import Mathlib.Tactic.Ring

/-!
# Main Point-Count Identities, Warnaar Matching, and $(3, 10)$ Example

This module proves Remark 1.2 (`\label{rem:fermionic}`), Theorem 1.1 (`\label{thm:main}` (1)–(3)),
the $a = 3$ layer of the Huang–Jiang–Oblomkov conjecture (`huangJiangOblomkovConjectureAt_three`),
and the explicit $(a, b) = (3, 10)$ example of Kenny Lau and Ken Ono, *"Modularity of Point Counts
for the Curves $X^a = Y^b$: New Rogers–Ramanujan Identities"* (`arXiv:2608.05480v1`) under
standard Lean axioms:

1. **Remark 1.2 (`\label{rem:fermionic}`)**: exact identification of $Z_{3, 3k \mp 1}(q)$ with the
   fermionic sum sides of Warnaar's $A_2$ Andrews--Gordon identities for $\lVert q \rVert < 1$.
2. **Theorem 1.1 (`\label{thm:main}` (1)–(3))**: $Z_{3,b}(q) = P_{3,b}(q)$ unconditionally for all
   $b > 3$ coprime to $3$ and $\lVert q \rVert < 1$ (`huangJiangOblomkovConjectureAt_three`), the
   point-count bridge $P_{3,b}^{\mathrm{pt}}(|F|^{-1}) = Z_{3,b}(|F|^{-1}) = P_{3,b}(|F|^{-1})$
   under `AddSubmonoid.HuangJiangOblomkovPointCountHypothesis[For]`, level-$(b + 3)$ Jacobi theta
   quotient identification, holomorphicity, nonvanishing on $\mathbb{H}$, weight-$0$ modularity with
   finite-order character on $\Gamma(b + 3)$, and cusp meromorphicity.
3. **Example $(a, b) = (3, 10)$ (`main.tex:413–446`)**: Frobenius number $17$, gap set
   $\mathcal{G}_{3,10}$, quadratic form $Q_{3,10}$, integer-cone inequalities, and the explicit
   $q$-series-to-theta identity at $(3, 10)$.

## Source correspondence

- Source: `main.tex` (`arXiv:2608.05480v1`)
  - `\label{rem:fermionic}`: `rem_fermionic_minus`, `rem_fermionic_minus_prod`,
    `rem_fermionic_plus`, `rem_fermionic_plus_prod`, `rem_fermionic`.
  - `\label{thm:main}` (1)–(3): `thm_main_part1_for`, `thm_main_part1`, `thm_main_part2`,
    `thm_main_part2_expanded`, `huangJiangOblomkovConjectureAt_three`, `thm_main_part3`,
    `thm_main_for`, `thm_main`.
  - Example `(3, 10)` (`main.tex:413–446`): `example_three_ten_identity`, `example_three_ten_full`.
-/

public section

namespace Papers.arxiv_2608_05480

open Complex Filter
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Polynomial Real Topology

/-! ### §1 Remark 1.2 (`\label{rem:fermionic}`): Matching $Z_{3,b}(q)$ to Warnaar's $A_2$ Sums -/

private lemma antitone_fin_iff_succ_pt {k : ℕ} {r : Fin k → ℕ} :
    Antitone r ↔ ∀ i : Fin (k - 1), r ⟨i.1 + 1, by omega⟩ ≤ r ⟨i.1, by omega⟩ := by
  refine ⟨fun hr i ↦ hr (Fin.mk_le_mk.mpr (Nat.le_succ i.1)), fun h ↦ ?_⟩
  suffices ∀ (d : ℕ) (x y : Fin k), y.1 - x.1 = d → x ≤ y → r y ≤ r x from
    fun x y hxy ↦ this (y.1 - x.1) x y rfl hxy
  intro d; induction d with
  | zero =>
    intro x y hd hxy
    obtain rfl : x = y := Fin.ext (by have := Fin.le_def.mp hxy; omega)
    exact le_rfl
  | succ d ih =>
    intro x y hd hxy
    have hx1 : x.1 + 1 < k := by have := y.2; omega
    exact (ih ⟨x.1 + 1, hx1⟩ y (by dsimp; omega) (Fin.mk_le_mk.mpr (by omega))).trans
      (h ⟨x.1, by omega⟩)

private lemma prod_qBinom_chain_eq_zero_of_not_antitone_pt {R : Type*} [CommRing R] (q : R)
    {k : ℕ} {r : Fin k → ℕ} (hr : ¬ Antitone r) :
    (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) = 0 := by
  rw [antitone_fin_iff_succ_pt] at hr; push Not at hr
  obtain ⟨i, hi⟩ := hr
  exact Finset.prod_eq_zero (Finset.mem_univ i) (QAnalogue.qBinom_eq_zero_of_lt q hi)

private lemma prod_qBinom_master_eq_zero_of_not_le {R : Type*} [CommRing R] (q : R)
    {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) {r : Fin ℓ → ℕ} (hr : Antitone r) {m : Fin ℓ → ℕ}
    (hnot : ¬ ∀ i : Fin ℓ, m i ≤ r i + s) :
    QAnalogue.qBinom q (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
        ∏ i : Fin (ℓ - 1),
          QAnalogue.qBinom q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
            (m ⟨i.1, by omega⟩) =
      0 := by
  by_contra hne
  apply hnot
  suffices ∀ (d : ℕ) (i : Fin ℓ), ℓ - 1 - i.1 = d → m i ≤ r i + s from
    fun i ↦ this (ℓ - 1 - i.1) i rfl
  intro d; induction d with
  | zero =>
    intro i hi
    have hi_eq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
    have hq_ne : QAnalogue.qBinom q (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) ≠ 0 := by
      intro h0; apply hne; rw [h0, zero_mul]
    by_contra hgt; push Not at hgt
    exact hq_ne (QAnalogue.qBinom_eq_zero_of_lt q (by simpa [hi_eq] using hgt))
  | succ d ih =>
    intro i hi
    have hilt : i.1 + 1 < ℓ := by have := i.2; omega
    have hnext := ih ⟨i.1 + 1, hilt⟩ (by dsimp; omega)
    have hr_anti : r ⟨i.1 + 1, hilt⟩ ≤ r i := hr (Fin.mk_le_mk.mpr (Nat.le_succ i.1))
    have hq_ne : QAnalogue.qBinom q
        (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
        (m ⟨i.1, by omega⟩) ≠ 0 := by
      intro h0; apply hne
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨i.1, by omega⟩ : Fin (ℓ - 1))) h0, mul_zero]
    by_contra hgt; push Not at hgt
    exact hq_ne (QAnalogue.qBinom_eq_zero_of_lt q (by dsimp at *; omega))

private lemma reassemble_minus_term_eq_warnaar (q : ℂ) {k : ℕ} (hk : 2 ≤ k) (r : Fin k → ℕ) :
    (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
        fixedBoundarySeriesMinus q k r =
      ∑' m : Fin (k - 1) → ℕ, QSeries.warnaarA2MinusTermOfGeTwo q hk r m := by
  by_cases hr : Antitone r
  · let box : Finset (Fin (k - 1) → ℕ) :=
      Fintype.piFinset fun i : Fin (k - 1) ↦
        Finset.range (r ⟨i.1, by omega⟩ + r ⟨k - 1, by omega⟩ + 1)
    rw [thm_fixed_boundary_minus q hk hr, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
      (tsum_eq_sum (s := box) fun m hm ↦ ?_).symm
    · rw [QSeries.warnaarA2MinusTermOfGeTwo_def]; ring
    · let r' : Fin (k - 1) → ℕ := fun i ↦ r ⟨i.1, by omega⟩
      have hr' : Antitone r' := fun _ _ h ↦ hr h
      have hnot : ¬ ∀ i : Fin (k - 1), m i ≤ r' i + r ⟨k - 1, by omega⟩ := fun hle ↦
        hm (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i)))
      have hprod0 := prod_qBinom_master_eq_zero_of_not_le q (by omega : 1 ≤ k - 1) hr' hnot
      have hprod_eq :
          QAnalogue.qBinom q (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) *
              (∏ i : Fin (k - 2),
                QAnalogue.qBinom q
                  (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                  (m ⟨i.1, by omega⟩)) =
            QAnalogue.qBinom q (r' ⟨(k - 1) - 1, by omega⟩ + r ⟨k - 1, by omega⟩)
                (m ⟨(k - 1) - 1, by omega⟩) *
              ∏ i : Fin ((k - 1) - 1),
                QAnalogue.qBinom q
                  (r' ⟨i.1, by omega⟩ - r' ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                  (m ⟨i.1, by omega⟩) :=
        rfl
      rw [QSeries.warnaarA2MinusTermOfGeTwo_def, mul_assoc, hprod_eq, hprod0, mul_zero]
  · obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, k = k₀ + 2 := ⟨k - 2, by omega⟩
    rw [prod_qBinom_chain_eq_zero_of_not_antitone_pt q hr, mul_zero, zero_mul]
    have hvan : ∀ m : Fin (k₀ + 2 - 1) → ℕ,
        QSeries.warnaarA2MinusTermOfGeTwo q hk r m = 0 := fun m ↦ by
      rw [QSeries.warnaarA2MinusTermOfGeTwo_add_two]
      exact QSeries.warnaarA2MinusTerm_of_not_antitone q hr m
    simp_rw [hvan, tsum_zero]

private lemma reassemble_plus_term_eq_warnaar (q : ℂ) {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℕ) :
    (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
        fixedBoundarySeriesPlus q k r =
      ∑' m : Fin k → ℕ, QSeries.warnaarA2PlusTermOfPos q hk r m := by
  by_cases hr : Antitone r
  · let box : Finset (Fin k → ℕ) :=
      Fintype.piFinset fun i : Fin k ↦ Finset.range (r i + r ⟨k - 1, by omega⟩ + 1)
    rw [thm_fixed_boundary_plus q hk hr, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
      (tsum_eq_sum (s := box) fun m hm ↦ ?_).symm
    · rw [QSeries.warnaarA2PlusTermOfPos_def]; ring
    · have hnot : ¬ ∀ i : Fin k, m i ≤ r i + r ⟨k - 1, by omega⟩ := fun hle ↦
        hm (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i)))
      have hprod0 := prod_qBinom_master_eq_zero_of_not_le q hk hr hnot
      rw [QSeries.warnaarA2PlusTermOfPos_def, mul_assoc,
        show 2 * r ⟨k - 1, by omega⟩ = r ⟨k - 1, by omega⟩ + r ⟨k - 1, by omega⟩ by ring,
        hprod0, mul_zero]
  · obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, k = k₀ + 1 := ⟨k - 1, by omega⟩
    rw [prod_qBinom_chain_eq_zero_of_not_antitone_pt q hr, mul_zero, zero_mul]
    have hvan : ∀ m : Fin (k₀ + 1) → ℕ, QSeries.warnaarA2PlusTermOfPos q hk r m = 0 := fun m ↦ by
      rw [QSeries.warnaarA2PlusTermOfPos_succ]
      exact QSeries.warnaarA2PlusTerm_of_not_antitone q hr m
    simp_rw [hvan, tsum_zero]

/-- **Remark 1.2 (minus iterated form, `\label{rem:fermionic}`)**: for $k \ge 2$ and
$\lVert q \rVert < 1$, $Z_{3, 3k - 1}(q)$ equals the iterated sum of Warnaar's negative $A_2$
Andrews--Gordon identity. -/
theorem rem_fermionic_minus {k : ℕ} (hk : 2 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
      ∑' r : Fin k → ℕ, ∑' m : Fin (k - 1) → ℕ,
        QSeries.warnaarA2MinusTermOfGeTwo q hk r m := by
  rw [semigroupThetaSeries_three_mul_sub_one_eq_reassemble hk hq]
  exact tsum_congr fun r ↦ reassemble_minus_term_eq_warnaar q hk r

/-- **Remark 1.2 (minus joint product form, `\label{rem:fermionic}`)** for $k \ge 2$ and
$\lVert q \rVert < 1$. -/
theorem rem_fermionic_minus_prod {k : ℕ} (hk : 2 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
      ∑' p : (Fin k → ℕ) × (Fin (k - 1) → ℕ),
        QSeries.warnaarA2MinusTermOfGeTwo q hk p.1 p.2 := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, k = k₀ + 2 := ⟨k - 2, by omega⟩
  rw [rem_fermionic_minus hk hq]
  exact ((QSeries.summable_norm_warnaarA2MinusTerm_prod hq k₀).of_norm.tsum_prod).symm

/-- **Remark 1.2 (plus iterated form, `\label{rem:fermionic}`)**: for $k \ge 1$ and
$\lVert q \rVert < 1$, $Z_{3, 3k + 1}(q)$ equals the iterated sum of Warnaar's positive $A_2$
Andrews--Gordon identity. -/
theorem rem_fermionic_plus {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
      ∑' r : Fin k → ℕ, ∑' m : Fin k → ℕ,
        QSeries.warnaarA2PlusTermOfPos q hk r m := by
  rw [semigroupThetaSeries_three_mul_add_one_eq_reassemble hk hq]
  exact tsum_congr fun r ↦ reassemble_plus_term_eq_warnaar q hk r

/-- **Remark 1.2 (plus joint product form, `\label{rem:fermionic}`)** for $k \ge 1$ and
$\lVert q \rVert < 1$. -/
theorem rem_fermionic_plus_prod {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
      ∑' p : (Fin k → ℕ) × (Fin k → ℕ),
        QSeries.warnaarA2PlusTermOfPos q hk p.1 p.2 := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, k = k₀ + 1 := ⟨k - 1, by omega⟩
  rw [rem_fermionic_plus hk hq]
  exact ((QSeries.summable_norm_warnaarA2PlusTerm_prod hq k₀).of_norm.tsum_prod).symm

private lemma eq_three_mul_add_one_or_sub_one_pt {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    (∃ k : ℕ, 1 ≤ k ∧ b = 3 * k + 1) ∨ (∃ k : ℕ, 2 ≤ k ∧ b = 3 * k - 1) := by
  have hnot : ¬ 3 ∣ b := Nat.prime_three.coprime_iff_not_dvd.mp hcop
  rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with h1 | h2
  · exact Or.inl ⟨b / 3, by omega, by omega⟩
  · exact Or.inr ⟨(b + 1) / 3, by omega, by omega⟩

/-- **Remark 1.2 (`\label{rem:fermionic}`)** unified across all $b > 3$ coprime to $3$ on
$\lVert q \rVert < 1$. -/
theorem rem_fermionic {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) {q : ℂ} (hq : ‖q‖ < 1) :
    (∃ (k : ℕ) (hk : 1 ≤ k), b = 3 * k + 1 ∧
      AddSubmonoid.semigroupThetaSeries 3 b q =
        ∑' r : Fin k → ℕ, ∑' m : Fin k → ℕ, QSeries.warnaarA2PlusTermOfPos q hk r m) ∨
    (∃ (k : ℕ) (hk : 2 ≤ k), b = 3 * k - 1 ∧
      AddSubmonoid.semigroupThetaSeries 3 b q =
        ∑' r : Fin k → ℕ, ∑' m : Fin (k - 1) → ℕ,
          QSeries.warnaarA2MinusTermOfGeTwo q hk r m) := by
  rcases eq_three_mul_add_one_or_sub_one_pt hb hcop with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact Or.inl ⟨k, hk, rfl, rem_fermionic_plus hk hq⟩
  · exact Or.inr ⟨k, hk, rfl, rem_fermionic_minus hk hq⟩

/-! ### §2 Theorem 1.1 (`\label{thm:main}` (1)–(3)) and Example $(a, b) = (3, 10)$ -/

/-- Unconditional HJO identity in the minus family ($b = 3k - 1$, $k \ge 2$) for
$\lVert q \rVert < 1$. -/
theorem semigroupThetaSeries_three_mul_sub_one_eq_chargeProduct {k : ℕ} (hk : 2 ≤ k) {q : ℂ}
    (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
      AddSubmonoid.semigroupChargeProduct 3 (3 * k - 1) q := by
  rw [rem_fermionic_minus hk hq, warnaar_a2_minus hq hk,
    semigroupChargeProduct_three_mul_sub_one hk hq]

/-- Unconditional HJO identity in the plus family ($b = 3k + 1$, $k \ge 1$) for
$\lVert q \rVert < 1$. -/
theorem semigroupThetaSeries_three_mul_add_one_eq_chargeProduct {k : ℕ} (hk : 1 ≤ k) {q : ℂ}
    (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
      AddSubmonoid.semigroupChargeProduct 3 (3 * k + 1) q := by
  rw [rem_fermionic_plus hk hq, warnaar_a2_plus hq hk,
    semigroupChargeProduct_three_mul_add_one hk hq]

/-- **Theorem 1.1(2) (`\label{thm:main}`)** in compact form: $Z_{3,b}(q) = P_{3,b}(q)$ for all
$b > 3$ coprime to $3$ and all $\lVert q \rVert < 1$. -/
theorem thm_main_part2 {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 b q = AddSubmonoid.semigroupChargeProduct 3 b q := by
  rcases eq_three_mul_add_one_or_sub_one_pt hb hcop with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact semigroupThetaSeries_three_mul_add_one_eq_chargeProduct hk hq
  · exact semigroupThetaSeries_three_mul_sub_one_eq_chargeProduct hk hq

/-- **Theorem 1.1(2) (`\label{thm:main}`)** in explicit expanded Pochhammer-sum and
infinite-product form. -/
theorem thm_main_part2_expanded {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) {q : ℂ}
    (hq : ‖q‖ < 1) :
    (∑' n : AddSubmonoid.semigroupIntCone 3 b,
        q ^ AddSubmonoid.semigroupQuadForm 3 b (fun t ↦ (n.1 t : ℤ)) *
          ∏ g ∈ AddSubmonoid.pairGapFinset 3 b,
            TauCeti.qPochhammer q q (n.1 (g : ℤ) - n.1 ((g : ℤ) - ((3 + b : ℕ) : ℤ))) /
              (TauCeti.qPochhammer q q (n.1 (g : ℤ) - n.1 ((g : ℤ) - (3 : ℕ))) *
                TauCeti.qPochhammer q q (n.1 (g : ℤ) - n.1 ((g : ℤ) - (b : ℕ))))) =
      ∏' i : ℕ, (1 - q ^ (i + 1)) ^ (-AddSubmonoid.semigroupCharge 3 b (i + 1)) := by
  have h := thm_main_part2 hb hcop hq
  rw [AddSubmonoid.semigroupThetaSeries_eq_tsum_subtype, AddSubmonoid.semigroupChargeProduct_def]
    at h
  refine Eq.trans ?_ h
  refine tsum_congr fun n ↦ ?_
  rw [AddSubmonoid.semigroupPochhammerProd_def, ← zpow_natCast,
    Int.toNat_of_nonneg (AddSubmonoid.semigroupQuadForm_nonneg_of_mem_semigroupIntCone (by decide)
      (by omega) hcop n.2)]

/-- Proof of the $a = 3$ layer of the Huang--Jiang--Oblomkov conjecture for all $b > 3$ coprime
to $3$. -/
theorem huangJiangOblomkovConjectureAt_three {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    AddSubmonoid.HuangJiangOblomkovConjectureAt 3 b := by
  rw [AddSubmonoid.huangJiangOblomkovConjectureAt_iff]
  exact fun _ hq ↦ thm_main_part2 hb hcop hq

private lemma norm_card_inv_lt_one (F : Type*) [Field F] [Fintype F] :
    ‖((Fintype.card F : ℂ)⁻¹)‖ < 1 := by
  rw [norm_inv, Complex.norm_natCast, inv_lt_one_iff₀]
  exact Or.inr (by exact_mod_cast Fintype.one_lt_card)

/-- **Theorem 1.1(1) (`\label{thm:main}`)** over a specific finite field `F`, assuming the
unpublished point-count identity `AddSubmonoid.HuangJiangOblomkovPointCountHypothesisFor F 3 b`. -/
theorem thm_main_part1_for {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b)
    (F : Type*) [Field F] [Fintype F]
    (hHJO : AddSubmonoid.HuangJiangOblomkovPointCountHypothesisFor F 3 b) :
    AddSubmonoid.normalizedCurvePointCount F 3 b =
        AddSubmonoid.semigroupThetaSeries 3 b ((Fintype.card F : ℂ)⁻¹) ∧
      AddSubmonoid.semigroupThetaSeries 3 b ((Fintype.card F : ℂ)⁻¹) =
        AddSubmonoid.semigroupChargeProduct 3 b ((Fintype.card F : ℂ)⁻¹) ∧
      AddSubmonoid.normalizedCurvePointCount F 3 b =
        AddSubmonoid.semigroupChargeProduct 3 b ((Fintype.card F : ℂ)⁻¹) := by
  have h1 := hHJO.normalizedCurvePointCount_eq
  have h2 := thm_main_part2 hb hcop (norm_card_inv_lt_one F)
  exact ⟨h1, h2, h1.trans h2⟩

/-- **Theorem 1.1(1) (`\label{thm:main}`)** over every finite field `F` in an arbitrary universe,
assuming `AddSubmonoid.HuangJiangOblomkovPointCountHypothesis 3 b`. -/
theorem thm_main_part1 {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b)
    (hHJO : AddSubmonoid.HuangJiangOblomkovPointCountHypothesis 3 b)
    (F : Type*) [Field F] [Fintype F] :
    AddSubmonoid.normalizedCurvePointCount F 3 b =
        AddSubmonoid.semigroupThetaSeries 3 b ((Fintype.card F : ℂ)⁻¹) ∧
      AddSubmonoid.semigroupThetaSeries 3 b ((Fintype.card F : ℂ)⁻¹) =
        AddSubmonoid.semigroupChargeProduct 3 b ((Fintype.card F : ℂ)⁻¹) ∧
      AddSubmonoid.normalizedCurvePointCount F 3 b =
        AddSubmonoid.semigroupChargeProduct 3 b ((Fintype.card F : ℂ)⁻¹) :=
  thm_main_part1_for hb hcop F (hHJO.forField F)

/-- **Theorem 1.1(3) (`\label{thm:main}`)**: level-$(b+3)$ Jacobi theta quotient evaluation of
$Z_{3,b}(q)$ for all $\lVert q \rVert < 1$, holomorphicity, nonvanishing on $\mathbb{H}$,
weight-$0$ modularity on $\Gamma(b+3)$ with a character of order dividing $12(b+3)$, and
rational-$q$-power cusp asymptotics. -/
theorem thm_main_part3 {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    (∀ ⦃q : ℂ⦄, ‖q‖ < 1 →
      AddSubmonoid.semigroupThetaSeries 3 b q =
        (TauCeti.qPochhammerInf (q ^ (b + 3)) (q ^ (b + 3))) ^ 2 /
            (TauCeti.qPochhammerInf q q) ^ 2 *
          ∏ j : Fin 3, TauCeti.qTheta (q ^ (b + 3)) (q ^ thetaShifts3 b j)) ∧
    (∀ j : Fin 3, 1 ≤ thetaShifts3 b j ∧ thetaShifts3 b j < b + 3) ∧
    (∀ τ : ℍ,
      cexp (2 * π * I * ((-(((b : ℚ) - 1) / (12 * ((b : ℚ) + 3))) : ℚ) : ℂ) * τ) *
          AddSubmonoid.semigroupThetaSeries 3 b (cexp (2 * π * I * τ)) =
        modularChargeFunction3 b τ) ∧
    (∀ τ : ℍ,
      modularChargeFunction3 b τ =
        ModularForm.levelThetaQuotientModularUnit (b + 3) (thetaShifts3 b) τ) ∧
    MDiff (modularChargeFunction3 b) ∧
    (∀ τ : ℍ, modularChargeFunction3 b τ ≠ 0) ∧
    (∀ (γ : CongruenceSubgroup.Gamma (b + 3)) (τ : ℍ),
      modularChargeFunction3 b (γ • τ) =
        (modularChargeCharacter3 hb hcop γ : ℂ) * modularChargeFunction3 b τ) ∧
    (∀ γ : CongruenceSubgroup.Gamma (b + 3),
      modularChargeCharacter3 hb hcop γ ^ (12 * (b + 3)) = 1) ∧
    (∀ σ : SL(2, ℤ), ∃ (ν : ℚ) (c₀ : ℝ), 0 < c₀ ∧ Tendsto (fun τ : ℍ ↦
      ‖modularChargeFunction3 b (σ • τ)‖ / ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (ν : ℝ))
      atImInfty (𝓝 c₀)) := by
  refine ⟨fun q hq ↦ (thm_main_part2 hb hcop hq).trans
      (semigroupChargeProduct_three_eq_thetaQuotient hb hcop hq),
    thetaShifts3_bounds hb hcop,
    fun τ ↦ ?_,
    modularChargeFunction3_eq_levelThetaQuotientModularUnit hb hcop,
    mdifferentiable_modularChargeFunction3 hb hcop,
    modularChargeFunction3_ne_zero hb hcop,
    modularChargeFunction3_smul hb hcop,
    modularChargeCharacter3_pow_eq_one hb hcop,
    exists_rat_cusp_asymptotics_modularChargeFunction3 hb hcop⟩
  rw [thm_main_part2 hb hcop (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ),
    modularChargeFunction3_def]

/-- **Theorem 1.1 (`\label{thm:main}` (1)–(3))**, combined statement over a specific finite
field `F`. -/
theorem thm_main_for {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b)
    (F : Type*) [Field F] [Fintype F]
    (hHJO : AddSubmonoid.HuangJiangOblomkovPointCountHypothesisFor F 3 b) :
    (AddSubmonoid.normalizedCurvePointCount F 3 b =
        AddSubmonoid.semigroupThetaSeries 3 b ((Fintype.card F : ℂ)⁻¹) ∧
      AddSubmonoid.semigroupThetaSeries 3 b ((Fintype.card F : ℂ)⁻¹) =
        AddSubmonoid.semigroupChargeProduct 3 b ((Fintype.card F : ℂ)⁻¹) ∧
      AddSubmonoid.normalizedCurvePointCount F 3 b =
        AddSubmonoid.semigroupChargeProduct 3 b ((Fintype.card F : ℂ)⁻¹)) ∧
    AddSubmonoid.HuangJiangOblomkovConjectureAt 3 b ∧
    (∀ τ : ℍ,
      cexp (2 * π * I * ((-(((b : ℚ) - 1) / (12 * ((b : ℚ) + 3))) : ℚ) : ℂ) * τ) *
          AddSubmonoid.semigroupThetaSeries 3 b (cexp (2 * π * I * τ)) =
        modularChargeFunction3 b τ) ∧
    (∀ (γ : CongruenceSubgroup.Gamma (b + 3)) (τ : ℍ),
      modularChargeFunction3 b (γ • τ) =
        (modularChargeCharacter3 hb hcop γ : ℂ) * modularChargeFunction3 b τ) ∧
    (∀ σ : SL(2, ℤ), ∃ (ν : ℚ) (c₀ : ℝ), 0 < c₀ ∧ Tendsto (fun τ : ℍ ↦
      ‖modularChargeFunction3 b (σ • τ)‖ / ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (ν : ℝ))
      atImInfty (𝓝 c₀)) := by
  rcases thm_main_part3 hb hcop with ⟨_, _, h3_fn, _, _, _, h3_smul, _, h3_cusp⟩
  exact ⟨thm_main_part1_for hb hcop F hHJO, huangJiangOblomkovConjectureAt_three hb hcop,
    h3_fn, h3_smul, h3_cusp⟩

/-- **Theorem 1.1 (`\label{thm:main}` (1)–(3))**, combined universal statement. -/
theorem thm_main {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    (AddSubmonoid.HuangJiangOblomkovPointCountHypothesis 3 b →
      ∀ (F : Type*) [Field F] [Fintype F],
        AddSubmonoid.normalizedCurvePointCount F 3 b =
            AddSubmonoid.semigroupThetaSeries 3 b ((Fintype.card F : ℂ)⁻¹) ∧
          AddSubmonoid.semigroupThetaSeries 3 b ((Fintype.card F : ℂ)⁻¹) =
            AddSubmonoid.semigroupChargeProduct 3 b ((Fintype.card F : ℂ)⁻¹)) ∧
    AddSubmonoid.HuangJiangOblomkovConjectureAt 3 b ∧
    (∀ ⦃q : ℂ⦄, ‖q‖ < 1 →
      AddSubmonoid.semigroupThetaSeries 3 b q =
        (TauCeti.qPochhammerInf (q ^ (b + 3)) (q ^ (b + 3))) ^ 2 /
            (TauCeti.qPochhammerInf q q) ^ 2 *
          ∏ j : Fin 3, TauCeti.qTheta (q ^ (b + 3)) (q ^ thetaShifts3 b j)) ∧
    (∀ τ : ℍ,
      cexp (2 * π * I * ((-(((b : ℚ) - 1) / (12 * ((b : ℚ) + 3))) : ℚ) : ℂ) * τ) *
          AddSubmonoid.semigroupThetaSeries 3 b (cexp (2 * π * I * τ)) =
        modularChargeFunction3 b τ) ∧
    MDiff (modularChargeFunction3 b) ∧
    (∀ τ : ℍ, modularChargeFunction3 b τ ≠ 0) ∧
    (∀ (γ : CongruenceSubgroup.Gamma (b + 3)) (τ : ℍ),
      modularChargeFunction3 b (γ • τ) =
        (modularChargeCharacter3 hb hcop γ : ℂ) * modularChargeFunction3 b τ) ∧
    (∀ γ : CongruenceSubgroup.Gamma (b + 3),
      modularChargeCharacter3 hb hcop γ ^ (12 * (b + 3)) = 1) ∧
    (∀ σ : SL(2, ℤ), ∃ (ν : ℚ) (c₀ : ℝ), 0 < c₀ ∧ Tendsto (fun τ : ℍ ↦
      ‖modularChargeFunction3 b (σ • τ)‖ / ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (ν : ℝ))
      atImInfty (𝓝 c₀)) := by
  rcases thm_main_part3 hb hcop with
    ⟨h3_theta, _, h3_fn, _, h3_diff, h3_ne, h3_smul, h3_pow, h3_cusp⟩
  exact ⟨fun hHJO F _ _ ↦
      ⟨(thm_main_part1 hb hcop hHJO F).1, (thm_main_part1 hb hcop hHJO F).2.1⟩,
    huangJiangOblomkovConjectureAt_three hb hcop,
    h3_theta, h3_fn, h3_diff, h3_ne, h3_smul, h3_pow, h3_cusp⟩

/-- **Example $(a, b) = (3, 10)$ identity (`main.tex:438–445`)** for all $\lVert q \rVert < 1$. -/
theorem example_three_ten_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : {n : ℤ → ℕ // n ∈ AddSubmonoid.semigroupIntCone 3 10},
        q ^ (AddSubmonoid.semigroupQuadForm 3 10 (fun t ↦ (n.1 t : ℤ))).toNat *
          ((TauCeti.qPochhammer q q (n.1 11) * TauCeti.qPochhammer q q (n.1 14 - n.1 1) *
              TauCeti.qPochhammer q q (n.1 17 - n.1 4)) /
            (TauCeti.qPochhammer q q (n.1 11 - n.1 1) *
              TauCeti.qPochhammer q q (n.1 14 - n.1 4) *
              TauCeti.qPochhammer q q (n.1 17 - n.1 7))) *
          ∏ g ∈ ({1, 2, 4, 5, 7, 8, 11, 14, 17} : Finset ℕ),
            (TauCeti.qPochhammer q q (n.1 (g : ℤ) - n.1 ((g : ℤ) - 3)))⁻¹) =
      (TauCeti.qPochhammerInf (q ^ 13) (q ^ 13)) ^ 2 / (TauCeti.qPochhammerInf q q) ^ 2 *
        (TauCeti.qTheta (q ^ 13) (q ^ 4)) ^ 2 * TauCeti.qTheta (q ^ 13) (q ^ 5) := by
  rw [← semigroupThetaSeries_three_ten_eq_explicit hq,
    thm_main_part2 (by decide) (by decide) hq, semigroupChargeProduct_three_ten hq]

/-- Full $(a, b) = (3, 10)$ summary (`main.tex:413–445`): Frobenius number $17$, gap set
$\mathcal{G}_{3,10}$, quadratic form $Q_{3,10}$, cone inequalities, and explicit $q$-series
theta-quotient identity. -/
theorem example_three_ten_full :
    (17 ∈ AddSubmonoid.pairGapFinset 3 10 ∧
      ∀ g ∈ AddSubmonoid.pairGapFinset 3 10, g ≤ 17) ∧
    AddSubmonoid.pairGapFinset 3 10 = {1, 2, 4, 5, 7, 8, 11, 14, 17} ∧
    (∀ n : ℤ → ℤ, AddSubmonoid.semigroupQuadForm 3 10 n =
      (∑ g ∈ ({1, 2, 4, 5, 7, 8, 11, 14, 17} : Finset ℕ), (n g) ^ 2) +
        n 1 * n 2 + n 2 * n 4 + n 4 * n 5 + n 5 * n 7 + n 7 * n 8 -
        n 1 * n 11 - n 2 * n 14 - n 4 * n 14 - n 5 * n 17 - n 7 * n 17) ∧
    (∀ n : ℤ → ℕ, n ∈ AddSubmonoid.semigroupIntCone 3 10 ↔
      (∀ k : ℤ, (∀ g ∈ ({1, 2, 4, 5, 7, 8, 11, 14, 17} : Finset ℕ), k ≠ (g : ℤ)) → n k = 0) ∧
        (n 2 ≤ n 5 ∧ n 5 ≤ n 8 ∧ n 8 ≤ n 11 ∧ n 11 ≤ n 14 ∧ n 14 ≤ n 17) ∧
        (n 1 ≤ n 4 ∧ n 4 ≤ n 7) ∧
        (n 7 ≤ n 17 ∧ n 4 ≤ n 14 ∧ n 1 ≤ n 11)) ∧
    (∀ ⦃q : ℂ⦄, ‖q‖ < 1 → AddSubmonoid.semigroupThetaSeries 3 10 q =
      (TauCeti.qPochhammerInf (q ^ 13) (q ^ 13)) ^ 2 / (TauCeti.qPochhammerInf q q) ^ 2 *
        (TauCeti.qTheta (q ^ 13) (q ^ 4)) ^ 2 * TauCeti.qTheta (q ^ 13) (q ^ 5)) :=
  ⟨frobenius_three_ten, pairGapFinset_three_ten, semigroupQuadForm_three_ten,
    fun _ ↦ mem_semigroupIntCone_three_ten_iff,
    fun _ hq ↦ (thm_main_part2 (by decide) (by decide) hq).trans
      (semigroupChargeProduct_three_ten hq)⟩

end Papers.arxiv_2608_05480
