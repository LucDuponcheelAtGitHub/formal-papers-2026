module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "Cyclic Shuffle Groups:
   Universal Two-Transitivity and Complete Classification", arXiv:2608.12526,
   https://arxiv.org/abs/2608.12526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.BurnessGuralnick
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import Papers.arxiv_2608_12526.Defs
public import Papers.arxiv_2608_12526.Parity
public import Papers.arxiv_2608_12526.ResidualCommutator
public import Papers.arxiv_2608_12526.FourPileAffine
public import Papers.arxiv_2608_12526.Antipodal

import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating Containment for Large Numbers of Piles (`k ≥ 5` and `k = 4`)

This module formalizes Section 7 (`\label{prop:alternating-at-least-five}` and
`\label{prop:alternating-four-piles}`) of Benjamin Marsh, *Cyclic Shuffle Groups: Universal
Two-Transitivity and Complete Classification* (`arXiv:2608.12526`), combining the controlled
commutator fixed-point-ratio calculations of `ResidualCommutator.lean` with the canonical
Burness–Guralnick and Cameron–Praeger $2$-transitive classification results:

1. **Subgroup and doubly-transitive classification bridges**:
   - `range_toPermHom_subgroup_eq` and `alternatingGroup_le_of_le_range_toPermHom`: translates
     `alternatingGroup α ≤ (MulAction.toPermHom H α).range` back to `alternatingGroup α ≤ H` for
     subgroups `H ≤ Equiv.Perm α`.
   - `isPrimePow_natCard_of_isAffineTwoTransitive` and
     `not_isAffineTwoTransitive_of_two_distinct_prime_dvd`: rules out affine $2$-transitive
     actions when two distinct primes divide `Nat.card Ω`, yielding
     `isAlmostSimple_of_two_pretransitive_of_two_distinct_prime_dvd` via
     `MulAction.cameronPraeger_doublyTransitive`.
2. **Proposition 7.6**:
   - `alternatingGroup_le_of_five_le` and `alternatingGroup_le_of_five_le_of_not_pow`: for
     $k \ge 5$ and $n \ge 1$ not a power of $k$ (so $t = \mathrm{residualPart}(k, n) > 1$), taking
     a prime divisor $p \mid t$ gives $c^{t/p} \in H_{k,n}$ of order $p \ge 2$ with fixed point
     ratio $(k - 2) / k \ge 3 / 5 > 1 / \sqrt{3} \ge 1 / \sqrt{p + 1}$, whence
     $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le H_{k, n}$.
3. **Proposition 7.7**:
   - Part (i) (`residualPart_four_eq_two_iff`,
     `isPermActionEquiv_cyclicShuffleGroup_four_of_residualPart_eq_two`,
     `isPermActionEquiv_cyclicShuffleGroup_four_affine_of_residualPart_eq_two`): when $k = 4$ and
     $t = 2$, $n = 2 \cdot 4^s$ and $(H_{4,n}, \mathrm{Fin}(4 n))$ is permutationally equivalent
     to $\mathrm{AGL}(2 s + 3, 2)$.
   - Part (ii) (`alternatingGroup_le_four_piles`, `alternatingGroup_le_four_piles_of_not_pow`):
     when $k = 4$, $t > 1$, and $t \ne 2$, either a prime $p \ge 5$ divides $t$ (giving
     $\mathrm{fpr}(c^{t/p}) = 1/2 > 1/\sqrt{p+1}$) or $3 \mid t$ (forcing $2, 3 \mid 4 n$, hence
     almost simple $2$-transitivity and $\mathrm{fpr}(c^{t/3}) = 1/2 \notin \{1/3, 5/14\}$), so
     $\mathrm{Alt}(\mathrm{Fin}(4 n)) \le H_{4, n}$.
4. **Non-vacuity witnesses**:
   - Explicit verifications at `(k, n) = (5, 2)`, `(4, 3)`, `(4, 5)`, and `(4, 2)`.

## Main declarations

- `Papers.arxiv_2608_12526.range_toPermHom_subgroup_eq`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_of_le_range_toPermHom`,
  `Papers.arxiv_2608_12526.isPrimePow_natCard_of_isAffineTwoTransitive`,
  `Papers.arxiv_2608_12526.not_isAffineTwoTransitive_of_two_distinct_prime_dvd`,
- `Papers.arxiv_2608_12526.isAlmostSimple_of_two_pretransitive_of_two_distinct_prime_dvd`
- `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_of_prime_dvd`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_of_five_le`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_of_five_le_of_not_pow`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_dichotomy_of_five_le`
- `Papers.arxiv_2608_12526.residualPart_four_eq_two_iff`,
  `isPermActionEquiv_cyclicShuffleGroup_four_of_residualPart_eq_two`,
  `isPermActionEquiv_cyclicShuffleGroup_four_affine_of_residualPart_eq_two`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_four_piles`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_four_piles_of_not_pow`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_four_piles_dichotomy`
- `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_five_two`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_five_two_eq_alternatingGroup`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_four_three`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_four_three_eq_top`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_four_five`,
  `Papers.arxiv_2608_12526.isPermActionEquiv_cyclicShuffleGroup_four_two_affine`

## Source correspondence

- `main.tex` (`arXiv:2608.12526`):
  - Section 7 (`L647–780`):
    - Lemma 7.1: imported from `ResidualCommutator.lean`.
    - Theorems 7.2–7.3, Corollary 7.4, Lemma 7.5: imported from
      `PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.{Defs,BurnessGuralnick}`.
    - Proposition 7.6 (`\label{prop:alternating-at-least-five}`, `L734–747`):
      `alternatingGroup_le_of_five_le`, `alternatingGroup_le_of_five_le_of_not_pow`.
    - Proposition 7.7 (`\label{prop:alternating-four-piles}`, `L749–779`):
      `isPermActionEquiv_cyclicShuffleGroup_four_of_residualPart_eq_two`,
      `isPermActionEquiv_cyclicShuffleGroup_four_affine_of_residualPart_eq_two`,
      `alternatingGroup_le_four_piles`, `alternatingGroup_le_four_piles_of_not_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

open PaperLib

/-! ### 1. Subgroup permutation-image and doubly-transitive bridges -/

/-- For any permutation subgroup $H \le \mathrm{Sym}(\alpha)$, the range of
`MulAction.toPermHom H α` coincides with $H$. -/
theorem range_toPermHom_subgroup_eq {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    (MulAction.toPermHom H α).range = H := by
  ext σ
  exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ h.2, fun hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩

/-- Translating alternating-group containment in `(MulAction.toPermHom H α).range` back to
`alternatingGroup α ≤ H` for a permutation subgroup $H \le \mathrm{Sym}(\alpha)$. -/
theorem alternatingGroup_le_of_le_range_toPermHom {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)}
    (hAlt : alternatingGroup α ≤ (MulAction.toPermHom H α).range) :
    alternatingGroup α ≤ H :=
  hAlt.trans (range_toPermHom_subgroup_eq H).le

/-- Every affine $2$-transitive permutation action has prime-power degree `Nat.card Ω`. -/
theorem isPrimePow_natCard_of_isAffineTwoTransitive {G Ω : Type*} [Group G] [MulAction G Ω]
    (hAff : MulAction.IsAffineTwoTransitive G Ω) : IsPrimePow (Nat.card Ω) := by
  obtain ⟨p, d, _, hp, hd, hcard, _⟩ := hAff
  exact (isPrimePow_nat_iff (Nat.card Ω)).mpr ⟨p, d, hp, hd, hcard.symm⟩

/-- An action $(G, \Omega)$ whose degree `Nat.card Ω` is divisible by two distinct primes
cannot be affine $2$-transitive. -/
theorem not_isAffineTwoTransitive_of_two_distinct_prime_dvd {G Ω : Type*} [Group G]
    [MulAction G Ω] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp_dvd : p ∣ Nat.card Ω) (hq_dvd : q ∣ Nat.card Ω) :
    ¬ MulAction.IsAffineTwoTransitive G Ω := by
  rintro ⟨r, d, _, hr, _, hcard, _⟩
  rw [hcard] at hp_dvd hq_dvd
  have hpr : p = r :=
    (hr.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp_dvd)).resolve_left hp.ne_one
  have hqr : q = r :=
    (hr.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hq_dvd)).resolve_left hq.ne_one
  exact hpq (hpr.trans hqr.symm)

/-- By Cameron–Praeger, a finite faithful $2$-transitive permutation group whose degree is
divisible by two distinct primes is almost simple $2$-transitive. -/
theorem isAlmostSimpleTwoTransitive_of_two_pretransitive_of_two_distinct_prime_dvd
    {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω]
    [Nonempty Ω] (h2 : MulAction.IsMultiplyPretransitive G Ω 2) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hp_dvd : p ∣ Nat.card Ω) (hq_dvd : q ∣ Nat.card Ω) :
    MulAction.IsAlmostSimpleTwoTransitive G Ω := by
  have hpos : 0 < Nat.card Ω := Nat.card_pos
  have hcard : 2 ≤ Nat.card Ω := le_trans hp.two_le (Nat.le_of_dvd hpos hp_dvd)
  rcases MulAction.cameronPraeger_doublyTransitive hcard h2 with hAff | hAS
  · exact absurd hAff
      (not_isAffineTwoTransitive_of_two_distinct_prime_dvd hp hq hpq hp_dvd hq_dvd)
  · exact hAS

/-- Any finite faithful $2$-transitive permutation group whose degree is divisible by two distinct
primes is almost simple. -/
theorem isAlmostSimple_of_two_pretransitive_of_two_distinct_prime_dvd
    {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω]
    [Nonempty Ω] (h2 : MulAction.IsMultiplyPretransitive G Ω 2) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hp_dvd : p ∣ Nat.card Ω) (hq_dvd : q ∣ Nat.card Ω) :
    Group.IsAlmostSimple G :=
  (isAlmostSimpleTwoTransitive_of_two_pretransitive_of_two_distinct_prime_dvd h2 hp hq hpq hp_dvd
    hq_dvd).2.2.2.1

/-! ### 2. Fixed-point-ratio bridge for `cyclicShuffleGroup` -/

/-- If `cyclicShuffleGroup k n` acts $2$-transitively on `Fin (k * n)` ($k \ge 2$, $n \ge 1$,
$t = \mathrm{residualPart}(k, n) > 1$) and $p \mid t$ is a prime satisfying
$1 / \sqrt{p + 1} < (k - 2) / k$, then $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le H_{k, n}$. -/
theorem alternatingGroup_le_cyclicShuffleGroup_of_prime_dvd {k n p : ℕ} (hk : 2 ≤ k)
    (hn : 1 ≤ n) (ht : 1 < residualPart k n) (hp : p.Prime) (hdvd : p ∣ residualPart k n)
    (h2 : MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2)
    (hfpr : 1 / Real.sqrt ((p : ℝ) + 1) < ((k : ℝ) - 2) / (k : ℝ)) :
    alternatingGroup (Fin (k * n)) ≤ cyclicShuffleGroup k n := by
  let x : cyclicShuffleGroup k n := controlledCommutatorSub k n ^ (residualPart k n / p)
  have hx : orderOf x = p := orderOf_controlledCommutatorSub_pow_div hk hn ht hp hdvd
  have hfpr_x :
      MulAction.fixedPointRatio (cyclicShuffleGroup k n) (Fin (k * n)) x =
        ((k : ℝ) - 2) / (k : ℝ) :=
    fixedPointRatio_controlledCommutator_pow_div hk hn ht hp hdvd
  have hlt :
      1 / Real.sqrt ((p : ℝ) + 1) <
        MulAction.fixedPointRatio (cyclicShuffleGroup k n) (Fin (k * n)) x := by
    rwa [hfpr_x]
  exact alternatingGroup_le_of_le_range_toPermHom
    (MulAction.alternatingGroup_le_range_of_twoPretransitive_of_primeOrder_gt_invSqrt h2 hp hx hlt)

/-! ### 3. Proposition 7.6: five or more piles -/

/-- **Proposition 7.6**:
If $k \ge 5$, $n \ge 1$, $t = \mathrm{residualPart}(k, n) > 1$, and $H_{k, n}$ acts
$2$-transitively on `Fin (k * n)`, then
$\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le H_{k, n}$. -/
theorem alternatingGroup_le_of_five_le {k n : ℕ} (hk : 5 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n)
    (h2 : MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2) :
    alternatingGroup (Fin (k * n)) ≤ cyclicShuffleGroup k n := by
  let p : ℕ := (residualPart k n).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ residualPart k n := Nat.minFac_dvd (residualPart k n)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt : (5 / 3 : ℝ) < Real.sqrt ((p : ℝ) + 1) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hinv : 1 / Real.sqrt ((p : ℝ) + 1) < (3 / 5 : ℝ) := by
    rw [one_div]
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 5 / 3) hsqrt
    norm_num at h
    exact h
  have hk_bound : (3 / 5 : ℝ) ≤ ((k : ℝ) - 2) / (k : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  exact alternatingGroup_le_cyclicShuffleGroup_of_prime_dvd (by omega) hn ht hp hdvd h2
    (lt_of_lt_of_le hinv hk_bound)

/-- Unconditional Proposition 7.6:
for every $k \ge 5$ and every $n \ge 1$ not a power of $k$,
$\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le H_{k, n}$. -/
theorem alternatingGroup_le_of_five_le_of_not_pow {k n : ℕ} (hk : 5 ≤ k) (hn : 1 ≤ n)
    (hnpow : ∀ f : ℕ, n ≠ k ^ f) :
    alternatingGroup (Fin (k * n)) ≤ cyclicShuffleGroup k n :=
  alternatingGroup_le_of_five_le hk hn ((one_lt_residualPart_iff (by omega) hn).mpr hnpow)
    (cyclicShuffleGroup_two_pretransitive (by omega) hn hnpow)

/-- Complete alternating/symmetric classification for $k \ge 5$ whenever $n \ge 1$ is not a power
of $k$. -/
theorem cyclicShuffleGroup_dichotomy_of_five_le {k n : ℕ} (hk : 5 ≤ k) (hn : 1 ≤ n)
    (hnpow : ∀ f : ℕ, n ≠ k ^ f) :
    (Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2) ∧
        cyclicShuffleGroup k n = alternatingGroup (Fin (k * n))) ∨
      (¬ (Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2)) ∧
        cyclicShuffleGroup k n = ⊤) :=
  cyclicShuffleGroup_dichotomy_of_alternatingGroup_le
    (alternatingGroup_le_of_five_le_of_not_pow hk hn hnpow)

/-! ### 4. Proposition 7.7: four piles -/

/-- For $1 \le n$, $\mathrm{residualPart}(4, n) = 2$ if and only if $n = 2 \cdot 4^s$ for some
$s \in \mathbb{N}$. -/
theorem residualPart_four_eq_two_iff {n : ℕ} (hn : 1 ≤ n) :
    residualPart 4 n = 2 ↔ ∃ s : ℕ, n = 2 * 4 ^ s := by
  refine ⟨fun ht ↦ ⟨residualExp 4 n, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · simpa [ht, Nat.mul_comm] using (pow_residualExp_mul_residualPart 4 n).symm
  · exact (residualExp_eq_and_residualPart_eq_of_eq_pow_mul hn
      (by rw [hs, Nat.mul_comm]) (by decide)).2

/-- **Proposition 7.7(i)**:
if $1 \le n$ and $\mathrm{residualPart}(4, n) = 2$, then $n = 2 \cdot 4^s$ and $H_{4, 2 \cdot 4^s}$
is permutationally equivalent to $\mathrm{AGL}(2 s + 3, 2)$. -/
theorem isPermActionEquiv_cyclicShuffleGroup_four_of_residualPart_eq_two {n : ℕ} (hn : 1 ≤ n)
    (ht : residualPart 4 n = 2) :
    ∃ s : ℕ, n = 2 * 4 ^ s ∧
      MulAction.IsPermActionEquiv (cyclicShuffleGroup 4 (2 * 4 ^ s)) (Fin (4 * (2 * 4 ^ s)))
        (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * s + 3) → ZMod 2))
        (Fin (2 * s + 3) → ZMod 2) := by
  obtain ⟨s, rfl⟩ := (residualPart_four_eq_two_iff hn).mp ht
  exact ⟨s, rfl, isPermActionEquiv_cyclicShuffleGroup_four_affine s⟩

/-- Permutation-equivalence form of Proposition 7.7(i):
if $1 \le n$ and $\mathrm{residualPart}(4, n) = 2$, then $(H_{4, n}, \mathrm{Fin}(4 n))$ is
permutationally equivalent to $\mathrm{AGL}(2 s + 3, 2)$ where $s = \mathrm{residualExp}(4, n)$. -/
theorem isPermActionEquiv_cyclicShuffleGroup_four_affine_of_residualPart_eq_two {n : ℕ}
    (hn : 1 ≤ n) (ht : residualPart 4 n = 2) :
    MulAction.IsPermActionEquiv (cyclicShuffleGroup 4 n) (Fin (4 * n))
      (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * residualExp 4 n + 3) → ZMod 2))
      (Fin (2 * residualExp 4 n + 3) → ZMod 2) := by
  let s : ℕ := residualExp 4 n
  have hn_eq : n = 2 * 4 ^ s := by
    simpa [s, ht, Nat.mul_comm] using (pow_residualExp_mul_residualPart 4 n).symm
  change MulAction.IsPermActionEquiv (cyclicShuffleGroup 4 n) (Fin (4 * n))
    (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * s + 3) → ZMod 2))
    (Fin (2 * s + 3) → ZMod 2)
  clear_value s
  subst hn_eq
  exact isPermActionEquiv_cyclicShuffleGroup_four_affine s

private lemma three_dvd_of_one_lt_ne_two_not_four_dvd_no_prime_ge_five {t : ℕ} (ht1 : 1 < t)
    (ht2 : t ≠ 2) (hndvd4 : ¬ 4 ∣ t) (hno5 : ¬ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ t) :
    3 ∣ t := by
  let q : ℕ := if 2 ∣ t then t / 2 else t
  have hq_gt : 1 < q := by
    dsimp [q]
    split_ifs with h2
    · have : t ≥ 3 := by omega
      omega
    · exact ht1
  have hq_ndvd2 : ¬ 2 ∣ q := by
    dsimp [q]
    split_ifs with h2
    · rintro ⟨m, hm⟩
      exact hndvd4 ⟨m, by omega⟩
    · exact h2
  have hq_dvd : q ∣ t := by
    dsimp [q]
    split_ifs with h2
    · exact Nat.div_dvd_of_dvd h2
    · exact dvd_rfl
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hpt : p ∣ t := hpq.trans hq_dvd
  have hp_lt5 : p < 5 := by
    by_contra h5
    exact hno5 ⟨p, hp, Nat.not_lt.mp h5, hpt⟩
  have hp2 : 2 ≤ p := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
  · exact False.elim (hq_ndvd2 hpq)
  · exact hpt
  · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)

/-- **Proposition 7.7(ii)**:
If $1 \le n$, $t = \mathrm{residualPart}(4, n) > 1$, $t \ne 2$, and $H_{4, n}$ acts
$2$-transitively on `Fin (4 * n)`, then $\mathrm{Alt}(\mathrm{Fin}(4 n)) \le H_{4, n}$. -/
theorem alternatingGroup_le_four_piles {n : ℕ} (hn : 1 ≤ n) (ht1 : 1 < residualPart 4 n)
    (ht2 : residualPart 4 n ≠ 2)
    (h2 : MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 4 n) (Fin (4 * n)) 2) :
    alternatingGroup (Fin (4 * n)) ≤ cyclicShuffleGroup 4 n := by
  by_cases h5 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ residualPart 4 n
  · obtain ⟨p, hp, hp5, hdvd⟩ := h5
    have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hsqrt : (2 : ℝ) < Real.sqrt ((p : ℝ) + 1) :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    have hinv : 1 / Real.sqrt ((p : ℝ) + 1) < ((4 : ℝ) - 2) / (4 : ℝ) := by
      rw [one_div]
      have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hsqrt
      norm_num at h ⊢
      exact h
    exact alternatingGroup_le_cyclicShuffleGroup_of_prime_dvd (by decide) hn ht1 hp hdvd h2 hinv
  · have hndvd4 : ¬ 4 ∣ residualPart 4 n := not_dvd_residualPart (by decide) hn
    have h3_dvd : 3 ∣ residualPart 4 n :=
      three_dvd_of_one_lt_ne_two_not_four_dvd_no_prime_ge_five ht1 ht2 hndvd4 h5
    have hdvd_n : residualPart 4 n ∣ n :=
      ⟨4 ^ residualExp 4 n, by rw [Nat.mul_comm, pow_residualExp_mul_residualPart]⟩
    have h3_card : 3 ∣ Nat.card (Fin (4 * n)) := by
      rw [Nat.card_fin]
      exact (h3_dvd.trans hdvd_n).trans ⟨4, by ring⟩
    have h2_card : 2 ∣ Nat.card (Fin (4 * n)) := by
      rw [Nat.card_fin]
      exact ⟨2 * n, by ring⟩
    have : Nonempty (Fin (4 * n)) := nonempty_deck (by decide) hn
    have has : Group.IsAlmostSimple (cyclicShuffleGroup 4 n) :=
      isAlmostSimple_of_two_pretransitive_of_two_distinct_prime_dvd h2 Nat.prime_two
        Nat.prime_three (by decide) h2_card h3_card
    let x : cyclicShuffleGroup 4 n := controlledCommutatorSub 4 n ^ (residualPart 4 n / 3)
    have hx : orderOf x = 3 :=
      orderOf_controlledCommutatorSub_pow_div (by decide) hn ht1 Nat.prime_three h3_dvd
    have hfpr :
        MulAction.fixedPointRatio (cyclicShuffleGroup 4 n) (Fin (4 * n)) x =
          ((4 : ℝ) - 2) / (4 : ℝ) :=
      fixedPointRatio_controlledCommutator_pow_div (by decide) hn ht1 Nat.prime_three h3_dvd
    have hfpr_gt :
        (1 / 3 : ℝ) < MulAction.fixedPointRatio (cyclicShuffleGroup 4 n) (Fin (4 * n)) x := by
      rw [hfpr]
      norm_num
    rcases MulAction.orderThree_almostSimple_twoPretransitive_of_oneThird_lt_fpr has h2 hx hfpr_gt
      with hAlt | ⟨_, _, hfpr_exc⟩
    · exact alternatingGroup_le_of_le_range_toPermHom hAlt
    · rw [hfpr] at hfpr_exc
      norm_num at hfpr_exc

/-- Unconditional Proposition 7.7(ii):
for every $n \ge 1$ not of the form $4^f$ or $2 \cdot 4^j$,
$\mathrm{Alt}(\mathrm{Fin}(4 n)) \le H_{4, n}$. -/
theorem alternatingGroup_le_four_piles_of_not_pow {n : ℕ} (hn : 1 ≤ n)
    (hnpow : ∀ f : ℕ, n ≠ 4 ^ f) (hnaff : ∀ j : ℕ, n ≠ 2 * 4 ^ j) :
    alternatingGroup (Fin (4 * n)) ≤ cyclicShuffleGroup 4 n := by
  have ht1 : 1 < residualPart 4 n := (one_lt_residualPart_iff (by decide) hn).mpr hnpow
  have ht2 : residualPart 4 n ≠ 2 := fun h2 ↦ by
    obtain ⟨s, hs⟩ := (residualPart_four_eq_two_iff hn).mp h2
    exact hnaff s hs
  exact alternatingGroup_le_four_piles hn ht1 ht2
    (cyclicShuffleGroup_two_pretransitive (by decide) hn hnpow)

/-- Complete alternating/symmetric dichotomy for $k = 4$ whenever $n \ge 1$ is neither $4^f$ nor
$2 \cdot 4^j$: $H_{4, n} = \mathrm{Alt}(\mathrm{Fin}(4 n))$ when $n$ is even and $H_{4, n} = \top$
when $n$ is odd. -/
theorem cyclicShuffleGroup_four_piles_dichotomy {n : ℕ} (hn : 1 ≤ n)
    (hnpow : ∀ f : ℕ, n ≠ 4 ^ f) (hnaff : ∀ j : ℕ, n ≠ 2 * 4 ^ j) :
    (Even n ∧ cyclicShuffleGroup 4 n = alternatingGroup (Fin (4 * n))) ∨
      (Odd n ∧ cyclicShuffleGroup 4 n = ⊤) := by
  have hAlt := alternatingGroup_le_four_piles_of_not_pow hn hnpow hnaff
  rcases Nat.even_or_odd n with heven | hodd
  · refine Or.inl ⟨heven, (cyclicShuffleGroup_eq_alternatingGroup_iff hAlt).mpr ⟨?_, ?_⟩⟩
    · exact heven.mul_right (4 - 1)
    · have hchoose : (4 : ℕ).choose 2 = 6 := by decide
      rw [hchoose]
      exact ⟨3 * n.choose 2, by ring⟩
  · refine Or.inr ⟨hodd, ?_⟩
    rcases cyclicShuffleGroup_dichotomy_of_alternatingGroup_le hAlt with ⟨hprod, _, _⟩ |
      ⟨_, htop⟩
    · exfalso
      have h3 : Odd (4 - 1) := by decide
      exact (Nat.not_even_iff_odd.mpr (hodd.mul h3)) hprod
    · exact htop

/-! ### 5. Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for Proposition 7.6 (`k = 5, n = 2`):
`alternatingGroup (Fin (5 * 2)) ≤ cyclicShuffleGroup 5 2`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_five_two :
    alternatingGroup (Fin (5 * 2)) ≤ cyclicShuffleGroup 5 2 := by
  refine alternatingGroup_le_of_five_le_of_not_pow (by decide) (by decide) fun f h ↦ ?_
  match f with
  | 0 => norm_num at h
  | f + 1 =>
    have h5 : 5 ^ 1 ≤ 5 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Non-vacuity witness combining Proposition 7.6 and Proposition 2.3 (`k = 5, n = 2`):
`cyclicShuffleGroup 5 2 = alternatingGroup (Fin (5 * 2))`. -/
theorem cyclicShuffleGroup_five_two_eq_alternatingGroup :
    cyclicShuffleGroup 5 2 = alternatingGroup (Fin (5 * 2)) :=
  (cyclicShuffleGroup_eq_alternatingGroup_iff
    alternatingGroup_le_cyclicShuffleGroup_five_two).mpr (by decide)

/-- Non-vacuity witness for Proposition 7.7(ii) (`k = 4, n = 3`, order-$3$ almost simple
branch): `alternatingGroup (Fin (4 * 3)) ≤ cyclicShuffleGroup 4 3`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_four_three :
    alternatingGroup (Fin (4 * 3)) ≤ cyclicShuffleGroup 4 3 := by
  refine alternatingGroup_le_four_piles_of_not_pow (by decide) (fun f h ↦ ?_) (fun j h ↦ ?_)
  · match f with
    | 0 => norm_num at h
    | f + 1 =>
      have h4 : 4 ^ 1 ≤ 4 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · match j with
    | 0 => norm_num at h
    | j + 1 =>
      have h4 : 4 ^ 1 ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- Non-vacuity witness combining Proposition 7.7(ii) and Proposition 2.3 (`k = 4, n = 3`):
`cyclicShuffleGroup 4 3 = ⊤`. -/
theorem cyclicShuffleGroup_four_three_eq_top :
    cyclicShuffleGroup 4 3 = ⊤ := by
  rcases cyclicShuffleGroup_four_piles_dichotomy (n := 3) (by decide)
      (fun f h ↦ by
        match f with
        | 0 => norm_num at h
        | f + 1 =>
          have h4 : 4 ^ 1 ≤ 4 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      (fun j h ↦ by
        match j with
        | 0 => norm_num at h
        | j + 1 =>
          have h4 : 4 ^ 1 ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega) with ⟨heven, _⟩ | ⟨_, htop⟩
  · exact False.elim ((by decide : ¬ Even (3 : ℕ)) heven)
  · exact htop

/-- Non-vacuity witness for Proposition 7.7(ii) (`k = 4, n = 5`, prime $p \ge 5$ branch):
`alternatingGroup (Fin (4 * 5)) ≤ cyclicShuffleGroup 4 5`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_four_five :
    alternatingGroup (Fin (4 * 5)) ≤ cyclicShuffleGroup 4 5 := by
  refine alternatingGroup_le_four_piles_of_not_pow (by decide) (fun f h ↦ ?_) (fun j h ↦ ?_)
  · match f with
    | 0 => norm_num at h
    | 1 => norm_num at h
    | f + 2 =>
      have h16 : 4 ^ 2 ≤ 4 ^ (f + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · match j with
    | 0 => norm_num at h
    | j + 1 =>
      have h4 : 4 ^ 1 ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- Non-vacuity witness for Proposition 7.7(i) (`k = 4, n = 2`, $t = 2$ affine branch):
`residualPart 4 2 = 2` and `(H_{4, 2}, Fin (4 * 2))` is permutationally equivalent to
`AGL(3, 2)`. -/
theorem isPermActionEquiv_cyclicShuffleGroup_four_two_affine :
    residualPart 4 2 = 2 ∧
      MulAction.IsPermActionEquiv (cyclicShuffleGroup 4 2) (Fin (4 * 2))
        (AffineGeneralLinearGroup (ZMod 2) (Fin 3 → ZMod 2)) (Fin 3 → ZMod 2) := by
  have ht : residualPart 4 2 = 2 :=
    (residualPart_four_eq_two_iff (by decide)).mpr ⟨0, by norm_num⟩
  exact ⟨ht, isPermActionEquiv_cyclicShuffleGroup_four_affine 0⟩

end Papers.arxiv_2608_12526
