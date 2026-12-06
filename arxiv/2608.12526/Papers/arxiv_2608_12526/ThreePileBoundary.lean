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

public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.AlmostSimpleActions
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Projective
public import Papers.arxiv_2608_12526.Defs
public import Papers.arxiv_2608_12526.ResidualCommutator
public import Papers.arxiv_2608_12526.Antipodal
public import Papers.arxiv_2608_12526.ThreePileLarge
public import TauCeti.GroupTheory.Perm.Jordan

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Pile Alternating Containment: Finite Boundary Cases and Complete Theorem

This module completes Section 8 (`\label{prop:finite-three-pile-reduction}`, and
`\label{cor:alternating-three-piles}`) of Benjamin Marsh, *Cyclic Shuffle Groups: Universal
Two-Transitivity and Complete Classification* (`arXiv:2608.12526`):

1. **Proposition 8.5**:
   - `three_piles_power_two_finite_reduction` and `three_piles_power_two_finite_reduction_of_eq`:
     for $k = 3$ and $1 \le n \le 92$ with $n = 3^s \cdot 2^j$ ($j \ge 1$), if
     $\mathrm{Alt}(\mathrm{Fin}(3 n)) \not\le H_{3, n}$, testing each almost simple family in
     `MulAction.IsAlmostSimpleTwoTransitiveAction` against the degree list
     $3 n \in \{6, 12, 18, 24, 36, 48, 54, 72, 96, 108, 144, 162, 192, 216\}$, parity of
     projective dimension/field, the projective-line involution fixed-point dichotomy, and
     $\mathrm{Sp}_{2m}(2)$ degrees restricts $n$ to $\{2, 4, 8, 12\}$.
2. **Lemma 8.6**:
   - `isCycle_pow_factorial_sub_of_orbit`: if a permutation $w \in \mathrm{Sym}(\mathrm{Fin}\,N)$
     has a single orbit $S$ of prime length $p$ with $N / 2 < p < N$, then
     $w^{(N - p)!}$ is a $p$-cycle (`IsCycle` with support cardinality $p$).
3. **Proposition 8.7**:
   - `boundaryWord` ($w_{n, a} = \rho \sigma^a$) and `alternatingGroup_le_three_piles_boundary`:
     for $n \in \{2, 4, 8, 12\}$, $H_{3, n}$ contains $\mathrm{Alt}(\mathrm{Fin}(3 n))$ via
     Jordan's theorem (`TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`), proved
     strictly under standard Lean axioms using $w_{2, 1}^3 = (1\ 5)$ for $n = 2$ and explicit
     isolated cycles of prime lengths $7, 17, 23$ for $w_{4, 2}, w_{8, 1}, w_{12, 3}$.
4. **Corollary 8.8**:
   - `alternatingGroup_le_three_piles`: for every $n \ge 1$ not a power of $3$,
     $\mathrm{Alt}(\mathrm{Fin}(3 n)) \le H_{3, n}$, together with concrete boundary witnesses at
     $n \in \{2, 4, 8, 12\}$.

## Main declarations

- `Papers.arxiv_2608_12526.three_piles_power_two_finite_reduction`,
  `Papers.arxiv_2608_12526.three_piles_power_two_finite_reduction_of_eq`
- `Papers.arxiv_2608_12526.isCycle_pow_factorial_sub_of_orbit`
- `Papers.arxiv_2608_12526.boundaryWord`,
  `Papers.arxiv_2608_12526.boundaryWord_mem_cyclicShuffleGroup`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_three_piles_boundary`
- `Papers.arxiv_2608_12526.alternatingGroup_le_three_piles`
- `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_three_two`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_three_four`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_three_eight`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_three_twelve`

## Source correspondence

- `main.tex` (`arXiv:2608.12526`), Section 8 (`L976–1151`):
  - Proposition 8.5 (`\label{prop:finite-three-pile-reduction}`, `L978–1071`):
    `three_piles_power_two_finite_reduction`, `three_piles_power_two_finite_reduction_of_eq`.
  - Lemma 8.6 (`\label{lem:cycle-isolation-boundary}`, `L1073–1089`):
    `isCycle_pow_factorial_sub_of_orbit`.
  - Proposition 8.7 (`\label{prop:explicit-power-two-boundary}`, `L1091–1138`):
    `boundaryWord`, `alternatingGroup_le_three_piles_boundary`.
  - Corollary 8.8 (`\label{cor:alternating-three-piles}`, `L1140–1151`):
    `alternatingGroup_le_three_piles`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

open PaperLib

/-! ### 1. Private helpers for the finite boundary list and `3`-pile classification -/

private lemma range_toPermHom_eq_self {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    (MulAction.toPermHom H α).range = H := by
  ext σ
  exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ h.2, fun hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩

private lemma not_affine_of_two_primes_dvd {G Ω : Type*} [Group G] [MulAction G Ω]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp_dvd : p ∣ Nat.card Ω) (hq_dvd : q ∣ Nat.card Ω) :
    ¬ MulAction.IsAffineTwoTransitive G Ω := by
  rintro ⟨r, d, _, hr, _, hcard, _⟩
  rw [hcard] at hp_dvd hq_dvd
  have hpr : p = r :=
    (hr.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp_dvd)).resolve_left hp.ne_one
  have hqr : q = r :=
    (hr.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hq_dvd)).resolve_left hq.ne_one
  exact hpq (hpr.trans hqr.symm)

private lemma mem_finite_three_pile_list {n s j : ℕ} (hn92 : n ≤ 92) (hj : 1 ≤ j)
    (hn : n = 3 ^ s * 2 ^ j) :
    n ∈ ({2, 4, 6, 8, 12, 16, 18, 24, 32, 36, 48, 54, 64, 72} : Finset ℕ) := by
  have hs_le : s ≤ 3 := by
    by_contra hlt
    have hs4 : 4 ≤ s := by omega
    have hpow3 : 3 ^ 4 ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hs4
    have hpow2 : 2 ≤ 2 ^ j := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj
    nlinarith
  have hj_le : j ≤ 6 := by
    by_contra hlt
    have hj7 : 7 ≤ j := by omega
    have hpow2 : 2 ^ 7 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj7
    have hpow3 : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
    nlinarith
  interval_cases s <;> interval_cases j <;> norm_num at hn <;> simp [hn] at hn92 ⊢

private lemma mul_three_mem_deg_list {n s j : ℕ} (hn92 : n ≤ 92) (hj : 1 ≤ j)
    (hn : n = 3 ^ s * 2 ^ j) :
    3 * n ∈ ({6, 12, 18, 24, 36, 48, 54, 72, 96, 108, 144, 162, 192, 216} : Finset ℕ) := by
  have hmem := mem_finite_three_pile_list hn92 hj hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> omega

private lemma odd_sum_range_pow_of_odd_pow {q d : ℕ} (hq : q % 2 = 1) (hd : Odd d) :
    (∑ i ∈ Finset.range d, q ^ i) % 2 = 1 := by
  have hpow : ∀ k : ℕ, q ^ k % 2 = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hq]
  have hmod : ∀ m : ℕ, (∑ i ∈ Finset.range m, q ^ i) % 2 = m % 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow m]
      omega
  rw [hmod d]
  exact Nat.odd_iff.mp hd

private lemma fixedBy_card_mul_three_eq_card {G Ω : Type*} [Group G] [MulAction G Ω]
    {x : G} (hpos : 0 < Nat.card Ω) (hfpr : MulAction.fixedPointRatio G Ω x = 1 / 3) :
    3 * Nat.card (MulAction.fixedBy Ω x) = Nat.card Ω := by
  rw [MulAction.fixedPointRatio_def] at hfpr
  have hΩR : (Nat.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [div_eq_div_iff hΩR (by norm_num : (3 : ℝ) ≠ 0)] at hfpr
  exact_mod_cast (by linarith : (3 : ℝ) * Nat.card (MulAction.fixedBy Ω x) = Nat.card Ω)

/-! ### 2. Proposition 8.5: finite power-of-two boundary reduction for `k = 3` -/

/-- **Proposition 8.5**:
if $1 \le n \le 92$, $\mathrm{residualPart}(3, n) = 2^j$ with $j \ge 1$, and
$\mathrm{Alt}(\mathrm{Fin}(3 n)) \not\le H_{3, n}$, then $n \in \{2, 4, 8, 12\}$. -/
theorem three_piles_power_two_finite_reduction {n : ℕ} (hn1 : 1 ≤ n) (hn92 : n ≤ 92)
    {j : ℕ} (hj : 1 ≤ j) (ht : residualPart 3 n = 2 ^ j)
    (hnalt : ¬ alternatingGroup (Fin (3 * n)) ≤ cyclicShuffleGroup 3 n) :
    n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 12 := by
  have hmul_n : 3 ^ residualExp 3 n * 2 ^ j = n := by
    rw [← ht]
    exact pow_residualExp_mul_residualPart 3 n
  have hdeg_mem := mul_three_mem_deg_list hn92 hj hmul_n.symm
  have hdeg_le : 3 * n ≤ 216 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg_mem
    rcases hdeg_mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  have ht1 : 1 < residualPart 3 n := by
    have h2j : 2 ≤ 2 ^ j := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj
    omega
  have hnpow : ∀ f : ℕ, n ≠ 3 ^ f := (one_lt_residualPart_iff (by decide) hn1).mp ht1
  have h2 : MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 3 n) (Fin (3 * n)) 2 :=
    cyclicShuffleGroup_two_pretransitive (by decide) hn1 hnpow
  have h2_dvd_t : 2 ∣ residualPart 3 n := by
    rw [ht]
    exact dvd_pow_self 2 (by omega)
  have h2_dvd_n : 2 ∣ n := by
    rw [← hmul_n]
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  have h2_dvd_card : 2 ∣ Nat.card (Fin (3 * n)) := by
    rw [Nat.card_fin]
    exact h2_dvd_n.trans (dvd_mul_left n 3)
  have h3_dvd_card : 3 ∣ Nat.card (Fin (3 * n)) := by
    rw [Nat.card_fin]
    exact dvd_mul_right 3 n
  have hnotAff : ¬ MulAction.IsAffineTwoTransitive (cyclicShuffleGroup 3 n) (Fin (3 * n)) :=
    not_affine_of_two_primes_dvd Nat.prime_three Nat.prime_two (by decide) h3_dvd_card
      h2_dvd_card
  have hcard2 : 2 ≤ Nat.card (Fin (3 * n)) := by
    rw [Nat.card_fin]
    omega
  have hAS : MulAction.IsAlmostSimpleTwoTransitiveAction (cyclicShuffleGroup 3 n) (Fin (3 * n)) :=
    (MulAction.cameronPraeger_doublyTransitiveAction hcard2 h2).resolve_left hnotAff
  let h : cyclicShuffleGroup 3 n := controlledCommutatorSub 3 n ^ (residualPart 3 n / 2)
  have hord : orderOf h = 2 :=
    orderOf_controlledCommutatorSub_pow_div (by decide) hn1 ht1 Nat.prime_two h2_dvd_t
  have hfpr :
      MulAction.fixedPointRatio (cyclicShuffleGroup 3 n) (Fin (3 * n)) h = 1 / 3 := by
    rw [fixedPointRatio_controlledCommutator_pow_div (by decide) hn1 ht1 Nat.prime_two h2_dvd_t]
    norm_num
  have hfix3 : 3 * Nat.card (MulAction.fixedBy (Fin (3 * n)) h) = 3 * n := by
    have hpos : 0 < Nat.card (Fin (3 * n)) := by rw [Nat.card_fin]; omega
    simpa only [Nat.card_fin] using fixedBy_card_mul_three_eq_card hpos hfpr
  rw [MulAction.isAlmostSimpleTwoTransitiveAction_iff] at hAS
  rcases hAS.2.2.2.2 with ⟨_, halt⟩ | ⟨h15, _⟩ | ⟨d, q, hd, hdq, K, _, hIso⟩ | ⟨h11, _⟩ |
    ⟨h28, _, _⟩ | ⟨m, ε, hm, hIso⟩ | ⟨q, hq3, hΩq, _⟩ | ⟨m, hm, hΩm, _⟩ |
    ⟨m, hm, hΩm, _⟩ | ⟨s, hs, _⟩
  · exact False.elim (hnalt ((halt).trans (range_toPermHom_eq_self _).le))
  · rw [Nat.card_fin] at h15
    omega
  · have : Fact q.p.Prime := ⟨q.prime_p⟩
    have hcardF : Nat.card (GaloisField q.p q.exponent) = q.card := by
      rw [GaloisField.card q.p q.exponent q.exponent_pos.ne', TauCeti.PrimePower.card_def]
    have hq2 : 2 ≤ q.card := hcardF ▸ Finite.one_lt_card
    have hdegP :
        3 * n = Nat.card (Projectivization (GaloisField q.p q.exponent)
          (Fin d → GaloisField q.p q.exponent)) := by
      simpa only [Nat.card_fin] using hIso.natCard_carrier_eq
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have h4q : 4 ≤ q.card := hdq rfl
      rw [Projectivization.natCard_fin_two, hcardF] at hdegP
      obtain ⟨φ, e, heq⟩ := hIso
      have hfix_card :
          Nat.card (MulAction.fixedBy (Fin (3 * n)) h) =
            Nat.card (MulAction.fixedBy (Projectivization (GaloisField q.p q.exponent)
              (Fin 2 → GaloisField q.p q.exponent)) (φ h).1) :=
        Nat.card_congr
          { toFun := fun ⟨ω, hω⟩ ↦ ⟨e ω, by
              rw [MulAction.mem_fixedBy] at hω ⊢
              exact (heq h ω).symm.trans (congrArg e hω)⟩
            invFun := fun ⟨δ, hδ⟩ ↦ ⟨e.symm δ, by
              rw [MulAction.mem_fixedBy] at hδ ⊢
              apply e.injective
              rw [heq, e.apply_symm_apply]
              exact hδ⟩
            left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (e.symm_apply_apply ω)
            right_inv := fun ⟨δ, _⟩ ↦ Subtype.ext (e.apply_symm_apply δ) }
      have hord_coe : orderOf (φ h).1 = 2 := by
        rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq φ h, hord]
      rcases Matrix.ProjectiveGammaLinearGroup.projective_finTwo_involution_fixedBy_dichotomy
          (K := GaloisField q.p q.exponent) hord_coe with hle2 | ⟨q₀, hq₀_sq, hfix_eq⟩
      · rw [← hfix_card] at hle2
        have h3n_le6 : 3 * n ≤ 6 := by omega
        have hn_le2 : n ≤ 2 := by omega
        obtain ⟨k, hk⟩ := h2_dvd_n
        have hn2 : n = 2 := by omega
        exact Or.inl hn2
      · rw [hcardF] at hq₀_sq
        rw [← hfix_card] at hfix_eq
        have hquad : 3 * (q₀ + 1) = q₀ ^ 2 + 1 := by omega
        by_cases hq₀3 : q₀ ≤ 3
        · interval_cases q₀ <;> norm_num at hquad
        · exfalso
          nlinarith
    · exfalso
      have hodd_q : q.card % 2 = 1 := by
        by_contra hnot
        have hq_even : 2 ∣ q.card := Nat.dvd_of_mod_eq_zero (by omega)
        have hmul := Projectivization.natCard_fin_mul_sub_one (GaloisField q.p q.exponent) d
        rw [hcardF, ← hdegP] at hmul
        have hdvd_lhs : 2 ∣ (3 * n) * (q.card - 1) := by
          rw [Nat.card_fin] at h2_dvd_card
          exact h2_dvd_card.trans (dvd_mul_right _ _)
        rw [hmul] at hdvd_lhs
        have hdvd_pow : 2 ∣ q.card ^ d := dvd_trans hq_even (dvd_pow_self q.card (by omega))
        have hpow_ge1 : 1 ≤ q.card ^ d := Nat.one_le_pow d q.card (by omega)
        omega
      have hq3 : 3 ≤ q.card := by omega
      have hsum : 3 * n = ∑ i ∈ Finset.range d, q.card ^ i := by
        simpa only [Projectivization.natCard_fin, hcardF] using hdegP
      have hd_le5 : d ≤ 5 := by
        by_contra hlt
        have hd6 : 6 ≤ d := by omega
        have hsub : Finset.range 6 ⊆ Finset.range d := Finset.range_mono hd6
        have hmono : ∑ i ∈ Finset.range 6, 3 ^ i ≤ ∑ i ∈ Finset.range d, q.card ^ i := by
          refine (Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hq3 i).trans ?_
          exact Finset.sum_le_sum_of_subset hsub
        have h364 : ∑ i ∈ Finset.range 6, 3 ^ i = 364 := by decide
        omega
      interval_cases d
      · have hodd_sum := odd_sum_range_pow_of_odd_pow hodd_q (by decide : Odd 3)
        rw [← hsum] at hodd_sum
        rw [Nat.card_fin] at h2_dvd_card
        omega
      · have hsum4 : 3 * n = 1 + q.card + q.card ^ 2 + q.card ^ 3 := by
          rw [hsum]
          simp [Finset.sum_range_succ]
        have hq_le5 : q.card ≤ 5 := by
          by_contra hlt
          have hq6 : 6 ≤ q.card := by omega
          have hq2' : 36 ≤ q.card ^ 2 := by nlinarith
          have hq3' : 216 ≤ q.card ^ 3 := by nlinarith
          omega
        rcases (by omega : q.card = 3 ∨ q.card = 4 ∨ q.card = 5) with hq_val | hq_val | hq_val
        · rw [hq_val] at hsum4
          norm_num at hsum4
          rw [hsum4] at hdeg_mem
          norm_num at hdeg_mem
        · rw [hq_val] at hodd_q
          norm_num at hodd_q
        · rw [hq_val] at hsum4
          norm_num at hsum4
          rw [hsum4] at hdeg_mem
          norm_num at hdeg_mem
      · have hodd_sum := odd_sum_range_pow_of_odd_pow hodd_q (by decide : Odd 5)
        rw [← hsum] at hodd_sum
        rw [Nat.card_fin] at h2_dvd_card
        omega
  · rw [Nat.card_fin] at h11
    omega
  · rw [Nat.card_fin] at h28
    omega
  · have hdeg_sp :
        3 * n = 2 ^ (m - 1) * (if ε then 2 ^ m + 1 else 2 ^ m - 1) := by
      have hc := hIso.natCard_carrier_eq
      rw [Nat.card_fin, Matrix.SymplecticGroup.symplectic_quotient_natCard ε (by omega)] at hc
      exact hc
    have hm_le4 : m ≤ 4 := by
      by_contra hlt
      have hm5 : 5 ≤ m := by omega
      have hpow1 : 2 ^ 4 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow2 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm5
      cases ε <;> simp only [↓reduceIte, Bool.false_eq_true] at hdeg_sp
      · have hmul_ge : 2 ^ 4 * (2 ^ 5 - 1) ≤ 2 ^ (m - 1) * (2 ^ m - 1) :=
          Nat.mul_le_mul hpow1 (Nat.sub_le_sub_right hpow2 1)
        omega
      · have hmul_ge : 2 ^ 4 * (2 ^ 5 + 1) ≤ 2 ^ (m - 1) * (2 ^ m + 1) :=
          Nat.mul_le_mul hpow1 (by omega)
        omega
    interval_cases m <;> cases ε <;> simp only [↓reduceIte, Bool.false_eq_true] at hdeg_sp <;>
      norm_num at hdeg_sp
    · rw [hdeg_sp] at hdeg_mem
      norm_num at hdeg_mem
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · rw [hdeg_sp] at hdeg_mem
      norm_num at hdeg_mem
    · rw [hdeg_sp] at hdeg_mem
      norm_num at hdeg_mem
  · rw [Nat.card_fin] at hΩq
    have hq_le5 : q.card ≤ 5 := by
      by_contra hlt
      have hq6 : 6 ≤ q.card := by omega
      have h6_pow : 6 ^ 3 ≤ q.card ^ 3 := Nat.pow_le_pow_left hq6 3
      omega
    rcases (by omega : q.card = 3 ∨ q.card = 4 ∨ q.card = 5) with hqv | hqv | hqv
    · rw [hqv] at hΩq
      norm_num at hΩq
      omega
    · rw [hqv] at hΩq
      norm_num at hΩq
      omega
    · rw [hqv] at hΩq
      norm_num at hΩq
      rw [hΩq] at hdeg_mem
      norm_num at hdeg_mem
  · rw [Nat.card_fin] at hΩm
    have hpow_even : 2 ∣ (2 ^ (2 * m + 1)) ^ 2 := by
      have h2_pos : 1 ≤ 2 * m + 1 := by omega
      exact dvd_pow (dvd_pow_self 2 (by omega)) (by decide : 2 ≠ 0)
    rw [Nat.card_fin] at h2_dvd_card
    omega
  · rw [Nat.card_fin] at hΩm
    have h3 : 3 ≤ 2 * m + 1 := by omega
    have h27 : 27 ≤ 3 ^ (2 * m + 1) :=
      le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) h3)
    have hcube : 27 ^ 3 ≤ (3 ^ (2 * m + 1)) ^ 3 := Nat.pow_le_pow_left h27 3
    omega
  · rw [Nat.card_fin] at hs
    rcases hs with ⟨_, h11 | h12⟩ | ⟨_, h12⟩ | ⟨_, h22⟩ | ⟨_, h23⟩ | ⟨_, h24⟩ |
      ⟨_, h176⟩ | ⟨_, h276⟩
    · omega
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · omega
    · rw [h276] at hdeg_mem
      norm_num at hdeg_mem

/-- Power-decomposition variant of Proposition 8.5:
for $n = 3^s \cdot 2^j \le 92$ with $j \ge 1$, $\mathrm{Alt}(\mathrm{Fin}(3 n)) \not\le H_{3, n}$
forces $n \in \{2, 4, 8, 12\}$. -/
theorem three_piles_power_two_finite_reduction_of_eq {n s j : ℕ} (hn92 : n ≤ 92) (hj : 1 ≤ j)
    (hn : n = 3 ^ s * 2 ^ j)
    (hnalt : ¬ alternatingGroup (Fin (3 * n)) ≤ cyclicShuffleGroup 3 n) :
    n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 12 := by
  have hn1 : 1 ≤ n := by
    have h3 : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    nlinarith
  have hcop : Nat.Coprime 3 (2 ^ j) := (by decide : Nat.Coprime 3 2).pow_right j
  have hndvd3 : ¬ 3 ∣ 2 ^ j :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop
  have ht : residualPart 3 n = 2 ^ j :=
    (residualExp_eq_and_residualPart_eq_of_eq_pow_mul hn1 hn hndvd3).2
  exact three_piles_power_two_finite_reduction hn1 hn92 hj ht hnalt

/-! ### 3. Lemma 8.6: cycle isolation on a prime-length orbit `N / 2 < p < N` -/

/-- **Lemma 8.6**:
if $w \in \mathrm{Sym}(\mathrm{Fin}\,N)$ has an orbit $S$ of prime length $p$ satisfying
$N / 2 < p < N$, then $w^{(N - p)!}$ is a cycle of length $p$. -/
theorem isCycle_pow_factorial_sub_of_orbit {N p : ℕ} {w : Equiv.Perm (Fin N)}
    {S : Finset (Fin N)} (hcyc : w.IsCycleOn (S : Set (Fin N))) (hcard : S.card = p)
    (hp : p.Prime) (hlo : N / 2 < p) (hhi : p < N) :
    (w ^ Nat.factorial (N - p)).IsCycle ∧
      (w ^ Nat.factorial (N - p)).support.card = p := by
  set k : ℕ := Nat.factorial (N - p)
  have hS_nontriv : (S : Set (Fin N)).Nontrivial :=
    Finset.one_lt_card.mp (by have := hp.two_le; omega)
  have hmem : ∀ x : Fin N, w x ∈ (S : Set (Fin N)) ↔ x ∈ (S : Set (Fin N)) :=
    fun _ ↦ hcyc.apply_mem_iff
  have hfix_out : ∀ x : Fin N, x ∉ S → (w ^ k) x = x := by
    intro x hxS
    by_cases hwx : w x = x
    · exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hwx k
    · let c := w.cycleOf x
      have hc_cyc : c.IsCycle := Equiv.Perm.isCycle_cycleOf w hwx
      have hc_sub : c.support ⊆ Sᶜ := by
        intro y hy
        rw [Finset.mem_compl]
        intro hyS
        rw [Equiv.Perm.mem_support_cycleOf_iff' hwx] at hy
        obtain ⟨i, hi⟩ := hy
        have hx_mem : x ∈ (S : Set (Fin N)) := by
          have hbij := (hcyc.1.perm_zpow (-i)).mapsTo hyS
          simpa [← hi] using hbij
        exact hxS hx_mem
      have hc_le : c.support.card ≤ N - p := by
        have hc1 : c.support.card ≤ Sᶜ.card := Finset.card_le_card hc_sub
        rw [Finset.card_compl, Fintype.card_fin, hcard] at hc1
        exact hc1
      have hord_dvd : orderOf c ∣ k := by
        rw [hc_cyc.orderOf]
        exact Nat.dvd_factorial (Finset.card_pos.mpr (by
          rw [Equiv.Perm.support_cycleOf_nonempty]
          exact hwx)) hc_le
      have hck : c ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
      rw [← Equiv.Perm.cycleOf_pow_apply_self w x k]
      change (c ^ k) x = x
      rw [hck, Equiv.Perm.one_apply]
  let wS : Equiv.Perm S := w.subtypePerm hmem
  have hwS_cyc : wS.IsCycle := hcyc.isCycle_subtypePerm hS_nontriv
  have hwS_ne : ∀ x : S, wS x ≠ x := fun x hEq ↦
    hcyc.apply_ne hS_nontriv x.2 (congrArg Subtype.val hEq)
  have hwS_supp : wS.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, hwS_ne x]
  have hwS_ord : orderOf wS = p := by
    rw [hwS_cyc.orderOf, hwS_supp, Finset.card_univ, Fintype.card_coe, hcard]
  have hndvd_p : ¬ p ∣ k := by
    rw [Nat.Prime.dvd_factorial hp]
    omega
  have hcop : Nat.Coprime k (orderOf wS) := by
    rw [hwS_ord]
    exact (hp.coprime_iff_not_dvd.mpr hndvd_p).symm
  have hpow_cyc : (wS ^ k).IsCycle := hwS_cyc.pow_iff.mpr hcop
  have hpow_supp : (wS ^ k).support = wS.support :=
    hwS_cyc.support_pow_eq_iff.mpr (by rw [hwS_ord]; exact hndvd_p)
  have hwS_pow_apply : ∀ (m : ℕ) (x : Fin N) (hx : x ∈ S),
      ((wS ^ m) ⟨x, hx⟩ : Fin N) = (w ^ m) x := by
    intro m x hx
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change w (((wS ^ m) ⟨x, hx⟩ : S) : Fin N) = w ((w ^ m) x)
      rw [ih]
  have hwS_zpow_apply : ∀ (m : ℤ) (x : Fin N) (hx : x ∈ S),
      ((wS ^ m) ⟨x, hx⟩ : Fin N) = (w ^ m) x := by
    intro m x hx
    cases m with
    | ofNat m => exact hwS_pow_apply m x hx
    | negSucc m =>
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      set b : S := ((wS ^ (m + 1))⁻¹) ⟨x, hx⟩
      have hb : ((wS ^ (m + 1)) b : Fin N) = x := by
        simp [b]
      have hbw : (w ^ (m + 1)) b.1 = x := (hwS_pow_apply (m + 1) b.1 b.2).symm.trans hb
      change b.1 = ((w ^ (m + 1))⁻¹) x
      exact (w ^ (m + 1)).eq_symm_apply.mpr hbw
  have hsupp_eq : (w ^ k).support = S := by
    ext x
    by_cases hxS : x ∈ S
    · have hx_supp : ⟨x, hxS⟩ ∈ (wS ^ k).support := by
        rw [hpow_supp, hwS_supp]
        exact Finset.mem_univ _
      rw [Equiv.Perm.mem_support] at hx_supp ⊢
      have hne : (w ^ k) x ≠ x := fun hEq ↦ hx_supp <| Subtype.ext <| by
        change ((wS ^ k) ⟨x, hxS⟩ : Fin N) = x
        rw [hwS_pow_apply k x hxS, hEq]
      exact ⟨fun _ ↦ hxS, fun _ ↦ hne⟩
    · refine ⟨fun hx ↦ ?_, fun hx ↦ (hxS hx).elim⟩
      rw [Equiv.Perm.mem_support] at hx
      exact (hx (hfix_out x hxS)).elim
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by have := hp.pos; omega : 0 < S.card)
    have hx₀_supp : (w ^ k) x₀ ≠ x₀ := by
      rw [← Equiv.Perm.mem_support, hsupp_eq]
      exact hx₀
    refine ⟨x₀, hx₀_supp, fun y hy ↦ ?_⟩
    have hyS : y ∈ S := by
      rw [← hsupp_eq, Equiv.Perm.mem_support]
      exact hy
    have hx₀S_ne : (wS ^ k) ⟨x₀, hx₀⟩ ≠ ⟨x₀, hx₀⟩ := fun hEq ↦
      hx₀_supp (by rw [← hwS_pow_apply k x₀ hx₀]; exact congrArg Subtype.val hEq)
    have hyS_ne : (wS ^ k) ⟨y, hyS⟩ ≠ ⟨y, hyS⟩ := fun hEq ↦
      hy (by rw [← hwS_pow_apply k y hyS]; exact congrArg Subtype.val hEq)
    obtain ⟨i, hi⟩ := hpow_cyc.sameCycle hx₀S_ne hyS_ne
    refine ⟨i, ?_⟩
    have hi' := congrArg Subtype.val hi
    change (((wS ^ k) ^ i) ⟨x₀, hx₀⟩ : Fin N) = y at hi'
    rw [← zpow_natCast wS k, ← zpow_mul wS k i, hwS_zpow_apply ((k : ℤ) * i) x₀ hx₀,
      zpow_mul w k i, zpow_natCast w k] at hi'
    exact hi'
  · rw [hsupp_eq, hcard]

/-! ### 4. Proposition 8.7: explicit boundary cases `n ∈ {2, 4, 8, 12}` -/

/-- Explicit boundary shuffle word $w_{n, a} = \rho \sigma^a \in H_{3, n}$. -/
def boundaryWord (n a : ℕ) : Equiv.Perm (Fin (3 * n)) :=
  pileCyclePerm 3 n * shufflePerm 3 n ^ a

/-- Unfolding equality for `boundaryWord n a`. -/
theorem boundaryWord_def (n a : ℕ) :
    boundaryWord n a = pileCyclePerm 3 n * shufflePerm 3 n ^ a := by
  unfold boundaryWord; rfl

/-- `boundaryWord n a` belongs to `cyclicShuffleGroup 3 n`. -/
@[simp]
theorem boundaryWord_mem_cyclicShuffleGroup (n a : ℕ) :
    boundaryWord n a ∈ cyclicShuffleGroup 3 n := by
  rw [boundaryWord_def]
  exact mul_mem (pileCyclePerm_mem_cyclicShuffleGroup 3 n)
    (pow_mem (shufflePerm_mem_cyclicShuffleGroup 3 n) a)

private def shuffleNat (n x : ℕ) : ℕ :=
  3 * (x % n) + x / n

private def pileCycleNat (n x : ℕ) : ℕ :=
  ((x / n + 1) % 3) * n + x % n

private def boundaryNat (n a x : ℕ) : ℕ :=
  pileCycleNat n ((shuffleNat n)^[a] x)

private lemma val_boundaryWord_apply {n a : ℕ} (x : Fin (3 * n)) :
    (boundaryWord n a x).val = boundaryNat n a x.val := by
  rw [boundaryWord_def, Equiv.Perm.mul_apply, val_pileCyclePerm_apply]
  change pileCycleNat n ((shufflePerm 3 n ^ a) x).val = pileCycleNat n ((shuffleNat n)^[a] x.val)
  congr 1
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_shufflePerm_apply, Function.iterate_succ_apply']
    change shuffleNat n ((shufflePerm 3 n ^ a) x).val = shuffleNat n ((shuffleNat n)^[a] x.val)
    rw [ih x]

private lemma val_boundaryWord_pow_apply {n a m : ℕ} (x : Fin (3 * n)) :
    ((boundaryWord n a ^ m) x).val = (boundaryNat n a)^[m] x.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_boundaryWord_apply, ih, Function.iterate_succ_apply']

private lemma isCycleOn_of_cycleList {N : ℕ} {w : Equiv.Perm (Fin N)} {l : List (Fin N)}
    (hnodup : l.Nodup) (hne : l ≠ [])
    (hstep : ∀ i : Fin l.length,
      w (l[i.val]'i.isLt) =
        l[(i.val + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))) :
    w.IsCycleOn (l.toFinset : Set (Fin N)) ∧ l.toFinset.card = l.length := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hpow : ∀ (m : ℕ) (i : Fin l.length),
      (w ^ m) (l[i.val]'i.isLt) =
        l[(i.val + m) % l.length]'(Nat.mod_lt _ hpos) := by
    intro m
    induction m with
    | zero =>
      intro i
      simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih i]
      let j : Fin l.length := ⟨(i.val + m) % l.length, Nat.mod_lt _ hpos⟩
      have hj := hstep j
      change w (l[(i.val + m) % l.length]'(Nat.mod_lt _ hpos)) =
        l[((i.val + m) % l.length + 1) % l.length]'(Nat.mod_lt _ hpos) at hj
      rw [hj]
      congr 1
      rw [Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨⟨⟨fun x hx ↦ ?_, w.injective.injOn, fun y hy ↦ ?_⟩, fun x hx y hy ↦ ?_⟩,
    List.toFinset_card_of_nodup hnodup⟩
  · rw [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨(i + 1) % l.length, Nat.mod_lt _ hpos, (hstep ⟨i, hi⟩).symm⟩
  · rw [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    let i : ℕ := (j + (l.length - 1)) % l.length
    have hi : i < l.length := Nat.mod_lt _ hpos
    refine ⟨l[i]'hi, ?_, ?_⟩
    · rw [Finset.mem_coe, List.mem_toFinset]
      exact List.getElem_mem hi
    · rw [hstep ⟨i, hi⟩]
      have hidx : (i + 1) % l.length = j := by
        dsimp only [i]
        rw [Nat.mod_add_mod, show j + (l.length - 1) + 1 = j + l.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      simp_rw [hidx]
  · rw [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    let m : ℕ := j + l.length - i
    refine ⟨(m : ℤ), ?_⟩
    rw [zpow_natCast, hpow m ⟨i, hi⟩]
    have hidx : (i + m) % l.length = j := by
      dsimp only [m]
      rw [show i + (j + l.length - i) = j + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simp_rw [hidx]

private lemma alt_le_three_piles_of_cycleList {n a p : ℕ} {l : List (Fin (3 * n))}
    (hp : p.Prime) (hlen : l.length = p) (hlo : (3 * n) / 2 < p) (hhi : p < 3 * n)
    (h3 : p + 3 ≤ 3 * n) (hnpow : ∀ f : ℕ, n ≠ 3 ^ f) (hnodup : l.Nodup)
    (hstep : ∀ i : Fin l.length,
      boundaryNat n a (l[i.val]'i.isLt).val =
        (l[(i.val + 1) % l.length]'(Nat.mod_lt _ (by omega))).val) :
    alternatingGroup (Fin (3 * n)) ≤ cyclicShuffleGroup 3 n := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by have := hp.pos; omega)
  have hstep' : ∀ i : Fin l.length,
      boundaryWord n a (l[i.val]'i.isLt) =
        l[(i.val + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) :=
    fun i ↦ Fin.ext ((val_boundaryWord_apply (l[i.val]'i.isLt)).trans (hstep i))
  obtain ⟨hcycOn, hcard_l⟩ := isCycleOn_of_cycleList hnodup hne hstep'
  obtain ⟨hcyc, hsupp⟩ :=
    isCycle_pow_factorial_sub_of_orbit hcycOn (hcard_l.trans hlen) hp hlo hhi
  have hn1 : 1 ≤ n := by omega
  have hpre : MulAction.IsPreprimitive (cyclicShuffleGroup 3 n) (Fin (3 * n)) :=
    MulAction.isPreprimitive_of_is_two_pretransitive
      (cyclicShuffleGroup_two_pretransitive (by decide) hn1 hnpow)
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hpre hp
    (by rw [Nat.card_fin]; exact h3) hcyc hsupp
    (pow_mem (boundaryWord_mem_cyclicShuffleGroup n a) _)

/-- **Proposition 8.7**:
for $n \in \{2, 4, 8, 12\}$, $\mathrm{Alt}(\mathrm{Fin}(3 n)) \le H_{3, n}$, proved strictly under
standard Lean axioms via explicit Jordan witnesses. -/
theorem alternatingGroup_le_three_piles_boundary {n : ℕ}
    (hn : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 12) :
    alternatingGroup (Fin (3 * n)) ≤ cyclicShuffleGroup 3 n := by
  rcases hn with rfl | rfl | rfl | rfl
  · have hnpow : ∀ f : ℕ, (2 : ℕ) ≠ 3 ^ f := fun f h ↦ by
      match f with
      | 0 => norm_num at h
      | f + 1 =>
        have h3 : 3 ^ 1 ≤ 3 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hpre : MulAction.IsPreprimitive (cyclicShuffleGroup 3 2) (Fin (3 * 2)) :=
      MulAction.isPreprimitive_of_is_two_pretransitive
        (cyclicShuffleGroup_two_pretransitive (by decide) (by decide) hnpow)
    have hswap : boundaryWord 2 1 ^ 3 = Equiv.swap (1 : Fin (3 * 2)) 5 :=
      Equiv.ext fun x ↦ by
        rw [Fin.ext_iff, val_boundaryWord_pow_apply]
        fin_cases x <;> decide
    have hmem : Equiv.swap (1 : Fin (3 * 2)) 5 ∈ cyclicShuffleGroup 3 2 :=
      hswap ▸ pow_mem (boundaryWord_mem_cyclicShuffleGroup 2 1) 3
    have hcyc : (Equiv.swap (1 : Fin (3 * 2)) 5).IsCycle :=
      Equiv.Perm.isCycle_swap (by decide)
    have hsupp : (Equiv.swap (1 : Fin (3 * 2)) 5).support.card = 2 :=
      Equiv.Perm.card_support_swap (by decide)
    exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hpre Nat.prime_two
      (by rw [Nat.card_fin]; decide) hcyc hsupp hmem
  · refine alt_le_three_piles_of_cycleList (n := 4) (a := 2) (p := 7)
      (l := [2, 11, 3, 9, 8, 10, 6]) (by decide) rfl (by decide) (by decide) (by decide)
      (fun f h ↦ by
        match f with
        | 0 | 1 => norm_num at h
        | f + 2 =>
          have h9 : 3 ^ 2 ≤ 3 ^ (f + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      (by decide) (by decide)
  · refine alt_le_three_piles_of_cycleList (n := 8) (a := 1) (p := 17)
      (l := [0, 8, 9, 12, 21, 1, 11, 18, 16, 10, 15, 6, 2, 14, 3, 17, 13])
      (by decide) rfl (by decide) (by decide) (by decide)
      (fun f h ↦ by
        match f with
        | 0 | 1 => norm_num at h
        | f + 2 =>
          have h9 : 3 ^ 2 ≤ 3 ^ (f + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      (by decide) (by decide)
  · refine alt_le_three_piles_of_cycleList (n := 12) (a := 3) (p := 23)
      (l := [0, 12, 21, 19, 35, 11, 29, 25, 22, 10, 1, 3, 23, 2, 31, 8, 18, 7, 26, 14, 4, 15,
        32])
      (by decide) rfl (by decide) (by decide) (by decide)
      (fun f h ↦ by
        match f with
        | 0 | 1 | 2 => norm_num at h
        | f + 3 =>
          have h27 : 3 ^ 3 ≤ 3 ^ (f + 3) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      (by decide) (by decide)

/-! ### 5. Corollary 8.8: complete three-pile alternating theorem and concrete witnesses -/

/-- **Corollary 8.8**:
for every $n \ge 1$ not a power of $3$, $\mathrm{Alt}(\mathrm{Fin}(3 n)) \le H_{3, n}$. -/
theorem alternatingGroup_le_three_piles {n : ℕ} (hn : 1 ≤ n) (hnpow : ∀ f : ℕ, n ≠ 3 ^ f) :
    alternatingGroup (Fin (3 * n)) ≤ cyclicShuffleGroup 3 n := by
  by_cases hn92 : 92 < n
  · exact alternatingGroup_le_three_piles_of_gt_92 hn92 hnpow
  · have hn_le : n ≤ 92 := by omega
    have ht : 1 < residualPart 3 n := (one_lt_residualPart_iff (by decide) hn).mpr hnpow
    by_cases hpow2 : ∃ j : ℕ, residualPart 3 n = 2 ^ j
    · obtain ⟨j, hj_eq⟩ := hpow2
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        norm_num at hj_eq
        omega
      by_contra hnalt
      exact hnalt (alternatingGroup_le_three_piles_boundary
        (three_piles_power_two_finite_reduction hn hn_le hj1 hj_eq hnalt))
    · exact alternatingGroup_le_three_piles_of_not_pow_two hn ht hpow2

/-- Concrete boundary witness ($n = 2$, $w_{2, 1}^3 = (1\ 5)$, standard Lean axioms):
`alternatingGroup (Fin (3 * 2)) ≤ cyclicShuffleGroup 3 2`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_three_two :
    alternatingGroup (Fin (3 * 2)) ≤ cyclicShuffleGroup 3 2 :=
  alternatingGroup_le_three_piles_boundary (Or.inl rfl)

/-- Concrete boundary witness ($n = 4$, $12$-card $7$-cycle isolation, standard Lean axioms):
`alternatingGroup (Fin (3 * 4)) ≤ cyclicShuffleGroup 3 4`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_three_four :
    alternatingGroup (Fin (3 * 4)) ≤ cyclicShuffleGroup 3 4 :=
  alternatingGroup_le_three_piles_boundary (Or.inr (Or.inl rfl))

/-- Concrete boundary witness ($n = 8$, $24$-card $17$-cycle isolation, standard Lean axioms):
`alternatingGroup (Fin (3 * 8)) ≤ cyclicShuffleGroup 3 8`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_three_eight :
    alternatingGroup (Fin (3 * 8)) ≤ cyclicShuffleGroup 3 8 :=
  alternatingGroup_le_three_piles_boundary (Or.inr (Or.inr (Or.inl rfl)))

/-- Concrete boundary witness ($n = 12$, $36$-card $23$-cycle isolation, standard Lean axioms):
`alternatingGroup (Fin (3 * 12)) ≤ cyclicShuffleGroup 3 12`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_three_twelve :
    alternatingGroup (Fin (3 * 12)) ≤ cyclicShuffleGroup 3 12 :=
  alternatingGroup_le_three_piles_boundary (Or.inr (Or.inr (Or.inr rfl)))

end Papers.arxiv_2608_12526
