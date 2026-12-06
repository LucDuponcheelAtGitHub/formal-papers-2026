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
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.AlmostSimpleActions
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.SymplecticTwo
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Projective
public import Papers.arxiv_2608_12526.Defs
public import Papers.arxiv_2608_12526.ResidualCommutator
public import Papers.arxiv_2608_12526.Antipodal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Pile Alternating Containment: Odd-Prime Residuals and Large Degrees

This module formalizes Section 8 (`\label{prop:odd-prime-residuals-three}`, and
`\label{cor:large-three-pile-range}`) of Benjamin Marsh, *Cyclic Shuffle Groups: Universal
Two-Transitivity and Complete Classification* (`arXiv:2608.12526`):

1. **Proposition 8.1**:
   - `alternatingGroup_le_three_piles_of_twoPretransitive_of_not_pow_two` and
     `alternatingGroup_le_three_piles_of_not_pow_two`: when $k = 3$, $n \ge 1$, and
     $t = \mathrm{residualPart}(3, n) > 1$ is not a power of $2$, $t$ admits a prime divisor
     $p \ge 5$, so $c^{t/p} \in H_{3,n}$ has order $p$ and fixed point ratio $1/3$; for
     $p \ge 11$ this exceeds $1/\sqrt{p + 1}$, while for $p \in \{5, 7\}$ divisibility of
     $3 n$ by $3$ and $p$ excludes affine $2$-transitivity and triggers Burness–Guralnick's
     almost simple bound, giving $\mathrm{Alt}(\mathrm{Fin}(3 n)) \le H_{3, n}$.
2. **Lemma 8.2**:
   - `liebeckSaxl_consequence_of_gt_276` and `liebeckSaxl_consequence_of_almostSimple_gt_276`:
     paper-scoped instantiations of `MulAction.liebeckSaxl_almostSimpleTwoTransitiveAction_gt_276`
     for finite faithful almost simple $2$-transitive actions $(G, \Omega)$ with $|\Omega| > 276$
     and $\mathrm{Alt}(\Omega) \not\le \mathrm{im}(G)$.
3. **Proposition 8.3**:
   - `alternatingGroup_le_of_large_degree_fpr`: any non-affine $2$-transitive group $(G, \Omega)$
     of degree $|\Omega| > 276$ containing a nonidentity element $g$ with $\mathrm{fpr}(g) = 1/3$
     and, whenever $|\Omega|$ is even, an involution $h$ with $\mathrm{fpr}(h) = 1/3$, satisfies
     $\mathrm{Alt}(\Omega) \le \mathrm{im}(G \to \mathrm{Sym}(\Omega))$.
4. **Corollary 8.4**:
   - `alternatingGroup_le_three_piles_of_gt_92`: for every $n > 92$ not a power of $3$,
     $|\mathrm{Fin}(3 n)| > 276$, $H_{3, n}$ is non-affine $2$-transitive, $c$ has ratio $1/3$,
     and when $3 n$ is even $c^{t/2}$ is an involution of ratio $1/3$, yielding
     $\mathrm{Alt}(\mathrm{Fin}(3 n)) \le H_{3, n}$.
5. **Non-vacuity witnesses**:
   - Explicit verifications at $n = 5$ ($p = 5$ branch of Proposition 8.1), $n = 11$ ($p = 11$
     branch of Proposition 8.1), $n = 96$ ($t = 2^5$, even-degree branch of Corollary 8.4), and
     $n = 100$ (Corollary 8.4).

## Main declarations

- `Papers.arxiv_2608_12526.alternatingGroup_le_three_piles_of_twoPretransitive_of_not_pow_two`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_three_piles_of_not_pow_two`
- `Papers.arxiv_2608_12526.liebeckSaxl_consequence_of_gt_276`,
  `Papers.arxiv_2608_12526.liebeckSaxl_consequence_of_almostSimple_gt_276`
- `Papers.arxiv_2608_12526.alternatingGroup_le_of_large_degree_fpr`
- `Papers.arxiv_2608_12526.alternatingGroup_le_three_piles_of_gt_92`
- `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_three_five`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_three_eleven`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_three_ninety_six`,
  `Papers.arxiv_2608_12526.alternatingGroup_le_cyclicShuffleGroup_three_hundred`

## Source correspondence

- `main.tex` (`arXiv:2608.12526`):
  - Section 8 (`L781–975`):
    - Proposition 8.1 (`\label{prop:odd-prime-residuals-three}`, `L784–804`):
      `alternatingGroup_le_three_piles_of_twoPretransitive_of_not_pow_two`,
      `alternatingGroup_le_three_piles_of_not_pow_two`.
    - Lemma 8.2 (`\label{lem:liebeck-saxl-consequence}`, `L806–847`):
      `liebeckSaxl_consequence_of_gt_276`, `liebeckSaxl_consequence_of_almostSimple_gt_276`.
    - Proposition 8.3 (`\label{prop:large-degree-fpr-reduction}`, `L849–946`):
      `alternatingGroup_le_of_large_degree_fpr`.
    - Corollary 8.4 (`\label{cor:large-three-pile-range}`, `L948–975`):
      `alternatingGroup_le_three_piles_of_gt_92`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

open PaperLib

/-! ### 1. Private subgroup and affine-exclusion helpers -/

private lemma range_toPermHom_eq_self {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    (MulAction.toPermHom H α).range = H := by
  ext σ
  exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ h.2, fun hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩

private lemma alt_le_of_le_range {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)}
    (hAlt : alternatingGroup α ≤ (MulAction.toPermHom H α).range) :
    alternatingGroup α ≤ H :=
  hAlt.trans (range_toPermHom_eq_self H).le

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

private lemma exists_prime_ge_five_dvd_of_not_pow_two {t : ℕ} (ht1 : 1 < t)
    (hndvd3 : ¬ 3 ∣ t) (hnot2 : ¬ ∃ a : ℕ, t = 2 ^ a) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ t := by
  set q : ℕ := t.divMaxPow 2
  have hmul : q * 2 ^ padicValNat 2 t = t := Nat.divMaxPow_mul_pow_padicValNat 2 t
  have hq_ndvd2 : ¬ 2 ∣ q := Nat.not_dvd_divMaxPow (by decide) (by omega)
  have hq_ne0 : q ≠ 0 := fun h0 ↦ by rw [h0, Nat.zero_mul] at hmul; omega
  have hq_ne1 : q ≠ 1 := fun h1 ↦ by
    rw [h1, Nat.one_mul] at hmul
    exact hnot2 ⟨padicValNat 2 t, hmul.symm⟩
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq_ne1
  have hpt : p ∣ t := hpq.trans ⟨2 ^ padicValNat 2 t, hmul.symm⟩
  have hp2 : p ≠ 2 := fun h2 ↦ hq_ndvd2 (h2 ▸ hpq)
  have hp3 : p ≠ 3 := fun h3 ↦ hndvd3 (h3 ▸ hpt)
  have hp4 : p ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
  have hp_ge2 : 2 ≤ p := hp.two_le
  exact ⟨p, hp, by omega, hpt⟩

/-! ### 2. Proposition 8.1: three piles with odd-prime residual divisors -/

/-- **Proposition 8.1 (`\label{prop:odd-prime-residuals-three}`, $2$-transitive form)**:
if $1 \le n$, $1 < \mathrm{residualPart}(3, n)$, $\mathrm{residualPart}(3, n)$ is not a power of
$2$, and $H_{3, n}$ acts $2$-transitively on `Fin (3 * n)`, then
$\mathrm{Alt}(\mathrm{Fin}(3 n)) \le H_{3, n}$. -/
theorem alternatingGroup_le_three_piles_of_twoPretransitive_of_not_pow_two {n : ℕ} (hn : 1 ≤ n)
    (ht : 1 < residualPart 3 n) (hnot2 : ¬ ∃ a : ℕ, residualPart 3 n = 2 ^ a)
    (h2 : MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 3 n) (Fin (3 * n)) 2) :
    alternatingGroup (Fin (3 * n)) ≤ cyclicShuffleGroup 3 n := by
  have hndvd3 : ¬ 3 ∣ residualPart 3 n := not_dvd_residualPart (by decide) hn
  obtain ⟨p, hp, hp5, hpt⟩ := exists_prime_ge_five_dvd_of_not_pow_two ht hndvd3 hnot2
  let x : cyclicShuffleGroup 3 n := controlledCommutatorSub 3 n ^ (residualPart 3 n / p)
  have hx : orderOf x = p :=
    orderOf_controlledCommutatorSub_pow_div (by decide) hn ht hp hpt
  have hfpr :
      MulAction.fixedPointRatio (cyclicShuffleGroup 3 n) (Fin (3 * n)) x = 1 / 3 := by
    rw [fixedPointRatio_controlledCommutator_pow_div (by decide) hn ht hp hpt]
    norm_num
  by_cases hp11 : 11 ≤ p
  · have hsqrt : (3 : ℝ) < Real.sqrt ((p : ℝ) + 1) := by
      refine (Real.lt_sqrt (by norm_num)).mpr ?_
      exact_mod_cast (by omega : (9 : ℕ) < p + 1)
    have hinv : 1 / Real.sqrt ((p : ℝ) + 1) < (1 / 3 : ℝ) := by
      rw [one_div]
      have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3) hsqrt
      norm_num at h
      exact h
    rw [← hfpr] at hinv
    exact alt_le_of_le_range
      (MulAction.alternatingGroup_le_range_of_twoPretransitive_of_primeOrder_gt_invSqrt h2 hp hx
        hinv)
  · have hp57 : p = 5 ∨ p = 7 := by
      have hp_le10 : p ≤ 10 := by omega
      interval_cases p
      · exact Or.inl rfl
      · exact False.elim ((by decide : ¬ Nat.Prime 6) hp)
      · exact Or.inr rfl
      · exact False.elim ((by decide : ¬ Nat.Prime 8) hp)
      · exact False.elim ((by decide : ¬ Nat.Prime 9) hp)
      · exact False.elim ((by decide : ¬ Nat.Prime 10) hp)
    have hdvd_n : residualPart 3 n ∣ n :=
      ⟨3 ^ residualExp 3 n, by rw [Nat.mul_comm, pow_residualExp_mul_residualPart]⟩
    have hp_card : p ∣ Nat.card (Fin (3 * n)) := by
      rw [Nat.card_fin]
      exact (hpt.trans hdvd_n).trans (dvd_mul_left n 3)
    have h3_card : 3 ∣ Nat.card (Fin (3 * n)) := by
      rw [Nat.card_fin]
      exact dvd_mul_right 3 n
    have hnotAff : ¬ MulAction.IsAffineTwoTransitive (cyclicShuffleGroup 3 n) (Fin (3 * n)) :=
      not_affine_of_two_primes_dvd Nat.prime_three hp (by omega) h3_card hp_card
    have hcard : 2 ≤ Nat.card (Fin (3 * n)) := by
      rw [Nat.card_fin]
      omega
    have has : Group.IsAlmostSimple (cyclicShuffleGroup 3 n) :=
      ((MulAction.cameronPraeger_doublyTransitive hcard h2).resolve_left hnotAff).2.2.2.1
    exact alt_le_of_le_range
      (MulAction.alternatingGroup_le_range_of_almostSimple_twoPretransitive_order_five_or_seven
        has h2 hp57 hx hfpr)

/-- **Proposition 8.1**:
for every $n \ge 1$ such that $1 < \mathrm{residualPart}(3, n)$ and $\mathrm{residualPart}(3, n)$
is not a power of $2$, $\mathrm{Alt}(\mathrm{Fin}(3 n)) \le H_{3, n}$. -/
theorem alternatingGroup_le_three_piles_of_not_pow_two {n : ℕ} (hn : 1 ≤ n)
    (ht : 1 < residualPart 3 n) (hnot2 : ¬ ∃ a : ℕ, residualPart 3 n = 2 ^ a) :
    alternatingGroup (Fin (3 * n)) ≤ cyclicShuffleGroup 3 n := by
  have hnpow : ∀ f : ℕ, n ≠ 3 ^ f := (one_lt_residualPart_iff (by decide) hn).mp ht
  exact alternatingGroup_le_three_piles_of_twoPretransitive_of_not_pow_two hn ht hnot2
    (cyclicShuffleGroup_two_pretransitive (by decide) hn hnpow)

/-! ### 3. Lemma 8.2: Liebeck–Saxl fixed-point-ratio consequence for degree `> 276` -/

/-- The almost simple $2$-transitive action $(G, \Omega)$ is of **Lie type over $\mathbb{F}_q$**
within `MulAction.IsAlmostSimpleTwoTransitiveAction`: either projective
$\mathrm{PSL}_d(q) \le K \le \mathrm{P\Gamma L}_d(q)$ on $\mathbb{P}_{\mathbb{F}_q}(\mathbb{F}_q^d)$
($d \ge 2$, $q \ge 4$ if $d = 2$), unitary $\mathrm{PSU}_3(q)$ on $q^3 + 1$ points ($q \ge 3$),
Suzuki $\mathrm{Sz}(q)$ on $q^2 + 1$ points ($q = 2^{2 m + 1}$, $m \ge 1$), or small Ree
${}^2 G_2(q)$ on $q^3 + 1$ points ($q = 3^{2 m + 1}$, $m \ge 1$). (Over characteristic-$2$
fields $q > 4$, symplectic actions $\mathrm{Sp}_{2m}(2)$ over $\mathbb{F}_2$ are excluded.) -/
def IsLieTypeTwoTransitiveOver (G Ω : Type*) [Group G] [MulAction G Ω]
    (q : TauCeti.PrimePower) : Prop :=
  Finite Ω ∧ FaithfulSMul G Ω ∧ MulAction.IsMultiplyPretransitive G Ω 2 ∧ Group.IsAlmostSimple G ∧
    ((∃ d : ℕ, 2 ≤ d ∧ (d = 2 → 4 ≤ q.card) ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent)),
           (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d
             (GaloisField q.p q.exponent)).range ≤ K ∧
           MulAction.IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
             (Fin d → GaloisField q.p q.exponent)))) ∨
      (∃ hq : 3 ≤ q.card, Nat.card Ω = q.card ^ 3 + 1 ∧
        Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.psuThree q hq).Group)) ∨
      (∃ (m : ℕ) (hm : 1 ≤ m), q.card = 2 ^ (2 * m + 1) ∧ Nat.card Ω = q.card ^ 2 + 1 ∧
        Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.suzukiOfPos m hm).Group)) ∨
      (∃ (m : ℕ) (hm : 1 ≤ m), q.card = 3 ^ (2 * m + 1) ∧ Nat.card Ω = q.card ^ 3 + 1 ∧
        Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.reeG2OfPos m hm).Group)))

/-- **Lemma 8.2**:
Let $(G, \Omega)$ be an almost simple $2$-transitive group of degree $|\Omega| > 276$ whose socle
is of Lie type over $\mathbb{F}_q$ with $q > 4$. If $x \in G \setminus \{1\}$ satisfies
$\mathrm{fpr}_\Omega(x) > 4 / (3 q)$, then $\mathrm{Soc}(G) \cong \mathrm{PSL}_2(q)$, $(G, \Omega)$
is permutationally equivalent to $\mathrm{PSL}_2(q) \le K \le \mathrm{P\Gamma L}_2(q)$ acting
naturally on $\mathbb{P}_{\mathbb{F}_q}(\mathbb{F}_q^2)$, $|\Omega| = q + 1$, and either
$|\mathrm{Fix}_\Omega(x)| = 2$ (equivalently $\mathrm{fpr}_\Omega(x) = 2 / (q + 1)$) or
$|\mathrm{Fix}_\Omega(x)| = q_0 + 1$ (equivalently $\mathrm{fpr}_\Omega(x) = (q_0 + 1) / (q + 1)$)
for a prime power $q_0$ and integer $r \ge 2$ with $q_0^r = q$. -/
theorem liebeckSaxl_lieType_gt_276 {G Ω : Type*} [Group G] [MulAction G Ω]
    {q : TauCeti.PrimePower} (hq : 4 < q.card) (hdeg : 276 < Nat.card Ω)
    (hLie : IsLieTypeTwoTransitiveOver G Ω q) {x : G} (hx : x ≠ 1)
    (hfpr : 4 / (3 * (q.card : ℝ)) < MulAction.fixedPointRatio G Ω x) :
    have : Fact q.p.Prime := ⟨q.prime_p⟩
    Nat.card Ω = q.card + 1 ∧
      Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2)
        (GaloisField q.p q.exponent)) ∧
      (∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField q.p q.exponent)),
        (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2
          (GaloisField q.p q.exponent)).range ≤ K ∧
        MulAction.IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
          (Fin 2 → GaloisField q.p q.exponent))) ∧
      ((Nat.card (MulAction.fixedBy Ω x) = 2 ∧
          MulAction.fixedPointRatio G Ω x = 2 / ((q.card : ℝ) + 1)) ∨
        (∃ q₀ r : ℕ, IsPrimePow q₀ ∧ 2 ≤ r ∧ q₀ ^ r = q.card ∧
          Nat.card (MulAction.fixedBy Ω x) = q₀ + 1 ∧
          MulAction.fixedPointRatio G Ω x = ((q₀ : ℝ) + 1) / ((q.card : ℝ) + 1))) := by
  classical
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨hfinΩ, hfaith, h2, has, hfam⟩ := hLie
  have hfinG : Finite G := Finite.of_injective (MulAction.toPermHom G Ω) MulAction.toPerm_injective
  have hAS : MulAction.IsAlmostSimpleTwoTransitiveAction G Ω := by
    rw [MulAction.isAlmostSimpleTwoTransitiveAction_iff]
    refine ⟨hfinΩ, hfaith, h2, has, ?_⟩
    rcases hfam with ⟨d, hd, hdq, K, hPSL, hIso⟩ | ⟨hq3, hdegU, hSocU⟩ |
      ⟨m, hm, hqm, hdegSz, hSocSz⟩ | ⟨m, hm, hqm, hdegR, hSocR⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d, q, hd, hdq, K, hPSL, hIso⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq3, hdegU, hSocU⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m, hm, hqm ▸ hdegSz, hSocSz⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m, hm, hqm ▸ hdegR, hSocR⟩))))))))
  rcases hfam with ⟨d, hd, _, K, hPSL, hIso⟩ | ⟨hq3, hdegU, hSocU⟩ |
    ⟨m, hm, hqm, hdegSz, hSocSz⟩ | ⟨m, hm, hqm, hdegR, hSocR⟩
  · have hcardF : Nat.card (GaloisField q.p q.exponent) = q.card := by
      rw [GaloisField.card q.p q.exponent q.exponent_pos.ne', TauCeti.PrimePower.card_def]
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have hΩ_card : Nat.card Ω = q.card + 1 := by
        rw [hIso.natCard_carrier_eq, Projectivization.natCard_fin_two, hcardF]
      have hSoc : Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2)
          (GaloisField q.p q.exponent)) := by
        obtain ⟨φ, _, _⟩ := hIso
        have hsocK := Matrix.ProjectiveGammaLinearGroup.socle_of_psl_le_projectiveGamma_finTwo
          (K := GaloisField q.p q.exponent) (by omega) K hPSL
        obtain ⟨eK⟩ := hsocK.2
        have eSoc : Subgroup.socle G ≃* Subgroup.socle K :=
          { toFun := fun g ↦ ⟨φ g.1, by
              have hmap := φ.map_socle
              have hmem : φ g.1 ∈ (Subgroup.socle G).map (φ : G →* K) := ⟨g.1, g.2, rfl⟩
              rwa [hmap] at hmem⟩
            invFun := fun k ↦ ⟨φ.symm k.1, by
              have hmap := φ.symm.map_socle
              have hmem : φ.symm k.1 ∈ (Subgroup.socle K).map (φ.symm : K →* G) := ⟨k.1, k.2, rfl⟩
              rwa [hmap] at hmem⟩
            left_inv := fun g ↦ Subtype.ext (φ.symm_apply_apply g.1)
            right_inv := fun k ↦ Subtype.ext (φ.apply_symm_apply k.1)
            map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _) }
        exact ⟨eSoc.trans eK⟩
      refine ⟨hΩ_card, hSoc, ⟨K, hPSL, hIso⟩, ?_⟩
      obtain ⟨φ, e, heq⟩ := hIso
      have hfix_card : Nat.card (MulAction.fixedBy Ω x) =
          Nat.card (MulAction.fixedBy (Projectivization (GaloisField q.p q.exponent)
            (Fin 2 → GaloisField q.p q.exponent)) (φ x).1) :=
        Nat.card_congr
          { toFun := fun ⟨ω, hω⟩ ↦ ⟨e ω, by
              rw [MulAction.mem_fixedBy] at hω ⊢
              exact (heq x ω).symm.trans (congrArg e hω)⟩
            invFun := fun ⟨δ, hδ⟩ ↦ ⟨e.symm δ, by
              rw [MulAction.mem_fixedBy] at hδ ⊢
              apply e.injective
              rw [heq, e.apply_symm_apply]
              exact hδ⟩
            left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (e.symm_apply_apply ω)
            right_inv := fun ⟨δ, _⟩ ↦ Subtype.ext (e.apply_symm_apply δ) }
      have hφx1 : (φ x).1 ≠ 1 := fun h1 ↦
        hx (φ.injective (Subtype.ext (by simpa only [map_one, Subgroup.coe_one] using h1)))
      have hfpr_eq : MulAction.fixedPointRatio G Ω x =
          MulAction.fixedPointRatio
            (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField q.p q.exponent))
            (Projectivization (GaloisField q.p q.exponent) (Fin 2 → GaloisField q.p q.exponent))
            (φ x).1 := by
        have hperm := MulAction.fixedPointRatio_congr φ e heq x
        rw [hperm, MulAction.fixedPointRatio_def, MulAction.fixedPointRatio_def]
        rfl
      rw [hfpr_eq] at hfpr
      rcases Matrix.ProjectiveGammaLinearGroup.projective_finTwo_fixedBy_dichotomy hφx1 with
        hle2 | ⟨q₀, r, hr2, hq₀r, hfix_eq⟩
      · rw [← hfix_card] at hle2
        have hlt2 : ¬ Nat.card (MulAction.fixedBy Ω x) < 2 := by
          intro hlt1
          have hcard_lt2 : Nat.card (MulAction.fixedBy Ω x) ≤ 1 := by omega
          have hfpr_le : MulAction.fixedPointRatio
              (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField q.p q.exponent))
              (Projectivization (GaloisField q.p q.exponent) (Fin 2 → GaloisField q.p q.exponent))
              (φ x).1 ≤ 1 / ((q.card : ℝ) + 1) := by
            rw [MulAction.fixedPointRatio_def, Projectivization.natCard_fin_two, hcardF,
              ← hfix_card]
            have hnum : (Nat.card (MulAction.fixedBy Ω x) : ℝ) ≤ 1 := by exact_mod_cast hcard_lt2
            have hden : (0 : ℝ) < (q.card : ℝ) + 1 := by positivity
            simpa only [Nat.cast_add, Nat.cast_one] using div_le_div_of_nonneg_right hnum hden.le
          have hcmp : 1 / ((q.card : ℝ) + 1) ≤ 4 / (3 * (q.card : ℝ)) := by
            have hqR : (0 : ℝ) < (q.card : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
          linarith
        have hfix2 : Nat.card (MulAction.fixedBy Ω x) = 2 := by omega
        left
        refine ⟨hfix2, ?_⟩
        rw [MulAction.fixedPointRatio_def, hfix2, hΩ_card]
        push_cast
        rfl
      · have hq₀_pp : IsPrimePow q₀ := by
          have hq_pp : IsPrimePow q.card := q.isPrimePow_card
          have hq₀_dvd : q₀ ∣ q.card := by
            rw [← hcardF, ← hq₀r]
            exact dvd_pow_self q₀ (by omega)
          rw [isPrimePow_nat_iff] at hq_pp ⊢
          rcases hq_pp with ⟨p, k, hp, _, hpk⟩
          rw [← hpk] at hq₀_dvd
          obtain ⟨m, _, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hq₀_dvd
          have hm_pos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0, pow_zero] at hm_eq
            have hq_one : q.card = 1 := by
              rw [← hcardF, ← hq₀r, hm_eq, one_pow]
            omega
          exact ⟨p, m, hp, hm_pos, hm_eq.symm⟩
        have hfix_q₀ : Nat.card (MulAction.fixedBy Ω x) = q₀ + 1 := hfix_card ▸ hfix_eq
        right
        refine ⟨q₀, r, hq₀_pp, hr2, hcardF ▸ hq₀r, hfix_q₀, ?_⟩
        rw [MulAction.fixedPointRatio_def, hfix_q₀, hΩ_card]
        push_cast
        rfl
    · exfalso
      obtain ⟨φ, e, heq⟩ := hIso
      have hφx1 : (φ x).1 ≠ 1 := fun h1 ↦
        hx (φ.injective (Subtype.ext (by simpa only [map_one, Subgroup.coe_one] using h1)))
      have hle := Matrix.ProjectiveGammaLinearGroup.projective_fpr_le_four_div_three_mul_of_three_le
        hd3 (hcardF.symm ▸ hq) hφx1
      have hfpr_eq : MulAction.fixedPointRatio G Ω x =
          MulAction.fixedPointRatio
            (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent))
            (Projectivization (GaloisField q.p q.exponent) (Fin d → GaloisField q.p q.exponent))
            (φ x).1 := by
        have hperm := MulAction.fixedPointRatio_congr φ e heq x
        rw [hperm, MulAction.fixedPointRatio_def, MulAction.fixedPointRatio_def]
        rfl
      rw [← hfpr_eq, hcardF] at hle
      linarith
  · exfalso
    have hle := MulAction.liebeckSaxl_unitary_suzuki_ree_fpr has h2
      (Or.inl ⟨q, hq3, rfl, hdegU, hSocU⟩) hx
    linarith
  · exfalso
    have hle := MulAction.liebeckSaxl_unitary_suzuki_ree_fpr has h2
      (Or.inr (Or.inl ⟨m, hm, hqm, hdegSz, hSocSz⟩)) hx
    linarith
  · exfalso
    have hle := MulAction.liebeckSaxl_unitary_suzuki_ree_fpr has h2
      (Or.inr (Or.inr ⟨m, hm, hqm, hdegR, hSocR⟩)) hx
    linarith

/-- Four-way degree-$> 276$ structural reduction form
from `MulAction.liebeckSaxl_almostSimpleTwoTransitiveAction_gt_276`. -/
theorem liebeckSaxl_consequence_of_gt_276 {G Ω : Type*} [Group G] [MulAction G Ω]
    [Fintype Ω] [DecidableEq Ω] (hAS : MulAction.IsAlmostSimpleTwoTransitiveAction G Ω)
    (hdeg : 276 < Nat.card Ω)
    (hnalt : ¬ alternatingGroup Ω ≤ (MulAction.toPermHom G Ω).range) :
    (∃ (d : ℕ) (q : TauCeti.PrimePower), 2 ≤ d ∧ q.card ≤ 4 ∧ (d = 2 → 4 ≤ q.card) ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent)),
           (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d
             (GaloisField q.p q.exponent)).range ≤ K ∧
           MulAction.IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
             (Fin d → GaloisField q.p q.exponent)))) ∨
      (∃ (m : ℕ) (ε : Bool), 3 ≤ m ∧
        MulAction.IsPermActionEquiv G Ω (Matrix.symplecticGroup (Fin m) (ZMod 2))
          (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
            Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m)) ∨
      (∃ q : ℕ, 5 ≤ q ∧
        ∀ x : G, x ≠ 1 → MulAction.fixedPointRatio G Ω x ≤ 4 / (3 * (q : ℝ))) ∨
      (∃ q : TauCeti.PrimePower, 4 < q.card ∧ Nat.card Ω = q.card + 1 ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField q.p q.exponent)),
           (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2
             (GaloisField q.p q.exponent)).range ≤ K ∧
           MulAction.IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
             (Fin 2 → GaloisField q.p q.exponent))) ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2)
           (GaloisField q.p q.exponent))) ∧
        (∀ x : G, x ≠ 1 →
          4 / (3 * (q.card : ℝ)) < MulAction.fixedPointRatio G Ω x →
          Nat.card (MulAction.fixedBy Ω x) = 2 ∨
          ∃ q₀ r : ℕ, IsPrimePow q₀ ∧ 2 ≤ r ∧ q₀ ^ r = q.card ∧
            Nat.card (MulAction.fixedBy Ω x) = q₀ + 1)) :=
  MulAction.liebeckSaxl_almostSimpleTwoTransitiveAction_gt_276 hAS hdeg fun hall ↦ hnalt (@hall _ _)

/-- Cameron–Praeger-combined form of Lemma 8.2:
applies directly to any faithful non-affine $2$-transitive action of degree $> 276$ not
containing $\mathrm{Alt}(\Omega)$. -/
theorem liebeckSaxl_consequence_of_almostSimple_gt_276 {G Ω : Type*} [Group G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Fintype Ω] [DecidableEq Ω] (hdeg : 276 < Nat.card Ω)
    (h2 : MulAction.IsMultiplyPretransitive G Ω 2)
    (hnotAff : ¬ MulAction.IsAffineTwoTransitive G Ω)
    (hnalt : ¬ alternatingGroup Ω ≤ (MulAction.toPermHom G Ω).range) :
    (∃ (d : ℕ) (q : TauCeti.PrimePower), 2 ≤ d ∧ q.card ≤ 4 ∧ (d = 2 → 4 ≤ q.card) ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent)),
           (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d
             (GaloisField q.p q.exponent)).range ≤ K ∧
           MulAction.IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
             (Fin d → GaloisField q.p q.exponent)))) ∨
      (∃ (m : ℕ) (ε : Bool), 3 ≤ m ∧
        MulAction.IsPermActionEquiv G Ω (Matrix.symplecticGroup (Fin m) (ZMod 2))
          (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
            Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m)) ∨
      (∃ q : ℕ, 5 ≤ q ∧
        ∀ x : G, x ≠ 1 → MulAction.fixedPointRatio G Ω x ≤ 4 / (3 * (q : ℝ))) ∨
      (∃ q : TauCeti.PrimePower, 4 < q.card ∧ Nat.card Ω = q.card + 1 ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField q.p q.exponent)),
           (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2
             (GaloisField q.p q.exponent)).range ≤ K ∧
           MulAction.IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
             (Fin 2 → GaloisField q.p q.exponent))) ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2)
           (GaloisField q.p q.exponent))) ∧
        (∀ x : G, x ≠ 1 →
          4 / (3 * (q.card : ℝ)) < MulAction.fixedPointRatio G Ω x →
          Nat.card (MulAction.fixedBy Ω x) = 2 ∨
          ∃ q₀ r : ℕ, IsPrimePow q₀ ∧ 2 ≤ r ∧ q₀ ^ r = q.card ∧
            Nat.card (MulAction.fixedBy Ω x) = q₀ + 1)) := by
  have : Finite G :=
    Finite.of_injective (MulAction.toPermHom G Ω) (fun _ _ h ↦ MulAction.toPerm_injective h)
  have hAS : MulAction.IsAlmostSimpleTwoTransitiveAction G Ω :=
    (MulAction.cameronPraeger_doublyTransitiveAction (by omega) h2).resolve_left hnotAff
  exact liebeckSaxl_consequence_of_gt_276 hAS hdeg hnalt

/-! ### 4. Proposition 8.3 and Corollary 8.4: large-degree reduction and `n > 92` -/

/-- **Proposition 8.3**:
let $(G, \Omega)$ be a finite faithful non-affine $2$-transitive permutation group with
$|\Omega| > 276$. Suppose $G$ contains a nonidentity element $g \ne 1$ with
$\mathrm{fpr}_\Omega(g) = 1 / 3$, and whenever $|\Omega|$ is even, $G$ contains an involution
$h$ ($\mathrm{ord}(h) = 2$) with $\mathrm{fpr}_\Omega(h) = 1 / 3$. Then
$\mathrm{Alt}(\Omega) \le \mathrm{im}(G \to \mathrm{Sym}(\Omega))$. -/
theorem alternatingGroup_le_of_large_degree_fpr {G Ω : Type*} [Group G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Fintype Ω] [DecidableEq Ω] (hdeg : 276 < Nat.card Ω)
    (h2 : MulAction.IsMultiplyPretransitive G Ω 2)
    (hnotAff : ¬ MulAction.IsAffineTwoTransitive G Ω)
    (hg : ∃ g : G, g ≠ 1 ∧ MulAction.fixedPointRatio G Ω g = 1 / 3)
    (hh : Even (Nat.card Ω) →
      ∃ h : G, orderOf h = 2 ∧ MulAction.fixedPointRatio G Ω h = 1 / 3) :
    alternatingGroup Ω ≤ (MulAction.toPermHom G Ω).range := by
  have : Finite G :=
    Finite.of_injective (MulAction.toPermHom G Ω) (fun _ _ h ↦ MulAction.toPerm_injective h)
  have hAS : MulAction.IsAlmostSimpleTwoTransitiveAction G Ω :=
    (MulAction.cameronPraeger_doublyTransitiveAction (by omega) h2).resolve_left hnotAff
  by_contra hnalt
  have hnalt' :
      ¬ ∀ [Fintype Ω] [DecidableEq Ω], alternatingGroup Ω ≤ (MulAction.toPermHom G Ω).range :=
    fun hall ↦ hnalt (@hall _ _)
  by_cases hsp : ∃ (m : ℕ) (ε : Bool), 3 ≤ m ∧
      MulAction.IsPermActionEquiv G Ω (Matrix.symplecticGroup (Fin m) (ZMod 2))
        (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
          Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m)
  · obtain ⟨m, ε, hm, hIso⟩ := hsp
    have hcard_eq := hIso.natCard_carrier_eq
    have hcard_sp := Matrix.SymplecticGroup.symplectic_quotient_natCard ε (by omega : 1 ≤ m)
    have heven : Even (Nat.card Ω) := by
      have hm_sub : m - 1 = (m - 2) + 1 := by omega
      rw [hcard_eq, hcard_sp, hm_sub, pow_succ']
      exact ⟨2 ^ (m - 2) * (if ε then 2 ^ m + 1 else 2 ^ m - 1), by ring⟩
    obtain ⟨h, _, hfpr⟩ := hh heven
    obtain ⟨φ, hφ⟩ := hIso.fixedPointRatio_eq
    have hfpr_sp :
        MulAction.fixedPointRatio (Matrix.symplecticGroup (Fin m) (ZMod 2))
          (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
            Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m) (φ h) = 1 / 3 := by
      rw [← hφ h, hfpr]
    have hdeg_sp :
        276 < Nat.card (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
          Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m) := hcard_eq ▸ hdeg
    exact Matrix.SymplecticGroup.symplectic_quotient_fpr_ne_one_third_of_gt_276 ε hm hdeg_sp
      (φ h) hfpr_sp
  · obtain ⟨g, _, hfpr_g⟩ := hg
    exact MulAction.almostSimpleTwoTransitiveAction_fpr_ne_one_third_of_gt_276_of_not_sp
      hAS hdeg hnalt' hsp g hfpr_g

/-- **Corollary 8.4**:
for every $n > 92$ not a power of $3$, $\mathrm{Alt}(\mathrm{Fin}(3 n)) \le H_{3, n}$. -/
theorem alternatingGroup_le_three_piles_of_gt_92 {n : ℕ} (hn : 92 < n)
    (hnpow : ∀ f : ℕ, n ≠ 3 ^ f) :
    alternatingGroup (Fin (3 * n)) ≤ cyclicShuffleGroup 3 n := by
  have hn1 : 1 ≤ n := by omega
  have hdeg : 276 < Nat.card (Fin (3 * n)) := by
    rw [Nat.card_fin]
    omega
  have ht : 1 < residualPart 3 n := (one_lt_residualPart_iff (by decide) hn1).mpr hnpow
  have h2 : MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 3 n) (Fin (3 * n)) 2 :=
    cyclicShuffleGroup_two_pretransitive (by decide) hn1 hnpow
  have hnotAff : ¬ MulAction.IsAffineTwoTransitive (cyclicShuffleGroup 3 n) (Fin (3 * n)) := by
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (by omega : residualPart 3 n ≠ 1)
    have hp3 : p ≠ 3 := fun h3 ↦ not_dvd_residualPart (by decide) hn1 (h3 ▸ hpt)
    have hdvd_n : residualPart 3 n ∣ n :=
      ⟨3 ^ residualExp 3 n, by rw [Nat.mul_comm, pow_residualExp_mul_residualPart]⟩
    have hp_card : p ∣ Nat.card (Fin (3 * n)) := by
      rw [Nat.card_fin]
      exact (hpt.trans hdvd_n).trans (dvd_mul_left n 3)
    have h3_card : 3 ∣ Nat.card (Fin (3 * n)) := by
      rw [Nat.card_fin]
      exact dvd_mul_right 3 n
    exact not_affine_of_two_primes_dvd Nat.prime_three hp hp3.symm h3_card hp_card
  have hg : ∃ g : cyclicShuffleGroup 3 n,
      g ≠ 1 ∧ MulAction.fixedPointRatio (cyclicShuffleGroup 3 n) (Fin (3 * n)) g = 1 / 3 := by
    let g : cyclicShuffleGroup 3 n := controlledCommutatorSub 3 n
    have hord : orderOf g = residualPart 3 n := orderOf_controlledCommutatorSub (by decide) hn1 ht
    have hg1 : g ≠ 1 := fun h1 ↦ by
      rw [h1, orderOf_one] at hord
      omega
    have hfpr : MulAction.fixedPointRatio (cyclicShuffleGroup 3 n) (Fin (3 * n)) g = 1 / 3 := by
      rw [fixedPointRatio_controlledCommutator (by decide) hn1 ht]
      norm_num
    exact ⟨g, hg1, hfpr⟩
  have hh : Even (Nat.card (Fin (3 * n))) →
      ∃ h : cyclicShuffleGroup 3 n,
        orderOf h = 2 ∧
        MulAction.fixedPointRatio (cyclicShuffleGroup 3 n) (Fin (3 * n)) h = 1 / 3 :=
    fun heven ↦ by
      rw [Nat.card_fin] at heven
      have heven_n : Even n := (Nat.even_mul.mp heven).resolve_left (by decide)
      have heven_mul : Even (3 ^ residualExp 3 n * residualPart 3 n) := by
        rwa [pow_residualExp_mul_residualPart]
      have hodd_pow : Odd (3 ^ residualExp 3 n) := (by decide : Odd (3 : ℕ)).pow
      have heven_t : Even (residualPart 3 n) :=
        (Nat.even_mul.mp heven_mul).resolve_left (Nat.not_even_iff_odd.mpr hodd_pow)
      have h2_dvd : 2 ∣ residualPart 3 n := even_iff_two_dvd.mp heven_t
      let h : cyclicShuffleGroup 3 n := controlledCommutatorSub 3 n ^ (residualPart 3 n / 2)
      have hord : orderOf h = 2 :=
        orderOf_controlledCommutatorSub_pow_div (by decide) hn1 ht Nat.prime_two h2_dvd
      have hfpr :
          MulAction.fixedPointRatio (cyclicShuffleGroup 3 n) (Fin (3 * n)) h = 1 / 3 := by
        rw [fixedPointRatio_controlledCommutator_pow_div (by decide) hn1 ht Nat.prime_two h2_dvd]
        norm_num
      exact ⟨h, hord, hfpr⟩
  exact alt_le_of_le_range (alternatingGroup_le_of_large_degree_fpr hdeg h2 hnotAff hg hh)

/-! ### 5. Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for Proposition 8.1 (`n = 5`, $p = 5$ branch):
`alternatingGroup (Fin (3 * 5)) ≤ cyclicShuffleGroup 3 5`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_three_five :
    alternatingGroup (Fin (3 * 5)) ≤ cyclicShuffleGroup 3 5 := by
  have ht : residualPart 3 5 = 5 :=
    (residualExp_eq_and_residualPart_eq_of_eq_pow_mul (by decide) (by norm_num : 5 = 3 ^ 0 * 5)
      (by decide)).2
  refine alternatingGroup_le_three_piles_of_not_pow_two (by decide) (by rw [ht]; decide) ?_
  rintro ⟨a, ha⟩
  rw [ht] at ha
  match a with
  | 0 | 1 | 2 => norm_num at ha
  | a + 3 =>
    have h8 : 2 ^ 3 ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Non-vacuity witness for Proposition 8.1 (`n = 11`, $p = 11$ branch):
`alternatingGroup (Fin (3 * 11)) ≤ cyclicShuffleGroup 3 11`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_three_eleven :
    alternatingGroup (Fin (3 * 11)) ≤ cyclicShuffleGroup 3 11 := by
  have ht : residualPart 3 11 = 11 :=
    (residualExp_eq_and_residualPart_eq_of_eq_pow_mul (by decide) (by norm_num : 11 = 3 ^ 0 * 11)
      (by decide)).2
  refine alternatingGroup_le_three_piles_of_not_pow_two (by decide) (by rw [ht]; decide) ?_
  rintro ⟨a, ha⟩
  rw [ht] at ha
  match a with
  | 0 | 1 | 2 | 3 => norm_num at ha
  | a + 4 =>
    have h16 : 2 ^ 4 ≤ 2 ^ (a + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Non-vacuity witness for Corollary 8.4 (`n = 96`, where `residualPart 3 96 = 2 ^ 5` and
`Even (3 * 96)`, exercising the involution branch of Proposition 8.3):
`alternatingGroup (Fin (3 * 96)) ≤ cyclicShuffleGroup 3 96`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_three_ninety_six :
    alternatingGroup (Fin (3 * 96)) ≤ cyclicShuffleGroup 3 96 := by
  refine alternatingGroup_le_three_piles_of_gt_92 (by decide) fun f h ↦ ?_
  match f with
  | 0 | 1 | 2 | 3 | 4 => norm_num at h
  | f + 5 =>
    have h243 : 3 ^ 5 ≤ 3 ^ (f + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Non-vacuity witness for Corollary 8.4 (`n = 100`):
`alternatingGroup (Fin (3 * 100)) ≤ cyclicShuffleGroup 3 100`. -/
theorem alternatingGroup_le_cyclicShuffleGroup_three_hundred :
    alternatingGroup (Fin (3 * 100)) ≤ cyclicShuffleGroup 3 100 := by
  refine alternatingGroup_le_three_piles_of_gt_92 (by decide) fun f h ↦ ?_
  match f with
  | 0 | 1 | 2 | 3 | 4 => norm_num at h
  | f + 5 =>
    have h243 : 3 ^ 5 ≤ 3 ^ (f + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end Papers.arxiv_2608_12526
