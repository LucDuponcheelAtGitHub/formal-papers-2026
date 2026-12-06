module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. S. Atabekyan, "Regular automorphisms of periodic p'-groups need not be splitting",
arXiv:2610.15360v1 (2026-10-31), https://arxiv.org/abs/2610.15360v1. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_15360.Centralizers
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Main Theorem and Negative Answer to Mazurov's Question (`arXiv:2610.15360v1`, §§1, 6)

This module proves the main theorem and corollary of V. S. Atabekyan, *Regular automorphisms of
periodic $p'$-groups need not be splitting* (`arXiv:2610.15360v1`, 2026-10-31), combining the
structural properties of $\langle a \rangle_p \bigcirc^q \langle b \rangle_q$ from
`Papers.arxiv_2610_15360.Properties` with the centralizer and inner-automorphism results from
`Papers.arxiv_2610_15360.Centralizers` (which apply the Ivanov–Ol'shanskii centralizer theorem
`Monoid.CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct`).

## Main declarations

- `Papers.arxiv_2610_15360.regular_automorphism_not_splitting`: for any distinct primes $p \ge 3$
  and $q > 10^{10}$, there exists a two-generated periodic group $G$ of exponent $pq$ whose
  generator $a$ has order $p$ and whose normal closure $\langle b \rangle^G$ is periodic of
  exponent $q$ on which $i_a$ acts as a fixed-point-free automorphism of order $p$ that is not a
  splitting automorphism of period $p$ (`\label{th}`).
- `Papers.arxiv_2610_15360.normalClosureB_counterexample_mazurov`: concrete formulation on
  `normalClosureB p q` and `innerARestrict p q`, showing `normalClosureB p q` is a periodic
  $p'$-group of exponent $q$ carrying a regular non-splitting automorphism of order $p$.
- `Papers.arxiv_2610_15360.mazurov_problem_negative_answer`: for every prime $p \ge 3$, there
  exists a periodic $p'$-group of prime exponent $q \neq p$ admitting a fixed-point-free
  automorphism of order $p$ that is not splitting of period $p$.
- `Papers.arxiv_2610_15360.infinite_normalClosureB`,
  `Papers.arxiv_2610_15360.infinite_strictlyBurnsidePair`: deduced infiniteness of both
  `normalClosureB p q` and `StrictlyBurnsidePair p q` via the finite-group equivalence.
- `Papers.arxiv_2610_15360.exists_admissible_primes_nontrivial`,
  `Papers.arxiv_2610_15360.exists_witness_regular_automorphism_not_splitting`: concrete
  intended-domain inhabitation checks at $p = 3$.

## Source correspondence

- `arXiv:2610.15360v1` (2026-10-31):
  - Theorem `\ref{th}` and Section 6 (`\label{p6}`): `regular_automorphism_not_splitting`.
  - Section 6 (`\label{p6}`, lines 199–200) and Abstract (Mazurov's Problem 17.71(b)):
    `normalClosureB_counterexample_mazurov`, `mazurov_problem_negative_answer`.
  - Section 1 (infinite periodic contrast): `infinite_normalClosureB`,
    `infinite_strictlyBurnsidePair`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_15360

open scoped Papers.arxiv_2610_15360

/-- For any two distinct primes $p \ge 3$ and $q > 10^{10}$, there exists a two-generated periodic
group $G = \langle a, b \rangle$ of exponent $pq$ such that $a$ has order $p$, the normal closure
$\langle b \rangle^G$ is periodic of exponent $q$, and the inner conjugation automorphism $i_a$ acts
on $\langle b \rangle^G$ as a fixed-point-free automorphism of order $p$ that is not a splitting
automorphism of period $p$. -/
theorem regular_automorphism_not_splitting {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq10 : 10 ^ 10 < q) (hpq : p ≠ q) :
    ∃ (G : Type) (_ : Group G) (a b : G),
      Subgroup.closure {a, b} = ⊤ ∧
      IsMulTorsion G ∧
      Monoid.exponent G = p * q ∧
      orderOf a = p ∧
      IsMulTorsion ↥(Subgroup.normalClosure {b}) ∧
      Monoid.exponent ↥(Subgroup.normalClosure {b}) = q ∧
      orderOf (MulAut.conjNormal a⁻¹ : MulAut ↥(Subgroup.normalClosure {b})) = p ∧
      MonoidHom.FixedPointFree
        ((MulAut.conjNormal a⁻¹ : MulAut ↥(Subgroup.normalClosure {b})) :
          ↥(Subgroup.normalClosure {b}) →* ↥(Subgroup.normalClosure {b})) ∧
      ¬ PaperLib.MulAut.IsSplitting
          (MulAut.conjNormal a⁻¹ : MulAut ↥(Subgroup.normalClosure {b})) p := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hreg := innerARestrict_regular_and_orderOf hp_odd (by omega) hq_odd hq10
  refine ⟨StrictlyBurnsidePair p q, inferInstance, elemA p q, elemB p q,
    closure_elemA_elemB p q,
    isMulTorsion_strictlyBurnsidePair hp.pos hq.pos,
    exponent_strictlyBurnsidePair hp hq hpq,
    orderOf_elemA p q,
    isMulTorsion_normalClosureB p hq.pos,
    exponent_normalClosureB p hq.pos,
    hreg.2, hreg.1,
    innerARestrict_not_isSplitting hp hq hpq⟩

/-- Concrete counterexample on the normal closure `normalClosureB p q` and the restricted inner
automorphism `innerARestrict p q`: for distinct primes $p \ge 3$ and $q > 10^{10}$,
`normalClosureB p q` is a periodic $p'$-group of exponent $q$, while `innerARestrict p q` is a
fixed-point-free automorphism of order $p$ that is not splitting of period $p$. -/
theorem normalClosureB_counterexample_mazurov {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq10 : 10 ^ 10 < q) (hpq : p ≠ q) :
    PaperLib.Group.IsPPrimeGroup (normalClosureB p q) p ∧
      IsMulTorsion (normalClosureB p q) ∧
      Monoid.exponent (normalClosureB p q) = q ∧
      orderOf (innerARestrict p q) = p ∧
      MonoidHom.FixedPointFree
        ((innerARestrict p q : MulAut (normalClosureB p q)) :
          normalClosureB p q →* normalClosureB p q) ∧
      ¬ PaperLib.MulAut.IsSplitting (innerARestrict p q) p := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hreg := innerARestrict_regular_and_orderOf hp_odd (by omega) hq_odd hq10
  exact ⟨isPPrimeGroup_normalClosureB hp hq hpq,
    isMulTorsion_normalClosureB p hq.pos,
    exponent_normalClosureB p hq.pos,
    hreg.2,
    hreg.1,
    innerARestrict_not_isSplitting hp hq hpq⟩

/-- Negative answer to Mazurov's question (Kourovka Notebook Problem 17.71(b)): for every prime
$p \ge 3$, there exists a periodic $p'$-group $H$ of prime exponent $q \neq p$ admitting a
fixed-point-free automorphism of order $p$ that is not a splitting automorphism of period $p$. -/
theorem mazurov_problem_negative_answer {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ (H : Type) (_ : Group H) (φ : MulAut H),
      PaperLib.Group.IsPPrimeGroup H p ∧
      (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ Monoid.exponent H = q) ∧
      orderOf φ = p ∧
      MonoidHom.FixedPointFree (φ : H →* H) ∧
      ¬ PaperLib.MulAut.IsSplitting φ p := by
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max (p + 1) (10 ^ 10 + 1))
  have hq10 : 10 ^ 10 < q := by omega
  have hpq : p ≠ q := by omega
  have hcnt := normalClosureB_counterexample_mazurov hp hp3 hq hq10 hpq
  exact ⟨normalClosureB p q, inferInstance, innerARestrict p q,
    hcnt.1, ⟨q, hq, hpq.symm, hcnt.2.2.1⟩, hcnt.2.2.2⟩

/-- For distinct primes $p \ge 3$ and $q > 10^{10}$, the normal closure `normalClosureB p q` is
necessarily infinite, since on any finite periodic $p'$-group a fixed-point-free automorphism of
order $p$ would be splitting. -/
theorem infinite_normalClosureB {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq10 : 10 ^ 10 < q) (hpq : p ≠ q) :
    Infinite (normalClosureB p q) := by
  rw [← not_finite_iff_infinite]
  intro _
  have hcnt := normalClosureB_counterexample_mazurov hp hp3 hq hq10 hpq
  have hsplit :=
    (PaperLib.MulAut.isSplitting_iff_fixedPointFree_of_finite_of_isPPrimeGroup hcnt.1
      (innerARestrict_pow_p_eq_one p q)).mpr hcnt.2.2.2.2.1
  exact hcnt.2.2.2.2.2 hsplit

/-- For distinct primes $p \ge 3$ and $q > 10^{10}$, the ambient group `StrictlyBurnsidePair p q`
is infinite. -/
theorem infinite_strictlyBurnsidePair {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq10 : 10 ^ 10 < q) (hpq : p ≠ q) :
    Infinite (StrictlyBurnsidePair p q) :=
  have := infinite_normalClosureB hp hp3 hq hq10 hpq
  Infinite.of_injective (normalClosureB p q).subtype Subtype.coe_injective

/-- Concrete intended-domain witness (proved under standard Lean axioms) verifying that the
parameter constraints $p \ge 3$ and $q > 10^{10}$ distinct primes are jointly inhabited and yield
nontrivial groups `StrictlyBurnsidePair p q` and `normalClosureB p q`. -/
theorem exists_admissible_primes_nontrivial :
    ∃ p q : ℕ, p.Prime ∧ 3 ≤ p ∧ q.Prime ∧ 10 ^ 10 < q ∧ p ≠ q ∧
      Nontrivial (StrictlyBurnsidePair p q) ∧ Nontrivial (normalClosureB p q) := by
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (10 ^ 10 + 1)
  have hp : Nat.Prime 3 := by decide
  have hp3 : 3 ≤ 3 := le_rfl
  have hq10 : 10 ^ 10 < q := by omega
  have hpq : 3 ≠ q := by omega
  have hb_ne : elemB 3 q ≠ 1 := elemB_ne_one 3 (by omega)
  have hntG : Nontrivial (StrictlyBurnsidePair 3 q) := ⟨⟨elemB 3 q, 1, hb_ne⟩⟩
  have hntH : Nontrivial (normalClosureB 3 q) :=
    ⟨⟨⟨elemB 3 q, elemB_mem_normalClosureB 3 q⟩, 1, fun h ↦ hb_ne (congrArg Subtype.val h)⟩⟩
  exact ⟨3, q, hp, hp3, hq, hq10, hpq, hntG, hntH⟩

/-- Joint intended-domain witness instantiating the main theorem at $p = 3$ and a prime
$q > 10^{10}$, confirming non-vacuity of all hypotheses and conclusions together. -/
theorem exists_witness_regular_automorphism_not_splitting :
    ∃ (p q : ℕ) (G : Type) (_ : Group G) (a b : G),
      p.Prime ∧ 3 ≤ p ∧ q.Prime ∧ 10 ^ 10 < q ∧ p ≠ q ∧
      Nontrivial G ∧ Nontrivial ↥(Subgroup.normalClosure {b}) ∧
      Subgroup.closure {a, b} = ⊤ ∧
      IsMulTorsion G ∧
      Monoid.exponent G = p * q ∧
      orderOf a = p ∧
      IsMulTorsion ↥(Subgroup.normalClosure {b}) ∧
      Monoid.exponent ↥(Subgroup.normalClosure {b}) = q ∧
      orderOf (MulAut.conjNormal a⁻¹ : MulAut ↥(Subgroup.normalClosure {b})) = p ∧
      MonoidHom.FixedPointFree
        ((MulAut.conjNormal a⁻¹ : MulAut ↥(Subgroup.normalClosure {b})) :
          ↥(Subgroup.normalClosure {b}) →* ↥(Subgroup.normalClosure {b})) ∧
      ¬ PaperLib.MulAut.IsSplitting
          (MulAut.conjNormal a⁻¹ : MulAut ↥(Subgroup.normalClosure {b})) p := by
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (10 ^ 10 + 1)
  have hp : Nat.Prime 3 := by decide
  have hq10 : 10 ^ 10 < q := by omega
  have hpq : 3 ≠ q := by omega
  obtain ⟨G, hG, a, b, hcl, htG, hexpG, ha, htH, hexpH, hord, hfpf, hns⟩ :=
    regular_automorphism_not_splitting hp le_rfl hq hq10 hpq
  have ha_ne : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ha; omega
  have hb_ne : b ≠ 1 := by
    intro hb1
    have hbot : Subgroup.normalClosure ({b} : Set G) = ⊥ := by
      rw [hb1, Subgroup.normalClosure_eq_bot_iff]
    have hpos : 0 < Monoid.exponent ↥(Subgroup.normalClosure ({b} : Set G)) := by omega
    have hb_unit : ∀ x : ↥(Subgroup.normalClosure ({b} : Set G)), x = 1 := by
      intro x
      ext1
      exact Subgroup.mem_bot.mp (hbot ▸ x.2)
    have hq1 : Monoid.exponent ↥(Subgroup.normalClosure ({b} : Set G)) = 1 :=
      Nat.dvd_one.mp (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ by
        rw [hb_unit x, pow_one])
    omega
  refine ⟨3, q, G, hG, a, b, hp, le_rfl, hq, hq10, hpq, ⟨⟨a, 1, ha_ne⟩⟩,
    ⟨⟨⟨b, Subgroup.subset_normalClosure rfl⟩, 1, fun h ↦ hb_ne (congrArg Subtype.val h)⟩⟩,
    hcl, htG, hexpG, ha, htH, hexpH, hord, hfpf, hns⟩

end Papers.arxiv_2610_15360
