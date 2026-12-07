# Galois Theory for Finite Fields (`arXiv:2604.08640v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Askold Khovanskii, *"Galois theory for finite fields"* (`arXiv:2604.08640v1`).

## Formalization Notes

**Paper:** Askold Khovanskii, *Galois theory for finite fields*, `arXiv:2604.08640v1` (submitted 2026-04-09).

Below we record two minor typographical discrepancies in compiled statements of `arXiv:2604.08640v1` (along with their Lean counterexamples and amended statements), followed by brief notation notes made explicit during formalization.

---

### 1. Statement Discrepancies with Formalized Counterexamples

#### 1.1 Section 2, Item 4 (`Galois_theory_for_finite_fields.tex`, line 81) — Frobenius Iterate Exponent $\Phi^n$ vs. $\Phi^q$

- **Compiled source statement (`arXiv:2604.08640v1`, Section 2, item 4, line 81):**
  For $q = p^n$ and Frobenius homomorphism $\Phi(x) = x^p$ on a field $K$ of characteristic $p$, the first clause writes that $\mathbb{F}_q$ belongs to $K$ if and only if the $q$-th power $\Phi^q : K \to K$ has $q = p^n$ fixed points, while the second clause of the same sentence states that $\mathbb{F}_q \subset K$ equals the set of fixed points of $\Phi^n$.
- **Mathematical note:**
  Because $\Phi(x) = x^p$, the $n$-fold iterate satisfies $\Phi^n(x) = x^{p^n} = x^q$, whereas the $q$-fold iterate satisfies $\Phi^q(x) = x^{p^q}$. On the finite field $K = \mathbb{F}_4$ (`GaloisField 2 2`) with $p = 2$ and $n = 1$ ($q = 2^1 = 2$), $K$ has characteristic $2$ and contains $\mathbb{F}_2$, yet $\Phi^q = \Phi^2$ acts as $x \mapsto x^4 = x$ and therefore fixes all $4 \neq 2$ elements of $\mathbb{F}_4$.
- **Lean counterexample (`Papers/arxiv_2604_08640/FiniteExtensions.lean`):**
  `FiniteField.iterate_frobenius_pow_card_counterexample` proves on `GaloisField 2 2` ($p = 2$, $n = 1$, $q = 2$) that a subfield isomorphic to `GaloisField 2 1` exists while `{x : GaloisField 2 2 | (frobenius (GaloisField 2 2) 2)^[2 ^ 1] x = x}.ncard = 4 ≠ 2 ^ 1`.
- **Lean amended statements (`Papers/arxiv_2604_08640/FiniteExtensions.lean`):**
  `FiniteField.exists_subfield_ringEquiv_galoisField_iff_iterate_frobenius` and `FiniteField.subfield_coe_eq_setOf_iterate_frobenius_eq` establish the characterization using the $n$-fold iterate `(frobenius K p)^[n]` (matching the second clause of line 81 and Section 8, Theorem 8.1(3), line 321).

#### 1.2 Section 5, Lemma 5.4(2) (`Galois_theory_for_finite_fields.tex`, line 188) — Missing `1 +` Summand Modulo $2^{k+3}$

- **Compiled source statement (`arXiv:2604.08640v1`, Section 5, Lemma 5.4(2), line 188):**
  *"If $a \equiv \pm 3 \bmod 8$, then for any $k \geq 1$ we have $a^{2^k} \equiv 2^{k+2} \bmod 2^{k+3}$."*
- **Mathematical note:**
  The proof immediately following on line 198 derives and proves the intended congruence $a^{2^k} \equiv 1 + 2^{k+2} \pmod{2^{k+3}}$ (which is then used in Theorem 5.5, line 207, to conclude that $3 \bmod 2^n$ has multiplicative order $2^{n-2}$). Without the leading `1 +` term, $a^{2^k}$ is odd for every $a \equiv \pm 3 \pmod 8$ while $2^{k+2}$ is even for every $k \geq 1$; in particular, at $a = 3$ and $k = 1$, $3^{2^1} = 9 \not\equiv 8 \pmod{16}$.
- **Lean counterexamples (`Papers/arxiv_2604_08640/ModularUnits.lean`):**
  `Int.not_three_pow_two_pow_one_modEq_two_pow` (at $a = 3$, $k = 1$) and `Int.not_pow_two_pow_modEq_two_pow_of_modEq_three_or_neg_three` (for all $a \equiv \pm 3 \pmod 8$ and $k \geq 1$).
- **Lean amended statement (`Papers/arxiv_2604_08640/ModularUnits.lean`):**
  `Int.pow_two_pow_modEq_one_add_of_modEq_three_or_neg_three` proves $a^{2^k} \equiv 1 + 2^{k+2} \pmod{2^{k+3}}$ for all $a \equiv \pm 3 \pmod 8$ and $k \geq 1$.

---

### 2. Routine Typographical and Formalization Notes

- **Section 3, Corollary 3.4 (line 112):** For the prime factorization $n = p_1^{k_1} \cdots p_m^{k_m}$, the displayed product $\prod_{1 \leq i \leq n} p_i^{m_i - 1}(p_i - 1)$ writes upper index $n$ and exponent $m_i - 1$ in place of $m$ and $k_i - 1$; `ZMod.natCard_units_eq_prod_prime_pow` formalizes the intended Euler totient formula $\prod_{i : \mathrm{Fin}\, m} p_i^{k_i - 1}(p_i - 1)$.
- **Positive natural-number convention:** Throughout the paper, *"natural number"* denotes a positive integer ($\mathbb{N}_{>0}$, e.g. for cyclic group orders, roots of unity $K^*_n$, Frobenius fixed-point bounds $p^k$, and Galois field degrees $\mathbb{F}_{p^n}$); positivity hypotheses (`0 < k`, `[NeZero n]`) are made explicit where Lean's `ℕ` includes `0`.

## Source & Attribution

- **Title:** Galois theory for finite fields
- **Author:** Askold Khovanskii
- **Copyright:** Copyright © 2026 Askold Khovanskii, retained under CC BY 4.0.
- **Source:** https://arxiv.org/abs/2604.08640 (formalized version: `arXiv:2604.08640v1`, submitted 2026-04-09, `math.NT`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original preprint is licensed under CC BY 4.0 without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2604_08640.lean` and `Papers/arxiv_2604_08640/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and proving its mathematical definitions, lemmas, corollaries, and theorems in Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

Every definition, lemma, corollary, and theorem across all mathematical sections (Sections 2–11) of `arXiv:2604.08640v1` — including the general Galois theory results stated without proof in Section 11 — is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms. All public declarations live inside `namespace Papers.arxiv_2604_08640`. Two minor typographical slips in compiled statements (Section 2 item 4 and Section 5 Lemma 5.4(2)) are accompanied by compiling Lean counterexamples and amended theorems; see `## Formalization Notes` for details.

## Section-to-Module Mapping

| Paper Section (`arXiv:2604.08640v1`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2: Preliminaries on finite fields | `Papers/arxiv_2604_08640/FiniteExtensions.lean` | Prime characteristic $p$, degree $n$, cardinality $p^n$, and `GaloisField p n` isomorphism (`FiniteField.exists_prime_charP_and_algEquiv_galoisField`); subfield root characterization for $X^{p^n} - X$ (`FiniteField.exists_subfield_ringEquiv_galoisField_iff`); Frobenius injectivity/surjectivity and $n$-th iterate fixed-point characterization (`FiniteField.exists_subfield_ringEquiv_galoisField_iff_iterate_frobenius`). |
| Section 3: Around Chinese Remainder Theorem | `Papers/arxiv_2604_08640/ModularUnits.lean` | Kernel identity $\ker \pi = (\prod_i m_i)\mathbb{Z}$ (`ZMod.ker_piCastRingHom_eq_span_prod`), ring CRT (`ZMod.prodRingEquivPi`), unit-group CRT (`ZMod.unitsProdMulEquivPi`), Euler totient product formula (`ZMod.natCard_units_eq_prod_prime_pow`), and additive cyclic CRT (`ZMod.prodAddEquivPi`). |
| Section 4: Multiplicative group of roots of unity | `Papers/arxiv_2604_08640/ModularUnits.lean` | Cyclicity and uniqueness of order-$k$ subgroups of cyclic groups (`IsCyclic.subgroup_isCyclic`, `ZMod.existsUnique_addSubgroup_natCard_eq_and_coe`), subgroup uniqueness criterion for finite cyclic commutative groups (`IsCyclic.iff_atMost_one_cyclic_subgroup_of_natCard`), and cyclicity of `rootsOfUnity n K` in any field $K$ (`Field.rootsOfUnity_isCyclic_and_coe_eq`). |
| Section 5: Multiplicative group $U(p^n)$ | `Papers/arxiv_2604_08640/ModularUnits.lean` | Order $p^{n-1}$ of $1 + p \bmod p^n$ and cyclicity of $\ker \pi_1$ and $(\mathbb{Z}/p^n\mathbb{Z})^\times$ for odd primes $p$ (`ZMod.mem_ker_and_orderOf_oneAddPrimeUnit`, `ZMod.isCyclic_and_natCard_ker_unitsPowCastHom`, `ZMod.isCyclic_units_prime_pow`); dyadic $2^k$-power congruences and $(\mathbb{Z}/2^n\mathbb{Z})^\times \simeq \mathbb{Z}/2^{n-2}\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ for $n > 2$, plus $n = 1, 2$ (`ZMod.unitsTwoPowMulEquiv`, `ZMod.unitsFourMulEquiv`, `ZMod.subsingleton_and_natCard_units_two`). |
| Section 6: Multiplicative group of finite field | `Papers/arxiv_2604_08640/FiniteExtensions.lean` | Cyclicity of $\mathbb{F}_q^\times$ of order $q - 1$ (`GaloisField.isCyclic_units_and_natCard`), positive-power generator (`FiniteField.exists_pow_generator`), single-element generation of tuples in cyclic groups (`IsCyclic.exists_prod_zpow_generates_tuple`) and of $\mathbb{Z}_p(m_1, \dots, m_n)$ (`FiniteField.exists_prod_pow_adjoin_eq`), divisibility $a^s - 1 \mid a^t - 1 \iff s \mid t$ (`Int.pow_sub_one_dvd_pow_sub_one_iff`), and subfield criterion $k \mid n$ (`GaloisField.exists_subfield_ringEquiv_iff_dvd`). |
| Section 7: Finite extensions of finite fields and their degrees | `Papers/arxiv_2604_08640/FiniteExtensions.lean` | Existence, $K$-algebra uniqueness, splitting-field description for $X^{q^n} - X$, and cardinality $q^n = p^{sn}$ of degree-$n$ extensions (`FiniteField.finrank_extension_eq`, `FiniteField.nonempty_algEquiv_of_finrank_eq`, `FiniteField.nonempty_algEquiv_of_isSplittingField_X_pow_sub_X`, `FiniteField.natCard_and_algEquiv_galoisField_of_finrank_eq`), and unique intermediate fields of each divisor degree $k \mid n$ (`FiniteField.existsUnique_intermediateField_of_finrank_dvd`). |
| Section 8: Automorphisms of finite fields | `Papers/arxiv_2604_08640/Automorphisms.lean` | Absolute Frobenius automorphism `FiniteField.frobeniusRingEquiv`, fixed-point bound $\leq p^k$ and exact subfield criterion $p^k \iff k \mid n$ (`FiniteField.ncard_fixedPoints_iterate_frobenius_eq_iff_dvd`, `FiniteField.fixedPoints_iterate_frobenius_subfield`), bound $\leq n$ on automorphism sets (`FiniteField.ncard_set_ringAut_le`), and cyclicity of $\mathrm{Aut}(\mathbb{F}_{p^n}) = \langle \Phi \rangle$ of order $n$ (`FiniteField.isCyclic_ringAut_and_zpowers_frobeniusRingEquiv`). |
| Section 9: Galois group of an extension of a finite field | `Papers/arxiv_2604_08640/GeneralGalois.lean`, `Papers/arxiv_2604_08640/FiniteGalois.lean` | Fixed-field normality predicate `Algebra.IsFixedFieldNormal` and canonical automorphism subgroup `Algebra.fixedAutSubgroup`; unconditional normality, uniqueness of $G(F, K)$, and cyclic generation by $\Phi$ over $\mathbb{Z}_p$ (`FiniteField.isFixedFieldNormal_zmod_and_fixedAutSubgroup`) and by $\Phi^s$ of order $n$ over $\mathbb{F}_{p^s}$ (`FiniteField.isFixedFieldNormal_and_fixedAutSubgroup_eq_zpowers_frobenius_pow`). |
| Section 10: Galois correspondence for finite extension of finite field | `Papers/arxiv_2604_08640/FiniteGalois.lean` | Unique intermediate field of top degree $m$ and base degree $k$ (`FiniteField.existsUnique_intermediateField_finrank_right_eq`), unique order-$m$ cyclic subgroup with order-$k$ cyclic quotient (`FiniteField.existsUnique_cyclic_subgroup_gal_and_quotient`), Galois correspondence bijection and quotient fixed-field theorem (`FiniteField.galoisCorrespondence_bijection_and_quotient_fixedField`), and degree-$6$ witness over $\mathbb{F}_4$ (`FiniteField.witness_galoisField_two_two_extension_six`). |
| Section 11: Galois theory | `Papers/arxiv_2604_08640/GeneralGalois.lean` | `IntermediateField.IsPrimitiveElement` and the Primitive Element Theorem (`IntermediateField.exists_isPrimitiveElement`); equivalence of fixed-field normality with separable splitting fields and uniqueness of $G(F, K)$ (`Algebra.isFixedFieldNormal_iff_isSeparable_and_exists_isSplittingField`, `Algebra.existsUnique_subgroup_fixed_eq_range`); the general Galois correspondence and quotient Galois group isomorphisms (`Algebra.IsFixedFieldNormal.intermediateFieldEquivSubgroup`, `Algebra.IsFixedFieldNormal.isFixedFieldNormal_intermediateField_iff_normal`, `Algebra.IsFixedFieldNormal.quotientFixingSubgroupMulEquivGal`); and non-abelian $S_3$ degree-$6$ witnesses over $\mathbb{Q}$ (`Algebra.exists_nonnormal_and_normal_intermediateField_X_pow_three_sub_two`). |

## Umbrella Entrypoint

- [`Papers/arxiv_2604_08640.lean`](Papers/arxiv_2604_08640/) (`Papers.arxiv_2604_08640`)
