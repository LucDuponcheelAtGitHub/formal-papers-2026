# Formalization of `arXiv:2608.10035`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Marius Tărnăuceanu, *"Two new functions related to the sum of element orders of a finite group"* (`arXiv:2608.10035`, DOI `10.1142/s0219498828500314`).

## Scope

- **Completeness**: Every original definition, lemma, theorem, corollary, structural property, and concrete example in `paper.tex` is formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including Theorem 1.1, Corollary 1.2, Corollary 1.3, Lemma 2.1, Lemma 2.2, the unique-minimal-subgroup classification (footnote 2), the ZM-group subgroup lattice bijection and properties, the Section 2 examples $(C_p \times C_p, C_p \times 0)$, $(D_8, Z(D_8))$, and $(Q_8, Z(Q_8))$, and an exact analysis of footnote 1 (see [Formalization Notes](#formalization-notes)).
- **Omitted background results**: Cited background Theorems A (Amiri, Jafarian Amiri, and Isaacs, 2009 [1]) and B (M. Amiri, 2024 [3]) from the Introduction are not formalized, as they are background context unused in any of the paper's proofs.
- **Canonical carriers**: Built directly on `Monoid.elementOrderSum`, `Nat.cyclicElementOrderSum`, `Subgroup.relElementOrderSum`, `Subgroup.IsIsolated`, `Group.IsMetabelian`, `IsPGroup.existsUnique_subgroup_card_eq_prime_iff`, `SplitMetacyclicGroup`, `QuaternionGroup`, `DihedralGroup`, `IsZGroup`, and `TauCeti.IsFrobeniusComplement` / `TauCeti.frobeniusKernel`.

## Module Map

| Module | Contents | Source correspondence (`paper.tex`) |
| --- | --- | --- |
| [`Papers/arxiv_2608_10035.lean`](Papers/arxiv_2608_10035/) | Root export module for `Papers.arxiv_2608_10035` | Whole paper |
| [`Defs.lean`](Papers/arxiv_2608_10035/Defs.lean) | `relAvgElementOrder` ($o(G, H)$), `relQuadNormElementOrderSum` ($\psi''(G, H)$), `IsEqualOrderPair`, `IsCaminaPair`, `IsFrobeniusKernel`, `IsCyclicBreakingPoint`, eq. (3) isolation iff, Frobenius → Camina → EqualOrder bridge | Section 1 (lines 74, 90–91), Section 2 (lines 148–157, 202–204) |
| [`BreakingPoint.lean`](Papers/arxiv_2608_10035/BreakingPoint.lean) | Cyclic breaking point classification ($C_{p^n}$ for $n \ge 2$, $Q_{2^n}$ for $n \ge 3$), Lemma 2.2 (`lemma_2_2`), unique-minimal-subgroup classification (`existsUnique_isAtom_iff`), non-$p$-group exclusion | Section 2, Lemma 2.2 & footnote 2 (lines 195–208) |
| [`MainInequalities.lean`](Papers/arxiv_2608_10035/MainInequalities.lean) | Coset decomposition (eqs. (5)–(6)), Theorem 1.1 (`theorem_1_1` and component lemmas), Corollary 1.2 (`corollary_1_2` and general normal-subgroup bounds), examples $(C_p \times C_p, C_p \times 0)$, $(D_8, Z(D_8))$, $(Q_8, Z(Q_8))$, and metabelian witness $D_6$ | Section 1 (lines 79–100), Section 2 (lines 158, 212–267) |
| [`ZMGroups.lean`](Papers/arxiv_2608_10035/ZMGroups.lean) | `ZMGroup m n r` on `SplitMetacyclicGroup`, normal form $\alpha(x, y)$, `IsZGroup`, center $\langle b^d \rangle$, subgroup lattice bijection `subgroupLatticeEquiv`, coset union, cardinality, conjugacy, and cyclicity criteria | Section 1 (lines 102–127) |
| [`ZMSubgroups.lean`](Papers/arxiv_2608_10035/ZMSubgroups.lean) | Lemma 2.1 (`lemma_2_1`, 5-way `List.TFAE`), Corollary 1.3 (`corollary_1_3`, `corollary_1_3_bounds`, `corollary_1_3_lower_eq_iff`, `corollary_1_3_cyclicElementOrderSum`), footnote 1 prime-$n$ theorem, sharp prime-$m$ repair, counterexample $\mathrm{ZM}(3, 4, 2)$, and equality witness $\mathrm{ZM}(3, 2, 2)$ | Section 1 (lines 129–134), Section 2 (lines 162–191, 269–271) |

## Formalization Notes

One minor precision in footnote 1 of Corollary 1.3 (`paper.tex:133`) is documented below, with a counterexample (`Papers.arxiv_2608_10035.footnote_1_counterexample_prime_m` on $\mathrm{ZM}(3, 4, 2)$) and sharp repair (`Papers.arxiv_2608_10035.corollary_1_3_eq_of_prime_m_of_d_eq_n`).

Source: Marius Tărnăuceanu, *"Two new functions related to the sum of element orders of a finite group"*, `arXiv:2608.10035` (dated August 7, 2026; DOI `10.1142/s0219498828500314`), compiled source `paper.tex`.

### 1. Footnote 1 of Corollary 1.3 (`paper.tex:133`)

- **Compiled statement**: In Corollary 1.3, the lower bound $\psi(C_m) + m(\psi(C_n) - 1) \le \psi(\mathrm{ZM}(m, n, r))$ becomes an equality if and only if $d = n$ and $m_1 \nmid r^{n_1} - 1$ for all proper divisors $m_1$ of $m$ and $n_1$ of $n$, where $d$ is the multiplicative order of $r$ modulo $m$. Footnote 1 adds: *"Note that this happens, for example, when $m$ or $n$ are primes."*
- **Issue**: When $n$ is prime, the standing hypotheses $m > 1$, $\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$ force $d > 1$ and $d \mid n$, hence $d = n$, and $n$ has no non-trivial proper divisors $1 < n_1 < n$; thus equality always holds when $n$ is prime (`Papers.arxiv_2608_10035.corollary_1_3_eq_of_prime_n`). However, when $m$ is prime and $n$ is composite, the proper-divisor condition is vacuous, but $d = n$ need not hold.
- **Concrete counterexample**: Take $(m, n, r) = (3, 4, 2)$ in $\mathrm{ZM}(3, 4, 2)$ (order $12$). Here $m = 3$ is prime, $n = 4 > 1$, $\gcd(3, 4) = 1$, $\gcd(3, 2 - 1) = 1$, and $2^4 = 16 \equiv 1 \pmod 3$. Yet $2^2 = 4 \equiv 1 \pmod 3$, so $d = 2 \ne 4$, the element $b^2 a \notin \langle a \rangle$ satisfies $(b^2 a)^2 = a^2 \in \langle a \rangle \setminus \{1\}$, $\langle a \rangle$ is not isolated, and
  $$\psi(C_3) + 3(\psi(C_4) - 1) = 7 + 3(11 - 1) = 37 < 45 = \psi(\mathrm{ZM}(3, 4, 2)).$$
  Formalized in `Papers.arxiv_2608_10035.footnote_1_counterexample_prime_m` under standard Lean axioms.
- **Sharp repair**: When $m$ is prime, equality in Corollary 1.3 holds if and only if $d = n$ (proved in `Papers.arxiv_2608_10035.corollary_1_3_eq_of_prime_m_of_d_eq_n`). All main statements (Theorem 1.1, Corollaries 1.2 and 1.3, and Lemmas 2.1 and 2.2) hold as stated (with the paper's standing assumption that $H = \langle a \rangle$ is a proper non-trivial subgroup, i.e., $m > 1$ and $n > 1$, and "proper divisor" meaning non-trivial proper divisor $1 < m_1 < m$, $1 < n_1 < n$).

## Source & Attribution

- **Title**: *Two new functions related to the sum of element orders of a finite group*
- **Author(s)**: Marius Tărnăuceanu
- **Copyright**: Copyright © 2026 Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10035 (`arXiv:2608.10035v1`); DOI: https://doi.org/10.1142/s0219498828500314; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
