# Two Questions on $G$-Harmonic Tuples

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Murali Menon, *Two Questions on $G$-Harmonic Tuples* (`arXiv:2608.15873`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axiom assumptions.

## Source & Attribution

- **Title**: *Two Questions on $G$-Harmonic Tuples*
- **Author(s)**: Murali Menon
- **Copyright**: Copyright © 2026 Murali Menon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15873 (`arXiv:2608.15873v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, corollary, concrete counterexample table entry, and sharpness claim in the compiled preprint (`arXiv:2608.15873`) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2608_15873`:

1. **$G$-harmonic and $\mathbb{Z}$-harmonic tuples (`Preliminaries.lean`)**:
   - `IsGHarmonic` for arbitrary groups $G$ via pairwise disjoint left cosets of finite-index subgroups, and `IsZHarmonic` / `IsZHarmonicWitness` via pairwise incongruence modulo $\gcd(a_i, a_j)$, together with the equivalence with pairwise disjoint additive residue classes $r_i + a_i \mathbb{Z}$ and with `IsGHarmonic (Multiplicative ℤ)`.
   - Reduction from an arbitrary group $G$ to the finite quotient $G / \bigcap_i \mathrm{core}_G(U_i)$ (`normalCoreInf`), preserving subgroup indices, finite intersection indices, $\alpha(U_i, U_j)$, and pairwise coset disjointness.
   - Intersection parameter $\alpha(U, V) = [G : U \cap V] / \mathrm{lcm}([G : U], [G : V])$ (`subgroupAlpha`), product-set cardinality formulas $|U V| \cdot \gcd([G : U], [G : V]) = |G| \cdot \alpha(U, V)$, and modular residue obstructions (`not_isZHarmonic_of_three_six_gcd_two_gcd_three`, `not_isZHarmonic_of_four_six_gcd_two`, and `not_isZHarmonic_six_six_ten_twelve_fifteen`).

2. **Resolution of Ginosar's Question 1 and coset partition of $A_5$ (`QuestionOne.lean`)**:
   - Explicit subgroups $D \simeq D_{10}$ (index $6$), $T \simeq S_3$ (index $10$), and $V \simeq C_2 \times C_2$ (index $15$) inside `alternatingGroup (Fin 5)` and five pairwise disjoint left cosets of union cardinality $40$ realizing $(6, 6, 6, 10, 15)$, establishing `isGHarmonic_and_not_isZHarmonic_six_six_six_ten_fifteen`.
   - Extension by four additional left cosets of indices $15, 15, 10, 10$ to a disjoint left-coset covering (`Subgroup.IsDisjointLeftCosetCover`) of `alternatingGroup (Fin 5)` with index multiset $\{6, 6, 6, 10, 10, 10, 15, 15, 15\}$, proving `isGHarmonic_and_not_isZHarmonic_six_six_six_ten_ten_ten_fifteen_fifteen_fifteen`.
   - Consequences and sharpness: $\mathbb{Z}$-harmonicity of all five $4$-subtuples of $(6, 6, 6, 10, 15)$, reciprocal index sums $2/3$ and $1$, and index multiplicity $(6^3, 10^3, 15^3)$.

3. **Impossibility of the Margolis–Schnabel length-$5$ family (`Impossibility.lean`)**:
   - Unconditional proof of Lemma 4.6 of Margolis–Schnabel (`margolis_schnabel_lemma_4_6`) under standard Lean axioms.
   - Triple-subgroup impossibility (`not_subgroupAlpha_three_one_one`) for $[G : U_j] = 6 r_j$ ($j \in \{3, 4, 5\}$) with $r_3, r_4, r_5$ pairwise coprime and $3 \nmid r_3 r_4 r_5$, paired with non-abelian hypothesis-inhabitation and $3 \mid r_3 r_4 r_5$ sharpness witnesses.
   - Main impossibility theorem (`not_isGHarmonic_three_three_six_six_six`): for every group $G$ and pairwise coprime positive integers $r_1, \ldots, r_5$ with $r_1, r_2$ odd, $(3 r_1, 3 r_2, 6 r_3, 6 r_4, 6 r_5)$ is not $G$-harmonic.

4. **Further counterexamples in $A_5$ and $C_2 \times S_4$ (`FurtherExamples.lean`)**:
   - Explicit $A_5$-harmonic and non-$\mathbb{Z}$-harmonic realizations of $(6, 6, 6, 15, 20)$ and $(6, 6, 10, 12, 15)$ in `alternatingGroup (Fin 5)`.
   - Construction of the non-simple order-$48$ group $C_2 \times S_4$ both as `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` and as the explicit subgroup $\langle (1\,2) \rangle \times \mathrm{Sym}\{3, 4, 5, 6\} \le S_6$ (`c2ProdSymFourInS6`), proving their multiplicative equivalence, non-simplicity, and the $G$-harmonicity and non-$\mathbb{Z}$-harmonicity of $(4, 6, 6, 6, 6)$ and $(6, 6, 6, 6, 16)$.

## Section-to-Module Mapping

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction, definitions) | `Papers/arxiv_2608_15873/Preliminaries.lean` | `IsGHarmonic`, `IsZHarmonicWitness`, `IsZHarmonic`, `isZHarmonic_iff_isGHarmonic_multiplicative_int` |
| Section 1 (Lemma 1.1, Margolis–Schnabel) | `Papers/arxiv_2608_15873/Impossibility.lean` | `margolis_schnabel_lemma_4_6` |
| Section 2 (Preliminaries & Lemma 2.1) | `Papers/arxiv_2608_15873/Preliminaries.lean` | `normalCoreInf`, `subgroupAlpha`, `natCard_mul_subgroup_mul_gcd_index`, `not_isZHarmonic_of_three_six_gcd_two_gcd_three`, `not_isZHarmonic_of_four_six_gcd_two` |
| Section 3 & Appendix A (Theorem 3.1 & Corollary 3.2) | `Papers/arxiv_2608_15873/QuestionOne.lean` | `isGHarmonic_and_not_isZHarmonic_six_six_six_ten_fifteen`, `isDisjointLeftCosetCover_a5Nine`, `isGHarmonic_and_not_isZHarmonic_six_six_six_ten_ten_ten_fifteen_fifteen_fifteen` |
| Section 4 (Proposition 4.1 & Theorem 4.2) | `Papers/arxiv_2608_15873/Impossibility.lean` | `not_subgroupAlpha_three_one_one`, `not_isGHarmonic_ms46_pattern`, `not_isGHarmonic_three_three_six_six_six` |
| Section 5 (Further examples in $A_5$ and $C_2 \times S_4$) | `Papers/arxiv_2608_15873/FurtherExamples.lean` | `isGHarmonic_and_not_isZHarmonic_six_six_six_fifteen_twenty`, `isGHarmonic_and_not_isZHarmonic_six_six_ten_twelve_fifteen`, `isGHarmonic_and_not_isZHarmonic_four_six_six_six_six`, `isGHarmonic_and_not_isZHarmonic_six_six_six_six_sixteen` |
| Section 6 (Consequences, sharpness & densities) | `Papers/arxiv_2608_15873/Preliminaries.lean`, `Papers/arxiv_2608_15873/QuestionOne.lean` | `isZHarmonic_succAbove_six_six_six_ten_fifteen`, `isGHarmonic_and_not_isZHarmonic_and_forall_succAbove_isZHarmonic`, `sum_inv_six_six_six_ten_fifteen`, `sum_inv_six_six_six_ten_ten_ten_fifteen_fifteen_fifteen`, `not_injective_index_a5NineSubgroup` |
| Paper umbrella | `Papers/arxiv_2608_15873.lean` | Re-exports all modules |
