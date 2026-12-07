# Automorphisms of Finite Abelian Groups (`arXiv:2603.29299`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan McCulloch's paper *"An answer regarding automorphisms of finite abelian groups"* (`arXiv:2603.29299`, DOI: `10.1142/s0219498828500077`, *Journal of Algebra and Its Applications*).

## Formalization Notes

Source: Ryan McCulloch, *"An answer regarding automorphisms of finite abelian groups"* (`arXiv:2603.29299`, `An_Answer.tex`).

None.

## Source & Attribution

- **Title**: *An answer regarding automorphisms of finite abelian groups*
- **Author(s)**: Ryan McCulloch
- **Copyright**: Copyright © 2026 Ryan McCulloch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29299 (`arXiv:2603.29299v2`); DOI: https://doi.org/10.1142/s0219498828500077; Journal of Algebra and Its Applications (Rank #238)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

Every definition, proposition, and theorem in `An_Answer.tex` is formalized in Lean 4 and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Squarefree denominators (`theorem_one`, `theorem_one_nat`, `theorem_one_add`)**: If $r = a/b = |\mathrm{Aut}(G)|/|G|$ for a finite abelian group $G$ and coprime integers $a, b$, then $b$ is squarefree.
2. **Every power of $2$ is realized (`theorem_two`, `theorem_two_ulift`, `theorem_two_add`, `theorem_two_add_ulift`)**: For every $k \in \mathbb{N}$, there exists a finite abelian group $G$ with $|\mathrm{Aut}(G)|/|G| = 2^k$, exhibited through the four explicit families $\mathbb{Z}_{2^i} \times \mathbb{Z}_{2^{i+1}}$ ($i \ge 1$), $\mathbb{Z}_2 \times \mathbb{Z}_{2^i} \times \mathbb{Z}_{2^{i+1}}$ ($i \ge 2$), $\mathbb{Z}_2 \times \mathbb{Z}_3 \times \mathbb{Z}_9$, and $\mathbb{Z}_2 \times \mathbb{Z}_5 \times \mathbb{Z}_{25}$.
3. **No odd prime is realized (`theorem_three`, `theorem_three_ne_two`, `theorem_three_add`)**: No odd prime $p$ equals $|\mathrm{Aut}(G)|/|G|$ for any finite abelian group $G$.
4. **Negative answer to Kourovka #21.97 (`negative_answer_question`, `negative_answer_question_add`, `not_exists_aut_div_card_eq_one_div_four`)**: Not every positive rational number arises as $|\mathrm{Aut}(G)|/|G|$ for a finite abelian group $G$.
5. **Supporting structure theory**:
   - Hillar--Rhea automorphism order formula (`card_addAut_of_addEquiv_pi_zmod_prime_pow`, `card_mulAut_of_mulEquiv_pi_zmod_prime_pow`) and block-index equivalences.
   - Block-multiplicity normal form (`exists_block_normalForm_of_isAddPGroup`, `exists_block_normalForm_of_isPGroup`) and exact $p$-adic valuation exponent $v_p(|\mathrm{Aut}(G)|) = n(n-1)/2 + d + c$ (`factorization_card_addAut_block`, `padicValNat_card_addAut_block`, `largest_pow_dvd_card_mulAut_block`).
   - Complete five-case classification for nontrivial finite abelian $p$-groups (`prop_class_classification`, `pgroup_aut_div_card_cases`, `mulAut_div_card_num_den_of_isPGroup`).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2603_29299.lean` | Public umbrella importing all four modules |
| `Papers/arxiv_2603_29299/PGroupValuation.lean` | Group bridges, primary factorization, Hillar--Rhea formula, block normal form, exact $p$-adic valuation |
| `Papers/arxiv_2603_29299/PowersOfTwo.lean` | Explicit families realizing all powers of $2$ |
| `Papers/arxiv_2603_29299/PGroupClassification.lean` | Five-case $p$-group classification and reduced `num`/`den` bounds |
| `Papers/arxiv_2603_29299/MainTheorems.lean` | Squarefree denominator theorem, odd prime impossibility, negative answer to Kourovka #21.97, and non-vacuity witnesses |
| `## Formalization Notes` | Formalization notes (`None.`) |

## Scope and Formalization Notes

- **Axiom footprint**: All declarations rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Standing conventions**: The five-case $p$-group classification assumes `[Nontrivial G]` and `p.Prime`, matching the paper's decomposition $G \cong \mathbb{Z}_{p^{e_1}} \times \cdots \times \mathbb{Z}_{p^{e_n}}$ with $n \ge 1$.
- **Completeness of Theorem 3 proof**: The source proof of the odd-prime impossibility proposition omits the case of a single odd-prime primary factor ($n = 1$, $p_1 > 2$) in prose; `theorem_three_ne_two` proves that case directly as well via the $p$-group reduced denominator bound.
- **Future projects**: The two closing research problems in `An_Answer.tex` (classifying all rationals $|\mathrm{Aut}(G)|/|G|$ for finite abelian groups, and describing those for finite nilpotent groups) are open research directions not claimed as theorems in the paper.
