# Bicyclic Biskew Braces (`arXiv:2606.23004`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bicyclic biskew braces*
- **Author(s)**: Hal Simpson, Paul J. Truman
- **Copyright**: Copyright © 2026 Hal Simpson, Paul J. Truman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23004 (`arXiv:2606.23004v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free formalization of the compiled paper
`main.tex` (Sections 1–5), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

A finite skew left brace $(B, +, \circ)$ is **bicyclic** if both its additive group $(B, +)$ and
its multiplicative group $(B, \circ)$ are cyclic, and **biskew** if $(B, \circ, +)$ is also a skew
left brace. Following Simpson and Truman, the formalization establishes:

1. **Tools (`Tools.lean`)**: the holomorph regular-subgroup correspondence for bicyclic braces,
   mutual-normalization characterization of biskew braces via $\lambda_+(B), \lambda_\circ(B) \le
   \mathrm{Perm}(B)$, internal direct product and Sylow decomposition for finite skew braces with
   abelian additive and multiplicative groups, explicit arithmetic in
   $\mathrm{Hol}(\mathbb{Z}/n\mathbb{Z}) \cong (\mathbb{Z}/n\mathbb{Z}) \rtimes
   (\mathbb{Z}/n\mathbb{Z})^\times$, and the circle-operation brace
   `ZModCircleBrace n w hw` with $x \circ_w y = x + y + w x y$.
2. **Odd Prime Powers (`OddPrimePower.lean`)**: for an odd prime $p$ and $e \ge 1$, $p$-adic
   geometric sum congruences and valuations, characterization of the $p^{e - 1}$ cyclic regular
   subgroups of $\mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$, the
   $(\mathbb{Z}/p^e\mathbb{Z})^\times$-conjugacy criterion $v_p(s) = v_p(s')$, enumeration of the
   $e$ isomorphism classes of bicyclic braces of order $p^e$, and circle-brace realizations
   $(\mathbb{Z}/p^e\mathbb{Z}, +, \circ_w)$ for $1 \le v_p(w) \le e$.
3. **$2$-Power Orders (`TwoPower.lean`)**: $2$-adic geometric sum congruences and valuations
   (handling both `ℕ∞`-valued `emultiplicity` for arbitrary $t$ including $t = -1$ and `ℕ`-valued
   `padicValInt` for $t \ne -1$), uniqueness of bicyclic braces of orders $2$ and $4$, and for
   $e \ge 3$ the $e - 1$ isomorphism classes via $\langle (1, 5^{2^k}) \rangle$ and circle braces
   $(\mathbb{Z}/2^e\mathbb{Z}, +, \circ_w)$ for $2 \le v_2(w) \le e$.
4. **General Classification & Examples (`Classification.lean`)**: admissible divisors
   `IsAdmissibleDivisor n w` ($0 < w$, $w \mid n$, every prime $p \mid n$ satisfies $p \mid w$, and
   $4 \mid n \implies 4 \mid w$), Chinese Remainder Theorem splitting of `ZModCircleBrace`,
   bijective classification of bicyclic braces of order $n$ (`admissibleDivisorEquivBicyclicBraceIsoClass`),
   algebraic and left-regular normalizer biskew criteria ($w^2 = 0$ in $\mathbb{Z}/n\mathbb{Z}$,
   i.e., $n \mid w^2$), bijective classification of bicyclic biskew braces
   (`admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass`), odd squarefree uniqueness vs odd
   non-squarefree nontrivial biskew constructions, exact counts for $n = (p_1 \cdots p_r)^e$ ($e^r$
   bicyclic, $\lfloor (e + 2)/2 \rfloor^r$ biskew), and concrete benchmarks at $n = 7500$.

All definitions, lemmas, propositions, theorems, corollaries, and examples in Sections 1–5 of the
paper are formalized under standard Lean axioms.

## Module Structure & Source Correspondence

- `Papers/arxiv_2606_23004.lean`: package umbrella re-exporting all submodules.
- `Papers/arxiv_2606_23004/Tools.lean`: Section 2, shared holomorph
  arithmetic, isomorphism-class types, and `ZModCircleBrace`.
- `Papers/arxiv_2606_23004/OddPrimePower.lean`: Section 3.
- `Papers/arxiv_2606_23004/TwoPower.lean`: Section 4.
- `Papers/arxiv_2606_23004/Classification.lean`: Section 1 and Section 5.

| Source Statement | Paper Ref | Lean Declaration | Module | Fidelity |
| --- | --- | --- | --- | --- |
| Bicyclic / Biskew Brace Definitions | Sec. 1–2 | `IsBicyclicBrace`, `IsBiSkewBrace` | `Tools.lean` | Exact |
| Holomorph Regular-Subgroup Correspondence & Mutual Normalization | Sec. 2 | `isBiSkewBrace_iff_mutual_normalizer`, `isBiSkewBrace_iff_translationSubgroup_le_normalizer`, `bicyclicIsoClassEquivCyclicRegularConjClass` | `Tools.lean` | Exact |
| Internal Direct Product of Complementary Ideals | Lemma 2.1 | `internalDirectProductEquiv`, `nonempty_skewLeftBraceEquiv_prod_of_ideals` | `Tools.lean` | Exact |
| Sylow Decomposition of Abelian-Type Braces | Lemma 2.2 | `sylowAddIdeal`, `sylowDecompositionEquiv`, `nonempty_skewLeftBraceEquiv_pi_sylowAddIdeal` | `Tools.lean` | Exact |
| Odd Prime Geometric Congruences & Valuations | Lemma 3.1 | `geom_sum_modEq_odd_prime_pow`, `padicValInt_geom_sum_odd_prime`, `emultiplicity_geom_sum_odd_prime` | `OddPrimePower.lean` | Exact |
| Elements of Order $p^e$ in $\mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$ | Prop. 3.2 | `orderOf_eq_odd_prime_pow_iff` | `OddPrimePower.lean` | Exact |
| Regularity of Cyclic Subgroups of Order $p^e$ | Prop. 3.3 | `isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow` | `OddPrimePower.lean` | Exact |
| $p^{e-1}$ Cyclic Regular Subgroups $\langle (1, q^s) \rangle$ | Cor. 3.4 | `isCyclic_and_isRegularSubgroup_odd_prime_pow_iff`, `natCard_cyclic_regularSubgroup_odd_prime_pow` | `OddPrimePower.lean` | Exact |
| Odd Prime Conjugacy Criterion $v_p(s) = v_p(s')$ | Prop. 3.5 | `exists_units_conj_zpowers_odd_prime_pow_iff_gcd`, `exists_units_conj_zpowers_odd_prime_pow_iff` | `OddPrimePower.lean` | Exact |
| Enumeration of $e$ Classes of Order $p^e$ | Cor. 3.6 | `finEquivBicyclicBraceIsoClassOddPrimePow`, `natCard_bicyclicBraceIsoClass_odd_prime_pow` | `OddPrimePower.lean` | Exact |
| Circle Realization $i \circ_w j = i + j + w i j$ (Odd $p^e$) | Prop. 3.7, Cor. 3.8 | `regularSubgroupBraceOddPrimePowEquivCircle`, `exists_zmodCircleBrace_odd_prime_pow_rep`, `nonempty_leftBraceEquiv_zmodCircleBrace_odd_prime_pow_iff`, `existsUnique_skewLeftBraceEquiv_zmodCircleBrace_odd_prime_pow` | `OddPrimePower.lean` | Exact |
| $2$-Adic Geometric Congruences & Valuations | Lemma 4.1 | `geom_sum_modEq_two_pow`, `emultiplicity_geom_sum_two`, `padicValInt_geom_sum_two` | `TwoPower.lean` | Exact in `ℕ∞`; $t \ne -1$ explicit for `ℕ`-valued `padicValInt` |
| Uniqueness of Orders $2$ and $4$ | Sec. 4 | `subsingleton_bicyclicBraceIsoClass_two`, `natCard_bicyclicBraceIsoClass_two`, `subsingleton_bicyclicBraceIsoClass_four`, `natCard_bicyclicBraceIsoClass_four`, `isBiSkewIsoClass_bicyclicBraceIsoClass_two`, `isBiSkewIsoClass_bicyclicBraceIsoClass_four` | `TwoPower.lean` | Exact |
| Elements of Order $2^e$ in $\mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$ | Prop. 4.2 | `orderOf_eq_two_pow_iff` | `TwoPower.lean` | Exact |
| Regularity of Cyclic Subgroups of Order $2^e$ | Prop. 4.3 | `isRegularSubgroup_zpowers_of_orderOf_eq_two_pow` | `TwoPower.lean` | Exact |
| $2^{e-2}$ Cyclic Regular Subgroups $\langle (1, 5^s) \rangle$ | Cor. 4.4 | `isCyclic_and_isRegularSubgroup_two_pow_iff`, `natCard_cyclic_regularSubgroup_two_pow` | `TwoPower.lean` | Exact |
| $2$-Power Conjugacy Criterion $v_2(s) = v_2(s')$ | Prop. 4.5 | `exists_units_conj_zpowers_two_pow_iff_gcd_eq`, `exists_units_conj_zpowers_two_pow_iff` | `TwoPower.lean` | Exact |
| Enumeration of $e - 1$ Classes of Order $2^e$ ($e \ge 2$) | Cor. 4.6 | `finEquivBicyclicBraceIsoClassTwoPow`, `natCard_bicyclicBraceIsoClass_two_pow` | `TwoPower.lean` | Exact |
| Circle Realization $i \circ_w j = i + j + w i j$ ($2^e$) | Prop. 4.7, Cor. 4.8 | `regularSubgroupBraceTwoPowEquivCircle`, `exists_nat_unitFive_two_pow_sub_one`, `zmodCircleBraceTwoEquivTrivial`, `nonempty_leftBraceEquiv_zmodCircleBrace_two_pow_iff`, `finEquivBicyclicBraceIsoClassTwoPowCircle` | `TwoPower.lean` | Exact |
| Classification of Finite Bicyclic Braces | Thm. 1.1, Prop. 5.1 | `IsAdmissibleDivisor`, `zmodCircleBracePiEquiv`, `nonempty_skewLeftBraceEquiv_zmodCircleBrace_admissible_iff`, `exists_admissibleDivisor_skewLeftBraceEquiv`, `admissibleDivisorEquivBicyclicBraceIsoClass`, `existsUnique_admissibleDivisor_skewLeftBraceEquiv` | `Classification.lean` | Exact |
| Biskew Criterion $n \mid w^2$ | Thm. 1.1, Prop. 5.2 | `isBiSkewBrace_zmodCircleBrace_iff_sq_eq_zero`, `exists_mulLeftRegHom_conj_one_iff_sq_eq_zero`, `isBiSkewBrace_zmodCircleBrace_iff`, `admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass`, `existsUnique_admissibleDivisor_of_natCard_eq` | `Classification.lean` | Exact |
| Odd Squarefree vs Non-Squarefree Example | Ex. 5.3 | `isAdmissibleDivisor_iff_eq_of_squarefree`, `natCard_bicyclicBraceIsoClass_of_squarefree`, `isBiSkewBrace_of_squarefree`, `not_isTrivial_zmodCircleBrace_div_prime_of_odd`, `forall_isTrivial_bicyclicBrace_iff_squarefree_of_odd` | `Classification.lean` | Exact |
| Prime-Product Power Example $n = (p_1 \cdots p_r)^e$ | Ex. 5.4 | `prodOddPrimesPowAdmissibleEquiv`, `natCard_bicyclicBraceIsoClass_prod_odd_primes_pow`, `natCard_bicyclicBiSkewBraceIsoClass_prod_odd_primes_pow` | `Classification.lean` | Exact |
| Order $n = 7500$ Benchmarks | Ex. 5.5 | `isAdmissibleDivisor_7500_iff`, `isAdmissibleDivisor_7500_and_dvd_sq_iff`, `not_exists_group_circleOp_7500_10`, `not_isBiSkewBrace_zmodCircleBrace_7500_60`, `zmodCircleBrace_7500_300_bicyclic_biSkew_nontrivial` | `Classification.lean` | Exact |
