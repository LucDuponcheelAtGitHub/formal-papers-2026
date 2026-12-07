# Average Divisibility in Character Tables of $\mathrm{GL}_2(\mathbb{F}_q)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.28085v1` by **Anwesh Ray** and **Mishty Ray**.

## Source & Attribution

- **Title**: *Average divisibility in character tables of $\mathrm{GL}_2(\mathbb{F}_q)$*
- **Author(s)**: Anwesh Ray, Mishty Ray
- **Copyright**: Copyright © 2026 Anwesh Ray, Mishty Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28085 (`arXiv:2606.28085v1`); arXiv math.RT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in Sections 1–5 of `arXiv:2606.28085v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions. Questions 1.3 and 1.4 in Section 1 are open research questions for general finite reductive and classical groups rather than theorem statements.

All paper-specific declarations live inside `namespace Papers.arxiv_2606_28085` and build directly on the complex character table `TauCeti.characterTable ℂ (GL (Fin 2) F)`, the isomorphism-class skeleton `TauCeti.SimpleFDRepClasses ℂ (GL (Fin 2) F)`, and the irreducible-character classification `TauCeti.GL2CharacterTable F E`.

## Mathematical Overview & Section-to-Module Mapping

| Source section | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (`thm:main`, `thm:argument-equidistribution`) & Section 2.3 (`basic lemma 1`, `lem:root-unity`) | Odd prime powers $q$, canonical finite fields $\mathbb{F}_q$ and $\mathbb{F}_{q^2}$, divisibility in the ring of algebraic integers, cyclotomic evaluation $\Phi_n(1)$, prime divisibility of $1 + \zeta$ for roots of unity $\zeta$, character-table entry counts $N_\ell(q), M_0(q), M_0'(q)$, densities $\mathfrak{d}_\ell(q), \mathfrak{a}_\ell(q)$, argument $\mathrm{arg}(z) \in [0, 2\pi)$, unit phase $u(z)$, angular proportion $P_q(I)$, and uniform $O_\varepsilon$ notation | `Papers/arxiv_2606_28085/Defs.lean` | `OddPrimePow`, `Fq`, `QuadraticExt`, `IsAlgIntDivisibleBy`, `eval_one_cyclotomic_eq`, `isIntegral_one_add_div_prime_iff`, `isAlgIntDivisibleBy_one_add_of_exists_pow_eq_one_iff`, `nEll`, `mZero`, `mZeroPrime`, `dEll`, `aEll`, `argTwoPi`, `unitPhase`, `pArg`, `IsUniformBigO` |
| Section 2.1, Section 2.2 & Section 3 (`char-formula`, `princseriescalc`, `cuspcalclemma`) | Four-family conjugacy-class parametrization and Table 2.1 counts, four-family irreducible-representation parameter counts and norm factorization on $\mathbb{F}_{q^2}^\times$, finite-group induced-character formula, and all $16$ character-value formulas across one-dimensional, principal-series, Steinberg-twist, and cuspidal representations | `Papers/arxiv_2606_28085/CharacterValues.lean` | `GL2ConjClassParam`, `gl2ConjClassParamEquiv`, `card_conjClasses_GL2_decomp`, `comp_powMonoidHom_eq_self_iff_exists_comp_normUnits`, `ind_character_eq_inv_card_mul_sum`, `character_GL2PrincipalSeries_of_isConj_diagGL`, `character_GL2Cuspidal_of_isConj_gl2NonSplitTorusHom`, `gl2BlockTable` |
| Section 4 (`lemma quad count`, `theta alpha count`, `explicit estimate theorem`) & Section 1 (`thm:main`) | Divisor-bound estimates $O_\varepsilon(q^{3+\varepsilon})$ for $\ell$-divisible entries in the principal-series/split-semisimple and cuspidal/elliptic blocks, asymptotic formulas $N_\ell(q) = q^4/2 + O_\varepsilon(q^{3+\varepsilon})$ and $M_0(q) = q^4/2 + O_\varepsilon(q^{3+\varepsilon})$, limiting densities $\lim_{q \to \infty} \mathfrak{d}_\ell(q) = 1/2$ and $\lim_{q \to \infty} \mathfrak{a}_\ell(q) = 1$, and extension to prime powers $\ell^r$ ($r \ge 1$) | `Papers/arxiv_2606_28085/Divisibility.lean` | `principalSeriesDivQuadrupleCount_le`, `principalSeriesDivQuadrupleCount_isUniformBigO`, `cuspidalDivPairCount_le`, `cuspidalDivPairCount_isUniformBigO`, `nEll_sub_half_pow_four_isUniformBigO`, `mZero_sub_half_pow_four_isUniformBigO`, `tendsto_dEll_and_aEll`, `tendsto_dEll_pow_and_aEll_pow` |
| Section 5 (`prop:weyl-criterion`) | Filter-polymorphic Weyl equidistribution criterion on $[0, 2\pi]$ for finite nonempty multisets of angles | `Papers/arxiv_2606_28085/WeylCriterion.lean` | `multisetCountMem`, `multisetProportion`, `multisetExpAvg`, `tendsto_multisetProportion_Icc_of_tendsto_multisetExpAvg`, `tendsto_multisetAvg_continuousOn_of_tendsto_multisetExpAvg` |
| Section 5 (`lem:twisting-cuspidal-parameters`, `mainlemmalastsection`, `Sqeqn`) & Section 1 (`thm:argument-equidistribution`) | Determinant-twisting action of $\widehat{\mathbb{F}_q^\times}$ on $\mathrm{Irr}(\mathrm{GL}_2(\mathbb{F}_q))$, cuspidal parameter twisting $\pi_\theta \otimes (\eta \circ \det) \simeq \pi_{\theta \cdot (\eta \circ N)}$, $O(q)$ bound on the exceptional set $\mathcal{B}_q$, cubic character-phase exponential sum bound $S_q(n) \le 6 \lvert n \rvert q^3$, and angular equidistribution $\lim_{q \to \infty} P_q([a, b]) = (b - a)/(2\pi)$ | `Papers/arxiv_2606_28085/Equidistribution.lean` | `weyl_criterion_oddPrimePow`, `instMulActionDetTwist`, `nonempty_iso_GL2Cuspidal_tensor_GL2Linear`, `badIrrepSet`, `natCard_badIrrepSet_le`, `badIrrepSet_isUniformBigO`, `sQ_le_six_mul_abs_mul_cube`, `tendsto_pArg_Icc`, `tendsto_pArg_Ico` |

## Verification

To build and verify this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_28085'
lake exe axioms --module 'Papers.arxiv_2606_28085'
```
