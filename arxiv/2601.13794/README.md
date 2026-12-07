# Asymptotic Properties of Filtrations of Ideals (`arXiv:2601.13794`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Asymptotic Properties of Filtrations of Ideals*
- **Author(s)**: Mehrdad Nasernejad, Jonathan Toledo
- **Copyright**: Copyright © 2026 Mehrdad Nasernejad, Jonathan Toledo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13794 (`arXiv:2601.13794v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Sections 1–4 of Mehrdad Nasernejad and Jonathan Toledo, *Asymptotic Properties of Filtrations of Ideals* (`arXiv:2601.13794`), in Lean 4 (`v4.36.0`). Every definition, example, fact, lemma, proposition, theorem, corollary, and remark in the compiled manuscript `ManuscriptNasernejadToledo.tex` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external megatheorems, and zero open-conjecture hypotheses. All paper-specific declarations are scoped inside `namespace Papers.arxiv_2601_13794` and exported via `Papers/arxiv_2601_13794.lean`.

## Module Structure & Source Mapping

| Source section (`ManuscriptNasernejadToledo.tex`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 2: *Filtrations of ideals* (lines 183–380) | `Papers/arxiv_2601_13794/SymbolicFiltration.lean` | Stepwise characterization of multiplicative ideal filtrations (`Ideal.IsMulFiltration`, `isMulFiltration_iff_paper`); filtration structures on ordinary powers (`isMulFiltration_pow`), integral closures of powers (`isMulFiltration_integralClosure_pow`), minimal-prime symbolic powers $I^{(i)}$ (`symbolicPower`, `instIsMulFiltrationSymbolicPower`), and graded tail ideals $\bigoplus_{i \ge n} R_i$ (`gradedTailFiltration`, `instIsMulFiltrationGradedTail`); minimal-prime invariance $\mathrm{Min}(I_i) = \mathrm{Min}(I_1)$ (, `minimalPrimes_eq_one`); first symbolic power $I^{(1)}$ via minimal primary decompositions and localization contractions (`firstSymbolicPower`, `firstSymbolicPower_eq_iInf_minimalPrimaryDecomposition`, `firstSymbolicPower_eq_iInf_comap_localization`); Sharp's prime avoidance theorem for non-unital subrings covered by $n > 2$ ideals with at most two non-prime (, `nonUnitalSubring_subset_union_prime`); symbolic filtration $\mathcal{F}_{\mathrm{sym}}$ (, `symbolicFiltration`, `instIsMulFiltrationSymbolicFiltration`); and $I_{i - j} \subseteq (I_i : I_j)$ for $j < i$ (, `filtration_sub_le_colon`). |
| Sections 1 & 3: *Strongly Persistent filtrations* (lines 95–178, 384–735) | `Papers/arxiv_2601_13794/StrongPersistence.lean` | Definitions of strong persistence (`IsStronglyPersistent`) and persistence (`IsPersistent`) with ordinary-power and symbolic-power specializations (`isStronglyPersistent_pow_iff`, `isStronglyPersistent_symbolicPower_iff`, `isStronglyPersistent_symbolicPower_iff_colon_self`, `isPersistent_pow_iff`); equivalence between $(I_{k+1} : I_1) = I_k$ for all $k \ge 1$ and $(I_i : I_j) = I_{i - j}$ for all $i \ge j \ge 1$ (`forall_colon_eq_sub_iff_forall_colon_one_eq`, `isStronglyPersistent_iff_forall_colon_eq_sub`); isolated-component localization identity $I_{\mathfrak{p}_i} = (Q_i)_{\mathfrak{p}_i}$ (, `map_localization_eq_of_mem_isMinimalPrimaryDecomposition`); symbolic colon theorem $(I^{(1)} : J^{(1)}) = L^{(1)}$ under $\mathrm{Min}(I) = \mathrm{Min}(J) = \mathrm{Min}(L)$ and $(I : J) = L$ (, `firstSymbolicPower_colon_eq`); strong persistence of $\mathcal{F}_{\mathrm{sym}}$ (, `IsStronglyPersistent.symbolicFiltration`); local maximal-annihilator characterizations (, `mem_colon_maximalIdeal_atPrime_sdiff_iff`, `exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_mem_associatedPrimes`); local persistence and Ratliff-colon criteria (, , `associatedPrimes_subset_succ_of_exists_mul_notMem`, `colon_one_eq_iff_exists_mul_notMem`); and strong persistence implies persistence (, `IsStronglyPersistent.isPersistent`). |
| Section 4: *Filtrations under operations* (lines 739–891) | `Papers/arxiv_2601_13794/Operations.lean` | Product-ideal multiplication and order characterizations (, , `prod_mul_prod`, `prod_le_prod_iff`, `prod_colon_prod`); direct-sum / product filtrations $\{I_i \oplus J_i\}_{i \in \mathbb{N}}$ (, `prodFiltration`, `instIsMulFiltrationProd`); unique splitting of filtrations on $R \times R'$ into factor filtrations (, `fstFiltration`, `sndFiltration`, `exists_prodFiltration_eq`, `mulFiltrationProdEquiv`); equivalence of strong persistence for $\mathcal{F} \oplus \mathcal{G}$ with strong persistence of both factors (, `isStronglyPersistent_prodFiltration_iff`, `isStronglyPersistent_prodFiltration_same_iff`); product compatibility of minimal primes, symbolic filtrations, associated primes, and persistence; and concrete non-degenerate witnesses on $\mathbb{Q}[X, Y]$ via $(X^2, X Y)$ and on $\mathbb{Q}[X, Y] \times \mathbb{Z}$ (`joint_witness_embIdeal_mvPolynomial`, `joint_witness_prodFiltration_mvPolynomial_int`). |

## Verification

Build and check this formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2601_13794'
lake exe axioms --module 'Papers.arxiv_2601_13794'
```
