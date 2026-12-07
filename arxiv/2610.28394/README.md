# Complete Morphisms of Butson Hadamard Matrices (`arXiv:2610.28394v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ronan Egan and Pádraig Ó Catháin, *On complete morphisms of Butson Hadamard matrices* (`arXiv:2610.28394v1`).

## Summary

This repository formalizes the mathematical definitions, structural theorems, vanishing-sum obstructions, prime-power classifications, partial-domain maximality results, flat-orbit characterization, and explicit $(7, 6)$-morphisms of `arXiv:2610.28394v1`, together with the supporting general composite Lam–Leung vanishing-sum theorem in `PaperLib.RingTheory.RootsOfUnity.LamLeung`.

## Formalization Context

- **Remark 2.3 discrepancy**: `OCathainEganCompleteMorphisms.tex:107` writes $U = \phi(\zeta_k) Z^\ast$ without the scalar factor $m^{-1}$. This is refuted for every $m > 1$ (and instantiated on Cohn's $(4, 2, 2)$ morphism) and repaired as $U = m^{-1} \phi(\zeta_k) \phi(1)^\ast$; see [Formalization Notes](#formalization-notes). All downstream theorems in the paper hold under this repaired normalization.
- **External citations & non-formalized computer-search telemetry**:
  - Remark 2.9 notes a minor inaccuracy in the proof of Theorem 10 of the previously published external article `[EO]` (which realizes Gow's matrices $M'_p$ for a Fermat prime $p = 2^a + 1$): the trace of $2^{-a} M'_p$ is $-(p - 1) = -2^a$ rather than $-p$, while the conclusion of `[EO]` Theorem 10 is unaffected. Because $M'_p$ and `[EO]` Theorem 10 lie in that external source rather than claiming a theorem of `arXiv:2610.28394v1`, only the paper's own partial-morphism domain-maximality obstructions (`not_exists_partialMorphism_ccdel_extension` for `[CCdeL]` and `not_exists_partialMorphism_odd_prime_pow_two_extension` for Gow-type morphisms onto $\mu_{2^b}$) are formalized here.
  - Subsection 3.2 and Remark 3.5 report Python/NumPy/Magma exhaustive search timings and intermediate candidate counts (`30,728` flat orbits, `3,560` integral matrices $6U$, and `4` monomial equivalence classes). The mathematical search reductions (Stage 1 normalization, exact candidate count $\binom{11}{5} = 462$, $U = M_2 M_1^{-1}$ linear reconstruction, inner-product symmetry, Stage 2 orthogonal clique characterization on flat orbit generators, and $(5, 4, 6)$ non-existence) and the resulting $(7, 6)$-morphisms are formalized in Lean 4; the external software benchmark timings and intermediate software-enumeration counts are not re-executed in Lean.

## Module Map

### Supporting `PaperLib` module

- [`PaperLib/RingTheory/RootsOfUnity/LamLeung.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/RootsOfUnity/LamLeung.lean): General Lam–Leung vanishing-sum theorem characterizing vanishing weights of $n$-th roots of unity in characteristic-zero integral domains (`IsPrimitiveRoot.vanishing_sum_tfae`, `rootsOfUnity.mem_vanishingWeightSubmonoid_of_sum_eq_zero`), Sylvester two-prime thresholds, odd squarefree asymmetric vanishing bounds, and sharpness witnesses at $n = 6, 15, 35$.

### Paper modules (`Papers.arxiv_2610_28394`)

- [`Papers/arxiv-2610.28394.lean`](Papers/arxiv_2610_28394/): Root export module re-exporting all seven formalization modules below.
- [`Defs.lean`](Papers/arxiv_2610_28394/Defs.lean): Butson Hadamard matrices `IsButsonHadamard`, Fourier matrices `fourierButson` / `primitiveFourierMatrix`, Kronecker closure `IsButsonHadamard.kronecker`, blockwise images `butsonBlockProd` / `butsonBlockImage`, `IsCompleteMorphism` / `CompleteMorphism` (with `ofDvd` and `comp`), `zetaRoot`, and `(k, t)`-flat/amiable pairs `IsFlatPair`, `IsAmiablePair`, `AmiablePair`.
- [`ButsonMorphisms.lean`](Papers/arxiv_2610_28394/ButsonMorphisms.lean): Structural relations (Lemma 2.1), explicit bijection `completeMorphismEquivAmiablePair` (Theorem 2.2), Cohn's $(4, 2, 2)$ morphism (`cohnAmiablePair`, `cohnCompleteMorphism`), and Remark 2.3 normalization repair & disproof theorems.
- [`Integrality.lean`](Papers/arxiv_2610_28394/Integrality.lean): Monomial equivalence over $\mu_t$ (`IsRootMonomial`), Galois power-map equivalence $U \mapsto U^a$, cyclotomic integrality and $\mathbb{Q}(\zeta_t)$-rationality (Proposition 2.5), cyclotomic irreducibility over $\mathbb{Q}(\zeta_t)$ when $p \nmid t$, and $\varphi(\mathrm{lcm}(k, t)) / \varphi(t) \mid m$.
- [`MonomialPairs.lean`](Papers/arxiv_2610_28394/MonomialPairs.lean): Block-cyclic companion lifts (`blockCyclicLiftU`, `blockCyclicLiftZ`), prime-power constructions and optimality bounds (Corollary 2.7), and the monomial characterization $\mathrm{rad}(k) \mid t$ (`exists_isAmiablePair_isGeneralizedPermutation_iff_radical_dvd`, `exists_isAmiablePair_mem_monomialGroup_iff_radical_dvd`, Proposition 2.8).
- [`SevenToSixMorphism.lean`](Papers/arxiv_2610_28394/SevenToSixMorphism.lean): Explicit matrices `eganOCathainZ`, `eganOCathainU1`, `eganOCathainU2` over $\mathbb{Q}(\zeta_6)$, non-monomiality proofs, two distinct complete morphisms $\mathrm{BH}(n, 7) \to \mathrm{BH}(6n, 6)$ (`nonempty_completeMorphism_seven_six`, `exists_completeMorphism_seven_six`, Theorem 3.1), and a concrete matrix `eganOCathainFortyTwoButson` in $\mathrm{BH}(42, 6)$.
- [`FlatOrbits.lean`](Papers/arxiv_2610_28394/FlatOrbits.lean): Flat orbits (`IsFlatOrbit`, `IsFlatOrbitGenerator`), unitary cyclotomic reconstruction `orbitSolveMatrix` (Lemma 3.2 and the reconstruction equation $U = M_2 M_1^{-1}$), linear independence of orbits at $m = p - 1$ (Lemma 3.4), Stage 1 normalization (`IsAmiablePair.exists_normalized_flatOrbit_of_prime_sub_one`) and stars-and-bars count `card_orderHom_six_six_eq` (`= 462`), Stage 2 clique characterization (`exists_isAmiablePair_iff_exists_finset_flatOrbitGenerator`), and non-existence of `(5, 6)`-flat orbits and `(5, 4, 6)` complete morphisms (`isEmpty_completeMorphism_five_four_six`, Remark 3.5).
- [`Obstructions.lean`](Papers/arxiv_2610_28394/Obstructions.lean): Lam–Leung vanishing-sum obstruction (Corollary 2.6), prime-power and real Hadamard classifications (Corollary 2.7), partial-domain maximality (`not_exists_partialMorphism_ccdel_extension`, `not_exists_partialMorphism_odd_prime_pow_two_extension`), $(7, 6)$-optimality (`six_dvd_of_completeMorphism_seven_six`), coprime Kronecker products (`CompleteMorphism.kroneckerOfCoprime`), and prime-divisor reduction (`exists_completeMorphism_iff_forall_prime_dvd`, `exists_completeMorphism_six_of_prime_dvd_mem`, `CompleteMorphism.prime_pred_dvd`, Remark 3.5).

## Formalization Notes

This document records verified mathematical discrepancies found in Ronan Egan and Pádraig Ó Catháin, *On complete morphisms of Butson Hadamard matrices* (`arXiv:2610.28394v1`), together with the corresponding Lean 4 disproofs and adjusted formulations in `Papers/arxiv-2610.28394/` (proved under standard Lean axioms).

### 1. Missing $m^{-1}$ normalization factor in Remark 2.3 (Repairable Discrepancy)

- **Source location**: `OCathainEganCompleteMorphisms.tex:107` (`arXiv:2610.28394v1`, Section 2, Remark 2.3).
- **Published/preprint statement**: In the proof of Theorem 2.2 (line 101), the authors correctly write $\rho(\zeta^j) = \frac{1}{m} Z_j Z^\ast$ (using $Z_j Z_j^\ast = m I_m$), and reconstruct $U$ from $Z_1 Z^\ast$. However, Remark 2.3 (line 107) then summarizes the inverse correspondence as
  $$U = \phi(\zeta_k) Z^\ast$$
  omitting the scalar factor $m^{-1}$ (note $\phi(1) = Z$, so $Z^\ast = \phi(1)^\ast$).
- **Why the literal equation fails**: Since $\phi(\zeta_k), \phi(1) \in \mathrm{BH}(m, t)$ satisfy $\phi(\zeta_k)\phi(\zeta_k)^\ast = m I_m$ and $\phi(1)\phi(1)^\ast = m I_m$, the unscaled matrix $M = \phi(\zeta_k)\phi(1)^\ast$ satisfies
  $$M M^\ast = \phi(\zeta_k)\phi(1)^\ast \phi(1)\phi(\zeta_k)^\ast = m^2 I_m,$$
  so $M$ is unitary (and can equal the unitary matrix $U$) if and only if $m = 1$. For every $m > 1$, $\phi(\zeta_k)\phi(1)^\ast \notin \mathrm{U}_m(\mathbb{C})$ and $\phi(\zeta_k)\phi(1)^\ast \neq U$.
- **Formalization**: The exact inverse formula is
  $$U = m^{-1} \phi(\zeta_k)\phi(1)^\ast, \qquad \phi(\zeta_k)\phi(1)^\ast = m U.$$
- **Lean 4 theorems (`Papers/arxiv-2610.28394/ButsonMorphisms.lean`, standard Lean axioms)**:
  - Adjusted formulation and bijection:
    `Papers.arxiv_2610_28394.completeMorphismEquivAmiablePair` (`toFun` defines `U = ((m : ℂ)⁻¹) • (φ (zetaRoot k hk) * (φ 1)ᴴ)`),
    `Papers.arxiv_2610_28394.completeMorphismEquivAmiablePair_apply_U`,
    `Papers.arxiv_2610_28394.CompleteMorphism.mul_conjTranspose_zetaRoot_one_eq_smul_U`.
  - Universal disproofs for $m > 1$:
    `Papers.arxiv_2610_28394.CompleteMorphism.mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup`,
    `Papers.arxiv_2610_28394.CompleteMorphism.mul_conjTranspose_zetaRoot_one_ne_U`.
  - Concrete counterexample on Cohn's $(4, 2, 2)$ complete morphism ($k = 4, m = 2, t = 2$):
    `Papers.arxiv_2610_28394.cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_ne_U`,
    `Papers.arxiv_2610_28394.cohnCompleteMorphism_mul_conjTranspose_zetaRoot_one_notMem_unitaryGroup`.
- **Downstream impact**: All downstream results in Section 2 and Section 3 hold verbatim using the corrected normalization $U = m^{-1} \phi(\zeta_k) \phi(1)^\ast$.

## Source & Attribution

- **Title**: *On complete morphisms of Butson Hadamard matrices*
- **Authors**: Ronan Egan, Pádraig Ó Catháin
- **Primary Source**: `arXiv:2610.28394v1` ([https://arxiv.org/abs/2610.28394](https://arxiv.org/abs/2610.28394)); staged TeX in `OCathainEganCompleteMorphisms.tex`.
- **Copyright**: Copyright © 2026 Ronan Egan, Pádraig Ó Catháin (the author(s)).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work and this formalization are provided "as-is" without warranties of any kind, express or implied (see CC BY 4.0 Section 5 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: This formalization is an AI-generated Lean 4 adaptation of the original preprint, translating definitions, constructions, statements, and proofs into Lean 4 and documenting/repairing the Remark 2.3 normalization factor in [Formalization Notes](#formalization-notes).
- **Non-Endorsement**: No endorsement of this adaptation by the original authors is implied.
