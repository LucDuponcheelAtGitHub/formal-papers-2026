# Fuglede's Conjecture for Cyclic Groups of Square-Free Order (`arXiv:2610.02218`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Hu Tan and Ying Zhang's
paper *Fuglede's conjecture for cyclic groups of square-free order* (`arXiv:2610.02218v1`,
manuscript dated 2026-09-10, posted 2026-10-05), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fuglede's Conjecture for Cyclic Groups of Square-free Order*
- **Author(s)**: Hu Tan, Ying Zhang
- **Copyright**: Copyright © 2026 Hu Tan, Ying Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02218 (`arXiv:2610.02218v1`); arXiv math.CO (2026) (`Squarefree_Cyclic_Fuglede_for_Advances_2026-09-10.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Let $N \ge 1$ be square-free, and let $A \subseteq \mathbb{Z}_N = \mathbb{Z}/N\mathbb{Z}$ have
cardinality $m$. All definitions, lemmas, propositions, theorems, and corollaries of
`arXiv:2610.02218` are proved under standard Lean axioms:

1. **Main equivalence and structural characterization (Theorem 1.1: `squarefree_cyclic_fuglede`, `squarefree_cyclic_fuglede_tfae`)**:
   the following assertions are equivalent:
   - $A$ is spectral in $\mathbb{Z}_N$ (`IsCyclicSpectral A`, and equivalently `IsAbelianSpectral A` or the existence of a character-restriction orthogonal basis of $\ell^2(A)$);
   - $A$ tiles $\mathbb{Z}_N$ by translations (`TilesCyclic A`, i.e. $A \oplus B = \mathbb{Z}_N$ via `ZMod.IsTiling A B`);
   - $m \mid N$ and reduction modulo $m$ maps $A$ bijectively onto $\mathbb{Z}_m$ (`Set.BijOn (ZMod.castHom hdiv (ZMod m)) A Set.univ`).

   Moreover, whenever these equivalent conditions hold, $A$ tiles $\mathbb{Z}_N$ with the subgroup
   complement $m\mathbb{Z}_N$ (`subgroupMultiples N m`) and admits the explicit spectrum
   $(N / m)\{0, 1, \dots, m - 1\}$ (`standardCyclicSpectrum N m`).
2. **Prime-coordinate elimination (Theorem 2.3 and Corollary 2.4: `prime_coordinate_elimination`, `abelian_prime_coordinate_elimination`)**:
   combining cyclotomic coefficient comparison over $\mathbb{Q}(\zeta_n)$
   (Lemma 2.1, `cyclotomic_coeff_comparison`) with $P$-adic block-matrix rigidity
   over $\mathbb{Z}[\zeta_n]$ (Lemma 2.2, `block_matrix_rigidity`), every
   $m$-point product spectral pair in $\mathbb{Z}_n \times \mathbb{Z}_P$ (when $P \nmid n m$ is an
   odd prime) — and more generally in $H \times \mathbb{Z}_P$ for a finite abelian group $H$ of
   exponent $e$ with $P \nmid e m$ — projects injectively onto a spectral pair in the first factor.
   The necessity of oddness of $P$ in Lemma 2.2 (noted in Remark 2.5) is witnessed by an explicit
   $3 \times 3$ counterexample at $P = 2$, $m = 3$
   (`exists_block_matrix_rigidity_counterexample_two`).
3. **Spectral transversals and finite dilation (Proposition 3.1 and Lemma 3.2: `spectral_imp_dvd_and_bijOn_castHom`, `finite_dilation`)**:
   iterating odd-prime elimination together with a parity projection argument on
   $\mathbb{Z}_m \times \mathbb{Z}_2$ (`injOn_fst_of_isProdSpectralPair_zmod_two`) proves that
   every spectral set in square-free $\mathbb{Z}_N$ is a complete residue system modulo $m = |A|$,
   while Tijdeman's finite dilation lemma establishes the corresponding implication for tiles.

## Section-to-Module Mapping

| Paper Section / Result (`Squarefree_Cyclic_Fuglede_for_Advances_2026-09-10.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §1.1, §1.3, §2 preamble (Equation (1.1), Section 2) | [`Papers/arxiv_2610_02218/Defs.lean`](Papers/arxiv_2610_02218/Defs.lean) | `zeta`, `cyclotomicRatField`, `cyclotomicIntRing`, `abelianCharMatrix`, `IsAbelianSpectralPair`, `IsAbelianSpectral`, `isAbelianSpectralPair_iff_orthogonalBasis_l2`, `cyclicCharMatrix`, `IsCyclicSpectralPair`, `IsCyclicSpectral`, `TilesCyclic`, `subgroupMultiples`, `standardCyclicSpectrum`, `IsAbelianProdSpectralPair`, `IsProdSpectralPair`, `crtSpatialEquiv`, `crtFreqEquiv`, `isCyclicSpectralPair_iff_isProdSpectralPair_crt` |
| §2 (Lemma 2.1, Lemma 2.2, Theorem 2.3, Corollary 2.4) | [`Papers/arxiv_2610_02218/PrimeElimination.lean`](Papers/arxiv_2610_02218/PrimeElimination.lean) | `finrank_cyclotomicRatField`, `finrank_cyclotomicRatField_sup_prime`, `cyclotomic_coeff_comparison`, `cyclotomicIntRingPowerBasis`, `cyclotomicIntRing_isFree`, `block_matrix_rigidity`, `abelian_prime_coordinate_elimination`, `prime_coordinate_elimination` |
| §3 (Proposition 3.1) & $\mathbb{Z}_2 \times \mathbb{Z}_3$ witness | [`Papers/arxiv_2610_02218/SpectralTransversal.lean`](Papers/arxiv_2610_02218/SpectralTransversal.lean) | `injOn_fst_of_isProdSpectralPair_zmod_two`, `cyclic_odd_prime_elimination_mul`, `cyclic_odd_prime_elimination`, `spectral_imp_dvd_and_bijOn_castHom`, `card_dvd_of_isCyclicSpectral`, `exists_nondegenerate_prime_coordinate_elimination` |
| §2 (Remark 2.5), §3 (Lemma 3.2, `(2) => (3)`, `(3) => (1) & (2)`) | [`Papers/arxiv_2610_02218/TilingSpectrum.lean`](Papers/arxiv_2610_02218/TilingSpectrum.lean) | `exists_block_matrix_rigidity_counterexample_two`, `finite_dilation`, `dvd_and_bijOn_castHom_of_tilesCyclic`, `card_subgroupMultiples`, `isTiling_subgroupMultiples_of_bijOn_castHom`, `isCyclicSpectralPair_standardCyclicSpectrum_of_bijOn_castHom`, `tilesCyclic_iff_exists_dvd_bijOn_castHom`, `exists_nondegenerate_transversal_tiling_spectrum_zmod_thirty` |
| §1.3 & §3 (Theorem 1.1, Section 3) & $\mathbb{Z}_6$ benchmarks | [`Papers/arxiv_2610_02218/MainTheorem.lean`](Papers/arxiv_2610_02218/MainTheorem.lean) | `isCyclicSpectral_iff_exists_dvd_bijOn_castHom`, `isCyclicSpectral_iff_tilesCyclic`, `isAbelianSpectral_iff_tilesGroup_zmod`, `exists_orthogonalBasis_l2_iff_tilesGroup_zmod`, `squarefree_cyclic_fuglede_tfae`, `squarefree_cyclic_fuglede`, `exists_non_subgroup_spectral_tile_zmod_six`, `not_isCyclicSpectral_zmod_six_collision`, `not_isCyclicSpectral_zmod_six_card_four` |
| Root umbrella module | [`Papers/arxiv_2610_02218.lean`](Papers/arxiv_2610_02218/) | Re-exports all modules above |

## Formalization Notes

- **Empty-set generalization in Theorem 1.1 (`squarefree_cyclic_fuglede`, `squarefree_cyclic_fuglede_tfae`)**: The manuscript assumes $A \subseteq \mathbb{Z}_N$ is nonempty. The Lean formalization omits `A.Nonempty`, which strictly generalizes Theorem 1.1: for $A = \varnothing$ and $N \ge 1$ (`[NeZero N]`), `IsCyclicSpectral ∅`, `TilesCyclic ∅`, and `0 ∣ N` are all false, so the three-way equivalence holds unconditionally for every `A : Finset (ZMod N)`.
- **Index-type generalization in Lemma 2.2 (`block_matrix_rigidity`)**: Rather than fixing `Fin m`, `block_matrix_rigidity` is stated for `Matrix ι ι (cyclotomicIntRing n)` over an arbitrary finite index type `ι` with block partition `blk : ι → κ`, where `¬ P ∣ Fintype.card ι` automatically ensures `Fintype.card ι ≥ 1`.
