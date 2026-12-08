# Optimal Entanglement-Assisted Source Coding Under a Balanced-Difference Promise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Julius A. Zeiss, *"Optimal entanglement-assisted source coding under a balanced-difference promise"*, [`arXiv:2609.15757v1`](https://arxiv.org/abs/2609.15757) (`quant-ph`, 2026).

## Source & Attribution

- **Title**: *Optimal entanglement-assisted source coding under a balanced-difference promise*
- **Author(s)**: Julius A. Zeiss
- **Copyright**: Copyright © 2026 Julius A. Zeiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15757 (`arXiv:2609.15757v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, figures, and worked examples in the compiled preprint `arXiv:2609.15757v1` (`main.tex`, Sections 1–7 and Appendices A–D):

1. **Balanced Hadamard graphs and odd-parity bipartition** (`BalancedGraph.lean`):
   - `balancedHadamardGraph q ℓ n` ($\Omega_{q,n}$) on $\mathbb{Z}_q^n$ (`Fin n → ZMod q`), regularity of degree $D_{q,n} = \binom{n}{\ell, \ldots, \ell}$, vertex-transitivity via translations, coordinate-permutation invariance under $\mathfrak{S}_n$, and coordinate-sum fibers.
   - Odd-parity bipartition (`lem:odd-bipartition`) for $(q - 1)\ell$ odd, and worked examples `ex:balanced-promise` (`q = 4, n = 8, ℓ = 2`, `fig:balanced_promise_summary`), `ex:shift-neighborhood`, and `ex:triangle`.
2. **Adjacency spectra and spectral communication bound** (`GraphSpectra.lean`):
   - Least adjacency eigenvalue `minAdjEigenvalue` (reusing `SimpleGraph.adjMinEigenvalue`), Rayleigh quotient characterization (`lem:regular-spectral-inequality` (i)–(iii)), spectral communication lower bound `1 - D / τ ≤ k` (`lem:source-hoffman`), and odd-parity eigenvalue `τ = -D_{q,n}`.
3. **Fourier diagonalization and symmetric Schur–Weyl reduction** (`FourierWaves.lean`, `SymmetricFourier.lean`):
   - Shift-to-eigenvalue lemma (`lem:shifts-to-eigenvalues`), orthonormal Fourier eigenbasis (`lem:fourier-diagonalization`), unitary diagonalization `fourierUnitaryMatrix` and characteristic polynomial `charpoly_adjMatrix_balancedHadamardGraph`, normalized eigenvalues $\rho(a) = \lambda(a)/D_{q,n}$ (`lem:normalized-compositions`), constant frequencies (`lem:constant-frequencies`), and examples `ex:fourier-wave` and `ex:frequency-composition`.
   - Symmetric projector $\Pi_{\mathrm{sym}}$ and occupation basis $|r\rangle_{\mathrm{sym}}$ (`lem:symmetric-fourier`), symmetric-power generating polynomial $P(z) = (\det C_q(z))^\ell$, and circulant determinant/permanent bounds (`lem:coefficient-reduction`).
4. **Combinatorial switching bound and uniform least eigenvalue** (`Assignments.lean`, `SwitchingBound.lean`, `SymmetricFourier.lean`):
   - Block-permutation validity equivalence (`eq:count`), swap-repair counting across all composition cases (`thm:permanent`, `coeff_permanent_circulantZMat_pow_le`), nonmonochromatic spectral bound $|\rho(a)| \le 1/(n - 1)$ (`lem:nonmonochromatic-bound`), attainment at $a = (1, -1, 0, \ldots, 0)$, and full `thm:main` across both parity regimes, together with the equality family $r = (n - 2, 1, 1)$ and $n = 6$ counts (`ex:coefficient-counting`, `ex:switching`).
5. **Entanglement-assisted source coding and block optimality** (`SourceCoding.lean`, `BalancedSourceCoding.lean`, `BlockCoding.lean`):
   - POVM protocols (`IsPOVM` reusing `Matrix.IsPOVM`, `EntAssistedSourceProtocol`), conditional state assemblages $R_{x,a} = \operatorname{Tr}_A[(A_{x,a} \otimes I)\sigma]$, no-signalling and orthogonal-support conditions, and $\chi^\star(\Omega_{q,n})$ (`lem:source-hoffman`, `lem:odd-source-coding`, `cor:source-coding`, `rem:parity-preprocessing`, `cor:near-balanced-coding`).
   - Lovász $\vartheta$ complement multiplicativity (`(G ⊠ H)ᶜ.lovaszTheta = Gᶜ.lovaszTheta * Hᶜ.lovaszTheta`), direct clique bound, strong powers of protocols, operational $m$-tuple-of-pairs protocols `BlockSourceProtocol`, and `cor:source-block-coding`.
6. **Quantum chromatic number and projector normal form** (`QuantumColoring.lean`):
   - Mixed-state `QuantumColoring`, projector normal form `ProjectorColoring` wired to canonical `SimpleGraph.IsQuantumColoring` (`app:normal`, `lem:normal`), regular-graph quantum Hoffman bound (`lem:hoffman`), `χ_q(G) = 2 ↔ χ(G) = 2` (`rem:odd-coloring-literature`), and `thm:quantum-coloring` ($\chi_q(\Omega_{q,n}) = n$ for even $(q - 1)\ell$, $\chi_q(\Omega_{q,n}) = 2 = \chi(\Omega_{q,n})$ for odd $(q - 1)\ell$).
7. **Prior coding regimes, quaternary $8 \mid n$ deduction, and small graphs** (`PriorRegimes.lean`, `QuaternaryDeduction.lean`, `SmallExamples.lean`):
   - Classical deterministic and randomized zero-error source codes, local-hidden-state (LHS) steering necessity (`eq:source-lhs`), coordinate classical code, flat orthogonal rank $\xi'(G)$, conditional $O(\log n)$-versus-$\Theta(n)$ separation under `CaoExponentialChromaticHypothesis`, spectral coding deduction (`eq:prior-spectral-coding`), generalized Hadamard matrices for `(3, 1, 3)` and `(5, 2, 10)`, unconditional quaternary `q = 4, 8 ∣ n` deduction (following Ning, Koolen, and Zhang, `arXiv:2605.28402v1`), and full structural analyses of `(2, 4)` and `(3, 3)` (`app:full-graphs`).

## Module Map

| Module | Paper Sections / Labels | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2609_15757` | Umbrella export | Re-exports all 13 formalization modules |
| `BalancedGraph` | §2, `lem:graph-properties`, `lem:odd-bipartition`, App. D.1 | `balancedHadamardGraph`, `oddBipartitionLabel`, `oddBipartition_isBipartition` |
| `GraphSpectra` | §2.1–2.2, `lem:adjacency-structure`, `lem:regular-spectral-inequality`, `lem:source-hoffman`, `thm:main` (odd), App. D.2 | `minAdjEigenvalue`, `minAdjEigenvalue_add_regular_proj_le_re_quadForm`, `minAdjEigenvalue_balancedHadamardGraph_of_odd` |
| `Assignments` | §3.2, §4 | `BlockPos`, `freqComp`, `multinomialCount`, `IsValidAssignment`, `assignmentsOfComp`, `validAssignments` |
| `SwitchingBound` | §4, `lem:nonmonochromatic-bound`, App. C, App. D.3 | `card_validAssignments_le_div_sub_one`, `quaternaryBinomRatio_le_inv_sub_one`, `card_validAssignments_equalityFamilyComp` |
| `FourierWaves` | §3.1, `lem:shifts-to-eigenvalues`, `lem:fourier-diagonalization`, `lem:normalized-compositions`, `lem:constant-frequencies`, App. D.3 | `fourierWave`, `fourierOrthonormalBasis`, `fourierUnitaryMatrix`, `charpoly_adjMatrix_balancedHadamardGraph`, `normalizedEigenvalue` |
| `SymmetricFourier` | §3.2, §4 (`thm:permanent`), §5 (`thm:main`) | `symProjector`, `phaseGenPoly`, `circulantZMat`, `coeff_permanent_circulantZMat_pow_le`, `minAdjEigenvalue_balancedHadamardGraph` |
| `SourceCoding` | §6, `lem:source-hoffman` | `IsPOVM`, `condState`, `EntAssistedSourceProtocol`, `entAssistedChromaticNumber`, `one_sub_div_minAdjEigenvalue_le_entAssistedChromaticNumber` |
| `BalancedSourceCoding` | §1, §6 (`lem:odd-source-coding`, `cor:source-coding`, `rem:parity-preprocessing`, `cor:near-balanced-coding`) | `oddSourceProtocol`, `fourierSourceProtocol`, `coding_optimality_both_parities`, `no_hom_balanced_even_to_odd`, `entAssistedChromaticNumber_nearBalancedGraph` |
| `BlockCoding` | §6 (`cor:source-block-coding`), App. C | `lovaszTheta_compl_strongProd`, `EntAssistedSourceProtocol.strongPow`, `BlockSourceProtocol`, `entAssistedChromaticNumber_strongPow_balancedHadamardGraph`, `blockSourceProtocol_optimality_both_parities` |
| `QuantumColoring` | §7 (`thm:quantum-coloring`, `rem:odd-coloring-literature`, `lem:hoffman`), App. B (`lem:normal`) | `QuantumColoring`, `ProjectorColoring`, `quantumChromaticNumber`, `one_sub_div_minAdjEigenvalue_le_of_isQuantumColoring`, `quantumChromaticNumber_balancedHadamardGraph` |
| `PriorRegimes` | App. C (`app:prior-regimes`, `eq:source-lhs`, `eq:prior-spectral-coding`) | `ClassicalSourceCode`, `RandomizedSourceProtocol`, `HasLHSModel`, `flatOrthogonalRank`, `CaoExponentialChromaticHypothesis`, `classical_vs_entAssisted_bit_separation_of_cao`, `IsGeneralizedHadamardMatrix` |
| `QuaternaryDeduction` | App. C (`q = 4, 8 ∣ n`) | `normalizedEigenvalue_quaternary_even_parity`, `minAdjEigenvalue_quaternary_of_eight_dvd` |
| `SmallExamples` | App. D.4 (`app:full-graphs`, `fig:full-small-graphs`) | `iso_even_two_four`, `iso_odd_two_four`, `chromatic_invariants_two_two_four`, `iso_component_three_three`, `chromatic_invariants_three_one_three` |

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2609_15757.CaoExponentialChromaticHypothesis` (Cao, Feng, Huang, Yang, and Zhang, *On the quantum chromatic number of Hamming and generalized Hadamard graphs*, [`arXiv:2510.14209v2`](https://arxiv.org/abs/2510.14209), Theorem 1.9: for any fixed $q \ge 2$, there exist $N_0 \ge 1$ and $\varepsilon > 0$ such that for all $\ell \ge 1$ with $n = q\ell \ge N_0$ and $(q - 1)\ell$ even, $\chi(\Omega_{q,n}) \ge (1 + \varepsilon)^n$), passed explicitly as a `Prop` hypothesis to `Papers.arxiv_2609_15757.classical_vs_entAssisted_bit_separation_of_cao`.

## Formalization Notes

None.

## Related formalizations

- **Companion Lean formalization (Julius A. Zeiss)** ([https://github.com/JuliusAZeiss/Lean-Verification-for-Optimal-entanglement-assisted-source-coding-under-a-balanced-di-erence-promise](https://github.com/JuliusAZeiss/Lean-Verification-for-Optimal-entanglement-assisted-source-coding-under-a-balanced-di-erence-promise)) — Original Lean formalization referenced in arXiv:2609.15757; this Lean 4 package is an independent AI-generated formalization from the paper.
