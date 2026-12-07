# A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe Trees (`arXiv:2610.10107v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source
`Weighted_Adjacency-Degree_Matrices_for_Dendrimer_and_Bethe_Trees--arXiv.tex` of Metrose Metsidik,
*"A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe
Trees"*, `arXiv:2610.10107v1` (2026-10-07).

### 1. Layer-Deletion Cauchy Interlacing Index Shift (Section 5.2, lines 565–568)

- **Source location (`arXiv:2610.10107v1`)**: Section 5.2 (*"Interlacing under changing the number
  of layers"*), lines 565–568:
  > Deleting the outermost layer of $D_{n,k}$ yields $D_{n-1,k}$, and similarly $B_{n,k}$ yields
  > $B_{n-1,k}$. For the adjacency matrix, this is taking a principal submatrix, so Cauchy
  > interlacing theorem [Horn & Johnson 2013, Theorem 4.3.17] gives
  > $$\lambda_i(A(D_{n,k})) \ge \lambda_i(A(D_{n-1,k})) \ge \lambda_{i+1}(A(D_{n,k})).$$
- **Note**: Horn & Johnson (2013), Theorem 4.3.17 applies to bordering by a
  **single** row and column (deleting $1$ vertex), whereas deleting an arbitrary $N_0$-vertex layer
  from an $N$-vertex symmetric matrix is governed by the general Cauchy–Poincaré inclusion theorem
  (Horn & Johnson 2013, Theorem 4.3.28), which shifts the lower eigenvalue index by the number of
  deleted vertices $N_0$:
  $$\lambda_i(A(D_{n,k})) \ge \lambda_i(A(D_{n-1,k})) \ge \lambda_{i + N_0}(A(D_{n,k})).$$
  For a dendrimer tree $D_{n,k}$ ($n \ge 2$, $k \ge 2$), the outermost layer contains
  $N_0 = k(k - 1)^{n - 1} \ge 2$ pendant vertices, so the single-step lower inequality
  $\lambda_i(A(D_{n-1,k})) \ge \lambda_{i+1}(A(D_{n,k}))$ need not hold. (For the Bethe path case
  $B_{n,2} \cong P_{n+1}$, the outermost layer has $N'_0 = (2 - 1)^n = 1$ vertex, where the
  single-step shift $i + 1$ does hold.)
- **Machine-checked counterexample on intended-domain trees (`SpectralGapInterlacing.lean`)**:
  On the dendrimer trees $D_{3,3}$ ($22$ vertices, $n = 3 \ge 2$, $k = 3 \ge 2$) and $D_{2,3}$
  ($10$ vertices, $n - 1 = 2 \ge 2$, $k = 3 \ge 2$, obtained by deleting the $N_0 = 12$ outer
  leaves of $D_{3,3}$), ordering eigenvalues nonincreasingly ($\lambda_1 \ge \lambda_2 \ge \dots$,
  0-indexed in Lean via `adjEigenvalues`):
  - `Papers.arxiv_2610_10107.SimpleGraph.adjEigenvalues_dendrimerTree_two_three_one`:
    $\lambda_2(A(D_{2,3})) = \sqrt{2} \approx 1.4142$,
  - `Papers.arxiv_2610_10107.SimpleGraph.adjEigenvalues_dendrimerTree_three_three_two`:
    $\lambda_3(A(D_{3,3})) = 2$,
  - `Papers.arxiv_2610_10107.SimpleGraph.erratum_layer_interlace_shift_one_counterexample`:
    $\lambda_2(A(D_{2,3})) < \lambda_3(A(D_{3,3}))$, giving a counterexample to the $i + 1$ lower bound at 1-based
    index $i = 2$ (0-based index `1`).
- **Amended theorems (`SpectralGapInterlacing.lean`)**:
  - `Papers.arxiv_2610_10107.SimpleGraph.adjEigenvalues_dendrimerTree_pred_le` and
    `Papers.arxiv_2610_10107.SimpleGraph.le_adjEigenvalues_dendrimerTree_pred`: proves the sharp Cauchy–Poincaré bounds
    with shift $N_0 = k(k - 1)^{n - 1}$ for $D_{n,k} \to D_{n-1,k}$ (and more generally
    `Papers.arxiv_2610_10107.SimpleGraph.interlaces_weightedAdjDegMatrix_dendrimerLayerEmb` for $A_{fg} = cI + c'A$).
  - `Papers.arxiv_2610_10107.SimpleGraph.adjEigenvalues_betheTree_pred_le`, `Papers.arxiv_2610_10107.SimpleGraph.le_adjEigenvalues_betheTree_pred`,
    and `Papers.arxiv_2610_10107.SimpleGraph.adjEigenvalues_betheTree_two_interlace`: proves the sharp $(k - 1)^n$-shifted
    bounds for $B_{n,k} \to B_{n-1,k}$, together with the $k = 2$ single-step specialization
    $\lambda_i(A(B_{n,2})) \ge \lambda_i(A(B_{n-1,2})) \ge \lambda_{i+1}(A(B_{n,2}))$.

## Source & Attribution

- **Title**: *A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe Trees*
- **Author(s)**: Metrose Metsidik (College of Mathematical Sciences, Xinjiang Normal University, Urumqi, China)
- **Source**: https://arxiv.org/abs/2610.10107 (`arXiv:2610.10107v1`, 2026-10-07)
- **Copyright**: Copyright © 2026 Metrose Metsidik, retained under the Creative Commons Attribution 4.0 International License.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2610.10107/`, `Papers/arxiv-2610.10107.lean`, and `README.md` constitute an AI-generated formalization adapted from `arXiv:2610.10107v1`, translating the mathematical definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This directory formalizes Sections 2–7 of `arXiv:2610.10107v1` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero imported megatheorems, and zero unproven conjecture hypotheses:

- **Carriers**: Finite simple graphs (`SimpleGraph V`), real and complex matrices (`Matrix V V ℝ`, `Matrix n n ℂ`), characteristic polynomials and Chebyshev polynomials of the second kind (`Polynomial ℝ`, `Polynomial.Chebyshev.U`), ordered real Hermitian eigenvalues (`Matrix.IsHermitian.eigenvalues₀`), Hermitian/characteristic-polynomial matrix energy (`Matrix.IsHermitian.energy`, `Matrix.charpolyEnergy`), and canonical finite dendrimer trees $D_{n,k}$ and Bethe trees $B_{n,k}$ constructed as spherically symmetric rooted trees (`SimpleGraph.sphericallySymmetricTree`).
- **Statement discrepancy (`## Formalization Notes`)**: One minor index-shift discrepancy in Section 5.2 (lines 566–568 of `arXiv:2610.10107v1`) is documented in `## Formalization Notes`: deleting the outermost layer of $D_{n,k}$ removes $N_0 = k(k - 1)^{n - 1} \ge 2$ pendant vertices rather than a single vertex, so Cauchy's principal-submatrix interlacing theorem gives lower shift $i + N_0$ rather than $i + 1$ (both the machine-checked counterexample on $D_{3,3} \to D_{2,3}$ and the sharp $N_0$-shifted theorem are proved in `SpectralGapInterlacing.lean`).

## Section-to-Module Mapping

| Paper section (`arXiv:2610.10107v1`) | Lean module | Key formalized results (inside `namespace Papers.arxiv_2610_10107`) |
|:--- |:--- |:--- |
| §2.1 Weighted adjacency-degree matrix (`def:weighted-adj`, Table 1 `tab:special-cases`) | `Papers/arxiv_2610_10107/Defs.lean` | `SimpleGraph.weightedAdjDegMatrix`, symmetry/Hermitian/trace/isomorphism invariance, and all 13 special cases in Table 1 (`0`, `1`, `degMatrix`, `adjMatrix`, `lapMatrix`, `signlessLapMatrix`, `normLapMatrix`, Randić, ABC, Sombor, `aAlphaMatrix`, `weightedAdjMatrix`, diagonal degree matrix). |
| §2.2 Polynomial sequence $P_{fg,n}$ (`def:Pfg`, `lem:Pfg-explicit`) | `Papers/arxiv_2610_10107/Defs.lean` | `SimpleGraph.treeRecPoly`, monicity and degree $n + 1$, complex and real characteristic-root closed forms (`eval_treeRecPoly_of_charRoot_ne`, `eval_treeRecPoly_of_four_mul_lt_sq`, repeated nonzero and zero root cases), Chebyshev second-kind reduction for $P_{L,n}$, and explicit monomial sum `Polynomial.Chebyshev.U_eq_sum_monomial`. |
| §2.3 Level parameters of $D_{n,k}$ and $B_{n,k}$ | `Papers/arxiv_2610_10107/Defs.lean` | `SimpleGraph.dendrimerTree`, `SimpleGraph.betheTree`, tree proofs (`isTree_dendrimerTree`, `isTree_betheTree`), exact vertex degrees, and level counts/ratios/differences $N_{n-j}, m_s, N'_{n-j}, m'_s$. |
| §3 Characteristic polynomials (`thm:D`, `thm:B`, `cor:special-cases`, Tables 2–3) | `Papers/arxiv_2610_10107/Charpoly.lean` | Layered Schur block elimination proving `charpoly_weightedAdjDegMatrix_dendrimerTree` (Theorem 3.1) and `charpoly_weightedAdjDegMatrix_betheTree` (Theorem 3.2), plus all special-case factorizations in Tables 2 and 3 ($L$, $L^+$, ABC, Randić, $A$, $A_\alpha$). |
| §4.0 Chebyshev reduction & root equations (`prop:cheb-roots`, `cor:D-L+`, `cor:B-L+`) | `Papers/arxiv_2610_10107/ChebyshevRoots.lean` | Chebyshev boundary root equivalences for $L/L^+$ and $A_\alpha$ ($\alpha \ne 1$), trigonometric and hyperbolic root equations, nonexistence on $(1, \infty)$ and $\pm 1$ checks, exact `rootMultiplicity` formulas on $D_{n,k}$ and $B_{n,k}$, and simple cosine roots of the Bethe end factor `betheLapEndFactor`. |
| §4.1 Positive semidefiniteness & energy equalities (`thm:gershgorin`, `prop:psd`, `cor:energy-eq`) | `Papers/arxiv_2610_10107/PosSemidefEnergy.lean`, `PaperLib/LinearAlgebra/Matrix/GershgorinDisc.lean` | Gershgorin union and isolated-disc multiplicity theorem (`Matrix.gershgorin_union_and_isolated`), $|\mathrm{tr}(A)| \le E(A)$ and equality iff nonzero eigenvalues share sign, Gershgorin PSD & trace-energy criterion for $A_{fg}$, explicit traces on $D_{n,k}$ and $B_{n,k}$ ($k \ge 3$ and $k = 2$), bipartite cospectrality of $L$ and $L^+$, and $E(L) = E(L^+) = 2|E|$, $E(A_\alpha) = 2\alpha|E|$ ($\alpha \ge 1/2$). |
| §5 Spectral gaps and interlacing | `Papers/arxiv_2610_10107/SpectralGapInterlacing.lean` | Exact $\lambda_1, \lambda_2$, trigonometric gap formulas, and $O(n^{-3})$ / $O(n^{-2})$ bounds for $A(B_{n,k})$ ($k \ge 3$ and $k = 2$), characterization of $\lambda_{\max}(A(D_{n,k}))$, strict Perron–Frobenius gap $\lambda_1(L^+) > \lambda_2(L^+)$ on connected graphs, layer-deletion interlacing for $A_{fg} = cI + c'A$ (with $N_0$-shifted repair and $D_{3,3} \to D_{2,3}$ counterexample), and the $L^+(D_{2,3})$ vs $L^+(D_{2,2})$ counterexample under changing $k$. |
| §6 Fewer distinct eigenvalues (`rmk:few-eigen`) | `Papers/arxiv_2610_10107/ChebyshevRoots.lean` | Adjacency cosine spectrum of $B_{n,k}$ ($k \ge 3$ and $k = 2$ via `betheTreeTwoIsoPathGraph`), $\lambda = 0$ factor coincidences, general $f(1,k)^2 = f(k,k)^2$ Chebyshev reduction, and the ABC $k = 2$ characterization (`abcWeight_sq_eq_iff_two`). |
| §7 Bounds of energy (`thm:energy-bound`, `thm:koolen-moulton`) | `Papers/arxiv_2610_10107/EnergyBounds.lean` | McClelland bound (`energy_weightedAdjDegMatrix_le_mcclelland`), explicit $\mathrm{tr}(A_{fg}^2)$ formulas on general graphs, $D_{n,k}$, and $B_{n,k}$, generalized and classical Koolen–Moulton bounds (`energy_weightedAdjDegMatrix_le_koolenMoulton`, `energy_le_koolenMoulton`), the $L^+(B_{1,k})$ threshold $k \le 12$, and concrete verification on $L^+(D_{2,3})$. |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.LinearAlgebra.Matrix 'Papers.arxiv_2610_10107'
lake exe runLinter --no-build PaperLib.LinearAlgebra.Matrix.GershgorinDisc 'Papers.arxiv_2610_10107'
lake exe axioms --module 'Papers.arxiv_2610_10107'
lake exe module-system PaperLib Papers
```
