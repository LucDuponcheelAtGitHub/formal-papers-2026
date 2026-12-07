# Note on Adjacency Spectra for Twice Punctured Hypercubes (`arXiv:2608.27887v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, *"Note on adjacency spectra for twice punctured hypercubes"* (`arXiv:2608.27887v1`). Every formalizable definition, proposition, theorem, lemma, remark, and concrete example in `hypercube_spectra.tex` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem`s, and zero open-conjecture hypotheses. All paper declarations reside inside `namespace Papers.arxiv_2608_27887`.

## Formalization Notes

None.

All formalizable propositions, lemmas, theorems, and remarks in Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, *Note on adjacency spectra for twice punctured hypercubes* (`arXiv:2608.27887v1`, `hypercube_spectra.tex`) hold mathematically as stated. Where results involve the twice-punctured hypercube $\hat{\hat{Q}}_n$ or the $(n - 1) \times (n - 1)$ principal submatrix $M$ obtained by deleting both the first and last rows and columns ($\mathbb{0}_n$ and $\mathbb{1}_n$) of the $(n + 1) \times (n + 1)$ matrix $K$, the standard standing assumption $1 \le n$ (and $2 \le n$ for the nontrivial boundary 1-skeleton isomorphism of $Z_{n-1}$) is stated explicitly in the Lean signatures.

## Source & Attribution

- **Title**: *Note on adjacency spectra for twice punctured hypercubes*
- **Authors**: Jang Soo Kim, Victor Reiner, and Laura Schoenzeit
- **Copyright**: Copyright © 2026 Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2608.27887 (formalized version: `arXiv:2608.27887v1`, uploaded August 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — canonical summary https://creativecommons.org/licenses/by/4.0/, full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_27887.lean` and `Papers/arxiv_2608_27887/*.lean`, together with `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2608.27887v1`, translating the paper's definitions, propositions, theorems, lemmas, remarks, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with Jang Soo Kim, Victor Reiner, or Laura Schoenzeit is implied.

## Mathematical Scope & Highlights

Motivated by a conjecture of Schoenzeit on the adjacency spectra of 1-skeleta of graphical zonotopes associated to minimally dependent vector configurations, the paper determines the complete adjacency eigenspace decompositions—including the coordinate-permutation action of the symmetric group $S_n$—for the $n$-dimensional hypercube graph $Q_n$ on $\mathbb{Z}_2^n$, the once-punctured hypercube $\hat{Q}_n$ on $\mathbb{Z}_2^n \setminus \{\mathbb{0}_n\}$, and the twice-punctured hypercube $\hat{\hat{Q}}_n$ on $\mathbb{Z}_2^n \setminus \{\mathbb{0}_n, \mathbb{1}_n\}$:

1. **Cycle Graphical Zonotopes and Skeleton Isomorphism (Section 1)**:
   - Models the cyclic difference generators $v_i = e_i - e_{i+1 \bmod n} \in \mathbb{R}^n$, proving that they sum to $0$, span the $(n - 1)$-dimensional zero-sum hyperplane $\{x \in \mathbb{R}^n : \sum_{i=1}^n x_i = 0\}$, and are minimally dependent (`Papers.arxiv_2608_27887.linearIndependent_cycleDiffVec_subtype`).
   - Constructs the cycle graphical zonotope $Z_{n-1}$ (`Papers.arxiv_2608_27887.cycleZonotope n`) as a Minkowski sum of segments and linear image of $[0, 1]^n$, characterizes its proper exposed faces via nonempty positive and negative sign sets, and establishes the Escobar–McWhirter boundary 1-skeleton graph isomorphism `Papers.arxiv_2608_27887.cycleZonotopeGraphIsoTwicePuncturedHypercube` (`cycleZonotopeGraph n ≃g twicePuncturedHypercubeGraph n` for all $2 \le n$), specializing to the hexagon $Z_2$ ($n = 3$, $6$ vertices) and rhombic dodecahedron $Z_3$ ($n = 4$, $14$ vertices).

2. **Hypercube Walsh Basis and Spectral Decomposition (Section 2, Proposition 1)**:
   - Formalizes $Q_n$ (`Papers.arxiv_2608_27887.zmodHypercubeGraph n`) on `Fin n → ZMod 2`, Hamming weight $\omega(u)$, the $S_n$-action (`Papers.arxiv_2608_27887.permZModCubeLin`), and Walsh character vectors $E_u$ with $(E_u)_v = (-1)^{u \cdot v}$.
   - Proves Proposition 1: pairwise orthogonality $(E_u, E_v) = 2^n \delta_{u,v}$, eigenvector equations $A_{Q_n} E_u = (n - 2\omega(u)) E_u$, eigenspace identification $V_{n-2k}$, multiplicities $\binom{n}{k}$, characteristic polynomial $\prod_{k=0}^n (X - (n - 2k))^{\binom{n}{k}}$, and $S_n$-equivariant linear equivalence between $V_{n-2k}$ and real functions on $k$-subsets of `Fin n` (`Papers.arxiv_2608_27887.hypercubeWeightSpaceEquivPowersetCard`).

3. **Common Walsh-Difference Eigenspaces, Radial Subspaces, and Kac Realizations (Section 3, Propositions 2–3)**:
   - Constructs the nested subspaces $\hat{\hat{V}} \le \hat{V} \le V$ (`Papers.arxiv_2608_27887.twicePuncturedCubeSpace`, `Papers.arxiv_2608_27887.puncturedCubeSpace`) and proves Proposition 2: for $u \neq v$ with $\omega(u) = \omega(v) = k$ ($1 \le k \le n - 1$), $E_u - E_v \in \hat{\hat{V}}$ is a common $(n - 2k)$-eigenvector of $A_{Q_n}, A_{\hat{Q}_n}, A_{\hat{\hat{Q}}_n}$, spanning the $(\binom{n}{k} - 1)$-dimensional subspace $\hat{\hat{V}}_{n-2k}$.
   - Defines Walsh weight sums $f_k = \sum_{\omega(u)=k} E_u$, radial spaces $U, \hat{U}, \hat{\hat{U}}$, and Hamming-slice indicator vectors $e_k$, proving Proposition 3 (`Papers.arxiv_2608_27887.radialIndicatorBasis`, `Papers.arxiv_2608_27887.puncturedIndicatorBasis`, `Papers.arxiv_2608_27887.twicePuncturedIndicatorBasis`) and realizing the restricted adjacency operators in these ordered bases as the transposed $(n + 1) \times (n + 1)$ Kac matrix $K$ and its $n \times n$ and $(n - 1) \times (n - 1)$ principal submatrices $L$ and $M$.

4. **Dodgson Condensation, Sign Alternation, and Main Spectral Theorem (Section 3 Theorem 4 & Section 4 Lemmas 5–6, Remarks 7–9)**:
   - Proves the Dodgson/Desnanot–Jacobi identity $K(x) M(x) = L(x)^2 - (n!)^2$, Lemma 5 ($L(x_m) = (-1)^m n!$ at $x_m = n - 2m$), Lemma 6 ($L'(x_m) = (-1)^m 2^{n-1} \sum_{j=m}^{n-m-1} j! (n - 1 - j)!$ for $0 \le m < n / 2$), and the sign alternation $\mathrm{sign}(M(x_m)) = (-1)^m$ (`Papers.arxiv_2608_27887.sign_eval_twicePuncturedKacCharpoly_kacRoot`).
   - Combines general tridiagonal spectral theory (similarity to a symmetric tridiagonal matrix when off-diagonal products $a_i c_i > 0$, Cauchy/Sturm strict root interlacing, and zero-diagonal sign symmetry) with sign alternation to prove all parts (i)–(vii) of Theorem 4 across `KacInterlacing.lean`, `CommonWeightRepresentation.lean`, and `MainTheorem.lean`, including strict interlacing of positive and negative roots of $M(x)$ and $K(x)$, $S_n$-equivariant identification of $\hat{\hat{V}}_{n-2k}$ with zero-sum functions on $k$-subsets (`Papers.arxiv_2608_27887.commonWeightSpaceEquivPowersetCardZeroSum`), complete eigenspace decompositions and characteristic polynomials of $\hat{Q}_n$ and $\hat{\hat{Q}}_n$, the even-$n$ zero-eigenspace $\hat{\hat{V}}_0 \oplus \ker(M)$ of dimension $\binom{n}{n/2}$, and the concrete $n = 4$ rhombic dodecahedron spectrum witness (`Papers.arxiv_2608_27887.rhombicDodecahedron_spectrum_witness`).
   - Formalizes Remark 7 ($4 \times 4$ centrosymmetric tridiagonal criterion $b > \sqrt{ac / 2}$ and failure at $(a, b, c) = (2, 1, 2)$), Remark 8 (connection between $L_k(n - 2m)$ and Krawtchouk polynomials $K_k(m; 1/2, n)$), and Remark 9 (bijective signed-word recurrence proof of $L_k(x_m)$ and Lemma 5).

## Module Structure

All modules are re-exported by the top-level umbrella `Papers/arxiv_2608_27887.lean` (`Papers.arxiv_2608_27887`), supported by reusable tridiagonal and Kac-matrix spectral theory in `PaperLib/LinearAlgebra/Matrix/`:

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `PaperLib/LinearAlgebra/Matrix/TridiagonalSpectrum.lean` | Prerequisite theory (Sec. 3) | `Finset.StrictlyInterlaces`, `Polynomial.HasStrictlyInterlacingRoots`, diagonal similarity of positive-product tridiagonal matrices to symmetric matrices, simple real roots, Cauchy strict interlacing for leading/trailing submatrices, zero-diagonal root symmetry and parity of $0$. |
| `PaperLib/LinearAlgebra/Matrix/KacMatrix.lean` | Prerequisite theory (Secs. 3–4) | Kac matrix $K^T$ (`Matrix.kacMatrix`) and transpose $K$ (`Matrix.kacMatrixTranspose`), principal submatrices $L_k, L, M$, Laplace recurrences, differential operator $\mathcal{K} = n t + (1 - t^2)\frac{d}{dt}$, Kac eigenpolynomials $f_{n,m}(t) = (1-t)^m(1+t)^{n-m}$, and $\det(X I - K) = \prod_{m=0}^n (X - (n - 2m))$. |
| `Papers/arxiv_2608_27887/CycleZonotope.lean` | Section 1 | Cyclic difference generators, zero-sum hyperplane, minimal dependence, cycle graphical zonotope $Z_{n-1}$, proper exposed faces, and sign-pattern realization via `cycleSignFunctional`. |
| `Papers/arxiv_2608_27887/ZonotopeSkeleton.lean` | Section 1 | Extreme points of $Z_{n-1}$, $n = 1$ sharpness contrast, vertex bijection with $\hat{\hat{Q}}_n$, Escobar–McWhirter 1-skeleton isomorphism `cycleZonotopeGraph n ≃g twicePuncturedHypercubeGraph n` ($2 \le n$), spectral transfer, and $Z_2 / Z_3$ specializations. |
| `Papers/arxiv_2608_27887/HypercubeSpectrum.lean` | Section 2 | Hypercube $Q_n$ on $\mathbb{Z}_2^n$, Hamming weight, $S_n$-action, Walsh basis $\{E_u\}$, Proposition 1, eigenspaces $V_{n-2k}$, and $S_n$-equivariant equivalence with $k$-subsets. |
| `Papers/arxiv_2608_27887/CommonEigenspaces.lean` | Section 3 | Punctured hypercubes $\hat{Q}_n, \hat{\hat{Q}}_n$, nested spaces $\hat{\hat{V}} \le \hat{V} \le V$, Proposition 2, and common eigenspaces $\hat{\hat{V}}_{n-2k}$. |
| `Papers/arxiv_2608_27887/RadialSubspaces.lean` | Section 3 | Walsh weight sums $f_k$, radial spaces $U, \hat{U}, \hat{\hat{U}}$, weight indicators $e_k$, Proposition 3, and orthogonal direct-sum decompositions. |
| `Papers/arxiv_2608_27887/KacMatrixRealizations.lean` | Section 3 | Action of $A_{Q_n}$ on $e_k$, invariance of $U, \hat{U}, \hat{\hat{U}}$, and matrix representations $K, L, M$ of the restricted adjacency operators. |
| `Papers/arxiv_2608_27887/SignAlternation.lean` | Section 4, Remarks 8–9 | Dodgson condensation $K(x) M(x) = L(x)^2 - (n!)^2$, Lemma 5, Lemma 6, $\mathrm{sign}(M(x_m)) = (-1)^m$, Remark 8 Krawtchouk identity, and Remark 9 combinatorial signed-word proof. |
| `Papers/arxiv_2608_27887/KacInterlacing.lean` | Section 3 Theorem 4(i)–(v) | Simple symmetric roots of $K, L, M$; strict interlacing of $(L, K)$, $(M, L)$, and signed roots of $(M, K)$; and characteristic polynomial bridges from radial operators to $K(x), L(x), M(x)$. |
| `Papers/arxiv_2608_27887/CommonWeightRepresentation.lean` | Section 3 Theorem 4(vi) | $S_n$-equivariant identification of $\hat{\hat{V}}_{n-2k}$ with zero-sum functions on $k$-subsets of `Fin n` modulo the trivial constant representation. |
| `Papers/arxiv_2608_27887/MainTheorem.lean` | Section 3 Theorem 4(vi)–(vii), Section 1 ($n=4$) | $1$-dimensional trivial-$S_n$ radial eigenspaces, full eigenspace decompositions, multiplicities, characteristic polynomial factorizations of $\hat{Q}_n$ and $\hat{\hat{Q}}_n$, even-$n$ zero-eigenspace $\hat{\hat{V}}_0 \oplus \ker(M)$, and $\hat{\hat{Q}}_4$ rhombic dodecahedron benchmark. |
| `Papers/arxiv_2608_27887/TridiagonalCounterexample.lean` | Section 1 ($n=3, 4$), Section 4 Remark 7 | Hexagon isomorphism $\hat{\hat{Q}}_3 \cong C_6$, explicit $n = 3, 4$ polynomials, and Remark 7 centrosymmetric $4 \times 4$ tridiagonal criterion $b > \sqrt{ac/2}$ with failure witness $(a, b, c) = (2, 1, 2)$. |

## Building and Verification

From the repository root:

```bash
lake build --no-ansi -q PaperLib.LinearAlgebra.Matrix.TridiagonalSpectrum PaperLib.LinearAlgebra.Matrix.KacMatrix 'Papers.arxiv_2608_27887'
lake exe runLinter --no-build PaperLib.LinearAlgebra.Matrix.TridiagonalSpectrum PaperLib.LinearAlgebra.Matrix.KacMatrix 'Papers.arxiv_2608_27887'
lake exe axioms --module 'Papers.arxiv_2608_27887'
```
