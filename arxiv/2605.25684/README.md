# Transference of Ergodic Properties of Operators via Matrix Actions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Daniel Santacreu and Pablo Sevilla-Peris, *"Transference of ergodic properties of operators via matrix actions"* (`arXiv:2605.25684v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Coverage

This formalization covers all definitions, propositions, lemmas, remarks, theorems, corollaries, and counterexamples of Sections 1–6 of the preprint across real and complex locally convex spaces (`[RCLike 𝕜]`):

- **Section 1 (Preliminaries and Matrix Actions)**: Lower-triangular matrix actions $(A x)_n = \sum_{k=0}^n a_{nk} x_k$ and $(A \mathcal{T})_n = \sum_{k=0}^n a_{nk} T_k$, $A$-boundedness, $A$-nullity, $A$-ergodicity, uniform $A$-ergodicity, Cesàro averages $M_0$, identity matrix $\mathrm{id}$, and probability matrices (`Papers.arxiv_2605_25684.Basic`).
- **Section 2 (Transference via (*C))**: Row-$\ell^1$-boundedness condition $(*C)$, equivalence with boundedness of $B A^{-1}$ for triangle matrices, and Schubert-type transference of $A$-boundedness and $A$-nullity (`Papers.arxiv_2605_25684.Basic`).
- **Section 3 (Transference via (*2C) and (*3C))**: Column-nullity condition $(*2C)$, operator-valued Schubert transference from $A$-nullity to $B$-nullity, condition $(*3C)$, and transference from $A$-boundedness to $B$-nullity (`Papers.arxiv_2605_25684.Basic`).
- **Section 4 (Mean Ergodic Theorems for Probability Matrices)**: $A$-stability, matrix Eberlein mean ergodic theorem (`eberlein_tfae`), weak relative-compactness criteria on locally convex and barrelled spaces, backward difference matrix $\Delta$, the alternating repeated-average counterexample (`not_isMatrixStable_neg_id_alternatingRepeatMatrix`), reflexive and semi-reflexive transference theorems (`opMatrixErgodic_implications`, `isOpMatrixErgodic_iff_of_reflexive`, `IsOpMatrixErgodic.of_pairProp`, `isOpMatrixErgodic_of_isOpMatrixBounded_of_reflexive`, `isOpMatrixErgodic_of_isMatrixStable_of_reflexive`), and Montel / semi-Montel uniform $A$-ergodicity theorems (`Papers.arxiv_2605_25684.Ergodic`).
- **Section 5 (Variants of Classical Notions)**: Positive-weight probability matrices $M_w$, explicit bidiagonal inverses $M_w^{-1}$, power-weighted family $M_p$, exponential matrix $M_{\exp}$, two-sided asymptotic bounds for $S(n, p)$ across $p < -1$, $p = -1$, and $p > -1$, comparisons between $\mathrm{id}$, $M_p$, and $M_{\exp}$, Cesàro-boundedness equivalences across $p > -1$, and mean-ergodicity equivalences across $p > -1$ (`Papers.arxiv_2605_25684.Weighted`, `Papers.arxiv_2605_25684.Variants`).
- **Section 6 (Passing from Boundedness to Ergodicity)**: The `(BE)`-property, sufficient criterion via $(*C)$ and $(*3C)$, pairs $(\mathrm{id}, M_0)$ and $(M_0, M_{-1})$ (Cesàro-boundedness implies $M_{-1}$-ergodicity on reflexive spaces), and the intermediate subexponential matrix $M_f$ for $f(x) = e^{2\sqrt{x}} / \sqrt{x}$ satisfying both $(\mathrm{id}, M_f)$ and $(M_f, M_0)$ (`Papers.arxiv_2605_25684.Applications`).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2605_25684` | Root umbrella re-exporting all modules |
| `Papers.arxiv_2605_25684.Basic` | Matrix actions, boundedness/ergodicity predicates, $(*C)$, $(*2C)$, $(*3C)$ |
| `Papers.arxiv_2605_25684.Ergodic` | Matrix Eberlein theorem, $\Delta$ identities, reflexive and Montel transference |
| `Papers.arxiv_2605_25684.Weighted` | Weighted matrices $M_w$, inverses $M_w^{-1}$, $M_p$, $M_{\exp}$, $S(n, p)$ bounds |
| `Papers.arxiv_2605_25684.Variants` | Section 5 comparisons and $M_p$ equivalences for boundedness and ergodicity |
| `Papers.arxiv_2605_25684.Applications` | Section 6 `(BE)`-property, $M_0 \to M_{-1}$, and subexponential weight $M_f$ |
| `Papers.arxiv_2605_25684.Errata` | Compiling counterexamples for the two Section 3 statement discrepancies |

## Formalization Notes

The following two statement discrepancies appear in Section 3 of Daniel Santacreu and Pablo Sevilla-Peris, *"Transference of ergodic properties of operators via matrix actions"* (`arXiv:2605.25684v1`, `SantacreuSevilla_final.tex`):

1. **Matrix–operator characterization of `(*C)`, `(*2C)`, and `(*3C)` (`Proposition \ref{cpeb}`, `SantacreuSevilla_final.tex` lines 255–264)**
   - **Preprint statement**: Given any lower triangular matrices $A$, $B$, and $C$ satisfying $CA = B$, the pair $(A, B)$ satisfies `(*C)` (respectively `(*2C)`, `(*3C)`) if and only if $C \colon \ell_\infty \to \ell_\infty$ is continuous (respectively $C \colon c_0 \to c_0$ is continuous, $C \colon \ell_\infty \to c_0$ is compact).
   - **Note**: Because the definitions of `(*C)`, `(*2C)`, and `(*3C)` quantify existentially over all lower triangular solutions $C_0$ to $C_0 A = B$, when $A$ is not invertible an arbitrary solution $C$ to $CA = B$ need not satisfy the corresponding operator property even though $(A, B)$ satisfies the pair property via a different solution $C_0$. For instance, taking $A = B = 0$ and $C = I$, all three matrices are lower triangular, $CA = B$, and $(0, 0)$ satisfies `(*3C)` (witnessed by $C_0 = 0$), yet $C = I$ maps $(1, 1, 1, \ldots) \in \ell_\infty$ to $(1, 1, 1, \ldots) \notin c_0$ and hence is neither a bounded operator $\ell_\infty \to c_0$ nor compact.
   - **Counterexample and formalization**: `erratum_cpeb_counterexample` (`Papers/arxiv_2605_25684/Errata.lean`) formally verifies the counterexample $A = B = 0$, $C = I$. In `Papers/arxiv_2605_25684/Basic.lean`, we formalize both the unconditional matrix-level equivalences for $C$ (`cpeb_matrix_bounded`, `cpeb_matrix_bounded_clm`, `cpeb_matrix_c0`, `cpeb_matrix_c0_clm`, `cpeb_matrix_compact`) and the repaired pair-level equivalences under invertibility of $A$ (`cpeb_of_isTriangleMatrix_bounded`, `cpeb_of_isTriangleMatrix_bounded_clm`, `cpeb_of_isTriangleMatrix_c0`, `cpeb_of_isTriangleMatrix_c0_clm`, `cpeb_of_isTriangleMatrix_compact`).

2. **Coordinate-projection test sequence for `(*2C)` (`Theorem \ref{pato}`, `SantacreuSevilla_final.tex` lines 364–401)**
   - **Preprint statement**: For invertible lower triangular $A$ and lower triangular $B$, `(iv)` ($A^{-1}\mathcal{E}$ is $B$-null on $c_0$, where $\mathcal{E}_n x = \langle e_n, x \rangle e_n = x_n e_n$) is equivalent to `(i)` ($(A, B)$ satisfies `(*2C)`).
   - **Note**: In the proof of `(iv) ⇒ (i)` (`SantacreuSevilla_final.tex` lines 389–391), the sup-norm $\big\| \sum_{i=0}^n c_{ni} \langle e_i, z(n) \rangle e_i \big\|_\infty$ in $c_0$ is evaluated as $\big| \sum_{i=0}^n c_{ni} z(n)_i \big|$, whereas for pairwise orthogonal basis vectors $e_i$ the $c_0$-norm of $\sum_{i=0}^n c_{ni} z(n)_i e_i$ is $\max_{0 \le i \le n} |c_{ni} z(n)_i|$. Taking $A = I$ and $B_{n,k} = (n + 1)^{-1/2}$ for $k \le n$ ($0$ for $k > n$), for every $x \in c_0$ we have $\|(B(A^{-1}\mathcal{E}))_n x\|_\infty = \max_{0 \le k \le n} (n + 1)^{-1/2} |x_k| \le (n + 1)^{-1/2} \|x\|_\infty \to 0$, so $A^{-1}\mathcal{E}$ is $B$-null on $c_0$; however, the $n$-th row $\ell^1$-norm of $C = BA^{-1} = B$ is $\sum_{k=0}^n (n + 1)^{-1/2} = (n + 1)^{1/2} \to \infty$, so $(A, B)$ fails both `(*C)` and `(*2C)`.
   - **Counterexample and formalization**: `erratum_pato_counterexample` (`Papers/arxiv_2605_25684/Errata.lean`) formally verifies the counterexample $A = I$, $B_{n,k} = (n + 1)^{-1/2}$. In `Papers/arxiv_2605_25684/Basic.lean`, we formalize the valid implication `(i) ⇒ (iv)` for $\mathcal{E}_n$ (`pato_forward_original`) and restore the full four-way equivalence (`pato_tfae`) by replacing $\mathcal{E}_n x = x_n e_n$ with the rank-one coordinate shift $\mathcal{F}_n x = x_n e_0$ (`c0CoordZeroCLM`), which aligns all coordinates on $e_0$.

## Source & Attribution

- **Title**: *Transference of ergodic properties of operators via matrix actions*
- **Authors**: Daniel Santacreu, Pablo Sevilla-Peris
- **Source**: `arXiv:2605.25684v1` — <https://arxiv.org/abs/2605.25684>
- **Copyright**: Copyright © 2026 Daniel Santacreu and Pablo Sevilla-Peris (retained by the authors).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided "as is", without warranty of any kind, express or implied, as set forth in Section 5 of the CC BY 4.0 license.
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2605_25684.lean` and `Papers/arxiv_2605_25684/*.lean`), and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by Daniel Santacreu or Pablo Sevilla-Peris is implied.
