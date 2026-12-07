# On the Relation Between Global VAR Models and Matrix Time Series Models with Multiple Terms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, structural equivalences, Van Loan–Pitsianis
Kronecker rearrangement and rank characterizations, QR/SVD identifiability theory, blockwise
Kronecker term bounds, overidentification counts, alternating least-squares descent, and triangular
Cholesky covariance identification of `arXiv:2602.12710v1`.

## Formalization Notes

- In Section 1, Equation (1) (`main.tex` line 201), the lag-$p$ summation writes
  $A_{1,j_p} Y_{t-p} B_{p,j_p}'$, whereas line 204 ($A_{i,j_i} \in \mathbb{R}^{M \times M}$) and the
  vectorized Equation (2) (line 215, $B_{p,j_p} \otimes A_{p,j_p}$) specify $A_{p,j_p}$;
  `SatisfiesMAR` uses $A_{r,j}$ at lag $r$.
- In Section 3 (`main.tex` line 331), the illustrative $M = N = 2$ display for $B \otimes A$ repeats
  row-1 subscripts $a_{12}, a_{11}, a_{12}$ in row 2, whereas the rearranged display
  $\mathcal{R}(B \otimes A)$ on lines 335–341 carries the exact entries $a_{22}, a_{21}, a_{22}$.
  Similarly, line 344 writes $(MN^2) \times (MN)^2$ for the square $(MN)^2 \times (MN)^2$ selector
  matrix `kroneckerRearrangeSelector` linking $\mathrm{vec}(\mathcal{C})$ and
  $\mathrm{vec}(\mathcal{R}(\mathcal{C}))$.
- In Section 3 (`main.tex` lines 354–356), positive upper-trapezoidal QR identification of
  $\mathcal{R}(\mathcal{A}_1) = \mathcal{A}\mathcal{B}^\top$ with $\mathcal{A}^\top \mathcal{A} =
  I_J$ is unconditionally unique (`qr_factors_unique`) and exists without column permutation
  whenever the first $J$ columns of $\mathcal{R}(\mathcal{A}_1)$ are linearly independent
  (`existsUnique_qr_factors_of_leadingCols_linIndep`), while column-pivoted QR
  (`exists_cpqr_factors_of_rank_eq`) applies to every rank-$J$ matrix.
- In Section 4 (`main.tex` lines 443–446), the overidentification excess $N[(N - 2)p M^2 - N + 1]$
  is characterized sharply by `gvarOveridentDegree_pos_iff`: for $N > 2$, it is strictly positive
  if and only if $p M^2 \ge 2$ and $(p, M, N) \ne (2, 1, 3)$ (in particular, it is strictly
  positive for all $N > 2$, $p \ge 1$, $M \ge 2$, while at the boundary cases $p M^2 \le 1$ or
  $(p, M, N) = (2, 1, 3)$ it is non-positive). In lines 474–478, $\Sigma_{\varobslash}^{1/2}$ is
  formalized as the block-diagonal lower-triangular positive-diagonal Cholesky factor of
  $\Sigma_{\varobslash}$, so that $\mathcal{G}_0^{-1} \Sigma_{\varobslash}^{1/2}$ is the unique
  lower-triangular positive-diagonal Cholesky factor of $\mathcal{G}_0^{-1} \Sigma_{\varobslash}
  \mathcal{G}_0^{-\top}$.

## Source & Attribution

- **Title**: *On the relation between Global VAR Models and Matrix Time Series Models with Multiple Terms*
- **Author(s)**: Kurtulus Kidik and Dietmar Bauer
- **Copyright**: Copyright © 2026 Kurtulus Kidik and Dietmar Bauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12710 (`arXiv:2602.12710v1`, submitted 2026-02-13); arXiv math.ST (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2602_12710.lean` and `Papers/arxiv_2602_12710/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and proving its matrix time series, Global VAR, Kronecker rearrangement, identifiability, estimation, and covariance-identification results in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable mathematical definition, algebraic identity, model equivalence, Kronecker-rank
bound, identifiability condition, parameter-counting identity, alternating-optimization reduction,
and covariance factorization claim in Sections 1–5 of `arXiv:2602.12710v1` is formalized and proved
in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero
open-conjecture hypotheses:

- **Section 1 — Matrix Time Series, $\mathrm{MAR}_j(p)$ & Separable White Noise**:
  - Regional column slices $Y_{t,:,i}$, variable row slices $Y_{t,v,:}$, and columnwise
    vectorization $y_t = \mathrm{vec}(Y_t)$ indexed on $n \times m$ and on $\mathrm{Fin}(N M)$ via
    `finProdFinEquiv`.
  - Multi-term matrix autoregression $\mathrm{MAR}_j(p)$ (Equation (1)) and exact
    deterministic, sample-path, and almost-everywhere equivalence with structured vectorized
    $\mathrm{VAR}(p)$ (Equation (2)) having lag matrices
    $\mathcal{A}_r = \sum_{j=1}^{J_r} (B_{r,j} \otimes A_{r,j})$.
  - Measure-theoretic centered second-order vector white noise (`IsVectorWhiteNoise`), linear
    transformation invariance, separable innovation covariance $\mathbb{V}(u_t) = \Sigma_c \otimes
    \Sigma_r$, regional cross-covariance uncorrelatedness and block-diagonal structure when
    $\Sigma_c = I_N$, and concrete probability-space realizations.
- **Section 2 — Global VAR Models & Triangular Invertibility**:
  - Regional GVAR equations (Equation (3)), block-diagonal assembly (`Matrix.blockDiagRect`), and
    exact equivalence with the stacked vector GVAR equation (Equation (4)).
  - Variable-specific star variables (Equation (5)), equal-neighbor weights $1/(N - 1)$,
    homogeneous regional weight matrices $\tilde W = [W_1, \dots, W_N]^\top$, and stacked Kronecker
    link identity $\mathrm{vec}(Y_t^*) = (\tilde W \otimes \tilde I_M)\,\mathrm{vec}(Y_t)$.
  - Structural matrix $\mathcal{G}_0 = I_{MN} - \mathcal{B}_{0,\varobslash} W$, equivalence between
    stacked, structural, and reduced-form GVAR equations, nilpotency of $\mathcal{B}_{0,\varobslash}
    W$ under triangular regional ordering ($\omega_{n,j} = 0$ for $j \ge n$), guaranteed
    invertibility and determinant $1$ of $\mathcal{G}_0$ with explicit Neumann-series inverse, block
    lower-triangular closure of all vectorized matrices, and a non-triangular singular
    counterexample.
- **Section 3 — Van Loan–Pitsianis Rearrangement, Identifiability & Blockwise Kronecker Bounds**:
  - Reusable Van Loan–Pitsianis rearrangement operator $\mathcal{R}(B \otimes A) =
    \mathrm{vec}(A)\,\mathrm{vec}(B)^\top$ (`PaperLib.LinearAlgebra.Matrix.KroneckerRearrangement`)
    paired with paper-local bridges (`Rearrangement.lean`): block extraction `kroneckerBlock`, the
    orthogonal $\{0,1\}$ selector matrix `kroneckerRearrangeSelector` on vectorizations, and exact
    Kronecker-rank characterization $\mathcal{C} = \sum_{j=1}^J B_j \otimes A_j \iff
    \mathrm{rank}(\mathcal{R}(\mathcal{C})) \le J$ with the universal $(\min(M, N))^2$ bound.
  - Single-term scalar ambiguity, QR factor identifiability $\mathcal{R}(\mathcal{A}_1) =
    \mathcal{A}\mathcal{B}^\top$ (unconditional uniqueness, unpivoted existence and uniqueness under
    linearly independent leading columns, and unconditional column-pivoted QR), SVD factor
    identifiability up to $\pm 1$ column signs under distinct positive singular values, and exact
    identifiable parameter count $(M^2 + N^2) J - J^2$ with deficit $(MN)^2 - ((M^2 + N^2) J - J^2)
    = (M^2 - J)(N^2 - J)$.
  - Blockwise Kronecker term bounds of $N(N + 1)/2$ for block lower-triangular matrices,
    $N(N - 1)/2 + 1$ for lower-triangular $\mathcal{G}_0$, $N$ for $\mathcal{B}_{0,\varobslash} W$,
    and $N + 1$ for $\mathcal{G}_0$ under $W = \tilde W \otimes \tilde I_M$, together with sharpness
    witnesses.
- **Sections 4 & 5 — Model Hierarchy, Moment Overidentification, Alternating Estimation & Cholesky Identification**:
  - Nesting $\mathrm{GVAR} \subseteq \mathrm{MAR}_j(p) \subseteq \mathrm{VAR}(p)$, equivalence of
    maximal-term $\mathrm{MAR}_j(p)$ ($J = \min(M, N)^2$) with unrestricted $\mathrm{VAR}(p)$,
    $2N$-term Kronecker bound for $\mathcal{A}_{j,\varobslash} + \mathcal{B}_{j,\varobslash} W$, and
    strict intermediate separation witnesses when $2N < \min(M, N)^2$.
  - Structural identification residual equations, sample and population star-residual orthogonality
    equations, exact restriction minus parameter identity $N[(N - 2)p M^2 - N + 1]$ with sharp
    positivity characterization, simplex weight admissibility, and two-step alternating
    least-squares regressor decomposition with monotone non-increasing objective iterates.
  - Reduced-form innovation covariance $\mathcal{G}_0^{-1} \Sigma_{\varobslash} \mathcal{G}_0^{-\top}$,
    unique lower-triangular positive-diagonal Cholesky factor $\mathcal{G}_0^{-1}
    \Sigma_{\varobslash}^{1/2}$ in the triangular case, exact diagonal-block recovery and injective
    identification of $(\mathcal{G}_0, \Sigma_{\varobslash})$, and a joint non-degenerate stochastic
    witness ($N = 3, M = 2, p = 1$) simultaneously inhabiting every model equation and covariance
    assumption.

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 3 Tool 1 (reusable matrix infrastructure) | Van Loan–Pitsianis Kronecker rearrangement $\mathcal{R}$, Frobenius isometry, and Kronecker-rank characterization | [`PaperLib/LinearAlgebra/Matrix/KroneckerRearrangement.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/KroneckerRearrangement.lean) |
| Section 1 (Equations (1)–(2), lines 194–220) | Matrix slices, columnwise vectorization, $\mathrm{MAR}_j(p) \leftrightarrow \mathrm{VAR}(p)$ deterministic, sample-path, and a.e. equivalence, and parameter-count bound | [`Papers/arxiv_2602_12710/MatrixAutoregression.lean`](Papers/arxiv_2602_12710/MatrixAutoregression.lean) |
| Section 1 (lines 204–211) & Section 3 (lines 310–312) | Centered vector white noise, linear transformation invariance, separable covariance $\Sigma_c \otimes \Sigma_r$, joint witness, and single-term Kronecker scalar ambiguity | [`Papers/arxiv_2602_12710/SeparableWhiteNoise.lean`](Papers/arxiv_2602_12710/SeparableWhiteNoise.lean) |
| Section 2 (Equations (3)–(5), lines 223–284) | Regional & stacked GVAR, star-variable weights & Kronecker link $W = \tilde W \otimes \tilde I_M$, and structural/reduced-form $\mathcal{G}_0$ equivalences | [`Papers/arxiv_2602_12710/GlobalVAR.lean`](Papers/arxiv_2602_12710/GlobalVAR.lean) |
| Section 2 (lines 285–307), Section 3 (line 383), Section 4 (lines 468–478) | Triangular regional weights, block lower-triangular nilpotency & Neumann inverse of $\mathcal{G}_0$, lexicographic Cholesky bridge, and singular non-triangular counterexample | [`Papers/arxiv_2602_12710/TriangularGVAR.lean`](Papers/arxiv_2602_12710/TriangularGVAR.lean) |
| Section 3 (lines 314–381) & Section 4 (lines 397–399) | Block extraction `kroneckerBlock`, $\{0,1\}$ selector `kroneckerRearrangeSelector`, rearrangement bridges, and $(\min(M, N))^2$ Kronecker-rank bounds | [`Papers/arxiv_2602_12710/Rearrangement.lean`](Papers/arxiv_2602_12710/Rearrangement.lean) |
| Section 1 (line 218) & Section 3 (Tool 1, lines 314–356) | Factor matrices $\mathcal{A}, \mathcal{B}$, $(M^2+N^2)J - J^2$ parameter count, $(M^2-J)(N^2-J)$ deficit, and unpivoted/pivoted QR identifiability | [`Papers/arxiv_2602_12710/Identifiability.lean`](Papers/arxiv_2602_12710/Identifiability.lean) |
| Section 3 (Tool 1, lines 352–356) | Reduced SVD identifiability (`IsSVDIdentifiedFin`), `IsUnitaryReducedSVD` bridge, existence for rank-$J$ rearrangements, and uniqueness up to $\pm 1$ column signs | [`Papers/arxiv_2602_12710/SVDIdentifiability.lean`](Papers/arxiv_2602_12710/SVDIdentifiability.lean) |
| Section 3 (Tool 2, lines 358–395) | Blockwise Kronecker term bounds $N(N+1)/2$, $N(N-1)/2+1$, $N$, and $N+1$ together with sharpness witnesses | [`Papers/arxiv_2602_12710/BlockKroneckerBounds.lean`](Papers/arxiv_2602_12710/BlockKroneckerBounds.lean) |
| Section 4 (lines 396–427, 485–486) & Section 5 (lines 505–508) | $\mathrm{GVAR} \subseteq \mathrm{MAR}_j(p) \subseteq \mathrm{VAR}(p)$ hierarchy, maximal-term equivalence, $2N$-term structural lag bound, and strict separation witnesses | [`Papers/arxiv_2602_12710/ModelLinks.lean`](Papers/arxiv_2602_12710/ModelLinks.lean) |
| Section 4 (lines 428–466) | Structural identification residual equations, sample & population star-residual orthogonality, $N[(N-2)pM^2 - N + 1]$ count, simplex weights, and alternating LS descent | [`Papers/arxiv_2602_12710/StructuralIdentification.lean`](Papers/arxiv_2602_12710/StructuralIdentification.lean) |
| Section 4 (lines 468–478) | Reduced-form innovation covariance $\mathcal{G}_0^{-1}\Sigma_{\varobslash}\mathcal{G}_0^{-\top}$, Cholesky factorization $\mathcal{G}_0^{-1}\Sigma_{\varobslash}^{1/2}$, blockwise recovery, and joint $N=3, M=2$ stochastic witness | [`Papers/arxiv_2602_12710/CholeskyIdentification.lean`](Papers/arxiv_2602_12710/CholeskyIdentification.lean) |
| Umbrella re-export | Re-exports all eleven paper modules under `namespace Papers.arxiv_2602_12710` | [`Papers/arxiv_2602_12710.lean`](Papers/arxiv_2602_12710/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2602_12710
lake exe module-system Papers.arxiv_2602_12710
```
