# Noncommutative Algebraic Sets Are Not Generically NC Manifolds (`arXiv:2610.33425`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`, with zero `sorry` or custom axioms) of Jiachen Lu, *Noncommutative algebraic sets are not generically nc manifolds* (`arXiv:2610.33425v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `Noncommutative_algebraic_sets_are_not_generically_nc_manifolds_new.tex` (`arXiv:2610.33425v1`).

### 1. Primitive Multiplicative Order and `q ≠ 1` in Lemma 1.1 and Theorem 4.1

- **Source location**: Section 1, Lemma 1.1 (`lines 103–105`), and Section 4, Theorem 4.1 (`lines 428–430`, proof `lines 431–435`).
- **Note**:
  1. Lemma 1.1 states *"Let $q$ be a root of unity with $q^n = 1$. The non-commutative zero locus of $\{XY-qYX=0\}$ in $\mathbb{M}_d^2$ has dimension $d^2 + \lfloor\frac{d}{n}\rfloor$."* Without requiring $n$ to be the primitive multiplicative order of $q$ (and $q \ne 1$), any non-primitive multiple $n$ of the order satisfies $q^n = 1$ while changing $\lfloor d / n \rfloor$.
  2. Both Lemma 1.1 and Theorem 4.1 state that the commutative zero locus of $X Y - q Y X$ in $\mathbb{M}_d^2$ has dimension $d^2$. On `line 432`, the proof deduces $X Y = Y X = 0$ from $X Y - q Y X = 0$ and $X Y - Y X = 0$, which divides by $1 - q$ and therefore requires $q \ne 1$. At $q = 1$, the commutative zero locus is the entire commuting variety $\{(X, Y) \in M_d(\mathbb{C})^2 \mid X Y = Y X\}$, which has dimension $d^2 + d > d^2$.
- **Counterexamples**:
  - `Papers.arxiv_2610_33425.ncZeroCoordsAt_qCommutatorPoly_neg_one_pow_four_dim_ne` (`Errata.lean`): at $q = -1$, $n = 4$, and $d = 2$, $(-1)^4 = 1$ holds while the noncommutative zero locus has Zariski Krull dimension at least $5 \ne 2^2 + \lfloor 2 / 4 \rfloor = 4$.
  - `Papers.arxiv_2610_33425.commZeroCoordsAt_qCommutatorPoly_one_dim_ne_sq` (`Errata.lean`): at $q = 1$ and $d = 2$, the commutative zero locus has Zariski Krull dimension at least $6 \ne 2^2 = 4$.
- **Formalization**: `Papers.arxiv_2610_33425.ncZeroCoordsAt_qCommutatorPoly_dim_eq_of_isPrimitiveRoot` (`QCommutation.lean`) and `Papers.arxiv_2610_33425.ncZeroCoordsAt_qCommutatorPoly_dim_le_of_isPrimitiveRoot` (`QCommutationUpper.lean`) prove the standalone noncommutative Zariski Krull dimension $d^2 + \lfloor d / n \rfloor$ for every primitive $n$-th root of unity (`IsPrimitiveRoot q n`, `0 < n`), including $q = 1, n = 1$ (where $d^2 + \lfloor d / 1 \rfloor = d^2 + d$ matches the commuting variety). For the combined Lemma 1.1 statement, `Papers.arxiv_2610_33425.qCommutatorPoly_dim_eq_of_isPrimitiveRoot` (`QCommutation.lean`) assumes `IsPrimitiveRoot q n`, `0 < n`, and `q ≠ 1`, while `Papers.arxiv_2610_33425.commZeroCoordsAt_qCommutatorPoly_dim_eq` (`CommutativeLocus.lean`) proves the commutative dimension $d^2$ for every $q \ne 1$.

### 2. Nonzero Hypothesis `q ≠ 0` in Lemma 1.2

- **Source location**: Section 1, Lemma 1.2 (`lines 107–109`), and Section 4, proof of Lemma 1.2 (`lines 423–425`).
- **Note**: Lemma 1.2 states *"Let $q$ be an arbitrary complex number that is not a root of unity. Both the non-commutative zero locus of $\{XY-qYX=0\}$ and the commutative zero locus in $\mathbb{M}_d^2$ has dimension $d^2$."* For $q = 0$, $q^k = 0 \ne 1$ for every $k \ge 1$, so $0$ is not a root of unity; however, the equation becomes $X Y = 0$, whose noncommutative zero locus contains $\{(\operatorname{diag}(x_1, 0), \begin{pmatrix} 0 & 0 \\ y_1 & y_2 \end{pmatrix})\}$ conjugated by $\mathrm{GL}_d(\mathbb{C})$ and has dimension strictly larger than $d^2$ for $d \ge 2$.
- **Counterexample**: `Papers.arxiv_2610_33425.ncZeroCoordsAt_qCommutatorPoly_zero_dim_ne_sq` (`Errata.lean`) exhibits a $5$-dimensional polynomial image inside `ncZeroCoordsAt 2 {qCommutatorPoly 0}`, proving its Zariski Krull dimension is at least $5 \ne 2^2 = 4$.
- **Formalization**: `Papers.arxiv_2610_33425.qCommutatorPoly_dim_eq_of_not_isRootOfUnity` (`QCommutation.lean`) includes the hypothesis `q ≠ 0` together with `∀ k > 0, q ^ k ≠ 1`.

### 3. Irreducibility (`a d ≠ b c`) and Non-Degeneracy (`a ≠ 0 ∨ d ≠ 0`) in Theorem 1.3

- **Source location**: Section 1, Theorem 1.3 (`lines 111–118`), and Section 4, proof of Theorem 1.3 (`lines 448–458`).
- **Note**:
  1. Theorem 1.3 states the three-case classification for a general quadratic form $a X^2 + b X Y + c Y X + d Y^2$ without stating irreducibility in $\mathbb{C}\langle X, Y \rangle$ ($a d \ne b c$), although `line 457` explicitly invokes *"since $aX^2+bXY+cYX+dY^2$ is irreducible"*. When $a d = b c$ and $\Delta = (b + c)^2 - 4 a d \ne 0$, the quadratic factors into two linear forms (e.g. $(X + Y)(X + 2 Y) = X^2 + 2 X Y + Y X + 2 Y^2$ with $\Delta = 1$), so one square-root branch of $\Delta$ makes the denominator $\sqrt{\Delta} - b + c$ vanish while the other gives ratio $0$, yielding noncommutative zero-locus dimension $\ge 5 > 4$ at $d = 2$.
  2. In case (iii) ($\Delta = 0$), Theorem 1.3 states *"If $\Delta = 0$, all solutions commute and the dimension is $d^2$."* Without irreducibility ($a d \ne b c$), symmetric squares such as $(X - Y)^2 = X^2 - X Y - Y X + Y^2$ ($\Delta = 0$, $b = c = -1$) admit non-commuting nilpotent differences and dimension $\ge 6 > 4$ at $d = 2$. Even under irreducibility ($a d \ne b c$), when $a = d = 0$ (so $b + c = 0$, e.g. $X Y - Y X = 0$) the zero locus is the commuting variety with dimension $\ge 6 > 4$ at $d = 2$, and for $a \ne 0$ at matrix size $d_0 \ge 3$ non-commuting solutions exist (e.g. $X^2 + X Y - Y X = 0$ at $d_0 = 3$), although the Zariski Krull dimension remains $d_0^2$ whenever $a \ne 0 \vee d \ne 0$.
- **Counterexamples**:
  - `Papers.arxiv_2610_33425.ncZeroCoordsAt_homQuadFreePoly_reducible_counterexample` (`Errata.lean`): reducible $(a, b, c, d) = (1, 2, 1, 2)$ at $d_0 = 2$ ($\Delta = 1$, dimension $\ge 5 \ne 4$).
  - `Papers.arxiv_2610_33425.exists_noncommuting_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero` and `Papers.arxiv_2610_33425.ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ne_sq` (`Errata.lean`): symmetric $\Delta = 0$ form $(a, b, c, d) = (1, -1, -1, 1)$ at $d_0 = 2$ (non-commuting $2 \times 2$ solution and dimension $\ge 6 \ne 4$).
  - `Papers.arxiv_2610_33425.ncZeroCoordsAt_homQuadFreePoly_commutator_counterexample` (`Errata.lean`): irreducible $\Delta = 0$, $a = d = 0$ form $(a, b, c, d) = (0, 1, -1, 0)$ at $d_0 = 2$ (dimension $\ge 6 \ne 4$).
  - `Papers.arxiv_2610_33425.exists_noncommuting_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero_fin_three` (`QuadraticDiscZero.lean`): irreducible $\Delta = 0$ form $(a, b, c, d) = (1, 1, -1, 0)$ at $d_0 = 3$ admitting a non-commuting $3 \times 3$ matrix solution.
- **Formalization**: `Papers.arxiv_2610_33425.homQuadFreePoly_dim_eq_of_isPrimitiveRoot`, `homQuadFreePoly_dim_eq_of_not_isRootOfUnity`, and `homQuadFreePoly_main_disc_zero` (`QuadraticLocus.lean`) require `a * d ≠ b * c` and, for the $\Delta = 0$ dimension formula $d_0^2$, `a ≠ 0 ∨ d ≠ 0`, while proving commutativity of all solutions in case (iii) for $d_0 \le 2$ or $a = d = 0$.

### 4. Equality Case of the Pairwise-Minimum Sequence Inequality (Lemma 3.3)

- **Source location**: Section 3, Lemma 3.3 (`lines 195–201`, proof `lines 203–225`).
- **Note**: Lemma 3.3 states that equality holds in
  $$\sum_{i,j=1}^{k} \min\{m_i,m_j\} + \sum_{i,j=1}^{l}\min\{n_i,n_j\} \geq 2\sum_{i=1}^{k}\sum_{j=1}^{l}\min\{m_i,n_j\}$$
  *"only when $k = l$ and $m_i = n_i$ for all $i$."* As noted at the start of the proof (`line 204`), both sides are invariant under appending zeros and permuting entries, so equality holds more generally whenever the multisets of strictly positive entries of $(m_i)$ and $(n_j)$ coincide.
- **Counterexamples**:
  - `Papers.arxiv_2610_33425.sum_min_eq_twice_cross_of_perm_pos_ne` (`Errata.lean`): strictly positive sequences `![1, 2]` and `![2, 1]` of length $2$ achieve equality while differing pointwise.
  - `Papers.arxiv_2610_33425.sum_min_eq_twice_cross_of_zero_pad_length_ne` (`Errata.lean`): `![1]` (`Fin 1 → ℕ`) and `![1, 0]` (`Fin 2 → ℕ`) achieve equality while having $1 \ne 2$.
- **Formalization**: `Papers.arxiv_2610_33425.sum_min_self_add_sum_min_self_eq_iff` (`SequenceInequalities.lean`) proves equality if and only if every positive value $t > 0$ has identical multiplicity in $(m_i)$ and $(n_j)$ (and `sum_min_self_add_sum_min_self_eq_iff_exists_equiv` characterizes equality on positive sequences up to permutation).

## Source & Attribution

- **Title**: *Noncommutative algebraic sets are not generically nc manifolds*
- **Author(s)**: Jiachen Lu
- **Copyright**: Copyright © 2026 Jiachen Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33425 (`arXiv:2610.33425v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, intermediate lemmas, dimension formulas, proofs, and concluding remarks in `Noncommutative_algebraic_sets_are_not_generically_nc_manifolds_new.tex` (`arXiv:2610.33425v1`):

- **Noncommutative universe, NC functions, and NC manifolds (Sections 1–2)**: models $\mathbb{M}^n = \bigsqcup_{d \ge 1} M_d(\mathbb{C})^n$, free-algebra evaluation via `FreeAlgebra ℂ (Fin n)`, gradedness, direct-sum preservation, joint-similarity invariance, nc-sets, locally bounded / holomorphic nc-functions (via uniform local boundedness on Agler–McCarthy free basic open sets `freeBasicOpen δ` using `ncL2OpNorm`, implying levelwise Euclidean local boundedness), nc-mappings, nc-atlases, and nc-manifolds, together with Zariski Krull dimension and local/global $C^1$ Hausdorff-dimension obstructions against polynomial or smooth single-matrix parametrizations for all $d \ge 2$.
- **Sylvester equations, Jordan skeletons, and sequence inequalities (Section 3)**: proves the Sylvester unique-solvability spectral criterion, defines Jordan canonical form skeletons $\mathcal{J}$ and $\mathcal{J}_m$ (with the $d = 2$ disjoint decomposition), and proves both the two-sequence and cyclic multi-sequence pairwise-minimum inequalities along with exact equality characterizations.
- **Zariski Krull dimensions of $q$-commutator and homogeneous quadratic zero loci (Section 4)**: proves exact affine Zariski topological Krull dimensions for the noncommutative and commutative zero loci of $X Y - q Y X$ (when $q$ is a primitive $n$-th root of unity, giving $d^2 + \lfloor d / n \rfloor$ for the noncommutative locus including $q = 1, n = 1$, and $d^2$ for the commutative locus when $q \ne 1$; and when $q \ne 0$ is not a root of unity, giving $d^2$ for both), extends the classification to irreducible homogeneous quadratic polynomials $a X^2 + b X Y + c Y X + d Y^2$ across $\Delta \ne 0$ and $\Delta = 0$, and proves the concluding Möbius-transformation dimension lower bound $N^2 + \lfloor N / n \rfloor$ for $(c Y + d) X Y - (a Y + b) X = 0$.
- **Sharp boundary conditions (`## Formalization Notes` and `Errata.lean`)**: includes concrete matrix and finite-sequence counterexamples together with sharp amended hypotheses for non-primitive root exponents, $q = 1$ in the commutative case, $q = 0$ in the non-root-of-unity case, reducible or degenerate quadratic forms, and zero-padded / permuted sequences.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2610.33425v1`) |
|:--- |:--- |
| `Papers.arxiv_2610_33425.NCFreeNorm` | $L^2$-operator norm (`ncL2OpNorm`) on complex and block matrices, supporting Agler–McCarthy free basic open neighborhoods. |
| `Papers.arxiv_2610_33425.NCManifolds` | Section 1 (`lines 85–102`) & Section 2 (`lines 119–156`): `NCUniverse`, `freeEval`, `freeEvalNC`, `freeBasicOpen`, `ncZeroLocusAt`, `ncZeroLocus`, `commZeroLocusAt`, `IsNCSet`, `IsNCFun`, `IsLocallyBoundedNCFun`, `IsHolomorphicNCFun`, `IsNCMapping`, `NCChart`, `IsNCAtlas`, `IsNCManifold`, Pauli witnesses, and $d = 2$ algebraic/analytic obstructions. |
| `Papers.arxiv_2610_33425.RationalMapDim` | Affine Zariski Krull dimension upper bounds for images of rational maps via Jacobian rank (`topologicalKrullDim_zariskiClosure_image_rat_le`, `topologicalKrullDim_image_rat_le`). |
| `Papers.arxiv_2610_33425.RationalMapLowerBound` | Affine Zariski Krull dimension lower bounds from non-vanishing rational Jacobian minors (`le_topologicalKrullDim_of_rat_param_det_ne_zero`). |
| `Papers.arxiv_2610_33425.SequenceInequalities` | Section 3, Lemmas 3.3 (`lines 195–201`) and 3.4 (`lines 231–239`): two-sequence and cyclic multi-sequence pairwise-minimum inequalities and equality conditions. |
| `Papers.arxiv_2610_33425.SylvesterBlocks` | Section 3, Lemma 3.1 (`lines 158–160`) & Section 4 (`lines 307–364`): Sylvester unique-solvability criterion and kernel dimensions on Jordan blocks and Jordan normal matrices. |
| `Papers.arxiv_2610_33425.JordanSkeleton` | Section 3 (`lines 161–188`) & Section 4 (`lines 281–425`): Jordan skeletons $\mathcal{J}$, $\mathcal{J}_m$, $d = 2$ partition, finite orbit strata, and stratum rational Jacobian rank bounds. |
| `Papers.arxiv_2610_33425.CommutativeLocus` | Section 4, Theorem 4.1 (`lines 428–435`): exact Zariski Krull dimension $d^2$ of the commutative zero locus of $X Y - q Y X$ for $q \ne 1$. |
| `Papers.arxiv_2610_33425.QCommutationUpper` | Section 4 (`lines 281–425`): orbit-stratum covering and dimension upper bounds $d^2 + \lfloor d / n \rfloor$ (primitive $n$-th root of unity, including $q = 1, n = 1$) and $d^2$ ($q \ne 0$ non-root of unity). |
| `Papers.arxiv_2610_33425.QCommutation` | Section 1, Lemmas 1.1 (`lines 103–105`) and 1.2 (`lines 107–109`): exact Zariski Krull dimensions (including $q = 1, n = 1$ for the standalone noncommutative locus) and general-$d$ ($d \ge 2$) polynomial-image and local $C^1$/Hausdorff-dimension obstructions (`anticommPairSet_dimH_ge`, `anticomm_not_subset_image_contDiffOn`, `anticomm_not_subset_ball_image_contDiffOn`). |
| `Papers.arxiv_2610_33425.QuadraticDiscZero` | Section 1, Theorem 1.3 (iii) (`line 116`): Jacobson commutator-nilpotence reduction, commutativity for $d \le 2$ or $a = d = 0$, $d = 3$ non-commuting witness, and Zariski Krull dimension $d^2$ when $\Delta = 0$ and $a \ne 0 \vee d \ne 0$. |
| `Papers.arxiv_2610_33425.QuadraticLocus` | Section 1, Theorem 1.3 (`lines 111–118`) & Section 4 (`lines 448–458`): linear change-of-variables reduction for $\Delta \ne 0$ and unified homogeneous quadratic dimension theorems. |
| `Papers.arxiv_2610_33425.MobiusLocus` | Section 4, Remark 4.2 (`lines 459–473`): fractional linear matrix-power iteration and unconditional Zariski Krull dimension lower bound $N^2 + \lfloor N / n \rfloor$ for $(c Y + d) X Y - (a Y + b) X = 0$ whenever $M^n = I$. |
| `Papers.arxiv_2610_33425.Errata` | Compiling counterexamples on `Matrix (Fin 2) (Fin 2) ℂ` and `Fin k → ℕ` for the boundary cases documented in `## Formalization Notes`. |
