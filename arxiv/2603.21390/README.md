# Structural Redundancy in Subspace Network Coding via Atomic Decompositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematics in `arXiv:2603.21390` (`Sections 3–9`), proved in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2603_21390`.

## Formalization Notes

This document records four mathematical statement and proof discrepancies identified while
formalizing David Ramirez, Elvis Cabrera, and Jyrko Correa-Morris,
*Structural Redundancy in Subspace Network Coding via Atomic Decompositions* (`arXiv:2603.21390`,
`main.tex`). Each item cites its exact location in the compiled
preprint, provides a compiling Lean 4 counterexample on canonical vector-space carriers satisfying
the paper's standing assumptions, and points to the sharp amended theorem proved in the
formalization.

---

### 1. Section 5.3, Theorem 5.2 (`main.tex`, lines 545–566): Identity of Indiscernibles for $d_{\mathfrak{N}}$ on Dimensions $\le 1$

- **Compiled source location (`arXiv:2603.21390`)**: Section 5.3, Theorem 5.2 (unlabelled Metric Theorem,
  `main.tex`, lines 545–548) and the *Identity of indiscernibles* step of its proof (`main.tex`,
  lines 562–566).
- **Note**: The theorem states that
  $$d_{\mathfrak{N}}(S, T) = \mathfrak{N}(S) + \mathfrak{N}(T) - 2\,\mathfrak{N}(S \cap T)$$
  is a metric on the full subspace lattice $\mathcal{L}(V)$ of a finite-dimensional vector space $V$
  over $\mathbb{F}_q$. In lines 564–565, the proof argues that $d_{\mathfrak{N}}(S, T) = 0$ implies
  $\mathfrak{N}(S) = \mathfrak{N}(S \cap T) = \mathfrak{N}(T)$ and concludes by isotonicity that
  $S = S \cap T = T$. However, both the $0$-dimensional subspace $\{0\}$ (whose unique minimal
  atomic decomposition is $\emptyset$) and every $1$-dimensional atom $A = \langle v \rangle$ (whose
  unique minimal atomic decomposition is $\{A\}$) satisfy $\mathfrak{N}(\{0\}) = \mathfrak{N}(A) = 1$
  (`atomicDecompCount q 0 = 1` and `atomicDecompCount q 1 = 1`). Consequently, any two distinct
  subspaces $S, T \le V$ with $\dim S \le 1$ and $\dim T \le 1$ (including any two distinct
  $1$-dimensional lines when $\dim V \ge 2$) satisfy $S \cap T = \{0\}$ and
  $$d_{\mathfrak{N}}(S, T) = 1 + 1 - 2 \cdot 1 = 0$$
  despite $S \neq T$.
- **Lean 4 counterexamples (`Papers/arxiv_2603_21390/Supermodularity.lean`)**:
  - `Papers.arxiv_2603_21390.exists_ne_and_atomicDist_eq_zero`: whenever $1 \le \dim_F V$, there exist distinct
    subspaces $S \neq T$ in `Submodule F V` with `atomicDist S T = 0`.
  - `Papers.arxiv_2603_21390.exists_ne_bot_and_ne_and_atomicDist_eq_zero`: whenever $2 \le \dim_F V$, there
    exist distinct nonzero subspaces $S, T \neq \bot$ with `atomicDist S T = 0`.
  - `Papers.arxiv_2603_21390.exists_ne_and_atomicDist_eq_zero_fin_two_zmod_two`: concrete witness in
    $\mathbb{F}_2^2$ given by the two coordinate lines $\langle e_0 \rangle \neq \langle e_1 \rangle$.
- **Sharp amended statements (`Papers/arxiv_2603_21390/Supermodularity.lean`)**:
  - `Papers.arxiv_2603_21390.atomicPseudoMetricSpace`: $d_{\mathfrak{N}}$ defines a `PseudoMetricSpace` on the
    full subspace lattice `Submodule F V` (nonnegativity, symmetry, $d_{\mathfrak{N}}(S, S) = 0$, and
    the triangle inequality all hold unconditionally).
  - `Papers.arxiv_2603_21390.atomicDist_eq_zero_iff`: $d_{\mathfrak{N}}(S, T) = 0$ if and only if either
    $S = T$ or both $\dim_F S \le 1$ and $\dim_F T \le 1$.
  - `Papers.arxiv_2603_21390.atomicDist_eq_zero_iff_of_two_le` and `Papers.arxiv_2603_21390.atomicMetricSpaceTwoLe`:
    whenever $\dim_F S \ge 2$ (or $\dim_F T \ge 2$), $d_{\mathfrak{N}}(S, T) = 0 \iff S = T$, so
    $d_{\mathfrak{N}}$ defines a genuine `MetricSpace` on $\{S \le V : 2 \le \dim_F S\}$.

---

### 2. Section 9, Proposition 2 (`main.tex`, lines 931–982): Tie Case at $\dim(U \cap S) = 1$

- **Compiled source location (`arXiv:2603.21390`)**: Section 9, Proposition 2
  (`main.tex`, lines 931–935) and lines 957–981 of its proof.
- **Note**: For a constant-dimension code $\mathcal{C} \subseteq \mathcal{G}_q(N, k)$, the
  proposition states that whenever a classical subspace-distance minimum-distance decoder $M_1$
  reconstructs the transmitted codeword $S \in \mathcal{C}$ from a received subspace $U$ (in the
  strict unique-nearest sense $d(U, S) < d(U, S_i)$ for all $S_i \in \mathcal{C} \setminus \{S\}$,
  equation (5), `main.tex`, line 942), an atomic minimum-distance decoder $M_2$ also reconstructs $S$.
  In lines 960–979, the proof assumes a competing output $S_j \neq S$ of $M_2$ satisfies the strict
  inequality $d_{\mathfrak{N}}(U, S_j) < d_{\mathfrak{N}}(U, S)$ (omitting ties
  $d_{\mathfrak{N}}(U, S_j) = d_{\mathfrak{N}}(U, S)$) and invokes strict monotonicity of
  $\mathfrak{N}(\cdot)$ with respect to dimension. Because $\mathfrak{N}(0) = \mathfrak{N}(1) = 1$,
  if $\dim(U \cap S) = 1$ and $\dim(U \cap S_j) = 0$ for another codeword $S_j \in \mathcal{C}$ (with
  $k \ge 2$, where subspaces do admit redundant atomic decompositions), then
  $d(U, S) = \dim U + k - 2 < \dim U + k = d(U, S_j)$ (so every classical minimum-distance decoder
  $M_1$ outputs $S$), whereas
  $$d_{\mathfrak{N}}(U, S) = \mathfrak{N}(U) + f(k) - 2 = d_{\mathfrak{N}}(U, S_j),$$
  creating a tie under $d_{\mathfrak{N}}$ so that a valid atomic minimum-distance decoder $M_2$ can
  output $S_j \neq S$.
- **Lean 4 counterexample (`Papers/arxiv_2603_21390/Comparison.lean`)**:
  - `Papers.arxiv_2603_21390.exists_constantDimCode_subspaceUnique_not_atomicUnique`: constructs
    the constant-dimension $2$ code $\mathcal{C} = \{S_1, S_2\}$ in $\mathbb{F}_2^5$ with
    $S_1 = \langle e_0, e_1 \rangle$ and $S_2 = \langle e_2, e_3 \rangle$, together with an explicit
    `AtomicOperatorChannel` transmitting $S_1$ via the redundant $3$-atom decomposition
    $\{\langle e_0 \rangle, \langle e_1 \rangle, \langle e_0 + e_1 \rangle\}$ ($1$ surviving atom
    $\langle e_0 \rangle$, $1$ disjoint inserted atom $\langle e_4 \rangle$) producing
    $U = \langle e_0, e_4 \rangle$. Every `IsSubspaceMinDistDecoder C M₁` outputs $S_1$
    ($d(U, S_1) = 2 < 4 = d(U, S_2)$), while $d_{\mathfrak{N}}(U, S_1) = 4 = d_{\mathfrak{N}}(U, S_2)$
    and an explicit `IsAtomicMinDistDecoder C M₂` outputs $M_2(U) = S_2 \neq S_1$.
- **Sharp amended statements (`Papers/arxiv_2603_21390/Comparison.lean`)**:
  - `Papers.arxiv_2603_21390.isAtomicMinDist_of_unique_subspaceMinDist`: unconditionally for all intersection
    dimensions, if $S \in \mathcal{C}$ uniquely minimizes $d(U, \cdot)$ on a constant-dimension code
    $\mathcal{C}$, then $d_{\mathfrak{N}}(U, S) \le d_{\mathfrak{N}}(U, T)$ for all
    $T \in \mathcal{C}$ (no competing codeword is strictly closer under $d_{\mathfrak{N}}$).
  - `Papers.arxiv_2603_21390.unique_atomicMinDist_of_unique_subspaceMinDist_of_two_le`,
    `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist`, and
    `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist_of_dist_le`: under the mild
    overlap condition $2 \le \dim_F(U \cap S)$ (equivalently $d(U, S) + 4 \le \dim_F U + k$), $S$ is
    the strict unique minimizer of $d_{\mathfrak{N}}(U, \cdot)$ on $\mathcal{C}$ and every atomic
    minimum-distance decoder $M_2$ outputs $S$.
  - `Papers.arxiv_2603_21390.forall_isAtomicMinDistDecoder_eq_iff_two_le_of_nontrivial`: on any nontrivial
    constant-dimension code where $S \in \mathcal{C}$ uniquely minimizes $d(U, \cdot)$, every atomic
    minimum-distance decoder outputs $S$ if and only if $2 \le \dim_F(U \cap S)$.

---

### 3. Section 5.1, Proof of Theorem 5.1 (`main.tex`, lines 489–520): Intermediate Factorial–Power Claim

- **Compiled source location (`arXiv:2603.21390`)**: Section 5.1, proof of Theorem 5.1(i)
  (`main.tex`, lines 489–520).
- **Note**: Theorem 5.1 itself is true as stated. In its proof,
  lines 489–492 state the standalone claim that for all $t \le n_S$,
  $$q^{t(n_W - n_S) + t^2} \ge \frac{(n_W + t)!\,(n_S - t)!}{n_W!\,n_S!},$$
  and lines 511–519 prove it by induction on $t = 0, \dots$ assuming $(n_W + k + 1) > (n_S - k)$ at
  every step $k < t$. Without recording the intersection condition $n_S - t = n_{S \wedge W} \le n_W$
  (and even with $n_S - t \le n_W$, at intermediate inductive steps $k < t$ when
  $n_W + 2k + 1 \le n_S$, e.g. $k = 0$ whenever $n_W < n_S$), the step hypothesis
  $n_W + k + 1 > n_S - k$ need not hold, and the stated inequality for general $t \le n_S$ can fail:
  at $q = 2, t = 1, n_W = 1, n_S = 5$, the left-hand side is $2^{-3} = 1/8$ while the right-hand
  side is $\frac{2! \cdot 4!}{1! \cdot 5!} = 2/5 > 1/8$.
- **Lean 4 counterexample (`Papers/arxiv_2603_21390/Supermodularity.lean`)**:
  - `Papers.arxiv_2603_21390.supermodular_proof_intermediate_counterexample`: certifies
    $2^{1 \cdot (1 - 5) + 1^2} < \frac{(1 + 1)!\,(5 - 1)!}{1!\,5!}$ over $\mathbb{Q}$.
- **Unconditional proof of Theorem 5.1 (`Papers/arxiv_2603_21390/Supermodularity.lean`)**:
  - `Papers.arxiv_2603_21390.minAtomicCount_mul_le_inf_mul_sup`,
    `Papers.arxiv_2603_21390.isLogSupermodular_minAtomicCount`, and
    `Papers.arxiv_2603_21390.minAtomicCount_add_le_inf_add_sup`: prove Theorem 5.1(i) and Theorem 5.1(ii) in full
    generality without extra hypotheses via the discrete log-convexity inequality
    $f(k + 1)^2 \le f(k)\,f(k + 2)$ (`Papers.arxiv_2603_21390.atomicDecompCount_sq_le_mul_of_finiteField`) and
    outward shift monotonicity (`Papers.arxiv_2603_21390.atomicDecompCount_shift_ineq`).

---

### 4. Section 8, Theorem 8.1 (`main.tex`, lines 876–884 & 896–903): Dual $q$-Binomial Equality Claim and Punctured Subspace Dimension

- **Compiled source location (`arXiv:2603.21390`)**: Section 8, Theorem 8.1
  (`main.tex`, lines 869–884) and its proof (`main.tex`, lines 896–903).
- **Note**: For a constant-dimension code $\mathcal{C} \subseteq \mathcal{G}_q(N, k)$ with
  effective distance $\delta_{\mathrm{eff}} = k - s^\star$, Theorem 8.1 states
  $$|\mathcal{C}| \le \begin{bmatrix} N - \delta_{\mathrm{eff}} + 1 \\ k \end{bmatrix}_q$$
  and writes `"Equivalently,"`
  $$|\mathcal{C}| \le \begin{bmatrix} N - \delta_{\mathrm{eff}} + 1 \\ N - k \end{bmatrix}_q,$$
  justifying this equivalence in lines 902–903 via $\begin{bmatrix} n \\ k \end{bmatrix}_q =
  \begin{bmatrix} n \\ n - k \end{bmatrix}_q$ with $n = N - \delta_{\mathrm{eff}} + 1$. However,
  $n - k = N - \delta_{\mathrm{eff}} + 1 - k$, which equals $N - k$ only when
  $\delta_{\mathrm{eff}} = 1$; for $\delta_{\mathrm{eff}} \ge 2$ and $0 < k < N$, the two Gaussian
  binomial coefficients are generally unequal. In addition, lines 896–901 state that intersecting
  each codeword $X \in \mathcal{C}$ with a fixed $(N - \delta_{\mathrm{eff}} + 1)$-subspace
  $H \le V$ embeds $\mathcal{C}$ into the $k$-subspaces of $H$; in fact $\dim(X \cap H)$ has lower
  bound $k + (N - \delta_{\mathrm{eff}} + 1) - N = s^\star + 1$ and need not equal $k$.
- **Lean 4 counterexamples (`Papers/arxiv_2603_21390/SingletonBound.lean`)**:
  - `Papers.arxiv_2603_21390.singleton_dual_bound_ne_counterexample`: at $q = 2, N = 7, k = 3,
    \delta_{\mathrm{eff}} = 2$ ($n = 6$),
    $\begin{bmatrix} 6 \\ 3 \end{bmatrix}_2 = 1395 \neq 651 =
    \begin{bmatrix} 6 \\ 4 \end{bmatrix}_2$.
  - `Papers.arxiv_2603_21390.exists_constantDimCode_singleton_dual_bound_ne`: exhibits an explicit nontrivial
    constant-dimension $3$ code $\mathcal{C} \subseteq \mathcal{G}_2(7, 3)$ on $\mathbb{F}_2^7$ with
    $\delta_{\mathrm{eff}} = 2$ realizing these two distinct upper bounds.
- **Complete proof of both upper bounds (`Papers/arxiv_2603_21390/SingletonBound.lean`)**:
  - Both upper bounds in Theorem 8.1 are nonetheless true for every nontrivial constant-dimension code
    and are proved together in `Papers.arxiv_2603_21390.atomic_singleton_bound`:
    1. Selecting an $(s^\star + 1)$-dimensional subspace inside $X \cap H \le H$ for an
       $(N - \delta_{\mathrm{eff}} + 1)$-subspace $H \le V$ yields an injection giving
       $|\mathcal{C}| \le \begin{bmatrix} N - \delta_{\mathrm{eff}} + 1 \\ s^\star + 1 \end{bmatrix}_q
       = \begin{bmatrix} N - \delta_{\mathrm{eff}} + 1 \\ N - k \end{bmatrix}_q$
       (`Papers.arxiv_2603_21390.ncard_le_qBinom_dual_of_pairwise_finrank_inf_le`).
    2. Applying the same puncturing bound to the dual annihilator code
       $\{X^\perp : X \in \mathcal{C}\} \subseteq \mathcal{G}_q(N, N - k)$ in `Module.Dual F V`
       yields $|\mathcal{C}| \le \begin{bmatrix} N - \delta_{\mathrm{eff}} + 1 \\ k \end{bmatrix}_q$
       (`Papers.arxiv_2603_21390.ncard_le_qBinom_of_pairwise_finrank_inf_le`).

## Source & Attribution

- **Title**: Structural Redundancy in Subspace Network Coding via Atomic Decompositions
- **Authors**: David Ramirez, Elvis Cabrera, Jyrko Correa-Morris
- **Copyright**: Copyright © 2026 David Ramirez, Elvis Cabrera, Jyrko Correa-Morris (retained under
  the source license)
- **Source**: https://arxiv.org/abs/2603.21390 (`arXiv:2603.21390v1`, `math.CO`, 2026-03-22; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2603_21390.lean` and
  `Papers/arxiv_2603_21390/` together with `Papers/arxiv_2603_21390/README.md` and
  `## Formalization Notes` are an AI-generated formalization adapted from the source
  preprint by translating its mathematical definitions, statements, proofs, and worked examples into
  machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical sections (`Sections 3–9`) of `arXiv:2603.21390` in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
megatheorems (`Sections 1, 2, 10` are introductory, related-work, and concluding prose):

1. **Minimal Atomic Decompositions in $\mathcal{L}(V)$ (`Section 3`)**:
   - Atoms of `Submodule F V` (`isAtom_submodule_iff_finrank_eq_one`), atomic decompositions
     (`IsAtomicDecomposition`), minimal atomic decompositions (`IsMinAtomicDecomposition`), and
     characterization via nonzero basis selections
     (`isMinAtomicDecomposition_iff_forall_choice_basis`).
   - Unordered bases (`IsUnorderedBasis`), atom-set equivalence (`basisAtomSetoid`), explicit
     bijection `minAtomicEquivQuotientBasis` between minimal atomic decompositions of $S$ and
     $\mathcal{B} / {\sim}$, exact counting formulas
     $$\mathfrak{N}(S) = |\mathcal{B} / {\sim}| = \frac{|\mathcal{B}|}{(q - 1)^n}
       = \frac{\prod_{i=0}^{n-1}(q^n - q^i)}{n!\,(q - 1)^n}$$
     (`minAtomicCount_eq_card_quotient`, `minAtomicCount_eq_card_unorderedBasis_div`,
     `minAtomicCount_eq_atomicDecompCount`, `minAtomicCount_cast_eq_formula`), and constructive
     isotonicity (`exists_injective_minAtomicDecomposition_of_le`, `minAtomicCount_mono`).
2. **The Atomic Operator Channel (`Section 4`)**:
   - Redundant atomic decompositions (`IsRedundantAtomicDecomposition`, requiring
     $\dim_F S < |\mathfrak{a}_S|$) and the channel model `AtomicOperatorChannel` with surviving
     atoms $\mathfrak{a}_S' \subseteq \mathfrak{a}_S$, disjoint atomic insertions $B_j \cap S =
     \{0\}$, error space $E = \bigvee_j B_j$, received subspace $U$, erasure count
     $|\mathfrak{a}_S| - |\mathfrak{a}_S'|$, and surviving subspace $S' = S \cap U$.
3. **The $\mathfrak{N}$-Induced Distance, Supermodularity, and Evaluation Complexity (`Section 5`)**:
   - Log-supermodularity $\mathfrak{N}(S)\,\mathfrak{N}(T) \le \mathfrak{N}(S \cap T)\,\mathfrak{N}(S
     + T)$ (`minAtomicCount_mul_le_inf_mul_sup`, `isLogSupermodular_minAtomicCount`) and additive
     supermodularity $\mathfrak{N}(S) + \mathfrak{N}(T) \le \mathfrak{N}(S \cap T) + \mathfrak{N}(S
     + T)$ (`minAtomicCount_add_le_inf_add_sup`).
   - The $\mathfrak{N}$-induced distance $d_{\mathfrak{N}}(S, T) = \mathfrak{N}(S) + \mathfrak{N}(T)
     - 2\,\mathfrak{N}(S \cap T)$ (`atomicDist`), its `PseudoMetricSpace` structure on the full
     subspace lattice (`atomicPseudoMetricSpace`), exact zero-distance characterization
     `atomicDist_eq_zero_iff`, and genuine `MetricSpace` structure on subspaces of dimension at
     least $2$ (`atomicMetricSpaceTwoLe`).
   - Computable instrumented Gauss–Jordan elimination (`rowReduceCounted`, `rankWithOps`) and
     generator-matrix evaluation (`evalAtomicDistFromGenerators`) computing $d_{\mathfrak{N}}(S, T)$
     in at most $60 n^3$ field operations for $m_S, m_T \le n$ (`evalAtomicDistFromGenerators_snd_le`,
     `worstCaseEvalOps_isBigO`).
4. **Codes, Atomic Error Measures, and Minimum-Distance Decoding (`Sections 6–7`)**:
   - Minimum distance $D(\mathcal{C})$ (`atomicMinDist`), attainment on nontrivial codes, atomic
     erasure cost $\epsilon(S, S')$, insertion cost $\iota(U, S')$, total atomic error
     $\delta(U, S)$, additive decomposition $\delta(U, S) = \epsilon(S, S') + \iota(U, S')$
     (`atomicTotalError_eq_erasure_add_insertion`), decoder existence
     (`exists_isAtomicMinDistDecoder`), and unique recovery whenever
     $2\,d_{\mathfrak{N}}(U, S) < D(\mathcal{C})$ (`AtomicOperatorChannel.error_erasure_correction`),
     with active intended-domain witnesses over $\mathbb{F}_2^6$ and $\mathbb{F}_2^5$.
5. **Singleton-Type Bound (`Section 8`)**:
   - Constant-dimension distance reduction $d_{\mathfrak{N}}(X, Y) = 2(f(k) - f(\dim(X \cap Y)))$,
     effective threshold $s^\star$ (`atomicSingletonMaxInter`) and effective distance
     $\delta_{\mathrm{eff}} = k - s^\star$ (`atomicSingletonEffDist`), and both primal and dual
     Gaussian-binomial Singleton bounds $|\mathcal{C}| \le \binom{N - \delta_{\mathrm{eff}} + 1}{k}_q$
     and $|\mathcal{C}| \le \binom{N - \delta_{\mathrm{eff}} + 1}{N - k}_q$
     (`atomic_singleton_bound`).
6. **Comparison with Dimension-Based Decoding (`Section 9`)**:
   - Constant-dimension comparison between classical minimum-distance decoders (`M₁`,
     `IsSubspaceMinDistDecoder`) and atomic minimum-distance decoders (`M₂`,
     `IsAtomicMinDistDecoder`): unconditional optimality preservation
     (`isAtomicMinDist_of_unique_subspaceMinDist`) and sharp unique recovery iff
     $2 \le \dim_F(U \cap S)$ (`IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist`,
     `forall_isAtomicMinDistDecoder_eq_iff_two_le_of_nontrivial`).
   - Complete verification of the mixed-dimension example on $\mathbb{F}_{257}^4$ where classical
     subspace-distance decoding outputs $S_2 \neq S_1$ ($1 < 2$) while $d_{\mathfrak{N}}$ decoding
     recovers $S_1$ ($66{,}304 < 48{,}397{,}976{,}503{,}040$,
     `exampleF257_subspace_fails_atomic_recovers`).

Four boundary and algebraic discrepancies in the preprint (along with compiling counterexamples and
sharp amended statements) are documented in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section | Module | Summary |
|:--- |:--- |:--- |
| Sections 3.1, 3.3, 4, 5.2, 6, 7, 8, 9 | `Papers/arxiv_2603_21390/Defs.lean` | Core predicates (`IsAtomicDecomposition`, `IsMinAtomicDecomposition`, `IsRedundantAtomicDecomposition`, `IsUnorderedBasis`), `AtomicOperatorChannel`, `minAtomicCount`, `atomicDecompCount`, `atomicDist`, `atomicMinDist`, error costs, decoder predicates, and concrete witnesses |
| Sections 3.2–3.3 | `Papers/arxiv_2603_21390/AtomicCount.lean` | Basis-choice characterization of minimal atomic decompositions, quotient bijection with $\mathcal{B} / {\sim}$, closed-form formula for $\mathfrak{N}(S)$, step recurrence, strict monotonicity for $\dim \ge 1$, and constructive isotonicity |
| Sections 5.1, 5.3 | `Papers/arxiv_2603_21390/Supermodularity.lean` | Log-supermodularity and supermodularity of $\mathfrak{N}$, `atomicPseudoMetricSpace`, zero-distance characterization, restricted `atomicMetricSpaceTwoLe`, and Section 5.1 / 5.3 counterexamples |
| Section 5.4 | `Papers/arxiv_2603_21390/Complexity.lean` | Generator-matrix row spaces, vertical stacking, instrumented Gauss–Jordan rank computation in $\le 7 m n \min\{m, n\}$ field operations, and $O(n^3)$ evaluation of $d_{\mathfrak{N}}(S, T)$ |
| Sections 6–7 | `Papers/arxiv_2603_21390/Decoding.lean` | Minimum-distance attainment and positivity, distortion decomposition $\delta(U, S) = \epsilon(S, S') + \iota(U, S')$, decoder existence, unique-decoding theorem, and $\mathbb{F}_2^6$ / $\mathbb{F}_2^5$ channel witnesses |
| Section 8 | `Papers/arxiv_2603_21390/SingletonBound.lean` | Constant-dimension reduction, $s^\star$ and $\delta_{\mathrm{eff}}$, primal and dual $q$-binomial puncturing Singleton bounds, and dual-symmetry counterexample |
| Section 9 | `Papers/arxiv_2603_21390/Comparison.lean` | Constant-dimension comparison between classical and atomic minimum-distance decoders, $\dim(U \cap S) = 1$ tie counterexample on $\mathbb{F}_2^5$, and the worked $\mathbb{F}_{257}^4$ mixed-dimension example |
| Umbrella | `Papers/arxiv_2603_21390.lean` | Re-exports all seven modules |
