# Formalization of `arXiv:2601.15531`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point Iterations* by Felipe Atenas, Minh N. Dao, and Matthew K. Tam.

## Source & Attribution

- **Title**: *Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point Iterations*
- **Author(s)**: Felipe Atenas, Minh N. Dao, Matthew K. Tam
- **Copyright**: Copyright © 2026 Felipe Atenas, Minh N. Dao, Matthew K. Tam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15531 (`arXiv:2601.15531v2`, `final-arxiv.tex`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and remarks across Sections 1–5.2 and Appendix A of `final-arxiv.tex` (`arXiv:2601.15531v2`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero conditional conjecture hypotheses. Every formalization-specific declaration resides strictly inside `namespace Papers.arxiv_2601_15531`.

Paper-independent Hilbert-space prerequisites—conical $\eta$-averagedness (`MonotoneOperator.IsConicallyAveraged`), resolvent scaling-relocation and joint continuity, Kronecker spectral operator-norm bounds and pseudoinverse range projections, Opial sequences (`MonotoneOperator.IsOpialSeq`), and parametric demiclosedness (`MonotoneOperator.IsParametricallyDemiclosed`)—are developed in `PaperLib.Optimization.MonotoneOperator.ConicalAveraged`.

Section 6 (*Numerical experiments*) reports empirical constrained LASSO and nonnegative elastic net plots without mathematical theorems or proofs, and therefore lies outside formalization scope. Where `final-arxiv.tex` contains statement discrepancies or step-level oversights under standing assumptions, the sharp/repaired statements are proved and genuine-carrier counterexamples are formalized (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib.Optimization.MonotoneOperator.ConicalAveraged` | Sec. 2 (Lemma 2.1, Theorem 2.3, Corollary 2.5, Lemma 2.6) | `IsConicallyAveraged`, `IsOpialSeq`, `IsParametricallyDemiclosed`, `resolvent_relocate`, `continuousOn_resolvent`, `kroneckerActLp_mul_pinv_eq_sub_mean` |
| `Papers.arxiv_2601_15531.RelocatedFixedPoint` | Sec. 2–3 (Lemma 2.6, Lemma 2.7, Definition 3.1, Remarks 3.2–3.3, Lemma 3.4, Theorem 3.5, Remark 3.6) | `opial_approx_bounded_and_cluster`, `robbins_siegmund`, `IsFixedPointRelocator`, `relocAnchorSeq_mem_and_tendsto`, `relocIter_tendsto_toWeakSpace`, `relocIter_residual_complexity` |
| `Papers.arxiv_2601_15531.DistributedForwardBackward` | Sec. 4 (Assumption 4.1, Eqs. (8)–(10), Lemma 4.3, Eq. (11), Proposition 4.4) | `IsDistFBStand`, `fbResolvent`, `fbOp`, `fbOp_isConicallyAveraged`, `eMap`, `nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet` |
| `Papers.arxiv_2601_15531.DistributedRelocator` | Sec. 4 (Proposition 4.5, Proposition 4.6, parameter continuity) | `fbResolventLipCoeff`, `eMapLipConst`, `eMap_lipschitzWith`, `fbRelocator`, `fbRelocator_isFixedPointRelocator`, `fbOp_continuousOn` |
| `Papers.arxiv_2601_15531.DistributedAuxiliary` | Sec. 4 (Remark 4.9, Eq. (24)), App. A (Proposition A.1, Lemma A.2) | `summable_fbRelocatorLipConst_sub_one`, `distFBIterZ/W/X`, `distFBIter_tendsto_fixedPoint_and_ortho_zero`, `auxOpS`, `isMaximalMonotone_auxOpS`, `auxP_mem_auxOpS_and_sum_eq_zero` |
| `Papers.arxiv_2601_15531.DistributedConvergence` | Sec. 4 (Theorem 4.8), App. A (Proposition A.3) | `distFBIter_resolvent_asymptotics`, `distFBIter_convergence`, `distFBIter_convergence_of_finiteDimensional`, `distFBIter_residual_complexity` |
| `Papers.arxiv_2601_15531.DistributedCheapRelocator` | Sec. 4 (Proposition 4.11, inexpensive relocator & resolvent-recycling identity, Remark 4.12) | `fbCheapRelocator`, `fbCheapRelocatorLipConst`, `fbCheapRelocator_isFixedPointRelocator`, `fbCheapRelocator_recycle`, `distFBIterX_succ_zero_cheap`, `distFBIter_cheap_convergence`, `fbCheapRelocator_nonempty_witness` |
| `Papers.arxiv_2601_15531.GraphMatrices` | Sec. 5.1 (ordered digraphs, Assumption 5.1, Lemma 5.2 onto Laplacian decompositions & incidence matrices) | `IsOrderedDigraph`, `digraphIncMatrix`, `IsOntoLapDecomp`, `exists_isOntoLapDecomp`, `digraphIncMatrix_isOntoLapDecomp`, `graphFB_isDistFBStand_of_ontoDecomp`, `graphFB_isDistFBStand` |
| `Papers.arxiv_2601_15531.GraphOperator` | Sec. 5.1 (Lemma 5.2, graph forward-backward operator & half-scaling correspondence) | `graphFBResolventOfMatrix`, `graphFBOpOfMatrix`, `graphFBOpOfMatrix_eq_two_smul_fbOp_half`, `graphFBOpOfMatrix_isConicallyAveraged`, `graphFBResolvent`, `graphFBOp` |
| `Papers.arxiv_2601_15531.GraphDistributedFB` | Sec. 5.1 (Remark 5.3 spanning-tree graph relocator, generic Eq. (24) iteration) | `graphEMapTilde`, `graphRelocator`, `graphRelocatorLipConst`, `graphRelocator_isFixedPointRelocator`, `graphIter_convergence_of_relocator`, `graphIter_convergence` |
| `Papers.arxiv_2601_15531.GraphOntoRelocators` | Sec. 5.1 (Remark 5.3 general onto-decomposition & inexpensive graph relocators, convergence & non-tree $K_3^<$ witness) | `graphRelocatorOfMatrix`, `graphCheapRelocatorOfMatrix`, `graphRelocatorOfMatrix_isFixedPointRelocator`, `graphCheapRelocatorOfMatrix_isFixedPointRelocator`, `graphCheapRelocatorOfMatrix_recycle`, `graphIterOfMatrix_convergence`, `graphIterOfMatrix_cheap_convergence`, `graphOntoRelocators_nontree_witness` |
| `Papers.arxiv_2601_15531.GraphCheapRelocators` | Sec. 5.1 (Corollary 5.4(i)–(ii) inward/outward star relocators, resolvent recycling, Remark 5.5) | `summable_affineRelocatorLip_sub_one`, `inwardStarRelocator`, `outwardStarRelocator`, `inwardStarIter_convergence`, `outwardStarIter_convergence` |
| `Papers.arxiv_2601_15531.GraphSequentialRelocator` | Sec. 5.1 (Corollary 5.4(iii) sequential relocator, resolvent recycling, Remark 5.5, joint `n = 3` witness) | `sequentialDigraph`, `sequentialRelocator`, `sequentialRelocator_isFixedPointRelocator`, `sequentialIter_convergence`, `cheapRelocators_nonempty_witness_three` |
| `Papers.arxiv_2601_15531.RelocatedDavisYin` | Sec. 5.2 ($T^{DY}$, Davis–Yin relocator, Algorithm 1, Corollary 5.6, Remark 5.7) | `dyOp`, `dyRelocator`, `dyAlgoState`, `dyIter_convergence_sharp`, `dyIter_convergence`, `safeguardStepsize_tendsto_and_summable_posPart`, `dy_nonempty_witness` |
| `Papers.arxiv_2601_15531.ErrataDistributedCounterexamples` | Sec. 4 counterexample witnesses (Lemma 4.3, Proposition 4.4(iii)) | `errata_l_con_ave_omitting_triangular`, `errata_l_known_e_0_omitting_triangular` |
| `Papers.arxiv_2601_15531.ErrataAuxGraphCounterexamples` | Sec. 4–5.1 & App. A counterexample witnesses (Proposition 4.6, Lemma 5.2, Lemma A.2, Proposition A.3(ii)) | `errata_p_FPR_Q_noninjective_M`, `errata_l_aux_i_not_monotone`, `errata_l_aux_ii_and_p_aux_2_ii_printed_sums`, `errata_graph_change_of_variables` |
| `Papers.arxiv_2601_15531` | Root export barrel | Re-exports all 15 modules under `Papers.arxiv_2601_15531` |

## Verification

All checks run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2601_15531
```

## Formalization Notes

This section records the statement discrepancies and step-level oversights identified in the compiled LaTeX source (`final-arxiv.tex`, `arXiv:2601.15531v2`) of Felipe Atenas, Minh N. Dao, and Matthew K. Tam, *Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point Iterations*, together with the repaired Lean 4 statements and genuine-carrier counterexamples formalized on `ℝ` and `PiLp 2 _ ℝ` under the paper's standing assumptions.

All counterexamples and repaired theorems verify cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Omitted Triangularity Assumption in Lemma 4.3 and Proposition 4.4(iii) (`final-arxiv.tex` L504–506, L527–529, `arXiv:2601.15531v2`)

- **Printed statement**: Lemma 4.3 (`final-arxiv.tex` L504–506) assumes only Assumption 4.1(i)–(v) (omitting Assumption 4.1(vi)), and Proposition 4.4(iii) (`final-arxiv.tex` L527–529) assumes only Assumption 4.1(i), (ii), (iii), and (v) (omitting Assumption 4.1(vi) as well as maximal monotonicity of $A_i$ and $d_i > 0$).
- **Formalization note**: Evaluating `fbResolvent` requires strict lower triangularity of $N$ and $P$ and lower triangularity of $R$ so that forward-backward fixed points correspond to $\mathrm{zer}(\sum_i A_i + \sum_j B_j)$ and $T_{\theta, \gamma}$ admits the matrix representation used in the conical averagedness proof.
- **Counterexamples (`Papers.arxiv_2601_15531.errata_l_con_ave_omitting_triangular` and `Papers.arxiv_2601_15531.errata_l_known_e_0_omitting_triangular` in `ErrataDistributedCounterexamples.lean`)**: Replacing $N$ with the strictly upper-triangular matrix $N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ preserves all clauses of Assumption 4.1(i)–(v), yet:
  - With $A_i = \{0\}$, $B_0 = 0$ ($\beta = 1$), $\theta = 1$, $\gamma = 1/2$, `fbOp` acts as $(-3)\mathrm{Id}$, which violates conical $\frac{2}{2 - 1/2}$-averagedness (`errata_l_con_ave_omitting_triangular`).
  - With $A_0 = \{0\}$, $A_1 = \{1\}$, $B_0 = 0$, `z = -1/2` is a fixed point of `fbOp ... 1 1`, whereas $\mathrm{zer}(A_0 + A_1 + B_0) = \varnothing$ (`errata_l_known_e_0_omitting_triangular`).
- **Repaired statements**: `fbOp_isConicallyAveraged_of_stand` and `nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet_of_stand` (`DistributedForwardBackward.lean`) include full `IsDistFBStand` (with Assumption 4.1(vi) and $d_i > 0$).

### 2. Non-Injectivity of $\mathbf{M}$ in the Proof of Proposition 4.6 (`final-arxiv.tex` L596, `arXiv:2601.15531v2`)

- **Printed proof step**: The proof of Proposition 4.6 (`final-arxiv.tex` L596) writes that uniqueness of solutions to (19) follows from injectivity of $\mathbf{M}$.
- **Formalization note**: Assumption 4.1(i) specifies $\ker(M^*) = \mathbb{R}\mathbf{1}$, which determines the range of $M$ without restricting $\ker(M)$ when $m > n - 1$. The proposition itself remains unconditionally valid using the Moore–Penrose pseudoinverse formula (17).
- **Counterexample (`Papers.arxiv_2601_15531.errata_p_FPR_Q_noninjective_M` in `ErrataAuxGraphCounterexamples.lean`)**: On $n = 2, m = 2$, $M = \begin{pmatrix} 1/2 & 1/2 \\ -1/2 & -1/2 \end{pmatrix}$ together with $(d, N, P, R)$ satisfies all six clauses of `IsDistFBStand`, yet `(1, -1) ≠ 0` lies in $\ker(\mathbf{M})$.
- **Unconditional proof**: `fbRelocator_isFixedPointRelocator` (`DistributedRelocator.lean`) establishes Proposition 4.6 without assuming injectivity of $\mathbf{M}$.

### 3. Entrywise Nonnegativity of $P$ in Lemma A.2(i) (`final-arxiv.tex` L1030–1048, `arXiv:2601.15531v2`)

- **Printed statement**: Lemma A.2(i) (`final-arxiv.tex` L1030–1048) asserts that $F_i = \sum_{j=1}^{\min\{i-1,p\}} P_{ij} B_j$ is maximally monotone and hence $\mathcal{S}$ is maximally monotone, without requiring $P_{ij} \ge 0$.
- **Formalization note**: Negative entries $P_{ij} < 0$ reverse monotonicity of $B_j$, so $F_i$ and $\mathcal{S}$ need not be monotone even when every clause of Assumption 4.1 holds.
- **Counterexample (`Papers.arxiv_2601_15531.errata_l_aux_i_not_monotone` in `ErrataAuxGraphCounterexamples.lean`)**: On $n = 4, p = 2, m = 3$ with the sequential path graph `(d, M, N)`, $R = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \end{pmatrix}$, $P = \begin{pmatrix} 0 & 0 \\ 1 & 0 \\ 1 & 2 \\ -1 & -1 \end{pmatrix}$, $A_i = \{0\}$, and $B_j = \mathrm{Id}$, all clauses of `IsDistFBStand` hold, yet `auxOpS P A B` satisfies $\langle q - 0, p - 0 \rangle = -2 < 0$ at $q = (0,0,0,1)$, $p = (-1,-1,-1,-2) \in \mathcal{S}(q)$.
- **Repaired and unconditional theorems**: `isMaximalMonotone_auxOpS` (`DistributedAuxiliary.lean`) adds `∀ i j, 0 ≤ P i j`. Independently, `DistributedConvergence.lean` introduces an internal extended $(n + p)$-block maximally monotone skew-perturbed operator (`extOpS`), proving `distFBIter_resolvent_asymptotics` (Proposition A.3) and `distFBIter_convergence` (Theorem 4.8) unconditionally without sign constraints on $P$.

### 4. Coordinate Indices in Lemma A.2(ii) and Proposition A.3(ii) (`final-arxiv.tex` L1076, L1122, `arXiv:2601.15531v2`)

- **Printed equations**: Lemma A.2(ii) (`final-arxiv.tex` L1076) prints $\frac{1}{\gamma}\sum_{i=1}^n d_i \mathbf{u}_i^\gamma(\mathbf{z}) - \frac{1}{\gamma}\sum_{i=1}^n \sum_{j=1}^{i-1} N_{ij} \mathbf{x}_i^\gamma(\mathbf{z}) = 0$, and the proof of Proposition A.3(ii) (`final-arxiv.tex` L1122) rewrites the $\mathbf{u}$-sum as $\frac{1}{\gamma_k}\sum_{i=1}^n \bigl(\sum_{j=1}^{i-1} N_{ij} - d_i\bigr)\mathbf{x}_i^{\gamma_k}(\mathbf{z}_k) = 0$.
- **Formalization note**: By (9) and (11), the cancelled term is $\sum_{i=1}^n \sum_{j=1}^{i-1} N_{ij} \mathbf{x}_j^\gamma(\mathbf{z})$ (indexed by $j$, not $i$). Grouping by $\mathbf{x}_j$ yields $\sum_{j=1}^n \bigl(\sum_{i=j+1}^n N_{ij} - d_j\bigr)\mathbf{x}_j^{\gamma_k}(\mathbf{z}_k)$, whose scalar coefficients sum to $0$ by Assumption 4.1(v) and (vi) so the sum converges to $0$ asymptotically via Proposition A.1(ii), without vanishing identically for finite $k$.
- **Counterexample (`Papers.arxiv_2601_15531.errata_l_aux_ii_and_p_aux_2_ii_printed_sums` in `ErrataAuxGraphCounterexamples.lean`)**: For the 2-operator standing-assumption tuple with maximally monotone $A_0 = \{-1/2\}$, $A_1 = \mathrm{Id}$, $1$-cocoercive $B_0 = 0$ (which satisfies $\mathrm{zer}(A_0 + A_1 + B_0) = \{1/2\} \neq \varnothing$, as required by Proposition A.3), $\gamma = 1$, and `z = 0`, the printed Lemma A.2(ii) left-hand side equals `1/3 ≠ 0` and the printed Proposition A.3(ii) sum equals `-1/6 ≠ 0`.
- **Repaired statements**: `auxP_mem_auxOpS_and_sum_eq_zero` (`DistributedAuxiliary.lean`) and `distFBIter_resolvent_asymptotics` (`DistributedConvergence.lean`).

### 5. Edge Count and Change of Variables in Lemma 5.2 (`final-arxiv.tex` L763, L766, `arXiv:2601.15531v2`)

- **Printed proof**: The proof of Lemma 5.2 writes $|\mathcal{E}| = p = n - 1$ (`final-arxiv.tex` L763, whereas $|\mathcal{E}| \ge n - 1$ in general and $p = n - 1$ is the number of cocoercive operators $B_1, \dots, B_{n-1}$) and writes the change of variables (`final-arxiv.tex` L766) as $\gamma \gets 2\gamma$, $\theta \gets 2\theta$, $\mathbf{z} \gets 2\mathbf{z}$.
- **Formalization note**: Under the paper's `new ← old` reparameterization reading (matching $Q_{\delta \gets \gamma}$), $\gamma \gets 2\gamma, \theta \gets 2\theta, \mathbf{z} \gets 2\mathbf{z}$ is valid and expresses the graph operator at $(\theta, \gamma, \mathbf{z})$ via half-scaling of the Section 4 operator: since $d_i = \kappa_i / 2$, substituting $\gamma \mapsto \gamma/2$ and $\mathbf{z} \mapsto \mathbf{z}/2$ into `fbResolvent` gives `graphFBResolventOfMatrix`, and `graphFBOpOfMatrix G S h A B θ γ z = 2 • fbOp ... (θ/2) (γ/2) (z/2)`.
- **Substitution-direction check (`Papers.arxiv_2601_15531.errata_graph_change_of_variables` in `ErrataAuxGraphCounterexamples.lean`)**: Conversely, if $\gamma \gets 2\gamma, \theta \gets 2\theta, \mathbf{z} \gets 2\mathbf{z}$ were read literally as substituting $(2\theta, 2\gamma, 2\mathbf{z})$ into the Section 4 formulas, on `dyDigraph` ($n = 2$) with $A_0 = \mathrm{Id}$, $A_1 = \{0\}$, $B_0 = 0$, $\theta = \gamma = 1$, and $z = 1$, evaluating `fbResolvent` and `fbOp` at $(2\theta, 2\gamma, 2z)$ gives `4/5 ≠ 1/2` at coordinate $0$ of the resolvent and disagrees with `graphFBOp` at coordinate $0$.
- **Explicit half-scaling bridge**: `graphFBResolventOfMatrix_eq_fbResolvent_half`, `graphFBOpOfMatrix_eq_two_smul_fbOp_half`, `graphFBResolvent_eq_fbResolvent_half`, and `graphFBOp_eq_two_smul_fbOp_half` (`GraphOperator.lean`).

---

### Minor Notational & Conservative-Bound Notes

1. **Proof index typos (`final-arxiv.tex` L448, L1118)**: In Remark 3.6 (`final-arxiv.tex` L448), $\beta_k$ prints $\mathcal{L}_{\gamma_{k+1}\gets\gamma_k}$ instead of $\mathcal{L}_{\gamma_{k+1}\gets\gamma_k}^2$; in the proof of Proposition A.3(ii) (`final-arxiv.tex` L1118), $\sum_{t=1}^{j-1} R_{jt}\mathbf{x}_i^\gamma(\mathbf{z})$ prints upper limit $j - 1$ instead of $j$ (the statement and (15) use $t \le j$).
2. **Davis–Yin stepsize range (Corollary 5.6, `final-arxiv.tex` L892–895)**: Corollary 5.6 states the conservative interval $\Gamma \subseteq (0, 2/\beta)$ and $\liminf_k (2 - \beta\gamma_k - 2\theta_k) > 0$, whereas conical averagedness of `graphFBOp` at $\mu = \beta$ (`dyCocoConstant_eq`) yields the sharp interval $(0, 4/\beta)$ and $\liminf_k (4 - \beta\gamma_k - 2\theta_k) > 0$. Both the sharp theorem (`dyIter_convergence_sharp`) and the source $(0, 2/\beta)$ specialization (`dyIter_convergence`) are proved in `RelocatedDavisYin.lean`.
