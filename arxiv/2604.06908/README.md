# Quantum Relative-$\alpha$-Entropies: A Structural and Geometric Perspective (`arXiv:2604.06908v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the finite-dimensional quantum and classical divergence framework introduced by Sayantan Roy, Atin Gayen, Aditi Kar Gangopadhyay, and Sugata Gangopadhyay (`arXiv:2604.06908v1`).

## Formalization Notes

All entries below document mathematical discrepancies and notational clarifications observed when formalizing `arXiv:2604.06908v1` (`Quantum_relative_alpha_enropy.tex`). Each statement discrepancy is accompanied by a compiling Lean 4 counterexample satisfying the source's standing finite-dimensional density-matrix assumptions, together with the amended theorem proved under standard Lean axioms.

### 1. Remark 2 (lines 480–491): Support Condition for Finiteness

- **Source statement**: Claims $S_\alpha(\rho \Vert \sigma) < \infty$ for all $\alpha > 0$, $\alpha \neq 1$, if and only if $\operatorname{supp}(\rho) \cap \operatorname{supp}(\sigma) \neq \emptyset$.
- **Note**: By Definition 1 (lines 354–368), $S_\alpha(\rho \Vert \sigma)$ is set to $+\infty$ whenever $\operatorname{supp}(\rho) \not\subseteq \operatorname{supp}(\sigma)$ for all $\alpha > 0$, $\alpha \neq 1$. Hence nontrivial intersection $\operatorname{supp}(\rho) \cap \operatorname{supp}(\sigma) \neq \{0\}$ does not suffice for finiteness. Conversely, for the unguarded trace expression $\operatorname{Tr}(\rho \sigma^{\alpha-1})$ at $\alpha > 1$, positivity holds if and only if $\operatorname{supp}(\rho)$ and $\operatorname{supp}(\sigma)$ are non-orthogonal, which can happen even when $\operatorname{supp}(\rho) \cap \operatorname{supp}(\sigma) = \{0\}$.
- **Counterexamples & repairs** (`Papers/arxiv_2604_06908/Properties.lean`):
  - `exists_remark2_nontrivial_inter_infinite`: constructs $\rho = \frac{1}{2} I_2$ and $\sigma = \operatorname{diag}(1, 0)$ with $\operatorname{supp}(\rho) \cap \operatorname{supp}(\sigma) \neq \{0\}$ and `quantumRelAlphaEntropy α ρ σ = ⊤` for all $\alpha \in \mathbb{R}$.
  - `exists_remark2_trivial_inter_pos_trace_gt_one`: constructs $\rho = \operatorname{diag}(1, 0)$ and $\sigma = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ with $\operatorname{supp}(\rho) \cap \operatorname{supp}(\sigma) = \{0\}$, yet $\operatorname{Re}\,\operatorname{Tr}(\rho \sigma^{2-1}) = \frac{1}{2} > 0$ and `quantumRelAlphaEntropyReal 2 ρ σ = 2 * Real.log 2`.
  - Sharp characterizations: `IsDensityMatrix.quantumRelAlphaEntropy_lt_top_iff_supportSubspace_le` and `IsDensityMatrix.re_trace_mul_rpow_sub_one_pos_iff_not_isOrtho`.

### 2. Proof of Lemma 4 (Eq. (19) and Step 2, lines 543–609)

- **Source statement**: The statement of Lemma 4 ($S_\alpha(\rho \Vert \sigma) \ge 0$ with equality iff $\rho = \sigma$) holds unconditionally. However, two intermediate bounds in the printed proof do not hold in the stated parameter regimes:
  1. Eq. (19) (lines 545–550) asserts $\operatorname{Tr}(\rho \sigma^{\alpha-1}) \ge (\operatorname{Tr} \rho^\alpha)^{1/\alpha} (\operatorname{Tr} \sigma^\alpha)^{(\alpha-1)/\alpha}$ for all $\alpha > 0$, $\alpha \neq 1$. When $\alpha > 1$, the negative multiplier $\alpha / (1 - \alpha) < 0$ reverses this trace bound relative to $S_\alpha(\rho \Vert \sigma) \ge 0$.
  2. Step 2 (lines 594–598) writes $\sum_{i,j} p_i q_j^{\alpha-1} M_{ij} \ge \sum_{i,j} p_i q_j^{\alpha-1}$ for $0 < \alpha < 1$ (and $\le$ for $\alpha > 1$), where $M_{ij} = |\langle x_i | y_j \rangle|^2$ is doubly stochastic. Since $\sum_{i,j} p_i q_j^{\alpha-1} = \sum_j q_j^{\alpha-1}$ lacks normalization by $1/n$ (and does not compare against a commuting pairing), the unnormalized inequality can fail strictly.
- **Counterexamples & repairs** (`Papers/arxiv_2604_06908/Properties.lean`):
  - `exists_keyineq_counterexample_gt_one`: at $\alpha = 2$, $\rho = \operatorname{diag}(1/2, 1/2)$, and $\sigma = \operatorname{diag}(1/4, 3/4)$ satisfy $\ker \sigma \le \ker \rho$ and $\operatorname{Re}\,\operatorname{Tr}(\rho \sigma) = \frac{1}{2} < \frac{\sqrt{5}}{4}$.
  - `exists_step2_doublyStochastic_counterexample_lt_one`: at $\alpha = 1/2$, $p = (1, 0)$, $q = (1/4, 3/4)$, and standard bases $x = y$ satisfy $\sum_{i,j} p_i q_j^{-1/2} M_{ij} = 2 < 2 + (3/4)^{-1/2} = \sum_{i,j} p_i q_j^{-1/2}$.
  - Repaired proof of Lemma 4: `IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg`, `IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff`, `IsDensityMatrix.quantumRelAlphaEntropy_nonneg`, and `IsDensityMatrix.quantumRelAlphaEntropy_eq_zero_iff` establish Lemma 4 directly via weighted AM–GM on eigenbasis overlaps.

### 3. Section III.C (lines 861–862): First-Argument Convexity for Fixed $\sigma$ when $\alpha \in (0, 1)$

- **Source statement**: States that for a fixed $\sigma$, $S_\alpha(\rho \Vert \sigma)$ is convex in $\rho$ for $\alpha \in (0, 1)$.
- **Note**: Convexity in $\rho$ holds when $\sigma = |n|^{-1} I_n$ is maximally mixed, because $\frac{\alpha}{1-\alpha}\log \operatorname{Tr}(\rho \sigma^{\alpha-1})$ reduces to a constant plus zero linear variation while $-\frac{1}{1-\alpha}\log \operatorname{Tr}(\rho^\alpha)$ is convex. For general fixed positive-definite $\sigma$, however, $\rho \mapsto \frac{\alpha}{1-\alpha}\log \operatorname{Tr}(\rho \sigma^{\alpha-1})$ is strictly concave along non-degenerate directions, which can outweigh the convexity of $-\frac{1}{1-\alpha}\log \operatorname{Tr}(\rho^\alpha)$.
- **Counterexample & valid case** (`Papers/arxiv_2604_06908/GeneralizedConvexity.lean`):
  - `exists_not_convex_firstArg_lt_one`: at $\alpha = 1/2$, commuting positive-definite diagonal states $\rho_1 = \operatorname{diag}(16/25, 9/25)$ and $\rho_2 = \sigma = \operatorname{diag}(1/100, 99/100)$ satisfy $S_{1/2}(\frac{1}{2}\rho_1 + \frac{1}{2}\rho_2 \Vert \sigma) > \frac{1}{2} S_{1/2}(\rho_1 \Vert \sigma) + \frac{1}{2} S_{1/2}(\rho_2 \Vert \sigma)$.
  - Valid maximally mixed slice: `convexOn_quantumRelAlphaEntropyReal_maximallyMixed` proves convexity of $\rho \mapsto S_\alpha(\rho \Vert |n|^{-1} I_n)$ on density matrices for all $\alpha \in (0, 1)$.

### 4. Section III.C, Remark 5.2 (lines 890–891): Generalized Convex Combination Criterion

- **Source statement**: Remark 5.2 asserts that $M_{\rho,\sigma}^t := \rho^t \sigma^{1-t} / \operatorname{Tr}(\rho^t \sigma^{1-t})$ defines a density operator if and only if $\rho$ and $\sigma$ commute.
- **Note**: Two boundary conditions are required for the equivalence: (i) for $t \in \{0, 1\}$, $M_{\rho,\sigma}^1 = \rho$ and $M_{\rho,\sigma}^0 = \sigma$ are always density matrices even when $\rho$ and $\sigma$ do not commute; (ii) for commuting states with disjoint supports ($\operatorname{Tr}(\rho^t \sigma^{1-t}) = 0$) and $t \in (0, 1)$, the normalizing denominator vanishes and $M_{\rho,\sigma}^t$ does not define a unit-trace state.
- **Counterexamples & repairs** (`Papers/arxiv_2604_06908/GeneralizedConvexity.lean`):
  - `exists_genConvexComb_isDensityMatrix_not_commute`: non-commuting $\rho, \sigma$ with $\sigma > 0$ and $t = 1$ giving `IsDensityMatrix (genConvexComb 1 ρ σ)`.
  - `exists_commute_not_isDensityMatrix_genConvexComb`: commuting orthogonal pure states $\operatorname{diag}(1, 0)$ and $\operatorname{diag}(0, 1)$ at $t = 1/2$ giving `¬ (genConvexComb (1/2) ρ σ).IsDensityMatrix`.
  - Sharp characterization: `IsDensityMatrix.isDensityMatrix_genConvexComb_iff_commute` (assuming $t \in (0, 1)$ and $\operatorname{Re}\,\operatorname{Tr}(\rho^t \sigma^{1-t}) \neq 0$).

### 5. Section III.C, Lemma 9 (Eq. (20)), Corollary 10, and Remark 7 (lines 906–918, 1001–1048): Reversed Generalized Convexity Support Condition and Corollary 10 Proof Notation

- **Source statement**: Lemma 9 (Eq. (20), line 917) states the reversed generalized joint convexity inequality for $S_\alpha$ when $\alpha > 1$ without explicit support-inclusion conditions $\operatorname{supp}(\rho) \subseteq \operatorname{supp}(\tau)$ and $\operatorname{supp}(\sigma) \subseteq \operatorname{supp}(\omega)$; similarly, Corollary 10 (line 1008) and Remark 7 (line 1045) state the reversed inequalities for Petz–Rényi divergence $\hat{D}_\alpha$ and sandwiched Rényi divergence $\tilde{D}_\alpha$ when $\alpha \in (0, 1)$. Additionally, in the proof display of Corollary 10 (line 1037), the final normalization factors print $\operatorname{Tr}(\rho^\alpha \sigma^{1-\alpha})$ and $\operatorname{Tr}(\tau^\alpha \omega^{1-\alpha})$ in place of $\operatorname{Tr}(\rho^t \sigma^{1-t})$ and $\operatorname{Tr}(\tau^t \omega^{1-t})$.
- **Note**: While the unreversed inequalities (`α ∈ (0, 1)` for $S_\alpha$, `α > 1` for $\hat{D}_\alpha, \tilde{D}_\alpha$) hold unconditionally in extended reals (because any `$+\infty$` term on the right-hand side bounds the left-hand side by `≤ ⊤`), the reversed inequalities fail under the standard $+\infty$ support convention whenever $\operatorname{supp}(\rho) \not\subseteq \operatorname{supp}(\tau)$ ($\neg \ker \tau \le \ker \rho$) and $t \in (0, 1)$ with $\operatorname{supp}(M_{\rho,\sigma}^t) \subseteq \operatorname{supp}(M_{\tau,\omega}^t)$: the combined right-hand side is finite ($0$), whereas the left-hand side equals $+\infty$.
- **Counterexamples & repairs** (`Papers/arxiv_2604_06908/GeneralizedConvexity.lean`, `Papers/arxiv_2604_06908/RenyiGeneralizedConvexity.lean`):
  - Taking $\mathcal{A} = \{\operatorname{diag}(1, 0), \frac{1}{2} I_2\}$ (`isGeneralizedConvex_pure_maximallyMixed_pair`), $\rho = \omega = \frac{1}{2} I_2$, $\sigma = \tau = \operatorname{diag}(1, 0)$, and $t = 1/2$ gives $M_{\rho,\sigma}^{1/2} = M_{\tau,\omega}^{1/2} = \operatorname{diag}(1, 0)$ and $\ker \tau \not\le \ker \rho$, yielding `⊤ ≤ 0` violations in `exists_le_quantumRelAlphaEntropy_genConvexComb_counterexample` ($\alpha = 2$), `exists_le_petzRenyiDiv_genConvexComb_counterexample` ($\alpha = 1/2$), and `exists_le_sandwichedRenyiDiv_genConvexComb_counterexample` ($\alpha = 1/2$).
  - Amended theorems (assuming `ker τ ≤ ker ρ` and `ker ω ≤ ker σ`): `IsGeneralizedConvex.le_quantumRelAlphaEntropy_genConvexComb` (`GeneralizedConvexity.lean`), `IsGeneralizedConvex.le_petzRenyiDiv_genConvexComb`, and `IsGeneralizedConvex.le_sandwichedRenyiDiv_genConvexComb` (`RenyiGeneralizedConvexity.lean`), together with the corrected $t$ and $1 - t$ normalization exponents matching line 1006.

### 6. Section IV, $\alpha \to 0^+$ Limit Display (lines 1253–1257): Support Condition for the $\alpha \to 0^+$ Limit

- **Source statement**: Writes $\lim_{\alpha \to 0} S_\alpha(\rho \Vert \sigma) = \log(\operatorname{Tr}(\Pi_\sigma) / \operatorname{Tr}(\Pi_\rho))$ without imposing $\operatorname{supp}(\rho) \subseteq \operatorname{supp}(\sigma)$.
- **Note**: Whenever $\operatorname{supp}(\rho) \not\subseteq \operatorname{supp}(\sigma)$ ($\neg \ker \sigma \le \ker \rho$), Definition 1 sets $S_\alpha(\rho \Vert \sigma) = +\infty$ identically for all $\alpha$, so the limit as $\alpha \to 0^+$ is $+\infty$ rather than $\log(\operatorname{Tr}(\Pi_\sigma) / \operatorname{Tr}(\Pi_\rho))$.
- **Counterexample & repairs** (`Papers/arxiv_2604_06908/Connections.lean`):
  - `exists_tendsto_quantumRelAlphaEntropy_nhdsGT_zero_counterexample`: for $\rho = \frac{1}{2} I_2$ and $\sigma = \operatorname{diag}(1, 0)$, $\neg \ker \sigma \le \ker \rho$, `S_α(ρ ‖ σ) → ⊤` (`tendsto_quantumRelAlphaEntropy_nhdsGT_zero_of_not_ker_le`), and convergence to the finite trace-ratio logarithm fails.
  - Repaired convergence under `ker σ ≤ ker ρ`: `IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsGT_zero` and `IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsGT_zero`.

### 7. Section IV, Lemma 14 (lines 1272–1275): Quantifier Scope

- **Source statement**: States $\lim_{\alpha \to 0} S_\alpha(\rho \Vert \sigma) = D_{\min}(\rho \Vert \sigma)$ if and only if $\sigma$ is maximally mixed, without quantifying over $\rho$.
- **Note**: For a single fixed pair $(\rho, \sigma)$—for example, maximally mixed $\rho = \frac{1}{2} I_2$ and non-maximally-mixed $\sigma = \operatorname{diag}(1/3, 2/3)$—both sides vanish, so pointwise equality does not force $\sigma$ to be maximally mixed. As used in the paper's proof (lines 1285–1295), the characterization holds once equality is required across all pure states (or all density matrices) $\rho$.
- **Counterexample & repairs** (`Papers/arxiv_2604_06908/Connections.lean`):
  - `exists_lemma14_fixed_pair_counterexample`: witnesses $\rho = \frac{1}{2} I_2$ and $\sigma = \operatorname{diag}(1/3, 2/3) \neq \frac{1}{2} I_2$ with $\ker \sigma \le \ker \rho$ and $\lim_{\alpha \to 0^+} S_\alpha(\rho \Vert \sigma) = D_{\min}(\rho \Vert \sigma) = 0$.
  - Repaired characterizations: `eq_inv_card_smul_one_of_forall_pure_zero_limit_eq_minRelativeEntropy` and `tendsto_quantumRelAlphaEntropy_nhdsGT_zero_eq_minRelativeEntropy_iff`.

### 8. Section IV (line 1305): Commuting Fidelity Denominator at $\alpha = 2$

- **Source statement**: For commuting states $\rho$ and $\sigma$, rewrites $\log\bigl[\operatorname{Tr}(\rho^2)\operatorname{Tr}(\sigma^2) / (\operatorname{Tr}(\rho\sigma))^2\bigr]$ on line 1305 as $\log\bigl[\operatorname{Tr}(\rho^2)\operatorname{Tr}(\sigma^2) / F(\rho, \sigma)^2\bigr]$, where $F(\rho, \sigma) = \operatorname{Tr}[(\rho^{1/2}\sigma\rho^{1/2})^{1/2}]$.
- **Note**: For commuting positive semidefinite matrices, $F(\rho, \sigma) = \operatorname{Tr}(\rho^{1/2}\sigma^{1/2})$, whereas $\operatorname{Tr}(\rho \sigma) = F(\rho^2, \sigma^2)$. Replacing $\operatorname{Tr}(\rho\sigma)$ by $F(\rho, \sigma)$ generally changes the denominator.
- **Counterexample & repair** (`Papers/arxiv_2604_06908/Connections.lean`):
  - `exists_alpha_two_fidelity_counterexample`: commuting positive-definite qubit states $\rho = \operatorname{diag}(3/4, 1/4)$ and $\sigma = \operatorname{diag}(1/4, 3/4)$ yield `quantumRelAlphaEntropyReal 2 ρ σ = Real.log (25 / 9)`, whereas the right-hand expression with $F(\rho, \sigma)^2$ evaluates to `Real.log (25 / 48)`.
  - Amended identity: `PosSemidef.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute` proves $S_2(\rho \Vert \sigma) = \log\bigl(\operatorname{Tr}(\rho^2)\operatorname{Tr}(\sigma^2) / F(\rho^2, \sigma^2)^2\bigr)$.

### 9. Section V, Theorem 16 (lines 1424–1460): Non-Commuting NZ Correspondence

- **Source statement**: Theorem 16 asserts $S_\alpha(\rho \Vert \sigma) = J_\alpha(P \Vert Q)$ for arbitrary density matrices $\rho, \sigma$ with Nussbaum–Szkoła distributions $P(i,j) = p_i |\langle x_i | y_j \rangle|^2$ and $Q(i,j) = q_j |\langle x_i | y_j \rangle|^2$. In the proof display on line 1444, subtracting $1$ writes $\sum_{j : \langle x_i|y_j\rangle \neq 0} q_j^\alpha / \operatorname{Tr}(\sigma^\alpha) = 1$, omitting the outer sum over $i$ and the overlap factor $|\langle x_i | y_j \rangle|^2$.
- **Note**: Evaluating $J_\alpha(P \Vert Q)$ raises $P(i,j)$ and $Q(i,j)$ to power $\alpha$, producing overlap weights $|\langle x_i | y_j \rangle|^{2\alpha}$, whereas the escort NZ distributions $P^{(\alpha)}(i,j) = p_i^{(\alpha)} |\langle x_i | y_j \rangle|^2$ and $Q^{(\alpha)}(i,j) = q_j^{(\alpha)} |\langle x_i | y_j \rangle|^2$ of Section V retain $|\langle x_i | y_j \rangle|^2$ linearly. Consequently, $S_\alpha(\rho \Vert \sigma)$ differs from $J_\alpha(P \Vert Q)$ for general non-commuting states when $\alpha \neq 1$, while always agreeing with the $f$-divergence expression evaluated on $P^{(\alpha)}$ and $Q^{(\alpha)}$ (and agreeing with $J_\alpha(P \Vert Q)$ whenever all squared overlaps $|\langle x_i | y_j \rangle|^2$ lie in $\{0, 1\}$, in particular for commuting states).
- **Counterexample & repairs** (`Papers/arxiv_2604_06908/NussbaumSzkola.lean`):
  - `exists_theorem16_noncommuting_counterexample`: at $\alpha = 2$, taking $p = (3/4, 1/4)$ in the rotated 3–4–5 eigenbasis $x_0 = (4/5, 3/5), x_1 = (-3/5, 4/5)$ and $q = (1/3, 2/3)$ in the standard basis $y$ gives $\ker \sigma \le \ker \rho$, `quantumRelAlphaEntropyReal 2 ρ σ = Real.log (31250 / 20449)`, and `classicalRelAlphaEntropyReal 2 (nzDistLeft p x y) (nzDistRight q x y) = Real.log (5678450 / 3411409)`.
  - Amended statements: `IsSpectralDecomp.classicalFDiv_nzDivGenerator_escortNZ` (using the double sum $\sum_{i,j} (q_j^\alpha / \operatorname{Re}\,\operatorname{Tr}(\sigma^\alpha)) |\langle x_i | y_j \rangle|^2 = 1$), `IsSpectralDecomp.quantumRelAlphaEntropy_eq_escortNZ_fDiv`, `quantumRelAlphaEntropy_eq_classicalRelAlphaEntropy_nz_of_overlap_zero_or_one`, and `PosSemidef.exists_nz_eq_quantumRelAlphaEntropy_of_commute`.

### 10. Section VI (lines 1508–1513): Classical Density Power Divergence Display

- **Source statement**: Displays the classical density power divergence motivating Definition 17 with a double sum $\sum_{i,j=1}^n p_i q_j^{\alpha - 1}$ instead of the single sum $\sum_{i=1}^n p_i q_i^{\alpha - 1}$.
- **Note**: With the double sum $\sum_{i,j} p_i q_j^{\alpha - 1}$, the expression does not vanish at $p = q$ and can take negative values.
- **Counterexample & repair** (`Papers/arxiv_2604_06908/DensityPower.lean`):
  - `exists_classicalDensityPowerDivDoubleSum_neg`: on the uniform binary distribution $p = q = (1/2, 1/2)$ at $\alpha = 2$, `classicalDensityPowerDivDoubleSum 2 p p = -1 < 0`.
  - Standard single-sum formulation: `classicalDensityPowerDiv` satisfies `classicalDensityPowerDiv_nonneg` and `classicalDensityPowerDiv_eq_zero_iff` (`= 0 ↔ p = q`), matching the diagonal specialization of `quantumDensityPowerDiv`.

### 11. Formalization Note: Logarithm Base in Table I and Examples 1–2

- **Observation**: The defining formulas in `arXiv:2604.06908v1` use $\log$ in natural logarithm (matching the $\alpha \to 1$ limits to Umegaki's relative entropy and KL divergence), whereas the numerical values printed in Table I (lines 726–794) and Examples 1–2 (lines 1173–1244: `0.5782`, `0.20664`, `0.1649`, `0.21412`) are computed in base-2 logarithms ($\log_2$), differing from `Real.log` by the positive factor $1 / \ln 2$.
- **Handling in Lean**: All closed-form evaluations (`quantumRelAlphaEntropyReal_table1_pair1`, `quantumRelAlphaEntropyReal_table1_pair2`), monotonicity/oscillation inequalities (`quantumRelAlphaEntropyReal_table1_pair1_chain`, `quantumRelAlphaEntropyReal_table1_pair2_chain`, `quantumRelAlphaEntropyReal_table1_pair3_oscillates`), and channel comparisons (`example1_channel_decreases_relAlphaEntropy`, `example2_channel_violates_dpi`) are proved directly using `Real.log`, which strictly preserves every order relation.

## Source & Attribution

- **Title**: *Quantum Relative-alpha-Entropies: A Structural and Geometric Perspective*
- **Author(s)**: Sayantan Roy, Atin Gayen, Aditi Kar Gangopadhyay, Sugata Gangopadhyay
- **Copyright**: Copyright © 2026 Sayantan Roy, Atin Gayen, Aditi Kar Gangopadhyay, Sugata Gangopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06908 (`arXiv:2604.06908v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Carrier generality**: Following Section I of `arXiv:2604.06908v1`, operators are modeled on finite-dimensional inner product matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` with `[Fintype n]` (covering both `ℝ` and `ℂ`), reusing `Matrix.IsDensityMatrix`, `Matrix.vonNeumannEntropy`, `Matrix.relativeEntropy`, `Matrix.schattenNorm`, `CFC.rpow`, `doublyStochastic`, `ProbabilityTheory.IsProbDist`, and `InformationTheory.discreteKLDiv`, alongside the parametric quantum entropy/divergence library `PaperLib.InformationTheory.QuantumEntropy.RenyiDivergence` (`quantumRenyiEntropy`, `petzRenyiDiv`, `sandwichedRenyiDiv`, `minRelativeEntropy`, `fidelity`).
- **Source coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, analytical remarks, Table I benchmark chains, and channel examples in `Quantum_relative_alpha_enropy.tex` are formalized. The two illustrative numerical figures (`QRAEplot.png` and `QRAEvsQRD.png`) lie outside theorem scope, while the underlying non-monotonicity and Petz–Rényi contrast are established analytically and on exact examples. Statement discrepancies identified in the preprint, together with compiling Lean counterexamples and amended theorems, are documented in `## Formalization Notes`.

## Module Map

### Supporting General Library (`PaperLib/`)

- `PaperLib/InformationTheory/QuantumEntropy/RenyiDivergence.lean` (`PaperLib.InformationTheory.QuantumEntropy.RenyiDivergence`): positive-semidefinite real-power scalar homogeneity, Peierls–Klein trace convexity/concavity, support projections `Matrix.supportProj`, quantum Rényi entropy (`Matrix.quantumRenyiEntropy`), Petz–Rényi relative entropy (`Matrix.petzRenyiDiv`), sandwiched Rényi divergence (`Matrix.sandwichedRenyiDiv`), Datta min-relative entropy (`Matrix.minRelativeEntropy`), and Uhlmann–Jozsa root fidelity (`Matrix.fidelity`).

### Paper Formalization (`Papers/arxiv_2604_06908/`)

- `Papers/arxiv_2604_06908.lean`: root re-export module for `Papers.arxiv_2604_06908`.
- `Papers/arxiv_2604_06908/Defs.lean`: `quantumRelAlphaEntropyReal`, `quantumRelAlphaEntropy` (Definition 1, Eqs. (14)–(15)), Schatten-norm reformulation, `IsSpectralDecomp` and trace expansion (Lemma 2), doubly stochastic eigenbasis overlap matrix `overlapMatrix`, support/kernel subspaces, and support inclusion characterizations (Lemma 3).
- `Papers/arxiv_2604_06908/Basic.lean`: classical relative $\alpha$-entropy, Rényi divergence, escort distribution, Csiszár $f$-divergence, single- and double-sum classical density power divergences, nonlinear generalized convex combinations (`genConvexComb`, `IsGeneralizedConvex`, Definition 7) and normalization factors (`genConvexNormFactor`), quantum escort states (`escortState`), generalized cross-entropy (`genCrossEntropy`), Kraus channels (`krausApply`, `IsKrausChannel`), Nussbaum–Szkoła and $\alpha$-escort NZ distributions (`nzDistLeft`, `nzDistRight`, `escortNZDistLeft`, `escortNZDistRight`), and Quantum Density Power Divergence (`quantumDensityPowerDivReal`, `quantumDensityPowerDiv`, Definition 17).
- `Papers/arxiv_2604_06908/Properties.lean`: commuting/classical reductions (Remark 1), finiteness characterization and Remark 2 counterexamples (`IsDensityMatrix.quantumRelAlphaEntropy_lt_top_iff_supportSubspace_le`), non-negativity and `= 0 ↔ ρ = σ` with proof-step counterexamples (Lemma 4), tensor-product additivity and unitary invariance (Lemma 5), Table I evaluations and non-monotonicity (Remark 3), and positive scalar invariance contrasted with Petz–Rényi divergence (Lemma 6, Remark 4).
- `Papers/arxiv_2604_06908/GeneralizedConvexity.lean`: separate and joint non-convexity counterexamples (including $\alpha = 1/2$ fixed-$\sigma$), convexity on the maximally mixed slice, Remark 5.2 sharp density-matrix criterion and counterexamples, structure of generalized convex sets (Lemma 8), and generalized joint convexity for $S_\alpha$ (Lemma 9, Eq. (20), Remark 6) with support-failure counterexample.
- `Papers/arxiv_2604_06908/RenyiGeneralizedConvexity.lean`: generalized joint convexity for Petz–Rényi divergence (Corollary 10) and sandwiched Rényi divergence (Remark 7) with support-failure counterexamples.
- `Papers/arxiv_2604_06908/Connections.lean`: $\alpha \to 1$ convergence to Umegaki's relative entropy (Lemma 11), $\alpha$-escort Petz–Rényi identity (Lemma 12), generalized cross-entropy / quantum Rényi entropy relation (Lemma 13, Remark 8), Loewner order rigidity and second-argument non-monotonicity, Kraus channel DPI examples (Examples 1–2), $\alpha \to 0^+$ limit (with support-failure counterexample) and sharp min-relative entropy equivalence (Lemma 14), and commuting $\alpha = 2$ fidelity identity with counterexample.
- `Papers/arxiv_2604_06908/NussbaumSzkola.lean`: NZ and $\alpha$-escort NZ probability properties (Remark 9), $f$-divergence identity (Lemma 15), escort-ratio generator formula (Remark 10), repaired escort-NZ $f$-divergence theorem, $\{0, 1\}$-overlap and commuting $J_\alpha(P \Vert Q)$ reductions, explicit non-commuting rational $2 \times 2$ counterexample (Theorem 16), and classical-to-quantum positivity deduction (Remark 11).
- `Papers/arxiv_2604_06908/DensityPower.lean`: spectral/classical reduction of QDPD, Bregman power kernel non-negativity and equality iff $\rho = \sigma$, unitary invariance, first-argument convexity, counterexamples for additivity, joint convexity, DPI, scaling invariance, classical double-sum negativity, and non-$f$-divergence membership, plus $\alpha \to 1$ limits to Umegaki and KL divergences.

## Correspondence Summary

| Compiled Source Item (`Quantum_relative_alpha_enropy.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Definition 1, Eqs. (14)–(15) | `quantumRelAlphaEntropyReal`, `quantumRelAlphaEntropy`, `quantumRelAlphaEntropyReal_eq_schattenNorm` |
| Lemma 2, Eqs. (17)–(18) | `IsSpectralDecomp`, `re_trace_mul_rpow_sub_one`, `quantumRelAlphaEntropyReal_eq_spectral_sum`, `overlapMatrix_mem_doublyStochastic` |
| Remark 1 & Remark 2 | `PosSemidef.quantumRelAlphaEntropy_eq_classical_of_commute`, `IsDensityMatrix.quantumRelAlphaEntropy_lt_top_iff_supportSubspace_le`, `exists_remark2_*` |
| Lemma 3 | `IsHermitian.supportSubspace_le_iff_ortho`, `supportSubspace_le_iff_eigenval_inner_eq_zero` |
| Lemma 4 | `IsDensityMatrix.quantumRelAlphaEntropy_nonneg`, `IsDensityMatrix.quantumRelAlphaEntropy_eq_zero_iff` |
| Lemma 5 | `IsDensityMatrix.quantumRelAlphaEntropy_kronecker`, `PosSemidef.quantumRelAlphaEntropy_unitary_conj` |
| Remark 3 & Table I | `quantumRelAlphaEntropyReal_table1_pair{1,2,3}*`, `exists_quantumRelAlphaEntropyReal_not_monotone` |
| Lemma 6 & Remark 4 | `PosSemidef.quantumRelAlphaEntropy_smul`, `exists_petzRenyiDiv_not_smul_invariant` |
| Sec. III.C standard convexity, Definition 7, Remark 5 | `exists_not_convex_*`, `convexOn_quantumRelAlphaEntropyReal_maximallyMixed`, `genConvexComb`, `IsGeneralizedConvex`, `IsDensityMatrix.isDensityMatrix_genConvexComb_iff_commute` |
| Lemma 8, Lemma 9 (Eq. (20)), Remark 6 | `IsGeneralizedConvex.pairwise_commute`, `IsGeneralizedConvex.exists_joint_unitary_diagonal`, `IsGeneralizedConvex.quantumRelAlphaEntropy*_genConvexComb*`, `exists_le_quantumRelAlphaEntropy_genConvexComb_counterexample` |
| Corollary 10 & Remark 7 | `IsGeneralizedConvex.petzRenyiDiv*_genConvexComb*`, `IsGeneralizedConvex.sandwichedRenyiDiv*_genConvexComb*`, `exists_le_{petz,sandwiched}RenyiDiv_genConvexComb_counterexample` |
| Lemma 11 | `IsDensityMatrix.tendsto_quantumRelAlphaEntropyReal_nhdsNE_one`, `IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsNE_one` |
| Lemma 12 | `IsDensityMatrix.escortState_injOn`, `IsDensityMatrix.quantumRelAlphaEntropy_eq_petzRenyiDiv_escortState` |
| Lemma 13 & Remark 8 | `quantumRelAlphaEntropyReal_eq_genCrossEntropy_sub_quantumRenyiEntropy`, `IsDensityMatrix.quantumRelAlphaEntropy_inv_card_smul_one`, `IsDensityMatrix.quantumRenyiEntropy_le_log_card` |
| Loewner non-monotonicity & Examples 1–2 | `IsDensityMatrix.loewner_le_eq`, `exists_quantumRelAlphaEntropyReal_loewner_violation`, `example1_channel_decreases_relAlphaEntropy`, `example2_channel_violates_dpi` |
| Sec. IV $\alpha \to 0^+$ limit & Lemma 14 | `IsDensityMatrix.tendsto_quantumRelAlphaEntropy_nhdsGT_zero`, `exists_tendsto_quantumRelAlphaEntropy_nhdsGT_zero_counterexample`, `tendsto_quantumRelAlphaEntropy_nhdsGT_zero_eq_minRelativeEntropy_iff`, `exists_lemma14_fixed_pair_counterexample` |
| Sec. IV $\alpha = 2$ fidelity identity | `PosSemidef.quantumRelAlphaEntropyReal_two_eq_fidelity_sq_of_commute`, `exists_alpha_two_fidelity_counterexample` |
| Remark 9, Lemma 15, Remark 10 | `IsSpectralDecomp.isProbDist_escortNZDist{Left,Right}`, `IsSpectralDecomp.classicalFDiv_escortNZ`, `nzDivGenerator_escort_ratio`, `IsSpectralDecomp.classicalFDiv_nzDivGenerator_escortNZ` |
| Theorem 16 & Remark 11 | `IsSpectralDecomp.quantumRelAlphaEntropy_eq_escortNZ_fDiv`, `PosSemidef.exists_nz_eq_quantumRelAlphaEntropy_of_commute`, `exists_theorem16_noncommuting_counterexample`, `IsDensityMatrix.quantumRelAlphaEntropy_nonneg_of_escortNZ` |
| Definition 17 & Sec. VI properties/limits | `quantumDensityPowerDiv`, `PosSemidef.quantumDensityPowerDiv_nonneg`, `PosSemidef.quantumDensityPowerDiv_eq_zero_iff`, `PosSemidef.convexOn_quantumDensityPowerDivReal_firstArg`, `IsDensityMatrix.tendsto_quantumDensityPowerDiv_nhdsNE_one` |
