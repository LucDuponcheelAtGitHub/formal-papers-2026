# An RKHS Framework for Fixed Effects in Permanental Process Models (`arXiv:2608.17908`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and corollary of
Matthew LeDuc, *"An RKHS Framework for Fixed Effects in Permanental Process Models"*
(`arXiv:2608.17908v3`, 2026-10-20), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_17908`.

## Formalization Notes

All statements in Sections 1–3 of `arXiv:2608.17908v3` are formalized faithfully under standard
Lean axioms. The notes below record the explicit measure-theoretic conventions and equivalent
algebraic conventions adopted in Lean 4:

- **Measure-theoretic and topological domain assumptions**: The compact domain $\Omega$ is
  formalized as a compact second-countable Borel topological space equipped with a finite measure
  $\mu$. Results that identify continuous functions (or the injective fixed-effects design operator
  $X : \mathbb{R}^p \to C(\Omega)$) with their $L^2(\Omega, \mu)$ equivalence classes include
  `[μ.IsOpenPosMeasure]` so `ContinuousMap.toLp` is injective, ensuring injectivity of $X$ into
  $L^2(\Omega, \mu)$ and strict coercivity of the Gram operator $S = X^* A^{-1} X$.
- **Effective domain of $Q_\infty$ (Section 2.4, Eq. (2.12))**: In Lemma 2.2 and Proposition 2.2,
  `limitingSeminormPenalty` and `limitingTotalPenalty` have effective domain equal to the linear
  sum $\mathcal{H}_K + \mathrm{Range}(X)$ in $L^2(\Omega, \mu)$, matching the decomposition
  $f = g + X\beta$ in Eq. (2.12) and coinciding with the limiting RKHS $\mathcal{H}_{R_\infty}$
  (`exists_coe_eq_limitingKernelCont_iff`).
- **Logarithm domain guard in Corollary 2.1**: Because Lean's `Real.log` is totalized by
  `Real.log 0 = 0` rather than $-\infty$, maximization of `permanentalLogLikelihood` in
  Corollary 2.1 and Proposition 3.1 is stated over `{u : H_Rinf | ∀ i, u (s i) ≠ 0}`, where the
  real-valued log-likelihood coincides with the extended-real log-likelihood. Non-vacuity is
  witnessed by `exists_nondegenerate_maximizer_permanentalLogLikelihood`.
- **Equivalent algebraic factoring in Proposition 3.1 (Eq. (3.2)–(3.4))**: In the proof of
  Proposition 3.1, the manuscript sets $w_j^{\text{paper}} = \frac{\gamma}{c}\sum_{i,k} \alpha_i
  S^{-1}_{jk} a_k(s_i)$, giving $\beta_j = w_j^{\text{paper}} / \gamma$ and random-effect
  subtraction $-\frac{c}{\gamma}\sum_j w_j^{\text{paper}} R_0 x_j$. In `PenaltyEquivalence.lean`,
  `resolvedSampleWeight` factors out $\frac{\gamma}{c}$ as $w_j = \sum_{i,l} \alpha_i S^{-1}_{jl}
  a_l(s_i)$, yielding the algebraically identical formulas $\beta_j = w_j / c$
  (`recoveredFixedEffectsCoeff`) and subtraction $-\sum_j w_j R_0 x_j$ (`recoveredRandomEffect`).
- **Prefactor necessity witness for Eq. (2.10)**: `LimitingKernel.lean` additionally includes the
  concrete two-point witness `exists_naiveLimitingKernelCont_ne_limitingKernelCLM`, confirming that
  the $\frac{\gamma}{c}$ prefactor on the finite-rank perturbation in Eq. (2.10) is essential
  whenever $\gamma \neq c$.

## Source & Attribution

- **Title**: *An RKHS Framework for Fixed Effects in Permanental Process Models*
- **Author(s)**: Matthew LeDuc
- **Copyright**: Copyright © 2026 Matthew LeDuc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17908 (`arXiv:2608.17908v3`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 1–3 of `arXiv:2608.17908v3` are formalized under standard Lean axioms with
zero external axiom declarations:

- **Section 1 & Section 2.1** (`FixedEffectsModel.lean`, `KernelIntegral.lean`): the
  $\alpha$-weighted permanent $\mathrm{per}_\alpha(\mathbf{K})$ (Eq. (1.5)), the permanental
  intensity $\lambda(s) = \frac{c}{2} f(s)^2$ with $f(s) = X(s)\beta + g(s)$ (Eq. (1.6)),
  continuous and $L^2(\Omega, \mu)$ fixed-effects design operators $X$ (Eq. (2.2)), continuous and
  Hilbert–Schmidt kernel integral operators $K$ (Eq. (2.1)), and RKHS embeddings $\mathcal{H}_K
  \hookrightarrow C(\Omega) \hookrightarrow L^2(\Omega, \mu)$ with $(S^* h)(s) = (K h)(s)$ and
  $S S^* = K$.
- **Section 2.2** (`BaselineResolvent.lean`, `MarginalizedKernel.lean`): invertibility and
  coercivity of $A = c K + \gamma I$ on $L^2(\Omega, \mu)$ and $C(\Omega)$, the baseline equivalent
  kernel $r_0(s, t) = (A^{-1} k(s, \cdot))(t)$ with $\|u\|_{R_0}^2 = c\|u\|_{L^2}^2 + \gamma\|u\|_K^2$,
  the finite-$\tau$ marginalized kernel $k_\tau(s, t) = k(s, t) + \tau^2 X(s) X(t)^*$ (Eq. (2.4)),
  the sum-space variational squared norm (Eq. (2.5)), and the equivalent-kernel quadratic form
  $\frac{c}{2}\|f\|_{L^2}^2 + \frac{\gamma}{2}\|f\|_{K_\tau}^2 = \frac{1}{2}\|f\|_{R_\tau}^2$
  (Eq. (2.6)).
- **Section 2.3** (`LimitingKernel.lean`):
  - Woodbury identity for $R_\tau = K_\tau(c K_\tau + \gamma I)^{-1}$ (`equivKernelFiniteCLM_eq_woodbury`).
  - **Lemma 2.1** (Eq. (2.7)–(2.9)): spectral diagonalization bound for $S = X^* A^{-1} X$ and
    uniform operator-norm convergence $R_\tau \to R_\infty$ as $\tau \to \infty$
    (`norm_shiftedGramEquiv_symm_sub_gramEquiv_symm_le_spectral`,
    `tendsto_equivKernelFiniteCLM_limitingKernelCLM`).
  - **Proposition 2.1** (Eq. (2.10)): continuity, symmetry, and positive semidefiniteness of the
    limiting kernel $r_\infty(s, t) = r_0(s, t) + \frac{\gamma}{c} \sum_{i,j} S^{-1}_{i,j} a_i(s) a_j(t)$
    with $a_i = A^{-1} x_i$, operator identification $K_{r_\infty} = R_\infty$, and RKHS existence
    (`limitingKernelCont`, `kernelLpCLM_limitingKernelCont`, `exists_rkhs_limitingKernelCont`).
- **Section 2.4** (`LimitingPenalty.lean`, `PenaltyEquivalence.lean`):
  - Pointwise convergence $q_\tau(f) \to q_\infty(f)$ and $Q_\tau(f) \to Q_\infty(f)$ on
    $L^2(\Omega, \mu)$ (Eq. (2.11)–(2.13); `tendsto_marginalizedSeminormPenalty_atTop`,
    `tendsto_marginalizedTotalPenalty_atTop`).
  - **Lemma 2.2**: epigraphical convexity and $L^2(\Omega, \mu)$-lower semicontinuity of $Q_\infty$
    via weak compactness of closed balls in $\mathcal{H}_K$ and finite-dimensional coercivity of $X$
    (`convex_epigraph_limitingTotalPenalty`, `lowerSemicontinuous_limitingTotalPenalty`,
    `inGamma0_limitingTotalPenalty`).
  - **Proposition 2.2** (Eq. (2.14)–(2.26)): Fenchel conjugates of $\phi$, $\chi$, $q_\infty$, and
    $Q_\infty$, constrained quadratic minimization on $\ker X^*$ (`isMinOn_limitingPenaltyDualMin`,
    `fenchelConjugate_limitingTotalPenalty`), Fenchel–Moreau biconjugate identity
    $Q_\infty^{**} = Q_\infty$ (`biconjugate_limitingTotalPenalty`), and exact equality between
    $Q_\infty$ and $\frac{1}{2}\|\cdot\|_{\mathcal{H}_{R_\infty}}^2$ on $L^2(\Omega, \mu)$ together
    with function-space equality $\mathcal{H}_{R_\infty} = \mathcal{H}_K + \mathrm{Range}(X)$
    (`limitingTotalPenalty_eq_half_rkhsNormSqExt`, `limitingTotalPenalty_rkhsToLpCLM_eq`,
    `exists_coe_eq_limitingKernelCont_iff`).
  - **Corollary 2.1** (Eq. (2.27)–(2.28)): finite-dimensional representer expansion
    $f(t) = \sum_{i=1}^d \alpha_i r_\infty(t, s_i)$ for maximizers of the limiting permanental
    log-likelihood (`mem_sampleSubspace_of_isMaxOn_permanentalLogLikelihood`,
    `exists_representer_of_isMaxOn_permanentalLogLikelihood`).
- **Section 3** (`PenaltyEquivalence.lean`):
  - **Proposition 3.1** (Eq. (3.1)–(3.4)): explicit closed-form construction of
    $g \in \mathcal{H}_K$ and $\beta \in \mathbb{R}^p$ decomposing any representer solution (and any
    log-likelihood maximizer) as $f = g + X\beta$ (`recoveredRandomEffect`,
    `recoveredFixedEffectsCoeff`, `representer_decomposition_eq`,
    `isMaxOn_permanentalLogLikelihood_decomposition`), accompanied by a non-degenerate `Fin 2`
    existence witness (`exists_nondegenerate_maximizer_permanentalLogLikelihood`).
