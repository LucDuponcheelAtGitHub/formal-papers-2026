# Individual and Uniform Eventual Positivity of Self-Adjoint Semigroups (`arXiv:2609.00425`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Dobrick's article *Individual and Uniform Eventual Positivity of Self-Adjoint Semigroups* (`arXiv:2609.00425`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Individual and Uniform Eventual Positivity of Self-Adjoint Semigroups*
- **Author(s)**: Alexander Dobrick
- **Copyright**: Copyright © 2026 Alexander Dobrick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00425 (`arXiv:2609.00425v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, remarks, and proofs from `final.tex` (Sections 1–3 and Appendix A) are formalized inside `namespace Papers.arxiv_2609_00425` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms or unproved hypotheses. Throughout `arXiv:2609.00425`, $\mathbb{N} = \{1, 2, \dots\}$ denotes the positive integers (modeled by `ℕ+`) and $\mathbb{N}_0 = \{0, 1, \dots\}$ denotes the nonnegative integers (modeled by `ℕ`).

On the real Hilbert lattice $H = \ell^2(\mathbb{Z})$ (`lp (fun _ : ℤ ↦ ℝ) 2`), the formalization constructs:

1. **Even/odd decomposition**: the closed orthogonal subspaces $H_{\mathrm{even}}$ and $H_{\mathrm{odd}}$ of $\ell^2(\mathbb{Z})$ with Hilbert bases $(p_n)_{n \in \mathbb{N}}$ and $(q_n)_{n \in \mathbb{N}_+}$ (`lemma_even_odd_decomp`).
2. **Diagonal operator $D$**: the unbounded self-adjoint operator $D$ with domain $\{x \in \ell^2(\mathbb{Z}) : \sum_{k \neq 0} k^2 \lvert x_k \rvert^2 < \infty\}$ and eigenvalues $d_0 = 1$, $d_k = \lvert k \rvert$ ($k \neq 0$), its compact resolvent, and its reduction by $H_{\mathrm{even}}$ and $H_{\mathrm{odd}}$ (`lemma_properties_of_d`).
3. **Reference generator $A_0$ and semigroup $(\mathrm{e}^{t A_0})_{t \ge 0}$**: the strictly positive unit vector $u \in \mathrm{dom}(D)$ with $u_k = \mathrm{e}^{-3 k^2 / 2}$ ($k \neq 0$), the rank-one perturbation $A_0 = -D + \langle D u, u \rangle^{-1} (D u \otimes D u)$ (`proposition_properties_of_a0`), positivity of $\mathrm{e}^{t A_0}$, and operator-norm convergence $\mathrm{e}^{t A_0} \to u \otimes u$ as $t \to \infty$ (`proposition_reference_semigroup`).
4. **Compact antisymmetric perturbation $B$ and generator $A = A_0 + B$**: the operator-norm convergent series $B = \sum_{n=1}^\infty \delta_n \, q_n \otimes q_n$ with $\delta_n = n \mathrm{e}^{-2 n^2}$, self-adjointness and compact resolvent of $A$ (`proposition_properties_of_a`), and the representation $\mathrm{e}^{t A} = \mathrm{e}^{t A_0} + \sum_{n=1}^\infty h_n(t) \, q_n \otimes q_n$ (`proposition_semigroup_representation`).
5. **Eventual positivity vs. failure of uniform eventual positivity**:
   - Individual eventual strong positivity of $(\mathrm{e}^{t A_0})_{t \ge 0}$ and $(\mathrm{e}^{t A})_{t \ge 0}$ with respect to $u$ (`proposition_base_individually_eventually_positive`, `exists_sSup_hFun_le_exp_neg_two_sq`, `lemma_kernel_growth`, `proposition_individual`).
   - Boundedness and complete monotonicity of the scalar convolution resolvent $\rho = \sum_{m=1}^\infty k^{\ast m}$ via Stieltjes and complete Bernstein functions (`lemma_convolution`) and unique $L^1_{\mathrm{loc}}([0, \infty))$ solvability of the Volterra equation $y = f + k \ast y$ (`proposition_volterra_resolvent`).
   - Upper bound $\langle \mathrm{e}^{n A_0}|_{H_{\mathrm{even}}} p_n, p_n \rangle \le \mathrm{e}^{-n^2} + C \mathrm{e}^{-3 n^2}$ (`lemma_reference_even_estimate`) and strict negativity $\langle \mathrm{e}^{n A} e_n, e_{-n} \rangle < 0$ for all sufficiently large $n \in \mathbb{N}_+$ (`proposition_failure_of_uniform_eventual_positivity`).
   - The main theorem and negative answer to Open Problem 14.1.1(a,b) of Arora–Glück–Mui (*Eventual Positivity*, 29th Internet Seminar lecture notes, 2026) (`theorem_main_l2Z`, `theorem_main`, `corollary_open_problem_14_1_1`).

## Module Map

| Lean Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_00425/Definitions.lean` | Section 1 (notions) & Section 2 (even/odd basis) | `IsIndividuallyEventuallyPositive`, `IsUniformlyEventuallyPositive`, `IsIndividuallyEventuallyStronglyPositive`, `IsUniformlyEventuallyPositiveWrt`, `l2Z`, `Heven`, `Hodd`, `hilbertBasis_p`, `hilbertBasis_q`, `lemma_even_odd_decomp` |
| `Papers/arxiv_2609_00425/AppendixConvolution.lean` | Appendix A (`section:scalar-convolution-estimate`) | `conv`, `convPow`, `laplaceTransform`, `kernelFun`, `convResolvent`, `lemma_convolution`, `proposition_volterra_resolvent`, `volterra_resolvent_unique_everywhere` |
| `Papers/arxiv_2609_00425/DiagonalOperator.lean` | Section 2 (`lemma:properties-of-d`) | `dWeight`, `S_negD`, `D_op`, `isSelfAdjoint_D_op`, `hasCompactResolvent_D_op`, `lemma_properties_of_d` |
| `Papers/arxiv_2609_00425/ReferenceSemigroup.lean` | Section 2 (`proposition:properties-of-a0`, `proposition:reference-semigroup`) | `u`, `Du`, `K_op`, `A0`, `S_A0`, `spectralBound_A0`, `proposition_properties_of_a0`, `tendsto_S_A0_rankOneOp`, `proposition_reference_semigroup` |
| `Papers/arxiv_2609_00425/PerturbedSemigroup.lean` | Section 2 (`proposition:properties-of-a`, `proposition:semigroup-representation`) | `delta`, `B_op`, `A_op`, `S_A`, `hFun`, `proposition_properties_of_a`, `hasSum_S_A_sub_S_A0`, `proposition_semigroup_representation` |
| `Papers/arxiv_2609_00425/EventualPositivity.lean` | Section 1 (`theorem:main`) & Section 3 (`section:eventual-positivity-properties`) | `proposition_base_individually_eventually_positive`, `exists_sSup_hFun_le_exp_neg_two_sq`, `lemma_kernel_growth`, `proposition_individual`, `lemma_reference_even_estimate`, `proposition_failure_of_uniform_eventual_positivity`, `theorem_main_l2Z`, `theorem_main`, `corollary_open_problem_14_1_1` |
| `Papers/arxiv_2609_00425.lean` | Umbrella re-export | Publicly imports all six modules above |
