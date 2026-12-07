# DisCo Algebra: Why Disintegration and Combination Are Not Inverses (`arXiv:2610.15006v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xuexing Lu, *DisCo Algebra: Why Disintegration and Combination Are Not
Inverses* (`arXiv:2610.15006v3`, compiled source `Disco___1.tex`).

## Source & Attribution

- **Title**: *DisCo Algebra: Why Disintegration and Combination Are Not Inverses*
- **Author(s)**: Xuexing Lu
- **Copyright**: Copyright © 2026 Xuexing Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15006v3 (`arXiv:2610.15006v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every module is verified in Lean 4 (`v4.36.0`, `module` system) under **standard Lean axioms**
only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and all declarations placed
inside `namespace Papers.arxiv_2610_15006`.

- **Formalized coverage**: Sections 2–11 of `Disco___1.tex` (all definitions, remarks, lemmas,
  propositions, theorems, and non-vacuity witnesses) are proved on canonical `Mathlib` and
  `TauCeti` carriers (`ProbabilityMeasure (Fin n → unitInterval)`, `Finpartition`,
  `ProbabilityTheory.condDistrib`, `ProbabilityTheory.Kernel`, and `InformationTheory.klDiv`).
- **Source discrepancies (Sections 4 and 6)**: three localized claims in Section 4 (bullet 3 on
  sub-block CDF aggregation) and Section 6 (right counit on `finest` and outer-skeleton
  coassociativity under refinement) omit cardinality or marginal hypotheses. Each discrepancy is
  resolved by a formal counterexample and a sharp repaired theorem under standard Lean axioms; see
  [Formalization Notes](#formalization-notes) for details. All downstream results in Sections 7–11 remain unaffected
  and hold in full generality.

## Module Architecture

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Objects.lean`](Papers/arxiv_2610_15006/Objects.lean) | §§2–4, Remark 4.1 | `ProbCube`, `CoordPartition`, `piEquiv`, `blockMeasure`, `indepMeasure`, `cdfSummary` & measurability, `jointSummary`, `skeleton`, `skeletonInd`, `map_eval_skeleton`, §4 aggregation repair & counterexample |
| [`Disintegration.lean`](Papers/arxiv_2610_15006/Disintegration.lean) | §5 (Lemma 5.1, Remark 5.2) | `cdfCondKernel`, `condKernelSummary`, fiber support, Lebesgue/Bochner disintegration, a.e. uniqueness, `refineAt`, nested null-set pullbacks |
| [`Cooperad.lean`](Papers/arxiv_2610_15006/Cooperad.lean) | §6 (Definition 6.1, counit, coassoc.) | `permAct`, `permPartition`, `relabelBlocks`, `disintegrate`, equivariance, left/right counit & counterexample, inner/outer coassociativity & counterexamples |
| [`MagmaOperad.lean`](Papers/arxiv_2610_15006/MagmaOperad.lean) | §§7–8, §11.4 (Definition 7.1, Remark 7.2, Definition 8.1, Proposition 8.2) | `kernelPi`, `indepCondKernel`, `IsAdmissible`, `combine`, a.e. congruence, `combine_perm`, non-associativity witnesses, `renorm`, Proposition 8.2 (i)–(ii), `exists_not_inCombineRange` |
| [`Curvature.lean`](Papers/arxiv_2610_15006/Curvature.lean) | §§9–11 (Definition 9.1, Theorem 10.1) | `probCurvature`, `probCurvature_eq_klDiv_renorm`, vanishing iff `InCombineRange`, `klDiv_indepMeasure_eq_add_probCurvature`, 1-block vanishing, finite nonzero, dependent zero & marginal-KL refutation witnesses |

## Theorem-to-Source Correspondence

- **Section 2 (`Disco___1.tex:120-135`)**: `ProbCube`, `probCube_coe_isProbability`,
  `standardBorelSpace_unitInterval`, `standardBorelSpace_cube`.
- **Section 3 (`Disco___1.tex:136-157`)**: `CoordPartition`, `CoordPartition.toFinpartition`,
  `CoordPartition.piEquiv`, `CoordPartition.blockProj`, `CoordPartition.blockMeasure`,
  `CoordPartition.blockJointMeasure`, `CoordPartition.blockProdMeasure`,
  `CoordPartition.indepMeasure`, `CoordPartition.indiscrete`, `CoordPartition.finest`.
- **Section 4 (`Disco___1.tex:159-204`)**: `cdfSummary`, `measurable_cdfSummary`,
  `CoordPartition.jointSummary`, `CoordPartition.skeleton`, `CoordPartition.skeletonInd`,
  `CoordPartition.map_eval_skeleton` (Remark 4.1), `CoordPartition.skeleton_indepMeasure`,
  and §4 bullet 3 repair (`cdfSummary_skeleton_finest_eq`) + counterexample
  (`exists_coarse_cdf_ne_aggregated_subblock_cdf`).
- **Section 5 (`Disco___1.tex:206-280`)**:
  - Lemma 5.1: `cdfCondKernel`, `CoordPartition.condKernelSummary`,
    `CoordPartition.compProd_skeleton_condKernelSummary`,
    `CoordPartition.condKernelSummary_fiber_null`, `CoordPartition.condKernelSummary_fiber_one`,
    `CoordPartition.condKernelSummary_comp_skeleton`, `CoordPartition.lintegral_condKernelSummary`,
    `CoordPartition.setLIntegral_condKernelSummary`, `CoordPartition.integral_condKernelSummary`,
    `CoordPartition.setIntegral_condKernelSummary`, `CoordPartition.condKernelSummary_ae_unique`.
  - Remark 5.2: `CoordPartition.refineAt`, `CoordPartition.skeleton_null_pullback`,
    `CoordPartition.nested_skeleton_null_pullback`, `CoordPartition.nested_skeleton_null_union`,
    `CoordPartition.nested_disint_ae_unique`.
- **Section 6 (`Disco___1.tex:282-320`)**:
  - Definition 6.1: `permAct`, `permAct_one`, `permAct_mul`, `CoordPartition.permPartition`,
    `CoordPartition.relabelBlocks`, `CoordPartition.disintegrate`,
    `CoordPartition.disintegrate_permAct`, `CoordPartition.skeleton_relabelBlocks`.
  - Counit: `indiscrete_blockMeasure_map` (left counit), `finest_skeleton_eq_of_cdf_ae_id` /
    `finest_skeleton_eq_of_marginal_eq_volume` (right counit), and
    `exists_finest_skeleton_ne_self` (counterexample).
  - Coassociativity: `CoordPartition.refineAt_blockMeasure_{left,mid,right}`,
    `CoordPartition.outerSkeleton_inner_blockMeasure`,
    `CoordPartition.outerSkeleton_refineAt_eq_of_size_one`,
    `CoordPartition.outerSkeleton_refineAt_eq_of_ae`,
    `CoordPartition.exists_outerSkeleton_refineAt_ne_subblock`, and
    `CoordPartition.exists_outerSkeleton_refineAt_ne_otherBlock`.
- **Section 7 (`Disco___1.tex:321-432`)**:
  - Definition 7.1 & Remark 7.2: `kernelPi`, `CoordPartition.indepCondKernel`,
    `CoordPartition.IsAdmissible`, `CoordPartition.isAdmissible_skeleton_blockMeasure`,
    `CoordPartition.ae_indepCondKernel_fiber_eq_one`, `CoordPartition.combine`,
    `CoordPartition.combine_kernel_congr_ae`, `CoordPartition.permuteBlocks`,
    `CoordPartition.isAdmissible_permuteBlocks`, `CoordPartition.combine_perm`,
    `exists_combine_iterated_ne_refined`, `exists_nested_combine_inadmissible_skeleton`.
- **Section 8 & Section 11 bullet 4 (`Disco___1.tex:433-497, 587-590`)**:
  - Definition 8.1: `CoordPartition.renorm`, `CoordPartition.InCombineRange`.
  - Proposition 8.2 (i): `CoordPartition.blockMeasure_combine_of_isAdmissible`,
    `CoordPartition.skeleton_combine_of_isAdmissible`,
    `CoordPartition.condDistrib_combine_of_isAdmissible`,
    `CoordPartition.isAdmissible_iff_exists_disintegrate`.
  - Proposition 8.2 (ii): `CoordPartition.blockMeasure_renorm`, `CoordPartition.skeleton_renorm`,
    `CoordPartition.renorm_idempotent`, `CoordPartition.inCombineRange_iff_renorm_eq`,
    `CoordPartition.renorm_eq_self_iff_condDistrib_ae`.
  - Strict inclusion: `CoordPartition.exists_not_inCombineRange`,
    `CoordPartition.renorm_eq_self_of_one_block`, `CoordPartition.inCombineRange_of_one_block`.
- **Sections 9–11 (`Disco___1.tex:499-652`)**:
  - Definition 9.1: `CoordPartition.probCurvature`, `CoordPartition.probCurvature_def`,
    `CoordPartition.probCurvature_nonneg`.
  - Theorem 10.1: `CoordPartition.klDiv_combine_eq_add_probCurvature`,
    `CoordPartition.probCurvature_eq_klDiv_renorm`,
    `CoordPartition.probCurvature_eq_zero_iff_renorm_eq`,
    `CoordPartition.probCurvature_eq_zero_iff_inCombineRange`,
    `CoordPartition.probCurvature_renorm`, `CoordPartition.probCurvature_combine_of_isAdmissible`,
    `CoordPartition.isAdmissible_skeletonInd_blockMeasure`,
    `CoordPartition.combine_skeletonInd_eq_indepMeasure`,
    `CoordPartition.probCurvature_indepMeasure`,
    `CoordPartition.klDiv_indepMeasure_eq_add_probCurvature`,
    `CoordPartition.toReal_klDiv_indepMeasure_eq_add`.
  - Non-vacuity and concrete witnesses: `CoordPartition.exists_probCurvature_pos`,
    `CoordPartition.probCurvature_eq_zero_of_one_block`, `exists_probCurvature_pos_finite`,
    `exists_dependent_probCurvature_zero`, `exists_indep_klDiv_sum_marginal_cond_ne`.

## Verification

```bash
lake build
lake exe runLinter --no-build --in-shard \
  Papers.arxiv_2610_15006.Objects Papers.arxiv_2610_15006.Disintegration \
  Papers.arxiv_2610_15006.Cooperad Papers.arxiv_2610_15006.MagmaOperad \
  Papers.arxiv_2610_15006.Curvature
lake exe module-system \
  Papers.arxiv_2610_15006.Objects Papers.arxiv_2610_15006.Disintegration \
  Papers.arxiv_2610_15006.Cooperad Papers.arxiv_2610_15006.MagmaOperad \
  Papers.arxiv_2610_15006.Curvature
lake exe axioms \
  --module Papers.arxiv_2610_15006.Objects \
  --module Papers.arxiv_2610_15006.Disintegration \
  --module Papers.arxiv_2610_15006.Cooperad \
  --module Papers.arxiv_2610_15006.MagmaOperad \
  --module Papers.arxiv_2610_15006.Curvature
```

## Formalization Notes

All section, theorem, and line-span references cite the staged compiled LaTeX source
`Disco___1.tex` (692 lines) of Xuexing Lu, *DisCo Algebra: Why Disintegration and Combination Are
Not Inverses* (`arXiv:2610.15006v3`). Relative to an earlier 452-line draft (`Disco1.tex`),
`Disco___1.tex` introduces several mathematical corrections that are faithfully reflected and
formally verified in Lean 4 inside `namespace Papers.arxiv_2610_15006` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Section 7 (Magma-operad vs. operad associativity)**: `Disco___1.tex` (Definition 7.1 and
  Remark 7.2, `Disco___1.tex:323-423`) replaces the earlier draft's operad-associativity claim
  with a non-associative partial *magma-operad* $\gamma$, explicitly noting that associativity
  fails in general. In `MagmaOperad.lean`, `exists_combine_iterated_ne_refined` and
  `exists_nested_combine_inadmissible_skeleton` provide formal counterexamples for blocks of size
  $\ge 2$ showing both that two-stage combination disagrees with refined combination and that
  nested combination need not preserve outer-skeleton admissibility.
- **Theorem 10.1 Part 1 (KL decomposition)**: `Disco___1.tex` (`thm:kl`, `Disco___1.tex:529-540`)
  corrects the earlier draft's block-independence decomposition to
  $D_{\mathrm{KL}}(\mu \,\|\, \mu_1 \otimes \cdots \otimes \mu_k) = D_{\mathrm{KL}}(\Phi_k \,\|\,
  \Phi_k^{\mathrm{ind}}) + \mathcal{K}_{\mathcal{I}}(\mu)$, proved for all partition
  cardinalities `k : ℕ` in `Curvature.lean` (`CoordPartition.klDiv_indepMeasure_eq_add_probCurvature`).
  The earlier draft's alternative sum $\sum_{j=1}^k \mathbb{E}_{t_j}[D_{\mathrm{KL}}(\mu_j(\cdot
  \mid t_j) \,\|\, \mu_j)]$ in place of $\mathcal{K}_{\mathcal{I}}(\mu)$ fails even on
  independent product measures, as formally witnessed by `exists_indep_klDiv_sum_marginal_cond_ne`
  (for `CoordPartition.finest 2` and $\mu = (\tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1)^{\otimes
  2}$, both $D_{\mathrm{KL}}(\mu \,\|\, \mu_0 \otimes \mu_1)$ and $\mathcal{K}_{\mathcal{I}}(\mu)$
  are $0$, whereas the marginal-conditional KL sum equals $2\log 2 > 0$).
- **Section 11 bullet 4 (Strict inclusion $\mathrm{im}(\gamma) \subsetneq \mathcal{P}_n$)**:
  `Disco___1.tex:587-590` states the sharp non-triviality hypotheses $k \ge 2$ and $\exists j_0,\,
  |I_{j_0}| \ge 2$ (replacing the earlier draft's weaker condition $k < n$). Both
  `CoordPartition.exists_not_inCombineRange` (`MagmaOperad.lean`) and
  `CoordPartition.exists_probCurvature_pos` (`Curvature.lean`) require these sharp conditions; when
  $k = 1$, `CoordPartition.renorm_eq_self_of_one_block`,
  `CoordPartition.inCombineRange_of_one_block`, and `CoordPartition.probCurvature_eq_zero_of_one_block`
  prove that $R_{\mathcal{I}}(\mu) = \mu$, $\mathrm{im}(\gamma) = \mathcal{P}_n$, and
  $\mathcal{K}_{\mathcal{I}}(\mu) = 0$ unconditionally.

Within `Disco___1.tex` itself, three localized statements in Sections 4 and 6 omit cardinality or
marginal hypotheses needed for unconditional equality. All three are repairable without affecting
the main theory in Sections 7–11 (combination $\gamma$, renormalization $R_{\mathcal{I}}$,
Proposition 8.2, probability curvature $\mathcal{K}_{\mathcal{I}}(\mu)$, and Theorem 10.1), whose
results depend only on single-partition disintegration and combination rather than multi-level
cooperad coassociativity.

---

### 1. Sub-block CDF aggregation (§4, bullet 3, `Disco___1.tex:175-177`)

**Compiled source statement.** Under *Iterative compatibility* (`Disco___1.tex:175-177`), the
source asserts without restriction:

> *Iterative compatibility*: refining sub-blocks then aggregating CDFs = computing the coarse
> block CDF directly, by measure additivity---no extra axiom needed.

**Mathematical discrepancy.** Aggregating sub-block joint CDFs via the summary measure $\Phi_k$
takes $\mathbb{P}(\forall j,\, \Psi_j(V^{(j)}) \le \Psi_j(u^{(j)}))$, whereas the coarse joint
CDF takes $\mathbb{P}(\forall i,\, V_i \le u_i)$. Because sub-block joint CDFs $\Psi_j$ are not
injective when a block has size $|J_j| \ge 2$ and incomparable points can share the same CDF value,
the event $\{\Psi_j(V^{(j)}) \le \Psi_j(u^{(j)})\}$ can strictly contain $\{V^{(j)} \le u^{(j)}\}$.

**Formalized counterexample (`Objects.lean`).**
- `Papers.arxiv_2610_15006.exists_coarse_cdf_ne_aggregated_subblock_cdf`: for
  $\mu = \tfrac{1}{2}\delta_{(0,1,0)} + \tfrac{1}{2}\delta_{(1,0,1)} \in \mathcal{P}_3$,
  sub-block partition $J = (\{0, 1\}, \{2\})$, and $u = (0, 1, 1)$, we have
  $\Psi_0((0,1)) = \Psi_0((1,0)) = \tfrac{1}{2} = \Psi_0((0,1))$ while $(1,0) \not\le (0,1)$, so
  aggregating sub-block CDFs gives $\Phi_2(\Pi_J \le \Pi_J(u)) = 1$ whereas the coarse 3D CDF is
  $\mu([0, u]) = \tfrac{1}{2}$.

**Sharp repair (`Objects.lean`).**
- `Papers.arxiv_2610_15006.cdfSummary_skeleton_finest_eq`: when all sub-blocks have
  cardinality `1` (the finest partition $\mathcal{I}_{\mathrm{bot}} = \mathrm{finest}\ k$),
  aggregating the 1D marginal CDFs through the skeleton equals the coarse joint CDF identically for
  every $\nu \in \mathcal{P}_k$ and $u \in [0, 1]^k$.

---

### 2. Cooperad right counit on the finest partition (§6, `Disco___1.tex:318-319`)

**Compiled source statement.** At the end of Section 6 (`Disco___1.tex:318-319`), the source
states:

> The counit is $\varepsilon_n(\mu)=\mu$ for the finest partition (all blocks of size 1), satisfying
> the counit law.

**Mathematical discrepancy.** On the 1-block (`indiscrete`) partition, the single block marginal
recovers $\mu$ unconditionally. On the finest partition $\mathcal{I}_{\mathrm{bot}}$, however, the
skeleton $\Phi_n = (\Pi_{\mathcal{I}_{\mathrm{bot}}})_* \mu$ pushes each coordinate $u_i$ forward
by its 1D marginal CDF $F_i(x) = \mu_i([0, x])$, which equals the identity map $\mu_i$-a.e. only
under an a.e. uniformity/identity-CDF condition (note Section 2 explicitly avoids any assumption of
marginal uniformity, `Disco___1.tex:127`).

**Formalized counterexample (`Cooperad.lean`).**
- `Papers.arxiv_2610_15006.exists_finest_skeleton_ne_self`: for the Dirac point mass
  $\mu = \delta_0 \in \mathcal{P}_1$, the 1D CDF maps $0 \mapsto 1$, giving
  $(\mathrm{finest}\ 1).\mathrm{skeleton}\ \mu = \delta_1 \neq \delta_0$.

**Unconditional component and sharp repairs (`Cooperad.lean`).**
- Left counit (unconditional): `Papers.arxiv_2610_15006.indiscrete_blockMeasure_map` proves that
  the single block marginal of `(CoordPartition.indiscrete hn).disintegrate μ` recovers `μ` via the
  canonical coordinate equivalence `indiscreteCoordEquiv hn`.
- Right counit (sharp repair): `Papers.arxiv_2610_15006.finest_skeleton_eq_of_cdf_ae_id` proves
  `(CoordPartition.finest n).skeleton μ = μ` whenever each 1D marginal CDF satisfies $F_i(x) = x$
  $\mu_i$-a.e., with uniform-marginal specialization
  `Papers.arxiv_2610_15006.finest_skeleton_eq_of_marginal_eq_volume`.

---

### 3. Cooperad outer-skeleton coassociativity under refinement (§6, `Disco___1.tex:305-316`)

**Compiled source statement.** Section 6 (`Disco___1.tex:305-316`) asserts unconditional
coassociativity for a refinement $\mathcal{J}$ of $\mathcal{I}$:

> Coassociativity for a refinement $\mathcal{J}$ of $\mathcal{I}$:
> $\bigl(\mathrm{id}^{\otimes(r-1)}\otimes \Delta_{\mathcal{J}^{(r)}}\otimes
> \mathrm{id}^{\otimes(k-r)}\bigr)\circ\Delta_{\mathcal{I}} = \Delta_{\mathcal{J}}$,
> follows from iterated disintegration uniqueness and the additive compatibility of block CDF
> summaries.

**Mathematical discrepancy.** Iterated disintegration uniqueness (Remark 5.2,
`Disco___1.tex:255-280`) holds unconditionally, and both the leaf block marginals of the refined
partition and the inner $Q$-skeleton match unconditionally. However, applying `disintegrate` on the
coarse-grained outer partition `outerPartition` to the refined skeleton
`(P.refineAt r Q).skeleton μ` replaces each block's joint CDF $\Psi_j$ by the CDF of lower-level
block CDF summaries, which encounters two distinct obstructions:
1. If a sub-block of $Q$ has cardinality $\ge 2$, aggregating sub-block CDFs can disagree with the
   block-$r$ CDF (as in Item 1 above).
2. Even if $Q$ is trivial, if an unsplit block $j \neq r$ of $P$ has cardinality $\ge 2$, taking the
   1D CDF of the pushforward $(\Psi_j)_* \mu_j$ at $\Psi_j(u^{(j)})$ compares the scalar
   summary $\Psi_j(V^{(j)}) \le \Psi_j(u^{(j)})$ rather than the vector inequality
   $V^{(j)} \le u^{(j)}$.

**Formalized counterexamples (`Cooperad.lean`).**
- `Papers.arxiv_2610_15006.CoordPartition.exists_outerSkeleton_refineAt_ne_subblock`: for
  `P = indiscrete 3`, `Q = ({0, 1}, {2})`, and
  $\mu = \tfrac{1}{2}\delta_{(0,1,0)} + \tfrac{1}{2}\delta_{(1,0,1)}$, the coarse outer skeleton
  of `(P.refineAt 0 Q).skeleton μ` assigns positive mass to `{1}`, whereas `P.skeleton μ`
  assigns mass `0` to `{1}`.
- `Papers.arxiv_2610_15006.CoordPartition.exists_outerSkeleton_refineAt_ne_otherBlock`: for
  `P = ({0, 1}, {2})`, `r = 1`, `Q = indiscrete 1`, and the same $\mu$, the coarse outer skeleton
  of `(P.refineAt 1 Q).skeleton μ` assigns positive mass to `{t | t 0 = 1}`, whereas
  `P.skeleton μ` assigns mass `0`.

**Unconditional components and sharp repairs (`Cooperad.lean`).**
- Leaf marginals (unconditional): `CoordPartition.refineAt_blockMeasure_left`,
  `CoordPartition.refineAt_blockMeasure_mid`, and `CoordPartition.refineAt_blockMeasure_right`.
- Inner skeleton (unconditional): `CoordPartition.outerSkeleton_inner_blockMeasure` proves that
  the block-$r$ marginal of `(P.refineAt r Q).skeleton μ` coincides with
  `Q.skeleton (P.blockMeasure μ r)`.
- Outer skeleton (sharp repairs): `CoordPartition.outerSkeleton_refineAt_eq_of_size_one` proves
  exact outer-skeleton agreement whenever all sub-blocks of $Q$ and all remaining blocks $j \neq r$
  of $P$ have cardinality `1`; `CoordPartition.outerSkeleton_refineAt_eq_of_ae` gives the general
  a.e. CDF-aggregation characterization.
