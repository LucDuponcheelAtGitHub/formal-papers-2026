# On Lipschitzian Properties of Multifunctions Defined Implicitly by "Split" Feasibility Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amos Uderzo, *"On Lipschitzian properties of multifunctions defined implicitly by 'split' feasibility problems"*, `arXiv:2603.29703v2` (submitted 2026-08-25, updated 2026-08-26; source `Reich80.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed during the Lean 4 formalization of Amos Uderzo, *"On Lipschitzian properties of multifunctions defined implicitly by 'split' feasibility problems"* (`arXiv:2603.29703v2`, source file `Reich80.tex`), together with Lean counterexamples satisfying all standing assumptions and amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Corollary 1 — Global vs. Tail Sequence Solvability

- **Source location**: Section 3.1, Corollary 1 (`arXiv:2603.29703v2`, `Reich80.tex`).
- **Note**: Corollary 1 states that under the hypotheses of Theorem 3.1 at $(\bar p, \bar x) \in \mathrm{graph}\,\Sigma$, for *every* sequence $(p_n)_{n\in\mathbb{N}}$ with $p_n \to \bar p$ there exists a sequence $(x_n)_{n\in\mathbb{N}}$ with $x_n \in \Sigma(p_n)$ for all $n \in \mathbb{N}$ converging to $\bar x$. Its proof passes from $p_n \to \bar p$ to $p_n \in B[\bar p; \zeta]$ "without loss of generality" and writes the Theorem 3.1 error bound for every $n \in \mathbb{N}$. However, for early indices $n$ before the tail enters $B[\bar p; \zeta]$, the perturbed solution set $\Sigma(p_n)$ can be empty even when all hypotheses of Theorem 3.1 hold.
- **Lean counterexample**: `Papers.arxiv_2603_29703.exists_counterexample_corollary_3_1_1` (`DualRegularity.lean`) on $P = \mathbb{X} = \mathbb{Y} = \mathbb{R}$ with $C(p) = \mathbb{R}$, $Q(p) = [|p|, +\infty)$, $A(p, x) = (1 - p)x$, $\bar p = \bar x = 0$, $\delta = 1/2$, and $p_0 = 1$, $p_n = 1/(n+1)$ for $n \ge 1$. All standing `(a₁)` assumptions, lower semicontinuity, continuity of $p \mapsto A(p, \bar x)$, and $(\mathrm{DRC})$ ($\tau(1/2) \ge 1/2 > 0$) hold and $p_n \to 0$, yet $\Sigma(p_0) = \Sigma(1) = \varnothing$.
- **Formalized statement**: `Papers.arxiv_2603_29703.exists_tendsto_solMap_tail_of_drc` (`DualRegularity.lean`) proves the existence of a tail threshold $N \in \mathbb{N}$ and a sequence $(x_n)_{n\in\mathbb{N}}$ converging to $\bar x$ with $x_n \in \Sigma(p_n)$ for all $n \ge N$ (and `Papers.arxiv_2603_29703.exists_tendsto_linear_solMap_tail_of_drc` in `LipschitzProperties.lean` gives the corresponding tail linear convergence statement for the remark following Theorem 3.2).

---

### 2. Section 3.1 — Reciprocal Factor in the Subtransversality Error Bound

- **Source location**: Section 3.1, subtransversality discussion (`arXiv:2603.29703v2`, `Reich80.tex`).
- **Note**: Subtransversality of $\Omega_1, \Omega_2$ with $\alpha \in (0, 1)$ is defined by $\alpha\,\mathrm{dist}(x; \Omega_1 \cap \Omega_2) \le \max\{\mathrm{dist}(x; \Omega_1), \mathrm{dist}(x; \Omega_2)\}$. In the concluding chain of inequalities in Section 3.1, solving for $\mathrm{dist}(x; \Sigma(p))$ leaves $\alpha$ in the numerator rather than dividing by $\alpha$, yielding the bound $\alpha \max\{1, \kappa\}\,\nu(p, x)$ instead of $\alpha^{-1} \max\{1, \kappa\}\,\nu(p, x)$. Since $\alpha \in (0, 1)$, the bound with $\alpha \max\{1, \kappa\}$ can fail even in simple examples.
- **Lean counterexample**: `Papers.arxiv_2603_29703.subtransversal_const_counterexample` (`DualRegularity.lean`) on $P = \mathbb{X} = \mathbb{Y} = \mathbb{R}$ with $C(p) = [0, +\infty)$, $Q(p) = \mathbb{R}$, $A(p, x) = x$, $\alpha = 1/2$, $\kappa = 1/2$, and $(\bar p, \bar x) = (0, 0)$. Every standing convexity/closedness/nonemptiness, local nonemptiness, uniform subtransversality, and uniform subregularity hypothesis holds on $[-1, 1] \times [-1, 1]$, yet for negative $x$ arbitrarily close to $0$ one has $\mathrm{dist}(x; \Sigma(0)) = -x > \tfrac{1}{2}(-x) = \alpha\max\{1, \kappa\}\,\nu(0, x)$.
- **Formalized statement**: `Papers.arxiv_2603_29703.solMap_errorBound_of_subtransversal` and `Papers.arxiv_2603_29703.solMap_infDist_errorBound_of_subtransversal` (`DualRegularity.lean`) establish the local error bound with the reciprocal constant $\alpha^{-1} \max\{1, \kappa\}$.

---

### 3. Corollary 4 — Fiber-Wide Hypotheses for Local Hausdorff-Lipschitzness

- **Source location**: Section 3.4, Corollary 4 (`arXiv:2603.29703v2`, `Reich80.tex`).
- **Note**: The hypotheses of Theorem 3.4 localize $C$, $Q$, $A$, and $(\mathrm{DRC})$ only around a single graph pair $(\bar p, \bar x)$, whereas local Hausdorff-Lipschitzness $\mathrm{haus}(\Sigma(p_1), \Sigma(p_2)) \le \ell\, d(p_1, p_2)$ depends on the entire fibers $\Sigma(p_1)$ and $\Sigma(p_2)$. Even if Theorem 3.4's hypotheses hold at $(\bar p, \bar x)$ and both $(\tilde{\mathrm{v}}_1)$ and $(\tilde{\mathrm{v}}_2)$ hold around $\bar p$ (with $Q$ locally compact around $\bar p$, as stated in `arXiv:2603.29703v2`), a jump along the fiber away from $\bar x$ can destroy local Hausdorff-Lipschitzness.
- **Lean counterexample**: `Papers.arxiv_2603_29703.exists_counterexample_corollary_3_4_2` (`LipschitzProperties.lean`) on $P = \mathbb{X} = \mathbb{Y} = \mathbb{R}$ with $C(p) = [0, 1]$, $A(p, x) = x$, $Q(0) = [-1, 1]$, $Q(p) = [-1, 1/2]$ for $p \neq 0$, and $(\bar p, \bar x) = (0, 0)$. All hypotheses of Theorem 3.4 at $(0, 0)$ hold (with $\delta = 1/4$, $\tau_{A,Q}(1/4) = +\infty$, $\tau_C(1/4) \ge 1$), both $C$ and $Q$ are locally compact around $0$, and every $A(p, \cdot)$ is bijective, yet $\Sigma(0) = [0, 1]$ and $\Sigma(p) = [0, 1/2]$ for $p \neq 0$, so $\mathrm{haus}(\Sigma(0), \Sigma(p)) = 1/2$ for every $p \neq 0$.
- **Formalized statement**: `Papers.arxiv_2603_29703.solMap_locallyHausdorffLipschitz_of_drc` (`LipschitzProperties.lean`) assumes the Aubin and $(\mathrm{DRC})$ hypotheses at $(\bar p, x)$ for every $x \in \Sigma(\bar p)$ (with $Q$ locally compact around $\bar p$ in $(\tilde{\mathrm{v}}_2)$) and proves compactness of $\Sigma(\bar p)$, local nonemptiness of $\Sigma(p)$, and local Hausdorff-Lipschitz continuity of $\Sigma$ around $\bar p$.

## Source & Attribution

- **Title**: *On Lipschitzian properties of multifunctions defined implicitly by "split" feasibility problems*
- **Author(s)**: Amos Uderzo
- **Copyright**: Copyright © 2026 Amos Uderzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29703v2 (`arXiv:2603.29703v2`, submitted 2026-08-25, updated 2026-08-26); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version & coverage**: Formalized from `arXiv:2603.29703v2` (`Reich80.tex`, submitted 2026-08-25, updated 2026-08-26). Covers all formalizable definitions, propositions, lemmas, theorems, corollaries, remarks, and concrete examples in Sections 1–4. Section 5 (*Conclusions*) is qualitative prose containing no formal statements.
- **Proof notes & formalization notes**: Three statement discrepancies in the source preprint are documented with Lean counterexamples and amended theorems in `## Formalization Notes`. In Section 4, Theorem 4.1 is proved directly in general real normed parameter and image spaces (with Banach decision space) via convexity and continuity at an interior point (`ConvexOn.continuousOn_tfae`), matching the paper's primary proof; Remark 4.1(i)'s alternative Banach-space proof sketch via the Robinson–Ursescu theorem is not needed for Theorem 4.1 and is omitted.

## Namespace & Non-Degenerate Witnesses

All paper-specific definitions, lemmas, and theorems live in `namespace Papers.arxiv_2603_29703` and are re-exported from [`Papers/arxiv_2603_29703.lean`](Papers/arxiv_2603_29703/). Beyond general real normed and Banach spaces `(P, X, Y)` and 1D examples from the paper, non-degenerate intended-domain witnesses over `P = ℝ`, `X = EuclideanSpace ℝ (Fin 2)`, `Y = ℝ` explicitly verify joint satisfiability of all hypotheses and exact moduli (`posWitness*`, `negWitness*` in `UpperLipschitz.lean`, and `posLinear_joint_witness` in `ConvexPerturbations.lean`).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 & Sections 2.1–2.2 (*SFP, Lipschitzian properties, Basic Lemma*) | [`Preliminaries.lean`](Papers/arxiv_2603_29703/Preliminaries.lean) | `solMap`, `meritAQ`, `meritC`, `meritFun`, `isClosed_solMap`, `convex_solMap`, `solMap_eq_sublevel_meritFun`, `lipschitzWith_meritFun_right`, `convexOn_meritFun_right`, `IsLipLscAtWith`, `IsCalmMultiAtWith`, `IsIsolatedCalmAt`, `IsLipUscAtWith`, `HasAubinAroundWith`, `exactLipLscBound`, `exactCalmMultiBound`, `exactLipUscBound`, `exactAubinBound`, `IsLscMultiAt`, `IsInnerSemicontinuousAt`, `IsLocallyCompactAround`, `IsMapCalmAtMetricWith`, `IsMapLipAroundWith`, `IsUnifCalmAtWith`, `IsJointLipAroundWith`, `partialStrongSlope`, `partialSlopeModulus`, `basic_lemma`, `continuousAt_meritFun_left`, `hasAubinAround_iff_locallyLipschitz_infDist` |
| Section 2.3 (*Tools from convex analysis*) | [`ConvexTools.lean`](Papers/arxiv_2603_29703/ConvexTools.lean) | `isClosed_dualNormalCone`, `convex_dualNormalCone`, `zero_mem_dualNormalCone`, `dualNormalCone_eq_singleton_zero_of_mem_interior`, `convex_cthickening_of_convex`, `convexSubdiff`, `convexSubdiff_add_eq`, `convexSubdiff_comp_continuousLinearMap_eq`, `convexSubdiff_infDist_of_mem`, `convexSubdiff_infDist_of_notMem`, `convexSubdiff_infDist_eq`, `descendingSlope_eq_infEDist_convexSubdiff`, `subdiffSlopeModulus`, `convex_global_error_bound`, `IsConvexMultifunction`, `convexOn_infDist_of_isConvexMultifunction` |
| Section 3.1 (*DRC, local solvability, error bounds, subtransversality*) | [`DualRegularity.lean`](Papers/arxiv_2603_29703/DualRegularity.lean) | `tauAQ`, `tauC`, `drcModulus`, `IsDualRegularAtWith`, `IsDualRegularAt`, `drcModulus_le_partialSlopeModulus`, `solMap_errorBound_of_drc`, `solMap_infDist_errorBound_of_drc`, `exists_tendsto_solMap_tail_of_drc`, `exists_counterexample_corollary_3_1_1`, `tauAQHilbert`, `tauCHilbert`, `tauAQ_eq_tauAQHilbert`, `tauC_eq_tauCHilbert`, `ex31_nonexistence`, `ex32_no_errorBound`, `ex33_drc_errorBound`, `IsSubregularAt`, `isSubregularAt_iff_areSubtransversalAt_graph`, `solMap_errorBound_of_subtransversal`, `subtransversal_const_counterexample` |
| Sections 3.2–3.4 (*Lipschitz l.s.c., calmness, isolated calmness, Aubin property*) | [`LipschitzProperties.lean`](Papers/arxiv_2603_29703/LipschitzProperties.lean) | `solMap_isLipLscAt_of_drc`, `exists_tendsto_linear_solMap_tail_of_drc`, `solMap_isCalmMultiAt_of_drc`, `solMap_isIsolatedCalmAt_of_drc`, `solMap_hasAubinAround_of_drc`, `solMap_eq_singleton_of_isIsolatedCalm`, `solMap_linear_convergence_of_aubin`, `ex34_aubin_without_drc`, `exists_counterexample_corollary_3_4_2`, `isMapLipAround_of_isJointLipAround_linear`, `solMap_locallyHausdorffLipschitz_of_drc` |
| Section 3.5 (*Global DRC and Lipschitz upper semicontinuity*) | [`UpperLipschitz.lean`](Papers/arxiv_2603_29703/UpperLipschitz.lean) | `tauAQGlobal`, `tauCGlobal`, `gdrcModulus`, `IsGloballyDualRegularAt`, `gdrcModulus_le_subdiffSlopeModulus`, `solMap_global_errorBound_of_gdrc`, `solMap_isLipUscAt_of_gdrc`, `solMap_isLipUscAt_of_gdrc_global`, `posWitness_solMap_isLipUscAt_and_bound`, `posWitness_solMap_exactLipUscBound_eq`, `negWitness_not_isLipUscAt`, `exists_isLipUscAt_not_gdrc_not_solMap_isLipUscAt` |
| Section 4 (*Convex perturbations in normed spaces*) | [`ConvexPerturbations.lean`](Papers/arxiv_2603_29703/ConvexPerturbations.lean) | `solMapLinear`, `shiftConstraint`, `linPartA`, `tauAQLinear`, `tauCLinear`, `drcModulusLinear`, `IsDualRegularAtLinear`, `isConvexMultifunction_solMapLinear`, `exists_not_isConvexMultifunction_drop_C`, `exists_not_isConvexMultifunction_drop_Q`, `exists_not_isConvexMultifunction_drop_A`, `solMapLinear_hasAubinAround_of_convex`, `solMap_hasAubinAround_of_convex`, `solMapLinear_hasAubinAround_of_convex_finiteDimensional`, `posLinear_joint_witness` |
