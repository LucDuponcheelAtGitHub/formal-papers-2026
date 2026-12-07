# Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in $\mathbb{C}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.02601v1`.

## Formalization Notes

All theorem, lemma, and corollary statements in *Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in $\mathbb{C}$* (`arXiv:2609.02601v1`, Hongrong Chen, Guokuan Shao, Jujie Wu, Wei Xia) hold verbatim as written and are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The single typographical sign discrepancy observed during formalization occurs inside two proof displays:

### 1. Proof-display sign of $\partial_z u$ and $\partial_{\bar z} u$

* **Source location**: Section 3, proof of Lemma 3.2 (Eq. (3.7)) and proof of Theorem 1.4(1) in `arXiv:2609.02601v1`.
* **Note**: In Subsection 3.1 (Eq. (3.1)), the Wirtinger derivatives of $u(z) = \log(-\log|f(z)|^2)$ away from $Z(f)$ are correctly given by
  $$\frac{\partial u}{\partial z} = \frac{f'(z)}{f(z)\log|f(z)|^2}, \qquad \frac{\partial u}{\partial \bar z} = \frac{\overline{f'(z)}}{\overline{f(z)}\log|f(z)|^2}.$$
  Since $\log|f(z)|^2 < 0$ when $|f(z)| < \tfrac{1}{10}$, differentiating $\log(-\log|f(z)|^2)$ yields a positive sign in front of $f' / (f \log|f|^2)$. By contrast, the proof displays in the proof of Lemma 3.2 (Eq. (3.7)) and the proof of Theorem 1.4(1) include an extraneous minus sign:
  $$\frac{\partial u}{\partial z} = -\frac{f'(z)}{f(z)\log|f(z)|^2}, \qquad \frac{\partial u}{\partial \bar z} = -\frac{\overline{f'(z)}}{\overline{f(z)}\log|f(z)|^2}.$$
* **Formal verification**:
  * Positive identities: [`Papers.arxiv_2609_02601.wirtingerDeriv_logLogU_of_ne_zero`](Papers/arxiv_2609_02601/DifferentialIdentities.lean) and [`Papers.arxiv_2609_02601.conjWirtingerDeriv_logLogU_of_ne_zero`](Papers/arxiv_2609_02601/DifferentialIdentities.lean).
  * Counterexample to the proof-display sign under all standing hypotheses of Section 3 (`Ω = Metric.ball 0 (1 / 20)`, `f = id`, `z = 1 / 40`): [`Papers.arxiv_2609_02601.errata_logLogU_first_deriv_sign_counterexample`](Papers/arxiv_2609_02601/EndpointL1Second.lean) (proved under standard Lean axioms).
  * Impact: Because all subsequent bounds in Lemma 3.2 and Theorem 1.4 take the modulus $|\partial_z u|$, and the second-order identities in Subsection 3.1 (Eqs. (3.2)–(3.6)) use the correct sign from Eq. (3.1), no theorem, lemma, or corollary statement is affected.

## Source & Attribution

- **Title**: *Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in $\mathbb{C}$*
- **Author(s)**: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei Xia
- **Copyright**: Copyright © 2026 Hongrong Chen, Guokuan Shao, Jujie Wu, Wei Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02601 (`arXiv:2609.02601v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every result, lemma, theorem, corollary, differential identity, and sharpness remark in `arXiv:2609.02601v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or conjectural hypotheses. All statements hold verbatim as written in the preprint; a minor sign typo in two proof displays of $\partial_z u$ and $\partial_{\bar z} u$ is recorded in `## Formalization Notes`.

## Module Map

| Module | Paper Coverage & Main Declarations |
|:--- |:--- |
| [`Papers/arxiv_2609_02601.lean`](Papers/arxiv_2609_02601/) | Public root export of all formalization modules |
| [`Basic.lean`](Papers/arxiv_2609_02601/Basic.lean) | Distributional Laplacian (`HasWeakLaplacianOn`), local normal-form coordinate balls, 1D Hausdorff and conformal/radial integration helpers |
| [`AnnulusGreen.lean`](Papers/arxiv_2609_02601/AnnulusGreen.lean) | Conformal annulus Green identities and circle boundary estimates |
| [`HalfDomainAsymptotics.lean`](Papers/arxiv_2609_02601/HalfDomainAsymptotics.lean) | Boundary $C^1$ domains (`HasC1BoundaryAtZero`), implicit-function graph reduction, Lemma 2.1 (Eq. (2.1)): `lemma_half_domain_asymptotics`, `lemma_half_domain_upper_bounds` |
| [`LevelSetAsymptotics.lean`](Papers/arxiv_2609_02601/LevelSetAsymptotics.lean) | Theorem 1.1 (Eqs. (1.1)–(1.2)): `theorem_level_set_asymptotics`; Theorem 1.2: `theorem_level_set_upper_bounds`; Corollary 1.3: `corollary_uniform_level_set_bounds` |
| [`Removability.lean`](Papers/arxiv_2609_02601/Removability.lean) | Lemma 3.1: `hasWeakConjWirtingerDerivOn_ball_of_punctured_of_memLp`; $1/z$ sharpness remark: `not_hasWeakConjWirtingerDerivOn_unitBall_invZeroFn`; Lemma 3.3: `hasWeakSolutionOn_ball_of_punctured_of_continuousOn`, `hasWeakLaplacianOn_ball_of_punctured_of_continuousOn`, `hasWeakPureSecondWirtingerDerivOn_ball_of_punctured_of_continuousOn`; $\log\lvert z\rvert$ sharpness remark: `integral_laplacian_mul_logNormFn`, `not_hasWeakLaplacianOn_unitBall_logNormFn` |
| [`DifferentialIdentities.lean`](Papers/arxiv_2609_02601/DifferentialIdentities.lean) | Subsection 3.1 pointwise derivatives and Laplacians of $u = \log(-\log\lvert f\rvert^2)$ and $v = u^{-1}$ (Eqs. (3.1)–(3.6)) |
| [`LogLogSobolev.lean`](Papers/arxiv_2609_02601/LogLogSobolev.lean) | Lemma 3.2: `lemma_logLogU_memWkpLoc_two` ($u \in W^{1,2}_{\mathrm{loc}}(\Omega)$) |
| [`EndpointL1First.lean`](Papers/arxiv_2609_02601/EndpointL1First.lean) | Theorem 1.4: `theorem_endpoint_L1_u` ($u \in W^{1,2}_{\mathrm{loc}}$, $u \notin W^{1,p}_{\mathrm{loc}}$ for $p > 2$, $\Delta u = g_u \in L^1_{\mathrm{loc}}$, $u \notin W^{2,1}_{\mathrm{loc}}$) |
| [`RecipLogLogWeakDeriv.lean`](Papers/arxiv_2609_02601/RecipLogLogWeakDeriv.lean) | Theorem 1.5(1)–(3) for $v = (\log(-\log\lvert f\rvert^2))^{-1}$: continuity, $L^\infty$, $W^{1,2}_{\mathrm{loc}}$, failure of $W^{1,p}_{\mathrm{loc}}$ ($p > 2$), $g_v \in L^1_{\mathrm{loc}}$, and distributional $\Delta v = g_v$ |
| [`RecipLogLogPureSecond.lean`](Papers/arxiv_2609_02601/RecipLogLogPureSecond.lean) | Theorem 1.5(4) positive regularity: `recipLogLogVPureSecond_memLpLoc_one`, `recipLogLogV_hasWeakPureSecondWirtingerDerivOn`, `recipLogLogV_memWkpLoc_one_two` ($v \in W^{2,1}_{\mathrm{loc}}(\Omega)$) |
| [`EndpointL1Second.lean`](Papers/arxiv_2609_02601/EndpointL1Second.lean) | Theorem 1.5(4) negative regularity (`recipLogLogV_not_memWkpLoc_snd_gt_one`), full bundled Theorem 1.5: `theorem_endpoint_L1_v`, witness `endpoint_L1_v_witness`, and proof-display counterexample `errata_logLogU_first_deriv_sign_counterexample` |
| [`EndpointLinfty.lean`](Papers/arxiv_2609_02601/EndpointLinfty.lean) | Section 4 / Theorem 1.6: `endpointLinftyCounterexample`, `endpointLinfty_not_memWkpLoc`, and the critical-exponent remark ($q \ge 3$): `endpointUPow_memWkpLoc` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2609_02601
lake exe axioms --module Papers.arxiv_2609_02601
```
