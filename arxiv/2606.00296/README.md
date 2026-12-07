# Is Zero-Shot Super-Resolution Possible in Operator Learning? (`arXiv:2606.00296v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of the mathematical results from Unique Subedi and Ambuj Tewari,
*"Is Zero-Shot Super-Resolution Possible in Operator Learning?"* (`arXiv:2606.00296v1`).

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing Unique Subedi and
Ambuj Tewari, *"Is Zero-Shot Super-Resolution Possible in Operator Learning?"* (`arXiv:2606.00296v1`,
`arxiv_v1.tex`). For each item, the Lean 4 formalization ships both
a compiling counterexample on genuine mathematical carriers satisfying the literal main-text
statement and the repaired formal statement matching the proof in the appendix.

---

### 1. Input Positivity vs. Modulus Bound in Theorem 1

- **Source location**: Section 4, Theorem 1 (lines 229–230 of
  `arxiv_v1.tex`) vs. Appendix A.2 (line 979) and Appendix A.3 (line 1065).
- **Note**: In Section 4, Theorem 1 assumes that every sample input $v \sim \mu$ satisfies
  $$a \le |v(x)| \le 1 \quad \text{for all } x \in \mathcal{X} = [0, 1)$$
  for a constant $a > 0$. However, the proof in Appendices A.2 and A.3 uses pointwise positivity
  $v(x) \ge a$ (i.e., $a \le v(x) \le 1$) to lower-bound the weighted first moment:
  $$\int_0^1 x\, v(x)\, dx \ge a \int_0^1 x\, dx = \frac{a}{2} > 0.$$
  If sign changes are permitted while maintaining $|v(x)| = 1$ everywhere on $[0, 1)$, the
  weighted integral $\int_0^1 x\, v(x)\, dx$ can vanish identically. Specifically, define
  $$v_0(x) := \begin{cases} 1 & \text{if } x < 1 / \sqrt{2}, \\ -1 & \text{if } x \ge 1 / \sqrt{2}, \end{cases}$$
  and let $\mu = \delta_{v_0}$ be the Dirac probability measure on $L^2([0, 1))$ supported on $v_0$.
  Then $|v_0(x)| = 1 \in [a, 1]$ with $a = 1$ for every $x \in [0, 1)$, yet
  $$\int_0^1 x\, v_0(x)\, dx = \int_0^{1/\sqrt{2}} x\, dx - \int_{1/\sqrt{2}}^1 x\, dx = \frac{1}{4} - \frac{1}{4} = 0.$$
  Consequently, every rank-one operator $(\operatorname{G}_\xi v_0)(y) = f_\xi(y) \int_0^1 x\, v_0(x)\, dx$
  in $\mathcal{G}$ vanishes identically on $v_0$, so the zero estimator $\widehat{\operatorname{F}}_n \equiv 0$
  achieves expected test error $0 < \frac{1}{4}(1 - \frac{1}{m})$ on every refined grid.
- **Lean counterexample**: `Papers.arxiv_2606_00296.impossibility_abs_counterexample` in
  `Papers/arxiv_2606_00296/LowerBound.lean`.
- **Amended formalization**: `Papers.arxiv_2606_00296.impossibility_part_one` in
  `Papers/arxiv_2606_00296/RankOneOperators.lean` and
  `Papers.arxiv_2606_00296.impossibility_part_two_lintegral`,
  `Papers.arxiv_2606_00296.impossibility_part_two`, and
  `Papers.arxiv_2606_00296.impossibility_of_zeroShot_superResolution` in
  `Papers/arxiv_2606_00296/LowerBound.lean` use the lower-bounded hypothesis `a ≤ v x ∧ v x ≤ 1`
  (`unitIntervalMeasure`-a.e., for `μ`-a.e. `v`).

---

### 2. Quantifier Order and Sample Expectation in Theorem 1

- **Source location**: Section 4, Theorem 1 (lines 231 and 250–264 of
  `arxiv_v1.tex`) vs. Appendix A.3 (lines 1007–1020).
- **Note**: In Section 4, Theorem 1 is phrased with the existential quantifier over the
  ground-truth operator preceding the universal quantifier over estimators:
  *"Then there exists a ground-truth operator $\operatorname{G} \in \mathcal{G}$ such that ... For
  every estimator $\widehat{\operatorname{F}}_n : L^2(\mathcal{X}) \to L^2(\mathcal{Y})$ trained on
  samples $\{(v_i, w_i)\}_{i=1}^n$ ... the expected test error ... satisfies $\mathbb{E}_{v \sim \mu}[\dots] \ge \frac{a^2}{4}(1 - \frac{1}{m})$."*
  Literally read, if $\operatorname{G} \in \mathcal{G}$ is chosen before $\widehat{\operatorname{F}}_n$,
  then for that fixed $\operatorname{G}$ one can take the constant-in-samples estimator
  $\widehat{\operatorname{F}}_n(\{(v_i, w_i)\}_{i=1}^n)(v)(y) := \operatorname{G}(v)(y)$, which is
  measurable and incurs expected test error $0$ on every grid. Moreover, for a fixed training draw
  $(v_1, \dots, v_n)$, an estimator can hardcode a single finite sign pattern on $\mathcal{Y}_{\mathrm{test}}$.
  Appendix A.3 instead averages over the Rademacher sequence $\xi$ and the $n$ i.i.d. training draws
  $(v_1, \dots, v_n) \sim \mu^{\otimes n}$ first, showing that for every measurable learning rule
  $\widehat{\operatorname{F}}_n$, there exists $\operatorname{G} \in \mathcal{G}$ whose sample-averaged
  expected test error is at least $\frac{a^2}{4}(1 - \frac{1}{m})$.
- **Lean counterexample**: `Papers.arxiv_2606_00296.impossibility_fixed_G_counterexample` in
  `Papers/arxiv_2606_00296/LowerBound.lean`.
- **Amended formalization**: `Papers.arxiv_2606_00296.impossibility_part_two_lintegral`,
  `Papers.arxiv_2606_00296.impossibility_part_two`, and
  `Papers.arxiv_2606_00296.impossibility_of_zeroShot_superResolution` in
  `Papers/arxiv_2606_00296/LowerBound.lean` quantify `∀ Fhat, ∃ G ∈ rankOneOperatorClass` and
  evaluate the outer expectation over `(v₁, ..., vₙ) ~ μ^n` and `v ~ μ`.

---

### 3. Leading Discretization-Error Coefficient in Theorem 3

- **Source location**: Section 7, Theorem 3 (lines 777–791 of
  `arxiv_v1.tex`) vs. Appendix H (lines 1421–1431).
- **Note**: The theorem statement in Section 7 writes the discrete input-discretization bound
  with leading term $2(\varepsilon_{k_1} + \varepsilon_{k_2})$:
  $$\mathcal{E}_\mu(\widehat{\operatorname{F}}_n, \operatorname{G}, \mathcal{X}_{\mathrm{test}}, \mathcal{Y}_{\mathrm{test}})
  \le 2(\varepsilon_{k_1} + \varepsilon_{k_2})
  + 2 \frac{|\mathcal{Y}_{\mathrm{train}}|}{|\mathcal{Y}_{\mathrm{test}}|} (2\nu - 1)
    \mathcal{E}_\mu(\widehat{\operatorname{F}}_n, \operatorname{G}, \mathcal{X}_{\mathrm{train}}, \mathcal{Y}_{\mathrm{train}})
  + 16 \left(1 - \frac{|\mathcal{Y}_{\mathrm{train}}|}{|\mathcal{Y}_{\mathrm{test}}|}\right) c^2 \beta^{2\alpha}.$$
  However, the proof in Appendix H applies $(a + b)^2 \le 2(a^2 + b^2)$ twice: once to split
  $|\widehat{\operatorname{F}}_n(v_{\mid \mathcal{X}_{\mathrm{test}}})(y) - \operatorname{G}(v)(y)|^2$
  around $\widehat{\operatorname{F}}_n(v_{\mid \mathcal{X}_{\mathrm{train}}})(y)$ (yielding factor $2$),
  and a second time to split
  $|\widehat{\operatorname{F}}_n(v_{\mid \mathcal{X}_{\mathrm{test}}})(y) - \widehat{\operatorname{F}}_n(v_{\mid \mathcal{X}_{\mathrm{train}}})(y)|^2$
  around $\widehat{\operatorname{F}}_n(v)(y)$ (yielding factor $2 \times 2 = 4$), arriving at
  $4(\varepsilon_{k_1} + \varepsilon_{k_2})$ in line 1429.
  The factor $2(\varepsilon_{k_1} + \varepsilon_{k_2})$ in the Section 7 display can be exceeded: on
  $\mathcal{Y} = [0, 1)$ with $\mathcal{Y}_{\mathrm{train}} = \mathcal{Y}_{\mathrm{test}} = \{0\}$,
  dyadic input grids $\mathcal{X}_k$ of size $2^{k+1}$ with left-grid-point input restriction,
  $v_0(x) = x^2$ under $\mu = \delta_{v_0}$, $\operatorname{G} \equiv 0$, and
  $\widehat{\operatorname{F}}(v)(y) = 1 + 32\, v(1/4) - 64\, v(1/8)$, every regularity and
  discretization-invariance hypothesis holds with $\varepsilon_0 = 1$, $\varepsilon_1 = 1$, and
  $\varepsilon_k = 0$ for $k \ge 2$. At $k_1 = 0$ and $k_2 = 1$, the training error is $(1 - 0)^2 = 1$
  and the test error is $(3 - 0)^2 = 9$, whereas the expression with leading coefficient
  $2(\varepsilon_0 + \varepsilon_1)$ evaluates to $2(1 + 1) + 2 \cdot 1 \cdot 1 \cdot 1 + 0 = 6 < 9$
  (while the $4(\varepsilon_0 + \varepsilon_1)$ bound evaluates to $10 \ge 9$).
- **Lean counterexample**: `Papers.arxiv_2606_00296.discreteInput_bound_two_counterexample` in
  `Papers/arxiv_2606_00296/Witnesses.lean`.
- **Amended formalization**: `Papers.arxiv_2606_00296.discreteInput_generalization_bound`,
  `Papers.arxiv_2606_00296.discreteInput_uniformGrid_generalization_bound`, and
  `Papers.arxiv_2606_00296.discreteInput_superResolution_limit` in
  `Papers/arxiv_2606_00296/DiscreteInputs.lean` establish the derived $4(\varepsilon_{k_1} + \varepsilon_{k_2})$
  bound.

## Source & Attribution

- **Title**: *Is Zero-Shot Super-Resolution Possible in Operator Learning?*
- **Authors**: Unique Subedi and Ambuj Tewari (Department of Statistics, University of Michigan)
- **Copyright**: Copyright © 2026 Unique Subedi and Ambuj Tewari (retained under the Creative Commons
  Attribution 4.0 International license)
- **Source**: <https://arxiv.org/abs/2606.00296> (`arXiv:2606.00296v1`, submitted 2026-05-29,
  updated 2026-06-02; matches latest non-withdrawn version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2606_00296.lean` and
  `Papers/arxiv_2606_00296/*.lean`) together with `README.md` (including
  `## Formalization Notes`) are an AI-generated mathematical formalization adapted from
  `arXiv:2606.00296v1` (`arxiv_v1.tex`). Mathematical definitions,
  statements, and proofs have been translated and verified in Lean 4, with three statement
  discrepancies and their compiling counterexamples documented in `## Formalization Notes`.
  No endorsement by or affiliation with the original authors is implied.

## Scope & Overview

This formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom or external axioms. Every formal definition,
theorem, proposition, lemma, and corollary in Sections 3–7 and Appendices A–H of `arXiv:2606.00296v1`
is formalized inside `namespace Papers.arxiv_2606_00296` on canonical `Mathlib` and `PaperLib`
carriers (`HolderOnWith`, `Metric.directedHausdorffDist`, `Metric.fillDistance`,
`Metric.separationRadius`, `Metric.meshRatio`, `Real.relu`, `MeasureTheory.rankOneKernelCLM`,
`EuclideanSpace`, and `MeasureTheory.Lp`):

1. **Grid Error Metrics & Discretization Invariance (Sections 3, 3.1, and 7)**:
   - Pointwise grid mean squared error (`Papers.arxiv_2606_00296.pointwiseGridMSE`), expected grid
     error (`Papers.arxiv_2606_00296.gridError`), extended-nonnegative Lebesgue formulation
     (`Papers.arxiv_2606_00296.gridErrorENNReal`), and discrete-input grid error
     (`Papers.arxiv_2606_00296.discreteInputGridError`).
   - Uniform compact-set discretization invariance (`Papers.arxiv_2606_00296.DiscretizationInvariant`,
     Section 3.1), expected discrete-output discretization invariance
     (`Papers.arxiv_2606_00296.HasDiscreteDiscretizationError`,
     `Papers.arxiv_2606_00296.DiscreteDiscretizationInvariant`, Section 7), and the compact-support
     bridge (`Papers.arxiv_2606_00296.discreteDiscretizationInvariant_of_compact_support`).

2. **Impossibility of Zero-Shot Super-Resolution Without Output Regularity (Section 4 & Appendix A)**:
   - Construction of the Rademacher-perturbed rank-one integral operator family
     `Papers.arxiv_2606_00296.rankOneOperatorClass` on $L^2([0, 1))$ via
     `MeasureTheory.rankOneKernelCLM`, with operator norm at most $1$ and exact rank $1$
     (`Papers.arxiv_2606_00296.rankOneIntegralOp_opNorm_le_one`,
     `Papers.arxiv_2606_00296.rankOneIntegralOp_isRankOne`).
   - Exact single-sample recovery on the coarse training grid via
     `Papers.arxiv_2606_00296.singleSampleOperator`
     (`Papers.arxiv_2606_00296.impossibility_part_one`) contrasted with the minimax lower bound
     $\frac{a^2}{4}(1 - \frac{1}{m})$ on refined grids
     (`Papers.arxiv_2606_00296.impossibility_part_two_lintegral`,
     `Papers.arxiv_2606_00296.impossibility_part_two`, and
     `Papers.arxiv_2606_00296.impossibility_of_zeroShot_superResolution`).
   - Explicit counterexamples (`Papers.arxiv_2606_00296.impossibility_abs_counterexample` and
     `Papers.arxiv_2606_00296.impossibility_fixed_G_counterexample`) justifying the repaired
     sign-positivity and quantifier-order hypotheses, together with the intended-domain witness
     `Papers.arxiv_2606_00296.impossibility_nonvacuity_witness`.

3. **Generalization Upper Bounds Under Hölder Output Regularity (Section 5 & Appendices B–E)**:
   - One-sided Hausdorff grid coverage $\beta$ (`Metric.directedHausdorffDist`) and optimal
     nearest-neighbor load-balancing factor $\nu$ (`Papers.arxiv_2606_00296.loadBalancingFactor`,
     Definition 1).
   - General zero-shot generalization bound (`Papers.arxiv_2606_00296.zeroShot_generalization_bound`,
     Theorem 2), exact self-grid identity (`Papers.arxiv_2606_00296.zeroShot_generalization_bound_self`),
     and asymptotic error vanishing as $n \to \infty$ and $\beta \to 0$
     (`Papers.arxiv_2606_00296.tendsto_zeroShot_generalization_bound`).
   - Uniform-grid specialization on $[0, 1)^d$
     (`Papers.arxiv_2606_00296.uniformGrid_generalization_bound`, Corollary 1), refined
     floor-assignment uniform-grid bounds
     (`Papers.arxiv_2606_00296.uniformGrid_generalization_bound_refined`,
     `Papers.arxiv_2606_00296.uniformGrid_generalization_bound_simplified`), and nested non-uniform
     grid packing bounds in terms of fill distance $h_k$ (`Metric.fillDistance`) and separation
     distance $q_\ell$ (`Metric.separationRadius`)
     (`Papers.arxiv_2606_00296.loadBalancingFactor_le_fill_div_sep`,
     `Papers.arxiv_2606_00296.nonuniformGrid_generalization_bound`,
     `Papers.arxiv_2606_00296.nonuniformGrid_generalization_bound_of_meshRatio_le`).

4. **Hölder Regularity of Integral, Neural, and Fourier Neural Operators (Section 6 & Appendices F–G)**:
   - Boundedness and $L^2$ membership of Hölder functions on bounded domains
     (`Papers.arxiv_2606_00296.bounded_of_holderOnWith`,
     `Papers.arxiv_2606_00296.memLp_of_holderOnWith`).
   - Hölder regularity of Green's integral operators
     (`Papers.arxiv_2606_00296.greenOperator_holderOnWith`, Proposition 1) and linear integral
     operators (`Papers.arxiv_2606_00296.linearIntegralOperator_holderOnWith`, Proposition 2).
   - Hölder regularity of single-layer and multilayer ReLU neural operators
     (`Papers.arxiv_2606_00296.neuralOperatorLayer_holderOnWith`, Proposition 3;
     `Papers.arxiv_2606_00296.multilayerNeuralOperator_holderOnWith`), skip-connection neural
     operators (`Papers.arxiv_2606_00296.multilayerSkipNeuralOperator_holderOnWith`), and Fourier
     Neural Operator (FNO) kernels and layers
     (`Papers.arxiv_2606_00296.fnoKernel_lipschitzWith`,
     `Papers.arxiv_2606_00296.fnoKernelReal_holderOnWith`,
     `Papers.arxiv_2606_00296.fnoLayer_holderOnWith`,
     `Papers.arxiv_2606_00296.fnoSkipLayer_holderOnWith`).
   - Concrete non-degenerate 2D FNO intended-domain witness on $[0, 1)^2$ instantiating both
     `Papers.arxiv_2606_00296.NeuralOperatorLayer` and
     `Papers.arxiv_2606_00296.SkipNeuralOperatorLayer`
     (`Papers.arxiv_2606_00296.intendedDomain_fno_superResolution_witness`).

5. **Discrete Input Grids (Section 7 & Appendix H)**:
   - General discrete-input zero-shot generalization bound
     (`Papers.arxiv_2606_00296.discreteInput_generalization_bound`, Theorem 3), uniform-grid
     specialization (`Papers.arxiv_2606_00296.discreteInput_uniformGrid_generalization_bound`),
     asymptotic discretization-invariance limit
     (`Papers.arxiv_2606_00296.discreteInput_superResolution_limit`), and a compiling 1D
     counterexample (`Papers.arxiv_2606_00296.discreteInput_bound_two_counterexample`) for the
     main-text $2(\varepsilon_{k_1} + \varepsilon_{k_2})$ coefficient vs. Appendix H's
     $4(\varepsilon_{k_1} + \varepsilon_{k_2})$.

**Expository & Experimental Material Outside Formal Theorem Scope**:
- Section 6.1 includes expository prose motivation referencing the De Giorgi–Nash–Moser theorem for
  uniformly elliptic divergence-form PDEs and Morrey/Sobolev embeddings
  ($W^{k,p}(\Omega) \hookrightarrow C^{0,\alpha}(\Omega)$), which are cited as background context rather
  than formal propositions of the paper.
- Section 8 presents numerical experiments (synthetic Rademacher rank-one operators and 1D inviscid
  Burgers solutions computed with a Godunov scheme and evaluated with FNOs at resolutions
  $N = 128, 256, 512$, Figures 1–2 and Tables 1–2) illustrating the theoretical results.

## Section-to-Module Mapping

| Paper Section / Result | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 3 (unnumbered displays) | Pointwise & expected grid MSE $\mathcal{E}_\mu$ | `Papers.arxiv_2606_00296.Defs` |
| Section 3.1 (unnumbered display) | Compact-set discretization invariance | `Papers.arxiv_2606_00296.Defs` |
| Section 4, Theorem 1, Appendix A.1–A.2 | Rademacher rank-one family & coarse-grid recovery | `Papers.arxiv_2606_00296.RankOneOperators` |
| Section 4, Theorem 1, Appendix A.3 | Minimax impossibility bound & counterexamples | `Papers.arxiv_2606_00296.LowerBound` |
| Section 5, Definition 1 | Coverage $\beta$ & load-balancing factor $\nu$ | `Papers.arxiv_2606_00296.Defs` |
| Section 5, Theorem 2, Appendix B | General zero-shot generalization upper bound | `Papers.arxiv_2606_00296.UpperBound` |
| Section 5.1, Corollary 1, Appendices C–D | Uniform-grid & floor-refined upper bounds | `Papers.arxiv_2606_00296.GridBounds` |
| Section 5.2, Appendix E (Lemma 1) | Fill/separation distances & non-uniform grid bounds | `Papers.arxiv_2606_00296.NonuniformGridBounds` |
| Section 6.2.2, Proposition 3 | Neural operator, skip-connection & FNO definitions | `Papers.arxiv_2606_00296.NeuralOperators` |
| Section 6.1–6.2, Propositions 1–3, Appendices F–G | Hölder regularity of integral, neural & FNO operators | `Papers.arxiv_2606_00296.Regularity` |
| Section 7, Eq. (1), Theorem 3, Appendix H | Discrete-input generalization bounds | `Papers.arxiv_2606_00296.DiscreteInputs` |
| Section 6.2.2 & Section 7 | Discrete-input counterexample & 2D FNO witness | `Papers.arxiv_2606_00296.Witnesses` |
| Umbrella Re-export | Re-exports all ten formalization modules | `Papers/arxiv_2606_00296.lean` |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2606_00296
```
