# Interval-Valued Optimization Problems for Strongly LU-E-Invex and Strongly LU-E-Preinvex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tauheed, Akhlad Iqbal, and Amir Suhail, *Interval-Valued Optimization Problems for Strongly LU-$\mathcal{E}$-Invex and Strongly LU-$\mathcal{E}$-Preinvex Functions* ([arXiv:2602.23704v1](https://arxiv.org/abs/2602.23704v1), submitted 2026-02-27; source at `main.tex`).

## Source & Attribution

- **Title**: *Interval-Valued Optimization Problems for Strongly LU-E-Invex and Strongly LU-E-Preinvex Functions*
- **Author(s)**: Tauheed, Akhlad Iqbal, Amir Suhail
- **Copyright**: Copyright © 2026 Tauheed, Akhlad Iqbal, Amir Suhail (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23704v1 (`arXiv:2602.23704v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

Every formalizable mathematical definition, lemma, theorem, example, and figure-backed witness in the compiled paper `main.tex` is verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized megatheorems. All paper declarations live inside `namespace Papers.arxiv_2602_23704` and are built on canonical `Mathlib` carriers (`NonemptyInterval ℝ`, `EuclideanSpace ℝ (Fin n)`, `Convex`, `ConvexOn`, `gradient`) and paper-independent shared modules (`PaperLib.Analysis.Convex.Preinvex` and `PaperLib.Analysis.IntervalCalculus.SignedProduct`).

Several theorems and illustrative examples in `arXiv:2602.23704v1` fail as literally stated (or become vacuous on open domains) without additional hypotheses; for every such item, the formalization provides both an explicit Lean counterexample refuting the unguarded literal claim and a sharp repaired theorem or witness proved under standard Lean axioms. See [Formalization Notes](#formalization-notes) for the full item-by-item log.

## Module Map

- **`Papers/arxiv_2602_23704.lean`** (`Papers.arxiv_2602_23704`): root export module re-exporting all six submodules below.
- **[`InvexSets.lean`](Papers/arxiv_2602_23704/InvexSets.lean)**: strongly $\mathcal{E}$-convex and strongly $\mathcal{E}$-invex sets and scalar functions (Definitions 2.7–2.11), exact reductions to `Convex`, `ConvexOn`, `StrictConvexOn`, `IsInvex`, and `IsPreinvexOn`, image inclusion (Lemma 2.1), arbitrary intersection closure (Lemma 2.2), and concrete real-line witnesses.
- **[`Preinvexity.lean`](Papers/arxiv_2602_23704/Preinvexity.lean)**: `IsSLUEPreinvexOn`, `IsStrictSLUEPreinvexOn`, `IsLUEPreinvexOn`, `IsSSLUEPreinvexOn`, `IsSemiLUEPreinvexOn`, `IsPSLUEPreinvexOn`, `IsPLUEPreinvexOn` (Definitions 3.1–3.3), scalar reductions, Example 3.1, Example 3.2 (counterexample and repaired separating witness), endpoint characterization (Theorem 3.1), $\lambda = 0$ specialization (Theorem 3.2), and nonnegative linear combination closure (Lemma 3.1 and Theorem 3.3).
- **[`EpigraphSublevel.lean`](Papers/arxiv_2602_23704/EpigraphSublevel.lean)**: pseudo strong LU-$\mathcal{E}$-preinvexity (Theorem 3.4 counterexample and strict-endpoint repair), Example 3.3, pointwise LU-supremum closure (Theorem 3.5), $G$-strongly $\mathcal{E}$-invex sets and epigraphs (`IsGSEInvexSet`, `luEpigraph`, Theorem 3.6 converse, forward counterexample, and LU-monotone equivalence), positive-scalar LU-monotonicity (Example 3.4), composition closure (Theorem 3.7 counterexample and LU-subadditive repair), and sublevel-set invexity (Theorem 3.8).
- **[`Invexity.lean`](Papers/arxiv_2602_23704/Invexity.lean)**: `IsWeaklySEInvexOn`, `IsWeaklyEInvexOn`, `IsSLUEInvexOn`, `IsLUEInvexOn` (Definitions 3.6–3.7), `gH`-gradient inner product collapse (Lemma 3.2 2D counterexample plus 1D and uniform-order repairs), weakly-to-`SLUℰI` implication (Theorem 3.9 2D counterexample plus 1D and uniform-order repairs), and Examples 3.5–3.6 (counterexamples and repaired witnesses).
- **[`ConditionA.lean`](Papers/arxiv_2602_23704/ConditionA.lean)**: Iqbal–Hussain's Condition A (`IsConditionABifun`), degeneracy forcing $S \subseteq \{0\}$ (`subsingleton_of_isConditionABifun`, `not_exists_open_nonempty_isConditionABifun`), literal bridge theorem (Theorem 3.10, `theorem3_10_of_conditionA`), Mohan–Neogy Condition C repair (`IsConditionCBifun`, `example_conditionC_nonvacuous`), and general directional cancellation repair (`IsGeneralCancellationBifun`, `example_cancellation_nonvacuous`).
- **[`Optimization.lean`](Papers/arxiv_2602_23704/Optimization.lean)**: SLU$\mathcal{E}$P problem `(P)` (`sluepFeasibleSet`, Remark 4.1), global optimal set invexity (Theorem 4.1, `sluepOptimalSet_eq_level_of_min`, `example_sluepOptimalSet_nonvacuous`), local-to-strict-global minimizer (Theorem 4.2 counterexample and `Set.SurjOn` repair), `(IVOP)` non-dominated solutions (Definition 4.1), arbitrary-dimension KKT sufficiency (`isNonDominatedSolution_of_kkt` for arbitrary `Fin m` constraints and `theorem4_3_kkt_sq` for `m = n`, where shared KKT multipliers force $\nabla \tilde{h}^L(\mathcal{E}(\zeta^*)) = \nabla \tilde{h}^U(\mathcal{E}(\zeta^*))$ and bypass Lemma 3.2's multi-dimensional obstruction), and Example 4.1 (`EX_5.1.jpg`, counterexample, repaired KKT verification, and direct dominance proof).

Supporting paper-independent interval-calculus foundations (`IsLUSup`, `IsLUInf`, `IsLUMonotone`, `IsPosHomogeneous`, `IsWeaklyDifferentiableAt`, `ghInner`, `ghGradEuclidean`, uniform-order endpoint collapse, and 2D sharpness counterexample) are housed in `PaperLib.Analysis.IntervalCalculus.SignedProduct` (`PaperLib/Analysis/IntervalCalculus/SignedProduct.lean`).

## Source Correspondence

| Paper item (`main.tex`) | Lean declarations (`Papers.arxiv_2602_23704.*`) | Status |
| :--- | :--- | :--- |
| Preliminaries: interval ops, $gH$-diff, LU order, extrema, weak/$gH$-deriv, $gH$-product (`L110–401`) | Upstream `PaperLib.Analysis.IntervalCalculus.{Basic,Dominance,Subdifferential,SignedProduct}` | Formalized |
| Defs 2.7–2.11, reductions (`L321–368`) | `IsStronglyEConvexSet`, `IsEConvexSet`, `IsStronglyEConvexOn`, `IsStrictStronglyEConvexOn`, `IsEConvexOn`, `IsEInvexSet`, `IsEPreinvexOn`, `IsStronglyEInvexSet`, reduction `_iff`s | Formalized |
| Lemma 2.1, Lemma 2.2 (`L370–378`) | `IsStronglyEInvexSet.{mapsTo,image_subset}`, `isStronglyEInvexSet_{iInter,sInter}`, `.inter` | Formalized |
| Defs 3.1–3.2, reductions (`L413–434`) | `IsSLUEPreinvexOn`, `IsStrictSLUEPreinvexOn`, `IsLUEPreinvexOn`, `IsSSLUEPreinvexOn`, `IsSemiLUEPreinvexOn`, `isSLUEPreinvexOn_pure_iff_isStronglyEPreinvexOn`, etc. | Formalized |
| Example 3.1 + `Tauh5.jpg` (`L437–526`) | `example3_1_isSLUEPreinvexOn_not_isSSLUEPreinvexOn` | Formalized |
| Example 3.2 + `Tauh4.jpg` (`L530–591`) | `example3_2_not_isSSLUEPreinvexOn_and_not_isSLUEPreinvexOn`, `example3_2_repaired_isSSLUEPreinvexOn_not_isSLUEPreinvexOn` | Erratum + repair |
| Thm 3.1, Thm 3.2 ($\lambda=0$), Lemma 3.1, Thm 3.3 (`L593–711`) | `isSLUEPreinvexOn_iff_endpoints`, `IsSLUEPreinvexOn.domLe_eval_add`, `domLe_nonneg_linear_comb`, `isSLUEPreinvexOn_{finset,fin}_sum` | Formalized |
| Def 3.3, Thm 3.4 (`L715–765`) | `IsPSLUEPreinvexOn`, `IsPLUEPreinvexOn`, `theorem3_4_counterexample`, `isPSLUEPreinvexOn_of_isSLUEPreinvexOn_strictEndpoints` | Erratum + repair |
| Example 3.3 + `Tauh3jpg.jpg` (`L768–848`) | `example3_3_isSLUEPreinvexOn_and_isPSLUEPreinvexOn` | Formalized |
| Thm 3.5 (Pointwise sup) (`L850–867`) | `isSLUEPreinvexOn_of_isLUSup` | Formalized |
| Def 3.4, `epi`, Thm 3.6 (`L870–931`) | `IsGSEInvexSet`, `luEpigraph`, `isStronglyEInvexSet_iff_prod_isGSEInvexSet`, `theorem3_6_{converse,forward_counterexample}`, `isSLUEPreinvexOn_iff_isGSEInvexSet_luEpigraph` | Erratum + repair |
| Def 3.5, Ex 3.4, Thm 3.7 (Comp), Thm 3.8 (`L933–993`) | `NonemptyInterval.IsLUMonotone`, `ex3_4_smul_isLUMonotone`, `comp_isLUMonotone_isPosHomogeneous_counterexample`, `IsSLUEPreinvexOn.comp_isLUMonotone_isPosHomogeneous`, `isStronglyEInvexSet_sublevel` | Erratum + repair |
| Lemma 3.2, Defs 3.6–3.7, Thm 3.9 (`L1134–1343`) | `lemma3_2_{counterexample,uniform_order,fin_one}`, `IsWeaklySEInvexOn`, `IsSLUEInvexOn`, `theorem3_9_counterexample`, `IsWeaklySEInvexOn.isSLUEInvexOn_{of_uniform_order,fin_one}` | Erratum + repair |
| Examples 3.5–3.6 + `Tauh6.jpg` (`L1346–1380`) | `ex3_5Obj`, `example3_5_*`, `example3_6_abs_not_isSLUEInvexOn`, `example3_6_repaired_isSLUEInvexOn_not_isWeaklySEInvexOn` | Erratum + repair |
| Condition A & Thm 3.10 (`L1386–1498`) | `IsConditionABifun`, `subsingleton_of_isConditionABifun`, `not_exists_open_nonempty_isConditionABifun`, `theorem3_10_of_conditionA`, `IsConditionCBifun`, `IsGeneralCancellationBifun`, `example_*_nonvacuous` | Vacuity + repair |
| Problem `(P)`, Remark 4.1, Thm 4.1 (`L1503–1624`) | `sluepFeasibleSet`, `remark_sluepFeasibleSet_isStronglyEInvexSet`, `IsSLUEPGlobalMin`, `sluepOptimalSet`, `isStronglyEInvexSet_sluepOptimalSet`, `example_sluepOptimalSet_nonvacuous` | Formalized |
| Thm 4.2 (`L1626–1732`) | `IsSLUEPLocalMin`, `IsSLUEPStrictGlobalMin`, `theorem4_2_counterexample`, `isSLUEPStrictGlobalMin_of_isSLUEPLocalMin`, `example_theorem4_2_repaired_nonvacuous` | Erratum + repair |
| `(IVOP)`, Def 4.1, Thm 4.3 (`L1736–1869`) | `ivopFeasibleSet`, `IsNonDominatedSolution`, `isNonDominatedSolution_of_kkt`, `theorem4_3_kkt_sq` | Formalized |
| Example 4.1 + `EX_5.1.jpg` (`L1872–1929`) | `ex4_1Constraints`, `ex4_1_feasibleSet_eq`, `example4_1_{psi_neg_one_fails_hypotheses,repaired_kkt_nonDominated,direct_nonDominated}` | Erratum + repair |

## Formalization Notes

Notes on statement discrepancies observed while formalizing Tauheed, Akhlad Iqbal, and Amir Suhail, *Interval-Valued Optimization Problems for Strongly LU-$\mathcal{E}$-Invex and Strongly LU-$\mathcal{E}$-Preinvex Functions* (`arXiv:2602.23704v1`, submitted 2026-02-27; compiled source `main.tex`). All counterexamples, refutations, and sharp repaired theorems below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2602_23704`.

### 1. Example 3.2 (`main.tex:530–591`)

The example defines $\tilde{h} : \mathbb{R} \to \mathcal{I}(\mathbb{R})$ by $\tilde{h}(\zeta) = [\zeta, \zeta + 1]$, $\mathcal{E}(\zeta) = -\zeta$, and $\Psi(\zeta, \delta) = \zeta - \delta$, and claims $\tilde{h}$ is `SSLUℰP` on $\mathbb{R}$ (though not `SLUℰP`). At $\zeta = \delta = -1$, $\alpha = 0$, $\lambda = 0$, the LHS evaluates to $\tilde{h}(-\mathcal{E}(-1)) = \tilde{h}(1) = [1, 2]$ while the RHS is $\tilde{h}(-1) = [-1, 0]$, so `SSLUℰP` fails on $\mathbb{R}$ as well (the inequality in `main.tex:555` holds only when $\lambda\zeta + (1-\lambda)\delta \le 0$, yet `(-∞, 0]` is not invariant under $\mathcal{E}(\zeta) = -\zeta$).

- **Refutation**: `example3_2_not_isSSLUEPreinvexOn_and_not_isSLUEPreinvexOn` (`Preinvexity.lean`) proves `¬ IsSSLUEPreinvexOn E Ψ Set.univ h ∧ ¬ IsSLUEPreinvexOn E Ψ Set.univ h`.
- **Repair**: `example3_2_repaired_isSSLUEPreinvexOn_not_isSLUEPreinvexOn` (`Preinvexity.lean`) exhibits a valid separating witness on all of $\mathbb{R}$ using $h(z) = [z^2, z^2 + 1]$, $\mathcal{E}(z) = -z/3$, and $\Psi(u, v) = u - v$.

### 2. Theorem 3.4 (`main.tex:733–765`)

Theorem 3.4 asserts that every `SLUℰP` function is `PSLUℰP`, using $\mathfrak{\Phi}(\mathcal{E}(\zeta), \mathcal{E}(\delta)) = [\tilde{h}^U(\mathcal{E}(\delta)) - \tilde{h}^U(\mathcal{E}(\zeta)), \tilde{h}^L(\mathcal{E}(\delta)) - \tilde{h}^L(\mathcal{E}(\zeta))]$. Under the partial strict LU order $\tilde{h}(\mathcal{E}(\zeta)) \prec \tilde{h}(\mathcal{E}(\delta))$, one endpoint may agree while the other is strictly smaller (e.g., $\tilde{h}^L(\mathcal{E}(\zeta)) = \tilde{h}^L(\mathcal{E}(\delta))$), so $\mathfrak{\Phi}(\mathcal{E}(\zeta), \mathcal{E}(\delta))$ is not strictly LU-positive (its endpoints may also fail $\underline{a} \le \overline{a}$); moreover, for any strictly LU-positive $\mathfrak{\Phi} = [\mathfrak{\Phi}^L, \mathfrak{\Phi}^U] \succ 0$ we have $\mathfrak{\Phi}^U > 0$, so multiplying by $\lambda(\lambda - 1) < 0$ reverses the endpoints and forces a strictly negative lower-endpoint perturbation $\lambda(\lambda - 1)\mathfrak{\Phi}^U < 0$.

- **Refutation**: `theorem3_4_counterexample` (`EpigraphSublevel.lean`) exhibits $h(x) = [0, \max(0, x + 1)]$ on $(-\infty, 0]$ with $\mathcal{E} = \mathrm{id}$ and $\Psi(u, v) = u - v$, which is `SLUℰP` yet fails `IsPSLUEPreinvexOn` at $\zeta = -1$, $\delta = 0$, $\alpha = 0$, $\lambda = 1/2$.
- **Repair**: `isPSLUEPreinvexOn_of_isSLUEPreinvexOn_strictEndpoints` (`EpigraphSublevel.lean`) restores the implication whenever $\tilde{h}(\mathcal{E}(\zeta)) \prec \tilde{h}(\mathcal{E}(\delta))$ entails strict inequality in both endpoints ($\tilde{h}^L(\mathcal{E}(\zeta)) < \tilde{h}^L(\mathcal{E}(\delta))$ and $\tilde{h}^U(\mathcal{E}(\zeta)) < \tilde{h}^U(\mathcal{E}(\delta))$).

### 3. Theorem 3.6 (`main.tex:894–931`)

The forward direction of Theorem 3.6 claims that if $\mathcal{E}_0 : \mathcal{I}(\mathbb{R}) \to \mathcal{I}(\mathbb{R})$ is onto and satisfies $\mathcal{E}_0(\tilde{h}(\zeta) + t) = \tilde{h}(\mathcal{E}(\zeta)) + t$ for all $t \ge 0$, then `SLUℰP` implies $\mathrm{epi}(\tilde{h})$ is `GSEI`. The proof applies $\tilde{h}(\mathcal{E}(\zeta)) \preceq \mathcal{E}_0(\mathcal{I}_1)$ whenever $\tilde{h}(\zeta) \preceq \mathcal{I}_1$, which holds for point shifts $\mathcal{I}_1 = \tilde{h}(\zeta) + [t, t]$ ($t \ge 0$) but fails for general non-degenerate intervals $\mathcal{I}_1 \succeq \tilde{h}(\zeta)$ unless $\mathcal{E}_0$ is LU-monotone. (In addition, the converse step `main.tex:927` uses $\mathcal{E}_0(\tilde{h}(\zeta)) = \tilde{h}(\mathcal{E}(\zeta))$.)

- **Converse & Refutation**: `theorem3_6_converse` (`EpigraphSublevel.lean`) proves the converse under $\mathcal{E}_0(\tilde{h}(\zeta)) = \tilde{h}(\mathcal{E}(\zeta))$; `theorem3_6_forward_counterexample` (`EpigraphSublevel.lean`) constructs a surjective involution $\mathcal{E}_0$ satisfying $\mathcal{E}_0(\tilde{h}(\zeta) + t) = \tilde{h}(\mathcal{E}(\zeta)) + t$ for all $t \ge 0$ while $\mathrm{epi}(0)$ fails to be `GSEI`.
- **Repair**: `isSLUEPreinvexOn_iff_isGSEInvexSet_luEpigraph` (`EpigraphSublevel.lean`) establishes the exact equivalence under `NonemptyInterval.IsLUMonotone E₀` and `∀ ζ ∈ S, E₀ (h ζ) = h (E ζ)`.

### 4. Theorem 3.7 (Composition Theorem, `main.tex:944–947`)

Theorem 3.7 asserts that if $\tilde{h}$ is `SLUℰP` and $\varphi : \mathcal{I}(\mathbb{R}) \to \mathcal{I}(\mathbb{R})$ is LU non-decreasing and positively homogeneous, then $\varphi \circ \tilde{h}$ is `SLUℰP` (with compiled proof *"The result follows directly from the definitions."* at `main.tex:947`). Positive homogeneity and LU-monotonicity alone do not imply LU-subadditivity ($\varphi(\mathcal{U} + \mathcal{V}) \preceq \varphi(\mathcal{U}) + \varphi(\mathcal{V})$), which is required to bound $\varphi(\lambda \tilde{h}(\mathcal{E}(\zeta)) + (1 - \lambda)\tilde{h}(\mathcal{E}(\delta)))$ above by $\lambda \varphi(\tilde{h}(\mathcal{E}(\zeta))) + (1 - \lambda)\varphi(\tilde{h}(\mathcal{E}(\delta)))$.

- **Refutation**: `comp_isLUMonotone_isPosHomogeneous_counterexample` (`EpigraphSublevel.lean`) constructs $\tilde{h}(x) = [x+1, x+1]$ on $(-\infty, 0]$ and $\varphi([a, b]) = [\min(a, 0), \min(b, 0)]$, which is LU-monotone and positively homogeneous while $\varphi \circ \tilde{h}$ is not `SLUℰP`.
- **Repair**: `IsSLUEPreinvexOn.comp_isLUMonotone_isPosHomogeneous` (`EpigraphSublevel.lean`) proves composition closure with the added LU-subadditivity hypothesis `∀ u v, (φ (u + v)).domLe (φ u + φ v)`.

### 5. Lemma 3.2 and Theorem 3.9 (`main.tex:1134–1185`, `main.tex:1215–1343`)

Lemma 3.2 asserts in $\mathbb{R}^n$ that $\langle \nu, \nabla \tilde{h}(\zeta) \rangle_{gH}$ collapses to $[\min(\nu \cdot \nabla \tilde{h}^L, \nu \cdot \nabla \tilde{h}^U), \max(\nu \cdot \nabla \tilde{h}^L, \nu \cdot \nabla \tilde{h}^U)]$, and Theorem 3.9 derives `weakly SℰI ⇒ SLUℰI` from this identity. In dimension $n \ge 2$, the coordinate partial derivatives can be ordered in opposite directions across coordinates ($\partial_1 \tilde{h}^L < \partial_1 \tilde{h}^U$ while $\partial_2 \tilde{h}^L > \partial_2 \tilde{h}^U$), widening each interval partial derivative $[\min(\partial_i \tilde{h}^L, \partial_i \tilde{h}^U), \max(\partial_i \tilde{h}^L, \partial_i \tilde{h}^U)]$ strictly beyond the global dot products.

- **Refutations**: `lemma3_2_counterexample` (`Invexity.lean`, forwarding `NonemptyInterval.exists_ghInner_ghGradEuclidean_ne_endpoints` in `SignedProduct.lean`) shows $\langle (1, 1), \nabla_{gH} h(0, 0)\rangle_{gH} = [2, 4] \neq [3, 3]$ in $\mathbb{R}^2$; `theorem3_9_counterexample` (`Invexity.lean`) gives a 2D weakly `SℰI` function that fails `SLUℰI`.
- **Repairs**: Both Lemma 3.2 and Theorem 3.9 hold unconditionally in dimension $n = 1$ (`lemma3_2_fin_one`, `IsWeaklySEInvexOn.isSLUEInvexOn_fin_one`) and in any dimension $n$ when $\nabla \tilde{h}^L$ and $\nabla \tilde{h}^U$ are uniformly ordered coordinatewise at every $\mathcal{E}(\delta)$ (`lemma3_2_uniform_order`, `IsWeaklySEInvexOn.isSLUEInvexOn_of_uniform_order`).

### 6. Examples 3.5 and 4.1 (`main.tex:1346–1355` and `main.tex:1872–1929`)

On $\mathcal{S} = [\ln 2, \infty)$ with $\mathcal{E}(\zeta) = e^\zeta$ and objective $\tilde{h}(\zeta) = [4\zeta - 8\ln\zeta, 8\zeta - 16\ln\zeta]$, the paper sets $\Psi(\zeta, \delta) = -1$. At $\zeta = \ln 2$, $\delta = \ln 4$, $\alpha = 0$ (so $\mathcal{E}(\zeta) = 2$, $\mathcal{E}(\delta) = 4$), the gradient inner product is $(-1)(4 - 8/4) = -2$ whereas $\tilde{h}^L(2) - \tilde{h}^L(4) = 8\ln 2 - 8 \approx -2.455 < -2$, so both weakly `SℰI` and `SLUℰI` fail; similarly, $g_1(\zeta) = \zeta - 4$ fails strong $\mathcal{E}$-invexity at the same points.

- **Refutations**: `example3_5_psi_neg_one_counterexample` (`Invexity.lean`) and `example4_1_psi_neg_one_fails_hypotheses` (`Optimization.lean`).
- **Repairs**: Replacing $\Psi(\zeta, \delta) = -1$ by $\Psi(u, v) = \min(0, u - v)$ preserves strong $\mathcal{E}$-invexity of $[\ln 2, \infty)$ and satisfies `IsWeaklySEInvexOn`, `IsSLUEInvexOn`, and all KKT hypotheses of Theorem 4.3 at $\zeta^* = \ln 2$ with $v = 0$ (`example3_5_repaired_isWeaklySEInvexOn`, `example3_5_repaired_isSLUEInvexOn`, `example4_1_repaired_kkt_nonDominated`), matching the numerical optimum depicted in Figure `EX_5.1.jpg` (`example4_1_direct_nonDominated`).

### 7. Example 3.6 (`main.tex:1358–1380`)

The example proposes $\tilde{h}(\zeta) = [-|\zeta|, |\zeta|]$ with $\mathcal{E}(\zeta) = -1$ and piecewise $\Psi$ as an `SLUℰI` function that is not weakly `SℰI`. At $\zeta = \delta = 0$, $\alpha = 0$, $\mathcal{E}(0) = -1$, where $\tilde{h}$ is weakly differentiable with $\tilde{h}^{L\prime}(-1) = 1$, $\tilde{h}^{U\prime}(-1) = -1$ and $\Psi(-1, -1) = -2$, one has $\langle -2, [-1, 1]\rangle_{gH} = [-2, 2] \not\preceq [0, 0] = \tilde{h}(-1) \ominus_{gH} \tilde{h}(-1)$ (and $\tilde{h}$ is not weakly differentiable at $0$).

- **Refutation**: `example3_6_abs_not_isSLUEInvexOn` (`Invexity.lean`) proves `¬ IsSLUEInvexOn E Ψ Set.univ h ∧ ¬ IsWeaklySEInvexOn E Ψ Set.univ h`.
- **Repair**: `example3_6_repaired_isSLUEInvexOn_not_isWeaklySEInvexOn` (`Invexity.lean`) provides a smooth polynomial witness on $\mathbb{R}$ satisfying `IsSLUEInvexOn` while failing `IsWeaklySEInvexOn`.

### 8. Condition A and Theorem 3.10 (Weak-to-SLU$\mathcal{E}$P Bridge, `main.tex:1386–1498`)

Iqbal–Hussain's Condition A includes an additive $\alpha \bar{\delta}$ term on the right-hand sides of both $\Psi$-identities (`main.tex:1395, 1400`). Evaluating at $\lambda = 0$, $\alpha = 0$ yields $\Psi(u, u) = 0$ on $\mathcal{S}$, and then evaluating at $\lambda = 0$, $\zeta = \delta$, $\alpha \in \{1/2, 1\}$ forces $\bar{\delta} = 0$ and $(1 - 1/2)\delta = 0$, so every element of $\mathcal{S}$ must vanish ($\mathcal{S} \subseteq \{0\}$). Hence Condition A cannot hold on any nonempty open subset of $\mathbb{R}^n$ for $n > 0$, even though Theorem 3.10 (`main.tex:1412`) assumes $\mathcal{S}$ is open.

- **Refutation & literal statement**: `subsingleton_of_isConditionABifun` and `not_exists_open_nonempty_isConditionABifun` (`ConditionA.lean`) establish the degeneracy and non-existence on nonempty open domains ($n > 0$); `theorem3_10_of_conditionA` formalizes the literal statement of Theorem 3.10.
- **Repairs**: `IsConditionCBifun`, `isLUEPreinvexOn_of_weaklyEInvexOn_conditionC`, and `example_conditionC_nonvacuous` formalize the non-vacuous $\alpha = 0$ specialization (Mohan–Neogy Condition C) on all of $\mathbb{R}^n$; `IsGeneralCancellationBifun`, `isSLUEPreinvexOn_of_weaklySEInvexOn_cancellation`, and `example_cancellation_nonvacuous` provide a general-$\alpha$ cancellation repair by omitting the $\alpha \bar{\delta}$ shift.

### 9. Theorem 4.2 (`main.tex:1626–1732`)

The proof (`main.tex:1648–1651`) appeals to Lemma 2.1 to produce preimages $\zeta, w \in X$ with $\zeta^* = \mathcal{E}(\zeta)$ and $w^* = \mathcal{E}(w)$. However, Lemma 2.1 gives only $\mathcal{E}(X) \subseteq X$, not surjectivity $X \subseteq \mathcal{E}(X)$. Without surjectivity of $\mathcal{E}$ onto $X$, a strictly `SLUℰP` objective can attain a non-global local minimum at a point outside $\mathcal{E}(X)$.

- **Refutation**: `theorem4_2_counterexample` (`Optimization.lean`) exhibits a strictly `SLUℰP` function on $\mathbb{R}$ with $\mathcal{E} \equiv 0$, trivial constraints ($X = \mathbb{R}$), and a local minimizer at $1$ strictly dominated by $3$.
- **Repair**: `isSLUEPStrictGlobalMin_of_isSLUEPLocalMin` (`Optimization.lean`) proves the full strict global minimizer conclusion under the missing surjectivity hypothesis `Set.SurjOn E (sluepFeasibleSet g) (sluepFeasibleSet g)`, with joint non-vacuity verified in arbitrary dimension $n$ by `example_theorem4_2_repaired_nonvacuous`.
