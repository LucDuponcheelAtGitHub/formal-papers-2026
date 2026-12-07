# Afterimage Slow Regions in First-Order Methods for Linear Conic Programming (`arXiv:2609.09449v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shucheng Kang and Heng Yang**, *"Afterimage Slow Regions in First-Order Methods for Linear Conic Programming"*, `arXiv:2609.09449v1` (`arXiv:2609.09449v1`, 2026), inside `namespace Papers.arxiv_2609_09449`.

## Source & Attribution

- **Title**: *Afterimage Slow Regions in First-Order Methods for Linear Conic Programming*
- **Author(s)**: Shucheng Kang, Heng Yang
- **Copyright**: Copyright © 2026 Shucheng Kang, Heng Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09449 (`arXiv:2609.09449v1`, formalized version `arXiv:2609.09449v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, standing assumption, proposition, theorem, lemma, Table 1 verification, exact-ALM counterexample, and LP/SOCP/SDP gallery example across the main text (§1–§3) and appendices (Appendices A.1–A.3) of `arXiv:2609.09449v1` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses. Illustrative numerical orbit plots in Figures 1–5 and 7–9 are computational experiments rather than deductive claims; every analytical residual field formula, fixed-point collapse, dislocation, vanishing modulus, and plateau scaling cited in the text and figure captions is formalized and proved.

All conic-LP instances, operator families, and concrete gallery examples are stated directly on canonical Hilbert-space and proper-cone carriers:

- Finite-dimensional real inner product spaces with `TauCeti`'s Hilbert–Schmidt operator norm (`ContinuousLinearMap.hilbertSchmidtNorm`) on the conic-LP parameter space `ConicLPParam X Y`.
- Proper cones, inner dual cones, Moreau orthogonal cone decompositions, nonnegative orthants, Lorentz second-order cones, symmetric Frobenius matrix spaces, positive semidefinite cones, and polyhedral nonnegativity image closedness from `PaperLib.Optimization.Conic.{ProperCone,Duality,SecondOrderCone,SemidefiniteCone,FinitelyGenerated}`.
- Dynamic self-adjoint positive-definite operator metrics and Halpern/monotone-operator iterations from `PaperLib.Optimization.MonotoneOperator.Perturbation`.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2609_09449` and are re-exported by `Papers/arxiv_2609_09449.lean`:

| Paper section / item | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| §1 (`(P)`, `(D)`), §2.1 (`\KKT`, `\calD_\KKT`, Assumption 2.1, eqs. (4)–(7)), §2.2 (eq. (8), Definition 2.3) | `Papers/arxiv_2609_09449/Setup.lean` | Hilbert–Schmidt parameter space `ConicLPParam`, KKT set/domain and strong-duality equivalence, `StandingAssumptions`, `HasUniformResidualLip`, `HasConstantResidualDiff`, center/petal parameter families, `vanishingModulus`, `IsSlowRegionFamily`, and local error-bound blowup |
| Appendix A.2 variational & monotone-operator foundations | `Papers/arxiv_2609_09449/DriftAndSetLimits.lean` | Dynamic-metric averagedness and cocoercivity, Pazy convexity of $\overline{\mathrm{ran}(T - \mathrm{Id})}$, Baillon–Bruck–Reich strong displacement convergence and ray invariance, Painlevé–Kuratowski set convergence, Rockafellar–Wets uniform bounded-set distance convergence, and `IsProperFace` |
| §2.2 (Propositions 2.4–2.6) & Appendix A.2 (Lemma A.3, countable counterexample) | `Papers/arxiv_2609_09449/SlowRegionCalculus.lean` | Closedness and convexity of $\mathrm{Fix}(T_\theta)$, multi-step persistence `persistenceSteps` away from $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})$, finite unions with exact maximum modulus, failure for countable unions ($\varepsilon^{1/i}$), and relative neighborhood thickening `thickenedRegion` |
| §2.2 (Proposition 2.7, parameter tags, Definition 2.8, Theorems 2.9–2.11) & Appendix A.2 | `Papers/arxiv_2609_09449/AfterimageTheory.lean` | `forwardDrift`, monotone dynamic-metric residual norms, escaping approximate-drift sequences in finite dimensions, four-regime `paramTag` in `DriftSign × DriftAttainment`, `shiftedFixedSet`, solvability characterization `(0, \mathrm{fin}) \iff \theta \in \mathcal{D}_{\mathrm{KKT}}$, `IsAfterimageSlowRegionFamily`, and the face-selection, Hölder-sensitivity, and escape-to-horizon theorems |
| §2.1 (Table 1: Moore–Penrose & projections) & Appendix A.1 (`eq:app:fom:admm-proj-lip`) | `Papers/arxiv_2609_09449/MoorePenrose.lean` | Uniform row-coercivity `IsRowCoercive`, Gram inverse `gramInv`, Moore–Penrose pseudo-inverse `moorePenrose`, orthogonal projections `rangeAdjProj` ($P_{\mathcal{A}}$) and `kerOpProj` ($P_{\mathcal{A}}^\perp$), and operator-Lipschitz perturbation estimates |
| §2.1 (Table 1: ADMM & sGS-ADMM $z$-map) & Appendix A.1 (`eq:app:fom:admm`, `eq:app:fom:sgs`) | `Papers/arxiv_2609_09449/ADMMUpdates.lean` | Three-step ADMM and four-step sGS-ADMM primal–dual updates, auxiliary state reduction `admmAuxState`, identical `admmMap` $z$-evolution, and distinct primal–dual iterate recovery witness |
| §2.1 (Table 1, Theorem 2.2(i)) & Appendix A.1 (ADMM averagedness, linear growth, Lemmas A.1–A.2) | `Papers/arxiv_2609_09449/ADMM.lean` | Dynamic metric `admmMetricOp`, Douglas–Rachford $1$-cocoercivity and $\frac{1}{2}\max\{1,\tau\}$-averagedness for $\tau \in (0, 2)$, KKT bijection $(x, y, s) \mapsto x - \sigma s$, `standingAssumptions_admm`, ray linear-growth necessity, fixed-$\mathcal{A}$ state-constant residual differences, and projected KKT-residual norm equivalence |
| §2.1 (Table 1, Theorem 2.2(ii)) & Appendix A.1 (PDHG, Lemmas A.1–A.2) | `Papers/arxiv_2609_09449/PDHG.lean` | Chambolle–Pock map `pdhgMap` on `PDHGState X Y`, coupled block metric `pdhgMetricOp`, spectral bounds under $\gamma_U < 1$, firm nonexpansiveness, `standingAssumptions_pdhg`, orthant linear-growth necessity when $\mathcal{A} \ne \mathcal{A}'$, partial superposition, and half-updated KKT-residual bridge |
| §2.1 & Appendix A.1 ("Why exact ALM is not covered") | `Papers/arxiv_2609_09449/ExactALM.lean` | Exact Augmented Lagrangian dual-proximal operator `almMap` and uniformly full-row-rank solvable LP family on $\mathbb{R}^2_+$ whose discontinuous dual feasible collapse refutes Assumption 2.1(iv) (`not_exists_param_lipschitz_almMap`) |
| §1 (`LP_\varepsilon`, Fig. 1), §3 (Example 3.1) & Appendix A.3.1 (ADMM/sGS-ADMM) | `Papers/arxiv_2609_09449/MotivatingLPADMM.lean` | Motivating 2D LP under ADMM/sGS-ADMM: dual segment collapse, fixed- and trimmed-margin ASR families ($\alpha \in [0, 1)$ vs $\alpha \ge 1$), slow singleton characterization $\mathcal{L} \setminus \{F\}$, fast contracting ray, and $\Theta(\varepsilon^{-1})$ plain, Halpern, and reflected-Halpern plateaus |
| §3 (Example 3.1, Fig. 2) & Appendix A.3.1 (PDHG) | `Papers/arxiv_2609_09449/MotivatingLPPDHG.lean` | Motivating 2D LP under PDHG on $\mathbb{R}^2 \times \mathbb{R}$: neighborhood standing assumptions, segment collapse to $((\varepsilon, 0), 1)$, fixed- and trimmed-margin ASR families, endpoint ratio $\eta_y$, slow singleton classification, and $\Theta(\varepsilon^{-1})$ plain/Halpern/reflected-Halpern plateaus |
| §3 (Example 3.2, Fig. 3) & Appendix A.3.2 | `Papers/arxiv_2609_09449/SDPSqrtHolder.lean` | $2 \times 2$ SDP square-root Hölder sensitivity ($\gamma = 1/2$) under ADMM: Frobenius coordinate calculus `symm2`, center ray vs singleton petal $Z_\varepsilon$, exact endpoint projection, $\sqrt{3}\varepsilon + O(\varepsilon^2)$ dislocation, state-free defect, and $\rho_\varepsilon / \varepsilon \to 1/\sqrt{3}$ |
| §3 (Example 3.3, Fig. 4) & Appendix A.3.3 | `Papers/arxiv_2609_09449/SDPTwoExponents.lean` | Reversed $2 \times 2$ SDP with one center and two petals: trimmed ray $\mathcal{S}_\varepsilon^1$ with $\rho_\varepsilon^1 = \Theta(\varepsilon^{2-\alpha})$ ($\alpha \in [0, 1)$) and $\Theta(\varepsilon)$ saturation ($\alpha \ge 1$), moving-petal segment $\mathcal{S}_\varepsilon^2$ with $\rho_\varepsilon^2 / \varepsilon^2 \to 1/(3\eta)$, and finite-union slow region |
| §3 (Example 3.4, Fig. 5) & Appendix A.3.4 | `Papers/arxiv_2609_09449/EscapeLP.lean` | Strongly infeasible LP limit with attained drift $(+, \mathrm{fin})$ under PDHG, polyhedral closedness of $\mathrm{ran}(\delta_\theta)$ and impossibility of $\mathrm{inf}$ tags on general LPs, escaping center fixed point $D_\varepsilon = \sqrt{2}/\varepsilon$, constant-residual ray slice $\mathcal{S}_\varepsilon^1$ ($\Theta(\varepsilon)$), and exact cancellation $\rho_\varepsilon^2 = \eta_y \varepsilon$ on $\mathcal{S}_\varepsilon^2$ |
| §3 & Appendix A.3.5 (Example A.4, Fig. 7) | `Papers/arxiv_2609_09449/SOCPFaceDrop.lean` | Three-dimensional Lorentz cone $\mathcal{Q}^3$ face drop under PDHG: exact collapse from two-dimensional wedge to extreme ray for every $\varepsilon > 0$, inactive cone projection on margin sets, dynamic residual $\sqrt{2\eta_x}\,\varepsilon$, and positive-dimensional box slow region |
| §3 & Appendix A.3.6 (Example A.5, Fig. 8) | `Papers/arxiv_2609_09449/SOCPNonattainment.lean` | $\mathcal{Q}^3$ zero-gap unattained limit $(0, \mathrm{inf})$ under ADMM, polyhedral impossibility of $\mathrm{inf}$ tags for ADMM on general LPs, non-closedness of $\mathcal{D}_{\mathrm{KKT}}$, boundary curve $\mathcal{C}$ with $\Theta(t^{-2})$ residual, and horizon seed $t_\varepsilon = \lambda \varepsilon^{-1/2}$ ($\forall \lambda > 0$) achieving signed cancellation $\rho_\varepsilon = \Theta(\varepsilon^{3/2})$ |
| §3 & Appendix A.3.7 (Example A.6: limit image, drift & center ray) | `Papers/arxiv_2609_09449/SDPAdriftGeometry.lean` | $2 \times 2$ SDP operator family $\mathcal{A}_\varepsilon$ under ADMM: non-closed cone image $\mathcal{A}_0(\mathbb{S}^2_+)$, boundary curve $Y_t$, strict unit residual lower bound, unattained drift $v_{\bar{\theta}} = -E_{22}$ with $(+, \mathrm{inf})$ tag, and center optimal ray with escaping tip $Y_{r_\varepsilon}$ and horizon $D_\varepsilon = r_\varepsilon + r_\varepsilon^{-1}$ |
| §3 & Appendix A.3.7 (Example A.6, Fig. 9: diverging arc & cancellation) | `Papers/arxiv_2609_09449/SDPAdrift.lean` | Diverging positive-dimensional boundary arc $\mathcal{S}_\varepsilon = \{Y_t : c_0 \varepsilon^{-1/2} \le t \le c_1 \varepsilon^{-1/2}\}$ under ADMM: petal drift defect $\mu_\varepsilon = \varepsilon^{1/2}/c_0$, uniform residual rise, exact $(r_\varepsilon - t)$ cancellation, $\rho_\varepsilon = \varepsilon(1 + \mu_\varepsilon + O(\varepsilon))$, $\Theta(\varepsilon^{-1})$ persistence steps, and `escapeRegion` containment |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_09449'
lake exe axioms --module 'Papers.arxiv_2609_09449'
```
