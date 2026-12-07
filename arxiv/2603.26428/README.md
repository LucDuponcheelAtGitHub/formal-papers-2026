# Classical and Continuous Gromov–Hausdorff Distances (`arXiv:2603.26428v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **K. V. Semenov and A. A. Tuzhilin**, *Classical and continuous Gromov–Hausdorff distances*, `arXiv:2603.26428v1` (`arXiv:2603.26428`).

## Formalization Notes

The notes below record three minor statement and proof discrepancies encountered while formalizing K. V. Semenov and A. A. Tuzhilin, *Classical and continuous Gromov–Hausdorff distances*, `arXiv:2603.26428v1` (`SemenovTuzhilinEng.tex`), together with the corresponding counterexamples and amended statements in `namespace Papers.arxiv_2603_26428`.

### 1. Domain vs. Codomain Restriction in Proposition 1.13

- **Source location**: `SemenovTuzhilinEng.tex`, Section 1, Proposition 1.13 (lines 288–294) in `arXiv:2603.26428v1`.
- **Observation**: The statement writes "$Z \subset Y$ be a nonempty subset" for a set-valued map $f : X \rightrightarrows Y$ and concludes that the restriction $f|_Z$ preserves upper semicontinuity, lower semicontinuity, and continuity. Both the proof immediately following ("for $f|_Z$, semicontinuity requires the property to hold for all $x' \in U^x \cap Z$") and the downstream applications in Section 3 (`\bar{R}|_Y` on line 555 and `R|_A` on line 588) restrict the *domain* to a subset $Z \subseteq X$. Intersecting values with a codomain subset $Z \subseteq Y$ need not preserve either upper or lower semicontinuity, even on the compact interval $X = Y = [0, 1]$ when $f$ is continuous and $f(x) \cap Z$ is nonempty for every $x \in X$.
- **Lean counterexamples** (`Papers/arxiv_2603_26428/Preliminaries.lean`):
  - `exists_continuousSetValued_codomain_inter_not_upperHemicontinuous`: on $X = Y = [0, 1]$ with $Z = [0, 1)$ and $f(x) = \{0, x\}$, $f$ is continuous and $f(x) \cap Z \neq \emptyset$ for all $x \in [0, 1]$, yet $x \mapsto f(x) \cap Z$ (both into $Y$ and into the subspace $Z$) fails upper hemicontinuity at $x = 1$.
  - `exists_continuousSetValued_codomain_inter_not_lowerHemicontinuous`: on $X = Y = [0, 1]$ with $Z = \{0, 1\}$ and $f(x) = \{x, 1\}$, $f$ is continuous and $f(x) \cap Z \neq \emptyset$ for all $x \in [0, 1]$, yet $x \mapsto f(x) \cap Z$ (both into $Y$ and into the subspace $Z$) fails lower hemicontinuity at $x = 0$.
- **Lean domain-restriction theorems** (`Papers/arxiv_2603_26428/Preliminaries.lean`): `UpperHemicontinuous.restrict_domain`, `LowerHemicontinuous.restrict_domain`, and `IsContinuousSetValued.restrict_domain`.

### 2. Scale Compatibility for Items (4)–(5) in Remark 2.4

- **Source location**: `SemenovTuzhilinEng.tex`, Section 2, Remark 2.4 (lines 424–438) in `arXiv:2603.26428v1`.
- **Observation**: Remark 2.4 considers an arbitrary nonempty family $\mathcal{R}_g(X, Y) \subseteq \mathcal{R}(X, Y)$ containing the identity map $\mathrm{id}_X \in \mathcal{R}_g(X, X)$ and closed under composition and relational inversion, and states (lines 437–438) that the resulting distance $d_{\mathrm{GH}}^g$ satisfies Theorem 2.1 and Proposition 2.3 except possibly item (6). Under these three axioms alone, Theorem 2.1 and items (1), (2), (3), and (7) of Proposition 2.3 hold unconditionally. However, items (4) ($2 d_{\mathrm{GH}}^g(\lambda X, \mu X) = |\lambda - \mu|\,\mathrm{diam}\,X$) and (5) ($d_{\mathrm{GH}}^g(\lambda X, \lambda Y) = \lambda\,d_{\mathrm{GH}}^g(X, Y)$) additionally rely on the underlying identity bijection $X \to \lambda X$ ($\lambda > 0$) belonging to $\mathcal{R}_g(X, \lambda X)$; the three categorical axioms on $\mathcal{R}_g$ do not relate correspondences across distinct rescaled metrics, even when $\mathcal{R}_g$ contains all graphs of isometric equivalences.
- **Lean counterexamples** (`Papers/arxiv_2603_26428/GeneralProperties.lean`):
  - `leTwoCorrespondenceFamily` defines a correspondence family satisfying all axioms of Remark 2.4 (and containing all isometry graphs `isometryEquiv_mem_leTwoCorrespondenceFamily`) by taking all correspondences when $\mathrm{diam}\,A \le 2$ and $\mathrm{diam}\,B \le 2$, and isometry graphs together with $A \times B$ otherwise.
  - `two_mul_gGHEDist_leTwo_scaledMetric_ne`: on the finite bounded metric space $X = \{0, 2\} \subseteq \mathbb{R}$ with $\lambda = 1, \mu = 2$, $2 d_{\mathrm{GH}}^g(1 X, 2 X) = 4 \neq 2 = |1 - 2|\,\mathrm{diam}\,X$.
  - `gGHEDist_leTwo_scaledMetric_ne`: on the finite bounded metric spaces $X = \{0, 2\} \subseteq \mathbb{R}$ and $Y = \{0, 1, 2\} \subseteq \mathbb{R}$ with $\lambda = 2$, $d_{\mathrm{GH}}^g(2 X, 2 Y) = 2$ whereas $2\,d_{\mathrm{GH}}^g(X, Y) \le 1$.
- **Lean unconditional & amended theorems** (`Papers/arxiv_2603_26428/GeneralProperties.lean`): Theorem 2.1 and items (1), (2), (3), and (7) are proved unconditionally for any `CorrespondenceFamily` (`gGHEDist_self`, `gGHEDist_comm`, `gGHEDist_triangle`, `two_mul_gGHEDist_punit_left`, `two_mul_gGHEDist_le_max_ediam`, `edist_ediam_le_two_mul_gGHEDist`, `tendsto_ghEDist_of_tendsto_gGHEDist`), and items (4) and (5) are proved under `IsScaleCompatible` (`two_mul_gGHEDist_scaledMetric`, `gGHEDist_scaledMetric_pos`, `gGHEDist_scaledMetric_of_bounded`), which holds for all four concrete variants via `isScaleCompatible_genCorrespondenceFamily`.

### 3. Intermediate Inclusion $\overline{\mathcal{R}}(Y, X) \subseteq \mathcal{R}_{\mathrm{us}}(Y, X)$ in the Proof of Theorem 3.10

- **Source location**: `SemenovTuzhilinEng.tex`, Section 3.2, proof of Theorem 3.10 (line 564) in `arXiv:2603.26428v1`.
- **Observation**: Theorem 3.10 states that if $Y \subseteq X$ is a nonempty subset of a compact metric space $X$, then $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$. In the proof (lines 546–564), extending an arbitrary closed correspondence $R' \in \overline{\mathcal{R}}(Y, X)$ to $\overline{Y} \times X$ and restricting the domain back to $Y$ establishes upper semicontinuity of the forward set-valued map $R' : Y \rightrightarrows X$ (`upperHemicontinuous_relMap_of_isClosed_codomain_compact`). Line 564 then concludes $\overline{\mathcal{R}}(Y, X) \subseteq \mathcal{R}_{\mathrm{us}}(Y, X)$, whereas membership in $\mathcal{R}_{\mathrm{us}}(Y, X)$ (line 298) also requires upper semicontinuity of $(R')^{-1} : X \rightrightarrows Y$, which can fail when $Y$ is not closed in $X$.
- **Lean counterexample to the intermediate inclusion** (`Papers/arxiv_2603_26428/Coincidence.lean`): `exists_closedCorrespondence_subtype_not_mem_usCorrespondences` shows that for $X = [0, 1]$, the dense subset $Y = (0, 1] \subseteq X$, and $R' = \{(y, y) : y \in (0, 1]\} \cup \{(1, 0)\}$, one has $R' \in \overline{\mathcal{R}}(Y, X)$ and `UpperHemicontinuous (relMap R')`, while $(R')^{-1} : X \rightrightarrows Y$ fails upper hemicontinuity at $0 \in X$, so $\overline{\mathcal{R}}(Y, X) \not\subseteq \mathcal{R}_{\mathrm{us}}(Y, X)$.
- **Unconditional proof of Theorem 3.10** (`Papers/arxiv_2603_26428/Coincidence.lean`): The theorem statement itself holds unconditionally without extra hypotheses (`usGHEDist_subtype_eq_ghEDist`), proved by constructing finite closed-ball block correspondences in $\mathcal{R}_{\mathrm{us}}(Y, \overline{Y})$ of arbitrarily small distortion (`usGHEDist_closure_subtype_eq_zero`) and combining with Corollary 3.8 (`usGHEDist_eq_ghEDist_of_compactSpace`) on $(X, \overline{Y})$ and the triangle inequality.

## Source & Attribution

- **Title**: *Classical and continuous Gromov-Hausdorff distances*
- **Author(s)**: K. V. Semenov, A. A. Tuzhilin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.26428 (`arXiv:2603.26428`, version `arXiv:2603.26428v1`); arXiv math.MG (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, remarks, and examples across Sections 1–3 of `SemenovTuzhilinEng.tex` (`arXiv:2603.26428v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external pillar assumptions. All declarations reside under `namespace Papers.arxiv_2603_26428`.

- **Extended Gromov–Hausdorff variants**: The classical distance `ghEDist` (defined via isometric embeddings into ambient metric spaces, proved universe-invariant and equal to half the infimum of relational distortion over correspondences) and its topological refinements `usGHEDist` ($\mathcal{R}_{\mathrm{us}}$), `lsGHEDist` ($\mathcal{R}_{\mathrm{ls}}$), and `rcGHEDist` ($\mathcal{R}_{\mathrm{rc}}$), unified via `genGHEDist` in $\mathbb{R}_{\ge 0}^\infty$.
- **Metric cone and categorical generalization**: Descent of all four variants to `GromovHausdorff.GHSpace`, the rescaled space `ScaledMetric` ($\lambda X$ for $\lambda > 0$ and $\Delta_1$ at $\lambda = 0$), diameter bounds, geodesic optimality and `eVariationOn` arc-length of the curve $t \mapsto t X$, and abstract correspondence categories (`CorrespondenceFamily` and `CorrespondenceCategory`) inducing $d_{\mathrm{GH}}^g$.
- **Semicontinuous coincidence theorems & benchmarks**:
  - Unconditional lower semicontinuous coincidence $d_{\mathrm{GH}}(X, Y) = d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y)$ for all nonempty metric spaces (`ghEDist_eq_lsGHEDist`).
  - Upper semicontinuous coincidence $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$ for compact metric spaces (`usGHEDist_eq_ghEDist_of_compactSpace`), arbitrary nonempty subsets $Y \subseteq X$ of compact metric spaces (`usGHEDist_subtype_eq_ghEDist`), dense subsets (`usGHEDist_eq_zero_of_dense`), totally bounded metric spaces (`usGHEDist_eq_ghEDist_of_totallyBounded`), and boundedly compact (`ProperSpace`) metric spaces (`usGHEDist_eq_ghEDist_of_properSpace_of_lt_top` and `usGHEDist_eq_ghEDist_of_properSpace`).
  - Non-compact proper benchmark $(\mathbb{R}, \mathbb{Z})$ (`usGHEDist_real_intSubspace_eq_ghEDist`) and compact separation benchmark $[0, 2]$ versus $\{0, 1, 2\}$ showing $d_{\mathrm{GH}} = d_{\mathrm{GH}}^{\mathrm{us}} = d_{\mathrm{GH}}^{\mathrm{ls}} \le \tfrac{1}{2} < 1 = d_{\mathrm{GH}}^{\mathrm{rc}}$ (`ghEDist_Icc_zero_two_threePoint_lt_rcGHEDist`).

## Module Overview

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (`Basic definitions and preliminary results`) & Section 2 (Theorem 2.1, Corollary 2.2) | `Papers/arxiv_2603_26428/Preliminaries.lean` | Hausdorff distance neighborhood characterizations, `ghEDist` and correspondence realization, closure and $\varepsilon$-thickening distortion identities, upper/lower hemicontinuous and continuous set-valued maps, `usGHEDist`/`lsGHEDist`/`rcGHEDist`/`genGHEDist`, generalized pseudometric axioms, and isometry invariance |
| Section 2 (`General properties of modified GH-distances`) | `Papers/arxiv_2603_26428/GeneralProperties.lean` | Per-variant pseudometric specializations, `GHSpace` descent, `ScaledMetric` ($0 X \simeq_i \Delta_1$), Proposition 2.3 items (1)–(7) including `eVariationOn` arc-length, `CorrespondenceFamily`/`CorrespondenceCategory`/`gGHEDist`, finite-set rescaling counterexample, and `IsScaleCompatible` |
| Section 3 (`Coincidence of the semicontinuous GH-distance with the classical one`) | `Papers/arxiv_2603_26428/Coincidence.lean` | `fullPreimage` and `smallPreimage`, lower semicontinuous coincidence on all nonempty metric spaces, upper semicontinuous coincidence on compact, subset-of-compact, dense, totally bounded, and proper metric spaces, $(0, 1] \subseteq [0, 1]$ closed-correspondence counterexample, and $(\mathbb{R}, \mathbb{Z})$ / $[0, 2]$ vs $\{0, 1, 2\}$ benchmarks |
| Umbrella | `Papers/arxiv_2603_26428.lean` | Public re-export of all paper modules |

See `## Formalization Notes` for formalization notes on three minor statement and proof discrepancies in `arXiv:2603.26428v1`.
