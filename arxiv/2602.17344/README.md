# Invertibility of the Fourier Diffraction Relation in Raster Scan Diffraction Tomography

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Elbau and Noemi Naujoks, *Invertibility of the Fourier Diffraction Relation in Raster Scan Diffraction Tomography* (`arXiv:2602.17344v2`; published in *Inverse Problems*, DOI `10.1088/1361-6420/aea594`), from the staged LaTeX source `main.tex`.

## Formalization Notes

All references below refer to the compiled LaTeX source in the source archive (`main.tex` and its `\input`ed section files). Every item below is accompanied by a compiling counterexample on Euclidean carriers satisfying all standing assumptions in `Papers/arxiv-2602.17344/ErrataWitnesses.lean`.

### 1. Sphere-radius notation in Problem 2.1 (`problem.tex`, Problem 2.1, line 138)

- **Source statement**: Problem 2.1 writes $\nu, \omega \in \mathbb{S}_{k_0}^{d-1}$, whereas earlier in Section 2 (`problem.tex` lines 8–12 and 63–67) the beam direction $\omega$ and scan normal $\nu$ are defined on the unit sphere $\mathbb{S}^{d-1} = \partial \mathcal{B}_1^d$ so that $H_\nu x = x - 2\langle x, \nu\rangle \nu$ is an orthogonal reflection preserving $\mathbb{S}_{k_0}^{d-1}$.
- **Counterexample**: At $d = 2$, $k_0 = 2$, $\nu = (2, 0) \in \mathbb{S}_2^1$, and $\sigma = (1, \sqrt{3}) \in \mathbb{S}_2^1$, we have $\|H_\nu \sigma\|^2 = 52 \neq 4$, so $H_\nu \sigma \notin S_\omega$ for any $\omega$ (`Papers.arxiv_2602_17344.erratum_problem_sphere_radius` in `ErrataWitnesses.lean`).
- **Formalized statement**: Every downstream theorem uses the unit-norm assumption $\|\nu\| = 1$ ($\nu \in \mathbb{S}^{d-1}$) from lines 12 and 63–67 of `problem.tex`.

### 2. Omitted reciprocity condition in Problem 2.1 and 2D non-uniqueness (`problem.tex:138`, `uniqueness.tex:488,523`)

- **Source statement**: In `problem.tex` (line 126), the coefficient function is defined from a nonvanishing Herglotz density $a$ by $b(\tilde{\chi}\sigma) = a(\sigma)/a(H_\nu \sigma)$, which automatically satisfies the reciprocity relation $b(\sigma)\,b(H_\nu \sigma) = 1$ on $\Sigma_2$. When restating the problem abstractly for $b \colon \Sigma_{2,\chi} \to \mathbb{C} \setminus \{0\}$ (Problem 2.1), the reciprocity identity $b(\sigma)\,b(H_\nu \sigma) = 1$ is omitted. In `uniqueness.tex`, both Proposition 4 (line 488) and Theorem 3(ii) (line 532) rely on Problem 2.1 without explicitly assuming reciprocity; moreover, the proof of Proposition 4 writes only four of the eight coupled equations on the four-cycle (forming $B_{\eta,\sigma}$).
- **Counterexample**: For $d = 2$, $k_0 = 1$, $\omega = (4/5, -3/5)$, $\nu = (7/25, 24/25)$, and the smooth, radially constant, everywhere nonvanishing function $b \equiv 2$, every edge in $\Sigma_2$ induces both $2 g(\eta - \sigma) + g(\eta - H_\nu \sigma) = 0$ and $2 g(\eta - H_\nu \sigma) + g(\eta - \sigma) = 0$, forcing $g = 0$ identically on $\mathcal{Y}_2$. This provides a counterexample to both Proposition 4 (`Papers.arxiv_2602_17344.erratum_circle_system_without_reciprocity`) and Theorem 3(ii) on a positive-measure open ball in $\mathcal{Y}_2 \setminus (\mathcal{Y}_1 \cup \tilde{\mathcal{Y}})$ (`Papers.arxiv_2602_17344.erratum_uq1_ii_without_reciprocity` in `ErrataWitnesses.lean`).
- **Formalized statement**: `Papers.arxiv_2602_17344.exists_isHomSolution_ne_zero_of_isFourEdgeComponent` and `Papers.arxiv_2602_17344.ae_exists_isHomSolution_ne_zero_on_regionYTwo_sdiff` in `TwoDimUniqueness.lean` explicitly assume `IsReciprocalOnSigmaTwo k₀ ω ν b` (`∀ τ ∈ sigmaTwo k₀ ω ν, b τ * b (householderReflect ν τ) = 1`), which holds whenever $b$ arises from a Herglotz density via `bOfHerglotz` (`isReciprocalOnSigmaTwo_bOfHerglotz`).

### 3. Omission of $\mathcal{Y}_1$ in the 2D overview (`problem.tex`, line 171)

- **Source statement**: The Section 2 summary (`problem.tex` line 171) states that in two dimensions there exists for almost every $y \in \mathcal{Y}_2 \setminus \tilde{\mathcal{Y}}$ a homogeneous solution with $g(y) \neq 0$, whereas Theorem 3(ii) (`uniqueness.tex` line 532) excludes $\mathcal{Y}_1 \cup \tilde{\mathcal{Y}}$.
- **Counterexample**: For $d = 2$, $k_0 = 1$, $\omega = (4/5, -3/5)$, and $\nu = (7/25, 24/25)$, the vectors $\sigma_1 = (-5/13, -12/13) \in \Sigma_1 \cap S_{-e_2}$ and $\sigma_2 = (15/17, -8/17) \in \Sigma_2 \cap S_{-e_2}$ yield an open ball around $-\sigma_1 - \sigma_2$ of strictly positive 2D Lebesgue measure inside $(\mathcal{Y}_1 \cap \mathcal{Y}_2) \setminus \tilde{\mathcal{Y}} \subseteq \mathcal{Y}_2 \setminus \tilde{\mathcal{Y}}$ on which every homogeneous solution vanishes identically (`Papers.arxiv_2602_17344.erratum_problem_omits_regionYOne` in `ErrataWitnesses.lean`).
- **Formalized statement**: Formalized on the sharp domain $\mathcal{Y}_2 \setminus (\mathcal{Y}_1 \cup \tilde{\mathcal{Y}})$ in `TwoDimUniqueness.lean`, matching Theorem 3(ii).

### 4. Omitted axis exclusion in Lemma 3.6 (`coupling.tex`, lines 255–261)

- **Source statement**: Lemma 3.6 states that for $d > 2$ and any $y \in \mathcal{B}_{2k_0}^d$ with $F_y \neq \emptyset$, there exists $\tilde{y} \in \mathcal{B}_{2k_0}^d \cap (y + \mathbb{R}\nu)$ such that $F_y \cap F_{\tilde{y}}$ contains a non-empty open line segment on $y + \mathbb{R}\nu$, claiming in the proof (line 263) that the interior $\mathring{L}_y$ is nonempty whenever $y \in \mathcal{B}_{2k_0}^d$.
- **Counterexample**: When $y = c\nu \in \mathbb{R}\nu \setminus \{0\}$ with $0 < |c| < 2k_0$, the sphere conditions $\|\sigma\| = k_0$ and $\|\sigma + y\| = k_0$ force $\langle \sigma, \nu\rangle = -c/2$ for every $\sigma \in \Sigma_2 \cap (S_{e_d} - y)$, so $F_y \subseteq \{0\}$ is at most a singleton (`Papers.arxiv_2602_17344.couplingSet_subset_singleton_zero_of_mem_span_sdiff_zero` in `CouplingSegments.lean`). In particular, at $d = 3$, $k_0 = 1$, $\omega = e_3$, $\nu = e_1$, and $y = \nu$, $F_y = \{0\}$ is nonempty yet $F_y \cap F_{\tilde{y}}$ contains no nonempty open line segment (`Papers.arxiv_2602_17344.erratum_openBy_counterexample` in `ErrataWitnesses.lean`).
- **Formalized statement**: `Papers.arxiv_2602_17344.exists_couplingSet_inter_openSegment` requires $y \in \mathcal{B}_{2k_0}^d \setminus (\mathbb{R}\nu \setminus \{0\})$ (taking $\tilde{y} = 0$ when $y = 0$), and `Papers.arxiv_2602_17344.exists_ne_couplingSet_inter_openSegment` yields $\tilde{y} \neq y$ under $y \in \mathcal{B}_{2k_0}^d \setminus \mathbb{R}\nu$.

### 5. Sign discrepancy in Lemma A.3 and Lemma 5.2 (`appendix.tex:168`, `uniqueness.tex:227`)

- **Source statement**: In `appendix.tex` (Lemma A.3, line 168), the displayed formula for $\partial_\delta \hat{\sigma}$ reads
  $$\partial_\delta \hat{\sigma}(-\eta + \tilde{\eta}, 0, 0) = -\frac{1}{2}\mu(\tilde{\eta})(\tilde{\eta} \times \sigma) - \mu(\tilde{\eta})\langle\tilde{\eta}, \nu\rangle (\nu \times \sigma),$$
  and `uniqueness.tex` (Lemma 5.2, line 227) inherits a minus sign on its second term:
  $$-\frac{1}{2\mu(\tilde{\eta})}\mathrm{D}^2 c(\sigma)(\tilde{\eta} \times \sigma, \tilde{\eta} \times \sigma) - \frac{\langle\tilde{\eta}, \nu\rangle}{\mu(\tilde{\eta})}\mathrm{D}^2 c(\sigma)(\tilde{\eta} \times \sigma, \nu \times \sigma) + \alpha(\tilde{\eta})\mathrm{D}c(\sigma)(\tilde{\eta} \times \sigma) + \beta(\tilde{\eta})\mathrm{D}c(\sigma)(\nu \times \sigma) = 0.$$
  However, lines 189 and 197 of `appendix.tex` give $\partial_\delta \hat{\sigma} = -\frac{1}{2} v_1 - \langle\tilde{\eta}, \nu\rangle v_2$ with $v_2 = -\mu(\tilde{\eta})(\nu \times \sigma)$, so the second term in both formulas carries a $+$ sign.
- **Counterexample**: At $d = 3$, $k_0 = 1$, $\omega = e_3$, $\nu = e_1$, $\sigma = (1/3, 2/3, 2/3)$, $\eta = (1/3, -2/3, 2/3)$, and $b(x) = \exp(x_1 / \|x\|)$ (smooth, radially constant, nonvanishing, and satisfying the vanishing-determinant condition identically), the printed minus-sign formula for $\partial_\delta \hat{\sigma}$ differs strictly from $\partial_\delta \hat{\sigma}(0, 0, 0)$ (`Papers.arxiv_2602_17344.erratum_thSigmaSimple_minus_sign`), and the printed minus-sign left-hand side of the second-order PDE evaluates to a strictly nonzero value (`Papers.arxiv_2602_17344.erratum_thB_minus_sign` in `ErrataWitnesses.lean`).
- **Formalized statement**: `Papers.arxiv_2602_17344.partialDelta_threeDimSigmaHat_eq` (`ThreeDimImplicit.lean`) and `Papers.arxiv_2602_17344.thB` (`ThreeDimUniqueness.lean`) prove the true $+$ identities. Because the remaining sign slip propagates only into the $\tilde{\eta}_2$-divisible coefficients $h_{11}$ and $h_{12}$ in Lemma 5.3, the conclusion $\mathrm{D}b(\sigma)(\nu \times \sigma) = 0$ of Lemma 5.3 remains valid (`Papers.arxiv_2602_17344.thC` in `ThreeDimUniqueness.lean`).

## Source & Attribution

- **Title**: *Invertibility of the Fourier Diffraction Relation in Raster Scan Diffraction Tomography*
- **Author(s)**: Peter Elbau, Noemi Naujoks
- **Copyright**: Copyright © 2026 Peter Elbau, Noemi Naujoks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17344v2 (`arXiv:2602.17344v2`); DOI: https://doi.org/10.1088/1361-6420/aea594; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Covers all formalizable definitions, lemmas, propositions, and theorems in Sections 2–6 and the Appendix of the compiled TeX source (`problem.tex`, `coupling.tex`, `uniqueness.tex`, and `appendix.tex`), inside `namespace Papers.arxiv_2602_17344`.
- **Physical background boundary**: The first-Born Helmholtz PDE derivation and Sommerfeld radiation argument establishing the Fourier diffraction relation (Section 2, cited to prior work) are outside the formal theorem scope; formalization starts directly from the Gaussian beam Herglotz density, the hemisphere partition $S_\omega = \Sigma_1 \sqcup \Sigma_2$, the Fourier coverage sets $\mathcal{Y}_1, \mathcal{Y}_2$, and the inhomogeneous and homogeneous diffraction systems (Problem 2.1).
- **Repairs and non-vacuity**: Five statement discrepancies in the source text (detailed in `## Formalization Notes` with compiling counterexamples in `ErrataWitnesses.lean`) are amended in the formalized theorems, and concrete Gaussian Herglotz beam witnesses (`Witnesses.lean`) establish joint satisfiability of all hypotheses in dimensions $d = 4$, $d = 3$, and $d = 2$.

## Module Mapping

| Source section / file | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 2 (`problem.tex`) | `Defs.lean` | Ambient `Euc d`, `openHalfSpace`, `hemisphere`, `householderReflect`, `sigmaOne`, `sigmaTwo`, `sigmaTwoNbhd`, `regionYOne`, `regionYTwo`, `gaussianHerglotz`, `bOfHerglotz`, `IsInhomSolution`, `IsHomSolution`, `piProj`, `piProj_eq_starProjection_orthogonal`, `complexGrad`, `couplingSet`, `levelCoupling`, `segmentLambda`, `segmentLine`, `couplingGraph`, `badSetS`, `nondegYTwo`, `tildeY`, and uniqueness on $\mathcal{Y}_1$ (Lemma 2.1). |
| Section 3 (`coupling.tex`, general $d$) & Section 4 (`uniqueness.tex:61-70`) | `CouplingSets.lean` | Parameterization of $F_y$ (Lemma 3.1), level-coupling system equivalence, and openness and density of $(\mathcal{Y}_2 \cap \mathcal{B}^d_{2k_0}) \setminus \mathbb{R}\nu$ in $\mathcal{Y}_2$ (Lemma 4.2). |
| Section 3.2 (`coupling.tex`, $d \ge 3$) | `CouplingSegments.lean` | Closed-interval and closed-segment structure of $\Lambda_y$ and $L_y$, relative openness of $F_y$ in $L_y$ (Lemma 3.5), and overlapping shifted coupling sets for $d \ge 3$ (repaired Lemma 3.6). |
| Section 4 (`uniqueness.tex`, $d > 3$) | `HigherDim.lean` | Non-constancy uniqueness on $C_{y,\lambda}$ (Proposition 1), local $(d - 3)$-manifold structure and tangent cone of $C_{y',\lambda'}$ (Lemma 4.1), non-constancy from dense non-collinear $\nabla b$ (Lemma 4.3), and global vanishing on $\mathcal{Y}_1 \cup \mathcal{Y}_2$ (Theorem 1). |
| Section 5 & Appendix (`uniqueness.tex`, `appendix.tex`, $d = 3$) | `ThreeDimImplicit.lean` | 3D Euclidean cross product (`cross3`), local smooth implicit parameterization (Lemma 5.1), fiber constancy (Lemma A.1), dual-basis partial derivatives (Lemma A.2), simplified derivatives at $(-\eta + \tilde{\eta}, 0, 0)$ (corrected Lemma A.3), and orthogonal coordinate expressions (Lemma A.4). |
| Section 5 (`uniqueness.tex`, $d = 3$) | `ThreeDimUniqueness.lean` | Closed $4 \times 4$ matrix system (Corollary 1), local $C^2$ logarithm branch and second-order PDE (corrected Lemma 5.2), algebraic vanishing of $\mathrm{D}b(\sigma)(\nu \times \sigma)$ (Lemma 5.3), pointwise uniqueness (Proposition 2), and global vanishing on $\mathcal{Y}_1 \cup \mathcal{Y}_2$ (Theorem 2). |
| Section 3.1 (`coupling.tex`) & Section 6.1 (`uniqueness.tex`, $d = 2$) | `TwoDimGraph.lean` | Explicit 2D coupling set $F_y$ (Lemma 3.2), non-degenerate quadruple distinctness (Lemma 3.3), 4-case connected-component classification (Lemma 3.4), intersection of translated semicircles (Lemma 6.1), $\mathcal{Y}_1 \cap \mathcal{Y}_2$ characterization (Lemma 6.2), and components meeting $\mathcal{Y}_1$ (Proposition 3). |
| Section 6.2 (`uniqueness.tex`, $d = 2$) | `TwoDimUniqueness.lean` | Four-cycle matrix $B_{\eta,\sigma}$ and 1D kernel, nontrivial solutions on components disjoint from $\mathcal{Y}_1$ (repaired Proposition 4), 2D Lebesgue measure zero of $\mathcal{Y}_2 \setminus \mathcal{Y}_2'$, Borel measurability, $\tilde{\mathcal{Y}} \subseteq \mathcal{Y}_2 \setminus \mathcal{Y}_1$, and the a.e. uniqueness / non-uniqueness dichotomy (repaired Theorem 3). |
| Intended-domain witnesses | `Witnesses.lean` | Joint non-vacuity on Gaussian Herglotz beams (`gaussianHerglotz`, `bOfHerglotz`) in $d = 4$, $d = 3$, and $d = 2$ (including positive Lebesgue measure on both $\tilde{\mathcal{Y}}$ and $\mathcal{Y}_2 \setminus (\mathcal{Y}_1 \cup \tilde{\mathcal{Y}})$). |
| Formalization notes witnesses | `ErrataWitnesses.lean` | Compiling counterexamples on Euclidean carriers satisfying all standing assumptions for each statement discrepancy in `## Formalization Notes`. |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2602_17344'
lake exe module-system 'Papers.arxiv_2602_17344'
```
