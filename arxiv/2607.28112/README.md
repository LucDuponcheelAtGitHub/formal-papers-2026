# Lean 4 Formalization of `arXiv:2607.28112`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Gerhard Schindl, *"On convolved weight matrices and local solvability with controlled loss of regularity"* (`arXiv:2607.28112`).

## Source & Attribution

- **Title**: *On convolved weight matrices and local solvability with controlled loss of regularity*
- **Author(s)**: Gerhard Schindl
- **Copyright**: Copyright © 2026 Gerhard Schindl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28112 (`arXiv:2607.28112v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries compiled in `Convolvedweights.tex` (Sections 2–4) are formalized inside `namespace Papers.arxiv_2607_28112` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

- **Faithful preconditions & definitions**: The Braun–Meise–Taylor condition `HasOmega3` (`BMTWeightFunction.lean`) directly captures eventual positivity and $\log t = o(\omega(t))$ as $t \to +\infty$. Local solvability predicates `IsLocallySolvableRoumieu` and `IsLocallySolvableBeurling` (Definition 4.4, `HyperbolicOperator.lean`) explicitly enforce log-convexity, weight-sequence, non-quasianalyticity, and coefficient-regularity preconditions on $M$, $N$, and $P$ alongside admissible test-function subspaces (`HyperbolicAdmissible.lean`), and the anti-vacuity witnesses `not_isLocallySolvableRoumieu_gevrey_one` and `not_isLocallySolvableBeurling_gevrey_one` confirm non-quasianalyticity cannot be bypassed.
- **Main solvability theorems**: `thm12igeneral_roumieu`, `thm12igeneral_beurling`, `thm12igeneral1_i`, `thm12igeneral1_ii`, `thm12igeneral3_ii`, `thm12igeneral2`, and `gevrey_local_solvability` (`1 < s' < s`) incorporate the full standing log-convexity and non-quasianalyticity hypotheses matching Definition 4.4 and Theorems 4.5, 4.7, 4.8, and 4.9, dropping only genuinely unused auxiliary conditions ($(\omega_1)$ on $\sigma$ in Theorem 4.8, normalization on $M, N, N^1, L$ and log-convexity on $N, N^1$ in Theorem 4.5).
- **Joint non-vacuity witnesses**: `hyperbolic_joint_witness` and `thm12igeneral3_joint_witness` instantiate the main theorems on $\partial_t + t^4 D_x^2 - D_x$ over $\mathbb{R}^2$.

## Module Map

Exported from [Papers/arxiv_2607_28112.lean](Papers/arxiv_2607_28112/):

- `Papers/arxiv_2607_28112/SequenceBasics.lean` — Anisotropic and 1D positive/weight sequences (Definition 2.1), growth relations ($\preceq$, $\approx$, $\vartriangleleft$), mixed moderate growth, and derivation closedness (Section 2.1–2.2).
- `Papers/arxiv_2607_28112/LogConvexAndMatrices.lean` — Anisotropic and 1D log-convexity, Carleman's inequality, Gevrey sequences $\mathbf{G}^s$, and weight matrices (Section 2.2–2.3).
- `Papers/arxiv_2607_28112/BMTWeightFunction.lean` — Braun–Meise–Taylor conditions $(\omega_0)$–$(\omega_{\mathrm{nq}})$, $\mathcal{W}_0$, Gevrey weights, and Legendre–Fenchel–Young conjugates $\varphi_\omega^*$ (Section 2.5).
- `Papers/arxiv_2607_28112/WeightComparison.lean` — 1D and anisotropic weight function growth relations, $(\omega_1)$/$(\omega_6)$ comparison bridges, and addition semigroup closure on $\mathcal{W}_0$ (Section 2.5 & 3.2).
- `Papers/arxiv_2607_28112/AssociatedWeight.lean` — Associated weight functions $\omega_{\mathbf{M}}$, counting function $\Sigma_{\mathbf{M}}$, integral representation, Komatsu Lemma 4.1, and forward growth characterization Lemma 2.2(i) (Section 2.4).
- `Papers/arxiv_2607_28112/LogConvexMinorant.lean` — Log-convex minorant inversion via Hahn–Banach separation, converse Lemma 2.2(ii), and $\omega_{\mathbf{G}^s} \sim \mathrm{id}^{1/s}$ (Section 2.4).
- `Papers/arxiv_2607_28112/ConvolvedSequence.lean` — Convolved sequences $\mathbf{M} \star \mathbf{N}$, Komatsu Lemma 3.5 quotient rearrangement, Remark 3.1, Lemma 3.2, Corollary 3.3, Proposition 3.4, Lemma 3.5, and convolved matrices $\mathcal{M} \star \mathcal{N}$, $\mathcal{M} \star \mathbf{N}$ (Section 3.1–3.2).
- `Papers/arxiv_2607_28112/UltradiffDefs.lean` — Ultradifferentiable seminorm systems and locally convex function spaces $\mathcal{E}_{[\mathcal{M}]}$, $\mathcal{E}_{[\omega]}$, and $\mathcal{E}_{[\Omega]}$ (Section 2.5 & 3.2).
- `Papers/arxiv_2607_28112/UltradiffSpaces.lean` — BMT and weight-matrix space identifications, including `[compositionpaper]` Thm. 5.14 / Prop. 4.6(1) / Cor. 5.17(2) and `[genLegendreconjBMT]` Lemma 5.8 (Section 2.5 & 3.2).
- `Papers/arxiv_2607_28112/UltraTestSpaces.lean` — Compactly supported ultradifferentiable test spaces $\mathcal{D}_{[\mathcal{M}]}(U)$ and ultradistributions $\mathcal{D}'_{[\mathcal{M}]}(U)$ via `TestFunction` (Section 3.2 & 4.2).
- `Papers/arxiv_2607_28112/BMTWeightMatrix.lean` — Lemma 2.3 and BMT associated weight matrix properties `(i)`–`(vi)` plus recovery $\mathbf{W}^{(1)} = \mathbf{M}$ (Section 2.5).
- `Papers/arxiv_2607_28112/MixedOregular.lean` — Mixed $O$-regularity and moderate-growth equivalences (`[equalitymixedOregular]` Thm. 3.2, Prop. 4.1, Thm. 5.4) (Section 3.2).
- `Papers/arxiv_2607_28112/ConvolvedMatrix.lean` — Theorem 3.6, Corollary 3.7, Corollary 3.8, and Remark 3.9 (Section 3.2).
- `Papers/arxiv_2607_28112/CounterexampleMatrix.lean` — Explicit non-constant, non-quasianalytic standard log-convex weight matrix construction below $\mathbf{G}^s$ (Proposition 4.10(a)–(e)) (Section 4.3).
- `Papers/arxiv_2607_28112/PDOGrowthRelations.lean` — PDO convolution growth relations, parameter reductions, Lemma 4.1, and Lemma 4.2 (Section 4.1).
- `Papers/arxiv_2607_28112/KomatsuPaleyWiener.lean` — Komatsu Lemma 3.4 derivation-closedness associated-weight bounds and Lemma 4.3 Paley–Wiener estimates (Section 4.2–4.3).
- `Papers/arxiv_2607_28112/HyperbolicOperator.lean` — Linear ultradifferentiable PDOs, formal adjoints, `[M, N]`-local solvability (Definition 4.4) with `gevreySeq 1` refutations, `hyperbolicPDO`, and Oliaro–Popivanov Lemma 2.1 phase estimate (Section 4.3).
- `Papers/arxiv_2607_28112/HyperbolicAdmissible.lean` — Roumieu and Beurling test-space domain admissibility (`hyperbolicPDO_roumieu_admissible`, `hyperbolicPDO_beurling_admissible`) for `hyperbolicPDO` via shifted normalized weight sequences (Section 4.3).
- `Papers/arxiv_2607_28112/HyperbolicFourierSlice.lean` — Partial Fourier–Laplace slice transform $\widehat{f}(\xi, t)$, derivatives in $t$, and Komatsu exponential decay bounds (Section 4.3).
- `Papers/arxiv_2607_28112/HyperbolicODE.lean` — Integrating-factor ODE solution $\widehat{u}(\xi, t)$, time derivatives, exponential decay, and polynomial decay (Section 4.3).
- `Papers/arxiv_2607_28112/HyperbolicSolvability.lean` — Partial inverse Fourier representation `solU`, PDE identity, and Theorem 4.5 (Roumieu and Beurling) with global spatial slice bounds (Section 4.3).
- `Papers/arxiv_2607_28112/HyperbolicApplications.lean` — Corollary 4.6 (Gevrey local solvability for $1 < s' < s$), Theorem 4.7, Theorem 4.8, Theorem 4.9, combined solvability for Proposition 4.10, and joint non-vacuity witnesses (Section 4.3).

## Formalization Notes

None.
