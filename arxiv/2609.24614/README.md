# Formalization of `arXiv:2609.24614`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Compactness of Toeplitz Operators on the Bergman
Space** (`arXiv:2609.24614`) by Guangfu Cao, Li He, and Shuqing Zhang.

## Source & Attribution

- **Title**: *Compactness of Toeplitz Operators on the Bergman Space*
- **Author(s)**: Guangfu Cao, Li He, Shuqing Zhang
- **Copyright**: Copyright © 2026 Guangfu Cao, Li He, Shuqing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24614 (`arXiv:2609.24614v3`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Mathematical Scope & Verification Status

All compiled definitions, lemmas, theorems, and counterexamples of `arXiv:2609.24614` are
formalized inside `namespace Papers.arxiv_2609_24614` and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1.1 (`theorem_main_tfae`, `theorem_main_diskBoundaryFilter_tfae`)**: five-way
  equivalence between compactness of $T_\varphi$ on $A^2(\mathbb{D})$ and boundary vanishing of
  Bergman metric disk averages $D(a, r)$ for all $r > 0$, along a strictly decreasing sequence
  $r_j \downarrow 0$, for a prescribed radius $r_0 > 0$, and for some radius $r_* > 0$, together
  with the pseudohyperbolic characterizations (`theorem_main_pseudohyperbolic_iff`,
  `theorem_main_single_pseudohyperbolic_iff`).
- **Theorem 1.2 (`theorem_carleson_iff`, `theorem_carleson_box_implies_disk`)**: compactness of
  $T_\varphi$ on $A^2(\mathbb{D})$ if and only if Carleson box averages $C_h\varphi(\theta)$
  vanish uniformly in $\theta \in \mathbb{R}$ as $h \downarrow 0$, with uniform vanishing
  implying vanishing of pseudohyperbolic disk averages for every $\rho \in (0, 1)$.
- **Zhu's Conjecture and Counterexample (`theorem_zhu_conjecture_C1_iff_C2`,
  `theorem_zhu_conjecture_C1_implies_C3`, `not_zhu_conjecture_pointwise_carleson`,
  `counterexample_pointwise_carleson_not_compact`)**: proves `(C1) ⇔ (C2)` and `(C1) ⇒ (C3)` and
  constructs an explicit $\{0, 1\}$-valued symbol whose Carleson box averages vanish at every
  fixed angle $\theta \in \mathbb{R}$, fail to vanish uniformly at scales $h_{n+1} =
  2^{-(n+1)^2 - 10}$, and generate a non-compact Toeplitz operator.

## Module Map

| Module | Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2609_24614/Defs.lean` | Boundary filters, pseudohyperbolic & Bergman disks, $M_\rho\varphi$, Carleson boxes $S(\theta,h)$ and $C_h\varphi$, Berezin transform $\widetilde{\varphi}$, upper half-plane $\mathbb{H}$ |
| `Papers/arxiv_2609_24614/AutomorphismWeakStar.lean` | Section 2 (Lemmas 2.1–2.3) & Section 3.1 (Theorem 1.1 `(i) ⇒ (ii)`) |
| `Papers/arxiv_2609_24614/OscillationApprox.lean` | Section 3.2 (Lemmas 3.1–3.4 & Theorem 1.1 `(ii) ⇒ (iii) ⇒ (i)`) |
| `Papers/arxiv_2609_24614/HalfPlaneMollifier.lean` | Section 3.2 (Lemma 3.5: two-scale Schwartz regularization & $C^\infty$ regularity) |
| `Papers/arxiv_2609_24614/HalfPlaneMollifierApprox.lean` | Section 3.2 (Lemma 3.5: derivative bounds, bandlimit, local $L^1$ convergence) |
| `Papers/arxiv_2609_24614/WeightedLineL2.lean` | Section 3.2 (Lemma 3.5: weighted space $X = L^2(\mathbb{R}, (1+x^2)^{-4}\,\mathrm{d}x)$) |
| `Papers/arxiv_2609_24614/DarbouxIdentity.lean` | Section 3.2 (Lemma 3.5: Darboux identity & moving-boundary relation) |
| `Papers/arxiv_2609_24614/DarbouxEnergy.lean` | Section 3.2 (Lemma 3.5: $r^3$-weighted energy inequality & Grönwall uniqueness) |
| `Papers/arxiv_2609_24614/HalfPlaneUniqueness.lean` | Section 3.2 (Lemma 3.5: disk-average uniqueness in $L^\infty(\mathbb{H})$ & $L^1(\mathbb{H})$ density) |
| `Papers/arxiv_2609_24614/SingleRadiusBlowup.lean` | Section 3.2 (Lemma 3.6 & Theorem 1.1 `(v) ⇒ (ii)`) |
| `Papers/arxiv_2609_24614/CarlesonNecessity.lean` | Section 4.1 (Necessity in Theorem 1.2) |
| `Papers/arxiv_2609_24614/BoxUniqueness.lean` | Section 4.2 (Lemma 4.1: box-integral uniqueness in $L^\infty(\mathbb{H})$) |
| `Papers/arxiv_2609_24614/CarlesonSufficiency.lean` | Section 4.2 (Lemma 4.2 & Sufficiency in Theorem 1.2) |
| `Papers/arxiv_2609_24614/Counterexample.lean` | Section 5 (Theorem 5.1: angular pointwise vanishing without compactness) |
| `Papers/arxiv_2609_24614/MainTheorems.lean` | Assembly of Theorems 1.1, 1.2, Zhu's conjecture resolution, and counterexample |
| `Papers/arxiv_2609_24614.lean` | Root re-export module |

Shared reusable infrastructure built for this formalization:
- `PaperLib/MeasureTheory/Function/Lp/WeakStarExt.lean`: $L^\infty(\mu)$ weak-$*$ convergence and sequential Banach–Alaoglu compactness.
- `PaperLib/Analysis/Complex/DiskSpace/BergmanToeplitz.lean`: normalized Bergman kernels, Toeplitz operators on $A^2(\mathbb{D})$, radial-vanishing compactness, weak-to-norm continuity, and non-compactness of the identity.
