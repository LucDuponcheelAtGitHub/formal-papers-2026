# Unbounded Reinhardt Domains with Finite-Dimensional Bergman Spaces in $\mathbb{C}^n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all theorems, lemmas, formulas, and remarks of Chika Hayashida and Joe Kamimoto, *"Unbounded Reinhardt domains with finite-dimensional Bergman spaces in $\mathbb{C}^n$"* (`arXiv:2602.13732`).

## Formalization Notes

All numbered theorems, lemmas, displayed formulas, and proofs in `arXiv:2602.13732` (`hsc251010.tex`) are mathematically sound as stated and are formalized without modification. Below we record one minor terminological discrepancy in the introductory prose of Section 1.

### 1. Section 1 (`hsc251010.tex`, line 184; `arXiv:2602.13732`): Polydisc-completeness vs. balanced Reinhardt property of $D(a)$

- **Compiled source text**: In Section 1 (`hsc251010.tex`, lines 183–194), the paper introduces its main family of domains with the phrase:
  > *"Let $a > 0$ and consider the unbounded complete Reinhardt domain $D(a) \subset \mathbb{C}^n$ ($n \geq 2$) given by (1.1)..."*
- **Standard mathematical convention & discrepancy**: Under the standard definition in several complex variables (`Complex.IsCompleteReinhardt`), a Reinhardt domain $\Omega \subset \mathbb{C}^n$ is *complete* (polydisc-complete) if whenever $z = (z_1, \dots, z_n) \in \Omega$ and $|w_j| \le |z_j|$ for all $1 \le j \le n$, one also has $w = (w_1, \dots, w_n) \in \Omega$. For every $n \ge 2$ and $a > 0$, the domain
  $$D(a) = \left\{ z \in \mathbb{C}^n : \left||z_k|^2 - |z_n|^2\right| < \frac{1}{(|z_n|^2 + 1)^a} \text{ for } k = 1, \dots, n - 1 \right\}$$
  contains the diagonal point $z = (1, 1, \dots, 1)$ (where $|z_k|^2 - |z_n|^2 = 0$), whereas $w = (0, 1, \dots, 1)$ satisfies $|w_j| \le |z_j|$ for every coordinate $j$ yet has
  $$\left||w_1|^2 - |w_n|^2\right| = 1 \ge \frac{1}{2^a} = \frac{1}{(|w_n|^2 + 1)^a}$$
  for every $a > 0$, so $w \notin D(a)$. Thus $D(a)$ is not polydisc-complete. Instead, $D(a)$ is a **balanced** (`Balanced ℂ`, i.e. $c \cdot z \in D(a)$ whenever $z \in D(a)$ and $|c| \le 1$) **Reinhardt domain containing the origin $0$**.
- **Lean counterexample & sharp verified statements** (`Papers/arxiv_2602_13732/Domain.lean`):
  - Counterexample for all $n \ge 2$ and $a > 0$ on the paper's domain $D(a)$:
    `Papers.arxiv_2602_13732.not_isCompleteReinhardt_preimage_reinhardtDomain` proves `¬ Complex.IsCompleteReinhardt (WithLp.toLp 2 ⁻¹' reinhardtDomain n a)`.
  - Verified positive properties of $D(a)$:
    `Papers.arxiv_2602_13732.zero_mem_reinhardtDomain`, `Papers.arxiv_2602_13732.isConnected_reinhardtDomain`, `Papers.arxiv_2602_13732.balanced_reinhardtDomain`, and `Papers.arxiv_2602_13732.isReinhardt_preimage_reinhardtDomain`.
- **Impact on paper results**: None. Nowhere in Sections 2–4 is polydisc-completeness invoked; the monomial expansion and origin reproducing arguments on connected open Reinhardt domains require only Reinhardt invariance together with $0 \in \Omega$ (`Papers/arxiv_2602_13732/ReinhardtBergman.lean`), and Lemma 4.2 in Section 4 (`hsc251010.tex`, lines 749–755) already states the sharp hypothesis *"a Reinhardt domain containing the origin"*.

## Source & Attribution

- **Title**: *Unbounded Reinhardt domains with finite-dimensional Bergman spaces in $\mathbb{C}^n$*
- **Author(s)**: Chika Hayashida, Joe Kamimoto
- **Copyright**: Copyright © 2026 Chika Hayashida, Joe Kamimoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13732 (`arXiv:2602.13732v1`); DOI: https://doi.org/10.1007/s12220-025-02297-6; *Journal of Geometric Analysis* 36, 53 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, displayed equation, and formalizable remark in Sections 1–4 of `arXiv:2602.13732` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero unproven conjecture hypotheses:

- **Ambient carrier and measure**: `EuclideanSpace ℂ (Fin n)` equipped with Lebesgue additive Haar measure `complexVolume n`, connected to the canonical Hilbert space `Complex.bergmanSpace`, reproducing kernel `Complex.bergmanKernel`, Kähler potential `Complex.bergmanPotential`, Levi-form metric `Complex.bergmanMetric`, complex submanifold Kähler geometry (`TauCeti.realIDelDelBar`, `TauCeti.SmoothTwoForm.IsKahler`), and projective Fubini–Study curvature (`TauCeti.fubiniStudyKahlerForm`, `TauCeti.sectionalCurvature_fubiniStudy_J`).
- **Remark 2.2 (i)–(ii) proved constructively**: Rather than relying on external citations for Remark 2.2, we construct an explicit $C^\infty$-smooth-boundary Reinhardt domain $\Omega(a) = \{\rho_a < 0\}$ strictly sandwiched between $D(a)$ and $\tilde{D}(a)$ with nonvanishing boundary differential, prove all Bergman dimension, constant holomorphic sectional curvature $2$, and automorphism-linearity theorems for $\Omega(a)$ as well, and prove directly via a Kontinuitätssatz family of analytic discs that $D(a)$ fails to be plurisubharmonically convex, pseudoconvex, holomorphically convex, or a domain of holomorphy for all $n \ge 2$ and $a > 0$.
- **Remark 4.5 (literature commentary)**: Remark 4.5 briefly notes that in complex dimension $n = 2$, Yamamori's preprint strengthening (building on Soldatkin's two-dimensional classification) characterizes biholomorphic equivalence $D(a_1) \simeq D(a_2)$ by $a_1 = a_2$, while noting that an $n$-dimensional analogue remains open; as external literature commentary rather than a proved theorem of the paper, it is not formalized here.

## Module Architecture

All declarations reside in `namespace Papers.arxiv_2602_13732` and are re-exported by `Papers/arxiv_2602_13732.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2602_13732/Domain.lean` | Definition of $D(a)$ (`reinhardtDomain`), fattened domain $\tilde{D}(a)$ (`fattenedReinhardtDomain`), smooth defining function $\rho_a$ (`smoothDefiningFunction`), and smooth-boundary Reinhardt domain $\Omega(a)$ (`smoothReinhardtDomain`); openness, path-connectedness, unboundedness, balancedness, Reinhardt invariance, non-completeness (`not_isCompleteReinhardt_preimage_reinhardtDomain`), strict inclusions $D(a) \subsetneq \Omega(a) \subsetneq \tilde{D}(a)$, disjointness of boundaries, nonvanishing boundary derivative, and direct Kontinuitätssatz proof of non-pseudoconvexity. |
| `Papers/arxiv_2602_13732/ReinhardtBergman.lean` | Multi-index monomials `monomialFn`, measure-preserving polytorus rotations `polytorusRot`, pairwise $L^2$ orthogonality of monomials, polytorus Fourier-monomial integral projections `polytorusProj`, origin reproducing formulas for $1$ and $z_j$ on unbounded finite-volume Reinhardt domains, monomial spanning and dimension formulas for `Complex.bergmanSpace`, stars-and-bars count $\binom{n + k}{k}$, and orthogonal monomial expansion of `Complex.bergmanKernel`. |
| `Papers/arxiv_2602_13732/BergmanDimension.lean` | Polar-radial reduction of $\|z^p\|_{L^2(D(a))}^2$ to radial slice integrals $f_q(\rho)$ (`radialSliceIntegral`), asymptotic equivalence $\|z^p\|_{L^2(D(a))} < \infty \iff |p| < (n - 1)a - 1$ (`memLp_monomialFn_reinhardtDomain_iff`), Theorem 2.1 for $D(a)$ and $\Omega(a)$ (`bergmanSpace_reinhardtDomain_eq_span`, `finrank_bergmanSpace_reinhardtDomain_eq_zero`, `finrank_bergmanSpace_reinhardtDomain_eq_choose`), Theorem 3.1 (i) (`bergmanSpace_reinhardtDomain_eq_linear_span`), and explicit affine-diagonal Bergman kernel (`bergmanKernel_reinhardtDomain_eq`). |
| `Papers/arxiv_2602_13732/SectionalCurvature.lean` | Open complex submanifolds `reinhardtOpen` and `smoothReinhardtOpen`, diagonal rescaling `bergmanDiagScaleCLE`, injective holomorphic projective embedding `bergmanProjectiveEmbedding` into $\mathbb{C}\mathbb{P}^n$, exact pullback identity `mpullback_bergmanProjectiveEmbedding_fubiniStudyKahlerForm`, Kähler metric `bergmanRiemannianMetric` and explicit bridges to `Complex.bergmanMetric` and `bergmanTMatrix`, local Riemannian isometry into Fubini–Study $\mathbb{C}\mathbb{P}^n$, Theorem 3.1 (ii) (`sectionalCurvature_bergmanRiemannianMetric_J`, `holomorphicSectionalCurvature_bergmanRiemannianMetric`, `bergmanSpace_and_sectionalCurvature_reinhardtDomain`), Kähler–Einstein Ricci and scalar curvature identities, smooth-boundary counterpart on $\Omega(a)$, and concrete witnesses on $D(5/2) \subset \mathbb{C}^2$ and $D(5/4) \subset \mathbb{C}^3$. |
| `Papers/arxiv_2602_13732/BergmanInvariants.lean` | Banach-space holomorphicity of `Complex.bergmanEvalCLM`, joint real $C^\infty$ smoothness of `Complex.bergmanKernel`, complex Jacobian matrix `jacobianMatrix`, branch-free mixed Wirtinger Bergman matrix `bergmanTMatrix` ($T_\Omega(z, w)$), agreement with $\partial_{z_k}\partial_{\bar{w}_j}\log K_\Omega(z, w)$ on `Complex.slitPlane` and with `Complex.bergmanMetric` on the diagonal, Hermitian symmetry, and scalar invariant `bergmanInvariantB` ($B_\Omega(z)$). |
| `Papers/arxiv_2602_13732/OriginRigidity.lean` | Two-domain biholomorphic transformation laws for `Complex.bergmanKernel`, `bergmanTMatrix`, and `bergmanInvariantB` under `Complex.IsBiholomorphicOn`; Theorem 4.1 (`eq_fderiv_zero_of_isBiholomorphicOn_origin`, `exists_continuousLinearEquiv_of_isBiholomorphicOn_origin`); and Lemma 4.2 (`reinhardt_bergman_origin_conditions`, `exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardt_origin`). |
| `Papers/arxiv_2602_13732/AutomorphismRigidity.lean` | Explicit entries, positive-definiteness, and rank-one determinant of $T_{D(a)}(z, z)$ (`det_bergmanTMatrix_reinhardtDomain_self`), closed-form expression for $B_{D(a)}(z)$ (`bergmanInvariantB_reinhardtDomain_eq_explicit`) and strict global maximum at $0$ (`bergmanInvariantB_reinhardtDomain_lt_zero`), origin preservation $F(0) = 0$ (`map_zero_of_isBiholomorphicOn_reinhardtDomain`), Theorem 4.3 (`eq_fderiv_zero_of_automorphism_reinhardtDomain`, `exists_continuousLinearEquiv_of_automorphism_reinhardtDomain`), Theorem 4.4 (`exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardtDomain`, `isBiholomorphicEquiv_reinhardtDomain_iff_exists_continuousLinearEquiv`), smooth-boundary counterparts on $\Omega(a)$, non-identity polytorus automorphisms, and joint benchmark at $n = 2, a = 3$. |

## Main Theorem Correspondence

| Paper statement (`arXiv:2602.13732`) | Lean declaration (`Papers.arxiv_2602_13732`) |
|:--- |:--- |
| Definition `(1.1)` ($D(a) \subset \mathbb{C}^n$) | `reinhardtDomain`, `reinhardtOpen` |
| Theorem 2.1, eq. `(2.2)` (monomial span for $a > \frac{1}{n-1}$) | `bergmanSpace_reinhardtDomain_eq_span` |
| Theorem 2.1, eq. `(2.3)` ($\dim A^2(D(a)) = 0$ for $0 < a \le \frac{1}{n-1}$) | `bergmanSpace_reinhardtDomain_eq_bot`, `finrank_bergmanSpace_reinhardtDomain_eq_zero` |
| Theorem 2.1, eq. `(2.3)` ($\dim A^2(D(a)) = \binom{n+k}{k}$ for $\frac{k+1}{n-1} < a \le \frac{k+2}{n-1}$) | `finiteDimensional_bergmanSpace_reinhardtDomain`, `finrank_bergmanSpace_reinhardtDomain_eq_choose` |
| Remark 2.2 (i) ($C^\infty$-smooth-boundary Reinhardt domain $\Omega(a)$) | `smoothReinhardtDomain`, `fderiv_smoothDefiningFunction_ne_zero_of_mem_frontier`, `finrank_bergmanSpace_smoothReinhardtDomain_eq_choose` |
| Remark 2.2 (ii) (non-pseudoconvexity of $D(a)$) | `not_isPseudoconvex_reinhardtDomain`, `not_isPshConvex_reinhardtDomain`, `not_isDomainOfHolomorphy_reinhardtDomain` |
| Theorem 3.1 (i) ($A^2(D(a)) = \mathrm{Span}\{1, z_1, \dots, z_n\}$) | `bergmanSpace_reinhardtDomain_eq_linear_span`, `finrank_bergmanSpace_reinhardtDomain_eq_succ` |
| Theorem 3.1 (ii) (constant holomorphic sectional curvature $2$) | `sectionalCurvature_bergmanRiemannianMetric_J`, `holomorphicSectionalCurvature_bergmanRiemannianMetric`, `bergmanSpace_and_sectionalCurvature_reinhardtDomain` |
| Equations `(4.1)`–`(4.2)` (biholomorphic invariance of $B_\Omega$) | `bergmanInvariantB`, `bergmanInvariantB_of_isBiholomorphicOn` |
| Theorem 4.1 (origin-fixing biholomorphism linearity under origin constancy) | `eq_fderiv_zero_of_isBiholomorphicOn_origin`, `exists_continuousLinearEquiv_of_isBiholomorphicOn_origin` |
| Lemma 4.2 (origin Bergman conditions on Reinhardt domains) | `reinhardt_bergman_origin_conditions`, `reinhardt_bergmanTMatrix_origin_posDef` |
| Equations `(4.3)`–`(4.4)` (explicit $B_{D(a)}(z)$ and strict maximum at $0$) | `bergmanInvariantB_reinhardtDomain_eq_explicit`, `bergmanInvariantB_reinhardtDomain_lt_zero` |
| Theorem 4.3 (linearity of every $\varphi \in \mathrm{Aut}(D(a))$) | `eq_fderiv_zero_of_automorphism_reinhardtDomain`, `exists_continuousLinearEquiv_of_automorphism_reinhardtDomain` |
| Theorem 4.4 (linearity of biholomorphisms $D(a_1) \to D(a_2)$ and linear equivalence) | `eq_fderiv_zero_of_isBiholomorphicOn_reinhardtDomain`, `exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardtDomain`, `isBiholomorphicEquiv_reinhardtDomain_iff_exists_continuousLinearEquiv` |
