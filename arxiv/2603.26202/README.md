# Non-Bulging Fatou Components for Transcendental Skew-Products (`arXiv:2603.26202v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes record two minor statement/proof-step discrepancies identified while formalizing Tom Potthink and Jasmin Raissy, *Non-bulging Fatou components for transcendental skew-products* (`arXiv:2603.26202v1`, `main_wd-final.tex`), together with compiling counterexamples and the exact resolutions used in the Lean 4 formalization.

### 1. Inductive Nonconstancy Preservation in Lemma 3.4 (`\label{PROOF:OSC:LEMMA2}`, lines 519 and 532–534)

- **Source statement and step**: In the proof of Lemma 3.4 (`main_wd-final.tex`, lines 519 and 532–534), the inductive construction initializes $h_0 := \mathrm{id}_{\mathbb{C}}$ and at each step $k \ge 1$ chooses $w_k \ne \widetilde{w}_k$ near $0$ satisfying
  $$\pi_z F_{h_{k-1}}^{n_k}(z_0, w_k) \ne \pi_z F_{h_{k-1}}^{n_k}(z_0, \widetilde{w}_k),$$
  justifying this by stating that "$h_{k-1}$ and $g$ are nonconstant functions". In addition, the target values for Runge approximation on lines 560–561 divide by $g^{n_k}(w_k)$ and $g^{n_k}(\widetilde{w}_k)$.
- **Note**:
  1. When $z_0 = 0$ and $n_1 = 1$, initializing with $h_0 = \mathrm{id}_{\mathbb{C}}$ yields $\pi_z F_{h_0}^1(0, w) = f(0) + w h_0(0) = f(0)$, which is constant in $w$ so no pair $w_1, \widetilde{w}_1$ can separate the projected iterates.
  2. At inductive steps $k \ge 1$, nonconstancy of $h_{k-1}$ and $g$ alone does not rule out cancellation along the $n_k$-step orbit: for $f = g = \mathrm{id}_{\mathbb{C}}$, $h_1(z) = 1 - z$, $z_0 = 1$, and $n_2 = 2$, both $h_1$ and $g$ are nonconstant entire functions, yet $\pi_z F_{h_1}^2(1, w) = 1$ for every $w \in \mathbb{C}$.
  3. The divisions by $g^{n_k}(w_k)$ and $g^{n_k}(\widetilde{w}_k)$ require $g^{n_k}(w_k) \ne 0$ and $g^{n_k}(\widetilde{w}_k) \ne 0$, which holds on a punctured neighborhood of $0$ by the isolated-zeros theorem because $g$ is nonconstant entire with $g(0) = 0$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2603_26202.projZ_linearSkewProduct_id_origin_eq_one` in [`RungeConstruction.lean`](Papers/arxiv_2603_26202/RungeConstruction.lean): proves $\pi_z(F_{\mathrm{id}}^{[1]}(0, w)) = 0$ for all $w \in \mathbb{C}$ when $f = g = h_0 = \mathrm{id}_{\mathbb{C}}$.
  - `Papers.arxiv_2603_26202.projZ_linearSkewProduct_nonconstant_cancel_eq_two` in [`RungeConstruction.lean`](Papers/arxiv_2603_26202/RungeConstruction.lean): proves that $h_1(z) = 1 - z$ is nonconstant while $\pi_z(F_{h_1}^{[2]}(1, w)) = 1$ for all $w \in \mathbb{C}$ when $f = g = \mathrm{id}_{\mathbb{C}}$.
- **Resolution**: In `oscillation_inductive_construction` ([`RungeConstruction.lean`](Papers/arxiv_2603_26202/RungeConstruction.lean)), we initialize $h_0$ as a polynomial vanishing on $\{f^{[j]}(z_0) \mid j < n_1 - 1\}$ with $h_0(f^{[n_1 - 1]}(z_0)) = 1$ (`exists_base_h0`), apply a small polynomial perturbation at each step $k \ge 1$ (`perturb_step_to_nonconstant`) to preserve nonconstancy of $w \mapsto \pi_z(F_{h_k}^{[n_{k+1}]}(z_0, w))$ inductively, and select $w_k, \widetilde{w}_k$ inside the punctured neighborhood of $0$ where $g^{[n_k]} \ne 0$.

### 2. Unshrunk Radius $\delta > 0$ in Lemma 4.2 (`\label{THEOREM:BULGINGORDER:PROOF:SUBLEMMA1}`, lines 760–762)

- **Source statement**: Lemma 4.2 (`main_wd-final.tex`, lines 760–762) is stated inside the proof of Theorem 4.1 as: *"Under the hypotheses of Theorem 4.1 with $\lim_{k\to\infty}\rho_k = 0$, there exists $L \in \mathbb{N}$ such that for every $l \ge L$, as $k \to \infty$, both $z_k = \pi_z F^k(z, w)$ diverges uniformly to infinity and $w_k = \pi_w F^k(z, w)$ tends uniformly to $0$ on $D(lT, \frac{\delta}{2}) \times D(0, \rho_l)$."*
- **Note**: In the proof of Theorem 4.1, line 743 first conjugates $z_0$ to $0$ and line 746 shrinks $\delta > 0$ so that $|b(z)| < |z|$ for all $z \in D(0, \delta)$ (giving equation (8) on lines 749–755, which is invoked at line 808 inside the proof of Lemma 4.2). Read literally for the unshrunk $\delta > 0$ from equation (6) of Theorem 4.1, the conclusion can fail when $D(z_0, \delta / 2)$ contains a fixed point of $f(z) = z + p(z) + T$: for $T = 2\pi i$, $p(z) = 1 - e^z$, $z_0 = 0$, $g(w) = w / 2$, $h = 0$, $\rho_k = 2^{-k}$, and $\delta = 16$, every hypothesis of Theorem 4.1 together with $\lim_{k\to\infty}\rho_k = 0$ holds, yet $q_l = (\log(1 + 2\pi i) + l T, 0) \in D(l T, \delta / 2) \times D(0, \rho_l)$ is fixed by $F$ for every $l \in \mathbb{N}$.
- **Compiling counterexample**:
  - `Papers.arxiv_2603_26202.not_tendsto_cobounded_unshrunk_delta_sublemma` in [`Bulging.lean`](Papers/arxiv_2603_26202/Bulging.lean): exhibits $T = 2\pi i$, $p(z) = 1 - e^z$, $z_0 = 0$, $g(w) = w / 2$, $h = 0$, $\rho_k = 2^{-k}$, and $\delta = 16$ satisfying all hypotheses of Theorem 4.1 and $\lim_{k\to\infty}\rho_k = 0$ while $F^{[k]}(q_l) = q_l$ for all $k, l \in \mathbb{N}$.
- **Resolution**: In [`Bulging.lean`](Papers/arxiv_2603_26202/Bulging.lean), we prove Lemma 4.2 under the local contraction hypothesis $|b(z) - z_0| \le |z - z_0|$ on $D(z_0, \delta)$ (`tendstoUniformlyOn_skewProduct_shiftedBidisc`) as well as the existential shrunk-radius corollary $\exists \delta' \in (0, \delta)$ (`exists_shrunk_radius_tendstoUniformlyOn_skewProduct`), and deduce Theorem 4.1 (`bulging_wanderingDomain_of_summable`) with no change to its statement or hypotheses.

## Source & Attribution

- **Title**: *Non-bulging Fatou components for transcendental skew-products*
- **Author(s)**: Tom Potthink, Jasmin Raissy
- **Copyright**: Copyright © 2026 Tom Potthink, Jasmin Raissy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26202 (`arXiv:2603.26202v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and worked examples in `main_wd-final.tex` (`arXiv:2603.26202v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`EuclideanSpace ℂ (Fin 2)`, complex projective space $\mathbf{P}_n\mathbb{C}$, one-point compactification, and product Riemann spheres $(\widehat{\mathbb{C}})^n$).

Note on scope:
- All numbered results in Sections 1–4 of `arXiv:2603.26202v1` (Theorem 1.1, Corollary 1.2, Lemma 2.1, Definitions 2.2–2.5, Lemma 2.6, Lemma 2.7, Definition 2.8, Lemma 3.1, Theorem 3.2, Lemma 3.3, Lemma 3.4, Example 3.5, Theorem 4.1, Lemma 4.2, Definition 4.3, Remark 4.4, and Corollary 4.5) are formalized and proved under standard Lean axioms, together with concrete intended-domain instantiations on Herman–Baker wandering domains.
- Narrative historical background in Section 2 (the classical Fatou classification of periodic components and Sullivan's non-wandering domain theorem for rational maps) is cited prose rather than a numbered claim of the paper and is not restated as a separate theorem.
- Two minor formalization refinements in Lemma 3.4 and Lemma 4.2 are documented with compiling counterexamples and exact resolutions in `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2603_26202.lean`](Papers/arxiv_2603_26202/) | Public umbrella module re-exporting all eight formalization modules. |
| [`OneDimFatou.lean`](Papers/arxiv_2603_26202/OneDimFatou.lean) | Choice-free 1D Fatou components, periodic/preperiodic/wandering predicates, immediate attracting basin containment, and Herman–Baker wandering domains for $f(z) = z + p(z) + T$ (Section 2, Lemma 2.1). |
| [`Normality.lean`](Papers/arxiv_2603_26202/Normality.lean) | Canonical embeddings $\mathbb{C}^n \hookrightarrow \mathbf{P}_n\mathbb{C}$ and $(\widehat{\mathbb{C}})^n$, $\widehat{\mathbb{C}^n}$-, $\mathbf{P}_n\mathbb{C}$-, and $(\widehat{\mathbb{C}})^n$-normality, limit dichotomies, and normality implications (Section 2, Definitions 2.2–2.4, Lemma 2.7). |
| [`Preliminaries.lean`](Papers/arxiv_2603_26202/Preliminaries.lean) | Higher-dimensional Fatou and Julia sets, backward invariance $F^{-1}(\mathcal{F}(F)) \subseteq \mathcal{F}(F)$, skew-products on $\mathbb{C}^2$, and bulging predicates on invariant fibers (Section 2, Definition 2.5, Lemma 2.6, Definition 2.8). |
| [`Approximation.lean`](Papers/arxiv_2603_26202/Approximation.lean) | Weierstrass's exhaustion theorem, Runge's entire approximation on disjoint compacts with connected complements, bivariate growth order $\rho_1(f)$ in $z$, independence from $r_2 > 0$, and growth bounds (Section 3 Lemma 3.1 & Theorem 3.2; Section 4 Definition 4.3 & Remark 4.4). |
| [`OrbitRecord.lean`](Papers/arxiv_2603_26202/OrbitRecord.lean) | Orbit injectivity, strictly increasing norm-record subsequences, exhaustion discs $D_k$ and $H_k$, and quantitative perturbation estimates for fiber-linear skew-products (Section 3). |
| [`RungeConstruction.lean`](Papers/arxiv_2603_26202/RungeConstruction.lean) | Inductive Runge construction separating nearby skew-product orbits (Section 3, Lemma 3.4) and compiling counterexamples witnessing the inductive nonconstancy repair. |
| [`NonBulging.lean`](Papers/arxiv_2603_26202/NonBulging.lean) | Limiting oscillating perturbation (Lemma 3.3), main Julia-set and non-bulging theorems (Theorem 1.1, Corollary 1.2), Herman–Baker wandering-domain witness, and polynomial basin at infinity counterexample (Example 3.5). |
| [`Bulging.lean`](Papers/arxiv_2603_26202/Bulging.lean) | Uniform escape on shifted bidiscs (Lemma 4.2), summability criterion for bulging wandering domains (Theorem 4.1), and partial-order growth criterion (Corollary 4.5) with attracting and superattracting Herman–Baker examples. |

## Key Formalized Results

- **Theorem 1.1** (`exists_entire_mem_juliaSet_linearSkewProduct` in [`NonBulging.lean`](Papers/arxiv_2603_26202/NonBulging.lean)): for nonconstant entire $f, g : \mathbb{C} \to \mathbb{C}$ with $g(0) = 0$ and any $z_0 \in \mathbb{C}$ with an unbounded $f$-orbit subsequence, there exists an entire function $h : \mathbb{C} \to \mathbb{C}$ such that $(z_0, 0)$ lies in the Julia set of $F_h(z, w) = (f(z) + w h(z), g(w))$ across all three compactifications $\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$, and $(\widehat{\mathbb{C}})^2$.
- **Corollary 1.2** (`exists_entire_not_bulging_linearSkewProduct` in [`NonBulging.lean`](Papers/arxiv_2603_26202/NonBulging.lean)): if $0 \in \mathcal{F}(g)$ is a fixed point of $g$ and $U$ is a Fatou component of $f$ containing $z_0$ with an unbounded $f$-orbit, then there exists entire $h$ such that $U$ does not bulge for $F_h$ in any of the three compactifications (instantiated on a Herman–Baker wandering domain in `exists_entire_not_bulging_herman_baker_wanderingDomain`).
- **Example 3.5** (`isFatouComponent_basinAtInfinity_sq` and `not_bulging_polynomialSkewProduct_basinAtInfinity` in [`NonBulging.lean`](Papers/arxiv_2603_26202/NonBulging.lean)): for any real $0 < \lambda < 1$, the basin of attraction at infinity $\{z \in \mathbb{C} \mid 1 < \|z\|\}$ of $z \mapsto z^2$ fails to bulge on $\{w = 0\}$ for the polynomial skew-product $F(z, w) = (z^2 - w z^3, \lambda w)$ in all three compactifications.
- **Theorem 4.1** (`bulging_wanderingDomain_of_summable` in [`Bulging.lean`](Papers/arxiv_2603_26202/Bulging.lean)): for $F(z, w) = (z + p(z) + T + w h(z, w), g(w))$ with $p$ entire $T$-periodic ($T \ne 0$), $z_0$ an attracting fixed point of $z + p(z)$, and $0$ an attracting fixed point of $g$, if $\sum_{k=0}^\infty \rho_k \max_{\|w\| \le \rho_k,\, \|z - (z_0 + kT)\| \le \delta} \|h(z, w)\| < \infty$ along a forward-invariant disc radius sequence $(\rho_k)$, then the wandering domain $U_0$ of $f$ at $z_0$ bulges in all three compactifications.
- **Corollary 4.5** (`bulging_wanderingDomain_of_partialOrderZ` in [`Bulging.lean`](Papers/arxiv_2603_26202/Bulging.lean)): $U_0$ bulges across all three compactifications whenever either $0$ is a geometrically attracting fixed point of $g$ with $\rho_1(h) < 1$ or $0$ is a superattracting fixed point of $g$ with $\rho_1(h) < \infty$ (instantiated on concrete attracting and superattracting skew-products in `bulging_herman_baker_attracting_example` and `bulging_herman_baker_superattracting_example`).
