# Algebraic Expander Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Swastik Kopparty and Itzhak Tamo, *"Algebraic Expander Codes"*, `arXiv:2603.24788v1` (https://arxiv.org/abs/2603.24788).

## Source & Attribution

- **Title**: *Algebraic Expander Codes*
- **Author(s)**: Swastik Kopparty, Itzhak Tamo
- **Copyright**: Copyright © 2026 Swastik Kopparty, Itzhak Tamo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24788 (`arXiv:2603.24788v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs of `arXiv:2603.24788v1` (Sections 2–5 and Appendices A–D) are formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms or unproved hypotheses. Section 1 is introductory overview prose, and Section 6 records open questions for future research.

## Module Map

All declarations live in `namespace Papers.arxiv_2603_24788` and are re-exported by `Papers/arxiv-2603.24788.lean`:

- `Papers/arxiv-2603.24788/BaseDegree.lean` — Base-$u$ polynomial expansion, base-$u$ degree $\deg_u(f)$, and subadditivity $\deg_u(fg) \le \deg_u(f) + \deg_u(g)$ (Section 2.2, Lemma 2.2).
- `Papers/arxiv-2603.24788/AffineGroup.lean` — Affine group $\mathrm{AGL}(1,\mathbb{F})$, pure translation and scaling subgroups, triviality of their intersection, regular orbits $\Omega$ when $|\mathbb{F}| \ge |A|$, and invariant/annihilator polynomials (Section 2.1).
- `Papers/arxiv-2603.24788/AffineOrbitCode.lean` — Message polynomial subspace $\mathcal{W}_{r,D}$, evaluation code $\mathcal{C}(G,H;r,D)$ with parameters $[n, \dim_{\mathbb{F}}(\mathcal{W}_{r,D}), \ge n - D + 1]$, subcode containment in the $D = n$ code, $(2r-1)D$ dimension-counting bound for $r > 1/2$ (Remark 2.5), Reed–Solomon local views on $G$- and $H$-cosets, bipartite coset graph $\mathsf{B}(G,H)$ (simple iff $G \cap H = \{1\}$), and exact Tanner-code equivalence for $D = n$ (Sections 2.3–2.5).
- `Papers/arxiv-2603.24788/CosetStructure.lean` — Semidirect-product isomorphism $\langle G, H \rangle \cong S \rtimes H$ for $S = \sum_{h \in H} hG$, subfield-span identity $S = \mathrm{Span}_{\mathbb{F}_p(H)}(G)$, trace-dual subspaces, and the two-step random-walk convolution operator $T^*T$ on $\mathbb{C}^S$ with additive character eigenbasis (Section 3.2 & Appendix A, Theorem 3.1, Lemma 3.2).
- `Papers/arxiv-2603.24788/SpectralExpansion.lean` — Second-largest singular value characterization $\sigma_2(T) = \sqrt{\max_{a \in \mathbb{F} \setminus S^\perp} \Pr_{h \in H}(h^{-1}a \in G^\perp)}$ and character-sum expansion bound $\sigma_2(T) \le \sqrt{1/p + M/|H|}$ (Section 3.3, Proposition 3.3).
- `Papers/arxiv-2603.24788/TannerDistance.lean` — Bipartite expander-mixing inequality and Tanner relative minimum distance lower bound $\delta \ge \delta_L \delta_R - \sigma_2(T)\sqrt{\delta_L \delta_R}$ applied to $\mathcal{C}(G,H;r,D)$ (Sections 3–5).
- `Papers/arxiv-2603.24788/PolytopeVolume.lean` — Exact Lebesgue volumes of the truncated simplex polytopes $\mathcal{P}$ and multidimensional Riemann-box lattice-point counting bounds (Appendices C & D, Lemmas 4.5 and 5.6).
- `Papers/arxiv-2603.24788/FirstCodeConstruction.lean` — First code instantiation ambient field and subgroups ($G = \ker(X^{p^m} + X^p + X)$, $H = \mathbb{F}_{p^m}^\times$), Moore-type linear independence proving $|S| = p^{m^2}$, Frobenius $h$-base weights, and finite-$p$ / asymptotic rate lower bounds (Section 4 & Appendix B, Lemmas 4.1 and 4.4).
- `Papers/arxiv-2603.24788/FirstInstantiation.lean` — Character-orthogonality spectral bound $\sigma_2(T) \le \sqrt{1/p + 1/(p^m - 1)}$, global distance and rate bounds for general $D \le n$ and $D = n$, and the three-region parameter tradeoff (Section 4, Theorems 4.2, 4.3, and 4.7, and Corollary 4.6).
- `Papers/arxiv-2603.24788/SecondCodeConstruction.lean` — Gauss-sum bound $\|\sum_{h \in H} \psi(h)\| \le \sqrt{q}$ for multiplicative subgroups $H \le \mathbb{F}_q^\times$, Dirichlet primes $p \equiv 1 \pmod{a}$, and subfield-span proof of $S = \mathbb{F}_{p^{m(m+1)}}$ (Section 5.1 & 5.3, Lemmas 5.1 and 5.7).
- `Papers/arxiv-2603.24788/SecondCodeRate.lean` — Frobenius $h$-base degree weights $W_k$ and finite-$p$ / asymptotic global rate lower bounds for the second instantiation (Section 5.2, Lemma 5.5).
- `Papers/arxiv-2603.24788/SecondInstantiation.lean` — Gauss-sum spectral bound $\sigma_2(T) \le \sqrt{1/p + \sqrt{p^{m+1}} / |H|}$ and global distance and rate bounds for general $D \le n$ and $D = n$ (Section 5, Theorems 5.3, 5.4, and 5.8).
