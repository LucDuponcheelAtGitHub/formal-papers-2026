# Extremal Hyperbolic Rates via Herglotz Measures and Koenigs Linearization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rahim Kargar, *Characterizations of extremal hyperbolic rates via Herglotz
measures and Koenigs linearization* (`arXiv:2608.18781`), verified entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled source
`Kargar_Extremal_Rate_arXiv.tex` (`arXiv:2608.18781`, submitted
2026-08-19). Sections 2, 3, 4.1, and 4.2 formalized faithfully as stated. Two statement
discrepancies were encountered in Section 4.3:

### 1. Injectivity obstruction for homeomorphic lifts at ordinary boundary points (Theorem 4.19, lines 3389–3438)

- **Source statement**: Theorem 4.19 assumes that $\Omega \subsetneq \mathbb{C}$
  is a hyperbolic domain with finitely many boundary components, $\pi : \mathbb{D} \to \Omega$ is a
  universal covering map with deck transformation group $\Gamma$, $F : \Omega \to \Omega$ is a
  $K$-quasiconformal homeomorphism, and $\widetilde{F} : \mathbb{D} \to \mathbb{D}$ is a
  $K$-quasiconformal (hence homeomorphic and injective) lift satisfying
  $\pi \circ \widetilde{F} = F \circ \pi$ such that every forward orbit
  $\widetilde{F}^{\circ n}(z)$ converges non-tangentially to an ordinary point
  $\tau \in \partial\mathbb{D} \setminus \Lambda(\Gamma)$.
- **Note**: Whenever $\Omega$ is genuinely multiply connected (so $\Gamma$ contains a
  nontrivial deck transformation $\gamma_0 \neq \mathrm{id}$), no injective self-map
  $\widetilde{F} : \mathbb{D} \to \mathbb{D}$ semiconjugating $\pi$ to $F$ can send all forward
  orbits to an ordinary point $\tau \notin \Lambda(\Gamma)$. Indeed, for each $n$, the distinct
  points $x_n = \widetilde{F}^{\circ n}(0)$ and $y_n = \widetilde{F}^{\circ n}(\gamma_0(0))$ lie in
  the same $\pi$-fiber, so $y_n = \gamma_n(x_n)$ for some nontrivial $\gamma_n \in \Gamma$. If
  $\{\gamma_n\}$ visits some $\delta \neq \mathrm{id}$ infinitely often, then passing to a
  subsequence shows $\delta(\tau) = \tau$, placing $\tau \in \Lambda(\Gamma)$; if $\{\gamma_n\}$
  is infinite, extracting an injective subsequence gives $\gamma_{n_k}(0) \to \tau$, again placing
  $\tau \in \Lambda(\Gamma)$. Consequently, the hypotheses of Theorem 4.19 are jointly
  satisfiable only when $\Gamma = \{\mathrm{id}\}$ (i.e., $\Omega$ is simply connected).
- **Lean counterexample**:
  - General topological obstruction: `Complex.no_homeomorph_lift_tendsto_notMem_deckLimitSet` in
    `PaperLib/Analysis/Complex/HyperbolicDomain/DeckLimitSet.lean`.
  - Concrete counterexample on the two-boundary-component hyperbolic domain
    $\Omega = \mathbb{D} \setminus \{0\}$ (`puncturedUnitDisk`) with universal covering
    $\pi(z) = \exp(-(1+z)/(1-z))$ (`puncturedDiskCover`):
    `Papers.arxiv_2608_18781.erratum_qc_multiply_no_homeomorph_lift_puncturedUnitDisk` in
    `Papers/arxiv_2608_18781/Quasiconformal.lean`.
- **Formalization & adjusted formulation**:
  - The original statement is formalized verbatim as
    `Papers.arxiv_2608_18781.qc_multiply_connected_extremal_rate` and witnessed on the simply
    connected disk by `Papers.arxiv_2608_18781.witness_qc_multiply_disk`.
  - Dropping the homeomorphism/injectivity requirement on the lift (requiring only a self-map
    $F : \Omega \to \Omega$ with a semiconjugate lift $\widetilde{F} : \mathbb{D} \to \mathbb{D}$
    satisfying hypotheses (i) and (ii)) yields the sharp amended theorem
    `Papers.arxiv_2608_18781.qc_multiply_connected_extremal_rate_general`. It is non-vacuously
    witnessed on the multiply connected domain $\Omega = \mathbb{D} \setminus \{0\}$ by the
    conformal (`1`-quasiconformal) embedding $F(w) = (1 + w)/2$ (`puncturedDiskMap`) and its
    non-injective holomorphic lift `puncturedDiskLift` at the ordinary point
    $\tau = -1 \notin \Lambda(\Gamma) = \{1\}$ in
    `Papers.arxiv_2608_18781.witness_repaired_qc_multiply_puncturedUnitDisk`.

### 2. Eventual exact distance equality in the proof of Theorem 4.19 (lines 3467–3476)

- **Source statement**: Within the proof of Theorem 4.19, the eventual distance identity states
  that for every fixed $z, w \in \mathbb{D}$ there exists $N = N(z, w)$ such that the exact
  equality
  $\rho_\Omega(F^{\circ n}(\pi(z)), \pi(w)) = \rho_{\mathbb{D}}(\widetilde{F}^{\circ n}(z), w)$
  holds for all $n \ge N$, asserting that the fixed lift $w$ eventually attains the infimum over
  all deck translates $\gamma(w)$.
- **Note**: When $\Gamma$ is nontrivial, changing $w$ to a deck translate $w_1 = \gamma(w)$
  leaves $\pi(w_1) = \pi(w)$ and hence the left-hand side unchanged, while shifting the right-hand
  side asymptotically by the horocyclic factor
  $\log\frac{|\tau - w_1|^2 / (1 - |w_1|^2)}{|\tau - w|^2 / (1 - |w|^2)}$. Whenever this factor is
  positive, $\rho_\Omega(\pi(z_n), \pi(w_1)) \le \rho_{\mathbb{D}}(z_n, w) <
  \rho_{\mathbb{D}}(z_n, w_1)$ strictly for all sufficiently large $n$.
- **Lean counterexample**: On $\Omega = \mathbb{D} \setminus \{0\}$ (`puncturedUnitDisk`) with
  covering $\pi(z) = \exp(-(1+z)/(1-z))$, ordinary point $\tau = -1 \notin \Lambda(\Gamma)$,
  basepoint lift $w_1 = \frac{i\pi}{-1 + i\pi} \in \mathbb{D}$ satisfying $\pi(w_1) = \pi(0)$, and
  non-tangential orbit $z_n = \widetilde{F}^{\circ n}(0) \to -1$ of $F(w) = (1+w)/2$,
  `Papers.arxiv_2608_18781.erratum_qc_multiply_exact_distance_false_puncturedUnitDisk` in
  `Papers/arxiv_2608_18781/Quasiconformal.lean` proves that
  $\rho_\Omega(F^{\circ n}(\pi(0)), \pi(w_1)) < \rho_{\mathbb{D}}(z_n, w_1)$ strictly for all
  sufficiently large $n$ (with asymptotic gap $\log(1 + 4\pi^2) > 0$).
- **Formalization**: Replacing exact equality with the bounded additive comparison
  $|\rho_\Omega(\pi(z_n), \pi(w)) - \rho_{\mathbb{D}}(z_n, w)| \le C$ from Lemma 3.20
  (`Papers.arxiv_2608_18781.covering_distance_comparison` and
  `Complex.abs_domainHyperbolicDist_sub_hyperbolicDist_le_of_notMem_deckLimitSet`) is sufficient
  to complete the proof of `qc_multiply_connected_extremal_rate_general` and
  `qc_multiply_connected_extremal_rate`.

## Source & Attribution

- **Title**: *Characterizations of extremal hyperbolic rates via Herglotz measures and Koenigs linearization*
- **Author(s)**: Rahim Kargar
- **Copyright**: Copyright © 2026 Rahim Kargar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18781 (`arXiv:2608.18781v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

Every compiled definition, lemma, proposition, theorem, and example in Sections 2, 3, and 4 of
`Kargar_Extremal_Rate_arXiv.tex` is formalized in Lean 4 under
standard Lean axioms (no additional axioms or open-conjecture hypotheses are assumed). All paper
declarations reside inside `namespace Papers.arxiv_2608_18781` and are stated on canonical
hyperbolic-metric, measure-theoretic, covering-space, and Sobolev weak-derivative carriers from
Mathlib, TauCeti, and `PaperLib`.

In Section 4.3 (Theorem 4.19), two mathematical discrepancies arise on genuinely
multiply connected domains (nontrivial deck transformation group): (1) an injective (in particular
quasiconformal homeomorphism) lift cannot send all forward orbits to an ordinary boundary point
outside the deck limit set, so the original statement holds genuinely only on simply connected
domains; and (2) the proof's exact eventual distance identity
fails for arbitrary lifts of the base point, holding instead up to a bounded additive constant as
in Lemma 3.20. Both discrepancies are documented with compiling Lean
counterexamples on the punctured unit disk `𝔻 \ {0}`, alongside the sharp amended theorem for
not-necessarily-injective lifts and a concrete multiply connected witness; see
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module |
|:--- |:--- |:--- |
| Section 2 | Lemma 2.4, Fig. 1, Sec. 2.3 first-order rate, Proposition 2.16, Proposition 2.19, Remark 2.22, Definition 2.23, Definition 2.25, Theorem 2.28, Theorem 2.29, Lemma 2.32 | `Papers/arxiv_2608_18781/DiskGeometry.lean` |
| Sections 3.1–3.2 | Lemma 3.2, Theorem 3.4, Remark 3.11 (plus converse realization) | `Papers/arxiv_2608_18781/HerglotzCriterion.lean` |
| Section 3.2 Examples | Example 3.12 (uniform measure), concentrated measure example, critical `p = 2` threshold remark | `Papers/arxiv_2608_18781/HerglotzExamples.lean` |
| Sections 3.3–3.5 | Theorem 3.16, linear-fractional Koenigs example, Theorem 3.18, Lemma 3.20, Theorem 3.24, punctured-disk witness | `Papers/arxiv_2608_18781/KoenigsDomains.lean` |
| Section 4.1 | Eq. (2.3), Lemma 4.2, Theorem 4.6, `n = 2` biholomorphic witness | `Papers/arxiv_2608_18781/BallValiron.lean` |
| Sections 4.2–4.3 | `W^{1,2n}_{\mathrm{loc}}` Sobolev `K`-QC homeomorphisms, Theorem 4.12, Theorem 4.19, repaired multiply connected criterion, `n = 2` and `𝔻 \ {0}` witnesses & counterexamples | `Papers/arxiv_2608_18781/Quasiconformal.lean` |

Reusable background modules added in `PaperLib` under standard Lean axioms:

- `PaperLib.Analysis.Complex.WolffDenjoy.ConformalChart`: upper half-plane sectors, Cayley
  conformal-chart affine rigidity, `Complex.IsHyperbolicDiskMap`, non-tangential orbit containment,
  and `Complex.HasExtremalHyperbolicRateOn`.
- `PaperLib.Analysis.Complex.WolffDenjoy.HerglotzRate`: infinite-measure Nevanlinna lift and the
  Cruz-Zamorano–Zarvalis upper half-plane logarithmic-integrability criterion.
- `PaperLib.Analysis.Complex.WolffDenjoy.KoenigsSector`: locally uniform Koenigs linearizer
  construction and local sector inversion on the upper half-plane.
- `PaperLib.Analysis.Complex.WolffDenjoy.ExtremalRate`: upper half-plane and unit-disk Koenigs
  linearization characterizations of extremal hyperbolic rates.
- `PaperLib.Analysis.Complex.HyperbolicDomain.DeckLimitSet`: isometric deck actions, deck limit
  set basepoint independence, ordinary-point covering-distance comparison, and the topological
  obstruction against injective lifts converging to an ordinary boundary point.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2608_18781
```
