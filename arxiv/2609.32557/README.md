# Recurrent Histopolating Fractal Functions (`arXiv:2609.32557v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Recurrent Histopolating Fractal Functions* by Pavjeet Singh, Vinay Kumar,
and S. K. Katiyar (`arXiv:2609.32557v1`).

## Formalization Notes

Source: Pavjeet Singh, Vinay Kumar, and S. K. Katiyar, *"Recurrent Histopolating Fractal
Functions"*, `arXiv:2609.32557v1` (version tag `v1` inferred from
`SOURCE_LICENSE.txt` `arXiv ID: 2609.32557` and
`Publication Date: 2026-09-26`; `arxiv_metadata.json` is absent;
`RFH_Arxive.tex`).

All theorems, propositions, lemmas, definitions, and remarks in `arXiv:2609.32557v1` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two
right-endpoint boundary subtleties arise in Section 3 when the vertical join-up conditions of
Section 2 are omitted; both are documented below together with exact characterizations and
concrete counterexamples satisfying all standing and local hypotheses of the source.

---

### 1. Interior Right Endpoints in Theorem 3.1 (`\label{bounded-rff}`, Equation `\label{eq3.2}`)

- **Compiled location**: `RFH_Arxive.tex`, lines 377–415.
- **Statement note**: In Section 3, no join-up or interpolation conditions are
  imposed on $F_i(x, y) = \alpha_i y + q_i(x)$ (lines 368–369), and the Read–Bajraktarević
  operator $T : B(I) \to B(I)$ is defined piecewise on the pairwise disjoint intervals
  $I_i^- = [x_{i-1}, x_i)$ for $i = 1, \ldots, N - 1$ and $I_N = [x_{N-1}, x_N]$ (lines 378–402).
  Equation `(3.4)` writes the self-referential equation
  $$f(L_i(x)) = \alpha_i f(x) + q_i(x), \qquad x \in J_i, \quad i = 1, 2, \ldots, N$$
  on the closed recurrent domain $J_i = [x_{j(i)}, x_{l(i)}]$. For $1 \le i \le N - 1$ and the
  right endpoint $x = x_{l(i)} \in J_i$, however, $L_i(x_{l(i)}) = x_i$ belongs to $I_{i+1}^-$
  rather than $I_i^-$, so $(Tf)(x_i)$ is evaluated by branch $i + 1$ at
  $L_{i+1}^{-1}(x_i) = x_{j(i+1)}$. Note that downstream integral identities (such as Theorem 3.5
  and Proposition 4.1) are unaffected because singletons have Lebesgue measure zero.
- **Counterexample**: `Papers.arxiv_2609_32557.boundedRFF_right_endpoint_counterexample`
  (`Papers/arxiv_2609_32557/BoundedRFF.lean`) constructs the $N = 2$ partition
  $(x_0, x_1, x_2) = (0, 1/2, 1)$ with $J_1 = J_2 = [0, 1]$, $\alpha_1 = \alpha_2 = 0$, and
  constant bounded functions $q_1 \equiv 0$, $q_2 \equiv 1$, for which
  $f(L_1(1)) = f(1/2) = 1 \ne 0 = \alpha_1 f(1) + q_1(1)$.
- **Formalized characterization**:
  - `Papers.arxiv_2609_32557.boundedRFF_eq_of_mem_halfOpen` proves
    $f(L_i(t)) = \alpha_i f(t) + q_i(t)$ unconditionally whenever $L_i(t) \in I_i^-$ (that is, on
    $[x_{j(i)}, x_{l(i)})$ for $1 \le i \le N - 1$ and on all of $J_N$ for $i = N$).
  - `Papers.arxiv_2609_32557.boundedRFF_eq_all_iff` proves that equality holds on all of closed
    $J_i$ for every $i = 1, \ldots, N$ if and only if the adjacent branch expressions agree at
    each interior knot $x_i$ ($1 \le i \le N - 1$).

---

### 2. Right-Endpoint Closure Condition in Theorem 3.2

- **Compiled location**: `RFH_Arxive.tex`, lines 533–546.
- **Statement note**: Theorem 3.2 states that when each
  $q_i : J_i \to \mathbb{R}$ is $Q_i$-Lipschitz ($Q = \max_i Q_i > 0$,
  $a = \max_i a_i$, $0 < \theta < (1 - a) / Q$), the unique attractor $\bigcup_{i=1}^N A_i$ of
  the recurrent iterated function system equals the closure $\overline{G(f)}$ of the full graph
  $G(f) = \{(x, f(x)) : x \in [x_0, x_N]\}$. Because the half-open subintervals $I_m^-$ with
  $I_m \subseteq J_i$ partition $[x_{j(i)}, x_{l(i)})$, the recurrent Hutchinson operator fixes
  the tuple of closures of the half-open graph pieces
  $G_i^-(f) = \{(x, f(x)) : x \in [x_{i-1}, x_i)\}$, giving
  $$\bigcup_{i=1}^N A_i = \overline{\{(x, f(x)) : x \in [x_0, x_N)\}}$$
  unconditionally. This coincides with $\overline{G(f)}$ if and only if the right-endpoint graph
  point $(x_N, f(x_N))$ lies in $\overline{\{(x, f(x)) : x \in [x_0, x_N)\}}$. When $l(N) < N$
  (so $x_N \notin J_N$) and $f$ has a jump discontinuity at $x_{l(N)}$, $f(x_N) = \alpha_N f(x_{l(N)}) + q_N(x_{l(N)})$
  can differ from $\lim_{x \to x_N^-} f(x)$.
- **Counterexample**: `Papers.arxiv_2609_32557.rffAttractor_right_endpoint_counterexample`
  (`Papers/arxiv_2609_32557/BoundedRIFSClosure.lean`) constructs the $N = 2$ partition
  $(x_0, x_1, x_2) = (0, 3/4, 1)$ with $J_1 = [0, 1]$, $J_2 = [0, 3/4]$ ($l(2) = 1 < 2$),
  $\alpha_1 = 0$, $\alpha_2 = 1/2$, $q_1(t) = 0$ ($Q_1 = 0$), $q_2(t) = t + 1$ ($Q_2 = 1$,
  $Q = 1 > 0$), $a = 3/4$, and $\theta = 1/8 \in (0, (1 - a) / Q) = (0, 1/4)$. Here $f(x) = 0$ on
  $[0, 3/4)$, $f(x) = 3x - 5/4$ on $[3/4, 1)$ (so $\lim_{x \to 1^-} f(x) = 7/4$), whereas
  $f(1) = \frac{1}{2} f(3/4) + (3/4 + 1) = 9/4$, so $(1, f(1)) \notin \bigcup_{i=1}^2 A_i$ and
  $\bigcup_{i=1}^2 A_i \ne \overline{G(f)}$.
- **Formalized characterizations**:
  - `Papers.arxiv_2609_32557.boundedRIFSAttractor_eq_closure_Ico`
    (`Papers/arxiv_2609_32557/BoundedRIFSAttractor.lean`) proves unconditionally that each $A_i$
    projects to $\overline{\{(x, f(x)) : x \in [x_{i-1}, x_i)\}}$ and $\bigcup_{i=1}^N A_i$
    projects to $\overline{\{(x, f(x)) : x \in [x_0, x_N)\}}$.
  - `Papers.arxiv_2609_32557.boundedRIFSAttractorUnion_eq_closure_graph_iff`
    (`Papers/arxiv_2609_32557/BoundedRIFSClosure.lean`) proves
    $\bigcup_{i=1}^N A_i = \overline{G(f)} \iff (x_N, f(x_N)) \in \overline{\{(x, f(x)) : x \in [x_0, x_N)\}}$.
  - `Papers.arxiv_2609_32557.boundedRIFSAttractorUnion_eq_closure_graph_of_domRight_eq_last`
    proves $\bigcup_{i=1}^N A_i = \overline{G(f)}$ unconditionally whenever $l(N) = N$ (including
    whenever $J_N = I$).
  - `Papers.arxiv_2609_32557.boundedRIFSAttractor_eq_graph_of_continuous` proves
    $A_i = G_i(f)$ and $\bigcup_{i=1}^N A_i = G(f)$ whenever $f$ is continuous on $I$
    (Remark 3.3).

## Source & Attribution

- **Title**: *Recurrent Histopolating Fractal Functions*
- **Author(s)**: Pavjeet Singh, Vinay Kumar, S. K. Katiyar
- **Copyright**: Copyright © 2026 Pavjeet Singh, Vinay Kumar, S. K. Katiyar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32557 (`arXiv:2609.32557v1`, cited as `arXiv:2609.32557v1` where `v1` is inferred from the initial `2026-09-26` publication date in `SOURCE_LICENSE.txt`; `arxiv_metadata.json` is absent); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, remark, lemma, proposition, and theorem in `arXiv:2609.32557v1`
(`RFH_Arxive.tex`; note that local staging includes
`SOURCE_LICENSE.txt` with `arXiv ID: 2609.32557` and `Publication Date: 2026-09-26` without
`arxiv_metadata.json`, so `v1` is inferred from the initial `2026-09-26` publication date) is
formalized inside `namespace Papers.arxiv_2609_32557` and verified solely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems,
zero open-conjecture hypotheses, and zero `sorry`s.

Two right-endpoint boundary notes in Section 3 (concerning interior knot branch selection in
`\label{bounded-rff}` and right-endpoint graph closure when $l(N) < N$ in
`\label{thm:rff-attractor}`) are documented with exact necessary-and-sufficient characterizations
and concrete counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents | Source Correspondence (`RFH_Arxive.tex`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2609_32557/Defs.lean) | `RecurrentPartition`, `connectionMatrix`, `recurrentIndices`, `domainMap`, `BoundedOnInterval` (`lp _ ⊤`), `InterpSubspace` (`I →ᵇ ℝ`) | Standing setup in Sections 2–4 |
| [`ContinuousRFIF.lean`](Papers/arxiv_2609_32557/ContinuousRFIF.lean) | `JoinUpCondition`, `continuousRB`, `continuousRB_contractingWith`, `rfif`, `rfif_spec`, `continuousRIFSOp`, `continuousRIFSAttractor`, `continuousRIFSAttractor_graph_eq`, affine & height-base formulas | Section 2 |
| [`BoundedRFF.lean`](Papers/arxiv_2609_32557/BoundedRFF.lean) | `boundedRB`, `boundedRB_contractingWith`, `boundedRFF`, `boundedRFF_eq_of_mem_halfOpen`, `boundedRFF_eq_all_iff`, `boundedRFF_right_endpoint_counterexample`, `variableScalingRB_contractingWith`, `recurrentAlphaFractal_eq`, `recurrent_collage_bound` | Section 3 (`\label{bounded-rff}`, variable-scaling & `α`-fractal remarks) |
| [`BoundedRIFSAttractor.lean`](Papers/arxiv_2609_32557/BoundedRIFSAttractor.lean) | `boundedRIFSBranchMap`, `boundedRIFSOp`, `boundedRIFSOp_contractingWith`, `boundedRIFSOp_contractingWith_of_lt_div`, `boundedRIFSAttractor`, `boundedRIFSAttractor_eq_closure_Ico` on `Dynamics.WeightedSkewProd` | Section 3 |
| [`BoundedRIFSClosure.lean`](Papers/arxiv_2609_32557/BoundedRIFSClosure.lean) | `boundedRIFSAttractorUnion_eq_closure_graph_iff`, `boundedRIFSAttractorUnion_eq_closure_graph_of_domRight_eq_last`, `boundedRIFSAttractor_eq_graph_of_continuous`, `rffAttractor_right_endpoint_counterexample` | Section 3 |
| [`OscillationRiemann.lean`](Papers/arxiv_2609_32557/OscillationRiemann.lean) | `setOscillation`, `pointOscillation`, bridge to `Mathlib.Analysis.Oscillation`, `countable_discontinuitySetInBase`, `volume_discontinuitySet_eq_zero`, `boundedRFF_isRiemannIntegrableOn` (`MeasureTheory.IsRiemannIntegrableOn`), `boundedRFF_intervalIntegrable` | Section 3 |
| [`Moments.lean`](Papers/arxiv_2609_32557/Moments.lean) | `isUnit_one_sub_clm`, `inv_one_sub_clm_eq_tsum`, `isUnit_one_sub_diagScaleMat_mul_C`, `componentMomentVec_eq`, `componentMomentVec_zero`, `totalMoment_eq_sum`, `rffIntegralTransform_eq_intervalIntegral` | Section 3 (`\label{lemma}`, integral transforms) |
| [`RecurrentHistopolation.lean`](Papers/arxiv_2609_32557/RecurrentHistopolation.lean) | `IsRecurrentHistopolant`, `HistopolationIntegralCondition`, `isRecurrentHistopolant_iff`, `continuousToBounded_rfif_eq_boundedRFF`, `continuous_and_isRecurrentHistopolant_of_conditions`, `continuous_and_isRecurrentHistopolant_iff`, internal `N = 3` non-vacuity checks | Section 4 |
