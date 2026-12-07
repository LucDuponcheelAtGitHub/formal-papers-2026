# Lean 4 Formalization of `arXiv:2608.14980v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: Birkhoff center and recurrent behavior of differentially positive systems on a
  homogeneous space
- **Authors**: Lin Niu, Yi Wang, Yufeng Zhang
- **Version Formalized**: `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`)
- **Root Module**: [`Papers/arxiv-2608.14980.lean`](Papers/arxiv_2608_14980/) (`namespace Papers.arxiv_2608_14980`)

## Scope

This formalization covers all compiled definitions, lemmas, propositions, corollaries, and main
theorems across Sections 1–5 of `arXiv:2608.14980v1`, built on canonical carriers from `Mathlib`,
`TauCeti`, and `PaperLib` (including `ConeField`, `ConalLe`, `ConalSLe`, `IsDiffPositive`,
`IsStronglyDiffPositive`, and `Flow`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, no imported external megatheorems, and no open-conjecture assumptions.
Proposition 4.4 in Subsection 4.1 omits the hypothesis $z \neq x$ in `arXiv:2608.14980v1`;
it is formalized under `z ≠ x` in `OmegaLimitAndSoftIP.lean` and formally refuted without `z ≠ x`
in `Errata.lean` (see `## Formalization Notes`).

## Module Overview & Source Correspondence

| Paper Section / Result | Key Results | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Sec. 2 (preamble), Prop. 2.1 | Left/G-invariant Riemannian metrics, completeness, orbit submersions, group convergence equivalence | [`HomogeneousSpace.lean`](Papers/arxiv_2608_14980/HomogeneousSpace.lean) | `IsLeftInvariantRiemannianMetric`, `IsInvariantRiemannianMetric`, `exists_contMDiffOn_localSection_smul_const`, `exists_group_map_tendsto_iff` |
| Subsec. 2.1, Defs. 2.4, 2.6, Prop. 2.5 | Homogeneous cone fields, $G$-equivariance of causal/strict conal orders and order predicates | [`HomogeneousConeField.lean`](Papers/arxiv_2608_14980/HomogeneousConeField.lean) | `IsHomogeneousConeField`, `conalLe_smul`, `conalSLe_smul`, `IsStronglyConalOrderedSet`, `IsConalUnorderedSet` |
| Subsec. 2.1–2.2, Props. 2.3–2.15, Subsec. 3.1, Subsec. 3.2 **(H1)–(H4)** | Continuity of homogeneous cone fields, $I^\pm(p)$ / $\partial I^\pm(p)$, chronological continuity, SDP openness (Prop. 3.4), standing hypotheses | [`ChronologicalSets.lean`](Papers/arxiv_2608_14980/ChronologicalSets.lean) | `IsHomogeneousConeField.isContinuous`, `chronologicalFuture`, `chronologicalFutureBoundary`, `HasContinuousChronologicalSets`, `isInnerContinuousAt_chronologicalFuture`, `IsHomogeneousSDPSystem` |
| Sec. 3 (Subsecs. 3.1–3.2), Subsec. 4.2 (Eq. (4.1), IP-sets) | Flow orbits, $\mathcal{R}(\varphi)$, $\mathcal{B}(\varphi)$, IP-set return times, Poincaré recurrence ($\mathrm{supp}(\mu) \subseteq \mathcal{B}(\varphi)$), separation index `sepDist` | [`FlowRecurrence.lean`](Papers/arxiv_2608_14980/FlowRecurrence.lean) | `IsRecurrentPt`, `recurrentSet`, `birkhoffCenter`, `IsIPSet`, `returnTimeSet_inter_periodicWindowSet_nonempty`, `support_subset_birkhoffCenter`, `sepDist_le_sepDist_add_hausdorffDist` |
| Subsec. 4.1: Props. 4.3, 4.4 (with $z \neq x$), 4.5 | Orderedness from pseudo-ordered orbits, boundary exclusion from $\omega_\varphi(z)$, $\omega$-limit set order dichotomy | [`OmegaLimitAndSoftIP.lean`](Papers/arxiv_2608_14980/OmegaLimitAndSoftIP.lean) | `IsHomogeneousSDPSystem.omegaLimitPt_mutual_conalLe_of_pseudoordered`, `IsHomogeneousSDPSystem.notMem_omegaLimitPt_of_mem_chronologicalBoundary`, `IsHomogeneousSDPSystem.omegaLimitPt_stronglyOrdered_or_unordered` |
| Subsecs. 4.2–4.4 (`I⁺ ↔ I⁻`, `∂I⁺ ↔ ∂I⁻`) | Cone-reversal involution and self-chronological $G$-invariance | [`ConeDuality.lean`](Papers/arxiv_2608_14980/ConeDuality.lean) | `negConeField`, `IsHomogeneousSDPSystem.negConeField`, `IsHomogeneousSDPSystem.chronologicalBoundary_eq_empty_of_mem_self` |
| Subsec. 4.2: Props. 4.7 (Eq. (4.2)), 4.8, Lem. 4.6 | Future/past slices, uniform annulus separation, soft intersection principle on $\mathcal{R}(\varphi)$ | [`SoftIntersectionPrinciple.lean`](Papers/arxiv_2608_14980/SoftIntersectionPrinciple.lean) | `futureSlice`, `chronologicalAnnulus`, `IsHomogeneousSDPSystem.exists_pos_le_sepDist_shifted_futureSlice`, `IsHomogeneousSDPSystem.exists_sepDist_flow_futureSlice_gt`, `IsHomogeneousSDPSystem.recurrentSet_inter_chronologicalBoundary` |
| Subsecs. 4.3–4.4: Props. 4.11, 4.12, Cor. 4.13, Lems. 4.10, 4.1 | Boundary disjointness for $\omega_\varphi(y)$, absorption into $I^\pm(x)$, $\omega$-limit dichotomy, Birkhoff center intersection principle | [`LimitSetDichotomyAndIP.lean`](Papers/arxiv_2608_14980/LimitSetDichotomyAndIP.lean) | `IsHomogeneousSDPSystem.omegaLimitPt_disjoint_chronologicalBoundary_sdiff`, `IsHomogeneousSDPSystem.omegaLimitPt_subset_chronologicalFuture_of_notMem`, `IsHomogeneousSDPSystem.omegaLimitPt_dichotomy`, `IsHomogeneousSDPSystem.birkhoffCenter_inter_chronologicalBoundary` |
| Sec. 1 (Thm. A), Subsec. 3.2, Sec. 5: Thm. 3.5, Cor. 3.6 | Order dichotomy for connected components of $\mathcal{B}(\varphi)$ and $\mathrm{supp}(\mu)$ | [`BirkhoffCenterDichotomy.lean`](Papers/arxiv_2608_14980/BirkhoffCenterDichotomy.lean) | `IsHomogeneousSDPSystem.birkhoffCenter_connectedComponent_dichotomy`, `IsHomogeneousSDPSystem.birkhoffCenter_isConnected_subset_dichotomy`, `IsHomogeneousSDPSystem.measureSupport_connectedComponent_dichotomy`, `IsHomogeneousSDPSystem.measureSupport_isConnected_subset_dichotomy` |
| Subsec. 4.1, Prop. 4.4 (formalization note witness & counterexample) | Non-degenerate 2D `IsHomogeneousSDPSystem` witness and disproof of unguarded Proposition 4.4 at $x = z = 0$ | [`Errata.lean`](Papers/arxiv_2608_14980/Errata.lean) | `dampedHyperbolicMixingFlow`, `dampedHyperbolicSDP`, `dampedHyperbolicSDP_nonvacuity`, `erratum_notin_counterexample` |

## Formalization Notes

The notes below record mathematical discrepancies and proof-level adaptations identified during
formalization of:

- **Title**: Birkhoff center and recurrent behavior of differentially positive systems on a
  homogeneous space
- **Authors**: Lin Niu, Yi Wang, Yufeng Zhang
- **Source**: `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`)

---

### 1. Missing distinctness hypothesis $z \neq x$ in Proposition 4.4

- **Source location**: `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`), Subsection 4.1, Proposition 4.4.
- **Compiled statement**: For $x, z \in \mathcal{R}(\varphi)$ with
  $z \in \partial I^+(x) \cup \partial I^-(x)$, the proposition concludes $x \notin \omega_\varphi(z)$.
- **Note**: As stated, the hypothesis omits $z \neq x$. Whenever $x \in \mathcal{R}(\varphi)$
  satisfies $x \in \partial I^+(x) \cup \partial I^-(x)$ (for instance, at any stationary point $x$
  of a system on a space without closed conal curves, such as $\mathbb{R}^2$ with the constant
  nonnegative orthant cone field), taking $z = x$ satisfies both $z \in \mathcal{R}(\varphi)$ and
  $z \in \partial I^+(x) \cup \partial I^-(x)$, yet $z \in \mathcal{R}(\varphi)$ gives
  $x = z \in \omega_\varphi(z)$. Note that every downstream invocation of Proposition 4.4 in
  Subsection 4.2 takes $z \neq x$ (specifically, points on $\partial I^\pm(x) \setminus \{x\}$).
- **Lean counterexample**: In [`Papers/arxiv-2608.14980/Errata.lean`](Papers/arxiv_2608_14980/Errata.lean), the
  2-dimensional system `dampedHyperbolicSDP` on $M = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`),
  acted upon transitively by translations $G = \mathrm{Multiplicative}(\mathbb{R}^2)$ with the
  constant nonnegative orthant cone field `nonnegOrthantConeField` and flow
  `dampedHyperbolicMixingFlow` ($\varphi_t(x) = e^{-2t} \cdot \mathrm{hyperbolicMixingFlow}_t(x)$),
  satisfies all standing hypotheses **(H1)–(H4)** (`IsHomogeneousSDPSystem`). At $x = z = 0$,
  the origin is a fixed point ($0 \in \mathcal{R}(\varphi)$ and $0 \in \omega_\varphi(0)$) and
  satisfies $0 \in \partial I^+(0)$. The theorem `erratum_notin_counterexample` formally disproves
  the unguarded universal statement of Proposition 4.4.
- **Sharp amended statement**: Adding the explicit hypothesis $z \neq x$ (while the assumption
  $x \in \mathcal{R}(\varphi)$ is not needed once $z \neq x$ is assumed) yields the sharp theorem
  `IsHomogeneousSDPSystem.notMem_omegaLimitPt_of_mem_chronologicalBoundary` in
  [`Papers/arxiv-2608.14980/OmegaLimitAndSoftIP.lean`](Papers/arxiv_2608_14980/OmegaLimitAndSoftIP.lean): for any
  $z \in \mathcal{R}(\varphi)$ with $z \in \partial I^+(x) \cup \partial I^-(x)$ and $z \neq x$,
  $x \notin \omega_\varphi(z)$.

### 2. Proof-level formalization notes (Subsections 4.2–4.4 and Section 5)

- **Proposition 4.8 (`SoftIntersectionPrinciple.lean`)**: When
  $\partial I^+(x) \subseteq \mathrm{Int}(A)$ so that $\partial I^+(x) \setminus \mathrm{Int}(A)
  = \emptyset$, `sepDist` defaults to `0`; the formalization branches explicitly on whether
  $\partial I^+(x) \setminus \mathrm{Int}(A)$ is nonempty or empty.
- **Lemma 4.10 and Lemma 4.1 (`LimitSetDichotomyAndIP.lean`)**: In Case (ia), Case (ib), and Case
  (ii) of Lemma 4.10, Corollary 4.13 is applied to points of the forward semiorbit
  $O^+(y) \subseteq \mathcal{R}(\varphi)$ near $\varphi_{\pm 1}(y_0)$ rather than directly to
  arbitrary limit points in $\omega_\varphi(y)$. In Lemma 4.1, both branches
  $I^+(\varphi_{-1}(x))$ and $I^-(x)$ are excluded simultaneously via open neighborhoods of $z$.
- **Theorem 3.5 (`BirkhoffCenterDichotomy.lean`)**: When $\varphi_{-\tau}(b_3) = \varphi_\tau(b_1)$,
  shifting by $s \in (0, \tau)$ gives $\varphi_{-\tau+s}(b_3) = \varphi_{\tau+s}(b_1)$ so
  $a = \varphi_{-\tau+s}(b_3)$ still separates $\varphi_{\tau+s}(b_2) \in I^+(a)$ from
  $\varphi_{-\tau+s}(b_4) \notin \overline{I^+(a) \cup I^-(a)}$. When approximating
  $a \in B \subseteq \overline{\mathcal{R}(\varphi)}$ by $x \in \mathcal{R}(\varphi)$ yields
  $x \notin B$, Lemma 4.1 directly gives $B \cap (\partial I^+(x) \cup \partial I^-(x)) = \emptyset$,
  contradicting connectedness of $B$.

## Source & Attribution

- **Title**: *Birkhoff center and recurrent behavior of differentially positive systems on a
  homogeneous space*
- **Author(s)**: Lin Niu, Yi Wang, Yufeng Zhang
- **Copyright**: Copyright © 2026 Lin Niu, Yi Wang, Yufeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14980 (`arXiv:2608.14980v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.
