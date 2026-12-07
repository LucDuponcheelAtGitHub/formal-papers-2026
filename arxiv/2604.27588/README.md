# Quasi-Pseudometric Modular Spaces as $\mathscr{Q}$-Categories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of César López-Pastor, Tatiana Pedraza, and
Jesús Rodríguez-López, *Quasi-pseudometric modular spaces as $\mathscr{Q}$-categories*
(`arXiv:2604.27588v1`), covering all definitions, examples, lemmas, propositions, theorems, and
corollaries across Sections 2–5 of the compiled preprint and resolving six statement discrepancies
with machine-checked counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Quasi-pseudometric modular spaces as $\mathscr{Q}$-categories*
- **Author(s)**: César López-Pastor, Tatiana Pedraza, and Jesús Rodríguez-López
- **Copyright**: Copyright © 2025 the author(s) (author's accepted version of the article
  published in *Filomat* 39, no. 19 (2025), 6693–6710; `arXiv:2604.27588v1` posted 2026-04-30;
  retained under CC BY 4.0)
- **Source**: [`https://arxiv.org/abs/2604.27588`](https://arxiv.org/abs/2604.27588)
  (`arXiv:2604.27588v1`; published in *Filomat* 39, no. 19 (2025), 6693–6710, DOI
  [`10.2298/FIL2519693L`](https://doi.org/10.2298/FIL2519693L); local source
  `ModularQPM.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are
  provided as-is without warranties of any kind (see Section 5 of
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization
  ([`Papers/arxiv_2604_27588.lean`](Papers/arxiv_2604_27588/), `Papers/arxiv_2604_27588/*.lean`,
  this `README.md`, [Formalization Notes](#formalization-notes), and the reusable modules under
  [`PaperLib/Order/ValueQuantale/`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Order/ValueQuantale/) and
  [`PaperLib/Topology/UniformSpace/QuasiMetrizable.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/UniformSpace/QuasiMetrizable.lean))
  is an AI-generated adaptation derived from the preprint above, translating its definitions,
  examples, lemmas, propositions, theorems, and proofs into Lean 4 and documenting six statement
  discrepancies in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope

- **Carrier generality**: Following standard mathematical convention, definitions of
  quasi-pseudometric modulars and quantale-enriched categories drop the tacit `[Nonempty X]`
  assumption from the prose wherever all results remain valid for arbitrary `Type*` (strictly
  generalizing the source statements).
- **Statement discrepancies resolved**: Six statements in `arXiv:2604.27588v1` require mild
  side-condition or algebraic refinements (documented in full in [Formalization Notes](#formalization-notes)). In
  particular, the isotone function quantale $\nabla$ is a non-unital commutative value quantale
  whose unit-corrected subquantale $\nabla_L$ is a genuine CI-value quantale; accordingly, the
  topological coincidence $\mathcal{T}(w) = \mathcal{T}(a_w)$ holds in Flagg's open-ball basis
  topology over $\nabla_L$ for all left-continuous modulars, and holds for arbitrary modulars over
  $\nabla$ via the centered-ball topology (`QuantaleCat.centeredBallTopology`).

## Section-to-Module Mapping

| Source section | Contents | Lean module(s) |
| :--- | :--- | :--- |
| Section 2 | Quasi-pseudometric modulars, modular quasi-uniformity $\mathcal{W}_w$, Chistyakov–Sebogodi $d_w$, quasi-pseudomodulability iff quasi-pseudometrizability (Theorem 2.9), non-open ball example, left-continuous open balls, modular morphisms, $\mathsf{QPMod}$/$\mathsf{LQPMod}$ reflector, $\mathsf{QPMod}_n$ counterexample | [`QuasiMetrizable.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/UniformSpace/QuasiMetrizable.lean), [`ModularSpace.lean`](Papers/arxiv_2604_27588/ModularSpace.lean) |
| Section 3 | Well-below relation $\lhd$, Raney's Theorem, complete distributivity examples, value distributive lattices, quantales, value quantales, concrete examples and counterexamples (`[0, 1]`, $\mathcal{P}(X)$, $\mathbf{2}$, $[0, \infty]$, $\mathsf{P}_+$, $\mathscr{Q}^X$, frames) | [`WellBelow.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/CompleteLattice/ValueQuantale/WellBelow.lean), [`ValueLattice.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/CompleteLattice/ValueQuantale/ValueLattice.lean), [`QuantaleExamples.lean`](Papers/arxiv_2604_27588/QuantaleExamples.lean) |
| Section 4 | $\mathscr{Q}$-categories, separation/symmetry, $\mathbf{2}\text{-}\mathsf{Cat} \cong \mathsf{Preord}$, $\mathsf{P}_+\text{-}\mathsf{Cat} \cong \mathsf{EQPMet}$, Flagg open-ball topology and continuity | [`QuantaleCat.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/CompleteLattice/ValueQuantale/QuantaleCat.lean), [`QuantaleExamples.lean`](Papers/arxiv_2604_27588/QuantaleExamples.lean) |
| Section 5 | Isotone quantale $\nabla$, left-continuous CI-value quantale $\nabla_L$, well-below characterizations, strict categorical isomorphisms $\nabla\text{-}\mathsf{Cat} \cong \mathsf{QPMod}_n$ and $\nabla_L\text{-}\mathsf{Cat} \cong \mathsf{LQPMod}_n$, left-regularization square and non-adjunction, topological coincidence | [`IsotoneQuantale.lean`](Papers/arxiv_2604_27588/IsotoneQuantale.lean), [`Equivalence.lean`](Papers/arxiv_2604_27588/Equivalence.lean) |
| Umbrella export | Re-exports all paper modules under `Papers.arxiv_2604_27588` | [`Papers/arxiv_2604_27588.lean`](Papers/arxiv_2604_27588/) |

## Verification Summary

All files compile cleanly with `lake build`, pass
`lake exe runLinter --no-build` and `lake exe module-system`, and depend solely on the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records six statement discrepancies identified during the Lean 4 formalization of
César López-Pastor, Tatiana Pedraza, and Jesús Rodríguez-López, *Quasi-pseudometric modular spaces
as $\mathscr{Q}$-categories*, `arXiv:2604.27588v1` (compiled source:
`ModularQPM.tex`; published in *Filomat* 39, no. 19 (2025),
6693–6710). Each entry cites the exact compiled source location, states the discrepancy under the
paper's own definitions and standing assumptions, references a compiling Lean counterexample on
genuine mathematical carriers, and records the sharp repaired statement proved in the formalization.

---

### 1. Section 2, Remark 2.19 (`arXiv:2604.27588v1`, `ModularQPM.tex` lines 421–443)

- **Source statement**: For the metric modular $w$ on a set $X$ with at least two points defined by
  $w(t, x, y) = 1$ if $x \neq y$ and $0 < t < 1$ (and $0$ otherwise), with left regularization
  $\widetilde{w}(t, x, y) = 1$ if $x \neq y$ and $0 < t \le 1$ (and $0$ otherwise), Remark 2.19
  writes:
  "However $i : (X, \widetilde{w}) \to (X, w)$ is not nonexpansive since $\widetilde{w}(1, x, y) = 1
  \not\le w(1, x, y) = 0$ where $x, y$ are two distinct points of $X$."
- **Discrepancy**: By Definition 2.12 (`ModularQPM.tex` lines 320–326), a map
  $f : (X, w_1) \to (Y, w_2)$ is nonexpansive when $w_2(t, f(x), f(y)) \le w_1(t, x, y)$ for all
  $t > 0$ and $x, y \in X$. Because $w(t, x, y) \le \widetilde{w}(t, x, y)$ holds for every
  quasi-pseudometric modular $w$, the identity map $i : (X, \widetilde{w}) \to (X, w)$ is always
  nonexpansive. It is instead the opposite identity map $i : (X, w) \to (X, \widetilde{w})$ —
  which would serve as the adjunction unit for $\mathscr{L} : \mathsf{QPMod}_n \to
  \mathsf{LQPMod}_n$ — whose nonexpansiveness condition $\widetilde{w}(t, x, y) \le w(t, x, y)$
  fails at $t = 1$ for distinct $x \neq y$. Furthermore, $\mathscr{L}$ admits no left adjunction to
  the inclusion functor $\mathsf{LQPMod}_n \hookrightarrow \mathsf{QPMod}_n$ (nor does the
  corresponding functor $\mathscr{U} : \nabla\text{-}\mathsf{Cat} \to \nabla_L\text{-}\mathsf{Cat}$
  in Section 5 admit a left adjunction to $\nabla_L\text{-}\mathsf{Cat} \hookrightarrow
  \nabla\text{-}\mathsf{Cat}$).
- **Lean witness & verification**:
  - `Papers.arxiv_2604_27588.isModularNonexpansive_id_leftRegularization`
    (`Papers/arxiv_2604_27588/Equivalence.lean`): proves $i : (X, \widetilde{w}) \to (X, w)$ is
    nonexpansive for every quasi-pseudometric modular $w$.
  - `Papers.arxiv_2604_27588.isMetricModular_stepModular`,
    `Papers.arxiv_2604_27588.leftRegularization_stepModular`, and
    `Papers.arxiv_2604_27588.not_isModularNonexpansive_id_stepModular_to_leftRegularization`
    (`Papers/arxiv_2604_27588/ModularSpace.lean`): verify the metric modular counterexample and
    prove that $i : (X, w) \to (X, \widetilde{w})$ fails nonexpansiveness on any nontrivial $X$.
  - `Papers.arxiv_2604_27588.isEmpty_leftRegularizationFunctorN_adj` and
    `Papers.arxiv_2604_27588.isEmpty_nablaLeftRegFunctor_adj`
    (`Papers/arxiv_2604_27588/Equivalence.lean`): prove via a cardinality mismatch on `Bool`
    morphisms that neither $\mathscr{L}$ nor $\mathscr{U}$ admits a left adjunction to the full
    inclusion on nonexpansive maps.

---

### 2. Section 3, Example 3.4 (`arXiv:2604.27588v1`, `ModularQPM.tex` lines 498–504)

- **Source statement**: After characterizing $A \lhd B$ for nonempty subsets $A, B \in
  \mathcal{P}(X)$, the example concludes: "Observe that $\varnothing \lhd A$ for all
  $A \in \mathcal{P}(X)$."
- **Discrepancy**: In the complete powerset lattice $(\mathcal{P}(X), \subseteq)$, the bottom
  element is $\bot = \varnothing$. Taking the empty family $\mathcal{S} = \varnothing \subseteq
  \mathcal{P}(X)$ yields $\varnothing \subseteq \bigcup \varnothing = \varnothing$ with no
  $S_0 \in \mathcal{S}$. Thus $\neg(\varnothing \lhd \varnothing)$, matching Proposition 3.2(3)
  ($\bot \lhd x \iff x \neq \bot$) and the paper's own observation in Example 3.9 that
  $\{A \subseteq X : A \lhd \varnothing\} = \varnothing$.
- **Lean counterexample & sharp repair**:
  - `Papers.arxiv_2604_27588.not_empty_wellBelow_empty` and
    `Papers.arxiv_2604_27588.not_forall_empty_wellBelow`
    (`Papers/arxiv_2604_27588/QuantaleExamples.lean`): refute $\varnothing \lhd \varnothing$ and
    $\forall A : \mathrm{Set}\,X,\; \varnothing \lhd A$.
  - `Papers.arxiv_2604_27588.empty_wellBelow_iff` and
    `Papers.arxiv_2604_27588.empty_wellBelow_of_nonempty`
    (`Papers/arxiv_2604_27588/QuantaleExamples.lean`): prove the sharp characterization
    $\varnothing \lhd A \iff A.\mathrm{Nonempty}$.

---

### 3. Section 3, Example 3.17 (`arXiv:2604.27588v1`, `ModularQPM.tex` lines 629–633)

- **Source statement**: "$([0,+\infty],\leq,+)$ is a commutative unital quantale, but it is not
  integral since its unit is $0\neq\top=+\infty$."
- **Discrepancy**: Under the paper's Definition 3.15 (`ModularQPM.tex` lines 601–607), a quantale
  satisfies $a \ast \bigvee_{i \in I} b_i = \bigvee_{i \in I} (a \ast b_i)$ for arbitrary index
  sets $I$. Taking $I = \varnothing$ forces $a \ast \bot = \bot$ in every quantale. In
  $([0, +\infty], \leq, +)$, $\bot = 0$ is the additive identity rather than an absorbing element,
  so $1 + \bigvee \varnothing = 1 + 0 = 1 \neq 0 = \bigvee_{y \in \varnothing} (1 + y)$.
- **Lean counterexample & sharp repair**:
  - `Papers.arxiv_2604_27588.not_isAddQuantale_ennreal` and
    `Papers.arxiv_2604_27588.not_isQuantale_addQuantaleMul_ennreal`
    (`Papers/arxiv_2604_27588/QuantaleExamples.lean`): prove that `([0, +∞], ≤, +)` fails
    empty-join distributivity.
  - `Papers.arxiv_2604_27588.ennreal_add_sSup_nonempty` and
    `Papers.arxiv_2604_27588.ennreal_sSup_add_nonempty`
    (`Papers/arxiv_2604_27588/QuantaleExamples.lean`): prove distributivity of `+` over all
    **nonempty** suprema in `ℝ≥0∞`.
  - `Papers.arxiv_2604_27588.instIsAddQuantaleWithBotENNReal`,
    `Papers.arxiv_2604_27588.not_isIntegralQuantale_addQuantaleMul_withBot_ennreal`, and
    `Papers.arxiv_2604_27588.isValueQuantale_addQuantaleMul_withBot_ennreal`
    (`Papers/arxiv_2604_27588/QuantaleExamples.lean`): show that adjoining an absorbing bottom
    element via `WithBot ℝ≥0∞` (corresponding to $[-\infty, +\infty]$ or $\{\bot\} \cup
    [0, +\infty]$) yields a genuine commutative, unital, non-integral value quantale, while the
    order-dual Lawvere quantale `LawvereQuantale` (`([0, +∞], ≤ᵒᵖ, +)`) has $\bot = +\infty$ and
    is a commutative integral value quantale (`isIntegralQuantale_lawvereQuantale`).

---

### 4. Section 5, Proposition 5.2 (`arXiv:2604.27588v1`, `ModularQPM.tex` lines 798–817)

- **Source statement**: "$(\nabla_L, \leq^{\mathrm{op}})$ is a complete sublattice of
  $(\nabla, \leq^{\mathrm{op}})$."
- **Discrepancy**: The proof checks closure of $\nabla_L$ under arbitrary pointwise suprema
  $\bigvee^{\leq^{\mathrm{op}}}$. Indeed, $\nabla_L$ is closed in $\nabla$ under arbitrary
  pointwise suprema (`Nabla.isLeftContinuous_sSup`), binary infima (`Nabla.isLeftContinuous_inf`),
  $\mathbf{0}$ (`Nabla.isLeftContinuous_top`), and $\boldsymbol{\infty}$
  (`Nabla.isLeftContinuous_bot`). However, $\nabla_L$ is not closed under arbitrary pointwise infima
  $\bigwedge^{\leq^{\mathrm{op}}}$ (i.e., pointwise suprema in $[0, +\infty]$) computed in
  $\nabla$: the family $f_n \in \nabla_L$ taking value $1$ on $(0, 1 - \frac{1}{2(n+1)}]$ and $0$
  on $(1 - \frac{1}{2(n+1)}, +\infty)$ has pointwise $\nabla$-infimum equal to $1$ on $(0, 1)$ and
  $0$ on $[1, +\infty)$, which fails left-continuity at $t = 1$.
- **Lean counterexample & sharp repair**:
  - `Papers.arxiv_2604_27588.exists_subset_isLeftContinuous_not_isLeftContinuous_sInf`
    (`Papers/arxiv_2604_27588/IsotoneQuantale.lean`): constructs the family $\{f_n\}_{n \in
    \mathbb{N}} \subseteq \nabla_L$ whose pointwise `sInf` in `Nabla` is not left-continuous.
  - `Papers.arxiv_2604_27588.NablaL.instCompleteLattice`,
    `Papers.arxiv_2604_27588.NablaL.instCompletelyDistribLattice`, and
    `Papers.arxiv_2604_27588.NablaL.toNabla_sInf` (`Papers/arxiv_2604_27588/IsotoneQuantale.lean`):
    show that $\nabla_L$ is a completely distributive value distributive lattice under the induced
    order $\leq^{\mathrm{op}}$, with pointwise `sSup`, `⊔`, `⊓`, `⊤`, and `⊥`, and arbitrary
    infima obtained by left-regularizing the pointwise infimum in $\nabla$.

---

### 5. Section 5, Proposition 5.5 (`arXiv:2604.27588v1`, `ModularQPM.tex` lines 864–909)

- **Source statement**: Both $(\nabla, \leq^{\mathrm{op}}, \oplus)$ and
  $(\nabla_L, \leq^{\mathrm{op}}, \oplus)$ are CI-value quantales, with the proof claiming for
  arbitrary $f \in \nabla$ that $(f \oplus \mathbf{0})(t) =
  \bigvee^{\leq^{\mathrm{op}}}_{r+s=t} f(r) = f(t)$ because $f$ is isotone.
- **Discrepancy**: Evaluating in $[0, +\infty]$, $(f \oplus \mathbf{0})(t) = \inf_{0 < r < t} f(r)
  = \widetilde{f}(t)$, which agrees with $f(t)$ for all $t > 0$ if and only if $f \in \nabla_L$.
  More strongly, $(\nabla, \oplus)$ admits no multiplicative identity whatsoever: any right unit
  $e \in \nabla$ would satisfy $\widetilde{e} = \mathbf{0} \oplus e = \mathbf{0}$, forcing
  $e = \mathbf{0}$ (since $e \le \widetilde{e}$ in $[0, +\infty]$), whereas $\mathbf{0}$ fails on
  any non-left-continuous step function. Thus $(\nabla, \leq^{\mathrm{op}}, \oplus)$ is a
  non-unital commutative value quantale rather than a CI-value quantale.
- **Lean counterexample & sharp repair**:
  - `Papers.arxiv_2604_27588.Nabla.mul_top`,
    `Papers.arxiv_2604_27588.Nabla.mul_top_eq_self_iff`,
    `Papers.arxiv_2604_27588.Nabla.stepOne_mul_top_ne`, and
    `Papers.arxiv_2604_27588.Nabla.not_exists_mul_unit`
    (`Papers/arxiv_2604_27588/IsotoneQuantale.lean`): establish $f \oplus \mathbf{0} =
    \widetilde{f}$, characterize $f \oplus \mathbf{0} = f$ by left-continuity, exhibit the
    non-left-continuous step function `stepOne` refuting unitality at $\mathbf{0}$, and prove no
    multiplicative unit exists in $\nabla$.
  - `Papers.arxiv_2604_27588.Nabla.instCommSemigroup`,
    `Papers.arxiv_2604_27588.Nabla.instIsQuantale`, and
    `Papers.arxiv_2604_27588.Nabla.instIsValueQuantale`
    (`Papers/arxiv_2604_27588/IsotoneQuantale.lean`): equip $\nabla$ with its exact structure of a
    commutative non-unital value quantale.
  - `Papers.arxiv_2604_27588.NablaL.instCommMonoid`,
    `Papers.arxiv_2604_27588.NablaL.instIsQuantale`,
    `Papers.arxiv_2604_27588.NablaL.instIsIntegralQuantale`, and
    `Papers.arxiv_2604_27588.NablaL.instIsValueQuantale`
    (`Papers/arxiv_2604_27588/IsotoneQuantale.lean`): confirm that the subquantale $\nabla_L$ is a
    genuine CI-value quantale with multiplicative identity $\mathbf{0} = \top$.

---

### 6. Section 5, Theorem 5.9 (`arXiv:2604.27588v1`, `ModularQPM.tex` lines 994–1011)

- **Source statement**: For every quasi-pseudometric modular space $(X, w)$,
  $\mathcal{T}(w) = \mathcal{T}(a_w)$, where $\mathcal{T}(a_w)$ is defined in Section 4
  (`ModularQPM.tex` lines 758–765, Proposition 4.6) as the
  topology having the Flagg open balls $\{B_{a_w}(x, r) : r \lhd^{\mathrm{op}} \mathbf{0},
  x \in X\}$ as a topological basis. Additionally, the proof applies Lemma 5.3 to
  $g \lhd^{\mathrm{op}} \mathbf{0}$ without handling $g = \boldsymbol{\infty} = \bot$.
- **Discrepancy**: Because $(\nabla, \leq^{\mathrm{op}}, \oplus)$ is non-unital, Flagg's
  interpolation theorem and open-ball basis theorem do not hold over $\nabla$. On the metric modular
  space `(NonOpenBallPt, nonOpenBallModular)` of Example 2.10, the modular ball
  $W_{1, 1/2}(x)$ equals the Flagg $\nabla$-open ball $B_{a_w}(x, f_{1, 1/2})$, so it belongs to
  the open-ball family and is open in the topology generated by $\nabla$-open balls, even though
  $W_{1, 1/2}(x)$ is not open in $\mathcal{T}(w)$. Consequently, the $\nabla$-open-ball topology
  can be strictly finer than $\mathcal{T}(w)$, and the $\nabla$-open-ball family need not form a
  topological basis for its generated topology (with $W_{1, 1/2}(x) \cap W_{1/2, 1/2}(y) = \{y\}$
  containing no $\nabla$-open ball around $y$). Moreover, in the converse inclusion, Lemma 5.3's
  characterization requires separating $g = \boldsymbol{\infty}$, where
  $B_{a_w}(x, \boldsymbol{\infty}) = X$.
- **Lean counterexample & sharp repair**:
  - `Papers.arxiv_2604_27588.nablaCat_topology_nonOpenBallModular_ne` and
    `Papers.arxiv_2604_27588.not_isTopologicalBasis_nablaCat_openBallFamily_nonOpenBallModular`
    (`Papers/arxiv_2604_27588/Equivalence.lean`): refute both topological equality for Flagg's
    generated topology over $\nabla$ and the basis property of the $\nabla$-open-ball family on
    the genuine metric modular space `nonOpenBallModular`.
  - `Papers.arxiv_2604_27588.modularTopology_eq_nablaCat_centeredBallTopology` and
    `Papers.arxiv_2604_27588.nablaCatToQPModN_topology_eq`
    (`Papers/arxiv_2604_27588/Equivalence.lean`): prove that for **every** quasi-pseudometric
    modular space $(X, w)$, $\mathcal{T}(w)$ coincides with the centered-ball topology
    `(nablaCatOfModular hw).centeredBallTopology` (`U` open iff every `x ∈ U` admits $r \lhd \top$
    with $B_{a_w}(x, r) \subseteq U$, handling $g = \bot$ explicitly in
    `exists_modularBall_subset_nablaCat_openBall`).
  - `Papers.arxiv_2604_27588.modularTopology_eq_nablaLCat_topology` and
    `Papers.arxiv_2604_27588.nablaLCatToLQPModN_topology_eq`
    (`Papers/arxiv_2604_27588/Equivalence.lean`): prove that over the genuine CI-value quantale
    $\nabla_L$, Flagg's open-ball family forms a topological basis and Flagg's open-ball topology
    coincides with $\mathcal{T}(w)$ for every left-continuous quasi-pseudometric modular space
    $(X, w)$.
