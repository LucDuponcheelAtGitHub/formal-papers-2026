# Topologically Valued Transition Structures (`arXiv:2604.14031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Matthew Collinson**, *"Topologically valued transition structures"*,
`arXiv:2604.14031v1` (`2026-04-15`, `math.CT`).

## Formalization Notes

The notes below record statement discrepancies and minor typographical notes encountered while
formalizing **Matthew Collinson**, *"Topologically valued transition structures"*,
`arXiv:2604.14031v1` (`Topsy-paper.tex`).

---

### 1. Surjectivity of Plot Valuations vs. Garden Harvests and Non-Surjective Plot Examples

#### Source Locations (`arXiv:2604.14031v1`, `Topsy-paper.tex`)

- **Section 2.1, Definition of topologically valued transition structure / plot** (lines 449–469):
  requires the valuation map $\sigma : \mathbb{S} \to S$ of a plot $\mathfrak{S} = (\mathbb{S},
  \sigma, S)$ to be surjective. (As noted in the paper's Acknowledgement on line 148, valuation
  surjectivity was added to a circa 2006 draft specifically for the remark in the proof of Theorem
  `item-220-j` on line 862 that $\langle\sigma\rangle(\emptyset) \subseteq \emptyset$, even though
  $\langle A \rangle(\bot) = \bot$ is not part of the definition of a bed on lines 351–370.)
- **Section 2.1, Example (4)** (lines 520–527): presents $(\mathbb{N}, \le)$ valued in Euclidean
  $\mathbb{R}$ via the canonical inclusion $\mathbb{N} \hookrightarrow \mathbb{R}$ as an example of
  a plot.
- **Section 4.1, Definition `item-240-e`** (lines 1225–1232), **Section 4.2, Definition** (lines
  1420–1429), and **Section 4.3, Theorem** (lines 1506–1515): define $\mathcal{F}\mathfrak{A} =
  (\mathbb{S}, \mathrm{proj}, S)$ for an arbitrary garden $\mathfrak{A} = (A, \alpha, S) \in
  \mathbf{Grdn}$ as a plot (and $\mathcal{F} : \mathbf{Grdn} \to \mathbf{Plot}^{(\ell)}$ as a
  contravariant functor), where $\mathbb{S} \subseteq \mathbb{F}$ is the largest healthy set of
  flowers and $\mathrm{proj}(p, a, F) = p$.

#### Note

1. **Harvest projection $\mathrm{proj} : \mathbb{S} \to S$ need not be surjective**: For a general
   garden $\mathfrak{A} = (A, \alpha, S)$ satisfying every standing assumption of Section 3.1 ($A$ a
   bed, $S$ a topological space, $\alpha : A \to \mathcal{O}S$ a surjective frame morphism), the
   maximum healthy flower set $\mathbb{S}$ can be empty over a nonempty space $S$, so
   $\mathrm{proj} : \mathbb{S} \to S$ fails to be surjective. This occurs even when $S$ is a
   nonempty $T_1$ space, $A = \mathcal{O}S$, $\alpha = \mathrm{id}_{\mathcal{O}S}$,
   $\langle A \rangle(\emptyset) = \emptyset$, and $\langle A \rangle$ preserves arbitrary joins:
   - **Spatial $T_1$ witness (`Garden.cofiniteNatErratumGarden`)**: Take $S = \mathbb{N}$ with the
     cofinite topology (`CofiniteTopology ℕ`), $A = \mathcal{O}S$, $\alpha = \mathrm{id}$,
     $[A](U) = U$, $\langle A \rangle(\emptyset) = \emptyset$, and $\langle A \rangle(U) = S$ for
     every nonempty open $U \neq \emptyset$. Because cofinite $\mathbb{N}$ is hyperconnected
     (`IrreducibleSpace`), any two nonempty opens meet, so $([A], \langle A \rangle)$ satisfies the
     companion inequality $[A](U) \cap \langle A \rangle(V) \subseteq \langle A \rangle(U \cap V)$.
     For every flower $(p, a, F) \in \mathbb{F}$ (`Garden.nonempty_flower_cofiniteNatErratumGarden`),
     $p \notin \langle A \rangle(a)$ forces $a = \emptyset$, while $[A] = \mathrm{id}$ forces
     $\nabla(p) \subseteq F$. In a $T_1$ space, $\nabla(p) \subseteq \nabla(q)$ implies $q = p$;
     hence $(p, \emptyset, F)$ can only transition to flowers rooted at $p$. Applying
     $(-)$-healthiness to the open set $\mathbb{N} \setminus \{p\} \not\subseteq \emptyset$
     requires a transition to $(q, b, G)$ with $q \in \mathbb{N} \setminus \{p\}$, a contradiction.
     Thus $\mathbb{S} = \emptyset$ (`Garden.instIsEmptyHealthyFlowerCofiniteNatErratumGarden`), and
     $\mathrm{proj} : \emptyset \to \mathbb{N}$ is not surjective.
   - **Finite three-element chain witness (`Garden.fin3ErratumGarden`)**: Take $S = \{*\}$
     (`PUnit`), $A = \{0 < 1 < 2\}$ (`Fin 3`), $[A] = \mathrm{id}$, $\langle A \rangle(0) = 0$,
     $\langle A \rangle(1) = \langle A \rangle(2) = 2$, and surjective frame cover $\alpha(0) =
     \alpha(1) = \emptyset$, $\alpha(2) = S$. Every flower $(*, a, F)$ must have $a = 0$, and
     $(-)$-healthiness at $1 \not\le 0$ requires a transition target with $* \in \alpha(1) =
     \emptyset$, so again $\mathbb{S} = \emptyset$
     (`Garden.instIsEmptyHealthyFlowerFin3ErratumGarden`).
2. **Inclusion $\mathbb{N} \hookrightarrow \mathbb{R}$ in Example (4)**: The valuation
   $\mathrm{Nat.cast} : \mathbb{N} \to \mathbb{R}$ is not surjective
   (`Plot.not_isSurjective_natInRealPlot`), and its lifted diamond operator satisfies
   $\langle\sigma\rangle(\emptyset) \neq \emptyset$ (`Plot.natInRealPlot_diaLift_bot_ne_bot`),
   illustrating that $\langle\sigma\rangle(\bot) = \bot$ holds if and only if $\sigma$ has dense
   range (`Plot.diaLift_bot_eq_bot_iff_denseRange`).

#### Counterexamples & Amended Statements in Lean

- **Counterexamples**:
  - `Garden.cofiniteNatErratumGarden`, `Garden.cofiniteNatErratumGarden_dia_bot`,
    `Garden.nonempty_flower_cofiniteNatErratumGarden`,
    `Garden.instIsEmptyHealthyFlowerCofiniteNatErratumGarden`,
    `Garden.not_surjective_harvestVal_cofiniteNatErratumGarden` (`Papers/arxiv_2604_14031/Gardens.lean`),
    and `Garden.not_isSurjective_harvestPlot_cofiniteNatErratumGarden`
    (`Papers/arxiv_2604_14031/Functors.lean`).
  - `Garden.fin3ErratumGarden`, `Garden.fin3ErratumGarden_dia_bot`,
    `Garden.nonempty_flower_fin3ErratumGarden`,
    `Garden.instIsEmptyHealthyFlowerFin3ErratumGarden`,
    `Garden.not_surjective_harvestVal_fin3ErratumGarden` (`Papers/arxiv_2604_14031/Gardens.lean`),
    and `Garden.not_isSurjective_harvestPlot_fin3ErratumGarden`
    (`Papers/arxiv_2604_14031/Functors.lean`).
  - `Plot.natInRealPlot`, `Plot.not_isSurjective_natInRealPlot`, and
    `Plot.natInRealPlot_diaLift_bot_ne_bot` (`Papers/arxiv_2604_14031/Plots.lean`).
- **Amended statements**:
  1. Defining `Plot` without requiring $\sigma$ to be surjective (matching the original 2006 draft)
     allows Theorem `item-220-j` (`Plot.opensBed`, `Plot.valPreimageBedHom`), the contravariant
     functors $\mathcal{G}$ (`plotToGrdn`) and $\mathcal{F}$ (`grdnOpToPlot`), and the idempotent
     contravariant adjunctions (`plotGrdnAdjunction`, `grdnPlotAdjunction`,
     `instIsIdempotentPlotGrdnAdjunction`, `instIsIdempotentGrdnPlotAdjunction` in
     `Papers/arxiv_2604_14031/Adjunction.lean`) to hold unconditionally for every garden in
     `Garden`.
  2. Retaining valuation surjectivity via `Plot.IsSurjective` and `SurjPlotL`, we prove
     `Plot.IsSurjective.diaLift_bot`, show via the geometric unit that $\mathcal{G}\mathfrak{S}$
     always has a surjective harvest whenever $\mathfrak{S}$ is surjective
     (`Plot.IsSurjective.hasSurjectiveHarvest_toGarden`), and establish the restricted idempotent
     contravariant adjunctions `surjPlotGrdnAdjunction: surjPlotToSurjGrdn ⊣
     surjGrdnOpToSurjPlot` and `surjGrdnPlotAdjunction` on `SurjPlotL` and `SurjGarden`.

---

### 2. Minor Notation Notes in Section 2.1 Examples (2)–(3)

- In **Section 2.1, Example (2)** (`Topsy-paper.tex`, line 506), the canonical modal relation on
  prime filters $P, Q \in \mathrm{spec}(B)$ of a Boolean algebra $B$ with unary operator $\Box$ is
  printed as $\{\Box b \mid b \in B\} \subseteq Q$ (independent of $P$) in place of the standard
  canonical relation $\{b \in B \mid \Box b \in P\} \subseteq Q$; `BooleanAlgebra.canonicalPlot` in
  `Papers/arxiv_2604_14031/Plots.lean` formalizes $\{b \in B \mid \Box b \in P\} \subseteq Q$.
- In **Section 2.1, Example (3)** (`Topsy-paper.tex`, lines 512–518), a two-node structure with a
  single strict edge $P \to Q$ is described alongside the reflexive specialization preorder
  $\sqsubseteq$ on the Sierpinski space; `Papers/arxiv_2604_14031/Plots.lean` provides both the
  single-edge flat plot `Plot.sierpinskiSingleEdgePlot` (used in Section 2.2, lines 751–760) and
  the full specialization-order flat plot `Plot.sierpinskiSpecPlot`.

## Source & Attribution

- **Title**: *Topologically valued transition structures*
- **Author**: Matthew Collinson (School of Natural and Computing Sciences, University of Aberdeen;
  the preprint's Acknowledgement notes that the paper was produced through joint work with the late
  Harold Simmons based on a circa 2006 draft)
- **Copyright**: Copyright © 2026 Matthew Collinson (retained under the source license)
- **Source**: [https://arxiv.org/abs/2604.14031v1](https://arxiv.org/abs/2604.14031v1), formalized
  version `arXiv:2604.14031v1` (`2026-04-15`, `math.CT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed "as-is" and without warranties of any
  kind, as set forth in Section 5 of the `CC BY 4.0` legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2604_14031.lean` and
  `Papers/arxiv_2604_14031/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the `arXiv:2604.14031v1` LaTeX preprint by translating and
  verifying its mathematical definitions, examples, lemmas, and theorems in Lean 4 (including
  repaired statement variants documented in `## Formalization Notes`). No endorsement by, or affiliation with,
  the original author or copyright holder is implied.

## Scope & Foundations

Every formalizable definition, example, lemma, and theorem across Sections 1–5 of
`arXiv:2604.14031v1` is formalized and proved in **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.
All declarations are enclosed in `namespace Papers.arxiv_2604_14031`.

As documented in `## Formalization Notes`, Section 2.1 of `arXiv:2604.14031v1` adds a valuation-surjectivity
clause to the definition of a plot (used only for the side remark
$\langle\sigma\rangle(\emptyset) \subseteq \emptyset$ in Section 2.3), under which the harvest
$\mathcal{F}\mathfrak{A}$ of an arbitrary garden in Section 4 (as well as Example (4) of Section
2.1, $\mathbb{N} \hookrightarrow \mathbb{R}$) need not be a plot. Both mathematical formulations
are formalized in full:

1. **Unrestricted valuations (`Plot`, `PlotL`, `Garden`)**: omitting surjectivity from `Plot`
   restores the full contravariant functors $\mathcal{G}: \mathbf{Plot}^{(\ell)} \to
   \mathbf{Grdn}^{\mathrm{op}}$ (`plotToGrdn`) and $\mathcal{F}: \mathbf{Grdn}^{\mathrm{op}} \to
   \mathbf{Plot}^{(\ell)}$ (`grdnOpToPlot`) and their idempotent contravariant adjunctions
   (`plotGrdnAdjunction`, `grdnPlotAdjunction`) across all gardens.
2. **Surjective valuations (`Plot.IsSurjective`, `SurjPlotL`, `SurjGarden`)**: keeping Section
   2.1's surjectivity requirement (`SurjPlotL`), we prove $\langle\sigma\rangle(\bot) = \bot$
   (`Plot.IsSurjective.diaLift_bot`), show that $\mathcal{G}$ carries every surjective plot into
   `SurjGarden` (`Plot.IsSurjective.hasSurjectiveHarvest_toGarden`), and establish the restricted
   idempotent contravariant adjunctions (`surjPlotGrdnAdjunction`, `surjGrdnPlotAdjunction`).

## Section-to-Module Mapping

| Paper section | Module | Main formalized contents |
|:--- |:--- |:--- |
| Section 1 (relational & topological preliminaries) | `Papers/arxiv_2604_14031/Transitions.lean` | `TransitionStructure`, `TransitionHom`, `TransitionHom.IsSimulation` (with `SetRel.IsBoundedMorphism` bridges), `SimTransitionStructure`, `TransitionStructure.boxOp` / `diaOp`, complete intersection/union characterization (`exists_rel_boxOp_diaOp_iff`), `TopologicalSpace.SpecLe`, `specSaturation` (`= nhdsKer`), `lensClosure`, and `IsLens` |
| Section 1 (frame filters, beds & bed morphisms) | `Papers/arxiv_2604_14031/Beds.lean` | `Order.PFilter.ofFramePred`, `comapFrameHom`, `mapSurjective`, Galois insertion `giMapSurjective`, `Order.IsBoxOperator`, `Order.IsCompanionDia`, `Bed`, extremal operators & Boolean non-uniqueness (`exists_distinct_companionDia_boolean`, `exists_distinct_box_for_companionDia_boolean`), `BedHom`, and `Category Bed` |
| Section 2.1, 2.2 (core), & 2.3 | `Papers/arxiv_2604_14031/Plots.lean` | `TransitionStructure.powerSetBed`, `Plot`, `Plot.IsSurjective`, `SurjPlot`, `Plot.flat`, `BooleanAlgebra.canonicalPlot`, Sierpinski & real/natural order plots, `PlotHom`, `IsLentile` $\leftrightarrow$ `IsUpLentile ∧ IsClosureLentile`, `PlotL`, `SurjPlotL`, spatial fibres `PlotFibre` / `PlotLFibre`, `Plot.boxLift`, `Plot.diaLift`, `Plot.opensBed`, `Plot.valPreimageBedHom`, and `diaLift_bot_eq_bot_iff_denseRange` |
| Section 2.2 (examples) | `Papers/arxiv_2604_14031/PlotExamples.lean` | Simulations $\Rightarrow$ lentile, flat discrete / indiscrete / upper-set Alexandroff / $T_1$ / Euclidean $\mathbb{R}$ (via Intermediate Value Theorem) characterizations, Sierpinski non-lentile homeomorphism, mutual-morphism lentile homeomorphisms, and surjective non-simulation fibred lentile map |
| Sections 3.1–3.2, 4.1–4.2, & 5.3 (closure fixed points) | `Papers/arxiv_2604_14031/Gardens.lean` | `Garden`, localic point-space garden `Bed.pointGarden` (`Locale.PT`), `GardenHom`, `Category Garden`, `GardenFibre`, `nbhdFilter`, `boxFilter`, `diaSet`, `Garden.Flower`, `flowerRel`, `IsHealthySet`, `HealthyFlower`, `harvestNodes`, flower/harvest functoriality (`GardenHom.harvestNodeHom`), closure fixed points `coverClosure_stalk_eq` & `filterClosure_bloom_eq`, and empty-harvest witnesses `cofiniteNatErratumGarden` & `fin3ErratumGarden` |
| Sections 3.3 & 4.3 | `Papers/arxiv_2604_14031/Functors.lean` | `Plot.toGarden`, `PlotHom.IsLentile.toGardenHom`, contravariant functor $\mathcal{G}$ (`plotToGrdn`, `plotOpToGrdn`), `Garden.harvestPlot`, lentility `GardenHom.isLentile_harvestPlotHom`, contravariant functor $\mathcal{F}$ (`grdnOpToPlot`, `grdnToPlotOp`), fibred functors, and `SurjGarden` / `surjGrdnOpToSurjPlot` |
| Section 5 | `Papers/arxiv_2604_14031/Adjunction.lean` | Algebraic unit $\Game$ (`Garden.algUnit`, `algUnitNatTrans`), geometric unit $\Finv$ (`Plot.nodeStalk`, `Plot.nodeBloom`, `PlotL.geomUnit`, `geomUnitNatTrans`), transposed-unit isomorphism `Garden.harvestAlgUnitIso`, strict garden equality `Plot.toGarden_harvestPlot_eq` & `Plot.toGardenGeomUnitIso`, idempotent contravariant adjunctions `plotGrdnAdjunction`, `grdnPlotAdjunction`, `surjPlotGrdnAdjunction`, `surjGrdnPlotAdjunction`, `plotLFibreGrdnFibreAdjunction` (`CategoryTheory.Adjunction.IsIdempotent`), and non-flat Sierpinski witness `Plot.nonFlatSierpinskiPlot` |
| Umbrella | `Papers/arxiv_2604_14031.lean` | Public re-export of all modules above |

## Verification

Build, lint, and audit the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2604_14031
```
