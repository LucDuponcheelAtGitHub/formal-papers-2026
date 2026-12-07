# Formalization of `arXiv:2608.17868`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source audited: Hridoyananda Saikia, *"Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture"* (`arXiv:2608.17868`, `main.tex`, dated 2026-08-18).

None.

## Source & Attribution

- **Title**: *Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture*
- **Author(s)**: Hridoyananda Saikia
- **Copyright**: Copyright © 2026 Hridoyananda Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17868 (`arXiv:2608.17868v1`); arXiv math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, propositions, lemmas, theorems, and corollaries compiled in `main.tex` (up to `\end{document}`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

- **Scope notes**:
  - Remark 4.8 is explanatory commentary summarizing Proposition 4.6 as a state-space amendment of Arveson's hyperrigidity conjecture and contains no separate formal theorem.
  - Section 5.1 concludes with an **Open Question** asking whether the strong dilation relation $\preceq_{\mathrm{S}}$ and the integral subdivision relation $\preceq_{\mathrm{ISD}}$ can differ or admit different maximal states in non-multiplicity-free settings; this open question is neither assumed nor asserted.
  - Each formalization module also includes a concrete non-vacuity witness on explicit $C^*$-algebras and operator subsystems (`OperatorSubsystem.toeplitzFinTwo`, $\mathbb{C} \times \mathbb{C}$, and $\mathrm{span}_{\mathbb{C}}\{1, t\} \subseteq C([0, 1], \mathbb{C})$).

## Module Map

All paper declarations live in `namespace Papers.arxiv_2608_17868` and are re-exported by [`Papers/arxiv_2608_17868.lean`](Papers/arxiv_2608_17868/):

- [`DilationOrder.lean`](Papers/arxiv_2608_17868/DilationOrder.lean) (§2.1): GNS representation helpers, state representations (`IsStateRep`), UEP (`HasUEP`), UTEP (`HasUTEP`), boundary representations (`IsBoundaryRep`), representation-independence of the dilation order (`DilationLe`, Proposition 2.1), partial-order properties, characterization of $\preceq_{\mathrm{D}}$-maximality via UEP (Theorem 2.3), and a concrete Toeplitz $M_2(\mathbb{C})$ witness.
- [`StrongDilation.lean`](Papers/arxiv_2608_17868/StrongDilation.lean) (§3): strong dilation relation (`StrongDilationLe`), reflexivity, domination of `DilationLe`, antisymmetry, direct-sum preservation of UTEP (Proposition 3.2), characterization of $\preceq_{\mathrm{S}}$-maximality via UTEP (Theorem A / Theorem 3.3), pure-state maximality equivalences (Proposition 3.4), and a concrete Toeplitz witness.
- [`IntegralSubdivision.lean`](Papers/arxiv_2608_17868/IntegralSubdivision.lean) (§4): Borel measurable space and second-countability on `TauCeti.stateSpace A` (`stateSpaceBorel`, `secondCountableTopology_stateSpace`), measure barycenters (`stateBarycenter`), and the integral subdivision relation (`IntegralSubdivisionLe`) with reflexivity, implication to `DilationLe`, and antisymmetry.
- [`BarycentricLifting.lean`](Papers/arxiv_2608_17868/BarycentricLifting.lean) (§4): finite convex subdivision lifting into normal vector states on the GNS von Neumann algebra (Lemma 4.2) and Borel barycentric lifting of probability measures on the state space via refining finite Borel partitions and Doob's martingale convergence theorem (Lemma 4.3).
- [`RigidityAmendment.lean`](Papers/arxiv_2608_17868/RigidityAmendment.lean) (§4): implication chain $\preceq_{\mathrm{S}} \implies \preceq_{\mathrm{ISD}} \implies \preceq_{\mathrm{D}}$ (Theorem B / Theorem 4.4), maximality comparison (Corollary 4.5), Choquet-theoretic passage from pure-state $\preceq_{\mathrm{D}}$-maximality to global $\preceq_{\mathrm{ISD}}$-maximality (Proposition 4.6), the Clouâtre–Thompson amended hyperrigidity equivalence between boundary representations and UTEP (Corollary 4.7), and a Toeplitz witness.
- [`MultiplicityFree.lean`](Papers/arxiv_2608_17868/MultiplicityFree.lean) (§5.1): multiplicity-free representations (`IsMultiplicityFree`), finite commuting projections lifting lemma (Lemma 5.1), equivalence $\preceq_{\mathrm{S}} \iff \preceq_{\mathrm{ISD}}$ and maximality equivalence in the multiplicity-free and separable commutative cases (Theorem 5.2, Corollaries 5.3–5.4), and a non-pure mixed-state witness on $\mathbb{C} \times \mathbb{C}$.
- [`CommutativeGNS.lean`](Papers/arxiv_2608_17868/CommutativeGNS.lean) (§2.3, §5.2): Riesz–Markov–Kakutani correspondence between regular Borel probability measures and states on $C(X, \mathbb{C})$ (`measureState`), unitary equivalence between the GNS representation of $\mu$ and multiplication operators on $L^2(X, \mu)$ (`multRep`, `multRepGnsEquiv`), bicommutant identification $\pi_\mu(C(X))'' = L^\infty(X, \mu)$ (`mem_vonNeumannAlgebra_multRep_iff`), and $L^\infty$-valued UCP characterization of strong dilation.
- [`CommutativeChoquet.lean`](Papers/arxiv_2608_17868/CommutativeChoquet.lean) (§2.3, §5.2): classical Choquet order (`ClassicalChoquetLe`), measure strong dilation order (`MeasureStrongDilationLe`), equivalence with Cartier–Fell–Meyer barycentric Markov kernels (Theorem 2.5), state-space evaluation map (`stateEvalMap`), max-stable cone characterization (`maxStableCone_eq_closure_convex_comp`, Proposition 5.5), abstract Choquet order (`AbstractChoquetLe`), four-way characterization combining abstract Choquet order, strong dilation, integral subdivision, and Markov kernel disintegration (Theorem C / Theorem 5.7), and a unit-interval witness.

## Supporting Reusable Library Modules

Paper-independent operator-algebraic and probabilistic prerequisites added under `PaperLib/` (all proved under standard Lean axioms):

- `PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration`: spectral projection generation (`VonNeumannAlgebra.mem_closure_span_starProjection`), orthogonal projection partitions, commutant commutativity for cyclic commutative $C^*$-representations, and direct-sum central cover lifting.
- `PaperLib.Probability.ConvexOrder.CartierFellMeyer`: uniform epigraph Hahn–Banach approximation, weak-$\star$ real-part representation, compact convex barycenters and Jensen's inequality, and the Cartier–Fell–Meyer / Davidson–Kennedy dilation kernel disintegration theorem.
- `PaperLib.Probability.Martingale.PartitionDisintegration`: refining Borel partitions with vanishing mesh (`ProbabilityTheory.borelMeshSequence`) and martingale lifting of $L^\infty$-valued positive unital maps to measurable state fields.
