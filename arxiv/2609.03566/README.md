# Formalization of `arXiv:2609.03566`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Imran Anwar, Mughees Ghayas, Azhar Javed, *Cohen--Macaulayness of
$\mathrm{Inc}(\mathbb{N})$-Invariant Chains of Edge Ideals*, `arXiv:2609.03566`
(`Paper_II.tex`, dated 2026-09-03).

### Note

None. Every compiled theorem, proposition, lemma, and corollary in
`Paper_II.tex` was verified mathematically true as stated and
formalized unconditionally over an arbitrary field `k` under standard Lean axioms.

### Informal Proof Notes

1. **Lemma `\label{lem:noedge}` (`Paper_II.tex`, lines 737–762)**: The statement is valid as
   written. In the informal proof, assuming $x_i x_j \in I_{n+r}$ is written as choosing $\pi$ with
   $\pi(x_i x_{i+1}) = x_i x_j$; more generally, $x_i x_j$ could be the image of an arbitrary
   consecutive generator $x_a x_{a+1}$ with $1 \le a \le i$ (since $\pi(a) = i$ forces $a \le i$).
   In that general case $\pi(n) \ge j + (n - (a + 1)) \ge j + (n - i - 1) > n + r$ still yields
   the same contradiction, and the Lean formalization proves the full statement cleanly via the
   general order-embedding room-counting characterization (`exists_orderEmbedding_pair_iff`).
2. **Lemma `\label{lem:Kn-CM}` (`Paper_II.tex`, lines 1290–1301)**: Stated for $n \ge 1$; the
   formalization proves `isCohenMacaulay_edgeIdeal_completeGraph` for all $n : \mathbb{N}$
   (including $n = 0$, where the edge ring is the field $k$ itself), strictly generalizing the
   stated hypothesis.
3. **Unmixedness convention (Definition, lines 425–428; Propositions `\label{L_n^cheight}` and
   `\label{prop:Cnc-height}`)**: The paper defines an ideal to be *unmixed* when all associated
   primes have the same height. The formalization captures this stronger notion via
   `Ideal.IsHeightUnmixed (n - 2)` (which asserts both absence of embedded primes and that every
   associated prime has height $n - 2$).

## Source & Attribution

- **Title**: *Cohen--Macaulayness of $\mathrm{Inc}(\mathbb{N})$-Invariant Chains of Edge Ideals*
- **Author(s)**: Imran Anwar, Mughees Ghayas, Azhar Javed
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.03566 (`arXiv:2609.03566v1`); arXiv math.AC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all original definitions, lemmas, propositions, theorems, corollaries,
conjecture statements, and concrete examples** of `Paper_II.tex`
(dated 2026-09-03), together with every background result invoked in its proofs, proved
**unconditionally over an arbitrary field `k` under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero extra axioms or megatheorems.

- **Uninvoked background result**: Recalled Section 2 Theorem `\label{thm:reisner}` (Reisner's
  criterion) is not formalized; as explicitly noted in `Paper_II.tex` (lines 455–456), it is not
  invoked in any proof of the paper. Instead, the paper uses Proposition `\label{prop:shell-cm}`
  (shellability implies Cohen–Macaulayness, and a pure $1$-dimensional simplicial complex is
  shellable iff it is connected), which is proved directly under standard Lean axioms in
  `PaperLib.RingTheory.StanleyReisner.ShellableCM` and
  `PaperLib.RingTheory.StanleyReisner.CohenMacaulay`.
- Open Conjecture `\label{conj:Cn-full-CM}` is formalized as a `Prop` predicate
  (`Papers.arxiv_2609_03566.cycleIncCohenMacaulayConjecture`); in addition, the sufficiency
  direction ($r \ge \lfloor (n - 4) / 2 \rfloor$, $r \ne n - 4$), the antipodal-matching
  disconnection at $r = n - 4$, and the $n = 9$ table checks are proved unconditionally.

## Mathematical Architecture

All declarations for this paper live inside `namespace Papers.arxiv_2609_03566` and are stated
on canonical mathematical types:

- Polynomial rings $R_n = k[x_1, \dots, x_n]$: `MvPolynomial (Fin n) k`
- Simple graphs on $[n]$: `SimpleGraph.pathGraph n` ($L_n$), `(SimpleGraph.pathGraph n)ᶜ` ($L_n^c$),
  `(⊤ : SimpleGraph (Fin n))` ($K_n$), `SimpleGraph.cycleGraph n` ($C_n$), and
  `(SimpleGraph.cycleGraph n)ᶜ` ($C_n^c$)
- Edge ideals, edge rings, and independence complexes: `SimpleGraph.edgeIdeal`, `SimpleGraph.EdgeRing`,
  `SimpleGraph.indepComplex`
- Krull dimension, height, height-unmixedness, and Cohen–Macaulayness: `ringKrullDim`,
  `Ideal.height`, `Ideal.IsHeightUnmixed`, `TauCeti.Ring.IsCohenMacaulay`
- Morphisms of $\mathrm{Inc}(\mathbb{N})$: `Fin n ↪o Fin m` (`OrderEmbedding`) acting on
  `MvPolynomial` via `MvPolynomial.rename`

Reusable Stanley–Reisner commutative algebra results proved under standard Lean axioms:

- `PaperLib/RingTheory/StanleyReisner/ShellableCM.lean`: height of coordinate prime ideals
  (`MvPolynomial.height_coordVarIdeal`) and Mayer–Vietoris proof that every shellable simplicial
  complex has a Cohen–Macaulay Stanley–Reisner ring over any field
  (`AbstractSimplicialComplex.IsShellable.isCohenMacaulay_stanleyReisnerRing`).
- `PaperLib/RingTheory/StanleyReisner/CohenMacaulay.lean`: heights of graph edge ideals
  (`SimpleGraph.height_edgeIdeal`), purity/unmixedness of Cohen–Macaulay face and edge rings
  (`SimpleGraph.card_eq_of_isCohenMacaulay_edgeRing`,
  `SimpleGraph.isHeightUnmixed_edgeIdeal_of_forall_maximal_isIndepSet`), and the $1$-dimensional
  shellability–connectedness equivalence (`AbstractSimplicialComplex.isShellable_one_iff_connected`,
  `SimpleGraph.isCohenMacaulay_edgeRing_of_indepComplex`).

## Source Correspondence

| Source item (`Paper_II.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Def. `\label{def:incaction}` & Remark (L505–514) | `incIdealAction`, `IsIncInvariantChain`, `incGraphAction`, `incIdealAction_edgeIdeal` | `Defs.lean` |
| Eq. `\label{eq:height-vc}` | `SimpleGraph.height_edgeIdeal`, `SimpleGraph.ringKrullDim_edgeRing`, `SimpleGraph.height_edgeIdeal_add_ringKrullDim_edgeRing` | `PaperLib` (`CohenMacaulay`, `EdgeRingDim`) |
| Prop. `\label{prop:shell-cm}` | `AbstractSimplicialComplex.IsShellable.isCohenMacaulay_stanleyReisnerRing`, `AbstractSimplicialComplex.isShellable_one_iff_connected`, `SimpleGraph.isCohenMacaulay_edgeRing_of_indepComplex` | `PaperLib` (`ShellableCM`, `CohenMacaulay`) |
| Lemma `\label{I_n+r}` | `incIdealAction_pathGraph_eq_span`, `incGraphAction_pathGraph_adj_iff` | `LineGraph.lean` |
| Example (L631–732, $n = 6, r = 2$) | `incGraphAction_pathGraph_six_two_edge_count` | `LineGraph.lean` |
| Lemma `\label{lem:noedge}` | `mul_X_not_mem_incIdealAction_pathGraph` | `LineGraph.lean` |
| Cor. `\label{cor:complement}` | `compl_incGraphAction_pathGraph_adj_iff`, `compl_incGraphAction_pathGraph_adj_iff_dist` | `LineGraph.lean` |
| Prop. `\label{heightn-2}` | `height_incIdealAction_pathGraph`, `ringKrullDim_quotient_incIdealAction_pathGraph` | `LineGraph.lean` |
| Theorem `\label{L_n is CM}` | `isCohenMacaulay_incIdealAction_pathGraph_iff` | `LineGraph.lean` |
| Remark (L1045–1055, $n = 8, r = 1$) | `denseFacet_sparseFacet_eight_one_card` | `LineGraph.lean` |
| Lemma `\label{lema:Lnc-generators}` | `incIdealAction_pathGraph_compl_eq`, `incIdealAction_pathGraph_compl_eq_span`, `isIncInvariantChain_pathGraph_compl` | `LineComplGraph.lean` |
| Prop. `\label{L_n^cheight}` | `height_edgeIdeal_pathGraph_compl`, `isHeightUnmixed_edgeIdeal_pathGraph_compl` | `LineComplGraph.lean` |
| Theorem `\label{thm:Lnc-CM}` | `isCohenMacaulay_incIdealAction_pathGraph_compl` | `LineComplGraph.lean` |
| Lemma `\label{lem:Kn-generators}` | `incIdealAction_completeGraph_eq`, `isIncInvariantChain_completeGraph` | `CompleteAndCycleGraphs.lean` |
| Lemma `\label{lem:Kn-CM}` | `isCohenMacaulay_edgeIdeal_completeGraph` | `CompleteAndCycleGraphs.lean` |
| Lemma `\label{prop:Cn-generators}` | `incIdealAction_cycleGraph_eq_completeGraph`, `incGraphAction_cycleGraph_adj_iff` | `CompleteAndCycleGraphs.lean` |
| Theorem `\label{Cn-CM}` | `isCohenMacaulay_incIdealAction_cycleGraph` | `CompleteAndCycleGraphs.lean` |
| Conjecture `\label{conj:Cn-full-CM}` & Example (L1387–1435) | `cycleIncCohenMacaulayConjecture`, `compl_incGraphAction_cycleGraph_antipodal`, `not_preconnected_compl_incGraphAction_cycleGraph`, `isCohenMacaulay_incIdealAction_cycleGraph_of_ge_half`, `compl_incGraphAction_cycleGraph_nine_five_adj_iff`, `isCohenMacaulay_incIdealAction_cycleGraph_nine`, `not_isCohenMacaulay_incIdealAction_cycleGraph_nine_zero`, `not_isCohenMacaulay_incIdealAction_cycleGraph_nine_one` | `CompleteAndCycleGraphs.lean` |
| Lemma `\label{lem:Cnc-generators}` | `incIdealAction_cycleGraph_compl_eq`, `isIncInvariantChain_cycleGraph_compl` | `CycleComplGraph.lean` |
| Prop. `\label{prop:Cnc-height}` | `height_edgeIdeal_cycleGraph_compl`, `isHeightUnmixed_edgeIdeal_cycleGraph_compl` | `CycleComplGraph.lean` |
| Theorem `\label{thm:Cnc-CM}` | `isCohenMacaulay_incIdealAction_cycleGraph_compl` | `CycleComplGraph.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_03566'
```
