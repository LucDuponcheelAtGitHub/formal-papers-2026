# Density of Reliability Roots of Simple Graphs in the Unit Disk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Pjotr Buys, *Density of reliability roots of simple graphs in the unit disk* (`arXiv:2604.07541`, dated `2026-04-08`), proved in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Density of reliability roots of simple graphs in the unit disk*
- **Author(s)**: Pjotr Buys
- **Copyright**: Copyright © 2026 Pjotr Buys (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07541 (`arXiv:2604.07541v1`, 2026-04-08); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

All formalizable definitions, identities, lemmas, theorems, corollaries, Figure 1 graph constructions, and conditional open-problem reductions in `main.tex` (together with `cycle_bundle_fig.tex` and `cycle_K6_fig.tex`) are formalized in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`), building on genuine finite multigraphs (`Graph α β`), finite simple graphs (`SimpleGraph V`), integer reliability polynomials (`ℤ[X]`), and complex/real evaluations.

The following background remarks and informal/numerical elements are outside the formal scope:

1. **External background theorem (Bencs–Piombi–Regts dichotomy)**: Sections 1 and 4.2 cite Bencs, Piombi, and Regts (`arXiv:2512.11504`, Prop. 1.3), stating that either $\mathcal{Z}_{\mathrm{multi}}$ is bounded or $\overline{\mathcal{Z}_{\mathrm{multi}}} = \mathbb{C}$, as well as their boundary-neighborhood result on $\partial \mathbb{D}$. These external results are not formalized; Section 4.2's unconditional Möbius reduction (`closure Z_multi = ℂ → closure Z_simple = ℂ = closure Z_multi`) is proved directly without any unproved callback hypotheses.
2. **Historical/computational background citations in Section 1**: passing literature remarks (Royle–Sokal exterior roots, Brown–Mol larger roots, Brown–McMullin's $[\beta, 0]$ subinterval with $\beta \approx -0.5707$, Gilbert's $O(n^2 q^{3n/2})$ asymptotic remainder, and Omar's independent proof of real-axis density) are not formalized beyond the cited Brown–Colbourn real-root localization and Brown–DeGagné sign theorem at $q = -1$, both of which are proved in full.
3. **Informal measure question and Figure 2 plot**: Section 4.1's informal question regarding weak convergence of the zero-counting measures of $\mathrm{Rel}(K_n; \cdot)$ to the uniform measure on the unit circle, together with Figure 2's numerical scatter plot of the roots of $\mathrm{Rel}(K_{25}; q)$ (whose data file `roots_K25.csv` is not included in the preprint LaTeX source bundle), are not formalized.

## Structure & Source Correspondence

### Supporting Reliability Modules

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib.Combinatorics.Reliability.Defs` | All-terminal reliability `Graph.reliabilityPoly` / `Graph.reliability` and split reliability `Graph.splitReliabilityPoly` / `Graph.splitReliability`, ring/real/complex evaluations, and `Graph.Iso` invariance |
| `PaperLib.Combinatorics.Reliability.Basic` | Loop invariance for all-terminal and split reliability, evaluations at `0` and `1`, positivity on `[0, 1)` (and `(0, 1)` for `splitReliability`), `SimpleGraph` API, and closed forms for `K₁`, `K₂^{‖n}`, `K₂`, `P₃`, and finite trees (`Graph.IsTree`, `SimpleGraph.IsTree`) |
| `PaperLib.Combinatorics.Reliability.Substitution` | Two-terminal edge substitution `Graph.edgeSubst`, simplicity and connectedness criteria (including converse for `\|V(G)\| ≥ 2`), and general polynomial/ring/rational substitution formulas |
| `PaperLib.Combinatorics.Reliability.CycleGadget` | Cycle-gadget substitution formula `C_m[H(u, v)]` for `m = 1` (`Graph.bouquet`), `m = 2` (`Graph.banana`), and `m ≥ 3` (`SimpleGraph.cycleGraph`) |
| `PaperLib.Combinatorics.Reliability.RealRoots` | Single-edge and parallel-bundle deletion–contraction, Brown–Colbourn real-root localization (`[-1, 0) ∪ {1}`), Brown–DeGagné sign theorem at `q = -1`, `Graph.reliabilityRootSetMulti`, `SimpleGraph.reliabilityRootSetSimple`, and canonical open-problem predicates `SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk` (with `1 ≤ n ≤ 3` base cases) and `SimpleGraph.ReliabilityRootClosureSimpleEqMulti` |
| `PaperLib.Combinatorics.Reliability.Subdivision` | `P₃`-subdivision identity `G[P₃]`, Möbius root transport `q₀ ↦ q₀ / (2 - q₀)` from `Graph.reliabilityRootSetMulti` into `SimpleGraph.reliabilityRootSetSimple`, and unconditional density transfer |

### Paper Modules (`Papers.arxiv_2604_07541`)

| Source Location | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| Section 1.1 (`sec:splitrel`) | `PaperLib.Combinatorics.Reliability.Substitution` | `Graph.reliabilityPoly_edgeSubst`, `Graph.reliability_edgeSubst` |
| Section 2, `eq:Rn-rec2` | `CompleteGraph.lean` | `reliabilityPoly_completeGraph_rec`, `reliability_completeGraph_rec` |
| Section 2, `eq:Sn-rec` | `CompleteGraph.lean` | `splitReliabilityPoly_completeGraph_rec`, `splitReliability_completeGraph_rec`, `splitReliabilityPoly_completeGraph_eq`, `splitReliability_completeGraph_eq` |
| Section 2, `lem:anbn` (`eq:anbn`) | `CompleteGraph.lean` | `anbnSeqA`, `anbnSeqB`, `tendsto_anbnSeqA`, `tendsto_anbnSeqB` |
| Section 2, `lem:limKn2` | `CompleteGraph.lean` | `completeGraphSplitQuotPoly`, `splitReliability_completeGraph_div_eq`, `tendstoUniformlyOn_completeGraph_reliability_closedBall`, `_compact`, `tendstoUniformlyOn_completeGraph_splitReliability_div_closedBall`, `_compact` |
| Section 2, Corollary 2.3 | `CompleteGraph.lean` | `exists_completeGraph_real_root_Ioo_neg_one` |
| Section 3, `lem:rootslemma` | `RootsLemma.lean` | `rootsLemmaZeroSet`, `ball_subset_closure_rootsLemmaZeroSet`, `rootsLemma`, `closedBall_subset_closure_rootsLemmaZeroSet`, `real_Icc_subset_closure_rootsLemmaZeroSet`, `*_of_quotient` |
| Sections 1 & 3, `eq:rel-cycle`, `thm:main` | `Main.lean` | `cycleCompleteMultigraph`, `cycleCompleteSimple`, `reliabilityPoly_cycleCompleteSimple`, `reliability_cycleCompleteSimple`, `realReliabilityRootSetSimple`, `thmMain_complex`, `thmMain_real`, `thmMain` |
| Section 3, Remark 3.2 & Figure 1 | `Main.lean` | `cycleBundleMultigraph`, `reliabilityPoly_cycleBundleMultigraph`, `closedBall_subset_closure_reliabilityRootSetMulti`, `closure_realReliabilityRootSetMulti_eq`, `C_7[K_2^{‖5}]` & `C_7[K_6]` checks |
| Section 4.1 (`q:Kn-roots`) | `OpenProblems.lean` | `eventually_completeGraph_reliability_ne_zero_on_closedBall`, `SimpleGraph.completeGraphReliabilityRootsInUnitDisk_of_le_three`, `_iff_four_le`, `completeGraph_roots_approach_unitCircle_of_question4_1`, `completeGraph_roots_dist_unitCircle_lt_of_question4_1` |
| Section 4.2 (separation, real closure, `G[P₃]`, Möbius reduction) | `OpenProblems.lean` | `banana_even_connected`, `banana_even_reliability_neg_one`, `neg_one_mem_reliabilityRootSetMulti_sdiff_simple`, `closure_realReliabilityRootSetSimple_eq_multi`, `subdivide_pathThree_simple_connected`, `reliability_subdivide_pathThree`, `subdivision_mem_reliabilityRootSetSimple_of_mem_multi`, `closure_eq_univ_and_question4_2_of_closure_multi_eq_univ` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_07541'
lake exe axioms --module 'Papers.arxiv_2604_07541'
```

## Related formalizations

- **Pjotr5/ReliabilityRoots (Lean 4 formalization by Pjotr Buys)** ([https://github.com/Pjotr5/ReliabilityRoots](https://github.com/Pjotr5/ReliabilityRoots)) — Author's original Lean 4 formalization accompanying arXiv:2604.07541 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
