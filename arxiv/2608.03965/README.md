# Asymptotically Attaining the Moore Bound

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wouter Cames van Batenburg and Samuel Korsky, *Asymptotically attaining the Moore bound* (`arXiv:2608.03965v1`).

## Source & Attribution

- **Title**: Asymptotically attaining the Moore bound
- **Authors**: Wouter Cames van Batenburg and Samuel Korsky
- **Copyright**: Copyright © 2026 Wouter Cames van Batenburg and Samuel Korsky (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2608.03965](https://arxiv.org/abs/2608.03965), formalized from `arXiv:2608.03965v1` (2026-08-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2608_03965.lean` and `Papers/arxiv_2608_03965/`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the mathematical definitions, statements, and proofs of `arXiv:2608.03965v1`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, theorem, corollary, and quantitative remark in `arXiv:2608.03965v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorems. In particular, both the common-basis / odd–even transposition flag-routing theorem and the Prime Number Theorem prime-selection asymptotics are proved from scratch on top of Mathlib and `PaperLib` foundations.

## Main Formalized Results

1. **Moore Bound & Extremal Functions (`ExtremalBounds.lean`, `MooreAsymptotics.lean`)**:
   - Breadth-first sphere bound `SimpleGraph.card_le_mooreBoundOdd_of_ediam_le` and asymptotic expansion `SimpleGraph.isBigO_mooreBoundOdd_sub_pow` ($M_k(d) - d^k = O_k(d^{k-1})$).
   - Extremal degree-diameter order $n_k(d)$ (`SimpleGraph.maxOrderDegDiam k d`) and equivalence between extended-diameter bounds `G.ediam ≤ k` and `G.Connected ∧ G.diam ≤ k` on nonempty finite graphs (`SimpleGraph.maxOrderDegDiam_eq_sSup_connected_diam`).
   - Extremal line-graph diameter edge count $h_\ell(d) - 1$ (`SimpleGraph.maxEdgesDegLineDiam ℓ d`) and $h_\ell(d)$ (`SimpleGraph.lineDiamEdgeBound ℓ d`).

2. **Alternating Routes Between Complete Flags (`FlagRouting.lean`)**:
   - Odd-rank and even-rank partial subflags $\mathcal{P}_{\mathrm{odd}}(V)$ (`Module.OddSubflag`) and $\mathcal{P}_{\mathrm{even}}(V)$ (`Module.EvenSubflag`) of `Module.CompleteFlag`, rank-interleaving compatibility (`Module.SubflagCompatible`), unique complete-flag reconstruction (`Module.existsUnique_completeFlag_of_subflagCompatible`), and transitive $\mathrm{GL}_K(V)$-action (`Module.EvenSubflag.exists_linearEquiv_eq`).
   - Common ordered basis up to coordinate permutation (`Module.CompleteFlag.exists_common_basis`), $t$-round odd–even transposition sorting (`Module.monotone_oddEvenSort`), and Lemma 2.1 (`Module.CompleteFlag.exists_alternating_route`, `Module.CompleteFlag.exists_alternating_subflag_route`).

3. **Halved Flag Construction, Enumeration & Diameter (`FlagCounting.lean`, `HalvedFlagMetric.lean`, `MooreAsymptotics.lean`)**:
   - Canonical finite field $\mathbb{F}_q$ of prime-power order (`GaloisField.PrimePowField`), $[t]_q!$ complete-flag enumeration (`Module.CompleteFlag.natCard_eq_qFactorial`), $(q + 1)^k$ compatible-extension counts (`Module.EvenSubflag.natCard_compatible_oddSubflag`, `Module.OddSubflag.natCard_compatible_evenSubflag`), and halved-subflag order $N_q = [2k + 1]_q! / (q + 1)^k$ (`Module.EvenSubflag.natCard_primePowField_fin_fun`).
   - Halved flag graph `SimpleGraph.halvedFlagGraph` and its prime-power specialization $H_{k, q}$ (`SimpleGraph.primePowHalvedFlagGraph`), isomorphism with the halved bipartite compatibility graph (`SimpleGraph.halvedFlagGraphIsoHalvedCompatibility`), vertex-transitivity and regularity (`SimpleGraph.isRegularOfDegree_primePowHalvedFlagGraph`), degree bound $\Delta_q \le K_q = (q + 1)^k ((q + 1)^k - 1)$ (`SimpleGraph.maxDegree_primePowHalvedFlagGraph_le_pow_mul`), exact diameter $\mathrm{diam}(H_{k, q}) = k$ (`SimpleGraph.diam_primePowHalvedFlagGraph`), prime-power asymptotics $\Delta_q / K_q \to 1$ and $N_q / \Delta_q^k \to 1$ (`SimpleGraph.tendsto_maxDegree_primePowHalvedFlagGraph_div_degBound`, `SimpleGraph.tendsto_card_primePowHalvedFlagGraph_div_maxDegree_pow`), and Remark 3.2 second-order rate bound (`SimpleGraph.halvedFlagOrderFormula_rpow_div_degBound_le_primePowHalvedFlagGraph`, `SimpleGraph.isBigO_primePow_halvedFlagOrderFormula_rpow_div_degBound`).

4. **Asymptotic Vertex & Edge Limits (`PrimeAsymptotics.lean`, `ExtremalBounds.lean`, `MooreAsymptotics.lean`)**:
   - Prime Number Theorem prime-parameter selection $q(k, d) \le d^{1/(2k)} - 1$ (`Nat.prevPrimeBelow`, `Nat.degreePrimeParam`, `Nat.tendsto_degreePrimeParam_div_rpow`).
   - **Theorem 1.1**: $\lim_{d \to \infty} n_k(d) / d^k = 1$ for every fixed $k \ge 1$ (`SimpleGraph.tendsto_maxOrderDegDiam_div_pow`), together with $n_k(d) / M_k(d) \to 1$ (`SimpleGraph.tendsto_maxOrderDegDiam_div_mooreBoundOdd`).
   - Closed-neighborhood bipartite double cover $B(H)$ (`SimpleGraph.closedBipartiteDoubleCover`) and **Lemma 4.1**: $\mathrm{diam}(L(B(H))) \le \mathrm{diam}(H) + 1$ (`SimpleGraph.ediam_lineGraph_closedBipartiteDoubleCover_le`, `SimpleGraph.diam_lineGraph_closedBipartiteDoubleCover_le`).
   - **Corollary 1.2**: $\liminf_{d \to \infty} h_\ell(d) / d^\ell \ge 1$ for every fixed $\ell \ge 2$ (`SimpleGraph.one_le_liminf_lineDiamEdgeBound_div_pow`), alongside `SimpleGraph.one_le_liminf_maxEdgesDegLineDiam_div_pow`, bipartite extremal lower bound `SimpleGraph.one_le_liminf_maxBipartiteEdgesDegLineDiam_div_pow`, explicit boundedness/coboundedness guards on `Filter.liminf`, and concrete benchmark witnesses at $(k, q) = (1, 2)$ and $(2, 2)$ (`SimpleGraph.primePowHalvedFlagGraph_one_two_spec`, `SimpleGraph.primePowHalvedFlagGraph_two_two_spec`, `SimpleGraph.bipartiteHalvedFlagGraph_two_two_spec`).

## Section-to-Module Map

| Source Section (`arXiv:2608.03965v1`) | Lean Module(s) |
|:--- |:--- |
| Section 1: Introduction (`eq:nkd`, `eq:moore`, Theorem 1.1, `eq:hell`, Corollary 1.2) | `ExtremalBounds.lean`, `PrimeAsymptotics.lean`, `MooreAsymptotics.lean` |
| Section 2: Alternating routes between complete flags (Lemma 2.1, compatible subflags, `[t]_q!`) | `FlagRouting.lean`, `FlagCounting.lean`, `PrimeAsymptotics.lean` |
| Section 3: The halved flag construction ($H_{k, q}$, Proposition 3.1, Remark 3.2) | `FlagCounting.lean`, `HalvedFlagMetric.lean`, `PrimeAsymptotics.lean`, `MooreAsymptotics.lean` |
| Section 4: The edge version ($B(H)$, Lemma 4.1, Proof of Corollary 1.2) | `ExtremalBounds.lean`, `MooreAsymptotics.lean` |
| Umbrella export | `Papers/arxiv_2608_03965.lean` |

## Related formalizations

- [https://github.com/woutercvb/wewantmoore](https://github.com/woutercvb/wewantmoore) — Independent Lean 4 formalization referencing arXiv:2608.03965.
