# $L_2$ Turán Problems for Small Tournaments and Stability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Iľkovič, *"$L_2$ Turán Problems for Small Tournaments and Stability"* (`arXiv:2609.05042`).

## Formalization Notes

### 1. Corollary 3.5 — Asymptotic Regime vs. $\delta = 0$ Odd-$m$ Reversal Term

- **Source location**: `arXiv:2609.05042` (`main__5_.tex`, Section 3.2, Corollary 3.5, lines 224–227, and Section 6, Proof of Corollary 3.5, lines 605–614).
- **Statement in source**: If an $m$-color palette $P$ avoiding $P_L$ and $P_R$ has density at least $\frac{1}{3} - \frac{1}{3m^2} - \delta$, then its auxiliary digraphs $G_L$ and $G_R$ have edit distance at most $O(\delta^{1/2}) m^2$ to the ordered digon-chain $\vec{F}_{m,2}$.
- **Mathematical observation**:
  1. In the proof (lines 607–613), the palette triple bound $|A| \le \sum_{v} d^-_{G_L}(v) d^+_{G_R}(v)$ and Cauchy–Schwarz inequality $2 \sum_v d^-_{G_L}(v) d^+_{G_R}(v) \le \sum_v (d^-_{G_L}(v))^2 + \sum_v (d^+_{G_R}(v))^2$ control the **in-degree** sequence of $G_L(P)$ (i.e., the out-degree sequence of the converse $G_L(P)^{\mathrm{rev}}$) alongside the **out-degree** sequence of $G_R(P)$. Applying Theorem 3.4 therefore bounds the edit distance from $G_L(P)^{\mathrm{rev}}$ to $\vec{F}_{m,2}$, equivalently the edit distance from $G_L(P)$ to $(\vec{F}_{m,2})^{\mathrm{rev}}$. When $m$ is even, $(\vec{F}_{m,2})^{\mathrm{rev}}$ is isomorphic to $\vec{F}_{m,2}$; when $m = 2q + 1 \ge 3$ is odd, $\vec{F}_{m,2}$ has block sizes $(2, \dots, 2, 1)$ whereas $(\vec{F}_{m,2})^{\mathrm{rev}}$ has block sizes $(1, 2, \dots, 2)$, at edit distance $m - 1 > 0$ from $\vec{F}_{m,2}$.
  2. Furthermore, combining $2 m^3 \left(\frac{1}{3} - \frac{1}{3m^2} - \delta\right) \le \sum_v (d^-_{G_L}(v))^2 + \sum_v (d^+_{G_R}(v))^2$ with the individual maximum $\frac{m^3 - m}{3}$ yields $\sum_v (d^+_{G_R}(v))^2 \ge \frac{m^3}{3} - \left(2\delta + \frac{1}{3m^2}\right) m^3$ (and similarly for $G_L^{\mathrm{rev}}$), so the effective deficit passed into Theorem 3.4 is $2\delta + \frac{1}{3m^2}$.
  3. Consequently, an unguarded pointwise reading $\exists C,\ \forall m \ge 1,\ \forall \delta \ge 0,\ \mathrm{editDist}(G_L(P), \vec{F}_{m,2}) \le C \delta^{1/2} m^2$ fails at $\delta = 0$ (and even for $\forall \delta > 0$ when $m$ is fixed, e.g., $m = 3$) for every odd $m \ge 3$: for $m = 3$, the $3$-color palette `digonChainPalette 3` avoids $P_L$ and $P_R$ and attains exact maximum density $\frac{8}{27} = \frac{1}{3} - \frac{1}{3 \cdot 3^2}$, whereas $G_L(\text{digonChainPalette } 3) = (\vec{F}_{3,2})^{\mathrm{rev}}$ has isomorphism edit distance $2 > 0$ to $\vec{F}_{3,2}$. Under the standard asymptotic stability reading (fixed $\delta > 0$ and $m \to \infty$, specifically $\delta \ge m^{-2}$), the $O(m)$ reversal and finite-order terms are absorbed into $O(\delta^{1/2}) m^2$.
- **Lean counterexample and formalized statements** (`Papers/arxiv_2609_05042/Stability.lean`):
  - Counterexample to unguarded $\delta = 0$ and fixed-$m$ positive-$\delta$ uniform bounds: `digonChainPalette_three_leftAuxDigraph_editDistIso_eq_two`, `not_exists_uniform_rpow_half_bound_leftAuxDigraph`, and `not_exists_uniform_rpow_half_bound_leftAuxDigraph_pos`.
  - Asymptotic $O(\delta^{1/2}) m^2$ bound for fixed $\delta > 0$ as $m \to \infty$ (and explicit threshold $1 / m^2 \le \delta$): `exists_const_palette_stability_asymptotic` and `exists_const_palette_stability_of_inv_sq_le`.
  - Uniform finite-$m$ bound $O(\delta^{1/2} m^2 + m)$ valid for all $m \ge 1$ and all $\delta \ge 0$: `exists_const_palette_stability_uniform` (with explicit constant in `palette_stability_uniform_explicit`).

## Source & Attribution

- **Title**: *$L_2$ Turán Problems for Small Tournaments and Stability*
- **Author(s)**: Daniel Iľkovič
- **Copyright**: Copyright © 2026 Daniel Iľkovič (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05042 (`arXiv:2609.05042v1`, `arXiv math.CO`, submitted 2026-09-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Conditional Hypotheses

- **Conjecture 3.3 (`Papers.arxiv_2609_05042.RegFiveL2TuranConjecture`, `main__5_.tex`, Section 3.1, lines 201–210)**: The open conjecture $\forall m \ge 1,\ \mathrm{ex}^+_{L_2}(m, \mathit{Reg}_5) = \|d^+_{T_4(m)}\|_2^2$ is formalized as an explicit `Prop` predicate and passed as a hypothesis `(hconj : RegFiveL2TuranConjecture)` to `Papers.arxiv_2609_05042.exL2Out_reg5Tournament_mod_four_of_conjecture` (never assumed as a kernel axiom).

## Mathematical Scope

All proved theorems, lemmas, and corollaries in `arXiv:2609.05042` — including the cited tournament-theoretic prerequisites of Camion (1959) and Moon (1966) and the exact $\vec{C}_3$-free / $(P_L, P_R)$-palette maximum bounds — are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Exact $L_2$ Turán number of $TT_4$ (Theorem 3.1 & Lemma 4.1)**: Proved for all $m \ge 1$ (`exL2Out_transitiveTournament_four`), establishing $\mathrm{ex}^+_{L_2}(m, TT_4) = \|d^+_{T_3(m)}\|_2^2$ via the sharp $TT_3$-free neighborhood bounds $e(S) \le 2ab$ and $\|d^+_S\|_2^2 \le ab(a + b)$ (`tt3_free_arcCount_and_outDegreeSqSum_le`) and balanced $3$-partition optimization.
- **Exact $L_2$ Turán number and structural uniqueness of $R_4$ (Theorem 3.2)**: Proved for all $m \ge 1$, characterizing every loopless $R_4$-free maximizer of $\|d^+_D\|_2^2$ on $m$ vertices as uniquely isomorphic to $E(m)$ (`isR4Extremal_iff_nonempty_iso_extremalR4`, `outDegreeSqSum_eq_exL2Out_r4Tournament_iff_nonempty_iso_extremalR4`) and establishing the exact modulo-$3$ formulas $12q^3$ ($r = 0$), $12q^3 + 12q^2 + 3q$ ($r = 1$), and $12q^3 + 24q^2 + 14q + 2$ ($r = 2$) (`exL2Out_r4Tournament_mod_three`).
- **Open conjecture and small-order values for $\mathit{Reg}_5$ (Conjecture 3.3)**: Formalized as the open conjecture predicate `RegFiveL2TuranConjecture` ($\forall m \ge 1,\ \mathrm{ex}^+_{L_2}(m, \mathit{Reg}_5) = \|d^+_{T_4(m)}\|_2^2$), accompanied by its conditional modulo-$4$ polynomial evaluation (`exL2Out_reg5Tournament_mod_four_of_conjecture`), unconditional lower bound $\mathrm{ex}^+_{L_2}(m, \mathit{Reg}_5) \ge \|d^+_{T_4(m)}\|_2^2$, and unconditional verification of equality for $1 \le m \le 5$ (`exL2Out_reg5Tournament_eq_of_le_five`).
- **Quantitative stability for $\vec{C}_3$-free digraphs and palettes (Theorem 3.4 & Corollary 3.5)**: Proved unconditionally for all loopless $\vec{C}_3$-free digraphs (`editDistIso_orderedDigonChain_le_of_outDegreeSqSum_ge`, `exists_const_editDistIso_orderedDigonChain_le`, with explicit constant $C = 8$), together with exact evaluations $\mathrm{ex}^+_{L_2}(n, \vec{C}_3) = (n^3 - n)/3$ (`exL2Out_directedCycle_three`) and maximum $(P_L, P_R)$-avoiding palette density $\frac{1}{3} - \frac{1}{3m^2}$ (`density_le_of_avoids_trianglePalettes`). For Corollary 3.5, both the asymptotic fixed-$\delta$ $O(\delta^{1/2}) m^2$ statement (`exists_const_palette_stability_asymptotic`, `exists_const_palette_stability_of_inv_sq_le`) and the uniform all-$(m, \delta)$ $O(\delta^{1/2} m^2 + m)$ bound (`exists_const_palette_stability_uniform`) are proved; see `## Formalization Notes` for the $\delta = 0$ odd-$m$ boundary note.

## Module Structure

| Paper Section | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Preliminaries (Section 2, lines 64–141, Figure 1) | `Papers/arxiv_2609_05042/Defs.lean` | `outDegreeSqSum`, `exL2Out`, `directedTuran` ($T_r(m)$), `transitiveTournament` ($TT_k$), `r4Tournament` ($R_4$) and its uniqueness among $4$-vertex strong tournaments, `reg5Tournament` ($\mathit{Reg}_5$), `extremalR4` ($E(m)$), and exact degree-square formulas |
| Preliminaries (Section 2, lines 142–170) | `Papers/arxiv_2609_05042/PaletteDefs.lean` | `orderedDigonChain` ($\vec{F}_{n,2}$), `labeledEditDist`, `editDistIso` and arc-edit characterization, `Palette`, `Palette.Hom`, `Palette.Avoids`, `leftPalette` / `rightPalette`, `leftAuxDigraph` / `rightAuxDigraph`, degree-product density bound, and `digonChainPalette` |
| Semicomplete prerequisites (Camion 1959; Moon 1966) | `PaperLib/Combinatorics/Digraph/Semicomplete.lean` | `Digraph.IsSemicomplete`, linear SCC condensation, Camion's Hamiltonian cycle theorem, spanning strongly connected tournaments, and Moon's subtournament theorem |
| Theorem 3.1, Conjecture 3.3 & Section 4 | `Papers/arxiv_2609_05042/TransitiveFour.lean` | `maxOutDegree`, Lemma 4.1 (`tt3_free_arcCount_and_outDegreeSqSum_le`), Theorem 3.1 (`exL2Out_transitiveTournament_four`), `RegFiveL2TuranConjecture`, conditional modulo-$4$ formulas, and unconditional $1 \le m \le 5$ resolution |
| Section 5, Parts 1 & 2 | `Papers/arxiv_2609_05042/StrongFourChain.lean` | `IsR4Extremal`, `cloneVertex` and exact second-difference identity, equivalence of non-adjacency, `semicompleteQuotient`, `extremalBlowup`, Camion–Moon component size bound ($\le 3$), and `turanBlockChain` decomposition |
| Theorem 3.2 & Section 5, Parts 3 & 4 | `Papers/arxiv_2609_05042/StrongFour.lean` | Block-merge increments (`mergeDeltaW`, `mergeDelta0`, `mergeDelta`), `optimalBlockSizes`, blow-up rigidity `IsR4Extremal.eq_extremalBlowup`, uniqueness up to isomorphism (`isR4Extremal_iff_nonempty_iso_extremalR4`), and modulo-$3$ formulas (`exL2Out_r4Tournament_mod_three`) |
| Theorem 3.4, Corollary 3.5 & Section 6 | `Papers/arxiv_2609_05042/Stability.lean` | $\vec{C}_3$-free edge bound $e(D) \le k^2 / 2$, exact Abel-summation deficit identity, exact $\mathrm{ex}^+_{L_2}(n, \vec{C}_3)$, Theorem 3.4 (`exists_const_editDistIso_orderedDigonChain_le`), Corollary 3.5 (asymptotic, threshold, and uniform forms), and $\delta = 0$ / fixed-$m$ boundary witness |
