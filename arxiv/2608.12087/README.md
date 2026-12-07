# Parallel Machine Scheduling with a Single Server and Loading--Unloading Operations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Keramat Hasani and Frank Werner, *Parallel Machine Scheduling with a
Single Server and Loading--Unloading Operations* (`arXiv:2608.12087`, `arXiv math.OC`, 2026).

## Formalization Notes

Source: Keramat Hasani and Frank Werner, *Parallel Machine Scheduling with a Single Server and
Loading--Unloading Operations*, `arXiv:2608.12087` (`PMS-LUServ.tex`).

None.

## Source & Attribution

- **Title**: *Parallel Machine Scheduling with a Single Server and Loading--Unloading Operations*
- **Author(s)**: Keramat Hasani, Frank Werner
- **Copyright**: Copyright © 2026 Keramat Hasani, Frank Werner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12087 (`arXiv:2608.12087v1`); `arXiv math.OC` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and remarks in `PMS-LUServ.tex`
are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Problem model and lower bounds (`Sections 2 & 4`)**: formalizes the integral-time scheduling
  problem $P, S1 \mid s_j = t_j = 1 \mid C_{\max}$ with execution lengths $e_j = p_j + 2 \ge 3$,
  unloading slots $U_j = S_j + e_j - 1$, completion times $C_j = S_j + e_j$, pairwise disjoint
  server slots, optimal makespan $C^*$, the four makespan lower bounds
  ($C^* \ge E/m$, $C^* \ge 2n$, $C^* \ge e_{\max}$, and the startup-termination bound
  $C^* \ge (E + 2(m - 1))/m$), List Scheduling (LS) prefix dynamics, the blocking cover
  $[a, S)_{\mathbb{Z}} \subseteq B \cup (B - d)$, the terminal-job property above
  $a = \min_i c_i$, and aggregate resource profiles $R(t) = M(t) + \chi(t)$.
- **Strong $\mathrm{NP}$-completeness for variable $m$ (`Section 3`)**: formalizes the decision
  problem $P, S1 \mid s_j = t_j = 1 \mid C_{\max}$, proves unconditional membership in
  $\mathrm{NP}$ under both binary and unary encodings, formalizes the modular polynomial-weight
  reduction from `3-Partition` ($e_i = 2 m a_i$, $p_i = 2 m a_i - 2$, $T = 2 m B + 2 m - 2$),
  proves deterministic polynomial-time computability under unary encodings, and derives
  unconditional strong $\mathrm{NP}$-hardness and strong $\mathrm{NP}$-completeness via the
  polynomial-time reduction chain `3-SAT` $\le_m^p$ `Exact 3-Cover` $\le_m^p$ `3-Partition`
  developed in `PaperLib.Computability.Complexity.ThreePartition`.
- **Three-machine $5/2$-approximation for LS (`Section 5`)**: formalizes the two-terminal
  endpoint structure ($L_X \le 0 \le U_X$, $L_Y \le 2$, and the boundary characterization
  $L_Y = 2 \implies L_X = 0 \land U_X = d_Y + 1$ together with a concrete witness), local
  blocking density $\sum_{t=a}^{S-1} R(t) \ge 2(S - a) - 1$, local minimum-increase density
  $\sum_{t=a}^{a'-1} R_{\mathrm{new}}(t) \ge 2(a' - a)$, global frontier density
  $\sum_{t=0}^{a-1} R(t) \ge 2a$, and the $5/2$-approximation guarantee
  $C_{\max}^{\mathrm{LS}} \le \frac{5}{2} C^*$ on three machines.
- **General-$m$ LS and LPT bounds (`Sections 6 & 7`)**: formalizes the per-machine waiting-slot
  bound $|\mathcal{W}_i| \le 4(h - r_i)$, the critical-job start and makespan bounds at $J_\ell$,
  the general-$m$ LS guarantee $C_{\max}^{\mathrm{LS}} \le (4 - \frac{3}{m} - \frac{2(m-1)}{mn}) C^*$
  for $m \ge 3$ and its asymptotic limit $4 - 3/m$, the general-$m$ LPT guarantee
  $C_{\max}^{\mathrm{LPT}} \le (3 - \frac{2}{m} + \frac{(m-1)(m-2)}{mn}) C^*$ for $n \ge m \ge 3$,
  the asymptotic $\limsup_{n \to \infty} C_{\max}^{\mathrm{LPT}} / C^* \le 3 - 2/m$, and the
  three-machine comparison between $7/3 + 2/(3n)$ and $5/2$.

## Module Map

- `Papers/arxiv_2608_12087.lean`: top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2608_12087/Defs.lean`: problem model $P, S1 \mid s_j = t_j = 1 \mid C_{\max}$,
  makespan lower bounds (`lem:lower-bounds`, `lem:ls-lower-bounds`), LS prefix execution, blocking
  cover (`lem:blocking-cover`), terminal-job property (`lem:ls-terminal-property-prelim`), and
  resource profiles.
- `Papers/arxiv_2608_12087/Complexity.lean`: strong $\mathrm{NP}$-completeness of the
  variable-machine decision problem (`thm:variable-m-strongly-np-complete`).
- `Papers/arxiv_2608_12087/ThreeMachineLS.lean`: two-terminal endpoint structure
  (`lem:two-terminal-endpoint-three`), density estimates (`lem:local-blocking-density-three`,
  `lem:local-minimum-increase-density-three`, `lem:minimum-frontier-density-three`), and the
  three-machine $5/2$-approximation guarantee (`thm:ls-three-five-halves`).
- `Papers/arxiv_2608_12087/GeneralLSAndLPT.lean`: machine-sequence idle-slot estimate
  (`lem:ls-chain-waiting`), critical-job bound (`lem:ls-critical-start`), general-$m$ LS bound
  (`thm:ls-general-bound`), general-$m$ LPT bound (`thm:lpt-general-m`), asymptotic LPT
  corollary (`cor:lpt-asymptotic`), and the $m = 3$ comparison remark.
- `PaperLib/Computability/Complexity/ThreePartition/{Defs,Reduction,PolyTime}.lean`: reusable
  strong $\mathrm{NP}$-completeness framework, unary-to-binary list conversion, and Garey--Johnson
  reduction from `Exact 3-Cover` to `3-Partition` proving strong $\mathrm{NP}$-completeness of
  `3-Partition`.
