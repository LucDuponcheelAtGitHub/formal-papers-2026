# Bridge Distances for Networks (`arXiv:2607.09813`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Vladimir Gurvich and Mariya Naumova, *Bridge distances for networks*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line numbers and labels below refer to the source file main_arxiv.tex of `arXiv:2607.09813` (July 10, 2026). Every note below is backed by a compiling Lean 4 counterexample on loopless multidigraphs and by proved amended theorems.

### 1. Abstract characterization of metric-inequality equality (lines 101–102)

- **Source statement (`arXiv:2607.09813`, Abstract, lines 101–102)**:
  "Furthermore, equality holds if and only if each $(a,b)$-bridge is either an $(a,c)$- or a $(c,b)$-bridge."
- **Note**: The condition "every $(a,b)$-bridge is an $(a,c)$-bridge or a $(c,b)$-bridge" always holds whenever $(a,c)$- and $(c,b)$-paths exist (`isBridge_or` in `BridgeDistance.lean`, used in the proof of the triangle inequality at line 524), so it is necessary but not sufficient for $\mu(a,b) = \mu(a,c) + \mu(c,b)$.
- **Counterexample (`Examples.lean`)**: `counterexample_abstract_subset_not_eq` uses the loopless 5-vertex graph `Ex2Hom` of Figure 4 (`Example 2`) with unit lengths $\mu_e = 1$. Every $(a,b)$-bridge is an $(a,c)$- or $(c,b)$-bridge, yet $\mu(a,b) = 2 \ne 4 = \mu(a,c) + \mu(c,b)$.
- **Amended statement (`BridgeDistance.lean`)**: `bridgeDist_eq_add_iff_bridgeFinset` establishes that for positive finite edge lengths $0 < \mu_e < \infty$ (with $(a,c)$- and $(c,b)$-paths existing), equality $\mu(a,b) = \mu(a,c) + \mu(c,b)$ holds if and only if the reverse inclusions hold and the bridge sets are disjoint: every $(a,c)$-bridge and every $(c,b)$-bridge is an $(a,b)$-bridge, and $\mathrm{Bridge}(a,c) \cap \mathrm{Bridge}(c,b) = \emptyset$.

### 2. Numerical computation in `Example 2` (Figure 4, lines 539–577)

- **Source statement (`arXiv:2607.09813`, §3.1, lines 540 and 573–576)**:
  In Figure 4 (`Example 2`), $\mu_e = 1$ for all $e \in E = \{(a, c'), (c', c), (c, c''), (c'', b), (c', c'')\}$, and the text writes $\mu_{a,b} = \mu_{a,c} + \mu_{c,b} = \mu_{a,c'} + \mu_{c'',b} = 2$.
- **Note**: In Figure 4, the unique $(a,c)$-path is $a \to c' \to c$ and the unique $(c,b)$-path is $c \to c'' \to b$. Hence $(c', c)$ is an $(a,c)$-bridge and $(c, c'')$ is a $(c,b)$-bridge. With $\mu_e = 1$ on all edges, $\mu_{a,c} = 2$ and $\mu_{c,b} = 2$, so $\mu_{a,b} = 2 < 4 = \mu_{a,c} + \mu_{c,b}$. (Setting $\mu_{(c',c)} = \mu_{(c,c'')} = 0$ or doubling those two inner edges restores $\mu_{a,b} = \mu_{a,c} + \mu_{c,b} = 2$ while keeping the bypass path $a \to c' \to c'' \to b$ avoiding $c$.)
- **Witnesses (`Examples.lean`)**: `example2_unit_bridgeDist_values` verifies $\mu_{a,b} = 2$, $\mu_{a,c} = 2$, $\mu_{c,b} = 2$ on `Ex2Hom` with unit lengths; `example2_repaired_bridgeDist_eq_add_while_avoids_c` verifies the intended example on the doubled-inner-edge graph `EqAvoidCHom` with unit lengths ($\mu_{a,b} = \mu_{a,c} + \mu_{c,b} = 2$ while `eqAvoidCPathBypass` avoids $c$).

### 3. Equivalence of `(i)`–`(iv)` for metric equality (§3.1, lines 582–597)

- **Source statement (`arXiv:2607.09813`, §3.1, lines 582–597)**:
  Four conditions `(i)`–`(iv)` are stated to be equivalent under general hypotheses:
  - `(i)` $\mu(a,b) = \mu(a,c) + \mu(c,b)$;
  - `(ii)` an $(a,b)$-path passes each $(a,c)$-bridge before each $(c,b)$-bridge;
  - `(iii)` all $(a,b)$-paths pass each $(a,c)$-bridge before each $(c,b)$-bridge;
  - `(iv)` for each $(u,v)$-path extendable to an $(a,b)$-path, $u$ is between the last $(a,c)$-bridge and $c$, while $v$ is between $c$ and the first $(c,b)$-bridge.
- **Discrepancies**:
  1. `(ii) → (i)` and `(ii) → (iii)` fail as stated even on a loopless 3-vertex unit-length network (`BypassTriHom`, `counterexample_prop32_ii_implies_i` in `Examples.lean`): the single path `a → c → b` traverses the $(a,c)$-bridge `(a,c)` before the $(c,b)$-bridge `(c,b)`, so `(ii)` holds (even strictly), whereas the direct bypass edge `(a,b)` yields $\mu(a,b) = 0 \ne 2 = \mu(a,c) + \mu(c,b)$ and violates `(iii)`. (Likewise, `(iii)` requires not just ordering on shared bridges, but that every $(a,b)$-path actually *contains* every $(a,c)$-bridge and every $(c,b)$-bridge.)
  2. `(i) → (iii)` requires strictly positive finite edge lengths $0 < \mu_e < \infty$ (and existence of $(a,c)$- and $(c,b)$-paths): if $\mu_e = 0$ is permitted, `counterexample_prop32_zero_length` on `BypassTriHom` has $\mu(a,b) = 0 = \mu(a,c) + \mu(c,b)$ even though `(iii)` fails.
  3. `(iii) → (iv)` fails in general (`counterexample_prop32_iii_implies_iv` on `BypassSplitHom` in `Examples.lean`): a bypass branch `1 → u → v → 3` in parallel with `1 → c → 3` ensures that every $(a,b)$-path contains the unique $(a,c)$-bridge `(a,1)` before the unique $(c,b)$-bridge `(3,b)` and $\mu(a,b) = \mu(a,c) + \mu(c,b) = 2$, yet the extendable $(u,v)$-path has no $(u,c)$-path at all, so $u$ cannot lie "between the last $(a,c)$-bridge and $c$" unless $c$ is reachable from $u$.
- **Amended statement (`BridgeDistance.lean`)**: `bridgeDist_eq_add_iff_forall_arcLt` proves the exact equivalence under $0 < \mu_e < \infty$ and reachability from $a$ to $c$ and $c$ to $b$: $\mu(a,b) = \mu(a,c) + \mu(c,b)$ holds if and only if every $(a,b)$-path traverses every $(a,c)$-bridge and every $(c,b)$-bridge, and passes each $(a,c)$-bridge strictly before each $(c,b)$-bridge.

### 4. Non-bridge strict bound $y^*_e < 1$ in minimal-dissipation flows (§3.2, line 648)

- **Source statement (`arXiv:2607.09813`, §3.2, line 648)**:
  "But $y^*_e = 1$ only if $e$ is an $(a,b)$-bridge; otherwise, $y^*_e < 1$ in any flow minimizing $F^*(y^*)$."
- **Note**: Under §1.1 (line 135), zero-length edges $\mu_e = 0$ are allowed; when $\mu_e = 0$ is permitted, $F^*_e$ is no longer strictly convex and a non-bridge edge can carry unit current in a flow minimizing $F^*$. Specifically, when $\mu_{e_1} = 0$ and $\mu_{e_2} = 1$ on two parallel edges from $a$ to $b$, neither edge is an $(a,b)$-bridge, yet the unit flow placing $y^*_{e_1} = 1, y^*_{e_2} = 0$ has zero dissipation $F^*(y^*) = 0$ and minimizes $F^*$ for every $r = s > 0$.
- **Counterexample (`MaxwellDissipation.lean`)**: `counterexample_dissipation_zero_length_nonBridge_eq_one` witnesses this on the loopless two-edge parallel network `ParallelTwoHom`.
- **Amended statement (`MaxwellDissipation.lean`)**: When $0 < \mu_e < \infty$ on all edges and $r > 0$, `totalDissipation` is strictly convex (`strictConvexOn_totalDissipation`), a unique minimal-dissipation unit flow exists (`existsUnique_isMin_totalDissipation`), every minimal-dissipation unit flow is acyclic and satisfies $y^*_e \le 1$ everywhere with $y^*_e = 1$ on every $(a,b)$-bridge (`isMin_totalDissipation_le_one_and_bridge_eq_one`), and every non-bridge satisfies $y^*_e < 1$ for every $r > 0$ (`isMin_totalDissipation_lt_one_of_not_isBridge`). Moreover, under the weaker finiteness hypothesis $\mu_e < \infty$ (allowing $\mu_e = 0$), the convergence $\inf_y (1 + 1/r) F^*(y) \to \mu_{a,b}$ as $r = s \to 0^+$ still holds (`tendsto_sInf_totalDissipation`).

## Source & Attribution

- **Title**: *Bridge distances for networks*
- **Author(s)**: Vladimir Gurvich, Mariya Naumova
- **Copyright**: Copyright © 2026 Vladimir Gurvich, Mariya Naumova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09813 (`arXiv:2607.09813v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Boundary

This formalization covers all definitions, propositions, worked network examples, two-edge series–parallel Case transitions, and §3.2 Maxwell minimal-dissipation proofs newly developed in `arXiv:2607.09813`, proved under standard Lean axioms:

- **Bridges, order, and metric inequality (§1, §3.1)**: formalization on finite multidigraphs `Q : V → V → Type*` (optionally loopless via `IsLoopless Q`) with edge lengths $\mu : Q \to \mathbb{R}_{\ge 0}\infty$. Covers arrow-reversal duality and isotropic symmetry $\mu_{a,b} = \mu_{b,a}$, traversal-order invariance, the strict total order on $(a,b)$-bridges, the triangle inequality $\mu_{a,b} \le \mu_{a,c} + \mu_{c,b}$, equality when every $(a,b)$-path visits $c$, and sharp necessary/sufficient characterizations of metric equality.
- **Power-mean convolution and two-edge Case transitions (§2, §3.2)**: formalizes $(\mu_1^t + \mu_2^t)^{1/t}$ and its $t \to \pm\infty$ limits, as well as two-edge parallel and series effective resistance/conductance formulas for proper cases **E**, **H** and limit cases **L**, **W**, **F**, **B**.
- **Worked examples and sharpness counterexamples (§3.1, §3.2)**: builds the multidigraphs of Figures 3 and 4 (`Ex1Hom`, `Ex2Hom`, `EqAvoidCHom`) and concrete loopless counterexamples (`BypassTriHom`, `BypassSplitHom`, and zero-length `ParallelTwoHom`) witnessing the hypotheses needed in the paper's equality and minimality claims (see `## Formalization Notes`).
- **Maxwell minimal dissipation and Case B convergence (§3.2)**: formalizes `UnitFlow`, edge and total Joule–Lenz dissipation `edgeDissipation`/`totalDissipation`, strict convexity for $0 < \mu_e < \infty$ and $r > 0$, bridge saturation $y_e \ge 1$, the lower bound $\mu_{a,b} \le (1+1/r)F^*(y)$ ($r = s > 0$), convergence $\inf_y (1+1/r)F^*(y) \to \mu_{a,b}$ as $r = s \to 0^+$, existence, uniqueness, and acyclicity of optimal flows, and the strict inequality $y^*_e < 1$ on non-bridges for every $r > 0$ when $0 < \mu_e < \infty$.

**Boundary on background citations & algorithmic remarks**: General-network $(r, s) > 0$ resistance theory and the general proofs of limit cases **L**, **W**, and **F** cited from Gurvich (2022) in §1–§2 are outside the scope of `arXiv:2607.09813` itself and are not re-proved for arbitrary graphs here (only their two-edge series–parallel formulas and Proposition 1 identities are formalized). The polynomial-time / $O(|V|+|E|)$ BFS/DFS complexity remarks in the abstract and §3.1 are likewise not formalized as asymptotic runtime bounds (the underlying edge-deletion bridge equivalence is formalized in `isBridge_iff_not_reachableWithout`).

## Section-to-Module Map

| Paper section | Source reference | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| §1.1–§1.2 | Conductance $\lambda_e = 1/\mu_e$, reversal & isotropic symmetry | `BridgeDistance.lean` | `conductance`, `conductance_conductance`, `isBridge_reverseHom_iff`, `bridgeDist_reverseHom`, `bridgeDist_comm_of_isotropic` |
| §2 | Figure 2, Proposition 1, eqs. (2)–(3), Cases E, H, L, W, F | `PowerConvolution.lean` | `powerConvolution`, `tendsto_powerConvolution_atTop`, `tendsto_powerConvolution_atBot`, `parallelRes`, `seriesRes`, `parallelRes_caseE`, `seriesRes_caseE`, `seriesRes_caseH`, `tendsto_parallelRes_caseL`, `tendsto_parallelRes_caseW`, `tendsto_seriesRes_caseW`, `tendsto_seriesRes_caseF` |
| §3.1 | $(a,b)$-bridges, traversal order (Proposition 2), bridge distance, metric inequality (Proposition 3) | `BridgeDistance.lean` | `IsBridge`, `isBridge_iff_not_reachableWithout`, `IsBridge.arcLt_iff`, `BridgeLt`, `isStrictTotalOrder_bridgeLt`, `bridgeDist`, `bridgeDist_triangle`, `bridgeDist_eq_add_of_forall_mem_vertices` |
| §3.1 | Equality characterization (Proposition 4, repaired) | `BridgeDistance.lean` | `bridgeDist_eq_add_iff_bridgeFinset`, `bridgeDist_eq_add_iff_forall_arcLt` |
| §3.1 | Example 1 (Figure 3), Example 2 (Figure 4) | `Examples.lean` | `Ex1Hom`, `example1_unique_path_through_cd`, `example1_not_isBridge_cd`, `example1_bridgeDist_eq_zero`, `Ex2Hom`, `EqAvoidCHom`, `example2_unit_bridgeDist_values`, `example2_repaired_bridgeDist_eq_add_while_avoids_c`, `example2_exists_path_avoiding_c` |
| §3.2 | Series/parallel Case B transition | `PowerConvolution.lean`, `MaxwellDissipation.lean` | `tendsto_parallelRes_caseB`, `seriesRes_caseB`, `series_totalDissipation_eq`, `parallel_sInf_totalDissipation_eq_general`, `parallel_sInf_totalDissipation_eq` |
| §3.2 | Joule–Lenz dissipation eqs. (4)–(5), convexity | `MaxwellDissipation.lean` | `edgeDissipation`, `totalDissipation`, `strictConvexOn_edgeDissipation`, `strictConvexOn_totalDissipation` |
| §3.2 | Unit flows, bridge bound, Case B limit, optimal flow existence/uniqueness/acyclicity/non-bridge strict bound | `MaxwellDissipation.lean` | `UnitFlow`, `one_le_of_isBridge`, `bridgeDist_le_totalDissipation`, `exists_unitFlow_bridges_saturating`, `tendsto_sInf_totalDissipation`, `existsUnique_isMin_totalDissipation`, `isMin_totalDissipation_cycles_eq_nil`, `isMin_totalDissipation_le_one_and_bridge_eq_one`, `isMin_totalDissipation_lt_one_of_not_isBridge` |
| Formalization Notes | Abstract, Example 2, Proposition 4 equivalence, §3.2 non-bridge bound | `Examples.lean`, `MaxwellDissipation.lean` | `counterexample_abstract_subset_not_eq`, `counterexample_prop32_ii_implies_i`, `counterexample_prop32_iii_implies_iv`, `counterexample_prop32_zero_length`, `counterexample_dissipation_zero_length_nonBridge_eq_one` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_09813'
lake exe axioms --module 'Papers.arxiv_2607_09813'
```
