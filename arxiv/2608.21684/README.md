# A Bijective Proof of an Unbalanced Wilf-Equivalence (`arXiv:2608.21684v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source pinned in this formalization: `main_3_.tex` (`arXiv:2608.21684v2`, submitted `2026-10-06`, updated `2026-10-08`, Jensen Bridges and Michael Waite, *A Bijective Proof of an Unbalanced Wilf-Equivalence*). All paper-specific Lean declarations live in `namespace Papers.arxiv_2608_21684`.

During formalization, three intermediate statement/proof discrepancies were identified in Lemmas 3.2 and 4.2. Theorems 3.3 and 4.3 and Corollary 5.1 all hold unconditionally as stated (and Corollary 5.1 generalizes to all $n \in \mathbb{N}$).

---

### 1. Lemma 3.2(4): single-step `54312`-avoidance under `ϕ`

- **Source location**: `main_3_.tex`, Section 3, Lemma 3.2 (`lines 132–141`, part 4 on `line 139`) and Case 3 of its proof (`line 303`).
- **Note**: Lemma 3.2 assumes that $p$ avoids $\{3412, 45321, 54312\}$ and that its rightmost `32` of `4321` lies lexicographically left of its leftmost `23` of `4231`, and claims in part (4) that $\phi(p)$ avoids $54312$. This single-step claim does not hold in general. In Case 3 of the proof (`line 303`), when $p_3'$ plays $q_3$ and $p_2'$ plays $q_4$ or $q_5$, the argument assumes both $q_1$ and $q_2$ lie in box B2, overlooking the case where $q_1 = p_1$ and $q_2$ lies in B2. (When $p_2' = q_5$, $q_1 q_2 p_2 q_4 p_3$ forms a `54213` pattern; when $p_2' = q_4$, $q_1 q_2 p_2 p_3 q_5$ forms a `54132` pattern rather than `54312`.)
- **Counterexample witness (`Papers.arxiv_2608_21684.lemma3_2_part4_counterexample` in `ForwardMap.lean`)**:
  - Take $p = 653241 \in S_6$ (`Equiv.Perm.ofWord [5, 4, 2, 1, 3, 0]`).
  - $p$ avoids $3412$, $45321$, and $54312$; its `4321` patterns have `32`-pairs $\le_{\mathrm{lex}} (2, 3)$ (zero-indexed), while its `4231` patterns (`6341`, `5341`, `6241`, `5241`) have `23`-pairs $(2, 4)$ and $(3, 4)$, so its rightmost `32`-pair $(2, 3)$ is strictly left of its leftmost `23`-pair $(2, 4)$.
  - Applying $\phi$ swaps indices $(2, 4)$ to yield $\phi(653241) = 654231$, which contains $54312$ in the subsequence `65423` (indices `0, 1, 2, 3, 4`).
  - Moreover, starting from $623451 \in \mathrm{Av}_6(3412, 4321)$, iterating $\phi$ in Theorem 3.3 passes transiently through $653241 \to 654231 \to 654321$, so `54312` does arise transiently along valid Theorem 3.3 orbits before disappearing at termination.
- **Adjusted formulation (`Papers.arxiv_2608_21684.NoTerminal54312` and `Papers.arxiv_2608_21684.lemma3_2` in `Preliminaries.lean` / `ForwardMap.lean`)**:
  - Replace the single-step `54312`-avoidance condition with `NoTerminal54312`: every `54312` subsequence $(i_1, i_2, i_3, i_4, i_5)$ is followed by an index $i_6 > i_5$ with $\omega(i_6) < \omega(i_4)$ (for example, $p_4$ in Case 3 above).
  - Parts (1), (2), (3), and `45321`-avoidance hold without any `54312` hypothesis (`lemma3_2_avoids_perm3412`, `lemma3_2_rightmost32`, `lemma3_2_leftmost23_gt`, `lemma3_2_separated`, `lemma3_2_avoids_perm45321`); `NoTerminal54312` is preserved at each step (`lemma3_2_noTerminal54312`); and once `forwardPhi` terminates in a `4231`-avoider, `avoidsPattern_perm54312_of_noTerminal54312_of_avoids_perm4231` recovers full `54312`-avoidance for Theorem 3.3 (`theorem3_3`).

---

### 2. Lemma 4.2(4): single-step `54312`-avoidance under `ψ`

- **Source location**: `main_3_.tex`, Section 4, Lemma 4.2 (`lines 335–344`, part 4 on `line 342`) and its proof (`lines 455–458`).
- **Note**: Lemma 4.2 assumes that $p$ avoids $\{3412, 45321, 54312\}$ and that its rightmost `32` of `4321` lies lexicographically left of its leftmost `23` of `4231`, and claims in part (4) that $\psi(p)$ avoids $54312$. On `line 458`, the proof asserts that if $q_1 q_2 q_3$ lie in A1 or at $p_1$, then $q_1 q_2 p_3 p_2 p_4$ forms a `45321` pattern in $p$. However, because $q_1 > q_2$, the entries $q_1 q_2 p_3 p_2 p_4$ actually form a `54321` pattern rather than `45321`, which is permitted under the hypotheses.
- **Counterexample witness (`Papers.arxiv_2608_21684.lemma4_2_part4_counterexample` in `BackwardMap.lean`)**:
  - Take $p = 654321 \in \mathrm{Av}_6(3412, 4231, 45321, 54312)$ (`Fin.revPerm : Equiv.Perm (Fin 6)`).
  - Its rightmost `32`-pair of a `4321` pattern is $(3, 4)$ (`4321` at `2, 3, 4, 5`).
  - Applying $\psi$ swaps indices $(3, 4)$ to give $\psi(654321) = 654231$, which contains `54312` at indices `(0, 1, 2, 3, 4)` (`65423`).
- **Adjusted formulation (`Papers.arxiv_2608_21684.NoTerminal54312` and `Papers.arxiv_2608_21684.lemma4_2` in `BackwardMap.lean`)**:
  - As in Lemma 3.2, replacing single-step `54312`-avoidance by `NoTerminal54312` makes Lemma 4.2(4) hold (`lemma4_2_noTerminal54312`, `lemma4_2`), and `backwardPsi` lands in $\mathrm{Av}_n(3412, 4321)$ (automatically avoiding `54312` since $4321 \le 54312$), leaving Theorem 4.3 (`theorem4_3`) completely valid.

---

### 3. Proof of Lemma 4.2: rightmost `(p₃, p₂)` selection order

- **Source location**: `main_3_.tex`, Section 4, proof of Lemma 4.2 (`line 347`).
- **Note**: Line 347 specifies choosing the `4321` pattern $p_1 p_3 p_2 p_4$ "so that $p_2$ is rightmost, then $p_3$ is rightmost given this choice of $p_2$." By Definition 2.3 (`lines 116–118`), lexicographic comparison on sequences $(p_3, p_2)$ prioritizes the first coordinate $p_3$ before $p_2$; moreover, Theorem 3.3 (`lines 312–325`) requires $\psi$ to invert the lexicographically leftmost `(p₂, p₃)` selection of $\phi$. Selecting $p_2$ before $p_3$ fails Lemma 4.2(3) under Definition 2.3.
- **Counterexample witness (`Papers.arxiv_2608_21684.lemma4_2_proof_order_counterexample` in `BackwardMap.lean`)**:
  - On $p = 653241 \in S_6$ (`Equiv.Perm.ofWord [5, 4, 2, 1, 3, 0]`), $p$ satisfies all hypotheses of Lemma 4.2.
  - Selecting $p_2$ rightmost first yields $(1, 4)$ (the `54` entries of `6541`), since no `4321` pattern uses index $5$ as its `2`-entry.
  - Swapping indices $(1, 4)$ produces $643251$, which still contains a `4321` pattern `6321` whose `32`-pair $(2, 3)$ is lexicographically right of $(1, 4)$ (`PairLexLt (1, 4) (2, 3)`), contradicting Lemma 4.2(3).
- **Adjusted formulation (`Papers.arxiv_2608_21684.rightmost32` in `SwapMaps.lean` and `BackwardMap.lean`)**:
  - Choosing $p_3$ rightmost first and then $p_2$ rightmost given $p_3$ (`rightmost32`) agrees with Definition 2.3, selects $(2, 3)$ on $653241$, and restores Lemma 4.2(3) (`lemma4_2_rightmost32_lt`) and the inverse relation with `leftmost23` (`lemma4_2_leftmost23`, `phi_psi_eq`, `theorem4_3`).

## Source & Attribution

- **Title**: *A Bijective Proof of an Unbalanced Wilf-Equivalence*
- **Authors**: Jensen Bridges, Michael Waite
- **Copyright**: Copyright © 2026 the authors (retained under the Creative Commons license below; no separate copyright line appears in `main_3_.tex`).
- **Source**: [`https://arxiv.org/abs/2608.21684v2`](https://arxiv.org/abs/2608.21684v2) (`arXiv:2608.21684v2`, submitted `2026-10-06`, updated `2026-10-08`; compiled source `main_3_.tex`; no DOI assigned).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: This formalization and the underlying preprint are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2608_21684/`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from `main_3_.tex`. Intermediate single-step invariants in Lemmas 3.2 and 4.2 were refined to restore soundness as recorded in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization proves in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s that the pattern bases $\{3412, 4321\}$ and $\{3412, 4231, 45321, 54312\}$ are Wilf-equivalent via an explicit bijection on `Equiv.Perm (Fin n)` for all $n \in \mathbb{N}$:

- All definitions, examples, lemmas, theorems, and the main corollary across Sections 1–5 (`Definitions 2.1, 2.3, 3.1, 4.1`; `Examples 2.2, 2.4`; repaired `Lemmas 3.2, 4.2`; `Theorems 3.3, 4.3`; `Corollary 5.1`) are formalized in `namespace Papers.arxiv_2608_21684` directly on `Equiv.Perm (Fin n)` and `PatternPerm`.
- **Intermediate invariant adjustments**: As documented in `## Formalization Notes`, literal single-step `54312`-avoidance does not hold in general for either $\phi$ (Lemma 3.2(4), with counterexample `653241`) or $\psi$ (Lemma 4.2(4), with counterexample `654321`), and the `p₂`-first index order in the proof of Lemma 4.2 (`line 347`) does not satisfy Lemma 4.2(3) on `653241`. Formalizing the refined invariant `Papers.arxiv_2608_21684.NoTerminal54312` and using `Papers.arxiv_2608_21684.rightmost32` establishes both lemmas while keeping Theorems 3.3, 4.3, and Corollary 5.1 intact and valid for all $n \in \mathbb{N}$ (including $n = 0$).
- **Informal open questions**: Section 5's open research questions (`Question 5.2` and `Question 5.3`, `lines 492–504`) are left informal.

---

## Module Layout & Source Mapping

All paper declarations below are in `namespace Papers.arxiv_2608_21684`.

| Module / Document | Source Section(s) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2608_21684/Preliminaries.lean) | Sections 1–2 (`Introduction`, `Preliminaries`, Defs. 2.1, 2.3, Exs. 2.2, 2.4) | `perm4231`, `perm4321`, `perm45321`, `perm54312`, `AvoidsPatternSet`, `avoidsSetFinset`, `IsSetWilfEquivalent`, `IsUnbalancedWilfEquivalent`, `IsLexLeft`, `PairLexLt`, `IsLexLt`, `example2_2`, `example2_4`, `NoTerminal54312` |
| [`SwapMaps.lean`](Papers/arxiv_2608_21684/SwapMaps.lean) | Sections 3–4 (Defs. 3.1, 4.1, iterated maps) | `Is4231Mid`, `Is4321Mid`, `leftmost23`, `rightmost32`, `Rightmost32LeftOfLeftmost23`, `phi`, `psi`, `forwardPhi`, `backwardPsi` |
| [`ForwardMap.lean`](Papers/arxiv_2608_21684/ForwardMap.lean) | Section 3 (Lemma 3.2, Theorem 3.3) | `lemma3_2_part4_counterexample`, `phiWitnessFirst`, `phiWitnessLast`, `lemma3_2`, `theorem3_3`, `backwardPsi_forwardPhi`, `forwardPhi_injOn` |
| [`BackwardMap.lean`](Papers/arxiv_2608_21684/BackwardMap.lean) | Section 4 (Lemma 4.2, Theorem 4.3) | `lemma4_2_part4_counterexample`, `lemma4_2_proof_order_counterexample`, `rightmost4321First`, `rightmost4321Fourth`, `lemma4_2`, `theorem4_3`, `forwardPhi_backwardPsi`, `backwardPsi_injOn` |
| [`MainTheorem.lean`](Papers/arxiv_2608_21684/MainTheorem.lean) | Section 5 (Corollary 5.1) | `unbalancedWilfEquiv`, `corollary5_1`, `isSetWilfEquivalent_source_target`, `isUnbalancedWilfEquivalent_source_target`, `unbalancedWilfEquiv_witness_six` |

---

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2608_21684.MainTheorem
```
