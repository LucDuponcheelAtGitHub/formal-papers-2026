# A Note on the Horizontal Class Transposition Group (`arXiv:2604.12553`)

Lean 4 (`v4.36.0`) formalization of Junyao Pan, *A note on the horizontal class transposition group* (`arXiv:2604.12553`, publication date 2026-04-14).

## Formalization Notes

Notes on Junyao Pan, *A note on the horizontal class transposition group* (`arXiv:2604.12553`, publication date 2026-04-14, `CT-5.tex`).

### 1. Nonemptiness Requirement for $(CT^{[M]}_{p^k})_\Delta = (CT^{[M]}_{p^k})_2$

- **Source location**: Section 3 (*Proof of Theorem 1.2*, `CT-5.tex`, line 255, second bullet: *"For any $\Delta \subseteq \mathcal{E}$, the point stabilizer of $\Delta$ in $CT^{[M]}_{p^k}$ is still $(CT^{[M]}_{p^k})_2$."*).
- **Note**: When $\Delta = \emptyset$, every element of $CT^{[M]}_{p^k}$ fixes $\Delta$ vacuously, so the pointwise stabilizer $(CT^{[M]}_{p^k})_\emptyset$ equals $CT^{[M]}_{p^k}$ rather than the proper subgroup $(CT^{[M]}_{p^k})_2$ (for example, at $n = 4, p = 5, k = 1$, the synchronous swap $\omega_{0(5), 2(5)} \in CT^{[12]}_5$ maps $2 \mapsto 0$).
- **Lean counterexample**: `Papers.arxiv_2604_12553.ctPrefixPk_fixing_empty_ne_pkTwoStab` in [`Papers/arxiv_2604_12553/MainTheorem.lean`](Papers/arxiv_2604_12553/MainTheorem.lean).
- **Amended formalization**: Assuming $\Delta.\mathrm{Nonempty}$ (which holds in all inductive steps of `lemma_pan2_9`), $(CT^{[M]}_{p^k})_\Delta = (CT^{[M]}_{p^k})_2$ (`Papers.arxiv_2604_12553.ctPrefixPk_fixing_evenShiftSet_eq_pkTwoStab` in [`Papers/arxiv_2604_12553/MultipleTransitivity.lean`](Papers/arxiv_2604_12553/MultipleTransitivity.lean)).

### 2. Modular Congruence vs. Nonnegative Shifts in Proposition `\label{pan2-7}`, Lemma `\label{pan2-8}`, and Proposition `\label{pan2-77}`

- **Source location**: Section 3 (`CT-5.tex`, lines 259–262, Proposition `\label{pan2-77}`; lines 271–273, Proposition `\label{pan2-7}`; lines 277–279, Lemma `\label{pan2-8}`).
- **Note**: Proposition `\label{pan2-7}` and Lemma `\label{pan2-8}` hypothesize only that there is no $2 + b p^k \in \Delta$ such that $2 + b p^k + c N$ is a right single bridge pier for some nonnegative shift $c \in R^0_p = \{0, \dots, p - 1\}$ (corresponding to the restriction of Proposition `\label{pan2-77}` to $c \in R^0_p$). However, a right single bridge pier $r$ is a multiple of $N$ that lies *below* an element $x \in \Delta \cap \mathcal{E}$ whenever $x > r$ and $x \equiv r \pmod{N}$, so no nonnegative shift $x + c N$ hits $r$, yet $r \equiv x \pmod{N}$ removes $r$ from $(R^{i+1}_N)_{\Delta_N}$. Specifically, at $n = 12$ ($p = 13, k = 1, N = 27720, N p = 360360$), taking $\Delta = \{194040\} \subseteq \mathcal{E}$ satisfies the literal hypothesis (the unique right single bridge pier $r = 83160 < 194040$ is hit only by the negative shift $c = -4$), yet $83160 \in \Delta_N + 3 N$ removes the sole point of $R^{6396}_{13} \cap R^3_{27720}$ and leaves $(CT^{[13]}_{27720})_\Delta \vee (CT^{[27720]}_{13})_2$ preserving $\{z \in R^0_{360360} \mid z \le 83160\}$, hence not transitive on $R^0_{360360} \setminus \Delta$. (At $n = 4$, a distinct parity collision occurs in the proof witnesses of `\label{pan2-7}`; see Section 3 below.)
- **Lean counterexamples**: `Papers.arxiv_2604_12553.pan2_7_literal_counterexample` and `Papers.arxiv_2604_12553.pan2_8_literal_counterexample` in [`Papers/arxiv_2604_12553/MultipleTransitivity.lean`](Papers/arxiv_2604_12553/MultipleTransitivity.lean).
- **Amended formalization**: Replacing the nonnegative-shift exclusion with the modular condition $x \not\equiv r \pmod{N}$ for every right single bridge pier $r$ (equivalently allowing $c \in \mathbb{Z}$ in Proposition `\label{pan2-77}`, proved in `Papers.arxiv_2604_12553.prop_pan2_77_mod` and `Papers.arxiv_2604_12553.evenShiftSet_unique_mod_rightSingleBridgePier`) restores both Proposition `\label{pan2-7}` (`Papers.arxiv_2604_12553.prop_pan2_7`) and Lemma `\label{pan2-8}` (`Papers.arxiv_2604_12553.lemma_pan2_8`), and `Papers.arxiv_2604_12553.exists_good_evenShiftSet_emb` constructs a $5$-element subset $\Delta \subseteq \mathcal{E}$ avoiding congruence modulo $N$ to $0$ (and hence to every right single bridge pier), preserving Lemma `\label{pan2-9}` and Theorem `\label{pan1-1}` unconditionally.

### 3. Parity-Sensitive Witness Points in the Proof of Proposition `\label{pan2-7}`

- **Source location**: Section 3 (`CT-5.tex`, line 274, proof of Proposition `\label{pan2-7}`).
- **Note**: In the proof of Proposition `\label{pan2-7}`, when $R^j_{p^k}$ is neither a left nor a right single-log bridge, the proof chooses $1 + j p^k \in (R^j_{p^k})_2 \cap (R^i_N)_{\Delta_N}$ and $p^k - 2 + j p^k \in (R^j_{p^k})_2 \cap (R^{i+1}_N)_{\Delta_N}$ (for odd $p$); and when $R^j_{p^k}$ is a single-log bridge, it chooses $j p^k$ and $p^k - 1 + j p^k$. Since every $a \in \mathcal{E}$ and $N$ are even, elements of $\Delta_N + i N$ are all even, whereas $1 + j p^k$ and $j p^k$ are even when $j$ is odd and even respectively (and when $p$ is odd, $p^k - 2 + j p^k$ is even when $j$ is odd). At $n = 4, p = 5, k = 1, N = 12$: for $\Delta = \{22\}$ and the non-single-log bridge $(i, j) = (3, 9)$, $1 + 9 \cdot 5 = 46 \equiv 22 \pmod{12}$ lies in $\Delta_{12} + 36$; for $\Delta = \{32\}$ and the right single-log bridge $(i, j) = (1, 4)$, $4 \cdot 5 = 20 \equiv 32 \pmod{12}$ lies in $\Delta_{12} + 12$.
- **Lean counterexample**: `Papers.arxiv_2604_12553.pan2_7_proof_witness_counterexample` in [`Papers/arxiv_2604_12553/MainTheorem.lean`](Papers/arxiv_2604_12553/MainTheorem.lean).
- **Amended formalization**: Choosing the unique odd integer among $\{j p^k, j p^k + 1\}$ on the left (whenever the bridge is not a left single-log bridge, and $j p^k$ itself when it is, since $(i + 1) N - 1$ is odd) and choosing $(i + 1) N + 1$ (or $(i + 1) N + 3$ when the left overlap has size $1$, and $(i + 1) N$ when the right overlap has size $1$) yields elements outside $\Delta_N + j' N$ and away from $j p^k + 2$ in all parity cases (`Papers.arxiv_2604_12553.prop_pan2_7`).

## Source & Attribution

- **Title**: A note on the horizontal class transposition group
- **Author**: Junyao Pan (School of Cyber Science and Engineering, Wuxi University)
- **Source**: `arXiv:2604.12553` ([https://arxiv.org/abs/2604.12553](https://arxiv.org/abs/2604.12553)), `arXiv math.GR (2026)`, publication date `2026-04-14`
- **Copyright**: Copyright © 2026 Junyao Pan (retained by the author under the license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2604_12553/*.lean` and `README.md`) is an AI-generated adaptation derived from `CT-5.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Junyao Pan or the licensor is implied.

## Axioms

- **Foundational Lean axioms**: `propext`, `Classical.choice`, `Quot.sound`.
- **PaperLib `@[megatheorem]` axioms (CFSG $6$-transitivity corollary)**: the paper's `Fact 2.4` (`\label{pan1-3}`, stating that every $6$-transitive subgroup $G \le \mathrm{Sym}(\Omega)$ on a finite set $|\Omega| \ge 6$ contains $\mathrm{Alt}(\Omega)$) imports `Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six` from `PaperLib.GroupTheory.FiniteSimpleGroup.SixTransitive`, which depends on two `PaperLib` megatheorems:
  - `PaperLib.MulAction.classification_doublyTransitive` (Cameron–Praeger classification of finite $2$-transitive permutation groups)
  - `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` (CFSG finite simple group order classification)
  This external input supplies `fact_pan1_3`, `ctPrefixN_sup_ctPrefixPk_eq_top`, `cumulHorizClassTranspositionGroup_succ_eq_of_not_dvd`, `cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo`, `cumulHorizClassTranspositionGroupMulEquivPerm`, `theorem_pan1_1`, `theorem_pan1_1_of_isLcm`, and `theorem_pan1_1_witness_five`.
- **Direct unconditional components**: all residue-class and horizontal class transposition definitions, block/prefix restriction isomorphisms, divisibility inclusions, bridges, $6$-transitivity (`lemma_pan2_9`), the $n = 4$ base case $CT_{(4)} = CT_{12} \cong S_{12}$ (`cumulHorizClassTranspositionGroup_four_eq_horiz_twelve` and `cumulHorizClassTranspositionGroup_four_mulEquiv_perm`, proved directly rather than appealing to GAP), the $n = 3$ sharpness counterexamples, and all formalization notes counterexamples are proved directly under standard Lean axioms alone (zero `sorry`s).
- **Source discrepancies**: three statement/proof discrepancies identified during formalization (the empty-set edge case in Section 3, modular pier exclusion in `\label{pan2-77}` / `\label{pan2-7}` / `\label{pan2-8}`, and parity-sensitive witness selection in the proof of `\label{pan2-7}`) are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Structure & Source Correspondence

- Paper modules: [`Papers/arxiv_2604_12553/`](Papers/arxiv_2604_12553/) (`Papers.arxiv_2604_12553.*`, paper-specific declarations in `namespace Papers.arxiv_2604_12553`).
- Reusable group-theoretic foundations imported from `PaperLib`:
  - `PaperLib.GroupTheory.SpecificGroups.ClassTransposition`: `Int.residueClass`, `Equiv.Perm.classTransposition`, `Equiv.Perm.horizClassTransposition`, `Equiv.Perm.classTranspositionGroup`, `Equiv.Perm.horizontalClassTranspositionGroup`, `Equiv.Perm.cumulHorizClassTranspositionGroup`, `Int.blockInterval`, `Int.prefixBlocks`, `Equiv.Perm.blockRestrictHom`, `Equiv.Perm.blockRestrictGroup`, `Equiv.Perm.syncSwap`, `Equiv.Perm.prefixRestrictHom`, `Equiv.Perm.prefixRestrictGroup`, and divisibility inclusions.
  - `PaperLib.GroupTheory.FiniteSimpleGroup.SixTransitive`: `Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six` and `Equiv.Perm.eq_alternatingGroup_or_top_of_isMultiplyPretransitive_six`.

| Module | Source section (`CT-5.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2604_12553/Preliminaries.lean) | Section 2 (`\label{pan2-1}`, `\label{pan2-2}`, `\label{pan2-22}`, `\label{pan1-3}`, `\label{pan2-222}`) | `lcmUpTo`, `lemma_pan2_1_block`, `lemma_pan2_1_prefix`, `lemma_pan2_2`, `lemma_pan2_2_mul`, `lemma_pan2_22`, `fact_pan1_3`, `ctPrefixN`, `ctPrefixPk`, `omegaN`, `omegaPk`, `nBlock`, `pkBlock`, `ctPrefixN_sync_apply`, `ctPrefixPk_sync_apply` |
| [`Bridges.lean`](Papers/arxiv_2604_12553/Bridges.lean) | Section 2 (`\label{pan2-3}`, `\label{pan2-4}`, `\label{pan2-5}`, `\label{pan2-6}`) | `IsBridge`, `IsLeftSingleLogBridge`, `IsRightSingleLogBridge`, `IsLeftSingleBridgePier`, `IsRightSingleBridgePier`, `exists_isBridge`, `remark_pan2_4_left`, `remark_pan2_4_right`, `prop_pan2_5_left`, `prop_pan2_5_right`, `isPretransitive_of_block_bridges`, `lemma_pan2_6` |
| [`MultipleTransitivity.lean`](Papers/arxiv_2604_12553/MultipleTransitivity.lean) | Section 3 (`\label{pan2-77}`, `\label{pan2-7}`, `\label{pan2-8}`, `\label{pan2-9}`) | `pkBlockMinusTwo`, `pkTwoStab`, `evenShiftSet`, `nBlockMinusDelta`, `pkTwoStab_eq_closure_omegaPk`, `ctPrefixPk_fixing_evenShiftSet_eq_pkTwoStab`, `ctPrefixN_fixing_eq_closure_omegaN`, `prop_pan2_77_left`, `prop_pan2_77_mod`, `prop_pan2_77_right`, `prop_pan2_7`, `lemma_pan2_8`, `lemma_pan2_9`, `pan2_7_literal_counterexample`, `pan2_8_literal_counterexample` |
| [`MainTheorem.lean`](Papers/arxiv_2604_12553/MainTheorem.lean) | Sections 1–2 (`\label{pan1-2}`, `\label{pan1-1}`, `n = 4` base case, `n = 3` sharpness) | `sign_syncSwap`, `exists_odd_mem_ctPrefixN_sup_ctPrefixPk`, `ctPrefixN_sup_ctPrefixPk_eq_top`, `cumulHorizClassTranspositionGroup_four_eq_horiz_twelve`, `cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo`, `cumulHorizClassTranspositionGroupMulEquivPerm`, `theorem_pan1_1`, `theorem_pan1_1_of_isLcm`, `theorem_pan1_1_witness_five`, `cumulHorizClassTranspositionGroup_three_ne_horiz_six`, `not_nonempty_cumulHorizClassTranspositionGroup_three_mulEquiv_perm_six`, `ctPrefixPk_fixing_empty_ne_pkTwoStab`, `pan2_7_proof_witness_counterexample` |

## Verification Commands

```bash
lake build --no-ansi
lake exe axioms --root Papers
lake exe runLinter --no-build Papers.arxiv_2604_12553.Preliminaries Papers.arxiv_2604_12553.Bridges Papers.arxiv_2604_12553.MultipleTransitivity Papers.arxiv_2604_12553.MainTheorem
lake exe module-system Papers
```
