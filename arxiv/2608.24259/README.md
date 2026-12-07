# Turn Complexity and Bounded Languages (`arXiv:2608.24259`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Giovanni Pighizzini, *Turn Complexity and Bounded Languages*
(`arXiv:2608.24259`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Turn Complexity and Bounded Languages*
- **Author(s)**: Giovanni Pighizzini
- **Copyright**: Copyright © 2026 Giovanni Pighizzini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24259 (`arXiv:2608.24259v1`); DOI: https://doi.org/10.4204/EPTCS.451.18
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All external background results cited in the paper's proofs are also proved constructively or
unconditionally in this package under standard Lean axioms:

- **Decidability of Presburger Arithmetic** (`PresburgerDec.lean`): constructive Cooper quantifier
  elimination over `ℤ`/`ℕ` (`decideNatPres_eq_true_iff`, `decideSemilinearTurnBound_eq_true_iff`,
  `decideSemilinearFiniteTurns_eq_true_iff`).
- **Effective Parikh's Theorem (1966)** (`Parikh.lean`): computable semilinear representation of
  context-free and PDA Parikh images (`evalSemilinearRep_cfgParikhRep`,
  `evalSemilinearRep_pdaParikhRep`, `pda_parikhImage_isSemilinearSet`).
- **Effective Ginsburg–Spanier (1964) Theorem 5.2** (`WordCombinatorics.lean`, `PumpCFG.lean`,
  `WordBoundedDec.lean`): computable word-boundedness decision procedure with constructive witness
  extraction (`decideWordBoundedWithWords_sound`, `decideWordBoundedWithWords_eq_none_imp_not`,
  `decideWordBoundedCFG_eq_true_iff`).

## Theorem Coverage

Every numbered definition, lemma, theorem, and corollary in `main.tex`
is formalized in `namespace Papers.arxiv_2608_24259`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:314–323`) | `PDA`, `PDA.AcceptingRun`, `countTurns`, `PDA.AcceptsInTurns`, `PDA.AcceptsInTurnBound`, `PDA.AcceptsInFiniteTurns`, `PDA.weakTurnComplexity`, `PDA.acceptTurnComplexity` | `PDA.lean` |
| Lemma 1 (`main.tex:374–392`) | `lemma_minSemilinear_min`, `lemma_minSemilinear_max`, `lemma_minSemilinear_linear`, `lemma_minSemilinear_semilinear`, `isSemilinearSet_maxSlice_pair` | `Semilinear.lean` |
| Lemma 2 (`main.tex:423–439`) | `semilinearFun`, `semilinearFun_isBigO_linear`, `lemma_linearGrow` | `Semilinear.lean` |
| Lemma 3 (`main.tex:507–574`) | `countTurnsPDA`, `countTurnsPDA_sound`, `countTurnsPDA_complete`, `lemma_countTurns`, `countTurnsPDA_parikh_letterBounded`; disproof of literal universal `↔`: `lemma_countTurns_literal_counterexample` | `CountTurns.lean`, `CountTurnsDisproof.lean` |
| Theorem 1 (`main.tex:582–590`) | `decideStrictlyLetterBoundedFiniteTurns`, `decideStrictlyLetterBoundedInTurns`, `theorem_decLetterBounded_finiteTurns`, `theorem_decLetterBounded_inTurns`, `decidableStrictlyLetterBoundedFiniteTurns`, `decidableStrictlyLetterBoundedInTurns` | `MainTheorems.lean` |
| Lemma 4 (`main.tex:636–655`) | `invHomLang`, `lemma_inverseHomomorphism_lang`, `invHomPDA`, `invHomPDA_acceptingRunEquiv`, `invHomPDA_acceptingRunEquiv_numTurns`, `invHomPDA_language`, `lemma_inverseHomomorphism_turns`, `lemma_inverseHomomorphism_acceptsInTurns` | `InverseHomDefs.lean`, `InverseHom.lean` |
| Theorem 2 (`main.tex:708–716`) | `decideWordBoundedFiniteTurns`, `decideWordBoundedInTurns`, `theorem_decWordBounded_finiteTurns`, `theorem_decWordBounded_inTurns`, `decidableWordBoundedFiniteTurns`, `decidableWordBoundedInTurns` | `MainTheorems.lean` |
| Theorem 3 (`main.tex:745–749`) | `theorem_lowerBound` | `MainTheorems.lean` |
| Theorem 4 (`main.tex:831–839`) | `theorem_accept_lowerBound`, `theorem_accept_upperBound` | `MainTheorems.lean` |
| Corollary 1 (`main.tex:886–889`) | `corollary_dpda_lowerBound` | `MainTheorems.lean` |

Concrete non-degenerate joint-hypothesis witnesses are included in `MainTheorems.lean`
(`witness_counterexPDA_joint`, `witness_oneTurnPDA_accepts`, `witness_oneTurnPDA_joint`) and
`CountTurnsDisproof.lean` (`counterexPDA_nonvacuous`).

## Formalization Notes

### Marker-interleaving wording in Lemma 3 (`main.tex:509–511`, `arXiv:2608.24259`)

The statement of Lemma 3 (`main.tex:509–511`, repeated at `main.tex:843–845`)
asserts literally that a string $w \in (\Sigma \cup \{a_0\})^*$ is accepted by $\mathcal{M}_0$ if
and only if $\pi_\Sigma(w)$ is accepted by a computation of $\mathcal{M}$ making exactly
$|w|_{a_0}$ turns. As written with universal quantification over arbitrary interleavings of $a_0$
with $\Sigma$, this biconditional does not hold for general empty-store PDAs under the standing
assumptions of Section 2 (`main.tex:270–296`):

- **Counterexample (`CountTurnsDisproof.lean`)**: `Papers.arxiv_2608_24259.counterexPDA` is a
  3-state deterministic empty-store PDA accepting $\{a^n b^n \mid n \ge 1\}$ in exactly $n$ turns
  (non-vacuity witness: `Papers.arxiv_2608_24259.counterexPDA_nonvacuous`). If any finite-state
  empty-store PDA $\mathcal{M}_0$ satisfied the literal universal biconditional for
  `counterexPDA`, then $L(\mathcal{M}_0) \cap a_0^* a^* b^* = \{a_0^n a^n b^n \mid n \ge 1\}$,
  contradicting the context-free pumping lemma. This is formally proved under standard Lean axioms
  in `Papers.arxiv_2608_24259.lemma_countTurns_literal_counterexample`.
- **Exact formulation proved by the construction (`CountTurns.lean`)**: The paper's construction
  (`main.tex:515–573`), which consumes $a_0$ at each turn step rather than at arbitrary positions in
  $w$, establishes the exact Parikh-preserving equivalence formalized in
  `Papers.arxiv_2608_24259.lemma_countTurns`: for every $u \in \Sigma^*$ and $k \in \mathbb{N}$,
  there exists $w \in L(\mathcal{M}_0)$ with $\pi_\Sigma(w) = u$ and $|w|_{a_0} = k$ if and only
  if $\mathcal{M}$ has an accepting computation on $u$ making $k$ turns (and every accepting
  computation of $\mathcal{M}_0$ on $w$ makes exactly $|w|_{a_0}$ turns).
- **Downstream impact**: Every downstream theorem in the paper (Theorem 1, Theorem 2, Theorem 3,
  Theorem 4, and Corollary 1) uses Lemma 3 exclusively through the Parikh image
  $\psi(L(\mathcal{M}_0))$ and therefore holds unconditionally as stated in `MainTheorems.lean`.

## Module Structure

- `Papers/arxiv-2608.24259/PDA.lean`: Empty-store PDAs, stack-height turns (`countTurns` and
  linear-time phase automaton `countTurnsPhase`), weak and accept turn complexity, `ℕ∞`
  asymptotics, bounded and strictly letter-bounded languages, and Parikh images.
- `Papers/arxiv-2608.24259/Semilinear.lean`: Lemma 1 and Lemma 2 built directly on Mathlib's
  `IsSemilinearSet` and `IsLinearSet`.
- `Papers/arxiv-2608.24259/PresburgerDec.lean`: Constructive Cooper quantifier elimination for
  Presburger arithmetic over `ℤ`/`ℕ` and turn-bound decision procedures `φ_k`, `φ_fin`.
- `Papers/arxiv-2608.24259/CFG.lean`: Finite CFGs (`FinCFG`), emptiness/reachability/reduction,
  Bar-Hillel DFA intersection (`interDFA`), and standard PDA-to-CFG triple construction
  (`pdaToCFG`).
- `Papers/arxiv-2608.24259/Parikh.lean`: Effective Parikh's Theorem for `FinCFG` and `PDA`
  (`cfgParikhRep`, `pdaParikhRep`, `pda_parikhImage_isSemilinearSet`).
- `Papers/arxiv-2608.24259/WordCombinatorics.lean`: Word powers, primitive roots, Fine–Wilf /
  commutativity, cyclic-root decision procedure (`findCyclicRoot`), and decidability of strict
  letter-boundedness (`decideStrictlyLetterBoundedCFG`).
- `Papers/arxiv-2608.24259/PumpCFG.lean`: Left and right pumping-context grammars for active
  nonterminals and non-word-boundedness from non-commuting pumps.
- `Papers/arxiv-2608.24259/WordBoundedDec.lean`: Effective Ginsburg–Spanier (1964) Theorem 5.2
  with constructive bounding-word witness extraction (`decideWordBoundedWithWords`).
- `Papers/arxiv-2608.24259/CountTurns.lean`: Turn-counting PDA `countTurnsPDA` and Lemma 3.
- `Papers/arxiv-2608.24259/CountTurnsDisproof.lean`: Self-contained CFG pumping lemma,
  3-state deterministic `counterexPDA`, and disproof `lemma_countTurns_literal_counterexample`.
- `Papers/arxiv-2608.24259/InverseHomDefs.lean`, `Papers/arxiv-2608.24259/InverseHom.lean`:
  Turn-preserving inverse-homomorphism PDA `invHomPDA`, canonical run equivalence
  `invHomPDA_acceptingRunEquiv`, and Lemma 4.
- `Papers/arxiv-2608.24259/MainTheorems.lean`: All five headline theorems, computable decision
  procedures and `Decidable` instances, and concrete joint-hypothesis witnesses.
- `Papers/arxiv-2608.24259.lean`: Package root re-exporting all submodules.

## Upstream Dependencies

- `Mathlib.Computability.ContextFreeGrammar`, `Mathlib.Computability.DFA`,
  `Mathlib.Computability.Language` (`ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `DFA`,
  `Language`, `KStar.kstar`).
- `Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs`,
  `Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic` (`IsLinearSet`, `IsSemilinearSet`).
- `Mathlib.Analysis.Asymptotics.Defs`, `Mathlib.Analysis.Asymptotics.Lemmas` (`=O[atTop]`,
  `=o[atTop]`).
- `CslibFrontier.Foundations.Computability.ContextFreeGrammar` (`ContextFreeGrammar.Derives.append`,
  `ContextFreeGrammar.derives_map_terminal_iff`, `ContextFreeGrammar.derives_append_iff`).
