# A Generalization of Pseudocomplementation in Semilattices, Lattices and Posets with `0`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ivan Chajda and Helmut Länger**, *"A generalization of
pseudocomplementation in semilattices, lattices and posets with 0"* (`arXiv:2610.35988`).

## Formalization Notes

All numbered lemmas, propositions, corollaries, and theorems in `arXiv:2610.35988` hold as stated.
Two minor typographical slips appear in auxiliary remarks/tables of
`Cha_Lae_Pseudocomplementation.tex` (`arXiv:2610.35988`); neither affects the statement or proof of
any theorem.

### 1. Section 3, Observation `(ii')` following Theorem 3.4 (`Cha_Lae_Pseudocomplementation.tex`, lines 381–384)

- **Source location**: `Cha_Lae_Pseudocomplementation.tex` (`arXiv:2610.35988`), Section 3,
  lines 381–384, immediately following Theorem 3.4:
  > Observe that condition (ii) can be written in the following way:
  > `(ii')` $x \in y^\perp$ if and only if $x \le_1 x^p$.
- **Note**: Condition (ii) of Theorem 3.4 (line 377) states that $x \wedge y = 0$ if and only
  if there exists $z \in y^p$ with $x \le z$, so its set-dominance reformulation has $y^p$ rather
  than $x^p$ on the right-hand side ($x \in y^\perp \iff \{x\} \le_1 y^p$). Taken literally with
  $x^p$, the equivalence $x \in y^\perp \iff \{x\} \le_1 x^p$ fails on any nontrivial poset with $0$
  satisfying the Ascending Chain Condition: for instance, on the two-element Boolean chain
  $\{0, 1\}$ (`Bool`) at $x = 1, y = 0$, one has $1 \in 0^\perp$ since $1 \wedge 0 = 0$, whereas
  $1^p = \{0\}$ and $\{1\} \le_1 \{0\}$ fails since $1 \not\le 0$. Theorem 3.4 itself and its proof
  on lines 386–388 use $y^p$ throughout and hold verbatim (`eq_elemPOp_iff_poset`).
- **Lean counterexample & amended statement** (`Papers/arxiv_2610_35988/Characterization.lean`):
  - Counterexample on `Bool`:
    `Papers.arxiv_2610_35988.not_forall_mem_perpElem_iff_singleton_le1_self_bool`
  - Repaired reformulation:
    `Papers.arxiv_2610_35988.forall_isOrthogonal_iff_exists_le_iff_mem_perpElem_le1` and
    `Papers.arxiv_2610_35988.mem_perpElem_iff_singleton_le1_elemPOp_op`

### 2. Section 4, Remark 4.2, Operator Table for Figure 3 (`Cha_Lae_Pseudocomplementation.tex`, lines 469–476)

- **Source location**: `Cha_Lae_Pseudocomplementation.tex` (`arXiv:2610.35988`), Section 4,
  Remark 4.2, line 474 (table of $x^p$ for the 7-element bounded lattice $\mathbf L$ depicted in
  Figure 3 on lines 441–464).
- **Note**: In the table column for $x = b$, the entry is printed as $b^p = c$ (identifying
  the singleton $\{c\}$ with $c$). In the Hasse diagram of Figure 3 (`0 < a < d < 1`,
  `0 < a < e < 1`, `0 < b < e < 1`, `0 < c < 1`), the principal downsets of $b$ and $d$ are
  $\downarrow b = \{0, b\}$ and $\downarrow d = \{0, a, d\}$, so $b \wedge d = 0$ (consistent with
  the column $x = d$ of the same table, which lists $d^p = \{b, c\}$). Consequently
  $b^\perp = \{0, a, c, d\}$, whose incomparable maximal elements give $b^p = \{c, d\}$ rather than
  $\{c\}$. Remark 4.2's main conclusion — that $\Theta_p$ is not a lattice congruence on Figure 3,
  witnessed by $a^p = \{b, c\} = d^p$ while $(a \vee b)^p = e^p = \{c\} \ne \{0\} = 1^p =
  (d \vee b)^p$ — is unaffected and holds verbatim.
- **Lean counterexample & amended statement** (`Papers/arxiv_2610_35988/Glivenko.lean`):
  - Counterexample to $b^p = \{c\}$ on `Fig3Lattice`:
    `Papers.arxiv_2610_35988.Fig3Lattice.elemPOp_b_ne_singleton_c`
  - Exact evaluation $b^p = \{c, d\}$ and non-congruence proof on `Fig3Lattice`:
    `Papers.arxiv_2610_35988.Fig3Lattice.elemPOp_b`,
    `Papers.arxiv_2610_35988.Fig3Lattice.glivenkoRel_a_d`,
    `Papers.arxiv_2610_35988.Fig3Lattice.not_glivenkoRel_sup_b`, and
    `Papers.arxiv_2610_35988.Fig3Lattice.not_isGlivenkoCongruence`

## Source & Attribution

- **Title**: *A generalization of pseudocomplementation in semilattices, lattices and posets with 0*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2026 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35988 (`arXiv:2610.35988v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every definition, lemma, proposition, corollary, theorem, remark, operator table, and counterexample
lattice in Sections 1–4 of `arXiv:2610.35988` (including all eight Hasse diagrams in Figures 1–8
and the infinite subset lattice of Remark 3.5) is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem
axioms. All paper-specific declarations live inside `namespace Papers.arxiv_2610_35988`.

## Module Structure & Section Mapping

| Source section (`Cha_Lae_Pseudocomplementation.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2610_35988.lean` | Re-exports all three section modules |
| Sections 1–2 (lines 83–314) | `Papers/arxiv_2610_35988/Operator.lean` | Orthogonality $a \perp b$ (`IsOrthogonal`), annihilators $a^\perp$ and $A^\perp$ (`perpElem`, `perpSet`), pseudocomplemented posets (`IsPseudocomplementOf`, `IsPseudocomplementedPoset`), generalized pseudocomplementation $A^p = \mathrm{Max}(A^\perp)$ and $a^p$ (`pOp`, `elemPOp`), dominance relations $\le_1$ and $=_1$ (`SetLe1`, `SetEq1`), Figures 1–2 (`Fig1Lattice`, `Fig2Lattice`), Lemmas 2.1–2.2, Proposition 2.3, Corollary 2.4, Remark 2.5, and Lemmas 2.6–2.7 with strictness witnesses |
| Section 3 (lines 315–407) | `Papers/arxiv_2610_35988/Characterization.lean` | Characterizations of $^p$ on bounded meet-semilattices (`eq_elemPOp_iff_boundedSemilatticeInf`) and posets with $0$ (`eq_elemPOp_iff_poset`) satisfying the Ascending Chain Condition (`WellFoundedGT`), Proposition 3.2 on $a^{pp} = \{a\}$, greatest elements of nonempty join-semilattices with ACC (`exists_isTop_of_semilatticeSup_acc`), $0$-distributive and completely $0$-distributive lattices (`IsCompletelyZeroDistributive`), and Remark 3.5 including `FiniteOrUnivNat` |
| Section 4 (lines 408–752) | `Papers/arxiv_2610_35988/Glivenko.lean` | Glivenko equivalence $\Theta_p$ (`glivenkoRel`, `glivenkoSetoid`), classical `ComplPseudocomplementedLattice` skeleton bridge, meet-semilattice congruence compatibility (`InfCon`, `glivenkoInfCon`), lattice-congruence characterization (`isGlivenkoCongruence_iff_forall_sup_inf_eq_bot`), complemented-quotient and modular-quotient characterizations (`complementedLattice_glivenkoQuotient_iff`, `isModularLattice_glivenkoQuotient_iff`), and Figures 3–8 (`Fig3Lattice`–`Fig8Lattice`) |
