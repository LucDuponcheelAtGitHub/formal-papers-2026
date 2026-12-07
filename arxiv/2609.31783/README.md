# Characterizing Steiner Systems via Betti Numbers of Monomial Ideals (`arXiv:2609.31783`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization (under standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`) of Guillermo Alesandroni, Christopher Chin, and
Noah Ripke, *Characterizing Steiner systems via Betti numbers of monomial ideals*
(`arXiv:2609.31783`).

## Formalization Notes

Statement discrepancies observed between `arXiv:2609.31783` (`main.tex`) and the formal Lean 4
statements.

### 1. Missing Lower Bound `q ≥ 2` in the Algebraic Prime Power Conjecture and Projective-Plane Equivalence

- **Source locations (`arXiv:2609.31783`, `main.tex`)**:
  - Abstract (lines 85–86): all-degrees formulation over $S = K[x_1, \dots, x_{q^2+q+1}]$
    asserting that a squarefree monomial ideal $M$ generated in uniform degree $q + 1$ with
    $\betti_s(S/M) = \binom{q^2+q+1}{s}$ for $s = 0, \ldots, q$ forces $q$ to be a prime power.
  - Section 1 (line 99): remark stating that systems $S(2, q + 1, q^2 + q + 1)$ are equivalent to
    projective planes of order $q$, and formulating the Prime Power Conjecture as: an
    $S(2, q + 1, q^2 + q + 1)$ exists if and only if $q$ is a prime power.
  - Section 3, Algebraic Prime Power Conjecture (lines 336–345, and parenthetical note line
    347): two-Betti formulation asserting that a squarefree monomial ideal $M$ of degree $q + 1$
    in $S = K[x_1, \dots, x_{q^2+q+1}]$ with $\betti_1(S/M) = q^2 + q + 1$ and
    $\betti_q(S/M) = \binom{q^2+q+1}{q}$ forces $q$ to be a prime power.
- **Note**: In line 347, the authors note that for $k = q + 1$ and $n = q^2 + q + 1$, the
  hypothesis $n > (k - 1)^2$ of Theorem D holds for all $q$, as does $q^2 + q + 1 \geq q + 1$.
  However, Theorem D also assumes $k \geq 3$, which is equivalent to $q \geq 2$. Neither the
  Abstract, Section 1 (line 99), nor the Algebraic Prime Power Conjecture in Section 3 specifies
  $q \geq 2$ (nor even $q \geq 1$). At $q = 1$ (where $k = 2$ and $n = 3$), the complete family of
  all $2$-subsets of $[3]$ forms a valid Steiner system $S(2, 2, 3)$ (whose block ideal over any
  field $K$ has degree $q + 1 = 2$ and satisfies $\betti_s(S/M) = \binom{3}{s}$ for $s \in \{0, 1\}$,
  in particular $\betti_1(S/M) = 3 = 1^2 + 1 + 1$ and $\betti_1(S/M) = \binom{3}{1}$), yet $q = 1$
  is not a prime power and no nondegenerate projective plane of order $1$ exists. At $q = 0$
  (where $k = 1$ and $n = 1$), the singleton block $\{\{1\}\}$ on $[1]$ generates a degree-$1$
  squarefree monomial ideal $(x_1) \subset K[x_1]$ with $\betti_0(S/M) = \binom{1}{0} = 1$ and
  $\betti_1(S/M) = 1 = 0^2 + 0 + 1$, yet $0$ is not a prime power.
- **Formal Lean counterexamples** (`Papers/arxiv_2609_31783/GeneralTwoDesign.lean`):
  - `Papers.arxiv_2609_31783.counterexample_line99_steiner_projective_q_one` and
    `Papers.arxiv_2609_31783.not_forall_exists_steinerSystem_imp_isPrimePow`: explicit $q = 1$
    witness $S(2, 2, 3)$ refuting the unguarded Section 1 equivalence and implication.
  - `Papers.arxiv_2609_31783.counterexample_algebraicPrimePower_q_one` and
    `Papers.arxiv_2609_31783.counterexample_algebraicPrimePower_q_zero`: explicit $q = 1$ and
    $q = 0$ squarefree block ideals over an arbitrary field `K` satisfying all Betti and degree
    conditions of the preprint's conjecture while failing `IsPrimePow q`.
  - `Papers.arxiv_2609_31783.not_algebraicPrimePower_without_two_le` and
    `Papers.arxiv_2609_31783.not_algebraicPrimePowerAbstract_without_two_le`: formal disproofs
    of both unguarded Algebraic Prime Power Conjecture formulations over every field `K`.
- **Repaired formalized statements** (`Papers/arxiv_2609_31783/GeneralTwoDesign.lean`):
  Adding `2 ≤ q` gives exact equivalence with `Configuration.PrimePowerConjecture`:
  - `Papers.arxiv_2609_31783.AlgebraicPrimePowerStatement`,
    `Papers.arxiv_2609_31783.algebraicPrimePowerStatement_iff_primePowerConjecture`
  - `Papers.arxiv_2609_31783.AlgebraicPrimePowerAbstractStatement`,
    `Papers.arxiv_2609_31783.algebraicPrimePowerAbstractStatement_iff_primePowerConjecture`
  - `Papers.arxiv_2609_31783.primePowerConjecture_iff_exists_steinerSystem`

### 2. Formalization Notes on Routine Ambient Bounds

- In Section 5, `Lemma 6'`, `Theorem 7'`, and `Corollary 8'` require the ambient hypothesis `2 ≤ t`
  and `t < k` stated in Lemma 6' (lines 430–432) so that the `(t - 1)`-shadow design is injective
  and non-collapsed (`t - 1 ≥ 1`). The sharpness witnesses
  `Papers.arxiv_2609_31783.witness_t_one_sharpness_theorem7'` and
  `Papers.arxiv_2609_31783.witness_t_one_sharpness_corollary8'` in `GeneralSteiner.lean` illustrate
  the degenerate `0`-shadow collapse when `t = 1`.
- Routine ambient parameters (such as `2 ≤ k` in `Theorem 7`, `4 < n` in `Theorem 11`, and exact
  natural-number divisibility guards alongside division-free multiplicative and rational-division
  variants) are kept explicit in every Lean signature.

## Source & Attribution

- **Title**: Characterizing Steiner systems via Betti numbers of monomial ideals
- **Authors**: Guillermo Alesandroni, Christopher Chin, Noah Ripke
- **Copyright**: Copyright © 2026 the authors (original preprint)
- **Source**: [`https://arxiv.org/abs/2609.31783v1`](https://arxiv.org/abs/2609.31783v1) (`arXiv:2609.31783v1`)
- **Source Paper License**: CC BY 4.0 —
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided on an "as-is"
  basis without warranties or conditions of any kind (see Section 5 of the CC BY 4.0 Public
  License).
- **Modification / Adaptation Notice**: This Lean 4 formalization (together with `README.md`,
  `## Formalization Notes`, and the companion general infrastructure modules) is an AI-generated adaptation
  translating the mathematical definitions, statements, and proofs of the preprint into
  machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Mathematical Notes

- **Verified axioms**: Every theorem in `Papers.arxiv_2609_31783` uses strictly standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Source scope**: Formalizes all theorems, lemmas, propositions, corollaries, conjectures, and
  illustrative examples in `arXiv:2609.31783`.
- **Betti numbers and Taylor resolutions**: Total Betti numbers
  `Papers.arxiv_2609_31783.bettiNumber K I i` are formalized canonically via
  `TauCeti.mvPolyTotalBetti` and bridged to graded total Betti numbers `TauCeti.polyTotalBetti`
  via `ULift`, while the explicit Taylor complex and projective resolution establish
  `r`-cover-freeness equivalences unconditionally.
- **Boundary condition `2 ≤ q` in the Algebraic Prime Power Conjecture**: The preprint's Abstract
  (lines 85–86) and Section 3 (lines 336–345) omit a lower bound on `q` when reformulating the
  Prime Power Conjecture, and Section 1 (line 99) equates `S(2, q + 1, q ^ 2 + q + 1)` with
  projective planes of order `q` without `2 ≤ q`. Both statements fail at `q = 1` (and both
  unguarded algebraic formulations also fail at `q = 0`), so
  `Papers.arxiv_2609_31783.AlgebraicPrimePowerStatement`,
  `Papers.arxiv_2609_31783.AlgebraicPrimePowerAbstractStatement`, and
  `Papers.arxiv_2609_31783.primePowerConjecture_iff_exists_steinerSystem` include `2 ≤ q` and
  prove exact equivalence with `Configuration.PrimePowerConjecture`, alongside explicit `q = 1, 0`
  counterexamples in `GeneralTwoDesign.lean` and `## Formalization Notes`.

## Section-to-Module Map

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 1 (Preliminaries), Section 2 (Lemma 5, Defs), Section 4 (Shadow Defs) | [`Defs.lean`](Papers/arxiv_2609_31783/Defs.lean) | `IsSteinerSystem`, `blockIdeal`, `bettiNumber`, `lemma5_forall`, `lemma5_of_le`, `IsPrivate`, `IsPublic`, `IsUncovered`, `privateBlock`, `shadowDesign`, `shadowBlocks`, `shadowIdeal`, `lemma5_shadowIdeal_forall` |
| Section 2 (`STS(n)`) | [`STS.lean`](Papers/arxiv_2609_31783/STS.lean) | `lemma6`, `theorem7`, `lemma8`, `lemma9`, `corollary10`, `theorem11`, `witness_fano_theorem11`, `witness_theorem11_finFour_sharpness` |
| Section 3 (`S(2, k, n)` and Prime Power Conjecture), Abstract & Sec. 1 line 99 | [`GeneralTwoDesign.lean`](Papers/arxiv_2609_31783/GeneralTwoDesign.lean) | `lemmaA`, `lemmaB`, `theoremC`, `theoremD`, `witness_pg23_theoremD`, `IsUniformSquarefreeMonomialIdeal`, `AlgebraicPrimePowerStatement`, `AlgebraicPrimePowerAbstractStatement`, `algebraicPrimePowerStatement_iff_primePowerConjecture`, `counterexample_algebraicPrimePower_q_one`, `counterexample_algebraicPrimePower_q_zero`, `counterexample_line99_steiner_projective_q_one` |
| Section 4 (`SQS(n)`) | [`SQS.lean`](Papers/arxiv_2609_31783/SQS.lean) | `example_shadowDesign_finSix`, `proposition2'`, `lemma3'`, `(t, k)` double-counting API, `theorem4'`, `corollary5'`, `boolQuadBlocks`, `fin16BoolQuadBlocks`, `witness_sqs16_corollary5'` |
| Section 5 (`S(t, k, n)`) | [`GeneralSteiner.lean`](Papers/arxiv_2609_31783/GeneralSteiner.lean) | `lemma6'`, `theorem7'`, `corollary8'`, `witness_ag42_corollary8'`, `witness_t_one_sharpness_theorem7'`, `witness_t_one_sharpness_corollary8'` |
| Umbrella entrypoint | [`../arxiv-2609.31783.lean`](Papers/arxiv_2609_31783/) | Re-exports `Defs`, `STS`, `GeneralTwoDesign`, `SQS`, and `GeneralSteiner` |
| Statement discrepancies | `## Formalization Notes` | Guard `2 ≤ q` in the Algebraic Prime Power Conjecture and Section 1 projective-plane equivalence |

## Reusable General Infrastructure

General reusable modules added alongside this paper formalization:

- `PaperLib/RingTheory/GradedResolution/TotalBetti.lean`: ungraded total Betti numbers
  `TauCeti.mvPolyTotalBetti`, `ProjectiveResolution` Betti bounds, residue-field `Hom` criteria,
  and graded-ungraded / `ULift` comparison.
- `PaperLib/RingTheory/GradedResolution/TaylorResolution.lean`: Taylor complex and explicit
  projective resolution of finitely generated monomial ideals, `MvPolynomial.IsCoverFreeMonomialIdeal`,
  cover-free set-family bridge, and total Betti characterizations.
- `PaperLib/Combinatorics/Configuration/PrimePowerConjecture.lean`: canonical open-conjecture
  predicate `Configuration.PrimePowerConjecture`, `2 ≤ q` Steiner `2`-design equivalence, affine
  plane / complete-MOLS equivalences, finite-field realizations, and `q = 1` sharpness witness.
