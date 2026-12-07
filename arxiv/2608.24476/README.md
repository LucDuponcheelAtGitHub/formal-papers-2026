# Iterating the Lehmer Code on Inversion Sequences: Catalan Fixed Points and Finite Stabilization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.24476v2`, verified under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite stabilization*
- **Author(s)**: Julian Allagan, Shanzhen Gao, Benjamin Testart
- **Copyright**: Copyright © 2026 Julian Allagan, Shanzhen Gao, Benjamin Testart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24476 (`arXiv:2608.24476v2`, `v2.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, examples, lemmas, propositions, theorems, and corollaries
in Sections 2–6 of `v2.tex` (`arXiv:2608.24476v2`), including the two inline TikZ diagrams
(Figure 1 and Figure 2) and Corollary 5.2 (the Section 5 D-finite semi-Baxter recurrence for
$|I_{n,1}|$), are formalized and proved under standard Lean axioms inside
`namespace Papers.arxiv_2608_24476` on canonical shared carriers (`Combinatorics.InversionSequence`,
`Equiv.Perm`, `PatternPerm`, `DyckWord`, and `catalan`).

Section 7 (`Conclusion and open problems`) poses three open research problems (Problem 7.1 on the
asymptotic growth of $\mathbb{E}[T_n]$, Problem 7.2 on generating functions/asymptotics of
$|I_{n,k}|$ for $k \ge 2$, and Problem 7.3 on intrinsic structural characterizations of $S_{n,k}$
and $I_{n,k}$ for $k \ge 2$) rather than proved theorems; the objects $T_n$, $\mathbb{E}[T_n]$,
$S_{n,k}$, and $I_{n,k}$ appearing in those problems are formalized in `Defs.lean` and
`StabilizationDynamics.lean`. In Table 1, exact-round counts $E_{n,k}$ are defined for all
$n, k \ge 0$ with general structural identities proved for all $n$ and explicit row evaluations
verified for $1 \le n \le 4$.

## Module Structure

### Shared `PaperLib` Prerequisites

- `PaperLib/Combinatorics/ParkingFunction/MonotoneInversion.lean`: bijection between monotone
  inversion sequences and Dyck area vectors (`monotoneEquivDyckAreaVec`), Catalan cardinality
  `card_monotone`, and coordinate sorting `Combinatorics.InversionSequence.sort`.
- `PaperLib/Combinatorics/PermutationPattern/CatalanAvoidance.lean`: recursive pivot
  decomposition `Equiv.Perm.avoids312SplitEquiv` and Simion–Schmidt Catalan enumeration
  `Equiv.Perm.card_avoidsPattern_perm312_eq_catalan` for all six classical $3$-letter patterns.

### Paper Formalization (`Papers/arxiv_2608_24476/`, exported by `Papers/arxiv_2608_24476.lean`)

- `Defs.lean` (Section 2): patterns `101` and `201` (`Contains101`, `Avoids101`, `Contains201`,
  `Avoids201`), the left-rank Lehmer operator $\Theta$ (`lehmerTheta`, `lehmerThetaInt`,
  `invSeqTheta`), bijection `lehmerThetaEquivInversionSequence` (Proposition 2.5),
  order preservation (Proposition 2.7), stabilization sets $FP_n$, $S_{n,k}$, $I_{n,k}$, and
  Section 2 examples (Example 2.4).
- `StabilizationBounds.lean` (Section 3): zero preservation (Proposition 3.1), value increase
  (Proposition 3.2), local stability (Proposition 3.3), threshold stabilization (Proposition 3.4),
  universal stabilization in $n - 2$ steps (Proposition 3.5), $n = 5$ orbit (Example 3.6), and
  sharpness for $n \ge 3$ (Proposition 3.7).
- `FixedPoints.lean` (Section 4): saturated entries, leftmost maximum to rightmost saturated
  correspondence (Proposition 4.2), fiber characterization (Proposition 4.3), fixed-image
  criterion (Corollary 4.4), and the value-saturation + $101$-avoidance characterization of $FP_n$
  (Theorem 4.5).
- `DyckBijection.lean` (Section 4): unique decomposition of fixed points (Lemma 4.6), zero-ending
  bijection (Lemma 4.7), Catalan enumeration $|FP_n| = C_n$ (Theorem 4.8), and the explicit
  recursive bijection $\Phi : FP_n \simeq \mathcal{D}_n$ (Theorem 4.9 and Figure 1).
- `OneStepStabilization.lean` (Section 5): $(101, 201)$-avoidance characterization of one-step
  stabilization (Theorem 5.1), Catalan enumeration of $S_{n,1}$ (Corollary 5.3), and
  prefix/extension parameters $(p(\sigma), q(\sigma))$ for $I_{n,1}$.
- `SemiBaxterTree.lean` (Section 5): generating-tree child equivalence `semiBaxterChildEquiv`
  and bivariate polynomial kernel recurrence `semiBaxterBiv_succ_mul` for $I_{n,1}$.
- `SemiBaxterElimination.lean`, `SemiBaxterDerivations.lean`, `SemiBaxterPolyT.lean`,
  `SemiBaxterCerts.lean`, `SemiBaxterInvariance.lean`, and `SemiBaxterRecurrence.lean`
  (Section 5): power-series kernel functional equation, algebraic kernel roots over `RatFunc ℚ`,
  differential elimination, and Corollary 5.2 (the Section 5 D-finite recurrence for the
  semi-Baxter numbers $|I_{n,1}|$).
- `StabilizationDynamics.lean` (Section 6 & Section 6.1): failure of classical pattern closure for
  $\bigcup_{n \ge 0} S_{n,2}$ (Proposition 6.1), nonlocal region characterization of $S_{n,2}$
  (Proposition 6.2 and Figure 2), stabilization time $T_n$, exact-round counts $E_{n,k}$, uniform
  probability/expectation identities, and Table 1 rows $1 \le n \le 4$.
- `CatalanBound.lean` (Section 6.2): joint injectivity of $(\mathrm{sort}, \Theta)$ (Lemma 6.3),
  the Catalan power bound $|S_{n,k}| \le C_n^k$ (Theorem 6.4), and the exponential corollary
  $|S_{n,k}| \le (4^k)^n$.
