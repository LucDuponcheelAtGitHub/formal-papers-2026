# Large Sets of Mutually Orthogonal Quantum Latin Squares

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Large sets of mutually orthogonal quantum Latin squares* by Simeon Ball
and Robin Simoens (`arXiv:2607.12933v2`), inside `namespace Papers.arxiv_2607_12933`.

## Formalization Notes

The notes below record two compiled-source statement discrepancies and edge-case clarifications
encountered while formalizing Simeon Ball and Robin Simoens, *Large sets of mutually orthogonal
quantum Latin squares* (`arXiv:2607.12933v2`, `large_sets_of_MOQLS.tex`), together with their
compiling counterexample and formalization repairs under standard Lean axioms.

### 1. Multiplication Order in the Slope Square $\Phi^{(m)}$ Over Non-Commutative Frobenius Rings

- **Source location**: `large_sets_of_MOQLS.tex`, Section 2.5
  (lines 233–235) and Section 4, inline definition of $\Phi^{(m)}$ (line 359) and Lemma 14
  (lines 362–373), used in Theorem 6 (lines 113–115 and proof at lines 375–377).
- **Note**: Section 2.5 defines a finite Frobenius ring $R$ of order $n$ as a
  finite ring with identity admitting a generating additive character
  $\chi : (R, +) \to (\mathbb{T}, \cdot)$, without requiring $R$ to be commutative. Given a
  permutation $f : R \to R$, Definition 11 (lines 319–322) sets
  $$\psi_{ij}^{(f)} = \frac{1}{\sqrt{n}} \sum_{x \in R} \chi(i f(x) + j x)\ket{x}.$$
  Line 359 then defines, for $m \in R^*$, the classical quantum Latin square
  $\Phi^{(m)} = (\phi_{ij}^{(m)})$ with left-multiplied index $\phi_{ij}^{(m)} = \ket{mi + j}$, and
  Lemma 14 asserts that if both $f$ and $x \mapsto f(x) - mx$ are
  permutations of $R$, then $\Psi^{(f)}$ and $\Phi^{(m)}$ are orthogonal. In the proof of Lemma 14
  (lines 370–371), the condition written as $mi + j = km + \ell$ is used to substitute
  $j - \ell = -(i - k)m$ into
  $$\sum_{x \in R} \chi((j - \ell)x + (i - k)f(x)) = \sum_{x \in R} \chi((i - k)(f(x) - mx)),$$
  which requires right multiplication $im + j = km + \ell$ when $R$ is non-commutative.
- **Counterexample on genuine carriers**: Formalized in
  `Papers.arxiv_2607_12933.not_orthogonal_frobeniusQLS_leftSlopeQLS_mat2_f2`
  (`Papers/arxiv_2607_12933/FrobeniusConstruction.lean`). Over the non-commutative finite Frobenius
  ring $R = M_2(\mathbb{F}_2)$ (`Matrix (Fin 2) (Fin 2) (ZMod 2)`, of order $16$, with generating
  character $\chi(X) = (-1)^{\mathrm{tr}(X)}$ given by
  `Matrix.traceCircleChar (k := Fin 2) (ZMod.toCircle (N := 2))`), take the invertible matrix
  $$m = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} \in R^*$$
  (`mat2F2Unit`, satisfying $m^2 - m = I_2$) and the permutation $f(X) = m^2 X$ (`mat2F2Map`). Then
  $X \mapsto f(X) - m X = X$ is also a permutation of $R$, so all standing and local hypotheses of
  Section 2.5 and Lemma 14 hold. However, for
  $$s = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \neq 0, \qquad j_0 = ms,$$
  one has $ms + j_0 = 0 = m \cdot 0 + 0$ and $s m^2 + j_0 = 0$, so both $\Psi^{(f)}$ and the
  left-multiplied square $\Phi^{(m)}$ (`leftSlopeQLS mat2F2Unit`) take identical unit-vector values
  at the distinct cells $(s, j_0)$ and $(0, 0)$, giving inner product $1 \neq 0$.
- **Formalization repair**: In `Papers/arxiv_2607_12933/FrobeniusConstruction.lean`, we define both
  the right-multiplied classical square $\tilde{\Phi}^{(m)}_{ij} = \ket{im + j}$
  (`Papers.arxiv_2607_12933.rightSlopeQLS`) and the literal left-multiplied square
  $\Phi^{(m)}_{ij} = \ket{mi + j}$ (`Papers.arxiv_2607_12933.leftSlopeQLS`):
  1. Using `rightSlopeQLS`, the Fourier isotopy
     (`Papers.arxiv_2607_12933.isotopic_frobeniusQLS_rightSlopeQLS`), Lemma 14
     (`Papers.arxiv_2607_12933.frobeniusQLS_orthogonal_rightSlopeQLS`), and Theorem 6
     (`Papers.arxiv_2607_12933.exists_moqls_of_frobenius_slopes_carrier` and
     `Papers.arxiv_2607_12933.exists_moqls_of_frobenius_slopes`) hold unconditionally for every
     finite Frobenius ring $R$, commutative or non-commutative.
  2. When $m$ commutes with $R$ (`∀ i : R, Commute (m : R) i`, in particular over every commutative
     finite Frobenius ring such as $\mathbb{Z}/n\mathbb{Z}$ and $\mathbb{F}_q$), `leftSlopeQLS` and
     `rightSlopeQLS` coincide, and both the Fourier isotopy
     (`Papers.arxiv_2607_12933.isotopic_frobeniusQLS_leftSlopeQLS`) and Lemma 14
     (`Papers.arxiv_2607_12933.frobeniusQLS_orthogonal_leftSlopeQLS`) hold literally as written.

### 2. Non-Emptiness Hypothesis on the Slope Set $M$ in Theorem 6

- **Source location**: `large_sets_of_MOQLS.tex`, Section 1, Theorem 6 (lines 113–115) and
  Section 4, proof of Theorem 6 (line 376).
- **Note**: Theorem 6 states that if $M \subseteq R$ satisfies the permutation and
  invertible-difference conditions, then there exist $|M|$ MOQLS$(n)$, exactly one of which is
  non-classical. The proof immediately begins with "Let $m \in M$", implicitly assuming that $M$ is
  non-empty; in the degenerate case $M = \emptyset$, one has $|M| = 0$ and no empty family can
  contain a unique non-classical square.
- **Formalization clarification**: In `Papers/arxiv_2607_12933/FrobeniusConstruction.lean`,
  `Papers.arxiv_2607_12933.exists_moqls_of_frobenius_slopes_carrier`,
  `Papers.arxiv_2607_12933.exists_moqls_of_frobenius_slopes`, and
  `Papers.arxiv_2607_12933.existsNonclassicalMOQLS_of_frobenius_slopes` explicitly include the
  edge-case hypothesis `M.Nonempty`. Every downstream application (including Corollary 7 and the
  single-square construction `existsNonclassicalMOQLS_one_of_four_le`) supplies a non-empty set
  $M$.

## Source & Attribution

- **Title**: *Large sets of mutually orthogonal quantum Latin squares*
- **Author(s)**: Simeon Ball, Robin Simoens
- **Copyright**: Copyright © 2026 Simeon Ball, Robin Simoens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12933 (`arXiv:2607.12933`, formalized version `arXiv:2607.12933v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

- **Unconditional main results and supporting theorems**: Every new theorem, lemma, construction,
  corollary, and example of `arXiv:2607.12933v2` — together with the classical literature results
  invoked in its proofs — is proved unconditionally in `Papers.arxiv_2607_12933` and its
  supporting `PaperLib` modules:
  - Classicality of $(n - 1)$-MOQLS of order $n$ and $M(n) \le n - 2$
    (`isClassicalFamily_of_card_sub_one`, `maxNonclassicalMOQLS_le_sub_two`), binary patterns, the
    $4 \times 4$ Hadamard-block quantum Latin square pattern table, and quantum sudoku rules \#1–\#3.
  - Small-order classicality ($n \le 3$) and the twisted Kronecker product construction yielding a
    non-classical $\min(t_1, t_2)$-MOQLS$(n_1 n_2)$ whenever $\min(t_1, t_2) \ge 2$
    (`existsNonclassicalMOQLS_mul_of_min_ge_two`, `le_maxNonclassicalMOQLS_mul`).
  - Shrikhande's 1961 MOLS completion theorem extending $(n - 3)$-MOLS$(n)$ to $(n - 1)$-MOLS$(n)$
    for $n \neq 4$ (`exists_extend_mols_sub_three`) and $(n - 2)$-MOLS$(n)$ for all $n$
    (`exists_extend_mols_sub_two`), plus the weight-two unitary reduction (Lemma 10,
    `exists_isClassical_orthogonal_of_vecWeight_le_two`, `exists_weight_one_reduction_pinned`).
  - **Theorem 5**: Any set of $n - 2$ MOQLS of order $n \ge 3$ is classical,
    hence $M(n) \le n - 3$ (`isClassicalFamily_of_card_sub_two`, `isClassicalFamily_fin_sub_two`,
    `maxNonclassicalMOQLS_le_sub_three`) and $M(4) = 1$ (`maxNonclassicalMOQLS_four`).
  - **Theorem 6**: Generating characters of finite Frobenius rings
    ($\mathbb{Z}/n\mathbb{Z}$, $\mathbb{F}_q$, and $M_k(R)$), character orthogonality
    (Lemma 8), the quantum Latin square $\Psi^{(f)}$ (Definition 11,
    Lemma 12), classicality characterization (Lemma 13), Fourier
    isotopy, slope orthogonality (Lemma 14 — see `## Formalization Notes` for the
    non-commutative multiplication-order repair and $M_2(\mathbb{F}_2)$ counterexample), and
    existence of $|M|$ MOQLS$(n)$ with a unique non-classical square
    (`exists_moqls_of_frobenius_slopes`).
  - **Corollary 7 and unconditional odd-order pairs**: Undetermined
    directions over $\mathbb{F}_q$, Megyesi's multiplicative-subgroup indicator (Example 15,
    determining $q + 1 - |H|$ directions), Rédei's $(q + 3)/2$ direction lower bound for prime
    order, construction of $d - 1$ MOQLS$(q)$ with a unique non-classical square for every proper
    divisor $d \neq 1$ of $q - 1$ (`exists_moqls_prime_pow_of_proper_divisor`), the odd prime-power
    bound $(q - 3)/2 \le M(q)$ for $q \ge 7$ (`odd_prime_pow_le_maxNonclassicalMOQLS`), the
    unconditional characterization that a non-classical QLS$(n)$ exists if and only if $n \ge 4$
    (`exists_nonclassical_qls_iff`), unconditional existence of a non-classical $2$-MOQLS$(n)$ and
    bounds $2 \le M(n) \le n - 2$ for every odd integer $n \ge 7$
    (`existsNonclassicalMOQLS_two_of_odd`, `old_bounds_seven_le_of_odd`, discharging the odd-order
    case of `arXiv:2606.27758` from Theorem 6, Corollary 7, and the twisted product), and
    unconditional bounds on $M(n)$ for $n \in \{2, 3, 4, 7, 9, 11, 12, 13, 15, 16, 17\}$.
- **Explicit `Prop` hypotheses for cited unrefereed preprints**: Items 2 and 3 of the third
  introductory background theorem (`large_sets_of_MOQLS.tex`, lines 78–84) and the small-order table
  entries at $n \in \{5, 6, 8, 10, 14\}$ in Tables 1 and 2 cite results from two unrefereed
  preprints (`arXiv:2507.20154` and `arXiv:2603.02334`) for order $5$, order $6$, even orders
  $n \ge 8$, and triples for $n \ge 16$.
  In `Papers/arxiv_2607_12933/BoundsAndSummary.lean`, those conditional threshold and table
  theorems (`existsNonclassicalMOQLS_two_iff`, `two_le_maxNonclassicalMOQLS_iff`,
  `three_le_maxNonclassicalMOQLS_of_sixteen_le`, `maxNonclassicalMOQLS_five`,
  `maxNonclassicalMOQLS_six`, `bounds_eight`, `bounds_ten`, `bounds_fourteen`,
  `old_bounds_seven_le`, `old_bounds_sixteen_le`) take the exact underlying `Prop` statements
  (`¬ QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 5`, `¬ QuantumLatinSquareOn.ExistsMOQLS 2 6`,
  `QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 n` for $n \in \{8, 10, 14\}$ or even $n \ge 8$,
  and `∀ n ≥ 16, QuantumLatinSquareOn.ExistsNonclassicalMOQLS 3 n`) directly as explicit binders.
- **Concluding remark on order $10$ (Section 5, line 424)**: The remark deducing the non-existence
  of $7$ MOLS$(10)$ from Shrikhande's completion theorem and the non-existence of a finite
  projective plane of order $10$ (where the source parenthetically cites Bruck–Ryser 1949; order
  $10 = 1^2 + 3^2$ was excluded computationally by Lam, Thiel, and Swiercz, *Canad. J. Math.* 41
  (1989), 1117–1123) is formalized directly from `¬ Configuration.ExistsFiniteProjectivePlane 10` in
  `not_exists_seven_mols_ten_of_not_existsFiniteProjectivePlane`.

## Module Structure

- `Papers/arxiv_2607_12933.lean`: Top-level umbrella re-exporting all seven paper modules.
- `Papers/arxiv_2607_12933/PatternsAndSudoku.lean`: Binary patterns of vectors, matrices, unitary
  matrices, and quantum Latin squares; the $4 \times 4$ Hadamard-block pattern example; quantum
  sudoku rules \#1–\#3; and classicality of $(n - 1)$-MOQLS ($M(n) \le n - 2$).
- `Papers/arxiv_2607_12933/TwistedProduct.lean`: Classicality of quantum Latin squares of order
  $n \le 3$ ($M(3) = 0$) and the twisted Kronecker product construction for non-classical MOQLS of
  composite order $n_1 n_2$.
- `Papers/arxiv_2607_12933/WeightTwoReduction.lean`: Shrikhande MOLS completion bridges (Theorem 9)
  and Lemma 10 reducing any quantum Latin square of maximum entry weight at most $2$ to a classical
  square preserving orthogonality and entry supports.
- `Papers/arxiv_2607_12933/DeficiencyTwoClassical.lean`: Proof of Theorem 5 that
  every set of $n - 2$ MOQLS of order $n \ge 3$ is classical, the upper bound $M(n) \le n - 3$, the
  exact value $M(4) = 1$, and the Section 5 projective-plane non-existence bridge.
- `Papers/arxiv_2607_12933/FrobeniusConstruction.lean`: Proof of Lemma 8,
  Definition 11, Lemma 12, Lemma 13, Fourier isotopy, Lemma 14, the
  non-commutative $M_2(\mathbb{F}_2)$ counterexample, and Theorem 6.
- `Papers/arxiv_2607_12933/PrimePowerDirections.lean`: Finite-field undetermined directions,
  Megyesi's subgroup indicator (Example 15), Rédei's prime-order direction bound,
  Corollary 7, and the odd prime-power lower bound
  $(q - 3)/2 \le M(q)$.
- `Papers/arxiv_2607_12933/BoundsAndSummary.lean`: Introductory threshold characterizations
  (including unconditional odd-order $2$-MOQLS existence for all odd $n \ge 7$), unconditional
  small-order bounds, and the Table 1 and Table 2
  bound theorems for $2 \le n \le 17$.

### Companion `PaperLib` Modules

- `PaperLib/Combinatorics/LatinSquare/MolsCompletion.lean`: Bruck's deficiency-$2$ MOLS
  completion and Shrikhande's 1961 deficiency-$3$ MOLS completion for $n \neq 4$ (together with the
  order-$4$ non-extendability counterexample).
- `PaperLib/Combinatorics/LatinSquare/Quantum/Basic.lean` &
  `PaperLib/Combinatorics/LatinSquare/Quantum/Sudoku.lean`: Canonical `QuantumLatinSquareOn`
  carrier, isotopisms, classicality, mutual orthogonality, support/weight, standard form,
  Musto--Vicary upper bound, $M(n)$ (`maxNonclassicalMOQLS`), and the $4 \times 4$ Hadamard-block
  witness.
- `PaperLib/RingTheory/QuasiFrobenius/GeneratingCharacter.lean`: Generating additive characters
  and finite Frobenius ring instances for `ZMod N`, finite fields, and matrix rings `Matrix k k R`.
