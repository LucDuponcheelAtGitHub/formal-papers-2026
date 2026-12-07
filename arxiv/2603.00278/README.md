# Formalization of `arxiv-2603.00278`: *Zolotarev's Magical Proof of Quadratic Reciprocity*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Matthew Baker
- **Source**: `Zolotarev_Short_Story_Director_s_Cut.tex` (`arXiv:2603.00278v1`)
- **Umbrella module**: `Papers.arxiv_2603_00278` (`Papers/arxiv_2603_00278.lean`)

## Formalization Notes

See `## Formalization Notes` for three minor exposition slips in Section 2 Exercise item
3 (`Zolotarev_Short_Story_Director_s_Cut.tex:225`), Director's Commentary Item 2
(`Zolotarev_Short_Story_Director_s_Cut.tex:329`), and the Bonus Footage Exercise
(`Zolotarev_Short_Story_Director_s_Cut.tex:442`), each accompanied by compiling Lean counterexamples
and sharp amended theorems.

Source file: `Zolotarev_Short_Story_Director_s_Cut.tex` (`arXiv:2603.00278v1`,
*Zolotarev's Magical Proof of Quadratic Reciprocity*, Matthew Baker).

All core theorems of the paper — the inversion count and sign formulas `\eqref{eq:generalgammaformula}`
and `\eqref{eq:gammaformula}`, the Zolotarev sign formulas `\eqref{eq:alphaformula}` and
`\eqref{eq:signcomposition2}`, Zolotarev's Lemma, the Law of Quadratic Reciprocity
(`qr*`), Frobenius–Zolotarev Jacobi reciprocity, and both supplemental laws — are
mathematically sound as stated and proved unconditionally under standard Lean axioms. Three minor exposition slips
occur in two unnumbered exercise items and one commentary remark; each is documented below with exact
`file.tex:line` citations, mathematical counterexamples, compiling Lean disproofs under standard Lean axioms,
standing-hypothesis non-vacuity witnesses, and sharp amended theorems.

---

### Note 1 — Section 2, Unnumbered Exercise, Item 3 (`Zolotarev_Short_Story_Director_s_Cut.tex:225`)

1. **Source location**: `Zolotarev_Short_Story_Director_s_Cut.tex:225`
   (`arXiv:2603.00278v1`), Section 2 ("The Turn"), unnumbered `exercise*`, item 3:
   > "Show that $\alpha$ permutes each individual column of (R), and $\alpha^{-1}$ restricted to
   > column $j$ sends the card in row $i$ to the unique card congruent to $ni + j$ modulo $m$."

   (Compare the author's commented-out draft on lines 226–227: *"Since the cards in column $j$ of
   (R) are all congruent to $j$ modulo $n$, they are uniquely determined by their values modulo $m$.
   Show that $\alpha^{-1}$ maps the card in column $j$ which is congruent to $i$ modulo $m$ ... to
   the unique card in column $j$ congruent to $n \cdot i + j$ modulo $m$."*)

2. **Mathematical counterexamples**:
   - **Row of `(D)` vs row of `(R)`**: Since $\alpha : \text{(R)} \to \text{(D)}$ replaces the card
     at $(i, j)$ of `(R)` (`ni + j`) with the card at $(i, j)$ of `(D)` (the unique card $t$ with
     $t \equiv i \pmod m$ and $t \equiv j \pmod n$), its inverse $\alpha^{-1}: \text{(D)} \to
     \text{(R)}$ sends the card in row $i$, column $j$ of **(D)** — not row $i$, column $j$ of `(R)`
     — to $ni + j$. At $(m, n) = (3, 5)$ and $(i, j) = (0, 1)$, the card in row $0$, column $1$ of
     `(R)` is $1$, and $\alpha^{-1}(1) = 5 \cdot (1 \bmod 3) + (1 \bmod 5) = 6 \equiv 0 \not\equiv 1
     = 5 \cdot 0 + 1 \pmod 3$.
   - **Column-restricted uniqueness**: Across the full deck $\{0, \dots, mn - 1\}$, congruence modulo
     $m$ alone does not uniquely determine a card whenever $n > 1$ (there are $n$ cards in each
     residue class modulo $m$; e.g. for $(m, n) = (3, 5)$ and $(i, j) = (0, 1)$, both $1$ and $4$
     are congruent to $5 \cdot 0 + 1 \equiv 1 \pmod 3$). Uniqueness holds *within column $j$* (where
     cards also satisfy $t \equiv j \pmod n$).

3. **Compiling Lean disproofs and standing-hypothesis non-vacuity** (`Papers/arxiv_2603_00278/DiagonalDeal.lean`):
   - `Papers.arxiv_2603_00278.not_forall_alphaPerm_symm_rowDeal_modEq`: provides a counterexample to the literal `(R)`-row
     reading on a `3 × 5` grid.
   - `Papers.arxiv_2603_00278.not_existsUnique_card_modEq_three_five`: refutes global uniqueness
     modulo `3` on `Fin (3 * 5)` without restricting to column `j`.
   - `Papers.arxiv_2603_00278.diagDeal_three_five_examples`: witnesses non-vacuity of the standing
     hypotheses (`m = 3`, `n = 5` odd positive coprime) with concrete grid values and permutation signs.

4. **Sharp amended theorems** (`Papers/arxiv_2603_00278/DiagonalDeal.lean`):
   - `Papers.arxiv_2603_00278.snd_rowDeal_symm_alphaPerm` and
     `Papers.arxiv_2603_00278.val_alphaPerm_mod_right` (column preservation of $\alpha$).
   - `Papers.arxiv_2603_00278.val_alphaPerm_symm` ($\alpha^{-1}(t) = n(t \bmod m) + (t \bmod n)$).
   - `Papers.arxiv_2603_00278.alphaPerm_symm_diagDeal_mod_and_col`,
     `Papers.arxiv_2603_00278.eq_alphaPerm_symm_diagDeal_iff_col_and_modEq`, and
     `Papers.arxiv_2603_00278.existsUnique_col_modEq_alphaPerm_symm`: $\alpha^{-1}$ maps the
     diagonal-deal card `diagDeal hmn (i, j)` (the unique card in column $j$ congruent to $i$ modulo
     $m$) to `rowDeal m n (i, j)`, which is the unique card in column $j$ congruent to $ni + j$ modulo $m$.

---

### Note 2 — Director's Commentary, Item 2 (`Zolotarev_Short_Story_Director_s_Cut.tex:329`)

1. **Source location**: `Zolotarev_Short_Story_Director_s_Cut.tex:329`
   (`arXiv:2603.00278v1`), Section "Director's Commentary", item 2:
   > "If we identify the set $\{0,1,2,\ldots,mn-1\}$ with the set $\mathbf{Z}/mn\mathbf{Z}$ of
   > integers modulo $mn$, the map $\gamma$ is just the canonical ring isomorphism from
   > $\mathbf{Z}/mn\mathbf{Z}$ to $\mathbf{Z}/m\mathbf{Z}\times \mathbf{Z}/n\mathbf{Z}$ afforded by
   > the Chinese Remainder Theorem."

2. **Mathematical counterexample**:
   The canonical Chinese Remainder Theorem ring isomorphism
   $\mathbf{Z}/mn\mathbf{Z} \xrightarrow{\sim} \mathbf{Z}/m\mathbf{Z} \times \mathbf{Z}/n\mathbf{Z}$
   sends $t \bmod mn \mapsto (t \bmod m, t \bmod n)$, which is the inverse **diagonal deal** `(D)`
   (`(diagDeal hmn).symm`), not the row-to-column permutation $\gamma : \text{(R)} \to \text{(C)}$
   (`rowToColPerm m n`). At $(m, n) = (3, 5)$, $\gamma(1) = 3$: viewed on $\mathbf{Z}/15\mathbf{Z}$,
   $\gamma$ sends the multiplicative identity $1$ (a unit) to $3$ (a zero divisor, hence not a unit),
   and under both `(R)` (`(0, 3)`) and `(C)` (`(0, 1)`) grid coordinates at $t = 1$ it disagrees
   with the CRT image $(1, 1)$.

3. **Compiling Lean disproofs and standing-hypothesis non-vacuity** (`Papers/arxiv_2603_00278/DiagonalDeal.lean`):
   - `Papers.arxiv_2603_00278.not_isUnit_val_rowToColPerm_three_five_one`: proves
     `(rowToColPerm 3 5 1 : ZMod 15)` is not a unit in `ZMod 15`.
   - `Papers.arxiv_2603_00278.chineseRemainder_ne_rowToColPerm_three_five`: proves
     `ZMod.chineseRemainder` at `1 : ZMod 15` disagrees with the grid coordinates of
     `rowToColPerm 3 5 1` under both `rowDeal 3 5` and `colDeal 3 5`.
   - `Papers.arxiv_2603_00278.rowToColPerm_three_five_examples` (`Papers/arxiv_2603_00278/RowColDeal.lean`):
     witnesses non-vacuity at `(m, n) = (3, 5)`.

4. **Sharp amended theorems** (`Papers/arxiv_2603_00278/DiagonalDeal.lean`):
   - `Papers.arxiv_2603_00278.chineseRemainder_natCast_eq_diagDeal_symm` and
     `Papers.arxiv_2603_00278.chineseRemainder_natCast_diagDeal`: identifies
     `ZMod.chineseRemainder hmn` on `Fin (m * n)` directly with the modular coordinates of
     `(diagDeal hmn).symm`.

---

### Note 3 — Director's Cut Bonus Footage, Unnumbered Exercise (`Zolotarev_Short_Story_Director_s_Cut.tex:442-449`)

1. **Source location**: `Zolotarev_Short_Story_Director_s_Cut.tex:442-449`
   (`arXiv:2603.00278v1`), Section "Director's Cut Bonus Footage", unnumbered `exercise*`:
   > "**(M)**: *Modified zigzag deal.* Deal the first card into the lower-right corner, then
   > alternate between moving up and moving down and to the left.
   > 1. Show that the permutation $\delta : (R) \to (M)$ corresponds to multiplication by $-1$
   >    modulo $n$ on the set $\{1,2,\dots,n-1\}$, hence $\mathrm{sign}(\delta) = [-1/n]$.
   > 2. Show that (M) can be obtained from (R) by first reversing the order of the columns, then
   >    swapping the two entries in each column. Conclude that $\mathrm{sign}(\delta) = (-1)^m$.
   > 3. Using Zolotarev's lemma, conclude that if $n = p$ is an odd prime then
   >    $(-1/p) = (-1)^{(p-1)/2}$."

2. **Mathematical counterexample**:
   Dealing $\{1, \dots, n - 1\}$ into a $2 \times m$ array ($m = (n - 1) / 2$) by starting in the
   lower-right corner and alternating between moving up and moving down-and-left reverses the
   columns of the zigzag deal `(Z)` (equivalently, reverses the columns of `(C)` and swaps column
   entries), rather than reversing the columns of `(R)` and swapping column entries. At $n = 5$
   ($m = 2$, deck $\{1, 2, 3, 4\}$):
   - `(R)` has top row `[1, 2]` and bottom row `[3, 4]`.
   - Literal `(M)` has top row `[4, 2]` and bottom row `[3, 1]`, so $\delta_{\mathrm{lit}}: (R) \to
     (M)$ swaps $1 \leftrightarrow 4$ and fixes $2$ and $3$. This violates **item 1** because
     $\delta_{\mathrm{lit}}(2) = 2 \not\equiv -2 \equiv 3 \pmod 5$ and
     $\mathrm{sign}(\delta_{\mathrm{lit}}) = -1 \neq +1 = [-1 / 5]$, and violates **item 2** because
     reversing the columns of `(R)` (`[2, 1] / [4, 3]`) and swapping the two entries in each column
     yields `[4, 3] / [2, 1]`, not `[4, 2] / [3, 1]`.

3. **Compiling Lean disproofs and standing-hypothesis non-vacuity**
   (`Papers/arxiv_2603_00278/SecondSupplementalLaw.lean`, re-exported by
   `Papers/arxiv_2603_00278/SupplementalLaws.lean`):
   - `Papers.arxiv_2603_00278.literalModifiedZigzagDeal`,
     `Papers.arxiv_2603_00278.literalModifiedZigzagDeal_lower_right`,
     `Papers.arxiv_2603_00278.val_literalModifiedZigzagDeal_move_up`, and
     `Papers.arxiv_2603_00278.val_literalModifiedZigzagDeal_move_down_left` formalize literal `(M)`
     and its step laws from line 442.
   - `Papers.arxiv_2603_00278.permCongr_literalDeltaPerm_five_ne_mulLeftNeZeroPerm`,
     `Papers.arxiv_2603_00278.sign_literalDeltaPerm_two`, and
     `Papers.arxiv_2603_00278.sign_literalDeltaPerm_two_ne_zolotarevHom_five` refute item 1 for
     literal `(M)` at $n = 5$.
   - `Papers.arxiv_2603_00278.literalModifiedZigzagDeal_two_ne_colRevRowSwapDeal` refutes item 2
     for literal `(M)` at $m = 2$.
   - `Papers.arxiv_2603_00278.supplemental_laws_prime_five`: witnesses non-vacuity of the standing
     hypotheses ($n = 5 \ge 3$ odd, $m = 2$).

4. **Sharp amended theorems** (`Papers/arxiv_2603_00278/SecondSupplementalLaw.lean`, re-exported by
   `Papers/arxiv_2603_00278/SupplementalLaws.lean`):
   Defining the repaired deal `(M')` (`Papers.arxiv_2603_00278.colRevRowSwapDeal`) by item 2's
   operation on `(R)` — reversing the order of the $m$ columns and swapping the two entries in each
   column (equivalently dealing row-by-row from bottom-right to top-left) — and setting
   $\delta : (R) \to (M')$ (`Papers.arxiv_2603_00278.deltaPerm`), all three exercise items hold
   sharply for every odd $n$:
   - **Item 1**: `Papers.arxiv_2603_00278.permCongr_deltaPerm_eq_mulLeftNeZeroPerm_neg_one` and
     `Papers.arxiv_2603_00278.zolotarevHom_neg_one`.
   - **Item 2**: `Papers.arxiv_2603_00278.prodCongr_swap_revPerm_eq_mul`,
     `Papers.arxiv_2603_00278.sign_prodCongr_refl_revPerm`,
     `Papers.arxiv_2603_00278.sign_prodCongr_swap_refl`,
     `Papers.arxiv_2603_00278.deltaPerm_eq_permCongr`, and `Papers.arxiv_2603_00278.sign_deltaPerm`.
   - **Item 3**: `Papers.arxiv_2603_00278.jacobiSym_neg_one_via_zolotarev` and
     `Papers.arxiv_2603_00278.legendreSym_neg_one_via_zolotarev`.

## Source & Attribution

- **Title**: *Zolotarev's Magical Proof of Quadratic Reciprocity*
- **Author(s)**: Matthew Baker
- **Copyright**: Copyright © 2026 Matthew Baker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00278 (`arXiv:2603.00278v1`); DOI: https://doi.org/10.1090/noti3303; Notices of the American Mathematical Society 73 (March 2026), 238-240
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Layout

This directory formalizes Matthew Baker's combinatorial card-dealing exposition of Egor Zolotarev's
1872 permutation-sign proof of the Law of Quadratic Reciprocity, its Frobenius–Zolotarev extension to
the Jacobi symbol, and its zigzag-deal derivations of both supplemental laws:

1. **Reusable `PaperLib` foundation** (`PaperLib/NumberTheory/LegendreSymbol/Zolotarev.lean`):
   - Cycle-length divisibility and evenness (`sign = 1`) of translations on odd-cardinality finite
     additive groups and `ZMod m` (`Equiv.Perm.sign_addRight_of_odd_card`,
     `ZMod.sign_addRight_of_odd`).
   - Unit left-multiplication permutations `ZMod.mulLeftPerm`, nonzero restrictions
     `ZMod.mulLeftNeZeroPerm`, and Zolotarev's sign homomorphism `ZMod.zolotarevHom:
     (ZMod n)ˣ →* ℤˣ`.
   - **Zolotarev's Lemma** (`ZMod.isCycle_mulLeftPerm_of_orderOf_eq`,
     `ZMod.zolotarevHom_surjective`, `ZMod.mem_ker_zolotarevHom_iff_isSquare`,
     `ZMod.index_ker_zolotarevHom`, `ZMod.coe_zolotarevHom_prime_eq_quadraticChar`,
     `ZMod.coe_zolotarevHom_unitOfCoprime_prime`) via primitive roots and `(p - 1)`-cycles.
   - **Frobenius–Zolotarev Theorem** (`ZMod.zolotarevHom_mul_of_odd`,
     `ZMod.coe_zolotarevHom_unitOfCoprime_eq_jacobiSym`, `ZMod.coe_zolotarevHom_eq_jacobiSym_val`),
     proved via mixed-radix conjugation without appealing to quadratic reciprocity.
2. **Section 1 ("The Pledge")** (`Papers/arxiv_2603_00278/RowColDeal.lean`):
   - Row deal `Papers.arxiv_2603_00278.rowDeal`, column deal
     `Papers.arxiv_2603_00278.colDeal`, row-to-column permutation
     `Papers.arxiv_2603_00278.rowToColPerm`, exact inversion characterization
     `Papers.arxiv_2603_00278.mem_inversions_rowToColPerm_iff`, inversion count
     `m.choose 2 * n.choose 2` (`Papers.arxiv_2603_00278.card_inversions_rowToColPerm`), general
     and odd sign formulas `Papers.arxiv_2603_00278.sign_rowToColPerm`
     (`\eqref{eq:generalgammaformula}`) and `Papers.arxiv_2603_00278.sign_rowToColPerm_of_odd`
     (`\eqref{eq:gammaformula}`), and modulo-`4` sign evaluations.
3. **Sections 2–3 ("The Turn" & "The Prestige") and Director's Commentary**
   (`Papers/arxiv_2603_00278/DiagonalDeal.lean`):
   - Toroidal diagonal coordinate map `Papers.arxiv_2603_00278.diagPos`, diagonal deal
     `Papers.arxiv_2603_00278.diagDeal`, and simultaneous congruence uniqueness
     `Papers.arxiv_2603_00278.existsUnique_diagDeal_mod`.
   - Permutations `Papers.arxiv_2603_00278.alphaPerm` and
     `Papers.arxiv_2603_00278.betaPerm`, factorization
     `Papers.arxiv_2603_00278.betaPerm_mul_alphaPerm`, column-wise affine conjugation proving
     `Papers.arxiv_2603_00278.sign_alphaPerm` (`\eqref{eq:alphaformula}`) and
     `Papers.arxiv_2603_00278.sign_betaPerm`, and Zolotarev reciprocity
     `Papers.arxiv_2603_00278.zolotarevHom_mul_zolotarevHom_eq_neg_one_pow`
     (`\eqref{eq:signcomposition2}`).
   - 1-to-1 recalls of Zolotarev's Lemma (`Papers.arxiv_2603_00278.zolotarev_lemma`,
     `Papers.arxiv_2603_00278.zolotarev_lemma_of_pos_of_not_dvd`) and Frobenius–Zolotarev
     (`Papers.arxiv_2603_00278.frobenius_zolotarev`), non-circular proofs of Gauss's Law of
     Quadratic Reciprocity `Papers.arxiv_2603_00278.legendreSym_mul_legendreSym_via_zolotarev` and Jacobi reciprocity
     `Papers.arxiv_2603_00278.jacobiSym_mul_jacobiSym_via_zolotarev`, plus the Chinese Remainder
     Theorem bridge `Papers.arxiv_2603_00278.chineseRemainder_natCast_eq_diagDeal_symm`.
4. **Director's Cut Bonus Footage** (`Papers/arxiv_2603_00278/FirstSupplementalLaw.lean`,
   `Papers/arxiv_2603_00278/SecondSupplementalLaw.lean`, and umbrella
   `Papers/arxiv_2603_00278/SupplementalLaws.lean`):
   - Deck equivalence `Papers.arxiv_2603_00278.finTwoMulHalfEquivNeZero`, `2 × m` zigzag deal
     `Papers.arxiv_2603_00278.zigzagDeal`, permutations `Papers.arxiv_2603_00278.zigzagAlphaPerm`
     and `Papers.arxiv_2603_00278.zigzagBetaPerm`, and non-circular derivations of `[2/n]`,
     `Papers.arxiv_2603_00278.jacobiSym_two_via_zolotarev`, and
     `Papers.arxiv_2603_00278.legendreSym_two_via_zolotarev`.
   - Column-reversed-and-swapped deal `Papers.arxiv_2603_00278.colRevRowSwapDeal`,
     `Papers.arxiv_2603_00278.deltaPerm`, and non-circular derivations of `[-1/n]`,
     `Papers.arxiv_2603_00278.jacobiSym_neg_one_via_zolotarev`, and
     `Papers.arxiv_2603_00278.legendreSym_neg_one_via_zolotarev`.

## Non-Circularity

None of Mathlib's `legendreSym.quadratic_reciprocity`, `jacobiSym.quadratic_reciprocity`,
`legendreSym.at_two`, `jacobiSym.at_two`, `legendreSym.at_neg_one`, or `jacobiSym.at_neg_one` are
invoked anywhere in this formalization or in `PaperLib.NumberTheory.LegendreSymbol.Zolotarev`.
