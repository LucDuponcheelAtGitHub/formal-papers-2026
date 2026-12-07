# Computations of $\tilde{A}_2$ Bruhat intervals via shadows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Computations of $\tilde{A}_2$ Bruhat intervals via shadows*
- **Author(s)**: Megan Masters
- **Copyright**: Copyright © 2026 Megan Masters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21054 (`arXiv:2607.21054v1`); arXiv math.GR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization in `namespace Papers.arxiv_2607_21054` of every mathematical definition, construction, lemma, proposition, theorem, corollary, and worked example in `Shadows.tex` (`arXiv:2607.21054`, compiled through `\end{document}` at line 1690). Four minor formula/subscript discrepancies found in `Shadows.tex` (Section 3.1 negative-$n$ words, three proof cases of Lemma `cover`, a subscript in the proof of Lemma `betatunnels`, and the $m = 0$, odd-$n$ case of Proposition `numchannels`) are refuted by machine-checked counterexamples in `Papers/arxiv_2607_21054/Errata.lean`, sharply repaired in the formalization, and documented in [Formalization Notes](#formalization-notes).

## Canonical Foundations Reused

The formalization builds directly on canonical shared mathematical infrastructure:

- **Mathlib**: `CoxeterMatrix`, `CoxeterSystem`, `EuclideanSpace ℝ (Fin 3)`, `ZMod 3`, `ZMod 6`, `Submodule`, `AffineEquiv`, and `convexHull ℝ`.
- **TauCeti**: Bruhat order (`TauCeti.GroupTheory.Coxeter.Bruhat`), braid equivalence and Matsumoto's theorem (`TauCeti.GroupTheory.Coxeter.{BraidEquivalence,Matsumoto}`), and the geometric representation and root sign criterion (`TauCeti.GroupTheory.Coxeter.Geometric.{Basic,Sign}`).
- **PaperLib (`PaperLib/GroupTheory/Coxeter/GalleryShadow.lean`)**: paper-independent development for arbitrary Coxeter systems `cs : CoxeterSystem M W` of panels (`panelSet`, `panelReflection`), walls and Ronan's bijection (`wall`, `reflectionEquivWall`), combinatorial galleries (`CombinatorialGallery`), single-panel and subset foldings (`foldAt`, `foldSetOp`, commutativity, and unfolding), and trivial shadows (`trivialShadow`, `mem_trivialShadow_iff_bruhatLE`, `trivialShadow_mul_simple`, `simple_mul_mem_trivialShadow_iff`).

## Module Map

| Module | Contents & Source Correspondence (`Shadows.tex`) |
| :--- | :--- |
| [`Papers/arxiv_2607_21054.lean`](Papers/arxiv_2607_21054/) | Barrel module re-exporting all ten submodules in `Papers.arxiv_2607_21054`. |
| [`Defs.lean`](Papers/arxiv_2607_21054/Defs.lean) | Section 2 & Section 3: `coxeterMatrixATilde2`, `W`, `cs`, `s`, `shiftAut`, `swap12Aut`, `E` $\subset \mathbb{R}^3$, root system `rootAlpha`/`rootBeta`/`rootAlphaBeta` (`rootSystemPhi`), affine reflections `affineRefl`, isomorphism `coxeterEquivAffineWeyl`, `fundamentalAlcove`, `alcove`, `barycenter`, `gammaWord`/`deltaWord`, `normalFormWord`, `exists_normalFormWord`, and trivial shadows `Sh`. |
| [`Coordinates.lean`](Papers/arxiv_2607_21054/Coordinates.lean) | Section 3.1–3.3 & Section 5.1: reducedness `isReduced_gammaWord`/`isReduced_deltaWord`, parity `epsParity`, `gammaTunnel`/`sameTunnel`, repaired `coordEvenWord` / `coordEven`, independent odd-`n` tunnel coordinates `coordOddWord` / `coordOdd`, regions `regionS0`/`regionS1`/`regionS2`, involution `coordInv`, equivalence `coordOdd_eq_coordEven_coordInv`, `coord`, `barycenter_coordEven_coords`, `coordStepEven`, unique coordinate bijections (`existsUnique_coordEven`, `existsUnique_coordOdd`, `existsUnique_coord_even_and_odd`), and tunnel criteria (`sameTunnel_*_coordEven_iff`). |
| [`TunnelGalleries.lean`](Papers/arxiv_2607_21054/TunnelGalleries.lean) | Section 3.1 & Section 3.3 (`tunnels`, `tunnelsbeta`, `tunnelsalpha`): directional monotone tunnel gallery predicates (`Moves*`), minimal unfolded gallery types (`typeList_of_moves*`, `*.isMinimal`, `*.isUnfolded`), and odd-`n` tunnel gallery verifications (`coordOdd_betaTunnel_gallery`, `coordOdd_alphaTunnel_gallery`). |
| [`WordsToCoords.lean`](Papers/arxiv_2607_21054/WordsToCoords.lean) | Section 4: `maxDecPrefixLen`, `maxIncPrefixLen`, `wordRegion`, `greedyBlocks`, `wordsToCoords`, Examples 1–2 (`example1_wordsToCoords`, `example2_wordsToCoords`), linear-time state machine `wordsToCoordsLinear` (`wordsToCoordsLinear_eq`, `wordsToCoordsLinear_visits_le`), and braid invariance (`wordRegion_eq_of_braidEquivalent`, `wordsToCoords_eq_of_braidEquivalent`). |
| [`Algorithm.lean`](Papers/arxiv_2607_21054/Algorithm.lean) | Section 4.1 & Theorem 1.1: `crossedRoot`, `beforeturn_formulas`, `isReduced_normalFormWord`, Euclidean geometry (`isosceles_trapezium_sides` with `isosceles_trapezium_sides_nonvacuous`, `equilateral_of_angles_pi_div_three`), `wordsToCoords_normalFormWord_*`, repaired 7-case surjectivity (`wordsToCoords_normalFormWord_surjective`), and Theorem 1.1 (`coordEven_wordsToCoords`, `wordsToCoords_eq_of_isReduced`, `wordsToCoordsLinear_eq_of_isReduced`). |
| [`Geometry.lean`](Papers/arxiv_2607_21054/Geometry.lean) | Lemma `tunnels1`, Section 5.2–5.3: tunnel non-preservation (`tunnels1`), 6-state alcove type classification `HasAlcoveType` (Lemma `type`), `channelSubgroup`, `gammaChannel`, `sameChannel`, panel boundary Lemma `boundary` (`channel_boundary`), Proposition `once` (`existsUnique_gammaTunnel_inter_gammaChannel`), coordinate channel equations (`sameChannel_*_coordEven_iff`), and left-multiplication symmetry (`isLeftDescent_zero_of_mem_regionS0`, `s_zero_mul_mem_Sh_iff_of_regionS0`). |
| [`ShadowBox.lean`](Papers/arxiv_2607_21054/ShadowBox.lean) | Section 6 & Theorem 1.2: `coord_eq_wordProd_normalFormWord`, right-descent steps (`coord_add_one_zero`, `coord_add_one_second`, `not_isRightDescent_coord_*`), `kCount`, `inShadowBox`, linear inequality equivalences, `mem_Sh_coord_iff_inShadowBox`, and `shadowscondition`. |
| [`ConvexHull.lean`](Papers/arxiv_2607_21054/ConvexHull.lean) | Remark `typepreserved` & Section 6.1: left-action isometries (`toAffineWeyl_isometry`, `panelSet_image_mul_left`, `closedAlcove_mul_left`), boundary shadows `(0, 0)` and `(1, 0)`, automorphism invariances (`shiftAut_mem_Sh_iff`, `swap12Aut_mem_Sh_iff`), corner alcoves (`cornerAlcovesZero`, `cornerAlcovesPos`), and convex hull characterizations `convexlemma` (`m = 0`) and `convex` (`m ≥ 1`). |
| [`Errata.lean`](Papers/arxiv_2607_21054/Errata.lean) | Machine-checked counterexamples and sharp repairs for all four compiled discrepancies in `Shadows.tex` (see [Formalization Notes](#formalization-notes)). |
| [`Shadows.lean`](Papers/arxiv_2607_21054/Shadows.lean) | Section 6.2 & final corollary: channel bounds `cMin`/`cMax`, Proposition 6.5 (`card_channel_inter_Sh`), repaired Proposition 6.3 (`numchannels_*`), Corollary 6.4 (`card_Sh_coord_*`, verified for all `n ≥ 2, m ≥ 0`), computable linear-time decision `bruhatLEDec` (`bruhatLEDec_eq_true_iff`, `bruhatLEDec_linear_complexity`), and concrete Section 6.2 examples (`example_5_7_numchannels`, `example_neg4_6_mem_Sh_5_7`). |

## Formalization Notes

This document records the four compiled statement/proof discrepancies found in `Shadows.tex` (*Computations of $\tilde{A}_2$ Bruhat intervals via shadows*, Megan Masters, `arXiv:2607.21054`), together with machine-checked counterexamples and sharp repairs in [`Papers/arxiv_2607_21054/Errata.lean`](Papers/arxiv_2607_21054/Errata.lean) and the downstream modules, all verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Negative-$n$ coordinate word formulas (`Shadows.tex:453, 457–464`, Section 3.1)

- **Compiled source text (`arXiv:2607.21054`, `Shadows.tex:459–464`)**:
  The piecewise correspondence for even-coordinate alcove words prints:
  - for $n < 0, m \geq 0$: $\delta_2(-n)\delta_{1-n}(m)$ (`Shadows.tex:461`),
  - for $n < 0, m < 0$: $\delta_2(-n)\gamma_{2-n}(-m)$ (`Shadows.tex:463`).
  The surrounding prose on lines `453` and `457–458` likewise writes $\delta_2(n)\delta_{2-n}(m)$, $\gamma_0(n)\gamma_{n+2}(m)$, and $\delta_2(n)\gamma_{-n}(m)$.
- **Discrepancy**:
  When traversing $|n|$ steps in $\delta_2(|n|) = s_2 s_1 s_0 \cdots$ ($n < 0$, $n$ even), the last generator crossed is $s_{2-(|n|-1)} = s_{3+n} \equiv s_n \pmod{3}$, so skipping $s_{n-1} \equiv s_{n+2}$ starts the second decreasing factor at $s_{n+1}$ (for $m \geq 0$) and starts the increasing factor at $s_{n+2}$ (for $m < 0$). Because $1 - n \equiv n + 1 \pmod{3}$ and $2 - n \equiv n + 2 \pmod{3}$ hold if and only if $n \equiv 0 \pmod{3}$, the printed formulas disagree with the true group element whenever $n \not\equiv 0 \pmod{3}$.
- **Counterexamples & sharp repair (`Errata.lean`, `Coordinates.lean`)**:
  - `Papers.arxiv_2607_21054.erratum_coordEvenWord_neg_nonneg_neg2_1`: refutes the literal displayed formula `printedCoordEvenWord` for $n < 0, m \geq 0$ at $(-2, 1)$, $(-4, 1)$ (where it is also not reduced), and $(-4, 2)$.
  - `Papers.arxiv_2607_21054.erratum_coordEvenWord_neg_neg_neg2_neg1`: refutes `printedCoordEvenWord` for $n < 0, m < 0$ at $(-2, -1)$ and $(-2, -2)$ (both unreduced and giving wrong coordinates).
  - `Papers.arxiv_2607_21054.erratum_coordEvenWord_prose_453_457`: refutes the prose formulas `printedCoordEvenNegNonnegProse` and `printedCoordEvenNegNegProse` at $(-2, 1)$, $(-2, 2)$, and $(-2, -1)$ even after taking `(-·).toNat` on negative lengths.
  - `Papers.arxiv_2607_21054.zmod3_printed_sub_eq_add_iff`, `printedCoordEvenWord_eq_coordEvenWord_of_nonneg`, `printedCoordEvenWord_eq_coordEvenWord_of_zmod3_zero`, and `coordEvenWord_neg_repairs`: characterize exact agreement ($n \ge 0$ or $n \equiv 0 \pmod 3$) and verify the repaired definition `coordEvenWord` in [`Coordinates.lean`](Papers/arxiv_2607_21054/Coordinates.lean) (`δ₂(-n) δ_{n+1}(m)` and `δ₂(-n) γ_{n+2}(-m)`), from which `existsUnique_coordEven` and all downstream results follow.

---

### 2. Three normal-form witnesses in the proof of Lemma `cover` (`Shadows.tex:1020, 1027, 1031`, Section 4.1)

- **Compiled source text (`arXiv:2607.21054`, `Shadows.tex:998–1032`)**:
  The statement of Lemma `cover` (`Shadows.tex:998–1006`) is true and formalized as `exists_normalFormWord` and `wordsToCoords_normalFormWord_surjective`. However, three witness formulas inside the 7-case proof contain subscript or length typos:
  - **Case 2 (`Shadows.tex:1020`, $n > 0, -n \le m < 0, -m - 1 > 0$)**: prints $\gamma_0(n + m - \epsilon_m + 1)\delta_{n + m - \epsilon_m + 1}(-m - 1)$ (which does not match $\gamma_0(\nu)\delta_{\nu+1}(\mu)$).
  - **Case 5 (`Shadows.tex:1027`, $n \le 0, m > -n$)**: prints $\gamma_1(1 - n)\delta_{1 - n}(m + n - 1)$ (which does not match $\gamma_1(\nu)\delta_{\nu+2}(\mu)$).
  - **Case 7 (`Shadows.tex:1031`, $n < 0, m \le 0$)**: prints $\gamma_2(-m + 1 - \epsilon_m)\delta_{m + 1 - \epsilon_m}(-n)$ (omitting the minus sign on $m$ in the subscript of $\delta$ and omitting $-1 + \epsilon_m$ in the length of $\delta$).
- **Counterexamples & sharp repair (`Errata.lean`, `Algorithm.lean`)**:
  - `Papers.arxiv_2607_21054.erratum_cover_case2`: refutes `printedCoverCase2Word` at $(n, m) = (2, -2)$ and verifies the repaired witness $\gamma_0(n + m - \epsilon_m + 1)\delta_{n + m - \epsilon_m + 2}(-m - 1)$ (`cover_case2_repaired` for all even $n > 0, -n \le m < 0$).
  - `Papers.arxiv_2607_21054.erratum_cover_case5`: refutes `printedCoverCase5Word` at $(0, 2)$ and $(-6, 8)$ (both unreduced and yielding the wrong group element) and verifies $\gamma_1(1 - n)\delta_{3 - n}(m + n - 1)$ (`cover_case5_repaired` for all even $n \le 0, m > -n$).
  - `Papers.arxiv_2607_21054.erratum_cover_case7`: refutes `printedCoverCase7Word` at $(-2, 0)$ and $(-8, -8)$ and verifies $\gamma_2(-m + 1 - \epsilon_m)\delta_{-m + 1 - \epsilon_m}(-n - 1 + \epsilon_m)$ (`cover_case7_repaired` for all even $n < 0, m \le 0$).
  - [`Algorithm.lean`](Papers/arxiv_2607_21054/Algorithm.lean) (`wordsToCoords_normalFormWord_surjective`) uses the repaired witnesses across all seven cases.

---

### 3. Generator subscript in the proof of Lemma `betatunnels` (`Shadows.tex:1080`, Section 5.1)

- **Compiled source text (`arXiv:2607.21054`, `Shadows.tex:1072–1083`)**:
  The statement of Lemma `betatunnels` (`Shadows.tex:1072–1075`, formalized as `sameTunnel_beta_coordEven_iff`) holds as stated. Inside its proof (`Shadows.tex:1080`), the identity $\delta_2(n)s_{1-n} = \delta_2(n+1)$ is written.
- **Discrepancy**:
  Because $\delta_2(n) = s_2 s_1 s_0 \cdots s_{3-n}$ has $n$ terms, extending it to $\delta_2(n + 1)$ appends $s_{2 - n}$, not $s_{1 - n}$ (note $2 - n \not\equiv 1 - n \pmod{3}$ for every $n$).
- **Counterexamples & sharp repair (`Errata.lean`)**:
  - `Papers.arxiv_2607_21054.erratum_betatunnels_1` (for $n = 1$) and `Papers.arxiv_2607_21054.erratum_betatunnels_forall` (for all $n : \mathbb{N}$): prove that `deltaWord 2 n ++ [1 - (n : ZMod 3)]` differs from `deltaWord 2 (n + 1)` both as generator lists and as group elements in `W`.
  - `Papers.arxiv_2607_21054.betatunnels_delta2_succ`: proves the sharp repair `deltaWord 2 n ++ [2 - (n : ZMod 3)] = deltaWord 2 (n + 1)` for every $n : \mathbb{N}$.

---

### 4. Channel-size sequence for $m = 0$ and odd $n$ in Proposition `numchannels` (`Shadows.tex:1534–1535`, Section 6.2)

- **Compiled source text (`arXiv:2607.21054`, `Shadows.tex:1534–1535`)**:
  Line `1534` repeats `"If m = 0, and n is even"` instead of `"If m = 0, and n is odd"`, and line `1535` prints the channel-size sequence as
  $$2^{(2)}, 4^{(3)}, 6^{(3)}, \dots, n - 3^{(3)}, \mathbf{n + 1}^{(1)}.$$
- **Discrepancy**:
  The triple $(n - 1)^{(3)}$ before the final singleton $\mathbf{n + 1}^{(1)}$ is omitted (already for $n = 5, m = 0$, the printed formula produces $[2, 2, 6]$ with sum $10$, whereas the true channel sizes are $[2, 2, 4, 4, 4, 6]$ summing to $|\mathrm{Sh}(5, 0)| = 22$, matching Proposition 6.5 at `Shadows.tex:1574–1580` and the formalized $m = 0$, odd-$n$ cardinality formula `card_Sh_coord_zero_odd` giving $(3n^2 + 4n - 7)/4 = 22$ at $n = 5$).
- **Counterexample & sharp repair (`Errata.lean`, `Shadows.lean`)**:
  - `Papers.arxiv_2607_21054.erratum_numchannels_zero_odd_5`: proves on exact Finset enumeration of sublists of $\gamma_0(5)$ that the true channel sizes of $\mathrm{Sh}(5, 0)$ are `[2, 2, 4, 4, 4, 6]` with total cardinality `22` (`shadow50Channel_card_list`, `shadow50Coords_card`), matching `repairedNumChannelsZeroOdd 5`, whereas `printedNumChannelsZeroOdd 5` equals `[2, 2, 6]` with sum `10 ≠ 22`.
  - `Papers.arxiv_2607_21054.numchannels_zero_odd` and `card_Sh_coord_zero_odd` in [`Shadows.lean`](Papers/arxiv_2607_21054/Shadows.lean) formalize the repaired sequence $2^{(2)}, 4^{(3)}, \dots, (n - 1)^{(3)}, \mathbf{n + 1}^{(1)}$ for all odd $n \geq 3$.
