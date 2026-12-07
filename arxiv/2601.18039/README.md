# Formalization of `arXiv:2601.18039`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)*
- **Author(s)**: Gleb Koshevoy, Vadim Schechtman, Alexander Varchenko
- **Copyright**: Copyright © 2026 Gleb Koshevoy, Vadim Schechtman, Alexander Varchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18039 (`arXiv:2601.18039v1`, `2026-01-25` source snapshot); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled LaTeX manuscript
`bz-wronskians6.tex` (`2026-01-25` source snapshot, lines
`183–3530`; excluding `%`-commented blocks and post-`\end{document}` lines `3531–3742`) **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2601_18039`, without `sorry` and without custom axioms.

### Covered vs. Scoped / Omitted Material

- **Covered**:
  - `§1.2–1.4, §6.5`: `RedDecomp n`, `CatA32`, `CatA42`, `CatB42`, categorical equivalence
    `CatA42 ≃ CatB42`, abstract `SonnetEquation` / `TetrahedronEquation`, `CorrSpace`
    correspondences, affine Zariski `IsGoodAffineCorr` and `BirationalEq`, and scheme-level
    `GoodRationalMap` / `GoodRationalCorr` definitions.
  - `§1.6–1.7, §4, §5, §12`: matrix block embeddings, $B_\pm(n), N_\pm(n), B_\pm^c(n), N_\pm^c(n)$
    quaternities and bitorsors (`Torsor` / `SMulCommClass`), arbitrary-$n$ long products in
    $B_+^c(n)$, and Sergeev $(\alpha)$ triple/quadruple evolutions (with alternating complementary
    diagonal `(-1, 1, -1, 1)`).
  - `§2–3, §13`: characteristic-zero (`[CharZero K]`) admissible polynomial flags, distinguished and
    $c$-normalized bases, Borel equivariance, Berenstein–Zelevinsky braid relations, Wronskian
    identities, formal power-series ODE solvability on $W_{r+1}$, Wronskian evolution, and
    truncated Wronskian coordinates.
  - `§6–11`: rational parametrizations, `IsGoodAffineCorr` proofs, Zariski irreducibility, and
    birational coincidence (`BirationalEq`) in $\mathbb{A}^m \times \mathbb{A}^m$ for the general
    `§6` correspondence (`R6Open` / `cPlus18Open` / `cMinus18Open`), two-parameter `§7`
    correspondence (`SmallROpen` / `smallCPlusOpen` / `smallCMinusOpen`, 15-D fiber, quasi-inverse
    `smallSOpen`), `§8` polynomial very small $R$-matrix (`verySmallSonnetFunctor` and
    `verySmallTetrahedronFunctor` in `CorrSpace`), `§9, §11` Lusztig & Sergeev flips, and `§10`
    flacon paths (`FlaconROpen`, `flaconCPlusOpen`, `flaconCMinusOpen`, `flaconUpperP = flaconLowerR`).
- **Scoped / Omitted**:
  - General-$n$ categories $\mathcal{A}(n, 2), \mathcal{B}(n, 2)$ (`L353–355, L392–395`) beyond
    `RedDecomp n` and `n = 3, 4`.
  - Fiber-product composition of scheme-level `GoodRationalCorr` (`§1.3`), Zariski openness of
    admissible flags $U \subset Fl_r$ (`L507`), algebraic-variety isomorphism structure on
    $U \cong B_+$ (`L576–577`, formalized via equivariant `Equiv`), explicit birational inverse
    `R6Open ≃_{bir} \mathbb{A}^{12}` (`L1061`, formalized via `r6Param` / `r6ParamEquiv`,
    Zariski continuity, goodness, and irreducibility), and `CorrSpace` functor liftings for the
    rational models of `§6, §7, §9, §10` (proved directly at the correspondence level).

Where the compiled text contains minor typographical slips or mathematical statement discrepancies
(documented in [Formalization Notes](#formalization-notes)), the main modules formalize the sharp repaired statements
and [`ErrataCounterexamples.lean`](Papers/arxiv_2601_18039/ErrataCounterexamples.lean) exhibits compiling counterexamples to
the literal printed claims.

## Section-to-Module Mapping

| Source section(s) | Lean module | Main formalized content |
| :--- | :--- | :--- |
| §1.2–1.4, §6.5 | [`Combinatorics.lean`](Papers/arxiv_2601_18039/Combinatorics.lean) | Reduced decompositions `RedDecomp` (`\|A(3,2)\| = 2`, `\|A(4,2)\| = 16`), categories `CatA32`, `CatA42`, `CatB42`, equivalence `projCatA42ToCatB42_isEquivalence`, `SonnetEquation` ↔ `TetrahedronEquation`, `CorrSpace`, `GoodRationalMap`, `GoodRationalCorr`, `IsGoodAffineCorr`, `BirationalEq` |
| §1.6, §4.1 | [`MatrixEmbed.lean`](Papers/arxiv_2601_18039/MatrixEmbed.lean) | Block embeddings `phiEmbed`, `phiEmbedGL`, far-apart commutativity, `matrixEvolution`, and $SL_n$ Chevalley transvection identities |
| §5 | [`Quaternity.lean`](Papers/arxiv_2601_18039/Quaternity.lean) | $B_\pm(n), N_\pm(n), B_\pm^c(n), N_\pm^c(n)$, involution `antiDiagPermGL`, four-fold quaternity squares, and $(B_\pm, B_\mp)$, $(N_\pm, N_\mp)$ bitorsor (`Torsor`/`SMulCommClass`) structures |
| §1.7, §12 | [`LongProducts.lean`](Papers/arxiv_2601_18039/LongProducts.lean) | `matThreeParam`, `longProductGL`, inductive triangularity along arbitrary reduced words, total product `longProduct_mem_cUpperBorel`, `minRedDecomp`, `maxRedDecomp`, and repaired `permutDecompGen` |
| §2 | [`BerensteinZelevinsky.lean`](Papers/arxiv_2601_18039/BerensteinZelevinsky.lean) | `PolyDegLE`, `IsAdmissibleFlag`, `existsUnique_distinguishedBasis`, `existsUnique_flagNormalizedBasis`, `normalizedCollectionEquivUpperBorel`, `bzOp`, `bzOpVec`, and `bz_braid_relation` (`[CharZero K]`) |
| §3, §13 | [`WronskianEvolution.lean`](Papers/arxiv_2601_18039/WronskianEvolution.lean) | Standard/skipped Wronskians, Sylvester/Desnanot–Jacobi identity `wronskian_pair_wronskianSeq_hat`, formal power-series ODE `existsUnique_powerSeries_wronskian_ode`, repaired Wronskian evolution `wronskianSeq_bzOpVec_eq_bzWronskianSeriesOp`, §3.6 examples, and §13 `wronskianCoord_eval_zero_ne_zero` |
| §4.2–4.5 | [`SergeevEvolution.lean`](Papers/arxiv_2601_18039/SergeevEvolution.lean) | Sergeev $(\alpha)$ matrix `sergeevAlphaGL`, triple evolution in $B_+^c(3)$ and polynomial coefficients, and quadruple evolution `quadSergeevOp` with anti-diagonal `(-1, 1, -1, 1)` |
| §6.1–6.4, §6.6–6.14 | [`RationalCorrespondences.lean`](Papers/arxiv_2601_18039/RationalCorrespondences.lean) | `matABC`, triple products `triple121`/`triple212`, 6-var `R6Open` parametrization (`r6ParamEquiv`)/goodness/irreducibility, and 18-coordinate `bR18Open`/`bL18` steps and goodness |
| §6.7 | [`SonnetEquation18Matrix.lean`](Papers/arxiv_2601_18039/SonnetEquation18Matrix.lean) | `evalMatWord6`, matrix product invariance `cPlus18Open_matrix_invariant` / `cMinus18Open_matrix_invariant`, and closed 30-parameter formulas `upper18Closed` / `lower18Closed` |
| §6.7 | [`SonnetEquation18.lean`](Papers/arxiv_2601_18039/SonnetEquation18.lean) | Upper/lower open cell characterizations, Zariski irreducibility (26-D), birational coincidence `sonnet18_birationalEq`, and `isGoodAffineCorr_cPlus18Open` / `Minus` |
| §7.1–7.28 | [`SmallerCorrespondence.lean`](Papers/arxiv_2601_18039/SmallerCorrespondence.lean) | `SmallROpen` parametrization/goodness/irreducibility, repaired 12-coordinate upper/lower formulas, `smallL12`/`smallR12Open` goodness, and quasi-inverse `smallSOpen` with `isGoodAffineCorr_smallSOpen`, `smallS_comp_smallR_eq`, `smallS_comp_smallR_id` |
| §7.12–7.25 | [`SmallerSonnet.lean`](Papers/arxiv_2601_18039/SmallerSonnet.lean) | Lower-path parametrization, Zariski irreducibility, birational coincidence `small_sonnet12_birationalEq`, `isGoodAffineCorr_smallCPlusOpen` / `Minus`, and 15-dimensional open embedding `smallUpper15_injOn` |
| §8 | [`VerySmallR.lean`](Papers/arxiv_2601_18039/VerySmallR.lean) | $b = 1$ polynomial `verySmallR`, `verySmallRInv`, specializations from `SmallROpen`/`smallSOpen`, goodness, `verySmallSonnetFunctor` / `verySmallTetrahedronFunctor`, and 6-coordinate sonnet equation `verySmallUpper_eq_verySmallLower` |
| §9, §11 | [`TripleOperation.lean`](Papers/arxiv_2601_18039/TripleOperation.lean) | `embed13`, $c$-upper triangularity lemma, `lusztigR`, idempotence, §9 sonnet equation `lusztigCPlus_eq_lusztigCMinus`, goodness and `lusztig_graph_birationalEq`; §11 Lusztig and Sergeev $(\alpha)$ flips |
| §10 | [`FlaconOperation.lean`](Papers/arxiv_2601_18039/FlaconOperation.lean) | `flaconMat`, `flaconTriple121`/`212`, `flaconR`, `FlaconROpen` parametrization/goodness/irreducibility, Lusztig and repaired Sergeev $(\beta)$ specializations, 12-coordinate `flaconUpper_eq_flaconLower`, and `flaconUpperP = flaconLowerR` factorizations |
| §10 | [`FlaconSonnet.lean`](Papers/arxiv_2601_18039/FlaconSonnet.lean) | `flaconUpperDom`/`flaconLowerDom` parametrizations, Zariski irreducibility, birational coincidence `flacon_sonnet12_birationalEq`, and `IsGoodAffineCorr` for `flaconCPlusOpen`/`flaconCMinusOpen`/`flaconL5L2`/`flaconL1L4` |
| Items 1–9 | [`ErrataCounterexamples.lean`](Papers/arxiv_2601_18039/ErrataCounterexamples.lean) | Compiling Lean 4 counterexamples for all verified source discrepancies in [Formalization Notes](#formalization-notes) |

## Formalization Notes

All references below are to the compiled LaTeX body of `bz-wronskians6.tex` (`arXiv:2601.18039`, `2026-01-25` source snapshot, lines `183–3530`; excluding `%`-comments and post-`\end{document}` lines `3531–3742`). Each discrepancy is disproved in Lean 4 on genuine carriers satisfying all standing and local assumptions of the paper in [`ErrataCounterexamples.lean`](Papers/arxiv_2601_18039/ErrataCounterexamples.lean), and the corresponding main module proves the sharp repaired statement.

### 1. Cardinality of $A(4, 2)$ (§1.2, `L258`, `L340`; §6.6, `L1088`)

- **Compiled source claim**: States that $A(4, 2)$ has $14$ elements (`L258`, `L340`, `L1088`).
- **Discrepancy**: The chains $C_+$ and $C_-$ (`L292–311`) pass through $14$ reduced decompositions of $w_0(4) \in S_4$, omitting $(213213)$ and $(312312)$. The true cardinality is $|A(4, 2)| = 16$.
- **Lean counterexample & repair**: `erratum_a42_card_ne_14` ([`ErrataCounterexamples.lean`](Papers/arxiv_2601_18039/ErrataCounterexamples.lean)) shows `A42Obj.w213213` (`[1, 0, 2, 1, 0, 2]`) and `A42Obj.w312312` (`[2, 0, 1, 2, 0, 1]`) are distinct valid elements of `RedDecomp 4` absent from the $14$-element chain list; `natCard_redDecomp_four` ([`Combinatorics.lean`](Papers/arxiv_2601_18039/Combinatorics.lean)) proves `Nat.card (RedDecomp 4) = 16`.

### 2. Intermediate Matrices in Long Products (§1.7, `L456–457`)

- **Compiled source claim**: States that for every reduced decomposition of $w_0(n)$, if all $A_k \in B_+^c(2)$, then every intermediate partial product $B_k = \phi_{i_1}(A_1)\cdots \phi_{i_k}(A_k)$ ($1 \le k \le c(n)$) lies in $B_+^c(n)$.
- **Discrepancy**: For $n \ge 3$ and $1 \le k < c(n)$, $B_k$ generally does not lie in $B_+^c(n)$ (only the full product $B_{c(n)} \in B_+^c(n)$ holds in general, while intermediate $B_k$ satisfy $\iota(w_0(n) w_k^{-1}) B_k, B_k \iota(w'_k) \in B_+^c(n)$).
- **Lean counterexample & repair**: `erratum_intermediate_longProduct_not_cUpperBorel` takes $n = 3$, $u = \mathrm{minRedDecomp}\ 3 = (121)$, $k = 1$, and $A_j = \mathrm{matThreeParamGL}\ 1\ 1\ 1 \in B_+^c(2)(\mathbb{Q})$, showing `(B_1 : Matrix (Fin 3) (Fin 3) ℚ) 2 2 = 1 ≠ 0` so `B_1 ∉ cUpperBorel 3 ℚ`, while `B_3 ∈ cUpperBorel 3 ℚ`. Full-product membership is `longProduct_mem_cUpperBorel` ([`LongProducts.lean`](Papers/arxiv_2601_18039/LongProducts.lean)).

### 3. Last Element of a $c$-Normalized Basis (§2.2, `L555`)

- **Compiled source claim**: Writes $u_{r+1} = c_r x^r / r!$.
- **Discrepancy**: Typographical index slip $c_r$ for $c_{r+1}$; the normalization condition $(b)_c$ (`L551`) gives $u_{r+1} = c_{r+1} x^r / r!$.
- **Lean counterexample & repair**: `erratum_last_flagNormalizedBasis_coeff` exhibits the discrepancy at $r = 1$ and $c = ![1, 2]$ on the admissible standard Taylor flag; `IsFlagNormalizedBasis.apply_last` ([`BerensteinZelevinsky.lean`](Papers/arxiv_2601_18039/BerensteinZelevinsky.lean)) proves the sharp identity with `c (Fin.last r)`.

### 4. Wronskian Action and Polynomial ODE on $W_{r+1}$ (§3.3–3.6, `L676`, `L690–697`, `L704`, `L726`, `L730`, `L739`)

- **Compiled source claims**:
  1. `L676`, `L704`, `L730`, `L739` write the $(i+1)$-st Wronskian coordinate of $A_i(a) u$ as $a f_{i+1}$ (and `L726` prints $x$ twice in $A_2(a) u$).
  2. `L690–697` states existence and uniqueness of a solution $\hat{f}_i = \frac{a_{i-1} a_{i+1}}{a_i} x + O(x^2)$ to $\mathrm{Wr}(f_i, \hat{f}_i) = f_{i-1} f_{i+1}$ directly after defining $W_{r+1}$ in $K[x]$.
- **Discrepancies**:
  1. Since $\det A(a) = a^{-1} \cdot a = 1$, $\mathrm{Wr}(A_i(a) u)_{i+1} = f_{i+1}$ (unchanged, not scaled by $a$). In `L726`, the second coordinate of $A_2(a)(1, x, x^2/2, \dots)$ is $a^{-1} x + x^2 / 2$, not $x$.
  2. On an arbitrary polynomial tuple $f \in W_{r+1}$, $\mathrm{Wr}(f_i, \hat{f}_i) = f_{i-1} f_{i+1}$ has a unique solution $\hat{f}_i$ in formal power series $K\llbracket x\rrbracket$, and a polynomial solution when $f \in \mathrm{Wr}(U)$, though not in $K[x]$ for general $f \in W_{r+1}$.
- **Lean counterexamples & repairs**:
  1. `erratum_wronskian_bzOpVec_coeff` checks `u = stdNormalizedCollection ℚ 2` with $a = 2, b = 3$, showing `wronskianSeq (bzOpVec 1 a u) 2 = 1 ≠ 2`, `(bzOpVec 1 a u 1 : ℚ[X]) ≠ X`, and `wronskianSeq (bzOpVec 0 b (bzOpVec 1 a u)) 2 = 1 ≠ 2`; repaired in `bzOpVec_wronskianSeq`, `wronskianSeq_bzOpVec_eq_bzWronskianSeriesOp`, and `bzOpVec_std_examples` ([`WronskianEvolution.lean`](Papers/arxiv_2601_18039/WronskianEvolution.lean)).
  2. `erratum_wronskian_ode_no_poly_solution` proves that for `f = ![1, 1 + X^2, 1] ∈ wronskianSpace ℚ 2`, no polynomial `h : ℚ[X]` solves `Wr(f_1, h) = f_0 f_2`, while a unique solution exists in `ℚ⟦X⟧`; repaired in `existsUnique_powerSeries_wronskian_ode` and `wronskian_pair_wronskianSeq_hat` ([`WronskianEvolution.lean`](Papers/arxiv_2601_18039/WronskianEvolution.lean)).

### 5. Two-Parameter $R$-Correspondence Step Formulas, Constraints, and Dimension (§7, `L1681`, `L1722`, `L1748`, `L1932`, `L1954`, `L1973`, `L1980`, `L2005`, `L2021`, `L2028`, `L2055–2167`)

- **Compiled source claims**:
  1. `L1681` and `L1722` print $b_6^{iv}$ for $b_5^{iv}$ in the denominator of $a_2^{vi}$ (`a_2^{vii}`), producing $a_2^{vii} = \frac{a_1' a_3'' a_3^v (a_5 b_3 + a_3 a_6 b_6)}{a_3 a_5 a_6 b_4}$ at `L1748` and `L2005`.
  2. `L1932` prints $a_2^v$ for $a_2^{vi}$ in $b_4^{vii}$, propagating to $a_1'''$ in `L1954` and $a_1$ in `L1980` and `L2028` (while `L1980` also misprints $a_2''' a_4^{vii 2}$ for $(a_2''')^2 a_4^{vii}$), and `L1973` and `L2021` print $b_1$ instead of $b_2'''$ for $b_1^{vii}$.
  3. Combining those printed formulas in `L2055–2157` introduces spurious constraints `(1b1)`, `(2b2)`, `(4a1)`, `(4b1)`, `(4b2)` and leads to the claim at `L2166–2167` that $f_+ = \mathrm{Im}(C_+^m)$ and $f_- = \mathrm{Im}(C_-^m)$ are birationally isomorphic to $\mathbb{A}^{12}$.
- **Discrepancies**: Without those copying typos, the true step compositions yield $a_2^{vii} = \frac{a_1' a_3^v (a_5 b_3 + a_3 a_6 b_6)}{a_3 a_6 b_6}$, $b_1^{vii} = \frac{a_6 b_4 b_5 b_6}{a_2''' b_2 b_3}$, and $b_4^{vii} = \frac{a_2^{vi} a_3 a_6^2 b_4 b_5 b_6^2}{a_4^{vii} (a_2''')^2 b_2 b_3 (a_5 b_3 + a_3 a_6 b_6)}$. The two correspondences still coincide birationally (`small_sonnet12_birationalEq`), with $a_1' a_3^v$, $a_3''$, and $a_1^{vi}$ remaining three independent fiber parameters (`15`-dimensional image varieties rather than $12$-dimensional).
- **Lean counterexample & repair**: `erratum_smaller_spurious_constraints_and_15d_fiber` evaluates `x = 1`, `u = ![2, 3, 1, 2]`, `v = ![1, 2, 4, 3/2]`, proving `(x, smallUpper12 x u) ∈ smallCPlusOpen ℚ ∩ smallCMinusOpen ℚ` while violating `(1b1)`, `(2b2)`, `(4a1)`, `(4b2)` and the misprinted `a_2^{vii}`, `b_1^{vii}`, `b_4^{vii}` formulas (both `L1980` and `L2028`), and exhibits four distinct points over `x = 1` via `smallUpper15` (`smallUpper15_injOn` in [`SmallerSonnet.lean`](Papers/arxiv_2601_18039/SmallerSonnet.lean); repaired closed formulas in [`SmallerCorrespondence.lean`](Papers/arxiv_2601_18039/SmallerCorrespondence.lean)).

### 6. Quasi-Inverse Composition $SR$ (§7.28, `L2196–2199`)

- **Compiled source claim**: Writes $(SR)(a_1, b_1, \dots, b_3)$ with $a_2'' = a_2 b_1 / b_3$ (`L2196`) and states that $a_1'' = a_1$ and $b_1 = b_3$ give the identity map (`L2199`).
- **Discrepancy**: Direct composition gives $a_2'' = a_2$, so setting $a_1'' = a_1$ alone already gives $SR = \mathrm{Id}$ without $b_1 = b_3$.
- **Lean counterexample & repair**: `erratum_smaller_SR_a2_and_b1_ne_b3` sets `x = of6 1 2 1 1 1 1` (`b_1 = 2 ≠ 1 = b_3`), `y = smallRStep x 1`, `z = smallSStep y 1`, giving `(x, y) ∈ SmallROpen ℚ`, `(y, z) ∈ smallSOpen ℚ`, `z 0 = x 0`, and `z = x` with `z 2 = 1 ≠ 2`; proved generally in `smallS_comp_smallR_eq` and `smallS_comp_smallR_id` ([`SmallerCorrespondence.lean`](Papers/arxiv_2601_18039/SmallerCorrespondence.lean)).

### 7. Lusztig $C_-$ Formula Typo $a_4 a_6$ for $a_4 a_5$ (§9, `L2846–2850`)

- **Compiled source claim**: Prints $a_1 a_2 + a_1 a_5 + a_4 a_6$ in three coordinates of the right-hand side $C_-$.
- **Discrepancy**: Typographical slip $a_4 a_6$ for $a_4 a_5$; the true denominator is $a_1 a_2 + a_1 a_5 + a_4 a_5$, matching $C_+$ identically.
- **Lean counterexample & repair**: `erratum_lusztig_CMinus_a4a6_typo` checks `a = of6 1 1 1 1 2 1 ∈ lusztigPlusDom ℚ ∩ lusztigMinusDom ℚ`, showing `(lusztigCMinus a) 5 = 1 / 5 ≠ 1 / 4`; repaired in `lusztigCMinus_eq` and `lusztigCPlus_eq_lusztigCMinus` ([`TripleOperation.lean`](Papers/arxiv_2601_18039/TripleOperation.lean)).

### 8. Two-Parametric Upper Diagonal Sergeev $(\beta)$ Specialization and Tail Prefactors (§10, `L2970–2972`, `L3040`, `L3050`)

- **Compiled source claims**:
  1. States that setting $x = y = z = 1$ and $c' = a + b/c$ in the §10.1 $R$-correspondence formula yields $(b c / (a + b c), a c, a + b/c, 1, 1, 1)$ (`L2970–2972`).
  2. Writes the third and fourth coordinates of the upper tail `(upper2)` (`L3040`) as $(\frac{f'}{e'^2 \bar d} P_3, f' P_4)$ and of the lower tail `(lower2)` (`L3050`) as $(\frac{f_1 d_1}{e_1 \bar f_1} R_3, f_1 d_1 R_4)$.
- **Discrepancies**:
  1. In `flaconR`, substituting $c' = a + b/c$ does not make $(x', y', z') = (1, 1, 1)$ (nor does $b / c'$ equal $b c / (a + b c)$). Making $(x', y', z') = (1, 1, 1)$ uniquely requires $c' = a b / (a c + b)$, which outputs $(c + b/a, a c, a b / (a c + b), 1, 1, 1)$.
  2. In both `(upper2)` (`L3040`) and `(lower2)` (`L3050`), the third and fourth prefactors are swapped: the true upper tail has $(f' P_3, \frac{f'}{e'^2 \bar d} P_4)$ and the true lower tail has $(d_1 f_1 R_3, \frac{d_1 f_1}{e_1 \bar f_1} R_4)$, with $P_i = R_i$ (`flaconUpper_tail_eq`, `flaconLower_tail_eq`, `flaconUpperP_eq_flaconLowerR`).
- **Lean counterexample & repair**: `erratum_flacon_sergeevBeta_specialization` tests $(a, b, c) = (2, 1, 2)$, showing `flaconR 2 1 2 1 1 1 (5/2)` differs in coordinates `0, 3, 4, 5`, while `c' = 2 / 5` matches `flaconR_sergeevBeta_repaired`; `erratum_flacon_tail_prefactor_swap` verifies the swapped third/fourth tail prefactors in `L3040`/`L3050`, repaired in `flaconUpper_tail_eq` and `flaconLower_tail_eq` ([`FlaconOperation.lean`](Papers/arxiv_2601_18039/FlaconOperation.lean)). Minor notation slips in `L2983`, `L2991`, `L3012`, `L3022` (`d'` for `\bar d`, `e'_1` for `e_1`, `c_1` for `d_1`) are also normalized in `FlaconOperation.lean`.

### 9. Truncated Long-Product Left Permutation and Wronskian Coordinates (§12.3–12.5, `L3369`, `L3379`, `L3392`, `L3396`; §13.2, `L3429`, `L3450`)

- **Compiled source claims**:
  1. Part (a) of Theorem 12.4 (§12.4, `L3379`) and Theorem 12.5 (§12.5, `L3396`) states that $w_k$ is the unique permutation with $\iota(w_k) A(\mathbf{a})_{\le k} \in B_+^c(n)$. Section 13.2 (`L3429`) applies $\iota(w_k) A(\mathbf{a})_{\le k}$ to $(u_n, \dots, u_1)^T$ and concludes $w_m(0) \in \mathbb{C}^*$.
  2. Minor notational slips: `L3369` prints $s_n$ for $s_{n-1}$ in the maximal reduced decomposition, `L3392` and `L3428` write $1 \le k \le n$ for $1 \le k \le c(n)$, and `L3450` prints $e_i$ for $e_k$.
- **Discrepancy**: Because $w_0(n) = w_k w'_k$, the unique left permutation satisfying $\iota(\sigma) A(\mathbf{a})_{\le k} \in B_+^c(n)$ is $\sigma = w_0(n) w_k^{-1}$ rather than $w_k$ (matching $w_k$ only at $k = c(n)$). Using $\iota(w_k)$ fails to make the product $c$-upper triangular and causes initial Wronskians to vanish at $0$.
- **Lean counterexample & repair**: `erratum_permutDecomp_and_wronskianCoord_leftPerm` checks $n = 3$, $u = \mathrm{minRedDecomp}\ 3 = (121)$, $k = 1$, $a_i = b_i = c_i = 1$, showing `w_1 = s_1 ≠ s_1 s_2 = w_0(3) w_1⁻¹`, entry `(2, 2)` of `ι(w_1) A(a)_{≤ 1}` is `1 ≠ 0`, `ι(w_1) A(a)_{≤ 1} ∉ cUpperBorel 3 ℚ`, and the resulting first coordinate on `stdNormalizedCollection ℚ 2` is $x^2 / 2$ (vanishing at $0$), while `ι(w_0(3) w_1⁻¹)` puts the product in $B_+^c(3)$ and gives `wronskianCoord ... 0` nonzero at $0$. Repaired in `permutDecompGen`, `minRedDecomp_permutDecomp`, `maxRedDecomp_permutDecomp` ([`LongProducts.lean`](Papers/arxiv_2601_18039/LongProducts.lean)), and `wronskianCoord_eval_zero_ne_zero` ([`WronskianEvolution.lean`](Papers/arxiv_2601_18039/WronskianEvolution.lean)).
