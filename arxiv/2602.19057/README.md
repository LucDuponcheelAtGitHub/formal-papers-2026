# Structural Analysis of Directional qLDPC Codes (`arXiv:2602.19057v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions,
theorems, corollaries, and concrete code witnesses in Mohammad Rowshan, *"Structural Analysis of
Directional qLDPC Codes"* (`arXiv:2602.19057v1`), built on `InformationTheory.CSSCode`,
`InformationTheory.CSSCode.PermEquiv`, and the group-algebra / block-circulant API in
`PaperLib.InformationTheory.Coding`. Every theorem in this paper formalization and in the new
supporting `PaperLib` modules is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source
`_analys_dir_codes8.tex` (`arXiv:2602.19057v1`).

1. **Theorem 1 (Layout Coset Theorem, Section III.C, lines 994–1001; Appendix B, lines 2177–2186) — Ordered-pair difference multiplicity vs. static overlap parity.**
   The paper defines $\Delta_{\mathrm{odd}}(W)$ using the *ordered-pair* multiplicity
   $\mu(v) = |\{(i, j) : 1 \le i < j \le w,\, Q_j - Q_i = v\}|$ (line 820) and defines
   $P(W)$ as a set $\{Q_1, \dots, Q_w\}$ (line 600), yet Theorem 1 and Appendix B identify
   $|S_a \cap S_b| \bmod 2$ with $\mu(b - a) \bmod 2$ and conclude that static CSS commutation
   is equivalent to constancy on cosets of $L(W) = \mathrm{span}_{\mathbb{Z}}(\Delta_{\mathrm{odd}}(W))$.
   That equivalence fails in both directions on general words:
   - *Opposite-pair cancellation ($\delta$ and $-\delta$ both occur with odd ordered multiplicity)*:
     For the closed length-4 word $W = \texttt{NESW}$ (`wordNESW`, with distinct offsets), both
     $(1, 1)$ and $(-1, -1)$ satisfy $\mu = 1$, while the full-pair multiplicity of $\pm(1, 1)$ is
     $\mu(1, 1) + \mu(-1, -1) = 2 \equiv 0 \pmod 2$. Consequently, the row-alternating layout
     satisfies both static set-support commutation and mod-2 step-sum commutation on $\mathbb{Z}^2$
     and on $\mathbb{Z}_8 \times \mathbb{Z}_6$, yet is not constant on cosets of
     `oddDiffLattice wordNESW` (`counterexample_wordNESW_commutes_not_cosetConstant` in
     `Papers/arxiv_2602_19057/LayoutCosetTheorem.lean`).
   - *Repeated offsets from backtracking*: For the length-3 word $W = \texttt{NSE}$ (`wordNSE`),
     $Q_1 = Q_2 = (0, 1)$, so $\Delta_{\mathrm{odd}}(\texttt{NSE}) = \{(0, 0)\}$ and
     `oddDiffLattice wordNSE = ⊥`. Every layout is vacuously coset-constant for $L(W) = \{0\}$
     (and commutes in the mod-2 step-sum model), whereas the *set*-support intersection
     $((1, 0) + P(\texttt{NSE})) \cap ((2, -1) + P(\texttt{NSE})) = \{(2, 0)\}$ has odd
     cardinality $1$ under row alternation (`counterexample_wordNSE_cosetConstant_not_setSupportCommuting`
     in `Papers/arxiv_2602_19057/LayoutCosetTheorem.lean`).

   *Sharp formalizations*: Under the paper's assumptions on $W$, coset constancy on
   `oddDiffLattice W` is unconditionally sufficient for CSS commutation on $\mathbb{Z}^2$ and on
   every even torus (`isInfStepSumCommuting_of_cosetConstant`,
   `isCommutingTorusLayout_of_cosetConstant`); exact equivalence holds for static step-sum
   commutation when replacing `oddDiffLattice W` by `fullOddDiffLattice W`
   (`isInfStepSumCommuting_iff_cosetConstant_full`, matching `oddDiffLattice W` whenever
   $\Delta_{\mathrm{odd}}(W) \cap (-\Delta_{\mathrm{odd}}(W)) = \emptyset$), and holds for
   `oddDiffLattice W` itself when rephrased as ordered-pair schedule compatibility
   (`isScheduleCompatibleInfLayout_iff_cosetConstant`).

2. **Proposition 1 (Equivalence induces code isomorphism, Section IV, lines 1096–1099; Appendix C, lines 2188–2194) — Closed-walk hypothesis for cyclic shifts.**
   Definition 3 (Word equivalence, lines 1089–1094) includes arbitrary cyclic shifts of letters in
   $W \sim W'$, and Proposition 1 states without a closed-walk hypothesis that $W \sim W'$ implies
   $P(W')$ is an affine image of $P(W)$ and induces isomorphic directional CSS codes on compatible
   tori. When the walk endpoint $S_w \neq (0, 0)$, shifting the first letter off the front
   changes the sequence of partial sums modulo no lattice translation, so the cyclic shift does
   not act as an affine transformation of $P(W)$:
   - Taking $W = \texttt{NEEN}$ (`wordNEEN`, with $S_4 = (2, 2) \neq (0, 0)$) and its 1-step cyclic
     shift $W' = \texttt{EENN}$ (`wordEENN`), we have $P(\texttt{NEEN}) = \{(0, 1), (1, 2), (3, 2), (4, 3)\}$
     (collinear / parallelogram pair $(0, 1) + (4, 3) = (1, 2) + (3, 2)$) whereas
     $P(\texttt{EENN}) = \{(1, 0), (3, 0), (4, 1), (4, 3)\}$ has no distinct-element parallelogram,
     so no affine bijection of $\mathbb{Z}^2$ maps $P(\texttt{NEEN})$ onto $P(\texttt{EENN})$
     (`not_exists_affineEquiv_supportPattern_wordNEEN_wordEENN` in
     `Papers/arxiv_2602_19057/WordSymmetry.lean`). Moreover, under the row-alternating layout on
     $\mathbb{Z}_8 \times \mathbb{Z}_6$, `wordNEEN` commutes (`commuting_wordNEEN_rowAlternating_8_6`)
     while `wordEENN` fails CSS commutation (`not_commuting_wordEENN_rowAlternating_8_6`).

   *Sharp formalization*: Dihedral symmetries (`d4TorusCSSPermEquiv`, `d4RectCSSPermEquiv`) and
   reversal with direction inversion (`revInvWordCSSPermEquiv`) induce code isomorphisms
   unconditionally for all words, while cyclic shifts and the combined equivalence `WordEquiv`
   induce affine support equivalences and torus `CSSCode.PermEquiv` isomorphisms under the
   closed-walk hypothesis `walkEndpoint W = (0, 0)`
   (`exists_affine_supportPattern_of_wordEquiv_closed`, `exists_cssPermEquiv_of_wordEquiv_closed`).

3. **Section V.A (A two-step difference identity, lines 1122–1125) — Missing $(0, 0)$ in the two-step difference alphabet $\Sigma$.**
   Line 1124 defines
   $\Sigma := \{u + v : u, v \in \mathcal{D}\} = \{(\pm 2, 0), (0, \pm 2), (\pm 1, \pm 1)\}$,
   listing only the $8$ nonzero sums and omitting $(0, 0) = N + S = E + W$. On any immediate
   backtracking step such as $W = \texttt{NS}$ (`[.N, .S]`), consecutive offsets satisfy
   $Q_2 - Q_1 = (0, 0) \in \{u + v : u, v \in \mathcal{D}\}$, which does not belong to the
   eight-element set (`sub_routeOffsets_backtracking_NS_notMem` and `twoStepAlphabet_eq_insert`
   in `Papers/arxiv_2602_19057/RouteInverse.lean`). The reconstruction theorem
   (`existsUnique_routeOffsets_eq_iff`, Proposition 2) holds verbatim using the full nine-element
   alphabet `twoStepAlphabet`, while `nonBacktrackingTwoStepAlphabet` characterizes consecutive
   offsets in non-backtracking words (`routeOffset_succ_sub_mem_nonBacktrackingTwoStepAlphabet_iff`).

4. **Example 5 (Two- and four-coset words, Section VIII.A, lines 1467–1470) — Finite-torus
   divisibility requirement `4 ∣ L_x` and `4 ∣ L_y` for the four-coset sheared lattice.**
   Section VIII.A (line 1449) assumes $(L_x, L_y)$ are chosen so that the torus image of $L(W)$
   is a subgroup preserving $\Lambda_A$ (which holds for all even $L_x, L_y$ since every vector in
   $L(W)$ has even coordinate sum), and Example 5 states that
   $L(W) = \mathrm{span}_{\mathbb{Z}}\{(4, 0), (2, 2)\}$ yields $c = 4$ ancilla cosets
   ($2^{4-1} = 8$ layouts modulo swap). When $4 \nmid L_x$ or $4 \nmid L_y$, the modular invariant
   $(x - y) \bmod 4$ does not descend to $\mathbb{Z}_{L_x} \times \mathbb{Z}_{L_y}$ and the
   torus subgroup collapses onto `evenSquareLattice`:
   - For $(L_x, L_y) = (12, 6)$, the lattice vector $(-10, 6) = -4(4, 0) + 3(2, 2) \in
     \mathrm{span}_{\mathbb{Z}}\{(4, 0), (2, 2)\}$ projects modulo $(12, 6)$ to $(2, 0)$, and
     for $(L_x, L_y) = (6, 6)$ the vector $(2, 6) = -(4, 0) + 3(2, 2)$ likewise projects to
     $(2, 0)$. In both cases `torusLatticeSubgroup` collapses to `evenSquareLattice`, yielding
     $c = 2$ ancilla cosets and $2$ layouts modulo swap rather than $4$ and $8$
     (`counterexample_shearedFourTwoLattice_torus_collapse` in
     `Papers/arxiv_2602_19057/LayoutEnumeration.lean`).

   *Sharp formalization*: Under the explicit divisibility hypotheses `4 ∣ Lx` and `4 ∣ Ly`,
   `ancillaCosetCount_shearedFourTwoLattice` and its corollaries (`ancillaCosetCount_wordNE3N`,
   `ancillaCosetCount_wordN2E3N2`, `ancillaCosetCount_wordNE2NE2N`, and the `16 × 8` witness
   `ancillaCosetCount_wordNE2NE2N_16_8`) prove $c = 4$, $16$ coset-constant layouts, and $8$
   layouts modulo global $X \leftrightarrow Z$ swap.

## Source & Attribution

- **Title**: *Structural Analysis of Directional qLDPC Codes*
- **Author(s)**: Mohammad Rowshan
- **Copyright**: Copyright © 2026 Mohammad Rowshan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19057 (`arXiv:2602.19057v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2602.19057v1` (compiled source:
  `_analys_dir_codes8.tex`).
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Included**: Sections II–XI and Appendices A–Q — checkerboard torus bipartition, route-to-offset
  formula (Lemma 1, Appendix A), Example 1 (`8 × 6` code), odd-multiplicity difference lattices,
  Layout Coset Theorem repairs and counterexamples (Theorem 1, Example 2, Table I, Appendix B),
  layout enumeration, finite-torus `4 ∣ Lx, 4 ∣ Ly` repair/counterexample, and canonicalization
  (Propositions 6–7, Example 5, Definition 7, Appendices L–M), word equivalence, closed-walk code
  isomorphism, open-walk counterexample, and canonicalization (Definition 3, Proposition 1,
  Appendices C–D), route reconstruction and non-realizable pattern (Proposition 2, Example 3,
  Appendix E), rectangle admissibility bound and group-algebra encoding (Proposition 3,
  Appendix F), quasi-cyclic block-circulant expansion and annihilator rank reduction
  (Propositions 4–5, Theorem 2, Proposition 8, Corollary 1, Appendices G–I and N), exact `6 ∣ d`
  dimension-collapse criterion for `NE^2NE^2N` (Example 4, Lemma 2, Theorem 3, Theorem 4, Table III
  in Section XI, Appendices J–K and Q), and the `12m × 6m` case-study family with mod-6 row
  dependencies and `2m`-weight commuting motifs (Propositions 9–10, Appendices O–P, exact `m = 1`
  code parameters `[[36, 4, 2]]`, and analytical parameter brackets `2 ≤ d_X, d_Z ≤ 2m` for Table II
  in Section XI).
- **Standing divisibility requirement in Example 5**: For the sheared lattice
  `span_ℤ {(4, 0), (2, 2)}`, having four distinct ancilla cosets on `ZMod Lx × ZMod Ly` requires
  `4 ∣ Lx` and `4 ∣ Ly` (so `(x - y) mod 4` descends to the torus). When `4 ∤ Lx` or `4 ∤ Ly`
  (e.g., on `12 × 6` or `6 × 6`), the torus subgroup collapses to `evenSquareLattice` with `c = 2`
  (`counterexample_shearedFourTwoLattice_torus_collapse`; see `## Formalization Notes`).
- **Outside mathematical theorem scope**: In Section XI, Table II reports exhaustive-search
  distance outputs (`d_X = d_Z = 4` for `m = 2`, and the screening lower bound `d_X, d_Z > 3` at
  cutoff weight `w_max = 3` for `m = 3`), and Table IV reports numerical word-search scan outputs
  (`16 × 8`, `w_max = 4`). These numerical search columns — together with circuit-level gate
  scheduling / decoder simulations (Section XII) — are empirical computational outputs outside the
  formal theorem scope. For Table II, the formalization establishes exact `d_X = d_Z = 2` at
  `m = 1` and the analytical brackets `2 ≤ d_X, d_Z ≤ 2m` for all `m ≥ 1` (`2 ≤ d_X, d_Z ≤ 4` at
  `m = 2` and `2 ≤ d_X, d_Z ≤ 6` at `m = 3`).

## Module Map

### Supporting Foundation Modules (`PaperLib.InformationTheory.Coding`)

| Module | Summary |
|:--- |:--- |
| `PaperLib/InformationTheory/Coding/CSSCode.lean` | Canonical `InformationTheory.CSSCode` carrier, subspaces, logical dimension, and quantum minimum distance |
| `PaperLib/InformationTheory/Coding/CSSPermEquiv.lean` | `CSSCode.ofRowsOrthogonal`, `CSSCode.swapXZ`, sector distances `xMinDistance`/`zMinDistance`, transpose-kernel dimension formula, and `CSSCode.PermEquiv` |
| `PaperLib/InformationTheory/Coding/GroupAlgebraCode.lean` | `annihilatorPair`, `groupCirculant`, `blockCirculantRow`, bivariate torus quotient isomorphism `bivariateQuotAlgEquiv`, horizontal-sum idempotent `horizSumIdemp`, and 1D cyclic annihilator reduction |

### Paper Modules (`Papers.arxiv_2602_19057`)

| Module | Source Coverage |
|:--- |:--- |
| `Papers/arxiv_2602_19057.lean` | Public umbrella exporting all paper modules |
| `Papers/arxiv_2602_19057/Basic.lean` | Section II & Appendix A: direction words, `walkPos`, `routeOffset` (Lemma 1), `supportPattern` (Fig. 3), `DataSite`, `AncillaSite`, `dataSiteEquivFin`, `TorusLayout`, `rowAlternatingLayout` |
| `Papers/arxiv_2602_19057/TorusCode.lean` | Section II: `translatedSupport` coverage (Remark 2), `routeCheckRow`, `patternCheckRow`, `hxMatrix`, `hzMatrix`, `directionalCSSCode`, Example 1 (`8 × 6`) |
| `Papers/arxiv_2602_19057/LayoutLattice.lean` | Sections III & X.A–B: infinite lattice, `diffMultiplicity`, `oddDiffLattice`, `fullOddDiffLattice`, Fig. 4, Table I, Fig. 9 (`evenSquareLattice`, `shearedFourTwoLattice`) |
| `Papers/arxiv_2602_19057/LayoutCosetTheorem.lean` | Section III & Appendix B: Theorem 1 static/schedule/torus repairs, row-alternating commutation for all five benchmark words, and `wordNESW`/`wordNSE` counterexamples |
| `Papers/arxiv_2602_19057/LayoutEnumeration.lean` | Section VIII & Appendices L–M: `AncillaCoset`, `2^c` and `2^(c - 1)` counts (Prop. 6, Ex. 5), `12 × 6`/`6 × 6` collapse counterexample, `translationLayoutCSSPermEquiv` (Prop. 7), `canonicalTorusLayout` (Def. 7) |
| `Papers/arxiv_2602_19057/WordSymmetry.lean` | Section IV & Appendices C–D: `D4Sym`, `revInvWord`, closed-walk `cyclicShiftWord` `PermEquiv` (Prop. 1), open-walk `wordNEEN`/`wordEENN` counterexample, `WordEquiv`, `canonicalWord` |
| `Papers/arxiv_2602_19057/RouteInverse.lean` | Sections V–VI & Appendices E–F: two-step identity, backtracking `(0, 0)` counterexample, `reconstructWord` (Prop. 2), `nonrealizablePattern` (Ex. 3), rectangle admissibility (Prop. 3), `patternGroupAlgebraElem` |
| `Papers/arxiv_2602_19057/QuasiCyclic.lean` | Sections VII.A–C, IX & Appendices G–I, N: `CoarseTorus`, `QCRing`, `qcCheckVecX`/`Z`, block-circulant expansion (Prop. 4–5), annihilator rank deficiency (Thm. 2, Prop. 8, Cor. 1) |
| `Papers/arxiv_2602_19057/DimensionCollapse.lean` | Sections VII.D, X.E, XI (Table III) & Appendices J–K, Q: involution commutation, Example 4, `horizSumIdemp` annihilation (Lemma 2), cyclotomic GCD dimension formula (Thm. 3), and thin-rectangle `6 ∣ d` collapse (Thm. 4) |
| `Papers/arxiv_2602_19057/CaseStudyDeps.lean` | Sections X.C, XI (Table II) & Appendix O: `caseStudyCSSCode` (`[[36m², 4]]`) and mod-6 row dependencies (`xRowDep02`/`04`, `zRowDep13`/`15`, Prop. 9) |
| `Papers/arxiv_2602_19057/CaseStudyMotif.lean` | Sections X.D, XI (Table II) & Appendix P: `2m`-weight commuting motif (Prop. 10), `2 ≤ d_X, d_Z, d ≤ 2m`, exact `[[36, 4, 2]]` at `m = 1`, and analytical `m = 1, 2, 3` brackets (`caseStudy_table_params`) |
