# Universality Results for Random Matrices over Finite Local Rings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Universality results for random matrices over finite local rings*
- **Author(s)**: Nikita Lvov
- **Copyright**: Copyright © 2026 Nikita Lvov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10821 (`arXiv:2601.10821v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This directory contains a complete Lean 4 formalization of the compiled LaTeX source of
`arXiv:2601.10821v2` (`2026-09-09` source, strictly up to `\end{document}` at
`Main_File.tex:2670`), proved unconditionally **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

Every formalizable definition, lemma, proposition, theorem, and corollary across Sections 1–4 is
formalized faithfully inside `namespace Papers.arxiv_2601_10821` and exported via
`Papers/arxiv_2601_10821.lean`. Four minor statement discrepancies in the compiled source are
repaired sharply, with compiling counterexamples to the literal printed versions documented in
[Formalization Notes](#formalization-notes) (in addition, a typographical slip at `Main_File.tex:685` writing
$\det(\mathcal{M}_{n,n})$ in place of $\det(\mathcal{U}_{n,n})$ is formalized in its intended form
matching Theorem 1.1(B)).

---

## Module Architecture

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `SignedMeasures.lean` | §4.1–§4.2 | Uniform PMFs (`uniformOfFinite` wrapping `PMF.uniformFintype`), signed-measure inner product (`eqn:innerproduct`), $\ell^1/\ell^2$ norms, pushforward, discrete TV distance `pmfTvDist` bridged to `MeasureTheory.tvDist`, and product $\ell^2$ multiplicativity |
| `CosetMeasures.lean` | §4.2–§4.3 | Quotient reductions $\nu \bmod N$ and $\nu \bmod I$, coset-constant subspaces $\mathcal{P}(M, N)$, averaging projections $\mathrm{proj}_N$, and orthogonality (`sublem:orthogonal`) |
| `FourierDecomposition.lean` | §4.2–§4.3, §2.3, §4.9 | Orthogonal Fourier component subspaces $V(M, N)$ (`lem:orthogonal`, `eqn:redundantdecomposition`), componentwise $\ell^1$ bound (`lem:secondinequality`), and coset randomization $\mathbf{v} + B$ |
| `FourierModules.lean` | §4.4–§4.4.1 | Fourier modules (`IsFourierModule`), submodule closure (`lem:fouriersubmodule`), unique minimal submodule sufficiency (`lem:insertedlemma`), and classification over fields (`lem:vkdim`, `lem:notfourier`, `thm:fouriermodulesoverk`) |
| `DualizingModule.lean` | §4.4.2, §4.5–§4.6 | Dualizing module $\omega$ (reusing `Module.IsCanonicalModule`, `TauCeti.MatlisDual`), submodules $\omega_I$ and Properties (A)–(F), classification of Fourier modules over $R$ (`thm:mainfouriercharacterization`), $R^\times$-orbits (`lem:chieqclass` + counterexample), and $\dim V(\omega_I, 0) = |(R/I)^\times|$ |
| `DualizingFourier.lean` | §2.3, §4.1, §4.6–§4.9 | Orbit Fourier decomposition (Theorem 4.1 / `thm:centraltheorem`, `cor:chidecomposition`), isotypic components $W(M, I)$ (`lem:twodecompositions`, `thm:twodecompositions`), central $\ell^1/\ell^2$ inequality (`thm:maininequality` + Remark), and Lemma 2.4 (`lem:measuresonmodules`) + counterexample |
| `ModulePresentation.lean` | §1.1 | Canonical isomorphism-class carrier `FinModIsoClass R`, minimal generator count and presentation difference (`minGenCount`, `minPresDiff`), i.i.d. and Haar random matrix PMFs, column span, cokernel class, and right $SL_m(R)$-invariance |
| `SawinWood.lean` | §1.1 | Nakayama surjection counting, finite-$n$ Haar cokernel law, and asymptotic Sawin--Wood formula (`eqn:sawinwood`) |
| `FriedmanWashington.lean` | §1.1 | Specializations to $R = \mathbb{Z}/p^e\mathbb{Z}$ and Haar random matrices over $\mathbb{Z}_p$ (`NumberTheory.CohenLenstra.padicIntHaarProb` and `padicMatrixHaarProb` from `PadicHaarMeasure`; `thm:friedmanwashington`, `eqn:friedmanwashington`, `eqn:friedmanwashingtonu`) |
| `EntryNonDegeneracy.lean` | §1.1.1, §2.2, §3.1 | `NotIdealCosetSupported`, `NotSubringCosetSupported`, `NotAffineSubringSupported`, affine normalization (`eqn:zeroone`), `residueModPMF`, `maxEntryBound`, `betaParam`, and `minNonzeroEntryProb` |
| `Equidistribution.lean` | §3.2–§3.4 | Discrete Fourier coefficients on finite abelian groups (`PMF.addConv`), $\varepsilon$-equidistribution (Lemma 3.3 / `lem:equidist`, Theorem 3.4 / `thm:equidist`, Lemma 3.5 / `lem:aux:equidist`), $\mathcal{C}_1/\mathcal{C}_2/\mathcal{C}_3$ partition, $\mathcal{C}_1$ bound (Lemma 3.6 / `lem:cone`), Lemma 3.10 (`lem:notamodule`), and $\mathcal{C}_2$ bound (Theorem 3.7 / `thm:ctwo`; the §3.4 intermediate helpers Lemma 3.8, Corollary `eqn:corollaryequation`, and Lemma 3.9 are proved privately/inline inside `exists_proper_addSubgroup_closure_tupleClassC2` and `sum_tupleClassC2_pmfLinfNorm_pow_le`) |
| `C3Bounds.lean` | §3.5 | Iterative subgroup extraction (Theorem 3.13 / `thm:auxcthree`, Lemma 3.14 / `eqn:sumrv`, Lemma 3.15 / `lem:betaepsilon`), combinatorial bounds (Lemma 3.16 / `eqn:combinatorialbound`, repaired `eqn:combinatorialboundtwo` + counterexample), and main $\mathcal{C}_3$ bound (Theorem 3.11 / `thm:maincthreetheorem`) |
| `MomentInequality.lean` | §3.1, §3.6 | Cokernel surjection moments, spanning-tuple reduction, quantitative and qualitative random matrix inequalities (Theorem 3.2 / `thm:fundamentalmomentinequality`, Theorem 3.1), and mixed uniform/i.i.d. entry replacement (Lemma 3.17 / `lem:uniformentries` & Corollary) |
| `ColumnSwapping.lean` | §2.1–§2.3 | Appended-column coset randomization, Fourier-orbit reduction (`lem:firstreduction`), per-ideal orbit estimate (`eqn:chisumomegai`), central inequality (Lemma 2.3 / `lem:centralinequality` + counterexample), quantitative and qualitative column-swapping estimates (Theorem 2.2 / `thm:quantheorem`, Theorem 2.1 / `thm:qualtheorem`), and upper-unitriangular double-coset quotient corollary |
| `Universality.lean` | §1.1.1, §2.2.1 | Hybrid column-replacement Lindeberg telescoping for arbitrary right $SL_m(R)$-invariant maps, main universality theorem (Theorem 1.1 / `thm:firsttheorem:estimate`, Parts (A)–(C) in both asymptotic and quantitative $O(\theta^n)$ forms, plus `MeasureTheory.tvDist` bridges), Sawin--Wood cokernel convergence corollary, and determinant universality corollary |
| `UniversalityExamples.lean` | §1.1.1, §2.2, §3.1 | Counterexample on $\mathbb{F}_4[\varepsilon]/(\varepsilon^2)$ refuting unit-scaling invariance of literal `NotSubringCosetSupported` and its sufficiency for Theorems 2.1–2.2 (`thm:qualtheorem`/`thm:quantheorem`); intended-domain joint non-vacuity witness on $\mathbb{Z}/4\mathbb{Z}$ with $\mathrm{Bernoulli}(1/2)$ entries |

---

## Key Headline Results

All declarations live in `namespace Papers.arxiv_2601_10821`:

- **Main Universality Theorem (Theorem 1.1 / `thm:firsttheorem:estimate`, `Universality.lean`)**:
  - General right $SL_m(R)$-invariants: `pmfTvDist_slInvariant_le_of_minNonzeroEntryProb`,
    `pmfTvDist_slInvariant_le`, `tendsto_pmfTvDist_slInvariant_zero`.
  - Part (A) (cokernels): `pmfTvDist_matrixCokerClass_le_of_minNonzeroEntryProb`,
    `pmfTvDist_matrixCokerClass_le`, `tendsto_pmfTvDist_matrixCokerClass_zero`,
    `tvDist_toMeasure_matrixCokerClass_le`, `tendsto_tvDist_toMeasure_matrixCokerClass_zero`.
  - Part (B) (joint cokernel and determinant): `pmfTvDist_matrixCokerClass_det_le_of_minNonzeroEntryProb`,
    `pmfTvDist_matrixCokerClass_det_le`, `tendsto_pmfTvDist_matrixCokerClass_det_zero`,
    `tendsto_tvDist_toMeasure_matrixCokerClass_det_zero`.
  - Part (C) (column span and joint span–determinant): `pmfTvDist_matrixColSpan_le`,
    `tendsto_pmfTvDist_matrixColSpan_zero`, `pmfTvDist_matrixColSpan_det_le`,
    `tendsto_pmfTvDist_matrixColSpan_det_zero`.
  - Corollaries (Sawin--Wood cokernel law and determinant universality):
    `tendsto_iidMatrix_coker_prob`, `pmfTvDist_det_le`, `tendsto_pmfTvDist_det_zero`,
    `tendsto_iidMatrix_det_prob_sub_haar`.
- **Column-Swapping Estimate (Theorems 2.2 and 2.1 / `thm:quantheorem`, `thm:qualtheorem`, `ColumnSwapping.lean`)**:
  `columnSwapping_quant_mixed_of_minNonzeroEntryProb`, `columnSwapping_quant`,
  `columnSwapping_qual`, and `pmfTvDist_unitUpperTriDoubleCoset_appendCol_le`.
- **Random Matrix Moment Inequality (Theorem 3.2 / `thm:fundamentalmomentinequality`, `MomentInequality.lean`)**:
  `surjLargeDevSum_iidMatrixPMF_le_of_minNonzeroModProb`,
  `surjLargeDevSum_mixedEntryMatrixPMF_le_of_minNonzeroModProb`,
  and `surjLargeDevSum_pmfMatrixAdd_le`.
- **Fourier Decomposition on Finite $R$-Modules (Theorem 4.1 / `thm:centraltheorem`, `thm:maininequality`, `DualizingFourier.lean`)**:
  `isInternal_fourierOrbitSubspace`, `isInternal_isotypicSubspace`,
  `sum_signedL1Norm_fourierComponentProj_le`, and `signedL1Norm_fourierOrbitProj_toProbDist_le`.
- **Sawin--Wood & Friedman--Washington Laws (`SawinWood.lean`, `FriedmanWashington.lean`)**:
  `toProbDist_map_haarMatrixPMF_coker`, `tendsto_haarMatrix_coker_prob`,
  `tendsto_padicMatrix_coker_prob`, and `tendsto_padicMatrix_coker_prob_zero`.
- **Joint Non-Vacuity Witness (`UniversalityExamples.lean`)**:
  `nonvacuity_witness_zmod4_bernoulli` verifies simultaneously on the non-field finite local ring
  $\mathbb{Z}/4\mathbb{Z}$ with non-uniform $\mathrm{Bernoulli}(1/2)$ entries that all standing
  hypotheses hold with $\mathrm{maxL2LinfBound}(\mathbb{Z}/4\mathbb{Z}, \mu) = \sqrt{2}/2 < 3/4 < 1$,
  instantiating every headline universality conclusion with explicit decay $O((3/4)^n)$.

## Formalization Notes

This section records four mathematical statement discrepancies identified in the compiled LaTeX
source of Nikita Lvov, *"Universality results for random matrices over finite local rings"*
(`arXiv:2601.10821v2`, `2026-09-09` source, strictly up to `\end{document}` at
`Main_File.tex:2670`), together with verified Lean 4 counterexamples under all standing hypotheses
and the sharpened statements formalized in `Papers/arxiv_2601_10821/`, followed by a structural
note on the §3.4 intermediate helpers.

---

### 1. Unit-scaling invariance of the non-subring condition (`Main_File.tex`, §1.1.1 lines 188–190; §2.2 Theorem 2.1 lines 436–438; §3.1.1 Remark `eqn:zeroone` lines 1503–1505)

- **Compiled statement**: The paper assumes that the entry distribution $\xi$ is "not concentrated
  on the translate of a subring, or the translate of an ideal of $R$" (`NotSubringCosetSupported`),
  and Remark `eqn:zeroone` (`Main_File.tex`, lines 1503–1505) asserts that this condition is
  preserved under multiplication by a unit in $R$ (so that one may normalize $0, 1 \in \mathrm{supp}(\xi)$
  while preserving the hypothesis).
- **Discrepancy**: Multiplication by a unit in $R^\times$ does not preserve the property of not
  being supported on a translate $r_0 + B$ of a proper subring $B \subsetneq R$, and literal
  `NotSubringCosetSupported` does not suffice for Theorem 2.1 (`thm:qualtheorem`) or Theorem 2.2
  (`thm:quantheorem`).
- **Counterexample**:
  `Papers.arxiv_2601_10821.counterexample_notSubringCosetSupported_insufficient`
  (`Papers/arxiv_2601_10821/UniversalityExamples.lean`). Over the non-field finite local ring
  $R = \mathbb{F}_4[\varepsilon]/(\varepsilon^2)$ ($|R| = 16$), pick $\alpha \in \mathbb{F}_4 \setminus \mathbb{F}_2$
  and let $\mu$ be uniform on $\alpha \cdot \mathbb{F}_2[\varepsilon]$. Then $\mu$ satisfies both
  `NotIdealCosetSupported` and literal `NotSubringCosetSupported`, yet scaling by $\alpha^{-1} \in R^\times$
  places the support inside the proper subring $\mathbb{F}_2[\varepsilon] \subsetneq R$. Moreover,
  at offset $u = -1$ (matrices of size $(n+1) \times n$), every matrix in the support admits a
  nonzero left kernel vector over $\mathbb{F}_2[\varepsilon]$ with a unit coordinate, forcing the
  column-swapping expectation to be at least $3/2$ for every $n \ge 1$.
- **Sharp repair**: Replace literal `NotSubringCosetSupported` by `NotAffineSubringSupported`
  (not supported on $r_0 + u B$ for any proper subring $B \subsetneq R$, $r_0 \in R$, $u \in R^\times$),
  which is invariant under all affine transformations $r \mapsto r_0 + u r$ and coincides with
  `NotSubringCosetSupported` whenever $0, 1 \in \mathrm{supp}(\xi)$ (and holds automatically when
  $R$ has no proper subrings, such as $R = \mathbb{Z}/p^e\mathbb{Z}$). All main theorems in
  `MomentInequality.lean`, `ColumnSwapping.lean`, and `Universality.lean` are proved under
  `NotIdealCosetSupported` and `NotAffineSubringSupported`.

---

### 2. Missing $\|\nu\|_1$ scaling in Lemma 2.4 (`lem:measuresonmodules`), `eqn:chisumomegai`, and Lemma 2.3 (`lem:centralinequality`) (`Main_File.tex`, §2.3 lines 861–900, 960–983, 1147–1171)

- **Compiled statement**:
  - Lemma 2.4 (`lem:measuresonmodules` / `eqn:uniformestimate`, lines 978–981) asserts
    $\|\nu_\chi\|_1 \le \sqrt{|\mathrm{im}(\chi)|}$ for an arbitrary signed measure $\nu$ on a
    finite $R$-module $M$ (omitting the probability-measure hypothesis stated in `lem:secondinequality`
    at line 2596).
  - `eqn:chisumomegai` (lines 1147–1171) and Lemma 2.3 (`lem:centralinequality` / `eqn:centralinequality`,
    lines 861–900) invoke `eqn:uniformestimate` for an arbitrary signed measure $\nu$ on $R^n$ and
    therefore leave the second error term $O((1+\varepsilon)^n \mathrm{maxBound}^n)$ unscaled by
    $\|\nu\|_1$.
- **Discrepancy**: For an arbitrary signed measure $\nu$, the left-hand side of each inequality is
  positively homogeneous of degree $1$ in $\nu$, whereas the unscaled second term (or right-hand
  side of `eqn:uniformestimate`) is degree $0$. Scaling $\nu$ by a large constant — or choosing an
  appropriate zero-total-mass signed measure $\nu$ whose $\ell^1$ norm grows exponentially faster
  than its $\ell^2$ norm — violates the unscaled inequalities.
- **Counterexamples**:
  - `Papers.arxiv_2601_10821.counterexample_measuresonmodules_unscaled`
    (`Papers/arxiv_2601_10821/DualizingFourier.lean`): on $R = \omega = M = \mathbb{Z}/2\mathbb{Z}$
    and $q = [\mathrm{id}]$, the zero-total-mass signed measure $\nu(0) = 2, \nu(1) = -2$ has
    $\|\nu_q\|_1 = 4 > \sqrt{2} = \sqrt{|\mathrm{im}(q)|}$.
  - `Papers.arxiv_2601_10821.counterexample_centralinequality_unscaled`
    (`Papers/arxiv_2601_10821/ColumnSwapping.lean`): on $R = \mathbb{Z}/2\mathbb{Z}$ with
    $\mu = \mathrm{Bernoulli}(1/4)$, $u = 0$, and $\varepsilon = 1/20$, the zero-total-mass signed
    measure $\nu(x) = (-1)^{x_0}$ on $(\mathbb{Z}/2\mathbb{Z})^n$ has left-hand side at least
    $(3/2)^n$ while the unscaled right-hand side is at most $(C_1 + C_2)(\frac{21}{20}\sqrt{2})^n$,
    which fails for large $n$ since $\frac{21}{20}\sqrt{2} < \frac{3}{2}$.
- **Sharp repair**: Include the homogeneous factor $\|\nu\|_1$ in
  `signedL1Norm_fourierOrbitProj_le` (`DualizingFourier.lean`),
  `sum_surj_orbit_l1_mul_probOrbitKer_le_of_minNonzeroEntryProb`, and
  `centralInequality_signed_of_minNonzeroEntryProb` (`ColumnSwapping.lean`). When applied to
  $\nu = \nu_1 - \nu_0$ (which has $\|\nu\|_1 \le 2$), the unscaled bound in Lemma 2.3
  (`lem:centralinequality`) holds verbatim (`centralInequality_sub_uniform_of_minNonzeroEntryProb`),
  so Theorem 2.2 (`thm:quantheorem`) and all downstream universality results are unaffected.

---

### 3. Inverted submodule hypothesis in Lemma 3.16 (`eqn:combinatorialboundtwo`) (`Main_File.tex`, §3.5.2 lines 2413–2423)

- **Compiled statement**: The lemma states: *"When $\pi$ is an $R$-module, we have the stronger
  bound $\#\mathcal{S}_\pi \lesssim (1+\varepsilon)^n (|\pi|/\mathrm{char}(R/\mathfrak{m}))^n$."*
- **Discrepancy**: As the lemma's own proof correctly writes on lines 2448–2450, the factor
  $1/\mathrm{char}(R/\mathfrak{m})$ comes from Lemma 3.10 (`lem:notamodule`) and holds precisely
  when $\pi$ is **not** an $R$-module; when $\pi$ is an $R$-module, the set size can reach $|\pi|^n$.
- **Counterexample**:
  `Papers.arxiv_2601_10821.counterexample_combinatorialboundtwo_submodule`
  (`Papers/arxiv_2601_10821/C3Bounds.lean`). On $R = M = \mathbb{Z}/2\mathbb{Z}$ with
  $\mu = \mathrm{Unif}(\mathbb{Z}/2\mathbb{Z})$ and $\pi = M$ (an $R$-submodule), the
  combinatorial set has cardinality $2^n$, strictly exceeding $C (1+\varepsilon)^n (2/2)^n = C(1+\varepsilon)^n$
  for every $0 < \varepsilon < 1$, $C > 0$, $T \in \mathbb{N}$, and sufficiently large $n$.
- **Sharp repair**: `card_combinatorialSet_le_of_not_submodule` (`C3Bounds.lean`) proves the stronger
  bound with the factor $1/\mathrm{char}(R/\mathfrak{m})$ under the hypothesis that $\pi$ is not an
  $R$-submodule (matching lines 2448–2450 and the application in `sum_tupleClassC3_pmfLinfNorm_pow_le`).

---

### 4. Equivalence relation on $\mathrm{Hom}_R(M, \omega)$ (`propertiesofomegai.tex`, lines 34–38 and `lem:chieqclass` lines 53–57)

- **Compiled statement**: `propertiesofomegai.tex` (lines 34–38) defines $\chi \sim \chi'$ on
  $\mathrm{Hom}_R(M, \omega)$ by $\mathrm{im}(\chi) \cong \mathrm{im}(\chi')$, and
  `lem:chieqclass` (lines 53–57) states that $\chi \sim \chi'$ implies $\chi' = r \chi$ for some
  $r \in R^\times$.
- **Discrepancy**: Two homomorphisms $M \to \omega$ with the same (or isomorphic) image need not
  have the same kernel, and therefore need not differ by a unit scalar in $R^\times$.
- **Counterexample**:
  `Papers.arxiv_2601_10821.counterexample_iso_range_not_unit_smul`
  (`Papers/arxiv_2601_10821/DualizingModule.lean`). For $R = \omega = \mathbb{Z}/2\mathbb{Z}$ and
  $M = (\mathbb{Z}/2\mathbb{Z})^2$, the two coordinate projections $\chi_0, \chi_1 : M \to \omega$
  both have image $\omega$, yet $\chi_1 \neq r \chi_0$ for all $r \in (\mathbb{Z}/2\mathbb{Z})^\times$.
- **Sharp repair**: Define $\chi \sim \chi'$ by $\ker(\chi) = \ker(\chi')$, which is proved
  equivalent to $\exists r \in R^\times,\, \chi' = r \chi$ in
  `ker_eq_ker_iff_exists_unit_smul` (`DualizingModule.lean`), yielding the exact
  orthogonal orbit decomposition `cor:chidecomposition` (`DualizingFourier.lean`).

---

### Structural Note: §3.4 Intermediate Helpers (`Equidistribution.lean`)

The intermediate §3.4 helper statements used in the proof of Theorem 3.7 (`thm:ctwo`) — namely
Lemma 3.8, the unnumbered Corollary (`eqn:corollaryequation`), and Lemma 3.9 — are proved
privately/inline inside `Papers/arxiv_2601_10821/Equidistribution.lean`
(`exists_proper_addSubgroup_closure_tupleClassC2` and `sum_tupleClassC2_pmfLinfNorm_pow_le`)
rather than exported as standalone public declarations.
