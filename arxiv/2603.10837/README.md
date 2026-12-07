# Formalization of *Adjoints of Morphisms of Neural Codes* (`arXiv:2603.10837v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Adjoints of Morphisms of Neural Codes*
- **Author(s)**: Juliann Geraci, Alexander B. Kunin, Alexandra Seceleanu
- **Copyright**: Copyright © 2026 Juliann Geraci, Alexander B. Kunin, Alexandra Seceleanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10837 (`arXiv:2603.10837v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, examples, remarks, Appendix A–B results, and the resolution of Conjecture 7.3 in
`arXiv:2603.10837v1` (`BMFandNeuralRings.tex`), using canonical
`Mathlib` and `PaperLib` carriers (`BoolSemifield`, `MvPolynomial.vanishingIdeal`,
`MvPolynomial.zeroLocus`, `GaloisConnection`, `CovBy`, `Matrix.mul`). Every declaration resides
inside `namespace Papers.arxiv_2603_10837`.

Open research questions in Sections 7.1–7.2 (Questions 7.1 and 7.2, plus the discussion of
extremal canonical-form sizes and the graph-search BMF heuristic in Section 6) are not asserted
theorems and are not formalized as propositions; the covering bound `λ(C^(i)) ≤ 2 * λ(C) - 2`
mentioned in Section 7.2 is proved in `minNeuronNum_coveredCode_le_of_isReduced` and
`minNeuronNum_coveredCode_reducedCode_le`, the non-monotonicity of `λ` on `PCode` illustrated in
Appendix B (`PCode_3down.pdf` and `PCode_3down_BMF.pdf`) is proved in
`not_monotone_pcodeMinNeuronNum`, and **Conjecture 7.3** (`RedundancyRankConjecture`) is
explicitly **disproved** (`not_redundancyRankConjecture`) by two explicit counterexamples
(`redundancyConjCounterexample` with `ℓ = 1` and `redundancyConjCounterexampleZero` with `ℓ = 0`).

Several source remarks, lemmas, and theorems that require an explicit boundary condition, order
dualization, or orientation choice are formalized with verified counterexamples alongside sharp
repaired statements and all downstream results; these are detailed under
[Formalization Notes](#formalization-notes).

## Formalization Notes

All references below refer to the compiled LaTeX source
`BMFandNeuralRings.tex` of `arXiv:2603.10837v1` (March 10, 2026).

1. **Remark 2.2 (`rmk:pcode`, `BMFandNeuralRings.tex:273`)**:
   The remark states that `T ∪ {∅} ≤ C` for every trunk `T` of `C`, constructing the surjection
   that fixes `T` and maps `C \ T` to `∅`. When `T = C` and `∅ ∉ C`, the complement `C \ T` is
   empty, so `∅` has no preimage and there is no surjective morphism `C → T ∪ {∅}`.
   - *Counterexample*: For `C = {{0}} : NeuralCode 1` and trunk `T = C`,
     `Papers.arxiv_2603_10837.not_codeLE_insert_empty_self` proves
     `¬ CodeLE (insert ∅ {{0}}) {{0}}` because `|insert ∅ C| = 2 > 1 = |C|`.
   - *Repaired statement*: `Papers.arxiv_2603_10837.trunk_insert_empty_codeLE` and
     `Papers.arxiv_2603_10837.codeLE_insert_empty_iff` prove `CodeLE (insert ∅ T) C ↔ T ≠ C ∨ ∅ ∈ C`
     (witnessed by `Papers.arxiv_2603_10837.trunk_insert_empty_codeLE_witness`).

2. **Section 4.2 (`sec:pullback`, `BMFandNeuralRings.tex:448–454`)**:
   The text characterizes pullbacks `f^* : R_D → R_C` of code morphisms as monomial maps
   (`x_j ↦ x^{τ_j}`), following Jeffs's convention in which `0` is included alongside monomials
   `x^τ`. Under the strict monic-monomial definition `x_j ↦ x^{τ_j}`, if a target neuron `j` has
   empty preimage `f⁻¹(Tk_D(j)) = ∅` and `Finset.univ ∈ C`, then `f^*(x_j) = 0` cannot be written
   as `x^τ` in `R_C` (since every `x^τ` evaluates to `1` at `Finset.univ`).
   - *Boundary witness*: `Papers.arxiv_2603_10837.pullbackAlgHom_trivialNeuron_not_isMonomialMap`
     exhibits `C = {∅, Finset.univ}`, `D = {∅}` in `NeuralCode 1` where
     `IsZeroOrMonomialMap (pullbackAlgHom f)` holds while `¬ IsMonomialMap (pullbackAlgHom f)`.
   - *Formalized equivalences*: `Papers.arxiv_2603_10837.codeMorphismEquivZeroOrMonomialMap`
     establishes Jeffs's unrestricted bijection for all morphisms `C → D`, while
     `Papers.arxiv_2603_10837.codeMorphismEquivMonomialMap` and
     `Papers.arxiv_2603_10837.isMonomialMap_pullbackAlgHom_iff` characterize strict monic
     monomial maps via `∀ j, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C`.

3. **Lemma 4.8 (`lem:images`, `BMFandNeuralRings.tex:534–545`)**:
   The lemma states `im(F_H) = unionCompletion(rows H)` and
   `im(G_H) = intersectionCompletion(rows ¬Hᵀ)`. Under the paper's closure under nonempty
   pairwise unions/intersections, when `H` has no all-`0` row, `∅ = F_H(∅)` lies in `im(F_H)`
   while `unionCompletion(rows H)` omits `∅`; dually, when `H` has no all-`0` column,
   `[r] = G_H([n])` lies in `im(G_H)` while `intersectionCompletion(rows ¬Hᵀ)` omits `[r]`.
   - *Counterexample*: For `exampleMatH` from Example 4.4,
     `Papers.arxiv_2603_10837.empty_notMem_unionCompletion_exampleMatH`,
     `Papers.arxiv_2603_10837.empty_mem_image_galoisLower_exampleMatH`,
     `Papers.arxiv_2603_10837.univ_notMem_intersectionCompletion_exampleMatH`, and
     `Papers.arxiv_2603_10837.univ_mem_image_galoisUpper_exampleMatH` verify both strict
     omissions.
   - *Repaired statement*: `Papers.arxiv_2603_10837.image_galoisLower`
     (`insert ∅ (unionCompletion ...)`) and `Papers.arxiv_2603_10837.image_galoisUpper`
     (`insert Finset.univ (intersectionCompletion ...)`), plus the exact equalities
     `Papers.arxiv_2603_10837.image_galoisLower_eq_unionCompletion` (when `H` has a `0` row) and
     `Papers.arxiv_2603_10837.image_galoisUpper_eq_intersectionCompletion` (when `H` has a `0`
     column).

4. **Remark 5.7 (`rmk:hatlift`, `BMFandNeuralRings.tex:666–668`)**:
   The remark identifies the canonical lift `canonicalLift f` (defined via `√(f⁻¹(Tk_D(j)))`) with
   the unique extension `f̂ : Ĉ → D̂` of Jeffs–Trang Lemma 13. Because `√∅ = [n]` in `2^[n]`, when
   `Finset.univ ∈ C` and some target neuron `j` has `f⁻¹(Tk_D(j)) = ∅`, `canonicalLift f` sets
   coordinate `j` to `1` on `[n]` and therefore neither lifts `f` nor maps into `D̂`.
   - *Witness*: `Papers.arxiv_2603_10837.not_isLift_canonicalLift_of_univ_mem` verifies both
     failures on `C = {Finset.univ}`, `D = {∅}` in `NeuralCode 1`.
   - *Repaired & unconditional statements*: `Papers.arxiv_2603_10837.canonicalLift_isLift_of_guard`
     and `Papers.arxiv_2603_10837.canonicalLift_maps_intersectionCompletion` hold under
     `∀ j, (f.preimage (simpleTrunk D j)).Nonempty ∨ Finset.univ ∉ C`, while
     `Papers.arxiv_2603_10837.completionLift`, `Papers.arxiv_2603_10837.completionLift_restrict`,
     and `Papers.arxiv_2603_10837.existsUnique_codeMorphism_intersectionCompletion_ext` prove
     Jeffs–Trang Lemma 13 unconditionally by assigning `∅` to empty simple-trunk preimages.

5. **Theorem 5.12 (`lem:bmfredundancy`, `BMFandNeuralRings.tex:732–770`)**:
   The theorem asserts that if `f : C → D` is a BMF and `C` is reduced, then there is a BMF
   `C → ρ(D)`. When a redundant neuron `k` in `D` is non-simply redundant to `σ` (`|σ| ≥ 2`),
   `√(T_k)` need not equal `⋃_{j ∈ σ} √(T_j)`, and removing `k` can destroy the BMF property
   even though `C` is reduced and `C → deleteNeuron D k` remains a bijective morphism.
   - *Counterexample*: `bmfRedundancyErratumCodeC` (a reduced 4-neuron code) and
     `bmfRedundancyErratumCodeD` (a 4-neuron code with neuron `3` redundant to `{0, 1}`), where
     `Papers.arxiv_2603_10837.isFactor_bmfRedundancyErratumCodeD_codeC` proves `codeD` is a
     factor of `codeC` while `Papers.arxiv_2603_10837.not_isFactor_deleteNeuron_bmfRedundancyErratumCodeD`
     and `Papers.arxiv_2603_10837.not_isFactor_reducedCode_bmfRedundancyErratumCodeD` prove
     neither `deleteNeuron codeD 3` nor `ρ(codeD)` is a factor of `codeC`.
   - *Repaired statements*: `Papers.arxiv_2603_10837.isBMF_comp_deleteNeuron_of_root_eq` gives
     the sufficient root-union hypothesis `canonicalRep f k = σ.biUnion (canonicalRep f)`,
     `Papers.arxiv_2603_10837.isBMF_comp_deleteNeuron_of_trivial` covers trivial target neurons,
     and `Papers.arxiv_2603_10837.isBMF_comp_deleteNeuron_of_simplyRedundant` proves preservation
     whenever `C` is reduced and `k` is simply redundant (`|σ| ≤ 1`, witnessed by
     `isBMF_comp_deleteNeuron_of_simplyRedundant_witness`), which is the sharp redundancy-size
     threshold (`|σ| = 2` fails).

6. **Remark 5.15 (`BMFandNeuralRings.tex:797–801`)**:
   Citing Theorem 5.12, the remark states that if `C` is reduced and `C^(i)` is a factor of `C`,
   then `ρ(C^(i))` is also a factor of `C`. Deleting the two guaranteed trivial neurons `i` and
   `n + i` of `C^(i)` always preserves being a factor (`Papers.arxiv_2603_10837.isFactor_deleteTrivial_coveredCode`),
   but reducing `C^(i)` all the way to `ρ(C^(i))` can fail when `C^(i)` contains a non-simply
   redundant neuron.
   - *Counterexample*: On `coveringRedundancyErratumCode = {∅, {0}, {1}, {2, 3}, {0, 1, 2}}`,
     `Papers.arxiv_2603_10837.isReduced_coveringRedundancyErratumCode` and
     `Papers.arxiv_2603_10837.isBMF_coveringMap_coveringRedundancyErratumCode_two` verify `C` is
     reduced and `coveringMap C 2` is a BMF, while
     `Papers.arxiv_2603_10837.not_isFactor_reducedCode_coveredCode_erratum` proves
     `¬ IsFactor (reducedCode (coveredCode coveringRedundancyErratumCode 2)) coveringRedundancyErratumCode`.

7. **Lemma 5.18(2)–(3) (`lem:squeezeandcollision`, `BMFandNeuralRings.tex:835–836`)**:
   Parts (2) and (3) state that if `σ ≠ τ` collide under `f_i`, then `i ∉ σ` and `τ = σ ∪ {i}`
   (respectively `σ = √[C]{i} \ {i}` and `τ = √[C]{i}`), leaving implicit the unordered swap
   between `(σ, τ)` and `(τ, σ)` (noted in the proof only as "without loss of generality").
   - *Counterexample*: On `collisionErratumCode = {∅, {0}}`,
     `Papers.arxiv_2603_10837.not_unoriented_weak_collision` verifies that `({0}, ∅)` collides
     under `coveringMap collisionErratumCode 0` while `0 ∈ {0}` and `∅ ≠ √[C]{0}`.
   - *Repaired statements*: Symmetric unordered-pair formulations
     `Papers.arxiv_2603_10837.covering_weak_collision_symm` and
     `Papers.arxiv_2603_10837.covering_strong_collision_symm`.

8. **Section 5.5, Lemma 5.27 (`BMFandNeuralRings.tex:966–973`)**:
   The lemma states that `G : S ↦ √S` and `F : σ ↦ Tk_C(σ)` form a Galois connection between
   `2^C` and `2^[n]`, checking `Tk_C(σ) ⊆ S ↔ σ ⊆ √S`. Because both `Tk_C` and `codeRoot` are
   antitone, `(F, G)` is instead a Galois connection between `2^[n]` and the order dual `(2^C)ᵒᵈ`,
   satisfying `S ⊆ Tk_C(σ) ↔ σ ⊆ √S`.
   - *Counterexample*: On `galoisErratumCode = {{0}, {0, 1}}`,
     `Papers.arxiv_2603_10837.not_galoisConnection_trunk_subset` refutes both implications of
     `Tk_C(σ) ⊆ S ↔ σ ⊆ √S` and the un-dualized `GaloisConnection`.
   - *Repaired statements*: `Papers.arxiv_2603_10837.subset_trunk_iff_subset_codeRoot` and
     `Papers.arxiv_2603_10837.galoisConnection_trunk_codeRoot` on `(Finset C)ᵒᵈ`.

9. **Theorem 6.5 (`thm:intcompletefullrank`, `BMFandNeuralRings.tex:1046–1052`)**:
   The theorem states `brank(C) = min(m, n)` for every intersection-complete code `C` with `m`
   codewords on `n` neurons, without assuming `C` is reduced. When `C` is unreduced, a BMF
   `C → C'` can reduce to `r < n` neurons with zero defect, giving `brank(C) = reduceDim C < min(m, n)`.
   - *Counterexample*: `intCompleteErratumCode = {∅, {0, 1}, {2}, {0, 1, 2}}` (`m = 4`, `n = 3`)
     satisfies `Papers.arxiv_2603_10837.isIntersectionComplete_intCompleteErratumCode`,
     `Papers.arxiv_2603_10837.not_isReduced_intCompleteErratumCode`, and
     `Papers.arxiv_2603_10837.intCompleteErratumCode_rank_lt_min` (`codeBoolRank = 2 < min 4 3 = 3`).
   - *Repaired statements*: `Papers.arxiv_2603_10837.codeBoolRank_eq_of_isReduced_of_isIntersectionComplete`
     proves `codeBoolRank C = n = min C.card n` whenever `C` is reduced and intersection-complete
     (witnessed by `codeBoolRank_example61CodeC_eq_min`), and
     `Papers.arxiv_2603_10837.codeBoolRank_bounds_of_isIntersectionComplete` proves
     `reduceDim C ≤ codeBoolRank C ≤ min C.card n` for every intersection-complete code.

10. **Section 7.3 all-`1`s column rank remark (`BMFandNeuralRings.tex:1112`)**:
    The text states that adding a column of all `1`s to a binary matrix does not change its
    Boolean rank. When the original matrix has an all-`0`s row (equivalently `{i} ∈ C` after
    appending the all-`1`s column `i`, so `∅ ∈ deleteNeuron C i`), appending an all-`1`s column
    can increase Boolean rank by `1`.
    - *Counterexample*: `allOnesRankErratumCode = {{2}, {0, 2}, {1, 2}}` has neuron `2` redundant
      to `∅` (`isRedundantTo_allOnesRankErratumCode`), yet
      `Papers.arxiv_2603_10837.codeBoolRank_allOnesRankErratumCode` proves `codeBoolRank = 3`
      whereas deleting neuron `2` yields `{∅, {0}, {1}}` of Boolean rank `2`.
    - *Repaired statements*: `Papers.arxiv_2603_10837.codeBoolRank_deleteNeuron_of_isRedundantTo_empty`
      proves Boolean rank invariance whenever `∀ c ∈ C, ∃ k ≠ i, k ∈ c` (which
      `empty_notMem_deleteNeuron_iff_of_isRedundantTo_empty` equates to `∅ ∉ deleteNeuron C i`,
      witnessed on `allOnesRankWitnessCode` by `codeBoolRank_allOnesRankWitnessCode`).

11. **Section 7.3 Conjecture 7.3 and upper-bound remark (`BMFandNeuralRings.tex:1115–1120`)**:
    Conjecture 7.3 (`RedundancyRankConjecture`) proposes `brank(C) = brank(ρ(C)) + ℓ`, where `ℓ`
    is the number of non-simply redundant neurons of `C`, and the preceding sentence suggests
    replacing `k` in Lemma 6.4 (`brank(C) ≤ brank(ρ(C)) + k`) by the count of simply (or
    conversely, non-simply) redundant neurons.
    - *Disproofs*: `Papers.arxiv_2603_10837.not_redundancyRankConjecture` refutes Conjecture 7.3
      via both `redundancyConjCounterexample` (`ℓ = 1`, `brank(C) = 3 < 3 + 1 = brank(ρ(C)) + ℓ`)
      and `redundancyConjCounterexampleZero` (`ℓ = 0`, `brank(C) = 3 > 2 = brank(ρ(C)) + ℓ`),
      while `Papers.arxiv_2603_10837.not_codeBoolRank_le_reduced_add_nonSimplyRedundant` shows
      that even the upper bound `brank(C) ≤ brank(ρ(C)) + ℓ` fails on `redundancyConjCounterexampleZero`
      (and `example61CodeC'` already has `0` simply redundant neurons with `brank = 3 > 2`).

## Module Layout

- [`Papers/arxiv-2603.10837.lean`](Papers/arxiv_2603_10837/): top-level export of all modules.
- [`Defs.lean`](Papers/arxiv_2603_10837/Defs.lean): combinatorial codes `NeuralCode`, `BoolSemifield` binary vectors,
  pseudomonomials, `vanishingIdeal`, `canonicalForm`, `NeuralRing`, trunks, roots, `CodeMorphism`,
  `CodeIso`, `CodesIso`, `CodeLE`, completions, canonical adjoints, BMFs, and neuron deletion.
- [`TrunkMorphisms.lean`](Papers/arxiv_2603_10837/TrunkMorphisms.lean): trunk/root calculus and Appendix A lemmas
  (`rootsofintersections`, `simpleTrunk_inter_ne_iff_neuronRoot_ssubset`), `CodeMorphism`/`CodeIso`
  algebra, the trunk-number isomorphism criterion, `PCode`, completion closure, and Remark 2.2
  with its sharp guard (`trunk_insert_empty_codeLE`, `codeLE_insert_empty_iff`,
  `not_codeLE_insert_empty_self`).
- [`NeuralRings.lean`](Papers/arxiv_2603_10837/NeuralRings.lean): pseudomonomial divisibility, evaluation ring
  equivalence `neuralRingAlgEquiv : NeuralRing C ≃ₐ[ZMod 2] (C → ZMod 2)`, `TFAE` characterizations
  of trivial and redundant neurons (Lemmas 2.4–2.5), and Example 2.1.
- [`Reduction.lean`](Papers/arxiv_2603_10837/Reduction.lean): trivial/redundant neuron deletion isomorphisms, canonical
  reduction `reducedCode C`, uniqueness up to neuron permutation (`reducedCode_unique_up_to_perm`),
  and rectangular and square idempotent projection matrices `reductionProjMatrix` and
  `reductionSquareProjMatrix` (Remark 2.6 and Lemma 2.7).
- [`CanonicalForms.lean`](Papers/arxiv_2603_10837/CanonicalForms.lean): Propositions 3.1–3.2 characterizing intersection-
  and union-completeness via canonical-form degrees, and a complete Lean proof of the Geller–R.G.
  separator criterion (Theorem 3.3).
- [`CompletionCanonicalForms.lean`](Papers/arxiv_2603_10837/CompletionCanonicalForms.lean): Theorems 3.4–3.5 determining
  the canonical forms of intersection and union completions of arbitrary codes.
- [`Pullbacks.lean`](Papers/arxiv_2603_10837/Pullbacks.lean): morphism representatives (`IsRepresentative`), pullbacks
  (`pullbackAlgHom`), monomial maps (`IsMonomialMap`, `RepresentsMonomialMap`), the composition
  product law (`representsMonomialMap_comp`), and Example 4.4.
- [`GaloisMatrices.lean`](Papers/arxiv_2603_10837/GaloisMatrices.lean): the Boolean matrix Galois connection
  (`galoisLower H`, `galoisUpper H`) (Lemma 4.6), matrix formula (Lemma 4.7), exact images with
  `insert ∅` / `insert Finset.univ` guards (Lemma 4.8), Luce's Boolean matrix residual
  (`boolMatrixResidual`, Remark 4.9), Proposition 5.1, Corollary 5.2, Example 5.3, Corollary 5.4,
  and Plemmons's solvability criterion (`exists_boolMatrix_mul_eq_iff_residual`).
- [`AdjointsCovering.lean`](Papers/arxiv_2603_10837/AdjointsCovering.lean): lift–representative bijection (Lemma 5.5),
  canonical lifts and unconditional completion extensions (`completionLift`, Definition 5.6, Remark
  5.7 / Jeffs–Trang Lemma 13), canonical adjoints (Definition 5.8, Lemma 5.9), source reduction
  for BMFs (Lemma 5.10), image redundancy (Lemma 5.11), and target reduction for BMFs under
  trivial, simply redundant, and root-compatible deletions together with the 4-neuron non-simple
  counterexample (Theorem 5.12).
- [`MonomialEquivalence.lean`](Papers/arxiv_2603_10837/MonomialEquivalence.lean): morphism–monomial and
  morphism–zero-or-monomial bijections between `CodeMorphism C D` and algebra homomorphisms
  `NeuralRing D →ₐ[ZMod 2] NeuralRing C` (Section 4.2).
- [`CoveringMaps.lean`](Papers/arxiv_2603_10837/CoveringMaps.lean): covering relations in `PCode` (`Covers`), covering maps
  `coveringMap C i : C → coveredCode C i` (Definition 5.13, Remark 5.15), Jeffs's covering-map
  theorem (Proposition 5.14), `neuronRoot_notMem_range_canonicalAdjoint_comp` (Lemma 5.16),
  `isFreeNeuron_of_isBMF_coveringMap` (Corollary 5.17), squeeze and symmetric collision lemmas
  (Lemma 5.18), BMF characterization via free neurons (Theorem 5.19), and the Remark 5.15
  counterexample `coveringRedundancyErratumCode`.
- [`Defect.lean`](Papers/arxiv_2603_10837/Defect.lean): trunk injection (Lemma 5.20), code defect `defect C` (Definition
  5.21), zero-defect intersection completeness (Proposition 5.22), isomorphism invariance (Lemma
  5.23), covering-map bigrading (Theorem 5.24, including `int_defect_coveredCode_bounds`),
  monotonicity on `PCode` (Corollary 5.25), strict defect drop for non-isomorphism BMFs (Corollary
  5.26), and the order-dual trunk–root Galois connection on `(Finset C)ᵒᵈ` (Lemma 5.27).
- [`BooleanRank.lean`](Papers/arxiv_2603_10837/BooleanRank.lean): Boolean matrix rank `boolRank`, code Boolean rank
  `codeBoolRank`, BMF-factorization equivalence (`isBMF_of_isHMaximal_factorization`,
  `isFactor_of_boolRankFactorization`), Example 6.1, Lemma 6.2, Redundancy Lemma (Lemma 6.3),
  redundancy rank bound (Lemma 6.4), monomial rank `monomialRank`, and Theorem 6.6.
- [`IntersectionRank.lean`](Papers/arxiv_2603_10837/IntersectionRank.lean): Theorem 6.5
  (`codeBoolRank_eq_of_isReduced_of_isIntersectionComplete` and
  `codeBoolRank_bounds_of_isIntersectionComplete`), minimum neuron number `minNeuronNum`,
  covering-map bound `λ(ρ(C)^(i)) ≤ 2 * λ(C) - 2`, and the Appendix B witness `pcode3UpCode` /
  `pcode3DownCode` refuting monotonicity of `λ` on `PCode`.
- [`RedundancyRank.lean`](Papers/arxiv_2603_10837/RedundancyRank.lean): Boolean rank invariance under trivial, repeated,
  and guarded all-`1`s columns (`codeBoolRank_deleteNeuron_of_isRedundantTo_empty`, plus the
  counterexample `allOnesRankErratumCode`), the `2^λ(C) - 1` bound
  (`card_nonSimplyRedundantNeurons_le`), and explicit disproofs of Conjecture 7.3
  (`not_redundancyRankConjecture`) and its upper bound
  (`not_codeBoolRank_le_reduced_add_nonSimplyRedundant`).

## Key Formalized Results

| Source reference | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Ex. 2.1 (`ex:standard1`) | `vanishingIdeal_exampleCode1`, `canonicalForm_exampleCode1` | `NeuralRings` |
| Rmk. 2.2 (`rmk:pcode`, guarded) | `trunk_insert_empty_codeLE`, `codeLE_insert_empty_iff`, `not_codeLE_insert_empty_self` | `TrunkMorphisms` |
| Lems. 2.4–2.5 (`lem:characterizeredundant`) | `isTrivialNeuron_tfae`, `isRedundantTo_tfae` | `NeuralRings` |
| Rmk. 2.6, Lem. 2.7 (`lem:rhoisprojection`) | `reducedCode_unique_up_to_perm`, `representsCode_mul_reductionSquareProjMatrix`, `reductionSquareProjMatrix_mul_self` | `Reduction` |
| Props. 3.1–3.2 (`lem:intgens`, `lem:uniongens`) | `isIntersectionComplete_iff_canonicalForm_neg_card_le_one`, `isUnionComplete_iff_canonicalForm_pos_card_le_one` | `CanonicalForms` |
| Thm. 3.3 (`thm:whencanonical`) | `whencanonical`, `isCanonicalFormSet_iff_separator`, `whencanonical_exampleCode1CFSet` | `CanonicalForms` |
| Thms. 3.4–3.5 (`thm:intersectioncompletionviaCF`) | `canonicalForm_intersectionCompletion`, `canonicalForm_unionCompletion` | `CompletionCanonicalForms` |
| Sec. 4.2 pullback bijection, Ex. 4.4 | `codeMorphismEquivMonomialMap`, `codeMorphismEquivZeroOrMonomialMap`, `representsMonomialMap_comp`, `representsMonomialMap_exampleMatH` | `Pullbacks`, `MonomialEquivalence` |
| Lems. 4.6–4.8, Rmk. 4.9 | `galoisConnection_galoisLower_galoisUpper`, `galoisUpperVec_eq_compl_vecMul_transpose`, `image_galoisLower`, `image_galoisUpper`, `mul_le_iff_le_boolMatrixResidual` | `GaloisMatrices` |
| Prop. 5.1, Cor. 5.2, Ex. 5.3, Cor. 5.4 | `galoisLower_galoisUpper_galoisLower`, `factorization_of_image_galoisLower`, `exists_morphism_of_isHMaximal`, `exists_boolMatrix_mul_eq_iff_residual` | `GaloisMatrices` |
| Lem. 5.5, Rmk. 5.7, Lem. 5.9, Lems. 5.10–5.11, Thm. 5.12 (guarded) | `representative_equiv_lift`, `existsUnique_codeMorphism_intersectionCompletion_ext`, `galoisConnection_canonicalAdjoint_canonicalLift`, `isFactor_reducedCode_of_isFactor`, `redundancy_in_image`, `isBMF_comp_deleteNeuron_of_simplyRedundant`, `not_isFactor_reducedCode_bmfRedundancyErratumCodeD` | `AdjointsCovering` |
| Prop. 5.14, Rmk. 5.15, Lems. 5.16, 5.18, Thm. 5.19 | `covers_coveredCode`, `isFactor_deleteTrivial_coveredCode`, `not_isFactor_reducedCode_coveredCode_erratum`, `neuronRoot_notMem_range_canonicalAdjoint_comp`, `covering_squeeze`, `covering_strong_collision_symm`, `isBMF_coveringMap_iff_isFreeNeuron` | `CoveringMaps` |
| Lem. 5.20, Prop. 5.22, Thm. 5.24, Cors. 5.25–5.26, Lem. 5.27 | `card_le_trunkNum`, `defect_eq_zero_iff_isIntersectionComplete`, `bigrading_coveredCode`, `int_defect_coveredCode_bounds`, `defect_le_of_surjective`, `isIso_or_defect_lt_of_isBMF`, `galoisConnection_trunk_codeRoot` | `Defect` |
| Ex. 6.1, Lems. 6.2–6.4, Thms. 6.5–6.6 | `codeBoolRank_example61CodeC'`, `codeBoolRank_reducedCode_le`, `isRedundantNeuron_iff_simpleTrunk_eq_trunk_neuronRoot_erase`, `codeBoolRank_le_reduced_add_redundant`, `codeBoolRank_eq_of_isReduced_of_isIntersectionComplete`, `monomialRank_le_codeBoolRank` | `BooleanRank`, `IntersectionRank` |
| Sec. 7.2 & App. B (`fig:pcode3`, `fig:pcode3BMF`) | `minNeuronNum_coveredCode_reducedCode_le`, `not_monotone_pcodeMinNeuronNum` | `IntersectionRank` |
| Sec. 7.3 & Conj. 7.3 disproof | `codeBoolRank_deleteNeuron_of_isRedundantTo_empty`, `card_nonSimplyRedundantNeurons_le`, `not_redundancyRankConjecture`, `not_codeBoolRank_le_reduced_add_nonSimplyRedundant` | `RedundancyRank` |
| App. A (`lem:rootsofintersections`, `lem:trunkrootcontainment`, `lem:misctrunks`) | `rootsofintersections`, `simpleTrunk_inter_ne_iff_neuronRoot_ssubset`, `subset_relRoot`, `trunk_codeRoot_eq_of_nonempty`, `eq_relRoot_of_mem` | `TrunkMorphisms` |
