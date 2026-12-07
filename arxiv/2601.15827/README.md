# Reversibility and Symmetry of Affine Toral Automorphisms (`arXiv:2601.15827v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Reversibility and symmetry of affine toral automorphisms*
(`arXiv:2601.15827v2`). Every theorem, lemma, proposition, corollary, example, and remark across
Sections 2–6 of the manuscript is formalized with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with compiling counterexamples and sharp repaired
theorems for the source-statement divergences noted under `## Formalization Notes` (and no
downstream claims omitted).

## Source & Attribution

- **Title**: *Reversibility and symmetry of affine toral automorphisms*
- **Author(s)**: Kuntal Banerjee, Anubrato Bhattacharyya, Krishnendu Gongopadhyay, Subhamoy Mondal
- **Copyright**: Copyright © 2026 Kuntal Banerjee, Anubrato Bhattacharyya, Krishnendu Gongopadhyay, Subhamoy Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15827 (`arXiv:2601.15827v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

- **Source file**: `main.tex` (`arXiv:2601.15827v2`; submitted
  `2026-06-23`, updated `2026-06-24`).
- **Coverage**: Every sound mathematical definition, lemma, proposition, theorem, corollary,
  example, and remark across Sections 2–6 of `arXiv:2601.15827v2` is formalized under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, including:
  - Pick's theorem for nonempty simple lattice polygons (`PickTheorem.lean` via
    `PaperLib.Geometry.Polygon.SimplePick`),
  - Covering, differential, and homological degree `|det M|` for toral endomorphisms and Arnold's
    cat map (`ToralCovering.lean`, `ToralDifferentialDegree.lean`, `ToralHomologyOrientation.lean`,
    `ToralHomologyDegree.lean`),
  - `GL(2, ℝ) ⋊ ℝ²` lift-similarity (`LiftSimilarity.lean`), including the full proof of Theorem 5.2(2)
    (`orbit_counting_part2`) and the sharp repair of Theorem 5.2(1),
  - Equivalence of `Im(A - I)` and `Im(A + I)` in the Section 6.1 Remark under `IsPaperHyperbolic`
    (`|c(A)| > 4`, `ConjugacyAndAffineReversibility.lean`) and `IsDetOneHyperbolic`.
- **Raster figures**: The three illustrative raster figures referenced in `main.tex` (`pick_th.png`,
  `torus_new.png`, `representative_in_parallelogram.png`) are present in
  `arXiv:2601.15827`; all mathematical results associated with them (Pick's theorem for
  simple lattice polygons, covering/homological degree of Arnold's cat map, and the Pick fixed-point
  criterion) are formalized in full.

## Formalization Notes

All line numbers and theorem/equation numbers below refer to `main.tex`
(`arXiv:2601.15827v2`, submitted `2026-06-23`, updated `2026-06-24`). No downstream claims are
omitted; where a compiled statement requires sharper side conditions or quantifier adjustments, both
compiling counterexamples and the sharp repaired theorems are included.

1. **Classification ratio sign in Definition 2.2 (`main.tex:240-245`, `arXiv:2601.15827v2`)**:
   Definition 2.2 defines `c(A) = tr^2(A) / det A` and classifies `A ∈ GL(2, ℤ)` as elliptic when
   `|c(A)| < 4` and parabolic when `|c(A)| = 4` (`IsPaperElliptic`, `IsPaperParabolic`,
   `IsPaperHyperbolic` in [`Preliminaries.lean`](Papers/arxiv_2601_15827/Preliminaries.lean)). Taking the absolute value
   `|c(A)|` classifies determinant-`-1` matrices such as `[[1, 1], [1, 0]]` (`det = -1`, `tr = 1`,
   `|c(A)| = 1 < 4`) as elliptic and `[[1, 1], [2, 1]]` (`det = -1`, `tr = 2`, `|c(A)| = 4`) as
   parabolic, even though neither is reversible or strongly reversible in `GL(2, ℤ)` or `Aff(𝕋²)`
   (`Papers.arxiv_2601_15827.paperElliptic_det_neg_one_witness`,
   `Papers.arxiv_2601_15827.not_gl2Z_strong_paperElliptic_literal`,
   `Papers.arxiv_2601_15827.paperParabolic_det_neg_one_witness`,
   `Papers.arxiv_2601_15827.not_gl2Z_strong_paperParabolic_literal` in
   [`LinearCounterexamples.lean`](Papers/arxiv_2601_15827/LinearCounterexamples.lean)). Using the standard sign-sensitive
   discriminant classification (`IsElliptic`: `0 ≤ tr^2 < 4 det`, `IsParabolic`: `tr^2 = 4 det`,
   `IsHyperbolic`: `4 det < tr^2`) restores Theorem 3.5(1) and Theorem 6.5(1) in full.
2. **Projective hyperbolic reversibility (`main.tex:298-329`, Lemma 3.4,
   `arXiv:2601.15827v2`)**: The proof shows that a reversible hyperbolic element of `PGL(2, ℤ)` is
   conjugate to a matrix with `a = d` or `b = ±c` (whose fixed points on `ℝ ∪ {∞}` form a
   reciprocal or symmetric pair), whereas an unconjugated representative such as
   `A = [[4, -5], [1, -1]]` (`det = 1`, `tr = 3`, `|c(A)| = 9 > 4`, conjugate to `[[2, 1], [1, 1]]`
   via `[[1, 2], [0, 1]]`) is reversible in `PGL(2, ℤ)` yet has fixed points satisfying
   `z^2 - 5z + 5 = 0` (`Papers.arxiv_2601_15827.pgl_rev_non_reciprocal_witness`,
   `Papers.arxiv_2601_15827.not_pgl2Z_isRealElem_iff_literal`,
   `Papers.arxiv_2601_15827.not_pgl2Z_isRealElem_iff_paperHyperbolic_literal`). Quantifying over
   `PGL2Z`-conjugates yields the repaired equivalence
   `Papers.arxiv_2601_15827.pgl2Z_isRealElem_iff_of_isHyperbolic` in
   [`LinearReversibility.lean`](Papers/arxiv_2601_15827/LinearReversibility.lean).
3. **Determinant-`-1` hyperbolic matrices (`main.tex:333-344`, Theorem 3.5(2);
   `main.tex:1043-1075`, Theorem 6.5(2); `main.tex:1149-1155`, Section 6.1 Remark,
   `arXiv:2601.15827v2`)**:
   - The matrix `A = [[2, 1], [5, 2]]` (`det = -1`, `tr = 4`, `|c(A)| = 16 > 4`, `a = d = 2`) is
     hyperbolic under both `IsHyperbolic` and `IsPaperHyperbolic`, reversible in `PGL(2, ℤ)` with
     symmetric fixed points `±1/√5`, and satisfies `(A R + I)0 ∈ Im(A - I)` at `R = I_2`, yet
     `A^2 = [[9, 4], [20, 9]] ≠ I_2` so `A` is neither reversible nor strongly reversible in
     `GL(2, ℤ)` or `Aff(𝕋²)` (`Papers.arxiv_2601_15827.det_neg_one_hyp_witness`,
     `Papers.arxiv_2601_15827.not_gl2Z_strong_hyp_literal`,
     `Papers.arxiv_2601_15827.not_gl2Z_strong_paperHyp_literal`), whereas Theorem 3.5(2) and
     Theorem 6.5(2) do not require `det(A) = 1`.
   - We formalize both the determinant-`1` hyperbolic theorems
     (`gl2Z_isStronglyRealElem_of_isDetOneHyperbolic`, `pgl2Z_isRealElem_iff_gl2Z_of_isDetOneHyperbolic`,
     `affTorus_isRealElem_iff_of_isDetOneHyperbolic`,
     `affTorus_isStronglyRealElem_iff_of_isDetOneHyperbolic`) and the determinant-`-1`
     characterizations (`gl2Z_isStronglyRealElem_iff_of_det_neg_one`,
     `affTorus_isRealElem_iff_of_det_neg_one`, `affTorus_isStronglyRealElem_iff_of_det_neg_one`,
     `gl2Z_isStronglyRealElem_of_isHyperbolic`).
   - Under `arXiv:2601.15827v2`'s literal hyperbolic condition `|c(A)| > 4` (`IsPaperHyperbolic`),
     every hyperbolic matrix satisfies `|tr(A)| ≥ 3`, hence `det(A ± I) ≠ 0`, and the Section 6.1
     Remark (`main.tex:1149-1155`, `Im(A - I) = Im(A + I)`) holds as stated
     (`Papers.arxiv_2601_15827.range_matAct_sub_one_eq_add_one_of_isPaperHyperbolic`,
     `Papers.arxiv_2601_15827.range_mulVecLin_sub_one_eq_add_one_of_isPaperHyperbolic`,
     `Papers.arxiv_2601_15827.affTorus_isRealElem_add_one_iff_of_isPaperHyperbolic`, as well as
     the `IsDetOneHyperbolic` forms in [`ConjugacyAndAffineReversibility.lean`](Papers/arxiv_2601_15827/ConjugacyAndAffineReversibility.lean)).
4. **Translation conjugacy proof exposition (`main.tex:399-407`, Proposition 4.3,
   `arXiv:2601.15827v2`)**: Proposition 4.3 is true and formalized in full
   (`exists_translation_isTopologicalConjugacy_affine_linear`, `isTopologicallyConjugate_affine_linear`).
   In the proof (`main.tex:405-406`), `v̄ = A v̄ + b̄` on `𝕋²` has `|det(A - I)|` solutions rather than
   a unique one when `|det(A - I)| > 1`, and for `v̄ = A v̄ + b̄` the map `x̄ ↦ x̄ - v̄` conjugates
   `f_{A,b̄}` to `f_A` while `x̄ ↦ x̄ + v̄` conjugates `f_A` to `f_{A,b̄}`
   (`isTopologicalConjugacy_addRight_of_fixedPt` in [`DynamicsAndEntropy.lean`](Papers/arxiv_2601_15827/DynamicsAndEntropy.lean)).
5. **Sign in Theorem 4.7 (`main.tex:521`, `main.tex:564-608`, `arXiv:2601.15827v2`)**:
   Theorem 4.7 (Equation (1)) writes `det(A - I) ≥ g_1 + g_2` without absolute
   values (valid as a sufficient condition, formalized in `exists_fixedPoint_of_pick_criterion_det`),
   while `Area(P) = |det(A - I)|` (`main.tex:521`). When `det(A - I) < 0`—for instance
   `A = [[5, 2], [2, 1]]` (`det = 1`, `tr = 6`), where `det(A - I) = -4 < 4 = g_1 + g_2` yet
   `|det(A - I)| = 4 ≥ 4`—`fundamentalParallelogram A` still has an interior lattice point
   (`Papers.arxiv_2601_15827.pick_neg_det_sign_witness` in
   [`ErrataWitnesses.lean`](Papers/arxiv_2601_15827/ErrataWitnesses.lean)), and the sharp criterion
   `g_1 + g_2 ≤ |(A.val - 1).det|` is proved in `exists_fixedPoint_of_pick_criterion` in
   [`PickFixedPoints.lean`](Papers/arxiv_2601_15827/PickFixedPoints.lean).
6. **Similarity on `𝕋²` and Theorem 5.2 (`main.tex:698-743`, Definition 5.1 &
   Theorem 5.2, `arXiv:2601.15827v2`)**:
   - Definition 5.1 (`main.tex:700`) states conjugation in `GL(2, ℝ) ⋊ 𝕋²`, which is not
     well-defined on `𝕋² = ℝ²/ℤ²` because `GL(2, ℝ)` does not preserve `ℤ²`
     (`Papers.arxiv_2601_15827.gl2R_not_well_defined_on_torus2` in
     [`SimilarityCounterexamples.lean`](Papers/arxiv_2601_15827/SimilarityCounterexamples.lean)).
   - Following the `GL(2, ℝ) ⋊ ℝ²` lift-similarity defined in the proof (`main.tex:735-743`,
     `Papers.arxiv_2601_15827.IsLiftSimilar` in [`LiftSimilarity.lean`](Papers/arxiv_2601_15827/LiftSimilarity.lean)),
     Theorem 5.2(2) holds as stated
     (`Papers.arxiv_2601_15827.liftSimilarConjClasses_uncountable_of_det_sub_one_eq_zero`,
     `Papers.arxiv_2601_15827.orbit_counting_part2`).
   - For Theorem 5.2(1), `parabNeg m = [[-1, m], [0, -1]]` (`m ≥ 1`) has
     `det(A - I) = 4 ≠ 0` (`1` is not an eigenvalue) yet all `(parabNeg m, 0)` lie in the
     `GL(2, ℝ) ⋊ ℝ²` lift-similarity class of `(parabNeg 1, 0)` and are pairwise non-conjugate in
     `Aff(𝕋²)` (`Papers.arxiv_2601_15827.liftSimilar_parabolic_infinitely_many_conjClasses`,
     `Papers.arxiv_2601_15827.not_orbit_counting_part1_literal` in
     [`SimilarityCounterexamples.lean`](Papers/arxiv_2601_15827/SimilarityCounterexamples.lean)). Adding
     `¬ IsParabolic A ∨ A = -1` yields the repaired finiteness theorem
     `Papers.arxiv_2601_15827.liftSimilarConjClasses_finite_of_det_sub_one_ne_zero` in
     [`LiftSimilarity.lean`](Papers/arxiv_2601_15827/LiftSimilarity.lean), and the `GL(2, ℤ)`-conjugacy fiber dichotomy is
     formalized in `Papers.arxiv_2601_15827.linearConjFiberClasses_dichotomy` in
     [`LinearConjFibers.lean`](Papers/arxiv_2601_15827/LinearConjFibers.lean).
7. **Affine strong reversibility and hyperbolic classification (`main.tex:1028-1075`, Corollary 6.4 &
   Theorem 6.5, `arXiv:2601.15827v2`)**:
   - In Corollary 6.4 (`main.tex:1028-1037`), strong reversibility requires both `R^2 = I` and
     `(R + I)r̄ = 0 (mod ℤ²)` as well as existential quantification over `R`
     (`Papers.arxiv_2601_15827.fixed_tau_strong_rev_counterexample`,
     `Papers.arxiv_2601_15827.any_tau_strong_rev_counterexample`,
     `Papers.arxiv_2601_15827.not_5sr_fixed_tau_literal`,
     `Papers.arxiv_2601_15827.not_5sr_any_tau_literal` in
     [`AffineCounterexamples.lean`](Papers/arxiv_2601_15827/AffineCounterexamples.lean)). The repaired equivalences are
     `affTorus_isStronglyRealElem_iff_exists` and `affTorus_isStronglyRealElem_iff_gl2Z` in
     [`AffineReversibility.lean`](Papers/arxiv_2601_15827/AffineReversibility.lean), alongside `affTorus_rev_classification_strong`
     for Theorem 6.5(3).
   - In Theorem 6.5(2) (`main.tex:1051-1063`), conditions (a), (b), (c) must be
     conjoined rather than disjoined (`A = [[2, 5], [7, 18]]` satisfies `(A R + I)0 = 0 ∈ Im(A - I)`
     at `R = I_2` while failing reversibility in `GL(2, ℤ)` and `Aff(𝕋²)`:
     `Papers.arxiv_2601_15827.nonRev_detOne_hyperbolic_satisfies_cond_c`,
     `Papers.arxiv_2601_15827.not_revtoraut_hyp_disj_literal`,
     `Papers.arxiv_2601_15827.not_revtoraut_paperHyp_disj_literal` in
     [`AffineCounterexamples.lean`](Papers/arxiv_2601_15827/AffineCounterexamples.lean)). Because `A - I : 𝕋² → 𝕋²` is
     surjective whenever `det(A - I) ≠ 0`, `Group.IsRealElem (mkAff A a) ↔ Group.IsRealElem A` holds
     across all `A ∈ GL(2, ℤ)` (`affTorus_isRealElem_iff_gl2Z` in
     [`AffineReversibility.lean`](Papers/arxiv_2601_15827/AffineReversibility.lean)), and the determinant-one hyperbolic
     conjunctive classification is proved in `affTorus_isRealElem_iff_of_isDetOneHyperbolic` in
     [`ConjugacyAndAffineReversibility.lean`](Papers/arxiv_2601_15827/ConjugacyAndAffineReversibility.lean).
8. **Order-2 involution convention in Lemma 3.1 (`main.tex:256-263`, `arXiv:2601.15827v2`)**:
   While Section 1 writes `h^2 = e` for involutions, Lemma 3.1 classifies non-identity involutions
   in `GL(2, ℤ)` (excluding `I_2`). Accordingly, `Papers.arxiv_2601_15827.gl2Z_involution_classification`
   in [`LinearReversibility.lean`](Papers/arxiv_2601_15827/LinearReversibility.lean) makes the
   standard order-2 convention `A ≠ 1` explicit.

## Module Organization & Section Mapping

| Source section | Lean module | Summary of formalized content |
| :--- | :--- | :--- |
| Root umbrella | [`Papers/arxiv_2601_15827.lean`](Papers/arxiv_2601_15827/) | Re-exports all 18 submodules under `Papers.arxiv_2601_15827` |
| Section 2 (Preliminaries, Definition 2.2) | [`Preliminaries.lean`](Papers/arxiv_2601_15827/Preliminaries.lean) | `Torus2`, `matAct`, `glTorusMulAut`, `AffTorus`, `affineTorusHomeomorph`, `affTorus_faithful`, `IsElliptic`/`IsParabolic`/`IsHyperbolic`/`IsDetOneHyperbolic`, literal `cRatio`/`IsPaperElliptic`/`IsPaperParabolic`/`IsPaperHyperbolic`, unimodular identities |
| Section 2 (Theorem 2.1, Pick's theorem) | [`PickTheorem.lean`](Papers/arxiv_2601_15827/PickTheorem.lean) | Pick's theorem for nonempty simple lattice polygons (`picks_theorem`, `picks_theorem_interior`) via `PaperLib.Geometry.Polygon.SimplePick` |
| Section 3 (Lemma 3.1, Theorem 3.2, Lemma 3.4, Theorem 3.5) | [`LinearReversibility.lean`](Papers/arxiv_2601_15827/LinearReversibility.lean) | Involution classification (`gl2Z_involution_classification`), reversibility and sign invariance, `PGL2Z` Möbius reversibility (`pgl2Z_isRealElem_iff_of_isHyperbolic`), strong reversibility (`gl2Z_isStronglyRealElem_*`) |
| Section 4 (Lemma 4.1) | [`ToralCovering.lean`](Papers/arxiv_2601_15827/ToralCovering.lean) | Surjectivity, open quotient map, kernel cardinality, finite covering, and covering degree `\|det M\|` |
| Section 4 (Lemma 4.1) | [`ToralDifferentialDegree.lean`](Papers/arxiv_2601_15827/ToralDifferentialDegree.lean) | Smooth manifold derivative, orientation sign, and regular-value differential degree `\|det M\|` |
| Section 4 (Lemma 4.1) | [`ToralHomologyOrientation.lean`](Papers/arxiv_2601_15827/ToralHomologyOrientation.lean) | Charted atlas and degree-`2` homological orientation on `Torus2` (`exists_torus2_homologicalOrientation`) |
| Section 4 (Lemma 4.1) | [`ToralHomologyDegree.lean`](Papers/arxiv_2601_15827/ToralHomologyDegree.lean) | Homological degree `det M` (`matAct_homologicalDegree`) and Arnold's cat map (`catMapMat_*`) |
| Section 4 (Proposition 4.3, Theorem 4.4) | [`DynamicsAndEntropy.lean`](Papers/arxiv_2601_15827/DynamicsAndEntropy.lean) | Translation topological conjugacy (`isTopologicallyConjugate_affine_linear`), non-conjugate shears (`not_isTopologicallyConjugate_shear_irrational`), topological entropy invariance (`coverEntropy_affine_eq_linear`) |
| Section 4.2 (Lemma 4.5, Proposition 4.6) | [`PickParallelogram.lean`](Papers/arxiv_2601_15827/PickParallelogram.lean) | Segment gcd lattice count (`latticePoints_segment_zero_ncard`) and fundamental parallelogram boundary count (`ncard_boundary_latticePoints_fundamentalParallelogram`) |
| Section 4.2 (Theorem 4.7) | [`PickFixedPoints.lean`](Papers/arxiv_2601_15827/PickFixedPoints.lean) | Pick fixed-point criterion (`exists_fixedPoint_of_pick_criterion`, `exists_fixedPoint_of_pick_criterion_det`), `exampleMat` family, `shear_fixedPoint_iff` |
| Section 5 (Definition 5.1, Theorem 5.2) | [`LiftSimilarity.lean`](Papers/arxiv_2601_15827/LiftSimilarity.lean) | `GL(2, ℝ) ⋊ ℝ²` lift-similarity (`IsLiftSimilar`), finiteness for non-parabolic / `-I` classes, Theorem 5.2(2) uncountability (`orbit_counting_part2`) |
| Section 5 (Theorem 5.2) | [`LinearConjFibers.lean`](Papers/arxiv_2601_15827/LinearConjFibers.lean) | `GL(2, ℤ)`-conjugacy fiber dichotomy (`linearConjFiberClasses_dichotomy`) |
| Section 6 (Lemma 6.2, Theorem 6.3, Corollary 6.4) | [`AffineReversibility.lean`](Papers/arxiv_2601_15827/AffineReversibility.lean) | Affine congruence, reversibility/strong reversibility equivalences with `GL(2, ℤ)` (`affTorus_isRealElem_iff_gl2Z`, `affTorus_isStronglyRealElem_iff_gl2Z`, `affTorus_isStronglyRealElem_iff_exists`) |
| Section 6.1 (Theorem 6.5, Remark) | [`ConjugacyAndAffineReversibility.lean`](Papers/arxiv_2601_15827/ConjugacyAndAffineReversibility.lean) | Type classification in `AffTorus` and `Im(A - I) = Im(A + I)` under `IsDetOneHyperbolic` and `IsPaperHyperbolic` |
| Section 2–3 counterexamples | [`LinearCounterexamples.lean`](Papers/arxiv_2601_15827/LinearCounterexamples.lean) | `\|c(A)\|` sign witnesses, Lemma 3.4 unconjugated witness, `det = -1` hyperbolic `[[2, 1], [5, 2]]` witnesses |
| Section 4.2 sign witness | [`ErrataWitnesses.lean`](Papers/arxiv_2601_15827/ErrataWitnesses.lean) | Pick fixed-point criterion negative-determinant sign witness (`pick_neg_det_sign_witness`) |
| Section 5 counterexamples | [`SimilarityCounterexamples.lean`](Papers/arxiv_2601_15827/SimilarityCounterexamples.lean) | `GL(2, ℝ)` non-action on `Torus2` (`gl2R_not_well_defined_on_torus2`), `parabNeg` infinite lift-similarity class (`not_orbit_counting_part1_literal`) |
| Section 6 counterexamples | [`AffineCounterexamples.lean`](Papers/arxiv_2601_15827/AffineCounterexamples.lean) | Corollary 6.4 and Theorem 6.5(2) disjunctive refutation witnesses |

## Build and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system --require-oleans Papers.arxiv_2601_15827
```
