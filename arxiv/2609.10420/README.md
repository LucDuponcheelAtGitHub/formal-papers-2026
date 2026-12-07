# Pierce–Birkhoff Conjecture is False (`arXiv:2609.10420`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Pierce-Birkhoff conjecture is false*
- **Author(s)**: Zehua Lai, Lek-Heng Lim, Junyu Ren
- **Copyright**: Copyright © 2026 Zehua Lai, Lek-Heng Lim, Junyu Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10420 (`arXiv:2609.10420v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, and theorems of Zehua Lai, Lek-Heng Lim, and Junyu Ren, *"Pierce–Birkhoff conjecture is false"* (`arXiv:2609.10420v1`, September 9, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 5 and 6 of the preprint discuss the multi-agent discovery methodology and applications to neural network expressivity without stating formal theorems.

## Module Structure & Source Correspondence

| Source Location (`arXiv:2609.10420`) | Lean Module | Key Declarations (`Papers.arxiv_2609_10420`) |
| --- | --- | --- |
| Introduction (Equations (1)–(3), Conjecture 1) & Section 1 (Equation (4)) | [`Defs.lean`](Papers/arxiv_2609_10420/Defs.lean) | `IsSemialgebraicPartition`, `IsSemialgebraicSpline`, `IsPiecewiseQuadraticSpline`, `IsPolyLatticeCombination`, `PierceBirkhoffConjecture`, `FullPierceBirkhoffConjecture`, `SpaceV`, `coordEquivV`, `quadForm`, `minForm`, `counterexampleFn`, `counterexampleCoordFn` |
| Section 1 (Lemma 2, Proposition 3) | [`Section1.lean`](Papers/arxiv_2609_10420/Section1.lean) | `abs_prodMat_offDiag_lt_of_minForm_pos`, `isStrictlyRowDiagDominant_prodMat_of_minForm_pos`, `invertible_of_minForm_pos`, `continuous_counterexampleFn`, `counterexampleFn_smul`, `isPiecewiseQuadraticSpline_counterexampleCoordFn` |
| Section 2 (Lemma 4) | [`Section2.lean`](Papers/arxiv_2609_10420/Section2.lean) | `exists_quadratic_family_sign_determined` |
| Section 3 (Equation (5), Lemma 5) | [`Section3.lean`](Papers/arxiv_2609_10420/Section3.lean) | `matD`, `matE`, `orbitPoint`, `boundaryOrbit`, `orbit_mul_eq_zero`, `quadratic_orbit_lemma` |
| Section 4 (Equations (6)–(9), Proposition 6, Theorem 7) | [`Section4.lean`](Papers/arxiv_2609_10420/Section4.lean) | `diagX`, `diagY`, `perturbPoint`, `perturbPoint_tendsto_orbitPoint`, `perturbPoint_mul_left`, `det_perturbPoint_fst`, `counterexampleFn_perturbPoint`, `exists_same_sign_witness`, `thirty_dim_lattice_obstruction`, `not_pierceBirkhoffConjecture_thirty`, `not_fullPierceBirkhoffConjecture` |

Root re-export module: [`Papers/arxiv_2609_10420.lean`](Papers/arxiv_2609_10420/).
