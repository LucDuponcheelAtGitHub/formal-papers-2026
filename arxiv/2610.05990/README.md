# Computable Presentations of Reduced Group C*-Algebras of Groups with Property RD (`arXiv:2610.05990v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Isaac Goldbring, *"Computable presentations of reduced group $\mathrm{C}^*$-algebras of groups with the rapid decay property"*, `arXiv:2610.05990v1` (<https://arxiv.org/abs/2610.05990>).

None.

## Source & Attribution

- **Title**: *Computable presentations of reduced group C*-algebras of groups with the rapid decay property*
- **Author(s)**: Isaac Goldbring
- **Copyright**: Copyright © 2026 Isaac Goldbring (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05990 (`arXiv:2610.05990v1`, version `arXiv:2610.05990v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Lean 4 formalization of Isaac Goldbring, *"Computable presentations of reduced group $\mathrm{C}^*$-algebras of groups with the rapid decay property"* (`arXiv:2610.05990v1`, `RD.tex`). All paper-specific declarations reside inside `namespace Papers.arxiv_2610_05990`.

1. **Positive characterization (Section 1 / Section 2, Theorems 1.1 & 2.6)**: For any finitely generated group $G$ with Jolissaint's rapid decay property (`PaperLib.Group.HasPropertyRD G`), the reduced $C^*$-algebra norm on $C^*_r(G)$ is computable (`HasComputableReducedNorm G`) if and only if $G$ has solvable word problem (`HasSolvableWordProblem G`), via a uniform partial recursive algorithm `uniformReducedNormApprox` taking a generator count, a word-problem `Nat.Partrec.Code`, and natural RD constants `(C, s)`.
2. **Negative counterexample (Section 3, Theorem 3.1)**: There exists a finitely presented group $G$ with solvable word problem whose reduced $C^*$-algebra norm on $C^*_r(G)$ is not computable, constructed from a halting-indexed direct sum $H = \bigoplus_{n \in \mathbb{N}} H_n$ of Sanov congruence quotients vs. $\mathbb{F}_2$ (via Kesten's walk norm dichotomy $1$ vs. $\sqrt{3}/2$) embedded into a finitely presented group via Ould Houcine's center- and word-problem-preserving embedding theorem.

## Module Map

- [`Defs.lean`](Papers/arxiv_2610_05990/Defs.lean) — Gaussian rationals $\mathbb{Q}(i)$, formal combinations $\mathbb{Q}(i)[S^*]$, `HasSolvableWordProblem`, `HasComputableReducedNorm`, and invariance across finite symmetric generating sets.
- [`SobolevAlg.lean`](Papers/arxiv_2610_05990/SobolevAlg.lean) — computable rational squared Sobolev norm `sobolevNormSqByWP` and uniform partial recursive evaluator `sobolevNormSqByCode` (Lemma 2.2).
- [`LowerBound.lean`](Papers/arxiv_2610_05990/LowerBound.lean) — word-problem necessity (`sqrt_two_le_norm_one_sub_single`), Fritz–Netzer–Thom left-computable lower bounds, and finite-group witnesses.
- [`Certificate.lean`](Papers/arxiv_2610_05990/Certificate.lean) — formal sum-of-squares residual `certResidual`, Sobolev density in $H^\infty(G)$, and certificate soundness/completeness (`norm_reducedGroupCStar_lt_rat_iff_exists_cert`).
- [`MainTheorem.lean`](Papers/arxiv_2610_05990/MainTheorem.lean) — upper-bound `REPred`, uniform algorithm `uniformReducedNormApprox`, `hasComputableReducedNorm_of_hasPropertyRD`, `hasComputableReducedNorm_iff_hasSolvableWordProblem`, and unconditional witness on `FreeGroup (Fin 2)`.
- [`SanovQuotients.lean`](Papers/arxiv_2610_05990/SanovQuotients.lean) — Sanov transvection representation, modular quotients `FiniteQuotientF2 t`, radius-$t$ ball injectivity, and primitive-recursive kernel decision.
- [`HaltingFamily.lean`](Papers/arxiv_2610_05990/HaltingFamily.lean) — halting-indexed family `HaltingFactor n`, restricted direct sum `HaltingDirectSum`, solvable word problem, decidable center, and walk norm dichotomy.
- [`NoncomputableNorm.lean`](Papers/arxiv_2610_05990/NoncomputableNorm.lean) — effective subgroup norm descent and finitely presented witness `exists_finitelyPresented_hasSolvableWordProblem_not_hasComputableReducedNorm`.
- `## Formalization Notes` — formalization notes log (`None.`).

## Scope

- All Section 1–3 results (`Defs.lean`, `SobolevAlg.lean`, `LowerBound.lean`, `Certificate.lean`, `MainTheorem.lean`, `SanovQuotients.lean`, `HaltingFamily.lean`, and `NoncomputableNorm.lean` — including the finitely presented witnesses `exists_finitelyPresented_presentedGroup_not_hasComputableReducedNorm` and `exists_finitelyPresented_hasSolvableWordProblem_not_hasComputableReducedNorm`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the shared `PaperLib` formalizations of Property RD, Lafforgue's Banach subalgebra theorem, Connes–Jolissaint holomorphic stability, Haagerup's inequality, Kesten's walk norm, isometric subgroup embeddings, and Ould Houcine's center- and word-problem-preserving embedding theorem (`PresentedGroup.ouldHoucine_exists_finitelyPresented_embedding_preserving_center` in `PaperLib/GroupTheory/Presentation/WordProblemEmbedding.lean`).
- Megatheorem axioms: None.
- Open Question 2.7 in `RD.tex` (asking whether the norm on $C^*_r(\mathrm{SL}_3(\mathbb{Z}))$ is computable) is stated as an open research question in the source paper rather than a theorem and is not asserted as a claim.
