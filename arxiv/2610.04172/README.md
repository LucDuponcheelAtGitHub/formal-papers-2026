# Unbounded Log-Concavity Breaks in Independence Polynomials of Spherically Symmetric Trees

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unbounded log-concavity breaks in independence polynomials of spherically symmetric trees*
- **Author(s)**: César Bautista-Ramos
- **Copyright**: Copyright © 2026 César Bautista-Ramos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04172 (`arXiv:2610.04172v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:2610.04172v2` (`arXiv_SpherSymmTreesv2.tex`), establishing that for every `m ≥ 3` and every sufficiently large odd integer `n`, the independence sequence of the spherically symmetric tree `T(2^m 1^n)` has at least `J_{m - 3}` strict breaks in log-concavity, thereby answering Galvin's Question 3.2 in the affirmative.

All definitions and theorems live inside `namespace Papers.arxiv_2610_04172` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axiomatic pillars or open-conjecture assumptions. One minor index typographical discrepancy in Lemma 14(ii) of `arXiv:2610.04172v2` is formally refuted and repaired as documented under `## Formalization Notes` below.

## Module Map

| File | Mathematical Content & Source Labels |
| :--- | :--- |
| [Papers/arxiv_2610_04172.lean](Papers/arxiv_2610_04172/) | Public umbrella exporting all paper modules |
| [Defs.lean](Papers/arxiv_2610_04172/Defs.lean) | Spherically symmetric trees `T(2^m 1^n)`, `treeIndepPoly`, absorption dioid `DioidSeries` (Definition 2, Proposition 1), Bourne congruence `ModXPowEq w` (Definition 6), Jacobsthal numbers (Definition 3, Eqs. (4)–(5)), parity indicators (Definition 4), deformed Jacobsthal polynomials `deformedJacobsthal m` (Definition 5, Lemma 17), geometric series `geomSeries` |
| [SpherSymmTree.lean](Papers/arxiv_2610_04172/SpherSymmTree.lean) | Vertex degrees, spherical symmetry, Figure 1 witness `T(2^5 1^3)`, glued binary/path realization of `T(2^m 1^n)` (Definition 1, `gluedBinaryPathTree`), deletion recurrence (Eq. (3)), degree formula (Lemma 15), reflected recurrence (Theorem 2) |
| [DeformedJacobsthal.lean](Papers/arxiv_2610_04172/DeformedJacobsthal.lean) | Absorption lemmas (Lemmas 1–10), dioid idempotency (Theorem 1), Corollaries 1 and 2, and two-step expansion (Lemma 11) |
| [GeometricSeries.lean](Papers/arxiv_2610_04172/GeometricSeries.lean) | Idempotency (Lemma 12), partial-sum absorption (Lemma 13), geometric series products (Lemma 14), counterexamples disproving verbatim Lemma 14(ii), and repaired identity `deformedJacobsthal_pow_mul_geomSeries` |
| [MainTheorem.lean](Papers/arxiv_2610_04172/MainTheorem.lean) | Reflected path asymptotics (Lemma 16), main congruence theorem (Theorem 3), asymptotic log-concavity breaks (Eq. (34), Lemma 18), Corollary 3 (`exists_breaks_logConcavity_treeIndepPoly`), and Galvin Question 3.2 (`bencs_galvin_question_3_2`) |

## Formalization Notes

### Index and exponent typographical discrepancy in Lemma 14(ii) (`arXiv_SpherSymmTreesv2.tex:891-894`, `arXiv:2610.04172v2`)

- **Source text (`arXiv_SpherSymmTreesv2.tex`, lines 891–894)**:
  Lemma 14(ii) states that for every $m \ge 2$ and $\ell \ge 1$,
  $$p_m^\ell S = \sum_{u=0}^{\ell-1} \left(\frac{K_m}{k^2}\right)^u p_m^{\ell - j} p_m + \left(\frac{K_m}{k^2}\right)^\ell S.$$
- **Discrepancy**:
  The exponent $\ell - j$ uses the unbound index $j$ instead of the summation variable $u$, and includes an extra factor of $p_m$ alongside $p_m^{\ell - j}$ rather than the intended term $p_m^{\ell - u}$. Indeed, the proof of Lemma 14(iii) (line 929) invokes the intended form $\sum_{u=0}^{\ell - j - 1} (K_m / k^2)^u p_m^{\ell - j - u}$ (applied with $\ell - j$ in place of $\ell$).
- **Formal counterexamples (`Papers/arxiv_2610_04172/GeometricSeries.lean`)**:
  At $m = 4$ and $\ell = 1$, comparing the coefficient of $x^8$ yields $[x^8](p_4 S) = [k^{20}]_\Theta$, whereas replacing $p_4^{1-j} p_4$ by $p_4^{1-u} p_4$ (the index-typo reading $j := u$) or quantifying universally over $j$ gives $p_4^2$ with $[x^8](p_4^2) = [k^{24}]_\Theta > [k^{20}]_\Theta$. Both verbatim interpretations are formally disproved under standard Lean axioms in `Papers.arxiv_2610_04172.verbatim_l4ii_u_counterexample` and `Papers.arxiv_2610_04172.verbatim_l4ii_forall_j_counterexample`.
- **Repaired statement (`Papers.arxiv_2610_04172.deformedJacobsthal_pow_mul_geomSeries`)**:
  For all $m \ge 2$ and $\ell \ge 1$,
  $$p_m^\ell S = \sum_{u=0}^{\ell-1} \left(\frac{K_m}{k^2}\right)^u p_m^{\ell - u} + \left(\frac{K_m}{k^2}\right)^\ell S,$$
  which is proved in `Papers.arxiv_2610_04172.deformedJacobsthal_pow_mul_geomSeries` and used directly in the proof of Lemma 14(iii) (`Papers.arxiv_2610_04172.deformedJacobsthal_add_K_mul_geomSeries_pow`).

## Upstream Libraries Reused

- `PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure`: spherically symmetric tree construction and tree/distance properties (`SimpleGraph.sphericallySymmetricTree`, `SimpleGraph.isTree_sphericallySymmetricTree`).
- `PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree`: perfect binary trees (`SimpleGraph.perfectBinaryTree`) for the Definition 1 / Figure 1 glued realization.
- `PaperLib.Combinatorics.Domination.IndependenceRecurrence`: natural-coefficient independence polynomials, vertex/closed-neighborhood deletion recurrence, reflection additivity on `ℕ[X]`, and Hopkins–Staton reflected path formulas.
- `PaperLib.Algebra.Semiring.AsymptoticDioid`: idempotent semiring structure on `R⟦X⟧`, Bourne quotient characterization modulo `⟨X^w⟩`, and Golan's asymptotic `Θ`-dioid `Asymptotics.ThetaDioid`.
- `PaperLib.Combinatorics.Enumerative.LogConcaveSeq`: pointwise log-concavity and strict log-convexity predicates (`IsLogConcaveAt`, `IsStrictLogConvexAt`).
