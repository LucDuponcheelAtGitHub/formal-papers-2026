# Golomb rulers with real marks: the real and integer optima agree up to ten marks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Esther Notik, *Golomb rulers with real marks: the real and integer optima
agree up to ten marks* (`arXiv:2611.22656v1`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: Golomb rulers with real marks: the real and integer optima agree up to ten marks
- **Author / Creator**: Esther Notik
- **Source**: [`arXiv:2611.22656v1`](https://arxiv.org/abs/2611.22656) (submitted 17 November 2026);
  companion computational artifacts at `doi:10.5281/zenodo.23843508`
- **Copyright**: Copyright © 2026 Esther Notik
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/>
  (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of warranties**: Provided without warranty; see Section 5 of the CC BY 4.0 license
  for the full disclaimer of warranties and limitation of liability.
- **Adaptation / Modification notice**: This Lean 4 formalization and accompanying documentation
  (`README.md`, and the Lean modules under `Papers.arxiv_2611_22656`) are an
  AI-generated adaptation modified from the source preprint.
- **Non-endorsement notice**: Neither the author nor any licensor endorses this adaptation or its
  contents.

## Scope

All formalized theorems and certificates are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s or custom axioms.

Formalized results include:

- Definition of real $1$-separated rulers (`Golomb.RealSeparatedRuler`), integer Golomb rulers
  (`Golomb.IntGolombRuler`), optima $G_{\mathbb{R}}(n)$ (`Golomb.realGolombNum`) and
  $G_{\mathbb{Z}}(n)$ (`Golomb.intGolombNum`), polyhedral chamber decomposition
  (`Golomb.chamber`, `Golomb.existsUnique_chamber_of_ruler`), attainment and vertex characterization
  (`Golomb.realGolombNum_attained`, `Golomb.vertex_characterization`), packing/sub-ruler/symmetry
  lemmas (`Golomb.sum_distinct_diffs_ge`, `Golomb.realGolombNum_subruler_le`,
  `Golomb.realGolombNum_ge_of_forall_gap_ge`), and the $\Delta$-separated sumset equivalence
  (`Golomb.realGolombNum_eq_iInf_deltaSeparated`).
- Soundness of the exact branch-and-bound lower-bound and uniqueness checkers
  (`Golomb.realGolombNum_ge_of_checkTree`, `Golomb.realSeparatedRuler_eq_or_mirror_of_checkUniqTree`),
  together with full kernel verification of the certificates for $5 \le n \le 10$ and uniqueness
  certificates for $5 \le n \le 7$, yielding:
  - $G_{\mathbb{R}}(n) = G_{\mathbb{Z}}(n)$ for $2 \le n \le 10$ (`Golomb.optima_le_ten`);
  - exact classification of all optimal real $1$-separated rulers for $n = 5, 6, 7$
    (`Golomb.unique_le_seven`).
- Non-integral chamber optima and rounding obstructions: the $7$-mark shared-face pair
  $(0, 7/2, 6, 11, 20, 21, 33)$ and $\{0, 4, 6, 11, 20, 21, 33\}$ (`Golomb.same_chamber_nonIntegralSevenRulerA`),
  the unique $7$-mark non-integral chamber optimum $(0, 9, 14, 33/2, 20, 32, 42)$
  (`Golomb.propSevenRuler_unique_shortest_in_chamber`), the unique $12$-mark Singer-cut chamber
  optimum (`Golomb.propTwelveRuler_unique_shortest_in_chamber`), and the floor/ceiling and $\pm 1$
  rounding obstructions at $n = 12$ (`Golomb.no_floor_ceil_rounding_propTwelveRuler`) and $n = 14$
  (`Golomb.no_pm_one_rounding_remFourteenRuler`).
- General construction of Singer $(q^2 + q + 1, q + 1, 1)$-difference sets for all prime powers
  (`Finset.exists_isDifferenceSet_singer_prime_pow`, `Finset.singerDifferenceSet`), Singer rulers
  (`Golomb.singerRuler`), the $10$-mark optimal ruler as a $(91, 10, 1)$-difference set
  (`Golomb.optTenRuler`), statement of the Singer chamber optimality conjecture
  (`Golomb.SingerChamberOptimality : Prop`), and unconditional proofs of chamber optimality for
  $m = 2$ (`Golomb.isUniqueChamberShortest_singerRuler_two`) and $m = 3$
  (`Golomb.isUniqueChamberShortest_singerRuler_three`).
- All-$n$ asymptotic bounds $n(\sqrt{n} - 1)^2 \le G_{\mathbb{R}}(n) \le G_{\mathbb{Z}}(n)$ and
  $G_{\mathbb{R}}(n) / n^2 \to 1$, $G_{\mathbb{Z}}(n) / n^2 \to 1$ (`Golomb.asymptotic_bounds`).

Scope boundaries (empirical computational surveys in the source preprint not re-executed in Lean):

1. Table 2 exhaustive $k$-subset matrix enumeration counts (`2, 10, 114, 2{,}608, 107{,}498`
   chambers for $n = 3, \dots, 7$; $4{,}925{,}156{,}775$ subsets for $n = 7$): optimal-ruler
   uniqueness (`Golomb.unique_le_seven`) is proved via the branch-and-bound uniqueness
   certificates rather than re-enumerating all $k$-element subsets of $R_7$.
2. Table 3 full classification of all $84$ half-integral vertices at $n = 7$ ($80$ chamber-optimal,
   $40$ uniquely so, $4$ non-optimal); the headline shortest shared-face example and unique $n = 7$
   and $n = 12$ witnesses are formalized.
3. The $1{,}936$-instance rounding sweep in the rounding remark (`rem:rounding`; $1{,}050$ failures);
   the explicit $n = 12$ and $n = 14$ counterexamples are formalized.
4. The $24{,}450$ Singer LP certificates ($m \le 103$) and $116{,}868$ arbitrary-cut certificates
   ($m \le 47$); `Golomb.SingerChamberOptimality` is stated universally and proved for $m = 2, 3$.

## Section-to-Module Mapping

| Source section / label | Lean module(s) |
|:--- |:--- |
| Sec. 1–2, 9 (`sec:intro`, `sec:chambers`, `def:real_ruler`, `lem:vertices`, `lem:packing`, `lem:subrulers`, `lem:symmetry`, `sec:related`) | `Papers.arxiv_2611_22656.Basic` |
| Sec. 3 (`sec:bnb`) | `Papers.arxiv_2611_22656.CertDefs`, `Papers.arxiv_2611_22656.BranchAndBound` |
| Sec. 4 (`sec:results`, `thm:optima_le_10`) | `Papers.arxiv_2611_22656.Cert5`–`Cert10`, `Papers.arxiv_2611_22656.OptimaLeTen` |
| Sec. 5 (`sec:enumeration`, `thm:unique_le_7`) | `Papers.arxiv_2611_22656.UniqCert5`–`UniqCert7`, `Papers.arxiv_2611_22656.UniqueLeSeven` |
| Sec. 6 (`sec:nonintegral`, `prop:seven_marks`, `prop:twelve_marks`, `rem:rounding`) | `Papers.arxiv_2611_22656.NonIntegral` |
| Sec. 7 (`sec:singer`, `conj:singer_chamber`) | `PaperLib.Combinatorics.DifferenceSet.Singer`, `Papers.arxiv_2611_22656.SingerRulers` |
| Sec. 8 (`sec:bounds`, `thm:asymptotic_bounds`) | `Papers.arxiv_2611_22656.Asymptotics` |

## Build & Verification

```bash
lake build
lake exe --no-build runLinter --no-build 'Papers.arxiv_2611_22656'
lake exe --no-build axioms --module 'Papers.arxiv_2611_22656'
```
