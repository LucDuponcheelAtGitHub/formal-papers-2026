# Weakened Gallai-Ramsey Numbers for Books (`arXiv:2608.12673`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mark Budden and Adam Gregory, *Weakened Gallai-Ramsey Numbers for Books* (`arXiv:2608.12673`), built on canonical graph and Ramsey-theoretic carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

Source: Mark Budden and Adam Gregory, *Weakened Gallai-Ramsey Numbers for Books*, `arXiv:2608.12673` (`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`).

### 1. Missing vertex-count guard in Section 5 inequality (line 877)

- **Location**: `Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`, Section 5, line 877 (`arXiv:2608.12673`).
- **Source statement**: The concluding remark proves that if a Gallai $t$-coloring of $K_p$ with $p > n + 2$ contains a $B_n$-subgraph using at most $s$ colors, then adding any vertex $z$ outside that $B_n$ produces a $B_{n+1}$-subgraph using at most $s + 1$ colors, and concludes unconditionally that
  $$gr^t_{s+1}(B_{n+1}) \le gr^t_s(B_n).$$
- **Issue**: Applying the argument to $p = gr^t_s(B_n)$ requires $p > n + 2$, i.e., $n + 2 < gr^t_s(B_n)$. Whenever $gr^t_s(B_n) = n + 2$, every book $B_{n+1}$ has $n + 3$ vertices so $gr^t_{s+1}(B_{n+1}) \ge n + 3 > n + 2 = gr^t_s(B_n)$.
- **Formalized counterexample** (under all standing assumptions $1 \le s < t$, $1 \le s + 1 < t$, and $n \ge 2$, proved under standard Lean axioms in `Papers/arxiv_2608_12673/ConclusionBounds.lean`):
  - At $(t, s, n) = (4, 2, 2)$, `Papers.arxiv_2608_12673.weakenedGallaiRamseyNumber_bookGraph_two_eq_four` proves $gr^4_2(B_2) = 4$ (every Gallai $t$-coloring of $K_4$ contains a $B_2 \cong K_4 - e$ using at most $2$ colors, since any Gallai partition of $K_4$ has either two blocks with a single cross-color or four singleton blocks in $2$ colors), while `Papers.arxiv_2608_12673.five_le_weakenedGallaiRamseyNumber_four_three_bookGraph_three` proves $5 \le gr^4_3(B_3)$ (since $|V(B_3)| = 5$).
  - `Papers.arxiv_2608_12673.exists_lt_weakenedGallaiRamseyNumber_bookGraph_succ` proves $gr^4_2(B_2) < gr^4_3(B_3)$, and `Papers.arxiv_2608_12673.not_forall_weakenedGallaiRamseyNumber_bookGraph_succ_le` proves the negation of the unguarded universal claim.
- **Adjusted formulation** (proved in `Papers/arxiv_2608_12673/ConclusionBounds.lean`):
  - `Papers.arxiv_2608_12673.weakenedGallaiRamseyNumber_bookGraph_succ_le_of_lt`: if $1 \le s$ and $n + 2 < gr^t_s(B_n)$, then $gr^t_{s+1}(B_{n+1}) \le gr^t_s(B_n)$.
  - `Papers.arxiv_2608_12673.weakenedGallaiRamseyNumber_bookGraph_succ_le_max`: unconditionally for all $t, n$ and $1 \le s$, $gr^t_{s+1}(B_{n+1}) \le \max(n + 3,\, gr^t_s(B_n))$.

## Source & Attribution

- **Title**: *Weakened Gallai-Ramsey Numbers for Books*
- **Author(s)**: Mark Budden, Adam Gregory
- **Copyright**: Copyright © 2026 Mark Budden, Adam Gregory (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12673 (`arXiv:2608.12673v1`); arXiv math.CO (2026-08-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, and theorem in `Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex` (Sections 1–5) is formalized inside `namespace Papers.arxiv_2608_12673` (exported via `Papers/arxiv_2608_12673.lean`) using canonical carriers from `PaperLib.Combinatorics.EdgeColoring.GallaiColoring`, `PaperLib.Combinatorics.Ramsey.GallaiRamsey`, `PaperLib.Combinatorics.Ramsey.WeakenedGallaiRamsey`, `PaperLib.Combinatorics.Ramsey.BookRamsey`, `PaperLib.Combinatorics.Ramsey.StarClique`, and `Mathlib.Combinatorics.SimpleGraph.Bipartite`.
- All proofs — including all cited small 2-color book Ramsey numbers ($r^2(B_n)$ for $1 \le n \le 5$, $r(B_1, B_2) = 7$, $r(B_2, B_3) = 11$), the Gallai partition theorem, the cited Zou–Mao–Magnant–Wang–Ye theorem for $gr^t(B_n)$ ($2 \le n \le 5$), the Jakhar–Moun theorem $gr^3_2(B_4) = 7$, and all main theorems for $gr^t_2(B_3)$, $gr^t_2(B_4)$, and $gr^3_2(B_n)$ ($5 \le n \le 15$) — depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero megatheorems.
- One minor repairable boundary discrepancy in Section 5 (`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`, line 877) — the unguarded inequality $gr^t_{s+1}(B_{n+1}) \le gr^t_s(B_n)$, which fails when $gr^t_s(B_n) = n + 2$ — is documented in `## Formalization Notes`, together with a concrete counterexample at $(t, s, n) = (4, 2, 2)$ and the sharp amended inequalities (`weakenedGallaiRamseyNumber_bookGraph_succ_le_of_lt` and `weakenedGallaiRamseyNumber_bookGraph_succ_le_max`). In addition, in the proof of $gr^3_2(B_5) = 9$ (line 407), the paper's misprinted ratio $2 \cdot 10 / (10 - 6 + 1) < 4$ omits the $|V(\mathcal{B}')| = 4$ case on the $8$-vertex block; `SmallBooks.lean` proves that case directly so the theorem holds as stated.

## Module Map

### Supporting `PaperLib` Modules
- `PaperLib/Combinatorics/EdgeColoring/GallaiColoring.lean` & `PaperLib/Combinatorics/Ramsey/GallaiRamsey.lean`: canonical Gallai colorings (`SimpleGraph.TopEdgeLabeling.IsGallaiColoring`), Gallai's partition theorem (`TopEdgeLabeling.IsGallaiColoring.exists_isGallaiPartition`), and Gallai–Ramsey numbers (`SimpleGraph.gallaiRamseyNumber`).
- `PaperLib/Combinatorics/Ramsey/WeakenedGallaiRamsey.lean`: bridges to `K₃`-rainbow-free Ramsey thresholds, color budgets (`EdgeLabeling.UsesAtMostColors`), weakened Gallai–Ramsey numbers (`weakenedGallaiRamseyNumber`), indexed-block Gallai partitions (`TopEdgeLabeling.IsIndexedGallaiPartition`, `TopEdgeLabeling.IsMinimalIndexedGallaiPartition`), and the minimal-order base-graph theorem $|V(\mathcal{B})| \neq 3$.
- `PaperLib/Combinatorics/Ramsey/BookRamsey.lean`: canonical book graph `bookGraph n` ($K_2 + nK_1$), Goodman's triangle identity, critical graphs (`paleyFive`, `rooksGraphThree`, `paleyThirteen`, `paleySeventeen`, `bookFiveCritical`), and exact 2-color book Ramsey numbers $r(B_1, B_1) = 6$, $r(B_1, B_2) = 7$, $r(B_2, B_2) = 10$, $r(B_2, B_3) = 11$, and $r^2(B_n) = 4n + 2$ ($1 \le n \le 4$).

### Paper Modules (`Papers/arxiv_2608_12673/`)
| Module | Paper Section | Key Declarations (`Papers.arxiv_2608_12673.*`) |
| --- | --- | --- |
| `BookFiveRamsey.lean` | Section 1 (prerequisite) | `edgeRamseyNumber₂_bookGraph_five_five` ($r^2(B_5) = 21$) |
| `ZmmwyLower.lean`, `ZmmwyGoodman.lean`, `ZmmwyUpperBase.lean`, `ZmmwyUpper.lean` | Section 1 (Theorem `\cite{ZMMWY}`, lines 138–141) | `gallaiRamseyNumber_bookGraph_of_le_five` ($gr^t(B_n)$ for $2 \le n \le 5$) |
| `StructuralBounds.lean` | Section 2 (lines 168–335) | `exists_copy_bookGraph_usesAtMostColors_two_of_gt` (`RemoveLargeBaseGraph`), `exists_copy_bookGraph_usesAtMostColors_two_of_order_four` (`lem:no-four`), `exists_copy_bookGraph_usesAtMostColors_two_of_monochromatic_star_four` (`mainlem2`), `general_lower_bound_weakenedGallaiRamseyNumber_bookGraph` (`thm:General-Lower-Bound`), `critlower_weakenedGallaiRamseyNumber_bookGraph` (`critlower`) |
| `Section3Books.lean` | Section 3 (lines 342–382) | `weakenedGallaiRamseyNumber_bookGraph_three` (`B3-t`, $gr^t_2(B_3) = 6$), `weakenedGallaiRamseyNumber_three_two_bookGraph_four` ($gr^3_2(B_4) = 7$), `weakenedGallaiRamseyNumber_bookGraph_four` (`grB4`, $gr^t_2(B_4) \in \{7, 8\}$) |
| `SmallBooks.lean` | Section 4 (lines 396–562) | `weakenedGallaiRamseyNumber_bookGraph_five` ($= 9$), `_six` (`thm:B6`, $= 11$), `_seven` ($= 12$), `_eight` ($= 13$) |
| `MediumBooks.lean` | Section 4 (lines 591–745) | `weakenedGallaiRamseyNumber_bookGraph_nine` ($= 15$), `_ten` ($= 17$), `_eleven` ($= 19$), `_twelve` ($= 20$) |
| `LargeBooks.lean` | Section 4 (lines 750–862) | `weakenedGallaiRamseyNumber_bookGraph_thirteen` ($= 22$), `_fourteen` ($= 23$), `_fifteen` ($= 25$) |
| `ConclusionBounds.lean` | Section 5 (lines 872–877) | `weakenedGallaiRamseyNumber_completeBipartiteGraph_two_le_bookGraph`, `weakenedGallaiRamseyNumber_bookGraph_le_completeBipartiteGraph_two_sub_one`, `weakenedGallaiRamseyNumber_bookGraph_succ_le_of_lt`, `weakenedGallaiRamseyNumber_bookGraph_succ_le_max`, `exists_lt_weakenedGallaiRamseyNumber_bookGraph_succ`, `not_forall_weakenedGallaiRamseyNumber_bookGraph_succ_le` |
