# Connectivity for Slice-Projections of Connected Polymatroids (`arXiv:2606.22819`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes for the compiled TeX source (`Connectivity_for_slice-projections_of_connected_polymatroids.tex`, strictly before `\end{document}`) of Xiaxia Guan and Xian'an Jin, *"Connectivity for slice-projections of connected polymatroids"* (`arXiv:2606.22819`, `2026-06-22`). All counterexamples and sharp amended statements below are formalized and verified in [`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean).

### 1. Section 1, Remark 1.12 (lines 185–187): $(P \setminus e)^* = P^* / e$ holds unconditionally

- **Source text (`arXiv:2606.22819`, lines 185–187)**:
  > "$P$ and $P^*$ are equally connected. However, it is possible that $(P/e)^* \neq P^*\setminus e$ and $(P\setminus e)^* \neq P^*/e$. Hence, $(i)\nLeftrightarrow(ii)$ in Corollary 1.11."
- **Note**: While $(P / e)^* \neq P^* \setminus e$ indeed occurs (witnessed even by a connected $2$-element matroid / $1$-polymatroid), the identity $(P \setminus e)^* = P^* / e$ holds identically for every finite integer polymatroid $P$ and every element $e$. Indeed, for any $I \subseteq E \setminus \{e\}$, the rank of $\{i\}$ in $P \setminus \{e\}$ equals $f(\{i\})$, $r(P \setminus \{e\}) = f(E \setminus \{e\})$, and $f^*(I \cup \{e\}) - f^*(\{e\})$ cancels $\sum_{i \in \{e\}} f(\{i\})$ and $f(E)$ to give $f(E \setminus (I \cup \{e\})) + \sum_{i \in I} f(\{i\}) - f(E \setminus \{e\}) = f_{(P \setminus \{e\})^*}(I)$. Consequently, part (ii) of Corollary 1.11 follows directly from $(P \setminus e)^* = P^* / e$ and connectedness invariance of natural duality (`P.dual_connected_iff`), whereas part (i) genuinely requires Theorem 1.10 because $(P / e)^* \neq P^* \setminus e$ is possible.
- **Lean disproof & repair ([`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean))**:
  - `Papers.arxiv_2606_22819.erratum_remark_delete_dual_eq_dual_contract`: `(P.delete {e}).dual = P.dual.contract {e}` unconditionally.
  - `Papers.arxiv_2606_22819.erratum_remark_not_exists_delete_dual_ne`: `¬ ∃ (P : Polymatroid α) (e : α), e ∈ P.E ∧ (P.delete {e}).dual ≠ P.dual.contract {e}`.
  - `Papers.arxiv_2606_22819.erratum_remark_exists_connected_contract_dual_ne_dual_delete`: concrete connected $2$-element matroid witness (`Matroid.unifOn {a, b} 1`) showing `(P.contract {e}).dual ≠ P.dual.delete {e}`.
  - `Papers.arxiv_2606_22819.repaired_remark_delete_dual_and_connected`: unconditional equality and connectedness equivalences.

### 2. Section 1, lines 136 and 142: Missing $|E| \ge 2$ hypothesis for $|T_e| \ge 2$ and $|T_e| = 2$

- **Source text (`arXiv:2606.22819`, lines 136 and 142)**:
  - Line 136: *"Let $P$ be a polymatroid on $E$ with rank function $f$. If $|T_e| = 1$ for some $e \in E$, then $(e, E - e)$ is a 1-separation of $P$. Hence, $|T_e| \geq 2$ for any $e \in E$ if $P$ is connected."*
  - Line 142: *"Note that if $M$ is a connected matroid on $E$ with rank function $f$, then $f(e) = 1$ and $f(E) = f(E - e)$ for any $e \in E$, and hence $|T_e| = 2$."*
- **Note**: Under Definition 1.4, a separator $I$ is nontrivial (forming a $1$-separation) only if $I \notin \{\emptyset, E\}$. When $|E| = 1$ (so $E = \{e\}$), every polymatroid and every matroid on $E$ is vacuously connected (there are no nonempty proper subsets of $E$), $E \setminus \{e\} = \emptyset$, $\alpha_e = \beta_e = f(\{e\})$, and $|T_e| = 1$. Moreover, on $|E| = 1$, a single coloop (`Matroid.freeOn {e}`) has $f(E) = 1 \neq 0 = f(E - e)$ and $|T_e| = 1$, while a single loop (`Matroid.loopyOn {e}`) has $f(\{e\}) = 0 \neq 1$ and $|T_e| = 1$. (Note that Theorem 1.7 and the Tutte corollary (Corollary 1.8) themselves remain valid when $|E| = 1$: Theorem 1.7 holds vacuously since no $j \in T_e$ satisfies $j \ge \alpha_e + 1$, and $M - e = M / e$ on $\emptyset$ is connected.)
- **Lean counterexamples & repairs ([`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean))**:
  - `Papers.arxiv_2606_22819.erratum_isOneSeparation_not_forall_sliceRange_eq_one`, `Papers.arxiv_2606_22819.erratum_sliceRange_not_forall_connected`: refutations using `1`-element connected polymatroids (`exists_connected_singleton_sliceRange_card_eq_one`).
  - `Papers.arxiv_2606_22819.erratum_matroid_sliceRange_not_forall_connected`, `Papers.arxiv_2606_22819.erratum_matroid_singleton_free_and_loopy_witness`: refutations on `Matroid.freeOn {e}` and `Matroid.loopyOn {e}`.
  - `Papers.arxiv_2606_22819.repaired_isOneSeparation_singleton`, `Papers.arxiv_2606_22819.repaired_sliceRange_card_ge_two`, `Papers.arxiv_2606_22819.repaired_ofMatroid_sliceRange_card_eq_two`, `Papers.arxiv_2606_22819.repaired_ofMatroid_rank_and_sliceRange`: sharp amended statements assuming `2 ≤ P.E.ncard` / `2 ≤ M.E.ncard`.

### 3. Section 2.2, Claim 1 (lines 339 and 343): Dual rank $f^*$ omitted on the left-hand side

- **Source text (`arXiv:2606.22819`, lines 339 and 343)**:
  > **Claim 1.** *"For any $j \in T^*_e$ and for any subset $I \subseteq E - e$, we have that $f(I) > f(I \cup e) - j$ if and only if $f(E - I - e) < f(E - I) - (f(e) - j)$."*
- **Note**: As is immediate from line 344 of the source proof—which expands the left-hand side using the definition of $f^*$—and from Claim 2, which applies Claim 1 to $f^*(I) > f^*(I \cup e) - j$, the left-hand side was typeset with $f$ in place of $f^*$. With primal $f$ on the left-hand side, the equivalence fails even on a connected $3$-element $2$-polymatroid: take $E = \{0, 1, 2\}$ with $f(\{0\}) = 2$, $f(\{1\}) = f(\{2\}) = 1$, $f(\{1, 2\}) = 2$, and $f(\{0, 1\}) = f(\{0, 2\}) = f(E) = 3$, at $e = 0$, $j = 1 \in T^*_0 = \{0, 1\}$, and $I = \{1\}$; then $f(\{1\}) = 1 \ngtr 2 = f(\{0, 1\}) - 1$, whereas $f(\{2\}) = 1 < 2 = f(\{0, 2\}) - (f(\{0\}) - 1)$.
- **Lean counterexample & repair ([`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean))**:
  - `Papers.arxiv_2606_22819.claim1Counterexample` (`claim1Counterexample_connected`, `claim1Counterexample_isKPolymatroid_two`, `claim1Counterexample_witness`).
  - `Papers.arxiv_2606_22819.erratum_claim1_disproof`, `Papers.arxiv_2606_22819.erratum_claim1_add_disproof`: formal refutations of both truncated-subtraction and subtraction-free forms with `P.rk` on the LHS.
  - `Papers.arxiv_2606_22819.repaired_claim1`, `Papers.arxiv_2606_22819.repaired_claim1_sub`: sharp repaired equivalences replacing `P.rk` by `P.dual.rk` on the LHS, proved unconditionally for all polymatroids.

### 4. Section 3, proof of Theorem 3.1 (line 429): Connected minors when $|E| = 2$

- **Source text (`arXiv:2606.22819`, line 429)**:
  > *"If $r(e') = 0$ for some $e' \in E - e$, then $r^*(E - e') = r^*(E) - 1$. Hence, $M/e$, $M^*-e$, $M-e$ and $M^*/e$ are disconnected. ... Hence, $P/e$, $P^*-e$, $P-e$ and $P^*/e$ are also disconnected."*
- **Note**: While Theorem 3.1 itself holds unconditionally for every finite matroid $M$ and $e \in E$ (and the identity $r^*(E - e') = r^*(E) - 1$ holds), the intermediate deduction that all four minors are disconnected requires $|E \setminus \{e\}| \ge 2$ (equivalently $|E| \ge 3$). When $|E| = 2$ with $E = \{e, e'\}$ and $e'$ a loop (for instance $M = \mathrm{freeOn}(\{0\}) \oplus \mathrm{loopyOn}(\{1\})$), all four minors have singleton ground set $\{e'\}$ and are therefore **connected** rather than disconnected; Theorem 3.1 still holds because all four remain equally connected. In [`Discussions.lean`](Papers/arxiv_2606_22819/Discussions.lean), the formal proof of Theorem 3.1 branches on `(M.E \ {e}).ncard ≤ 1` versus `2 ≤ (M.E \ {e}).ncard`, and `Papers.arxiv_2606_22819.exists_matroid_two_elem_loop_minors_connected` witnesses the `|E| = 2` case.
- **Lean counterexample & repair ([`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean))**:
  - `Papers.arxiv_2606_22819.proofStepCounterexample`, `Papers.arxiv_2606_22819.erratum_matroid_proof_step_counterexample`, `Papers.arxiv_2606_22819.erratum_matroid_proof_step_not_forall`: explicit `Fin 2` counterexample and general `[Nontrivial α]` disproof showing all four matroid and polymatroid minors remain connected.
  - `Papers.arxiv_2606_22819.repaired_matroid_proof_step`, `Papers.arxiv_2606_22819.repaired_matroid_dual_equal`: sharp disconnection criterion assuming `3 ≤ M.E.ncard`, and unconditional proof of Theorem 3.1 in [`Discussions.lean`](Papers/arxiv_2606_22819/Discussions.lean) (`Papers.arxiv_2606_22819.matroid_dual_minor_connected_equiv`).

## Source & Attribution

- **Title**: *Connectivity for slice-projections of connected polymatroids*
- **Author(s)**: Xiaxia Guan (Department of Mathematics, Taiyuan University of Technology) and Xian'an Jin (School of Mathematical Sciences, Xiamen University; School of Mathematics and Statistics, Qinghai Minzu University)
- **Copyright**: Copyright © 2026 the author(s), retained under the Creative Commons Attribution 4.0 International License (no explicit verbatim copyright line appears in the preprint LaTeX source).
- **Source**: [https://arxiv.org/abs/2606.22819v1](https://arxiv.org/abs/2606.22819v1) (`arXiv:2606.22819v1`, `arXiv math.CO`, Publication Date: 2026-06-22; source LaTeX file `Connectivity_for_slice-projections_of_connected_polymatroids.tex`). Note: the staged source package records `arXiv ID: 2606.22819` (`2026-06-22`) in `SOURCE_LICENSE.txt` without a separate versioned metadata manifest, corresponding to the initial `2026-06-22` arXiv preprint.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint is provided under CC BY 4.0 without warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2606.22819.lean`, `Papers/arxiv-2606.22819/*.lean`, and `Papers/arxiv-2606.22819/README.md`, together with supporting reusable polymatroid modules in `PaperLib/Combinatorics/Polymatroid/`) is an AI-generated adapted work translating the mathematical definitions, statements, and proofs of the preprint into Lean 4, with explicit scope and discrepancy notes recorded in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled-TeX scope**: Covers every formalizable definition, proposition, theorem, corollary, remark, and counterexample in the compiled LaTeX source strictly before `\end{document}` (`Connectivity_for_slice-projections_of_connected_polymatroids.tex`, lines 1–478; the `%`-commented lines 479–484 are excluded, and `Discussions.lean` gives a direct self-contained proof of non-hypergraphicality for the paper's `6`-vertex, `4`-hyperedge example via a general three-line rank-`4` obstruction theorem).
- **Discrepancy handling**: Four minor omissions/typos in the compiled preprint (two small-ground-set cardinality edge cases at $|E| \in \{1, 2\}$, one statement on deletion-duality non-commutation in Remark 1.12 of Section 1, and a missing `*` on `f^*` in Section 2.2 Claim 1) are documented with machine-checked counterexamples and sharp amended theorems in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean).

## Source-to-Module Mapping

| Source location | Mathematical content | Lean module & declarations |
|:--- |:--- |:--- |
| Sec. 1 (Def. 1.1, lines 76–89) | Finite integer polymatroids, discrete polymatroid & bases, greedy rank realization | `Polymatroid.Basic`, `Polymatroid.Bases` (`discreteSet`, `bases`, `rk_eq_sSup_bases`, `eq_of_bases_eq`) |
| Sec. 1 (Def. 1.2, lines 93–103) | Matroid embedding $P(M)$ and minor compatibility | `Polymatroid.Basic`, `Polymatroid.Bases` (`ofMatroid`, `ofMatroid_delete`, `ofMatroid_contract`, `ofMatroid_bases_iff`) |
| Sec. 1 (Def. 1.4, lines 109–116) | Connectedness, separators, $1$-separations, matroid agreement | `Polymatroid.Geometry` (`Connected`), `Polymatroid.Bases` (`ofMatroid_connected_iff`), [`Defs.lean`](Papers/arxiv_2606_22819/Defs.lean) (`IsSeparator`, `IsOneSeparation`, `not_connected_iff_exists_isOneSeparation`, `isSeparator_ofMatroid_iff`) |
| Sec. 1 (Def. 1.6, Eq. (1), lines 119–133) | $\alpha_e, \beta_e, T_e$, $B_{P^e_j}$, $B_{\widehat{P}^e_j}$, slice-projection $\widehat{P}^e_j$, $\widehat{P}^e_{\alpha_e} = P \setminus e$, $\widehat{P}^e_{\beta_e} = P / e$ | `Polymatroid.Bases` (`sliceMin`, `mem_lCompress_bases_iff`, `lCompress_eq_delete_of_sliceMin`), [`Defs.lean`](Papers/arxiv_2606_22819/Defs.lean) (`sliceAlpha`, `sliceBeta`, `sliceRange`, `sliceBases`, `projBases`, `sliceProj`, `sliceProj_bases_eq_projBases`, `sliceProj_sliceAlpha`, `sliceProj_sliceBeta`) |
| Sec. 1 (lines 136, 142) | $\lvert T_e \rvert \ge 2$ for connected $P$ and $\lvert T_e \rvert = 2$ for connected matroids (with $\lvert E \rvert \ge 2$) | [`Defs.lean`](Papers/arxiv_2606_22819/Defs.lean) (`isOneSeparation_singleton_of_sliceRange_card_eq_one`, `sliceRange_card_ge_two_of_connected`, `ofMatroid_sliceRange_card_eq_two_of_connected`), [`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean) |
| Sec. 1 (Thm. 1.7, lines 138–140) & Sec. 2.1 (lines 200–332) | At least one of $\widehat{P}^e_j, \widehat{P}^e_{j-1}$ is connected for $j \in T_e$, $j \ge \alpha_e + 1$ | [`MainTheorems.lean`](Papers/arxiv_2606_22819/MainTheorems.lean) (`Papers.arxiv_2606_22819.sliceProj_or_pred_connected`) |
| Sec. 1 (Cor. 1.8, lines 143–145) | Tutte's theorem: at least one of $M - e, M / e$ is connected | [`MainTheorems.lean`](Papers/arxiv_2606_22819/MainTheorems.lean) (`Papers.arxiv_2606_22819.tutte_matroid_connected_delete_or_contract`) |
| Sec. 1 (Eq. (2), Def. 1.9, lines 147–170) | Jowett–Mo–Whittle natural dual $P^*$, connectedness invariance, $\alpha^*_e = 0$, $\beta^*_e = \beta_e - \alpha_e$, $\lvert T^*_e \rvert = \lvert T_e \rvert$ | `Polymatroid.NaturalDual` (`dual`, `dual_connected_iff`, `delete_dual_eq_dual_contract`), [`Defs.lean`](Papers/arxiv_2606_22819/Defs.lean) (`dualSliceAlpha`, `dualSliceBeta`, `dualSliceRange`, `dualSliceAlpha_eq_zero`, `dualSliceBeta_eq`, `dualSliceRange_card_eq`) |
| Sec. 1 (Thm. 1.10, lines 171–173) & Sec. 2.2 (lines 335–400) | $(\widehat{P^*})^e_j$ connected iff $\widehat{P}^e_{f(e)-j}$ connected | [`MainTheorems.lean`](Papers/arxiv_2606_22819/MainTheorems.lean) (`Papers.arxiv_2606_22819.dual_sliceProj_connected_iff`), [`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean) |
| Sec. 1 (Cor. 1.11, lines 177–183) & Remark 1.12 (lines 185–187) | $P/e$ vs $P^*\setminus e$ and $P\setminus e$ vs $P^*/e$ equally connected; $(P/e)^* \ne P^*\setminus e$ witness vs $(P\setminus e)^* = P^*/e$ identity | [`MainTheorems.lean`](Papers/arxiv_2606_22819/MainTheorems.lean) (`contract_connected_iff_dual_delete`, `delete_connected_iff_dual_contract`, `dual_minor_connected_equiv`, `remark_dual_connected_and_minor_duality`, `exists_connected_contract_dual_ne_dual_delete`), [`Errata.lean`](Papers/arxiv_2606_22819/Errata.lean) |
| Sec. 2 (Prop. 2.1, lines 195–197) | Rank formula $f^e_j(I) = \min(f(I), f(I \cup e) - j)$ | [`Defs.lean`](Papers/arxiv_2606_22819/Defs.lean) (`Papers.arxiv_2606_22819.sliceProj_rk_of_mem_sliceRange`, `sliceProj_r_of_sliceAlpha_lt`) |
| Sec. 3 (Thm. 3.1, lines 404–440) | Matroid minor connectedness duality via polymatroids | [`Discussions.lean`](Papers/arxiv_2606_22819/Discussions.lean) (`Papers.arxiv_2606_22819.matroid_dual_minor_connected_equiv`, `matroid_contract_connected_iff_dual_delete`, `matroid_delete_connected_iff_dual_contract`) |
| Sec. 3 (lines 442–443) | Hypergraphical polymatroids: endpoint preservation and $6$-vertex, $4$-hyperedge non-hypergraphical slice-projection | `Polymatroid.Hypergraphical` (`toPolymatroid`, `IsHypergraphical`, `not_isHypergraphical_of_three_lines`), [`Discussions.lean`](Papers/arxiv_2606_22819/Discussions.lean) (`guanJinHypergraph`, `guanJinPolymatroid`, `guanJinPolymatroid_sliceProj_one_not_isHypergraphical`, `exists_hypergraphical_intermediate_sliceProj_not_isHypergraphical`) |

## Build & Verification

All modules (`Papers.arxiv_2606_22819` and its supporting `PaperLib.Combinatorics.Polymatroid.{Bases,NaturalDual,Hypergraphical}` modules) compile cleanly under Lean `v4.36.0` (`warningAsError = true`), pass `lake exe runLinter --no-build`, pass `lake exe module-system PaperLib Papers`, and pass `lake exe axioms --module` using only `[propext, Classical.choice, Quot.sound]`.
