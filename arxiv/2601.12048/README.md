# Formalization of `arXiv:2601.12048`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pooneh Afsharijoo, Pedro D. González Pérez, and Hussein Mourtada,
*Partition identities associated with $A_r$-Surface singularities* (`arXiv:2601.12048`), isolated
inside `namespace Papers.arxiv_2601_12048` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source inspected: compiled LaTeX of `arXiv:2601.12048` (submitted 2026-01-17) in
`Afsharijoo_Gonzalez_Mourtada_Pune_v3.tex`, lines 1–808
(stopping strictly at `\end{document}` on line 808).

---

### 1. `Theorem \ref{RDP}` (Section 2, lines 288–290): exponent typo in $\mathrm{AHP}_{X_{r-1}}(q)$

- **Printed statement** (`Afsharijoo_Gonzalez_Mourtada_Pune_v3.tex`, lines 288–290):
  $$
  \mathrm{AHP}_{X_{r-1}}(q) = \frac{1}{1 - q^3} \prod_{i \ge 2} \frac{1}{1 - q^i}.
  $$
- **Amended statement in formalization** (`ArcHilbert.theorem_RDP`):
  $$
  \mathrm{AHP}_{X_{r-1}}(q) = \frac{1}{(1 - q)^3} \prod_{i \ge 2} \frac{1}{(1 - q^i)^2} = \frac{\mathbf{H}^2}{1 - q}.
  $$
  Indeed, lines 292 and 772–779 immediately following the display state that the series equals
  $\mathbf{H}^2 / (1 - q)$ and counts partitions in which the part $1$ may appear in $3$ colors
  while all parts $\ge 2$ may appear in $2$ colors (agreeing with Proposition 4.3 of Mourtada,
  `Jet schemes of rational double point surface singularities`, 2014).
- **Lean witness**: `Papers.arxiv_2601_12048.printed_RDP_counterexample` (`ArcHilbert.lean`)
  proves that for every field $K$ and every integer $r \ge 2$, the literal printed product
  `printedRDP_series ℤ` has $[q^1](\mathrm{printedRDP\_series}\;\mathbb{Z}) = 0$, whereas
  $[q^1]\mathrm{AHP}_{X_{r-1}}(q) = 3$, hence `AHP_series K r ≠ printedRDP_series ℤ`.

### 2. `Lemma \ref{S4i}` (Section 4, lines 679–688): $\mathcal{E}_{r-1}(n)$ and $(q)_k^{-1} - 1$ typos

- **Printed statement and proof** (`Afsharijoo_Gonzalez_Mourtada_Pune_v3.tex`, lines 679–688):
  - Line 679 refers to "partitions of type $4.a$ of $\mathcal{E}_{r-1}(n)$" (later cited on line 761
    as "Proposition \ref{S4i}"), whereas $\mathcal{E}_{r-1}(n)$ is undefined in the paper and the
    context/proof concern Type $4.a$ partitions of $\mathcal{F}_r(n)$.
  - Line 686 prints the red sub-partition generating factor as $\frac{1}{(q)_k} - 1$, whereas
    Type $4.a$ requires $\ell_r \le k - 1$ (generating factor $P_{\le k - 1} = \frac{1}{(q)_{k-1}} - 1$,
    as correctly stated for Type $3.a$ on line 647 and used on line 687 to factor out $S_{3,a}$).
- **Amended statement in formalization** (`MainTheorem.lemma_S4i`): states the identity for Type
  $4.a$ partitions in $\mathcal{F}_r(n)$, matching the conclusion $S_{4,a} = (\mathbf{G}_r - 1)S_{3,a}$.
- **Lean witness**: `Papers.arxiv_2601_12048.printed_S4i_counterexample` (`MainTheorem.lean`)
  proves that at $k = 2$, $[q^2] P_{\le 2} = 2$ while $[q^2] P_{\le 2-1} = 1$, so
  `P_le_series ℤ 2 ≠ P_le_series ℤ (2 - 1)`.

### 3. `Eq. (\ref{D})` and `Proposition \ref{m}` (Section 3, lines 445–452, 513–521): $i = r$ boundary factor

- **Printed statements**:
  - `Eq. (\ref{D})` (line 446) writes $(1 - q^{\partial_{r-i}})$ uniformly, immediately followed
    on lines 451–452 by the explicit specialization removing that factor at $i = r$.
  - `Proposition \ref{m}` (line 514) and its proof (line 520) again write $(1 - q^{\partial_{r-i}})$
    uniformly for $1 \le i \le r$; at $i = r$ there is no $\partial_0$ variable (since the condition
    $\partial_1 \ge \dots \ge \partial_{r-1} \ge 0$ omits $\partial_0$, and setting $\partial_0 = 0$
    would annihilate the sum via $1 - q^0 = 0$, whereas the true formula at $i = r$ omits the factor
    $(1 - q^{\partial_{r-i}})$ just as in lines 452 and 595).
- **Amended formulation in formalization**: `Durfee.durfeeChainSum` (`Durfee.lean`),
  `GordonIdentity.prop_m_fixed_length_genFun`, and `Durfee.hasSum_D_durfee_genFun` separate $1 \le i < r$
  (which carries $(1 - q^{\partial_{r-i}})$) from $i = r$ (which omits it, matching lines 452 and 595).

### 4. Minor notation notes (formalized cleanly without requiring statement repairs)

- **Section 1, line 193**: writes "$X_{r,\infty}$ of $X_r$" immediately after defining
  $X_{r-1} = \{h_r = 0\}$ on line 191; the formalization uniformly parameterizes $h_r = z^r - x y$
  (the $A_{r-1}$ surface singularity for $r \ge 2$) by `r : ℕ`.
- **Section 3 & 4, lines 513, 524, 635, 679, 690**: state "For the integers $n \ge 0$ ..." in
  generating-series identities $\sum_{n \in \mathbb{N}} \dots q^n = \dots$ where $n$ is the dummy
  summation index. The formalization states these as formal power-series equalities in $R\llbracket X \rrbracket$.
- **Section 3, lines 562 & 567** (`Proposition \ref{G}` proof): prose writes "$1 \le i \le r$" where
  the sum ranges over $1 \le i \le r - 1$ (confirmed by line 560 and the numerator telescope on line 567).
  `GeneratingSeries.prop_G` verifies the exact index range $1 \le i \le r - 1$.
- **Section 3, lines 465–505** (`Theorem \ref{refinement}` proof): uses `(i, d)` in
  $\mathcal{R}'_{i,d}, \mathcal{R}''_{i,d}$ while equations (501)–(504) write $b_{r,i}(m,n)$ and
  $c_{r,i}(m,n)$. `ArcHilbert.dim_R'_eq_dim_R''` formalizes the bigraded differential-ideal
  Gröbner dimension equality $\dim_K \mathcal{R}'_{n,m} = \dim_K \mathcal{R}''_{n,m}$, and
  `GordonIdentity.theorem_refinement` establishes $b_{r,i}(m,n) = c_{r,i}(m,n)$ unconditionally
  for all $r \ge 2$, $1 \le i \le r$, and $m, n \in \mathbb{N}$ via Durfee peeling and the Bailey lattice.

## Source & Attribution

- **Title**: *Partition identities associated with $A_r$-Surface singularities*
- **Author(s)**: Pooneh Afsharijoo, Pedro D. González Pérez, Hussein Mourtada
- **Copyright**: Copyright © 2026 Pooneh Afsharijoo, Pedro D. González Pérez, Hussein Mourtada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.12048 (`arXiv:2601.12048v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional vs. conditional results**:
  - **Open conjecture**: `Conjecture \ref{conj}` ($\mathrm{in}_{\mathrm{wrevlex}}(\mathfrak{a}) =
    J_r$ over a field $K$ of characteristic zero and $r \ge 2$) is an open conjecture modeled as
    the `Prop` predicate `Conj_InitialIdeal K r` (`ArcHilbert.lean`, encoding `CharZero K` and
    `2 ≤ r`), with conditional consequences `conj_implies_AHP_eq_F_r` and
    `conj_implies_F_r_series_eq` (taking `[CharZero K]` and `2 ≤ r`).
  - **Unconditional main theorems**: Gordon's identities (`gordon_identity`, `gordon_genFun`),
    the fixed-length refinement theorem (`theorem_refinement`, `prop_m_fixed_length_genFun`), all
    Section 3–4 generating-series identities, the main $3$-colored partition identity
    (`theorem_main`, `theorem_th_frn`), the arc-space differential-ideal and monomial-ideal
    correspondences (`map_factorialRescale_span_H_poly_eq_differentialSpan`,
    `monomial_notMem_ideal_J_iff_inF`), the repaired arc Hilbert–Poincaré series of $A_{r-1}$
    (`theorem_RDP`), and the direct series equality `F_r_series_eq_AHP` are all proved
    unconditionally under standard Lean axioms.
  - **Theorem `\ref{refinement}` proof route**: the bigraded differential-ideal Gröbner
    dimension equality $\dim_K \mathcal{R}'_{n,m} = \dim_K \mathcal{R}''_{n,m}$ is proved in
    `ArcHilbert.lean` (`initialIdeal_order1_eq_wrevlex1`, `initialIdeal_order2_eq_wlex1`,
    `dim_R'_eq_dim_R`, `dim_R''_eq_dim_R`, `dim_R'_eq_dim_R''`), while the combinatorial equality
    `b_card r i m n = c_card r i m n` (`theorem_refinement`) is proved unconditionally via
    bijective Durfee peeling (`d_fixed_length_genFun`) and the $k$-fold Agarwal–Andrews–Bressoud
    Bailey lattice (`agFixedSeries_succ_sub`), avoiding unformalized cited Gröbner bases `[BMS]`
    and `[PE]`.
- **Compiled source scope & statement discrepancies**: Compiled TeX in
  `Afsharijoo_Gonzalez_Mourtada_Pune_v3.tex` (`arXiv:2601.12048`,
  submitted 2026-01-17) terminates at `\end{document}` on line 808 (trailing draft notes after line
  808 and `%`-commented blocks are excluded). Three minor printed formula discrepancies are
  repaired in the Lean statements and documented with explicit counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2601_12048.lean` | Umbrella export importing all 10 submodules |
| `Papers/arxiv_2601_12048/Basic.lean` | Partitions, $\mathcal{B}_{r,i}$, $\mathcal{A}_{r,i}$, Durfee/Afsharijoo steps $\mathcal{D}_{r,i}=\mathcal{C}_{r,i}$, $\mathcal{G}_{r,\ell}$, $3$-colored partitions, $\mathcal{F}_r$ (Sec. 1 & Sec. 2 equivalence), formal $q$-series |
| `Papers/arxiv_2601_12048/PartitionShifts.lean` | Part-shift bijections and bivariate Andrews–Gordon recurrence for $b_{r,i}(m,n)$ |
| `Papers/arxiv_2601_12048/Gordon.lean` | Boundary shift identity $c_{r,1}(m,n) = c_{r,r}(m,n-m)$ |
| `Papers/arxiv_2601_12048/Durfee.lean` | Rectangle/length generating series (`\ref{red1}`), Durfee peeling (`d_fixed_length_genFun`), and Eq. (`\ref{D}`) (`eq_D_durfee_genFun`) |
| `Papers/arxiv_2601_12048/GordonIdentity.lean` | `agFixedSeries` Bailey-lattice recurrence, `theorem_refinement`, `prop_m_fixed_length_genFun`, and Gordon's `gordon_identity` (`\ref{Gordon}`) |
| `Papers/arxiv_2601_12048/ArcSpace.lean` | $h_r = z^r - xy$, Du Val bridge, factorial rescaling to differential ideal, centered arc ideal $\mathfrak{a}$, ideals $I_r, J_r$, and monomial–$\mathcal{F}_r$ bijection |
| `Papers/arxiv_2601_12048/ArcHilbert.lean` | `wrevlexOrder`, Hilbert series of $\mathcal{S}/J_r$ and $\mathcal{G}_{r,\ell}$, `Conj_InitialIdeal`, bigraded Gröbner skeleton, and repaired `theorem_RDP` + `printed_RDP_counterexample` |
| `Papers/arxiv_2601_12048/GeneratingSeries.lean` | Section 3 identities: `lemma_black`, `hasSum_lemma_H`, `lemma_red2`, `prop_G`, `remark_lamdag`, `hasSum_lemma_X` |
| `Papers/arxiv_2601_12048/TypeSeries.lean` | Section 2 & 4 type series: `type1_genFun`, `type2_genFun`, `type3a_genFun`, `type3b_genFun`, `lemma_S3` |
| `Papers/arxiv_2601_12048/MainTheorem.lean` | Repaired `lemma_S4i` + `printed_S4i_counterexample`, `prop_S4ii`, `remark_S3b_unneeded`, `theorem_main`, `theorem_th_frn`, `F_r_series_eq_AHP` |
