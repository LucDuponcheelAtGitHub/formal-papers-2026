# A note on an inequality involving the sides and medians in a triangle (`arXiv:2602.15054v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Vassilev, *A note on an inequality involving the sides and medians in a triangle* (`arXiv:2602.15054v2`, `math.GM`).

Every definition, identity, lemma, theorem, corollary, remark, counterexample, and open problem in the compiled source preprint (`mediansinequalityv2.tex`) is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. Open Problem 1 is resolved constructively both via an explicit interior point on `(2, 5, 6)` (`openProblemCevianInequality_concurrent_fails_both`, `openProblemCevianInequality_holds`) and via the `v2` Remark's Nagel splitters on the obtuse `(4, 16, 18)` triangle (`exists_splitter_openProblem_counterexample`, `openProblemCevianInequality_of_splitters`), and one minor repairable sign typo in the printed intermediate display at `mediansinequalityv2.tex:336–337` is formally addressed and repaired under `## Formalization Notes`.

## Source & Attribution

- **Title**: *A note on an inequality involving the sides and medians in a triangle*
- **Author(s)**: Peter Vassilev
- **Copyright**: Copyright © 2026 Peter Vassilev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15054 (`arXiv:2602.15054v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2602_15054` on `Affine.Triangle ℝ P` in any real inner product affine space `(V, P)`.

| File | Scope |
| :--- | :--- |
| `Papers/arxiv_2602_15054.lean` | Public entry module re-exporting all five submodules. |
| `Papers/arxiv_2602_15054/Defs.lean` | Opposite side lengths (`sideLength`), median lengths (`medianLength`), internal angle bisector feet and lengths (`angleBisectorFoot`, `angleBisectorLength`), altitudes (`Affine.Simplex.height`), `IsIsosceles`, `IsInternalCevianFamily`, Apollonius and Stewart formulas, reindexing symmetry, and Euclidean triangle realization (`exists_triangle_of_side_lengths`). |
| `Papers/arxiv_2602_15054/Medians.lean` | Sections 1–3: Kuczma–Andrica and Kee-Wai Lau inequalities, median ordering and strict triangle inequality, Lemmas 1–4, Theorem 1 (`main_median_side_ineq`), Corollary 1 (`two_var_radical_ineq`), and non-vacuity witnesses (`exists_isIsosceles_case1_triangle`, `exists_isIsosceles_case2_triangle`, `exists_scalene_ordered_triangle`). |
| `Papers/arxiv_2602_15054/AngleBisectors.lean` | Section 4: altitude analogues of Eq. (1) and Eq. (2), side-ratio inequality, Steiner–Lehmus monotonicity, Lemma 5 (`middle_side_mul_angleBisector_ge_max`), `sqrt_c_mul_lc_le_sqrt_a_mul_la`, refutation and sharp repair of the intermediate sign typo at `mediansinequalityv2.tex:336–337`, and internal angle bisector analogues of Eq. (1) and Eq. (2). |
| `Papers/arxiv_2602_15054/Splitters.lean` | Section 4 `v2` Remark: semiperimeter (`semiperimeter`), Nagel point (`nagelPoint`), perimeter-bisecting splitter feet (`splitterFoot`, identified with Mathlib excircle touchpoints `T.touchpoint {i} i`), closed-form splitter lengths (`splitterLength_eq_sqrt`), monotonicity (`splitterLength_anti_mono`), weighted-middle extremality (`middle_side_mul_splitter_ge_max`), and the `(4, 16, 18)` obtuse triangle witness (`exists_splitter_openProblem_counterexample`). |
| `Papers/arxiv_2602_15054/Cevians.lean` | Section 4: nonnegative linear combinations of medians, altitudes, and internal angle bisectors (Corollary 2), arbitrary-Cevian counterexample, and constructive resolutions of Open Problem 1 (`openProblemCevianInequality_concurrent_fails_both`, `openProblemCevianInequality_holds`, `openProblemCevianInequality_of_splitters`). |

## Correspondence with `mediansinequalityv2.tex` (`arXiv:2602.15054v2`)

| Source item (`mediansinequalityv2.tex`) | Mathematical statement | Lean declaration(s) in `Papers.arxiv_2602_15054` |
| :--- | :--- | :--- |
| Standing setup & altitude identity (Section 4, line 258) | Non-degenerate Euclidean triangle with sides $a,b,c$, medians $m_a,m_b,m_c$, altitudes $h_a,h_b,h_c$ ($a h_a = b h_b = c h_c = 2S$), and internal angle bisectors $l_a,l_b,l_c$ | `sideLength`, `medianLength`, `sideLength_mul_height_eq_two_mul_volume`, `angleBisectorFoot`, `angleBisectorLength`, `IsIsosceles`, `IsInternalCevianFamily` (`Defs.lean`) |
| Eq. (3) (Section 1, lines 45–51) | Kuczma–Andrica inequality $2a_i m_i \le a_k m_j + a_j m_k$ | `kuczma_andrica_median_ineq` (`Medians.lean`) |
| Eq. (2) (Section 1, lines 41–43) | Kee-Wai Lau's inequality $(bc - a^2) m_a + (ac - b^2) m_b + (ab - c^2) m_c \ge 0$ | `kee_wai_lau_median_ineq` (`Medians.lean`) |
| Lemma 1 (Section 2, lines 58–108) | Equality in Eq. (1) for equilateral triangles and validity of Eq. (1) for all isosceles triangles | `median_ineq_of_equilateral`, `median_ineq_of_isIsosceles`, `exists_isIsosceles_case1_triangle`, `exists_isIsosceles_case2_triangle` (`Medians.lean`) |
| Eq. (6) (Section 2, lines 111–113) | Order-reversing monotonicity $a \le b \le c \implies m_c \le m_b \le m_a$ (and strict version for $a < b < c$) | `medianLength_anti_mono`, `medianLength_strictAnti_of_lt` (`Medians.lean`) |
| Eq. (7) (Section 2, lines 114–116) | Strict triangle inequality $a + b > c$ | `sideLength_lt_add` (`Defs.lean`) |
| Eq. (8) (Section 2, lines 117–119) | Strict triangle inequality for medians $m_c + m_b > m_a$ | `medianLength_triangle` (`Medians.lean`) |
| Lemma 2 (Section 2, lines 120–136) | $(\sqrt{a}, \sqrt{b}, \sqrt{c})$ satisfy the strict triangle inequalities and form a Euclidean triangle | `sqrt_sideLengths_triangle`, `exists_triangle_sqrt_sideLengths` (`Medians.lean`) |
| Lemma 3, Eq. (9) (Section 2, lines 138–162) | For $a < b < c$, $\sqrt{bc}\, m_a + \sqrt{ac}\, m_b \ge b m_b + c m_c$ | `scalene_two_term_median_bound`, `exists_scalene_ordered_triangle` (`Medians.lean`) |
| Lemma 4 (Section 2, lines 164–197) | For $a < b < c$, $b m_b > \max(a m_a, c m_c)$ | `middle_side_mul_median_gt_max` (`Medians.lean`) |
| Theorem 1, Eq. (1) (Section 3, lines 202–245) | $(\sqrt{bc}-a)m_a + (\sqrt{ac}-b)m_b + (\sqrt{ab}-c)m_c \ge 0$ for every non-degenerate triangle | `main_median_side_ineq`, `sideLength_mul_medianLength_le` (`Medians.lean`) |
| Corollary 1 (Section 3, lines 247–252) | Two-variable radical inequality for $0 < x \le y \le 1$ with $x + y > 1$ | `two_var_radical_ineq` (`Medians.lean`) |
| Section 4 altitude Eq. (1) analogue (lines 256–260) | $(\sqrt{bc}-a)h_a + (\sqrt{ac}-b)h_b + (\sqrt{ab}-c)h_c \ge 0$ | `altitude_side_sqrt_ineq` (`AngleBisectors.lean`) |
| Section 4 side-ratio inequality (lines 261–272) | $\frac{ab}{c} + \frac{ac}{b} + \frac{bc}{a} \ge a + b + c$ | `side_ratio_sum_ge_side_sum` (`AngleBisectors.lean`) |
| Section 4 altitude Eq. (2) analogue (lines 260–263) | $(bc-a^2)h_a + (ac-b^2)h_b + (ab-c^2)h_c \ge 0$ | `altitude_side_sq_ineq` (`AngleBisectors.lean`) |
| Section 4 unlabelled Lemma 5 (lines 276–307) | For $a \le b \le c$, $b l_b \ge \max(a l_a, c l_c)$ (alongside $l_c \le l_b \le l_a$) | `middle_side_mul_angleBisector_ge_max`, `angleBisectorLength_anti_mono` (`AngleBisectors.lean`) |
| Section 4 angle-bisector Eq. (1) analogue & intermediate bound (lines 309–343) | $\sqrt{c}\,l_c \le \sqrt{a}\,l_a$ and $(\sqrt{bc}-a)l_a + (\sqrt{ac}-b)l_b + (\sqrt{ab}-c)l_c \ge 0$ (with refutation and sharp repair of the sign typo at lines 336–337) | `sqrt_c_mul_lc_le_sqrt_a_mul_la`, `angleBisector_side_sqrt_ineq`, `angleBisector_aux_lower_bound_printed_false`, `exists_counterexample_angleBisector_aux_lower_bound`, `angleBisector_aux_lower_bound_repaired` (`AngleBisectors.lean`) |
| Section 4 angle-bisector Eq. (2) analogue & ratio bound (lines 345–386) | $\frac{l_a}{l_b} \ge \frac{c+b-a}{c}$ for $a \le b \le c$, and $(bc-a^2)l_a + (ac-b^2)l_b + (ab-c^2)l_c \ge 0$ | `angleBisector_ratio_lower_bound`, `angleBisector_side_sq_ineq` (`AngleBisectors.lean`) |
| Section 4 unlabelled Corollary 2 (lines 389–399) | Nonnegative conical combinations $f_i = \alpha m_i + \beta h_i + \gamma l_i$ ($\alpha,\beta,\gamma \ge 0$) satisfy both Eq. (1) and Eq. (2) analogues | `nonneg_comb_side_sqrt_ineq`, `nonneg_comb_side_sq_ineq` (`Cevians.lean`) |
| Section 4 arbitrary-Cevian remark (lines 401–404) | Arbitrary internal Cevians can violate the analogues of Eq. (1) and Eq. (2) | `exists_arbitrary_cevian_counterexample` (`Cevians.lean`) |
| Open Problem 1 (Section 4, lines 407–423) | Existence of internal Cevians $C_a, C_b, C_c$ with $C_a \ge C_b \ge C_c$ and $b C_b \ge \max(a C_a, c C_c)$ failing $(1^*)$ or $(2^*)$ (resolved affirmatively by concurrent internal Cevians failing both) | `OpenProblemCevianInequality`, `openProblemCevianInequality_concurrent_fails_both`, `openProblemCevianInequality_holds` (`Cevians.lean`) |
| Section 4 `v2` Remark on splitters (lines 425–469) | Perimeter-bisecting Nagel splitters $n_a, n_b, n_c$ satisfy $n_a \ge n_b \ge n_c$ and $b n_b \ge \max(a n_a, c n_c)$ for $a \le b \le c$, yet fail both $(1^*)$ and $(2^*)$ (with $C > A$) on $(4, 16, 18)$ | `semiperimeter`, `nagelPoint`, `splitterFoot`, `splitterFoot_bisects_perimeter`, `splitterFoot_eq_touchpoint`, `splitterLength_eq_sqrt`, `splitterLength_anti_mono`, `middle_side_mul_splitter_ge_max`, `exists_splitter_openProblem_counterexample` (`Splitters.lean`), `openProblemCevianInequality_of_splitters` (`Cevians.lean`) |

## Formalization Notes

1. **Sign typo in intermediate Case-2 angle-bisector bound (`mediansinequalityv2.tex:336–337`, `arXiv:2602.15054v2`)**: In Case 2 ($c l_c > a l_a$, $a \le b \le c$) of the proof of $\sqrt{c}\,l_c \le \sqrt{a}\,l_a$, lines 336–337 display
   $$\frac{b+c-a}{(b+c)^2} - \frac{a+b-c}{(a+b)^2} = -\frac{1}{a+b} + \frac{1}{b+c} + \frac{c}{(a+b)^2} - \frac{a}{(b+c)^2} \ge (c-a)\left(\frac{1}{(a+b)(b+c)} + \frac{1}{(a+b)^2}\right) \ge 0.$$
   Because $-\frac{1}{a+b} + \frac{1}{b+c} = -\frac{c-a}{(a+b)(b+c)}$ carries a minus sign rather than a plus sign, the printed lower bound strictly exceeds the left-hand side for every non-degenerate triangle with $a \le b \le c$ and $a < c$ (`Papers.arxiv_2602_15054.angleBisector_aux_lower_bound_printed_false`), witnessed concretely in Case 2 ($a l_a < c l_c$) by the $(1, 2, 2)$ Euclidean triangle (`Papers.arxiv_2602_15054.exists_counterexample_angleBisector_aux_lower_bound`). Replacing the plus sign with a minus sign gives the sharp bound
   $$\frac{b+c-a}{(b+c)^2} - \frac{a+b-c}{(a+b)^2} \ge (c-a)\left(\frac{1}{(a+b)^2} - \frac{1}{(a+b)(b+c)}\right) = \frac{(c-a)^2}{(a+b)^2(b+c)} \ge 0$$
   (`Papers.arxiv_2602_15054.angleBisector_aux_lower_bound_repaired`), leaving the claimed inequality $\sqrt{c}\,l_c \le \sqrt{a}\,l_a$ (`sqrt_c_mul_lc_le_sqrt_a_mul_la`), the angle-bisector analogue of Eq. (1) (`angleBisector_side_sqrt_ineq`), and every numbered theorem, lemma, and corollary intact.

*(Minor typographic note: `mediansinequalityv2.tex:457` prints $c^2(s-s)$ for $c^2(s-c)$ in the intermediate display for $B \ge C$; since $c^2(s-c) > 0$, the printed inequality itself holds for all triangles, and `Papers.arxiv_2602_15054.side_mul_splitter_sq_sub_12` formalizes the exact identity $(b n_b)^2 - (c n_c)^2 = (c+b-2a)(c-b)s^2$ used in line 461.)*
