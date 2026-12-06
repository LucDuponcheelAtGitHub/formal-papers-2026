module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v2), https://arxiv.org/abs/2610.02681v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RatySudakovTomon

/-!
# Introductory Literature Background: Räty–Sudakov–Tomon Positive Discrepancy Regimes

Formalizes the introductory three-regime positive-discrepancy theorem of Räty, Sudakov, and Tomon
quoted in Section 1 of Leyou Xu and Bo Zhou, *Positive discrepancy of graphs far from Turán
graphs* (`arXiv:2610.02681v2`, `turan_discrepancy-2.tex` L99–109, citing Theorem 1.2 of E. Räty,
B. Sudakov, and I. Tomon, *Trans. Amer. Math. Soc.* 379 (2026), 2111–2140), together with the
genuine-carrier counterexample refuting the literal sparse branch when the lower bound
$1 \le d$ on average degree is omitted and the balanced bipartite Turán sharpness witness at
$\varepsilon = 0$.

## Main declarations

- `Papers.arxiv_2610_02681.intro_raty_sudakov_tomon_discrepancy`: the repaired three-regime
  lower bound on `SimpleGraph.positiveDiscrepancy` in terms of `SimpleGraph.averageDegree`
  (proved under standard Lean axioms via `PaperLib.Combinatorics.SimpleGraph.RatySudakovTomon`).
- `Papers.arxiv_2610_02681.intro_raty_sudakov_tomon_omitted_lower_bound_counterexample`:
  compiling counterexample on `SimpleGraph (Fin n)` (`n ≥ max N 3`) with positive average degree
  `0 < G.averageDegree ≤ n ^ (2/3)` violating `c * d ^ (1/2) * n ≤ G.positiveDiscrepancy` when
  `1 ≤ G.averageDegree` is omitted, proved under standard Lean axioms.
- `Papers.arxiv_2610_02681.not_intro_raty_sudakov_tomon_without_one_le`: refutation of the
  unrestricted sparse-regime quantifier prefix without `1 ≤ G.averageDegree`, proved under
  standard Lean axioms.
- `Papers.arxiv_2610_02681.intro_turan_bipartite_linear_positiveDiscrepancy`: linear $O(n)$
  positive discrepancy of the balanced bipartite Turán graph `SimpleGraph.turanGraph (2 * m) 2`
  at average degree `m = (2 * m) / 2` (illustrating `turan_discrepancy-2.tex` L111 and necessity
  of `0 < ε` in the third regime), proved under standard Lean axioms.

## Source correspondence

- `turan_discrepancy-2.tex`, L99–109 (unnumbered introductory
  `\begin{thm}\cite[Theorem 1.2]{RST}`): `intro_raty_sudakov_tomon_discrepancy`,
  `intro_raty_sudakov_tomon_omitted_lower_bound_counterexample`,
  `not_intro_raty_sudakov_tomon_without_one_le`.
- `turan_discrepancy-2.tex`, L111 (linear $O(n)$ positive
  discrepancy of Turán graphs motivating Conjecture 1):
  `intro_turan_bipartite_linear_positiveDiscrepancy`.

## Formalization notes

In `arXiv:2610.02681v2` (`turan_discrepancy-2.tex`, L99–109), the introductory quotation of
Räty–Sudakov–Tomon (2026), Theorem 1.2 writes the first piecewise branch as `d ≤ n ^ (2/3)`
without the hypothesis `1 ≤ d` present in the cited source. Without `1 ≤ d`, a graph on `n`
vertices with a single edge has average degree `d = 2 / n > 0` and positive discrepancy
`1 - 1 / n.choose 2 ≤ 1`, while `c * d ^ (1/2) * n = c * √2 * √n → ∞` as `n → ∞`. This statement
discrepancy is witnessed under standard Lean axioms by
`intro_raty_sudakov_tomon_omitted_lower_bound_counterexample` and
`not_intro_raty_sudakov_tomon_without_one_le`, and repaired by restoring `1 ≤ G.averageDegree` in
`intro_raty_sudakov_tomon_discrepancy`.
-/

public section

namespace Papers.arxiv_2610_02681

universe u

/-- **Three-regime positive discrepancy lower bound of Räty, Sudakov, and Tomon** (repaired with
`1 ≤ G.averageDegree` in the sparse branch): there exists an absolute constant `c > 0`, and for
every `ε ∈ (0, 1/2)` there exist `c₁ > 0` and `N ≥ 2`, such that every finite simple graph `G` on
`n = Fintype.card V ≥ N` vertices with average degree `d = G.averageDegree` satisfies:
1. `c * d ^ (1/2) * n ≤ G.positiveDiscrepancy` when `1 ≤ d ≤ n ^ (2/3)`,
2. `c * n ^ 2 / d ≤ G.positiveDiscrepancy` when `n ^ (2/3) ≤ d ≤ n ^ (4/5)`, and
3. `c₁ * (d ^ (1/4) * n) / log n ≤ G.positiveDiscrepancy` when `n ^ (4/5) ≤ d ≤ (1/2 - ε) * n`. -/
theorem intro_raty_sudakov_tomon_discrepancy :
    ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N : ℕ, 2 ≤ N ∧
          ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            N ≤ Fintype.card V →
            ((1 ≤ G.averageDegree ∧
                G.averageDegree ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) →
                c * G.averageDegree ^ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ≤
                  G.positiveDiscrepancy) ∧
             ((Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤ G.averageDegree ∧
                G.averageDegree ≤ (Fintype.card V : ℝ) ^ (4 / 5 : ℝ) →
                c * (Fintype.card V : ℝ) ^ 2 / G.averageDegree ≤
                  G.positiveDiscrepancy) ∧
             ((Fintype.card V : ℝ) ^ (4 / 5 : ℝ) ≤ G.averageDegree ∧
                G.averageDegree ≤ (1 / 2 - ε) * (Fintype.card V : ℝ) →
                c₁ * (G.averageDegree ^ (1 / 4 : ℝ) * (Fintype.card V : ℝ)) /
                  Real.log (Fintype.card V : ℝ) ≤ G.positiveDiscrepancy)) :=
  SimpleGraph.raty_sudakov_tomon_discrepancy.{u}

/-- **Genuine-carrier counterexample to omitting `1 ≤ G.averageDegree` in the sparse branch**:
for every `c > 0` and every threshold `N : ℕ`, there exist `n ≥ max N 3` and a finite simple
graph `G : SimpleGraph (Fin n)` with positive average degree `0 < G.averageDegree ≤ n ^ (2/3)`
such that `G.positiveDiscrepancy < c * G.averageDegree ^ (1/2) * n`. -/
theorem intro_raty_sudakov_tomon_omitted_lower_bound_counterexample
    {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      max N 3 ≤ n ∧ 0 < G.averageDegree ∧ G.averageDegree ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧
        G.positiveDiscrepancy < c * G.averageDegree ^ (1 / 2 : ℝ) * (n : ℝ) :=
  SimpleGraph.exists_counterexample_without_one_le_averageDegree hc N

/-- **Refutation of the unrestricted sparse branch without `1 ≤ G.averageDegree`**: no positive
constant `c > 0` and threshold `N : ℕ` can satisfy `c * G.averageDegree ^ (1/2) * n ≤
G.positiveDiscrepancy` for all graphs `G` on `n ≥ N` vertices with positive average degree
`0 < G.averageDegree ≤ n ^ (2/3)`. -/
theorem not_intro_raty_sudakov_tomon_without_one_le :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (n : ℕ), N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        0 < G.averageDegree →
        G.averageDegree ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
        c * G.averageDegree ^ (1 / 2 : ℝ) * (n : ℝ) ≤ G.positiveDiscrepancy := by
  rintro ⟨c, hc, N, hbound⟩
  obtain ⟨n, G, _, hn, hpos, hle, hlt⟩ :=
    intro_raty_sudakov_tomon_omitted_lower_bound_counterexample hc N
  exact (not_le_of_gt hlt) (hbound n ((le_max_left N 3).trans hn) G hpos hle)

/-- **Linear $O(n)$ positive discrepancy of balanced bipartite Turán graphs**: for every `1 ≤ m`,
`SimpleGraph.turanGraph (2 * m) 2` on `2 * m` vertices has average degree `m` (`= (2 * m) / 2`)
and positive discrepancy at most `m / 2` (`= (1/4) * (2 * m)`), confirming both linear $O(n)$
positive discrepancy on Turán graphs and necessity of `0 < ε` in the third regime. -/
theorem intro_turan_bipartite_linear_positiveDiscrepancy {m : ℕ} (hm : 1 ≤ m) :
    (SimpleGraph.turanGraph (2 * m) 2).averageDegree = (m : ℝ) ∧
      (SimpleGraph.turanGraph (2 * m) 2).positiveDiscrepancy ≤ (m : ℝ) / 2 :=
  ⟨SimpleGraph.averageDegree_turanGraph_two_mul_two hm,
    SimpleGraph.positiveDiscrepancy_turanGraph_two_mul_two_le hm⟩

end Papers.arxiv_2610_02681
