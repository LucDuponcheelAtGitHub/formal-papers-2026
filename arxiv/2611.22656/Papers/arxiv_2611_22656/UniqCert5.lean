module

/- Source paper attribution (adapted work):
Esther Notik, "Golomb rulers with real marks: the real and integer optima agree up to ten marks",
arXiv:2611.22656 (v1), https://arxiv.org/abs/2611.22656v1. Copyright © 2026 Esther Notik.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranty
(CC BY 4.0 Section 5 disclaimer of warranties). This Lean 4 formalization is an AI-generated
adaptation modified from the source preprint (non-endorsement: no endorsement is implied). -/

public import Papers.arxiv_2611_22656.CertDefs

/-!
# Branch-and-Bound Uniqueness Certificate for $n = 5$

Verified branch-and-bound uniqueness certificate establishing that every real
1-separated ruler on $n = 5$ marks of length $\le 11$ is one of the optimal
integer rulers or its mirror image.

## Main declarations

- `Golomb.uniqGoals5`, `Golomb.uniqTree5`, `Golomb.uniqCert5`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

/-- Optimal integer ruler gap lists for $n = 5$. -/
@[expose] def uniqGoals5 : List (List Nat) := [
  [1, 3, 5, 2],
  [2, 5, 1, 3]
]

private def usub5_0 : UniqTree :=
  (.node 0 2 2 4 (.node 1 2 2 4 (.leafUniq [2, 5, 1, 3] 1000 [(.pack [(0, 1), (2, 3), (3, 4)
  ], 3), (.br 0, 1000), (.pack [(0, 1), (2, 3), (2, 4), (3, 4)], 998), (.sym, 1)] [(.u 2, 1)] [[
  2, 0, (-1), 0], [(-1), 1, 1, 0], [(-3), 0, 2, (-1)], [2, 0, (-1), 1]] 1) (.node 0 1 2 3
  (.leafGt 21 [(.br 0, 8), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3),
  (2, 4), (3, 4)], 5), (.br 1, 4), (.sym, 2)]) (.leafGt 1 [(.br 2, 5), (.br 0, 2), (.br 1, 4),
  (.sym, 2)]))) (.node 1 2 2 3 (.node 2 3 3 4 (.leafGt 1 [(.u 0, 4), (.br 0, 2), (.br 2, 3),
  (.br 1, 4)]) (.node 1 2 3 4 (.leafGt 1 [(.u 0, 4), (.br 0, 4), (.br 3, 3), (.br 1, 2)])
  (.leafGt 10 [(.u 0, 1), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)
  ], 3), (.br 0, 4), (.br 2, 2)]))) (.node 0 2 2 3 (.node 0 1 1 2 (.leafGt 21 [(.br 1, 4),
  (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 5),
  (.br 0, 8), (.sym, 6)]) (.leafGt 1 [(.br 1, 4), (.br 0, 2), (.br 2, 5), (.sym, 1)]))
  (.leafUniq [1, 3, 5, 2] 3000 [(.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4)], 2000),
  (.sym, 1000), (.br 0, 1000), (.u 0, 1000)] [] [[0, 0, 0, 3], [1, (-1), (-1), (-4)], [1, (-1),
  2, (-1)], [0, 3, 0, 3]] 3))))

private theorem husub5_0 :
    checkUniqTree 5 4 11 uniqGoals5
      []
      usub5_0 = true := by
  rfl

/-- Complete verified uniqueness tree for $n = 5$. -/
def uniqTree5 : UniqTree :=
  usub5_0

/-- Proof that `uniqTree5` passes `checkUniqTree`. -/
theorem uniqCert5 :
    checkUniqTree 5 4 11 uniqGoals5 [] uniqTree5 = true := by
  exact husub5_0

end Golomb
