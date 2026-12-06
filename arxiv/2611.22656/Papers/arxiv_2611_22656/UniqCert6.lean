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
# Branch-and-Bound Uniqueness Certificate for $n = 6$

Verified branch-and-bound uniqueness certificate establishing that every real
1-separated ruler on $n = 6$ marks of length $\le 17$ is one of the optimal
integer rulers or its mirror image.

## Main declarations

- `Golomb.uniqGoals6`, `Golomb.uniqTree6`, `Golomb.uniqCert6`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

/-- Optimal integer ruler gap lists for $n = 6$. -/
@[expose] def uniqGoals6 : List (List Nat) := [
  [1, 3, 6, 2, 5],
  [1, 3, 6, 5, 2],
  [1, 7, 3, 2, 4],
  [1, 7, 4, 2, 3]
]

private def usub6_0 : UniqTree :=
  (.node 1 2 3 5 (.node 0 2 2 4 (.node 1 2 2 4 (.node 2 3 4 5 (.node 0 1 0 0 (.node 0 1 3 4
  (.leafGt 8 [(.br 3, 2), (.br 2, 1), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5),
  (3, 4), (3, 5), (4, 5)], 3), (.br 0, 2)]) (.node 0 2 2 5 (.leafGt 2 [(.br 0, 2), (.sym, 2),
  (.br 3, 1), (.br 1, 1), (.pack [(0, 1), (2, 3), (3, 4), (4, 5)], 3)]) (.leafUniq [1, 7, 4, 2,
  3] 8000 [(.br 3, 2007), (.br 4, 4014), (.br 0, 12), (.pack [(0, 1), (0, 2), (1, 2), (2, 3),
  (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1991), (.pack [(0, 1), (2, 3), (3, 4), (4, 5)], 4006)
  ] [(.u 0, 8), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)], 8),
  (.br 2, 8), (.br 1, 8)] [[(-1), (-2), (-4), (-1), 6], [2, 4, 0, 2, (-4)], [7, 6, 4, (-1), 6],
  [(-5), (-10), (-4), 3, (-10)], [(-1), 6, 4, (-1), 6]] 8))) (.leafFarkas [(.br 0, 1), (.u 0, 1)
  ])) (.leafUniq [1, 7, 3, 2, 4] 1000 [(.pack [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4),
  (3, 5), (4, 5)], 124), (.br 3, 251), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
  (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 124), (.br 0, 250), (.pack [(0, 1), (2, 3), (3, 4),
  (4, 5)], 375)] [(.u 0, 1), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4),
  (3, 5), (4, 5)], 1), (.pack [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4),
  (3, 5), (4, 5)], 1)] [[4, 8, (-4), 0, 12], [1, 2, 1, 2, (-5)], [(-5), (-2), 3, (-2), 1], [6,
  (-4), (-2), (-4), (-6)], [(-5), (-2), 3, 6, 1]] 8)) (.leafGt 5 [(.br 0, 5), (.br 1, 4),
  (.br 2, 2), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)], 2),
  (.sym, 3)])) (.node 2 3 3 5 (.leafGt 3 [(.pack [(0, 1), (3, 4), (4, 5)], 7), (.br 2, 5),
  (.br 0, 1), (.br 1, 2), (.sym, 2)]) (.leafGt 1 [(.u 0, 7), (.br 2, 4), (.br 1, 3),
  (.br 0, 2), (.sym, 3)]))) (.node 0 2 3 5 (.node 1 2 2 3 (.node 3 4 4 5 (.leafGt 5 [
  (.br 2, 7), (.br 0, 2), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4),
  (2, 5), (3, 4), (3, 5), (4, 5)], 1), (.br 3, 6), (.sym, 5)]) (.node 2 3 4 5 (.leafGt 1 [
  (.br 3, 1), (.br 2, 5), (.br 0, 6), (.br 4, 5), (.br 1, 3)]) (.leafGt 24 [(.br 3, 9),
  (.br 0, 6), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5),
  (3, 4), (3, 5), (4, 5)], 5), (.br 4, 10), (.br 1, 2)]))) (.node 2 3 3 5 (.node 0 2 2 3
  (.leafGt 1 [(.br 1, 5), (.br 0, 4), (.u 3, 3), (.br 4, 3), (.sym, 3)]) (.leafGt 5 [(.pack [
  (0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)], 3), (.br 3, 1), (.br 0, 2)]))
  (.leafGt 16 [(.br 2, 13), (.br 0, 14), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
  (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 3), (.br 1, 12), (.sym, 6)])))
  (.node 1 2 3 4 (.node 3 4 4 5 (.node 2 3 3 4 (.leafGt 1 [(.u 0, 5), (.br 1, 3), (.br 0, 1),
  (.br 3, 4), (.br 2, 5)]) (.node 2 3 4 5 (.leafGt 1 [(.u 0, 5), (.br 1, 2), (.br 0, 3),
  (.br 4, 4), (.br 3, 5)]) (.node 0 2 2 4 (.leafGt 4 [(.u 0, 1), (.br 0, 1), (.pack [(0, 1),
  (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1),
  (.br 5, 1)]) (.leafGt 1 [(.u 0, 5), (.br 1, 3), (.br 3, 2), (.br 0, 4), (.br 4, 5)]))))
  (.node 0 2 2 3 (.node 1 2 2 3 (.node 2 3 4 5 (.leafGt 1 [(.u 0, 5), (.br 1, 5), (.br 0, 6),
  (.br 5, 4), (.br 3, 3)]) (.leafGt 28 [(.u 0, 10), (.br 0, 7), (.pack [(0, 1), (0, 2), (0, 3),
  (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 5),
  (.br 5, 2), (.br 3, 4)])) (.leafGt 19 [(.br 0, 15), (.br 1, 17), (.pack [(0, 1), (0, 2),
  (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 3),
  (.br 4, 10), (.br 3, 9)])) (.node 0 2 4 5 (.node 1 2 4 5 (.leafGt 1 [(.u 0, 6), (.br 5, 4),
  (.br 0, 6), (.br 2, 1), (.br 3, 3)]) (.node 0 1 3 4 (.leafGt 1 [(.br 3, 1), (.br 2, 6),
  (.br 5, 3), (.br 6, 7), (.br 0, 3)]) (.leafGt 1 [(.br 2, 6), (.br 0, 4), (.br 3, 1),
  (.br 1, 7), (.br 5, 3)]))) (.leafUniq [1, 3, 6, 2, 5] 27000 [(.u 0, 8985), (.pack [(0, 1),
  (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)], 5978), (.pack [(0, 1), (0, 2), (0, 3),
  (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 2980),
  (.br 0, 5996), (.br 3, 2998)] [(.pack [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4),
  (3, 5), (4, 5)], 27), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
  (3, 5), (4, 5)], 27)] [[27, 0, 0, 0, 0], [(-21), 7, (-1), (-11), 8], [18, (-15), 6, 12, 6], [
  (-21), 7, (-1), (-11), (-19)], [6, 7, (-1), 16, 8]] 27)))) (.node 0 2 3 4 (.node 1 2 4 5
  (.node 2 3 4 5 (.leafGt 1 [(.br 2, 5), (.br 1, 2), (.br 0, 1), (.br 3, 6), (.sym, 4)])
  (.leafGt 4 [(.br 2, 1), (.br 0, 1), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
  (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1), (.br 3, 1)])) (.node 3 4 4 5 (.leafGt 4 [
  (.br 0, 5), (.sym, 3), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4),
  (3, 4), (3, 5), (4, 5)], 1), (.br 1, 4), (.br 2, 4)]) (.node 0 1 1 2 (.leafGt 7 [(.pack [
  (0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)], 1), (.pack [(0, 1), (0, 2), (1, 2),
  (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)], 2), (.br 0, 1), (.br 1, 1)]) (.leafGt 4 [
  (.br 3, 4), (.br 0, 3), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4),
  (3, 4), (3, 5), (4, 5)], 1), (.br 4, 7), (.br 1, 2)])))) (.node 1 3 3 5 (.node 2 3 3 4
  (.leafUniq [1, 3, 6, 5, 2] 1000 [(.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5)
  ], 335), (.sym, 1), (.br 0, 333), (.br 2, 334), (.pack [(0, 1), (0, 2), (1, 2), (2, 3),
  (3, 4), (3, 5), (4, 5)], 332)] [(.u 0, 1)] [[(-5), (-3), 1, (-2), 4], [7, 3, (-2), 1, (-5)], [
  2, 0, 2, 2, (-1)], [2, 0, (-1), 2, (-1)], [(-5), 0, 1, (-2), 4]] 3) (.leafGt 1 [(.u 0, 7),
  (.br 0, 2), (.br 1, 3), (.br 2, 2), (.sym, 4)])) (.node 0 3 3 5 (.node 0 1 1 2 (.leafGt 4 [
  (.br 0, 1), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5)], 3), (.br 1, 1),
  (.br 3, 2), (.sym, 2)]) (.leafGt 1 [(.br 1, 7), (.br 0, 2), (.br 3, 2), (.br 2, 6), (.sym, 2)
  ])) (.node 1 3 3 4 (.node 1 2 4 5 (.node 2 3 4 5 (.leafGt 1 [(.u 0, 6), (.br 1, 2),
  (.br 0, 2), (.br 3, 5), (.br 2, 4)]) (.leafGt 1 [(.u 0, 6), (.br 0, 3), (.br 1, 2),
  (.br 5, 5), (.br 2, 4)])) (.leafGt 9 [(.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5)
  ], 2), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)
  ], 2), (.br 2, 1), (.br 0, 2)])) (.leafGt 25 [(.br 0, 7), (.pack [(0, 1), (0, 2), (1, 2),
  (2, 3), (4, 5)], 4), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
  (3, 5), (4, 5)], 6), (.sym, 5), (.pack [(0, 1), (2, 3), (4, 5)], 4)]))))))))

private theorem husub6_0 :
    checkUniqTree 6 5 17 uniqGoals6
      []
      usub6_0 = true := by
  rfl

/-- Complete verified uniqueness tree for $n = 6$. -/
def uniqTree6 : UniqTree :=
  usub6_0

/-- Proof that `uniqTree6` passes `checkUniqTree`. -/
theorem uniqCert6 :
    checkUniqTree 6 5 17 uniqGoals6 [] uniqTree6 = true := by
  exact husub6_0

end Golomb
