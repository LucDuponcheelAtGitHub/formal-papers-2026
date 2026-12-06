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
# Branch-and-Bound Length Certificate (Cert6)

Verified branch-and-bound lower-bound certificate shard for $n = 6$ ($T = 17$).

## Main declarations

- `Golomb.partTree6P0`, `Golomb.partCert6_0`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

private def sub6_0_0 : BnBTree :=
  (.node 1 2 3 5 (.node 0 2 2 4 (.node 1 2 2 4 (.node 2 3 4 5 (.leaf 4 [(.br 1, 2), (.br 0, 1),
  (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1), (.pack [
  (0, 1), (2, 3), (3, 4), (4, 5)], 2)]) (.leaf 4 [(.u 0, 1), (.pack [(0, 1), (0, 2), (0, 3),
  (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1), (.br 0, 1)])) (.leaf 5 [
  (.br 0, 5), (.br 1, 4), (.br 2, 2), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4),
  (3, 5), (4, 5)], 2), (.sym, 3)])) (.leaf 1 [(.u 0, 1), (.br 1, 2), (.br 0, 1), (.pack [
  (0, 1), (3, 4), (4, 5)], 2), (.sym, 1)])) (.node 0 2 3 5 (.node 1 2 2 3 (.node 3 4 4 5
  (.leaf 5 [(.br 2, 7), (.br 0, 2), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
  (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1), (.br 3, 6), (.sym, 5)]) (.leaf 5 [(.br 2, 2),
  (.br 1, 1), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5),
  (3, 4), (3, 5), (4, 5)], 1), (.br 3, 3), (.br 0, 1)])) (.node 2 3 3 5 (.leaf 9 [(.br 0, 3),
  (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)], 4), (.pack [(0, 1), (0, 2),
  (1, 2), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)], 1), (.br 3, 1), (.sym, 1)]) (.leaf 16 [
  (.br 2, 13), (.br 0, 14), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3),
  (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 3), (.br 1, 12), (.sym, 6)]))) (.node 1 2 3 4
  (.node 3 4 4 5 (.node 2 3 3 4 (.leaf 1 [(.u 0, 5), (.br 1, 3), (.br 0, 1), (.br 3, 4),
  (.br 2, 5)]) (.node 2 3 4 5 (.leaf 1 [(.u 0, 5), (.br 1, 2), (.br 0, 3), (.br 4, 4),
  (.br 3, 5)]) (.leaf 4 [(.u 0, 1), (.br 0, 1), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
  (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1)]))) (.node 0 2 2 3 (.node 1 2 2 3
  (.node 2 3 4 5 (.leaf 1 [(.u 0, 5), (.br 1, 5), (.br 0, 6), (.br 5, 4), (.br 3, 3)])
  (.leaf 28 [(.u 0, 10), (.br 0, 7), (.pack [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3),
  (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 5), (.br 5, 2), (.br 3, 4)]))
  (.leaf 19 [(.br 0, 15), (.br 1, 17), (.pack [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3),
  (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 3), (.br 4, 10), (.br 3, 9)]))
  (.node 0 2 4 5 (.node 1 2 4 5 (.leaf 1 [(.u 0, 6), (.br 5, 4), (.br 0, 6), (.br 2, 1),
  (.br 3, 3)]) (.leaf 7 [(.br 1, 2), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5),
  (4, 5)], 4), (.br 2, 3), (.br 0, 1), (.br 4, 1)])) (.leaf 9 [(.u 0, 3), (.pack [(0, 1),
  (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)], 2), (.pack [(0, 1), (0, 2), (0, 3), (0, 4),
  (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1), (.br 0, 2),
  (.br 3, 1)])))) (.node 0 2 3 4 (.node 1 2 4 5 (.leaf 5 [(.br 1, 6), (.br 0, 2), (.pack [
  (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1),
  (.br 2, 7), (.sym, 4)]) (.node 3 4 4 5 (.leaf 4 [(.br 0, 5), (.sym, 3), (.pack [(0, 1),
  (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)], 1), (.br 1, 4),
  (.br 2, 4)]) (.leaf 5 [(.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)], 1),
  (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)], 1),
  (.br 3, 1), (.br 0, 1)]))) (.node 1 3 3 5 (.node 2 3 3 4 (.leaf 3 [(.pack [(0, 1), (0, 2),
  (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)], 1), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4),
  (4, 5)], 1), (.br 2, 1), (.br 0, 1)]) (.leaf 1 [(.u 0, 7), (.br 0, 2), (.br 1, 3),
  (.br 2, 2), (.sym, 4)])) (.node 0 3 3 5 (.leaf 7 [(.br 0, 3), (.pack [(0, 1), (0, 2), (0, 3),
  (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)], 2), (.br 1, 4), (.sym, 2)])
  (.node 1 3 3 4 (.leaf 7 [(.u 0, 4), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
  (2, 4), (3, 4), (3, 5), (4, 5)], 2), (.br 1, 3), (.br 0, 2)]) (.leaf 25 [(.br 0, 7), (.pack [
  (0, 1), (0, 2), (1, 2), (2, 3), (4, 5)], 4), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
  (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)], 6), (.sym, 5), (.pack [(0, 1), (2, 3), (4, 5)], 4)]))
  ))))))

private theorem hsub6_0_0 :
    checkTree 6 5 17
      []
      sub6_0_0 = true := by
  rfl

/-- Verified certificate subtree for $n = 6$, shard 0. -/
def partTree6P0 : BnBTree :=
  sub6_0_0

/-- Proof that shard 0 of the $n = 6$ branch-and-bound tree passes `checkTree`. -/
theorem partCert6_0 :
    checkTree 6 5 17
      []
      partTree6P0 = true := by
  exact hsub6_0_0

/-- Complete verified branch-and-bound lower-bound tree for $n = 6$. -/
def fullTree6 : BnBTree := partTree6P0

/-- Proof that `fullTree6` passes `checkTree`. -/
theorem fullCert6 : checkTree 6 5 17 [] fullTree6 = true := partCert6_0

end Golomb
