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
# Branch-and-Bound Length Certificate (Cert9Part22)

Verified branch-and-bound lower-bound certificate shard for $n = 9$ ($T = 44$).

## Main declarations

- `Golomb.partTree9P22`, `Golomb.partCert9_22`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

private def sub9_22_0 : BnBTree :=
  (.node 2 3 6 8 (.node 2 3 5 6 (.leaf 2 [(.u 0, 3), (.pack [(0, 1), (0, 2), (1, 2), (4, 5),
  (7, 8)], 2), (.br 2, 2), (.br 3, 8), (.br 6, 4), (.pack [(0, 1), (0, 2), (1, 2), (7, 8)], 3),
  (.br 0, 8), (.sym, 3)]) (.node 0 2 6 7 (.node 1 2 6 7 (.leaf 1 [(.u 0, 2), (.pack [(0, 1),
  (0, 2), (1, 2), (2, 3), (4, 5), (6, 7), (6, 8), (7, 8)], 1), (.br 3, 1), (.br 5, 2),
  (.br 0, 1), (.br 4, 1), (.sym, 1)]) (.leaf 1 [(.br 0, 1), (.br 1, 2), (.br 5, 2), (.pack [
  (0, 1), (0, 2), (1, 2), (2, 3), (4, 5), (6, 7), (6, 8), (7, 8)], 1), (.br 4, 1), (.br 3, 1),
  (.sym, 1)])) (.node 4 5 6 7 (.node 1 4 4 7 (.leaf 4 [(.u 0, 1), (.br 3, 2), (.br 1, 2),
  (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (6, 8), (7, 8)], 3),
  (.br 0, 1), (.br 2, 3), (.br 4, 2)]) (.leaf 4 [(.u 0, 1), (.br 3, 2), (.br 0, 1), (.br 4, 2),
  (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (6, 8), (7, 8)], 3),
  (.br 5, 2), (.br 2, 1), (.sym, 2)])) (.leaf 2 [(.u 0, 5), (.br 2, 4), (.pack [(0, 1), (0, 2),
  (1, 2), (4, 5), (6, 7), (7, 8)], 3), (.br 3, 4), (.br 0, 1), (.br 4, 2), (.br 1, 4), (.sym, 5)
  ])))) (.node 0 2 6 7 (.node 0 2 2 3 (.node 1 2 2 3 (.node 1 2 6 8 (.node 4 5 6 7
  (.node 0 3 3 4 (.leaf 1 [(.u 0, 10), (.br 6, 4), (.br 1, 1), (.br 8, 8), (.br 2, 3),
  (.br 7, 7), (.br 0, 6), (.sym, 7)]) (.node 3 4 5 7 (.node 0 2 5 6 (.leaf 40 [(.u 0, 7),
  (.br 9, 1), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5),
  (4, 6), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)], 12), (.br 0, 6), (.br 1, 15),
  (.br 3, 11), (.br 10, 14), (.pack [(0, 1), (2, 3), (4, 5), (6, 7), (7, 8)], 5)]) (.leaf 14 [
  (.u 0, 3), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5),
  (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)], 1), (.pack [(0, 1),
  (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6), (5, 6), (5, 7),
  (5, 8), (6, 7), (6, 8), (7, 8)], 3), (.br 14, 3), (.br 1, 8), (.br 0, 2), (.pack [(0, 1),
  (2, 3), (4, 5), (6, 7), (6, 8), (7, 8)], 1)])) (.leaf 5 [(.u 0, 22), (.br 0, 16), (.pack [
  (0, 1), (0, 2), (1, 2), (2, 3), (4, 5), (6, 7), (6, 8), (7, 8)], 4), (.br 2, 1), (.br 8, 11),
  (.br 3, 7), (.br 1, 10), (.sym, 15)]))) (.leaf 1 [(.u 0, 12), (.br 0, 5), (.br 11, 6),
  (.br 10, 2), (.br 1, 1), (.br 6, 7), (.sym, 11)])) (.node 0 2 6 8 (.leaf 12 [(.br 0, 24),
  (.br 11, 5), (.br 6, 11), (.br 7, 7), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
  (3, 4), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)], 3), (.br 1, 21), (.pack [(0, 1),
  (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (4, 7),
  (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)], 1), (.sym, 17)]) (.node 1 2 6 7 (.leaf 14 [
  (.u 0, 24), (.br 1, 25), (.br 3, 10), (.br 11, 8), (.pack [(0, 1), (0, 2), (0, 3), (1, 2),
  (1, 3), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)], 5),
  (.br 7, 13), (.br 12, 4), (.br 0, 9)]) (.leaf 14 [(.br 5, 24), (.br 0, 40), (.br 3, 10),
  (.br 11, 8), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (4, 6),
  (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)], 5), (.br 7, 13), (.br 12, 4), (.sym, 25)]))))
  (.node 0 3 3 4 (.leaf 1 [(.br 1, 8), (.br 10, 1), (.br 6, 7), (.br 2, 11), (.br 5, 7),
  (.br 0, 5), (.sym, 8)]) (.leaf 18 [(.br 5, 7), (.br 1, 18), (.sym, 11), (.pack [(0, 1),
  (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7),
  (6, 8), (7, 8)], 7), (.br 10, 4), (.br 0, 8), (.br 2, 16)]))) (.node 1 2 6 7 (.leaf 3 [
  (.u 0, 6), (.br 9, 2), (.br 4, 4), (.br 5, 2), (.br 0, 5), (.br 3, 4), (.pack [(0, 1),
  (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (5, 7), (5, 8), (6, 7),
  (6, 8), (7, 8)], 1), (.br 1, 4)]) (.node 3 5 5 8 (.leaf 7 [(.br 1, 3), (.br 4, 10),
  (.br 0, 4), (.br 9, 5), (.br 3, 6), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
  (3, 4), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)], 3), (.br 2, 8)]) (.leaf 1 [
  (.br 4, 10), (.br 10, 6), (.br 9, 2), (.br 0, 5), (.br 3, 6), (.br 5, 12), (.br 2, 5)]))))
  (.node 1 2 4 5 (.leaf 1 [(.u 0, 15), (.br 8, 6), (.br 7, 2), (.br 0, 5), (.br 3, 7),
  (.br 1, 4), (.sym, 10)]) (.node 0 2 4 5 (.leaf 1 [(.br 0, 15), (.br 9, 6), (.br 1, 10),
  (.br 8, 2), (.br 4, 7), (.br 2, 4), (.sym, 10)]) (.leaf 2 [(.u 0, 2), (.br 3, 2), (.br 0, 1),
  (.br 8, 2), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6),
  (6, 7), (6, 8), (7, 8)], 1), (.br 4, 1), (.br 2, 1), (.sym, 1)])))))

private theorem hsub9_22_0 :
    checkTree 9 8 44
      [⟨2, 4, 5, 8, true⟩, ⟨0, 3, 5, 7, false⟩, ⟨1, 3, 5, 7, false⟩,
      ⟨0, 3, 5, 8, false⟩, ⟨5, 6, 6, 8, true⟩, ⟨2, 4, 4, 7, false⟩]
      sub9_22_0 = true := by
  rfl

/-- Verified certificate subtree for $n = 9$, shard 22. -/
def partTree9P22 : BnBTree :=
  sub9_22_0

/-- Proof that shard 22 of the $n = 9$ branch-and-bound tree passes `checkTree`. -/
theorem partCert9_22 :
    checkTree 9 8 44
      [⟨2, 4, 5, 8, true⟩, ⟨0, 3, 5, 7, false⟩, ⟨1, 3, 5, 7, false⟩,
      ⟨0, 3, 5, 8, false⟩, ⟨5, 6, 6, 8, true⟩, ⟨2, 4, 4, 7, false⟩]
      partTree9P22 = true := by
  exact hsub9_22_0

end Golomb
