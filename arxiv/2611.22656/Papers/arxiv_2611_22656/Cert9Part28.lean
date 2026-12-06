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
# Branch-and-Bound Length Certificate (Cert9Part28)

Verified branch-and-bound lower-bound certificate shard for $n = 9$ ($T = 44$).

## Main declarations

- `Golomb.partTree9P28`, `Golomb.partCert9_28`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

private def sub9_28_0 : BnBTree :=
  (.node 2 3 5 6 (.leaf 3 [(.u 0, 5), (.pack [(0, 1), (0, 2), (1, 2), (4, 5), (7, 8)], 1),
  (.br 3, 5), (.br 0, 8), (.br 9, 6), (.br 2, 6), (.pack [(0, 1), (0, 2), (1, 2), (3, 4),
  (4, 5), (6, 7), (7, 8)], 3), (.sym, 5)]) (.node 0 2 4 5 (.node 0 2 6 7 (.node 1 2 6 7
  (.node 0 2 6 8 (.node 0 2 2 3 (.leaf 5 [(.u 0, 5), (.br 8, 5), (.pack [(0, 1), (0, 2),
  (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)], 1), (.br 7, 5), (.br 0, 2),
  (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (6, 8), (7, 8)], 3),
  (.br 6, 8), (.sym, 5)]) (.leaf 5 [(.u 0, 5), (.br 8, 5), (.br 1, 8), (.br 7, 5), (.sym, 5),
  (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (6, 8), (7, 8)], 3),
  (.br 0, 6), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8),
  (7, 8)], 1)])) (.node 4 5 7 8 (.leaf 2 [(.u 0, 8), (.br 6, 3), (.br 0, 3), (.pack [(0, 1),
  (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)], 1), (.br 7, 5),
  (.br 8, 2), (.br 1, 6), (.br 2, 8)]) (.leaf 8 [(.u 0, 2), (.br 8, 8), (.pack [(0, 1), (0, 2),
  (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (6, 8), (7, 8)], 6), (.br 2, 2), (.br 0, 3), (.pack [
  (0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)], 1),
  (.br 7, 5), (.br 6, 9)]))) (.node 1 2 4 5 (.leaf 5 [(.br 2, 5), (.br 5, 6), (.pack [(0, 1),
  (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (6, 8), (7, 8)], 3), (.pack [(0, 1), (0, 2),
  (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)], 1), (.br 0, 5), (.br 7, 5),
  (.br 1, 8), (.sym, 3)]) (.leaf 5 [(.br 2, 5), (.br 5, 6), (.pack [(0, 1), (0, 2), (1, 2),
  (2, 3), (3, 4), (4, 5), (6, 7), (6, 8), (7, 8)], 3), (.pack [(0, 1), (0, 2), (1, 2), (2, 3),
  (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)], 1), (.br 6, 8), (.br 7, 5), (.br 0, 3),
  (.sym, 3)]))) (.node 1 2 4 5 (.leaf 2 [(.u 0, 5), (.br 4, 3), (.pack [(0, 1), (0, 2), (1, 2),
  (4, 5), (7, 8)], 1), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (6, 7),
  (6, 8), (7, 8)], 1), (.br 0, 3), (.br 6, 2), (.br 1, 3), (.sym, 2)]) (.leaf 3 [(.br 0, 5),
  (.br 4, 6), (.pack [(0, 1), (0, 2), (1, 2), (4, 5), (7, 8)], 1), (.pack [(0, 1), (0, 2),
  (1, 2), (3, 4), (4, 5), (6, 7), (7, 8)], 3), (.br 2, 9), (.br 6, 3), (.br 1, 6), (.sym, 5)])))
   (.node 2 4 5 7 (.leaf 1 [(.u 0, 1), (.pack [(0, 1), (0, 2), (1, 2), (4, 5), (7, 8)], 2),
  (.br 2, 2), (.br 1, 3), (.br 3, 2), (.br 4, 4), (.br 0, 1), (.sym, 1)]) (.node 3 4 6 7
  (.leaf 5 [(.u 0, 9), (.br 4, 10), (.br 2, 7), (.br 1, 5), (.br 0, 4), (.pack [(0, 1), (0, 2),
  (1, 2), (3, 4), (4, 5), (6, 7), (7, 8)], 6), (.br 5, 8), (.sym, 9)]) (.node 3 4 4 5 (.leaf 5 [
  (.u 0, 9), (.br 4, 5), (.pack [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8)], 6),
  (.br 1, 9), (.br 0, 8), (.br 5, 10), (.br 3, 7), (.sym, 9)]) (.node 0 2 3 4 (.node 1 2 3 4
  (.leaf 5 [(.u 0, 10), (.br 0, 1), (.pack [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (6, 7),
  (7, 8)], 6), (.br 5, 8), (.br 6, 5), (.br 8, 9), (.br 7, 10), (.sym, 9)]) (.leaf 5 [
  (.br 0, 9), (.br 1, 10), (.pack [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8)], 6),
  (.br 5, 8), (.br 6, 5), (.br 8, 9), (.br 7, 10), (.sym, 9)])) (.leaf 5 [(.u 0, 9),
  (.br 6, 10), (.br 1, 8), (.br 5, 5), (.br 0, 7), (.pack [(0, 1), (0, 2), (1, 2), (3, 4),
  (4, 5), (6, 7), (7, 8)], 6), (.br 7, 9), (.sym, 9)])))))))

private theorem hsub9_28_0 :
    checkTree 9 8 44
      [⟨2, 3, 6, 8, true⟩, ⟨4, 5, 6, 7, false⟩, ⟨0, 3, 4, 6, false⟩,
      ⟨1, 3, 4, 6, false⟩, ⟨2, 4, 5, 8, false⟩, ⟨0, 3, 5, 7, false⟩,
      ⟨1, 3, 5, 7, false⟩, ⟨0, 3, 5, 8, false⟩, ⟨5, 6, 6, 8, true⟩,
      ⟨2, 4, 4, 7, false⟩]
      sub9_28_0 = true := by
  rfl

/-- Verified certificate subtree for $n = 9$, shard 28. -/
def partTree9P28 : BnBTree :=
  sub9_28_0

/-- Proof that shard 28 of the $n = 9$ branch-and-bound tree passes `checkTree`. -/
theorem partCert9_28 :
    checkTree 9 8 44
      [⟨2, 3, 6, 8, true⟩, ⟨4, 5, 6, 7, false⟩, ⟨0, 3, 4, 6, false⟩,
      ⟨1, 3, 4, 6, false⟩, ⟨2, 4, 5, 8, false⟩, ⟨0, 3, 5, 7, false⟩,
      ⟨1, 3, 5, 7, false⟩, ⟨0, 3, 5, 8, false⟩, ⟨5, 6, 6, 8, true⟩,
      ⟨2, 4, 4, 7, false⟩]
      partTree9P28 = true := by
  exact hsub9_28_0

end Golomb
