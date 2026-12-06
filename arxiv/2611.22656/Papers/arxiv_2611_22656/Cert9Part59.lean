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
# Branch-and-Bound Length Certificate (Cert9Part59)

Verified branch-and-bound lower-bound certificate shard for $n = 9$ ($T = 44$).

## Main declarations

- `Golomb.partTree9P59`, `Golomb.partCert9_59`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

private def sub9_59_0 : BnBTree :=
  (.node 0 3 5 7 (.node 1 3 5 7 (.leaf 1 [(.u 0, 2), (.br 7, 4), (.br 0, 2), (.s 0 2, 1),
  (.pack [(0, 1), (0, 2), (1, 2), (3, 4), (5, 6), (6, 7), (7, 8)], 1), (.br 5, 2), (.br 2, 3)])
  (.node 3 4 6 7 (.node 3 5 5 8 (.leaf 8 [(.br 2, 3), (.br 9, 7), (.pack [(0, 1), (0, 2),
  (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)
  ], 3), (.br 3, 6), (.br 8, 7), (.br 0, 5), (.br 4, 10)]) (.leaf 17 [(.br 3, 15), (.br 9, 10),
  (.br 1, 7), (.br 2, 6), (.pack [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
  (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8),
  (6, 7), (6, 8), (7, 8)], 3), (.br 7, 10), (.br 0, 8)])) (.node 3 4 5 6 (.leaf 1 [(.br 3, 6),
  (.br 9, 7), (.br 0, 4), (.pack [(0, 1), (0, 2), (1, 2), (7, 8)], 1), (.br 2, 4), (.u 1, 4),
  (.br 1, 3), (.br 4, 6)]) (.node 0 3 3 5 (.leaf 31 [(.br 4, 27), (.br 10, 25), (.pack [(0, 1),
  (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6),
  (4, 5), (4, 6), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)], 6), (.br 9, 13),
  (.br 3, 12), (.br 0, 5), (.br 8, 9), (.br 5, 13)]) (.leaf 1 [(.br 1, 7), (.br 4, 3),
  (.br 0, 8), (.s 0 2, 6), (.br 9, 1), (.br 8, 3), (.br 5, 7)]))))) (.node 1 4 5 8 (.leaf 1 [
  (.u 0, 1), (.br 3, 6), (.s 0 2, 1), (.br 0, 1), (.br 1, 5), (.pack [(0, 1), (0, 2), (1, 2),
  (7, 8)], 2), (.br 5, 3), (.br 2, 5)]) (.node 0 4 5 8 (.node 0 1 1 2 (.node 2 4 4 6
  (.node 3 4 5 6 (.leaf 1 [(.br 6, 7), (.br 7, 8), (.br 5, 5), (.br 0, 2), (.br 4, 1),
  (.s 0 2, 6), (.br 9, 3), (.u 1, 1)]) (.leaf 3 [(.br 7, 17), (.br 3, 4), (.br 5, 15),
  (.br 0, 15), (.pack [(0, 1), (0, 2), (1, 2), (7, 8)], 7), (.br 9, 9), (.br 1, 14)]))
  (.leaf 1 [(.br 2, 10), (.br 0, 9), (.br 4, 5), (.br 9, 3), (.br 1, 4), (.br 5, 8),
  (.br 8, 3), (.sym, 8)])) (.leaf 1 [(.br 1, 11), (.br 5, 8), (.br 3, 5), (.br 8, 2),
  (.br 2, 10), (.br 0, 5), (.br 7, 3), (.br 4, 7)])) (.node 3 4 7 8 (.leaf 1 [(.br 5, 6),
  (.s 0 2, 3), (.pack [(0, 1), (0, 2), (1, 2), (3, 4), (7, 8)], 1), (.br 1, 4), (.br 4, 5),
  (.br 7, 3), (.br 0, 4)]) (.leaf 32 [(.u 0, 12), (.br 0, 9), (.pack [(0, 1), (0, 2), (0, 3),
  (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6),
  (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)], 6), (.br 5, 18), (.br 3, 14), (.pack [
  (0, 1), (0, 2), (1, 2), (3, 4), (7, 8)], 5), (.br 7, 12), (.br 4, 10)])))))

private theorem hsub9_59_0 :
    checkTree 9 8 44
      [⟨2, 3, 4, 5, true⟩, ⟨4, 5, 6, 7, true⟩, ⟨4, 5, 5, 6, true⟩,
      ⟨5, 6, 6, 7, false⟩, ⟨2, 3, 6, 8, false⟩, ⟨0, 3, 4, 6, false⟩,
      ⟨1, 3, 4, 6, false⟩, ⟨5, 6, 6, 8, false⟩, ⟨2, 4, 4, 7, false⟩]
      sub9_59_0 = true := by
  rfl

/-- Verified certificate subtree for $n = 9$, shard 59. -/
def partTree9P59 : BnBTree :=
  sub9_59_0

/-- Proof that shard 59 of the $n = 9$ branch-and-bound tree passes `checkTree`. -/
theorem partCert9_59 :
    checkTree 9 8 44
      [⟨2, 3, 4, 5, true⟩, ⟨4, 5, 6, 7, true⟩, ⟨4, 5, 5, 6, true⟩,
      ⟨5, 6, 6, 7, false⟩, ⟨2, 3, 6, 8, false⟩, ⟨0, 3, 4, 6, false⟩,
      ⟨1, 3, 4, 6, false⟩, ⟨5, 6, 6, 8, false⟩, ⟨2, 4, 4, 7, false⟩]
      partTree9P59 = true := by
  exact hsub9_59_0

end Golomb
