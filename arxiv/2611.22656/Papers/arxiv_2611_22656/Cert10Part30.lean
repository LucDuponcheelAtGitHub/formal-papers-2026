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
# Branch-and-Bound Length Certificate (Cert10Part30)

Verified branch-and-bound lower-bound certificate shard for $n = 10$ ($T = 55$).

## Main declarations

- `Golomb.partTree10P30`, `Golomb.partCert10_30`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

private def sub10_30_0 : BnBTree :=
  (.node 4 5 7 8 (.node 2 4 5 7 (.leaf 1 [(.u 0, 1), (.br 3, 2), (.br 2, 2), (.br 0, 1),
  (.br 1, 2), (.br 5, 1), (.br 4, 1), (.pack [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (5, 6),
  (7, 8), (7, 9), (8, 9)], 1)]) (.leaf 3 [(.u 0, 12), (.br 0, 6), (.pack [(0, 1), (4, 5),
  (7, 8), (7, 9), (8, 9)], 7), (.br 2, 12), (.br 4, 6), (.br 1, 2), (.br 5, 15), (.br 3, 6),
  (.sym, 4)])) (.node 3 4 6 7 (.node 1 4 4 8 (.node 4 6 6 7 (.leaf 3 [(.br 7, 14), (.br 0, 6),
  (.br 2, 6), (.sym, 1), (.br 1, 1), (.pack [(0, 1), (4, 5), (8, 9)], 16), (.br 5, 18),
  (.br 6, 12), (.br 4, 12)]) (.node 0 4 4 9 (.node 1 3 6 8 (.leaf 1 [(.br 7, 2), (.pack [
  (0, 1), (4, 5), (7, 8), (8, 9)], 4), (.br 1, 1), (.br 0, 2), (.br 9, 2), (.br 6, 4),
  (.br 8, 4)]) (.node 1 2 7 8 (.leaf 9 [(.br 2, 5), (.br 1, 12), (.br 7, 12), (.sym, 4),
  (.br 0, 6), (.br 10, 10), (.br 8, 6), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (4, 5), (4, 6),
  (5, 6), (6, 7), (7, 8), (7, 9), (8, 9)], 6), (.pack [(0, 1), (4, 5), (8, 9)], 8)]) (.leaf 9 [
  (.br 2, 5), (.br 0, 6), (.br 9, 12), (.br 7, 12), (.sym, 4), (.br 10, 10), (.br 8, 6),
  (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (4, 5), (4, 6), (5, 6), (6, 7), (7, 8), (7, 9), (8, 9)
  ], 6), (.pack [(0, 1), (4, 5), (8, 9)], 8)]))) (.leaf 2 [(.u 0, 9), (.br 6, 3), (.br 3, 1),
  (.br 5, 3), (.br 8, 6), (.br 0, 6), (.br 7, 2), (.pack [(0, 1), (0, 2), (1, 2), (2, 3),
  (3, 4), (4, 5), (4, 6), (5, 6), (6, 7), (7, 8), (7, 9), (8, 9)], 1), (.br 2, 3)]))) (.leaf 2 [
  (.u 0, 9), (.pack [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6), (6, 7),
  (7, 8), (7, 9), (8, 9)], 1), (.br 3, 3), (.br 6, 6), (.br 1, 1), (.br 0, 3), (.br 4, 3),
  (.br 5, 2), (.sym, 6)])) (.node 2 3 3 4 (.leaf 1 [(.u 0, 3), (.pack [(0, 1), (0, 2), (1, 2),
  (4, 5), (7, 8), (7, 9), (8, 9)], 1), (.br 2, 1), (.br 0, 2), (.br 6, 3), (.br 3, 4), (.pack [
  (0, 1), (4, 5), (7, 8), (8, 9)], 1), (.br 5, 4), (.sym, 1)]) (.leaf 1 [(.u 0, 3), (.br 2, 1),
  (.br 0, 2), (.br 6, 3), (.pack [(0, 1), (0, 2), (1, 2), (4, 5), (7, 8), (7, 9), (8, 9)], 1),
  (.br 3, 4), (.pack [(0, 1), (4, 5), (7, 8), (8, 9)], 1), (.br 1, 4), (.sym, 1)]))))

private theorem hsub10_30_0 :
    checkTree 10 9 55
      [⟨0, 2, 5, 6, false⟩, ⟨3, 5, 6, 8, false⟩, ⟨2, 3, 6, 7, false⟩,
      ⟨1, 4, 5, 9, true⟩]
      sub10_30_0 = true := by
  rfl

/-- Verified certificate subtree for $n = 10$, shard 30. -/
def partTree10P30 : BnBTree :=
  sub10_30_0

/-- Proof that shard 30 of the $n = 10$ branch-and-bound tree passes `checkTree`. -/
theorem partCert10_30 :
    checkTree 10 9 55
      [⟨0, 2, 5, 6, false⟩, ⟨3, 5, 6, 8, false⟩, ⟨2, 3, 6, 7, false⟩,
      ⟨1, 4, 5, 9, true⟩]
      partTree10P30 = true := by
  exact hsub10_30_0

end Golomb
