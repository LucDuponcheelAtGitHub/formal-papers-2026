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
# Branch-and-Bound Length Certificate (Cert5)

Verified branch-and-bound lower-bound certificate shard for $n = 5$ ($T = 11$).

## Main declarations

- `Golomb.partTree5P0`, `Golomb.partCert5_0`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

private def sub5_0_0 : BnBTree :=
  (.node 0 2 2 4 (.node 1 2 2 4 (.leaf 2 [(.br 0, 2), (.u 2, 1), (.pack [(0, 1), (2, 3), (3, 4)
  ], 3), (.sym, 1)]) (.leaf 5 [(.br 1, 4), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
  (1, 4), (2, 3), (2, 4), (3, 4)], 1), (.br 0, 4), (.sym, 2)])) (.node 1 2 2 3 (.node 2 3 3 4
  (.leaf 1 [(.u 0, 4), (.br 0, 2), (.br 2, 3), (.br 1, 4)]) (.leaf 7 [(.u 0, 2), (.pack [
  (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)], 2), (.br 2, 1), (.br 0, 2)]))
   (.node 0 2 2 3 (.leaf 5 [(.br 0, 4), (.pack [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4),
  (2, 3), (2, 4), (3, 4)], 1), (.br 1, 4), (.sym, 2)]) (.leaf 3 [(.u 0, 1), (.pack [(0, 1),
  (0, 2), (1, 2), (2, 3), (3, 4)], 2), (.br 0, 1), (.sym, 1)]))))

private theorem hsub5_0_0 :
    checkTree 5 4 11
      []
      sub5_0_0 = true := by
  rfl

/-- Verified certificate subtree for $n = 5$, shard 0. -/
def partTree5P0 : BnBTree :=
  sub5_0_0

/-- Proof that shard 0 of the $n = 5$ branch-and-bound tree passes `checkTree`. -/
theorem partCert5_0 :
    checkTree 5 4 11
      []
      partTree5P0 = true := by
  exact hsub5_0_0

/-- Complete verified branch-and-bound lower-bound tree for $n = 5$. -/
def fullTree5 : BnBTree := partTree5P0

/-- Proof that `fullTree5` passes `checkTree`. -/
theorem fullCert5 : checkTree 5 4 11 [] fullTree5 = true := partCert5_0

end Golomb
