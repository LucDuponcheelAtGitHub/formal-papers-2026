module

/- Source paper attribution (adapted work):
Esther Notik, "Golomb rulers with real marks: the real and integer optima agree up to ten marks",
arXiv:2611.22656 (v1), https://arxiv.org/abs/2611.22656v1. Copyright © 2026 Esther Notik.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranty
(CC BY 4.0 Section 5 disclaimer of warranties). This Lean 4 formalization is an AI-generated
adaptation modified from the source preprint (non-endorsement: no endorsement is implied). -/

public import Papers.arxiv_2611_22656.Cert8Part0
public import Papers.arxiv_2611_22656.Cert8Part1
public import Papers.arxiv_2611_22656.Cert8Part2
public import Papers.arxiv_2611_22656.Cert8Part3
public import Papers.arxiv_2611_22656.Cert8Part4
public import Papers.arxiv_2611_22656.Cert8Part5
public import Papers.arxiv_2611_22656.Cert8Part6
public import Papers.arxiv_2611_22656.Cert8Part7
public import Papers.arxiv_2611_22656.Cert8Part8
public import Papers.arxiv_2611_22656.Cert8Part9
public import Papers.arxiv_2611_22656.Cert8Part10
public import Papers.arxiv_2611_22656.Cert8Part11
public import Papers.arxiv_2611_22656.Cert8Part12
public import Papers.arxiv_2611_22656.Cert8Part13

/-!
# Branch-and-Bound Length Certificate for $n = 8$

Stitches all verified shards of the $n = 8$ ($T = 34$) lower-bound certificate.

## Main declarations

- `Golomb.fullTree8`, `Golomb.fullCert8`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

/-- Complete verified branch-and-bound lower-bound tree for $n = 8$. -/
def fullTree8 : BnBTree :=
  (.node 0 2 3 4 (.node 0 2 4 5 (.node 1 2 4 5 (.node 1 2 3 4 (.node 3 4 4 5
  (.node 2 4 4 7 partTree8P0 partTree8P1) (.node 2 3 3 4 (.node 2 3 4 5 partTree8P2
  partTree8P3) partTree8P4)) partTree8P5) partTree8P6) (.node 2 4 4 6 partTree8P7
  (.node 0 3 4 6 partTree8P8 partTree8P9))) (.node 1 3 3 5 partTree8P10 (.node 0 3 3 5
  partTree8P11 (.node 2 3 4 5 partTree8P12 partTree8P13))))

/-- Proof that `fullTree8` passes `checkTree 8 7 34 []`. -/
theorem fullCert8 :
    checkTree 8 7 34 [] fullTree8 = true := by
  refine checkTree_node 8 7 34 0 2 3 4
    _ _ _ (by rfl) ?_ ?_
  ·
    refine checkTree_node 8 7 34 0 2 4 5
      _ _ _ (by rfl) ?_ ?_
    ·
      refine checkTree_node 8 7 34 1 2 4 5
        _ _ _ (by rfl) ?_ ?_
      ·
        refine checkTree_node 8 7 34 1 2 3 4
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 8 7 34 3 4 4 5
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 8 7 34 2 4 4 7
              _ _ _ (by rfl) ?_ ?_
            ·
              exact partCert8_0
            ·
              exact partCert8_1
          ·
            refine checkTree_node 8 7 34 2 3 3 4
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 8 7 34 2 3 4 5
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert8_2
              ·
                exact partCert8_3
            ·
              exact partCert8_4
        ·
          exact partCert8_5
      ·
        exact partCert8_6
    ·
      refine checkTree_node 8 7 34 2 4 4 6
        _ _ _ (by rfl) ?_ ?_
      ·
        exact partCert8_7
      ·
        refine checkTree_node 8 7 34 0 3 4 6
          _ _ _ (by rfl) ?_ ?_
        ·
          exact partCert8_8
        ·
          exact partCert8_9
  ·
    refine checkTree_node 8 7 34 1 3 3 5
      _ _ _ (by rfl) ?_ ?_
    ·
      exact partCert8_10
    ·
      refine checkTree_node 8 7 34 0 3 3 5
        _ _ _ (by rfl) ?_ ?_
      ·
        exact partCert8_11
      ·
        refine checkTree_node 8 7 34 2 3 4 5
          _ _ _ (by rfl) ?_ ?_
        ·
          exact partCert8_12
        ·
          exact partCert8_13

end Golomb
