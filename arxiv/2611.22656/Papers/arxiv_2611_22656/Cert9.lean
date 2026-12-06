module

/- Source paper attribution (adapted work):
Esther Notik, "Golomb rulers with real marks: the real and integer optima agree up to ten marks",
arXiv:2611.22656 (v1), https://arxiv.org/abs/2611.22656v1. Copyright © 2026 Esther Notik.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranty
(CC BY 4.0 Section 5 disclaimer of warranties). This Lean 4 formalization is an AI-generated
adaptation modified from the source preprint (non-endorsement: no endorsement is implied). -/

public import Papers.arxiv_2611_22656.Cert9Part0
public import Papers.arxiv_2611_22656.Cert9Part1
public import Papers.arxiv_2611_22656.Cert9Part2
public import Papers.arxiv_2611_22656.Cert9Part3
public import Papers.arxiv_2611_22656.Cert9Part4
public import Papers.arxiv_2611_22656.Cert9Part5
public import Papers.arxiv_2611_22656.Cert9Part6
public import Papers.arxiv_2611_22656.Cert9Part7
public import Papers.arxiv_2611_22656.Cert9Part8
public import Papers.arxiv_2611_22656.Cert9Part9
public import Papers.arxiv_2611_22656.Cert9Part10
public import Papers.arxiv_2611_22656.Cert9Part11
public import Papers.arxiv_2611_22656.Cert9Part12
public import Papers.arxiv_2611_22656.Cert9Part13
public import Papers.arxiv_2611_22656.Cert9Part14
public import Papers.arxiv_2611_22656.Cert9Part15
public import Papers.arxiv_2611_22656.Cert9Part16
public import Papers.arxiv_2611_22656.Cert9Part17
public import Papers.arxiv_2611_22656.Cert9Part18
public import Papers.arxiv_2611_22656.Cert9Part19
public import Papers.arxiv_2611_22656.Cert9Part20
public import Papers.arxiv_2611_22656.Cert9Part21
public import Papers.arxiv_2611_22656.Cert9Part22
public import Papers.arxiv_2611_22656.Cert9Part23
public import Papers.arxiv_2611_22656.Cert9Part24
public import Papers.arxiv_2611_22656.Cert9Part25
public import Papers.arxiv_2611_22656.Cert9Part26
public import Papers.arxiv_2611_22656.Cert9Part27
public import Papers.arxiv_2611_22656.Cert9Part28
public import Papers.arxiv_2611_22656.Cert9Part29
public import Papers.arxiv_2611_22656.Cert9Part30
public import Papers.arxiv_2611_22656.Cert9Part31
public import Papers.arxiv_2611_22656.Cert9Part32
public import Papers.arxiv_2611_22656.Cert9Part33
public import Papers.arxiv_2611_22656.Cert9Part34
public import Papers.arxiv_2611_22656.Cert9Part35
public import Papers.arxiv_2611_22656.Cert9Part36
public import Papers.arxiv_2611_22656.Cert9Part37
public import Papers.arxiv_2611_22656.Cert9Part38
public import Papers.arxiv_2611_22656.Cert9Part39
public import Papers.arxiv_2611_22656.Cert9Part40
public import Papers.arxiv_2611_22656.Cert9Part41
public import Papers.arxiv_2611_22656.Cert9Part42
public import Papers.arxiv_2611_22656.Cert9Part43
public import Papers.arxiv_2611_22656.Cert9Part44
public import Papers.arxiv_2611_22656.Cert9Part45
public import Papers.arxiv_2611_22656.Cert9Part46
public import Papers.arxiv_2611_22656.Cert9Part47
public import Papers.arxiv_2611_22656.Cert9Part48
public import Papers.arxiv_2611_22656.Cert9Part49
public import Papers.arxiv_2611_22656.Cert9Part50
public import Papers.arxiv_2611_22656.Cert9Part51
public import Papers.arxiv_2611_22656.Cert9Part52
public import Papers.arxiv_2611_22656.Cert9Part53
public import Papers.arxiv_2611_22656.Cert9Part54
public import Papers.arxiv_2611_22656.Cert9Part55
public import Papers.arxiv_2611_22656.Cert9Part56
public import Papers.arxiv_2611_22656.Cert9Part57
public import Papers.arxiv_2611_22656.Cert9Part58
public import Papers.arxiv_2611_22656.Cert9Part59
public import Papers.arxiv_2611_22656.Cert9Part60
public import Papers.arxiv_2611_22656.Cert9Part61
public import Papers.arxiv_2611_22656.Cert9Part62
public import Papers.arxiv_2611_22656.Cert9Part63

/-!
# Branch-and-Bound Length Certificate for $n = 9$

Stitches all verified shards of the $n = 9$ ($T = 44$) lower-bound certificate.

## Main declarations

- `Golomb.fullTree9`, `Golomb.fullCert9`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

/-- Complete verified branch-and-bound lower-bound tree for $n = 9$. -/
def fullTree9 : BnBTree :=
  (.node 2 4 4 7 (.node 3 4 5 6 (.node 0 3 5 7 (.node 1 3 5 7 (.node 0 3 5 8
  (.node 1 3 5 8 (.node 5 6 6 8 partTree9P0 (.node 3 4 6 8 partTree9P1 partTree9P2))
  partTree9P3) partTree9P4) partTree9P5) partTree9P6) (.node 1 3 5 8 partTree9P7
  partTree9P8)) (.node 5 6 6 8 (.node 0 3 5 8 (.node 1 3 5 8 (.node 3 4 6 8 partTree9P9
  (.node 0 2 4 5 (.node 1 2 4 5 (.node 2 3 3 5 partTree9P10 partTree9P11) partTree9P12)
  partTree9P13)) partTree9P14) (.node 1 3 5 7 (.node 4 5 6 7 (.node 1 3 4 6 partTree9P15
  (.node 0 3 4 6 partTree9P16 (.node 4 5 6 8 partTree9P17 partTree9P18))) partTree9P19)
  (.node 0 3 5 7 (.node 0 2 4 5 partTree9P20 partTree9P21) (.node 2 4 5 8 partTree9P22
  (.node 1 3 4 6 partTree9P23 (.node 0 3 4 6 partTree9P24 (.node 4 5 6 7 (.node 1 3 3 5
  partTree9P25 (.node 3 4 6 8 partTree9P26 partTree9P27)) (.node 2 3 6 8 partTree9P28
  (.node 1 2 4 5 (.node 2 4 5 7 partTree9P29 partTree9P30) partTree9P31)))))))))
  (.node 1 3 4 6 (.node 0 2 4 5 (.node 1 2 4 5 (.node 2 4 5 8 (.node 3 4 6 7
  partTree9P32 partTree9P33) (.node 1 4 4 8 (.node 3 4 6 7 (.node 2 3 3 4 partTree9P34
  (.node 2 3 6 7 partTree9P35 partTree9P36)) partTree9P37) (.node 0 4 4 8 partTree9P38
  (.node 1 4 4 7 partTree9P39 partTree9P40)))) partTree9P41) (.node 1 3 5 7
  (.node 4 5 6 7 (.node 4 5 5 6 (.node 4 5 6 8 (.node 1 2 6 7 partTree9P42 partTree9P43)
  (.node 1 3 5 8 partTree9P44 partTree9P45)) partTree9P46) partTree9P47) partTree9P48))
  (.node 0 3 4 6 (.node 0 1 1 2 partTree9P49 (.node 1 2 7 8 partTree9P50 partTree9P51))
  (.node 2 3 6 8 partTree9P52 (.node 5 6 6 7 (.node 2 3 5 6 partTree9P53 (.node 2 3 6 7
  (.node 4 5 6 7 partTree9P54 partTree9P55) (.node 2 3 4 5 partTree9P56 (.node 4 5 6 7
  partTree9P57 partTree9P58)))) (.node 4 5 5 6 (.node 4 5 6 7 (.node 2 3 4 5
  partTree9P59 (.node 2 4 5 7 partTree9P60 partTree9P61)) partTree9P62) partTree9P63)))))))

/-- Proof that `fullTree9` passes `checkTree 9 8 44 []`. -/
theorem fullCert9 :
    checkTree 9 8 44 [] fullTree9 = true := by
  refine checkTree_node 9 8 44 2 4 4 7
    _ _ _ (by rfl) ?_ ?_
  ·
    refine checkTree_node 9 8 44 3 4 5 6
      _ _ _ (by rfl) ?_ ?_
    ·
      refine checkTree_node 9 8 44 0 3 5 7
        _ _ _ (by rfl) ?_ ?_
      ·
        refine checkTree_node 9 8 44 1 3 5 7
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 9 8 44 0 3 5 8
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 9 8 44 1 3 5 8
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 9 8 44 5 6 6 8
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert9_0
              ·
                refine checkTree_node 9 8 44 3 4 6 8
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert9_1
                ·
                  exact partCert9_2
            ·
              exact partCert9_3
          ·
            exact partCert9_4
        ·
          exact partCert9_5
      ·
        exact partCert9_6
    ·
      refine checkTree_node 9 8 44 1 3 5 8
        _ _ _ (by rfl) ?_ ?_
      ·
        exact partCert9_7
      ·
        exact partCert9_8
  ·
    refine checkTree_node 9 8 44 5 6 6 8
      _ _ _ (by rfl) ?_ ?_
    ·
      refine checkTree_node 9 8 44 0 3 5 8
        _ _ _ (by rfl) ?_ ?_
      ·
        refine checkTree_node 9 8 44 1 3 5 8
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 9 8 44 3 4 6 8
            _ _ _ (by rfl) ?_ ?_
          ·
            exact partCert9_9
          ·
            refine checkTree_node 9 8 44 0 2 4 5
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 9 8 44 1 2 4 5
                _ _ _ (by rfl) ?_ ?_
              ·
                refine checkTree_node 9 8 44 2 3 3 5
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert9_10
                ·
                  exact partCert9_11
              ·
                exact partCert9_12
            ·
              exact partCert9_13
        ·
          exact partCert9_14
      ·
        refine checkTree_node 9 8 44 1 3 5 7
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 9 8 44 4 5 6 7
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 9 8 44 1 3 4 6
              _ _ _ (by rfl) ?_ ?_
            ·
              exact partCert9_15
            ·
              refine checkTree_node 9 8 44 0 3 4 6
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert9_16
              ·
                refine checkTree_node 9 8 44 4 5 6 8
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert9_17
                ·
                  exact partCert9_18
          ·
            exact partCert9_19
        ·
          refine checkTree_node 9 8 44 0 3 5 7
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 9 8 44 0 2 4 5
              _ _ _ (by rfl) ?_ ?_
            ·
              exact partCert9_20
            ·
              exact partCert9_21
          ·
            refine checkTree_node 9 8 44 2 4 5 8
              _ _ _ (by rfl) ?_ ?_
            ·
              exact partCert9_22
            ·
              refine checkTree_node 9 8 44 1 3 4 6
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert9_23
              ·
                refine checkTree_node 9 8 44 0 3 4 6
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert9_24
                ·
                  refine checkTree_node 9 8 44 4 5 6 7
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    refine checkTree_node 9 8 44 1 3 3 5
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      exact partCert9_25
                    ·
                      refine checkTree_node 9 8 44 3 4 6 8
                        _ _ _ (by rfl) ?_ ?_
                      ·
                        exact partCert9_26
                      ·
                        exact partCert9_27
                  ·
                    refine checkTree_node 9 8 44 2 3 6 8
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      exact partCert9_28
                    ·
                      refine checkTree_node 9 8 44 1 2 4 5
                        _ _ _ (by rfl) ?_ ?_
                      ·
                        refine checkTree_node 9 8 44 2 4 5 7
                          _ _ _ (by rfl) ?_ ?_
                        ·
                          exact partCert9_29
                        ·
                          exact partCert9_30
                      ·
                        exact partCert9_31
    ·
      refine checkTree_node 9 8 44 1 3 4 6
        _ _ _ (by rfl) ?_ ?_
      ·
        refine checkTree_node 9 8 44 0 2 4 5
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 9 8 44 1 2 4 5
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 9 8 44 2 4 5 8
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 9 8 44 3 4 6 7
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert9_32
              ·
                exact partCert9_33
            ·
              refine checkTree_node 9 8 44 1 4 4 8
                _ _ _ (by rfl) ?_ ?_
              ·
                refine checkTree_node 9 8 44 3 4 6 7
                  _ _ _ (by rfl) ?_ ?_
                ·
                  refine checkTree_node 9 8 44 2 3 3 4
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert9_34
                  ·
                    refine checkTree_node 9 8 44 2 3 6 7
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      exact partCert9_35
                    ·
                      exact partCert9_36
                ·
                  exact partCert9_37
              ·
                refine checkTree_node 9 8 44 0 4 4 8
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert9_38
                ·
                  refine checkTree_node 9 8 44 1 4 4 7
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert9_39
                  ·
                    exact partCert9_40
          ·
            exact partCert9_41
        ·
          refine checkTree_node 9 8 44 1 3 5 7
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 9 8 44 4 5 6 7
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 9 8 44 4 5 5 6
                _ _ _ (by rfl) ?_ ?_
              ·
                refine checkTree_node 9 8 44 4 5 6 8
                  _ _ _ (by rfl) ?_ ?_
                ·
                  refine checkTree_node 9 8 44 1 2 6 7
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert9_42
                  ·
                    exact partCert9_43
                ·
                  refine checkTree_node 9 8 44 1 3 5 8
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert9_44
                  ·
                    exact partCert9_45
              ·
                exact partCert9_46
            ·
              exact partCert9_47
          ·
            exact partCert9_48
      ·
        refine checkTree_node 9 8 44 0 3 4 6
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 9 8 44 0 1 1 2
            _ _ _ (by rfl) ?_ ?_
          ·
            exact partCert9_49
          ·
            refine checkTree_node 9 8 44 1 2 7 8
              _ _ _ (by rfl) ?_ ?_
            ·
              exact partCert9_50
            ·
              exact partCert9_51
        ·
          refine checkTree_node 9 8 44 2 3 6 8
            _ _ _ (by rfl) ?_ ?_
          ·
            exact partCert9_52
          ·
            refine checkTree_node 9 8 44 5 6 6 7
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 9 8 44 2 3 5 6
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert9_53
              ·
                refine checkTree_node 9 8 44 2 3 6 7
                  _ _ _ (by rfl) ?_ ?_
                ·
                  refine checkTree_node 9 8 44 4 5 6 7
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert9_54
                  ·
                    exact partCert9_55
                ·
                  refine checkTree_node 9 8 44 2 3 4 5
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert9_56
                  ·
                    refine checkTree_node 9 8 44 4 5 6 7
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      exact partCert9_57
                    ·
                      exact partCert9_58
            ·
              refine checkTree_node 9 8 44 4 5 5 6
                _ _ _ (by rfl) ?_ ?_
              ·
                refine checkTree_node 9 8 44 4 5 6 7
                  _ _ _ (by rfl) ?_ ?_
                ·
                  refine checkTree_node 9 8 44 2 3 4 5
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert9_59
                  ·
                    refine checkTree_node 9 8 44 2 4 5 7
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      exact partCert9_60
                    ·
                      exact partCert9_61
                ·
                  exact partCert9_62
              ·
                exact partCert9_63

end Golomb
