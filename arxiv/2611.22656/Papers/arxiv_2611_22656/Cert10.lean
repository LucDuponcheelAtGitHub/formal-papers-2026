module

/- Source paper attribution (adapted work):
Esther Notik, "Golomb rulers with real marks: the real and integer optima agree up to ten marks",
arXiv:2611.22656 (v1), https://arxiv.org/abs/2611.22656v1. Copyright © 2026 Esther Notik.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranty
(CC BY 4.0 Section 5 disclaimer of warranties). This Lean 4 formalization is an AI-generated
adaptation modified from the source preprint (non-endorsement: no endorsement is implied). -/

public import Papers.arxiv_2611_22656.Cert10Part0
public import Papers.arxiv_2611_22656.Cert10Part1
public import Papers.arxiv_2611_22656.Cert10Part2
public import Papers.arxiv_2611_22656.Cert10Part3
public import Papers.arxiv_2611_22656.Cert10Part4
public import Papers.arxiv_2611_22656.Cert10Part5
public import Papers.arxiv_2611_22656.Cert10Part6
public import Papers.arxiv_2611_22656.Cert10Part7
public import Papers.arxiv_2611_22656.Cert10Part8
public import Papers.arxiv_2611_22656.Cert10Part9
public import Papers.arxiv_2611_22656.Cert10Part10
public import Papers.arxiv_2611_22656.Cert10Part11
public import Papers.arxiv_2611_22656.Cert10Part12
public import Papers.arxiv_2611_22656.Cert10Part13
public import Papers.arxiv_2611_22656.Cert10Part14
public import Papers.arxiv_2611_22656.Cert10Part15
public import Papers.arxiv_2611_22656.Cert10Part16
public import Papers.arxiv_2611_22656.Cert10Part17
public import Papers.arxiv_2611_22656.Cert10Part18
public import Papers.arxiv_2611_22656.Cert10Part19
public import Papers.arxiv_2611_22656.Cert10Part20
public import Papers.arxiv_2611_22656.Cert10Part21
public import Papers.arxiv_2611_22656.Cert10Part22
public import Papers.arxiv_2611_22656.Cert10Part23
public import Papers.arxiv_2611_22656.Cert10Part24
public import Papers.arxiv_2611_22656.Cert10Part25
public import Papers.arxiv_2611_22656.Cert10Part26
public import Papers.arxiv_2611_22656.Cert10Part27
public import Papers.arxiv_2611_22656.Cert10Part28
public import Papers.arxiv_2611_22656.Cert10Part29
public import Papers.arxiv_2611_22656.Cert10Part30
public import Papers.arxiv_2611_22656.Cert10Part31
public import Papers.arxiv_2611_22656.Cert10Part32
public import Papers.arxiv_2611_22656.Cert10Part33
public import Papers.arxiv_2611_22656.Cert10Part34
public import Papers.arxiv_2611_22656.Cert10Part35
public import Papers.arxiv_2611_22656.Cert10Part36
public import Papers.arxiv_2611_22656.Cert10Part37
public import Papers.arxiv_2611_22656.Cert10Part38
public import Papers.arxiv_2611_22656.Cert10Part39
public import Papers.arxiv_2611_22656.Cert10Part40
public import Papers.arxiv_2611_22656.Cert10Part41
public import Papers.arxiv_2611_22656.Cert10Part42
public import Papers.arxiv_2611_22656.Cert10Part43
public import Papers.arxiv_2611_22656.Cert10Part44
public import Papers.arxiv_2611_22656.Cert10Part45
public import Papers.arxiv_2611_22656.Cert10Part46
public import Papers.arxiv_2611_22656.Cert10Part47
public import Papers.arxiv_2611_22656.Cert10Part48
public import Papers.arxiv_2611_22656.Cert10Part49
public import Papers.arxiv_2611_22656.Cert10Part50
public import Papers.arxiv_2611_22656.Cert10Part51
public import Papers.arxiv_2611_22656.Cert10Part52
public import Papers.arxiv_2611_22656.Cert10Part53
public import Papers.arxiv_2611_22656.Cert10Part54
public import Papers.arxiv_2611_22656.Cert10Part55
public import Papers.arxiv_2611_22656.Cert10Part56
public import Papers.arxiv_2611_22656.Cert10Part57
public import Papers.arxiv_2611_22656.Cert10Part58
public import Papers.arxiv_2611_22656.Cert10Part59
public import Papers.arxiv_2611_22656.Cert10Part60
public import Papers.arxiv_2611_22656.Cert10Part61
public import Papers.arxiv_2611_22656.Cert10Part62
public import Papers.arxiv_2611_22656.Cert10Part63
public import Papers.arxiv_2611_22656.Cert10Part64

/-!
# Branch-and-Bound Length Certificate for $n = 10$

Stitches all verified shards of the $n = 10$ ($T = 55$) lower-bound certificate.

## Main declarations

- `Golomb.fullTree10`, `Golomb.fullCert10`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Golomb

/-- Complete verified branch-and-bound lower-bound tree for $n = 10$. -/
def fullTree10 : BnBTree :=
  (.node 1 4 5 9 (.node 2 3 6 7 (.node 3 5 6 8 (.node 0 3 5 7 (.node 1 3 5 7
  (.node 6 7 7 9 (.node 2 3 6 8 partTree10P0 (.node 5 6 6 7 partTree10P1 partTree10P2))
  (.node 2 3 6 8 (.node 6 7 7 8 partTree10P3 partTree10P4) (.node 5 6 7 9 partTree10P5
  (.node 5 6 6 7 partTree10P6 partTree10P7)))) partTree10P8) partTree10P9)
  (.node 2 4 5 7 (.node 1 2 7 9 partTree10P10 (.node 0 2 7 9 partTree10P11
  (.node 1 2 7 8 partTree10P12 (.node 1 3 5 7 (.node 0 2 7 8 partTree10P13
  (.node 3 4 7 9 partTree10P14 (.node 6 7 7 9 partTree10P15 (.node 3 4 6 7 partTree10P16
  partTree10P17)))) partTree10P18)))) partTree10P19)) (.node 3 5 6 8 (.node 0 2 5 6
  (.node 1 2 5 6 (.node 2 4 6 9 (.node 1 3 6 8 partTree10P20 partTree10P21)
  (.node 2 3 4 5 partTree10P22 (.node 4 6 6 7 (.node 3 5 6 9 partTree10P23 partTree10P24)
  partTree10P25))) partTree10P26) partTree10P27) (.node 0 2 5 6 (.node 0 2 3 4
  partTree10P28 partTree10P29) partTree10P30))) (.node 0 4 5 9 (.node 3 5 6 8
  partTree10P31 partTree10P32) (.node 1 4 5 8 (.node 4 6 6 8 (.node 1 2 4 5
  (.node 2 5 5 8 partTree10P33 partTree10P34) partTree10P35) (.node 1 4 4 7
  (.node 4 5 7 8 partTree10P36 partTree10P37) partTree10P38)) (.node 0 4 5 8
  (.node 0 2 4 5 partTree10P39 partTree10P40) (.node 0 2 7 9 (.node 1 2 7 9
  (.node 4 5 7 9 (.node 1 2 4 5 partTree10P41 partTree10P42) (.node 3 5 6 7
  partTree10P43 partTree10P44)) partTree10P45) (.node 1 2 7 8 (.node 1 3 4 6
  partTree10P46 partTree10P47) (.node 0 2 7 8 partTree10P48 (.node 2 4 5 7
  (.node 3 4 7 9 partTree10P49 (.node 5 6 7 9 partTree10P50 (.node 3 4 5 6
  (.node 5 6 7 8 partTree10P51 (.node 3 6 6 9 partTree10P52 partTree10P53))
  (.node 3 4 7 8 partTree10P54 (.node 2 4 6 9 partTree10P55 partTree10P56)))))
  (.node 0 3 4 6 (.node 1 3 4 6 (.node 1 5 5 9 partTree10P57 partTree10P58)
  partTree10P59) (.node 2 4 6 8 (.node 2 5 5 8 partTree10P60 (.node 4 6 6 8
  partTree10P61 partTree10P62)) (.node 2 3 3 4 partTree10P63 partTree10P64)))))))))))

/-- Proof that `fullTree10` passes `checkTree 10 9 55 []`. -/
theorem fullCert10 :
    checkTree 10 9 55 [] fullTree10 = true := by
  refine checkTree_node 10 9 55 1 4 5 9
    _ _ _ (by rfl) ?_ ?_
  ·
    refine checkTree_node 10 9 55 2 3 6 7
      _ _ _ (by rfl) ?_ ?_
    ·
      refine checkTree_node 10 9 55 3 5 6 8
        _ _ _ (by rfl) ?_ ?_
      ·
        refine checkTree_node 10 9 55 0 3 5 7
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 10 9 55 1 3 5 7
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 10 9 55 6 7 7 9
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 10 9 55 2 3 6 8
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert10_0
              ·
                refine checkTree_node 10 9 55 5 6 6 7
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert10_1
                ·
                  exact partCert10_2
            ·
              refine checkTree_node 10 9 55 2 3 6 8
                _ _ _ (by rfl) ?_ ?_
              ·
                refine checkTree_node 10 9 55 6 7 7 8
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert10_3
                ·
                  exact partCert10_4
              ·
                refine checkTree_node 10 9 55 5 6 7 9
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert10_5
                ·
                  refine checkTree_node 10 9 55 5 6 6 7
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert10_6
                  ·
                    exact partCert10_7
          ·
            exact partCert10_8
        ·
          exact partCert10_9
      ·
        refine checkTree_node 10 9 55 2 4 5 7
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 10 9 55 1 2 7 9
            _ _ _ (by rfl) ?_ ?_
          ·
            exact partCert10_10
          ·
            refine checkTree_node 10 9 55 0 2 7 9
              _ _ _ (by rfl) ?_ ?_
            ·
              exact partCert10_11
            ·
              refine checkTree_node 10 9 55 1 2 7 8
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert10_12
              ·
                refine checkTree_node 10 9 55 1 3 5 7
                  _ _ _ (by rfl) ?_ ?_
                ·
                  refine checkTree_node 10 9 55 0 2 7 8
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert10_13
                  ·
                    refine checkTree_node 10 9 55 3 4 7 9
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      exact partCert10_14
                    ·
                      refine checkTree_node 10 9 55 6 7 7 9
                        _ _ _ (by rfl) ?_ ?_
                      ·
                        exact partCert10_15
                      ·
                        refine checkTree_node 10 9 55 3 4 6 7
                          _ _ _ (by rfl) ?_ ?_
                        ·
                          exact partCert10_16
                        ·
                          exact partCert10_17
                ·
                  exact partCert10_18
        ·
          exact partCert10_19
    ·
      refine checkTree_node 10 9 55 3 5 6 8
        _ _ _ (by rfl) ?_ ?_
      ·
        refine checkTree_node 10 9 55 0 2 5 6
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 10 9 55 1 2 5 6
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 10 9 55 2 4 6 9
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 10 9 55 1 3 6 8
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert10_20
              ·
                exact partCert10_21
            ·
              refine checkTree_node 10 9 55 2 3 4 5
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert10_22
              ·
                refine checkTree_node 10 9 55 4 6 6 7
                  _ _ _ (by rfl) ?_ ?_
                ·
                  refine checkTree_node 10 9 55 3 5 6 9
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert10_23
                  ·
                    exact partCert10_24
                ·
                  exact partCert10_25
          ·
            exact partCert10_26
        ·
          exact partCert10_27
      ·
        refine checkTree_node 10 9 55 0 2 5 6
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 10 9 55 0 2 3 4
            _ _ _ (by rfl) ?_ ?_
          ·
            exact partCert10_28
          ·
            exact partCert10_29
        ·
          exact partCert10_30
  ·
    refine checkTree_node 10 9 55 0 4 5 9
      _ _ _ (by rfl) ?_ ?_
    ·
      refine checkTree_node 10 9 55 3 5 6 8
        _ _ _ (by rfl) ?_ ?_
      ·
        exact partCert10_31
      ·
        exact partCert10_32
    ·
      refine checkTree_node 10 9 55 1 4 5 8
        _ _ _ (by rfl) ?_ ?_
      ·
        refine checkTree_node 10 9 55 4 6 6 8
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 10 9 55 1 2 4 5
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 10 9 55 2 5 5 8
              _ _ _ (by rfl) ?_ ?_
            ·
              exact partCert10_33
            ·
              exact partCert10_34
          ·
            exact partCert10_35
        ·
          refine checkTree_node 10 9 55 1 4 4 7
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 10 9 55 4 5 7 8
              _ _ _ (by rfl) ?_ ?_
            ·
              exact partCert10_36
            ·
              exact partCert10_37
          ·
            exact partCert10_38
      ·
        refine checkTree_node 10 9 55 0 4 5 8
          _ _ _ (by rfl) ?_ ?_
        ·
          refine checkTree_node 10 9 55 0 2 4 5
            _ _ _ (by rfl) ?_ ?_
          ·
            exact partCert10_39
          ·
            exact partCert10_40
        ·
          refine checkTree_node 10 9 55 0 2 7 9
            _ _ _ (by rfl) ?_ ?_
          ·
            refine checkTree_node 10 9 55 1 2 7 9
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 10 9 55 4 5 7 9
                _ _ _ (by rfl) ?_ ?_
              ·
                refine checkTree_node 10 9 55 1 2 4 5
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert10_41
                ·
                  exact partCert10_42
              ·
                refine checkTree_node 10 9 55 3 5 6 7
                  _ _ _ (by rfl) ?_ ?_
                ·
                  exact partCert10_43
                ·
                  exact partCert10_44
            ·
              exact partCert10_45
          ·
            refine checkTree_node 10 9 55 1 2 7 8
              _ _ _ (by rfl) ?_ ?_
            ·
              refine checkTree_node 10 9 55 1 3 4 6
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert10_46
              ·
                exact partCert10_47
            ·
              refine checkTree_node 10 9 55 0 2 7 8
                _ _ _ (by rfl) ?_ ?_
              ·
                exact partCert10_48
              ·
                refine checkTree_node 10 9 55 2 4 5 7
                  _ _ _ (by rfl) ?_ ?_
                ·
                  refine checkTree_node 10 9 55 3 4 7 9
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    exact partCert10_49
                  ·
                    refine checkTree_node 10 9 55 5 6 7 9
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      exact partCert10_50
                    ·
                      refine checkTree_node 10 9 55 3 4 5 6
                        _ _ _ (by rfl) ?_ ?_
                      ·
                        refine checkTree_node 10 9 55 5 6 7 8
                          _ _ _ (by rfl) ?_ ?_
                        ·
                          exact partCert10_51
                        ·
                          refine checkTree_node 10 9 55 3 6 6 9
                            _ _ _ (by rfl) ?_ ?_
                          ·
                            exact partCert10_52
                          ·
                            exact partCert10_53
                      ·
                        refine checkTree_node 10 9 55 3 4 7 8
                          _ _ _ (by rfl) ?_ ?_
                        ·
                          exact partCert10_54
                        ·
                          refine checkTree_node 10 9 55 2 4 6 9
                            _ _ _ (by rfl) ?_ ?_
                          ·
                            exact partCert10_55
                          ·
                            exact partCert10_56
                ·
                  refine checkTree_node 10 9 55 0 3 4 6
                    _ _ _ (by rfl) ?_ ?_
                  ·
                    refine checkTree_node 10 9 55 1 3 4 6
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      refine checkTree_node 10 9 55 1 5 5 9
                        _ _ _ (by rfl) ?_ ?_
                      ·
                        exact partCert10_57
                      ·
                        exact partCert10_58
                    ·
                      exact partCert10_59
                  ·
                    refine checkTree_node 10 9 55 2 4 6 8
                      _ _ _ (by rfl) ?_ ?_
                    ·
                      refine checkTree_node 10 9 55 2 5 5 8
                        _ _ _ (by rfl) ?_ ?_
                      ·
                        exact partCert10_60
                      ·
                        refine checkTree_node 10 9 55 4 6 6 8
                          _ _ _ (by rfl) ?_ ?_
                        ·
                          exact partCert10_61
                        ·
                          exact partCert10_62
                    ·
                      refine checkTree_node 10 9 55 2 3 3 4
                        _ _ _ (by rfl) ?_ ?_
                      ·
                        exact partCert10_63
                      ·
                        exact partCert10_64

end Golomb
