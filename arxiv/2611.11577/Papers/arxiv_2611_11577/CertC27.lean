module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11577.KCheck

/-!
# Complex-Case Separation Certificate for Chart Pair `(4, 3)`

Kernel-verified separation certificate tree for chart pair `c₁ = 4`, `c₂ = 3`.

## Main declarations

- `Papers.arxiv_2611_11577.certTreeC_4_3`: certificate tree.
- `Papers.arxiv_2611_11577.certC_4_3_valid`: kernel check `checkTreeC` returns `true`.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Section 4.4 and Table 2
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

private def subC_0 : CertTreeC :=
  (.s2
    (.l1 9 9 3)
    (.s1 (.l1 9 9 3) (.l1 1 3 4) (.l2 3 3 6 3 4) (.l1 1 3 4))
    (.l1 1 3 6)
    (.l1 1 3 4))

private def subC_1 : CertTreeC :=
  (.s2 (.l2 1 3 6 0 1) (.l1 1 3 4) (.l1 1 3 6) (.l1 1 3 4))

private def subC_2 : CertTreeC :=
  (.s2 (.l2 3 3 6 3 1) (.l1 1 3 4) (.l1 9 1 3) (.l1 1 3 4))

private def subC_3 : CertTreeC :=
  (.s2 (.l1 2 3 1) (.l1 1 3 1) (.l1 1 3 1) (.l1 1 3 4))

private def subC_4 : CertTreeC :=
  (.s2
    (.l1 1 3 4)
    (.l2 2 2 4 2 4)
    (.s1 (.l1 4 2 4) (.l1 2 2 4) (.l1 5 2 4) (.l1 1 3 4))
    (.s1 (.l1 5 2 4) (.l1 5 2 4) (.l1 5 2 4) (.l1 5 2 4)))

private def subC_5 : CertTreeC :=
  (.l1 1 3 4)

private def subC_6 : CertTreeC :=
  (.s1 (.l1 5 3 4) (.l1 4 3 4) (.l1 5 3 4) (.l1 4 3 4))

private def subC_7 : CertTreeC :=
  (.l2 1 7 4 3 4)

private def subC_8 : CertTreeC :=
  (.s1
    (.l1 3 2 4)
    (.s2 (.l1 1 7 4) (.l1 3 3 4) (.l1 9 4 7) (.l2 4 2 1 2 4))
    (.l1 4 2 4)
    (.s2 (.l1 1 7 4) (.l1 4 2 1) (.l2 4 2 1 3 4) (.l2 1 7 1 3 4)))

private def subC_9 : CertTreeC :=
  (.s2
    (.l1 3 3 4)
    (.l1 4 2 4)
    (.s1 (.l1 4 2 4) (.l1 1 3 4) (.l1 9 1 0) (.l1 1 3 4))
    (.l2 0 7 1 0 1))

private def subC_10 : CertTreeC :=
  (.s2
    (.l1 3 3 1)
    (.l1 1 3 1)
    (.l2 3 2 1 3 4)
    (.s1 (.l1 1 3 1) (.l2 1 7 1 3 1) (.l1 5 2 1) (.l1 4 2 1)))

private def subC_11 : CertTreeC :=
  (.s2
    (.l2 3 5 6 7 6)
    (.l1 0 0 4)
    (.s1 (.l2 7 2 6 2 6) (.l2 1 3 6 3 6) (.l2 13 9 3 9 3) (.l2 9 4 0 4 0))
    (.l2 11 5 0 1 0))

private def subC_12 : CertTreeC :=
  (.s2
    (.l2 1 3 6 7 6)
    (.l1 1 3 4)
    (.s1 (.l2 12 5 3 1 3) (.l1 9 6 3) (.l2 12 5 3 1 3) (.l1 9 6 3))
    (.l2 9 4 0 4 0))

private def subC_13 : CertTreeC :=
  (.s2
    (.l2 9 9 0 1 0)
    (.l1 1 0 4)
    (.s1 (.l2 12 2 3 1 3) (.l2 4 5 4 7 4) (.l1 12 2 3) (.l2 13 2 3 2 3))
    (.l1 9 4 0))

private def subC_14 : CertTreeC :=
  (.s2 (.l1 9 1 0) (.l1 1 0 4) (.l2 9 6 3 1 0) (.l1 9 4 0))

private def subC_15 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 2 4) (.l1 5 2 4) (.l1 9 4 0) (.l1 5 2 4))
    (.s1 (.l1 8 2 0) (.l2 11 6 0 8 0) (.l1 15 2 0) (.l1 9 4 0))
    (.l1 9 6 0)
    (.s1 (.l1 3 2 6) (.l1 12 6 0) (.l1 11 6 0) (.l1 9 6 0)))

private def subC_16 : CertTreeC :=
  (.s2
    (.l2 9 4 0 8 7)
    (.s1
      (.l2 4 2 1 2 4)
      (.s2 (.l1 9 4 7) (.l2 13 6 0 8 7) (.l1 9 4 7) (.l1 13 6 0))
      (.l1 10 4 0)
      (.s2 (.l2 13 5 0 8 0) (.l2 5 2 1 2 9) (.l1 12 6 0) (.l1 5 2 1)))
    (.l1 9 6 0)
    (.l1 11 6 0))

private def subC_17 : CertTreeC :=
  (.s2
    (.l1 5 2 4)
    (.s1 (.l1 5 2 1) (.l1 5 2 1) (.l1 5 2 1) (.l1 5 2 1))
    (.l2 10 5 0 4 0)
    (.s1 (.l1 9 6 0) (.l1 9 6 0) (.l2 11 5 0 4 0) (.l1 5 2 1)))

private def subC_18 : CertTreeC :=
  (.s2
    (.l1 9 4 0)
    (.l2 9 4 0 6 0)
    (.l1 9 4 0)
    (.s1 (.l1 11 6 0) (.l1 11 6 0) (.l1 9 4 0) (.l1 0 0 4)))

private def subC_19 : CertTreeC :=
  (.s2
    (.s1 (.l1 1 3 6) (.l2 4 2 6 0 6) (.l1 1 3 6) (.l2 4 2 6 0 6))
    (.l2 1 7 1 7 1)
    (.l2 9 6 3 4 3)
    (.l1 9 6 7))

private def subC_20 : CertTreeC :=
  (.s2
    (.s1 (.l2 9 6 3 6 3) (.l2 15 5 3 5 3) (.l2 1 7 1 7 1) (.l2 5 9 6 9 6))
    (.l2 3 2 1 0 1)
    (.l2 11 2 3 4 3)
    (.l1 0 7 1))

private def subC_21 : CertTreeC :=
  (.s2 (.l2 1 3 6 0 1) (.l1 1 7 1) (.l1 1 0 1) (.l1 9 1 7))

private def subC_22 : CertTreeC :=
  (.s2
    (.s1 (.l2 12 2 7 4 7) (.l2 4 5 6 0 6) (.l2 5 5 6 5 6) (.l1 4 5 6))
    (.l1 1 7 1)
    (.l2 1 9 1 0 1)
    (.l1 9 1 7))

private def subC_23 : CertTreeC :=
  (.s2
    (.l1 1 3 1)
    (.l1 3 3 1)
    (.l2 1 7 1 8 4)
    (.s1
      (.s2 (.l1 1 7 4) (.l1 5 3 1) (.l1 1 7 4) (.l2 5 3 1 8 4))
      (.l2 12 5 0 5 7)
      (.s2 (.l1 4 3 1) (.l1 13 5 0) (.l2 5 2 1 8 1) (.l2 13 5 0 5 9))
      (.l1 2 7 1)))

private def subC_24 : CertTreeC :=
  (.s2
    (.l1 1 3 1)
    (.s1 (.l1 4 3 1) (.l1 11 5 3) (.l1 1 3 1) (.l1 3 3 1))
    (.s1 (.l1 13 5 7) (.l1 13 5 7) (.l1 13 5 7) (.l1 1 7 1))
    (.s1 (.l2 3 3 1 8 1) (.l1 8 5 1) (.l1 1 7 1) (.l1 7 5 1)))

private def subC_25 : CertTreeC :=
  (.s2
    (.l1 1 7 1)
    (.s1 (.l1 3 3 1) (.l1 3 3 1) (.l1 0 7 1) (.l1 1 7 1))
    (.l1 1 7 1)
    (.l2 1 7 1 3 1))

private def subC_26 : CertTreeC :=
  (.s2
    (.l2 2 2 1 7 1)
    (.s1 (.l1 1 3 1) (.l1 1 3 1) (.l1 13 5 0) (.l2 3 2 1 7 1))
    (.l1 13 5 7)
    (.s1 (.l1 13 5 0) (.l1 13 5 0) (.l1 13 5 0) (.l1 13 5 0)))

private def subC_27 : CertTreeC :=
  (.s2 (.l1 9 6 3) (.l1 9 6 7) (.l2 9 6 3 1 0) (.l1 9 6 7))

private def subC_28 : CertTreeC :=
  (.s2
    (.l1 9 6 3)
    (.l1 9 6 7)
    (.l1 1 9 6)
    (.s1 (.l1 9 6 7) (.l1 1 9 6) (.l1 9 6 7) (.l2 11 6 3 6 7)))

private def subC_29 : CertTreeC :=
  (.s2 (.l1 9 6 0) (.l1 9 6 7) (.l1 10 6 0) (.l1 9 6 0))

private def subC_30 : CertTreeC :=
  (.s2 (.l1 1 0 6) (.l1 9 6 7) (.l2 11 6 3 6 0) (.l1 9 6 7))

private def subC_31 : CertTreeC :=
  (.l2 9 4 7 6 7)

private def subC_32 : CertTreeC :=
  (.s1
    (.s2 (.l1 1 7 4) (.l2 12 5 0 5 7) (.l1 9 6 7) (.l1 11 6 7))
    (.l1 11 5 7)
    (.s2 (.l2 12 5 0 6 7) (.l2 9 4 0 6 7) (.l1 9 6 7) (.l1 12 5 0))
    (.l1 12 5 7))

private def subC_33 : CertTreeC :=
  (.l1 9 6 7)

private def subC_34 : CertTreeC :=
  (.s1 (.l1 12 6 7) (.l1 13 6 7) (.l1 12 6 7) (.l1 13 6 7))

private def subC_35 : CertTreeC :=
  (.s2
    (.s1 (.l1 10 5 7) (.l1 12 5 7) (.l1 9 6 7) (.l1 13 5 7))
    (.s1 (.l1 13 5 7) (.l1 13 5 7) (.l1 13 5 7) (.l1 13 5 7))
    (.l1 9 6 7)
    (.l2 10 5 7 5 7))

private def subC_36 : CertTreeC :=
  (.s2
    (.l2 11 5 0 6 7)
    (.s1 (.l2 9 4 0 6 0) (.l1 9 6 0) (.l1 12 5 0) (.l1 13 5 0))
    (.l1 11 6 0)
    (.l1 9 6 0))

private def subC_37 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 6 7) (.l1 12 5 7) (.l1 9 6 7) (.l1 1 0 1))
    (.l2 0 0 1 0 4)
    (.l1 11 6 7)
    (.l1 12 5 7))

private def subC_38 : CertTreeC :=
  (.s2
    (.s1 (.l1 4 3 1) (.l1 1 3 1) (.l1 5 3 1) (.l1 4 5 1))
    (.l1 1 3 1)
    (.l1 1 3 1)
    (.l1 3 3 4))

private def subC_39 : CertTreeC :=
  (.s2
    (.s1 (.l1 3 3 1) (.l1 3 5 1) (.l1 4 5 1) (.l1 5 5 1))
    (.s1 (.l1 4 3 1) (.l1 0 7 1) (.l1 1 3 4) (.l2 5 5 6 5 1))
    (.l1 1 0 1)
    (.l2 3 5 4 3 1))

private def subC_40 : CertTreeC :=
  (.s2
    (.s1 (.l1 1 5 1) (.l1 4 5 1) (.l1 3 5 9) (.l1 1 5 4))
    (.l1 4 5 1)
    (.s1 (.l1 4 3 1) (.l1 4 3 1) (.l1 4 3 1) (.l1 3 3 1))
    (.l1 1 3 4))

private def subC_41 : CertTreeC :=
  (.s1 (.l1 5 5 1) (.l1 5 5 1) (.l1 5 5 1) (.l1 5 5 1))

private def subC_42 : CertTreeC :=
  (.l2 7 5 1 5 9)

private def subC_43 : CertTreeC :=
  (.s1 (.l2 4 5 1 3 1) (.l2 9 1 7 1 0) (.l2 9 1 7 1 0) (.l2 9 1 7 1 0))

private def subC_44 : CertTreeC :=
  (.s1 (.l2 5 5 4 5 1) (.l2 5 5 4 5 1) (.l1 5 5 4) (.l1 5 5 4))

private def subC_45 : CertTreeC :=
  (.s2 (.l1 1 3 1) (.l1 4 3 1) (.l2 3 5 1 3 1) (.l1 5 2 1))

private def subC_46 : CertTreeC :=
  (.s2
    (.l2 3 2 4 3 4)
    (.l1 4 2 4)
    (.s1 (.l1 3 3 1) (.l2 3 9 1 3 1) (.l2 5 5 8 5 4) (.l2 5 5 4 5 4))
    (.l2 4 2 1 3 1))

private def subC_47 : CertTreeC :=
  (.s2
    (.l1 4 3 1)
    (.s1 (.l1 5 2 1) (.l1 5 3 4) (.l1 5 5 8) (.l1 5 2 4))
    (.l1 4 5 1)
    (.l1 5 5 1))

private def subC_48 : CertTreeC :=
  (.s2
    (.l1 5 5 4)
    (.l1 5 2 4)
    (.l1 5 5 4)
    (.s1 (.l1 6 2 1) (.l2 5 2 1 2 1) (.l1 7 5 8) (.l1 7 2 4)))

private def subC_49 : CertTreeC :=
  (.s2 (.l1 1 3 4) (.l1 3 3 4) (.l1 1 3 4) (.l1 1 0 4))

private def subC_50 : CertTreeC :=
  (.s2
    (.l1 9 1 0)
    (.l1 1 0 4)
    (.s1 (.l1 1 0 4) (.l1 13 2 0) (.l1 2 0 4) (.l1 13 2 0))
    (.l1 12 2 0))

private def subC_51 : CertTreeC :=
  (.s2
    (.l1 2 3 4)
    (.l1 2 3 4)
    (.s1 (.l1 1 3 4) (.l1 1 3 4) (.l1 1 3 4) (.l1 3 3 4))
    (.s1 (.l1 3 0 4) (.l1 1 0 4) (.l1 15 2 7) (.l1 13 2 7)))

private def subC_52 : CertTreeC :=
  (.s2
    (.s1 (.l2 3 3 4 3 1) (.l2 1 0 4 3 1) (.l1 4 3 4) (.l2 3 3 4 3 1))
    (.l2 4 5 4 3 4)
    (.s1 (.l1 1 3 4) (.l1 13 2 0) (.l1 3 3 4) (.l1 13 2 0))
    (.s1 (.l1 1 0 4) (.l1 7 2 4) (.l1 13 2 7) (.l1 13 2 7)))

private def subC_53 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 4 0) (.l1 9 4 0) (.l2 1 0 4 0 1) (.l2 7 2 1 2 1))
    (.l1 5 2 1)
    (.l1 1 0 4)
    (.s1 (.l1 7 2 8) (.l1 5 2 1) (.l1 15 2 8) (.l1 7 2 1)))

private def subC_54 : CertTreeC :=
  (.s2
    (.l2 1 9 4 0 4)
    (.l2 11 9 0 6 0)
    (.s1 (.l1 1 0 4) (.l1 10 6 0) (.l1 15 2 7) (.l1 13 2 7))
    (.l2 13 5 0 2 7))

private def subC_55 : CertTreeC :=
  (.s2
    (.s1
      (.s2 (.l2 5 5 8 2 1) (.l1 5 2 1) (.l1 15 2 7) (.l1 15 2 8))
      (.l2 5 5 4 2 1)
      (.l2 5 5 4 2 1)
      (.l2 5 5 4 2 1))
    (.l1 7 2 1)
    (.l2 7 2 8 2 1)
    (.l1 8 2 8))

private def subC_56 : CertTreeC :=
  (.s2
    (.s1 (.l2 15 2 8 2 9) (.l2 15 2 8 2 9) (.l1 15 2 7) (.l1 13 2 7))
    (.l2 15 5 8 2 7)
    (.l1 14 2 7)
    (.l2 13 5 8 5 7))

private def subC_57 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 5 1) (.l1 9 1 7) (.l1 5 5 1) (.l1 10 1 7))
    (.l1 4 5 1)
    (.l1 1 0 1)
    (.l1 9 1 7))

private def subC_58 : CertTreeC :=
  (.s2 (.l1 9 6 7) (.l1 9 1 7) (.l1 9 6 7) (.l1 11 6 7))

private def subC_59 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 5 1) (.l1 9 6 7) (.l1 5 5 1) (.l1 11 6 7))
    (.s1 (.l1 15 5 7) (.l1 9 1 7) (.l1 5 5 4) (.l1 5 5 4))
    (.s1 (.l2 9 1 7 6 0) (.l2 11 6 7 6 0) (.l2 11 6 7 6 0) (.l1 12 6 7))
    (.l2 12 2 7 6 7))

private def subC_60 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 6 7) (.l1 9 6 7) (.l1 11 6 7) (.l1 9 6 7))
    (.s1 (.l1 9 1 7) (.l1 11 1 7) (.l1 5 5 4) (.l1 7 5 4))
    (.l1 10 6 7)
    (.l1 10 6 7))

private def subC_61 : CertTreeC :=
  (.s2
    (.s1 (.l1 2 3 1) (.l1 9 1 7) (.l1 5 5 4) (.l1 7 5 4))
    (.l2 5 2 1 5 4)
    (.l2 9 9 7 1 7)
    (.l2 3 9 1 3 1))

private def subC_62 : CertTreeC :=
  (.s2
    (.l1 9 1 7)
    (.s1 (.l1 13 5 0) (.l1 15 5 8) (.l1 15 5 0) (.l1 7 5 8))
    (.s1 (.l1 1 7 1) (.l1 1 7 1) (.l2 15 5 0 5 0) (.l2 9 1 7 1 0))
    (.l1 13 5 0))

private def subC_63 : CertTreeC :=
  (.s2
    (.l1 6 5 4)
    (.l2 5 2 8 2 4)
    (.s1 (.l2 7 5 8 5 9) (.l2 7 5 8 5 9) (.l1 5 5 4) (.l1 7 5 4))
    (.l2 7 2 8 5 4))

private def subC_64 : CertTreeC :=
  (.l2 15 5 8 5 0)

private def subC_65 : CertTreeC :=
  (.s1 (.l1 15 5 0) (.l1 7 5 8) (.l1 15 5 8) (.l2 7 2 8 2 4))

private def subC_66 : CertTreeC :=
  (.s1
    (.l2 13 2 7 5 0)
    (.s2 (.l1 7 5 4) (.l1 7 5 8) (.l2 13 2 8 5 0) (.l1 13 5 0))
    (.l2 13 2 7 5 0)
    (.l2 13 2 7 5 0))

private def subC_67 : CertTreeC :=
  (.l1 15 5 0)

private def subC_68 : CertTreeC :=
  (.s2
    (.l1 9 1 0)
    (.l2 11 2 7 6 0)
    (.s1 (.l1 11 2 0) (.l1 11 6 0) (.l1 13 2 0) (.l1 12 2 0))
    (.s1 (.l1 0 0 4) (.l1 12 6 0) (.l2 13 2 3 2 0) (.l1 9 6 7)))

private def subC_69 : CertTreeC :=
  (.s2
    (.l1 9 6 0)
    (.l1 11 6 7)
    (.s1 (.l1 9 6 0) (.l1 12 6 0) (.l1 12 2 0) (.l1 13 6 0))
    (.l1 9 6 7))

private def subC_70 : CertTreeC :=
  (.s1 (.l2 1 0 4 0 1) (.l2 12 2 0 6 0) (.l2 1 0 4 0 1) (.l2 1 0 4 0 1))

private def subC_71 : CertTreeC :=
  (.s1 (.l2 13 2 7 2 0) (.l2 13 2 7 2 0) (.l1 13 2 7) (.l1 13 2 7))

private def subC_72 : CertTreeC :=
  (.s1 (.l1 13 2 0) (.l1 13 2 0) (.l1 13 2 0) (.l1 13 2 0))

private def subC_73 : CertTreeC :=
  (.l2 15 2 0 2 9)

private def subC_74 : CertTreeC :=
  (.s2
    (.s1 (.l1 12 6 0) (.l1 12 6 0) (.l1 11 6 0) (.l1 12 6 0))
    (.l1 9 6 7)
    (.s1 (.l1 12 2 0) (.l1 9 2 0) (.l1 9 2 7) (.l1 11 2 9))
    (.l1 12 2 0))

private def subC_75 : CertTreeC :=
  (.s2
    (.s1 (.l2 11 9 0 6 0) (.l1 11 6 0) (.l2 13 2 7 2 7) (.l2 13 2 8 2 7))
    (.l2 12 5 0 6 0)
    (.l2 11 5 7 6 7)
    (.l1 12 5 7))

private def subC_76 : CertTreeC :=
  (.s2 (.l2 11 2 0 6 0) (.l1 13 5 0) (.l1 9 6 0) (.l1 12 5 7))

private def subC_77 : CertTreeC :=
  (.s2
    (.l1 13 2 7)
    (.s1 (.l2 13 5 0 5 0) (.l1 14 5 0) (.l1 15 5 7) (.l1 15 2 8))
    (.l1 13 2 7)
    (.l1 13 5 7))

private def subC_78 : CertTreeC :=
  (.s2
    (.l1 12 2 0)
    (.l1 13 2 0)
    (.l1 12 6 7)
    (.s1 (.l1 13 6 7) (.l1 13 5 0) (.l1 13 5 7) (.l1 13 2 8)))

private theorem chkC_0 :
    checkTreeC 4 3 2 0 0 1 0 0 subC_0 = true := by
  decide +kernel

private theorem chkC_1 :
    checkTreeC 4 3 2 0 1 1 0 0 subC_1 = true := by
  decide +kernel

private theorem chkC_2 :
    checkTreeC 4 3 2 1 0 1 0 0 subC_2 = true := by
  decide +kernel

private theorem chkC_3 :
    checkTreeC 4 3 2 1 1 1 0 0 subC_3 = true := by
  decide +kernel

private theorem chkC_4 :
    checkTreeC 4 3 2 0 0 1 0 1 subC_4 = true := by
  decide +kernel

private theorem chkC_5 :
    checkTreeC 4 3 2 0 1 2 0 2 subC_5 = true := by
  decide +kernel

private theorem chkC_6 :
    checkTreeC 4 3 2 0 1 2 0 3 subC_6 = true := by
  decide +kernel

private theorem chkC_7 :
    checkTreeC 4 3 2 0 1 2 1 2 subC_7 = true := by
  decide +kernel

private theorem chkC_8 :
    checkTreeC 4 3 2 0 1 2 1 3 subC_8 = true := by
  decide +kernel

private theorem chkC_9 :
    checkTreeC 4 3 2 1 0 1 0 1 subC_9 = true := by
  decide +kernel

private theorem chkC_10 :
    checkTreeC 4 3 2 1 1 1 0 1 subC_10 = true := by
  decide +kernel

private theorem chkC_11 :
    checkTreeC 4 3 2 0 0 1 1 0 subC_11 = true := by
  decide +kernel

private theorem chkC_12 :
    checkTreeC 4 3 2 0 1 1 1 0 subC_12 = true := by
  decide +kernel

private theorem chkC_13 :
    checkTreeC 4 3 2 1 0 1 1 0 subC_13 = true := by
  decide +kernel

private theorem chkC_14 :
    checkTreeC 4 3 2 1 1 1 1 0 subC_14 = true := by
  decide +kernel

private theorem chkC_15 :
    checkTreeC 4 3 2 0 0 1 1 1 subC_15 = true := by
  decide +kernel

private theorem chkC_16 :
    checkTreeC 4 3 2 0 1 1 1 1 subC_16 = true := by
  decide +kernel

private theorem chkC_17 :
    checkTreeC 4 3 2 1 0 1 1 1 subC_17 = true := by
  decide +kernel

private theorem chkC_18 :
    checkTreeC 4 3 2 1 1 1 1 1 subC_18 = true := by
  decide +kernel

private theorem chkC_19 :
    checkTreeC 4 3 2 0 2 1 0 0 subC_19 = true := by
  decide +kernel

private theorem chkC_20 :
    checkTreeC 4 3 2 0 3 1 0 0 subC_20 = true := by
  decide +kernel

private theorem chkC_21 :
    checkTreeC 4 3 2 1 2 1 0 0 subC_21 = true := by
  decide +kernel

private theorem chkC_22 :
    checkTreeC 4 3 2 1 3 1 0 0 subC_22 = true := by
  decide +kernel

private theorem chkC_23 :
    checkTreeC 4 3 2 0 2 1 0 1 subC_23 = true := by
  decide +kernel

private theorem chkC_24 :
    checkTreeC 4 3 2 0 3 1 0 1 subC_24 = true := by
  decide +kernel

private theorem chkC_25 :
    checkTreeC 4 3 2 1 2 1 0 1 subC_25 = true := by
  decide +kernel

private theorem chkC_26 :
    checkTreeC 4 3 2 1 3 1 0 1 subC_26 = true := by
  decide +kernel

private theorem chkC_27 :
    checkTreeC 4 3 2 0 2 1 1 0 subC_27 = true := by
  decide +kernel

private theorem chkC_28 :
    checkTreeC 4 3 2 0 3 1 1 0 subC_28 = true := by
  decide +kernel

private theorem chkC_29 :
    checkTreeC 4 3 2 1 2 1 1 0 subC_29 = true := by
  decide +kernel

private theorem chkC_30 :
    checkTreeC 4 3 2 1 3 1 1 0 subC_30 = true := by
  decide +kernel

private theorem chkC_31 :
    checkTreeC 4 3 2 0 2 2 2 2 subC_31 = true := by
  decide +kernel

private theorem chkC_32 :
    checkTreeC 4 3 2 0 2 2 2 3 subC_32 = true := by
  decide +kernel

private theorem chkC_33 :
    checkTreeC 4 3 2 0 2 2 3 2 subC_33 = true := by
  decide +kernel

private theorem chkC_34 :
    checkTreeC 4 3 2 0 2 2 3 3 subC_34 = true := by
  decide +kernel

private theorem chkC_35 :
    checkTreeC 4 3 2 0 3 1 1 1 subC_35 = true := by
  decide +kernel

private theorem chkC_36 :
    checkTreeC 4 3 2 1 2 1 1 1 subC_36 = true := by
  decide +kernel

private theorem chkC_37 :
    checkTreeC 4 3 2 1 3 1 1 1 subC_37 = true := by
  decide +kernel

private theorem chkC_38 :
    checkTreeC 4 3 2 2 0 1 0 0 subC_38 = true := by
  decide +kernel

private theorem chkC_39 :
    checkTreeC 4 3 2 2 1 1 0 0 subC_39 = true := by
  decide +kernel

private theorem chkC_40 :
    checkTreeC 4 3 2 3 0 1 0 0 subC_40 = true := by
  decide +kernel

private theorem chkC_41 :
    checkTreeC 4 3 2 3 1 2 0 0 subC_41 = true := by
  decide +kernel

private theorem chkC_42 :
    checkTreeC 4 3 2 3 1 2 0 1 subC_42 = true := by
  decide +kernel

private theorem chkC_43 :
    checkTreeC 4 3 2 3 1 2 1 0 subC_43 = true := by
  decide +kernel

private theorem chkC_44 :
    checkTreeC 4 3 2 3 1 2 1 1 subC_44 = true := by
  decide +kernel

private theorem chkC_45 :
    checkTreeC 4 3 2 2 0 1 0 1 subC_45 = true := by
  decide +kernel

private theorem chkC_46 :
    checkTreeC 4 3 2 2 1 1 0 1 subC_46 = true := by
  decide +kernel

private theorem chkC_47 :
    checkTreeC 4 3 2 3 0 1 0 1 subC_47 = true := by
  decide +kernel

private theorem chkC_48 :
    checkTreeC 4 3 2 3 1 1 0 1 subC_48 = true := by
  decide +kernel

private theorem chkC_49 :
    checkTreeC 4 3 2 2 0 1 1 0 subC_49 = true := by
  decide +kernel

private theorem chkC_50 :
    checkTreeC 4 3 2 2 1 1 1 0 subC_50 = true := by
  decide +kernel

private theorem chkC_51 :
    checkTreeC 4 3 2 3 0 1 1 0 subC_51 = true := by
  decide +kernel

private theorem chkC_52 :
    checkTreeC 4 3 2 3 1 1 1 0 subC_52 = true := by
  decide +kernel

private theorem chkC_53 :
    checkTreeC 4 3 2 2 0 1 1 1 subC_53 = true := by
  decide +kernel

private theorem chkC_54 :
    checkTreeC 4 3 2 2 1 1 1 1 subC_54 = true := by
  decide +kernel

private theorem chkC_55 :
    checkTreeC 4 3 2 3 0 1 1 1 subC_55 = true := by
  decide +kernel

private theorem chkC_56 :
    checkTreeC 4 3 2 3 1 1 1 1 subC_56 = true := by
  decide +kernel

private theorem chkC_57 :
    checkTreeC 4 3 2 2 2 1 0 0 subC_57 = true := by
  decide +kernel

private theorem chkC_58 :
    checkTreeC 4 3 2 2 3 1 0 0 subC_58 = true := by
  decide +kernel

private theorem chkC_59 :
    checkTreeC 4 3 2 3 2 1 0 0 subC_59 = true := by
  decide +kernel

private theorem chkC_60 :
    checkTreeC 4 3 2 3 3 1 0 0 subC_60 = true := by
  decide +kernel

private theorem chkC_61 :
    checkTreeC 4 3 2 2 2 1 0 1 subC_61 = true := by
  decide +kernel

private theorem chkC_62 :
    checkTreeC 4 3 2 2 3 1 0 1 subC_62 = true := by
  decide +kernel

private theorem chkC_63 :
    checkTreeC 4 3 2 3 2 1 0 1 subC_63 = true := by
  decide +kernel

private theorem chkC_64 :
    checkTreeC 4 3 2 3 3 2 0 2 subC_64 = true := by
  decide +kernel

private theorem chkC_65 :
    checkTreeC 4 3 2 3 3 2 0 3 subC_65 = true := by
  decide +kernel

private theorem chkC_66 :
    checkTreeC 4 3 2 3 3 2 1 2 subC_66 = true := by
  decide +kernel

private theorem chkC_67 :
    checkTreeC 4 3 2 3 3 2 1 3 subC_67 = true := by
  decide +kernel

private theorem chkC_68 :
    checkTreeC 4 3 2 2 2 1 1 0 subC_68 = true := by
  decide +kernel

private theorem chkC_69 :
    checkTreeC 4 3 2 2 3 1 1 0 subC_69 = true := by
  decide +kernel

private theorem chkC_70 :
    checkTreeC 4 3 2 3 2 2 2 0 subC_70 = true := by
  decide +kernel

private theorem chkC_71 :
    checkTreeC 4 3 2 3 2 2 2 1 subC_71 = true := by
  decide +kernel

private theorem chkC_72 :
    checkTreeC 4 3 2 3 2 2 3 0 subC_72 = true := by
  decide +kernel

private theorem chkC_73 :
    checkTreeC 4 3 2 3 2 2 3 1 subC_73 = true := by
  decide +kernel

private theorem chkC_74 :
    checkTreeC 4 3 2 3 3 1 1 0 subC_74 = true := by
  decide +kernel

private theorem chkC_75 :
    checkTreeC 4 3 2 2 2 1 1 1 subC_75 = true := by
  decide +kernel

private theorem chkC_76 :
    checkTreeC 4 3 2 2 3 1 1 1 subC_76 = true := by
  decide +kernel

private theorem chkC_77 :
    checkTreeC 4 3 2 3 2 1 1 1 subC_77 = true := by
  decide +kernel

private theorem chkC_78 :
    checkTreeC 4 3 2 3 3 1 1 1 subC_78 = true := by
  decide +kernel

/-- Complex-case certificate tree for chart pair `(4, 3)`. -/
def certTreeC_4_3 : CertTreeC :=
  (.s1
    (.s2
      (.s1 subC_0 subC_1 subC_2 subC_3)
      (.s1 subC_4 (.s2 subC_5 subC_6 subC_7 subC_8) subC_9 subC_10)
      (.s1 subC_11 subC_12 subC_13 subC_14)
      (.s1 subC_15 subC_16 subC_17 subC_18))
    (.s2
      (.s1 subC_19 subC_20 subC_21 subC_22)
      (.s1 subC_23 subC_24 subC_25 subC_26)
      (.s1 subC_27 subC_28 subC_29 subC_30)
      (.s1 (.s2 subC_31 subC_32 subC_33 subC_34) subC_35 subC_36 subC_37))
    (.s2
      (.s1 subC_38 subC_39 subC_40 (.s2 subC_41 subC_42 subC_43 subC_44))
      (.s1 subC_45 subC_46 subC_47 subC_48)
      (.s1 subC_49 subC_50 subC_51 subC_52)
      (.s1 subC_53 subC_54 subC_55 subC_56))
    (.s2
      (.s1 subC_57 subC_58 subC_59 subC_60)
      (.s1 subC_61 subC_62 subC_63 (.s2 subC_64 subC_65 subC_66 subC_67))
      (.s1 subC_68 subC_69 (.s2 subC_70 subC_71 subC_72 subC_73) subC_74)
      (.s1 subC_75 subC_76 subC_77 subC_78)))

/-- Kernel verification of `certTreeC_4_3`. -/
theorem certC_4_3_valid :
    checkTreeC 4 3 0 0 0 0 0 0 certTreeC_4_3 = true :=
  (checkTreeC_s1
    (checkTreeC_s2
      (checkTreeC_s1 chkC_0 chkC_1 chkC_2 chkC_3)
      (checkTreeC_s1 chkC_4 (checkTreeC_s2 chkC_5 chkC_6 chkC_7 chkC_8) chkC_9 chkC_10)
      (checkTreeC_s1 chkC_11 chkC_12 chkC_13 chkC_14)
      (checkTreeC_s1 chkC_15 chkC_16 chkC_17 chkC_18))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_19 chkC_20 chkC_21 chkC_22)
      (checkTreeC_s1 chkC_23 chkC_24 chkC_25 chkC_26)
      (checkTreeC_s1 chkC_27 chkC_28 chkC_29 chkC_30)
      (checkTreeC_s1 (checkTreeC_s2 chkC_31 chkC_32 chkC_33 chkC_34) chkC_35 chkC_36 chkC_37))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_38 chkC_39 chkC_40 (checkTreeC_s2 chkC_41 chkC_42 chkC_43 chkC_44))
      (checkTreeC_s1 chkC_45 chkC_46 chkC_47 chkC_48)
      (checkTreeC_s1 chkC_49 chkC_50 chkC_51 chkC_52)
      (checkTreeC_s1 chkC_53 chkC_54 chkC_55 chkC_56))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_57 chkC_58 chkC_59 chkC_60)
      (checkTreeC_s1 chkC_61 chkC_62 chkC_63 (checkTreeC_s2 chkC_64 chkC_65 chkC_66 chkC_67))
      (checkTreeC_s1 chkC_68 chkC_69 (checkTreeC_s2 chkC_70 chkC_71 chkC_72 chkC_73) chkC_74)
      (checkTreeC_s1 chkC_75 chkC_76 chkC_77 chkC_78)))

end Papers.arxiv_2611_11577
