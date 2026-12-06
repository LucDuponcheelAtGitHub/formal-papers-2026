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
# Complex-Case Separation Certificate for Chart Pair `(0, 2)`

Kernel-verified separation certificate tree for chart pair `c₁ = 0`, `c₂ = 2`.

## Main declarations

- `Papers.arxiv_2611_11577.certTreeC_0_2`: certificate tree.
- `Papers.arxiv_2611_11577.certC_0_2_valid`: kernel check `checkTreeC` returns `true`.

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
    (.s1 (.l1 12 5 2) (.l1 15 5 8) (.l1 13 5 8) (.l1 13 5 8))
    (.s1 (.l1 13 5 7) (.l1 13 5 7) (.l2 14 5 8 5 7) (.l1 15 5 8))
    (.s1 (.l1 13 5 2) (.l1 13 5 2) (.l1 13 5 2) (.l1 13 5 2))
    (.l2 13 5 7 0 7))

private def subC_1 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 5 8) (.l1 13 5 1) (.l1 15 5 8) (.l1 7 5 8))
    (.s1 (.l1 13 5 7) (.l1 13 5 1) (.l2 12 5 2 5 7) (.l1 15 5 1))
    (.l2 13 5 1 5 7)
    (.l2 14 5 1 5 7))

private def subC_2 : CertTreeC :=
  (.s1
    (.l1 13 5 8)
    (.l1 15 5 8)
    (.s2 (.l1 13 4 8) (.l1 12 4 8) (.l1 13 0 8) (.l1 13 0 8))
    (.l1 13 0 8))

private def subC_3 : CertTreeC :=
  (.s1
    (.l2 13 5 8 5 7)
    (.l2 13 5 8 5 7)
    (.l2 0 7 4 2 4)
    (.s2 (.l2 13 5 8 5 7) (.l2 5 2 9 2 1) (.l2 13 5 8 0 7) (.l2 12 5 8 0 7)))

private def subC_4 : CertTreeC :=
  (.s1 (.l1 11 5 2) (.l2 7 3 8 0 8) (.l1 9 5 2) (.l1 7 0 8))

private def subC_5 : CertTreeC :=
  (.s1
    (.l2 11 5 2 4 7)
    (.l2 12 5 2 0 7)
    (.l2 9 5 2 4 7)
    (.s2 (.l2 13 5 8 0 7) (.l2 11 5 2 0 7) (.l1 7 0 8) (.l1 1 2 6)))

private def subC_6 : CertTreeC :=
  (.l2 15 5 8 5 8)

private def subC_7 : CertTreeC :=
  (.s1
    (.l1 13 5 8)
    (.s2 (.l1 13 5 8) (.l1 12 5 8) (.l1 15 5 1) (.l1 13 5 1))
    (.s2 (.l1 12 0 8) (.l1 13 5 8) (.l2 13 0 8 5 7) (.l2 13 5 8 5 1))
    (.s2 (.l1 15 3 8) (.l1 13 5 8) (.l1 7 3 1) (.l1 15 5 1)))

private def subC_8 : CertTreeC :=
  (.s1 (.l1 7 5 8) (.l1 7 5 8) (.l1 15 0 8) (.l1 15 0 1))

private def subC_9 : CertTreeC :=
  (.s1
    (.s2 (.l2 13 5 1 5 7) (.l1 13 5 7) (.l1 7 0 8) (.l1 13 0 7))
    (.s2 (.l1 13 5 1) (.l1 13 5 1) (.l1 15 5 7) (.l1 5 0 1))
    (.s2 (.l1 7 0 8) (.l1 8 0 1) (.l1 1 2 6) (.l1 7 0 8))
    (.l1 7 0 1))

private def subC_10 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 5 7) (.l1 13 5 7) (.l1 12 5 7) (.l2 13 5 7 5 1))
    (.s1 (.l1 10 5 1) (.l1 12 5 1) (.l1 12 6 7) (.l1 12 6 1))
    (.s1 (.l1 11 6 7) (.l1 11 6 7) (.l1 9 6 7) (.l1 11 6 7))
    (.s1 (.l1 12 6 7) (.l1 9 6 7) (.l1 9 6 7) (.l1 9 6 7)))

private def subC_11 : CertTreeC :=
  (.s2
    (.l1 14 5 1)
    (.l2 13 5 7 6 1)
    (.s1 (.l2 11 6 7 6 7) (.l1 13 5 1) (.l2 12 5 2 6 7) (.l1 7 0 1))
    (.l2 11 6 7 6 1))

private def subC_12 : CertTreeC :=
  (.s1
    (.s2 (.l1 12 5 7) (.l1 13 6 7) (.l1 12 5 7) (.l1 11 6 7))
    (.s2 (.l2 11 4 7 5 7) (.l1 9 6 8) (.l1 13 5 7) (.l1 13 6 1))
    (.l2 9 4 7 6 7)
    (.s2 (.l2 13 5 8 6 1) (.l1 9 6 8) (.l2 12 5 8 6 7) (.l2 13 5 9 6 1)))

private def subC_13 : CertTreeC :=
  (.s1 (.l1 11 6 7) (.l1 9 6 8) (.l1 5 0 9) (.l1 5 0 9))

private def subC_14 : CertTreeC :=
  (.s1 (.l1 9 6 7) (.l2 11 5 7 6 7) (.l1 9 6 7) (.l2 10 5 7 6 7))

private def subC_15 : CertTreeC :=
  (.s1 (.l1 7 0 9) (.l1 0 8 6) (.l1 7 0 9) (.l1 7 0 9))

private def subC_16 : CertTreeC :=
  (.s1
    (.s2 (.l1 11 5 8) (.l1 14 5 1) (.l1 13 5 1) (.l1 15 5 1))
    (.l1 15 5 1)
    (.s2 (.l2 13 5 8 6 1) (.l2 5 0 9 3 1) (.l2 13 5 8 6 1) (.l2 13 5 1 6 1))
    (.l2 7 5 9 3 1))

private def subC_17 : CertTreeC :=
  (.l2 14 5 9 6 1)

private def subC_18 : CertTreeC :=
  (.l2 15 5 1 0 1)

private def subC_19 : CertTreeC :=
  (.s1 (.l1 12 6 1) (.l1 13 6 1) (.l1 6 0 9) (.l2 5 0 1 0 1))

private def subC_20 : CertTreeC :=
  (.s2
    (.l2 15 5 1 0 3)
    (.s1 (.l2 12 5 2 4 7) (.l1 15 0 7) (.l2 13 0 7 4 7) (.l1 13 0 7))
    (.s1 (.l2 13 5 2 5 2) (.l2 15 0 7 0 7) (.l2 1 2 6 2 6) (.l2 5 0 8 0 8))
    (.l2 1 3 6 9 6))

private def subC_21 : CertTreeC :=
  (.s2
    (.l2 15 5 1 0 7)
    (.l1 15 0 7)
    (.l2 5 5 1 5 8)
    (.s1 (.l1 15 0 7) (.l1 7 0 7) (.l2 5 0 6 0 6) (.l1 15 0 7)))

private def subC_22 : CertTreeC :=
  (.s2
    (.l1 7 0 8)
    (.s1 (.l1 9 6 2) (.l1 14 0 7) (.l1 1 2 6) (.l1 1 2 6))
    (.s1 (.l2 4 3 8 9 6) (.l2 5 0 8 0 8) (.l1 1 2 6) (.l2 5 0 1 9 8))
    (.l1 0 2 6))

private def subC_23 : CertTreeC :=
  (.s2
    (.l1 7 0 8)
    (.s1 (.l1 15 0 7) (.l1 15 0 7) (.l1 1 2 6) (.l1 15 0 1))
    (.l2 5 5 8 0 8)
    (.s1 (.l1 9 6 2) (.l1 0 2 6) (.l1 1 2 6) (.l1 9 6 2)))

private def subC_24 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 0 7) (.l1 13 0 7) (.l1 1 7 6) (.l1 13 0 7))
    (.s1 (.l2 9 6 1 6 7) (.l1 4 0 6) (.l2 15 4 9 0 2) (.l1 3 0 6))
    (.l2 1 3 6 1 6)
    (.s1 (.l1 15 0 2) (.l1 15 0 2) (.l1 12 6 2) (.l1 11 6 2)))

private def subC_25 : CertTreeC :=
  (.s2
    (.s1 (.l1 15 0 7) (.l1 7 0 1) (.l1 15 0 7) (.l1 7 0 1))
    (.s1 (.l1 9 6 1) (.l1 11 6 1) (.l1 4 0 6) (.l1 11 6 1))
    (.s1 (.l1 4 0 6) (.l1 7 0 7) (.l1 9 6 2) (.l1 9 6 2))
    (.s1 (.l1 7 0 2) (.l2 5 0 7 0 3) (.l1 4 0 6) (.l1 11 6 9)))

private def subC_26 : CertTreeC :=
  (.s2
    (.s1 (.l1 1 7 6) (.l1 3 0 6) (.l1 1 7 6) (.l1 9 6 2))
    (.s1 (.l1 11 6 2) (.l1 15 0 9) (.l1 9 6 2) (.l1 15 0 9))
    (.l1 13 0 2)
    (.l1 14 0 2))

private def subC_27 : CertTreeC :=
  (.s2
    (.s1 (.l1 4 0 6) (.l1 7 0 1) (.l1 9 6 2) (.l1 9 6 2))
    (.s1 (.l1 15 0 9) (.l1 15 0 1) (.l1 15 0 9) (.l1 7 0 1))
    (.s1 (.l1 5 0 6) (.l1 9 6 2) (.l1 5 0 6) (.l1 1 2 6))
    (.l1 9 6 9))

private def subC_28 : CertTreeC :=
  (.s2 (.l1 15 5 1) (.l1 13 5 1) (.l1 15 5 1) (.l1 8 5 7))

private def subC_29 : CertTreeC :=
  (.s2 (.l2 15 0 1 3 1) (.l1 7 5 7) (.l1 7 5 1) (.l1 7 5 7))

private def subC_30 : CertTreeC :=
  (.s2
    (.l1 15 5 8)
    (.s1 (.l1 15 5 1) (.l1 15 5 1) (.l1 7 3 1) (.l1 7 3 1))
    (.l1 7 5 8)
    (.s1 (.l1 13 5 1) (.l1 15 5 1) (.l2 5 3 1 2 1) (.l1 15 5 1)))

private def subC_31 : CertTreeC :=
  (.s2
    (.l1 15 5 8)
    (.l2 7 5 1 5 7)
    (.l1 5 5 1)
    (.s1 (.l1 5 5 7) (.l1 5 5 7) (.l1 5 5 1) (.l1 7 5 1)))

private def subC_32 : CertTreeC :=
  (.s2 (.l1 15 5 1) (.l1 14 5 1) (.l1 14 5 1) (.l1 13 6 1))

private def subC_33 : CertTreeC :=
  (.s2
    (.l1 15 5 1)
    (.s1 (.l1 13 5 7) (.l1 14 6 7) (.l1 8 5 9) (.l1 8 3 1))
    (.l2 15 3 7 5 1)
    (.l1 14 3 1))

private def subC_34 : CertTreeC :=
  (.s2
    (.l1 15 5 1)
    (.l1 14 5 1)
    (.l2 13 3 1 6 1)
    (.s1 (.l1 13 6 1) (.l1 13 3 1) (.l1 13 3 1) (.l1 15 3 1)))

private def subC_35 : CertTreeC :=
  (.s2 (.l1 15 3 1) (.l1 15 3 9) (.l1 15 3 1) (.l1 15 3 1))

private def subC_36 : CertTreeC :=
  (.s2
    (.l2 5 5 1 5 8)
    (.s1 (.l1 13 5 7) (.l1 5 0 1) (.l1 5 0 1) (.l1 7 0 1))
    (.s1 (.l1 5 5 6) (.l1 4 5 6) (.l1 3 5 6) (.l2 5 5 6 5 8))
    (.s1 (.l1 7 0 7) (.l1 15 0 7) (.l1 15 0 7) (.l2 5 5 7 0 8)))

private def subC_37 : CertTreeC :=
  (.s2
    (.s1 (.l1 15 5 7) (.l1 7 5 7) (.l1 7 5 7) (.l1 15 5 7))
    (.l1 7 5 7)
    (.l1 7 5 7)
    (.s1 (.l1 7 0 7) (.l1 9 6 4) (.l2 5 5 7 0 8) (.l1 6 5 7)))

private def subC_38 : CertTreeC :=
  (.s1 (.l1 5 5 8) (.l1 7 5 1) (.l1 5 5 8) (.l1 5 5 8))

private def subC_39 : CertTreeC :=
  (.s1
    (.l1 8 0 1)
    (.s2 (.l1 5 5 1) (.l1 5 0 1) (.l1 7 5 7) (.l1 7 0 1))
    (.l1 15 0 1)
    (.s2 (.l1 5 5 1) (.l2 5 5 1 2 1) (.l1 5 5 8) (.l1 8 0 1)))

private def subC_40 : CertTreeC :=
  (.l2 5 5 1 0 8)

private def subC_41 : CertTreeC :=
  (.s2 (.l2 5 5 1 0 8) (.l1 9 6 2) (.l1 1 5 6) (.l1 9 6 2))

private def subC_42 : CertTreeC :=
  (.l2 5 5 7 0 8)

private def subC_43 : CertTreeC :=
  (.s2 (.l2 5 5 1 0 8) (.l1 9 6 2) (.l2 5 5 8 0 8) (.l1 9 6 2))

private def subC_44 : CertTreeC :=
  (.s2 (.l2 5 5 1 0 8) (.l2 5 5 7 0 8) (.l1 4 5 8) (.l2 5 5 7 0 8))

private def subC_45 : CertTreeC :=
  (.s1 (.l1 7 5 1) (.l1 7 5 7) (.l1 5 5 8) (.l1 7 5 8))

private def subC_46 : CertTreeC :=
  (.s1
    (.l1 6 5 7)
    (.l1 5 5 7)
    (.s2
      (.l1 5 5 1)
      (.l1 7 5 1)
      (.l2 5 5 7 5 8)
      (.s1 (.l2 5 5 7 5 1) (.l1 5 5 7) (.l2 5 5 7 2 1) (.l2 5 5 7 2 1)))
    (.l1 4 5 7))

private def subC_47 : CertTreeC :=
  (.s1 (.l1 7 5 7) (.l1 7 5 7) (.l1 5 5 8) (.l1 7 5 7))

private def subC_48 : CertTreeC :=
  (.s1
    (.l2 5 5 7 0 8)
    (.s2 (.l1 5 5 7) (.l1 5 5 7) (.l1 4 9 7) (.l2 5 2 7 0 8))
    (.l2 6 5 7 0 8)
    (.s2 (.l1 5 5 7) (.l1 12 6 4) (.l1 3 9 7) (.l2 5 2 7 0 8)))

private def subC_49 : CertTreeC :=
  (.s2
    (.s1
      (.l1 6 0 7)
      (.s2 (.l1 5 0 7) (.l1 13 6 1) (.l1 5 0 7) (.l1 13 6 1))
      (.l1 15 0 1)
      (.l2 7 0 7 0 1))
    (.l2 11 6 9 6 1)
    (.s1 (.l1 5 0 7) (.l1 5 0 7) (.l1 7 0 7) (.l1 5 0 7))
    (.s1 (.l1 9 6 9) (.l1 12 6 1) (.l1 12 6 9) (.l1 9 6 9)))

private def subC_50 : CertTreeC :=
  (.s1
    (.l2 14 3 7 5 1)
    (.l2 14 3 7 6 1)
    (.s2 (.l2 13 3 9 6 1) (.l1 12 6 1) (.l1 5 0 7) (.l1 12 6 1))
    (.l2 14 3 7 6 1))

private def subC_51 : CertTreeC :=
  (.l2 12 3 9 6 1)

private def subC_52 : CertTreeC :=
  (.s1 (.l1 5 0 7) (.l1 9 6 4) (.l1 10 6 9) (.l1 12 6 9))

private def subC_53 : CertTreeC :=
  (.s1 (.l1 12 6 1) (.l1 12 6 1) (.l1 9 6 9) (.l1 12 6 9))

private def subC_54 : CertTreeC :=
  (.s1 (.l1 7 0 1) (.l2 7 0 7 0 1) (.l1 15 0 1) (.l2 7 0 7 0 1))

private def subC_55 : CertTreeC :=
  (.l2 8 0 7 0 1)

private def subC_56 : CertTreeC :=
  (.s1
    (.l1 9 6 9)
    (.l1 9 6 9)
    (.l2 9 6 2 6 9)
    (.s2 (.l2 9 3 2 6 9) (.l2 13 3 9 0 9) (.l1 9 6 9) (.l1 9 6 9)))

private def subC_57 : CertTreeC :=
  (.s1 (.l1 11 6 9) (.l1 9 6 9) (.l1 10 6 9) (.l1 10 6 9))

private def subC_58 : CertTreeC :=
  (.s1
    (.s2 (.l1 13 3 1) (.l1 8 3 1) (.l2 15 3 7 5 1) (.l2 13 3 9 6 1))
    (.s2 (.l1 7 3 7) (.l1 13 3 9) (.l2 15 3 7 5 1) (.l2 13 3 9 6 1))
    (.l2 8 3 7 0 1)
    (.l2 13 3 4 6 1))

private def subC_59 : CertTreeC :=
  (.l2 13 3 9 3 1)

private def subC_60 : CertTreeC :=
  (.s2 (.l1 5 0 7) (.l1 0 9 6) (.l1 7 0 7) (.l1 5 0 7))

private def subC_61 : CertTreeC :=
  (.s2 (.l1 12 6 4) (.l1 11 6 9) (.l1 11 6 9) (.l1 13 6 9))

private def subC_62 : CertTreeC :=
  (.s2 (.l2 11 3 4 6 9) (.l2 7 3 7 0 1) (.l2 1 9 7 9 8) (.l1 10 3 9))

private def subC_63 : CertTreeC :=
  (.s2
    (.l2 13 3 4 6 1)
    (.s1 (.l1 13 3 9) (.l1 13 3 9) (.l1 13 3 9) (.l1 13 3 4))
    (.l2 1 9 7 9 8)
    (.l1 13 6 9))

private def subC_64 : CertTreeC :=
  (.s1 (.l1 9 6 9) (.l1 13 3 9) (.l1 13 3 9) (.l1 13 3 9))

private def subC_65 : CertTreeC :=
  (.s1 (.l1 13 0 8) (.l1 13 0 8) (.l1 3 2 4) (.l1 1 2 9))

private def subC_66 : CertTreeC :=
  (.s1
    (.l2 1 7 4 2 4)
    (.s2 (.l1 1 2 9) (.l2 5 3 9 2 1) (.l2 5 3 8 2 1) (.l2 4 3 9 2 4))
    (.s2 (.l1 5 2 4) (.l1 4 3 4) (.l1 3 2 4) (.l1 4 3 4))
    (.s2 (.l1 1 2 9) (.l2 3 7 4 3 4) (.l1 5 2 1) (.l1 5 3 4)))

private def subC_67 : CertTreeC :=
  (.s1 (.l1 15 0 8) (.l1 15 0 8) (.l1 15 0 8) (.l1 0 2 9))

private def subC_68 : CertTreeC :=
  (.s1 (.l1 1 2 4) (.l2 2 3 4 2 4) (.l1 1 2 4) (.l2 3 3 4 2 4))

private def subC_69 : CertTreeC :=
  (.l2 6 3 8 2 1)

private def subC_70 : CertTreeC :=
  (.s1
    (.s2 (.l2 13 0 8 5 1) (.l2 5 3 9 2 1) (.l2 5 3 1 2 1) (.l2 5 3 9 2 1))
    (.l2 15 3 8 5 1)
    (.s2 (.l1 6 3 1) (.l1 3 3 9) (.l1 7 3 1) (.l1 5 3 1))
    (.l1 7 3 1))

private def subC_71 : CertTreeC :=
  (.s1 (.l1 14 0 8) (.l2 13 0 1 0 1) (.l1 4 2 1) (.l1 5 2 1))

private def subC_72 : CertTreeC :=
  (.l2 7 3 1 0 1)

private def subC_73 : CertTreeC :=
  (.s2
    (.s1 (.l1 4 2 4) (.l1 4 2 1) (.l1 2 3 1) (.l1 4 3 1))
    (.s1 (.l1 4 3 4) (.l2 5 3 4 3 1) (.l1 5 3 4) (.l1 5 3 4))
    (.s1 (.l1 1 2 4) (.l1 1 2 4) (.l1 4 2 4) (.l1 1 2 4))
    (.s1 (.l1 1 2 4) (.l1 3 2 4) (.l1 3 2 4) (.l1 3 2 4)))

private def subC_74 : CertTreeC :=
  (.s2
    (.l2 5 3 4 2 1)
    (.l1 6 3 1)
    (.l2 3 2 4 2 1)
    (.s1 (.l2 4 3 6 2 4) (.l1 15 0 1) (.l2 3 2 4 2 4) (.l1 5 3 1)))

private def subC_75 : CertTreeC :=
  (.s1
    (.l2 0 7 6 7 4)
    (.s2 (.l2 13 6 8 6 1) (.l2 5 3 9 3 4) (.l2 4 3 9 0 4) (.l2 5 3 9 0 4))
    (.l2 5 3 9 3 4)
    (.l2 5 3 9 3 4))

private def subC_76 : CertTreeC :=
  (.s1
    (.s2 (.l1 4 7 9) (.l1 5 7 9) (.l1 5 0 9) (.l1 5 0 9))
    (.l1 5 0 9)
    (.l1 5 3 9)
    (.l1 7 3 9))

private def subC_77 : CertTreeC :=
  (.s1
    (.l2 1 3 6 7 4)
    (.s2 (.l2 3 3 6 0 4) (.l2 5 3 9 0 4) (.l1 9 6 2) (.l1 15 0 9))
    (.l2 3 3 6 7 4)
    (.l2 4 3 6 0 4))

private def subC_78 : CertTreeC :=
  (.s1 (.l1 1 3 6) (.l1 15 0 9) (.l1 3 3 6) (.l2 15 5 9 0 9))

private def subC_79 : CertTreeC :=
  (.s1
    (.s2 (.l1 5 3 9) (.l1 4 0 9) (.l2 5 3 9 3 1) (.l2 5 0 9 3 4))
    (.s2 (.l1 5 3 9) (.l1 7 5 9) (.l1 7 3 1) (.l1 15 5 1))
    (.l1 5 3 9)
    (.s2 (.l1 4 3 9) (.l1 5 3 9) (.l1 5 3 1) (.l1 7 3 1)))

private def subC_80 : CertTreeC :=
  (.l2 7 3 9 3 9)

private def subC_81 : CertTreeC :=
  (.s1
    (.s2 (.l1 8 0 1) (.l1 15 0 9) (.l1 15 0 9) (.l1 9 6 2))
    (.l1 15 0 1)
    (.s2 (.l1 5 3 4) (.l2 5 3 1 3 4) (.l1 5 0 4) (.l1 15 0 9))
    (.s2 (.l1 5 3 1) (.l1 5 3 1) (.l1 13 0 1) (.l1 7 3 4)))

private def subC_82 : CertTreeC :=
  (.s1 (.l1 7 0 9) (.l1 7 0 1) (.l1 15 3 9) (.l1 15 3 9))

private def subC_83 : CertTreeC :=
  (.s2
    (.s1 (.l2 6 3 9 3 4) (.l1 7 3 9) (.l1 5 3 4) (.l1 5 3 4))
    (.s1 (.l1 5 3 9) (.l1 5 3 9) (.l1 4 3 6) (.l1 7 3 9))
    (.l2 5 3 4 0 4)
    (.s1 (.l1 5 3 6) (.l1 5 3 6) (.l1 5 3 6) (.l1 5 3 6)))

private def subC_84 : CertTreeC :=
  (.s2
    (.s1 (.l2 4 3 6 3 4) (.l1 7 3 1) (.l1 5 3 4) (.l1 5 3 1))
    (.s1 (.l1 7 3 9) (.l1 15 3 9) (.l1 15 3 9) (.l1 5 3 1))
    (.l2 6 3 1 3 4)
    (.l2 5 3 1 3 4))

private def subC_85 : CertTreeC :=
  (.s2
    (.s1 (.l1 1 2 6) (.l1 7 0 8) (.l1 3 2 6) (.l1 7 0 8))
    (.s1 (.l1 9 4 2) (.l1 1 2 6) (.l1 9 4 2) (.l1 11 0 2))
    (.l1 6 0 6)
    (.l1 5 0 6))

private def subC_86 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 0 8) (.l1 15 0 1) (.l1 7 0 8) (.l1 7 0 1))
    (.s1 (.l1 1 2 6) (.l1 1 2 6) (.l1 12 0 2) (.l1 15 0 1))
    (.l1 1 2 8)
    (.s1 (.l1 13 0 2) (.l1 9 6 2) (.l1 13 0 2) (.l1 1 2 6)))

private def subC_87 : CertTreeC :=
  (.s2
    (.s1 (.l2 7 7 8 0 6) (.l1 11 0 2) (.l2 1 2 1 2 4) (.l1 12 0 2))
    (.s1 (.l1 9 4 2) (.l1 5 0 4) (.l1 5 0 4) (.l1 5 0 4))
    (.s1 (.l1 4 2 6) (.l1 3 2 6) (.l1 7 0 6) (.l1 7 0 6))
    (.l2 9 5 2 1 2))

private def subC_88 : CertTreeC :=
  (.s2
    (.s1 (.l1 12 0 2) (.l1 3 2 1) (.l1 1 2 1) (.l1 3 2 1))
    (.s1 (.l1 7 0 4) (.l1 15 0 1) (.l1 7 0 4) (.l1 15 0 1))
    (.s1 (.l1 12 0 2) (.l1 3 2 8) (.l1 15 0 6) (.l2 13 0 4 0 5))
    (.s1 (.l1 1 2 6) (.l1 1 2 6) (.l1 12 0 2) (.l1 15 0 4)))

private def subC_89 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 6 2) (.l1 9 6 2) (.l1 1 2 6) (.l1 6 0 4))
    (.l1 15 0 9)
    (.l1 0 2 6)
    (.s1 (.l1 9 6 2) (.l2 13 0 1 8 9) (.l2 12 5 9 8 2) (.l2 13 0 9 0 9)))

private def subC_90 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 6 2) (.l1 7 0 1) (.l1 7 0 4) (.l1 7 0 4))
    (.l1 15 0 9)
    (.s1 (.l1 9 6 2) (.l1 1 2 6) (.l1 1 2 6) (.l1 0 2 6))
    (.l2 13 3 9 0 9))

private def subC_91 : CertTreeC :=
  (.s2
    (.s1 (.l2 5 0 4 7 4) (.l1 5 0 4) (.l2 4 3 6 7 4) (.l1 7 0 4))
    (.l2 7 3 1 0 5)
    (.l2 9 5 2 8 2)
    (.s1 (.l2 9 6 2 6 2) (.l2 13 0 9 0 9) (.l2 5 3 6 3 6) (.l2 7 0 4 0 4)))

private def subC_92 : CertTreeC :=
  (.s2
    (.l1 7 0 4)
    (.l2 7 3 1 0 4)
    (.s1 (.l2 13 0 2 0 2) (.l1 7 0 4) (.l1 7 0 4) (.l1 15 0 4))
    (.l2 13 3 1 3 9))

private def subC_93 : CertTreeC :=
  (.s2
    (.l1 6 3 1)
    (.l1 7 3 1)
    (.s1 (.l1 5 5 1) (.l1 7 5 1) (.l1 5 2 1) (.l1 5 5 1))
    (.l2 5 5 1 2 1))

private def subC_94 : CertTreeC :=
  (.s2 (.l1 7 3 1) (.l1 7 3 1) (.l1 7 5 1) (.l1 7 5 1))

private def subC_95 : CertTreeC :=
  (.s2 (.l1 6 3 1) (.l1 7 3 1) (.l1 5 2 1) (.l1 6 3 1))

private def subC_96 : CertTreeC :=
  (.s2
    (.s1 (.l1 8 3 8) (.l1 8 5 1) (.l1 5 3 4) (.l1 6 2 4))
    (.l1 7 3 1)
    (.l1 6 5 1)
    (.l2 7 5 4 3 1))

private def subC_97 : CertTreeC :=
  (.s2
    (.s1 (.l1 15 5 1) (.l1 15 3 1) (.l1 7 3 1) (.l1 7 3 1))
    (.l1 7 3 9)
    (.s1 (.l2 13 5 1 6 1) (.l1 7 3 1) (.l1 5 3 1) (.l1 7 3 1))
    (.l1 15 3 9))

private def subC_98 : CertTreeC :=
  (.s2
    (.l2 15 3 1 3 4)
    (.l1 7 3 9)
    (.s1 (.l1 13 3 1) (.l1 15 3 1) (.l1 13 3 4) (.l1 13 3 4))
    (.l1 13 3 1))

private def subC_99 : CertTreeC :=
  (.s2 (.l1 5 3 1) (.l1 7 3 1) (.l1 8 3 4) (.l1 7 3 1))

private def subC_100 : CertTreeC :=
  (.s2 (.l1 15 3 4) (.l2 7 0 1 5 1) (.l1 15 3 4) (.l1 15 3 1))

private def subC_101 : CertTreeC :=
  (.l2 8 0 4 0 1)

private def subC_102 : CertTreeC :=
  (.s1 (.l1 7 0 1) (.l2 15 0 4 0 1) (.l1 15 0 1) (.l2 15 0 4 0 1))

private def subC_103 : CertTreeC :=
  (.s1 (.l1 2 2 8) (.l1 2 2 8) (.l1 3 2 8) (.l1 1 2 8))

private def subC_104 : CertTreeC :=
  (.s1
    (.l2 1 2 6 2 8)
    (.s2 (.l2 5 5 8 0 8) (.l2 1 5 6 2 8) (.l1 1 2 8) (.l1 1 2 8))
    (.l1 1 2 8)
    (.l1 1 2 8))

private def subC_105 : CertTreeC :=
  (.l2 5 5 8 5 1)

private def subC_106 : CertTreeC :=
  (.s1
    (.l2 8 5 4 0 1)
    (.l2 5 5 7 2 1)
    (.s2 (.l1 8 5 1) (.l1 5 5 1) (.l2 5 5 8 2 1) (.l2 7 5 4 3 1))
    (.s2 (.l1 5 5 8) (.l1 15 5 4) (.l2 5 5 8 2 1) (.l2 7 5 4 3 1)))

private def subC_107 : CertTreeC :=
  (.s1 (.l1 5 5 8) (.l1 5 5 8) (.l1 1 2 8) (.l1 5 5 8))

private def subC_108 : CertTreeC :=
  (.s2 (.l2 15 5 4 0 1) (.l2 3 5 7 2 8) (.l1 2 5 8) (.l2 9 8 4 8 9))

private def subC_109 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 5 8) (.l1 5 5 7) (.l1 5 5 8) (.l1 5 5 8))
    (.l2 5 5 7 2 1)
    (.l1 5 2 8)
    (.l2 9 8 4 8 9))

private def subC_110 : CertTreeC :=
  (.s2 (.l1 0 2 8) (.l1 13 0 4) (.l1 13 0 4) (.l1 15 0 4))

private def subC_111 : CertTreeC :=
  (.s2 (.l1 3 2 7) (.l1 4 2 7) (.l1 5 2 8) (.l1 3 2 8))

private def subC_112 : CertTreeC :=
  (.s2
    (.l2 3 2 8 2 1)
    (.s1
      (.l1 7 0 1)
      (.l2 15 0 4 0 1)
      (.l1 14 0 4)
      (.s2 (.l1 5 2 1) (.l1 13 0 4) (.l1 5 2 1) (.l1 13 0 4)))
    (.s1 (.l1 4 2 8) (.l1 1 2 8) (.l1 1 2 8) (.l1 4 2 1))
    (.s1 (.l1 15 0 4) (.l1 13 0 4) (.l1 13 0 4) (.l1 13 0 4)))

private def subC_113 : CertTreeC :=
  (.l2 4 5 8 2 1)

private def subC_114 : CertTreeC :=
  (.s1
    (.s2 (.l1 4 2 1) (.l2 5 5 8 2 1) (.l1 4 2 1) (.l1 13 0 4))
    (.l2 6 5 4 2 1)
    (.l2 6 5 4 3 1)
    (.l2 6 5 4 2 1))

private def subC_115 : CertTreeC :=
  (.s1 (.l1 1 2 8) (.l1 4 2 8) (.l1 4 2 1) (.l1 4 2 1))

private def subC_116 : CertTreeC :=
  (.s1 (.l1 2 2 8) (.l1 4 2 8) (.l1 13 0 4) (.l1 1 2 7))

private def subC_117 : CertTreeC :=
  (.s1
    (.l1 7 0 1)
    (.s2 (.l2 13 3 1 6 1) (.l1 13 3 1) (.l1 8 0 1) (.l1 13 3 9))
    (.l1 8 0 1)
    (.s2 (.l1 13 0 1) (.l1 13 3 1) (.l1 15 0 1) (.l1 15 3 4)))

private def subC_118 : CertTreeC :=
  (.s1 (.l1 13 3 9) (.l1 13 3 9) (.l1 13 3 9) (.l1 15 3 1))

private def subC_119 : CertTreeC :=
  (.s2 (.l1 1 2 6) (.l2 13 3 1 0 9) (.l1 1 2 6) (.l2 13 3 9 0 9))

private def subC_120 : CertTreeC :=
  (.s2 (.l2 13 3 4 0 9) (.l2 13 3 1 0 9) (.l2 13 3 4 0 9) (.l1 12 3 9))

private def subC_121 : CertTreeC :=
  (.s2 (.l1 1 2 6) (.l2 13 3 1 0 9) (.l1 1 2 6) (.l1 9 3 2))

private def subC_122 : CertTreeC :=
  (.l2 13 3 4 0 9)

private def subC_123 : CertTreeC :=
  (.l2 13 3 1 0 9)

private def subC_124 : CertTreeC :=
  (.s1
    (.s2
      (.l1 15 3 1)
      (.l1 13 3 1)
      (.s1 (.l2 13 3 4 6 1) (.l2 13 3 4 6 1) (.l2 13 3 4 3 1) (.l1 13 3 4))
      (.l2 13 3 4 3 9))
    (.l1 12 3 4)
    (.l1 14 3 4)
    (.l1 13 3 4))

private def subC_125 : CertTreeC :=
  (.s1 (.l1 13 3 9) (.l1 15 3 9) (.l1 15 3 1) (.l1 15 3 4))

private def subC_126 : CertTreeC :=
  (.s1
    (.l2 14 3 4 0 9)
    (.s2 (.l1 4 2 7) (.l1 13 3 4) (.l2 13 6 4 0 9) (.l1 11 8 4))
    (.l2 13 3 4 0 9)
    (.s2 (.l1 13 3 4) (.l1 13 3 4) (.l2 13 6 4 0 9) (.l1 12 8 4)))

private def subC_127 : CertTreeC :=
  (.s1 (.l1 13 3 9) (.l1 15 3 4) (.l1 15 3 4) (.l1 15 3 4))

private def subC_128 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 0 1) (.l1 15 0 1) (.l1 5 3 4) (.l1 13 0 1))
    (.l2 13 3 1 3 9)
    (.s1 (.l1 7 0 4) (.l2 13 3 4 0 9) (.l1 15 0 4) (.l1 7 0 4))
    (.s1 (.l1 11 3 2) (.l2 13 3 2 3 9) (.l1 13 3 2) (.l1 12 3 2)))

private def subC_129 : CertTreeC :=
  (.s2
    (.l1 15 3 4)
    (.s1 (.l1 15 3 4) (.l1 7 3 4) (.l1 7 3 4) (.l1 15 3 4))
    (.s1 (.l2 13 3 4 0 9) (.l1 14 3 4) (.l1 15 0 4) (.l1 1 2 7))
    (.l1 15 3 4))

private theorem chkC_0 :
    checkTreeC 0 2 2 0 0 1 0 0 subC_0 = true := by
  decide +kernel

private theorem chkC_1 :
    checkTreeC 0 2 2 0 1 1 0 0 subC_1 = true := by
  decide +kernel

private theorem chkC_2 :
    checkTreeC 0 2 2 1 0 2 0 0 subC_2 = true := by
  decide +kernel

private theorem chkC_3 :
    checkTreeC 0 2 2 1 0 2 0 1 subC_3 = true := by
  decide +kernel

private theorem chkC_4 :
    checkTreeC 0 2 2 1 0 2 1 0 subC_4 = true := by
  decide +kernel

private theorem chkC_5 :
    checkTreeC 0 2 2 1 0 2 1 1 subC_5 = true := by
  decide +kernel

private theorem chkC_6 :
    checkTreeC 0 2 2 1 1 2 0 0 subC_6 = true := by
  decide +kernel

private theorem chkC_7 :
    checkTreeC 0 2 2 1 1 2 0 1 subC_7 = true := by
  decide +kernel

private theorem chkC_8 :
    checkTreeC 0 2 2 1 1 2 1 0 subC_8 = true := by
  decide +kernel

private theorem chkC_9 :
    checkTreeC 0 2 2 1 1 2 1 1 subC_9 = true := by
  decide +kernel

private theorem chkC_10 :
    checkTreeC 0 2 2 0 0 1 0 1 subC_10 = true := by
  decide +kernel

private theorem chkC_11 :
    checkTreeC 0 2 2 0 1 1 0 1 subC_11 = true := by
  decide +kernel

private theorem chkC_12 :
    checkTreeC 0 2 2 1 0 2 0 2 subC_12 = true := by
  decide +kernel

private theorem chkC_13 :
    checkTreeC 0 2 2 1 0 2 0 3 subC_13 = true := by
  decide +kernel

private theorem chkC_14 :
    checkTreeC 0 2 2 1 0 2 1 2 subC_14 = true := by
  decide +kernel

private theorem chkC_15 :
    checkTreeC 0 2 2 1 0 2 1 3 subC_15 = true := by
  decide +kernel

private theorem chkC_16 :
    checkTreeC 0 2 2 1 1 2 0 2 subC_16 = true := by
  decide +kernel

private theorem chkC_17 :
    checkTreeC 0 2 2 1 1 2 0 3 subC_17 = true := by
  decide +kernel

private theorem chkC_18 :
    checkTreeC 0 2 2 1 1 2 1 2 subC_18 = true := by
  decide +kernel

private theorem chkC_19 :
    checkTreeC 0 2 2 1 1 2 1 3 subC_19 = true := by
  decide +kernel

private theorem chkC_20 :
    checkTreeC 0 2 2 0 0 1 1 0 subC_20 = true := by
  decide +kernel

private theorem chkC_21 :
    checkTreeC 0 2 2 0 1 1 1 0 subC_21 = true := by
  decide +kernel

private theorem chkC_22 :
    checkTreeC 0 2 2 1 0 1 1 0 subC_22 = true := by
  decide +kernel

private theorem chkC_23 :
    checkTreeC 0 2 2 1 1 1 1 0 subC_23 = true := by
  decide +kernel

private theorem chkC_24 :
    checkTreeC 0 2 2 0 0 1 1 1 subC_24 = true := by
  decide +kernel

private theorem chkC_25 :
    checkTreeC 0 2 2 0 1 1 1 1 subC_25 = true := by
  decide +kernel

private theorem chkC_26 :
    checkTreeC 0 2 2 1 0 1 1 1 subC_26 = true := by
  decide +kernel

private theorem chkC_27 :
    checkTreeC 0 2 2 1 1 1 1 1 subC_27 = true := by
  decide +kernel

private theorem chkC_28 :
    checkTreeC 0 2 2 0 2 1 0 0 subC_28 = true := by
  decide +kernel

private theorem chkC_29 :
    checkTreeC 0 2 2 0 3 1 0 0 subC_29 = true := by
  decide +kernel

private theorem chkC_30 :
    checkTreeC 0 2 2 1 2 1 0 0 subC_30 = true := by
  decide +kernel

private theorem chkC_31 :
    checkTreeC 0 2 2 1 3 1 0 0 subC_31 = true := by
  decide +kernel

private theorem chkC_32 :
    checkTreeC 0 2 2 0 2 1 0 1 subC_32 = true := by
  decide +kernel

private theorem chkC_33 :
    checkTreeC 0 2 2 0 3 1 0 1 subC_33 = true := by
  decide +kernel

private theorem chkC_34 :
    checkTreeC 0 2 2 1 2 1 0 1 subC_34 = true := by
  decide +kernel

private theorem chkC_35 :
    checkTreeC 0 2 2 1 3 1 0 1 subC_35 = true := by
  decide +kernel

private theorem chkC_36 :
    checkTreeC 0 2 2 0 2 1 1 0 subC_36 = true := by
  decide +kernel

private theorem chkC_37 :
    checkTreeC 0 2 2 0 3 1 1 0 subC_37 = true := by
  decide +kernel

private theorem chkC_38 :
    checkTreeC 0 2 2 1 2 2 2 0 subC_38 = true := by
  decide +kernel

private theorem chkC_39 :
    checkTreeC 0 2 2 1 2 2 2 1 subC_39 = true := by
  decide +kernel

private theorem chkC_40 :
    checkTreeC 0 2 2 1 2 2 3 0 subC_40 = true := by
  decide +kernel

private theorem chkC_41 :
    checkTreeC 0 2 3 2 4 2 3 1 subC_41 = true := by
  decide +kernel

private theorem chkC_42 :
    checkTreeC 0 2 3 2 5 2 3 1 subC_42 = true := by
  decide +kernel

private theorem chkC_43 :
    checkTreeC 0 2 3 3 4 2 3 1 subC_43 = true := by
  decide +kernel

private theorem chkC_44 :
    checkTreeC 0 2 3 3 5 2 3 1 subC_44 = true := by
  decide +kernel

private theorem chkC_45 :
    checkTreeC 0 2 2 1 3 2 2 0 subC_45 = true := by
  decide +kernel

private theorem chkC_46 :
    checkTreeC 0 2 2 1 3 2 2 1 subC_46 = true := by
  decide +kernel

private theorem chkC_47 :
    checkTreeC 0 2 2 1 3 2 3 0 subC_47 = true := by
  decide +kernel

private theorem chkC_48 :
    checkTreeC 0 2 2 1 3 2 3 1 subC_48 = true := by
  decide +kernel

private theorem chkC_49 :
    checkTreeC 0 2 2 0 2 1 1 1 subC_49 = true := by
  decide +kernel

private theorem chkC_50 :
    checkTreeC 0 2 2 0 3 2 2 2 subC_50 = true := by
  decide +kernel

private theorem chkC_51 :
    checkTreeC 0 2 2 0 3 2 2 3 subC_51 = true := by
  decide +kernel

private theorem chkC_52 :
    checkTreeC 0 2 2 0 3 2 3 2 subC_52 = true := by
  decide +kernel

private theorem chkC_53 :
    checkTreeC 0 2 2 0 3 2 3 3 subC_53 = true := by
  decide +kernel

private theorem chkC_54 :
    checkTreeC 0 2 2 1 2 2 2 2 subC_54 = true := by
  decide +kernel

private theorem chkC_55 :
    checkTreeC 0 2 2 1 2 2 2 3 subC_55 = true := by
  decide +kernel

private theorem chkC_56 :
    checkTreeC 0 2 2 1 2 2 3 2 subC_56 = true := by
  decide +kernel

private theorem chkC_57 :
    checkTreeC 0 2 2 1 2 2 3 3 subC_57 = true := by
  decide +kernel

private theorem chkC_58 :
    checkTreeC 0 2 2 1 3 2 2 2 subC_58 = true := by
  decide +kernel

private theorem chkC_59 :
    checkTreeC 0 2 2 1 3 2 2 3 subC_59 = true := by
  decide +kernel

private theorem chkC_60 :
    checkTreeC 0 2 3 2 6 2 3 2 subC_60 = true := by
  decide +kernel

private theorem chkC_61 :
    checkTreeC 0 2 3 2 7 2 3 2 subC_61 = true := by
  decide +kernel

private theorem chkC_62 :
    checkTreeC 0 2 3 3 6 2 3 2 subC_62 = true := by
  decide +kernel

private theorem chkC_63 :
    checkTreeC 0 2 3 3 7 2 3 2 subC_63 = true := by
  decide +kernel

private theorem chkC_64 :
    checkTreeC 0 2 2 1 3 2 3 3 subC_64 = true := by
  decide +kernel

private theorem chkC_65 :
    checkTreeC 0 2 2 2 0 2 0 0 subC_65 = true := by
  decide +kernel

private theorem chkC_66 :
    checkTreeC 0 2 2 2 0 2 0 1 subC_66 = true := by
  decide +kernel

private theorem chkC_67 :
    checkTreeC 0 2 2 2 0 2 1 0 subC_67 = true := by
  decide +kernel

private theorem chkC_68 :
    checkTreeC 0 2 2 2 0 2 1 1 subC_68 = true := by
  decide +kernel

private theorem chkC_69 :
    checkTreeC 0 2 2 2 1 2 0 0 subC_69 = true := by
  decide +kernel

private theorem chkC_70 :
    checkTreeC 0 2 2 2 1 2 0 1 subC_70 = true := by
  decide +kernel

private theorem chkC_71 :
    checkTreeC 0 2 2 2 1 2 1 0 subC_71 = true := by
  decide +kernel

private theorem chkC_72 :
    checkTreeC 0 2 2 2 1 2 1 1 subC_72 = true := by
  decide +kernel

private theorem chkC_73 :
    checkTreeC 0 2 2 3 0 1 0 0 subC_73 = true := by
  decide +kernel

private theorem chkC_74 :
    checkTreeC 0 2 2 3 1 1 0 0 subC_74 = true := by
  decide +kernel

private theorem chkC_75 :
    checkTreeC 0 2 2 2 0 2 0 2 subC_75 = true := by
  decide +kernel

private theorem chkC_76 :
    checkTreeC 0 2 2 2 0 2 0 3 subC_76 = true := by
  decide +kernel

private theorem chkC_77 :
    checkTreeC 0 2 2 2 0 2 1 2 subC_77 = true := by
  decide +kernel

private theorem chkC_78 :
    checkTreeC 0 2 2 2 0 2 1 3 subC_78 = true := by
  decide +kernel

private theorem chkC_79 :
    checkTreeC 0 2 2 2 1 2 0 2 subC_79 = true := by
  decide +kernel

private theorem chkC_80 :
    checkTreeC 0 2 2 2 1 2 0 3 subC_80 = true := by
  decide +kernel

private theorem chkC_81 :
    checkTreeC 0 2 2 2 1 2 1 2 subC_81 = true := by
  decide +kernel

private theorem chkC_82 :
    checkTreeC 0 2 2 2 1 2 1 3 subC_82 = true := by
  decide +kernel

private theorem chkC_83 :
    checkTreeC 0 2 2 3 0 1 0 1 subC_83 = true := by
  decide +kernel

private theorem chkC_84 :
    checkTreeC 0 2 2 3 1 1 0 1 subC_84 = true := by
  decide +kernel

private theorem chkC_85 :
    checkTreeC 0 2 2 2 0 1 1 0 subC_85 = true := by
  decide +kernel

private theorem chkC_86 :
    checkTreeC 0 2 2 2 1 1 1 0 subC_86 = true := by
  decide +kernel

private theorem chkC_87 :
    checkTreeC 0 2 2 3 0 1 1 0 subC_87 = true := by
  decide +kernel

private theorem chkC_88 :
    checkTreeC 0 2 2 3 1 1 1 0 subC_88 = true := by
  decide +kernel

private theorem chkC_89 :
    checkTreeC 0 2 2 2 0 1 1 1 subC_89 = true := by
  decide +kernel

private theorem chkC_90 :
    checkTreeC 0 2 2 2 1 1 1 1 subC_90 = true := by
  decide +kernel

private theorem chkC_91 :
    checkTreeC 0 2 2 3 0 1 1 1 subC_91 = true := by
  decide +kernel

private theorem chkC_92 :
    checkTreeC 0 2 2 3 1 1 1 1 subC_92 = true := by
  decide +kernel

private theorem chkC_93 :
    checkTreeC 0 2 2 2 2 1 0 0 subC_93 = true := by
  decide +kernel

private theorem chkC_94 :
    checkTreeC 0 2 2 2 3 1 0 0 subC_94 = true := by
  decide +kernel

private theorem chkC_95 :
    checkTreeC 0 2 2 3 2 1 0 0 subC_95 = true := by
  decide +kernel

private theorem chkC_96 :
    checkTreeC 0 2 2 3 3 1 0 0 subC_96 = true := by
  decide +kernel

private theorem chkC_97 :
    checkTreeC 0 2 2 2 2 1 0 1 subC_97 = true := by
  decide +kernel

private theorem chkC_98 :
    checkTreeC 0 2 2 2 3 1 0 1 subC_98 = true := by
  decide +kernel

private theorem chkC_99 :
    checkTreeC 0 2 2 3 2 1 0 1 subC_99 = true := by
  decide +kernel

private theorem chkC_100 :
    checkTreeC 0 2 2 3 3 1 0 1 subC_100 = true := by
  decide +kernel

private theorem chkC_101 :
    checkTreeC 0 2 2 2 2 2 2 0 subC_101 = true := by
  decide +kernel

private theorem chkC_102 :
    checkTreeC 0 2 2 2 2 2 2 1 subC_102 = true := by
  decide +kernel

private theorem chkC_103 :
    checkTreeC 0 2 2 2 2 2 3 0 subC_103 = true := by
  decide +kernel

private theorem chkC_104 :
    checkTreeC 0 2 2 2 2 2 3 1 subC_104 = true := by
  decide +kernel

private theorem chkC_105 :
    checkTreeC 0 2 2 2 3 2 2 0 subC_105 = true := by
  decide +kernel

private theorem chkC_106 :
    checkTreeC 0 2 2 2 3 2 2 1 subC_106 = true := by
  decide +kernel

private theorem chkC_107 :
    checkTreeC 0 2 2 2 3 2 3 0 subC_107 = true := by
  decide +kernel

private theorem chkC_108 :
    checkTreeC 0 2 3 4 6 2 3 1 subC_108 = true := by
  decide +kernel

private theorem chkC_109 :
    checkTreeC 0 2 3 4 7 2 3 1 subC_109 = true := by
  decide +kernel

private theorem chkC_110 :
    checkTreeC 0 2 3 5 6 2 3 1 subC_110 = true := by
  decide +kernel

private theorem chkC_111 :
    checkTreeC 0 2 3 5 7 2 3 1 subC_111 = true := by
  decide +kernel

private theorem chkC_112 :
    checkTreeC 0 2 2 3 2 1 1 0 subC_112 = true := by
  decide +kernel

private theorem chkC_113 :
    checkTreeC 0 2 2 3 3 2 2 0 subC_113 = true := by
  decide +kernel

private theorem chkC_114 :
    checkTreeC 0 2 2 3 3 2 2 1 subC_114 = true := by
  decide +kernel

private theorem chkC_115 :
    checkTreeC 0 2 2 3 3 2 3 0 subC_115 = true := by
  decide +kernel

private theorem chkC_116 :
    checkTreeC 0 2 2 3 3 2 3 1 subC_116 = true := by
  decide +kernel

private theorem chkC_117 :
    checkTreeC 0 2 2 2 2 2 2 2 subC_117 = true := by
  decide +kernel

private theorem chkC_118 :
    checkTreeC 0 2 2 2 2 2 2 3 subC_118 = true := by
  decide +kernel

private theorem chkC_119 :
    checkTreeC 0 2 3 4 4 2 3 2 subC_119 = true := by
  decide +kernel

private theorem chkC_120 :
    checkTreeC 0 2 3 4 5 2 3 2 subC_120 = true := by
  decide +kernel

private theorem chkC_121 :
    checkTreeC 0 2 3 5 4 2 3 2 subC_121 = true := by
  decide +kernel

private theorem chkC_122 :
    checkTreeC 0 2 3 5 5 2 3 2 subC_122 = true := by
  decide +kernel

private theorem chkC_123 :
    checkTreeC 0 2 2 2 2 2 3 3 subC_123 = true := by
  decide +kernel

private theorem chkC_124 :
    checkTreeC 0 2 2 2 3 2 2 2 subC_124 = true := by
  decide +kernel

private theorem chkC_125 :
    checkTreeC 0 2 2 2 3 2 2 3 subC_125 = true := by
  decide +kernel

private theorem chkC_126 :
    checkTreeC 0 2 2 2 3 2 3 2 subC_126 = true := by
  decide +kernel

private theorem chkC_127 :
    checkTreeC 0 2 2 2 3 2 3 3 subC_127 = true := by
  decide +kernel

private theorem chkC_128 :
    checkTreeC 0 2 2 3 2 1 1 1 subC_128 = true := by
  decide +kernel

private theorem chkC_129 :
    checkTreeC 0 2 2 3 3 1 1 1 subC_129 = true := by
  decide +kernel

/-- Complex-case certificate tree for chart pair `(0, 2)`. -/
def certTreeC_0_2 : CertTreeC :=
  (.s1
    (.s2
      (.s1 subC_0 subC_1 (.s2 subC_2 subC_3 subC_4 subC_5) (.s2 subC_6 subC_7 subC_8 subC_9))
      (.s1
        subC_10
        subC_11
        (.s2 subC_12 subC_13 subC_14 subC_15)
        (.s2 subC_16 subC_17 subC_18 subC_19))
      (.s1 subC_20 subC_21 subC_22 subC_23)
      (.s1 subC_24 subC_25 subC_26 subC_27))
    (.s2
      (.s1 subC_28 subC_29 subC_30 subC_31)
      (.s1 subC_32 subC_33 subC_34 subC_35)
      (.s1
        subC_36
        subC_37
        (.s2 subC_38 subC_39 subC_40 (.s1 subC_41 subC_42 subC_43 subC_44))
        (.s2 subC_45 subC_46 subC_47 subC_48))
      (.s1
        subC_49
        (.s2 subC_50 subC_51 subC_52 subC_53)
        (.s2 subC_54 subC_55 subC_56 subC_57)
        (.s2 subC_58 subC_59 (.s1 subC_60 subC_61 subC_62 subC_63) subC_64)))
    (.s2
      (.s1
        (.s2 subC_65 subC_66 subC_67 subC_68)
        (.s2 subC_69 subC_70 subC_71 subC_72)
        subC_73
        subC_74)
      (.s1
        (.s2 subC_75 subC_76 subC_77 subC_78)
        (.s2 subC_79 subC_80 subC_81 subC_82)
        subC_83
        subC_84)
      (.s1 subC_85 subC_86 subC_87 subC_88)
      (.s1 subC_89 subC_90 subC_91 subC_92))
    (.s2
      (.s1 subC_93 subC_94 subC_95 subC_96)
      (.s1 subC_97 subC_98 subC_99 subC_100)
      (.s1
        (.s2 subC_101 subC_102 subC_103 subC_104)
        (.s2 subC_105 subC_106 subC_107 (.s1 subC_108 subC_109 subC_110 subC_111))
        subC_112
        (.s2 subC_113 subC_114 subC_115 subC_116))
      (.s1
        (.s2 subC_117 subC_118 (.s1 subC_119 subC_120 subC_121 subC_122) subC_123)
        (.s2 subC_124 subC_125 subC_126 subC_127)
        subC_128
        subC_129)))

/-- Kernel verification of `certTreeC_0_2`. -/
theorem certC_0_2_valid :
    checkTreeC 0 2 0 0 0 0 0 0 certTreeC_0_2 = true :=
  (checkTreeC_s1
    (checkTreeC_s2
      (checkTreeC_s1
        chkC_0
        chkC_1
        (checkTreeC_s2 chkC_2 chkC_3 chkC_4 chkC_5)
        (checkTreeC_s2 chkC_6 chkC_7 chkC_8 chkC_9))
      (checkTreeC_s1
        chkC_10
        chkC_11
        (checkTreeC_s2 chkC_12 chkC_13 chkC_14 chkC_15)
        (checkTreeC_s2 chkC_16 chkC_17 chkC_18 chkC_19))
      (checkTreeC_s1 chkC_20 chkC_21 chkC_22 chkC_23)
      (checkTreeC_s1 chkC_24 chkC_25 chkC_26 chkC_27))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_28 chkC_29 chkC_30 chkC_31)
      (checkTreeC_s1 chkC_32 chkC_33 chkC_34 chkC_35)
      (checkTreeC_s1
        chkC_36
        chkC_37
        (checkTreeC_s2 chkC_38 chkC_39 chkC_40 (checkTreeC_s1 chkC_41 chkC_42 chkC_43 chkC_44))
        (checkTreeC_s2 chkC_45 chkC_46 chkC_47 chkC_48))
      (checkTreeC_s1
        chkC_49
        (checkTreeC_s2 chkC_50 chkC_51 chkC_52 chkC_53)
        (checkTreeC_s2 chkC_54 chkC_55 chkC_56 chkC_57)
        (checkTreeC_s2 chkC_58 chkC_59 (checkTreeC_s1 chkC_60 chkC_61 chkC_62 chkC_63) chkC_64)))
    (checkTreeC_s2
      (checkTreeC_s1
        (checkTreeC_s2 chkC_65 chkC_66 chkC_67 chkC_68)
        (checkTreeC_s2 chkC_69 chkC_70 chkC_71 chkC_72)
        chkC_73
        chkC_74)
      (checkTreeC_s1
        (checkTreeC_s2 chkC_75 chkC_76 chkC_77 chkC_78)
        (checkTreeC_s2 chkC_79 chkC_80 chkC_81 chkC_82)
        chkC_83
        chkC_84)
      (checkTreeC_s1 chkC_85 chkC_86 chkC_87 chkC_88)
      (checkTreeC_s1 chkC_89 chkC_90 chkC_91 chkC_92))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_93 chkC_94 chkC_95 chkC_96)
      (checkTreeC_s1 chkC_97 chkC_98 chkC_99 chkC_100)
      (checkTreeC_s1
        (checkTreeC_s2 chkC_101 chkC_102 chkC_103 chkC_104)
        (checkTreeC_s2
          chkC_105
          chkC_106
          chkC_107
          (checkTreeC_s1 chkC_108 chkC_109 chkC_110 chkC_111))
        chkC_112
        (checkTreeC_s2 chkC_113 chkC_114 chkC_115 chkC_116))
      (checkTreeC_s1
        (checkTreeC_s2
          chkC_117
          chkC_118
          (checkTreeC_s1 chkC_119 chkC_120 chkC_121 chkC_122)
          chkC_123)
        (checkTreeC_s2 chkC_124 chkC_125 chkC_126 chkC_127)
        chkC_128
        chkC_129)))

end Papers.arxiv_2611_11577
