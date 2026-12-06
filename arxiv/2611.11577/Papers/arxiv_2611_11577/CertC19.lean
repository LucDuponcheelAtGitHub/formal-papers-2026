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
# Complex-Case Separation Certificate for Chart Pair `(3, 1)`

Kernel-verified separation certificate tree for chart pair `c₁ = 3`, `c₂ = 1`.

## Main declarations

- `Papers.arxiv_2611_11577.certTreeC_3_1`: certificate tree.
- `Papers.arxiv_2611_11577.certC_3_1_valid`: kernel check `checkTreeC` returns `true`.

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
    (.s1 (.l1 13 5 1) (.l1 13 3 9) (.l1 13 3 7) (.l1 13 6 9))
    (.l1 12 6 7)
    (.l1 13 5 7)
    (.l1 12 5 7))

private def subC_1 : CertTreeC :=
  (.s2
    (.l1 13 3 9)
    (.l1 13 5 9)
    (.s1 (.l1 15 5 1) (.l1 15 3 9) (.l1 14 3 7) (.l2 13 3 7 3 7))
    (.l1 13 5 9))

private def subC_2 : CertTreeC :=
  (.s2 (.l1 12 6 7) (.l1 9 6 7) (.l1 13 3 7) (.l2 11 5 7 6 7))

private def subC_3 : CertTreeC :=
  (.s2
    (.l1 12 3 9)
    (.l2 11 3 9 6 9)
    (.l2 12 3 7 6 7)
    (.s1 (.l2 13 5 1 5 9) (.l2 13 5 9 5 9) (.l1 11 6 7) (.l2 11 0 7 6 7)))

private def subC_4 : CertTreeC :=
  (.s2
    (.l1 12 5 7)
    (.s1 (.l1 11 5 0) (.l1 9 5 9) (.l1 9 5 7) (.l1 12 5 7))
    (.l1 9 6 9)
    (.s1 (.l1 12 6 7) (.l1 11 6 7) (.l1 12 6 7) (.l1 12 6 7)))

private def subC_5 : CertTreeC :=
  (.l2 15 5 7 5 0)

private def subC_6 : CertTreeC :=
  (.s1 (.l1 13 5 7) (.l1 13 5 7) (.l1 13 5 7) (.l1 13 5 7))

private def subC_7 : CertTreeC :=
  (.s1 (.l1 13 5 9) (.l1 13 5 9) (.l2 13 5 9 5 7) (.l2 13 5 9 5 7))

private def subC_8 : CertTreeC :=
  (.s1 (.l2 1 7 8 7 4) (.l2 1 7 8 7 4) (.l2 12 5 7 6 7) (.l2 1 7 8 7 4))

private def subC_9 : CertTreeC :=
  (.s2
    (.l1 9 6 7)
    (.s1 (.l1 13 6 7) (.l1 12 5 7) (.l1 12 6 7) (.l1 9 6 7))
    (.l1 11 6 9)
    (.l1 9 6 7))

private def subC_10 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 6 9) (.l2 13 5 2 5 7) (.l1 12 6 7) (.l1 0 7 8))
    (.s1 (.l1 12 5 7) (.l1 13 5 7) (.l1 11 6 7) (.l1 11 5 7))
    (.l2 11 5 9 6 7)
    (.l1 9 4 7))

private def subC_11 : CertTreeC :=
  (.l1 15 3 7)

private def subC_12 : CertTreeC :=
  (.s1
    (.l2 13 5 9 3 7)
    (.l2 13 5 9 3 7)
    (.s2 (.l1 13 3 7) (.l2 13 5 1 3 7) (.l1 7 3 1) (.l1 7 3 8))
    (.l2 13 5 9 3 7))

private def subC_13 : CertTreeC :=
  (.s1 (.l2 7 5 1 5 8) (.l1 15 3 1) (.l1 7 3 1) (.l1 15 3 7))

private def subC_14 : CertTreeC :=
  (.l2 15 3 1 3 7)

private def subC_15 : CertTreeC :=
  (.s2
    (.l2 7 5 1 3 8)
    (.s1 (.l1 7 3 8) (.l1 5 3 8) (.l2 7 3 1 3 0) (.l2 7 3 1 3 0))
    (.l2 5 5 1 5 8)
    (.l1 6 3 8))

private def subC_16 : CertTreeC :=
  (.s2
    (.l1 13 3 7)
    (.s1 (.l2 9 4 9 4 7) (.l2 15 3 7 3 7) (.l1 1 9 4) (.l1 1 9 4))
    (.s1 (.l1 7 3 1) (.l1 15 3 7) (.l1 15 3 1) (.l1 13 3 7))
    (.l1 9 4 9))

private def subC_17 : CertTreeC :=
  (.s2
    (.l2 3 0 4 2 4)
    (.l2 9 0 9 4 9)
    (.l2 5 5 4 3 8)
    (.s1 (.l1 7 3 8) (.l1 5 3 8) (.l1 9 4 9) (.l1 2 2 4)))

private def subC_18 : CertTreeC :=
  (.s2
    (.l1 10 6 9)
    (.l1 10 6 9)
    (.s1 (.l1 7 3 8) (.l1 5 3 8) (.l1 11 4 9) (.l1 9 4 9))
    (.s1 (.l1 9 6 9) (.l1 11 6 9) (.l1 9 6 9) (.l1 9 6 9)))

private def subC_19 : CertTreeC :=
  (.s2
    (.l2 12 5 9 6 9)
    (.s1 (.l1 12 6 9) (.l2 11 6 9 6 7) (.l2 11 6 9 6 7) (.l2 9 4 9 6 7))
    (.s1 (.l1 5 3 8) (.l1 5 3 8) (.l1 9 4 9) (.l1 15 3 9))
    (.s1 (.l1 11 6 9) (.l1 5 3 4) (.l1 9 6 9) (.l1 5 3 4)))

private def subC_20 : CertTreeC :=
  (.s2 (.l1 11 6 9) (.l1 9 6 9) (.l1 9 4 9) (.l1 9 6 9))

private def subC_21 : CertTreeC :=
  (.s2
    (.l1 9 4 9)
    (.l1 1 7 4)
    (.l1 4 3 4)
    (.s1 (.l1 10 4 9) (.l1 5 3 4) (.l1 9 4 9) (.l1 5 3 4)))

private def subC_22 : CertTreeC :=
  (.s2
    (.l2 13 3 1 3 9)
    (.l1 14 5 9)
    (.l2 15 3 1 5 9)
    (.s1 (.l1 13 5 9) (.l1 15 5 9) (.l2 15 5 1 5 0) (.l2 15 5 1 5 0)))

private def subC_23 : CertTreeC :=
  (.s1 (.l1 7 5 1) (.l2 15 3 1 3 9) (.l1 7 5 4) (.l1 15 5 1))

private def subC_24 : CertTreeC :=
  (.l2 7 5 1 5 4)

private def subC_25 : CertTreeC :=
  (.l1 7 5 4)

private def subC_26 : CertTreeC :=
  (.s1
    (.l2 5 3 8 5 4)
    (.l2 5 3 8 5 4)
    (.l2 5 3 8 5 4)
    (.s2 (.l1 15 5 1) (.l1 15 5 9) (.l1 5 5 4) (.l2 5 3 1 5 4)))

private def subC_27 : CertTreeC :=
  (.s2
    (.l2 13 3 7 5 9)
    (.s1 (.l1 13 5 9) (.l1 15 5 9) (.l1 10 6 7) (.l1 1 7 8))
    (.l2 11 0 7 6 7)
    (.l2 1 0 8 7 8))

private def subC_28 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 5 4) (.l1 15 5 1) (.l1 5 5 4) (.l1 7 5 1))
    (.l1 1 7 8)
    (.l1 5 5 4)
    (.s1 (.l2 7 5 4 5 4) (.l2 1 7 8 7 4) (.l1 9 8 7) (.l1 9 8 7)))

private def subC_29 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 5 9) (.l1 13 5 9) (.l1 7 5 8) (.l1 1 7 8))
    (.s1 (.l1 13 5 7) (.l1 3 2 8) (.l1 13 5 7) (.l1 1 2 8))
    (.l2 4 3 8 2 8)
    (.s1 (.l2 3 2 8 2 4) (.l1 4 2 8) (.l2 1 7 8 2 4) (.l2 3 2 8 2 4)))

private def subC_30 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 5 9) (.l1 15 5 9) (.l1 1 7 8) (.l1 3 7 8))
    (.s1 (.l1 3 2 8) (.l1 1 2 8) (.l1 1 2 8) (.l1 1 2 8))
    (.l1 2 2 8)
    (.l1 2 2 8))

private def subC_31 : CertTreeC :=
  (.s2
    (.l1 12 5 7)
    (.s1 (.l1 13 5 7) (.l1 2 7 8) (.l1 13 5 7) (.l1 1 7 8))
    (.l1 1 7 8)
    (.l1 9 4 7))

private def subC_32 : CertTreeC :=
  (.s2 (.l1 1 7 8) (.l1 1 2 8) (.l1 3 2 8) (.l1 1 2 8))

private def subC_33 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 3 1) (.l1 7 3 1) (.l2 5 5 4 5 4) (.l1 6 5 4))
    (.l1 5 3 8)
    (.l1 5 5 8)
    (.l1 5 3 8))

private def subC_34 : CertTreeC :=
  (.s2
    (.l1 5 3 4)
    (.l1 4 3 4)
    (.s1 (.l1 5 5 8) (.l1 5 3 1) (.l1 5 2 8) (.l1 5 5 4))
    (.l1 4 2 4))

private def subC_35 : CertTreeC :=
  (.s2
    (.l2 4 5 4 2 4)
    (.s1 (.l2 5 3 8 3 8) (.l2 5 3 1 3 8) (.l2 3 0 4 2 4) (.l1 3 2 4))
    (.l1 4 5 8)
    (.l2 3 5 8 2 8))

private def subC_36 : CertTreeC :=
  (.s2 (.l1 5 5 4) (.l2 3 3 4 2 4) (.l1 4 2 4) (.l1 1 2 4))

private def subC_37 : CertTreeC :=
  (.s1 (.l1 5 3 8) (.l1 5 3 8) (.l2 5 3 8 3 4) (.l2 5 3 8 3 4))

private def subC_38 : CertTreeC :=
  (.s1 (.l2 9 4 9 4 7) (.l2 9 4 9 4 7) (.l2 9 4 9 4 7) (.l2 4 3 4 2 4))

private def subC_39 : CertTreeC :=
  (.l2 7 3 4 3 0)

private def subC_40 : CertTreeC :=
  (.s1 (.l1 5 3 4) (.l1 5 3 4) (.l1 5 3 4) (.l1 5 3 4))

private def subC_41 : CertTreeC :=
  (.s2
    (.l1 1 2 8)
    (.s1 (.l1 3 2 4) (.l1 4 2 4) (.l1 4 2 4) (.l1 4 2 4))
    (.l1 4 3 4)
    (.s1 (.l1 1 3 8) (.l1 3 3 0) (.l1 4 3 4) (.l1 1 3 4)))

private def subC_42 : CertTreeC :=
  (.s2
    (.l2 3 3 8 2 4)
    (.l1 1 7 4)
    (.s1 (.l2 5 3 6 3 4) (.l1 1 2 8) (.l1 0 9 4) (.l1 4 2 4))
    (.s1 (.l1 5 3 4) (.l1 4 3 4) (.l1 3 3 4) (.l1 3 2 4)))

private def subC_43 : CertTreeC :=
  (.s2
    (.l1 3 2 8)
    (.l1 1 2 4)
    (.l1 1 2 4)
    (.s1 (.l1 4 3 4) (.l1 5 2 4) (.l1 1 2 4) (.l1 4 2 4)))

private def subC_44 : CertTreeC :=
  (.s2
    (.l1 12 3 9)
    (.l1 11 6 9)
    (.l2 0 7 4 7 8)
    (.s1 (.l1 1 7 4) (.l1 9 6 9) (.l1 12 3 9) (.l1 9 6 9)))

private def subC_45 : CertTreeC :=
  (.s2
    (.l1 9 6 7)
    (.l1 11 6 7)
    (.s1 (.l1 13 3 7) (.l1 12 3 7) (.l1 9 6 7) (.l2 9 8 7 6 7))
    (.l2 11 3 7 6 9))

private def subC_46 : CertTreeC :=
  (.s2
    (.l2 10 3 9 3 9)
    (.l1 9 6 9)
    (.s1 (.l1 13 3 9) (.l1 13 3 9) (.l1 13 3 9) (.l1 13 3 9))
    (.s1 (.l1 13 3 9) (.l1 9 6 9) (.l1 12 3 9) (.l1 10 3 9)))

private def subC_47 : CertTreeC :=
  (.s1 (.l1 13 6 9) (.l1 12 6 9) (.l1 13 6 9) (.l1 12 6 9))

private def subC_48 : CertTreeC :=
  (.l1 9 6 9)

private def subC_49 : CertTreeC :=
  (.s1
    (.l1 12 3 9)
    (.s2 (.l1 12 3 7) (.l1 9 8 9) (.l2 9 8 7 6 9) (.l2 12 3 7 6 9))
    (.l1 11 3 9)
    (.s2 (.l1 11 6 9) (.l1 9 8 9) (.l2 12 3 7 3 9) (.l1 1 9 8)))

private def subC_50 : CertTreeC :=
  (.l2 9 8 9 6 9)

private def subC_51 : CertTreeC :=
  (.s2 (.l1 9 6 9) (.l2 11 6 2 6 7) (.l1 9 6 9) (.l1 1 7 6))

private def subC_52 : CertTreeC :=
  (.s2 (.l1 9 6 7) (.l1 10 6 7) (.l1 9 6 9) (.l1 9 6 7))

private def subC_53 : CertTreeC :=
  (.s2
    (.s1 (.l2 11 6 2 6 9) (.l1 9 6 9) (.l1 1 0 6) (.l1 9 6 9))
    (.l1 1 0 6)
    (.l1 9 6 9)
    (.l1 9 6 2))

private def subC_54 : CertTreeC :=
  (.s2 (.l1 9 6 9) (.l2 9 6 2 4 7) (.l1 9 6 9) (.l1 9 6 2))

private def subC_55 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 3 7) (.l1 13 3 7) (.l1 13 3 7) (.l1 13 3 7))
    (.l1 13 3 9)
    (.s1 (.l2 3 5 4 9 4) (.l1 13 3 7) (.l1 1 2 4) (.l1 1 2 4))
    (.l2 2 5 4 9 4))

private def subC_56 : CertTreeC :=
  (.s2
    (.l2 1 9 4 2 4)
    (.l1 1 9 4)
    (.s1 (.l1 1 9 4) (.l1 0 9 4) (.l1 3 2 4) (.l1 3 2 4))
    (.l1 1 9 4))

private def subC_57 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 3 4) (.l1 1 9 4) (.l1 8 3 4) (.l2 3 2 4 1 4))
    (.s1 (.l1 1 9 4) (.l1 13 3 9) (.l1 13 3 9) (.l1 13 3 9))
    (.s1 (.l1 3 2 4) (.l1 1 2 4) (.l1 11 3 2) (.l1 4 2 4))
    (.l1 1 2 4))

private def subC_58 : CertTreeC :=
  (.s2
    (.s1
      (.l1 2 9 4)
      (.s2 (.l2 13 3 7 3 0) (.l2 5 5 4 1 4) (.l1 13 3 7) (.l1 4 2 4))
      (.l2 12 3 7 3 9)
      (.s2 (.l2 5 2 4 1 8) (.l1 1 9 8) (.l1 5 2 4) (.l1 1 9 8)))
    (.l2 1 9 4 1 8)
    (.l1 3 2 4)
    (.l1 1 2 4))

private def subC_59 : CertTreeC :=
  (.s2
    (.l1 9 4 9)
    (.l2 1 0 4 7 4)
    (.l1 1 9 4)
    (.s1 (.l1 4 3 6) (.l2 5 3 6 3 6) (.l2 4 3 6 7 6) (.l2 12 5 9 8 9)))

private def subC_60 : CertTreeC :=
  (.s2 (.l1 9 4 9) (.l1 1 7 4) (.l1 1 9 4) (.l2 1 2 6 7 4))

private def subC_61 : CertTreeC :=
  (.s2
    (.l1 0 9 4)
    (.l2 11 5 2 8 2)
    (.l2 3 5 4 7 4)
    (.s1 (.l2 5 0 6 0 6) (.l2 1 9 4 9 4) (.l2 15 3 2 3 2) (.l2 9 6 2 6 2)))

private def subC_62 : CertTreeC :=
  (.s2
    (.l1 9 6 9)
    (.l2 9 6 2 8 2)
    (.l2 1 9 4 9 4)
    (.s1 (.l2 4 5 6 7 6) (.l1 1 2 6) (.l2 4 5 6 7 6) (.l1 1 2 6)))

private def subC_63 : CertTreeC :=
  (.s2
    (.s1 (.l1 0 7 8) (.l1 9 8 7) (.l1 11 6 7) (.l1 11 6 7))
    (.l1 9 8 7)
    (.l2 9 8 7 6 7)
    (.l1 9 8 7))

private def subC_64 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 5 4) (.l2 11 3 7 8 7) (.l1 9 6 7) (.l1 9 6 7))
    (.l2 10 3 7 8 7)
    (.s1 (.l1 5 5 4) (.l1 5 5 4) (.l1 5 5 4) (.l1 5 5 4))
    (.l1 5 5 8))

private def subC_65 : CertTreeC :=
  (.s2
    (.l1 11 6 7)
    (.l1 9 6 7)
    (.s1
      (.s2 (.l1 5 5 4) (.l1 12 6 7) (.l2 5 5 4 5 0) (.l2 13 3 7 1 7))
      (.l1 10 8 7)
      (.s2 (.l1 13 6 7) (.l1 9 8 9) (.l2 13 6 7 1 9) (.l1 9 8 9))
      (.l2 4 5 4 5 8))
    (.l2 9 8 7 1 9))

private def subC_66 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 6 7) (.l1 11 6 7) (.l1 12 6 7) (.l1 3 5 6))
    (.l1 9 6 7)
    (.s1 (.l1 9 8 7) (.l1 15 5 7) (.l2 11 6 7 1 7) (.l1 8 5 7))
    (.s1 (.l1 5 5 8) (.l1 9 8 7) (.l1 5 5 8) (.l1 5 5 8)))

private def subC_67 : CertTreeC :=
  (.s2 (.l1 9 8 7) (.l2 9 6 2 4 7) (.l1 1 7 8) (.l1 9 4 7))

private def subC_68 : CertTreeC :=
  (.s2
    (.l1 9 8 7)
    (.s1 (.l2 13 5 2 5 2) (.l1 12 5 2) (.l2 4 3 8 9 8) (.l2 12 5 2 4 2))
    (.l1 1 7 8)
    (.l2 9 0 7 4 7))

private def subC_69 : CertTreeC :=
  (.s2
    (.l2 9 8 7 8 7)
    (.s1 (.l1 9 6 2) (.l2 12 3 2 4 2) (.l1 9 6 2) (.l2 12 3 2 4 2))
    (.l1 1 2 8)
    (.l2 1 2 6 9 6))

private def subC_70 : CertTreeC :=
  (.s2
    (.l2 11 3 7 4 7)
    (.s1 (.l2 9 8 7 8 7) (.l2 13 0 2 0 2) (.l2 1 2 6 2 6) (.l2 7 5 6 5 6))
    (.l1 0 7 8)
    (.l2 3 3 6 9 6))

private def subC_71 : CertTreeC :=
  (.s2
    (.s1 (.l1 4 5 4) (.l1 5 5 4) (.l2 1 9 4 2 4) (.l1 1 2 4))
    (.l2 3 5 4 2 8)
    (.l1 1 2 4)
    (.l1 3 2 4))

private def subC_72 : CertTreeC :=
  (.s2
    (.l2 0 9 4 7 4)
    (.s1 (.l1 1 2 8) (.l1 9 4 7) (.l1 1 2 8) (.l1 4 5 8))
    (.l1 4 5 8)
    (.l1 3 2 8))

private def subC_73 : CertTreeC :=
  (.s1
    (.s2 (.l2 1 9 4 2 8) (.l2 4 5 4 2 8) (.l1 4 5 4) (.l1 1 9 8))
    (.l1 4 5 8)
    (.s2 (.l2 4 5 4 5 8) (.l1 9 8 9) (.l1 3 2 8) (.l1 1 9 8))
    (.l1 3 5 8))

private def subC_74 : CertTreeC :=
  (.l2 1 9 8 2 8)

private def subC_75 : CertTreeC :=
  (.s1 (.l1 4 2 8) (.l1 5 2 8) (.l1 4 2 8) (.l1 5 2 8))

private def subC_76 : CertTreeC :=
  (.l1 1 2 8)

private def subC_77 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 5 8) (.l1 5 5 8) (.l1 5 5 8) (.l1 5 5 8))
    (.s1 (.l1 1 2 8) (.l1 5 5 8) (.l1 2 5 8) (.l1 4 5 8))
    (.l2 2 5 8 5 8)
    (.l1 1 2 8))

private def subC_78 : CertTreeC :=
  (.s2 (.l1 1 2 8) (.l1 1 2 4) (.l1 1 2 4) (.l1 2 2 4))

private def subC_79 : CertTreeC :=
  (.s2 (.l1 1 2 8) (.l1 9 4 2) (.l1 1 2 8) (.l2 3 2 6 2 4))

private def subC_80 : CertTreeC :=
  (.s2 (.l1 1 2 8) (.l1 1 2 6) (.l1 1 2 8) (.l2 1 2 6 7 4))

private def subC_81 : CertTreeC :=
  (.s2
    (.l1 1 2 8)
    (.l1 1 2 6)
    (.s1 (.l1 1 2 8) (.l2 3 2 6 2 8) (.l1 1 2 8) (.l1 9 0 2))
    (.l1 9 0 2))

private theorem chkC_0 :
    checkTreeC 3 1 2 0 0 1 0 0 subC_0 = true := by
  decide +kernel

private theorem chkC_1 :
    checkTreeC 3 1 2 0 1 1 0 0 subC_1 = true := by
  decide +kernel

private theorem chkC_2 :
    checkTreeC 3 1 2 1 0 1 0 0 subC_2 = true := by
  decide +kernel

private theorem chkC_3 :
    checkTreeC 3 1 2 1 1 1 0 0 subC_3 = true := by
  decide +kernel

private theorem chkC_4 :
    checkTreeC 3 1 2 0 0 1 0 1 subC_4 = true := by
  decide +kernel

private theorem chkC_5 :
    checkTreeC 3 1 2 0 1 2 0 2 subC_5 = true := by
  decide +kernel

private theorem chkC_6 :
    checkTreeC 3 1 2 0 1 2 0 3 subC_6 = true := by
  decide +kernel

private theorem chkC_7 :
    checkTreeC 3 1 2 0 1 2 1 2 subC_7 = true := by
  decide +kernel

private theorem chkC_8 :
    checkTreeC 3 1 2 0 1 2 1 3 subC_8 = true := by
  decide +kernel

private theorem chkC_9 :
    checkTreeC 3 1 2 1 0 1 0 1 subC_9 = true := by
  decide +kernel

private theorem chkC_10 :
    checkTreeC 3 1 2 1 1 1 0 1 subC_10 = true := by
  decide +kernel

private theorem chkC_11 :
    checkTreeC 3 1 2 0 0 2 2 0 subC_11 = true := by
  decide +kernel

private theorem chkC_12 :
    checkTreeC 3 1 2 0 0 2 2 1 subC_12 = true := by
  decide +kernel

private theorem chkC_13 :
    checkTreeC 3 1 2 0 0 2 3 0 subC_13 = true := by
  decide +kernel

private theorem chkC_14 :
    checkTreeC 3 1 2 0 0 2 3 1 subC_14 = true := by
  decide +kernel

private theorem chkC_15 :
    checkTreeC 3 1 2 0 1 1 1 0 subC_15 = true := by
  decide +kernel

private theorem chkC_16 :
    checkTreeC 3 1 2 1 0 1 1 0 subC_16 = true := by
  decide +kernel

private theorem chkC_17 :
    checkTreeC 3 1 2 1 1 1 1 0 subC_17 = true := by
  decide +kernel

private theorem chkC_18 :
    checkTreeC 3 1 2 0 0 1 1 1 subC_18 = true := by
  decide +kernel

private theorem chkC_19 :
    checkTreeC 3 1 2 0 1 1 1 1 subC_19 = true := by
  decide +kernel

private theorem chkC_20 :
    checkTreeC 3 1 2 1 0 1 1 1 subC_20 = true := by
  decide +kernel

private theorem chkC_21 :
    checkTreeC 3 1 2 1 1 1 1 1 subC_21 = true := by
  decide +kernel

private theorem chkC_22 :
    checkTreeC 3 1 2 0 2 1 0 0 subC_22 = true := by
  decide +kernel

private theorem chkC_23 :
    checkTreeC 3 1 2 0 3 2 0 0 subC_23 = true := by
  decide +kernel

private theorem chkC_24 :
    checkTreeC 3 1 2 0 3 2 0 1 subC_24 = true := by
  decide +kernel

private theorem chkC_25 :
    checkTreeC 3 1 2 0 3 2 1 0 subC_25 = true := by
  decide +kernel

private theorem chkC_26 :
    checkTreeC 3 1 2 0 3 2 1 1 subC_26 = true := by
  decide +kernel

private theorem chkC_27 :
    checkTreeC 3 1 2 1 2 1 0 0 subC_27 = true := by
  decide +kernel

private theorem chkC_28 :
    checkTreeC 3 1 2 1 3 1 0 0 subC_28 = true := by
  decide +kernel

private theorem chkC_29 :
    checkTreeC 3 1 2 0 2 1 0 1 subC_29 = true := by
  decide +kernel

private theorem chkC_30 :
    checkTreeC 3 1 2 0 3 1 0 1 subC_30 = true := by
  decide +kernel

private theorem chkC_31 :
    checkTreeC 3 1 2 1 2 1 0 1 subC_31 = true := by
  decide +kernel

private theorem chkC_32 :
    checkTreeC 3 1 2 1 3 1 0 1 subC_32 = true := by
  decide +kernel

private theorem chkC_33 :
    checkTreeC 3 1 2 0 2 1 1 0 subC_33 = true := by
  decide +kernel

private theorem chkC_34 :
    checkTreeC 3 1 2 0 3 1 1 0 subC_34 = true := by
  decide +kernel

private theorem chkC_35 :
    checkTreeC 3 1 2 1 2 1 1 0 subC_35 = true := by
  decide +kernel

private theorem chkC_36 :
    checkTreeC 3 1 2 1 3 1 1 0 subC_36 = true := by
  decide +kernel

private theorem chkC_37 :
    checkTreeC 3 1 2 0 2 2 2 2 subC_37 = true := by
  decide +kernel

private theorem chkC_38 :
    checkTreeC 3 1 2 0 2 2 2 3 subC_38 = true := by
  decide +kernel

private theorem chkC_39 :
    checkTreeC 3 1 2 0 2 2 3 2 subC_39 = true := by
  decide +kernel

private theorem chkC_40 :
    checkTreeC 3 1 2 0 2 2 3 3 subC_40 = true := by
  decide +kernel

private theorem chkC_41 :
    checkTreeC 3 1 2 0 3 1 1 1 subC_41 = true := by
  decide +kernel

private theorem chkC_42 :
    checkTreeC 3 1 2 1 2 1 1 1 subC_42 = true := by
  decide +kernel

private theorem chkC_43 :
    checkTreeC 3 1 2 1 3 1 1 1 subC_43 = true := by
  decide +kernel

private theorem chkC_44 :
    checkTreeC 3 1 2 2 0 1 0 0 subC_44 = true := by
  decide +kernel

private theorem chkC_45 :
    checkTreeC 3 1 2 2 1 1 0 0 subC_45 = true := by
  decide +kernel

private theorem chkC_46 :
    checkTreeC 3 1 2 3 0 1 0 0 subC_46 = true := by
  decide +kernel

private theorem chkC_47 :
    checkTreeC 3 1 2 3 1 2 0 0 subC_47 = true := by
  decide +kernel

private theorem chkC_48 :
    checkTreeC 3 1 2 3 1 2 0 1 subC_48 = true := by
  decide +kernel

private theorem chkC_49 :
    checkTreeC 3 1 2 3 1 2 1 0 subC_49 = true := by
  decide +kernel

private theorem chkC_50 :
    checkTreeC 3 1 2 3 1 2 1 1 subC_50 = true := by
  decide +kernel

private theorem chkC_51 :
    checkTreeC 3 1 2 2 0 1 0 1 subC_51 = true := by
  decide +kernel

private theorem chkC_52 :
    checkTreeC 3 1 2 2 1 1 0 1 subC_52 = true := by
  decide +kernel

private theorem chkC_53 :
    checkTreeC 3 1 2 3 0 1 0 1 subC_53 = true := by
  decide +kernel

private theorem chkC_54 :
    checkTreeC 3 1 2 3 1 1 0 1 subC_54 = true := by
  decide +kernel

private theorem chkC_55 :
    checkTreeC 3 1 2 2 0 1 1 0 subC_55 = true := by
  decide +kernel

private theorem chkC_56 :
    checkTreeC 3 1 2 2 1 1 1 0 subC_56 = true := by
  decide +kernel

private theorem chkC_57 :
    checkTreeC 3 1 2 3 0 1 1 0 subC_57 = true := by
  decide +kernel

private theorem chkC_58 :
    checkTreeC 3 1 2 3 1 1 1 0 subC_58 = true := by
  decide +kernel

private theorem chkC_59 :
    checkTreeC 3 1 2 2 0 1 1 1 subC_59 = true := by
  decide +kernel

private theorem chkC_60 :
    checkTreeC 3 1 2 2 1 1 1 1 subC_60 = true := by
  decide +kernel

private theorem chkC_61 :
    checkTreeC 3 1 2 3 0 1 1 1 subC_61 = true := by
  decide +kernel

private theorem chkC_62 :
    checkTreeC 3 1 2 3 1 1 1 1 subC_62 = true := by
  decide +kernel

private theorem chkC_63 :
    checkTreeC 3 1 2 2 2 1 0 0 subC_63 = true := by
  decide +kernel

private theorem chkC_64 :
    checkTreeC 3 1 2 2 3 1 0 0 subC_64 = true := by
  decide +kernel

private theorem chkC_65 :
    checkTreeC 3 1 2 3 2 1 0 0 subC_65 = true := by
  decide +kernel

private theorem chkC_66 :
    checkTreeC 3 1 2 3 3 1 0 0 subC_66 = true := by
  decide +kernel

private theorem chkC_67 :
    checkTreeC 3 1 2 2 2 1 0 1 subC_67 = true := by
  decide +kernel

private theorem chkC_68 :
    checkTreeC 3 1 2 2 3 1 0 1 subC_68 = true := by
  decide +kernel

private theorem chkC_69 :
    checkTreeC 3 1 2 3 2 1 0 1 subC_69 = true := by
  decide +kernel

private theorem chkC_70 :
    checkTreeC 3 1 2 3 3 1 0 1 subC_70 = true := by
  decide +kernel

private theorem chkC_71 :
    checkTreeC 3 1 2 2 2 1 1 0 subC_71 = true := by
  decide +kernel

private theorem chkC_72 :
    checkTreeC 3 1 2 2 3 1 1 0 subC_72 = true := by
  decide +kernel

private theorem chkC_73 :
    checkTreeC 3 1 2 3 2 2 2 0 subC_73 = true := by
  decide +kernel

private theorem chkC_74 :
    checkTreeC 3 1 2 3 2 2 2 1 subC_74 = true := by
  decide +kernel

private theorem chkC_75 :
    checkTreeC 3 1 2 3 2 2 3 0 subC_75 = true := by
  decide +kernel

private theorem chkC_76 :
    checkTreeC 3 1 2 3 2 2 3 1 subC_76 = true := by
  decide +kernel

private theorem chkC_77 :
    checkTreeC 3 1 2 3 3 1 1 0 subC_77 = true := by
  decide +kernel

private theorem chkC_78 :
    checkTreeC 3 1 2 2 2 1 1 1 subC_78 = true := by
  decide +kernel

private theorem chkC_79 :
    checkTreeC 3 1 2 2 3 1 1 1 subC_79 = true := by
  decide +kernel

private theorem chkC_80 :
    checkTreeC 3 1 2 3 2 1 1 1 subC_80 = true := by
  decide +kernel

private theorem chkC_81 :
    checkTreeC 3 1 2 3 3 1 1 1 subC_81 = true := by
  decide +kernel

/-- Complex-case certificate tree for chart pair `(3, 1)`. -/
def certTreeC_3_1 : CertTreeC :=
  (.s1
    (.s2
      (.s1 subC_0 subC_1 subC_2 subC_3)
      (.s1 subC_4 (.s2 subC_5 subC_6 subC_7 subC_8) subC_9 subC_10)
      (.s1 (.s2 subC_11 subC_12 subC_13 subC_14) subC_15 subC_16 subC_17)
      (.s1 subC_18 subC_19 subC_20 subC_21))
    (.s2
      (.s1 subC_22 (.s2 subC_23 subC_24 subC_25 subC_26) subC_27 subC_28)
      (.s1 subC_29 subC_30 subC_31 subC_32)
      (.s1 subC_33 subC_34 subC_35 subC_36)
      (.s1 (.s2 subC_37 subC_38 subC_39 subC_40) subC_41 subC_42 subC_43))
    (.s2
      (.s1 subC_44 subC_45 subC_46 (.s2 subC_47 subC_48 subC_49 subC_50))
      (.s1 subC_51 subC_52 subC_53 subC_54)
      (.s1 subC_55 subC_56 subC_57 subC_58)
      (.s1 subC_59 subC_60 subC_61 subC_62))
    (.s2
      (.s1 subC_63 subC_64 subC_65 subC_66)
      (.s1 subC_67 subC_68 subC_69 subC_70)
      (.s1 subC_71 subC_72 (.s2 subC_73 subC_74 subC_75 subC_76) subC_77)
      (.s1 subC_78 subC_79 subC_80 subC_81)))

/-- Kernel verification of `certTreeC_3_1`. -/
theorem certC_3_1_valid :
    checkTreeC 3 1 0 0 0 0 0 0 certTreeC_3_1 = true :=
  (checkTreeC_s1
    (checkTreeC_s2
      (checkTreeC_s1 chkC_0 chkC_1 chkC_2 chkC_3)
      (checkTreeC_s1 chkC_4 (checkTreeC_s2 chkC_5 chkC_6 chkC_7 chkC_8) chkC_9 chkC_10)
      (checkTreeC_s1 (checkTreeC_s2 chkC_11 chkC_12 chkC_13 chkC_14) chkC_15 chkC_16 chkC_17)
      (checkTreeC_s1 chkC_18 chkC_19 chkC_20 chkC_21))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_22 (checkTreeC_s2 chkC_23 chkC_24 chkC_25 chkC_26) chkC_27 chkC_28)
      (checkTreeC_s1 chkC_29 chkC_30 chkC_31 chkC_32)
      (checkTreeC_s1 chkC_33 chkC_34 chkC_35 chkC_36)
      (checkTreeC_s1 (checkTreeC_s2 chkC_37 chkC_38 chkC_39 chkC_40) chkC_41 chkC_42 chkC_43))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_44 chkC_45 chkC_46 (checkTreeC_s2 chkC_47 chkC_48 chkC_49 chkC_50))
      (checkTreeC_s1 chkC_51 chkC_52 chkC_53 chkC_54)
      (checkTreeC_s1 chkC_55 chkC_56 chkC_57 chkC_58)
      (checkTreeC_s1 chkC_59 chkC_60 chkC_61 chkC_62))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_63 chkC_64 chkC_65 chkC_66)
      (checkTreeC_s1 chkC_67 chkC_68 chkC_69 chkC_70)
      (checkTreeC_s1 chkC_71 chkC_72 (checkTreeC_s2 chkC_73 chkC_74 chkC_75 chkC_76) chkC_77)
      (checkTreeC_s1 chkC_78 chkC_79 chkC_80 chkC_81)))

end Papers.arxiv_2611_11577
