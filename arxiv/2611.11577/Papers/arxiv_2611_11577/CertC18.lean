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
# Complex-Case Separation Certificate for Chart Pair `(3, 0)`

Kernel-verified separation certificate tree for chart pair `c₁ = 3`, `c₂ = 0`.

## Main declarations

- `Papers.arxiv_2611_11577.certTreeC_3_0`: certificate tree.
- `Papers.arxiv_2611_11577.certC_3_0_valid`: kernel check `checkTreeC` returns `true`.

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
    (.s1 (.l1 3 5 6) (.l1 12 7 5) (.l1 11 7 5) (.l1 9 7 5))
    (.l1 9 7 5)
    (.s1 (.l1 8 7 6) (.l2 11 7 0 7 5) (.l1 15 7 6) (.l1 9 7 9))
    (.s1 (.l1 5 9 6) (.l1 5 9 6) (.l1 9 7 9) (.l1 5 9 6)))

private def subC_1 : CertTreeC :=
  (.s2
    (.l1 11 7 5)
    (.l1 9 7 5)
    (.s1
      (.l2 4 9 6 4 6)
      (.s2 (.l1 13 7 5) (.l1 9 8 9) (.l2 13 8 0 7 5) (.l1 9 8 9))
      (.l1 10 7 9)
      (.s2 (.l1 5 4 6) (.l1 12 7 5) (.l2 5 1 6 4 6) (.l2 13 7 0 7 2)))
    (.l2 9 8 0 7 9))

private def subC_2 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 7 5) (.l1 9 7 5) (.l2 11 7 9 7 2) (.l1 5 4 6))
    (.l2 10 7 9 7 2)
    (.s1 (.l1 5 4 6) (.l1 5 4 6) (.l1 5 4 6) (.l1 5 4 6))
    (.l1 5 9 6))

private def subC_3 : CertTreeC :=
  (.s2
    (.s1 (.l1 11 7 5) (.l1 11 7 5) (.l1 9 7 9) (.l1 0 9 7))
    (.l1 9 7 9)
    (.l2 9 7 5 7 9)
    (.l1 9 7 9))

private def subC_4 : CertTreeC :=
  (.s2
    (.l2 11 7 4 7 2)
    (.s1 (.l2 7 5 6 5 6) (.l2 1 5 3 5 3) (.l2 13 3 1 3 1) (.l2 9 7 9 7 9))
    (.l1 0 9 7)
    (.l2 3 5 8 5 2))

private def subC_5 : CertTreeC :=
  (.s2
    (.l2 9 7 9 7 9)
    (.s1 (.l2 12 3 4 3 2) (.l1 9 3 5) (.l2 12 3 4 3 2) (.l1 9 3 5))
    (.l1 1 9 3)
    (.l2 1 5 8 5 3))

private def subC_6 : CertTreeC :=
  (.s2
    (.l1 9 7 9)
    (.s1 (.l2 12 3 4 3 6) (.l2 4 9 8 9 2) (.l1 12 3 6) (.l2 13 3 6 3 6))
    (.l1 1 9 7)
    (.l2 9 7 4 7 1))

private def subC_7 : CertTreeC :=
  (.s2 (.l1 9 7 9) (.l2 9 7 4 3 5) (.l1 1 9 7) (.l1 9 7 4))

private def subC_8 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 9 6) (.l1 5 9 6) (.l1 5 9 6) (.l1 5 9 6))
    (.s1 (.l1 4 9 6) (.l1 2 9 6) (.l1 5 9 6) (.l1 1 9 3))
    (.l2 2 9 6 9 6)
    (.l1 1 9 3))

private def subC_9 : CertTreeC :=
  (.s1
    (.l1 3 9 6)
    (.s2 (.l2 4 9 6 4 6) (.l1 9 8 9) (.l1 3 9 3) (.l1 1 9 8))
    (.l1 4 9 6)
    (.s2 (.l2 1 9 3 4 8) (.l2 4 9 3 4 6) (.l1 4 4 6) (.l1 1 9 8)))

private def subC_10 : CertTreeC :=
  (.l2 1 9 3 9 8)

private def subC_11 : CertTreeC :=
  (.s1 (.l1 5 9 3) (.l1 4 9 3) (.l1 5 9 3) (.l1 4 9 3))

private def subC_12 : CertTreeC :=
  (.l1 1 9 3)

private def subC_13 : CertTreeC :=
  (.s2
    (.l2 0 4 7 4 8)
    (.s1 (.l1 4 9 6) (.l1 1 9 3) (.l1 9 7 4) (.l1 1 9 3))
    (.l1 4 9 6)
    (.l1 3 9 3))

private def subC_14 : CertTreeC :=
  (.s2
    (.s1 (.l1 1 4 3) (.l2 1 4 3 4 8) (.l1 5 4 6) (.l1 4 4 6))
    (.l2 3 9 3 4 6)
    (.l1 1 4 3)
    (.l1 3 4 3))

private def subC_15 : CertTreeC :=
  (.s2
    (.l1 1 9 3)
    (.l1 1 5 3)
    (.s1 (.l1 9 3 1) (.l1 1 9 3) (.l2 3 9 3 5 3) (.l1 1 9 3))
    (.l1 9 3 1))

private def subC_16 : CertTreeC :=
  (.s2 (.l1 1 9 3) (.l1 1 5 3) (.l1 1 9 3) (.l2 1 4 7 5 3))

private def subC_17 : CertTreeC :=
  (.s2 (.l1 1 9 3) (.l1 9 3 4) (.l1 1 9 3) (.l2 3 4 3 5 3))

private def subC_18 : CertTreeC :=
  (.s2 (.l1 1 9 3) (.l1 1 4 3) (.l1 1 4 3) (.l1 2 4 3))

private def subC_19 : CertTreeC :=
  (.s1 (.l1 12 8 5) (.l1 13 8 5) (.l1 12 8 5) (.l1 13 8 5))

private def subC_20 : CertTreeC :=
  (.l1 9 8 5)

private def subC_21 : CertTreeC :=
  (.s1
    (.s2 (.l1 11 8 5) (.l1 9 8 9) (.l2 12 8 2 7 2) (.l1 1 9 8))
    (.l1 11 8 2)
    (.s2 (.l1 12 7 2) (.l1 9 8 9) (.l2 9 8 5 7 9) (.l2 12 8 5 7 2))
    (.l1 12 8 2))

private def subC_22 : CertTreeC :=
  (.l2 9 8 5 8 9)

private def subC_23 : CertTreeC :=
  (.s2
    (.l2 10 8 2 8 2)
    (.l1 9 8 5)
    (.s1 (.l1 13 8 2) (.l1 13 8 2) (.l1 13 8 2) (.l1 13 8 2))
    (.s1 (.l1 10 8 2) (.l1 12 8 2) (.l1 9 8 5) (.l1 13 8 2)))

private def subC_24 : CertTreeC :=
  (.s2
    (.l1 9 7 5)
    (.l1 11 7 5)
    (.s1 (.l2 9 7 5 7 9) (.l1 9 7 5) (.l1 12 7 2) (.l1 13 7 2))
    (.l2 11 8 5 7 2))

private def subC_25 : CertTreeC :=
  (.s2
    (.l1 12 8 2)
    (.l1 11 8 5)
    (.l2 0 9 7 4 7)
    (.s1 (.l1 9 8 5) (.l1 12 8 2) (.l1 9 8 5) (.l1 1 4 7)))

private def subC_26 : CertTreeC :=
  (.s2 (.l1 9 8 5) (.l2 9 7 4 3 5) (.l1 9 8 5) (.l1 9 3 5))

private def subC_27 : CertTreeC :=
  (.s2
    (.s1 (.l1 9 8 5) (.l1 1 5 1) (.l1 9 8 5) (.l2 11 8 5 3 5))
    (.l1 1 5 1)
    (.l1 9 8 5)
    (.l1 9 3 5))

private def subC_28 : CertTreeC :=
  (.s2 (.l1 9 7 5) (.l1 10 7 5) (.l1 9 8 5) (.l1 9 7 5))

private def subC_29 : CertTreeC :=
  (.s2 (.l1 9 8 5) (.l2 11 7 5 3 5) (.l1 9 8 5) (.l1 1 5 7))

private def subC_30 : CertTreeC :=
  (.s2
    (.s1
      (.s2 (.l2 5 9 0 4 3) (.l1 1 9 8) (.l1 5 4 3) (.l1 1 9 8))
      (.l2 12 8 2 7 2)
      (.s2 (.l2 13 1 2 7 2) (.l2 5 4 0 4 6) (.l1 13 7 2) (.l1 4 4 3))
      (.l1 2 4 8))
    (.l2 1 9 0 4 8)
    (.l1 3 4 3)
    (.l1 1 4 3))

private def subC_31 : CertTreeC :=
  (.s2
    (.s1 (.l2 3 4 0 4 3) (.l1 8 4 2) (.l1 1 4 8) (.l1 7 4 2))
    (.s1 (.l1 13 8 2) (.l1 13 8 2) (.l1 13 8 2) (.l1 1 4 8))
    (.s1 (.l1 4 4 3) (.l1 11 3 2) (.l1 1 4 3) (.l1 3 4 3))
    (.l1 1 4 3))

private def subC_32 : CertTreeC :=
  (.s2
    (.l2 1 4 3 4 8)
    (.l1 1 4 8)
    (.s1 (.l1 3 4 3) (.l1 3 4 3) (.l1 0 4 8) (.l1 1 4 8))
    (.l1 1 4 8))

private def subC_33 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 7 2) (.l1 13 7 2) (.l1 13 7 2) (.l1 13 7 2))
    (.l1 13 8 2)
    (.s1 (.l1 1 4 3) (.l1 1 4 3) (.l1 13 7 2) (.l2 3 4 8 4 6))
    (.l2 2 4 8 4 6))

private def subC_34 : CertTreeC :=
  (.s2
    (.l1 9 8 5)
    (.l2 9 3 9 3 5)
    (.l2 1 4 8 4 8)
    (.s1 (.l1 1 5 3) (.l2 4 5 7 5 6) (.l1 1 5 3) (.l2 4 5 7 5 6)))

private def subC_35 : CertTreeC :=
  (.s2
    (.l1 0 4 8)
    (.l2 11 3 9 3 6)
    (.l2 3 4 7 4 6)
    (.s1 (.l2 9 3 5 3 5) (.l2 15 3 2 3 2) (.l2 1 4 8 4 8) (.l2 5 5 1 5 1)))

private def subC_36 : CertTreeC :=
  (.s2 (.l1 9 8 4) (.l1 1 4 7) (.l1 1 4 8) (.l2 1 4 7 5 3))

private def subC_37 : CertTreeC :=
  (.s2
    (.l1 9 8 4)
    (.l2 1 4 7 4 1)
    (.l1 1 4 8)
    (.s1 (.l2 12 8 9 8 6) (.l2 4 5 7 5 2) (.l2 5 5 2 5 2) (.l1 4 5 2)))

private def subC_38 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 0 6) (.l1 5 4 6) (.l1 15 0 6) (.l1 7 4 6))
    (.l1 1 9 7)
    (.l1 5 4 6)
    (.s1 (.l1 9 7 9) (.l1 9 7 9) (.l2 1 4 7 9 7) (.l2 7 4 6 4 6)))

private def subC_39 : CertTreeC :=
  (.s2
    (.l2 13 8 6 7 2)
    (.s1 (.l1 1 9 7) (.l1 10 7 5) (.l1 15 8 6) (.l1 13 8 6))
    (.l2 11 7 5 7 1)
    (.l2 1 9 7 9 1))

private def subC_40 : CertTreeC :=
  (.s1 (.l1 15 0 6) (.l1 7 4 6) (.l2 15 8 2 0 2) (.l1 7 0 6))

private def subC_41 : CertTreeC :=
  (.l2 7 4 6 0 6)

private def subC_42 : CertTreeC :=
  (.l1 7 4 6)

private def subC_43 : CertTreeC :=
  (.s1
    (.s2 (.l1 15 0 6) (.l1 15 8 6) (.l1 5 4 6) (.l2 5 4 6 0 2))
    (.l2 5 4 6 9 2)
    (.l2 5 4 6 9 2)
    (.l2 5 4 6 9 2))

private def subC_44 : CertTreeC :=
  (.s2
    (.l2 13 8 2 0 2)
    (.l1 14 8 6)
    (.l2 15 8 6 0 2)
    (.s1 (.l2 15 1 6 0 6) (.l2 15 1 6 0 6) (.l1 15 8 6) (.l1 13 8 6)))

private def subC_45 : CertTreeC :=
  (.s2 (.l1 1 9 7) (.l1 1 9 3) (.l1 3 9 3) (.l1 1 9 3))

private def subC_46 : CertTreeC :=
  (.s2
    (.l1 12 7 6)
    (.s1 (.l1 1 9 7) (.l1 13 7 6) (.l1 2 9 7) (.l1 13 7 6))
    (.l1 1 9 7)
    (.l1 9 7 4))

private def subC_47 : CertTreeC :=
  (.s2
    (.s1 (.l1 3 9 7) (.l1 1 9 7) (.l1 15 8 6) (.l1 13 8 6))
    (.s1 (.l1 1 9 3) (.l1 1 9 3) (.l1 1 9 3) (.l1 3 9 3))
    (.l1 2 9 3)
    (.l1 2 9 3))

private def subC_48 : CertTreeC :=
  (.s2
    (.s1 (.l1 1 9 7) (.l1 7 9 6) (.l1 13 8 6) (.l1 13 8 6))
    (.s1 (.l1 1 9 3) (.l1 13 7 6) (.l1 3 9 3) (.l1 13 7 6))
    (.l2 4 9 3 9 2)
    (.s1 (.l2 3 4 3 9 3) (.l2 1 4 3 9 7) (.l1 4 9 3) (.l2 3 4 3 9 3)))

private def subC_49 : CertTreeC :=
  (.s2 (.l1 5 4 6) (.l2 3 4 3 4 2) (.l1 4 9 6) (.l1 1 4 3))

private def subC_50 : CertTreeC :=
  (.s2
    (.l2 4 4 3 4 6)
    (.s1 (.l1 3 4 3) (.l2 3 4 3 4 1) (.l2 5 9 2 0 2) (.l2 5 9 2 9 2))
    (.l1 4 9 6)
    (.l2 3 9 3 9 6))

private def subC_51 : CertTreeC :=
  (.s2
    (.l1 5 4 2)
    (.l1 4 4 2)
    (.s1 (.l1 5 4 6) (.l1 5 9 3) (.l1 5 0 2) (.l1 5 9 6))
    (.l1 4 9 3))

private def subC_52 : CertTreeC :=
  (.s2
    (.s1 (.l1 6 4 6) (.l2 5 4 6 4 6) (.l1 7 0 2) (.l1 7 9 6))
    (.l1 5 9 2)
    (.l1 5 9 6)
    (.l1 5 9 2))

private def subC_53 : CertTreeC :=
  (.s2
    (.l1 3 9 3)
    (.l1 1 4 3)
    (.l1 1 9 3)
    (.s1 (.l1 4 4 3) (.l1 1 4 3) (.l1 5 4 3) (.l1 4 4 2)))

private def subC_54 : CertTreeC :=
  (.s2
    (.l2 3 4 3 9 2)
    (.l1 1 4 7)
    (.s1 (.l1 4 4 3) (.l1 0 4 8) (.l1 1 9 3) (.l2 5 4 2 5 2))
    (.s1 (.l1 3 4 3) (.l1 3 4 2) (.l1 4 4 2) (.l1 5 4 2)))

private def subC_55 : CertTreeC :=
  (.s2
    (.l1 1 9 3)
    (.s1 (.l1 4 4 3) (.l1 4 4 3) (.l1 4 4 3) (.l1 3 4 3))
    (.l1 4 4 2)
    (.s1 (.l1 1 4 2) (.l1 4 4 2) (.l1 3 1 2) (.l1 1 9 2)))

private def subC_56 : CertTreeC :=
  (.s1 (.l2 5 4 2 9 2) (.l2 5 4 2 9 2) (.l1 5 9 2) (.l1 5 9 2))

private def subC_57 : CertTreeC :=
  (.s1 (.l2 4 4 3 4 2) (.l2 9 7 4 8 4) (.l2 9 7 4 8 4) (.l2 9 7 4 8 4))

private def subC_58 : CertTreeC :=
  (.l2 7 1 2 4 2)

private def subC_59 : CertTreeC :=
  (.s1 (.l1 5 4 2) (.l1 5 4 2) (.l1 5 4 2) (.l1 5 4 2))

private def subC_60 : CertTreeC :=
  (.s2
    (.l1 12 8 2)
    (.l2 11 8 5 8 2)
    (.l2 12 7 5 7 2)
    (.s1 (.l2 11 7 5 7 1) (.l1 11 7 5) (.l2 13 8 6 8 6) (.l2 13 8 6 0 6)))

private def subC_61 : CertTreeC :=
  (.s2 (.l1 12 8 2) (.l1 9 7 5) (.l1 13 7 2) (.l2 11 7 5 7 6))

private def subC_62 : CertTreeC :=
  (.s2
    (.l1 13 8 2)
    (.l1 13 8 6)
    (.s1 (.l2 13 7 2 7 2) (.l1 14 7 2) (.l1 15 8 2) (.l1 15 0 6))
    (.l1 13 8 6))

private def subC_63 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 8 5) (.l1 13 7 2) (.l1 13 8 2) (.l1 13 0 6))
    (.l1 12 7 5)
    (.l1 13 7 6)
    (.l1 12 7 6))

private def subC_64 : CertTreeC :=
  (.s2
    (.s1 (.l1 0 9 7) (.l1 12 7 5) (.l2 13 7 6 3 6) (.l1 9 8 5))
    (.s1 (.l1 11 7 6) (.l1 11 7 5) (.l1 13 7 6) (.l1 12 7 6))
    (.l2 11 7 5 8 6)
    (.l1 9 7 4))

private def subC_65 : CertTreeC :=
  (.s2
    (.l1 9 7 5)
    (.s1 (.l1 9 7 5) (.l1 12 7 5) (.l1 12 7 6) (.l1 13 7 5))
    (.l1 11 8 5)
    (.l1 9 7 5))

private def subC_66 : CertTreeC :=
  (.l2 15 1 6 7 6)

private def subC_67 : CertTreeC :=
  (.s1 (.l1 13 7 6) (.l1 13 7 6) (.l1 13 7 6) (.l1 13 7 6))

private def subC_68 : CertTreeC :=
  (.s1 (.l2 13 7 6 8 6) (.l2 13 7 6 8 6) (.l1 13 8 6) (.l1 13 8 6))

private def subC_69 : CertTreeC :=
  (.s1 (.l2 1 4 7 9 7) (.l2 12 7 5 7 6) (.l2 1 4 7 9 7) (.l2 1 4 7 9 7))

private def subC_70 : CertTreeC :=
  (.s2
    (.l1 12 7 6)
    (.s1 (.l1 12 7 6) (.l1 9 7 6) (.l1 9 8 6) (.l1 11 1 6))
    (.l1 9 8 5)
    (.s1 (.l1 12 7 5) (.l1 12 7 5) (.l1 11 7 5) (.l1 12 7 5)))

private def subC_71 : CertTreeC :=
  (.s2
    (.l2 3 4 3 4 1)
    (.l2 9 8 4 8 1)
    (.l2 5 9 2 4 6)
    (.s1 (.l1 2 4 3) (.l1 9 8 4) (.l1 5 9 2) (.l1 7 9 2)))

private def subC_72 : CertTreeC :=
  (.s2
    (.l1 13 7 2)
    (.s1 (.l1 1 4 8) (.l1 1 4 8) (.l2 15 7 2 7 2) (.l2 9 7 4 8 4))
    (.s1 (.l1 13 7 2) (.l1 15 0 2) (.l1 15 7 2) (.l1 7 0 2))
    (.l1 9 8 4))

private def subC_73 : CertTreeC :=
  (.s2
    (.l2 7 9 2 0 6)
    (.s1 (.l2 7 1 2 0 2) (.l2 7 1 2 0 2) (.l1 5 9 2) (.l1 7 9 2))
    (.l2 5 9 6 0 6)
    (.l1 6 9 2))

private def subC_74 : CertTreeC :=
  (.l1 15 7 2)

private def subC_75 : CertTreeC :=
  (.s1
    (.l2 13 7 2 8 6)
    (.s2 (.l1 13 7 2) (.l2 13 7 2 0 6) (.l1 7 0 2) (.l1 7 9 2))
    (.l2 13 7 2 8 6)
    (.l2 13 7 2 8 6))

private def subC_76 : CertTreeC :=
  (.s1 (.l1 15 7 2) (.l1 7 0 2) (.l1 15 0 2) (.l2 7 9 6 0 6))

private def subC_77 : CertTreeC :=
  (.l2 15 7 2 0 2)

private def subC_78 : CertTreeC :=
  (.s2
    (.l1 9 8 4)
    (.l1 1 4 7)
    (.l1 4 4 2)
    (.s1 (.l1 5 4 2) (.l1 9 8 4) (.l1 5 4 2) (.l1 10 8 4)))

private def subC_79 : CertTreeC :=
  (.s2 (.l1 11 8 5) (.l1 9 8 5) (.l1 9 8 4) (.l1 9 8 5))

private def subC_80 : CertTreeC :=
  (.s2
    (.l2 12 8 5 8 6)
    (.s1 (.l2 9 7 5 8 4) (.l2 11 7 5 8 5) (.l2 11 7 5 8 5) (.l1 12 8 5))
    (.s1 (.l1 15 8 2) (.l1 9 8 4) (.l1 5 9 2) (.l1 5 9 2))
    (.s1 (.l1 5 4 2) (.l1 9 8 5) (.l1 5 4 2) (.l1 11 8 5)))

private def subC_81 : CertTreeC :=
  (.s2
    (.l1 10 8 5)
    (.l1 10 8 5)
    (.s1 (.l1 9 8 4) (.l1 11 8 4) (.l1 5 9 2) (.l1 7 9 2))
    (.s1 (.l1 9 8 5) (.l1 9 8 5) (.l1 11 8 5) (.l1 9 8 5)))

private theorem chkC_0 :
    checkTreeC 3 0 2 0 0 1 0 0 subC_0 = true := by
  decide +kernel

private theorem chkC_1 :
    checkTreeC 3 0 2 0 1 1 0 0 subC_1 = true := by
  decide +kernel

private theorem chkC_2 :
    checkTreeC 3 0 2 1 0 1 0 0 subC_2 = true := by
  decide +kernel

private theorem chkC_3 :
    checkTreeC 3 0 2 1 1 1 0 0 subC_3 = true := by
  decide +kernel

private theorem chkC_4 :
    checkTreeC 3 0 2 0 0 1 0 1 subC_4 = true := by
  decide +kernel

private theorem chkC_5 :
    checkTreeC 3 0 2 0 1 1 0 1 subC_5 = true := by
  decide +kernel

private theorem chkC_6 :
    checkTreeC 3 0 2 1 0 1 0 1 subC_6 = true := by
  decide +kernel

private theorem chkC_7 :
    checkTreeC 3 0 2 1 1 1 0 1 subC_7 = true := by
  decide +kernel

private theorem chkC_8 :
    checkTreeC 3 0 2 0 0 1 1 0 subC_8 = true := by
  decide +kernel

private theorem chkC_9 :
    checkTreeC 3 0 2 0 1 2 2 0 subC_9 = true := by
  decide +kernel

private theorem chkC_10 :
    checkTreeC 3 0 2 0 1 2 2 1 subC_10 = true := by
  decide +kernel

private theorem chkC_11 :
    checkTreeC 3 0 2 0 1 2 3 0 subC_11 = true := by
  decide +kernel

private theorem chkC_12 :
    checkTreeC 3 0 2 0 1 2 3 1 subC_12 = true := by
  decide +kernel

private theorem chkC_13 :
    checkTreeC 3 0 2 1 0 1 1 0 subC_13 = true := by
  decide +kernel

private theorem chkC_14 :
    checkTreeC 3 0 2 1 1 1 1 0 subC_14 = true := by
  decide +kernel

private theorem chkC_15 :
    checkTreeC 3 0 2 0 0 1 1 1 subC_15 = true := by
  decide +kernel

private theorem chkC_16 :
    checkTreeC 3 0 2 0 1 1 1 1 subC_16 = true := by
  decide +kernel

private theorem chkC_17 :
    checkTreeC 3 0 2 1 0 1 1 1 subC_17 = true := by
  decide +kernel

private theorem chkC_18 :
    checkTreeC 3 0 2 1 1 1 1 1 subC_18 = true := by
  decide +kernel

private theorem chkC_19 :
    checkTreeC 3 0 2 0 2 2 0 0 subC_19 = true := by
  decide +kernel

private theorem chkC_20 :
    checkTreeC 3 0 2 0 2 2 0 1 subC_20 = true := by
  decide +kernel

private theorem chkC_21 :
    checkTreeC 3 0 2 0 2 2 1 0 subC_21 = true := by
  decide +kernel

private theorem chkC_22 :
    checkTreeC 3 0 2 0 2 2 1 1 subC_22 = true := by
  decide +kernel

private theorem chkC_23 :
    checkTreeC 3 0 2 0 3 1 0 0 subC_23 = true := by
  decide +kernel

private theorem chkC_24 :
    checkTreeC 3 0 2 1 2 1 0 0 subC_24 = true := by
  decide +kernel

private theorem chkC_25 :
    checkTreeC 3 0 2 1 3 1 0 0 subC_25 = true := by
  decide +kernel

private theorem chkC_26 :
    checkTreeC 3 0 2 0 2 1 0 1 subC_26 = true := by
  decide +kernel

private theorem chkC_27 :
    checkTreeC 3 0 2 0 3 1 0 1 subC_27 = true := by
  decide +kernel

private theorem chkC_28 :
    checkTreeC 3 0 2 1 2 1 0 1 subC_28 = true := by
  decide +kernel

private theorem chkC_29 :
    checkTreeC 3 0 2 1 3 1 0 1 subC_29 = true := by
  decide +kernel

private theorem chkC_30 :
    checkTreeC 3 0 2 0 2 1 1 0 subC_30 = true := by
  decide +kernel

private theorem chkC_31 :
    checkTreeC 3 0 2 0 3 1 1 0 subC_31 = true := by
  decide +kernel

private theorem chkC_32 :
    checkTreeC 3 0 2 1 2 1 1 0 subC_32 = true := by
  decide +kernel

private theorem chkC_33 :
    checkTreeC 3 0 2 1 3 1 1 0 subC_33 = true := by
  decide +kernel

private theorem chkC_34 :
    checkTreeC 3 0 2 0 2 1 1 1 subC_34 = true := by
  decide +kernel

private theorem chkC_35 :
    checkTreeC 3 0 2 0 3 1 1 1 subC_35 = true := by
  decide +kernel

private theorem chkC_36 :
    checkTreeC 3 0 2 1 2 1 1 1 subC_36 = true := by
  decide +kernel

private theorem chkC_37 :
    checkTreeC 3 0 2 1 3 1 1 1 subC_37 = true := by
  decide +kernel

private theorem chkC_38 :
    checkTreeC 3 0 2 2 0 1 0 0 subC_38 = true := by
  decide +kernel

private theorem chkC_39 :
    checkTreeC 3 0 2 2 1 1 0 0 subC_39 = true := by
  decide +kernel

private theorem chkC_40 :
    checkTreeC 3 0 2 3 0 2 0 0 subC_40 = true := by
  decide +kernel

private theorem chkC_41 :
    checkTreeC 3 0 2 3 0 2 0 1 subC_41 = true := by
  decide +kernel

private theorem chkC_42 :
    checkTreeC 3 0 2 3 0 2 1 0 subC_42 = true := by
  decide +kernel

private theorem chkC_43 :
    checkTreeC 3 0 2 3 0 2 1 1 subC_43 = true := by
  decide +kernel

private theorem chkC_44 :
    checkTreeC 3 0 2 3 1 1 0 0 subC_44 = true := by
  decide +kernel

private theorem chkC_45 :
    checkTreeC 3 0 2 2 0 1 0 1 subC_45 = true := by
  decide +kernel

private theorem chkC_46 :
    checkTreeC 3 0 2 2 1 1 0 1 subC_46 = true := by
  decide +kernel

private theorem chkC_47 :
    checkTreeC 3 0 2 3 0 1 0 1 subC_47 = true := by
  decide +kernel

private theorem chkC_48 :
    checkTreeC 3 0 2 3 1 1 0 1 subC_48 = true := by
  decide +kernel

private theorem chkC_49 :
    checkTreeC 3 0 2 2 0 1 1 0 subC_49 = true := by
  decide +kernel

private theorem chkC_50 :
    checkTreeC 3 0 2 2 1 1 1 0 subC_50 = true := by
  decide +kernel

private theorem chkC_51 :
    checkTreeC 3 0 2 3 0 1 1 0 subC_51 = true := by
  decide +kernel

private theorem chkC_52 :
    checkTreeC 3 0 2 3 1 1 1 0 subC_52 = true := by
  decide +kernel

private theorem chkC_53 :
    checkTreeC 3 0 2 2 0 1 1 1 subC_53 = true := by
  decide +kernel

private theorem chkC_54 :
    checkTreeC 3 0 2 2 1 1 1 1 subC_54 = true := by
  decide +kernel

private theorem chkC_55 :
    checkTreeC 3 0 2 3 0 1 1 1 subC_55 = true := by
  decide +kernel

private theorem chkC_56 :
    checkTreeC 3 0 2 3 1 2 2 2 subC_56 = true := by
  decide +kernel

private theorem chkC_57 :
    checkTreeC 3 0 2 3 1 2 2 3 subC_57 = true := by
  decide +kernel

private theorem chkC_58 :
    checkTreeC 3 0 2 3 1 2 3 2 subC_58 = true := by
  decide +kernel

private theorem chkC_59 :
    checkTreeC 3 0 2 3 1 2 3 3 subC_59 = true := by
  decide +kernel

private theorem chkC_60 :
    checkTreeC 3 0 2 2 2 1 0 0 subC_60 = true := by
  decide +kernel

private theorem chkC_61 :
    checkTreeC 3 0 2 2 3 1 0 0 subC_61 = true := by
  decide +kernel

private theorem chkC_62 :
    checkTreeC 3 0 2 3 2 1 0 0 subC_62 = true := by
  decide +kernel

private theorem chkC_63 :
    checkTreeC 3 0 2 3 3 1 0 0 subC_63 = true := by
  decide +kernel

private theorem chkC_64 :
    checkTreeC 3 0 2 2 2 1 0 1 subC_64 = true := by
  decide +kernel

private theorem chkC_65 :
    checkTreeC 3 0 2 2 3 1 0 1 subC_65 = true := by
  decide +kernel

private theorem chkC_66 :
    checkTreeC 3 0 2 3 2 2 0 2 subC_66 = true := by
  decide +kernel

private theorem chkC_67 :
    checkTreeC 3 0 2 3 2 2 0 3 subC_67 = true := by
  decide +kernel

private theorem chkC_68 :
    checkTreeC 3 0 2 3 2 2 1 2 subC_68 = true := by
  decide +kernel

private theorem chkC_69 :
    checkTreeC 3 0 2 3 2 2 1 3 subC_69 = true := by
  decide +kernel

private theorem chkC_70 :
    checkTreeC 3 0 2 3 3 1 0 1 subC_70 = true := by
  decide +kernel

private theorem chkC_71 :
    checkTreeC 3 0 2 2 2 1 1 0 subC_71 = true := by
  decide +kernel

private theorem chkC_72 :
    checkTreeC 3 0 2 2 3 1 1 0 subC_72 = true := by
  decide +kernel

private theorem chkC_73 :
    checkTreeC 3 0 2 3 2 1 1 0 subC_73 = true := by
  decide +kernel

private theorem chkC_74 :
    checkTreeC 3 0 2 3 3 2 2 0 subC_74 = true := by
  decide +kernel

private theorem chkC_75 :
    checkTreeC 3 0 2 3 3 2 2 1 subC_75 = true := by
  decide +kernel

private theorem chkC_76 :
    checkTreeC 3 0 2 3 3 2 3 0 subC_76 = true := by
  decide +kernel

private theorem chkC_77 :
    checkTreeC 3 0 2 3 3 2 3 1 subC_77 = true := by
  decide +kernel

private theorem chkC_78 :
    checkTreeC 3 0 2 2 2 1 1 1 subC_78 = true := by
  decide +kernel

private theorem chkC_79 :
    checkTreeC 3 0 2 2 3 1 1 1 subC_79 = true := by
  decide +kernel

private theorem chkC_80 :
    checkTreeC 3 0 2 3 2 1 1 1 subC_80 = true := by
  decide +kernel

private theorem chkC_81 :
    checkTreeC 3 0 2 3 3 1 1 1 subC_81 = true := by
  decide +kernel

/-- Complex-case certificate tree for chart pair `(3, 0)`. -/
def certTreeC_3_0 : CertTreeC :=
  (.s1
    (.s2
      (.s1 subC_0 subC_1 subC_2 subC_3)
      (.s1 subC_4 subC_5 subC_6 subC_7)
      (.s1 subC_8 (.s2 subC_9 subC_10 subC_11 subC_12) subC_13 subC_14)
      (.s1 subC_15 subC_16 subC_17 subC_18))
    (.s2
      (.s1 (.s2 subC_19 subC_20 subC_21 subC_22) subC_23 subC_24 subC_25)
      (.s1 subC_26 subC_27 subC_28 subC_29)
      (.s1 subC_30 subC_31 subC_32 subC_33)
      (.s1 subC_34 subC_35 subC_36 subC_37))
    (.s2
      (.s1 subC_38 subC_39 (.s2 subC_40 subC_41 subC_42 subC_43) subC_44)
      (.s1 subC_45 subC_46 subC_47 subC_48)
      (.s1 subC_49 subC_50 subC_51 subC_52)
      (.s1 subC_53 subC_54 subC_55 (.s2 subC_56 subC_57 subC_58 subC_59)))
    (.s2
      (.s1 subC_60 subC_61 subC_62 subC_63)
      (.s1 subC_64 subC_65 (.s2 subC_66 subC_67 subC_68 subC_69) subC_70)
      (.s1 subC_71 subC_72 subC_73 (.s2 subC_74 subC_75 subC_76 subC_77))
      (.s1 subC_78 subC_79 subC_80 subC_81)))

/-- Kernel verification of `certTreeC_3_0`. -/
theorem certC_3_0_valid :
    checkTreeC 3 0 0 0 0 0 0 0 certTreeC_3_0 = true :=
  (checkTreeC_s1
    (checkTreeC_s2
      (checkTreeC_s1 chkC_0 chkC_1 chkC_2 chkC_3)
      (checkTreeC_s1 chkC_4 chkC_5 chkC_6 chkC_7)
      (checkTreeC_s1 chkC_8 (checkTreeC_s2 chkC_9 chkC_10 chkC_11 chkC_12) chkC_13 chkC_14)
      (checkTreeC_s1 chkC_15 chkC_16 chkC_17 chkC_18))
    (checkTreeC_s2
      (checkTreeC_s1 (checkTreeC_s2 chkC_19 chkC_20 chkC_21 chkC_22) chkC_23 chkC_24 chkC_25)
      (checkTreeC_s1 chkC_26 chkC_27 chkC_28 chkC_29)
      (checkTreeC_s1 chkC_30 chkC_31 chkC_32 chkC_33)
      (checkTreeC_s1 chkC_34 chkC_35 chkC_36 chkC_37))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_38 chkC_39 (checkTreeC_s2 chkC_40 chkC_41 chkC_42 chkC_43) chkC_44)
      (checkTreeC_s1 chkC_45 chkC_46 chkC_47 chkC_48)
      (checkTreeC_s1 chkC_49 chkC_50 chkC_51 chkC_52)
      (checkTreeC_s1 chkC_53 chkC_54 chkC_55 (checkTreeC_s2 chkC_56 chkC_57 chkC_58 chkC_59)))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_60 chkC_61 chkC_62 chkC_63)
      (checkTreeC_s1 chkC_64 chkC_65 (checkTreeC_s2 chkC_66 chkC_67 chkC_68 chkC_69) chkC_70)
      (checkTreeC_s1 chkC_71 chkC_72 chkC_73 (checkTreeC_s2 chkC_74 chkC_75 chkC_76 chkC_77))
      (checkTreeC_s1 chkC_78 chkC_79 chkC_80 chkC_81)))

end Papers.arxiv_2611_11577
