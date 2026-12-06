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
# Complex-Case Separation Certificate for Chart Pair `(2, 0)`

Kernel-verified separation certificate tree for chart pair `c₁ = 2`, `c₂ = 0`.

## Main declarations

- `Papers.arxiv_2611_11577.certTreeC_2_0`: certificate tree.
- `Papers.arxiv_2611_11577.certC_2_0_valid`: kernel check `checkTreeC` returns `true`.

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
    (.s1 (.l1 9 8 2) (.l1 11 8 2) (.l1 9 8 2) (.l1 9 8 2))
    (.s1 (.l1 7 9 5) (.l1 5 9 5) (.l1 11 8 7) (.l1 9 8 7))
    (.l1 10 8 2)
    (.l1 10 8 2))

private def subC_1 : CertTreeC :=
  (.s2
    (.s1 (.l1 11 8 2) (.l1 5 7 5) (.l1 9 8 2) (.l1 5 7 5))
    (.s1 (.l1 5 9 5) (.l1 5 9 5) (.l1 9 8 7) (.l1 15 8 5))
    (.s1 (.l1 12 8 2) (.l2 11 4 2 8 2) (.l2 11 4 2 8 2) (.l2 9 4 2 8 7))
    (.l2 12 8 2 8 3))

private def subC_2 : CertTreeC :=
  (.s2 (.l1 9 8 2) (.l1 9 8 7) (.l1 9 8 2) (.l1 11 8 2))

private def subC_3 : CertTreeC :=
  (.s2
    (.s1 (.l1 10 8 7) (.l1 5 7 5) (.l1 9 8 7) (.l1 5 7 5))
    (.l1 4 7 5)
    (.l1 1 7 4)
    (.l1 9 8 7))

private def subC_4 : CertTreeC :=
  (.l2 15 4 5 1 5)

private def subC_5 : CertTreeC :=
  (.s1 (.l2 7 9 3 1 3) (.l1 15 1 5) (.l1 7 1 5) (.l1 15 4 5))

private def subC_6 : CertTreeC :=
  (.s1
    (.l2 13 4 5 8 3)
    (.l2 13 4 5 8 3)
    (.s2 (.l1 7 9 5) (.l1 7 1 5) (.l2 13 4 5 1 3) (.l1 13 4 5))
    (.l2 13 4 5 8 3))

private def subC_7 : CertTreeC :=
  (.l1 15 4 5)

private def subC_8 : CertTreeC :=
  (.s2
    (.l1 6 9 5)
    (.l2 5 9 3 1 3)
    (.s1 (.l1 7 9 5) (.l1 5 9 5) (.l2 7 0 5 1 5) (.l2 7 0 5 1 5))
    (.l2 7 9 5 1 3))

private def subC_9 : CertTreeC :=
  (.s2
    (.l1 9 8 7)
    (.s1 (.l1 7 1 5) (.l1 15 4 5) (.l1 15 1 5) (.l1 13 4 5))
    (.s1 (.l2 9 4 7 8 7) (.l2 15 4 5 4 5) (.l1 1 7 8) (.l1 1 7 8))
    (.l1 13 4 5))

private def subC_10 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 9 5) (.l1 5 9 5) (.l1 9 8 7) (.l1 2 7 6))
    (.l2 5 9 5 7 3)
    (.l2 9 8 7 8 0)
    (.l2 3 7 6 7 0))

private def subC_11 : CertTreeC :=
  (.s2
    (.s1 (.l1 12 4 2) (.l1 11 4 2) (.l1 12 4 2) (.l1 12 4 2))
    (.l1 9 8 2)
    (.s1 (.l1 11 0 3) (.l1 9 8 3) (.l1 9 4 3) (.l1 12 4 3))
    (.l1 12 4 3))

private def subC_12 : CertTreeC :=
  (.s1 (.l2 1 7 4 9 4) (.l2 1 7 4 9 4) (.l2 12 4 2 4 3) (.l2 1 7 4 9 4))

private def subC_13 : CertTreeC :=
  (.s1 (.l1 13 8 3) (.l1 13 8 3) (.l2 13 4 3 8 3) (.l2 13 4 3 8 3))

private def subC_14 : CertTreeC :=
  (.s1 (.l1 13 4 3) (.l1 13 4 3) (.l1 13 4 3) (.l1 13 4 3))

private def subC_15 : CertTreeC :=
  (.l2 15 0 3 4 3)

private def subC_16 : CertTreeC :=
  (.s2
    (.l1 9 4 2)
    (.l1 11 8 2)
    (.s1 (.l1 13 4 2) (.l1 12 4 3) (.l1 12 4 2) (.l1 9 4 2))
    (.l1 9 8 2))

private def subC_17 : CertTreeC :=
  (.s2
    (.l1 9 4 7)
    (.l2 11 4 2 8 3)
    (.s1 (.l1 12 4 3) (.l1 13 4 3) (.l1 11 4 2) (.l1 11 4 3))
    (.s1 (.l1 9 8 2) (.l2 13 4 3 6 3) (.l1 12 4 2) (.l1 0 9 4)))

private def subC_18 : CertTreeC :=
  (.s2
    (.l1 12 4 3)
    (.l1 13 4 3)
    (.l1 12 8 2)
    (.s1 (.l1 13 1 3) (.l1 13 8 5) (.l1 13 4 5) (.l1 13 8 2)))

private def subC_19 : CertTreeC :=
  (.s2
    (.l1 13 8 3)
    (.s1 (.l1 15 1 3) (.l1 15 1 3) (.l1 14 4 5) (.l2 13 4 5 4 5))
    (.l1 13 8 3)
    (.l1 13 8 5))

private def subC_20 : CertTreeC :=
  (.s2 (.l2 11 4 2 4 3) (.l1 13 4 5) (.l1 9 4 2) (.l1 12 8 5))

private def subC_21 : CertTreeC :=
  (.s2
    (.s1 (.l2 13 8 3 1 3) (.l2 13 8 3 8 3) (.l1 11 4 2) (.l2 11 4 2 4 0))
    (.l2 12 4 2 4 5)
    (.l2 11 8 2 8 5)
    (.l1 12 8 5))

private def subC_22 : CertTreeC :=
  (.s1 (.l1 5 7 5) (.l1 5 7 5) (.l1 5 7 5) (.l1 5 7 5))

private def subC_23 : CertTreeC :=
  (.l2 7 0 5 7 5)

private def subC_24 : CertTreeC :=
  (.s1 (.l2 9 4 7 8 7) (.l2 9 4 7 8 7) (.l2 9 4 7 8 7) (.l2 4 7 6 7 5))

private def subC_25 : CertTreeC :=
  (.s1 (.l1 5 9 5) (.l1 5 9 5) (.l2 5 7 5 9 5) (.l2 5 7 5 9 5))

private def subC_26 : CertTreeC :=
  (.s2
    (.s1 (.l1 1 9 5) (.l1 3 0 5) (.l1 4 7 5) (.l1 1 7 5))
    (.l1 4 7 5)
    (.s1 (.l1 3 7 6) (.l1 4 7 6) (.l1 4 7 6) (.l1 4 7 6))
    (.l1 1 9 6))

private def subC_27 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 7 5) (.l1 4 7 5) (.l1 3 7 5) (.l1 3 7 6))
    (.s1 (.l2 5 7 5 2 5) (.l1 1 9 6) (.l1 0 7 8) (.l1 4 7 6))
    (.l1 1 7 4)
    (.l2 3 7 6 9 5))

private def subC_28 : CertTreeC :=
  (.s2
    (.s1 (.l1 4 7 5) (.l1 5 7 6) (.l1 1 7 6) (.l1 4 7 6))
    (.l1 1 9 6)
    (.l1 1 7 6)
    (.l1 3 9 6))

private def subC_29 : CertTreeC :=
  (.s2
    (.l1 5 9 5)
    (.l1 5 9 3)
    (.l1 5 9 5)
    (.s1 (.l1 7 9 3) (.l1 7 1 5) (.l2 5 7 3 7 3) (.l1 6 7 3)))

private def subC_30 : CertTreeC :=
  (.s2
    (.l1 4 9 6)
    (.s1 (.l1 5 9 3) (.l1 5 1 5) (.l1 5 9 6) (.l1 5 7 3))
    (.l1 4 7 5)
    (.l1 5 7 5))

private def subC_31 : CertTreeC :=
  (.s2
    (.l2 3 9 6 9 3)
    (.l1 4 9 3)
    (.s1 (.l2 5 9 5 9 5) (.l2 5 9 5 1 5) (.l2 3 7 6 7 0) (.l1 3 7 6))
    (.l2 4 7 6 7 3))

private def subC_32 : CertTreeC :=
  (.s2 (.l1 1 7 6) (.l1 4 7 6) (.l2 3 7 6 7 5) (.l1 5 7 3))

private def subC_33 : CertTreeC :=
  (.s2
    (.s1 (.l2 3 7 6 9 6) (.l1 4 9 6) (.l2 1 7 6 9 4) (.l2 3 7 6 9 6))
    (.l2 4 9 6 9 5)
    (.s1 (.l1 13 4 3) (.l1 3 9 6) (.l1 13 4 3) (.l1 1 9 6))
    (.s1 (.l1 13 8 3) (.l1 13 8 3) (.l1 7 9 3) (.l1 1 9 4)))

private def subC_34 : CertTreeC :=
  (.s2
    (.l1 2 9 6)
    (.l1 2 9 6)
    (.s1 (.l1 3 9 6) (.l1 1 9 6) (.l1 1 9 6) (.l1 1 9 6))
    (.s1 (.l1 13 8 3) (.l1 15 8 3) (.l1 1 9 4) (.l1 3 9 4)))

private def subC_35 : CertTreeC :=
  (.s2
    (.l1 9 4 7)
    (.l1 1 9 4)
    (.s1 (.l1 13 4 3) (.l1 2 9 4) (.l1 13 4 3) (.l1 1 9 4))
    (.l1 12 4 3))

private def subC_36 : CertTreeC :=
  (.s2 (.l1 1 9 6) (.l1 3 9 6) (.l1 1 9 6) (.l1 1 9 4))

private def subC_37 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 8 3) (.l1 15 8 3) (.l2 15 0 3 1 3) (.l2 15 0 3 1 3))
    (.l2 15 8 3 1 5)
    (.l1 14 8 3)
    (.l2 13 8 5 1 5))

private def subC_38 : CertTreeC :=
  (.s1
    (.l2 5 7 3 9 5)
    (.l2 5 7 3 9 5)
    (.l2 5 7 3 9 5)
    (.s2 (.l2 5 7 3 1 5) (.l1 5 7 3) (.l1 15 8 3) (.l1 15 1 3)))

private def subC_39 : CertTreeC :=
  (.l1 7 7 3)

private def subC_40 : CertTreeC :=
  (.l2 7 7 3 1 3)

private def subC_41 : CertTreeC :=
  (.s1 (.l1 7 1 3) (.l2 15 8 5 1 5) (.l1 7 7 3) (.l1 15 1 3))

private def subC_42 : CertTreeC :=
  (.s2
    (.l2 1 9 4 9 0)
    (.l2 11 4 2 4 0)
    (.s1 (.l1 13 8 3) (.l1 15 8 3) (.l1 10 4 2) (.l1 1 9 4))
    (.l2 13 8 3 4 5))

private def subC_43 : CertTreeC :=
  (.s2
    (.s1 (.l2 7 7 3 7 3) (.l2 1 7 4 9 4) (.l1 9 4 9) (.l1 9 4 9))
    (.l1 5 7 3)
    (.l1 1 9 4)
    (.s1 (.l1 7 7 3) (.l1 15 1 3) (.l1 5 7 3) (.l1 7 1 3)))

private def subC_44 : CertTreeC :=
  (.s2
    (.s1 (.l1 4 2 5) (.l2 5 2 5 2 5) (.l2 4 2 4 2 5) (.l2 12 8 9 8 3))
    (.l1 1 7 8)
    (.l2 1 7 4 7 0)
    (.l1 9 8 7))

private def subC_45 : CertTreeC :=
  (.s2 (.l2 1 7 4 2 6) (.l1 1 7 8) (.l1 1 7 4) (.l1 9 8 7))

private def subC_46 : CertTreeC :=
  (.s2
    (.s1 (.l2 5 2 0 2 0) (.l2 1 7 8 7 8) (.l2 15 6 5 6 5) (.l2 9 6 2 6 2))
    (.l2 3 7 4 7 3)
    (.l2 11 6 9 6 3)
    (.l1 0 7 8))

private def subC_47 : CertTreeC :=
  (.s2
    (.s1 (.l2 4 2 4 2 3) (.l1 1 2 6) (.l2 4 2 4 2 3) (.l1 1 2 6))
    (.l2 1 7 8 7 8)
    (.l2 9 6 9 6 2)
    (.l1 9 8 2))

private def subC_48 : CertTreeC :=
  (.s2
    (.l2 2 7 8 7 3)
    (.s1 (.l2 3 7 8 7 3) (.l1 13 4 5) (.l1 1 7 6) (.l1 1 7 6))
    (.l1 13 8 5)
    (.s1 (.l1 13 4 5) (.l1 13 4 5) (.l1 13 4 5) (.l1 13 4 5)))

private def subC_49 : CertTreeC :=
  (.s2
    (.l1 1 7 8)
    (.s1 (.l1 1 7 8) (.l1 0 7 8) (.l1 3 7 6) (.l1 3 7 6))
    (.l1 1 7 8)
    (.l2 1 7 6 7 8))

private def subC_50 : CertTreeC :=
  (.s2
    (.l1 1 7 6)
    (.s1 (.l1 3 7 6) (.l1 1 7 6) (.l1 11 6 5) (.l1 4 7 6))
    (.s1 (.l1 1 7 8) (.l1 13 8 5) (.l1 13 8 5) (.l1 13 8 5))
    (.s1 (.l1 7 7 5) (.l1 1 7 8) (.l1 8 7 5) (.l2 3 7 1 7 6)))

private def subC_51 : CertTreeC :=
  (.s2
    (.l1 1 7 6)
    (.l1 3 7 6)
    (.l2 1 9 1 7 8)
    (.s1
      (.l1 2 7 8)
      (.s2 (.l1 4 7 6) (.l1 13 4 5) (.l2 5 7 1 7 3) (.l2 13 0 5 4 5))
      (.l2 12 8 5 4 5)
      (.s2 (.l1 1 9 8) (.l1 5 7 6) (.l1 1 9 8) (.l2 5 9 1 7 6))))

private def subC_52 : CertTreeC :=
  (.s2 (.l1 1 2 4) (.l1 9 8 2) (.l2 11 4 2 6 2) (.l1 9 8 2))

private def subC_53 : CertTreeC :=
  (.s2 (.l1 9 4 2) (.l1 9 8 2) (.l1 10 4 2) (.l1 9 4 2))

private def subC_54 : CertTreeC :=
  (.s2
    (.l1 9 6 2)
    (.l1 9 8 2)
    (.l1 1 2 0)
    (.s1 (.l2 11 8 2 6 2) (.l1 9 8 2) (.l1 1 2 0) (.l1 9 8 2)))

private def subC_55 : CertTreeC :=
  (.s2 (.l1 9 6 2) (.l1 9 8 2) (.l2 9 4 7 6 2) (.l1 9 8 2))

private def subC_56 : CertTreeC :=
  (.s2
    (.s1 (.l1 1 7 4) (.l1 9 8 2) (.l1 12 8 5) (.l1 9 8 2))
    (.l2 0 9 4 7 4)
    (.l1 11 8 2)
    (.l1 12 8 5))

private def subC_57 : CertTreeC :=
  (.s2
    (.l2 11 8 2 4 5)
    (.s1 (.l1 13 4 5) (.l1 12 4 5) (.l1 9 4 2) (.l2 9 4 2 4 9))
    (.l1 11 4 2)
    (.l1 9 4 2))

private def subC_58 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 8 5) (.l1 9 8 2) (.l1 12 8 5) (.l1 10 8 5))
    (.s1 (.l1 13 8 5) (.l1 13 8 5) (.l1 13 8 5) (.l1 13 8 5))
    (.l1 9 8 2)
    (.l2 10 8 5 8 5))

private def subC_59 : CertTreeC :=
  (.l2 9 8 2 8 9)

private def subC_60 : CertTreeC :=
  (.s1
    (.l1 12 8 5)
    (.s2 (.l2 12 8 2 4 5) (.l2 9 8 2 4 9) (.l1 9 8 2) (.l1 12 4 5))
    (.l1 11 8 5)
    (.s2 (.l1 1 9 8) (.l2 12 8 5 4 5) (.l1 9 8 2) (.l1 11 8 2)))

private def subC_61 : CertTreeC :=
  (.l1 9 8 2)

private def subC_62 : CertTreeC :=
  (.s1 (.l1 13 8 2) (.l1 12 8 2) (.l1 13 8 2) (.l1 12 8 2))

private def subC_63 : CertTreeC :=
  (.s2 (.l1 2 7 6) (.l1 1 7 6) (.l1 1 7 6) (.l1 1 9 6))

private def subC_64 : CertTreeC :=
  (.s2 (.l2 3 7 6 2 6) (.l1 1 9 6) (.l1 9 6 7) (.l1 1 9 6))

private def subC_65 : CertTreeC :=
  (.s2 (.l2 1 7 4 2 6) (.l1 1 9 6) (.l1 1 2 6) (.l1 1 9 6))

private def subC_66 : CertTreeC :=
  (.s2
    (.l1 9 6 0)
    (.s1 (.l1 1 9 6) (.l2 3 9 6 2 6) (.l1 1 9 6) (.l1 9 6 0))
    (.l1 1 2 6)
    (.l1 1 9 6))

private def subC_67 : CertTreeC :=
  (.s2
    (.l1 3 7 6)
    (.l1 1 7 6)
    (.l2 3 9 6 7 3)
    (.s1 (.l1 4 7 3) (.l1 5 7 3) (.l2 1 7 6 7 8) (.l1 1 7 6)))

private def subC_68 : CertTreeC :=
  (.s2
    (.l1 3 9 6)
    (.l1 4 9 3)
    (.s1 (.l1 1 9 6) (.l1 9 4 7) (.l1 1 9 6) (.l1 4 9 3))
    (.l2 0 7 4 7 8))

private def subC_69 : CertTreeC :=
  (.l1 1 9 6)

private def subC_70 : CertTreeC :=
  (.s1 (.l1 4 9 6) (.l1 5 9 6) (.l1 4 9 6) (.l1 5 9 6))

private def subC_71 : CertTreeC :=
  (.l2 1 9 6 9 8)

private def subC_72 : CertTreeC :=
  (.s1
    (.s2 (.l1 1 9 6) (.l1 4 7 3) (.l2 4 9 6 7 3) (.l2 1 9 6 7 8))
    (.l1 4 9 3)
    (.s2 (.l1 1 9 6) (.l1 3 9 6) (.l1 9 8 9) (.l2 4 9 3 7 3))
    (.l1 3 9 3))

private def subC_73 : CertTreeC :=
  (.s2
    (.l1 1 9 6)
    (.l2 2 9 3 9 3)
    (.s1 (.l1 1 9 6) (.l1 5 9 3) (.l1 2 9 3) (.l1 4 9 3))
    (.s1 (.l1 5 9 3) (.l1 5 9 3) (.l1 5 9 3) (.l1 5 9 3)))

private def subC_74 : CertTreeC :=
  (.s2 (.l1 9 4 7) (.l1 1 9 4) (.l2 9 4 7 6 2) (.l1 9 4 9))

private def subC_75 : CertTreeC :=
  (.s2
    (.l2 9 4 7 4 0)
    (.l1 1 9 4)
    (.s1 (.l2 13 6 3 6 3) (.l1 12 6 3) (.l2 4 9 8 9 5) (.l2 12 6 7 6 3))
    (.l1 9 4 9))

private def subC_76 : CertTreeC :=
  (.s2
    (.l2 1 2 8 2 6)
    (.l1 1 9 6)
    (.s1 (.l1 9 6 2) (.l2 12 6 7 6 5) (.l1 9 6 2) (.l2 12 6 7 6 5))
    (.l2 9 4 9 4 9))

private def subC_77 : CertTreeC :=
  (.s2
    (.l2 3 2 8 2 5)
    (.l1 0 9 4)
    (.s1 (.l2 9 4 9 4 9) (.l2 13 6 0 6 0) (.l2 1 2 6 2 6) (.l2 7 2 3 2 3))
    (.l2 11 4 7 4 5))

private def subC_78 : CertTreeC :=
  (.s2
    (.l1 9 4 9)
    (.l2 9 4 2 4 9)
    (.l1 9 4 9)
    (.s1 (.l1 0 9 4) (.l1 9 4 9) (.l1 11 4 2) (.l1 11 4 2)))

private def subC_79 : CertTreeC :=
  (.s2
    (.l1 5 9 3)
    (.s1 (.l1 5 7 3) (.l1 5 7 3) (.l1 5 7 3) (.l1 5 7 3))
    (.l2 10 4 9 4 5)
    (.s1 (.l1 5 7 3) (.l2 11 4 9 4 5) (.l1 9 4 2) (.l1 9 4 2)))

private def subC_80 : CertTreeC :=
  (.s2
    (.l2 9 8 1 4 9)
    (.s1
      (.s2 (.l2 13 4 1 4 5) (.l2 5 0 3 7 3) (.l1 12 4 2) (.l1 5 7 3))
      (.l1 10 4 9)
      (.s2 (.l1 9 8 9) (.l2 13 8 1 4 2) (.l1 9 8 9) (.l1 13 4 2))
      (.l2 4 9 3 7 3))
    (.l1 9 4 2)
    (.l1 11 4 2))

private def subC_81 : CertTreeC :=
  (.s2
    (.s1 (.l1 5 9 3) (.l1 9 4 9) (.l1 5 9 3) (.l1 5 9 3))
    (.s1 (.l1 9 4 9) (.l1 15 4 3) (.l2 11 4 1 4 2) (.l1 8 4 3))
    (.l1 9 4 2)
    (.s1 (.l1 9 4 2) (.l1 11 4 2) (.l1 12 4 2) (.l1 3 2 3)))

private theorem chkC_0 :
    checkTreeC 2 0 2 0 0 1 0 0 subC_0 = true := by
  decide +kernel

private theorem chkC_1 :
    checkTreeC 2 0 2 0 1 1 0 0 subC_1 = true := by
  decide +kernel

private theorem chkC_2 :
    checkTreeC 2 0 2 1 0 1 0 0 subC_2 = true := by
  decide +kernel

private theorem chkC_3 :
    checkTreeC 2 0 2 1 1 1 0 0 subC_3 = true := by
  decide +kernel

private theorem chkC_4 :
    checkTreeC 2 0 2 0 0 2 0 2 subC_4 = true := by
  decide +kernel

private theorem chkC_5 :
    checkTreeC 2 0 2 0 0 2 0 3 subC_5 = true := by
  decide +kernel

private theorem chkC_6 :
    checkTreeC 2 0 2 0 0 2 1 2 subC_6 = true := by
  decide +kernel

private theorem chkC_7 :
    checkTreeC 2 0 2 0 0 2 1 3 subC_7 = true := by
  decide +kernel

private theorem chkC_8 :
    checkTreeC 2 0 2 0 1 1 0 1 subC_8 = true := by
  decide +kernel

private theorem chkC_9 :
    checkTreeC 2 0 2 1 0 1 0 1 subC_9 = true := by
  decide +kernel

private theorem chkC_10 :
    checkTreeC 2 0 2 1 1 1 0 1 subC_10 = true := by
  decide +kernel

private theorem chkC_11 :
    checkTreeC 2 0 2 0 0 1 1 0 subC_11 = true := by
  decide +kernel

private theorem chkC_12 :
    checkTreeC 2 0 2 0 1 2 2 0 subC_12 = true := by
  decide +kernel

private theorem chkC_13 :
    checkTreeC 2 0 2 0 1 2 2 1 subC_13 = true := by
  decide +kernel

private theorem chkC_14 :
    checkTreeC 2 0 2 0 1 2 3 0 subC_14 = true := by
  decide +kernel

private theorem chkC_15 :
    checkTreeC 2 0 2 0 1 2 3 1 subC_15 = true := by
  decide +kernel

private theorem chkC_16 :
    checkTreeC 2 0 2 1 0 1 1 0 subC_16 = true := by
  decide +kernel

private theorem chkC_17 :
    checkTreeC 2 0 2 1 1 1 1 0 subC_17 = true := by
  decide +kernel

private theorem chkC_18 :
    checkTreeC 2 0 2 0 0 1 1 1 subC_18 = true := by
  decide +kernel

private theorem chkC_19 :
    checkTreeC 2 0 2 0 1 1 1 1 subC_19 = true := by
  decide +kernel

private theorem chkC_20 :
    checkTreeC 2 0 2 1 0 1 1 1 subC_20 = true := by
  decide +kernel

private theorem chkC_21 :
    checkTreeC 2 0 2 1 1 1 1 1 subC_21 = true := by
  decide +kernel

private theorem chkC_22 :
    checkTreeC 2 0 2 0 2 2 0 0 subC_22 = true := by
  decide +kernel

private theorem chkC_23 :
    checkTreeC 2 0 2 0 2 2 0 1 subC_23 = true := by
  decide +kernel

private theorem chkC_24 :
    checkTreeC 2 0 2 0 2 2 1 0 subC_24 = true := by
  decide +kernel

private theorem chkC_25 :
    checkTreeC 2 0 2 0 2 2 1 1 subC_25 = true := by
  decide +kernel

private theorem chkC_26 :
    checkTreeC 2 0 2 0 3 1 0 0 subC_26 = true := by
  decide +kernel

private theorem chkC_27 :
    checkTreeC 2 0 2 1 2 1 0 0 subC_27 = true := by
  decide +kernel

private theorem chkC_28 :
    checkTreeC 2 0 2 1 3 1 0 0 subC_28 = true := by
  decide +kernel

private theorem chkC_29 :
    checkTreeC 2 0 2 0 2 1 0 1 subC_29 = true := by
  decide +kernel

private theorem chkC_30 :
    checkTreeC 2 0 2 0 3 1 0 1 subC_30 = true := by
  decide +kernel

private theorem chkC_31 :
    checkTreeC 2 0 2 1 2 1 0 1 subC_31 = true := by
  decide +kernel

private theorem chkC_32 :
    checkTreeC 2 0 2 1 3 1 0 1 subC_32 = true := by
  decide +kernel

private theorem chkC_33 :
    checkTreeC 2 0 2 0 2 1 1 0 subC_33 = true := by
  decide +kernel

private theorem chkC_34 :
    checkTreeC 2 0 2 0 3 1 1 0 subC_34 = true := by
  decide +kernel

private theorem chkC_35 :
    checkTreeC 2 0 2 1 2 1 1 0 subC_35 = true := by
  decide +kernel

private theorem chkC_36 :
    checkTreeC 2 0 2 1 3 1 1 0 subC_36 = true := by
  decide +kernel

private theorem chkC_37 :
    checkTreeC 2 0 2 0 2 1 1 1 subC_37 = true := by
  decide +kernel

private theorem chkC_38 :
    checkTreeC 2 0 2 0 3 2 2 2 subC_38 = true := by
  decide +kernel

private theorem chkC_39 :
    checkTreeC 2 0 2 0 3 2 2 3 subC_39 = true := by
  decide +kernel

private theorem chkC_40 :
    checkTreeC 2 0 2 0 3 2 3 2 subC_40 = true := by
  decide +kernel

private theorem chkC_41 :
    checkTreeC 2 0 2 0 3 2 3 3 subC_41 = true := by
  decide +kernel

private theorem chkC_42 :
    checkTreeC 2 0 2 1 2 1 1 1 subC_42 = true := by
  decide +kernel

private theorem chkC_43 :
    checkTreeC 2 0 2 1 3 1 1 1 subC_43 = true := by
  decide +kernel

private theorem chkC_44 :
    checkTreeC 2 0 2 2 0 1 0 0 subC_44 = true := by
  decide +kernel

private theorem chkC_45 :
    checkTreeC 2 0 2 2 1 1 0 0 subC_45 = true := by
  decide +kernel

private theorem chkC_46 :
    checkTreeC 2 0 2 3 0 1 0 0 subC_46 = true := by
  decide +kernel

private theorem chkC_47 :
    checkTreeC 2 0 2 3 1 1 0 0 subC_47 = true := by
  decide +kernel

private theorem chkC_48 :
    checkTreeC 2 0 2 2 0 1 0 1 subC_48 = true := by
  decide +kernel

private theorem chkC_49 :
    checkTreeC 2 0 2 2 1 1 0 1 subC_49 = true := by
  decide +kernel

private theorem chkC_50 :
    checkTreeC 2 0 2 3 0 1 0 1 subC_50 = true := by
  decide +kernel

private theorem chkC_51 :
    checkTreeC 2 0 2 3 1 1 0 1 subC_51 = true := by
  decide +kernel

private theorem chkC_52 :
    checkTreeC 2 0 2 2 0 1 1 0 subC_52 = true := by
  decide +kernel

private theorem chkC_53 :
    checkTreeC 2 0 2 2 1 1 1 0 subC_53 = true := by
  decide +kernel

private theorem chkC_54 :
    checkTreeC 2 0 2 3 0 1 1 0 subC_54 = true := by
  decide +kernel

private theorem chkC_55 :
    checkTreeC 2 0 2 3 1 1 1 0 subC_55 = true := by
  decide +kernel

private theorem chkC_56 :
    checkTreeC 2 0 2 2 0 1 1 1 subC_56 = true := by
  decide +kernel

private theorem chkC_57 :
    checkTreeC 2 0 2 2 1 1 1 1 subC_57 = true := by
  decide +kernel

private theorem chkC_58 :
    checkTreeC 2 0 2 3 0 1 1 1 subC_58 = true := by
  decide +kernel

private theorem chkC_59 :
    checkTreeC 2 0 2 3 1 2 2 2 subC_59 = true := by
  decide +kernel

private theorem chkC_60 :
    checkTreeC 2 0 2 3 1 2 2 3 subC_60 = true := by
  decide +kernel

private theorem chkC_61 :
    checkTreeC 2 0 2 3 1 2 3 2 subC_61 = true := by
  decide +kernel

private theorem chkC_62 :
    checkTreeC 2 0 2 3 1 2 3 3 subC_62 = true := by
  decide +kernel

private theorem chkC_63 :
    checkTreeC 2 0 2 2 2 1 0 0 subC_63 = true := by
  decide +kernel

private theorem chkC_64 :
    checkTreeC 2 0 2 2 3 1 0 0 subC_64 = true := by
  decide +kernel

private theorem chkC_65 :
    checkTreeC 2 0 2 3 2 1 0 0 subC_65 = true := by
  decide +kernel

private theorem chkC_66 :
    checkTreeC 2 0 2 3 3 1 0 0 subC_66 = true := by
  decide +kernel

private theorem chkC_67 :
    checkTreeC 2 0 2 2 2 1 0 1 subC_67 = true := by
  decide +kernel

private theorem chkC_68 :
    checkTreeC 2 0 2 2 3 1 0 1 subC_68 = true := by
  decide +kernel

private theorem chkC_69 :
    checkTreeC 2 0 2 3 2 2 0 2 subC_69 = true := by
  decide +kernel

private theorem chkC_70 :
    checkTreeC 2 0 2 3 2 2 0 3 subC_70 = true := by
  decide +kernel

private theorem chkC_71 :
    checkTreeC 2 0 2 3 2 2 1 2 subC_71 = true := by
  decide +kernel

private theorem chkC_72 :
    checkTreeC 2 0 2 3 2 2 1 3 subC_72 = true := by
  decide +kernel

private theorem chkC_73 :
    checkTreeC 2 0 2 3 3 1 0 1 subC_73 = true := by
  decide +kernel

private theorem chkC_74 :
    checkTreeC 2 0 2 2 2 1 1 0 subC_74 = true := by
  decide +kernel

private theorem chkC_75 :
    checkTreeC 2 0 2 2 3 1 1 0 subC_75 = true := by
  decide +kernel

private theorem chkC_76 :
    checkTreeC 2 0 2 3 2 1 1 0 subC_76 = true := by
  decide +kernel

private theorem chkC_77 :
    checkTreeC 2 0 2 3 3 1 1 0 subC_77 = true := by
  decide +kernel

private theorem chkC_78 :
    checkTreeC 2 0 2 2 2 1 1 1 subC_78 = true := by
  decide +kernel

private theorem chkC_79 :
    checkTreeC 2 0 2 2 3 1 1 1 subC_79 = true := by
  decide +kernel

private theorem chkC_80 :
    checkTreeC 2 0 2 3 2 1 1 1 subC_80 = true := by
  decide +kernel

private theorem chkC_81 :
    checkTreeC 2 0 2 3 3 1 1 1 subC_81 = true := by
  decide +kernel

/-- Complex-case certificate tree for chart pair `(2, 0)`. -/
def certTreeC_2_0 : CertTreeC :=
  (.s1
    (.s2
      (.s1 subC_0 subC_1 subC_2 subC_3)
      (.s1 (.s2 subC_4 subC_5 subC_6 subC_7) subC_8 subC_9 subC_10)
      (.s1 subC_11 (.s2 subC_12 subC_13 subC_14 subC_15) subC_16 subC_17)
      (.s1 subC_18 subC_19 subC_20 subC_21))
    (.s2
      (.s1 (.s2 subC_22 subC_23 subC_24 subC_25) subC_26 subC_27 subC_28)
      (.s1 subC_29 subC_30 subC_31 subC_32)
      (.s1 subC_33 subC_34 subC_35 subC_36)
      (.s1 subC_37 (.s2 subC_38 subC_39 subC_40 subC_41) subC_42 subC_43))
    (.s2
      (.s1 subC_44 subC_45 subC_46 subC_47)
      (.s1 subC_48 subC_49 subC_50 subC_51)
      (.s1 subC_52 subC_53 subC_54 subC_55)
      (.s1 subC_56 subC_57 subC_58 (.s2 subC_59 subC_60 subC_61 subC_62)))
    (.s2
      (.s1 subC_63 subC_64 subC_65 subC_66)
      (.s1 subC_67 subC_68 (.s2 subC_69 subC_70 subC_71 subC_72) subC_73)
      (.s1 subC_74 subC_75 subC_76 subC_77)
      (.s1 subC_78 subC_79 subC_80 subC_81)))

/-- Kernel verification of `certTreeC_2_0`. -/
theorem certC_2_0_valid :
    checkTreeC 2 0 0 0 0 0 0 0 certTreeC_2_0 = true :=
  (checkTreeC_s1
    (checkTreeC_s2
      (checkTreeC_s1 chkC_0 chkC_1 chkC_2 chkC_3)
      (checkTreeC_s1 (checkTreeC_s2 chkC_4 chkC_5 chkC_6 chkC_7) chkC_8 chkC_9 chkC_10)
      (checkTreeC_s1 chkC_11 (checkTreeC_s2 chkC_12 chkC_13 chkC_14 chkC_15) chkC_16 chkC_17)
      (checkTreeC_s1 chkC_18 chkC_19 chkC_20 chkC_21))
    (checkTreeC_s2
      (checkTreeC_s1 (checkTreeC_s2 chkC_22 chkC_23 chkC_24 chkC_25) chkC_26 chkC_27 chkC_28)
      (checkTreeC_s1 chkC_29 chkC_30 chkC_31 chkC_32)
      (checkTreeC_s1 chkC_33 chkC_34 chkC_35 chkC_36)
      (checkTreeC_s1 chkC_37 (checkTreeC_s2 chkC_38 chkC_39 chkC_40 chkC_41) chkC_42 chkC_43))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_44 chkC_45 chkC_46 chkC_47)
      (checkTreeC_s1 chkC_48 chkC_49 chkC_50 chkC_51)
      (checkTreeC_s1 chkC_52 chkC_53 chkC_54 chkC_55)
      (checkTreeC_s1 chkC_56 chkC_57 chkC_58 (checkTreeC_s2 chkC_59 chkC_60 chkC_61 chkC_62)))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_63 chkC_64 chkC_65 chkC_66)
      (checkTreeC_s1 chkC_67 chkC_68 (checkTreeC_s2 chkC_69 chkC_70 chkC_71 chkC_72) chkC_73)
      (checkTreeC_s1 chkC_74 chkC_75 chkC_76 chkC_77)
      (checkTreeC_s1 chkC_78 chkC_79 chkC_80 chkC_81)))

end Papers.arxiv_2611_11577
