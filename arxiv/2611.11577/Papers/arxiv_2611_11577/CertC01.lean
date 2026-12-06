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
# Complex-Case Separation Certificate for Chart Pair `(0, 1)`

Kernel-verified separation certificate tree for chart pair `c₁ = 0`, `c₂ = 1`.

## Main declarations

- `Papers.arxiv_2611_11577.certTreeC_0_1`: certificate tree.
- `Papers.arxiv_2611_11577.certC_0_1_valid`: kernel check `checkTreeC` returns `true`.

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
    (.l1 5 7 6)
    (.l1 5 7 6)
    (.s1 (.l1 9 5 7) (.l1 11 5 7) (.l2 15 9 4 5 8) (.l2 4 9 1 7 6))
    (.l1 15 5 8))

private def subC_1 : CertTreeC :=
  (.s2
    (.l2 7 9 6 5 6)
    (.l1 7 5 6)
    (.s1 (.l1 7 5 6) (.l1 7 5 6) (.l1 7 5 6) (.l1 7 5 6))
    (.s1 (.l1 15 5 8) (.l1 15 5 8) (.l1 15 5 8) (.l1 15 5 8)))

private def subC_2 : CertTreeC :=
  (.s2
    (.s1 (.l1 4 7 6) (.l1 4 7 6) (.l1 5 7 6) (.l1 5 9 6))
    (.l1 7 9 6)
    (.s1 (.l2 13 5 4 5 8) (.l2 5 9 1 7 6) (.l2 13 9 4 5 8) (.l2 13 5 4 5 8))
    (.s1 (.l1 7 9 8) (.l1 13 5 8) (.l1 15 9 8) (.l1 7 9 8)))

private def subC_3 : CertTreeC :=
  (.s2
    (.l2 6 9 1 0 6)
    (.l1 7 9 6)
    (.s1
      (.l2 7 9 8 5 6)
      (.l2 7 9 8 5 6)
      (.s2 (.l1 4 9 6) (.l1 5 9 6) (.l2 4 9 1 7 6) (.l1 7 9 6))
      (.l2 7 9 8 5 6))
    (.s1 (.l1 15 5 8) (.l1 13 5 8) (.l1 7 9 6) (.l1 13 5 8)))

private def subC_4 : CertTreeC :=
  (.s1 (.l2 13 5 6 5 3) (.l2 13 5 1 5 3) (.l2 5 7 8 7 8) (.l2 13 5 1 5 3))

private def subC_5 : CertTreeC :=
  (.s1 (.l2 5 7 8 7 8) (.l2 13 5 6 5 6) (.l2 5 7 8 7 8) (.l2 13 5 8 5 8))

private def subC_6 : CertTreeC :=
  (.l2 7 2 6 9 8)

private def subC_7 : CertTreeC :=
  (.l2 7 3 6 2 6)

private def subC_8 : CertTreeC :=
  (.s2
    (.l1 15 5 6)
    (.l2 8 0 6 0 6)
    (.s1 (.l2 13 5 6 5 3) (.l1 13 5 6) (.l2 13 5 6 5 8) (.l1 13 5 6))
    (.l2 15 5 6 9 6))

private def subC_9 : CertTreeC :=
  (.s2 (.l2 8 7 8 9 8) (.l2 14 0 8 9 8) (.l2 13 5 8 9 8) (.l1 8 2 6))

private def subC_10 : CertTreeC :=
  (.s2
    (.l1 15 5 8)
    (.l2 13 5 8 0 8)
    (.l2 5 2 8 9 8)
    (.s1 (.l1 7 2 6) (.l2 13 5 6 9 8) (.l1 5 2 8) (.l2 15 5 6 9 8)))

private def subC_11 : CertTreeC :=
  (.s1 (.l1 13 5 8) (.l1 15 5 8) (.l1 13 5 8) (.l1 15 5 8))

private def subC_12 : CertTreeC :=
  (.s1 (.l1 15 5 8) (.l1 7 5 8) (.l1 8 5 8) (.l1 15 5 8))

private def subC_13 : CertTreeC :=
  (.s1 (.l1 7 5 4) (.l1 7 5 8) (.l1 15 5 8) (.l1 7 5 8))

private def subC_14 : CertTreeC :=
  (.s1
    (.l1 5 2 8)
    (.s2 (.l1 5 2 4) (.l1 5 2 8) (.l1 5 2 8) (.l1 5 2 8))
    (.l1 5 2 8)
    (.l1 5 2 8))

private def subC_15 : CertTreeC :=
  (.s1 (.l1 1 7 1) (.l1 9 1 7) (.l1 15 5 8) (.l1 9 1 7))

private def subC_16 : CertTreeC :=
  (.s1 (.l1 7 5 8) (.l2 7 2 8 5 8) (.l1 15 5 8) (.l1 7 5 8))

private def subC_17 : CertTreeC :=
  (.s1 (.l1 7 5 8) (.l1 11 1 7) (.l1 7 5 8) (.l1 7 5 8))

private def subC_18 : CertTreeC :=
  (.s1
    (.s2 (.l1 7 5 8) (.l1 5 2 8) (.l1 5 5 8) (.l1 6 2 8))
    (.l2 7 9 8 5 8)
    (.l2 14 9 8 1 8)
    (.l2 14 9 8 1 8))

private def subC_19 : CertTreeC :=
  (.s1
    (.l1 14 5 8)
    (.l1 15 5 8)
    (.s2
      (.s1 (.l1 13 5 4) (.l1 13 5 8) (.l1 11 5 4) (.l2 13 5 4 2 8))
      (.l1 7 9 8)
      (.l1 13 5 8)
      (.l1 13 2 8))
    (.l2 15 9 8 5 8))

private def subC_20 : CertTreeC :=
  (.l2 5 9 8 7 8)

private def subC_21 : CertTreeC :=
  (.s1 (.l1 13 2 8) (.l1 7 5 8) (.l1 13 2 4) (.l1 13 2 8))

private def subC_22 : CertTreeC :=
  (.l1 7 2 8)

private def subC_23 : CertTreeC :=
  (.s1
    (.l1 15 5 8)
    (.l1 7 5 8)
    (.s2 (.l1 15 5 8) (.l1 15 9 8) (.l1 15 5 8) (.l1 15 9 8))
    (.l1 7 5 8))

private def subC_24 : CertTreeC :=
  (.s1
    (.l2 5 2 8 7 8)
    (.s2 (.l1 8 9 8) (.l1 13 5 8) (.l1 15 9 8) (.l1 13 9 8))
    (.l1 5 9 8)
    (.l1 15 9 8))

private def subC_25 : CertTreeC :=
  (.s1 (.l1 7 5 8) (.l1 5 5 8) (.l2 13 2 8 1 8) (.l2 13 2 7 1 8))

private def subC_26 : CertTreeC :=
  (.l1 15 9 8)

private def subC_27 : CertTreeC :=
  (.s2
    (.l2 7 2 6 2 8)
    (.l1 7 2 6)
    (.s1
      (.l1 5 2 8)
      (.l1 4 2 0)
      (.l1 5 2 8)
      (.s2 (.l1 5 2 8) (.l1 5 2 8) (.l1 5 2 8) (.l1 5 2 0)))
    (.l2 14 2 6 1 6))

private def subC_28 : CertTreeC :=
  (.s1
    (.l2 5 2 6 7 8)
    (.l2 5 2 6 7 8)
    (.l1 6 2 8)
    (.s2 (.l1 7 9 8) (.l1 13 5 6) (.l1 5 2 8) (.l1 7 2 6)))

private def subC_29 : CertTreeC :=
  (.s1 (.l1 7 2 6) (.l1 7 2 6) (.l1 5 2 6) (.l1 8 2 6))

private def subC_30 : CertTreeC :=
  (.l2 8 9 6 9 8)

private def subC_31 : CertTreeC :=
  (.s1 (.l1 1 2 0) (.l2 13 4 6 9 6) (.l2 4 2 0 7 0) (.l1 15 9 6))

private def subC_32 : CertTreeC :=
  (.s2 (.l1 7 2 8) (.l1 7 2 6) (.l1 7 2 8) (.l1 5 2 0))

private def subC_33 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 2 8) (.l2 6 2 8 9 8) (.l1 7 9 8) (.l1 5 9 8))
    (.l1 15 9 6)
    (.l1 7 9 8)
    (.l1 15 9 6))

private def subC_34 : CertTreeC :=
  (.s2
    (.l2 8 5 1 5 1)
    (.l1 7 5 6)
    (.l2 7 5 8 5 6)
    (.s1 (.l1 5 5 6) (.l2 5 2 6 5 6) (.l1 5 5 6) (.l2 5 9 6 5 6)))

private def subC_35 : CertTreeC :=
  (.s1 (.l2 5 5 6 5 6) (.l2 13 9 7 9 7) (.l2 5 9 6 9 6) (.l2 13 9 7 9 7))

private def subC_36 : CertTreeC :=
  (.s1 (.l2 5 2 6 0 6) (.l2 5 2 6 5 6) (.l2 5 2 6 0 6) (.l2 13 9 7 9 7))

private def subC_37 : CertTreeC :=
  (.l2 15 5 3 5 2)

private def subC_38 : CertTreeC :=
  (.l2 15 9 8 5 3)

private def subC_39 : CertTreeC :=
  (.s2
    (.l2 5 9 1 9 6)
    (.l1 7 9 6)
    (.s1 (.l2 5 9 8 5 6) (.l1 15 5 3) (.l2 7 9 8 5 6) (.l1 13 9 3))
    (.l2 13 9 8 9 3))

private def subC_40 : CertTreeC :=
  (.s2 (.l2 6 9 8 9 1) (.l2 8 9 8 9 7) (.l1 8 5 3) (.l2 5 9 8 9 6))

private def subC_41 : CertTreeC :=
  (.s2
    (.l1 15 5 6)
    (.l2 15 5 6 5 8)
    (.s1 (.l1 7 9 6) (.l1 7 9 6) (.l1 7 9 6) (.l1 7 9 6))
    (.s1 (.l1 15 5 6) (.l1 15 5 6) (.l1 15 5 6) (.l1 15 5 6)))

private def subC_42 : CertTreeC :=
  (.s2
    (.l1 13 5 7)
    (.l1 13 5 7)
    (.l1 7 9 6)
    (.s1 (.l1 3 7 6) (.l1 1 7 6) (.l2 12 5 7 0 8) (.l2 7 9 6 4 8)))

private def subC_43 : CertTreeC :=
  (.s2
    (.l1 15 9 8)
    (.l2 14 5 1 0 8)
    (.s1 (.l1 5 9 6) (.l1 7 9 6) (.l1 5 9 6) (.l1 15 9 8))
    (.s1
      (.l2 15 5 6 9 8)
      (.l2 15 5 6 9 8)
      (.l2 15 5 6 9 8)
      (.s2 (.l1 13 5 8) (.l1 12 5 8) (.l1 15 9 8) (.l2 12 5 7 0 8))))

private def subC_44 : CertTreeC :=
  (.s2
    (.l1 15 5 8)
    (.s1 (.l1 12 5 7) (.l1 12 5 7) (.l1 13 5 8) (.l1 13 5 7))
    (.s1 (.l1 5 9 6) (.l1 15 9 8) (.l1 15 9 8) (.l1 7 9 8))
    (.s1 (.l2 13 5 7 0 8) (.l2 5 9 6 4 6) (.l2 5 9 6 4 6) (.l2 5 9 6 4 8)))

private def subC_45 : CertTreeC :=
  (.s1 (.l1 15 5 3) (.l1 15 5 3) (.l1 8 5 3) (.l1 13 5 3))

private def subC_46 : CertTreeC :=
  (.s1
    (.l2 13 9 7 5 3)
    (.l2 13 9 7 5 3)
    (.s2 (.l1 5 5 6) (.l1 15 9 8) (.l1 15 5 3) (.l1 13 9 3))
    (.l1 14 9 3))

private def subC_47 : CertTreeC :=
  (.s1 (.l2 5 5 8 5 4) (.l1 9 1 3) (.l1 7 5 8) (.l2 12 1 7 1 3))

private def subC_48 : CertTreeC :=
  (.l2 8 9 8 5 8)

private def subC_49 : CertTreeC :=
  (.s2
    (.l1 15 5 3)
    (.l2 15 9 3 5 3)
    (.l2 6 5 0 5 3)
    (.s1
      (.l1 12 1 3)
      (.l1 13 9 3)
      (.s2 (.l1 13 9 3) (.l1 13 9 3) (.l1 13 1 3) (.l1 13 9 3))
      (.l1 13 9 3)))

private def subC_50 : CertTreeC :=
  (.s2
    (.l1 7 5 8)
    (.s1 (.l2 14 9 8 9 3) (.l1 15 9 3) (.l1 13 9 8) (.l1 15 9 8))
    (.l1 7 5 8)
    (.l1 15 9 8))

private def subC_51 : CertTreeC :=
  (.s2 (.l1 15 5 3) (.l1 15 9 3) (.l1 13 1 3) (.l1 15 9 3))

private def subC_52 : CertTreeC :=
  (.s1 (.l2 15 9 6 9 3) (.l1 15 9 6) (.l1 15 9 6) (.l1 7 9 6))

private def subC_53 : CertTreeC :=
  (.s1 (.l1 1 7 0) (.l1 9 0 7) (.l1 1 7 0) (.l1 7 9 6))

private def subC_54 : CertTreeC :=
  (.s1
    (.l2 15 9 6 9 8)
    (.s2 (.l1 13 9 3) (.l1 15 9 6) (.l1 14 9 3) (.l1 13 9 6))
    (.l2 6 9 0 9 8)
    (.l2 6 9 0 9 8))

private def subC_55 : CertTreeC :=
  (.s1 (.l1 3 7 0) (.l1 15 9 6) (.l1 15 9 6) (.l1 15 9 6))

private def subC_56 : CertTreeC :=
  (.s1 (.l1 15 9 6) (.l1 7 9 6) (.l1 7 9 6) (.l1 8 9 6))

private def subC_57 : CertTreeC :=
  (.s1 (.l1 7 9 6) (.l1 5 9 6) (.l1 7 9 6) (.l1 5 9 6))

private def subC_58 : CertTreeC :=
  (.s1
    (.s2 (.l1 13 9 3) (.l1 13 9 3) (.l1 13 9 3) (.l1 13 9 3))
    (.l1 13 9 3)
    (.l1 13 9 3)
    (.l1 13 9 3))

private def subC_59 : CertTreeC :=
  (.s1 (.l1 15 9 6) (.l1 15 4 6) (.l1 15 9 6) (.l1 7 9 6))

private def subC_60 : CertTreeC :=
  (.s1
    (.s2 (.l1 5 9 6) (.l1 8 9 8) (.l1 5 9 8) (.l1 7 9 8))
    (.l2 13 9 7 9 3)
    (.l1 7 9 8)
    (.l1 13 9 8))

private def subC_61 : CertTreeC :=
  (.s1
    (.l1 15 9 6)
    (.l1 7 9 6)
    (.l1 15 9 6)
    (.s2 (.l1 7 9 8) (.l1 7 9 6) (.l1 7 9 8) (.l1 7 9 6)))

private def subC_62 : CertTreeC :=
  (.l1 7 9 8)

private def subC_63 : CertTreeC :=
  (.s1 (.l1 13 9 6) (.l1 15 9 6) (.l2 5 9 0 7 3) (.l2 5 9 0 9 3))

private def subC_64 : CertTreeC :=
  (.l2 13 9 7 9 8)

private def subC_65 : CertTreeC :=
  (.s1
    (.l1 7 9 6)
    (.l1 6 9 6)
    (.l2 7 9 6 9 8)
    (.s2
      (.l1 15 9 8)
      (.s1 (.l1 5 9 6) (.l1 5 4 6) (.l2 5 9 3 4 6) (.l1 3 4 6))
      (.l1 5 9 3)
      (.l1 5 9 6)))

private def subC_66 : CertTreeC :=
  (.l1 15 9 3)

private def subC_67 : CertTreeC :=
  (.s1 (.l1 15 9 6) (.l1 5 9 3) (.l1 5 9 3) (.l1 5 9 3))

private def subC_68 : CertTreeC :=
  (.s1 (.l1 5 9 6) (.l1 5 9 6) (.l1 5 9 6) (.l1 15 9 3))

private def subC_69 : CertTreeC :=
  (.l1 15 9 6)

private def subC_70 : CertTreeC :=
  (.s1
    (.s2
      (.l1 5 9 3)
      (.l1 5 9 6)
      (.s1 (.l1 3 7 3) (.l2 5 9 6 7 3) (.l1 5 7 3) (.l1 5 9 3))
      (.l1 15 9 8))
    (.l2 7 9 3 9 8)
    (.l1 6 9 3)
    (.l1 7 9 3))

private def subC_71 : CertTreeC :=
  (.l2 13 9 4 9 8)

private def subC_72 : CertTreeC :=
  (.s1 (.l2 5 9 1 9 6) (.l2 5 9 1 4 6) (.l1 15 9 3) (.l1 13 9 3))

private def subC_73 : CertTreeC :=
  (.l1 7 9 8)

private def subC_74 : CertTreeC :=
  (.s1
    (.s2 (.l1 7 9 3) (.l1 7 9 8) (.l1 7 9 3) (.l1 7 9 8))
    (.l1 15 9 3)
    (.l1 7 9 3)
    (.l1 15 9 3))

private def subC_75 : CertTreeC :=
  (.s1
    (.l1 13 9 8)
    (.l1 7 9 8)
    (.l2 13 9 4 9 6)
    (.s2 (.l1 7 9 8) (.l1 5 9 8) (.l1 8 9 8) (.l1 5 9 3)))

private def subC_76 : CertTreeC :=
  (.s1 (.l1 7 9 3) (.l1 15 9 3) (.l1 15 7 3) (.l1 15 9 3))

private def subC_77 : CertTreeC :=
  (.s1
    (.l1 13 9 6)
    (.l1 13 9 6)
    (.l1 13 9 6)
    (.s2 (.l1 13 9 6) (.l1 13 9 6) (.l1 13 9 6) (.l1 13 9 6)))

private def subC_78 : CertTreeC :=
  (.s1 (.l1 5 9 3) (.l1 7 9 3) (.l1 5 9 3) (.l1 7 9 3))

private def subC_79 : CertTreeC :=
  (.s1 (.l1 8 9 3) (.l1 7 9 3) (.l1 7 9 3) (.l1 15 9 3))

private def subC_80 : CertTreeC :=
  (.s1 (.l1 15 9 3) (.l1 15 9 3) (.l1 15 9 3) (.l1 3 4 1))

private def subC_81 : CertTreeC :=
  (.s1
    (.l2 6 9 1 9 8)
    (.l2 6 9 1 9 8)
    (.s2 (.l1 13 9 3) (.l1 14 9 6) (.l1 15 9 3) (.l1 13 9 6))
    (.l2 15 9 3 9 8))

private def subC_82 : CertTreeC :=
  (.s1 (.l1 7 9 3) (.l1 1 4 1) (.l1 9 1 4) (.l1 1 4 1))

private def subC_83 : CertTreeC :=
  (.s1 (.l1 7 9 3) (.l1 15 9 3) (.l1 15 9 3) (.l2 15 9 3 9 6))

private def subC_84 : CertTreeC :=
  (.s2 (.l1 15 9 6) (.l1 13 0 6) (.l1 15 9 6) (.l1 15 2 6))

private def subC_85 : CertTreeC :=
  (.s2
    (.l1 15 9 8)
    (.l1 7 2 8)
    (.s1 (.l1 15 9 6) (.l1 13 9 8) (.l1 15 9 6) (.l2 14 9 8 9 6))
    (.l1 7 2 8))

private def subC_86 : CertTreeC :=
  (.s2
    (.s1
      (.l1 13 9 6)
      (.s2 (.l1 13 9 6) (.l1 13 0 6) (.l1 13 9 6) (.l1 13 9 6))
      (.l1 13 9 6)
      (.l1 12 0 6))
    (.l2 6 2 1 2 6)
    (.l2 15 9 6 2 6)
    (.l1 15 2 6))

private def subC_87 : CertTreeC :=
  (.l2 8 9 8 2 8)

private def subC_88 : CertTreeC :=
  (.s1 (.l2 12 0 4 0 6) (.l1 7 2 8) (.l1 9 0 6) (.l2 5 2 8 2 7))

private def subC_89 : CertTreeC :=
  (.s1
    (.l1 14 9 6)
    (.s2 (.l1 13 9 6) (.l1 15 2 6) (.l1 15 9 8) (.l1 5 2 3))
    (.l2 13 9 4 2 6)
    (.l2 13 9 4 2 6))

private def subC_90 : CertTreeC :=
  (.s1 (.l1 13 2 6) (.l1 8 2 6) (.l1 15 2 6) (.l1 15 2 6))

private def subC_91 : CertTreeC :=
  (.s2
    (.s1 (.l2 5 9 3 7 8) (.l2 5 9 3 7 3) (.l2 5 9 3 7 3) (.l2 13 2 4 1 8))
    (.s1 (.l1 7 9 8) (.l1 15 9 8) (.l1 15 9 8) (.l1 5 9 3))
    (.s1 (.l1 13 2 4) (.l1 13 2 8) (.l1 12 2 4) (.l1 12 2 4))
    (.l1 15 2 8))

private def subC_92 : CertTreeC :=
  (.s2
    (.s1
      (.s2 (.l2 12 2 4 1 8) (.l1 15 9 8) (.l1 12 2 8) (.l1 13 2 8))
      (.l2 15 2 3 9 8)
      (.l2 15 2 3 9 8)
      (.l2 15 2 3 9 8))
    (.s1 (.l1 15 9 8) (.l1 5 9 3) (.l1 7 9 3) (.l1 5 9 3))
    (.l2 14 2 0 1 8)
    (.l1 15 9 8))

private def subC_93 : CertTreeC :=
  (.s2
    (.s1 (.l2 7 9 3 7 8) (.l2 12 2 4 1 8) (.l1 1 4 3) (.l1 3 4 3))
    (.l1 7 9 3)
    (.l1 13 2 4)
    (.l1 13 2 4))

private def subC_94 : CertTreeC :=
  (.s2
    (.s1 (.l1 15 2 3) (.l1 15 2 3) (.l1 15 2 3) (.l1 15 2 3))
    (.s1 (.l1 7 9 3) (.l1 7 9 3) (.l1 7 9 3) (.l1 7 9 3))
    (.l2 15 2 3 2 8)
    (.l1 15 2 3))

private def subC_95 : CertTreeC :=
  (.s2 (.l2 5 9 8 9 3) (.l1 8 2 6) (.l2 8 2 8 9 4) (.l2 6 9 8 9 0))

private def subC_96 : CertTreeC :=
  (.s2
    (.l1 8 2 8)
    (.s1 (.l1 13 9 6) (.l2 7 9 8 2 3) (.l1 15 2 6) (.l2 5 9 8 2 3))
    (.l1 7 9 3)
    (.l2 5 9 0 9 3))

private def subC_97 : CertTreeC :=
  (.l2 15 9 8 2 6)

private def subC_98 : CertTreeC :=
  (.l2 15 2 6 2 5)

private def subC_99 : CertTreeC :=
  (.s1 (.l2 13 9 4 9 4) (.l2 5 5 3 1 3) (.l2 5 5 3 2 3) (.l2 5 5 3 1 3))

private def subC_100 : CertTreeC :=
  (.s1 (.l2 13 9 4 9 4) (.l2 5 9 3 9 3) (.l2 13 9 4 9 4) (.l2 5 2 3 2 3))

private def subC_101 : CertTreeC :=
  (.s2
    (.s1 (.l2 5 9 3 2 3) (.l1 5 2 3) (.l2 5 5 3 2 3) (.l1 5 2 3))
    (.l2 7 2 8 2 3)
    (.l1 7 2 3)
    (.l2 8 2 0 2 0))

private def subC_102 : CertTreeC :=
  (.s2
    (.l1 15 9 3)
    (.l1 7 9 8)
    (.l1 15 9 3)
    (.s1 (.l1 5 9 8) (.l1 7 9 8) (.l2 6 5 8 9 8) (.l1 7 5 8)))

private def subC_103 : CertTreeC :=
  (.s2 (.l1 5 5 1) (.l1 7 5 8) (.l1 7 5 3) (.l1 7 5 8))

private def subC_104 : CertTreeC :=
  (.s1 (.l1 15 9 3) (.l2 4 5 1 4 1) (.l2 13 7 3 9 3) (.l1 1 5 1))

private def subC_105 : CertTreeC :=
  (.l2 8 9 3 9 8)

private def subC_106 : CertTreeC :=
  (.s1 (.l1 8 5 3) (.l1 5 5 3) (.l1 7 5 3) (.l1 7 5 3))

private def subC_107 : CertTreeC :=
  (.s1
    (.s2 (.l1 7 5 3) (.l1 5 5 8) (.l1 13 2 3) (.l1 7 9 8))
    (.l1 6 5 8)
    (.l2 5 5 3 4 8)
    (.l2 5 5 3 4 8))

private def subC_108 : CertTreeC :=
  (.s2
    (.l2 14 5 3 0 3)
    (.s1
      (.s2 (.l1 5 5 1) (.l1 5 5 8) (.l1 5 5 8) (.l1 5 5 8))
      (.l1 5 5 8)
      (.l1 4 5 1)
      (.l1 5 5 8))
    (.l1 7 5 3)
    (.l2 7 5 3 5 8))

private def subC_109 : CertTreeC :=
  (.l1 15 9 8)

private def subC_110 : CertTreeC :=
  (.s1 (.l2 13 5 4 0 8) (.l2 13 5 8 0 8) (.l1 5 2 8) (.l1 7 2 8))

private def subC_111 : CertTreeC :=
  (.s1
    (.l1 15 9 8)
    (.l1 5 9 8)
    (.s2 (.l1 13 9 8) (.l1 15 9 8) (.l1 13 2 8) (.l1 8 9 8))
    (.l2 5 5 8 4 8))

private def subC_112 : CertTreeC :=
  (.s1
    (.l1 7 2 8)
    (.s2 (.l1 15 9 8) (.l1 15 2 8) (.l1 15 9 8) (.l1 15 2 8))
    (.l1 7 2 8)
    (.l1 15 2 8))

private def subC_113 : CertTreeC :=
  (.l1 7 5 8)

private def subC_114 : CertTreeC :=
  (.s1 (.l1 13 5 8) (.l1 13 5 7) (.l1 7 2 8) (.l1 13 5 8))

private def subC_115 : CertTreeC :=
  (.l2 5 9 8 4 8)

private def subC_116 : CertTreeC :=
  (.s1
    (.l2 15 9 8 2 8)
    (.s2
      (.l1 13 5 8)
      (.l1 13 2 8)
      (.l1 7 9 8)
      (.s1 (.l2 13 2 7 5 8) (.l1 11 2 7) (.l1 13 2 8) (.l1 13 2 7)))
    (.l1 15 2 8)
    (.l1 14 2 8))

private def subC_117 : CertTreeC :=
  (.s1
    (.l2 14 9 8 0 8)
    (.l2 14 9 8 0 8)
    (.l2 7 9 8 2 8)
    (.s2 (.l1 6 5 8) (.l1 5 2 8) (.l1 5 5 8) (.l1 7 2 8)))

private def subC_118 : CertTreeC :=
  (.s1 (.l1 7 2 8) (.l1 7 2 8) (.l1 11 0 4) (.l1 7 2 8))

private def subC_119 : CertTreeC :=
  (.s1 (.l1 7 2 8) (.l1 15 2 8) (.l2 7 5 8 2 8) (.l1 7 2 8))

private def subC_120 : CertTreeC :=
  (.s1 (.l1 9 0 4) (.l1 15 2 8) (.l1 9 0 4) (.l1 1 4 0))

private def subC_121 : CertTreeC :=
  (.s1
    (.l1 5 5 8)
    (.l1 5 5 8)
    (.s2 (.l1 5 5 8) (.l1 5 5 8) (.l1 5 5 8) (.l1 5 5 7))
    (.l1 5 5 8))

private def subC_122 : CertTreeC :=
  (.s1 (.l1 7 2 8) (.l1 15 2 8) (.l1 7 2 8) (.l1 7 2 7))

private def subC_123 : CertTreeC :=
  (.s1 (.l1 15 2 8) (.l1 8 2 8) (.l1 7 2 8) (.l1 15 2 8))

private def subC_124 : CertTreeC :=
  (.s1 (.l1 15 2 8) (.l1 13 2 8) (.l1 15 2 8) (.l1 13 2 8))

private def subC_125 : CertTreeC :=
  (.s2
    (.s1 (.l2 15 2 3 9 8) (.l1 5 5 8) (.l2 13 2 3 9 8) (.l1 7 5 3))
    (.l1 8 9 3)
    (.l2 13 2 8 1 8)
    (.l1 15 2 8))

private def subC_126 : CertTreeC :=
  (.s2 (.l1 8 5 3) (.l2 13 2 8 9 8) (.l2 14 1 8 9 8) (.l2 8 4 8 9 3))

private def subC_127 : CertTreeC :=
  (.s2
    (.l2 15 2 3 9 3)
    (.s1 (.l1 13 2 3) (.l2 13 2 3 2 8) (.l1 13 2 3) (.l2 13 2 3 2 6))
    (.l2 8 1 3 1 3)
    (.l1 15 2 3))

private def subC_128 : CertTreeC :=
  (.l2 7 6 3 5 3)

private def subC_129 : CertTreeC :=
  (.l2 7 5 3 9 8)

private def subC_130 : CertTreeC :=
  (.s1 (.l2 13 2 8 2 8) (.l2 5 4 8 4 8) (.l2 13 2 3 2 3) (.l2 5 4 8 4 8))

private def subC_131 : CertTreeC :=
  (.s1 (.l2 13 2 0 2 6) (.l2 5 4 8 4 8) (.l2 13 2 0 2 6) (.l2 13 2 3 2 6))

private def subC_132 : CertTreeC :=
  (.s2
    (.s1 (.l1 13 2 8) (.l1 7 9 8) (.l1 13 2 8) (.l1 15 2 8))
    (.s1
      (.l2 7 9 8 2 3)
      (.s2 (.l1 7 9 8) (.l2 4 9 0 4 3) (.l1 5 9 3) (.l1 4 9 3))
      (.l2 7 9 8 2 3)
      (.l2 7 9 8 2 3))
    (.l1 7 9 8)
    (.l2 6 9 0 1 3))

private def subC_133 : CertTreeC :=
  (.s2
    (.s1 (.l1 7 9 8) (.l1 15 9 8) (.l1 13 2 8) (.l1 7 9 8))
    (.s1 (.l2 13 2 7 2 8) (.l2 13 9 7 2 8) (.l2 5 9 0 4 3) (.l2 13 2 7 2 8))
    (.l1 7 9 3)
    (.s1 (.l1 5 9 3) (.l1 5 4 3) (.l1 4 4 3) (.l1 4 4 3)))

private def subC_134 : CertTreeC :=
  (.s2
    (.s1 (.l1 15 2 8) (.l1 15 2 8) (.l1 15 2 8) (.l1 15 2 8))
    (.s1 (.l1 7 2 3) (.l1 7 2 3) (.l1 7 2 3) (.l1 7 2 3))
    (.l1 7 2 3)
    (.l2 7 9 3 2 3))

private def subC_135 : CertTreeC :=
  (.s2
    (.l1 15 2 8)
    (.s1 (.l2 4 9 0 4 3) (.l2 15 9 7 2 8) (.l1 11 2 4) (.l1 9 2 4))
    (.l1 5 4 3)
    (.l1 5 4 3))

private theorem chkC_0 :
    checkTreeC 0 1 2 0 0 1 0 0 subC_0 = true := by
  decide +kernel

private theorem chkC_1 :
    checkTreeC 0 1 2 0 1 1 0 0 subC_1 = true := by
  decide +kernel

private theorem chkC_2 :
    checkTreeC 0 1 2 1 0 1 0 0 subC_2 = true := by
  decide +kernel

private theorem chkC_3 :
    checkTreeC 0 1 2 1 1 1 0 0 subC_3 = true := by
  decide +kernel

private theorem chkC_4 :
    checkTreeC 0 1 2 0 0 2 0 2 subC_4 = true := by
  decide +kernel

private theorem chkC_5 :
    checkTreeC 0 1 2 0 0 2 0 3 subC_5 = true := by
  decide +kernel

private theorem chkC_6 :
    checkTreeC 0 1 2 0 0 2 1 2 subC_6 = true := by
  decide +kernel

private theorem chkC_7 :
    checkTreeC 0 1 2 0 0 2 1 3 subC_7 = true := by
  decide +kernel

private theorem chkC_8 :
    checkTreeC 0 1 2 0 1 1 0 1 subC_8 = true := by
  decide +kernel

private theorem chkC_9 :
    checkTreeC 0 1 2 1 0 1 0 1 subC_9 = true := by
  decide +kernel

private theorem chkC_10 :
    checkTreeC 0 1 2 1 1 1 0 1 subC_10 = true := by
  decide +kernel

private theorem chkC_11 :
    checkTreeC 0 1 2 0 0 2 2 0 subC_11 = true := by
  decide +kernel

private theorem chkC_12 :
    checkTreeC 0 1 2 0 0 2 2 1 subC_12 = true := by
  decide +kernel

private theorem chkC_13 :
    checkTreeC 0 1 2 0 0 2 3 0 subC_13 = true := by
  decide +kernel

private theorem chkC_14 :
    checkTreeC 0 1 2 0 0 2 3 1 subC_14 = true := by
  decide +kernel

private theorem chkC_15 :
    checkTreeC 0 1 2 0 1 2 2 0 subC_15 = true := by
  decide +kernel

private theorem chkC_16 :
    checkTreeC 0 1 2 0 1 2 2 1 subC_16 = true := by
  decide +kernel

private theorem chkC_17 :
    checkTreeC 0 1 2 0 1 2 3 0 subC_17 = true := by
  decide +kernel

private theorem chkC_18 :
    checkTreeC 0 1 2 0 1 2 3 1 subC_18 = true := by
  decide +kernel

private theorem chkC_19 :
    checkTreeC 0 1 2 1 0 2 2 0 subC_19 = true := by
  decide +kernel

private theorem chkC_20 :
    checkTreeC 0 1 2 1 0 2 2 1 subC_20 = true := by
  decide +kernel

private theorem chkC_21 :
    checkTreeC 0 1 2 1 0 2 3 0 subC_21 = true := by
  decide +kernel

private theorem chkC_22 :
    checkTreeC 0 1 2 1 0 2 3 1 subC_22 = true := by
  decide +kernel

private theorem chkC_23 :
    checkTreeC 0 1 2 1 1 2 2 0 subC_23 = true := by
  decide +kernel

private theorem chkC_24 :
    checkTreeC 0 1 2 1 1 2 2 1 subC_24 = true := by
  decide +kernel

private theorem chkC_25 :
    checkTreeC 0 1 2 1 1 2 3 0 subC_25 = true := by
  decide +kernel

private theorem chkC_26 :
    checkTreeC 0 1 2 1 1 2 3 1 subC_26 = true := by
  decide +kernel

private theorem chkC_27 :
    checkTreeC 0 1 2 0 0 1 1 1 subC_27 = true := by
  decide +kernel

private theorem chkC_28 :
    checkTreeC 0 1 2 0 1 2 2 2 subC_28 = true := by
  decide +kernel

private theorem chkC_29 :
    checkTreeC 0 1 2 0 1 2 2 3 subC_29 = true := by
  decide +kernel

private theorem chkC_30 :
    checkTreeC 0 1 2 0 1 2 3 2 subC_30 = true := by
  decide +kernel

private theorem chkC_31 :
    checkTreeC 0 1 2 0 1 2 3 3 subC_31 = true := by
  decide +kernel

private theorem chkC_32 :
    checkTreeC 0 1 2 1 0 1 1 1 subC_32 = true := by
  decide +kernel

private theorem chkC_33 :
    checkTreeC 0 1 2 1 1 1 1 1 subC_33 = true := by
  decide +kernel

private theorem chkC_34 :
    checkTreeC 0 1 2 0 2 1 0 0 subC_34 = true := by
  decide +kernel

private theorem chkC_35 :
    checkTreeC 0 1 2 0 3 2 0 0 subC_35 = true := by
  decide +kernel

private theorem chkC_36 :
    checkTreeC 0 1 2 0 3 2 0 1 subC_36 = true := by
  decide +kernel

private theorem chkC_37 :
    checkTreeC 0 1 2 0 3 2 1 0 subC_37 = true := by
  decide +kernel

private theorem chkC_38 :
    checkTreeC 0 1 2 0 3 2 1 1 subC_38 = true := by
  decide +kernel

private theorem chkC_39 :
    checkTreeC 0 1 2 1 2 1 0 0 subC_39 = true := by
  decide +kernel

private theorem chkC_40 :
    checkTreeC 0 1 2 1 3 1 0 0 subC_40 = true := by
  decide +kernel

private theorem chkC_41 :
    checkTreeC 0 1 2 0 2 1 0 1 subC_41 = true := by
  decide +kernel

private theorem chkC_42 :
    checkTreeC 0 1 2 0 3 1 0 1 subC_42 = true := by
  decide +kernel

private theorem chkC_43 :
    checkTreeC 0 1 2 1 2 1 0 1 subC_43 = true := by
  decide +kernel

private theorem chkC_44 :
    checkTreeC 0 1 2 1 3 1 0 1 subC_44 = true := by
  decide +kernel

private theorem chkC_45 :
    checkTreeC 0 1 2 0 2 2 2 0 subC_45 = true := by
  decide +kernel

private theorem chkC_46 :
    checkTreeC 0 1 2 0 2 2 2 1 subC_46 = true := by
  decide +kernel

private theorem chkC_47 :
    checkTreeC 0 1 2 0 2 2 3 0 subC_47 = true := by
  decide +kernel

private theorem chkC_48 :
    checkTreeC 0 1 2 0 2 2 3 1 subC_48 = true := by
  decide +kernel

private theorem chkC_49 :
    checkTreeC 0 1 2 0 3 1 1 0 subC_49 = true := by
  decide +kernel

private theorem chkC_50 :
    checkTreeC 0 1 2 1 2 1 1 0 subC_50 = true := by
  decide +kernel

private theorem chkC_51 :
    checkTreeC 0 1 2 1 3 1 1 0 subC_51 = true := by
  decide +kernel

private theorem chkC_52 :
    checkTreeC 0 1 2 0 2 2 2 2 subC_52 = true := by
  decide +kernel

private theorem chkC_53 :
    checkTreeC 0 1 2 0 2 2 2 3 subC_53 = true := by
  decide +kernel

private theorem chkC_54 :
    checkTreeC 0 1 2 0 2 2 3 2 subC_54 = true := by
  decide +kernel

private theorem chkC_55 :
    checkTreeC 0 1 2 0 2 2 3 3 subC_55 = true := by
  decide +kernel

private theorem chkC_56 :
    checkTreeC 0 1 2 0 3 2 2 2 subC_56 = true := by
  decide +kernel

private theorem chkC_57 :
    checkTreeC 0 1 2 0 3 2 2 3 subC_57 = true := by
  decide +kernel

private theorem chkC_58 :
    checkTreeC 0 1 2 0 3 2 3 2 subC_58 = true := by
  decide +kernel

private theorem chkC_59 :
    checkTreeC 0 1 2 0 3 2 3 3 subC_59 = true := by
  decide +kernel

private theorem chkC_60 :
    checkTreeC 0 1 2 1 2 2 2 2 subC_60 = true := by
  decide +kernel

private theorem chkC_61 :
    checkTreeC 0 1 2 1 2 2 2 3 subC_61 = true := by
  decide +kernel

private theorem chkC_62 :
    checkTreeC 0 1 2 1 2 2 3 2 subC_62 = true := by
  decide +kernel

private theorem chkC_63 :
    checkTreeC 0 1 2 1 2 2 3 3 subC_63 = true := by
  decide +kernel

private theorem chkC_64 :
    checkTreeC 0 1 2 1 3 2 2 2 subC_64 = true := by
  decide +kernel

private theorem chkC_65 :
    checkTreeC 0 1 2 1 3 2 2 3 subC_65 = true := by
  decide +kernel

private theorem chkC_66 :
    checkTreeC 0 1 2 1 3 2 3 2 subC_66 = true := by
  decide +kernel

private theorem chkC_67 :
    checkTreeC 0 1 2 1 3 2 3 3 subC_67 = true := by
  decide +kernel

private theorem chkC_68 :
    checkTreeC 0 1 2 2 0 2 0 0 subC_68 = true := by
  decide +kernel

private theorem chkC_69 :
    checkTreeC 0 1 2 2 0 2 0 1 subC_69 = true := by
  decide +kernel

private theorem chkC_70 :
    checkTreeC 0 1 2 2 0 2 1 0 subC_70 = true := by
  decide +kernel

private theorem chkC_71 :
    checkTreeC 0 1 2 2 0 2 1 1 subC_71 = true := by
  decide +kernel

private theorem chkC_72 :
    checkTreeC 0 1 2 2 1 2 0 0 subC_72 = true := by
  decide +kernel

private theorem chkC_73 :
    checkTreeC 0 1 2 2 1 2 0 1 subC_73 = true := by
  decide +kernel

private theorem chkC_74 :
    checkTreeC 0 1 2 2 1 2 1 0 subC_74 = true := by
  decide +kernel

private theorem chkC_75 :
    checkTreeC 0 1 2 2 1 2 1 1 subC_75 = true := by
  decide +kernel

private theorem chkC_76 :
    checkTreeC 0 1 2 3 0 2 0 0 subC_76 = true := by
  decide +kernel

private theorem chkC_77 :
    checkTreeC 0 1 2 3 0 2 0 1 subC_77 = true := by
  decide +kernel

private theorem chkC_78 :
    checkTreeC 0 1 2 3 0 2 1 0 subC_78 = true := by
  decide +kernel

private theorem chkC_79 :
    checkTreeC 0 1 2 3 0 2 1 1 subC_79 = true := by
  decide +kernel

private theorem chkC_80 :
    checkTreeC 0 1 2 3 1 2 0 0 subC_80 = true := by
  decide +kernel

private theorem chkC_81 :
    checkTreeC 0 1 2 3 1 2 0 1 subC_81 = true := by
  decide +kernel

private theorem chkC_82 :
    checkTreeC 0 1 2 3 1 2 1 0 subC_82 = true := by
  decide +kernel

private theorem chkC_83 :
    checkTreeC 0 1 2 3 1 2 1 1 subC_83 = true := by
  decide +kernel

private theorem chkC_84 :
    checkTreeC 0 1 2 2 0 1 0 1 subC_84 = true := by
  decide +kernel

private theorem chkC_85 :
    checkTreeC 0 1 2 2 1 1 0 1 subC_85 = true := by
  decide +kernel

private theorem chkC_86 :
    checkTreeC 0 1 2 3 0 1 0 1 subC_86 = true := by
  decide +kernel

private theorem chkC_87 :
    checkTreeC 0 1 2 3 1 2 0 2 subC_87 = true := by
  decide +kernel

private theorem chkC_88 :
    checkTreeC 0 1 2 3 1 2 0 3 subC_88 = true := by
  decide +kernel

private theorem chkC_89 :
    checkTreeC 0 1 2 3 1 2 1 2 subC_89 = true := by
  decide +kernel

private theorem chkC_90 :
    checkTreeC 0 1 2 3 1 2 1 3 subC_90 = true := by
  decide +kernel

private theorem chkC_91 :
    checkTreeC 0 1 2 2 0 1 1 0 subC_91 = true := by
  decide +kernel

private theorem chkC_92 :
    checkTreeC 0 1 2 2 1 1 1 0 subC_92 = true := by
  decide +kernel

private theorem chkC_93 :
    checkTreeC 0 1 2 3 0 1 1 0 subC_93 = true := by
  decide +kernel

private theorem chkC_94 :
    checkTreeC 0 1 2 3 1 1 1 0 subC_94 = true := by
  decide +kernel

private theorem chkC_95 :
    checkTreeC 0 1 2 2 0 1 1 1 subC_95 = true := by
  decide +kernel

private theorem chkC_96 :
    checkTreeC 0 1 2 2 1 1 1 1 subC_96 = true := by
  decide +kernel

private theorem chkC_97 :
    checkTreeC 0 1 2 3 0 2 2 2 subC_97 = true := by
  decide +kernel

private theorem chkC_98 :
    checkTreeC 0 1 2 3 0 2 2 3 subC_98 = true := by
  decide +kernel

private theorem chkC_99 :
    checkTreeC 0 1 2 3 0 2 3 2 subC_99 = true := by
  decide +kernel

private theorem chkC_100 :
    checkTreeC 0 1 2 3 0 2 3 3 subC_100 = true := by
  decide +kernel

private theorem chkC_101 :
    checkTreeC 0 1 2 3 1 1 1 1 subC_101 = true := by
  decide +kernel

private theorem chkC_102 :
    checkTreeC 0 1 2 2 2 1 0 0 subC_102 = true := by
  decide +kernel

private theorem chkC_103 :
    checkTreeC 0 1 2 2 3 1 0 0 subC_103 = true := by
  decide +kernel

private theorem chkC_104 :
    checkTreeC 0 1 2 3 2 2 0 0 subC_104 = true := by
  decide +kernel

private theorem chkC_105 :
    checkTreeC 0 1 2 3 2 2 0 1 subC_105 = true := by
  decide +kernel

private theorem chkC_106 :
    checkTreeC 0 1 2 3 2 2 1 0 subC_106 = true := by
  decide +kernel

private theorem chkC_107 :
    checkTreeC 0 1 2 3 2 2 1 1 subC_107 = true := by
  decide +kernel

private theorem chkC_108 :
    checkTreeC 0 1 2 3 3 1 0 0 subC_108 = true := by
  decide +kernel

private theorem chkC_109 :
    checkTreeC 0 1 2 2 2 2 0 2 subC_109 = true := by
  decide +kernel

private theorem chkC_110 :
    checkTreeC 0 1 2 2 2 2 0 3 subC_110 = true := by
  decide +kernel

private theorem chkC_111 :
    checkTreeC 0 1 2 2 2 2 1 2 subC_111 = true := by
  decide +kernel

private theorem chkC_112 :
    checkTreeC 0 1 2 2 2 2 1 3 subC_112 = true := by
  decide +kernel

private theorem chkC_113 :
    checkTreeC 0 1 2 2 3 2 0 2 subC_113 = true := by
  decide +kernel

private theorem chkC_114 :
    checkTreeC 0 1 2 2 3 2 0 3 subC_114 = true := by
  decide +kernel

private theorem chkC_115 :
    checkTreeC 0 1 2 2 3 2 1 2 subC_115 = true := by
  decide +kernel

private theorem chkC_116 :
    checkTreeC 0 1 2 2 3 2 1 3 subC_116 = true := by
  decide +kernel

private theorem chkC_117 :
    checkTreeC 0 1 2 3 2 2 0 2 subC_117 = true := by
  decide +kernel

private theorem chkC_118 :
    checkTreeC 0 1 2 3 2 2 0 3 subC_118 = true := by
  decide +kernel

private theorem chkC_119 :
    checkTreeC 0 1 2 3 2 2 1 2 subC_119 = true := by
  decide +kernel

private theorem chkC_120 :
    checkTreeC 0 1 2 3 2 2 1 3 subC_120 = true := by
  decide +kernel

private theorem chkC_121 :
    checkTreeC 0 1 2 3 3 2 0 2 subC_121 = true := by
  decide +kernel

private theorem chkC_122 :
    checkTreeC 0 1 2 3 3 2 0 3 subC_122 = true := by
  decide +kernel

private theorem chkC_123 :
    checkTreeC 0 1 2 3 3 2 1 2 subC_123 = true := by
  decide +kernel

private theorem chkC_124 :
    checkTreeC 0 1 2 3 3 2 1 3 subC_124 = true := by
  decide +kernel

private theorem chkC_125 :
    checkTreeC 0 1 2 2 2 1 1 0 subC_125 = true := by
  decide +kernel

private theorem chkC_126 :
    checkTreeC 0 1 2 2 3 1 1 0 subC_126 = true := by
  decide +kernel

private theorem chkC_127 :
    checkTreeC 0 1 2 3 2 1 1 0 subC_127 = true := by
  decide +kernel

private theorem chkC_128 :
    checkTreeC 0 1 2 3 3 2 2 0 subC_128 = true := by
  decide +kernel

private theorem chkC_129 :
    checkTreeC 0 1 2 3 3 2 2 1 subC_129 = true := by
  decide +kernel

private theorem chkC_130 :
    checkTreeC 0 1 2 3 3 2 3 0 subC_130 = true := by
  decide +kernel

private theorem chkC_131 :
    checkTreeC 0 1 2 3 3 2 3 1 subC_131 = true := by
  decide +kernel

private theorem chkC_132 :
    checkTreeC 0 1 2 2 2 1 1 1 subC_132 = true := by
  decide +kernel

private theorem chkC_133 :
    checkTreeC 0 1 2 2 3 1 1 1 subC_133 = true := by
  decide +kernel

private theorem chkC_134 :
    checkTreeC 0 1 2 3 2 1 1 1 subC_134 = true := by
  decide +kernel

private theorem chkC_135 :
    checkTreeC 0 1 2 3 3 1 1 1 subC_135 = true := by
  decide +kernel

/-- Complex-case certificate tree for chart pair `(0, 1)`. -/
def certTreeC_0_1 : CertTreeC :=
  (.s1
    (.s2
      (.s1 subC_0 subC_1 subC_2 subC_3)
      (.s1 (.s2 subC_4 subC_5 subC_6 subC_7) subC_8 subC_9 subC_10)
      (.s1
        (.s2 subC_11 subC_12 subC_13 subC_14)
        (.s2 subC_15 subC_16 subC_17 subC_18)
        (.s2 subC_19 subC_20 subC_21 subC_22)
        (.s2 subC_23 subC_24 subC_25 subC_26))
      (.s1 subC_27 (.s2 subC_28 subC_29 subC_30 subC_31) subC_32 subC_33))
    (.s2
      (.s1 subC_34 (.s2 subC_35 subC_36 subC_37 subC_38) subC_39 subC_40)
      (.s1 subC_41 subC_42 subC_43 subC_44)
      (.s1 (.s2 subC_45 subC_46 subC_47 subC_48) subC_49 subC_50 subC_51)
      (.s1
        (.s2 subC_52 subC_53 subC_54 subC_55)
        (.s2 subC_56 subC_57 subC_58 subC_59)
        (.s2 subC_60 subC_61 subC_62 subC_63)
        (.s2 subC_64 subC_65 subC_66 subC_67)))
    (.s2
      (.s1
        (.s2 subC_68 subC_69 subC_70 subC_71)
        (.s2 subC_72 subC_73 subC_74 subC_75)
        (.s2 subC_76 subC_77 subC_78 subC_79)
        (.s2 subC_80 subC_81 subC_82 subC_83))
      (.s1 subC_84 subC_85 subC_86 (.s2 subC_87 subC_88 subC_89 subC_90))
      (.s1 subC_91 subC_92 subC_93 subC_94)
      (.s1 subC_95 subC_96 (.s2 subC_97 subC_98 subC_99 subC_100) subC_101))
    (.s2
      (.s1 subC_102 subC_103 (.s2 subC_104 subC_105 subC_106 subC_107) subC_108)
      (.s1
        (.s2 subC_109 subC_110 subC_111 subC_112)
        (.s2 subC_113 subC_114 subC_115 subC_116)
        (.s2 subC_117 subC_118 subC_119 subC_120)
        (.s2 subC_121 subC_122 subC_123 subC_124))
      (.s1 subC_125 subC_126 subC_127 (.s2 subC_128 subC_129 subC_130 subC_131))
      (.s1 subC_132 subC_133 subC_134 subC_135)))

/-- Kernel verification of `certTreeC_0_1`. -/
theorem certC_0_1_valid :
    checkTreeC 0 1 0 0 0 0 0 0 certTreeC_0_1 = true :=
  (checkTreeC_s1
    (checkTreeC_s2
      (checkTreeC_s1 chkC_0 chkC_1 chkC_2 chkC_3)
      (checkTreeC_s1 (checkTreeC_s2 chkC_4 chkC_5 chkC_6 chkC_7) chkC_8 chkC_9 chkC_10)
      (checkTreeC_s1
        (checkTreeC_s2 chkC_11 chkC_12 chkC_13 chkC_14)
        (checkTreeC_s2 chkC_15 chkC_16 chkC_17 chkC_18)
        (checkTreeC_s2 chkC_19 chkC_20 chkC_21 chkC_22)
        (checkTreeC_s2 chkC_23 chkC_24 chkC_25 chkC_26))
      (checkTreeC_s1 chkC_27 (checkTreeC_s2 chkC_28 chkC_29 chkC_30 chkC_31) chkC_32 chkC_33))
    (checkTreeC_s2
      (checkTreeC_s1 chkC_34 (checkTreeC_s2 chkC_35 chkC_36 chkC_37 chkC_38) chkC_39 chkC_40)
      (checkTreeC_s1 chkC_41 chkC_42 chkC_43 chkC_44)
      (checkTreeC_s1 (checkTreeC_s2 chkC_45 chkC_46 chkC_47 chkC_48) chkC_49 chkC_50 chkC_51)
      (checkTreeC_s1
        (checkTreeC_s2 chkC_52 chkC_53 chkC_54 chkC_55)
        (checkTreeC_s2 chkC_56 chkC_57 chkC_58 chkC_59)
        (checkTreeC_s2 chkC_60 chkC_61 chkC_62 chkC_63)
        (checkTreeC_s2 chkC_64 chkC_65 chkC_66 chkC_67)))
    (checkTreeC_s2
      (checkTreeC_s1
        (checkTreeC_s2 chkC_68 chkC_69 chkC_70 chkC_71)
        (checkTreeC_s2 chkC_72 chkC_73 chkC_74 chkC_75)
        (checkTreeC_s2 chkC_76 chkC_77 chkC_78 chkC_79)
        (checkTreeC_s2 chkC_80 chkC_81 chkC_82 chkC_83))
      (checkTreeC_s1 chkC_84 chkC_85 chkC_86 (checkTreeC_s2 chkC_87 chkC_88 chkC_89 chkC_90))
      (checkTreeC_s1 chkC_91 chkC_92 chkC_93 chkC_94)
      (checkTreeC_s1 chkC_95 chkC_96 (checkTreeC_s2 chkC_97 chkC_98 chkC_99 chkC_100) chkC_101))
    (checkTreeC_s2
      (checkTreeC_s1
        chkC_102
        chkC_103
        (checkTreeC_s2 chkC_104 chkC_105 chkC_106 chkC_107)
        chkC_108)
      (checkTreeC_s1
        (checkTreeC_s2 chkC_109 chkC_110 chkC_111 chkC_112)
        (checkTreeC_s2 chkC_113 chkC_114 chkC_115 chkC_116)
        (checkTreeC_s2 chkC_117 chkC_118 chkC_119 chkC_120)
        (checkTreeC_s2 chkC_121 chkC_122 chkC_123 chkC_124))
      (checkTreeC_s1
        chkC_125
        chkC_126
        chkC_127
        (checkTreeC_s2 chkC_128 chkC_129 chkC_130 chkC_131))
      (checkTreeC_s1 chkC_132 chkC_133 chkC_134 chkC_135)))

end Papers.arxiv_2611_11577
