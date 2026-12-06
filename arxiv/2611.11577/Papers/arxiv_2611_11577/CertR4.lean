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
# Real-Case Separation Certificates (Batch 4)

Kernel-verified separation certificate trees for the real case `(R)`.

## Main declarations

- `Papers.arxiv_2611_11577.certTreeR_*`: certificate trees.
- `Papers.arxiv_2611_11577.certR_*_valid`: kernel checks returning `true`.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Section 4.3
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

private def subR_0 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 1 6) (.leaf 2 3))
    (.splitT (.leaf 7 4) (.leaf 2 5))
    (.splitT (.leaf 7 6) (.leaf 2 6))
    (.splitT (.leaf 7 6) (.splitUV (.leaf 2 6) (.leaf 2 5) (.leaf 2 6) (.leaf 2 5))))

private def subR_1 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 1 3)
      (.splitT (.leaf 1 3) (.splitUV (.leaf 1 0) (.leaf 4 0) (.leaf 4 3) (.leaf 4 0)))
      (.splitT (.leaf 2 3) (.leaf 4 3))
      (.splitT (.leaf 2 3) (.leaf 4 3)))
    (.splitUV (.leaf 4 0) (.leaf 4 0) (.leaf 4 0) (.leaf 4 0)))

private def subR_2 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 1 3) (.leaf 4 0))
      (.leaf 1 0)
      (.splitT
        (.leaf 2 3)
        (.splitUV
          (.splitT (.leaf 1 3) (.leaf 4 0))
          (.leaf 4 0)
          (.splitT (.leaf 2 3) (.leaf 4 0))
          (.splitT (.leaf 2 3) (.leaf 4 0))))
      (.leaf 2 0))
    (.splitUV (.leaf 4 0) (.leaf 4 0) (.leaf 4 0) (.leaf 4 0)))

private def subR_3 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 2 3) (.leaf 4 3))
      (.splitT (.leaf 2 3) (.leaf 4 3))
      (.splitT (.leaf 2 3) (.leaf 4 3))
      (.splitT (.leaf 2 3) (.leaf 4 3)))
    (.splitUV
      (.splitT
        (.splitUV (.leaf 4 0) (.leaf 4 0) (.splitT (.leaf 4 3) (.leaf 4 0)) (.leaf 4 0))
        (.leaf 4 0))
      (.splitT (.leaf 4 0) (.leaf 4 0))
      (.splitT (.leaf 4 6) (.leaf 4 0))
      (.splitT (.leaf 4 8) (.leaf 4 0))))

private def subR_4 : CertTreeR :=
  (.splitT
    (.leaf 2 3)
    (.splitUV
      (.leaf 4 3)
      (.splitT (.leaf 2 3) (.leaf 4 0))
      (.splitT (.leaf 2 3) (.leaf 4 3))
      (.splitT (.leaf 2 3) (.leaf 4 0))))

private def subR_5 : CertTreeR :=
  (.splitT (.leaf 2 3) (.leaf 2 0))

private def subR_6 : CertTreeR :=
  (.splitT
    (.leaf 2 3)
    (.splitUV
      (.splitT (.leaf 2 3) (.leaf 4 3))
      (.splitT
        (.leaf 2 3)
        (.splitUV (.leaf 4 3) (.leaf 4 0) (.leaf 4 3) (.splitT (.leaf 2 3) (.leaf 4 0))))
      (.splitT (.leaf 2 3) (.leaf 4 8))
      (.splitT
        (.leaf 2 3)
        (.splitUV (.leaf 4 3) (.splitT (.leaf 2 3) (.leaf 4 8)) (.leaf 4 8) (.leaf 2 8)))))

private def subR_7 : CertTreeR :=
  (.splitT
    (.leaf 2 3)
    (.splitUV
      (.splitT (.leaf 2 3) (.leaf 2 0))
      (.leaf 2 7)
      (.splitT (.leaf 2 3) (.leaf 2 7))
      (.leaf 2 7)))

private def subR_8 : CertTreeR :=
  (.splitUV
    (.leaf 4 0)
    (.splitT (.leaf 4 0) (.leaf 4 9))
    (.splitT (.splitUV (.leaf 4 0) (.leaf 4 0) (.leaf 4 8) (.leaf 4 0)) (.leaf 4 9))
    (.leaf 4 7))

private def subR_9 : CertTreeR :=
  (.splitT (.leaf 7 5) (.splitUV (.leaf 2 5) (.leaf 1 5) (.leaf 2 5) (.leaf 2 5)))

private def subR_10 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 9 5) (.leaf 9 5) (.leaf 9 5) (.leaf 9 5))
    (.splitUV
      (.splitT (.leaf 1 5) (.splitUV (.leaf 1 5) (.leaf 1 5) (.leaf 1 5) (.leaf 8 5)))
      (.splitT (.leaf 1 5) (.leaf 8 0))
      (.splitT (.leaf 7 5) (.leaf 2 5))
      (.leaf 8 5)))

private def subR_11 : CertTreeR :=
  (.splitT (.leaf 7 5) (.leaf 2 5))

private def subR_12 : CertTreeR :=
  (.splitUV
    (.leaf 7 5)
    (.splitT (.leaf 9 5) (.leaf 7 5))
    (.leaf 7 5)
    (.splitT (.leaf 7 5) (.leaf 8 5)))

private def subR_13 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 2 5) (.leaf 2 5))
    (.splitT (.leaf 8 5) (.splitUV (.leaf 8 5) (.leaf 8 0) (.leaf 2 5) (.leaf 8 0)))
    (.splitT (.leaf 2 5) (.leaf 2 5))
    (.splitT
      (.leaf 8 5)
      (.splitUV
        (.leaf 2 5)
        (.splitT
          (.leaf 8 5)
          (.splitUV (.leaf 8 0) (.leaf 8 0) (.splitT (.leaf 8 0) (.leaf 2 9)) (.leaf 8 9)))
        (.leaf 2 5)
        (.splitT (.leaf 8 4) (.leaf 2 9)))))

private def subR_14 : CertTreeR :=
  (.splitT
    (.leaf 2 0)
    (.splitUV (.leaf 6 0) (.leaf 6 0) (.leaf 4 0) (.splitT (.leaf 6 0) (.leaf 6 7))))

private def subR_15 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 8 0) (.leaf 8 0) (.leaf 2 0) (.splitT (.leaf 8 0) (.leaf 6 0)))
    (.splitUV (.leaf 6 0) (.leaf 6 9) (.leaf 6 7) (.leaf 6 7)))

private def subR_16 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 2 0)
      (.leaf 2 0)
      (.splitT (.leaf 2 3) (.leaf 2 7))
      (.splitT (.leaf 2 9) (.leaf 2 7)))
    (.splitUV (.leaf 4 7) (.splitT (.leaf 2 7) (.leaf 6 7)) (.leaf 4 7) (.leaf 2 7)))

private def subR_17 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 2 0)
      (.splitT (.leaf 2 0) (.leaf 2 9))
      (.splitT (.leaf 2 9) (.leaf 2 9))
      (.splitT (.leaf 2 9) (.leaf 2 9)))
    (.splitUV (.leaf 6 7) (.leaf 6 7) (.leaf 2 7) (.leaf 2 7)))

private def subR_18 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 7 6)
      (.leaf 7 6)
      (.splitT (.leaf 0 5) (.leaf 0 6))
      (.splitT (.leaf 7 5) (.leaf 0 6)))
    (.splitUV
      (.leaf 2 6)
      (.leaf 2 6)
      (.splitT (.leaf 0 6) (.leaf 9 6))
      (.splitT (.splitUV (.leaf 2 6) (.leaf 2 6) (.leaf 0 6) (.leaf 0 6)) (.leaf 2 6))))

private def subR_19 : CertTreeR :=
  (.splitT (.splitUV (.leaf 7 6) (.leaf 7 4) (.leaf 7 5) (.leaf 7 4)) (.leaf 2 6))

private def subR_20 : CertTreeR :=
  (.splitUV (.splitT (.leaf 0 5) (.leaf 0 5)) (.leaf 0 5) (.leaf 0 5) (.leaf 0 4))

private def subR_21 : CertTreeR :=
  (.splitUV
    (.leaf 0 6)
    (.splitT
      (.splitUV (.leaf 0 6) (.leaf 0 4) (.leaf 0 4) (.leaf 0 4))
      (.splitUV (.leaf 2 6) (.leaf 2 6) (.leaf 0 6) (.leaf 2 6)))
    (.splitT (.leaf 0 4) (.leaf 0 8))
    (.splitT
      (.leaf 0 4)
      (.splitUV (.leaf 0 8) (.splitT (.leaf 0 6) (.leaf 0 8)) (.leaf 0 8) (.leaf 0 8))))

private def subR_22 : CertTreeR :=
  (.leaf 0 4)

private def subR_23 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 0 4) (.leaf 0 6))
      (.splitT (.leaf 0 4) (.leaf 2 6))
      (.leaf 0 4)
      (.leaf 0 4))
    (.leaf 2 6))

private def subR_24 : CertTreeR :=
  (.splitT
    (.splitUV (.splitT (.leaf 0 4) (.leaf 2 4)) (.leaf 2 4) (.leaf 0 4) (.leaf 0 4))
    (.leaf 2 6))

private def subR_25 : CertTreeR :=
  (.splitT
    (.leaf 0 4)
    (.splitUV
      (.splitT (.leaf 0 4) (.leaf 0 8))
      (.splitT (.leaf 0 4) (.leaf 2 8))
      (.splitT (.leaf 0 4) (.leaf 0 8))
      (.splitT (.leaf 0 4) (.leaf 0 8))))

private def subR_26 : CertTreeR :=
  (.splitT
    (.leaf 0 4)
    (.splitUV
      (.splitT (.leaf 0 4) (.leaf 2 1))
      (.leaf 2 4)
      (.splitT (.leaf 0 4) (.leaf 2 1))
      (.splitT (.leaf 0 4) (.leaf 2 1))))

private def subR_27 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 9 6) (.leaf 4 8))
      (.splitT
        (.leaf 2 6)
        (.splitUV
          (.leaf 4 8)
          (.splitT (.leaf 2 3) (.leaf 4 8))
          (.leaf 4 8)
          (.splitT (.leaf 2 8) (.leaf 4 8))))
      (.splitT (.leaf 9 8) (.leaf 4 8))
      (.leaf 2 8))
    (.leaf 4 8))

private def subR_28 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 2 6) (.leaf 2 8))
      (.splitT (.leaf 2 6) (.leaf 2 7))
      (.leaf 2 8)
      (.leaf 2 8))
    (.splitUV
      (.splitT (.leaf 4 8) (.leaf 4 8))
      (.leaf 4 7)
      (.leaf 4 8)
      (.splitT (.splitUV (.leaf 4 8) (.leaf 4 7) (.leaf 4 8) (.leaf 4 8)) (.leaf 4 8))))

private def subR_29 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 9 8)
      (.splitT (.leaf 0 8) (.leaf 4 8))
      (.leaf 9 8)
      (.splitT (.leaf 0 8) (.leaf 5 8)))
    (.leaf 4 8))

private def subR_30 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 2 8)
      (.leaf 2 8)
      (.splitT (.splitUV (.leaf 0 8) (.leaf 2 8) (.leaf 0 8) (.leaf 0 8)) (.leaf 5 8))
      (.leaf 2 8))
    (.splitUV (.leaf 4 8) (.leaf 4 8) (.leaf 4 8) (.leaf 5 8)))

private def subR_31 : CertTreeR :=
  (.splitT (.leaf 7 4) (.splitUV (.leaf 2 5) (.leaf 2 5) (.leaf 2 4) (.leaf 2 4)))

private def subR_32 : CertTreeR :=
  (.splitUV (.leaf 7 4) (.leaf 8 4) (.leaf 8 4) (.leaf 8 4))

private def subR_33 : CertTreeR :=
  (.splitUV
    (.leaf 2 4)
    (.splitT
      (.leaf 8 4)
      (.splitUV
        (.leaf 2 4)
        (.leaf 2 4)
        (.splitT (.leaf 2 4) (.leaf 2 9))
        (.splitT (.leaf 8 4) (.leaf 2 9))))
    (.leaf 2 4)
    (.splitT
      (.leaf 8 4)
      (.splitUV
        (.splitT (.leaf 2 4) (.leaf 2 9))
        (.splitT (.leaf 8 4) (.leaf 2 9))
        (.leaf 2 9)
        (.splitT (.leaf 8 4) (.leaf 2 9)))))

private def subR_34 : CertTreeR :=
  (.splitT
    (.leaf 7 4)
    (.splitUV
      (.leaf 2 4)
      (.leaf 2 4)
      (.splitT (.leaf 0 4) (.leaf 2 4))
      (.splitT (.leaf 3 4) (.leaf 2 4))))

private def subR_35 : CertTreeR :=
  (.splitT
    (.leaf 8 4)
    (.splitUV
      (.leaf 2 4)
      (.splitT (.leaf 8 4) (.splitUV (.leaf 2 9) (.leaf 2 9) (.leaf 2 4) (.leaf 2 9)))
      (.splitT (.leaf 3 4) (.leaf 2 4))
      (.splitT (.leaf 8 4) (.leaf 3 4))))

private def subR_36 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 2 7)
      (.splitT (.leaf 2 9) (.leaf 2 7))
      (.leaf 2 7)
      (.splitT (.leaf 2 1) (.leaf 2 7)))
    (.splitUV
      (.splitT (.leaf 2 7) (.leaf 4 7))
      (.leaf 2 7)
      (.splitT (.leaf 2 7) (.leaf 5 7))
      (.leaf 5 7)))

private def subR_37 : CertTreeR :=
  (.splitT (.splitUV (.leaf 2 9) (.leaf 2 9) (.leaf 2 1) (.leaf 2 9)) (.leaf 2 7))

private def subR_38 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 2 7) (.leaf 2 1) (.leaf 2 1) (.leaf 2 1))
    (.splitUV (.splitT (.leaf 5 7) (.leaf 5 8)) (.leaf 5 7) (.leaf 5 8) (.leaf 5 7)))

private def subR_39 : CertTreeR :=
  (.splitT (.leaf 2 1) (.leaf 5 7))

private def subR_40 : CertTreeR :=
  (.splitT
    (.leaf 4 9)
    (.splitUV
      (.leaf 8 9)
      (.splitT (.leaf 6 9) (.leaf 1 9))
      (.leaf 8 9)
      (.splitT (.leaf 4 9) (.leaf 1 9))))

private def subR_41 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 4 9) (.leaf 6 9) (.leaf 4 9) (.leaf 4 9))
    (.splitUV
      (.splitT (.leaf 6 9) (.splitUV (.leaf 1 9) (.leaf 1 9) (.leaf 1 9) (.leaf 3 9)))
      (.leaf 3 9)
      (.leaf 3 9)
      (.leaf 3 9)))

private def subR_42 : CertTreeR :=
  (.splitT
    (.leaf 4 9)
    (.splitUV
      (.splitT (.leaf 4 9) (.leaf 8 9))
      (.leaf 3 9)
      (.splitT (.leaf 4 9) (.leaf 8 5))
      (.splitT
        (.splitUV
          (.leaf 4 9)
          (.splitT (.leaf 4 9) (.leaf 3 9))
          (.leaf 4 9)
          (.splitT (.leaf 4 9) (.leaf 3 2)))
        (.leaf 3 5))))

private def subR_43 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 4 9)
      (.splitT (.leaf 4 9) (.splitUV (.leaf 4 9) (.leaf 4 9) (.leaf 4 9) (.leaf 4 7)))
      (.splitT (.leaf 4 9) (.leaf 4 9))
      (.leaf 4 7))
    (.splitUV
      (.leaf 3 9)
      (.leaf 3 9)
      (.splitT (.leaf 3 9) (.leaf 3 5))
      (.splitT (.leaf 3 7) (.leaf 3 5))))

private def subR_44 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 1 9) (.leaf 1 4))
    (.splitT
      (.splitUV (.leaf 1 9) (.leaf 1 9) (.leaf 1 9) (.splitT (.leaf 1 9) (.leaf 1 5)))
      (.leaf 1 4))
    (.leaf 1 5)
    (.splitT
      (.splitUV (.leaf 1 5) (.leaf 3 5) (.leaf 3 5) (.leaf 3 5))
      (.splitUV (.leaf 1 4) (.leaf 1 4) (.leaf 1 5) (.leaf 1 4))))

private def subR_45 : CertTreeR :=
  (.splitUV (.leaf 1 6) (.leaf 1 4) (.splitT (.leaf 1 6) (.leaf 1 6)) (.leaf 1 6))

private def subR_46 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 1 9) (.leaf 1 4))
      (.splitT (.leaf 1 9) (.leaf 1 4))
      (.splitT (.leaf 1 9) (.leaf 1 4))
      (.splitT (.leaf 3 9) (.leaf 1 4)))
    (.leaf 1 4))

private def subR_47 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 3 0) (.leaf 1 4))
      (.splitT (.leaf 3 0) (.leaf 1 4))
      (.splitT (.leaf 3 0) (.leaf 1 4))
      (.leaf 3 4))
    (.leaf 1 4))

private def subR_48 : CertTreeR :=
  (.splitT
    (.leaf 3 5)
    (.splitUV
      (.leaf 1 4)
      (.leaf 1 4)
      (.splitT (.leaf 1 5) (.leaf 1 4))
      (.splitT (.leaf 3 5) (.leaf 1 4))))

private def subR_49 : CertTreeR :=
  (.splitT
    (.leaf 3 5)
    (.splitUV (.leaf 1 4) (.leaf 1 4) (.splitT (.leaf 3 4) (.leaf 1 4)) (.leaf 3 4)))

private def subR_50 : CertTreeR :=
  (.leaf 1 4)

private def subR_51 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 8 5) (.leaf 1 5))
      (.splitT (.leaf 3 5) (.splitUV (.leaf 1 5) (.leaf 1 5) (.leaf 3 5) (.leaf 3 5)))
      (.leaf 3 5)
      (.leaf 3 5))
    (.splitUV
      (.splitT (.leaf 1 5) (.leaf 1 6))
      (.splitT (.leaf 1 5) (.leaf 7 6))
      (.leaf 7 5)
      (.leaf 7 5)))

private def subR_52 : CertTreeR :=
  (.splitT (.leaf 3 5) (.splitUV (.leaf 7 6) (.leaf 7 4) (.leaf 7 5) (.leaf 7 4)))

private def subR_53 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 6 9) (.leaf 6 7) (.splitT (.leaf 6 9) (.leaf 6 7)) (.leaf 6 7))
    (.splitUV (.leaf 3 0) (.leaf 3 0) (.leaf 3 7) (.leaf 3 0)))

private def subR_54 : CertTreeR :=
  (.splitT (.leaf 6 7) (.leaf 3 0))

private def subR_55 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 6 7) (.leaf 3 7))
      (.leaf 6 7)
      (.splitT (.leaf 4 7) (.leaf 3 7))
      (.leaf 3 7))
    (.splitUV
      (.leaf 3 7)
      (.splitT (.leaf 3 7) (.leaf 3 0))
      (.leaf 3 7)
      (.splitT (.leaf 3 7) (.leaf 3 8))))

private def subR_56 : CertTreeR :=
  (.splitT (.leaf 3 7) (.splitUV (.leaf 3 0) (.leaf 3 8) (.leaf 3 8) (.leaf 3 8)))

private def subR_57 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 3 4) (.leaf 1 4))
      (.splitT (.leaf 3 4) (.leaf 2 4))
      (.leaf 3 4)
      (.leaf 3 4))
    (.leaf 7 4))

private def subR_58 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 3 4) (.leaf 2 4))
      (.splitT (.leaf 2 4) (.leaf 9 4))
      (.leaf 3 4)
      (.splitT (.splitUV (.leaf 3 4) (.leaf 3 8) (.leaf 3 8) (.leaf 3 8)) (.leaf 9 4)))
    (.leaf 9 4))

private def subR_59 : CertTreeR :=
  (.splitT (.splitUV (.leaf 3 4) (.leaf 3 4) (.leaf 3 6) (.leaf 3 6)) (.leaf 7 4))

private def subR_60 : CertTreeR :=
  (.splitUV
    (.leaf 3 4)
    (.splitT
      (.splitUV
        (.leaf 3 8)
        (.splitT (.leaf 3 8) (.leaf 9 4))
        (.splitT (.leaf 3 8) (.leaf 3 4))
        (.splitT (.leaf 3 8) (.leaf 9 4)))
      (.leaf 9 4))
    (.leaf 3 4)
    (.splitT
      (.splitUV
        (.splitT (.leaf 3 8) (.leaf 3 4))
        (.splitT (.leaf 3 8) (.leaf 9 4))
        (.leaf 3 4)
        (.leaf 3 4))
      (.leaf 9 4)))

private def subR_61 : CertTreeR :=
  (.splitUV (.leaf 9 4) (.leaf 9 4) (.leaf 7 4) (.leaf 9 4))

private def subR_62 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 4 1) (.leaf 4 5))
      (.splitT (.leaf 4 1) (.leaf 4 9))
      (.splitT
        (.leaf 4 1)
        (.splitUV (.splitT (.leaf 4 1) (.leaf 4 2)) (.leaf 4 1) (.leaf 4 1) (.leaf 4 1)))
      (.splitT (.leaf 4 1) (.leaf 4 1)))
    (.splitUV
      (.splitT (.leaf 4 2) (.leaf 3 2))
      (.splitT (.leaf 4 2) (.leaf 3 2))
      (.splitT (.leaf 4 2) (.leaf 3 2))
      (.splitT (.leaf 4 2) (.leaf 3 2))))

private def subR_63 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 4 8) (.splitUV (.leaf 4 9) (.leaf 4 1) (.leaf 4 1) (.leaf 4 1)))
    (.leaf 4 7)
    (.leaf 4 1)
    (.splitT (.leaf 4 8) (.leaf 4 1)))

private def subR_64 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 4 9) (.leaf 3 2))
      (.splitT
        (.splitUV (.leaf 4 9) (.leaf 3 9) (.leaf 4 2) (.splitT (.leaf 4 9) (.leaf 3 2)))
        (.leaf 3 2))
      (.splitT (.leaf 4 2) (.leaf 3 2))
      (.splitT
        (.splitUV (.leaf 4 2) (.splitT (.leaf 4 1) (.leaf 3 2)) (.leaf 4 2) (.leaf 4 1))
        (.leaf 3 2)))
    (.leaf 3 2))

private def subR_65 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 3 7) (.leaf 3 2))
      (.leaf 3 7)
      (.splitT (.leaf 3 1) (.leaf 3 2))
      (.leaf 3 7))
    (.leaf 3 2))

private def subR_66 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 4 2) (.leaf 3 2))
      (.splitT (.leaf 4 1) (.leaf 3 2))
      (.leaf 4 2)
      (.splitT (.leaf 4 1) (.leaf 3 2)))
    (.leaf 3 2))

private def subR_67 : CertTreeR :=
  (.splitT (.leaf 3 1) (.leaf 3 2))

private def subR_68 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 4 1) (.leaf 4 1) (.leaf 4 1) (.leaf 4 1))
    (.splitUV
      (.splitT (.leaf 4 2) (.leaf 3 2))
      (.splitT (.leaf 4 2) (.leaf 3 2))
      (.leaf 0 2)
      (.splitT (.splitUV (.leaf 4 2) (.leaf 4 1) (.leaf 0 1) (.leaf 4 1)) (.leaf 0 2))))

private def subR_69 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 4 1) (.leaf 4 1) (.leaf 4 1) (.leaf 4 1))
    (.splitUV
      (.splitT
        (.splitUV
          (.splitT (.leaf 4 1) (.leaf 3 2))
          (.splitT (.leaf 4 1) (.leaf 3 2))
          (.splitT (.leaf 4 1) (.leaf 0 2))
          (.leaf 4 1))
        (.leaf 3 2))
      (.leaf 3 1)
      (.splitT (.leaf 4 1) (.leaf 0 2))
      (.leaf 0 1)))

private def subR_70 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 3 5) (.leaf 7 5))
    (.splitT (.splitUV (.leaf 3 5) (.leaf 3 6) (.leaf 3 5) (.leaf 3 6)) (.leaf 7 5))
    (.splitT (.leaf 3 2) (.leaf 0 5))
    (.splitT (.leaf 3 6) (.leaf 7 4)))

private def subR_71 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 4 7) (.leaf 3 7) (.leaf 4 7) (.splitT (.leaf 5 7) (.leaf 3 7)))
    (.splitUV
      (.splitT (.leaf 3 7) (.leaf 3 2))
      (.splitT (.leaf 3 7) (.leaf 3 8))
      (.leaf 3 1)
      (.leaf 3 1)))

private def subR_72 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 3 7) (.leaf 3 7) (.leaf 5 7) (.leaf 5 7))
    (.splitUV
      (.splitT (.leaf 3 8) (.leaf 3 8))
      (.splitT (.leaf 3 8) (.leaf 3 8))
      (.leaf 3 1)
      (.splitT (.leaf 3 8) (.leaf 3 1))))

private def subR_73 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 4 1) (.splitT (.leaf 5 7) (.leaf 5 1)) (.leaf 5 1) (.leaf 5 1))
    (.leaf 3 1))

private def subR_74 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 5 7) (.leaf 5 7) (.leaf 5 1) (.leaf 5 8))
    (.splitUV (.leaf 3 1) (.splitT (.leaf 5 1) (.leaf 9 1)) (.leaf 9 1) (.leaf 9 1)))

private def subR_75 : CertTreeR :=
  (.splitT (.leaf 3 6) (.leaf 7 6))

private def subR_76 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 3 6) (.leaf 3 6))
    (.splitT
      (.splitUV
        (.leaf 3 6)
        (.splitT (.leaf 3 8) (.leaf 9 4))
        (.leaf 3 6)
        (.splitT
          (.splitUV (.splitT (.leaf 3 8) (.leaf 9 1)) (.leaf 9 8) (.leaf 9 1) (.leaf 9 1))
          (.leaf 9 6)))
      (.leaf 9 6))
    (.splitT (.leaf 3 6) (.leaf 3 6))
    (.splitT (.splitUV (.leaf 3 6) (.leaf 9 1) (.leaf 9 6) (.leaf 9 1)) (.leaf 9 6)))

private def subR_77 : CertTreeR :=
  (.splitUV
    (.leaf 7 6)
    (.splitT (.leaf 9 6) (.leaf 7 6))
    (.leaf 7 6)
    (.splitT (.leaf 7 6) (.leaf 8 6)))

private def subR_78 : CertTreeR :=
  (.splitT (.splitUV (.leaf 3 6) (.leaf 3 6) (.leaf 3 6) (.leaf 0 6)) (.leaf 7 6))

private def subR_79 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 3 6) (.leaf 7 6))
      (.leaf 9 6)
      (.splitT (.splitUV (.leaf 0 6) (.leaf 9 6) (.leaf 0 6) (.leaf 0 6)) (.leaf 0 6))
      (.splitT (.leaf 9 1) (.leaf 0 6)))
    (.splitUV (.leaf 8 6) (.leaf 8 6) (.leaf 8 6) (.leaf 8 6)))

private theorem chkR_0 :
    checkTreeR 4 true 1 0 0 1 0 subR_0 = true := by
  decide +kernel

private theorem chkR_1 :
    checkTreeR 4 true 2 0 0 1 1 subR_1 = true := by
  decide +kernel

private theorem chkR_2 :
    checkTreeR 4 true 2 0 1 1 1 subR_2 = true := by
  decide +kernel

private theorem chkR_3 :
    checkTreeR 4 true 2 1 0 1 1 subR_3 = true := by
  decide +kernel

private theorem chkR_4 :
    checkTreeR 4 true 3 2 2 2 2 subR_4 = true := by
  decide +kernel

private theorem chkR_5 :
    checkTreeR 4 true 3 2 3 2 2 subR_5 = true := by
  decide +kernel

private theorem chkR_6 :
    checkTreeR 4 true 3 3 2 2 2 subR_6 = true := by
  decide +kernel

private theorem chkR_7 :
    checkTreeR 4 true 3 3 3 2 2 subR_7 = true := by
  decide +kernel

private theorem chkR_8 :
    checkTreeR 4 true 2 1 1 2 3 subR_8 = true := by
  decide +kernel

private theorem chkR_9 :
    checkTreeR 4 true 2 0 2 1 0 subR_9 = true := by
  decide +kernel

private theorem chkR_10 :
    checkTreeR 4 true 2 0 3 1 0 subR_10 = true := by
  decide +kernel

private theorem chkR_11 :
    checkTreeR 4 true 2 1 2 1 0 subR_11 = true := by
  decide +kernel

private theorem chkR_12 :
    checkTreeR 4 true 2 1 3 2 0 subR_12 = true := by
  decide +kernel

private theorem chkR_13 :
    checkTreeR 4 true 2 1 3 2 1 subR_13 = true := by
  decide +kernel

private theorem chkR_14 :
    checkTreeR 4 true 2 0 2 1 1 subR_14 = true := by
  decide +kernel

private theorem chkR_15 :
    checkTreeR 4 true 2 0 3 1 1 subR_15 = true := by
  decide +kernel

private theorem chkR_16 :
    checkTreeR 4 true 2 1 2 1 1 subR_16 = true := by
  decide +kernel

private theorem chkR_17 :
    checkTreeR 4 true 2 1 3 1 1 subR_17 = true := by
  decide +kernel

private theorem chkR_18 :
    checkTreeR 4 true 2 2 0 1 0 subR_18 = true := by
  decide +kernel

private theorem chkR_19 :
    checkTreeR 4 true 2 2 1 1 0 subR_19 = true := by
  decide +kernel

private theorem chkR_20 :
    checkTreeR 4 true 2 3 0 2 0 subR_20 = true := by
  decide +kernel

private theorem chkR_21 :
    checkTreeR 4 true 2 3 0 2 1 subR_21 = true := by
  decide +kernel

private theorem chkR_22 :
    checkTreeR 4 true 2 3 1 2 0 subR_22 = true := by
  decide +kernel

private theorem chkR_23 :
    checkTreeR 4 true 3 6 2 2 1 subR_23 = true := by
  decide +kernel

private theorem chkR_24 :
    checkTreeR 4 true 3 6 3 2 1 subR_24 = true := by
  decide +kernel

private theorem chkR_25 :
    checkTreeR 4 true 3 7 2 2 1 subR_25 = true := by
  decide +kernel

private theorem chkR_26 :
    checkTreeR 4 true 3 7 3 2 1 subR_26 = true := by
  decide +kernel

private theorem chkR_27 :
    checkTreeR 4 true 2 2 0 1 1 subR_27 = true := by
  decide +kernel

private theorem chkR_28 :
    checkTreeR 4 true 2 2 1 1 1 subR_28 = true := by
  decide +kernel

private theorem chkR_29 :
    checkTreeR 4 true 2 3 0 1 1 subR_29 = true := by
  decide +kernel

private theorem chkR_30 :
    checkTreeR 4 true 2 3 1 1 1 subR_30 = true := by
  decide +kernel

private theorem chkR_31 :
    checkTreeR 4 true 2 2 2 1 0 subR_31 = true := by
  decide +kernel

private theorem chkR_32 :
    checkTreeR 4 true 2 2 3 2 0 subR_32 = true := by
  decide +kernel

private theorem chkR_33 :
    checkTreeR 4 true 2 2 3 2 1 subR_33 = true := by
  decide +kernel

private theorem chkR_34 :
    checkTreeR 4 true 2 3 2 1 0 subR_34 = true := by
  decide +kernel

private theorem chkR_35 :
    checkTreeR 4 true 2 3 3 1 0 subR_35 = true := by
  decide +kernel

private theorem chkR_36 :
    checkTreeR 4 true 2 2 2 1 1 subR_36 = true := by
  decide +kernel

private theorem chkR_37 :
    checkTreeR 4 true 2 2 3 1 1 subR_37 = true := by
  decide +kernel

private theorem chkR_38 :
    checkTreeR 4 true 2 3 2 1 1 subR_38 = true := by
  decide +kernel

private theorem chkR_39 :
    checkTreeR 4 true 2 3 3 1 1 subR_39 = true := by
  decide +kernel

private theorem chkR_40 :
    checkTreeR 4 false 2 0 0 1 0 subR_40 = true := by
  decide +kernel

private theorem chkR_41 :
    checkTreeR 4 false 2 0 1 1 0 subR_41 = true := by
  decide +kernel

private theorem chkR_42 :
    checkTreeR 4 false 2 1 0 1 0 subR_42 = true := by
  decide +kernel

private theorem chkR_43 :
    checkTreeR 4 false 2 1 1 1 0 subR_43 = true := by
  decide +kernel

private theorem chkR_44 :
    checkTreeR 4 false 2 0 0 2 2 subR_44 = true := by
  decide +kernel

private theorem chkR_45 :
    checkTreeR 4 false 2 0 0 2 3 subR_45 = true := by
  decide +kernel

private theorem chkR_46 :
    checkTreeR 4 false 3 0 2 2 2 subR_46 = true := by
  decide +kernel

private theorem chkR_47 :
    checkTreeR 4 false 3 0 3 2 2 subR_47 = true := by
  decide +kernel

private theorem chkR_48 :
    checkTreeR 4 false 3 1 2 2 2 subR_48 = true := by
  decide +kernel

private theorem chkR_49 :
    checkTreeR 4 false 3 1 3 2 2 subR_49 = true := by
  decide +kernel

private theorem chkR_50 :
    checkTreeR 4 false 2 0 1 2 3 subR_50 = true := by
  decide +kernel

private theorem chkR_51 :
    checkTreeR 4 false 2 1 0 1 1 subR_51 = true := by
  decide +kernel

private theorem chkR_52 :
    checkTreeR 4 false 2 1 1 1 1 subR_52 = true := by
  decide +kernel

private theorem chkR_53 :
    checkTreeR 4 false 2 0 2 1 0 subR_53 = true := by
  decide +kernel

private theorem chkR_54 :
    checkTreeR 4 false 2 0 3 1 0 subR_54 = true := by
  decide +kernel

private theorem chkR_55 :
    checkTreeR 4 false 2 1 2 1 0 subR_55 = true := by
  decide +kernel

private theorem chkR_56 :
    checkTreeR 4 false 2 1 3 1 0 subR_56 = true := by
  decide +kernel

private theorem chkR_57 :
    checkTreeR 4 false 2 0 2 1 1 subR_57 = true := by
  decide +kernel

private theorem chkR_58 :
    checkTreeR 4 false 2 0 3 1 1 subR_58 = true := by
  decide +kernel

private theorem chkR_59 :
    checkTreeR 4 false 2 1 2 1 1 subR_59 = true := by
  decide +kernel

private theorem chkR_60 :
    checkTreeR 4 false 2 1 3 2 2 subR_60 = true := by
  decide +kernel

private theorem chkR_61 :
    checkTreeR 4 false 2 1 3 2 3 subR_61 = true := by
  decide +kernel

private theorem chkR_62 :
    checkTreeR 4 false 2 2 0 1 0 subR_62 = true := by
  decide +kernel

private theorem chkR_63 :
    checkTreeR 4 false 2 2 1 2 0 subR_63 = true := by
  decide +kernel

private theorem chkR_64 :
    checkTreeR 4 false 3 4 2 2 1 subR_64 = true := by
  decide +kernel

private theorem chkR_65 :
    checkTreeR 4 false 3 4 3 2 1 subR_65 = true := by
  decide +kernel

private theorem chkR_66 :
    checkTreeR 4 false 3 5 2 2 1 subR_66 = true := by
  decide +kernel

private theorem chkR_67 :
    checkTreeR 4 false 3 5 3 2 1 subR_67 = true := by
  decide +kernel

private theorem chkR_68 :
    checkTreeR 4 false 2 3 0 1 0 subR_68 = true := by
  decide +kernel

private theorem chkR_69 :
    checkTreeR 4 false 2 3 1 1 0 subR_69 = true := by
  decide +kernel

private theorem chkR_70 :
    checkTreeR 4 false 1 1 0 1 1 subR_70 = true := by
  decide +kernel

private theorem chkR_71 :
    checkTreeR 4 false 2 2 2 1 0 subR_71 = true := by
  decide +kernel

private theorem chkR_72 :
    checkTreeR 4 false 2 2 3 1 0 subR_72 = true := by
  decide +kernel

private theorem chkR_73 :
    checkTreeR 4 false 2 3 2 1 0 subR_73 = true := by
  decide +kernel

private theorem chkR_74 :
    checkTreeR 4 false 2 3 3 1 0 subR_74 = true := by
  decide +kernel

private theorem chkR_75 :
    checkTreeR 4 false 2 2 2 1 1 subR_75 = true := by
  decide +kernel

private theorem chkR_76 :
    checkTreeR 4 false 2 2 3 2 2 subR_76 = true := by
  decide +kernel

private theorem chkR_77 :
    checkTreeR 4 false 2 2 3 2 3 subR_77 = true := by
  decide +kernel

private theorem chkR_78 :
    checkTreeR 4 false 2 3 2 1 1 subR_78 = true := by
  decide +kernel

private theorem chkR_79 :
    checkTreeR 4 false 2 3 3 1 1 subR_79 = true := by
  decide +kernel

/-- Real-case certificate tree for chart `4` and sign `true`. -/
def certTreeR_4_p : CertTreeR :=
  (.splitUV
    (.splitT
      subR_0
      (.splitUV subR_1 subR_2 subR_3 (.splitT (.splitUV subR_4 subR_5 subR_6 subR_7) subR_8)))
    (.splitT
      (.splitUV subR_9 subR_10 subR_11 (.splitT subR_12 subR_13))
      (.splitUV subR_14 subR_15 subR_16 subR_17))
    (.splitT
      (.splitUV
        subR_18
        subR_19
        (.splitT subR_20 subR_21)
        (.splitT subR_22 (.splitUV subR_23 subR_24 subR_25 subR_26)))
      (.splitUV subR_27 subR_28 subR_29 subR_30))
    (.splitT
      (.splitUV subR_31 (.splitT subR_32 subR_33) subR_34 subR_35)
      (.splitUV subR_36 subR_37 subR_38 subR_39)))

/-- Kernel verification of `certTreeR_4_p`. -/
theorem certR_4_p_valid :
    checkTreeR 4 true 0 0 0 0 0 certTreeR_4_p = true :=
  (checkTreeR_splitUV
    (checkTreeR_splitT
      chkR_0
      (checkTreeR_splitUV
        chkR_1
        chkR_2
        chkR_3
        (checkTreeR_splitT (checkTreeR_splitUV chkR_4 chkR_5 chkR_6 chkR_7) chkR_8)))
    (checkTreeR_splitT
      (checkTreeR_splitUV chkR_9 chkR_10 chkR_11 (checkTreeR_splitT chkR_12 chkR_13))
      (checkTreeR_splitUV chkR_14 chkR_15 chkR_16 chkR_17))
    (checkTreeR_splitT
      (checkTreeR_splitUV
        chkR_18
        chkR_19
        (checkTreeR_splitT chkR_20 chkR_21)
        (checkTreeR_splitT chkR_22 (checkTreeR_splitUV chkR_23 chkR_24 chkR_25 chkR_26)))
      (checkTreeR_splitUV chkR_27 chkR_28 chkR_29 chkR_30))
    (checkTreeR_splitT
      (checkTreeR_splitUV chkR_31 (checkTreeR_splitT chkR_32 chkR_33) chkR_34 chkR_35)
      (checkTreeR_splitUV chkR_36 chkR_37 chkR_38 chkR_39)))

/-- Real-case certificate tree for chart `4` and sign `false`. -/
def certTreeR_4_m : CertTreeR :=
  (.splitUV
    (.splitT
      (.splitUV subR_40 subR_41 subR_42 subR_43)
      (.splitUV
        (.splitT subR_44 subR_45)
        (.splitT (.splitUV subR_46 subR_47 subR_48 subR_49) subR_50)
        subR_51
        subR_52))
    (.splitT
      (.splitUV subR_53 subR_54 subR_55 subR_56)
      (.splitUV subR_57 subR_58 subR_59 (.splitT subR_60 subR_61)))
    (.splitT
      (.splitUV
        subR_62
        (.splitT subR_63 (.splitUV subR_64 subR_65 subR_66 subR_67))
        subR_68
        subR_69)
      subR_70)
    (.splitT
      (.splitUV subR_71 subR_72 subR_73 subR_74)
      (.splitUV subR_75 (.splitT subR_76 subR_77) subR_78 subR_79)))

/-- Kernel verification of `certTreeR_4_m`. -/
theorem certR_4_m_valid :
    checkTreeR 4 false 0 0 0 0 0 certTreeR_4_m = true :=
  (checkTreeR_splitUV
    (checkTreeR_splitT
      (checkTreeR_splitUV chkR_40 chkR_41 chkR_42 chkR_43)
      (checkTreeR_splitUV
        (checkTreeR_splitT chkR_44 chkR_45)
        (checkTreeR_splitT (checkTreeR_splitUV chkR_46 chkR_47 chkR_48 chkR_49) chkR_50)
        chkR_51
        chkR_52))
    (checkTreeR_splitT
      (checkTreeR_splitUV chkR_53 chkR_54 chkR_55 chkR_56)
      (checkTreeR_splitUV chkR_57 chkR_58 chkR_59 (checkTreeR_splitT chkR_60 chkR_61)))
    (checkTreeR_splitT
      (checkTreeR_splitUV
        chkR_62
        (checkTreeR_splitT chkR_63 (checkTreeR_splitUV chkR_64 chkR_65 chkR_66 chkR_67))
        chkR_68
        chkR_69)
      chkR_70)
    (checkTreeR_splitT
      (checkTreeR_splitUV chkR_71 chkR_72 chkR_73 chkR_74)
      (checkTreeR_splitUV chkR_75 (checkTreeR_splitT chkR_76 chkR_77) chkR_78 chkR_79)))

end Papers.arxiv_2611_11577
