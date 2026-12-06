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
# Real-Case Separation Certificates (Batch 3)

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
  (.splitT
    (.splitUV (.leaf 0 2) (.leaf 0 3) (.splitT (.leaf 0 2) (.leaf 0 7)) (.leaf 0 7))
    (.leaf 0 3))

private def subR_1 : CertTreeR :=
  (.splitT (.splitUV (.leaf 0 3) (.leaf 0 3) (.leaf 0 7) (.leaf 0 7)) (.leaf 0 3))

private def subR_2 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 0 2) (.leaf 0 7))
      (.leaf 0 7)
      (.leaf 6 7)
      (.splitT
        (.splitUV
          (.splitT (.splitUV (.leaf 0 7) (.leaf 0 1) (.leaf 6 1) (.leaf 6 1)) (.leaf 0 7))
          (.splitT (.leaf 0 1) (.leaf 0 7))
          (.splitT (.leaf 6 1) (.leaf 6 7))
          (.splitT (.leaf 6 1) (.leaf 0 1)))
        (.leaf 0 7)))
    (.leaf 0 7))

private def subR_3 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 0 7)
      (.leaf 0 7)
      (.splitT (.leaf 0 1) (.leaf 0 7))
      (.splitT (.leaf 0 1) (.leaf 0 7)))
    (.leaf 0 7))

private def subR_4 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 5 3) (.leaf 5 6))
    (.splitT (.leaf 9 6) (.leaf 0 6))
    (.splitT (.leaf 5 2) (.leaf 5 6))
    (.splitT (.splitUV (.leaf 9 6) (.leaf 4 6) (.leaf 0 2) (.leaf 0 1)) (.leaf 0 6)))

private def subR_5 : CertTreeR :=
  (.splitT (.leaf 0 8) (.leaf 0 8))

private def subR_6 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 0 8)
      (.splitT (.leaf 0 6) (.splitUV (.leaf 0 6) (.leaf 2 6) (.leaf 0 8) (.leaf 2 6)))
      (.leaf 0 8)
      (.splitT (.splitUV (.leaf 0 6) (.leaf 2 6) (.leaf 0 6) (.leaf 2 6)) (.leaf 0 8)))
    (.splitUV (.leaf 9 8) (.leaf 9 8) (.leaf 9 8) (.splitT (.leaf 9 8) (.leaf 4 8))))

private def subR_7 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 0 8) (.leaf 0 8) (.leaf 0 1) (.leaf 0 8))
    (.splitUV (.leaf 0 8) (.leaf 5 8) (.leaf 5 8) (.leaf 5 8)))

private def subR_8 : CertTreeR :=
  (.splitUV
    (.leaf 0 8)
    (.splitT
      (.splitUV
        (.splitT (.leaf 2 6) (.leaf 0 8))
        (.leaf 2 6)
        (.leaf 2 8)
        (.splitT (.leaf 2 6) (.leaf 2 8)))
      (.leaf 2 8))
    (.splitT (.splitUV (.leaf 0 8) (.leaf 2 1) (.leaf 2 1) (.leaf 2 1)) (.leaf 2 8))
    (.splitT (.leaf 2 1) (.leaf 2 8)))

private def subR_9 : CertTreeR :=
  (.splitUV
    (.leaf 5 8)
    (.splitT (.leaf 2 8) (.leaf 4 8))
    (.leaf 5 8)
    (.splitT (.splitUV (.leaf 5 8) (.leaf 2 8) (.leaf 5 8) (.leaf 5 8)) (.leaf 5 8)))

private def subR_10 : CertTreeR :=
  (.splitT
    (.leaf 4 6)
    (.splitUV (.leaf 4 6) (.leaf 4 1) (.leaf 0 6) (.splitT (.leaf 4 1) (.leaf 0 2))))

private def subR_11 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 4 6) (.leaf 4 8) (.leaf 4 1) (.leaf 4 1))
    (.splitUV
      (.splitT (.leaf 4 1) (.leaf 4 2))
      (.leaf 4 2)
      (.splitT (.leaf 4 1) (.leaf 0 2))
      (.leaf 4 2)))

private def subR_12 : CertTreeR :=
  (.splitT (.leaf 4 1) (.leaf 0 1))

private def subR_13 : CertTreeR :=
  (.splitT
    (.leaf 4 1)
    (.splitUV
      (.leaf 0 1)
      (.splitT (.leaf 4 1) (.leaf 3 2))
      (.leaf 0 1)
      (.splitT (.leaf 4 1) (.leaf 3 2))))

private def subR_14 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 6 1) (.leaf 6 7))
    (.splitT
      (.leaf 6 1)
      (.splitUV (.leaf 0 7) (.leaf 0 7) (.leaf 6 7) (.splitT (.leaf 6 1) (.leaf 0 7))))
    (.splitT (.leaf 6 1) (.splitUV (.leaf 6 7) (.leaf 6 7) (.leaf 6 1) (.leaf 6 1)))
    (.splitT (.leaf 6 1) (.splitUV (.leaf 6 1) (.leaf 6 1) (.leaf 6 1) (.leaf 6 1))))

private def subR_15 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 0 7) (.leaf 4 7))
    (.leaf 5 7)
    (.splitT (.leaf 6 7) (.leaf 4 7))
    (.leaf 5 7))

private def subR_16 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 6 1) (.leaf 0 7))
      (.leaf 0 1)
      (.splitT (.leaf 6 1) (.leaf 5 1))
      (.leaf 5 1))
    (.leaf 5 7))

private def subR_17 : CertTreeR :=
  (.splitT
    (.splitUV (.splitT (.leaf 6 1) (.leaf 6 1)) (.leaf 6 1) (.leaf 6 1) (.leaf 6 1))
    (.splitUV
      (.splitT (.leaf 6 7) (.leaf 9 7))
      (.leaf 5 7)
      (.splitT (.leaf 6 7) (.leaf 9 7))
      (.splitT (.leaf 6 8) (.leaf 9 7))))

private def subR_18 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 6 1) (.leaf 5 1) (.leaf 6 1) (.leaf 6 1))
    (.splitUV (.leaf 5 7) (.leaf 5 7) (.leaf 5 7) (.leaf 5 8)))

private def subR_19 : CertTreeR :=
  (.splitUV
    (.splitT (.splitUV (.leaf 4 2) (.leaf 9 2) (.leaf 4 2) (.leaf 9 2)) (.leaf 0 2))
    (.splitT (.leaf 9 1) (.leaf 0 2))
    (.splitT
      (.splitUV (.leaf 9 2) (.leaf 9 2) (.leaf 9 2) (.leaf 9 2))
      (.splitUV (.leaf 4 2) (.leaf 0 2) (.leaf 4 2) (.leaf 0 2)))
    (.splitT (.leaf 9 1) (.splitUV (.leaf 0 2) (.leaf 0 2) (.leaf 9 2) (.leaf 9 2))))

private def subR_20 : CertTreeR :=
  (.splitUV
    (.splitT
      (.splitUV (.leaf 0 1) (.splitT (.leaf 2 1) (.leaf 5 1)) (.leaf 5 1) (.leaf 2 1))
      (.leaf 5 8))
    (.splitT (.splitUV (.leaf 2 1) (.leaf 2 1) (.leaf 2 1) (.leaf 2 1)) (.leaf 5 8))
    (.splitT (.leaf 5 1) (.leaf 5 8))
    (.splitT (.leaf 2 1) (.leaf 5 7)))

private def subR_21 : CertTreeR :=
  (.splitT (.leaf 5 1) (.leaf 0 1))

private def subR_22 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 4 1) (.leaf 4 1) (.leaf 5 1) (.splitT (.leaf 5 1) (.leaf 3 1)))
    (.splitUV
      (.leaf 0 1)
      (.splitT (.leaf 3 1) (.leaf 3 2))
      (.leaf 0 1)
      (.splitT (.leaf 3 1) (.leaf 3 6))))

private def subR_23 : CertTreeR :=
  (.splitT
    (.leaf 9 1)
    (.splitUV
      (.splitT (.leaf 9 2) (.leaf 0 2))
      (.splitT (.leaf 9 1) (.leaf 0 6))
      (.leaf 9 2)
      (.leaf 9 2)))

private def subR_24 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 5 1) (.splitT (.leaf 5 1) (.leaf 3 1)) (.leaf 9 1) (.leaf 3 1))
    (.splitUV
      (.splitT (.leaf 9 1) (.leaf 0 6))
      (.splitT (.splitUV (.leaf 3 1) (.leaf 3 1) (.leaf 3 1) (.leaf 3 6)) (.leaf 3 6))
      (.splitT (.leaf 9 1) (.leaf 9 6))
      (.splitT (.leaf 9 1) (.leaf 9 6))))

private def subR_25 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 7 6)
      (.splitT (.leaf 7 6) (.leaf 7 1))
      (.leaf 7 6)
      (.splitT (.leaf 0 6) (.leaf 7 1)))
    (.splitUV (.leaf 7 9) (.leaf 7 2) (.leaf 7 1) (.leaf 7 1)))

private def subR_26 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 7 1) (.leaf 7 2) (.splitT (.leaf 0 6) (.leaf 7 1)) (.leaf 0 2))
    (.leaf 7 2))

private def subR_27 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 5 6) (.leaf 7 1))
      (.leaf 0 1)
      (.splitT (.leaf 5 6) (.leaf 7 1))
      (.leaf 0 1))
    (.leaf 7 1))

private def subR_28 : CertTreeR :=
  (.splitT (.leaf 0 1) (.leaf 7 1))

private def subR_29 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 8 9) (.leaf 8 9) (.splitT (.leaf 7 9) (.leaf 8 9)) (.leaf 8 9))
    (.splitUV
      (.splitT (.splitUV (.leaf 6 2) (.leaf 0 2) (.leaf 6 2) (.leaf 0 9)) (.leaf 0 2))
      (.leaf 0 9)
      (.splitT (.leaf 0 9) (.splitUV (.leaf 6 2) (.leaf 0 2) (.leaf 6 2) (.leaf 0 2)))
      (.leaf 0 9)))

private def subR_30 : CertTreeR :=
  (.splitT (.leaf 0 9) (.leaf 0 9))

private def subR_31 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 7 9) (.leaf 6 9))
    (.leaf 3 9)
    (.splitT (.leaf 3 9) (.splitUV (.leaf 6 9) (.leaf 3 9) (.leaf 3 9) (.leaf 3 9)))
    (.leaf 3 9))

private def subR_32 : CertTreeR :=
  (.splitUV
    (.splitT
      (.leaf 6 9)
      (.splitUV
        (.leaf 6 2)
        (.splitT (.leaf 0 9) (.leaf 6 2))
        (.splitT (.leaf 6 9) (.leaf 6 2))
        (.leaf 6 9)))
    (.leaf 0 9)
    (.splitT (.leaf 6 9) (.leaf 6 1))
    (.splitT (.leaf 6 9) (.splitUV (.leaf 6 1) (.leaf 0 9) (.leaf 6 1) (.leaf 6 1))))

private def subR_33 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 3 9) (.leaf 0 9) (.leaf 3 9) (.leaf 3 9))
    (.splitUV (.leaf 0 9) (.leaf 0 9) (.leaf 0 9) (.leaf 0 1)))

private def subR_34 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 0 2) (.leaf 8 2))
    (.splitT (.leaf 3 2) (.leaf 3 5))
    (.splitT (.leaf 0 2) (.splitUV (.leaf 7 2) (.leaf 8 2) (.leaf 0 1) (.leaf 0 6)))
    (.splitT (.leaf 3 2) (.leaf 3 6)))

private def subR_35 : CertTreeR :=
  (.splitT (.leaf 0 5) (.splitUV (.leaf 0 5) (.leaf 0 5) (.leaf 0 4) (.leaf 0 4)))

private def subR_36 : CertTreeR :=
  (.splitT
    (.leaf 0 5)
    (.splitUV (.leaf 0 5) (.leaf 0 6) (.leaf 0 4) (.splitT (.leaf 0 4) (.leaf 0 6))))

private def subR_37 : CertTreeR :=
  (.splitT
    (.leaf 0 4)
    (.splitUV
      (.leaf 0 4)
      (.leaf 0 4)
      (.splitT (.leaf 0 4) (.leaf 0 1))
      (.splitT (.leaf 0 4) (.leaf 0 1))))

private def subR_38 : CertTreeR :=
  (.splitT
    (.leaf 0 4)
    (.splitUV
      (.leaf 0 4)
      (.splitT (.leaf 0 4) (.leaf 0 6))
      (.splitT
        (.leaf 0 4)
        (.splitUV
          (.splitT (.leaf 0 4) (.leaf 0 1))
          (.splitT (.leaf 0 4) (.splitUV (.leaf 0 1) (.leaf 0 4) (.leaf 2 1) (.leaf 2 1)))
          (.splitT (.leaf 0 1) (.leaf 2 1))
          (.splitT (.leaf 2 4) (.leaf 2 1))))
      (.leaf 2 4)))

private def subR_39 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 5 6) (.leaf 5 1))
      (.leaf 0 1)
      (.splitT (.leaf 5 2) (.leaf 5 1))
      (.leaf 0 1))
    (.splitUV (.leaf 7 1) (.leaf 7 1) (.splitT (.leaf 5 1) (.leaf 3 1)) (.leaf 3 1)))

private def subR_40 : CertTreeR :=
  (.splitT (.leaf 0 1) (.leaf 3 1))

private def subR_41 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 5 2) (.splitUV (.leaf 5 1) (.leaf 5 1) (.leaf 5 2) (.leaf 5 1)))
      (.splitT (.leaf 0 2) (.leaf 8 1))
      (.splitT (.leaf 8 2) (.leaf 8 1))
      (.splitT (.leaf 8 2) (.leaf 8 1)))
    (.splitUV (.splitT (.leaf 5 1) (.leaf 3 1)) (.leaf 3 1) (.leaf 5 1) (.leaf 8 1)))

private def subR_42 : CertTreeR :=
  (.splitT
    (.splitUV
      (.splitT (.leaf 0 2) (.leaf 8 1))
      (.splitT (.leaf 0 6) (.leaf 8 6))
      (.leaf 8 6)
      (.leaf 8 6))
    (.leaf 8 1))

private def subR_43 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 3 9) (.splitUV (.leaf 6 1) (.leaf 6 1) (.leaf 6 1) (.leaf 6 1)))
    (.splitT
      (.leaf 3 9)
      (.splitUV (.splitT (.leaf 3 1) (.leaf 6 1)) (.leaf 0 1) (.leaf 6 1) (.leaf 3 1)))
    (.splitT (.leaf 3 4) (.leaf 6 1))
    (.splitT (.leaf 3 9) (.leaf 3 1)))

private def subR_44 : CertTreeR :=
  (.splitUV
    (.splitT (.leaf 0 6) (.leaf 8 1))
    (.splitT (.leaf 0 6) (.splitUV (.leaf 8 6) (.leaf 7 6) (.leaf 8 6) (.leaf 7 6)))
    (.splitT (.splitUV (.leaf 0 6) (.leaf 0 6) (.leaf 8 6) (.leaf 8 6)) (.leaf 8 1))
    (.splitT
      (.splitUV (.leaf 0 6) (.leaf 7 6) (.leaf 0 6) (.leaf 7 6))
      (.splitUV (.leaf 8 6) (.leaf 8 6) (.leaf 8 6) (.leaf 8 6))))

private def subR_45 : CertTreeR :=
  (.splitT
    (.leaf 3 4)
    (.splitUV
      (.leaf 0 1)
      (.splitT (.leaf 0 4) (.leaf 2 1))
      (.leaf 3 1)
      (.splitT (.leaf 3 1) (.leaf 2 1))))

private def subR_46 : CertTreeR :=
  (.splitUV
    (.leaf 3 4)
    (.splitT (.leaf 7 4) (.leaf 0 4))
    (.leaf 3 4)
    (.splitT (.leaf 7 4) (.leaf 2 4)))

private def subR_47 : CertTreeR :=
  (.splitUV
    (.splitT
      (.splitUV (.leaf 0 4) (.leaf 0 4) (.splitT (.leaf 0 4) (.leaf 2 1)) (.leaf 2 4))
      (.leaf 2 1))
    (.splitT (.leaf 2 4) (.leaf 2 1))
    (.splitT (.splitUV (.leaf 2 1) (.leaf 2 1) (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1))
    (.splitT (.splitUV (.leaf 2 4) (.leaf 2 4) (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)))

private def subR_48 : CertTreeR :=
  (.splitT
    (.splitUV (.leaf 3 4) (.leaf 3 4) (.leaf 3 9) (.leaf 3 4))
    (.splitUV (.leaf 3 1) (.leaf 2 1) (.leaf 2 1) (.leaf 2 1)))

private def subR_49 : CertTreeR :=
  (.splitT
    (.splitUV
      (.leaf 3 4)
      (.splitT (.leaf 8 4) (.leaf 2 4))
      (.splitT (.leaf 8 4) (.leaf 2 9))
      (.splitT (.leaf 8 4) (.leaf 2 4)))
    (.splitUV (.leaf 2 1) (.splitT (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1) (.leaf 2 1)))

private theorem chkR_0 :
    checkTreeR 3 true 2 0 0 1 0 subR_0 = true := by
  decide +kernel

private theorem chkR_1 :
    checkTreeR 3 true 2 0 1 1 0 subR_1 = true := by
  decide +kernel

private theorem chkR_2 :
    checkTreeR 3 true 2 1 0 1 0 subR_2 = true := by
  decide +kernel

private theorem chkR_3 :
    checkTreeR 3 true 2 1 1 1 0 subR_3 = true := by
  decide +kernel

private theorem chkR_4 :
    checkTreeR 3 true 1 0 0 1 1 subR_4 = true := by
  decide +kernel

private theorem chkR_5 :
    checkTreeR 3 true 2 0 2 1 0 subR_5 = true := by
  decide +kernel

private theorem chkR_6 :
    checkTreeR 3 true 2 0 3 1 0 subR_6 = true := by
  decide +kernel

private theorem chkR_7 :
    checkTreeR 3 true 2 1 2 1 0 subR_7 = true := by
  decide +kernel

private theorem chkR_8 :
    checkTreeR 3 true 2 1 3 2 0 subR_8 = true := by
  decide +kernel

private theorem chkR_9 :
    checkTreeR 3 true 2 1 3 2 1 subR_9 = true := by
  decide +kernel

private theorem chkR_10 :
    checkTreeR 3 true 2 0 2 1 1 subR_10 = true := by
  decide +kernel

private theorem chkR_11 :
    checkTreeR 3 true 2 0 3 1 1 subR_11 = true := by
  decide +kernel

private theorem chkR_12 :
    checkTreeR 3 true 2 1 2 1 1 subR_12 = true := by
  decide +kernel

private theorem chkR_13 :
    checkTreeR 3 true 2 1 3 1 1 subR_13 = true := by
  decide +kernel

private theorem chkR_14 :
    checkTreeR 3 true 2 2 0 2 0 subR_14 = true := by
  decide +kernel

private theorem chkR_15 :
    checkTreeR 3 true 2 2 0 2 1 subR_15 = true := by
  decide +kernel

private theorem chkR_16 :
    checkTreeR 3 true 2 2 1 1 0 subR_16 = true := by
  decide +kernel

private theorem chkR_17 :
    checkTreeR 3 true 2 3 0 1 0 subR_17 = true := by
  decide +kernel

private theorem chkR_18 :
    checkTreeR 3 true 2 3 1 1 0 subR_18 = true := by
  decide +kernel

private theorem chkR_19 :
    checkTreeR 3 true 1 1 0 1 1 subR_19 = true := by
  decide +kernel

private theorem chkR_20 :
    checkTreeR 3 true 1 1 1 1 0 subR_20 = true := by
  decide +kernel

private theorem chkR_21 :
    checkTreeR 3 true 2 2 2 1 1 subR_21 = true := by
  decide +kernel

private theorem chkR_22 :
    checkTreeR 3 true 2 2 3 1 1 subR_22 = true := by
  decide +kernel

private theorem chkR_23 :
    checkTreeR 3 true 2 3 2 1 1 subR_23 = true := by
  decide +kernel

private theorem chkR_24 :
    checkTreeR 3 true 2 3 3 1 1 subR_24 = true := by
  decide +kernel

private theorem chkR_25 :
    checkTreeR 3 false 2 0 0 1 0 subR_25 = true := by
  decide +kernel

private theorem chkR_26 :
    checkTreeR 3 false 2 0 1 1 0 subR_26 = true := by
  decide +kernel

private theorem chkR_27 :
    checkTreeR 3 false 2 1 0 1 0 subR_27 = true := by
  decide +kernel

private theorem chkR_28 :
    checkTreeR 3 false 2 1 1 1 0 subR_28 = true := by
  decide +kernel

private theorem chkR_29 :
    checkTreeR 3 false 2 0 0 1 1 subR_29 = true := by
  decide +kernel

private theorem chkR_30 :
    checkTreeR 3 false 2 0 1 1 1 subR_30 = true := by
  decide +kernel

private theorem chkR_31 :
    checkTreeR 3 false 2 1 0 2 2 subR_31 = true := by
  decide +kernel

private theorem chkR_32 :
    checkTreeR 3 false 2 1 0 2 3 subR_32 = true := by
  decide +kernel

private theorem chkR_33 :
    checkTreeR 3 false 2 1 1 1 1 subR_33 = true := by
  decide +kernel

private theorem chkR_34 :
    checkTreeR 3 false 1 0 1 1 0 subR_34 = true := by
  decide +kernel

private theorem chkR_35 :
    checkTreeR 3 false 2 0 2 1 1 subR_35 = true := by
  decide +kernel

private theorem chkR_36 :
    checkTreeR 3 false 2 0 3 1 1 subR_36 = true := by
  decide +kernel

private theorem chkR_37 :
    checkTreeR 3 false 2 1 2 1 1 subR_37 = true := by
  decide +kernel

private theorem chkR_38 :
    checkTreeR 3 false 2 1 3 1 1 subR_38 = true := by
  decide +kernel

private theorem chkR_39 :
    checkTreeR 3 false 2 2 0 1 0 subR_39 = true := by
  decide +kernel

private theorem chkR_40 :
    checkTreeR 3 false 2 2 1 1 0 subR_40 = true := by
  decide +kernel

private theorem chkR_41 :
    checkTreeR 3 false 2 3 0 1 0 subR_41 = true := by
  decide +kernel

private theorem chkR_42 :
    checkTreeR 3 false 2 3 1 1 0 subR_42 = true := by
  decide +kernel

private theorem chkR_43 :
    checkTreeR 3 false 1 1 0 1 1 subR_43 = true := by
  decide +kernel

private theorem chkR_44 :
    checkTreeR 3 false 1 1 1 1 0 subR_44 = true := by
  decide +kernel

private theorem chkR_45 :
    checkTreeR 3 false 2 2 2 1 1 subR_45 = true := by
  decide +kernel

private theorem chkR_46 :
    checkTreeR 3 false 2 2 3 2 2 subR_46 = true := by
  decide +kernel

private theorem chkR_47 :
    checkTreeR 3 false 2 2 3 2 3 subR_47 = true := by
  decide +kernel

private theorem chkR_48 :
    checkTreeR 3 false 2 3 2 1 1 subR_48 = true := by
  decide +kernel

private theorem chkR_49 :
    checkTreeR 3 false 2 3 3 1 1 subR_49 = true := by
  decide +kernel

/-- Real-case certificate tree for chart `3` and sign `true`. -/
def certTreeR_3_p : CertTreeR :=
  (.splitUV
    (.splitT (.splitUV subR_0 subR_1 subR_2 subR_3) subR_4)
    (.splitT
      (.splitUV subR_5 subR_6 subR_7 (.splitT subR_8 subR_9))
      (.splitUV subR_10 subR_11 subR_12 subR_13))
    (.splitT (.splitUV (.splitT subR_14 subR_15) subR_16 subR_17 subR_18) subR_19)
    (.splitT subR_20 (.splitUV subR_21 subR_22 subR_23 subR_24)))

/-- Kernel verification of `certTreeR_3_p`. -/
theorem certR_3_p_valid :
    checkTreeR 3 true 0 0 0 0 0 certTreeR_3_p = true :=
  (checkTreeR_splitUV
    (checkTreeR_splitT (checkTreeR_splitUV chkR_0 chkR_1 chkR_2 chkR_3) chkR_4)
    (checkTreeR_splitT
      (checkTreeR_splitUV chkR_5 chkR_6 chkR_7 (checkTreeR_splitT chkR_8 chkR_9))
      (checkTreeR_splitUV chkR_10 chkR_11 chkR_12 chkR_13))
    (checkTreeR_splitT
      (checkTreeR_splitUV (checkTreeR_splitT chkR_14 chkR_15) chkR_16 chkR_17 chkR_18)
      chkR_19)
    (checkTreeR_splitT chkR_20 (checkTreeR_splitUV chkR_21 chkR_22 chkR_23 chkR_24)))

/-- Real-case certificate tree for chart `3` and sign `false`. -/
def certTreeR_3_m : CertTreeR :=
  (.splitUV
    (.splitT
      (.splitUV subR_25 subR_26 subR_27 subR_28)
      (.splitUV subR_29 subR_30 (.splitT subR_31 subR_32) subR_33))
    (.splitT subR_34 (.splitUV subR_35 subR_36 subR_37 subR_38))
    (.splitT (.splitUV subR_39 subR_40 subR_41 subR_42) subR_43)
    (.splitT subR_44 (.splitUV subR_45 (.splitT subR_46 subR_47) subR_48 subR_49)))

/-- Kernel verification of `certTreeR_3_m`. -/
theorem certR_3_m_valid :
    checkTreeR 3 false 0 0 0 0 0 certTreeR_3_m = true :=
  (checkTreeR_splitUV
    (checkTreeR_splitT
      (checkTreeR_splitUV chkR_25 chkR_26 chkR_27 chkR_28)
      (checkTreeR_splitUV chkR_29 chkR_30 (checkTreeR_splitT chkR_31 chkR_32) chkR_33))
    (checkTreeR_splitT chkR_34 (checkTreeR_splitUV chkR_35 chkR_36 chkR_37 chkR_38))
    (checkTreeR_splitT (checkTreeR_splitUV chkR_39 chkR_40 chkR_41 chkR_42) chkR_43)
    (checkTreeR_splitT
      chkR_44
      (checkTreeR_splitUV chkR_45 (checkTreeR_splitT chkR_46 chkR_47) chkR_48 chkR_49)))

end Papers.arxiv_2611_11577
