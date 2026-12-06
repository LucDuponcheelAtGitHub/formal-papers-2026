module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William F. Klostermeyer, "Prime Nullspace
   Matrices and Even Dominating Sets", arXiv:2610.31475v3, https://arxiv.org/abs/2610.31475v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import Papers.arxiv_2610_31475.IncrementalVerify

/-!
# Odd-Index Exhaustion on `[8520, 8700)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[8520, 8700)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_8520_8533 : checkRangeInc 8520 13 = true := by decide
private theorem checkInc_8533_8549 : checkRangeInc 8533 16 = true := by decide
private theorem checkInc_8549_8563 : checkRangeInc 8549 14 = true := by decide
private theorem checkInc_8563_8577 : checkRangeInc 8563 14 = true := by decide
private theorem checkInc_8577_8591 : checkRangeInc 8577 14 = true := by decide
private theorem checkInc_8591_8603 : checkRangeInc 8591 12 = true := by decide
private theorem checkInc_8603_8621 : checkRangeInc 8603 18 = true := by decide
private theorem checkInc_8621_8637 : checkRangeInc 8621 16 = true := by decide
private theorem checkInc_8637_8657 : checkRangeInc 8637 20 = true := by decide
private theorem checkInc_8657_8669 : checkRangeInc 8657 12 = true := by decide
private theorem checkInc_8669_8683 : checkRangeInc 8669 14 = true := by decide
private theorem checkInc_8683_8699 : checkRangeInc 8683 16 = true := by decide
private theorem checkInc_8699_8700 : checkRangeInc 8699 1 = true := by decide

/-- No odd integer `n ∈ [8520, 8700)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_8520_8700 {n : ℕ}
    (hlo : 8520 ≤ n) (hhi : n < 8700) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_8533 : n < 8533
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 8520) (by decide : 8520 + 13 ≤ 32768)
      checkInc_8520_8533 n hlo (by omega) hodd hndvd
  · have hlo : 8533 ≤ n := by omega
    by_cases hlt_8549 : n < 8549
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 8533) (by decide : 8533 + 16 ≤ 32768)
        checkInc_8533_8549 n hlo (by omega) hodd hndvd
    · have hlo : 8549 ≤ n := by omega
      by_cases hlt_8563 : n < 8563
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 8549) (by decide : 8549 + 14 ≤ 32768)
          checkInc_8549_8563 n hlo (by omega) hodd hndvd
      · have hlo : 8563 ≤ n := by omega
        by_cases hlt_8577 : n < 8577
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 8563) (by decide : 8563 + 14 ≤ 32768)
            checkInc_8563_8577 n hlo (by omega) hodd hndvd
        · have hlo : 8577 ≤ n := by omega
          by_cases hlt_8591 : n < 8591
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 8577) (by decide : 8577 + 14 ≤ 32768)
              checkInc_8577_8591 n hlo (by omega) hodd hndvd
          · have hlo : 8591 ≤ n := by omega
            by_cases hlt_8603 : n < 8603
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 8591) (by decide : 8591 + 12 ≤ 32768)
                checkInc_8591_8603 n hlo (by omega) hodd hndvd
            · have hlo : 8603 ≤ n := by omega
              by_cases hlt_8621 : n < 8621
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 8603) (by decide : 8603 + 18 ≤ 32768)
                  checkInc_8603_8621 n hlo (by omega) hodd hndvd
              · have hlo : 8621 ≤ n := by omega
                by_cases hlt_8637 : n < 8637
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 8621) (by decide : 8621 + 16 ≤ 32768)
                    checkInc_8621_8637 n hlo (by omega) hodd hndvd
                · have hlo : 8637 ≤ n := by omega
                  by_cases hlt_8657 : n < 8657
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 8637) (by decide : 8637 + 20 ≤ 32768)
                      checkInc_8637_8657 n hlo (by omega) hodd hndvd
                  · have hlo : 8657 ≤ n := by omega
                    by_cases hlt_8669 : n < 8669
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 8657) (by decide : 8657 + 12 ≤ 32768)
                        checkInc_8657_8669 n hlo (by omega) hodd hndvd
                    · have hlo : 8669 ≤ n := by omega
                      by_cases hlt_8683 : n < 8683
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 8669) (by decide : 8669 + 14 ≤ 32768)
                          checkInc_8669_8683 n hlo (by omega) hodd hndvd
                      · have hlo : 8683 ≤ n := by omega
                        by_cases hlt_8699 : n < 8699
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 8683) (by decide : 8683 + 16 ≤ 32768)
                            checkInc_8683_8699 n hlo (by omega) hodd hndvd
                        · have hlo : 8699 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 8699) (by decide : 8699 + 1 ≤ 32768)
                            checkInc_8699_8700 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
