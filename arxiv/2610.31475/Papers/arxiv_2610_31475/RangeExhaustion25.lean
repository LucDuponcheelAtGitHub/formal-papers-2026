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
# Odd-Index Exhaustion on `[8700, 8872)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[8700, 8872)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_8700_8717 : checkRangeInc 8700 17 = true := by decide
private theorem checkInc_8717_8731 : checkRangeInc 8717 14 = true := by decide
private theorem checkInc_8731_8743 : checkRangeInc 8731 12 = true := by decide
private theorem checkInc_8743_8759 : checkRangeInc 8743 16 = true := by decide
private theorem checkInc_8759_8777 : checkRangeInc 8759 18 = true := by decide
private theorem checkInc_8777_8791 : checkRangeInc 8777 14 = true := by decide
private theorem checkInc_8791_8803 : checkRangeInc 8791 12 = true := by decide
private theorem checkInc_8803_8819 : checkRangeInc 8803 16 = true := by decide
private theorem checkInc_8819_8833 : checkRangeInc 8819 14 = true := by decide
private theorem checkInc_8833_8847 : checkRangeInc 8833 14 = true := by decide
private theorem checkInc_8847_8861 : checkRangeInc 8847 14 = true := by decide
private theorem checkInc_8861_8872 : checkRangeInc 8861 11 = true := by decide

/-- No odd integer `n ∈ [8700, 8872)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_8700_8872 {n : ℕ}
    (hlo : 8700 ≤ n) (hhi : n < 8872) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_8717 : n < 8717
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 8700) (by decide : 8700 + 17 ≤ 32768)
      checkInc_8700_8717 n hlo (by omega) hodd hndvd
  · have hlo : 8717 ≤ n := by omega
    by_cases hlt_8731 : n < 8731
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 8717) (by decide : 8717 + 14 ≤ 32768)
        checkInc_8717_8731 n hlo (by omega) hodd hndvd
    · have hlo : 8731 ≤ n := by omega
      by_cases hlt_8743 : n < 8743
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 8731) (by decide : 8731 + 12 ≤ 32768)
          checkInc_8731_8743 n hlo (by omega) hodd hndvd
      · have hlo : 8743 ≤ n := by omega
        by_cases hlt_8759 : n < 8759
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 8743) (by decide : 8743 + 16 ≤ 32768)
            checkInc_8743_8759 n hlo (by omega) hodd hndvd
        · have hlo : 8759 ≤ n := by omega
          by_cases hlt_8777 : n < 8777
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 8759) (by decide : 8759 + 18 ≤ 32768)
              checkInc_8759_8777 n hlo (by omega) hodd hndvd
          · have hlo : 8777 ≤ n := by omega
            by_cases hlt_8791 : n < 8791
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 8777) (by decide : 8777 + 14 ≤ 32768)
                checkInc_8777_8791 n hlo (by omega) hodd hndvd
            · have hlo : 8791 ≤ n := by omega
              by_cases hlt_8803 : n < 8803
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 8791) (by decide : 8791 + 12 ≤ 32768)
                  checkInc_8791_8803 n hlo (by omega) hodd hndvd
              · have hlo : 8803 ≤ n := by omega
                by_cases hlt_8819 : n < 8819
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 8803) (by decide : 8803 + 16 ≤ 32768)
                    checkInc_8803_8819 n hlo (by omega) hodd hndvd
                · have hlo : 8819 ≤ n := by omega
                  by_cases hlt_8833 : n < 8833
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 8819) (by decide : 8819 + 14 ≤ 32768)
                      checkInc_8819_8833 n hlo (by omega) hodd hndvd
                  · have hlo : 8833 ≤ n := by omega
                    by_cases hlt_8847 : n < 8847
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 8833) (by decide : 8833 + 14 ≤ 32768)
                        checkInc_8833_8847 n hlo (by omega) hodd hndvd
                    · have hlo : 8847 ≤ n := by omega
                      by_cases hlt_8861 : n < 8861
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 8847) (by decide : 8847 + 14 ≤ 32768)
                          checkInc_8847_8861 n hlo (by omega) hodd hndvd
                      · have hlo : 8861 ≤ n := by omega
                        exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 8861) (by decide : 8861 + 11 ≤ 32768)
                          checkInc_8861_8872 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
