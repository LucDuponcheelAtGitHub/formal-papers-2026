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
# Odd-Index Exhaustion on `[9720, 9880)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[9720, 9880)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_9720_9731 : checkRangeInc 9720 11 = true := by decide
private theorem checkInc_9731_9743 : checkRangeInc 9731 12 = true := by decide
private theorem checkInc_9743_9757 : checkRangeInc 9743 14 = true := by decide
private theorem checkInc_9757_9767 : checkRangeInc 9757 10 = true := by decide
private theorem checkInc_9767_9777 : checkRangeInc 9767 10 = true := by decide
private theorem checkInc_9777_9789 : checkRangeInc 9777 12 = true := by decide
private theorem checkInc_9789_9799 : checkRangeInc 9789 10 = true := by decide
private theorem checkInc_9799_9813 : checkRangeInc 9799 14 = true := by decide
private theorem checkInc_9813_9823 : checkRangeInc 9813 10 = true := by decide
private theorem checkInc_9823_9839 : checkRangeInc 9823 16 = true := by decide
private theorem checkInc_9839_9851 : checkRangeInc 9839 12 = true := by decide
private theorem checkInc_9851_9861 : checkRangeInc 9851 10 = true := by decide
private theorem checkInc_9861_9873 : checkRangeInc 9861 12 = true := by decide
private theorem checkInc_9873_9880 : checkRangeInc 9873 7 = true := by decide

/-- No odd integer `n ∈ [9720, 9880)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_9720_9880 {n : ℕ}
    (hlo : 9720 ≤ n) (hhi : n < 9880) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_9731 : n < 9731
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 9720) (by decide : 9720 + 11 ≤ 32768)
      checkInc_9720_9731 n hlo (by omega) hodd hndvd
  · have hlo : 9731 ≤ n := by omega
    by_cases hlt_9743 : n < 9743
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 9731) (by decide : 9731 + 12 ≤ 32768)
        checkInc_9731_9743 n hlo (by omega) hodd hndvd
    · have hlo : 9743 ≤ n := by omega
      by_cases hlt_9757 : n < 9757
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 9743) (by decide : 9743 + 14 ≤ 32768)
          checkInc_9743_9757 n hlo (by omega) hodd hndvd
      · have hlo : 9757 ≤ n := by omega
        by_cases hlt_9767 : n < 9767
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 9757) (by decide : 9757 + 10 ≤ 32768)
            checkInc_9757_9767 n hlo (by omega) hodd hndvd
        · have hlo : 9767 ≤ n := by omega
          by_cases hlt_9777 : n < 9777
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 9767) (by decide : 9767 + 10 ≤ 32768)
              checkInc_9767_9777 n hlo (by omega) hodd hndvd
          · have hlo : 9777 ≤ n := by omega
            by_cases hlt_9789 : n < 9789
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 9777) (by decide : 9777 + 12 ≤ 32768)
                checkInc_9777_9789 n hlo (by omega) hodd hndvd
            · have hlo : 9789 ≤ n := by omega
              by_cases hlt_9799 : n < 9799
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 9789) (by decide : 9789 + 10 ≤ 32768)
                  checkInc_9789_9799 n hlo (by omega) hodd hndvd
              · have hlo : 9799 ≤ n := by omega
                by_cases hlt_9813 : n < 9813
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 9799) (by decide : 9799 + 14 ≤ 32768)
                    checkInc_9799_9813 n hlo (by omega) hodd hndvd
                · have hlo : 9813 ≤ n := by omega
                  by_cases hlt_9823 : n < 9823
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 9813) (by decide : 9813 + 10 ≤ 32768)
                      checkInc_9813_9823 n hlo (by omega) hodd hndvd
                  · have hlo : 9823 ≤ n := by omega
                    by_cases hlt_9839 : n < 9839
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 9823) (by decide : 9823 + 16 ≤ 32768)
                        checkInc_9823_9839 n hlo (by omega) hodd hndvd
                    · have hlo : 9839 ≤ n := by omega
                      by_cases hlt_9851 : n < 9851
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 9839) (by decide : 9839 + 12 ≤ 32768)
                          checkInc_9839_9851 n hlo (by omega) hodd hndvd
                      · have hlo : 9851 ≤ n := by omega
                        by_cases hlt_9861 : n < 9861
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 9851) (by decide : 9851 + 10 ≤ 32768)
                            checkInc_9851_9861 n hlo (by omega) hodd hndvd
                        · have hlo : 9861 ≤ n := by omega
                          by_cases hlt_9873 : n < 9873
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 9861) (by decide : 9861 + 12 ≤ 32768)
                              checkInc_9861_9873 n hlo (by omega) hodd hndvd
                          · have hlo : 9873 ≤ n := by omega
                            exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 9873) (by decide : 9873 + 7 ≤ 32768)
                              checkInc_9873_9880 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
