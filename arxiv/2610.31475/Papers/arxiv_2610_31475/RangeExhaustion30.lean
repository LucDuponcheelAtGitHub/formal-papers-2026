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
# Odd-Index Exhaustion on `[9558, 9720)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[9558, 9720)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_9558_9569 : checkRangeInc 9558 11 = true := by decide
private theorem checkInc_9569_9583 : checkRangeInc 9569 14 = true := by decide
private theorem checkInc_9583_9593 : checkRangeInc 9583 10 = true := by decide
private theorem checkInc_9593_9607 : checkRangeInc 9593 14 = true := by decide
private theorem checkInc_9607_9617 : checkRangeInc 9607 10 = true := by decide
private theorem checkInc_9617_9627 : checkRangeInc 9617 10 = true := by decide
private theorem checkInc_9627_9637 : checkRangeInc 9627 10 = true := by decide
private theorem checkInc_9637_9651 : checkRangeInc 9637 14 = true := by decide
private theorem checkInc_9651_9661 : checkRangeInc 9651 10 = true := by decide
private theorem checkInc_9661_9677 : checkRangeInc 9661 16 = true := by decide
private theorem checkInc_9677_9687 : checkRangeInc 9677 10 = true := by decide
private theorem checkInc_9687_9697 : checkRangeInc 9687 10 = true := by decide
private theorem checkInc_9697_9713 : checkRangeInc 9697 16 = true := by decide
private theorem checkInc_9713_9720 : checkRangeInc 9713 7 = true := by decide

/-- No odd integer `n ∈ [9558, 9720)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_9558_9720 {n : ℕ}
    (hlo : 9558 ≤ n) (hhi : n < 9720) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_9569 : n < 9569
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 9558) (by decide : 9558 + 11 ≤ 32768)
      checkInc_9558_9569 n hlo (by omega) hodd hndvd
  · have hlo : 9569 ≤ n := by omega
    by_cases hlt_9583 : n < 9583
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 9569) (by decide : 9569 + 14 ≤ 32768)
        checkInc_9569_9583 n hlo (by omega) hodd hndvd
    · have hlo : 9583 ≤ n := by omega
      by_cases hlt_9593 : n < 9593
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 9583) (by decide : 9583 + 10 ≤ 32768)
          checkInc_9583_9593 n hlo (by omega) hodd hndvd
      · have hlo : 9593 ≤ n := by omega
        by_cases hlt_9607 : n < 9607
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 9593) (by decide : 9593 + 14 ≤ 32768)
            checkInc_9593_9607 n hlo (by omega) hodd hndvd
        · have hlo : 9607 ≤ n := by omega
          by_cases hlt_9617 : n < 9617
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 9607) (by decide : 9607 + 10 ≤ 32768)
              checkInc_9607_9617 n hlo (by omega) hodd hndvd
          · have hlo : 9617 ≤ n := by omega
            by_cases hlt_9627 : n < 9627
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 9617) (by decide : 9617 + 10 ≤ 32768)
                checkInc_9617_9627 n hlo (by omega) hodd hndvd
            · have hlo : 9627 ≤ n := by omega
              by_cases hlt_9637 : n < 9637
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 9627) (by decide : 9627 + 10 ≤ 32768)
                  checkInc_9627_9637 n hlo (by omega) hodd hndvd
              · have hlo : 9637 ≤ n := by omega
                by_cases hlt_9651 : n < 9651
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 9637) (by decide : 9637 + 14 ≤ 32768)
                    checkInc_9637_9651 n hlo (by omega) hodd hndvd
                · have hlo : 9651 ≤ n := by omega
                  by_cases hlt_9661 : n < 9661
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 9651) (by decide : 9651 + 10 ≤ 32768)
                      checkInc_9651_9661 n hlo (by omega) hodd hndvd
                  · have hlo : 9661 ≤ n := by omega
                    by_cases hlt_9677 : n < 9677
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 9661) (by decide : 9661 + 16 ≤ 32768)
                        checkInc_9661_9677 n hlo (by omega) hodd hndvd
                    · have hlo : 9677 ≤ n := by omega
                      by_cases hlt_9687 : n < 9687
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 9677) (by decide : 9677 + 10 ≤ 32768)
                          checkInc_9677_9687 n hlo (by omega) hodd hndvd
                      · have hlo : 9687 ≤ n := by omega
                        by_cases hlt_9697 : n < 9697
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 9687) (by decide : 9687 + 10 ≤ 32768)
                            checkInc_9687_9697 n hlo (by omega) hodd hndvd
                        · have hlo : 9697 ≤ n := by omega
                          by_cases hlt_9713 : n < 9713
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 9697) (by decide : 9697 + 16 ≤ 32768)
                              checkInc_9697_9713 n hlo (by omega) hodd hndvd
                          · have hlo : 9713 ≤ n := by omega
                            exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 9713) (by decide : 9713 + 7 ≤ 32768)
                              checkInc_9713_9720 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
