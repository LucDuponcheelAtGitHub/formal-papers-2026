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
# Odd-Index Exhaustion on `[7332, 7550)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[7332, 7550)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_7332_7351 : checkRangeInc 7332 19 = true := by decide
private theorem checkInc_7351_7377 : checkRangeInc 7351 26 = true := by decide
private theorem checkInc_7377_7391 : checkRangeInc 7377 14 = true := by decide
private theorem checkInc_7391_7407 : checkRangeInc 7391 16 = true := by decide
private theorem checkInc_7407_7423 : checkRangeInc 7407 16 = true := by decide
private theorem checkInc_7423_7441 : checkRangeInc 7423 18 = true := by decide
private theorem checkInc_7441_7459 : checkRangeInc 7441 18 = true := by decide
private theorem checkInc_7459_7479 : checkRangeInc 7459 20 = true := by decide
private theorem checkInc_7479_7501 : checkRangeInc 7479 22 = true := by decide
private theorem checkInc_7501_7517 : checkRangeInc 7501 16 = true := by decide
private theorem checkInc_7517_7529 : checkRangeInc 7517 12 = true := by decide
private theorem checkInc_7529_7547 : checkRangeInc 7529 18 = true := by decide
private theorem checkInc_7547_7550 : checkRangeInc 7547 3 = true := by decide

/-- No odd integer `n ∈ [7332, 7550)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_7332_7550 {n : ℕ}
    (hlo : 7332 ≤ n) (hhi : n < 7550) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_7351 : n < 7351
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 7332) (by decide : 7332 + 19 ≤ 32768)
      checkInc_7332_7351 n hlo (by omega) hodd hndvd
  · have hlo : 7351 ≤ n := by omega
    by_cases hlt_7377 : n < 7377
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 7351) (by decide : 7351 + 26 ≤ 32768)
        checkInc_7351_7377 n hlo (by omega) hodd hndvd
    · have hlo : 7377 ≤ n := by omega
      by_cases hlt_7391 : n < 7391
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 7377) (by decide : 7377 + 14 ≤ 32768)
          checkInc_7377_7391 n hlo (by omega) hodd hndvd
      · have hlo : 7391 ≤ n := by omega
        by_cases hlt_7407 : n < 7407
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 7391) (by decide : 7391 + 16 ≤ 32768)
            checkInc_7391_7407 n hlo (by omega) hodd hndvd
        · have hlo : 7407 ≤ n := by omega
          by_cases hlt_7423 : n < 7423
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 7407) (by decide : 7407 + 16 ≤ 32768)
              checkInc_7407_7423 n hlo (by omega) hodd hndvd
          · have hlo : 7423 ≤ n := by omega
            by_cases hlt_7441 : n < 7441
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 7423) (by decide : 7423 + 18 ≤ 32768)
                checkInc_7423_7441 n hlo (by omega) hodd hndvd
            · have hlo : 7441 ≤ n := by omega
              by_cases hlt_7459 : n < 7459
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 7441) (by decide : 7441 + 18 ≤ 32768)
                  checkInc_7441_7459 n hlo (by omega) hodd hndvd
              · have hlo : 7459 ≤ n := by omega
                by_cases hlt_7479 : n < 7479
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 7459) (by decide : 7459 + 20 ≤ 32768)
                    checkInc_7459_7479 n hlo (by omega) hodd hndvd
                · have hlo : 7479 ≤ n := by omega
                  by_cases hlt_7501 : n < 7501
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 7479) (by decide : 7479 + 22 ≤ 32768)
                      checkInc_7479_7501 n hlo (by omega) hodd hndvd
                  · have hlo : 7501 ≤ n := by omega
                    by_cases hlt_7517 : n < 7517
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 7501) (by decide : 7501 + 16 ≤ 32768)
                        checkInc_7501_7517 n hlo (by omega) hodd hndvd
                    · have hlo : 7517 ≤ n := by omega
                      by_cases hlt_7529 : n < 7529
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 7517) (by decide : 7517 + 12 ≤ 32768)
                          checkInc_7517_7529 n hlo (by omega) hodd hndvd
                      · have hlo : 7529 ≤ n := by omega
                        by_cases hlt_7547 : n < 7547
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 7529) (by decide : 7529 + 18 ≤ 32768)
                            checkInc_7529_7547 n hlo (by omega) hodd hndvd
                        · have hlo : 7547 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 7547) (by decide : 7547 + 3 ≤ 32768)
                            checkInc_7547_7550 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
