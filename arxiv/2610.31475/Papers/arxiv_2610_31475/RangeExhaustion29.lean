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
# Odd-Index Exhaustion on `[9392, 9558)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[9392, 9558)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_9392_9409 : checkRangeInc 9392 17 = true := by decide
private theorem checkInc_9409_9421 : checkRangeInc 9409 12 = true := by decide
private theorem checkInc_9421_9431 : checkRangeInc 9421 10 = true := by decide
private theorem checkInc_9431_9441 : checkRangeInc 9431 10 = true := by decide
private theorem checkInc_9441_9451 : checkRangeInc 9441 10 = true := by decide
private theorem checkInc_9451_9461 : checkRangeInc 9451 10 = true := by decide
private theorem checkInc_9461_9477 : checkRangeInc 9461 16 = true := by decide
private theorem checkInc_9477_9487 : checkRangeInc 9477 10 = true := by decide
private theorem checkInc_9487_9497 : checkRangeInc 9487 10 = true := by decide
private theorem checkInc_9497_9511 : checkRangeInc 9497 14 = true := by decide
private theorem checkInc_9511_9527 : checkRangeInc 9511 16 = true := by decide
private theorem checkInc_9527_9539 : checkRangeInc 9527 12 = true := by decide
private theorem checkInc_9539_9549 : checkRangeInc 9539 10 = true := by decide
private theorem checkInc_9549_9558 : checkRangeInc 9549 9 = true := by decide

/-- No odd integer `n ∈ [9392, 9558)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_9392_9558 {n : ℕ}
    (hlo : 9392 ≤ n) (hhi : n < 9558) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_9409 : n < 9409
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 9392) (by decide : 9392 + 17 ≤ 32768)
      checkInc_9392_9409 n hlo (by omega) hodd hndvd
  · have hlo : 9409 ≤ n := by omega
    by_cases hlt_9421 : n < 9421
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 9409) (by decide : 9409 + 12 ≤ 32768)
        checkInc_9409_9421 n hlo (by omega) hodd hndvd
    · have hlo : 9421 ≤ n := by omega
      by_cases hlt_9431 : n < 9431
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 9421) (by decide : 9421 + 10 ≤ 32768)
          checkInc_9421_9431 n hlo (by omega) hodd hndvd
      · have hlo : 9431 ≤ n := by omega
        by_cases hlt_9441 : n < 9441
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 9431) (by decide : 9431 + 10 ≤ 32768)
            checkInc_9431_9441 n hlo (by omega) hodd hndvd
        · have hlo : 9441 ≤ n := by omega
          by_cases hlt_9451 : n < 9451
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 9441) (by decide : 9441 + 10 ≤ 32768)
              checkInc_9441_9451 n hlo (by omega) hodd hndvd
          · have hlo : 9451 ≤ n := by omega
            by_cases hlt_9461 : n < 9461
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 9451) (by decide : 9451 + 10 ≤ 32768)
                checkInc_9451_9461 n hlo (by omega) hodd hndvd
            · have hlo : 9461 ≤ n := by omega
              by_cases hlt_9477 : n < 9477
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 9461) (by decide : 9461 + 16 ≤ 32768)
                  checkInc_9461_9477 n hlo (by omega) hodd hndvd
              · have hlo : 9477 ≤ n := by omega
                by_cases hlt_9487 : n < 9487
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 9477) (by decide : 9477 + 10 ≤ 32768)
                    checkInc_9477_9487 n hlo (by omega) hodd hndvd
                · have hlo : 9487 ≤ n := by omega
                  by_cases hlt_9497 : n < 9497
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 9487) (by decide : 9487 + 10 ≤ 32768)
                      checkInc_9487_9497 n hlo (by omega) hodd hndvd
                  · have hlo : 9497 ≤ n := by omega
                    by_cases hlt_9511 : n < 9511
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 9497) (by decide : 9497 + 14 ≤ 32768)
                        checkInc_9497_9511 n hlo (by omega) hodd hndvd
                    · have hlo : 9511 ≤ n := by omega
                      by_cases hlt_9527 : n < 9527
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 9511) (by decide : 9511 + 16 ≤ 32768)
                          checkInc_9511_9527 n hlo (by omega) hodd hndvd
                      · have hlo : 9527 ≤ n := by omega
                        by_cases hlt_9539 : n < 9539
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 9527) (by decide : 9527 + 12 ≤ 32768)
                            checkInc_9527_9539 n hlo (by omega) hodd hndvd
                        · have hlo : 9539 ≤ n := by omega
                          by_cases hlt_9549 : n < 9549
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 9539) (by decide : 9539 + 10 ≤ 32768)
                              checkInc_9539_9549 n hlo (by omega) hodd hndvd
                          · have hlo : 9549 ≤ n := by omega
                            exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 9549) (by decide : 9549 + 9 ≤ 32768)
                              checkInc_9549_9558 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
