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
# Odd-Index Exhaustion on `[8332, 8520)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[8332, 8520)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_8332_8353 : checkRangeInc 8332 21 = true := by decide
private theorem checkInc_8353_8367 : checkRangeInc 8353 14 = true := by decide
private theorem checkInc_8367_8383 : checkRangeInc 8367 16 = true := by decide
private theorem checkInc_8383_8397 : checkRangeInc 8383 14 = true := by decide
private theorem checkInc_8397_8411 : checkRangeInc 8397 14 = true := by decide
private theorem checkInc_8411_8423 : checkRangeInc 8411 12 = true := by decide
private theorem checkInc_8423_8437 : checkRangeInc 8423 14 = true := by decide
private theorem checkInc_8437_8451 : checkRangeInc 8437 14 = true := by decide
private theorem checkInc_8451_8467 : checkRangeInc 8451 16 = true := by decide
private theorem checkInc_8467_8479 : checkRangeInc 8467 12 = true := by decide
private theorem checkInc_8479_8497 : checkRangeInc 8479 18 = true := by decide
private theorem checkInc_8497_8511 : checkRangeInc 8497 14 = true := by decide
private theorem checkInc_8511_8520 : checkRangeInc 8511 9 = true := by decide

/-- No odd integer `n ∈ [8332, 8520)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_8332_8520 {n : ℕ}
    (hlo : 8332 ≤ n) (hhi : n < 8520) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_8353 : n < 8353
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 8332) (by decide : 8332 + 21 ≤ 32768)
      checkInc_8332_8353 n hlo (by omega) hodd hndvd
  · have hlo : 8353 ≤ n := by omega
    by_cases hlt_8367 : n < 8367
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 8353) (by decide : 8353 + 14 ≤ 32768)
        checkInc_8353_8367 n hlo (by omega) hodd hndvd
    · have hlo : 8367 ≤ n := by omega
      by_cases hlt_8383 : n < 8383
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 8367) (by decide : 8367 + 16 ≤ 32768)
          checkInc_8367_8383 n hlo (by omega) hodd hndvd
      · have hlo : 8383 ≤ n := by omega
        by_cases hlt_8397 : n < 8397
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 8383) (by decide : 8383 + 14 ≤ 32768)
            checkInc_8383_8397 n hlo (by omega) hodd hndvd
        · have hlo : 8397 ≤ n := by omega
          by_cases hlt_8411 : n < 8411
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 8397) (by decide : 8397 + 14 ≤ 32768)
              checkInc_8397_8411 n hlo (by omega) hodd hndvd
          · have hlo : 8411 ≤ n := by omega
            by_cases hlt_8423 : n < 8423
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 8411) (by decide : 8411 + 12 ≤ 32768)
                checkInc_8411_8423 n hlo (by omega) hodd hndvd
            · have hlo : 8423 ≤ n := by omega
              by_cases hlt_8437 : n < 8437
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 8423) (by decide : 8423 + 14 ≤ 32768)
                  checkInc_8423_8437 n hlo (by omega) hodd hndvd
              · have hlo : 8437 ≤ n := by omega
                by_cases hlt_8451 : n < 8451
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 8437) (by decide : 8437 + 14 ≤ 32768)
                    checkInc_8437_8451 n hlo (by omega) hodd hndvd
                · have hlo : 8451 ≤ n := by omega
                  by_cases hlt_8467 : n < 8467
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 8451) (by decide : 8451 + 16 ≤ 32768)
                      checkInc_8451_8467 n hlo (by omega) hodd hndvd
                  · have hlo : 8467 ≤ n := by omega
                    by_cases hlt_8479 : n < 8479
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 8467) (by decide : 8467 + 12 ≤ 32768)
                        checkInc_8467_8479 n hlo (by omega) hodd hndvd
                    · have hlo : 8479 ≤ n := by omega
                      by_cases hlt_8497 : n < 8497
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 8479) (by decide : 8479 + 18 ≤ 32768)
                          checkInc_8479_8497 n hlo (by omega) hodd hndvd
                      · have hlo : 8497 ≤ n := by omega
                        by_cases hlt_8511 : n < 8511
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 8497) (by decide : 8497 + 14 ≤ 32768)
                            checkInc_8497_8511 n hlo (by omega) hodd hndvd
                        · have hlo : 8511 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 8511) (by decide : 8511 + 9 ≤ 32768)
                            checkInc_8511_8520 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
