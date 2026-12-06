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
# Odd-Index Exhaustion on `[6434, 6672)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[6434, 6672)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_6434_6453 : checkRangeInc 6434 19 = true := by decide
private theorem checkInc_6453_6469 : checkRangeInc 6453 16 = true := by decide
private theorem checkInc_6469_6491 : checkRangeInc 6469 22 = true := by decide
private theorem checkInc_6491_6509 : checkRangeInc 6491 18 = true := by decide
private theorem checkInc_6509_6527 : checkRangeInc 6509 18 = true := by decide
private theorem checkInc_6527_6543 : checkRangeInc 6527 16 = true := by decide
private theorem checkInc_6543_6559 : checkRangeInc 6543 16 = true := by decide
private theorem checkInc_6559_6577 : checkRangeInc 6559 18 = true := by decide
private theorem checkInc_6577_6593 : checkRangeInc 6577 16 = true := by decide
private theorem checkInc_6593_6611 : checkRangeInc 6593 18 = true := by decide
private theorem checkInc_6611_6629 : checkRangeInc 6611 18 = true := by decide
private theorem checkInc_6629_6651 : checkRangeInc 6629 22 = true := by decide
private theorem checkInc_6651_6667 : checkRangeInc 6651 16 = true := by decide
private theorem checkInc_6667_6672 : checkRangeInc 6667 5 = true := by decide

/-- No odd integer `n ∈ [6434, 6672)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_6434_6672 {n : ℕ}
    (hlo : 6434 ≤ n) (hhi : n < 6672) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_6453 : n < 6453
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 6434) (by decide : 6434 + 19 ≤ 32768)
      checkInc_6434_6453 n hlo (by omega) hodd hndvd
  · have hlo : 6453 ≤ n := by omega
    by_cases hlt_6469 : n < 6469
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 6453) (by decide : 6453 + 16 ≤ 32768)
        checkInc_6453_6469 n hlo (by omega) hodd hndvd
    · have hlo : 6469 ≤ n := by omega
      by_cases hlt_6491 : n < 6491
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 6469) (by decide : 6469 + 22 ≤ 32768)
          checkInc_6469_6491 n hlo (by omega) hodd hndvd
      · have hlo : 6491 ≤ n := by omega
        by_cases hlt_6509 : n < 6509
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 6491) (by decide : 6491 + 18 ≤ 32768)
            checkInc_6491_6509 n hlo (by omega) hodd hndvd
        · have hlo : 6509 ≤ n := by omega
          by_cases hlt_6527 : n < 6527
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 6509) (by decide : 6509 + 18 ≤ 32768)
              checkInc_6509_6527 n hlo (by omega) hodd hndvd
          · have hlo : 6527 ≤ n := by omega
            by_cases hlt_6543 : n < 6543
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 6527) (by decide : 6527 + 16 ≤ 32768)
                checkInc_6527_6543 n hlo (by omega) hodd hndvd
            · have hlo : 6543 ≤ n := by omega
              by_cases hlt_6559 : n < 6559
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 6543) (by decide : 6543 + 16 ≤ 32768)
                  checkInc_6543_6559 n hlo (by omega) hodd hndvd
              · have hlo : 6559 ≤ n := by omega
                by_cases hlt_6577 : n < 6577
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 6559) (by decide : 6559 + 18 ≤ 32768)
                    checkInc_6559_6577 n hlo (by omega) hodd hndvd
                · have hlo : 6577 ≤ n := by omega
                  by_cases hlt_6593 : n < 6593
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 6577) (by decide : 6577 + 16 ≤ 32768)
                      checkInc_6577_6593 n hlo (by omega) hodd hndvd
                  · have hlo : 6593 ≤ n := by omega
                    by_cases hlt_6611 : n < 6611
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 6593) (by decide : 6593 + 18 ≤ 32768)
                        checkInc_6593_6611 n hlo (by omega) hodd hndvd
                    · have hlo : 6611 ≤ n := by omega
                      by_cases hlt_6629 : n < 6629
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 6611) (by decide : 6611 + 18 ≤ 32768)
                          checkInc_6611_6629 n hlo (by omega) hodd hndvd
                      · have hlo : 6629 ≤ n := by omega
                        by_cases hlt_6651 : n < 6651
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 6629) (by decide : 6629 + 22 ≤ 32768)
                            checkInc_6629_6651 n hlo (by omega) hodd hndvd
                        · have hlo : 6651 ≤ n := by omega
                          by_cases hlt_6667 : n < 6667
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 6651) (by decide : 6651 + 16 ≤ 32768)
                              checkInc_6651_6667 n hlo (by omega) hodd hndvd
                          · have hlo : 6667 ≤ n := by omega
                            exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 6667) (by decide : 6667 + 5 ≤ 32768)
                              checkInc_6667_6672 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
