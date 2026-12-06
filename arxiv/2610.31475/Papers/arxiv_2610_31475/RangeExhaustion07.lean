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
# Odd-Index Exhaustion on `[4424, 4762)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[4424, 4762)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_4424_4457 : checkRangeInc 4424 33 = true := by decide
private theorem checkInc_4457_4487 : checkRangeInc 4457 30 = true := by decide
private theorem checkInc_4487_4511 : checkRangeInc 4487 24 = true := by decide
private theorem checkInc_4511_4537 : checkRangeInc 4511 26 = true := by decide
private theorem checkInc_4537_4563 : checkRangeInc 4537 26 = true := by decide
private theorem checkInc_4563_4591 : checkRangeInc 4563 28 = true := by decide
private theorem checkInc_4591_4623 : checkRangeInc 4591 32 = true := by decide
private theorem checkInc_4623_4649 : checkRangeInc 4623 26 = true := by decide
private theorem checkInc_4649_4673 : checkRangeInc 4649 24 = true := by decide
private theorem checkInc_4673_4701 : checkRangeInc 4673 28 = true := by decide
private theorem checkInc_4701_4729 : checkRangeInc 4701 28 = true := by decide
private theorem checkInc_4729_4753 : checkRangeInc 4729 24 = true := by decide
private theorem checkInc_4753_4762 : checkRangeInc 4753 9 = true := by decide

/-- No odd integer `n ∈ [4424, 4762)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_4424_4762 {n : ℕ}
    (hlo : 4424 ≤ n) (hhi : n < 4762) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_4457 : n < 4457
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 4424) (by decide : 4424 + 33 ≤ 32768)
      checkInc_4424_4457 n hlo (by omega) hodd hndvd
  · have hlo : 4457 ≤ n := by omega
    by_cases hlt_4487 : n < 4487
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 4457) (by decide : 4457 + 30 ≤ 32768)
        checkInc_4457_4487 n hlo (by omega) hodd hndvd
    · have hlo : 4487 ≤ n := by omega
      by_cases hlt_4511 : n < 4511
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 4487) (by decide : 4487 + 24 ≤ 32768)
          checkInc_4487_4511 n hlo (by omega) hodd hndvd
      · have hlo : 4511 ≤ n := by omega
        by_cases hlt_4537 : n < 4537
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 4511) (by decide : 4511 + 26 ≤ 32768)
            checkInc_4511_4537 n hlo (by omega) hodd hndvd
        · have hlo : 4537 ≤ n := by omega
          by_cases hlt_4563 : n < 4563
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 4537) (by decide : 4537 + 26 ≤ 32768)
              checkInc_4537_4563 n hlo (by omega) hodd hndvd
          · have hlo : 4563 ≤ n := by omega
            by_cases hlt_4591 : n < 4591
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 4563) (by decide : 4563 + 28 ≤ 32768)
                checkInc_4563_4591 n hlo (by omega) hodd hndvd
            · have hlo : 4591 ≤ n := by omega
              by_cases hlt_4623 : n < 4623
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 4591) (by decide : 4591 + 32 ≤ 32768)
                  checkInc_4591_4623 n hlo (by omega) hodd hndvd
              · have hlo : 4623 ≤ n := by omega
                by_cases hlt_4649 : n < 4649
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 4623) (by decide : 4623 + 26 ≤ 32768)
                    checkInc_4623_4649 n hlo (by omega) hodd hndvd
                · have hlo : 4649 ≤ n := by omega
                  by_cases hlt_4673 : n < 4673
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 4649) (by decide : 4649 + 24 ≤ 32768)
                      checkInc_4649_4673 n hlo (by omega) hodd hndvd
                  · have hlo : 4673 ≤ n := by omega
                    by_cases hlt_4701 : n < 4701
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 4673) (by decide : 4673 + 28 ≤ 32768)
                        checkInc_4673_4701 n hlo (by omega) hodd hndvd
                    · have hlo : 4701 ≤ n := by omega
                      by_cases hlt_4729 : n < 4729
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 4701) (by decide : 4701 + 28 ≤ 32768)
                          checkInc_4701_4729 n hlo (by omega) hodd hndvd
                      · have hlo : 4729 ≤ n := by omega
                        by_cases hlt_4753 : n < 4753
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 4729) (by decide : 4729 + 24 ≤ 32768)
                            checkInc_4729_4753 n hlo (by omega) hodd hndvd
                        · have hlo : 4753 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 4753) (by decide : 4753 + 9 ≤ 32768)
                            checkInc_4753_4762 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
