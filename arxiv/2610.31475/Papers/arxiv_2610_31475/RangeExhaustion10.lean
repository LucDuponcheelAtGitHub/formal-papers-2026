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
# Odd-Index Exhaustion on `[5382, 5670)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[5382, 5670)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_5382_5409 : checkRangeInc 5382 27 = true := by decide
private theorem checkInc_5409_5431 : checkRangeInc 5409 22 = true := by decide
private theorem checkInc_5431_5451 : checkRangeInc 5431 20 = true := by decide
private theorem checkInc_5451_5477 : checkRangeInc 5451 26 = true := by decide
private theorem checkInc_5477_5503 : checkRangeInc 5477 26 = true := by decide
private theorem checkInc_5503_5527 : checkRangeInc 5503 24 = true := by decide
private theorem checkInc_5527_5551 : checkRangeInc 5527 24 = true := by decide
private theorem checkInc_5551_5573 : checkRangeInc 5551 22 = true := by decide
private theorem checkInc_5573_5599 : checkRangeInc 5573 26 = true := by decide
private theorem checkInc_5599_5629 : checkRangeInc 5599 30 = true := by decide
private theorem checkInc_5629_5649 : checkRangeInc 5629 20 = true := by decide
private theorem checkInc_5649_5669 : checkRangeInc 5649 20 = true := by decide
private theorem checkInc_5669_5670 : checkRangeInc 5669 1 = true := by decide

/-- No odd integer `n ∈ [5382, 5670)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_5382_5670 {n : ℕ}
    (hlo : 5382 ≤ n) (hhi : n < 5670) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_5409 : n < 5409
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 5382) (by decide : 5382 + 27 ≤ 32768)
      checkInc_5382_5409 n hlo (by omega) hodd hndvd
  · have hlo : 5409 ≤ n := by omega
    by_cases hlt_5431 : n < 5431
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 5409) (by decide : 5409 + 22 ≤ 32768)
        checkInc_5409_5431 n hlo (by omega) hodd hndvd
    · have hlo : 5431 ≤ n := by omega
      by_cases hlt_5451 : n < 5451
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 5431) (by decide : 5431 + 20 ≤ 32768)
          checkInc_5431_5451 n hlo (by omega) hodd hndvd
      · have hlo : 5451 ≤ n := by omega
        by_cases hlt_5477 : n < 5477
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 5451) (by decide : 5451 + 26 ≤ 32768)
            checkInc_5451_5477 n hlo (by omega) hodd hndvd
        · have hlo : 5477 ≤ n := by omega
          by_cases hlt_5503 : n < 5503
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 5477) (by decide : 5477 + 26 ≤ 32768)
              checkInc_5477_5503 n hlo (by omega) hodd hndvd
          · have hlo : 5503 ≤ n := by omega
            by_cases hlt_5527 : n < 5527
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 5503) (by decide : 5503 + 24 ≤ 32768)
                checkInc_5503_5527 n hlo (by omega) hodd hndvd
            · have hlo : 5527 ≤ n := by omega
              by_cases hlt_5551 : n < 5551
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 5527) (by decide : 5527 + 24 ≤ 32768)
                  checkInc_5527_5551 n hlo (by omega) hodd hndvd
              · have hlo : 5551 ≤ n := by omega
                by_cases hlt_5573 : n < 5573
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 5551) (by decide : 5551 + 22 ≤ 32768)
                    checkInc_5551_5573 n hlo (by omega) hodd hndvd
                · have hlo : 5573 ≤ n := by omega
                  by_cases hlt_5599 : n < 5599
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 5573) (by decide : 5573 + 26 ≤ 32768)
                      checkInc_5573_5599 n hlo (by omega) hodd hndvd
                  · have hlo : 5599 ≤ n := by omega
                    by_cases hlt_5629 : n < 5629
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 5599) (by decide : 5599 + 30 ≤ 32768)
                        checkInc_5599_5629 n hlo (by omega) hodd hndvd
                    · have hlo : 5629 ≤ n := by omega
                      by_cases hlt_5649 : n < 5649
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 5629) (by decide : 5629 + 20 ≤ 32768)
                          checkInc_5629_5649 n hlo (by omega) hodd hndvd
                      · have hlo : 5649 ≤ n := by omega
                        by_cases hlt_5669 : n < 5669
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 5649) (by decide : 5649 + 20 ≤ 32768)
                            checkInc_5649_5669 n hlo (by omega) hodd hndvd
                        · have hlo : 5669 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 5669) (by decide : 5669 + 1 ≤ 32768)
                            checkInc_5669_5670 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
