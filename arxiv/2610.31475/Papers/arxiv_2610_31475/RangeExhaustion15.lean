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
# Odd-Index Exhaustion on `[6672, 6902)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[6672, 6902)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_6672_6691 : checkRangeInc 6672 19 = true := by decide
private theorem checkInc_6691_6709 : checkRangeInc 6691 18 = true := by decide
private theorem checkInc_6709_6723 : checkRangeInc 6709 14 = true := by decide
private theorem checkInc_6723_6747 : checkRangeInc 6723 24 = true := by decide
private theorem checkInc_6747_6763 : checkRangeInc 6747 16 = true := by decide
private theorem checkInc_6763_6779 : checkRangeInc 6763 16 = true := by decide
private theorem checkInc_6779_6799 : checkRangeInc 6779 20 = true := by decide
private theorem checkInc_6799_6813 : checkRangeInc 6799 14 = true := by decide
private theorem checkInc_6813_6833 : checkRangeInc 6813 20 = true := by decide
private theorem checkInc_6833_6853 : checkRangeInc 6833 20 = true := by decide
private theorem checkInc_6853_6871 : checkRangeInc 6853 18 = true := by decide
private theorem checkInc_6871_6887 : checkRangeInc 6871 16 = true := by decide
private theorem checkInc_6887_6902 : checkRangeInc 6887 15 = true := by decide

/-- No odd integer `n ∈ [6672, 6902)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_6672_6902 {n : ℕ}
    (hlo : 6672 ≤ n) (hhi : n < 6902) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_6691 : n < 6691
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 6672) (by decide : 6672 + 19 ≤ 32768)
      checkInc_6672_6691 n hlo (by omega) hodd hndvd
  · have hlo : 6691 ≤ n := by omega
    by_cases hlt_6709 : n < 6709
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 6691) (by decide : 6691 + 18 ≤ 32768)
        checkInc_6691_6709 n hlo (by omega) hodd hndvd
    · have hlo : 6709 ≤ n := by omega
      by_cases hlt_6723 : n < 6723
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 6709) (by decide : 6709 + 14 ≤ 32768)
          checkInc_6709_6723 n hlo (by omega) hodd hndvd
      · have hlo : 6723 ≤ n := by omega
        by_cases hlt_6747 : n < 6747
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 6723) (by decide : 6723 + 24 ≤ 32768)
            checkInc_6723_6747 n hlo (by omega) hodd hndvd
        · have hlo : 6747 ≤ n := by omega
          by_cases hlt_6763 : n < 6763
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 6747) (by decide : 6747 + 16 ≤ 32768)
              checkInc_6747_6763 n hlo (by omega) hodd hndvd
          · have hlo : 6763 ≤ n := by omega
            by_cases hlt_6779 : n < 6779
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 6763) (by decide : 6763 + 16 ≤ 32768)
                checkInc_6763_6779 n hlo (by omega) hodd hndvd
            · have hlo : 6779 ≤ n := by omega
              by_cases hlt_6799 : n < 6799
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 6779) (by decide : 6779 + 20 ≤ 32768)
                  checkInc_6779_6799 n hlo (by omega) hodd hndvd
              · have hlo : 6799 ≤ n := by omega
                by_cases hlt_6813 : n < 6813
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 6799) (by decide : 6799 + 14 ≤ 32768)
                    checkInc_6799_6813 n hlo (by omega) hodd hndvd
                · have hlo : 6813 ≤ n := by omega
                  by_cases hlt_6833 : n < 6833
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 6813) (by decide : 6813 + 20 ≤ 32768)
                      checkInc_6813_6833 n hlo (by omega) hodd hndvd
                  · have hlo : 6833 ≤ n := by omega
                    by_cases hlt_6853 : n < 6853
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 6833) (by decide : 6833 + 20 ≤ 32768)
                        checkInc_6833_6853 n hlo (by omega) hodd hndvd
                    · have hlo : 6853 ≤ n := by omega
                      by_cases hlt_6871 : n < 6871
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 6853) (by decide : 6853 + 18 ≤ 32768)
                          checkInc_6853_6871 n hlo (by omega) hodd hndvd
                      · have hlo : 6871 ≤ n := by omega
                        by_cases hlt_6887 : n < 6887
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 6871) (by decide : 6871 + 16 ≤ 32768)
                            checkInc_6871_6887 n hlo (by omega) hodd hndvd
                        · have hlo : 6887 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 6887) (by decide : 6887 + 15 ≤ 32768)
                            checkInc_6887_6902 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
