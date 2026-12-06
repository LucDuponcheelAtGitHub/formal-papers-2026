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
# Odd-Index Exhaustion on `[3668, 4070)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[3668, 4070)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_3668_3703 : checkRangeInc 3668 35 = true := by decide
private theorem checkInc_3703_3743 : checkRangeInc 3703 40 = true := by decide
private theorem checkInc_3743_3777 : checkRangeInc 3743 34 = true := by decide
private theorem checkInc_3777_3807 : checkRangeInc 3777 30 = true := by decide
private theorem checkInc_3807_3837 : checkRangeInc 3807 30 = true := by decide
private theorem checkInc_3837_3871 : checkRangeInc 3837 34 = true := by decide
private theorem checkInc_3871_3901 : checkRangeInc 3871 30 = true := by decide
private theorem checkInc_3901_3931 : checkRangeInc 3901 30 = true := by decide
private theorem checkInc_3931_3967 : checkRangeInc 3931 36 = true := by decide
private theorem checkInc_3967_4001 : checkRangeInc 3967 34 = true := by decide
private theorem checkInc_4001_4031 : checkRangeInc 4001 30 = true := by decide
private theorem checkInc_4031_4067 : checkRangeInc 4031 36 = true := by decide
private theorem checkInc_4067_4070 : checkRangeInc 4067 3 = true := by decide

/-- No odd integer `n ∈ [3668, 4070)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_3668_4070 {n : ℕ}
    (hlo : 3668 ≤ n) (hhi : n < 4070) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_3703 : n < 3703
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3668) (by decide : 3668 + 35 ≤ 32768)
      checkInc_3668_3703 n hlo (by omega) hodd hndvd
  · have hlo : 3703 ≤ n := by omega
    by_cases hlt_3743 : n < 3743
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 3703) (by decide : 3703 + 40 ≤ 32768)
        checkInc_3703_3743 n hlo (by omega) hodd hndvd
    · have hlo : 3743 ≤ n := by omega
      by_cases hlt_3777 : n < 3777
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 3743) (by decide : 3743 + 34 ≤ 32768)
          checkInc_3743_3777 n hlo (by omega) hodd hndvd
      · have hlo : 3777 ≤ n := by omega
        by_cases hlt_3807 : n < 3807
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 3777) (by decide : 3777 + 30 ≤ 32768)
            checkInc_3777_3807 n hlo (by omega) hodd hndvd
        · have hlo : 3807 ≤ n := by omega
          by_cases hlt_3837 : n < 3837
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 3807) (by decide : 3807 + 30 ≤ 32768)
              checkInc_3807_3837 n hlo (by omega) hodd hndvd
          · have hlo : 3837 ≤ n := by omega
            by_cases hlt_3871 : n < 3871
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 3837) (by decide : 3837 + 34 ≤ 32768)
                checkInc_3837_3871 n hlo (by omega) hodd hndvd
            · have hlo : 3871 ≤ n := by omega
              by_cases hlt_3901 : n < 3901
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 3871) (by decide : 3871 + 30 ≤ 32768)
                  checkInc_3871_3901 n hlo (by omega) hodd hndvd
              · have hlo : 3901 ≤ n := by omega
                by_cases hlt_3931 : n < 3931
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 3901) (by decide : 3901 + 30 ≤ 32768)
                    checkInc_3901_3931 n hlo (by omega) hodd hndvd
                · have hlo : 3931 ≤ n := by omega
                  by_cases hlt_3967 : n < 3967
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 3931) (by decide : 3931 + 36 ≤ 32768)
                      checkInc_3931_3967 n hlo (by omega) hodd hndvd
                  · have hlo : 3967 ≤ n := by omega
                    by_cases hlt_4001 : n < 4001
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 3967) (by decide : 3967 + 34 ≤ 32768)
                        checkInc_3967_4001 n hlo (by omega) hodd hndvd
                    · have hlo : 4001 ≤ n := by omega
                      by_cases hlt_4031 : n < 4031
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 4001) (by decide : 4001 + 30 ≤ 32768)
                          checkInc_4001_4031 n hlo (by omega) hodd hndvd
                      · have hlo : 4031 ≤ n := by omega
                        by_cases hlt_4067 : n < 4067
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 4031) (by decide : 4031 + 36 ≤ 32768)
                            checkInc_4031_4067 n hlo (by omega) hodd hndvd
                        · have hlo : 4067 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 4067) (by decide : 4067 + 3 ≤ 32768)
                            checkInc_4067_4070 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
