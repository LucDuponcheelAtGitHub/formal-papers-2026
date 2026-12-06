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
# Odd-Index Exhaustion on `[6902, 7128)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[6902, 7128)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_6902_6923 : checkRangeInc 6902 21 = true := by decide
private theorem checkInc_6923_6941 : checkRangeInc 6923 18 = true := by decide
private theorem checkInc_6941_6959 : checkRangeInc 6941 18 = true := by decide
private theorem checkInc_6959_6977 : checkRangeInc 6959 18 = true := by decide
private theorem checkInc_6977_6997 : checkRangeInc 6977 20 = true := by decide
private theorem checkInc_6997_7013 : checkRangeInc 6997 16 = true := by decide
private theorem checkInc_7013_7033 : checkRangeInc 7013 20 = true := by decide
private theorem checkInc_7033_7051 : checkRangeInc 7033 18 = true := by decide
private theorem checkInc_7051_7067 : checkRangeInc 7051 16 = true := by decide
private theorem checkInc_7067_7081 : checkRangeInc 7067 14 = true := by decide
private theorem checkInc_7081_7101 : checkRangeInc 7081 20 = true := by decide
private theorem checkInc_7101_7117 : checkRangeInc 7101 16 = true := by decide
private theorem checkInc_7117_7128 : checkRangeInc 7117 11 = true := by decide

/-- No odd integer `n ∈ [6902, 7128)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_6902_7128 {n : ℕ}
    (hlo : 6902 ≤ n) (hhi : n < 7128) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_6923 : n < 6923
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 6902) (by decide : 6902 + 21 ≤ 32768)
      checkInc_6902_6923 n hlo (by omega) hodd hndvd
  · have hlo : 6923 ≤ n := by omega
    by_cases hlt_6941 : n < 6941
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 6923) (by decide : 6923 + 18 ≤ 32768)
        checkInc_6923_6941 n hlo (by omega) hodd hndvd
    · have hlo : 6941 ≤ n := by omega
      by_cases hlt_6959 : n < 6959
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 6941) (by decide : 6941 + 18 ≤ 32768)
          checkInc_6941_6959 n hlo (by omega) hodd hndvd
      · have hlo : 6959 ≤ n := by omega
        by_cases hlt_6977 : n < 6977
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 6959) (by decide : 6959 + 18 ≤ 32768)
            checkInc_6959_6977 n hlo (by omega) hodd hndvd
        · have hlo : 6977 ≤ n := by omega
          by_cases hlt_6997 : n < 6997
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 6977) (by decide : 6977 + 20 ≤ 32768)
              checkInc_6977_6997 n hlo (by omega) hodd hndvd
          · have hlo : 6997 ≤ n := by omega
            by_cases hlt_7013 : n < 7013
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 6997) (by decide : 6997 + 16 ≤ 32768)
                checkInc_6997_7013 n hlo (by omega) hodd hndvd
            · have hlo : 7013 ≤ n := by omega
              by_cases hlt_7033 : n < 7033
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 7013) (by decide : 7013 + 20 ≤ 32768)
                  checkInc_7013_7033 n hlo (by omega) hodd hndvd
              · have hlo : 7033 ≤ n := by omega
                by_cases hlt_7051 : n < 7051
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 7033) (by decide : 7033 + 18 ≤ 32768)
                    checkInc_7033_7051 n hlo (by omega) hodd hndvd
                · have hlo : 7051 ≤ n := by omega
                  by_cases hlt_7067 : n < 7067
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 7051) (by decide : 7051 + 16 ≤ 32768)
                      checkInc_7051_7067 n hlo (by omega) hodd hndvd
                  · have hlo : 7067 ≤ n := by omega
                    by_cases hlt_7081 : n < 7081
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 7067) (by decide : 7067 + 14 ≤ 32768)
                        checkInc_7067_7081 n hlo (by omega) hodd hndvd
                    · have hlo : 7081 ≤ n := by omega
                      by_cases hlt_7101 : n < 7101
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 7081) (by decide : 7081 + 20 ≤ 32768)
                          checkInc_7081_7101 n hlo (by omega) hodd hndvd
                      · have hlo : 7101 ≤ n := by omega
                        by_cases hlt_7117 : n < 7117
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 7101) (by decide : 7101 + 16 ≤ 32768)
                            checkInc_7101_7117 n hlo (by omega) hodd hndvd
                        · have hlo : 7117 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 7117) (by decide : 7117 + 11 ≤ 32768)
                            checkInc_7117_7128 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
