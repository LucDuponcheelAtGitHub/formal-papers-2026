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
# Odd-Index Exhaustion on `[5930, 6190)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[5930, 6190)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_5930_5951 : checkRangeInc 5930 21 = true := by decide
private theorem checkInc_5951_5977 : checkRangeInc 5951 26 = true := by decide
private theorem checkInc_5977_5997 : checkRangeInc 5977 20 = true := by decide
private theorem checkInc_5997_6017 : checkRangeInc 5997 20 = true := by decide
private theorem checkInc_6017_6033 : checkRangeInc 6017 16 = true := by decide
private theorem checkInc_6033_6053 : checkRangeInc 6033 20 = true := by decide
private theorem checkInc_6053_6077 : checkRangeInc 6053 24 = true := by decide
private theorem checkInc_6077_6093 : checkRangeInc 6077 16 = true := by decide
private theorem checkInc_6093_6119 : checkRangeInc 6093 26 = true := by decide
private theorem checkInc_6119_6139 : checkRangeInc 6119 20 = true := by decide
private theorem checkInc_6139_6161 : checkRangeInc 6139 22 = true := by decide
private theorem checkInc_6161_6183 : checkRangeInc 6161 22 = true := by decide
private theorem checkInc_6183_6190 : checkRangeInc 6183 7 = true := by decide

/-- No odd integer `n ∈ [5930, 6190)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_5930_6190 {n : ℕ}
    (hlo : 5930 ≤ n) (hhi : n < 6190) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_5951 : n < 5951
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 5930) (by decide : 5930 + 21 ≤ 32768)
      checkInc_5930_5951 n hlo (by omega) hodd hndvd
  · have hlo : 5951 ≤ n := by omega
    by_cases hlt_5977 : n < 5977
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 5951) (by decide : 5951 + 26 ≤ 32768)
        checkInc_5951_5977 n hlo (by omega) hodd hndvd
    · have hlo : 5977 ≤ n := by omega
      by_cases hlt_5997 : n < 5997
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 5977) (by decide : 5977 + 20 ≤ 32768)
          checkInc_5977_5997 n hlo (by omega) hodd hndvd
      · have hlo : 5997 ≤ n := by omega
        by_cases hlt_6017 : n < 6017
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 5997) (by decide : 5997 + 20 ≤ 32768)
            checkInc_5997_6017 n hlo (by omega) hodd hndvd
        · have hlo : 6017 ≤ n := by omega
          by_cases hlt_6033 : n < 6033
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 6017) (by decide : 6017 + 16 ≤ 32768)
              checkInc_6017_6033 n hlo (by omega) hodd hndvd
          · have hlo : 6033 ≤ n := by omega
            by_cases hlt_6053 : n < 6053
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 6033) (by decide : 6033 + 20 ≤ 32768)
                checkInc_6033_6053 n hlo (by omega) hodd hndvd
            · have hlo : 6053 ≤ n := by omega
              by_cases hlt_6077 : n < 6077
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 6053) (by decide : 6053 + 24 ≤ 32768)
                  checkInc_6053_6077 n hlo (by omega) hodd hndvd
              · have hlo : 6077 ≤ n := by omega
                by_cases hlt_6093 : n < 6093
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 6077) (by decide : 6077 + 16 ≤ 32768)
                    checkInc_6077_6093 n hlo (by omega) hodd hndvd
                · have hlo : 6093 ≤ n := by omega
                  by_cases hlt_6119 : n < 6119
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 6093) (by decide : 6093 + 26 ≤ 32768)
                      checkInc_6093_6119 n hlo (by omega) hodd hndvd
                  · have hlo : 6119 ≤ n := by omega
                    by_cases hlt_6139 : n < 6139
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 6119) (by decide : 6119 + 20 ≤ 32768)
                        checkInc_6119_6139 n hlo (by omega) hodd hndvd
                    · have hlo : 6139 ≤ n := by omega
                      by_cases hlt_6161 : n < 6161
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 6139) (by decide : 6139 + 22 ≤ 32768)
                          checkInc_6139_6161 n hlo (by omega) hodd hndvd
                      · have hlo : 6161 ≤ n := by omega
                        by_cases hlt_6183 : n < 6183
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 6161) (by decide : 6161 + 22 ≤ 32768)
                            checkInc_6161_6183 n hlo (by omega) hodd hndvd
                        · have hlo : 6183 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 6183) (by decide : 6183 + 7 ≤ 32768)
                            checkInc_6183_6190 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
