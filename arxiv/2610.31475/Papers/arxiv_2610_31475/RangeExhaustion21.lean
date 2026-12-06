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
# Odd-Index Exhaustion on `[7944, 8140)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[7944, 8140)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_7944_7961 : checkRangeInc 7944 17 = true := by decide
private theorem checkInc_7961_7979 : checkRangeInc 7961 18 = true := by decide
private theorem checkInc_7979_7991 : checkRangeInc 7979 12 = true := by decide
private theorem checkInc_7991_8009 : checkRangeInc 7991 18 = true := by decide
private theorem checkInc_8009_8023 : checkRangeInc 8009 14 = true := by decide
private theorem checkInc_8023_8043 : checkRangeInc 8023 20 = true := by decide
private theorem checkInc_8043_8057 : checkRangeInc 8043 14 = true := by decide
private theorem checkInc_8057_8069 : checkRangeInc 8057 12 = true := by decide
private theorem checkInc_8069_8081 : checkRangeInc 8069 12 = true := by decide
private theorem checkInc_8081_8097 : checkRangeInc 8081 16 = true := by decide
private theorem checkInc_8097_8111 : checkRangeInc 8097 14 = true := by decide
private theorem checkInc_8111_8123 : checkRangeInc 8111 12 = true := by decide
private theorem checkInc_8123_8139 : checkRangeInc 8123 16 = true := by decide
private theorem checkInc_8139_8140 : checkRangeInc 8139 1 = true := by decide

/-- No odd integer `n ∈ [7944, 8140)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_7944_8140 {n : ℕ}
    (hlo : 7944 ≤ n) (hhi : n < 8140) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_7961 : n < 7961
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 7944) (by decide : 7944 + 17 ≤ 32768)
      checkInc_7944_7961 n hlo (by omega) hodd hndvd
  · have hlo : 7961 ≤ n := by omega
    by_cases hlt_7979 : n < 7979
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 7961) (by decide : 7961 + 18 ≤ 32768)
        checkInc_7961_7979 n hlo (by omega) hodd hndvd
    · have hlo : 7979 ≤ n := by omega
      by_cases hlt_7991 : n < 7991
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 7979) (by decide : 7979 + 12 ≤ 32768)
          checkInc_7979_7991 n hlo (by omega) hodd hndvd
      · have hlo : 7991 ≤ n := by omega
        by_cases hlt_8009 : n < 8009
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 7991) (by decide : 7991 + 18 ≤ 32768)
            checkInc_7991_8009 n hlo (by omega) hodd hndvd
        · have hlo : 8009 ≤ n := by omega
          by_cases hlt_8023 : n < 8023
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 8009) (by decide : 8009 + 14 ≤ 32768)
              checkInc_8009_8023 n hlo (by omega) hodd hndvd
          · have hlo : 8023 ≤ n := by omega
            by_cases hlt_8043 : n < 8043
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 8023) (by decide : 8023 + 20 ≤ 32768)
                checkInc_8023_8043 n hlo (by omega) hodd hndvd
            · have hlo : 8043 ≤ n := by omega
              by_cases hlt_8057 : n < 8057
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 8043) (by decide : 8043 + 14 ≤ 32768)
                  checkInc_8043_8057 n hlo (by omega) hodd hndvd
              · have hlo : 8057 ≤ n := by omega
                by_cases hlt_8069 : n < 8069
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 8057) (by decide : 8057 + 12 ≤ 32768)
                    checkInc_8057_8069 n hlo (by omega) hodd hndvd
                · have hlo : 8069 ≤ n := by omega
                  by_cases hlt_8081 : n < 8081
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 8069) (by decide : 8069 + 12 ≤ 32768)
                      checkInc_8069_8081 n hlo (by omega) hodd hndvd
                  · have hlo : 8081 ≤ n := by omega
                    by_cases hlt_8097 : n < 8097
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 8081) (by decide : 8081 + 16 ≤ 32768)
                        checkInc_8081_8097 n hlo (by omega) hodd hndvd
                    · have hlo : 8097 ≤ n := by omega
                      by_cases hlt_8111 : n < 8111
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 8097) (by decide : 8097 + 14 ≤ 32768)
                          checkInc_8097_8111 n hlo (by omega) hodd hndvd
                      · have hlo : 8111 ≤ n := by omega
                        by_cases hlt_8123 : n < 8123
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 8111) (by decide : 8111 + 12 ≤ 32768)
                            checkInc_8111_8123 n hlo (by omega) hodd hndvd
                        · have hlo : 8123 ≤ n := by omega
                          by_cases hlt_8139 : n < 8139
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 8123) (by decide : 8123 + 16 ≤ 32768)
                              checkInc_8123_8139 n hlo (by omega) hodd hndvd
                          · have hlo : 8139 ≤ n := by omega
                            exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 8139) (by decide : 8139 + 1 ≤ 32768)
                              checkInc_8139_8140 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
