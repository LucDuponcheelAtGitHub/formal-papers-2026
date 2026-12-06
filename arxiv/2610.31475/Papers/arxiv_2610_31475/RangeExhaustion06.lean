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
# Odd-Index Exhaustion on `[4070, 4424)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[4070, 4424)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_4070_4101 : checkRangeInc 4070 31 = true := by decide
private theorem checkInc_4101_4129 : checkRangeInc 4101 28 = true := by decide
private theorem checkInc_4129_4157 : checkRangeInc 4129 28 = true := by decide
private theorem checkInc_4157_4181 : checkRangeInc 4157 24 = true := by decide
private theorem checkInc_4181_4211 : checkRangeInc 4181 30 = true := by decide
private theorem checkInc_4211_4241 : checkRangeInc 4211 30 = true := by decide
private theorem checkInc_4241_4273 : checkRangeInc 4241 32 = true := by decide
private theorem checkInc_4273_4299 : checkRangeInc 4273 26 = true := by decide
private theorem checkInc_4299_4331 : checkRangeInc 4299 32 = true := by decide
private theorem checkInc_4331_4359 : checkRangeInc 4331 28 = true := by decide
private theorem checkInc_4359_4391 : checkRangeInc 4359 32 = true := by decide
private theorem checkInc_4391_4419 : checkRangeInc 4391 28 = true := by decide
private theorem checkInc_4419_4424 : checkRangeInc 4419 5 = true := by decide

/-- No odd integer `n ∈ [4070, 4424)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_4070_4424 {n : ℕ}
    (hlo : 4070 ≤ n) (hhi : n < 4424) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_4101 : n < 4101
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 4070) (by decide : 4070 + 31 ≤ 32768)
      checkInc_4070_4101 n hlo (by omega) hodd hndvd
  · have hlo : 4101 ≤ n := by omega
    by_cases hlt_4129 : n < 4129
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 4101) (by decide : 4101 + 28 ≤ 32768)
        checkInc_4101_4129 n hlo (by omega) hodd hndvd
    · have hlo : 4129 ≤ n := by omega
      by_cases hlt_4157 : n < 4157
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 4129) (by decide : 4129 + 28 ≤ 32768)
          checkInc_4129_4157 n hlo (by omega) hodd hndvd
      · have hlo : 4157 ≤ n := by omega
        by_cases hlt_4181 : n < 4181
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 4157) (by decide : 4157 + 24 ≤ 32768)
            checkInc_4157_4181 n hlo (by omega) hodd hndvd
        · have hlo : 4181 ≤ n := by omega
          by_cases hlt_4211 : n < 4211
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 4181) (by decide : 4181 + 30 ≤ 32768)
              checkInc_4181_4211 n hlo (by omega) hodd hndvd
          · have hlo : 4211 ≤ n := by omega
            by_cases hlt_4241 : n < 4241
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 4211) (by decide : 4211 + 30 ≤ 32768)
                checkInc_4211_4241 n hlo (by omega) hodd hndvd
            · have hlo : 4241 ≤ n := by omega
              by_cases hlt_4273 : n < 4273
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 4241) (by decide : 4241 + 32 ≤ 32768)
                  checkInc_4241_4273 n hlo (by omega) hodd hndvd
              · have hlo : 4273 ≤ n := by omega
                by_cases hlt_4299 : n < 4299
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 4273) (by decide : 4273 + 26 ≤ 32768)
                    checkInc_4273_4299 n hlo (by omega) hodd hndvd
                · have hlo : 4299 ≤ n := by omega
                  by_cases hlt_4331 : n < 4331
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 4299) (by decide : 4299 + 32 ≤ 32768)
                      checkInc_4299_4331 n hlo (by omega) hodd hndvd
                  · have hlo : 4331 ≤ n := by omega
                    by_cases hlt_4359 : n < 4359
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 4331) (by decide : 4331 + 28 ≤ 32768)
                        checkInc_4331_4359 n hlo (by omega) hodd hndvd
                    · have hlo : 4359 ≤ n := by omega
                      by_cases hlt_4391 : n < 4391
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 4359) (by decide : 4359 + 32 ≤ 32768)
                          checkInc_4359_4391 n hlo (by omega) hodd hndvd
                      · have hlo : 4391 ≤ n := by omega
                        by_cases hlt_4419 : n < 4419
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 4391) (by decide : 4391 + 28 ≤ 32768)
                            checkInc_4391_4419 n hlo (by omega) hodd hndvd
                        · have hlo : 4419 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 4419) (by decide : 4419 + 5 ≤ 32768)
                            checkInc_4419_4424 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
