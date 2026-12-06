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
# Odd-Index Exhaustion on `[7128, 7332)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[7128, 7332)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_7128_7143 : checkRangeInc 7128 15 = true := by decide
private theorem checkInc_7143_7163 : checkRangeInc 7143 20 = true := by decide
private theorem checkInc_7163_7179 : checkRangeInc 7163 16 = true := by decide
private theorem checkInc_7179_7197 : checkRangeInc 7179 18 = true := by decide
private theorem checkInc_7197_7211 : checkRangeInc 7197 14 = true := by decide
private theorem checkInc_7211_7231 : checkRangeInc 7211 20 = true := by decide
private theorem checkInc_7231_7249 : checkRangeInc 7231 18 = true := by decide
private theorem checkInc_7249_7267 : checkRangeInc 7249 18 = true := by decide
private theorem checkInc_7267_7281 : checkRangeInc 7267 14 = true := by decide
private theorem checkInc_7281_7299 : checkRangeInc 7281 18 = true := by decide
private theorem checkInc_7299_7313 : checkRangeInc 7299 14 = true := by decide
private theorem checkInc_7313_7331 : checkRangeInc 7313 18 = true := by decide
private theorem checkInc_7331_7332 : checkRangeInc 7331 1 = true := by decide

/-- No odd integer `n ∈ [7128, 7332)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_7128_7332 {n : ℕ}
    (hlo : 7128 ≤ n) (hhi : n < 7332) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_7143 : n < 7143
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 7128) (by decide : 7128 + 15 ≤ 32768)
      checkInc_7128_7143 n hlo (by omega) hodd hndvd
  · have hlo : 7143 ≤ n := by omega
    by_cases hlt_7163 : n < 7163
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 7143) (by decide : 7143 + 20 ≤ 32768)
        checkInc_7143_7163 n hlo (by omega) hodd hndvd
    · have hlo : 7163 ≤ n := by omega
      by_cases hlt_7179 : n < 7179
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 7163) (by decide : 7163 + 16 ≤ 32768)
          checkInc_7163_7179 n hlo (by omega) hodd hndvd
      · have hlo : 7179 ≤ n := by omega
        by_cases hlt_7197 : n < 7197
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 7179) (by decide : 7179 + 18 ≤ 32768)
            checkInc_7179_7197 n hlo (by omega) hodd hndvd
        · have hlo : 7197 ≤ n := by omega
          by_cases hlt_7211 : n < 7211
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 7197) (by decide : 7197 + 14 ≤ 32768)
              checkInc_7197_7211 n hlo (by omega) hodd hndvd
          · have hlo : 7211 ≤ n := by omega
            by_cases hlt_7231 : n < 7231
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 7211) (by decide : 7211 + 20 ≤ 32768)
                checkInc_7211_7231 n hlo (by omega) hodd hndvd
            · have hlo : 7231 ≤ n := by omega
              by_cases hlt_7249 : n < 7249
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 7231) (by decide : 7231 + 18 ≤ 32768)
                  checkInc_7231_7249 n hlo (by omega) hodd hndvd
              · have hlo : 7249 ≤ n := by omega
                by_cases hlt_7267 : n < 7267
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 7249) (by decide : 7249 + 18 ≤ 32768)
                    checkInc_7249_7267 n hlo (by omega) hodd hndvd
                · have hlo : 7267 ≤ n := by omega
                  by_cases hlt_7281 : n < 7281
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 7267) (by decide : 7267 + 14 ≤ 32768)
                      checkInc_7267_7281 n hlo (by omega) hodd hndvd
                  · have hlo : 7281 ≤ n := by omega
                    by_cases hlt_7299 : n < 7299
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 7281) (by decide : 7281 + 18 ≤ 32768)
                        checkInc_7281_7299 n hlo (by omega) hodd hndvd
                    · have hlo : 7299 ≤ n := by omega
                      by_cases hlt_7313 : n < 7313
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 7299) (by decide : 7299 + 14 ≤ 32768)
                          checkInc_7299_7313 n hlo (by omega) hodd hndvd
                      · have hlo : 7313 ≤ n := by omega
                        by_cases hlt_7331 : n < 7331
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 7313) (by decide : 7313 + 18 ≤ 32768)
                            checkInc_7313_7331 n hlo (by omega) hodd hndvd
                        · have hlo : 7331 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 7331) (by decide : 7331 + 1 ≤ 32768)
                            checkInc_7331_7332 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
