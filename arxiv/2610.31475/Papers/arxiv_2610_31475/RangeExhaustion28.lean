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
# Odd-Index Exhaustion on `[9222, 9392)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[9222, 9392)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_9222_9237 : checkRangeInc 9222 15 = true := by decide
private theorem checkInc_9237_9247 : checkRangeInc 9237 10 = true := by decide
private theorem checkInc_9247_9257 : checkRangeInc 9247 10 = true := by decide
private theorem checkInc_9257_9277 : checkRangeInc 9257 20 = true := by decide
private theorem checkInc_9277_9287 : checkRangeInc 9277 10 = true := by decide
private theorem checkInc_9287_9297 : checkRangeInc 9287 10 = true := by decide
private theorem checkInc_9297_9309 : checkRangeInc 9297 12 = true := by decide
private theorem checkInc_9309_9319 : checkRangeInc 9309 10 = true := by decide
private theorem checkInc_9319_9329 : checkRangeInc 9319 10 = true := by decide
private theorem checkInc_9329_9347 : checkRangeInc 9329 18 = true := by decide
private theorem checkInc_9347_9357 : checkRangeInc 9347 10 = true := by decide
private theorem checkInc_9357_9369 : checkRangeInc 9357 12 = true := by decide
private theorem checkInc_9369_9379 : checkRangeInc 9369 10 = true := by decide
private theorem checkInc_9379_9391 : checkRangeInc 9379 12 = true := by decide
private theorem checkInc_9391_9392 : checkRangeInc 9391 1 = true := by decide

/-- No odd integer `n ∈ [9222, 9392)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_9222_9392 {n : ℕ}
    (hlo : 9222 ≤ n) (hhi : n < 9392) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_9237 : n < 9237
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 9222) (by decide : 9222 + 15 ≤ 32768)
      checkInc_9222_9237 n hlo (by omega) hodd hndvd
  · have hlo : 9237 ≤ n := by omega
    by_cases hlt_9247 : n < 9247
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 9237) (by decide : 9237 + 10 ≤ 32768)
        checkInc_9237_9247 n hlo (by omega) hodd hndvd
    · have hlo : 9247 ≤ n := by omega
      by_cases hlt_9257 : n < 9257
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 9247) (by decide : 9247 + 10 ≤ 32768)
          checkInc_9247_9257 n hlo (by omega) hodd hndvd
      · have hlo : 9257 ≤ n := by omega
        by_cases hlt_9277 : n < 9277
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 9257) (by decide : 9257 + 20 ≤ 32768)
            checkInc_9257_9277 n hlo (by omega) hodd hndvd
        · have hlo : 9277 ≤ n := by omega
          by_cases hlt_9287 : n < 9287
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 9277) (by decide : 9277 + 10 ≤ 32768)
              checkInc_9277_9287 n hlo (by omega) hodd hndvd
          · have hlo : 9287 ≤ n := by omega
            by_cases hlt_9297 : n < 9297
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 9287) (by decide : 9287 + 10 ≤ 32768)
                checkInc_9287_9297 n hlo (by omega) hodd hndvd
            · have hlo : 9297 ≤ n := by omega
              by_cases hlt_9309 : n < 9309
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 9297) (by decide : 9297 + 12 ≤ 32768)
                  checkInc_9297_9309 n hlo (by omega) hodd hndvd
              · have hlo : 9309 ≤ n := by omega
                by_cases hlt_9319 : n < 9319
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 9309) (by decide : 9309 + 10 ≤ 32768)
                    checkInc_9309_9319 n hlo (by omega) hodd hndvd
                · have hlo : 9319 ≤ n := by omega
                  by_cases hlt_9329 : n < 9329
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 9319) (by decide : 9319 + 10 ≤ 32768)
                      checkInc_9319_9329 n hlo (by omega) hodd hndvd
                  · have hlo : 9329 ≤ n := by omega
                    by_cases hlt_9347 : n < 9347
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 9329) (by decide : 9329 + 18 ≤ 32768)
                        checkInc_9329_9347 n hlo (by omega) hodd hndvd
                    · have hlo : 9347 ≤ n := by omega
                      by_cases hlt_9357 : n < 9357
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 9347) (by decide : 9347 + 10 ≤ 32768)
                          checkInc_9347_9357 n hlo (by omega) hodd hndvd
                      · have hlo : 9357 ≤ n := by omega
                        by_cases hlt_9369 : n < 9369
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 9357) (by decide : 9357 + 12 ≤ 32768)
                            checkInc_9357_9369 n hlo (by omega) hodd hndvd
                        · have hlo : 9369 ≤ n := by omega
                          by_cases hlt_9379 : n < 9379
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 9369) (by decide : 9369 + 10 ≤ 32768)
                              checkInc_9369_9379 n hlo (by omega) hodd hndvd
                          · have hlo : 9379 ≤ n := by omega
                            by_cases hlt_9391 : n < 9391
                            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                                (by decide : 2 ≤ 9379) (by decide : 9379 + 12 ≤ 32768)
                                checkInc_9379_9391 n hlo (by omega) hodd hndvd
                            · have hlo : 9391 ≤ n := by omega
                              exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                                (by decide : 2 ≤ 9391) (by decide : 9391 + 1 ≤ 32768)
                                checkInc_9391_9392 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
