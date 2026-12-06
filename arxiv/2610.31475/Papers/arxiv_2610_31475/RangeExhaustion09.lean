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
# Odd-Index Exhaustion on `[5082, 5382)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[5082, 5382)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_5082_5109 : checkRangeInc 5082 27 = true := by decide
private theorem checkInc_5109_5131 : checkRangeInc 5109 22 = true := by decide
private theorem checkInc_5131_5153 : checkRangeInc 5131 22 = true := by decide
private theorem checkInc_5153_5173 : checkRangeInc 5153 20 = true := by decide
private theorem checkInc_5173_5199 : checkRangeInc 5173 26 = true := by decide
private theorem checkInc_5199_5223 : checkRangeInc 5199 24 = true := by decide
private theorem checkInc_5223_5251 : checkRangeInc 5223 28 = true := by decide
private theorem checkInc_5251_5273 : checkRangeInc 5251 22 = true := by decide
private theorem checkInc_5273_5299 : checkRangeInc 5273 26 = true := by decide
private theorem checkInc_5299_5327 : checkRangeInc 5299 28 = true := by decide
private theorem checkInc_5327_5347 : checkRangeInc 5327 20 = true := by decide
private theorem checkInc_5347_5369 : checkRangeInc 5347 22 = true := by decide
private theorem checkInc_5369_5382 : checkRangeInc 5369 13 = true := by decide

/-- No odd integer `n ∈ [5082, 5382)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_5082_5382 {n : ℕ}
    (hlo : 5082 ≤ n) (hhi : n < 5382) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_5109 : n < 5109
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 5082) (by decide : 5082 + 27 ≤ 32768)
      checkInc_5082_5109 n hlo (by omega) hodd hndvd
  · have hlo : 5109 ≤ n := by omega
    by_cases hlt_5131 : n < 5131
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 5109) (by decide : 5109 + 22 ≤ 32768)
        checkInc_5109_5131 n hlo (by omega) hodd hndvd
    · have hlo : 5131 ≤ n := by omega
      by_cases hlt_5153 : n < 5153
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 5131) (by decide : 5131 + 22 ≤ 32768)
          checkInc_5131_5153 n hlo (by omega) hodd hndvd
      · have hlo : 5153 ≤ n := by omega
        by_cases hlt_5173 : n < 5173
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 5153) (by decide : 5153 + 20 ≤ 32768)
            checkInc_5153_5173 n hlo (by omega) hodd hndvd
        · have hlo : 5173 ≤ n := by omega
          by_cases hlt_5199 : n < 5199
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 5173) (by decide : 5173 + 26 ≤ 32768)
              checkInc_5173_5199 n hlo (by omega) hodd hndvd
          · have hlo : 5199 ≤ n := by omega
            by_cases hlt_5223 : n < 5223
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 5199) (by decide : 5199 + 24 ≤ 32768)
                checkInc_5199_5223 n hlo (by omega) hodd hndvd
            · have hlo : 5223 ≤ n := by omega
              by_cases hlt_5251 : n < 5251
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 5223) (by decide : 5223 + 28 ≤ 32768)
                  checkInc_5223_5251 n hlo (by omega) hodd hndvd
              · have hlo : 5251 ≤ n := by omega
                by_cases hlt_5273 : n < 5273
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 5251) (by decide : 5251 + 22 ≤ 32768)
                    checkInc_5251_5273 n hlo (by omega) hodd hndvd
                · have hlo : 5273 ≤ n := by omega
                  by_cases hlt_5299 : n < 5299
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 5273) (by decide : 5273 + 26 ≤ 32768)
                      checkInc_5273_5299 n hlo (by omega) hodd hndvd
                  · have hlo : 5299 ≤ n := by omega
                    by_cases hlt_5327 : n < 5327
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 5299) (by decide : 5299 + 28 ≤ 32768)
                        checkInc_5299_5327 n hlo (by omega) hodd hndvd
                    · have hlo : 5327 ≤ n := by omega
                      by_cases hlt_5347 : n < 5347
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 5327) (by decide : 5327 + 20 ≤ 32768)
                          checkInc_5327_5347 n hlo (by omega) hodd hndvd
                      · have hlo : 5347 ≤ n := by omega
                        by_cases hlt_5369 : n < 5369
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 5347) (by decide : 5347 + 22 ≤ 32768)
                            checkInc_5347_5369 n hlo (by omega) hodd hndvd
                        · have hlo : 5369 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 5369) (by decide : 5369 + 13 ≤ 32768)
                            checkInc_5369_5382 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
