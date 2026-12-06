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
# Odd-Index Exhaustion on `[6190, 6434)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[6190, 6434)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_6190_6209 : checkRangeInc 6190 19 = true := by decide
private theorem checkInc_6209_6229 : checkRangeInc 6209 20 = true := by decide
private theorem checkInc_6229_6253 : checkRangeInc 6229 24 = true := by decide
private theorem checkInc_6253_6271 : checkRangeInc 6253 18 = true := by decide
private theorem checkInc_6271_6291 : checkRangeInc 6271 20 = true := by decide
private theorem checkInc_6291_6317 : checkRangeInc 6291 26 = true := by decide
private theorem checkInc_6317_6339 : checkRangeInc 6317 22 = true := by decide
private theorem checkInc_6339_6359 : checkRangeInc 6339 20 = true := by decide
private theorem checkInc_6359_6381 : checkRangeInc 6359 22 = true := by decide
private theorem checkInc_6381_6399 : checkRangeInc 6381 18 = true := by decide
private theorem checkInc_6399_6421 : checkRangeInc 6399 22 = true := by decide
private theorem checkInc_6421_6434 : checkRangeInc 6421 13 = true := by decide

/-- No odd integer `n ∈ [6190, 6434)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_6190_6434 {n : ℕ}
    (hlo : 6190 ≤ n) (hhi : n < 6434) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_6209 : n < 6209
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 6190) (by decide : 6190 + 19 ≤ 32768)
      checkInc_6190_6209 n hlo (by omega) hodd hndvd
  · have hlo : 6209 ≤ n := by omega
    by_cases hlt_6229 : n < 6229
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 6209) (by decide : 6209 + 20 ≤ 32768)
        checkInc_6209_6229 n hlo (by omega) hodd hndvd
    · have hlo : 6229 ≤ n := by omega
      by_cases hlt_6253 : n < 6253
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 6229) (by decide : 6229 + 24 ≤ 32768)
          checkInc_6229_6253 n hlo (by omega) hodd hndvd
      · have hlo : 6253 ≤ n := by omega
        by_cases hlt_6271 : n < 6271
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 6253) (by decide : 6253 + 18 ≤ 32768)
            checkInc_6253_6271 n hlo (by omega) hodd hndvd
        · have hlo : 6271 ≤ n := by omega
          by_cases hlt_6291 : n < 6291
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 6271) (by decide : 6271 + 20 ≤ 32768)
              checkInc_6271_6291 n hlo (by omega) hodd hndvd
          · have hlo : 6291 ≤ n := by omega
            by_cases hlt_6317 : n < 6317
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 6291) (by decide : 6291 + 26 ≤ 32768)
                checkInc_6291_6317 n hlo (by omega) hodd hndvd
            · have hlo : 6317 ≤ n := by omega
              by_cases hlt_6339 : n < 6339
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 6317) (by decide : 6317 + 22 ≤ 32768)
                  checkInc_6317_6339 n hlo (by omega) hodd hndvd
              · have hlo : 6339 ≤ n := by omega
                by_cases hlt_6359 : n < 6359
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 6339) (by decide : 6339 + 20 ≤ 32768)
                    checkInc_6339_6359 n hlo (by omega) hodd hndvd
                · have hlo : 6359 ≤ n := by omega
                  by_cases hlt_6381 : n < 6381
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 6359) (by decide : 6359 + 22 ≤ 32768)
                      checkInc_6359_6381 n hlo (by omega) hodd hndvd
                  · have hlo : 6381 ≤ n := by omega
                    by_cases hlt_6399 : n < 6399
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 6381) (by decide : 6381 + 18 ≤ 32768)
                        checkInc_6381_6399 n hlo (by omega) hodd hndvd
                    · have hlo : 6399 ≤ n := by omega
                      by_cases hlt_6421 : n < 6421
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 6399) (by decide : 6399 + 22 ≤ 32768)
                          checkInc_6399_6421 n hlo (by omega) hodd hndvd
                      · have hlo : 6421 ≤ n := by omega
                        exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 6421) (by decide : 6421 + 13 ≤ 32768)
                          checkInc_6421_6434 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
