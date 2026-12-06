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
# Odd-Index Exhaustion on `[8140, 8332)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[8140, 8332)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_8140_8161 : checkRangeInc 8140 21 = true := by decide
private theorem checkInc_8161_8173 : checkRangeInc 8161 12 = true := by decide
private theorem checkInc_8173_8189 : checkRangeInc 8173 16 = true := by decide
private theorem checkInc_8189_8207 : checkRangeInc 8189 18 = true := by decide
private theorem checkInc_8207_8223 : checkRangeInc 8207 16 = true := by decide
private theorem checkInc_8223_8237 : checkRangeInc 8223 14 = true := by decide
private theorem checkInc_8237_8249 : checkRangeInc 8237 12 = true := by decide
private theorem checkInc_8249_8263 : checkRangeInc 8249 14 = true := by decide
private theorem checkInc_8263_8281 : checkRangeInc 8263 18 = true := by decide
private theorem checkInc_8281_8297 : checkRangeInc 8281 16 = true := by decide
private theorem checkInc_8297_8309 : checkRangeInc 8297 12 = true := by decide
private theorem checkInc_8309_8323 : checkRangeInc 8309 14 = true := by decide
private theorem checkInc_8323_8332 : checkRangeInc 8323 9 = true := by decide

/-- No odd integer `n ∈ [8140, 8332)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_8140_8332 {n : ℕ}
    (hlo : 8140 ≤ n) (hhi : n < 8332) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_8161 : n < 8161
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 8140) (by decide : 8140 + 21 ≤ 32768)
      checkInc_8140_8161 n hlo (by omega) hodd hndvd
  · have hlo : 8161 ≤ n := by omega
    by_cases hlt_8173 : n < 8173
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 8161) (by decide : 8161 + 12 ≤ 32768)
        checkInc_8161_8173 n hlo (by omega) hodd hndvd
    · have hlo : 8173 ≤ n := by omega
      by_cases hlt_8189 : n < 8189
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 8173) (by decide : 8173 + 16 ≤ 32768)
          checkInc_8173_8189 n hlo (by omega) hodd hndvd
      · have hlo : 8189 ≤ n := by omega
        by_cases hlt_8207 : n < 8207
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 8189) (by decide : 8189 + 18 ≤ 32768)
            checkInc_8189_8207 n hlo (by omega) hodd hndvd
        · have hlo : 8207 ≤ n := by omega
          by_cases hlt_8223 : n < 8223
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 8207) (by decide : 8207 + 16 ≤ 32768)
              checkInc_8207_8223 n hlo (by omega) hodd hndvd
          · have hlo : 8223 ≤ n := by omega
            by_cases hlt_8237 : n < 8237
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 8223) (by decide : 8223 + 14 ≤ 32768)
                checkInc_8223_8237 n hlo (by omega) hodd hndvd
            · have hlo : 8237 ≤ n := by omega
              by_cases hlt_8249 : n < 8249
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 8237) (by decide : 8237 + 12 ≤ 32768)
                  checkInc_8237_8249 n hlo (by omega) hodd hndvd
              · have hlo : 8249 ≤ n := by omega
                by_cases hlt_8263 : n < 8263
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 8249) (by decide : 8249 + 14 ≤ 32768)
                    checkInc_8249_8263 n hlo (by omega) hodd hndvd
                · have hlo : 8263 ≤ n := by omega
                  by_cases hlt_8281 : n < 8281
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 8263) (by decide : 8263 + 18 ≤ 32768)
                      checkInc_8263_8281 n hlo (by omega) hodd hndvd
                  · have hlo : 8281 ≤ n := by omega
                    by_cases hlt_8297 : n < 8297
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 8281) (by decide : 8281 + 16 ≤ 32768)
                        checkInc_8281_8297 n hlo (by omega) hodd hndvd
                    · have hlo : 8297 ≤ n := by omega
                      by_cases hlt_8309 : n < 8309
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 8297) (by decide : 8297 + 12 ≤ 32768)
                          checkInc_8297_8309 n hlo (by omega) hodd hndvd
                      · have hlo : 8309 ≤ n := by omega
                        by_cases hlt_8323 : n < 8323
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 8309) (by decide : 8309 + 14 ≤ 32768)
                            checkInc_8309_8323 n hlo (by omega) hodd hndvd
                        · have hlo : 8323 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 8323) (by decide : 8323 + 9 ≤ 32768)
                            checkInc_8323_8332 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
