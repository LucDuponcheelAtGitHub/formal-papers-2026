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
# Odd-Index Exhaustion on `[9054, 9222)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[9054, 9222)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_9054_9071 : checkRangeInc 9054 17 = true := by decide
private theorem checkInc_9071_9081 : checkRangeInc 9071 10 = true := by decide
private theorem checkInc_9081_9093 : checkRangeInc 9081 12 = true := by decide
private theorem checkInc_9093_9103 : checkRangeInc 9093 10 = true := by decide
private theorem checkInc_9103_9113 : checkRangeInc 9103 10 = true := by decide
private theorem checkInc_9113_9123 : checkRangeInc 9113 10 = true := by decide
private theorem checkInc_9123_9137 : checkRangeInc 9123 14 = true := by decide
private theorem checkInc_9137_9149 : checkRangeInc 9137 12 = true := by decide
private theorem checkInc_9149_9161 : checkRangeInc 9149 12 = true := by decide
private theorem checkInc_9161_9173 : checkRangeInc 9161 12 = true := by decide
private theorem checkInc_9173_9183 : checkRangeInc 9173 10 = true := by decide
private theorem checkInc_9183_9193 : checkRangeInc 9183 10 = true := by decide
private theorem checkInc_9193_9209 : checkRangeInc 9193 16 = true := by decide
private theorem checkInc_9209_9219 : checkRangeInc 9209 10 = true := by decide
private theorem checkInc_9219_9222 : checkRangeInc 9219 3 = true := by decide

/-- No odd integer `n ∈ [9054, 9222)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_9054_9222 {n : ℕ}
    (hlo : 9054 ≤ n) (hhi : n < 9222) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_9071 : n < 9071
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 9054) (by decide : 9054 + 17 ≤ 32768)
      checkInc_9054_9071 n hlo (by omega) hodd hndvd
  · have hlo : 9071 ≤ n := by omega
    by_cases hlt_9081 : n < 9081
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 9071) (by decide : 9071 + 10 ≤ 32768)
        checkInc_9071_9081 n hlo (by omega) hodd hndvd
    · have hlo : 9081 ≤ n := by omega
      by_cases hlt_9093 : n < 9093
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 9081) (by decide : 9081 + 12 ≤ 32768)
          checkInc_9081_9093 n hlo (by omega) hodd hndvd
      · have hlo : 9093 ≤ n := by omega
        by_cases hlt_9103 : n < 9103
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 9093) (by decide : 9093 + 10 ≤ 32768)
            checkInc_9093_9103 n hlo (by omega) hodd hndvd
        · have hlo : 9103 ≤ n := by omega
          by_cases hlt_9113 : n < 9113
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 9103) (by decide : 9103 + 10 ≤ 32768)
              checkInc_9103_9113 n hlo (by omega) hodd hndvd
          · have hlo : 9113 ≤ n := by omega
            by_cases hlt_9123 : n < 9123
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 9113) (by decide : 9113 + 10 ≤ 32768)
                checkInc_9113_9123 n hlo (by omega) hodd hndvd
            · have hlo : 9123 ≤ n := by omega
              by_cases hlt_9137 : n < 9137
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 9123) (by decide : 9123 + 14 ≤ 32768)
                  checkInc_9123_9137 n hlo (by omega) hodd hndvd
              · have hlo : 9137 ≤ n := by omega
                by_cases hlt_9149 : n < 9149
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 9137) (by decide : 9137 + 12 ≤ 32768)
                    checkInc_9137_9149 n hlo (by omega) hodd hndvd
                · have hlo : 9149 ≤ n := by omega
                  by_cases hlt_9161 : n < 9161
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 9149) (by decide : 9149 + 12 ≤ 32768)
                      checkInc_9149_9161 n hlo (by omega) hodd hndvd
                  · have hlo : 9161 ≤ n := by omega
                    by_cases hlt_9173 : n < 9173
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 9161) (by decide : 9161 + 12 ≤ 32768)
                        checkInc_9161_9173 n hlo (by omega) hodd hndvd
                    · have hlo : 9173 ≤ n := by omega
                      by_cases hlt_9183 : n < 9183
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 9173) (by decide : 9173 + 10 ≤ 32768)
                          checkInc_9173_9183 n hlo (by omega) hodd hndvd
                      · have hlo : 9183 ≤ n := by omega
                        by_cases hlt_9193 : n < 9193
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 9183) (by decide : 9183 + 10 ≤ 32768)
                            checkInc_9183_9193 n hlo (by omega) hodd hndvd
                        · have hlo : 9193 ≤ n := by omega
                          by_cases hlt_9209 : n < 9209
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 9193) (by decide : 9193 + 16 ≤ 32768)
                              checkInc_9193_9209 n hlo (by omega) hodd hndvd
                          · have hlo : 9209 ≤ n := by omega
                            by_cases hlt_9219 : n < 9219
                            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                                (by decide : 2 ≤ 9209) (by decide : 9209 + 10 ≤ 32768)
                                checkInc_9209_9219 n hlo (by omega) hodd hndvd
                            · have hlo : 9219 ≤ n := by omega
                              exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                                (by decide : 2 ≤ 9219) (by decide : 9219 + 3 ≤ 32768)
                                checkInc_9219_9222 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
