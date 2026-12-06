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
# Odd-Index Exhaustion on `[8872, 9054)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[8872, 9054)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_8872_8899 : checkRangeInc 8872 27 = true := by decide
private theorem checkInc_8899_8913 : checkRangeInc 8899 14 = true := by decide
private theorem checkInc_8913_8927 : checkRangeInc 8913 14 = true := by decide
private theorem checkInc_8927_8941 : checkRangeInc 8927 14 = true := by decide
private theorem checkInc_8941_8957 : checkRangeInc 8941 16 = true := by decide
private theorem checkInc_8957_8971 : checkRangeInc 8957 14 = true := by decide
private theorem checkInc_8971_8983 : checkRangeInc 8971 12 = true := by decide
private theorem checkInc_8983_8999 : checkRangeInc 8983 16 = true := by decide
private theorem checkInc_8999_9011 : checkRangeInc 8999 12 = true := by decide
private theorem checkInc_9011_9029 : checkRangeInc 9011 18 = true := by decide
private theorem checkInc_9029_9039 : checkRangeInc 9029 10 = true := by decide
private theorem checkInc_9039_9049 : checkRangeInc 9039 10 = true := by decide
private theorem checkInc_9049_9054 : checkRangeInc 9049 5 = true := by decide

/-- No odd integer `n ∈ [8872, 9054)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_8872_9054 {n : ℕ}
    (hlo : 8872 ≤ n) (hhi : n < 9054) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_8899 : n < 8899
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 8872) (by decide : 8872 + 27 ≤ 32768)
      checkInc_8872_8899 n hlo (by omega) hodd hndvd
  · have hlo : 8899 ≤ n := by omega
    by_cases hlt_8913 : n < 8913
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 8899) (by decide : 8899 + 14 ≤ 32768)
        checkInc_8899_8913 n hlo (by omega) hodd hndvd
    · have hlo : 8913 ≤ n := by omega
      by_cases hlt_8927 : n < 8927
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 8913) (by decide : 8913 + 14 ≤ 32768)
          checkInc_8913_8927 n hlo (by omega) hodd hndvd
      · have hlo : 8927 ≤ n := by omega
        by_cases hlt_8941 : n < 8941
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 8927) (by decide : 8927 + 14 ≤ 32768)
            checkInc_8927_8941 n hlo (by omega) hodd hndvd
        · have hlo : 8941 ≤ n := by omega
          by_cases hlt_8957 : n < 8957
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 8941) (by decide : 8941 + 16 ≤ 32768)
              checkInc_8941_8957 n hlo (by omega) hodd hndvd
          · have hlo : 8957 ≤ n := by omega
            by_cases hlt_8971 : n < 8971
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 8957) (by decide : 8957 + 14 ≤ 32768)
                checkInc_8957_8971 n hlo (by omega) hodd hndvd
            · have hlo : 8971 ≤ n := by omega
              by_cases hlt_8983 : n < 8983
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 8971) (by decide : 8971 + 12 ≤ 32768)
                  checkInc_8971_8983 n hlo (by omega) hodd hndvd
              · have hlo : 8983 ≤ n := by omega
                by_cases hlt_8999 : n < 8999
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 8983) (by decide : 8983 + 16 ≤ 32768)
                    checkInc_8983_8999 n hlo (by omega) hodd hndvd
                · have hlo : 8999 ≤ n := by omega
                  by_cases hlt_9011 : n < 9011
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 8999) (by decide : 8999 + 12 ≤ 32768)
                      checkInc_8999_9011 n hlo (by omega) hodd hndvd
                  · have hlo : 9011 ≤ n := by omega
                    by_cases hlt_9029 : n < 9029
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 9011) (by decide : 9011 + 18 ≤ 32768)
                        checkInc_9011_9029 n hlo (by omega) hodd hndvd
                    · have hlo : 9029 ≤ n := by omega
                      by_cases hlt_9039 : n < 9039
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 9029) (by decide : 9029 + 10 ≤ 32768)
                          checkInc_9029_9039 n hlo (by omega) hodd hndvd
                      · have hlo : 9039 ≤ n := by omega
                        by_cases hlt_9049 : n < 9049
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 9039) (by decide : 9039 + 10 ≤ 32768)
                            checkInc_9039_9049 n hlo (by omega) hodd hndvd
                        · have hlo : 9049 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 9049) (by decide : 9049 + 5 ≤ 32768)
                            checkInc_9049_9054 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
