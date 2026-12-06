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
# Odd-Index Exhaustion on `[9880, 10000)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[9880, 10000)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_9880_9897 : checkRangeInc 9880 17 = true := by decide
private theorem checkInc_9897_9907 : checkRangeInc 9897 10 = true := by decide
private theorem checkInc_9907_9919 : checkRangeInc 9907 12 = true := by decide
private theorem checkInc_9919_9929 : checkRangeInc 9919 10 = true := by decide
private theorem checkInc_9929_9941 : checkRangeInc 9929 12 = true := by decide
private theorem checkInc_9941_9953 : checkRangeInc 9941 12 = true := by decide
private theorem checkInc_9953_9963 : checkRangeInc 9953 10 = true := by decide
private theorem checkInc_9963_9973 : checkRangeInc 9963 10 = true := by decide
private theorem checkInc_9973_9987 : checkRangeInc 9973 14 = true := by decide
private theorem checkInc_9987_9997 : checkRangeInc 9987 10 = true := by decide
private theorem checkInc_9997_10000 : checkRangeInc 9997 3 = true := by decide

/-- No odd integer `n ∈ [9880, 10000)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_9880_10000 {n : ℕ}
    (hlo : 9880 ≤ n) (hhi : n < 10000) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_9897 : n < 9897
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 9880) (by decide : 9880 + 17 ≤ 32768)
      checkInc_9880_9897 n hlo (by omega) hodd hndvd
  · have hlo : 9897 ≤ n := by omega
    by_cases hlt_9907 : n < 9907
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 9897) (by decide : 9897 + 10 ≤ 32768)
        checkInc_9897_9907 n hlo (by omega) hodd hndvd
    · have hlo : 9907 ≤ n := by omega
      by_cases hlt_9919 : n < 9919
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 9907) (by decide : 9907 + 12 ≤ 32768)
          checkInc_9907_9919 n hlo (by omega) hodd hndvd
      · have hlo : 9919 ≤ n := by omega
        by_cases hlt_9929 : n < 9929
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 9919) (by decide : 9919 + 10 ≤ 32768)
            checkInc_9919_9929 n hlo (by omega) hodd hndvd
        · have hlo : 9929 ≤ n := by omega
          by_cases hlt_9941 : n < 9941
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 9929) (by decide : 9929 + 12 ≤ 32768)
              checkInc_9929_9941 n hlo (by omega) hodd hndvd
          · have hlo : 9941 ≤ n := by omega
            by_cases hlt_9953 : n < 9953
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 9941) (by decide : 9941 + 12 ≤ 32768)
                checkInc_9941_9953 n hlo (by omega) hodd hndvd
            · have hlo : 9953 ≤ n := by omega
              by_cases hlt_9963 : n < 9963
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 9953) (by decide : 9953 + 10 ≤ 32768)
                  checkInc_9953_9963 n hlo (by omega) hodd hndvd
              · have hlo : 9963 ≤ n := by omega
                by_cases hlt_9973 : n < 9973
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 9963) (by decide : 9963 + 10 ≤ 32768)
                    checkInc_9963_9973 n hlo (by omega) hodd hndvd
                · have hlo : 9973 ≤ n := by omega
                  by_cases hlt_9987 : n < 9987
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 9973) (by decide : 9973 + 14 ≤ 32768)
                      checkInc_9973_9987 n hlo (by omega) hodd hndvd
                  · have hlo : 9987 ≤ n := by omega
                    by_cases hlt_9997 : n < 9997
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 9987) (by decide : 9987 + 10 ≤ 32768)
                        checkInc_9987_9997 n hlo (by omega) hodd hndvd
                    · have hlo : 9997 ≤ n := by omega
                      exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 9997) (by decide : 9997 + 3 ≤ 32768)
                        checkInc_9997_10000 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
