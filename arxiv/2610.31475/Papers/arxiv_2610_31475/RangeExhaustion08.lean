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
# Odd-Index Exhaustion on `[4762, 5082)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[4762, 5082)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_4762_4793 : checkRangeInc 4762 31 = true := by decide
private theorem checkInc_4793_4819 : checkRangeInc 4793 26 = true := by decide
private theorem checkInc_4819_4841 : checkRangeInc 4819 22 = true := by decide
private theorem checkInc_4841_4869 : checkRangeInc 4841 28 = true := by decide
private theorem checkInc_4869_4897 : checkRangeInc 4869 28 = true := by decide
private theorem checkInc_4897_4923 : checkRangeInc 4897 26 = true := by decide
private theorem checkInc_4923_4951 : checkRangeInc 4923 28 = true := by decide
private theorem checkInc_4951_4987 : checkRangeInc 4951 36 = true := by decide
private theorem checkInc_4987_5011 : checkRangeInc 4987 24 = true := by decide
private theorem checkInc_5011_5033 : checkRangeInc 5011 22 = true := by decide
private theorem checkInc_5033_5059 : checkRangeInc 5033 26 = true := by decide
private theorem checkInc_5059_5079 : checkRangeInc 5059 20 = true := by decide
private theorem checkInc_5079_5082 : checkRangeInc 5079 3 = true := by decide

/-- No odd integer `n ∈ [4762, 5082)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_4762_5082 {n : ℕ}
    (hlo : 4762 ≤ n) (hhi : n < 5082) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_4793 : n < 4793
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 4762) (by decide : 4762 + 31 ≤ 32768)
      checkInc_4762_4793 n hlo (by omega) hodd hndvd
  · have hlo : 4793 ≤ n := by omega
    by_cases hlt_4819 : n < 4819
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 4793) (by decide : 4793 + 26 ≤ 32768)
        checkInc_4793_4819 n hlo (by omega) hodd hndvd
    · have hlo : 4819 ≤ n := by omega
      by_cases hlt_4841 : n < 4841
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 4819) (by decide : 4819 + 22 ≤ 32768)
          checkInc_4819_4841 n hlo (by omega) hodd hndvd
      · have hlo : 4841 ≤ n := by omega
        by_cases hlt_4869 : n < 4869
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 4841) (by decide : 4841 + 28 ≤ 32768)
            checkInc_4841_4869 n hlo (by omega) hodd hndvd
        · have hlo : 4869 ≤ n := by omega
          by_cases hlt_4897 : n < 4897
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 4869) (by decide : 4869 + 28 ≤ 32768)
              checkInc_4869_4897 n hlo (by omega) hodd hndvd
          · have hlo : 4897 ≤ n := by omega
            by_cases hlt_4923 : n < 4923
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 4897) (by decide : 4897 + 26 ≤ 32768)
                checkInc_4897_4923 n hlo (by omega) hodd hndvd
            · have hlo : 4923 ≤ n := by omega
              by_cases hlt_4951 : n < 4951
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 4923) (by decide : 4923 + 28 ≤ 32768)
                  checkInc_4923_4951 n hlo (by omega) hodd hndvd
              · have hlo : 4951 ≤ n := by omega
                by_cases hlt_4987 : n < 4987
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 4951) (by decide : 4951 + 36 ≤ 32768)
                    checkInc_4951_4987 n hlo (by omega) hodd hndvd
                · have hlo : 4987 ≤ n := by omega
                  by_cases hlt_5011 : n < 5011
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 4987) (by decide : 4987 + 24 ≤ 32768)
                      checkInc_4987_5011 n hlo (by omega) hodd hndvd
                  · have hlo : 5011 ≤ n := by omega
                    by_cases hlt_5033 : n < 5033
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 5011) (by decide : 5011 + 22 ≤ 32768)
                        checkInc_5011_5033 n hlo (by omega) hodd hndvd
                    · have hlo : 5033 ≤ n := by omega
                      by_cases hlt_5059 : n < 5059
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 5033) (by decide : 5033 + 26 ≤ 32768)
                          checkInc_5033_5059 n hlo (by omega) hodd hndvd
                      · have hlo : 5059 ≤ n := by omega
                        by_cases hlt_5079 : n < 5079
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 5059) (by decide : 5059 + 20 ≤ 32768)
                            checkInc_5059_5079 n hlo (by omega) hodd hndvd
                        · have hlo : 5079 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 5079) (by decide : 5079 + 3 ≤ 32768)
                            checkInc_5079_5082 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
