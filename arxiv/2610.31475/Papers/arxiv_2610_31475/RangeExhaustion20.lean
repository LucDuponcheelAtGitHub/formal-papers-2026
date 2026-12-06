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
# Odd-Index Exhaustion on `[7752, 7944)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[7752, 7944)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_7752_7767 : checkRangeInc 7752 15 = true := by decide
private theorem checkInc_7767_7783 : checkRangeInc 7767 16 = true := by decide
private theorem checkInc_7783_7797 : checkRangeInc 7783 14 = true := by decide
private theorem checkInc_7797_7811 : checkRangeInc 7797 14 = true := by decide
private theorem checkInc_7811_7827 : checkRangeInc 7811 16 = true := by decide
private theorem checkInc_7827_7841 : checkRangeInc 7827 14 = true := by decide
private theorem checkInc_7841_7857 : checkRangeInc 7841 16 = true := by decide
private theorem checkInc_7857_7873 : checkRangeInc 7857 16 = true := by decide
private theorem checkInc_7873_7889 : checkRangeInc 7873 16 = true := by decide
private theorem checkInc_7889_7901 : checkRangeInc 7889 12 = true := by decide
private theorem checkInc_7901_7913 : checkRangeInc 7901 12 = true := by decide
private theorem checkInc_7913_7927 : checkRangeInc 7913 14 = true := by decide
private theorem checkInc_7927_7941 : checkRangeInc 7927 14 = true := by decide
private theorem checkInc_7941_7944 : checkRangeInc 7941 3 = true := by decide

/-- No odd integer `n ∈ [7752, 7944)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_7752_7944 {n : ℕ}
    (hlo : 7752 ≤ n) (hhi : n < 7944) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_7767 : n < 7767
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 7752) (by decide : 7752 + 15 ≤ 32768)
      checkInc_7752_7767 n hlo (by omega) hodd hndvd
  · have hlo : 7767 ≤ n := by omega
    by_cases hlt_7783 : n < 7783
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 7767) (by decide : 7767 + 16 ≤ 32768)
        checkInc_7767_7783 n hlo (by omega) hodd hndvd
    · have hlo : 7783 ≤ n := by omega
      by_cases hlt_7797 : n < 7797
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 7783) (by decide : 7783 + 14 ≤ 32768)
          checkInc_7783_7797 n hlo (by omega) hodd hndvd
      · have hlo : 7797 ≤ n := by omega
        by_cases hlt_7811 : n < 7811
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 7797) (by decide : 7797 + 14 ≤ 32768)
            checkInc_7797_7811 n hlo (by omega) hodd hndvd
        · have hlo : 7811 ≤ n := by omega
          by_cases hlt_7827 : n < 7827
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 7811) (by decide : 7811 + 16 ≤ 32768)
              checkInc_7811_7827 n hlo (by omega) hodd hndvd
          · have hlo : 7827 ≤ n := by omega
            by_cases hlt_7841 : n < 7841
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 7827) (by decide : 7827 + 14 ≤ 32768)
                checkInc_7827_7841 n hlo (by omega) hodd hndvd
            · have hlo : 7841 ≤ n := by omega
              by_cases hlt_7857 : n < 7857
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 7841) (by decide : 7841 + 16 ≤ 32768)
                  checkInc_7841_7857 n hlo (by omega) hodd hndvd
              · have hlo : 7857 ≤ n := by omega
                by_cases hlt_7873 : n < 7873
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 7857) (by decide : 7857 + 16 ≤ 32768)
                    checkInc_7857_7873 n hlo (by omega) hodd hndvd
                · have hlo : 7873 ≤ n := by omega
                  by_cases hlt_7889 : n < 7889
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 7873) (by decide : 7873 + 16 ≤ 32768)
                      checkInc_7873_7889 n hlo (by omega) hodd hndvd
                  · have hlo : 7889 ≤ n := by omega
                    by_cases hlt_7901 : n < 7901
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 7889) (by decide : 7889 + 12 ≤ 32768)
                        checkInc_7889_7901 n hlo (by omega) hodd hndvd
                    · have hlo : 7901 ≤ n := by omega
                      by_cases hlt_7913 : n < 7913
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 7901) (by decide : 7901 + 12 ≤ 32768)
                          checkInc_7901_7913 n hlo (by omega) hodd hndvd
                      · have hlo : 7913 ≤ n := by omega
                        by_cases hlt_7927 : n < 7927
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 7913) (by decide : 7913 + 14 ≤ 32768)
                            checkInc_7913_7927 n hlo (by omega) hodd hndvd
                        · have hlo : 7927 ≤ n := by omega
                          by_cases hlt_7941 : n < 7941
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 7927) (by decide : 7927 + 14 ≤ 32768)
                              checkInc_7927_7941 n hlo (by omega) hodd hndvd
                          · have hlo : 7941 ≤ n := by omega
                            exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 7941) (by decide : 7941 + 3 ≤ 32768)
                              checkInc_7941_7944 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
