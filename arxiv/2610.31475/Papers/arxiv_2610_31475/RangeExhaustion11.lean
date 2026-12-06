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
# Odd-Index Exhaustion on `[5670, 5930)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[5670, 5930)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_5670_5691 : checkRangeInc 5670 21 = true := by decide
private theorem checkInc_5691_5711 : checkRangeInc 5691 20 = true := by decide
private theorem checkInc_5711_5731 : checkRangeInc 5711 20 = true := by decide
private theorem checkInc_5731_5751 : checkRangeInc 5731 20 = true := by decide
private theorem checkInc_5751_5771 : checkRangeInc 5751 20 = true := by decide
private theorem checkInc_5771_5789 : checkRangeInc 5771 18 = true := by decide
private theorem checkInc_5789_5809 : checkRangeInc 5789 20 = true := by decide
private theorem checkInc_5809_5827 : checkRangeInc 5809 18 = true := by decide
private theorem checkInc_5827_5849 : checkRangeInc 5827 22 = true := by decide
private theorem checkInc_5849_5869 : checkRangeInc 5849 20 = true := by decide
private theorem checkInc_5869_5887 : checkRangeInc 5869 18 = true := by decide
private theorem checkInc_5887_5909 : checkRangeInc 5887 22 = true := by decide
private theorem checkInc_5909_5930 : checkRangeInc 5909 21 = true := by decide

/-- No odd integer `n ∈ [5670, 5930)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_5670_5930 {n : ℕ}
    (hlo : 5670 ≤ n) (hhi : n < 5930) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_5691 : n < 5691
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 5670) (by decide : 5670 + 21 ≤ 32768)
      checkInc_5670_5691 n hlo (by omega) hodd hndvd
  · have hlo : 5691 ≤ n := by omega
    by_cases hlt_5711 : n < 5711
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 5691) (by decide : 5691 + 20 ≤ 32768)
        checkInc_5691_5711 n hlo (by omega) hodd hndvd
    · have hlo : 5711 ≤ n := by omega
      by_cases hlt_5731 : n < 5731
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 5711) (by decide : 5711 + 20 ≤ 32768)
          checkInc_5711_5731 n hlo (by omega) hodd hndvd
      · have hlo : 5731 ≤ n := by omega
        by_cases hlt_5751 : n < 5751
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 5731) (by decide : 5731 + 20 ≤ 32768)
            checkInc_5731_5751 n hlo (by omega) hodd hndvd
        · have hlo : 5751 ≤ n := by omega
          by_cases hlt_5771 : n < 5771
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 5751) (by decide : 5751 + 20 ≤ 32768)
              checkInc_5751_5771 n hlo (by omega) hodd hndvd
          · have hlo : 5771 ≤ n := by omega
            by_cases hlt_5789 : n < 5789
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 5771) (by decide : 5771 + 18 ≤ 32768)
                checkInc_5771_5789 n hlo (by omega) hodd hndvd
            · have hlo : 5789 ≤ n := by omega
              by_cases hlt_5809 : n < 5809
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 5789) (by decide : 5789 + 20 ≤ 32768)
                  checkInc_5789_5809 n hlo (by omega) hodd hndvd
              · have hlo : 5809 ≤ n := by omega
                by_cases hlt_5827 : n < 5827
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 5809) (by decide : 5809 + 18 ≤ 32768)
                    checkInc_5809_5827 n hlo (by omega) hodd hndvd
                · have hlo : 5827 ≤ n := by omega
                  by_cases hlt_5849 : n < 5849
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 5827) (by decide : 5827 + 22 ≤ 32768)
                      checkInc_5827_5849 n hlo (by omega) hodd hndvd
                  · have hlo : 5849 ≤ n := by omega
                    by_cases hlt_5869 : n < 5869
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 5849) (by decide : 5849 + 20 ≤ 32768)
                        checkInc_5849_5869 n hlo (by omega) hodd hndvd
                    · have hlo : 5869 ≤ n := by omega
                      by_cases hlt_5887 : n < 5887
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 5869) (by decide : 5869 + 18 ≤ 32768)
                          checkInc_5869_5887 n hlo (by omega) hodd hndvd
                      · have hlo : 5887 ≤ n := by omega
                        by_cases hlt_5909 : n < 5909
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 5887) (by decide : 5887 + 22 ≤ 32768)
                            checkInc_5887_5909 n hlo (by omega) hodd hndvd
                        · have hlo : 5909 ≤ n := by omega
                          exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 5909) (by decide : 5909 + 21 ≤ 32768)
                            checkInc_5909_5930 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
