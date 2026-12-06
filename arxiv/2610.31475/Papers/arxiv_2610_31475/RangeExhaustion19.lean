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
# Odd-Index Exhaustion on `[7550, 7752)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[7550, 7752)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_7550_7567 : checkRangeInc 7550 17 = true := by decide
private theorem checkInc_7567_7579 : checkRangeInc 7567 12 = true := by decide
private theorem checkInc_7579_7591 : checkRangeInc 7579 12 = true := by decide
private theorem checkInc_7591_7607 : checkRangeInc 7591 16 = true := by decide
private theorem checkInc_7607_7621 : checkRangeInc 7607 14 = true := by decide
private theorem checkInc_7621_7639 : checkRangeInc 7621 18 = true := by decide
private theorem checkInc_7639_7651 : checkRangeInc 7639 12 = true := by decide
private theorem checkInc_7651_7669 : checkRangeInc 7651 18 = true := by decide
private theorem checkInc_7669_7681 : checkRangeInc 7669 12 = true := by decide
private theorem checkInc_7681_7697 : checkRangeInc 7681 16 = true := by decide
private theorem checkInc_7697_7711 : checkRangeInc 7697 14 = true := by decide
private theorem checkInc_7711_7727 : checkRangeInc 7711 16 = true := by decide
private theorem checkInc_7727_7739 : checkRangeInc 7727 12 = true := by decide
private theorem checkInc_7739_7752 : checkRangeInc 7739 13 = true := by decide

/-- No odd integer `n ∈ [7550, 7752)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_7550_7752 {n : ℕ}
    (hlo : 7550 ≤ n) (hhi : n < 7752) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_7567 : n < 7567
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 7550) (by decide : 7550 + 17 ≤ 32768)
      checkInc_7550_7567 n hlo (by omega) hodd hndvd
  · have hlo : 7567 ≤ n := by omega
    by_cases hlt_7579 : n < 7579
    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
        (by decide : 2 ≤ 7567) (by decide : 7567 + 12 ≤ 32768)
        checkInc_7567_7579 n hlo (by omega) hodd hndvd
    · have hlo : 7579 ≤ n := by omega
      by_cases hlt_7591 : n < 7591
      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
          (by decide : 2 ≤ 7579) (by decide : 7579 + 12 ≤ 32768)
          checkInc_7579_7591 n hlo (by omega) hodd hndvd
      · have hlo : 7591 ≤ n := by omega
        by_cases hlt_7607 : n < 7607
        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
            (by decide : 2 ≤ 7591) (by decide : 7591 + 16 ≤ 32768)
            checkInc_7591_7607 n hlo (by omega) hodd hndvd
        · have hlo : 7607 ≤ n := by omega
          by_cases hlt_7621 : n < 7621
          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
              (by decide : 2 ≤ 7607) (by decide : 7607 + 14 ≤ 32768)
              checkInc_7607_7621 n hlo (by omega) hodd hndvd
          · have hlo : 7621 ≤ n := by omega
            by_cases hlt_7639 : n < 7639
            · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                (by decide : 2 ≤ 7621) (by decide : 7621 + 18 ≤ 32768)
                checkInc_7621_7639 n hlo (by omega) hodd hndvd
            · have hlo : 7639 ≤ n := by omega
              by_cases hlt_7651 : n < 7651
              · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                  (by decide : 2 ≤ 7639) (by decide : 7639 + 12 ≤ 32768)
                  checkInc_7639_7651 n hlo (by omega) hodd hndvd
              · have hlo : 7651 ≤ n := by omega
                by_cases hlt_7669 : n < 7669
                · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                    (by decide : 2 ≤ 7651) (by decide : 7651 + 18 ≤ 32768)
                    checkInc_7651_7669 n hlo (by omega) hodd hndvd
                · have hlo : 7669 ≤ n := by omega
                  by_cases hlt_7681 : n < 7681
                  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                      (by decide : 2 ≤ 7669) (by decide : 7669 + 12 ≤ 32768)
                      checkInc_7669_7681 n hlo (by omega) hodd hndvd
                  · have hlo : 7681 ≤ n := by omega
                    by_cases hlt_7697 : n < 7697
                    · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                        (by decide : 2 ≤ 7681) (by decide : 7681 + 16 ≤ 32768)
                        checkInc_7681_7697 n hlo (by omega) hodd hndvd
                    · have hlo : 7697 ≤ n := by omega
                      by_cases hlt_7711 : n < 7711
                      · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                          (by decide : 2 ≤ 7697) (by decide : 7697 + 14 ≤ 32768)
                          checkInc_7697_7711 n hlo (by omega) hodd hndvd
                      · have hlo : 7711 ≤ n := by omega
                        by_cases hlt_7727 : n < 7727
                        · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                            (by decide : 2 ≤ 7711) (by decide : 7711 + 16 ≤ 32768)
                            checkInc_7711_7727 n hlo (by omega) hodd hndvd
                        · have hlo : 7727 ≤ n := by omega
                          by_cases hlt_7739 : n < 7739
                          · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 7727) (by decide : 7727 + 12 ≤ 32768)
                              checkInc_7727_7739 n hlo (by omega) hodd hndvd
                          · have hlo : 7739 ≤ n := by omega
                            exact not_existsNullspaceMatrix_odd_of_checkRangeInc
                              (by decide : 2 ≤ 7739) (by decide : 7739 + 13 ≤ 32768)
                              checkInc_7739_7752 n hlo (by omega) hodd hndvd

end Papers.arxiv_2610_31475
