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
# Odd-Index Exhaustion on `[3208, 3668)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[3208, 3668)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_3208_3240 : checkRangeInc 3208 32 = true := by decide
private theorem checkInc_3240_3272 : checkRangeInc 3240 32 = true := by decide
private theorem checkInc_3272_3304 : checkRangeInc 3272 32 = true := by decide
private theorem checkInc_3304_3336 : checkRangeInc 3304 32 = true := by decide
private theorem checkInc_3336_3368 : checkRangeInc 3336 32 = true := by decide
private theorem checkInc_3368_3400 : checkRangeInc 3368 32 = true := by decide
private theorem checkInc_3400_3432 : checkRangeInc 3400 32 = true := by decide
private theorem checkInc_3432_3464 : checkRangeInc 3432 32 = true := by decide
private theorem checkInc_3464_3496 : checkRangeInc 3464 32 = true := by decide
private theorem checkInc_3496_3528 : checkRangeInc 3496 32 = true := by decide
private theorem checkInc_3528_3560 : checkRangeInc 3528 32 = true := by decide
private theorem checkInc_3560_3592 : checkRangeInc 3560 32 = true := by decide
private theorem checkInc_3592_3624 : checkRangeInc 3592 32 = true := by decide
private theorem checkInc_3624_3656 : checkRangeInc 3624 32 = true := by decide
private theorem checkInc_3656_3668 : checkRangeInc 3656 12 = true := by decide

/-- No odd integer `n ∈ [3208, 3668)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_3208_3668 {n : ℕ}
    (hlo : 3208 ≤ n) (hhi : n < 3668) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_3240 : n < 3240
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3208) (by decide : 3208 + 32 ≤ 32768)
      checkInc_3208_3240 n hlo (by omega) hodd hndvd
  have hlo : 3240 ≤ n := by omega
  by_cases hlt_3272 : n < 3272
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3240) (by decide : 3240 + 32 ≤ 32768)
      checkInc_3240_3272 n hlo (by omega) hodd hndvd
  have hlo : 3272 ≤ n := by omega
  by_cases hlt_3304 : n < 3304
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3272) (by decide : 3272 + 32 ≤ 32768)
      checkInc_3272_3304 n hlo (by omega) hodd hndvd
  have hlo : 3304 ≤ n := by omega
  by_cases hlt_3336 : n < 3336
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3304) (by decide : 3304 + 32 ≤ 32768)
      checkInc_3304_3336 n hlo (by omega) hodd hndvd
  have hlo : 3336 ≤ n := by omega
  by_cases hlt_3368 : n < 3368
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3336) (by decide : 3336 + 32 ≤ 32768)
      checkInc_3336_3368 n hlo (by omega) hodd hndvd
  have hlo : 3368 ≤ n := by omega
  by_cases hlt_3400 : n < 3400
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3368) (by decide : 3368 + 32 ≤ 32768)
      checkInc_3368_3400 n hlo (by omega) hodd hndvd
  have hlo : 3400 ≤ n := by omega
  by_cases hlt_3432 : n < 3432
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3400) (by decide : 3400 + 32 ≤ 32768)
      checkInc_3400_3432 n hlo (by omega) hodd hndvd
  have hlo : 3432 ≤ n := by omega
  by_cases hlt_3464 : n < 3464
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3432) (by decide : 3432 + 32 ≤ 32768)
      checkInc_3432_3464 n hlo (by omega) hodd hndvd
  have hlo : 3464 ≤ n := by omega
  by_cases hlt_3496 : n < 3496
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3464) (by decide : 3464 + 32 ≤ 32768)
      checkInc_3464_3496 n hlo (by omega) hodd hndvd
  have hlo : 3496 ≤ n := by omega
  by_cases hlt_3528 : n < 3528
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3496) (by decide : 3496 + 32 ≤ 32768)
      checkInc_3496_3528 n hlo (by omega) hodd hndvd
  have hlo : 3528 ≤ n := by omega
  by_cases hlt_3560 : n < 3560
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3528) (by decide : 3528 + 32 ≤ 32768)
      checkInc_3528_3560 n hlo (by omega) hodd hndvd
  have hlo : 3560 ≤ n := by omega
  by_cases hlt_3592 : n < 3592
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3560) (by decide : 3560 + 32 ≤ 32768)
      checkInc_3560_3592 n hlo (by omega) hodd hndvd
  have hlo : 3592 ≤ n := by omega
  by_cases hlt_3624 : n < 3624
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3592) (by decide : 3592 + 32 ≤ 32768)
      checkInc_3592_3624 n hlo (by omega) hodd hndvd
  have hlo : 3624 ≤ n := by omega
  by_cases hlt_3656 : n < 3656
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3624) (by decide : 3624 + 32 ≤ 32768)
      checkInc_3624_3656 n hlo (by omega) hodd hndvd
  have hlo : 3656 ≤ n := by omega
  exact not_existsNullspaceMatrix_odd_of_checkRangeInc
    (by decide : 2 ≤ 3656) (by decide : 3656 + 12 ≤ 32768)
    checkInc_3656_3668 n hlo hhi hodd hndvd

end Papers.arxiv_2610_31475
