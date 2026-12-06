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
# Odd-Index Exhaustion on `[2018, 2680)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[2018, 2680)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_2018_2050 : checkRangeInc 2018 32 = true := by decide
private theorem checkInc_2050_2082 : checkRangeInc 2050 32 = true := by decide
private theorem checkInc_2082_2114 : checkRangeInc 2082 32 = true := by decide
private theorem checkInc_2114_2146 : checkRangeInc 2114 32 = true := by decide
private theorem checkInc_2146_2178 : checkRangeInc 2146 32 = true := by decide
private theorem checkInc_2178_2210 : checkRangeInc 2178 32 = true := by decide
private theorem checkInc_2210_2242 : checkRangeInc 2210 32 = true := by decide
private theorem checkInc_2242_2274 : checkRangeInc 2242 32 = true := by decide
private theorem checkInc_2274_2306 : checkRangeInc 2274 32 = true := by decide
private theorem checkInc_2306_2338 : checkRangeInc 2306 32 = true := by decide
private theorem checkInc_2338_2370 : checkRangeInc 2338 32 = true := by decide
private theorem checkInc_2370_2402 : checkRangeInc 2370 32 = true := by decide
private theorem checkInc_2402_2434 : checkRangeInc 2402 32 = true := by decide
private theorem checkInc_2434_2466 : checkRangeInc 2434 32 = true := by decide
private theorem checkInc_2466_2498 : checkRangeInc 2466 32 = true := by decide
private theorem checkInc_2498_2530 : checkRangeInc 2498 32 = true := by decide
private theorem checkInc_2530_2562 : checkRangeInc 2530 32 = true := by decide
private theorem checkInc_2562_2594 : checkRangeInc 2562 32 = true := by decide
private theorem checkInc_2594_2626 : checkRangeInc 2594 32 = true := by decide
private theorem checkInc_2626_2658 : checkRangeInc 2626 32 = true := by decide
private theorem checkInc_2658_2680 : checkRangeInc 2658 22 = true := by decide

/-- No odd integer `n ∈ [2018, 2680)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_2018_2680 {n : ℕ}
    (hlo : 2018 ≤ n) (hhi : n < 2680) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_2050 : n < 2050
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2018) (by decide : 2018 + 32 ≤ 32768)
      checkInc_2018_2050 n hlo (by omega) hodd hndvd
  have hlo : 2050 ≤ n := by omega
  by_cases hlt_2082 : n < 2082
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2050) (by decide : 2050 + 32 ≤ 32768)
      checkInc_2050_2082 n hlo (by omega) hodd hndvd
  have hlo : 2082 ≤ n := by omega
  by_cases hlt_2114 : n < 2114
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2082) (by decide : 2082 + 32 ≤ 32768)
      checkInc_2082_2114 n hlo (by omega) hodd hndvd
  have hlo : 2114 ≤ n := by omega
  by_cases hlt_2146 : n < 2146
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2114) (by decide : 2114 + 32 ≤ 32768)
      checkInc_2114_2146 n hlo (by omega) hodd hndvd
  have hlo : 2146 ≤ n := by omega
  by_cases hlt_2178 : n < 2178
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2146) (by decide : 2146 + 32 ≤ 32768)
      checkInc_2146_2178 n hlo (by omega) hodd hndvd
  have hlo : 2178 ≤ n := by omega
  by_cases hlt_2210 : n < 2210
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2178) (by decide : 2178 + 32 ≤ 32768)
      checkInc_2178_2210 n hlo (by omega) hodd hndvd
  have hlo : 2210 ≤ n := by omega
  by_cases hlt_2242 : n < 2242
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2210) (by decide : 2210 + 32 ≤ 32768)
      checkInc_2210_2242 n hlo (by omega) hodd hndvd
  have hlo : 2242 ≤ n := by omega
  by_cases hlt_2274 : n < 2274
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2242) (by decide : 2242 + 32 ≤ 32768)
      checkInc_2242_2274 n hlo (by omega) hodd hndvd
  have hlo : 2274 ≤ n := by omega
  by_cases hlt_2306 : n < 2306
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2274) (by decide : 2274 + 32 ≤ 32768)
      checkInc_2274_2306 n hlo (by omega) hodd hndvd
  have hlo : 2306 ≤ n := by omega
  by_cases hlt_2338 : n < 2338
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2306) (by decide : 2306 + 32 ≤ 32768)
      checkInc_2306_2338 n hlo (by omega) hodd hndvd
  have hlo : 2338 ≤ n := by omega
  by_cases hlt_2370 : n < 2370
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2338) (by decide : 2338 + 32 ≤ 32768)
      checkInc_2338_2370 n hlo (by omega) hodd hndvd
  have hlo : 2370 ≤ n := by omega
  by_cases hlt_2402 : n < 2402
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2370) (by decide : 2370 + 32 ≤ 32768)
      checkInc_2370_2402 n hlo (by omega) hodd hndvd
  have hlo : 2402 ≤ n := by omega
  by_cases hlt_2434 : n < 2434
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2402) (by decide : 2402 + 32 ≤ 32768)
      checkInc_2402_2434 n hlo (by omega) hodd hndvd
  have hlo : 2434 ≤ n := by omega
  by_cases hlt_2466 : n < 2466
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2434) (by decide : 2434 + 32 ≤ 32768)
      checkInc_2434_2466 n hlo (by omega) hodd hndvd
  have hlo : 2466 ≤ n := by omega
  by_cases hlt_2498 : n < 2498
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2466) (by decide : 2466 + 32 ≤ 32768)
      checkInc_2466_2498 n hlo (by omega) hodd hndvd
  have hlo : 2498 ≤ n := by omega
  by_cases hlt_2530 : n < 2530
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2498) (by decide : 2498 + 32 ≤ 32768)
      checkInc_2498_2530 n hlo (by omega) hodd hndvd
  have hlo : 2530 ≤ n := by omega
  by_cases hlt_2562 : n < 2562
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2530) (by decide : 2530 + 32 ≤ 32768)
      checkInc_2530_2562 n hlo (by omega) hodd hndvd
  have hlo : 2562 ≤ n := by omega
  by_cases hlt_2594 : n < 2594
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2562) (by decide : 2562 + 32 ≤ 32768)
      checkInc_2562_2594 n hlo (by omega) hodd hndvd
  have hlo : 2594 ≤ n := by omega
  by_cases hlt_2626 : n < 2626
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2594) (by decide : 2594 + 32 ≤ 32768)
      checkInc_2594_2626 n hlo (by omega) hodd hndvd
  have hlo : 2626 ≤ n := by omega
  by_cases hlt_2658 : n < 2658
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2626) (by decide : 2626 + 32 ≤ 32768)
      checkInc_2626_2658 n hlo (by omega) hodd hndvd
  have hlo : 2658 ≤ n := by omega
  exact not_existsNullspaceMatrix_odd_of_checkRangeInc
    (by decide : 2 ≤ 2658) (by decide : 2658 + 22 ≤ 32768)
    checkInc_2658_2680 n hlo hhi hodd hndvd

end Papers.arxiv_2610_31475
