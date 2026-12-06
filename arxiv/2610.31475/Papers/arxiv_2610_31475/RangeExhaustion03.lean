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
# Odd-Index Exhaustion on `[2680, 3208)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[2680, 3208)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_2680_2712 : checkRangeInc 2680 32 = true := by decide
private theorem checkInc_2712_2744 : checkRangeInc 2712 32 = true := by decide
private theorem checkInc_2744_2776 : checkRangeInc 2744 32 = true := by decide
private theorem checkInc_2776_2808 : checkRangeInc 2776 32 = true := by decide
private theorem checkInc_2808_2840 : checkRangeInc 2808 32 = true := by decide
private theorem checkInc_2840_2872 : checkRangeInc 2840 32 = true := by decide
private theorem checkInc_2872_2904 : checkRangeInc 2872 32 = true := by decide
private theorem checkInc_2904_2936 : checkRangeInc 2904 32 = true := by decide
private theorem checkInc_2936_2968 : checkRangeInc 2936 32 = true := by decide
private theorem checkInc_2968_3000 : checkRangeInc 2968 32 = true := by decide
private theorem checkInc_3000_3032 : checkRangeInc 3000 32 = true := by decide
private theorem checkInc_3032_3064 : checkRangeInc 3032 32 = true := by decide
private theorem checkInc_3064_3096 : checkRangeInc 3064 32 = true := by decide
private theorem checkInc_3096_3128 : checkRangeInc 3096 32 = true := by decide
private theorem checkInc_3128_3160 : checkRangeInc 3128 32 = true := by decide
private theorem checkInc_3160_3192 : checkRangeInc 3160 32 = true := by decide
private theorem checkInc_3192_3208 : checkRangeInc 3192 16 = true := by decide

/-- No odd integer `n ∈ [2680, 3208)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_2680_3208 {n : ℕ}
    (hlo : 2680 ≤ n) (hhi : n < 3208) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_2712 : n < 2712
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2680) (by decide : 2680 + 32 ≤ 32768)
      checkInc_2680_2712 n hlo (by omega) hodd hndvd
  have hlo : 2712 ≤ n := by omega
  by_cases hlt_2744 : n < 2744
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2712) (by decide : 2712 + 32 ≤ 32768)
      checkInc_2712_2744 n hlo (by omega) hodd hndvd
  have hlo : 2744 ≤ n := by omega
  by_cases hlt_2776 : n < 2776
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2744) (by decide : 2744 + 32 ≤ 32768)
      checkInc_2744_2776 n hlo (by omega) hodd hndvd
  have hlo : 2776 ≤ n := by omega
  by_cases hlt_2808 : n < 2808
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2776) (by decide : 2776 + 32 ≤ 32768)
      checkInc_2776_2808 n hlo (by omega) hodd hndvd
  have hlo : 2808 ≤ n := by omega
  by_cases hlt_2840 : n < 2840
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2808) (by decide : 2808 + 32 ≤ 32768)
      checkInc_2808_2840 n hlo (by omega) hodd hndvd
  have hlo : 2840 ≤ n := by omega
  by_cases hlt_2872 : n < 2872
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2840) (by decide : 2840 + 32 ≤ 32768)
      checkInc_2840_2872 n hlo (by omega) hodd hndvd
  have hlo : 2872 ≤ n := by omega
  by_cases hlt_2904 : n < 2904
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2872) (by decide : 2872 + 32 ≤ 32768)
      checkInc_2872_2904 n hlo (by omega) hodd hndvd
  have hlo : 2904 ≤ n := by omega
  by_cases hlt_2936 : n < 2936
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2904) (by decide : 2904 + 32 ≤ 32768)
      checkInc_2904_2936 n hlo (by omega) hodd hndvd
  have hlo : 2936 ≤ n := by omega
  by_cases hlt_2968 : n < 2968
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2936) (by decide : 2936 + 32 ≤ 32768)
      checkInc_2936_2968 n hlo (by omega) hodd hndvd
  have hlo : 2968 ≤ n := by omega
  by_cases hlt_3000 : n < 3000
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 2968) (by decide : 2968 + 32 ≤ 32768)
      checkInc_2968_3000 n hlo (by omega) hodd hndvd
  have hlo : 3000 ≤ n := by omega
  by_cases hlt_3032 : n < 3032
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3000) (by decide : 3000 + 32 ≤ 32768)
      checkInc_3000_3032 n hlo (by omega) hodd hndvd
  have hlo : 3032 ≤ n := by omega
  by_cases hlt_3064 : n < 3064
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3032) (by decide : 3032 + 32 ≤ 32768)
      checkInc_3032_3064 n hlo (by omega) hodd hndvd
  have hlo : 3064 ≤ n := by omega
  by_cases hlt_3096 : n < 3096
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3064) (by decide : 3064 + 32 ≤ 32768)
      checkInc_3064_3096 n hlo (by omega) hodd hndvd
  have hlo : 3096 ≤ n := by omega
  by_cases hlt_3128 : n < 3128
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3096) (by decide : 3096 + 32 ≤ 32768)
      checkInc_3096_3128 n hlo (by omega) hodd hndvd
  have hlo : 3128 ≤ n := by omega
  by_cases hlt_3160 : n < 3160
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3128) (by decide : 3128 + 32 ≤ 32768)
      checkInc_3128_3160 n hlo (by omega) hodd hndvd
  have hlo : 3160 ≤ n := by omega
  by_cases hlt_3192 : n < 3192
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 3160) (by decide : 3160 + 32 ≤ 32768)
      checkInc_3160_3192 n hlo (by omega) hodd hndvd
  have hlo : 3192 ≤ n := by omega
  exact not_existsNullspaceMatrix_odd_of_checkRangeInc
    (by decide : 2 ≤ 3192) (by decide : 3192 + 16 ≤ 32768)
    checkInc_3192_3208 n hlo hhi hodd hndvd

end Papers.arxiv_2610_31475
