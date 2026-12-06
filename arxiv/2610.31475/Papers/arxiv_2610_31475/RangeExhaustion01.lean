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
# Odd-Index Exhaustion on `[1000, 2018)`

Exhaustive $\mathbb{F}_2[X]$ coprimality verification for all odd integers in `[1000, 2018)`
not divisible by any element of `tenThousandNullspacePrimes`.
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

private theorem checkInc_1000_1032 : checkRangeInc 1000 32 = true := by decide
private theorem checkInc_1032_1064 : checkRangeInc 1032 32 = true := by decide
private theorem checkInc_1064_1096 : checkRangeInc 1064 32 = true := by decide
private theorem checkInc_1096_1128 : checkRangeInc 1096 32 = true := by decide
private theorem checkInc_1128_1160 : checkRangeInc 1128 32 = true := by decide
private theorem checkInc_1160_1192 : checkRangeInc 1160 32 = true := by decide
private theorem checkInc_1192_1224 : checkRangeInc 1192 32 = true := by decide
private theorem checkInc_1224_1256 : checkRangeInc 1224 32 = true := by decide
private theorem checkInc_1256_1288 : checkRangeInc 1256 32 = true := by decide
private theorem checkInc_1288_1320 : checkRangeInc 1288 32 = true := by decide
private theorem checkInc_1320_1352 : checkRangeInc 1320 32 = true := by decide
private theorem checkInc_1352_1384 : checkRangeInc 1352 32 = true := by decide
private theorem checkInc_1384_1416 : checkRangeInc 1384 32 = true := by decide
private theorem checkInc_1416_1448 : checkRangeInc 1416 32 = true := by decide
private theorem checkInc_1448_1480 : checkRangeInc 1448 32 = true := by decide
private theorem checkInc_1480_1512 : checkRangeInc 1480 32 = true := by decide
private theorem checkInc_1512_1544 : checkRangeInc 1512 32 = true := by decide
private theorem checkInc_1544_1576 : checkRangeInc 1544 32 = true := by decide
private theorem checkInc_1576_1608 : checkRangeInc 1576 32 = true := by decide
private theorem checkInc_1608_1640 : checkRangeInc 1608 32 = true := by decide
private theorem checkInc_1640_1672 : checkRangeInc 1640 32 = true := by decide
private theorem checkInc_1672_1704 : checkRangeInc 1672 32 = true := by decide
private theorem checkInc_1704_1736 : checkRangeInc 1704 32 = true := by decide
private theorem checkInc_1736_1768 : checkRangeInc 1736 32 = true := by decide
private theorem checkInc_1768_1800 : checkRangeInc 1768 32 = true := by decide
private theorem checkInc_1800_1832 : checkRangeInc 1800 32 = true := by decide
private theorem checkInc_1832_1864 : checkRangeInc 1832 32 = true := by decide
private theorem checkInc_1864_1896 : checkRangeInc 1864 32 = true := by decide
private theorem checkInc_1896_1928 : checkRangeInc 1896 32 = true := by decide
private theorem checkInc_1928_1960 : checkRangeInc 1928 32 = true := by decide
private theorem checkInc_1960_1992 : checkRangeInc 1960 32 = true := by decide
private theorem checkInc_1992_2018 : checkRangeInc 1992 26 = true := by decide

/-- No odd integer `n ∈ [1000, 2018)` outside `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_odd_Ico_1000_2018 {n : ℕ}
    (hlo : 1000 ≤ n) (hhi : n < 2018) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases hlt_1032 : n < 1032
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1000) (by decide : 1000 + 32 ≤ 32768)
      checkInc_1000_1032 n hlo (by omega) hodd hndvd
  have hlo : 1032 ≤ n := by omega
  by_cases hlt_1064 : n < 1064
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1032) (by decide : 1032 + 32 ≤ 32768)
      checkInc_1032_1064 n hlo (by omega) hodd hndvd
  have hlo : 1064 ≤ n := by omega
  by_cases hlt_1096 : n < 1096
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1064) (by decide : 1064 + 32 ≤ 32768)
      checkInc_1064_1096 n hlo (by omega) hodd hndvd
  have hlo : 1096 ≤ n := by omega
  by_cases hlt_1128 : n < 1128
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1096) (by decide : 1096 + 32 ≤ 32768)
      checkInc_1096_1128 n hlo (by omega) hodd hndvd
  have hlo : 1128 ≤ n := by omega
  by_cases hlt_1160 : n < 1160
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1128) (by decide : 1128 + 32 ≤ 32768)
      checkInc_1128_1160 n hlo (by omega) hodd hndvd
  have hlo : 1160 ≤ n := by omega
  by_cases hlt_1192 : n < 1192
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1160) (by decide : 1160 + 32 ≤ 32768)
      checkInc_1160_1192 n hlo (by omega) hodd hndvd
  have hlo : 1192 ≤ n := by omega
  by_cases hlt_1224 : n < 1224
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1192) (by decide : 1192 + 32 ≤ 32768)
      checkInc_1192_1224 n hlo (by omega) hodd hndvd
  have hlo : 1224 ≤ n := by omega
  by_cases hlt_1256 : n < 1256
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1224) (by decide : 1224 + 32 ≤ 32768)
      checkInc_1224_1256 n hlo (by omega) hodd hndvd
  have hlo : 1256 ≤ n := by omega
  by_cases hlt_1288 : n < 1288
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1256) (by decide : 1256 + 32 ≤ 32768)
      checkInc_1256_1288 n hlo (by omega) hodd hndvd
  have hlo : 1288 ≤ n := by omega
  by_cases hlt_1320 : n < 1320
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1288) (by decide : 1288 + 32 ≤ 32768)
      checkInc_1288_1320 n hlo (by omega) hodd hndvd
  have hlo : 1320 ≤ n := by omega
  by_cases hlt_1352 : n < 1352
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1320) (by decide : 1320 + 32 ≤ 32768)
      checkInc_1320_1352 n hlo (by omega) hodd hndvd
  have hlo : 1352 ≤ n := by omega
  by_cases hlt_1384 : n < 1384
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1352) (by decide : 1352 + 32 ≤ 32768)
      checkInc_1352_1384 n hlo (by omega) hodd hndvd
  have hlo : 1384 ≤ n := by omega
  by_cases hlt_1416 : n < 1416
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1384) (by decide : 1384 + 32 ≤ 32768)
      checkInc_1384_1416 n hlo (by omega) hodd hndvd
  have hlo : 1416 ≤ n := by omega
  by_cases hlt_1448 : n < 1448
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1416) (by decide : 1416 + 32 ≤ 32768)
      checkInc_1416_1448 n hlo (by omega) hodd hndvd
  have hlo : 1448 ≤ n := by omega
  by_cases hlt_1480 : n < 1480
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1448) (by decide : 1448 + 32 ≤ 32768)
      checkInc_1448_1480 n hlo (by omega) hodd hndvd
  have hlo : 1480 ≤ n := by omega
  by_cases hlt_1512 : n < 1512
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1480) (by decide : 1480 + 32 ≤ 32768)
      checkInc_1480_1512 n hlo (by omega) hodd hndvd
  have hlo : 1512 ≤ n := by omega
  by_cases hlt_1544 : n < 1544
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1512) (by decide : 1512 + 32 ≤ 32768)
      checkInc_1512_1544 n hlo (by omega) hodd hndvd
  have hlo : 1544 ≤ n := by omega
  by_cases hlt_1576 : n < 1576
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1544) (by decide : 1544 + 32 ≤ 32768)
      checkInc_1544_1576 n hlo (by omega) hodd hndvd
  have hlo : 1576 ≤ n := by omega
  by_cases hlt_1608 : n < 1608
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1576) (by decide : 1576 + 32 ≤ 32768)
      checkInc_1576_1608 n hlo (by omega) hodd hndvd
  have hlo : 1608 ≤ n := by omega
  by_cases hlt_1640 : n < 1640
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1608) (by decide : 1608 + 32 ≤ 32768)
      checkInc_1608_1640 n hlo (by omega) hodd hndvd
  have hlo : 1640 ≤ n := by omega
  by_cases hlt_1672 : n < 1672
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1640) (by decide : 1640 + 32 ≤ 32768)
      checkInc_1640_1672 n hlo (by omega) hodd hndvd
  have hlo : 1672 ≤ n := by omega
  by_cases hlt_1704 : n < 1704
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1672) (by decide : 1672 + 32 ≤ 32768)
      checkInc_1672_1704 n hlo (by omega) hodd hndvd
  have hlo : 1704 ≤ n := by omega
  by_cases hlt_1736 : n < 1736
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1704) (by decide : 1704 + 32 ≤ 32768)
      checkInc_1704_1736 n hlo (by omega) hodd hndvd
  have hlo : 1736 ≤ n := by omega
  by_cases hlt_1768 : n < 1768
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1736) (by decide : 1736 + 32 ≤ 32768)
      checkInc_1736_1768 n hlo (by omega) hodd hndvd
  have hlo : 1768 ≤ n := by omega
  by_cases hlt_1800 : n < 1800
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1768) (by decide : 1768 + 32 ≤ 32768)
      checkInc_1768_1800 n hlo (by omega) hodd hndvd
  have hlo : 1800 ≤ n := by omega
  by_cases hlt_1832 : n < 1832
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1800) (by decide : 1800 + 32 ≤ 32768)
      checkInc_1800_1832 n hlo (by omega) hodd hndvd
  have hlo : 1832 ≤ n := by omega
  by_cases hlt_1864 : n < 1864
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1832) (by decide : 1832 + 32 ≤ 32768)
      checkInc_1832_1864 n hlo (by omega) hodd hndvd
  have hlo : 1864 ≤ n := by omega
  by_cases hlt_1896 : n < 1896
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1864) (by decide : 1864 + 32 ≤ 32768)
      checkInc_1864_1896 n hlo (by omega) hodd hndvd
  have hlo : 1896 ≤ n := by omega
  by_cases hlt_1928 : n < 1928
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1896) (by decide : 1896 + 32 ≤ 32768)
      checkInc_1896_1928 n hlo (by omega) hodd hndvd
  have hlo : 1928 ≤ n := by omega
  by_cases hlt_1960 : n < 1960
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1928) (by decide : 1928 + 32 ≤ 32768)
      checkInc_1928_1960 n hlo (by omega) hodd hndvd
  have hlo : 1960 ≤ n := by omega
  by_cases hlt_1992 : n < 1992
  · exact not_existsNullspaceMatrix_odd_of_checkRangeInc
      (by decide : 2 ≤ 1960) (by decide : 1960 + 32 ≤ 32768)
      checkInc_1960_1992 n hlo (by omega) hodd hndvd
  have hlo : 1992 ≤ n := by omega
  exact not_existsNullspaceMatrix_odd_of_checkRangeInc
    (by decide : 2 ≤ 1992) (by decide : 1992 + 26 ≤ 32768)
    checkInc_1992_2018 n hlo hhi hodd hndvd

end Papers.arxiv_2610_31475
