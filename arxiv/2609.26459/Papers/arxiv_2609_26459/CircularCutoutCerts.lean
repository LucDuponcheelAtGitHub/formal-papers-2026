module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26459.CircularCutoutApprox

/-!
# Exact Integer Gram and Spectral Certificates on `circularCutoutMask`

Decides exact integer inner-product Gram matrices, lower-bound Rayleigh certificates, and
Gershgorin congruence upper-bound certificates for the six $D_4$ symmetry sectors of `kMaskTilde`
on `circularCutoutMask`, and converts them into `Matrix.PosDef` / `Matrix.PosSemidef` witnesses.

## Main declarations

- `TensorGrid.qDot24_eSp_eq`, `TensorGrid.qDot24_eSm_eq`, `TensorGrid.qDot24_aSp_eq`,
  `TensorGrid.qDot24_aSm_eq`, `TensorGrid.qDot24_odd_eq`.
- `TensorGrid.geSp_isSymm`, `TensorGrid.geSm_isSymm`, `TensorGrid.gaSp_isSymm`,
  `TensorGrid.gaSm_isSymm`, `TensorGrid.godd_isSymm`.
- `TensorGrid.lower_eSp_cert`, `TensorGrid.lower_aSp_cert`, `TensorGrid.lower_aSm_cert`,
  `TensorGrid.lower_odd0_cert`, `TensorGrid.lower_odd2_cert`.
- `TensorGrid.upper_eSp_cert`, `TensorGrid.upper_aSp_cert`, `TensorGrid.upper_aSm_cert`,
  `TensorGrid.upper_odd_cert`, `TensorGrid.eSm_trace_cert`.

## Source correspondence

- Supporting exact-arithmetic spectral certificates for Section 3 (`lines 431--434`) of
  `arXiv:2609.26459`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

namespace TensorGrid

section CircularCutoutCerts

/-! ### 1. Exact Integer Certificate Tables -/

/-- Integer Gram matrix `4^8 * G` for the `eSp` (`+1` rotation, `+1` diagonal) sector. -/
def geSpArr : List (List ℤ) :=
  [
    [164479769354, -121030339764, -17059495456, 3833966046, -24333977420, -1919272952,
      3772167892, 2194168696, 2063057252, 224627856],
    [-121030339764, 192078801890, -29344770726, -1519872310, -30198221064, -12327724112,
      207280984, -426632776, 844297250, 178579946],
    [-17059495456, -29344770726, 74421404452, -5628404878, -10880476376, -10432132076,
      -2936641250, -1856096228, -611727056, 44038250],
    [3833966046, -1519872310, -5628404878, 12000129906, -1871003056, -3478339236, -1611762778,
      -637084760, -261555006, 36526362],
    [-24333977420, -30198221064, -10880476376, -1871003056, 73936761646, -6952269418,
      -1188896810, -1360746272, -538458464, -52294412],
    [-1919272952, -12327724112, -10432132076, -3478339236, -6952269418, 39198009814,
      -2777398122, -2447415072, -1378296512, -177984766],
    [3772167892, 207280984, -2936641250, -1611762778, -1188896810, -2777398122, 6916302794,
      -860551850, -576949798, -73427376],
    [2194168696, -426632776, -1856096228, -637084760, -1360746272, -2447415072, -860551850,
      6103890568, -605406202, -108427893],
    [2063057252, 844297250, -611727056, -261555006, -538458464, -1378296512, -576949798,
      -605406202, 1843541008, -102864760],
    [224627856, 178579946, 44038250, 36526362, -52294412, -177984766, -73427376, -108427893,
      -102864760, 171608365]
  ]

/-- Lower-bound Rayleigh test vector for the `eSp` sector. -/
def zeSpArr : List ℤ :=
  [53, -25, 0, 1, -4, 1, 0, 1, 0, 0]

/-- Deflation test vector for the `eSp` sector upper bound. -/
def ueSpArr : List ℤ :=
  [53, -50, -1, 1, -4, 1, 1, 1, 0, 0]

/-- Scaling denominator `c4eSp` for the `eSp` deflation vector. -/
@[expose] def c4eSp : ℤ := 527

/-- Integer congruence preconditioning matrix for the `eSp` sector upper bound. -/
def PeSpArr : List (List ℤ) :=
  [
    [-1, 3, 6, 23, 24, 0, -6, 29, 115, -34],
    [1, 9, 15, 53, 52, 0, -16, 75, -55, -42],
    [5, 17, 20, 57, 67, 1, 17, -87, -2, 5],
    [14, 53, 106, -46, -1, 0, -2, 5, 1, -2],
    [2, 6, 7, 24, 21, 0, -6, 40, 14, 116],
    [10, 23, 23, 84, -91, -1, -4, -5, 0, -2],
    [26, 108, -62, -12, 4, 0, -2, 4, 1, -2],
    [1, 2, 1, 3, -3, 3, 125, 25, -1, -2],
    [124, -31, -2, -2, 3, 0, -1, 1, 1, -1],
    [0, 0, 0, 0, -1, 128, -3, 1, 0, 0]
  ]

/-- Integer Gram matrix `4^8 * G` for the `eSm` (`+1` rotation, `-1` diagonal) sector. -/
def geSmArr : List (List ℤ) :=
  [
    [142139580956, -1441141922, -814661594, -796561496, -488005616, -124133220],
    [-1441141922, 29839926430, -840544712, -954665306, -625289764, -153957078],
    [-814661594, -840544712, 3789731746, -501156544, -335082958, -84745610],
    [-796561496, -954665306, -501156544, 11642527324, -377810454, -83939464],
    [-488005616, -625289764, -335082958, -377810454, 1389528260, -68137508],
    [-124133220, -153957078, -84745610, -83939464, -68137508, 342979674]
  ]

/-- Integer Gram matrix `4^8 * G` for the `aSp` (`-1` rotation, `+1` diagonal) sector. -/
def gaSpArr : List (List ℤ) :=
  [
    [176121887771, -14374144784, -5267084914, -929322882, -6070061298, -4156741004,
      -538070986, -570054699, -1469910, 45441076],
    [-14374144784, 117859335764, -9754623930, -1890803566, -10849583860, -7702629748,
      -1165670976, -1152351418, -121871844, 60823972],
    [-5267084914, -9754623930, 27559707634, -843484532, -4249595622, -3259368142, -623028388,
      -547638072, -143064510, 9555480],
    [-929322882, -1890803566, -843484532, 3971496050, -826838296, -747161608, -213435014,
      -148510794, -65634650, -3079044],
    [-6070061298, -10849583860, -4249595622, -826838296, 23057535179, -3594527338, -660344830,
      -587347050, -129030886, 11848506],
    [-4156741004, -7702629748, -3259368142, -747161608, -3594527338, 9293139124, -635872226,
      -582216062, -231606244, -14230248],
    [-538070986, -1165670976, -623028388, -213435014, -660344830, -635872226, 1436922284,
      -157772854, -96598004, -13932980],
    [-570054699, -1152351418, -547638072, -148510794, -587347050, -582216062, -157772854,
      1199142222, -81203606, -11943555],
    [-1469910, -121871844, -143064510, -65634650, -129030886, -231606244, -96598004,
      -81203606, 295205454, -12949692],
    [45441076, 60823972, 9555480, -3079044, 11848506, -14230248, -13932980, -11943555,
      -12949692, 21182180]
  ]

/-- Lower-bound Rayleigh test vector for the `aSp` sector. -/
def zaSpArr : List ℤ :=
  [64, -4, -1, 0, -2, -1, 0, 0, 0, 0]

/-- Deflation test vector for the `aSp` sector upper bound. -/
def uaSpArr : List ℤ :=
  [64, -7, -2, 0, -2, -1, 0, 0, 0, 0]

/-- Scaling denominator `c4aSp` for the `aSp` deflation vector. -/
@[expose] def c4aSp : ℤ := 468

/-- Integer congruence preconditioning matrix for the `aSp` sector upper bound. -/
def PaSpArr : List (List ℤ) :=
  [
    [0, 1, 1, 1, 1, 0, 1, 4, 64, 5],
    [1, 2, 3, 6, 6, 0, 2, 19, -6, 60],
    [1, 4, 5, 13, 62, 0, -1, -8, 0, -5],
    [3, 10, 60, -18, -2, 0, 0, -1, 0, -1],
    [1, 1, 2, 4, 5, 0, 2, 60, -2, -20],
    [4, 10, 15, 59, -15, 0, -1, -5, -1, -3],
    [10, 61, -14, -8, -2, 0, 0, -1, 0, 0],
    [0, 0, 0, 1, 1, 1, 64, -3, -1, -1],
    [63, -11, -2, -2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 64, -1, 0, 0, 0]
  ]

/-- Integer Gram matrix `4^8 * G` for the `aSm` (`-1` rotation, `-1` diagonal) sector. -/
def gaSmArr : List (List ℤ) :=
  [
    [289414711570, -25506224822, -9064208094, -9433228640, -3949287096, -541697986],
    [-25506224822, 65644729668, -9754519382, -9578866524, -4322636486, -662442464],
    [-9064208094, -9754519382, 11101618482, -3780938500, -1968922670, -349631506],
    [-9433228640, -9578866524, -3780938500, 44640994902, -1700481194, -342807188],
    [-3949287096, -4322636486, -1968922670, -1700481194, 7125480442, -220980266],
    [-541697986, -662442464, -349631506, -342807188, -220980266, 2277252580]
  ]

/-- Lower-bound Rayleigh test vector for the `aSm` sector. -/
def zaSmArr : List ℤ :=
  [45, -5, -1, -1, -1, 0]

/-- Deflation test vector for the `aSm` sector upper bound. -/
def uaSmArr : List ℤ :=
  [90, -10, -3, -3, -1, 0]

/-- Scaling denominator `c4aSm` for the `aSm` deflation vector. -/
@[expose] def c4aSm : ℤ := 449

/-- Integer congruence preconditioning matrix for the `aSm` sector upper bound. -/
def PaSmArr : List (List ℤ) :=
  [
    [1, 2, 0, 5, 64, 6],
    [5, 12, 7, 20, -7, 58],
    [13, 37, 48, -15, 1, -9],
    [4, 9, 6, 58, -2, -23],
    [14, 46, -41, -5, -1, -4],
    [61, -20, -2, -1, -1, 0]
  ]

/-- Integer Gram matrix `4^8 * G` for the `odd` (`R^2 = -I`, `Sx = +I`) sector. -/
def goddArr : List (List ℤ) :=
  [
    [194916503843, -30410956117, -8091019041, -123150624, -21150867144, -15410840530,
      -3433698372, 340033934, -5653239384, -3477539844, -212580128, 389094616, -535910272,
      -34155184, 292180571, 158603512],
    [-30410956117, 65682264914, -8714673258, -1245457438, -15410840530, -12336179686,
      -3733054672, -278180726, -3477539844, -2343314382, -335060702, 172971224, -34155184,
      199186942, 246086747, 110924471],
    [-8091019041, -8714673258, 15575095476, -1313052442, -3433698372, -3733054672,
      -1944287720, -563061256, -212580128, -335060702, -214927310, -56819892, 292180571,
      246086747, 95322042, 25997492],
    [-123150624, -1245457438, -1313052442, 2048256962, 340033934, -278180726, -563061256,
      -304751722, 389094616, 172971224, -56819892, -55349416, 158603512, 110924471, 25997492,
      2547248],
    [-21150867144, -15410840530, -3433698372, 340033934, 110988725995, -9389507648,
      -1997562543, 225657002, -4871827423, -3443048854, -654783542, 121814447, -1063352166,
      -735352908, -88715439, 48981212],
    [-15410840530, -12336179686, -3733054672, -278180726, -9389507648, 40696441432,
      -2275349995, -207338782, -3443048854, -2657935383, -763413272, -42007266, -735352908,
      -505977191, -127084579, 4077724],
    [-3433698372, -3733054672, -1944287720, -563061256, -1997562543, -2275349995, 9391260677,
      -351753115, -654783542, -763413272, -421459347, -131169672, -88715439, -127084579,
      -75483833, -27184795],
    [340033934, -278180726, -563061256, -304751722, 225657002, -207338782, -351753115,
      1233714352, 121814447, -42007266, -131169672, -72109311, 48981212, 4077724, -27184795,
      -15209436],
    [-5653239384, -3477539844, -212580128, 389094616, -4871827423, -3443048854, -654783542,
      121814447, 32946840316, -2224085759, -584013492, -21383903, -1053615220, -830891023,
      -228258056, -10771867],
    [-3477539844, -2343314382, -335060702, 172971224, -3443048854, -2657935383, -763413272,
      -42007266, -2224085759, 12068301698, -664862624, -117670847, -830891023, -692005253,
      -249795583, -40845274],
    [-212580128, -335060702, -214927310, -56819892, -654783542, -763413272, -421459347,
      -131169672, -584013492, -664862624, 2708248070, -110598484, -228258056, -249795583,
      -130287370, -40750357],
    [389094616, 172971224, -56819892, -55349416, 121814447, -42007266, -131169672, -72109311,
      -21383903, -117670847, -110598484, 359621501, -10771867, -40845274, -40750357, -18654675],
    [-535910272, -34155184, 292180571, 158603512, -1063352166, -735352908, -88715439,
      48981212, -1053615220, -830891023, -228258056, -10771867, 5510000227, -415463464,
      -120244024, -8383934],
    [-34155184, 199186942, 246086747, 110924471, -735352908, -505977191, -127084579, 4077724,
      -830891023, -692005253, -249795583, -40845274, -415463464, 1988777888, -130785045,
      -23357842],
    [292180571, 246086747, 95322042, 25997492, -88715439, -127084579, -75483833, -27184795,
      -228258056, -249795583, -130287370, -40750357, -120244024, -130785045, 448878285,
      -19653590],
    [158603512, 110924471, 25997492, 2547248, 48981212, 4077724, -27184795, -15209436,
      -10771867, -40845274, -40750357, -18654675, -8383934, -23357842, -19653590, 60315904]
  ]

/-- Rank-1 lower-bound Rayleigh test vector for the `odd` sector. -/
def z0oddArr : List ℤ :=
  [62, -12, -2, 0, -11, -4, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0]

/-- Rank-2 lower-bound Rayleigh test matrix for the `odd` sector. -/
def ZoddArr : List (List ℤ) :=
  [
    [62, -12, -2, 0, -11, -4, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0],
    [7, -21, -1, 0, 60, -5, 0, 0, -3, -2, 0, 0, -1, 0, 0, 0]
  ]

/-- Deflation test vector for the `odd` sector upper bound. -/
def uoddArr : List ℤ :=
  [62, -12, -2, 0, -11, -4, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0]

/-- Scaling denominator `c4odd` for the `odd` deflation vector. -/
@[expose] def c4odd : ℤ := 371

/-- Integer congruence preconditioning matrix for the `odd` sector upper bound. -/
def PoddArr : List (List ℤ) :=
  [
    [2, 7, 2, 6, 5, 3, 3, 11, -5, 4, 7, 14, -10, 17, 124, 5],
    [6, 16, 4, 13, 9, 7, 5, 24, -12, 8, 17, 31, -31, 102, -25, -40],
    [11, 29, 6, 24, 10, 15, 7, 41, -27, 15, 90, -50, 29, -17, -3, -1],
    [16, 43, 5, 46, -11, 82, -51, -44, 23, 3, -10, 2, 1, -1, 0, 1],
    [3, 8, 3, 6, 6, 2, 3, 12, -5, 6, 6, 17, -12, 27, -15, 121],
    [7, 18, 5, 13, 11, 5, 7, 26, -11, 12, 16, 61, -78, -66, -10, -10],
    [13, 31, 7, 23, 15, 12, 11, 53, -35, -83, -55, -14, 8, -5, -1, -1],
    [20, 46, 6, 45, -81, -72, -4, -8, 6, 1, -2, 1, 0, 0, 0, 0],
    [4, 9, 4, 5, 9, 0, 4, 15, -2, 12, 2, 86, 90, -11, -4, -5],
    [9, 21, 7, 10, 20, -1, 10, 35, -7, 93, -66, -30, 5, -4, -1, -3],
    [17, 34, 11, 16, 41, -5, 92, -66, 6, -5, 2, -3, 0, 0, 0, 0],
    [30, 54, -98, -54, -2, 2, -2, 2, 0, 0, 1, 1, 0, 1, 0, 0],
    [5, 11, 6, 2, 21, -8, 8, 45, 115, -15, 7, -6, 0, 0, 0, -1],
    [13, 24, 14, 2, 78, -61, -70, -25, -9, -6, 5, -4, -1, 1, 0, -1],
    [26, 40, 78, -85, -23, 12, -3, 0, -2, -1, 2, 0, -1, 1, 0, 0],
    [115, -55, 0, 9, -1, 2, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0]
  ]

/-! ### 2. Factored Quadrant Inner Products and Exact Integer Certificates -/

private def eeYArr : List (List ℤ) :=
  [
    [546419, 546419, 546419, 546419, 546419, 546419, 546419, 546419, 546419, 546419, 546419,
      546419, 431562, 323244, 289388, 256988, 226363, 197463, 170567, 170567, 170567, 145603,
      145603, 145603],
    [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, -80206, -139202, -151530, -159630, -163480,
      -163310, -159210, -159210, -159210, -151784, -151784, -151784],
    [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, -39528, -53512, -50568, -44268, -35168, -24118, -12146,
      -12146, -12146, -138, -138, -138],
    [-4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -14490, -12276, -7860, -2640, 2785, 7375,
      10655, 10655, 10655, 12393, 12393, 12393],
    [288868, 288868, 288868, 288868, 288868, 288868, 288868, 288868, 288868, 288868, 288868,
      288868, 232760, 200214, 195725, 193700, 193216, 193215, 192590, 192590, 192590, 190381,
      190381, 190381],
    [153, 153, 153, 153, 153, 153, 153, 153, 153, 153, 153, 153, -27559, -35711, -34639, -33064,
      -31920, -31985, -33810, -33810, -33810, -37382, -37382, -37382],
    [193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, -9995, -9107, -7499, -6194, -5512,
      -5539, -6039, -6039, -6039, -6556, -6556, -6556],
    [83580, 83580, 83580, 83580, 83580, 83580, 83580, 83580, 83580, 83580, 83580, 83580, 69830,
      67331, 67075, 65850, 63146, 58921, 53592, 53592, 53592, 47816, 47816, 47816],
    [72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, -5016, -5142, -5526, -6541, -8153, -9908,
      -11368, -11368, -11368, -12204, -12204, -12204],
    [14064, 14064, 14064, 14064, 14064, 14064, 14064, 14064, 14064, 14064, 14064, 14064, 12164,
      11874, 11298, 10457, 9496, 8767, 8367, 8367, 8367, 8246, 8246, 8246]
  ]

private def ooYArr : List (List ℤ) :=
  [
    [429407, 429407, 429407, 429407, 429407, 429407, 429407, 429407, 429407, 429407, 429407,
      429407, 426162, 404917, 391692, 375051, 355170, 332369, 306769, 306769, 306769, 279213,
      279213, 279213],
    [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, -3799, -26319, -38509, -52312, -66694, -80737,
      -93377, -93377, -93377, -103503, -103503, -103503],
    [62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, -2413, -14250, -19080, -23079, -25476, -25778,
      -23538, -23538, -23538, -18724, -18724, -18724],
    [-38, -38, -38, -38, -38, -38, -38, -38, -38, -38, -38, -38, -1165, -4964, -5654, -5396, -4127,
      -1862, 1018, 1018, 1018, 4006, 4006, 4006],
    [166759, 166759, 166759, 166759, 166759, 166759, 166759, 166759, 166759, 166759, 166759,
      166759, 162254, 138328, 127092, 115643, 105239, 96590, 90349, 90349, 90349, 86628, 86628,
      86628],
    [-151, -151, -151, -151, -151, -151, -151, -151, -151, -151, -151, -151, -3068, -15701, -20153,
      -23470, -25204, -25390, -24284, -24284, -24284, -22515, -22515, -22515],
    [-163, -163, -163, -163, -163, -163, -163, -163, -163, -163, -163, -163, -1492, -5584, -6220,
      -6006, -5088, -3693, -2271, -2271, -2271, -1173, -1173, -1173],
    [36620, 36620, 36620, 36620, 36620, 36620, 36620, 36620, 36620, 36620, 36620, 36620, 34731,
      28001, 26237, 25276, 24987, 24983, 24787, 24787, 24787, 23946, 23946, 23946],
    [-3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -864, -3083, -3335, -3273, -3120, -3090,
      -3342, -3342, -3342, -3864, -3864, -3864],
    [4932, 4932, 4932, 4932, 4932, 4932, 4932, 4932, 4932, 4932, 4932, 4932, 4539, 3782, 3746,
      3742, 3661, 3436, 3112, 3112, 3112, 2788, 2788, 2788]
  ]

/-- Enumeration of unordered pairs `(a, b)` with `0 ≤ a ≤ b < 4`. -/
@[expose] def pairLeIdx : ℕ → ℕ × ℕ
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3) | 4 => (1, 1)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (2, 2) | 8 => (2, 3) | _ => (3, 3)

/-- Enumeration of strictly ordered pairs `(a, b)` with `0 ≤ a < b < 4`. -/
@[expose] def pairLtIdx : ℕ → ℕ × ℕ
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)

private def pairSymIdx (a b : ℕ) : ℕ :=
  let (lo, hi) := if a ≤ b then (a, b) else (b, a)
  match lo, hi with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 6
  | 2, 2 => 7 | 2, 3 => 8 | _, _ => 9

/-- Decidable quadrant membership predicate for `circularCutoutMask` on `Fin 24 × Fin 24`. -/
@[expose] def inQuadMask (x y : ℕ) : Bool :=
  decide (576 ≤ (47 - 2 * (x : ℤ)) ^ 2 + (47 - 2 * (y : ℤ)) ^ 2)

lemma inQuadMask_eq_decide (x y : ℕ) :
    inQuadMask x y = decide (576 ≤ (47 - 2 * (x : ℤ)) ^ 2 + (47 - 2 * (y : ℤ)) ^ 2) := rfl

/-- Integer quadrant dot product over `Fin 24 × Fin 24` restricted to `inQuadMask`. -/
@[expose] def qDot24 (f g : ℕ → ℕ → ℤ) : ℤ :=
  sumNat 24 fun x ↦ sumNat 24 fun y ↦ if inQuadMask x y then f x y * g x y else 0

lemma qDot24_eq_sumNat (f g : ℕ → ℕ → ℤ) :
    qDot24 f g =
      sumNat 24 fun x ↦ sumNat 24 fun y ↦ if inQuadMask x y then f x y * g x y else 0 := rfl

private lemma eeYArr_check :
    allBelow 4 (fun a ↦ allBelow 4 (fun b ↦ allBelow 24 (fun x ↦
      decide (sumNat 24 (fun y ↦
        if inQuadMask x y then ue48Int a y * ue48Int b y else 0) =
          get2D eeYArr (pairSymIdx a b) x)))) = true := by
  decide

private lemma ooYArr_check :
    allBelow 4 (fun a ↦ allBelow 4 (fun b ↦ allBelow 24 (fun x ↦
      decide (sumNat 24 (fun y ↦
        if inQuadMask x y then uo48Int a y * uo48Int b y else 0) =
          get2D ooYArr (pairSymIdx a b) x)))) = true := by
  decide

private def fastProdEE (a₁ b₁ a₂ b₂ : ℕ) : ℤ :=
  sumNat 24 fun x ↦ (ue48Int a₁ x * ue48Int a₂ x) * get2D eeYArr (pairSymIdx b₁ b₂) x

private def fastProdOO (a₁ b₁ a₂ b₂ : ℕ) : ℤ :=
  sumNat 24 fun x ↦ (uo48Int a₁ x * uo48Int a₂ x) * get2D ooYArr (pairSymIdx b₁ b₂) x

private def fastProdEO (a₁ b₁ a₂ b₂ : ℕ) : ℤ :=
  sumNat 24 fun x ↦ (ue48Int a₁ x * ue48Int a₂ x) * get2D ooYArr (pairSymIdx b₁ b₂) x

private def fastESp (i j : ℕ) : ℤ :=
  let (a₁, b₁) := pairLeIdx i
  let (a₂, b₂) := pairLeIdx j
  if a₁ = b₁ then
    if a₂ = b₂ then fastProdEE a₁ a₁ a₂ a₂
    else fastProdEE a₁ a₁ a₂ b₂ + fastProdEE a₁ a₁ b₂ a₂
  else
    if a₂ = b₂ then fastProdEE a₁ b₁ a₂ a₂ + fastProdEE b₁ a₁ a₂ a₂
    else fastProdEE a₁ b₁ a₂ b₂ + fastProdEE a₁ b₁ b₂ a₂ +
      fastProdEE b₁ a₁ a₂ b₂ + fastProdEE b₁ a₁ b₂ a₂

private def fastESm (i j : ℕ) : ℤ :=
  let (a₁, b₁) := pairLtIdx i
  let (a₂, b₂) := pairLtIdx j
  fastProdOO a₁ b₁ a₂ b₂ - fastProdOO a₁ b₁ b₂ a₂ -
    fastProdOO b₁ a₁ a₂ b₂ + fastProdOO b₁ a₁ b₂ a₂

private def fastASp (i j : ℕ) : ℤ :=
  let (a₁, b₁) := pairLeIdx i
  let (a₂, b₂) := pairLeIdx j
  if a₁ = b₁ then
    if a₂ = b₂ then fastProdOO a₁ a₁ a₂ a₂
    else fastProdOO a₁ a₁ a₂ b₂ + fastProdOO a₁ a₁ b₂ a₂
  else
    if a₂ = b₂ then fastProdOO a₁ b₁ a₂ a₂ + fastProdOO b₁ a₁ a₂ a₂
    else fastProdOO a₁ b₁ a₂ b₂ + fastProdOO a₁ b₁ b₂ a₂ +
      fastProdOO b₁ a₁ a₂ b₂ + fastProdOO b₁ a₁ b₂ a₂

private def fastASm (i j : ℕ) : ℤ :=
  let (a₁, b₁) := pairLtIdx i
  let (a₂, b₂) := pairLtIdx j
  fastProdEE a₁ b₁ a₂ b₂ - fastProdEE a₁ b₁ b₂ a₂ -
    fastProdEE b₁ a₁ a₂ b₂ + fastProdEE b₁ a₁ b₂ a₂

private def fastOdd (i j : ℕ) : ℤ :=
  fastProdEO (i / 4) (i % 4) (j / 4) (j % 4)

private lemma geSp_gram_check :
    allBelow 10 (fun i ↦ allBelow 10 (fun j ↦
      decide (fastESp i j = get2D geSpArr i j))) = true := by
  decide

private lemma geSm_gram_check :
    allBelow 6 (fun i ↦ allBelow 6 (fun j ↦
      decide (fastESm i j = get2D geSmArr i j))) = true := by
  decide

private lemma gaSp_gram_check :
    allBelow 10 (fun i ↦ allBelow 10 (fun j ↦
      decide (fastASp i j = get2D gaSpArr i j))) = true := by
  decide

private lemma gaSm_gram_check :
    allBelow 6 (fun i ↦ allBelow 6 (fun j ↦
      decide (fastASm i j = get2D gaSmArr i j))) = true := by
  decide

private lemma godd_gram_check :
    allBelow 16 (fun i ↦ allBelow 16 (fun j ↦
      decide (fastOdd i j = get2D goddArr i j))) = true := by
  decide

/-- Sector rank-1 weight denominator (`1` on diagonal pairs, `2` on off-diagonal pairs). -/
@[expose] def s2LeInt (k : ℕ) : ℤ :=
  let (a, b) := pairLeIdx k
  if a = b then 1 else 2

/-- Constant sector rank-1 weight denominator `2`. -/
@[expose] def s2Const2 (_ : ℕ) : ℤ := 2

/-- Constant sector rank-1 weight denominator `1`. -/
@[expose] def s2Const1 (_ : ℕ) : ℤ := 1

private def lowerCheck1 (G : List (List ℤ)) (z : List ℤ) (s2 : ℕ → ℤ) (L : ℤ) : Bool :=
  let m := z.length
  let Gz (a : ℕ) := sumNat m fun b ↦ get2D G a b * z.getD b 0
  let d := sumNat m fun a ↦ z.getD a 0 * Gz a
  let w := sumNat m fun a ↦ (2 / s2 a) * Gz a ^ 2
  decide (0 < d ∧ 2 * L * 1073741824 * d ≤ w)

private lemma lower_checks_all :
    lowerCheck1 geSpArr zeSpArr s2LeInt 190 = true ∧
    lowerCheck1 gaSpArr zaSpArr s2LeInt 150 = true ∧
    lowerCheck1 gaSmArr zaSmArr s2Const2 130 = true ∧
    lowerCheck1 goddArr z0oddArr s2Const1 180 = true := by
  decide

private def oddGz2 (r a : ℕ) : ℤ :=
  sumNat 16 fun b ↦ get2D goddArr a b * get2D ZoddArr r b

private def oddD2 (r s : ℕ) : ℤ :=
  sumNat 16 fun a ↦ get2D ZoddArr r a * oddGz2 s a

private def oddM2 (r s : ℕ) : ℤ :=
  (sumNat 16 fun a ↦ oddGz2 r a * oddGz2 s a) - 104 * 1073741824 * oddD2 r s

private lemma odd_lower2_check :
    0 < oddD2 0 0 ∧ 0 < oddD2 0 0 * oddD2 1 1 - oddD2 0 1 ^ 2 ∧
    0 ≤ oddM2 0 0 ∧ 0 ≤ oddM2 1 1 ∧ 0 ≤ oddM2 0 0 * oddM2 1 1 - oddM2 0 1 ^ 2 := by
  decide

private def isSymmArr (m : ℕ) (G : List (List ℤ)) : Bool :=
  allBelow m fun i ↦ allBelow m fun j ↦ decide (get2D G i j = get2D G j i)

private lemma gram_symm_all :
    isSymmArr 10 geSpArr = true ∧ isSymmArr 6 geSmArr = true ∧
    isSymmArr 10 gaSpArr = true ∧ isSymmArr 6 gaSmArr = true ∧
    isSymmArr 16 goddArr = true := by
  decide

private def ptpCheck (m : ℕ) (P : List (List ℤ)) (pDen : ℤ) : Bool :=
  allBelow m fun i ↦ decide (sumNat m (fun j ↦
    |sumNat m (fun k ↦ get2D P k i * get2D P k j) -
      (if i = j then pDen ^ 2 else 0)|) < pDen ^ 2)

private lemma ptp_checks_all :
    ptpCheck 10 PeSpArr 128 = true ∧ ptpCheck 10 PaSpArr 64 = true ∧
    ptpCheck 6 PaSmArr 64 = true ∧ ptpCheck 16 PoddArr 128 = true := by
  decide

private def aEntryInt (G : List (List ℤ)) (u : List ℤ) (s2 : ℕ → ℤ)
    (cNum c4 U : ℤ) (i j : ℕ) : ℤ :=
  (if i = j then c4 * 1073741824 * U * s2 i else 0) - c4 * get2D G i j +
    cNum * 1073741824 * u.getD i 0 * u.getD j 0

private def papEntryInt (m : ℕ) (G P : List (List ℤ)) (u : List ℤ) (s2 : ℕ → ℤ)
    (cNum c4 U : ℤ) (i j : ℕ) : ℤ :=
  sumNat m fun a ↦ get2D P a i *
    sumNat m fun b ↦ aEntryInt G u s2 cNum c4 U a b * get2D P b j

private def papCheckShift (offset len m : ℕ) (G P : List (List ℤ)) (u : List ℤ) (s2 : ℕ → ℤ)
    (cNum c4 U : ℤ) : Bool :=
  allBelowShift offset len fun i ↦ decide (sumNat m (fun j ↦
    if j = i then 0 else |papEntryInt m G P u s2 cNum c4 U i j|) ≤
      papEntryInt m G P u s2 cNum c4 U i i)

private lemma pap_eSp_check :
    papCheckShift 0 10 10 geSpArr PeSpArr ueSpArr s2LeInt 17 c4eSp 90 = true := by
  decide

private lemma pap_aSp_check :
    papCheckShift 0 10 10 gaSpArr PaSpArr uaSpArr s2LeInt 14 c4aSp 62 = true := by
  decide

private lemma pap_aSm_check :
    papCheckShift 0 6 6 gaSmArr PaSmArr uaSmArr s2Const2 12 c4aSm 38 = true := by
  decide

private lemma pap_odd_check_0 :
    papCheckShift 0 4 16 goddArr PoddArr uoddArr s2Const1 8 c4odd 113 = true := by
  decide

private lemma pap_odd_check_1 :
    papCheckShift 4 4 16 goddArr PoddArr uoddArr s2Const1 8 c4odd 113 = true := by
  decide

private lemma pap_odd_check_2 :
    papCheckShift 8 4 16 goddArr PoddArr uoddArr s2Const1 8 c4odd 113 = true := by
  decide

private lemma pap_odd_check_3 :
    papCheckShift 12 4 16 goddArr PoddArr uoddArr s2Const1 8 c4odd 113 = true := by
  decide

private lemma eSm_trace_check :
    sumNat 6 (fun i ↦ get2D geSmArr i i) ≤ 2 * 90 * 1073741824 := by
  decide

/-! ### 3. Quadrant Sum Bridge, Symmetries, and $D_4$ Sector Decomposition -/

private lemma qDot24_add_left (f₁ f₂ g : ℕ → ℕ → ℤ) :
    qDot24 (fun x y ↦ f₁ x y + f₂ x y) g = qDot24 f₁ g + qDot24 f₂ g := by
  simp only [qDot24, add_mul, ← sumNat_add]
  congr 1; ext x; congr 1; ext y; cases inQuadMask x y <;> simp

private lemma qDot24_sub_left (f₁ f₂ g : ℕ → ℕ → ℤ) :
    qDot24 (fun x y ↦ f₁ x y - f₂ x y) g = qDot24 f₁ g - qDot24 f₂ g := by
  simp only [qDot24, sub_mul, ← sumNat_sub]
  congr 1; ext x; congr 1; ext y; cases inQuadMask x y <;> simp

private lemma qDot24_add_right (f g₁ g₂ : ℕ → ℕ → ℤ) :
    qDot24 f (fun x y ↦ g₁ x y + g₂ x y) = qDot24 f g₁ + qDot24 f g₂ := by
  simp only [qDot24, mul_add, ← sumNat_add]
  congr 1; ext x; congr 1; ext y; cases inQuadMask x y <;> simp

private lemma qDot24_sub_right (f g₁ g₂ : ℕ → ℕ → ℤ) :
    qDot24 f (fun x y ↦ g₁ x y - g₂ x y) = qDot24 f g₁ - qDot24 f g₂ := by
  simp only [qDot24, mul_sub, ← sumNat_sub]
  congr 1; ext x; congr 1; ext y; cases inQuadMask x y <;> simp

private lemma qDot24_sep (f₁ g₁ f₂ g₂ : ℕ → ℤ) :
    qDot24 (fun x y ↦ f₁ x * g₁ y) (fun x y ↦ f₂ x * g₂ y) =
      sumNat 24 fun x ↦ (f₁ x * f₂ x) *
        sumNat 24 fun y ↦ if inQuadMask x y then g₁ y * g₂ y else 0 := by
  simp only [qDot24]
  congr 1; ext x
  rw [← sumNat_if_mul_left]
  congr 1; ext y
  cases inQuadMask x y <;> simp; ring

private lemma eeYArr_spec {a b x : ℕ} (ha : a < 4) (hb : b < 4) (hx : x < 24) :
    sumNat 24 (fun y ↦ if inQuadMask x y then ue48Int a y * ue48Int b y else 0) =
      get2D eeYArr (pairSymIdx a b) x := by
  have h1 := allBelow_spec eeYArr_check a ha
  have h2 := allBelow_spec h1 b hb
  exact of_decide_eq_true (allBelow_spec h2 x hx)

private lemma ooYArr_spec {a b x : ℕ} (ha : a < 4) (hb : b < 4) (hx : x < 24) :
    sumNat 24 (fun y ↦ if inQuadMask x y then uo48Int a y * uo48Int b y else 0) =
      get2D ooYArr (pairSymIdx a b) x := by
  have h1 := allBelow_spec ooYArr_check a ha
  have h2 := allBelow_spec h1 b hb
  exact of_decide_eq_true (allBelow_spec h2 x hx)

private lemma qDotEE_eq {a₁ b₁ a₂ b₂ : ℕ} (_ha₁ : a₁ < 4) (hb₁ : b₁ < 4)
    (_ha₂ : a₂ < 4) (hb₂ : b₂ < 4) :
    qDot24 (fun x y ↦ ue48Int a₁ x * ue48Int b₁ y) (fun x y ↦ ue48Int a₂ x * ue48Int b₂ y) =
      fastProdEE a₁ b₁ a₂ b₂ := by
  rw [qDot24_sep, fastProdEE]
  exact sumNat_congr fun x hx ↦ by rw [eeYArr_spec hb₁ hb₂ hx]

private lemma qDotOO_eq {a₁ b₁ a₂ b₂ : ℕ} (_ha₁ : a₁ < 4) (hb₁ : b₁ < 4)
    (_ha₂ : a₂ < 4) (hb₂ : b₂ < 4) :
    qDot24 (fun x y ↦ uo48Int a₁ x * uo48Int b₁ y) (fun x y ↦ uo48Int a₂ x * uo48Int b₂ y) =
      fastProdOO a₁ b₁ a₂ b₂ := by
  rw [qDot24_sep, fastProdOO]
  exact sumNat_congr fun x hx ↦ by rw [ooYArr_spec hb₁ hb₂ hx]

private lemma qDotEO_eq {a₁ b₁ a₂ b₂ : ℕ} (_ha₁ : a₁ < 4) (hb₁ : b₁ < 4)
    (_ha₂ : a₂ < 4) (hb₂ : b₂ < 4) :
    qDot24 (fun x y ↦ ue48Int a₁ x * uo48Int b₁ y) (fun x y ↦ ue48Int a₂ x * uo48Int b₂ y) =
      fastProdEO a₁ b₁ a₂ b₂ := by
  rw [qDot24_sep, fastProdEO]
  exact sumNat_congr fun x hx ↦ by rw [ooYArr_spec hb₁ hb₂ hx]

lemma pairLeIdx_lt {k : ℕ} (_hk : k < 10) :
    (pairLeIdx k).1 < 4 ∧ (pairLeIdx k).2 < 4 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [pairLeIdx]

lemma pairLeIdx_0 : pairLeIdx 0 = (0, 0) := rfl
lemma pairLeIdx_1 : pairLeIdx 1 = (0, 1) := rfl
lemma pairLeIdx_2 : pairLeIdx 2 = (0, 2) := rfl
lemma pairLeIdx_3 : pairLeIdx 3 = (0, 3) := rfl
lemma pairLeIdx_4 : pairLeIdx 4 = (1, 1) := rfl
lemma pairLeIdx_5 : pairLeIdx 5 = (1, 2) := rfl
lemma pairLeIdx_6 : pairLeIdx 6 = (1, 3) := rfl
lemma pairLeIdx_7 : pairLeIdx 7 = (2, 2) := rfl
lemma pairLeIdx_8 : pairLeIdx 8 = (2, 3) := rfl
lemma pairLeIdx_9 : pairLeIdx 9 = (3, 3) := rfl

lemma pairLtIdx_lt {k : ℕ} (_hk : k < 6) :
    (pairLtIdx k).1 < 4 ∧ (pairLtIdx k).2 < 4 := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [pairLtIdx]

lemma pairLtIdx_0 : pairLtIdx 0 = (0, 1) := rfl
lemma pairLtIdx_1 : pairLtIdx 1 = (0, 2) := rfl
lemma pairLtIdx_2 : pairLtIdx 2 = (0, 3) := rfl
lemma pairLtIdx_3 : pairLtIdx 3 = (1, 2) := rfl
lemma pairLtIdx_4 : pairLtIdx 4 = (1, 3) := rfl
lemma pairLtIdx_5 : pairLtIdx 5 = (2, 3) := rfl

/-- Integer Kronecker basis function for the `eSp` sector. -/
@[expose] def fESpInt (k : ℕ) : ℕ → ℕ → ℤ :=
  if (pairLeIdx k).1 = (pairLeIdx k).2 then
    fun x y ↦ ue48Int (pairLeIdx k).1 x * ue48Int (pairLeIdx k).1 y
  else
    fun x y ↦ ue48Int (pairLeIdx k).1 x * ue48Int (pairLeIdx k).2 y +
      ue48Int (pairLeIdx k).2 x * ue48Int (pairLeIdx k).1 y

lemma fESpInt_apply (k x y : ℕ) :
    fESpInt k x y =
      if (pairLeIdx k).1 = (pairLeIdx k).2 then
        ue48Int (pairLeIdx k).1 x * ue48Int (pairLeIdx k).1 y
      else
        ue48Int (pairLeIdx k).1 x * ue48Int (pairLeIdx k).2 y +
          ue48Int (pairLeIdx k).2 x * ue48Int (pairLeIdx k).1 y := by
  dsimp only [fESpInt]; split_ifs <;> rfl

/-- Integer Kronecker basis function for the `eSm` sector. -/
@[expose] def fESmInt (k : ℕ) : ℕ → ℕ → ℤ :=
  fun x y ↦ uo48Int (pairLtIdx k).1 x * uo48Int (pairLtIdx k).2 y -
    uo48Int (pairLtIdx k).2 x * uo48Int (pairLtIdx k).1 y

lemma fESmInt_apply (k x y : ℕ) :
    fESmInt k x y =
      uo48Int (pairLtIdx k).1 x * uo48Int (pairLtIdx k).2 y -
        uo48Int (pairLtIdx k).2 x * uo48Int (pairLtIdx k).1 y := rfl

/-- Integer Kronecker basis function for the `aSp` sector. -/
@[expose] def fASpInt (k : ℕ) : ℕ → ℕ → ℤ :=
  if (pairLeIdx k).1 = (pairLeIdx k).2 then
    fun x y ↦ uo48Int (pairLeIdx k).1 x * uo48Int (pairLeIdx k).1 y
  else
    fun x y ↦ uo48Int (pairLeIdx k).1 x * uo48Int (pairLeIdx k).2 y +
      uo48Int (pairLeIdx k).2 x * uo48Int (pairLeIdx k).1 y

lemma fASpInt_apply (k x y : ℕ) :
    fASpInt k x y =
      if (pairLeIdx k).1 = (pairLeIdx k).2 then
        uo48Int (pairLeIdx k).1 x * uo48Int (pairLeIdx k).1 y
      else
        uo48Int (pairLeIdx k).1 x * uo48Int (pairLeIdx k).2 y +
          uo48Int (pairLeIdx k).2 x * uo48Int (pairLeIdx k).1 y := by
  dsimp only [fASpInt]; split_ifs <;> rfl

/-- Integer Kronecker basis function for the `aSm` sector. -/
@[expose] def fASmInt (k : ℕ) : ℕ → ℕ → ℤ :=
  fun x y ↦ ue48Int (pairLtIdx k).1 x * ue48Int (pairLtIdx k).2 y -
    ue48Int (pairLtIdx k).2 x * ue48Int (pairLtIdx k).1 y

lemma fASmInt_apply (k x y : ℕ) :
    fASmInt k x y =
      ue48Int (pairLtIdx k).1 x * ue48Int (pairLtIdx k).2 y -
        ue48Int (pairLtIdx k).2 x * ue48Int (pairLtIdx k).1 y := rfl

/-- Integer Kronecker basis function for the `odd` sector. -/
@[expose] def fOddInt (k : ℕ) : ℕ → ℕ → ℤ :=
  fun x y ↦ ue48Int (k / 4) x * uo48Int (k % 4) y

lemma fOddInt_apply (k x y : ℕ) :
    fOddInt k x y = ue48Int (k / 4) x * uo48Int (k % 4) y := rfl

lemma qDot24_eSp_eq {i j : ℕ} (hi : i < 10) (hj : j < 10) :
    qDot24 (fESpInt i) (fESpInt j) = get2D geSpArr i j := by
  have hchk := of_decide_eq_true (allBelow_spec (allBelow_spec geSp_gram_check i hi) j hj)
  rw [← hchk, fastESp]
  have ⟨ha₁, hb₁⟩ := pairLeIdx_lt hi
  have ⟨ha₂, hb₂⟩ := pairLeIdx_lt hj
  dsimp only [fESpInt]
  split_ifs
  · exact qDotEE_eq ha₁ ha₁ ha₂ ha₂
  · rw [qDot24_add_right, qDotEE_eq ha₁ ha₁ ha₂ hb₂, qDotEE_eq ha₁ ha₁ hb₂ ha₂]
  · rw [qDot24_add_left, qDotEE_eq ha₁ hb₁ ha₂ ha₂, qDotEE_eq hb₁ ha₁ ha₂ ha₂]
  · rw [qDot24_add_left, qDot24_add_right, qDot24_add_right, qDotEE_eq ha₁ hb₁ ha₂ hb₂,
      qDotEE_eq ha₁ hb₁ hb₂ ha₂, qDotEE_eq hb₁ ha₁ ha₂ hb₂, qDotEE_eq hb₁ ha₁ hb₂ ha₂]
    ring

lemma qDot24_eSm_eq {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    qDot24 (fESmInt i) (fESmInt j) = get2D geSmArr i j := by
  have hchk := of_decide_eq_true (allBelow_spec (allBelow_spec geSm_gram_check i hi) j hj)
  rw [← hchk, fastESm]
  have ⟨ha₁, hb₁⟩ := pairLtIdx_lt hi
  have ⟨ha₂, hb₂⟩ := pairLtIdx_lt hj
  have hf₁ : fESmInt i = fun x y ↦ uo48Int (pairLtIdx i).1 x * uo48Int (pairLtIdx i).2 y -
      uo48Int (pairLtIdx i).2 x * uo48Int (pairLtIdx i).1 y := rfl
  have hf₂ : fESmInt j = fun x y ↦ uo48Int (pairLtIdx j).1 x * uo48Int (pairLtIdx j).2 y -
      uo48Int (pairLtIdx j).2 x * uo48Int (pairLtIdx j).1 y := rfl
  rw [hf₁, hf₂, qDot24_sub_left, qDot24_sub_right, qDot24_sub_right, qDotOO_eq ha₁ hb₁ ha₂ hb₂,
    qDotOO_eq ha₁ hb₁ hb₂ ha₂, qDotOO_eq hb₁ ha₁ ha₂ hb₂, qDotOO_eq hb₁ ha₁ hb₂ ha₂]
  ring

lemma qDot24_aSp_eq {i j : ℕ} (hi : i < 10) (hj : j < 10) :
    qDot24 (fASpInt i) (fASpInt j) = get2D gaSpArr i j := by
  have hchk := of_decide_eq_true (allBelow_spec (allBelow_spec gaSp_gram_check i hi) j hj)
  rw [← hchk, fastASp]
  have ⟨ha₁, hb₁⟩ := pairLeIdx_lt hi
  have ⟨ha₂, hb₂⟩ := pairLeIdx_lt hj
  dsimp only [fASpInt]
  split_ifs
  · exact qDotOO_eq ha₁ ha₁ ha₂ ha₂
  · rw [qDot24_add_right, qDotOO_eq ha₁ ha₁ ha₂ hb₂, qDotOO_eq ha₁ ha₁ hb₂ ha₂]
  · rw [qDot24_add_left, qDotOO_eq ha₁ hb₁ ha₂ ha₂, qDotOO_eq hb₁ ha₁ ha₂ ha₂]
  · rw [qDot24_add_left, qDot24_add_right, qDot24_add_right, qDotOO_eq ha₁ hb₁ ha₂ hb₂,
      qDotOO_eq ha₁ hb₁ hb₂ ha₂, qDotOO_eq hb₁ ha₁ ha₂ hb₂, qDotOO_eq hb₁ ha₁ hb₂ ha₂]
    ring

lemma qDot24_aSm_eq {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    qDot24 (fASmInt i) (fASmInt j) = get2D gaSmArr i j := by
  have hchk := of_decide_eq_true (allBelow_spec (allBelow_spec gaSm_gram_check i hi) j hj)
  rw [← hchk, fastASm]
  have ⟨ha₁, hb₁⟩ := pairLtIdx_lt hi
  have ⟨ha₂, hb₂⟩ := pairLtIdx_lt hj
  have hf₁ : fASmInt i = fun x y ↦ ue48Int (pairLtIdx i).1 x * ue48Int (pairLtIdx i).2 y -
      ue48Int (pairLtIdx i).2 x * ue48Int (pairLtIdx i).1 y := rfl
  have hf₂ : fASmInt j = fun x y ↦ ue48Int (pairLtIdx j).1 x * ue48Int (pairLtIdx j).2 y -
      ue48Int (pairLtIdx j).2 x * ue48Int (pairLtIdx j).1 y := rfl
  rw [hf₁, hf₂, qDot24_sub_left, qDot24_sub_right, qDot24_sub_right, qDotEE_eq ha₁ hb₁ ha₂ hb₂,
    qDotEE_eq ha₁ hb₁ hb₂ ha₂, qDotEE_eq hb₁ ha₁ ha₂ hb₂, qDotEE_eq hb₁ ha₁ hb₂ ha₂]
  ring

lemma qDot24_odd_eq {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    qDot24 (fOddInt i) (fOddInt j) = get2D goddArr i j := by
  have hchk := of_decide_eq_true (allBelow_spec (allBelow_spec godd_gram_check i hi) j hj)
  rw [← hchk, fastOdd]
  exact qDotEO_eq (by omega) (by omega) (by omega) (by omega)


/-! ### 3. Real Matrix Positivity Certificates -/

/-- Real Gram matrix `G / 2^30` constructed from an integer certificate table. -/
@[expose] noncomputable def gramRat (G : List (List ℤ)) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (get2D G i.1 j.1 : ℝ) / 1073741824

lemma gramRat_apply (G : List (List ℤ)) (m : ℕ) (i j : Fin m) :
    gramRat G m i j = (get2D G i.1 j.1 : ℝ) / 1073741824 := rfl

/-- Real vector `Fin m → ℝ` read from an integer list. -/
@[expose] noncomputable def vecFromList (z : List ℤ) (m : ℕ) : Fin m → ℝ :=
  fun a ↦ (z.getD a.1 0 : ℝ)

/-- Real weight vector `Fin m → ℝ` from an integer weight function. -/
@[expose] noncomputable def s2Real (s2 : ℕ → ℤ) (m : ℕ) : Fin m → ℝ :=
  fun a ↦ (s2 a.1 : ℝ)

lemma s2Real_s2Const2_inv (m : ℕ) (a : Fin m) : (s2Real s2Const2 m a)⁻¹ = (2 : ℝ)⁻¹ := by
  simp [s2Real, s2Const2]

lemma s2Real_s2Const1_inv (m : ℕ) (a : Fin m) : (s2Real s2Const1 m a)⁻¹ = 1 := by
  simp [s2Real, s2Const1]

lemma s2Real_s2Const2_pos (m : ℕ) (a : Fin m) : 0 < s2Real s2Const2 m a := by
  simp [s2Real, s2Const2]

lemma s2Real_s2Const1_pos (m : ℕ) (a : Fin m) : 0 < s2Real s2Const1 m a := by
  simp [s2Real, s2Const1]

lemma s2Real_s2LeInt_pos (a : Fin 10) : 0 < s2Real s2LeInt 10 a := by
  fin_cases a <;> simp [s2Real, s2LeInt, pairLeIdx]

lemma sum_fin10_s2LeInt_eq (g : Fin 10 → ℝ) :
    ∑ a : Fin 10, (s2Real s2LeInt 10 a)⁻¹ * g a =
      g 0 + (2 : ℝ)⁻¹ * g 1 + (2 : ℝ)⁻¹ * g 2 + (2 : ℝ)⁻¹ * g 3 +
      g 4 + (2 : ℝ)⁻¹ * g 5 + (2 : ℝ)⁻¹ * g 6 +
      g 7 + (2 : ℝ)⁻¹ * g 8 + g 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [s2Real, s2LeInt, pairLeIdx]
  norm_num; ring

lemma sum_fin6_s2Const2_eq (g : Fin 6 → ℝ) :
    ∑ a : Fin 6, (s2Real s2Const2 6 a)⁻¹ * g a =
      (2 : ℝ)⁻¹ * g 0 + (2 : ℝ)⁻¹ * g 1 + (2 : ℝ)⁻¹ * g 2 +
      (2 : ℝ)⁻¹ * g 3 + (2 : ℝ)⁻¹ * g 4 + (2 : ℝ)⁻¹ * g 5 := by
  rw [Fin.sum_univ_six]
  simp [s2Real, s2Const2]

private lemma gramRat_isSymm_of_isSymmArr {m : ℕ} {G : List (List ℤ)}
    (h : isSymmArr m G = true) : (gramRat G m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gramRat, Matrix.of_apply]
  have hij := of_decide_eq_true (allBelow_spec (allBelow_spec h j.1 j.2) i.1 i.2)
  rw [hij]

lemma geSp_isSymm : (gramRat geSpArr 10).IsSymm :=
  gramRat_isSymm_of_isSymmArr gram_symm_all.1

lemma geSm_isSymm : (gramRat geSmArr 6).IsSymm :=
  gramRat_isSymm_of_isSymmArr gram_symm_all.2.1

lemma gaSp_isSymm : (gramRat gaSpArr 10).IsSymm :=
  gramRat_isSymm_of_isSymmArr gram_symm_all.2.2.1

lemma gaSm_isSymm : (gramRat gaSmArr 6).IsSymm :=
  gramRat_isSymm_of_isSymmArr gram_symm_all.2.2.2.1

lemma godd_isSymm : (gramRat goddArr 16).IsSymm :=
  gramRat_isSymm_of_isSymmArr gram_symm_all.2.2.2.2

private lemma lowerCheck1_cert {m : ℕ} {G : List (List ℤ)} {z : List ℤ} {s2 : ℕ → ℤ} {L : ℤ}
    (hm : z.length = m) (hs2 : ∀ a : Fin m, s2 a.1 = 1 ∨ s2 a.1 = 2)
    (hchk : lowerCheck1 G z s2 L = true) :
    let G_rat := gramRat G m
    let z_vec : Fin 1 → Fin m → ℝ := fun _ ↦ vecFromList z m
    (Matrix.of fun i j : Fin 1 ↦ z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j)).PosDef ∧
      (Matrix.of fun i j : Fin 1 ↦
        (G_rat *ᵥ z_vec i) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2 m a)⁻¹) *ᵥ (G_rat *ᵥ z_vec j)) -
          (L : ℝ) * (z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j))).PosSemidef := by
  dsimp only
  set G_rat := gramRat G m
  set z_vec : Fin 1 → Fin m → ℝ := fun _ ↦ vecFromList z m
  let Gz : ℕ → ℤ := fun a ↦ sumNat m fun b ↦ get2D G a b * z.getD b 0
  let d : ℤ := sumNat m fun a ↦ z.getD a 0 * Gz a
  let w : ℤ := sumNat m fun a ↦ (2 / s2 a) * Gz a ^ 2
  have hchk' : 0 < d ∧ 2 * L * 1073741824 * d ≤ w := by
    dsimp only [lowerCheck1] at hchk
    rw [hm] at hchk
    simpa only [decide_eq_true_eq] using hchk
  have hGz_eq : ∀ a : Fin m, (G_rat *ᵥ z_vec 0) a = (Gz a.1 : ℝ) / 1073741824 := fun a ↦ by
    simp only [G_rat, z_vec, gramRat, vecFromList, Matrix.mulVec, Matrix.of_apply, dotProduct, Gz]
    rw [sumNat_eq_sum_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    push_cast; ring
  have hd_eq : z_vec 0 ⬝ᵥ (G_rat *ᵥ z_vec 0) = (d : ℝ) / 1073741824 := by
    simp only [dotProduct, z_vec, vecFromList, d]
    rw [sumNat_eq_sum_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha := hGz_eq a
    simp only [z_vec] at ha
    rw [ha]; push_cast; ring
  have hs2_eq : ∀ a : Fin m, (s2Real s2 m a)⁻¹ = (((2 / s2 a.1 : ℤ) : ℝ) / 2) := fun a ↦ by
    rcases hs2 a with h | h <;> simp [s2Real, h]
  have hw_eq :
      (G_rat *ᵥ z_vec 0) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2 m a)⁻¹) *ᵥ (G_rat *ᵥ z_vec 0)) =
        (w : ℝ) / (2 * 1073741824 ^ 2) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, w]
    rw [sumNat_eq_sum_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hGz_eq, hs2_eq]
    push_cast; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) / 1073741824 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hchk'.1
    linarith
  have hm_nn : (0 : ℝ) ≤ (w : ℝ) / (2 * 1073741824 ^ 2) -
      (L : ℝ) * ((d : ℝ) / 1073741824) := by
    have h1 : (2 : ℝ) * (L : ℝ) * 1073741824 * (d : ℝ) ≤ (w : ℝ) := by
      exact_mod_cast hchk'.2
    have h2 : (L : ℝ) * ((d : ℝ) / 1073741824) =
        (2 * (L : ℝ) * 1073741824 * (d : ℝ)) / (2 * 1073741824 ^ 2) := by ring
    rw [h2, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr h1) (by positivity)
  constructor
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (by ext i j; fin_cases i; fin_cases j; rfl) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hq : star x ⬝ᵥ
        (Matrix.of fun i j : Fin 1 ↦ z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j)) *ᵥ x =
        (x 0) ^ 2 * ((d : ℝ) / 1073741824) := by
      simp only [star_trivial, dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_one]
      change x 0 * (z_vec 0 ⬝ᵥ (G_rat *ᵥ z_vec 0) * x 0) = _
      rw [hd_eq]; ring
    rw [hq]
    exact mul_pos (sq_pos_of_ne_zero hx0) hd_pos
  · refine posSemidef_of_diag_dom
        (by ext i j; fin_cases i; fin_cases j; rfl) fun i ↦ ?_
    fin_cases i
    rw [Finset.sum_eq_zero (fun j hj ↦ by fin_cases j; simp at hj)]
    simp only [Matrix.of_apply, sub_nonneg]
    rw [show vecFromList z m = z_vec 0 from rfl, hd_eq, hw_eq]
    linarith

lemma lower_eSp_cert :
    let G_rat := gramRat geSpArr 10
    let z_vec : Fin 1 → Fin 10 → ℝ := fun _ ↦ vecFromList zeSpArr 10
    (Matrix.of fun i j : Fin 1 ↦ z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j)).PosDef ∧
      (Matrix.of fun i j : Fin 1 ↦
        (G_rat *ᵥ z_vec i) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2LeInt 10 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec j)) -
          (190 : ℝ) * (z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j))).PosSemidef :=
  lowerCheck1_cert rfl (fun a ↦ by
    fin_cases a <;> simp [s2LeInt, pairLeIdx]) lower_checks_all.1

lemma lower_aSp_cert :
    let G_rat := gramRat gaSpArr 10
    let z_vec : Fin 1 → Fin 10 → ℝ := fun _ ↦ vecFromList zaSpArr 10
    (Matrix.of fun i j : Fin 1 ↦ z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j)).PosDef ∧
      (Matrix.of fun i j : Fin 1 ↦
        (G_rat *ᵥ z_vec i) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2LeInt 10 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec j)) -
          (150 : ℝ) * (z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j))).PosSemidef :=
  lowerCheck1_cert rfl (fun a ↦ by
    fin_cases a <;> simp [s2LeInt, pairLeIdx]) lower_checks_all.2.1

lemma lower_aSm_cert :
    let G_rat := gramRat gaSmArr 6
    let z_vec : Fin 1 → Fin 6 → ℝ := fun _ ↦ vecFromList zaSmArr 6
    (Matrix.of fun i j : Fin 1 ↦ z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j)).PosDef ∧
      (Matrix.of fun i j : Fin 1 ↦
        (G_rat *ᵥ z_vec i) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2Const2 6 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec j)) -
          (130 : ℝ) * (z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j))).PosSemidef :=
  lowerCheck1_cert rfl (fun _ ↦ Or.inr rfl) lower_checks_all.2.2.1

lemma lower_odd0_cert :
    let G_rat := gramRat goddArr 16
    let z_vec : Fin 1 → Fin 16 → ℝ := fun _ ↦ vecFromList z0oddArr 16
    (Matrix.of fun i j : Fin 1 ↦ z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j)).PosDef ∧
      (Matrix.of fun i j : Fin 1 ↦
        (G_rat *ᵥ z_vec i) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2Const1 16 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec j)) -
          (180 : ℝ) * (z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j))).PosSemidef :=
  lowerCheck1_cert rfl (fun _ ↦ Or.inl rfl) lower_checks_all.2.2.2

lemma lower_odd2_cert :
    let G_rat := gramRat goddArr 16
    let z_vec : Fin 2 → Fin 16 → ℝ := fun r a ↦ (get2D ZoddArr r.1 a.1 : ℝ)
    (Matrix.of fun i j : Fin 2 ↦ z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j)).PosDef ∧
      (Matrix.of fun i j : Fin 2 ↦
        (G_rat *ᵥ z_vec i) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2Const1 16 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec j)) -
          (104 : ℝ) * (z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j))).PosSemidef := by
  dsimp only
  set G_rat := gramRat goddArr 16
  set z_vec : Fin 2 → Fin 16 → ℝ := fun r a ↦ (get2D ZoddArr r.1 a.1 : ℝ)
  have hGz : ∀ r : Fin 2, ∀ a : Fin 16,
      (G_rat *ᵥ z_vec r) a = (oddGz2 r.1 a.1 : ℝ) / 1073741824 := fun r a ↦ by
    simp only [G_rat, z_vec, gramRat, Matrix.mulVec, Matrix.of_apply, dotProduct, oddGz2]
    rw [sumNat_eq_sum_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    push_cast; ring
  have hD_eq : ∀ r s : Fin 2,
      z_vec r ⬝ᵥ (G_rat *ᵥ z_vec s) = (oddD2 r.1 s.1 : ℝ) / 1073741824 := fun r s ↦ by
    simp only [dotProduct, z_vec, oddD2]
    rw [sumNat_eq_sum_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha := hGz s a
    simp only [z_vec] at ha
    rw [ha]; push_cast; ring
  have hM_eq : ∀ r s : Fin 2,
      (G_rat *ᵥ z_vec r) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2Const1 16 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec s)) -
          (104 : ℝ) * (z_vec r ⬝ᵥ (G_rat *ᵥ z_vec s)) =
        (oddM2 r.1 s.1 : ℝ) / 1073741824 ^ 2 := fun r s ↦ by
    have hs1 : ∀ a : Fin 16, (s2Real s2Const1 16 a)⁻¹ = (1 : ℝ) := fun a ↦ by
      simp [s2Real, s2Const1]
    rw [hD_eq r s]
    simp only [dotProduct, Matrix.mulVec_diagonal, hs1, hGz, oddM2]
    rw [Int.cast_sub, sub_div, sumNat_eq_sum_fin, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      push_cast; ring
    · push_cast; ring
  have hD_symm : (Matrix.of fun i j : Fin 2 ↦ z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j)).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, godd_isSymm.eq, dotProduct_comm]
  have hM_symm : (Matrix.of fun i j : Fin 2 ↦
      (G_rat *ᵥ z_vec i) ⬝ᵥ
        ((Matrix.diagonal fun a ↦ (s2Real s2Const1 16 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec j)) -
        (104 : ℝ) * (z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j))).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (G_rat *ᵥ z_vec j) ⬝ᵥ
        ((Matrix.diagonal fun a ↦ (s2Real s2Const1 16 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec i)) =
        (G_rat *ᵥ z_vec i) ⬝ᵥ
          ((Matrix.diagonal fun a ↦ (s2Real s2Const1 16 a)⁻¹) *ᵥ (G_rat *ᵥ z_vec j)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (Matrix.isSymm_diagonal _).eq, dotProduct_comm]
    have h2 : z_vec j ⬝ᵥ (G_rat *ᵥ z_vec i) = z_vec i ⬝ᵥ (G_rat *ᵥ z_vec j) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, godd_isSymm.eq, dotProduct_comm]
    rw [h1, h2]
  rcases odd_lower2_check with ⟨hd0, hddet, hm0, hm1, hmdet⟩
  constructor
  · refine posDef_two_by_two hD_symm ?_ ?_
    · change 0 < z_vec 0 ⬝ᵥ (G_rat *ᵥ z_vec 0)
      rw [hD_eq 0 0]; simp only [Fin.val_zero]
      exact div_pos (by exact_mod_cast hd0) (by norm_num)
    · change 0 < (z_vec 0 ⬝ᵥ (G_rat *ᵥ z_vec 0)) * (z_vec 1 ⬝ᵥ (G_rat *ᵥ z_vec 1)) -
        (z_vec 0 ⬝ᵥ (G_rat *ᵥ z_vec 1)) ^ 2
      rw [hD_eq 0 0, hD_eq 1 1, hD_eq 0 1]
      simp only [Fin.val_zero, Fin.val_one]
      have hfac : ((oddD2 0 0 : ℝ) / 1073741824) * ((oddD2 1 1 : ℝ) / 1073741824) -
          ((oddD2 0 1 : ℝ) / 1073741824) ^ 2 =
          ((oddD2 0 0 * oddD2 1 1 - oddD2 0 1 ^ 2 : ℤ) : ℝ) / 1073741824 ^ 2 := by
        push_cast; ring
      rw [hfac]
      exact div_pos (by exact_mod_cast hddet) (by positivity)
  · refine posSemidef_two_by_two hM_symm ?_ ?_ ?_
    · dsimp only [Matrix.of_apply]; rw [hM_eq 0 0]; simp only [Fin.val_zero]
      exact div_nonneg (by exact_mod_cast hm0) (by positivity)
    · dsimp only [Matrix.of_apply]; rw [hM_eq 1 1]; simp only [Fin.val_one]
      exact div_nonneg (by exact_mod_cast hm1) (by positivity)
    · dsimp only [Matrix.of_apply]; rw [hM_eq 0 0, hM_eq 1 1, hM_eq 0 1]
      simp only [Fin.val_zero, Fin.val_one]
      have hfac : ((oddM2 0 0 : ℝ) / 1073741824 ^ 2) * ((oddM2 1 1 : ℝ) / 1073741824 ^ 2) -
          ((oddM2 0 1 : ℝ) / 1073741824 ^ 2) ^ 2 =
          ((oddM2 0 0 * oddM2 1 1 - oddM2 0 1 ^ 2 : ℤ) : ℝ) / 1073741824 ^ 4 := by
        push_cast; ring
      rw [hfac]
      exact div_nonneg (by exact_mod_cast hmdet) (by positivity)

private lemma upperCheck_cert {m : ℕ} {G P : List (List ℤ)} {u : List ℤ} {s2 : ℕ → ℤ}
    {pDen cNum c4 U : ℤ} (hpDen : 0 < pDen) (hc4 : 0 < c4)
    (hG_symm : isSymmArr m G = true)
    (hptp : ptpCheck m P pDen = true)
    (hpap : ∀ i, i < m → sumNat m (fun j ↦
      if j = i then 0 else |papEntryInt m G P u s2 cNum c4 U i j|) ≤
        papEntryInt m G P u s2 cNum c4 U i i) :
    let G_rat := gramRat G m
    let u_vec : Fin 1 → Fin m → ℝ := fun _ ↦ vecFromList u m
    let c_coeff : Fin 1 → ℝ := fun _ ↦ (cNum : ℝ) / (c4 : ℝ)
    ((U : ℝ) • Matrix.diagonal (s2Real s2 m) -
      (G_rat - ∑ j : Fin 1, c_coeff j • Matrix.vecMulVec (u_vec j) (u_vec j))).PosSemidef := by
  dsimp only
  let A_int : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ (aEntryInt G u s2 cNum c4 U i.1 j.1 : ℝ)
  let P_real : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ (get2D P i.1 j.1 : ℝ) / (pDen : ℝ)
  have hG_eq : ∀ i j : Fin m, get2D G i.1 j.1 = get2D G j.1 i.1 := fun i j ↦
    of_decide_eq_true (allBelow_spec (allBelow_spec hG_symm i.1 i.2) j.1 j.2)
  have hA_symm : A_int.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, A_int, Matrix.of_apply, aEntryInt]
    by_cases hij : i.1 = j.1
    · rw [hij, hG_eq j j]
    · have hji : j.1 ≠ i.1 := fun h ↦ hij h.symm
      simp only [hij, hji, ↓reduceIte]
      rw [hG_eq j i]; push_cast; ring
  have hpDen_pos : (0 : ℝ) < (pDen : ℝ) := by exact_mod_cast hpDen
  have hPTP : ∀ i : Fin m, ∑ j : Fin m, |(P_realᵀ * P_real - 1) i j| < 1 := fun i ↦ by
    have hchk := of_decide_eq_true (allBelow_spec hptp i.1 i.2)
    have hcast : (sumNat m (fun j ↦ |sumNat m (fun k ↦ get2D P k i.1 * get2D P k j) -
        (if i.1 = j then pDen ^ 2 else 0)|) : ℝ) < (pDen : ℝ) ^ 2 := by
      exact_mod_cast hchk
    have heq : ∑ j : Fin m, |(P_realᵀ * P_real - 1) i j| =
        (sumNat m (fun j ↦ |sumNat m (fun k ↦ get2D P k i.1 * get2D P k j) -
          (if i.1 = j then pDen ^ 2 else 0)|) : ℝ) / (pDen : ℝ) ^ 2 := by
      rw [sumNat_eq_sum_fin, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : (P_realᵀ * P_real - 1) i j =
          ((sumNat m (fun k ↦ get2D P k i.1 * get2D P k j) -
            (if i.1 = j then pDen ^ 2 else 0) : ℤ) : ℝ) / (pDen : ℝ) ^ 2 := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, P_real,
          Matrix.of_apply, Matrix.one_apply]
        rw [Int.cast_sub, sumNat_eq_sum_fin, sub_div, Finset.sum_div]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast; ring
        · by_cases hij : i = j
          · subst hij; simp; field_simp
          · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
            simp [hij, hij']
      rw [hsub, abs_div, abs_of_pos (sq_pos_of_ne_zero hpDen_pos.ne')]
      push_cast; rfl
    rw [heq, div_lt_one (sq_pos_of_ne_zero hpDen_pos.ne')]
    exact hcast
  have hPAP_symm : (P_realᵀ * A_int * P_real).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA_symm.eq, Matrix.mul_assoc]
  have hPAP_entry : ∀ i j : Fin m,
      (P_realᵀ * A_int * P_real) i j =
        (papEntryInt m G P u s2 cNum c4 U i.1 j.1 : ℝ) / (pDen : ℝ) ^ 2 := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P_real, A_int, Matrix.of_apply,
      papEntryInt, sumNat_eq_sum_fin, Int.cast_mul, Finset.sum_div]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hPAP_psd : (P_realᵀ * A_int * P_real).PosSemidef := by
    refine posSemidef_of_diag_dom hPAP_symm fun i ↦ ?_
    have hchk := hpap i.1 i.2
    have hcast : (sumNat m (fun j ↦
        if j = i.1 then 0 else |papEntryInt m G P u s2 cNum c4 U i.1 j|) : ℝ) ≤
        (papEntryInt m G P u s2 cNum c4 U i.1 i.1 : ℝ) := by
      exact_mod_cast hchk
    have her : Finset.univ.erase i = Finset.univ.filter (fun j : Fin m ↦ j ≠ i) := by
      ext j; simp [and_comm]
    have heq : ∑ j ∈ Finset.univ.erase i, |(P_realᵀ * A_int * P_real) i j| =
        (sumNat m (fun j ↦
          if j = i.1 then 0 else |papEntryInt m G P u s2 cNum c4 U i.1 j|) : ℝ) /
          (pDen : ℝ) ^ 2 := by
      rw [her, Finset.sum_filter, sumNat_eq_sum_fin, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hji' : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
        simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte, hji', hPAP_entry, abs_div,
          abs_of_pos (sq_pos_of_ne_zero hpDen_pos.ne')]
        push_cast; rfl
    rw [heq, hPAP_entry]
    exact div_le_div_of_nonneg_right hcast (sq_nonneg _)
  have hA_psd : A_int.PosSemidef := posSemidef_of_congruence_diag_dom hA_symm hPTP hPAP_psd
  have hc4_pos : (0 : ℝ) < (c4 : ℝ) * 1073741824 := by
    have : (0 : ℝ) < (c4 : ℝ) := by exact_mod_cast hc4
    linarith
  have hscale : ((U : ℝ) • Matrix.diagonal (s2Real s2 m) -
      (gramRat G m - ∑ j : Fin 1, ((cNum : ℝ) / (c4 : ℝ)) •
        Matrix.vecMulVec (vecFromList u m) (vecFromList u m))) =
      (((c4 : ℝ) * 1073741824)⁻¹) • A_int := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.vecMulVec_apply, smul_eq_mul,
      gramRat, vecFromList, s2Real, A_int, Matrix.of_apply, aEntryInt]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      field_simp; ring
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp only [hij, ↓reduceIte, hij', Int.cast_add, Int.cast_mul, Int.cast_ofNat, zero_sub]
      push_cast; field_simp; ring
  rw [hscale]
  exact hA_psd.smul (inv_nonneg.mpr hc4_pos.le)

lemma upper_eSp_cert :
    let G_rat := gramRat geSpArr 10
    let u_vec : Fin 1 → Fin 10 → ℝ := fun _ ↦ vecFromList ueSpArr 10
    let c_coeff : Fin 1 → ℝ := fun _ ↦ (17 : ℝ) / (c4eSp : ℝ)
    ((90 : ℝ) • Matrix.diagonal (s2Real s2LeInt 10) -
      (G_rat - ∑ j : Fin 1, c_coeff j • Matrix.vecMulVec (u_vec j) (u_vec j))).PosSemidef := by
  have h := upperCheck_cert (pDen := 128) (c4 := c4eSp) (by norm_num) (by decide)
    gram_symm_all.1 ptp_checks_all.1 (fun i hi ↦ by
      simpa [decide_eq_true_eq] using allBelowShift_spec pap_eSp_check i (Nat.zero_le _) hi)
  simpa only [Int.cast_ofNat] using h

lemma upper_aSp_cert :
    let G_rat := gramRat gaSpArr 10
    let u_vec : Fin 1 → Fin 10 → ℝ := fun _ ↦ vecFromList uaSpArr 10
    let c_coeff : Fin 1 → ℝ := fun _ ↦ (14 : ℝ) / (c4aSp : ℝ)
    ((62 : ℝ) • Matrix.diagonal (s2Real s2LeInt 10) -
      (G_rat - ∑ j : Fin 1, c_coeff j • Matrix.vecMulVec (u_vec j) (u_vec j))).PosSemidef := by
  have h := upperCheck_cert (pDen := 64) (c4 := c4aSp) (by norm_num) (by decide)
    gram_symm_all.2.2.1 ptp_checks_all.2.1 (fun i hi ↦ by
      simpa [decide_eq_true_eq] using allBelowShift_spec pap_aSp_check i (Nat.zero_le _) hi)
  simpa only [Int.cast_ofNat] using h

lemma upper_aSm_cert :
    let G_rat := gramRat gaSmArr 6
    let u_vec : Fin 1 → Fin 6 → ℝ := fun _ ↦ vecFromList uaSmArr 6
    let c_coeff : Fin 1 → ℝ := fun _ ↦ (12 : ℝ) / (c4aSm : ℝ)
    ((38 : ℝ) • Matrix.diagonal (s2Real s2Const2 6) -
      (G_rat - ∑ j : Fin 1, c_coeff j • Matrix.vecMulVec (u_vec j) (u_vec j))).PosSemidef := by
  have h := upperCheck_cert (pDen := 64) (c4 := c4aSm) (by norm_num) (by decide)
    gram_symm_all.2.2.2.1 ptp_checks_all.2.2.1 (fun i hi ↦ by
      simpa [decide_eq_true_eq] using allBelowShift_spec pap_aSm_check i (Nat.zero_le _) hi)
  simpa only [Int.cast_ofNat] using h

lemma upper_odd_cert :
    let G_rat := gramRat goddArr 16
    let u_vec : Fin 1 → Fin 16 → ℝ := fun _ ↦ vecFromList uoddArr 16
    let c_coeff : Fin 1 → ℝ := fun _ ↦ (8 : ℝ) / (c4odd : ℝ)
    ((113 : ℝ) • Matrix.diagonal (s2Real s2Const1 16) -
      (G_rat - ∑ j : Fin 1, c_coeff j • Matrix.vecMulVec (u_vec j) (u_vec j))).PosSemidef := by
  have h := upperCheck_cert (pDen := 128) (c4 := c4odd) (by norm_num) (by decide)
    gram_symm_all.2.2.2.2 ptp_checks_all.2.2.2 (fun i hi ↦ by
      rcases (by omega : i < 4 ∨ (4 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 12) ∨ (12 ≤ i ∧ i < 16)) with
        h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
      · simpa [decide_eq_true_eq] using allBelowShift_spec pap_odd_check_0 i (Nat.zero_le _) h0
      · simpa [decide_eq_true_eq] using allBelowShift_spec pap_odd_check_1 i h1a h1b
      · simpa [decide_eq_true_eq] using allBelowShift_spec pap_odd_check_2 i h2a h2b
      · simpa [decide_eq_true_eq] using allBelowShift_spec pap_odd_check_3 i h3a h3b)
  simpa only [Int.cast_ofNat] using h

lemma eSm_trace_cert :
    ∑ a : Fin 6, (s2Real s2Const2 6 a)⁻¹ * gramRat geSmArr 6 a a ≤ 90 := by
  have hcast : (sumNat 6 (fun i ↦ get2D geSmArr i i) : ℝ) ≤ 2 * 90 * 1073741824 := by
    exact_mod_cast eSm_trace_check
  have hs : ∑ a : Fin 6, (s2Real s2Const2 6 a)⁻¹ * gramRat geSmArr 6 a a =
      (sumNat 6 (fun i ↦ get2D geSmArr i i) : ℝ) / (2 * 1073741824) := by
    rw [sumNat_eq_sum_fin, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [s2Real, s2Const2, gramRat]; ring
  rw [hs]
  linarith

end CircularCutoutCerts

end TensorGrid

end Papers.arxiv_2609_26459
