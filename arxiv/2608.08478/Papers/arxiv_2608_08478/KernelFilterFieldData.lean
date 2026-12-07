module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08478.KernelFilterNonFieldData

/-!
# Coset-Rank and Orbit-Reduction Certificates for the Field Spread Class

This module provides the kernel-verified data tables for the field-class binary `[4 × 4, 4, 4]`
spread code `spreadField`:

1. `spreadTableField`, `allowedField` (the `30` coset indices in `1..4095` whose coset
   `rowZeroEmbed i + spreadField` has minimum rank `≥ 3`), and the packed witness table
   `certField` (`16 × 32` words covering all `4096` coset indices), verified by
   `checkCosetCert_certField`.
2. Pure-arithmetic (`%`, `/`, `+`, `*`) `4 × 4` binary matrix helpers (`xor4Nat`, `xor16Nat`,
   `mulRowFast`, `mulMatFast`, `transMatFast`, `xor6Nibble`, `xorComb6`, `checkAnn6`), together
   with `FieldOrbitCert`, `checkFieldOrbitCert`, `checkFieldOrbitCerts`, `checkTrianglesCovered`,
   and the `70`-entry table `fieldOrbitCerts` mapping every canonical surviving XOR-triangle
   `(u, v)` (`u < v < u ^^^ v` in `allowedField`) via an explicit pair
   `(A, B) ∈ GL(4, 2) × GL(4, 2)` to one of the four orbit representatives
   `fieldOrbitRep 0, ..., 3` (orbit sizes `30, 5, 30, 5`), verified in the Lean kernel by
   `checkFieldOrbitCerts_ok` and `checkTrianglesCovered_ok`.

All certificates are checked under standard Lean axioms only (`rfl`/`decide`).

## Main declarations

* `Papers.arxiv_2608_08478.spreadTableField`: precomputed 16-element table of `spreadField`.
* `Papers.arxiv_2608_08478.allowedField`: the `30` surviving coset indices of `spreadField`.
* `Papers.arxiv_2608_08478.certField`, `Papers.arxiv_2608_08478.certField_shape`,
  `Papers.arxiv_2608_08478.checkCosetCert_certField`: packed rank-`≤ 2` coset certificate.
* `Papers.arxiv_2608_08478.xor4Nat`, `Papers.arxiv_2608_08478.xor16Nat`,
  `Papers.arxiv_2608_08478.mulRowFast`, `Papers.arxiv_2608_08478.mulMatFast`,
  `Papers.arxiv_2608_08478.transMatFast`, `Papers.arxiv_2608_08478.xor6Nibble`,
  `Papers.arxiv_2608_08478.xorComb6`, `Papers.arxiv_2608_08478.checkAnn6`: pure-arithmetic
  `4 × 4` binary matrix operations.
* `Papers.arxiv_2608_08478.FieldOrbitCert`, `Papers.arxiv_2608_08478.fieldOrbitRepNat`,
  `Papers.arxiv_2608_08478.checkFieldOrbitCert`,
  `Papers.arxiv_2608_08478.checkFieldOrbitCerts`,
  `Papers.arxiv_2608_08478.checkTrianglesCovered`: orbit-reduction witness record and checkers.
* `Papers.arxiv_2608_08478.fieldOrbitCerts`, `Papers.arxiv_2608_08478.checkFieldOrbitCerts_ok`,
  `Papers.arxiv_2608_08478.checkTrianglesCovered_ok`: the `70` verified orbit-reduction
  certificates covering all surviving field-class kernels.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`), Section 5 (lines 285--325),
  field-class coset-rank filtering (`30` surviving cosets, `70` surviving kernels, `4` orbits of
  sizes `30, 5, 30, 5`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08478

/-! ### 1. Field Spread Table and `30` Surviving Coset Indices -/

/-- Precomputed 16-element table for `spreadField`. -/
def spreadTableField : SpreadTable16 :=
  ⟨0x0000, 0x829f, 0x41de, 0xc341,
   0x29f7, 0xab68, 0x6829, 0xeab6,
   0x1dea, 0x9f75, 0x5c34, 0xdeab,
   0x341d, 0xb682, 0x75c3, 0xf75c⟩

/-- Unfolding characterization of `spreadTableField`. -/
theorem spreadTableField_def :
    spreadTableField =
      ⟨0x0000, 0x829f, 0x41de, 0xc341, 0x29f7, 0xab68, 0x6829, 0xeab6,
       0x1dea, 0x9f75, 0x5c34, 0xdeab, 0x341d, 0xb682, 0x75c3, 0xf75c⟩ := by
  rfl

/-- The `30` good coset indices of `spreadField` whose cosets have minimum rank `≥ 3`. -/
def allowedField : List Nat :=
  [300, 344, 587, 675, 871, 1019, 1142, 1157, 1326, 1449,
   1742, 1749, 1933, 2018, 2106, 2284, 2326, 2484, 2639, 2673,
   2839, 2909, 3226, 3263, 3475, 3522, 3641, 3828, 3937, 4056]

/-- Unfolding characterization of `allowedField`. -/
theorem allowedField_def :
    allowedField =
      [300, 344, 587, 675, 871, 1019, 1142, 1157, 1326, 1449,
       1742, 1749, 1933, 2018, 2106, 2284, 2326, 2484, 2639, 2673,
       2839, 2909, 3226, 3263, 3475, 3522, 3641, 3828, 3937, 4056] := by
  rfl

/-! ### 2. Packed Coset-Rank Witness Table for `spreadField` -/

/-- Packed rank-`≤ 2` coset witnesses for all nonzero cosets of `spreadField` outside
`allowedField`. -/
def certField : List (List Nat) := [
  [
    0x530610520210430410420000, 0x530610520210430410420210, 0x860860820820840840420420,
    0xa60a60c20c20a40a40420420, 0x850810850810840410840410, 0x950c10950c10940410940410,
    0x830870870830430840840430, 0xc30b70b70c30430b40b40430, 0x830810820210830810820210,
    0x930a10920210930a10920210, 0x850870520820870850820520, 0xa50a70520d20a70a50d20520,
    0x860610870810870810860610, 0x960610970e10970e10960610, 0x530860850830830850860530,
    0x530b60b50d30d30b50b60530, 0x530610520210430410420210, 0x530610520210430410420210,
    0xb60960d20920b40940420420, 0x960b60920d20940b40420420, 0xb50e10a50a10b40410a40410,
    0xa50a10b50e10a40410b40410, 0xd30970a70930430940a40430, 0x930a70970d30430a40940430,
    0xd30e10d20210c30c10c20210, 0xc30c10c20210d30e10d20210, 0xb50970520920b70950c20520,
    0x950b70520c20970b50920520, 0xb60610a70a10b70c10a60610, 0xa60610b70c10a70a10b60610,
    0x530960a50930c30950a60530, 0x530a60950c30930a50960530
  ],
  [
    0x860860820820840840420420, 0xa60a60c20c20a40a40420420, 0x860860820820840840420420,
    0xa60a60c20c20a40a40420420, 0x529961c23c23840840840840, 0x961a58a1a000a58529961c23,
    0x93a435c23c23840840840840, 0x87e43543593a967a18c23c23, 0xb48961820820a7241d820820,
    0x961b48a7295c21a41d961a72, 0x92a41882082092a967820820, 0x87e41896741896792a87e000,
    0x860860b66a48a1ab66860860, 0xa48a48a1ab66b6641da1a41d, 0x860860a48418b58e18860860,
    0xa48418b48418a58a18b58e18, 0x21a435435a5821ab66420420, 0x21a435435b66b6692a420420,
    0x82a82ac1fa1882a82a420420, 0x834a18d3b834834a18420420, 0x529a7281a967a72967a40a40,
    0x834b58a72834a40a40b58a72, 0x83a961435e1883ae18a40a40, 0x96143543595ca40a40961e18,
    0x21a82aa4896721a967c20c20, 0xa48a48c20c2096792aa1a93a, 0xb48961a48418b58e18c20c20,
    0x961418c20c20834a18961834, 0xb48d3bc23c2381a41da60a60, 0xa60a60b48834834d3bc23c23,
    0x529a72c23c23a72b66a60a60, 0xa60a60a72b66b66529c23a72
  ],
  [
    0x850810850810840410840410, 0x950c10950c10940410940410, 0x534415612415840840840840,
    0x53441561241561293ba79534, 0x850810850810840410840410, 0x950c10950c10940410940410,
    0x425215a63a63840840840840, 0xb54215435415a63a63535b54, 0xb48810b5481094d810535810,
    0xb54535b48a7900094d535b54, 0x850615850d34d3485093b850, 0xd34615c2cc2c92693b87ed34,
    0x534810c2f810525810e17810, 0x534525e1787e52594d87e534, 0x850a51850b48a51850b64850,
    0xb64215612a51612215a51b64, 0x83aa5143583aa51410c2c410, 0x864864435a51926410a51410,
    0x534b64612d34612940b64940, 0x534864612834940854940534, 0x42542593bc2f000410e17410,
    0x834425e17834834410a79410, 0x425215435415525940535940, 0x854215854415940854940854,
    0xe17535a63a6383ac10535c10, 0x854c10854c10a63a63535854, 0xb48a51a63a63a5195094d950,
    0x950615950a51a63a63a51834, 0x534b64b54d34d34c10b64c10, 0x534c10854c10834854864534,
    0xa7921561283a61295094d950, 0x950864950a79612215864864
  ],
  [
    0x830870870830430840840430, 0xc30b70b70c30430b40b40430, 0xd26977e1fb62840840840840,
    0x83ed26b6252cd26b6252c83e, 0x425931a63a63840840840840, 0x42542593197ca63a6393183e,
    0x830870870830430840840430, 0xc30b70b70c30430b40b40430, 0x830b5c92c830830d2652c830,
    0xb7cd26c2c52cd2697c52c92c, 0xa59870870418870a59a7b870, 0xa7b418a5941883ea7bc1fa59,
    0x000870870b6287093195c870, 0x83e95c93195c83eb6293141d, 0x83097721f830830b7cb7c830,
    0xb7c418977418977c3f21fc2f, 0xd26c3f81ab62430d2681a430, 0x864864b62c2c430b62864430,
    0x97c93192c52cb4093152cb40, 0x86486493152cb5cb40b40864, 0x42542581ac2fb40a5981ab40,
    0x425425977b7c977b40b40a59, 0x42542521fa7b430d3fa7b430, 0x42542521f95c430a7b21f430,
    0x81a977a63a63c3041d81ac30, 0xc30d3f977c30a63a6352c41d, 0xd26931a63a63b7093192cb70,
    0xe1fb70b70418a63a6393192c, 0x81ab5c81aa7bb7041d81ab70, 0x864b70b70b5cb5ca7b864864,
    0xa5941821fb62c30a5997cc30, 0xc30864b62c30000b62864864
  ],
  [
    0x830810820210830810820210, 0x930a10920210930a10920210, 0xa12c31820820612a62820820,
    0xc12b72612a62612c31c31a72, 0x529810c31810b72810a58810, 0x529b72b72423a58c31c3183e,
    0x830615423830830946c12830, 0xc12615c1242394687e946615, 0x830810820210830810820210,
    0x930a10920210930a10920210, 0xa12615820820a12b7e820820, 0x43e615a1243e83e94ba12615,
    0xe1781095d810b62810e17810, 0x43e84eb6243ee17b6287e95d, 0x830000612830830529a58830,
    0x529a5861284e612529d3f94b, 0x82a82a000210b62946a58210, 0x864864b62210946b62864210,
    0x82a82a61292061282ab5c920, 0x864864920b5c61295d920864, 0xe17a72423a10a72946e17a10,
    0x529a10a72423946a10946a72, 0xa12615423930a12b7eb7e930, 0x930615a1242393095da12615,
    0xe1782ab4e210b7282ae17210, 0xb4eb72b72210e1794bd3f210, 0x82ac31c31920c1282ac12920,
    0xc1261592043ea58c31920615, 0x43ec31c31a10a62a6294ba10, 0x864a10a62a62b5ca10c31864,
    0xa12a72612930612a62c12930, 0x930b72612a62930b62a12a72
  ],
  [
    0x850870520820870850820520, 0xa50a70520d20a70a50d20520, 0x534977820820a62a62820820,
    0x53492aa62a62b4692ae1f534, 0x850951850951d34850b46850, 0xd3400042342395197c951d34,
    0xd29870870423870b54535870, 0xb54535423423d29a18535b54, 0x21a53582082021ab54820820,
    0xb5453584e97c21a97c535b54, 0x850870520820870850820520, 0xa50a70520d20a70a50d20520,
    0x534870870c1d870d2943b870, 0x534d29a1a84ed2943ba1a534, 0x850b64850a1893a850b64850,
    0xb64a1897793a977a18e1fb64, 0x21a82a52083a21ab46b46520, 0x86486452093ab4692a864520,
    0x534b64d20d34d34b54b64d20, 0x534864854d20834854d20534, 0xd29977a5042381ad2981aa50,
    0xa50d29423423834a50000834, 0x83a535a7042383ab46535a70, 0x854a70423423a70854535854,
    0x21a535d2083a21a82a535d20, 0x854535854d20977854d20854, 0x82a95152095182a82a43b520,
    0x834a18520834951a18951520, 0x534b64a70d34a62a62b64a70, 0x534a70a62a62a70854864534,
    0xd29951a50951a62a6297ca50, 0xa50864a62a62951a50951864
  ],
  [
    0x860610870810870810860610, 0x960610970e10970e10960610, 0x860860b66966c12426860860,
    0xc12d26c12b66426426946b46, 0xa61810a43810617810b46810, 0xa43a43617d2fb46d3ba61a61,
    0xa61870870a43870215c12870, 0xc12a43c1297b946215a61a61, 0xd26810617810617810a4b810,
    0x84ed2661752cd26a4b52c95d, 0xa59870870a7b87092643b870, 0x92693ba5997b92643b43ba59,
    0x860610870810870810860610, 0x960610970e10970e10960610, 0x860860d2f966b58215860860,
    0x84e21596684e966215b5894b, 0xd26610a43a43426426b46610, 0xa43610966b66426426946610,
    0x95d960a43a43426426d3b960, 0x960a43d3b834834426960834, 0xa59e10617b5861794693be10,
    0x834b58617e10834e10946834, 0x83a97095d83a83a215b46970, 0xa7b215970d2f970215d2fb46,
    0xa61e1061783a61792694be10, 0x926000617e10926e10a61a61, 0xa61970000b58c12d26c12970,
    0xc12d2697083497043ba61a61, 0x97b61093b96694b96643b610, 0x83461096683483443b43b610,
    0xa59960b6683ac12215c12960, 0x960215c12b66b66215960a59
  ],
  [
    0x530860850830830850860530, 0x530b60b50d30d30b50b60530, 0x860860c31e18b72426860860,
    0x83eb72b72a79426c31c31e18, 0x850531850951a51850531850, 0x961531931a51951c31531a61,
    0x830a61a4383083096721f830, 0xa43a4396787e52587ea61a61, 0x83096192c830830a79a4b830,
    0x96184e84ea79a4ba4b96192c, 0x850531850967c3e850531850, 0x43e53196743e967a4b53183e,
    0x860860b4ec1d525931860860, 0x43e52593143e525c1d931c1d, 0x530860850830830850860530,
    0x530b60b50d30d30b50b60530, 0x530a51a43a43a5142681a530, 0x530a43000a51426426a51530,
    0xb60931a43a4342693192cb60, 0xa43b6093192c426854b60854, 0xb5053181a96781a967531b50,
    0xc3e531b50a79967b50531c1d, 0xd3096121fe18525e18b7ed30, 0x961525854d30d30854961854,
    0xd30a6181a967b7296781ad30, 0x854b72b72d30d30854a61a61, 0xb50531c31951a51931531b50,
    0x961531b50a51951b50531a61, 0xb60c31c3143e52500081ab60, 0x854b6085443e525c31b60854,
    0x530951b4e951b72a79a4b530, 0x530b72b72a79951a4b951530
  ],
  [
    0x530610520210430410420210, 0x530610520210430410420210, 0x92ac31c31415c12b66420420,
    0xc12415c12415b66c31420420, 0xa61531c31951a51410531410, 0x961531931a51951410531410,
    0xa61a61823823430b54c12430, 0xc12415c12415430000a61430, 0xb48961b54210617b5497c210,
    0x961b4861721061797c961210, 0x92a53152096792a967531520, 0xa7b531520c3e96792a531520,
    0xe17610823823c3e931823610, 0xc3e610931b66b6684d931610, 0x530a51823823a51d3f823530,
    0x530b48977a5197784da51530, 0x530610520210430410420210, 0x530610520210430410420210,
    0x97c931b54415c3e931420420, 0xb5441593141587797c420420, 0xe17531617967617410531410,
    0x817531617867617410531410, 0x829961d3f415430829a7b430, 0x961415867415430867961430,
    0xa61a61617210617967e17210, 0x817877617210617867a61210, 0xa61531520951a51931531520,
    0x961531520a51951c31531520, 0xb48610c31b48829b54a7b610, 0xb54610817000817c31c31610,
    0x530951b66951c12b66c12530, 0x530877c12b6695197c951530
  ],
  [
    0xb60960d20920b40940420420, 0x960b60920d20940b40420420, 0xa7900093b966b72966420420,
    0x85db72b72a7996693b420420, 0xa61a61823823b72940823940, 0xd34b72b7281d940529940a61,
    0xa61a61823823b40d29823b40, 0x85d435435b5cd29b40b40a61, 0xa79b5c95d92021aa79b5c920,
    0x21a81d920a7921a41d92041d, 0xa59418d20d34d34a5993bd20, 0xd34418a59d2084d93bd20d34,
    0xd2996082382394dd29823960, 0x960d2985d81dd2941d96041d, 0xb60418823823e1f966823b60,
    0x529b60966418966529b6084d, 0x85943543596621a966420420, 0x21a435435b7e966c1d420420,
    0xb60960d20920b40940420420, 0x960b60920d20940b40420420, 0x529829859879b40529879b40,
    0x529d29867867867b40b40a59, 0x829435435000829940b7e940, 0xb7e43543586794086794095d,
    0xa61a61d20879b72879879d20, 0x21ab72b72d20867867d20a61, 0xa61a6185992094d85994d920,
    0xe1f418920867867867920a61, 0xb6082993bd34d3496693bb60, 0xd34b60966b5c96693bb60d34,
    0x529960859418b72529879960, 0x960b72b72418d29529960a59
  ],
  [
    0xb50e10a50a10b40410a40410, 0xa50a10b50e10a40410b40410, 0xa12a72612b62612a62a40a40,
    0xc12b72612a62a40a40a12a72, 0x425951863951b72410d3b410, 0x425b72b72d2f951410951410,
    0x425215863863b40863c12b40, 0xc12215c12415525b40b40615, 0xd26a72863a10a72863535a10,
    0x000a10a7292cd26a10535a72, 0xa12615a50863a12863d3ba50, 0xa50615a12b7e84da50a12615,
    0x534e10a48b62b62b7eb7ee10, 0x534525b62e10525e1084d534, 0xb50215612a48612215000b50,
    0xa48215b5093a612b5084d93a, 0xd26435435b62b62410b7e410, 0x817435b6293ad26410817410,
    0x534415612415b40879879b40, 0x534415612415612b40b40534, 0xb50e10a50a10b40410a40410,
    0xa50a10b50e10a40410b40410, 0xa12215435415a12215a40a40, 0x425215a12415a40a40a12615,
    0x879e10a48a48b72879535e10, 0x817b72b72e10817e1053593a, 0xb50951a48951c12d26c12b50,
    0xc12615b5092c951b50951615, 0x534525d2fa10a62a62d3ba10, 0x534a10a62a62525a10817534,
    0xa12951a50951612a62c12a50, 0xa50b72612a62951a50951a72
  ],
  [
    0xd30970a70930430940a40430, 0x930a70970d30430a40940430, 0x000c31c31e18a62a62a40a40,
    0x926e18a62a62a40a40c31e18, 0x425c31c31863863940a58940, 0x425425a1a81d940c3194081d,
    0x42542586386343086397b430, 0x42542585d97b430a1821f430, 0xb48c1d86393086386352c930,
    0x930b48b4852c93041d52c41d, 0x97b926a7086386386397ba70, 0x926a70000418a7097b84d84d,
    0xa1a970a48a48a1a41d94d970, 0xa48a4897081d97041da1a41d, 0xd30b64a48418b58e18b64d30,
    0xb64418b48d30d30a18b58b64, 0x859926859a58430926a58430, 0x926a58a1a97b43097ba1a430,
    0x95db6495da18c3e940b64940, 0xb6487787752c940a18940b64, 0x425425859b58b58859a40a40,
    0x425425877c3ea40a40b58877, 0xd30970a70930430940a40430, 0x930a70970d30430a40940430,
    0xd30926a48a48a1a92652cd30, 0x926877877d30d3041da1a877, 0xb48970c31418b58e18a58970,
    0xa48418970418970c31c31e18, 0xb48c31a70b48a62a62b64a70, 0xb64a70a62a62a70c31c31b64,
    0x859418859930a62a6294d930, 0x930877a62a6293094d21f877
  ],
  [
    0xd30e10d20210c30c10c20210, 0xc30c10c20210d30e10d20210, 0x843843612843612b46c20c20,
    0x85d92ac20c2061292aa79b46, 0x843931423423863c10823c10, 0xa43c10931c10a63a63931c23,
    0x843843423423c30863823c30, 0xc30a43423c30a63a63c23c23, 0xa79c3f863210863863a4b210,
    0x85d95c85d210a4ba4ba79210, 0xa59615d20863863863a4bd20, 0x43e615a59d20a4b92ad20615,
    0xd29e1082382395c931823e10, 0x85dd29931e10d29e1093185d, 0xd30b64612823612529823d30,
    0xb64b58612d30d30529b58b64, 0x859c3fa4321092ab46b46210, 0xa43a43817210b4692a817210,
    0x879931d20a43612931b64d20, 0xa43a43931d20612000d20b64, 0x529e10423423b58529879e10,
    0x817b58423e10817e10817a59, 0xd30615423423829b46b46d30, 0x000615423d30d30c3fc3f615,
    0xd30e10d20210c30c10c20210, 0xc30c10c20210d30e10d20210, 0x859931a63a63b58931c20c20,
    0x43e615c20c20a63a63931615, 0x829b64c23c23829c10b64c10, 0xb64c10817c10817a4bc23c23,
    0x529829612c23c30529879c30, 0xc30d29612c30612529c23c23
  ],
  [
    0xb50970520920b70950c20520, 0x950b70520c20970b50920520, 0x843843843b62b62946c20c20,
    0x534e18c20c20946b62946534, 0x843a51423423a51950823950, 0x950a43950a51a63a63a51c23,
    0x843843423423b70863823b70, 0xa43b70b70423a63a63c23c23, 0x21a535863920863863535920,
    0x21a535920b7c21aa4b92081d, 0x97bd3b52086386386343b520, 0xa7b93b52097ba4b43b43b520,
    0x534970823b62b6243b823970, 0x53481d97081d970b6243b534, 0xb50a51823823a51e18823b50,
    0xb7ce18b50a51c1fb50a51e18, 0x21aa51520b62a5194697b520, 0xa43a43520a51946b62a51520,
    0x534d3ba43920000b7cd3b920, 0xa43a43920b7c877d3b920534, 0xb5082942342382994693bb50,
    0xb7c877b50423946b50946877, 0x829970423423829e18535970, 0xa7b535970423970a7b535e18,
    0x21a535a63a6321a000c20c20, 0x21a535c20c20a63a63535877, 0xb50970520920b70950c20520,
    0x950b70520c20970b50920520, 0x534829c23c23b7082943bb70, 0x534b70b7097ba4b43bc23c23,
    0x829829c23b62b62950a4b950, 0x950877950b4e877b62c23c23
  ],
  [
    0xb60610a70a10b70c10a60610, 0xa60610b70c10a70a10b60610, 0xa12843843843a12426a60a60,
    0xa60a60a1252c426426a1285d, 0x843961843843d34c10a58c10, 0x961c10617c1061797c961d34,
    0x843843843843b70215b5cb70, 0x85db70b7093a96721500093a, 0x97c961617a10617b7c52ca10,
    0x961a1061752c617a1096192c, 0xa12b4ea70d34a1296743ba70, 0xd34a70a12c2ca7043ba12d34,
    0xe17610b4ec2f95c43be17610, 0x85d610e1795ce1743b43b610, 0xb60215c2fa5893a215a58b60,
    0xb7cb6097793a977215b6093a, 0x859610859a58426426a58610, 0x81761081793a426426817610,
    0xb60b5c92cd34d3442652cb60, 0xd34b6087752c426426b60d34, 0xe17977617a10617967e17a10,
    0x817a10617867617a10817877, 0xa12961a70c2fa1221595ca70, 0x961a70a12867a70215961c2f,
    0xe17977617967617c10e17c10, 0x817c10617c10617867817877, 0x859961859a58b70859a58b70,
    0x961b70b7086786786796192c, 0xb60610a70a10b70c10a60610, 0xa60610b70c10a70a10b60610,
    0xa12215859000a12215a60a60, 0xa60a60a1297c877215a12877
  ],
  [
    0x530960a50930c30950a60530, 0x530a60950c30930a50960530, 0x843a72843843a72426a60a60,
    0xa60a60a72b66426426946a72, 0x843531843843a1a950531950, 0x95053195081db4681d531b46,
    0x843843843843c30b5421fc30, 0xc3052521fc30525a18946b54, 0xd26a72b54930a72b54c2c930,
    0x930d26a72c2c93081dc3fa72, 0x43e531a5043e94b926531a50, 0xa50531c2cc2c926a5053194b,
    0xa1a960b6643e525b66000960, 0x960525a1ab6652581d96081d, 0x530c3f21f96694b96694b530,
    0x530a18966d2f966a1821f530, 0x530926b66966426426b46530, 0x530d26966b66426426946530,
    0x879960b54a18426b54879960, 0x960a18c2cc2c426426960b54, 0x879531a50879a72946531a50,
    0xa50531a72867946a50531a72, 0xc1f52521f930525b46b46930, 0x93052586786793086721fb46,
    0x879926d3f879c30926879c30, 0xc30d3f867c30926867a1a94b, 0xd26531e1fa18e1f950531950,
    0x950531950867d26867531000, 0x43e525b54966525b54a60a60, 0xa60a6096643e52594bd2fb54,
    0x530960a50930c30950a60530, 0x530a60950c30930a50960530
  ]
]

/-- Structural length check for `certField` (`16` chunks of `32` words = `4096` entries). -/
theorem certField_shape : certField.length = 16 ∧ ∀ c ∈ certField, c.length = 32 := by
  decide

/-! Local reducible mirror of `checkCosetCert` for fast kernel verification without exposing
`KernelFilterNonFieldData`. -/

private def getLocal (t : SpreadTable16) (k : Nat) : Nat :=
  if k < 8 then
    if k < 4 then
      if k < 2 then if k == 0 then t.s0 else t.s1
      else if k == 2 then t.s2 else t.s3
    else
      if k < 6 then if k == 4 then t.s4 else t.s5
      else if k == 6 then t.s6 else t.s7
  else
    if k < 12 then
      if k < 10 then if k == 8 then t.s8 else t.s9
      else if k == 10 then t.s10 else t.s11
    else
      if k < 14 then if k == 12 then t.s12 else t.s13
      else if k == 14 then t.s14 else t.s15

private def dot4Local (a v : Nat) : Nat :=
  ((a % 2) * (v % 2) + (a / 2 % 2) * (v / 2 % 2) +
    (a / 4 % 2) * (v / 4 % 2) + (a / 8 % 2) * (v / 8 % 2)) % 2

private def mulVecZeroLocal (s idx v : Nat) : Bool :=
  dot4Local (s % 16) v == 0 &&
  dot4Local (idx % 16) v == dot4Local (s / 16 % 16) v &&
  dot4Local (idx / 16 % 16) v == dot4Local (s / 256 % 16) v &&
  dot4Local (idx / 256 % 16) v == dot4Local (s / 4096 % 16) v

private def checkOneLocal (t : SpreadTable16) (allowed : List Nat) (idx w : Nat) : Bool :=
  if w == 0 then idx == 0 || allowed.contains idx
  else
    let k := w % 16
    let n1 := w / 16 % 16
    let n2 := w / 256 % 16
    let s := getLocal t k
    n1 != 0 && n2 != 0 && n1 != n2 &&
      mulVecZeroLocal s idx n1 && mulVecZeroLocal s idx n2

private def checkPack8Local (t : SpreadTable16) (allowed : List Nat) (base p : Nat) : Bool :=
  let p1 := p / 4096
  let p2 := p1 / 4096
  let p3 := p2 / 4096
  let p4 := p3 / 4096
  let p5 := p4 / 4096
  let p6 := p5 / 4096
  let p7 := p6 / 4096
  checkOneLocal t allowed base (p % 4096) &&
  checkOneLocal t allowed (base + 1) (p1 % 4096) &&
  checkOneLocal t allowed (base + 2) (p2 % 4096) &&
  checkOneLocal t allowed (base + 3) (p3 % 4096) &&
  checkOneLocal t allowed (base + 4) (p4 % 4096) &&
  checkOneLocal t allowed (base + 5) (p5 % 4096) &&
  checkOneLocal t allowed (base + 6) (p6 % 4096) &&
  checkOneLocal t allowed (base + 7) (p7 % 4096)

private def checkChunkLocal (t : SpreadTable16) (allowed : List Nat) (base : Nat) :
    List Nat → Bool
  | [] => true
  | p :: ps => checkPack8Local t allowed base p && checkChunkLocal t allowed (base + 8) ps

private def checkCosetCertLocal (t : SpreadTable16) (allowed : List Nat) (base : Nat) :
    List (List Nat) → Bool
  | [] => true
  | c :: cs => checkChunkLocal t allowed base c && checkCosetCertLocal t allowed (base + 256) cs

private theorem getLocal_eq (t : SpreadTable16) (k : Nat) : getLocal t k = t.get k := by
  rw [SpreadTable16.get_def]; rfl

private theorem dot4Local_eq (a v : Nat) : dot4Local a v = dot4Nat a v := by
  rw [dot4Nat_def]; rfl

private theorem mulVecZeroLocal_eq (s idx v : Nat) :
    mulVecZeroLocal s idx v = mulVecZeroNat s idx v := by
  rw [mulVecZeroNat_def]; simp only [mulVecZeroLocal, dot4Local_eq]

private theorem checkOneLocal_eq (t : SpreadTable16) (allowed : List Nat) (idx w : Nat) :
    checkOneLocal t allowed idx w = checkOne t allowed idx w := by
  rw [checkOne_def]
  simp only [checkOneLocal, getLocal_eq, mulVecZeroLocal_eq]

private theorem checkPack8Local_eq (t : SpreadTable16) (allowed : List Nat) (base p : Nat) :
    checkPack8Local t allowed base p = checkPack8 t allowed base p := by
  rw [checkPack8_def]
  simp only [checkPack8Local, checkOneLocal_eq]

private theorem checkChunkLocal_eq (t : SpreadTable16) (allowed : List Nat) :
    ∀ (base : Nat) (ps : List Nat),
      checkChunkLocal t allowed base ps = checkChunk t allowed base ps
  | _, [] => by simp [checkChunkLocal]
  | base, p :: ps => by
    simp only [checkChunkLocal, checkChunk_cons, checkPack8Local_eq,
      checkChunkLocal_eq t allowed (base + 8) ps]

private theorem checkCosetCertLocal_eq (t : SpreadTable16) (allowed : List Nat) :
    ∀ (base : Nat) (cs : List (List Nat)),
      checkCosetCertLocal t allowed base cs = checkCosetCert t allowed base cs
  | _, [] => by simp [checkCosetCertLocal]
  | base, c :: cs => by
    simp only [checkCosetCertLocal, checkCosetCert_cons, checkChunkLocal_eq,
      checkCosetCertLocal_eq t allowed (base + 256) cs]

/-- Kernel-checked certificate verifying that every nonzero coset of `spreadField` outside
`allowedField` has a matrix of rank at most `2`. -/
theorem checkCosetCert_certField :
    checkCosetCert spreadTableField allowedField 0 certField = true := by
  rw [← checkCosetCertLocal_eq]
  rfl

/-! ### 3. Pure-Arithmetic `4 × 4` Binary Matrix Operations and `70`-Triangle Checker -/

/-- Pure-arithmetic 4-bit XOR using only GMP kernel primitives (`%`, `/`, `+`, `*`). -/
def xor4Nat (a b : Nat) : Nat :=
  (a % 2 + b % 2) % 2 +
  (a / 2 % 2 + b / 2 % 2) % 2 * 2 +
  (a / 4 % 2 + b / 4 % 2) % 2 * 4 +
  (a / 8 % 2 + b / 8 % 2) % 2 * 8

/-- Unfolding characterization of `xor4Nat`. -/
theorem xor4Nat_def (a b : Nat) :
    xor4Nat a b =
      (a % 2 + b % 2) % 2 +
      (a / 2 % 2 + b / 2 % 2) % 2 * 2 +
      (a / 4 % 2 + b / 4 % 2) % 2 * 4 +
      (a / 8 % 2 + b / 8 % 2) % 2 * 8 := by
  rfl

/-- Pure-arithmetic 16-bit XOR using only GMP kernel primitives. -/
def xor16Nat (a b : Nat) : Nat :=
  xor4Nat (a % 16) (b % 16) +
  xor4Nat (a / 16 % 16) (b / 16 % 16) * 16 +
  xor4Nat (a / 256 % 16) (b / 256 % 16) * 256 +
  xor4Nat (a / 4096 % 16) (b / 4096 % 16) * 4096

/-- Unfolding characterization of `xor16Nat`. -/
theorem xor16Nat_def (a b : Nat) :
    xor16Nat a b =
      xor4Nat (a % 16) (b % 16) +
      xor4Nat (a / 16 % 16) (b / 16 % 16) * 16 +
      xor4Nat (a / 256 % 16) (b / 256 % 16) * 256 +
      xor4Nat (a / 4096 % 16) (b / 4096 % 16) * 4096 := by
  rfl

/-- Pure-arithmetic product of a 4-bit row vector `r` with a 16-bit `4 × 4` binary matrix `b`. -/
def mulRowFast (r b : Nat) : Nat :=
  let r0 := r % 2
  let r1 := r / 2 % 2
  let r2 := r / 4 % 2
  let r3 := r / 8 % 2
  let b0 := b % 16
  let b1 := b / 16 % 16
  let b2 := b / 256 % 16
  let b3 := b / 4096 % 16
  ((r0 * (b0 % 2) + r1 * (b1 % 2) + r2 * (b2 % 2) + r3 * (b3 % 2)) % 2) +
  ((r0 * (b0 / 2 % 2) + r1 * (b1 / 2 % 2) + r2 * (b2 / 2 % 2) + r3 * (b3 / 2 % 2)) % 2) * 2 +
  ((r0 * (b0 / 4 % 2) + r1 * (b1 / 4 % 2) + r2 * (b2 / 4 % 2) + r3 * (b3 / 4 % 2)) % 2) * 4 +
  ((r0 * (b0 / 8 % 2) + r1 * (b1 / 8 % 2) + r2 * (b2 / 8 % 2) + r3 * (b3 / 8 % 2)) % 2) * 8

/-- Unfolding characterization of `mulRowFast`. -/
theorem mulRowFast_def (r b : Nat) :
    mulRowFast r b =
      let r0 := r % 2
      let r1 := r / 2 % 2
      let r2 := r / 4 % 2
      let r3 := r / 8 % 2
      let b0 := b % 16
      let b1 := b / 16 % 16
      let b2 := b / 256 % 16
      let b3 := b / 4096 % 16
      ((r0 * (b0 % 2) + r1 * (b1 % 2) + r2 * (b2 % 2) + r3 * (b3 % 2)) % 2) +
      ((r0 * (b0 / 2 % 2) + r1 * (b1 / 2 % 2) + r2 * (b2 / 2 % 2) + r3 * (b3 / 2 % 2)) % 2) * 2 +
      ((r0 * (b0 / 4 % 2) + r1 * (b1 / 4 % 2) + r2 * (b2 / 4 % 2) + r3 * (b3 / 4 % 2)) % 2) * 4 +
      ((r0 * (b0 / 8 % 2) + r1 * (b1 / 8 % 2) + r2 * (b2 / 8 % 2) +
        r3 * (b3 / 8 % 2)) % 2) * 8 := by
  rfl

/-- Pure-arithmetic `4 × 4` binary matrix product `a * b` on 16-bit encodings. -/
def mulMatFast (a b : Nat) : Nat :=
  mulRowFast (a % 16) b +
  mulRowFast (a / 16 % 16) b * 16 +
  mulRowFast (a / 256 % 16) b * 256 +
  mulRowFast (a / 4096 % 16) b * 4096

/-- Unfolding characterization of `mulMatFast`. -/
theorem mulMatFast_def (a b : Nat) :
    mulMatFast a b =
      mulRowFast (a % 16) b +
      mulRowFast (a / 16 % 16) b * 16 +
      mulRowFast (a / 256 % 16) b * 256 +
      mulRowFast (a / 4096 % 16) b * 4096 := by
  rfl

/-- Pure-arithmetic `4 × 4` binary matrix transpose `aᵀ` on 16-bit encodings. -/
def transMatFast (a : Nat) : Nat :=
  let r0 := a % 16
  let r1 := a / 16 % 16
  let r2 := a / 256 % 16
  let r3 := a / 4096 % 16
  (r0 % 2 + r1 % 2 * 2 + r2 % 2 * 4 + r3 % 2 * 8) +
  (r0 / 2 % 2 + r1 / 2 % 2 * 2 + r2 / 2 % 2 * 4 + r3 / 2 % 2 * 8) * 16 +
  (r0 / 4 % 2 + r1 / 4 % 2 * 2 + r2 / 4 % 2 * 4 + r3 / 4 % 2 * 8) * 256 +
  (r0 / 8 % 2 + r1 / 8 % 2 * 2 + r2 / 8 % 2 * 4 + r3 / 8 % 2 * 8) * 4096

/-- Unfolding characterization of `transMatFast`. -/
theorem transMatFast_def (a : Nat) :
    transMatFast a =
      let r0 := a % 16
      let r1 := a / 16 % 16
      let r2 := a / 256 % 16
      let r3 := a / 4096 % 16
      (r0 % 2 + r1 % 2 * 2 + r2 % 2 * 4 + r3 % 2 * 8) +
      (r0 / 2 % 2 + r1 / 2 % 2 * 2 + r2 / 2 % 2 * 4 + r3 / 2 % 2 * 8) * 16 +
      (r0 / 4 % 2 + r1 / 4 % 2 * 2 + r2 / 4 % 2 * 4 + r3 / 4 % 2 * 8) * 256 +
      (r0 / 8 % 2 + r1 / 8 % 2 * 2 + r2 / 8 % 2 * 4 + r3 / 8 % 2 * 8) * 4096 := by
  rfl

/-- Single-pass 4-bit linear combination of six 4-bit nibbles selected by bits `0..5` of `c`. -/
def xor6Nibble (x0 x1 x2 x3 x4 x5 c : Nat) : Nat :=
  let c0 := c % 2
  let c1 := c / 2 % 2
  let c2 := c / 4 % 2
  let c3 := c / 8 % 2
  let c4 := c / 16 % 2
  let c5 := c / 32 % 2
  ((c0 * (x0 % 2) + c1 * (x1 % 2) + c2 * (x2 % 2) +
    c3 * (x3 % 2) + c4 * (x4 % 2) + c5 * (x5 % 2)) % 2) +
  ((c0 * (x0 / 2 % 2) + c1 * (x1 / 2 % 2) + c2 * (x2 / 2 % 2) +
    c3 * (x3 / 2 % 2) + c4 * (x4 / 2 % 2) + c5 * (x5 / 2 % 2)) % 2) * 2 +
  ((c0 * (x0 / 4 % 2) + c1 * (x1 / 4 % 2) + c2 * (x2 / 4 % 2) +
    c3 * (x3 / 4 % 2) + c4 * (x4 / 4 % 2) + c5 * (x5 / 4 % 2)) % 2) * 4 +
  ((c0 * (x0 / 8 % 2) + c1 * (x1 / 8 % 2) + c2 * (x2 / 8 % 2) +
    c3 * (x3 / 8 % 2) + c4 * (x4 / 8 % 2) + c5 * (x5 / 8 % 2)) % 2) * 8

/-- Unfolding characterization of `xor6Nibble`. -/
theorem xor6Nibble_def (x0 x1 x2 x3 x4 x5 c : Nat) :
    xor6Nibble x0 x1 x2 x3 x4 x5 c =
      let c0 := c % 2
      let c1 := c / 2 % 2
      let c2 := c / 4 % 2
      let c3 := c / 8 % 2
      let c4 := c / 16 % 2
      let c5 := c / 32 % 2
      ((c0 * (x0 % 2) + c1 * (x1 % 2) + c2 * (x2 % 2) +
        c3 * (x3 % 2) + c4 * (x4 % 2) + c5 * (x5 % 2)) % 2) +
      ((c0 * (x0 / 2 % 2) + c1 * (x1 / 2 % 2) + c2 * (x2 / 2 % 2) +
        c3 * (x3 / 2 % 2) + c4 * (x4 / 2 % 2) + c5 * (x5 / 2 % 2)) % 2) * 2 +
      ((c0 * (x0 / 4 % 2) + c1 * (x1 / 4 % 2) + c2 * (x2 / 4 % 2) +
        c3 * (x3 / 4 % 2) + c4 * (x4 / 4 % 2) + c5 * (x5 / 4 % 2)) % 2) * 4 +
      ((c0 * (x0 / 8 % 2) + c1 * (x1 / 8 % 2) + c2 * (x2 / 8 % 2) +
        c3 * (x3 / 8 % 2) + c4 * (x4 / 8 % 2) + c5 * (x5 / 8 % 2)) % 2) * 8 := by
  rfl

/-- Single-pass 16-bit linear combination of six 16-bit matrices selected by bits `0..5` of `c`. -/
def xorComb6 (g0 g1 g2 g3 g4 g5 c : Nat) : Nat :=
  xor6Nibble (g0 % 16) (g1 % 16) (g2 % 16) (g3 % 16) (g4 % 16) (g5 % 16) c +
  xor6Nibble (g0 / 16 % 16) (g1 / 16 % 16) (g2 / 16 % 16) (g3 / 16 % 16)
    (g4 / 16 % 16) (g5 / 16 % 16) c * 16 +
  xor6Nibble (g0 / 256 % 16) (g1 / 256 % 16) (g2 / 256 % 16) (g3 / 256 % 16)
    (g4 / 256 % 16) (g5 / 256 % 16) c * 256 +
  xor6Nibble (g0 / 4096 % 16) (g1 / 4096 % 16) (g2 / 4096 % 16) (g3 / 4096 % 16)
    (g4 / 4096 % 16) (g5 / 4096 % 16) c * 4096

/-- Unfolding characterization of `xorComb6`. -/
theorem xorComb6_def (g0 g1 g2 g3 g4 g5 c : Nat) :
    xorComb6 g0 g1 g2 g3 g4 g5 c =
      xor6Nibble (g0 % 16) (g1 % 16) (g2 % 16) (g3 % 16) (g4 % 16) (g5 % 16) c +
      xor6Nibble (g0 / 16 % 16) (g1 / 16 % 16) (g2 / 16 % 16) (g3 / 16 % 16)
        (g4 / 16 % 16) (g5 / 16 % 16) c * 16 +
      xor6Nibble (g0 / 256 % 16) (g1 / 256 % 16) (g2 / 256 % 16) (g3 / 256 % 16)
        (g4 / 256 % 16) (g5 / 256 % 16) c * 256 +
      xor6Nibble (g0 / 4096 % 16) (g1 / 4096 % 16) (g2 / 4096 % 16) (g3 / 4096 % 16)
        (g4 / 4096 % 16) (g5 / 4096 % 16) c * 4096 := by
  rfl

/-- Verify that `matAt * g * matBt = xorComb6 0x829f 0x41de 0x29f7 0x1dea r1 r2 c` for every
paired `(g, c)`. -/
def checkAnn6 (r1 r2 matAt matBt : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | g :: gs, c :: cs =>
    if Nat.blt c 64 &&
      Nat.beq (mulMatFast (mulMatFast matAt g) matBt)
        (xorComb6 0x829f 0x41de 0x29f7 0x1dea r1 r2 c) then
      checkAnn6 r1 r2 matAt matBt gs cs
    else false
  | _, _ => false

@[simp] theorem checkAnn6_nil_nil (r1 r2 matAt matBt : Nat) :
    checkAnn6 r1 r2 matAt matBt [] [] = true := by
  rfl

@[simp] theorem checkAnn6_nil_cons (r1 r2 matAt matBt c : Nat) (cs : List Nat) :
    checkAnn6 r1 r2 matAt matBt [] (c :: cs) = false := by
  rfl

@[simp] theorem checkAnn6_cons_nil (r1 r2 matAt matBt g : Nat) (gs : List Nat) :
    checkAnn6 r1 r2 matAt matBt (g :: gs) [] = false := by
  rfl

@[simp] theorem checkAnn6_cons_cons (r1 r2 matAt matBt g c : Nat) (gs cs : List Nat) :
    checkAnn6 r1 r2 matAt matBt (g :: gs) (c :: cs) =
      if Nat.blt c 64 &&
        Nat.beq (mulMatFast (mulMatFast matAt g) matBt)
          (xorComb6 0x829f 0x41de 0x29f7 0x1dea r1 r2 c) then
        checkAnn6 r1 r2 matAt matBt gs cs
      else false := by
  rfl

/-- Orbit-reduction witness mapping a canonical surviving coset pair `(u, v)` (`u < v < u ^^^ v`)
of `spreadField` to one of the four orbit representatives `fieldOrbitRep orbIdx`. -/
structure FieldOrbitCert where
  /-- Smaller coset index `u` (`0 < u < 4096`). -/
  u : Nat
  /-- Middle coset index `v` (`u < v < u ^^^ v < 4096`). -/
  v : Nat
  /-- Target orbit index (`0, 1, 2, 3`). -/
  orbIdx : Nat
  /-- 16-bit encoding of `A ∈ GL(4, 2)`. -/
  matA : Nat
  /-- 16-bit encoding of `A⁻¹`. -/
  matAinv : Nat
  /-- 16-bit encoding of `B ∈ GL(4, 2)`. -/
  matB : Nat
  /-- 16-bit encoding of `B⁻¹`. -/
  matBinv : Nat
  /-- Six 6-bit coefficients witnessing
  `Aᵀ * g * Bᵀ ∈ span(spreadField, repA, repB)` for `g ∈ spreadFieldBasis ++ [u * 16, v * 16]`. -/
  annCoefs : List Nat

/-- The four field-class orbit representative pairs `(repA, repB)` as `Nat` pairs, matching
`fieldOrbitRep`. -/
def fieldOrbitRepNat (orbIdx : Nat) : Nat × Nat :=
  match orbIdx with
  | 0 => (0x013f, 0x026d)
  | 1 => (0x013f, 0x06a4)
  | 2 => (0x014c, 0x028b)
  | _ => (0x014c, 0x06be)

/-- Unfolding characterization of `fieldOrbitRepNat`. -/
theorem fieldOrbitRepNat_def (orbIdx : Nat) :
    fieldOrbitRepNat orbIdx =
      match orbIdx with
      | 0 => (0x013f, 0x026d)
      | 1 => (0x013f, 0x06a4)
      | 2 => (0x014c, 0x028b)
      | _ => (0x014c, 0x06be) := by
  rfl

/-- Verify a single field-class orbit-reduction witness `c`. -/
def checkFieldOrbitCert (c : FieldOrbitCert) : Bool :=
  let rep := fieldOrbitRepNat c.orbIdx
  let src := [0x829f, 0x41de, 0x29f7, 0x1dea, c.u * 16, c.v * 16]
  Nat.blt c.orbIdx 4 &&
  Nat.blt c.matA 65536 && Nat.blt c.matAinv 65536 &&
  Nat.blt c.matB 65536 && Nat.blt c.matBinv 65536 &&
  Nat.beq (mulMatFast c.matA c.matAinv) 0x8421 &&
  Nat.beq (mulMatFast c.matB c.matBinv) 0x8421 &&
  checkAnn6 rep.1 rep.2 (transMatFast c.matA) (transMatFast c.matB) src c.annCoefs

/-- Unfolding characterization of `checkFieldOrbitCert`. -/
theorem checkFieldOrbitCert_def (c : FieldOrbitCert) :
    checkFieldOrbitCert c =
      (let rep := fieldOrbitRepNat c.orbIdx
       let src := [0x829f, 0x41de, 0x29f7, 0x1dea, c.u * 16, c.v * 16]
       Nat.blt c.orbIdx 4 &&
       Nat.blt c.matA 65536 && Nat.blt c.matAinv 65536 &&
       Nat.blt c.matB 65536 && Nat.blt c.matBinv 65536 &&
       Nat.beq (mulMatFast c.matA c.matAinv) 0x8421 &&
       Nat.beq (mulMatFast c.matB c.matBinv) 0x8421 &&
       checkAnn6 rep.1 rep.2 (transMatFast c.matA) (transMatFast c.matB) src c.annCoefs) := by
  rfl

/-- Recursively verify every entry in a list of orbit-reduction certificates. -/
def checkFieldOrbitCerts : List FieldOrbitCert → Bool
  | [] => true
  | c :: cs => if checkFieldOrbitCert c then checkFieldOrbitCerts cs else false

@[simp] theorem checkFieldOrbitCerts_nil : checkFieldOrbitCerts [] = true := by
  rfl

@[simp] theorem checkFieldOrbitCerts_cons (c : FieldOrbitCert) (cs : List FieldOrbitCert) :
    checkFieldOrbitCerts (c :: cs) =
      if checkFieldOrbitCert c then checkFieldOrbitCerts cs else false := by
  rfl

/-- Tail-recursive membership test on a list of natural numbers. -/
def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq y x then true else memNatList x ys

@[simp] theorem memNatList_nil (x : Nat) : memNatList x [] = false := by
  rfl

@[simp] theorem memNatList_cons (x y : Nat) (ys : List Nat) :
    memNatList x (y :: ys) = if Nat.beq y x then true else memNatList x ys := by
  rfl

/-- Tail-recursive check whether `certs` contains an entry matching `(u, v)`. -/
def hasCertPair (u v : Nat) : List FieldOrbitCert → Bool
  | [] => false
  | c :: cs => if Nat.beq c.u u && Nat.beq c.v v then true else hasCertPair u v cs

@[simp] theorem hasCertPair_nil (u v : Nat) : hasCertPair u v [] = false := by
  rfl

@[simp] theorem hasCertPair_cons (u v : Nat) (c : FieldOrbitCert) (cs : List FieldOrbitCert) :
    hasCertPair u v (c :: cs) =
      if Nat.beq c.u u && Nat.beq c.v v then true else hasCertPair u v cs := by
  rfl

/-- Inner tail-recursive loop checking all `v ∈ vs` for a fixed `u`. -/
def checkTrianglesForU (u : Nat) (allowed : List Nat) (certs : List FieldOrbitCert) :
    List Nat → Bool
  | [] => true
  | v :: vs =>
    let w := xor16Nat u v
    let ok :=
      if Nat.blt u v && Nat.blt v w && memNatList w allowed then
        hasCertPair u v certs
      else true
    if ok then checkTrianglesForU u allowed certs vs else false

@[simp] theorem checkTrianglesForU_nil (u : Nat) (allowed : List Nat)
    (certs : List FieldOrbitCert) :
    checkTrianglesForU u allowed certs [] = true := by
  rfl

@[simp] theorem checkTrianglesForU_cons (u : Nat) (allowed : List Nat)
    (certs : List FieldOrbitCert) (v : Nat) (vs : List Nat) :
    checkTrianglesForU u allowed certs (v :: vs) =
      (let w := xor16Nat u v
       let ok :=
         if Nat.blt u v && Nat.blt v w && memNatList w allowed then
           hasCertPair u v certs
         else true
       if ok then checkTrianglesForU u allowed certs vs else false) := by
  rfl

/-- Outer tail-recursive loop checking all `u ∈ us` against `allowed` and `certs`. -/
def checkTrianglesLoop (allowed : List Nat) (certs : List FieldOrbitCert) : List Nat → Bool
  | [] => true
  | u :: us =>
    if checkTrianglesForU u allowed certs allowed then
      checkTrianglesLoop allowed certs us
    else false

@[simp] theorem checkTrianglesLoop_nil (allowed : List Nat) (certs : List FieldOrbitCert) :
    checkTrianglesLoop allowed certs [] = true := by
  rfl

@[simp] theorem checkTrianglesLoop_cons (allowed : List Nat) (certs : List FieldOrbitCert)
    (u : Nat) (us : List Nat) :
    checkTrianglesLoop allowed certs (u :: us) =
      if checkTrianglesForU u allowed certs allowed then
        checkTrianglesLoop allowed certs us
      else false := by
  rfl

/-- Check that every canonical XOR-triangle `(u, v)` (`u < v < xor16Nat u v`) in `allowed` has a
matching entry `(u, v)` in `certs`. -/
def checkTrianglesCovered (allowed : List Nat) (certs : List FieldOrbitCert) : Bool :=
  checkTrianglesLoop allowed certs allowed

/-- Unfolding characterization of `checkTrianglesCovered`. -/
theorem checkTrianglesCovered_def (allowed : List Nat) (certs : List FieldOrbitCert) :
    checkTrianglesCovered allowed certs = checkTrianglesLoop allowed certs allowed := by
  rfl

/-- The `70` orbit-reduction certificates mapping every canonical surviving field-class coset
triangle `(u, v)` (`u < v < u ^^^ v` in `allowedField`) to one of the four orbit representatives
`fieldOrbitRep 0, ..., 3` (with orbit sizes `30, 5, 30, 5`). -/
def fieldOrbitCerts : List FieldOrbitCert := [
  ⟨300, 587, 0, 0x731f, 0x9c62, 0x8421, 0x8421, [15, 7, 14, 5, 16, 32]⟩,
  ⟨300, 1157, 0, 0x714e, 0xd2e4, 0x2e9d, 0xf38d, [11, 7, 5, 13, 16, 48]⟩,
  ⟨300, 1742, 1, 0x731f, 0x9c62, 0x6b5c, 0xef7d, [2, 4, 8, 9, 32, 48]⟩,
  ⟨300, 2106, 0, 0x731f, 0x9c62, 0x4298, 0x1843, [11, 15, 7, 14, 32, 48]⟩,
  ⟨300, 2673, 0, 0x714e, 0xd2e4, 0xe9f2, 0xe71a, [9, 15, 14, 10, 32, 48]⟩,
  ⟨300, 3263, 0, 0x714e, 0xd2e4, 0xc76f, 0x5df6, [2, 8, 11, 7, 48, 32]⟩,
  ⟨300, 3828, 0, 0x731f, 0x9c62, 0xc6b9, 0xf73e, [4, 8, 9, 11, 48, 16]⟩,
  ⟨344, 675, 2, 0x731f, 0x9c62, 0x8421, 0x8421, [15, 7, 14, 5, 16, 32]⟩,
  ⟨344, 1142, 2, 0x714e, 0xd2e4, 0x4d2a, 0x382f, [7, 5, 13, 6, 16, 48]⟩,
  ⟨344, 1749, 3, 0x731f, 0x9c62, 0x6b5c, 0xef7d, [2, 4, 8, 9, 32, 48]⟩,
  ⟨344, 2284, 2, 0x731f, 0x9c62, 0x4298, 0x1843, [11, 15, 7, 14, 32, 48]⟩,
  ⟨344, 2639, 2, 0x714e, 0xd2e4, 0xd2e4, 0x714e, [15, 14, 10, 3, 32, 48]⟩,
  ⟨344, 3226, 2, 0x714e, 0xd2e4, 0x9fce, 0xdf35, [8, 11, 7, 5, 48, 32]⟩,
  ⟨344, 3641, 2, 0x731f, 0x9c62, 0xc6b9, 0xf73e, [4, 8, 9, 11, 48, 16]⟩,
  ⟨587, 1157, 0, 0x731f, 0x9c62, 0x1843, 0x4298, [7, 14, 5, 10, 16, 32]⟩,
  ⟨587, 1449, 0, 0x714e, 0xd2e4, 0xd2e4, 0x714e, [15, 14, 10, 3, 32, 16]⟩,
  ⟨587, 2106, 0, 0x714e, 0xd2e4, 0x4d2a, 0x382f, [7, 5, 13, 6, 16, 48]⟩,
  ⟨587, 2326, 0, 0x714e, 0xd2e4, 0x9fce, 0xdf35, [8, 11, 7, 5, 48, 16]⟩,
  ⟨587, 3263, 1, 0x731f, 0x9c62, 0xdefa, 0xb5a6, [3, 6, 12, 1, 48, 16]⟩,
  ⟨587, 3475, 0, 0x731f, 0x9c62, 0x9c62, 0x731f, [8, 9, 11, 15, 48, 32]⟩,
  ⟨675, 1142, 2, 0x731f, 0x9c62, 0x1843, 0x4298, [7, 14, 5, 10, 16, 32]⟩,
  ⟨675, 1326, 2, 0x714e, 0xd2e4, 0xa4d8, 0x1497, [14, 10, 3, 12, 32, 16]⟩,
  ⟨675, 2284, 2, 0x714e, 0xd2e4, 0x8a45, 0x82c3, [5, 13, 6, 1, 16, 48]⟩,
  ⟨675, 2484, 2, 0x714e, 0xd2e4, 0x2e9d, 0xf38d, [11, 7, 5, 13, 48, 16]⟩,
  ⟨675, 3226, 3, 0x731f, 0x9c62, 0xdefa, 0xb5a6, [3, 6, 12, 1, 48, 16]⟩,
  ⟨675, 3522, 2, 0x731f, 0x9c62, 0x9c62, 0x731f, [8, 9, 11, 15, 48, 32]⟩,
  ⟨871, 1157, 0, 0x714e, 0xd2e4, 0x8a45, 0x82c3, [5, 13, 6, 1, 48, 16]⟩,
  ⟨871, 1449, 0, 0x731f, 0x9c62, 0xf73e, 0xc6b9, [10, 13, 3, 6, 16, 48]⟩,
  ⟨871, 2106, 0, 0x731f, 0x9c62, 0x731f, 0x9c62, [5, 10, 13, 3, 32, 16]⟩,
  ⟨871, 2326, 1, 0x731f, 0x9c62, 0xb5a6, 0xdefa, [1, 2, 4, 8, 48, 32]⟩,
  ⟨871, 3263, 0, 0x714e, 0xd2e4, 0x3b16, 0xcba2, [6, 1, 4, 9, 16, 48]⟩,
  ⟨871, 3475, 0, 0x714e, 0xd2e4, 0xb153, 0x9654, [3, 12, 2, 8, 32, 48]⟩,
  ⟨1019, 1142, 2, 0x714e, 0xd2e4, 0x158b, 0x2cb8, [13, 6, 1, 4, 48, 16]⟩,
  ⟨1019, 1326, 2, 0x731f, 0x9c62, 0xf73e, 0xc6b9, [10, 13, 3, 6, 16, 48]⟩,
  ⟨1019, 2284, 2, 0x731f, 0x9c62, 0x731f, 0x9c62, [5, 10, 13, 3, 32, 16]⟩,
  ⟨1019, 2484, 3, 0x731f, 0x9c62, 0xb5a6, 0xdefa, [1, 2, 4, 8, 48, 32]⟩,
  ⟨1019, 3226, 2, 0x714e, 0xd2e4, 0x763c, 0xbaec, [1, 4, 9, 15, 16, 48]⟩,
  ⟨1019, 3522, 2, 0x714e, 0xd2e4, 0x63b7, 0x65d9, [12, 2, 8, 11, 32, 48]⟩,
  ⟨1142, 2284, 2, 0x731f, 0x9c62, 0x3187, 0x29c4, [14, 5, 10, 13, 16, 32]⟩,
  ⟨1142, 2484, 2, 0x731f, 0x9c62, 0x29c4, 0x3187, [9, 11, 15, 7, 48, 32]⟩,
  ⟨1142, 2639, 2, 0x714e, 0xd2e4, 0x58a1, 0x4961, [10, 3, 12, 2, 32, 16]⟩,
  ⟨1142, 2839, 3, 0x731f, 0x9c62, 0xade5, 0x5adb, [6, 12, 1, 2, 48, 16]⟩,
  ⟨1157, 2106, 0, 0x731f, 0x9c62, 0x3187, 0x29c4, [14, 5, 10, 13, 16, 32]⟩,
  ⟨1157, 2326, 0, 0x731f, 0x9c62, 0x29c4, 0x3187, [9, 11, 15, 7, 48, 32]⟩,
  ⟨1157, 2673, 0, 0x714e, 0xd2e4, 0xa4d8, 0x1497, [14, 10, 3, 12, 32, 16]⟩,
  ⟨1157, 2909, 1, 0x731f, 0x9c62, 0xade5, 0x5adb, [6, 12, 1, 2, 48, 16]⟩,
  ⟨1326, 2284, 3, 0x731f, 0x9c62, 0x731f, 0x9c62, [5, 10, 13, 3, 32, 16]⟩,
  ⟨1326, 2484, 2, 0x714e, 0xd2e4, 0xe9f2, 0xe71a, [9, 15, 14, 10, 48, 32]⟩,
  ⟨1326, 2639, 2, 0x731f, 0x9c62, 0x5adb, 0xade5, [12, 1, 2, 4, 16, 32]⟩,
  ⟨1326, 2839, 2, 0x731f, 0x9c62, 0xade5, 0x5adb, [6, 12, 1, 2, 32, 16]⟩,
  ⟨1449, 2106, 1, 0x731f, 0x9c62, 0x731f, 0x9c62, [5, 10, 13, 3, 32, 16]⟩,
  ⟨1449, 2326, 0, 0x714e, 0xd2e4, 0xfc79, 0xae7b, [4, 9, 15, 14, 48, 32]⟩,
  ⟨1449, 2673, 0, 0x731f, 0x9c62, 0x5adb, 0xade5, [12, 1, 2, 4, 16, 32]⟩,
  ⟨1449, 2909, 0, 0x731f, 0x9c62, 0xade5, 0x5adb, [6, 12, 1, 2, 32, 16]⟩,
  ⟨1742, 2106, 0, 0x714e, 0xd2e4, 0x158b, 0x2cb8, [13, 6, 1, 4, 48, 16]⟩,
  ⟨1742, 2326, 0, 0x714e, 0xd2e4, 0x63b7, 0x65d9, [12, 2, 8, 11, 32, 48]⟩,
  ⟨1742, 2673, 0, 0x731f, 0x9c62, 0xef7d, 0x6b5c, [13, 3, 6, 12, 16, 48]⟩,
  ⟨1742, 2909, 0, 0x714e, 0xd2e4, 0x763c, 0xbaec, [1, 4, 9, 15, 16, 48]⟩,
  ⟨1749, 2284, 2, 0x714e, 0xd2e4, 0x3b16, 0xcba2, [6, 1, 4, 9, 48, 16]⟩,
  ⟨1749, 2484, 2, 0x714e, 0xd2e4, 0xc76f, 0x5df6, [2, 8, 11, 7, 32, 48]⟩,
  ⟨1749, 2639, 2, 0x731f, 0x9c62, 0xef7d, 0x6b5c, [13, 3, 6, 12, 16, 48]⟩,
  ⟨1749, 2839, 2, 0x714e, 0xd2e4, 0xfc79, 0xae7b, [4, 9, 15, 14, 16, 48]⟩,
  ⟨1933, 2284, 2, 0x714e, 0xd2e4, 0xb153, 0x9654, [3, 12, 2, 8, 16, 32]⟩,
  ⟨1933, 2484, 2, 0x731f, 0x9c62, 0x6b5c, 0xef7d, [2, 4, 8, 9, 16, 48]⟩,
  ⟨1933, 2639, 2, 0x731f, 0x9c62, 0xb5a6, 0xdefa, [1, 2, 4, 8, 32, 16]⟩,
  ⟨1933, 2839, 2, 0x731f, 0x9c62, 0xdefa, 0xb5a6, [3, 6, 12, 1, 48, 32]⟩,
  ⟨2018, 2106, 0, 0x714e, 0xd2e4, 0x58a1, 0x4961, [10, 3, 12, 2, 16, 32]⟩,
  ⟨2018, 2326, 0, 0x731f, 0x9c62, 0x6b5c, 0xef7d, [2, 4, 8, 9, 16, 48]⟩,
  ⟨2018, 2673, 0, 0x731f, 0x9c62, 0xb5a6, 0xdefa, [1, 2, 4, 8, 32, 16]⟩,
  ⟨2018, 2909, 0, 0x731f, 0x9c62, 0xdefa, 0xb5a6, [3, 6, 12, 1, 48, 32]⟩
]

/-- Kernel-checked verification that all `70` entries of `fieldOrbitCerts` are valid
left--right orbit reductions into `fieldOrbitRep 0, ..., 3`. -/
theorem checkFieldOrbitCerts_ok : checkFieldOrbitCerts fieldOrbitCerts = true := by
  rfl

/-- Kernel-checked verification that every canonical surviving XOR-triangle `(u, v)`
(`u < v < u ^^^ v` in `allowedField`) is covered by `fieldOrbitCerts`. -/
theorem checkTrianglesCovered_ok :
    checkTrianglesCovered allowedField fieldOrbitCerts = true := by
  rfl

end Papers.arxiv_2608_08478
