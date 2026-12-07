# Multi-Input Ciphertext Multiplication for Homomorphic Encryption (`arXiv:2601.15401`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of the mathematical foundations,
algorithms, noise bounds, input-partitioning theory, and operation-count complexity results from
*Multi-Input Ciphertext Multiplication for Homomorphic Encryption* (`arXiv:2601.15401`). All
formalized results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Multi-Input Ciphertext Multiplication for Homomorphic Encryption*
- **Author(s)**: Sajjad Akherati, Xinmiao Zhang
- **Copyright**: Copyright © 2026 Sajjad Akherati, Xinmiao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15401 (`arXiv:2601.15401v1`); DOI: https://doi.org/10.1109/TCSI.2026.3674689
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers every mathematical definition, algebraic identity, algorithm correctness
theorem, evaluation-key noise bound, partition-tree depth theorem, and analytical operation-count /
latency comparison in Sections 2–6 of `main.tex` (including Algorithm 1 and Tables 2–4). Empirical
Verilog/VLSI synthesis area, power, frequency, and memory measurements in Section 6 (Tables 5–6)
are non-mathematical hardware measurements outside formal proof scope.

## Upstream Libraries Reused

The formalization builds directly on `Mathlib` and `CslibFrontier`:

- `Cslib.Negacyclic`, `Cslib.negacyclicMul`, `Cslib.abs_negacyclicMul_le`,
  `Cslib.abs_negacyclicMul_le_sum_abs_mul` (`CslibFrontier.Foundations.Algebra.Negacyclic`)
- `Cslib.Crypto.negacyclicEquiv` (`CslibFrontier.Crypto.Computational.SIS.Polynomial`)
- `Cslib.dft`, `Cslib.cyclicConv`, `Cslib.dft_cyclicConv`, `Cslib.dft_dft_neg`
  (`CslibFrontier.Foundations.Algebra.DFT`)
- `IsPrincipalRoot`, `IsPrincipalRoot.of_pow_two_pow_eq_neg_one`
  (`CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal`)

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2601_15401.RnsNtt` | RNS modulus chains, CRT ring isomorphisms to `AdjoinRoot (X^N + 1)`, negacyclic NTT, fast basis conversion (`BConv` / `scBConv`), `ModDown`, and single rescaling (`1-RS`) |
| `Papers.arxiv_2601_15401.MultiInputRelin` | CKKS ciphertexts, 2-/3-/`n`-input polynomial multiplication, generalized RNS evaluation keys `ek_t`, additive evaluation-key noise bounds for combined & extended relinearization, and Section 4 3-input equivalence |
| `Papers.arxiv_2601_15401.MultiRescaling` | Closed-form multi-rescaling coefficients `g_η^{u,t}`, Algorithm 1 (`multi-RS`) exact equivalence with `μ` consecutive single rescalings and exact integer division, and Table 3 `(I)NTT`/constant-multiplication tradeoff |
| `Papers.arxiv_2601_15401.InputPartition` | Recursive partition trees, `⌈log₂ n⌉` multiplicative-depth lower bound, depth-budget criterion, power-of-two uniqueness, multi-RS feasibility iff `n ≠ 2^a`, 6-/17-input and Table 2 (`n = 3..12`) analysis, and Table 4 3-input savings |
| `Papers.arxiv_2601_15401.Witnesses` | Concrete non-degenerate intended-domain witnesses (`N = 4`, 3-prime `Q = 50881`, 3-prime `P = 975529`, ternary secret `s = 1 - X + X^2`) jointly inhabiting all headline theorems |
| `Papers.arxiv_2601_15401` | Top-level package re-exporting all five submodules |

## Main Results

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2601_15401.*`) |
| :--- | :--- |
| Section 2 RNS / CRT ring isomorphism (`main.tex:159`) | `rnsScalarEquiv`, `rnsRingEquiv`, `rnsPQEquiv`, `rnsAdjoinRootEquiv` |
| Section 2 negacyclic NTT / INTT (`main.tex:160`) | `NegacyclicNttRoot`, `NegacyclicNttRoot.ofPowTwo`, `NegacyclicNttRoot.exists_of_prime_dvd`, `negacyclicNTT`, `RnsNttSystem` |
| `eq: basis conversion` (`main.tex:204-206`) | `bconvInt`, `bconvScalar`, `bconvPoly`, `bconvInt_modEq`, `bconvInt_lt`, `bconvInt_eq_canonical_add_mul` |
| `eq: moddown operation` (`main.tex:212`) | `modDownScalar`, `modDownPoly`, `modDownScalar_exact`, `modDownPoly_eq_sub_scBconvPoly` |
| `eq: 1-rs` & `eq: 1 rs NTT` (`main.tex:220-234`) | `singleRescale`, `singleRescaleNtt`, `singleRescaleNtt_eq_ntt_singleRescale`, `singleRescale_rnsInt` |
| Section 2 CKKS encrypt/decrypt (`main.tex:169-174`) | `Ciphertext`, `PublicKey`, `encrypt`, `decrypt_encrypt`, `decrypt_encrypt_noise_bound` |
| `eq: 2-pm karatsuba` (`main.tex:185-190`) | `pm2`, `pm2_decrypt`, `pm2_karatsuba` |
| `eq: 3-ct polynomials` (`main.tex:238-260`) | `pm3`, `pm3_decrypt`, `pm3_from_pm2_karatsuba` |
| `eq: d_u formula for n-ct mult` (`main.tex:311-314`) | `pmN`, `prod_decrypt_eq_sum_pmN`, `pmN_two_eq_pm2`, `pmN_three_eq_pm3` |
| `eq: evks of ct mult for s^2`, `s^3`, `s^t` (`main.tex:191-321`) | `EvalKeyRns`, `EvalKeyRns.ofSecret`, `EvalKeyRns.crt_decrypt_ofSecret` |
| `eq: relin formula`, `eq: product3`, `eq: extended relin` & noise analysis (`main.tex:199, 253-262, 323-325, 486`) | `relinTerm`, `relinCombined`, `relinExtended`, `relinCombined_decrypt_eq`, `relinCombined_noise_bound`, `relinExtended_decrypt_eq`, `relinExtended_noise_bound` |
| `eq: moddown improved 1`, `eq: moddown improved 2`, `eq: scBconv` & Section 4 3-input pipeline (`main.tex:268-301`) | `scBconvScalar`, `scBconvPoly`, `inv_modulus_mul_bconvScalar_eq_scBconvScalar`, `intt_add_inv_smul_intt`, `improvedRelinCoeff_eq_priorRelinCoeff`, `ntt_improvedRelinCoeff_eq_priorRelinNtt`, `improvedThreeInput_eq_priorThreeInput` |
| `alg: multi-RS`, `eq: g(u,t,eta)`, `eq: multi rs` (`main.tex:341-405`) | `iterRescale`, `iterRescaleNtt`, `multiRescaleCoeff`, `iterRescale_eq_multiRescale_formula`, `multiRsAlg`, `multiRsAlg_eq_iterRescaleNtt`, `multiRsAlg_rnsInt` |
| `tab: multi-rs complexity` (`main.tex:572-628`) | `baselineMultiRsConstMult_eq`, `proposedMultiRsConstMult_eq`, `multiRs_complexity_tradeoff` |
| Section 5.3 multiplicative depth & partitioning (`main.tex:418-485, 943`) | `PartitionTree`, `PartitionTree.clog_le_multDepth`, `depthOptimal_root_iff`, `PartitionTree.depthOptimal_pow_two_eq_balancedBinary`, `exists_depthOptimal_binary`, `exists_depthOptimal_usesMultiRS_iff` |
| `fig: 6-CT mult`, `fig: tree structure for 17-PM`, `tab: partitioning example` (`main.tex:433-479`) | `example6_comparison`, `example17_rsUnits_comparison`, `table2_rsUnits_summary`, `table2_levelAligned_intt_exact`, `table2_intt_column_discrepancy_at_24` |
| `tab: improved 3-ct mult` & Section 6.2 (`main.tex:630-687, 708`) | `ThreeInputCost`, `priorThreeInputCost`, `improvedThreeInputCost`, `improvedThreeInput_savings` |

## Formalization Notes

1. **Table 2 parenthetical `(I)NTT` count column (`tab: partitioning example`, `main.tex:467, 474-476`, `arXiv:2601.15401`)**:
   All twenty pre-root rescaling-unit counts in Table 2 (`[3, 6, 11, 14, 18, 22, 31, 34, 38, 42]`
   for binary partitions and `[0, 6, 6, 8, 15, 22, 12, 19, 26, 30]` for proposed partitions, each
   plus `2` at the root) and the 17-input counts (`79 + 2 = 81` vs. `41 + 2 = 43`) match the
   formal model verbatim (`Papers.arxiv_2601_15401.table2_rsUnits_summary`,
   `Papers.arxiv_2601_15401.example17_rsUnits_comparison`). Under the exact level-aligned
   `(I)NTT` cost model (`PartitionTree.preRootLevelINtt` and `PartitionTree.rootLevelINtt`),
   sixteen of the twenty parenthetical `(I)NTT` expressions match Table 2 verbatim, while four
   entries in `main.tex` have minor arithmetic slips (formally recorded for all `L ≥ 4` in
   `Papers.arxiv_2601_15401.table2_levelAligned_intt_exact`, with a compiling witness at
   `L = 24` in `Papers.arxiv_2601_15401.table2_intt_column_discrepancy_at_24`):
   - `n = 3`, binary `(2, 1)` (`main.tex:467`): Table 2 prints `3L + 2L`; since the root receives
     level-`L - 1` inputs from the 2-input subtree, the exact level-aligned count is
     `3L + 2(L - 1)`.
   - `n = 10`, binary `(8, 2) | (4, 4) | (2, 2), (2, 2)` (`main.tex:474`): Table 2 prints
     `34L - 32 + 2(L - 3)`; summing the 8-subtree (`31L - 28`) and the 2-subtree aligned to
     `L - 3` (`3(L - 2) = 3L - 6`) gives `34L - 34 + 2(L - 3)`.
   - `n = 11`, proposed `(4, 4, 3) | (2, 2), (2, 2)` (`main.tex:475`): Table 2 prints
     `26L - 14 + 2(L - 2)`; summing the two 4-subtrees aligned to `L - 2` (`2(11L - 5)`) and the
     3-group aligned from `L` to `L - 2` (`4L`) gives `26L - 10 + 2(L - 2)`.
   - `n = 12`, proposed `(6, 6) | (3, 3), (3, 3)` (`main.tex:476`): Table 2 prints
     `30L - 24 + 2(L - 2)`; since each 6-subtree has multiplicative depth `3` and outputs at level
     `L - 3`, the two 6-subtrees contribute `2(8L + 7(L - 2)) = 30L - 28` and the root contributes
     `2(L - 3)`.
2. **Sign convention in Section 4 prose (`main.tex:278`, `arXiv:2601.15401`)**:
   In describing the reformulated `ModDown` step, the prose at `main.tex:278` states that
   `INTT_{q_j}(D_l^{(j)}) + P⁻¹ INTT_{q_j}(C̃_l^{(K+j)})` (`eq: moddown improved 1`) is
   "added to `P⁻¹ c̄_l^{(j)}`" to obtain `c_l^{*(j)}`, whereas `eq: moddown operation`
   (`main.tex:212`) carries a minus sign on the basis-conversion term:
   `P⁻¹(c̃_l^{(K+j)} - c̄_l^{(j)}) = P⁻¹(c̃_l^{(K+j)} - BConv(c̃_l^P))`. Our formalization follows
   the subtraction in `eq: moddown operation` and proves exact equivalence with the prior
   pipeline in `Papers.arxiv_2601_15401.improvedRelinCoeff_eq_priorRelinCoeff` and
   `Papers.arxiv_2601_15401.improvedThreeInput_eq_priorThreeInput`.
