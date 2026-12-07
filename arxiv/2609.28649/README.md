# Straight-line programs for the solutions of Pell's equation (`arXiv:2609.28649`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. Every mathematical definition, lemma, proposition, theorem, straight-line program operation count, and intermediate bit-length bound in Bogdan Dumitru and Mihai Prunescu, *"Straight-line programs for the solutions of Pell's equation"* (`arXiv:2609.28649`, `mainnew_3.tex`, lines 1–1883) holds as stated without discrepancy.

## Source & Attribution

- **Title**: *Straight-line programs for the solutions of Pell's equation*
- **Author(s)**: Bogdan Dumitru, Mihai Prunescu
- **Copyright**: Copyright © 2026 Bogdan Dumitru, Mihai Prunescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28649 (`arXiv:2609.28649v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, concrete six-operation straight-line program constructions, operation counts, positive-divisor safety (`SafeDiv`), subtraction exactness (`ExactSub`), and intermediate binary digit-length (`bitLen`) bounds in Sections 1–6 and 8–9 (Tables 1 and 2) of `mainnew_3.tex` (`arXiv:2609.28649`).

Everything in this formalization—including Hua's bound $X_1 < (4\mathrm{e}^2 d)^{\sqrt{d}}$ proved in `PaperLib.NumberTheory.QuadraticOrder.HuaBound`—is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Section 7 of the preprint describes empirical Python verification scripts in an external GitHub repository rather than formal mathematical theorems and is outside theorem formalization scope, while concrete checks such as the fundamental solutions for $d \in \{2, 3, 7\}$ and the sharp base threshold $b_0 = 143$ vs. $b = 142$ at $d = 7$ are verified formally in Lean.

## Shared Upstream Carriers & Prerequisites

- `Mathlib.NumberTheory.Pell`: canonical `Pell.Solution₁ (d : ℤ)` and `Pell.IsFundamental` predicates for Pell's equation $x^2 - d y^2 = 1$.
- `PaperLib.Data.Nat.Popcount`: `Nat.popcount` binary Hamming weight and bit-index decomposition API.
- `PaperLib.NumberTheory.QuadraticOrder.RealClassNumber`: `TauCeti.QuadraticOrder.fundamentalPellUnit` and the analytic narrow class number formula for real quadratic orders.
- `PaperLib.NumberTheory.QuadraticOrder.HuaBound`: Hua's (1942) double-character-sum estimate, upper bound on $|L(1, \chi_\Delta)|$, and `Pell.IsFundamental.x_lt_hua` proved under standard Lean axioms.

## Module-to-Section Mapping

All declarations live in `namespace Papers.arxiv_2609_28649` (and `namespace Papers.arxiv_2609_28649.SLP`).

| Module | Paper Section(s) / Label(s) | Main Contents |
|:--- |:--- |:--- |
| `ArithSLP.lean` | §1 (`sec:intro`), §6.3 (`sec:expanded-size`) | Six-operation `ArithSLP`, `SafeDiv`, `ExactSub`, `maxStepVal`, `call` composition, `bitLen`, and `4 m² + 1` bit length of `(2 ^ (2m) + 1) ^ (2m)`. |
| `Reconstruction.lean` | §2 (`lem:identity`, `lem:sum-bound`, `thm:coordinate`), §6.2 (`lem:root-parameter`) | Geometric-sum reconstruction of `(X₁, Y₁)`, `X_{n+1} ≥ 3 X_n`, `B < A < (3/2) K`, mutual recovery via `R_j = 4^j / C(2j, j)`, and `√d < ⌊R_d⌋ ≤ 2 √d`. |
| `Counting.lean` | §3 (`lem:digits`, `lem:signed-count`, `lem:valuation`, `lem:quotient`), §8 (`sec:questions`) | Signed digit encoding `δ_w(z)`, weighted signed counting, `2`-adic valuation error bounds (including `w = K^6`), repeated-digit quotient extraction, and base-`κ` digit conversion. |
| `ArithmeticIdentities.lean` | §4 (`lem:moments`, `eq:kummer`, `eq:binomial`, `lem:gcd`, `sec:packing-formulas`) | Moment floor identities (`G₀`, `G₂`, `G₄`), Kummer's central-binomial identity, arithmetic `gcd` formula, `2`-adic valuation extraction, and signed/squared packing moment identities. |
| `Subroutines.lean` | §2, §4.1–§4.2 (`\Recover`, `\Coord`, `\Gpair`, `\Gtriple`, `\mathsf H`) | Concrete SLPs: `recoverProg` (12), `coordProg` (15), `gPairProg` (11/10), `gTripleProg` (23/22), `hwDefaultProg` (28), and `hwParamProg` (29). |
| `PackingSubroutines.lean` | §4.3, §5–§6 (`sec:packing-formulas`, `HW-C/O/T`, `H-P1/P2`) | `signedPackProg` (8), `squaredPackProg` (14), base/extraction subroutines, `huaRootProg` (8), and `huaBoxProg` (2). |
| `PackedIntegers.lean` | §3, §5, §6.3 (`sec:programs`, `sec:expanded-size`) | Named packed integers `packedSC`, `packedSO`, `packedQC`, `packedQO`, `packedQTY`, bit-length upper bounds, corner lower bounds, and smaller-`e` admissibility. |
| `PrePrograms.lean` | §5 (`SC1–SC4`, `SO1–SO4`, `QC1–QC3`, `QO1–QO3`, `QT1–QT3`) | Pre-HW cell-packing SLPs (`scPreProg`, `soPreProg`, `qcPreProg`, `qoPreProg`, `qtPreProg`) and outside-HW `bitLen` bounds. |
| `PostPrograms.lean` | §5, §6.3 (`sec:programs`, `sec:expanded-size`) | Compositional `ArithSLP.call` helpers, post-HW extraction/reconstruction tails, and `HW-C`/`HW-O`/`HW-T` parameter prefixes. |
| `FundamentalPrograms.lean` | §5, Table 1 (`thm:sc`, `thm:so`, `thm:qc`, `thm:qo`, `thm:qt`, `tab:cores`) | Five `(d, K, w)` programs `scProg` (92/64), `soProg` (98/70), `qcProg` (123/95), `qoProg` (129/101), `qtProg` (159/103), plus small-box `w = K^6` SC variant. |
| `SmallEPrograms.lean` | §6.3 (`prop:expanded-size`, `HW-C`, `HW-O`, `HW-T`) | Smaller-`e` `(d, K, w)` programs (`96, 101, 127, 132, 164` ops) with `4 M² + 1 ≤ 2^(2 λ + 2)` intermediate bit-length bounds and given-`C`/`h` variants. |
| `ElementaryBound.lean` | §6.1–§6.2 (`prop:elementary`, `eq:hua`) | Self-contained continued-fraction proof of `ε < e^{4d} < 64^d`, elementary parameter validity, and Hua parameter validity via `Pell.IsFundamental.x_lt_hua`. |
| `ParameterPrefixes.lean` | §6.1–§6.2 (`E-SC/SO/Q`, `H-P1/P2/SC/SO/Q`) | Parameter prefixes (`3, 3, 2, 10, 12, 12, 14` ops), precomputed-`C`/`h` default-HW cores, and binary/real tower-transfer lemmas. |
| `ParameterPrograms.lean` | §6, Table 2 (`tab:parameters`, Default HW) | All 10 Table 2 default-HW `ArithSLP 1` programs (`94, 100, 125, 131, 161` and `103, 109, 137, 143, 173` ops) with `ℕ` and `ℝ` triply-exponential bounds. |
| `SmallEParameterPrograms.lean` | §6, Table 2, §6.3 (`tab:parameters`, `prop:expanded-size`) | All 10 Table 2 smaller-`e` `ArithSLP 1` programs (`98, 103, 129, 134, 166` and `107, 112, 141, 146, 178` ops) with `ℕ` and `ℝ` doubly-exponential bounds. |
| `GeneralSolution.lean` | §9 (`sec:general`, `lem:tail`, `thm:general-base`, `eq:base`) | Generating-function tail lemma, sharp least admissible base `b₀ = 2 X₁ (X₁ + 1) - 1`, `d = 7` threshold check (`143` vs. `142`), and `21`-op `generalSolProg`. |
| `FullSolutionPrograms.lean` | §9.2 (`sec:general-slp`) | Complete `ArithSLP 2` programs `(d, n) ↦ (X_n, Y_n)` (`115, 119, 124, 128` ops) with combined `O(n² log X₁)` and Hua `O(n² √d log d)` intermediate bounds. |
