# Formal Foundations and Proof-Carrying Certificates for $q$-ary Covering Codes in Lean 4 (`arXiv:2606.09600v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andreas Florath, *Formal Foundations and Proof-Carrying Certificates for $q$-ary Covering Codes in Lean 4* (`arXiv:2606.09600v1`), covering finite Hamming spaces, certificate predicates for $K_q(n,r)$, boundary cases, Hamming ball volumes and the sphere-covering lower bound, product and indexed concatenation constructions, neighbor and structural code transformations, the uniform two-block cyclic upper bound for $K_q(3,1)$, combinatorial lower bounds, kernel-verified explicit van Laarhoven covering codes ($n=6,7,8$), selected exact and interval certificates, and the proof-carrying trace replay database.

All formalized definitions and theorems live inside `namespace Papers.arxiv_2606_09600` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with kernel-checked proofs replacing `native_decide` throughout. Hardware runtime/RSS resource benchmarks (`Table 3`), the external untrusted table-generator executable, and the 52,822-entry generated CSV artifact lie outside the scope of mathematical Lean theorems; the formalization verifies the complete inductive trace language (`UpperTrace`, `LowerTrace`), kernel replay soundness (`UpperTrace.valid`, `LowerTrace.valid`), `BestBounds` consistency, all selected Table 5 certificates, the three van Laarhoven certificates and derived bounds, and trace replay witnesses exercising the Table 7 constructors.

## Formalization Notes

Source paper: Andreas Florath, *Formal Foundations and Proof-Carrying Certificates for $q$-ary Covering Codes in Lean 4*, [`arXiv:2606.09600v1`](https://arxiv.org/abs/2606.09600) (`cs.IT`, `math.IT`), compiled source `CoveringCodesFormalization-Initial.tex`.

None. All mathematical definitions, boundary theorems, ball-volume identities, sphere-covering bounds, product and concatenation constructions, parameter-transport and structural relations, explicit covering codes (`vanLaarhoven6Upper_valid`, `vanLaarhoven7Upper_valid`, `vanLaarhoven8Upper_valid`), combinatorial lower bounds, exact/interval certificates, and proof-carrying trace replay theorems in `arXiv:2606.09600v1` are mathematically sound under their stated hypotheses and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Formal Foundations and Proof-Carrying Certificates for q-ary Covering Codes in Lean 4*
- **Author(s)**: Andreas Florath
- **Copyright**: Copyright © 2026 Andreas Florath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09600 (`arXiv:2606.09600v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Canonical Foundations Reused

- Hamming metric (`hammingDist` and metric properties): `Mathlib.InformationTheory.Hamming`.
- Hamming balls, spheres, closed-form ball volume (`TauCeti.hammingBallVolume`), and covering radius (`TauCeti.coveringRadius`): `PaperLib.InformationTheory.Coding.SpherePacking`.
- Canonical covering number (`TauCeti.minCoveringCard`) and `TauCeti.minCoveringCard_two_three_one`: `PaperLib.InformationTheory.Coding.CoveringRate`.
- Binary `[7, 4, 3]_2` Hamming code (`TauCeti.binaryHammingCode`) and projective Hamming codes (`TauCeti.projectiveHammingCode`) over `ZMod 3` and `GaloisField 2 2`: `PaperLib.InformationTheory.Coding.BinaryHamming` and `PaperLib.InformationTheory.Coding.ProjectiveHamming`.

## Module Map

- Root re-export: [`Papers/arxiv_2606_09600.lean`](Papers/arxiv_2606_09600/)
- [`Basic.lean`](Papers/arxiv_2606_09600/Basic.lean) — Sections 2–4: `Word`, `QaryWord`, Hamming `dist`, `ball`, `ballFinset`, `shellFinset`, covering predicates `Covers` and `CoversFinset`, and bridges to `TauCeti.hammingBall` and `TauCeti.coveringRadius`.
- [`CoveringNumber.lean`](Papers/arxiv_2606_09600/CoveringNumber.lean) — Section 3 & Table 1 edge bounds: `KSpec`, `KUpper`, `KLower`, `QaryKSpec`, `QaryKUpper`, `QaryKLower`, monotonicity/uniqueness API, `zeroLower_valid`, `trivialUpper_valid`, `qaryKSpec_empty_space`, and exact equivalences with `TauCeti.minCoveringCard`.
- [`SmallCases.lean`](Papers/arxiv_2606_09600/SmallCases.lean) — Section 4 & Table 1: large-radius, zero-radius, length-`0`/`1`, near-diameter (`K_q(n, n - 1) = q`), and constant-symbol pigeonhole (`constCodeUpper_valid`) bounds.
- [`SphereBound.lean`](Papers/arxiv_2606_09600/SphereBound.lean) — Section 5: `qaryBallVolume`, inductive recurrence `qaryBallVolume_succ_succ`, ball cardinality `qaryBallVolume_eq_card`, `sphere_covering_bound`, ceiling division `natCeilDiv`, and `sphereLower_valid`.
- [`Product.lean`](Papers/arxiv_2606_09600/Product.lean) — Section 6: dependent sum-type words (`sumWord`), Hamming distance additivity (`dist_sumWord`), `productCode`, `productCode_covers`, and `qaryProduct_upper`.
- [`TwoBlockCyclic.lean`](Papers/arxiv_2606_09600/TwoBlockCyclic.lean) — Section 9.4: uniform two-block cyclic code proving `twoBlockCyclic331Upper_valid` ($K_q(3, 1) \le \lfloor q/2 \rfloor^2 + \lceil q/2 \rceil^2 = \lceil q^2 / 2 \rceil$).
- [`Relations.lean`](Papers/arxiv_2606_09600/Relations.lean) — Section 7 (Table 2 rows 1–7): radius monotonicity, puncturing, free and dummy lengthening, alphabet projection and expansion, direct and repeated products, and block grouping/ungrouping with lower-bound converses.
- [`Concatenation.lean`](Papers/arxiv_2606_09600/Concatenation.lean) — Section 7.1 (Table 2 row 8): dependent `blockConcatCode` and $q$-ary indexed concatenation `concatCode_covers` / `qaryConcat_upper`.
- [`StructuralRelations.lean`](Papers/arxiv_2606_09600/StructuralRelations.lean) — Section 7.2 (Table 2 rows 9–11): missing-symbol, fixed-coordinate, and pattern-avoidance shortening, deep-hole filling (`holeFill_covers`), and colored products (`coloredProductCode_covers`).
- [`LowerBounds.lean`](Papers/arxiv_2606_09600/LowerBounds.lean) — Section 9.5 & Table 5: `sparseSlice331Lower_valid` ($K_4(3, 1) \ge 8$, $K_9(3, 1) \ge 36$), ternary overlap counting (`smallLowerTernary331Lower_valid`, $K_3(3, 1) \ge 5$), binary parity-hole proof (`smallLowerBinary251Lower_valid`, $K_2(5, 1) = 7$), and binary normalized-hole proof (`smallLowerBinary262Lower_valid`, $K_2(6, 2) = 4$).
- [`ExactCertificates.lean`](Papers/arxiv_2606_09600/ExactCertificates.lean) — Section 9.5 & Table 5: linear-code transport from `TauCeti.binaryHammingCode` and `TauCeti.projectiveHammingCode`, all eleven selected exact and interval certificates (`cert_K_2_3_1` .. `cert_K_9_3_1`), and `TauCeti.minCoveringCard` bridges.
- [`VanLaarhovenData.lean`](Papers/arxiv_2606_09600/VanLaarhovenData.lean) — Section 8: base-`3` word packing (`encodeTernary`, `decodeTernary`), depth-indexed `TernaryTrie`, local cover/coset move checkers (`CoverMove`, `CosetMove`), and verified code/syndrome data.
- [`VanLaarhoven.lean`](Papers/arxiv_2606_09600/VanLaarhoven.lean) — Sections 8 & 9.3: `ExplicitQaryUpper`, 1-coset lifting (`coversFinset_liftCosetCode`), Blokhuis–Lam construction (`coversFinset_blokhuisLamCode`), and kernel-checked certificates `vanLaarhoven6Upper_valid` ($K_3(6, 1) \le 73$), `vanLaarhoven7Upper_valid` ($K_3(7, 1) \le 186$), and `vanLaarhoven8Upper_valid` ($K_3(8, 1) \le 486$).
- [`Database.lean`](Papers/arxiv_2606_09600/Database.lean) — Section 9, Table 4, Table 5, & Table 7: `UpperPrimitive`, `LowerPrimitive`, `UpperTrace`, `LowerTrace`, replay theorems (`UpperTrace.valid`, `LowerTrace.valid`), `BestBounds`, `bestBounds`, `bestBounds_consistent`, `bestBounds_exact`, verified Table 5 and van Laarhoven query checks, and Table 7 constructor demonstrations.

## Related formalizations

- **Companion Lean formalization (Andreas Florath)** ([https://github.com/florath/covering-codes-lean](https://github.com/florath/covering-codes-lean)) — Original Lean formalization referenced in arXiv:2606.09600; this Lean 4 package is an independent AI-generated formalization from the paper.
