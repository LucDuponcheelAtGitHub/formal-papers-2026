# Partitions with $k$-Colored Odd Parts: Congruences Modulo 3

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A uniform proof approach for congruences modulo 3 for partitions with $k$-colored odd parts*
- **Author(s)**: Marie Jameson, James A. Sellers
- **Copyright**: Copyright © 2026 Marie Jameson, James A. Sellers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19440 (`arXiv:2609.19440v1`, submitted `2026-09-16`, `Jameson_Sellers_ak_RamJ_16Sept2026.tex`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled definitions, lemmas, main theorems, internal congruences, and infinite congruence families of Marie Jameson and James A. Sellers (`arXiv:2609.19440`, `Jameson_Sellers_ak_RamJ_16Sept2026.tex`) in Lean 4 (`v4.36.0`) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Combinatorial foundation and generating series**: Models $a_k(n)$ via `OddColoredPartition k n` (multisets of positive parts in which even parts carry a unique uncolored tag and odd parts carry one of $k$ colors in `Fin k`), proves the fiberwise equivalence with `Nat.Partition n` decorated by unordered color multisets `Sym (Fin k)` on odd parts, establishes $a_1(n) = p(n)$ and $a_2(n) = \overline{p}(n)$, and proves both $\phi_k(q) = f_2^{k-1}/f_1^k$ and the infinite product identity $\phi_k(q) = \prod_{n=1}^{\infty} (1-q^{2n})^{k-1}(1-q^n)^{-k}$ in `PowerSeries.WithPiTopology`.
- **Hauptmodul relations and dissections modulo 3**: Derives Ramanujan's $3$-dissection of $\varphi(-q)$ over any commutative ring from Jacobi's triple product, Frobenius reduction $f(q^3) = f(q)^3$ in `(ZMod 3)⟦X⟧`, $g_{3\alpha+2}(q) \equiv (1+H(q))H(q)^{\alpha} \pmod{3}$, and the $3$-dissections of $(1+H(q))^{-1}$ and $(1+H(q))^{-2}$ modulo $3$.
- **Unified $3$-, $9$-, and $27$-dissections**: Formalizes the unified $3$-dissection congruence for $\phi_{3\alpha+2}(q)$ using Laurent-safe power-series products `bigFSeries ^ r * bigFInvSeries ^ α` (plus subtractive and `zpow` unit forms), the three main $27$-dissection congruences modulo $3$, the divisibility theorem $a_{3\alpha+2}(27n + 18 + b) \equiv 0 \pmod{3}$, and internal congruence sets (A), (B), and (C).
- **Shifted congruences and doubly infinite families**: Proves the characteristic-free shifted pairing $\phi_{3\alpha+2-24a}(q) = F(q)^{-3a}\phi_{3\alpha+2}(q)$, the shifted internal congruences linking $a_{3\alpha+2}$ and $a_{3\alpha+2-24a}$ modulo $3$, exact $8$-divisibility $8 \mid 3^{2m+2}(16+b)-b$, the doubly infinite family of congruences modulo $3$, and the specialization to $a_5(n)$.

## Section-to-Module Mapping

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`section:intro`, `ak_genfn`) | `Papers/arxiv_2609_19440/Basic.lean` | `OddColoredPartition`, `oddColoredPartitionEquiv`, `oddColoredPartitionCount`, `oddColoredPartitionSeries`, `oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow`, `oddColoredPartitionSeries_eq_tprod`, `oddColoredPartitionCount_one`, `oddColoredPartitionCount_two` |
| Section 2 (`sec:preliminaries`, `lem:Gkhauptrelation`, `lem:3diss`) | `Papers/arxiv_2609_19440/Preliminaries.lean` | `bigFSeries`, `bigFInvSeries`, `hSeries`, `gSeries`, `expand_three_eq_pow_three`, `fSeries_one_sq_mul_fInvSeries_two_eq`, `gSeries_mod_three`, `oddColoredPartitionSeries_mod_three`, `ringInverse_one_add_hSeries_three_dissection`, `ringInverse_one_add_hSeries_sq_three_dissection` |
| Sections 1 & 3 (`sec:proofofmainthm`, `eqn:KU3abc`, `thm:mainthm`, `thm:sellersdivprop`, `bullet1`–`bullet3`) | `Papers/arxiv_2609_19440/MainTheorem.lean` | `dissect_three_oddColoredPartitionSeries`, `dissect_three_oddColoredPartitionSeries_zpow`, `dissect_nine_oddColoredPartitionSeries`, `main_congruences_mod_three`, `sellers_divisibility_mod_three`, `internal_congruence_setA`, `internal_congruence_setB`, `internal_congruence_setC` |
| Sections 1 & 4 (`sec:proofofcors`, `cor:badintcong`, `cor:infinffam`, `eqn:a5`) | `Papers/arxiv_2609_19440/Corollaries.lean` | `oddColoredPartitionSeries_sub_eq_bigFInvSeries_pow_mul`, `shifted_internal_congruences_mod_three`, `eight_dvd_three_pow_mul_sixteen_add_sub`, `infinite_family_congruences_mod_three`, `a5_infinite_divisibility_mod_three`, `shifted_internal_congruence_witness_alpha_ten` |
| Root umbrella export | `Papers/arxiv_2609_19440.lean` | Re-exports `Basic`, `Preliminaries`, `MainTheorem`, `Corollaries` |
