# Quadratic Reciprocity via Vandermonde Matrix

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hongshen Chua, *Quadratic Reciprocity via Vandermonde Matrix* (`arXiv:2610.35990v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quadratic Reciprocity via Vandermonde Matrix*
- **Author(s)**: Hongshen Chua
- **Copyright**: Copyright © 2026 Hongshen Chua (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35990 (`arXiv:2610.35990v1`); DOI: https://doi.org/10.1080/00029890.2025.2600902; *The American Mathematical Monthly*, 133(4), 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, intermediate lemmas, displayed congruences, remarks, and the main theorem of `arXiv:2610.35990v1` (Sections 1–4; Section 5 is historical discussion of related proofs by Delsarte, Keune, and Motose):

- **Vandermonde Matrix at Roots of Unity**: Defines $V = V(\zeta^1, \ldots, \zeta^p)$ for $\zeta = e^{2\pi i / p}$ (and any primitive $p$-th root of unity $\zeta \in \mathbb{C}$), computes $V^T V$ via geometric sums, evaluates the anti-diagonal reflection permutation sign, proves $\det(V)^2 = (-1)^{(p - 1)/2} p^p$, and records the pairwise root-difference identity matching the discriminant of $X^p - 1$.
- **Zolotarev's Lemma & Power-Map Action**: Expresses $\det(V)$ as the Vandermonde product $\prod_{i < j} (\zeta^{j + 1} - \zeta^{i + 1})$, proves $\det(\sigma(V)) = \mathrm{sgn}(\tau_q) \det(V) = (-1)^\mu \det(V)$ under $\sigma : \zeta \mapsto \zeta^q$, and proves Zolotarev's lemma $\left(\frac{a}{p}\right) = \mathrm{sgn}(\tau_a)$ using a primitive root cycle in $(\mathbb{Z}/p\mathbb{Z})^\times$.
- **Cyclotomic Congruence & Quadratic Reciprocity**: Lifts $\det(V)$ and $\det(\sigma(V))$ into $\mathbb{Z}[\zeta] = \mathrm{Algebra.adjoin}\ \mathbb{Z}\ \{\zeta\}$, proves the Frobenius congruence $\det(\sigma(V)) \equiv \det(V)^q \pmod{q\mathbb{Z}[\zeta]}$, derives the two congruences for $\det(V)^{q - 1} \pmod{q\mathbb{Z}[\zeta]}$, proves $\mathbb{Z} \cap q\mathbb{Z}[\zeta] = q\mathbb{Z}$ via the minimal polynomial $\Phi_p(X)$, and concludes $\left(\frac{q}{p}\right) = (-1)^{(p - 1)(q - 1)/4}\left(\frac{p}{q}\right)$.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1, Theorem 1 | [QuadraticReciprocity.lean](Papers/arxiv_2610_35990/QuadraticReciprocity.lean) | `law_of_quadratic_reciprocity` |
| §2, Lemma 2, Remark | [Vandermonde.lean](Papers/arxiv_2610_35990/Vandermonde.lean) | `zeta`, `isPrimitiveRoot_zeta`, `vandermondeRoots`, `transpose_mul_vandermondeRoots_apply`, `antiDiagReflect`, `sign_antiDiagReflect`, `det_vandermondeRoots_sq`, `det_vandermondeRoots_zeta_sq`, `det_vandermondeRoots_sq_eq_prod_ne` |
| §3, Eq. (1), Lemma 4 | [Zolotarev.lean](Papers/arxiv_2610_35990/Zolotarev.lean) | `det_vandermondeRoots_eq_prod`, `mulUnitsPerm`, `mulZModPerm`, `mulFinPerm`, `inversionCount`, `sign_eq_neg_one_pow_inversions`, `det_vandermondeRoots_pow`, `det_vandermondeRoots_pow_eq_neg_one_pow_inversions`, `zolotarev_lemma`, `zolotarev_lemma_int` |
| §4, Eqs. (2)–(3), $\mathbb{Z} \cap q\mathbb{Z}[\zeta] = q\mathbb{Z}$ | [QuadraticReciprocity.lean](Papers/arxiv_2610_35990/QuadraticReciprocity.lean) | `detVInAdjoin`, `detVPowInAdjoin`, `int_cast_mem_ideal_span_iff_dvd`, `detVPowInAdjoin_sub_detV_pow_mem_span`, `legendreSym_congr_detV_pow`, `detV_pow_congr_legendreSym`, `law_of_quadratic_reciprocity` |
| Entry-point umbrella | [../arxiv-2610.35990.lean](Papers/arxiv_2610_35990/) | Re-exports `Vandermonde`, `Zolotarev`, and `QuadraticReciprocity` |
