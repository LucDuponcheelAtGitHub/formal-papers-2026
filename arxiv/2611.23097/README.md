# New bounds on simplex-avoiding sets in two dimensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2611.23097v1` (*New bounds on simplex-avoiding sets in two dimensions*).

## Formalization Notes

All definitions, theorems, and proofs follow the source preprint directly without substantive mathematical divergences.

## Source & Attribution

- **Title**: *New bounds on simplex-avoiding sets in two dimensions*
- **Authors**: Domonkos Czifra, Ákos Dúcz, Péter Madarasi, Dániel Varga, Pál Zsámboki
- **Source**: <https://arxiv.org/abs/2611.23097> (`arXiv:2611.23097v1`, `math.CO`)
- **Copyright**: Copyright © 2026 Domonkos Czifra, Ákos Dúcz, Péter Madarasi, Dániel Varga, Pál Zsámboki (retained under the license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Adaptation & Modifications**: The Lean 4 modules in `Papers.arxiv_2611_23097` and this `README.md` are an AI-generated formalization adapted from the source preprint.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
- **Non-Endorsement**: This formalization does not imply endorsement by the authors of the source paper or by the licensor.

## Formalization Scope

All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry` or custom axioms.

**Formalized results** (Sections 1, 3, 4, 5, and 6 of the compiled manuscript):
- Compact-space GFCN probe framework (Section 3: Lemma 3.1, Eq. (1), Theorem 3.3, and measurable/compact approximation).
- Euclidean-space GFCN probe framework using upper Banach density $\overline{d}(A)$ and periodic reduction under uniformly bounded forbidden diameter (Section 4: Proposition 4.1, Lemma 4.2, Theorem 4.3).
- Sphere problem: normalized spherical measure $\sigma$, averaging bound $m_\perp(\mathbb{S}^2) \le 2/3$ (Eq. (2)), double-cap lower bound $2 - \sqrt{2} \le m_\perp(\mathbb{S}^2)$, projective reduction $m_\perp(\mathbb{S}^2) = m_{\mathcal{P}_\perp}(\mathbb{RP}^2)$ (Lemma 5.1), the 15-point projective probe $X_{15}$ (Table 1), and Theorem 1.1: $m_\perp(\mathbb{S}^2) \le 7/11$.
- Planar unit equilateral triangle problem: Erdős et al. parity-strip lower bound $1/2 \le m_\Delta(\mathbb{R}^2)$, the 8-point Moser-variant probe $X_8$ / $M'$ establishing Theorem 6.1 ($m_\Delta(\mathbb{R}^2) \le 5/8$), the 14-point Moser-lattice probe $X_{14}$ (Table 2), and Theorem 1.2: $m_\Delta(\mathbb{R}^2) \le 9/16$.
- Kernel-reducible rational dual LP verification (`PolyTree` and bucketed prefix-split `BucketState`) certifying both rational bounds $\Gamma_\perp(X_{15}) \le 7/11$ and $\Gamma_\Delta(X_{14}) \le 9/16$.

**Out of formalization scope**:
- Appendix A's computational heuristic search procedures (beam search, Monte Carlo tree search, and numerical LP evaluation used to discover $X_{14}$ and $X_{15}$).
- Section 7's open conjectures ($m_\Delta(\mathbb{R}^2) = 1/2$, the Williams–Constantin scalloped-belt conjecture on $\mathbb{S}^2$, and general GFCN tightness) and cited historical bounds from external literature (e.g., Castro-Silva et al., Conway–Kochen, Jelínek et al., Currier–Moore–Yip, Williams–Constantin, Li–Su, Dúcz).

## Module Overview

- `Papers/arxiv_2611_23097/CompactProbes.lean` — Compact-space GFCN framework (Section 3): `Papers.arxiv_2611_23097.MeasureTheory.orbitMap_map_haarProbMeasure`, `Papers.arxiv_2611_23097.MeasureTheory.compactIndepDensity`, `Papers.arxiv_2611_23097.MeasureTheory.probeLPVal`, `Papers.arxiv_2611_23097.MeasureTheory.compactIndepDensity_le_probeLPVal`, and `PolyTree` dual soundness.
- `Papers/arxiv_2611_23097/GramCongruence.lean` — Linear/affine Gram-matrix congruence (`Papers.arxiv_2611_23097.EuclideanGeometry.exists_euclidean_congruence_of_dist_sq_eq`), normalized Haar probability on $O(n)$, and exact quartic coordinates in $\frac{1}{12}\mathbb{Z}[\sqrt{3}, \sqrt{11}]$ (`Papers.arxiv_2611_23097.EuclideanGeometry.MoserPoint`).
- `Papers/arxiv_2611_23097/EuclideanProbes.lean` — Euclidean GFCN framework (Section 4): `Papers.arxiv_2611_23097.EuclideanGeometry.EuclideanMotion`, `Papers.arxiv_2611_23097.MeasureTheory.upperBanachDensity`, `Papers.arxiv_2611_23097.MeasureTheory.euclideanIndepDensity`, `Papers.arxiv_2611_23097.MeasureTheory.periodic_euclidean_probe_bound`, `Papers.arxiv_2611_23097.MeasureTheory.periodic_reduction_euclidean`, and `Papers.arxiv_2611_23097.MeasureTheory.euclideanIndepDensity_le_probeLPVal`.
- `Papers/arxiv_2611_23097/SphereReduction.lean` — Sphere bounds & projective reduction (Section 5): `Papers.arxiv_2611_23097.EuclideanGeometry.sphereIndepDensity_le_two_thirds`, `Papers.arxiv_2611_23097.EuclideanGeometry.two_sub_sqrt_two_le_sphereIndepDensity`, `Papers.arxiv_2611_23097.EuclideanGeometry.projective_reduction`, and `Papers.arxiv_2611_23097.EuclideanGeometry.sphereIndepDensity_le_probeLPVal`.
- `Papers/arxiv_2611_23097/DualBuckets.lean` — Bucketed prefix-split dual LP verifier (`Papers.arxiv_2611_23097.MeasureTheory.BucketState`, `Papers.arxiv_2611_23097.MeasureTheory.probeLPVal_le_of_dualBuckets3`, `Papers.arxiv_2611_23097.MeasureTheory.probeLPVal_le_of_dualBuckets4`).
- `Papers/arxiv_2611_23097/ProbeX15Cert.lean` — Coordinates, orthogonal triples, and 247-row kernel-verified dual LP certificate for $X_{15}$ (Table 1).
- `Papers/arxiv_2611_23097/ProbeX15.lean` — Geometric realization of $X_{15} \subseteq \mathbb{RP}^2$ and Theorem 1.1 (`Papers.arxiv_2611_23097.EuclideanGeometry.thm_sphere`).
- `Papers/arxiv_2611_23097/ProbeX8.lean` — Planar unit equilateral triangle family, parity-strip lower bound (`Papers.arxiv_2611_23097.EuclideanGeometry.one_half_le_planarTriangleIndepDensity`), and 8-point Moser-variant probe bound (Theorem 6.1, `Papers.arxiv_2611_23097.EuclideanGeometry.thm_moser_like`).
- `Papers/arxiv_2611_23097/ProbeX14Cert.lean` — Coordinates, unit triangles, and 697-row kernel-verified dual LP certificate for $X_{14}$ (Table 2).
- `Papers/arxiv_2611_23097/ProbeX14.lean` — Geometric realization of $X_{14} \subseteq \mathbb{R}^2$ and Theorem 1.2 (`Papers.arxiv_2611_23097.EuclideanGeometry.thm_plane`).
- `Papers/arxiv_2611_23097.lean` — Umbrella module re-exporting all submodules.
