# arXiv:2611.11577v1 — No regular icosahedron has a rational point on every face

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mikhail Levit's paper *"No regular icosahedron has a rational point on every face: a proof checked in Lean"* (`arXiv:2611.11577v1`).

## Source & Attribution

- **Title**: *No regular icosahedron has a rational point on every face: a proof checked in Lean*
- **Author(s)**: Mikhail Levit
- **Copyright**: Copyright © 2026 Mikhail Levit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.11577 (`arXiv:2611.11577v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Certificate Verification

All 48 separation certificates (12 real-case trees and 36 complex-case trees) are verified directly in the Lean kernel via `decide +kernel` over purely natural-number arithmetic in $\mathbb{Z}[\varphi]$.

## Module Structure

- `Papers/arxiv_2611_11577.lean` — Top-level umbrella module exporting the formalization.
- `Papers/arxiv_2611_11577/Defs.lean` — Canonical regular icosahedron `I₀`, its 12 vertices (`vertex`), 20 closed triangular faces (`face`), `IsRat`, and `HasRatPoint`.
- `Papers/arxiv_2611_11577/Geometry.lean` — Face normals `normal`, Galois conjugates `normalConj`, opposite-face involution `oppFace` (`F_{10+i} = -F_i`), plane equations `n_i · x = φ²`, edge-length `2` adjacency check (`face_is_pairwise_adjacent`), `faceForm`, `faceInterval`, and `Separates`.
- `Papers/arxiv_2611_11577/Embedding.lean` — Complex field automorphism `τ` negating `√5` (`exists_complex_ringAut_sqrt_five`).
- `Papers/arxiv_2611_11577/Frames.lean` — Quaternion charts `Q(u, v)`, signed permutations `P_0, …, P_5`, chart frames `Fr_c(u, v)`, six-chart covering lemma, and real/non-real `SO(3, ℂ)` decompositions.
- `Papers/arxiv_2611_11577/Reduction.lean` — Centering lemma and algebraic reduction from `HasRatPoint` to non-separating `T ∈ SO(3, ℂ)`.
- `Papers/arxiv_2611_11577/KCheck.lean` — Kernel checker: `ZPhi`, quadratic polynomial types `Poly1`/`Poly2`, `FTerm`, phase table `phaseXYZ`, and certificate tree evaluators `checkTreeR` and `checkTreeC`.
- `Papers/arxiv_2611_11577/KSound.lean` — Exact real-valued soundness proofs for `ZPhi`, remainder bounds, `FTerm.Bounds`, `checkFTermPair`, and `checkPairR`.
- `Papers/arxiv_2611_11577/CertR0.lean` .. `CertR5.lean` — Kernel-verified real-case certificate trees (2 charts per file, 12 total).
- `Papers/arxiv_2611_11577/CertC00.lean` .. `CertC35.lean` — Kernel-verified complex-case certificate trees (1 chart pair per file, 36 total).
- `Papers/arxiv_2611_11577/CertAll.lean` — Aggregated indices `certTreeR`/`certTreeC` and validity theorems `certTreeR_valid`/`certTreeC_valid`.
- `Papers/arxiv_2611_11577/KGeom.lean` — Geometric bridge between `qPolyVecFast`/`mrPolyVec` and `chartFrame`/`mrMat`/`mcMat`, soundness of `checkTreeR` and `checkTreeC`, and Theorem `thm:cert`.
- `Papers/arxiv_2611_11577/Separation.lean` — Separation theorem (`thm:sep`) for `T ∈ SO(3, ℂ)`.
- `Papers/arxiv_2611_11577/Main.lean` — Main theorem (`thm:main`).
- `## Formalization Notes` — Formalization notes log (`None.`).

## Source-to-Lean Correspondence

| Paper Claim / Construction | Source Location | Lean Declaration (`Papers.arxiv_2611_11577.`) |
| --- | --- | --- |
| Canonical icosahedron, faces, rational points | `icosahedron-rational-faces-en.tex` §2, §5 | `φ`, `ev`, `vtxCode`, `vertex`, `faceIdx`, `face`, `IsRat`, `HasRatPoint` (`Defs.lean`) |
| Face planes, opposite faces, adjacency, `Separates` | §2 | `normal`, `normalConj`, `face_neg_eq`, `normal_dot_mem_face`, `face_is_pairwise_adjacent`, `faceForm`, `faceInterval`, `Separates` (`Geometry.lean`) |
| Theorem `thm:main` | `icosahedron-rational-faces-en.tex:88` | `no_rational_point_on_every_face` (`Main.lean`) |
| Lemma `lem:center` (centering) | `icosahedron-rational-faces-en.tex:131` | `centering_rational_point` (`Reduction.lean`) |
| Lemma `lem:aut` ($\tau(\sqrt{5}) = -\sqrt{5}$) | `icosahedron-rational-faces-en.tex:141` | `exists_complex_ringAut_sqrt_five` (`Embedding.lean`) |
| Proposition `prop:red` (algebraic reduction) | `icosahedron-rational-faces-en.tex:159` | `orthogonal_reduction_nonseparating` (`Reduction.lean`) |
| Theorem `thm:sep` (separation) | `icosahedron-rational-faces-en.tex:181` | `complex_orthogonal_separates` (`Separation.lean`) |
| Lemma `lem:cover` (six charts) | `icosahedron-rational-faces-en.tex:201` | `exists_chartFrame_mul_e3` (`Frames.lean`) |
| Theorem `thm:cert` (R) & (C), Table `tab:phases` | `icosahedron-rational-faces-en.tex:221`, `231` | `phaseXYZ` (`KCheck.lean`), `certificates_R`, `certificates_C` (`KGeom.lean`) |
| Lemma `lem:frame` (frame decomposition) | `icosahedron-rational-faces-en.tex:252` | `frame_decomposition` (`Frames.lean`) |
| Lemma `lem:real` (real case) | `icosahedron-rational-faces-en.tex:270` | `real_case_decomposition` (`Frames.lean`) |
| Lemma `lem:ker` ($\ker(\operatorname{Im} T)$) | `icosahedron-rational-faces-en.tex:286` | `exists_unit_ker_im` (`Frames.lean`) |
| Proposition `prop:span` (non-real span) | `icosahedron-rational-faces-en.tex:296` | `nonreal_case_span` (`Frames.lean`) |
| Kernel arithmetic, bounds, 48 certificates | §4, Table `tab:stats` | `ZPhi`, `FTerm`, `checkTreeR`, `checkTreeC` (`KCheck.lean`), `KSound.lean`, `CertR0..5`, `CertC00..35`, `CertAll.lean` |

## Related formalizations

- **Companion Lean formalization (Mikhail Levit)** ([https://github.com/MikhailLevit1987/icosahedron-rational-faces](https://github.com/MikhailLevit1987/icosahedron-rational-faces)) — Original Lean formalization referenced in arXiv:2611.11577; this Lean 4 package is an independent AI-generated formalization from the paper.
