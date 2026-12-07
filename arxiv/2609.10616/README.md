# A note on the Browder S-spectrum of a bounded quaternionic operator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Mohamed Ali Dbeibia, *"A note on the Browder S-spectrum of a bounded quaternionic operator"* (`arXiv:2609.10616v1`).

## Source & Attribution

- **Title**: *A note on the Browder S-spectrum of a bounded quaternionic operator*
- **Author(s)**: Mohamed Ali Dbeibia
- **Copyright**: Copyright © 2026 Mohamed Ali Dbeibia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10616 (`arXiv:2609.10616v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, remarks, lemmas, theorems, and corollaries in Sections 2–4 of `Arxiv_paper.tex` (`arXiv:2609.10616v1`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the background quaternionic operator-theory inputs **(R1)**–**(R8)** and the commuting ascent/descent stability theorem used for pointwise stability.

Non-formalized material consists solely of the historical introduction (Section 1), the prose comparison in `rem:corollaries`, and the conclusion (Section 5). Note on the paper's standing spaces: the abstract and Section 2 fix a nonzero separable right quaternionic Hilbert space `V` equipped with a left multiplication making `B(V)` a two-sided $C^*$-algebra; because all arguments in Sections 2–4 act purely by right $\mathbb{H}$-linearity (and real Hilbert/Banach space structure), each theorem is stated at its natural mathematical generality without unused left-multiplication, separability, or Hilbert-structure binders, and `Witnesses.lean` verifies all main theorems jointly on the separable infinite-dimensional right quaternionic Hilbert space $\ell^2(\mathbb{N}, \mathbb{H})$.

## Formalization Notes

None.

## Section-to-Module Mapping

| Source section / label | Lean module | Main Lean declarations |
| :--- | :--- | :--- |
| Section 2 (`sec:prelim`): classes & spectra | [`Preliminaries.lean`](Papers/arxiv_2609_10616/Preliminaries.lean) | `Bo`, `Boo`, `F`, `W`, `G`, `Br`, `CA`, `sS`, `rS`, `sigb`, `sd`, `sQuadraticPoly`, `aeval_sQuadraticPoly`, `commute_sQuadraticPencil_of_commute`, `ascent_eq_descent_of_mem_Br` |
| Section 2 (`sec:prelim`): **(R1)**–**(R8)** | [`Preliminaries.lean`](Papers/arxiv_2609_10616/Preliminaries.lean) | `R1_riesz_splitting`, `R1_riesz_splitting_of_mem_Br`, `R2_mul_mem_F`, `R2_index_mul`, `R2_pow_mem_F`, `R2_index_pow`, `R2_Boo_subset_Bo`, `R2_isClosed_range_of_mem_F`, `R2_add_mem_F_of_isUnit_of_mem_Bo`, `R2_add_mem_F_of_mem_Bo`, `R2_index_add_of_mem_Bo`, `R2_add_mem_W_of_mem_Bo`, `R3_G_subset_Br`, `R3_Br_subset_W`, `R3_W_subset_F`, `R4_sS_eq_empty_of_subsingleton`, `R4_isAxiallySymmetric_sS`, `R4_isClosed_sS`, `R4_sS_nonempty_compact`, `R5_riesz_projection`, `R6_spectral_splitting`, `R7_riesz_invertibility`, `R8_mem_sd_iff_sQuadraticPencil_mem_W` |
| Section 2 (`rem:reel`, `rem:pert`) | [`Preliminaries.lean`](Papers/arxiv_2609_10616/Preliminaries.lean) | `degenerate_sphere_real`, `R5_real_singleton`, `R7_real_singleton`, `R8_real_singleton`, `perturbation_identity`, `perturbation_identity_idempotent` |
| Section 3 (`lem:invar`) | [`Factorization.lean`](Papers/arxiv_2609_10616/Factorization.lean) | `ker_mul_pow_eq_of_commute_of_isUnit`, `range_mul_pow_eq_of_commute_of_isUnit`, `ascent_mul_eq_of_commute_of_isUnit`, `descent_mul_eq_of_commute_of_isUnit` |
| Section 3 (`lem:RS`) | [`Factorization.lean`](Papers/arxiv_2609_10616/Factorization.lean) | `one_sub_mem_Br_of_mem_Bo` |
| Section 3 (`lem:fact`, `cor:stab`) | [`Factorization.lean`](Papers/arxiv_2609_10616/Factorization.lean) | `sQuadraticPencil_mem_Br_of_isUnit_add`, `sigb_subset_sS_add` |
| Section 4 (`lem:proj`) | [`Characterization.lean`](Papers/arxiv_2609_10616/Characterization.lean) | `rieszSphereProjection_mem_Bo_of_mem_sd`, `commute_rieszSphereProjection_of_mem_sd`, `sQuadraticPencil_add_rieszSphereProjection_mem_G`, `notMem_sS_add_rieszSphereProjection` |
| Section 4 (`lem:loc`) | [`Characterization.lean`](Papers/arxiv_2609_10616/Characterization.lean) | `sS_eq_sAxialSphere_of_isNilpotent` |
| Section 4 (`lem:A`) | [`Characterization.lean`](Papers/arxiv_2609_10616/Characterization.lean) | `sigb_eq_sS_sdiff_sd` |
| Section 4 (`thm:main`) | [`Characterization.lean`](Papers/arxiv_2609_10616/Characterization.lean) | `sigb_eq_iInter_CA` |
| Section 4 (`thm:pointwise`) | [`Characterization.lean`](Papers/arxiv_2609_10616/Characterization.lean) | `sigb_add_eq_sigb_of_mem_CA` |
| Section 4 (`cor:finite`) | [`Characterization.lean`](Papers/arxiv_2609_10616/Characterization.lean) | `sigb_eq_iInter_CA_inter_Boo` |
| Intended-domain witnesses ($\ell^2(\mathbb{N}, \mathbb{H})$) | [`Witnesses.lean`](Papers/arxiv_2609_10616/Witnesses.lean) | `QuatL2`, `separableSpace_QuatL2`, `nontrivial_QuatL2`, `opLeftCoord0`, `opLeftAll`, `sS_opLeftAll_unitI`, `zero_mem_sigb_opLeftCoord0_unitI`, `unitI_mem_sS_sdiff_sigb_opLeftCoord0_unitI`, `joint_intended_domain_witness` |
| Umbrella entrypoint | [`../arxiv-2609.10616.lean`](Papers/arxiv_2609_10616/) | `Papers.arxiv_2609_10616` |

## Intended-Domain Verification

`Papers.arxiv_2609_10616.joint_intended_domain_witness` in [`Witnesses.lean`](Papers/arxiv_2609_10616/Witnesses.lean) instantiates the full characterization, intersection formulas, and pointwise stability on the separable infinite-dimensional right quaternionic Hilbert space $\ell^2(\mathbb{N}, \mathbb{H})$ (`QuatL2`) with the non-real rank-one left-multiplication operator $A = \mathrm{opLeftCoord0}\,\mathbf{i}$ and commuting finite-rank perturbation $K = \mathrm{opLeftCoord0}\,1 \in \mathcal{C}_A \cap \mathcal{B}_{00}$, showing jointly that $0 \in \sigma_b^S(A)$ while $\mathbf{i} \in \sigma_d^S(A) = \sigma_S(A) \setminus \sigma_b^S(A)$. Likewise, `sS_opLeftAll_unitI` instantiates the localization lemma on $\mathrm{opLeftAll}\,\mathbf{i}$, yielding $\sigma_S(\mathrm{opLeftAll}\,\mathbf{i}) = [\mathbf{i}] = \mathbb{S}$.
