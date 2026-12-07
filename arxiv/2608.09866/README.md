# Sharp Spectral Constants for Scaled $q$-Numerical Ranges (`arXiv:2608.09866v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.09866v1` (*Sharp spectral constants for scaled $q$-numerical ranges*, by Mohamed Amine Aouichaoui and Ryan O'Loughlin).

Every definition, lemma, proposition, and theorem in `Papers/arxiv_2608_09866/` compiles `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All results proved directly in the paper (Proposition 2.1, Kantorovich's inequality, Theorem 2.2, Corollary 2.3, Lemma 3.1, Theorem 3.2, Theorem 3.3, the general $C$-transfer principle, the unconditional Crouzeix--Palencia $(1 + \sqrt{2})$-transfer bound, and the $2 \times 2$ nilpotent sharpness lower bound) hold unconditionally; Theorem 4.1 is stated explicitly conditionally on `Matrix.CrouzeixConjecture.{u}`.

## Source & Attribution

- **Title**: *Sharp spectral constants for scaled $q$-numerical ranges*
- **Author(s)**: Mohamed Amine Aouichaoui, Ryan O'Loughlin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: <https://arxiv.org/abs/2608.09866> (`arXiv:2608.09866v1`, 2026-08-10)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2608.09866v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Crouzeix's $2$-spectral-set conjecture (`Matrix.CrouzeixConjecture.{u}`)**: In Theorem 4.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:717-726`; see also Eq. (1.1) at lines `105-107`), the manuscript cites unrefereed 2026 preprints (`Jin`, Preprints 202607.1919 v4; `LoristSchwenninger2026`, `arXiv:2608.03841v1`) for Crouzeix's conjecture that every numerical range $W(B)$ is a $2$-spectral set. In this formalization, `thm_q_transfer` and `thm_q_transfer_piecewise` take `(hCr : Matrix.CrouzeixConjecture.{u})` (`PaperLib.Analysis.CrouzeixTheorem.CrouzeixConjecture`) as an explicit propositional hypothesis rather than a kernel axiom.

## Formalization Notes

- Formalized from `sharp_similarity_transfer_scaled_q_numerical_ranges.tex` (`arXiv:2608.09866v1`).
- **Conditional vs. unconditional Theorem 4.1 bounds (`ScaledQTransfer.lean`)**: While `thm_q_transfer` and `thm_q_transfer_piecewise` (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:717-726`) carry `(hCr : Matrix.CrouzeixConjecture.{u})` explicitly as a propositional hypothesis, the module proves three unconditional results under standard Lean axioms: the general $C$-transfer theorem (`scaledQNumericalRange_isCSpectralSet_of_numericalRange`), the Crouzeix--Palencia $(1 + \sqrt{2})$-spectral-set bound (`scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`), and the sharp universal lower bound $\max\{1, 2|q| / (1 + \sqrt{1 - |q|^2})\} \le \mathfrak{C}_q$ (`le_universalScaledQSpectralConst`).
- **Universe polymorphism (`Basic.lean`, `ScaledQTransfer.lean`)**: `IsUniversalScaledQSpectralConst.{u}` and `universalScaledQSpectralConst.{u}` quantify over all finite index types `n : Type u` with `2 ≤ Fintype.card n`; the $2 \times 2$ nilpotent sharpness witness `ULift.{u} (Fin 2)` proves the matching lower bound in every universe `u`.
- **Piecewise closed form (`thm_q_transfer_piecewise`)**: Explicitly records the transition at $|q| = 4/5$ matching the threshold between $1$ and $2|q| / (1 + \sqrt{1 - |q|^2})$.
- **Dimension hypothesis in Section 3 (`lem_extremal_pair`, `thm_similarity_amplification`, `thm_similarity_amplification_sSup`, `thm_abstract_transfer`)**: Lemma 3.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:473-483`), Theorem 3.2 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:486-498`), and Theorem 3.3 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:531-545`) are formalized without an explicit `2 ≤ Fintype.card n` binder because $\mathcal{M}_D(A) > 1$ already implies `Nontrivial n` (`Matrix.nontrivial_of_one_lt_optimalSpectralConst`), while in Theorem 3.3 the $\mathcal{M}_D(A) = 1$ case holds trivially.

## Module Overview

- `Papers/arxiv_2608_09866/Basic.lean`:
  - Euclidean operator condition number $\kappa(S) = \|S\| \, \|S^{-1}\|$ (`condNumber`) and positive-definite spectral-power norm bounds (`posDef_l2_opNorm_rpow_eq_norm_eigs`, `posDef_condNumber_rpow_half_of_eigs_bounds`).
  - Compact-in-open containment $K \Subset U$ (`CompactSubsetOpen`).
  - Similarity-envelope distortion functions $\eta(\gamma) = \frac{2}{\gamma + \gamma^{-1}}$ (`eta`) and $\chi(r) = \frac{1 + \sqrt{1 - r^2}}{r}$ (`chi`), strict antitonicity (`eta_strictAntiOn`), inversion (`eta_chi`), and threshold equivalences (`lt_chi_iff_lt_eta`, `le_chi_iff_le_eta`).
  - Universal scaled $q$-spectral constant $\mathfrak{C}_q$ (`IsUniversalScaledQSpectralConst`, `universalScaledQSpectralConst`).
- `Papers/arxiv_2608_09866/SimilarityEnvelope.lean`:
  - Phase invariance, non-strict nesting, non-scalar strict interior nesting, and spectral interior characterization (`prop_nesting_part1`, `prop_nesting_part2_subset`, `prop_nesting_part2_interior`, `prop_nesting_part3`).
  - Kantorovich's inequality (`kantorovich_posDef`, `mul_norm_toEuclideanLin_inv_conjTranspose_le`).
  - Similarity envelope identity $\Omega_{\eta(\gamma)}(A) = \bigcup_{\kappa(S) \le \gamma} W(S^{-1} A S)$ (`thm_similarity_envelope`) and inverse threshold compact interior containment (`cor_similarity_interior_part1`, `cor_similarity_interior_part2`).
- `Papers/arxiv_2608_09866/AbstractTransfer.lean`:
  - Crouzeix--Bickel extremal pair lemma (`lem_extremal_pair`).
  - Sharp similarity amplification $\mathcal{M}_D(S^{-1} A S) = \gamma \mathcal{M}_D(A)$ (`thm_similarity_amplification`, `thm_similarity_amplification_sSup`).
  - Abstract similarity transfer theorem $\mathcal{M}_D(A) \le \max\{1, C / \gamma\}$ (`thm_abstract_transfer`).
- `Papers/arxiv_2608_09866/ScaledQTransfer.lean`:
  - General numerical-range transfer (`scaledQNumericalRange_isCSpectralSet_of_numericalRange`) and unconditional Crouzeix--Palencia transfer (`scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`).
  - Sharpness lower bound via $N = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ (`le_universalScaledQSpectralConst`).
  - Main theorem (`thm_q_transfer`, `thm_q_transfer_piecewise`) evaluating $\mathfrak{C}_q$ for all $0 < |q| \le 1$ under `Matrix.CrouzeixConjecture`.

## Source Correspondence

| Source (`arXiv:2608.09866v1`) | Lean declaration (`Papers.arxiv_2608_09866`) |
|:--- |:--- |
| Section 2, Eq. (2.1) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:274-277`) | `eta`, `eta_strictAntiOn` |
| Section 2, Eq. (2.6)–(2.7) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:388-396`) | `chi`, `chi_add_inv`, `inv_chi`, `eta_chi` |
| Section 2, Proposition 2.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:195-213`) | `prop_nesting_part1`, `prop_nesting_part2_subset`, `prop_nesting_part2_interior`, `prop_nesting_part3` |
| Section 2, Eq. (2.5) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:325-329`) | `kantorovich_posDef`, `mul_norm_toEuclideanLin_inv_conjTranspose_le` |
| Section 2, Theorem 2.2 / Eq. (2.2) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:283-295`) | `thm_similarity_envelope` |
| Section 2, Corollary 2.3 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:398-417`) | `cor_similarity_interior_part1`, `cor_similarity_interior_part2` |
| Section 3, Lemma 3.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:473-483`) | `lem_extremal_pair` |
| Section 3, Theorem 3.2 / Eq. (3.2)–(3.3) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:486-498`) | `thm_similarity_amplification`, `thm_similarity_amplification_sSup` |
| Section 3, Theorem 3.3 / Eq. (3.4) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:531-545`) | `thm_abstract_transfer` |
| Section 4, Definition of $\mathfrak{C}_q$ (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:711-713`) | `IsUniversalScaledQSpectralConst`, `universalScaledQSpectralConst` |
| Section 4, Theorem 4.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:717-726`) | `scaledQNumericalRange_isCSpectralSet_of_numericalRange`, `scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`, `le_universalScaledQSpectralConst`, `thm_q_transfer`, `thm_q_transfer_piecewise` |

