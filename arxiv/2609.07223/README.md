# On the Relations Among Algebraic Models for the MinRank Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Peigen Li and Siyong Tao, *"On the relations among algebraic models
for the MinRank problem"* (`arXiv:2609.07223`), proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalized source: Peigen Li and Siyong Tao, *"On the relations among algebraic models for the
MinRank problem"*, `arXiv:2609.07223` (`Reg.tex`).

### 1. Vanishing Ideal of `V_supp^Gb` (Proposition 3.7(2), `Reg.tex` line 583)

- **Source statement**: In the statement of Proposition 3.7(2) (`Reg.tex`, line 583), the vanishing
  ideal of the unnormalized support-minors variety `V_supp^Gb = V(I_supp^Gb) \ (Fq^k × {0})` is
  written as
  $$
  \mathbb{I}(V_{\mathrm{supp}}^{\mathrm{Gb}})
  = I_{\mathrm{supp}}^{\mathrm{Gb}} + \langle x_i^q - x_i, C_T^q - C_T : i \in [k],\, T \in \mathcal{P}_r(n) \rangle.
  $$
- **Note**: The set `V_supp^Gb` removes `Fq^k × {0}` from `V(I_supp^Gb)`. Consequently, a
  polynomial `f` belongs to `I(V_supp^Gb)` if and only if `C_T * f` vanishes on `V(I_supp^Gb)` for
  every `T ∈ P_r(n)`. By the finite-field Nullstellensatz on `V(I_supp^Gb)`, this gives the
  saturated ideal
  $$
  \mathbb{I}(V_{\mathrm{supp}}^{\mathrm{Gb}})
  = \bigl(I_{\mathrm{supp}}^{\mathrm{Gb}} + \langle x_i^q - x_i, C_T^q - C_T : i \in [k],\, T \in \mathcal{P}_r(n) \rangle\bigr)
  : \langle C_T : T \in \mathcal{P}_r(n) \rangle,
  $$
  which Theorem 1.1(3) (`Reg.tex`, lines 224–226) correctly uses on the right-hand side after
  intersecting with `R`. Without this colon ideal, elements such as `x_1` can vanish on
  `V_supp^Gb` (where `rank(M_a) ≤ r` forces `a = 0` when `r < n`) without vanishing at
  `(a, 0) ∈ V(I_supp^Gb)`.
- **Counterexample (`Papers.arxiv_2609_07223.erratum_line583_counterexample`)**: Over `ZMod 2`
  with `k = 1`, `m = 2`, `n = 2`, `r = 1` (satisfying `0 < r < min m n`) and `M_1 = I_2`, every
  point `(a, c) ∈ V_supp^Gb` has `rank(a · I_2) ≤ 1`, forcing `a = 0`, so
  `x_1 ∈ I(V_supp^Gb)`. However `(1, 0) ∈ F_2^1 × F_2^2` lies in `V(I_supp^Gb)` and satisfies
  `x_1(1, 0) = 1 ≠ 0`, so `x_1 ∉ I_supp^Gb + ⟨x_i^q - x_i, C_T^q - C_T⟩`.
- **Amended statement (`Papers.arxiv_2609_07223.vanishingIdeal_suppGbVariety_eq_colon`)**: Proves
  that `I(V_supp^Gb) = (I_supp^Gb ⊔ frobeniusVanishingIdeal Fq (SuppGbVar k n r)) : ⟨C_T : T ∈ P_r(n)⟩`,
  and combines with `vanishingIdeal_zeroLocus_suppGbIdeal` to prove Theorem 1.1(3)
  (`minorsIdeal_sup_frobenius_eq_colon_comap` and `mainTheorem_part3`).

### 2. Sign Factor in Bordered Determinant Display (Proof of Proposition 3.1(2), `Reg.tex` line 361)

- **Source display**: In the proof of Proposition 3.1(2) (`Reg.tex`, line 361), the bordered
  `(r + 1) × (r + 1)` determinant with row `i` prepended to row subset `T₁` and column `j`
  prepended to terminal column block `T₀` is written for `i ∉ T₁` as
  `|(\bm{M_x})_{T_1 \cup \{i\}, T_0 \cup \{j\}}|`.
- **Note**: Placing row `i` first (instead of sorting `T₁ ∪ {i}` in increasing index order)
  introduces the row-permutation sign `(-1)^{\mathrm{sgn}(i, T_1)}`, where
  `\mathrm{sgn}(i, T_1) = \#\{l \in T_1 : l < i\}`. This sign factor is a unit in any commutative
  ring, so the generated minor ideal `I_{r+1}(\bm{M_x})` and the proposition's conclusion
  `(I_KS)_Δ ∩ R_Δ = (I_minors)_Δ` remain unchanged.
- **Counterexample (`Papers.arxiv_2609_07223.erratum_line361_counterexample`)**: Over `ZMod 3`
  with `m = 2`, `n = 2`, `r = 1`, `A_mat = I_2`, `T₁ = {0}`, `i = 1`, and `j = 0`, the bordered
  determinant evaluates to `-1`, whereas `|(I_2)_{T_1 \cup \{1\}, T_0 \cup \{0\}}| = 1 ≠ -1`.
- **Amended identity (`Papers.arxiv_2609_07223.det_cons_submatrix_eq_ite_submatrixMinor`)**:
  Establishes the exact bordered determinant identity with `(-1) ^ sgnFinset i T₁.val`.

## Source & Attribution

- **Title**: *On the relations among algebraic models for the MinRank problem*
- **Author(s)**: Peigen Li, Siyong Tao
- **Copyright**: Copyright © 2026 Peigen Li, Siyong Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07223 (`arXiv:2609.07223v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Results Formalized

Every theorem, proposition, lemma, claim, corollary, and worked counterexample in
`Reg.tex` (`arXiv:2609.07223`) is formalized inside
`namespace Papers.arxiv_2609_07223` on canonical `MvPolynomial`, `Matrix`, `Ideal`,
`Localization.Away`, `MvPolynomial.zeroLocus`, and `MvPolynomial.vanishingIdeal` carriers, using
only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition, the finite-field Nullstellensatz required for Proposition 3.7(2) and Theorem 1.1(3)
(`I(V(I)) = I + ⟨x_i^q - x_i⟩` and its radicality over a finite field) is proved from first
principles in `PaperLib.RingTheory.Nullstellensatz.FiniteField`.

### Source-to-Module Mapping

| Source section / result (`Reg.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Notations, Claims 1–3) | `Papers/arxiv_2609_07223/Preliminaries.lean` | `entryIdeal`, `minorIdeal`, `adjugate_dotProduct_eq_neg_one_pow_det`, `det_eq_zero_of_cols_mem_span`, `det_add_cols_mem_iSup_vecEntryIdeal`, `comap_C_eq_span_eval_of_X_sub_C_mem`, `comap_rename_inl_eq_span_eval₂_of_X_inr_sub_mem` |
| Subset & sign combinatorics | `Papers/arxiv_2609_07223/Combinatorics.lean` | `sgnFinset`, `topBlockT₀`, `singleReplaceT`, `singleReplaceEquiv`, `singleSupportS` |
| Section 1 & Section 3 intro (Modelings 1–3, `V_supp ↔ V_KS`) | `Papers/arxiv_2609_07223/Models.lean` | `minorsIdeal`, `minorsVariety`, `ksIdeal`, `ksVariety`, `suppGbIdeal`, `suppGbVariety`, `suppIdeal`, `suppVariety`, `ksOfSupp_mem_ksVariety`, `suppOfKS_mem_suppVariety` |
| Section 3.1 (Prop 3.1, non-terminal example, line 361 note) | `Papers/arxiv_2609_07223/RelationsKSMinors.lean` | `minorsIdeal_le_comap_ksIdeal`, `ksLocalizationRingEquiv`, `map_localizationAway_minorsIdeal_eq_comap_ksIdeal`, `erratum_line361_counterexample`, `exMinorsIdeal_localization_topBlock_eq_comap`, `exMinorsIdeal_localization_nonTopBlock_lt` |
| Section 3.2 (Lemma 3.2, Grassmann–Plücker ideal) | `Papers/arxiv_2609_07223/GrassmannPlucker.lean` | `sum_gp_submatrixMinor_eq_zero`, `gpIdealPure_eq_span_sub_minor_BY`, `gpIdeal_eq_span_sub_minor_BY` |
| Section 3.2 (Prop 3.3 & Cor 3.4) | `Papers/arxiv_2609_07223/RelationsSuppKS.lean` | `minorIdeal_suppSubBYiMatrix_eq_span`, `suppIdeal_comap_suppSubIncl_eq`, `phiIso`, `phiIso_map_comap_suppIdeal_eq_ksIdeal` |
| Section 3.3 (Props 3.5–3.7 & line 583 formalization note) | `Papers/arxiv_2609_07223/RelationsSuppMinors.lean` | `image_suppGbVariety_eq_minorsVariety`, `rank_submatrix_lt_of_mem_suppGbVariety_of_eq_zero`, `X_pow_mul_minorsIdeal_le_suppGbIdeal`, `minorsIdeal_sup_frobenius_eq_colon_comap`, `vanishingIdeal_suppGbVariety_eq_colon`, `erratum_line583_counterexample` |
| Theorem 1.1 (parts 1–3) & joint non-vacuity | `Papers/arxiv_2609_07223/MainTheorem.lean` | `mainTheorem_part1`, `mainTheorem_part2`, `mainTheorem_part3`, `mainTheorem`, `nonvacuity_joint_witnesses` |
| Top-level re-export | `Papers/arxiv_2609_07223.lean` | Imports and exposes all eight modules under `Papers.arxiv_2609_07223` |
| Finite-field Nullstellensatz | `PaperLib/RingTheory/Nullstellensatz/FiniteField.lean` | `MvPolynomial.vanishingIdeal_zeroLocus_eq_sup_frobeniusVanishingIdeal`, `MvPolynomial.isRadical_sup_frobeniusVanishingIdeal` |

See `## Formalization Notes` for formalization notes and source discrepancies.
