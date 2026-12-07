# On Pure Braids and Bonded Braids (`arXiv:2609.35340v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sofia Lambropoulou and Lucrezia Beatrice Lorenzi,
*"On pure braids and bonded braids"*, `arXiv:2609.35340v1`
(https://arxiv.org/abs/2609.35340).

## Scope

All definitions, propositions, theorems, corollaries, and mathematical remarks of Sections 1–7 of
`arXiv:2609.35340v1` are formalized inside `namespace Papers.arxiv_2609_35340` and proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or
unproved hypotheses. Standard canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` are
used throughout:

- `TauCeti.BraidGroup n`, `TauCeti.BraidGroup.sigma`, `TauCeti.BraidGroup.permHom`, and
  `TauCeti.BraidGroup.pureSubgroup n` (`TauCeti.GroupTheory.SpecificGroups.Braid.Basic`)
- Artin faithfulness and pure braid combing (`PaperLib.GroupTheory.Braid.ArtinFaithfulness`)
- `Equiv.Perm (Fin n)`, `PresentedGroup`, `PresentedMonoid`, and `MonoidAlgebra`

Strand indices in Lean are `0`-based (`Fin n` for strands and `Fin (n - 1)` for elementary
crossings, bonds, clasps, and singular crossings), corresponding to the paper's `1`-based indices
`1 ≤ i ≤ n` and `1 ≤ i ≤ n - 1` (in particular, reversing strand order on `Fin n` sends
`(i, j) ↦ (n - 1 - j, n - 1 - i)`, corresponding to `((n + 1) - j, (n + 1) - i)` in `1`-based
coordinates). Verified mathematical discrepancies in the compiled source and their Lean
counterexamples are documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_35340/PureBraid.lean` | Section 1 (`1.1`, `1.3`–`1.4`) | Exact sequence `1 → P_n → B_n → S_n → 1` (`braidQuotPureEquivPerm`, `symmQuotBraidEquivPerm`), normal generation of `P_n` by `σ_k^2` and `σ_0^2`, equivalence of right/left/middle pure braid loop generators (`rightPureGen_eq_leftPureGen`, `midPureGen_eq_rightPureGen`), strand-reversal automorphisms (`pureStrandRevAut`, `pureRevInvAut`), Artin conjugation identities (`rightPureGen_artin1`..`4`), cyclic relations (`rightPureGen_p1`..`4`, `rightPureGen_slide_conj`), crossing-loop conjugation (`rightPureGen_conj_sigma_m1`..`6`), and symmetric `i`-pure normal-form words (`rightPureGen_conj_rightPureGen_eq_formula`, `rightPureGen_conj_rightPureGen_isIPure`). |
| `Papers/arxiv_2609_35340/CyclicPresentation.lean` | Sections 1.2 & 2 | First-strand Artin combing decomposition `firstStrandCombingEquiv : pureSubgroup (m + 1) ≃* FreeGroup (Fin m) ⋊[firstStrandAction m] pureSubgroup m`, Artin pure presentation (`artinPureGroupEquiv`), cyclic pure presentation (`artinPureEquivCyclicPure`, `cyclicPureGroupEquiv`), and redundant `(σ_k, A_{ij})` braid presentation (`redundantBraidGroupEquiv`, `cyclicPureEquivRedundantPureSubgroup`). |
| `Papers/arxiv_2609_35340/BondedBraid.lean` | Sections 3.1–3.3 | General bond indices `BondIndex n` (`b_{ij}^{\mathcal{I}}`), topological presentation `BondedBraidMonoid n` with universal lift and `ofBraidToBonded`, right and left pure-braid threading formulas (`bondedGen_eq_rightThread`, `bondedGen_eq_leftThread`), and generation by crossings and uniform overpass bonds (`closure_bondedSigma_overpassBond_eq_top`). |
| `Papers/arxiv_2609_35340/OverpassPresentation.lean` | Section 3.3 (Part 1) | Uniform overpass presentation `OverpassBondedBraidMonoid n`, universal lift `overpassBondedLift`, `ofBraidToOverpass`, and inductive tight-presentation bond words `tightBondImg` with all crossing-bond slide, commutation, and underpass-swap identities. |
| `Papers/arxiv_2609_35340/OverpassEquivalences.lean` | Sections 3.2–3.3 (Part 2) | Matrix representation `tightMatrixRep`, monoid isomorphisms `overpassToTightEquiv`, `bondedToOverpassEquiv`, `bondedToTightEquiv`, and `singularToBondedEquiv`, braid-embedding injectivity (`ofBraidToBonded_injective`, `ofBraidToOverpass_injective`), bond non-triviality (`bondedGen_ne_one`), alternating bond slides (`overpassBond_comm_singleUnderpass`, `bondedGen_comm_slide_under`, `bondedGen_comm_slide_over`), and the `n = 4` counterexample for literal `\|i - j\| > 2` (`not_exists_bonded_to_overpassLiteral_four`). |
| `Papers/arxiv_2609_35340/BondedHom.lean` | Section 4 | Homomorphism family `bondedToBraidPow p : BondedBraidMonoid n →* BraidGroup n` (`Φ_p`, `bondedToBraid = Φ_1`), right- and left-threaded evaluations (`Φ_p^l = Φ_p`), surjectivity and non-injectivity for all `p ∈ ℤ` (`2 ≤ n`), forgetful map at `p = 0`, `pureBondedSubmonoid`, mixed loop-bond cyclic relations, bond submonoid `bondSubmonoid n` and presented `BondMonoid n` (`bB_n`), extended bonded braid groups `ExtendedBondedBraidGroup n` (`EBB_n`) and `ExtendedBondGroup n` (`EbB_n`), and non-injectivity/non-surjectivity/group-surjectivity onto `pureSubgroup n`. |
| `Papers/arxiv_2609_35340/ClaspPresentation.lean` | Sections 5.1–5.4 | Clasp generators `claspGen k = σ_k^2`, normal generation of `P_n` by clasps and by `p_0`, clasp-conjugate pure generators `claspConjGen`, clasp-crossing transport equations (Section 5.3), contraction of cyclic relations `P_1`–`P_4` to adjacent clasp indices, and ambient clasp presentation `claspAmbientPureSubgroupEquiv`. |
| `Papers/arxiv_2609_35340/ClaspBraid.lean` | Section 5.5 | Permutation counterexample `ClaspLiteralAmbientGroup 4` when the forward clasp-conjugation relation ($\sigma_i^{-1} p_{i+1} \sigma_i = \sigma_{i+1} p_i \sigma_{i+1}^{-1}$) is omitted (`not_exists_pureSubgroup_to_claspLiteralAmbient_four`), derivation of clasp relation 4 from relations 7–9 (`rel4_of_rel7_rel8_rel9`), and redundant clasp presentation `claspBraidGroupEquiv : ClaspBraidGroup n ≃* BraidGroup n` (`claspBraidPureSubgroupEquiv`). |
| `Papers/arxiv_2609_35340/IrredundantClasp.lean` | Section 5.6 | Paired and two-sweep clasp conjugation words (`claspSweepWord_eq_claspPairWord`, `claspGen_eq_conj_claspPairWord`), algebraic clasp-reduction theorems (`braid_algorithm7`, `claspFamily_rels_of_irredundant`), and irredundant single-clasp presentation `irredundantClaspBraidGroupEquiv : IrredundantClaspBraidGroup n ≃* BraidGroup n` (`2 ≤ n`). |
| `Papers/arxiv_2609_35340/TightSingular.lean` | Sections 6.1–6.2 | Tight bonded braid monoid `TightBondedBraidMonoid n`, singular braid monoid `SingularBraidMonoid n`, isomorphism `singularToTightEquiv`, and braid-group embedding injectivity (`ofBraidToTight_injective`, `ofBraidToSingular_injective`). |
| `Papers/arxiv_2609_35340/IrredundantTight.lean` | Section 6.3 | Equivalence of one-sided and two-sided far commutation (`tight_bond_sigma_comm_of_oneSided`), shift-word conjugation (`tightBond_eq_conj_tightShiftWord`), irredundant single-bond presentation `irredundantTightEquiv` (`2 ≤ n`), and irredundant single-crossing singular presentation `irredundantSingularEquiv` (`2 ≤ n`). |
| `Papers/arxiv_2609_35340/TightSingularHom.lean` | Section 7 | Tight and singular homomorphisms `tightToBraidPow`, `irredundantTightToBraidPow`, `singularToBraidPow`, and `irredundantSingularToBraidPow` (with compatibility across `bondedToTightEquiv` and `singularToBondedEquiv`), failure of pure-bond cyclic relation (`tight_cyclic_bond_ne`) vs. validity of mixed clasp-bond relation (`tight_mixed_clasp_bond_rel`), naive crossing resolutions (`singularResolvePos`, `singularResolveNeg`), and the Vassiliev skein algebra homomorphism `singularVassilievHom R n : SingularBraidMonoid n →* MonoidAlgebra R (BraidGroup n)`. |

## Formalization Notes

The notes below record mathematical discrepancies noted during the Lean 4 formalization of
Sofia Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and bonded braids*,
`arXiv:2609.35340v1` (`newmain.tex`), together with the
corresponding Lean counterexamples and amended statements in `namespace Papers.arxiv_2609_35340`.

1. **Far-crossing commutation bound in the uniform overpass presentation**
   (`newmain.tex`, Section 3.3, Theorem 3.7, Relation 1, line 744):
   Relation 1 of the uniform overpass presentation prints $\sigma_i \sigma_j = \sigma_j \sigma_i$
   for $|i - j| > 2$, whereas the Artin braid commutation condition from Definition 3.2 is
   $|i - j| > 1$. On $n = 4$ strands, `OverpassLiteralMonoid 4` (retaining $|i - j| > 2$ in
   Relation 1) admits a monoid homomorphism `overpassLiteralToPerm4` into
   $\mathrm{Perm}(\mathrm{Fin}\ 3)$ showing $\sigma_0 \sigma_2 \ne \sigma_2 \sigma_0$
   (`overpassLiteralSigma_zero_mul_two_ne`) and precluding any generator-preserving homomorphism
   from `BondedBraidMonoid 4` (`not_exists_bonded_to_overpassLiteral_four` in
   `OverpassEquivalences.lean`). Replacing $|i - j| > 2$ by $|i - j| > 1$ in `OverpassBondedRel`
   yields the isomorphism `bondedToOverpassEquiv : BondedBraidMonoid n ≃* OverpassBondedBraidMonoid n`.

2. **Prose underpass-set inclusions for alternating bond slides**
   (`newmain.tex`, Section 3.2, Remark 3.4, lines 668 and 679):
   The displayed equations (11) (line 671) and (12) (line 676) state the alternating bond-slide
   commutation $b_{ij}^{\mathcal{I}} b_{rs}^{\mathcal{R}} = b_{rs}^{\mathcal{R}} b_{ij}^{\mathcal{I}}$
   ($i < r < j < s$) under $j \in \mathcal{R},\ r \notin \mathcal{I},\ \mathcal{I} \cap (r, j)
   \subseteq \mathcal{R} \cap (r, j)$ and $r \in \mathcal{I},\ j \notin \mathcal{R},\ \mathcal{R}
   \cap (r, j) \subseteq \mathcal{I} \cap (r, j)$, respectively, whereas the surrounding prose
   sentences at lines 668 and 679 reverse the subset direction between $\mathcal{I}$ and
   $\mathcal{R}$. On $n = 5$ strands with $0$-indexed $(i, r, l, j, s) = (0, 1, 2, 3, 4)$, the
   bonds $b_{0,3}^{(2)}$ and $b_{1,4}^{(3)}$ satisfy $3 \in \mathcal{R}$, $1 \notin \mathcal{I}$,
   and the reversed prose inclusion $\mathcal{R} \cap \{2\} = \emptyset \subseteq \{2\} =
   \mathcal{I} \cap \{2\}$, yet do not commute in `BondedBraidMonoid 5`
   (`bondedGen_prose_slide_counterexample` in `BondedHom.lean`). Both displayed equations (11) and
   (12) hold for all $n$ (`bondedGen_comm_slide_under` and `bondedGen_comm_slide_over` in
   `OverpassEquivalences.lean`).

3. **Left conjugating factor when applying $\Phi$ to the alternating bond slide**
   (`newmain.tex`, Section 4, Remarks on cyclic relations and bonds, line 1191):
   In threading $b_{ij} b_{rs}^{(j)} = b_{rs}^{(j)} b_{ij}$ ($i < r < j < s$) and applying $\Phi$,
   line 1191 prints $b_{ij} A_{rs} b_{rs} A_{rj}^{-1} = A_{rs} b_{rs} A_{rj}^{-1} b_{ij}$ and image
   $A_{ij} A_{rs} A_{rs} A_{rj}^{-1} = A_{rs} A_{rs} A_{rj}^{-1} A_{ij}$, writing $A_{rs}$ in place
   of the left conjugating factor $A_{rj}$ from $b_{rs}^{(j)} = A_{rj} b_{rs} A_{rj}^{-1}$. On
   $n = 4$ strands with $0$-indexed $(i, r, j, s) = (0, 1, 2, 3)$,
   `rightPureGen_line1191_typo_counterexample` (`BondedHom.lean`) shows that $A_{0,2}$ does not
   commute with $A_{1,3} A_{1,3} A_{1,2}^{-1}$ in `BraidGroup 4`, whereas the repaired image
   $A_{ij} (A_{rj} A_{rs} A_{rj}^{-1}) = (A_{rj} A_{rs} A_{rj}^{-1}) A_{ij}$ (`P_4`) holds for all
   $i < r < j < s$ (`bondedToBraid_singleUnderpass_comm`).

4. **Forward crossing-clasp conjugation in the ambient clasp presentation of $P_n$**
   (`newmain.tex`, Section 5.5, Theorem 5.1, lines 1584–1594):
   The displayed statement of Theorem 5.1 lists the Artin braid relations of $B_n$, the clasp
   shift relation $p_{i+1} = \sigma_i^{-1} \sigma_{i+1}^{-1} p_i \sigma_{i+1} \sigma_i$, far
   commutation $\sigma_j p_i \sigma_j^{-1} = p_i$ ($|i - j| > 1$), and the four contracted clasp
   relations, omitting the forward clasp-conjugation relation
   $\sigma_i^{-1} p_{i+1} \sigma_i = \sigma_{i+1} p_i \sigma_{i+1}^{-1}$, which is used in the
   contraction proof of Section 5.4 and stated explicitly in line 1596 immediately following the
   theorem. In `ClaspLiteralAmbientGroup 4` (omitting this forward clasp-conjugation relation), a
   $16$-point permutation representation on $\mathrm{Fin}\ 4 \times \mathrm{Fin}\ 4$ shows that
   cyclic relation `P_2` fails on $(0, 1, 3)$ (`literalConjGen_p2_zero_one_three_ne` and
   `not_exists_pureSubgroup_to_claspLiteralAmbient_four` in `ClaspBraid.lean`). Including this
   relation in `ClaspAmbientGroup n` yields the pure braid group isomorphism
   `claspAmbientPureSubgroupEquiv : claspAmbientPureSubgroup n ≃* pureSubgroup n`
   (`ClaspPresentation.lean`).

## Source & Attribution

- **Title**: *On pure braids and bonded braids*
- **Author(s)**: Sofia Lambropoulou, Lucrezia Beatrice Lorenzi
- **Copyright**: Copyright © 2026 Sofia Lambropoulou, Lucrezia Beatrice Lorenzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35340 (`arXiv:2609.35340v1`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
