# Formalization of *$PF$-well-filtered spaces* (`arXiv:2610.21578v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$PF$-well-filtered spaces*
- **Author(s)**: Ruoxi Chen, Qingguo Li, Longchun Wang
- **Copyright**: Copyright © 2026 Ruoxi Chen, Qingguo Li, Longchun Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21578 (`arXiv:2610.21578v1`, staged TeX source `PF-well-filtered_spaces.tex`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_21578.lean`, `Papers/arxiv_2610_21578/*.lean`, and reusable domain-topology modules in `PaperLib/Topology/DomainTopology/`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all definitions, lemmas, propositions, theorems, corollaries, examples, and remarks of Chen, Li, and Wang (`arXiv:2610.21578v1`, `PF-well-filtered_spaces.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses:

1. **Open Well-Filteredness of Smyth Power Spaces and the Hofmann–Lawson Space (Section 3, Lemma 3.1 & Theorem 3.2)**:
   - We prove that whenever every compact saturated subset of a topological space $X$ has empty interior, its Smyth power space $Q(X)$ (the upper Vietoris space of nonempty compact saturated subsets) is open well-filtered (`isOpenWellFilteredSpace_smythPowerSpace_of_empty_interior`).
   - Using a Vitali-coset construction of a dense subset $A \subseteq [0,1)$ whose intersection with every nonempty open subset of $[0,1)$ is non-Borel (`hofmannLawsonDenseSet`), we construct the Hofmann–Lawson space $E \subseteq [0,1] \times [0,1)_{\sigma}^{\mathrm{op}}$, prove that every compact subset of $E$ has empty interior (`isEmpty_interior_of_isCompact_hofmannLawson`), and establish Theorem 3.2: $E$ is not open well-filtered (`not_isOpenWellFilteredSpace_hofmannLawson`), whereas $Q(E)$ is open well-filtered (`isOpenWellFilteredSpace_smythPowerSpace_hofmannLawson`).
2. **$PF$-Well-Filtered and $PF$-Sober Spaces on Locally Compact and Rudin Spaces (Section 3, Lemma 3.3 – Remark 3.9)**:
   - We establish compact saturated interpolation in locally compact spaces (`exists_smythPowerSpace_between_of_isCompact_subset_isOpen`, Lemma 3.3) and deduce that $PF$-well-filteredness and $PF$-sobriety coincide on locally compact spaces (`isPFWellFilteredSpace_iff_isPFSoberSpace_of_locallyCompactSpace`, Theorem 3.4).
   - Using Topological Rudin's Lemma on $Q(X)$ (`topological_rudin_lemma`, Lemma 3.5), we prove the Dedekind–MacNeille cut characterizations of $PF$-well-filteredness via Rudin closed sets $RD(X)$ (`isPFWellFilteredSpace_iff_forall_rudinClosed_cut`, Proposition 3.6) and of $PF$-sobriety via irreducible closed sets $Irr_C(X)$ (`isPFSoberSpace_iff_forall_irreducibleClosed_cut`, Proposition 3.7), conclude that $PF$-well-filteredness and $PF$-sobriety coincide on Rudin spaces (`isPFWellFilteredSpace_iff_isPFSoberSpace_of_isRudinSpace`, Theorem 3.8), and verify that every locally compact $T_0$ space is a Rudin space (`isRudinSpace_of_locallyCompactSpace`, Remark 3.9).
3. **Isbell Function Spaces (Section 4, Definition 4.1 – Example 4.6)**:
   - For the function space $[X,Y]$ equipped with the Isbell topology (`IsbellFunctionSpace`), we prove continuity of constant embeddings and evaluation maps (`continuous_constIsbell`, Lemma 4.2; `continuous_evalIsbell`, Lemma 4.3) and deduce that if $X$ is nonempty $T_0$, $Y$ is $T_0$, and $[X,Y]$ is $PF$-well-filtered (respectively $PF$-sober), then $Y$ is $PF$-well-filtered (respectively $PF$-sober) (`isPFWellFilteredSpace_of_isPFWellFilteredSpace_isbell`, Theorem 4.4; `isPFSoberSpace_of_isPFSoberSpace_isbell`, Theorem 4.5).
   - For $X = \{a,b\}$ discrete (hence core-compact) and $Y = \mathbb{N}$ endowed with the Alexandroff topology under the usual order (which is $PF$-sober), we construct an explicit homeomorphism $[X,Y] \simeq_t Y \times Y$ (`homeomorph_isbellBoolAlexandroffNat_prod`) and prove that $[X,Y]$ is neither $PF$-well-filtered nor $PF$-sober (`not_isPFWellFilteredSpace_isbellBoolAlexandroffNat`, `not_isPFSoberSpace_isbellBoolAlexandroffNat`, Example 4.6).
4. **Reflective Hulls in $\mathbf{TOP}_0$ (Section 5, Definition 5.1 – Corollary 5.4)**:
   - Formalizing reflective subcategories and reflective hulls in $\mathbf{TOP}_0$ (`IsReflectiveSubcategory`, `reflectiveHull`, `exists_reflectiveHull_of_exists_not_t1Space`, Definition 5.1 & Lemma 5.2), we embed every $T_0$ space $X$ into $Y = I^{\mathcal{O}(X)}$ where $I = [0,1]$ carries the Scott topology, prove via a three-case Dedekind–MacNeille cut argument that every punctured space $A_p = Y \setminus \{p\}$ is $PF$-sober (`isPFSoberSpace_puncturedScottCube`), and conclude that the reflective hulls of $\mathbf{PFSOB}$ and $\mathbf{PFWF}$ in $\mathbf{TOP}_0$ are both $\mathbf{TOP}_0$ (`reflectiveHull_pfSober_eq_top`, Theorem 5.3; `reflectiveHull_pfWellFiltered_eq_top`, Corollary 5.4).

## Module Structure & Source Correspondence

| Module | Source Location (`PF-well-filtered_spaces.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_21578/HofmannLawson.lean` | §2 (line 158), §3 Lemma 3.1 & Theorem 3.2 (lines 164–206) | `isOpenWellFilteredSpace_smythPowerSpace_of_empty_interior`, `hofmannLawsonDenseSet`, `HofmannLawsonSpace`, `opensOrderIso_hofmannLawson`, `isEmpty_interior_of_isCompact_hofmannLawson`, `not_isOpenWellFilteredSpace_hofmannLawson`, `isOpenWellFilteredSpace_smythPowerSpace_hofmannLawson` |
| `Papers/arxiv_2610_21578/PFSpaces.lean` | §2 (lines 152–156), §3 Lemma 3.3 – Remark 3.9 (lines 208–278) | `IsSpecializationCut`, `rudinClosedSets`, `irreducibleClosedSets`, `exists_smythPowerSpace_between_of_isCompact_subset_isOpen`, `isPFWellFilteredSpace_iff_isPFSoberSpace_of_locallyCompactSpace`, `topological_rudin_lemma`, `isPFWellFilteredSpace_iff_forall_rudinClosed_cut`, `isPFSoberSpace_iff_forall_irreducibleClosed_cut`, `isPFWellFilteredSpace_iff_isPFSoberSpace_of_isRudinSpace`, `isRudinSpace_of_locallyCompactSpace` |
| `Papers/arxiv_2610_21578/IsbellFunctionSpace.lean` | §4 Definition 4.1 – Example 4.6 (lines 284–381) | `IsbellFunctionSpace`, `continuous_constIsbell`, `continuous_evalIsbell`, `isPFWellFilteredSpace_of_isPFWellFilteredSpace_isbell`, `isPFSoberSpace_of_isPFSoberSpace_isbell`, `homeomorph_isbellBoolAlexandroffNat_prod`, `not_isPFWellFilteredSpace_isbellBoolAlexandroffNat`, `not_isPFSoberSpace_isbellBoolAlexandroffNat` |
| `Papers/arxiv_2610_21578/ReflectiveHull.lean` | §5 Definition 5.1 – Corollary 5.4 (lines 388–436) | `PFWFCat`, `PFSobCat`, `IsReflectiveSubcategory`, `reflectiveHull`, `exists_reflectiveHull_of_exists_not_t1Space`, `isPFSoberSpace_puncturedScottCube`, `reflectiveHull_pfSober_eq_top`, `reflectiveHull_pfWellFiltered_eq_top` |
| `Papers/arxiv_2610_21578.lean` | Paper umbrella | Re-exports all modules above |
