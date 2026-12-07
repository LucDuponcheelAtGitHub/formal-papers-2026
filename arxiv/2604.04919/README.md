# Categorical Perspectives on Chemical Reaction Networks (`arXiv:2604.04919v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Categorical Perspectives on Chemical Reaction Networks*
- **Author(s)**: Justin Curry, Mauricio Montes
- **Copyright**: Copyright © 2026 Justin Curry, Mauricio Montes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04919 (`arXiv:2604.04919v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This Lean 4 formalization covers every compiled definition, construction, proposition, theorem,
corollary, and worked example of `cat_crn.tex` (`arXiv:2604.04919v1`),
verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
using canonical types and constructions from Mathlib and `TauCeti` (notably
`TauCeti.Analysis.InnerProductSpace.MoorePenrose` for Moore–Penrose pseudoinverses and
`EuclideanSpace ℝ` for Euclidean $L^2$ block splittings).

Where literal statements in `cat_crn.tex` omit side conditions (documented below under
`## Formalization Notes`), the formalization provides explicit counterexamples alongside repaired,
mathematically equivalent or sharp versions proving every downstream theorem and worked example.

## Module Map

- `Papers/arxiv_2604_04919.lean`: Root export importing all twelve modules below.
- `Papers/arxiv_2604_04919/Category.lean`: Chapter 2 (`defn:CRN`, `emptyCRN`, `defn:CRN-morphism`,
  `prop:CRN-pointed-category`, directed-graph / digon-functor comparison, and `ex:1`).
- `Papers/arxiv_2604_04919/Homology.lean`: Chapter 3 (`defn:quiver-rep-category`, `prop:quiver`,
  `prop:homology`, functorial homology on CRNs) and Chapter 4 steady-state kernel identification
  `steadyStateEquivH1`.
- `Papers/arxiv_2604_04919/SchurComplement.lean`: Section 4.1 (`prop:Schur`), block linear
  operators, invertible and singular generalized Schur complements, unitriangular block
  diagonalization, biproduct decompositions in `Arrow (ModuleCat ℝ)`, and Moore–Penrose
  specialization.
- `Papers/arxiv_2604_04919/SchurKernelCokernel.lean`: Product and quotient linear equivalences on
  kernels and cokernels of block linear operators under block-compatibility hypotheses.
- `Papers/arxiv_2604_04919/Subnetwork.lean`: Subnetworks `CRN.Subnetwork`, output-completeness,
  internal/external Euclidean chain-space block decompositions, strict `CRN.IsReductionMorphism`,
  and net-stoichiometric `CRN.StoichReductionMorphism`.
- `Papers/arxiv_2604_04919/Reduction.lean`: Buffering index `bufferingIndex`, Schur-reduced CRN
  `schurReducedCRN`, repaired categorical Schur decomposition `catSchur_decomposition`, Hirono
  homology reduction `hirono_homology_reduction`, the surjective-$a_{11}$ characterization
  `bufferingIndex_eq_zero_iff_of_surjective_block₁₁`, and the surjective-regime equivalence
  `bufferingIndex_eq_zero_iff_ker_le_of_surjective`.
- `Papers/arxiv_2604_04919/ReductionChainExample.lean`: Chapter 4 Example (cf. Example 5 of
  Hirono et al. 2021), verifying basepoint and external-rewiring subtleties, constructing both
  the repaired self-loop strict reduction and net-stoichiometric reduction morphisms, and
  witnessing external degenerate reactions via `exists_isReductionMorphism_with_degenerate_ext`.
- `Papers/arxiv_2604_04919/BufferingCounterexample.lean`: Explicit monomolecular counterexample
  (`bufferingCounterexampleCRN`) showing why block compatibility / surjectivity hypotheses are
  needed in `thm:reduction` and `thm:Cat_Schur`.
- `Papers/arxiv_2604_04919/Reconstruction.lean`: Object-level matrix reconstruction
  `CRN.ofStoichMatrix`, catalyst-free characterization `CRN.IsCatalystFree`, basis pushforwards,
  and the based arrow category `BasedArrow` ($[\mathbf{A}_2, \mathbf{Vect}]_R$).
- `Papers/arxiv_2604_04919/StoichAdjunction.lean`: Counterexamples to unrestricted strict `CRN`
  functoriality and adjunction of `Recon`, alongside repaired net-stoichiometric adjunctions
  `stoichReconAdjunction` and `stoichBasedSetAdjunction`.
- `Papers/arxiv_2604_04919/StrictReconAdjunction.lean`: Necessary and sufficient sign-disjointness
  criterion `BasedArrow.Hom.exists_crnHom_reconCRN_iff_isSignDisjoint`, strict species-injective
  reconstruction functor `injReconFunctor`, and strict adjunction `stoichInjReconAdjunction`.
- `Papers/arxiv_2604_04919/HironoReductionExample.lean`: Section 4.1 Example `ex:2` (cf. Fig. 2 of
  Hirono et al. 2021), computing the $2 \times 4$ Schur complement, rewired external reactions,
  categorical decomposition, homology quotient isomorphisms, and the nontrivial-cokernel witness
  `exists_nontrivial_coker_hirono_homology_reduction`.

## Formalization Notes

Source checked: `cat_crn.tex` (`arXiv:2604.04919v1`). Every
counterexample and sharpened statement below is formalized under standard Lean axioms.

### 1. Reduction morphism basepoint image and external target rewiring (`cat_crn.tex:380–486`, `arXiv:2604.04919v1`)

- **Compiled statement**: In Definition "Reduction Morphism" (`cat_crn.tex:380–394`), a CRN
  morphism $\phi : \Gamma \to \Gamma'$ associated to a subnetwork $\gamma$ is required to satisfy
  $\phi_0(s(e)) = \phi_0(t(e))$ for $e \in E_\gamma$, bijectivity of $\phi_1$ on
  $E \setminus E_\gamma$, and $\phi_0(s(e)) = s(e)$, $\phi_0(t(e)) = t(e)$ for every
  $e \in E \setminus E_\gamma$. In the ensuing Example (`cat_crn.tex:395–486`, cf. Example 5 of
  Hirono et al. 2021) for $\varnothing \xrightarrow{e_1} v_1 \xrightarrow{e_2} v_2
  \xrightarrow{e_3} \varnothing$ with $\gamma = (\{v_1\}, \{e_2\})$, the modified network
  $\Gamma'$ is specified with $(V', E') = (\{v'_2\}, \{e'_1, e'_3\})$ and $\phi_0(v_1) =
  \phi_0(v_2) = v'_2$, while the second diagram draws a red self-loop at $v'_2$ labeled
  $\phi_1(e_2) = e_*$.
- **Discrepancy**:
  1. By Definition `defn:CRN` (`cat_crn.tex:115`), $s'(e_*) = t'(e_*) = 0 \in \mathbb{R}^{V'}$,
     whereas $\phi_0(s(e_2)) = \delta_{v'_2} \neq 0$, so sending $e_2 \mapsto e_*$ cannot commute
     with $s$ and $t$ separately (`Papers.arxiv_2604_04919.example4_2_no_basepoint_crnHom`,
     `Papers.arxiv_2604_04919.example4_2_no_crnHom_with_speciesMap` in
     `ReductionChainExample.lean`).
  2. External reaction $e_1 \in E \setminus E_\gamma$ has target $t(e_1) = \delta_{v_1}$ supported
     in $V_\gamma$, which $\phi_0$ rewires to $\delta_{v'_2} \neq t(e_1)$
     (`Papers.arxiv_2604_04919.example4_2_external_target_rewired`).
- **Repairs formalized**:
  - `CRN.IsReductionMorphism` (`Subnetwork.lean`): restricts the external identity condition
    $\phi_0(x) = x$ (via an inclusion $V' \hookrightarrow V \setminus V_\gamma$) to vectors $x$
    supported outside $V_\gamma$, and requires $\phi_1$ to map $E \setminus E_\gamma$ bijectively
    onto an external reaction subset $E'_{\mathrm{ext}} \subseteq E'$ disjoint from
    $\phi_1(E_\gamma)$ (with $E' \setminus E'_{\mathrm{ext}} \subseteq \phi_1(E_\gamma)$,
    accommodating both degenerate external reactions as witnessed by
    `exists_isReductionMorphism_with_degenerate_ext` and adjoining a non-basepoint self-loop at
    $v'_2$ for $e_2$ as in `example4_2SelfLoopHom`,
    `isReductionMorphism_example4_2SelfLoopHom` in `ReductionChainExample.lean`).
  - `CRN.StoichReductionMorphism` (`Subnetwork.lean`): relaxes separate preservation of $s$ and
    $t$ to preservation of net stoichiometry $t - s$, allowing $e_2 \mapsto e_*$ into the loop-free
    reduced CRN (`example4_2StoichReductionMorphism`) and into `schurReducedCRN` generally
    (`schurStoichReductionMorphism` in `Reduction.lean`).

### 2. Omitted block-compatibility / surjectivity conditions in `thm:reduction` and `thm:Cat_Schur` (`cat_crn.tex:508–522, 643–649`, `arXiv:2604.04919v1`)

- **Compiled statement**: `thm:reduction` (`cat_crn.tex:508–522`, cf. Theorem 4 of Hirono et al.
  2021) and `thm:Cat_Schur` (`cat_crn.tex:643–649`) assume only that $\gamma \subseteq \Gamma$ is
  an output-complete subnetwork ($s(e)(v) = 0$ for $e \in E \setminus E_\gamma$, $v \in V_\gamma$)
  with vanishing buffering index $\lambda(\gamma) = 0$, and conclude that $\mathrm{Stoich}(\Gamma)$
  decomposes as $a_{11} \oplus \sigma$, $\mathrm{Stoich}(\Gamma') \cong \sigma$, and
  $\ker S / \ker S_\gamma \cong \ker S'$, $\mathrm{coker}\, S / \mathrm{coker}\, S_\gamma \cong
  \mathrm{coker}\, S'$.
- **Discrepancy**: Output-completeness and $\lambda(\gamma) = 0$ do not by themselves imply the
  Schur-complement compatibility conditions $\ker(a_{11}) \le \ker(a_{21})$ and
  $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$ of `prop:Schur` (`cat_crn.tex:549–554`).
  In `BufferingCounterexample.lean`, the 3-species, 3-reaction monomolecular CRN
  `bufferingCounterexampleCRN` ($e_0 : v_0 \to v_2$, $e_1 : \varnothing \to v_0$,
  $e_2 : \varnothing \to v_1$; no degenerate non-basepoint reactions; invertible stoichiometry
  matrix with $\det S = 1$) with subnetwork $\gamma = (\{v_0, v_1\}, \{e_0, e_1\})$ is
  output-complete (`isOutputComplete_bufferingCounterexampleSubnetwork`) and satisfies
  $\lambda(\gamma) = 0$ (`bufferingCounterexample_bufferingIndex_eq_zero`), yet violates both
  compatibility inclusions (`bufferingCounterexample_not_ker_le`,
  `bufferingCounterexample_not_range_le`), has $\sigma = 0$ with $\dim\ker\sigma = 1$ and
  $\dim\mathrm{coker}\,\sigma = 1$, and refutes both the categorical direct-sum isomorphism and
  the kernel/cokernel quotient isomorphisms for every submodule
  (`Papers.arxiv_2604_04919.bufferingCounterexample_isEmpty_stoichArrowIso`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_isEmpty_kerQuotEquiv`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_isEmpty_cokerQuotEquiv`).
- **Repairs formalized** (`Reduction.lean`):
  - Under the block-compatibility hypotheses $\ker(a_{11}) \le \ker(a_{21})$ and
    $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$, both `catSchur_decomposition` and
    `hirono_homology_reduction` hold without further restriction.
  - When $a_{11}$ alone is surjective, $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$ and
    $\lambda(\gamma) \ge 0$ hold automatically, and
    $\lambda(\gamma) = 0 \iff \ker(a_{11}) \le \ker(a_{21}) \land P_\gamma(\ker S_\Gamma^{\mathsf{T}}) = 0$
    (`bufferingIndex_eq_zero_iff_of_surjective_block₁₁`), yielding
    `catSchur_of_surjective_of_bufferingIndex_eq_zero` and
    `hirono_homology_reduction_of_surjective_of_bufferingIndex_eq_zero` without assuming
    surjectivity of $S_\Gamma$ (thus accommodating CRNs with nontrivial conserved moieties
    $\mathrm{coker}\, S_\Gamma \cong \mathrm{coker}\, S_{\Gamma'} \neq 0$, as witnessed by
    `exists_nontrivial_coker_hirono_homology_reduction` in `HironoReductionExample.lean`). When in
    addition $P_\gamma(\ker S_\Gamma^{\mathsf{T}}) = 0$ or $S_\Gamma$ is surjective (the regime
    covering both `example4_2CRN` and `hironoEx2CRN`),
    $\lambda(\gamma) = 0 \iff \ker(a_{11}) \le \ker(a_{21})$
    (`bufferingIndex_eq_zero_iff_ker_le_of_projectedCoker_eq_bot`,
    `bufferingIndex_eq_zero_iff_ker_le_of_surjective`).

### 3. Functoriality of `Recon` and hypotheses for `Stoich ⊣ Recon` (`cat_crn.tex:655–782`, `arXiv:2604.04919v1`)

- **Compiled statement**: In `cat_crn.tex:655–718`, morphisms $(\alpha, \beta)$ in
  $[\mathbf{A}_2, \mathbf{Vect}]_R$ are natural transformations induced by basis pushforwards
  $\alpha = (\phi_1)_*$, $\beta = (\phi_0)_*$, and `Recon` is defined on objects by
  $s_A = S_{A^-}$, $t_A = S_{A^+}$ and on morphisms by $\mathrm{Recon}(\alpha, \beta) =
  (\phi_1, \phi_0)$, claiming $\beta A = A' \alpha$ implies compatibility with $s_A, t_A$ separately
  and yields an adjunction $\mathrm{Stoich} \dashv \mathrm{Recon}$ between `CRN` and
  $[\mathbf{A}_2, \mathbf{Vect}]_R$ (`cat_crn.tex:722–782`).
- **Discrepancies**:
  1. Pointedness of $\phi_1$: `cat_crn.tex:659, 680` writes set maps $\phi_1$, whereas
     `cat_crn.tex:739` and Definition `defn:CRN-morphism` require pointed reaction maps preserving
     the zero reaction $e_*$.
  2. Non-injective species pushforwards need not commute with positive and negative parts $S_{A^+},
     S_{A^-}$ individually because opposite-signed columns can cancel under summation
     (`Papers.arxiv_2604_04919.recon_morphism_not_strict_crnHom` in `StoichAdjunction.lean`).
  3. On the `CRN` side, a degenerate reaction $v_0 \to v_0$ has $S_\Gamma = 0$ even though
     $s(e) = t(e) = 1$, forcing $\varphi_0 = 0$ into $\mathrm{Recon}(0)$
     (`Papers.arxiv_2604_04919.degenerateReactionCRN_no_pushforward_crnHom_to_recon`), and linear
     species maps in `CRN` need not arise from species set maps
     (`Papers.arxiv_2604_04919.exists_non_pushforward_crnHom`).
- **Repairs formalized**:
  - **Net-stoichiometric adjunctions** (`StoichAdjunction.lean`): passing from strict `CRN.Hom`s to
    net-stoichiometric morphisms preserving $t - s$ yields exact categorical adjunctions
    `stoichReconAdjunction : stoichReactionBasedFunctor ⊣ reconStoichCRNFunctor` and
    `stoichBasedSetAdjunction : stoichBasedSetFunctor ⊣ reconBasedSetFunctor` on all of
    `BasedArrow` ($[\mathbf{A}_2, \mathbf{Vect}]_R$).
  - **Strict `CRN.Hom` criterion and species-injective adjunction** (`StrictReconAdjunction.lean`):
    a morphism $f$ in `BasedArrow` induces a strict `CRN.Hom` `A.reconCRN ⟶ A'.reconCRN` if and
    only if $f$ is sign-disjoint (`BasedArrow.Hom.exists_crnHom_reconCRN_iff_isSignDisjoint`),
    which holds automatically whenever $f_0$ is injective (`isSignDisjoint_of_injective`),
    giving a strict functor `injReconFunctor : InjBasedArrow ⥤ CRN`, a strict adjunction
    `stoichInjReconAdjunction` on finite-species catalyst-free CRNs with species-injective
    morphisms, and the natural Hom-equivalence `signDisjointHomEquiv`.
