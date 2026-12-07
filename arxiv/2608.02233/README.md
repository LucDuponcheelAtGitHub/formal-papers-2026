# The Fréchet derivative is in the first Baire class

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Eva Kopecká** and **Luděk Zajíček**, *"The Fréchet derivative is in the
first Baire class"*, `arXiv:2608.02233v1` (https://arxiv.org/abs/2608.02233).

## Source & Attribution

- **Title**: *The Fréchet derivative is in the first Baire class*
- **Authors / Creators**: Eva Kopecká and Luděk Zajíček
- **Copyright**: Copyright © 2026 Eva Kopecká and Luděk Zajíček (retained under the Creative
  Commons Attribution 4.0 International license)
- **Source**: `arXiv:2608.02233v1` (submitted 2026-08-03), https://arxiv.org/abs/2608.02233
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed without warranties of any kind, as set
  forth in the disclaimer of warranties and limitation of liability in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv-2608.02233*` and the
  accompanying `README.md` files are an AI-generated formalization adapted (with
  formalization modifications) from the `arXiv:2608.02233v1` preprint.
- **Non-Endorsement Notice**: Nothing in this formalization implies any endorsement by the original
  authors or licensors.

## Mathematical Scope

Every definition, lemma, proposition, fact, and theorem in `arXiv:2608.02233v1` (`FrechB1.tex`) is
formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no imported megatheorems and no conditional or open-conjecture hypotheses:

1. **General Fréchet differentiability on open subsets of normed spaces (Theorem 3.1)**: For any
   real normed linear spaces $X$ and $Y$, any open set $G \subseteq X$, and any (not necessarily
   continuous) map $f : X \to Y$, let $D \subseteq G$ be the set of points $x \in G$ at which $f$
   is Fréchet differentiable within $G$. Then the Fréchet derivative map
   $f' : D \to (X \to_L[\mathbb{R}] Y)$ belongs to the first Baire class (`IsBaireClassOne`), i.e.,
   it is a pointwise limit on $D$ of continuous operator-valued maps. Because completeness of the
   codomain $Y$ is not needed in any step of the proof, the formalization proves the theorem for all
   real normed spaces $X$ and $Y$, specializing immediately to Banach codomains $Y$.
2. **Banach-space full-domain proof via Baire category and Stegall's criterion (Theorem 2.1 &
   Proposition 2.2)**: Section 2's alternative short proof of the Matoušková--Stegall theorem (when
   $X$ is a Banach space and $f$ is Fréchet differentiable throughout $G$) is also formalized in
   full via complete metrizability of open subsets of Banach spaces, the Baire category theorem on
   closed subsets $C \subseteq G$, and Stegall's closed-set small-oscillation criterion.
3. **Reusable topological pillars (`PaperLib.Topology.Baire`)**: Stone's $\sigma$-discrete open
   refinement theorem, Hansell's $F_\sigma$ and $G_\delta$ union theorems for discrete and
   $\sigma$-discrete families, Montgomery's $\sigma$-discrete $F_\sigma$ shell refinement, Hansell
   function bases, the Rolewicz--Stegall uniform limit theorem for Baire class one maps into real
   seminormed spaces, the Fosgerau--Rogers--Hansell characterization, and Stegall's closed-set
   small-oscillation criterion are proved from first principles in
   `PaperLib.Topology.Baire.SigmaDiscreteFamily` and
   `PaperLib.Topology.Baire.SigmaDiscreteMap`.
4. **Infinite-dimensional incomplete-domain witness**: `GeneralCase.lean` constructs an explicit map
   `FrechetBaireOne.witnessMap` from the infinite-dimensional incomplete real normed space
   $\ell_2^f$ (`TauCeti.finiteSupportL2 ℝ`) into the infinite-dimensional Banach space $\ell^2$
   (`lp (fun _ : ℕ ↦ ℝ) 2`) on the open unit ball $G = B(0, 1)$, proving simultaneously that $G$ is
   nonempty, open, and proper, that $D$ is nonempty and strictly contained in $G$
   ($\emptyset \neq D \subsetneq G$), and that $f' : D \to (X \to_L[\mathbb{R}] Y)$ is discontinuous
   at $0 \in D$ while belonging to the first Baire class.

## Section-to-Module Mapping

| Paper Section (`arXiv:2608.02233v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: *Basic lemma* (Lemma 1.1, Equations (1.1)–(1.4), Lemma 1.2) | `Papers/arxiv_2608_02233/BasicLemma.lean` | `FrechetBaireOne.norm_sub_linear_le_three_mul`, `FrechetBaireOne.differentiabilitySet`, `FrechetBaireOne.approxDiffSet`, `FrechetBaireOne.differentiabilitySet_eq_iUnion_approxDiffSet`, `FrechetBaireOne.approxDiffSet_mono`, `FrechetBaireOne.norm_fderivWithin_sub_le_of_mem_approxDiffSet`, `FrechetBaireOne.ediam_image_fderivWithin_le_of_isOpen` |
| Section 2: *The case where $X$ is a Banach space and $D = G$* (Theorem 2.1, Proposition 2.2) | `Papers/arxiv_2608_02233/BanachCase.lean` & `PaperLib/Topology/Baire/SigmaDiscreteMap.lean` | `isBaireClassOne_of_forall_isClosed_exists_isOpen_ediam_lt`, `FrechetBaireOne.exists_isOpen_ediam_image_fderiv_lt_of_differentiableOn`, `FrechetBaireOne.isBaireClassOne_fderiv_of_differentiableOn`, `FrechetBaireOne.isBaireClassOne_fderivWithin_of_differentiableOn` |
| Section 3: *The general case* (Theorem 3.1, Facts 3.2–3.4, Lemma 3.5, intended-domain witness) | `Papers/arxiv_2608_02233/GeneralCase.lean`, `PaperLib/Topology/Baire/SigmaDiscreteFamily.lean`, & `PaperLib/Topology/Baire/SigmaDiscreteMap.lean` | `TopologicalSpace.IsDiscreteSetFamily.isGδ_sUnion`, `TopologicalSpace.IsSigmaDiscreteSetFamily.isBoldfaceSigma0_two_sUnion`, `TopologicalSpace.exists_isSigmaDiscreteSetFamily_isOpen_ediam_lt`, `Descriptive.IsBaireOne.isBaireClassOne_of_isSigmaDiscreteMap`, `IsBaireClassOne.of_tendstoUniformly`, `FrechetBaireOne.exists_isSigmaDiscreteSetFamily_partition_differentiabilitySet`, `FrechetBaireOne.isBaireClassOne_fderivWithin_differentiabilitySet`, `FrechetBaireOne.isBaireClassOne_fderiv_on_isOpen`, `FrechetBaireOne.isBaireClassOne_fderiv`, `FrechetBaireOne.exists_incomplete_infiniteDim_witness` |
| Paper Umbrella | `Papers/arxiv_2608_02233.lean` | Re-exports `BasicLemma`, `BanachCase`, and `GeneralCase` |

## Verification

Build and verify from the repository root with scoped targets:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_02233'
lake exe module-system PaperLib Papers
```
