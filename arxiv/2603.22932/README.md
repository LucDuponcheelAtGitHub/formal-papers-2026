# On modules over a Hopf brace

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2603.22932v1` (*On modules over a Hopf brace*), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On modules over a Hopf brace*
- **Author(s)**: Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo
- **Copyright**: Copyright © 2026 Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.22932 (`arXiv:2603.22932v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

All definitions, examples, remarks, lemmas, theorems, and corollaries of `arXiv:2603.22932v1` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers in full non-strict braided monoidal generality where braiding suffices (Sections 2–4 characterizations, `BraceMod`, `BraceAct`, `H₁ ♯ H₂`, and Zhu's characterization) and in full non-strict symmetric monoidal generality where symmetry is required (`Γ'_{H₁}` cocommutativity-class coalgebra criterion, opposite Hopf braces, the monoidal category `{}_ℍ Mod^{cc}`, and profinite Doi--Hopf duality), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved hypotheses:

- **`Papers/arxiv_2603_22932.lean`**: Top-level module re-exporting all nine paper submodules.
- **`Papers/arxiv_2603_22932/Defs.lean`**: Pre-brace operations `Γ` and `Γ'`, Hopf braces `ℍ = (H₁, H₂)`, categories `HopfBrace C` (`HBr`) and `CocommHopfBrace C` (`cocHBr`), and trivial Hopf braces.
- **`Papers/arxiv_2603_22932/GammaAction.lean`**: Equality of units `η₁ = η₂`, left `H₂`-module algebra `(H₁, Γ_{H₁})`, Hopf brace characterization via `Γ_{H₁}`, and the cocommutativity-class coalgebra-morphism criterion for `Γ_{H₁}`.
- **`Papers/arxiv_2603_22932/GammaPrimeAction.lean`**: Dual action `Γ'_{H₁}`, Hopf brace characterization via `Γ'_{H₁}` (`Theorem 2.22`), left `H₂`-module algebra `(H₁, Γ'_{H₁})`, and the symmetric-monoidal cocommutativity-class coalgebra-morphism criterion for `Γ'_{H₁}`.
- **`Papers/arxiv_2603_22932/SkewBraceHopf.lean`**: Hopf braces in `Type u` as skew left braces and Rump braces (`Example 2.18`), linearized group-algebra Hopf braces `K[𝔾]` (`Example 2.19`), opposite Hopf braces `HopfBrace.mopSelf`, and Sweedler's 4-dimensional non-cocommutative Hopf brace `sweedlerHopfBrace`.
- **`Papers/arxiv_2603_22932/BraceModules.lean`**: Left `ℍ`-modules (`{}_ℍ Mod`), equivalent `Γ'_{H₁}` formulation, regular and trivial-brace examples, category of left `ℍ`-actions (`{}_ℍ Ac`), strict isomorphism `{}_ℍ Ac ≅ {}_ℍ Mod`, and full faithful embedding of `{}_{H₂} Mod` into `{}_ℍ Mod` (`Example 3.5`).
- **`Papers/arxiv_2603_22932/MonoidalCocomm.lean`**: Full subcategory `{}_ℍ Mod^{cc}` of `ℍ`-modules whose `Γ_M` action lies in the cocommutativity class of `H₂`, coincidence `{}_ℍ Mod^{cc} = {}_ℍ Mod` for cocommutative Hopf braces, and the monoidal category structure on `{}_ℍ Mod^{cc}` (`Theorem 3.7`).
- **`Papers/arxiv_2603_22932/SmashEquivalence.lean`**: Equivalence between left `ℍ`-modules and left `H₁ # H₂`-modules (`Theorem 3.8`), functors `F` and `G`, strict category isomorphism `{}_ℍ Mod ≅ {}_{H₁ # H₂} Mod` (`Theorem 3.11`), profinite Doi--Hopf corollary `{}_ℍ Mod ≅ {}_{H₁ # H₂} Mod ≅ {}_{H₁} M^{H₂^*}` (`Corollary 3.12`), and smash Hopf algebra structure when `(H₁, Γ'_{H₁})` lies in the cocommutativity class of `H₂`.
- **`Papers/arxiv_2603_22932/ZhuModules.lean`**: Modules over `ℍ` in Zhu's sense (`{}_ℍ Mod^Z`), direct proof of `[ZHU, Lemma 3.2]`, characterization via `Γ_M` belonging to the cocommutativity class of `H₂` (`Theorem 4.2`), corollaries `{}_ℍ Mod^Z = {}_ℍ Mod^{cc}`, regular-module criterion, cocommutative collapse `{}_ℍ Mod^Z = {}_ℍ Mod` (`Corollaries 4.3–4.5`), monoidal structure on `{}_ℍ Mod^Z`, and strict separation `{}_ℍ Mod^Z ⊊ {}_ℍ Mod` on `sweedlerHopfBrace ℚ`.
- **`Papers/arxiv_2603_22932/SkewBraceExamples.lean`**: Concrete instantiations of `Example 3.5` (Rump brace module embeddings) and `Example 3.13` in `Type u` (`{}_{(G, +, *)} Mod ≅ {}_{G_+ ⋊ G_*} Mod`) and `ModuleCat.{u} R` (`{}_{K[𝔾]} Mod ≅ {}_{K[G_⋅] # K[G_∘]} Mod ≅ {}_{K[G_⋅ ⋊ G_∘]} Mod` and finite-group Doi--Hopf chain), with concrete nontrivial finite witnesses.
