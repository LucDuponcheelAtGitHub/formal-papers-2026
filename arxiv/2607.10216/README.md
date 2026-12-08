# Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Garett Cunningham, Daniel Zach, and Stefan Friedl, *Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean* (`arXiv:2607.10216v1`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.

All declarations live inside `namespace Papers.arxiv_2607_10216` and are built directly on Mathlib's `PreAbstractSimplicialComplex`, `Geometry.SimplicialComplex`, `SimpleGraph`, and `Graph`, TauCeti's `SimplicialMap`, `simplex`, `simplexBoundary`, `link`, `closedStar`, `deletion`, `join`, and `stellarSubdivision`, and PaperLib's `PreAbstractSimplicialComplex.vertices` ([`Contiguity`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/Contiguity.lean)) and `PreAbstractSimplicialComplex.oneSkeleton` ([`CliqueComplex`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/CliqueComplex.lean)). Three printed statement discrepancies in `main.tex` (lines 531, 538, and 677) are formally refuted by counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2607_10216/ErrataCounterexamples.lean) and formalized in sharp repaired form in [`JoinsAndCones.lean`](Papers/arxiv_2607_10216/JoinsAndCones.lean) and [`StellarEquivalence.lean`](Papers/arxiv_2607_10216/StellarEquivalence.lean), alongside explicit domain and finiteness conditions documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean*
- **Author(s)**: Garett Cunningham, Daniel Zach, Stefan Friedl
- **Copyright**: Copyright © 2026 Garett Cunningham, Daniel Zach, Stefan Friedl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10216 (`arXiv:2607.10216v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

The formalization is organized into six standalone modules under [`Papers/arxiv_2607_10216/`](Papers/arxiv_2607_10216/):

| Module | Scope & Key Declarations |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2607_10216/Defs.lean) | Section 2 & 2.1 foundations: `vertices_eq` and `vertices_setOf` for PaperLib's `PreAbstractSimplicialComplex.vertices`, geometric/abstract conversions (`ofGeometric`, `ofAbstract`, round-trip identities), 1-skeleton multigraph `graphOfAbstract` linked to PaperLib's `PreAbstractSimplicialComplex.oneSkeleton` (`adj_graphOfAbstract_iff_oneSkeleton_adj`), integer-valued `faceDim` and `dim`, `IsSimplicialIso`, bundled `SimplicialIso`, the non-injective monus isomorphism (`monusSimplicialIso`, `not_injective_monusSimplicialIso`), and `SimplicialCoe` (`simplicialCoe_union`). |
| [`Subcomplexes.lean`](Papers/arxiv_2607_10216/Subcomplexes.lean) | Section 2.2 operations: `linkSimplicialIso`, `link_simplicialUnion`, `link_simplicialInter`, `link_simplicialCoe_image`, `link_of_face_complement`, `faceBoundary_mem_iff_subset`, `faceBoundary_subface_subcomplex`, `faceBoundarySimplicialIso`, `faceBoundary_simplicialCoe_image`, `starSimplicialIso`, `starComplementSimplicialIso`, `starComplement_simplicialCoe_image`. |
| [`JoinsAndCones.lean`](Papers/arxiv_2607_10216/JoinsAndCones.lean) | Tagged disjoint unions (`faceDisjointUnion`), `simplicialJoin` (bridged to TauCeti's sum-type join via `simplicialJoin_eq_map_join` and `simplicialJoinIsoTauCetiJoin`), associativity (`simplicialJoinAssoc`), commutativity (`simplicialJoinComm`), `simplicialJoinSimplicialIso`, `⊥` identities, distributivity over `⊔` and `⊓`, monotonicity, `dim_of_join`, `cone` (`coneSimplicialIso`, `cone_dim`), `simplicialJoinProj`, `simplicialJoin_link`, and `simplicialJoin_starComplement_left`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2607_10216/ErrataCounterexamples.lean) | Concrete counterexamples over `ℕ` refuting the three printed discrepancies (`erratum_simplicialJoin_simplicialUnion_right`, `erratum_simplicialJoin_simplicialInter_right`, `erratum_stellarCoe_stellarSubdivision`). |
| [`StellarEquivalence.lean`](Papers/arxiv_2607_10216/StellarEquivalence.lean) | Sections 3 & 3.1: star-boundary join decomposition (`simplicialJoinProj_link_simplexBoundary_eq`, `stellarSubdivision_eq_sup_joinProj`), `stellarWeld_faces`, `StellarMove`, `StellarEquiv` (with TauCeti bridges `isStellarMove_to_stellarMove`, `stellarEquivalent_to_stellarEquiv`), `stellarSubdivision_injective_image`, `stellarMove_exists_iso`, `stellarEquiv_iso`, and repaired `stellarCoe_stellarSubdivision`. |
| [`StellarOperations.lean`](Papers/arxiv_2607_10216/StellarOperations.lean) | Section 3.2: `simplicialJoin_stellarSubdivision_left`, `simplicialJoin_stellarSubdivision_right`, `simplicialJoin_stellarEquiv`, `combinatorialSphere` (bridged to `standardSuccSimplexBoundary`), `manifoldBoundaryFaces`, `stellarSubdivision_link_of_starComplement`, `star_boundary_is_join`, `stellarSubdivision_link_of_barycenter`, `stellarSubdivision_anticomm_link`, and joint non-vacuity theorems. |

## Verification

Build and audit the full formalization with:

```bash
lake build --no-ansi -q
lake exe module-system \
  Papers.arxiv_2607_10216.Defs \
  Papers.arxiv_2607_10216.Subcomplexes \
  Papers.arxiv_2607_10216.JoinsAndCones \
  Papers.arxiv_2607_10216.ErrataCounterexamples \
  Papers.arxiv_2607_10216.StellarEquivalence \
  Papers.arxiv_2607_10216.StellarOperations
lake exe axioms \
  --module Papers.arxiv_2607_10216.Defs \
  --module Papers.arxiv_2607_10216.Subcomplexes \
  --module Papers.arxiv_2607_10216.JoinsAndCones \
  --module Papers.arxiv_2607_10216.ErrataCounterexamples \
  --module Papers.arxiv_2607_10216.StellarEquivalence \
  --module Papers.arxiv_2607_10216.StellarOperations
```

## Formalization Notes

This section documents statement discrepancies, explicit side-conditions, type corrections, and finiteness generalizations encountered while formalizing Garett Cunningham, Daniel Zach, and Stefan Friedl, *Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean* (`arXiv:2607.10216v1`, `main.tex`). Items 1–3 have machine-checked counterexamples on concrete complexes over `ℕ` under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2607_10216/ErrataCounterexamples.lean) and repaired formalizations in [`JoinsAndCones.lean`](Papers/arxiv_2607_10216/JoinsAndCones.lean) or [`StellarEquivalence.lean`](Papers/arxiv_2607_10216/StellarEquivalence.lean); Items 4–7 make explicit the tacit domain, freshness, type, and finiteness conventions of `main.tex`.

### 1. Right distributivity of join over union (`Proposition 2.23`, `main.tex:529-534`)

- **Source reference**: Proposition 2.23 (`simplicialJoin_simplicialUnion`, first bullet, `main.tex:531`, `arXiv:2607.10216v1`).
- **Printed statement**: $K \star (L \cup Z) = (K \star Z) \cup (L \star Z)$.
- **Discrepancy**: The right-hand side transposes factors from the second bullet $(K \cup L) \star Z = (K \star Z) \cup (L \star Z)$ and evaluates to $(K \star Z) \cup (L \star Z)$ rather than $(K \star L) \cup (K \star Z)$. Whenever $L$ has a vertex not in $Z$, the face $\{(v, 1)\}$ belongs to $K \star (L \cup Z)$ (from the empty face on the left and $\{v\}$ on the right) but does not belong to $(K \star Z) \cup (L \star Z)$.
- **Counterexample**: `Papers.arxiv_2607_10216.erratum_simplicialJoin_simplicialUnion_right` (`ErrataCounterexamples.lean`) with $K = \mathrm{simplex}\{0\}$, $L = \mathrm{simplex}\{1\}$, and $Z = \bot$ over $\mathbb{N}$ (witnessed by $\{(1, (1 : \mathbb{Z}))\}$).
- **Repaired formalization**: `Papers.arxiv_2607_10216.simplicialJoin_simplicialUnion_right` (`JoinsAndCones.lean`) proves `simplicialJoin 𝕜 K (L ⊔ Z) = simplicialJoin 𝕜 K L ⊔ simplicialJoin 𝕜 K Z`.

### 2. Right distributivity of join over intersection (`Proposition 2.24`, `main.tex:536-541`)

- **Source reference**: Proposition 2.24 (`simplicialJoin_simplicialInter`, first bullet, `main.tex:538`, `arXiv:2607.10216v1`).
- **Printed statement**: $K \star (L \cap Z) = (K \star Z) \cap (L \star Z)$.
- **Discrepancy**: As in Item 1, the right-hand side repeats the left-distributivity formula $(K \star Z) \cap (L \star Z)$ rather than $(K \star L) \cap (K \star Z)$. For $K = L = \bot$ and $Z = \mathrm{simplex}\{0\}$, the left-hand side is $\bot \star \bot = \bot$, whereas the right-hand side is $(\bot \star Z) \cap (\bot \star Z) = \bot \star Z \neq \bot$.
- **Counterexample**: `Papers.arxiv_2607_10216.erratum_simplicialJoin_simplicialInter_right` (`ErrataCounterexamples.lean`) with $K = \bot$, $L = \bot$, and $Z = \mathrm{simplex}\{0\}$ over $\mathbb{N}$ (witnessed by $\{(0, (1 : \mathbb{Z}))\}$).
- **Repaired formalization**: `Papers.arxiv_2607_10216.simplicialJoin_simplicialInter_right` (`JoinsAndCones.lean`) proves `simplicialJoin 𝕜 K (L ⊓ Z) = simplicialJoin 𝕜 K L ⊓ simplicialJoin 𝕜 K Z`.

### 3. Coercion equivariance of stellar subdivision without freshness (`Proposition 3.4`, `main.tex:677-682`)

- **Source reference**: Proposition 3.4 (`stellarCoe_stellarSubdivision`, `main.tex:677-682`, `arXiv:2607.10216v1`).
- **Printed statement**: "Let $\varphi : E \to F$ be a simplicial coercion on $K$. Then, $\varphi(\sigma_s K) = \sigma_{\varphi(s)} \varphi(K)$."
- **Discrepancy**: In the paper's notation, $\sigma_s K$ carries $s \in K$ and a fresh barycenter $x \notin V(K)$. Because a `SimplicialCoe` $\varphi : E \to F$ on $K$ is only guaranteed to be injective on $V(K)$, it places no constraint on $\varphi(x)$: $\varphi$ may send $x$ into $V(\varphi(K))$, violating the freshness requirement $\varphi(x) \notin V(\varphi(K))$ for the stellar subdivision on the right-hand side. When $\varphi(x) \in V(\varphi(K))$, faces of $\varphi(K)$ containing $\varphi(x)$ collide with the inserted barycenter cones, so neither $\sigma_{\varphi(s)}\varphi(K)$ at $\varphi(x)$ nor $\sigma_{\varphi(s)}\varphi(K)$ at any fresh $y \notin V(\varphi(K))$ matches $\varphi(\sigma_s K)$. (In addition, ensuring $(s : \mathrm{Set}\, E) \subseteq V(K)$ makes $\varphi$ injective on $s$ and preserves face membership.)
- **Counterexample**: `Papers.arxiv_2607_10216.erratum_stellarCoe_stellarSubdivision` (`ErrataCounterexamples.lean`) with $K = \mathrm{simplex}\{0, 2\} \sqcup \mathrm{simplex}\{2, 4\}$, $s = \{0\} \in K$, $x = 1 \notin V(K)$, and $\varphi(n) = \text{if } n = 1 \text{ then } 2 \text{ else } n$, showing $\varphi(x) \in V(\varphi(K))$ and refuting equality for both $\varphi(x)$ (witnessed by $\{2, 4\}$) and every fresh $y \notin V(\varphi(K))$.
- **Repaired formalization**: `Papers.arxiv_2607_10216.stellarCoe_stellarSubdivision` and `stellarCoe_stellarSubdivision_of_mem` (`StellarEquivalence.lean`) prove `(stellarSubdivision K s x).map φ.coe = stellarSubdivision φ.image (s.image φ.coe) (φ.coe x)` under the sharp hypotheses `(s : Set E) ⊆ K.vertices` (respectively `s ∈ K`) and `φ.coe x ∉ φ.image.vertices`.

### 4. Vertex-subset condition `(s : Set E) ⊆ K.vertices` in link, star, and star-complement lemmas (`Propositions 2.7, 2.9, 2.15–2.17`, `main.tex:338-443`)

- **Source references**: `linkSimplicialIso` (Proposition 2.7, `main.tex:338-343`), `link_simplicialCoe_image` (Proposition 2.9, `main.tex:353-358`), `starSimplicialIso` (Proposition 2.15, `main.tex:415-420`), `starComplementSimplicialIso` (Proposition 2.16, `main.tex:431-436`), and `starComplement_simplicialCoe_image` (Proposition 2.17, `main.tex:438-443`).
- **Explicit hypothesis**: Each declaration in `Subcomplexes.lean` requires `(hs : (s : Set E) ⊆ K.vertices)`.
- **Mathematical rationale**: Section 2.2 introduces these operations for a face $s$ in $K$ (`main.tex:336`), while `SimplicialIso` and `SimplicialCoe` only constrain their maps on $V(K)$ (`Remark 2.5`, `main.tex:281-293`). Without $(s : \mathrm{Set}\, E) \subseteq V(K)$, a vertex $a \in s \setminus V(K)$ could be mapped into $V(L)$ (or $V(\varphi(K))$), turning an empty link/star on the left into a nonempty one on the right (or altering the star complement). Requiring `(s : Set E) ⊆ K.vertices` is weaker than `s ∈ K` (notably allowing `s = ∅`) and is sharp.

### 5. Face-or-empty and nonemptiness conditions in join distributivity with links, star complements, and subdivisions (`Propositions 2.29, 2.30, 3.5`, `main.tex:581-591, 687-691`)

- **Proposition 2.29 (`simplicialJoin_link`, `main.tex:581-585`, `JoinsAndCones.lean`)**: Formalized with `(hs : s = ∅ ∨ s ∈ K)` and `(ht : t = ∅ ∨ t ∈ L)`. If $s \neq \emptyset$ and $s \notin K$ while $\mathrm{Lk}(L, t) \neq \bot$, then $\mathrm{Lk}(K \star L, s \sqcup_s t) = \bot$ whereas $\mathrm{Lk}(K, s) \star \mathrm{Lk}(L, t) = \bot \star \mathrm{Lk}(L, t) \neq \bot$.
- **Proposition 2.30 (`simplicialJoin_starComplement_left`, `main.tex:587-591`, `JoinsAndCones.lean`)**: Formalized with `(hs : s.Nonempty)`. For $s = \emptyset$, $\mathrm{deletion}\, K\, \emptyset = \bot$ and $\mathrm{deletion}\, (K \star L)\, \emptyset = \bot$, so $(\mathrm{deletion}\, K\, \emptyset) \star L = \bot \star L \neq \bot$ whenever $L \neq \bot$, whereas the right-hand side is $\bot$.
- **Proposition 3.5 (`simplicialJoin_stellarSubdivision_left`, `main.tex:687-691`, `StellarOperations.lean`)**: `simplicialJoin_stellarSubdivision_left` requires `(hs : s.Nonempty)` and `simplicialJoin_stellarSubdivision_left_of_mem` requires `(hs : s ∈ K)` (matching the `s ∈ K.faces` parameter of $\sigma_s K$ at `main.tex:603`), since `stellarSubdivision K ∅ x = ⊥` would otherwise falsify the equality for $L \neq \bot$.

### 6. Coercion domain `E × 𝕜 → E` in join associativity (`Proposition 2.20`, `main.tex:507-515`)

- **Source reference**: Proposition 2.20 (`simplicialJoinAssoc`, `main.tex:507-515`, `JoinsAndCones.lean`).
- **Adjustment**: `main.tex:509` prints $\varphi : E \to E$ on $K \star L$ and $\psi : E \to E$ on $L \star Z$. Because `simplicialJoin 𝕜 K L` and `simplicialJoin 𝕜 L Z` have vertex type `E × 𝕜`, `simplicialJoinAssoc` takes `(φ : SimplicialCoe (simplicialJoin 𝕜 K L) E)` and `(ψ : SimplicialCoe (simplicialJoin 𝕜 L Z) E)` with underlying maps `E × 𝕜 → E`.

### 7. Finite-face formulation of `dim` and cone-apex generalization (`main.tex:223-226`, `Propositions 2.18, 2.26`, `main.tex:450-470, 552-554`)

- **Dimension (`Defs.lean:dim`, `JoinsAndCones.lean:cone_dim`, `dim_of_join`)**: `main.tex:224` parameterizes `dim` by a `[Fintype K.faces]` typeclass argument. `Defs.lean` instead defines `dim K` directly via `K.faces.Finite` (defaulting to `-1` outside finite-face complexes), which is mathematically equivalent on finite complexes while avoiding `Fintype` instance-synthesis diamonds on joins and cones. Correspondingly, `cone_dim` (Proposition 2.18, `main.tex:468`) and `dim_of_join` (Proposition 2.26, `main.tex:552`) take `K.faces.Finite` (and `L.faces.Finite`).
- **Cone apex (`JoinsAndCones.lean:cone`, `coneSimplicialIso`, `cone_dim`, Proposition 2.18, `main.tex:450-470`)**: Because the tagged join `(simplex {x}) ⋆ K` in `E × 𝕜` separates `{x}` from `K` automatically via tags `0` and `1`, `cone`, `coneSimplicialIso`, and `cone_dim` omit the source's fresh-apex assumptions `x ∉ V(K)` and `y ∉ V(L)` (`main.tex:452, 467`), strictly generalizing the stated results.

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (Garett Cunningham, Daniel Zach, Stefan Friedl)** ([https://github.com/not-gary/pachner](https://github.com/not-gary/pachner)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2607.10216; this Lean 4 package is an independent AI-generated formalization from the paper.
