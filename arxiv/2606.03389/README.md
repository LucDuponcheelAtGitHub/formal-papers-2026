# Spectral Duality for Some Modal and Residuated Groupoid Expansions of De Morgan Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, representation theorems, algebraic realization theorems,
and categorical spectral dualities in Joseph McDonald, *Spectral duality for some modal and
residuated groupoid expansions of De Morgan algebras* (`arXiv:2606.03389v1`).

## Formalization Notes

Formalization notes for Joseph McDonald, *Spectral duality for some modal and residuated groupoid
expansions of De Morgan algebras*, `arXiv:2606.03389v1`
(`main.tex`).

### 1. Omitted distributivity hypothesis in Definition 2.1

- **Source location**: `main.tex`, Section 2,
  Definition 2.1 (lines 75–81) and Proposition 2.4 (lines 122–124), `arXiv:2606.03389v1`.
- **Note**: Definition 2.1 defines a De Morgan lattice as a *lattice* $\langle A; \wedge,
  \vee\rangle$ equipped with an order-inverting involution $-$, omitting distributivity. Immediately
  afterward, Remark 2.2 (lines 82–85) refers to a De Morgan lattice as a *distributive* lattice, and
  Propositions 2.4–2.5 as well as the spectral duality in Sections 3–4 rely on distributivity.
  Without distributivity, Proposition 2.4 (citing Belnap–Spencer 1966) does not hold: a nontrivial
  non-idempotent bounded involution lattice need not admit an involution-preserving lattice
  homomorphism to $B_2$.
- **Counterexample**: The six-element modular nondistributive involution lattice
  $M_4 = \{0, a_1, a_2, b_1, b_2, 1\}$ with $0 < a_1, a_2, b_1, b_2 < 1$ pairwise incomparable and
  involution $0' = 1$, $1' = 0$, $a_1' = b_1$, $b_1' = a_1$, $a_2' = b_2$, $b_2' = a_2$ has no
  fixed points (hence satisfies $a = -a \Rightarrow a = b$), yet admits no lattice homomorphism to
  $B_2$ preserving the involution. Formalized in
  `Papers.arxiv_2606_03389.DeMorganAlgebras` (namespace `Papers.arxiv_2606_03389`) as
  `DeMorganLattice.NonDistribM4`, `DeMorganLattice.NonDistribM4.forall_ne_inv`,
  `DeMorganLattice.NonDistribM4.not_distributive`, and
  `DeMorganLattice.NonDistribM4.not_exists_hom_bool`.
- **Formalized statement**: Including distributivity in `DeMorganLattice` (matching Remark 2.2 and the
  standard definition in Belnap–Spencer 1966 and Pynko 1999), Proposition 2.4 is proved in
  `DeMorganLattice.exists_hom_bool_iff_isNonIdempotent` and Proposition 2.5 in
  `DeMorganLattice.exists_embedding_deMorganDiamond_of_not_isKleene_not_isNonIdempotent`.

### 2. Omitted involution-preservation clause in Definition 4.15

- **Source location**: `main.tex`, Section 4.4,
  Definition 4.15 (lines 700–711) and Lemma 4.20 (lines 737–756), `arXiv:2606.03389v1`.
- **Note**: Definition 4.15 lists seven preservation conditions for a De Morgan groupoid
  homomorphism $h : A \to A'$ (for $\wedge, \vee, \cdot, \to, t, 0, 1$), omitting $h(-a) = -h(a)$.
  However, Lemma 4.20 invokes Lemma 3.22 to claim that $\mathcal{F}_1(h) = h^{-1}$ is a spectral
  frame morphism in `DMGrpSpec`, whose Definition 4.17(2) requires $f(g(x)) = g(f(x))$. Without
  $h(-a) = -h(a)$, the pullback $h^{-1}$ need not commute with the Bimbó involution $g_A$.
- **Counterexample**: Equip the four-element De Morgan diamond $\mathrm{DM}_4 = \mathrm{Bool}
  \times \mathrm{Bool}$ (with $(x, y)' = (\neg y, \neg x)$) and the two-element Boolean algebra
  $B_2 = \mathrm{Bool}$ with fusion $\cdot = \wedge$, Heyting implication $\to$, and unit $t = 1$.
  Both are De Morgan groupoids, and the first projection $h(x, y) = x : \mathrm{DM}_4 \to B_2$
  preserves $\wedge, \vee, \cdot, \to, t, 0, 1$, satisfying every listed clause of Definition 4.15,
  yet $h^{-1}$ fails to commute with $g$ at the unique prime filter $\{\mathrm{true}\}$ of $B_2$.
  Formalized in `Papers.arxiv_2606_03389.DeMorganGroupoidDuality` (namespace
  `Papers.arxiv_2606_03389`) as `DeMorganGroupoid.firstProjDMGrpToBool`,
  `DeMorganGroupoid.firstProjDMGrpToBool_preserves_groupoid_ops`, and
  `DeMorganGroupoid.not_comap_commutes_invMap_firstProjDMGrpToBool`.
- **Formalized statement**: Including $h(-a) = -h(a)$ in `DeMorganGroupoidHom` (extending
  `DeMorganHom`), Lemma 4.20 is proved in `DeMorganGroupoidHom.comapSpectralHom` and the categorical
  dualities in `dmGrpDuality` (Theorem 4.23) and `s4DMGrpDuality` (Theorem 4.26).

## Source & Attribution

- **Title**: Spectral duality for some modal and residuated groupoid expansions of De Morgan
  algebras
- **Author**: Joseph McDonald (Institute of Computer Science, Czech Academy of Sciences)
- **Copyright**: Copyright © 2026 Joseph McDonald (retained under the Creative Commons Attribution
  4.0 International license)
- **Source**: [https://arxiv.org/abs/2606.03389v1](https://arxiv.org/abs/2606.03389v1)
  (`arXiv:2606.03389v1`, manuscript dated May 2026, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material is provided without warranties under Section 5
  (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 formalization modules (`Papers/arxiv_2606_03389.lean`,
  `Papers/arxiv_2606_03389/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint, translating and proving its
  mathematical definitions and theorems in Lean 4 (including explicit formalization of two minor
  omissions in Definitions 2.1 and 4.15 documented in `## Formalization Notes`). No endorsement by or affiliation
  with the original author or licensor is implied.

## Scope

Every theorem, proposition, lemma, and corollary in Sections 2, 3, and 4 of `arXiv:2606.03389v1` is
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero custom axioms, and every statement proved individually from its hypotheses.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 | De Morgan lattices, quasivariety predicates (Definition 2.3), finite models ($B_2$, $\mathrm{KL}_3$, $\mathrm{DM}_4$, $\mathrm{RegKL}_4$) and $[0, 1]$, Belnap–Spencer (Proposition 2.4), Pynko (Proposition 2.5), De Morgan algebras, and S4 De Morgan algebras (Definitions 2.6–2.7) | `Papers/arxiv_2606_03389/DeMorganAlgebras.lean` |
| Section 3 (Stone base) | Prime filter spectrum $\mathfrak{P}(A)$, spectral topology $\tau(\beta)$, specialization order, separation lemma (Lemma 3.4), spectrality (Lemma 3.8), compact-open isomorphism $\phi$, and spatial evaluation homeomorphism $\psi$ | `Papers/arxiv_2606_03389/SpectralDualityBase.lean` |
| Section 3 | De Morgan and S4 De Morgan frames and spectral spaces, prime spectra $\mathcal{S}_0(A)$, dual algebras $\mathcal{A}_0(X)$, algebraic representation (Theorem 3.13), spatial realization (Theorems 3.14–3.16), spectral frame morphisms, contravariant functors $\mathcal{S}_F, \mathcal{A}_F$ (Lemmas 3.22–3.25), and dual equivalences $\mathbf{S4DM}^{\mathrm{op}} \simeq \mathbf{S4DMSpec}$ (Theorem 3.26) and $\mathbf{DM}^{\mathrm{op}} \simeq \mathbf{DMSpec}$ (Theorem 3.29) | `Papers/arxiv_2606_03389/S4DeMorganDuality.lean` |
| Section 4.1–4.3 | De Morgan groupoids, filter fusion $\odot$ and Urquhart's prime-lifting lemma (Lemma 4.4), DMGrp-spaces, prime spectra $\mathcal{F}_0(A)$ and dual groupoids $\mathcal{G}_0(X)$, representation and realization (Theorems 4.9–4.14, Corollary 4.12) | `Papers/arxiv_2606_03389/DeMorganGroupoids.lean` |
| Section 4.4 | DMGrp-space spectral frame morphisms and functors $\mathcal{F}_F, \mathcal{G}_F$ (Lemmas 4.20–4.22), dual equivalences $\mathbf{DMGrp}^{\mathrm{op}} \simeq \mathbf{DMGrpSpec}$ (Theorem 4.23) and $\mathbf{S4DMGrp}^{\mathrm{op}} \simeq \mathbf{S4DMGrpSpec}$ (Theorem 4.26), nontrivial non-Boolean models, and Definition 4.15 counterexample | `Papers/arxiv_2606_03389/DeMorganGroupoidDuality.lean` |
| Umbrella | Public re-export of all modules | `Papers/arxiv_2606_03389.lean` |
