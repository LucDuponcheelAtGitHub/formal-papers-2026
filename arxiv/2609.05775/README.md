# Convexity from Order: A Theory of Faces and Generalized Separation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthew S. Scott, *Convexity from order: a theory of faces and generalized separation* (`arXiv:2609.05775`).

## Formalization Notes

Notes on minor statement discrepancies encountered while formalizing Matthew S. Scott, *Convexity from order: a theory of faces and generalized separation* (`arXiv:2609.05775`, compiled source `Separation_from_order_and_oriented_maps_output.tex`, lines 1–1929). All counterexamples and amended theorems are proved in Lean under standard Lean axioms.

### 1. Empty-flat guard in Characterization of Separating Flats (Section 4.1, Theorem 4.5 item 3)

- **Source location**: `Separation_from_order_and_oriented_maps_output.tex`, Theorem 4.5 ("Characterization of the separating flats", lines 1004–1010).
- **Note**: Assuming `(C ∩ D).Nonempty`, the theorem asserts equivalence among:
  1. $L = \gamma_1^{-1}(U)$ for a separating subspace $U$ of $K$ and $G$,
  2. $L = \ker f$ for a separating oriented affine map $f$,
  3. "$L$ is supporting for both $C$ and $D$, and $\forall c \in C, d \in D, c - d \in L - L \implies c, d \in L$",
  4. $L = \tilde{L} + C \cap D$ for a supporting subspace $\tilde{L}$ of $\cone(C - D)$.

  When $L = \varnothing$ (the empty affine subspace `⊥ : AffineSubspace ℝ X`), `C \ ∅ = C` and `D \ ∅ = D` remain convex so $L$ is a supporting flat of both $C$ and $D$, and $L - L = \varnothing$ renders the absorption implication vacuously true. By contrast, items 1, 2, and 4 require $C \cap D \subseteq L$, which fails whenever `(C ∩ D).Nonempty`. In the proof (`3 => 2`, line 1026), the author implicitly assumes $L$ is nonempty when forming $\tilde{L} := L - x_0$ for $x_0 \in C \cap D$ (since the proof argues $x_0 \in L$ by setting $c = d = x_0$, which uses $0 = x_0 - x_0 \in L - L$, a step that fails if $L = \varnothing$).
- **Lean counterexamples (`Papers/arxiv_2609_05775/Errata.lean`)**:
  - `erratum_thm_4_5_bot_fails_remaining_items`: proves for arbitrary convex `C, D` with `(C ∩ D).Nonempty` that `L = ⊥` satisfies the literal supporting and absorption hypotheses of item 3 while items 1, 2, and 4 all fail.
  - `erratum_thm_4_5_empty_flat_counterexample`: concrete 1D witness on `X = ℝ`, `C = {0}`, `D = {0}`, `L = ⊥`.
  - `erratum_thm_4_5_unitTriangle_empty_flat`: non-singleton 2D witness on `Fin 2 → ℝ` with `unitTriangle`, `shiftedLowerTriangle`, and `L = ⊥`.
- **Sharp amended statement (`Papers/arxiv_2609_05775/Separation.lean`)**:
  `characterization_of_the_separating_flats` restores the equivalence by adjoining `(L : Set X).Nonempty` to item 3.

### 2. 1-indexed termination step bound in Bilateral Facial Reduction (Section 6.3, Theorem 6.8)

- **Source location**: `Separation_from_order_and_oriented_maps_output.tex`, Theorem 6.8 ("Bilateral facial reduction with lexicographic products", lines 1740–1754).
- **Note**: Starting from $\phi_0 : X \to (\{0\}, \{0\})$, the loop runs for 1-indexed $m \in \{1, 2, \dots\}$: if $\phi_{m-1}$ satisfies alternative 1 or 2 of Lemma 6.7, it returns $\phi_{m-1}$; otherwise it sets $\phi_m := \phi_{m-1} \rtimes \psi_m$. The theorem states that "This process terminates for some $m \le \dim(X)$."

  At most $k \le \dim(X)$ functionals $\psi_1, \dots, \psi_k$ are added because $\dim(\ker \phi_i)$ decreases by at least $1$ at each extension step and a $0$-dimensional nonempty singleton kernel already forces alternative 1 or 2. However, because the loop checks $\phi_{m-1}$ at 1-indexed step $m$, returning $\phi_k$ occurs at $m = k + 1$. Thus the sharp 1-indexed termination bound is $m \le \dim(X) + 1$ (equivalently, $k \le \dim(X)$ added functionals, or 0-indexed $m' \le \dim(X)$).
- **Lean counterexamples (`Papers/arxiv_2609_05775/Errata.lean`)**:
  - `erratum_thm_6_8_zero_dim_counterexample`: on `X = Fin 0 → ℝ` (`Module.finrank ℝ X = 0`) with `C = {0}`, `D = {0}`, $\phi_0$ already satisfies alternative 2, so the loop returns at `m = 1 > 0 = finrank X`.
  - `erratum_thm_6_8_one_dim_counterexample`: on `X = ℝ` (`Module.finrank ℝ ℝ = 1`) with `C = {0}`, `D = {1}`, at the sole 1-indexed step `m = 1 ≤ 1`, $\phi_0$ fails both alternatives 1 and 2, so no `m ≤ 1` can return; appending `k = 1` functional `ψ₁(x) = -x + 1/2` terminates at `m = 2 ≤ finrank ℝ + 1`.
- **Sharp amended statement (`Papers/arxiv_2609_05775/FacialReduction.lean`)**:
  `bilateral_facial_reduction_with_lexicographic_products` proves that the loop adjoins `k ≤ Module.finrank ℝ X` functionals `ψs : Fin k → (X →ᵃ[ℝ] ℝ)`, returning at step `m = k + 1 ≤ Module.finrank ℝ X + 1`.

## Source & Attribution

- **Title**: *Convexity from order: a theory of faces and generalized separation*
- **Author(s)**: Matthew S. Scott
- **Copyright**: Copyright © 2026 Matthew S. Scott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05775 (`arXiv:2609.05775v1`); arXiv math.OC (2026-09-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems and definitions in `Papers/arxiv_2609_05775/` are formalized inside `namespace Papers.arxiv_2609_05775` on canonical `Mathlib` types (`PointedCone ℝ W`, `PointedCone.Face`, `ConvexCone.Salient`, `IsExtreme ℝ C F`, `AffineSubspace ℝ X`, `affineSpan ℝ S`, `Y₁ ×ₗ Y₂`, `Lex (Fin k → ℝ)`) and are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorems and no unproven conjecture hypotheses.

The formalization covers all definitions, lemmas, propositions, theorems, corollaries, summary diagram identities, and appendix proofs of the compiled LaTeX source (`Separation_from_order_and_oriented_maps_output.tex`, lines 1–1929). Two minor statement discrepancies in the preprint (an omitted nonemptiness hypothesis in Theorem 4.5 item 3 and an off-by-one 1-indexed termination bound in Theorem 6.8) are repaired cleanly in the main theorems and documented with concrete counterexamples in `## Formalization Notes`.

## Module Inventory

| Source Section | Module | Summary |
|:--- |:--- |:--- |
| Sec 2 & 3.1, App (`characterization_of_the_lineality`) | [`Preorders.lean`](Papers/arxiv_2609_05775/Preorders.lean) | Compatible preorders and cones, strong minima/maxima, blunt cones, `LinealQuotient`, cone faces, supporting subspaces, lineality |
| Sec 3.2–3.3, App (Dehomogenization proofs) | [`Dehomogenization.lean`](Papers/arxiv_2609_05775/Dehomogenization.lean) | `gamma1`/`gamma0` liftings, homogenization cones, affine/linear oriented-map bijection, supporting flats, extreme sets |
| Sec 4 | [`Separation.lean`](Papers/arxiv_2609_05775/Separation.lean) | Separating subspaces, cone difference face decompositions, separating affine maps, separating flats |
| Sec 5.1–5.2 | [`GeneratedFacesCones.lean`](Papers/arxiv_2609_05775/GeneratedFacesCones.lean) | Generated cone faces, fixed-point characterizations, generated supporting subspaces, cross-lineality, diagram identities |
| Sec 5.3–5.4, App | [`JointSupportingSubspace.lean`](Papers/arxiv_2609_05775/JointSupportingSubspace.lean) | Generated set faces, lifting differences, minimum dehomogenization, symmetric differences, joint supporting subspace (`T_a(C, D)`) |
| Sec 6.1–6.2 | [`Applications.lean`](Papers/arxiv_2609_05775/Applications.lean) | Faces of Minkowski differences and sums; resolution of Weis's Open Problem 5.10 on faces of intersections |
| Sec 6.3, App | [`FacialReduction.lean`](Papers/arxiv_2609_05775/FacialReduction.lean) | Lexicographic products, linear and affine separation alternatives, bilateral facial reduction, lexicographic faces |
| Formalization notes | [`Errata.lean`](Papers/arxiv_2609_05775/Errata.lean) | Concrete Lean counterexamples for the unguarded Theorem 4.5(3) and 1-indexed Theorem 6.8 loop bound |
| Umbrella | [`../arxiv_2609_05775.lean`](Papers/arxiv_2609_05775/) | Re-exports all modules of the formalization |
