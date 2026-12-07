module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Meddaugh, Elyssa Stephens,
   "Shadowing and inverse shadowing in spaces retractable onto graphs", arXiv:2608.28845 (v2),
   https://arxiv.org/abs/2608.28845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hyperbolic.InverseShadowing.Basic
public import PaperLib.Dynamics.Hyperbolic.InverseShadowing.Defs
public import PaperLib.Topology.Connected.Graphoid
public import PaperLib.Topology.Connected.TautCover

/-!
# Preliminaries for Bi-Shadowing on Connected Graphoids

Paper-specific preliminaries for `arXiv:2608.28845v2` (*Shadowing and inverse shadowing in
spaces retractable onto graphs* by Jonathan Meddaugh and Elyssa Stephens), building on the reusable
dynamical systems and continuum-topology modules in `PaperLib`:

- `Papers.arxiv_2608_28845.coverPattern`: the cover pattern $\phi_{\mathcal{U}, f}$ of a self-map
  $f$ relative to a finite indexed family $\mathcal{U} = (U_i)_{i \in \mathrm{Fin}\,k}$, together
  with `coverPattern_def`, `mem_coverPattern_iff`, and `mem_coverPattern_of_mem`.
- `Papers.arxiv_2608_28845.graphoidApproximationLemma`: the retraction postcomposition
  approximation lemma for connected graphoids (, Lemma 2.1).

## Main declarations

- `Papers.arxiv_2608_28845.coverPattern`, `Papers.arxiv_2608_28845.coverPattern_def`,
  `Papers.arxiv_2608_28845.mem_coverPattern_iff`,
  `Papers.arxiv_2608_28845.mem_coverPattern_of_mem`
- `Papers.arxiv_2608_28845.graphoidApproximationLemma`

## Source correspondence

- Compiled source: `Genericity_of_Shadowing_2-UpdatedforArxive.tex`
  (`arXiv:2608.28845v2`, Section 2):
  - Retraction approximation lemma (, Lemma 2.1, lines 158–160):
    `Papers.arxiv_2608_28845.graphoidApproximationLemma`
  - Pattern of $f$ with respect to $\mathcal{U}$ (Definition 2.2, lines 167–169):
    `Papers.arxiv_2608_28845.coverPattern`

## Formalization Notes

None in this module (see `README.md#formalization-notes` and
`Papers/arxiv_2608_28845/Errata.lean` for proof-step notes in Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2608_28845

section CoverPatterns

/-- The pattern `coverPattern U f i` of a self-map `f : X → X` with respect to an indexed family
`U : Fin k → Set X`, consisting of all indices `j : Fin k` such that `f '' U i` meets `U j`. -/
def coverPattern {X : Type*} {k : ℕ} (U : Fin k → Set X) (f : X → X) (i : Fin k) :
    Set (Fin k) :=
  {j : Fin k | (f '' U i ∩ U j).Nonempty}

/-- Definitional unfolding of `Papers.arxiv_2608_28845.coverPattern`. -/
lemma coverPattern_def {X : Type*} {k : ℕ} (U : Fin k → Set X) (f : X → X) (i : Fin k) :
    coverPattern U f i = {j : Fin k | (f '' U i ∩ U j).Nonempty} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2608_28845.coverPattern`. -/
@[simp, grind =]
lemma mem_coverPattern_iff {X : Type*} {k : ℕ} {U : Fin k → Set X} {f : X → X}
    {i j : Fin k} :
    j ∈ coverPattern U f i ↔ (f '' U i ∩ U j).Nonempty :=
  Iff.rfl

/-- If `x ∈ U i` and `f x ∈ U j`, then `j` belongs to `coverPattern U f i`. -/
lemma mem_coverPattern_of_mem {X : Type*} {k : ℕ} {U : Fin k → Set X} {f : X → X}
    {i j : Fin k} {x : X} (hxi : x ∈ U i) (hfxj : f x ∈ U j) :
    j ∈ coverPattern U f i :=
  ⟨f x, Set.mem_image_of_mem f hxi, hfxj⟩

end CoverPatterns

section GraphoidApproximation

/-- Uniform approximation of a continuous self-map `f` on a connected graphoid `X` by
postcomposition with `λ`-retractions onto topological graphs `G ⊆ X`. -/
theorem graphoidApproximationLemma {X : Type*} [MetricSpace X]
    (hX : Metric.IsConnectedGraphoid X) (f : C(X, X)) {η : ℝ} (hη : 0 < η) :
    ∃ lam > 0, ∀ (G : Set X) (hG : TopologicalSpace.IsTopologicalGraph G)
      (r : X → G) (hr : Metric.IsEpsilonRetraction G r lam) (g : C(G, X)),
      let _ : CompactSpace G := hG.compactSpace
      let _ : CompactSpace X := hX.compactSpace
      dist g (f.comp ⟨Subtype.val, continuous_subtype_val⟩) < lam →
      dist (g.comp ⟨r, hr.continuous⟩) f < η :=
  let _ : CompactSpace X := hX.compactSpace
  Metric.exists_lambda_comp_retraction_ball f hη

end GraphoidApproximation

end Papers.arxiv_2608_28845

end
