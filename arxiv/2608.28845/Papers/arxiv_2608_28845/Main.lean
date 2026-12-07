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

public import Papers.arxiv_2608_28845.Defs
public import Papers.arxiv_2608_28845.Perturbation
public import Papers.arxiv_2608_28845.ItineraryShadowing

/-!
# Genericity of Bi-Shadowing on Connected Graphoids

Main theorem module for `arXiv:2608.28845` (*Shadowing and inverse shadowing in spaces retractable
onto graphs* by Jonathan Meddaugh and Elyssa Stephens), combining the graphoid perturbation
construction (`Papers.arxiv_2608_28845.exists_biShadowing_perturbation_cover`) with the
itinerary realization and Baire category reduction
(`Papers.arxiv_2608_28845.isGenericSubset_biShadowingSet_of_perturbation`).

## Main declarations

- `Papers.arxiv_2608_28845.biShadowing_isGeneric`: $\mathcal{T}_S$-bi-shadowing is generic in
  $C(X, X)$ for every connected graphoid $X$.
- `Papers.arxiv_2608_28845.shadowing_isGeneric`: ordinary shadowing is generic in $C(X, X)$ for
  every connected graphoid $X$.
- `Papers.arxiv_2608_28845.inverseShadowing_isGeneric`: $\mathcal{T}_S$-inverse shadowing is
  generic in $C(X, X)$ for every connected graphoid $X$.
- `Papers.arxiv_2608_28845.biShadowing_isGeneric_unitInterval`: concrete instantiation on the
  closed unit interval `unitInterval`.

## Source correspondence

- Compiled source: `Genericity_of_Shadowing_2-UpdatedforArxive.tex`
  (`arXiv:2608.28845v2`, Section 3):
  - Theorem 3.1 (Section 3, lines 180–182): `Papers.arxiv_2608_28845.biShadowing_isGeneric`
    together with its constituent genericity statements `shadowing_isGeneric` and
    `inverseShadowing_isGeneric`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2608_28845/Errata.lean` for two
proof-step discrepancies in Section 3 (lines 295 and 328–331) and their repairs used in the
proofs here.
-/

public section

namespace Papers.arxiv_2608_28845

open PaperLib

/-- For every connected graphoid `X`, `tSClass`-bi-shadowing is generic in `C(X, X)`. -/
theorem biShadowing_isGeneric (X : Type*) [MetricSpace X]
    (hX : Metric.IsConnectedGraphoid X) :
    Dynamics.IsGenericSubset (Dynamics.biShadowingSet X Dynamics.tSClass) :=
  (isGenericSubset_biShadowingSet_of_perturbation hX
    (fun f {_} hε ↦ exists_biShadowing_perturbation_cover hX f hε)).2.2

/-- For every connected graphoid `X`, shadowing is generic in `C(X, X)`. -/
theorem shadowing_isGeneric (X : Type*) [MetricSpace X]
    (hX : Metric.IsConnectedGraphoid X) :
    Dynamics.IsGenericSubset (Dynamics.shadowingSet X) :=
  (isGenericSubset_biShadowingSet_of_perturbation hX
    (fun f {_} hε ↦ exists_biShadowing_perturbation_cover hX f hε)).1

/-- For every connected graphoid `X`, `tSClass`-inverse shadowing is generic in `C(X, X)`. -/
theorem inverseShadowing_isGeneric (X : Type*) [MetricSpace X]
    (hX : Metric.IsConnectedGraphoid X) :
    Dynamics.IsGenericSubset (Dynamics.inverseShadowingSet X Dynamics.tSClass) :=
  (isGenericSubset_biShadowingSet_of_perturbation hX
    (fun f {_} hε ↦ exists_biShadowing_perturbation_cover hX f hε)).2.1

/-- On `unitInterval`, `tSClass`-bi-shadowing is generic in `C(unitInterval, unitInterval)`. -/
theorem biShadowing_isGeneric_unitInterval :
    Dynamics.IsGenericSubset (Dynamics.biShadowingSet unitInterval Dynamics.tSClass) :=
  biShadowing_isGeneric unitInterval Metric.isConnectedGraphoid_unitInterval

end Papers.arxiv_2608_28845

end
