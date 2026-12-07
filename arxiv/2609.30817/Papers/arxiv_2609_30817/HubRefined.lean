module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.HubSpectral
import Papers.arxiv_2609_30817.QuadraticBound
import Mathlib.Algebra.BigOperators.Fin

/-!
# Componentwise Return-Length Refined Bounds (`arXiv:2609.30817v2`)

Defines the per-component maximum first-return length `returnBound B q` (guarded to `1` for
acyclic singleton components), refines `component_quadratic` to `quadratic (returnBound B q)`
(`component_refined`), and proves the global componentwise quadratic mortality bound
`spectral_componentwise` yielding an explicit `OrderedHubDecomp Q` with `IsOrderedHubs B D`.

## Main declarations

* `Papers.arxiv_2609_30817.Hub.returnBound`,
  `Papers.arxiv_2609_30817.Hub.returnBound_def`,
  `Papers.arxiv_2609_30817.Hub.component_refined`,
  `Papers.arxiv_2609_30817.Hub.spectral_componentwise`

## Source correspondence

* `code-bounds-proof.tex` (Section 4, componentwise refined
  bound `\eqref{eq:componentwise}`).
* `anc/proof/Proof/HubRefined.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.Hub

open scoped BigOperators
open PrefixExtraction

section RefinedBounds

private lemma sum_ofFn_eq : ∀ {n : ℕ} (f : Fin n → ℕ), (List.ofFn f).sum = ∑ i, f i
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, sum_ofFn_eq]

/-- Maximum first-return codeword length at hub `q`, or `1` for an acyclic singleton component.
-/
noncomputable def returnBound {α Q : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (B : α → Matrix Q Q ℕ) (q : Q) : ℕ :=
  max 1 ((returnCode B q).sup List.length)

/-- Definitional unfolding of `returnBound`. -/
theorem returnBound_def {α Q : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (B : α → Matrix Q Q ℕ) (q : Q) :
    returnBound B q = max 1 ((returnCode B q).sup List.length) := rfl

/-- Killing-word length bound `quadratic (returnBound B q)` for a single strongly connected binary
component with hub rank certificate `(height, hR)`. -/
theorem component_refined {α Q : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] [Nonempty α]
    (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ) (hR : IsHubRank B q height)
    (hconn : StronglyConnected B) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1)
    (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ w, w.length ≤ quadratic (returnBound B q) ∧ wordMatrix B w = 0 := by
  classical
  have hk : 1 ≤ returnBound B q := by rw [returnBound_def]; exact le_max_left _ _
  by_cases hne : (returnCode B q).Nonempty
  · have hlength : ∀ c ∈ returnCode B q, 1 ≤ c.length ∧ c.length ≤ returnBound B q := by
      intro c hc
      rw [returnBound_def]
      exact ⟨(returnCode_lengths B q height hR c hc).1,
        (Finset.le_sup (f := List.length) hc).trans (le_max_right _ _)⟩
    obtain ⟨z, hz⟩ := hmortal
    obtain ⟨w, hw, hn⟩ := CodeAutomaton.quadratic_bound (returnCode B q) (returnBound B q) hk
      hne hlength (returnCode_isCode B q height hR hbinary)
      ⟨z, (returnCode_zero_iff B q height hR hconn z).mp hz⟩
    exact ⟨w, hw, (returnCode_zero_iff B q height hR hconn w).mpr hn⟩
  · let a : α := Classical.choice inferInstance
    have he : returnCode B q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨[a], one_le_quadratic hk, ?_⟩
    apply (returnCode_zero_iff B q height hR hconn [a]).mpr
    rw [Target.completable_def]
    rintro ⟨cs, hcs, hw⟩
    have hnil : cs = [] := by
      cases cs with
      | nil => rfl
      | cons c cs => exact absurd (hcs c (by simp)) (by simp [he])
    simp [hnil] at hw

/-- Componentwise mortality bound in terms of actual per-component maximum first-return lengths
`returnBound`, yielding an ordered hub decomposition `(D, hD)` directly from `CycleHubProperty`.
-/
theorem spectral_componentwise {α Q : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] [Nonempty α]
    (B : α → Matrix Q Q ℕ) (hg : CycleHubProperty B)
    (hspectral : SpectralAtMostOne B) (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ D : OrderedHubDecomp Q, IsOrderedHubs B D ∧ ∃ w,
      w.length ≤ ∑ i, quadratic (returnBound (restrict B D.component i) (D.hub i)) ∧
      wordMatrix B w = 0 := by
  classical
  obtain ⟨D, hD⟩ := ordered_hubs_of_graph B hg
  have hdiag := spectral_diagonal_binary B hspectral
  have hlocal : ∀ i : Fin D.count, ∃ w,
      w.length ≤ quadratic (returnBound (restrict B D.component i) (D.hub i)) ∧
      wordMatrix (restrict B D.component i) w = 0 := by
    intro i
    apply component_refined _ (D.hub i) (D.height i) (hD.rank_fintype i)
      (hD.connected_fintype i)
    · intro w p q
      rw [restricted_word B D.component hD.forward]
      obtain ⟨v, hv⟩ := hD.connected_fintype i q p
      rw [restricted_word B D.component hD.forward] at hv
      exact binary_of_return_path B hdiag p.val q.val v hv w
    · obtain ⟨z, hz⟩ := hmortal
      refine ⟨z, ?_⟩
      ext p q
      rw [restricted_word B D.component hD.forward, hz]
      rfl
  choose ws hlen hz using hlocal
  refine ⟨D, hD, (List.ofFn ws).flatten, ?_, assemble_killers B D.component hD.forward ws hz⟩
  simpa [List.length_flatten, List.map_ofFn, sum_ofFn_eq] using
    Finset.sum_le_sum (fun i (_hi : i ∈ Finset.univ) ↦ hlen i)

end RefinedBounds

end Papers.arxiv_2609_30817.Hub
