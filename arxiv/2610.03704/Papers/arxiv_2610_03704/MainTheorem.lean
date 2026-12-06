module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Patrick Schmitteckert,
   "Non-isomorphic graphs have distinct vertex-Ramsey classes", arXiv:2610.03704,
   https://arxiv.org/abs/2610.03704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03704.Defs
import Papers.arxiv_2610_03704.InducedSeparation
import Papers.arxiv_2610_03704.NonInducedSeparation
import Papers.arxiv_2610_03704.RamseyRepetition

/-!
# Distinct Vertex-Ramsey and Induced Vertex-Ramsey Classes of Non-Isomorphic Graphs

This module combines the non-induced vertex-Ramsey separation, the Ramsey repetition
characterization of connectivity, complementation duality, and the recursive attachment
construction to establish the main theorem of Maria Axenovich and Patrick Schmitteckert,
*Non-isomorphic graphs have distinct vertex-Ramsey classes* (`arXiv:2610.03704v1`): for every
positive integer `k ≥ 1` and any two non-isomorphic finite nonempty simple graphs `H₁` and `H₂`,
both their `k`-color vertex-Ramsey classes `ℛ^k(H₁) ≠ ℛ^k(H₂)` and their `k`-color induced
vertex-Ramsey classes `ℛ_{ind}^k(H₁) ≠ ℛ_{ind}^k(H₂)` are distinct (already witnessed inside
finite nonempty simple graphs).

## Main declarations

- `Papers.arxiv_2610_03704.exists_fin_inducedVertexRamsey_ne`: existence of a finite nonempty
  graph `G : SimpleGraph (Fin m)` (`0 < m`) separating the `k`-color induced vertex-Ramsey
  properties of any two non-isomorphic finite nonempty graphs `H₁` and `H₂` for every `k ≥ 1`.
- `Papers.arxiv_2610_03704.inducedVertexRamseyClass_ne`: distinctness of `k`-color induced
  vertex-Ramsey classes `inducedVertexRamseyClass.{u} k H₁ ≠ inducedVertexRamseyClass.{u} k H₂`
  (and finite subclasses) for non-isomorphic finite nonempty graphs `H₁` and `H₂` when `k ≥ 1`.
- `Papers.arxiv_2610_03704.nonIsomorphic_distinct_vertexRamseyClasses`: unified main theorem
  establishing `vertexRamseyClass.{u} k H₁ ≠ vertexRamseyClass.{u} k H₂` and
  `inducedVertexRamseyClass.{u} k H₁ ≠ inducedVertexRamseyClass.{u} k H₂` (together with their
  finite restrictions) for all non-isomorphic finite nonempty graphs `H₁`, `H₂` and `k ≥ 1`.
- `Papers.arxiv_2610_03704.nonIsomorphic_distinct_vertexRamseyClasses_witnesses`: concrete
  intended-domain instantiations on connected (`P₃` vs `C₃`) and disconnected (`2K₁` vs `K₂`)
  non-isomorphic graphs.

## Source correspondence

- `Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`):
  - Section 1 (`Introduction`), Theorem 1.1 (lines 148–150) and Section 3
    (lines 200–332): `exists_fin_inducedVertexRamsey_ne`,
    `inducedVertexRamseyClass_ne`, `nonIsomorphic_distinct_vertexRamseyClasses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03704

open SimpleGraph

universe u

section MainTheorem

private lemma exists_fin_inducedVertexRamsey_ne_one
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (hiso : ¬ Nonempty (H₁ ≃g H₂)) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧
      ¬ (G.IsInducedVertexRamsey (fun _ : Fin 1 ↦ H₁) ↔
        G.IsInducedVertexRamsey (fun _ : Fin 1 ↦ H₂)) := by
  classical
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  by_cases h₂₁ : H₂ ⊴ H₁
  · have hnot₁₂ : ¬ H₁ ⊴ H₂ := fun h₁₂ ↦
      hiso (iso_of_isIndContained_of_isIndContained h₁₂ h₂₁)
    let e₂ : Fin (Fintype.card W₂) ≃ W₂ := (Fintype.equivFin W₂).symm
    let hiso₂ : H₂.comap e₂ ≃g H₂ := Iso.comap e₂ H₂
    refine ⟨Fintype.card W₂, H₂.comap e₂, Fintype.card_pos, fun hiff ↦ ?_⟩
    have hR₂ : (H₂.comap e₂).IsInducedVertexRamsey (fun _ : Fin 1 ↦ H₂) :=
      hiso₂.isInducedVertexRamsey_iff.mpr (isInducedVertexRamsey_one_self H₂)
    have hR₁ : (H₂.comap e₂).IsInducedVertexRamsey (fun _ : Fin 1 ↦ H₁) := hiff.mpr hR₂
    have h₁_in : H₁ ⊴ H₂.comap e₂ :=
      (isInducedVertexRamsey_one_iff_isIndContained (H₂.comap e₂) H₁).mp hR₁
    exact hnot₁₂ (h₁_in.trans hiso₂.isIndContained)
  · let e₁ : Fin (Fintype.card W₁) ≃ W₁ := (Fintype.equivFin W₁).symm
    let hiso₁ : H₁.comap e₁ ≃g H₁ := Iso.comap e₁ H₁
    refine ⟨Fintype.card W₁, H₁.comap e₁, Fintype.card_pos, fun hiff ↦ ?_⟩
    have hR₁ : (H₁.comap e₁).IsInducedVertexRamsey (fun _ : Fin 1 ↦ H₁) :=
      hiso₁.isInducedVertexRamsey_iff.mpr (isInducedVertexRamsey_one_self H₁)
    have hR₂ : (H₁.comap e₁).IsInducedVertexRamsey (fun _ : Fin 1 ↦ H₂) := hiff.mp hR₁
    have h₂_in : H₂ ⊴ H₁.comap e₁ :=
      (isInducedVertexRamsey_one_iff_isIndContained (H₁.comap e₁) H₂).mp hR₂
    exact h₂₁ (h₂_in.trans hiso₁.isIndContained)

/-- For every integer `k ≥ 1` and any two non-isomorphic finite nonempty simple graphs `H₁` and
`H₂`, there exists a finite nonempty simple graph `G : SimpleGraph (Fin m)` (`0 < m`) such that
`G` is `k`-color induced vertex-Ramsey for one of `H₁, H₂` and not the other. -/
theorem exists_fin_inducedVertexRamsey_ne {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (hiso : ¬ Nonempty (H₁ ≃g H₂)) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧
      ¬ (G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) ↔
        G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂)) := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · exact exists_fin_inducedVertexRamsey_ne_one H₁ H₂ hiso
  · by_cases hconn_iff : H₁.Connected ↔ H₂.Connected
    · by_cases hconn₁ : H₁.Connected
      · exact exists_fin_inducedVertexRamsey_ne_of_connected hk2 H₁ H₂
          hconn₁ (hconn_iff.mp hconn₁) hiso
      · have hconn₂ : ¬ H₂.Connected := fun h₂ ↦ hconn₁ (hconn_iff.mpr h₂)
        have hc₁ : H₁ᶜ.Connected := connected_compl_of_not_connected hconn₁
        have hc₂ : H₂ᶜ.Connected := connected_compl_of_not_connected hconn₂
        have hisoc : ¬ Nonempty (H₁ᶜ ≃g H₂ᶜ) := fun ⟨e⟩ ↦
          hiso ⟨⟨e.toEquiv, fun {u v} ↦ by
            by_cases huv : u = v
            · subst huv; simp
            · have h := e.map_adj_iff (v := u) (w := v)
              exact not_iff_not.mp (by simpa [huv] using h)⟩⟩
        obtain ⟨m, G, hm, hsep⟩ :=
          exists_fin_inducedVertexRamsey_ne_of_connected hk2 H₁ᶜ H₂ᶜ hc₁ hc₂ hisoc
        refine ⟨m, Gᶜ, hm, fun hiff ↦ hsep ?_⟩
        have h1 : Gᶜ.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) ↔
            G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁ᶜ) := by
          simpa only [compl_compl] using
            (isInducedVertexRamsey_compl_iff (G := G) (H := fun _ : Fin k ↦ H₁ᶜ))
        have h2 : Gᶜ.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂) ↔
            G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂ᶜ) := by
          simpa only [compl_compl] using
            (isInducedVertexRamsey_compl_iff (G := G) (H := fun _ : Fin k ↦ H₂ᶜ))
        exact h1.symm.trans (hiff.trans h2)
    · exact exists_fin_inducedVertexRamsey_ne_of_connected_xor hk hconn_iff

/-- For every integer `k ≥ 1` and any two non-isomorphic finite nonempty simple graphs `H₁` and
`H₂`, their `k`-color induced vertex-Ramsey classes (and finite `k`-color induced vertex-Ramsey
classes) in universe `u` are distinct: `ℛ_{ind}^k(H₁) ≠ ℛ_{ind}^k(H₂)`. -/
theorem inducedVertexRamseyClass_ne {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (hiso : ¬ Nonempty (H₁ ≃g H₂)) :
    inducedVertexRamseyClass.{u} k H₁ ≠ inducedVertexRamseyClass.{u} k H₂ ∧
      finiteInducedVertexRamseyClass.{u} k H₁ ≠ finiteInducedVertexRamseyClass.{u} k H₂ := by
  obtain ⟨m, G, hm, hsep⟩ := exists_fin_inducedVertexRamsey_ne hk H₁ H₂ hiso
  exact inducedVertexRamseyClass_ne_of_fin_witness hm G hsep

/-- **Distinct vertex-Ramsey classes of non-isomorphic graphs.** For any positive integer `k ≥ 1`
and any two non-isomorphic finite nonempty simple graphs `H₁` and `H₂`, both their `k`-color
vertex-Ramsey classes `ℛ^k(H₁) ≠ ℛ^k(H₂)` and their `k`-color induced vertex-Ramsey classes
`ℛ_{ind}^k(H₁) ≠ ℛ_{ind}^k(H₂)` are distinct (and already differ on finite nonempty simple
graphs). -/
theorem nonIsomorphic_distinct_vertexRamseyClasses {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (hiso : ¬ Nonempty (H₁ ≃g H₂)) :
    vertexRamseyClass.{u} k H₁ ≠ vertexRamseyClass.{u} k H₂ ∧
      inducedVertexRamseyClass.{u} k H₁ ≠ inducedVertexRamseyClass.{u} k H₂ ∧
      finiteVertexRamseyClass.{u} k H₁ ≠ finiteVertexRamseyClass.{u} k H₂ ∧
      finiteInducedVertexRamseyClass.{u} k H₁ ≠ finiteInducedVertexRamseyClass.{u} k H₂ := by
  obtain ⟨hR, hR_fin⟩ := vertexRamseyClass_ne.{u} hk H₁ H₂ hiso
  obtain ⟨hRind, hRind_fin⟩ := inducedVertexRamseyClass_ne.{u} hk H₁ H₂ hiso
  exact ⟨hR, hRind, hR_fin, hRind_fin⟩

/-- Intended-domain instantiation verifying joint satisfiability of the main theorem hypotheses
and distinctness of both `k`-color vertex-Ramsey classes and `k`-color induced vertex-Ramsey
classes on connected (`P₃` vs `C₃`) and disconnected (`2K₁` vs `K₂`) non-isomorphic graphs for
every `k ≥ 1`. -/
theorem nonIsomorphic_distinct_vertexRamseyClasses_witnesses {k : ℕ} (hk : 1 ≤ k) :
    (vertexRamseyClass.{u} k (pathGraph 3) ≠ vertexRamseyClass.{u} k (cycleGraph 3) ∧
      inducedVertexRamseyClass.{u} k (pathGraph 3) ≠
        inducedVertexRamseyClass.{u} k (cycleGraph 3)) ∧
    (vertexRamseyClass.{u} k (⊥ : SimpleGraph (Fin 2)) ≠
        vertexRamseyClass.{u} k (⊤ : SimpleGraph (Fin 2)) ∧
      inducedVertexRamseyClass.{u} k (⊥ : SimpleGraph (Fin 2)) ≠
        inducedVertexRamseyClass.{u} k (⊤ : SimpleGraph (Fin 2))) := by
  have hnot_p3_c3 : ¬ Nonempty (pathGraph 3 ≃g cycleGraph 3) := by
    rintro ⟨e⟩
    have h := e.blockOrder_eq
    rw [blockOrder_pathGraph_three, blockOrder_cycleGraph_three] at h
    omega
  have hnot_bot_top : ¬ Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) := by
    rintro ⟨e⟩
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (e 0) (e 1) :=
      (e.injective.ne (by decide : (0 : Fin 2) ≠ 1))
    exact e.map_adj_iff.mp hadj
  obtain ⟨h1, h2, -, -⟩ :=
    nonIsomorphic_distinct_vertexRamseyClasses.{u} hk (pathGraph 3) (cycleGraph 3) hnot_p3_c3
  obtain ⟨h3, h4, -, -⟩ :=
    nonIsomorphic_distinct_vertexRamseyClasses.{u} hk
      (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) hnot_bot_top
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

end MainTheorem

end Papers.arxiv_2610_03704
