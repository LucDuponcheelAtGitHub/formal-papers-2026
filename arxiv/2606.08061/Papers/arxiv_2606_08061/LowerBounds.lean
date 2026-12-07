/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, Jan Petr,
   "Cheeger-type inequalities for the second largest spectral gap from $1$ of the normalized
   Laplacian", arXiv:2606.08061v1, https://arxiv.org/abs/2606.08061. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Papers.arxiv_2606_08061.Basic

/-!
# Lower Bounds for the Second Largest Spectral Gap and Ramanujan Graphs

This module formalizes Section 5 and the Ramanujan graph
characterization (`\eqref{eq:Ramanujan}`) from Beers–Mulas–Petr (`arXiv:2606.08061v2`) under
standard Lean axioms:

1. **Subset-quotient lower bound (`lowerBoundSubsetQuotient`)**:
   for every proper nonempty vertex subset `S`,
   `(vol(V) / vol(Sᶜ)) * h̃(S) - vol(S) / vol(Sᶜ) ≤ τ(G)²`,
   proved by evaluating `twoStepRayleigh` on the `degInner`-mean-zero step function taking value
   `1` on `S` and `-(vol(S) / vol(Sᶜ))` on `Sᶜ`.
2. **Complement symmetry and sharpness**:
   invariance under `S ↔ Sᶜ`, sharp attainment `τ(Kₙ) = (n - 1)⁻¹` via singletons on complete
   graphs `Kₙ` (`2 ≤ n`), and sharp attainment `1 = τ(G)²` on bipartite graphs and disconnected
   graphs.
3. **Two-step Cheeger lower bound**:
   `2 * h̃(G) - 1 ≤ τ(G)²`, sharp on every nonempty bipartite graph without isolated vertices.
4. **Ramanujan graphs (`isRamanujanGraph`, `\eqref{eq:Ramanujan}`)**:
   adjacency-eigenvalue definition `max_{μᵢ ≠ ±d} |μᵢ| ≤ 2 √(d - 1)` on canonical
   `SimpleGraph.adjEigenvalues`, normalized-Laplacian equivalence
   `max_{λᵢ ≠ 0, 2} |1 - λᵢ| ≤ 2 √(d - 1) / d`, and spectral-gap characterization
   `isRamanujanGraph G d ↔ τ(G) ≤ 2 √(d - 1) / d` on connected non-bipartite `d`-regular graphs
   (`1 ≤ d`), yielding `τ(G)² ≤ 4(d - 1) / d²` and `h̃(G) ≤ 1 / 2 + 2(d - 1) / d²`.

## Main declarations

- `Papers.arxiv_2606_08061.lowerBoundSubsetQuotient`,
  `Papers.arxiv_2606_08061.lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap`,
  `Papers.arxiv_2606_08061.max_lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap`,
  `Papers.arxiv_2606_08061.lowerBoundSubsetQuotient_compl_eq`,
  `Papers.arxiv_2606_08061.lowerBoundSubsetQuotient_top_singleton_eq_sq_secondLargestSpectralGap`,
  `Papers.arxiv_2606_08061.lowerBoundSubsetQuotient_bipartite_eq_one`,
  `Papers.arxiv_2606_08061.lowerBoundSubsetQuotient_not_connected_eq_one`.
- `Papers.arxiv_2606_08061.two_mul_twoStepCheegerConstant_sub_one_le_sq_secondLargestSpectralGap`,
  and `two_mul_twoStepCheegerConstant_sub_one_eq_sq_secondLargestSpectralGap_of_isBipartite`.
- `Papers.arxiv_2606_08061.normLapEigenvalue_eq_one_sub_adjEigenvalues_div`,
  `Papers.arxiv_2606_08061.isRamanujanGraph`,
  `Papers.arxiv_2606_08061.isRamanujanGraph_iff_normLapEigenvalue`,
  `Papers.arxiv_2606_08061.isRamanujanGraph_iff_secondLargestSpectralGap_le`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_le_of_isRamanujanGraph`.

## Source correspondence

Corresponds to Section 1 (`\eqref{eq:Ramanujan}`, `Cheeger.tex:112-125`) and Section 5
(`\label{section:lower}`, `Cheeger.tex:769-952`) of `Cheeger.tex` (`arXiv:2606.08061v2`):
- `\label{thm:lower}`, and Remark 5.7.

## Formalization Notes

None.
-/

public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2606_08061

section SubsetLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The subset-quotient expression `(vol(V) / vol(Sᶜ)) * h̃(S) - vol(S) / vol(Sᶜ)` bounding `τ(G)²`
from below for a proper nonempty vertex subset `S`. -/
noncomputable def lowerBoundSubsetQuotient (S : Finset V) : ℝ :=
  ((G.vol Finset.univ : ℝ) / (G.vol Sᶜ : ℝ)) * twoStepExpansion G S -
    (G.vol S : ℝ) / (G.vol Sᶜ : ℝ)

/-- Definitional expansion of `lowerBoundSubsetQuotient`. -/
theorem lowerBoundSubsetQuotient_def (S : Finset V) :
    lowerBoundSubsetQuotient G S =
      ((G.vol Finset.univ : ℝ) / (G.vol Sᶜ : ℝ)) * twoStepExpansion G S -
        (G.vol S : ℝ) / (G.vol Sᶜ : ℝ) := by rfl

private lemma compl_nonempty_of_ne_univ {S : Finset V} (hSn : S ≠ Finset.univ) :
    Sᶜ.Nonempty := by
  refine Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hSn ?_
  ext x
  have hx := Finset.notMem_empty x
  rw [← h0, Finset.mem_compl] at hx
  exact iff_of_true (not_not.mp hx) (Finset.mem_univ x)

private lemma degInner_stepFunction_one {S : Finset V} (hSc_pos : (0 : ℝ) < G.vol Sᶜ) :
    let α : ℝ := (G.vol S : ℝ) / (G.vol Sᶜ : ℝ)
    let f : V → ℝ := fun v ↦ if v ∈ S then 1 else -α
    G.degInner f 1 = 0 := by
  intro α f
  have hα_mul : α * (G.vol Sᶜ : ℝ) = (G.vol S : ℝ) := div_mul_cancel₀ _ hSc_pos.ne'
  rw [G.degInner_def, ← Finset.sum_add_sum_compl S]
  have h1 : ∑ v ∈ S, f v * (1 : V → ℝ) v * (G.degree v : ℝ) = (G.vol S : ℝ) := by
    rw [show (∑ v ∈ S, f v * (1 : V → ℝ) v * (G.degree v : ℝ)) =
        ∑ v ∈ S, (G.degree v : ℝ) from
      Finset.sum_congr rfl fun v hv ↦ by simp [f, hv], ← Nat.cast_sum, ← G.vol_def]
  have h2 : ∑ v ∈ Sᶜ, f v * (1 : V → ℝ) v * (G.degree v : ℝ) = -α * (G.vol Sᶜ : ℝ) := by
    rw [show (∑ v ∈ Sᶜ, f v * (1 : V → ℝ) v * (G.degree v : ℝ)) =
        ∑ v ∈ Sᶜ, (-α) * (G.degree v : ℝ) from
      Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv],
      ← Finset.mul_sum, ← Nat.cast_sum, ← G.vol_def]
  rw [h1, h2, neg_mul, hα_mul, add_neg_cancel]

private lemma degInner_stepFunction_self {S : Finset V} (hSc_pos : (0 : ℝ) < G.vol Sᶜ) :
    let α : ℝ := (G.vol S : ℝ) / (G.vol Sᶜ : ℝ)
    let f : V → ℝ := fun v ↦ if v ∈ S then 1 else -α
    G.degInner f f = (1 + α) * (G.vol S : ℝ) := by
  intro α f
  have hα_mul : α * (G.vol Sᶜ : ℝ) = (G.vol S : ℝ) := div_mul_cancel₀ _ hSc_pos.ne'
  rw [G.degInner_def, ← Finset.sum_add_sum_compl S]
  have h1 : ∑ v ∈ S, f v * f v * (G.degree v : ℝ) = (G.vol S : ℝ) := by
    rw [show (∑ v ∈ S, f v * f v * (G.degree v : ℝ)) =
        ∑ v ∈ S, (G.degree v : ℝ) from
      Finset.sum_congr rfl fun v hv ↦ by simp [f, hv], ← Nat.cast_sum, ← G.vol_def]
  have h2 : ∑ v ∈ Sᶜ, f v * f v * (G.degree v : ℝ) = α * (G.vol S : ℝ) := by
    rw [show (∑ v ∈ Sᶜ, f v * f v * (G.degree v : ℝ)) =
        ∑ v ∈ Sᶜ, (α * α) * (G.degree v : ℝ) from
      Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv],
      ← Finset.mul_sum, ← Nat.cast_sum, ← G.vol_def, mul_assoc, hα_mul]
  rw [h1, h2]
  ring

private lemma neighbor_sum_stepFunction (S : Finset V) (α : ℝ) (w : V) :
    (∑ v ∈ G.neighborFinset w, (if v ∈ S then (1 : ℝ) else -α)) =
      (1 + α) * (G.degreeIn S w : ℝ) - α * (G.degree w : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset w) (· ∈ S)]
  have h1 : ∑ v ∈ (G.neighborFinset w).filter (· ∈ S), (if v ∈ S then (1 : ℝ) else -α) =
      (G.degreeIn S w : ℝ) := by
    have hcongr : ∑ v ∈ (G.neighborFinset w).filter (· ∈ S), (if v ∈ S then (1 : ℝ) else -α) =
        ∑ _v ∈ (G.neighborFinset w).filter (· ∈ S), (1 : ℝ) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    have hfilt : (G.neighborFinset w).filter (· ∈ S) = G.neighborFinsetIn S w := by
      ext v; simp [G.mem_neighborFinsetIn, G.mem_neighborFinset, and_comm]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt, ← G.degreeIn_def]
  have h2 : ∑ v ∈ (G.neighborFinset w).filter (· ∉ S), (if v ∈ S then (1 : ℝ) else -α) =
      -α * ((G.degree w : ℝ) - (G.degreeIn S w : ℝ)) := by
    have hcongr : ∑ v ∈ (G.neighborFinset w).filter (· ∉ S), (if v ∈ S then (1 : ℝ) else -α) =
        ∑ _v ∈ (G.neighborFinset w).filter (· ∉ S), (-α) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    have hfilt : (G.neighborFinset w).filter (· ∉ S) = G.neighborFinsetIn Sᶜ w := by
      ext v; simp [G.mem_neighborFinsetIn, G.mem_neighborFinset, and_comm]
    have hle : G.degreeIn S w ≤ G.degree w := by
      rw [G.degreeIn_def, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun x hx ↦
        (G.mem_neighborFinset w x).mpr (G.mem_neighborFinsetIn.mp hx).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm, hfilt, ← G.degreeIn_def,
      degreeIn_compl G S w, Nat.cast_sub hle]
  rw [h1, h2]
  ring

private lemma lowerBoundSubsetQuotient_eq_twoStepRayleigh_stepFunction
    (hdeg : ∀ v : V, 0 < G.degree v) {S : Finset V} (hS : S.Nonempty) (hSn : S ≠ Finset.univ) :
    let α : ℝ := (G.vol S : ℝ) / (G.vol Sᶜ : ℝ)
    let f : V → ℝ := fun v ↦ if v ∈ S then 1 else -α
    lowerBoundSubsetQuotient G S = twoStepRayleigh G f := by
  intro α f
  have hSc_ne : Sᶜ.Nonempty := compl_nonempty_of_ne_univ hSn
  have hS_pos : (0 : ℝ) < G.vol S := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hS)
  have hSc_pos : (0 : ℝ) < G.vol Sᶜ := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSc_ne)
  have hvol_univ : (G.vol Finset.univ : ℝ) = (G.vol S : ℝ) + (G.vol Sᶜ : ℝ) := by
    exact_mod_cast (G.vol_add_vol_compl S).symm
  have h1α : 1 + α = (G.vol Finset.univ : ℝ) / (G.vol Sᶜ : ℝ) := by
    dsimp only [α]
    rw [hvol_univ, one_add_div hSc_pos.ne', add_comm]
  have hα_pos : 0 < α := div_pos hS_pos hSc_pos
  have h1α_pos : 0 < 1 + α := by linarith
  rw [twoStepRayleigh_eq_sum G hdeg f]
  have hden : (∑ w : V, (G.degree w : ℝ) * f w ^ 2) = (1 + α) * (G.vol S : ℝ) := by
    have hself := degInner_stepFunction_self G hSc_pos
    dsimp only at hself
    rw [G.degInner_def] at hself
    calc ∑ w : V, (G.degree w : ℝ) * f w ^ 2
        = ∑ w : V, f w * f w * (G.degree w : ℝ) := Finset.sum_congr rfl fun w _ ↦ by ring
      _ = (1 + α) * (G.vol S : ℝ) := hself
  have hnum : (∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2) =
      (1 + α) ^ 2 * ((G.vol S : ℝ) * twoStepExpansion G S) +
        α ^ 2 * (G.vol Finset.univ : ℝ) - 2 * α * (1 + α) * (G.vol S : ℝ) := by
    have hterm : ∀ w : V,
        (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2 =
          (1 + α) ^ 2 * ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) +
            α ^ 2 * (G.degree w : ℝ) - 2 * α * (1 + α) * (G.degreeIn S w : ℝ) := fun w ↦ by
      rw [neighbor_sum_stepFunction G S α w]
      have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
      field_simp [hdw]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_deg : ∑ w : V, (G.degree w : ℝ) = (G.vol Finset.univ : ℝ) := by
      rw [G.vol_def, Nat.cast_sum]
    have hsum_degIn : ∑ w : V, (G.degreeIn S w : ℝ) = (G.vol S : ℝ) := by
      rw [← Nat.cast_sum, sum_degreeIn_eq_vol G S]
    have hexp : (G.vol S : ℝ) * twoStepExpansion G S =
        ∑ w : V, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) := by
      rw [twoStepExpansion_def, one_div, mul_inv_cancel_left₀ hS_pos.ne']
    rw [hexp, hsum_deg, hsum_degIn]
  rw [hnum, hden, lowerBoundSubsetQuotient_def]
  have hden_ne : (1 + α) * (G.vol S : ℝ) ≠ 0 := mul_ne_zero h1α_pos.ne' hS_pos.ne'
  rw [eq_div_iff hden_ne]
  have hα_mul : α * (G.vol Sᶜ : ℝ) = (G.vol S : ℝ) := div_mul_cancel₀ _ hSc_pos.ne'
  have h1α_mul : (1 + α) * (G.vol Sᶜ : ℝ) = (G.vol Finset.univ : ℝ) := by
    rw [h1α]
    exact div_mul_cancel₀ _ hSc_pos.ne'
  calc (((G.vol Finset.univ : ℝ) / (G.vol Sᶜ : ℝ)) * twoStepExpansion G S -
          (G.vol S : ℝ) / (G.vol Sᶜ : ℝ)) * ((1 + α) * (G.vol S : ℝ))
      = ((1 + α) * twoStepExpansion G S - α) * ((1 + α) * (G.vol S : ℝ)) := by
        rw [h1α]
    _ = (1 + α) ^ 2 * ((G.vol S : ℝ) * twoStepExpansion G S) +
          α * ((1 + α) * (G.vol S : ℝ)) - 2 * α * (1 + α) * (G.vol S : ℝ) := by
        ring
    _ = (1 + α) ^ 2 * ((G.vol S : ℝ) * twoStepExpansion G S) +
          α ^ 2 * ((1 + α) * (G.vol Sᶜ : ℝ)) - 2 * α * (1 + α) * (G.vol S : ℝ) := by
        have hsq : α ^ 2 * ((1 + α) * (G.vol Sᶜ : ℝ)) = α * ((1 + α) * (G.vol S : ℝ)) := by
          calc α ^ 2 * ((1 + α) * (G.vol Sᶜ : ℝ))
              = α * (1 + α) * (α * (G.vol Sᶜ : ℝ)) := by ring
            _ = α * ((1 + α) * (G.vol S : ℝ)) := by rw [hα_mul]; ring
        rw [hsq]
    _ = (1 + α) ^ 2 * ((G.vol S : ℝ) * twoStepExpansion G S) +
          α ^ 2 * (G.vol Finset.univ : ℝ) - 2 * α * (1 + α) * (G.vol S : ℝ) := by
        rw [h1α_mul]

/-- Lower bound on `τ(G)²` in terms of any proper nonempty subset `S`:
`(vol(V) / vol(Sᶜ)) * h̃(S) - vol(S) / vol(Sᶜ) ≤ τ(G)²`. -/
theorem lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) {S : Finset V} (hS : S.Nonempty) (hSn : S ≠ Finset.univ) :
    lowerBoundSubsetQuotient G S ≤ secondLargestSpectralGap G ^ 2 := by
  have hSc_ne : Sᶜ.Nonempty := compl_nonempty_of_ne_univ hSn
  have hSc_pos : (0 : ℝ) < G.vol Sᶜ := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSc_ne)
  rw [lowerBoundSubsetQuotient_eq_twoStepRayleigh_stepFunction G hdeg hS hSn]
  exact twoStepRayleigh_le_sq_secondLargestSpectralGap G hdeg
    (degInner_stepFunction_one G hSc_pos)

/-- Maximum form of the subset-quotient lower bound:
`max_{∅ ≠ S ⊂neq V} ((vol(V) / vol(Sᶜ)) * h̃(S) - vol(S) / vol(Sᶜ)) ≤ τ(G)²`. -/
theorem max_lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    let properSubsets : Finset (Finset V) :=
      Finset.univ.filter fun S ↦ S.Nonempty ∧ S ≠ Finset.univ
    have hne : (properSubsets.image (lowerBoundSubsetQuotient G)).Nonempty := by
      have hcard := two_le_card_of_forall_degree_pos G hdeg
      obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
      refine ⟨lowerBoundSubsetQuotient G {u}, Finset.mem_image.mpr ⟨{u}, ?_, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty u, fun h ↦ ?_⟩
      have hv : v ∈ ({u} : Finset V) := h ▸ Finset.mem_univ v
      exact huv (Finset.mem_singleton.mp hv).symm
    (properSubsets.image (lowerBoundSubsetQuotient G)).max' hne ≤
      secondLargestSpectralGap G ^ 2 := by
  intro properSubsets hne
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  obtain ⟨S, hS_mem, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hS, hSn⟩ := (Finset.mem_filter.mp hS_mem).2
  exact lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap G hdeg hS hSn

/-- Complement symmetry of the subset-quotient lower bound (`S ↔ Sᶜ`). -/
theorem lowerBoundSubsetQuotient_compl_eq
    (hdeg : ∀ v : V, 0 < G.degree v) {S : Finset V} (hS : S.Nonempty) (hSn : S ≠ Finset.univ) :
    lowerBoundSubsetQuotient G Sᶜ = lowerBoundSubsetQuotient G S := by
  have hSc_ne : Sᶜ.Nonempty := compl_nonempty_of_ne_univ hSn
  have hSc_n : Sᶜ ≠ Finset.univ := fun h ↦ by
    have hempty : S = ∅ := by
      calc S = (Sᶜ)ᶜ := (compl_compl S).symm
        _ = (Finset.univ : Finset V)ᶜ := by rw [h]
        _ = ∅ := Finset.compl_univ
    exact Finset.nonempty_iff_ne_empty.mp hS hempty
  have hS_pos : (0 : ℝ) < G.vol S := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hS)
  have hSc_pos : (0 : ℝ) < G.vol Sᶜ := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSc_ne)
  rw [lowerBoundSubsetQuotient_eq_twoStepRayleigh_stepFunction G hdeg hSc_ne hSc_n,
    lowerBoundSubsetQuotient_eq_twoStepRayleigh_stepFunction G hdeg hS hSn]
  let α : ℝ := (G.vol S : ℝ) / (G.vol Sᶜ : ℝ)
  have hα_ne : α ≠ 0 := (div_pos hS_pos hSc_pos).ne'
  let f : V → ℝ := fun v ↦ if v ∈ S then 1 else -α
  have hfun : (fun v ↦ if v ∈ Sᶜ then (1 : ℝ) else -((G.vol Sᶜ : ℝ) / (G.vol (Sᶜ)ᶜ : ℝ))) =
      (-α⁻¹) • f := by
    ext v
    simp only [compl_compl, Pi.smul_apply, smul_eq_mul, f, α]
    by_cases hv : v ∈ S
    · simp only [Finset.mem_compl, hv, not_true_eq_false, ↓reduceIte, mul_one]
      field_simp [hS_pos.ne', hSc_pos.ne']
    · simp only [Finset.mem_compl, hv, not_false_eq_true, ↓reduceIte]
      field_simp [hS_pos.ne', hSc_pos.ne']
  rw [hfun]
  exact twoStepRayleigh_smul G (neg_ne_zero.mpr (inv_ne_zero hα_ne)) f

end SubsetLowerBound

section SharpnessAndCorollary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharpness of the subset-quotient lower bound on complete graphs `Kₙ` (`2 ≤ n`):
`τ(Kₙ) = (n - 1)⁻¹`, and every singleton `{x}` attains
`lowerBoundSubsetQuotient Kₙ {x} = τ(Kₙ)² = ((n - 1)⁻¹)²`. -/
theorem lowerBoundSubsetQuotient_top_singleton_eq_sq_secondLargestSpectralGap
    {n : ℕ} (hn : 2 ≤ n) :
    let G : SimpleGraph (Fin n) := ⊤
    secondLargestSpectralGap G = 1 / ((n : ℝ) - 1) ∧
      lowerBoundSubsetQuotient G {⟨0, by omega⟩} = secondLargestSpectralGap G ^ 2 ∧
      secondLargestSpectralGap G ^ 2 = (1 / ((n : ℝ) - 1)) ^ 2 := by
  intro G
  have hdeg_eq : ∀ v : Fin n, G.degree v = n - 1 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hnbr : G.neighborFinset v = Finset.univ.erase v := by
      ext w; simp [G, ne_comm]
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ v : Fin n, 0 < G.degree v := fun v ↦ by rw [hdeg_eq v]; omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hwalk : ∀ f : Fin n → ℝ, G.degInner f 1 = 0 →
      G.normWalkMatrix *ᵥ f = (-(1 / ((n : ℝ) - 1))) • f := by
    intro f hf1
    have hsum0 : ∑ v : Fin n, f v = 0 := by
      rw [G.degInner_def] at hf1
      have hcongr : ∑ v : Fin n, f v * (1 : Fin n → ℝ) v * (G.degree v : ℝ) =
          ((n : ℝ) - 1) * ∑ v : Fin n, f v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [Pi.one_apply, mul_one, hdeg_eq v, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      rw [hcongr] at hf1
      exact (mul_eq_zero.mp hf1).resolve_left hn1_pos.ne'
    ext u
    rw [G.normWalkMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hdeg_eq u,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hnbr : G.neighborFinset u = Finset.univ.erase u := by
      ext w; simp [G, ne_comm]
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)] at hsum0
    have herase : ∑ v ∈ Finset.univ.erase u, f v = -f u := eq_neg_of_add_eq_zero_right hsum0
    rw [hnbr, herase]
    field_simp [hn1_pos.ne']
  have hray : ∀ f : Fin n → ℝ, f ≠ 0 → G.degInner f 1 = 0 →
      twoStepRayleigh G f = (1 / ((n : ℝ) - 1)) ^ 2 := by
    intro f hf0 hf1
    have hw := hwalk f hf1
    rw [twoStepRayleigh_def, twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f, hw,
      Matrix.mulVec_smul, hw, smul_smul, G.degInner_smul_left,
      mul_div_cancel_right₀ _ (G.degInner_self_pos_of_ne_zero hdeg hf0).ne']
    ring
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f, hf0, hf1, hfeq⟩ := exists_degInner_one_eq_zero_twoStepRayleigh_eq G hdeg
  have htau_sq : secondLargestSpectralGap G ^ 2 = (1 / ((n : ℝ) - 1)) ^ 2 :=
    hfeq.symm.trans (hray f hf0 hf1)
  have htau : secondLargestSpectralGap G = 1 / ((n : ℝ) - 1) :=
    (sq_eq_sq₀ (secondLargestSpectralGap_nonneg G) (by positivity)).mp htau_sq
  let x₀ : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := {x₀}
  have hvolS : (G.vol S : ℝ) = (n : ℝ) - 1 := by
    simp only [S, G.vol_singleton, hdeg_eq x₀, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hvolV : (G.vol Finset.univ : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [G.vol_def, Nat.cast_sum]
    simp_rw [hdeg_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp; ring
  have hvolSc : (G.vol Sᶜ : ℝ) = ((n : ℝ) - 1) ^ 2 := by
    have hadd : (G.vol S : ℝ) + (G.vol Sᶜ : ℝ) = (G.vol Finset.univ : ℝ) := by
      exact_mod_cast G.vol_add_vol_compl S
    rw [hvolS, hvolV] at hadd
    linarith [show (n : ℝ) * ((n : ℝ) - 1) - ((n : ℝ) - 1) = ((n : ℝ) - 1) ^ 2 by ring]
  have hdegIn_x0 : G.degreeIn S x₀ = 0 := by
    rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact G.loopless.irrefl x₀
  have hdegIn_ne : ∀ w : Fin n, w ≠ x₀ → G.degreeIn S w = 1 := fun w hw ↦ by
    rw [G.degreeIn_def, G.neighborFinsetIn_def]
    have hfilt : S.filter (G.Adj w) = {x₀} := by
      ext y
      simp only [S, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ (by simpa [G] using hw)⟩⟩
    rw [hfilt, Finset.card_singleton]
  have hexp : twoStepExpansion G S = 1 / ((n : ℝ) - 1) := by
    rw [twoStepExpansion_def, hvolS, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
      hdegIn_x0]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_add]
    have hsum : ∑ w ∈ Finset.univ.erase x₀,
        ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) = 1 := by
      have hcongr : ∑ w ∈ Finset.univ.erase x₀,
          ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
          ∑ _w ∈ Finset.univ.erase x₀, (1 / ((n : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [hdegIn_ne w (Finset.mem_erase.mp hw).1, hdeg_eq w,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        norm_num
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      exact mul_one_div_cancel hn1_pos.ne'
    rw [hsum, mul_one]
  have hquot : lowerBoundSubsetQuotient G S = (1 / ((n : ℝ) - 1)) ^ 2 := by
    rw [lowerBoundSubsetQuotient_def, hvolV, hvolS, hvolSc, hexp]
    field_simp [hn1_pos.ne']
    ring
  exact ⟨htau, hquot.trans htau_sq.symm, htau_sq⟩

private lemma bipartite_class_props [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) (c : G.Coloring (Fin 2)) :
    let S : Finset V := Finset.univ.filter fun v ↦ c v = 0
    S.Nonempty ∧ S ≠ Finset.univ ∧ G.vol S = G.vol Sᶜ ∧
      2 * G.vol S ≤ G.vol Finset.univ ∧ twoStepExpansion G S = 1 ∧
      lowerBoundSubsetQuotient G S = 1 := by
  intro S
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hadj_color : ∀ u v : V, G.Adj u v → (c u = 0 ↔ c v = 1) := fun u v hadj ↦ by
    have hne : c u ≠ c v := c.valid hadj
    rcases h01 (c u) with hu | hu <;> rcases h01 (c v) with hv | hv <;> simp [hu, hv] at hne ⊢
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg v₀
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hpos
  have hadj₀₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp hv₁
  have hSne : S.Nonempty := by
    rcases h01 (c v₀) with h0 | h1
    · exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    · have hc1 : c v₁ = 0 := (hadj_color v₁ v₀ hadj₀₁.symm).mpr h1
      exact ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩⟩
  have hSc_ne : Sᶜ.Nonempty := by
    rcases h01 (c v₀) with h0 | h1
    · have hc1 : c v₁ = 1 := (hadj_color v₀ v₁ hadj₀₁).mp h0
      exact ⟨v₁, Finset.mem_compl.mpr (by simp [S, hc1])⟩
    · exact ⟨v₀, Finset.mem_compl.mpr (by simp [S, h1])⟩
  have hSn : S ≠ Finset.univ := fun h ↦ by
    obtain ⟨w, hw⟩ := hSc_ne
    rw [h, Finset.compl_univ] at hw
    exact Finset.notMem_empty w hw
  have hdegIn_in : ∀ w ∈ S, G.degreeIn S w = 0 := fun w hw ↦ by
    have hcw : c w = 0 := (Finset.mem_filter.mp hw).2
    rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hadj
    have hcu : c u = 0 := (Finset.mem_filter.mp hu).2
    have hcu1 : c u = 1 := (hadj_color w u hadj).mp hcw
    rw [hcu] at hcu1
    exact zero_ne_one hcu1
  have hdegIn_out : ∀ w ∈ Sᶜ, G.degreeIn S w = G.degree w := fun w hw ↦ by
    have hcw : c w = 1 := by
      have hne0 : c w ≠ 0 := by simpa [S] using Finset.mem_compl.mp hw
      exact (h01 (c w)).resolve_left hne0
    rw [G.degreeIn_def, G.neighborFinsetIn_def, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨(hadj_color u w hadj.symm).mpr hcw, hadj⟩⟩
  have hvol_eq : G.vol S = G.vol Sᶜ := by
    rw [← sum_degreeIn_eq_vol G S, ← Finset.sum_add_sum_compl S, G.vol_def]
    have h1 : ∑ w ∈ S, G.degreeIn S w = 0 := Finset.sum_eq_zero hdegIn_in
    have h2 : ∑ w ∈ Sᶜ, G.degreeIn S w = ∑ w ∈ Sᶜ, G.degree w := Finset.sum_congr rfl hdegIn_out
    rw [h1, h2, zero_add]
  have hvol_half : 2 * G.vol S ≤ G.vol Finset.univ := by
    have hadd := G.vol_add_vol_compl S
    omega
  have hS_pos : (0 : ℝ) < G.vol S := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSne)
  have hexp : twoStepExpansion G S = 1 := by
    rw [twoStepExpansion_def, ← Finset.sum_add_sum_compl S]
    have h1 : ∑ w ∈ S, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by simp [hdegIn_in w hw]
    have h2 : ∑ w ∈ Sᶜ, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) = (G.vol Sᶜ : ℝ) := by
      rw [G.vol_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [hdegIn_out w hw]
      have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
      field_simp [hdw]
    rw [h1, h2, zero_add, ← hvol_eq, one_div, inv_mul_cancel₀ hS_pos.ne']
  have hquot : lowerBoundSubsetQuotient G S = 1 := by
    have hvol_univ : (G.vol Finset.univ : ℝ) = 2 * (G.vol S : ℝ) := by
      have hadd := G.vol_add_vol_compl S
      rw [← hvol_eq, ← two_mul] at hadd
      exact_mod_cast hadd.symm
    have hvolSc : (G.vol Sᶜ : ℝ) = (G.vol S : ℝ) := by exact_mod_cast hvol_eq.symm
    rw [lowerBoundSubsetQuotient_def, hvol_univ, hvolSc, hexp]
    field_simp [hS_pos.ne']
    ring
  exact ⟨hSne, hSn, hvol_eq, hvol_half, hexp, hquot⟩

/-- Sharpness of `lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap` on bipartite graphs:
for any `2`-coloring `c` of a nonempty graph without isolated vertices,
the color class `S = {v | c v = 0}` attains `lowerBoundSubsetQuotient G S = 1 = τ(G)²`. -/
theorem lowerBoundSubsetQuotient_bipartite_eq_one [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) (c : G.Coloring (Fin 2)) :
    let S : Finset V := Finset.univ.filter fun v ↦ c v = 0
    lowerBoundSubsetQuotient G S = 1 ∧ secondLargestSpectralGap G ^ 2 = 1 := by
  intro S
  obtain ⟨hSne, hSn, _, _, _, hquot⟩ := bipartite_class_props G hdeg c
  have hge : 1 ≤ secondLargestSpectralGap G ^ 2 :=
    hquot ▸ lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap G hdeg hSne hSn
  have hle : secondLargestSpectralGap G ^ 2 ≤ 1 := by
    have h1 := secondLargestSpectralGap_le_one G
    have h0 := secondLargestSpectralGap_nonneg G
    nlinarith
  exact ⟨hquot, le_antisymm hle hge⟩

/-- Sharpness of `lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap` on disconnected graphs:
for any nonempty disconnected graph without isolated vertices, some proper subset
`S ∈ halfVolumeSubsets G` attains `lowerBoundSubsetQuotient G S = 1 = τ(G)²`. -/
theorem lowerBoundSubsetQuotient_not_connected_eq_one [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) (hnot : ¬ G.Connected) :
    ∃ S ∈ halfVolumeSubsets G,
      S ≠ Finset.univ ∧ lowerBoundSubsetQuotient G S = 1 ∧ secondLargestSpectralGap G ^ 2 = 1 := by
  obtain ⟨C, hCne, hCn, hcutC⟩ := G.exists_edgeCutCount_eq_zero_of_not_connected hnot
  have hCc_ne : Cᶜ.Nonempty := compl_nonempty_of_ne_univ hCn
  have hCc_n : Cᶜ ≠ Finset.univ := fun h ↦ by
    obtain ⟨u, hu⟩ := hCne
    have hu' : u ∈ Cᶜ := h ▸ Finset.mem_univ u
    exact (Finset.mem_compl.mp hu') hu
  obtain ⟨S, hSne, hSn, hvol_le, hcut⟩ :
      ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧
        G.vol S ≤ G.vol Sᶜ ∧ G.edgeCutCount S = 0 := by
    by_cases hle : G.vol C ≤ G.vol Cᶜ
    · exact ⟨C, hCne, hCn, hle, hcutC⟩
    · refine ⟨Cᶜ, hCc_ne, hCc_n, ?_, (G.edgeCutCount_compl C).trans hcutC⟩
      rw [compl_compl]
      omega
  have hS_mem : S ∈ halfVolumeSubsets G := (mem_halfVolumeSubsets G).mpr
    ⟨hSne, by have := G.vol_add_vol_compl S; omega⟩
  have hno_cross : ∀ u ∈ S, ∀ v, v ∉ S → ¬ G.Adj u v := fun u hu v hv hadj ↦ by
    have hempty := Finset.card_eq_zero.mp (G.edgeCutCount_eq_card_filter S ▸ hcut)
    exact Finset.filter_eq_empty_iff.mp hempty (Finset.mem_univ (u, v)) ⟨hu, hv, hadj⟩
  have hdegIn_in : ∀ w ∈ S, G.degreeIn S w = G.degree w := fun w hw ↦ by
    rw [G.degreeIn_def, G.neighborFinsetIn_def, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [Finset.mem_filter, G.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨by_contra fun hv ↦ hno_cross w hw v hv hadj, hadj⟩⟩
  have hdegIn_out : ∀ w ∈ Sᶜ, G.degreeIn S w = 0 := fun w hw ↦ by
    rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hadj
    exact hno_cross u hu w (Finset.mem_compl.mp hw) hadj.symm
  have hS_pos : (0 : ℝ) < G.vol S := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSne)
  have hSc_ne : Sᶜ.Nonempty := compl_nonempty_of_ne_univ hSn
  have hSc_pos : (0 : ℝ) < G.vol Sᶜ := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSc_ne)
  have hexp : twoStepExpansion G S = 1 := by
    rw [twoStepExpansion_def, ← Finset.sum_add_sum_compl S]
    have h1 : ∑ w ∈ S, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) = (G.vol S : ℝ) := by
      rw [G.vol_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [hdegIn_in w hw]
      have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
      field_simp [hdw]
    have h2 : ∑ w ∈ Sᶜ, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by simp [hdegIn_out w hw]
    rw [h1, h2, add_zero, one_div, inv_mul_cancel₀ hS_pos.ne']
  have hquot : lowerBoundSubsetQuotient G S = 1 := by
    have hvol_univ : (G.vol Finset.univ : ℝ) = (G.vol S : ℝ) + (G.vol Sᶜ : ℝ) := by
      exact_mod_cast (G.vol_add_vol_compl S).symm
    rw [lowerBoundSubsetQuotient_def, hvol_univ, hexp]
    field_simp [hSc_pos.ne']
    ring
  have hge : 1 ≤ secondLargestSpectralGap G ^ 2 :=
    hquot ▸ lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap G hdeg hSne hSn
  have hle : secondLargestSpectralGap G ^ 2 ≤ 1 := by
    have h1 := secondLargestSpectralGap_le_one G
    have h0 := secondLargestSpectralGap_nonneg G
    nlinarith
  exact ⟨S, hS_mem, hSn, hquot, le_antisymm hle hge⟩

/-- Lower bound on `τ(G)²` in terms of the two-step Cheeger constant `h̃(G)`:
`2 * h̃(G) - 1 ≤ τ(G)²`. -/
theorem two_mul_twoStepCheegerConstant_sub_one_le_sq_secondLargestSpectralGap [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    2 * twoStepCheegerConstant G - 1 ≤ secondLargestSpectralGap G ^ 2 := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  obtain ⟨S, hS_mem, hS_eq⟩ := exists_halfVolumeSubsets_eq_twoStepCheegerConstant G hcard
  obtain ⟨hS, hvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
  have hvol_le : G.vol S ≤ G.vol Sᶜ := by
    have hadd := G.vol_add_vol_compl S
    omega
  have hSn : S ≠ Finset.univ := fun hu ↦ by
    have hv : 0 < G.vol Finset.univ :=
      G.vol_pos_of_nonempty hdeg ⟨‹Nonempty V›.some, Finset.mem_univ _⟩
    rw [hu] at hvol
    omega
  have hSc_ne : Sᶜ.Nonempty := compl_nonempty_of_ne_univ hSn
  have hSc_pos : (0 : ℝ) < G.vol Sᶜ := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSc_ne)
  let α : ℝ := (G.vol S : ℝ) / (G.vol Sᶜ : ℝ)
  have hα_le_one : α ≤ 1 := (div_le_one hSc_pos).mpr (Nat.cast_le.mpr hvol_le)
  have hvol_univ : (G.vol Finset.univ : ℝ) / (G.vol Sᶜ : ℝ) = 1 + α := by
    have hadd : (G.vol Finset.univ : ℝ) = (G.vol S : ℝ) + (G.vol Sᶜ : ℝ) := by
      exact_mod_cast (G.vol_add_vol_compl S).symm
    dsimp only [α]
    rw [hadd, one_add_div hSc_pos.ne', add_comm]
  have hh_le_one : twoStepExpansion G S ≤ 1 := by
    rw [twoStepExpansion_eq_twoStepRayleigh_indicator G hdeg S]
    exact twoStepRayleigh_le_one G _
  have hstep : 2 * twoStepExpansion G S - 1 ≤ lowerBoundSubsetQuotient G S := by
    rw [lowerBoundSubsetQuotient_def, hvol_univ]
    have hmul : α * (twoStepExpansion G S - 1) ≥ 1 * (twoStepExpansion G S - 1) :=
      mul_le_mul_of_nonpos_right hα_le_one (sub_nonpos.mpr hh_le_one)
    linarith [show (1 + α) * twoStepExpansion G S - α =
      twoStepExpansion G S + α * (twoStepExpansion G S - 1) by ring]
  rw [← hS_eq]
  exact hstep.trans (lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap G hdeg hS hSn)

/-- Sharpness of `two_mul_twoStepCheegerConstant_sub_one_le_sq_secondLargestSpectralGap` on any
nonempty bipartite graph without isolated vertices (`2 * h̃(G) - 1 = τ(G)² = 1`). -/
theorem two_mul_twoStepCheegerConstant_sub_one_eq_sq_secondLargestSpectralGap_of_isBipartite
    [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) (hbip : G.IsBipartite) :
    2 * twoStepCheegerConstant G - 1 = secondLargestSpectralGap G ^ 2 ∧
      secondLargestSpectralGap G ^ 2 = 1 := by
  obtain ⟨c⟩ := hbip
  obtain ⟨hSne, _, _, hvol_half, hexp, _⟩ := bipartite_class_props G hdeg c
  have htau_sq : secondLargestSpectralGap G ^ 2 = 1 :=
    (lowerBoundSubsetQuotient_bipartite_eq_one G hdeg c).2
  have hh_ge : 1 ≤ twoStepCheegerConstant G :=
    hexp ▸ twoStepExpansion_le_twoStepCheegerConstant G hSne hvol_half
  have hh_le : 2 * twoStepCheegerConstant G - 1 ≤ 1 :=
    htau_sq ▸ two_mul_twoStepCheegerConstant_sub_one_le_sq_secondLargestSpectralGap G hdeg
  exact ⟨by linarith, htau_sq⟩

end SharpnessAndCorollary

section RamanujanGraphs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On a `d`-regular graph with `1 ≤ d`, the normalized Laplacian and adjacency eigenvalues satisfy
`λᵢ = 1 - μᵢ / d`. -/
theorem normLapEigenvalue_eq_one_sub_adjEigenvalues_div {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (i : Fin (Fintype.card V)) :
    normLapEigenvalue G i = 1 - G.adjEigenvalues i / (d : ℝ) := by
  rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue,
    G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg hd i,
    G.eigenvalues₀_normAdjMatrix_eq (Nat.cast_pos.mpr (by omega : 0 < d)) i,
    G.adjEigenvalues_def]

/-- A `d`-regular simple graph is *Ramanujan* if every nontrivial adjacency eigenvalue
`μᵢ ∉ {d, -d}` satisfies `|μᵢ| ≤ 2 √(d - 1)`. -/
def isRamanujanGraph (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧
    ∀ i : Fin (Fintype.card V),
      G.adjEigenvalues i ≠ (d : ℝ) →
      G.adjEigenvalues i ≠ -(d : ℝ) →
      |G.adjEigenvalues i| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- Definitional expansion of `isRamanujanGraph`. -/
theorem isRamanujanGraph_def (d : ℕ) :
    isRamanujanGraph G d ↔
      G.IsRegularOfDegree d ∧
        ∀ i : Fin (Fintype.card V),
          G.adjEigenvalues i ≠ (d : ℝ) →
          G.adjEigenvalues i ≠ -(d : ℝ) →
          |G.adjEigenvalues i| ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by rfl

/-- Normalized-Laplacian characterization of `d`-regular Ramanujan graphs (`1 ≤ d`):
every nontrivial normalized Laplacian eigenvalue `λᵢ ∉ {0, 2}` satisfies
`|1 - λᵢ| ≤ 2 √(d - 1) / d`. -/
theorem isRamanujanGraph_iff_normLapEigenvalue {d : ℕ} (hd : 1 ≤ d) :
    isRamanujanGraph G d ↔
      G.IsRegularOfDegree d ∧
        ∀ i : Fin (Fintype.card V),
          normLapEigenvalue G i ≠ 0 →
          normLapEigenvalue G i ≠ 2 →
          |1 - normLapEigenvalue G i| ≤ 2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [isRamanujanGraph_def]
  refine and_congr_right fun hreg ↦ forall_congr' fun i ↦ ?_
  have hlam := normLapEigenvalue_eq_one_sub_adjEigenvalues_div G hreg hd i
  have h0_iff : normLapEigenvalue G i = 0 ↔ G.adjEigenvalues i = (d : ℝ) := by
    rw [hlam, sub_eq_zero, eq_comm, div_eq_iff hd_ne, one_mul]
  have h2_iff : normLapEigenvalue G i = 2 ↔ G.adjEigenvalues i = -(d : ℝ) := by
    rw [hlam]
    constructor
    · intro h
      have hdiv : G.adjEigenvalues i / (d : ℝ) = -1 := by linarith
      rw [div_eq_iff hd_ne] at hdiv
      linarith
    · intro h
      rw [h, neg_div, div_self hd_ne]
      ring
  have habs : |1 - normLapEigenvalue G i| = |G.adjEigenvalues i| / (d : ℝ) := by
    rw [hlam, sub_sub_cancel, abs_div, abs_of_pos hd_pos]
  simp_rw [ne_eq, ← h0_iff, ← h2_iff, habs, div_le_div_iff_of_pos_right hd_pos]

private lemma normLapEigenvalue_ne_zero_and_ne_two_iff_pos_of_connected_not_isBipartite
    (hconn : G.Connected) (hnbip : ¬ G.IsBipartite) (hcard : 2 ≤ Fintype.card V)
    (i : Fin (Fintype.card V)) :
    (normLapEigenvalue G i ≠ 0 ∧ normLapEigenvalue G i ≠ 2) ↔ 0 < i.val := by
  have : Nonempty V := hconn.nonempty
  constructor
  · rintro ⟨h0, _⟩
    refine Nat.pos_of_ne_zero fun hi0 ↦ h0 ?_
    have hi : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
    rw [hi, normLapEigenvalue_zero_eq_zero G]
  · intro hi_pos
    have hne0 : normLapEigenvalue G i ≠ 0 := by
      have hi1 : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ i := Fin.mk_le_mk.mpr hi_pos
      have hμ1 : G.normAdjEigenvalue ⟨1, hcard⟩ < 1 :=
        hconn.normAdjEigenvalue_one_lt_one hcard
      have hμi : G.normAdjEigenvalue i ≤ G.normAdjEigenvalue ⟨1, hcard⟩ :=
        G.normAdjEigenvalue_antitone hi1
      rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue]
      linarith
    have hne2 : normLapEigenvalue G i ≠ 2 := by
      let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
      have hilast : i ≤ last := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.is_lt)
      have hlast_ne : G.normAdjEigenvalue last ≠ -1 :=
        mt (hconn.normAdjEigenvalue_last_eq_neg_one_iff hcard).mp hnbip
      have hlast_gt : -1 < G.normAdjEigenvalue last :=
        (G.neg_one_le_normAdjEigenvalue last).lt_of_ne' hlast_ne
      have hμi : G.normAdjEigenvalue last ≤ G.normAdjEigenvalue i :=
        G.normAdjEigenvalue_antitone hilast
      rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue]
      linarith
    exact ⟨hne0, hne2⟩

/-- Spectral-gap characterization of connected non-bipartite `d`-regular Ramanujan graphs
(`\eqref{eq:Ramanujan}`): `isRamanujanGraph G d ↔ τ(G) ≤ 2 √(d - 1) / d`. -/
theorem isRamanujanGraph_iff_secondLargestSpectralGap_le
    (hconn : G.Connected) (hnbip : ¬ G.IsBipartite) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    isRamanujanGraph G d ↔
      secondLargestSpectralGap G ≤ 2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) := by
  have : Nonempty V := hconn.nonempty
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg.degree_eq v]; omega
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_forall_degree_pos G hdeg
  rw [isRamanujanGraph_iff_normLapEigenvalue G hd]
  refine ⟨fun ⟨_, hram⟩ ↦ ?_, fun htau ↦ ⟨hreg, fun i h0 h2 ↦ ?_⟩⟩
  · obtain ⟨i, hi_pos, hi_eq⟩ :=
      exists_abs_one_sub_normLapEigenvalue_eq_secondLargestSpectralGap G hcard
    obtain ⟨h0, h2⟩ :=
      (normLapEigenvalue_ne_zero_and_ne_two_iff_pos_of_connected_not_isBipartite
        G hconn hnbip hcard i).mpr hi_pos
    exact hi_eq ▸ hram i h0 h2
  · have hi_pos : 0 < i.val :=
      (normLapEigenvalue_ne_zero_and_ne_two_iff_pos_of_connected_not_isBipartite
        G hconn hnbip hcard i).mp ⟨h0, h2⟩
    exact (abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G hi_pos).trans htau

/-- Upper bounds on `τ(G)²` and `h̃(G)` for connected non-bipartite `d`-regular Ramanujan graphs:
`τ(G)² ≤ 4(d - 1) / d²` and `h̃(G) ≤ 1 / 2 + 2(d - 1) / d²`. -/
theorem twoStepCheegerConstant_le_of_isRamanujanGraph
    (hconn : G.Connected) (hnbip : ¬ G.IsBipartite) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hram : isRamanujanGraph G d) :
    secondLargestSpectralGap G ^ 2 ≤ 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 ∧
      twoStepCheegerConstant G ≤ 1 / 2 + 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  have : Nonempty V := hconn.nonempty
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg.degree_eq v]; omega
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hd)
  have htau : secondLargestSpectralGap G ≤ 2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) :=
    (isRamanujanGraph_iff_secondLargestSpectralGap_le G hconn hnbip hreg hd).mp hram
  have htau_sq : secondLargestSpectralGap G ^ 2 ≤ 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    calc secondLargestSpectralGap G ^ 2
        ≤ (2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (secondLargestSpectralGap_nonneg G) htau 2
      _ = 4 * Real.sqrt ((d : ℝ) - 1) ^ 2 / (d : ℝ) ^ 2 := by ring
      _ = 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by rw [Real.sq_sqrt hd1]
  have hcheeger : 2 * twoStepCheegerConstant G - 1 ≤ 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 :=
    (two_mul_twoStepCheegerConstant_sub_one_le_sq_secondLargestSpectralGap G hdeg).trans htau_sq
  have hhalf : 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 = 2 * (2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2) := by ring
  exact ⟨htau_sq, by linarith⟩

end RamanujanGraphs

end Papers.arxiv_2606_08061
