module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Ken Ono, "Modularity of Point
   Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities", arXiv:2608.05480,
   https://arxiv.org/abs/2608.05480. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.FermionicSupernomial
public import Papers.arxiv_2608_05480.SemigroupQuadratic

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Schilling–Warnaar Supernomial Expansions and Two-Block Boundary Partitions

This module formalizes §2.1 and the boundary-partition / two-block setup of §3.3 in Kenny Lau
and Ken Ono, *"Modularity of Point Counts for the Curves $X^a = Y^b$: New Rogers–Ramanujan
Identities"* (`arXiv:2608.05480v1`) under standard Lean axioms: Figure 2 (`\label{fig:ssyt}`),
Proposition 2.1 (`\label{prop:tableau-supernomial}`), Remark 2.2 (`\label{rem:order-vs-content}`),
Proposition 2.3 (`\label{prop:SchillingA1}`), the boundary partition $\mu$ with
$\mu' = (r_1 + s, \dots, r_\ell + s)$, two-block row-length orderings, and level counts $a_i, z_i$.
-/

public section

namespace Papers.arxiv_2608_05480

open scoped Polynomial

/-! ### §2.1 Figure 2 and the Schilling–Warnaar supernomial expansions -/

/-- Staircase Young diagram of shape $\eta = (3, 2, 1)$ in Figure 2 (`\label{fig:ssyt}`). -/
def figTwoDiagram : YoungDiagram := YoungDiagram.ofRowLens [3, 2, 1] (by decide)

/-- Partition $\eta = (3, 2, 1) \vdash 6$ in Figure 2 (`\label{fig:ssyt}`). -/
noncomputable def figTwoShape : (6 : ℕ).Partition := figTwoDiagram.toPartition (by decide)

/-- Concrete semistandard Young tableau of shape $(3, 2, 1)$ and 0-indexed entries
`0, 1, 1` / `2, 2` / `3` (representing $1, 2, 2$ / $3, 3$ / $4$ in Figure 2). -/
def figTwoSSYT : SemistandardYoungTableau figTwoDiagram where
  entry i j := match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 2 | 1, 1 => 2 | 2, 0 => 3 | _, _ => 0
  row_weak' {i j1 j2} hlt hmem := by
    rw [figTwoDiagram, YoungDiagram.mem_ofRowLens] at hmem
    rcases hmem with ⟨hi, hj⟩; simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · change j2 < 3 at hj
      rcases (by omega : j2 = 1 ∨ j2 = 2) with rfl | rfl <;>
        rcases (by omega : j1 = 0 ∨ j1 = 1) with rfl | rfl <;> decide
    · change j2 < 2 at hj; rcases (by omega : j1 = 0 ∧ j2 = 1) with ⟨rfl, rfl⟩; decide
    · change j2 < 1 at hj; omega
  col_strict' {i1 i2 j} hlt hmem := by
    rw [figTwoDiagram, YoungDiagram.mem_ofRowLens] at hmem
    rcases hmem with ⟨hi, hj⟩; simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i2 = 1 ∨ i2 = 2) with rfl | rfl
    · change j < 2 at hj; have : i1 = 0 := by omega
      subst this; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
    · change j < 1 at hj; have hj0 : j = 0 := by omega
      subst hj0; rcases (by omega : i1 = 0 ∨ i1 = 1) with rfl | rfl <;> decide
  zeros' {i j} hnot := by
    rw [figTwoDiagram, YoungDiagram.mem_ofRowLens] at hnot
    match hi : i, hj : j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 2, 0 =>
      subst hi; subst hj; exact False.elim (hnot (by decide))
    | 0, _ + 3 | 1, _ + 2 | 2, _ + 1 | _ + 3, _ => rfl

/-- Verification of Figure 2 (`\label{fig:ssyt}`): row lengths `(3, 2, 1)`, content `(1, 2, 2, 1)`,
and positive Kostka number. -/
theorem figTwoSSYT_spec :
    figTwoDiagram.rowLen 0 = 3 ∧ figTwoDiagram.rowLen 1 = 2 ∧ figTwoDiagram.rowLen 2 = 1 ∧
      figTwoSSYT.content 0 = 1 ∧ figTwoSSYT.content 1 = 2 ∧
      figTwoSSYT.content 2 = 2 ∧ figTwoSSYT.content 3 = 1 ∧
      1 ≤ TauCeti.diagramKostkaNumber figTwoDiagram ⇑figTwoSSYT.content := by
  refine ⟨YoungDiagram.rowLen_ofRowLens (w := [3, 2, 1]) (hw := by decide) ⟨0, by decide⟩,
    YoungDiagram.rowLen_ofRowLens (w := [3, 2, 1]) (hw := by decide) ⟨1, by decide⟩,
    YoungDiagram.rowLen_ofRowLens (w := [3, 2, 1]) (hw := by decide) ⟨2, by decide⟩,
    by rw [SemistandardYoungTableau.content_apply]; decide,
    by rw [SemistandardYoungTableau.content_apply]; decide,
    by rw [SemistandardYoungTableau.content_apply]; decide,
    by rw [SemistandardYoungTableau.content_apply]; decide, ?_⟩
  rw [TauCeti.diagramKostkaNumber_def]
  have hne : Nonempty {T : SemistandardYoungTableau figTwoDiagram //
      ⇑T.content = ⇑figTwoSSYT.content} := ⟨⟨figTwoSSYT, rfl⟩⟩
  exact Nat.succ_le_of_lt (@Nat.card_pos _ hne _)

/-- **Proposition 2.1** (`\label{prop:tableau-supernomial}`, `\eqref{eq:tableau-supernomial}`):
for any partition $\mu \vdash d$, $M \le d$, and ordering `L` of `μ.parts`, both two-part
modified $q$-supernomials equal `schillingMultitableauPoly L M`, invariant under row swaps. -/
theorem prop_tableau_supernomial {d r M : ℕ} (μ : d.Partition) (hM : M ≤ d) {L : Fin r → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = μ.parts) (σ : Equiv.Perm (Fin r)) :
    SymmetricFunction.modifiedQSupernomial (SymmetricFunction.pairContent M (d - M)) μ =
        SymmetricFunction.schillingMultitableauPoly L M ∧
      SymmetricFunction.modifiedQSupernomial (SymmetricFunction.pairContent (d - M) M) μ =
        SymmetricFunction.schillingMultitableauPoly L M ∧
      SymmetricFunction.schillingMultitableauPoly (L ∘ σ) M =
        SymmetricFunction.schillingMultitableauPoly L M :=
  ⟨SymmetricFunction.modifiedQSupernomial_pairContent_symm_eq_schillingMultitableauPoly μ hM hL,
   SymmetricFunction.modifiedQSupernomial_pairContent_eq_schillingMultitableauPoly μ hM hL,
   SymmetricFunction.schillingMultitableauPoly_comp_perm L M σ⟩

/-- **Remark 2.2** (`\label{rem:order-vs-content}`): content symmetry permutes $w$, whereas row
order invariance permutes row lengths $L$ while shifting individual `schillingInv` counts. -/
theorem rem_order_vs_content :
    (∀ {d N : ℕ} (μ : d.Partition) (σ : Equiv.Perm (Fin N)) (w : ℕ → ℕ),
      SymmetricFunction.modifiedQSupernomial (SymmetricFunction.permContent σ w) μ =
        SymmetricFunction.modifiedQSupernomial w μ) ∧
    (∃ (L u : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)),
      u ∈ SymmetricFunction.schillingCountFinset L 1 ∧
      SymmetricFunction.schillingInv (L ∘ σ) (u ∘ σ) ≠ SymmetricFunction.schillingInv L u ∧
      SymmetricFunction.schillingMultitableauPoly (L ∘ σ) 1 =
        SymmetricFunction.schillingMultitableauPoly L 1) := by
  refine ⟨fun μ σ w ↦ SymmetricFunction.modifiedQSupernomial_permContent σ w μ,
    ![1, 2], ![0, 1], Equiv.swap 0 1,
    by simp [SymmetricFunction.mem_schillingCountFinset, Fin.forall_fin_two], ?_,
    SymmetricFunction.schillingMultitableauPoly_comp_perm ![1, 2] 1 (Equiv.swap 0 1)⟩
  rcases SymmetricFunction.schillingInv_swap_counterexample with ⟨h1, h2⟩
  rw [show (![1, 2] : Fin 2 → ℕ) ∘ Equiv.swap 0 1 = ![2, 1] by decide,
    show (![0, 1] : Fin 2 → ℕ) ∘ Equiv.swap 0 1 = ![1, 0] by decide, h1, h2]
  decide

/-- **Proposition 2.3** (`\label{prop:SchillingA1}`, `\eqref{eq:SchillingA1}`) in $\mathbb{Z}[q]$,
covering both $M \le d$ and supercritical $M > d$ vanishing. -/
theorem prop_schilling_A1_poly {d ℓ : ℕ} (μ : d.Partition)
    (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (M : ℕ) :
    SymmetricFunction.modifiedQSupernomial (SymmetricFunction.pairContent (d - M) M) μ =
        SymmetricFunction.fermionicSumA1 (Polynomial.X : ℤ[X])
          (YoungDiagram.ofPartition μ).colLen ℓ M ∧
      SymmetricFunction.modifiedQSupernomial (SymmetricFunction.pairContent M (d - M)) μ =
        SymmetricFunction.fermionicSumA1 (Polynomial.X : ℤ[X])
          (YoungDiagram.ofPartition μ).colLen ℓ M := by
  by_cases hM : M ≤ d
  · exact ⟨SymmetricFunction.modifiedQSupernomial_eq_fermionicSumA1 μ hℓ hM,
      SymmetricFunction.modifiedQSupernomial_pairContent_symm_eq_fermionicSumA1 μ hℓ hM⟩
  · have hgt : d < M := not_le.mp hM
    have h0 := SymmetricFunction.fermionicSumA1_eq_zero_of_gt (Polynomial.X : ℤ[X]) μ hℓ hgt
    exact ⟨h0 ▸ SymmetricFunction.modifiedQSupernomial_pairContent_eq_zero_of_add_ne μ (by omega),
      h0 ▸ SymmetricFunction.modifiedQSupernomial_pairContent_eq_zero_of_add_ne μ (by omega)⟩

/-- **Proposition 2.3** (`\label{prop:SchillingA1}`) evaluated at any `q : R`. -/
theorem prop_schilling_A1 {R : Type*} [CommRing R] (q : R) {d ℓ : ℕ} (μ : d.Partition)
    (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (M : ℕ) :
    Polynomial.eval₂ (Int.castRingHom R) q
        (SymmetricFunction.modifiedQSupernomial (SymmetricFunction.pairContent (d - M) M) μ) =
      SymmetricFunction.fermionicSumA1 q (YoungDiagram.ofPartition μ).colLen ℓ M ∧
    Polynomial.eval₂ (Int.castRingHom R) q
        (SymmetricFunction.modifiedQSupernomial (SymmetricFunction.pairContent M (d - M)) μ) =
      SymmetricFunction.fermionicSumA1 q (YoungDiagram.ofPartition μ).colLen ℓ M := by
  rcases prop_schilling_A1_poly μ hℓ M with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simpa only [Polynomial.coe_eval₂RingHom, SymmetricFunction.map_fermionicSumA1,
      Polynomial.eval₂_X] using congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q) h1
  · simpa only [Polynomial.coe_eval₂RingHom, SymmetricFunction.map_fermionicSumA1,
      Polynomial.eval₂_X] using congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q) h2

/-! ### §3.3 Boundary partition $\mu$ and two-block row-length tuples -/

/-- Total size $|\mu| = \sum_{i = 1}^\ell (r_i + s)$ (`\eqref{eq:muprime}`). -/
def boundarySize {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) : ℕ := ∑ i : Fin ℓ, (r i + s)

theorem boundarySize_def {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    boundarySize r s = ∑ i : Fin ℓ, (r i + s) := by rfl

private theorem sum_filter_ne_zero (t : Multiset ℕ) : (t.filter (· ≠ 0)).sum = t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => by_cases ha : a = 0 <;> simp [ha, ih]

private def conjugateBoundaryPartition {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    (boundarySize r s).Partition where
  parts := (Multiset.map (fun i : Fin ℓ ↦ r i + s) Finset.univ.val).filter (· ≠ 0)
  parts_pos {x} hx := Nat.pos_of_ne_zero (Multiset.mem_filter.mp hx).2
  parts_sum := by rw [sum_filter_ne_zero]; rfl

/-- Boundary partition $\mu \vdash \sum_{i = 1}^\ell (r_i + s)$ with $\mu' = (r_1 + s, \dots,
r_\ell + s)$ (`\eqref{eq:muprime}`). -/
noncomputable def boundaryPartition {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    (boundarySize r s).Partition :=
  (YoungDiagram.ofPartition (conjugateBoundaryPartition r s)).transpose.toPartition
    (by rw [YoungDiagram.card_transpose, YoungDiagram.card_ofPartition])

private theorem card_ge_rowLen_eq_colLen (Y : YoungDiagram) (k : ℕ) :
    (Finset.univ.filter fun j : Fin (Y.colLen 0) ↦ k + 1 ≤ Y.rowLen j).card =
      Y.colLen k :=
  (Finset.card_bij (t := Finset.range (Y.colLen k)) (fun (q : Fin (Y.colLen 0)) _ ↦ (q : ℕ))
    (fun _ hq ↦ Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hq).2)))
    (fun _ _ _ _ h ↦ Fin.ext h) fun q hq ↦
      ⟨⟨q, (Finset.mem_range.mp hq).trans_le (Y.colLen_anti 0 k (Nat.zero_le k))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hq))⟩, rfl⟩).trans
    (Finset.card_range _)

private theorem filter_ne_zero_map_eq_of_card_ge {m₁ m₂ : ℕ} (f₁ : Fin m₁ → ℕ)
    (f₂ : Fin m₂ → ℕ)
    (h : ∀ k : ℕ, (Finset.univ.filter fun p ↦ k + 1 ≤ f₁ p).card =
      (Finset.univ.filter fun p ↦ k + 1 ≤ f₂ p).card) :
    (Multiset.map f₁ Finset.univ.val).filter (· ≠ 0) =
      (Multiset.map f₂ Finset.univ.val).filter (· ≠ 0) := by
  have hcount : ∀ {m : ℕ} (f : Fin m → ℕ) (k : ℕ),
      ((Multiset.map f Finset.univ.val).filter (· ≠ 0)).count (k + 1) +
        (Finset.univ.filter fun p ↦ k + 2 ≤ f p).card =
      (Finset.univ.filter fun p ↦ k + 1 ≤ f p).card := fun f k ↦ by
    rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h0 ↦ absurd (Nat.succ_ne_zero k) h0,
      Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
    have hdisj : Disjoint (Finset.univ.filter fun p ↦ k + 1 = f p)
        (Finset.univ.filter fun p ↦ k + 2 ≤ f p) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  ext x; rcases x with _ | k
  · simp
  · have h1 := hcount f₁ k; have h2 := hcount f₂ k; have hk := h k; have hk1 := h (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl] at hk1; omega

private theorem ofPartition_conjugateBoundaryPartition {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    (s : ℕ) :
    YoungDiagram.ofPartition (conjugateBoundaryPartition r s) =
      YoungDiagram.ofRowLensFin (fun i : Fin ℓ ↦ r i + s)
        (fun _ _ h ↦ Nat.add_le_add_right (hr h) s) := by
  let hf : Antitone (fun i : Fin ℓ ↦ r i + s) := fun _ _ h ↦ Nat.add_le_add_right (hr h) s
  let Y' := YoungDiagram.ofRowLensFin (fun i : Fin ℓ ↦ r i + s) hf
  have hcard : Y'.card = boundarySize r s := YoungDiagram.card_ofRowLensFin _ hf
  suffices hpart : Y'.toPartition hcard = conjugateBoundaryPartition r s by
    rw [← hpart, YoungDiagram.ofPartition_toPartition]
  ext x
  rw [← SymmetricFunction.rowLen_filter_eq_parts (Y'.toPartition hcard),
    YoungDiagram.ofPartition_toPartition]
  change Multiset.count x ((Multiset.map (fun j : Fin (Y'.colLen 0) ↦ Y'.rowLen j)
      Finset.univ.val).filter (· ≠ 0)) =
    Multiset.count x ((Multiset.map (fun i : Fin ℓ ↦ r i + s) Finset.univ.val).filter (· ≠ 0))
  congr 1; refine filter_ne_zero_map_eq_of_card_ge _ _ fun k ↦ ?_
  have hc0 : Y'.colLen 0 ≤ ℓ := YoungDiagram.colLen_zero_ofRowLensFin_le _ hf
  refine Finset.card_bij (fun (j : Fin (Y'.colLen 0)) _ ↦ (⟨j.1, j.2.trans_le hc0⟩ : Fin ℓ))
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hrow := YoungDiagram.rowLen_ofRowLensFin (fun i ↦ r i + s) hf ⟨j.1, j.2.trans_le hc0⟩
      change Y'.rowLen j.1 = r ⟨j.1, j.2.trans_le hc0⟩ + s at hrow
      rw [← hrow]; exact (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    fun i hi ↦ ?_
  have hlt : (i : ℕ) < Y'.colLen 0 := by
    by_contra hge
    have h0 : Y'.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hge)
    rw [YoungDiagram.rowLen_ofRowLensFin _ hf i] at h0
    have := (Finset.mem_filter.mp hi).2; omega
  exact ⟨⟨i.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (YoungDiagram.rowLen_ofRowLensFin _ hf i).symm ▸ (Finset.mem_filter.mp hi).2⟩, rfl⟩

/-- Explicit Young diagram of `boundaryPartition r s` when `r` is antitone. -/
theorem ofPartition_boundaryPartition {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    YoungDiagram.ofPartition (boundaryPartition r s) =
      (YoungDiagram.ofRowLensFin (fun i : Fin ℓ ↦ r i + s)
        (fun _ _ h ↦ Nat.add_le_add_right (hr h) s)).transpose := by
  rw [boundaryPartition, YoungDiagram.ofPartition_toPartition,
    ofPartition_conjugateBoundaryPartition hr s]

/-- Conjugate column lengths `\eqref{eq:muprime}`: `(Y_μ)'_i = r_i + s` for `i : Fin ℓ`. -/
theorem colLen_boundaryPartition {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) (i : Fin ℓ) :
    (YoungDiagram.ofPartition (boundaryPartition r s)).colLen i = r i + s := by
  rw [ofPartition_boundaryPartition hr s, YoungDiagram.colLen_transpose]
  exact YoungDiagram.rowLen_ofRowLensFin (fun i ↦ r i + s) _ i

/-- Columns `j ≥ ℓ` of `boundaryPartition r s` are empty. -/
theorem colLen_boundaryPartition_of_le {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ)
    {j : ℕ} (hj : ℓ ≤ j) :
    (YoungDiagram.ofPartition (boundaryPartition r s)).colLen j = 0 := by
  rw [ofPartition_boundaryPartition hr s, YoungDiagram.colLen_transpose]
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hj

/-- Every row of `boundaryPartition r s` has length at most `ℓ`. -/
theorem rowLen_zero_boundaryPartition_le {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    (YoungDiagram.ofPartition (boundaryPartition r s)).rowLen 0 ≤ ℓ := by
  rw [ofPartition_boundaryPartition hr s, YoungDiagram.rowLen_transpose]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- Conjugate-column formula `\eqref{eq:coinv-def}`:
$n(\mu) = \sum_{i = 1}^\ell \binom{r_i + s}{2}$. -/
theorem rowWeight_boundaryPartition {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    (YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight =
      ∑ i : Fin ℓ, (r i + s).choose 2 := by
  rw [SymmetricFunction.rowWeight_eq_sum_choose_colLen (rowLen_zero_boundaryPartition_le hr s),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [colLen_boundaryPartition hr s i]

/-- Number of rows $r_1$ in the $\beta$-block ($0$ when $\ell = 0$). -/
def numBetaRows {ℓ : ℕ} (r : Fin ℓ → ℕ) : ℕ := if h : 0 < ℓ then r ⟨0, h⟩ else 0

theorem numBetaRows_def {ℓ : ℕ} (r : Fin ℓ → ℕ) :
    numBetaRows r = if h : 0 < ℓ then r ⟨0, h⟩ else 0 := by rfl

@[simp] theorem numBetaRows_zero (r : Fin 0 → ℕ) : numBetaRows r = 0 := by simp [numBetaRows_def]

/-- Weakly increasing row lengths of the $\beta$-block (`main.tex:1216–1217`). -/
def betaBlockLen {ℓ : ℕ} (r : Fin ℓ → ℕ) (p : Fin (numBetaRows r)) : ℕ :=
  (Finset.univ.filter fun i : Fin ℓ ↦ (Fin.rev p : ℕ) + 1 ≤ r i).card

theorem betaBlockLen_def {ℓ : ℕ} (r : Fin ℓ → ℕ) (p : Fin (numBetaRows r)) :
    betaBlockLen r p =
      (Finset.univ.filter fun i : Fin ℓ ↦ (Fin.rev p : ℕ) + 1 ≤ r i).card := by rfl

theorem monotone_betaBlockLen {ℓ : ℕ} (r : Fin ℓ → ℕ) : Monotone (betaBlockLen r) :=
  fun _ _ hp ↦ Finset.card_le_card fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Nat.add_le_add_right (Fin.rev_le_rev.mpr hp) 1).trans (Finset.mem_filter.mp hi).2⟩

theorem betaBlockLen_bounds {ℓ : ℕ} (r : Fin ℓ → ℕ) (p : Fin (numBetaRows r)) :
    1 ≤ betaBlockLen r p ∧ betaBlockLen r p ≤ ℓ := by
  have hℓ : 0 < ℓ := by
    by_contra h; have h0 : numBetaRows r = 0 := by simp [numBetaRows_def, h]
    exact Nat.not_lt_zero p.1 (p.isLt.trans_eq h0)
  have hp_lt : (Fin.rev p : ℕ) < r ⟨0, hℓ⟩ :=
    (Fin.rev p).isLt.trans_eq (by simp [numBetaRows_def, hℓ])
  exact ⟨Finset.card_pos.mpr ⟨⟨0, hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩,
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ)⟩

private theorem le_betaBlockLen_iff {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    (p : Fin (numBetaRows r)) (i : Fin ℓ) :
    (i : ℕ) + 1 ≤ betaBlockLen r p ↔ (Fin.rev p : ℕ) + 1 ≤ r i := by
  rw [betaBlockLen_def]; constructor
  · intro hcard; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun j : Fin ℓ ↦ (Fin.rev p : ℕ) + 1 ≤ r j) ⊆ Finset.Iio i :=
      fun j hj ↦ Finset.mem_Iio.mpr <| by
        by_contra hge; have := hr (not_lt.mp hge); have := (Finset.mem_filter.mp hj).2; omega
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega
  · intro hle
    exact (Fin.card_Iic i) ▸ Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans (hr (Finset.mem_Iic.mp hj))⟩

/-- Exactly $r_i$ rows of the $\beta$-block have length at least $i + 1$ (`main.tex:1227`). -/
theorem card_ge_betaBlockLen {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (i : Fin ℓ) :
    (Finset.univ.filter fun p : Fin (numBetaRows r) ↦ (i : ℕ) + 1 ≤ betaBlockLen r p).card =
      r i := by
  have hℓ : 0 < ℓ := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hri_le : r i ≤ numBetaRows r := by
    simp only [numBetaRows_def, hℓ, ↓reduceDIte]
    exact hr (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  refine (Finset.card_bij (t := Finset.range (r i)) (fun p _ ↦ (Fin.rev p : ℕ))
    (fun p hp ↦ Finset.mem_range.mpr ((le_betaBlockLen_iff hr p i).mp (Finset.mem_filter.mp hp).2))
    (fun _ _ _ _ h ↦ Fin.rev_injective (Fin.ext h)) fun k hk ↦ ?_).trans (Finset.card_range _)
  exact ⟨Fin.rev ⟨k, (Finset.mem_range.mp hk).trans_le hri_le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [le_betaBlockLen_iff hr, Fin.rev_rev]; exact Finset.mem_range.mp hk⟩, by simp⟩

/-- Two-block row lengths in the **minus** order ($\beta$-block followed by $s$-block). -/
def twoBlockLengthsMinus {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) : Fin (numBetaRows r + s) → ℕ :=
  Fin.append (betaBlockLen r) (fun _ : Fin s ↦ ℓ)

theorem twoBlockLengthsMinus_def {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    twoBlockLengthsMinus r s = Fin.append (betaBlockLen r) (fun _ : Fin s ↦ ℓ) := by rfl

/-- Two-block row lengths in the **plus** order ($s$-block followed by $\beta$-block). -/
def twoBlockLengthsPlus {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) : Fin (s + numBetaRows r) → ℕ :=
  Fin.append (fun _ : Fin s ↦ ℓ) (betaBlockLen r)

theorem twoBlockLengthsPlus_def {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    twoBlockLengthsPlus r s = Fin.append (fun _ : Fin s ↦ ℓ) (betaBlockLen r) := by rfl

/-- Block-swap permutation between `Fin (s + numBetaRows r)` and `Fin (numBetaRows r + s)`. -/
def twoBlockSwapEquiv {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    Fin (s + numBetaRows r) ≃ Fin (numBetaRows r + s) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).trans finSumFinEquiv

theorem twoBlockLengthsPlus_eq_comp_swap {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    twoBlockLengthsPlus r s = twoBlockLengthsMinus r s ∘ twoBlockSwapEquiv r s := by
  funext p; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective p <;>
    simp [twoBlockLengthsPlus_def, twoBlockLengthsMinus_def, twoBlockSwapEquiv, Fin.append_left,
      Fin.append_right]

private theorem card_ge_twoBlockMinus {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s k : ℕ) :
    (Finset.univ.filter fun p : Fin (numBetaRows r + s) ↦ k + 1 ≤ twoBlockLengthsMinus r s p).card =
      (YoungDiagram.ofPartition (boundaryPartition r s)).colLen k := by
  simp_rw [Finset.card_filter]; rw [Fin.sum_univ_add]
  simp only [twoBlockLengthsMinus_def, Fin.append_left, Fin.append_right, ← Finset.card_filter]
  by_cases hk : k < ℓ
  · rw [card_ge_betaBlockLen hr ⟨k, hk⟩, colLen_boundaryPartition hr s ⟨k, hk⟩,
      Finset.filter_true_of_mem fun _ _ ↦ Nat.succ_le_of_lt hk, Finset.card_univ, Fintype.card_fin]
  · have hge : ℓ ≤ k := not_lt.mp hk
    rw [colLen_boundaryPartition_of_le hr s hge,
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ↦ by
        have := (betaBlockLen_bounds r p).2; omega),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega)]

/-- Nonzero row lengths of `twoBlockLengthsMinus r s` form `(boundaryPartition r s).parts`. -/
theorem filter_twoBlockLengthsMinus_eq_parts {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    (Multiset.map (twoBlockLengthsMinus r s) Finset.univ.val).filter (· ≠ 0) =
      (boundaryPartition r s).parts := by
  rw [← SymmetricFunction.rowLen_filter_eq_parts (boundaryPartition r s)]
  exact filter_ne_zero_map_eq_of_card_ge _ _ fun k ↦
    (card_ge_twoBlockMinus hr s k).trans (card_ge_rowLen_eq_colLen _ k).symm

/-- Nonzero row lengths of `twoBlockLengthsPlus r s` form `(boundaryPartition r s).parts`. -/
theorem filter_twoBlockLengthsPlus_eq_parts {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    (Multiset.map (twoBlockLengthsPlus r s) Finset.univ.val).filter (· ≠ 0) =
      (boundaryPartition r s).parts := by
  have hval : (Finset.univ : Finset (Fin (s + numBetaRows r))).val.map
      (twoBlockSwapEquiv r s) = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv (twoBlockSwapEquiv r s))
  rw [twoBlockLengthsPlus_eq_comp_swap,
    ← Multiset.map_map (twoBlockLengthsMinus r s) (twoBlockSwapEquiv r s) Finset.univ.val, hval]
  exact filter_twoBlockLengthsMinus_eq_parts hr s

/-- Both block orderings share `schillingRowWeight = (YoungDiagram.ofPartition μ).rowWeight`. -/
theorem schillingRowWeight_twoBlock {ℓ : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    SymmetricFunction.schillingRowWeight (twoBlockLengthsMinus r s) =
        (YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight ∧
      SymmetricFunction.schillingRowWeight (twoBlockLengthsPlus r s) =
        (YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight := by
  have hparts := SymmetricFunction.rowLen_filter_eq_parts (boundaryPartition r s)
  have hY : SymmetricFunction.schillingRowWeight
      (fun j : Fin ((YoungDiagram.ofPartition (boundaryPartition r s)).colLen 0) ↦
        (YoungDiagram.ofPartition (boundaryPartition r s)).rowLen j) =
      (YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight := by
    rw [SymmetricFunction.schillingRowWeight_def, SymmetricFunction.rowWeight_eq_sum_min_rowLen]
  exact ⟨hY ▸ SymmetricFunction.schillingRowWeight_eq_of_filter_ne_zero_eq
      ((filter_twoBlockLengthsMinus_eq_parts hr s).trans hparts.symm),
    hY ▸ SymmetricFunction.schillingRowWeight_eq_of_filter_ne_zero_eq
      ((filter_twoBlockLengthsPlus_eq_parts hr s).trans hparts.symm)⟩

/-- Level-count vector $a_i = \#\{p \in \text{$s$-block} \mid u_p \ge i + 1\}$ (`main.tex:1223`). -/
def levelCountS (ℓ : ℕ) {s : ℕ} (ua : Fin s → ℕ) (i : Fin ℓ) : ℕ :=
  (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) + 1 ≤ ua p).card

theorem levelCountS_def (ℓ : ℕ) {s : ℕ} (ua : Fin s → ℕ) :
    levelCountS ℓ ua =
      fun i : Fin ℓ ↦ (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) + 1 ≤ ua p).card := by rfl

@[simp] theorem levelCountS_apply (ℓ : ℕ) {s : ℕ} (ua : Fin s → ℕ) (i : Fin ℓ) :
    levelCountS ℓ ua i = (Finset.univ.filter fun p : Fin s ↦ (i : ℕ) + 1 ≤ ua p).card := by rfl

/-- Level-count vector $z_i = \#\{p \in \text{$\beta$-block} \mid u_p \ge i + 1\}$
(`main.tex:1225`). -/
def levelCountBeta {ℓ : ℕ} {r : Fin ℓ → ℕ} (uz : Fin (numBetaRows r) → ℕ) (i : Fin ℓ) : ℕ :=
  (Finset.univ.filter fun p : Fin (numBetaRows r) ↦ (i : ℕ) + 1 ≤ uz p).card

theorem levelCountBeta_def {ℓ : ℕ} {r : Fin ℓ → ℕ} (uz : Fin (numBetaRows r) → ℕ) :
    levelCountBeta uz = fun i : Fin ℓ ↦
      (Finset.univ.filter fun p : Fin (numBetaRows r) ↦ (i : ℕ) + 1 ≤ uz p).card := by rfl

@[simp] theorem levelCountBeta_apply {ℓ : ℕ} {r : Fin ℓ → ℕ} (uz : Fin (numBetaRows r) → ℕ)
    (i : Fin ℓ) :
    levelCountBeta uz i =
      (Finset.univ.filter fun p : Fin (numBetaRows r) ↦ (i : ℕ) + 1 ≤ uz p).card := by rfl

/-- Admissibility (`\eqref{eq:domain}`) and `\eqref{eq:Mlevels}` for any two-block multitableau. -/
theorem admissibleAZ_and_sum_levelCounts {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    {ua : Fin s → ℕ} (hua : ∀ p, ua p ≤ ℓ)
    {uz : Fin (numBetaRows r) → ℕ} (huz : ∀ p, uz p ≤ betaBlockLen r p) :
    AdmissibleAZ r s (levelCountS ℓ ua) (levelCountBeta uz) ∧
      (∑ p : Fin s, ua p) + (∑ p : Fin (numBetaRows r), uz p) =
        ∑ i : Fin ℓ, (levelCountS ℓ ua i + levelCountBeta uz i) := by
  have hsum_bdd : ∀ {n : ℕ} (v : Fin n → ℕ) (_ : ∀ p, v p ≤ ℓ),
      ∑ p : Fin n, v p =
        ∑ i : Fin ℓ, (Finset.univ.filter fun p : Fin n ↦ (i : ℕ) + 1 ≤ v p).card :=
    fun {n} v hv ↦ by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k + 1 ≤ v p then (1 : ℕ) else 0) ℓ,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : (Finset.range ℓ).filter (fun k ↦ k + 1 ≤ v p) = Finset.range (v p) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := hv p; omega
      rw [hsub, Finset.card_range]
  rw [admissibleAZ_iff]
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [levelCountS_apply]; split_ifs
    · exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin s)
    · exact Finset.card_le_card fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hp).2; omega⟩
  · simp only [levelCountBeta_apply]; split_ifs
    · exact Finset.card_le_card fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hp).2; omega⟩
    · exact Nat.zero_le _
  · rw [levelCountBeta_apply, ← card_ge_betaBlockLen hr i]
    exact Finset.card_le_card fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans (huz p)⟩
  · rw [hsum_bdd ua hua, hsum_bdd uz fun p ↦ (huz p).trans (betaBlockLen_bounds r p).2,
      ← Finset.sum_add_distrib]; rfl

end Papers.arxiv_2608_05480
