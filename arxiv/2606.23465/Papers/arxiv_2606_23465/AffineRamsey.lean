module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Pi

/-!
# Affine Vector-Space Ramsey Theorem from Hales–Jewett

This module formalizes Appendix B.1 ("Affine Ramsey from Hales--Jewett",
`exposition.tex:639-660`) of Yuval Filmus,
*Boolean degree one functions on the Grassmann scheme* (`arXiv:2606.23465v2`), deriving the affine
vector-space Ramsey theorem over finite fields from the finitary Hales--Jewett theorem.

## Main declarations

- `Papers.arxiv_2606_23465.hales_jewett_fin`,
  `Papers.arxiv_2606_23465.hales_jewett_fin_nat`,
  `Papers.arxiv_2606_23465.hales_jewett_fin_alphabet`: finitary Hales--Jewett combinatorial-line
  theorems on `Fin m → Fin k` and `Fin m → α` for all `m ≥ N_HJ`.
- `Papers.arxiv_2606_23465.prodVecEquiv`,
  `Papers.arxiv_2606_23465.lineOrigin`,
  `Papers.arxiv_2606_23465.lineDir`,
  `Papers.arxiv_2606_23465.linearIndependent_lineDir`,
  `Papers.arxiv_2606_23465.lineOrigin_add_sum_lineDir`,
  `Papers.arxiv_2606_23465.finrank_span_lineDir`: affine basis construction extracting a
  shift vector `w₀` and `r` linearly independent direction vectors `w_vec` in `Fin (m * r) → F`
  from a combinatorial line in `Fin m → (Fin r → F)`.
- `Papers.arxiv_2606_23465.exists_mono_affine_subspace_fin`,
  `Papers.arxiv_2606_23465.exists_mono_affine_subspace_fin_nat`,
  `Papers.arxiv_2606_23465.exists_mono_affine_subspace_submodule`,
  `Papers.arxiv_2606_23465.exists_mono_affine_subspace_submodule_nat`: monochromatic
  `r`-dimensional affine subspaces on `Fin n → F` (`n ≥ N_ram`) and on any finite-dimensional
  `F`-vector space `W` of `finrank F W ≥ N₀`.

## Source correspondence

Corresponds to `exposition.tex` (`arXiv:2606.23465v2`), Appendix B.1 (`exposition.tex:639-660`):
- Proposition B.2 (Hales–Jewett, `exposition.tex:650-652`):
  `Papers.arxiv_2606_23465.hales_jewett_fin`,
  `Papers.arxiv_2606_23465.hales_jewett_fin_nat`,
  `Papers.arxiv_2606_23465.hales_jewett_fin_alphabet`.
- Proposition B.1 (`exposition.tex:644-646`): `Papers.arxiv_2606_23465.lineOrigin`,
  `Papers.arxiv_2606_23465.lineDir`,
  `Papers.arxiv_2606_23465.linearIndependent_lineDir`,
  `Papers.arxiv_2606_23465.lineOrigin_add_sum_lineDir`,
  `Papers.arxiv_2606_23465.exists_mono_affine_subspace_fin`,
  `Papers.arxiv_2606_23465.exists_mono_affine_subspace_fin_nat`,
  `Papers.arxiv_2606_23465.exists_mono_affine_subspace_submodule`,
  `Papers.arxiv_2606_23465.exists_mono_affine_subspace_submodule_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

/-! ### 1. Finitary Hales--Jewett Theorem on `Fin m → Fin k` -/

section HalesJewett

/-- Finitary **Hales--Jewett theorem** on `Fin m → Fin k`: for every alphabet size `k : ℕ` and
finite nonempty color palette `κ`, there exists a threshold `N_HJ : ℕ` such that for all `m ≥ N_HJ`
and every coloring `C : (Fin m → Fin k) → κ`, there is a monochromatic combinatorial line
`w : Combinatorics.Line (Fin k) (Fin m)` under `C`. -/
theorem hales_jewett_fin (k : ℕ) (κ : Type*) [Finite κ] [Nonempty κ] :
    ∃ N_HJ : ℕ, ∀ m ≥ N_HJ, ∀ C : (Fin m → Fin k) → κ,
      ∃ w : Combinatorics.Line (Fin k) (Fin m), w.IsMono C := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, fun m hm _ ↦ ?_⟩
    have hm_pos : 0 < m := hm
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    exact ⟨Combinatorics.Line.diagonal (Fin 0) (Fin m), Classical.arbitrary κ, fun x ↦ x.elim0⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    let a₀ : Fin k := ⟨0, hk_pos⟩
    obtain ⟨ι, hfin, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) κ
    let N₀ : ℕ := @Fintype.card ι hfin
    let e : ι ≃ Fin N₀ := @Fintype.equivFin ι hfin
    refine ⟨N₀, fun m hm C ↦ ?_⟩
    let pad : (ι → Fin k) → (Fin m → Fin k) := fun u j ↦
      if hj : j.1 < N₀ then u (e.symm ⟨j.1, hj⟩) else a₀
    obtain ⟨l, col, hl⟩ := hι (fun u ↦ C (pad u))
    have hproper : ∃ j : Fin m,
        (if hj : j.1 < N₀ then l.idxFun (e.symm ⟨j.1, hj⟩) else some a₀) = none := by
      obtain ⟨i₀, hi₀⟩ := l.proper
      refine ⟨Fin.castLE hm (e i₀), ?_⟩
      have hlt : (Fin.castLE hm (e i₀)).1 < N₀ := (e i₀).2
      rw [dite_eq_left hlt]
      have hfin_eq : (⟨(Fin.castLE hm (e i₀)).1, hlt⟩ : Fin N₀) = e i₀ := by ext; rfl
      rw [hfin_eq, e.symm_apply_apply, hi₀]
    refine ⟨⟨fun j ↦ if hj : j.1 < N₀ then l.idxFun (e.symm ⟨j.1, hj⟩) else some a₀,
      hproper⟩, col, fun x ↦ ?_⟩
    have hw_eq : (⟨fun j ↦ if hj : j.1 < N₀ then l.idxFun (e.symm ⟨j.1, hj⟩) else some a₀,
        hproper⟩ : Combinatorics.Line (Fin k) (Fin m)) x = pad (l x) := by
      ext j
      by_cases hj : j.1 < N₀
      · simp [hj, pad, Combinatorics.Line.coe_apply]
      · simp [hj, pad, Combinatorics.Line.coe_apply]
    rw [hw_eq]
    exact hl x

/-- Natural-number palette variant of the finitary Hales--Jewett theorem for `Fin c` colors
(`0 < c`). -/
theorem hales_jewett_fin_nat (k c : ℕ) (hc : 0 < c) :
    ∃ N_HJ : ℕ, ∀ m ≥ N_HJ, ∀ C : (Fin m → Fin k) → Fin c,
      ∃ w : Combinatorics.Line (Fin k) (Fin m), w.IsMono C := by
  have : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
  exact hales_jewett_fin k (Fin c)

/-- Alphabet-general finitary Hales--Jewett theorem on `Fin m → α` for any finite alphabet `α` and
finite nonempty color palette `κ`. -/
theorem hales_jewett_fin_alphabet (α κ : Type*) [Finite α] [Finite κ] [Nonempty κ] :
    ∃ N_HJ : ℕ, ∀ m ≥ N_HJ, ∀ C : (Fin m → α) → κ,
      ∃ w : Combinatorics.Line α (Fin m), w.IsMono C := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨N_HJ, hN⟩ := hales_jewett_fin (Fintype.card α) κ
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine ⟨N_HJ, fun m hm C ↦ ?_⟩
  obtain ⟨w', col, hw'⟩ := hN m hm (fun u ↦ C (e.symm ∘ u))
  refine ⟨w'.map e.symm, col, fun x ↦ ?_⟩
  have hx : (w'.map e.symm) x = e.symm ∘ w' (e x) := by
    simpa [Equiv.symm_apply_apply] using Combinatorics.Line.map_apply e.symm w' (e x)
  rw [hx]
  exact hw' (e x)

end HalesJewett

/-! ### 2. Affine Subspace Construction from Combinatorial Lines -/

section LineToAffine

/-- Canonical identification `(Fin m → Fin r → F) ≃ (Fin (m * r) → F)` induced by
`finProdFinEquiv`. -/
@[expose, nolint defsWithUnderscore]
def prodVecEquiv (F : Type*) (m r : ℕ) : (Fin m → Fin r → F) ≃ (Fin (m * r) → F) where
  toFun v k := v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun u q i := u (finProdFinEquiv (q, i))
  left_inv v := by ext q i; simp
  right_inv u := by ext k; exact congrArg u (finProdFinEquiv.apply_symm_apply k)

/-- Definitional characterization of `prodVecEquiv`. -/
lemma prodVecEquiv_def (F : Type*) (m r : ℕ) (v : Fin m → Fin r → F) (k : Fin (m * r)) :
    prodVecEquiv F m r v k = v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

/-- Evaluation of `prodVecEquiv` at coordinate `k : Fin (m * r)` in terms of `k.divNat` and
`k.modNat`. -/
@[simp, grind =]
lemma prodVecEquiv_apply (F : Type*) (m r : ℕ) (v : Fin m → Fin r → F) (k : Fin (m * r)) :
    prodVecEquiv F m r v k = v k.divNat k.modNat := rfl

/-- Evaluation of `prodVecEquiv` at the packed product index `finProdFinEquiv (q, i)`. -/
lemma prodVecEquiv_prod (F : Type*) (m r : ℕ) (v : Fin m → Fin r → F) (q : Fin m) (i : Fin r) :
    prodVecEquiv F m r v (finProdFinEquiv (q, i)) = v q i := by
  rw [prodVecEquiv_def]
  simp

/-- Evaluation of `(prodVecEquiv F m r).symm`. -/
lemma prodVecEquiv_symm_apply (F : Type*) (m r : ℕ) (u : Fin (m * r) → F) (q : Fin m)
    (i : Fin r) : (prodVecEquiv F m r).symm u q i = u (finProdFinEquiv (q, i)) := rfl

/-- The shift vector `w₀ : Fin (m * r) → F` associated with a combinatorial line
`w : Combinatorics.Line (Fin r → F) (Fin m)`, obtained by replacing stars (`none`) with `0` and
non-stars (`some a`) with `a`. -/
@[expose, nolint defsWithUnderscore]
def lineOrigin {F : Type*} [Zero F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) : Fin (m * r) → F :=
  fun k ↦
    let p := finProdFinEquiv.symm k
    (w.idxFun p.1).elim 0 fun a ↦ a p.2

/-- Definitional characterization of `lineOrigin`. -/
lemma lineOrigin_def {F : Type*} [Zero F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) :
    lineOrigin w = fun k ↦
      (w.idxFun (finProdFinEquiv.symm k).1).elim 0 fun a ↦ a (finProdFinEquiv.symm k).2 := rfl

/-- Coordinatewise evaluation of `lineOrigin`. -/
@[simp, grind =]
lemma lineOrigin_apply {F : Type*} [Zero F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) (k : Fin (m * r)) :
    lineOrigin w k = (w.idxFun k.divNat).elim 0 fun a ↦ a k.modNat := rfl

/-- Evaluation of `lineOrigin` at the packed product index `finProdFinEquiv (q, i)`. -/
lemma lineOrigin_prod {F : Type*} [Zero F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) (q : Fin m) (i : Fin r) :
    lineOrigin w (finProdFinEquiv (q, i)) = (w.idxFun q).elim 0 fun a ↦ a i := by
  rw [lineOrigin_def]
  simp

/-- The `i`-th direction vector `w_vec i : Fin (m * r) → F` associated with a combinatorial line
`w : Combinatorics.Line (Fin r → F) (Fin m)`, obtained by replacing non-stars (`some _`) with `0`
and stars (`none`) with the `i`-th standard basis vector `Pi.single i 1` of `Fin r → F`. -/
@[expose, nolint defsWithUnderscore]
def lineDir {F : Type*} [Zero F] [One F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) (i : Fin r) : Fin (m * r) → F :=
  fun k ↦
    let p := finProdFinEquiv.symm k
    (w.idxFun p.1).elim ((Pi.single i (1 : F) : Fin r → F) p.2) fun _ ↦ 0

/-- Definitional characterization of `lineDir`. -/
lemma lineDir_def {F : Type*} [Zero F] [One F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) (i : Fin r) :
    lineDir w i = fun k ↦
      (w.idxFun (finProdFinEquiv.symm k).1).elim
        ((Pi.single i (1 : F) : Fin r → F) (finProdFinEquiv.symm k).2) fun _ ↦ 0 := rfl

/-- Coordinatewise evaluation of `lineDir`. -/
@[simp, grind =]
lemma lineDir_apply {F : Type*} [Zero F] [One F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) (i : Fin r) (k : Fin (m * r)) :
    lineDir w i k =
      (w.idxFun k.divNat).elim ((Pi.single i (1 : F) : Fin r → F) k.modNat) fun _ ↦ 0 := rfl

/-- Evaluation of `lineDir` at the packed product index `finProdFinEquiv (q, j)`. -/
lemma lineDir_prod {F : Type*} [Zero F] [One F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) (i : Fin r) (q : Fin m) (j : Fin r) :
    lineDir w i (finProdFinEquiv (q, j)) =
      (w.idxFun q).elim ((Pi.single i (1 : F) : Fin r → F) j) fun _ ↦ 0 := by
  rw [lineDir_def]
  simp

/-- The direction vectors `lineDir w` are `F`-linearly independent, witnessed on any star
coordinate `q₀` given by `w.proper`. -/
theorem linearIndependent_lineDir {F : Type*} [Ring F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) :
    LinearIndependent F (lineDir w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨q₀, hq₀⟩ := w.proper
  have hcoord : ∑ j : Fin r, g j * lineDir w j (finProdFinEquiv (q₀, i)) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hg (finProdFinEquiv (q₀, i))
  have hsingle : ∑ j : Fin r, g j * lineDir w j (finProdFinEquiv (q₀, i)) = g i := by
    rw [Finset.sum_eq_single i]
    · rw [lineDir_prod, hq₀, Option.elim_none, Pi.single_eq_same, mul_one]
    · intro j _ hji
      rw [lineDir_prod, hq₀, Option.elim_none, Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  exact hsingle.symm.trans hcoord

/-- Affine parameterization of a combinatorial line: for every `α : Fin r → F`,
`lineOrigin w + ∑ i : Fin r, α i • lineDir w i` equals the image of `w α` under
`prodVecEquiv F m r`. -/
theorem lineOrigin_add_sum_lineDir {F : Type*} [Semiring F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) (α : Fin r → F) :
    lineOrigin w + ∑ i : Fin r, α i • lineDir w i = prodVecEquiv F m r (w α) := by
  ext k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lineOrigin_apply,
    lineDir_apply, prodVecEquiv_apply, Combinatorics.Line.coe_apply]
  cases hq : w.idxFun k.divNat with
  | none =>
    simp only [Option.elim_none, Option.getD_none, zero_add]
    rw [Finset.sum_eq_single k.modNat]
    · simp
    · intro i _ hik
      simp [Pi.single_eq_of_ne (Ne.symm hik)]
    · exact fun hk ↦ absurd (Finset.mem_univ k.modNat) hk
  | some a =>
    simp

/-- The span of `lineDir w` has dimension `r`. -/
theorem finrank_span_lineDir {F : Type*} [DivisionRing F] {m r : ℕ}
    (w : Combinatorics.Line (Fin r → F) (Fin m)) :
    Module.finrank F (Submodule.span F (Set.range (lineDir w))) = r := by
  simpa using finrank_span_eq_card (linearIndependent_lineDir w)

end LineToAffine

/-! ### 3. Affine Vector-Space Ramsey Theorem -/

section AffineRamsey

private def zeroPadLinearMap (F : Type*) [Semiring F] (N₀ n : ℕ) :
    (Fin N₀ → F) →ₗ[F] (Fin n → F) where
  toFun u k := if hk : k.1 < N₀ then u ⟨k.1, hk⟩ else 0
  map_add' u v := by ext k; by_cases hk : k.1 < N₀ <;> simp [hk]
  map_smul' a u := by ext k; by_cases hk : k.1 < N₀ <;> simp [hk]

private lemma zeroPadLinearMap_injective (F : Type*) [Semiring F] {N₀ n : ℕ} (h : N₀ ≤ n) :
    Function.Injective (zeroPadLinearMap F N₀ n) := by
  intro u v huv
  ext i
  have hi : (Fin.castLE h i).1 < N₀ := i.2
  have hcoord := congrFun huv (Fin.castLE h i)
  simpa [zeroPadLinearMap, hi] using hcoord

/-- Exact-dimension case of the affine vector-space Ramsey theorem: with `m = N_HJ(q^r, κ)` and
`N_ram = m * r`, every `κ`-coloring of `Fin (m * r) → F` admits a monochromatic `r`-dimensional
affine subspace `w₀ + span{w_vec_0, ..., w_vec_{r-1}}`. -/
private theorem exists_mono_affine_subspace_fin_exact
    (F : Type*) [Field F] [Finite F] (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ m : ℕ, ∀ C : (Fin (m * r) → F) → κ,
      ∃ (col : κ) (w₀ : Fin (m * r) → F) (w_vec : Fin r → Fin (m * r) → F),
        LinearIndependent F w_vec ∧
        ∀ α : Fin r → F, C (w₀ + ∑ i : Fin r, α i • w_vec i) = col := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨m, hm⟩ := hales_jewett_fin ((Fintype.card F) ^ r) κ
  have hcard : Fintype.card (Fin r → F) = (Fintype.card F) ^ r := by simp
  let e : (Fin r → F) ≃ Fin ((Fintype.card F) ^ r) :=
    (Fintype.equivFin (Fin r → F)).trans (finCongr hcard)
  refine ⟨m, fun C ↦ ?_⟩
  obtain ⟨w', col, hw'⟩ := hm m le_rfl (fun u ↦ C (prodVecEquiv F m r (e.symm ∘ u)))
  let w : Combinatorics.Line (Fin r → F) (Fin m) := w'.map e.symm
  refine ⟨col, lineOrigin w, lineDir w, linearIndependent_lineDir w, fun α ↦ ?_⟩
  have hwα : w α = e.symm ∘ w' (e α) := by
    simpa [w, Equiv.symm_apply_apply] using Combinatorics.Line.map_apply e.symm w' (e α)
  rw [lineOrigin_add_sum_lineDir w α, hwα]
  exact hw' (e α)

/-- **Affine vector-space Ramsey theorem** on `Fin n → F`: for any finite field `F`, finite
nonempty color palette `κ`, and dimension `r : ℕ`, there exists `N_ram : ℕ` such that for all
`n ≥ N_ram` and every coloring `C : (Fin n → F) → κ`, there exist a color `col : κ`, a shift
`w₀ : Fin n → F`, and `F`-linearly independent vectors `w_vec : Fin r → Fin n → F` whose affine
span `w₀ + span{w_vec_0, ..., w_vec_{r-1}}` is `col`-monochromatic. -/
theorem exists_mono_affine_subspace_fin
    (F : Type*) [Field F] [Finite F] (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ N_ram : ℕ, ∀ n ≥ N_ram, ∀ C : (Fin n → F) → κ,
      ∃ (col : κ) (w₀ : Fin n → F) (w_vec : Fin r → Fin n → F),
        LinearIndependent F w_vec ∧
        ∀ α : Fin r → F, C (w₀ + ∑ i : Fin r, α i • w_vec i) = col := by
  obtain ⟨m, hm⟩ := exists_mono_affine_subspace_fin_exact F κ r
  refine ⟨m * r, fun n hn C ↦ ?_⟩
  let emb : (Fin (m * r) → F) →ₗ[F] (Fin n → F) := zeroPadLinearMap F (m * r) n
  have hemb_inj : Function.Injective emb := zeroPadLinearMap_injective F hn
  obtain ⟨col, w₀, w_vec, hli, hmono⟩ := hm (fun u ↦ C (emb u))
  refine ⟨col, emb w₀, emb ∘ w_vec, hli.map' emb (LinearMap.ker_eq_bot.mpr hemb_inj), fun α ↦ ?_⟩
  have hsum : emb w₀ + ∑ i : Fin r, α i • (emb ∘ w_vec) i =
      emb (w₀ + ∑ i : Fin r, α i • w_vec i) := by
    rw [map_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul emb (α i) (w_vec i)).symm
  rw [hsum]
  exact hmono α

/-- Natural-number palette variant of `exists_mono_affine_subspace_fin` for `Fin c` colors
(`0 < c`). -/
theorem exists_mono_affine_subspace_fin_nat
    (F : Type*) [Field F] [Finite F] (c : ℕ) (hc : 0 < c) (r : ℕ) :
    ∃ N_ram : ℕ, ∀ n ≥ N_ram, ∀ C : (Fin n → F) → Fin c,
      ∃ (col : Fin c) (w₀ : Fin n → F) (w_vec : Fin r → Fin n → F),
        LinearIndependent F w_vec ∧
        ∀ α : Fin r → F, C (w₀ + ∑ i : Fin r, α i • w_vec i) = col := by
  have : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
  exact exists_mono_affine_subspace_fin F (Fin c) r

/-- Coordinate-free **affine vector-space Ramsey theorem**: for any finite field `F`, finite
nonempty color palette `κ`, and dimension `r : ℕ`, there exists `N₀ : ℕ` such that for any
finite-dimensional `F`-vector space `W` with `N₀ ≤ Module.finrank F W` and any coloring
`C : W → κ`, there exist a color `col : κ`, a shift `t : W`, and an `r`-dimensional subspace
`U : Submodule F W` (`Module.finrank F U = r`) such that `C (u + t) = col` for all `u ∈ U`. -/
theorem exists_mono_affine_subspace_submodule
    (F : Type*) [Field F] [Finite F] (κ : Type*) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ N₀ : ℕ, ∀ {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      N₀ ≤ Module.finrank F W → ∀ C : W → κ,
        ∃ (col : κ) (t : W) (U : Submodule F W),
          Module.finrank F U = r ∧ ∀ u ∈ U, C (u + t) = col := by
  obtain ⟨N₀, hN₀⟩ := exists_mono_affine_subspace_fin F κ r
  refine ⟨N₀, fun {W} _ _ _ hdim C ↦ ?_⟩
  let n : ℕ := Module.finrank F W
  have hfin : Module.finrank F (Fin n → F) = Module.finrank F W :=
    Module.finrank_fin_fun F
  let e : (Fin n → F) ≃ₗ[F] W := LinearEquiv.ofFinrankEq (Fin n → F) W hfin
  obtain ⟨col, w₀, w_vec, hli, hmono⟩ := hN₀ n hdim (fun v ↦ C (e v))
  let v_vec : Fin r → W := fun i ↦ e (w_vec i)
  have hv_li : LinearIndependent F v_vec :=
    hli.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  let U : Submodule F W := Submodule.span F (Set.range v_vec)
  refine ⟨col, e w₀, U, ?_, fun u hu ↦ ?_⟩
  · simpa [U] using finrank_span_eq_card hv_li
  · obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hu
    have hsum : (∑ i : Fin r, α i • v_vec i) + e w₀ =
        e (w₀ + ∑ i : Fin r, α i • w_vec i) := by
      rw [add_comm, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul e (α i) (w_vec i)).symm
    rw [hsum]
    exact hmono α

/-- Natural-number palette variant of `exists_mono_affine_subspace_submodule` for `Fin c` colors
(`0 < c`). -/
theorem exists_mono_affine_subspace_submodule_nat
    (F : Type*) [Field F] [Finite F] (c : ℕ) (hc : 0 < c) (r : ℕ) :
    ∃ N₀ : ℕ, ∀ {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      N₀ ≤ Module.finrank F W → ∀ C : W → Fin c,
        ∃ (col : Fin c) (t : W) (U : Submodule F W),
          Module.finrank F U = r ∧ ∀ u ∈ U, C (u + t) = col := by
  have : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
  exact exists_mono_affine_subspace_submodule F (Fin c) r

end AffineRamsey

end Papers.arxiv_2606_23465
