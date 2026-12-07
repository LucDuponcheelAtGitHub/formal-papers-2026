module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.IsPerfect
public import Papers.arxiv_2607_10351.Defs
public import TauCeti.GroupTheory.Abelianization.Basic

/-!
# $\mathrm{GE}$-Ring Reductions for General Linear Groups

This module formalizes the diagonal torus API and the $\mathrm{GE}$-ring reduction lemmas
(`lem:GE-reduction` (i)--(iii)) for general linear groups $\GL_n(R)$ over unital rings $R$,
connecting the paper's definitions `diagonalSubgroup` and `IsGERing` to the canonical
`TauCeti.diagonalTorus` and `Ring.IsGERing` APIs.

## Main declarations

* `Papers.arxiv_2607_10351.diagonalSubgroup_def`, `mem_diagonalSubgroup_iff`,
  `mem_diagonalSubgroup_iff_exists_diagGL`, `diagGL_mem_diagonalSubgroup`: API for the invertible
  diagonal subgroup $D_n(R) \le \GL_n(R)$.
* `Papers.arxiv_2607_10351.isGERing_def`, `isGERing_iff`, `isGERing_iff_ringIsGERing`: API for
  unital $\mathrm{GE}$-rings (`Ring.IsGERing`).
* `Papers.arxiv_2607_10351.diagSingleHom`, `coe_diagSingleHom`: embedding of $R^\times$ into
  a single diagonal coordinate of $\GL_n(R)$.
* `Papers.arxiv_2607_10351.diagSingleHom_mem_elementarySubgroup_of_mem_commutator`,
  `diagSingleHom_zero_mem_elementarySubgroup_of_mem_commutator`: `lem:GE-reduction` (i), showing
  that diagonal matrices with a single entry in $[R^\times, R^\times]$ lie in $E_n(R)$ for
  $n \ge 2$.
* `Papers.arxiv_2607_10351.exists_mul_mem_elementarySubgroup_map_diagonalSubgroup`,
  `elementarySubgroup_sup_map_diagonalSubgroup_eq_top`: `lem:GE-reduction` (ii), showing
  $\GL_n(R) = E_n(R) D_n(F)$ when $F \subseteq Z(R)$ is a central subfield with
  $F^\times \to R^\times_{\mathrm{ab}}$ surjective.
* `Papers.arxiv_2607_10351.elementarySubgroup_eq_top_of_isGERing_of_isPerfect`:
  `lem:GE-reduction` (iii), showing $\GL_n(R) = E_n(R)$ when $R$ is a $\mathrm{GE}$-ring and
  $R^\times$ is perfect.
* `Papers.arxiv_2607_10351.witness_geReduction_rat`: non-vacuity witness instantiating the
  $\mathrm{GE}$-reduction hypotheses on $F = R = \mathbb{Q}$.

## Source correspondence

* Section 4 (`lem:GE-reduction`) of `arXiv:2607.10351v1`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement
open TauCeti

namespace Papers.arxiv_2607_10351

/-! ### Diagonal subgroup and $\mathrm{GE}$-ring API -/

/-- Definitional expansion of `diagonalSubgroup` as `TauCeti.diagonalTorus`. -/
theorem diagonalSubgroup_def (n : ℕ) (R : Type*) [Ring R] :
    diagonalSubgroup n R = TauCeti.diagonalTorus R n :=
  rfl

/-- Membership in `diagonalSubgroup n R` characterizes invertible diagonal matrices. -/
theorem mem_diagonalSubgroup_iff {n : ℕ} {R : Type*} [Ring R] {g : GL (Fin n) R} :
    g ∈ diagonalSubgroup n R ↔ (g : Matrix (Fin n) (Fin n) R).IsDiag :=
  TauCeti.mem_diagonalTorus_iff

/-- Membership in `diagonalSubgroup n R` in terms of `TauCeti.diagGL`. -/
theorem mem_diagonalSubgroup_iff_exists_diagGL {n : ℕ} {R : Type*} [Ring R] {g : GL (Fin n) R} :
    g ∈ diagonalSubgroup n R ↔ ∃ t : Fin n → Rˣ, TauCeti.diagGL t = g :=
  TauCeti.mem_diagonalTorus_iff_exists_diagGL

/-- Every `TauCeti.diagGL t` belongs to `diagonalSubgroup n R`. -/
theorem diagGL_mem_diagonalSubgroup {n : ℕ} {R : Type*} [Ring R] (t : Fin n → Rˣ) :
    TauCeti.diagGL t ∈ diagonalSubgroup n R :=
  mem_diagonalSubgroup_iff_exists_diagGL.mpr ⟨t, rfl⟩

/-- Definitional expansion of `IsGERing`. -/
theorem isGERing_def (R : Type*) [Ring R] :
    IsGERing R =
      ∀ n : ℕ, 2 ≤ n → TauCeti.elementarySubgroup (Fin n) R ⊔ diagonalSubgroup n R = ⊤ :=
  Ring.isGERing_def R

/-- Unfolding characterization of `IsGERing`. -/
theorem isGERing_iff (R : Type*) [Ring R] :
    IsGERing R ↔
      ∀ n : ℕ, 2 ≤ n → TauCeti.elementarySubgroup (Fin n) R ⊔ diagonalSubgroup n R = ⊤ :=
  Ring.isGERing_iff

/-- Equivalence between `IsGERing` and canonical `Ring.IsGERing`. -/
theorem isGERing_iff_ringIsGERing (R : Type*) [Ring R] :
    IsGERing R ↔ Ring.IsGERing R :=
  Iff.rfl

/-! ### Single-coordinate diagonal embedding -/

/-- Embedding a unit $c \in R^\times$ into the $k$-th diagonal coordinate of $\GL_n(R)$ with
$1$ in all other diagonal positions. -/
def diagSingleHom (n : ℕ) (R : Type*) [Ring R] (k : Fin n) : Rˣ →* GL (Fin n) R where
  toFun c := TauCeti.diagGL (Pi.mulSingle k c)
  map_one' := by simp
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    ext i
    by_cases hi : i = k <;> simp [hi]

/-- Matrix entries of `diagSingleHom n R k c`. -/
@[simp]
theorem coe_diagSingleHom (n : ℕ) (R : Type*) [Ring R] (k : Fin n) (c : Rˣ) :
    (diagSingleHom n R k c : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun i ↦ if i = k then (c : R) else 1 := by
  rw [diagSingleHom, MonoidHom.coe_mk, OneHom.coe_mk, TauCeti.diagGL_coe]
  congr 1
  ext i
  by_cases hi : i = k <;> simp [hi]

/-! ### $\mathrm{GE}$-ring reductions (`lem:GE-reduction`) -/

private theorem diagSingleHom_two_zero_commutator_mem (R : Type*) [Ring R] (a b : Rˣ) :
    diagSingleHom 2 R 0 ⁅a, b⁆ ∈ TauCeti.elementarySubgroup (Fin 2) R := by
  let u : GL (Fin 1) R := TauCeti.diagGL fun _ ↦ a
  let v : GL (Fin 1) R := TauCeti.diagGL fun _ ↦ b
  have huv : ⁅u, v⁆ = TauCeti.diagGL fun _ : Fin 1 ↦ ⁅a, b⁆ := by
    simp only [u, v, ← map_commutatorElement]
    rfl
  have hblock : TauCeti.fromBlocksGL (TauCeti.diagGL fun _ : Fin 1 ↦ ⁅a, b⁆, 1) ∈
      TauCeti.elementarySubgroup (Fin 1 ⊕ Fin 1) R := by
    rw [← huv]
    exact TauCeti.fromBlocksGL_commutatorElement_mem_elementarySubgroup u v
  have hmap := (finSumFinEquiv (m := 1) (n := 1)).map_reindexGL_elementarySubgroup (A := R)
  have hmem : (finSumFinEquiv (m := 1) (n := 1)).reindexGL R
      (TauCeti.fromBlocksGL (TauCeti.diagGL fun _ : Fin 1 ↦ ⁅a, b⁆, 1)) ∈
      TauCeti.elementarySubgroup (Fin 2) R := by
    rw [← hmap]
    exact ⟨_, hblock, rfl⟩
  have heq : (finSumFinEquiv (m := 1) (n := 1)).reindexGL R
      (TauCeti.fromBlocksGL (TauCeti.diagGL fun _ : Fin 1 ↦ ⁅a, b⁆, 1)) =
      diagSingleHom 2 R 0 ⁅a, b⁆ := by
    have h00 :
        ((TauCeti.diagGL fun _ : Fin 1 ↦ ⁅a, b⁆ : GL (Fin 1) R) :
          Matrix (Fin 1) (Fin 1) R) 0 0 = ((⁅a, b⁆ : Rˣ) : R) := by
      rw [TauCeti.diagGL_coe]
      simp
    ext i j
    rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, TauCeti.coe_fromBlocksGL, coe_diagSingleHom]
    fin_cases i <;> fin_cases j
    · exact h00
    · simp [Matrix.fromBlocks, finSumFinEquiv, Fin.addCases]
    · simp [Matrix.fromBlocks, finSumFinEquiv, Fin.addCases]
    · simp [Matrix.fromBlocks, finSumFinEquiv, Fin.addCases]
  rwa [heq] at hmem

/-- `lem:GE-reduction` (i), arbitrary diagonal position: for $c \in [R^\times, R^\times]$ and
$n \ge 2$, the diagonal matrix placing $c$ at index $k$ and $1$ elsewhere lies in $E_n(R)$. -/
theorem diagSingleHom_mem_elementarySubgroup_of_mem_commutator {n : ℕ} (hn : 2 ≤ n)
    {R : Type*} [Ring R] (k : Fin n) {c : Rˣ} (hc : c ∈ commutator Rˣ) :
    diagSingleHom n R k c ∈ TauCeti.elementarySubgroup (Fin n) R := by
  have hcomm : commutator Rˣ ≤
      (TauCeti.elementarySubgroup (Fin n) R).comap (diagSingleHom n R k) := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_comap]
    have h2 := diagSingleHom_two_zero_commutator_mem R a b
    have hstab : TauCeti.fromBlocksGL (diagSingleHom 2 R 0 ⁅a, b⁆, (1 : GL (Fin (n - 2)) R)) ∈
        TauCeti.elementarySubgroup (Fin 2 ⊕ Fin (n - 2)) R :=
      TauCeti.map_elementarySubgroup_le_elementarySubgroup ⟨_, h2, rfl⟩
    let e₀ : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega))
    let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
      e₀.trans (Equiv.swap (e₀ (Sum.inl 0)) k)
    have he0 : e (Sum.inl 0) = k := by simp [e]
    have hmem : e.reindexGL R
        (TauCeti.fromBlocksGL (diagSingleHom 2 R 0 ⁅a, b⁆, (1 : GL (Fin (n - 2)) R))) ∈
        TauCeti.elementarySubgroup (Fin n) R := by
      rw [← e.map_reindexGL_elementarySubgroup (A := R)]
      exact ⟨_, hstab, rfl⟩
    have heq : e.reindexGL R
        (TauCeti.fromBlocksGL (diagSingleHom 2 R 0 ⁅a, b⁆, (1 : GL (Fin (n - 2)) R))) =
        diagSingleHom n R k ⁅a, b⁆ := by
      ext i j
      rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, TauCeti.coe_fromBlocksGL]
      rcases hx : e.symm i with p | p <;> rcases hy : e.symm j with q | q
      · simp only [Matrix.fromBlocks_apply₁₁, coe_diagSingleHom, Matrix.diagonal_apply]
        have hij : i = j ↔ p = q := by
          rw [← e.symm.injective.eq_iff, hx, hy, Sum.inl.injEq]
        have hip0 : i = k ↔ p = 0 := by
          rw [← he0, ← e.symm.injective.eq_iff, hx, Equiv.symm_apply_apply, Sum.inl.injEq]
        split_ifs <;> simp_all
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, coe_diagSingleHom,
          Matrix.diagonal_apply]
        have hij : i ≠ j := fun h ↦ by rw [h, hy] at hx; cases hx
        split_ifs <;> simp_all
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, coe_diagSingleHom,
          Matrix.diagonal_apply]
        have hij : i ≠ j := fun h ↦ by rw [h, hy] at hx; cases hx
        split_ifs <;> simp_all
      · simp only [Matrix.fromBlocks_apply₂₂, Units.val_one, Matrix.one_apply, coe_diagSingleHom,
          Matrix.diagonal_apply]
        have hij : i = j ↔ p = q := by
          rw [← e.symm.injective.eq_iff, hx, hy, Sum.inr.injEq]
        have hik : i ≠ k := fun h ↦ by
          have h0 : e.symm i = Sum.inl 0 := (Equiv.symm_apply_eq e).mpr (h.trans he0.symm)
          rw [hx] at h0
          cases h0
        split_ifs <;> simp_all
    rwa [heq] at hmem
  exact hcomm hc

/-- `lem:GE-reduction` (i): for $c \in [R^\times, R^\times]$ and $n \ge 2$,
$\mathrm{diag}(c, 1, \ldots, 1) \in E_n(R)$. -/
theorem diagSingleHom_zero_mem_elementarySubgroup_of_mem_commutator {n : ℕ} (hn : 2 ≤ n)
    {R : Type*} [Ring R] {c : Rˣ} (hc : c ∈ commutator Rˣ) :
    diagSingleHom n R ⟨0, by omega⟩ c ∈ TauCeti.elementarySubgroup (Fin n) R :=
  diagSingleHom_mem_elementarySubgroup_of_mem_commutator hn ⟨0, by omega⟩ hc

private theorem coe_list_prod_diagSingleHom {n : ℕ} {R : Type*} [Ring R]
    (l : List (Fin n)) (hl : l.Nodup) (c : Fin n → Rˣ) :
    (((l.map fun k ↦ diagSingleHom n R k (c k)).prod : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun i ↦ if i ∈ l then (c i : R) else 1 := by
  induction l with
  | nil =>
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, Units.val_mul, coe_diagSingleHom, ih hl.2,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hia : i = a
    · subst hia
      simp [hl.1]
    · by_cases hil : i ∈ l <;> simp [hia, hil]

private theorem diagGL_mem_elementarySubgroup_of_forall_mem_commutator {n : ℕ} (hn : 2 ≤ n)
    {R : Type*} [Ring R] (c : Fin n → Rˣ) (hc : ∀ k : Fin n, c k ∈ commutator Rˣ) :
    TauCeti.diagGL c ∈ TauCeti.elementarySubgroup (Fin n) R := by
  have hprod : ((List.finRange n).map fun k ↦ diagSingleHom n R k (c k)).prod =
      TauCeti.diagGL c := by
    ext i j
    rw [coe_list_prod_diagSingleHom (List.finRange n) (List.nodup_finRange n) c,
      TauCeti.diagGL_coe]
    simp [List.mem_finRange]
  rw [← hprod]
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  exact diagSingleHom_mem_elementarySubgroup_of_mem_commutator hn k (hc k)

private theorem diagGL_mul_transvectionUnit_mul_inv_ring {n : ℕ} {R : Type*} [Ring R]
    {i j : Fin n} (hij : i ≠ j) (t : Fin n → Rˣ) (a : R) :
    TauCeti.diagGL t * TauCeti.transvectionUnit hij a * (TauCeti.diagGL t)⁻¹ =
      TauCeti.transvectionUnit hij ((t i : R) * a * ((t j)⁻¹ : Rˣ)) := by
  have hval : ((((TauCeti.diagGL t)⁻¹ : GL (Fin n) R)) : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun p ↦ (((t p)⁻¹ : Rˣ) : R) := by
    rw [← map_inv TauCeti.diagGL t, TauCeti.diagGL_coe]
    simp
  ext p q
  rw [Units.val_mul, Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single, TauCeti.diagGL_coe, hval,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hpq : p = q
  · subst hpq
    have hnot : ¬ (i = p ∧ j = p) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs
    simp
  · simp only [Matrix.add_apply, Matrix.one_apply_ne hpq, zero_add, Matrix.single_apply]
    by_cases h : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]

/-- `lem:GE-reduction` (ii): if $R$ is a unital $\mathrm{GE}$-ring and $F$ is a central subfield
of $R$ such that $F^\times \to R^\times_{\mathrm{ab}}$ is surjective, then for every $n \ge 2$,
every $U \in \GL_n(R)$ factors as $U = E D$ with $E \in E_n(R)$ and $D$ in the image of $D_n(F)$. -/
theorem exists_mul_mem_elementarySubgroup_map_diagonalSubgroup {R : Type*} [Ring R]
    (hGE : IsGERing R) {F : Type*} [Field F] (φ : F →+* R)
    (hcenter : ∀ x : F, φ x ∈ Subring.center R)
    (hsurj : Function.Surjective ((Group.Abelianization.of (G :=
      Rˣ)).comp (Units.map φ.toMonoidHom)))
    {n : ℕ} (hn : 2 ≤ n) (U : GL (Fin n) R) :
    ∃ E ∈ TauCeti.elementarySubgroup (Fin n) R,
      ∃ D ∈ (diagonalSubgroup n F).map (Units.map (RingHom.mapMatrix φ).toMonoidHom),
        U = E * D := by
  let mapGL : GL (Fin n) F →* GL (Fin n) R :=
    Units.map (RingHom.mapMatrix φ).toMonoidHom
  let H : Subgroup (GL (Fin n) R) := (diagonalSubgroup n F).map mapGL
  have hmap_diag : ∀ t : Fin n → Fˣ,
      mapGL (TauCeti.diagGL t) = TauCeti.diagGL (fun i ↦ Units.map φ.toMonoidHom (t i)) := by
    intro t
    ext i j
    simp [mapGL, Units.coe_map, RingHom.mapMatrix_apply, Matrix.diagonal_apply, apply_ite φ]
  have hH_conj : ∀ h ∈ H, ∀ e ∈ TauCeti.elementarySubgroup (Fin n) R,
      h * e * h⁻¹ ∈ TauCeti.elementarySubgroup (Fin n) R := by
    rintro h ⟨D, hD, rfl⟩ e he
    obtain ⟨t, rfl⟩ := mem_diagonalSubgroup_iff_exists_diagGL.mp hD
    rw [hmap_diag]
    have hle : TauCeti.elementarySubgroup (Fin n) R ≤
        (TauCeti.elementarySubgroup (Fin n) R).comap
          (MulAut.conj (TauCeti.diagGL fun i ↦ Units.map φ.toMonoidHom (t i))).toMonoidHom := by
      rw [TauCeti.elementarySubgroup_le_iff]
      intro i j hij a
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        diagGL_mul_transvectionUnit_mul_inv_ring hij]
      have hcomm := Subring.mem_center_iff.mp (hcenter (((t j)⁻¹ : Fˣ) : F)) a
      have hunit_inv :
          (((Units.map φ.toMonoidHom (t j))⁻¹ : Rˣ) : R) = φ (((t j)⁻¹ : Fˣ) : F) :=
        (Units.coe_map_inv φ.toMonoidHom (t j)).symm
      rw [Units.coe_map, hunit_inv, mul_assoc _ a (φ (((t j)⁻¹ : Fˣ) : F)), hcomm]
      exact TauCeti.transvectionUnit_mem_elementarySubgroup hij _
    exact hle he
  let P : Subgroup (GL (Fin n) R) :=
    { carrier := {x | ∃ e ∈ TauCeti.elementarySubgroup (Fin n) R, ∃ h ∈ H, x = e * h}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨e₁, he₁, h₁, hh₁, rfl⟩ ⟨e₂, he₂, h₂, hh₂, rfl⟩
        refine ⟨e₁ * (h₁ * e₂ * h₁⁻¹), mul_mem he₁ (hH_conj h₁ hh₁ e₂ he₂),
          h₁ * h₂, mul_mem hh₁ hh₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨e, he, h, hh, rfl⟩
        refine ⟨h⁻¹ * e⁻¹ * (h⁻¹)⁻¹, hH_conj h⁻¹ (inv_mem hh) e⁻¹ (inv_mem he),
          h⁻¹, inv_mem hh, ?_⟩
        group }
  have hE_le : TauCeti.elementarySubgroup (Fin n) R ≤ P := fun e he ↦
    ⟨e, he, 1, one_mem _, by simp⟩
  have hD_le : diagonalSubgroup n R ≤ P := by
    intro D hD
    obtain ⟨u, rfl⟩ := mem_diagonalSubgroup_iff_exists_diagGL.mp hD
    choose lam hlam using fun i : Fin n ↦ hsurj (Group.Abelianization.of (G := Rˣ) (u i))
    let c : Fin n → Rˣ := fun i ↦ u i * (Units.map φ.toMonoidHom (lam i))⁻¹
    have hc : ∀ i : Fin n, c i ∈ commutator Rˣ := by
      intro i
      rw [← Group.Abelianization.of_eq_one_iff]
      simp only [c, map_mul, map_inv]
      rw [show Group.Abelianization.of (G := Rˣ) (Units.map φ.toMonoidHom (lam i)) =
        Group.Abelianization.of (G := Rˣ) (u i) from hlam i, mul_inv_cancel]
    refine ⟨TauCeti.diagGL c,
      diagGL_mem_elementarySubgroup_of_forall_mem_commutator hn c hc,
      mapGL (TauCeti.diagGL lam),
      Subgroup.mem_map.mpr ⟨TauCeti.diagGL lam, diagGL_mem_diagonalSubgroup lam, rfl⟩, ?_⟩
    rw [hmap_diag, ← map_mul]
    congr 1
    ext i
    simp [c]
  rw [isGERing_iff] at hGE
  have htop : P = ⊤ := eq_top_iff.mpr ((hGE n hn) ▸ sup_le hE_le hD_le)
  have hU : U ∈ P := htop ▸ Subgroup.mem_top U
  exact hU

/-- `lem:GE-reduction` (ii) as a subgroup join equality:
$E_n(R) \vee \mathrm{im}(D_n(F)) = \GL_n(R)$. -/
theorem elementarySubgroup_sup_map_diagonalSubgroup_eq_top {R : Type*} [Ring R]
    (hGE : IsGERing R) {F : Type*} [Field F] (φ : F →+* R)
    (hcenter : ∀ x : F, φ x ∈ Subring.center R)
    (hsurj : Function.Surjective ((Group.Abelianization.of (G :=
      Rˣ)).comp (Units.map φ.toMonoidHom)))
    {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.elementarySubgroup (Fin n) R ⊔
        (diagonalSubgroup n F).map (Units.map (RingHom.mapMatrix φ).toMonoidHom) =
      ⊤ := by
  rw [eq_top_iff]
  intro U _
  obtain ⟨E, hE, D, hD, rfl⟩ :=
    exists_mul_mem_elementarySubgroup_map_diagonalSubgroup hGE φ hcenter hsurj hn U
  exact mul_mem (Subgroup.mem_sup_left hE) (Subgroup.mem_sup_right hD)

/-- `lem:GE-reduction` (iii): if $R$ is a unital $\mathrm{GE}$-ring and $R^\times$ is perfect,
then $\GL_n(R) = E_n(R)$ for every $n \ge 2$. -/
theorem elementarySubgroup_eq_top_of_isGERing_of_isPerfect {R : Type*} [Ring R]
    (hGE : IsGERing R) [Group.IsPerfect Rˣ] {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.elementarySubgroup (Fin n) R = ⊤ := by
  have hD : diagonalSubgroup n R ≤ TauCeti.elementarySubgroup (Fin n) R := by
    intro D hD
    obtain ⟨u, rfl⟩ := mem_diagonalSubgroup_iff_exists_diagGL.mp hD
    exact diagGL_mem_elementarySubgroup_of_forall_mem_commutator hn u
      fun _ ↦ Group.IsPerfect.mem_commutator
  rw [isGERing_iff] at hGE
  rw [← hGE n hn, eq_comm, sup_eq_left]
  exact hD

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: the hypotheses of `lem:GE-reduction` (ii) are jointly satisfied by
$F = R = \mathbb{Q}$. -/
theorem witness_geReduction_rat :
    IsGERing ℚ ∧
      (∀ x : ℚ, RingHom.id ℚ x ∈ Subring.center ℚ) ∧
      Function.Surjective
        ((Group.Abelianization.of (G := ℚˣ)).comp (Units.map (RingHom.id ℚ).toMonoidHom)) := by
  refine ⟨Ring.isGERing_rat, fun x ↦ Subring.mem_center_iff.mpr fun y ↦ mul_comm y x, ?_⟩
  intro y
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨u, rfl⟩

end Papers.arxiv_2607_10351

end
