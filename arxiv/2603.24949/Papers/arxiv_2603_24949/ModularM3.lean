module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sinclair, "An operator-theory
   construction on geometric lattices", arXiv:2603.24949 (v2), https://arxiv.org/abs/2603.24949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24949.RadialJacobi
public import Papers.arxiv_2603_24949.ProductLattice

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Modular Lattice $M_3$ and Radial Non-Invariance on $\mathrm{B}_1 \times M_3$

This module formalizes Section 5.1 ("The modular lattice $M_3$") and the non-invariance part of
Remark 4.8 of Thomas Sinclair, "An operator-theory construction on geometric lattices"
(`arXiv:2603.24949v2`) under standard Lean axioms:

1. **Rank, layer, and atom-count data on $M_3 = \mathrm{ModularM}\,(\mathrm{Fin}\,3)$**:
   rank values (`rk_modularM3_bot`, `rk_modularM3_atom`, `rk_modularM3_top`,
   `latticeRank_modularM3`), layer cardinalities (`layerCard_modularM3_zero`,
   `layerCard_modularM3_one`, `layerCard_modularM3_two`), atom counts (`atomCount_modularM3_bot`,
   `atomCount_modularM3_atom`, `atomCount_modularM3_top`), and radial subspace invariance via
   permutation automorphisms (`modularM3OrderIso`, `radialSubspace_invariant_modularM3`).
2. **Jacobi coefficients and explicit tridiagonal matrix**:
   exact evaluations `jacobiBeta_modularM3_zero`, `jacobiBeta_modularM3_one`, and identification of
   `latticeJacobiMatrix (ModularM (Fin 3))` with `m3ExplicitJacobiMatrix`.
3. **Repaired $M_3$ vacuum resolvent and erratum counterexample**:
   leading and trailing minor determinants (`jacobiDetEval_modularM3_one`,
   `jacobiDetEval_modularM3_two`, `trailingMinorDet_modularM3`), the $(0,0)$- and $(2,2)$-resolvents
   for `radialCompression`, `hamiltonian`, and `latticeJacobiMatrix`, and the explicit
   counterexample `modularM3_resolvent_erratum_counterexample` at $t = 1/2$ with convergent Neumann
   series summing to $4$ versus $D_1(1/2)/D_2(1/2) = 13$.
4. **Radial non-invariance witness on $\mathrm{B}_1 \times M_3$**:
   the $10$-element rank-$3$ geometric lattice `Bool × ModularM (Fin 3)` and proof of
   `not_radialSubspace_invariant_boolProdModularM3`.

## Main declarations

- `rk_modularM3_bot`, `rk_modularM3_atom`, `rk_modularM3_top`, `latticeRank_modularM3`,
  `layerCard_modularM3_zero`, `layerCard_modularM3_one`, `layerCard_modularM3_two`,
  `atomCount_modularM3_bot`, `atomCount_modularM3_atom`, `atomCount_modularM3_top`,
  `modularM3OrderIso`, `radialSubspace_invariant_modularM3`
- `jacobiBeta_modularM3_zero`, `jacobiBeta_modularM3_one`, `m3ExplicitJacobiMatrix`,
  `latticeJacobiMatrix_modularM3_apply`, `latticeJacobiMatrix_modularM3_entries`,
  `latticeJacobiMatrix_modularM3_submatrix_eq`
- `jacobiDetEval_modularM3_one`, `jacobiDetEval_modularM3_two`, `trailingMinorDet_modularM3`,
  `m3_resolvent_zero_radialCompression`, `m3_resolvent_zero_hamiltonian`,
  `m3_resolvent_zero_jacobiMatrix`, `m3_resolvent_top_jacobiMatrix`,
  `m3_resolvent_top_radialCompression`, `m3_resolvent_top_hamiltonian`,
  `modularM3_resolvent_erratum_counterexample`
- `not_radialSubspace_invariant_boolProdModularM3`

## Source correspondence

- Section 5.1 (`jacobi-v1.tex`, lines 507–557): `rk_modularM3_*`, `layerCard_modularM3_*`,
  `atomCount_modularM3_*`, `jacobiBeta_modularM3_*`, `m3ExplicitJacobiMatrix`,
  `latticeJacobiMatrix_modularM3_submatrix_eq`.
- Section 5.1 resolvent display (`jacobi-v1.tex`, lines 560–566): `jacobiDetEval_modularM3_*`,
  `trailingMinorDet_modularM3`, `m3_resolvent_zero_*`, `m3_resolvent_top_*`,
  `modularM3_resolvent_erratum_counterexample`.
- Remark 4.8 (`jacobi-v1.tex`, lines 461–463): `radialSubspace_invariant_modularM3`,
  `not_radialSubspace_invariant_boolProdModularM3`.

## Formalization Notes

- **Section 5.1 resolvent formula (`jacobi-v1.tex`, `arXiv:2603.24949v2`, lines 560–566)**:
  The source writes
  $G_{M_3}(t) = \langle \rho_0, (I - t J_{M_3})^{-1} \rho_0 \rangle = D_1(t)/D_2(t)$
  $= (1 - \frac{3}{4}t^2)/(1 - \frac{15}{4}t^2)$,
  inheriting the swapped minor index from Corollary 4.7. Because $\beta_0 = \sqrt{3}/2$ and
  $\beta_1 = \sqrt{3}$ are not symmetric ($\beta_0^2 \ne \beta_1^2$), Cramer's rule gives
  $G_{M_3}(t) = \det(I - t J_{[1..2]}) / D_2(t) = (1 - 3 t^2)/(1 - \frac{15}{4} t^2)$
  (`m3_resolvent_zero_radialCompression`, `m3_resolvent_zero_hamiltonian`), while
  $D_1(t)/D_2(t) = (1 - \frac{3}{4}t^2)/(1 - \frac{15}{4}t^2)$ is the $(2,2)$-entry of
  $(I - t J_{M_3})^{-1}$ (`m3_resolvent_top_jacobiMatrix`). At $t = 1/2$, $D_2(1/2) = 1/16 \ne 0$,
  the Neumann series $\sum_{k=0}^\infty (1/2)^k \langle \rho_0, J_{M_3}^k \rho_0 \rangle$ converges
  to $4 = G_{M_3}(1/2)$, whereas $D_1(1/2)/D_2(1/2) = 13$
  (`modularM3_resolvent_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2603_24949

/-! ### 1. Combinatorial, Rank, and Invariance Data on $M_3$ -/

section ModularM3Data

/-- The bottom element of `ModularM (Fin 3)` has rank `0`. -/
theorem rk_modularM3_bot : rk (⊥ : ModularM (Fin 3)) = 0 :=
  rk_bot

/-- Every atom `ModularM.atom i` of `ModularM (Fin 3)` has rank `1`. -/
theorem rk_modularM3_atom (i : Fin 3) : rk (ModularM.atom i : ModularM (Fin 3)) = 1 :=
  rk_of_isAtom (isAtom_modularM_atom i)

private lemma atom_covBy_top_modularM3 (i : Fin 3) :
    (ModularM.atom i : ModularM (Fin 3)) ⋖ ⊤ := by
  refine ⟨lt_of_le_of_ne le_top (fun h ↦ by cases h), fun z h1 h2 ↦ ?_⟩
  rcases z with _ | j | _
  · exact (not_lt_of_ge (bot_le : ⊥ ≤ ModularM.atom i)) h1
  · rcases ModularM.le_def.mp h1.le with h | h | h
    · cases h
    · cases h
    · exact h1.ne h
  · exact h2.ne rfl

/-- The top element of `ModularM (Fin 3)` has rank `2`. -/
theorem rk_modularM3_top : rk (⊤ : ModularM (Fin 3)) = 2 := by
  have h := rk_covBy (atom_covBy_top_modularM3 0)
  rw [rk_modularM3_atom 0] at h
  exact h

/-- The lattice rank of `ModularM (Fin 3)` is `2`. -/
theorem latticeRank_modularM3 : latticeRank (ModularM (Fin 3)) = 2 := by
  rw [latticeRank_def, rk_modularM3_top]

/-- The rank-`0` layer of `ModularM (Fin 3)` is `{⊥}`. -/
theorem rankLayer_modularM3_zero : rankLayer (ModularM (Fin 3)) 0 = {⊥} := by
  ext x; simp

/-- The rank-`1` layer of `ModularM (Fin 3)` is `{ModularM.atom i | i : Fin 3}`. -/
theorem rankLayer_modularM3_one :
    rankLayer (ModularM (Fin 3)) 1 = Finset.univ.image ModularM.atom := by
  ext x
  simp only [mem_rankLayer, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hx
    rcases x with _ | i | _
    · change rk (⊥ : ModularM (Fin 3)) = 1 at hx; rw [rk_modularM3_bot] at hx; omega
    · exact ⟨i, rfl⟩
    · change rk (⊤ : ModularM (Fin 3)) = 1 at hx; rw [rk_modularM3_top] at hx; omega
  · rintro ⟨i, rfl⟩
    exact rk_modularM3_atom i

/-- The rank-`2` layer of `ModularM (Fin 3)` is `{⊤}`. -/
theorem rankLayer_modularM3_two : rankLayer (ModularM (Fin 3)) 2 = {⊤} := by
  ext x
  rw [mem_rankLayer, Finset.mem_singleton, ← latticeRank_modularM3, rk_eq_latticeRank_iff]

/-- The rank-`0` layer of `ModularM (Fin 3)` has cardinality `1`. -/
theorem layerCard_modularM3_zero : layerCard (ModularM (Fin 3)) 0 = 1 :=
  layerCard_zero (ModularM (Fin 3))

/-- The rank-`1` layer of `ModularM (Fin 3)` has cardinality `3`. -/
theorem layerCard_modularM3_one : layerCard (ModularM (Fin 3)) 1 = 3 := by
  rw [layerCard_def, rankLayer_modularM3_one,
    Finset.card_image_of_injective _ (fun _ _ h ↦ ModularM.atom.inj h)]
  simp

/-- The rank-`2` layer of `ModularM (Fin 3)` has cardinality `1`. -/
theorem layerCard_modularM3_two : layerCard (ModularM (Fin 3)) 2 = 1 := by
  rw [layerCard_def, rankLayer_modularM3_two, Finset.card_singleton]

/-- The bottom element of `ModularM (Fin 3)` lies above `0` atoms. -/
theorem atomCount_modularM3_bot : atomCount (⊥ : ModularM (Fin 3)) = 0 :=
  atomCount_bot

/-- Every atom of `ModularM (Fin 3)` lies above `1` atom. -/
theorem atomCount_modularM3_atom (i : Fin 3) : atomCount (ModularM.atom i : ModularM (Fin 3)) = 1 :=
  atomCount_of_isAtom (isAtom_modularM_atom i)

/-- The top element of `ModularM (Fin 3)` lies above `3` atoms. -/
theorem atomCount_modularM3_top : atomCount (⊤ : ModularM (Fin 3)) = 3 := by
  classical
  rw [atomCount_def]
  have hfilt : @Finset.filter (ModularM (Fin 3)) (fun p ↦ IsAtom p ∧ p ≤ (⊤ : ModularM (Fin 3)))
      (Classical.decPred _) Finset.univ = Finset.univ.image ModularM.atom := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, le_top, and_true, true_and,
      isAtom_modularM_iff, Finset.mem_image, eq_comm]
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ ModularM.atom.inj h)]
  simp

/-- Order automorphism of `ModularM (Fin 3)` induced by a permutation of `Fin 3`. -/
def modularM3OrderIso (σ : Equiv.Perm (Fin 3)) : ModularM (Fin 3) ≃o ModularM (Fin 3) where
  toFun := fun
    | .bot => .bot
    | .atom i => .atom (σ i)
    | .top => .top
  invFun := fun
    | .bot => .bot
    | .atom i => .atom (σ.symm i)
    | .top => .top
  left_inv x := by rcases x with _ | i | _ <;> simp
  right_inv x := by rcases x with _ | i | _ <;> simp
  map_rel_iff' {x y} := by
    rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> simp [ModularM.le_def]

/-- The order-automorphism group of `ModularM (Fin 3)` acts transitively on each rank layer. -/
theorem modularM3_rank_transitive (x y : ModularM (Fin 3)) (hrk : rk x = rk y) :
    ∃ σ : ModularM (Fin 3) ≃o ModularM (Fin 3), σ x = y := by
  rcases x with _ | i | _ <;> rcases y with _ | j | _
  · exact ⟨OrderIso.refl _, rfl⟩
  · exfalso; change rk (⊥ : ModularM (Fin 3)) = rk (ModularM.atom j) at hrk
    rw [rk_modularM3_bot, rk_modularM3_atom] at hrk; omega
  · exfalso; change rk (⊥ : ModularM (Fin 3)) = rk (⊤ : ModularM (Fin 3)) at hrk
    rw [rk_modularM3_bot, rk_modularM3_top] at hrk; omega
  · exfalso; change rk (ModularM.atom i) = rk (⊥ : ModularM (Fin 3)) at hrk
    rw [rk_modularM3_atom, rk_modularM3_bot] at hrk; omega
  · exact ⟨modularM3OrderIso (Equiv.swap i j), by simp [modularM3OrderIso]⟩
  · exfalso; change rk (ModularM.atom i) = rk (⊤ : ModularM (Fin 3)) at hrk
    rw [rk_modularM3_atom, rk_modularM3_top] at hrk; omega
  · exfalso; change rk (⊤ : ModularM (Fin 3)) = rk (⊥ : ModularM (Fin 3)) at hrk
    rw [rk_modularM3_top, rk_modularM3_bot] at hrk; omega
  · exfalso; change rk (⊤ : ModularM (Fin 3)) = rk (ModularM.atom j) at hrk
    rw [rk_modularM3_top, rk_modularM3_atom] at hrk; omega
  · exact ⟨OrderIso.refl _, rfl⟩

/-- The radial subspace of `ModularM (Fin 3)` is invariant under `hamiltonian (ModularM (Fin 3))`.
-/
theorem radialSubspace_invariant_modularM3 :
    ∀ v ∈ radialSubspace (ModularM (Fin 3)),
      hamiltonian (ModularM (Fin 3)) v ∈ radialSubspace (ModularM (Fin 3)) :=
  radialSubspace_invariant_of_rank_transitive modularM3_rank_transitive

end ModularM3Data

/-! ### 2. Jacobi Coefficients and Explicit Jacobi Matrix on $M_3$ -/

section ModularM3Jacobi

/-- The `0`-th Jacobi coefficient of `ModularM (Fin 3)` is $\sqrt{3} / 2$. -/
theorem jacobiBeta_modularM3_zero :
    jacobiBeta (ModularM (Fin 3)) 0 = Real.sqrt 3 / 2 := by
  classical
  rw [jacobiBeta_eq_sum_covBy (by rw [latticeRank_modularM3]; omega)]
  have hfilt : @Finset.filter (ModularM (Fin 3) × ModularM (Fin 3))
      (fun xy ↦ rk xy.1 = 0 ∧ xy.1 ⋖ xy.2) (Classical.decPred _) Finset.univ =
      (Finset.univ : Finset (Fin 3)).image (fun i ↦ ((⊥ : ModularM (Fin 3)), ModularM.atom i)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rk_eq_zero_iff,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hcov⟩
      rw [bot_covBy_iff, isAtom_modularM_iff] at hcov
      obtain ⟨i, rfl⟩ := hcov
      exact ⟨i, rfl, rfl⟩
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨rfl, (isAtom_modularM_atom i).bot_covBy⟩
  rw [hfilt, Finset.sum_image (fun i _ j _ hij ↦ ModularM.atom.inj (Prod.ext_iff.mp hij).2),
    zero_add, layerCard_modularM3_zero, layerCard_modularM3_one]
  simp only [atomCount_modularM3_atom, atomCount_modularM3_bot, Nat.cast_one, Nat.cast_zero,
    sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  rw [one_mul, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  field_simp [hsq]
  rw [Real.sq_sqrt (by norm_num)]

/-- The `1`-st Jacobi coefficient of `ModularM (Fin 3)` is $\sqrt{3}$. -/
theorem jacobiBeta_modularM3_one :
    jacobiBeta (ModularM (Fin 3)) 1 = Real.sqrt 3 := by
  classical
  rw [jacobiBeta_eq_sum_covBy (by rw [latticeRank_modularM3]; omega)]
  have hfilt : @Finset.filter (ModularM (Fin 3) × ModularM (Fin 3))
      (fun xy ↦ rk xy.1 = 1 ∧ xy.1 ⋖ xy.2) (Classical.decPred _) Finset.univ =
      (Finset.univ : Finset (Fin 3)).image (fun i ↦ (ModularM.atom i, (⊤ : ModularM (Fin 3)))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hcov⟩
      have hxy : y = ⊤ := by
        rw [← rk_eq_latticeRank_iff, latticeRank_modularM3, rk_covBy hcov, hx]
      subst hxy
      rcases x with _ | i | _
      · change rk (⊥ : ModularM (Fin 3)) = 1 at hx; rw [rk_modularM3_bot] at hx; omega
      · exact ⟨i, rfl, rfl⟩
      · change rk (⊤ : ModularM (Fin 3)) = 1 at hx; rw [rk_modularM3_top] at hx; omega
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨rk_modularM3_atom i, atom_covBy_top_modularM3 i⟩
  rw [hfilt, Finset.sum_image (fun i _ j _ hij ↦ ModularM.atom.inj (Prod.ext_iff.mp hij).1),
    show (1 + 1 : ℕ) = 2 by rfl, layerCard_modularM3_one, layerCard_modularM3_two]
  simp only [atomCount_modularM3_top, atomCount_modularM3_atom, Nat.cast_ofNat, Nat.cast_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  rw [mul_one]
  field_simp [hsq]
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- Explicit $3 \times 3$ radial Jacobi matrix of $M_3$. -/
noncomputable def m3ExplicitJacobiMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then Real.sqrt 3 / 2
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then Real.sqrt 3
    else 0

/-- Entry formula for `latticeJacobiMatrix (ModularM (Fin 3))` in terms of coordinates
`(i.val, j.val)`. -/
theorem latticeJacobiMatrix_modularM3_apply
    (i j : Fin (latticeRank (ModularM (Fin 3)) + 1)) :
    latticeJacobiMatrix (ModularM (Fin 3)) i j =
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then Real.sqrt 3 / 2
      else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then Real.sqrt 3
      else 0 := by
  have hi : i.val < 3 := lt_of_lt_of_eq i.isLt (by rw [latticeRank_modularM3])
  have hj : j.val < 3 := lt_of_lt_of_eq j.isLt (by rw [latticeRank_modularM3])
  change jacobiMatrixOf (latticeRank (ModularM (Fin 3))) (jacobiBeta (ModularM (Fin 3))) i j = _
  rw [jacobiMatrixOf_apply]
  rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2 <;>
    rcases Nat.lt_trichotomy j.val 1 with hj0 | hj1 | hj2
  · have : i.val = 0 := by omega
    have : j.val = 0 := by omega
    simp [*]
  · have : i.val = 0 := by omega
    simp [*, jacobiBeta_modularM3_zero]
  · have : i.val = 0 := by omega
    have : j.val = 2 := by omega
    simp [*]
  · have : j.val = 0 := by omega
    simp [*, jacobiBeta_modularM3_zero]
  · simp [*]
  · have : j.val = 2 := by omega
    simp [*, jacobiBeta_modularM3_one]
  · have : i.val = 2 := by omega
    have : j.val = 0 := by omega
    simp [*]
  · have : i.val = 2 := by omega
    simp [*, jacobiBeta_modularM3_one]
  · have : i.val = 2 := by omega
    have : j.val = 2 := by omega
    simp [*]

/-- Explicit evaluation of all nine entries of `latticeJacobiMatrix (ModularM (Fin 3))`. -/
theorem latticeJacobiMatrix_modularM3_entries :
    let i0 : Fin (latticeRank (ModularM (Fin 3)) + 1) := ⟨0, by rw [latticeRank_modularM3]; omega⟩
    let i1 : Fin (latticeRank (ModularM (Fin 3)) + 1) := ⟨1, by rw [latticeRank_modularM3]; omega⟩
    let i2 : Fin (latticeRank (ModularM (Fin 3)) + 1) := ⟨2, by rw [latticeRank_modularM3]; omega⟩
    latticeJacobiMatrix (ModularM (Fin 3)) i0 i0 = 0 ∧
    latticeJacobiMatrix (ModularM (Fin 3)) i0 i1 = Real.sqrt 3 / 2 ∧
    latticeJacobiMatrix (ModularM (Fin 3)) i0 i2 = 0 ∧
    latticeJacobiMatrix (ModularM (Fin 3)) i1 i0 = Real.sqrt 3 / 2 ∧
    latticeJacobiMatrix (ModularM (Fin 3)) i1 i1 = 0 ∧
    latticeJacobiMatrix (ModularM (Fin 3)) i1 i2 = Real.sqrt 3 ∧
    latticeJacobiMatrix (ModularM (Fin 3)) i2 i0 = 0 ∧
    latticeJacobiMatrix (ModularM (Fin 3)) i2 i1 = Real.sqrt 3 ∧
    latticeJacobiMatrix (ModularM (Fin 3)) i2 i2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [latticeJacobiMatrix_modularM3_apply]

/-- Identification of `latticeJacobiMatrix (ModularM (Fin 3))` (reindexed to `Fin 3`) with
`m3ExplicitJacobiMatrix`. -/
theorem latticeJacobiMatrix_modularM3_submatrix_eq
    (hdim : 3 = latticeRank (ModularM (Fin 3)) + 1 := by rw [latticeRank_modularM3]) :
    (latticeJacobiMatrix (ModularM (Fin 3))).submatrix (Fin.cast hdim) (Fin.cast hdim) =
      m3ExplicitJacobiMatrix := by
  ext i j
  simp only [Matrix.submatrix_apply, latticeJacobiMatrix_modularM3_apply, Fin.val_cast,
    m3ExplicitJacobiMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

end ModularM3Jacobi

/-! ### 3. Resolvent of $M_3$ and Counterexample at $t = 1/2$ -/

section ModularM3Resolvent

/-- Leading determinant $D_1(t) = 1 - \frac{3}{4} t^2$ for $M_3$. -/
theorem jacobiDetEval_modularM3_one (t : ℝ) :
    jacobiDetEval (jacobiBeta (ModularM (Fin 3))) 1 t = 1 - (3 / 4 : ℝ) * t ^ 2 := by
  have h := jacobiDetEval_succ (jacobiBeta (ModularM (Fin 3))) 0 t
  simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one,
    jacobiBeta_modularM3_zero] at h
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h, hsq]
  ring

/-- Leading determinant $D_2(t) = 1 - \frac{15}{4} t^2$ for $M_3$. -/
theorem jacobiDetEval_modularM3_two (t : ℝ) :
    jacobiDetEval (jacobiBeta (ModularM (Fin 3))) 2 t = 1 - (15 / 4 : ℝ) * t ^ 2 := by
  have h := jacobiDetEval_succ (jacobiBeta (ModularM (Fin 3))) 1 t
  rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega, show ((1 : ℕ) : ℤ) + 1 = 2 by omega,
    show ((1 : ℕ) : ℤ) = 1 by rfl, jacobiDetEval_modularM3_one, jacobiDetEval_zero,
    jacobiBeta_modularM3_one] at h
  rw [h, Real.sq_sqrt (by norm_num)]
  ring

/-- Trailing minor determinant $\det(I - t J_{[1..2]}) = 1 - 3 t^2$ for $M_3$. -/
theorem trailingMinorDet_modularM3 (t : ℝ) :
    (1 - t • trailingJacobiMinor (latticeRank (ModularM (Fin 3)))
      (jacobiBeta (ModularM (Fin 3)))).det = 1 - 3 * t ^ 2 := by
  rw [latticeRank_modularM3, det_one_sub_smul_trailingJacobiMinor_succ, Nat.cast_one]
  have h := jacobiDetEval_succ (fun k ↦ jacobiBeta (ModularM (Fin 3)) (k + 1)) 0 t
  simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one,
    jacobiBeta_modularM3_one] at h
  rw [h, Real.sq_sqrt (by norm_num)]
  ring

private lemma jacobiDetEval_modularM3_ne_zero (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    jacobiDetEval (jacobiBeta (ModularM (Fin 3))) (latticeRank (ModularM (Fin 3))) t ≠ 0 := by
  rw [latticeRank_modularM3, show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiDetEval_modularM3_two]
  exact ht

/-- Repaired $(0,0)$-resolvent of `latticeJacobiMatrix (ModularM (Fin 3))`. -/
theorem m3_resolvent_zero_jacobiMatrix (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    (1 - t • latticeJacobiMatrix (ModularM (Fin 3)))⁻¹ 0 0 =
      (1 - 3 * t ^ 2) / (1 - (15 / 4 : ℝ) * t ^ 2) := by
  change (1 - t • jacobiMatrixOf (latticeRank (ModularM (Fin 3)))
    (jacobiBeta (ModularM (Fin 3))))⁻¹ 0 0 = _
  rw [jacobiResolvent_zero_eq_trailing_div_det _ _ t (jacobiDetEval_modularM3_ne_zero t ht),
    trailingMinorDet_modularM3, latticeRank_modularM3, show ((2 : ℕ) : ℤ) = 2 by rfl,
    jacobiDetEval_modularM3_two]

/-- Top-rank $(2,2)$-resolvent of `latticeJacobiMatrix (ModularM (Fin 3))`, giving the ratio
$D_1(t) / D_2(t)$. -/
theorem m3_resolvent_top_jacobiMatrix (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    (1 - t • latticeJacobiMatrix (ModularM (Fin 3)))⁻¹
      (Fin.last (latticeRank (ModularM (Fin 3))))
      (Fin.last (latticeRank (ModularM (Fin 3)))) =
      (1 - (3 / 4 : ℝ) * t ^ 2) / (1 - (15 / 4 : ℝ) * t ^ 2) := by
  change (1 - t • jacobiMatrixOf (latticeRank (ModularM (Fin 3)))
    (jacobiBeta (ModularM (Fin 3))))⁻¹ _ _ = _
  rw [jacobiResolvent_last_eq_leading_div_det _ _ t (jacobiDetEval_modularM3_ne_zero t ht),
    latticeRank_modularM3, show ((2 : ℕ) : ℤ) - 1 = 1 by omega, show ((2 : ℕ) : ℤ) = 2 by rfl,
    jacobiDetEval_modularM3_one, jacobiDetEval_modularM3_two]

private lemma radialRestriction_spec_modularM3 (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    let R := radialSubspace (ModularM (Fin 3))
    let invR : R →ₗ[ℝ] R :=
      (LinearMap.toMatrixAlgEquiv (radialBasis (ModularM (Fin 3))).toBasis).symm
        (1 - t • latticeJacobiMatrix (ModularM (Fin 3)))⁻¹
    ((1 : R →ₗ[ℝ] R) - t • radialRestriction (ModularM (Fin 3))) * invR = 1 ∧
      invR * ((1 : R →ₗ[ℝ] R) - t • radialRestriction (ModularM (Fin 3))) = 1 := by
  let e := LinearMap.toMatrixAlgEquiv (radialBasis (ModularM (Fin 3))).toBasis
  have hdim : 3 = latticeRank (ModularM (Fin 3)) + 1 := by rw [latticeRank_modularM3]
  let ecast : Fin 3 ≃ Fin (latticeRank (ModularM (Fin 3)) + 1) := finCongr hdim
  have hdetA : (1 - t • latticeJacobiMatrix (ModularM (Fin 3))).det ≠ 0 := by
    have hsub : (1 - t • latticeJacobiMatrix (ModularM (Fin 3))).det =
        ((1 - t • latticeJacobiMatrix (ModularM (Fin 3))).submatrix ecast ecast).det :=
      (Matrix.det_submatrix_equiv_self ecast _).symm
    have hmat : (1 - t • latticeJacobiMatrix (ModularM (Fin 3))).submatrix ecast ecast =
        1 - t • m3ExplicitJacobiMatrix := by
      rw [← latticeJacobiMatrix_modularM3_submatrix_eq hdim]
      ext i j
      simp [ecast, Matrix.one_apply]
    rw [hsub, hmat, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      m3ExplicitJacobiMatrix, Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_false, and_self,
      or_self, ↓reduceIte, mul_zero, sub_zero, and_true, or_true, true_or, zero_sub]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hval : 1 * 1 * 1 - 1 * -(t * Real.sqrt 3) * -(t * Real.sqrt 3) -
        -(t * (Real.sqrt 3 / 2)) * -(t * (Real.sqrt 3 / 2)) * 1 + 0 +
        0 * -(t * (Real.sqrt 3 / 2)) * -(t * Real.sqrt 3) = 1 - (15 / 4 : ℝ) * t ^ 2 := by
      calc
        1 * 1 * 1 - 1 * -(t * Real.sqrt 3) * -(t * Real.sqrt 3) -
            -(t * (Real.sqrt 3 / 2)) * -(t * (Real.sqrt 3 / 2)) * 1 + 0 +
            0 * -(t * (Real.sqrt 3 / 2)) * -(t * Real.sqrt 3)
          = 1 - t ^ 2 * (Real.sqrt 3 ^ 2 + Real.sqrt 3 ^ 2 / 4) := by ring
        _ = 1 - (15 / 4 : ℝ) * t ^ 2 := by rw [hsq]; ring
    rw [hval]
    exact ht
  have he : e ((1 : radialSubspace (ModularM (Fin 3)) →ₗ[ℝ] radialSubspace (ModularM (Fin 3))) -
      t • radialRestriction (ModularM (Fin 3))) =
      1 - t • latticeJacobiMatrix (ModularM (Fin 3)) := by
    rw [map_sub, map_one, map_smul]
    change 1 - t • LinearMap.toMatrix _ _ (radialRestriction (ModularM (Fin 3))) = _
    rw [toMatrix_radialRestriction (ModularM (Fin 3))]
  refine ⟨e.injective ?_, e.injective ?_⟩ <;>
    rw [map_mul, map_one, he, e.apply_symm_apply]
  · exact Matrix.mul_nonsing_inv _ hdetA.isUnit
  · exact Matrix.nonsing_inv_mul _ hdetA.isUnit

private lemma injective_one_sub_radialCompression_modularM3 (t : ℝ)
    (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    Function.Injective ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
      EuclideanSpace ℝ (ModularM (Fin 3))) - t • radialCompression (ModularM (Fin 3))) := by
  let L := ModularM (Fin 3)
  let invR := (LinearMap.toMatrixAlgEquiv (radialBasis (ModularM (Fin 3))).toBasis).symm
    (1 - t • latticeJacobiMatrix (ModularM (Fin 3)))⁻¹
  have hmul2 := (radialRestriction_spec_modularM3 t ht).2
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv_mem : v ∈ radialSubspace L := by
    have hv' : v = t • radialCompression L v := sub_eq_zero.mp hv
    exact hv' ▸ Submodule.smul_mem _ _ (radialProj_mem_radialSubspace L _)
  have h := congrArg (fun f ↦ f ⟨v, hv_mem⟩) hmul2
  change invR ((1 - t • radialRestriction L) ⟨v, hv_mem⟩) = ⟨v, hv_mem⟩ at h
  rw [show ((1 - t • radialRestriction L) ⟨v, hv_mem⟩) = 0 from Subtype.ext hv, map_zero] at h
  exact congrArg Subtype.val h.symm

/-- Repaired $(0,0)$-resolvent of `radialCompression (ModularM (Fin 3))`. -/
theorem m3_resolvent_zero_radialCompression (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    inner ℝ (radialVec (ModularM (Fin 3)) 0)
      (Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
        EuclideanSpace ℝ (ModularM (Fin 3))) - t • radialCompression (ModularM (Fin 3)))
        (radialVec (ModularM (Fin 3)) 0)) =
      (1 - 3 * t ^ 2) / (1 - (15 / 4 : ℝ) * t ^ 2) := by
  rw [inner_radialVec_zero_inverse_radialCompression (ModularM (Fin 3)) t
    (jacobiDetEval_modularM3_ne_zero t ht), m3_resolvent_zero_jacobiMatrix t ht]

/-- Top-rank $(2,2)$-resolvent of `radialCompression (ModularM (Fin 3))`. -/
theorem m3_resolvent_top_radialCompression (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    inner ℝ (radialVec (ModularM (Fin 3)) 2)
      (Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
        EuclideanSpace ℝ (ModularM (Fin 3))) - t • radialCompression (ModularM (Fin 3)))
        (radialVec (ModularM (Fin 3)) 2)) =
      (1 - (3 / 4 : ℝ) * t ^ 2) / (1 - (15 / 4 : ℝ) * t ^ 2) := by
  let L := ModularM (Fin 3)
  let e := LinearMap.toMatrixAlgEquiv (radialBasis L).toBasis
  let invR : radialSubspace L →ₗ[ℝ] radialSubspace L := e.symm (1 - t • latticeJacobiMatrix L)⁻¹
  have hmul1 := (radialRestriction_spec_modularM3 t ht).1
  let TJ : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L := 1 - t • radialCompression L
  have hTJ_inj := injective_one_sub_radialCompression_modularM3 t ht
  let eTJ := LinearEquiv.ofBijective TJ ⟨hTJ_inj, LinearMap.surjective_of_injective hTJ_inj⟩
  let uTJ : (EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L)ˣ :=
    ⟨TJ, eTJ.symm.toLinearMap, LinearMap.ext eTJ.apply_symm_apply,
      LinearMap.ext eTJ.symm_apply_apply⟩
  let i2 : Fin (latticeRank L + 1) := Fin.last (latticeRank L)
  let w : radialSubspace L := invR (radialBasis L i2)
  have hrad2 : radialVec L (latticeRank L) = radialVec L 2 :=
    congrArg (radialVec L) latticeRank_modularM3
  have hw_eq : TJ (w : EuclideanSpace ℝ L) = radialVec L 2 := by
    have h := congrArg (fun f ↦ f (radialBasis L i2)) hmul1
    change (1 - t • radialRestriction L) w = radialBasis L i2 at h
    simpa [TJ, coe_radialRestriction_apply, i2, hrad2] using congrArg Subtype.val h
  have hinv_T : Ring.inverse TJ (radialVec L 2) = (w : EuclideanSpace ℝ L) := by
    change Ring.inverse (uTJ : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L) (radialVec L 2) = _
    rw [Ring.inverse_unit, ← hw_eq]
    exact eTJ.symm_apply_apply (w : EuclideanSpace ℝ L)
  have hbasis2 : radialVec L 2 = (radialBasis L i2 : EuclideanSpace ℝ L) := by
    rw [← hrad2]; simp [i2]
  have hmat : LinearMap.toMatrix (radialBasis L).toBasis (radialBasis L).toBasis invR =
      (1 - t • latticeJacobiMatrix L)⁻¹ := e.apply_symm_apply _
  have hinner : inner ℝ (radialBasis L i2) (invR (radialBasis L i2)) =
      (1 - t • latticeJacobiMatrix L)⁻¹ i2 i2 := by
    rw [← hmat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rw [hinv_T, hbasis2]
  exact hinner.trans (m3_resolvent_top_jacobiMatrix t ht)

private lemma hamiltonian_modularM3_atom (i : Fin 3) :
    hamiltonian (ModularM (Fin 3)) (basisVec (ModularM.atom i)) =
      (1 / 2 : ℝ) • basisVec (⊥ : ModularM (Fin 3)) + basisVec (⊤ : ModularM (Fin 3)) := by
  classical
  have hatoms : atomsFinset (ModularM (Fin 3)) = Finset.univ.image ModularM.atom := by
    ext a; simp only [mem_atomsFinset, isAtom_modularM_iff, Finset.mem_image, Finset.mem_univ,
      true_and, eq_comm]
  rw [hamiltonian_def, LinearMap.sum_apply, hatoms,
    Finset.sum_image (fun _ _ _ _ h ↦ ModularM.atom.inj h)]
  have hterm : ∀ j : Fin 3, atomHamiltonian (ModularM.atom j) (basisVec (ModularM.atom i)) =
      if j = i then (1 / 2 : ℝ) • basisVec (⊥ : ModularM (Fin 3))
      else (1 / 2 : ℝ) • basisVec (⊤ : ModularM (Fin 3)) := by
    intro j
    have hadj : LinearMap.adjoint (creationOp (ModularM.atom j))
        (basisVec (ModularM.atom i)) =
        if j = i then basisVec (⊥ : ModularM (Fin 3)) else 0 := by
      refine ext_inner_left ℝ fun u ↦ ?_
      rw [← sum_inner_basisVec u]
      simp only [sum_inner, inner_smul_left]
      refine Finset.sum_congr rfl fun x _ ↦ congrArg _ ?_
      rw [LinearMap.adjoint_inner_right, creationOp_basisVec]
      rcases x with _ | k | _
      · rw [← ModularM.bot_eq, inf_bot_eq, sup_bot_eq]
        by_cases hji : j = i
        · subst hji; simp
        · simp [inner_basisVec, hji, ModularM.atom.injEq]
      · by_cases hjk : j = k
        · subst hjk
          have hne : ModularM.atom j ≠ (⊥ : ModularM (Fin 3)) := fun h ↦ by cases h
          rw [inf_idem]
          simp only [hne, ↓reduceIte, inner_zero_left]
          by_cases hji : j = i <;> simp [hji, inner_basisVec, ModularM.bot_eq]
        · rw [ModularM.atom_inf_atom_of_ne hjk, ModularM.atom_sup_atom_of_ne hjk]
          simp only [← ModularM.bot_eq, ↓reduceIte, inner_basisVec]
          by_cases hji : j = i <;> simp [hji, inner_basisVec, ModularM.bot_eq]
      · have hne : ModularM.atom j ≠ (⊥ : ModularM (Fin 3)) := fun h ↦ by cases h
        rw [← ModularM.top_eq, inf_top_eq]
        simp only [hne, ↓reduceIte, inner_zero_left]
        by_cases hji : j = i <;> simp [hji, inner_basisVec, ModularM.bot_eq, ModularM.top_eq]
    rw [atomHamiltonian_def, LinearMap.smul_apply, LinearMap.add_apply, creationOp_basisVec, hadj]
    by_cases hji : j = i
    · subst hji
      have hne : ModularM.atom j ≠ (⊥ : ModularM (Fin 3)) := fun h ↦ by cases h
      rw [inf_idem]
      simp only [hne, ↓reduceIte, zero_add]
    · rw [ModularM.atom_inf_atom_of_ne hji, ModularM.atom_sup_atom_of_ne hji]
      simp [hji, ModularM.bot_eq, ModularM.top_eq]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have herase : ∑ x ∈ Finset.univ.erase i,
      (if x = i then (1 / 2 : ℝ) • basisVec (⊥ : ModularM (Fin 3))
      else (1 / 2 : ℝ) • basisVec (⊤ : ModularM (Fin 3))) =
      basisVec (⊤ : ModularM (Fin 3)) := by
    rw [Finset.sum_congr rfl (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦
      ((Finset.mem_erase.mp hx).1 h).elim), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      two_nsmul, ← two_smul ℝ, smul_smul]
    norm_num
  rw [herase]

private lemma hamiltonian_modularM3_eq_zero_of_orth
    {v : EuclideanSpace ℝ (ModularM (Fin 3))}
    (hv : v ∈ (radialSubspace (ModularM (Fin 3)))ᗮ) :
    hamiltonian (ModularM (Fin 3)) v = 0 := by
  have hbot : inner ℝ (basisVec (⊥ : ModularM (Fin 3))) v = 0 := by
    rw [← radialVec_zero]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (radialVec_mem_radialSubspace _ (by omega))
  have htop : inner ℝ (basisVec (⊤ : ModularM (Fin 3))) v = 0 := by
    rw [← radialVec_latticeRank]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (radialVec_mem_radialSubspace _ le_rfl)
  have hrad1 : inner ℝ (radialVec (ModularM (Fin 3)) 1) v = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv _
      (radialVec_mem_radialSubspace _ (by rw [latticeRank_modularM3]; omega))
  have hsum_atoms : (∑ i : Fin 3, inner ℝ (basisVec (ModularM.atom i)) v) = 0 := by
    rw [radialVec_def, rankLayer_modularM3_one,
      Finset.sum_image (fun _ _ _ _ h ↦ ModularM.atom.inj h), inner_smul_left,
      starRingEnd_apply, star_trivial, sum_inner, layerCard_modularM3_one] at hrad1
    have hsqrt : (Real.sqrt (3 : ℕ))⁻¹ ≠ 0 := by positivity
    exact mul_left_cancel₀ hsqrt (by simpa using hrad1)
  have hv_exp : v = ∑ i : Fin 3, inner ℝ (basisVec (ModularM.atom i)) v •
      basisVec (ModularM.atom i) := by
    nth_rw 1 [← sum_inner_basisVec v]
    have huniv : (Finset.univ : Finset (ModularM (Fin 3))) =
        insert (⊥ : ModularM (Fin 3))
          (insert (⊤ : ModularM (Fin 3)) (Finset.univ.image ModularM.atom)) := by
      ext x; rcases x with _ | i | _ <;> simp [ModularM.bot_eq, ModularM.top_eq]
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ ModularM.atom.inj h), hbot, htop, zero_smul, zero_smul,
      zero_add, zero_add]
  nth_rw 1 [hv_exp]
  rw [map_sum]
  simp_rw [map_smul, hamiltonian_modularM3_atom, ← Finset.sum_smul, hsum_atoms, zero_smul]

private lemma radialCompression_eq_hamiltonian_modularM3
    {v : EuclideanSpace ℝ (ModularM (Fin 3))} (hv : v ∈ radialSubspace (ModularM (Fin 3))) :
    radialCompression (ModularM (Fin 3)) v = hamiltonian (ModularM (Fin 3)) v := by
  change (radialSubspace (ModularM (Fin 3))).starProjection
    (hamiltonian (ModularM (Fin 3)) ((radialSubspace (ModularM (Fin 3))).starProjection v)) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hv,
    Submodule.starProjection_eq_self_iff.mpr (radialSubspace_invariant_modularM3 v hv)]

private lemma ringInverse_one_sub_hamiltonian_eq_radialCompression_modularM3
    (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0)
    {u : EuclideanSpace ℝ (ModularM (Fin 3))} (hu : u ∈ radialSubspace (ModularM (Fin 3))) :
    Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
      EuclideanSpace ℝ (ModularM (Fin 3))) - t • hamiltonian (ModularM (Fin 3))) u =
    Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
      EuclideanSpace ℝ (ModularM (Fin 3))) - t • radialCompression (ModularM (Fin 3))) u := by
  let L := ModularM (Fin 3)
  let R := radialSubspace L
  let TH : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L := 1 - t • hamiltonian L
  let TJ : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L := 1 - t • radialCompression L
  have hTJ_inj := injective_one_sub_radialCompression_modularM3 t ht
  have hTH_inj : Function.Injective TH := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let v₁ : EuclideanSpace ℝ L := R.starProjection v
    let v₂ : EuclideanSpace ℝ L := v - R.starProjection v
    have hv1 : v₁ ∈ R := R.starProjection_apply_mem v
    have hv2 : v₂ ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hv_eq : v = v₁ + v₂ := (add_sub_cancel v₁ v).symm
    have hH2 : hamiltonian L v₂ = 0 := hamiltonian_modularM3_eq_zero_of_orth hv2
    have hTH_split : TH v = TJ v₁ + v₂ := by
      change v - t • hamiltonian L v = (v₁ - t • radialCompression L v₁) + v₂
      rw [hv_eq, map_add, hH2, add_zero, radialCompression_eq_hamiltonian_modularM3 hv1]
      abel
    rw [hTH_split] at hv
    have hTJ1_R : TJ v₁ ∈ R :=
      Submodule.sub_mem _ hv1 (Submodule.smul_mem _ _ (radialProj_mem_radialSubspace L _))
    have hv2_zero : v₂ = 0 := by
      have hmem : v₂ ∈ R := by
        have := Submodule.neg_mem R hTJ1_R
        rwa [show -TJ v₁ = v₂ by rw [← eq_neg_of_add_eq_zero_right hv]] at this
      exact (Submodule.mem_orthogonal R v₂).mp hv2 v₂ hmem |> inner_self_eq_zero.mp
    have hv1_zero : v₁ = 0 := hTJ_inj (by simpa [TJ, hv2_zero] using hv)
    rw [hv_eq, hv1_zero, hv2_zero, add_zero]
  let eTJ := LinearEquiv.ofBijective TJ ⟨hTJ_inj, LinearMap.surjective_of_injective hTJ_inj⟩
  let uTJ : (EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L)ˣ :=
    ⟨TJ, eTJ.symm.toLinearMap, LinearMap.ext eTJ.apply_symm_apply,
      LinearMap.ext eTJ.symm_apply_apply⟩
  let eTH := LinearEquiv.ofBijective TH ⟨hTH_inj, LinearMap.surjective_of_injective hTH_inj⟩
  let uTH : (EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L)ˣ :=
    ⟨TH, eTH.symm.toLinearMap, LinearMap.ext eTH.apply_symm_apply,
      LinearMap.ext eTH.symm_apply_apply⟩
  let w : EuclideanSpace ℝ L := Ring.inverse TJ u
  have hw_eq : TJ w = u := by
    change TJ (Ring.inverse (uTJ : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L) u) = u
    rw [Ring.inverse_unit]
    exact eTJ.apply_symm_apply u
  have hw_R : w ∈ R := by
    have : w = u + t • radialCompression L w := by
      have hw' : w - t • radialCompression L w = u := hw_eq
      rw [← hw']; abel
    rw [this]
    exact Submodule.add_mem _ hu (Submodule.smul_mem _ _ (radialProj_mem_radialSubspace L _))
  have hw_TH : TH w = u := by
    change w - t • hamiltonian L w = u
    rw [← radialCompression_eq_hamiltonian_modularM3 hw_R]
    exact hw_eq
  change Ring.inverse (uTH : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L) u = w
  rw [Ring.inverse_unit, ← hw_TH]
  exact eTH.symm_apply_apply w

/-- Repaired vacuum $(0,0)$-resolvent of `hamiltonian (ModularM (Fin 3))`. -/
theorem m3_resolvent_zero_hamiltonian (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    inner ℝ (basisVec (⊥ : ModularM (Fin 3)))
      (Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
        EuclideanSpace ℝ (ModularM (Fin 3))) - t • hamiltonian (ModularM (Fin 3)))
        (basisVec (⊥ : ModularM (Fin 3)))) =
      (1 - 3 * t ^ 2) / (1 - (15 / 4 : ℝ) * t ^ 2) := by
  rw [← radialVec_zero (ModularM (Fin 3)),
    ringInverse_one_sub_hamiltonian_eq_radialCompression_modularM3 t ht
      (radialVec_mem_radialSubspace _ (by omega)),
    m3_resolvent_zero_radialCompression t ht]

/-- Top-rank $(2,2)$-resolvent of `hamiltonian (ModularM (Fin 3))`. -/
theorem m3_resolvent_top_hamiltonian (t : ℝ) (ht : 1 - (15 / 4 : ℝ) * t ^ 2 ≠ 0) :
    inner ℝ (basisVec (⊤ : ModularM (Fin 3)))
      (Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
        EuclideanSpace ℝ (ModularM (Fin 3))) - t • hamiltonian (ModularM (Fin 3)))
        (basisVec (⊤ : ModularM (Fin 3)))) =
      (1 - (3 / 4 : ℝ) * t ^ 2) / (1 - (15 / 4 : ℝ) * t ^ 2) := by
  rw [← radialVec_latticeRank (ModularM (Fin 3)), latticeRank_modularM3,
    ringInverse_one_sub_hamiltonian_eq_radialCompression_modularM3 t ht
      (radialVec_mem_radialSubspace _ (by rw [latticeRank_modularM3])),
    m3_resolvent_top_radialCompression t ht]

private lemma radialCompression_modularM3_rho0 :
    radialCompression (ModularM (Fin 3)) (radialVec (ModularM (Fin 3)) 0) =
      (Real.sqrt 3 / 2) • radialVec (ModularM (Fin 3)) 1 := by
  have h := radialCompression_radialVec (ModularM (Fin 3)) (k := 0) (by omega)
  rw [Nat.cast_zero, zero_sub, intJacobiBeta_neg_one, zero_smul, zero_add,
    show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by rfl, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
    intJacobiBeta_natCast, intRadialVec_natCast, jacobiBeta_modularM3_zero] at h
  exact h

private lemma radialCompression_modularM3_rho1 :
    radialCompression (ModularM (Fin 3)) (radialVec (ModularM (Fin 3)) 1) =
      (Real.sqrt 3 / 2) • radialVec (ModularM (Fin 3)) 0 +
        (Real.sqrt 3) • radialVec (ModularM (Fin 3)) 2 := by
  have h := radialCompression_radialVec (ModularM (Fin 3)) (k := 1)
    (by rw [latticeRank_modularM3]; omega)
  rw [show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by rfl,
    show ((1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl, intJacobiBeta_natCast, intRadialVec_natCast,
    intJacobiBeta_natCast, intRadialVec_natCast, jacobiBeta_modularM3_zero,
    jacobiBeta_modularM3_one] at h
  exact h

private lemma radialCompression_modularM3_rho2 :
    radialCompression (ModularM (Fin 3)) (radialVec (ModularM (Fin 3)) 2) =
      (Real.sqrt 3) • radialVec (ModularM (Fin 3)) 1 := by
  have h := radialCompression_radialVec (ModularM (Fin 3)) (k := 2) (by rw [latticeRank_modularM3])
  rw [show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by rfl, intJacobiBeta_natCast, intRadialVec_natCast,
    intJacobiBeta_natCast, jacobiBeta_modularM3_one,
    jacobiBeta_eq_zero_of_ge (ModularM (Fin 3)) (by rw [latticeRank_modularM3]), zero_smul,
    add_zero] at h
  exact h

private lemma radialCompression_modularM3_pow_rho0 (k : ℕ) :
    (radialCompression (ModularM (Fin 3)) ^ (k + 1)) (radialVec (ModularM (Fin 3)) 0) =
      if Even k then
        ((15 / 4 : ℝ) ^ (k / 2) * (Real.sqrt 3 / 2)) • radialVec (ModularM (Fin 3)) 1
      else
        ((15 / 4 : ℝ) ^ (k / 2)) •
          ((3 / 4 : ℝ) • radialVec (ModularM (Fin 3)) 0 +
            (3 / 2 : ℝ) • radialVec (ModularM (Fin 3)) 2) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, ite_eq_left_iff.mpr (fun h ↦ (h Even.zero).elim), Nat.zero_div,
      pow_zero, one_mul]
    exact radialCompression_modularM3_rho0
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    by_cases hm : Even m
    · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      have hdiv : (m + 1) / 2 = m / 2 := by obtain ⟨r, rfl⟩ := hm; omega
      simp only [hm, ↓reduceIte, hodd, hdiv, map_smul, radialCompression_modularM3_rho1,
        smul_add, smul_smul]
      congr 1
      · congr 1
        have hsq : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
          rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [mul_assoc, hsq]
      · congr 1
        have hsq : (Real.sqrt 3 / 2) * Real.sqrt 3 = 3 / 2 := by
          rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]
        rw [mul_assoc, hsq]
    · have heven : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      obtain ⟨r, rfl⟩ := hodd
      have hdiv1 : (2 * r + 1) / 2 = r := by omega
      have hdiv2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      simp only [hm, ↓reduceIte, heven, hdiv1, hdiv2, map_smul, map_add,
        radialCompression_modularM3_rho0, radialCompression_modularM3_rho2, smul_smul, ← add_smul]
      congr 1; rw [pow_succ']; ring

private lemma inner_radialVec_zero_pow_modularM3 (k : ℕ) :
    inner ℝ (radialVec (ModularM (Fin 3)) 0)
      ((radialCompression (ModularM (Fin 3)) ^ k) (radialVec (ModularM (Fin 3)) 0)) =
      if k = 0 then 1
      else if Even k then (3 / 4 : ℝ) * (15 / 4 : ℝ) ^ (k / 2 - 1)
      else 0 := by
  have h00 : inner ℝ (radialVec (ModularM (Fin 3)) 0) (radialVec (ModularM (Fin 3)) 0) = 1 := by
    have h := inner_radialVec (ModularM (Fin 3)) (k := 0) (j := 0) (by omega) (by omega)
    rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim)] at h
    exact h
  have h01 : inner ℝ (radialVec (ModularM (Fin 3)) 0) (radialVec (ModularM (Fin 3)) 1) = 0 :=
    inner_radialVec_eq_zero_of_ne (ModularM (Fin 3)) (by omega)
  have h02 : inner ℝ (radialVec (ModularM (Fin 3)) 0) (radialVec (ModularM (Fin 3)) 2) = 0 :=
    inner_radialVec_eq_zero_of_ne (ModularM (Fin 3)) (by omega)
  cases k with
  | zero => exact h00
  | succ m =>
    rw [radialCompression_modularM3_pow_rho0 m]
    by_cases hm : Even m
    · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, ↓reduceIte, inner_smul_right, h01, mul_zero, Nat.succ_ne_zero, hodd]
    · have heven : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      obtain ⟨r, rfl⟩ := hodd
      have hdiv1 : (2 * r + 1) / 2 = r := by omega
      have hdiv2 : (2 * r + 1 + 1) / 2 - 1 = r := by omega
      simp only [hm, ↓reduceIte, hdiv1, inner_smul_right, inner_add_right, h00, h02, mul_one,
        mul_zero, add_zero, Nat.succ_ne_zero, heven, hdiv2]
      ring

/-- Explicit comparison on `ModularM (Fin 3)` at $t = 1/2$ separating the true $(0,0)$-vacuum
resolvent from the leading-minor ratio $D_1(t)/D_2(t)$:
1. $D_2(1/2) = 1/16 \ne 0$;
2. the Neumann power series $\sum_{k=0}^\infty (1/2)^k \langle \rho_0, J_{M_3}^k \rho_0 \rangle$
   converges to $4$;
3. the vacuum resolvent $\langle \rho_0, (I - \frac{1}{2} J_{M_3})^{-1} \rho_0 \rangle = 4$;
4. $D_1(1/2)/D_2(1/2) = 13 \ne 4$. -/
theorem modularM3_resolvent_erratum_counterexample :
    jacobiDetEval (jacobiBeta (ModularM (Fin 3))) (latticeRank (ModularM (Fin 3))) (1 / 2) =
      (1 / 16 : ℝ) ∧
    HasSum
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k *
        inner ℝ (radialVec (ModularM (Fin 3)) 0)
          ((radialCompression (ModularM (Fin 3)) ^ k) (radialVec (ModularM (Fin 3)) 0)))
      4 ∧
    inner ℝ (radialVec (ModularM (Fin 3)) 0)
      (Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
        EuclideanSpace ℝ (ModularM (Fin 3))) -
        (1 / 2 : ℝ) • radialCompression (ModularM (Fin 3)))
        (radialVec (ModularM (Fin 3)) 0)) = 4 ∧
    jacobiDetEval (jacobiBeta (ModularM (Fin 3))) 1 (1 / 2) /
      jacobiDetEval (jacobiBeta (ModularM (Fin 3))) 2 (1 / 2) = 13 ∧
    inner ℝ (radialVec (ModularM (Fin 3)) 0)
      (Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
        EuclideanSpace ℝ (ModularM (Fin 3))) -
        (1 / 2 : ℝ) • radialCompression (ModularM (Fin 3)))
        (radialVec (ModularM (Fin 3)) 0)) ≠
      jacobiDetEval (jacobiBeta (ModularM (Fin 3))) 1 (1 / 2) /
        jacobiDetEval (jacobiBeta (ModularM (Fin 3))) 2 (1 / 2) := by
  have hdet : jacobiDetEval (jacobiBeta (ModularM (Fin 3)))
      (latticeRank (ModularM (Fin 3))) (1 / 2) = (1 / 16 : ℝ) := by
    rw [latticeRank_modularM3, show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiDetEval_modularM3_two]
    norm_num
  have hres : inner ℝ (radialVec (ModularM (Fin 3)) 0)
      (Ring.inverse ((1 : EuclideanSpace ℝ (ModularM (Fin 3)) →ₗ[ℝ]
        EuclideanSpace ℝ (ModularM (Fin 3))) -
        (1 / 2 : ℝ) • radialCompression (ModularM (Fin 3)))
        (radialVec (ModularM (Fin 3)) 0)) = 4 := by
    rw [m3_resolvent_zero_radialCompression (1 / 2) (by norm_num)]
    norm_num
  have hratio : jacobiDetEval (jacobiBeta (ModularM (Fin 3))) 1 (1 / 2) /
      jacobiDetEval (jacobiBeta (ModularM (Fin 3))) 2 (1 / 2) = 13 := by
    rw [jacobiDetEval_modularM3_one, jacobiDetEval_modularM3_two]
    norm_num
  have hsum : HasSum
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k *
        inner ℝ (radialVec (ModularM (Fin 3)) 0)
          ((radialCompression (ModularM (Fin 3)) ^ k) (radialVec (ModularM (Fin 3)) 0)))
      4 := by
    let f : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k *
      inner ℝ (radialVec (ModularM (Fin 3)) 0)
        ((radialCompression (ModularM (Fin 3)) ^ k) (radialVec (ModularM (Fin 3)) 0))
    have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
      dsimp only [f]
      rw [inner_radialVec_zero_pow_modularM3]
      split_ifs <;> positivity
    rw [hasSum_iff_tendsto_nat_of_nonneg hf_nonneg]
    have hpartial : ∀ N : ℕ, (∑ k ∈ Finset.range (N + 1), f k) =
        1 + ∑ m ∈ Finset.range (N / 2), (3 / 16 : ℝ) * (15 / 16 : ℝ) ^ m := by
      intro N
      induction N with
      | zero => simp [f]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hne : Even (n + 1)
        · have ⟨r, hr⟩ := hne
          have hdiv : (n + 1) / 2 - 1 = r - 1 := by omega
          have hndiv : n / 2 = r - 1 := by omega
          have hdiv1 : (n + 1) / 2 = n / 2 + 1 := by omega
          have hpow_half : (1 / 2 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (r - 1) := by
            rw [show n + 1 = 2 * (r - 1) + 2 by omega, pow_add, pow_mul]
            ring
          have hf_succ : f (n + 1) = (3 / 16 : ℝ) * (15 / 16 : ℝ) ^ (n / 2) := by
            dsimp only [f]
            rw [inner_radialVec_zero_pow_modularM3]
            simp only [Nat.succ_ne_zero, ↓reduceIte, hne, hdiv, hndiv]
            rw [hpow_half, show (15 / 16 : ℝ) = (1 / 4 : ℝ) * (15 / 4 : ℝ) by norm_num, mul_pow]
            ring
          rw [hf_succ, hdiv1, Finset.sum_range_succ]
          ring
        · have hdiv1 : (n + 1) / 2 = n / 2 := by
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hne; omega
          have hf_succ : f (n + 1) = 0 := by
            dsimp only [f]
            rw [inner_radialVec_zero_pow_modularM3]
            simp only [Nat.succ_ne_zero, ↓reduceIte, hne, mul_zero]
          rw [hf_succ, hdiv1, add_zero]
    have hgeom : HasSum (fun m : ℕ ↦ (3 / 16 : ℝ) * (15 / 16 : ℝ) ^ m) 3 := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 15 / 16)
        (by norm_num : (15 / 16 : ℝ) < 1)).mul_left (3 / 16 : ℝ)
      simpa using (by convert hg; norm_num :
        HasSum (fun m : ℕ ↦ (3 / 16 : ℝ) * (15 / 16 : ℝ) ^ m) 3)
    have htend : Filter.Tendsto
        (fun N : ℕ ↦ 1 + ∑ m ∈ Finset.range (N / 2), (3 / 16 : ℝ) * (15 / 16 : ℝ) ^ m)
        Filter.atTop (nhds 4) := by
      have hdiv_tend : Filter.Tendsto (fun N : ℕ ↦ N / 2) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        exact ⟨2 * b, fun a ha ↦ by omega⟩
      have hsum_tend := ((hasSum_iff_tendsto_nat_of_nonneg
        (fun m ↦ by positivity) 3).mp hgeom).comp hdiv_tend
      have hadd := hsum_tend.const_add (1 : ℝ)
      rw [show (1 + 3 : ℝ) = 4 by norm_num] at hadd
      exact hadd
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine htend.congr fun N ↦ (hpartial N).symm
  refine ⟨hdet, hsum, hres, hratio, ?_⟩
  rw [hres, hratio]
  norm_num

end ModularM3Resolvent

/-! ### 4. Radial Non-Invariance on $\mathrm{B}_1 \times M_3$ -/

section BoolProdModularM3

private lemma rk_bool_false : rk false = 0 := rk_bot

private lemma rk_bool_true : rk true = 1 := by
  have hat : IsAtom (true : Bool) := ⟨by decide, fun z hz ↦ by cases z <;> simp_all⟩
  exact rk_of_isAtom hat

private lemma isAtomistic_bool : IsAtomistic Bool where
  isLUB_atoms b := by
    cases b
    · exact ⟨∅, isLUB_empty_iff.mpr (fun _ ↦ bot_le), by simp⟩
    · refine ⟨{true}, isLUB_singleton, fun a ha ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp ha]
      exact ⟨by decide, fun z hz ↦ by cases z <;> simp_all⟩

/-- `Bool × ModularM (Fin 3)` is a $10$-element rank-$3$ finite geometric lattice. -/
theorem boolProdModularM3_geometric_data :
    Fintype.card (Bool × ModularM (Fin 3)) = 10 ∧
    latticeRank (Bool × ModularM (Fin 3)) = 3 ∧
    IsAtomistic (Bool × ModularM (Fin 3)) ∧
    IsUpperModularLattice (Bool × ModularM (Fin 3)) := by
  let _ : IsAtomistic Bool := isAtomistic_bool
  refine ⟨?_, ?_, inferInstance, inferInstance⟩
  · rw [Fintype.card_prod, Fintype.card_bool]
    have hcard : Fintype.card (ModularM (Fin 3)) = 5 := by
      rw [Fintype.card_congr
        { toFun := fun
            | .bot => Sum.inl ()
            | .atom i => Sum.inr (Sum.inl i)
            | .top => Sum.inr (Sum.inr ())
          invFun := fun
            | Sum.inl () => .bot
            | Sum.inr (Sum.inl i) => .atom i
            | Sum.inr (Sum.inr ()) => .top
          left_inv := fun x ↦ by rcases x with _ | i | _ <;> rfl
          right_inv := fun y ↦ by rcases y with ⟨⟩ | (i | ⟨⟩) <;> rfl }]
      simp
    rw [hcard]
  · rw [latticeRank_prod, latticeRank_def, show (⊤ : Bool) = true from rfl, rk_bool_true,
      latticeRank_modularM3]

private lemma atomsFinset_boolProdModularM3 :
    atomsFinset (Bool × ModularM (Fin 3)) =
      {(true, (⊥ : ModularM (Fin 3))), (false, ModularM.atom 0),
        (false, ModularM.atom 1), (false, ModularM.atom 2)} := by
  ext ⟨b, x⟩
  simp only [mem_atomsFinset, isAtom_prod_iff, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  have hb : IsAtom b ↔ b = true := by
    cases b
    · simp [IsAtom]
    · exact iff_of_true ⟨by decide, fun z hz ↦ by cases z <;> simp_all⟩ rfl
  rw [hb, isAtom_modularM_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, i, rfl⟩)
    · left; exact ⟨rfl, rfl⟩
    · fin_cases i
      · right; left; exact ⟨rfl, rfl⟩
      · right; right; left; exact ⟨rfl, rfl⟩
      · right; right; right; exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, 0, rfl⟩
    · right; exact ⟨rfl, 1, rfl⟩
    · right; exact ⟨rfl, 2, rfl⟩

private lemma rankLayer_one_boolProdModularM3 :
    rankLayer (Bool × ModularM (Fin 3)) 1 =
      {(true, (⊥ : ModularM (Fin 3))), (false, ModularM.atom 0),
        (false, ModularM.atom 1), (false, ModularM.atom 2)} := by
  ext ⟨b, x⟩
  simp only [mem_rankLayer, rk_prod, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b <;> rcases x with _ | i | _
  · simp [rk_bool_false, ← ModularM.bot_eq]
  · rw [rk_bool_false, rk_modularM3_atom, zero_add]
    constructor
    · intro _; right
      fin_cases i
      · left; exact ⟨rfl, rfl⟩
      · right; left; exact ⟨rfl, rfl⟩
      · right; right; exact ⟨rfl, rfl⟩
    · intro _; rfl
  · simp [rk_bool_false, ← ModularM.top_eq, rk_modularM3_top]
  · simp [← ModularM.bot_eq]
  · simp [rk_modularM3_atom]
  · simp [← ModularM.top_eq, rk_modularM3_top]

private lemma inner_basisVec_mem_radialSubspace_const {L : Type*} [Preorder L] [OrderTop L]
    [Fintype L] {w : EuclideanSpace ℝ L} (hw : w ∈ radialSubspace L) {x y : L}
    (hrk : rk x = rk y) :
    inner ℝ (basisVec x) w = inner ℝ (basisVec y) w := by
  rw [radialSubspace_def] at hw
  induction hw using Submodule.span_induction with
  | mem _ hk =>
    obtain ⟨i, rfl⟩ := hk
    rw [inner_basisVec_radialVec, inner_basisVec_radialVec, hrk]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp only [inner_add_right, ih1, ih2]
  | smul c _ _ ih => simp only [inner_smul_right, ih]

private lemma inner_basisVec_hamiltonian_radialVec_one_boolProdModularM3
    {z : Bool × ModularM (Fin 3)} (hz : rk z = 2) :
    inner ℝ (basisVec z)
      (hamiltonian (Bool × ModularM (Fin 3)) (radialVec (Bool × ModularM (Fin 3)) 1)) =
      (1 / 4 : ℝ) * ∑ a ∈ atomsFinset (Bool × ModularM (Fin 3)),
        ∑ x ∈ rankLayer (Bool × ModularM (Fin 3)) 1,
          @ite ℝ (a ⊓ x = ⊥ ∧ a ⊔ x = z) (Classical.dec _) 1 0 := by
  classical
  have hcard1 : layerCard (Bool × ModularM (Fin 3)) 1 = 4 := by
    rw [layerCard_def, rankLayer_one_boolProdModularM3]
    decide
  rw [radialVec_def, hcard1]
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4, hamiltonian_def, LinearMap.sum_apply]
  simp_rw [map_smul, map_sum, inner_sum, inner_smul_right]
  rw [← Finset.mul_sum, show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ * (1 / 2 : ℝ) by norm_num, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [atomHamiltonian_def, LinearMap.smul_apply, LinearMap.add_apply, inner_sum,
    inner_smul_right, inner_add_right]
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hadj0 : inner ℝ (creationOp a (basisVec z)) (basisVec x) = 0 := by
    rw [creationOp_basisVec]
    split_ifs with hinf
    · rw [inner_basisVec]
      simp only [ite_eq_right_iff]
      intro heq
      have hlt : rk z ≤ rk (a ⊔ z) := rk_mono le_sup_right
      have hx1 : rk x = 1 := mem_rankLayer.mp hx
      rw [heq, hx1, hz] at hlt
      omega
    · exact inner_zero_left _
  rw [LinearMap.adjoint_inner_right, hadj0, add_zero, creationOp_basisVec]
  by_cases hinf : a ⊓ x = ⊥ <;> by_cases hsup : a ⊔ x = z
  · simp [hinf, hsup]
  · simp [hinf, hsup, inner_basisVec, Ne.symm hsup]
  · simp [hinf, hsup]
  · simp [hinf, hsup]

private lemma inner_boolProdModularM3_true_atom0 :
    inner ℝ (basisVec ((true, ModularM.atom 0) : Bool × ModularM (Fin 3)))
      (hamiltonian (Bool × ModularM (Fin 3)) (radialVec (Bool × ModularM (Fin 3)) 1)) =
      (1 / 2 : ℝ) := by
  have hz : rk ((true, ModularM.atom 0) : Bool × ModularM (Fin 3)) = 2 := by
    rw [rk_prod, rk_bool_true, rk_modularM3_atom]
  rw [inner_basisVec_hamiltonian_radialVec_one_boolProdModularM3 hz,
    atomsFinset_boolProdModularM3, rankLayer_one_boolProdModularM3]
  have hS : (∑ a ∈ ({(true, (⊥ : ModularM (Fin 3))), (false, ModularM.atom 0),
      (false, ModularM.atom 1), (false, ModularM.atom 2)} : Finset (Bool × ModularM (Fin 3))),
      ∑ x ∈ ({(true, (⊥ : ModularM (Fin 3))), (false, ModularM.atom 0),
      (false, ModularM.atom 1), (false, ModularM.atom 2)} : Finset (Bool × ModularM (Fin 3))),
      @ite ℝ (a ⊓ x = ⊥ ∧ a ⊔ x = (true, ModularM.atom 0)) (Classical.dec _) 1 0) = 2 := by
    classical
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Bool.true_eq_false, ModularM.atom.injEq, Fin.reduceEq, and_false, false_and, or_self,
      not_false_eq_true, Finset.sum_singleton]
    simp [Prod.ext_iff, Prod.inf_def, Prod.sup_def, ModularM.bot_eq, ModularM.atom.injEq,
      Fin.reduceEq]
    norm_num
  rw [hS]
  norm_num

private lemma inner_boolProdModularM3_false_top :
    inner ℝ (basisVec ((false, (⊤ : ModularM (Fin 3))) : Bool × ModularM (Fin 3)))
      (hamiltonian (Bool × ModularM (Fin 3)) (radialVec (Bool × ModularM (Fin 3)) 1)) =
      (3 / 2 : ℝ) := by
  have hz : rk ((false, (⊤ : ModularM (Fin 3))) : Bool × ModularM (Fin 3)) = 2 := by
    rw [rk_prod, rk_bool_false, rk_modularM3_top]
  rw [inner_basisVec_hamiltonian_radialVec_one_boolProdModularM3 hz,
    atomsFinset_boolProdModularM3, rankLayer_one_boolProdModularM3]
  have hS : (∑ a ∈ ({(true, (⊥ : ModularM (Fin 3))), (false, ModularM.atom 0),
      (false, ModularM.atom 1), (false, ModularM.atom 2)} : Finset (Bool × ModularM (Fin 3))),
      ∑ x ∈ ({(true, (⊥ : ModularM (Fin 3))), (false, ModularM.atom 0),
      (false, ModularM.atom 1), (false, ModularM.atom 2)} : Finset (Bool × ModularM (Fin 3))),
      @ite ℝ (a ⊓ x = ⊥ ∧ a ⊔ x = (false, (⊤ : ModularM (Fin 3)))) (Classical.dec _) 1 0) = 6 := by
    classical
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Bool.true_eq_false, ModularM.atom.injEq, Fin.reduceEq, and_false, false_and, or_self,
      not_false_eq_true, Finset.sum_singleton]
    simp [Prod.ext_iff, Prod.inf_def, Prod.sup_def, ModularM.bot_eq, ModularM.top_eq,
      Fin.reduceEq]
    norm_num
  rw [hS]
  norm_num

/-- Explicit non-invariance witness: on the $10$-element rank-$3$ geometric lattice
`Bool × ModularM (Fin 3)`, `radialSubspace` is not invariant under `hamiltonian`. -/
theorem not_radialSubspace_invariant_boolProdModularM3 :
    ¬ ∀ v ∈ radialSubspace (Bool × ModularM (Fin 3)),
      hamiltonian (Bool × ModularM (Fin 3)) v ∈ radialSubspace (Bool × ModularM (Fin 3)) := by
  intro hinv
  have hmem : radialVec (Bool × ModularM (Fin 3)) 1 ∈
      radialSubspace (Bool × ModularM (Fin 3)) :=
    radialVec_mem_radialSubspace _ (by rw [boolProdModularM3_geometric_data.2.1]; omega)
  have hw := hinv _ hmem
  have hrk : rk ((true, ModularM.atom 0) : Bool × ModularM (Fin 3)) =
      rk ((false, (⊤ : ModularM (Fin 3))) : Bool × ModularM (Fin 3)) := by
    rw [rk_prod, rk_prod, rk_bool_true, rk_modularM3_atom, rk_bool_false, rk_modularM3_top]
  have heq := inner_basisVec_mem_radialSubspace_const hw hrk
  rw [inner_boolProdModularM3_true_atom0, inner_boolProdModularM3_false_top] at heq
  norm_num at heq

end BoolProdModularM3

end Papers.arxiv_2603_24949
