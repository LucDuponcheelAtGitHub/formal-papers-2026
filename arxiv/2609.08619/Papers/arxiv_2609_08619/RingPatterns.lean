module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
   Gulistan Iskenderoglu, Stephen Coombes, "Phase oscillator networks with multiple and
   state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
   arXiv:2609.08619, https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
Gulistan Iskenderoglu, and Stephen Coombes, "Phase oscillator networks with multiple and
state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
arXiv:2609.08619 (v1), https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08619.RingNetworks
public import Papers.arxiv_2609_08619.RingSymmetry

/-!
# Six-Node Ring Phase-Locked Patterns (Table 1) and Appendix C $H/K$ Discrepancy

Formalizes the 14 phase-locked patterns in Table 1 of Section IV.B of Jolly, Nicks, Ruschel,
Iskenderoglu, and Coombes, "Phase oscillator networks with multiple and state-dependent delays: A
framework for exploring white matter plasticity in neurodynamics" (`arXiv:2609.08619v1`), together
with alternating-lag dynamics, twisted states, $1:2$ phase-locked exclusions, and the reflection
generator discrepancy between Appendix C and Table 1.

## Main declarations

- `Papers.arxiv_2609_08619.d6PatternH`, `Papers.arxiv_2609_08619.d6PatternK`,
  `Papers.arxiv_2609_08619.d6PatternPhases`: the 14 subgroup pairs $(H, K)$ and phase offsets
  $\phi \in \mathrm{Fin}\;6 \to \mathbb{R}$ realizing Table 1.
- `Papers.arxiv_2609_08619.d6PatternWitness`,
  `Papers.arxiv_2609_08619.periodic_d6PatternWitness`,
  `Papers.arxiv_2609_08619.spatialSymmetrySubgroup_d6PatternWitness`,
  `Papers.arxiv_2609_08619.spatioTemporalSubgroup_d6PatternWitness`: explicit cosine witnesses
  $X(t)$ whose spatial and spatio-temporal symmetry subgroups equal `d6PatternK` and `d6PatternH`.
- `Papers.arxiv_2609_08619.d6PatternPhases_isPhaseLockedState_kuramoto`,
  `Papers.arxiv_2609_08619.d6PatternPlanarWitness`,
  `Papers.arxiv_2609_08619.d6PatternPlanarWitness_isFullNetworkDDESolution`,
  `Papers.arxiv_2609_08619.symm_d6PatternPlanarWitness`: Kuramoto phase-locked and planar
  limit-cycle realizations for all 14 rows.
- `Papers.arxiv_2609_08619.alternatingLagPhases`,
  `Papers.arxiv_2609_08619.isPhaseLockedState_alternatingLag_iff`,
  `Papers.arxiv_2609_08619.isPhaseLockedState_circulant_twistedPhase_iff`:
  alternating-lag ($H = D_6, K = S^1_3$, Pattern 3) and general circulant $q$-twisted states.
- `Papers.arxiv_2609_08619.mem_spatialSymmetrySubgroup_of_fixed_of_oneToOne`,
  `Papers.arxiv_2609_08619.oneToTwoVertWitness`,
  `Papers.arxiv_2609_08619.oneToTwoVertWitness_symm`,
  `Papers.arxiv_2609_08619.oneToTwoRot3Witness`,
  `Papers.arxiv_2609_08619.oneToTwoRot3Witness_symm`,
  `Papers.arxiv_2609_08619.oneToTwoEdgeWitness`,
  `Papers.arxiv_2609_08619.oneToTwoEdgeWitness_symm`,
  `Papers.arxiv_2609_08619.excluded_oneToTwo_no_oneToOne`: why the remaining three $(H, K)$
  pairs from Lemma 1 are $1:2$ rather than $1:1$ phase-locked states.
- `Papers.arxiv_2609_08619.erratum3_edgeRefl_vs_table1_patterns`: formal proof of the Appendix
  C vs. Table 1 reflection generator discrepancy (`hexReflEdge` vs. `hexReflVert`).
- `Papers.arxiv_2609_08619.erratum5_row2_planar_finrank`: planar Table 1 Row 2 witness
  (`d6PatternPlanarWitness 1`) demonstrating $K = S^1_3 \neq \top$, $H = D_6 = N(K) \neq K$,
  $\dim_{\mathbb{R}} \mathrm{Fix}_{\mathbb{R}^6}(K) = 2$, and
  $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^2)^6}(K) = 4 \neq 2$.

## Source correspondence

Corresponds to `ChaosPaperPhaseDelays.tex`:
- Section IV.A:
  `Papers.arxiv_2609_08619.isPhaseLockedState_circulant_twistedPhase_iff`.
- Section IV.B:
  `Papers.arxiv_2609_08619.d6PatternH`, `Papers.arxiv_2609_08619.d6PatternK`,
  `Papers.arxiv_2609_08619.d6PatternWitness`, `Papers.arxiv_2609_08619.alternatingLagPhases`.
- Appendix C:
  `Papers.arxiv_2609_08619.erratum3_edgeRefl_vs_table1_patterns`,
  `Papers.arxiv_2609_08619.erratum5_row2_planar_finrank`.

## Formalization Notes

- **Reflection generator convention (Appendix C vs. Table 1)**: Appendix C defines $D_6 =
  \langle \rho, \kappa \rangle$ with edge reflection $\kappa = (1\;2)(3\;6)(4\;5)$
  (`Papers.arxiv_2609_08619.hexReflEdge`), whereas Table 1 uses the vertex reflection
  $\kappa = (2\;6)(3\;5)$ (`Papers.arxiv_2609_08619.hexReflVert`) and edge reflection
  $\kappa\rho = (1\;2)(3\;6)(4\;5)$. Rows 3 and 7 of Table 1 fail if `hexReflEdge` is
  substituted for $\kappa$ (`Papers.arxiv_2609_08619.erratum3_edgeRefl_vs_table1_patterns`).
- **Lemma 1(c) orbit rank vs. Euclidean dimension on Row 2**: Table 1 Row 2 in $\mathbb{R}^2$ has
  2 node orbits ($\dim_{\mathbb{R}} \mathrm{Fix}_{\mathbb{R}^6}(K) = 2$) and satisfies the
  nontrivial $H = N(K) \neq K$ branch of Lemma 1(c), whereas its Euclidean fixed-point dimension is
  $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^2)^6}(K) = 4$
  (`Papers.arxiv_2609_08619.erratum5_row2_planar_finrank`).
-/

public section

namespace Papers.arxiv_2609_08619

/-! ### Named subgroups of $D_6$ for Table 1 -/

section SubgroupsTable1

/-- Subgroup $S^1_3 = \langle \rho^2, \kappa \rangle \le D_6$ (Golubitsky–Stewart vertex
reflection convention). -/
@[expose] def d6SubgroupS13 : Subgroup d6PermGroup :=
  Subgroup.closure {hexRotG ^ 2, hexReflVertG}

/-- Subgroup $\mathbb{Z}_2 \times \mathbb{Z}_2 = \langle \rho^3, \kappa\rho \rangle \le D_6$. -/
@[expose] def d6SubgroupZ2xZ2Edge : Subgroup d6PermGroup :=
  Subgroup.closure {hexRotG ^ 3, hexReflEdgeG}

/-- Subgroup $\mathbb{Z}_2 \times \mathbb{Z}_2 = \langle \rho^3, \kappa \rangle \le D_6$. -/
@[expose] def d6SubgroupZ2xZ2Vert : Subgroup d6PermGroup :=
  Subgroup.closure {hexRotG ^ 3, hexReflVertG}

/-- Subgroup $\mathbb{Z}_2(\kappa\rho) = \langle \kappa\rho \rangle \le D_6$. -/
@[expose] def d6SubgroupZ2Edge : Subgroup d6PermGroup :=
  Subgroup.closure {hexReflEdgeG}

/-- Subgroup $\mathbb{Z}_2(\kappa) = \langle \kappa \rangle \le D_6$. -/
@[expose] def d6SubgroupZ2Vert : Subgroup d6PermGroup :=
  Subgroup.closure {hexReflVertG}

/-- Subgroup $\mathbb{Z}_2(\rho^3) = \langle \rho^3 \rangle \le D_6$. -/
@[expose] def d6SubgroupZ2Rot3 : Subgroup d6PermGroup :=
  Subgroup.closure {hexRotG ^ 3}

/-- Cyclic rotation subgroup $\mathbb{Z}_6 = \langle \rho \rangle \le D_6$. -/
@[expose] def d6SubgroupZ6 : Subgroup d6PermGroup :=
  Subgroup.closure {hexRotG}

/-- Cyclic rotation subgroup $\mathbb{Z}_3 = \langle \rho^2 \rangle \le D_6$. -/
@[expose] def d6SubgroupZ3 : Subgroup d6PermGroup :=
  Subgroup.closure {hexRotG ^ 2}

private def dToBF : DihedralGroup 6 → Bool × Fin 6
  | .r i => (false, ⟨i.val, ZMod.val_lt i⟩)
  | .sr i => (true, ⟨i.val, ZMod.val_lt i⟩)

private def bFMul : Bool × Fin 6 → Bool × Fin 6 → Bool × Fin 6
  | (false, i), (false, j) => (false, i + j)
  | (false, i), (true, j) => (true, j - i)
  | (true, i), (false, j) => (true, i + j)
  | (true, i), (true, j) => (false, j - i)

private def bFInv : Bool × Fin 6 → Bool × Fin 6
  | (false, i) => (false, -i)
  | (true, i) => (true, i)

private lemma dToBF_mul (a b : DihedralGroup 6) : dToBF (a * b) = bFMul (dToBF a) (dToBF b) := by
  rcases a with i | i <;> rcases b with j | j <;> simp only [dToBF, bFMul]
  · change dToBF (.r (i + j)) = (false, ⟨i.val, ZMod.val_lt i⟩ + ⟨j.val, ZMod.val_lt j⟩)
    simp only [dToBF, Prod.mk.injEq, true_and]; ext; simp [ZMod.val_add, Fin.val_add]
  · change dToBF (.sr (j - i)) = (true, ⟨j.val, ZMod.val_lt j⟩ - ⟨i.val, ZMod.val_lt i⟩)
    simp only [dToBF, Prod.mk.injEq, true_and]; fin_cases i <;> fin_cases j <;> rfl
  · change dToBF (.sr (i + j)) = (true, ⟨i.val, ZMod.val_lt i⟩ + ⟨j.val, ZMod.val_lt j⟩)
    simp only [dToBF, Prod.mk.injEq, true_and]; ext; simp [ZMod.val_add, Fin.val_add]
  · change dToBF (.r (j - i)) = (false, ⟨j.val, ZMod.val_lt j⟩ - ⟨i.val, ZMod.val_lt i⟩)
    simp only [dToBF, Prod.mk.injEq, true_and]; fin_cases i <;> fin_cases j <;> rfl

private lemma dToBF_inv (a : DihedralGroup 6) : dToBF a⁻¹ = bFInv (dToBF a) := by
  rcases a with i | i <;> simp only [dToBF, bFInv]
  · change dToBF (.r (-i)) = (false, -⟨i.val, ZMod.val_lt i⟩)
    simp only [dToBF, Prod.mk.injEq, true_and]; fin_cases i <;> rfl
  · rfl

private def subgroupOfBoolPred (p : Bool × Fin 6 → Bool)
    (hp1 : p (false, 0) = true)
    (hpmul : ∀ a b : Bool × Fin 6, p a = true → p b = true → p (bFMul a b) = true)
    (hpinv : ∀ a : Bool × Fin 6, p a = true → p (bFInv a) = true) :
    Subgroup (DihedralGroup 6) where
  carrier := {g | p (dToBF g) = true}
  one_mem' := hp1
  mul_mem' := fun ha hb ↦ by
    change p (dToBF (_ * _)) = true
    rw [dToBF_mul]
    exact hpmul _ _ ha hb
  inv_mem' := fun ha ↦ by
    change p (dToBF _⁻¹) = true
    rw [dToBF_inv]
    exact hpinv _ ha

private def isS13 : Bool × Fin 6 → Bool
  | (_, j) => j == 0 || j == 2 || j == 4

private def isZ2xZ2Edge : Bool × Fin 6 → Bool
  | (false, j) => j == 0 || j == 3
  | (true, j) => j == 5 || j == 2

private def isZ2xZ2Vert : Bool × Fin 6 → Bool
  | (_, j) => j == 0 || j == 3

private def isZ2Edge : Bool × Fin 6 → Bool
  | (false, j) => j == 0
  | (true, j) => j == 5

private def isZ2Vert : Bool × Fin 6 → Bool
  | (_, j) => j == 0

private def isZ2Rot3 : Bool × Fin 6 → Bool
  | (false, j) => j == 0 || j == 3
  | (true, _) => false

private def isZ6 : Bool × Fin 6 → Bool
  | (false, _) => true
  | (true, _) => false

private def isZ3 : Bool × Fin 6 → Bool
  | (false, j) => j == 0 || j == 2 || j == 4
  | (true, _) => false

private def isD6One : Bool × Fin 6 → Bool
  | (false, j) => j == 0
  | (true, _) => false

private lemma dToBF_eq_false_zero_iff (g : DihedralGroup 6) : dToBF g = (false, 0) ↔ g = 1 := by
  rcases g with i | i <;> fin_cases i <;> decide

private lemma dihedral_perm_iff (g : DihedralGroup 6) (γ : d6PermGroup) :
    dihedralSixEquivD6PermGroup g = γ ↔ dihedralSixToPerm g = (γ : Equiv.Perm (Fin 6)) :=
  ⟨congr_arg Subtype.val, fun h ↦ Subtype.ext h⟩

private lemma d6_element_cases (γ : d6PermGroup) :
    ∃ g : DihedralGroup 6, γ = dihedralSixEquivD6PermGroup g :=
  ⟨dihedralSixEquivD6PermGroup.symm γ, (dihedralSixEquivD6PermGroup.apply_symm_apply γ).symm⟩

private lemma zmod6_cases (i : ZMod 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma d6SubgroupS13_iff_bool (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6SubgroupS13 ↔ isS13 (dToBF g) = true := by
  let S : Subgroup (DihedralGroup 6) :=
    subgroupOfBoolPred isS13 (by decide) (by decide) (by decide)
  have hS : S = Subgroup.closure {(.r 1) ^ 2, .sr 0} := by
    refine le_antisymm ?_ ?_
    · rintro (i | i) hi
      · change isS13 (false, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        · exfalso; revert hi; decide
        · exact Subgroup.subset_closure (by simp)
        · exfalso; revert hi; decide
        · rw [show (.r 4 : DihedralGroup 6) = ((.r 1) ^ 2) ^ 2 by decide]
          exact pow_mem (Subgroup.subset_closure (by simp)) 2
        · exfalso; revert hi; decide
      · change isS13 (true, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Subgroup.subset_closure (by simp)
        · exfalso; revert hi; decide
        · rw [show (.sr 2 : DihedralGroup 6) = .sr 0 * (.r 1) ^ 2 by decide]
          exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
        · exfalso; revert hi; decide
        · rw [show (.sr 4 : DihedralGroup 6) = .sr 0 * ((.r 1) ^ 2) ^ 2 by decide]
          exact mul_mem (Subgroup.subset_closure (by simp))
            (pow_mem (Subgroup.subset_closure (by simp)) 2)
        · exfalso; revert hi; decide
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl) <;> exact show isS13 (dToBF _) = true by decide
  have hmap : S.map dihedralSixEquivD6PermGroup.toMonoidHom = d6SubgroupS13 := by
    rw [hS, MonoidHom.map_closure, d6SubgroupS13]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      MulEquiv.toMonoidHom_eq_coe]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl ((map_pow dihedralSixEquivD6PermGroup _ 2).trans
          (congr_arg (· ^ 2) dihedralSixEquivD6PermGroup_r_one))
      · exact Or.inr dihedralSixEquivD6PermGroup_sr_zero
    · rintro (rfl | rfl)
      · exact ⟨(.r 1) ^ 2, Or.inl rfl, (map_pow dihedralSixEquivD6PermGroup _ 2).trans
          (congr_arg (· ^ 2) dihedralSixEquivD6PermGroup_r_one)⟩
      · exact ⟨.sr 0, Or.inr rfl, dihedralSixEquivD6PermGroup_sr_zero⟩
  rw [← hmap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma d6SubgroupZ2xZ2Edge_iff_bool (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ2xZ2Edge ↔ isZ2xZ2Edge (dToBF g) = true := by
  let S : Subgroup (DihedralGroup 6) :=
    subgroupOfBoolPred isZ2xZ2Edge (by decide) (by decide) (by decide)
  have hS : S = Subgroup.closure {(.r 1) ^ 3, .sr 5} := by
    refine le_antisymm ?_ ?_
    · rintro (i | i) hi
      · change isZ2xZ2Edge (false, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact Subgroup.subset_closure (by simp)
        all_goals exfalso; revert hi; decide
      · change isZ2xZ2Edge (true, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · rw [show (.sr 2 : DihedralGroup 6) = (.r 1) ^ 3 * .sr 5 by decide]
          exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl) <;> exact show isZ2xZ2Edge (dToBF _) = true by decide
  have hmap : S.map dihedralSixEquivD6PermGroup.toMonoidHom = d6SubgroupZ2xZ2Edge := by
    rw [hS, MonoidHom.map_closure, d6SubgroupZ2xZ2Edge]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      MulEquiv.toMonoidHom_eq_coe]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl ((map_pow dihedralSixEquivD6PermGroup _ 3).trans
          (congr_arg (· ^ 3) dihedralSixEquivD6PermGroup_r_one))
      · exact Or.inr dihedralSixEquivD6PermGroup_sr_five
    · rintro (rfl | rfl)
      · exact ⟨(.r 1) ^ 3, Or.inl rfl, (map_pow dihedralSixEquivD6PermGroup _ 3).trans
          (congr_arg (· ^ 3) dihedralSixEquivD6PermGroup_r_one)⟩
      · exact ⟨.sr 5, Or.inr rfl, dihedralSixEquivD6PermGroup_sr_five⟩
  rw [← hmap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma d6SubgroupZ2xZ2Vert_iff_bool (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ2xZ2Vert ↔ isZ2xZ2Vert (dToBF g) = true := by
  let S : Subgroup (DihedralGroup 6) :=
    subgroupOfBoolPred isZ2xZ2Vert (by decide) (by decide) (by decide)
  have hS : S = Subgroup.closure {(.r 1) ^ 3, .sr 0} := by
    refine le_antisymm ?_ ?_
    · rintro (i | i) hi
      · change isZ2xZ2Vert (false, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact Subgroup.subset_closure (by simp)
        all_goals exfalso; revert hi; decide
      · change isZ2xZ2Vert (true, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Subgroup.subset_closure (by simp)
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · rw [show (.sr 3 : DihedralGroup 6) = (.r 1) ^ 3 * .sr 0 by decide]
          exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
        all_goals exfalso; revert hi; decide
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl) <;> exact show isZ2xZ2Vert (dToBF _) = true by decide
  have hmap : S.map dihedralSixEquivD6PermGroup.toMonoidHom = d6SubgroupZ2xZ2Vert := by
    rw [hS, MonoidHom.map_closure, d6SubgroupZ2xZ2Vert]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      MulEquiv.toMonoidHom_eq_coe]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl ((map_pow dihedralSixEquivD6PermGroup _ 3).trans
          (congr_arg (· ^ 3) dihedralSixEquivD6PermGroup_r_one))
      · exact Or.inr dihedralSixEquivD6PermGroup_sr_zero
    · rintro (rfl | rfl)
      · exact ⟨(.r 1) ^ 3, Or.inl rfl, (map_pow dihedralSixEquivD6PermGroup _ 3).trans
          (congr_arg (· ^ 3) dihedralSixEquivD6PermGroup_r_one)⟩
      · exact ⟨.sr 0, Or.inr rfl, dihedralSixEquivD6PermGroup_sr_zero⟩
  rw [← hmap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma d6SubgroupZ2Edge_iff_bool (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ2Edge ↔ isZ2Edge (dToBF g) = true := by
  let S : Subgroup (DihedralGroup 6) :=
    subgroupOfBoolPred isZ2Edge (by decide) (by decide) (by decide)
  have hS : S = Subgroup.closure {.sr 5} := by
    refine le_antisymm ?_ ?_
    · rintro (i | i) hi
      · change isZ2Edge (false, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        all_goals exfalso; revert hi; decide
      · change isZ2Edge (true, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact Subgroup.subset_closure rfl
    · rw [Subgroup.closure_le]
      rintro x rfl; exact show isZ2Edge (dToBF _) = true by decide
  have hmap : S.map dihedralSixEquivD6PermGroup.toMonoidHom = d6SubgroupZ2Edge := by
    rw [hS, MonoidHom.map_closure, d6SubgroupZ2Edge]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_singleton_iff, MulEquiv.toMonoidHom_eq_coe]
    constructor
    · rintro ⟨y, rfl, rfl⟩; exact dihedralSixEquivD6PermGroup_sr_five
    · rintro rfl; exact ⟨.sr 5, rfl, dihedralSixEquivD6PermGroup_sr_five⟩
  rw [← hmap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma d6SubgroupZ2Vert_iff_bool (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ2Vert ↔ isZ2Vert (dToBF g) = true := by
  let S : Subgroup (DihedralGroup 6) :=
    subgroupOfBoolPred isZ2Vert (by decide) (by decide) (by decide)
  have hS : S = Subgroup.closure {.sr 0} := by
    refine le_antisymm ?_ ?_
    · rintro (i | i) hi
      · change isZ2Vert (false, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        all_goals exfalso; revert hi; decide
      · change isZ2Vert (true, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Subgroup.subset_closure rfl
        all_goals exfalso; revert hi; decide
    · rw [Subgroup.closure_le]
      rintro x rfl; exact show isZ2Vert (dToBF _) = true by decide
  have hmap : S.map dihedralSixEquivD6PermGroup.toMonoidHom = d6SubgroupZ2Vert := by
    rw [hS, MonoidHom.map_closure, d6SubgroupZ2Vert]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_singleton_iff, MulEquiv.toMonoidHom_eq_coe]
    constructor
    · rintro ⟨y, rfl, rfl⟩; exact dihedralSixEquivD6PermGroup_sr_zero
    · rintro rfl; exact ⟨.sr 0, rfl, dihedralSixEquivD6PermGroup_sr_zero⟩
  rw [← hmap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma d6SubgroupZ2Rot3_iff_bool (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ2Rot3 ↔ isZ2Rot3 (dToBF g) = true := by
  let S : Subgroup (DihedralGroup 6) :=
    subgroupOfBoolPred isZ2Rot3 (by decide) (by decide) (by decide)
  have hS : S = Subgroup.closure {(.r 1) ^ 3} := by
    refine le_antisymm ?_ ?_
    · rintro (i | i) hi
      · change isZ2Rot3 (false, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact Subgroup.subset_closure rfl
        all_goals exfalso; revert hi; decide
      · change isZ2Rot3 (true, ⟨i.val, ZMod.val_lt i⟩) = true at hi; simp [isZ2Rot3] at hi
    · rw [Subgroup.closure_le]
      rintro x rfl; exact show isZ2Rot3 (dToBF _) = true by decide
  have hmap : S.map dihedralSixEquivD6PermGroup.toMonoidHom = d6SubgroupZ2Rot3 := by
    rw [hS, MonoidHom.map_closure, d6SubgroupZ2Rot3]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_singleton_iff, MulEquiv.toMonoidHom_eq_coe]
    constructor
    · rintro ⟨y, rfl, rfl⟩; exact (map_pow dihedralSixEquivD6PermGroup _ 3).trans
        (congr_arg (· ^ 3) dihedralSixEquivD6PermGroup_r_one)
    · rintro rfl; exact ⟨(.r 1) ^ 3, rfl, (map_pow dihedralSixEquivD6PermGroup _ 3).trans
        (congr_arg (· ^ 3) dihedralSixEquivD6PermGroup_r_one)⟩
  rw [← hmap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma d6SubgroupZ6_iff_bool (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ6 ↔ isZ6 (dToBF g) = true := by
  let S : Subgroup (DihedralGroup 6) :=
    subgroupOfBoolPred isZ6 rfl (by decide) (by decide)
  have hS : S = Subgroup.closure {.r 1} := by
    refine le_antisymm ?_ ?_
    · rintro (i | i) hi
      · have hi' : (.r i : DihedralGroup 6) = (.r 1) ^ i.val := by
          rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
        rw [hi']; exact pow_mem (Subgroup.subset_closure rfl) _
      · change isZ6 (true, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        simp [isZ6] at hi
    · rw [Subgroup.closure_le]
      rintro x rfl; rfl
  have hmap : S.map dihedralSixEquivD6PermGroup.toMonoidHom = d6SubgroupZ6 := by
    rw [hS, MonoidHom.map_closure, d6SubgroupZ6]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_singleton_iff, MulEquiv.toMonoidHom_eq_coe]
    constructor
    · rintro ⟨y, rfl, rfl⟩; exact dihedralSixEquivD6PermGroup_r_one
    · rintro rfl; exact ⟨.r 1, rfl, dihedralSixEquivD6PermGroup_r_one⟩
  rw [← hmap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma d6SubgroupZ3_iff_bool (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ3 ↔ isZ3 (dToBF g) = true := by
  let S : Subgroup (DihedralGroup 6) :=
    subgroupOfBoolPred isZ3 (by decide) (by decide) (by decide)
  have hS : S = Subgroup.closure {(.r 1) ^ 2} := by
    refine le_antisymm ?_ ?_
    · rintro (i | i) hi
      · change isZ3 (false, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        · exfalso; revert hi; decide
        · exact Subgroup.subset_closure rfl
        · exfalso; revert hi; decide
        · have h4 : (.r 4 : DihedralGroup 6) = ((.r 1) ^ 2) ^ 2 := by decide
          rw [h4]; exact pow_mem (Subgroup.subset_closure rfl) 2
        · exfalso; revert hi; decide
      · change isZ3 (true, ⟨i.val, ZMod.val_lt i⟩) = true at hi
        simp [isZ3] at hi
    · rw [Subgroup.closure_le]
      rintro x rfl; exact show isZ3 (dToBF _) = true by decide
  have hmap : S.map dihedralSixEquivD6PermGroup.toMonoidHom = d6SubgroupZ3 := by
    rw [hS, MonoidHom.map_closure, d6SubgroupZ3]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_singleton_iff, MulEquiv.toMonoidHom_eq_coe]
    constructor
    · rintro ⟨y, rfl, rfl⟩; exact (map_pow dihedralSixEquivD6PermGroup _ 2).trans
        (congr_arg (· ^ 2) dihedralSixEquivD6PermGroup_r_one)
    · rintro rfl; exact ⟨(.r 1) ^ 2, rfl, (map_pow dihedralSixEquivD6PermGroup _ 2).trans
        (congr_arg (· ^ 2) dihedralSixEquivD6PermGroup_r_one)⟩
  rw [← hmap]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

end SubgroupsTable1

/-! ### Table 1 classification of 6-node ring phase-locked patterns -/

section Table1Patterns

/-- Spatio-temporal symmetry subgroup $H$ for row `row : Fin 14` of Table 1 (`row = 0..13`
corresponds to Table 1 rows `#1..#14`). -/
@[expose] def d6PatternH : Fin 14 → Subgroup d6PermGroup
  | 0 | 1 => ⊤
  | 2 => d6SubgroupS13
  | 3 => d6SubgroupZ2xZ2Edge
  | 4 | 11 => d6SubgroupZ2Edge
  | 5 => d6SubgroupZ2xZ2Vert
  | 6 => d6SubgroupZ2Vert
  | 7 | 9 => d6SubgroupZ6
  | 8 | 12 => d6SubgroupZ2Rot3
  | 10 => d6SubgroupZ3
  | 13 => ⊥

/-- Spatial symmetry subgroup $K$ for row `row : Fin 14` of Table 1 (`row = 0..13`
corresponds to Table 1 rows `#1..#14`). -/
@[expose] def d6PatternK : Fin 14 → Subgroup d6PermGroup
  | 0 => ⊤
  | 1 | 2 => d6SubgroupS13
  | 3 => d6SubgroupZ2xZ2Edge
  | 4 => d6SubgroupZ2Edge
  | 5 | 6 => d6SubgroupZ2Vert
  | 7 | 8 => d6SubgroupZ2Rot3
  | _ => ⊥

theorem d6PatternK_le_d6PatternH (row : Fin 14) : d6PatternK row ≤ d6PatternH row := by
  fin_cases row <;> intro γ hγ
  all_goals try exact hγ
  all_goals try trivial
  · obtain ⟨g, rfl⟩ := d6_element_cases γ
    change dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ2Vert at hγ
    change dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ2xZ2Vert
    rw [d6SubgroupZ2Vert_iff_bool] at hγ; rw [d6SubgroupZ2xZ2Vert_iff_bool]
    revert hγ; cases dToBF g with | mk b j => cases b <;> fin_cases j <;> decide
  · obtain ⟨g, rfl⟩ := d6_element_cases γ
    change dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ2Rot3 at hγ
    change dihedralSixEquivD6PermGroup g ∈ d6SubgroupZ6
    rw [d6SubgroupZ2Rot3_iff_bool] at hγ; rw [d6SubgroupZ6_iff_bool]
    revert hγ; cases dToBF g with | mk b j => cases b <;> fin_cases j <;> decide
  all_goals
    change γ ∈ (⊥ : Subgroup d6PermGroup) at hγ
    rw [Subgroup.mem_bot] at hγ; rw [hγ]; exact one_mem _

/-- Discrete phase codes (in multiples of $2\pi / 96$) realizing Table 1 rows `#1..#14`. -/
def d6PatternCodesFin : Fin 14 → Fin 6 → Fin 96
  | 0 => ![0, 0, 0, 0, 0, 0]
  | 1 => ![0, 48, 0, 48, 0, 48]
  | 2 => ![0, 24, 0, 24, 0, 24]
  | 3 => ![0, 0, 24, 0, 0, 24]
  | 4 => ![0, 0, 12, 48, 48, 12]
  | 5 => ![0, 24, 72, 48, 72, 24]
  | 6 => ![0, 12, 24, 48, 24, 12]
  | 7 => ![0, 32, 64, 0, 32, 64]
  | 8 => ![0, 12, 48, 0, 12, 48]
  | 9 => ![0, 16, 32, 48, 64, 80]
  | 10 => ![0, 24, 32, 56, 64, 88]
  | 11 => ![0, 48, 12, 24, 72, 60]
  | 12 => ![0, 12, 42, 48, 60, 90]
  | 13 => ![0, 3, 9, 21, 39, 63]

/-- Phase offsets $\phi_i \in \mathbb{R}$ (in $[0, 2\pi)$) realizing row `row : Fin 14` of
Table 1 (`row = 0..13` for Table 1 rows `#1..#14`). -/
noncomputable def d6PatternPhases (row : Fin 14) (i : Fin 6) : ℝ :=
  ((d6PatternCodesFin row i).val : ℝ) * (2 * Real.pi / 96)

theorem d6PatternPhases_def (row : Fin 14) (i : Fin 6) :
    d6PatternPhases row i = ((d6PatternCodesFin row i).val : ℝ) * (2 * Real.pi / 96) := by rfl

/-- Explicit $2\pi$-periodic $1:1$ phase-locked trajectory $X_i(t) = \cos(t + \phi_i)$ realizing
row `row : Fin 14` of Table 1. -/
noncomputable def d6PatternWitness (row : Fin 14) (t : ℝ) (i : Fin 6) : ℝ :=
  Real.cos (t + d6PatternPhases row i)

theorem d6PatternWitness_def (row : Fin 14) (t : ℝ) (i : Fin 6) :
    d6PatternWitness row t i = Real.cos (t + d6PatternPhases row i) := by rfl

theorem continuous_d6PatternWitness (row : Fin 14) : Continuous (d6PatternWitness row) := by
  refine continuous_pi fun i ↦ ?_
  exact Real.continuous_cos.comp (continuous_id.add continuous_const)

theorem periodic_d6PatternWitness (row : Fin 14) :
    Function.Periodic (d6PatternWitness row) (2 * Real.pi) := by
  intro t
  ext i
  simp only [d6PatternWitness_def]
  have harg : t + 2 * Real.pi + d6PatternPhases row i =
      (t + d6PatternPhases row i) + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

private lemma cos_add_eq_forall_iff (a b : ℝ) :
    (∀ t : ℝ, Real.cos (t + a) = Real.cos (t + b)) ↔
      ∃ k : ℤ, a - b = (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    have h0 := h (-b)
    have harg : -b + a = a - b := by ring
    rw [neg_add_cancel, Real.cos_zero, harg, Real.cos_eq_one_iff] at h0
    obtain ⟨k, hk⟩ := h0
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩ t
    have ha : t + a = (t + b) + (k : ℝ) * (2 * Real.pi) := by linarith
    rw [ha, Real.cos_add_int_mul_two_pi]

private lemma fin96_eq_iff_exists_int_mul_two_pi (m n : Fin 96) :
    m = n ↔
      ∃ k : ℤ, ((m.val : ℝ) - (n.val : ℝ)) * (2 * Real.pi / 96) = (k : ℝ) * (2 * Real.pi) := by
  constructor
  · rintro rfl
    exact ⟨0, by simp⟩
  · rintro ⟨k, hk⟩
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    have hdiv : ((m.val : ℝ) - (n.val : ℝ)) / 96 = (k : ℝ) := by
      have hk' : (((m.val : ℝ) - (n.val : ℝ)) / 96) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
        linarith
      exact mul_right_cancel₀ hpi hk'
    have hsub : ((m.val : ℤ) - (n.val : ℤ)) = 96 * k := by
      have hreal : (((m.val : ℤ) - (n.val : ℤ) : ℤ) : ℝ) = ((96 * k : ℤ) : ℝ) := by
        push_cast; linarith
      exact Int.cast_injective hreal
    have hk0 : k = 0 := by omega
    subst hk0
    ext; omega

private lemma mem_spatial_d6PatternWitness_iff (row : Fin 14) (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ spatialSymmetrySubgroup (d6PatternWitness row) ↔
      ∀ i : Fin 6, d6PatternCodesFin row ((dihedralSixToPerm g)⁻¹ i) = d6PatternCodesFin row i := by
  rw [mem_spatialSymmetrySubgroup_iff]
  have hcoe : ((dihedralSixEquivD6PermGroup g : d6PermGroup) : Equiv.Perm (Fin 6)) =
      dihedralSixToPerm g := by rfl
  simp only [funext_iff, permAct_apply, hcoe, d6PatternWitness_def, d6PatternPhases_def]
  constructor
  · intro h i
    have hi : ∀ t : ℝ,
        Real.cos (t + ((d6PatternCodesFin row ((dihedralSixToPerm g)⁻¹ i)).val : ℝ) *
          (2 * Real.pi / 96)) =
        Real.cos (t + ((d6PatternCodesFin row i).val : ℝ) * (2 * Real.pi / 96)) :=
      fun t ↦ h t i
    obtain ⟨k, hk⟩ := (cos_add_eq_forall_iff _ _).mp hi
    rw [← sub_mul] at hk
    exact (fin96_eq_iff_exists_int_mul_two_pi _ _).mpr ⟨k, hk⟩
  · intro h t i
    obtain ⟨k, hk⟩ := (fin96_eq_iff_exists_int_mul_two_pi _ _).mp (h i)
    rw [sub_mul] at hk
    exact (cos_add_eq_forall_iff _ _).mpr ⟨k, hk⟩ t

private lemma fin96_sub_eq_sub_iff_exists_int_mul_two_pi (a b c d : Fin 96) :
    a - b = c - d ↔
      ∃ k : ℤ, ((a.val : ℝ) - (b.val : ℝ) - ((c.val : ℝ) - (d.val : ℝ))) * (2 * Real.pi / 96) =
        (k : ℝ) * (2 * Real.pi) := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hmod : a - b = c - d ↔
      (96 : ℤ) ∣ ((a.val : ℤ) + (d.val : ℤ)) - ((b.val : ℤ) + (c.val : ℤ)) := by
    have h1 : ∀ x y : Fin 96, (x - y).val = (x.val + (96 - y.val)) % 96 := fun x y ↦ by
      rw [Fin.sub_def, Nat.add_comm]
    constructor
    · intro h
      have hv := congr_arg Fin.val h
      rw [h1 a b, h1 c d] at hv
      omega
    · rintro ⟨k, hk⟩
      ext
      rw [h1 a b, h1 c d]
      omega
  rw [hmod]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hreal : ((a.val : ℝ) - (b.val : ℝ) - ((c.val : ℝ) - (d.val : ℝ))) = 96 * (k : ℝ) := by
      have hk' : (((a.val : ℤ) + (d.val : ℤ) - ((b.val : ℤ) + (c.val : ℤ)) : ℤ) : ℝ) =
          ((96 * k : ℤ) : ℝ) := congr_arg (Int.cast : ℤ → ℝ) hk
      push_cast at hk'
      linarith
    rw [hreal]; ring
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hdiv : ((a.val : ℝ) - (b.val : ℝ) - ((c.val : ℝ) - (d.val : ℝ))) / 96 = (k : ℝ) := by
      have hk' : (((a.val : ℝ) - (b.val : ℝ) - ((c.val : ℝ) - (d.val : ℝ))) / 96) *
          (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by linarith
      exact mul_right_cancel₀ hpi hk'
    have hreal : ((((a.val : ℤ) + (d.val : ℤ)) - ((b.val : ℤ) + (c.val : ℤ)) : ℤ) : ℝ) =
        ((96 * k : ℤ) : ℝ) := by
      push_cast; linarith
    exact Int.cast_injective hreal

private lemma mem_spatioTemporal_d6PatternWitness_iff (row : Fin 14) (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ spatioTemporalSubgroup (d6PatternWitness row) ↔
      ∀ i : Fin 6,
        d6PatternCodesFin row ((dihedralSixToPerm g)⁻¹ i) - d6PatternCodesFin row i =
          d6PatternCodesFin row ((dihedralSixToPerm g)⁻¹ 0) - d6PatternCodesFin row 0 := by
  rw [mem_spatioTemporalSubgroup_iff]
  have hcoe : ((dihedralSixEquivD6PermGroup g : d6PermGroup) : Equiv.Perm (Fin 6)) =
      dihedralSixToPerm g := by rfl
  constructor
  · rintro ⟨θ, hθ⟩ i
    have hi : ∀ t : ℝ,
        Real.cos (t + (θ + d6PatternPhases row ((dihedralSixToPerm g)⁻¹ i))) =
          Real.cos (t + d6PatternPhases row i) := fun t ↦ by
      have ht := congr_fun (hθ t) i
      rw [permAct_apply, hcoe, d6PatternWitness_def, d6PatternWitness_def] at ht
      simpa only [add_assoc] using ht
    have h0 : ∀ t : ℝ,
        Real.cos (t + (θ + d6PatternPhases row ((dihedralSixToPerm g)⁻¹ 0))) =
          Real.cos (t + d6PatternPhases row 0) := fun t ↦ by
      have ht := congr_fun (hθ t) 0
      rw [permAct_apply, hcoe, d6PatternWitness_def, d6PatternWitness_def] at ht
      simpa only [add_assoc] using ht
    obtain ⟨ki, hki⟩ := (cos_add_eq_forall_iff _ _).mp hi
    obtain ⟨k0, hk0⟩ := (cos_add_eq_forall_iff _ _).mp h0
    rw [d6PatternPhases_def, d6PatternPhases_def] at hki
    rw [d6PatternPhases_def, d6PatternPhases_def] at hk0
    have hdiff :
        (((d6PatternCodesFin row ((dihedralSixToPerm g)⁻¹ i)).val : ℝ) -
          ((d6PatternCodesFin row i).val : ℝ) -
          (((d6PatternCodesFin row ((dihedralSixToPerm g)⁻¹ 0)).val : ℝ) -
            ((d6PatternCodesFin row 0).val : ℝ))) * (2 * Real.pi / 96) =
          ((ki - k0 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    exact (fin96_sub_eq_sub_iff_exists_int_mul_two_pi _ _ _ _).mpr ⟨ki - k0, hdiff⟩
  · intro h
    refine ⟨d6PatternPhases row 0 - d6PatternPhases row ((dihedralSixToPerm g)⁻¹ 0), fun t ↦ ?_⟩
    ext i
    rw [permAct_apply, hcoe, d6PatternWitness_def, d6PatternWitness_def]
    obtain ⟨k, hk⟩ := (fin96_sub_eq_sub_iff_exists_int_mul_two_pi _ _ _ _).mp (h i)
    have harg : t + (d6PatternPhases row 0 - d6PatternPhases row ((dihedralSixToPerm g)⁻¹ 0)) +
          d6PatternPhases row ((dihedralSixToPerm g)⁻¹ i) =
        (t + d6PatternPhases row i) + (k : ℝ) * (2 * Real.pi) := by
      rw [d6PatternPhases_def, d6PatternPhases_def, d6PatternPhases_def, d6PatternPhases_def]
      linarith
    rw [harg, Real.cos_add_int_mul_two_pi]

private def bfInvFin6 : Bool × Fin 6 → Fin 6 → Fin 6
  | (false, j), i => i - j
  | (true, j), i => -(i + j)

private lemma dihedralSixToPerm_inv_eq (g : DihedralGroup 6) (i : Fin 6) :
    (dihedralSixToPerm g)⁻¹ i = bfInvFin6 (dToBF g) i := by
  rcases g with j | j <;> rfl

private def d6PatternKBool : Fin 14 → Bool × Fin 6 → Bool
  | 0 => fun _ ↦ true
  | 1 | 2 => isS13
  | 3 => isZ2xZ2Edge
  | 4 => isZ2Edge
  | 5 | 6 => isZ2Vert
  | 7 | 8 => isZ2Rot3
  | _ => isD6One

private def d6PatternHBool : Fin 14 → Bool × Fin 6 → Bool
  | 0 | 1 => fun _ ↦ true
  | 2 => isS13
  | 3 => isZ2xZ2Edge
  | 4 | 11 => isZ2Edge
  | 5 => isZ2xZ2Vert
  | 6 => isZ2Vert
  | 7 | 9 => isZ6
  | 8 | 12 => isZ2Rot3
  | 10 => isZ3
  | 13 => isD6One

private lemma d6PatternKBool_spec (row : Fin 14) (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6PatternK row ↔ d6PatternKBool row (dToBF g) = true := by
  fin_cases row
  · simp [d6PatternK, d6PatternKBool]
  · exact d6SubgroupS13_iff_bool g
  · exact d6SubgroupS13_iff_bool g
  · exact d6SubgroupZ2xZ2Edge_iff_bool g
  · exact d6SubgroupZ2Edge_iff_bool g
  · exact d6SubgroupZ2Vert_iff_bool g
  · exact d6SubgroupZ2Vert_iff_bool g
  · exact d6SubgroupZ2Rot3_iff_bool g
  · exact d6SubgroupZ2Rot3_iff_bool g
  all_goals simp only [d6PatternK, d6PatternKBool, Subgroup.mem_bot, MulEquiv.map_eq_one_iff,
    ← dToBF_eq_false_zero_iff]; cases dToBF g with | mk b j => cases b <;> fin_cases j <;> decide

private lemma d6PatternHBool_spec (row : Fin 14) (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ d6PatternH row ↔ d6PatternHBool row (dToBF g) = true := by
  fin_cases row
  · simp [d6PatternH, d6PatternHBool]
  · simp [d6PatternH, d6PatternHBool]
  · exact d6SubgroupS13_iff_bool g
  · exact d6SubgroupZ2xZ2Edge_iff_bool g
  · exact d6SubgroupZ2Edge_iff_bool g
  · exact d6SubgroupZ2xZ2Vert_iff_bool g
  · exact d6SubgroupZ2Vert_iff_bool g
  · exact d6SubgroupZ6_iff_bool g
  · exact d6SubgroupZ2Rot3_iff_bool g
  · exact d6SubgroupZ6_iff_bool g
  · exact d6SubgroupZ3_iff_bool g
  · exact d6SubgroupZ2Edge_iff_bool g
  · exact d6SubgroupZ2Rot3_iff_bool g
  · simp only [d6PatternH, d6PatternHBool, Subgroup.mem_bot, MulEquiv.map_eq_one_iff,
      ← dToBF_eq_false_zero_iff]; cases dToBF g with | mk b j => cases b <;> fin_cases j <;> decide

private theorem d6PatternKBool_eq_dec : ∀ (row : Fin 14) (bj : Bool × Fin 6),
    d6PatternKBool row bj =
      decide (∀ i : Fin 6, d6PatternCodesFin row (bfInvFin6 bj i) = d6PatternCodesFin row i) := by
  decide

private theorem d6PatternHBool_eq_dec : ∀ (row : Fin 14) (bj : Bool × Fin 6),
    d6PatternHBool row bj =
      decide (∀ i : Fin 6,
        d6PatternCodesFin row (bfInvFin6 bj i) - d6PatternCodesFin row i =
          d6PatternCodesFin row (bfInvFin6 bj 0) - d6PatternCodesFin row 0) := by
  decide

/-- Every row `row : Fin 14` of Table 1 has a $2\pi$-periodic witness
`Papers.arxiv_2609_08619.d6PatternWitness row` whose spatial symmetry subgroup equals
`Papers.arxiv_2609_08619.d6PatternK row`. -/
theorem spatialSymmetrySubgroup_d6PatternWitness (row : Fin 14) :
    spatialSymmetrySubgroup (d6PatternWitness row) = d6PatternK row := by
  ext γ
  obtain ⟨g, rfl⟩ := d6_element_cases γ
  rw [mem_spatial_d6PatternWitness_iff, d6PatternKBool_spec]
  simp only [dihedralSixToPerm_inv_eq]
  rw [d6PatternKBool_eq_dec row (dToBF g), decide_eq_true_iff]

/-- Every row `row : Fin 14` of Table 1 has a $2\pi$-periodic witness
`Papers.arxiv_2609_08619.d6PatternWitness row` whose spatio-temporal symmetry subgroup equals
`Papers.arxiv_2609_08619.d6PatternH row`. -/
theorem spatioTemporalSubgroup_d6PatternWitness (row : Fin 14) :
    spatioTemporalSubgroup (d6PatternWitness row) = d6PatternH row := by
  ext γ
  obtain ⟨g, rfl⟩ := d6_element_cases γ
  rw [mem_spatioTemporal_d6PatternWitness_iff, d6PatternHBool_spec]
  simp only [dihedralSixToPerm_inv_eq]
  rw [d6PatternHBool_eq_dec row (dToBF g), decide_eq_true_iff]

/-- All 14 phase-offset vectors `Papers.arxiv_2609_08619.d6PatternPhases row` satisfy the Table
1
coordinate templates (for example, Pattern 1 synchrony, Pattern 2 anti-phase, Pattern 6
$\pi$-alternating reflection pair, Pattern 8 $2$-twisted, Pattern 10 splay, Pattern 11
$2\pi/3$-shifted pair, Pattern 12 $\pi$-shifted edge reflection, and Pattern 13
$\pi$-shifted $\rho^3$). -/
theorem d6PatternPhases_templates :
    (∀ i : Fin 6, d6PatternPhases 0 i = 0) ∧
    (∀ i : Fin 6, d6PatternPhases 1 i = if i.val % 2 = 0 then 0 else Real.pi) ∧
    (d6PatternPhases 2 0 = d6PatternPhases 2 2 ∧
      d6PatternPhases 2 2 = d6PatternPhases 2 4 ∧
      d6PatternPhases 2 1 = d6PatternPhases 2 3 ∧
      d6PatternPhases 2 3 = d6PatternPhases 2 5) ∧
    (d6PatternPhases 3 0 = d6PatternPhases 3 1 ∧
      d6PatternPhases 3 1 = d6PatternPhases 3 3 ∧
      d6PatternPhases 3 3 = d6PatternPhases 3 4 ∧
      d6PatternPhases 3 2 = d6PatternPhases 3 5) ∧
    (d6PatternPhases 4 0 = d6PatternPhases 4 1 ∧
      d6PatternPhases 4 2 = d6PatternPhases 4 5 ∧
      d6PatternPhases 4 3 = d6PatternPhases 4 4) ∧
    (d6PatternPhases 5 1 = d6PatternPhases 5 5 ∧
      d6PatternPhases 5 2 = d6PatternPhases 5 4 ∧
      d6PatternPhases 5 3 = d6PatternPhases 5 0 + Real.pi ∧
      d6PatternPhases 5 2 = d6PatternPhases 5 1 + Real.pi) ∧
    (d6PatternPhases 6 1 = d6PatternPhases 6 5 ∧
      d6PatternPhases 6 2 = d6PatternPhases 6 4) ∧
    (∀ i : Fin 6, d6PatternPhases 7 i = ((2 * i.val % 6 : ℕ) : ℝ) * (2 * Real.pi / 6)) ∧
    (d6PatternPhases 8 0 = d6PatternPhases 8 3 ∧
      d6PatternPhases 8 1 = d6PatternPhases 8 4 ∧
      d6PatternPhases 8 2 = d6PatternPhases 8 5) ∧
    (∀ i : Fin 6, d6PatternPhases 9 i = (i.val : ℝ) * (2 * Real.pi / 6)) ∧
    (d6PatternPhases 10 2 = d6PatternPhases 10 0 + 2 * Real.pi / 3 ∧
      d6PatternPhases 10 3 = d6PatternPhases 10 1 + 2 * Real.pi / 3 ∧
      d6PatternPhases 10 4 = d6PatternPhases 10 0 + 4 * Real.pi / 3 ∧
      d6PatternPhases 10 5 = d6PatternPhases 10 1 + 4 * Real.pi / 3) ∧
    (d6PatternPhases 11 1 = d6PatternPhases 11 0 + Real.pi ∧
      d6PatternPhases 11 4 = d6PatternPhases 11 3 + Real.pi ∧
      d6PatternPhases 11 5 = d6PatternPhases 11 2 + Real.pi) ∧
    (d6PatternPhases 12 3 = d6PatternPhases 12 0 + Real.pi ∧
      d6PatternPhases 12 4 = d6PatternPhases 12 1 + Real.pi ∧
      d6PatternPhases 12 5 = d6PatternPhases 12 2 + Real.pi) := by
  simp only [d6PatternPhases_def]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [d6PatternCodesFin],
    fun i ↦ by fin_cases i <;> simp [d6PatternCodesFin] <;> ring,
    ⟨by norm_num [d6PatternCodesFin], by norm_num [d6PatternCodesFin],
     by norm_num [d6PatternCodesFin], by norm_num [d6PatternCodesFin]⟩,
    ⟨by norm_num [d6PatternCodesFin], by norm_num [d6PatternCodesFin],
     by norm_num [d6PatternCodesFin], by norm_num [d6PatternCodesFin]⟩,
    ⟨by norm_num [d6PatternCodesFin], by norm_num [d6PatternCodesFin],
     by norm_num [d6PatternCodesFin]⟩,
    ⟨by norm_num [d6PatternCodesFin], by norm_num [d6PatternCodesFin],
     by simp [d6PatternCodesFin]; ring, by simp [d6PatternCodesFin]; ring⟩,
    ⟨by norm_num [d6PatternCodesFin], by norm_num [d6PatternCodesFin]⟩,
    fun i ↦ by fin_cases i <;> simp [d6PatternCodesFin] <;> ring,
    ⟨by norm_num [d6PatternCodesFin], by norm_num [d6PatternCodesFin],
     by norm_num [d6PatternCodesFin]⟩,
    fun i ↦ by fin_cases i <;> simp [d6PatternCodesFin] <;> ring,
    ⟨by simp [d6PatternCodesFin]; ring, by simp [d6PatternCodesFin]; ring,
     by simp [d6PatternCodesFin]; ring, by simp [d6PatternCodesFin]; ring⟩,
    ⟨by simp [d6PatternCodesFin]; ring, by simp [d6PatternCodesFin]; ring,
     by simp [d6PatternCodesFin]; ring⟩,
    ⟨by simp [d6PatternCodesFin]; ring, by simp [d6PatternCodesFin]; ring,
     by simp [d6PatternCodesFin]; ring⟩⟩

/-- For any row `row : Fin 14` of Table 1, the phase vector
`Papers.arxiv_2609_08619.d6PatternPhases row`
is a $1:1$ phase-locked state of the uncoupled ($\sigma = 0$, $\omega = 1$) Kuramoto ring network,
and the planar trajectory $t \mapsto (\cos(t + \phi_i), \sin(t + \phi_i))$ solves the full
planar oscillator network ODE `Papers.arxiv_2609_08619.IsFullNetworkDDESolution` with matching
$(H, K)$.
-/
theorem d6PatternPhases_isPhaseLockedState_kuramoto (row : Fin 14) (W τ : Fin 6 → Fin 6 → ℝ) :
    IsPhaseLockedState 1 0 W τ (biharmonic Real.pi 0) 1 (d6PatternPhases row) := by
  intro i
  simp

/-- Planar limit-cycle witness $X^{\mathbb{R}^2}_i(t) = (\cos(t + \phi_i), \sin(t + \phi_i))$ for
row `row : Fin 14` of Table 1, realizing a full network solution of the planar oscillator model
from `Papers.arxiv_2609_08619.isPeriodicOrbit_unitCircle`. -/
noncomputable def d6PatternPlanarWitness (row : Fin 14) (t : ℝ) (i : Fin 6) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.cos (t + d6PatternPhases row i), Real.sin (t + d6PatternPhases row i)]

theorem d6PatternPlanarWitness_isFullNetworkDDESolution
    (row : Fin 14) (W τ : Fin 6 → Fin 6 → ℝ)
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsFullNetworkDDESolution
      (fun p ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(p 1), p 0])
      0 W τ G (d6PatternPlanarWitness row) := by
  have horb := isPeriodicOrbit_unitCircle (ω := 1) one_pos
  have hsol := horb.isFullNetworkDDESolution_zero_coupling W τ G (d6PatternPhases row)
  have hf : (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[-1 * x 1, 1 * x 0]) =
      fun p : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(p 1), p 0] := by
    ext x j; fin_cases j <;> simp [one_mul]
  have hx : (fun t (i : Fin 6) ↦
      !₂[Real.cos (1 * (t + d6PatternPhases row i)),
        Real.sin (1 * (t + d6PatternPhases row i))]) = d6PatternPlanarWitness row := by
    ext t i j; fin_cases j <;> simp [d6PatternPlanarWitness, one_mul]
  rwa [hf, hx] at hsol

/-- The planar limit-cycle witness `Papers.arxiv_2609_08619.d6PatternPlanarWitness row` has the
exact
spatial symmetry subgroup `Papers.arxiv_2609_08619.d6PatternK row` and spatio-temporal symmetry
subgroup
`Papers.arxiv_2609_08619.d6PatternH row`. -/
theorem symm_d6PatternPlanarWitness (row : Fin 14) :
    spatialSymmetrySubgroup (d6PatternPlanarWitness row) = d6PatternK row ∧
      spatioTemporalSubgroup (d6PatternPlanarWitness row) = d6PatternH row := by
  have hfst : ∀ t i, (d6PatternPlanarWitness row t i) 0 = d6PatternWitness row t i := fun _ _ ↦ rfl
  have hsnd : ∀ t i, (d6PatternPlanarWitness row t i) 1 =
      Real.sin (t + d6PatternPhases row i) := fun _ _ ↦ rfl
  constructor
  · ext γ
    constructor
    · intro hK
      rw [← spatialSymmetrySubgroup_d6PatternWitness row, mem_spatialSymmetrySubgroup_iff]
      intro t
      ext i
      have h0 := congr_arg (fun v : Fin 6 → EuclideanSpace ℝ (Fin 2) ↦ (v i) 0) (hK t)
      simpa only [permAct_apply, hfst] using h0
    · intro hK t
      rw [← spatialSymmetrySubgroup_d6PatternWitness row, mem_spatialSymmetrySubgroup_iff] at hK
      ext i j
      rw [permAct_apply]
      fin_cases j
      · have hi := congr_fun (hK t) i
        rw [permAct_apply] at hi
        change (d6PatternPlanarWitness row t ((γ : Equiv.Perm (Fin 6))⁻¹ i)) 0 =
          (d6PatternPlanarWitness row t i) 0
        rw [hfst, hfst]
        exact hi
      · have hpi := congr_fun (hK (t - Real.pi / 2)) i
        simp only [permAct_apply, d6PatternWitness_def] at hpi
        have harg : ∀ ϕ : ℝ, t - Real.pi / 2 + ϕ = (t + ϕ) - Real.pi / 2 := fun ϕ ↦ by ring
        rw [harg, harg, Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two] at hpi
        change (d6PatternPlanarWitness row t ((γ : Equiv.Perm (Fin 6))⁻¹ i)) 1 =
          (d6PatternPlanarWitness row t i) 1
        rw [hsnd, hsnd]
        exact hpi
  · ext γ
    constructor
    · intro hH
      rw [← spatioTemporalSubgroup_d6PatternWitness row, mem_spatioTemporalSubgroup_iff]
      obtain ⟨θ, hθ⟩ := hH
      refine ⟨θ, fun t ↦ ?_⟩
      ext i
      have h0 := congr_arg (fun v : Fin 6 → EuclideanSpace ℝ (Fin 2) ↦ (v i) 0) (hθ t)
      simpa only [permAct_apply, hfst] using h0
    · intro hH
      rw [← spatioTemporalSubgroup_d6PatternWitness row, mem_spatioTemporalSubgroup_iff] at hH
      obtain ⟨θ, hθ⟩ := hH
      refine ⟨θ, fun t ↦ ?_⟩
      ext i j
      rw [permAct_apply]
      fin_cases j
      · have hi := congr_fun (hθ t) i
        rw [permAct_apply] at hi
        change (d6PatternPlanarWitness row (t + θ) ((γ : Equiv.Perm (Fin 6))⁻¹ i)) 0 =
          (d6PatternPlanarWitness row t i) 0
        rw [hfst, hfst]
        exact hi
      · have hpi := congr_fun (hθ (t - Real.pi / 2)) i
        simp only [permAct_apply, d6PatternWitness_def] at hpi
        have harg₁ : t - Real.pi / 2 + θ + d6PatternPhases row ((γ : Equiv.Perm (Fin 6))⁻¹ i) =
            (t + θ + d6PatternPhases row ((γ : Equiv.Perm (Fin 6))⁻¹ i)) - Real.pi / 2 := by ring
        have harg₂ : t - Real.pi / 2 + d6PatternPhases row i =
            (t + d6PatternPhases row i) - Real.pi / 2 := by ring
        rw [harg₁, harg₂, Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two] at hpi
        change (d6PatternPlanarWitness row (t + θ) ((γ : Equiv.Perm (Fin 6))⁻¹ i)) 1 =
          (d6PatternPlanarWitness row t i) 1
        rw [hsnd, hsnd]
        exact hpi

end Table1Patterns

/-! ### Alternating-lag Pattern 3 and general circulant $q$-twisted states -/

section AlternatingLagAndTwisted

/-- For a general circulant $N$-node network ($W_{ij} = w((j - i) \bmod N)$,
$\tau_{ij} = \tau_0((j - i) \bmod N)$) and any $2\pi$-periodic interaction function $H$, a
$q$-twisted state `Papers.arxiv_2609_08619.twistedPhase N q` satisfies
`Papers.arxiv_2609_08619.IsPhaseLockedState` if and only if the single scalar emergent-frequency
equation $\Omega = \omega + \sigma \sum_{k=0}^{N-1} w(k) H(2\pi q k / N - \Omega \tau_0(k))$
holds. -/
theorem isPhaseLockedState_circulant_twistedPhase_iff
    {N : ℕ} [NeZero N] (ω σ Ω : ℝ) (w τ₀ : Fin N → ℝ)
    {H : ℝ → ℝ} (hH : Function.Periodic H (2 * Real.pi)) (q : ℤ) :
    IsPhaseLockedState ω σ (fun i j ↦ w (j - i)) (fun i j ↦ τ₀ (j - i)) H Ω
        (twistedPhase N q) ↔
      Ω = ω + σ * ∑ k : Fin N, w k * H (twistedPhase N q k - Ω * τ₀ k) := by
  rw [isPhaseLockedState_iff]
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, w (j - i) * H (twistedPhase N q j - twistedPhase N q i - Ω * τ₀ (j - i))) =
        ∑ k : Fin N, w k * H (twistedPhase N q k - Ω * τ₀ k) := by
    intro i
    have hequiv : (∑ j : Fin N, w (j - i) *
        H (twistedPhase N q j - twistedPhase N q i - Ω * τ₀ (j - i))) =
        ∑ k : Fin N, w k *
          H (twistedPhase N q (k + i) - twistedPhase N q i - Ω * τ₀ k) := by
      refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
      simp [Equiv.subRight_apply]
    rw [hequiv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hmod : ((k + i : Fin N).val : ℝ) = (k.val : ℝ) + (i.val : ℝ) -
        if k.val + i.val < N then 0 else (N : ℝ) := by
      rw [Fin.val_add]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]
        push_cast; ring
      · have hlt2 : k.val + i.val - N < N := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2, Nat.cast_sub (by omega)]
        push_cast; ring
    split_ifs at hmod with hlt
    · have harg : twistedPhase N q (k + i) - twistedPhase N q i - Ω * τ₀ k =
          twistedPhase N q k - Ω * τ₀ k := by
        simp only [twistedPhase_def, hmod]
        field_simp [hN]
        ring
      rw [harg]
    · have harg : twistedPhase N q (k + i) - twistedPhase N q i - Ω * τ₀ k =
          (twistedPhase N q k - Ω * τ₀ k) + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [twistedPhase_def, hmod]
        push_cast
        field_simp [hN]
        ring
      rw [harg]
      exact hH.int_mul (-q) (twistedPhase N q k - Ω * τ₀ k)
  constructor
  · intro h
    have h0 := h 0
    rwa [hrow 0] at h0
  · intro h i
    rwa [hrow i]

/-- Alternating-lag phase configuration $\phi = (0, \psi, 0, \psi, 0, \psi)$ on the $6$-node
ring (Pattern 3 of Table 1 and Figure 4(c), reducing to Pattern 1 at $\psi = 0$ and Pattern 2
at $\psi = \pi$). -/
def alternatingLagPhases (ψ : ℝ) (i : Fin 6) : ℝ :=
  if i.val % 2 = 0 then 0 else ψ

theorem alternatingLagPhases_def (ψ : ℝ) (i : Fin 6) :
    alternatingLagPhases ψ i = if i.val % 2 = 0 then 0 else ψ := by rfl

@[simp]
theorem alternatingLagPhases_zero : alternatingLagPhases 0 = fun _ ↦ 0 := by
  ext i; simp [alternatingLagPhases]

/-- At $\psi = \pi$, `Papers.arxiv_2609_08619.alternatingLagPhases` equals `d6PatternPhases 1`
(Table 1 Pattern 2 / $3$-twisted state). -/
theorem alternatingLagPhases_pi_eq_pattern2 :
    alternatingLagPhases Real.pi = d6PatternPhases 1 := by
  ext i
  fin_cases i <;> simp [alternatingLagPhases_def, d6PatternPhases_def, d6PatternCodesFin] <;> ring

/-- On any $D_6$-symmetric circulant $6$-node ring ($W_{ij} = w_0(j - i)$,
$\tau_{ij} = \tau_0(j - i)$ with $w_0(-k) = w_0(k)$, $\tau_0(-k) = \tau_0(k)$), the
alternating-lag state $\phi = (0, \psi, 0, \psi, 0, \psi)$ is phase-locked with emergent
frequency $\Omega$ if and only if the even-node emergent-frequency equation and the odd-sum
phase-lag balance condition hold simultaneously. -/
theorem isPhaseLockedState_alternatingLag_iff
    (ω σ Ω ψ : ℝ) {w₀ τ₀ : Fin 6 → ℝ}
    (hw₀ : ∀ k : Fin 6, w₀ (-k) = w₀ k) (hτ₀ : ∀ k : Fin 6, τ₀ (-k) = τ₀ k)
    (H : ℝ → ℝ) :
    IsPhaseLockedState ω σ (fun i j ↦ w₀ (j - i)) (fun i j ↦ τ₀ (j - i)) H Ω
        (alternatingLagPhases ψ) ↔
      (Ω = ω + σ * (w₀ 0 * H (-Ω * τ₀ 0) + 2 * (w₀ 2 * H (-Ω * τ₀ 2)) +
          2 * (w₀ 1 * H (ψ - Ω * τ₀ 1)) + w₀ 3 * H (ψ - Ω * τ₀ 3))) ∧
        (σ * (2 * (w₀ 1 * H (ψ - Ω * τ₀ 1)) + w₀ 3 * H (ψ - Ω * τ₀ 3)) =
          σ * (2 * (w₀ 1 * H (-ψ - Ω * τ₀ 1)) + w₀ 3 * H (-ψ - Ω * τ₀ 3))) := by
  have hw5 : w₀ 5 = w₀ 1 := hw₀ 1
  have hw4 : w₀ 4 = w₀ 2 := hw₀ 2
  have hτ5 : τ₀ 5 = τ₀ 1 := hτ₀ 1
  have hτ4 : τ₀ 4 = τ₀ 2 := hτ₀ 2
  have heven_sum : ∀ i : Fin 6, i.val % 2 = 0 →
      (∑ j : Fin 6, w₀ (j - i) *
          H (alternatingLagPhases ψ j - alternatingLagPhases ψ i - Ω * τ₀ (j - i))) =
        w₀ 0 * H (-Ω * τ₀ 0) + 2 * (w₀ 2 * H (-Ω * τ₀ 2)) +
          2 * (w₀ 1 * H (ψ - Ω * τ₀ 1)) + w₀ 3 * H (ψ - Ω * τ₀ 3) := by
    intro i hi
    fin_cases i
    · rw [Fin.sum_univ_six]; dsimp [alternatingLagPhases]
      rw [hw4, hw5, hτ4, hτ5]; simp only [sub_zero, zero_sub, neg_mul]; ring
    · exact absurd hi (by decide)
    · rw [Fin.sum_univ_six]; dsimp [alternatingLagPhases]
      rw [hw4, hw5, hτ4, hτ5]; simp only [sub_zero, zero_sub, neg_mul]; ring
    · exact absurd hi (by decide)
    · rw [Fin.sum_univ_six]; dsimp [alternatingLagPhases]
      rw [hw4, hw5, hτ4, hτ5]; simp only [sub_zero, zero_sub, neg_mul]; ring
    · exact absurd hi (by decide)
  have hodd_sum : ∀ i : Fin 6, i.val % 2 ≠ 0 →
      (∑ j : Fin 6, w₀ (j - i) *
          H (alternatingLagPhases ψ j - alternatingLagPhases ψ i - Ω * τ₀ (j - i))) =
        w₀ 0 * H (-Ω * τ₀ 0) + 2 * (w₀ 2 * H (-Ω * τ₀ 2)) +
          2 * (w₀ 1 * H (-ψ - Ω * τ₀ 1)) + w₀ 3 * H (-ψ - Ω * τ₀ 3) := by
    intro i hi
    fin_cases i
    · exact absurd hi (by decide)
    · rw [Fin.sum_univ_six]; dsimp [alternatingLagPhases]
      rw [hw4, hw5, hτ4, hτ5]; simp only [sub_self, zero_sub, neg_mul]; ring
    · exact absurd hi (by decide)
    · rw [Fin.sum_univ_six]; dsimp [alternatingLagPhases]
      rw [hw4, hw5, hτ4, hτ5]; simp only [sub_self, zero_sub, neg_mul]; ring
    · exact absurd hi (by decide)
    · rw [Fin.sum_univ_six]; dsimp [alternatingLagPhases]
      rw [hw4, hw5, hτ4, hτ5]; simp only [sub_self, zero_sub, neg_mul]; ring
  have heven : ∀ i : Fin 6, i.val % 2 = 0 →
      (ω + σ * ∑ j : Fin 6, w₀ (j - i) *
          H (alternatingLagPhases ψ j - alternatingLagPhases ψ i - Ω * τ₀ (j - i))) =
        ω + σ * (w₀ 0 * H (-Ω * τ₀ 0) + 2 * (w₀ 2 * H (-Ω * τ₀ 2)) +
          2 * (w₀ 1 * H (ψ - Ω * τ₀ 1)) + w₀ 3 * H (ψ - Ω * τ₀ 3)) :=
    fun i hi ↦ by rw [heven_sum i hi]
  have hodd : ∀ i : Fin 6, i.val % 2 ≠ 0 →
      (ω + σ * ∑ j : Fin 6, w₀ (j - i) *
          H (alternatingLagPhases ψ j - alternatingLagPhases ψ i - Ω * τ₀ (j - i))) =
        ω + σ * (w₀ 0 * H (-Ω * τ₀ 0) + 2 * (w₀ 2 * H (-Ω * τ₀ 2)) +
          2 * (w₀ 1 * H (-ψ - Ω * τ₀ 1)) + w₀ 3 * H (-ψ - Ω * τ₀ 3)) :=
    fun i hi ↦ by rw [hodd_sum i hi]
  rw [isPhaseLockedState_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [heven 0 (by decide)] at h0
    rw [hodd 1 (by decide)] at h1
    refine ⟨h0, ?_⟩
    have heq : σ * (w₀ 0 * H (-Ω * τ₀ 0) + 2 * (w₀ 2 * H (-Ω * τ₀ 2)) +
        2 * (w₀ 1 * H (ψ - Ω * τ₀ 1)) + w₀ 3 * H (ψ - Ω * τ₀ 3)) =
        σ * (w₀ 0 * H (-Ω * τ₀ 0) + 2 * (w₀ 2 * H (-Ω * τ₀ 2)) +
        2 * (w₀ 1 * H (-ψ - Ω * τ₀ 1)) + w₀ 3 * H (-ψ - Ω * τ₀ 3)) := by
      linarith
    linarith
  · rintro ⟨hΩ, hbal⟩ i
    by_cases hi : i.val % 2 = 0
    · rw [heven i hi]; exact hΩ
    · rw [hodd i hi]; linarith

end AlternatingLagAndTwisted

/-! ### Exclusion of $1:2$ phase-locked states and Appendix C reflection erratum -/

section ExclusionsAndErratum

/-- Key obstruction separating $1:1$ phase-locked states from $1:2$ frequency-doubled states:
for any $1:1$ phase-locked trajectory $X_i(t) = s(t + \phi_i)$ whose waveform $s$ has minimal
period $2\pi$ (no nontrivial period in $(0, 2\pi)$), if $\gamma \in H(X)$ fixes some node
$i_0 \in \mathrm{Fin}\;6$, then $\gamma$ must lie in $K(X)$. Thus any pair $(H, K)$ from
Lemma 1 where some $\gamma \in H \setminus K$ has a fixed vertex cannot occur as a $1:1$
phase-locked state. -/
theorem mem_spatialSymmetrySubgroup_of_fixed_of_oneToOne
    {E : Type*} {s : ℝ → E} (hmin : ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ¬ Function.Periodic s θ)
    (hper : Function.Periodic s (2 * Real.pi)) (ϕ : Fin 6 → ℝ)
    {γ : d6PermGroup} (hγH : γ ∈ spatioTemporalSubgroup (fun t i ↦ s (t + ϕ i)))
    {i₀ : Fin 6} (hfix : (γ : Equiv.Perm (Fin 6)) i₀ = i₀) :
    γ ∈ spatialSymmetrySubgroup (fun t i ↦ s (t + ϕ i)) := by
  obtain ⟨θ, hθ⟩ := hγH
  have hinv_fix : (γ : Equiv.Perm (Fin 6))⁻¹ i₀ = i₀ :=
    ((γ : Equiv.Perm (Fin 6)).symm_apply_eq).mpr hfix.symm
  have hsθ : Function.Periodic s θ := fun u ↦ by
    have ht := congr_fun (hθ (u - ϕ i₀)) i₀
    dsimp only at ht; rw [permAct_apply, hinv_fix] at ht
    rwa [show u - ϕ i₀ + θ + ϕ i₀ = u + θ by ring, show u - ϕ i₀ + ϕ i₀ = u by ring] at ht
  have hs_k : ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi) := by
    let q : ℤ := ⌊θ / (2 * Real.pi)⌋
    let r : ℝ := θ - (q : ℝ) * (2 * Real.pi)
    have hr0 : 0 ≤ r := by
      dsimp only [r, q]
      linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))]
    have hrlt : r < 2 * Real.pi := by
      dsimp only [r, q]
      linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
    have hr_per : Function.Periodic s r := fun u ↦ by
      rw [show u + r = (u + θ) + ((-q : ℤ) : ℝ) * (2 * Real.pi) by dsimp only [r]; push_cast; ring,
        hper.int_mul (-q) (u + θ), hsθ u]
    have hr_eq : r = 0 := by
      by_contra hr_ne; exact hmin r (lt_of_le_of_ne hr0 (Ne.symm hr_ne)) hrlt hr_per
    exact ⟨q, by dsimp only [r] at hr_eq; linarith⟩
  obtain ⟨k, rfl⟩ := hs_k
  intro t; ext i
  have ht := congr_fun (hθ t) i
  dsimp only at ht; rw [permAct_apply] at ht ⊢
  rw [show t + (k : ℝ) * (2 * Real.pi) + ϕ ((γ : Equiv.Perm (Fin 6))⁻¹ i) =
      (t + ϕ ((γ : Equiv.Perm (Fin 6))⁻¹ i)) + (k : ℝ) * (2 * Real.pi) by ring,
    hper.int_mul] at ht
  exact ht

private lemma hexRotG_pow_three_inv_apply (i : Fin 6) :
    ((hexRotG ^ 3 : d6PermGroup) : Equiv.Perm (Fin 6))⁻¹ i = i + 3 := by
  rw [Subgroup.coe_pow, coe_hexRotG, ← inv_pow, pow_three,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hexRot_symm_apply, hexRot_symm_apply,
    hexRot_symm_apply]
  fin_cases i <;> decide

/-- Explicit $1:2$ frequency-doubled witness for the excluded pair
$(H, K) = (\mathbb{Z}_2(\kappa), \mathbf{1})$: nodes `0` and `3` oscillate at frequency $2\omega$
while remaining nodes break spatial reflection symmetry. -/
noncomputable def oneToTwoVertWitness (t : ℝ) (i : Fin 6) : ℝ :=
  match i with
  | 0 => Real.cos (2 * t)
  | 1 => Real.cos t
  | 2 => Real.cos t + Real.sin t
  | 3 => 2 * Real.cos (2 * t)
  | 4 => -(Real.cos t + Real.sin t)
  | 5 => -Real.cos t

theorem oneToTwoVertWitness_symm :
    hexReflVertG ∈ spatioTemporalSubgroup oneToTwoVertWitness ∧
      hexReflVertG ∉ spatialSymmetrySubgroup oneToTwoVertWitness := by
  have hneg : ∀ k : Fin 6, -k = ![0, 5, 4, 3, 2, 1] k := fun k ↦ by fin_cases k <;> decide
  refine ⟨⟨Real.pi, fun t ↦ ?_⟩, fun hK ↦ ?_⟩
  · ext i
    rw [permAct_apply, coe_hexReflVertG, hexReflVert_inv, hexReflVert_apply, hneg i]
    fin_cases i <;>
      simp [oneToTwoVertWitness, Real.cos_add_pi, Real.sin_add_pi,
        show (2 : ℝ) * (t + Real.pi) = 2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
    all_goals ring
  · have h1 := congr_fun (hK 0) 1
    rw [permAct_apply, coe_hexReflVertG, hexReflVert_inv, hexReflVert_apply, hneg 1] at h1
    norm_num [oneToTwoVertWitness] at h1

/-- Explicit $1:2$ frequency-doubled witness for the excluded pair
$(H, K) = (\mathbb{Z}_2(\rho^3) \times \mathbb{Z}_2(\kappa), \mathbb{Z}_2(\rho^3))$
(conjugate to $(\mathbb{Z}_2(\rho^3) \times \mathbb{Z}_2(\kappa\rho), \mathbb{Z}_2(\rho^3))$
via $\rho$): nodes `0` and `3` oscillate at frequency $2\omega$. -/
noncomputable def oneToTwoRot3Witness (t : ℝ) (i : Fin 6) : ℝ :=
  match i with
  | 0 => Real.cos (2 * t)
  | 1 => Real.cos t
  | 2 => -Real.cos t
  | 3 => Real.cos (2 * t)
  | 4 => Real.cos t
  | 5 => -Real.cos t

theorem oneToTwoRot3Witness_symm :
    hexRotG ^ 3 ∈ spatialSymmetrySubgroup oneToTwoRot3Witness ∧
      hexReflVertG ∈ spatioTemporalSubgroup oneToTwoRot3Witness ∧
      hexReflVertG ∉ spatialSymmetrySubgroup oneToTwoRot3Witness := by
  have hneg : ∀ k : Fin 6, -k = ![0, 5, 4, 3, 2, 1] k := fun k ↦ by fin_cases k <;> decide
  refine ⟨fun t ↦ ?_, ⟨Real.pi, fun t ↦ ?_⟩, fun hK ↦ ?_⟩
  · ext i; rw [permAct_apply, hexRotG_pow_three_inv_apply]; fin_cases i <;> rfl
  · ext i
    rw [permAct_apply, coe_hexReflVertG, hexReflVert_inv, hexReflVert_apply, hneg i]
    fin_cases i <;>
      simp [oneToTwoRot3Witness, Real.cos_add_pi,
        show (2 : ℝ) * (t + Real.pi) = 2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · have h1 := congr_fun (hK 0) 1
    rw [permAct_apply, coe_hexReflVertG, hexReflVert_inv, hexReflVert_apply, hneg 1] at h1
    norm_num [oneToTwoRot3Witness] at h1

/-- Explicit $1:2$ frequency-doubled witness for the three excluded $(H, K)$ conjugacy classes
from Lemma 1 omitted from Table 1:
1. $(\mathbb{Z}_2(\kappa), \mathbf{1})$ (`oneToTwoVertWitness`);
2. $(\mathbb{Z}_2(\rho^3) \times \mathbb{Z}_2(\kappa), \mathbb{Z}_2(\rho^3))$
   (`oneToTwoRot3Witness`, conjugate to
   $(\mathbb{Z}_2(\rho^3) \times \mathbb{Z}_2(\kappa\rho), \mathbb{Z}_2(\rho^3))$ via $\rho$);
3. $(\mathbb{Z}_2(\rho^3) \times \mathbb{Z}_2(\kappa\rho), \mathbb{Z}_2(\kappa\rho))$
   (this witness: nodes `2` and `5` oscillate at $2\omega$ while nodes `0,1,3,4` have frequency
   $\omega$). -/
noncomputable def oneToTwoEdgeWitness (t : ℝ) (i : Fin 6) : ℝ :=
  match i with
  | 0 => Real.cos t
  | 1 => Real.cos t
  | 2 => Real.cos (2 * t)
  | 3 => -Real.cos t
  | 4 => -Real.cos t
  | 5 => Real.cos (2 * t)

theorem oneToTwoEdgeWitness_symm :
    hexReflEdgeG ∈ spatialSymmetrySubgroup oneToTwoEdgeWitness ∧
      hexRotG ^ 3 ∈ spatioTemporalSubgroup oneToTwoEdgeWitness ∧
      hexRotG ^ 3 ∉ spatialSymmetrySubgroup oneToTwoEdgeWitness := by
  refine ⟨fun t ↦ ?_, ⟨Real.pi, fun t ↦ ?_⟩, fun hK ↦ ?_⟩
  · ext i
    rw [permAct_apply, coe_hexReflEdgeG, hexReflEdge_inv, hexReflEdge_apply]
    fin_cases i <;> simp [oneToTwoEdgeWitness]
  · ext i
    rw [permAct_apply, hexRotG_pow_three_inv_apply]
    fin_cases i <;>
      simp [oneToTwoEdgeWitness, Real.cos_add_pi, show (2 : ℝ) * (t + Real.pi) =
        2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · have h0 := congr_fun (hK 0) 0
    rw [permAct_apply, hexRotG_pow_three_inv_apply] at h0
    norm_num [oneToTwoEdgeWitness] at h0

/-- Exclusion of the three remaining $(H, K)$ conjugacy classes from Lemma 1 —
$(\mathbb{Z}_2(\kappa), \mathbf{1})$,
$(\mathbb{Z}_2(\rho^3) \times \mathbb{Z}_2(\kappa), \mathbb{Z}_2(\rho^3))$, and
$(\mathbb{Z}_2(\rho^3) \times \mathbb{Z}_2(\kappa\rho), \mathbb{Z}_2(\kappa\rho))$ —
for any $1:1$ phase-locked trajectory $X_i(t) = s(t + \phi_i)$ with minimal $2\pi$-periodic
waveform $s$. -/
theorem excluded_oneToTwo_no_oneToOne
    {E : Type*} {s : ℝ → E} (hmin : ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ¬ Function.Periodic s θ)
    (hper : Function.Periodic s (2 * Real.pi)) (ϕ : Fin 6 → ℝ) :
    let X : ℝ → Fin 6 → E := fun t i ↦ s (t + ϕ i)
    (spatioTemporalSubgroup X ≠ d6SubgroupZ2Vert ∨ spatialSymmetrySubgroup X ≠ ⊥) ∧
    (spatioTemporalSubgroup X ≠ d6SubgroupZ2xZ2Vert ∨
      spatialSymmetrySubgroup X ≠ d6SubgroupZ2Rot3) ∧
    (spatioTemporalSubgroup X ≠ d6SubgroupZ2xZ2Edge ∨
      spatialSymmetrySubgroup X ≠ d6SubgroupZ2Edge) := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; push Not at h
    have hk : hexReflVertG ∈ spatialSymmetrySubgroup X :=
      mem_spatialSymmetrySubgroup_of_fixed_of_oneToOne (i₀ := 0) hmin hper ϕ
        (h.1 ▸ Subgroup.subset_closure rfl) (by simp)
    rw [h.2, Subgroup.mem_bot] at hk
    have h0 := congr_arg (fun γ : d6PermGroup ↦ (γ : Equiv.Perm (Fin 6)) 1) hk
    simp only [coe_hexReflVertG, hexReflVert_apply, Subgroup.coe_one,
      Equiv.Perm.one_apply] at h0
    revert h0; decide
  · by_contra h; push Not at h
    have hk : hexReflVertG ∈ spatialSymmetrySubgroup X :=
      mem_spatialSymmetrySubgroup_of_fixed_of_oneToOne (i₀ := 0) hmin hper ϕ
        (h.1 ▸ Subgroup.subset_closure (by simp)) (by simp)
    rw [h.2, ← dihedralSixEquivD6PermGroup_sr_zero, d6SubgroupZ2Rot3_iff_bool] at hk
    revert hk; decide
  · by_contra h; push Not at h
    have hmemH : hexRotG ^ 3 * hexReflEdgeG ∈ spatioTemporalSubgroup X :=
      h.1 ▸ mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
    have hfix2 : ((hexRotG ^ 3 * hexReflEdgeG : d6PermGroup) : Equiv.Perm (Fin 6)) 2 = 2 := by
      simp [Subgroup.coe_mul, hexRot_pow_apply]
    have hk : hexRotG ^ 3 * hexReflEdgeG ∈ spatialSymmetrySubgroup X :=
      mem_spatialSymmetrySubgroup_of_fixed_of_oneToOne hmin hper ϕ hmemH hfix2
    rw [h.2] at hk
    have h2 : hexRotG ^ 3 * hexReflEdgeG = dihedralSixEquivD6PermGroup (.sr 2) := by
      have hs : (.sr 2 : DihedralGroup 6) = (.r 1) ^ 3 * .sr 5 := by decide
      rw [hs, map_mul, map_pow, dihedralSixEquivD6PermGroup_r_one,
        dihedralSixEquivD6PermGroup_sr_five]
    rw [h2, d6SubgroupZ2Edge_iff_bool] at hk
    revert hk; decide

/-- **Source Erratum 3 (Appendix C vs. Table 1 reflection generator convention)**:
Appendix C defines $D_6 = \langle \rho, \kappa \rangle$ with $\rho = (1\;2\;3\;4\;5\;6)$
(`Papers.arxiv_2609_08619.hexRot`) and $\kappa = (1\;2)(3\;6)(4\;5)$
(`Papers.arxiv_2609_08619.hexReflEdge`),
whereas Table 1 uses the vertex reflection $\kappa_{\mathrm{vert}} = (2\;6)(3\;5)$
(`Papers.arxiv_2609_08619.hexReflVert`) and edge reflection $\kappa_{\mathrm{vert}}\rho =
(1\;2)(3\;6)(4\;5)$ (`Papers.arxiv_2609_08619.hexReflEdge`). Both pairs generate the same group
`Papers.arxiv_2609_08619.d6PermGroup`, yet substituting `hexReflEdge` for $\kappa$ breaks
Table 1 rows 3 and 7 (`d6PatternWitness 2` and `d6PatternWitness 6`): `hexReflVert` preserves both
rows spatially, whereas `hexReflEdge` preserves neither spatially nor spatio-temporally. -/
theorem erratum3_edgeRefl_vs_table1_patterns :
    Subgroup.closure {hexRot, hexReflEdge} = d6PermGroup ∧
      hexReflVertG ∈ spatialSymmetrySubgroup (d6PatternWitness 2) ∧
      hexReflVertG ∈ spatialSymmetrySubgroup (d6PatternWitness 6) ∧
      hexReflEdgeG ∉ spatioTemporalSubgroup (d6PatternWitness 2) ∧
      hexReflEdgeG ∉ spatioTemporalSubgroup (d6PatternWitness 6) := by
  refine ⟨closure_hexRot_hexReflEdge_eq_d6PermGroup, ?_, ?_, ?_, ?_⟩
  · rw [spatialSymmetrySubgroup_d6PatternWitness, d6PatternK,
      ← dihedralSixEquivD6PermGroup_sr_zero, d6SubgroupS13_iff_bool]
    decide
  · rw [spatialSymmetrySubgroup_d6PatternWitness, d6PatternK,
      ← dihedralSixEquivD6PermGroup_sr_zero, d6SubgroupZ2Vert_iff_bool]
    decide
  · rw [spatioTemporalSubgroup_d6PatternWitness, d6PatternH,
      ← dihedralSixEquivD6PermGroup_sr_five, d6SubgroupS13_iff_bool]
    decide
  · rw [spatioTemporalSubgroup_d6PatternWitness, d6PatternH,
      ← dihedralSixEquivD6PermGroup_sr_five, d6SubgroupZ2Vert_iff_bool]
    decide

/-- **Source Erratum 5 witness (Table 1 Row 2 planar realization of Lemma 1c)**:
on the planar 2-cluster alternating witness `Papers.arxiv_2609_08619.d6PatternPlanarWitness 1`
($m = 2$, $K = S^1_3$, $H = D_6$):
1. $K \neq \top$ and $H = N_{D_6}(K) = \top \neq K$ (realizing the nontrivial normalizer branch of
   `spatioTemporal_eq_self_or_normalizer_of_finrank_euclidean_eq_two_mul`);
2. the permutation orbit rank is $\dim_{\mathbb{R}} \mathrm{Fix}_{\mathbb{R}^6}(K) = 2$, whereas
   the Euclidean fixed-point dimension is
   $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^2)^6}(K) = 4 \neq 2$. -/
theorem erratum5_row2_planar_finrank :
    let X := d6PatternPlanarWitness 1
    spatialSymmetrySubgroup X = d6SubgroupS13 ∧
      spatioTemporalSubgroup X = ⊤ ∧
      spatioTemporalSubgroup X ≠ spatialSymmetrySubgroup X ∧
      spatioTemporalSubgroup X =
        Subgroup.normalizer (spatialSymmetrySubgroup X : Set d6PermGroup) ∧
      Module.finrank ℝ (fixedPointSubspace (E := ℝ) (spatialSymmetrySubgroup X)) = 2 ∧
      Module.finrank ℝ
        (fixedPointSubspace (E := EuclideanSpace ℝ (Fin 2)) (spatialSymmetrySubgroup X)) = 4 := by
  intro X
  have hsym := symm_d6PatternPlanarWitness 1
  have hK : spatialSymmetrySubgroup X = d6SubgroupS13 := hsym.1
  have hH : spatioTemporalSubgroup X = ⊤ := hsym.2
  have hrot_not_K : hexRotG ∉ d6SubgroupS13 := by
    rw [← dihedralSixEquivD6PermGroup_r_one, d6SubgroupS13_iff_bool]; decide
  have hne : spatioTemporalSubgroup X ≠ spatialSymmetrySubgroup X := by
    rw [hH, hK]; intro htop; exact hrot_not_K (htop ▸ Subgroup.mem_top _)
  have hnorm : spatioTemporalSubgroup X =
      Subgroup.normalizer (spatialSymmetrySubgroup X : Set d6PermGroup) :=
    le_antisymm (spatioTemporalSubgroup_le_normalizer X) (hH ▸ le_top)
  have horb : Nat.card (Quotient (MulAction.orbitRel d6SubgroupS13 (Fin 6))) = 2 := by
    have hact_eq (k : Fin 6) (m : ℕ) :
        ((hexRotG ^ m : d6PermGroup) : Equiv.Perm (Fin 6)) k = Fin.ofNat 6 m + k := by
      rw [Subgroup.coe_pow, coe_hexRotG, hexRot_pow_apply, add_comm]
    have hrel (a b : Fin 6) (m : ℕ) (hm : hexRotG ^ m ∈ d6SubgroupS13)
        (hab : Fin.ofNat 6 m + b = a) : MulAction.orbitRel d6SubgroupS13 (Fin 6) a b :=
      ⟨⟨hexRotG ^ m, hm⟩, (hact_eq b m).trans hab⟩
    have hm2 : hexRotG ^ 2 ∈ d6SubgroupS13 := Subgroup.subset_closure (by simp)
    have hm4 : hexRotG ^ 4 ∈ d6SubgroupS13 := by simpa only [← pow_mul] using pow_mem hm2 2
    let f : Quotient (MulAction.orbitRel d6SubgroupS13 (Fin 6)) → Bool :=
      Quotient.lift (fun i : Fin 6 ↦ i.val % 2 == 1) fun i j hij ↦ by
        obtain ⟨⟨γ, hγ⟩, hact⟩ := hij
        obtain ⟨g, rfl⟩ := d6_element_cases γ
        rw [d6SubgroupS13_iff_bool] at hγ
        have hp : dihedralSixToPerm g j = i := hact
        subst hp; revert hγ; rcases g with k | k <;> fin_cases k <;> fin_cases j <;> decide
    have h0 (i : Fin 6) (hi : (i.val % 2 == 1) = false) :
        Quotient.mk (MulAction.orbitRel d6SubgroupS13 (Fin 6)) i = Quotient.mk _ 0 := by
      rcases (by revert hi; fin_cases i <;> decide : i = 0 ∨ i = 2 ∨ i = 4) with
        rfl | rfl | rfl
      · rfl
      · exact Quotient.sound (hrel 2 0 2 hm2 rfl)
      · exact Quotient.sound (hrel 4 0 4 hm4 rfl)
    have h1 (i : Fin 6) (hi : (i.val % 2 == 1) = true) :
        Quotient.mk (MulAction.orbitRel d6SubgroupS13 (Fin 6)) i = Quotient.mk _ 1 := by
      rcases (by revert hi; fin_cases i <;> decide : i = 1 ∨ i = 3 ∨ i = 5) with
        rfl | rfl | rfl
      · rfl
      · exact Quotient.sound (hrel 3 1 2 hm2 rfl)
      · exact Quotient.sound (hrel 5 1 4 hm4 rfl)
    have hinj : Function.Injective f := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun i j hij ↦ by
      have hij' : (i.val % 2 == 1) = (j.val % 2 == 1) := hij
      cases hb : (i.val % 2 == 1)
      · exact (h0 i hb).trans (h0 j (hij'.symm.trans hb)).symm
      · exact (h1 i hb).trans (h1 j (hij'.symm.trans hb)).symm
    have hsurj : Function.Surjective f := fun b ↦ Bool.rec ⟨Quotient.mk _ 0, rfl⟩
      ⟨Quotient.mk _ 1, rfl⟩ b
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).trans (by simp)
  refine ⟨hK, hH, hne, hnorm, ?_, ?_⟩
  · rw [hK, finrank_fixedPointSubspace_real, horb]
  · rw [hK, finrank_fixedPointSubspace_euclidean, horb]

end ExclusionsAndErratum

end Papers.arxiv_2609_08619
