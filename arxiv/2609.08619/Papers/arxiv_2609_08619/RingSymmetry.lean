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

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2609_08619.ModelAndReduction

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Six-Node Ring Dihedral Symmetry and Spatio-Temporal $(H, K)$ Classification

Formalizes the dihedral symmetry group $D_6$, network equivariance, and spatio-temporal $(H, K)$
algebraic constraints from Section IV.B and Appendix C (Lemma 1) of Jolly, Nicks, Ruschel,
Iskenderoglu, and Coombes, "Phase oscillator networks with multiple and state-dependent delays: A
framework for exploring white matter plasticity in neurodynamics" (`arXiv:2609.08619v1`).

## Main declarations

- `Papers.arxiv_2609_08619.hexRot`, `Papers.arxiv_2609_08619.hexReflVert`,
  `Papers.arxiv_2609_08619.hexReflEdge`,
  `Papers.arxiv_2609_08619.d6PermGroup`,
  `Papers.arxiv_2609_08619.dihedralSixEquivD6PermGroup`,
  `Papers.arxiv_2609_08619.permAct`: dihedral group $D_6$ acting on `Fin 6` and on node vectors.
- `Papers.arxiv_2609_08619.IsD6InvariantMatrix`,
  `Papers.arxiv_2609_08619.IsFullNetworkDDESolution.permAct_shift`,
  `Papers.arxiv_2609_08619.IsPhaseNetworkDDESolution.permAct_shift`: $D_6$ -equivariance of the
  full
  and phase-reduced oscillator network DDEs.
- `Papers.arxiv_2609_08619.spatialSymmetrySubgroup`,
  `Papers.arxiv_2609_08619.spatioTemporalSubgroup`,
  `Papers.arxiv_2609_08619.spatialStabilizer`,
  `Papers.arxiv_2609_08619.exists_isotropy_eq_spatialSymmetrySubgroup`,
  `Papers.arxiv_2609_08619.exists_isotropy_eq_spatialSymmetrySubgroup_euclidean`,
  `Papers.arxiv_2609_08619.zpowers_hexRot_not_spatialStabilizer`,
  `Papers.arxiv_2609_08619.zpowers_hexRot_sq_not_spatialStabilizer`: spatial and
  spatio-temporal symmetry
  subgroups and isotropy characterization (Lemma 1a).
- `Papers.arxiv_2609_08619.periodAddSubgroup`, `Papers.arxiv_2609_08619.minimalPeriod`,
  `Papers.arxiv_2609_08619.phaseShiftHom`, `Papers.arxiv_2609_08619.ker_phaseShiftHom`,
  `Papers.arxiv_2609_08619.spatialSymmetrySubgroup_normal_in_spatioTemporal`,
  `Papers.arxiv_2609_08619.isCyclic_spatioTemporal_quot_spatial`: phase-shift homomorphism
  $\Theta : H \to
  S^1$, normality of $K$ in $H$, and cyclicity of $H/K$ (Lemma 1b).
- `Papers.arxiv_2609_08619.fixedPointSubspace`,
  `Papers.arxiv_2609_08619.fixedPointSubspaceEquivOrbits`,
  `Papers.arxiv_2609_08619.spatioTemporal_eq_self_or_normalizer_of_orbit_finrank_eq_two`,
  `Papers.arxiv_2609_08619.spatioTemporal_eq_self_or_normalizer_of_finrank_euclidean_eq_two_mul`,
  `Papers.arxiv_2609_08619.subgroup_eq_self_or_normalizer_of_isotropy_of_finrank_eq_two`,
  `Papers.arxiv_2609_08619.erratum5_euclidean_finrank_eq_two_forces_top`:
  fixed-point dimension dichotomy $H = K$ or $H = N(K)$ (Lemma 1c) and Euclidean-dimension
  erratum.

## Source correspondence

Corresponds to `ChaosPaperPhaseDelays.tex`:
- Appendix C:
  `Papers.arxiv_2609_08619.d6PermGroup`, `Papers.arxiv_2609_08619.spatialSymmetrySubgroup`,
  `Papers.arxiv_2609_08619.spatioTemporalSubgroup`, `Papers.arxiv_2609_08619.phaseShiftHom`,
  `Papers.arxiv_2609_08619.exists_isotropy_eq_spatialSymmetrySubgroup_euclidean`,
  `Papers.arxiv_2609_08619.spatialSymmetrySubgroup_normal_in_spatioTemporal`,
  `Papers.arxiv_2609_08619.isCyclic_spatioTemporal_quot_spatial`,
  `Papers.arxiv_2609_08619.spatioTemporal_eq_self_or_normalizer_of_orbit_finrank_eq_two`,
  `Papers.arxiv_2609_08619.spatioTemporal_eq_self_or_normalizer_of_finrank_euclidean_eq_two_mul`,
  `Papers.arxiv_2609_08619.subgroup_eq_self_or_normalizer_of_isotropy_of_finrank_eq_two`.

## Formalization Notes

- **Lemma 1(c) orbit rank vs. Euclidean fixed-point dimension**: Appendix C specifies
  $x_i \in \mathbb{R}^m$ ($m \ge 2$) yet writes $\dim \mathrm{Fix}(K) = 2$ for 2-orbit isotropy
  subgroups (`ChaosPaperPhaseDelays.tex:800, 817`). On $(\mathbb{R}^m)^6$,
  $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^m)^6}(K) = |\mathrm{Fin}\;6 / K| \cdot m$, so
  requiring $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^m)^6}(K) = 2$ has no solutions for
  $m \ge 3$ and forces $K = D_6$ for $m = 2$
  (`Papers.arxiv_2609_08619.erratum5_euclidean_finrank_eq_two_forces_top`). The intended 2-orbit
  statement ($\dim_{\mathbb{R}} \mathrm{Fix}_{\mathbb{R}^6}(K) = 2$, equivalently
  $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^m)^6}(K) = 2m$) is proved in
  `Papers.arxiv_2609_08619.spatioTemporal_eq_self_or_normalizer_of_orbit_finrank_eq_two` and
  `Papers.arxiv_2609_08619.spatioTemporal_eq_self_or_normalizer_of_finrank_euclidean_eq_two_mul`
  (and witnessed on Table 1 Row 2 in `Papers.arxiv_2609_08619.RingPatterns`).
- The reflection generator convention difference between Appendix C and Table 1 is formalized in
  `Papers.arxiv_2609_08619.RingPatterns`.
-/

public section

namespace Papers.arxiv_2609_08619

/-! ### Dihedral group $D_6$ acting on `Fin 6` -/

section DihedralAction

/-- Cyclic rotation $\rho = (1\;2\;3\;4\;5\;6)$ on `Fin 6` ($i \mapsto i + 1 \pmod 6$). -/
def hexRot : Equiv.Perm (Fin 6) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

@[simp]
theorem hexRot_apply (i : Fin 6) : hexRot i = i + 1 := by rfl

@[simp]
theorem hexRot_symm_apply (i : Fin 6) : hexRot⁻¹ i = i - 1 := by rfl

/-- Vertex reflection $\kappa = (2\;6)(3\;5)$ on `Fin 6` ($i \mapsto -i \pmod 6$), fixing nodes
`0` and `3`. -/
def hexReflVert : Equiv.Perm (Fin 6) where
  toFun i := -i
  invFun i := -i
  left_inv i := neg_neg i
  right_inv i := neg_neg i

@[simp]
theorem hexReflVert_apply (i : Fin 6) : hexReflVert i = -i := by rfl

@[simp]
theorem hexReflVert_inv : hexReflVert⁻¹ = hexReflVert := by rfl

@[simp]
theorem hexReflVert_sq : hexReflVert ^ 2 = 1 := by ext i; simp [sq]

/-- Edge reflection $(1\;2)(3\;6)(4\;5)$ on `Fin 6` ($i \mapsto 1 - i \pmod 6$). -/
def hexReflEdge : Equiv.Perm (Fin 6) where
  toFun i := 1 - i
  invFun i := 1 - i
  left_inv i := sub_sub_cancel 1 i
  right_inv i := sub_sub_cancel 1 i

@[simp]
theorem hexReflEdge_apply (i : Fin 6) : hexReflEdge i = 1 - i := by rfl

@[simp]
theorem hexReflEdge_inv : hexReflEdge⁻¹ = hexReflEdge := by rfl

@[simp]
theorem hexReflEdge_sq : hexReflEdge ^ 2 = 1 := by ext i; simp [sq]

theorem hexReflEdge_eq_hexReflVert_mul_hexRot_inv :
    hexReflEdge = hexReflVert * hexRot⁻¹ := by
  ext i : 1
  simp only [Equiv.Perm.mul_apply, hexReflEdge_apply, hexReflVert_apply, hexRot_symm_apply]
  abel

theorem hexReflEdge_eq_hexRot_mul_hexReflVert :
    hexReflEdge = hexRot * hexReflVert := by
  ext i : 1
  simp only [Equiv.Perm.mul_apply, hexReflEdge_apply, hexRot_apply, hexReflVert_apply]
  abel

theorem hexRot_pow_apply (n : ℕ) (i : Fin 6) : (hexRot ^ n) i = i + Fin.ofNat 6 n := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply]
    change i = i + 0
    simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hexRot_apply, ih, add_assoc]
    congr 1
    apply Fin.ext
    change (n % 6 + 1 % 6) % 6 = (n + 1) % 6
    simp [Nat.add_mod]

theorem hexRot_pow_six : hexRot ^ 6 = 1 := by
  ext i : 1
  rw [hexRot_pow_apply]
  simp [Fin.ofNat]

/-- Dihedral group $D_6 = \langle \rho, \kappa \rangle$ realized as a subgroup of
`Equiv.Perm (Fin 6)`. -/
def d6PermGroup : Subgroup (Equiv.Perm (Fin 6)) :=
  Subgroup.closure {hexRot, hexReflVert}

theorem d6PermGroup_def : d6PermGroup = Subgroup.closure {hexRot, hexReflVert} := by rfl

theorem hexRot_mem_d6PermGroup : hexRot ∈ d6PermGroup :=
  Subgroup.subset_closure (by simp)

theorem hexReflVert_mem_d6PermGroup : hexReflVert ∈ d6PermGroup :=
  Subgroup.subset_closure (by simp)

theorem hexReflEdge_mem_d6PermGroup : hexReflEdge ∈ d6PermGroup := by
  rw [hexReflEdge_eq_hexRot_mul_hexReflVert]
  exact Subgroup.mul_mem _ hexRot_mem_d6PermGroup hexReflVert_mem_d6PermGroup

/-- Both the vertex reflection $(2\;6)(3\;5)$ and the edge reflection $(1\;2)(3\;6)(4\;5)$,
together with the rotation $\rho = (1\;2\;3\;4\;5\;6)$, generate the same subgroup
`Papers.arxiv_2609_08619.d6PermGroup`. -/
theorem closure_hexRot_hexReflEdge_eq_d6PermGroup :
    Subgroup.closure {hexRot, hexReflEdge} = d6PermGroup := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    intro γ hγ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl
    · exact hexRot_mem_d6PermGroup
    · exact hexReflEdge_mem_d6PermGroup
  · rw [d6PermGroup_def, Subgroup.closure_le]
    intro γ hγ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · have hrot : hexRot ∈ Subgroup.closure {hexRot, hexReflEdge} :=
        Subgroup.subset_closure (by simp)
      have hedge : hexReflEdge ∈ Subgroup.closure {hexRot, hexReflEdge} :=
        Subgroup.subset_closure (by simp)
      have hvert : hexReflVert = hexRot⁻¹ * hexReflEdge := by
        rw [hexReflEdge_eq_hexRot_mul_hexReflVert, inv_mul_cancel_left]
      rw [hvert]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hrot) hedge

/-- Bundled rotation generator $\rho$ in `Papers.arxiv_2609_08619.d6PermGroup`. -/
def hexRotG : d6PermGroup := ⟨hexRot, hexRot_mem_d6PermGroup⟩

/-- Bundled vertex-reflection generator $\kappa$ in `Papers.arxiv_2609_08619.d6PermGroup`. -/
def hexReflVertG : d6PermGroup := ⟨hexReflVert, hexReflVert_mem_d6PermGroup⟩

/-- Bundled edge-reflection element $\kappa\rho$ in `Papers.arxiv_2609_08619.d6PermGroup`. -/
def hexReflEdgeG : d6PermGroup := ⟨hexReflEdge, hexReflEdge_mem_d6PermGroup⟩

@[simp]
theorem coe_hexRotG : (hexRotG : Equiv.Perm (Fin 6)) = hexRot := by rfl

@[simp]
theorem coe_hexReflVertG : (hexReflVertG : Equiv.Perm (Fin 6)) = hexReflVert := by rfl

@[simp]
theorem coe_hexReflEdgeG : (hexReflEdgeG : Equiv.Perm (Fin 6)) = hexReflEdge := by rfl

private lemma zmod6ToFin6_zero : (⟨(0 : ZMod 6).val, ZMod.val_lt 0⟩ : Fin 6) = 0 := by rfl

private lemma zmod6ToFin6_add (i j : ZMod 6) :
    (⟨(i + j).val, ZMod.val_lt (i + j)⟩ : Fin 6) =
      ⟨i.val, ZMod.val_lt i⟩ + ⟨j.val, ZMod.val_lt j⟩ := by
  ext; simp [ZMod.val_add, Fin.val_add]

private lemma zmod6ToFin6_neg (i : ZMod 6) :
    (⟨(-i).val, ZMod.val_lt (-i)⟩ : Fin 6) = -⟨i.val, ZMod.val_lt i⟩ := by
  fin_cases i <;> rfl

private lemma zmod6ToFin6_sub (i j : ZMod 6) :
    (⟨(i - j).val, ZMod.val_lt (i - j)⟩ : Fin 6) =
      ⟨i.val, ZMod.val_lt i⟩ - ⟨j.val, ZMod.val_lt j⟩ := by
  rw [sub_eq_add_neg, zmod6ToFin6_add, zmod6ToFin6_neg, sub_eq_add_neg]

private lemma fin6ToZMod6_zmod6ToFin6 (i : ZMod 6) :
    ((⟨i.val, ZMod.val_lt i⟩ : Fin 6).val : ZMod 6) = i := by
  simp

/-- Explicit homomorphism from `DihedralGroup 6` into `Equiv.Perm (Fin 6)`. -/
@[expose]
def dihedralSixToPerm : DihedralGroup 6 →* Equiv.Perm (Fin 6) where
  toFun
    | .r i =>
      { toFun := fun k ↦ k + ⟨i.val, ZMod.val_lt i⟩
        invFun := fun k ↦ k - ⟨i.val, ZMod.val_lt i⟩
        left_inv := fun k ↦ add_sub_cancel_right k _
        right_inv := fun k ↦ sub_add_cancel k _ }
    | .sr i =>
      { toFun := fun k ↦ -(k + ⟨i.val, ZMod.val_lt i⟩)
        invFun := fun k ↦ -(k + ⟨i.val, ZMod.val_lt i⟩)
        left_inv := fun k ↦ by dsimp only; abel
        right_inv := fun k ↦ by dsimp only; abel }
  map_one' := by
    ext k : 1
    change k + ⟨(0 : ZMod 6).val, ZMod.val_lt 0⟩ = k
    rw [zmod6ToFin6_zero, add_zero]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;> ext k : 1
    · change k + ⟨(i + j).val, ZMod.val_lt (i + j)⟩ =
        (k + ⟨j.val, ZMod.val_lt j⟩) + ⟨i.val, ZMod.val_lt i⟩
      rw [zmod6ToFin6_add]; abel
    · change -(k + ⟨(j - i).val, ZMod.val_lt (j - i)⟩) =
        -(k + ⟨j.val, ZMod.val_lt j⟩) + ⟨i.val, ZMod.val_lt i⟩
      rw [zmod6ToFin6_sub]; abel
    · change -(k + ⟨(i + j).val, ZMod.val_lt (i + j)⟩) =
        -((k + ⟨j.val, ZMod.val_lt j⟩) + ⟨i.val, ZMod.val_lt i⟩)
      rw [zmod6ToFin6_add]; abel
    · change k + ⟨(j - i).val, ZMod.val_lt (j - i)⟩ =
        -(-(k + ⟨j.val, ZMod.val_lt j⟩) + ⟨i.val, ZMod.val_lt i⟩)
      rw [zmod6ToFin6_sub, neg_add, neg_neg]; abel

private lemma dihedralSixToPerm_r_apply (i : ZMod 6) (k : Fin 6) :
    dihedralSixToPerm (.r i) k = k + ⟨i.val, ZMod.val_lt i⟩ := by rfl

private lemma dihedralSixToPerm_sr_apply (i : ZMod 6) (k : Fin 6) :
    dihedralSixToPerm (.sr i) k = -(k + ⟨i.val, ZMod.val_lt i⟩) := by rfl

private lemma dihedralSixToPerm_r_one : dihedralSixToPerm (.r 1) = hexRot := by
  ext k : 1
  rw [dihedralSixToPerm_r_apply, hexRot_apply]
  rfl

private lemma dihedralSixToPerm_sr_zero : dihedralSixToPerm (.sr 0) = hexReflVert := by
  ext k : 1
  rw [dihedralSixToPerm_sr_apply, zmod6ToFin6_zero, add_zero, hexReflVert_apply]

/-- Explicit group isomorphism `DihedralGroup 6 ≃* Papers.arxiv_2609_08619.d6PermGroup`. -/
@[expose]
def dihedralSixEquivD6PermGroup : DihedralGroup 6 ≃* d6PermGroup where
  toFun g := ⟨dihedralSixToPerm g, by
    rcases g with i | i
    · have hi : (.r i : DihedralGroup 6) = (.r 1) ^ i.val := by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      rw [hi, map_pow, dihedralSixToPerm_r_one]
      exact Subgroup.pow_mem _ hexRot_mem_d6PermGroup _
    · have hi : (.sr i : DihedralGroup 6) = .sr 0 * (.r 1) ^ i.val := by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]
      rw [hi, map_mul, map_pow, dihedralSixToPerm_sr_zero, dihedralSixToPerm_r_one]
      exact Subgroup.mul_mem _ hexReflVert_mem_d6PermGroup
        (Subgroup.pow_mem _ hexRot_mem_d6PermGroup _)⟩
  invFun γ :=
    if (γ : Equiv.Perm (Fin 6)) 1 - (γ : Equiv.Perm (Fin 6)) 0 = 1 then
      .r (((γ : Equiv.Perm (Fin 6)) 0).val : ZMod 6)
    else
      .sr ((-((γ : Equiv.Perm (Fin 6)) 0)).val : ZMod 6)
  left_inv g := by
    rcases g with i | i
    · have h10 : (dihedralSixToPerm (.r i) 1 : Fin 6) - dihedralSixToPerm (.r i) 0 = 1 := by
        rw [dihedralSixToPerm_r_apply, dihedralSixToPerm_r_apply]; abel
      have h0 : ((dihedralSixToPerm (.r i) 0).val : ZMod 6) = i := by
        rw [dihedralSixToPerm_r_apply, zero_add, fin6ToZMod6_zmod6ToFin6]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h10).elim), h0]
    · have h10 : (dihedralSixToPerm (.sr i) 1 : Fin 6) - dihedralSixToPerm (.sr i) 0 ≠ 1 := by
        rw [dihedralSixToPerm_sr_apply, dihedralSixToPerm_sr_apply]
        have hsub : -(1 + ⟨i.val, ZMod.val_lt i⟩) - -(0 + ⟨i.val, ZMod.val_lt i⟩) =
            (-1 : Fin 6) := by abel
        rw [hsub]
        decide
      have h0 : ((-dihedralSixToPerm (.sr i) 0).val : ZMod 6) = i := by
        rw [dihedralSixToPerm_sr_apply, zero_add, neg_neg, fin6ToZMod6_zmod6ToFin6]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ (h10 h).elim), h0]
  right_inv γ := by
    rcases γ with ⟨γ, hγ⟩
    have hin : ∃ g : DihedralGroup 6, dihedralSixToPerm g = γ := by
      have hle : d6PermGroup ≤ dihedralSixToPerm.range := by
        rw [d6PermGroup_def, Subgroup.closure_le]
        intro σ hσ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
        rcases hσ with rfl | rfl
        · exact ⟨.r 1, dihedralSixToPerm_r_one⟩
        · exact ⟨.sr 0, dihedralSixToPerm_sr_zero⟩
      exact hle hγ
    obtain ⟨g, rfl⟩ := hin
    ext : 1
    rcases g with i | i
    · have h10 : (dihedralSixToPerm (.r i) 1 : Fin 6) - dihedralSixToPerm (.r i) 0 = 1 := by
        rw [dihedralSixToPerm_r_apply, dihedralSixToPerm_r_apply]; abel
      have h0 : ((dihedralSixToPerm (.r i) 0).val : ZMod 6) = i := by
        rw [dihedralSixToPerm_r_apply, zero_add, fin6ToZMod6_zmod6ToFin6]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h10).elim), h0]
    · have h10 : (dihedralSixToPerm (.sr i) 1 : Fin 6) - dihedralSixToPerm (.sr i) 0 ≠ 1 := by
        rw [dihedralSixToPerm_sr_apply, dihedralSixToPerm_sr_apply]
        have hsub : -(1 + ⟨i.val, ZMod.val_lt i⟩) - -(0 + ⟨i.val, ZMod.val_lt i⟩) =
            (-1 : Fin 6) := by abel
        rw [hsub]
        decide
      have h0 : ((-dihedralSixToPerm (.sr i) 0).val : ZMod 6) = i := by
        rw [dihedralSixToPerm_sr_apply, zero_add, neg_neg, fin6ToZMod6_zmod6ToFin6]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ (h10 h).elim), h0]
  map_mul' a b := by ext : 1; exact map_mul dihedralSixToPerm a b

@[simp]
theorem dihedralSixEquivD6PermGroup_r_one :
    dihedralSixEquivD6PermGroup (.r 1) = hexRotG := by
  ext : 1; exact dihedralSixToPerm_r_one

@[simp]
theorem dihedralSixEquivD6PermGroup_sr_zero :
    dihedralSixEquivD6PermGroup (.sr 0) = hexReflVertG := by
  ext : 1; exact dihedralSixToPerm_sr_zero

@[simp]
theorem dihedralSixEquivD6PermGroup_sr_five :
    dihedralSixEquivD6PermGroup (.sr 5) = hexReflEdgeG := by
  have h5 : (.sr 5 : DihedralGroup 6) = .r 1 * .sr 0 := by
    rw [DihedralGroup.r_mul_sr, zero_sub]; decide
  rw [h5, map_mul, dihedralSixEquivD6PermGroup_r_one, dihedralSixEquivD6PermGroup_sr_zero]
  ext : 1
  exact hexReflEdge_eq_hexRot_mul_hexReflVert.symm

theorem orderOf_hexRotG : orderOf hexRotG = 6 := by
  rw [← dihedralSixEquivD6PermGroup_r_one, dihedralSixEquivD6PermGroup.orderOf_eq]
  exact DihedralGroup.orderOf_r_one

theorem orderOf_hexRot : orderOf hexRot = 6 :=
  (orderOf_injective d6PermGroup.subtype Subtype.val_injective hexRotG).trans orderOf_hexRotG

theorem card_d6PermGroup : Nat.card d6PermGroup = 12 := by
  rw [← Nat.card_congr dihedralSixEquivD6PermGroup.toEquiv, DihedralGroup.nat_card]

/-- Left action of `Equiv.Perm (Fin 6)` on $6$-node configurations `Fin 6 → α` given by
$(\gamma \cdot v)_i = v_{\gamma^{-1}(i)}$. -/
def permAct {α : Type*} (γ : Equiv.Perm (Fin 6)) (v : Fin 6 → α) : Fin 6 → α :=
  fun i ↦ v (γ⁻¹ i)

theorem permAct_def {α : Type*} (γ : Equiv.Perm (Fin 6)) (v : Fin 6 → α) :
    permAct γ v = fun i ↦ v (γ⁻¹ i) := by rfl

@[simp]
theorem permAct_apply {α : Type*} (γ : Equiv.Perm (Fin 6)) (v : Fin 6 → α) (i : Fin 6) :
    permAct γ v i = v (γ⁻¹ i) := by rfl

@[simp]
theorem permAct_one {α : Type*} (v : Fin 6 → α) : permAct 1 v = v := by rfl

@[simp]
theorem permAct_mul {α : Type*} (γ₁ γ₂ : Equiv.Perm (Fin 6)) (v : Fin 6 → α) :
    permAct (γ₁ * γ₂) v = permAct γ₁ (permAct γ₂ v) := by
  ext i; simp [permAct_def, mul_inv_rev]

@[simp]
theorem permAct_inv_permAct {α : Type*} (γ : Equiv.Perm (Fin 6)) (v : Fin 6 → α) :
    permAct γ⁻¹ (permAct γ v) = v := by
  rw [← permAct_mul, inv_mul_cancel, permAct_one]

@[simp]
theorem permAct_permAct_inv {α : Type*} (γ : Equiv.Perm (Fin 6)) (v : Fin 6 → α) :
    permAct γ (permAct γ⁻¹ v) = v := by
  rw [← permAct_mul, mul_inv_cancel, permAct_one]

theorem permAct_injective {α : Type*} (γ : Equiv.Perm (Fin 6)) :
    Function.Injective (permAct γ : (Fin 6 → α) → (Fin 6 → α)) := fun v w h ↦ by
  simpa only [permAct_inv_permAct] using congr_arg (permAct γ⁻¹) h

@[simp]
theorem permAct_eq_iff {α : Type*} (γ : Equiv.Perm (Fin 6)) (v w : Fin 6 → α) :
    permAct γ v = permAct γ w ↔ v = w :=
  (permAct_injective γ).eq_iff

end DihedralAction

/-! ### $D_6$-equivariance of the 6-node ring network DDEs -/

section Equivariance

/-- A $6 \times 6$ coupling or delay matrix $A$ is $D_6$-invariant if $A_{\gamma i, \gamma j} =
A_{ij}$ for all $\gamma \in D_6$ and all nodes $i, j$. -/
def IsD6InvariantMatrix (A : Fin 6 → Fin 6 → ℝ) : Prop :=
  ∀ γ ∈ d6PermGroup, ∀ i j : Fin 6, A (γ i) (γ j) = A i j

theorem isD6InvariantMatrix_def (A : Fin 6 → Fin 6 → ℝ) :
    IsD6InvariantMatrix A = (∀ γ ∈ d6PermGroup, ∀ i j : Fin 6, A (γ i) (γ j) = A i j) := by rfl

@[simp]
theorem isD6InvariantMatrix_iff (A : Fin 6 → Fin 6 → ℝ) :
    IsD6InvariantMatrix A ↔ ∀ γ ∈ d6PermGroup, ∀ i j : Fin 6, A (γ i) (γ j) = A i j := Iff.rfl

theorem IsD6InvariantMatrix.inv {A : Fin 6 → Fin 6 → ℝ} (hA : IsD6InvariantMatrix A)
    {γ : Equiv.Perm (Fin 6)} (hγ : γ ∈ d6PermGroup) (i j : Fin 6) :
    A (γ⁻¹ i) (γ⁻¹ j) = A i j :=
  hA γ⁻¹ (Subgroup.inv_mem _ hγ) i j

/-- Every symmetric circulant matrix $W_{ij} = w_0(j - i)$ with $w_0(-k) = w_0(k)$ is
$D_6$-invariant. -/
theorem isD6InvariantMatrix_symm_circulant {w₀ : Fin 6 → ℝ} (hw₀ : ∀ k : Fin 6, w₀ (-k) = w₀ k) :
    IsD6InvariantMatrix (fun i j ↦ w₀ (j - i)) := by
  let S : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {γ | ∀ i j : Fin 6, w₀ (γ j - γ i) = w₀ (j - i)}
      one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun h₁ h₂ i j ↦ (h₁ _ _).trans (h₂ i j)
      inv_mem' := fun {γ} h i j ↦ by simpa using (h (γ⁻¹ i) (γ⁻¹ j)).symm }
  change d6PermGroup ≤ S
  rw [d6PermGroup_def, Subgroup.closure_le]
  intro γ hγ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
  rcases hγ with rfl | rfl
  · intro i j
    change w₀ ((j + 1) - (i + 1)) = w₀ (j - i)
    congr 1; abel
  · intro i j
    change w₀ ((-j) - (-i)) = w₀ (j - i)
    have hsub : -j - -i = -(j - i) := by abel
    rw [hsub, hw₀]

/-- $D_6$-equivariance of `Papers.arxiv_2609_08619.fullNetworkRHS`. -/
theorem fullNetworkRHS_permAct
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → E) (σ : ℝ) {W : Fin 6 → Fin 6 → ℝ} (hW : IsD6InvariantMatrix W)
    (G : E → E → E) {γ : Equiv.Perm (Fin 6)} (hγ : γ ∈ d6PermGroup)
    (xNow : Fin 6 → E) (xDelayed : Fin 6 → Fin 6 → E) (i : Fin 6) :
    fullNetworkRHS f σ W G (permAct γ xNow)
        (fun i' j' ↦ xDelayed (γ⁻¹ i') (γ⁻¹ j')) i =
      fullNetworkRHS f σ W G xNow xDelayed (γ⁻¹ i) := by
  rw [fullNetworkRHS_def, fullNetworkRHS_def, permAct_apply]
  congr 2
  have hsum :
      (∑ j : Fin 6, W i j • G (xNow (γ⁻¹ i)) (xDelayed (γ⁻¹ i) (γ⁻¹ j))) =
        ∑ j : Fin 6,
          W (γ⁻¹ i) (γ⁻¹ j) • G (xNow (γ⁻¹ i)) (xDelayed (γ⁻¹ i) (γ⁻¹ j)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hW.inv hγ i j]
  rw [hsum]
  exact Equiv.sum_comp γ⁻¹
    (fun j' ↦ W (γ⁻¹ i) j' • G (xNow (γ⁻¹ i)) (xDelayed (γ⁻¹ i) j'))

/-- $D_6$-equivariance and time-translation invariance of
`Papers.arxiv_2609_08619.IsFullNetworkDDESolution` for $D_6$ -invariant weight and delay
matrices. -/
theorem IsFullNetworkDDESolution.permAct_shift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {σ : ℝ} {W τ : Fin 6 → Fin 6 → ℝ} {G : E → E → E} {x : ℝ → Fin 6 → E}
    (hW : IsD6InvariantMatrix W) (hτ : IsD6InvariantMatrix τ)
    (hx : IsFullNetworkDDESolution f σ W τ G x)
    {γ : Equiv.Perm (Fin 6)} (hγ : γ ∈ d6PermGroup) (θ₀ : ℝ) :
    IsFullNetworkDDESolution f σ W τ G (fun t ↦ permAct γ (x (t + θ₀))) := by
  rw [isFullNetworkDDESolution_iff] at hx ⊢
  intro t i
  have hcomp :
      HasDerivAt (fun r ↦ x (r + θ₀) (γ⁻¹ i))
        (fullNetworkRHS f σ W G (x (t + θ₀))
          (fun i' j' ↦ x ((t + θ₀) - τ i' j') j') (γ⁻¹ i)) t :=
    HasDerivAt.comp_add_const t θ₀ (hx (t + θ₀) (γ⁻¹ i))
  have hdel :
      (fun i' j' ↦ permAct γ (x (t - τ i' j' + θ₀)) j') =
        fun i' j' ↦ x ((t + θ₀) - τ (γ⁻¹ i') (γ⁻¹ j')) (γ⁻¹ j') := by
    funext i' j'
    have harg : t - τ i' j' + θ₀ = (t + θ₀) - τ (γ⁻¹ i') (γ⁻¹ j') := by
      rw [hτ.inv hγ i' j']; ring
    rw [permAct_apply, harg]
  have hrhs := fullNetworkRHS_permAct f σ hW G hγ (x (t + θ₀))
    (fun i' j' ↦ x ((t + θ₀) - τ i' j') j') i
  rw [← hrhs] at hcomp
  rw [hdel]
  simpa only [permAct_apply] using hcomp

/-- $D_6$-equivariance of `Papers.arxiv_2609_08619.phaseNetworkRHS`. -/
theorem phaseNetworkRHS_permAct
    (ω σ : ℝ) {W : Fin 6 → Fin 6 → ℝ} (hW : IsD6InvariantMatrix W)
    (H : ℝ → ℝ) {γ : Equiv.Perm (Fin 6)} (hγ : γ ∈ d6PermGroup)
    (θNow : Fin 6 → ℝ) (θDelayed : Fin 6 → Fin 6 → ℝ) (i : Fin 6) :
    phaseNetworkRHS ω σ W H (permAct γ θNow)
        (fun i' j' ↦ θDelayed (γ⁻¹ i') (γ⁻¹ j')) i =
      phaseNetworkRHS ω σ W H θNow θDelayed (γ⁻¹ i) := by
  rw [phaseNetworkRHS_def, phaseNetworkRHS_def, permAct_apply]
  congr 2
  have hsum :
      (∑ j : Fin 6, W i j * H (θDelayed (γ⁻¹ i) (γ⁻¹ j) - θNow (γ⁻¹ i))) =
        ∑ j : Fin 6,
          W (γ⁻¹ i) (γ⁻¹ j) * H (θDelayed (γ⁻¹ i) (γ⁻¹ j) - θNow (γ⁻¹ i)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hW.inv hγ i j]
  rw [hsum]
  exact Equiv.sum_comp γ⁻¹ (fun j' ↦ W (γ⁻¹ i) j' * H (θDelayed (γ⁻¹ i) j' - θNow (γ⁻¹ i)))

/-- $D_6$-equivariance and time-translation invariance of
`Papers.arxiv_2609_08619.IsPhaseNetworkDDESolution` for $D_6$ -invariant weight and delay
matrices. -/
theorem IsPhaseNetworkDDESolution.permAct_shift
    {ω σ : ℝ} {W τ : Fin 6 → Fin 6 → ℝ} {H : ℝ → ℝ} {θ : ℝ → Fin 6 → ℝ}
    (hW : IsD6InvariantMatrix W) (hτ : IsD6InvariantMatrix τ)
    (hθ : IsPhaseNetworkDDESolution ω σ W τ H θ)
    {γ : Equiv.Perm (Fin 6)} (hγ : γ ∈ d6PermGroup) (θ₀ : ℝ) :
    IsPhaseNetworkDDESolution ω σ W τ H (fun t ↦ permAct γ (θ (t + θ₀))) := by
  rw [isPhaseNetworkDDESolution_iff] at hθ ⊢
  intro t i
  have hcomp :
      HasDerivAt (fun r ↦ θ (r + θ₀) (γ⁻¹ i))
        (phaseNetworkRHS ω σ W H (θ (t + θ₀))
          (fun i' j' ↦ θ ((t + θ₀) - τ i' j') j') (γ⁻¹ i)) t :=
    HasDerivAt.comp_add_const t θ₀ (hθ (t + θ₀) (γ⁻¹ i))
  have hdel :
      (fun i' j' ↦ permAct γ (θ (t - τ i' j' + θ₀)) j') =
        fun i' j' ↦ θ ((t + θ₀) - τ (γ⁻¹ i') (γ⁻¹ j')) (γ⁻¹ j') := by
    funext i' j'
    have harg : t - τ i' j' + θ₀ = (t + θ₀) - τ (γ⁻¹ i') (γ⁻¹ j') := by
      rw [hτ.inv hγ i' j']; ring
    rw [permAct_apply, harg]
  have hrhs := phaseNetworkRHS_permAct ω σ hW H hγ (θ (t + θ₀))
    (fun i' j' ↦ θ ((t + θ₀) - τ i' j') j') i
  rw [← hrhs] at hcomp
  rw [hdel]
  simpa only [permAct_apply] using hcomp

end Equivariance

/-! ### Spatio-temporal symmetries $(H, K)$ and the $H/K$ lemma -/

section SpatioTemporalSymmetry

/-- Spatial symmetry subgroup $K = \{\gamma \in D_6 : \forall t,\; \gamma \cdot X(t) = X(t)\}$
of a trajectory $X : \mathbb{R} \to \mathrm{Fin}\;6 \to E$. -/
@[expose]
def spatialSymmetrySubgroup {E : Type*} (X : ℝ → Fin 6 → E) : Subgroup d6PermGroup where
  carrier := {γ : d6PermGroup | ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X t) = X t}
  one_mem' t := permAct_one (X t)
  mul_mem' {γ₁ γ₂} h₁ h₂ t := by
    change permAct ((γ₁ : Equiv.Perm (Fin 6)) * γ₂) (X t) = X t
    rw [permAct_mul, h₂ t, h₁ t]
  inv_mem' {γ} hγ t := by
    change permAct (γ : Equiv.Perm (Fin 6))⁻¹ (X t) = X t
    exact (permAct_eq_iff (γ : Equiv.Perm (Fin 6)) _ _).mp (by rw [permAct_permAct_inv, hγ t])

theorem spatialSymmetrySubgroup_def {E : Type*} (X : ℝ → Fin 6 → E) :
    (spatialSymmetrySubgroup X : Set d6PermGroup) =
      {γ : d6PermGroup | ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X t) = X t} := by rfl

@[simp]
theorem mem_spatialSymmetrySubgroup_iff {E : Type*} (X : ℝ → Fin 6 → E) (γ : d6PermGroup) :
    γ ∈ spatialSymmetrySubgroup X ↔ ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X t) = X t :=
  Iff.rfl

/-- Spatio-temporal symmetry subgroup
$H = \{\gamma \in D_6 : \exists \theta \in \mathbb{R},\; \forall t,\;
\gamma \cdot X(t + \theta) = X(t)\}$ of a trajectory $X : \mathbb{R} \to \mathrm{Fin}\;6 \to E$.
-/
@[expose]
def spatioTemporalSubgroup {E : Type*} (X : ℝ → Fin 6 → E) : Subgroup d6PermGroup where
  carrier :=
    {γ : d6PermGroup | ∃ θ : ℝ,
      ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X (t + θ)) = X t}
  one_mem' := ⟨0, fun t ↦ by rw [add_zero]; exact permAct_one (X t)⟩
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    obtain ⟨θ₁, hθ₁⟩ := h₁
    obtain ⟨θ₂, hθ₂⟩ := h₂
    refine ⟨θ₁ + θ₂, fun t ↦ ?_⟩
    change permAct ((γ₁ : Equiv.Perm (Fin 6)) * γ₂) (X (t + (θ₁ + θ₂))) = X t
    rw [permAct_mul, ← add_assoc, hθ₂ (t + θ₁), hθ₁ t]
  inv_mem' {γ} hγ := by
    obtain ⟨θ, hθ⟩ := hγ
    refine ⟨-θ, fun t ↦ ?_⟩
    change permAct (γ : Equiv.Perm (Fin 6))⁻¹ (X (t + -θ)) = X t
    exact (permAct_eq_iff (γ : Equiv.Perm (Fin 6)) _ _).mp (by
      rw [permAct_permAct_inv]
      have hsub := hθ (t - θ)
      rw [sub_add_cancel] at hsub
      exact hsub.symm)

theorem spatioTemporalSubgroup_def {E : Type*} (X : ℝ → Fin 6 → E) :
    (spatioTemporalSubgroup X : Set d6PermGroup) =
      {γ : d6PermGroup | ∃ θ : ℝ, ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X (t + θ)) = X t} :=
  by rfl

@[simp]
theorem mem_spatioTemporalSubgroup_iff {E : Type*} (X : ℝ → Fin 6 → E) (γ : d6PermGroup) :
    γ ∈ spatioTemporalSubgroup X ↔
      ∃ θ : ℝ, ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X (t + θ)) = X t := Iff.rfl

theorem spatialSymmetrySubgroup_le_spatioTemporalSubgroup {E : Type*} (X : ℝ → Fin 6 → E) :
    spatialSymmetrySubgroup X ≤ spatioTemporalSubgroup X :=
  fun _ hγ ↦ ⟨0, fun t ↦ by rw [add_zero]; exact hγ t⟩

/-- Every spatio-temporal symmetry $\gamma \in H$ preserves the trajectory image
$\mathrm{range}(X)$. -/
theorem image_range_eq_range_of_mem_spatioTemporalSubgroup {E : Type*} {X : ℝ → Fin 6 → E}
    {γ : d6PermGroup} (hγ : γ ∈ spatioTemporalSubgroup X) :
    permAct (γ : Equiv.Perm (Fin 6)) '' Set.range X = Set.range X := by
  obtain ⟨θ, hθ⟩ := hγ
  ext v
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s - θ, ?_⟩
    have hsub := hθ (s - θ)
    rw [sub_add_cancel] at hsub
    exact hsub.symm
  · rintro ⟨t, rfl⟩
    exact ⟨t + θ, hθ t⟩

/-- Pointwise spatial isotropy subgroup $\{\gamma \in D_6 : \gamma \cdot v = v\}$ of a
configuration $v : \mathrm{Fin}\;6 \to E$. -/
def spatialStabilizer {E : Type*} (v : Fin 6 → E) : Subgroup d6PermGroup where
  carrier := {γ : d6PermGroup | permAct (γ : Equiv.Perm (Fin 6)) v = v}
  one_mem' := permAct_one v
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    change permAct ((γ₁ : Equiv.Perm (Fin 6)) * γ₂) v = v
    rw [permAct_mul, h₂, h₁]
  inv_mem' {γ} hγ := by
    change permAct (γ : Equiv.Perm (Fin 6))⁻¹ v = v
    exact (permAct_eq_iff (γ : Equiv.Perm (Fin 6)) _ _).mp (by rw [permAct_permAct_inv, hγ])

theorem spatialStabilizer_def {E : Type*} (v : Fin 6 → E) :
    (spatialStabilizer v : Set d6PermGroup) =
      {γ : d6PermGroup | permAct (γ : Equiv.Perm (Fin 6)) v = v} := by rfl

@[simp]
theorem mem_spatialStabilizer_iff {E : Type*} (v : Fin 6 → E) (γ : d6PermGroup) :
    γ ∈ spatialStabilizer v ↔ permAct (γ : Equiv.Perm (Fin 6)) v = v := Iff.rfl

private noncomputable def clusterRep {E : Type*} (X : ℝ → Fin 6 → E) (i : Fin 6) : Fin 6 := by
  classical
  exact (Finset.univ.filter fun j : Fin 6 ↦ ∀ t : ℝ, X t j = X t i).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun _ ↦ rfl⟩⟩

private lemma clusterRep_eq_iff {E : Type*} (X : ℝ → Fin 6 → E) (i j : Fin 6) :
    clusterRep X i = clusterRep X j ↔ ∀ t : ℝ, X t i = X t j := by
  classical
  have hfilt : ∀ a b : Fin 6, (∀ t : ℝ, X t a = X t b) →
      (Finset.univ.filter fun k : Fin 6 ↦ ∀ t : ℝ, X t k = X t a) =
        (Finset.univ.filter fun k : Fin 6 ↦ ∀ t : ℝ, X t k = X t b) := by
    intro a b hab
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h t ↦ (h t).trans (hab t), fun h t ↦ (h t).trans (hab t).symm⟩
  constructor
  · intro h
    have hi := (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter fun k : Fin 6 ↦ ∀ t : ℝ, X t k = X t i)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun _ ↦ rfl⟩⟩)).2
    have hj := (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter fun k : Fin 6 ↦ ∀ t : ℝ, X t k = X t j)
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun _ ↦ rfl⟩⟩)).2
    intro t
    have h1 := hi t
    change X t (clusterRep X i) = X t i at h1
    rw [h] at h1
    exact h1.symm.trans (hj t)
  · intro hij
    simp only [clusterRep]
    congr 1
    exact hfilt i j hij

/-- For any infinite state space $E$ and any trajectory $X : \mathbb{R} \to \mathrm{Fin}\;6 \to E$,
the spatial symmetry subgroup $K$ is the isotropy subgroup of some configuration
$v_0 : \mathrm{Fin}\;6 \to E$. -/
theorem exists_isotropy_eq_spatialSymmetrySubgroup {E : Type*} [Infinite E] (X : ℝ → Fin 6 → E) :
    ∃ v₀ : Fin 6 → E, spatialSymmetrySubgroup X = spatialStabilizer v₀ := by
  let emb : ℕ ↪ E := Infinite.natEmbedding E
  refine ⟨fun i ↦ emb (clusterRep X i).val, ?_⟩
  ext γ
  rw [mem_spatialSymmetrySubgroup_iff, mem_spatialStabilizer_iff]
  constructor
  · intro h
    ext i
    rw [permAct_apply]
    congr 1
    have hrep := (clusterRep_eq_iff X ((γ : Equiv.Perm (Fin 6))⁻¹ i) i).mpr fun t ↦ by
      simpa only [permAct_apply] using congr_fun (h t) i
    exact congr_arg Fin.val hrep
  · intro h t
    ext i
    have hi := congr_fun h i
    rw [permAct_apply] at hi ⊢
    exact (clusterRep_eq_iff X ((γ : Equiv.Perm (Fin 6))⁻¹ i) i).mp
      (Fin.ext (emb.injective hi)) t

private lemma infinite_euclideanSpace_of_le {m : ℕ} (hm : 1 ≤ m) :
    Infinite (EuclideanSpace ℝ (Fin m)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine Infinite.of_injective
    (fun c : ℝ ↦ (WithLp.equiv 2 (Fin m → ℝ)).symm (fun _ ↦ c)) ?_
  intro c₁ c₂ h
  simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i₀) h

/-- For $E = \mathbb{R}^m$ with $m \ge 2$, the spatial symmetry subgroup $K$ of any trajectory
$X : \mathbb{R} \to \mathrm{Fin}\;6 \to \mathbb{R}^m$ is an isotropy subgroup for the action of
$D_6$ on $\mathrm{Fin}\;6 \to \mathbb{R}^m$. -/
theorem exists_isotropy_eq_spatialSymmetrySubgroup_euclidean {m : ℕ} (hm : 2 ≤ m)
    (X : ℝ → Fin 6 → EuclideanSpace ℝ (Fin m)) :
    ∃ v₀ : Fin 6 → EuclideanSpace ℝ (Fin m),
      spatialSymmetrySubgroup X = spatialStabilizer v₀ :=
  have _ : Infinite (EuclideanSpace ℝ (Fin m)) :=
    infinite_euclideanSpace_of_le (le_trans (by norm_num) hm)
  exists_isotropy_eq_spatialSymmetrySubgroup X

/-- The pure rotation subgroup $\mathbb{Z}_6 = \langle \rho \rangle$ is not an isotropy subgroup
for the permutation action of $D_6$ on `Fin 6 → E` for any type $E$. -/
theorem zpowers_hexRot_not_spatialStabilizer (E : Type*) (v₀ : Fin 6 → E) :
    Subgroup.zpowers hexRotG ≠ spatialStabilizer v₀ := by
  intro heq
  have hrot : hexRotG ∈ spatialStabilizer v₀ := heq ▸ Subgroup.mem_zpowers hexRotG
  have hstep : ∀ i : Fin 6, v₀ (i - 1) = v₀ i := fun i ↦ by
    simpa only [mem_spatialStabilizer_iff, permAct_apply, coe_hexRotG, hexRot_symm_apply] using
      congr_fun hrot i
  have hconst : ∀ i : Fin 6, v₀ i = v₀ 0 := fun i ↦ by
    fin_cases i
    · rfl
    · exact (hstep 1).symm
    · exact ((hstep 2).symm).trans (hstep 1).symm
    · exact (((hstep 3).symm).trans (hstep 2).symm).trans (hstep 1).symm
    · exact ((((hstep 4).symm).trans (hstep 3).symm).trans (hstep 2).symm).trans (hstep 1).symm
    · exact (((((hstep 5).symm).trans (hstep 4).symm).trans (hstep 3).symm).trans
        (hstep 2).symm).trans (hstep 1).symm
  have hrefl : hexReflVertG ∈ Subgroup.zpowers hexRotG := by
    rw [heq, mem_spatialStabilizer_iff]
    ext i
    rw [permAct_apply, hconst _, hconst i]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hrefl
  have hpow := congr_arg dihedralSixEquivD6PermGroup.symm hk
  rw [map_zpow, ← dihedralSixEquivD6PermGroup_r_one, ← dihedralSixEquivD6PermGroup_sr_zero,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, DihedralGroup.r_one_zpow] at hpow
  cases hpow

/-- The pure rotation subgroup $\mathbb{Z}_3 = \langle \rho^2 \rangle$ is not an isotropy subgroup
for the permutation action of $D_6$ on `Fin 6 → E` for any type $E$. -/
theorem zpowers_hexRot_sq_not_spatialStabilizer (E : Type*) (v₀ : Fin 6 → E) :
    Subgroup.zpowers (hexRotG ^ 2) ≠ spatialStabilizer v₀ := by
  intro heq
  have hrot2 : hexRotG ^ 2 ∈ spatialStabilizer v₀ := heq ▸ Subgroup.mem_zpowers (hexRotG ^ 2)
  have hstep : ∀ i : Fin 6, v₀ (i - 2) = v₀ i := fun i ↦ by
    have hact := congr_fun ((mem_spatialStabilizer_iff v₀ (hexRotG ^ 2)).mp hrot2) i
    rw [permAct_apply, Subgroup.coe_pow, coe_hexRotG, ← inv_pow, sq,
      Equiv.Perm.mul_apply, hexRot_symm_apply, hexRot_symm_apply] at hact
    have hsub : i - 1 - 1 = i - 2 := by abel
    rwa [hsub] at hact
  have hrefl : hexReflVertG ∈ Subgroup.zpowers (hexRotG ^ 2) := by
    rw [heq, mem_spatialStabilizer_iff]
    ext i
    rw [permAct_apply, coe_hexReflVertG, hexReflVert_inv, hexReflVert_apply]
    fin_cases i
    · rfl
    · exact ((hstep 3).trans (hstep 5)).symm
    · exact (hstep 4).symm
    · rfl
    · exact hstep 4
    · exact (hstep 3).trans (hstep 5)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hrefl
  have hpow := congr_arg dihedralSixEquivD6PermGroup.symm hk
  rw [map_zpow, map_pow, ← dihedralSixEquivD6PermGroup_r_one, ← dihedralSixEquivD6PermGroup_sr_zero,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    DihedralGroup.r_one_pow, DihedralGroup.r_zpow] at hpow
  cases hpow

/-- The spatial symmetry subgroup $K$ is always a normal subgroup of the spatio-temporal
symmetry subgroup $H$. -/
instance instNormalSpatialSymmetrySubgroupOfSpatioTemporal {E : Type*} (X : ℝ → Fin 6 → E) :
    ((spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X)).Normal := by
  constructor
  rintro ⟨k, hk⟩ hkK ⟨g, θ, hθ⟩
  simp only [Subgroup.mem_subgroupOf, mem_spatialSymmetrySubgroup_iff, Subgroup.coe_mul,
    Subgroup.coe_inv] at hkK ⊢
  intro t
  have h1 : permAct (g : Equiv.Perm (Fin 6))⁻¹ (X t) = X (t + θ) :=
    (permAct_eq_iff (g : Equiv.Perm (Fin 6)) _ _).mp (by
      rw [permAct_permAct_inv]; exact (hθ t).symm)
  rw [permAct_mul, permAct_mul, h1, hkK (t + θ), hθ t]

theorem spatialSymmetrySubgroup_normal_in_spatioTemporal {E : Type*} (X : ℝ → Fin 6 → E) :
    ((spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X)).Normal :=
  inferInstance

theorem spatioTemporalSubgroup_le_normalizer {E : Type*} (X : ℝ → Fin 6 → E) :
    spatioTemporalSubgroup X ≤
      Subgroup.normalizer (spatialSymmetrySubgroup X : Set d6PermGroup) := by
  intro g hg
  rw [Subgroup.mem_set_normalizer_iff]
  intro k
  simp only [SetLike.mem_coe]
  constructor
  · intro hk
    have hconj := (spatialSymmetrySubgroup_normal_in_spatioTemporal X).conj_mem
      ⟨k, spatialSymmetrySubgroup_le_spatioTemporalSubgroup X hk⟩ hk ⟨g, hg⟩
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using hconj
  · intro hk
    have hconj := (spatialSymmetrySubgroup_normal_in_spatioTemporal X).conj_mem
      ⟨g * k * g⁻¹, spatialSymmetrySubgroup_le_spatioTemporalSubgroup X hk⟩ hk ⟨g⁻¹, inv_mem hg⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at hconj
    have hgrp : g⁻¹ * (g * k * g⁻¹) * g = k := by group
    convert hconj using 1
    exact hgrp.symm

/-- Additive subgroup of all temporal periods of $X : \mathbb{R} \to \mathrm{Fin}\;6 \to E$. -/
def periodAddSubgroup {E : Type*} (X : ℝ → Fin 6 → E) : AddSubgroup ℝ where
  carrier := {p : ℝ | Function.Periodic X p}
  zero_mem' t := by rw [add_zero]
  add_mem' {p q} hp hq t := by rw [← add_assoc, hq (t + p), hp t]
  neg_mem' {p} hp t := by
    have h := hp (t + -p)
    have hadd : t + -p + p = t := by abel
    rw [hadd] at h
    exact h.symm

theorem periodAddSubgroup_def {E : Type*} (X : ℝ → Fin 6 → E) :
    (periodAddSubgroup X : Set ℝ) = {p : ℝ | Function.Periodic X p} := by rfl

@[simp]
theorem mem_periodAddSubgroup_iff {E : Type*} (X : ℝ → Fin 6 → E) (p : ℝ) :
    p ∈ periodAddSubgroup X ↔ Function.Periodic X p := Iff.rfl

theorem isClosed_periodAddSubgroup {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) :
    IsClosed (periodAddSubgroup X : Set ℝ) := by
  have heq : (periodAddSubgroup X : Set ℝ) = ⋂ t : ℝ, {p : ℝ | X (t + p) = X t} := by
    ext p; simp [mem_periodAddSubgroup_iff, Function.Periodic]
  rw [heq]
  exact isClosed_iInter fun t ↦
    isClosed_eq (hX.comp (continuous_const.add continuous_id)) continuous_const

/-- Minimal positive period $\inf\{p > 0 : X(t + p) = X(t)\}$ of a trajectory $X$. -/
noncomputable def minimalPeriod {E : Type*} (X : ℝ → Fin 6 → E) : ℝ :=
  sInf {p : ℝ | 0 < p ∧ Function.Periodic X p}

theorem minimalPeriod_def {E : Type*} (X : ℝ → Fin 6 → E) :
    minimalPeriod X = sInf {p : ℝ | 0 < p ∧ Function.Periodic X p} := by rfl

private lemma exists_pos_zmultiples_eq_periodAddSubgroup
    {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ periodAddSubgroup X = AddSubgroup.zmultiples T₀ := by
  have hnd : ¬ Dense (periodAddSubgroup X : Set ℝ) := by
    intro hd
    have huniv : (periodAddSubgroup X : Set ℝ) = Set.univ := by
      rw [← (isClosed_periodAddSubgroup hX).closure_eq, hd.closure_eq]
    obtain ⟨t₁, t₂, ht⟩ := hnc
    have hmem : t₂ - t₁ ∈ periodAddSubgroup X := by
      rw [← SetLike.mem_coe, huniv]; trivial
    exact ht (by simpa only [add_sub_cancel] using (hmem t₁).symm)
  have hcyc : IsAddCyclic (periodAddSubgroup X) :=
    (periodAddSubgroup X).dense_or_isCyclic.resolve_left hnd
  obtain ⟨p₀, hp₀⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp hcyc
  have heq_p₀ : periodAddSubgroup X = AddSubgroup.zmultiples (p₀ : ℝ) := by
    ext x
    constructor
    · intro hx
      have htop : (⟨x, hx⟩ : periodAddSubgroup X) ∈ AddSubgroup.zmultiples p₀ := by
        rw [hp₀]; trivial
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp htop
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, congr_arg Subtype.val hk⟩
    · intro hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      exact zsmul_mem p₀.2 k
  have hp₀_ne : (p₀ : ℝ) ≠ 0 := by
    intro hp0
    have h2pi : 2 * Real.pi ∈ periodAddSubgroup X := hper
    rw [heq_p₀, hp0] at h2pi
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h2pi
    simp only [smul_zero] at hk
    exact Real.two_pi_pos.ne hk
  refine ⟨|(p₀ : ℝ)|, abs_pos.mpr hp₀_ne, ?_⟩
  rcases le_or_gt 0 (p₀ : ℝ) with hpos | hneg
  · rwa [abs_of_nonneg hpos]
  · rwa [abs_of_neg hneg, AddSubgroup.zmultiples_neg]

theorem isLeast_minimalPeriod {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic X p} (minimalPeriod X) := by
  obtain ⟨T₀, hT₀_pos, hT₀_eq⟩ := exists_pos_zmultiples_eq_periodAddSubgroup hX hper hnc
  have hleast : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic X p} T₀ := by
    refine ⟨⟨hT₀_pos, (mem_periodAddSubgroup_iff X T₀).mp
      (hT₀_eq ▸ AddSubgroup.mem_zmultiples T₀)⟩, fun p ⟨hp_pos, hp_per⟩ ↦ ?_⟩
    rw [← mem_periodAddSubgroup_iff, hT₀_eq, AddSubgroup.mem_zmultiples_iff] at hp_per
    obtain ⟨k, hk⟩ := hp_per
    rw [zsmul_eq_mul] at hk
    have hk_pos : (0 : ℤ) < k := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_zero]; nlinarith
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  exact minimalPeriod_def X ▸ hleast.csInf_eq ▸ hleast

theorem minimalPeriod_pos {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) : 0 < minimalPeriod X :=
  (isLeast_minimalPeriod hX hper hnc).1.1

theorem periodic_minimalPeriod {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) : Function.Periodic X (minimalPeriod X) :=
  (isLeast_minimalPeriod hX hper hnc).1.2

theorem periodAddSubgroup_eq_zmultiples_minimalPeriod {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) :
    periodAddSubgroup X = AddSubgroup.zmultiples (minimalPeriod X) := by
  obtain ⟨T₀, hT₀_pos, hT₀_eq⟩ := exists_pos_zmultiples_eq_periodAddSubgroup hX hper hnc
  have hmin := isLeast_minimalPeriod hX hper hnc
  have h1 : minimalPeriod X ≤ T₀ := hmin.2 ⟨hT₀_pos,
    (mem_periodAddSubgroup_iff X T₀).mp (hT₀_eq ▸ AddSubgroup.mem_zmultiples T₀)⟩
  have h2 : T₀ ≤ minimalPeriod X := by
    have hmp := hmin.1.2
    rw [← mem_periodAddSubgroup_iff, hT₀_eq, AddSubgroup.mem_zmultiples_iff] at hmp
    obtain ⟨k, hk⟩ := hmp
    rw [zsmul_eq_mul] at hk
    have hk_pos : (0 : ℤ) < k := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_zero]; nlinarith [hmin.1.1]
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  rw [le_antisymm h1 h2, hT₀_eq]

private lemma phaseShift_addCircle_eq_of_spec {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) {γ : d6PermGroup} {θ₁ θ₂ : ℝ}
    (h₁ : ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X (t + θ₁)) = X t)
    (h₂ : ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X (t + θ₂)) = X t) :
    (θ₁ : AddCircle (minimalPeriod X)) = (θ₂ : AddCircle (minimalPeriod X)) := by
  have hper_diff : θ₁ - θ₂ ∈ periodAddSubgroup X := by
    rw [mem_periodAddSubgroup_iff]
    intro t
    have heq' := permAct_injective (γ : Equiv.Perm (Fin 6)) ((h₁ (t - θ₂)).trans (h₂ (t - θ₂)).symm)
    have harg : t - θ₂ + θ₁ = t + (θ₁ - θ₂) := by ring
    rwa [sub_add_cancel, harg] at heq'
  rw [periodAddSubgroup_eq_zmultiples_minimalPeriod hX hper hnc] at hper_diff
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff (minimalPeriod X)).mpr
    (AddSubgroup.mem_zmultiples_iff.mp hper_diff)

/-- Phase-shift homomorphism $\Theta : H \to \mathbb{R} / T_0 \mathbb{Z}$ associated to a
non-constant continuous $2\pi$-periodic trajectory $X$ with minimal positive period $T_0$. -/
noncomputable def phaseShiftHom {E : Type*} [TopologicalSpace E] [T2Space E]
    (X : ℝ → Fin 6 → E) (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) :
    spatioTemporalSubgroup X →* Multiplicative (AddCircle (minimalPeriod X)) where
  toFun γ := Multiplicative.ofAdd
    (((mem_spatioTemporalSubgroup_iff X γ).mp γ.2).choose : AddCircle (minimalPeriod X))
  map_one' := by
    have hspec :=
      ((mem_spatioTemporalSubgroup_iff X 1).mp (1 : spatioTemporalSubgroup X).2).choose_spec
    have h0 := phaseShift_addCircle_eq_of_spec hX hper hnc hspec
      (fun t ↦ by rw [add_zero]; exact permAct_one (X t))
    change Multiplicative.ofAdd
      (((mem_spatioTemporalSubgroup_iff X 1).mp (1 : spatioTemporalSubgroup X).2).choose :
        AddCircle (minimalPeriod X)) = 1
    rw [h0, AddCircle.coe_zero, ofAdd_zero]
  map_mul' γ₁ γ₂ := by
    have h1 := ((mem_spatioTemporalSubgroup_iff X γ₁).mp γ₁.2).choose_spec
    have h2 := ((mem_spatioTemporalSubgroup_iff X γ₂).mp γ₂.2).choose_spec
    have h12 := ((mem_spatioTemporalSubgroup_iff X (γ₁ * γ₂)).mp (γ₁ * γ₂).2).choose_spec
    have hmul := phaseShift_addCircle_eq_of_spec hX hper hnc h12 fun t ↦ by
      change permAct ((γ₁ : Equiv.Perm (Fin 6)) * γ₂)
        (X (t + (((mem_spatioTemporalSubgroup_iff X γ₁).mp γ₁.2).choose +
          ((mem_spatioTemporalSubgroup_iff X γ₂).mp γ₂.2).choose))) = X t
      rw [permAct_mul, ← add_assoc, h2 _, h1 t]
    change Multiplicative.ofAdd
        (((mem_spatioTemporalSubgroup_iff X (γ₁ * γ₂)).mp (γ₁ * γ₂).2).choose :
          AddCircle (minimalPeriod X)) =
      Multiplicative.ofAdd
        (((mem_spatioTemporalSubgroup_iff X γ₁).mp γ₁.2).choose : AddCircle (minimalPeriod X)) *
      Multiplicative.ofAdd
        (((mem_spatioTemporalSubgroup_iff X γ₂).mp γ₂.2).choose : AddCircle (minimalPeriod X))
    rw [hmul, AddCircle.coe_add, ofAdd_add]

theorem phaseShiftHom_spec {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) {γ : spatioTemporalSubgroup X} {θ : ℝ}
    (hθ : ∀ t : ℝ, permAct (γ : Equiv.Perm (Fin 6)) (X (t + θ)) = X t) :
    phaseShiftHom X hX hper hnc γ = Multiplicative.ofAdd (θ : AddCircle (minimalPeriod X)) := by
  have heq := phaseShift_addCircle_eq_of_spec hX hper hnc
    ((mem_spatioTemporalSubgroup_iff X γ).mp γ.2).choose_spec hθ
  change Multiplicative.ofAdd
    (((mem_spatioTemporalSubgroup_iff X γ).mp γ.2).choose : AddCircle (minimalPeriod X)) = _
  rw [heq]

theorem ker_phaseShiftHom {E : Type*} [TopologicalSpace E] [T2Space E]
    (X : ℝ → Fin 6 → E) (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi))
    (hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂) :
    (phaseShiftHom X hX hper hnc).ker =
      (spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X) := by
  ext γ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_spatialSymmetrySubgroup_iff]
  have hspec := ((mem_spatioTemporalSubgroup_iff X γ).mp γ.2).choose_spec
  rw [phaseShiftHom_spec hX hper hnc hspec]
  have hzero : Multiplicative.ofAdd
      (((mem_spatioTemporalSubgroup_iff X γ).mp γ.2).choose : AddCircle (minimalPeriod X)) = 1 ↔
      (((mem_spatioTemporalSubgroup_iff X γ).mp γ.2).choose : AddCircle (minimalPeriod X)) = 0 :=
    ofAdd_eq_one
  rw [hzero, AddCircle.coe_eq_zero_iff, ← AddSubgroup.mem_zmultiples_iff,
    ← periodAddSubgroup_eq_zmultiples_minimalPeriod hX hper hnc, mem_periodAddSubgroup_iff]
  constructor
  · intro hperθ t; simpa only [hperθ t] using hspec t
  · intro hK t; exact permAct_injective (γ : Equiv.Perm (Fin 6)) ((hspec t).trans (hK t).symm)

private lemma isCyclic_of_injective_addCircle {G : Type*} [Group G] [Finite G] {T₀ : ℝ}
    (ψ : G →* Multiplicative (AddCircle T₀)) (hψ : Function.Injective ψ) : IsCyclic G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  refine isCyclic_of_card_pow_eq_one_le fun n hn ↦ ?_
  have hreg : IsSMulRegular ℝ n := fun x y hxy ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') (by simpa only [nsmul_eq_mul] using hxy)
  have hcard_le : {u : AddCircle T₀ | n • u = 0}.encard ≤ n :=
    AddCircle.card_torsion_le_of_isSMulRegular T₀ n hn.ne' hreg
  let f : {a : G | a ^ n = 1} → {u : AddCircle T₀ | n • u = 0} := fun ⟨a, ha⟩ ↦
    ⟨Multiplicative.toAdd (ψ a), by
      change Multiplicative.toAdd (ψ a ^ n) = 0; rw [← map_pow, ha, map_one, toAdd_one]⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    exact Subtype.ext (hψ (Multiplicative.toAdd.injective (congr_arg Subtype.val hab)))
  have henc := (ENat.card_le_card_of_injective hf_inj).trans hcard_le
  have hset : ({x : G | x ∈ Finset.univ ∧ x ^ n = 1} : Set G) = {a : G | a ^ n = 1} := by
    ext a; simp
  have hfin : (Finset.univ.filter fun a : G ↦ a ^ n = 1).card ≤ n := by
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_filter, hset,
      ← ENat.card_coe_set_eq]
    exact henc
  exact hfin

/-- For any continuous $2\pi$-periodic trajectory $X$ into a Hausdorff space $E$, the quotient
$H / K$ of spatio-temporal symmetries by spatial symmetries is cyclic. -/
theorem isCyclic_spatioTemporal_quot_spatial {E : Type*} [TopologicalSpace E] [T2Space E]
    {X : ℝ → Fin 6 → E} (hX : Continuous X) (hper : Function.Periodic X (2 * Real.pi)) :
    IsCyclic
      ((spatioTemporalSubgroup X) ⧸
        ((spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X))) := by
  by_cases hnc : ∃ t₁ t₂ : ℝ, X t₁ ≠ X t₂
  · let Θ := phaseShiftHom X hX hper hnc
    have hker : Θ.ker = (spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X) :=
      ker_phaseShiftHom X hX hper hnc
    let eKer :
        ((spatioTemporalSubgroup X) ⧸
          ((spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X))) ≃*
        ((spatioTemporalSubgroup X) ⧸ Θ.ker) :=
      QuotientGroup.quotientMulEquivOfEq hker.symm
    let ψ : ((spatioTemporalSubgroup X) ⧸
          ((spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X))) →*
        Multiplicative (AddCircle (minimalPeriod X)) :=
      (QuotientGroup.kerLift Θ).comp eKer.toMonoidHom
    exact isCyclic_of_injective_addCircle ψ
      ((QuotientGroup.kerLift_injective Θ).comp eKer.injective)
  · push Not at hnc
    have htop : (spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨γ, hγ⟩ _
      rw [Subgroup.mem_subgroupOf, mem_spatialSymmetrySubgroup_iff]
      intro t
      obtain ⟨θ, hθ⟩ := hγ
      have ht := hθ t
      rwa [hnc (t + θ) t] at ht
    refine ⟨⟨1, fun q ↦ QuotientGroup.induction_on q fun γ ↦ ⟨(0 : ℤ), ?_⟩⟩⟩
    change (1 : (spatioTemporalSubgroup X) ⧸
        ((spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X))) ^ (0 : ℤ) =
      QuotientGroup.mk γ
    rw [zpow_zero, eq_comm, QuotientGroup.eq_one_iff, htop]
    trivial

/-- Fixed-point subspace $\mathrm{Fix}(K) = \{v : \mathrm{Fin}\;6 \to E \mid \forall \gamma \in
K,\;
\gamma \cdot v = v\}$ for a subgroup $K \le D_6$. -/
def fixedPointSubspace {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Subgroup d6PermGroup) :
    Submodule ℝ (Fin 6 → E) where
  carrier := {v : Fin 6 → E | ∀ γ ∈ K, permAct (γ : Equiv.Perm (Fin 6)) v = v}
  zero_mem' _ _ := by ext i; simp [permAct_apply]
  add_mem' {v w} hv hw γ hγ := by
    ext i
    have hvi := congr_fun (hv γ hγ) i
    have hwi := congr_fun (hw γ hγ) i
    rw [permAct_apply] at hvi hwi ⊢
    rw [Pi.add_apply, Pi.add_apply, hvi, hwi]
  smul_mem' c {v} hv γ hγ := by
    ext i
    have hvi := congr_fun (hv γ hγ) i
    rw [permAct_apply] at hvi ⊢
    rw [Pi.smul_apply, Pi.smul_apply, hvi]

theorem fixedPointSubspace_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Subgroup d6PermGroup) :
    (fixedPointSubspace (E := E) K : Set (Fin 6 → E)) =
      {v : Fin 6 → E | ∀ γ ∈ K, permAct (γ : Equiv.Perm (Fin 6)) v = v} := by rfl

@[simp]
theorem mem_fixedPointSubspace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Subgroup d6PermGroup) (v : Fin 6 → E) :
    v ∈ fixedPointSubspace (E := E) K ↔ ∀ γ ∈ K, permAct (γ : Equiv.Perm (Fin 6)) v = v :=
  Iff.rfl

/-- Linear isomorphism identifying `Papers.arxiv_2609_08619.fixedPointSubspace K` with functions
on the
$K$-orbits of `Fin 6`. -/
noncomputable def fixedPointSubspaceEquivOrbits {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Subgroup d6PermGroup) :
    fixedPointSubspace (E := E) K ≃ₗ[ℝ] (Quotient (MulAction.orbitRel K (Fin 6)) → E) where
  toFun v := Quotient.lift (fun i ↦ v.1 i) fun i j hij ↦ by
    obtain ⟨γ, rfl⟩ := hij
    have hact := congr_fun (v.2 γ⁻¹.1 γ⁻¹.2) j
    change v.1 (((γ : d6PermGroup) : Equiv.Perm (Fin 6))⁻¹⁻¹ j) = v.1 j at hact
    rw [inv_inv] at hact
    exact hact
  invFun f := ⟨fun i ↦ f (Quotient.mk (MulAction.orbitRel K (Fin 6)) i), fun γ hγ ↦ by
    ext i
    rw [permAct_apply]
    congr 1
    exact Quotient.sound ⟨⟨γ⁻¹, inv_mem hγ⟩, rfl⟩⟩
  left_inv _ := by ext i; rfl
  right_inv f := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
  map_add' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
  map_smul' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

theorem finrank_fixedPointSubspace_real (K : Subgroup d6PermGroup) :
    Module.finrank ℝ (fixedPointSubspace (E := ℝ) K) =
      Nat.card (Quotient (MulAction.orbitRel K (Fin 6))) := by
  classical
  rw [(fixedPointSubspaceEquivOrbits K).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

theorem finrank_fixedPointSubspace_euclidean (K : Subgroup d6PermGroup) (m : ℕ) :
    Module.finrank ℝ (fixedPointSubspace (E := EuclideanSpace ℝ (Fin m)) K) =
      Nat.card (Quotient (MulAction.orbitRel K (Fin 6))) * m := by
  classical
  rw [(fixedPointSubspaceEquivOrbits K).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_congr rfl (fun _ _ ↦ finrank_euclideanSpace_fin), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- **Source Erratum 5 (Appendix C Lemma 1c Euclidean vs. permutation fixed-point dimension)**:
In $(\mathbb{R}^m)^6$, $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^m)^6}(K) =
|\mathrm{Fin}\;6 / K| \cdot m$. Consequently:
1. for every $m \ge 3$ and every subgroup $K \le D_6$,
   $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^m)^6}(K) \neq 2$;
2. for $m = 2$, any trajectory $X : \mathbb{R} \to \mathrm{Fin}\;6 \to \mathbb{R}^2$ has
   $\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^2)^6}(K(X)) = 2$ if and only if
   $K(X) = \top$ ($D_6$, hence $H(X) = K(X) = \top$), excluding every proper 2-orbit isotropy
   subgroup. -/
theorem erratum5_euclidean_finrank_eq_two_forces_top :
    (∀ {m : ℕ}, 3 ≤ m → ∀ K : Subgroup d6PermGroup,
      Module.finrank ℝ (fixedPointSubspace (E := EuclideanSpace ℝ (Fin m)) K) ≠ 2) ∧
    (∀ X : ℝ → Fin 6 → EuclideanSpace ℝ (Fin 2),
      Module.finrank ℝ
        (fixedPointSubspace (E := EuclideanSpace ℝ (Fin 2)) (spatialSymmetrySubgroup X)) = 2 ↔
        spatialSymmetrySubgroup X = ⊤) := by
  refine ⟨fun {m} hm K hdim ↦ ?_, fun X ↦ ?_⟩
  · rw [finrank_fixedPointSubspace_euclidean] at hdim
    have hpos : 0 < Nat.card (Quotient (MulAction.orbitRel K (Fin 6))) := Nat.card_pos
    nlinarith
  · rw [finrank_fixedPointSubspace_euclidean]
    constructor
    · intro hdim
      have hpos :
          0 < Nat.card (Quotient (MulAction.orbitRel (spatialSymmetrySubgroup X) (Fin 6))) :=
        Nat.card_pos
      have horb :
          Nat.card (Quotient (MulAction.orbitRel (spatialSymmetrySubgroup X) (Fin 6))) = 1 :=
        by omega
      have hsub :
          Subsingleton (Quotient (MulAction.orbitRel (spatialSymmetrySubgroup X) (Fin 6))) :=
        Finite.card_le_one_iff_subsingleton.mp horb.le
      rw [eq_top_iff]
      intro γ _
      rw [mem_spatialSymmetrySubgroup_iff]
      intro t; funext i; rw [permAct_apply]
      obtain ⟨δ, hδ⟩ := Quotient.exact (Subsingleton.elim
        (Quotient.mk (MulAction.orbitRel (spatialSymmetrySubgroup X) (Fin 6))
          ((γ : Equiv.Perm (Fin 6))⁻¹ i))
        (Quotient.mk (MulAction.orbitRel (spatialSymmetrySubgroup X) (Fin 6)) i))
      have hδ' : (δ : Equiv.Perm (Fin 6)) i = (γ : Equiv.Perm (Fin 6))⁻¹ i := hδ
      have hact := congr_fun ((mem_spatialSymmetrySubgroup_iff X δ⁻¹).mp (inv_mem δ.2) t) i
      simpa only [permAct_apply, Subgroup.coe_inv, inv_inv, hδ'] using hact
    · intro htop
      rw [htop]
      have hsub : Subsingleton (Quotient (MulAction.orbitRel (⊤ : Subgroup d6PermGroup) (Fin 6))) :=
        ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun i j ↦ Quotient.sound (by
          have hpow : (hexRot ^ (i - j).val) j = i := by
            rw [hexRot_pow_apply]
            have hof : Fin.ofNat 6 (i - j).val = i - j := by fin_cases i <;> fin_cases j <;> rfl
            rw [hof, add_sub_cancel]
          exact ⟨⟨hexRotG ^ (i - j).val, Subgroup.mem_top _⟩, hpow⟩)⟩
      have horb : Nat.card (Quotient (MulAction.orbitRel (⊤ : Subgroup d6PermGroup) (Fin 6))) = 1 :=
        le_antisymm (Finite.card_le_one_iff_subsingleton.mpr hsub) Nat.card_pos
      rw [horb, one_mul]

private lemma six_le_orbits_mul_card (K : Subgroup d6PermGroup) :
    6 ≤ Nat.card (Quotient (MulAction.orbitRel K (Fin 6))) * Nat.card K := by
  classical
  have hsum : Fintype.card (Fin 6) =
      ∑ q : Quotient (MulAction.orbitRel K (Fin 6)),
        Fintype.card {i : Fin 6 // Quotient.mk (MulAction.orbitRel K (Fin 6)) i = q} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv _).symm
  have hle_fib : ∀ q : Quotient (MulAction.orbitRel K (Fin 6)),
      Fintype.card {i : Fin 6 // Quotient.mk (MulAction.orbitRel K (Fin 6)) i = q} ≤
        Nat.card K := fun q ↦ Quotient.inductionOn q fun i₀ ↦ by
    have hrel : ∀ i : {i : Fin 6 // Quotient.mk (MulAction.orbitRel K (Fin 6)) i =
          Quotient.mk (MulAction.orbitRel K (Fin 6)) i₀}, ∃ γ : K, γ • i₀ = i.1 := fun ⟨i, hi⟩ ↦ by
      obtain ⟨γ, hγ⟩ := Quotient.exact hi
      exact ⟨γ, hγ⟩
    let f : {i : Fin 6 // Quotient.mk (MulAction.orbitRel K (Fin 6)) i =
        Quotient.mk (MulAction.orbitRel K (Fin 6)) i₀} → K := fun i ↦ (hrel i).choose
    have hf_inj : Function.Injective f := fun i j hij ↦ Subtype.ext (by
      dsimp only [f] at hij
      rw [← (hrel i).choose_spec, ← (hrel j).choose_spec, hij])
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf_inj
  calc
    6 = Fintype.card (Fin 6) := (Fintype.card_fin 6).symm
    _ = ∑ q : Quotient (MulAction.orbitRel K (Fin 6)),
          Fintype.card {i : Fin 6 // Quotient.mk (MulAction.orbitRel K (Fin 6)) i = q} := hsum
    _ ≤ ∑ _q : Quotient (MulAction.orbitRel K (Fin 6)), Nat.card K :=
          Finset.sum_le_sum fun q _ ↦ hle_fib q
    _ = Nat.card (Quotient (MulAction.orbitRel K (Fin 6))) * Nat.card K := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          simp_rw [Nat.card_eq_fintype_card]

private lemma not_normal_of_card_eq_four {K : Subgroup d6PermGroup} (h4 : Nat.card K = 4) :
    Subgroup.normalizer (K : Set d6PermGroup) ≠ ⊤ := by
  intro hNtop
  have hNorm : K.Normal := ⟨fun n hn g ↦ ((Subgroup.mem_set_normalizer_iff).mp
    (hNtop ▸ Subgroup.mem_top g) n).mp hn⟩
  have hcardQ : Nat.card (d6PermGroup ⧸ K) = 3 := by
    have hidx : K.index = 3 := by
      have hmul := Subgroup.card_mul_index K
      rw [h4, card_d6PermGroup] at hmul
      omega
    rwa [← Subgroup.index_eq_card]
  have hfinQ : Fintype (d6PermGroup ⧸ K) := Fintype.ofFinite _
  have hq3 : ∀ q : d6PermGroup ⧸ K, q ^ 3 = 1 := fun q ↦ by
    rw [← hcardQ, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hmem_of_sq : ∀ g : d6PermGroup, g ^ 2 = 1 → g ∈ K := fun g hg2 ↦ by
    have hq2 : (QuotientGroup.mk g : d6PermGroup ⧸ K) ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow, hg2, QuotientGroup.mk_one]
    have hq1 : (QuotientGroup.mk g : d6PermGroup ⧸ K) = 1 := by
      calc
        (QuotientGroup.mk g : d6PermGroup ⧸ K)
            = (QuotientGroup.mk g : d6PermGroup ⧸ K) ^ 3 *
                ((QuotientGroup.mk g : d6PermGroup ⧸ K) ^ 2)⁻¹ := by group
        _ = 1 := by rw [hq3 _, hq2, inv_one, mul_one]
    exact (QuotientGroup.eq_one_iff g).mp hq1
  have hVert : hexReflVertG ∈ K := hmem_of_sq hexReflVertG (Subtype.ext hexReflVert_sq)
  have hEdge : hexReflEdgeG ∈ K := hmem_of_sq hexReflEdgeG (Subtype.ext hexReflEdge_sq)
  have hRot : hexRotG ∈ K := by
    have hmul : hexReflEdgeG * hexReflVertG = hexRotG := by
      ext : 1; rw [Subgroup.coe_mul, coe_hexReflEdgeG, coe_hexReflVertG, coe_hexRotG,
        hexReflEdge_eq_hexRot_mul_hexReflVert, mul_assoc, ← sq, hexReflVert_sq, mul_one]
    rw [← hmul]
    exact mul_mem hEdge hVert
  have hord : orderOf (⟨hexRotG, hRot⟩ : K) = 6 :=
    (orderOf_injective K.subtype Subtype.val_injective (⟨hexRotG, hRot⟩ : K)).symm.trans
      orderOf_hexRotG
  have hdvd : orderOf (⟨hexRotG, hRot⟩ : K) ∣ Nat.card K :=
    orderOf_dvd_natCard (x := (⟨hexRotG, hRot⟩ : K))
  rw [hord] at hdvd
  omega

/-- Orbit-rank fixed-point dimension dichotomy: for any isotropy subgroup $K \le D_6$ having $2$
node orbits ($\dim_{\mathbb{R}} \mathrm{Fix}_{\mathbb{R}}(K) = 2$), every subgroup $H$ with
$K \le H \le N(K)$ satisfies $H = K$ or $H = N(K)$. -/
theorem subgroup_eq_self_or_normalizer_of_isotropy_of_finrank_eq_two
    {E : Type*} {v₀ : Fin 6 → E} {K H : Subgroup d6PermGroup}
    (hiso : K = spatialStabilizer v₀)
    (hdim : Module.finrank ℝ (fixedPointSubspace (E := ℝ) K) = 2)
    (hKH : K ≤ H) (hHN : H ≤ Subgroup.normalizer (K : Set d6PermGroup)) :
    H = K ∨ H = Subgroup.normalizer (K : Set d6PermGroup) := by
  classical
  rw [finrank_fixedPointSubspace_real] at hdim
  have hdvd : Nat.card K ∣ 12 := card_d6PermGroup ▸ Subgroup.card_subgroup_dvd_card K
  have hcard_ge_3 : 3 ≤ Nat.card K := by
    have h6 := six_le_orbits_mul_card K
    rw [hdim] at h6
    omega
  have hnot_12 : Nat.card K ≠ 12 := by
    intro h12
    have htop : K = ⊤ := Subgroup.eq_top_of_card_eq K (h12.trans card_d6PermGroup.symm)
    have hsub : Subsingleton (Quotient (MulAction.orbitRel K (Fin 6))) := ⟨fun q₁ q₂ ↦
      Quotient.inductionOn₂ q₁ q₂ fun i j ↦ Quotient.sound (by
        have hpow : (hexRot ^ (i - j).val) j = i := by
          rw [hexRot_pow_apply]
          have hof : Fin.ofNat 6 (i - j).val = i - j := by fin_cases i <;> fin_cases j <;> rfl
          rw [hof, add_sub_cancel]
        exact ⟨⟨hexRotG ^ (i - j).val, htop ▸ Subgroup.mem_top _⟩, hpow⟩)⟩
    have h1 : Nat.card (Quotient (MulAction.orbitRel K (Fin 6))) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  have hnot_3 : Nat.card K ≠ 3 := by
    intro h3
    have : Fintype K := Fintype.ofFinite K
    have hpow3 : ∀ x : K, x ^ 3 = 1 := fun x ↦ by
      rw [← h3, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hle_z : K ≤ Subgroup.zpowers (hexRotG ^ 2) := fun x hx ↦ by
      have hx3 : (dihedralSixEquivD6PermGroup.symm x) ^ 3 = 1 := by
        rw [← map_pow, show x ^ 3 = 1 from congr_arg Subtype.val (hpow3 ⟨x, hx⟩), map_one]
      have hdec : ∀ g : DihedralGroup 6, g ^ 3 = 1 → g = .r 0 ∨ g = .r 2 ∨ g = .r 4 := by decide
      rcases hdec _ hx3 with h0 | h2 | h4
      · have hx1 : x = 1 := dihedralSixEquivD6PermGroup.symm.injective (h0.trans (map_one _).symm)
        rw [hx1]; exact one_mem _
      · have hx2 : x = hexRotG ^ 2 := dihedralSixEquivD6PermGroup.symm.injective (by
          rw [h2, map_pow, ← dihedralSixEquivD6PermGroup_r_one, MulEquiv.symm_apply_apply,
            DihedralGroup.r_one_pow]; rfl)
        rw [hx2]; exact Subgroup.mem_zpowers _
      · have hx4 : x = (hexRotG ^ 2) ^ 2 := dihedralSixEquivD6PermGroup.symm.injective (by
          rw [h4, map_pow, map_pow, ← dihedralSixEquivD6PermGroup_r_one, MulEquiv.symm_apply_apply,
            DihedralGroup.r_one_pow]; decide)
        rw [hx4]; exact pow_mem (Subgroup.mem_zpowers _) 2
    have hcard_z : Nat.card (Subgroup.zpowers (hexRotG ^ 2)) = 3 := by
      rw [Nat.card_zpowers, ← dihedralSixEquivD6PermGroup_r_one, ← map_pow,
        dihedralSixEquivD6PermGroup.orderOf_eq, DihedralGroup.r_one_pow, DihedralGroup.orderOf_r]
      decide
    have heq_z : Subgroup.zpowers (hexRotG ^ 2) = K :=
      (Subgroup.eq_of_le_of_card_ge hle_z (by rw [h3, hcard_z])).symm
    exact zpowers_hexRot_sq_not_spatialStabilizer E v₀ (heq_z.trans hiso)
  have hdiv12 : Nat.card K ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) :=
    (show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide) ▸
      Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv12
  have h4_or_6 : Nat.card K = 4 ∨ Nat.card K = 6 := by
    rcases hdiv12 with h | h | h | h | h | h <;> omega
  rcases h4_or_6 with h4 | h6
  · let N := Subgroup.normalizer (K : Set d6PermGroup)
    have hKN : K ≤ N := Subgroup.le_normalizer
    have hdvdN : Nat.card N ∣ 12 := card_d6PermGroup ▸ Subgroup.card_subgroup_dvd_card N
    have h4dvdN : Nat.card K ∣ Nat.card N := Subgroup.card_dvd_of_le hKN
    rw [h4] at h4dvdN
    have hdivN : Nat.card N ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) :=
      (show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide) ▸
        Nat.mem_divisors.mpr ⟨hdvdN, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdivN
    have hN4 : Nat.card N = 4 := by
      rcases hdivN with h | h | h | h | h | h
      all_goals try omega
      exfalso
      exact not_normal_of_card_eq_four h4
        (Subgroup.eq_top_of_card_eq N (h.trans card_d6PermGroup.symm))
    have hKeN : K = N := Subgroup.eq_of_le_of_card_ge hKN (by rw [h4, hN4])
    left
    exact le_antisymm (hKeN ▸ hHN) hKH
  · let N := Subgroup.normalizer (K : Set d6PermGroup)
    have h6dvdH : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hKH
    rw [h6] at h6dvdH
    have hHdvdN : Nat.card H ∣ Nat.card N := Subgroup.card_dvd_of_le hHN
    have hNdvd12 : Nat.card N ∣ 12 := card_d6PermGroup ▸ Subgroup.card_subgroup_dvd_card N
    have hdivH : Nat.card H ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) :=
      (show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide) ▸
        Nat.mem_divisors.mpr ⟨hHdvdN.trans hNdvd12, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdivH
    have hH_cases : Nat.card H = 6 ∨ Nat.card H = 12 := by
      rcases hdivH with h | h | h | h | h | h <;> omega
    rcases hH_cases with hH6 | hH12
    · left; exact (Subgroup.eq_of_le_of_card_ge hKH (by rw [h6, hH6])).symm
    · right
      have hN12 : Nat.card N = 12 := by
        have hle12 : Nat.card N ≤ 12 := Nat.le_of_dvd (by norm_num) hNdvd12
        have hge12 : 12 ≤ Nat.card N := hH12 ▸ Nat.le_of_dvd Nat.card_pos hHdvdN
        omega
      exact Subgroup.eq_of_le_of_card_ge hHN (by rw [hH12, hN12])

/-- **Lemma 1(c) (trajectory orbit-rank dichotomy)**: for any infinite state space $E$ (including
$\mathbb{R}^m$ for $m \ge 1$) and any trajectory $X : \mathbb{R} \to \mathrm{Fin}\;6 \to E$ whose
spatial symmetry subgroup $K(X)$ has $2$ node orbits ($\dim_{\mathbb{R}} \mathrm{Fix}_{\mathbb{R}}
(K(X)) = 2$), the spatio-temporal symmetry subgroup $H(X)$ satisfies $H(X) = K(X)$ or
$H(X) = N_{D_6}(K(X))$. -/
theorem spatioTemporal_eq_self_or_normalizer_of_orbit_finrank_eq_two
    {E : Type*} [Infinite E] {X : ℝ → Fin 6 → E}
    (hdim : Module.finrank ℝ (fixedPointSubspace (E := ℝ) (spatialSymmetrySubgroup X)) = 2) :
    spatioTemporalSubgroup X = spatialSymmetrySubgroup X ∨
      spatioTemporalSubgroup X =
        Subgroup.normalizer (spatialSymmetrySubgroup X : Set d6PermGroup) := by
  obtain ⟨v₀, hv₀⟩ := exists_isotropy_eq_spatialSymmetrySubgroup X
  exact subgroup_eq_self_or_normalizer_of_isotropy_of_finrank_eq_two hv₀ hdim
    (spatialSymmetrySubgroup_le_spatioTemporalSubgroup X)
    (spatioTemporalSubgroup_le_normalizer X)

/-- **Lemma 1(c) (Euclidean fixed-point dimension dichotomy)**: for $m \ge 1$ and any trajectory
$X : \mathbb{R} \to \mathrm{Fin}\;6 \to \mathbb{R}^m$ satisfying
$\dim_{\mathbb{R}} \mathrm{Fix}_{(\mathbb{R}^m)^6}(K(X)) = 2m$, either $H(X) = K(X)$ or
$H(X) = N_{D_6}(K(X))$. -/
theorem spatioTemporal_eq_self_or_normalizer_of_finrank_euclidean_eq_two_mul
    {m : ℕ} (hm : 1 ≤ m) {X : ℝ → Fin 6 → EuclideanSpace ℝ (Fin m)}
    (hdim : Module.finrank ℝ
      (fixedPointSubspace (E := EuclideanSpace ℝ (Fin m)) (spatialSymmetrySubgroup X)) =
        2 * m) :
    spatioTemporalSubgroup X = spatialSymmetrySubgroup X ∨
      spatioTemporalSubgroup X =
        Subgroup.normalizer (spatialSymmetrySubgroup X : Set d6PermGroup) := by
  have hinf : Infinite (EuclideanSpace ℝ (Fin m)) := infinite_euclideanSpace_of_le hm
  rw [finrank_fixedPointSubspace_euclidean] at hdim
  have horb : Module.finrank ℝ (fixedPointSubspace (E := ℝ) (spatialSymmetrySubgroup X)) = 2 := by
    rw [finrank_fixedPointSubspace_real]; exact Nat.eq_of_mul_eq_mul_right hm hdim
  exact @spatioTemporal_eq_self_or_normalizer_of_orbit_finrank_eq_two _ hinf X horb

end SpatioTemporalSymmetry

end Papers.arxiv_2609_08619
