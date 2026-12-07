module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25349.Defs
public import Papers.arxiv_2608_25349.SL2Dynamics
public import Papers.arxiv_2608_25349.LatticeGrid

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Auxiliary Cusp-Entry Strategy and Diophantine Approximation Estimates

Formalization of Subsection 4.2 (`\label{subsec:auxiliary}`) of Mumtaz Hussain and David Simmons,
*Well and badly approximable sets, and rapid winning* (`arXiv:2608.25349`):

- **Negation invariance**: `IsPrimitiveLatticeVec.neg` and `wedgeSep_neg`.
- **Uniform primitive vector with positive wedge separation**: denominator window bounds
  `auxDenomLow` ($c_1(\delta)$), `auxDenomHigh` ($D(\delta)$), wedge separation lower bound
  `auxWedgeSepBound` ($\kappa(\delta, \delta') = \delta' / (2 D(\delta))$), Diophantine constant
  `auxApproxConst` ($C(\delta) = 3 D(\delta)^2$), predicate `IsAuxVector`, existence theorem
  `exists_auxiliary_vector_bounds`, selector `auxVector`, horocycle shift `auxShift`, and Alice's
  auxiliary move `auxAliceMove`.
- **Auxiliary cusp-entry step**: legality (`isLegalAliceStep_aux`), denominator-window Diophantine
  approximation (`aux_approx_of_mem`), continuous-time inhomogeneous avoidance
  (`aux_continuous_avoidance`), post-step homogeneous/inhomogeneous state bounds
  (`aux_next_state`), combined theorem `lemma_auxiliary_cusp` (`\label{lem:auxiliary-cusp}`), and
  sharpness counterexample `not_auxiliary_cusp_uniform_hom_corridor`.
- **Denominator-window approximation**: `lemma_auxiliary_Psi` (`\label{lem:auxiliary-Psi}`).

## Main declarations

- `IsPrimitiveLatticeVec.neg`, `wedgeSep_neg`
- `auxDenomLow`, `auxDenomHigh`, `auxWedgeSepBound`, `auxApproxConst`, `IsAuxVector`,
  `exists_auxiliary_vector_bounds`, `auxVector`, `auxVector_spec`, `auxShift`, `auxAliceMove`
- `isLegalAliceStep_aux`, `aux_approx_of_mem`, `aux_continuous_avoidance`, `aux_next_state`,
  `lemma_auxiliary_cusp`, `norm_diagFlow_horocycle_auxShift`,
  `not_auxiliary_cusp_uniform_hom_corridor`
- `lemma_auxiliary_Psi`

## Source correspondence

- Subsection 4.2 (`\label{subsec:auxiliary}`, `arXiv:2608.25349`): Lemma 4.4
  (`\label{lem:auxiliary-cusp}`) and Lemma 4.5 (`\label{lem:auxiliary-Psi}`).

## Formalization notes

- Lemma 6 (`\label{lem:auxiliary-cusp}`, homogeneous corridor parameter): the statement writes
  that the resulting homogeneous trajectory enters $\mathcal{K}_\theta$ with
  $\theta = \theta(\delta)$ depending only on $\delta$, whereas the proof's own computation shows
  $\|g_{t(\alpha)} u_{a_1/a_2 + \alpha} a\|_\infty = \sqrt{\alpha}\,|a_2| \to 0$ as
  $\alpha \to 0^+$ (`norm_diagFlow_horocycle_auxShift`). Hence no fixed $\theta > 0$ independent of
  $\alpha$ can hold uniformly across $\alpha \in (0, 1/4)$ even on
  $\Lambda_0 = \mathbb{Z}^2 \in \mathcal{K}_\delta$ (`not_auxiliary_cusp_uniform_hom_corridor`).
  The sharp post-step homogeneous bound proved in `aux_next_state` and `lemma_auxiliary_cusp` is
  $\mathcal{K}_{\delta \sqrt{\beta \alpha} / 2}$ (which still feeds into default recovery from
  arbitrary $\mathcal{K}_\theta$ with $\theta > 0$), while the inhomogeneous avoidance threshold
  $\kappa(\delta, \delta') \sqrt{\beta} / (4 D(\delta))$ remains independent of $\alpha$.
-/

public section

open Filter Metric Set Topology
open scoped MatrixGroups Pointwise

namespace Papers.arxiv_2608_25349

/-! ### Negation Invariance for Primitivity and Wedge Separation -/

section NegationHelpers

/-- Negation preserves primitive lattice vectors. -/
theorem IsPrimitiveLatticeVec.neg {Λ : UnimodularLattice2} {a : Fin 2 → ℝ}
    (ha : IsPrimitiveLatticeVec Λ a) : IsPrimitiveLatticeVec Λ (-a) := by
  obtain ⟨g, z, rfl, hcop, hza⟩ := (IsPrimitiveLatticeVec_def Λ a).mp ha
  refine (IsPrimitiveLatticeVec_def (QuotientGroup.mk g) (-a)).mpr ⟨g, -z, rfl, ?_, ?_⟩
  · simpa only [Pi.neg_apply, Int.natAbs_neg] using hcop
  · have hcast : (fun i ↦ (((-z) i : ℤ) : ℝ)) = -(fun i ↦ (z i : ℝ)) := by ext i; simp
    rw [hcast, Matrix.mulVec_neg, hza]

/-- Negating the reference vector leaves `wedgeSep` unchanged. -/
theorem wedgeSep_neg (a : Fin 2 → ℝ) (H : UnimodularGrid) :
    wedgeSep (-a) H = wedgeSep a H := by
  have hneg : ∀ b : Fin 2 → ℝ, |wedge2 (-a) b| = |wedge2 a b| := fun b ↦ by
    have hw : wedge2 (-a) b = -wedge2 a b := by
      rw [wedge2_def, wedge2_def]; simp only [Pi.neg_apply]; ring
    rw [hw, abs_neg]
  exact le_antisymm
    (le_wedgeSep fun b hb ↦ by simpa only [hneg b] using wedgeSep_le_abs_wedge2 (-a) hb)
    (le_wedgeSep fun b hb ↦ by simpa only [← hneg b] using wedgeSep_le_abs_wedge2 a hb)

end NegationHelpers

/-! ### Uniform Primitive Vector with Positive Wedge Separation -/

section AuxiliaryVector

/-- Lower denominator-window constant $c_1(\delta) = \min(c_0, 2 / C_0)$ extracted from the
lattice minimum theorem for $\delta > 0$, defaulted to $1$ for $\delta \le 0$. -/
noncomputable def auxDenomLow (δ : ℝ) : ℝ :=
  @dite ℝ (0 < δ) (Classical.dec (0 < δ))
    (fun hδ ↦
      min (lemma_lattice_minimum hδ).choose
        (2 / (lemma_lattice_minimum hδ).choose_spec.choose))
    (fun _ ↦ 1)

/-- Definitional equality unfolding `auxDenomLow`. -/
theorem auxDenomLow_def (δ : ℝ) :
    auxDenomLow δ =
      @dite ℝ (0 < δ) (Classical.dec (0 < δ))
        (fun hδ ↦
          min (lemma_lattice_minimum hδ).choose
            (2 / (lemma_lattice_minimum hδ).choose_spec.choose))
        (fun _ ↦ 1) := by
  rfl

/-- Upper denominator-window constant $D(\delta) = 2 / c_0 + C_0$ extracted from the lattice
minimum theorem for $\delta > 0$, defaulted to $2$ for $\delta \le 0$. -/
noncomputable def auxDenomHigh (δ : ℝ) : ℝ :=
  @dite ℝ (0 < δ) (Classical.dec (0 < δ))
    (fun hδ ↦
      2 / (lemma_lattice_minimum hδ).choose + (lemma_lattice_minimum hδ).choose_spec.choose)
    (fun _ ↦ 2)

/-- Definitional equality unfolding `auxDenomHigh`. -/
theorem auxDenomHigh_def (δ : ℝ) :
    auxDenomHigh δ =
      @dite ℝ (0 < δ) (Classical.dec (0 < δ))
        (fun hδ ↦
          2 / (lemma_lattice_minimum hδ).choose + (lemma_lattice_minimum hδ).choose_spec.choose)
        (fun _ ↦ 2) := by
  rfl

/-- Positivity of `auxDenomLow δ` for $\delta > 0$. -/
theorem auxDenomLow_pos {δ : ℝ} (hδ : 0 < δ) : 0 < auxDenomLow δ := by
  rw [auxDenomLow_def, dite_eq_left hδ]
  have hspec := (lemma_lattice_minimum hδ).choose_spec.choose_spec
  exact lt_min hspec.1 (div_pos two_pos (hspec.1.trans hspec.2.1))

/-- Strict ordering `auxDenomLow δ < auxDenomHigh δ` for $\delta > 0$. -/
theorem auxDenomLow_lt_auxDenomHigh {δ : ℝ} (hδ : 0 < δ) :
    auxDenomLow δ < auxDenomHigh δ := by
  rw [auxDenomLow_def, auxDenomHigh_def, dite_eq_left hδ, dite_eq_left hδ]
  have hspec := (lemma_lattice_minimum hδ).choose_spec.choose_spec
  have hpos : 0 < 2 / (lemma_lattice_minimum hδ).choose := div_pos two_pos hspec.1
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hspec.2.1])

/-- Positivity of `auxDenomHigh δ` for $\delta > 0$. -/
theorem auxDenomHigh_pos {δ : ℝ} (hδ : 0 < δ) : 0 < auxDenomHigh δ :=
  (auxDenomLow_pos hδ).trans (auxDenomLow_lt_auxDenomHigh hδ)

/-- Uniform wedge-separation lower bound $\kappa(\delta, \delta') = \delta' / (2 D(\delta))$. -/
noncomputable def auxWedgeSepBound (δ δ' : ℝ) : ℝ :=
  δ' / (2 * auxDenomHigh δ)

/-- Definitional equality unfolding `auxWedgeSepBound`. -/
theorem auxWedgeSepBound_def (δ δ' : ℝ) :
    auxWedgeSepBound δ δ' = δ' / (2 * auxDenomHigh δ) := by
  rfl

/-- Positivity of `auxWedgeSepBound δ δ'` for $\delta, \delta' > 0$. -/
theorem auxWedgeSepBound_pos {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    0 < auxWedgeSepBound δ δ' :=
  div_pos hδ' (mul_pos two_pos (auxDenomHigh_pos hδ))

/-- Diophantine approximation constant $C(\delta) = 3 D(\delta)^2$ for the auxiliary step. -/
noncomputable def auxApproxConst (δ : ℝ) : ℝ :=
  3 * (auxDenomHigh δ) ^ 2

/-- Definitional equality unfolding `auxApproxConst`. -/
theorem auxApproxConst_def (δ : ℝ) :
    auxApproxConst δ = 3 * (auxDenomHigh δ) ^ 2 := by
  rfl

/-- Positivity of `auxApproxConst δ` for $\delta > 0$. -/
theorem auxApproxConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < auxApproxConst δ := by
  rw [auxApproxConst_def]; have := auxDenomHigh_pos hδ; positivity

/-- Predicate specifying an admissible auxiliary primitive vector $a \in \pi(H)$ with positive
second coordinate in $[c_1(\delta), D(\delta)]$, cone slope $|a_0 / a_1| \le 1/2$, and wedge
separation $\Delta_a(H) \ge \kappa(\delta, \delta')$. -/
def IsAuxVector (δ δ' : ℝ) (H : UnimodularGrid) (a : Fin 2 → ℝ) : Prop :=
  IsPrimitiveLatticeVec (gridProj H) a ∧
    auxDenomLow δ ≤ a 1 ∧ a 1 ≤ auxDenomHigh δ ∧
    |a 0 / a 1| ≤ 1 / 2 ∧ auxWedgeSepBound δ δ' ≤ wedgeSep a H

/-- Definitional equality unfolding `IsAuxVector`. -/
theorem IsAuxVector_def (δ δ' : ℝ) (H : UnimodularGrid) (a : Fin 2 → ℝ) :
    IsAuxVector δ δ' H a ↔
      IsPrimitiveLatticeVec (gridProj H) a ∧
        auxDenomLow δ ≤ a 1 ∧ a 1 ≤ auxDenomHigh δ ∧
        |a 0 / a 1| ≤ 1 / 2 ∧ auxWedgeSepBound δ δ' ≤ wedgeSep a H := by
  rfl

/-- Unfolding equivalence for `IsAuxVector`. -/
@[simp, grind =]
theorem isAuxVector_iff {δ δ' : ℝ} {H : UnimodularGrid} {a : Fin 2 → ℝ} :
    IsAuxVector δ δ' H a ↔
      IsPrimitiveLatticeVec (gridProj H) a ∧
        auxDenomLow δ ≤ a 1 ∧ a 1 ≤ auxDenomHigh δ ∧
        |a 0 / a 1| ≤ 1 / 2 ∧ auxWedgeSepBound δ δ' ≤ wedgeSep a H := by
  rfl

private lemma norm_eq_abs_snd_of_cone {v : Fin 2 → ℝ} (hv1 : v 1 ≠ 0) (hrat : |v 0 / v 1| ≤ 1 / 2) :
    ‖v‖ = |v 1| := by
  have hv1_pos : 0 < |v 1| := abs_pos.mpr hv1
  rw [abs_div, div_le_iff₀ hv1_pos] at hrat
  rw [norm_eq_max_abs, max_eq_right (by linarith)]

private lemma exists_companion_basis_vec {Λ : UnimodularLattice2} {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) {v : Fin 2 → ℝ}
    (hv_prim : IsPrimitiveLatticeVec Λ v) (hv1_lo : c₀ ≤ |v 1|) (hv1_hi : |v 1| ≤ C₀)
    (hv_rat : |v 0 / v 1| ≤ 1 / 2) :
    ∃ b : Fin 2 → ℝ,
      IsPrimitiveLatticeVec Λ b ∧ wedge2 v b = 1 ∧
      min c₀ (2 / C₀) ≤ |b 1| ∧ |b 1| ≤ 2 / c₀ + C₀ ∧ |b 0 / b 1| ≤ 1 / 2 := by
  obtain ⟨w, hw_mem, hvw, _⟩ := hv_prim.exists_unimodular_basis
  have hC₀ : 0 < C₀ := hc₀.trans hc₀C₀
  have hv1_pos : 0 < |v 1| := lt_of_lt_of_le hc₀ hv1_lo
  have hv1_ne : v 1 ≠ 0 := abs_pos.mp hv1_pos
  have hv1_sq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1_ne
  have hbuild : ∀ (N : ℤ),
      let b : Fin 2 → ℝ := w + (N : ℝ) • v
      2 ≤ |b 1 * v 1| → |b 1 * v 1| ≤ 2 + v 1 ^ 2 → |v 0 / v 1 - 1 / (b 1 * v 1)| ≤ 1 / 2 →
      IsPrimitiveLatticeVec Λ b ∧ wedge2 v b = 1 ∧
        min c₀ (2 / C₀) ≤ |b 1| ∧ |b 1| ≤ 2 / c₀ + C₀ ∧ |b 0 / b 1| ≤ 1 / 2 := by
    intro N b hlo hhi hcone
    have hb_mem : memLattice Λ b := memLattice_add hw_mem (memLattice_zsmul N hv_prim.memLattice)
    have hvb : wedge2 v b = 1 := by
      dsimp only [b]; rw [wedge2_add_right, wedge2_smul_right, wedge2_self, hvw, mul_zero, add_zero]
    have hb_prim : IsPrimitiveLatticeVec Λ b :=
      isPrimitiveLatticeVec_of_wedge2_eq_one hv_prim.memLattice hb_mem hvb
    have hprod_eq : |b 1 * v 1| = |b 1| * |v 1| := abs_mul _ _
    have hb1_lo : 2 / C₀ ≤ |b 1| := by
      rw [div_le_iff₀ hC₀]
      linarith [mul_le_mul_of_nonneg_left hv1_hi (abs_nonneg (b 1)), hprod_eq]
    have hb1_hi : |b 1| ≤ 2 / c₀ + C₀ := by
      have h1 : |b 1| ≤ 2 / |v 1| + |v 1| := le_of_mul_le_mul_right (by
        rw [add_mul, div_mul_cancel₀ _ hv1_pos.ne', ← sq, sq_abs]; linarith [hprod_eq]) hv1_pos
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hc₀ hv1_lo]
    have hb1_ne : b 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (div_pos two_pos hC₀) hb1_lo)
    have hrat_eq : b 0 / b 1 = v 0 / v 1 - 1 / (b 1 * v 1) := by
      have hdet : v 0 * b 1 - v 1 * b 0 = 1 := (wedge2_def v b) ▸ hvb
      field_simp [hb1_ne, hv1_ne]; linarith
    exact ⟨hb_prim, hvb, (min_le_right _ _).trans hb1_lo, hb1_hi, hrat_eq ▸ hcone⟩
  by_cases hsign : 0 ≤ v 0 / v 1
  · let N : ℤ := ⌈(2 - w 1 * v 1) / (v 1 ^ 2)⌉
    let b : Fin 2 → ℝ := w + (N : ℝ) • v
    have hb1v1 : b 1 * v 1 = w 1 * v 1 + (N : ℝ) * v 1 ^ 2 := by
      simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hprod_lo : 2 ≤ b 1 * v 1 := by
      linarith [(div_le_iff₀ hv1_sq).mp (Int.le_ceil ((2 - w 1 * v 1) / (v 1 ^ 2)))]
    have hprod_hi : b 1 * v 1 < 2 + v 1 ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((2 - w 1 * v 1) / (v 1 ^ 2))) hv1_sq
      rw [add_mul, div_mul_cancel₀ _ hv1_sq.ne', one_mul] at h1; linarith
    have hinv_pos : 0 < 1 / (b 1 * v 1) := div_pos one_pos (by linarith)
    have hinv_le : 1 / (b 1 * v 1) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one two_pos hprod_lo
    refine ⟨b, hbuild N ?_ ?_ (abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hv_rat).2]⟩)⟩
    · rw [abs_of_pos (by linarith : 0 < b 1 * v 1)]; exact hprod_lo
    · rw [abs_of_pos (by linarith : 0 < b 1 * v 1)]; exact hprod_hi.le
  · push Not at hsign
    let N : ℤ := ⌊(-2 - w 1 * v 1) / (v 1 ^ 2)⌋
    let b : Fin 2 → ℝ := w + (N : ℝ) • v
    have hb1v1 : b 1 * v 1 = w 1 * v 1 + (N : ℝ) * v 1 ^ 2 := by
      simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hprod_hi : b 1 * v 1 ≤ -2 := by
      linarith [(le_div_iff₀ hv1_sq).mp (Int.floor_le ((-2 - w 1 * v 1) / (v 1 ^ 2)))]
    have hprod_lo : -(2 + v 1 ^ 2) < b 1 * v 1 := by
      have h1 :=
        mul_lt_mul_of_pos_right (Int.sub_one_lt_floor ((-2 - w 1 * v 1) / (v 1 ^ 2))) hv1_sq
      rw [sub_mul, div_mul_cancel₀ _ hv1_sq.ne', one_mul] at h1; linarith
    have hinv_pos : 0 < -(1 / (b 1 * v 1)) := by
      rw [show -(1 / (b 1 * v 1)) = 1 / (-(b 1 * v 1)) by ring]; exact div_pos one_pos (by linarith)
    have hinv_le : -(1 / (b 1 * v 1)) ≤ 1 / 2 := by
      rw [show -(1 / (b 1 * v 1)) = 1 / (-(b 1 * v 1)) by ring]
      exact div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
    refine ⟨b, hbuild N ?_ ?_ (abs_le.mpr ⟨by linarith [(abs_le.mp hv_rat).1], by linarith⟩)⟩
    · rw [abs_of_neg (by linarith : b 1 * v 1 < 0)]; linarith
    · rw [abs_of_neg (by linarith : b 1 * v 1 < 0)]; linarith

/-- Existence of an admissible auxiliary primitive vector `IsAuxVector δ δ' H a` for every
unimodular grid $H \in \pi^{-1}(\mathcal{K}_\delta) \cap \mathcal{F}_{\delta'}$. -/
theorem exists_isAuxVector {δ δ' : ℝ} (hδ : 0 < δ)
    {H : UnimodularGrid} (hK : gridProj H ∈ InHomCompact δ) (hF : H ∈ InGridAvoidance δ') :
    ∃ a : Fin 2 → ℝ, IsAuxVector δ δ' H a := by
  let c₀ := (lemma_lattice_minimum hδ).choose
  let C₀ := (lemma_lattice_minimum hδ).choose_spec.choose
  have hspec := (lemma_lattice_minimum hδ).choose_spec.choose_spec
  have hc₀ : 0 < c₀ := hspec.1
  have hc₁_eq : auxDenomLow δ = min c₀ (2 / C₀) := by rw [auxDenomLow_def, dite_eq_left hδ]
  have hD_eq : auxDenomHigh δ = 2 / c₀ + C₀ := by rw [auxDenomHigh_def, dite_eq_left hδ]
  have hD_pos : 0 < auxDenomHigh δ := auxDenomHigh_pos hδ
  obtain ⟨v, hv_prim, hv1_lo, hv1_hi, hv_rat⟩ := hspec.2.2 (gridProj H) hK
  obtain ⟨b, hb_prim, hvb, hb1_lo, hb1_hi, hb_rat⟩ :=
    exists_companion_basis_vec hc₀ hspec.2.1 hv_prim hv1_lo hv1_hi hv_rat
  have hv1_ne : v 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc₀ hv1_lo)
  have hb1_ne : b 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (hc₁_eq ▸ auxDenomLow_pos hδ) hb1_lo)
  have hv_norm : ‖v‖ ≤ auxDenomHigh δ := by
    rw [norm_eq_abs_snd_of_cone hv1_ne hv_rat, hD_eq]; linarith [div_pos two_pos hc₀]
  have hb_norm : ‖b‖ ≤ auxDenomHigh δ := by
    rw [norm_eq_abs_snd_of_cone hb1_ne hb_rat, hD_eq]; exact hb1_hi
  obtain ⟨s, t, _, _, hr_mem, _, hsep_v, hsep_b⟩ :=
    exists_grid_basis_coords hv_prim.memLattice hb_prim.memLattice hvb
  have hnorm_r : δ' ≤ ‖s • v + t • b‖ := mem_inGridAvoidance_iff.mp hF _ hr_mem
  have htri : ‖s • v + t • b‖ ≤ 2 * auxDenomHigh δ * max |s| |t| := by
    have h1 : ‖s • v + t • b‖ ≤ |s| * ‖v‖ + |t| * ‖b‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
    have h2 := mul_le_mul (le_max_left |s| |t|) hv_norm (norm_nonneg v)
      (le_max_of_le_left (abs_nonneg s))
    have h3 := mul_le_mul (le_max_right |s| |t|) hb_norm (norm_nonneg b)
      (le_max_of_le_left (abs_nonneg s))
    linarith
  have hmax_ge : auxWedgeSepBound δ δ' ≤ max (wedgeSep b H) (wedgeSep v H) := by
    rw [auxWedgeSepBound_def, hsep_b, hsep_v, div_le_iff₀ (mul_pos two_pos hD_pos)]; linarith
  have hfinish : ∀ a₀ : Fin 2 → ℝ,
      IsPrimitiveLatticeVec (gridProj H) a₀ → auxDenomLow δ ≤ |a₀ 1| → |a₀ 1| ≤ auxDenomHigh δ →
      |a₀ 0 / a₀ 1| ≤ 1 / 2 → auxWedgeSepBound δ δ' ≤ wedgeSep a₀ H →
      ∃ a : Fin 2 → ℝ, IsAuxVector δ δ' H a := by
    intro a₀ ha₀_prim ha₀_lo ha₀_hi ha₀_rat ha₀_sep
    by_cases hpos : 0 < a₀ 1
    · exact ⟨a₀, ha₀_prim, by rwa [abs_of_pos hpos] at ha₀_lo,
        by rwa [abs_of_pos hpos] at ha₀_hi, ha₀_rat, ha₀_sep⟩
    · push Not at hpos
      have hneg : a₀ 1 < 0 := lt_of_le_of_ne hpos fun h0 ↦ by
        rw [h0, abs_zero] at ha₀_lo; linarith [auxDenomLow_pos hδ]
      exact ⟨-a₀, ha₀_prim.neg, by simpa only [Pi.neg_apply, abs_of_neg hneg] using ha₀_lo,
        by simpa only [Pi.neg_apply, abs_of_neg hneg] using ha₀_hi,
        by simpa only [Pi.neg_apply, neg_div_neg_eq] using ha₀_rat, by rwa [wedgeSep_neg]⟩
  by_cases hcmp : wedgeSep b H ≤ wedgeSep v H
  · exact hfinish v hv_prim (hc₁_eq ▸ (min_le_left _ _).trans hv1_lo)
      (by rw [hD_eq]; linarith [div_pos two_pos hc₀]) hv_rat (by rwa [max_eq_right hcmp] at hmax_ge)
  · push Not at hcmp
    exact hfinish b hb_prim (hc₁_eq ▸ hb1_lo) (hD_eq ▸ hb1_hi)
      hb_rat (by rwa [max_eq_left hcmp.le] at hmax_ge)

/-- Uniform bounds on the auxiliary primitive vector: for every $\delta, \delta' > 0$, there exist
constants $0 < c_1 < D$ and $\kappa > 0$ such that every unimodular grid
$H \in \pi^{-1}(\mathcal{K}_\delta) \cap \mathcal{F}_{\delta'}$ admits a primitive lattice vector
$a \in \pi(H)$ with $c_1 \le a_1 \le D$, $|a_0 / a_1| \le 1/2$, and $\Delta_a(H) \ge \kappa$. -/
theorem exists_auxiliary_vector_bounds {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ c₁ D κ : ℝ, 0 < c₁ ∧ c₁ < D ∧ 0 < κ ∧
      ∀ H : UnimodularGrid, gridProj H ∈ InHomCompact δ → H ∈ InGridAvoidance δ' →
        ∃ a : Fin 2 → ℝ, IsPrimitiveLatticeVec (gridProj H) a ∧
          c₁ ≤ a 1 ∧ a 1 ≤ D ∧ |a 0 / a 1| ≤ 1 / 2 ∧ κ ≤ wedgeSep a H :=
  ⟨auxDenomLow δ, auxDenomHigh δ, auxWedgeSepBound δ δ',
    auxDenomLow_pos hδ, auxDenomLow_lt_auxDenomHigh hδ, auxWedgeSepBound_pos hδ hδ',
    fun _ hK hF ↦ exists_isAuxVector hδ hK hF⟩

/-- Selected auxiliary primitive vector $a(H) \in \pi(H)$ satisfying `IsAuxVector δ δ' H`,
defaulting to `vec2 0 1` outside the locus where such a vector exists. -/
noncomputable def auxVector (δ δ' : ℝ) (H : UnimodularGrid) : Fin 2 → ℝ :=
  @dite (Fin 2 → ℝ) (∃ a : Fin 2 → ℝ, IsAuxVector δ δ' H a)
    (Classical.dec (∃ a : Fin 2 → ℝ, IsAuxVector δ δ' H a))
    (fun h ↦ h.choose)
    (fun _ ↦ vec2 0 1)

/-- Definitional equality unfolding `auxVector`. -/
theorem auxVector_def (δ δ' : ℝ) (H : UnimodularGrid) :
    auxVector δ δ' H =
      @dite (Fin 2 → ℝ) (∃ a : Fin 2 → ℝ, IsAuxVector δ δ' H a)
        (Classical.dec (∃ a : Fin 2 → ℝ, IsAuxVector δ δ' H a))
        (fun h ↦ h.choose)
        (fun _ ↦ vec2 0 1) := by
  rfl

/-- Specification of `auxVector δ δ' H` whenever
$H \in \pi^{-1}(\mathcal{K}_\delta) \cap \mathcal{F}_{\delta'}$. -/
theorem auxVector_spec {δ δ' : ℝ} (hδ : 0 < δ)
    {H : UnimodularGrid} (hK : gridProj H ∈ InHomCompact δ) (hF : H ∈ InGridAvoidance δ') :
    IsAuxVector δ δ' H (auxVector δ δ' H) := by
  have hex : ∃ a : Fin 2 → ℝ, IsAuxVector δ δ' H a := exists_isAuxVector hδ hK hF
  rw [auxVector_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Auxiliary horocycle shift $z = a_0 / a_1 + \alpha_{\mathrm{bob}}$ attached to `auxVector`. -/
noncomputable def auxShift (δ δ' : ℝ) (H : UnimodularGrid) (α_bob : ℝ) : ℝ :=
  (auxVector δ δ' H) 0 / (auxVector δ δ' H) 1 + α_bob

/-- Definitional equality unfolding `auxShift`. -/
theorem auxShift_def (δ δ' : ℝ) (H : UnimodularGrid) (α_bob : ℝ) :
    auxShift δ δ' H α_bob = (auxVector δ δ' H) 0 / (auxVector δ δ' H) 1 + α_bob := by
  rfl

/-- Alice's auxiliary move responding to Bob's move `bm` with inhomogeneous shift parameter
$\gamma$: the ball $B(x_0 + \rho z, \alpha_{\mathrm{bob}} \rho)$ where
$z = \mathrm{auxShift}(\delta, \delta', H, \alpha_{\mathrm{bob}})$. -/
noncomputable def auxAliceMove (δ δ' γ : ℝ) (bm : BobMove ℝ) : AliceMove ℝ :=
  ⟨⟨bm.center + bm.radius * auxShift δ δ' (ballInhomState γ bm.center bm.radius) bm.alpha,
    bm.alpha * bm.radius⟩⟩

/-- Definitional equality unfolding `auxAliceMove`. -/
theorem auxAliceMove_def (δ δ' γ : ℝ) (bm : BobMove ℝ) :
    auxAliceMove δ δ' γ bm =
      ⟨⟨bm.center + bm.radius * auxShift δ δ' (ballInhomState γ bm.center bm.radius) bm.alpha,
        bm.alpha * bm.radius⟩⟩ := by
  rfl

/-- Center of `auxAliceMove δ δ' γ bm`. -/
@[simp]
theorem auxAliceMove_center (δ δ' γ : ℝ) (bm : BobMove ℝ) :
    (auxAliceMove δ δ' γ bm).center =
      bm.center + bm.radius * auxShift δ δ' (ballInhomState γ bm.center bm.radius) bm.alpha := by
  rfl

/-- Radius of `auxAliceMove δ δ' γ bm`. -/
@[simp]
theorem auxAliceMove_radius (δ δ' γ : ℝ) (bm : BobMove ℝ) :
    (auxAliceMove δ δ' γ bm).radius = bm.alpha * bm.radius := by
  rfl

end AuxiliaryVector

/-! ### Legality, Cusp Entry, Continuous Avoidance, and Sharpness -/

section AuxiliaryCusp

private lemma exp_ballFlowTime_eq_inv_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (ballFlowTime ρ) = (Real.sqrt ρ)⁻¹ := by
  rw [exp_ballFlowTime hρ, Real.rpow_neg hρ.le, Real.sqrt_eq_rpow]

private lemma exp_neg_ballFlowTime_eq_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-ballFlowTime ρ) = Real.sqrt ρ := by
  rw [exp_neg_ballFlowTime hρ, Real.sqrt_eq_rpow]

private lemma ballFlowTime_anti {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    ballFlowTime r₂ ≤ ballFlowTime r₁ := by
  rw [ballFlowTime_def, ballFlowTime_def]
  linarith [Real.log_le_log hr₁ hle]

private lemma closedBall_radius_le_of_subset {x₁ r₁ x₂ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hsub : Metric.closedBall x₁ r₁ ⊆ Metric.closedBall x₂ r₂) : r₁ ≤ r₂ := by
  have hpos : x₁ + r₁ ∈ Metric.closedBall x₂ r₂ := hsub (by
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr₁])
  have hneg : x₁ - r₁ ∈ Metric.closedBall x₂ r₂ := hsub (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr₁])
  rw [Metric.mem_closedBall, Real.dist_eq] at hpos hneg
  have htri : 2 * r₁ ≤ |(x₁ + r₁ - x₂) - (x₁ - r₁ - x₂)| := by
    rw [show (x₁ + r₁ - x₂) - (x₁ - r₁ - x₂) = 2 * r₁ by ring, abs_of_pos (by linarith)]
  linarith [abs_sub (x₁ + r₁ - x₂) (x₁ - r₁ - x₂)]

private lemma diagFlow_inhomGrid_eq_transition {γ x₀ ρ x t : ℝ} (hρ : 0 < ρ) :
    diagFlow t • inhomGrid x γ =
      (diagFlow (t - ballFlowTime ρ) * horocycle ((x - x₀) / ρ)) •
        ballInhomState γ x₀ ρ := by
  rw [ballInhomState_def, inhomGrid_def, inhomGrid_def, smul_mkGrid, smul_mkGrid, smul_mkGrid]
  have hmat := game_transition_matrix (ballFlowTime ρ) (t - ballFlowTime ρ) x₀ ((x - x₀) / ρ)
  rw [exp_neg_two_mul_ballFlowTime hρ, add_sub_cancel, mul_div_cancel₀ _ hρ.ne',
    add_sub_cancel] at hmat
  rw [hmat]

private lemma diagFlow_homLattice_eq_transition {x₀ ρ x t : ℝ} (hρ : 0 < ρ) :
    diagFlow t • homLattice x =
      (diagFlow (t - ballFlowTime ρ) * horocycle ((x - x₀) / ρ)) •
        ballHomState x₀ ρ := by
  rw [ballHomState_def, homLattice_def, homLattice_def]
  have hmat := game_transition_matrix (ballFlowTime ρ) (t - ballFlowTime ρ) x₀ ((x - x₀) / ρ)
  rw [exp_neg_two_mul_ballFlowTime hρ, add_sub_cancel, mul_div_cancel₀ _ hρ.ne',
    add_sub_cancel] at hmat
  change QuotientGroup.mk (diagFlow t * horocycle x) =
    QuotientGroup.mk
      ((diagFlow (t - ballFlowTime ρ) * horocycle ((x - x₀) / ρ)) *
        (diagFlow (ballFlowTime ρ) * horocycle x₀))
  rw [hmat]

private lemma aux_dist_to_rational_le {δ δ' γ : ℝ} {bm : BobMove ℝ} {x : ℝ}
    (hρ : 0 < bm.radius) (hα0 : 0 < bm.alpha) (hx : x ∈ (auxAliceMove δ δ' γ bm).toSet) :
    let a := auxVector δ δ' (ballInhomState γ bm.center bm.radius)
    |x - (bm.center + bm.radius * (a 0 / a 1))| ≤ 2 * bm.alpha * bm.radius := by
  intro a
  rw [AliceMove.mem_toSet_iff, auxAliceMove_center, auxAliceMove_radius, auxShift_def,
    Real.dist_eq] at hx
  have hrew : x - (bm.center + bm.radius * (a 0 / a 1)) =
      (x - (bm.center + bm.radius * (a 0 / a 1 + bm.alpha))) + bm.alpha * bm.radius := by ring
  calc |x - (bm.center + bm.radius * (a 0 / a 1))|
      ≤ |x - (bm.center + bm.radius * (a 0 / a 1 + bm.alpha))| + |bm.alpha * bm.radius| := by
        rw [hrew]; exact abs_add_le _ _
    _ ≤ bm.alpha * bm.radius + bm.alpha * bm.radius := by
        rw [abs_of_pos (mul_pos hα0 hρ)]; linarith
    _ = 2 * bm.alpha * bm.radius := by ring

private lemma aux_first_coord_le {δ δ' β γ : ℝ} (hδ : 0 < δ) (hβ0 : 0 < β)
    {bm : BobMove ℝ} (hρ : 0 < bm.radius) (hα0 : 0 < bm.alpha)
    (hK : ballHomState bm.center bm.radius ∈ InHomCompact δ)
    (hF : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance δ')
    {x u : ℝ} (hx : x ∈ (auxAliceMove δ δ' γ bm).toSet) (hu_le : u ≤ ballFlowTime (β * bm.alpha)) :
    let a := auxVector δ δ' (ballInhomState γ bm.center bm.radius)
    |Real.exp u * (a 0 - ((x - bm.center) / bm.radius) * a 1)| ≤
      (2 * auxDenomHigh δ / Real.sqrt β) * Real.sqrt bm.alpha := by
  intro a
  have ha : IsAuxVector δ δ' (ballInhomState γ bm.center bm.radius) a :=
    auxVector_spec hδ (by rwa [gridProj_ballInhomState]) hF
  have ha1_pos : 0 < a 1 := lt_of_lt_of_le (auxDenomLow_pos hδ) ha.2.1
  have hsqrt_β_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt_α_pos : 0 < Real.sqrt bm.alpha := Real.sqrt_pos.mpr hα0
  have hexp_u_le : Real.exp u ≤ (Real.sqrt β * Real.sqrt bm.alpha)⁻¹ := by
    calc Real.exp u ≤ Real.exp (ballFlowTime (β * bm.alpha)) := Real.exp_le_exp.mpr hu_le
      _ = (Real.sqrt (β * bm.alpha))⁻¹ := exp_ballFlowTime_eq_inv_sqrt (mul_pos hβ0 hα0)
      _ = (Real.sqrt β * Real.sqrt bm.alpha)⁻¹ := by rw [Real.sqrt_mul hβ0.le]
  have hdiff_le : |a 0 - ((x - bm.center) / bm.radius) * a 1| ≤ 2 * bm.alpha * a 1 := by
    have hdist := aux_dist_to_rational_le (δ := δ) (δ' := δ') (γ := γ) hρ hα0 hx
    have hz_diff : |(x - bm.center) / bm.radius - a 0 / a 1| ≤ 2 * bm.alpha := by
      have hrew : (x - bm.center) / bm.radius - a 0 / a 1 =
          (x - (bm.center + bm.radius * (a 0 / a 1))) / bm.radius := by
        field_simp [hρ.ne']; ring
      rw [hrew, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]; exact hdist
    have hrew2 : a 0 - ((x - bm.center) / bm.radius) * a 1 =
        -((x - bm.center) / bm.radius - a 0 / a 1) * a 1 := by field_simp [ha1_pos.ne']; ring
    rw [hrew2, abs_mul, abs_neg, abs_of_pos ha1_pos]
    exact mul_le_mul_of_nonneg_right hz_diff ha1_pos.le
  rw [abs_mul, abs_of_pos (Real.exp_pos u)]
  have h1 := mul_le_mul hexp_u_le hdiff_le (abs_nonneg _) (by positivity)
  have h2 : (Real.sqrt β * Real.sqrt bm.alpha)⁻¹ * (2 * bm.alpha * a 1) =
      (2 * a 1 / Real.sqrt β) * Real.sqrt bm.alpha := by
    have hsq : Real.sqrt bm.alpha ^ 2 = bm.alpha := Real.sq_sqrt hα0.le
    field_simp [hsqrt_β_pos.ne', hsqrt_α_pos.ne']; nlinarith [hsq]
  have h3 : 2 * a 1 / Real.sqrt β ≤ 2 * auxDenomHigh δ / Real.sqrt β :=
    div_le_div_of_nonneg_right (by linarith [ha.2.2.1]) hsqrt_β_pos.le
  nlinarith

/-- Legality of Alice's auxiliary move `auxAliceMove δ δ' γ bm` whenever $0 < \alpha < 1/4$ and
the current ball state lies in $\pi^{-1}(\mathcal{K}_\delta) \cap \mathcal{F}_{\delta'}$. -/
theorem isLegalAliceStep_aux {δ δ' γ : ℝ} (hδ : 0 < δ) {bm : BobMove ℝ}
    (hρ : 0 < bm.radius) (hα0 : 0 < bm.alpha) (hα4 : bm.alpha < 1 / 4)
    (hK : ballHomState bm.center bm.radius ∈ InHomCompact δ)
    (hF : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance δ') :
    IsLegalAliceStep bm (auxAliceMove δ δ' γ bm) := by
  have ha := auxVector_spec hδ (by rwa [gridProj_ballInhomState]) hF
  refine isLegalAliceStep_iff.mpr ⟨?_, le_rfl, mul_pos hα0 hρ⟩
  rw [AliceMove.toSet_def, BobMove.toSet_def, RapidBall.toSet_def, RapidBall.toSet_def]
  change Metric.closedBall (auxAliceMove δ δ' γ bm).center (auxAliceMove δ δ' γ bm).radius ⊆
      Metric.closedBall bm.center bm.radius
  rw [auxAliceMove_center, auxAliceMove_radius, closedBall_shift_subset_iff hρ hα0, auxShift_def]
  have h1 : |(auxVector δ δ' (ballInhomState γ bm.center bm.radius)) 0 /
      (auxVector δ δ' (ballInhomState γ bm.center bm.radius)) 1 + bm.alpha| ≤
      1 / 2 + bm.alpha :=
    (abs_add_le _ _).trans (by rw [abs_of_pos hα0]; linarith [ha.2.2.2.1])
  linarith

private lemma auxVector_ball_spec {δ δ' γ : ℝ} (hδ : 0 < δ) {bm : BobMove ℝ}
    (hK : ballHomState bm.center bm.radius ∈ InHomCompact δ)
    (hF : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance δ') :
    let H := ballInhomState γ bm.center bm.radius
    IsAuxVector δ δ' H (auxVector δ δ' H) ∧ 0 < (auxVector δ δ' H) 1 := by
  have ha := auxVector_spec hδ (by rwa [gridProj_ballInhomState]) hF
  exact ⟨ha, lt_of_lt_of_le (auxDenomLow_pos hδ) ha.2.1⟩

/-- Denominator-window Diophantine approximation on Alice's auxiliary ball: there exists
$q \in \mathbb{N}_{\ge 1}$ with $c_1(\delta) \rho^{-1/2} \le q \le D(\delta) \rho^{-1/2}$ such
that every $x$ in `auxAliceMove δ δ' γ bm` satisfies
$\|q x\|_{\mathbb{Z}} \le 2 D(\delta)^2 q^{-1} \alpha_{\mathrm{bob}}$. -/
theorem aux_approx_of_mem {δ δ' γ : ℝ} (hδ : 0 < δ) {bm : BobMove ℝ}
    (hρ : 0 < bm.radius) (hα0 : 0 < bm.alpha)
    (hK : ballHomState bm.center bm.radius ∈ InHomCompact δ)
    (hF : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance δ') :
    ∃ q : ℕ, 1 ≤ q ∧
      auxDenomLow δ * bm.radius ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ auxDenomHigh δ * bm.radius ^ (-(1 / 2 : ℝ)) ∧
      ∀ x ∈ (auxAliceMove δ δ' γ bm).toSet,
        Real.distInt ((q : ℝ) * x) ≤ (2 * (auxDenomHigh δ) ^ 2) * (q : ℝ)⁻¹ * bm.alpha := by
  obtain ⟨ha, ha1_pos⟩ := auxVector_ball_spec hδ hK hF
  set a := auxVector δ δ' (ballInhomState γ bm.center bm.radius)
  have hmem : memLattice (diagFlow (ballFlowTime bm.radius) • homLattice bm.center) a := by
    have hm := ha.1.memLattice; rwa [gridProj_ballInhomState, ballHomState_def] at hm
  rw [memLattice_smul_iff_inv, memLattice_homLattice_iff] at hmem
  obtain ⟨p, qInt, hpq⟩ := hmem
  have ha_eq : a = vec2
      (Real.exp (ballFlowTime bm.radius) * ((p : ℝ) - (qInt : ℝ) * bm.center))
      (Real.exp (-ballFlowTime bm.radius) * (qInt : ℝ)) := by
    have hmul := congrArg (diagFlow (ballFlowTime bm.radius)).1.mulVec hpq
    rw [sl2_mulVec_inv, diagFlow_mulVec, vec2_zero, vec2_one] at hmul; exact hmul.symm
  have ha0_eq : a 0 = Real.exp (ballFlowTime bm.radius) * ((p : ℝ) - (qInt : ℝ) * bm.center) := by
    rw [ha_eq, vec2_zero]
  have ha1_eq : a 1 = Real.exp (-ballFlowTime bm.radius) * (qInt : ℝ) := by
    rw [ha_eq, vec2_one]
  have hqInt_pos_real : (0 : ℝ) < (qInt : ℝ) := by
    nlinarith [Real.exp_pos (-ballFlowTime bm.radius), ha1_eq, ha1_pos]
  have hqInt_pos : 0 < qInt := Int.cast_pos.mp hqInt_pos_real
  let q : ℕ := qInt.toNat
  have hq_cast_int : (q : ℤ) = qInt := Int.toNat_of_nonneg hqInt_pos.le
  have hq_cast : (q : ℝ) = (qInt : ℝ) := by exact_mod_cast hq_cast_int
  have hq_ge1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_mul : Real.exp (ballFlowTime bm.radius) * Real.exp (-ballFlowTime bm.radius) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hq_eq : (q : ℝ) = a 1 * bm.radius ^ (-(1 / 2 : ℝ)) := by
    rw [← exp_ballFlowTime hρ, ha1_eq, ← hq_cast]
    linear_combination (q : ℝ) * hexp_mul.symm
  have hQ_pos : 0 < bm.radius ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hρ _
  refine ⟨q, hq_ge1, hq_eq ▸ mul_le_mul_of_nonneg_right ha.2.1 hQ_pos.le,
    hq_eq ▸ mul_le_mul_of_nonneg_right ha.2.2.1 hQ_pos.le, fun x hx ↦ ?_⟩
  have hdist := aux_dist_to_rational_le (δ := δ) (δ' := δ') (γ := γ) hρ hα0 hx
  have hexp2 : Real.exp (ballFlowTime bm.radius) ^ 2 * bm.radius = 1 := by
    rw [exp_ballFlowTime_eq_inv_sqrt hρ, inv_pow, Real.sq_sqrt hρ.le, inv_mul_cancel₀ hρ.ne']
  have hq_sq_r : (q : ℝ) ^ 2 * bm.radius = a 1 ^ 2 := by
    rw [hq_eq, ← exp_ballFlowTime hρ, mul_pow, mul_assoc, hexp2, mul_one]
  have hrat_id : (q : ℝ) * bm.radius * (a 0 / a 1) = (p : ℝ) - (q : ℝ) * bm.center := by
    have hprod : (q : ℝ) * bm.radius * Real.exp (ballFlowTime bm.radius) = a 1 := by
      rw [hq_eq, ← exp_ballFlowTime hρ]; linear_combination a 1 * hexp2
    rw [mul_div_assoc', div_eq_iff ha1_pos.ne', ha0_eq, ← hq_cast]
    linear_combination ((p : ℝ) - (q : ℝ) * bm.center) * hprod
  have hqx : (q : ℝ) * x - (p : ℝ) = (q : ℝ) * (x - (bm.center + bm.radius * (a 0 / a 1))) := by
    linarith
  have hqr_eq : (q : ℝ) * bm.radius = a 1 ^ 2 * (q : ℝ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hq_pos.ne']; linear_combination hq_sq_r
  calc Real.distInt ((q : ℝ) * x)
      ≤ |(q : ℝ) * x - (p : ℝ)| := Real.distInt_le_abs_sub_int ((q : ℝ) * x) p
    _ = (q : ℝ) * |x - (bm.center + bm.radius * (a 0 / a 1))| := by
        rw [hqx, abs_mul, abs_of_pos hq_pos]
    _ ≤ (q : ℝ) * (2 * bm.alpha * bm.radius) := mul_le_mul_of_nonneg_left hdist hq_pos.le
    _ = 2 * a 1 ^ 2 * (q : ℝ)⁻¹ * bm.alpha := by
        rw [show (q : ℝ) * (2 * bm.alpha * bm.radius) = 2 * ((q : ℝ) * bm.radius) * bm.alpha
            by ring, hqr_eq]; ring
    _ ≤ (2 * (auxDenomHigh δ) ^ 2) * (q : ℝ)⁻¹ * bm.alpha := by
        have ha1_sq : a 1 ^ 2 ≤ (auxDenomHigh δ) ^ 2 := by nlinarith [ha1_pos, ha.2.2.1]
        have hfac : 0 ≤ (q : ℝ)⁻¹ * bm.alpha := by positivity
        nlinarith

/-- Continuous-time inhomogeneous grid avoidance throughout the auxiliary excursion up to
$t(\beta \alpha_{\mathrm{bob}} \rho)$: for every $x$ in Alice's auxiliary ball and every
$t \in [t(\rho), t(\beta \alpha_{\mathrm{bob}} \rho)]$,
$g_t \Lambda_x^\gamma \in \mathcal{F}_{\kappa(\delta, \delta') \sqrt{\beta} / (4 D(\delta))}$. -/
theorem aux_continuous_avoidance {δ δ' β γ : ℝ} (hδ : 0 < δ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {bm : BobMove ℝ}
    (hρ : 0 < bm.radius) (hα0 : 0 < bm.alpha) (hα4 : bm.alpha < 1 / 4)
    (hK : ballHomState bm.center bm.radius ∈ InHomCompact δ)
    (hF : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance δ')
    {x : ℝ} (hx : x ∈ (auxAliceMove δ δ' γ bm).toSet)
    {t : ℝ} (ht_lo : ballFlowTime bm.radius ≤ t)
    (ht_hi : t ≤ ballFlowTime (β * bm.alpha * bm.radius)) :
    (diagFlow t • inhomGrid x γ) ∈
      InGridAvoidance (auxWedgeSepBound δ δ' * Real.sqrt β / (4 * auxDenomHigh δ)) := by
  obtain ⟨ha, ha1_pos⟩ := auxVector_ball_spec hδ hK hF
  set H := ballInhomState γ bm.center bm.radius
  set a := auxVector δ δ' H
  have hD_pos : 0 < auxDenomHigh δ := auxDenomHigh_pos hδ
  have hsqrt_β_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt_β_le1 : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ1.le
  have hsqrt_α_le1 : Real.sqrt bm.alpha ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  let u := t - ballFlowTime bm.radius
  let z' := (x - bm.center) / bm.radius
  let g : SL(2, ℝ) := diagFlow u * horocycle z'
  have hu_le : u ≤ ballFlowTime (β * bm.alpha) := by
    have := ballFlowTime_mul (mul_pos hβ0 hα0) hρ; linarith
  have hga_norm : ‖g.1.mulVec a‖ ≤ 2 * auxDenomHigh δ / Real.sqrt β := by
    have hmul : g.1.mulVec a = vec2 (Real.exp u * (a 0 - z' * a 1)) (Real.exp (-u) * a 1) := by
      dsimp only [g]; rw [sl2_mulVec_mul, horocycle_mulVec, diagFlow_mulVec, vec2_zero, vec2_one]
    rw [hmul, norm_vec2, max_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 := aux_first_coord_le hδ hβ0 hρ hα0 hK hF hx hu_le
      have h2 : 0 ≤ 2 * auxDenomHigh δ / Real.sqrt β := by positivity
      nlinarith
    · rw [abs_mul, abs_of_pos (Real.exp_pos (-u)), abs_of_pos ha1_pos]
      have hexp_le : Real.exp (-u) ≤ 1 := (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero
      have h1 : Real.exp (-u) * a 1 ≤ auxDenomHigh δ := by nlinarith [ha.2.2.1]
      have h2 : auxDenomHigh δ ≤ 2 * auxDenomHigh δ / Real.sqrt β := by
        rw [le_div_iff₀ hsqrt_β_pos]; nlinarith
      linarith
  rw [diagFlow_inhomGrid_eq_transition (x₀ := bm.center) hρ]
  refine mem_inGridAvoidance_iff.mpr fun b' hb' ↦ ?_
  have h2norm : 2 * ‖g.1.mulVec a‖ ≤ 4 * auxDenomHigh δ / Real.sqrt β := by
    rw [show (4 : ℝ) * auxDenomHigh δ / Real.sqrt β =
      2 * (2 * auxDenomHigh δ / Real.sqrt β) by ring]
    linarith
  have hsep : auxWedgeSepBound δ δ' ≤ (4 * auxDenomHigh δ / Real.sqrt β) * ‖b'‖ :=
    calc auxWedgeSepBound δ δ' ≤ wedgeSep a H := ha.2.2.2.2
      _ = wedgeSep (g.1.mulVec a) (g • H) := (wedgeSep_smul g a H).symm
      _ ≤ |wedge2 (g.1.mulVec a) b'| := wedgeSep_le_abs_wedge2 _ hb'
      _ ≤ 2 * ‖g.1.mulVec a‖ * ‖b'‖ := abs_wedge2_le _ _
      _ ≤ (4 * auxDenomHigh δ / Real.sqrt β) * ‖b'‖ :=
          mul_le_mul_of_nonneg_right h2norm (norm_nonneg b')
  rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hD_pos)]
  have hmulβ := mul_le_mul_of_nonneg_right hsep hsqrt_β_pos.le
  rw [mul_right_comm, div_mul_cancel₀ _ hsqrt_β_pos.ne'] at hmulβ
  linarith

/-- Post-step homogeneous and inhomogeneous bounds at Bob's next move `bm'` following Alice's
auxiliary move: the transported vector $a'$ remains primitive in the next homogeneous lattice with
preserved wedge separation $\Delta_{a'}(H') \ge \kappa(\delta, \delta')$ and contracted norm
$\|a'\|_\infty \le (2 D(\delta) / \sqrt{\beta}) \sqrt{\alpha_{\mathrm{bob}}}$, the next
inhomogeneous state stays in $\mathcal{F}_{\kappa(\delta, \delta') \sqrt{\beta} / (4 D(\delta))}$,
and the next homogeneous state lies in
$\mathcal{K}_{\delta \sqrt{\beta \alpha_{\mathrm{bob}}} / 2}$. -/
theorem aux_next_state {δ δ' β γ : ℝ} (hδ : 0 < δ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {bm bm' : BobMove ℝ}
    (hρ : 0 < bm.radius) (hα0 : 0 < bm.alpha) (hα4 : bm.alpha < 1 / 4)
    (hK : ballHomState bm.center bm.radius ∈ InHomCompact δ)
    (hF : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance δ')
    (hsub : bm'.toSet ⊆ (auxAliceMove δ δ' γ bm).toSet)
    (hβ_rad : β * (bm.alpha * bm.radius) ≤ bm'.radius)
    (hr' : 0 < bm'.radius) :
    let g := diagFlow (ballFlowTime bm'.radius - ballFlowTime bm.radius) *
      horocycle ((bm'.center - bm.center) / bm.radius)
    let a' := g.1.mulVec (auxVector δ δ' (ballInhomState γ bm.center bm.radius))
    IsPrimitiveLatticeVec (ballHomState bm'.center bm'.radius) a' ∧
      auxWedgeSepBound δ δ' ≤ wedgeSep a' (ballInhomState γ bm'.center bm'.radius) ∧
      ‖a'‖ ≤ (2 * auxDenomHigh δ / Real.sqrt β) * Real.sqrt bm.alpha ∧
      ballInhomState γ bm'.center bm'.radius ∈
        InGridAvoidance (auxWedgeSepBound δ δ' * Real.sqrt β / (4 * auxDenomHigh δ)) ∧
      ballHomState bm'.center bm'.radius ∈
        InHomCompact (δ * Real.sqrt (β * bm.alpha) / 2) := by
  intro g a'
  obtain ⟨ha, ha1_pos⟩ := auxVector_ball_spec hδ hK hF
  set H := ballInhomState γ bm.center bm.radius
  set a := auxVector δ δ' H
  have hD_pos : 0 < auxDenomHigh δ := auxDenomHigh_pos hδ
  have hsqrt_β_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt_β_le1 : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ1.le
  have hsqrt_α_pos : 0 < Real.sqrt bm.alpha := Real.sqrt_pos.mpr hα0
  have hleg := isLegalAliceStep_aux (γ := γ) hδ hρ hα0 hα4 hK hF
  have hr'_le : bm'.radius ≤ bm.alpha * bm.radius := by
    have hsub' : Metric.closedBall bm'.center bm'.radius ⊆
        Metric.closedBall (auxAliceMove δ δ' γ bm).center (bm.alpha * bm.radius) := by
      rw [BobMove.toSet_def, AliceMove.toSet_def, RapidBall.toSet_def, RapidBall.toSet_def] at hsub
      exact hsub
    exact closedBall_radius_le_of_subset hr' hsub'
  have hcenter_mem_am : bm'.center ∈ (auxAliceMove δ δ' γ bm).toSet :=
    hsub (bm'.mem_toSet_iff.mpr (by simp [hr'.le]))
  have hcenter_mem_bm : bm'.center ∈ bm.toSet := (isLegalAliceStep_iff.mp hleg).1 hcenter_mem_am
  have hhom_eq : ballHomState bm'.center bm'.radius = g • ballHomState bm.center bm.radius := by
    rw [ballHomState_def]; exact diagFlow_homLattice_eq_transition hρ
  have hinhom_eq : ballInhomState γ bm'.center bm'.radius = g • H := by
    rw [ballInhomState_def]; exact diagFlow_inhomGrid_eq_transition hρ
  let u := ballFlowTime bm'.radius - ballFlowTime bm.radius
  let z' := (bm'.center - bm.center) / bm.radius
  have ht_lo : ballFlowTime bm.radius ≤ ballFlowTime bm'.radius :=
    ballFlowTime_anti hr' (by nlinarith)
  have ht_hi : ballFlowTime bm'.radius ≤ ballFlowTime (β * bm.alpha * bm.radius) :=
    ballFlowTime_anti (mul_pos (mul_pos hβ0 hα0) hρ) (by linarith)
  have hu_ge_α : ballFlowTime bm.alpha ≤ u := by
    have h1 := ballFlowTime_anti hr' hr'_le; rw [ballFlowTime_mul hα0 hρ] at h1; linarith
  have hu_le : u ≤ ballFlowTime (β * bm.alpha) := by
    have := ballFlowTime_mul (mul_pos hβ0 hα0) hρ; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hhom_eq]; have hprim := ha.1; rw [gridProj_ballInhomState] at hprim; exact hprim.smul g
  · rw [hinhom_eq, wedgeSep_smul]; exact ha.2.2.2.2
  · have hmul : a' = vec2 (Real.exp u * (a 0 - z' * a 1)) (Real.exp (-u) * a 1) := by
      dsimp only [a', g, a, H, u, z']
      rw [sl2_mulVec_mul, horocycle_mulVec, diagFlow_mulVec, vec2_zero, vec2_one]
    rw [hmul, norm_vec2, max_le_iff]
    refine ⟨aux_first_coord_le hδ hβ0 hρ hα0 hK hF hcenter_mem_am hu_le, ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos (-u)), abs_of_pos ha1_pos]
    have hexp_neg : Real.exp (-u) ≤ Real.sqrt bm.alpha :=
      (Real.exp_le_exp.mpr (by linarith)).trans_eq (exp_neg_ballFlowTime_eq_sqrt hα0)
    have h1 : Real.exp (-u) * a 1 ≤ auxDenomHigh δ * Real.sqrt bm.alpha := by
      linarith [mul_le_mul hexp_neg ha.2.2.1 ha1_pos.le hsqrt_α_pos.le]
    have h2 : auxDenomHigh δ ≤ 2 * auxDenomHigh δ / Real.sqrt β := by
      rw [le_div_iff₀ hsqrt_β_pos]; nlinarith
    nlinarith
  · rw [ballInhomState_def]
    exact aux_continuous_avoidance hδ hβ0 hβ1 hρ hα0 hα4 hK hF hcenter_mem_am ht_lo ht_hi
  · rw [hhom_eq]
    refine mem_inHomCompact_iff.mpr fun v hv hv0 ↦ ?_
    let w := g⁻¹.1.mulVec v
    have hw_mem : memLattice (ballHomState bm.center bm.radius) w :=
      (memLattice_smul_iff_inv g _ v).mp hv
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv0 (by
      have := congrArg g.1.mulVec hw0; rwa [sl2_mulVec_inv, Matrix.mulVec_zero] at this)
    have hδ_le : δ ≤ ‖w‖ := mem_inHomCompact_iff.mp hK w hw_mem hw_ne
    have hz'_le : |z'| ≤ 1 := by
      rw [BobMove.mem_toSet_iff, Real.dist_eq] at hcenter_mem_bm
      dsimp only [z']; rw [abs_div, abs_of_pos hρ, div_le_one hρ]; exact hcenter_mem_bm
    have hg_inv : g⁻¹ = horocycle (-z') * diagFlow (-u) := by
      dsimp only [g, u, z']; rw [mul_inv_rev, ← horocycle_neg, ← diagFlow_neg]
    have hw_vec : w = vec2 (Real.exp (-u) * v 0 + z' * (Real.exp u * v 1)) (Real.exp u * v 1) := by
      dsimp only [w]
      rw [hg_inv, sl2_mulVec_mul, diagFlow_mulVec, horocycle_mulVec, vec2_zero, vec2_one,
        neg_mul, sub_neg_eq_add, neg_neg]
    have hv0_le : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
    have hv1_le : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
    have hexp_neg_u_le1 : Real.exp (-u) ≤ 1 :=
      (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero
    have h1_le_exp_u : 1 ≤ Real.exp u := Real.one_le_exp (sub_nonneg.mpr ht_lo)
    have hexp_u_le : Real.exp u ≤ (Real.sqrt (β * bm.alpha))⁻¹ :=
      (Real.exp_le_exp.mpr hu_le).trans_eq (exp_ballFlowTime_eq_inv_sqrt (mul_pos hβ0 hα0))
    have hw_norm_le : ‖w‖ ≤ 2 * (Real.sqrt (β * bm.alpha))⁻¹ * ‖v‖ := by
      rw [hw_vec, norm_vec2, max_le_iff]
      refine ⟨?_, ?_⟩
      · calc |Real.exp (-u) * v 0 + z' * (Real.exp u * v 1)|
            ≤ |Real.exp (-u) * v 0| + |z' * (Real.exp u * v 1)| := abs_add_le _ _
          _ = Real.exp (-u) * |v 0| + |z'| * (Real.exp u * |v 1|) := by
              rw [abs_mul, abs_of_pos (Real.exp_pos (-u)), abs_mul, abs_mul,
                abs_of_pos (Real.exp_pos u)]
          _ ≤ 1 * ‖v‖ + 1 * (Real.exp u * ‖v‖) := add_le_add
              (mul_le_mul hexp_neg_u_le1 hv0_le (abs_nonneg _) zero_le_one)
              (mul_le_mul hz'_le (mul_le_mul_of_nonneg_left hv1_le (Real.exp_pos u).le)
                (by positivity) zero_le_one)
          _ ≤ 2 * (Real.sqrt (β * bm.alpha))⁻¹ * ‖v‖ := by nlinarith [norm_nonneg v]
      · rw [abs_mul, abs_of_pos (Real.exp_pos u)]
        have h1 := mul_le_mul_of_nonneg_left hv1_le (Real.exp_pos u).le
        nlinarith [norm_nonneg v, Real.exp_pos u]
    have hsqrt_pos : 0 < Real.sqrt (β * bm.alpha) := Real.sqrt_pos.mpr (mul_pos hβ0 hα0)
    have hmul := mul_le_mul_of_nonneg_right (hδ_le.trans hw_norm_le) hsqrt_pos.le
    have hcancel : 2 * (Real.sqrt (β * bm.alpha))⁻¹ * ‖v‖ * Real.sqrt (β * bm.alpha) = 2 * ‖v‖ := by
      field_simp [hsqrt_pos.ne']
    linarith

/-- Combined auxiliary cusp-entry theorem packaging legality of `auxAliceMove δ δ' γ bm`,
positivity of the inhomogeneous avoidance threshold, continuous-time inhomogeneous grid avoidance,
post-step homogeneous/inhomogeneous state bounds, and the denominator-window Diophantine estimate.
-/
theorem lemma_auxiliary_cusp {δ δ' β γ : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hβ0 : 0 < β) (hβ1 : β < 1) {bm : BobMove ℝ}
    (hρ : 0 < bm.radius) (hα0 : 0 < bm.alpha) (hα4 : bm.alpha < 1 / 4)
    (hK : ballHomState bm.center bm.radius ∈ InHomCompact δ)
    (hF : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance δ') :
    IsLegalAliceStep bm (auxAliceMove δ δ' γ bm) ∧
      0 < auxWedgeSepBound δ δ' * Real.sqrt β / (4 * auxDenomHigh δ) ∧
      (∀ x ∈ (auxAliceMove δ δ' γ bm).toSet, ∀ t : ℝ,
        ballFlowTime bm.radius ≤ t → t ≤ ballFlowTime (β * bm.alpha * bm.radius) →
        (diagFlow t • inhomGrid x γ) ∈
          InGridAvoidance (auxWedgeSepBound δ δ' * Real.sqrt β / (4 * auxDenomHigh δ))) ∧
      (∀ bm' : BobMove ℝ,
        bm'.toSet ⊆ (auxAliceMove δ δ' γ bm).toSet →
        β * (bm.alpha * bm.radius) ≤ bm'.radius → 0 < bm'.radius →
        ballHomState bm'.center bm'.radius ∈
          InHomCompact (δ * Real.sqrt (β * bm.alpha) / 2) ∧
        ballInhomState γ bm'.center bm'.radius ∈
          InGridAvoidance (auxWedgeSepBound δ δ' * Real.sqrt β / (4 * auxDenomHigh δ)) ∧
        ∃ a' : Fin 2 → ℝ,
          IsPrimitiveLatticeVec (ballHomState bm'.center bm'.radius) a' ∧
          auxWedgeSepBound δ δ' ≤ wedgeSep a' (ballInhomState γ bm'.center bm'.radius) ∧
          ‖a'‖ ≤ (2 * auxDenomHigh δ / Real.sqrt β) * Real.sqrt bm.alpha) ∧
      (∃ q : ℕ, 1 ≤ q ∧
        auxDenomLow δ * bm.radius ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ auxDenomHigh δ * bm.radius ^ (-(1 / 2 : ℝ)) ∧
        ∀ x ∈ (auxAliceMove δ δ' γ bm).toSet,
          Real.distInt ((q : ℝ) * x) ≤ (2 * (auxDenomHigh δ) ^ 2) * (q : ℝ)⁻¹ * bm.alpha) :=
  ⟨isLegalAliceStep_aux hδ hρ hα0 hα4 hK hF,
   div_pos (mul_pos (auxWedgeSepBound_pos hδ hδ') (Real.sqrt_pos.mpr hβ0))
     (mul_pos (by norm_num) (auxDenomHigh_pos hδ)),
   fun _ hx _ ht_lo ht_hi ↦ aux_continuous_avoidance hδ hβ0 hβ1 hρ hα0 hα4 hK hF hx ht_lo ht_hi,
   fun bm' hsub hβ_rad hr' ↦ by
     have hnext := aux_next_state hδ hβ0 hβ1 hρ hα0 hα4 hK hF hsub hβ_rad hr'
     exact ⟨hnext.2.2.2.2, hnext.2.2.2.1, _, hnext.1, hnext.2.1, hnext.2.2.1⟩,
   aux_approx_of_mem hδ hρ hα0 hK hF⟩

/-- Exact cusp-entry norm identity: for any $a \in \mathbb{R}^2$ with $a_1 \ne 0$ and any
$\alpha > 0$, applying $g_{t(\alpha)} u_{a_0/a_1 + \alpha}$ contracts $a$ to sup-norm
$\sqrt{\alpha} |a_1|$. -/
theorem norm_diagFlow_horocycle_auxShift {a : Fin 2 → ℝ} (ha1 : a 1 ≠ 0) {α : ℝ} (hα : 0 < α) :
    ‖(diagFlow (ballFlowTime α) * horocycle (a 0 / a 1 + α)).1.mulVec a‖ =
      Real.sqrt α * |a 1| := by
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [sl2_mulVec_mul, horocycle_mulVec, diagFlow_mulVec, vec2_zero, vec2_one,
    exp_ballFlowTime_eq_inv_sqrt hα, exp_neg_ballFlowTime_eq_sqrt hα, norm_vec2]
  have hfirst : (Real.sqrt α)⁻¹ * (a 0 - (a 0 / a 1 + α) * a 1) = -(Real.sqrt α * a 1) := by
    have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    field_simp [ha1, hsqrt_pos.ne']; rw [hsq]; ring
  rw [hfirst, abs_neg, abs_mul, abs_of_pos hsqrt_pos, max_self]

/-- Sharpness counterexample showing that the post-step homogeneous corridor parameter $\theta$ in
the auxiliary cusp-entry step cannot be chosen independently of $\alpha$: for any
$\delta \le 1$ and $C > 0$, $\Lambda_0 = \mathbb{Z}^2 \in \mathcal{K}_\delta$, yet no fixed
$\theta > 0$ satisfies $(g_{t(\alpha)} u_{a_0/a_1 + \alpha}) \Lambda_0 \in \mathcal{K}_\theta$
across all $\alpha \in (0, 1/4)$ for any choice of lattice vector $a \in \Lambda_0$ with
$0 < |a_1| \le C$. -/
theorem not_auxiliary_cusp_uniform_hom_corridor {δ C : ℝ} (hδ1 : δ ≤ 1) (hC : 0 < C) :
    homLattice 0 ∈ InHomCompact δ ∧
      ¬ ∃ θ > (0 : ℝ), ∀ α : ℝ, 0 < α → α < 1 / 4 →
        ∃ a : Fin 2 → ℝ, memLattice (homLattice 0) a ∧ a 1 ≠ 0 ∧ |a 1| ≤ C ∧
          ((diagFlow (ballFlowTime α) * horocycle (a 0 / a 1 + α)) • homLattice 0) ∈
            InHomCompact θ := by
  constructor
  · refine mem_inHomCompact_iff.mpr fun v hv hv0 ↦ ?_
    obtain ⟨p, q, rfl⟩ := (memLattice_homLattice_iff 0 v).mp hv
    simp only [mul_zero, sub_zero] at hv0 ⊢
    rw [norm_vec2]
    by_cases hp : p = 0
    · have hq : q ≠ 0 := fun hq0 ↦ hv0 (by simp [hp, hq0])
      exact hδ1.trans ((by exact_mod_cast Int.one_le_abs hq : (1 : ℝ) ≤ |(q : ℝ)|).trans
        (le_max_right _ _))
    · exact hδ1.trans ((by exact_mod_cast Int.one_le_abs hp : (1 : ℝ) ≤ |(p : ℝ)|).trans
        (le_max_left _ _))
  · rintro ⟨θ, hθ, hcor⟩
    let α : ℝ := min (1 / 8) ((θ / (2 * C)) ^ 2)
    have hα_pos : 0 < α := lt_min (by norm_num) (sq_pos_of_pos (div_pos hθ (mul_pos two_pos hC)))
    have hα_lt : α < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨a, ha_mem, ha1_ne, ha1_le, hKθ⟩ := hcor α hα_pos hα_lt
    let g : SL(2, ℝ) := diagFlow (ballFlowTime α) * horocycle (a 0 / a 1 + α)
    have hga_norm : ‖g.1.mulVec a‖ = Real.sqrt α * |a 1| :=
      norm_diagFlow_horocycle_auxShift ha1_ne hα_pos
    have hga_ne : g.1.mulVec a ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hga_norm
      linarith [mul_pos (Real.sqrt_pos.mpr hα_pos) (abs_pos.mpr ha1_ne)]
    have hθ_le : θ ≤ Real.sqrt α * |a 1| := by
      rw [← hga_norm]
      exact mem_inHomCompact_iff.mp hKθ _ ((memLattice_smul_iff g (homLattice 0) a).mpr ha_mem)
        hga_ne
    have hsqrt_α_le : Real.sqrt α ≤ θ / (2 * C) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
        (Real.sqrt_sq (div_pos hθ (mul_pos two_pos hC)).le)
    have hprod_le : Real.sqrt α * |a 1| ≤ θ / 2 :=
      (mul_le_mul hsqrt_α_le ha1_le (abs_nonneg _) (div_pos hθ (mul_pos two_pos hC)).le).trans_eq
        (by field_simp [hC.ne'])
    linarith

end AuxiliaryCusp

/-! ### Denominator-Window Regularization Estimate -/

section AuxiliaryPsi

/-- Denominator-window approximation estimate for the auxiliary move: with constants
$a = c_1(\delta)$, $b = D(\delta)$, and $C = 3 D(\delta)^2$, every auxiliary step produces
$q \in [a Q, b Q] \cap \mathbb{N}_{\ge 1}$ ($Q = \rho^{-1/2}$) such that
$\|q x\|_{\mathbb{Z}} \le C q^{-1} \alpha_{\mathrm{bob}}$ for all $x$ in Alice's auxiliary ball,
and consequently $\|q x\|_{\mathbb{Z}} < \psi(q)$ strictly whenever
$\alpha_{\mathrm{bob}} \le C^{-1} \Phi_\psi(Q)$ and $\psi \ge 0$ on $\mathbb{N}_{\ge 1}$. -/
theorem lemma_auxiliary_Psi {δ δ' : ℝ} (hδ : 0 < δ) :
    0 < auxDenomLow δ ∧ auxDenomLow δ < auxDenomHigh δ ∧ 0 < auxApproxConst δ ∧
      ∀ (γ : ℝ) (bm : BobMove ℝ),
        0 < bm.radius → 0 < bm.alpha →
        ballHomState bm.center bm.radius ∈ InHomCompact δ →
        ballInhomState γ bm.center bm.radius ∈ InGridAvoidance δ' →
        ∃ q : ℕ, 1 ≤ q ∧
          auxDenomLow δ * bm.radius ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) ∧
          (q : ℝ) ≤ auxDenomHigh δ * bm.radius ^ (-(1 / 2 : ℝ)) ∧
          (∀ x ∈ (auxAliceMove δ δ' γ bm).toSet,
            Real.distInt ((q : ℝ) * x) ≤ auxApproxConst δ * (q : ℝ)⁻¹ * bm.alpha) ∧
          (∀ ψ : ℕ → ℝ, (∀ m, 1 ≤ m → 0 ≤ ψ m) →
            bm.alpha ≤
              (auxApproxConst δ)⁻¹ *
                denomWindowInf ψ (auxDenomLow δ) (auxDenomHigh δ)
                  (bm.radius ^ (-(1 / 2 : ℝ))) →
            ∀ x ∈ (auxAliceMove δ δ' γ bm).toSet,
              Real.distInt ((q : ℝ) * x) < ψ q) := by
  refine ⟨auxDenomLow_pos hδ, auxDenomLow_lt_auxDenomHigh hδ, auxApproxConst_pos hδ,
    fun γ bm hρ hα0 hK hF ↦ ?_⟩
  obtain ⟨q, hq1, hqa, hqb, happrox⟩ := aux_approx_of_mem hδ hρ hα0 hK hF
  have hC_pos : 0 < auxApproxConst δ := auxApproxConst_pos hδ
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrict : ∀ x ∈ (auxAliceMove δ δ' γ bm).toSet,
      Real.distInt ((q : ℝ) * x) < auxApproxConst δ * (q : ℝ)⁻¹ * bm.alpha := fun x hx ↦ by
    have hcoeff : 2 * (auxDenomHigh δ) ^ 2 < auxApproxConst δ := by
      rw [auxApproxConst_def]; nlinarith [sq_pos_of_pos (auxDenomHigh_pos hδ)]
    calc Real.distInt ((q : ℝ) * x)
        ≤ (2 * (auxDenomHigh δ) ^ 2) * ((q : ℝ)⁻¹ * bm.alpha) := by linarith [happrox x hx]
      _ < auxApproxConst δ * ((q : ℝ)⁻¹ * bm.alpha) :=
          mul_lt_mul_of_pos_right hcoeff (mul_pos (inv_pos.mpr hq_pos) hα0)
      _ = auxApproxConst δ * (q : ℝ)⁻¹ * bm.alpha := by ring
  refine ⟨q, hq1, hqa, hqb, fun x hx ↦ (hstrict x hx).le, fun ψ hψ hα_le x hx ↦ ?_⟩
  have hinf := denomWindowInf_le_mul_apply hψ hq1 hqa hqb
  calc Real.distInt ((q : ℝ) * x)
      < auxApproxConst δ * (q : ℝ)⁻¹ * bm.alpha := hstrict x hx
    _ ≤ auxApproxConst δ * (q : ℝ)⁻¹ *
          ((auxApproxConst δ)⁻¹ *
            denomWindowInf ψ (auxDenomLow δ) (auxDenomHigh δ) (bm.radius ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hα_le (by positivity)
    _ = (q : ℝ)⁻¹ *
          denomWindowInf ψ (auxDenomLow δ) (auxDenomHigh δ) (bm.radius ^ (-(1 / 2 : ℝ))) := by
        field_simp [hC_pos.ne']
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * ψ q) :=
        mul_le_mul_of_nonneg_left hinf (inv_nonneg.mpr hq_pos.le)
    _ = ψ q := by field_simp [hq_pos.ne']

end AuxiliaryPsi

end Papers.arxiv_2608_25349
