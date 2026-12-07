module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Conti, Patrizio Frosini, Nicola
   Quercioli, "An Algebraic Representation Theorem for Linear GENEOs in Machine Learning",
   arXiv:2601.03910 (v1), https://arxiv.org/abs/2601.03910. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03910.Representation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Data.Nat.Totient

/-!
# Torus Translation Setup, Bilinear Form, and Unit Vectors

Formalization of the algebraic setup in Section 7.1 and the unit-vector count in Section 7.2 of
Francesco Conti, Patrizio Frosini, and Nicola Quercioli, *An Algebraic Representation Theorem for
Linear GENEOs in Machine Learning* (`arXiv:2601.03910v3`):

1. **Translation perception pairs**: right-addition translation subgroups
   `torusTranslationGroup p ≤ Equiv.Perm (ZMod p × ZMod p)` and
   `circleTranslationGroup p ≤ Equiv.Perm (ZMod p)`.
2. **Symmetric bilinear form and unit vectors**: the dot product `torusDot p` as a symmetric
   `ZMod p`-bilinear form on `ZMod p × ZMod p`, `IsTorusUnitVec w` ($w \cdot w = 1$), the
   nontrivial witness `(3, 5)` in `ZMod 11 × ZMod 11`, and the algebraic count `28` of unit
   vectors in `ZMod 29 × ZMod 29` (`card_torusUnitVec_29`).
3. **Homomorphism $T_{\bar w}$ and affine line maps**: `torusProjHom w` sending $g_v$ to
   $k_{v \cdot w}$ (transitive on `ZMod p` whenever `IsTorusUnitVec w`), the orthogonal vector
   `torusPerp w = (-w.2, w.1)`, and `torusLineMap w t z = z • w + t • torusPerp w`
   (`\ref{eq:permutant}`).

## Main declarations

- `Papers.arxiv_2601_03910.torusTranslation`,
  `Papers.arxiv_2601_03910.torusTranslationGroup`,
  `Papers.arxiv_2601_03910.circleTranslation`,
  `Papers.arxiv_2601_03910.circleTranslationGroup`
- `Papers.arxiv_2601_03910.torusDot`, `Papers.arxiv_2601_03910.torusDot_symm`,
  `Papers.arxiv_2601_03910.torusDot_isSymm`, `Papers.arxiv_2601_03910.IsTorusUnitVec`,
  `Papers.arxiv_2601_03910.unitVec_three_five_mod_eleven`,
  `Papers.arxiv_2601_03910.card_torusUnitVec_29`
- `Papers.arxiv_2601_03910.torusProjHom`,
  `Papers.arxiv_2601_03910.torusProjHom_isTransitiveOnTarget`,
  `Papers.arxiv_2601_03910.torusPerp`, `Papers.arxiv_2601_03910.torusDot_torusPerp_self`,
  `Papers.arxiv_2601_03910.isTorusUnitVec_torusPerp`,
  `Papers.arxiv_2601_03910.torusLineMap`

## Source correspondence

- `main.tex` (`arXiv:2601.03910v3`), Section 7:
  - Section 7.1 perception pairs and bilinear form:
    `Papers.arxiv_2601_03910.torusTranslation`,
    `Papers.arxiv_2601_03910.torusTranslationGroup`,
    `Papers.arxiv_2601_03910.circleTranslation`,
    `Papers.arxiv_2601_03910.circleTranslationGroup`,
    `Papers.arxiv_2601_03910.torusDot`, `Papers.arxiv_2601_03910.torusDot_symm`,
    `Papers.arxiv_2601_03910.torusDot_isSymm`, `Papers.arxiv_2601_03910.IsTorusUnitVec`.
  - Section 7.1 Remark (`(3, 5)` in `ZMod 11 × ZMod 11`):
    `Papers.arxiv_2601_03910.unitVec_three_five_mod_eleven`.
  - Section 7.1 homomorphism $T_{\bar w}$, $\bar w^\perp$, and `\label{eq:permutant}`:
    `Papers.arxiv_2601_03910.torusProjHom`,
    `Papers.arxiv_2601_03910.torusProjHom_isTransitiveOnTarget`,
    `Papers.arxiv_2601_03910.torusPerp`, `Papers.arxiv_2601_03910.torusDot_torusPerp_self`,
    `Papers.arxiv_2601_03910.torusLineMap`.
  - Section 7.2 unit-vector count in `ZMod 29 × ZMod 29`:
    `Papers.arxiv_2601_03910.card_torusUnitVec_29`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function

/-! ### 1. Translation groups on `ZMod p × ZMod p` and `ZMod p` -/

section TranslationGroups

/-- Translation permutation $g_v(q) = q + v$ on $\mathbb{Z}_p \times \mathbb{Z}_p$. -/
def torusTranslation (p : ℕ) (v : ZMod p × ZMod p) : Equiv.Perm (ZMod p × ZMod p) :=
  Equiv.addRight v

theorem torusTranslation_def (p : ℕ) (v : ZMod p × ZMod p) :
    torusTranslation p v = Equiv.addRight v :=
  rfl

@[simp, grind =]
theorem torusTranslation_apply (p : ℕ) (v q : ZMod p × ZMod p) :
    torusTranslation p v q = q + v :=
  rfl

@[simp]
theorem torusTranslation_zero (p : ℕ) : torusTranslation p 0 = 1 := by
  rw [torusTranslation_def]
  ext q <;> simp

@[simp]
theorem torusTranslation_mul (p : ℕ) (u v : ZMod p × ZMod p) :
    torusTranslation p u * torusTranslation p v = torusTranslation p (u + v) := by
  ext q
  · simp only [torusTranslation_apply, Equiv.Perm.mul_apply, Prod.fst_add]; ring
  · simp only [torusTranslation_apply, Equiv.Perm.mul_apply, Prod.snd_add]; ring

@[simp]
theorem torusTranslation_inv (p : ℕ) (v : ZMod p × ZMod p) :
    (torusTranslation p v)⁻¹ = torusTranslation p (-v) := by
  rw [torusTranslation_def, Equiv.Perm.inv_def, Equiv.addRight_symm, ← torusTranslation_def]

/-- The translation map `torusTranslation p` is injective. -/
theorem torusTranslation_injective (p : ℕ) : Function.Injective (torusTranslation p) := by
  intro u v h
  have h0 := DFunLike.congr_fun h (0, 0)
  simpa using h0

/-- The subgroup $G = \{g_v \mid v \in \mathbb{Z}_p \times \mathbb{Z}_p\}$ of translations of
$\mathbb{Z}_p \times \mathbb{Z}_p$. -/
def torusTranslationGroup (p : ℕ) : Subgroup (Equiv.Perm (ZMod p × ZMod p)) where
  carrier := Set.range (torusTranslation p)
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, (torusTranslation_mul p u v).symm⟩
  one_mem' := ⟨0, torusTranslation_zero p⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨-v, (torusTranslation_inv p v).symm⟩

@[simp, grind =]
theorem mem_torusTranslationGroup_iff {p : ℕ} {g : Equiv.Perm (ZMod p × ZMod p)} :
    g ∈ torusTranslationGroup p ↔ ∃ v : ZMod p × ZMod p, torusTranslation p v = g :=
  Iff.rfl

/-- Every element `g` of `torusTranslationGroup p` equals `torusTranslation p (g.1 (0, 0))`. -/
theorem coe_torusTranslationGroup_eq {p : ℕ} (g : torusTranslationGroup p) :
    (g : Equiv.Perm (ZMod p × ZMod p)) = torusTranslation p (g.1 (0, 0)) := by
  obtain ⟨v, hv⟩ := g.2
  have hv_eq : g.1 (0, 0) = v := by
    rw [← hv]
    simp
  rw [hv_eq, hv]

/-- Translation permutation $k_c(z) = z + c$ on $\mathbb{Z}_p$. -/
def circleTranslation (p : ℕ) (c : ZMod p) : Equiv.Perm (ZMod p) :=
  Equiv.addRight c

theorem circleTranslation_def (p : ℕ) (c : ZMod p) :
    circleTranslation p c = Equiv.addRight c :=
  rfl

@[simp, grind =]
theorem circleTranslation_apply (p : ℕ) (c z : ZMod p) :
    circleTranslation p c z = z + c :=
  rfl

@[simp]
theorem circleTranslation_zero (p : ℕ) : circleTranslation p 0 = 1 := by
  rw [circleTranslation_def]
  ext z
  simp

@[simp]
theorem circleTranslation_mul (p : ℕ) (c₁ c₂ : ZMod p) :
    circleTranslation p c₁ * circleTranslation p c₂ = circleTranslation p (c₁ + c₂) := by
  ext z
  simp only [circleTranslation_apply, Equiv.Perm.mul_apply]
  ring

@[simp]
theorem circleTranslation_inv (p : ℕ) (c : ZMod p) :
    (circleTranslation p c)⁻¹ = circleTranslation p (-c) := by
  rw [circleTranslation_def, Equiv.Perm.inv_def, Equiv.addRight_symm, ← circleTranslation_def]

/-- The subgroup $K = \{k_c \mid c \in \mathbb{Z}_p\}$ of translations of $\mathbb{Z}_p$. -/
def circleTranslationGroup (p : ℕ) : Subgroup (Equiv.Perm (ZMod p)) where
  carrier := Set.range (circleTranslation p)
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, (circleTranslation_mul p c₁ c₂).symm⟩
  one_mem' := ⟨0, circleTranslation_zero p⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨-c, (circleTranslation_inv p c).symm⟩

@[simp, grind =]
theorem mem_circleTranslationGroup_iff {p : ℕ} {k : Equiv.Perm (ZMod p)} :
    k ∈ circleTranslationGroup p ↔ ∃ c : ZMod p, circleTranslation p c = k :=
  Iff.rfl

end TranslationGroups

/-! ### 2. Symmetric bilinear form, unit vectors, and the count in `ZMod 29` -/

section BilinearForm

/-- The dot product $u \cdot v = u_1 v_1 + u_2 v_2$ on $\mathbb{Z}_p \times \mathbb{Z}_p$,
bundled as a `ZMod p`-bilinear form. -/
def torusDot (p : ℕ) : LinearMap.BilinForm (ZMod p) (ZMod p × ZMod p) :=
  LinearMap.mk₂ (ZMod p) (fun u v ↦ u.1 * v.1 + u.2 * v.2)
    (fun u₁ u₂ v ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem torusDot_def (p : ℕ) (u v : ZMod p × ZMod p) :
    torusDot p u v = u.1 * v.1 + u.2 * v.2 :=
  rfl

@[simp, grind =]
theorem torusDot_apply (p : ℕ) (u v : ZMod p × ZMod p) :
    torusDot p u v = u.1 * v.1 + u.2 * v.2 :=
  rfl

/-- Symmetry of the dot product `torusDot p`. -/
theorem torusDot_symm (p : ℕ) (u v : ZMod p × ZMod p) :
    torusDot p u v = torusDot p v u := by
  simp only [torusDot_apply, mul_comm]

/-- `torusDot p` is a symmetric bilinear form on $\mathbb{Z}_p \times \mathbb{Z}_p$. -/
theorem torusDot_isSymm (p : ℕ) : (torusDot p).IsSymm :=
  ⟨torusDot_symm p⟩

/-- A vector $w \in \mathbb{Z}_p \times \mathbb{Z}_p$ is a *unit vector* if $w \cdot w = 1$. -/
def IsTorusUnitVec {p : ℕ} (w : ZMod p × ZMod p) : Prop :=
  torusDot p w w = 1

@[simp, grind =]
theorem isTorusUnitVec_iff {p : ℕ} (w : ZMod p × ZMod p) :
    IsTorusUnitVec w ↔ torusDot p w w = 1 :=
  Iff.rfl

/-- Decidability of `IsTorusUnitVec w` via decidable equality in `ZMod p`. -/
instance instDecidableIsTorusUnitVec {p : ℕ} (w : ZMod p × ZMod p) :
    Decidable (IsTorusUnitVec w) :=
  inferInstanceAs (Decidable (torusDot p w w = 1))

/-- $(3, 5) \in \mathbb{Z}_{11} \times \mathbb{Z}_{11}$ is a unit vector for `torusDot 11`
distinct from the standard basis vectors `(1, 0)` and `(0, 1)`. -/
theorem unitVec_three_five_mod_eleven :
    IsTorusUnitVec ((3, 5) : ZMod 11 × ZMod 11) ∧
      ((3, 5) : ZMod 11 × ZMod 11) ≠ (1, 0) ∧
      ((3, 5) : ZMod 11 × ZMod 11) ≠ (0, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isTorusUnitVec_iff, torusDot_apply]
    decide
  · decide
  · decide

private def torusUnitVec29EquivUnits :
    {w : ZMod 29 × ZMod 29 // IsTorusUnitVec w} ≃ (ZMod 29)ˣ where
  toFun w :=
    { val := w.1.1 + 12 * w.1.2
      inv := w.1.1 - 12 * w.1.2
      val_inv := by
        have h12 : (12 : ZMod 29) * 12 = -1 := by decide
        have hw : w.1.1 * w.1.1 + w.1.2 * w.1.2 = 1 := (isTorusUnitVec_iff w.1).mp w.2
        calc
          (w.1.1 + 12 * w.1.2) * (w.1.1 - 12 * w.1.2)
            = w.1.1 * w.1.1 - (12 * 12) * (w.1.2 * w.1.2) := by ring
          _ = w.1.1 * w.1.1 + w.1.2 * w.1.2 := by rw [h12]; ring
          _ = 1 := hw
      inv_val := by
        have h12 : (12 : ZMod 29) * 12 = -1 := by decide
        have hw : w.1.1 * w.1.1 + w.1.2 * w.1.2 = 1 := (isTorusUnitVec_iff w.1).mp w.2
        calc
          (w.1.1 - 12 * w.1.2) * (w.1.1 + 12 * w.1.2)
            = w.1.1 * w.1.1 - (12 * 12) * (w.1.2 * w.1.2) := by ring
          _ = w.1.1 * w.1.1 + w.1.2 * w.1.2 := by rw [h12]; ring
          _ = 1 := hw }
  invFun u :=
    ⟨(((u : ZMod 29) + ↑(u⁻¹)) * 15, ((u : ZMod 29) - ↑(u⁻¹)) * 23), by
      have h12 : (12 : ZMod 29) * 12 = -1 := by decide
      have hc1 : (15 : ZMod 29) + 12 * 23 = 1 := by decide
      have hc2 : (15 : ZMod 29) - 12 * 23 = 0 := by decide
      rw [isTorusUnitVec_iff, torusDot_apply]
      set x : ZMod 29 := ((u : ZMod 29) + ↑(u⁻¹)) * 15
      set y : ZMod 29 := ((u : ZMod 29) - ↑(u⁻¹)) * 23
      have hplus : x + 12 * y = (u : ZMod 29) := by
        calc
          x + 12 * y
            = (15 + 12 * 23) * (u : ZMod 29) + (15 - 12 * 23) * ↑(u⁻¹) := by
              simp only [x, y]; ring
          _ = (u : ZMod 29) := by rw [hc1, hc2]; ring
      have hminus : x - 12 * y = ↑(u⁻¹) := by
        calc
          x - 12 * y
            = (15 - 12 * 23) * (u : ZMod 29) + (15 + 12 * 23) * ↑(u⁻¹) := by
              simp only [x, y]; ring
          _ = ↑(u⁻¹) := by rw [hc1, hc2]; ring
      calc
        x * x + y * y = x * x - (12 * 12) * (y * y) := by rw [h12]; ring
        _ = (x + 12 * y) * (x - 12 * y) := by ring
        _ = (u : ZMod 29) * ↑(u⁻¹) := by rw [hplus, hminus]
        _ = 1 := Units.mul_inv u⟩
  left_inv w := by
    apply Subtype.ext
    ext
    · have h30 : (2 : ZMod 29) * 15 = 1 := by decide
      calc
        ((w.1.1 + 12 * w.1.2) + (w.1.1 - 12 * w.1.2)) * 15
          = (2 * 15) * w.1.1 := by ring
        _ = w.1.1 := by rw [h30, one_mul]
    · have h552 : (24 : ZMod 29) * 23 = 1 := by decide
      calc
        ((w.1.1 + 12 * w.1.2) - (w.1.1 - 12 * w.1.2)) * 23
          = (24 * 23) * w.1.2 := by ring
        _ = w.1.2 := by rw [h552, one_mul]
  right_inv u := by
    apply Units.ext
    have hc1 : (15 : ZMod 29) + 12 * 23 = 1 := by decide
    have hc2 : (15 : ZMod 29) - 12 * 23 = 0 := by decide
    calc
      ((u : ZMod 29) + ↑(u⁻¹)) * 15 + 12 * (((u : ZMod 29) - ↑(u⁻¹)) * 23)
        = (15 + 12 * 23) * (u : ZMod 29) + (15 - 12 * 23) * ↑(u⁻¹) := by ring
      _ = (u : ZMod 29) := by rw [hc1, hc2]; ring

/-- There are exactly 28 unit vectors in $\mathbb{Z}_{29} \times \mathbb{Z}_{29}$ with respect to
`torusDot 29`. -/
theorem card_torusUnitVec_29 :
    Fintype.card {w : ZMod 29 × ZMod 29 // IsTorusUnitVec w} = 28 := by
  rw [Fintype.card_congr torusUnitVec29EquivUnits, ZMod.card_units_eq_totient,
    Nat.totient_prime (by decide : Nat.Prime 29)]

end BilinearForm

/-! ### 3. Homomorphism $T_{\bar w}$, $\bar w^\perp$, and affine line maps -/

section HomAndLineMap

/-- The group homomorphism $T_w \colon G \to K$ sending $g_v$ to $k_{v \cdot w}$. -/
def torusProjHom {p : ℕ} (w : ZMod p × ZMod p) :
    torusTranslationGroup p →* circleTranslationGroup p where
  toFun g :=
    ⟨circleTranslation p (torusDot p (g.1 (0, 0)) w), torusDot p (g.1 (0, 0)) w, rfl⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    obtain ⟨v₁, hv₁⟩ := g₁.2
    obtain ⟨v₂, hv₂⟩ := g₂.2
    have hv₁_eq : g₁.1 (0, 0) = v₁ := by rw [← hv₁]; simp
    have hv₂_eq : g₂.1 (0, 0) = v₂ := by rw [← hv₂]; simp
    have hv₁₂_eq : (g₁ * g₂).1 (0, 0) = v₁ + v₂ := by
      change g₁.1 (g₂.1 (0, 0)) = v₁ + v₂
      rw [← hv₁, ← hv₂]
      simp [add_comm]
    rw [hv₁_eq, hv₂_eq, hv₁₂_eq]
    change circleTranslation p (torusDot p (v₁ + v₂) w) =
      circleTranslation p (torusDot p v₁ w) * circleTranslation p (torusDot p v₂ w)
    rw [LinearMap.BilinForm.add_left, ← circleTranslation_mul]

@[simp]
theorem torusProjHom_coe {p : ℕ} (w : ZMod p × ZMod p) (g : torusTranslationGroup p) :
    ((torusProjHom w g : circleTranslationGroup p) : Equiv.Perm (ZMod p)) =
      circleTranslation p (torusDot p (g.1 (0, 0)) w) :=
  rfl

/-- Evaluation of `torusProjHom w` on a torus translation `torusTranslation p v`. -/
theorem torusProjHom_apply_translation {p : ℕ} (w v : ZMod p × ZMod p) :
    ((torusProjHom w ⟨torusTranslation p v, v, rfl⟩ : circleTranslationGroup p) :
        Equiv.Perm (ZMod p)) =
      circleTranslation p (torusDot p v w) := by
  simp

/-- For any unit vector $w$, the image $T_w(G)$ acts transitively on $\mathbb{Z}_p$. -/
theorem torusProjHom_isTransitiveOnTarget {p : ℕ} {w : ZMod p × ZMod p}
    (hw : IsTorusUnitVec w) :
    IsTransitiveOnTarget (torusProjHom w) := by
  intro y₁ y₂
  refine ⟨⟨torusTranslation p ((y₂ - y₁) • w), (y₂ - y₁) • w, rfl⟩, ?_⟩
  rw [torusProjHom_apply_translation, circleTranslation_apply, LinearMap.BilinForm.smul_left,
    (isTorusUnitVec_iff w).mp hw, mul_one]
  ring

/-- The orthogonal vector $w^\perp = (-w_2, w_1)$ in $\mathbb{Z}_p \times \mathbb{Z}_p$. -/
def torusPerp {p : ℕ} (w : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (-w.2, w.1)

theorem torusPerp_def {p : ℕ} (w : ZMod p × ZMod p) :
    torusPerp w = (-w.2, w.1) :=
  rfl

@[simp, grind =]
theorem torusPerp_fst {p : ℕ} (w : ZMod p × ZMod p) :
    (torusPerp w).1 = -w.2 :=
  rfl

@[simp, grind =]
theorem torusPerp_snd {p : ℕ} (w : ZMod p × ZMod p) :
    (torusPerp w).2 = w.1 :=
  rfl

/-- Orthogonality of $w^\perp$ and $w$: $w^\perp \cdot w = 0$. -/
theorem torusDot_torusPerp_self {p : ℕ} (w : ZMod p × ZMod p) :
    torusDot p (torusPerp w) w = 0 := by
  simp only [torusDot_apply, torusPerp_fst, torusPerp_snd]
  ring

/-- If `w` is a unit vector, then so is `torusPerp w`. -/
theorem isTorusUnitVec_torusPerp {p : ℕ} {w : ZMod p × ZMod p}
    (hw : IsTorusUnitVec w) : IsTorusUnitVec (torusPerp w) := by
  rw [isTorusUnitVec_iff, torusDot_apply, torusPerp_fst, torusPerp_snd]
  have hw' := (isTorusUnitVec_iff w).mp hw
  rw [torusDot_apply] at hw'
  calc
    (-w.2) * (-w.2) + w.1 * w.1 = w.1 * w.1 + w.2 * w.2 := by ring
    _ = 1 := hw'

/-- The affine line map $h_w^t \colon \mathbb{Z}_p \to \mathbb{Z}_p \times \mathbb{Z}_p$ given by
$h_w^t(z) = z w + t w^\perp$. -/
def torusLineMap {p : ℕ} (w : ZMod p × ZMod p) (t z : ZMod p) : ZMod p × ZMod p :=
  z • w + t • torusPerp w

theorem torusLineMap_def {p : ℕ} (w : ZMod p × ZMod p) (t z : ZMod p) :
    torusLineMap w t z = z • w + t • torusPerp w :=
  rfl

@[simp, grind =]
theorem torusLineMap_apply {p : ℕ} (w : ZMod p × ZMod p) (t z : ZMod p) :
    torusLineMap w t z = z • w + t • torusPerp w :=
  rfl

end HomAndLineMap

end Papers.arxiv_2601_03910
