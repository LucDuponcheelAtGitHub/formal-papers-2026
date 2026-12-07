module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Thi Ngan Nguyen, "Solving
   the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous
   diagonalization via congruence", arXiv:2610.22880, https://arxiv.org/abs/2610.22880. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22880.Defs

/-!
# Closed-Form Solution of Reduced Formats 1 and 3 (Eq. (20) and Eq. (21))

Formalizes Section 3, Theorems 1 and 2 of *Solving the Tikhonov Regularization of the Total Least
Squares Problem by matrix simultaneous diagonalization via congruence* (`arXiv:2610.22880`),
characterizing global attainment, optimal solution sets, and optimal value `0` for the first two
simultaneous-congruence reduced problems Eq. (20) and Eq. (21).

## Main declarations

- `Papers.arxiv_2610_22880.format1_isMinOn_iff`: Theorem 1, characterizing
  global minimizers `(u_star, v_star)` of Eq. (20) by `α = 0 ∧ u_star = 0`.
- `Papers.arxiv_2610_22880.format1_isProbAttained_iff`: Theorem 1, attainment
  criterion `IsProbAttained ↔ α = 0` for Eq. (20).
- `Papers.arxiv_2610_22880.format1_probOptVal_of_attained`: optimal value `0` of Eq. (20)
  when `α = 0`.
- `Papers.arxiv_2610_22880.format3_isMinOn_iff`: Theorem 2, characterizing
  global minimizers `(u_star, v_star, ω_star)` of Eq. (21) by `u_star = 0` and
  `v_starᵀ W₃ v_star - 2 qᵀ v_star + α = 0` with `ω_star` arbitrary.
- `Papers.arxiv_2610_22880.format3_isProbAttained_iff`: Theorem 2, attainment
  criterion for Eq. (21).
- `Papers.arxiv_2610_22880.format3_probOptVal_of_attained`: optimal value `0` of Eq. (21)
  when attained.

## Source correspondence

Corresponds to `13-03-26.tex`, Section 3, lines 322–428:
- Theorem 1 (lines 323–372): Eq. (20).
- Theorem 2 (lines 375–428): Eq. (21).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2610_22880

section Helpers

private lemma quad_posSemidef_nonneg {n : Type*} [Fintype n] {D : Matrix n n ℝ}
    (hD : D.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ D *ᵥ x := by
  simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg x

private lemma eq_zero_of_posDef_quad_eq_zero {n : Type*} [Fintype n] {D : Matrix n n ℝ}
    (hD : D.PosDef) {x : n → ℝ} (hx : x ⬝ᵥ D *ᵥ x = 0) : x = 0 := by
  by_contra hne
  have hpos : 0 < x ⬝ᵥ D *ᵥ x := by
    simpa only [star_trivial] using hD.dotProduct_mulVec_pos hne
  linarith

private lemma quad_smul {n : Type*} [Fintype n] (M : Matrix n n ℝ) (t : ℝ) (w : n → ℝ) :
    (t • w) ⬝ᵥ M *ᵥ (t • w) = (w ⬝ᵥ M *ᵥ w) * t ^ 2 := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

private lemma format1Obj_nonneg {k r : ℕ} {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} {p : Fin k → ℝ}
    {α : ℝ} {M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ}
    (hD₁ : D₁.PosSemidef) (hM : M.PosSemidef)
    (hnum : ∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α)
    (u : Fin k → ℝ) (v : Fin r → ℝ) :
    0 ≤ format1Obj A₁ D₁ p α M u v := by
  rw [format1Obj_def]
  have h1 : 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α := hnum u
  have h2 : 0 < (Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) + 1 :=
    posSemidef_quad_add_one_pos hM (Sum.elim u v)
  have h3 : 0 ≤ u ⬝ᵥ D₁ *ᵥ u := quad_posSemidef_nonneg hD₁ u
  exact add_nonneg (div_nonneg h1 h2.le) h3

private lemma format1Obj_zero_smul_ray {k r : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ)
    (p : Fin k → ℝ) (α : ℝ) (M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ)
    (t : ℝ) (v₀ : Fin r → ℝ) :
    format1Obj A₁ D₁ p α M 0 (t • v₀) =
      α / (((Sum.elim (0 : Fin k → ℝ) v₀) ⬝ᵥ M *ᵥ (Sum.elim 0 v₀)) * t ^ 2 + 1) := by
  rw [format1Obj_zero_left]
  have hvec : Sum.elim (0 : Fin k → ℝ) (t • v₀) = t • Sum.elim (0 : Fin k → ℝ) v₀ := by
    ext x
    cases x <;> simp
  rw [hvec, quad_smul]

private lemma format3Obj_nonneg {k s r : ℕ} {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ}
    {W₃ : Matrix (Fin s) (Fin s) ℝ} {p : Fin k → ℝ} {q : Fin s → ℝ} {α : ℝ}
    {M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ}
    (hD₁ : D₁.PosSemidef) (hM : M.PosSemidef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α)
    (u : Fin k → ℝ) (v : Fin s → ℝ) (ω : Fin r → ℝ) :
    0 ≤ format3Obj A₁ D₁ W₃ p q α M u v ω := by
  rw [format3Obj_def]
  have h1 : 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := hnum u v
  have h2 : 0 < (Sum.elim u (Sum.elim v ω)) ⬝ᵥ M *ᵥ (Sum.elim u (Sum.elim v ω)) + 1 :=
    posSemidef_quad_add_one_pos hM (Sum.elim u (Sum.elim v ω))
  have h3 : 0 ≤ u ⬝ᵥ D₁ *ᵥ u := quad_posSemidef_nonneg hD₁ u
  exact add_nonneg (div_nonneg h1 h2.le) h3

private lemma format3Obj_zero_zero_smul_ray {k s r : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ)
    (W₃ : Matrix (Fin s) (Fin s) ℝ) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ)
    (t : ℝ) (ω₀ : Fin r → ℝ) :
    format3Obj A₁ D₁ W₃ p q α M 0 0 (t • ω₀) =
      α / (((Sum.elim (0 : Fin k → ℝ) (Sum.elim (0 : Fin s → ℝ) ω₀)) ⬝ᵥ
        M *ᵥ (Sum.elim 0 (Sum.elim 0 ω₀))) * t ^ 2 + 1) := by
  rw [format3Obj_zero_left]
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, zero_add]
  have hvec : Sum.elim (0 : Fin k → ℝ) (Sum.elim (0 : Fin s → ℝ) (t • ω₀)) =
      t • Sum.elim (0 : Fin k → ℝ) (Sum.elim (0 : Fin s → ℝ) ω₀) := by
    ext x
    rcases x with _ | (_ | _) <;> simp
  rw [hvec, quad_smul]

end Helpers

section FormatOne

/-- Theorem 1 (`13-03-26.tex:323`, solution characterization): for `r > 0`, `D₁ ≻ 0`, `M ≻ 0`, and
nonnegative numerator `uᵀ A₁ u - 2 pᵀ u + α ≥ 0`, a point `(u_star, v_star)` is a global minimizer
of Eq. (20) if and only if `α = 0` and `u_star = 0` (with `v_star ∈ ℝ^r` arbitrary). -/
theorem format1_isMinOn_iff {k r : ℕ} (hr : 0 < r) {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ}
    {p : Fin k → ℝ} {α : ℝ} {M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ}
    (hD₁ : D₁.PosDef) (hM : M.PosDef)
    (hnum : ∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α)
    (u_star : Fin k → ℝ) (v_star : Fin r → ℝ) :
    IsMinOn (fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦ format1Obj A₁ D₁ p α M uv.1 uv.2)
      Set.univ (u_star, v_star) ↔ α = 0 ∧ u_star = 0 := by
  constructor
  · intro hmin
    have hα_nonneg : 0 ≤ α := by
      simpa using hnum 0
    have hm_nonneg : 0 ≤ format1Obj A₁ D₁ p α M u_star v_star :=
      format1Obj_nonneg hD₁.posSemidef hM.posSemidef hnum u_star v_star
    have hm_zero : format1Obj A₁ D₁ p α M u_star v_star = 0 := by
      by_contra hne
      have hm_pos : 0 < format1Obj A₁ D₁ p α M u_star v_star :=
        lt_of_le_of_ne hm_nonneg (Ne.symm hne)
      let i₀ : Fin r := ⟨0, hr⟩
      let v₀ : Fin r → ℝ := Pi.single i₀ 1
      let w₀ : Fin k ⊕ Fin r → ℝ := Sum.elim 0 v₀
      have hw₀ : w₀ ≠ 0 := by
        intro h0
        have hi := congr_fun h0 (Sum.inr i₀)
        simp [w₀, v₀] at hi
      have hc_pos : 0 < w₀ ⬝ᵥ M *ᵥ w₀ := by
        simpa only [star_trivial] using hM.dotProduct_mulVec_pos hw₀
      set c := w₀ ⬝ᵥ M *ᵥ w₀
      set m := format1Obj A₁ D₁ p α M u_star v_star
      let t : ℝ := α / (c * m) + 1
      have ht0 : 0 ≤ α / (c * m) := div_nonneg hα_nonneg (mul_pos hc_pos hm_pos).le
      have ht1 : 1 ≤ t := by linarith
      have htsq : α / (c * m) < t ^ 2 := by nlinarith
      have hmul : α < m * (c * t ^ 2) := by
        have h1 : α < t ^ 2 * (c * m) := (div_lt_iff₀ (mul_pos hc_pos hm_pos)).mp htsq
        linarith [show t ^ 2 * (c * m) = m * (c * t ^ 2) by ring]
      have hden : 0 < c * t ^ 2 + 1 := by positivity
      have hlt : format1Obj A₁ D₁ p α M 0 (t • v₀) < m := by
        rw [format1Obj_zero_smul_ray]
        change α / (c * t ^ 2 + 1) < m
        rw [div_lt_iff₀ hden]
        nlinarith
      exact not_lt_of_ge (hmin (Set.mem_univ (0, t • v₀))) hlt
    rw [format1Obj_def] at hm_zero
    have hq_nonneg : 0 ≤ (u_star ⬝ᵥ A₁ *ᵥ u_star - 2 * (p ⬝ᵥ u_star) + α) /
        ((Sum.elim u_star v_star) ⬝ᵥ M *ᵥ (Sum.elim u_star v_star) + 1) :=
      div_nonneg (hnum u_star) (posSemidef_quad_add_one_pos hM.posSemidef _).le
    have hd_nonneg : 0 ≤ u_star ⬝ᵥ D₁ *ᵥ u_star := quad_posSemidef_nonneg hD₁.posSemidef u_star
    have hd_zero : u_star ⬝ᵥ D₁ *ᵥ u_star = 0 := by linarith
    have hu_star_zero : u_star = 0 := eq_zero_of_posDef_quad_eq_zero hD₁ hd_zero
    have hq_zero : (u_star ⬝ᵥ A₁ *ᵥ u_star - 2 * (p ⬝ᵥ u_star) + α) /
        ((Sum.elim u_star v_star) ⬝ᵥ M *ᵥ (Sum.elim u_star v_star) + 1) = 0 := by linarith
    rw [hu_star_zero] at hq_zero
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, zero_add] at hq_zero
    have hden_pos : 0 < (Sum.elim (0 : Fin k → ℝ) v_star) ⬝ᵥ M *ᵥ (Sum.elim 0 v_star) + 1 :=
      posSemidef_quad_add_one_pos hM.posSemidef _
    have hα_zero : α = 0 := (div_eq_zero_iff.mp hq_zero).resolve_right hden_pos.ne'
    exact ⟨hα_zero, hu_star_zero⟩
  · rintro ⟨rfl, rfl⟩ ⟨u, v⟩ _
    change format1Obj A₁ D₁ p 0 M 0 v_star ≤ format1Obj A₁ D₁ p 0 M u v
    rw [format1Obj_zero_left, zero_div]
    exact format1Obj_nonneg hD₁.posSemidef hM.posSemidef hnum u v

/-- Theorem 1 (`13-03-26.tex:323`, attainment criterion): for `r > 0`, `D₁ ≻ 0`, `M ≻ 0`, and
nonnegative numerator `uᵀ A₁ u - 2 pᵀ u + α ≥ 0`, problem Eq. (20) is attained if and only
if `α = 0`. -/
theorem format1_isProbAttained_iff {k r : ℕ} (hr : 0 < r) {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ}
    {p : Fin k → ℝ} {α : ℝ} {M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ}
    (hD₁ : D₁.PosDef) (hM : M.PosDef)
    (hnum : ∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α) :
    IsProbAttained (fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦ format1Obj A₁ D₁ p α M uv.1 uv.2) ↔
      α = 0 := by
  rw [isProbAttained_iff]
  constructor
  · rintro ⟨⟨u_star, v_star⟩, hmin⟩
    exact ((format1_isMinOn_iff hr hD₁ hM hnum u_star v_star).mp hmin).1
  · rintro rfl
    refine ⟨(0, 0), ?_⟩
    exact (format1_isMinOn_iff hr hD₁ hM hnum 0 0).mpr ⟨rfl, rfl⟩

/-- Theorem 1 (`13-03-26.tex:323`, optimal value): when `α = 0`, the global infimum of Eq. (20)
is `0`. -/
theorem format1_probOptVal_of_attained {k r : ℕ} {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ}
    {p : Fin k → ℝ} {α : ℝ} {M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ}
    (hD₁ : D₁.PosDef) (hM : M.PosDef)
    (hnum : ∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α) (hα : α = 0) :
    probOptVal (fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦ format1Obj A₁ D₁ p α M uv.1 uv.2) = 0 := by
  subst hα
  have hmin : IsMinOn (fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦ format1Obj A₁ D₁ p 0 M uv.1 uv.2)
      Set.univ (0, 0) := by
    intro ⟨u, v⟩ _
    change format1Obj A₁ D₁ p 0 M 0 0 ≤ format1Obj A₁ D₁ p 0 M u v
    rw [format1Obj_zero_left, zero_div]
    exact format1Obj_nonneg hD₁.posSemidef hM.posSemidef hnum u v
  rw [probOptVal_eq_of_isMinOn hmin, format1Obj_zero_left, zero_div]

end FormatOne

section FormatThree

/-- Theorem 2 (`13-03-26.tex:375`, solution characterization): for `r > 0`, `D₁ ≻ 0`, `M ≻ 0`, and
nonnegative numerator `uᵀ A₁ u - 2 pᵀ u + vᵀ W₃ v - 2 qᵀ v + α ≥ 0`, a point
`(u_star, v_star, ω_star)` is a global minimizer of Eq. (21) if and only if `u_star = 0` and
`v_starᵀ W₃ v_star - 2 qᵀ v_star + α = 0` (with `ω_star ∈ ℝ^r` arbitrary). -/
theorem format3_isMinOn_iff {k s r : ℕ} (hr : 0 < r) {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ}
    {W₃ : Matrix (Fin s) (Fin s) ℝ} {p : Fin k → ℝ} {q : Fin s → ℝ} {α : ℝ}
    {M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ}
    (hD₁ : D₁.PosDef) (hM : M.PosDef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α)
    (u_star : Fin k → ℝ) (v_star : Fin s → ℝ) (ω_star : Fin r → ℝ) :
    IsMinOn (fun uvw : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
        format3Obj A₁ D₁ W₃ p q α M uvw.1 uvw.2.1 uvw.2.2)
      Set.univ (u_star, v_star, ω_star) ↔
      u_star = 0 ∧ v_star ⬝ᵥ W₃ *ᵥ v_star - 2 * (q ⬝ᵥ v_star) + α = 0 := by
  constructor
  · intro hmin
    have hα_nonneg : 0 ≤ α := by
      simpa using hnum 0 0
    have hm_nonneg : 0 ≤ format3Obj A₁ D₁ W₃ p q α M u_star v_star ω_star :=
      format3Obj_nonneg hD₁.posSemidef hM.posSemidef hnum u_star v_star ω_star
    have hm_zero : format3Obj A₁ D₁ W₃ p q α M u_star v_star ω_star = 0 := by
      by_contra hne
      have hm_pos : 0 < format3Obj A₁ D₁ W₃ p q α M u_star v_star ω_star :=
        lt_of_le_of_ne hm_nonneg (Ne.symm hne)
      let i₀ : Fin r := ⟨0, hr⟩
      let ω₀ : Fin r → ℝ := Pi.single i₀ 1
      let w₀ : Fin k ⊕ Fin s ⊕ Fin r → ℝ := Sum.elim 0 (Sum.elim 0 ω₀)
      have hw₀ : w₀ ≠ 0 := by
        intro h0
        have hi := congr_fun h0 (Sum.inr (Sum.inr i₀))
        simp [w₀, ω₀] at hi
      have hc_pos : 0 < w₀ ⬝ᵥ M *ᵥ w₀ := by
        simpa only [star_trivial] using hM.dotProduct_mulVec_pos hw₀
      set c := w₀ ⬝ᵥ M *ᵥ w₀
      set m := format3Obj A₁ D₁ W₃ p q α M u_star v_star ω_star
      let t : ℝ := α / (c * m) + 1
      have ht0 : 0 ≤ α / (c * m) := div_nonneg hα_nonneg (mul_pos hc_pos hm_pos).le
      have ht1 : 1 ≤ t := by linarith
      have htsq : α / (c * m) < t ^ 2 := by nlinarith
      have hmul : α < m * (c * t ^ 2) := by
        have h1 : α < t ^ 2 * (c * m) := (div_lt_iff₀ (mul_pos hc_pos hm_pos)).mp htsq
        linarith [show t ^ 2 * (c * m) = m * (c * t ^ 2) by ring]
      have hden : 0 < c * t ^ 2 + 1 := by positivity
      have hlt : format3Obj A₁ D₁ W₃ p q α M 0 0 (t • ω₀) < m := by
        rw [format3Obj_zero_zero_smul_ray]
        change α / (c * t ^ 2 + 1) < m
        rw [div_lt_iff₀ hden]
        nlinarith
      exact not_lt_of_ge (hmin (Set.mem_univ (0, 0, t • ω₀))) hlt
    rw [format3Obj_def] at hm_zero
    have hq_nonneg : 0 ≤
        (u_star ⬝ᵥ A₁ *ᵥ u_star - 2 * (p ⬝ᵥ u_star) +
            v_star ⬝ᵥ W₃ *ᵥ v_star - 2 * (q ⬝ᵥ v_star) + α) /
          ((Sum.elim u_star (Sum.elim v_star ω_star)) ⬝ᵥ M *ᵥ
            (Sum.elim u_star (Sum.elim v_star ω_star)) + 1) :=
      div_nonneg (hnum u_star v_star) (posSemidef_quad_add_one_pos hM.posSemidef _).le
    have hd_nonneg : 0 ≤ u_star ⬝ᵥ D₁ *ᵥ u_star := quad_posSemidef_nonneg hD₁.posSemidef u_star
    have hd_zero : u_star ⬝ᵥ D₁ *ᵥ u_star = 0 := by linarith
    have hu_star_zero : u_star = 0 := eq_zero_of_posDef_quad_eq_zero hD₁ hd_zero
    have hq_zero :
        (u_star ⬝ᵥ A₁ *ᵥ u_star - 2 * (p ⬝ᵥ u_star) +
            v_star ⬝ᵥ W₃ *ᵥ v_star - 2 * (q ⬝ᵥ v_star) + α) /
          ((Sum.elim u_star (Sum.elim v_star ω_star)) ⬝ᵥ M *ᵥ
            (Sum.elim u_star (Sum.elim v_star ω_star)) + 1) = 0 := by
      linarith
    rw [hu_star_zero] at hq_zero
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, zero_add] at hq_zero
    have hden_pos : 0 < (Sum.elim (0 : Fin k → ℝ) (Sum.elim v_star ω_star)) ⬝ᵥ
        M *ᵥ (Sum.elim 0 (Sum.elim v_star ω_star)) + 1 :=
      posSemidef_quad_add_one_pos hM.posSemidef _
    have hv_star_zero : v_star ⬝ᵥ W₃ *ᵥ v_star - 2 * (q ⬝ᵥ v_star) + α = 0 :=
      (div_eq_zero_iff.mp hq_zero).resolve_right hden_pos.ne'
    exact ⟨hu_star_zero, hv_star_zero⟩
  · rintro ⟨rfl, hv_star⟩ ⟨u, v, ω⟩ _
    change format3Obj A₁ D₁ W₃ p q α M 0 v_star ω_star ≤ format3Obj A₁ D₁ W₃ p q α M u v ω
    rw [format3Obj_zero_left, hv_star, zero_div]
    exact format3Obj_nonneg hD₁.posSemidef hM.posSemidef hnum u v ω

/-- Theorem 2 (`13-03-26.tex:375`, attainment criterion): for `r > 0`, `D₁ ≻ 0`, `M ≻ 0`, and
nonnegative numerator `uᵀ A₁ u - 2 pᵀ u + vᵀ W₃ v - 2 qᵀ v + α ≥ 0`, problem Eq. (21) is
attained if and only if there exists `v_star ∈ ℝ^s` such that
`v_starᵀ W₃ v_star - 2 qᵀ v_star + α = 0`. -/
theorem format3_isProbAttained_iff {k s r : ℕ} (hr : 0 < r) {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ}
    {W₃ : Matrix (Fin s) (Fin s) ℝ} {p : Fin k → ℝ} {q : Fin s → ℝ} {α : ℝ}
    {M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ}
    (hD₁ : D₁.PosDef) (hM : M.PosDef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) :
    IsProbAttained (fun uvw : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
        format3Obj A₁ D₁ W₃ p q α M uvw.1 uvw.2.1 uvw.2.2) ↔
      ∃ v_star : Fin s → ℝ, v_star ⬝ᵥ W₃ *ᵥ v_star - 2 * (q ⬝ᵥ v_star) + α = 0 := by
  rw [isProbAttained_iff]
  constructor
  · rintro ⟨⟨u_star, v_star, ω_star⟩, hmin⟩
    exact ⟨v_star, ((format3_isMinOn_iff hr hD₁ hM hnum u_star v_star ω_star).mp hmin).2⟩
  · rintro ⟨v_star, hv_star⟩
    refine ⟨(0, v_star, 0), ?_⟩
    exact (format3_isMinOn_iff hr hD₁ hM hnum 0 v_star 0).mpr ⟨rfl, hv_star⟩

/-- Theorem 2 (`13-03-26.tex:375`, optimal value): when Eq. (21) is attained, its global
infimum is `0`. -/
theorem format3_probOptVal_of_attained {k s r : ℕ} (hr : 0 < r)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} {W₃ : Matrix (Fin s) (Fin s) ℝ}
    {p : Fin k → ℝ} {q : Fin s → ℝ} {α : ℝ}
    {M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ}
    (hD₁ : D₁.PosDef) (hM : M.PosDef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α)
    (hatt : IsProbAttained (fun uvw : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
      format3Obj A₁ D₁ W₃ p q α M uvw.1 uvw.2.1 uvw.2.2)) :
    probOptVal (fun uvw : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
      format3Obj A₁ D₁ W₃ p q α M uvw.1 uvw.2.1 uvw.2.2) = 0 := by
  rw [isProbAttained_iff] at hatt
  rcases hatt with ⟨⟨u_star, v_star, ω_star⟩, hmin⟩
  rcases (format3_isMinOn_iff hr hD₁ hM hnum u_star v_star ω_star).mp hmin with ⟨hu_star, hv_star⟩
  rw [probOptVal_eq_of_isMinOn hmin, hu_star, format3Obj_zero_left, hv_star, zero_div]

end FormatThree

end Papers.arxiv_2610_22880
