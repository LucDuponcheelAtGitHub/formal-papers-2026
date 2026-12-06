module

public import Papers.arxiv_2606_14717.NetworkSchrodinger

/-!
# Recoverable Complete Networks and Rank-One Perturbation M-Matrices

Formalization of Section 4 of Carmona, Encinas, Patra, and Sivakumar,
*The $M$-matrix group inverse problem for recoverable complete networks* (`arXiv:2606.14717v1`):

1. **Neighborhood and star-complete transformations**: `neighborhoodConductance`,
   `neighborhoodNetwork`, and Proposition 4.1 (`exists_star_transformation_iff`) characterizing
   complete networks induced by star-complete transformations via product conductances
   `c(x, y) = α(x) α(y)`.
2. **Recoverable complete networks**: Definition 4.2 (`IsRecoverableComplete`), universal
   recoverability on `3` vertices (`isRecoverableComplete_of_card_eq_three`), the cross-ratio
   characterization for `≥ 4` vertices (`isRecoverableComplete_iff_cross_ratio_of_four_le_card`),
   uniqueness of the generating weight for `≥ 3` vertices (`unique_generator_of_three_le_card`), and
   non-uniqueness on `2` vertices (`exists_ne_generator_of_card_eq_two`).
3. **Schrödinger M-matrices on recoverable complete networks**: `recoverableSchrodingerMatrix`
   (`𝐋̂(c, w) = D - c cᵀ`, `\eqref{Schr2}`) and Proposition 4.3
   (`symmetric_mMatrix_three_eq_diagonal_sub_vecMulVec`) showing every `3 × 3` symmetric M-matrix
   with negative off-diagonal entries is a rank-one perturbation of a positive diagonal matrix.
4. **Group inverse formula and M-property characterization**: repaired Lemma 4.4
   (`drazinInverse_sub_vecMulVec`), Lemma 4.5 (`drazinInverse_recoverableSchrodingerMatrix_apply`),
   Example 4.6, Theorem 4.7 (`isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff`),
   Remark 4.8, Corollary 4.9 (`isMMatrix_drazinInverse_recoverableSchrodingerMatrix_of_smul`),
   Corollary 4.10 (`isMMatrix_drazinInverse_recoverableLaplacian_iff`), Remark 4.11 with its
   counterexample (`not_isMMatrix_drazinInverse_recoverableLaplacian_of_large_gap`), and
   Corollary 4.12 (`isMMatrix_drazinInverse_recoverableLaplacian_of_max_le_two_min`).

## Main declarations

* `Papers.arxiv_2606_14717.neighborhoodConductance`,
  `Papers.arxiv_2606_14717.neighborhoodNetwork`
* `Papers.arxiv_2606_14717.exists_star_transformation_iff`
* `Papers.arxiv_2606_14717.IsRecoverableComplete`
* `Papers.arxiv_2606_14717.recoverableSchrodingerMatrix`
* `Papers.arxiv_2606_14717.symmetric_mMatrix_three_eq_diagonal_sub_vecMulVec`
* `Papers.arxiv_2606_14717.drazinInverse_sub_vecMulVec`
* `Papers.arxiv_2606_14717.drazinInverse_recoverableSchrodingerMatrix_apply`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableLaplacian_iff`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableLaplacian_of_max_le_two_min`

## Source correspondence

Corresponds to `complete.tex` (`arXiv:2606.14717v1`), Section 4:
* `\label{recov}` (Proposition 4.1): `exists_star_transformation_iff`.
* Definition 4.2 & lines 385–387: `IsRecoverableComplete`,
  `isRecoverableComplete_of_card_eq_three`, `isRecoverableComplete_iff_cross_ratio_of_four_le_card`,
  `unique_generator_of_three_le_card`, `exists_ne_generator_of_card_eq_two`.
* `\eqref{Schr2}` & Proposition 4.3: `recoverableSchrodingerMatrix`,
  `recoverableSchrodingerMatrix_eq_schrodingerMatrix`,
  `symmetric_mMatrix_three_eq_diagonal_sub_vecMulVec`.
* `\label{bakres}` (Lemma 4.4): `drazinInverse_sub_vecMulVec` (repaired with
  `b ∈ Set.range A.mulVec` and `b ⬝ᵥ (drazinInverse A *ᵥ b) = 1`; see
  `README.md#formalization-notes`).
* `\label{groupinv}` (Lemma 4.5): `drazinInverse_recoverableSchrodingerMatrix_apply`.
* Example 4.6, `\label{complete:inverse}` (Theorem 4.7), Remark 4.8, `\label{posmultiple}`
  (Corollary 4.9), `\label{complete-M-c}` (Corollary 4.10), Remark 4.11, and Corollary 4.12.

## Formalization Notes

* `Lemma \ref{bakres}` (`complete.tex`, lines 438–442): omits the column-space hypothesis
  `b ∈ Set.range A.mulVec` and normalization `b ⬝ᵥ (A^\# b) = 1` from Baksalary–Baksalary–Trenkler
  (2003, Theorem 2.1). Formalized in `drazinInverse_sub_vecMulVec` with both hypotheses; see
  `README.md#formalization-notes` for explicit `Fin 2` counterexamples.
-/

@[expose] public section

open scoped Matrix
open Finset

namespace Papers.arxiv_2606_14717

/-! ### 1. Neighborhood transformation and star-complete characterization -/

section NeighborhoodTransformation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conductance `c^{x₀}` on `V \ {x₀}` obtained by the neighborhood transformation at `x₀`. -/
noncomputable def neighborhoodConductance (c : V → V → ℝ) (x₀ : V)
    (x y : {z : V // z ≠ x₀}) : ℝ :=
  if x = y then 0
  else c x.1 y.1 + c x.1 x₀ * c x₀ y.1 / ∑ z : V, c x₀ z

/-- Evaluation of `neighborhoodConductance` at distinct vertices. -/
@[simp, grind =]
theorem neighborhoodConductance_apply_ne (c : V → V → ℝ) (x₀ : V) {x y : {z : V // z ≠ x₀}}
    (hxy : x ≠ y) :
    neighborhoodConductance c x₀ x y =
      c x.1 y.1 + c x.1 x₀ * c x₀ y.1 / ∑ z : V, c x₀ z := by
  simp [neighborhoodConductance, hxy]

/-- Diagonal entries of `neighborhoodConductance` vanish. -/
@[simp, grind =]
theorem neighborhoodConductance_self (c : V → V → ℝ) (x₀ : V) (x : {z : V // z ≠ x₀}) :
    neighborhoodConductance c x₀ x x = 0 := by
  simp [neighborhoodConductance]

/-- Neighborhood transformation of a connected network `Γ` on `≥ 3` vertices yields a connected
network on `V \ {x₀}`. -/
noncomputable def neighborhoodNetwork (Γ : Network V) (hcard : 3 ≤ Fintype.card V) (x₀ : V) :
    Network {z : V // z ≠ x₀} := by
  have hdeg : 0 < ∑ z : V, Γ.conductance x₀ z := Γ.degreeFn_pos (by omega) x₀
  refine Network.ofConductance (neighborhoodConductance Γ.conductance x₀) ?_ ?_
    (fun x ↦ neighborhoodConductance_self _ _ x) ?_
  · intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [neighborhoodConductance_apply_ne _ _ hxy, neighborhoodConductance_apply_ne _ _ hyx]
      rw [Γ.conductance_symm x.1 y.1, Γ.conductance_symm x.1 x₀, Γ.conductance_symm x₀ y.1,
        mul_comm (Γ.conductance y.1 x₀)]
  · intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [neighborhoodConductance_apply_ne _ _ hxy]
      exact add_nonneg (Γ.conductance_nonneg x.1 y.1)
        (div_nonneg (mul_nonneg (Γ.conductance_nonneg x.1 x₀) (Γ.conductance_nonneg x₀ y.1))
          hdeg.le)
  · have : Nonempty {z : V // z ≠ x₀} := by
      obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x₀
      exact ⟨⟨y, hy⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := Γ.connected u.1 v.1
    have hadj_bridge : ∀ {a b : V} (ha : a ≠ x₀) (hb : b ≠ x₀), a ≠ b →
        (Γ.graph.Adj a b ∨ (Γ.graph.Adj a x₀ ∧ Γ.graph.Adj x₀ b)) →
        0 < neighborhoodConductance Γ.conductance x₀ ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb hab_ne hstep
      have hab : (⟨a, ha⟩ : {z : V // z ≠ x₀}) ≠ ⟨b, hb⟩ :=
        fun h ↦ hab_ne (congrArg Subtype.val h)
      rw [neighborhoodConductance_apply_ne _ _ hab]
      rcases hstep with h1 | ⟨h1, h2⟩
      · exact add_pos_of_pos_of_nonneg (Γ.conductance_pos_of_adj h1)
          (div_nonneg (mul_nonneg (Γ.conductance_nonneg a x₀) (Γ.conductance_nonneg x₀ b)) hdeg.le)
      · exact add_pos_of_nonneg_of_pos (Γ.conductance_nonneg a b)
          (div_pos (mul_pos (Γ.conductance_pos_of_adj h1) (Γ.conductance_pos_of_adj h2)) hdeg)
    let G' : SimpleGraph {z : V // z ≠ x₀} :=
      { Adj := fun x y ↦ 0 < neighborhoodConductance Γ.conductance x₀ x y
        symm := ⟨fun x y h ↦ by
          by_cases hxy : x = y
          · subst hxy; simp at h
          · have hyx : y ≠ x := Ne.symm hxy
            simp only [neighborhoodConductance_apply_ne _ _ hxy,
              neighborhoodConductance_apply_ne _ _ hyx] at h ⊢
            rw [Γ.conductance_symm y.1 x.1, Γ.conductance_symm y.1 x₀, Γ.conductance_symm x₀ x.1,
              mul_comm (Γ.conductance x₀ y.1)]
            exact h⟩
        loopless := ⟨fun x h ↦ by simp at h⟩ }
    have hwalk : ∀ {a b : V} (p : Γ.graph.Walk a b),
        (∀ (ha : a ≠ x₀) (hb : b ≠ x₀), G'.Reachable ⟨a, ha⟩ ⟨b, hb⟩) ∧
        (a = x₀ → ∀ {u₀ : V} (hu₀ : u₀ ≠ x₀) (hb : b ≠ x₀),
          Γ.graph.Adj u₀ a → G'.Reachable ⟨u₀, hu₀⟩ ⟨b, hb⟩) := by
      intro a b p
      induction p with
      | nil =>
        refine ⟨fun ha hb ↦ SimpleGraph.Reachable.rfl, fun hax u₀ hu₀ hb hadj ↦ ?_⟩
        subst hax
        exact absurd rfl hb
      | @cons a m b ham pmb ih =>
        refine ⟨fun ha hb ↦ ?_, fun hax u₀ hu₀ hb hadj ↦ ?_⟩
        · by_cases hm : m = x₀
          · exact ih.2 hm ha hb ham
          · exact (SimpleGraph.Adj.reachable
              (hadj_bridge ha hm (Γ.graph.ne_of_adj ham) (Or.inl ham))).trans (ih.1 hm hb)
        · subst a
          have hm : m ≠ x₀ := (Γ.graph.ne_of_adj ham).symm
          by_cases hum : u₀ = m
          · subst hum; exact ih.1 hm hb
          · exact (SimpleGraph.Adj.reachable
              (hadj_bridge hu₀ hm hum (Or.inr ⟨hadj, ham⟩))).trans (ih.1 hm hb)
    exact (hwalk w).1 u.2 v.2

/-- **Proposition 4.1**: a complete conductance `cHat` on `K` arises from a
star-complete transformation at the center `none` of a star network on `Option K` if and only if
there exists a positive function `α : K → ℝ` such that `cHat x y = α x * α y` for all `x ≠ y`. -/
theorem exists_star_transformation_iff {K : Type*} [Fintype K] (cHat : K → K → ℝ) :
    (∃ s : K → ℝ, IsPosFn s ∧ ∀ x y : K, x ≠ y →
      cHat x y = s x * s y / ∑ z : K, s z) ↔
      ∃ α : K → ℝ, IsPosFn α ∧ ∀ x y : K, x ≠ y → cHat x y = α x * α y := by
  constructor
  · rintro ⟨s, hs, hfac⟩
    by_cases hK : Nonempty K
    · obtain ⟨x₀⟩ := hK
      have hsum_pos : 0 < ∑ z : K, s z :=
        Finset.sum_pos (fun z _ ↦ hs z) ⟨x₀, Finset.mem_univ x₀⟩
      let S := Real.sqrt (∑ z : K, s z)
      have hS : 0 < S := Real.sqrt_pos.mpr hsum_pos
      refine ⟨fun x ↦ s x / S, fun x ↦ div_pos (hs x) hS, fun x y hxy ↦ ?_⟩
      rw [hfac x y hxy, div_mul_div_comm, ← sq, Real.sq_sqrt hsum_pos.le]
    · have : IsEmpty K := not_nonempty_iff.mp hK
      exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  · rintro ⟨α, hα, hfac⟩
    by_cases hK : Nonempty K
    · obtain ⟨x₀⟩ := hK
      let T := ∑ z : K, α z
      have hT : 0 < T := Finset.sum_pos (fun z _ ↦ hα z) ⟨x₀, Finset.mem_univ x₀⟩
      refine ⟨fun x ↦ T * α x, fun x ↦ mul_pos hT (hα x), fun x y hxy ↦ ?_⟩
      have hsum : ∑ z : K, T * α z = T * T := by rw [← Finset.mul_sum]
      rw [hsum, hfac x y hxy]
      field_simp [hT.ne']
    · have : IsEmpty K := not_nonempty_iff.mp hK
      exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩

/-! ### 2. Recoverable complete networks -/

/-- **Definition 4.2**: a complete conductance `cHat : V → V → ℝ` is *recoverable* if it is
symmetric, zero on the diagonal, positive off the diagonal, and satisfies `cHat x y = c x * c y`
for all `x ≠ y` for some positive function `c : V → ℝ`. -/
def IsRecoverableComplete {V : Type*} (cHat : V → V → ℝ) : Prop :=
  (∀ x y : V, cHat x y = cHat y x) ∧ (∀ x : V, cHat x x = 0) ∧
    (∀ x y : V, x ≠ y → 0 < cHat x y) ∧
    ∃ c : V → ℝ, IsPosFn c ∧ ∀ x y : V, x ≠ y → cHat x y = c x * c y

/-- Definitional expansion of `IsRecoverableComplete`. -/
theorem isRecoverableComplete_def {V : Type*} (cHat : V → V → ℝ) :
    IsRecoverableComplete cHat ↔
      (∀ x y : V, cHat x y = cHat y x) ∧ (∀ x : V, cHat x x = 0) ∧
        (∀ x y : V, x ≠ y → 0 < cHat x y) ∧
        ∃ c : V → ℝ, IsPosFn c ∧ ∀ x y : V, x ≠ y → cHat x y = c x * c y := Iff.rfl

omit [DecidableEq V] in
/-- Every complete conductance on `3` vertices is recoverable (Section 4, line 385). -/
theorem isRecoverableComplete_of_card_eq_three
    (hcard : Fintype.card V = 3) (cHat : V → V → ℝ)
    (hsymm : ∀ x y, cHat x y = cHat y x) (hdiag : ∀ x, cHat x x = 0)
    (hpos : ∀ x y, x ≠ y → 0 < cHat x y) :
    IsRecoverableComplete cHat := by
  refine ⟨hsymm, hdiag, hpos, ?_⟩
  let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let a₁₂ := cHat (e 0) (e 1)
  let a₁₃ := cHat (e 0) (e 2)
  let a₂₃ := cHat (e 1) (e 2)
  have h₁₂ : 0 < a₁₂ := hpos _ _ (e.injective.ne (by decide))
  have h₁₃ : 0 < a₁₃ := hpos _ _ (e.injective.ne (by decide))
  have h₂₃ : 0 < a₂₃ := hpos _ _ (e.injective.ne (by decide))
  let cFin : Fin 3 → ℝ := fun i ↦
    if i = 0 then Real.sqrt (a₁₂ * a₁₃ / a₂₃)
    else if i = 1 then Real.sqrt (a₁₂ * a₂₃ / a₁₃)
    else Real.sqrt (a₁₃ * a₂₃ / a₁₂)
  refine ⟨fun x ↦ cFin (e.symm x), fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · dsimp only
    have hlt := (e.symm x).isLt
    match h : (e.symm x).val with
    | 0 =>
        have h0 : e.symm x = 0 := Fin.ext h
        rw [h0]; simp [cFin, Real.sqrt_pos, h₁₂, h₁₃, h₂₃]
    | 1 =>
        have h1 : e.symm x = 1 := Fin.ext h
        rw [h1]; simp [cFin, Real.sqrt_pos, h₁₂, h₁₃, h₂₃]
    | 2 =>
        have h2 : e.symm x = 2 := Fin.ext h
        rw [h2]; simp [cFin, Real.sqrt_pos, h₁₂, h₁₃, h₂₃]
    | n + 3 => omega
  · dsimp only
    have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    have hsqrt : ∀ {u v w : ℝ}, 0 < u → 0 < v → 0 < w →
        Real.sqrt (u * v / w) * Real.sqrt (u * w / v) = u := by
      intro u v w hu hv hw
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hu.le hv.le) hw.le)]
      have hv' : (u * v / w) * (u * w / v) = u ^ 2 := by field_simp [hv.ne', hw.ne']
      rw [hv', Real.sqrt_sq hu.le]
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    have hlt_x := (e.symm x).isLt
    have hlt_y := (e.symm y).isLt
    match hix : (e.symm x).val, hjy : (e.symm y).val with
    | 0, 0 => exact absurd (Fin.ext (hix.trans hjy.symm)) hne
    | 0, 1 =>
        have hi : e.symm x = 0 := Fin.ext hix
        have hj : e.symm y = 1 := Fin.ext hjy
        rw [← hx, ← hy, hi, hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp only [cFin, ↓reduceIte]
        exact (hsqrt h₁₂ h₁₃ h₂₃).symm
    | 0, 2 =>
        have hi : e.symm x = 0 := Fin.ext hix
        have hj : e.symm y = 2 := Fin.ext hjy
        rw [← hx, ← hy, hi, hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp only [cFin, ↓reduceIte, Fin.reduceEq, mul_comm a₁₂ a₁₃]
        exact (hsqrt h₁₃ h₁₂ h₂₃).symm
    | 1, 0 =>
        have hi : e.symm x = 1 := Fin.ext hix
        have hj : e.symm y = 0 := Fin.ext hjy
        rw [← hx, ← hy, hi, hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsymm]
        simp only [cFin, ↓reduceIte, one_ne_zero]
        rw [mul_comm]
        exact (hsqrt h₁₂ h₁₃ h₂₃).symm
    | 1, 1 => exact absurd (Fin.ext (hix.trans hjy.symm)) hne
    | 1, 2 =>
        have hi : e.symm x = 1 := Fin.ext hix
        have hj : e.symm y = 2 := Fin.ext hjy
        rw [← hx, ← hy, hi, hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp only [cFin, ↓reduceIte, Fin.reduceEq, mul_comm a₁₂ a₂₃, mul_comm a₁₃ a₂₃]
        exact (hsqrt h₂₃ h₁₂ h₁₃).symm
    | 2, 0 =>
        have hi : e.symm x = 2 := Fin.ext hix
        have hj : e.symm y = 0 := Fin.ext hjy
        rw [← hx, ← hy, hi, hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsymm]
        simp only [cFin, ↓reduceIte, Fin.reduceEq, mul_comm a₁₂ a₁₃]
        rw [mul_comm]
        exact (hsqrt h₁₃ h₁₂ h₂₃).symm
    | 2, 1 =>
        have hi : e.symm x = 2 := Fin.ext hix
        have hj : e.symm y = 1 := Fin.ext hjy
        rw [← hx, ← hy, hi, hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsymm]
        simp only [cFin, ↓reduceIte, Fin.reduceEq, mul_comm a₁₂ a₂₃, mul_comm a₁₃ a₂₃]
        rw [mul_comm]
        exact (hsqrt h₂₃ h₁₂ h₁₃).symm
    | 2, 2 => exact absurd (Fin.ext (hix.trans hjy.symm)) hne
    | n + 3, _ => omega
    | _, n + 3 => omega

omit [DecidableEq V] in
/-- Cross-ratio characterization of recoverability for `|V| ≥ 4` (Section 4, line 386):
`cHat` is recoverable iff `cHat x y * cHat u v = cHat x u * cHat v y` for any four distinct
vertices `x, y, u, v`. -/
theorem isRecoverableComplete_iff_cross_ratio_of_four_le_card
    (hcard : 4 ≤ Fintype.card V) (cHat : V → V → ℝ)
    (hsymm : ∀ x y, cHat x y = cHat y x) (hdiag : ∀ x, cHat x x = 0)
    (hpos : ∀ x y, x ≠ y → 0 < cHat x y) :
    IsRecoverableComplete cHat ↔
      ∀ x y u v : V, x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
        cHat x y * cHat u v = cHat x u * cHat v y := by
  classical
  constructor
  · rintro ⟨_, _, _, c, _, hfac⟩ x y u v hxy hxu hxv hyu hyv huv
    rw [hfac x y hxy, hfac u v huv, hfac x u hxu, hfac v y hyv.symm]
    ring
  · intro hcr
    refine ⟨hsymm, hdiag, hpos, ?_⟩
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let x₀ := e ⟨0, by omega⟩
    let x₁ := e ⟨1, by omega⟩
    let x₂ := e ⟨2, by omega⟩
    have h01 : x₀ ≠ x₁ := e.injective.ne (by simp [Fin.ext_iff])
    have h02 : x₀ ≠ x₂ := e.injective.ne (by simp [Fin.ext_iff])
    have h12 : x₁ ≠ x₂ := e.injective.ne (by simp [Fin.ext_iff])
    let c₀ := Real.sqrt (cHat x₀ x₁ * cHat x₀ x₂ / cHat x₁ x₂)
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr
      (div_pos (mul_pos (hpos x₀ x₁ h01) (hpos x₀ x₂ h02)) (hpos x₁ x₂ h12))
    have hc₀_sq : c₀ ^ 2 = cHat x₀ x₁ * cHat x₀ x₂ / cHat x₁ x₂ :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (hpos x₀ x₁ h01).le (hpos x₀ x₂ h02).le)
        (hpos x₁ x₂ h12).le)
    let c : V → ℝ := fun x ↦ if x = x₀ then c₀ else cHat x₀ x / c₀
    refine ⟨c, fun x ↦ ?_, fun y z hyz ↦ ?_⟩
    · by_cases hx : x = x₀
      · simp [c, hx, hc₀_pos]
      · simp only [c, hx, ↓reduceIte]
        exact div_pos (hpos x₀ x (Ne.symm hx)) hc₀_pos
    · by_cases hy : y = x₀
      · subst hy
        simp [c, hyz.symm, mul_div_cancel₀ _ hc₀_pos.ne']
      · by_cases hz : z = x₀
        · subst hz
          simp [c, hy, div_mul_cancel₀ _ hc₀_pos.ne', hsymm y x₀]
        · simp only [c, hy, hz, ↓reduceIte]
          have hgoal : cHat x₀ y * cHat x₀ z * cHat x₁ x₂ =
              cHat x₀ x₁ * cHat x₀ x₂ * cHat y z := by
            by_cases hy1 : y = x₁
            · subst hy1
              by_cases hz2 : z = x₂
              · subst hz2; ring
              · have hstep := hcr x₀ z x₂ x₁ (Ne.symm hz) h02 h01 hz2 (Ne.symm hyz) h12.symm
                rw [hsymm x₂ x₁] at hstep
                linear_combination cHat x₀ x₁ * hstep
            · by_cases hy2 : y = x₂
              · subst hy2
                by_cases hz1 : z = x₁
                · subst hz1; rw [hsymm x₂ x₁]; ring
                · have hstep := hcr x₀ z x₁ x₂ (Ne.symm hz) h01 h02 hz1 (Ne.symm hyz) h12
                  linear_combination cHat x₀ x₂ * hstep
              · have hstep1 := hcr x₀ y x₁ x₂ (Ne.symm hy) h01 h02 hy1 hy2 h12
                by_cases hz1 : z = x₁
                · subst hz1
                  have hstep1a := hcr x₀ y x₂ x₁ (Ne.symm hy) h02 h01 hy2 hy1 h12.symm
                  rw [hsymm x₂ x₁, hsymm x₁ y] at hstep1a
                  linear_combination cHat x₀ x₁ * hstep1a
                · by_cases hz2 : z = x₂
                  · subst hz2
                    rw [hsymm x₂ y] at hstep1
                    linear_combination cHat x₀ x₂ * hstep1
                  · have heq2 : cHat x₀ z * cHat x₂ y = cHat x₀ x₂ * cHat y z :=
                      hcr x₀ z x₂ y (Ne.symm hz) h02 (Ne.symm hy)
                        hz2 hyz.symm (Ne.symm hy2)
                    calc cHat x₀ y * cHat x₀ z * cHat x₁ x₂
                        = cHat x₀ z * (cHat x₀ y * cHat x₁ x₂) := by ring
                      _ = cHat x₀ z * (cHat x₀ x₁ * cHat x₂ y) := by rw [hstep1]
                      _ = cHat x₀ x₁ * (cHat x₀ z * cHat x₂ y) := by ring
                      _ = cHat x₀ x₁ * (cHat x₀ x₂ * cHat y z) := by rw [heq2]
                      _ = cHat x₀ x₁ * cHat x₀ x₂ * cHat y z := by ring
          have h01_ne : cHat x₀ x₁ ≠ 0 := (hpos x₀ x₁ h01).ne'
          have h02_ne : cHat x₀ x₂ ≠ 0 := (hpos x₀ x₂ h02).ne'
          have h12_ne : cHat x₁ x₂ ≠ 0 := (hpos x₁ x₂ h12).ne'
          calc cHat y z
              = (cHat x₀ y * cHat x₀ z) / (cHat x₀ x₁ * cHat x₀ x₂ / cHat x₁ x₂) := by
                  field_simp [h01_ne, h02_ne, h12_ne]
                  linarith
            _ = (cHat x₀ y * cHat x₀ z) / (c₀ ^ 2) := by rw [hc₀_sq]
            _ = cHat x₀ y / c₀ * (cHat x₀ z / c₀) := by ring

omit [DecidableEq V] in
/-- Uniqueness of the positive generating function `c` for recoverable complete networks on `≥ 3`
vertices (Section 4, line 387). -/
theorem unique_generator_of_three_le_card
    (hcard : 3 ≤ Fintype.card V) {c c' : V → ℝ} (hc : IsPosFn c) (hc' : IsPosFn c')
    (heq : ∀ x y : V, x ≠ y → c x * c y = c' x * c' y) :
    c = c' := by
  classical
  ext x
  obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x
  have hlt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hz
  obtain ⟨hzx, hzy⟩ := hz
  have h1 := heq x y (Ne.symm hyx)
  have h2 := heq x z (Ne.symm hzx)
  have h3 := heq y z (Ne.symm hzy)
  have hsq : c x ^ 2 = c' x ^ 2 := by
    have hy_ne : c y ≠ 0 := (hc y).ne'
    have hz_ne : c z ≠ 0 := (hc z).ne'
    have hy'_ne : c' y ≠ 0 := (hc' y).ne'
    have hz'_ne : c' z ≠ 0 := (hc' z).ne'
    calc c x ^ 2 = (c x * c y) * (c x * c z) / (c y * c z) := by field_simp [hy_ne, hz_ne]
      _ = (c' x * c' y) * (c' x * c' z) / (c' y * c' z) := by rw [h1, h2, h3]
      _ = c' x ^ 2 := by field_simp [hy'_ne, hz'_ne]
  nlinarith [hc x, hc' x]

omit [DecidableEq V] in
/-- Non-uniqueness on `2` vertices (digon): scaling one coordinate by `2` and the other by `1 / 2`
preserves `c x * c y` for `x ≠ y` (Section 4, line 387). -/
theorem exists_ne_generator_of_card_eq_two
    (hcard : Fintype.card V = 2) {c : V → ℝ} (hc : IsPosFn c) :
    ∃ c' : V → ℝ, IsPosFn c' ∧ c' ≠ c ∧ ∀ x y : V, x ≠ y → c' x * c' y = c x * c y := by
  classical
  let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let c' : V → ℝ := fun x ↦ if e.symm x = 0 then 2 * c x else (1 / 2) * c x
  refine ⟨c', fun x ↦ ?_, fun h0 ↦ ?_, fun x y hxy ↦ ?_⟩
  · by_cases hx : e.symm x = 0 <;> simp [c', hx, hc x]
  · have hval := congrFun h0 (e 0)
    simp only [c', Equiv.symm_apply_apply, ↓reduceIte] at hval
    linarith [hc (e 0)]
  · have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    by_cases hx0 : e.symm x = 0 <;> by_cases hy0 : e.symm y = 0
    · exact absurd (hx0.trans hy0.symm) hne
    · simp only [c', hx0, hy0, ↓reduceIte]; ring
    · simp only [c', hx0, hy0, ↓reduceIte]; ring
    · have h1 : e.symm x = 1 := by
        revert hx0; generalize e.symm x = a; fin_cases a <;> simp
      have h2 : e.symm y = 1 := by
        revert hy0; generalize e.symm y = b; fin_cases b <;> simp
      exact absurd (h1.trans h2.symm) hne

end NeighborhoodTransformation

/-! ### 3. Recoverable complete Schrödinger M-matrices \eqref{Schr2} and Proposition 4.3 -/

section RecoverableMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix `𝐋̂(c, w) = D - c cᵀ` (\eqref{Schr2}) of the singular, symmetric, irreducible
Schrödinger operator on a recoverable complete network with edge conductances `c i * c j` and
positive nullvector `w`, where `α = c ⬝ᵥ w` and `D = diag(α c_i / w_i)`. -/
noncomputable def recoverableSchrodingerMatrix (c w : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (c ⬝ᵥ w) * c i / w i) - Matrix.vecMulVec c c

/-- Definitional expansion of `recoverableSchrodingerMatrix`. -/
theorem recoverableSchrodingerMatrix_def (c w : ι → ℝ) :
    recoverableSchrodingerMatrix c w =
      Matrix.diagonal (fun i ↦ (c ⬝ᵥ w) * c i / w i) - Matrix.vecMulVec c c := rfl

/-- Entrywise evaluation of `recoverableSchrodingerMatrix c w`. -/
@[simp, grind =]
theorem recoverableSchrodingerMatrix_apply (c w : ι → ℝ) (i j : ι) :
    recoverableSchrodingerMatrix c w i j =
      (if i = j then (c ⬝ᵥ w) * c i / w i else 0) - c i * c j := by
  simp [recoverableSchrodingerMatrix_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `recoverableSchrodingerMatrix c w` is symmetric. -/
theorem recoverableSchrodingerMatrix_isSymm (c w : ι → ℝ) :
    (recoverableSchrodingerMatrix c w).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, mul_comm]

/-- `recoverableSchrodingerMatrix c w` is a Z-matrix whenever `c ≥ 0`. -/
theorem recoverableSchrodingerMatrix_isZMatrix {c w : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (recoverableSchrodingerMatrix c w).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  simp [hij, mul_nonneg (hc i) (hc j)]

/-- `recoverableSchrodingerMatrix c w` annihilates `w` whenever `w i ≠ 0`. -/
theorem recoverableSchrodingerMatrix_mulVec_weight {c w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    recoverableSchrodingerMatrix c w *ᵥ w = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, recoverableSchrodingerMatrix_apply, Pi.zero_apply]
  have hsplit : ∑ j : ι, ((if i = j then (∑ k, c k * w k) * c i / w i else 0) - c i * c j) * w j =
      (∑ j : ι, (if i = j then (∑ k, c k * w k) * c i / w i else 0) * w j) -
        ∑ j : ι, c i * c j * w j := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    div_mul_cancel₀ _ (hw i)]
  have hsum : ∑ j : ι, c i * c j * w j = c i * ∑ k : ι, c k * w k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- `recoverableSchrodingerMatrix c w` is a singular, symmetric M-matrix whenever `c, w > 0`
and `Nonempty ι`. -/
theorem recoverableSchrodingerMatrix_isSingularMMatrix [Nonempty ι] {c w : ι → ℝ}
    (hc : IsPosFn c) (hw : IsPosFn w) :
    (recoverableSchrodingerMatrix c w).IsSingularMMatrix := by
  have hZ := recoverableSchrodingerMatrix_isZMatrix (w := w) (fun i ↦ (hc i).le)
  exact hZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero
    ⟨w, hw, recoverableSchrodingerMatrix_mulVec_weight (fun i ↦ (hw i).ne')⟩

/-- `recoverableSchrodingerMatrix c w` is positive semidefinite for `c, w > 0` and `Nonempty ι`. -/
theorem recoverableSchrodingerMatrix_posSemidef [Nonempty ι] {c w : ι → ℝ}
    (hc : IsPosFn c) (hw : IsPosFn w) :
    (recoverableSchrodingerMatrix c w).PosSemidef :=
  ((isMMatrix_iff_isZMatrix_and_posSemidef (recoverableSchrodingerMatrix_isSymm c w)).mp
    (recoverableSchrodingerMatrix_isSingularMMatrix hc hw).isMMatrix).2

/-- Identification of `recoverableSchrodingerMatrix c w` with
`Γ.schrodingerMatrix (Γ.doobPotential w)` on the complete network `Γ` with conductances
`c i * c j` (`i ≠ j`). -/
theorem recoverableSchrodingerMatrix_eq_schrodingerMatrix [Nonempty ι]
    {c w : ι → ℝ} (hc : IsPosFn c) (hw : IsPosFn w) :
    let Γ : Network ι := Network.ofConductance (fun i j ↦ if i = j then 0 else c i * c j)
      (fun i j ↦ by by_cases hij : i = j <;> simp [hij, Ne.symm, mul_comm])
      (fun i j ↦ by by_cases hij : i = j <;> simp [hij, mul_nonneg (hc i).le (hc j).le])
      (fun i ↦ by simp)
      (by
        refine ⟨fun u v ↦ ?_⟩
        by_cases huv : u = v
        · subst huv; exact SimpleGraph.Reachable.rfl
        · exact SimpleGraph.Adj.reachable (by
            change (0 : ℝ) < (if u = v then 0 else c u * c v)
            simp [huv, mul_pos (hc u) (hc v)]))
    recoverableSchrodingerMatrix c w = Γ.schrodingerMatrix (Γ.doobPotential w) := by
  intro Γ
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [recoverableSchrodingerMatrix_apply, ↓reduceIte, Network.schrodingerMatrix_apply,
      Γ.doobPotential_eq_neg_degreeFn_add hw]
    have hsum : ∑ y : ι, Γ.conductance i y * w y = c i * ((c ⬝ᵥ w) - c i * w i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Γ, Network.ofConductance_conductance, ↓reduceIte, zero_mul, zero_add, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ y ∈ Finset.univ.erase i, (if i = y then 0 else c i * c y) * w y =
          ∑ y ∈ Finset.univ.erase i, c i * (c y * w y) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hiy : i ≠ y := (Finset.ne_of_mem_erase hy).symm
        simp [hiy, mul_assoc]
      rw [hrest, add_sub_cancel_left, Finset.mul_sum]
    rw [hsum]
    have hwi : w i ≠ 0 := (hw i).ne'
    field_simp [hwi]
    ring
  · simp [hij, Γ, Network.ofConductance_conductance]

/-- **Proposition 4.3**: every `3 × 3` real symmetric M-matrix `A` with negative off-diagonal
entries can be written as `A = diagonal d - vecMulVec c c` for positive vectors `c, d : Fin 3 → ℝ`
(`c` unique up to sign), and `A` is singular if and only if `c ⬝ᵥ ((diagonal d)⁻¹ *ᵥ c) = 1`, in
which case `x = (diagonal d)⁻¹ *ᵥ c` is strictly positive and satisfies `A *ᵥ x = 0`. -/
theorem symmetric_mMatrix_three_eq_diagonal_sub_vecMulVec {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : A.IsSymm) (hM : A.IsMMatrix) (hoff : ∀ i j : Fin 3, i ≠ j → A i j < 0) :
    ∃ (c d : Fin 3 → ℝ), IsPosFn c ∧ IsPosFn d ∧
      A = Matrix.diagonal d - Matrix.vecMulVec c c ∧
      (A.det = 0 ↔ c ⬝ᵥ ((Matrix.diagonal d)⁻¹ *ᵥ c) = 1) ∧
      (A.det = 0 → IsPosFn ((Matrix.diagonal d)⁻¹ *ᵥ c) ∧
        A *ᵥ ((Matrix.diagonal d)⁻¹ *ᵥ c) = 0) := by
  have h12 : 0 < -A 0 1 := neg_pos.mpr (hoff 0 1 (by decide))
  have h13 : 0 < -A 0 2 := neg_pos.mpr (hoff 0 2 (by decide))
  have h23 : 0 < -A 1 2 := neg_pos.mpr (hoff 1 2 (by decide))
  let c₀ : ℝ := Real.sqrt ((-A 0 1) * (-A 0 2) / (-A 1 2))
  let c₁ : ℝ := Real.sqrt ((-A 0 1) * (-A 1 2) / (-A 0 2))
  let c₂ : ℝ := Real.sqrt ((-A 0 2) * (-A 1 2) / (-A 0 1))
  let c : Fin 3 → ℝ := ![c₀, c₁, c₂]
  have hc0 : c 0 = c₀ := rfl
  have hc1 : c 1 = c₁ := rfl
  have hc2 : c 2 = c₂ := rfl
  have hc : IsPosFn c := by
    intro i
    fin_cases i
    · exact Real.sqrt_pos.mpr (div_pos (mul_pos h12 h13) h23)
    · exact Real.sqrt_pos.mpr (div_pos (mul_pos h12 h23) h13)
    · exact Real.sqrt_pos.mpr (div_pos (mul_pos h13 h23) h12)
  let d : Fin 3 → ℝ := fun i ↦ A i i + c i ^ 2
  have hPSD : A.PosSemidef := ((isMMatrix_iff_isZMatrix_and_posSemidef hSymm).mp hM).2
  have h00_nn : 0 ≤ A 0 0 := by
    have h := hPSD.dotProduct_mulVec_nonneg ![1, 0, 0]
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h
  have h11_nn : 0 ≤ A 1 1 := by
    have h := hPSD.dotProduct_mulVec_nonneg ![0, 1, 0]
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h
  have h22_nn : 0 ≤ A 2 2 := by
    have h := hPSD.dotProduct_mulVec_nonneg ![0, 0, 1]
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h
  have fin3_cases : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ i, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hdiag_pos : ∀ i : Fin 3, 0 < A i i := by
    refine fin3_cases (fun i ↦ 0 < A i i) ?_ ?_ ?_
    · refine lt_of_le_of_ne h00_nn (fun h0 ↦ ?_)
      let v : Fin 3 → ℝ := ![A 1 1 + 1, -A 0 1, 0]
      have hv0 : v 0 = A 1 1 + 1 := rfl
      have hv1 : v 1 = -A 0 1 := rfl
      have hv2 : v 2 = 0 := rfl
      have hquad_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := hPSD.dotProduct_mulVec_nonneg v
      have hquad_eq : v ⬝ᵥ (A *ᵥ v) = -(A 0 1) ^ 2 * (A 1 1 + 2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hv0, hv1, hv2]
        rw [← h0, hSymm.apply 1 0]
        ring
      nlinarith [sq_pos_of_neg (hoff 0 1 (by decide))]
    · refine lt_of_le_of_ne h11_nn (fun h0 ↦ ?_)
      let v : Fin 3 → ℝ := ![-A 1 0, A 0 0 + 1, 0]
      have hv0 : v 0 = -A 1 0 := rfl
      have hv1 : v 1 = A 0 0 + 1 := rfl
      have hv2 : v 2 = 0 := rfl
      have hquad_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := hPSD.dotProduct_mulVec_nonneg v
      have hquad_eq : v ⬝ᵥ (A *ᵥ v) = -(A 1 0) ^ 2 * (A 0 0 + 2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hv0, hv1, hv2]
        rw [← h0, hSymm.apply 0 1]
        ring
      nlinarith [sq_pos_of_neg (hoff 1 0 (by decide))]
    · refine lt_of_le_of_ne h22_nn (fun h0 ↦ ?_)
      let v : Fin 3 → ℝ := ![-A 2 0, 0, A 0 0 + 1]
      have hv0 : v 0 = -A 2 0 := rfl
      have hv1 : v 1 = 0 := rfl
      have hv2 : v 2 = A 0 0 + 1 := rfl
      have hquad_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := hPSD.dotProduct_mulVec_nonneg v
      have hquad_eq : v ⬝ᵥ (A *ᵥ v) = -(A 2 0) ^ 2 * (A 0 0 + 2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hv0, hv1, hv2]
        rw [← h0, hSymm.apply 0 2]
        ring
      nlinarith [sq_pos_of_neg (hoff 2 0 (by decide))]
  have hd : IsPosFn d := fun i ↦ add_pos (hdiag_pos i) (sq_pos_of_pos (hc i))
  have hsqrt_prod : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z →
      Real.sqrt (x * y / z) * Real.sqrt (x * z / y) = x := by
    intro x y z hx hy hz
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hx.le hy.le) hz.le)]
    have hv : (x * y / z) * (x * z / y) = x ^ 2 := by field_simp [hy.ne', hz.ne']
    rw [hv, Real.sqrt_sq hx.le]
  have hc01 : c₀ * c₁ = -A 0 1 := hsqrt_prod h12 h13 h23
  have hc02 : c₀ * c₂ = -A 0 2 := by
    have h := hsqrt_prod h13 h12 h23
    rw [mul_comm (-A 0 2) (-A 0 1)] at h
    exact h
  have hc12 : c₁ * c₂ = -A 1 2 := by
    have h := hsqrt_prod h23 h12 h13
    rw [mul_comm (-A 1 2) (-A 0 1), mul_comm (-A 1 2) (-A 0 2)] at h
    exact h
  have hA_eq : A = Matrix.diagonal d - Matrix.vecMulVec c c := by
    ext i j
    refine fin3_cases (fun i ↦ ∀ j, A i j = (Matrix.diagonal d - Matrix.vecMulVec c c) i j)
      (fin3_cases (fun j ↦ A 0 j = (Matrix.diagonal d - Matrix.vecMulVec c c) 0 j) ?_ ?_ ?_)
      (fin3_cases (fun j ↦ A 1 j = (Matrix.diagonal d - Matrix.vecMulVec c c) 1 j) ?_ ?_ ?_)
      (fin3_cases (fun j ↦ A 2 j = (Matrix.diagonal d - Matrix.vecMulVec c c) 2 j) ?_ ?_ ?_) i j
    · simp [d, Matrix.vecMulVec_apply, hc0]; ring
    · simp [d, Matrix.vecMulVec_apply, hc0, hc1]; linarith [hc01]
    · simp [d, Matrix.vecMulVec_apply, hc0, hc2]; linarith [hc02]
    · rw [hSymm.apply 0 1]; simp [d, Matrix.vecMulVec_apply, hc0, hc1]
      linarith [hc01, mul_comm c₁ c₀]
    · simp [d, Matrix.vecMulVec_apply, hc1]; ring
    · simp [d, Matrix.vecMulVec_apply, hc1, hc2]; linarith [hc12]
    · rw [hSymm.apply 0 2]; simp [d, Matrix.vecMulVec_apply, hc0, hc2]
      linarith [hc02, mul_comm c₂ c₀]
    · rw [hSymm.apply 1 2]; simp [d, Matrix.vecMulVec_apply, hc1, hc2]
      linarith [hc12, mul_comm c₂ c₁]
    · simp [d, Matrix.vecMulVec_apply, hc2]; ring
  have hinv_diag : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i).ne']
    · simp [hij]
  have hx_apply : ∀ i : Fin 3, ((Matrix.diagonal d)⁻¹ *ᵥ c) i = (d i)⁻¹ * c i := by
    intro i; rw [hinv_diag, Matrix.mulVec_diagonal]
  have hdet_iff : A.det = 0 ↔ c ⬝ᵥ ((Matrix.diagonal d)⁻¹ *ᵥ c) = 1 := by
    have hprod_d : d 0 * d 1 * d 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hd 0).ne' (hd 1).ne') (hd 2).ne'
    have hdet_formula : A.det = d 0 * d 1 * d 2 * (1 - c ⬝ᵥ ((Matrix.diagonal d)⁻¹ *ᵥ c)) := by
      rw [hA_eq, Matrix.det_fin_three]
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        dotProduct, Fin.sum_univ_three, hx_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      have hd0 : d 0 ≠ 0 := (hd 0).ne'
      have hd1 : d 1 ≠ 0 := (hd 1).ne'
      have hd2 : d 2 ≠ 0 := (hd 2).ne'
      field_simp [hd0, hd1, hd2]
      ring
    rw [hdet_formula, mul_eq_zero]
    simp only [hprod_d, false_or, sub_eq_zero]
    exact eq_comm
  refine ⟨c, d, hc, hd, hA_eq, hdet_iff, fun hdet ↦ ?_⟩
  have hquad : c ⬝ᵥ ((Matrix.diagonal d)⁻¹ *ᵥ c) = 1 := hdet_iff.mp hdet
  refine ⟨fun i ↦ by rw [hx_apply]; exact mul_pos (inv_pos.mpr (hd i)) (hc i), ?_⟩
  have hdiag_c : Matrix.diagonal (fun k ↦ (d k)⁻¹) *ᵥ c = fun k ↦ (d k)⁻¹ * c k := by
    ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdiag_dc : Matrix.diagonal d *ᵥ (fun k ↦ (d k)⁻¹ * c k) = c := by
    ext k
    fin_cases k <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three];
       simp [mul_inv_cancel_left₀ (hd _).ne'])
  rw [hA_eq, Matrix.sub_mulVec, hinv_diag, hdiag_c, hdiag_dc]
  ext i
  simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, Matrix.vecMulVec_apply,
    dotProduct, mul_assoc, ← Finset.mul_sum]
  have hq : ∑ j : Fin 3, c j * ((d j)⁻¹ * c j) = 1 := by
    simpa [dotProduct, hx_apply] using hquad
  rw [hq, mul_one, sub_self]

end RecoverableMatrix

/-! ### 4. Group inverse formula (Lemmas 4.4 & 4.5) and M-property criteria -/

section GroupInverseAndMProperty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Repaired Lemma 4.4** (`\label{bakres}`, Baksalary–Baksalary–Trenkler 2003, Theorem 2.1):
for a symmetric real matrix `A` and `b ∈ Set.range A.mulVec` satisfying `b ⬝ᵥ (A^\# b) = 1`,
setting `f = A^\# b ≠ 0` and `δ = f ⬝ᵥ f`, the group inverse of `M = A - b bᵀ` is
`A^\# - δ⁻¹ (f fᵀ A^\#) - δ⁻¹ (A^\# f fᵀ) + ((fᵀ A^\# f) / δ²) f fᵀ`. -/
theorem drazinInverse_sub_vecMulVec {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    {b : ι → ℝ} (hb_range : b ∈ Set.range A.mulVec)
    (hb_unit : b ⬝ᵥ (drazinInverse A *ᵥ b) = 1)
    (hf : drazinInverse A *ᵥ b ≠ 0) :
    let f := drazinInverse A *ᵥ b
    let δ := f ⬝ᵥ f
    drazinInverse (A - Matrix.vecMulVec b b) =
      drazinInverse A -
        δ⁻¹ • (Matrix.vecMulVec f f * drazinInverse A) -
        δ⁻¹ • (drazinInverse A * Matrix.vecMulVec f f) +
        ((f ⬝ᵥ (drazinInverse A *ᵥ f)) / δ ^ 2) • Matrix.vecMulVec f f := by
  intro f δ
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hGrp := hHerm.isGroupInvertible
  have hAdraz : Matrix.IsSymm (drazinInverse A) :=
    Matrix.isHermitian_iff_isSymm.mp hHerm.isHermitian_drazinInverse
  have hAf : A *ᵥ f = b := hHerm.mulVec_drazinInverse_mulVec_of_mem_range hb_range
  have hδ_pos : 0 < δ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
    have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ f i * f i := fun i _ ↦ mul_self_nonneg (f i)
    exact Finset.sum_pos' hnn ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  let P : Matrix ι ι ℝ := 1 - δ⁻¹ • Matrix.vecMulVec f f
  have hP_symm : P.IsSymm := by
    ext i j; simp [P, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
  have hPf : P *ᵥ f = 0 := by
    ext i
    simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc, ← Finset.mul_sum]
    change f i - δ⁻¹ * (f i * δ) = 0
    rw [mul_comm (f i) δ, ← mul_assoc, inv_mul_cancel₀ hδ_ne, one_mul, sub_self]
  have hffP : Matrix.vecMulVec f f * P = 0 := by
    ext i j
    have hrow : (f ᵥ* P) j = 0 := by
      rw [← Matrix.mulVec_transpose, hP_symm.eq, hPf]; rfl
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hsum : ∑ k : ι, f i * f k * P k j = f i * (f ᵥ* P) j := by
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, hrow, mul_zero]
  let X : Matrix ι ι ℝ := P * drazinInverse A * P
  have hX_eq_rhs : X =
      drazinInverse A -
        δ⁻¹ • (Matrix.vecMulVec f f * drazinInverse A) -
        δ⁻¹ • (drazinInverse A * Matrix.vecMulVec f f) +
        ((f ⬝ᵥ (drazinInverse A *ᵥ f)) / δ ^ 2) • Matrix.vecMulVec f f := by
    have hquad : Matrix.vecMulVec f f * drazinInverse A * Matrix.vecMulVec f f =
        (f ⬝ᵥ (drazinInverse A *ᵥ f)) • Matrix.vecMulVec f f := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      calc f i * f l * drazinInverse A l k * (f k * f j)
          = f i * f l * drazinInverse A k l * (f k * f j) := by rw [hAdraz.apply l k]
        _ = f k * (drazinInverse A k l * f l) * (f i * f j) := by ring
    have hcoeff : δ⁻¹ * (δ⁻¹ * (f ⬝ᵥ (drazinInverse A *ᵥ f))) =
        (f ⬝ᵥ (drazinInverse A *ᵥ f)) / δ ^ 2 := by
      field_simp [hδ_ne]
    simp only [X, P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hquad, smul_sub, smul_smul]
    rw [hcoeff]
    abel
  let M : Matrix ι ι ℝ := A - Matrix.vecMulVec b b
  have hMP : M * P = M := by
    have hMf : M *ᵥ f = 0 := by
      ext i
      simp only [M, Matrix.sub_mulVec, hAf, Pi.sub_apply, Pi.zero_apply]
      change b i - ∑ j : ι, (b i * b j) * f j = 0
      simp only [mul_assoc, ← Finset.mul_sum]
      have hbf : ∑ j : ι, b j * f j = 1 := hb_unit
      rw [hbf, mul_one, sub_self]
    simp only [M, P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec]
    change M - δ⁻¹ • Matrix.vecMulVec (M *ᵥ f) f = M
    rw [hMf, Matrix.zero_vecMulVec, smul_zero, sub_zero]
  have hPM : P * M = M := by
    have hMsymm : M.IsSymm := by
      ext i j; simp [M, hSymm.apply i j, Matrix.vecMulVec_apply, mul_comm]
    calc P * M = Pᵀ * Mᵀ := by rw [hP_symm.eq, hMsymm.eq]
      _ = (M * P)ᵀ := (Matrix.transpose_mul M P).symm
      _ = Mᵀ := by rw [hMP]
      _ = M := hMsymm.eq
  have hAdraz_comm := (Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp
    (Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse hGrp)).2.2
  have hAdraz_f : (A * drazinInverse A) *ᵥ f = f := by
    calc (A * drazinInverse A) *ᵥ f
        = ((A * drazinInverse A) * drazinInverse A) *ᵥ b := by
            simp only [f, Matrix.mulVec_mulVec]
      _ = (drazinInverse A * A * drazinInverse A) *ᵥ b := by
            rw [hAdraz_comm]
      _ = drazinInverse A *ᵥ b := by
            rw [(Matrix.IsGroupInvertible.isReflexiveInverse_drazinInverse hGrp).2]
  have hMX : M * X = A * drazinInverse A - δ⁻¹ • Matrix.vecMulVec f f := by
    have hbf : b ᵥ* drazinInverse A = f := by
      rw [← Matrix.mulVec_transpose, hAdraz.eq]
    have hfP_row : f ᵥ* P = 0 := by
      rw [← Matrix.mulVec_transpose, hP_symm.eq, hPf]
    calc M * X = (M * P) * drazinInverse A * P := by simp only [X, Matrix.mul_assoc]
      _ = M * drazinInverse A * P := by rw [hMP]
      _ = A * drazinInverse A * P - Matrix.vecMulVec b ((b ᵥ* drazinInverse A) ᵥ* P) := by
            simp only [M, Matrix.sub_mul, Matrix.vecMulVec_mul, Matrix.vecMul_vecMul]
      _ = A * drazinInverse A * P := by
            rw [hbf, hfP_row, Matrix.vecMulVec_zero, sub_zero]
      _ = A * drazinInverse A - δ⁻¹ • (A * drazinInverse A * Matrix.vecMulVec f f) := by
            simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
      _ = A * drazinInverse A - δ⁻¹ • Matrix.vecMulVec f f := by
            rw [Matrix.mul_vecMulVec, hAdraz_f]
  have hA_draz_symm : (A * drazinInverse A).IsSymm := by
    calc (A * drazinInverse A)ᵀ = (drazinInverse A)ᵀ * Aᵀ :=
          Matrix.transpose_mul _ _
      _ = drazinInverse A * A := by rw [hAdraz.eq, hSymm.eq]
      _ = A * drazinInverse A := hAdraz_comm.symm
  have hMX_symm : (M * X).IsSymm := by
    ext i j
    simp [hMX, hA_draz_symm.apply i j, Matrix.vecMulVec_apply, mul_comm]
  have hX_symm : X.IsSymm := by
    calc Xᵀ = (P * drazinInverse A * P)ᵀ := rfl
      _ = Pᵀ * (P * drazinInverse A)ᵀ := Matrix.transpose_mul _ _
      _ = Pᵀ * ((drazinInverse A)ᵀ * Pᵀ) := by rw [Matrix.transpose_mul]
      _ = P * (drazinInverse A * P) := by rw [hP_symm.eq, hAdraz.eq]
      _ = X := by simp only [X, Matrix.mul_assoc]
  have hcomm : M * X = X * M := by
    have hMsymm : M.IsSymm := by
      ext i j; simp [M, hSymm.apply i j, Matrix.vecMulVec_apply, mul_comm]
    calc M * X = (M * X)ᵀ := hMX_symm.eq.symm
      _ = Xᵀ * Mᵀ := Matrix.transpose_mul _ _
      _ = X * M := by rw [hX_symm.eq, hMsymm.eq]
  have hMXM : M * X * M = M := by
    calc M * X * M = (A * drazinInverse A - δ⁻¹ • Matrix.vecMulVec f f) * M := by rw [hMX]
      _ = (A * drazinInverse A - δ⁻¹ • Matrix.vecMulVec f f) * (P * M) := by rw [hPM]
      _ = (A * drazinInverse A * P - δ⁻¹ • (Matrix.vecMulVec f f * P)) * M := by
            simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = A * drazinInverse A * (P * M) := by
            rw [hffP, smul_zero, sub_zero, Matrix.mul_assoc]
      _ = A * drazinInverse A * M := by rw [hPM]
      _ = A * drazinInverse A * A -
            Matrix.vecMulVec (A *ᵥ (drazinInverse A *ᵥ b)) b := by
            simp only [M, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_vecMulVec,
              Matrix.mulVec_mulVec]
      _ = A - Matrix.vecMulVec b b := by
            rw [Matrix.IsGroupInvertible.mul_drazinInverse_mul hGrp, hAf]
  have hAdraz_P : A * drazinInverse A * P = P * (A * drazinInverse A) := by
    have hsym_id : A * drazinInverse A * P =
        A * drazinInverse A - δ⁻¹ • Matrix.vecMulVec f f := by
      simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec,
        hAdraz_f]
    have hsym_id2 : (A * drazinInverse A - δ⁻¹ • Matrix.vecMulVec f f).IsSymm := by
      rwa [← hMX]
    calc A * drazinInverse A * P
        = (A * drazinInverse A * P)ᵀ := by rw [hsym_id]; exact hsym_id2.eq.symm
      _ = Pᵀ * (A * drazinInverse A)ᵀ := Matrix.transpose_mul _ _
      _ = P * (A * drazinInverse A) := by rw [hP_symm.eq, hA_draz_symm.eq]
  have hXMX : X * M * X = X := by
    calc X * M * X = (X * M) * X := rfl
      _ = (M * X) * (P * drazinInverse A * P) := by rw [← hcomm]
      _ = (A * drazinInverse A - δ⁻¹ • Matrix.vecMulVec f f) *
            (P * drazinInverse A * P) := by rw [hMX]
      _ = A * drazinInverse A * P * drazinInverse A * P -
            δ⁻¹ • ((Matrix.vecMulVec f f * P) * drazinInverse A * P) := by
            simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (P * (A * drazinInverse A)) * drazinInverse A * P := by
            rw [hffP, Matrix.zero_mul, Matrix.zero_mul, smul_zero, sub_zero, hAdraz_P]
      _ = P * (A * drazinInverse A * drazinInverse A) * P := by
            simp only [Matrix.mul_assoc]
      _ = P * drazinInverse A * P := by
            have hid : A * drazinInverse A * drazinInverse A = drazinInverse A := by
              rw [hAdraz_comm]
              exact (Matrix.IsGroupInvertible.isReflexiveInverse_drazinInverse hGrp).2
            rw [hid]
  rw [← hX_eq_rhs]
  exact (Matrix.eq_drazinInverse_of_group_inverse hMXM hXMX hcomm).symm

/-- Counterexample showing `Lemma \ref{bakres}` (`complete.tex` lines 438–442) fails for invertible
`A = I₂` and `b = (1/2, 0)ᵀ` when `bᵀ A^\# b ≠ 1` (`README.md#formalization-notes`). -/
theorem drazinInverse_sub_vecMulVec_counterexample_invertible :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![1 / 2, 0]
    let f := drazinInverse A *ᵥ b
    let δ := f ⬝ᵥ f
    A.IsSymm ∧ f ≠ 0 ∧
      drazinInverse (A - Matrix.vecMulVec b b) 0 0 ≠
        (drazinInverse A -
          δ⁻¹ • (Matrix.vecMulVec f f * drazinInverse A) -
          δ⁻¹ • (drazinInverse A * Matrix.vecMulVec f f) +
          ((f ⬝ᵥ (drazinInverse A *ᵥ f)) / δ ^ 2) • Matrix.vecMulVec f f) 0 0 := by
  intro A b f δ
  have hSymm : A.IsSymm := Matrix.isSymm_one
  have hdrazA : drazinInverse A = 1 := drazinInverse_one
  have hf_eq : f = b := by simp [f, hdrazA]
  have hf_ne : f ≠ 0 := by
    intro h0; have h := congrFun h0 0; norm_num [hf_eq, b] at h
  have hδ_eq : δ = 1 / 4 := by
    simp [δ, hf_eq, b]; norm_num
  let M : Matrix (Fin 2) (Fin 2) ℝ := A - Matrix.vecMulVec b b
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4 / 3, 1]
  have hM_mul : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, A, b, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hMinv_mul : Minv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, A, b, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdrazM : drazinInverse M = Minv :=
    (Matrix.eq_drazinInverse_of_group_inverse (by rw [hM_mul, Matrix.one_mul])
      (by rw [hMinv_mul, Matrix.one_mul]) (by rw [hM_mul, hMinv_mul])).symm
  refine ⟨hSymm, hf_ne, ?_⟩
  rw [hdrazM]
  simp only [Minv, hdrazA, hδ_eq, hf_eq, Matrix.diagonal_apply, Matrix.cons_val_zero, ↓reduceIte,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_one,
    Matrix.one_mul, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two, smul_eq_mul]
  norm_num [b]

/-- **Lemma 4.5**: entrywise closed-form formula for the group inverse of
`𝐋̂(c, w) = D - c cᵀ` for positive vectors `c, w > 0`. -/
theorem drazinInverse_recoverableSchrodingerMatrix_apply [Nonempty ι] {c w : ι → ℝ}
    (hc : IsPosFn c) (hw : IsPosFn w) (i j : ι) :
    let α := c ⬝ᵥ w
    let W := vecNormSq w
    drazinInverse (recoverableSchrodingerMatrix c w) i j =
      if i = j then
        w i / (α * c i) +
          (w i ^ 2 / (α * W)) * ((W)⁻¹ * (∑ k : ι, w k ^ 3 / c k) - 2 * w i / c i)
      else
        (w i * w j / (α * W)) * ((W)⁻¹ * (∑ k : ι, w k ^ 3 / c k) - w i / c i - w j / c j) := by
  intro α W
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hα_pos : 0 < α :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hc k) (hw k)) ⟨k₀, Finset.mem_univ k₀⟩
  have hW_pos : 0 < W := hw.vecNormSq_pos
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hW_ne : W ≠ 0 := hW_pos.ne'
  let d : ι → ℝ := fun k ↦ α * c k / w k
  have hd_ne : ∀ k : ι, d k ≠ 0 := fun k ↦
    div_ne_zero (mul_ne_zero hα_ne (hc k).ne') (hw k).ne'
  let D : Matrix ι ι ℝ := Matrix.diagonal d
  let Dinv : Matrix ι ι ℝ := Matrix.diagonal (fun k ↦ (d k)⁻¹)
  have hD_symm : D.IsSymm := Matrix.isSymm_diagonal d
  have hD_mul : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, mul_inv_cancel₀ (hd_ne i)]
    · simp [D, Dinv, hij]
  have hDinv_mul : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, inv_mul_cancel₀ (hd_ne i)]
    · simp [D, Dinv, hij]
  have hD_draz : drazinInverse D = Dinv :=
    (Matrix.eq_drazinInverse_of_group_inverse (by rw [hD_mul, Matrix.one_mul])
      (by rw [hDinv_mul, Matrix.one_mul]) (by rw [hD_mul, hDinv_mul])).symm
  have hf_eq : drazinInverse D *ᵥ c = fun k ↦ w k / α := by
    ext k
    rw [hD_draz]
    simp only [Dinv, Matrix.mulVec_diagonal]
    have hck : c k ≠ 0 := (hc k).ne'
    have hwk : w k ≠ 0 := (hw k).ne'
    simp only [d]
    field_simp [hα_ne, hck, hwk]
  have hc_range : c ∈ Set.range D.mulVec := by
    refine ⟨fun k ↦ w k / α, ?_⟩
    rw [← hf_eq, Matrix.mulVec_mulVec, hD_draz, hD_mul, Matrix.one_mulVec]
  have hc_unit : c ⬝ᵥ (drazinInverse D *ᵥ c) = 1 := by
    rw [hf_eq]
    simp only [dotProduct]
    have hsum : ∑ k : ι, c k * (w k / α) = (∑ k : ι, c k * w k) / α := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    exact div_self hα_ne
  have hf_ne : drazinInverse D *ᵥ c ≠ 0 := by
    intro h0
    have hk0 := congrFun h0 k₀
    rw [hf_eq] at hk0
    exact (div_pos (hw k₀) hα_pos).ne' hk0
  have hstep := drazinInverse_sub_vecMulVec hD_symm hc_range hc_unit hf_ne
  dsimp only at hstep
  rw [recoverableSchrodingerMatrix_def]
  change drazinInverse (D - Matrix.vecMulVec c c) i j = _
  rw [hstep, hf_eq, hD_draz]
  have hδ_val : ((fun k ↦ w k / α) ⬝ᵥ fun k ↦ w k / α) = W / α ^ 2 := by
    simp only [dotProduct, W, vecNormSq_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hquad_val : ((fun k ↦ w k / α) ⬝ᵥ (Dinv *ᵥ fun k ↦ w k / α)) =
      (∑ k : ι, w k ^ 3 / c k) / α ^ 3 := by
    simp only [dotProduct, Dinv, Matrix.mulVec_diagonal, Finset.sum_div, d]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : c k ≠ 0 := (hc k).ne'
    have hwk : w k ≠ 0 := (hw k).ne'
    field_simp [hα_ne, hck, hwk]
  rw [hδ_val, hquad_val]
  simp only [Dinv, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.mul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hsum1 : ∑ k : ι, (w i / α * (w k / α)) * (if k = j then (d k)⁻¹ else 0) =
      (w i / α * (w j / α)) * (d j)⁻¹ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsum2 : ∑ k : ι, (if i = k then (d i)⁻¹ else 0) * (w k / α * (w j / α)) =
      (d i)⁻¹ * (w i / α * (w j / α)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum1, hsum2]
  have hci : c i ≠ 0 := (hc i).ne'
  have hcj : c j ≠ 0 := (hc j).ne'
  have hwi : w i ≠ 0 := (hw i).ne'
  have hwj : w j ≠ 0 := (hw j).ne'
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, d]
    field_simp [hα_ne, hW_ne, hci, hwi]
    ring
  · simp only [hij, ↓reduceIte, d]
    field_simp [hα_ne, hW_ne, hci, hcj, hwi, hwj]
    ring

/-- **Example 4.6**: for `w = (1, 2, 1)ᵀ` and `c = (2, 1, 2)ᵀ`, `(𝐋̂(c, w))^\#` has positive
`(0, 2)` entry `1 / 72` and therefore is not an M-matrix. -/
theorem example_4_6_not_isMMatrix :
    let w : Fin 3 → ℝ := ![1, 2, 1]
    let c : Fin 3 → ℝ := ![2, 1, 2]
    (drazinInverse (recoverableSchrodingerMatrix c w)) 0 2 = 1 / 72 ∧
      ¬ (drazinInverse (recoverableSchrodingerMatrix c w)).IsMMatrix := by
  intro w c
  have hc : IsPosFn c := fun i ↦ by fin_cases i <;> norm_num [c]
  have hw : IsPosFn w := fun i ↦ by fin_cases i <;> norm_num [w]
  have hentry : (drazinInverse (recoverableSchrodingerMatrix c w)) 0 2 = 1 / 72 := by
    rw [drazinInverse_recoverableSchrodingerMatrix_apply hc hw 0 2]
    simp only [Fin.reduceEq, ↓reduceIte, dotProduct, vecNormSq_def, Fin.sum_univ_three]
    norm_num [c, w]
  refine ⟨hentry, fun hM ↦ ?_⟩
  have hZ := hM.isZMatrix.offDiag_nonpos (by decide : (0 : Fin 3) ≠ 2)
  linarith

/-- **Theorem 4.7**: given positive vectors `c, w > 0`, the group
inverse `(𝐋̂(c, w))^\#` is an M-matrix if and only if
`∑ k, w_k^3 / c_k ≤ ‖w‖^2 (w_i / c_i + w_j / c_j)` for all `i ≠ j`. -/
theorem isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff [Nonempty ι] {c w : ι → ℝ}
    (hc : IsPosFn c) (hw : IsPosFn w) :
    (drazinInverse (recoverableSchrodingerMatrix c w)).IsMMatrix ↔
      ∀ i j : ι, i ≠ j → ∑ k : ι, w k ^ 3 / c k ≤ vecNormSq w * (w i / c i + w j / c j) := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hSymm : (drazinInverse (recoverableSchrodingerMatrix c w)).IsSymm := by
    have hHerm := Matrix.isHermitian_iff_isSymm.mpr (recoverableSchrodingerMatrix_isSymm c w)
    exact Matrix.isHermitian_iff_isSymm.mp hHerm.isHermitian_drazinInverse
  have hPSD : (drazinInverse (recoverableSchrodingerMatrix c w)).PosSemidef :=
    (recoverableSchrodingerMatrix_posSemidef hc hw).posSemidef_drazinInverse
  rw [isMMatrix_iff_isZMatrix_and_posSemidef hSymm]
  simp only [hPSD, and_true, Matrix.isZMatrix_iff]
  have hα_pos : 0 < c ⬝ᵥ w :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hc k) (hw k)) ⟨k₀, Finset.mem_univ k₀⟩
  have hW_pos : 0 < vecNormSq w := hw.vecNormSq_pos
  refine forall₃_congr fun i j hij ↦ ?_
  rw [drazinInverse_recoverableSchrodingerMatrix_apply hc hw i j,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
  have hfac_pos : 0 < w i * w j / ((c ⬝ᵥ w) * vecNormSq w) :=
    div_pos (mul_pos (hw i) (hw j)) (mul_pos hα_pos hW_pos)
  rw [mul_nonpos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · have h3 : (vecNormSq w)⁻¹ * ∑ k : ι, w k ^ 3 / c k ≤ w i / c i + w j / c j := by linarith
      calc ∑ k : ι, w k ^ 3 / c k
          = vecNormSq w * ((vecNormSq w)⁻¹ * ∑ k : ι, w k ^ 3 / c k) := by
              rw [mul_inv_cancel_left₀ hW_pos.ne']
        _ ≤ vecNormSq w * (w i / c i + w j / c j) :=
              mul_le_mul_of_nonneg_left h3 hW_pos.le
    · exact absurd h1 (not_le.mpr hfac_pos)
  · intro hle
    refine Or.inl ⟨hfac_pos.le, ?_⟩
    have hdiv : (vecNormSq w)⁻¹ * ∑ k : ι, w k ^ 3 / c k ≤ w i / c i + w j / c j := by
      calc (vecNormSq w)⁻¹ * ∑ k : ι, w k ^ 3 / c k
          ≤ (vecNormSq w)⁻¹ * (vecNormSq w * (w i / c i + w j / c j)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hW_pos.le)
        _ = w i / c i + w j / c j := inv_mul_cancel_left₀ hW_pos.ne' _
    linarith

/-- Special case of Theorem 4.7 for `n = 2`: `(𝐋̂(c, w))^\#` is always an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableSchrodingerMatrix_of_card_eq_two
    (hcard : Fintype.card ι = 2) {c w : ι → ℝ} (hc : IsPosFn c) (hw : IsPosFn w) :
    (drazinInverse (recoverableSchrodingerMatrix c w)).IsMMatrix := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff hc hw]
  intro i j hij
  have huniv : (Finset.univ : Finset ι) = {i, j} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hij, Finset.card_univ, hcard]
  have hsum3 : ∑ k : ι, w k ^ 3 / c k = w i ^ 3 / c i + w j ^ 3 / c j := by
    rw [huniv, Finset.sum_pair hij]
  have hsum2 : vecNormSq w = w i ^ 2 + w j ^ 2 := by
    rw [vecNormSq_def, huniv, Finset.sum_pair hij]
  rw [hsum3, hsum2]
  have hdiff : (w i ^ 2 + w j ^ 2) * (w i / c i + w j / c j) - (w i ^ 3 / c i + w j ^ 3 / c j) =
      w i ^ 2 * (w j / c j) + w j ^ 2 * (w i / c i) := by ring
  have hpos : 0 ≤ w i ^ 2 * (w j / c j) + w j ^ 2 * (w i / c i) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (div_pos (hw j) (hc j)).le)
      (mul_nonneg (sq_nonneg _) (div_pos (hw i) (hc i)).le)
  linarith

/-- **Remark 4.8**: positive scalar invariance `𝐋̂(c, s w) = 𝐋̂(c, w)` and scaling of
`(𝐋̂(t c, s w))^\#`. -/
theorem recoverableSchrodingerMatrix_smul_right (c w : ι → ℝ) {s : ℝ} (hs : s ≠ 0) :
    recoverableSchrodingerMatrix c (s • w) = recoverableSchrodingerMatrix c w := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [recoverableSchrodingerMatrix_apply, ↓reduceIte, dotProduct, Pi.smul_apply,
      smul_eq_mul]
    have hsum : ∑ k : ι, c k * (s * w k) = s * ∑ k : ι, c k * w k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, mul_assoc s, mul_div_mul_left _ _ hs]
  · simp [hij]

/-- **Remark 4.8**: `(𝐋̂(t c, s w))^\#` is an M-matrix iff `(𝐋̂(c, w))^\#` is an M-matrix for
any `t, s > 0`. -/
theorem isMMatrix_drazinInverse_recoverableSchrodingerMatrix_smul_iff [Nonempty ι]
    {c w : ι → ℝ} (hc : IsPosFn c) (hw : IsPosFn w) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (drazinInverse (recoverableSchrodingerMatrix (t • c) (s • w))).IsMMatrix ↔
      (drazinInverse (recoverableSchrodingerMatrix c w)).IsMMatrix := by
  have htc : IsPosFn (t • c) := fun i ↦ mul_pos ht (hc i)
  have hsw : IsPosFn (s • w) := fun i ↦ mul_pos hs (hw i)
  rw [isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff htc hsw,
    isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff hc hw]
  refine forall₃_congr fun i j hij ↦ ?_
  have hsum3 : ∑ k : ι, (s * w k) ^ 3 / (t * c k) =
      (s ^ 3 / t) * ∑ k : ι, w k ^ 3 / c k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm : vecNormSq (s • w) = s ^ 2 * vecNormSq w := by
    simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hterm : (s * w i) / (t * c i) + (s * w j) / (t * c j) =
      (s / t) * (w i / c i + w j / c j) := by ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsum3, hnorm, hterm]
  have hfac : 0 < s ^ 3 / t := div_pos (pow_pos hs 3) ht
  have hfac_eq : s ^ 2 * vecNormSq w * ((s / t) * (w i / c i + w j / c j)) =
      (s ^ 3 / t) * (vecNormSq w * (w i / c i + w j / c j)) := by ring
  rw [hfac_eq]
  exact mul_le_mul_iff_of_pos_left hfac

/-- **Corollary 4.9**: if `c` and `w` are positive multiples of each
other (`w = t • c`, `t > 0`), then `(𝐋̂(c, w))^\#` is an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableSchrodingerMatrix_of_smul [Nonempty ι]
    {c : ι → ℝ} (hc : IsPosFn c) {t : ℝ} (ht : 0 < t) :
    (drazinInverse (recoverableSchrodingerMatrix c (t • c))).IsMMatrix := by
  rw [recoverableSchrodingerMatrix_smul_right c c ht.ne',
    isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff hc hc]
  intro i j hij
  have h1 : ∑ k : ι, c k ^ 3 / c k = vecNormSq c := by
    rw [vecNormSq_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : c k ≠ 0 := (hc k).ne'
    field_simp [hck]
  have h2 : c i / c i + c j / c j = 2 := by
    rw [div_self (hc i).ne', div_self (hc j).ne']; norm_num
  rw [h1, h2]
  linarith [hc.vecNormSq_pos]

/-- Explicit formulas `𝐋̂(c, c) = ‖c‖^2 I - c cᵀ` and `(𝐋̂(c, c))^\# = ‖c‖^{-4} (‖c‖^2 I - c cᵀ)`
from Corollary 4.9 (line 502). -/
theorem drazinInverse_recoverableSchrodingerMatrix_self [Nonempty ι] {c : ι → ℝ}
    (hc : IsPosFn c) :
    recoverableSchrodingerMatrix c c = vecNormSq c • 1 - Matrix.vecMulVec c c ∧
      drazinInverse (recoverableSchrodingerMatrix c c) =
        ((vecNormSq c) ^ 2)⁻¹ • (vecNormSq c • 1 - Matrix.vecMulVec c c) := by
  have hL : recoverableSchrodingerMatrix c c = vecNormSq c • 1 - Matrix.vecMulVec c c := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [recoverableSchrodingerMatrix_apply, vecNormSq_eq_dotProduct,
        mul_div_cancel_right₀ _ (hc i).ne', Matrix.vecMulVec_apply]
    · simp [recoverableSchrodingerMatrix_apply, hij, Matrix.vecMulVec_apply]
  refine ⟨hL, ?_⟩
  let M := vecNormSq c • (1 : Matrix ι ι ℝ) - Matrix.vecMulVec c c
  let X := ((vecNormSq c) ^ 2)⁻¹ • M
  have hW_ne : vecNormSq c ≠ 0 := hc.vecNormSq_pos.ne'
  have hM2 : M * M = vecNormSq c • M := by
    ext i j
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, vecNormSq_def]
    simp only [sub_mul, mul_sub, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have hcj : (∑ x : ι, c x * (c x * c j)) = (∑ x : ι, c x ^ 2) * c j := by
      simp_rw [← mul_assoc, ← sq]
      rw [← Finset.sum_mul]
    rw [hcj]
    ring
  have hMXM : M * X * M = M := by
    simp only [X, Matrix.mul_smul, Matrix.smul_mul, hM2, smul_smul]
    have h1 : ((vecNormSq c) ^ 2)⁻¹ * vecNormSq c * vecNormSq c = 1 := by
      field_simp [hW_ne]
    rw [h1, one_smul]
  have hXMX : X * M * X = X := by
    simp only [X, Matrix.mul_smul, Matrix.smul_mul, hM2, smul_smul]
    have h1 : ((vecNormSq c) ^ 2)⁻¹ * (((vecNormSq c) ^ 2)⁻¹ * vecNormSq c * vecNormSq c) =
        ((vecNormSq c) ^ 2)⁻¹ := by
      field_simp [hW_ne]
    rw [h1]
  have hcomm : M * X = X * M := by
    simp [X]
  rw [hL]
  exact (Matrix.eq_drazinInverse_of_group_inverse hMXM hXMX hcomm).symm

/-- **Corollary 4.10**: given `c > 0`, the group inverse `(𝐋̂(c, e))^\#` of
the combinatorial Laplacian of the recoverable complete network is an M-matrix if and only if
`∑ k, c_k⁻¹ ≤ n (c_i⁻¹ + c_j⁻¹)` for all `i ≠ j`. -/
theorem isMMatrix_drazinInverse_recoverableLaplacian_iff [Nonempty ι] {c : ι → ℝ}
    (hc : IsPosFn c) :
    (drazinInverse (recoverableSchrodingerMatrix c (fun _ ↦ 1))).IsMMatrix ↔
      ∀ i j : ι, i ≠ j → ∑ k : ι, (c k)⁻¹ ≤ Fintype.card ι * ((c i)⁻¹ + (c j)⁻¹) := by
  have he : IsPosFn (fun _ : ι ↦ (1 : ℝ)) := fun _ ↦ zero_lt_one
  rw [isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff hc he]
  have hnorm : vecNormSq (fun _ : ι ↦ (1 : ℝ)) = Fintype.card ι := by
    simp [vecNormSq_def]
  simp only [one_pow, one_div, hnorm]

/-- **Remark 4.11**: when `c` is constant (in particular `c = e`),
`(𝐋̂(c, e))^\#` is an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableLaplacian_const [Nonempty ι] {a : ℝ} (ha : 0 < a) :
    (drazinInverse
      (recoverableSchrodingerMatrix (fun _ : ι ↦ a) (fun _ ↦ 1))).IsMMatrix := by
  have hc : IsPosFn (fun _ : ι ↦ a) := fun _ ↦ ha
  rw [isMMatrix_drazinInverse_recoverableLaplacian_iff hc]
  intro i j _
  have hsum : ∑ _ : ι, a⁻¹ = Fintype.card ι * a⁻¹ := by simp
  rw [hsum]
  nlinarith [inv_pos.mpr ha]

/-- Counterexample in Section 4 (lines 518–520): if `n ≥ 3` and `c_i = c_j > 2(n - 1) c_m` for
pairwise distinct indices `i, j, m`, then `(𝐋̂(c, e))^\#` is not an M-matrix. -/
theorem not_isMMatrix_drazinInverse_recoverableLaplacian_of_large_gap
    (hcard : 3 ≤ Fintype.card ι) {c : ι → ℝ} (hc : IsPosFn c)
    {i j m : ι} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    (heq : c i = c j) (hgap : 2 * ((Fintype.card ι : ℝ) - 1) * c m < c i) :
    ¬ (drazinInverse (recoverableSchrodingerMatrix c (fun _ ↦ 1))).IsMMatrix := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [isMMatrix_drazinInverse_recoverableLaplacian_iff hc]
  intro hall
  have hbound := hall i j hij
  have hsub : ({i, j, m} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_ge : (c i)⁻¹ + (c j)⁻¹ + (c m)⁻¹ ≤ ∑ k : ι, (c k)⁻¹ := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ (inv_pos.mpr (hc k)).le)
    rw [Finset.sum_insert (by simp [hij, him]), Finset.sum_insert (by simp [hjm]),
      Finset.sum_singleton] at h1
    linarith
  have hci : 0 < c i := hc i
  have hcm : 0 < c m := hc m
  have hstrict : (Fintype.card ι : ℝ) * ((c i)⁻¹ + (c j)⁻¹) <
      (c i)⁻¹ + (c j)⁻¹ + (c m)⁻¹ := by
    rw [heq]
    have hmul : 2 * ((Fintype.card ι : ℝ) - 1) * (c j)⁻¹ < (c m)⁻¹ := by
      have h1 : 2 * ((Fintype.card ι : ℝ) - 1) * c m * ((c i)⁻¹ * (c m)⁻¹) <
          c i * ((c i)⁻¹ * (c m)⁻¹) :=
        mul_lt_mul_of_pos_right hgap (mul_pos (inv_pos.mpr hci) (inv_pos.mpr hcm))
      have hL : 2 * ((Fintype.card ι : ℝ) - 1) * c m * ((c i)⁻¹ * (c m)⁻¹) =
          2 * ((Fintype.card ι : ℝ) - 1) * (c i)⁻¹ := by
        field_simp [hci.ne', hcm.ne']
      have hR : c i * ((c i)⁻¹ * (c m)⁻¹) = (c m)⁻¹ := by
        field_simp [hci.ne', hcm.ne']
      rw [← heq]
      linarith
    have h2j : (Fintype.card ι : ℝ) * ((c j)⁻¹ + (c j)⁻¹) =
        2 * ((Fintype.card ι : ℝ) - 1) * (c j)⁻¹ + 2 * (c j)⁻¹ := by ring
    linarith
  linarith

/-- **Corollary 4.12**: let `p = max_i c_i` and `q = min_i c_i` for `c > 0`. If `p ≤ 2 q`, then
`(𝐋̂(c, e))^\#` is an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableLaplacian_of_max_le_two_min [Nonempty ι]
    {c : ι → ℝ} (hc : IsPosFn c)
    (hpinch : Finset.univ.sup' Finset.univ_nonempty c ≤
      2 * Finset.univ.inf' Finset.univ_nonempty c) :
    (drazinInverse (recoverableSchrodingerMatrix c (fun _ ↦ 1))).IsMMatrix := by
  rw [isMMatrix_drazinInverse_recoverableLaplacian_iff hc]
  intro i j _
  let p := Finset.univ.sup' Finset.univ_nonempty c
  let q := Finset.univ.inf' Finset.univ_nonempty c
  have hq_pos : 0 < q := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
    change 0 < Finset.univ.inf' Finset.univ_nonempty c
    rw [hk]; exact hc k
  have hp_pos : 0 < p :=
    lt_of_lt_of_le hq_pos
      (le_trans (Finset.inf'_le c (Finset.mem_univ (Classical.arbitrary ι)))
        (Finset.le_sup' c (Finset.mem_univ (Classical.arbitrary ι))))
  have hsum_le : ∑ k : ι, (c k)⁻¹ ≤ Fintype.card ι * q⁻¹ := by
    calc ∑ k : ι, (c k)⁻¹ ≤ ∑ _ : ι, q⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact inv_anti₀ hq_pos (Finset.inf'_le c (Finset.mem_univ k))
      _ = Fintype.card ι * q⁻¹ := by simp
  have hq_le_p : Fintype.card ι * q⁻¹ ≤ 2 * Fintype.card ι * p⁻¹ := by
    have hinv : q⁻¹ ≤ 2 * p⁻¹ := by
      have hpq_nn : 0 ≤ p⁻¹ * q⁻¹ :=
        mul_nonneg (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le)
      have h1 : p * (p⁻¹ * q⁻¹) ≤ (2 * q) * (p⁻¹ * q⁻¹) :=
        mul_le_mul_of_nonneg_right hpinch hpq_nn
      have hL : p * (p⁻¹ * q⁻¹) = q⁻¹ := by field_simp [hp_pos.ne', hq_pos.ne']
      have hR : (2 * q) * (p⁻¹ * q⁻¹) = 2 * p⁻¹ := by field_simp [hp_pos.ne', hq_pos.ne']
      linarith
    have hcard_nn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith
  have hp_le_ij : 2 * Fintype.card ι * p⁻¹ ≤ Fintype.card ι * ((c i)⁻¹ + (c j)⁻¹) := by
    have hci_le : p⁻¹ ≤ (c i)⁻¹ := inv_anti₀ (hc i) (Finset.le_sup' c (Finset.mem_univ i))
    have hcj_le : p⁻¹ ≤ (c j)⁻¹ := inv_anti₀ (hc j) (Finset.le_sup' c (Finset.mem_univ j))
    have hcard_nn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith
  linarith

end GroupInverseAndMProperty

end Papers.arxiv_2606_14717
