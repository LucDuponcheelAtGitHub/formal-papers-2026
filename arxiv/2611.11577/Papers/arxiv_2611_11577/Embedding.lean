module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11577.Defs
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Complex Field Automorphism Negating √5

Constructs a field automorphism `τ : ℂ ≃+* ℂ` sending `(Real.sqrt 5 : ℝ)` to
`-(Real.sqrt 5 : ℝ)`, and deduces its action on `φ`, `ev x`, and rational casts.

## Main declarations

- `Papers.arxiv_2611_11577.exists_complex_ringAut_sqrt_five`: existence of a ring automorphism
  `τ : ℂ ≃+* ℂ` with `τ (Real.sqrt 5 : ℝ) = -(Real.sqrt 5 : ℝ)`.
- `Papers.arxiv_2611_11577.ringAut_goldenRatio_of_sqrt_five`:
  `τ (φ : ℂ) = (Real.goldenConj : ℂ)`.
- `Papers.arxiv_2611_11577.ringAut_ev_of_sqrt_five`:
  action of `τ` on `ev x` for `x : ℤ × ℤ`.
- `Papers.arxiv_2611_11577.ringAut_ratCast`: `τ` fixes rational numbers.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Lemma `lem:aut`
  (`arXiv:2611.11577v1`).
-/

public section

namespace Papers.arxiv_2611_11577

private lemma algebraicIndependent_compHom_iff {K : Type*} [CommRing K] (inst : Algebra K ℂ)
    (σ : K ≃+* K) {ι : Type*} (f : ι → ℂ) :
    (let _ : Algebra K ℂ := let _ := inst; Algebra.compHom ℂ σ.toRingHom
     AlgebraicIndependent K f) ↔
      (let _ : Algebra K ℂ := inst
       AlgebraicIndependent K f) := by
  let instTw : Algebra K ℂ := let _ := inst; Algebra.compHom ℂ σ.toRingHom
  let aevalStd : MvPolynomial ι K →+* ℂ :=
    let _ : Algebra K ℂ := inst
    (MvPolynomial.aeval f).toRingHom
  let aevalTw : MvPolynomial ι K →+* ℂ :=
    let _ : Algebra K ℂ := instTw
    (MvPolynomial.aeval f).toRingHom
  have h_eq : aevalTw = aevalStd.comp (MvPolynomial.map σ.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      have h1 : aevalTw (MvPolynomial.C k) =
          (@algebraMap K ℂ _ _ inst) (σ k) := by
        dsimp only [aevalTw]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          @MvPolynomial.aeval_C _ _ _ _ _ instTw]
        rfl
      have h2 : aevalStd (MvPolynomial.map σ.toRingHom (MvPolynomial.C k)) =
          (@algebraMap K ℂ _ _ inst) (σ k) := by
        let _ : Algebra K ℂ := inst
        simp [aevalStd]
      exact h1.trans h2.symm
    · intro i
      simp [aevalTw, aevalStd]
  have h_surj : Function.Surjective
      (MvPolynomial.map σ.toRingHom : MvPolynomial ι K →+* MvPolynomial ι K) := by
    intro p
    refine ⟨MvPolynomial.map σ.symm.toRingHom p, ?_⟩
    rw [MvPolynomial.map_map]
    have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id K := by
      ext k
      simp
    rw [hcomp, MvPolynomial.map_id]
  have h_inj : Function.Injective
      (MvPolynomial.map σ.toRingHom : MvPolynomial ι K →+* MvPolynomial ι K) := by
    intro p q hpq
    have hinv := congrArg (MvPolynomial.map σ.symm.toRingHom) hpq
    simp only [MvPolynomial.map_map] at hinv
    have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id K := by
      ext k
      simp
    simpa [hcomp, MvPolynomial.map_id] using hinv
  change Function.Injective aevalTw ↔ Function.Injective aevalStd
  rw [h_eq, RingHom.coe_comp]
  constructor
  · intro h p q hpq
    obtain ⟨p', rfl⟩ := h_surj p
    obtain ⟨q', rfl⟩ := h_surj q
    exact congrArg _ (h hpq)
  · intro h p q hpq
    exact h_inj (h hpq)

private lemma equivOfTranscendenceBasis_algebraMap
    {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [IsAlgClosed L₁] [IsAlgClosed L₂]
    {ι κ : Type*} (v : ι → L₁) (w : κ → L₂) (e : ι ≃ κ)
    (hv : IsTranscendenceBasis K v) (hw : IsTranscendenceBasis K w) (k : K) :
    IsAlgClosed.equivOfTranscendenceBasis v w e hv hw (algebraMap K L₁ k) =
      algebraMap K L₂ k := by
  dsimp only [IsAlgClosed.equivOfTranscendenceBasis]
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range v)) L₁ k,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp only [RingEquiv.coe_trans, Function.comp_apply, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.commutes]
  rw [← IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range w)) L₂ k]

private lemma exists_ringAut_extending (K : Type*) [Field K] (instStd : Algebra K ℂ)
    (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ,
      ∀ k : K, τ (@algebraMap K ℂ _ _ instStd k) = @algebraMap K ℂ _ _ instStd (σ k) := by
  let instTw : Algebra K ℂ := let _ := instStd; Algebra.compHom ℂ σ.toRingHom
  obtain ⟨s, hs⟩ :=
    let _ : Algebra K ℂ := instStd
    exists_isTranscendenceBasis K ℂ
  have hs_tw :
      let _ : Algebra K ℂ := instTw
      IsTranscendenceBasis K ((↑) : s → ℂ) := by
    let _ : Algebra K ℂ := instTw
    refine ⟨(algebraicIndependent_compHom_iff instStd σ ((↑) : s → ℂ)).mpr hs.1, ?_⟩
    intro t ht hst
    have ht_std :
        let _ : Algebra K ℂ := instStd
        AlgebraicIndepOn K id t :=
      (algebraicIndependent_compHom_iff instStd σ ((↑) : t → ℂ)).mp ht
    exact hs.2 t ht_std hst
  refine ⟨@IsAlgClosed.equivOfTranscendenceBasis K ℂ ℂ _ _ instStd _ instTw
      _ ((↑) : s → ℂ) _ ((↑) : s → ℂ) _ _ (Equiv.refl s) hs hs_tw, fun k ↦ ?_⟩
  exact @equivOfTranscendenceBasis_algebraMap K ℂ ℂ _ _ _ instStd instTw _ _
    _ _ ((↑) : s → ℂ) ((↑) : s → ℂ) (Equiv.refl s) hs hs_tw k

/-- There exists a field automorphism `τ : ℂ ≃+* ℂ` sending `√5` to `-√5`. -/
theorem exists_complex_ringAut_sqrt_five :
    ∃ τ : ℂ ≃+* ℂ, τ (Real.sqrt 5 : ℝ) = -(Real.sqrt 5 : ℝ) := by
  let α : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  have hα_sq : α ^ 2 = 5 := by
    dsimp [α]
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hα_int : IsIntegral ℚ α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 5, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [hα_sq]
  have h_mp : minpoly ℚ α = Polynomial.X ^ 2 - Polynomial.C 5 := by
    have hdvd : minpoly ℚ α ∣ Polynomial.X ^ 2 - Polynomial.C 5 :=
      minpoly.dvd ℚ α (by simp [hα_sq])
    have hdeg_le : (minpoly ℚ α).natDegree ≤ 2 := by
      have hne : (Polynomial.X ^ 2 - Polynomial.C (5 : ℚ) : Polynomial ℚ) ≠ 0 :=
        (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
      simpa [Polynomial.natDegree_X_pow_sub_C] using Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg_pos : 0 < (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα_int
    have hdeg_ne1 : (minpoly ℚ α).natDegree ≠ 1 := by
      intro h1
      have hq : ∃ q : ℚ, (q : ℂ) = α := by
        have hroot := minpoly.aeval ℚ α
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)] at hroot
        have hlc : (minpoly ℚ α).leadingCoeff = 1 := minpoly.monic hα_int
        have hcoeff1 : (minpoly ℚ α).coeff 1 = 1 := by
          rw [← h1]
          exact hlc
        refine ⟨-((minpoly ℚ α).coeff 0), ?_⟩
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hcoeff1,
          eq_ratCast, Rat.cast_neg] at hroot ⊢
        linear_combination -hroot
      rcases hq with ⟨q, hq⟩
      have hreal : Real.sqrt 5 = (q : ℝ) := by
        have := congrArg Complex.re hq
        simpa [α] using this.symm
      exact (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)) ⟨q, hreal.symm⟩
    have hdeg2 : (minpoly ℚ α).natDegree = 2 := by omega
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα_int)
      (Polynomial.monic_X_pow_sub_C _ (by norm_num)) hdvd (by simp [hdeg2])).symm
  have h_mp_neg : minpoly ℚ (-α) = minpoly ℚ α := by
    refine minpoly.eq_of_root hα_int.isAlgebraic ?_
    rw [h_mp]
    simp [hα_sq]
  have h_adj_neg : IntermediateField.adjoin ℚ ({-α} : Set ℂ) =
      IntermediateField.adjoin ℚ ({α} : Set ℂ) := by
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro x rfl
      exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ α)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x rfl
      simpa using neg_mem (IntermediateField.mem_adjoin_simple_self ℚ (-α))
  let K := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let σ₀ : IntermediateField.adjoin ℚ ({α} : Set ℂ) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({-α} : Set ℂ) :=
    minpoly.algEquiv hα_int.isAlgebraic h_mp_neg.symm
  let σ₁ : IntermediateField.adjoin ℚ ({-α} : Set ℂ) ≃ₐ[ℚ] K :=
    IntermediateField.equivOfEq h_adj_neg
  let σ : K ≃+* K := (σ₀.trans σ₁).toRingEquiv
  obtain ⟨τ, hτ⟩ := exists_ringAut_extending K inferInstance σ
  refine ⟨τ, ?_⟩
  have hgen := hτ (IntermediateField.AdjoinSimple.gen ℚ α)
  have hmem_neg : -α ∈ K := by
    dsimp only [K]
    rw [← h_adj_neg]
    exact IntermediateField.mem_adjoin_simple_self ℚ (-α)
  have hσgen : σ (IntermediateField.AdjoinSimple.gen ℚ α) = ⟨-α, hmem_neg⟩ := by
    ext
    dsimp [σ, σ₀, σ₁]
    rw [minpoly.algEquiv_apply]
    rfl
  rw [hσgen] at hgen
  simpa [α] using hgen

/-- Any automorphism `τ : ℂ ≃+* ℂ` negating `√5` sends `φ` to `Real.goldenConj`. -/
theorem ringAut_goldenRatio_of_sqrt_five (τ : ℂ ≃+* ℂ)
    (hτ : τ (Real.sqrt 5 : ℝ) = -(Real.sqrt 5 : ℝ)) :
    τ (φ : ℂ) = (Real.goldenConj : ℂ) := by
  rw [φ_eq]
  push_cast
  rw [map_div₀, map_add, map_one, hτ, map_ofNat]
  ring

/-- Any automorphism `τ : ℂ ≃+* ℂ` negating `√5` sends `ev x` to
`x.1 + x.2 * Real.goldenConj`. -/
theorem ringAut_ev_of_sqrt_five (τ : ℂ ≃+* ℂ)
    (hτ : τ (Real.sqrt 5 : ℝ) = -(Real.sqrt 5 : ℝ)) (x : ℤ × ℤ) :
    τ (ev x : ℂ) = ((x.1 : ℝ) + (x.2 : ℝ) * Real.goldenConj : ℂ) := by
  rw [ev_apply]
  dsimp only [Real.goldenConj]
  push_cast
  rw [map_add, map_mul, map_intCast, map_intCast, ringAut_goldenRatio_of_sqrt_five τ hτ]
  dsimp only [Real.goldenConj]
  push_cast
  ring

/-- Any ring automorphism `τ : ℂ ≃+* ℂ` fixes rational casts. -/
theorem ringAut_ratCast (τ : ℂ ≃+* ℂ) (q : ℚ) : τ (q : ℂ) = (q : ℂ) :=
  map_ratCast τ q

end Papers.arxiv_2611_11577
