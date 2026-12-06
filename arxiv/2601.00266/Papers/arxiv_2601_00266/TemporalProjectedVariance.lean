module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00266.TemporalProjected

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Hilbert–Schmidt Proxy Variance and Second-Moment Bounds for Temporal Projected Ensembles

Supporting Hilbert–Schmidt norm, second-moment comparison, product-state random-phase proxy
variance, and integrability lemmas for the late-time temporal projected-ensemble witness of
`arXiv:2601.00266v3` (`main_v8.tex`, Sec. III.B.2 Proposition 1 l.519–521
and App. D.2 l.2045–2119).

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. III.B.2
(Proposition 1, lines 519–521) and App. D.2 (lines 2045–2119).
-/

public section
noncomputable section

open MeasureTheory Metric Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### 1. Hilbert–Schmidt norm identities and relative-operator approximation -/

section HilbertSchmidtBounds

/-- Expansion of the squared Hilbert–Schmidt distance between two Hermitian matrices. -/
theorem hsNorm_sq_sub_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Y S : Matrix n n ℂ} (hY : Y.IsHermitian) (hS : S.IsHermitian) :
    hsNorm (Y - S) ^ 2 = (Y * Y).trace.re - 2 * (Y * S).trace.re + (S * S).trace.re := by
  rw [hsNorm_sq_of_isHermitian (hY.sub hS), Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm S Y,
    Complex.sub_re, Complex.sub_re, Complex.sub_re]
  ring

/-- The real part of the trace of the product of two positive semidefinite matrices is
nonnegative. -/
theorem posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  classical
  let R := sqrtDensity P
  let S := sqrtDensity Q
  have hR_herm : Rᴴ = R := (isHermitian_sqrtDensity P).eq
  have hS_herm : Sᴴ = S := (isHermitian_sqrtDensity Q).eq
  have htr : (P * Q).trace = ((R * S)ᴴ * (R * S)).trace := by
    rw [Matrix.conjTranspose_mul, hR_herm, hS_herm, ← sqrtDensity_mul_self hP,
      ← sqrtDensity_mul_self hQ]
    calc (R * R * (S * S)).trace = (R * (R * (S * S))).trace := by rw [Matrix.mul_assoc]
      _ = ((R * (S * S)) * R).trace := Matrix.trace_mul_comm _ _
      _ = ((R * S) * (S * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * R) * (R * S)).trace := Matrix.trace_mul_comm _ _
  rw [htr, ← hsNorm_sq]
  exact sq_nonneg _

/-- Relative operator approximation `IsRelativeOperatorApprox A B ε` against a positive
semidefinite matrix `B` implies the Hilbert–Schmidt bound `hsNorm (A - B) ≤ ε * hsNorm B`. -/
theorem hsNorm_sub_le_of_isRelativeOperatorApprox {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} {ε : ℝ} (hrel : IsRelativeOperatorApprox A B ε)
    (hB : B.PosSemidef) (hε : 0 ≤ ε) : hsNorm (A - B) ≤ ε * hsNorm B := by
  rw [isRelativeOperatorApprox_iff_posSemidef] at hrel
  let Y : Matrix n n ℂ := ((ε : ℝ) : ℂ) • B
  let X : Matrix n n ℂ := A - B
  have hplus : (Y + X).PosSemidef :=
    (show Y + X = A - ((1 - ε : ℝ) : ℂ) • B by ext; simp [Y, X]; ring) ▸ hrel.1
  have hminus : (Y - X).PosSemidef :=
    (show Y - X = ((1 + ε : ℝ) : ℂ) • B - A by ext; simp [Y, X]; ring) ▸ hrel.2
  have hY_herm : Y.IsHermitian := by
    dsimp only [Y]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.isHermitian.eq, Complex.star_def,
      Complex.conj_ofReal]
  have hX_herm : X.IsHermitian := by
    rw [show X = (Y + X) - Y by abel]; exact hplus.isHermitian.sub hY_herm
  have htr : ((Y + X) * (Y - X)).trace.re = hsNorm Y ^ 2 - hsNorm X ^ 2 := by
    have hmul : (Y + X) * (Y - X) = Y * Y - Y * X + X * Y - X * X := by
      simp only [Matrix.add_mul, Matrix.mul_sub]; abel
    rw [hmul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm X Y,
      sub_add_cancel, Complex.sub_re, ← hsNorm_sq_of_isHermitian hY_herm,
      ← hsNorm_sq_of_isHermitian hX_herm]
  have hle : hsNorm X ^ 2 ≤ hsNorm Y ^ 2 := by
    have h0 := posSemidef_trace_mul_nonneg hplus hminus
    rw [htr] at h0; linarith
  have hY_norm : hsNorm Y = ε * hsNorm B := by
    rw [hsNorm_smul, Complex.norm_real, Real.norm_of_nonneg hε]
  rw [← hY_norm]
  exact (sq_le_sq₀ (hsNorm_nonneg X) (hsNorm_nonneg Y)).mp hle

end HilbertSchmidtBounds

/-! ### 2. Second-moment Hilbert–Schmidt bound between uniform-phase and Haar moments -/

section UnifPhaseSecondMoment

private lemma perm_fin2_cases (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π; decide

private lemma fin2_balanced_iff {d : Type*} [DecidableEq d] (I J : Fin 2 → d) :
    (∀ a : d, (Finset.univ.filter fun r : Fin 2 ↦ I r = a).card =
      (Finset.univ.filter fun r : Fin 2 ↦ J r = a).card) ↔
    (J = I ∨ J = fun r ↦ I (Equiv.swap 0 1 r)) := by
  constructor
  · intro h
    have hI0 := h (I 0); have hI1 := h (I 1)
    simp only [Finset.card_filter, Fin.sum_univ_two] at hI0 hI1
    by_cases hI : I 0 = I 1
    · simp only [hI, ↓reduceIte] at hI0
      have hJ0 : J 0 = I 1 := by
        by_contra hne; simp only [hne, ↓reduceIte] at hI0; split_ifs at hI0 <;> omega
      have hJ1 : J 1 = I 1 := by
        by_contra hne; simp only [hne, ↓reduceIte] at hI0; split_ifs at hI0; omega
      left; ext r; fin_cases r <;> simp [hI, hJ0, hJ1]
    · have hI' : I 1 ≠ I 0 := Ne.symm hI
      simp only [hI, hI', ↓reduceIte] at hI0 hI1
      by_cases h00 : J 0 = I 0
      · have h11 : J 1 = I 1 := by
          by_contra hne
          have h10 : J 1 ≠ I 0 := by
            intro heq; simp only [h00, heq, ↓reduceIte] at hI0; omega
          have h01 : J 0 ≠ I 1 := by rw [h00]; exact hI
          simp only [h01, hne, ↓reduceIte] at hI1; omega
        left; ext r; fin_cases r <;> simp [h00, h11]
      · have h10 : J 1 = I 0 := by
          by_contra hne; simp only [h00, hne, ↓reduceIte] at hI0; omega
        have h01 : J 0 = I 1 := by
          have h11 : J 1 ≠ I 1 := by rw [h10]; exact hI
          by_contra hne; simp only [hne, h11, ↓reduceIte] at hI1; omega
        right; ext r; fin_cases r <;> simp [h10, h01]
  · rintro (rfl | rfl) a
    · rfl
    · simp only [Finset.card_filter, Fin.sum_univ_two, Equiv.swap_apply_left,
        Equiv.swap_apply_right, add_comm]

private lemma symSubspaceDim_two_mul_two (D : ℕ) :
    (Matrix.symSubspaceDim D 2 : ℝ) * 2 = (D : ℝ) * ((D : ℝ) + 1) := by
  have h := Matrix.factorial_mul_symSubspaceDim D 2
  rw [Nat.factorial_two, Finset.prod_range_succ, Finset.prod_range_one] at h
  exact_mod_cast (by linarith : Matrix.symSubspaceDim D 2 * 2 = D * (D + 1))

private lemma norm_sq_unifPhase_sub_haar_distinct_le {D : ℕ} (hD_pos : 0 < D) :
    ‖((D : ℂ) ^ 2)⁻¹ - ((Matrix.symSubspaceDim D 2 : ℂ)⁻¹) * (2 : ℂ)⁻¹‖ ^ 2 ≤
      (D : ℝ)⁻¹ ^ 6 := by
  have hDR_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hD_ne : (D : ℝ) ≠ 0 := hDR_pos.ne'
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hsymR := symSubspaceDim_two_mul_two D
  have hc : ((D : ℝ) ^ 2)⁻¹ - (Matrix.symSubspaceDim D 2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ =
      ((D : ℝ) ^ 2 * ((D : ℝ) + 1))⁻¹ := by
    rw [← mul_inv, hsymR]; field_simp [hD_ne, hD1_pos.ne']; ring
  have hreal : ((D : ℂ) ^ 2)⁻¹ - ((Matrix.symSubspaceDim D 2 : ℂ)⁻¹) * (2 : ℂ)⁻¹ =
      ((((D : ℝ) ^ 2 * ((D : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
    rw [← hc]; push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : ((D : ℝ) ^ 2 * ((D : ℝ) + 1))⁻¹ ≤ (D : ℝ)⁻¹ ^ 3 := by
    rw [inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (D : ℝ)]
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans (by ring_nf; rfl)

private lemma norm_sq_unifPhaseMoment_two_sub_haarStateMoment_apply_le
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] (I J : Fin 2 → d) :
    let D : ℕ := Fintype.card d
    ‖(unifPhaseMoment d 2 - Matrix.haarStateMoment d 2) I J‖ ^ 2 ≤
      if J = I then (if I 0 = I 1 then (D : ℝ)⁻¹ ^ 4 else (D : ℝ)⁻¹ ^ 6)
      else if J = (fun r ↦ I (Equiv.swap 0 1 r)) then (D : ℝ)⁻¹ ^ 6 else 0 := by
  let D : ℕ := Fintype.card d
  have hD_pos : 0 < D := Fintype.card_pos
  have hDR_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hD_ne : (D : ℝ) ≠ 0 := hDR_pos.ne'
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hsymR := symSubspaceDim_two_mul_two D
  have hperm_iff (π : Equiv.Perm (Fin 2)) :
      (fun r ↦ I (π r)) = J ↔
        (π = 1 ∧ J = I) ∨ (π = Equiv.swap 0 1 ∧ J = fun r ↦ I (Equiv.swap 0 1 r)) := by
    rcases perm_fin2_cases π with rfl | rfl <;> simp [eq_comm]
  rw [Matrix.sub_apply, unifPhaseMoment_apply, Matrix.haarStateMoment_apply, Nat.factorial_two]
  by_cases hJI : J = I
  · subst J
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((fin2_balanced_iff I I).mpr (Or.inl rfl)) h]
    by_cases hI : I 0 = I 1
    · simp only [↓reduceIte, hI]
      have hperm : (∑ π : Equiv.Perm (Fin 2),
          if (fun r ↦ I (π r)) = I then (1 : ℂ) else 0) = 2 := by
        have hall (π : Equiv.Perm (Fin 2)) : (fun r ↦ I (π r)) = I := by
          rcases perm_fin2_cases π with rfl | rfl <;> ext r <;> fin_cases r <;> simp [hI]
        simp [hall, Fintype.card_perm]
      rw [hperm]
      have hsym_inv : (Matrix.symSubspaceDim D 2 : ℝ)⁻¹ = 2 / ((D : ℝ) * ((D : ℝ) + 1)) := by
        have hsym_ne : (Matrix.symSubspaceDim D 2 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos hD_pos 2).ne'
        rw [eq_div_iff (by positivity), ← hsymR, ← mul_assoc, inv_mul_cancel₀ hsym_ne, one_mul]
      have hc : ((D : ℝ) ^ 2)⁻¹ - (Matrix.symSubspaceDim D 2 : ℝ)⁻¹ =
          (1 - (D : ℝ)) / ((D : ℝ) ^ 2 * ((D : ℝ) + 1)) := by
        rw [hsym_inv]; field_simp [hD_ne, hD1_pos.ne']; ring
      have hreal : ((Fintype.card d : ℂ) ^ 2)⁻¹ -
          ((Matrix.symSubspaceDim (Fintype.card d) 2 : ℂ)⁻¹) * ((2 : ℂ)⁻¹ * 2) =
          (((1 - (D : ℝ)) / ((D : ℝ) ^ 2 * ((D : ℝ) + 1)) : ℝ) : ℂ) := by
        change ((D : ℂ) ^ 2)⁻¹ - ((Matrix.symSubspaceDim D 2 : ℂ)⁻¹) * ((2 : ℂ)⁻¹ * 2) = _
        rw [show ((2 : ℂ)⁻¹ * 2) = 1 by norm_num, mul_one, ← hc]
        push_cast; rfl
      rw [Nat.cast_ofNat, hreal, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(1 - (D : ℝ)) / ((D : ℝ) ^ 2 * ((D : ℝ) + 1))| ≤ (D : ℝ)⁻¹ ^ 2 := by
        have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD_pos
        rw [abs_div, abs_of_nonpos (by linarith), abs_of_pos (by positivity), neg_sub,
          div_le_iff₀ (by positivity)]
        calc (D : ℝ) - 1 ≤ (D : ℝ) + 1 := by linarith
          _ = (D : ℝ)⁻¹ ^ 2 * ((D : ℝ) ^ 2 * ((D : ℝ) + 1)) := by field_simp [hD_ne]
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)
    · simp only [↓reduceIte, hI]
      have hswap_ne : (fun r ↦ I (Equiv.swap 0 1 r)) ≠ I := fun heq ↦
        hI (by simpa using (congrFun heq 0).symm)
      have hperm : (∑ π : Equiv.Perm (Fin 2),
          if (fun r ↦ I (π r)) = I then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 2)) (fun π _ hπ ↦ by
          rcases perm_fin2_cases π with rfl | rfl
          · exact absurd rfl hπ
          · simp [hswap_ne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      rw [hperm, mul_one, Nat.cast_ofNat]
      exact norm_sq_unifPhase_sub_haar_distinct_le hD_pos
  · by_cases hJsw : J = fun r ↦ I (Equiv.swap 0 1 r)
    · subst J
      simp only [hJI, ↓reduceIte]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ((fin2_balanced_iff I _).mpr (Or.inr rfl)) h]
      have hperm : (∑ π : Equiv.Perm (Fin 2),
          if (fun r ↦ I (π r)) = (fun r ↦ I (Equiv.swap 0 1 r)) then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single (Equiv.swap (0 : Fin 2) 1) (fun π _ hπ ↦ by
          rcases perm_fin2_cases π with rfl | rfl
          · simp [Ne.symm hJI]
          · exact absurd rfl hπ) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      rw [hperm, mul_one, Nat.cast_ofNat]
      exact norm_sq_unifPhase_sub_haar_distinct_le hD_pos
    · have hnot_bal : ¬ ∀ a : d, (Finset.univ.filter fun r : Fin 2 ↦ I r = a).card =
          (Finset.univ.filter fun r : Fin 2 ↦ J r = a).card := by
        rw [fin2_balanced_iff]; exact not_or.mpr ⟨hJI, hJsw⟩
      have hnot_perm : ∀ π : Equiv.Perm (Fin 2), (fun r ↦ I (π r)) ≠ J := fun π heq ↦ by
        rcases (hperm_iff π).mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact hJI h
        · exact hJsw h
      simp [hJI, hJsw, hnot_bal, hnot_perm]

/-- Squared Hilbert–Schmidt distance bound between the second uniform-phase moment and the second
Haar state moment on a `D`-dimensional Hilbert space. -/
theorem hsNorm_unifPhaseMoment_two_sub_haarStateMoment_sq_le
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    hsNorm (unifPhaseMoment d 2 - Matrix.haarStateMoment d 2) ^ 2 ≤
      3 / (Fintype.card d : ℝ) ^ 3 := by
  let D : ℕ := Fintype.card d
  have hD_pos : 0 < D := Fintype.card_pos
  have hDR_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  rw [hsNorm_sq_eq_sum]
  have hsum_J (I : Fin 2 → d) :
      ∑ J : Fin 2 → d, ‖(unifPhaseMoment d 2 - Matrix.haarStateMoment d 2) I J‖ ^ 2 ≤
        (if I 0 = I 1 then (D : ℝ)⁻¹ ^ 4 else 2 * (D : ℝ)⁻¹ ^ 6) := by
    refine (Finset.sum_le_sum fun J _ ↦
      norm_sq_unifPhaseMoment_two_sub_haarStateMoment_apply_le I J).trans ?_
    by_cases hI : I 0 = I 1
    · have hsw : (fun r ↦ I (Equiv.swap 0 1 r)) = I := by
        ext r; fin_cases r <;> simp [hI]
      simp only [hI, ↓reduceIte, hsw]
      rw [Finset.sum_eq_single I (fun J _ hJ ↦ by simp [hJ])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [D]
    · simp only [hI, ↓reduceIte]
      have hne : (fun r ↦ I (Equiv.swap 0 1 r)) ≠ I := fun heq ↦
        hI (by simpa using (congrFun heq 0).symm)
      rw [Finset.sum_eq_add I (fun r ↦ I (Equiv.swap 0 1 r)) hne.symm
        (fun J _ hJ ↦ by simp [hJ.1, hJ.2])
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, hne]
      linarith
  have hsplit : ∑ I : Fin 2 → d,
      (if I 0 = I 1 then (D : ℝ)⁻¹ ^ 4 else 2 * (D : ℝ)⁻¹ ^ 6) ≤
      ∑ I : Fin 2 → d, (if I 0 = I 1 then (D : ℝ)⁻¹ ^ 4 else 0) +
      ∑ _I : Fin 2 → d, 2 * (D : ℝ)⁻¹ ^ 6 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    split_ifs <;> linarith [pow_nonneg (inv_nonneg.mpr hDR_pos.le) 4,
      pow_nonneg (inv_nonneg.mpr hDR_pos.le) 6]
  have hterm1 : ∑ I : Fin 2 → d, (if I 0 = I 1 then (D : ℝ)⁻¹ ^ 4 else 0) = (D : ℝ)⁻¹ ^ 3 := by
    let eA : d × d ≃ (Fin 2 → d) :=
      ⟨fun p ↦ ![p.1, p.2], fun f ↦ (f 0, f 1), fun ⟨_, _⟩ ↦ rfl,
        fun f ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩
    rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
    have hi (a : d) :
        (∑ b : d, if eA (a, b) 0 = eA (a, b) 1 then (D : ℝ)⁻¹ ^ 4 else 0) = (D : ℝ)⁻¹ ^ 4 := by
      rw [Finset.sum_eq_single a
        (fun b _ hb ↦ ite_eq_right_iff.mpr fun heq ↦ (hb (by simpa [eA] using heq.symm)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact ite_eq_left_iff.mpr fun h ↦ (h (by simp [eA])).elim
    simp_rw [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
    have hD_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    field_simp [hD_ne]
  have hterm2 : ∑ _I : Fin 2 → d, 2 * (D : ℝ)⁻¹ ^ 6 ≤ 2 / (D : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      D, Nat.cast_pow]
    have h1 : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr hD_pos
    have hD_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    rw [show (Fintype.card d : ℝ) ^ 2 * (2 * ((Fintype.card d : ℝ)⁻¹ ^ 6)) =
        2 / (Fintype.card d : ℝ) ^ 4 by field_simp [hD_ne]]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ h1 (by omega : 3 ≤ 4))
  calc ∑ J : Fin 2 → d, ∑ I : Fin 2 → d,
        ‖(unifPhaseMoment d 2 - Matrix.haarStateMoment d 2) I J‖ ^ 2
      = ∑ I : Fin 2 → d, ∑ J : Fin 2 → d,
          ‖(unifPhaseMoment d 2 - Matrix.haarStateMoment d 2) I J‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ I : Fin 2 → d, (if I 0 = I 1 then (D : ℝ)⁻¹ ^ 4 else 2 * (D : ℝ)⁻¹ ^ 6) :=
        Finset.sum_le_sum fun I _ ↦ hsum_J I
    _ ≤ (D : ℝ)⁻¹ ^ 3 + 2 / (D : ℝ) ^ 3 := hsplit.trans (add_le_add hterm1.le hterm2)
    _ = 3 / (D : ℝ) ^ 3 := by ring

end UnifPhaseSecondMoment

/-! ### 3. Random-phase proxy variance bound for product-distribution amplitudes -/

section ProxyVariance

private def phaseBlockTwo {dA dB : Type*} (w : dA → ℝ)
    (θ : dA × dB → sphere (0 : ℂ) 1) (z : dB) : Matrix (Fin 2 → dA) (Fin 2 → dA) ℂ :=
  tensorPower 2 (pureStateProjector fun a ↦ (Real.sqrt (w a) : ℂ) * (θ (a, z) : ℂ))

private lemma prod_fin2_fiberwise {dA : Type*} [Fintype dA] [DecidableEq dA]
    (K : Fin 2 → dA) (g : dA → ℂ) :
    ∏ r : Fin 2, g (K r) =
      ∏ a : dA, (g a) ^ (Finset.univ.filter fun r : Fin 2 ↦ K r = a).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := K) (f := fun r ↦ g (K r)) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.prod_congr rfl fun a _ ↦
    (Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]).trans
      (Finset.prod_const _)

private lemma unnormalizedProjectedMoment_eq_sum_phaseBlockTwo {dA dB : Type*}
    [Fintype dB] [Nonempty dB] (w : dA → ℝ) (hw_nn : ∀ a, 0 ≤ w a)
    (θ : dA × dB → sphere (0 : ℂ) 1) :
    let D_B := Fintype.card dB
    let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (D_B : ℝ)) : ℂ)
    let q : dB → ℝ := fun _ ↦ (D_B : ℝ)⁻¹
    unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 =
      ∑ z : dB, ((D_B : ℂ)⁻¹) • phaseBlockTwo w θ z := by
  classical
  let D_B := Fintype.card dB
  have hDBC_ne : (D_B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := dB)).ne'
  dsimp only
  rw [unnormalizedProjectedMoment_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hq_pow : (((D_B : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 - ((2 : ℕ) : ℤ)) = (D_B : ℂ) := by
    rw [show (1 - ((2 : ℕ) : ℤ)) = -1 by rfl, zpow_neg_one]; simp
  have hcb : condBlockProjector
      (randomPhaseVec (fun p : dA × dB ↦ (Real.sqrt (w p.1 / (D_B : ℝ)) : ℂ)) θ) z =
      ((D_B : ℂ)⁻¹) • pureStateProjector (fun a ↦ (Real.sqrt (w a) : ℂ) * (θ (a, z) : ℂ)) := by
    ext a b
    simp only [condBlockProjector_apply, randomPhaseVec_apply, Matrix.smul_apply,
      pureStateProjector_apply, smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Real.sqrt_div (hw_nn a), Real.sqrt_div (hw_nn b), Complex.ofReal_div,
      Complex.star_def, map_mul, map_div₀, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (D_B : ℝ) : ℂ)⁻¹) * ((Real.sqrt (D_B : ℝ) : ℂ)⁻¹) = (D_B : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast]
    rw [← hsq]; ring
  rw [hq_pow, hcb, tensorPower_smul, smul_smul, pow_two, ← mul_assoc,
    mul_inv_cancel₀ hDBC_ne, one_mul, phaseBlockTwo]

private lemma phaseBlockTwo_apply_factor {dA dB : Type*}
    (w : dA → ℝ) (θ : dA × dB → sphere (0 : ℂ) 1) (z : dB) (I J : Fin 2 → dA) :
    let ψA : dA → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ)
    phaseBlockTwo w θ z I J = (∏ r : Fin 2, ψA (I r) * star (ψA (J r))) *
      ((∏ r : Fin 2, (θ (I r, z) : ℂ)) * (∏ r : Fin 2, star (θ (J r, z) : ℂ))) := by
  simp only [phaseBlockTwo, tensorPower_apply, pureStateProjector_apply, star_mul',
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ by ring

private lemma prod_amp_mul_star_of_balanced {dA : Type*} [Finite dA] [DecidableEq dA]
    (ψA : dA → ℂ) {I J : Fin 2 → dA}
    (hbal : ∀ a : dA, (Finset.univ.filter fun r : Fin 2 ↦ I r = a).card =
      (Finset.univ.filter fun r : Fin 2 ↦ J r = a).card) :
    ∏ r : Fin 2, ψA (I r) * star (ψA (J r)) = ∏ r : Fin 2, (‖ψA (I r)‖ ^ 2 : ℂ) := by
  let := Fintype.ofFinite dA
  have hm : ∏ r : Fin 2, star (ψA (J r)) = ∏ r : Fin 2, star (ψA (I r)) := by
    rw [prod_fin2_fiberwise J (fun a ↦ star (ψA a)),
      prod_fin2_fiberwise I (fun a ↦ star (ψA a))]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [hbal a]
  rw [Finset.prod_mul_distrib, hm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [Complex.star_def, Complex.mul_conj']

private lemma integral_phaseBlockTwo_apply {dA dB : Type*} [Fintype dA] [Fintype dB]
    (w : dA → ℝ) (z : dB) (I J : Fin 2 → dA) :
    ∫ θ, phaseBlockTwo w θ z I J ∂phaseTorusMeasure (dA × dB) =
      randomPhaseMoment (fun a ↦ (Real.sqrt (w a) : ℂ)) 2 I J := by
  classical
  let ψA : dA → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ)
  let m : dA × dB → ℕ := fun p ↦
    if p.2 = z then (Finset.univ.filter fun r : Fin 2 ↦ I r = p.1).card else 0
  let n : dA × dB → ℕ := fun p ↦
    if p.2 = z then (Finset.univ.filter fun r : Fin 2 ↦ J r = p.1).card else 0
  have hpt (θ : dA × dB → sphere (0 : ℂ) 1) :
      phaseBlockTwo w θ z I J = (∏ r : Fin 2, ψA (I r) * star (ψA (J r))) *
        ∏ p : dA × dB, (θ p : ℂ) ^ (m p) * (star (θ p : ℂ)) ^ (n p) := by
    have hprod : ∏ p : dA × dB, (θ p : ℂ) ^ (m p) * (star (θ p : ℂ)) ^ (n p) =
        (∏ r : Fin 2, (θ (I r, z) : ℂ)) * (∏ r : Fin 2, star (θ (J r, z) : ℂ)) := by
      rw [Fintype.prod_prod_type]
      have h_in (a : dA) : ∏ b : dB, (θ (a, b) : ℂ) ^ (m (a, b)) *
          (star (θ (a, b) : ℂ)) ^ (n (a, b)) =
          (θ (a, z) : ℂ) ^ (Finset.univ.filter fun r : Fin 2 ↦ I r = a).card *
            (star (θ (a, z) : ℂ)) ^ (Finset.univ.filter fun r : Fin 2 ↦ J r = a).card := by
        rw [Finset.prod_eq_single z (fun b _ hb ↦ by simp [m, n, hb])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp [m, n]
      simp_rw [h_in, Finset.prod_mul_distrib, prod_fin2_fiberwise I (fun a ↦ (θ (a, z) : ℂ)),
        prod_fin2_fiberwise J (fun a ↦ star (θ (a, z) : ℂ))]
    rw [hprod, phaseBlockTwo_apply_factor]
  simp_rw [hpt, integral_const_mul, phaseTorusMeasure_def, integral_fintype_prod_eq_prod
    (f := fun p (ζ : sphere (0 : ℂ) 1) ↦ (ζ : ℂ) ^ (m p) * (star (ζ : ℂ)) ^ (n p)),
    integral_circle_pow_mul_star]
  rw [randomPhaseMoment_apply]
  by_cases hbal : ∀ a : dA, (Finset.univ.filter fun r : Fin 2 ↦ I r = a).card =
      (Finset.univ.filter fun r : Fin 2 ↦ J r = a).card
  · have hmn : ∀ p : dA × dB, m p = n p := fun ⟨a, b⟩ ↦ by
      dsimp only [m, n]; split_ifs <;> [exact hbal a; rfl]
    have hp1 : (∏ p : dA × dB, if m p = n p then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun p _ ↦ by simp [hmn p]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hbal h, hp1, mul_one]
    exact prod_amp_mul_star_of_balanced ψA hbal
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbal]
    push Not at hbal; obtain ⟨a, ha⟩ := hbal
    rw [Finset.prod_eq_zero (Finset.mem_univ (a, z)) (by simp [m, n, ha]), mul_zero]

private lemma integral_phaseBlockTwo_mul_offDiag {dA dB : Type*} [Fintype dA] [Fintype dB]
    (w : dA → ℝ) {z z' : dB} (hzz' : z ≠ z') (I J : Fin 2 → dA) :
    let M_RP := randomPhaseMoment (fun a ↦ (Real.sqrt (w a) : ℂ)) 2
    ∫ θ, phaseBlockTwo w θ z I J * phaseBlockTwo w θ z' J I ∂phaseTorusMeasure (dA × dB) =
      M_RP I J * M_RP J I := by
  classical
  let ψA : dA → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ)
  let m : dA × dB → ℕ := fun p ↦
    if p.2 = z then (Finset.univ.filter fun r : Fin 2 ↦ I r = p.1).card
    else if p.2 = z' then (Finset.univ.filter fun r : Fin 2 ↦ J r = p.1).card else 0
  let n : dA × dB → ℕ := fun p ↦
    if p.2 = z then (Finset.univ.filter fun r : Fin 2 ↦ J r = p.1).card
    else if p.2 = z' then (Finset.univ.filter fun r : Fin 2 ↦ I r = p.1).card else 0
  have hpt (θ : dA × dB → sphere (0 : ℂ) 1) :
      phaseBlockTwo w θ z I J * phaseBlockTwo w θ z' J I =
        ((∏ r : Fin 2, ψA (I r) * star (ψA (J r))) *
          (∏ r : Fin 2, ψA (J r) * star (ψA (I r)))) *
        ∏ p : dA × dB, (θ p : ℂ) ^ (m p) * (star (θ p : ℂ)) ^ (n p) := by
    have hprod : ∏ p : dA × dB, (θ p : ℂ) ^ (m p) * (star (θ p : ℂ)) ^ (n p) =
        ((∏ r : Fin 2, (θ (I r, z) : ℂ)) * (∏ r : Fin 2, star (θ (J r, z) : ℂ))) *
        ((∏ r : Fin 2, (θ (J r, z') : ℂ)) * (∏ r : Fin 2, star (θ (I r, z') : ℂ))) := by
      rw [Fintype.prod_prod_type]
      have h_in (a : dA) :
          (∏ b : dB, (θ (a, b) : ℂ) ^ (m (a, b)) * (star (θ (a, b) : ℂ)) ^ (n (a, b))) =
            ((θ (a, z) : ℂ) ^ (Finset.univ.filter fun r : Fin 2 ↦ I r = a).card *
              (star (θ (a, z) : ℂ)) ^ (Finset.univ.filter fun r : Fin 2 ↦ J r = a).card) *
            ((θ (a, z') : ℂ) ^ (Finset.univ.filter fun r : Fin 2 ↦ J r = a).card *
              (star (θ (a, z') : ℂ)) ^ (Finset.univ.filter fun r : Fin 2 ↦ I r = a).card) := by
        rw [Finset.prod_eq_mul z z' hzz'
          (fun b _ hb ↦ by dsimp only [m, n]; simp [hb.1, hb.2])
          (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        dsimp only [m, n]; simp [hzz'.symm]
      simp_rw [h_in, Finset.prod_mul_distrib, prod_fin2_fiberwise I (fun a ↦ (θ (a, z) : ℂ)),
        prod_fin2_fiberwise J (fun a ↦ star (θ (a, z) : ℂ)),
        prod_fin2_fiberwise J (fun a ↦ (θ (a, z') : ℂ)),
        prod_fin2_fiberwise I (fun a ↦ star (θ (a, z') : ℂ))]
    rw [hprod, phaseBlockTwo_apply_factor w θ z I J, phaseBlockTwo_apply_factor w θ z' J I]
    ring
  simp_rw [hpt, integral_const_mul, phaseTorusMeasure_def, integral_fintype_prod_eq_prod
    (f := fun p (ζ : sphere (0 : ℂ) 1) ↦ (ζ : ℂ) ^ (m p) * (star (ζ : ℂ)) ^ (n p)),
    integral_circle_pow_mul_star]
  rw [randomPhaseMoment_apply, randomPhaseMoment_apply]
  by_cases hbal : ∀ a : dA, (Finset.univ.filter fun r : Fin 2 ↦ I r = a).card =
      (Finset.univ.filter fun r : Fin 2 ↦ J r = a).card
  · have hmn : ∀ p : dA × dB, m p = n p := fun ⟨a, b⟩ ↦ by
      dsimp only [m, n]; split_ifs <;> [exact hbal a; exact (hbal a).symm; rfl]
    have hp1 : (∏ p : dA × dB, if m p = n p then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun p _ ↦ by simp [hmn p]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hbal h,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun a ↦ (hbal a).symm) h, hp1, mul_one,
      prod_amp_mul_star_of_balanced ψA hbal,
      prod_amp_mul_star_of_balanced ψA fun a ↦ (hbal a).symm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbal,
      ite_eq_right_iff.mpr fun h ↦ absurd (fun a ↦ (h a).symm) hbal, zero_mul]
    push Not at hbal; obtain ⟨a, ha⟩ := hbal
    rw [Finset.prod_eq_zero (Finset.mem_univ (a, z)) (by simp [m, n, ha]), mul_zero]

private lemma trace_phaseBlockTwo_mul_self {dA dB : Type*} [Fintype dA]
    (w : dA → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : dA, w a = 1)
    (θ : dA × dB → sphere (0 : ℂ) 1) (z : dB) :
    (phaseBlockTwo w θ z * phaseBlockTwo w θ z).trace = 1 := by
  classical
  let v : dA → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ) * (θ (a, z) : ℂ)
  have hv : ∑ a : dA, ‖v a‖ ^ 2 = 1 := by
    simp only [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mem_sphere_zero_iff_norm.mp (θ _).2, mul_one, Real.sq_sqrt (hw_nn _), hw_sum]
  have hP_sq : pureStateProjector v * pureStateProjector v = pureStateProjector v := by
    ext a b
    simp only [Matrix.mul_apply, pureStateProjector_apply]
    calc ∑ l : dA, v a * star (v l) * (v l * star (v b))
        = v a * (∑ l : dA, ((‖v l‖ ^ 2 : ℝ) : ℂ)) * star (v b) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Complex.ofReal_pow, ← Complex.mul_conj' (v l), ← Complex.star_def]; ring
      _ = v a * star (v b) := by
          rw [← Complex.ofReal_sum, hv, Complex.ofReal_one, mul_one]
  change (tensorPower 2 (pureStateProjector v) * tensorPower 2 (pureStateProjector v)).trace = 1
  rw [tensorPower_mul, hP_sq, trace_tensorPower, trace_pureStateProjector]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, hv, Complex.ofReal_one, one_pow]

private lemma continuous_phaseBlockTwo_apply {dA dB : Type*}
    (w : dA → ℝ) (z : dB) (I J : Fin 2 → dA) :
    Continuous (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦ phaseBlockTwo w θ z I J) := by
  simp only [phaseBlockTwo, tensorPower_apply, pureStateProjector_apply]
  exact continuous_finsetProd _ fun r _ ↦
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply (I r, z)))).mul
      (continuous_star.comp (continuous_const.mul
        (continuous_subtype_val.comp (continuous_apply (J r, z)))))

private lemma integrable_phaseBlockTwo_apply {dA dB : Type*} [Fintype dA] [Fintype dB]
    (w : dA → ℝ) (z : dB) (I J : Fin 2 → dA) :
    Integrable (fun θ ↦ phaseBlockTwo w θ z I J) (phaseTorusMeasure (dA × dB)) :=
  (continuous_phaseBlockTwo_apply w z I J).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_phaseBlockTwo_mul_apply {dA dB : Type*} [Fintype dA] [Fintype dB]
    (w : dA → ℝ) (z z' : dB) (I J : Fin 2 → dA) :
    Integrable (fun θ ↦ phaseBlockTwo w θ z I J * phaseBlockTwo w θ z' J I)
      (phaseTorusMeasure (dA × dB)) :=
  ((continuous_phaseBlockTwo_apply w z I J).mul
    (continuous_phaseBlockTwo_apply w z' J I)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_trace_projected_mul_randomPhaseMoment {dA dB : Type*}
    [Fintype dA] [Fintype dB] [Nonempty dB]
    (w : dA → ℝ) (hw_nn : ∀ a, 0 ≤ w a) :
    let D_B := Fintype.card dB
    let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (D_B : ℝ)) : ℂ)
    let q : dB → ℝ := fun _ ↦ (D_B : ℝ)⁻¹
    let M_RP := randomPhaseMoment (fun a ↦ (Real.sqrt (w a) : ℂ)) 2
    Integrable (fun θ ↦ (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace)
        (phaseTorusMeasure (dA × dB)) ∧
      ∫ θ, (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace
        ∂phaseTorusMeasure (dA × dB) = (M_RP * M_RP).trace := by
  classical
  let D_B := Fintype.card dB
  let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (D_B : ℝ)) : ℂ)
  let q : dB → ℝ := fun _ ↦ (D_B : ℝ)⁻¹
  let M_RP := randomPhaseMoment (fun a ↦ (Real.sqrt (w a) : ℂ)) 2
  have hDBC_ne : (D_B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := dB)).ne'
  have hpt (θ : dA × dB → sphere (0 : ℂ) 1) :
      (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace =
        ∑ z : dB, ∑ I : Fin 2 → dA, ∑ J : Fin 2 → dA,
          ((D_B : ℂ)⁻¹ * M_RP J I) * phaseBlockTwo w θ z I J := by
    rw [unnormalizedProjectedMoment_eq_sum_phaseBlockTwo w hw_nn θ, Finset.sum_mul,
      Matrix.trace_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by ring
  have hint : Integrable (fun θ ↦
      (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace)
      (phaseTorusMeasure (dA × dB)) := by
    rw [show (fun θ ↦ (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace) =
        fun θ ↦ ∑ z : dB, ∑ I : Fin 2 → dA, ∑ J : Fin 2 → dA,
          ((D_B : ℂ)⁻¹ * M_RP J I) * phaseBlockTwo w θ z I J from funext hpt]
    exact integrable_finsetSum Finset.univ fun z _ ↦
      integrable_finsetSum Finset.univ fun I _ ↦
        integrable_finsetSum Finset.univ fun J _ ↦
          (integrable_phaseBlockTwo_apply w z I J).const_mul _
  refine ⟨hint, ?_⟩
  change ∫ θ, (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace
    ∂phaseTorusMeasure (dA × dB) = (M_RP * M_RP).trace
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun z _ ↦
    integrable_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦
        (integrable_phaseBlockTwo_apply w z I J).const_mul _]
  have hsum_z : ∑ z : dB, ∫ θ, ∑ I : Fin 2 → dA, ∑ J : Fin 2 → dA,
      ((D_B : ℂ)⁻¹ * M_RP J I) * phaseBlockTwo w θ z I J ∂phaseTorusMeasure (dA × dB) =
      ∑ _z : dB, (D_B : ℂ)⁻¹ * (M_RP * M_RP).trace := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦
        (integrable_phaseBlockTwo_apply w z I J).const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun J _ ↦
      (integrable_phaseBlockTwo_apply w z _ J).const_mul _,
      integral_const_mul, integral_phaseBlockTwo_apply w z, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
  rw [hsum_z, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hDBC_ne, one_mul]

private lemma integral_trace_projected_mul_self {dA dB : Type*}
    [Fintype dA] [Fintype dB] [Nonempty dB]
    (w : dA → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : dA, w a = 1) :
    let D_B := Fintype.card dB
    let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (D_B : ℝ)) : ℂ)
    let q : dB → ℝ := fun _ ↦ (D_B : ℝ)⁻¹
    let M_RP := randomPhaseMoment (fun a ↦ (Real.sqrt (w a) : ℂ)) 2
    Integrable (fun θ ↦ (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
          unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace)
        (phaseTorusMeasure (dA × dB)) ∧
      ∫ θ, (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
          unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace
        ∂phaseTorusMeasure (dA × dB) =
        ((D_B : ℂ)⁻¹) +
          (((D_B : ℂ) * ((D_B : ℂ) - 1)) / (D_B : ℂ) ^ 2) * (M_RP * M_RP).trace := by
  classical
  let D_B := Fintype.card dB
  let μRP := phaseTorusMeasure (dA × dB)
  let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (D_B : ℝ)) : ℂ)
  let q : dB → ℝ := fun _ ↦ (D_B : ℝ)⁻¹
  let M_RP := randomPhaseMoment (fun a ↦ (Real.sqrt (w a) : ℂ)) 2
  have hDB_pos : 0 < D_B := Fintype.card_pos
  have hDBC_ne : (D_B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDB_pos.ne'
  have hpt (θ : dA × dB → sphere (0 : ℂ) 1) :
      (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
        unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace =
        ∑ z : dB, ∑ z' : dB,
          ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (phaseBlockTwo w θ z * phaseBlockTwo w θ z').trace := by
    rw [unnormalizedProjectedMoment_eq_sum_phaseBlockTwo w hw_nn θ, Finset.sum_mul,
      Matrix.trace_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hint_zz (z z' : dB) : Integrable (fun θ ↦
      ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (phaseBlockTwo w θ z * phaseBlockTwo w θ z').trace) μRP := by
    have heq : (fun θ ↦ ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) *
          (phaseBlockTwo w θ z * phaseBlockTwo w θ z').trace) =
        fun θ ↦ ∑ I : Fin 2 → dA, ∑ J : Fin 2 → dA,
          ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (phaseBlockTwo w θ z I J * phaseBlockTwo w θ z' J I) := by
      funext θ; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦
        (integrable_phaseBlockTwo_mul_apply w z z' I J).const_mul _
  have hint : Integrable (fun θ ↦ (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
      unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace) μRP := by
    rw [show (fun θ ↦ (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
          unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace) =
        fun θ ↦ ∑ z : dB, ∑ z' : dB, ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) *
          (phaseBlockTwo w θ z * phaseBlockTwo w θ z').trace from funext hpt]
    exact integrable_finsetSum Finset.univ fun z _ ↦
      integrable_finsetSum Finset.univ fun z' _ ↦ hint_zz z z'
  refine ⟨hint, ?_⟩
  change ∫ θ, (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
      unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace ∂μRP =
    ((D_B : ℂ)⁻¹) + (((D_B : ℂ) * ((D_B : ℂ) - 1)) / (D_B : ℂ) ^ 2) * (M_RP * M_RP).trace
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun z _ ↦
    integrable_finsetSum Finset.univ fun z' _ ↦ hint_zz z z']
  have hterm (z z' : dB) : ∫ θ, ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) *
      (phaseBlockTwo w θ z * phaseBlockTwo w θ z').trace ∂μRP =
      if z = z' then (D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹
      else ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (M_RP * M_RP).trace := by
    split_ifs with hzz'
    · subst hzz'
      simp_rw [trace_phaseBlockTwo_mul_self w hw_nn hw_sum _ z, mul_one, integral_const,
        probReal_univ, one_smul]
    · rw [integral_const_mul]
      congr 1
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [integral_finsetSum Finset.univ fun I _ ↦ integrable_finsetSum Finset.univ fun J _ ↦
        integrable_phaseBlockTwo_mul_apply w z z' I J]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun J _ ↦
        integrable_phaseBlockTwo_mul_apply w z z' I J]
      exact Finset.sum_congr rfl fun J _ ↦ integral_phaseBlockTwo_mul_offDiag w hzz' I J
  have hsum_in : ∑ z : dB, ∫ θ, ∑ z' : dB, ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) *
      (phaseBlockTwo w θ z * phaseBlockTwo w θ z').trace ∂μRP =
      ∑ z : dB, ∑ z' : dB,
        if z = z' then (D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹
        else ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (M_RP * M_RP).trace := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun z' _ ↦ hint_zz z z']
    exact Finset.sum_congr rfl fun z' _ ↦ hterm z z'
  rw [hsum_in]
  have hsplit_z (z : dB) : (∑ z' : dB, if z = z' then (D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹
      else ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (M_RP * M_RP).trace) =
      (D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹ + ((D_B : ℂ) - 1) *
        (((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (M_RP * M_RP).trace) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    congr 1
    have hconst : ∀ z' ∈ Finset.univ.erase z, (if z = z' then (D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹
        else ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (M_RP * M_RP).trace) =
        ((D_B : ℂ)⁻¹ * (D_B : ℂ)⁻¹) * (M_RP * M_RP).trace := fun z' hz' ↦
      ite_eq_right_iff.mpr fun heq ↦ (Finset.ne_of_mem_erase hz' heq.symm).elim
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      Nat.cast_sub (by omega : 1 ≤ D_B), Nat.cast_one, smul_eq_mul]
  simp_rw [hsplit_z, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
  rw [show (Fintype.card dB : ℂ) = (D_B : ℂ) from rfl]
  field_simp [hDBC_ne]

/-- Hilbert–Schmidt proxy variance bound `≤ D_B⁻¹` for the second unnormalized projected moment of
a product-distribution random-phase state. -/
theorem randomPhase_proxy_variance_le_product {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [Nonempty dB] (w : dA → ℝ) (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : dA, w a = 1) :
    let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (Fintype.card dB : ℝ)) : ℂ)
    let ψA : dA → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ)
    let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
    ∫ θ, hsNorm (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 -
        randomPhaseMoment ψA 2) ^ 2 ∂phaseTorusMeasure (dA × dB) ≤
      (Fintype.card dB : ℝ)⁻¹ := by
  classical
  let D_B := Fintype.card dB
  let μRP := phaseTorusMeasure (dA × dB)
  let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (D_B : ℝ)) : ℂ)
  let ψA : dA → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ)
  let q : dB → ℝ := fun _ ↦ (D_B : ℝ)⁻¹
  let M_RP := randomPhaseMoment ψA 2
  have hDBR_pos : (0 : ℝ) < D_B := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hcont_YM, hYM⟩ := integral_trace_projected_mul_randomPhaseMoment (dB := dB) w hw_nn
  obtain ⟨hcont_YY, hYY⟩ := integral_trace_projected_mul_self (dB := dB) w hw_nn hw_sum
  have hcont_YM' : Integrable (fun θ ↦
      (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace) μRP := hcont_YM
  have hYM' : ∫ θ, (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace ∂μRP =
      (M_RP * M_RP).trace := hYM
  have hcont_YY' : Integrable (fun θ ↦ (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
      unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace) μRP := hcont_YY
  have hYY' : ∫ θ, (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
      unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace ∂μRP =
      ((D_B : ℂ)⁻¹) +
        (((D_B : ℂ) * ((D_B : ℂ) - 1)) / (D_B : ℂ) ^ 2) * (M_RP * M_RP).trace := hYY
  have hY_herm (θ) : (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).IsHermitian :=
    isHermitian_unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2
  have hM_herm : M_RP.IsHermitian := isHermitian_randomPhaseMoment ψA 2
  have hsq_eq (θ) := hsNorm_sq_sub_of_isHermitian (hY_herm θ) hM_herm
  change ∫ θ, hsNorm (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 - M_RP) ^ 2 ∂μRP ≤
      (D_B : ℝ)⁻¹
  simp_rw [hsq_eq]
  have hYY_re : Integrable (fun θ ↦ (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
      unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace.re) μRP := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hcont_YY'
  have hYM_re : Integrable (fun θ ↦
      (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace.re) μRP := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hcont_YM'
  rw [integral_sub_add_real hYY_re (hYM_re.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hre1 : (∫ θ, (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 *
      unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2).trace.re ∂μRP) =
      (D_B : ℝ)⁻¹ + ((D_B : ℝ) * ((D_B : ℝ) - 1) / (D_B : ℝ) ^ 2) * hsNorm M_RP ^ 2 := by
    have hc := congrArg Complex.re hYY'
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hcont_YY']
      at hc
    simp only [Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      ← hsNorm_sq_of_isHermitian hM_herm] at hc
    exact hc
  have hre2 : (∫ θ, (unnormalizedProjectedMoment q (randomPhaseVec ψ₀ θ) 2 * M_RP).trace.re
      ∂μRP) = hsNorm M_RP ^ 2 := by
    have hc := congrArg Complex.re hYM'
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hcont_YM']
      at hc
    simpa only [Complex.reCLM_apply, ← hsNorm_sq_of_isHermitian hM_herm] using hc
  rw [hre1, hre2, ← hsNorm_sq_of_isHermitian hM_herm]
  have hcoeff : ((D_B : ℝ) * ((D_B : ℝ) - 1) / (D_B : ℝ) ^ 2) * hsNorm M_RP ^ 2 ≤
      hsNorm M_RP ^ 2 := by
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [div_le_one (by positivity)]
    nlinarith only [show (0 : ℝ) ≤ (D_B : ℝ) from hDBR_pos.le]
  linarith

/-- Integrability of the squared Hilbert–Schmidt distance from a fixed target matrix `M` over the
random-phase torus measure. -/
theorem integrable_hsNorm_sq_randomPhase_sub {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] (U : Matrix (dA × dB) (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ)
    (q : dB → ℝ) (k : ℕ) (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) :
    Integrable (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
      hsNorm (unnormalizedProjectedMoment q (U.mulVec (randomPhaseVec ψ₀ θ)) k - M) ^ 2)
      (phaseTorusMeasure (dA × dB)) := by
  classical
  have hcoord (p : dA × dB) :
      Continuous (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
        U.mulVec (randomPhaseVec ψ₀ θ) p) := by
    simp only [Matrix.mulVec, dotProduct, randomPhaseVec_apply]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply j)))
  have hcont_ent (I J : Fin k → dA) :
      Continuous (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
        (unnormalizedProjectedMoment q (U.mulVec (randomPhaseVec ψ₀ θ)) k - M) I J) := by
    simp_rw [Matrix.sub_apply, unnormalizedProjectedMoment_apply, tensorPower_apply,
      condBlockProjector_apply]
    refine (continuous_finsetSum _ fun z _ ↦ continuous_const.mul <|
      continuous_finsetProd _ fun r _ ↦ (hcoord (I r, z)).mul
        (continuous_star.comp (hcoord (J r, z)))).sub
      continuous_const
  have hcont : Continuous (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
      hsNorm (unnormalizedProjectedMoment q (U.mulVec (randomPhaseVec ψ₀ θ)) k - M) ^ 2) := by
    simp_rw [hsNorm_sq_eq_sum]
    exact continuous_finsetSum _ fun J _ ↦ continuous_finsetSum _ fun I _ ↦
      ((hcont_ent I J).norm).pow 2
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end ProxyVariance

end Papers.arxiv_2601_00266
