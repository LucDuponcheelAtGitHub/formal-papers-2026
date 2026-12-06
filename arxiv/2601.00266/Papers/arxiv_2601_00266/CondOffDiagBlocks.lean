module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266v3, https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00266.Defs

import Papers.arxiv_2601_00266.ScroogeMomentProperties

/-!
# Off-Diagonal Conditional Blocks and Cross-Replica Permutation Trace Bounds

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, Appendix D): off-diagonal
conditional blocks `\sigma_{A|z z'} = (I_A \otimes \langle z|)\sigma(I_A \otimes |z'\rangle)`,
Schatten-1 Cauchy–Schwarz bounds `‖σ_{A|z z'}‖₁² ≤ Re⟨z|σ_B|z⟩ Re⟨z'|σ_B|z'⟩`, block
Hilbert–Schmidt decomposition `∑_{z,z'} ‖σ_{A|z z'}‖₂² = ‖σ‖₂²`, squared trace-norm sum bound
`≤ D_A ‖σ‖₂²`, and general permutation trace-contraction inequality `norm_sum_prod_perm_le`.

## Main declarations
* `condOffDiagBlock`, `condOffDiagBlock_def`, `condOffDiagBlock_apply`, `condOffDiagBlock_self`:
  off-diagonal conditional block definitions and diagonal specialization.
* `conjTranspose_condOffDiagBlock_eq`, `conjTranspose_condOffDiagBlock`: adjoint identities.
* `traceNorm_condOffDiagBlock_sq_le`, `sum_hsNorm_condOffDiagBlock_sq`,
  `sum_traceNorm_condOffDiagBlock_sq_le`: block trace-norm and Hilbert–Schmidt bounds.
* `norm_sum_prod_perm_le`: cycle-factorized trace-norm contraction bound for arbitrary
  permutations of matrix products.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Appendix D.
-/

public section
noncomputable section

open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

section CondOffDiagBlocks
variable {dA dB : Type*}

/-- Off-diagonal conditional block `\sigma_{A|z z'} = (I_A \otimes \langle z|)\sigma(I_A \otimes
|z'\rangle)` on subsystem `A` (`arXiv:2601.00266v3`, Appendix D). -/
def condOffDiagBlock (σ : Matrix (dA × dB) (dA × dB) ℂ) (z z' : dB) : Matrix dA dA ℂ :=
  Matrix.of fun iA jA ↦ σ (iA, z) (jA, z')

/-- Definitional expansion of `condOffDiagBlock`. -/
theorem condOffDiagBlock_def (σ : Matrix (dA × dB) (dA × dB) ℂ) (z z' : dB) :
    condOffDiagBlock σ z z' = Matrix.of fun iA jA ↦ σ (iA, z) (jA, z') := by rfl

/-- Entrywise evaluation of `condOffDiagBlock`. -/
@[simp, grind =] theorem condOffDiagBlock_apply (σ : Matrix (dA × dB) (dA × dB) ℂ) (z z' : dB)
    (iA jA : dA) : condOffDiagBlock σ z z' iA jA = σ (iA, z) (jA, z') := by rfl

/-- On the diagonal `z = z'`, `condOffDiagBlock σ z z` equals `condMixedBlock σ z`. -/
@[simp] theorem condOffDiagBlock_self (σ : Matrix (dA × dB) (dA × dB) ℂ) (z : dB) :
    condOffDiagBlock σ z z = condMixedBlock σ z := by ext; simp

/-- Conjugate transpose of `condOffDiagBlock` for arbitrary `σ`. -/
@[simp] theorem conjTranspose_condOffDiagBlock_eq (σ : Matrix (dA × dB) (dA × dB) ℂ)
    (z z' : dB) : (condOffDiagBlock σ z z')ᴴ = condOffDiagBlock σᴴ z' z := by ext; simp

/-- For Hermitian `σ`, `(condOffDiagBlock σ z z')ᴴ = condOffDiagBlock σ z' z`. -/
theorem conjTranspose_condOffDiagBlock {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsHermitian)
    (z z' : dB) : (condOffDiagBlock σ z z')ᴴ = condOffDiagBlock σ z' z := by
  rw [conjTranspose_condOffDiagBlock_eq, hσ.eq]

/-- Cauchy–Schwarz / Schatten Hölder bound on off-diagonal blocks (`arXiv:2601.00266v3`,
Appendix D): for positive semidefinite `σ`,
`‖σ_{A|z z'}‖₁² ≤ Re⟨z|σ_B|z⟩ · Re⟨z'|σ_B|z'⟩`. -/
theorem traceNorm_condOffDiagBlock_sq_le [Fintype dA] [DecidableEq dA] [Finite dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) (z z' : dB) :
    traceNorm (condOffDiagBlock σ z z') ^ 2 ≤
      (σ.partialTraceLeft z z).re * (σ.partialTraceLeft z' z').re := by
  classical
  let _ := Fintype.ofFinite dB
  let R (w : dB) : Matrix dA (dA × dB) ℂ := Matrix.of fun iA p ↦ sqrtDensity σ (iA, w) p
  have hfact (w₁ w₂ : dB) : R w₁ * (R w₂)ᴴ = condOffDiagBlock σ w₁ w₂ := by
    ext iA jA; simp only [R, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      condOffDiagBlock_apply]
    rw [show (∑ p : dA × dB, sqrtDensity σ (iA, w₁) p * star (sqrtDensity σ (jA, w₂) p)) =
        (sqrtDensity σ * sqrtDensity σ) (iA, w₁) (jA, w₂) by
      simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Matrix.conjTranspose_apply, conjTranspose_sqrtDensity], sqrtDensity_mul_self hσ]
  obtain ⟨U, hU⟩ := exists_unitary_trace_mul_eq_traceNorm (condOffDiagBlock σ z z')
  let A : Matrix dA (dA × dB) ℂ := U.1 * R z
  have htr : (U.1 * condOffDiagBlock σ z z').trace =
      ∑ q : dA × (dA × dB), A q.1 q.2 * star (R z' q.1 q.2) := by
    rw [← hfact z z', ← Matrix.mul_assoc, Fintype.sum_prod_type]
    simp [A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hsq_norm (M : Matrix dA (dA × dB) ℂ) :
      ∑ q : dA × (dA × dB), ‖M q.1 q.2‖ ^ 2 = (M * Mᴴ).trace.re := by
    rw [Fintype.sum_prod_type]
    change ∑ iA : dA, ∑ p : dA × dB, ‖M iA p‖ ^ 2 = (∑ iA : dA, (M * Mᴴ) iA iA).re
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hA_sq : ∑ q : dA × (dA × dB), ‖A q.1 q.2‖ ^ 2 = (σ.partialTraceLeft z z).re := by
    rw [hsq_norm A, show (A * Aᴴ).trace = (R z * (R z)ᴴ).trace by
      rw [show A * Aᴴ = U.1 * (R z * (R z)ᴴ) * U.1ᴴ by
        simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc],
        Matrix.trace_mul_cycle U.1 (R z * (R z)ᴴ) U.1ᴴ,
        show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_mul],
      hfact z z, condOffDiagBlock_self, trace_condMixedBlock]
  have hB_sq : ∑ q : dA × (dA × dB), ‖R z' q.1 q.2‖ ^ 2 = (σ.partialTraceLeft z' z').re := by
    rw [hsq_norm (R z'), hfact z' z', condOffDiagBlock_self, trace_condMixedBlock]
  have hle : traceNorm (condOffDiagBlock σ z z') ≤
      Real.sqrt (σ.partialTraceLeft z z).re * Real.sqrt (σ.partialTraceLeft z' z').re :=
    calc traceNorm (condOffDiagBlock σ z z')
        = ‖(U.1 * condOffDiagBlock σ z z').trace‖ := by
            rw [hU, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)]
      _ ≤ ∑ q : dA × (dA × dB), ‖A q.1 q.2‖ * ‖R z' q.1 q.2‖ := by
            rw [htr]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_star])
      _ ≤ _ := by rw [← hA_sq, ← hB_sq]; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  calc traceNorm (condOffDiagBlock σ z z') ^ 2
      ≤ (Real.sqrt (σ.partialTraceLeft z z).re * Real.sqrt (σ.partialTraceLeft z' z').re) ^ 2 :=
        pow_le_pow_left₀ (traceNorm_nonneg _) hle 2
    _ = (σ.partialTraceLeft z z).re * (σ.partialTraceLeft z' z').re := by
        rw [mul_pow, Real.sq_sqrt (partialTraceLeft_diag_nonneg hσ z).1,
          Real.sq_sqrt (partialTraceLeft_diag_nonneg hσ z').1]

/-- Block decomposition of the Hilbert–Schmidt norm `∑_{z, z'} ‖σ_{A|z z'}‖₂² = ‖σ‖₂²`. -/
theorem sum_hsNorm_condOffDiagBlock_sq [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (σ : Matrix (dA × dB) (dA × dB) ℂ) :
    ∑ z : dB, ∑ z' : dB, hsNorm (condOffDiagBlock σ z z') ^ 2 = hsNorm σ ^ 2 := by
  rw [hsNorm_sq_eq_sum]; simp_rw [hsNorm_sq_eq_sum, condOffDiagBlock_apply]
  let e : ((dB × dB) × (dA × dA)) ≃ ((dA × dB) × (dA × dB)) :=
    ⟨fun x ↦ ((x.2.1, x.1.2), (x.2.2, x.1.1)), fun y ↦ ((y.2.2, y.1.2), (y.1.1, y.2.1)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
    Equiv.sum_comp e (fun y : (dA × dB) × (dA × dB) ↦ ‖σ y.2 y.1‖ ^ 2)

/-- Sum of squared trace norms of off-diagonal conditional blocks (`arXiv:2601.00266v3`,
Appendix D): `∑_{z, z'} ‖σ_{A|z z'}‖₁² ≤ D_A ‖σ‖₂²`. -/
theorem sum_traceNorm_condOffDiagBlock_sq_le [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] (σ : Matrix (dA × dB) (dA × dB) ℂ) :
    ∑ z : dB, ∑ z' : dB, traceNorm (condOffDiagBlock σ z z') ^ 2 ≤
      (Fintype.card dA : ℝ) * hsNorm σ ^ 2 := by
  calc ∑ z : dB, ∑ z' : dB, traceNorm (condOffDiagBlock σ z z') ^ 2
      ≤ ∑ z : dB, ∑ z' : dB, (Fintype.card dA : ℝ) * hsNorm (condOffDiagBlock σ z z') ^ 2 :=
        Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun z' _ ↦ by
          have h := pow_le_pow_left₀ (traceNorm_nonneg _)
            (traceNorm_le_sqrt_card_mul_hsNorm (condOffDiagBlock σ z z')) 2
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
    _ = (Fintype.card dA : ℝ) * hsNorm σ ^ 2 := by
        simp_rw [← Finset.mul_sum, sum_hsNorm_condOffDiagBlock_sq]

private def chainProd {d : Type*} [Fintype d] :
    ∀ (n : ℕ), (Fin (n + 1) → Matrix d d ℂ) → Matrix d d ℂ
  | 0, C => C 0
  | n + 1, C => C 0 * chainProd n (Fin.tail C)

private lemma chainProd_apply_eq_sum {d : Type*} [Fintype d] :
    ∀ (n : ℕ) (C : Fin (n + 1) → Matrix d d ℂ) (a b : d),
      chainProd n C a b = ∑ f : Fin n → d,
        (∏ i : Fin n, C i.castSucc (Fin.cons (α := fun _ ↦ d) a f i.castSucc)
          (Fin.cons (α := fun _ ↦ d) a f i.succ)) *
          C (Fin.last n) (Fin.cons (α := fun _ ↦ d) a f (Fin.last n)) b
  | 0, C, a, b => by simp [chainProd]
  | n + 1, C, a, b => by
    rw [chainProd]
    change (∑ c : d, C 0 a c * chainProd n (Fin.tail C) c b) = _
    simp_rw [chainProd_apply_eq_sum n (Fin.tail C), Finset.mul_sum]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ d)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    change _ = (∏ i : Fin (n + 1), C i.castSucc
        (Fin.cons (α := fun _ ↦ d) a (Fin.cons c g) i.castSucc)
        (Fin.cons (α := fun _ ↦ d) a (Fin.cons c g) i.succ)) *
      C (Fin.last (n + 1)) (Fin.cons (α := fun _ ↦ d) a (Fin.cons c g) (Fin.last (n + 1))) b
    rw [Fin.prod_univ_succ, ← Fin.succ_last, Fin.cons_succ]
    simp only [Fin.tail_def, Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
    ring

private lemma traceNorm_chainProd_le {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ (n : ℕ) (C : Fin (n + 1) → Matrix d d ℂ),
      traceNorm (chainProd n C) ≤ ∏ j : Fin (n + 1), traceNorm (C j)
  | 0, C => by simp [chainProd]
  | n + 1, C => by
    rw [chainProd, Fin.prod_univ_succ]
    exact (traceNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (traceNorm_chainProd_le n (Fin.tail C)) (traceNorm_nonneg _))

private lemma norm_sum_prod_finRotate_le {d : Type*} [Fintype d] [DecidableEq d] (n : ℕ)
    (C : Fin (n + 1) → Matrix d d ℂ) :
    ‖∑ I : Fin (n + 1) → d, ∏ r : Fin (n + 1), C r (I (finRotate (n + 1) r)) (I r)‖ ≤
      ∏ r : Fin (n + 1), traceNorm (C r) := by
  let D : Fin (n + 1) → Matrix d d ℂ := fun r ↦ (C r)ᴴ
  have hstar : star (∑ I : Fin (n + 1) → d,
      ∏ r : Fin (n + 1), C r (I (finRotate (n + 1) r)) (I r)) = (chainProd n D).trace := by
    rw [star_sum]
    simp_rw [star_prod, show ∀ (I : Fin (n + 1) → d) (r : Fin (n + 1)),
        star (C r (I (finRotate (n + 1) r)) (I r)) = D r (I r) (I (finRotate (n + 1) r)) from
      fun _ _ ↦ rfl]
    change _ = ∑ a : d, chainProd n D a a
    simp_rw [chainProd_apply_eq_sum n D]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ d)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Fin.prod_univ_castSucc]; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show finRotate (n + 1) i.castSucc = i.succ from Fin.ext (by simp)]
        simp [Fin.consEquiv]
    · simp [Fin.consEquiv]
  calc ‖∑ I : Fin (n + 1) → d, ∏ r : Fin (n + 1), C r (I (finRotate (n + 1) r)) (I r)‖
      = ‖(chainProd n D).trace‖ := by rw [← norm_star, hstar]
    _ ≤ traceNorm (chainProd n D) := norm_trace_le_traceNorm _
    _ ≤ ∏ r : Fin (n + 1), traceNorm (D r) := traceNorm_chainProd_le n D
    _ = ∏ r : Fin (n + 1), traceNorm (C r) :=
        Finset.prod_congr rfl fun r _ ↦ traceNorm_conjTranspose (C r)

/-- Trace-norm contraction bound for arbitrary permutation-coupled matrix products:
`‖∑ I, ∏ s, B s (I (γ s)) (I s)‖ ≤ ∏ s, ‖B s‖₁`. -/
theorem norm_sum_prod_perm_le {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (_hm : Fintype.card α = m)
      (γ : Equiv.Perm α) (B : α → Matrix d d ℂ),
      ‖∑ I : α → d, ∏ s : α, B s (I (γ s)) (I s)‖ ≤ ∏ s : α, traceNorm (B s) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro α _ _ hm γ B; rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hm
      simp
    · obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hm.symm ▸ hmpos)
      let p : α → Prop := fun y ↦ γ.SameCycle x₀ y
      have hp : ∀ y, p (γ y) ↔ p y := fun _ ↦ Equiv.Perm.sameCycle_apply_right
      let eSplit : {y // p y} ⊕ {y // ¬ p y} ≃ α := Equiv.sumCompl p
      let σ₁ := γ.subtypePerm hp
      let σ₂ := γ.subtypePerm (p := fun y ↦ ¬ p y) fun y ↦ not_congr (hp y)
      have hfactor : ∑ I : α → d, ∏ s : α, B s (I (γ s)) (I s) =
          (∑ I₁ : {y // p y} → d, ∏ s : {y // p y}, B s.1 (I₁ (σ₁ s)) (I₁ s)) *
            (∑ I₂ : {y // ¬ p y} → d, ∏ s : {y // ¬ p y}, B s.1 (I₂ (σ₂ s)) (I₂ s)) := by
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        let eFun := (Equiv.sumArrowEquivProdArrow {y // p y} {y // ¬ p y} d).symm.trans
          (Equiv.arrowCongr eSplit (Equiv.refl d))
        refine (Equiv.sum_comp eFun _).symm.trans <| Finset.sum_congr rfl fun ⟨I₁, I₂⟩ _ ↦ ?_
        rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]; congr 1
        · exact Finset.prod_congr rfl fun y _ ↦ by
            have h1 : eSplit.symm (γ y.1) = Sum.inl (σ₁ y) :=
              eSplit.injective (by simp [eSplit, σ₁])
            simp [eFun, eSplit, h1]
        · exact Finset.prod_congr rfl fun y _ ↦ by
            have h2 : eSplit.symm (γ y.1) = Sum.inr (σ₂ y) :=
              eSplit.injective (by simp [eSplit, σ₂])
            simp [eFun, eSplit, h2]
      have hprod_split : ∏ s : α, traceNorm (B s) =
          (∏ s : {y // p y}, traceNorm (B s.1)) * (∏ s : {y // ¬ p y}, traceNorm (B s.1)) := by
        rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]; rfl
      rw [hfactor, norm_mul, hprod_split]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ traceNorm_nonneg _)
      · let x₀' : {y // p y} := ⟨x₀, Equiv.Perm.SameCycle.refl γ x₀⟩
        have htrans : ∀ y : {y // p y}, σ₁.SameCycle x₀' y := fun y ↦
          Equiv.Perm.sameCycle_subtypePerm.mpr y.2
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x₀'⟩).ne'
        have hper : Function.minimalPeriod (⇑σ₁) x₀' = q + 1 := by
          rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle σ₁ htrans,
            Nat.card_eq_fintype_card, hq]
        let fOrb : Fin (q + 1) → {y // p y} := fun j ↦ (σ₁ ^ (j : ℕ)) x₀'
        let eOrb : Fin (q + 1) ≃ {y // p y} := Equiv.ofBijective fOrb <|
          (Fintype.bijective_iff_injective_and_card fOrb).mpr ⟨fun i j hij ↦ Fin.ext <|
            Function.iterate_injOn_Iio_minimalPeriod (by rw [hper]; exact i.isLt)
              (by rw [hper]; exact j.isLt) (by simpa [fOrb, Equiv.Perm.coe_pow] using hij),
            by simp [hq]⟩
        have hconj (j : Fin (q + 1)) : σ₁ (eOrb j) = eOrb (finRotate (q + 1) j) := by
          by_cases hj : j = Fin.last q
          · subst hj; have hpp := Function.isPeriodicPt_minimalPeriod (⇑σ₁) x₀'; rw [hper] at hpp
            have hfix : (σ₁ ^ (q + 1)) x₀' = x₀' := by
              simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hpp
            simpa [eOrb, fOrb, pow_succ'] using hfix
          · change σ₁ ((σ₁ ^ (j : ℕ)) x₀') = (σ₁ ^ (finRotate (q + 1) j : ℕ)) x₀'
            rw [coe_finRotate_of_ne_last hj, pow_succ', Equiv.Perm.mul_apply]
        have hsum_orb : ∑ I₁ : {y // p y} → d, ∏ s : {y // p y}, B s.1 (I₁ (σ₁ s)) (I₁ s) =
            ∑ I : Fin (q + 1) → d,
              ∏ j : Fin (q + 1), B (eOrb j).1 (I (finRotate (q + 1) j)) (I j) :=
          (Equiv.sum_comp (Equiv.arrowCongr eOrb (Equiv.refl d)) _).symm.trans <|
            Finset.sum_congr rfl fun I _ ↦ (Equiv.prod_comp eOrb _).symm.trans <|
              Finset.prod_congr rfl fun j _ ↦ by simp [hconj j]
        rw [hsum_orb, ← Equiv.prod_comp eOrb]
        exact norm_sum_prod_finRotate_le q fun j ↦ B (eOrb j).1
      · have hlt : Fintype.card {y // ¬ p y} < m := by
          have := Fintype.card_subtype_compl p
          have : 0 < Fintype.card {y // p y} :=
            Fintype.card_pos_iff.mpr ⟨⟨x₀, Equiv.Perm.SameCycle.refl γ x₀⟩⟩
          omega
        exact ih _ hlt rfl σ₂ fun s ↦ B s.1

end CondOffDiagBlocks

end Papers.arxiv_2601_00266
