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

public import Papers.arxiv_2601_00266.Defs

import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
import Papers.arxiv_2601_00266.ScroogeMomentProperties

/-!
# Structural Obstructions, Moment Norm Equivalences, and Exact First-Moment Scrooge Identity

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, Sec. IV, Sec. V l.679, and App. F
l.2420–2427):
1. Hilbert–Schmidt vs. trace distance equivalences for projected vs. Scrooge `k`-th moments
   (App. F l.2425–2427).
2. Exact vanishing of the `k = 1` projected-vs.-Scrooge trace distance for arbitrary bipartite
   pure states (Sec. V l.679).
3. Diagonal-scrambled maximally entangled obstruction (Sec. IV & Fig. 2): applying arbitrary
   diagonal unitaries `I_A ⊗ diag(u)` (including non-Clifford magic) to the maximally entangled
   state leaves every projected `k`-th moment invariant, giving an exact Scrooge `1`-design
   while `Δ^{(2)} ≥ (D - 1) / (D + 1) ≥ 1 / 3` for `D ≥ 2`.
4. Coherence-free computational basis obstruction (Sec. IV & Fig. 2): any computational basis
   state `|a₀, b₀⟩` yields `Δ^{(k)}_Haar = 1 - D_k^{-1}` (hence `≥ 1 / 2` for `D ≥ 2`, `k ≥ 1`).
5. Concrete `Fin 2 × Fin 2` witness instantiating both obstructions jointly.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. IV & Fig. 2 (l.584–649), Sec. V
(l.679), and App. F (l.2420–2427).

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2601_00266

/-! ### 1. Schatten distance equivalence and exact `k = 1` projected Scrooge identity -/

section MomentDistanceEquivalence

/-- Hilbert–Schmidt distance lower-bounds trace distance between projected and Scrooge `k`-th
moments (`arXiv:2601.00266v3`, App. F l.2426). -/
theorem hsDist_scrooge_le_traceDist {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    (ψ : dA × dB → ℂ) (σA : Matrix dA dA ℂ) (k : ℕ) :
    hsDist (projectedMoment ψ k) (scroogeMoment σA k) ≤
      traceDist (projectedMoment ψ k) (scroogeMoment σA k) :=
  hsDist_le_traceDist _ _

/-- Symmetric-subspace trace-to-Hilbert–Schmidt upper bound between projected and Scrooge `k`-th
moments (`arXiv:2601.00266v3`, App. F l.2426). -/
theorem traceDist_scrooge_le_sqrt_symSubspaceDim_mul_hsDist {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] (ψ : dA × dB → ℂ) (σA : Matrix dA dA ℂ) (k : ℕ) :
    traceDist (projectedMoment ψ k) (scroogeMoment σA k) ≤
      Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) *
        hsDist (projectedMoment ψ k) (scroogeMoment σA k) :=
  traceDist_le_sqrt_symSubspaceDim_mul_hsDist
    (symSubspaceProj_mul_projectedMoment ψ k) (symSubspaceProj_mul_scroogeMoment σA k)

/-- Exact first-moment equality `projectedMoment ψ 1 = scroogeMoment σ_A 1`. -/
theorem projectedMoment_one_eq_scroogeMoment_one {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] (ψ : dA × dB → ℂ) :
    projectedMoment ψ 1 = scroogeMoment ((pureStateProjector ψ).partialTraceRight) 1 := by
  let e : dA ≃ (Fin 1 → dA) := (Equiv.funUnique (Fin 1) dA).symm
  have hsub : (projectedMoment ψ 1).submatrix e e =
      (scroogeMoment ((pureStateProjector ψ).partialTraceRight) 1).submatrix e e := by
    rw [projectedMoment_one_submatrix,
      scroogeMoment_one_submatrix (posSemidef_pureStateProjector ψ).partialTraceRight]
  ext I J
  simpa [e] using congrFun (congrFun hsub (e.symm I)) (e.symm J)

/-- Every bipartite pure state has vanishing first-moment Scrooge trace distance
(`arXiv:2601.00266v3`, Sec. V l.679). -/
theorem traceDist_projectedMoment_scrooge_one_eq_zero {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] (ψ : dA × dB → ℂ) :
    traceDist (projectedMoment ψ 1)
      (scroogeMoment ((pureStateProjector ψ).partialTraceRight) 1) = 0 := by
  rw [projectedMoment_one_eq_scroogeMoment_one ψ, traceDist_self]

end MomentDistanceEquivalence

/-! ### 2. Diagonal-scrambled maximally entangled obstruction (Sec. IV & Fig. 2) -/

section DiagonalScrambledBell

private lemma opNorm_le_one_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W ∈ Matrix.unitaryGroup n ℂ) : opNorm W ≤ 1 := by
  rw [opNorm_def, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [one_mul] using le_of_eq (ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) hW) x)

private lemma two_smul_proj_sub_one_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) :
    ((2 : ℂ) • P - 1) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hWh : ((2 : ℂ) • P - 1)ᴴ = (2 : ℂ) • P - 1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hPh]
    norm_num
  rw [Matrix.star_eq_conjTranspose, hWh]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hPP]
  ext I J; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma sum_fin2_diag {d α : Type*} [Fintype d] [DecidableEq d] [AddCommMonoid α]
    (g : d → α) :
    (∑ I : Fin 2 → d, if I 0 = I 1 then g (I 0) else 0) = ∑ z : d, g z := by
  let e : (Fin 2 → d) ≃ d × d :=
    { toFun := fun I ↦ (I 0, I 1)
      invFun := fun p r ↦ if r = 0 then p.1 else p.2
      left_inv := fun I ↦ funext fun r ↦ by fin_cases r <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e (fun I ↦ if I 0 = I 1 then g (I 0) else 0)
      (fun p ↦ if p.1 = p.2 then g p.1 else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

/-- Canonical maximally entangled state `D^{-1/2} ∑_z |z, z⟩` on `d × d`. -/
def maximallyEntangledState (d : Type*) [Fintype d] [DecidableEq d] : d × d → ℂ :=
  fun p ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card d) : ℂ)⁻¹) else 0

theorem maximallyEntangledState_def (d : Type*) [Fintype d] [DecidableEq d] :
    maximallyEntangledState d =
      fun p ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card d) : ℂ)⁻¹) else 0 := by rfl

@[simp, grind =] theorem maximallyEntangledState_apply (d : Type*) [Fintype d] [DecidableEq d]
    (p : d × d) :
    maximallyEntangledState d p =
      if p.1 = p.2 then ((Real.sqrt (Fintype.card d) : ℂ)⁻¹) else 0 := by rfl

/-- The maximally entangled state on a nonempty finite space is normalized. -/
theorem norm_sq_maximallyEntangledState (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] :
    ∑ p : d × d, ‖maximallyEntangledState d p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow (a : d) : ∑ b : d, ‖maximallyEntangledState d (a, b)‖ ^ 2 = (Fintype.card d : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [maximallyEntangledState_apply, ↓reduceIte, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- Reduced state of `maximallyEntangledState d` on subsystem `A` is `D⁻¹ • 1`. -/
theorem partialTraceRight_maximallyEntangledState (d : Type*) [Fintype d] [DecidableEq d] :
    (pureStateProjector (maximallyEntangledState d)).partialTraceRight =
      (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) := by
  ext a a'
  simp only [Matrix.partialTraceRight_apply, pureStateProjector_apply,
    maximallyEntangledState_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases ha : a = a'
  · subst ha
    simp only [↓reduceIte, mul_one, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  · simp [ha, Ne.symm ha]

/-- Projected `k`-th moment of `maximallyEntangledState d` for `k ≥ 1`. -/
theorem projectedMoment_maximallyEntangledState (d : Type*) [Fintype d] [DecidableEq d]
    {k : ℕ} (hk : 1 ≤ k) :
    projectedMoment (maximallyEntangledState d) k =
      Matrix.of fun I J : Fin k → d ↦
        if (∀ r : Fin k, I r = I ⟨0, hk⟩) ∧ (∀ r : Fin k, J r = I ⟨0, hk⟩) then
          (Fintype.card d : ℂ)⁻¹ else 0 := by
  have hprob (z : d) : projOutcomeProb (maximallyEntangledState d) z = (Fintype.card d : ℝ)⁻¹ := by
    rw [projOutcomeProb_def, Finset.sum_eq_single z (fun a _ ha ↦ by simp [ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [maximallyEntangledState_apply, ↓reduceIte, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hblk (z : d) : condBlockProjector (maximallyEntangledState d) z =
      Matrix.of fun i j ↦ if i = z ∧ j = z then (Fintype.card d : ℂ)⁻¹ else 0 := by
    ext i j; simp only [condBlockProjector_apply, maximallyEntangledState_apply, Matrix.of_apply]
    by_cases hi : i = z <;> by_cases hj : j = z
    · subst hi hj
      simp only [↓reduceIte, and_self, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have htp (z : d) (I J : Fin k → d) :
      (tensorPower k (condBlockProjector (maximallyEntangledState d) z)) I J =
        if (∀ r, I r = z) ∧ (∀ r, J r = z) then (Fintype.card d : ℂ)⁻¹ ^ k else 0 := by
    rw [tensorPower_apply, hblk z]
    by_cases hIJ : (∀ r, I r = z) ∧ (∀ r, J r = z)
    · simp [hIJ]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIJ]
      rw [not_and_or] at hIJ
      rcases hIJ with hI | hJ
      · push Not at hI; obtain ⟨r, hr⟩ := hI
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
      · push Not at hJ; obtain ⟨r, hr⟩ := hJ
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  ext I J
  simp only [projectedMoment_apply, Matrix.of_apply, hprob, htp, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  have hsum_single :
      ∑ z : d, ((Fintype.card d : ℂ)⁻¹ ^ (1 - (k : ℤ))) *
        (if (∀ r, I r = z) ∧ (∀ r, J r = z) then (Fintype.card d : ℂ)⁻¹ ^ k else 0) =
      ((Fintype.card d : ℂ)⁻¹ ^ (1 - (k : ℤ))) *
        (if (∀ r, I r = I ⟨0, hk⟩) ∧ (∀ r, J r = I ⟨0, hk⟩) then
          (Fintype.card d : ℂ)⁻¹ ^ k else 0) :=
    Finset.sum_eq_single (I ⟨0, hk⟩)
      (fun z _ hz ↦ by
        have hnot : ¬ ((∀ r, I r = z) ∧ (∀ r, J r = z)) :=
          fun h ↦ hz (h.1 ⟨0, hk⟩).symm
        simp [hnot])
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  rw [hsum_single]
  split_ifs with hIJ
  · have hD0 : (Fintype.card d : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨I ⟨0, hk⟩⟩).ne'
    rw [show (1 : ℤ) - (k : ℤ) = 1 + -((k : ℤ)) by ring, zpow_add₀ (inv_ne_zero hD0),
      zpow_one, zpow_neg, zpow_natCast, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero k (inv_ne_zero hD0)), mul_one]
  · simp

/-- Applying any diagonal unitary `I_A ⊗ diag(u)` on `B` leaves every projected `k`-th moment of
`maximallyEntangledState d` invariant (`arXiv:2601.00266v3`, Sec. IV & Fig. 2). -/
theorem projectedMoment_diagScrambledBell {d : Type*} [Fintype d] [DecidableEq d]
    (u : d → ℂ) (hu : ∀ z, ‖u z‖ = 1) (k : ℕ) :
    projectedMoment
        (((1 : Matrix d d ℂ) ⊗ₖ Matrix.diagonal u).mulVec (maximallyEntangledState d)) k =
      projectedMoment (maximallyEntangledState d) k :=
  projectedMoment_diagUnitary_B u hu (maximallyEntangledState d) k

/-- Reduced state of any diagonal-scrambled Bell state `(I ⊗ diag u)|Φ⁺⟩` is `D⁻¹ • 1`. -/
theorem partialTraceRight_diagScrambledBell {d : Type*} [Fintype d] [DecidableEq d]
    (u : d → ℂ) (hu : ∀ z, ‖u z‖ = 1) :
    (pureStateProjector (((1 : Matrix d d ℂ) ⊗ₖ Matrix.diagonal u).mulVec
      (maximallyEntangledState d))).partialTraceRight =
      (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) := by
  let ψ := ((1 : Matrix d d ℂ) ⊗ₖ Matrix.diagonal u).mulVec (maximallyEntangledState d)
  rw [← projectedMoment_one_submatrix ψ, projectedMoment_diagScrambledBell u hu 1,
    projectedMoment_one_submatrix, partialTraceRight_maximallyEntangledState]

/-- Any diagonal-scrambled Bell state `(I ⊗ diag u)|Φ⁺⟩` is an exact Scrooge `1`-design. -/
theorem traceDist_diagScrambledBell_one_eq_zero {d : Type*} [Fintype d] [DecidableEq d]
    (u : d → ℂ) :
    let ψ := ((1 : Matrix d d ℂ) ⊗ₖ Matrix.diagonal u).mulVec (maximallyEntangledState d)
    traceDist (projectedMoment ψ 1)
      (scroogeMoment ((pureStateProjector ψ).partialTraceRight) 1) = 0 := by
  intro ψ
  exact traceDist_projectedMoment_scrooge_one_eq_zero ψ

/-- For `2 ≤ |d|` and ANY diagonal unitary `I ⊗ diag u` (even non-Clifford magic), the second
projected moment of `(I ⊗ diag u)|Φ⁺⟩` stays bounded away from the Scrooge `2`-nd moment by
`(D - 1) / (D + 1) ≥ 1 / 3` (`arXiv:2601.00266v3`, Sec. IV & Fig. 2). -/
theorem traceDist_diagScrambledBell_two_ge {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) (u : d → ℂ) (hu : ∀ z, ‖u z‖ = 1) :
    let ψ := ((1 : Matrix d d ℂ) ⊗ₖ Matrix.diagonal u).mulVec (maximallyEntangledState d)
    let σA := (pureStateProjector ψ).partialTraceRight
    (Fintype.card d - 1 : ℝ) / (Fintype.card d + 1 : ℝ) ≤
      traceDist (projectedMoment ψ 2) (scroogeMoment σA 2) ∧
    (1 / 3 : ℝ) ≤ traceDist (projectedMoment ψ 2) (scroogeMoment σA 2) ∧
    0 < traceDist (projectedMoment ψ 2) (scroogeMoment σA 2) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  let ψ := ((1 : Matrix d d ℂ) ⊗ₖ Matrix.diagonal u).mulVec (maximallyEntangledState d)
  let σA := (pureStateProjector ψ).partialTraceRight
  set P := projectedMoment (maximallyEntangledState d) 2
  set H := Matrix.haarStateMoment d 2
  have hP_eq : projectedMoment ψ 2 = P := projectedMoment_diagScrambledBell u hu 2
  have hH_eq : scroogeMoment σA 2 = H := by
    rw [show σA = (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) from
      partialTraceRight_diagScrambledBell u hu, scroogeMoment_inv_card_smul_one 2]
  let Q : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
    Matrix.diagonal fun I : Fin 2 → d ↦ if I 0 = I 1 then 1 else 0
  let W : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := (2 : ℂ) • Q - 1
  have hQQ : Q * Q = Q := by rw [Matrix.diagonal_mul_diagonal]; congr 1; ext I; split_ifs <;> simp
  have hQh : Qᴴ = Q := by
    ext I J; by_cases hIJ : I = J
    · subst hIJ; simp [Q]
    · simp [Q, Matrix.diagonal_apply_ne _ hIJ, Matrix.diagonal_apply_ne _ (Ne.symm hIJ)]
  have hW_op : opNorm W ≤ 1 :=
    opNorm_le_one_of_mem_unitaryGroup (two_smul_proj_sub_one_mem_unitaryGroup hQh hQQ)
  have hP_entry (I : Fin 2 → d) : P I I = if I 0 = I 1 then (Fintype.card d : ℂ)⁻¹ else 0 := by
    dsimp only [P]
    rw [projectedMoment_maximallyEntangledState d (by omega : 1 ≤ 2), Matrix.of_apply]
    simp [Fin.forall_fin_two, eq_comm]
  have hDne : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hD1ne : (Fintype.card d : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card d + 1 ≠ 0)
  have hQP_tr : (Q * P).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Q, Matrix.diagonal_mul, hP_entry]
    rw [show (∑ I : Fin 2 → d, (if I 0 = I 1 then (1 : ℂ) else 0) *
        (if I 0 = I 1 then (Fintype.card d : ℂ)⁻¹ else 0)) =
        ∑ I : Fin 2 → d, if I 0 = I 1 then (Fintype.card d : ℂ)⁻¹ else 0 from
      Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp,
      sum_fin2_diag (fun _ : d ↦ (Fintype.card d : ℂ)⁻¹)]
    simp [hDne]
  have hP_tr : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, hP_entry]
    rw [sum_fin2_diag (fun _ : d ↦ (Fintype.card d : ℂ)⁻¹)]; simp [hDne]
  have hQH_tr : (Q * H).trace = 2 / ((Fintype.card d : ℂ) + 1) := by
    have hdim2 : (2 : ℂ) * (Matrix.symSubspaceDim (Fintype.card d) 2 : ℂ) =
        (Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1) := by
      have h := Matrix.factorial_mul_symSubspaceDim (Fintype.card d) 2
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at h
      exact_mod_cast h
    have hdim2_ne : (Matrix.symSubspaceDim (Fintype.card d) 2 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos 2).ne'
    have hdiag (z : d) : H (fun _ ↦ z) (fun _ ↦ z) =
        2 / ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1)) := by
      have hperm2 : (∑ π : Equiv.Perm (Fin 2),
          if (fun _ : Fin 2 ↦ z) = (fun _ : Fin 2 ↦ z) then (1 : ℂ) else 0) = 2 := by
        simp [Fintype.card_perm]
      rw [show H (fun _ ↦ z) (fun _ ↦ z) = Matrix.haarStateMoment d 2 (fun _ ↦ z) (fun _ ↦ z)
        from rfl, Matrix.haarStateMoment_apply, hperm2, Nat.factorial_two, Nat.cast_ofNat]
      field_simp [hDne, hD1ne, hdim2_ne]
      rw [← hdim2]; ring
    simp only [Matrix.trace, Matrix.diag_apply, Q, Matrix.diagonal_mul]
    rw [show (∑ I : Fin 2 → d, (if I 0 = I 1 then (1 : ℂ) else 0) * H I I) =
        ∑ I : Fin 2 → d, if I 0 = I 1 then H (fun _ ↦ I 0) (fun _ ↦ I 0) else 0 from
      Finset.sum_congr rfl fun I _ ↦ by
        split_ifs with h01
        · rw [one_mul, show I = (fun _ ↦ I 0) from funext fun r ↦ by fin_cases r <;> simp [h01]]
        · simp,
      sum_fin2_diag (fun z : d ↦ H (fun _ ↦ z) (fun _ ↦ z))]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hDne, hD1ne]
  have hH_tr : H.trace = 1 := Matrix.trace_haarStateMoment 2
  have hWtr : ((P - H) * W).trace =
      2 * (((Fintype.card d : ℂ) - 1) / ((Fintype.card d : ℂ) + 1)) := by
    rw [Matrix.trace_mul_comm,
      show W * (P - H) = (2 : ℂ) • (Q * P) - P - ((2 : ℂ) • (Q * H) - H) by
        simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul]]
    simp [hQP_tr, hP_tr, hQH_tr, hH_tr]
    field_simp [hD1ne]; ring
  have hDreal : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  have hlower : (Fintype.card d - 1 : ℝ) / (Fintype.card d + 1 : ℝ) ≤
      traceDist (projectedMoment ψ 2) (scroogeMoment σA 2) := by
    rw [hP_eq, hH_eq, traceDist_def]
    have h1 := (Complex.abs_re_le_norm ((P - H) * W).trace).trans
      (norm_trace_mul_le_traceNorm_mul_opNorm (P - H) W)
    have h2 : |((P - H) * W).trace.re| ≤ traceNorm (P - H) :=
      h1.trans ((mul_le_mul_of_nonneg_left hW_op (traceNorm_nonneg _)).trans_eq (mul_one _))
    have hre : ((P - H) * W).trace.re =
        2 * ((Fintype.card d - 1 : ℝ) / (Fintype.card d + 1 : ℝ)) := by
      rw [hWtr, show (2 : ℂ) * (((Fintype.card d : ℂ) - 1) / ((Fintype.card d : ℂ) + 1)) =
        ((2 * ((Fintype.card d - 1 : ℝ) / (Fintype.card d + 1 : ℝ)) : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_re]
    rw [hre, abs_of_nonneg (mul_nonneg zero_le_two (div_nonneg (by linarith) (by linarith)))] at h2
    linarith
  have hthird : (1 / 3 : ℝ) ≤ (Fintype.card d - 1 : ℝ) / (Fintype.card d + 1 : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  exact ⟨hlower, hthird.trans hlower, lt_of_lt_of_le (by norm_num) (hthird.trans hlower)⟩

end DiagonalScrambledBell

/-! ### 3. Coherence-free computational basis obstruction (Sec. IV & Fig. 2) -/

section ComputationalBasisObstruction

private lemma symSubspaceDim_ge_self (D : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    D ≤ Matrix.symSubspaceDim D k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Matrix.symSubspaceDim_def] at ih ⊢
    rw [show D + (1 + (m + 1)) - 1 = (D + (1 + m) - 1) + 1 by omega,
      show 1 + (m + 1) = (1 + m) + 1 by omega, Nat.choose_succ_succ]
    exact le_trans ih (Nat.le_add_right _ _)

/-- Exact Haar `k`-design distance for any computational basis state `|a₀, b₀⟩`:
`Δ_Haar^{(k)}(|a₀, b₀⟩) = 1 - D_{A,k}^{-1}`, hence `≥ 1 / 2` for `|dA| ≥ 2`, `k ≥ 1`
(`arXiv:2601.00266v3`, Sec. IV & Fig. 2). -/
theorem traceDist_compBasis_haarStateMoment {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (a₀ : dA) (b₀ : dB) (k : ℕ) :
    let e_ab : dA × dB → ℂ := fun p ↦ if p = (a₀, b₀) then 1 else 0
    traceDist (projectedMoment e_ab k) (Matrix.haarStateMoment dA k) =
      1 - (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)⁻¹ := by
  intro e_ab
  have : Nonempty dA := ⟨a₀⟩
  let ψA : dA → ℂ := fun a ↦ if a = a₀ then 1 else 0
  let ψB : dB → ℂ := fun b ↦ if b = b₀ then 1 else 0
  have hψA : ∑ a : dA, ‖ψA a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ψA, ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [ψA]
  have hψB : ∑ b : dB, ‖ψB b‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [ψB, hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [ψB]
  have he_eq : e_ab = fun p : dA × dB ↦ ψA p.1 * ψB p.2 := by
    ext ⟨a, b⟩
    by_cases ha : a = a₀ <;> by_cases hb : b = b₀ <;> simp [e_ab, ψA, ψB, ha, hb]
  set P := tensorPower k (pureStateProjector ψA)
  set S := Matrix.symSubspaceProj dA k
  set H := Matrix.haarStateMoment dA k
  set Dk : ℝ := (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)
  have hP_proj : projectedMoment e_ab k = P := by rw [he_eq, projectedMoment_prodState hψA hψB k]
  have hDk_ge : (1 : ℝ) ≤ Dk :=
    Nat.one_le_cast.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
  have hDk_pos : 0 < Dk := lt_of_lt_of_le zero_lt_one hDk_ge
  have hP_herm : Pᴴ = P := (isHermitian_tensorPower k (isHermitian_pureStateProjector ψA)).eq
  have hP_psd : P.PosSemidef := posSemidef_tensorPower k (posSemidef_pureStateProjector ψA)
  have hP_sq : P * P = P := by
    rw [tensorPower_mul]; congr 1; ext i j
    simp only [Matrix.mul_apply, pureStateProjector_apply]
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ψA, ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases hi : i = a₀ <;> by_cases hj : j = a₀ <;> simp [ψA, hi, hj]
  have hS_herm : Sᴴ = S := Matrix.conjTranspose_symSubspaceProj k
  have hS_sq : S * S = S := Matrix.symSubspaceProj_mul_self k
  have hSP : S * P = P := symSubspaceProj_mul_tensorPower_pureState ψA k
  have hPS : P * S = P := by
    have h := congrArg Matrix.conjTranspose hSP
    simpa [Matrix.conjTranspose_mul, hP_herm, hS_herm] using h
  have hSP_psd : (S - P).PosSemidef := by
    have heq : S - P = (S - P)ᴴ * (S - P) := by
      rw [Matrix.conjTranspose_sub, hS_herm, hP_herm, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hS_sq, hSP, hPS, hP_sq]; abel
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self (S - P)
  have htrP : P.trace = 1 := by
    rw [trace_tensorPower, trace_pureStateProjector]
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, hψA, Complex.ofReal_one, one_pow]
  have htrS : S.trace = (Dk : ℂ) := by simpa [Dk, S] using Matrix.trace_symSubspaceProj (d := dA) k
  have hupper : traceNorm (P - H) ≤ 2 * (1 - Dk⁻¹) := by
    have hdecom : P - H = ((1 - Dk⁻¹ : ℝ) : ℂ) • P - ((Dk⁻¹ : ℝ) : ℂ) • (S - P) := by
      rw [show H = ((Dk : ℂ)⁻¹) • S from Matrix.haarStateMoment_def k]
      ext I J; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast, Dk]; ring
    have hle := (traceNorm_sub_le (A := ((1 - Dk⁻¹ : ℝ) : ℂ) • P) (B := 0)
      (C := ((Dk⁻¹ : ℝ) : ℂ) • (S - P)))
    rw [sub_zero, zero_sub, traceNorm_neg] at hle
    have h1 : traceNorm (((1 - Dk⁻¹ : ℝ) : ℂ) • P) = 1 - Dk⁻¹ := by
      rw [traceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hDk_ge)),
        traceNorm_of_posSemidef hP_psd, htrP, Complex.one_re, mul_one]
    have h2 : traceNorm (((Dk⁻¹ : ℝ) : ℂ) • (S - P)) = Dk⁻¹ * (Dk - 1) := by
      rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDk_pos.le),
        traceNorm_of_posSemidef hSP_psd, Matrix.trace_sub, htrS, htrP, Complex.sub_re,
        Complex.ofReal_re, Complex.one_re]
    rw [← hdecom] at hle
    calc traceNorm (P - H) ≤ (1 - Dk⁻¹) + Dk⁻¹ * (Dk - 1) := by linarith [hle, h1, h2]
      _ = 2 * (1 - Dk⁻¹) := by field_simp [hDk_pos.ne']; ring
  have hlower : 2 * (1 - Dk⁻¹) ≤ traceNorm (P - H) := by
    let W := (2 : ℂ) • P - 1
    have hW_op : opNorm W ≤ 1 :=
      opNorm_le_one_of_mem_unitaryGroup (two_smul_proj_sub_one_mem_unitaryGroup hP_herm hP_sq)
    have hPH : P * H = ((Dk⁻¹ : ℝ) : ℂ) • P := by
      rw [show H = ((Dk : ℂ)⁻¹) • S from Matrix.haarStateMoment_def k, Matrix.mul_smul, hPS,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    have hH_tr : H.trace = 1 := Matrix.trace_haarStateMoment k
    have hWtr : ((P - H) * W).trace = ((2 * (1 - Dk⁻¹) : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_comm,
        show W * (P - H) = (2 : ℂ) • (P * P) - P - ((2 : ℂ) • (P * H) - H) by
          simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul],
        hP_sq, hPH]
      simp [htrP, hH_tr]
      ring
    have h1 := (Complex.abs_re_le_norm ((P - H) * W).trace).trans
      (norm_trace_mul_le_traceNorm_mul_opNorm (P - H) W)
    have h2 : |((P - H) * W).trace.re| ≤ traceNorm (P - H) :=
      h1.trans ((mul_le_mul_of_nonneg_left hW_op (traceNorm_nonneg _)).trans_eq (mul_one _))
    rw [hWtr, Complex.ofReal_re, abs_of_nonneg (mul_nonneg zero_le_two
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hDk_ge)))] at h2
    exact h2
  rw [hP_proj, traceDist_def]
  linarith

/-- For `|dA| ≥ 2` and `k ≥ 1`, any computational basis state has `Δ_Haar^{(k)} ≥ 1 / 2`. -/
theorem half_le_traceDist_compBasis_haarStateMoment {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (hA : 2 ≤ Fintype.card dA) (a₀ : dA) (b₀ : dB)
    {k : ℕ} (hk : 1 ≤ k) :
    let e_ab : dA × dB → ℂ := fun p ↦ if p = (a₀, b₀) then 1 else 0
    (1 / 2 : ℝ) ≤ traceDist (projectedMoment e_ab k) (Matrix.haarStateMoment dA k) := by
  intro e_ab
  rw [traceDist_compBasis_haarStateMoment a₀ b₀ k]
  have hle : 2 ≤ Matrix.symSubspaceDim (Fintype.card dA) k :=
    le_trans hA (symSubspaceDim_ge_self (Fintype.card dA) hk)
  have hinv : (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hle)
  linarith

end ComputationalBasisObstruction

/-! ### 4. Concrete `Fin 2 × Fin 2` witness -/

section Witness

/-- Concrete `Fin 2 × Fin 2` witness exhibiting:
1. a non-Clifford diagonal unitary `I ⊗ diag(1, e^{iπ/4})` acting on the maximally entangled state
   whose reduced state is `I / 2`, yielding an exact Scrooge `1`-design (`Δ^{(1)} = 0`) while
   `Δ^{(2)} ≥ 1 / 3` (magic without nonlocal scrambling); and
2. a computational basis state `|0, 0⟩` with `Δ^{(2)}_Haar = 2 / 3 ≥ 1 / 2`. -/
theorem resourceObstructions_witness :
    let u : Fin 2 → ℂ := fun z ↦ if z = 0 then 1 else Complex.exp ((Real.pi / 4 : ℂ) * Complex.I)
    let ψ := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.diagonal u).mulVec
      (maximallyEntangledState (Fin 2))
    let σA := (pureStateProjector ψ).partialTraceRight
    let e0 : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else 0
    (∀ z, ‖u z‖ = 1) ∧
    (∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1) ∧
    σA = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    traceDist (projectedMoment ψ 1) (scroogeMoment σA 1) = 0 ∧
    (1 / 3 : ℝ) ≤ traceDist (projectedMoment ψ 2) (scroogeMoment σA 2) ∧
    traceDist (projectedMoment e0 2) (Matrix.haarStateMoment (Fin 2) 2) = 2 / 3 := by
  let u : Fin 2 → ℂ := fun z ↦ if z = 0 then 1 else Complex.exp ((Real.pi / 4 : ℂ) * Complex.I)
  have hu : ∀ z, ‖u z‖ = 1 := fun z ↦ by
    dsimp only [u]; split_ifs
    · simp
    · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
        Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
  let ψ := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.diagonal u).mulVec
    (maximallyEntangledState (Fin 2))
  have hσA : (pureStateProjector ψ).partialTraceRight =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa [Fintype.card_fin, one_div] using partialTraceRight_diagScrambledBell u hu
  have hnorm : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1 := by
    have htr := Matrix.trace_partialTraceRight (pureStateProjector ψ)
    rw [hσA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul] at htr
    have hre := congrArg Complex.re htr
    rw [re_trace_pureStateProjector] at hre
    simpa using hre.symm
  have h2 := traceDist_diagScrambledBell_two_ge (by decide : 2 ≤ Fintype.card (Fin 2)) u hu
  have he0 := traceDist_compBasis_haarStateMoment (dA := Fin 2) (dB := Fin 2) 0 0 2
  have hdim : Matrix.symSubspaceDim (Fintype.card (Fin 2)) 2 = 3 := by
    rw [Fintype.card_fin, Matrix.symSubspaceDim_def]; decide
  rw [hdim] at he0
  refine ⟨hu, hnorm, hσA, traceDist_diagScrambledBell_one_eq_zero u, h2.2.1, ?_⟩
  norm_num at he0 ⊢
  exact he0

end Witness

end Papers.arxiv_2601_00266
