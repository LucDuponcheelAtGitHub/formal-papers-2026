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

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import Papers.arxiv_2601_00266.Defs

import Papers.arxiv_2601_00266.MomentApprox

/-!
# Exact Haar Moments of Bipartite Projected Ensembles

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. D.1): exact Haar moments of
bipartite projected-ensemble outcome probabilities and unnormalized uniform-weight proxies on
`dA × dB`, rising-factorial ratio bounds, exact trace pairings, and the completed-square Haar
Hilbert–Schmidt variance bound for the uniform-weight proxy moment operator.

## Main declarations
* `integral_haar_projOutcomeProb_pow`: exact Haar `l`-th moment of `projOutcomeProb φ zB`.
* `card_pow_mul_symSubspaceDim_div_eq_prod`, `card_pow_mul_symSubspaceDim_div_ge_one`,
  `card_pow_mul_symSubspaceDim_div_le_exp`: product formula and bounds for
  `D_B^l * D_{A,l} / D_l`.
* `integral_haar_unnormalizedProjectedMoment`,
  `integral_haar_trace_unnormalizedProjectedMoment_mul_haar`: exact Haar mean and trace pairing
  of the uniform-weight proxy moment operator.
* `integral_haar_sum_projOutcomeProb_pow_sq_le`,
  `integral_haar_trace_sq_unnormalizedProjectedMoment`,
  `integral_haar_hsNorm_sq_unnormalizedProjectedMoment_sub_haar_le`: exact second-moment
  identities and completed-square Haar Hilbert–Schmidt variance bound.

## Source correspondence
Corresponds to `main_v8.tex` (`arXiv:2601.00266v3`):
App. D.1 (l.1946–2043, specifically l.1979, l.1994, l.1999–2004, l.2020–2024, l.2028).

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### Exact Haar bipartite projected-ensemble moments (App. D.1) -/

section ExactHaarProjected

private lemma nontrivial_euclideanSpace_prod {dA dB : Type*} [Nonempty dA] [Nonempty dB] :
    Nontrivial (EuclideanSpace ℂ (dA × dB)) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty dA›; obtain ⟨b₀⟩ := ‹Nonempty dB›
  exact ⟨⟨EuclideanSpace.single (a₀, b₀) 1, 0, by simp⟩⟩

private lemma continuous_sphere_eval {d : Type*} [Fintype d] (p : d) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ φ.val.ofLp p) :=
  (EuclideanSpace.proj p).continuous.comp continuous_subtype_val

/-- Any point `φ` on the unit sphere in `EuclideanSpace ℂ d` has squared `ℓ²` norm `1`. -/
theorem sphere_norm_sq_sum {d : Type*} [Fintype d]
    (φ : sphere (0 : EuclideanSpace ℂ d) 1) : ∑ p : d, ‖φ.val.ofLp p‖ ^ 2 = 1 := by
  have h : ‖φ.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp φ.2, one_pow]
  rwa [EuclideanSpace.norm_sq_eq] at h

/-- Entrywise integrability of `(|φ⟩⟨φ|)^{⊗ k}` against `uniformSphereMeasure`. -/
theorem integrable_sphere_tensorPower {d : Type*} [Fintype d] (k : ℕ) (K L : Fin k → d) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (tensorPower k (pureStateProjector φ.val.ofLp)) K L)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) :=
  (show Continuous _ by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact continuous_finsetProd _ fun r _ ↦ (continuous_sphere_eval (K r)).mul
      (continuous_star.comp (continuous_sphere_eval (L r)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Entrywise Haar integral of `(|φ⟩⟨φ|)^{⊗ k}` equals `Matrix.haarStateMoment d k`. -/
theorem integral_sphere_tensorPower_apply {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (k : ℕ) (K L : Fin k → d) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, (tensorPower k (pureStateProjector φ.val.ofLp)) K L
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) = Matrix.haarStateMoment d k K L := by
  simpa only [Matrix.of_apply, tensorPower_apply, pureStateProjector_apply] using congrFun
    (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState (d := d) k) K) L

private lemma inv_card_zpow_one_sub {dB : Type*} [Fintype dB] (k : ℕ) :
    ((((Fintype.card dB : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 - (k : ℤ))) =
      ((Fintype.card dB : ℂ) ^ ((k : ℤ) - 1)) := by
  rw [show (1 : ℤ) - (k : ℤ) = -((k : ℤ) - 1) by omega, Complex.ofReal_inv,
    Complex.ofReal_natCast, zpow_neg, inv_zpow, inv_inv]

private lemma inv_card_zpow_one_sub_of_ge_one {dB : Type*} [Fintype dB] {k : ℕ} (hk : 1 ≤ k) :
    ((Fintype.card dB : ℝ)⁻¹) ^ (1 - (k : ℤ)) = (Fintype.card dB : ℝ) ^ (k - 1) := by
  rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, inv_zpow, inv_inv,
    zpow_natCast]

/-- Exact Haar `l`-th moment of a bath measurement outcome probability (App. D.1 Eq. (1936)). -/
theorem integral_haar_projOutcomeProb_pow {dA dB : Type*} [Fintype dA] [Nonempty dA]
    [Fintype dB] [Nonempty dB] (zB : dB) (l : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1, projOutcomeProb φ.val.ofLp zB ^ l
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      (Matrix.symSubspaceDim (Fintype.card dA) l : ℝ) /
        (Matrix.symSubspaceDim (Fintype.card (dA × dB)) l : ℝ) := by
  classical
  let P : Matrix (dA × dB) (dA × dB) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = zB ∧ q.2 = zB then 1 else 0
  have hP_herm : P.IsHermitian := by
    ext p q; simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply]
    by_cases h1 : p.1 = q.1 ∧ p.2 = zB ∧ q.2 = zB
    · have h2 : q.1 = p.1 ∧ q.2 = zB ∧ p.2 = zB := ⟨h1.1.symm, h1.2.2, h1.2.1⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
        star_one]
    · have h2 : ¬ (q.1 = p.1 ∧ q.2 = zB ∧ p.2 = zB) := fun h ↦ h1 ⟨h.1.symm, h.2.2, h.2.1⟩
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
        star_zero]
  have hP_sq : P * P = P := by
    ext p q; simp only [Matrix.mul_apply, P, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases h : p.1 = q.1 ∧ p.2 = zB ∧ q.2 = zB
    · obtain ⟨h1, h2, h3⟩ := h; simp only [h1, h2, h3, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single q.1 (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim),
        Finset.sum_eq_single zB (fun _ _ hb ↦ by simp [hb])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]; simp
    · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h1 h2
      · exact (h ⟨h1.1.trans h2.1, h1.2.1, h2.2.2⟩).elim
      all_goals simp
  have hP_pow : ∀ m : ℕ, 1 ≤ m → P ^ m = P := fun m hm ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
    induction n with | zero => simp | succ n ih => rw [pow_succ, ih, hP_sq]
  have hP_tr : P.trace = (Fintype.card dA : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply, Fintype.sum_prod_type, and_self]
    simp [Finset.sum_ite_eq']
  have hov (ψ : dA × dB → ℂ) : projOutcomeProb ψ zB = scroogeOverlap P ψ := by
    rw [projOutcomeProb_def, scroogeOverlap_def, dotProduct]
    have hmul (p : dA × dB) : P.mulVec ψ p = if p.2 = zB then ψ p else 0 := by
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Fintype.sum_prod_type]
      by_cases hp : p.2 = zB
      · simp only [hp, ↓reduceIte, true_and]
        rw [Finset.sum_eq_single p.1 (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
              simp [Ne.symm ha]) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim),
            Finset.sum_eq_single zB (fun _ _ hb ↦ by simp [hb])
              (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]; simp [← hp]
      · simp [hp]
    simp_rw [hmul, Pi.star_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
    rw [show (∑ a : dA, ∑ b : dB, if b = zB then star (ψ (a, b)) * ψ (a, b) else 0) =
        ∑ a : dA, ((‖ψ (a, zB)‖ ^ 2 : ℝ) : ℂ) from Finset.sum_congr rfl fun a _ ↦ by
          simp [Finset.sum_ite_eq', Complex.conj_mul'], ← Complex.ofReal_sum, Complex.ofReal_re]
  have hmom := factorial_mul_symSubspaceDim_mul_integral_scroogeOverlap_pow hP_herm l
  simp_rw [← hov] at hmom
  have hsum : ∑ π : Equiv.Perm (Fin l),
      ((Matrix.replicaPerm (d := dA × dB) π * tensorPower l P).trace).re =
      ((l.factorial * Matrix.symSubspaceDim (Fintype.card dA) l : ℕ) : ℝ) := by
    rw [← Matrix.sum_perm_real_pow_orbitCount (Fintype.card dA) l]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [tensorPower_def, Matrix.trace_replicaPerm_mul_piKronecker_const,
      Equiv.Perm.orbitCount_eq_card_parts_partition, ← Equiv.Perm.fullCycleType_def]
    have hmap : π.fullCycleType.map (fun c ↦ (P ^ c).trace) =
        Multiset.replicate π.fullCycleType.card (Fintype.card dA : ℂ) := by
      rw [← Multiset.map_const']; refine Multiset.map_congr rfl fun c hc ↦ ?_
      rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, Multiset.mem_add] at hc
      have hc1 : 1 ≤ c := hc.elim
        (le_trans (by decide : 1 ≤ 2) ∘ Equiv.Perm.two_le_of_mem_cycleType)
        fun h ↦ by rw [Multiset.eq_of_mem_replicate h]
      rw [hP_pow c hc1, hP_tr]
    rw [hmap, Multiset.prod_replicate, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hsum, Nat.cast_mul] at hmom
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hdim : (Matrix.symSubspaceDim (Fintype.card (dA × dB)) l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos l).ne'
  rw [eq_div_iff hdim]; exact mul_left_cancel₀ hfac (by linarith)

/-- Product factorization of the rising-factorial ratio `D_B^l * D_{A,l} / D_l`. -/
theorem card_pow_mul_symSubspaceDim_div_eq_prod {D_A D_B : ℕ} (hA : 0 < D_A) (hB : 0 < D_B)
    (l : ℕ) : (D_B : ℝ) ^ l * (Matrix.symSubspaceDim D_A l : ℝ) /
        (Matrix.symSubspaceDim (D_A * D_B) l : ℝ) =
      ∏ j ∈ Finset.range l, ((D_B : ℝ) * ((D_A : ℝ) + (j : ℝ)) /
        ((D_A : ℝ) * (D_B : ℝ) + (j : ℝ))) := by
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hprod (D : ℕ) : (l.factorial : ℝ) * (Matrix.symSubspaceDim D l : ℝ) =
      ∏ j ∈ Finset.range l, ((D : ℝ) + (j : ℝ)) := by
    rw [← Nat.cast_mul, Matrix.factorial_mul_symSubspaceDim D l, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← hprod D_A, show (∏ j ∈ Finset.range l, ((D_A : ℝ) * (D_B : ℝ) + (j : ℝ))) =
      (l.factorial : ℝ) * (Matrix.symSubspaceDim (D_A * D_B) l : ℝ) by
      simpa [Nat.cast_mul] using (hprod (D_A * D_B)).symm]
  have hdim : (Matrix.symSubspaceDim (D_A * D_B) l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos (Nat.mul_pos hA hB) l).ne'
  field_simp [hfac, hdim]

/-- Rising-factorial ratio lower bound `1 ≤ D_B^l * D_{A,l} / D_l` for `D_A, D_B > 0`. -/
theorem card_pow_mul_symSubspaceDim_div_ge_one {D_A D_B : ℕ} (hA : 0 < D_A) (hB : 0 < D_B)
    (l : ℕ) : 1 ≤ (D_B : ℝ) ^ l * (Matrix.symSubspaceDim D_A l : ℝ) /
      (Matrix.symSubspaceDim (D_A * D_B) l : ℝ) := by
  rw [card_pow_mul_symSubspaceDim_div_eq_prod hA hB l]; refine Finset.one_le_prod₀ fun j _ ↦ ?_
  have hA' : (0 : ℝ) < (D_A : ℝ) := Nat.cast_pos.mpr hA
  have hB' : (1 : ℝ) ≤ (D_B : ℝ) := by exact_mod_cast hB
  rw [one_le_div (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- Exponential upper bound `D_B^l * D_{A,l} / D_l ≤ exp(choose l 2 / D_A)` for `D_A, D_B > 0`. -/
theorem card_pow_mul_symSubspaceDim_div_le_exp {D_A D_B : ℕ} (hA : 0 < D_A) (hB : 0 < D_B)
    (l : ℕ) : (D_B : ℝ) ^ l * (Matrix.symSubspaceDim D_A l : ℝ) /
        (Matrix.symSubspaceDim (D_A * D_B) l : ℝ) ≤
      Real.exp ((Nat.choose l 2 : ℝ) / (D_A : ℝ)) := by
  rw [card_pow_mul_symSubspaceDim_div_eq_prod hA hB l]
  have hA' : (0 : ℝ) < (D_A : ℝ) := Nat.cast_pos.mpr hA
  have hB' : (0 : ℝ) < (D_B : ℝ) := Nat.cast_pos.mpr hB
  refine (Finset.prod_le_prod₀ (g := fun j : ℕ ↦ Real.exp ((j : ℝ) / (D_A : ℝ)))
    (fun j _ ↦ by positivity) fun j _ ↦ ?_).trans_eq ?_
  · refine (show (D_B : ℝ) * ((D_A : ℝ) + (j : ℝ)) / ((D_A : ℝ) * (D_B : ℝ) + (j : ℝ)) ≤
        (j : ℝ) / (D_A : ℝ) + 1 by
      rw [div_le_iff₀ (by positivity),
        show ((j : ℝ) / (D_A : ℝ) + 1) * ((D_A : ℝ) * (D_B : ℝ) + (j : ℝ)) =
          (D_B : ℝ) * ((D_A : ℝ) + (j : ℝ)) + (j : ℝ) * ((j : ℝ) / (D_A : ℝ) + 1) by
            field_simp [hA'.ne']; ring]
      have : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) / (D_A : ℝ) + 1) := by positivity
      linarith).trans (Real.add_one_le_exp _)
  · rw [← Real.exp_sum, ← Finset.sum_div, ← Nat.cast_sum, Finset.sum_range_id,
      Nat.choose_two_right]

/-- Exact Haar expectation of the uniform-weight unnormalized projected moment proxy. -/
theorem integral_haar_unnormalizedProjectedMoment {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Nonempty dA] [Fintype dB] [Nonempty dB] (k : ℕ) :
    Matrix.of (fun I J : Fin k → dA ↦
        ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹) φ.val.ofLp k I J
          ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) =
      (((Fintype.card dB : ℝ) ^ k * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) : ℝ) : ℂ) •
        Matrix.haarStateMoment dA k := by
  classical
  ext I J; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    unnormalizedProjectedMoment_apply]
  have hint (zB : dB) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      ((((Fintype.card dB : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 - (k : ℤ))) *
        (tensorPower k (condBlockProjector φ.val.ofLp zB)) I J)
      (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) := by
    simpa only [tensorPower_apply, condBlockProjector_apply, pureStateProjector_apply] using
      (integrable_sphere_tensorPower k (fun r ↦ (I r, zB)) (fun r ↦ (J r, zB))).const_mul _
  rw [integral_finsetSum Finset.univ fun zB _ ↦ hint zB]
  have hterm (zB : dB) : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      ((((Fintype.card dB : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 - (k : ℤ))) *
        (tensorPower k (condBlockProjector φ.val.ofLp zB)) I J
      ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      ((((Fintype.card dB : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 - (k : ℤ))) *
        ((Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℂ)) *
        Matrix.haarStateMoment dA k I J := by
    rw [integral_const_mul, show (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
        (tensorPower k (condBlockProjector φ.val.ofLp zB)) I J) =
        fun φ ↦ (tensorPower k (pureStateProjector φ.val.ofLp))
          (fun r ↦ (I r, zB)) (fun r ↦ (J r, zB)) from funext fun φ ↦ by simp [tensorPower_apply],
      integral_sphere_tensorPower_apply k (fun r ↦ (I r, zB)) (fun r ↦ (J r, zB)),
      Matrix.haarStateMoment_apply, Matrix.haarStateMoment_apply]
    simp_rw [show ∀ π : Equiv.Perm (Fin k),
      ((fun r ↦ (I (π r), zB)) = fun r ↦ (J r, zB)) ↔ (fun r ↦ I (π r)) = J by simp [funext_iff]]
    have hdimA : (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k).ne'
    have hdimAB : (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k).ne'
    field_simp [hdimA, hdimAB]
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_card_zpow_one_sub]
  have hBne : (Fintype.card dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  push_cast
  have hzpow : (Fintype.card dB : ℂ) * (Fintype.card dB : ℂ) ^ ((k : ℤ) - 1) =
      (Fintype.card dB : ℂ) ^ k := by
    rw [sub_eq_add_neg, zpow_add₀ hBne, zpow_natCast, zpow_neg_one, ← mul_assoc,
      mul_comm (Fintype.card dB : ℂ), mul_assoc, mul_inv_cancel₀ hBne, mul_one]
  linear_combination ((Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) /
    (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℂ)) *
    Matrix.haarStateMoment dA k I J * hzpow

/-- Exact Haar trace pairing of the proxy moment with `Matrix.haarStateMoment dA k`
(App. D.1 Eq. (1951)). -/
theorem integral_haar_trace_unnormalizedProjectedMoment_mul_haar {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB] [Nonempty dB] (k : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          φ.val.ofLp k * Matrix.haarStateMoment dA k).trace.re
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      (Fintype.card dB : ℝ) ^ k / (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) := by
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  set q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  have hint_ent (I J : Fin k → dA) : Integrable
      (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
        unnormalizedProjectedMoment q φ.val.ofLp k I J) μS := by
    simp_rw [unnormalizedProjectedMoment_apply]; refine integrable_finsetSum _ fun zB _ ↦ ?_
    simpa only [tensorPower_apply, condBlockProjector_apply, pureStateProjector_apply] using
      (integrable_sphere_tensorPower k (fun r ↦ (I r, zB)) (fun r ↦ (J r, zB))).const_mul _
  have hint_tr : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      (unnormalizedProjectedMoment q φ.val.ofLp k * Matrix.haarStateMoment dA k).trace) μS := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦
      (hint_ent I J).mul_const _
  have htr_C : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      (unnormalizedProjectedMoment q φ.val.ofLp k * Matrix.haarStateMoment dA k).trace ∂μS =
      ((Matrix.of fun I J ↦ ∫ φ, unnormalizedProjectedMoment q φ.val.ofLp k I J ∂μS) *
        Matrix.haarStateMoment dA k).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ (hint_ent I J).mul_const _]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum _ fun J _ ↦ (hint_ent I J).mul_const _]
    exact Finset.sum_congr rfl fun J _ ↦ integral_mul_const _ _
  have hre : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      (unnormalizedProjectedMoment q φ.val.ofLp k * Matrix.haarStateMoment dA k).trace.re ∂μS =
      (∫ φ, (unnormalizedProjectedMoment q φ.val.ofLp k *
        Matrix.haarStateMoment dA k).trace ∂μS).re := Complex.reCLM.integral_comp_comm hint_tr
  rw [hre, htr_C, integral_haar_unnormalizedProjectedMoment k, Matrix.smul_mul,
    Matrix.haarStateMoment_mul_self, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_haarStateMoment, smul_eq_mul, smul_eq_mul, mul_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hdimA : (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k).ne'
  field_simp [hdimA]

private def twoBlockEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  (finSumFinEquiv (m := k) (n := k)).trans (finCongr (two_mul k).symm)
private def blockSwap (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  (twoBlockEquiv k).symm.trans ((Equiv.sumComm (Fin k) (Fin k)).trans (twoBlockEquiv k))
private def blockPerm {k : ℕ} (π₁ π₂ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) :=
  (twoBlockEquiv k).symm.trans ((Equiv.sumCongr π₁ π₂).trans (twoBlockEquiv k))
private lemma blockSwap_involutive (k : ℕ) (r : Fin (2 * k)) : blockSwap k (blockSwap k r) = r := by
  simp [blockSwap]

private def unLeft {α β : Type*} : ∀ s : α ⊕ β, s.isLeft = true → α
  | Sum.inl a, _ => a | Sum.inr _, h => nomatch h
private def unRight {α β : Type*} : ∀ s : α ⊕ β, s.isLeft = false → β
  | Sum.inl _, h => nomatch h | Sum.inr b, _ => b
private lemma inl_unLeft {α β : Type*} :
    ∀ (s : α ⊕ β) (h : s.isLeft = true), Sum.inl (unLeft s h) = s
  | Sum.inl _, _ => rfl | Sum.inr _, h => nomatch h
private lemma inr_unRight {α β : Type*} :
    ∀ (s : α ⊕ β) (h : s.isLeft = false), Sum.inr (unRight s h) = s
  | Sum.inl _, h => nomatch h | Sum.inr _, _ => rfl

private def sumBlockEquiv (k : ℕ) :
    {σ : Equiv.Perm (Fin k ⊕ Fin k) // ∀ x, (σ x).isLeft = x.isLeft} ≃
      Equiv.Perm (Fin k) × Equiv.Perm (Fin k) where
  toFun s :=
    have hinv (x : Fin k ⊕ Fin k) : (s.1.symm x).isLeft = x.isLeft := by
      have h := (s.2 (s.1.symm x)).symm; rwa [s.1.apply_symm_apply] at h
    have hl (i : Fin k) : (s.1 (Sum.inl i)).isLeft = true := s.2 (Sum.inl i)
    have hl' (j : Fin k) : (s.1.symm (Sum.inl j)).isLeft = true := hinv (Sum.inl j)
    have hr (i : Fin k) : (s.1 (Sum.inr i)).isLeft = false := s.2 (Sum.inr i)
    have hr' (j : Fin k) : (s.1.symm (Sum.inr j)).isLeft = false := hinv (Sum.inr j)
    (⟨fun i ↦ unLeft (s.1 (Sum.inl i)) (hl i), fun j ↦ unLeft (s.1.symm (Sum.inl j)) (hl' j),
      fun i ↦ Sum.inl.inj (by rw [inl_unLeft, inl_unLeft, s.1.symm_apply_apply]),
      fun j ↦ Sum.inl.inj (by rw [inl_unLeft, inl_unLeft, s.1.apply_symm_apply])⟩,
     ⟨fun i ↦ unRight (s.1 (Sum.inr i)) (hr i), fun j ↦ unRight (s.1.symm (Sum.inr j)) (hr' j),
      fun i ↦ Sum.inr.inj (by rw [inr_unRight, inr_unRight, s.1.symm_apply_apply]),
      fun j ↦ Sum.inr.inj (by rw [inr_unRight, inr_unRight, s.1.apply_symm_apply])⟩)
  invFun p := ⟨Equiv.sumCongr p.1 p.2, fun x ↦ by cases x <;> rfl⟩
  left_inv s := by
    ext x
    cases x with
    | inl _ => exact inl_unLeft _ _
    | inr _ => exact inr_unRight _ _
  right_inv p := by ext i <;> rfl

private def blockPermEquiv {dB : Type*} {k : ℕ} {z₁ z₂ : dB} (hne : z₁ ≠ z₂) :
    {π : Equiv.Perm (Fin (2 * k)) //
      ∀ r, Sum.elim (fun _ ↦ z₁) (fun _ ↦ z₂) ((twoBlockEquiv k).symm (π r)) =
        Sum.elim (fun _ ↦ z₁) (fun _ ↦ z₂) ((twoBlockEquiv k).symm r)} ≃
      Equiv.Perm (Fin k) × Equiv.Perm (Fin k) :=
  (Equiv.subtypeEquiv (Equiv.permCongr (twoBlockEquiv k).symm) fun π ↦ by
    refine ⟨fun h x ↦ ?_, fun h r ↦ ?_⟩
    · have hx := h (twoBlockEquiv k x); simp only [Equiv.symm_apply_apply] at hx
      change ((twoBlockEquiv k).symm (π (twoBlockEquiv k x))).isLeft = x.isLeft
      cases hx' : (twoBlockEquiv k).symm (π (twoBlockEquiv k x)) <;> cases x <;> simp_all [hne.symm]
    · have hr := h ((twoBlockEquiv k).symm r)
      change ((twoBlockEquiv k).symm (π (twoBlockEquiv k ((twoBlockEquiv k).symm r)))).isLeft =
        ((twoBlockEquiv k).symm r).isLeft at hr
      rw [Equiv.apply_symm_apply] at hr
      cases h1 : (twoBlockEquiv k).symm (π r) <;> cases h2 : (twoBlockEquiv k).symm r <;> simp_all
    ).trans (sumBlockEquiv k)

private lemma blockPermEquiv_symm_val {dB : Type*} {k : ℕ} {z₁ z₂ : dB} (hne : z₁ ≠ z₂)
    (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
    ((blockPermEquiv (k := k) hne).symm p).1 = blockPerm p.1 p.2 := by ext r; rfl

private lemma factorial_mul_symSubspaceDim_sq_le (D k : ℕ) :
    (k.factorial * Matrix.symSubspaceDim D k) ^ 2 ≤
      (2 * k).factorial * Matrix.symSubspaceDim D (2 * k) := by
  rw [sq, Matrix.factorial_mul_symSubspaceDim D k,
    Matrix.factorial_mul_symSubspaceDim D (2 * k), two_mul, Finset.prod_range_add]
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun j _ ↦ by omega)

private lemma sum_haarStateMoment_blockFilter {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {m : ℕ} (Z Z' : Fin m → dB) :
    ∑ I : Fin m → dA,
        Matrix.haarStateMoment (dA × dB) m (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z' r)) =
      (Matrix.symSubspaceDim (Fintype.card (dA × dB)) m : ℂ)⁻¹ * ((m.factorial : ℂ)⁻¹ *
        ∑ π : {π : Equiv.Perm (Fin m) // ∀ r, Z (π r) = Z' r},
          ∑ I : Fin m → dA, if (fun r ↦ I (π.1 r)) = I then (1 : ℂ) else 0) := by
  simp_rw [Matrix.haarStateMoment_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner (π : Equiv.Perm (Fin m)) :
      (∑ I : Fin m → dA,
        if (fun r ↦ (I (π r), Z (π r))) = fun r ↦ (I r, Z' r) then (1 : ℂ) else 0) =
      if ∀ r, Z (π r) = Z' r then ∑ I : Fin m → dA, if (fun r ↦ I (π r)) = I then (1 : ℂ) else 0
      else 0 := by
    by_cases hZ : ∀ r, Z (π r) = Z' r
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hZ)]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp [show ((fun r ↦ (I (π r), Z (π r))) = fun r ↦ (I r, Z' r)) ↔ (fun r ↦ I (π r)) = I by
        simp [funext_iff, hZ]]
    · simp only [hZ, ↓reduceIte]; refine Finset.sum_eq_zero fun I _ ↦ ?_
      split_ifs with heq
      · exact (hZ fun r ↦ congrArg Prod.snd (congrFun heq r)).elim
      · rfl
  simp_rw [hinner]; congr 2; rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ ∀ r, Z (π r) = Z' r)
    (fun _ ↦ by simp) (fun a ↦ ∑ I : Fin m → dA, if (fun r ↦ I (a r)) = I then (1 : ℂ) else 0)

private lemma integral_haar_projOutcomeProb_pow_mul {dA dB : Type*} [Fintype dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB] (z₁ z₂ : dB) (k : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        projOutcomeProb φ.val.ofLp z₁ ^ k * projOutcomeProb φ.val.ofLp z₂ ^ k
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      if z₁ = z₂ then
        (Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)
      else ((k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ^ 2) /
          (((2 * k).factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) := by
  classical
  by_cases hz : z₁ = z₂
  · subst hz; simp only [↓reduceIte, ← integral_haar_projOutcomeProb_pow z₁ (2 * k)]
    congr 1; funext φ; rw [two_mul, pow_add]
  · simp only [hz, ↓reduceIte]
    set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
    let Z : Fin (2 * k) → dB :=
      fun r ↦ Sum.elim (fun _ ↦ z₁) (fun _ ↦ z₂) ((twoBlockEquiv k).symm r)
    let eFun : (Fin k → dA) × (Fin k → dA) ≃ (Fin (2 * k) → dA) :=
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) dA).symm.trans
        (Equiv.arrowCongr (twoBlockEquiv k) (Equiv.refl dA))
    have hpt (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
        ((projOutcomeProb φ.val.ofLp z₁ ^ k * projOutcomeProb φ.val.ofLp z₂ ^ k : ℝ) : ℂ) =
          ∑ I : Fin (2 * k) → dA, (tensorPower (2 * k) (pureStateProjector φ.val.ofLp))
            (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z r)) := by
      have hblk (zB : dB) : ((projOutcomeProb φ.val.ofLp zB ^ k : ℝ) : ℂ) =
          ∑ I : Fin k → dA, ∏ r : Fin k, pureStateProjector φ.val.ofLp (I r, zB) (I r, zB) := by
        rw [Complex.ofReal_pow, ← trace_condBlockProjector, ← trace_tensorPower]
        simp [Matrix.trace, tensorPower_apply]
      rw [Complex.ofReal_mul, hblk z₁, hblk z₂, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
        ← Equiv.sum_comp eFun]
      refine Finset.sum_congr rfl fun ⟨I₁, I₂⟩ _ ↦ ?_
      rw [tensorPower_apply, ← Equiv.prod_comp (twoBlockEquiv k), Fintype.prod_sum_type]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by simp [eFun, Z])
        (Finset.prod_congr rfl fun i _ ↦ by simp [eFun, Z])
    have hC : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        ((projOutcomeProb φ.val.ofLp z₁ ^ k * projOutcomeProb φ.val.ofLp z₂ ^ k : ℝ) : ℂ) ∂μS =
        ∑ I : Fin (2 * k) → dA,
          Matrix.haarStateMoment (dA × dB) (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z r)) := by
      simp_rw [hpt]; rw [integral_finsetSum Finset.univ fun I _ ↦
        integrable_sphere_tensorPower (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z r))]
      exact Finset.sum_congr rfl fun I _ ↦
        integral_sphere_tensorPower_apply (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z r))
    have hsum_eval : ∑ I : Fin (2 * k) → dA,
        Matrix.haarStateMoment (dA × dB) (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z r)) =
        ((((k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ^ 2) /
          (((2 * k).factorial *
            Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) : ℝ) : ℂ) := by
      rw [sum_haarStateMoment_blockFilter Z Z]
      let eBlk := blockPermEquiv (k := k) hz
      have hbij : (∑ π : {π : Equiv.Perm (Fin (2 * k)) // ∀ r, Z (π r) = Z r},
            ∑ I : Fin (2 * k) → dA, if (fun r ↦ I (π.1 r)) = I then (1 : ℂ) else 0) =
          ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
            ((Matrix.replicaPerm (d := dA) p.1).trace *
              (Matrix.replicaPerm (d := dA) p.2).trace) := by
        refine Fintype.sum_equiv eBlk _ _ fun ⟨π, hπ⟩ ↦ ?_
        set π₁ := (eBlk ⟨π, hπ⟩).1; set π₂ := (eBlk ⟨π, hπ⟩).2
        have hπ_eq : π = blockPerm π₁ π₂ := (congrArg Subtype.val
          (eBlk.symm_apply_apply ⟨π, hπ⟩)).symm.trans (blockPermEquiv_symm_val hz (eBlk ⟨π, hπ⟩))
        change (∑ I : Fin (2 * k) → dA, if (fun r ↦ I (π r)) = I then (1 : ℂ) else 0) = _
        rw [hπ_eq, ← Equiv.sum_comp eFun, Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.replicaPerm_apply, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun I₁ _ ↦ Finset.sum_congr rfl fun I₂ _ ↦ ?_
        have hiff : ((fun r ↦ eFun (I₁, I₂) (blockPerm π₁ π₂ r)) = eFun (I₁, I₂)) ↔
            (fun i ↦ I₁ (π₁ i)) = I₁ ∧ (fun i ↦ I₂ (π₂ i)) = I₂ :=
          ⟨fun h ↦ ⟨funext fun i ↦ by
              simpa [eFun, blockPerm] using congrFun h (twoBlockEquiv k (Sum.inl i)),
            funext fun i ↦ by
              simpa [eFun, blockPerm] using congrFun h (twoBlockEquiv k (Sum.inr i))⟩,
           fun ⟨h1, h2⟩ ↦ funext fun r ↦ by
            obtain ⟨x, rfl⟩ := (twoBlockEquiv k).surjective r
            cases x with
            | inl i => simpa [eFun, blockPerm] using congrFun h1 i
            | inr i => simpa [eFun, blockPerm] using congrFun h2 i⟩
        simp only [hiff]; split_ifs <;> simp_all
      rw [hbij, Fintype.sum_prod_type]
      simp_rw [Matrix.trace_replicaPerm_eq_card_pow_orbitCount, ← Finset.mul_sum, ← Finset.sum_mul,
        Matrix.sum_perm_pow_orbitCount]
      have hrf : (∏ j ∈ Finset.range k, ((Fintype.card dA : ℂ) + (j : ℂ))) =
          (k.factorial : ℂ) * (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) := by
        rw [← Nat.cast_mul, Matrix.factorial_mul_symSubspaceDim, Nat.cast_prod]
        exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl
      rw [hrf]; push_cast; ring
    rw [integral_complex_ofReal] at hC
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hC.trans hsum_eval)

/-- Exact Haar bound on the second moment of `∑_z p(z)^k` (App. D.1 Eqs. (1956)–(1960)). -/
theorem integral_haar_sum_projOutcomeProb_pow_sq_le {dA dB : Type*} [Fintype dA] [Nonempty dA]
    [Fintype dB] [Nonempty dB] {k : ℕ} (hk : 1 ≤ k) :
    (Fintype.card dB : ℝ) ^ (2 * k - 2) *
        ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          (∑ zB : dB, projOutcomeProb φ.val.ofLp zB ^ k) ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      (Fintype.card dB : ℝ) ^ (2 * k) *
        (Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) /
        (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ) := by
  classical
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  have hint (z₁ z₂ : dB) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      projOutcomeProb φ.val.ofLp z₁ ^ k * projOutcomeProb φ.val.ofLp z₂ ^ k) μS := by
    have hcont (zB : dB) : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
        projOutcomeProb φ.val.ofLp zB ^ k) := by
      simp_rw [projOutcomeProb_def]
      exact (continuous_finsetSum _ fun iA _ ↦
        ((continuous_sphere_eval (iA, zB)).norm.pow 2)).pow k
    exact ((hcont z₁).mul (hcont z₂)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexpand : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      (∑ zB : dB, projOutcomeProb φ.val.ofLp zB ^ k) ^ 2 ∂μS =
      ∑ z₁ : dB, ∑ z₂ : dB, ∫ φ,
        projOutcomeProb φ.val.ofLp z₁ ^ k * projOutcomeProb φ.val.ofLp z₂ ^ k ∂μS := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum _ fun z₁ _ ↦ integrable_finsetSum _ fun z₂ _ ↦ hint z₁ z₂]
    exact Finset.sum_congr rfl fun z₁ _ ↦ integral_finsetSum _ fun z₂ _ ↦ hint z₁ z₂
  have hpair (z₁ z₂ : dB) : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      projOutcomeProb φ.val.ofLp z₁ ^ k * projOutcomeProb φ.val.ofLp z₂ ^ k ∂μS ≤
      (Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) /
        (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ) := by
    rw [integral_haar_projOutcomeProb_pow_mul z₁ z₂ k]; split_ifs
    · exact le_rfl
    · have hle : ((k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ^ 2) ≤
          ((2 * k).factorial : ℝ) * (Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) := by
        exact_mod_cast factorial_mul_symSubspaceDim_sq_le (Fintype.card dA) k
      have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))
      have hdim : (0 : ℝ) < (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ) :=
        Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos (2 * k))
      rw [div_le_div_iff₀ (mul_pos hfac hdim) hdim]; nlinarith
  rw [hexpand]
  have hsum_le : (∑ z₁ : dB, ∑ z₂ : dB, ∫ φ,
      projOutcomeProb φ.val.ofLp z₁ ^ k * projOutcomeProb φ.val.ofLp z₂ ^ k ∂μS) ≤
      (Fintype.card dB : ℝ) ^ 2 * ((Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) /
        (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) :=
    (Finset.sum_le_sum fun z₁ _ ↦ Finset.sum_le_sum fun z₂ _ ↦ hpair z₁ z₂).trans_eq
      (by simp [sq, mul_assoc])
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by
    rw [← mul_assoc, ← pow_add, show 2 * k - 2 + 2 = 2 * k by omega, mul_div_assoc])

private lemma integral_haar_trace_condBlock_mul {dA dB : Type*} [Fintype dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB] (z₁ z₂ : dB) (k : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
          tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace.re
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      if z₁ = z₂ then
        (Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)
      else ((k.factorial : ℝ) ^ 2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) /
          (((2 * k).factorial : ℝ) *
            (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) := by
  classical
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  by_cases hz : z₁ = z₂
  · subst hz; simp only [↓reduceIte, ← integral_haar_projOutcomeProb_pow z₁ (2 * k)]
    congr 1; funext φ
    rw [tensorPower_mul, trace_tensorPower, show (condBlockProjector φ.val.ofLp z₁ *
        condBlockProjector φ.val.ofLp z₁).trace = ((projOutcomeProb φ.val.ofLp z₁ ^ 2 : ℝ) : ℂ) by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, condBlockProjector_apply,
        projOutcomeProb_def, sq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hc (x : ℂ) : x * star x = (‖x‖ : ℂ) * (‖x‖ : ℂ) := by
        rw [← sq, Complex.star_def, Complex.mul_conj']
      rw [← hc (φ.val.ofLp (a, z₁)), ← hc (φ.val.ofLp (b, z₁))]; ring,
      ← Complex.ofReal_pow, ← pow_mul, mul_comm 2 k, Complex.ofReal_re]
  · simp only [hz, ↓reduceIte]
    let Z : Fin (2 * k) → dB := fun r ↦
      Sum.elim (fun _ ↦ z₁) (fun _ ↦ z₂) ((twoBlockEquiv k).symm r)
    let Z' : Fin (2 * k) → dB := fun r ↦ Z (blockSwap k r)
    let eFun : (Fin k → dA) × (Fin k → dA) ≃ (Fin (2 * k) → dA) :=
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) dA).symm.trans
        (Equiv.arrowCongr (twoBlockEquiv k) (Equiv.refl dA))
    have hpt (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
        (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
          tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace =
          ∑ I : Fin (2 * k) → dA, (tensorPower (2 * k) (pureStateProjector φ.val.ofLp))
            (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z' r)) := by
      have htr1 : (condBlockProjector φ.val.ofLp z₁ * condBlockProjector φ.val.ofLp z₂).trace =
          (∑ a : dA, φ.val.ofLp (a, z₁) * star (φ.val.ofLp (a, z₂))) *
          (∑ b : dA, φ.val.ofLp (b, z₂) * star (φ.val.ofLp (b, z₁))) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, condBlockProjector_apply,
          Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [tensorPower_mul, trace_tensorPower, htr1, mul_pow,
        Fintype.sum_pow (fun a : dA ↦ φ.val.ofLp (a, z₁) * star (φ.val.ofLp (a, z₂))) k,
        Fintype.sum_pow (fun b : dA ↦ φ.val.ofLp (b, z₂) * star (φ.val.ofLp (b, z₁))) k,
        Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp eFun]
      refine Finset.sum_congr rfl fun ⟨I₁, I₂⟩ _ ↦ ?_
      rw [tensorPower_apply, ← Equiv.prod_comp (twoBlockEquiv k), Fintype.prod_sum_type]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by simp [eFun, Z, Z', blockSwap])
        (Finset.prod_congr rfl fun i _ ↦ by simp [eFun, Z, Z', blockSwap])
    have hint_C : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
        (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
          tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace) μS := by
      simp_rw [hpt]; exact integrable_finsetSum Finset.univ fun I _ ↦
        integrable_sphere_tensorPower (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z' r))
    have hC : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
          tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace ∂μS =
        ∑ I : Fin (2 * k) → dA,
          Matrix.haarStateMoment (dA × dB) (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z' r)) := by
      simp_rw [hpt]; rw [integral_finsetSum Finset.univ fun I _ ↦
        integrable_sphere_tensorPower (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z' r))]
      exact Finset.sum_congr rfl fun I _ ↦
        integral_sphere_tensorPower_apply (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z' r))
    have hsum_eval : ∑ I : Fin (2 * k) → dA,
        Matrix.haarStateMoment (dA × dB) (2 * k) (fun r ↦ (I r, Z r)) (fun r ↦ (I r, Z' r)) =
        ((((k.factorial : ℝ) ^ 2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) /
          (((2 * k).factorial : ℝ) *
            (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) : ℝ) : ℂ) := by
      rw [sum_haarStateMoment_blockFilter Z Z']
      let eBlk := blockPermEquiv (k := k) hz
      let eSwap : {π : Equiv.Perm (Fin (2 * k)) // ∀ r, Z (π r) = Z' r} ≃
          {τ : Equiv.Perm (Fin (2 * k)) // ∀ r, Z (τ r) = Z r} :=
        Equiv.subtypeEquiv (Equiv.mulRight (blockSwap k)) fun π ↦
          ⟨fun h r ↦ by
            change Z (π (blockSwap k r)) = Z r
            rw [h (blockSwap k r)]; simp [Z', blockSwap_involutive],
           fun h r ↦ by
            have := h (blockSwap k r)
            change Z (π (blockSwap k (blockSwap k r))) = Z (blockSwap k r) at this
            simpa [blockSwap_involutive] using this⟩
      let eAll := eSwap.trans eBlk
      have hbij : (∑ π : {π : Equiv.Perm (Fin (2 * k)) // ∀ r, Z (π r) = Z' r},
            ∑ I : Fin (2 * k) → dA, if (fun r ↦ I (π.1 r)) = I then (1 : ℂ) else 0) =
          ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
            (Matrix.replicaPerm (d := dA) (p.1 * p.2)).trace := by
        refine Fintype.sum_equiv eAll _ _ fun ⟨π, hπ⟩ ↦ ?_
        set π₁ := (eAll ⟨π, hπ⟩).1; set π₂ := (eAll ⟨π, hπ⟩).2
        have hπ_eq : π = blockPerm π₁ π₂ * blockSwap k := by
          have h1 : π * blockSwap k = blockPerm π₁ π₂ := (congrArg Subtype.val
            (eBlk.symm_apply_apply (eSwap ⟨π, hπ⟩))).symm.trans
              (blockPermEquiv_symm_val hz (eBlk (eSwap ⟨π, hπ⟩)))
          exact Equiv.ext fun r ↦ by
            simpa [Equiv.Perm.mul_apply, blockSwap_involutive] using
              congrArg (fun σ : Equiv.Perm (Fin (2 * k)) ↦ σ (blockSwap k r)) h1
        change (∑ I : Fin (2 * k) → dA, if (fun r ↦ I (π r)) = I then (1 : ℂ) else 0) = _
        rw [hπ_eq, ← Equiv.sum_comp eFun, Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.replicaPerm_apply]
        refine Finset.sum_congr rfl fun I₁ _ ↦ ?_
        have hiff (I₂ : Fin k → dA) :
            ((fun r ↦ eFun (I₁, I₂) ((blockPerm π₁ π₂ * blockSwap k) r)) = eFun (I₁, I₂)) ↔
              I₂ = (fun j ↦ I₁ (π₂⁻¹ j)) ∧ (fun i ↦ I₁ ((π₁ * π₂) i)) = I₁ := by
          constructor
          · intro h
            have hL (i : Fin k) : I₂ (π₂ i) = I₁ i := by
              simpa [eFun, blockPerm, blockSwap, Equiv.Perm.mul_apply] using
                congrFun h (twoBlockEquiv k (Sum.inl i))
            have hR (j : Fin k) : I₁ (π₁ j) = I₂ j := by
              simpa [eFun, blockPerm, blockSwap, Equiv.Perm.mul_apply] using
                congrFun h (twoBlockEquiv k (Sum.inr j))
            exact ⟨funext fun j ↦ by simpa using hL (π₂⁻¹ j),
              funext fun i ↦ by change I₁ (π₁ (π₂ i)) = I₁ i; rw [hR (π₂ i), hL i]⟩
          · rintro ⟨rfl, h1⟩; funext r; obtain ⟨x, rfl⟩ := (twoBlockEquiv k).surjective r
            cases x with
            | inl i => simp [eFun, blockPerm, blockSwap, Equiv.Perm.mul_apply]
            | inr j => simpa [eFun, blockPerm, blockSwap, Equiv.Perm.mul_apply] using
                congrFun h1 (π₂⁻¹ j)
        simp_rw [hiff]
        by_cases h1 : (fun i ↦ I₁ (π₁ (π₂ i))) = I₁ <;> simp [Equiv.Perm.mul_apply, h1]
      rw [hbij, Fintype.sum_prod_type]; simp_rw [Matrix.trace_replicaPerm_eq_card_pow_orbitCount]
      have hinner_sum (π₂ : Equiv.Perm (Fin k)) :
          ∑ π₁ : Equiv.Perm (Fin k), (Fintype.card dA : ℂ) ^ TauCeti.orbitCount (π₁ * π₂) =
            (k.factorial : ℂ) * (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) := by
        have hcomp := Equiv.sum_comp (Equiv.mulRight π₂)
          (fun σ : Equiv.Perm (Fin k) ↦ (Fintype.card dA : ℂ) ^ TauCeti.orbitCount σ)
        change (∑ π₁ : Equiv.Perm (Fin k),
            (Fintype.card dA : ℂ) ^ TauCeti.orbitCount (π₁ * π₂)) =
          ∑ σ : Equiv.Perm (Fin k),
            (Fintype.card dA : ℂ) ^ TauCeti.orbitCount σ at hcomp
        rw [hcomp, Matrix.sum_perm_pow_orbitCount, ← Nat.cast_mul,
          Matrix.factorial_mul_symSubspaceDim, Nat.cast_prod]
        exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl
      rw [Finset.sum_comm]; simp_rw [hinner_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hre_comm : (∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
            tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace.re ∂μS) =
        (∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
            tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace ∂μS).re := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_C
    rw [hre_comm, hC, hsum_eval, Complex.ofReal_re]

/-- Exact Haar expectation of `\mathrm{Tr}(\tilde\rho_{\mathcal{E}}^{(k) 2})`
(App. D.1 Eqs. (1977)–(1980)). -/
theorem integral_haar_trace_sq_unnormalizedProjectedMoment {dA dB : Type*}
    [Fintype dA] [Nonempty dA] [Fintype dB] [Nonempty dB] {k : ℕ} (hk : 1 ≤ k) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹) φ.val.ofLp k *
          unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹) φ.val.ofLp k).trace.re
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      (Fintype.card dB : ℝ) ^ (2 * k - 1) *
        ((Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) +
      (Fintype.card dB : ℝ) ^ (2 * k - 1) * ((Fintype.card dB : ℝ) - 1) *
        (((Nat.factorial k : ℝ) ^ 2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) /
          ((Nat.factorial (2 * k) : ℝ) *
            (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ))) := by
  classical
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  set q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  have hpt (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
      (unnormalizedProjectedMoment q φ.val.ofLp k *
        unnormalizedProjectedMoment q φ.val.ofLp k).trace.re =
      (Fintype.card dB : ℝ) ^ (2 * k - 2) * ∑ z₁ : dB, ∑ z₂ : dB,
        (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
          tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace.re := by
    have hq_eq (z : dB) : ((q z : ℂ) ^ (1 - (k : ℤ))) =
        (((Fintype.card dB : ℝ) ^ (k - 1) : ℝ) : ℂ) := by
      simp only [q, ← Complex.ofReal_zpow, inv_card_zpow_one_sub_of_ge_one hk]
    have htr : (unnormalizedProjectedMoment q φ.val.ofLp k *
        unnormalizedProjectedMoment q φ.val.ofLp k).trace =
        (((Fintype.card dB : ℝ) ^ (2 * k - 2) : ℝ) : ℂ) * ∑ z₁ : dB, ∑ z₂ : dB,
          (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
            tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace := by
      rw [unnormalizedProjectedMoment_def, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      rw [hq_eq z₁, ← mul_assoc, ← Complex.ofReal_mul, ← pow_add,
        show (k - 1) + (k - 1) = 2 * k - 2 by omega]
    rw [htr, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Complex.re_sum _ _
  have hint (z₁ z₂ : dB) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
        tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace.re) μS := by
    have hcont : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
        (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
          tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace.re) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorPower_apply,
        condBlockProjector_apply]
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun I _ ↦
        continuous_finsetSum _ fun J _ ↦
          (continuous_finsetProd _ fun r _ ↦
            ((EuclideanSpace.proj (I r, z₁)).continuous.comp continuous_subtype_val).mul
              (continuous_star.comp ((EuclideanSpace.proj (J r, z₁)).continuous.comp
                continuous_subtype_val))).mul
          (continuous_finsetProd _ fun r _ ↦
            ((EuclideanSpace.proj (J r, z₂)).continuous.comp continuous_subtype_val).mul
              (continuous_star.comp ((EuclideanSpace.proj (I r, z₂)).continuous.comp
                continuous_subtype_val)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hpt, integral_const_mul]
  rw [integral_finsetSum _ fun z₁ _ ↦ integrable_finsetSum _ fun z₂ _ ↦ hint z₁ z₂]
  have hinner_int (z₁ : dB) : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      ∑ z₂ : dB, (tensorPower k (condBlockProjector φ.val.ofLp z₁) *
        tensorPower k (condBlockProjector φ.val.ofLp z₂)).trace.re ∂μS =
      ∑ z₂ : dB, if z₁ = z₂ then
        (Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)
      else
        ((k.factorial : ℝ) ^ 2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) /
          (((2 * k).factorial : ℝ) *
            (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) := by
    rw [integral_finsetSum _ fun z₂ _ ↦ hint z₁ z₂]
    exact Finset.sum_congr rfl fun z₂ _ ↦ integral_haar_trace_condBlock_mul z₁ z₂ k
  simp_rw [hinner_int]
  set A := (Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ) /
    (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)
  set B := ((Nat.factorial k : ℝ) ^ 2 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) /
    ((Nat.factorial (2 * k) : ℝ) * (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ))
  have hsum : (∑ z₁ : dB, ∑ z₂ : dB, if z₁ = z₂ then A else B) =
      (Fintype.card dB : ℝ) * A + (Fintype.card dB : ℝ) * ((Fintype.card dB : ℝ) - 1) * B := by
    have hinner (z₁ : dB) : (∑ z₂ : dB, if z₁ = z₂ then A else B) =
        A + ((Fintype.card dB : ℝ) - 1) * B := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₁)]
      simp only [↓reduceIte]
      congr 1
      rw [show (∑ z₂ ∈ Finset.univ.erase z₁, if z₁ = z₂ then A else B) =
          ∑ _z₂ ∈ Finset.univ.erase z₁, B from
            Finset.sum_congr rfl fun z₂ hz₂ ↦ by simp [Ne.symm (Finset.ne_of_mem_erase hz₂)],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z₁), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hsum, mul_add]
  have hpow : (Fintype.card dB : ℝ) ^ (2 * k - 2) * (Fintype.card dB : ℝ) =
      (Fintype.card dB : ℝ) ^ (2 * k - 1) := by
    rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hpow]

/-- Exact completed-square Haar Hilbert–Schmidt variance bound for the uniform-weight proxy
projected moment operator (App. D.1 Eq. (1985)). -/
theorem integral_haar_hsNorm_sq_unnormalizedProjectedMoment_sub_haar_le {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB] [Nonempty dB]
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        hsNorm (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          φ.val.ofLp k - Matrix.haarStateMoment dA k) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      (Fintype.card dB : ℝ)⁻¹ *
        Real.exp ((Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dA : ℝ)) +
      (Real.exp ((Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)) - 1) ^ 2 /
        (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) := by
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_euclideanSpace_prod
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  set q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  set M := Matrix.haarStateMoment dA k
  set DA : ℝ := (Fintype.card dA : ℝ)
  set DB : ℝ := (Fintype.card dB : ℝ)
  set DAk : ℝ := (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)
  set Dk : ℝ := (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)
  set DA2k : ℝ := (Matrix.symSubspaceDim (Fintype.card dA) (2 * k) : ℝ)
  set D2k : ℝ := (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hDAk_pos : 0 < DAk := Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
  have hDk_pos : 0 < Dk := Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
  have hD2k_pos : 0 < D2k := Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos (2 * k))
  have hpt (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
      hsNorm (unnormalizedProjectedMoment q φ.val.ofLp k - M) ^ 2 =
      (unnormalizedProjectedMoment q φ.val.ofLp k *
        unnormalizedProjectedMoment q φ.val.ofLp k).trace.re -
        2 * (unnormalizedProjectedMoment q φ.val.ofLp k * M).trace.re + DAk⁻¹ := by
    rw [hsNorm_sq_of_isHermitian
      ((isHermitian_unnormalizedProjectedMoment q φ.val.ofLp k).sub
        (Matrix.isHermitian_haarStateMoment k))]
    set A := unnormalizedProjectedMoment q φ.val.ofLp k
    have hMM : (M * M).trace.re = DAk⁻¹ := by
      rw [Matrix.haarStateMoment_mul_self, Matrix.trace_smul, Matrix.trace_haarStateMoment,
        smul_eq_mul, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [show ((A - M) * (A - M)).trace =
        (A * A).trace - (2 : ℂ) * (A * M).trace + (M * M).trace by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_mul_comm M A]; ring]
    simp [two_mul, hMM]
  have hcont_ent (I J : Fin k → dA) : Continuous
      (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
        unnormalizedProjectedMoment q φ.val.ofLp k I J) := by
    simp_rw [unnormalizedProjectedMoment_apply, tensorPower_apply, condBlockProjector_apply]
    exact continuous_finsetSum _ fun zB _ ↦ continuous_const.mul <|
      continuous_finsetProd _ fun r _ ↦
        ((EuclideanSpace.proj (I r, zB)).continuous.comp continuous_subtype_val).mul
          (continuous_star.comp ((EuclideanSpace.proj (J r, zB)).continuous.comp
            continuous_subtype_val))
  have hint1 : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      (unnormalizedProjectedMoment q φ.val.ofLp k *
        unnormalizedProjectedMoment q φ.val.ofLp k).trace.re) μS := by
    refine (show Continuous _ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun I _ ↦
        continuous_finsetSum _ fun J _ ↦ (hcont_ent I J).mul (hcont_ent J I)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      (unnormalizedProjectedMoment q φ.val.ofLp k * M).trace.re) μS := by
    refine (show Continuous _ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun I _ ↦
        continuous_finsetSum _ fun J _ ↦ (hcont_ent I J).mul continuous_const
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hpt]
  have hsub1 : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      (unnormalizedProjectedMoment q φ.val.ofLp k *
        unnormalizedProjectedMoment q φ.val.ofLp k).trace.re -
        2 * (unnormalizedProjectedMoment q φ.val.ofLp k * M).trace.re) μS :=
    hint1.sub (hint2.const_mul 2)
  rw [integral_add hsub1 (integrable_const _), integral_sub hint1 (hint2.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_haar_trace_sq_unnormalizedProjectedMoment hk,
    integral_haar_trace_unnormalizedProjectedMoment_mul_haar k]
  set c : ℝ := DB ^ k * DAk / Dk
  have hc_ge : 1 ≤ c := by
    simpa only [c, DB, DAk, Dk, Fintype.card_prod] using
      card_pow_mul_symSubspaceDim_div_ge_one (Fintype.card_pos (α := dA))
        (Fintype.card_pos (α := dB)) k
  have hc_le : c ≤ Real.exp ((Nat.choose k 2 : ℝ) / DA) := by
    simpa only [c, DB, DAk, Dk, DA, Fintype.card_prod] using
      card_pow_mul_symSubspaceDim_div_le_exp (Fintype.card_pos (α := dA))
        (Fintype.card_pos (α := dB)) k
  have hdiag : DB ^ (2 * k - 1) * (DA2k / D2k) ≤
      DB⁻¹ * Real.exp ((Nat.choose (2 * k) 2 : ℝ) / DA) := by
    rw [show DB ^ (2 * k - 1) * (DA2k / D2k) = DB⁻¹ * (DB ^ (2 * k) * DA2k / D2k) by
      rw [show DB ^ (2 * k) = DB * DB ^ (2 * k - 1) by
        conv_lhs => rw [show 2 * k = 1 + (2 * k - 1) by omega, pow_add, pow_one]]
      field_simp [hDB_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [DB, DA2k, D2k, DA, Fintype.card_prod] using
        card_pow_mul_symSubspaceDim_div_le_exp (Fintype.card_pos (α := dA))
          (Fintype.card_pos (α := dB)) (2 * k)) (inv_nonneg.mpr hDB_pos.le)
  have hoff : DB ^ (2 * k - 1) * (DB - 1) *
      (((Nat.factorial k : ℝ) ^ 2 * DAk) / ((Nat.factorial (2 * k) : ℝ) * D2k)) ≤
      c ^ 2 / DAk := by
    have hfac_sq : ((Nat.factorial k : ℝ) * Dk) ^ 2 ≤ (Nat.factorial (2 * k) : ℝ) * D2k := by
      have h := (Nat.cast_le (α := ℝ)).mpr
        (factorial_mul_symSubspaceDim_sq_le (Fintype.card (dA × dB)) k)
      push_cast at h; exact h
    have hfac_k_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hstep1 : DB ^ (2 * k - 1) * (DB - 1) ≤ DB ^ (2 * k) := by
      rw [show DB ^ (2 * k) = DB ^ (2 * k - 1) * DB by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_add, pow_one]]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc DB ^ (2 * k - 1) * (DB - 1) *
            (((Nat.factorial k : ℝ) ^ 2 * DAk) / ((Nat.factorial (2 * k) : ℝ) * D2k))
        ≤ DB ^ (2 * k) *
            (((Nat.factorial k : ℝ) ^ 2 * DAk) / ((Nat.factorial (2 * k) : ℝ) * D2k)) :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
      _ ≤ DB ^ (2 * k) *
            (((Nat.factorial k : ℝ) ^ 2 * DAk) / ((Nat.factorial k : ℝ) * Dk) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
            (pow_pos (mul_pos hfac_k_pos hDk_pos) 2) hfac_sq) (by positivity)
      _ = c ^ 2 / DAk := by
          simp only [c]; rw [show 2 * k = k + k by omega, pow_add]
          field_simp [hfac_k_pos.ne', hDk_pos.ne', hDAk_pos.ne']
  have hsq_eq : c ^ 2 / DAk - 2 * (DB ^ k / Dk) + DAk⁻¹ = (c - 1) ^ 2 / DAk := by
    simp only [c]; field_simp [hDk_pos.ne', hDAk_pos.ne']; ring
  have hsq_le : (c - 1) ^ 2 / DAk ≤
      (Real.exp ((Nat.choose k 2 : ℝ) / DA) - 1) ^ 2 / DAk :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) hDAk_pos.le
  linarith

end ExactHaarProjected

end Papers.arxiv_2601_00266
