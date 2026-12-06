module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02617.ModularGraph
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kuramoto-Complex-Riccati Correspondence and Initial-Value Well-Posedness

Equivalence between the real-phase Kuramoto system, its unit-circle complex formulation, its
Koopman/Witt operators and Darboux eigenfunction algebra, and the associated non-autonomous
complex Riccati initial-value problems under standard Lean axioms.

## Main declarations
* `kuramotoComplexVec_torusPoint`, `phaseWittCoordOp_comp_torusPoint`,
  `phaseKoopmanGen_comp_torusPoint`: torus chain-rule identities.
* `isPhaseKoopmanEigenfunction_mul`, `isPhaseKoopmanEigenfunction_phaseMonomial_linearComb`,
  `eq_const_of_isPhaseKoopmanEigenfunction_zero`: Darboux eigenfunctions and conservation.
* `riccatiVec`, `koopmanSubsetGen`, `riccatiKoopmanGen`: Riccati field and subset generators.
* `norm_eq_one_of_kuramotoComplexVec`, `kuramotoPhase_to_complex_ivp`,
  `exists_kuramotoPhase_of_complex_ivp`, `exists_unique_kuramotoComplex_ivp`.
* `riccatiVec_unique_on_Icc`, `riccati_correspondence_nonautonomous`,
  `ModularKuramotoGraph.shifted_riccati_correspondence`, `riccati_no_correspondence_of_mismatch`.

## Source correspondence
* `arXiv:2607.02617v1`, Sec. I (`eq:kuramoto`-`eq:kooku`), Sec. III (`eq:generator_ric`), SI
  Sec. SI (`lem:correspondance_complexe_A`, `lem:correspondance_nonautonome`,
  `eq:zkurA`-`eq:pj_to_qj`), and SI Sec. SIII (`eq:kur_PmuSI`, `eq:kur_PI`, `eq:generator_ricSI`).
-/

public section
namespace Papers.arxiv_2607_02617
open Complex Matrix
open scoped ComplexConjugate NNReal

/-! ### Torus chain rule, Koopman generators, and Darboux eigenfunctions -/

theorem interactionMatrix_diag_re {V : Type*} (G : KuramotoGraph V) (j : V) :
    (interactionMatrix G j j).re = 0 := by simp
private lemma conj_mul_torusPoint {V : Type*} (θ : V → ℝ) (j : V) :
    conj (torusPoint θ j) * torusPoint θ j = 1 := by
  rw [conj_torusPoint, torusPoint_apply, ← Complex.exp_add]; simp
private lemma interactionMatrix_offDiag_torus_term {V : Type*} (G : KuramotoGraph V) (θ : V → ℝ)
    {j k : V} (hjk : j ≠ k) :
    interactionMatrix G j k * torusPoint θ k -
        conj (interactionMatrix G j k) * conj (torusPoint θ k) * torusPoint θ j ^ 2 =
      Complex.I * torusPoint θ j *
        ((G.weight j k * Real.sin (θ k - θ j - G.phaseLag j k) : ℝ) : ℂ) := by
  rw [interactionMatrix_offDiag G hjk, conj_torusPoint, torusPoint_apply, torusPoint_apply]
  set δ : ℝ := θ k - θ j - G.phaseLag j k
  have hexp₁ : Complex.exp (-Complex.I * (G.phaseLag j k : ℂ)) *
      Complex.exp (Complex.I * (θ k : ℂ)) =
      Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp ((δ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp [δ]; ring
  have hexp₂ : conj (Complex.exp (-Complex.I * (G.phaseLag j k : ℂ))) *
      Complex.exp (-Complex.I * (θ k : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ)) ^ 2 =
      Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]; simp only [map_mul, map_neg, conj_I, conj_ofReal, neg_neg, sq,
      Complex.ofReal_neg, ← Complex.exp_add]; congr 1; simp [δ]; ring
  have hsin : Complex.exp ((δ : ℂ) * Complex.I) - Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin δ : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast; simp; ring
  simp only [map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, Complex.ofReal_mul]
  linear_combination (1 / 2 : ℂ) * (G.weight j k : ℂ) * hexp₁ - (1 / 2 : ℂ) * (G.weight j k : ℂ) *
    hexp₂ + (1 / 2 : ℂ) * (G.weight j k : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) * hsin

/-- On `torusPoint θ`, the complex Kuramoto vector field equals `i z_j` times the phase field. -/
theorem kuramotoComplexVec_torusPoint {V : Type*} [Fintype V] (G : KuramotoGraph V) (θ : V → ℝ)
    (j : V) : kuramotoComplexVec (interactionMatrix G) (torusPoint θ) j =
      Complex.I * torusPoint θ j * (kuramotoPhaseVec G θ j : ℂ) := by
  classical
  rw [kuramotoComplexVec_apply, kuramotoOrderField_apply, kuramotoPhaseVec_apply]
  have hsum : (∑ k : V, interactionMatrix G j k * torusPoint θ k) -
      conj (∑ k : V, interactionMatrix G j k * torusPoint θ k) * torusPoint θ j ^ 2 =
      ∑ k : V, (interactionMatrix G j k * torusPoint θ k -
        conj (interactionMatrix G j k) * conj (torusPoint θ k) * torusPoint θ j ^ 2) := by
    simp only [map_sum, map_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_assoc]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hdiag : interactionMatrix G j j * torusPoint θ j -
      conj (interactionMatrix G j j) * conj (torusPoint θ j) * torusPoint θ j ^ 2 =
      Complex.I * torusPoint θ j * (G.natFreq j : ℂ) := by
    rw [interactionMatrix_diag]; simp only [map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]
    linear_combination
      (Complex.I * (G.natFreq j : ℂ) / 2 * torusPoint θ j) * conj_mul_torusPoint θ j
  have hoff : ∑ k ∈ Finset.univ.erase j, (interactionMatrix G j k * torusPoint θ k -
        conj (interactionMatrix G j k) * conj (torusPoint θ k) * torusPoint θ j ^ 2) =
      Complex.I * torusPoint θ j *
        ∑ k : V, ((G.weight j k * Real.sin (θ k - θ j - G.phaseLag j k) : ℝ) : ℂ) := by
    rw [← Finset.add_sum_erase _ (fun k ↦
      ((G.weight j k * Real.sin (θ k - θ j - G.phaseLag j k) : ℝ) : ℂ)) (Finset.mem_univ j)]
    simp only [G.diag_weight j, zero_mul, Complex.ofReal_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦
      interactionMatrix_offDiag_torus_term G θ (Finset.ne_of_mem_erase hk).symm
  rw [hdiag, hoff]; push_cast; ring

private lemma hasDerivAt_torus_coord {V : Type*} (θ : V → ℝ) (j : V) {f : (V → ℂ) → ℂ}
    (hf : DifferentiableAt ℂ (fun w : ℂ ↦ f (coordUpdate (torusPoint θ) j w)) (torusPoint θ j)) :
    HasDerivAt (fun s : ℝ ↦ (f ∘ torusPoint) (coordUpdate θ j s))
      (Complex.I * torusPoint θ j *
        deriv (fun w : ℂ ↦ f (coordUpdate (torusPoint θ) j w)) (torusPoint θ j)) (θ j) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I (θ j) := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ j)).const_mul Complex.I
  have hγ : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * torusPoint θ j) (θ j) := by simpa [torusPoint_apply, mul_comm] using hlin.cexp
  have hg₁ := hf.hasDerivAt; nth_rw 2 [torusPoint_apply θ j] at hg₁
  exact ((HasDerivAt.scomp (θ j) hg₁ hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun s ↦ by simp [Function.comp_apply, torusPoint_coordUpdate])).congr_deriv (by simp)
/-- Chain-rule identity between `phaseWittCoordOp` and `wittCoordOp` on `torusPoint θ`. -/
theorem phaseWittCoordOp_comp_torusPoint {V : Type*} (n : ℤ) (j : V) (f : (V → ℂ) → ℂ) (θ : V → ℝ)
    (hf : DifferentiableAt ℂ (fun w : ℂ ↦ f (coordUpdate (torusPoint θ) j w)) (torusPoint θ j)) :
    phaseWittCoordOp n j (f ∘ torusPoint) θ = wittCoordOp n j f (torusPoint θ) := by
  rw [phaseWittCoordOp_apply, wittCoordOp_apply, (hasDerivAt_torus_coord θ j hf).deriv]
  have hzpow : -Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ j : ℂ)) *
      (Complex.I * torusPoint θ j) = torusPoint θ j ^ (n + 1) := by
    rw [torusPoint_apply, ← Complex.exp_int_mul, show
      -Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ j : ℂ)) *
        (Complex.I * Complex.exp (Complex.I * (θ j : ℂ))) =
      (-Complex.I * Complex.I) * (Complex.exp (Complex.I * (n : ℂ) * (θ j : ℂ)) *
        Complex.exp (Complex.I * (θ j : ℂ))) by ring]
    simp only [neg_mul, I_mul_I, neg_neg, one_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [← mul_assoc, hzpow]

/-- Chain-rule identity between `phaseKoopmanGen` and `koopmanGen` on `torusPoint θ`. -/
theorem phaseKoopmanGen_comp_torusPoint {V : Type*} [Fintype V] (G : KuramotoGraph V)
    (f : (V → ℂ) → ℂ) (θ : V → ℝ) (hf : ∀ j : V,
      DifferentiableAt ℂ (fun w : ℂ ↦ f (coordUpdate (torusPoint θ) j w)) (torusPoint θ j)) :
    phaseKoopmanGen G (f ∘ torusPoint) θ = koopmanGen (interactionMatrix G) f (torusPoint θ) := by
  rw [phaseKoopmanGen_apply, koopmanGen_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hasDerivAt_torus_coord θ j (hf j)).deriv, wittCoordOp_apply, wittCoordOp_apply]
  have hvec := kuramotoComplexVec_torusPoint G θ j; rw [kuramotoComplexVec_apply] at hvec
  simp only [neg_add_cancel, zpow_zero]; rw [show (1 : ℤ) + 1 = 2 from rfl, zpow_two]
  linear_combination
    -deriv (fun w : ℂ ↦ f (coordUpdate (torusPoint θ) j w)) (torusPoint θ j) * hvec

/-- Product of two phase Koopman eigenfunctions has eigenvalue equal to the sum of eigenvalues. -/
theorem isPhaseKoopmanEigenfunction_mul {V : Type*} [Fintype V] (G : KuramotoGraph V)
    {ψ₁ ψ₂ : (V → ℝ) → ℂ} {lam₁ lam₂ : ℂ}
    (h₁ : IsPhaseKoopmanEigenfunction G ψ₁ lam₁) (h₂ : IsPhaseKoopmanEigenfunction G ψ₂ lam₂) :
    IsPhaseKoopmanEigenfunction G (ψ₁ * ψ₂) (lam₁ + lam₂) := by
  rw [isPhaseKoopmanEigenfunction_iff] at h₁ h₂ ⊢
  refine ⟨fun θ j ↦ (h₁.1 θ j).mul (h₂.1 θ j), fun θ ↦ ?_⟩
  have hderiv : ∀ j : V, deriv (fun s : ℝ ↦ (ψ₁ * ψ₂) (coordUpdate θ j s)) (θ j) =
      deriv (fun s : ℝ ↦ ψ₁ (coordUpdate θ j s)) (θ j) * ψ₂ θ +
        ψ₁ θ * deriv (fun s : ℝ ↦ ψ₂ (coordUpdate θ j s)) (θ j) := fun j ↦ by
    simpa [Pi.mul_apply, coordUpdate_self] using
      ((h₁.1 θ j).hasDerivAt.fun_mul (h₂.1 θ j).hasDerivAt).deriv
  have hsum : phaseKoopmanGen G (ψ₁ * ψ₂) θ =
      phaseKoopmanGen G ψ₁ θ * ψ₂ θ + ψ₁ θ * phaseKoopmanGen G ψ₂ θ := by
    simp_rw [phaseKoopmanGen_apply, hderiv, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, mul_left_comm (ψ₁ θ)]
  rw [hsum, h₁.2 θ, h₂.2 θ, Pi.mul_apply]; ring
private lemma hasDerivAt_phaseMonomial_coord {V : Type*} [Fintype V] (μ : V → ℝ) (θ : V → ℝ)
    (j : V) : HasDerivAt (fun s : ℝ ↦ phaseMonomial μ (coordUpdate θ j s))
      (Complex.I * (μ j : ℂ) * phaseMonomial μ θ) (θ j) := by
  classical
  have hsum : ∀ s : ℝ, (∑ k : V, (μ k : ℂ) * Complex.ofReal (coordUpdate θ j s k)) =
      (μ j : ℂ) * (s : ℂ) + ∑ k ∈ Finset.univ.erase j, (μ k : ℂ) * (θ k : ℂ) := fun s ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), coordUpdate_same]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
      rw [coordUpdate_ne _ _ (Finset.ne_of_mem_erase hk)])
  have h1 : HasDerivAt (fun s : ℝ ↦ (μ j : ℂ) * (s : ℂ)) (μ j : ℂ) (θ j) := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ j)).const_mul (μ j : ℂ)
  have hexp := ((h1.add_const (∑ k ∈ Finset.univ.erase j, (μ k : ℂ) * (θ k : ℂ))).const_mul
    Complex.I).cexp
  exact (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp [phaseMonomial_apply, hsum s])).congr_deriv (by simp [phaseMonomial_apply]; ring)
/-- Action of `phaseKoopmanGen G` on any phase monomial `phaseMonomial μ`. -/
theorem phaseKoopmanGen_phaseMonomial {V : Type*} [Fintype V] (G : KuramotoGraph V) (μ : V → ℝ)
    (θ : V → ℝ) : phaseKoopmanGen G (phaseMonomial μ) θ =
      (Complex.I * ∑ j : V, (μ j : ℂ) * (kuramotoPhaseVec G θ j : ℂ)) * phaseMonomial μ θ := by
  rw [phaseKoopmanGen_apply]; simp_rw [(hasDerivAt_phaseMonomial_coord μ θ _).deriv]
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Principal-branch power identity for `phaseMonomial` when phase sums lie in `(-pi, pi]`. -/
theorem phaseMonomial_cpow_mul_cpow {V : Type*} [Fintype V] (μ₁ μ₂ : V → ℝ) (a b : ℝ) (θ : V → ℝ)
    (h₁ : (∑ j : V, μ₁ j * θ j) ∈ Set.Ioc (-Real.pi) Real.pi)
    (h₂ : (∑ j : V, μ₂ j * θ j) ∈ Set.Ioc (-Real.pi) Real.pi) :
    phaseMonomial μ₁ θ ^ (a : ℂ) * phaseMonomial μ₂ θ ^ (b : ℂ) =
      phaseMonomial (a • μ₁ + b • μ₂) θ := by
  have hlog : ∀ (μ : V → ℝ), (∑ j : V, μ j * θ j) ∈ Set.Ioc (-Real.pi) Real.pi → ∀ r : ℝ,
      phaseMonomial μ θ ^ (r : ℂ) =
        Complex.exp (Complex.I * (r : ℂ) * ∑ j : V, (μ j : ℂ) * (θ j : ℂ)) := fun μ hμ r ↦ by
    rw [phaseMonomial_apply, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      show Complex.I * ∑ j : V, (μ j : ℂ) * (θ j : ℂ) =
        ((∑ j : V, μ j * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.log_exp (by simpa using hμ.1) (by simpa using hμ.2)]; congr 1; push_cast; ring
  rw [hlog μ₁ h₁ a, hlog μ₂ h₂ b, ← Complex.exp_add, phaseMonomial_apply]; congr 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
/-- Real linear combinations of monomial Koopman eigenfunction exponents yield eigenfunctions. -/
theorem isPhaseKoopmanEigenfunction_phaseMonomial_linearComb {V : Type*} [Fintype V]
    (G : KuramotoGraph V) {μ₁ μ₂ : V → ℝ} {lam₁ lam₂ : ℂ} (a b : ℝ)
    (h₁ : IsPhaseKoopmanEigenfunction G (phaseMonomial μ₁) lam₁)
    (h₂ : IsPhaseKoopmanEigenfunction G (phaseMonomial μ₂) lam₂) :
    IsPhaseKoopmanEigenfunction G (phaseMonomial (a • μ₁ + b • μ₂))
      ((a : ℂ) * lam₁ + (b : ℂ) * lam₂) := by
  rw [isPhaseKoopmanEigenfunction_iff] at h₁ h₂ ⊢
  refine ⟨fun θ j ↦ (hasDerivAt_phaseMonomial_coord (a • μ₁ + b • μ₂) θ j).differentiableAt, ?_⟩
  intro θ
  have heq₁ := mul_right_cancel₀ (phaseMonomial_ne_zero μ₁ θ)
    (by simpa only [phaseKoopmanGen_phaseMonomial] using h₁.2 θ)
  have heq₂ := mul_right_cancel₀ (phaseMonomial_ne_zero μ₂ θ)
    (by simpa only [phaseKoopmanGen_phaseMonomial] using h₂.2 θ)
  rw [phaseKoopmanGen_phaseMonomial]; congr 1; rw [← heq₁, ← heq₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
/-- Orthogonal real exponent combinations with `a * lam₁ + b * lam₂ = 0` give eigenvalue `0`. -/
theorem isPhaseKoopmanEigenfunction_phaseMonomial_zero_of_ortho {V : Type*} [Fintype V]
    (G : KuramotoGraph V) {μ₁ μ₂ : V → ℝ} {lam₁ lam₂ : ℂ} {a b : ℝ}
    (h₁ : IsPhaseKoopmanEigenfunction G (phaseMonomial μ₁) lam₁)
    (h₂ : IsPhaseKoopmanEigenfunction G (phaseMonomial μ₂) lam₂)
    (hortho : (a : ℂ) * lam₁ + (b : ℂ) * lam₂ = 0) :
    IsPhaseKoopmanEigenfunction G (phaseMonomial (a • μ₁ + b • μ₂)) 0 := by
  simpa [hortho] using isPhaseKoopmanEigenfunction_phaseMonomial_linearComb G a b h₁ h₂
private lemma hasDerivWithinAt_pi_iff {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → V → E} {f' : V → E} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔ ∀ j : V, HasDerivWithinAt (fun u ↦ f u j) (f' j) s t := by
  simp_rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hasFDerivWithinAt_pi]
  rw [show (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' j)) =
    ContinuousLinearMap.toSpanSingleton ℝ f' by ext; rfl]
/-- Multivariable Koopman chain rule along any Kuramoto phase trajectory. -/
theorem hasDerivWithinAt_comp_kuramotoPhaseTraj {V : Type*} [Fintype V] (G : KuramotoGraph V)
    {ψ : (V → ℝ) → ℂ} {θ : ℝ → V → ℝ} {s : Set ℝ} {t : ℝ} (hψ : DifferentiableAt ℝ ψ (θ t))
    (hθ : ∀ j : V, HasDerivWithinAt (fun u ↦ θ u j) (kuramotoPhaseVec G (θ t) j) s t) :
    HasDerivWithinAt (fun u ↦ ψ (θ u)) (phaseKoopmanGen G ψ (θ t)) s t := by
  classical
  refine (hψ.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi_iff.mpr hθ)).congr_deriv ?_
  have hcoord : ∀ j : V, deriv (fun r : ℝ ↦ ψ (coordUpdate (θ t) j r)) (θ t j) =
      (fderiv ℝ ψ (θ t)) (Pi.single j 1) := fun j ↦ by
    have hlin := ((ContinuousLinearMap.single ℝ (fun _ : V ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
      (θ t j) ((hasDerivAt_id (θ t j)).sub_const (θ t j))).const_add (θ t)
    have hupd : HasDerivAt (fun r : ℝ ↦ coordUpdate (θ t) j r) (Pi.single j 1) (θ t j) :=
      hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [coordUpdate_ne _ _ hij, Pi.single_eq_of_ne hij])
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ (θ t)) (coordUpdate (θ t) j (θ t j)) := by
      rw [coordUpdate_self]; exact hψ.hasFDerivAt
    exact (h1.comp_hasDerivAt (θ t j) hupd).deriv
  have hvec : kuramotoPhaseVec G (θ t) = ∑ j : V, kuramotoPhaseVec G (θ t) j • Pi.single j 1 := by
    ext i; simp [Pi.single_apply]
  rw [phaseKoopmanGen_apply]; conv_lhs => rw [hvec]
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hcoord j, Complex.real_smul]
private lemma eqOn_const_of_hasDerivWithinAt_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hg : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt g 0 (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, g t = g 0 := by
  have hU : UniqueDiffOn ℝ (Set.Icc (-a) a) := uniqueDiffOn_Icc (by linarith : -a < a)
  exact fun t ht ↦ (convex_Icc (-a) a).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hg s hs).differentiableWithinAt)
    (fun s hs ↦ by rw [(hg s hs).hasFDerivWithinAt.fderivWithin (hU s hs)]; ext; simp)
    ht ⟨by linarith, by linarith⟩
/-- Exponential evolution `ψ(θ(t)) = ψ(θ(0)) * exp(lam * t)` for a phase Koopman eigenfunction. -/
theorem eq_mul_exp_of_isPhaseKoopmanEigenfunction {V : Type*} [Fintype V] (G : KuramotoGraph V)
    {ψ : (V → ℝ) → ℂ} {lam : ℂ} {θ : ℝ → V → ℝ} {a : ℝ} (ha : 0 < a)
    (hψ_eig : IsPhaseKoopmanEigenfunction G ψ lam)
    (hψ_diff : ∀ t ∈ Set.Icc (-a) a, DifferentiableAt ℝ ψ (θ t))
    (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun u ↦ θ u j) (kuramotoPhaseVec G (θ t) j) (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, ψ (θ t) = ψ (θ 0) * Complex.exp (lam * (t : ℂ)) := by
  rw [isPhaseKoopmanEigenfunction_iff] at hψ_eig
  have hg : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt
      (fun u : ℝ ↦ ψ (θ u) * Complex.exp (-lam * (u : ℂ))) 0 (Set.Icc (-a) a) t := fun t ht ↦ by
    have h₁ := hasDerivWithinAt_comp_kuramotoPhaseTraj G (hψ_diff t ht) (hθ t ht)
    rw [hψ_eig.2 (θ t)] at h₁
    have hlin : HasDerivAt (fun u : ℝ ↦ -lam * (u : ℂ)) (-lam) t := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-lam)
    have h₂ : HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (-lam * (u : ℂ)))
        (-lam * Complex.exp (-lam * (t : ℂ))) (Set.Icc (-a) a) t := by
      simpa [mul_comm] using hlin.cexp.hasDerivWithinAt
    exact (h₁.fun_mul h₂).congr_deriv (by ring)
  intro t ht; have hconst := eqOn_const_of_hasDerivWithinAt_zero ha hg t ht
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add]; simp
/-- Any differentiable null-eigenvalue phase Koopman eigenfunction is conserved on `[-a, a]`. -/
theorem eq_const_of_isPhaseKoopmanEigenfunction_zero {V : Type*} [Fintype V] (G : KuramotoGraph V)
    {ψ : (V → ℝ) → ℂ} {θ : ℝ → V → ℝ} {a : ℝ} (ha : 0 < a)
    (hψ_eig : IsPhaseKoopmanEigenfunction G ψ 0)
    (hψ_diff : ∀ t ∈ Set.Icc (-a) a, DifferentiableAt ℝ ψ (θ t))
    (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun u ↦ θ u j) (kuramotoPhaseVec G (θ t) j) (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, ψ (θ t) = ψ (θ 0) :=
  fun t ht ↦ by simpa using eq_mul_exp_of_isPhaseKoopmanEigenfunction G ha hψ_eig hψ_diff hθ t ht
private lemma differentiable_phaseMonomial {V : Type*} [Fintype V] (μ : V → ℝ) :
    Differentiable ℝ (phaseMonomial μ) := by
  rw [phaseMonomial_def]; exact fun θ ↦ (Differentiable.const_mul
    (Differentiable.fun_sum fun j _ ↦ Differentiable.const_mul
      (Complex.ofRealCLM.differentiable.comp (differentiable_apply j)) _) _ θ).cexp
/-- Conservation of any null-eigenvalue monomial eigenfunction along phase trajectories. -/
theorem phaseMonomial_eq_const_of_eigenfunction_zero {V : Type*} [Fintype V] (G : KuramotoGraph V)
    {μ : V → ℝ} {θ : ℝ → V → ℝ} {a : ℝ} (ha : 0 < a)
    (hμ : IsPhaseKoopmanEigenfunction G (phaseMonomial μ) 0)
    (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun u ↦ θ u j) (kuramotoPhaseVec G (θ t) j) (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, phaseMonomial μ (θ t) = phaseMonomial μ (θ 0) :=
  eq_const_of_isPhaseKoopmanEigenfunction_zero G ha hμ
    (fun t _ ↦ differentiable_phaseMonomial μ (θ t)) hθ

/-! ### Non-autonomous Riccati vector field, disk/circle trapping, and ODE uniqueness -/

/-- Non-autonomous complex Riccati vector field `q(t) + i * Omega * u - conj(q(t)) * u^2`. -/
noncomputable def riccatiVec (q : ℝ → ℂ) (Ω t : ℝ) (u : ℂ) : ℂ :=
  q t + Complex.I * (Ω : ℂ) * u - conj (q t) * u ^ 2
theorem riccatiVec_def (q : ℝ → ℂ) (Ω : ℝ) :
    riccatiVec q Ω = fun t u ↦ q t + Complex.I * (Ω : ℂ) * u - conj (q t) * u ^ 2 := by rfl
@[simp] theorem riccatiVec_apply (q : ℝ → ℂ) (Ω t : ℝ) (u : ℂ) :
    riccatiVec q Ω t u = q t + Complex.I * (Ω : ℂ) * u - conj (q t) * u ^ 2 := by rfl
theorem riccatiVec_zero_freq (q : ℝ → ℂ) (t : ℝ) (u : ℂ) :
    riccatiVec q 0 t u = q t - conj (q t) * u ^ 2 := by simp
private lemma hasDerivWithinAt_integral_Icc {g : ℝ → ℝ} {a t : ℝ} (ha : 0 < a)
    (hg : ContinuousOn g (Set.Icc (-a) a)) (ht : t ∈ Set.Icc (-a) a) :
    HasDerivWithinAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Set.Icc (-a) a) t := by
  have hle : -a ≤ a := by linarith
  let gExt : ℝ → ℝ := fun s ↦ g (Set.projIcc (-a) a hle s)
  have hgExt : Continuous gExt := hg.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc (-a) a hle s).2
  have hd : HasDerivWithinAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, gExt s) (gExt t)
      (Set.Icc (-a) a) t := (hgExt.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have heq : ∀ u ∈ Set.Icc (-a) a, (∫ s in (0 : ℝ)..u, gExt s) = ∫ s in (0 : ℝ)..u, g s :=
    fun u hu ↦ intervalIntegral.integral_congr fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc (-a) a := by
        rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp [gExt, Set.projIcc_of_mem hle hs_mem]
  have hgt : gExt t = g t := by simp [gExt, Set.projIcc_of_mem hle ht]
  rw [← hgt]; exact hd.congr (fun u hu ↦ (heq u hu).symm) (heq t ht).symm
private lemma hasDerivWithinAt_norm_sq {u : ℝ → ℂ} {u' : ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r : ℝ ↦ ‖u r‖ ^ 2) (2 * (u' * conj (u t)).re) s t := by
  have hsq := ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hu).mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hu)).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hu).mul
    (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hu))
  have heq : ∀ r : ℝ, ‖u r‖ ^ 2 = (u r).re * (u r).re + (u r).im * (u r).im :=
    fun r ↦ by rw [Complex.sq_norm, Complex.normSq_apply]
  exact (hsq.congr (fun r _ ↦ heq r) (heq t)).congr_deriv (by simp [Complex.mul_re]; ring)
private lemma one_sub_norm_sq_of_riccatiVec {q : ℝ → ℂ} {Ω a : ℝ} {u : ℝ → ℂ} (ha : 0 < a)
    (hq : ContinuousOn q (Set.Icc (-a) a))
    (hu : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt u (riccatiVec q Ω t (u t)) (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, 1 - ‖u t‖ ^ 2 =
      (1 - ‖u 0‖ ^ 2) * Real.exp (-∫ s in (0 : ℝ)..t, 2 * (q s * conj (u s)).re) := by
  have hu_cont : ContinuousOn u (Set.Icc (-a) a) := fun t ht ↦ (hu t ht).continuousWithinAt
  let g : ℝ → ℝ := fun s ↦ 2 * (q s * conj (u s)).re
  have hg_cont : ContinuousOn g (Set.Icc (-a) a) := by fun_prop
  have hprod : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt
      (fun r : ℝ ↦ (1 - ‖u r‖ ^ 2) * Real.exp (∫ s in (0 : ℝ)..r, g s)) 0 (Set.Icc (-a) a) t := by
    intro t ht
    have hre : (riccatiVec q Ω t (u t) * conj (u t)).re =
        (q t * conj (u t)).re * (1 - ‖u t‖ ^ 2) := by
      rw [riccatiVec_apply, Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, sq]; ring
    have hy : HasDerivWithinAt (fun r : ℝ ↦ 1 - ‖u r‖ ^ 2) (-g t * (1 - ‖u t‖ ^ 2))
        (Set.Icc (-a) a) t := ((hasDerivWithinAt_norm_sq (hu t ht)).const_sub 1).congr_deriv
      (by rw [hre]; dsimp only [g]; ring)
    exact (hy.fun_mul (hasDerivWithinAt_integral_Icc ha hg_cont ht).exp).congr_deriv (by ring)
  intro t ht; have hconst := eqOn_const_of_hasDerivWithinAt_zero ha hprod t ht
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
/-- Unit-circle invariance for any solution `u` of `riccatiVec q Ω` with `‖u 0‖ = 1`. -/
theorem norm_eq_one_of_riccatiVec {q : ℝ → ℂ} {Ω a : ℝ} {u : ℝ → ℂ} (ha : 0 < a)
    (hq : ContinuousOn q (Set.Icc (-a) a))
    (hu : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt u (riccatiVec q Ω t (u t)) (Set.Icc (-a) a) t)
    (hu0 : ‖u 0‖ = 1) : ∀ t ∈ Set.Icc (-a) a, ‖u t‖ = 1 := fun t ht ↦ by
  have hid := one_sub_norm_sq_of_riccatiVec ha hq hu t ht
  rw [hu0, one_pow, sub_self, zero_mul] at hid; nlinarith [norm_nonneg (u t)]
/-- Open-unit-disk invariance for any solution `u` of `riccatiVec q Ω` with `‖u 0‖ < 1`. -/
theorem norm_lt_one_of_riccatiVec {q : ℝ → ℂ} {Ω a : ℝ} {u : ℝ → ℂ} (ha : 0 < a)
    (hq : ContinuousOn q (Set.Icc (-a) a))
    (hu : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt u (riccatiVec q Ω t (u t)) (Set.Icc (-a) a) t)
    (hu0 : ‖u 0‖ < 1) : ∀ t ∈ Set.Icc (-a) a, ‖u t‖ < 1 := fun t ht ↦ by
  have hid := one_sub_norm_sq_of_riccatiVec ha hq hu t ht
  have hpos : 0 < 1 - ‖u t‖ ^ 2 := by
    rw [hid]; exact mul_pos (by nlinarith [norm_nonneg (u 0)]) (Real.exp_pos _)
  nlinarith [norm_nonneg (u t)]
private lemma ode_unique_nonneg_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {f g : ℝ → E} {s : Set E} {K : ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hv : ∀ t ∈ Set.Icc (-a) a, LipschitzOnWith K (v t) s)
    (hf : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt f (v t (f t)) (Set.Icc (-a) a) t)
    (hfs : ∀ t ∈ Set.Icc (-a) a, f t ∈ s)
    (hg : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt g (v t (g t)) (Set.Icc (-a) a) t)
    (hgs : ∀ t ∈ Set.Icc (-a) a, g t ∈ s) (h0 : f 0 = g 0) :
    ∀ t ∈ Set.Icc 0 a, f t = g t := fun t ht ↦ dist_le_zero.mp <| by
  have hf_c : ContinuousOn f (Set.Icc (-a) a) := fun r hr ↦ (hf r hr).continuousWithinAt
  have hg_c : ContinuousOn g (Set.Icc (-a) a) := fun r hr ↦ (hg r hr).continuousWithinAt
  simpa using dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ s) (δ := 0)
    (fun r hr ↦ hv r ⟨by linarith [hr.1], hr.2.le⟩)
    (hf_c.mono fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩)
    (fun r hr ↦ ((hf r ⟨by linarith [hr.1], hr.2.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hr.1]) hr.2)).hasDerivWithinAt)
    (fun r hr ↦ hfs r ⟨by linarith [hr.1], hr.2.le⟩)
    (hg_c.mono fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩)
    (fun r hr ↦ ((hg r ⟨by linarith [hr.1], hr.2.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hr.1]) hr.2)).hasDerivWithinAt)
    (fun r hr ↦ hgs r ⟨by linarith [hr.1], hr.2.le⟩) (by simp [h0]) t ht
private lemma ode_unique_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {f g : ℝ → E} {s : Set E} {K : ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hv : ∀ t ∈ Set.Icc (-a) a, LipschitzOnWith K (v t) s)
    (hf : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt f (v t (f t)) (Set.Icc (-a) a) t)
    (hfs : ∀ t ∈ Set.Icc (-a) a, f t ∈ s)
    (hg : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt g (v t (g t)) (Set.Icc (-a) a) t)
    (hgs : ∀ t ∈ Set.Icc (-a) a, g t ∈ s) (h0 : f 0 = g 0) :
    Set.EqOn f g (Set.Icc (-a) a) := fun t ht ↦ by
  by_cases ht0 : 0 ≤ t
  · exact ode_unique_nonneg_of_Icc ha hv hf hfs hg hgs h0 t ⟨ht0, ht.2⟩
  · have hm : Set.MapsTo Neg.neg (Set.Icc (-a) a) (Set.Icc (-a) a) :=
      fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hrev : ∀ {h : ℝ → E},
        (∀ r ∈ Set.Icc (-a) a, HasDerivWithinAt h (v r (h r)) (Set.Icc (-a) a) r) →
        ∀ r ∈ Set.Icc (-a) a,
          HasDerivWithinAt (h ∘ Neg.neg) (-v (-r) (h (-r))) (Set.Icc (-a) a) r := fun hh r hr ↦ by
      simpa using (hh (-r) (hm hr)).scomp r (hasDerivAt_neg r).hasDerivWithinAt hm
    have hvRev : ∀ r ∈ Set.Icc (-a) a, LipschitzOnWith K (fun x ↦ -v (-r) x) s := fun r hr ↦
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        simpa [dist_neg_neg] using (hv (-r) (hm hr)).dist_le_mul x hx y hy
    simpa using ode_unique_nonneg_of_Icc ha hvRev (hrev hf) (fun r hr ↦ hfs (-r) (hm hr))
      (hrev hg) (fun r hr ↦ hgs (-r) (hm hr)) (by simp [h0]) (-t)
      ⟨by linarith, by linarith [ht.1]⟩

/-! ### Kuramoto phase/complex IVP equivalence and local well-posedness -/

/-- Unit-circle trapping for any solution `z` of the complex Kuramoto ODE on `[-a, a]`. -/
theorem norm_eq_one_of_kuramotoComplexVec {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    {z : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ z s j) (kuramotoComplexVec A (z t) j) (Set.Icc (-a) a) t)
    (hz0 : ∀ j : V, ‖z 0 j‖ = 1) : ∀ t ∈ Set.Icc (-a) a, ∀ j : V, ‖z t j‖ = 1 := by
  have hz_cont : ContinuousOn z (Set.Icc (-a) a) :=
    continuousOn_pi.mpr fun k t ht ↦ (hz t ht k).continuousWithinAt
  intro t ht j
  have hqj : ContinuousOn (fun s ↦ kuramotoOrderField A (z s) j) (Set.Icc (-a) a) := by
    simp only [kuramotoOrderField_apply]; fun_prop
  exact norm_eq_one_of_riccatiVec (Ω := 0) ha hqj
    (fun s hs ↦ by simpa [kuramotoComplexVec_apply] using hz s hs j) (hz0 j) t ht

/-- Forward Kuramoto IVP correspondence: `torusPoint ∘ θ` solves the complex Kuramoto IVP. -/
theorem kuramotoPhase_to_complex_ivp {V : Type*} [Fintype V] (G : KuramotoGraph V)
    {ϑ : V → ℝ} {θ : ℝ → V → ℝ} {a : ℝ} (h0 : θ 0 = ϑ)
    (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ θ s j) (kuramotoPhaseVec G (θ t) j) (Set.Icc (-a) a) t) :
    torusPoint (θ 0) = torusPoint ϑ ∧ ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ torusPoint (θ s) j)
        (kuramotoComplexVec (interactionMatrix G) (torusPoint (θ t)) j) (Set.Icc (-a) a) t := by
  refine ⟨by rw [h0], fun t ht j ↦ ?_⟩
  have hlin := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hθ t ht j)).const_mul
    Complex.I
  rw [kuramotoComplexVec_torusPoint]; simp_rw [torusPoint_apply]
  exact hlin.cexp.congr_deriv (by simp; ring)

/-- Converse Kuramoto IVP correspondence: every complex solution starting on `torusPoint ϑ` lifts
to a real-phase Kuramoto trajectory on `[-a, a]`. -/
theorem exists_kuramotoPhase_of_complex_ivp {V : Type*} [Fintype V] (G : KuramotoGraph V)
    {ϑ : V → ℝ} {z : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a) (hz0 : z 0 = torusPoint ϑ)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V, HasDerivWithinAt (fun s ↦ z s j)
      (kuramotoComplexVec (interactionMatrix G) (z t) j) (Set.Icc (-a) a) t) :
    ∃ θ : ℝ → V → ℝ, θ 0 = ϑ ∧ (∀ t ∈ Set.Icc (-a) a, torusPoint (θ t) = z t) ∧
      ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
        HasDerivWithinAt (fun s ↦ θ s j) (kuramotoPhaseVec G (θ t) j) (Set.Icc (-a) a) t := by
  have hz_norm := norm_eq_one_of_kuramotoComplexVec (interactionMatrix G) ha hz fun j ↦ by
    rw [hz0]; exact norm_torusPoint ϑ j
  have hz_cont : ContinuousOn z (Set.Icc (-a) a) :=
    continuousOn_pi.mpr fun k t ht ↦ (hz t ht k).continuousWithinAt
  let v : V → ℝ → ℝ := fun j s ↦
    2 * (kuramotoOrderField (interactionMatrix G) (z s) j * conj (z s j)).im
  have hv_cont : ∀ j : V, ContinuousOn (v j) (Set.Icc (-a) a) := fun j ↦ by
    simp only [v, kuramotoOrderField_apply]; fun_prop
  let θ : ℝ → V → ℝ := fun t j ↦ ϑ j + ∫ s in (0 : ℝ)..t, v j s
  have hθ0 : θ 0 = ϑ := by ext j; simp [θ]
  have hθ_v : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ θ s j) (v j t) (Set.Icc (-a) a) t := fun t ht j ↦ by
    simpa [θ] using (hasDerivWithinAt_integral_Icc ha (hv_cont j) ht).const_add (ϑ j)
  have hvec_im : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      kuramotoComplexVec (interactionMatrix G) (z t) j = Complex.I * z t j * (v j t : ℂ) := by
    intro t ht j; have hw : (z t j).re * (z t j).re + (z t j).im * (z t j).im = 1 := by
      have h2 : ‖z t j‖ ^ 2 = 1 := by rw [hz_norm t ht j, one_pow]
      rwa [Complex.sq_norm, Complex.normSq_apply] at h2
    rw [kuramotoComplexVec_apply]; apply Complex.ext <;>
      simp only [v, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, sq]
    · linear_combination -(kuramotoOrderField (interactionMatrix G) (z t) j).re * hw
    · linear_combination -(kuramotoOrderField (interactionMatrix G) (z t) j).im * hw
  have htorus : ∀ t ∈ Set.Icc (-a) a, torusPoint (θ t) = z t := fun t ht ↦ by
    ext j; have hprod : ∀ s ∈ Set.Icc (-a) a, HasDerivWithinAt
        (fun r ↦ z r j * Complex.exp (-Complex.I * (θ r j : ℂ))) 0 (Set.Icc (-a) a) s := by
      intro s hs
      have hlin := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s
        (hθ_v s hs j)).const_mul (-Complex.I)
      exact (((hz s hs j).congr_deriv (hvec_im s hs j)).fun_mul hlin.cexp).congr_deriv
        (by simp; ring)
    have hc := eqOn_const_of_hasDerivWithinAt_zero ha hprod t ht
    rw [hθ0, hz0, torusPoint_apply, ← Complex.exp_add] at hc
    have hc1 : z t j * Complex.exp (-Complex.I * (θ t j : ℂ)) = 1 := by simpa using hc
    rw [torusPoint_apply, ← one_mul (Complex.exp (Complex.I * (θ t j : ℂ))), ← hc1,
      mul_assoc, ← Complex.exp_add]; simp
  refine ⟨θ, hθ0, htorus, fun t ht j ↦ ?_⟩
  have h1 := hvec_im t ht j; rw [← htorus t ht, kuramotoComplexVec_torusPoint] at h1
  have hnz : Complex.I * torusPoint (θ t) j ≠ 0 := by
    rw [torusPoint_apply]; exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  rw [← Complex.ofReal_injective (mul_left_cancel₀ hnz h1.symm)]; exact hθ_v t ht j

private lemma contDiff_kuramotoComplexVec {V : Type*} [Fintype V] (A : Matrix V V ℂ) :
    ContDiff ℝ 1 (kuramotoComplexVec A) := by
  rw [kuramotoComplexVec_def]; simp only [kuramotoOrderField_apply, ← Complex.conjCLE_apply]
  fun_prop
/-- Uniqueness on `[-a, a]` for solutions of the complex Kuramoto IVP sharing `z 0`. -/
theorem kuramotoComplex_unique_on_Icc {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    {z z' : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ z s j) (kuramotoComplexVec A (z t) j) (Set.Icc (-a) a) t)
    (hz' : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ z' s j) (kuramotoComplexVec A (z' t) j) (Set.Icc (-a) a) t)
    (h0 : z 0 = z' 0) : Set.EqOn z z' (Set.Icc (-a) a) := by
  have hz_pi := fun t ht ↦ hasDerivWithinAt_pi_iff.mpr (hz t ht)
  have hz'_pi := fun t ht ↦ hasDerivWithinAt_pi_iff.mpr (hz' t ht)
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn fun t ht ↦
      (hz_pi t ht).continuousWithinAt).union (isCompact_Icc.image_of_continuousOn fun t ht ↦
      (hz'_pi t ht).continuousWithinAt)).isBounded.subset_closedBall (0 : V → ℂ)
  have hcd := contDiff_kuramotoComplexVec A
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : V → ℂ) R).bddAbove_image
    ((hcd.continuous_fderiv one_ne_zero).nnNorm.continuousOn)
  have hlip : LipschitzOnWith K (kuramotoComplexVec A) (Metric.closedBall 0 R) :=
    (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hcd.differentiable one_ne_zero x) fun x hx ↦ hK ⟨x, hx, rfl⟩
  exact ode_unique_on_Icc ha (fun _ _ ↦ hlip)
    hz_pi (fun t ht ↦ hR (Or.inl ⟨t, ht, rfl⟩)) hz'_pi (fun t ht ↦ hR (Or.inr ⟨t, ht, rfl⟩)) h0

/-- Local existence and uniqueness on `[-a, a]` (`a > 0`) for the complex Kuramoto IVP. -/
theorem exists_unique_kuramotoComplex_ivp {V : Type*} [Fintype V] (G : KuramotoGraph V)
    (ϑ : V → ℝ) : ∃ a > 0, ∃ z : ℝ → V → ℂ, z 0 = torusPoint ϑ ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ j : V, HasDerivWithinAt (fun s ↦ z s j)
        (kuramotoComplexVec (interactionMatrix G) (z t) j) (Set.Icc (-a) a) t) ∧
      ∀ z' : ℝ → V → ℂ, z' 0 = torusPoint ϑ → (∀ t ∈ Set.Icc (-a) a, ∀ j : V,
        HasDerivWithinAt (fun s ↦ z' s j)
          (kuramotoComplexVec (interactionMatrix G) (z' t) j) (Set.Icc (-a) a) t) →
        Set.EqOn z' z (Set.Icc (-a) a) := by
  obtain ⟨a, ha, _, r, _, _, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one
    (x₀ := torusPoint ϑ) (contDiff_kuramotoComplexVec (interactionMatrix G)).contDiffAt
  obtain ⟨z, hz0, hz_pi⟩ := (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  simp only [zero_sub, zero_add] at hz_pi
  have hz_coord := fun t ht ↦ hasDerivWithinAt_pi_iff.mp (hz_pi t ht)
  exact ⟨a, ha, z, hz0, hz_coord, fun z' hz'0 hz' ↦
    kuramotoComplex_unique_on_Icc (interactionMatrix G) ha hz' hz_coord (hz'0.trans hz0.symm)⟩

/-! ### Non-autonomous Riccati uniqueness, correspondence, and shifted motif alignment -/

/-- Uniqueness on `[-a, a]` (`a > 0`) for solutions of `u' = riccatiVec q Ω t u`. -/
theorem riccatiVec_unique_on_Icc {q : ℝ → ℂ} {Ω a : ℝ} {u v : ℝ → ℂ}
    (ha : 0 < a) (hq : ContinuousOn q (Set.Icc (-a) a))
    (hu : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt u (riccatiVec q Ω t (u t)) (Set.Icc (-a) a) t)
    (hv : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt v (riccatiVec q Ω t (v t)) (Set.Icc (-a) a) t)
    (h0 : u 0 = v 0) : Set.EqOn u v (Set.Icc (-a) a) := by
  obtain ⟨Q, hQ⟩ := (isCompact_Icc.image_of_continuousOn hq).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn fun t ht ↦ (hu t ht).continuousWithinAt)
    |>.union (isCompact_Icc.image_of_continuousOn fun t ht ↦
      (hv t ht).continuousWithinAt)).isBounded.subset_closedBall (0 : ℂ)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, by linarith⟩
  have hQ0 : 0 ≤ Q := (norm_nonneg (q 0)).trans (by simpa using hQ ⟨0, h0_mem, rfl⟩)
  have hR0 : 0 ≤ R := (norm_nonneg (u 0)).trans (by simpa using hR (Or.inl ⟨0, h0_mem, rfl⟩))
  let K : ℝ≥0 := ⟨|Ω| + 2 * Q * R, by positivity⟩
  have hlip : ∀ t ∈ Set.Icc (-a) a,
      LipschitzOnWith K (riccatiVec q Ω t) (Metric.closedBall (0 : ℂ) R) := fun t ht ↦ by
    have hqt : ‖q t‖ ≤ Q := by simpa using hQ ⟨t, ht, rfl⟩
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show riccatiVec q Ω t w₁ - riccatiVec q Ω t w₂ =
      (Complex.I * (Ω : ℂ) - conj (q t) * (w₁ + w₂)) * (w₁ - w₂) by
      simp only [riccatiVec_apply]; ring, norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans <| by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj]
      change _ ≤ |Ω| + 2 * Q * R
      nlinarith [norm_add_le w₁ w₂, (by simpa using hw₁ : ‖w₁‖ ≤ R),
        (by simpa using hw₂ : ‖w₂‖ ≤ R), norm_nonneg (w₁ + w₂), norm_nonneg (q t)])
      (norm_nonneg _)
  exact ode_unique_on_Icc ha hlip
    hu (fun t ht ↦ hR (Or.inl ⟨t, ht, rfl⟩)) hv (fun t ht ↦ hR (Or.inr ⟨t, ht, rfl⟩)) h0
/-- Non-autonomous Riccati trajectory correspondence when `q_j(t) = kuramotoOrderField A (z t) j`
and `u 0 = torusPoint ϑ j`. -/
theorem riccati_correspondence_nonautonomous {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    {ϑ : V → ℝ} {z : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a) (hz0 : z 0 = torusPoint ϑ)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ z s j) (kuramotoComplexVec A (z t) j) (Set.Icc (-a) a) t)
    (j : V) {u : ℝ → ℂ} (hu0 : u 0 = torusPoint ϑ j)
    (hu : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt u
      (riccatiVec (fun s ↦ kuramotoOrderField A (z s) j) 0 t (u t)) (Set.Icc (-a) a) t) :
    Set.EqOn u (fun t ↦ z t j) (Set.Icc (-a) a) := by
  have hz_cont : ContinuousOn z (Set.Icc (-a) a) :=
    continuousOn_pi.mpr fun k t ht ↦ (hz t ht k).continuousWithinAt
  have hqj : ContinuousOn (fun s ↦ kuramotoOrderField A (z s) j) (Set.Icc (-a) a) := by
    simp only [kuramotoOrderField_apply]; fun_prop
  exact riccatiVec_unique_on_Icc ha hqj hu
    (fun t ht ↦ by simpa [kuramotoComplexVec_apply] using hz t ht j) (by rw [hu0, hz0])
/-- Subset-restricted complex Koopman generator on `S ⊆ V`. -/
noncomputable def koopmanSubsetGen {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (S : Finset V) (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  ∑ j ∈ S, (kuramotoOrderField A z j * wittCoordOp (-1) j f z -
    conj (kuramotoOrderField A z j) * wittCoordOp 1 j f z)
theorem koopmanSubsetGen_def {V : Type*} [Fintype V] (A : Matrix V V ℂ) (S : Finset V) :
    koopmanSubsetGen A S = fun f z ↦ ∑ j ∈ S, (kuramotoOrderField A z j * wittCoordOp (-1) j f z -
      conj (kuramotoOrderField A z j) * wittCoordOp 1 j f z) := by rfl
@[simp] theorem koopmanSubsetGen_apply {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (S : Finset V) (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    koopmanSubsetGen A S f z = ∑ j ∈ S, (kuramotoOrderField A z j * wittCoordOp (-1) j f z -
      conj (kuramotoOrderField A z j) * wittCoordOp 1 j f z) := by rfl
/-- Non-autonomous Riccati Koopman generator on a vertex subset `S ⊆ V`. -/
noncomputable def riccatiKoopmanGen {V : Type*} (S : Finset V) (q : ℝ → ℂ) (Ω t : ℝ)
    (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  q t * wittSubsetOp S (-1) f z + Complex.I * (Ω : ℂ) * wittSubsetOp S 0 f z -
    conj (q t) * wittSubsetOp S 1 f z
theorem riccatiKoopmanGen_def {V : Type*} (S : Finset V) (q : ℝ → ℂ) (Ω : ℝ) :
    riccatiKoopmanGen S q Ω = fun t f z ↦ q t * wittSubsetOp S (-1) f z +
      Complex.I * (Ω : ℂ) * wittSubsetOp S 0 f z - conj (q t) * wittSubsetOp S 1 f z := by rfl
@[simp] theorem riccatiKoopmanGen_apply {V : Type*} (S : Finset V) (q : ℝ → ℂ) (Ω t : ℝ)
    (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    riccatiKoopmanGen S q Ω t f z = q t * wittSubsetOp S (-1) f z +
      Complex.I * (Ω : ℂ) * wittSubsetOp S 0 f z - conj (q t) * wittSubsetOp S 1 f z := by rfl
/-- On any cross-ratio motif and unit-circle coordinate `z_j`, the complex Kuramoto vector field
equals the shifted Riccati expression `ρ_γ(z) + i * Ω_γ * z_j - conj(ρ_γ(z)) * z_j^2`. -/
theorem ModularKuramotoGraph.kuramotoComplexVec_eq_riccati_of_mem_crossRatioPart
    {V : Type*} [Fintype V] {m c : ℕ} (M : ModularKuramotoGraph V m c)
    {γ : Fin c} {j : V} (hj : j ∈ M.part.crossRatioPart γ) {z : V → ℂ} (hzj : ‖z j‖ = 1) :
    kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) z j =
      M.rhoField γ z + Complex.I * (M.effectiveFreq γ : ℂ) * z j -
        conj (M.rhoField γ z) * z j ^ 2 := by
  classical
  have hoff : ∀ k ∈ Finset.univ.erase j,
      interactionMatrix M.toKuramotoGraph j k = M.crossCouplingA γ k := fun k hk ↦ by
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [interactionMatrix_offDiag M.toKuramotoGraph hjk, M.toKuramotoGraph_weight,
      M.toKuramotoGraph_phaseLag, M.weightMatrix_of_mem_crossRatioPart hjk hj,
      M.phaseLagMatrix_of_mem_crossRatioPart hjk hj, M.crossCouplingA_apply]
  have hp : kuramotoOrderField (interactionMatrix M.toKuramotoGraph) z j = M.rhoField γ z +
      (interactionMatrix M.toKuramotoGraph j j - M.crossCouplingA γ j) * z j := by
    rw [kuramotoOrderField_apply, M.rhoField_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k ↦ M.crossCouplingA γ k * z k) (Finset.mem_univ j),
      Finset.sum_congr rfl fun k hk ↦ by rw [hoff k hk]]; ring
  have hconj_mul : conj (z j) * z j = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hzj, one_pow, Complex.ofReal_one]
  set w := M.crossCouplingA γ j
  have hw_im : w - conj w = 2 * Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp; ring
  have hdiag_im : interactionMatrix M.toKuramotoGraph j j -
      conj (interactionMatrix M.toKuramotoGraph j j) = Complex.I * (M.natFreq j : ℂ) := by
    rw [interactionMatrix_diag, M.toKuramotoGraph_natFreq]
    simp only [map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]; ring
  have hfreq : (interactionMatrix M.toKuramotoGraph j j - w) -
      conj (interactionMatrix M.toKuramotoGraph j j - w) =
      Complex.I * (M.effectiveFreq γ : ℂ) := by
    rw [map_sub, sub_sub_sub_comm, hdiag_im, hw_im, M.natFreq_of_mem_crossRatioPart hj,
      M.effectiveFreq_apply]; push_cast; ring
  rw [kuramotoComplexVec_apply, hp]; simp only [map_add, map_mul]
  linear_combination z j * hfreq -
    conj (interactionMatrix M.toKuramotoGraph j j - w) * z j * hconj_mul
/-- Along any unit-torus trajectory `z(t)` of a `ModularKuramotoGraph`, `riccatiKoopmanGen` on
the motif agrees with `koopmanSubsetGen` and with `koopmanGen` on motif-supported observables. -/
theorem ModularKuramotoGraph.riccatiKoopmanGen_eq_along_trajectory
    {V : Type*} [Fintype V] {m c : ℕ} (M : ModularKuramotoGraph V m c) (γ : Fin c)
    {z : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a) (hz0 : ∀ k : V, ‖z 0 k‖ = 1)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ k : V, HasDerivWithinAt (fun s ↦ z s k)
      (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) k) (Set.Icc (-a) a) t)
    (f : (V → ℂ) → ℂ) {t : ℝ} (ht : t ∈ Set.Icc (-a) a) :
    riccatiKoopmanGen (M.part.crossRatioPart γ) (fun s ↦ M.rhoField γ (z s))
        (M.effectiveFreq γ) t f (z t) =
      koopmanSubsetGen (interactionMatrix M.toKuramotoGraph) (M.part.crossRatioPart γ) f (z t) ∧
      ((∀ w : V → ℂ, ∀ j ∉ M.part.crossRatioPart γ, ∀ u : ℂ, f (coordUpdate w j u) = f w) →
        koopmanGen (interactionMatrix M.toKuramotoGraph) f (z t) =
          riccatiKoopmanGen (M.part.crossRatioPart γ) (fun s ↦ M.rhoField γ (z s))
            (M.effectiveFreq γ) t f (z t)) := by
  have hnorm :=
    norm_eq_one_of_kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) ha hz hz0 t ht
  have hslice : riccatiKoopmanGen (M.part.crossRatioPart γ) (fun s ↦ M.rhoField γ (z s))
      (M.effectiveFreq γ) t f (z t) =
      koopmanSubsetGen (interactionMatrix M.toKuramotoGraph)
        (M.part.crossRatioPart γ) f (z t) := by
    rw [riccatiKoopmanGen_apply, koopmanSubsetGen_apply, wittSubsetOp_apply, wittSubsetOp_apply,
      wittSubsetOp_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hvec := M.kuramotoComplexVec_eq_riccati_of_mem_crossRatioPart hj (hnorm j)
    rw [kuramotoComplexVec_apply] at hvec
    simp only [wittCoordOp_apply, neg_add_cancel, zero_add, zpow_zero, zpow_one]
    rw [show (1 : ℤ) + 1 = 2 from rfl, zpow_two]
    linear_combination deriv (fun w : ℂ ↦ f (coordUpdate (z t) j w)) (z t j) * hvec.symm
  refine ⟨hslice, fun hsupp ↦ ?_⟩; rw [hslice, koopmanGen_apply, koopmanSubsetGen_apply]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
  have hconst : (fun w : ℂ ↦ f (coordUpdate (z t) j w)) = fun _ : ℂ ↦ f (z t) :=
    funext fun w ↦ hsupp (z t) j hj_not w
  simp [wittCoordOp_apply, hconst]
/-- Shifted-frequency Riccati correspondence on cross-ratio motifs. -/
theorem ModularKuramotoGraph.shifted_riccati_correspondence
    {V : Type*} [Fintype V] {m c : ℕ} (M : ModularKuramotoGraph V m c)
    {γ : Fin c} {j : V} (hj : j ∈ M.part.crossRatioPart γ)
    {z : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a) (hz0 : ∀ k : V, ‖z 0 k‖ = 1)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ k : V, HasDerivWithinAt (fun s ↦ z s k)
      (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) k) (Set.Icc (-a) a) t)
    {u : ℝ → ℂ} (hu0 : u 0 = z 0 j) (hu : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt u
      (riccatiVec (fun s ↦ M.rhoField γ (z s)) (M.effectiveFreq γ) t (u t)) (Set.Icc (-a) a) t) :
    Set.EqOn u (fun t ↦ z t j) (Set.Icc (-a) a) := by
  have hz_cont : ContinuousOn z (Set.Icc (-a) a) :=
    continuousOn_pi.mpr fun k t ht ↦ (hz t ht k).continuousWithinAt
  have hq_cont : ContinuousOn (fun s ↦ M.rhoField γ (z s)) (Set.Icc (-a) a) := by
    simp only [ModularKuramotoGraph.rhoField_apply]; fun_prop
  have hnorm := norm_eq_one_of_kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) ha hz hz0
  exact riccatiVec_unique_on_Icc ha hq_cont hu (fun t ht ↦ (hz t ht j).congr_deriv <| by
    rw [M.kuramotoComplexVec_eq_riccati_of_mem_crossRatioPart hj (hnorm t ht j),
      riccatiVec_apply]) hu0
/-- Mismatch obstruction: differing initial values or velocities prevent trajectory equality. -/
theorem riccati_no_correspondence_of_mismatch {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    {ϑ : V → ℝ} {z u : ℝ → V → ℂ} {q : V → ℝ → ℂ} {d : V → ℂ} {a : ℝ} (ha : 0 < a)
    (hz0 : z 0 = torusPoint ϑ) (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ z s j) (kuramotoComplexVec A (z t) j) (Set.Icc (-a) a) t)
    (hu0 : u 0 = d) (hu : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (fun s ↦ u s j) (riccatiVec (q j) 0 t (u t j)) (Set.Icc (-a) a) t)
    {j : V} (hmis : d j ≠ torusPoint ϑ j ∨
      q j 0 - conj (q j 0) * d j ^ 2 ≠ kuramotoComplexVec A (torusPoint ϑ) j) :
    ¬ Set.EqOn u z (Set.Icc (-a) a) := by
  intro heq; have h0_mem : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, by linarith⟩
  rcases hmis with hne | hv_ne
  · exact hne (by simpa [hu0, hz0] using congr_fun (heq h0_mem) j)
  · have hU : UniqueDiffWithinAt ℝ (Set.Icc (-a) a) 0 :=
      uniqueDiffOn_Icc (by linarith : -a < a) 0 h0_mem
    have hdu : HasDerivWithinAt (fun s ↦ z s j) (q j 0 - conj (q j 0) * d j ^ 2)
        (Set.Icc (-a) a) 0 := by
      simpa [hu0] using (hu 0 h0_mem j).congr
        (fun s hs ↦ congr_fun (heq hs).symm j) (congr_fun (heq h0_mem).symm j)
    have hdz : HasDerivWithinAt (fun s ↦ z s j) (kuramotoComplexVec A (torusPoint ϑ) j)
        (Set.Icc (-a) a) 0 := by simpa [hz0] using hz 0 h0_mem j
    exact hv_ne ((hdu.derivWithin hU).symm.trans (hdz.derivWithin hU))
end Papers.arxiv_2607_02617
