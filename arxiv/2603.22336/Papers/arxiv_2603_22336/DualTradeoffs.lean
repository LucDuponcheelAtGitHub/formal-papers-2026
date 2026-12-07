module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_22336.Defs
public import Papers.arxiv_2603_22336.KnillLaflamme

import PaperLib.Analysis.Fourier.FiniteAbelian
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dual-Domain Protection and Harmonic Tradeoffs

Formalization of Section 6 of `arXiv:2603.22336v1`:
1. **Dual Isolation Criterion (`thm_dual_isolation`)**: Theorem 6.2,
   showing that a dual-isolated code `C` whose supports `S_X, S_Z` satisfy additive non-collision
   against `Ω_X, Ω_Z` exactly corrects `mixedErrorFamily Ω_X Ω_Z`.
2. **Separated Packing Bounds (`separated_packing_bit`, `separated_packing_phase`,
   `thm_separated_packing`)**: Theorem 6.3, proved unconditionally
   via Knill–Laflamme, Bessel's inequality, and finite-field character orthogonality.
3. **Coupled Capacity & Donoho–Stark (`finrank_le_card_of_isDualIsolated`, `thm_coupled_capacity`,
   `donoho_stark_dual_isolated`, `finrank_mul_pow_le_card_mul_card_of_isDualIsolated`)**:
   Theorem 6.4 and harmonic support uncertainty bounds.
4. **Strict Dual-Domain Rate Penalty (`cor_strict_dual_penalty`,
   `cor_strict_dual_penalty_of_noncollision`, `cor_strict_dual_penalty_limsup`)**: Corollary 6.5
   in finite-`n` and asymptotic `Filter.limsup` forms.
5. **Dual-Domain Rate Tradeoff (`thm_rate_tradeoff`, `thm_rate_tradeoff_limsup`)**: Theorem 6.6
   under uniform locality and support non-collision.
-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Pointwise

/-! ### 1. Unitary Pauli identities, support localization, and Knill–Laflamme inner-product form -/

section Helpers

private lemma starProjection_eq_self_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {C : Submodule ℂ H} {u : H} (hu : u ∈ C) : C.starProjection u = u :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu fun _ _ => by
    rw [sub_self, inner_zero_left]

private lemma inner_starProjection_self_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (C : Submodule ℂ H) (x y : H) : ⟪C.starProjection x, y⟫_ℂ = ⟪x, C.starProjection y⟫_ℂ := by
  have h1 := (Submodule.mem_orthogonal' C _).mp (Submodule.sub_starProjection_mem_orthogonal x) _
    (Submodule.starProjection_apply_mem C y)
  have h2 : ⟪C.starProjection x, y - C.starProjection y⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    simp [(Submodule.mem_orthogonal' C _).mp (Submodule.sub_starProjection_mem_orthogonal y) _
      (Submodule.starProjection_apply_mem C x)]
  rw [inner_sub_left, sub_eq_zero] at h1; rw [inner_sub_right, sub_eq_zero] at h2
  exact h2.trans h1.symm

private lemma inner_of_starProjection_comp_eq_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] {C : Submodule ℂ H}
    {E₁ E₂ : H →L[ℂ] H} {c : ℂ}
    (h : C.starProjection.comp (E₁.adjoint.comp (E₂.comp C.starProjection)) = c • C.starProjection)
    {u v : H} (hu : u ∈ C) (hv : v ∈ C) : ⟪E₁ u, E₂ v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  have happ := congrArg (fun L : H →L[ℂ] H => ⟪u, L v⟫_ℂ) h
  simp only [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_right,
    starProjection_eq_self_of_mem hv] at happ
  rwa [← inner_starProjection_self_symm C, starProjection_eq_self_of_mem hu,
    ContinuousLinearMap.adjoint_inner_right] at happ

private lemma starProjection_comp_eq_smul_of_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] {C : Submodule ℂ H}
    {E₁ E₂ : H →L[ℂ] H} {c : ℂ} (h : ∀ u ∈ C, ∀ v ∈ C, ⟪E₁ u, E₂ v⟫_ℂ = c * ⟪u, v⟫_ℂ) :
    C.starProjection.comp (E₁.adjoint.comp (E₂.comp C.starProjection)) = c • C.starProjection := by
  ext x : 1; refine ext_inner_right ℂ fun y => ?_
  have hPx : C.starProjection x ∈ C := Submodule.starProjection_apply_mem C x
  have hPy : C.starProjection y ∈ C := Submodule.starProjection_apply_mem C y
  simp only [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_left]
  rw [inner_starProjection_self_symm C, ContinuousLinearMap.adjoint_inner_left,
    ← inner_conj_symm (E₂ (C.starProjection x)) (E₁ (C.starProjection y)), h _ hPy _ hPx,
    map_mul, inner_conj_symm]
  congr 1
  rw [← inner_starProjection_self_symm C (C.starProjection x) y, starProjection_eq_self_of_mem hPx]

private lemma finrank_span_image_le {H α : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Finset α) (f : α → H) :
    Module.finrank ℂ (Submodule.span ℂ (f '' (S : Set α))) ≤ S.card := by
  let L : (S → ℂ) →ₗ[ℂ] H :=
    { toFun := fun c => ∑ x : S, c x • f x.1
      map_add' := fun c₁ c₂ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hsub : Submodule.span ℂ (f '' (S : Set α)) ≤ LinearMap.range L := by
    rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; classical
    refine ⟨fun y => if y.1 = x then 1 else 0, ?_⟩
    have hite : ∀ y : S, (if y.1 = x then (1 : ℂ) else 0) • f y.1 =
        if y = ⟨x, hx⟩ then f x else 0 := fun y => by
      by_cases hy : y = ⟨x, hx⟩
      · subst hy; simp
      · simp [hy, show y.1 ≠ x from fun h => hy (Subtype.ext h)]
    change ∑ y : S, (if y.1 = x then (1 : ℂ) else 0) • f y.1 = f x
    simp_rw [hite, Finset.sum_ite_eq']; simp
  exact (Submodule.finrank_mono hsub).trans ((LinearMap.finrank_range_le L).trans_eq (by simp))

private lemma logb_le_of_le_rpow {q x y : ℝ} (hq : 1 < q) (hx : 0 < x) (hle : x ≤ q ^ y) :
    Real.logb q x ≤ y := by
  have hy : 0 < q ^ y := Real.rpow_pos_of_pos (zero_lt_one.trans hq) y
  exact ((Real.strictMonoOn_logb hq).monotoneOn (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy)
    hle).trans_eq (Real.logb_rpow (zero_lt_one.trans hq) hq.ne')

private lemma rpow_half_qaryEntropyBase_le_hammingBallVolume {q n t : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (ht : t ≤ n) :
    (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((t : ℝ) / n) / 2) ≤
      (TauCeti.hammingBallVolume q n t : ℝ) := by
  by_cases ht0 : t = 0
  · subst ht0; simp [Real.qaryEntropyBase_zero, TauCeti.hammingBallVolume_zero_right]
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp
      (TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume hq hn ht)
    have hvol_ge : n + 1 ≤ TauCeti.hammingBallVolume q n t := by
      have hv1 : TauCeti.hammingBallVolume q n 1 ≤ TauCeti.hammingBallVolume q n t := by
        simp only [TauCeti.hammingBallVolume_def]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right ht1 1))
      have hv1_eq : TauCeti.hammingBallVolume q n 1 = 1 + n * (q - 1) := by
        rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
          TauCeti.hammingSphereVolume_def, Nat.choose_one_right, pow_one]
      have hqm1 : n * 1 ≤ n * (q - 1) := Nat.mul_le_mul_left n (Nat.le_sub_of_add_le hq)
      omega
    have hsq : ((q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((t : ℝ) / n) / 2)) ^ 2 ≤
        (TauCeti.hammingBallVolume q n t : ℝ) ^ 2 := by
      have hrpow : ((q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((t : ℝ) / n) / 2)) ^ 2 =
          (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((t : ℝ) / n)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring
      have hv_real : (n + 1 : ℝ) ≤ (TauCeti.hammingBallVolume q n t : ℝ) := by
        exact_mod_cast hvol_ge
      rw [hrpow]; nlinarith [hmul, hv_real]
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)

end Helpers

section DualDomain

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

private lemma inner_phaseOp (b : Fin n → F) (u v : EuclideanSpace ℂ (Fin n → F)) :
    ⟪phaseOp b u, phaseOp b v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, phaseOp_adjoint]
  have hc := congrArg (fun T : EuclideanSpace ℂ (Fin n → F) →L[ℂ] _ => T u)
    (phaseOp_comp_phaseOp (-b) b)
  simp only [ContinuousLinearMap.comp_apply, neg_add_cancel, phaseOp_zero,
    ContinuousLinearMap.id_apply] at hc
  rw [hc]

private lemma inner_bitOp (a : Fin n → F) (u v : EuclideanSpace ℂ (Fin n → F)) :
    ⟪bitOp a u, bitOp a v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, bitOp_adjoint]
  have hc := congrArg (fun T : EuclideanSpace ℂ (Fin n → F) →L[ℂ] _ => T u)
    (bitOp_comp_bitOp (-a) a)
  simp only [ContinuousLinearMap.comp_apply, neg_add_cancel, bitOp_zero,
    ContinuousLinearMap.id_apply] at hc
  rw [hc]

omit [Field F] in
private lemma apply_eq_zero_of_mem_compSupportCode {S : Finset (Fin n → F)}
    {u : EuclideanSpace ℂ (Fin n → F)} (hu : u ∈ compSupportCode S) {x : Fin n → F} (hx : x ∉ S) :
    u x = 0 := by
  classical
  rw [compSupportCode_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ hw =>
    rcases hw with ⟨y, hy, rfl⟩
    simp [compKet_apply, show x ≠ y from fun h => hx (h ▸ hy)]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
  | smul _ _ _ ih => simp [ih]

private lemma inner_fourierVec_eq_zero_of_mem_fourierSupportCode {S : Finset (Fin n → F)}
    {u : EuclideanSpace ℂ (Fin n → F)} (hu : u ∈ fourierSupportCode S)
    {s : Fin n → F} (hs : s ∉ S) : ⟪fourierVec s, u⟫_ℂ = 0 := by
  classical
  rw [fourierSupportCode_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ hw =>
    rcases hw with ⟨z, hz, rfl⟩
    simp [inner_fourierVec, show s ≠ z from fun h => hs (h ▸ hz)]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
  | smul _ _ _ ih => rw [inner_smul_right, ih, mul_zero]

private lemma inner_fourierVec_bitOp (s a : Fin n → F) (w : EuclideanSpace ℂ (Fin n → F)) :
    ⟪fourierVec s, bitOp a w⟫_ℂ = traceChar F ((-s) ⬝ᵥ a) * ⟪fourierVec s, w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, bitOp_adjoint, bitOp_fourierVec,
    dotProduct_neg, neg_neg, inner_smul_left, starRingEnd_apply, traceChar_star, neg_dotProduct]

private lemma inner_fourierVec_phaseOp (s b : Fin n → F) (u : EuclideanSpace ℂ (Fin n → F)) :
    ⟪fourierVec s, phaseOp b u⟫_ℂ = ⟪fourierVec (s - b), u⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, phaseOp_adjoint, phaseOp_fourierVec, sub_eq_add_neg]

/-! ### 2. Theorem 6.2: Dual Isolation Criterion -/

/-- **Theorem 6.2 (Dual Isolation Criterion)**:
If `C` is dual-isolated with computational support `S_X` and Fourier support `S_Z`, and
`(S_X - S_X) ∩ (Ω_X - Ω_X) ⊆ {0}` and `(S_Z - S_Z) ∩ (Ω_Z - Ω_Z) ⊆ {0}`, then `C` exactly corrects
`mixedErrorFamily Ω_X Ω_Z`. -/
theorem thm_dual_isolation {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z)
    (hsepX : ((S_X : Set (Fin n → F)) - (S_X : Set (Fin n → F))) ∩
      ((Ω_X : Set (Fin n → F)) - (Ω_X : Set (Fin n → F))) ⊆ {0})
    (hsepZ : ((S_Z : Set (Fin n → F)) - (S_Z : Set (Fin n → F))) ∩
      ((Ω_Z : Set (Fin n → F)) - (Ω_Z : Set (Fin n → F))) ⊆ {0}) :
    Corrects C (mixedErrorFamily Ω_X Ω_Z) := by
  classical
  rw [isDualIsolated_def] at hdual; rw [knill_laflamme_correction]; intro p₁ p₂
  refine ⟨if p₁ = p₂ then 1 else 0, starProjection_comp_eq_smul_of_inner fun u hu v hv => ?_⟩
  simp only [mixedErrorFamily_apply]
  by_cases hp : p₁ = p₂
  · subst hp; simp [inner_bitOp, inner_phaseOp]
  · simp only [hp, ↓reduceIte, zero_mul]
    by_cases ha : p₁.1.1 = p₂.1.1
    · have hb : p₁.2.1 ≠ p₂.2.1 := fun hb => hp (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
      rw [pauliOp_apply, pauliOp_apply, ha, inner_bitOp,
        ← fourierBasis.sum_inner_mul_inner (phaseOp p₁.2.1 u) (phaseOp p₂.2.1 v)]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [fourierBasis_apply, inner_fourierVec_phaseOp]
      by_cases hs1 : s - p₁.2.1 ∈ S_Z
      · by_cases hs2 : s - p₂.2.1 ∈ S_Z
        · exfalso
          have hdiff : p₂.2.1 - p₁.2.1 = (s - p₁.2.1) - (s - p₂.2.1) := by abel
          exact hb (sub_eq_zero.mp (Set.mem_singleton_iff.mp (hsepZ
            ⟨⟨_, hs1, _, hs2, hdiff.symm⟩, ⟨p₂.2.1, p₂.2.2, p₁.2.1, p₁.2.2, rfl⟩⟩))).symm
        · rw [inner_fourierVec_eq_zero_of_mem_fourierSupportCode (hdual.2 hv) hs2, mul_zero]
      · rw [← inner_conj_symm, inner_fourierVec_phaseOp,
          inner_fourierVec_eq_zero_of_mem_fourierSupportCode (hdual.2 hu) hs1, map_zero, zero_mul]
    · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun y _ => ?_
      simp only [pauliOp_apply, bitOp_apply, phaseOp_apply]
      by_cases hy1 : y - p₁.1.1 ∈ S_X
      · by_cases hy2 : y - p₂.1.1 ∈ S_X
        · exfalso
          have hdiff : p₂.1.1 - p₁.1.1 = (y - p₁.1.1) - (y - p₂.1.1) := by abel
          exact ha (sub_eq_zero.mp (Set.mem_singleton_iff.mp (hsepX
            ⟨⟨_, hy1, _, hy2, hdiff.symm⟩, ⟨p₂.1.1, p₂.1.2, p₁.1.1, p₁.1.2, rfl⟩⟩))).symm
        · simp [apply_eq_zero_of_mem_compSupportCode (hdual.1 hv) hy2]
      · simp [apply_eq_zero_of_mem_compSupportCode (hdual.1 hu) hy1]

/-! ### 3. Theorem 6.3: Separated Packing Bounds -/

omit [Field F] in
private lemma sum_norm_sq_inner_basis_of_supp
    (B : OrthonormalBasis (Fin n → F) ℂ (EuclideanSpace ℂ (Fin n → F)))
    {T : Finset (Fin n → F)} {w : EuclideanSpace ℂ (Fin n → F)}
    (hw1 : ‖w‖ = 1) (hsupp : ∀ v ∉ T, ⟪B v, w⟫_ℂ = 0) :
    ∑ v ∈ T, ‖⟪B v, w⟫_ℂ‖ ^ 2 = 1 := by
  have hfull : ∑ v : Fin n → F, ‖⟪B v, w⟫_ℂ‖ ^ 2 = 1 := by
    have hp := B.sum_inner_mul_inner w w
    have hterm : ∀ v : Fin n → F, ⟪w, B v⟫_ℂ * ⟪B v, w⟫_ℂ = ((‖⟪B v, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      fun v => by
        rw [← inner_conj_symm w (B v), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at hp; rw [inner_self_eq_norm_sq_to_K, hw1, ← Complex.ofReal_sum] at hp
    exact Complex.ofReal_injective (by simpa using hp)
  rw [← hfull]; refine Finset.sum_subset (Finset.subset_univ T) fun v _ hvT => ?_
  rw [hsupp v hvT, norm_zero, sq, mul_zero]

/-- Spectral/Bessel/character-orthogonality packing bound for a diagonal error family. -/
private lemma finrank_mul_card_le_pow_of_kl_diagonal
    {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    (B : OrthonormalBasis (Fin n → F) ℂ (EuclideanSpace ℂ (Fin n → F)))
    (Z₀ : EuclideanSpace ℂ (Fin n → F) →L[ℂ] EuclideanSpace ℂ (Fin n → F))
    (hZ₀ : ∀ u v, ⟪Z₀ u, Z₀ v⟫_ℂ = ⟪u, v⟫_ℂ) (T Ω : Finset (Fin n → F))
    (hsupp : ∀ u ∈ C, ∀ v ∉ T, ⟪B v, Z₀ u⟫_ℂ = 0)
    (U : (Fin n → F) → EuclideanSpace ℂ (Fin n → F) →L[ℂ] EuclideanSpace ℂ (Fin n → F))
    (hU : ∀ a u v, ⟪U a u, U a v⟫_ℂ = ⟪u, v⟫_ℂ) (ε : (Fin n → F) ≃ (Fin n → F))
    (hdiag : ∀ a v u, ⟪B v, U a u⟫_ℂ = traceChar F (ε v ⬝ᵥ a) * ⟪B v, u⟫_ℂ)
    (hKL : ∀ a₁ : Ω, ∀ a₂ : Ω, ∃ m : ℂ, ∀ u ∈ C, ∀ v ∈ C,
      ⟪U a₁.1 (Z₀ u), U a₂.1 (Z₀ v)⟫_ℂ = m * ⟪u, v⟫_ℂ) :
    Module.finrank ℂ C * Ω.card ≤ (Fintype.card F) ^ n := by
  classical
  let K := Module.finrank ℂ C
  by_cases hK : K = 0
  · change K * Ω.card ≤ _; rw [hK, zero_mul]; positivity
  by_cases hΩ0 : Ω.card = 0
  · rw [hΩ0, mul_zero]; positivity
  choose M hM using hKL
  let eb := stdOrthonormalBasis ℂ C
  let w : Fin K → EuclideanSpace ℂ (Fin n → F) := fun j => Z₀ (eb j : _)
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro j k
    change ⟪Z₀ (eb j : _), Z₀ (eb k : _)⟫_ℂ = if j = k then 1 else 0
    rw [hZ₀]; exact orthonormal_iff_ite.mp eb.orthonormal j k
  let j₀ : Fin K := ⟨0, Nat.pos_of_ne_zero hK⟩
  let c : (Fin n → F) → (Fin n → F) → ℂ := fun a₁ a₂ =>
    if ha₁ : a₁ ∈ Ω then if ha₂ : a₂ ∈ Ω then M ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ else 0 else 0
  have hcaa : ∀ a ∈ Ω, c a a = 1 := fun a ha => by
    have hin := hM ⟨a, ha⟩ ⟨a, ha⟩ _ (eb j₀).2 _ (eb j₀).2
    rw [hU, hZ₀] at hin
    have h1 : ⟪(eb j₀ : EuclideanSpace ℂ (Fin n → F)), (eb j₀ : _)⟫_ℂ = 1 := by
      change ⟪eb j₀, eb j₀⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, eb.orthonormal.norm_eq_one j₀]; simp
    rw [h1, mul_one] at hin; simp [c, ha, hin.symm]
  have hwKL : ∀ a₁ ∈ Ω, ∀ a₂ ∈ Ω, ∀ j k : Fin K,
      ⟪U a₁ (w j), U a₂ (w k)⟫_ℂ = if j = k then c a₁ a₂ else 0 := fun a₁ ha₁ a₂ ha₂ j k => by
    have hin := hM ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ _ (eb j).2 _ (eb k).2
    have heb : ⟪(eb j : EuclideanSpace ℂ (Fin n → F)), (eb k : _)⟫_ℂ =
        if j = k then 1 else 0 := orthonormal_iff_ite.mp eb.orthonormal j k
    rw [heb] at hin; simp only [w, hin, c, ha₁, ha₂, ↓reduceDIte]; split_ifs <;> ring
  let g : (Fin n → F) → Fin K → EuclideanSpace ℂ (Fin n → F) :=
    fun v j => ∑ a ∈ Ω, traceChar F (-(ε v ⬝ᵥ a)) • U a (w j)
  let Λ : (Fin n → F) → ℂ :=
    fun v => ∑ a₁ ∈ Ω, ∑ a₂ ∈ Ω, traceChar F ((a₁ - a₂) ⬝ᵥ ε v) * c a₁ a₂
  have hg_inner : ∀ (v : Fin n → F) (j k : Fin K),
      ⟪g v j, g v k⟫_ℂ = if j = k then Λ v else 0 := fun v j k => by
    simp only [g, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, Λ]
      refine Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun a₂ ha₂ => ?_
      rw [hwKL a₁ ha₁ a₂ ha₂ j j]
      simp only [↓reduceIte, starRingEnd_apply, traceChar_star, neg_neg]
      have hdot : ε v ⬝ᵥ a₁ + -(ε v ⬝ᵥ a₂) = (a₁ - a₂) ⬝ᵥ ε v := by
        rw [dotProduct_comm (ε v) a₁, dotProduct_comm (ε v) a₂, ← sub_eq_add_neg, ← sub_dotProduct]
      rw [← mul_assoc, mul_comm (traceChar F (-(ε v ⬝ᵥ a₂))), ← AddChar.map_add_eq_mul, hdot]
    · simp only [hjk, ↓reduceIte]
      refine Finset.sum_eq_zero fun a₁ ha₁ => Finset.sum_eq_zero fun a₂ ha₂ => ?_
      rw [hwKL a₁ ha₁ a₂ ha₂ j k]; simp [hjk]
  let lam : (Fin n → F) → ℝ := fun v => ‖g v j₀‖ ^ 2
  have hΛ_eq : ∀ v : Fin n → F, Λ v = (lam v : ℂ) := fun v => by
    have h := hg_inner v j₀ j₀
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h; simpa [lam] using h.symm
  have hg_norm_sq : ∀ (v : Fin n → F) (j : Fin K), ‖g v j‖ ^ 2 = lam v := fun v j => by
    have h := hg_inner v j j
    simp only [↓reduceIte, hΛ_eq v, inner_self_eq_norm_sq_to_K] at h
    change (‖g v j‖ : ℂ) ^ 2 = (lam v : ℂ) at h
    rw [← Complex.ofReal_pow] at h
    exact Complex.ofReal_injective h
  have hg_B : ∀ (v : Fin n → F) (j : Fin K),
      ⟪B v, g v j⟫_ℂ = (Ω.card : ℂ) * ⟪B v, w j⟫_ℂ := fun v j => by
    simp only [g, inner_sum, inner_smul_right, hdiag]
    have hterm : ∀ a ∈ Ω, traceChar F (-(ε v ⬝ᵥ a)) * (traceChar F (ε v ⬝ᵥ a) * ⟪B v, w j⟫_ℂ) =
        ⟪B v, w j⟫_ℂ := fun a _ => by
      rw [← mul_assoc, ← traceChar_star, star_mul_traceChar, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hbessel : ∀ v : Fin n → F,
      (Ω.card : ℝ) ^ 2 * ∑ j : Fin K, ‖⟪B v, w j⟫_ℂ‖ ^ 2 ≤ lam v := fun v => by
    have hrew : (Ω.card : ℝ) ^ 2 * ∑ j : Fin K, ‖⟪B v, w j⟫_ℂ‖ ^ 2 =
        ∑ j : Fin K, ‖⟪g v j, B v⟫_ℂ‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inner_conj_symm (g v j) (B v), RCLike.norm_conj, hg_B v j, norm_mul,
        Complex.norm_natCast, mul_pow]
    rw [hrew]
    by_cases hlam : lam v = 0
    · rw [hlam]; refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
      simp [norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hg_norm_sq v j, hlam]))]
    · have hlam_pos : 0 < lam v := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hlam)
      let c_inv : ℂ := ((Real.sqrt (lam v) : ℝ) : ℂ)⁻¹
      let gn : Fin K → EuclideanSpace ℂ (Fin n → F) := fun j => c_inv • g v j
      have hgn_on : Orthonormal ℂ gn := by
        rw [orthonormal_iff_ite]; intro j k
        simp only [gn, inner_smul_left, inner_smul_right, hg_inner v j k]
        split_ifs with hjk
        · rw [hΛ_eq v]; simp only [c_inv, map_inv₀, Complex.conj_ofReal]
          have hsq : ((Real.sqrt (lam v) : ℝ) : ℂ) * ((Real.sqrt (lam v) : ℝ) : ℂ) =
              (lam v : ℂ) := by exact_mod_cast Real.mul_self_sqrt hlam_pos.le
          have hsne : ((Real.sqrt (lam v) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hlam_pos).ne'
          rw [← hsq]; field_simp [hsne]
        · simp
      have hb := hgn_on.sum_inner_products_le (s := Finset.univ) (x := B v)
      rw [B.orthonormal.norm_eq_one v, one_pow] at hb
      have hscale : ∀ j : Fin K, ‖⟪g v j, B v⟫_ℂ‖ ^ 2 = lam v * ‖⟪gn j, B v⟫_ℂ‖ ^ 2 := fun j => by
        simp only [gn, inner_smul_left, norm_mul, RCLike.norm_conj, c_inv, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
          Real.sq_sqrt hlam_pos.le]
        rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
      simp_rw [hscale, ← Finset.mul_sum]; exact mul_le_of_le_one_right hlam_pos.le hb
  have hLHS : ∑ v ∈ T, ((Ω.card : ℝ) ^ 2 * ∑ j : Fin K, ‖⟪B v, w j⟫_ℂ‖ ^ 2) =
      (Ω.card : ℝ) ^ 2 * (K : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hj : ∀ j : Fin K, ∑ v ∈ T, ‖⟪B v, w j⟫_ℂ‖ ^ 2 = 1 := fun j =>
      sum_norm_sq_inner_basis_of_supp B (hw.norm_eq_one j) (hsupp _ (eb j).2)
    simp_rw [hj]; simp
  have hRHS_all : ∑ v : Fin n → F, lam v = (Ω.card : ℝ) * (Fintype.card F : ℝ) ^ n := by
    have hC : ((∑ v : Fin n → F, lam v : ℝ) : ℂ) = (Ω.card : ℂ) * (Fintype.card F : ℂ) ^ n := by
      rw [Complex.ofReal_sum]; simp_rw [← hΛ_eq]; simp only [Λ]; rw [Finset.sum_comm]
      have hswap :
          ∑ a₁ ∈ Ω, ∑ x : Fin n → F, ∑ a₂ ∈ Ω, traceChar F ((a₁ - a₂) ⬝ᵥ ε x) * c a₁ a₂ =
            ∑ a₁ ∈ Ω, ∑ a₂ ∈ Ω, c a₁ a₂ * ∑ x : Fin n → F, traceChar F ((a₁ - a₂) ⬝ᵥ x) := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₂ _ => ?_
        simp_rw [mul_comm _ (c a₁ a₂), ← Finset.mul_sum]
        rw [ε.sum_comp (fun y => traceChar F ((a₁ - a₂) ⬝ᵥ y))]
      rw [hswap]; simp_rw [sum_traceChar_dotProduct]
      have ha1 : ∀ a₁ ∈ Ω,
          (∑ a₂ ∈ Ω, c a₁ a₂ * if a₁ - a₂ = 0 then (Fintype.card F : ℂ) ^ n else 0) =
            (Fintype.card F : ℂ) ^ n := fun a₁ ha₁ => by
        have hite : ∀ a₂ ∈ Ω, (c a₁ a₂ * if a₁ - a₂ = 0 then (Fintype.card F : ℂ) ^ n else 0) =
            if a₂ = a₁ then (Fintype.card F : ℂ) ^ n else 0 := fun a₂ _ => by
          by_cases h12 : a₂ = a₁
          · subst h12; simp [hcaa a₂ ha₁]
          · simp [h12, sub_ne_zero.mpr (Ne.symm h12)]
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']; simp [ha₁]
      rw [Finset.sum_congr rfl ha1, Finset.sum_const, nsmul_eq_mul]
    exact_mod_cast hC
  have hsum_le : (Ω.card : ℝ) ^ 2 * (K : ℝ) ≤ (Ω.card : ℝ) * (Fintype.card F : ℝ) ^ n :=
    hLHS.symm.le.trans ((Finset.sum_le_sum fun v _ => hbessel v).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq hRHS_all))
  have hΩpos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΩ0)
  have hreal : (K : ℝ) * (Ω.card : ℝ) ≤ (Fintype.card F : ℝ) ^ n := by nlinarith
  exact_mod_cast hreal

/-- Bit-flip separated packing bound: for any dual-isolated code `C` correcting
`mixedErrorFamily Ω_X Ω_Z` with `Ω_Z.Nonempty`, `Module.finrank ℂ C * Ω_X.card ≤ |F|^n`. -/
theorem separated_packing_bit {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z)
    (hcorr : Corrects C (mixedErrorFamily Ω_X Ω_Z)) (hΩZ : Ω_Z.Nonempty) :
    Module.finrank ℂ C * Ω_X.card ≤ (Fintype.card F) ^ n := by
  classical
  rw [isDualIsolated_def] at hdual; obtain ⟨b₀, hb₀⟩ := hΩZ
  have hKL := (knill_laflamme_correction C (mixedErrorFamily Ω_X Ω_Z)).mp hcorr
  refine finrank_mul_card_le_pow_of_kl_diagonal fourierBasis (phaseOp b₀) (inner_phaseOp b₀)
    (S_Z.image (· + b₀)) Ω_X
    (fun u hu v hvT => by
      rw [fourierBasis_apply, inner_fourierVec_phaseOp]
      exact inner_fourierVec_eq_zero_of_mem_fourierSupportCode (hdual.2 hu) fun hm =>
        hvT (Finset.mem_image.mpr ⟨v - b₀, hm, sub_add_cancel v b₀⟩))
    bitOp inner_bitOp (Equiv.neg _)
    (fun a v u => by rw [fourierBasis_apply]; exact inner_fourierVec_bitOp v a u) fun a₁ a₂ => ?_
  obtain ⟨m, hm⟩ := hKL (a₁, ⟨b₀, hb₀⟩) (a₂, ⟨b₀, hb₀⟩)
  exact ⟨m, fun u hu v hv => by
    simpa [mixedErrorFamily_apply, pauliOp_apply] using
      inner_of_starProjection_comp_eq_smul hm hu hv⟩

/-- Phase-flip separated packing bound: for any dual-isolated code `C` correcting
`mixedErrorFamily Ω_X Ω_Z` with `Ω_X.Nonempty`, `Module.finrank ℂ C * Ω_Z.card ≤ |F|^n`. -/
theorem separated_packing_phase {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z)
    (hcorr : Corrects C (mixedErrorFamily Ω_X Ω_Z)) (hΩX : Ω_X.Nonempty) :
    Module.finrank ℂ C * Ω_Z.card ≤ (Fintype.card F) ^ n := by
  rw [isDualIsolated_def] at hdual; obtain ⟨a₀, ha₀⟩ := hΩX
  have hKL := (knill_laflamme_correction C (mixedErrorFamily Ω_X Ω_Z)).mp hcorr
  refine finrank_mul_card_le_pow_of_kl_diagonal (EuclideanSpace.basisFun (Fin n → F) ℂ)
    (ContinuousLinearMap.id ℂ _) (fun _ _ => rfl) S_X Ω_Z
    (fun u hu v hv => by
      rw [EuclideanSpace.basisFun_inner]
      exact apply_eq_zero_of_mem_compSupportCode (hdual.1 hu) hv)
    phaseOp inner_phaseOp (Equiv.refl _)
    (fun b v u => by
      rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner, phaseOp_apply,
        dotProduct_comm]; rfl) fun b₁ b₂ => ?_
  obtain ⟨m, hm⟩ := hKL (⟨a₀, ha₀⟩, b₁) (⟨a₀, ha₀⟩, b₂)
  exact ⟨m, fun u hu v hv => by
    simpa [mixedErrorFamily_apply, pauliOp_apply, inner_bitOp] using
      inner_of_starProjection_comp_eq_smul hm hu hv⟩

/-- **Theorem 6.3 (Separated Packing Bounds)**:
If `C` is dual-isolated with supports `S_X, S_Z` and corrects `mixedErrorFamily Ω_X Ω_Z` for
nonempty error families `Ω_X, Ω_Z`, then `K * |Ω_X| ≤ q^n` and `K * |Ω_Z| ≤ q^n`. -/
theorem thm_separated_packing {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z)
    (hcorr : Corrects C (mixedErrorFamily Ω_X Ω_Z)) (hΩX : Ω_X.Nonempty) (hΩZ : Ω_Z.Nonempty) :
    Module.finrank ℂ C * Ω_X.card ≤ (Fintype.card F) ^ n ∧
      Module.finrank ℂ C * Ω_Z.card ≤ (Fintype.card F) ^ n :=
  ⟨separated_packing_bit hdual hcorr hΩZ, separated_packing_phase hdual hcorr hΩX⟩

/-! ### 4. Theorem 6.4: Coupled Capacity & Donoho–Stark -/

/-- Dual isolation bounds logical dimension by both support cardinalities:
`Module.finrank ℂ C ≤ S_X.card` and `Module.finrank ℂ C ≤ S_Z.card`. -/
theorem finrank_le_card_of_isDualIsolated {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z) :
    Module.finrank ℂ C ≤ S_X.card ∧ Module.finrank ℂ C ≤ S_Z.card := by
  rw [isDualIsolated_def] at hdual
  exact ⟨(Submodule.finrank_mono hdual.1).trans
      (by rw [compSupportCode_def]; exact finrank_span_image_le S_X compKet),
    (Submodule.finrank_mono hdual.2).trans
      (by rw [fourierSupportCode_def]; exact finrank_span_image_le S_Z fourierVec)⟩

/-- Dual isolation implies `K ^ 2 ≤ |S_X| * |S_Z|` (first inequality of Theorem 6.4). -/
theorem finrank_sq_le_card_mul_card_of_isDualIsolated
    {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z) :
    (Module.finrank ℂ C) ^ 2 ≤ S_X.card * S_Z.card := by
  obtain ⟨hX, hZ⟩ := finrank_le_card_of_isDualIsolated hdual; rw [sq]; exact Nat.mul_le_mul hX hZ

/-- **Theorem 6.4 (Coupled Capacity Bound)**:
If `C` is dual-isolated with supports `S_X, S_Z` and corrects `mixedErrorFamily Ω_X Ω_Z` for
nonempty `Ω_X, Ω_Z`, then `K ^ 2 ≤ |S_X| * |S_Z|`, `K ^ 2 * (|Ω_X| * |Ω_Z|) ≤ (q ^ n) ^ 2`, and
`(K : ℝ) ≤ q ^ n / √(|Ω_X| * |Ω_Z|)`. -/
theorem thm_coupled_capacity {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z)
    (hcorr : Corrects C (mixedErrorFamily Ω_X Ω_Z)) (hΩX : Ω_X.Nonempty) (hΩZ : Ω_Z.Nonempty) :
    (Module.finrank ℂ C) ^ 2 ≤ S_X.card * S_Z.card ∧
      (Module.finrank ℂ C) ^ 2 * (Ω_X.card * Ω_Z.card) ≤ ((Fintype.card F) ^ n) ^ 2 ∧
      (Module.finrank ℂ C : ℝ) ≤
        ((Fintype.card F : ℝ) ^ n) / Real.sqrt ((Ω_X.card : ℝ) * (Ω_Z.card : ℝ)) := by
  obtain ⟨hX, hZ⟩ := thm_separated_packing hdual hcorr hΩX hΩZ
  have hprod : (Module.finrank ℂ C) ^ 2 * (Ω_X.card * Ω_Z.card) ≤ ((Fintype.card F) ^ n) ^ 2 := by
    calc (Module.finrank ℂ C) ^ 2 * (Ω_X.card * Ω_Z.card)
        = (Module.finrank ℂ C * Ω_X.card) * (Module.finrank ℂ C * Ω_Z.card) := by ring
      _ ≤ (Fintype.card F) ^ n * (Fintype.card F) ^ n := Nat.mul_le_mul hX hZ
      _ = ((Fintype.card F) ^ n) ^ 2 := (sq _).symm
  refine ⟨finrank_sq_le_card_mul_card_of_isDualIsolated hdual, hprod, ?_⟩
  have hpos : 0 < (Ω_X.card : ℝ) * (Ω_Z.card : ℝ) := by
    have := hΩX.card_pos; have := hΩZ.card_pos; positivity
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
  have hsq : ((Module.finrank ℂ C : ℝ) * Real.sqrt ((Ω_X.card : ℝ) * (Ω_Z.card : ℝ))) ^ 2 ≤
      ((Fintype.card F : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le]; exact_mod_cast hprod
  exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def dotTraceAddChar (s : Fin n → F) : AddChar (Fin n → F) ℂ where
  toFun x := traceChar F (s ⬝ᵥ x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [dotProduct_add, AddChar.map_add_eq_mul]

private lemma dotTraceAddChar_bijective :
    Function.Bijective (dotTraceAddChar (F := F) (n := n)) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s₁ s₂ h => ?_, ?_⟩
  · have h1 : ∀ x : Fin n → F, traceChar F ((s₁ - s₂) ⬝ᵥ x) = 1 := fun x => by
      have hx : traceChar F (s₁ ⬝ᵥ x) = traceChar F (s₂ ⬝ᵥ x) := congrArg (· x) h
      rw [sub_dotProduct, sub_eq_add_neg, AddChar.map_add_eq_mul, hx, ← traceChar_star,
        traceChar_mul_star]
    have hsum : ∑ x : Fin n → F, traceChar F ((s₁ - s₂) ⬝ᵥ x) = ((Fintype.card F : ℂ) ^ n) := by
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [sum_traceChar_dotProduct] at hsum
    by_cases h0 : s₁ - s₂ = 0
    · exact sub_eq_zero.mp h0
    · simp only [h0, ↓reduceIte] at hsum
      have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := by
        have := Fintype.card_pos (α := F); positivity
      exact False.elim ((by exact_mod_cast hpos.ne' : ((Fintype.card F : ℂ) ^ n) ≠ 0) hsum.symm)
  · simpa [Module.finrank_pi] using LinearEquiv.finrank_eq (AddChar.dftLinearEquiv (Fin n → F) ℂ)

/-- **Donoho–Stark Harmonic Uncertainty Bound (`donoho_stark_dual_isolated`)**:
For any nontrivial dual-isolated code `C ≠ ⊥` with supports `S_X, S_Z`,
`(Fintype.card F) ^ n ≤ S_X.card * S_Z.card` via
`AddChar.card_le_ncard_support_mul_ncard_support_dft`. -/
theorem donoho_stark_dual_isolated {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z : Finset (Fin n → F)} (hC : C ≠ ⊥) (hdual : IsDualIsolated C S_X S_Z) :
    (Fintype.card F) ^ n ≤ S_X.card * S_Z.card := by
  classical
  rw [isDualIsolated_def] at hdual
  obtain ⟨u, huC, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  let f : (Fin n → F) → ℂ := fun x => u x
  have hf : f ≠ 0 := fun h0 => hune (by ext x; exact congrFun h0 x)
  have hds := AddChar.card_le_ncard_support_mul_ncard_support_dft hf
  rw [Fintype.card_fun, Fintype.card_fin] at hds
  have hsuppX : Function.support f ⊆ (S_X : Set (Fin n → F)) := fun x hx => by
    by_contra hxS; exact hx (apply_eq_zero_of_mem_compSupportCode (hdual.1 huC) hxS)
  have hncardX : (Function.support f).ncard ≤ S_X.card :=
    (Set.ncard_le_ncard hsuppX S_X.finite_toSet).trans_eq (Set.ncard_coe_finset S_X)
  have hsuppZ : Function.support (AddChar.dft f) ⊆ dotTraceAddChar '' (S_Z : Set (Fin n → F)) := by
    intro χ hχ; obtain ⟨s, rfl⟩ := dotTraceAddChar_bijective.surjective χ
    refine ⟨s, ?_, rfl⟩; by_contra hsZ; apply hχ
    have hin0 := inner_fourierVec_eq_zero_of_mem_fourierSupportCode (hdual.2 huC) hsZ
    have hdft : ⟪fourierVec s, u⟫_ℂ =
        fourierNormFactor F n * AddChar.dft f (dotTraceAddChar s) := by
      rw [PiLp.inner_apply, AddChar.dft_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change u x * star (fourierVec s x) = fourierNormFactor F n * (traceChar F (s ⬝ᵥ -x) * u x)
      rw [fourierVec_apply, star_mul', star_fourierNormFactor, traceChar_star, dotProduct_neg]; ring
    rw [hin0] at hdft
    have hfnz : fourierNormFactor F n ≠ 0 := fun h0 => by
      have hsq := fourierNormFactor_sq (F := F) n
      rw [h0, zero_mul] at hsq
      have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := by
        have := Fintype.card_pos (α := F); positivity
      exact inv_ne_zero (by exact_mod_cast hpos.ne') hsq.symm
    exact (mul_eq_zero.mp hdft.symm).resolve_left hfnz
  have hncardZ : (Function.support (AddChar.dft f)).ncard ≤ S_Z.card :=
    (Set.ncard_le_ncard hsuppZ (S_Z.finite_toSet.image _)).trans
      ((Set.ncard_image_le S_Z.finite_toSet).trans_eq (Set.ncard_coe_finset S_Z))
  exact hds.trans (Nat.mul_le_mul hncardX hncardZ)

/-- **Subspace Donoho–Stark Trace Bound (`finrank_mul_pow_le_card_mul_card_of_isDualIsolated`)**:
For any dual-isolated code `C` with supports `S_X, S_Z`,
`Module.finrank ℂ C * (Fintype.card F) ^ n ≤ S_X.card * S_Z.card`. -/
theorem finrank_mul_pow_le_card_mul_card_of_isDualIsolated
    {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z) :
    Module.finrank ℂ C * (Fintype.card F) ^ n ≤ S_X.card * S_Z.card := by
  classical
  rw [isDualIsolated_def] at hdual
  let eb := stdOrthonormalBasis ℂ C
  let w : Fin (Module.finrank ℂ C) → EuclideanSpace ℂ (Fin n → F) := fun j => (eb j : _)
  have hw : Orthonormal ℂ w :=
    orthonormal_iff_ite.mpr fun j k => orthonormal_iff_ite.mp eb.orthonormal j k
  have hLHS : ∑ z ∈ S_Z, ∑ j : Fin (Module.finrank ℂ C), ‖⟪fourierVec z, w j⟫_ℂ‖ ^ 2 =
      (Module.finrank ℂ C : ℝ) := by
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin (Module.finrank ℂ C), ∑ z ∈ S_Z, ‖⟪fourierVec z, w j⟫_ℂ‖ ^ 2 = 1 :=
      fun j => by
        simpa [fourierBasis_apply] using sum_norm_sq_inner_basis_of_supp fourierBasis
          (hw.norm_eq_one j) fun z hz => by
            rw [fourierBasis_apply]
            exact inner_fourierVec_eq_zero_of_mem_fourierSupportCode (hdual.2 (eb j).2) hz
    simp [hj]
  have hpt : ∀ z ∈ S_Z, ∑ j : Fin (Module.finrank ℂ C), ‖⟪fourierVec z, w j⟫_ℂ‖ ^ 2 ≤
      (S_X.card : ℝ) / ((Fintype.card F : ℝ) ^ n) := fun z _ => by
    let Pz : EuclideanSpace ℂ (Fin n → F) := ∑ x ∈ S_X, (fourierVec z x) • compKet x
    have hinner_eq : ∀ j : Fin (Module.finrank ℂ C),
        ‖⟪fourierVec z, w j⟫_ℂ‖ ^ 2 = ‖⟪w j, Pz⟫_ℂ‖ ^ 2 := fun j => by
      have heq : ⟪Pz, w j⟫_ℂ = ⟪fourierVec z, w j⟫_ℂ := by
        simp only [Pz, sum_inner, inner_smul_left, inner_compKet_left]; rw [PiLp.inner_apply]
        rw [show ∑ x ∈ S_X, starRingEnd ℂ (fourierVec z x) * w j x =
            ∑ x ∈ S_X, inner ℂ ((fourierVec z).ofLp x) ((w j).ofLp x) from
          Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        refine Finset.sum_subset (Finset.subset_univ S_X) fun x _ hx => ?_
        have hw0 : (w j).ofLp x = 0 := apply_eq_zero_of_mem_compSupportCode (hdual.1 (eb j).2) hx
        simp [hw0]
      rw [← inner_conj_symm (w j) Pz, RCLike.norm_conj, heq]
    simp_rw [hinner_eq]; refine (hw.sum_inner_products_le (s := Finset.univ) (x := Pz)).trans_eq ?_
    have hPz : ⟪Pz, Pz⟫_ℂ = (S_X.card : ℂ) * ((Fintype.card F : ℂ) ^ n)⁻¹ := by
      simp only [Pz, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_compKet,
        Finset.mul_sum]
      have hrow : ∀ x ∈ S_X, ∑ y ∈ S_X, fourierVec z x *
          (starRingEnd ℂ (fourierVec z y) * if y = x then 1 else 0) =
          ((Fintype.card F : ℂ) ^ n)⁻¹ := fun x hx => by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hx, ↓reduceIte]
        rw [fourierVec_apply, starRingEnd_apply, star_mul', star_fourierNormFactor]
        calc fourierNormFactor F n * traceChar F (z ⬝ᵥ x) *
            (fourierNormFactor F n * star (traceChar F (z ⬝ᵥ x)))
            = (fourierNormFactor F n * fourierNormFactor F n) *
                (traceChar F (z ⬝ᵥ x) * star (traceChar F (z ⬝ᵥ x))) := by ring
          _ = ((Fintype.card F : ℂ) ^ n)⁻¹ := by
              rw [fourierNormFactor_sq, traceChar_mul_star, mul_one]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
    have hcast : (((S_X.card : ℝ) / ((Fintype.card F : ℝ) ^ n) : ℝ) : ℂ) =
        (S_X.card : ℂ) * ((Fintype.card F : ℂ) ^ n)⁻¹ := by rw [div_eq_mul_inv]; push_cast; rfl
    rw [inner_self_eq_norm_sq_to_K, ← hcast] at hPz
    change (‖Pz‖ : ℂ) ^ 2 = (((S_X.card : ℝ) / ((Fintype.card F : ℝ) ^ n) : ℝ) : ℂ) at hPz
    rw [← Complex.ofReal_pow] at hPz
    exact Complex.ofReal_injective hPz
  have htot : (Module.finrank ℂ C : ℝ) ≤
      (S_X.card : ℝ) * (S_Z.card : ℝ) / ((Fintype.card F : ℝ) ^ n) :=
    hLHS.symm.le.trans ((Finset.sum_le_sum hpt).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring))
  have hqpos : 0 < (Fintype.card F : ℝ) ^ n := by have := Fintype.card_pos (α := F); positivity
  rw [le_div_iff₀ hqpos] at htot; exact_mod_cast htot

/-! ### 5. Corollary 6.5: Strict Dual-Domain Rate Penalty -/

private lemma logb_finrank_div_nonneg (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))) :
    0 ≤ Real.logb (Fintype.card F) (Module.finrank ℂ C) / n := by
  by_cases hn : n = 0
  · subst hn; simp
  refine div_nonneg ?_ (Nat.cast_nonneg n)
  by_cases hK : Module.finrank ℂ C = 0
  · rw [hK]; simp
  · exact Real.logb_nonneg (by exact_mod_cast Fintype.one_lt_card)
      (by exact_mod_cast Nat.pos_of_ne_zero hK)

/-- **Corollary 6.5 (Strict Dual-Domain Rate Penalty, finite-`n`)**:
For any dual-isolated code `C` correcting `mixedErrorFamily Ω_X Ω_Z` with `n ≥ 1` and nonempty
`Ω_X, Ω_Z`:
1. `log_q K / n ≤ 1 - (log_q |Ω_X| / n + log_q |Ω_Z| / n) / 2`,
2. when `2 ≤ |Ω_X|`, `log_q K / n < 1 - log_q |Ω_Z| / (2 * n)`,
3. when `|Ω_Z| < |Ω_X|`, `log_q K / n < 1 - log_q |Ω_Z| / n`. -/
theorem cor_strict_dual_penalty {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z)
    (hcorr : Corrects C (mixedErrorFamily Ω_X Ω_Z))
    (hn : 1 ≤ n) (hΩX : Ω_X.Nonempty) (hΩZ : Ω_Z.Nonempty) :
    Real.logb (Fintype.card F) (Module.finrank ℂ C) / n ≤
        1 - (Real.logb (Fintype.card F) Ω_X.card / n +
          Real.logb (Fintype.card F) Ω_Z.card / n) / 2 ∧
      (2 ≤ Ω_X.card →
        Real.logb (Fintype.card F) (Module.finrank ℂ C) / n <
          1 - Real.logb (Fintype.card F) Ω_Z.card / (2 * n)) ∧
      (Ω_Z.card < Ω_X.card →
        Real.logb (Fintype.card F) (Module.finrank ℂ C) / n <
          1 - Real.logb (Fintype.card F) Ω_Z.card / n) := by
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < n := by positivity
  have hΩX_pos : (0 : ℝ) < Ω_X.card := Nat.cast_pos.mpr hΩX.card_pos
  have hΩZ_pos : (0 : ℝ) < Ω_Z.card := Nat.cast_pos.mpr hΩZ.card_pos
  have hmain : Real.logb (Fintype.card F) (Module.finrank ℂ C) / n ≤
      1 - (Real.logb (Fintype.card F) Ω_X.card / n +
        Real.logb (Fintype.card F) Ω_Z.card / n) / 2 := by
    by_cases hK0 : Module.finrank ℂ C = 0
    · rw [hK0, Nat.cast_zero, Real.logb_zero, zero_div]
      have hl : ∀ {Ω : Finset (Fin n → F)}, Ω.Nonempty → Real.logb (Fintype.card F) Ω.card ≤ n :=
        fun {Ω} hne => logb_le_of_le_rpow hq1 (Nat.cast_pos.mpr hne.card_pos) (by
          rw [Real.rpow_natCast]
          exact_mod_cast (by simpa [Fintype.card_fun, Fintype.card_fin] using Ω.card_le_univ :
            Ω.card ≤ (Fintype.card F) ^ n))
      linarith [(div_le_one hn_pos).mpr (hl hΩX), (div_le_one hn_pos).mpr (hl hΩZ)]
    · have hK_pos : (0 : ℝ) < Module.finrank ℂ C := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
      have hprod := (thm_coupled_capacity hdual hcorr hΩX hΩZ).2.1
      have hlog : Real.logb (Fintype.card F)
          (((Module.finrank ℂ C : ℝ) ^ 2) * ((Ω_X.card : ℝ) * (Ω_Z.card : ℝ))) ≤ 2 * (n : ℝ) := by
        refine logb_le_of_le_rpow hq1 (by positivity) ?_
        rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, mul_comm 2 n, pow_mul]
        exact_mod_cast hprod
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_mul hΩX_pos.ne' hΩZ_pos.ne'] at hlog
      push_cast at hlog
      have hdiv : (2 * Real.logb (Fintype.card F) (Module.finrank ℂ C) +
          (Real.logb (Fintype.card F) Ω_X.card + Real.logb (Fintype.card F) Ω_Z.card)) /
          (2 * n) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hsplit : (2 * Real.logb (Fintype.card F) (Module.finrank ℂ C) +
          (Real.logb (Fintype.card F) Ω_X.card + Real.logb (Fintype.card F) Ω_Z.card)) / (2 * n) =
          Real.logb (Fintype.card F) (Module.finrank ℂ C) / n +
            (Real.logb (Fintype.card F) Ω_X.card / n +
              Real.logb (Fintype.card F) Ω_Z.card / n) / 2 := by field_simp
      linarith
  refine ⟨hmain, fun h2 => ?_, fun hlt => ?_⟩
  · have hlX_pos : 0 < Real.logb (Fintype.card F) Ω_X.card :=
      Real.logb_pos hq1 (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two h2)
    have hdiv_pos : 0 < (Real.logb (Fintype.card F) Ω_X.card / n) / 2 := by positivity
    linarith [show Real.logb (Fintype.card F) Ω_Z.card / (2 * n) =
      (Real.logb (Fintype.card F) Ω_Z.card / n) / 2 by ring]
  · have hl_lt : Real.logb (Fintype.card F) Ω_Z.card < Real.logb (Fintype.card F) Ω_X.card :=
      Real.strictMonoOn_logb hq1 (Set.mem_Ioi.mpr hΩZ_pos) (Set.mem_Ioi.mpr hΩX_pos)
        (by exact_mod_cast hlt)
    linarith [div_lt_div_of_pos_right hl_lt hn_pos]

private lemma card_mul_card_le_pow_of_sub_inter_subset_zero {S Ω : Finset (Fin n → F)}
    (hsep : ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
      ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) ⊆ {0}) :
    S.card * Ω.card ≤ (Fintype.card F) ^ n := by
  classical
  have hinj : Set.InjOn (fun p : (Fin n → F) × (Fin n → F) => p.1 + p.2)
      ((S ×ˢ Ω : Finset _) : Set ((Fin n → F) × (Fin n → F))) := by
    rintro ⟨s₁, ω₁⟩ h₁ ⟨s₂, ω₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    change s₁ + ω₁ = s₂ + ω₂ at heq
    have hdiff : s₁ - s₂ = ω₂ - ω₁ := by
      calc s₁ - s₂ = (s₁ + ω₁) - (s₂ + ω₂) + (ω₂ - ω₁) := by abel
        _ = ω₂ - ω₁ := by rw [heq, sub_self, zero_add]
    have hseq : s₁ = s₂ := sub_eq_zero.mp (Set.mem_singleton_iff.mp (hsep
      ⟨⟨s₁, h₁.1, s₂, h₂.1, rfl⟩, ⟨ω₂, h₂.2, ω₁, h₁.2, hdiff.symm⟩⟩))
    subst hseq; exact Prod.ext rfl (add_left_cancel heq)
  calc S.card * Ω.card = (S ×ˢ Ω).card := (Finset.card_product S Ω).symm
    _ = ((S ×ˢ Ω).image fun p => p.1 + p.2).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n → F)).card := Finset.card_le_univ _
    _ = (Fintype.card F) ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma finrank_mul_card_mul_card_le_pow {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z)
    (hsepX : ((S_X : Set (Fin n → F)) - (S_X : Set (Fin n → F))) ∩
      ((Ω_X : Set (Fin n → F)) - (Ω_X : Set (Fin n → F))) ⊆ {0})
    (hsepZ : ((S_Z : Set (Fin n → F)) - (S_Z : Set (Fin n → F))) ∩
      ((Ω_Z : Set (Fin n → F)) - (Ω_Z : Set (Fin n → F))) ⊆ {0}) :
    Module.finrank ℂ C * Ω_X.card * Ω_Z.card ≤ (Fintype.card F) ^ n := by
  have hpackX := card_mul_card_le_pow_of_sub_inter_subset_zero hsepX
  have hpackZ := card_mul_card_le_pow_of_sub_inter_subset_zero hsepZ
  have hds := finrank_mul_pow_le_card_mul_card_of_isDualIsolated hdual
  have hq_pos : 0 < (Fintype.card F) ^ n := by have := Fintype.card_pos (α := F); positivity
  refine Nat.le_of_mul_le_mul_right ?_ hq_pos
  calc (Module.finrank ℂ C * Ω_X.card * Ω_Z.card) * (Fintype.card F) ^ n
      = (Module.finrank ℂ C * (Fintype.card F) ^ n) * (Ω_X.card * Ω_Z.card) := by ring
    _ ≤ (S_X.card * S_Z.card) * (Ω_X.card * Ω_Z.card) := Nat.mul_le_mul_right _ hds
    _ = (S_X.card * Ω_X.card) * (S_Z.card * Ω_Z.card) := by ring
    _ ≤ (Fintype.card F) ^ n * (Fintype.card F) ^ n := Nat.mul_le_mul hpackX hpackZ

/-- Under the support non-collision hypotheses of Theorem 6.2, Subspace Donoho–Stark implies
`K * |Ω_X| * |Ω_Z| ≤ q ^ n`, hence strict rate reduction
`log_q K / n < 1 - log_q |Ω_Z| / n` whenever `2 ≤ |Ω_X|`, `Ω_Z.Nonempty`, and `|Ω_Z| < q ^ n`. -/
theorem cor_strict_dual_penalty_of_noncollision {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))}
    {S_X S_Z Ω_X Ω_Z : Finset (Fin n → F)} (hdual : IsDualIsolated C S_X S_Z)
    (hsepX : ((S_X : Set (Fin n → F)) - (S_X : Set (Fin n → F))) ∩
      ((Ω_X : Set (Fin n → F)) - (Ω_X : Set (Fin n → F))) ⊆ {0})
    (hsepZ : ((S_Z : Set (Fin n → F)) - (S_Z : Set (Fin n → F))) ∩
      ((Ω_Z : Set (Fin n → F)) - (Ω_Z : Set (Fin n → F))) ⊆ {0})
    (hn : 1 ≤ n) (hΩX2 : 2 ≤ Ω_X.card) (hΩZ : Ω_Z.Nonempty)
    (hΩZ_lt : Ω_Z.card < (Fintype.card F) ^ n) :
    Module.finrank ℂ C * Ω_X.card * Ω_Z.card ≤ (Fintype.card F) ^ n ∧
      Real.logb (Fintype.card F) (Module.finrank ℂ C) / n <
        1 - Real.logb (Fintype.card F) Ω_Z.card / n := by
  have hprod := finrank_mul_card_mul_card_le_pow hdual hsepX hsepZ
  refine ⟨hprod, ?_⟩
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < n := by positivity
  have hΩZ_pos : (0 : ℝ) < Ω_Z.card := Nat.cast_pos.mpr hΩZ.card_pos
  by_cases hK0 : Module.finrank ℂ C = 0
  · rw [hK0, Nat.cast_zero, Real.logb_zero, zero_div]
    have hqn_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := by positivity
    have hlZ : Real.logb (Fintype.card F) Ω_Z.card < n :=
      (Real.strictMonoOn_logb hq1 (Set.mem_Ioi.mpr hΩZ_pos) (Set.mem_Ioi.mpr hqn_pos)
        (by exact_mod_cast hΩZ_lt)).trans_eq
        (by rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one])
    linarith [(div_lt_one hn_pos).mpr hlZ]
  · have hK_pos : (0 : ℝ) < Module.finrank ℂ C := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
    have hΩX_pos : (0 : ℝ) < Ω_X.card := by positivity
    have hlog : Real.logb (Fintype.card F)
        ((Module.finrank ℂ C : ℝ) * Ω_X.card * Ω_Z.card) ≤ n := by
      refine logb_le_of_le_rpow hq1 (by positivity) ?_; rw [Real.rpow_natCast]; exact_mod_cast hprod
    rw [Real.logb_mul (by positivity) hΩZ_pos.ne', Real.logb_mul hK_pos.ne' hΩX_pos.ne'] at hlog
    have hlX_pos : 0 < Real.logb (Fintype.card F) Ω_X.card :=
      Real.logb_pos hq1 (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hΩX2)
    have hdiv := (div_lt_one hn_pos).mpr (show Real.logb (Fintype.card F) (Module.finrank ℂ C) +
        Real.logb (Fintype.card F) Ω_Z.card < n by linarith)
    rw [add_div] at hdiv; linarith

end DualDomain

section AsymptoticsAndRateTradeoff

/-- **Corollary 6.5 (Asymptotic `Filter.limsup` version)**:
If `(Ω_X n)` and `(Ω_Z n)` grow exponentially with exponents `γ_X` and `γ_Z`, then any sequence of
dual-isolated codes `C n` correcting `mixedErrorFamily (Ω_X n) (Ω_Z n)` satisfies
`limsup_{n → ∞} (log_q K_n / n) ≤ 1 - (γ_X + γ_Z) / 2`. -/
theorem cor_strict_dual_penalty_limsup {F : Type*} [Field F] [Fintype F]
    (C : (n : ℕ) → Submodule ℂ (EuclideanSpace ℂ (Fin n → F)))
    (S_X S_Z Ω_X Ω_Z : (n : ℕ) → Finset (Fin n → F)) {γ_X γ_Z : ℝ}
    (hev : ∀ᶠ n in Filter.atTop, IsDualIsolated (C n) (S_X n) (S_Z n) ∧
      Corrects (C n) (mixedErrorFamily (Ω_X n) (Ω_Z n)) ∧ (Ω_X n).Nonempty ∧ (Ω_Z n).Nonempty)
    (htX : Filter.Tendsto (fun n : ℕ => Real.logb (Fintype.card F) (Ω_X n).card / n)
      Filter.atTop (nhds γ_X))
    (htZ : Filter.Tendsto (fun n : ℕ => Real.logb (Fintype.card F) (Ω_Z n).card / n)
      Filter.atTop (nhds γ_Z)) :
    Filter.limsup (fun n : ℕ => Real.logb (Fintype.card F) (Module.finrank ℂ (C n)) / n)
      Filter.atTop ≤ 1 - (γ_X + γ_Z) / 2 := by
  have hcobdd := Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun n => logb_finrank_div_nonneg (C n))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_eps := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((htX.add htZ).div_const 2)).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hε))
  refine Filter.limsup_le_of_le hcobdd ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev, hev_eps] with n hn h h_eps
  exact (cor_strict_dual_penalty h.1 h.2.1 hn h.2.2.1 h.2.2.2).1.trans h_eps

/-! ### 6. Theorem 6.6: Dual-Domain Rate Tradeoff -/

/-- **Theorem 6.6 (Dual-Domain Rate Tradeoff)**:
Under uniform `t_X`-bit and `t_Z`-phase locality and support non-collision, any dual-isolated code
`C` with supports `S_X, S_Z` satisfies `|S_X| * V_q(n, t_X) ≤ q ^ n`,
`|S_Z| * V_q(n, t_Z) ≤ q ^ n`, `K * V_q(n, t_X) * V_q(n, t_Z) ≤ q ^ n`,
`log_q K / n ≤ 1 - (H_q(t_X / n) + H_q(t_Z / n)) / 2`, and (when `C ≠ ⊥`)
`log_q K / n ≤ 1 - H_q(t_X / n) - H_q(t_Z / n) + 2 * log_q(n + 1) / n`
for `n ≥ 1` and `t_X / n, t_Z / n ≤ 1 - 1/q`. -/
theorem thm_rate_tradeoff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t_X t_Z : ℕ}
    {C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F))} {S_X S_Z : Finset (Fin n → F)}
    (hdual : IsDualIsolated C S_X S_Z)
    (hsepX : ((S_X : Set (Fin n → F)) - (S_X : Set (Fin n → F))) ∩
      ((TauCeti.hammingBall (0 : Fin n → F) t_X : Set (Fin n → F)) -
        (TauCeti.hammingBall (0 : Fin n → F) t_X : Set (Fin n → F))) ⊆ {0})
    (hsepZ : ((S_Z : Set (Fin n → F)) - (S_Z : Set (Fin n → F))) ∩
      ((TauCeti.hammingBall (0 : Fin n → F) t_Z : Set (Fin n → F)) -
        (TauCeti.hammingBall (0 : Fin n → F) t_Z : Set (Fin n → F))) ⊆ {0})
    (hn : 1 ≤ n) (htX : (t_X : ℝ) / n ≤ 1 - 1 / (Fintype.card F : ℝ))
    (htZ : (t_Z : ℝ) / n ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    S_X.card * TauCeti.hammingBallVolume (Fintype.card F) n t_X ≤ (Fintype.card F) ^ n ∧
      S_Z.card * TauCeti.hammingBallVolume (Fintype.card F) n t_Z ≤ (Fintype.card F) ^ n ∧
      Module.finrank ℂ C * TauCeti.hammingBallVolume (Fintype.card F) n t_X *
        TauCeti.hammingBallVolume (Fintype.card F) n t_Z ≤ (Fintype.card F) ^ n ∧
      Real.logb (Fintype.card F) (Module.finrank ℂ C) / n ≤
        1 - (Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n) +
          Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n)) / 2 ∧
      (C ≠ ⊥ →
        Real.logb (Fintype.card F) (Module.finrank ℂ C) / n ≤
          1 - Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n) -
            Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n) +
            2 * Real.logb (Fintype.card F) ((n : ℝ) + 1) / n) := by
  have hpackX : S_X.card * TauCeti.hammingBallVolume (Fintype.card F) n t_X ≤
      (Fintype.card F) ^ n := by
    simpa [TauCeti.card_hammingBall, Fintype.card_fin] using
      card_mul_card_le_pow_of_sub_inter_subset_zero hsepX
  have hpackZ : S_Z.card * TauCeti.hammingBallVolume (Fintype.card F) n t_Z ≤
      (Fintype.card F) ^ n := by
    simpa [TauCeti.card_hammingBall, Fintype.card_fin] using
      card_mul_card_le_pow_of_sub_inter_subset_zero hsepZ
  have hprod : Module.finrank ℂ C * TauCeti.hammingBallVolume (Fintype.card F) n t_X *
      TauCeti.hammingBallVolume (Fintype.card F) n t_Z ≤ (Fintype.card F) ^ n := by
    simpa [TauCeti.card_hammingBall, Fintype.card_fin] using
      finrank_mul_card_mul_card_le_pow hdual hsepX hsepZ
  refine ⟨hpackX, hpackZ, hprod, ?_, fun hC => ?_⟩
  · have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hq_inv : 0 < 1 / (Fintype.card F : ℝ) := by positivity
    have htX_le1 : (t_X : ℝ) / n ≤ 1 := by linarith
    have htZ_le1 : (t_Z : ℝ) / n ≤ 1 := by linarith
    by_cases hK0 : Module.finrank ℂ C = 0
    · rw [hK0, Nat.cast_zero, Real.logb_zero, zero_div]
      linarith [Real.qaryEntropyBase_le_one hq2 (by positivity) htX_le1,
        Real.qaryEntropyBase_le_one hq2 (by positivity) htZ_le1]
    · have hK_pos : (0 : ℝ) < Module.finrank ℂ C := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
      have hvX := rpow_half_qaryEntropyBase_le_hammingBallVolume hq2 hn
        (by exact_mod_cast (div_le_one hn_pos).mp htX_le1)
      have hvZ := rpow_half_qaryEntropyBase_le_hammingBallVolume hq2 hn
        (by exact_mod_cast (div_le_one hn_pos).mp htZ_le1)
      have hrpow_le : (Module.finrank ℂ C : ℝ) *
          (Fintype.card F : ℝ) ^ ((n : ℝ) *
            Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n) / 2) *
          (Fintype.card F : ℝ) ^ ((n : ℝ) *
            Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n) / 2) ≤
          (Fintype.card F : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hvX hK_pos.le) hvZ
          (by positivity) (by positivity)).trans (by exact_mod_cast hprod)
      have hlog := logb_le_of_le_rpow hq1 (by positivity) hrpow_le
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul hK_pos.ne' (by positivity),
        Real.logb_rpow (zero_lt_one.trans hq1) hq1.ne',
        Real.logb_rpow (zero_lt_one.trans hq1) hq1.ne'] at hlog
      have hdiv := (div_le_one hn_pos).mpr hlog
      have hrew : (Real.logb (Fintype.card F) (Module.finrank ℂ C) +
          (n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n) / 2 +
          (n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n) / 2) / n =
          Real.logb (Fintype.card F) (Module.finrank ℂ C) / n +
            (Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n) +
              Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n)) / 2 := by field_simp; ring
      linarith
  · have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hq_inv : 0 < 1 / (Fintype.card F : ℝ) := by positivity
    have htX_le : t_X ≤ n := by
      exact_mod_cast (show (t_X : ℝ) ≤ (n : ℝ) from (div_le_one hn_pos).mp (by linarith))
    have htZ_le : t_Z ≤ n := by
      exact_mod_cast (show (t_Z : ℝ) ≤ (n : ℝ) from (div_le_one hn_pos).mp (by linarith))
    have hK_pos : (0 : ℝ) < Module.finrank ℂ C :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => hC (Submodule.finrank_eq_zero.mp h0))
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hvX : (Fintype.card F : ℝ) ^ ((n : ℝ) *
        Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n)) ≤
        (TauCeti.hammingBallVolume (Fintype.card F) n t_X : ℝ) * ((n : ℝ) + 1) :=
      (div_le_iff₀ hnp1_pos).mp
        (TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume hq2 hn htX_le)
    have hvZ : (Fintype.card F : ℝ) ^ ((n : ℝ) *
        Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n)) ≤
        (TauCeti.hammingBallVolume (Fintype.card F) n t_Z : ℝ) * ((n : ℝ) + 1) :=
      (div_le_iff₀ hnp1_pos).mp
        (TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume hq2 hn htZ_le)
    have hrpow_le : (Module.finrank ℂ C : ℝ) *
        (Fintype.card F : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n)) *
        (Fintype.card F : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n)) ≤
        (Fintype.card F : ℝ) ^ (n : ℝ) * ((n : ℝ) + 1) ^ 2 := by
      calc (Module.finrank ℂ C : ℝ) *
            (Fintype.card F : ℝ) ^ ((n : ℝ) *
              Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n)) *
            (Fintype.card F : ℝ) ^ ((n : ℝ) *
              Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n))
          ≤ (Module.finrank ℂ C : ℝ) *
              ((TauCeti.hammingBallVolume (Fintype.card F) n t_X : ℝ) * ((n : ℝ) + 1)) *
              ((TauCeti.hammingBallVolume (Fintype.card F) n t_Z : ℝ) * ((n : ℝ) + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hvX hK_pos.le) hvZ
              (by positivity) (by positivity)
        _ = ((Module.finrank ℂ C : ℝ) * (TauCeti.hammingBallVolume (Fintype.card F) n t_X : ℝ) *
              (TauCeti.hammingBallVolume (Fintype.card F) n t_Z : ℝ)) * ((n : ℝ) + 1) ^ 2 := by ring
        _ ≤ (Fintype.card F : ℝ) ^ (n : ℝ) * ((n : ℝ) + 1) ^ 2 := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hprod) (by positivity)
    have hlog : Real.logb (Fintype.card F) ((Module.finrank ℂ C : ℝ) *
          (Fintype.card F : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n)) *
          (Fintype.card F : ℝ) ^
            ((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n))) ≤
        Real.logb (Fintype.card F) ((Fintype.card F : ℝ) ^ (n : ℝ) * ((n : ℝ) + 1) ^ 2) :=
      (Real.strictMonoOn_logb hq1).monotoneOn (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) hrpow_le
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul hK_pos.ne' (by positivity),
      Real.logb_rpow (zero_lt_one.trans hq1) hq1.ne',
      Real.logb_rpow (zero_lt_one.trans hq1) hq1.ne',
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow (zero_lt_one.trans hq1) hq1.ne', Real.logb_pow] at hlog
    push_cast at hlog
    have hdiv := (div_le_div_iff_of_pos_right hn_pos).mpr hlog
    have hrew1 : (Real.logb (Fintype.card F) (Module.finrank ℂ C) +
        (n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n) +
        (n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n)) / n =
        Real.logb (Fintype.card F) (Module.finrank ℂ C) / n +
          Real.qaryEntropyBase (Fintype.card F) ((t_X : ℝ) / n) +
          Real.qaryEntropyBase (Fintype.card F) ((t_Z : ℝ) / n) := by field_simp
    have hrew2 : ((n : ℝ) + 2 * Real.logb (Fintype.card F) ((n : ℝ) + 1)) / n =
        1 + 2 * Real.logb (Fintype.card F) ((n : ℝ) + 1) / n := by field_simp
    rw [hrew1, hrew2] at hdiv
    linarith

/-- **Asymptotic Dual-Domain Rate Tradeoff (`thm_rate_tradeoff_limsup`, Theorem 6.6)**:
For any family of nontrivial dual-isolated codes `C n ≠ ⊥` satisfying support non-collision against
`TauCeti.hammingBall (0 : Fin n → F) ⌊δ_X * n⌋₊` and
`TauCeti.hammingBall (0 : Fin n → F) ⌊δ_Z * n⌋₊` with `δ_X, δ_Z ∈ [0, 1 - 1 / q]`,
`limsup_{n → ∞} (log_q K_n / n) ≤ 1 - H_q(δ_X) - H_q(δ_Z)`. -/
theorem thm_rate_tradeoff_limsup {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (C : (n : ℕ) → Submodule ℂ (EuclideanSpace ℂ (Fin n → F)))
    (S_X S_Z : (n : ℕ) → Finset (Fin n → F)) {δ_X δ_Z : ℝ}
    (hδX : δ_X ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ)))
    (hδZ : δ_Z ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ)))
    (hev : ∀ᶠ n in Filter.atTop, C n ≠ ⊥ ∧ IsDualIsolated (C n) (S_X n) (S_Z n) ∧
      ((S_X n : Set (Fin n → F)) - (S_X n : Set (Fin n → F))) ∩
        ((TauCeti.hammingBall (0 : Fin n → F) ⌊δ_X * n⌋₊ : Set (Fin n → F)) -
          (TauCeti.hammingBall (0 : Fin n → F) ⌊δ_X * n⌋₊ : Set (Fin n → F))) ⊆ {0} ∧
      ((S_Z n : Set (Fin n → F)) - (S_Z n : Set (Fin n → F))) ∩
        ((TauCeti.hammingBall (0 : Fin n → F) ⌊δ_Z * n⌋₊ : Set (Fin n → F)) -
          (TauCeti.hammingBall (0 : Fin n → F) ⌊δ_Z * n⌋₊ : Set (Fin n → F))) ⊆ {0}) :
    Filter.limsup (fun n : ℕ => Real.logb (Fintype.card F) (Module.finrank ℂ (C n)) / n)
      Filter.atTop ≤
      1 - Real.qaryEntropyBase (Fintype.card F) δ_X -
        Real.qaryEntropyBase (Fintype.card F) δ_Z := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq2
  have hcobdd := Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun n => logb_finrank_div_nonneg (C n))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_eps := (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (TauCeti.tendsto_logb_hammingBallVolume_div hq2 hδX)).sub
    (TauCeti.tendsto_logb_hammingBallVolume_div hq2 hδZ)).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hε))
  refine Filter.limsup_le_of_le hcobdd ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev, hev_eps] with n hn h h_eps
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfl : ∀ {δ : ℝ}, δ ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ)) →
      (⌊δ * n⌋₊ : ℝ) / n ≤ 1 - 1 / (Fintype.card F : ℝ) := fun {δ} hδ =>
    (div_le_iff₀ hn_pos).mpr
      ((Nat.floor_le (mul_nonneg hδ.1 hn_pos.le)).trans (by nlinarith [hδ.2]))
  have hprod := (thm_rate_tradeoff h.2.1 h.2.2.1 h.2.2.2 hn (hfl hδX) (hfl hδZ)).2.2.1
  have hK_pos : (0 : ℝ) < Module.finrank ℂ (C n) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => h.1 (Submodule.finrank_eq_zero.mp h0))
  have hvX_pos : (0 : ℝ) < TauCeti.hammingBallVolume (Fintype.card F) n ⌊δ_X * n⌋₊ :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos _ n _)
  have hvZ_pos : (0 : ℝ) < TauCeti.hammingBallVolume (Fintype.card F) n ⌊δ_Z * n⌋₊ :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos _ n _)
  have hlog : Real.logb (Fintype.card F)
      ((Module.finrank ℂ (C n) : ℝ) * TauCeti.hammingBallVolume (Fintype.card F) n ⌊δ_X * n⌋₊ *
        TauCeti.hammingBallVolume (Fintype.card F) n ⌊δ_Z * n⌋₊) ≤ n := by
    refine logb_le_of_le_rpow hq1 (by positivity) ?_; rw [Real.rpow_natCast]; exact_mod_cast hprod
  rw [Real.logb_mul (by positivity) hvZ_pos.ne', Real.logb_mul hK_pos.ne' hvX_pos.ne'] at hlog
  have hdiv := (div_le_one hn_pos).mpr hlog
  rw [add_div, add_div] at hdiv; linarith

end AsymptoticsAndRateTradeoff

end Papers.arxiv_2603_22336
