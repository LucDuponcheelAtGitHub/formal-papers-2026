module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hoa Dinh, "Demailly's Conjecture in
   Quantum Language and Its Solution", arXiv:2609.05866 (v2), https://arxiv.org/abs/2609.05866.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05866.CoherentStates
public import Papers.arxiv_2609_05866.SymbolicPowers

import PaperLib.Analysis.MvPolynomial.FischerInner.Orthogonal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Section 1 (Part 4): Coherent Jet Sectors, Emsalem–Iarrobino Bridge, and Coverage

This module formalizes coherent jet subspaces, the Hilbert-space Emsalem–Iarrobino bridge, and
full-coverage characterizations from Section 1 of Trung Hoa Dinh, *Demailly's Conjecture in
Quantum Language and Its Solution* (`arXiv:2609.05866v2`), under standard Lean axioms:

1. **Coherent jet creation and subspaces**: directional creation powers `modeCreationPow`
   (`(a†(ψ))^{d-r}`), the jet synthesis map `modeJetSynthesis`, `coherentJetMap`, and the
   coherent jet sector `coherentJetSector` (`𝒥_d(ψ, m)`), together with its finite-degree
   saturation (`coherentJetSector_eq_top_of_lt`) and condensate occupation-basis span
   (`coherentJetSector_condensate_span`).
2. **Emsalem–Iarrobino inverse-system bridge**: `mem_projPointIdeal_pow_iff_fischerBilin`,
   the single-point and multi-point orthogonal equivalences
   `mem_projPointIdeal_pow_iff_polyState_mem_orthogonal` and
   `mem_fatPointIdeal_iff_polyState_mem_orthogonal`, and the apolar orthogonal characterization
   `fatPointIdeal_apolarOrthogonal_eq_iSup_jet`.
3. **Zero-dark-state / full-coverage equivalences and unit representatives**:
   `eq_zero_of_mem_fatPointIdeal_of_lt`, `fatPointIdeal_deg_eq_zero_iff_jet_eq_top`,
   `jetPolySynthesis`, `fatPointIdeal_deg_eq_zero_iff_surjective_mul`, and normalized projective
   state representatives `unitRepOfProj`.
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial QuantumInformation
open scoped InnerProductSpace Matrix

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Coherent Jet Creation and Subspaces -/

private lemma isHomogeneous_oneParticleLinearForm_pow {n : ℕ} (ψ : OneParticleSpace n)
    (k : ℕ) : (oneParticleLinearForm ψ ^ k).IsHomogeneous k := by
  rw [oneParticleLinearForm_def]
  simpa [one_mul] using (isHomogeneous_linearForm ψ.ofLp).pow k

/-- Directional creation power `(a†(ψ))^{d - r} : ℋ_r →ₗ[ℂ] ℋ_d` for `r ≤ d`. -/
noncomputable def modeCreationPow (n r d : ℕ) (hrd : r ≤ d) (ψ : OneParticleSpace n) :
    BosonicSector n r →ₗ[ℂ] BosonicSector n d :=
  (bosonicCast n (Nat.add_sub_of_le hrd)).toLinearMap ∘ₗ modeCreationIter n r (d - r) ψ

/-- Definitional expansion of `modeCreationPow n r d hrd ψ`. -/
theorem modeCreationPow_def (n r d : ℕ) (hrd : r ≤ d) (ψ : OneParticleSpace n) :
    modeCreationPow n r d hrd ψ =
      (bosonicCast n (Nat.add_sub_of_le hrd)).toLinearMap ∘ₗ modeCreationIter n r (d - r) ψ :=
  (rfl)

/-- Pointwise evaluation of `modeCreationPow n r d hrd ψ`. -/
theorem modeCreationPow_apply (n r d : ℕ) (hrd : r ≤ d) (ψ : OneParticleSpace n)
    (x : BosonicSector n r) :
    modeCreationPow n r d hrd ψ x =
      bosonicCast n (Nat.add_sub_of_le hrd) (modeCreationIter n r (d - r) ψ x) :=
  (rfl)

/-- `modeCreationPow n r d hrd ψ` acts under `U_r` as multiplication by `L_ψ^{d - r}`. -/
theorem modeCreationPow_polyToBosonic (n r d : ℕ) (hrd : r ≤ d) (ψ : OneParticleSpace n)
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ r) :
    modeCreationPow n r d hrd ψ (polyToBosonic n r p) =
      polyToBosonic n d
        ⟨oneParticleLinearForm ψ ^ (d - r) * p.1,
          (mem_homogeneousSubmodule d _).mpr (by
            have h2 := (isHomogeneous_oneParticleLinearForm_pow ψ (d - r)).mul
              ((mem_homogeneousSubmodule r p.1).mp p.2)
            rwa [Nat.sub_add_cancel hrd] at h2)⟩ := by
  simp only [modeCreationPow_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    modeCreationIter_polyToBosonic, bosonicCast_polyToBosonic]

/-- Local coherent jet synthesis channel `ℋ_{min(m, d+1) - 1} →ₗ[ℂ] ℋ_d` at order `m ≥ 1`. -/
noncomputable def modeJetSynthesis (n d m : ℕ) (ψ : OneParticleSpace n) :
    BosonicSector n (min m (d + 1) - 1) →ₗ[ℂ] BosonicSector n d :=
  modeCreationPow n (min m (d + 1) - 1) d (by omega) ψ

/-- Definitional expansion of `modeJetSynthesis n d m ψ`. -/
theorem modeJetSynthesis_def (n d m : ℕ) (ψ : OneParticleSpace n) :
    modeJetSynthesis n d m ψ = modeCreationPow n (min m (d + 1) - 1) d (by omega) ψ :=
  (rfl)

/-- Explicit coherent jet map `(a†(ψ))^{d - m + 1} : ℋ_{m - 1} →ₗ[ℂ] ℋ_d` for `m ≥ 1` and
`d ≥ m - 1`. -/
noncomputable def coherentJetMap (n d m : ℕ) (_hm : 1 ≤ m) (hdm : m - 1 ≤ d)
    (ψ : OneParticleSpace n) : BosonicSector n (m - 1) →ₗ[ℂ] BosonicSector n d :=
  modeCreationPow n (m - 1) d hdm ψ

/-- Definitional expansion of `coherentJetMap n d m hm hdm ψ`. -/
theorem coherentJetMap_def (n d m : ℕ) (hm : 1 ≤ m) (hdm : m - 1 ≤ d)
    (ψ : OneParticleSpace n) :
    coherentJetMap n d m hm hdm ψ = modeCreationPow n (m - 1) d hdm ψ :=
  (rfl)

/-- Coherent jet sector `𝒥_d(ψ, m) ⊆ ℋ_d` of order `m` at mode `ψ` (`⊥` when `m = 0`, and
`Ran[(a†(ψ))^{d - m + 1}]` for `1 ≤ m`). -/
noncomputable def coherentJetSector (n d : ℕ) (ψ : OneParticleSpace n) (m : ℕ) :
    Submodule ℂ (BosonicSector n d) :=
  if m = 0 then ⊥ else LinearMap.range (modeJetSynthesis n d m ψ)

/-- Definitional expansion of `coherentJetSector n d ψ m`. -/
theorem coherentJetSector_def (n d : ℕ) (ψ : OneParticleSpace n) (m : ℕ) :
    coherentJetSector n d ψ m =
      if m = 0 then ⊥ else LinearMap.range (modeJetSynthesis n d m ψ) :=
  (rfl)

/-- At order `m = 0`, the coherent jet sector `𝒥_d(ψ, 0)` is trivial (`⊥`). -/
@[simp, grind =]
theorem coherentJetSector_zero (n d : ℕ) (ψ : OneParticleSpace n) :
    coherentJetSector n d ψ 0 = ⊥ := by
  rw [coherentJetSector_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For `m ≥ 1` and `d ≥ m - 1`, `𝒥_d(ψ, m) = Ran[(a†(ψ))^{d - m + 1} : ℋ_{m - 1} → ℋ_d]`. -/
theorem coherentJetSector_eq_range_coherentJetMap (n d m : ℕ) (hm : 1 ≤ m) (hdm : m - 1 ≤ d)
    (ψ : OneParticleSpace n) :
    coherentJetSector n d ψ m = LinearMap.range (coherentJetMap n d m hm hdm ψ) := by
  have hm0 : m ≠ 0 := by omega
  have hmin : min m (d + 1) - 1 = m - 1 := by omega
  rw [coherentJetSector_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
  ext x
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := (polyToBosonic n (min m (d + 1) - 1)).surjective y
    refine ⟨polyToBosonic n (m - 1) ⟨p.1, hmin ▸ p.2⟩, ?_⟩
    rw [modeJetSynthesis_def, coherentJetMap_def, modeCreationPow_polyToBosonic,
      modeCreationPow_polyToBosonic]
    congr 1
    ext1
    simp [hmin]
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := (polyToBosonic n (m - 1)).surjective y
    refine ⟨polyToBosonic n (min m (d + 1) - 1) ⟨p.1, hmin.symm ▸ p.2⟩, ?_⟩
    rw [modeJetSynthesis_def, coherentJetMap_def, modeCreationPow_polyToBosonic,
      modeCreationPow_polyToBosonic]
    congr 1
    ext1
    simp [hmin]

/-- When `d < m`, every `d`-boson state has total particle number `≤ m - 1`, so
`𝒥_d(ψ, m) = ℋ_d` (`⊤`). -/
theorem coherentJetSector_eq_top_of_lt {n d m : ℕ} (hdm : d < m) (ψ : OneParticleSpace n) :
    coherentJetSector n d ψ m = ⊤ := by
  have hm0 : m ≠ 0 := by omega
  have hmin : min m (d + 1) - 1 = d := by omega
  have hsub : d - (min m (d + 1) - 1) = 0 := by omega
  rw [coherentJetSector_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm0, eq_top_iff]
  intro x _
  obtain ⟨p, rfl⟩ := (polyToBosonic n d).surjective x
  refine ⟨polyToBosonic n (min m (d + 1) - 1) ⟨p.1, hmin.symm ▸ p.2⟩, ?_⟩
  simp only [modeJetSynthesis_def, modeCreationPow_polyToBosonic, hsub, pow_zero, one_mul]

private lemma occupationKet_eq_polyToBosonic (n d : ℕ)
    (α : {α : Fin (n + 1) →₀ ℕ // α.degree = d}) :
    occupationKet n d α =
      polyToBosonic n d
        ⟨((Real.sqrt (multiFactorial α.1 : ℝ) : ℂ)⁻¹) • monomial α.1 1,
          Submodule.smul_mem _ _ ((mem_homogeneousSubmodule d _).mpr
            (isHomogeneous_monomial 1 α.2))⟩ := by
  rw [← fischerBargmann_normalized_monomial n d α, fischerBargmannUnitary_apply]
  congr 1
  ext1
  rw [coe_fischerHomogeneousEquiv_symm_apply]
  rfl

/-- In condensate coordinates `ψ = e_0`, `𝒥_d(e_0, m)` (`1 ≤ m`) is spanned by the occupation
states `{|α⟩ : |α| = d, ∑_{j ≠ 0} α_j ≤ m - 1}`. -/
theorem coherentJetSector_condensate_span (n d m : ℕ) (hm : 1 ≤ m) :
    coherentJetSector n d (EuclideanSpace.single 0 1) m =
      Submodule.span ℂ
        { occupationKet n d α |
          (α : {α : Fin (n + 1) →₀ ℕ // α.degree = d})
            (_ : ∑ j : Fin n, α.1 j.succ ≤ m - 1) } := by
  by_cases hdm : d < m
  · rw [coherentJetSector_eq_top_of_lt hdm, eq_comm, eq_top_iff]
    intro x _
    rw [← (occupationOrthonormalBasis n d).sum_repr x]
    refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hdeg := degree_eq_apply_zero_add_nonZeroDeg α.1
    have hle : ∑ j : Fin n, α.1 j.succ ≤ m - 1 := by
      rw [← nonZeroDeg_def]
      omega
    exact ⟨α, hle, (occupationOrthonormalBasis_apply n d α).symm⟩
  · have hmd : m - 1 ≤ d := by omega
    rw [coherentJetSector_eq_range_coherentJetMap n d m hm hmd]
    have hlin :
        oneParticleLinearForm (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)) = X 0 := by
      rw [oneParticleLinearForm_def, linearForm_def, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    have hXpow : (X (0 : Fin (n + 1)) ^ (d - (m - 1)) : MvPolynomial (Fin (n + 1)) ℂ) =
        monomial (Finsupp.single 0 (d - (m - 1))) 1 := by
      simp [X, monomial_pow]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨q, rfl⟩ := (polyToBosonic n (m - 1)).surjective y
      rw [coherentJetMap_def, modeCreationPow_polyToBosonic]
      set P := X (0 : Fin (n + 1)) ^ (d - (m - 1)) * q.1
      have hPhom : P.IsHomogeneous d := by
        have h1 :
            ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^
              (d - (m - 1))).IsHomogeneous (d - (m - 1)) := by
          have h0 := (isHomogeneous_X ℂ (0 : Fin (n + 1))).pow (d - (m - 1))
          rwa [one_mul] at h0
        have h2 := h1.mul ((mem_homogeneousSubmodule (m - 1) q.1).mp q.2)
        rwa [Nat.sub_add_cancel hmd] at h2
      have hexp : ∀ β ∈ P.support, β.degree = d ∧ nonZeroDeg β ≤ m - 1 := by
        intro β hβ
        have hβdeg : β.degree = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact hPhom (mem_support_iff.mp hβ)
        have hβ' : β ∈
            (monomial (Finsupp.single (0 : Fin (n + 1)) (d - (m - 1))) 1 * q.1).support := by
          simpa [P, hXpow] using hβ
        obtain ⟨δ, hδ, γ, _, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hβ')
        have hδ_eq : δ = Finsupp.single 0 (d - (m - 1)) :=
          Finset.mem_singleton.mp (support_monomial_subset hδ)
        subst hδ_eq
        have h1 := degree_eq_apply_zero_add_nonZeroDeg (Finsupp.single 0 (d - (m - 1)) + γ)
        have hnon : nonZeroDeg (Finsupp.single (0 : Fin (n + 1)) (d - (m - 1)) + γ) =
            nonZeroDeg γ := by
          rw [nonZeroDeg_add, nonZeroDeg_single_zero, zero_add]
        rw [hadd, hβdeg] at h1
        rw [← hadd, Finsupp.add_apply, Finsupp.single_eq_same, hnon] at h1
        rw [← hadd, hnon]
        exact ⟨by rw [hadd, hβdeg], by omega⟩
      have hP_eq :
          (⟨oneParticleLinearForm (EuclideanSpace.single 0 1) ^ (d - (m - 1)) * q.1,
            (mem_homogeneousSubmodule d _).mpr (by
              have h2 := (isHomogeneous_oneParticleLinearForm_pow
                (EuclideanSpace.single 0 1) (d - (m - 1))).mul
                ((mem_homogeneousSubmodule (m - 1) q.1).mp q.2)
              rwa [Nat.sub_add_cancel hmd] at h2)⟩ :
              homogeneousSubmodule (Fin (n + 1)) ℂ d) =
          ∑ β ∈ P.support.attach,
            (P.coeff β.1 * (Real.sqrt (multiFactorial β.1 : ℝ) : ℂ)) •
              ⟨((Real.sqrt (multiFactorial β.1 : ℝ) : ℂ)⁻¹) • monomial β.1 1,
                Submodule.smul_mem _ _ ((mem_homogeneousSubmodule d _).mpr
                  (isHomogeneous_monomial 1 (hexp β.1 β.2).1))⟩ := by
        ext1
        simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [hlin]
        change P = ∑ x ∈ P.support.attach,
          (P.coeff x.1 * (Real.sqrt (multiFactorial x.1 : ℝ) : ℂ)) •
            (((Real.sqrt (multiFactorial x.1 : ℝ) : ℂ)⁻¹) • monomial x.1 (1 : ℂ))
        rw [Finset.sum_attach P.support (fun β ↦
          (P.coeff β * (Real.sqrt (multiFactorial β : ℝ) : ℂ)) •
            (((Real.sqrt (multiFactorial β : ℝ) : ℂ)⁻¹) • monomial β (1 : ℂ)))]
        conv_lhs => rw [P.as_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hs_ne : (Real.sqrt (multiFactorial β : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFactorial_pos β))).ne'
        simp only [mul_assoc, mul_inv_cancel₀ hs_ne, mul_one,
          smul_monomial, smul_eq_mul]
      rw [hP_eq, map_sum]
      refine Submodule.sum_mem _ fun β _ ↦ ?_
      rw [map_smul, ← occupationKet_eq_polyToBosonic n d ⟨β.1, (hexp β.1 β.2).1⟩]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨β.1, (hexp β.1 β.2).1⟩, ?_, rfl⟩
      rw [← nonZeroDeg_def]
      exact (hexp β.1 β.2).2
    · rw [Submodule.span_le]
      rintro _ ⟨α, hαle, rfl⟩
      have hα0 : d - (m - 1) ≤ α.1 0 := by
        have := degree_eq_apply_zero_add_nonZeroDeg α.1
        rw [← nonZeroDeg_def] at hαle
        omega
      let γ : Fin (n + 1) →₀ ℕ := α.1 - Finsupp.single 0 (d - (m - 1))
      have hα_eq : Finsupp.single (0 : Fin (n + 1)) (d - (m - 1)) + γ = α.1 := by
        ext i
        cases i using Fin.cases with
        | zero => simp [γ]; omega
        | succ j => simp [γ, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
      have hγ_deg : γ.degree = m - 1 := by
        have h1 := congrArg Finsupp.degree hα_eq
        rw [map_add, Finsupp.degree_single, α.2] at h1
        omega
      refine ⟨polyToBosonic n (m - 1)
        ⟨((Real.sqrt (multiFactorial α.1 : ℝ) : ℂ)⁻¹) • monomial γ 1,
          Submodule.smul_mem _ _ ((mem_homogeneousSubmodule (m - 1) _).mpr
            (isHomogeneous_monomial 1 hγ_deg))⟩, ?_⟩
      rw [coherentJetMap_def, modeCreationPow_polyToBosonic, occupationKet_eq_polyToBosonic]
      congr 1
      ext1
      dsimp only
      rw [hlin, hXpow, smul_eq_C_mul, mul_left_comm, ← smul_eq_C_mul, monomial_mul_monomial,
        one_mul, hα_eq]

/-! ### 2. Emsalem–Iarrobino Inverse-System Bridge -/

private lemma linearSubst_transpose_linearForm (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (w : Fin (n + 1) → ℂ) :
    linearSubst M.transpose (linearForm w) = linearForm (M *ᵥ w) := by
  simp only [linearForm_def, map_sum, map_mul, algHom_C, algebraMap_eq, linearSubst_X,
    Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← mul_assoc, ← map_mul]
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (w i) (M j i)

private lemma fischerBilin_linearSubst_left (n d : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {g H : MvPolynomial (Fin (n + 1)) ℂ} (hg : g.IsHomogeneous d) (hH : H.IsHomogeneous d) :
    fischerBilin (Fin (n + 1)) ℂ (linearSubst M g) H =
      fischerBilin (Fin (n + 1)) ℂ g (linearSubst M.transpose H) := by
  have hspan : Submodule.span ℂ (Set.range fun w : Fin (n + 1) → ℂ ↦ linearForm w ^ d) =
      homogeneousSubmodule (Fin (n + 1)) ℂ d := by
    rw [← TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule (K := ℂ) Set.univ
      (fun r hr ↦ MvPolynomial.funext fun x ↦ by simpa using hr x trivial) d]
    congr 1
    ext p
    simp [linearForm_def, smul_eq_C_mul]
  have hHmem : H ∈ Submodule.span ℂ (Set.range fun w : Fin (n + 1) → ℂ ↦ linearForm w ^ d) := by
    rw [hspan, mem_homogeneousSubmodule]; exact hH
  refine Submodule.span_induction
    (p := fun H _ ↦ fischerBilin (Fin (n + 1)) ℂ (linearSubst M g) H =
      fischerBilin (Fin (n + 1)) ℂ g (linearSubst M.transpose H))
    (fun _ hw ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by simp [map_add, ih₁, ih₂])
    (fun _ _ _ ih ↦ by simp [map_smul, ih]) hHmem
  rcases hw with ⟨w, rfl⟩
  dsimp only
  rw [map_pow (linearSubst M.transpose), linearSubst_transpose_linearForm,
    fischerBilin_linearForm_pow w (hg.linearSubst M),
    fischerBilin_linearForm_pow (M *ᵥ w) hg, eval_linearSubst]

/-- Apolarity characterization of membership in a power of a projective point ideal
`I(P)^m` in degree `d` via the Fischer bilinear pairing. -/
theorem mem_projPointIdeal_pow_iff_fischerBilin (n d m : ℕ) (hm : 1 ≤ m)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) {P : Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : Projectivization.mk ℂ v hv = P) {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    f ∈ (projPointIdeal P).toIdeal ^ m ↔
      if d < m then f = 0
      else ∀ h ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (m - 1),
        fischerBilin (Fin (n + 1)) ℂ f (linearForm v ^ (d - (m - 1)) * h) = 0 := by
  have hfhom : f.IsHomogeneous d := (mem_homogeneousSubmodule d f).mp hf
  obtain ⟨M, Minv, hMM, hMinvM, hMe0⟩ := exists_inv_matrix_mulVec_single_zero n hv
  rw [projPointIdeal_subst_iff n hMM hMinvM hv hMe0 hP m f,
    mem_projPointIdeal_single_zero_pow_iff]
  split_ifs with hdm
  · refine ⟨fun hall ↦ ?_, fun hf0 α hα ↦ by simp [hf0] at hα⟩
    have hMf0 : linearSubst M f = 0 := by
      ext α
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hcoeff
      have hsupp : α ∈ (linearSubst M f).support := mem_support_iff.mpr hcoeff
      have hm_le := hall α hsupp
      have hdeg : α.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact (hfhom.linearSubst M) (mem_support_iff.mp hsupp)
      have hsplit := degree_eq_apply_zero_add_nonZeroDeg α
      omega
    calc f = linearSubst Minv (linearSubst M f) := by
          rw [← linearSubst_mul_apply, hMM, linearSubst_one, AlgHom.id_apply]
      _ = 0 := by rw [hMf0, map_zero]
  · have hmd : m - 1 ≤ d := by omega
    have hX0 : linearSubst M.transpose (X (0 : Fin (n + 1))) = linearForm v := by
      have h1 : (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) =
          linearForm (Pi.single 0 1) := by
        rw [linearForm_def, Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
      rw [h1, linearSubst_transpose_linearForm, hMe0]
    have hXpow : (X (0 : Fin (n + 1)) ^ (d - (m - 1)) : MvPolynomial (Fin (n + 1)) ℂ) =
        monomial (Finsupp.single 0 (d - (m - 1))) 1 := by
      simp [X, monomial_pow]
    refine ⟨fun hall h hh ↦ ?_, fun horth α hα ↦ ?_⟩
    · let h' : MvPolynomial (Fin (n + 1)) ℂ := linearSubst Minv.transpose h
      have hh' : h'.IsHomogeneous (m - 1) :=
        ((mem_homogeneousSubmodule (m - 1) h).mp hh).linearSubst _
      have htr : linearSubst M.transpose h' = h := by
        rw [← linearSubst_mul_apply, ← Matrix.transpose_mul, hMM, Matrix.transpose_one,
          linearSubst_one, AlgHom.id_apply]
      have hprod_eq : linearForm v ^ (d - (m - 1)) * h =
          linearSubst M.transpose (X 0 ^ (d - (m - 1)) * h') := by
        rw [map_mul, map_pow, hX0, htr]
      have hprod_hom : (X (0 : Fin (n + 1)) ^ (d - (m - 1)) * h').IsHomogeneous d := by
        have h1 :
            ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^
              (d - (m - 1))).IsHomogeneous (d - (m - 1)) := by
          have h0 := (isHomogeneous_X ℂ (0 : Fin (n + 1))).pow (d - (m - 1))
          rwa [one_mul] at h0
        have h2 := h1.mul hh'
        rwa [Nat.sub_add_cancel hmd] at h2
      rw [hprod_eq, ← fischerBilin_linearSubst_left n d M hfhom hprod_hom, fischerBilin_def]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hm_le := hall α hα
      have hdeg : α.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact (hfhom.linearSubst M) (mem_support_iff.mp hα)
      have hsplit := degree_eq_apply_zero_add_nonZeroDeg α
      have hα0_lt : α 0 < d - (m - 1) := by omega
      have hcoeff0 : (X (0 : Fin (n + 1)) ^ (d - (m - 1)) * h').coeff α = 0 := by
        by_contra hne
        obtain ⟨β, hβ, _, _, hadd⟩ :=
          Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr hne))
        have hβ_eq : β = Finsupp.single 0 (d - (m - 1)) :=
          Finset.mem_singleton.mp (support_monomial_subset (hXpow ▸ hβ))
        have h0 := congrArg (fun φ : Fin (n + 1) →₀ ℕ ↦ φ 0) hadd
        simp only [hβ_eq, Finsupp.add_apply, Finsupp.single_eq_same] at h0
        omega
      rw [hcoeff0, mul_zero]
    · by_contra! hlt
      have hdeg : α.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact (hfhom.linearSubst M) (mem_support_iff.mp hα)
      have hsplit := degree_eq_apply_zero_add_nonZeroDeg α
      have hα0_ge : d - (m - 1) ≤ α 0 := by omega
      let γ : Fin (n + 1) →₀ ℕ := α - Finsupp.single 0 (d - (m - 1))
      have hγα : Finsupp.single (0 : Fin (n + 1)) (d - (m - 1)) + γ = α := by
        ext i
        cases i using Fin.cases with
        | zero => simp [γ]; omega
        | succ j => simp [γ, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
      have hγ_deg : γ.degree = m - 1 := by
        have h1 := congrArg Finsupp.degree hγα
        rw [map_add, Finsupp.degree_single, hdeg] at h1
        omega
      let h' : MvPolynomial (Fin (n + 1)) ℂ := monomial γ 1
      have hh' : h'.IsHomogeneous (m - 1) := isHomogeneous_monomial 1 hγ_deg
      let h : MvPolynomial (Fin (n + 1)) ℂ := linearSubst M.transpose h'
      have hh : h ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (m - 1) :=
        (mem_homogeneousSubmodule (m - 1) h).mpr (hh'.linearSubst _)
      have hprod_hom : (X (0 : Fin (n + 1)) ^ (d - (m - 1)) * h').IsHomogeneous d := by
        have h1 :
            ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^
              (d - (m - 1))).IsHomogeneous (d - (m - 1)) := by
          have h0 := (isHomogeneous_X ℂ (0 : Fin (n + 1))).pow (d - (m - 1))
          rwa [one_mul] at h0
        have h2 := h1.mul hh'
        rwa [Nat.sub_add_cancel hmd] at h2
      have h0 := horth h hh
      have hprod_eq : linearForm v ^ (d - (m - 1)) * h =
          linearSubst M.transpose (X 0 ^ (d - (m - 1)) * h') := by
        rw [map_mul, map_pow, hX0]
      rw [hprod_eq, ← fischerBilin_linearSubst_left n d M hfhom hprod_hom] at h0
      have hmon_prod : X (0 : Fin (n + 1)) ^ (d - (m - 1)) * h' = monomial α 1 := by
        rw [hXpow, show h' = monomial γ 1 from rfl, monomial_mul_monomial, one_mul, hγα]
      rw [hmon_prod, fischerBilin_def] at h0
      have hsum_single : ∑ β ∈ (linearSubst M f).support,
          (multiFactorial β : ℂ) * (linearSubst M f).coeff β * (monomial α (1 : ℂ)).coeff β =
          (multiFactorial α : ℂ) * (linearSubst M f).coeff α := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβα; simp [coeff_monomial, Ne.symm hβα]
        · intro hnot; exact False.elim (hnot hα)
      rw [hsum_single, mul_eq_zero] at h0
      rcases h0 with hfac0 | hcoeff0
      · exact Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α) hfac0
      · exact mem_support_iff.mp hα hcoeff0

/-- Single-point Emsalem–Iarrobino equivalence: `f ∈ I([ψ])^m` iff `|Φ_f⟩ ⊥ 𝒥_d(ψ, m)`. -/
theorem mem_projPointIdeal_pow_iff_polyState_mem_orthogonal {n d m : ℕ} (hm : 1 ≤ m)
    {ψ : OneParticleSpace n} (hψ : ψ.ofLp ≠ 0)
    {P : Projectivization ℂ (Fin (n + 1) → ℂ)} (hP : Projectivization.mk ℂ ψ.ofLp hψ = P)
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    f ∈ (projPointIdeal P).toIdeal ^ m ↔ polyState n d f hf ∈ (coherentJetSector n d ψ m)ᗮ := by
  rw [mem_projPointIdeal_pow_iff_fischerBilin n d m hm hψ hP hf]
  split_ifs with hdm
  · rw [coherentJetSector_eq_top_of_lt hdm ψ, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot]
    refine ⟨fun hf0 ↦ ?_, fun hstate ↦ ?_⟩
    · apply (bosonicToPoly n d).injective
      ext1
      rw [bosonicToPoly_polyState, hf0, sharpPoly_zero, map_zero, ZeroMemClass.coe_zero]
    · have h0 :=
          congrArg (fun x ↦ ((bosonicToPoly n d x).1 : MvPolynomial (Fin (n + 1)) ℂ)) hstate
      rw [bosonicToPoly_polyState, map_zero, ZeroMemClass.coe_zero] at h0
      simpa [sharpPoly_sharpPoly, sharpPoly_zero] using congrArg sharpPoly h0
  · have hmd : m - 1 ≤ d := by omega
    rw [coherentJetSector_eq_range_coherentJetMap n d m hm hmd ψ, Submodule.mem_orthogonal']
    constructor
    · intro horth u hu
      rcases hu with ⟨y, rfl⟩
      obtain ⟨h, rfl⟩ := (polyToBosonic n (m - 1)).surjective y
      rw [coherentJetMap_def, modeCreationPow_polyToBosonic, polyState_def, inner_polyToBosonic,
        fischerInner_eq_fischerBilin_map_conj]
      dsimp only
      rw [← sharpPoly_def, sharpPoly_sharpPoly, oneParticleLinearForm_def]
      exact horth h.1 h.2
    · intro horth h hh
      have h0 := horth (coherentJetMap n d m hm hmd ψ (polyToBosonic n (m - 1) ⟨h, hh⟩))
        ⟨polyToBosonic n (m - 1) ⟨h, hh⟩, rfl⟩
      rw [coherentJetMap_def, modeCreationPow_polyToBosonic, polyState_def, inner_polyToBosonic,
        fischerInner_eq_fischerBilin_map_conj] at h0
      dsimp only at h0
      rwa [← sharpPoly_def, sharpPoly_sharpPoly, oneParticleLinearForm_def] at h0

/-- **Hilbert-space Emsalem–Iarrobino bridge**: for `P_i = [ψ_i]` and `m_i ≥ 1`,
`f ∈ I(m)_d ↔ |Φ_f⟩ ⊥ ∑_i 𝒥_d(ψ_i, m_i)`. -/
theorem mem_fatPointIdeal_iff_polyState_mem_orthogonal {n d : ℕ} {ι : Type*}
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i)
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    f ∈ fatPointIdeal P m ↔
      polyState n d f hf ∈ (⨆ i : ι, coherentJetSector n d (ψ i) (m i))ᗮ := by
  rw [fatPointIdeal_def, Ideal.mem_iInf, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  exact forall_congr' fun i ↦
    mem_projPointIdeal_pow_iff_polyState_mem_orthogonal (hm i) (hψ i) (hP i) hf

/-- **Apolar orthogonal complement of `I(m)_d`**: for `P_i = [ψ_i]` and `m_i ≥ 1`, the apolar
orthogonal complement in `S_d` of `I(m)_d` is the image under `U_d⁻¹` of `⨆_i 𝒥_d(ψ_i, m_i)`. -/
theorem fatPointIdeal_apolarOrthogonal_eq_iSup_jet {n d : ℕ} {ι : Type*}
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) :
    { q : homogeneousSubmodule (Fin (n + 1)) ℂ d |
        ∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d,
          f ∈ fatPointIdeal P m → fischerBilin (Fin (n + 1)) ℂ f q.1 = 0 } =
      ((⨆ i : ι, coherentJetSector n d (ψ i) (m i)).map (bosonicToPoly n d).toLinearMap :
        Set (homogeneousSubmodule (Fin (n + 1)) ℂ d)) := by
  let J : Submodule ℂ (BosonicSector n d) := ⨆ i : ι, coherentJetSector n d (ψ i) (m i)
  have hchar : ∀ q : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      (∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d,
        f ∈ fatPointIdeal P m → fischerBilin (Fin (n + 1)) ℂ f q.1 = 0) ↔
      polyToBosonic n d q ∈ Jᗮᗮ := by
    intro q
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hq x hx
      obtain ⟨g, rfl⟩ := (polyToBosonic n d).surjective x
      let f := sharpPoly g.1
      have hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d :=
        (mem_homogeneousSubmodule d _).mpr
          (isHomogeneous_sharpPoly ((mem_homogeneousSubmodule d g.1).mp g.2))
      have hstate : polyState n d f hf = polyToBosonic n d g := by
        rw [polyState_def]
        congr 1
        ext1
        simp [f, sharpPoly_sharpPoly]
      have hf_mem : f ∈ fatPointIdeal P m :=
        (mem_fatPointIdeal_iff_polyState_mem_orthogonal hψ hP hm hf).mpr (hstate ▸ hx)
      have hfb := hq f hf hf_mem
      rwa [inner_polyToBosonic, fischerInner_eq_fischerBilin_map_conj, ← sharpPoly_def]
    · intro hq f hf hf_mem
      have hstate_mem : polyState n d f hf ∈ Jᗮ :=
        (mem_fatPointIdeal_iff_polyState_mem_orthogonal hψ hP hm hf).mp hf_mem
      have h0 := hq (polyState n d f hf) hstate_mem
      rw [polyState_def, inner_polyToBosonic, fischerInner_eq_fischerBilin_map_conj] at h0
      dsimp only at h0
      rwa [← sharpPoly_def, sharpPoly_sharpPoly] at h0
  rw [Submodule.orthogonal_orthogonal] at hchar
  ext q
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe, hchar q]
  refine ⟨fun hq ↦ ⟨polyToBosonic n d q, hq, ?_⟩, fun ⟨x, hx, hxq⟩ ↦ ?_⟩
  · rw [← polyToBosonic_symm, LinearEquiv.symm_apply_apply]
  · have hqx : polyToBosonic n d q = x := by
      rw [← hxq, ← polyToBosonic_symm, LinearEquiv.apply_symm_apply]
    rwa [hqx]

/-! ### 3. Full-Coverage Equivalences and Unit Representatives -/

/-- Any degree-`d` homogeneous polynomial in `fatPointIdeal P m` vanishes if `d < m i` for some
index `i` with `1 ≤ m i`. -/
theorem eq_zero_of_mem_fatPointIdeal_of_lt {n d : ℕ} {ι : Type*}
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)} {m : ι → ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d)
    (hfI : f ∈ fatPointIdeal P m) (i : ι) (hmi : 1 ≤ m i) (hdm : d < m i) : f = 0 := by
  have hf_pow : f ∈ (projPointIdeal (P i)).toIdeal ^ m i := (mem_fatPointIdeal_iff.mp hfI) i
  have hiff := mem_projPointIdeal_pow_iff_fischerBilin n d (m i) hmi (P i).rep_ne_zero
    (P i).mk_rep hf
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hdm h] at hiff
  exact hiff.mp hf_pow

/-- **Zero-dark-state characterization**: `I(m)_d = 0` holds iff the coherent jet sectors
`𝒥_d(ψ_i, m_i)` span the full `d`-boson sector `ℋ_d`. -/
theorem fatPointIdeal_deg_eq_zero_iff_jet_eq_top {n d : ℕ} {ι : Type*}
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d, f ∈ fatPointIdeal P m → f = 0) ↔
      (⨆ i : ι, coherentJetSector n d (ψ i) (m i) = ⊤) := by
  let J : Submodule ℂ (BosonicSector n d) := ⨆ i : ι, coherentJetSector n d (ψ i) (m i)
  rw [← Submodule.orthogonal_eq_bot_iff (K := J), Submodule.eq_bot_iff]
  constructor
  · intro hvanish x hx
    let g := bosonicToPoly n d x
    let f := sharpPoly g.1
    have hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d :=
      (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_sharpPoly ((mem_homogeneousSubmodule d g.1).mp g.2))
    have hstate : polyState n d f hf = x := by
      apply (bosonicToPoly n d).injective
      ext1
      rw [bosonicToPoly_polyState]
      simp [f, g, sharpPoly_sharpPoly]
    have hfI : f ∈ fatPointIdeal P m :=
      (mem_fatPointIdeal_iff_polyState_mem_orthogonal hψ hP hm hf).mpr (hstate ▸ hx)
    have hf0 : f = 0 := hvanish f hf hfI
    apply (bosonicToPoly n d).injective
    ext1
    have hg0 : g.1 = 0 := by
      calc g.1 = sharpPoly (sharpPoly g.1) := (sharpPoly_sharpPoly g.1).symm
        _ = sharpPoly f := rfl
        _ = 0 := by rw [hf0, sharpPoly_zero]
    simpa [g] using hg0
  · intro hbot f hf hfI
    have hmem : polyState n d f hf ∈ Jᗮ :=
      (mem_fatPointIdeal_iff_polyState_mem_orthogonal hψ hP hm hf).mp hfI
    have h0 := hbot (polyState n d f hf) hmem
    have h1 := congrArg (fun x ↦ ((bosonicToPoly n d x).1 : MvPolynomial (Fin (n + 1)) ℂ)) h0
    rw [bosonicToPoly_polyState, map_zero, ZeroMemClass.coe_zero] at h1
    simpa [sharpPoly_sharpPoly, sharpPoly_zero] using congrArg sharpPoly h1

/-- Polynomial jet synthesis map `(Π i, S_{m_i - 1}) →ₗ[ℂ] S_d`, sending `(h_i)` to
`∑ i, L_{ψ_i}^{d - (m_i - 1)} * h_i`. -/
noncomputable def jetPolySynthesis (n d : ℕ) {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hdm : ∀ i, m i - 1 ≤ d) (ψ : ι → OneParticleSpace n) :
    (Π i, homogeneousSubmodule (Fin (n + 1)) ℂ (m i - 1)) →ₗ[ℂ]
      homogeneousSubmodule (Fin (n + 1)) ℂ d where
  toFun h :=
    ⟨∑ i, oneParticleLinearForm (ψ i) ^ (d - (m i - 1)) * (h i).1,
      Submodule.sum_mem _ fun i _ ↦ (mem_homogeneousSubmodule d _).mpr (by
        have h2 := (isHomogeneous_oneParticleLinearForm_pow (ψ i) (d - (m i - 1))).mul
          ((mem_homogeneousSubmodule (m i - 1) (h i).1).mp (h i).2)
        rwa [Nat.sub_add_cancel (hdm i)] at h2)⟩
  map_add' h₁ h₂ := Subtype.ext <| by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c h := Subtype.ext <| by
    simp [smul_eq_C_mul, mul_left_comm, Finset.mul_sum]

/-- Underlying polynomial value of `jetPolySynthesis n d m hdm ψ h`. -/
@[simp, grind =]
theorem coe_jetPolySynthesis_apply (n d : ℕ) {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hdm : ∀ i, m i - 1 ≤ d) (ψ : ι → OneParticleSpace n)
    (h : Π i, homogeneousSubmodule (Fin (n + 1)) ℂ (m i - 1)) :
    (jetPolySynthesis n d m hdm ψ h : MvPolynomial (Fin (n + 1)) ℂ) =
      ∑ i, oneParticleLinearForm (ψ i) ^ (d - (m i - 1)) * (h i).1 :=
  (rfl)

/-- Surjectivity of `jetPolySynthesis` is equivalent to every degree-`d` homogeneous polynomial
belonging to `∑ i, L_{ψ_i}^{d - (m_i - 1)} S_{m_i - 1}`. -/
theorem surjective_jetPolySynthesis_iff (n d : ℕ) {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hdm : ∀ i, m i - 1 ≤ d) (ψ : ι → OneParticleSpace n) :
    Function.Surjective (jetPolySynthesis n d m hdm ψ) ↔
      ∀ g ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d,
        ∃ h : Π i, homogeneousSubmodule (Fin (n + 1)) ℂ (m i - 1),
          g = ∑ i, oneParticleLinearForm (ψ i) ^ (d - (m i - 1)) * (h i).1 := by
  constructor
  · intro hsurj g hg
    obtain ⟨h, hh⟩ := hsurj ⟨g, hg⟩
    exact ⟨h, (congrArg Subtype.val hh).symm⟩
  · intro hcov g
    obtain ⟨h, hh⟩ := hcov g.1 g.2
    exact ⟨h, Subtype.ext hh.symm⟩

/-- Under `U_d`, the span `⨆ i, 𝒥_d(ψ_i, m_i)` equals the image of
`LinearMap.range (jetPolySynthesis n d m hdm ψ)`. -/
theorem iSup_coherentJetSector_eq_map_range_jetPolySynthesis (n d : ℕ) {ι : Type*} [Fintype ι]
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) (ψ : ι → OneParticleSpace n) :
    (⨆ i : ι, coherentJetSector n d (ψ i) (m i)) =
      (LinearMap.range (jetPolySynthesis n d m hdm ψ)).map (polyToBosonic n d).toLinearMap := by
  classical
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i x hx ↦ ?_
    rw [coherentJetSector_eq_range_coherentJetMap n d (m i) (hm i) (hdm i) (ψ i)] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := (polyToBosonic n (m i - 1)).surjective y
    refine ⟨jetPolySynthesis n d m hdm ψ (Pi.single i q),
      ⟨Pi.single i q, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, coherentJetMap_def, modeCreationPow_polyToBosonic]
    congr 1
    ext1
    simp only [coe_jetPolySynthesis_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    have hpoly : jetPolySynthesis n d m hdm ψ h =
        ∑ i : ι, ⟨oneParticleLinearForm (ψ i) ^ (d - (m i - 1)) * (h i).1,
          (mem_homogeneousSubmodule d _).mpr (by
            have h2 := (isHomogeneous_oneParticleLinearForm_pow (ψ i) (d - (m i - 1))).mul
              ((mem_homogeneousSubmodule (m i - 1) (h i).1).mp (h i).2)
            rwa [Nat.sub_add_cancel (hdm i)] at h2)⟩ := by
      ext1
      simp
    rw [LinearEquiv.coe_toLinearMap, hpoly, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    refine le_iSup (fun j ↦ coherentJetSector n d (ψ j) (m j)) i ?_
    rw [coherentJetSector_eq_range_coherentJetMap n d (m i) (hm i) (hdm i) (ψ i)]
    refine ⟨polyToBosonic n (m i - 1) (h i), ?_⟩
    rw [coherentJetMap_def, modeCreationPow_polyToBosonic]

/-- When `1 ≤ m_i` and `m_i - 1 ≤ d` for all `i`, `I(m)_d = 0` holds iff `jetPolySynthesis` is
surjective. -/
theorem fatPointIdeal_deg_eq_zero_iff_surjective_mul {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    (∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d, f ∈ fatPointIdeal P m → f = 0) ↔
      Function.Surjective (jetPolySynthesis n d m hdm ψ) := by
  rw [fatPointIdeal_deg_eq_zero_iff_jet_eq_top hψ hP hm,
    iSup_coherentJetSector_eq_map_range_jetPolySynthesis n d hm hdm ψ,
    ← LinearMap.range_eq_top]
  constructor
  · intro htop
    rw [eq_top_iff]
    intro p _
    have hp : polyToBosonic n d p ∈
        (LinearMap.range (jetPolySynthesis n d m hdm ψ)).map (polyToBosonic n d).toLinearMap :=
      htop ▸ Submodule.mem_top
    obtain ⟨q, hq, hqp⟩ := Submodule.mem_map.mp hp
    rwa [← (polyToBosonic n d).injective hqp]
  · intro hrange
    rw [hrange, Submodule.map_top, LinearEquiv.range]

/-- Normalized one-particle representative `|ψ_P⟩` in `OneParticleSpace n` for a projective
point `P : ℙ^n(ℂ)`. -/
noncomputable def unitRepOfProj {n : ℕ} (P : Projectivization ℂ (Fin (n + 1) → ℂ)) :
    OneParticleSpace n :=
  ((‖(WithLp.equiv 2 (Fin (n + 1) → ℂ)).symm P.rep‖ : ℂ)⁻¹) •
    (WithLp.equiv 2 (Fin (n + 1) → ℂ)).symm P.rep

/-- Definitional expansion of `unitRepOfProj P`. -/
theorem unitRepOfProj_def {n : ℕ} (P : Projectivization ℂ (Fin (n + 1) → ℂ)) :
    unitRepOfProj P =
      ((‖(WithLp.equiv 2 (Fin (n + 1) → ℂ)).symm P.rep‖ : ℂ)⁻¹) •
        (WithLp.equiv 2 (Fin (n + 1) → ℂ)).symm P.rep :=
  (rfl)

private lemma symm_rep_ne_zero {n : ℕ} (P : Projectivization ℂ (Fin (n + 1) → ℂ)) :
    (WithLp.equiv 2 (Fin (n + 1) → ℂ)).symm P.rep ≠ 0 := fun h0 ↦ P.rep_ne_zero <| by
  have h1 := congrArg (WithLp.equiv 2 (Fin (n + 1) → ℂ)) h0
  simpa using h1

/-- The coordinate vector `(unitRepOfProj P).ofLp` is nonzero. -/
theorem unitRepOfProj_ofLp_ne_zero {n : ℕ} (P : Projectivization ℂ (Fin (n + 1) → ℂ)) :
    (unitRepOfProj P).ofLp ≠ 0 := by
  have hnorm_ne : (‖(WithLp.equiv 2 (Fin (n + 1) → ℂ)).symm P.rep‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (symm_rep_ne_zero P))
  rw [unitRepOfProj_def, WithLp.ofLp_smul]
  exact smul_ne_zero (inv_ne_zero hnorm_ne) P.rep_ne_zero

/-- `unitRepOfProj P` is a normalized one-particle quantum state (`‖unitRepOfProj P‖ = 1`). -/
theorem isNormalizedState_unitRepOfProj {n : ℕ} (P : Projectivization ℂ (Fin (n + 1) → ℂ)) :
    IsNormalizedState (unitRepOfProj P) := by
  have hnorm_ne : ‖(WithLp.equiv 2 (Fin (n + 1) → ℂ)).symm P.rep‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (symm_rep_ne_zero P)
  rw [isNormalizedState_iff, unitRepOfProj_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnorm_ne]

/-- Projectively, `[unitRepOfProj P] = P`. -/
@[simp, grind =]
theorem mk_unitRepOfProj_eq {n : ℕ} (P : Projectivization ℂ (Fin (n + 1) → ℂ)) :
    Projectivization.mk ℂ (unitRepOfProj P).ofLp (unitRepOfProj_ofLp_ne_zero P) = P := by
  conv_rhs => rw [← P.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(‖(WithLp.equiv 2 (Fin (n + 1) → ℂ)).symm P.rep‖ : ℂ)⁻¹, ?_⟩
  rw [unitRepOfProj_def, WithLp.ofLp_smul]
  rfl

end Papers.arxiv_2609_05866
