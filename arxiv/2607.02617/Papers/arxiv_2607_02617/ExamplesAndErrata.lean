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

public import Papers.arxiv_2607_02617.RiccatiCorrespondence
public import Papers.arxiv_2607_02617.MatoneFormula
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cross-Ratio Partial Integration Case Studies (SI Section SIV)

Complete formalization of the two concrete cross-ratio reduction case studies of Section SIV
(`N = 5` and `N = 13` modular networks, including conserved cross-ratios, dimension accounting,
functional independence, and Watanabe-Strogatz dimensional reduction) under standard Lean axioms
(`arXiv:2607.02617v1`, SI Sec. SIV). Compiled-source discrepancy counterexamples are formalized in
`Papers/arxiv-2607.02617/ErrataCounterexamples.lean`.
-/

public section
namespace Papers.arxiv_2607_02617
open Complex Matrix
open scoped ComplexConjugate

/-! ### Shared Riccati, cross-ratio, and Watanabe-Strogatz lift lemmas -/

private lemma eqOn_Icc_of_deriv_zero_complex {g : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hg : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt g 0 (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, g t = g 0 := fun t ht ↦
  (convex_Icc (-a) a).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hg s hs).differentiableWithinAt) (fun s hs ↦ by
      rw [(hg s hs).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc (by linarith)) s hs)]
      ext; simp) ht ⟨by linarith, by linarith⟩

private lemma conj_mul_self_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) : conj w * w = 1 := by
  rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, hw, one_pow, ofReal_one]

private lemma kuramotoComplexVec_eq_riccati_of_motif {V : Type*} [Fintype V]
    {A : Matrix V V ℂ} {ω : V → ℝ} {C : Finset V} {𝒜 : V → ℂ} {Ω : ℝ}
    (hM : IsCrossRatioMotif A ω C 𝒜) (hdiag : ∀ j ∈ C, A j j = I * (ω j : ℂ) / 2)
    (hΩ : ∀ j ∈ C, ω j - 2 * (𝒜 j).im = Ω) (q : ℝ → ℂ) (t : ℝ) {z : V → ℂ}
    (hq : q t = ∑ k : V, 𝒜 k * z k) {j : V} (hj : j ∈ C) (hzj : ‖z j‖ = 1) :
    kuramotoComplexVec A z j = riccatiVec q Ω t (z j) := by
  classical
  have hp : kuramotoOrderField A z j = q t + (A j j - 𝒜 j) * z j := by
    rw [kuramotoOrderField_apply, hq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k ↦ 𝒜 k * z k) (Finset.mem_univ j),
      Finset.sum_congr rfl fun k hk ↦ congrArg (· * z k) (if hkC : k ∈ C then
        hM.internal_coupling j hj k hkC (Finset.ne_of_mem_erase hk).symm else
        hM.external_coupling j hj k hkC)]; ring
  have hfreq : (A j j - 𝒜 j) - conj (A j j - 𝒜 j) = I * (Ω : ℂ) := by
    rw [map_sub, sub_sub_sub_comm, hdiag j hj, ← hΩ j hj, Complex.sub_conj, Complex.sub_conj]
    simp; ring
  rw [kuramotoComplexVec_apply, riccatiVec_apply, hp]; simp only [map_add, map_mul]
  linear_combination z j * hfreq - conj (A j j - 𝒜 j) * z j * (conj_mul_self_of_norm_one hzj)

private lemma isCrossRatioMotif_crossRatio_conserved {V : Type*} [Fintype V]
    {A : Matrix V V ℂ} {ω : V → ℝ} {C : Finset V} {𝒜 : V → ℂ} {Ω : ℝ}
    (hM : IsCrossRatioMotif A ω C 𝒜) (hdiag : ∀ j ∈ C, A j j = I * (ω j : ℂ) / 2)
    (hΩ : ∀ j ∈ C, ω j - 2 * (𝒜 j).im = Ω) {z : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
    (hz0 : ∀ j : V, ‖z 0 j‖ = 1) (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V, HasDerivWithinAt
      (fun s ↦ z s j) (kuramotoComplexVec A (z t) j) (Set.Icc (-a) a) t)
    {p₁ p₂ p₃ p₄ : V} (hp₁ : p₁ ∈ C) (hp₂ : p₂ ∈ C) (hp₃ : p₃ ∈ C) (hp₄ : p₄ ∈ C)
    (hz32 : z 0 p₃ ≠ z 0 p₂) (hz41 : z 0 p₄ ≠ z 0 p₁) : ∀ t ∈ Set.Icc (-a) a,
      oscillatorCrossRatio p₁ p₂ p₃ p₄ (z t) = oscillatorCrossRatio p₁ p₂ p₃ p₄ (z 0) := by
  have hnorm := norm_eq_one_of_kuramotoComplexVec A ha hz hz0
  have hz_cont : ContinuousOn z (Set.Icc (-a) a) :=
    continuousOn_pi.mpr fun k t ht ↦ (hz t ht k).continuousWithinAt
  let q : ℝ → ℂ := fun s ↦ ∑ k : V, 𝒜 k * z s k
  let num : ℝ → ℂ := fun s ↦ (z s p₃ - z s p₁) * (z s p₄ - z s p₂)
  let den : ℝ → ℂ := fun s ↦ (z s p₃ - z s p₂) * (z s p₄ - z s p₁)
  let S : ℝ → ℂ := fun s ↦ 2 * I * (Ω : ℂ) - conj (q s) * (z s p₁ + z s p₂ + z s p₃ + z s p₄)
  have hdiff : ∀ u ∈ C, ∀ v ∈ C, ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt (fun s ↦ z s u - z s v)
      ((I * (Ω : ℂ) - conj (q t) * (z t u + z t v)) * (z t u - z t v)) (Set.Icc (-a) a) t :=
    fun u hu v hv t ht ↦ (((hz t ht u).congr_deriv (kuramotoComplexVec_eq_riccati_of_motif hM hdiag
      hΩ q t rfl hu (hnorm t ht u))).sub ((hz t ht v).congr_deriv
      (kuramotoComplexVec_eq_riccati_of_motif hM hdiag hΩ q t rfl hv (hnorm t ht v)))).congr_deriv
      (by simp only [riccatiVec_apply]; ring)
  have hnum : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt num (S t * num t) (Set.Icc (-a) a) t :=
    fun t ht ↦ ((hdiff p₃ hp₃ p₁ hp₁ t ht).fun_mul (hdiff p₄ hp₄ p₂ hp₂ t ht)).congr_deriv
      (by dsimp only [S, num]; ring)
  have hden : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt den (S t * den t) (Set.Icc (-a) a) t :=
    fun t ht ↦ ((hdiff p₃ hp₃ p₂ hp₂ t ht).fun_mul (hdiff p₄ hp₄ p₁ hp₁ t ht)).congr_deriv
      (by dsimp only [S, den]; ring)
  have hle : -a ≤ a := by linarith
  have hSExt : Continuous fun s ↦ S (Set.projIcc (-a) a hle s) := (by dsimp only [S, q]; fun_prop :
      ContinuousOn S (Set.Icc (-a) a)).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc (-a) a hle s).2
  have hden_ne : ∀ t ∈ Set.Icc (-a) a, den t ≠ 0 := fun t ht h0 ↦ by
    have hc := eqOn_Icc_of_deriv_zero_complex ha (fun r hr ↦ ((hden r hr).fun_mul (by
      simpa only [Set.projIcc_of_mem hle hr] using
        (hSExt.integral_hasStrictDerivAt 0 r).hasDerivAt.hasDerivWithinAt :
        HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, S (Set.projIcc (-a) a hle s))
          (S r) (Set.Icc (-a) a) r).neg.cexp).congr_deriv (by ring)) t ht
    simp only [Pi.neg_apply, intervalIntegral.integral_same, neg_zero, exp_zero, mul_one, h0,
      zero_mul] at hc
    exact mul_ne_zero (sub_ne_zero.mpr hz32) (sub_ne_zero.mpr hz41) hc.symm
  exact fun t ht ↦ by simpa only [oscillatorCrossRatio_apply, num, den] using
    eqOn_Icc_of_deriv_zero_complex ha (fun r hr ↦ ((hnum r hr).fun_div (hden r hr)
      (hden_ne r hr)).congr_deriv (by have hd := hden_ne r hr; field_simp [hd]; ring)) t ht

private lemma wsMap_norm_and_deriv {Z ζ F : ℝ → ℂ} {Ω : ℝ} {w : ℂ} {s : Set ℝ} {t : ℝ}
    (hZ_norm : ‖Z t‖ < 1) (hζ_norm : ‖ζ t‖ = 1) (hw_norm : ‖w‖ = 1)
    (hZ : HasDerivWithinAt Z (riccatiVec F Ω t (Z t)) s t)
    (hζ : HasDerivWithinAt ζ ((I * (Ω : ℂ) + F t * conj (Z t) - conj (F t) * Z t) * ζ t) s t) :
    ‖wsMap (Z t) (ζ t) w‖ = 1 ∧ HasDerivWithinAt (fun r ↦ wsMap (Z r) (ζ r) w)
        (riccatiVec F Ω t (wsMap (Z t) (ζ t) w)) s t := by
  let D : ℂ := 1 + ζ t * conj (Z t) * w
  have hden_ne : D ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    simp [hζ_norm, hw_norm] at hn; linarith
  refine ⟨?_, ?_⟩
  · rw [wsMap_apply, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden_ne)]
    have hid : ‖D‖ ^ 2 - ‖ζ t * w + Z t‖ ^ 2 = (1 - ‖Z t‖ ^ 2) * (1 - ‖ζ t * w‖ ^ 2) := by
      rw [show D = 1 + conj (Z t) * (ζ t * w) by dsimp [D]; ring]
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im,
        conj_re, conj_im, one_re, one_im]; ring
    rw [show ‖ζ t * w‖ = 1 by simp [hζ_norm, hw_norm], one_pow, sub_self, mul_zero] at hid
    nlinarith [norm_nonneg D, norm_nonneg (ζ t * w + Z t)]
  have hconjZ : HasDerivWithinAt (fun r ↦ conj (Z r)) (conj (riccatiVec F Ω t (Z t))) s t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t hZ
  refine ((((hζ.mul_const w).add hZ).fun_div (((hζ.fun_mul hconjZ).mul_const w).const_add 1)
    hden_ne).congr (fun r _ ↦ wsMap_apply (Z r) (ζ r) w)
    (wsMap_apply (Z t) (ζ t) w)).congr_deriv ?_
  simp only [wsMap_apply, riccatiVec_apply, Pi.add_apply]
  change _ / D ^ 2 = F t + I * (Ω : ℂ) * ((ζ t * w + Z t) / D) -
    conj (F t) * ((ζ t * w + Z t) / D) ^ 2
  rw [eq_comm, eq_div_iff (pow_ne_zero 2 hden_ne), sub_mul, add_mul, mul_div_assoc', div_pow,
    mul_div_assoc', sq D, ← mul_assoc (_ / D) D D, div_mul_cancel₀ _ hden_ne, ← sq D,
    div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]
  simp only [D, map_sub, map_add, map_mul, map_pow, conj_I, conj_ofReal, conj_conj]; ring

private lemma wsMap_cluster_hasDerivWithinAt {V : Type*} [Fintype V]
    {A : Matrix V V ℂ} {ω : V → ℝ} {C : Finset V} {𝒜 : V → ℂ} {Ω : ℝ}
    (hM : IsCrossRatioMotif A ω C 𝒜) (hdiag : ∀ j ∈ C, A j j = I * (ω j : ℂ) / 2)
    (hΩ : ∀ j ∈ C, ω j - 2 * (𝒜 j).im = Ω) {Z ζ F : ℝ → ℂ} {s : Set ℝ} {t : ℝ} {w : ℂ}
    (hlift : HasDerivWithinAt (fun r ↦ wsMap (Z r) (ζ r) w)
      (riccatiVec F Ω t (wsMap (Z t) (ζ t) w)) s t) {z : ℝ → V → ℂ}
    (hF_eq : F t = ∑ k : V, 𝒜 k * z t k) {j : V} (hj : j ∈ C) (hz_norm : ‖z t j‖ = 1)
    (hzj : ∀ r, z r j = wsMap (Z r) (ζ r) w) :
    HasDerivWithinAt (fun r ↦ z r j) (kuramotoComplexVec A (z t) j) s t := by
  rw [show (fun r ↦ z r j) = fun r ↦ wsMap (Z r) (ζ r) w from funext hzj]
  exact hlift.congr_deriv
    (by rw [kuramotoComplexVec_eq_riccati_of_motif hM hdiag hΩ F t hF_eq hj hz_norm, hzj t])

private lemma cr4_inj {V : Type*} {a b c d : V} {z z' : V → ℂ} {S : Finset V}
    (hS : Set.InjOn z (S : Set V)) (ha : z a = z' a) (hb : z b = z' b) (hc : z c = z' c)
    (hda : z d ≠ z a) (hd'a : z' d ≠ z' a)
    (hcr : oscillatorCrossRatio a b c d z = oscillatorCrossRatio a b c d z')
    (haS : a ∈ S := by decide) (hbS : b ∈ S := by decide) (hcS : c ∈ S := by decide)
    (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide) (hca : c ≠ a := by decide) :
    z d = z' d := by
  rw [oscillatorCrossRatio_def, oscillatorCrossRatio_def, ← ha, ← hb, ← hc] at hcr
  have heq := (Field.crossRatio_swap_pairs (z a) (z d) (z b) (z c)).trans
    (hcr.trans (Field.crossRatio_swap_pairs (z a) (z' d) (z b) (z c)).symm)
  simp only [Field.crossRatio_def] at heq; have hbc0 := hS.ne hbS hcS hbc
  rw [div_eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hda) (sub_ne_zero.mpr hbc0.symm))
    (mul_ne_zero (sub_ne_zero.mpr (ha ▸ hd'a)) (sub_ne_zero.mpr hbc0.symm))] at heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (z d - z' d) * ((z a - z b) * (z c - z a) *
    (z c - z b)) = 0 by linear_combination -heq)).resolve_right (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (hS.ne haS hbS hab)) (sub_ne_zero.mpr (hS.ne hcS haS hca)))
    (sub_ne_zero.mpr hbc0.symm)))

private lemma cr4_inj_pair {V : Type*} {a b c d : V} {z z' : V → ℂ} {S : Finset V}
    (hz : Set.InjOn z (S : Set V)) (hz' : Set.InjOn z' (S : Set V))
    (ha : z a = z' a) (hb : z b = z' b) (hc : z c = z' c)
    (hcr : oscillatorCrossRatio a b c d z = oscillatorCrossRatio a b c d z')
    (haS : a ∈ S := by decide) (hbS : b ∈ S := by decide) (hcS : c ∈ S := by decide)
    (hdS : d ∈ S := by decide) (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide)
    (hca : c ≠ a := by decide) (hda : d ≠ a := by decide) : z d = z' d :=
  cr4_inj hz ha hb hc (hz.ne hdS haS hda) (hz'.ne hdS haS hda) hcr haS hbS hcS hab hbc hca

/-! ### 1. SI Section SIV, Example S3 (`N = 5` modular network) -/

/-- Cross-ratio motif vertex set `𝒞_1 = {1, 2, 3, 4}` (0-indexed `{0, 1, 2, 3}`) of Example S3. -/
def example1CrossRatioSet : Finset (Fin 5) := {0, 1, 2, 3}
/-- Non-integrable vertex set `𝒫 = {5}` (0-indexed `{4}`) of Example S3. -/
def example1NonIntegrableSet : Finset (Fin 5) := {4}
/-- Natural frequencies `ω_j` of Example S3 (`ω_j = ω_1 + 2 Im(𝒜_j - 𝒜_1)` on `𝒞_1`, `ω` on `𝒫`). -/
noncomputable def example1NatFreq (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) (j : Fin 5) : ℝ :=
  if j.1 < 4 then ω₁ + 2 * (𝒜 j - 𝒜 0).im else ω
theorem example1NatFreq_def (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) :
    example1NatFreq ω₁ ω 𝒜 = fun j ↦ if j.1 < 4 then ω₁ + 2 * (𝒜 j - 𝒜 0).im else ω := by rfl
@[simp] theorem example1NatFreq_apply (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) (j : Fin 5) :
    example1NatFreq ω₁ ω 𝒜 j = if j.1 < 4 then ω₁ + 2 * (𝒜 j - 𝒜 0).im else ω := by rfl
/-- Effective natural frequency `Ω = ω_1 - 2 Im(𝒜_1)` of `𝒞_1` in Example S3. -/
noncomputable def example1EffectiveFreq (ω₁ : ℝ) (𝒜 : Fin 5 → ℂ) : ℝ := ω₁ - 2 * (𝒜 0).im
theorem example1EffectiveFreq_def (ω₁ : ℝ) (𝒜 : Fin 5 → ℂ) :
    example1EffectiveFreq ω₁ 𝒜 = ω₁ - 2 * (𝒜 0).im := by rfl
/-- Complex weight matrix `A` of the `N = 5` network in Example S3. -/
noncomputable def example1Matrix (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) (A₅ : Fin 4 → ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun j k ↦ if j = k then I * (example1NatFreq ω₁ ω 𝒜 j : ℂ) / 2
    else if hk : k.1 < 4 then if j.1 < 4 then 𝒜 k else A₅ ⟨k.1, hk⟩ else 𝒜 4
theorem example1Matrix_def (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) (A₅ : Fin 4 → ℂ) :
    example1Matrix ω₁ ω 𝒜 A₅ = Matrix.of fun j k ↦ if j = k then
      I * (example1NatFreq ω₁ ω 𝒜 j : ℂ) / 2
      else if hk : k.1 < 4 then if j.1 < 4 then 𝒜 k else A₅ ⟨k.1, hk⟩ else 𝒜 4 := by rfl
/-- Reduced coupling function `F(Z, ζ, z_5)` of Example S3. -/
noncomputable def example1ReducedF (𝒜 : Fin 5 → ℂ) (Z ζ z₅ : ℂ) (w : Fin 4 → ℂ) : ℂ :=
  𝒜 4 * z₅ + ∑ k : Fin 4, 𝒜 (Fin.castSucc k) * wsMap Z ζ (w k)
theorem example1ReducedF_def (𝒜 : Fin 5 → ℂ) (Z ζ z₅ : ℂ) (w : Fin 4 → ℂ) : example1ReducedF 𝒜
    Z ζ z₅ w = 𝒜 4 * z₅ + ∑ k : Fin 4, 𝒜 (Fin.castSucc k) * wsMap Z ζ (w k) := by rfl
/-- Reduced coupling function `G(Z, ζ; w)` of Example S3. -/
noncomputable def example1ReducedG (A₅ : Fin 4 → ℂ) (Z ζ : ℂ) (w : Fin 4 → ℂ) : ℂ :=
  ∑ k : Fin 4, A₅ k * wsMap Z ζ (w k)
theorem example1ReducedG_def (A₅ : Fin 4 → ℂ) (Z ζ : ℂ) (w : Fin 4 → ℂ) :
    example1ReducedG A₅ Z ζ w = ∑ k : Fin 4, A₅ k * wsMap Z ζ (w k) := by rfl

private lemma mem_example1CrossRatioSet_iff (j : Fin 5) :
    j ∈ example1CrossRatioSet ↔ j.1 < 4 := by fin_cases j <;> simp [example1CrossRatioSet]
private lemma example1_diag {ω₁ ω : ℝ} {𝒜 : Fin 5 → ℂ} {A₅ : Fin 4 → ℂ} (j : Fin 5) :
    example1Matrix ω₁ ω 𝒜 A₅ j j = I * (example1NatFreq ω₁ ω 𝒜 j : ℂ) / 2 := by
  simp [example1Matrix]
private lemma example1_shifted_freq {ω₁ ω : ℝ} {𝒜 : Fin 5 → ℂ} {j : Fin 5}
    (hj : j ∈ example1CrossRatioSet) :
    example1NatFreq ω₁ ω 𝒜 j - 2 * (𝒜 j).im = example1EffectiveFreq ω₁ 𝒜 := by
  rw [mem_example1CrossRatioSet_iff] at hj; simp [example1EffectiveFreq_def, hj]; ring

/-- Motif conditions 2.1–2.3 hold on `𝒞_1 = {1, 2, 3, 4}` for `example1Matrix`. -/
theorem example1_isCrossRatioMotif (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) (A₅ : Fin 4 → ℂ) :
    IsCrossRatioMotif (example1Matrix ω₁ ω 𝒜 A₅) (example1NatFreq ω₁ ω 𝒜)
      example1CrossRatioSet 𝒜 where
  internal_coupling j hj k hk hjk := by
    rw [mem_example1CrossRatioSet_iff] at hj hk; simp [example1Matrix, hjk, hj, hk]
  external_coupling j hj k hk := by
    rw [mem_example1CrossRatioSet_iff] at hj hk; have hne : j ≠ 4 := Fin.ne_of_val_ne (by omega)
    obtain rfl : k = 4 := Fin.ext (by omega); simp [example1Matrix, hne]
  shifted_freq_eq _ hj _ hk := by rw [example1_shifted_freq hj, example1_shifted_freq hk]

/-- Cross-ratio `c_{1234}(z) = oscillatorCrossRatio 0 1 2 3 z` is conserved along trajectories
of `example1Matrix` on `𝕋^5`. -/
theorem example1_crossRatio_conserved (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) (A₅ : Fin 4 → ℂ)
    {z : ℝ → Fin 5 → ℂ} {a : ℝ} (ha : 0 < a) (hz0 : ∀ j : Fin 5, ‖z 0 j‖ = 1)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : Fin 5, HasDerivWithinAt (fun s ↦ z s j)
      (kuramotoComplexVec (example1Matrix ω₁ ω 𝒜 A₅) (z t) j) (Set.Icc (-a) a) t)
    (hdist : Set.InjOn (z 0) example1CrossRatioSet) : ∀ t ∈ Set.Icc (-a) a,
      oscillatorCrossRatio 0 1 2 3 (z t) = oscillatorCrossRatio 0 1 2 3 (z 0) :=
  isCrossRatioMotif_crossRatio_conserved (example1_isCrossRatioMotif _ _ _ _)
    (fun j _ ↦ example1_diag j) (fun _ hj ↦ example1_shifted_freq hj) ha hz0 hz (by decide)
    (by decide) (by decide) (by decide) (hdist.ne (by decide) (by decide) (by decide))
    (hdist.ne (by decide) (by decide) (by decide))

/-- Non-integrable singleton self-interaction identity
`∑_{k ∈ {5}} (A_{5k} z_k - conj(A_{5k}) conj(z_k) z_5^2) = i ω z_5`. -/
theorem example1_nonIntegrable_diag_term (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) (A₅ : Fin 4 → ℂ)
    {z : Fin 5 → ℂ} (hz4 : ‖z 4‖ = 1) : ∑ k ∈ example1NonIntegrableSet,
      (example1Matrix ω₁ ω 𝒜 A₅ 4 k * z k - conj (example1Matrix ω₁ ω 𝒜 A₅ 4 k) *
        conj (z k) * z 4 ^ 2) = I * (ω : ℂ) * z 4 := by
  simp only [example1NonIntegrableSet, Finset.sum_singleton, example1_diag,
    show example1NatFreq ω₁ ω 𝒜 4 = ω from rfl, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]
  linear_combination (I * (ω : ℂ) / 2 * z 4) * (conj_mul_self_of_norm_one hz4)

/-- Lifting reduced `(Z, ζ, z_5)` dynamics (`n = 4` real degrees of freedom) to the full `N = 5`
complex Kuramoto system of Example S3. -/
theorem example1_reduced_dynamics_lift (ω₁ ω : ℝ) (𝒜 : Fin 5 → ℂ) (A₅ : Fin 4 → ℂ)
    {w : Fin 4 → ℂ} (hw : ∀ k : Fin 4, ‖w k‖ = 1) {s : Set ℝ} {Z ζ z₅ : ℝ → ℂ}
    (hZ_norm : ∀ t ∈ s, ‖Z t‖ < 1) (hζ_norm : ∀ t ∈ s, ‖ζ t‖ = 1)
    (hz₅_norm : ∀ t ∈ s, ‖z₅ t‖ = 1)
    (hZ : ∀ t ∈ s, HasDerivWithinAt Z (I * (example1EffectiveFreq ω₁ 𝒜 : ℂ) * Z t +
      example1ReducedF 𝒜 (Z t) (ζ t) (z₅ t) w -
      conj (example1ReducedF 𝒜 (Z t) (ζ t) (z₅ t) w) * Z t ^ 2) s t)
    (hζ : ∀ t ∈ s, HasDerivWithinAt ζ ((I * (example1EffectiveFreq ω₁ 𝒜 : ℂ) +
      example1ReducedF 𝒜 (Z t) (ζ t) (z₅ t) w * conj (Z t) -
      conj (example1ReducedF 𝒜 (Z t) (ζ t) (z₅ t) w) * Z t) * ζ t) s t)
    (hz₅ : ∀ t ∈ s, HasDerivWithinAt z₅ (I * (ω : ℂ) * z₅ t + example1ReducedG A₅ (Z t) (ζ t) w -
      conj (example1ReducedG A₅ (Z t) (ζ t) w) * z₅ t ^ 2) s t) :
    let z : ℝ → Fin 5 → ℂ := fun t j ↦
      if h : j.1 < 4 then wsMap (Z t) (ζ t) (w ⟨j.1, h⟩) else z₅ t
    ∀ t ∈ s, (∀ j : Fin 5, ‖z t j‖ = 1) ∧ ∀ j : Fin 5, HasDerivWithinAt (fun r ↦ z r j)
      (kuramotoComplexVec (example1Matrix ω₁ ω 𝒜 A₅) (z t) j) s t := by
  intro z t ht
  let F : ℝ → ℂ := fun r ↦ example1ReducedF 𝒜 (Z r) (ζ r) (z₅ r) w
  have hF_eq : F t = ∑ k : Fin 5, 𝒜 k * z t k := by
    rw [Fin.sum_univ_castSucc, add_comm]
    exact congrArg₂ (· + ·) (by simp [z]) (Finset.sum_congr rfl fun k _ ↦ by simp [z, k.2])
  have hlift := fun k : Fin 4 ↦ wsMap_norm_and_deriv (F := F) (hZ_norm t ht) (hζ_norm t ht) (hw k)
    ((hZ t ht).congr_deriv (by simp only [riccatiVec_apply, F]; ring)) (hζ t ht)
  have hnorm_all : ∀ j : Fin 5, ‖z t j‖ = 1 := fun j ↦ by
    dsimp only [z]; split_ifs with hj; exacts [(hlift ⟨j.1, hj⟩).1, hz₅_norm t ht]
  refine ⟨hnorm_all, fun j ↦ ?_⟩
  by_cases hj : j.1 < 4
  · exact wsMap_cluster_hasDerivWithinAt (example1_isCrossRatioMotif _ _ _ _)
      (fun i _ ↦ example1_diag i) (fun _ hi ↦ example1_shifted_freq hi) (hlift ⟨j.1, hj⟩).2
      hF_eq ((mem_example1CrossRatioSet_iff j).mpr hj) (hnorm_all j) fun _ ↦ dite_eq_left hj
  · obtain rfl : j = 4 := Fin.ext (by omega)
    have hz4 : ∀ r, z r 4 = z₅ r := fun _ ↦ dite_eq_right (by simp)
    have hdiag4 := example1_nonIntegrable_diag_term ω₁ ω 𝒜 A₅ (z := z t) (hz4 t ▸ hz₅_norm t ht)
    simp only [example1NonIntegrableSet, Finset.sum_singleton, hz4] at hdiag4
    rw [show (fun r ↦ z r 4) = z₅ from funext hz4]; refine (hz₅ t ht).congr_deriv ?_
    have hG : (∑ i : Fin 4, example1Matrix ω₁ ω 𝒜 A₅ 4 (Fin.castSucc i) * z t (Fin.castSucc i)) =
        example1ReducedG A₅ (Z t) (ζ t) w := by
      rw [example1ReducedG_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [example1Matrix, Fin.ne_of_gt (show i.castSucc < 4 from i.2), i.2, z]
    rw [kuramotoComplexVec_apply, kuramotoOrderField_apply, Fin.sum_univ_castSucc, hG,
      show (Fin.last 4 : Fin 5) = 4 from rfl, hz4, map_add, map_mul]
    linear_combination -hdiag4

/-- Canonical vertex motif partition `P = {𝒞_1, 𝒫}` (`m = 0, c = 1`) of Example S3. -/
def example1Partition : VertexMotifPartition (Fin 5) 0 1 where
  monomialPart := Fin.elim0; crossRatioPart _ := example1CrossRatioSet
  nonIntegrablePart := example1NonIntegrableSet; disjoint_monomial τ := Fin.elim0 τ
  disjoint_crossRatio γ₁ γ₂ h := absurd (Subsingleton.elim γ₁ γ₂) h
  disjoint_monomial_crossRatio τ := Fin.elim0 τ; disjoint_monomial_nonIntegrable τ := Fin.elim0 τ
  disjoint_crossRatio_nonIntegrable _ := by decide
  mem_parts v := by fin_cases v <;> simp [example1CrossRatioSet, example1NonIntegrableSet]
  monomialPart_nonempty τ := Fin.elim0 τ; four_le_crossRatioCard _ := by decide

/-- Dimension accounting `n = 4` (`3` for `(Z, φ)` plus `1` for `θ_5`) and `q = 1` conserved
cross-ratio summing to `N = 5` in Example S3. -/
theorem example1_dim_count :
    let n := 3 * 1 + example1NonIntegrableSet.card; let q := example1CrossRatioSet.card - 3
    Disjoint example1CrossRatioSet example1NonIntegrableSet ∧
      example1CrossRatioSet ∪ example1NonIntegrableSet = Finset.univ ∧
      example1CrossRatioSet.card = 4 ∧ example1NonIntegrableSet.card = 1 ∧
      n = 4 ∧ q = 1 ∧ n + q = Fintype.card (Fin 5) :=
  ⟨example1Partition.disjoint_crossRatio_nonIntegrable 0,
    by ext v; fin_cases v <;> simp [example1CrossRatioSet, example1NonIntegrableSet],
    by decide, by decide, by decide, by decide, by decide⟩

/-- Functional independence in Example S3: agreeing on the distinct anchors `{0, 1, 2}`, the
conserved cross-ratio `c_{0,1,2,3}` (away from the `z 3 = z 0` pole), and `𝒫 = {4}` uniquely
determines `z : Fin 5 → ℂ`. -/
theorem example1_crossRatio_injective {z z' : Fin 5 → ℂ}
    (hdist : Set.InjOn z ({0, 1, 2} : Finset (Fin 5)))
    (hanc : ∀ j ∈ ({0, 1, 2} : Finset (Fin 5)), z j = z' j) (hz3 : z 3 ≠ z 0) (hz'3 : z' 3 ≠ z' 0)
    (hcr : oscillatorCrossRatio 0 1 2 3 z = oscillatorCrossRatio 0 1 2 3 z')
    (hz4 : z 4 = z' 4) : z = z' := by
  have h3 := cr4_inj hdist (hanc 0 (by decide)) (hanc 1 (by decide)) (hanc 2 (by decide))
    hz3 hz'3 hcr
  ext j; fin_cases j <;> first | (apply hanc; decide) | assumption

/-! ### 2. SI Section SIV, Example S4 (`N = 13` modular network) -/

/-- First cross-ratio motif vertex set `𝒞_1 = {1..4}` (0-indexed `{0..3}`) of Example S4. -/
def example2C1 : Finset (Fin 13) := {0, 1, 2, 3}
/-- Second cross-ratio motif vertex set `𝒞_2 = {5..10}` (0-indexed `{4..9}`) of Example S4. -/
def example2C2 : Finset (Fin 13) := {4, 5, 6, 7, 8, 9}
/-- Non-integrable vertex set `𝒫 = {11, 12, 13}` (0-indexed `{10, 11, 12}`) of Example S4. -/
def example2P : Finset (Fin 13) := {10, 11, 12}

/-- Canonical vertex motif partition `P = {𝒞_1, 𝒞_2, 𝒫}` (`m = 0, c = 2`) of Example S4. -/
def example2Partition : VertexMotifPartition (Fin 13) 0 2 where
  monomialPart := Fin.elim0; crossRatioPart γ := if γ = 0 then example2C1 else example2C2
  nonIntegrablePart := example2P; disjoint_monomial τ := Fin.elim0 τ
  disjoint_crossRatio γ₁ γ₂ h := by revert h; fin_cases γ₁ <;> fin_cases γ₂ <;> decide
  disjoint_monomial_crossRatio τ := Fin.elim0 τ; disjoint_monomial_nonIntegrable τ := Fin.elim0 τ
  disjoint_crossRatio_nonIntegrable γ := by fin_cases γ <;> decide
  mem_parts v := by fin_cases v <;> simp [example2C1, example2C2, example2P]
  monomialPart_nonempty τ := Fin.elim0 τ; four_le_crossRatioCard γ := by fin_cases γ <;> decide

/-- Natural frequencies `ω_j` of Example S4. -/
noncomputable def example2NatFreq (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (j : Fin 13) : ℝ := if j.1 < 4 then ω₁ + 2 * (𝒜₁ j - 𝒜₁ 0).im
  else if j.1 < 10 then ω₅ + 2 * (𝒜₂ j - 𝒜₂ 4).im else ωP ⟨j.1 - 10, by omega⟩
theorem example2NatFreq_def (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ) :
    example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂ = fun j ↦ if j.1 < 4 then ω₁ + 2 * (𝒜₁ j - 𝒜₁ 0).im
      else if j.1 < 10 then ω₅ + 2 * (𝒜₂ j - 𝒜₂ 4).im else ωP ⟨j.1 - 10, by omega⟩ := by rfl
@[simp] theorem example2NatFreq_apply (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (j : Fin 13) : example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂ j = if j.1 < 4 then ω₁ + 2 * (𝒜₁ j - 𝒜₁ 0).im
      else if j.1 < 10 then ω₅ + 2 * (𝒜₂ j - 𝒜₂ 4).im else ωP ⟨j.1 - 10, by omega⟩ := by rfl
/-- Effective natural frequency `Ω_1 = ω_1 - 2 Im(𝒜_{1, 1})` of `𝒞_1` in Example S4. -/
noncomputable def example2EffectiveFreq1 (ω₁ : ℝ) (𝒜₁ : Fin 13 → ℂ) : ℝ := ω₁ - 2 * (𝒜₁ 0).im
theorem example2EffectiveFreq1_def (ω₁ : ℝ) (𝒜₁ : Fin 13 → ℂ) :
    example2EffectiveFreq1 ω₁ 𝒜₁ = ω₁ - 2 * (𝒜₁ 0).im := by rfl
/-- Effective natural frequency `Ω_2 = ω_5 - 2 Im(𝒜_{2, 5})` of `𝒞_2` in Example S4. -/
noncomputable def example2EffectiveFreq2 (ω₅ : ℝ) (𝒜₂ : Fin 13 → ℂ) : ℝ := ω₅ - 2 * (𝒜₂ 4).im
theorem example2EffectiveFreq2_def (ω₅ : ℝ) (𝒜₂ : Fin 13 → ℂ) :
    example2EffectiveFreq2 ω₅ 𝒜₂ = ω₅ - 2 * (𝒜₂ 4).im := by rfl
/-- Complex weight matrix `A` (`13 × 13`) of Example S4. -/
noncomputable def example2Matrix (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (AP : Fin 3 → Fin 13 → ℂ) : Matrix (Fin 13) (Fin 13) ℂ := Matrix.of fun j k ↦
  if j = k then I * (example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂ j : ℂ) / 2
  else if j.1 < 4 then 𝒜₁ k else if j.1 < 10 then 𝒜₂ k else AP ⟨j.1 - 10, by omega⟩ k
theorem example2Matrix_def (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (AP : Fin 3 → Fin 13 → ℂ) : example2Matrix ω₁ ω₅ ωP 𝒜₁ 𝒜₂ AP = Matrix.of fun j k ↦
      if j = k then I * (example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂ j : ℂ) / 2 else if j.1 < 4 then 𝒜₁ k
      else if j.1 < 10 then 𝒜₂ k else AP ⟨j.1 - 10, by omega⟩ k := by rfl
@[simp] theorem example2Matrix_apply (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (AP : Fin 3 → Fin 13 → ℂ) (j k : Fin 13) : example2Matrix ω₁ ω₅ ωP 𝒜₁ 𝒜₂ AP j k =
      if j = k then I * (example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂ j : ℂ) / 2 else if j.1 < 4 then 𝒜₁ k
      else if j.1 < 10 then 𝒜₂ k else AP ⟨j.1 - 10, by omega⟩ k := by rfl
/-- Reduced coupling function `F_1(Z, ζ, z_𝒫)` driving `(Z_1, ζ_1)` in Example S4. -/
noncomputable def example2ReducedF1 (𝒜₁ : Fin 13 → ℂ) (Z₁ ζ₁ Z₂ ζ₂ : ℂ) (zP : Fin 3 → ℂ)
    (w₁ : Fin 4 → ℂ) (w₂ : Fin 6 → ℂ) : ℂ := (∑ k : Fin 3, 𝒜₁ ⟨k.1 + 10, by omega⟩ * zP k) +
  (∑ k : Fin 4, 𝒜₁ ⟨k.1, by omega⟩ * wsMap Z₁ ζ₁ (w₁ k)) +
  (∑ k : Fin 6, 𝒜₁ ⟨k.1 + 4, by omega⟩ * wsMap Z₂ ζ₂ (w₂ k))
theorem example2ReducedF1_def (𝒜₁ : Fin 13 → ℂ) (Z₁ ζ₁ Z₂ ζ₂ : ℂ) (zP : Fin 3 → ℂ)
    (w₁ : Fin 4 → ℂ) (w₂ : Fin 6 → ℂ) : example2ReducedF1 𝒜₁ Z₁ ζ₁ Z₂ ζ₂ zP w₁ w₂ =
      (∑ k : Fin 3, 𝒜₁ ⟨k.1 + 10, by omega⟩ * zP k) + (∑ k : Fin 4, 𝒜₁ ⟨k.1, by omega⟩ *
      wsMap Z₁ ζ₁ (w₁ k)) + (∑ k : Fin 6, 𝒜₁ ⟨k.1 + 4, by omega⟩ * wsMap Z₂ ζ₂ (w₂ k)) := by rfl
/-- Reduced coupling function `F_2(Z, ζ, z_𝒫)` driving `(Z_2, ζ_2)` in Example S4. -/
noncomputable def example2ReducedF2 (𝒜₂ : Fin 13 → ℂ) (Z₁ ζ₁ Z₂ ζ₂ : ℂ) (zP : Fin 3 → ℂ)
    (w₁ : Fin 4 → ℂ) (w₂ : Fin 6 → ℂ) : ℂ := (∑ k : Fin 3, 𝒜₂ ⟨k.1 + 10, by omega⟩ * zP k) +
  (∑ k : Fin 4, 𝒜₂ ⟨k.1, by omega⟩ * wsMap Z₁ ζ₁ (w₁ k)) +
  (∑ k : Fin 6, 𝒜₂ ⟨k.1 + 4, by omega⟩ * wsMap Z₂ ζ₂ (w₂ k))
theorem example2ReducedF2_def (𝒜₂ : Fin 13 → ℂ) (Z₁ ζ₁ Z₂ ζ₂ : ℂ) (zP : Fin 3 → ℂ)
    (w₁ : Fin 4 → ℂ) (w₂ : Fin 6 → ℂ) : example2ReducedF2 𝒜₂ Z₁ ζ₁ Z₂ ζ₂ zP w₁ w₂ =
      (∑ k : Fin 3, 𝒜₂ ⟨k.1 + 10, by omega⟩ * zP k) + (∑ k : Fin 4, 𝒜₂ ⟨k.1, by omega⟩ *
      wsMap Z₁ ζ₁ (w₁ k)) + (∑ k : Fin 6, 𝒜₂ ⟨k.1 + 4, by omega⟩ * wsMap Z₂ ζ₂ (w₂ k)) := by rfl
/-- Reduced coupling function `G_ℓ(Z, ζ; w)` driving `z_{11 + ℓ}` in Example S4. -/
noncomputable def example2ReducedG (AP : Fin 3 → Fin 13 → ℂ) (Z₁ ζ₁ Z₂ ζ₂ : ℂ)
    (w₁ : Fin 4 → ℂ) (w₂ : Fin 6 → ℂ) (ℓ : Fin 3) : ℂ :=
  (∑ k : Fin 4, AP ℓ ⟨k.1, by omega⟩ * wsMap Z₁ ζ₁ (w₁ k)) +
    (∑ k : Fin 6, AP ℓ ⟨k.1 + 4, by omega⟩ * wsMap Z₂ ζ₂ (w₂ k))
theorem example2ReducedG_def (AP : Fin 3 → Fin 13 → ℂ) (Z₁ ζ₁ Z₂ ζ₂ : ℂ) (w₁ : Fin 4 → ℂ)
    (w₂ : Fin 6 → ℂ) (ℓ : Fin 3) : example2ReducedG AP Z₁ ζ₁ Z₂ ζ₂ w₁ w₂ ℓ =
      (∑ k : Fin 4, AP ℓ ⟨k.1, by omega⟩ * wsMap Z₁ ζ₁ (w₁ k)) +
        (∑ k : Fin 6, AP ℓ ⟨k.1 + 4, by omega⟩ * wsMap Z₂ ζ₂ (w₂ k)) := by rfl

private lemma mem_example2C1_iff (j : Fin 13) :
    j ∈ example2C1 ↔ j.1 < 4 := by fin_cases j <;> simp [example2C1]
private lemma mem_example2C2_iff (j : Fin 13) :
    j ∈ example2C2 ↔ 4 ≤ j.1 ∧ j.1 < 10 := by fin_cases j <;> simp [example2C2]
private lemma example2_diag {ω₁ ω₅ : ℝ} {ωP : Fin 3 → ℝ} {𝒜₁ 𝒜₂ : Fin 13 → ℂ}
    {AP : Fin 3 → Fin 13 → ℂ} (j : Fin 13) : example2Matrix ω₁ ω₅ ωP 𝒜₁ 𝒜₂ AP j j =
      I * (example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂ j : ℂ) / 2 := by simp [example2Matrix_apply]
private lemma example2_shifted_freq1 {ω₁ ω₅ : ℝ} {ωP : Fin 3 → ℝ} {𝒜₁ 𝒜₂ : Fin 13 → ℂ}
    {j : Fin 13} (hj : j ∈ example2C1) :
    example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂ j - 2 * (𝒜₁ j).im = example2EffectiveFreq1 ω₁ 𝒜₁ := by
  rw [mem_example2C1_iff] at hj; simp [example2EffectiveFreq1_def, hj]; ring
private lemma example2_shifted_freq2 {ω₁ ω₅ : ℝ} {ωP : Fin 3 → ℝ} {𝒜₁ 𝒜₂ : Fin 13 → ℂ}
    {j : Fin 13} (hj : j ∈ example2C2) :
    example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂ j - 2 * (𝒜₂ j).im = example2EffectiveFreq2 ω₅ 𝒜₂ := by
  rw [mem_example2C2_iff] at hj; simp [example2EffectiveFreq2_def, Nat.not_lt.mpr hj.1, hj.2]; ring

/-- Motif conditions 2.1–2.3 hold on `𝒞_1 = {1, 2, 3, 4}` for `example2Matrix`. -/
theorem example2_isCrossRatioMotif_C1 (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (AP : Fin 3 → Fin 13 → ℂ) : IsCrossRatioMotif (example2Matrix ω₁ ω₅ ωP 𝒜₁ 𝒜₂ AP)
      (example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂) example2C1 𝒜₁ where
  internal_coupling j hj k _ hjk := by
    rw [mem_example2C1_iff] at hj; simp [example2Matrix_apply, hjk, hj]
  external_coupling j hj k hk := by
    rw [mem_example2C1_iff] at hj hk; have hne : j ≠ k := Fin.ne_of_val_ne (by omega)
    simp [example2Matrix_apply, hne, hj]
  shifted_freq_eq _ hj _ hk := by rw [example2_shifted_freq1 hj, example2_shifted_freq1 hk]

/-- Motif conditions 2.1–2.3 hold on `𝒞_2 = {5..10}` for `example2Matrix`. -/
theorem example2_isCrossRatioMotif_C2 (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (AP : Fin 3 → Fin 13 → ℂ) : IsCrossRatioMotif (example2Matrix ω₁ ω₅ ωP 𝒜₁ 𝒜₂ AP)
      (example2NatFreq ω₁ ω₅ ωP 𝒜₁ 𝒜₂) example2C2 𝒜₂ where
  internal_coupling j hj k _ hjk := by
    rw [mem_example2C2_iff] at hj; simp [example2Matrix_apply, hjk, Nat.not_lt.mpr hj.1, hj.2]
  external_coupling j hj k hk := by
    rw [mem_example2C2_iff] at hj hk; have hne : j ≠ k := Fin.ne_of_val_ne (by omega)
    simp [example2Matrix_apply, hne, Nat.not_lt.mpr hj.1, hj.2]
  shifted_freq_eq _ hj _ hk := by rw [example2_shifted_freq2 hj, example2_shifted_freq2 hk]

/-- All independent cross-ratios of Example S4 (both the sliding-window family and the anchored
family on `𝒞_2`) are conserved along full trajectories on `𝕋^{13}`. -/
theorem example2_crossRatio_conserved (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (AP : Fin 3 → Fin 13 → ℂ) {z : ℝ → Fin 13 → ℂ} {a : ℝ} (ha : 0 < a)
    (hz0 : ∀ j : Fin 13, ‖z 0 j‖ = 1) (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : Fin 13, HasDerivWithinAt
      (fun s ↦ z s j) (kuramotoComplexVec (example2Matrix ω₁ ω₅ ωP 𝒜₁ 𝒜₂ AP) (z t) j)
      (Set.Icc (-a) a) t)
    (hdist1 : Set.InjOn (z 0) example2C1) (hdist2 : Set.InjOn (z 0) example2C2) :
    ∀ t ∈ Set.Icc (-a) a,
      oscillatorCrossRatio 0 1 2 3 (z t) = oscillatorCrossRatio 0 1 2 3 (z 0) ∧
      oscillatorCrossRatio 4 5 6 7 (z t) = oscillatorCrossRatio 4 5 6 7 (z 0) ∧
      oscillatorCrossRatio 5 6 7 8 (z t) = oscillatorCrossRatio 5 6 7 8 (z 0) ∧
      oscillatorCrossRatio 6 7 8 9 (z t) = oscillatorCrossRatio 6 7 8 9 (z 0) ∧
      oscillatorCrossRatio 4 5 6 8 (z t) = oscillatorCrossRatio 4 5 6 8 (z 0) ∧
      oscillatorCrossRatio 4 5 6 9 (z t) = oscillatorCrossRatio 4 5 6 9 (z 0) := by
  have hC2 {p₁ p₂ p₃ p₄} := isCrossRatioMotif_crossRatio_conserved (p₁ := p₁) (p₂ := p₂)
    (p₃ := p₃) (p₄ := p₄) (example2_isCrossRatioMotif_C2 _ _ _ _ _ _)
    (fun j _ ↦ example2_diag j) (fun _ hj ↦ example2_shifted_freq2 hj) ha hz0 hz
  refine fun t ht ↦ ⟨isCrossRatioMotif_crossRatio_conserved (example2_isCrossRatioMotif_C1 _ _ _ _
      _ _) (fun j _ ↦ example2_diag j) (fun _ hj ↦ example2_shifted_freq1 hj) ha hz0 hz
    (by decide) (by decide) (by decide) (by decide) (hdist1.ne (by decide) (by decide) (by decide))
    (hdist1.ne (by decide) (by decide) (by decide)) t ht, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact hC2 (by decide) (by decide) (by decide) (by decide) (hdist2.ne (by decide) (by decide)
      (by decide)) (hdist2.ne (by decide) (by decide) (by decide)) t ht

/-- Dimension accounting `n = 9` (`3 * 2 + 3`) and `q = 4` (`(4 - 3) + (6 - 3)`) summing to
`N = 13` in Example S4. -/
theorem example2_dim_count :
    let n := 3 * 2 + example2P.card; let q := (example2C1.card - 3) + (example2C2.card - 3)
    Disjoint example2C1 example2C2 ∧ Disjoint example2C1 example2P ∧
      Disjoint example2C2 example2P ∧ example2C1 ∪ example2C2 ∪ example2P = Finset.univ ∧
      example2C1.card = 4 ∧ example2C2.card = 6 ∧ example2P.card = 3 ∧
      n = 9 ∧ q = 4 ∧ n + q = Fintype.card (Fin 13) :=
  ⟨example2Partition.disjoint_crossRatio (by decide : (0 : Fin 2) ≠ 1),
    example2Partition.disjoint_crossRatio_nonIntegrable 0,
    example2Partition.disjoint_crossRatio_nonIntegrable 1,
    by ext v; fin_cases v <;> simp [example2C1, example2C2, example2P],
    by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma sum_fin13_split (f : Fin 13 → ℂ) :
    (∑ k : Fin 13, f k) = (∑ k : Fin 4, f ⟨k.1, by omega⟩) +
      (∑ k : Fin 6, f ⟨k.1 + 4, by omega⟩) + (∑ k : Fin 3, f ⟨k.1 + 10, by omega⟩) := by
  rw [Fin.sum_univ_add (a := 10) (b := 3) f,
    Fin.sum_univ_add (a := 4) (b := 6) (fun k ↦ f (Fin.castAdd 3 k))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    exact Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext (by simp [Nat.add_comm]))

/-- Lifting reduced `(Z_1, ζ_1, Z_2, ζ_2, z_{11}, z_{12}, z_{13})` dynamics (`n = 9` real
degrees of freedom) to the full `N = 13` complex Kuramoto system of Example S4. -/
theorem example2_reduced_dynamics_lift (ω₁ ω₅ : ℝ) (ωP : Fin 3 → ℝ) (𝒜₁ 𝒜₂ : Fin 13 → ℂ)
    (AP : Fin 3 → Fin 13 → ℂ) {w₁ : Fin 4 → ℂ} (hw₁ : ∀ k : Fin 4, ‖w₁ k‖ = 1) {w₂ : Fin 6 → ℂ}
    (hw₂ : ∀ k : Fin 6, ‖w₂ k‖ = 1) {s : Set ℝ} {Z₁ ζ₁ Z₂ ζ₂ : ℝ → ℂ} {zP : ℝ → Fin 3 → ℂ}
    (hZ₁_norm : ∀ t ∈ s, ‖Z₁ t‖ < 1) (hζ₁_norm : ∀ t ∈ s, ‖ζ₁ t‖ = 1)
    (hZ₂_norm : ∀ t ∈ s, ‖Z₂ t‖ < 1) (hζ₂_norm : ∀ t ∈ s, ‖ζ₂ t‖ = 1)
    (hzP_norm : ∀ t ∈ s, ∀ ℓ : Fin 3, ‖zP t ℓ‖ = 1)
    (hZ₁ : ∀ t ∈ s, HasDerivWithinAt Z₁ (I * (example2EffectiveFreq1 ω₁ 𝒜₁ : ℂ) * Z₁ t +
      example2ReducedF1 𝒜₁ (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) (zP t) w₁ w₂ -
      conj (example2ReducedF1 𝒜₁ (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) (zP t) w₁ w₂) * Z₁ t ^ 2) s t)
    (hζ₁ : ∀ t ∈ s, HasDerivWithinAt ζ₁ ((I * (example2EffectiveFreq1 ω₁ 𝒜₁ : ℂ) +
      example2ReducedF1 𝒜₁ (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) (zP t) w₁ w₂ * conj (Z₁ t) -
      conj (example2ReducedF1 𝒜₁ (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) (zP t) w₁ w₂) * Z₁ t) * ζ₁ t) s t)
    (hZ₂ : ∀ t ∈ s, HasDerivWithinAt Z₂ (I * (example2EffectiveFreq2 ω₅ 𝒜₂ : ℂ) * Z₂ t +
      example2ReducedF2 𝒜₂ (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) (zP t) w₁ w₂ -
      conj (example2ReducedF2 𝒜₂ (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) (zP t) w₁ w₂) * Z₂ t ^ 2) s t)
    (hζ₂ : ∀ t ∈ s, HasDerivWithinAt ζ₂ ((I * (example2EffectiveFreq2 ω₅ 𝒜₂ : ℂ) +
      example2ReducedF2 𝒜₂ (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) (zP t) w₁ w₂ * conj (Z₂ t) -
      conj (example2ReducedF2 𝒜₂ (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) (zP t) w₁ w₂) * Z₂ t) * ζ₂ t) s t)
    (hzP : ∀ t ∈ s, ∀ ℓ : Fin 3, HasDerivWithinAt (fun r ↦ zP r ℓ) (I * (ωP ℓ : ℂ) * zP t ℓ +
      (∑ k : Fin 3, if k = ℓ then 0 else AP ℓ ⟨k.1 + 10, by omega⟩ * zP t k -
        conj (AP ℓ ⟨k.1 + 10, by omega⟩) * conj (zP t k) * zP t ℓ ^ 2) +
      example2ReducedG AP (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) w₁ w₂ ℓ -
      conj (example2ReducedG AP (Z₁ t) (ζ₁ t) (Z₂ t) (ζ₂ t) w₁ w₂ ℓ) * zP t ℓ ^ 2) s t) :
    let z : ℝ → Fin 13 → ℂ := fun t j ↦ if h1 : j.1 < 4 then wsMap (Z₁ t) (ζ₁ t) (w₁ ⟨j.1, h1⟩)
      else if h2 : j.1 < 10 then wsMap (Z₂ t) (ζ₂ t) (w₂ ⟨j.1 - 4, by omega⟩)
      else zP t ⟨j.1 - 10, by omega⟩
    ∀ t ∈ s, (∀ j : Fin 13, ‖z t j‖ = 1) ∧ ∀ j : Fin 13, HasDerivWithinAt (fun r ↦ z r j)
      (kuramotoComplexVec (example2Matrix ω₁ ω₅ ωP 𝒜₁ 𝒜₂ AP) (z t) j) s t := by
  intro z t ht
  have hz₁ : ∀ r (k : Fin 4), z r ⟨k.1, by omega⟩ = wsMap (Z₁ r) (ζ₁ r) (w₁ k) :=
    fun _ k ↦ dite_eq_left k.2
  have hz₂ : ∀ r (k : Fin 6), z r ⟨k.1 + 4, by omega⟩ = wsMap (Z₂ r) (ζ₂ r) (w₂ k) :=
    fun r k ↦ by dsimp only [z]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
  have hz₃ : ∀ r (ℓ : Fin 3), z r ⟨ℓ.1 + 10, by omega⟩ = zP r ℓ :=
    fun r ℓ ↦ by dsimp only [z]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
  let F₁ : ℝ → ℂ := fun r ↦ example2ReducedF1 𝒜₁ (Z₁ r) (ζ₁ r) (Z₂ r) (ζ₂ r) (zP r) w₁ w₂
  let F₂ : ℝ → ℂ := fun r ↦ example2ReducedF2 𝒜₂ (Z₁ r) (ζ₁ r) (Z₂ r) (ζ₂ r) (zP r) w₁ w₂
  have hF_split : ∀ 𝒜 : Fin 13 → ℂ, (∑ k : Fin 3, 𝒜 ⟨k.1 + 10, by omega⟩ * zP t k) +
      (∑ k : Fin 4, 𝒜 ⟨k.1, by omega⟩ * wsMap (Z₁ t) (ζ₁ t) (w₁ k)) +
      (∑ k : Fin 6, 𝒜 ⟨k.1 + 4, by omega⟩ * wsMap (Z₂ t) (ζ₂ t) (w₂ k)) = ∑ k, 𝒜 k * z t k :=
    fun 𝒜 ↦ by rw [sum_fin13_split (fun k ↦ 𝒜 k * z t k)]; simp only [hz₁, hz₂, hz₃]; ring
  have hlift₁ := fun k : Fin 4 ↦ wsMap_norm_and_deriv (F := F₁) (hZ₁_norm t ht) (hζ₁_norm t ht)
    (hw₁ k) ((hZ₁ t ht).congr_deriv (by simp only [riccatiVec_apply, F₁]; ring)) (hζ₁ t ht)
  have hlift₂ := fun k : Fin 6 ↦ wsMap_norm_and_deriv (F := F₂) (hZ₂_norm t ht) (hζ₂_norm t ht)
    (hw₂ k) ((hZ₂ t ht).congr_deriv (by simp only [riccatiVec_apply, F₂]; ring)) (hζ₂ t ht)
  have hnorm_all : ∀ j : Fin 13, ‖z t j‖ = 1 := fun j ↦ by
    dsimp only [z]; split_ifs with h1 h2; exacts
      [(hlift₁ ⟨j.1, h1⟩).1, (hlift₂ ⟨j.1 - 4, by omega⟩).1, hzP_norm t ht ⟨j.1 - 10, by omega⟩]
  refine ⟨hnorm_all, fun j ↦ ?_⟩
  by_cases hj1 : j.1 < 4
  · exact wsMap_cluster_hasDerivWithinAt (example2_isCrossRatioMotif_C1 _ _ _ _ _ _)
      (fun i _ ↦ example2_diag i) (fun _ hi ↦ example2_shifted_freq1 hi) (hlift₁ ⟨j.1, hj1⟩).2
      (hF_split 𝒜₁) ((mem_example2C1_iff j).mpr hj1) (hnorm_all j) fun _ ↦ dite_eq_left hj1
  · by_cases hj2 : j.1 < 10
    · exact wsMap_cluster_hasDerivWithinAt (example2_isCrossRatioMotif_C2 _ _ _ _ _ _)
        (fun i _ ↦ example2_diag i) (fun _ hi ↦ example2_shifted_freq2 hi)
        (hlift₂ ⟨j.1 - 4, by omega⟩).2 (hF_split 𝒜₂) ((mem_example2C2_iff j).mpr ⟨by omega, hj2⟩)
        (hnorm_all j) fun _ ↦ by simp only [z, dite_eq_right hj1, dite_eq_left hj2]
    · let ℓ : Fin 3 := ⟨j.1 - 10, by omega⟩
      have hj_eq : j = ⟨ℓ.1 + 10, by omega⟩ := Fin.ext (by change j.1 = j.1 - 10 + 10; omega)
      rw [show (fun r ↦ z r j) = fun r ↦ zP r ℓ from funext fun r ↦ hj_eq ▸ hz₃ r ℓ]
      refine (hzP t ht ℓ).congr_deriv ?_
      let A := example2Matrix ω₁ ω₅ ωP 𝒜₁ 𝒜₂ AP
      let S3 : Fin 3 → ℂ := fun k ↦ if k = ℓ then 0 else AP ℓ ⟨k.1 + 10, by omega⟩ * zP t k
      have hA (m : ℕ) (hm13 : m < 13) (hm : m ≠ j.1) : A j ⟨m, hm13⟩ = AP ℓ ⟨m, hm13⟩ := by
        have hne : j ≠ ⟨m, hm13⟩ := Fin.ne_of_val_ne hm.symm
        simp [A, example2Matrix_apply, hne, hj1, hj2, ℓ]
      have hp_eq : kuramotoOrderField A (z t) j = example2ReducedG AP (Z₁ t) (ζ₁ t) (Z₂ t)
          (ζ₂ t) w₁ w₂ ℓ + (I * (ωP ℓ : ℂ) / 2 * zP t ℓ + ∑ k, S3 k) := by
        rw [kuramotoOrderField_apply, sum_fin13_split, example2ReducedG_def]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun k _ ↦ by rw [hA k.1 (by omega) (by omega), hz₁])
          (Finset.sum_congr rfl fun k _ ↦ by rw [hA (k.1 + 4) (by omega) (by omega), hz₂])) ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ),
          ← Finset.add_sum_erase _ S3 (Finset.mem_univ ℓ), show S3 ℓ = 0 by simp [S3], zero_add]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k hk ↦ ?_)
        · rw [hz₃, ← hj_eq]; simp [A, example2Matrix_apply, example2NatFreq_apply, hj1, hj2, ℓ]
        · have hk' := Finset.ne_of_mem_erase hk
          rw [hA (k.1 + 10) (by omega) (fun h ↦ hk' (Fin.ext (by dsimp [ℓ] at *; omega))),
            hz₃]; simp [S3, hk']
      have hsum_conj : (∑ k : Fin 3, if k = ℓ then (0 : ℂ) else AP ℓ ⟨k.1 + 10, by omega⟩ *
            zP t k - conj (AP ℓ ⟨k.1 + 10, by omega⟩) * conj (zP t k) * zP t ℓ ^ 2) =
          (∑ k, S3 k) - conj (∑ k, S3 k) * zP t ℓ ^ 2 := by
        rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [S3]; split_ifs <;> simp [map_mul]
      rw [kuramotoComplexVec_apply, hp_eq, hj_eq, hz₃, hsum_conj]
      simp only [map_add, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]
      linear_combination -(I * (ωP ℓ : ℂ) / 2 * zP t ℓ) *
        (conj_mul_self_of_norm_one (hzP_norm t ht ℓ))

private lemma example2_ext_eq {z z' : Fin 13 → ℂ}
    (hanc1 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 13)), z j = z' j)
    (hanc2 : ∀ j ∈ ({4, 5, 6} : Finset (Fin 13)), z j = z' j) (hP : ∀ j ∈ example2P, z j = z' j)
    (h3 : z 3 = z' 3) (h7 : z 7 = z' 7) (h8 : z 8 = z' 8) (h9 : z 9 = z' 9) : z = z' := by
  ext j; fin_cases j <;>
    first | (apply hanc1; decide) | (apply hanc2; decide) | (apply hP; decide) | assumption

/-- Functional independence in Example S4: agreeing on the anchors `{0, 1, 2}` and `{4, 5, 6}`,
on `𝒫 = {10, 11, 12}`, and on the four conserved cross-ratios `c_{0,1,2,3}, c_{4,5,6,7},
c_{5,6,7,8}, c_{6,7,8,9}` uniquely determines `z : Fin 13 → ℂ`. -/
theorem example2_crossRatio_injective {z z' : Fin 13 → ℂ}
    (hz1 : Set.InjOn z example2C1) (hz'1 : Set.InjOn z' example2C1)
    (hz2 : Set.InjOn z example2C2) (hz'2 : Set.InjOn z' example2C2)
    (hanc1 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 13)), z j = z' j)
    (hanc2 : ∀ j ∈ ({4, 5, 6} : Finset (Fin 13)), z j = z' j) (hP : ∀ j ∈ example2P, z j = z' j)
    (hcr0 : oscillatorCrossRatio 0 1 2 3 z = oscillatorCrossRatio 0 1 2 3 z')
    (hcr1 : oscillatorCrossRatio 4 5 6 7 z = oscillatorCrossRatio 4 5 6 7 z')
    (hcr2 : oscillatorCrossRatio 5 6 7 8 z = oscillatorCrossRatio 5 6 7 8 z')
    (hcr3 : oscillatorCrossRatio 6 7 8 9 z = oscillatorCrossRatio 6 7 8 9 z') : z = z' :=
  have hz7 := cr4_inj_pair hz2 hz'2 (hanc2 4 (by decide)) (hanc2 5 (by decide))
    (hanc2 6 (by decide)) hcr1
  have hz8 := cr4_inj_pair hz2 hz'2 (hanc2 5 (by decide)) (hanc2 6 (by decide)) hz7 hcr2
  example2_ext_eq hanc1 hanc2 hP (cr4_inj_pair hz1 hz'1 (hanc1 0 (by decide))
    (hanc1 1 (by decide)) (hanc1 2 (by decide)) hcr0) hz7 hz8
    (cr4_inj_pair hz2 hz'2 (hanc2 6 (by decide)) hz7 hz8 hcr3)

/-- Anchored variant of functional independence in Example S4 using `c_{4,5,6,k}` for
`k ∈ {7, 8, 9}` directly from distinct anchors `{0, 1, 2}` and `{4, 5, 6}`. -/
theorem example2_crossRatio_anchored_injective {z z' : Fin 13 → ℂ}
    (hdist1 : Set.InjOn z ({0, 1, 2} : Finset (Fin 13)))
    (hdist2 : Set.InjOn z ({4, 5, 6} : Finset (Fin 13)))
    (hanc1 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 13)), z j = z' j)
    (hanc2 : ∀ j ∈ ({4, 5, 6} : Finset (Fin 13)), z j = z' j) (hP : ∀ j ∈ example2P, z j = z' j)
    (hz3 : z 3 ≠ z 0) (hz'3 : z' 3 ≠ z' 0) (hz7 : z 7 ≠ z 4) (hz'7 : z' 7 ≠ z' 4)
    (hz8 : z 8 ≠ z 4) (hz'8 : z' 8 ≠ z' 4) (hz9 : z 9 ≠ z 4) (hz'9 : z' 9 ≠ z' 4)
    (hcr0 : oscillatorCrossRatio 0 1 2 3 z = oscillatorCrossRatio 0 1 2 3 z')
    (hcr1 : oscillatorCrossRatio 4 5 6 7 z = oscillatorCrossRatio 4 5 6 7 z')
    (hcr2 : oscillatorCrossRatio 4 5 6 8 z = oscillatorCrossRatio 4 5 6 8 z')
    (hcr3 : oscillatorCrossRatio 4 5 6 9 z = oscillatorCrossRatio 4 5 6 9 z') : z = z' :=
  example2_ext_eq hanc1 hanc2 hP
    (cr4_inj hdist1 (hanc1 0 (by decide)) (hanc1 1 (by decide)) (hanc1 2 (by decide)) hz3 hz'3 hcr0)
    (cr4_inj hdist2 (hanc2 4 (by decide)) (hanc2 5 (by decide)) (hanc2 6 (by decide)) hz7 hz'7 hcr1)
    (cr4_inj hdist2 (hanc2 4 (by decide)) (hanc2 5 (by decide)) (hanc2 6 (by decide)) hz8 hz'8 hcr2)
    (cr4_inj hdist2 (hanc2 4 (by decide)) (hanc2 5 (by decide)) (hanc2 6 (by decide)) hz9 hz'9 hcr3)

end Papers.arxiv_2607_02617
