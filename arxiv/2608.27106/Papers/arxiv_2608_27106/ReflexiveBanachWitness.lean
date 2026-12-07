module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana-Elena Mirciu, Martin Benning, Elena
   Resmerita, "Primal-dual methods and acceleration for Morozov and equality constrained
   regularization", arXiv:2608.27106, https://arxiv.org/abs/2608.27106. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2608_27106.ReflexiveBanach
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Non-Vacuity Witness for Section 6.1 on a Non-Hilbert Reflexive Banach Space

Formalization of a joint non-vacuity witness for `MainTheoremBanach` on the non-Hilbert reflexive
Banach space `PiLp 3 (Fin 2 → ℝ)` with `p = q = 2`, non-identity `K`, non-zero smooth `G`,
`δ = 1 > 0`, and `v† ≠ 0`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Function Set
open ContinuousLinearMap (precomp)
open NormedSpace (inclusionInDoubleDual)
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsSupercoercive)

namespace Papers.arxiv_2608_27106

local notation "DP(" Z ")" => LinearMap.flip (topDualPairing ℝ Z)
local notation "SD(" Z ")" => StrongDual ℝ Z
local notation "Φ(" Z ")" => inclusionInDoubleDual ℝ Z
local notation "Conj(" Z ")" => fenchelConjugate (LinearMap.flip (topDualPairing ℝ Z))
local notation "Sub(" Z ")" => subdifferential (LinearMap.flip (topDualPairing ℝ Z))

private lemma coord_quad_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₀ A₁ : F →L[ℝ] ℝ) (w : F) :
    HasFDerivAt (fun z ↦ (2 : ℝ)⁻¹ * ((A₀ z) ^ 2 + (A₁ z) ^ 2)) (A₀ w • A₀ + A₁ w • A₁) w := by
  have hsq := ((A₀.hasFDerivAt (x := w)).pow 2).add ((A₁.hasFDerivAt (x := w)).pow 2)
  convert hsq.const_mul (2 : ℝ)⁻¹ using 1; ext v; simp [smul_eq_mul]; ring

private lemma coord_quad_reference_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₀ L₁ : E →L[ℝ] ℝ) (e₀ e₁ : E) (h00 : L₀ e₀ = 1) (h01 : L₀ e₁ = 0)
    (h10 : L₁ e₀ = 0) (h11 : L₁ e₁ = 1) (hdec : ∀ x : E, x = L₀ x • e₀ + L₁ x • e₁)
    {c c_dual : ℝ} (hc : 0 < c) (hcd : 0 < c_dual)
    (hlb : ∀ x : E, c * ‖x‖ ^ 2 ≤ (L₀ x) ^ 2 + (L₁ x) ^ 2)
    (hlbd : ∀ Φ : SD(E), c_dual * ‖Φ‖ ^ 2 ≤ (Φ e₀) ^ 2 + (Φ e₁) ^ 2) :
    let φ : E → EReal := fun z ↦ (((2 : ℝ)⁻¹ * ((L₀ z) ^ 2 + (L₁ z) ^ 2) : ℝ) : EReal)
    (∀ z, Sub(E) φ z = {L₀ z • L₀ + L₁ z • L₁}) ∧ InGamma0 φ ∧ IsBanachEssentiallySmooth φ ∧
      IsBanachEssentiallyStrictlyConvex φ ∧ IsSupercoercive φ ∧
      IsUniformlyConvexSubgrad φ 2 c ∧
      (∀ ψ : SD(E) → EReal,
        ψ = (fun Φ ↦ (((2 : ℝ)⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) : ℝ) : EReal)) →
        InGamma0 ψ ∧ IsBanachEssentiallySmooth ψ ∧ IsBanachEssentiallyStrictlyConvex ψ ∧
        IsSupercoercive ψ ∧ IsUniformlyConvexSubgrad ψ 2 c_dual) := by
  intro φ
  have hd : ∀ z : E, HasFDerivAt (fun w ↦ (2 : ℝ)⁻¹ * ((L₀ w) ^ 2 + (L₁ w) ^ 2))
      (L₀ z • L₀ + L₁ z • L₁) z := fun z ↦ coord_quad_hasFDerivAt L₀ L₁ z
  have hconv : ConvexOn ℝ Set.univ (fun w ↦ (2 : ℝ)⁻¹ * ((L₀ w) ^ 2 + (L₁ w) ^ 2)) :=
    ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L₀ u - L₀ v)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L₁ u - L₁ v))]⟩
  have hsub : ∀ z, Sub(E) φ z = {L₀ z • L₀ + L₁ z • L₁} := fun z ↦ by
    simpa [φ] using
      (subdifferential_coe_eq_singleton_fderiv (fun w ↦ (hd w).differentiableAt) hconv z).trans
        (by rw [(hd z).fderiv])
  have hφ_in : InGamma0 φ :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp (continuous_iff_continuousAt.mpr fun w ↦
        (hd w).differentiableAt.continuousAt)).lowerSemicontinuous,
      by simpa only [φ, EReal.coe_le_coe_iff, Set.mem_univ, true_and] using
        hconv.convex_epigraph⟩
  let hL0' : SD(E) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₀
  let hL1' : SD(E) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₁
  have hfc : Conj(E) φ =
      fun Φ ↦ (((2 : ℝ)⁻¹ * ((hL0' Φ) ^ 2 + (hL1' Φ) ^ 2) : ℝ) : EReal) := by
    funext Φ; refine le_antisymm (TauCeti.fenchelConjugate_le DP(E) fun x ↦ ?_) ?_
    · rw [LinearMap.flip_apply, topDualPairing_apply]
      have hpx : Φ x = L₀ x * hL0' Φ + L₁ x * hL1' Φ := by
        conv_lhs => rw [hdec x, map_add, map_smul, map_smul]
        simp only [smul_eq_mul, hL0', hL1', ContinuousLinearMap.apply_apply]
      rw [hpx]; dsimp only [φ]; rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (L₀ x - hL0' Φ), sq_nonneg (L₁ x - hL1' Φ)]
    · refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate DP(E) φ (hL0' Φ • e₀ + hL1' Φ • e₁) Φ)
      rw [LinearMap.flip_apply, topDualPairing_apply]; dsimp only [φ]
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, map_add, map_smul, map_smul, map_add, map_smul,
        map_smul, map_add, map_smul, map_smul, h00, h01, h10, h11]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      dsimp only [hL0', hL1']; simp only [ContinuousLinearMap.apply_apply]
      exact le_of_eq (by ring)
  have hd' : ∀ Φ : SD(E), HasFDerivAt (fun w ↦ (2 : ℝ)⁻¹ * ((hL0' w) ^ 2 + (hL1' w) ^ 2))
      (hL0' Φ • hL0' + hL1' Φ • hL1') Φ := fun Φ ↦ coord_quad_hasFDerivAt hL0' hL1' Φ
  have hconv' : ConvexOn ℝ Set.univ (fun w : SD(E) ↦ (2 : ℝ)⁻¹ * ((hL0' w) ^ 2 + (hL1' w) ^ 2)) :=
    ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (hL0' u - hL0' v)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (hL1' u - hL1' v))]⟩
  have hsub' : ∀ Φ, Sub(SD(E)) (Conj(E) φ) Φ = {hL0' Φ • hL0' + hL1' Φ • hL1'} := fun Φ ↦ by
    simpa [hfc] using
      (subdifferential_coe_eq_singleton_fderiv (fun w ↦ (hd' w).differentiableAt) hconv' Φ).trans
        (by rw [(hd' Φ).fderiv])
  have hφ_sc : IsSupercoercive φ := fun M ↦ ⟨2 * max M 0 / c + 1, fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
    have hlbx := hlb x
    have hge : M * ‖x‖ ≤ 2⁻¹ * ((L₀ x) ^ 2 + (L₁ x) ^ 2) := by
      have h1 : M ≤ (c / 2) * ‖x‖ := by
        have hlt : 2 * max M 0 / c < ‖x‖ := by linarith
        have := mul_lt_mul_of_pos_left hlt (div_pos hc two_pos)
        rw [show c / 2 * (2 * max M 0 / c) = max M 0 by field_simp [hc.ne']] at this
        exact (le_max_left M 0).trans this.le
      nlinarith [mul_le_mul_of_nonneg_right h1 hx_pos.le]
    exact EReal.coe_le_coe_iff.mpr hge⟩
  have hφ_uc : IsUniformlyConvexSubgrad φ 2 c := ⟨hc, fun u₁ u₂ _ ξ hξ ↦ by
    rw [hsub u₂, Set.mem_singleton_iff] at hξ; subst hξ
    rw [bregmanDiv_def, LinearMap.flip_apply, topDualPairing_apply]
    simp only [φ, EReal.toReal_coe, add_apply, smul_apply, smul_eq_mul, map_sub]
    have hlb' := hlb (u₁ - u₂); rw [map_sub, map_sub] at hlb'
    rw [Real.rpow_two]
    calc c / 2 * ‖u₁ - u₂‖ ^ 2
        = 2⁻¹ * (c * ‖u₁ - u₂‖ ^ 2) := by ring
      _ ≤ 2⁻¹ * ((L₀ u₁ - L₀ u₂) ^ 2 + (L₁ u₁ - L₁ u₂) ^ 2) :=
          mul_le_mul_of_nonneg_left hlb' (by norm_num)
      _ = 2⁻¹ * (L₀ u₁ ^ 2 + L₁ u₁ ^ 2) - 2⁻¹ * (L₀ u₂ ^ 2 + L₁ u₂ ^ 2) -
          (L₀ u₂ * L₀ u₁ + L₁ u₂ * L₁ u₁ - (L₀ u₂ * L₀ u₂ + L₁ u₂ * L₁ u₂)) := by ring⟩
  refine ⟨hsub, hφ_in,
    isBanachEssentiallySmooth_of_inGamma0 hφ_in ⟨0, by
      rw [show {x : E | φ x ≠ ⊤} = Set.univ from Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _,
        interior_univ]; trivial⟩
      (fun z ↦ by rw [hsub z]; exact Set.subsingleton_singleton),
    isBanachEssentiallyStrictlyConvex_of_inGamma0 hφ_in ⟨0, by
      rw [show {Φ : SD(E) | Conj(E) φ Φ ≠ ⊤} = Set.univ from
        Set.eq_univ_of_forall fun Φ ↦ by rw [hfc]; exact EReal.coe_ne_top _,
        interior_univ]; trivial⟩
      (fun Φ ↦ by rw [hsub' Φ]; exact Set.subsingleton_singleton),
    hφ_sc, hφ_uc, fun ψ hψ ↦ ?_⟩
  subst hψ
  let Φ₀ : SD(E) := L₀; let Φ₁ : SD(E) := L₁
  have hψ_in : InGamma0 (fun Φ ↦ (((2 : ℝ)⁻¹ * ((hL0' Φ) ^ 2 + (hL1' Φ) ^ 2) : ℝ) : EReal)) :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp (continuous_iff_continuousAt.mpr fun w ↦
        (hd' w).differentiableAt.continuousAt)).lowerSemicontinuous,
      by simpa only [EReal.coe_le_coe_iff, Set.mem_univ, true_and] using hconv'.convex_epigraph⟩
  have hfc' : Conj(SD(E)) (fun Φ ↦ (((2 : ℝ)⁻¹ * ((hL0' Φ) ^ 2 + (hL1' Φ) ^ 2) : ℝ) : EReal)) =
      fun η ↦ (((2 : ℝ)⁻¹ * ((η Φ₀) ^ 2 + (η Φ₁) ^ 2) : ℝ) : EReal) := by
    funext η; refine le_antisymm (TauCeti.fenchelConjugate_le DP(SD(E)) fun Φ ↦ ?_) ?_
    · rw [LinearMap.flip_apply, topDualPairing_apply]
      have hΦ_dec : Φ = hL0' Φ • Φ₀ + hL1' Φ • Φ₁ := ContinuousLinearMap.ext fun x ↦ by
        conv_lhs => rw [hdec x, map_add, map_smul, map_smul]
        simp only [Φ₀, Φ₁, hL0', hL1', ContinuousLinearMap.apply_apply, add_apply, smul_apply,
          smul_eq_mul]; ring
      have hη : η Φ = hL0' Φ * η Φ₀ + hL1' Φ * η Φ₁ := by
        conv_lhs => rw [hΦ_dec, map_add, map_smul, map_smul]; simp only [smul_eq_mul]
      rw [hη, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (hL0' Φ - η Φ₀), sq_nonneg (hL1' Φ - η Φ₁)]
    · refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate DP(SD(E)) _ (η Φ₀ • Φ₀ + η Φ₁ • Φ₁) η)
      rw [LinearMap.flip_apply, topDualPairing_apply, map_add, map_smul, map_smul, map_add,
        map_smul, map_smul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      dsimp only [Φ₀, Φ₁, hL0', hL1']
      simp only [ContinuousLinearMap.apply_apply, add_apply, smul_apply, h00, h01, h10, h11,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      exact le_of_eq (by ring)
  have hsub'' : ∀ η, Set.Subsingleton (Sub(SD(SD(E)))
      (Conj(SD(E)) (fun Φ ↦ (((2 : ℝ)⁻¹ * ((hL0' Φ) ^ 2 + (hL1' Φ) ^ 2) : ℝ) : EReal))) η) := by
    intro η ξ₁ hξ₁ ξ₂ hξ₂
    rw [hfc'] at hξ₁ hξ₂
    have hval : ∀ ξ ∈ Sub(SD(SD(E)))
        (fun η : SD(SD(E)) ↦ (((2 : ℝ)⁻¹ * ((η Φ₀) ^ 2 + (η Φ₁) ^ 2) : ℝ) : EReal)) η,
        ∀ ζ : SD(SD(E)), ξ ζ = η Φ₀ * ζ Φ₀ + η Φ₁ * ζ Φ₁ := by
      intro ξ hξ ζ
      have hle_dir : ∀ w : SD(SD(E)), ξ w ≤ η Φ₀ * w Φ₀ + η Φ₁ * w Φ₁ := fun w ↦ by
        by_contra! hgt
        set d : ℝ := ξ w - (η Φ₀ * w Φ₀ + η Φ₁ * w Φ₁)
        set q : ℝ := w Φ₀ ^ 2 + w Φ₁ ^ 2 + 1
        set t : ℝ := d / q
        have ht : 0 < t := div_pos (sub_pos.mpr hgt) (by positivity)
        have hstep := (TauCeti.mem_subdifferential_coe_iff DP(SD(SD(E)))
          (fun η : SD(SD(E)) ↦ (2 : ℝ)⁻¹ * ((η Φ₀) ^ 2 + (η Φ₁) ^ 2))).mp hξ (η + t • w)
        rw [LinearMap.flip_apply, topDualPairing_apply,
          show η + t • w - η = t • w by ext u; simp, map_smul, smul_eq_mul] at hstep
        simp only [add_apply, smul_apply, smul_eq_mul] at hstep
        have halg : 2⁻¹ * (η Φ₀ ^ 2 + η Φ₁ ^ 2) + t * ξ w -
            2⁻¹ * ((η Φ₀ + t * w Φ₀) ^ 2 + (η Φ₁ + t * w Φ₁) ^ 2) =
            t * (d - t * (2⁻¹ * (w Φ₀ ^ 2 + w Φ₁ ^ 2))) := by dsimp [d]; ring
        have hpos_t : 0 < t * (d - t * (2⁻¹ * (w Φ₀ ^ 2 + w Φ₁ ^ 2))) := by
          refine mul_pos ht ?_
          have hlt1 : 2⁻¹ * (w Φ₀ ^ 2 + w Φ₁ ^ 2) < q := by
            dsimp [q]; nlinarith [sq_nonneg (w Φ₀), sq_nonneg (w Φ₁)]
          have htd : t * (2⁻¹ * (w Φ₀ ^ 2 + w Φ₁ ^ 2)) < t * q := mul_lt_mul_of_pos_left hlt1 ht
          have htq : t * q = d := div_mul_cancel₀ d (by positivity)
          linarith
        linarith
      have h1 := hle_dir ζ; have h2 := hle_dir (-ζ)
      have hneg := ξ.map_add ζ (-ζ)
      rw [show ζ + -ζ = 0 by ext u; simp, map_zero] at hneg
      simp only [neg_apply] at h2; linarith
    exact ContinuousLinearMap.ext fun ζ ↦ (hval ξ₁ hξ₁ ζ).trans (hval ξ₂ hξ₂ ζ).symm
  have hψ_sc :
      IsSupercoercive (fun Φ : SD(E) ↦ (((2 : ℝ)⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) : ℝ) : EReal)) :=
    fun M ↦ ⟨2 * max M 0 / c_dual + 1, fun Φ hΦ ↦ by
      have hΦ_pos : 0 < ‖Φ‖ := lt_of_lt_of_le (by positivity) hΦ
      have hlbΦ := hlbd Φ
      have hge : M * ‖Φ‖ ≤ 2⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) := by
        have h1 : M ≤ (c_dual / 2) * ‖Φ‖ := by
          have hlt : 2 * max M 0 / c_dual < ‖Φ‖ := by linarith
          have := mul_lt_mul_of_pos_left hlt (div_pos hcd two_pos)
          rw [show c_dual / 2 * (2 * max M 0 / c_dual) = max M 0 by field_simp [hcd.ne']] at this
          exact (le_max_left M 0).trans this.le
        nlinarith [mul_le_mul_of_nonneg_right h1 hΦ_pos.le]
      exact EReal.coe_le_coe_iff.mpr hge⟩
  refine ⟨hψ_in,
    isBanachEssentiallySmooth_of_inGamma0 hψ_in ⟨0, by
      rw [show {Φ : SD(E) | (((2 : ℝ)⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) : ℝ) : EReal) ≠ ⊤} = Set.univ
        from Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _, interior_univ]; trivial⟩
      (fun Φ ↦ by
        rw [show (fun Φ : SD(E) ↦ (((2 : ℝ)⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) : ℝ) : EReal)) =
          fun Φ ↦ (((2 : ℝ)⁻¹ * ((hL0' Φ) ^ 2 + (hL1' Φ) ^ 2) : ℝ) : EReal) from rfl,
          subdifferential_coe_eq_singleton_fderiv (fun w ↦ (hd' w).differentiableAt) hconv' Φ]
        exact Set.subsingleton_singleton),
    isBanachEssentiallyStrictlyConvex_of_inGamma0 hψ_in ⟨0, by
      rw [show {η : SD(SD(E)) |
          Conj(SD(E)) (fun Φ : SD(E) ↦ (((2 : ℝ)⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) : ℝ) : EReal)) η ≠
            ⊤} = Set.univ from Set.eq_univ_of_forall fun η ↦ by
          rw [show (fun Φ : SD(E) ↦ (((2 : ℝ)⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) : ℝ) : EReal)) =
            fun Φ ↦ (((2 : ℝ)⁻¹ * ((hL0' Φ) ^ 2 + (hL1' Φ) ^ 2) : ℝ) : EReal) from rfl, hfc']
          exact EReal.coe_ne_top _,
        interior_univ]; trivial⟩
      (fun η ↦ by
        rw [show (fun Φ : SD(E) ↦ (((2 : ℝ)⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) : ℝ) : EReal)) =
          fun Φ ↦ (((2 : ℝ)⁻¹ * ((hL0' Φ) ^ 2 + (hL1' Φ) ^ 2) : ℝ) : EReal) from rfl]
        exact hsub'' η),
    hψ_sc, ⟨hcd, fun v₁ v₂ _ ξ hξ ↦ by
      have hξ' : ξ ∈ Sub(SD(E))
          (fun Φ ↦ (((2 : ℝ)⁻¹ * ((hL0' Φ) ^ 2 + (hL1' Φ) ^ 2) : ℝ) : EReal)) v₂ := hξ
      rw [subdifferential_coe_eq_singleton_fderiv (fun w ↦ (hd' w).differentiableAt) hconv' v₂,
        (hd' v₂).fderiv, Set.mem_singleton_iff] at hξ'; subst hξ'
      rw [bregmanDiv_def, LinearMap.flip_apply, topDualPairing_apply]
      simp only [EReal.toReal_coe, add_apply, smul_apply, smul_eq_mul, map_sub, hL0', hL1',
        ContinuousLinearMap.apply_apply]
      have hlb' := hlbd (v₁ - v₂); rw [sub_apply, sub_apply] at hlb'
      rw [Real.rpow_two]
      calc c_dual / 2 * ‖v₁ - v₂‖ ^ 2
          = 2⁻¹ * (c_dual * ‖v₁ - v₂‖ ^ 2) := by ring
        _ ≤ 2⁻¹ * ((v₁ e₀ - v₂ e₀) ^ 2 + (v₁ e₁ - v₂ e₁) ^ 2) :=
            mul_le_mul_of_nonneg_left hlb' (by norm_num)
        _ = 2⁻¹ * (v₁ e₀ ^ 2 + v₁ e₁ ^ 2) - 2⁻¹ * (v₂ e₀ ^ 2 + v₂ e₁ ^ 2) -
            (v₂ e₀ * v₁ e₀ + v₂ e₁ * v₁ e₁ - (v₂ e₀ * v₂ e₀ + v₂ e₁ * v₂ e₁)) := by ring⟩⟩

/-- Non-vacuity witness on the genuinely non-Hilbert reflexive Banach space `PiLp 3 (Fin 2 → ℝ)`
with `p = q = 2`, non-identity `K`, non-zero smooth `G` (`L = 1`), `δ = 1 > 0`, `v† ≠ 0`,
nonempty initial subdifferentials at `(u₀, v₀) = (0, 0)`, and the instantiated conclusion of
`condatVuBanachSeq_ergodic_error_bound`. -/
theorem condatVuBanach_nonvacuous :
    let _ : Fact ((1 : ENNReal) ≤ 3) := ⟨by norm_num⟩
    let X := PiLp (3 : ENNReal) (fun _ : Fin 2 ↦ ℝ)
    ¬ Nonempty (InnerProductSpace ℝ X) ∧
      ∃ (K : X →L[ℝ] X) (Hf Hfs : X → EReal) (R φ : X → EReal) (ψ : SD(X) → EReal)
        (G : X → ℝ) (uDag : X) (vDag : SD(X)),
        K ≠ ContinuousLinearMap.id ℝ X ∧ G ≠ 0 ∧ vDag ≠ 0 ∧ Hf ≠ Hfs ∧
        Surjective Φ(X) ∧ InGamma0 Hf ∧ InGamma0 Hfs ∧ InGamma0 R ∧ IsExpSmooth G 2 1 ∧
        PrimalReferenceA10 R φ 2 1 ∧ DualReferenceA11 (Conj(X) Hfs) ψ 2 (1 / 2) ∧
        (1 / 10 : ℝ) * ((1 / 10 : ℝ) * ‖K‖ ^ 2 + (1 / 2 : ℝ) * 1) < 1 * (1 / 2 : ℝ) ∧
        (Sub(X) R 0).Nonempty ∧ (Sub(SD(X)) (Conj(X) Hfs) 0).Nonempty ∧
        SourceConditionBanach K R G uDag vDag ∧
        AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag
          (fun k ↦ (condatVuBanachSeq K R (Conj(X) Hfs) G φ ψ (1 / 10) (1 / 10) 0 0 k).2)
          1 1 ∧
        let Hfs_conj := Conj(X) Hfs
        let w := condatVuBanachSeq K R Hfs_conj G φ ψ (1 / 10) (1 / 10) 0 0
        let wDag : X × SD(X) := (uDag, vDag)
        ∃ ν > 0, ∃ Cbar > 0, ∃ ζd ∈ Sub(SD(X)) Hfs_conj vDag, ∀ ⦃n : ℕ⦄, 1 ≤ n →
          let uBar : X := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
          let vBar : SD(X) := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
          R uBar ≠ ⊤ ∧ Hfs_conj vBar ≠ ⊤ ∧
            bregmanDiv DP(X) (fun u ↦ R u + (G u : EReal)) (-(precomp ℝ K vDag)) uBar uDag +
                bregmanDiv DP(SD(X)) Hfs_conj ζd vBar vDag ≤
              (n : ℝ)⁻¹ * condatVuBanachDiv K G φ ψ (1 / 10) (1 / 10) wDag (w 0) +
                (2 * Cbar ^ 2 / ν) * (1 : ℝ) ^ 2 * (n : ℝ) +
                (1 : ℝ) * Real.sqrt (4 / ν * condatVuBanachDiv K G φ ψ (1 / 10) (1 / 10)
                  wDag (w 0)) * (1 : ℝ) := by
  let _ : Fact ((1 : ENNReal) ≤ 3) := ⟨by norm_num⟩
  let X := PiLp (3 : ENNReal) (fun _ : Fin 2 ↦ ℝ)
  let e₀ : X := WithLp.toLp 3 ![1, 0]
  let e₁ : X := WithLp.toLp 3 ![0, 1]
  have hnorm_cube : ∀ x : X, ‖x‖ ^ (3 : ℕ) = |x 0| ^ (3 : ℕ) + |x 1| ^ (3 : ℕ) :=
    fun x ↦ by
      rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ENNReal).toReal), Fin.sum_univ_two]
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, one_div]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        show (3 : ℝ)⁻¹ * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
      norm_cast
  have h_not_hilb : ¬ Nonempty (InnerProductSpace ℝ X) := by
    rintro ⟨inst⟩
    let x : X := e₀; let y : X := e₁
    have hpar := @parallelogram_law_with_norm ℝ _ _ inferInstance inst x y
    have hx : ‖x‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg x) (by norm_num : (3 : ℕ) ≠ 0)).1
        (by simpa [x, e₀] using hnorm_cube x)
    have hy : ‖y‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg y) (by norm_num : (3 : ℕ) ≠ 0)).1
        (by simpa [y, e₁] using hnorm_cube y)
    have hxy : ‖x + y‖ ^ (3 : ℕ) = 2 := by
      have h : ‖x + y‖ ^ (3 : ℕ) = 1 + 1 := by simpa [X, x, y, e₀, e₁] using hnorm_cube (x + y)
      linarith
    have hxmy : ‖x - y‖ ^ (3 : ℕ) = 2 := by
      have h : ‖x - y‖ ^ (3 : ℕ) = 1 + 1 := by simpa [X, x, y, e₀, e₁] using hnorm_cube (x - y)
      linarith
    have heq : ‖x + y‖ = ‖x - y‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 3 ≠ 0)).1 (hxy.trans hxmy.symm)
    have hsq2 : ‖x + y‖ ^ 2 = 2 := by rw [hx, hy, ← heq] at hpar; linarith
    have h6_a : ‖x + y‖ ^ 6 = 8 := by
      calc ‖x + y‖ ^ 6 = (‖x + y‖ ^ 2) ^ 3 := by ring
        _ = 8 := by rw [hsq2]; norm_num
    have h6_b : ‖x + y‖ ^ 6 = 4 := by
      calc ‖x + y‖ ^ 6 = (‖x + y‖ ^ 3) ^ 2 := by ring
        _ = 4 := by rw [hxy]; norm_num
    linarith
  have hcoord_le : ∀ x : X, |x 0| ≤ ‖x‖ ∧ |x 1| ≤ ‖x‖ := fun x ↦ by
    have h3 := hnorm_cube x
    have h0 : |x 0| ^ (3 : ℕ) ≤ ‖x‖ ^ (3 : ℕ) := by linarith [pow_nonneg (abs_nonneg (x 1)) 3]
    have h1 : |x 1| ^ (3 : ℕ) ≤ ‖x‖ ^ (3 : ℕ) := by linarith [pow_nonneg (abs_nonneg (x 0)) 3]
    exact ⟨(pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) (by norm_num : 3 ≠ 0)).1 h0,
      (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) (by norm_num : 3 ≠ 0)).1 h1⟩
  have hnorm_sq_le : ∀ x : X, ‖x‖ ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    have h6 : (‖x‖ ^ 2) ^ (3 : ℕ) ≤ ((x 0) ^ 2 + (x 1) ^ 2) ^ (3 : ℕ) := by
      rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hnorm_cube x]
      set a := |x 0|; set b := |x 1|
      rw [show (x 0) ^ 2 = a ^ 2 by simp [a, sq_abs],
        show (x 1) ^ 2 = b ^ 2 by simp [b, sq_abs]]
      nlinarith [sq_nonneg (a * b * (a - b)), mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    exact (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by norm_num : 3 ≠ 0)).1 h6
  have hsq_le_two_norm : ∀ x : X, (x 0) ^ 2 + (x 1) ^ 2 ≤ 2 * ‖x‖ ^ 2 := fun x ↦ by
    have h6 : ((x 0) ^ 2 + (x 1) ^ 2) ^ (3 : ℕ) ≤ (2 * ‖x‖ ^ 2) ^ (3 : ℕ) := by
      rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hnorm_cube x]
      set a := |x 0|; set b := |x 1|
      rw [show (x 0) ^ 2 = a ^ 2 by simp [a, sq_abs],
        show (x 1) ^ 2 = b ^ 2 by simp [b, sq_abs]]
      have h6_alg : 2 ^ 3 * (a ^ 3 + b ^ 3) ^ 2 - (a ^ 2 + b ^ 2) ^ 3 =
          3 * (a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) +
            4 * (a ^ 3) ^ 2 + 4 * (b ^ 3) ^ 2 + 16 * (a ^ 3 * b ^ 3) := by ring
      have h6_pos : 0 ≤ 3 * (a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) +
          4 * (a ^ 3) ^ 2 + 4 * (b ^ 3) ^ 2 + 16 * (a ^ 3 * b ^ 3) := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 h6
  let L₀ : X →L[ℝ] ℝ := PiLp.proj 3 (fun _ : Fin 2 ↦ ℝ) 0
  let L₁ : X →L[ℝ] ℝ := PiLp.proj 3 (fun _ : Fin 2 ↦ ℝ) 1
  have h00 : L₀ e₀ = 1 := by simp [X, L₀, e₀]
  have h01 : L₀ e₁ = 0 := by simp [X, L₀, e₁]
  have h10 : L₁ e₀ = 0 := by simp [X, L₁, e₀]
  have h11 : L₁ e₁ = 1 := by simp [X, L₁, e₁]
  have hdec : ∀ x : X, x = L₀ x • e₀ + L₁ x • e₁ := fun x ↦ by
    ext i; fin_cases i <;> simp [X, L₀, L₁, e₀, e₁]
  have hlbd : ∀ Φ : SD(X), (1 / 2 : ℝ) * ‖Φ‖ ^ 2 ≤ (Φ e₀) ^ 2 + (Φ e₁) ^ 2 := fun Φ ↦ by
    have hnop : ‖Φ‖ ≤ |Φ e₀| + |Φ e₁| :=
      ContinuousLinearMap.opNorm_le_bound Φ (by positivity) fun y ↦ by
        have hy := hcoord_le y
        calc |Φ y| = |L₀ y * Φ e₀ + L₁ y * Φ e₁| := by
              conv_lhs => rw [hdec y, map_add, map_smul, map_smul]; simp [L₀, L₁, smul_eq_mul]
          _ ≤ |y 0 * Φ e₀| + |y 1 * Φ e₁| := abs_add_le _ _
          _ = |y 0| * |Φ e₀| + |y 1| * |Φ e₁| := by rw [abs_mul, abs_mul]
          _ ≤ ‖y‖ * |Φ e₀| + ‖y‖ * |Φ e₁| := add_le_add
              (mul_le_mul_of_nonneg_right hy.1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _))
          _ = (|Φ e₀| + |Φ e₁|) * ‖y‖ := by ring
    nlinarith [sq_nonneg (|Φ e₀| - |Φ e₁|), pow_le_pow_left₀ (norm_nonneg Φ) hnop 2,
      sq_abs (Φ e₀), sq_abs (Φ e₁)]
  obtain ⟨hsubφ, hφ_in, hφ_sm, hφ_scv, hφ_sc, hφ_uc, hψ_all⟩ :=
    coord_quad_reference_props L₀ L₁ e₀ e₁ h00 h01 h10 h11 hdec zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (fun x ↦ by simpa [X, L₀, L₁] using hnorm_sq_le x) hlbd
  let φ : X → EReal := fun z ↦ (((2 : ℝ)⁻¹ * ((L₀ z) ^ 2 + (L₁ z) ^ 2) : ℝ) : EReal)
  let ψ : SD(X) → EReal := fun Φ ↦ (((2 : ℝ)⁻¹ * ((Φ e₀) ^ 2 + (Φ e₁) ^ 2) : ℝ) : EReal)
  obtain ⟨hψ_in, hψ_sm, hψ_scv, hψ_sc, hψ_uc⟩ := hψ_all ψ rfl
  let K : X →L[ℝ] X := L₀.smulRight e₀ + (1 / 2 : ℝ) • L₁.smulRight e₁
  have hK_apply : ∀ u : X, K u = WithLp.toLp 3 ![u 0, (1 / 2 : ℝ) * u 1] := fun u ↦ by
    ext i; fin_cases i <;> simp [X, K, L₀, L₁, e₀, e₁]
  have hK_ne_id : K ≠ ContinuousLinearMap.id ℝ X := fun h ↦ by
    have := congrArg (fun T : X →L[ℝ] X ↦ (T e₁) 1) h
    simp [X, hK_apply, e₁] at this
  have hK_norm : ‖K‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound K zero_le_one fun u ↦ by
    rw [one_mul]; have h6 : ‖K u‖ ^ (3 : ℕ) ≤ ‖u‖ ^ (3 : ℕ) := by
      rw [hnorm_cube (K u), hnorm_cube u, hK_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul]
      have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      nlinarith [pow_nonneg (abs_nonneg (u 1)) 3]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 3 ≠ 0)).1 h6
  let G : X → ℝ := fun u ↦ (1 / 4 : ℝ) * ((L₀ u) ^ 2 + (L₁ u) ^ 2)
  have hG_ne : G ≠ 0 := fun h ↦ by
    have hev := congrFun h e₀; simp only [G, h00, h10, Pi.zero_apply] at hev; norm_num at hev
  have hG_diff : ∀ u, HasFDerivAt G ((1 / 2 : ℝ) • (L₀ u • L₀ + L₁ u • L₁)) u := fun u ↦ by
    have hsq := (HasFDerivAt.pow (L₀.hasFDerivAt (x := u)) 2).add
      (HasFDerivAt.pow (L₁.hasFDerivAt (x := u)) 2)
    convert hsq.const_mul (1 / 4 : ℝ) using 1; ext v; simp [smul_eq_mul]; ring
  have hG_conv : ConvexOn ℝ Set.univ G :=
    ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
      simp only [G, map_add, map_smul, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L₀ u - L₀ v)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L₁ u - L₁ v))]⟩
  have hG_sm : IsExpSmooth G 2 1 := ⟨zero_le_one, fun u ↦ (hG_diff u).differentiableAt, hG_conv,
    fun u₁ u₂ ↦ by
      rw [bregmanDivergence_def, (hG_diff u₂).fderiv]
      simp only [G, smul_apply, add_apply, smul_eq_mul, map_sub, Real.rpow_two]
      nlinarith [hsq_le_two_norm (u₁ - u₂),
        show (L₀ u₁ - L₀ u₂) ^ 2 = ((u₁ - u₂) 0) ^ 2 by rw [← map_sub]; rfl,
        show (L₁ u₁ - L₁ u₂) ^ 2 = ((u₁ - u₂) 1) ^ 2 by rw [← map_sub]; rfl]⟩
  let uDag : X := e₀; let f : X := e₀; let fd : X := (2 : ℝ) • e₀
  let Hf : X → EReal := exactDataFidelity f; let Hfs : X → EReal := exactDataFidelity fd
  have hfd_ne : Hf ≠ Hfs := fun h ↦ by
    have hev := congrFun h f
    have h1 : f ≠ fd := fun heq ↦ by
      have h0 : L₀ f = L₀ fd := congrArg L₀ heq
      simp only [f, fd, map_smul, smul_eq_mul, h00] at h0; norm_num at h0
    have h1' : f ∉ ({fd} : Set X) := Set.mem_singleton_iff.not.mpr h1
    simp only [Hf, Hfs, exactDataFidelity_def,
      VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton f),
      VariationalAnalysis.charIndicator_of_notMem h1'] at hev
    exact absurd hev EReal.zero_ne_top
  let vDag : SD(X) := -(3 / 2 : ℝ) • L₀
  have hvDag_ne : vDag ≠ 0 := fun h ↦ by
    have hev := congrArg (fun ℓ : SD(X) ↦ ℓ e₀) h
    simp only [vDag, smul_apply, smul_eq_mul, zero_apply, h00] at hev; norm_num at hev
  have hKu : K uDag = f := by simp [K, uDag, f, h00, h10]
  have hK_sq : ‖K‖ ^ 2 ≤ 1 := by
    simpa only [sq, mul_one] using mul_le_mul hK_norm hK_norm (norm_nonneg K) zero_le_one
  have hrefl : Surjective Φ(X) := TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hHfs_in : InGamma0 Hfs := VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨⟨fd, Set.mem_singleton fd⟩, isClosed_singleton, convex_singleton fd⟩
  have hA10 : PrimalReferenceA10 φ φ 2 1 := ⟨hφ_in, hφ_sm, hφ_scv, fun _ _ ↦ by
    rw [show {x : X | φ x ≠ ⊤} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _, interior_univ]; trivial,
    Or.inr hφ_sc, hφ_uc⟩
  have hA11 : DualReferenceA11 (Conj(X) Hfs) ψ 2 (1 / 2) := ⟨hψ_in, hψ_sm, hψ_scv, fun _ _ ↦ by
    rw [show {v : SD(X) | ψ v ≠ ⊤} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _, interior_univ]; trivial,
    Or.inr hψ_sc, hψ_uc⟩
  have hstep : (1 / 10 : ℝ) * ((1 / 10 : ℝ) * ‖K‖ ^ 2 + (1 / 2 : ℝ) * 1) < 1 * (1 / 2 : ℝ) := by
    nlinarith
  have hu0 : (Sub(X) φ 0).Nonempty := ⟨L₀ 0 • L₀ + L₁ 0 • L₁, by rw [hsubφ 0]; rfl⟩
  have hKfd : K fd = fd := by change K ((2 : ℝ) • uDag) = (2 : ℝ) • f; rw [map_smul, hKu]
  have hv0 : (Sub(SD(X)) (Conj(X) Hfs) 0).Nonempty :=
    ⟨Φ(X) fd, hKfd ▸ banachDualInclusion_exactDataFidelity K hKfd 0⟩
  have hSC : SourceConditionBanach K φ G uDag vDag := by
    rw [sourceConditionBanach_iff]
    have hmem : L₀ uDag • L₀ + L₁ uDag • L₁ ∈ Sub(X) φ uDag := by rw [hsubφ uDag]; rfl
    have heq_sub : -(precomp ℝ K vDag) = (L₀ uDag • L₀ + L₁ uDag • L₁) +
        (1 / 2 : ℝ) • (L₀ uDag • L₀ + L₁ uDag • L₁) := ContinuousLinearMap.ext fun y ↦ by
      simp [vDag, uDag, K, h00, h01, h10]; ring
    rw [heq_sub]
    exact TauCeti.subdifferential_add_subset DP(X) φ (fun u ↦ (G u : EReal)) uDag
      (Set.add_mem_add hmem ((hG_diff uDag).fderiv ▸ hG_sm.fderiv_mem_subdifferential uDag))
  have hA7 : AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag
      (fun k ↦ (condatVuBanachSeq K φ (Conj(X) Hfs) G φ ψ (1 / 10) (1 / 10) 0 0 k).2) 1 1 := by
    refine ⟨zero_lt_one, banachDualInclusion_exactDataFidelity K hKu vDag,
      Φ(X) fd, hKfd ▸ banachDualInclusion_exactDataFidelity K hKfd vDag, fun k ↦ ?_⟩
    rw [one_mul, one_mul]; simp only [NormedSpace.dual_def, sub_apply]
    set vk := (condatVuBanachSeq K φ (Conj(X) Hfs) G φ ψ (1 / 10) (1 / 10) 0 0 k).2
    calc Φ(X) fd (vDag - vk) - Φ(X) (K uDag) (vDag - vk)
        = (vDag - vk) (fd - K uDag) := by simp [map_sub]
      _ ≤ ‖vDag - vk‖ * ‖fd - K uDag‖ := (le_abs_self _).trans ((vDag - vk).le_opNorm _)
      _ = ‖vDag - vk‖ := by
          rw [hKu, show fd - f = e₀ by simp [fd, f, two_smul],
            show ‖e₀‖ = 1 by
              exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : (3 : ℕ) ≠ 0)).1
                (by simpa [X, e₀] using hnorm_cube e₀), mul_one]
  exact ⟨h_not_hilb, K, Hf, Hfs, φ, φ, ψ, G, uDag, vDag, hK_ne_id, hG_ne, hvDag_ne, hfd_ne,
    hrefl, VariationalAnalysis.inGamma0_charIndicator_iff.mpr
      ⟨⟨f, Set.mem_singleton f⟩, isClosed_singleton, convex_singleton f⟩,
    hHfs_in, hφ_in, hG_sm, hA10, hA11, hstep, hu0, hv0, hSC, hA7,
    condatVuBanachSeq_ergodic_error_bound hrefl hrefl K (by norm_num) (by norm_num)
      zero_le_one hHfs_in hφ_in hG_sm hA10 hA11 hstep hu0 hv0 hSC hA7⟩

end Papers.arxiv_2608_27106
