module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02534.DeterminingSystemReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_02534.SymmetryCases

/-!
# Exponential-Class Bidirectional Lie Group Classification

Proves the exponential constitutive class (`C = C₀ e^{pu}`, `K = K₀ e^{qu}`, `E = E₀ e^{ru}`)
exponent necessity (`r = (2q - 4p) / 3`, Eq. (43)) and bidirectional (`↔`)
group classification theorems on `{x | x 0 ≠ 0}` and `{x | 0 < x 0}` for both `ν ≠ 0`
(Eq. (45)) and `ν = 0` (Eq. (46)) from
Case 1 in Section 2 of Manjit Singh and Radhika (`arXiv:2607.02534v1`).

## Main declarations

* `Papers.arxiv_2607_02534.exp_solvesDetSystemOn_exponent_necessity`
* `Papers.arxiv_2607_02534.exp_solvesDetSystemOn_nu_nonzero_iff`
* `Papers.arxiv_2607_02534.exp_solvesDetSystemOn_nu_nonzero_pos_iff`
* `Papers.arxiv_2607_02534.exp_solvesDetSystemOn_nu_zero_iff`
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

/-! ### 1. Case 1: Exponential Class
(Eq. (37)–(46)) -/
section ExponentialClassification

private lemma eval_expCombo (c_η τ₀ ξ₀ b₀ p q : ℝ) (x : Fin 4 → ℝ) :
    (c_η • vfX1 p q + τ₀ • vfT + ξ₀ • vfZ + b₀ • vfW) x =
      ![c_η * ((2 * q - p) / 3 * x 0) + ξ₀,
        c_η * ((p + q) / 3 * x 1) + τ₀, c_η, c_η * (p * x 3) + b₀] := by
  ext i; fin_cases i <;>
    simp [vecX1_apply, vecT_apply, vecZ_apply, vecW_apply]

private lemma exp_reduced_on_open {Ωz : Set ℝ} (hΩz : IsOpen Ωz) (hΩzc : IsPreconnected Ωz)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Ωz) (hΩz_ne : ∀ z ∈ Ωz, z ≠ 0)
    {C₀ K₀ E₀ ν γ ρ β p q r : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hr : r ≠ 0) {V : SmoothVecField4}
    (hdet : SolvesDetSystemOn (expConstitutive C₀ p) (expConstitutive K₀ q)
      (expConstitutive E₀ r) ν γ ρ β {x : Fin 4 → ℝ | x 0 ∈ Ωz} V) :
    ∃ (c_η ξ₀ τ₀ b₀ : ℝ),
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz →
        V x = (c_η • vfX1 p q + τ₀ • vfT + ξ₀ • vfZ + b₀ • vfW) x) ∧
      c_η * (r - (2 * q - 4 * p) / 3) = 0 ∧ ν * ξ₀ = 0 := by
  obtain ⟨ξ, τ, a, η, B, hR⟩ := exists_reducedDeterminingSystem hΩz hΩzc hz₀ isOpen_univ
    isPreconnected_univ (Set.mem_univ (0 : ℝ)) (fun z t u w ⟨hz, _⟩ ↦ hdet z t u w hz)
  have hτ_lin := reduced_tau_linear hR hz₀ (Set.mem_univ (0 : ℝ)) hγ
  have hR' := hR
  rcases hR with ⟨hξ_cd, _, ha_cd, _, _, _, hV0, hV1, hV2, hV3,
    hde1, hde2, _, _, hde8, hde9, _, hde12, hbranch⟩
  have ha_deriv_zero : ∀ z ∈ Ωz, deriv a z = 0 := fun z hz ↦ by
    have hbr := hbranch z hz (1 : ℝ) (Set.mem_univ _); rw [deriv_expConstitutive] at hbr
    exact (mul_eq_zero.mp hbr).resolve_right (mul_ne_zero (mul_ne_zero hE₀ hr) (Real.exp_ne_zero _))
  have ha_const : ∀ z ∈ Ωz, a z = a z₀ := fun z hz ↦
    eqOn_const_of_deriv_eq_zero hΩz hΩzc (diff_of_contDiff_top ha_cd) ha_deriv_zero hz hz₀
  let T := deriv τ 0; let a₀ := a z₀
  have hE_ne : ∀ u : ℝ, expConstitutive E₀ r u ≠ 0 := fun u ↦ mul_ne_zero hE₀ (Real.exp_ne_zero _)
  have hK_ne : ∀ u : ℝ, expConstitutive K₀ q u ≠ 0 := fun u ↦ mul_ne_zero hK₀ (Real.exp_ne_zero _)
  have hC_ne : ∀ u : ℝ, expConstitutive C₀ p u ≠ 0 := fun u ↦ mul_ne_zero hC₀ (Real.exp_ne_zero _)
  have hη_expr : ∀ z ∈ Ωz, ∀ t u : ℝ, η z t u = (2 * deriv ξ z - 2 * T) / r :=
    fun z hz t u ↦ by
      have h9 := hde9 z hz t u (Set.mem_univ _)
      rw [expConstitutive_apply, deriv_expConstitutive, (hτ_lin t).1] at h9
      have h1 : r * η z t u - (2 * deriv ξ z - 2 * T) = 0 :=
        (mul_eq_zero.mp (by calc E₀ * Real.exp (r * u) * (r * η z t u - (2 * deriv ξ z - 2 * T))
          _ = -(2 * (E₀ * Real.exp (r * u)) * deriv ξ z - 2 * (E₀ * Real.exp (r * u)) * T -
              η z t u * (E₀ * r * Real.exp (r * u))) := by ring
          _ = 0 := by rw [h9, neg_zero])).resolve_left (hE_ne u)
      field_simp [hr]; linarith
  have hη_u_zero : ∀ z ∈ Ωz, ∀ t u : ℝ, deriv (fun u' ↦ η z t u') u = 0 := fun z hz t u ↦ by
    rw [show (fun u' ↦ η z t u') = fun _ ↦ (2 * deriv ξ z - 2 * T) / r from
      funext fun u' ↦ hη_expr z hz t u', deriv_const']
  have hη_t_zero : ∀ z ∈ Ωz, ∀ t u : ℝ, deriv (fun t' ↦ η z t' u) t = 0 := fun z hz t u ↦ by
    rw [show (fun t' ↦ η z t' u) = fun _ ↦ (2 * deriv ξ z - 2 * T) / r from
      funext fun t' ↦ hη_expr z hz t' u, deriv_const']
  have hη_z_expr : ∀ z ∈ Ωz, ∀ t u : ℝ,
      deriv (fun z' ↦ η z' t u) z = 2 / r * deriv (deriv ξ) z := fun z hz t u ↦ by
    have hev : (fun z' ↦ η z' t u) =ᶠ[nhds z] fun z' ↦ 2 / r * deriv ξ z' - 2 * T / r := by
      filter_upwards [hΩz.mem_nhds hz] with z' hz'; rw [hη_expr z' hz' t u]; ring
    rw [hev.deriv_eq]
    exact ((((diff_deriv hξ_cd z).hasDerivAt.const_mul (2 / r)).sub_const _).congr_deriv
      (by ring)).deriv
  have hξ_zz_zero : ∀ z ∈ Ωz, deriv (deriv ξ) z = 0 := fun z hz ↦ by
    have h8 := hde8 z hz 0 0 (Set.mem_univ _)
    rw [ha_deriv_zero z hz, hη_z_expr z hz 0 0, expConstitutive_apply, deriv_expConstitutive] at h8
    exact (mul_eq_zero.mp (by field_simp [hr] at h8 ⊢; linarith :
      E₀ * Real.exp (r * 0) * deriv (deriv ξ) z = 0)).resolve_left (hE_ne 0)
  have hξ_deriv_const : ∀ z ∈ Ωz, deriv ξ z = deriv ξ z₀ :=
    fun z hz ↦ eqOn_const_of_deriv_eq_zero hΩz hΩzc (diff_deriv hξ_cd) hξ_zz_zero hz hz₀
  let A := deriv ξ z₀
  obtain ⟨ξ₀, hξ_aff⟩ := eqOn_affine_of_deriv_eq_const hΩz hΩzc
    (diff_of_contDiff_top hξ_cd) hξ_deriv_const hz₀
  have hη_const : ∀ z ∈ Ωz, ∀ t u : ℝ, η z t u = (2 * A - 2 * T) / r :=
    fun z hz t u ↦ by rw [hη_expr z hz t u, hξ_deriv_const z hz]
  let c_η := (2 * A - 2 * T) / r
  have hη_z_zero : ∀ z ∈ Ωz, ∀ t u : ℝ, deriv (fun z' ↦ η z' t u) z = 0 :=
    fun z hz t u ↦ by rw [hη_z_expr z hz t u, hξ_zz_zero z hz, mul_zero]
  have hη_zu_zero : ∀ z ∈ Ωz, ∀ t u : ℝ,
      deriv (fun z' ↦ deriv (fun u' ↦ η z' t u') u) z = 0 := fun z hz t u ↦ by
    rw [(Filter.eventuallyEq_of_mem (hΩz.mem_nhds hz) fun z' hz' ↦ hη_u_zero z' hz' t u).deriv_eq,
      deriv_const']
  have hde1_c : c_η * p = 1 / 2 * T + a₀ := by
    have h1 := hde1 z₀ hz₀ 0 0 (Set.mem_univ _)
    rw [hη_const z₀ hz₀ 0 0, hη_u_zero z₀ hz₀ 0 0, (hτ_lin 0).1, expConstitutive_apply,
      deriv_expConstitutive] at h1
    have hC0 : C₀ * Real.exp (p * 0) ≠ 0 := hC_ne 0
    have heq : (2 * A - 2 * T) / r * (C₀ * p * Real.exp (p * 0)) / (C₀ * Real.exp (p * 0)) =
        c_η * p := by dsimp only [c_η]; field_simp [hC0]
    linarith [heq]
  have hde2_c : c_η * p + 2 * A - T - c_η * q = 0 := by
    have h2 := hde2 z₀ hz₀ 0 0 (Set.mem_univ _)
    rw [hη_const z₀ hz₀ 0 0, (hτ_lin 0).1, expConstitutive_apply, expConstitutive_apply,
      deriv_expConstitutive, deriv_expConstitutive] at h2
    have hC0 : C₀ * Real.exp (p * 0) ≠ 0 := hC_ne 0
    have hdiv : K₀ * Real.exp (q * 0) * ((2 * A - 2 * T) / r) *
        (C₀ * p * Real.exp (p * 0)) / (C₀ * Real.exp (p * 0)) =
        K₀ * Real.exp (q * 0) * (c_η * p) := by dsimp only [c_η]; field_simp [hC0]
    have hfac : K₀ * Real.exp (q * 0) * (c_η * p + 2 * A - T - c_η * q) = 0 := by
      dsimp only [c_η] at hdiv ⊢; linarith [hdiv]
    exact (mul_eq_zero.mp hfac).resolve_left (hK_ne 0)
  obtain ⟨b₁, b₀, hB_aff, hB_dz⟩ := reduced_B_affine_of_eta_const_zt hΩz hΩzc hz₀
    (Set.mem_univ (0 : ℝ)) hR' hγ (by simpa [expConstitutive_apply] using hE_ne 0)
    (fun z hz t ↦ hη_t_zero z hz t 0) (fun z hz t ↦ hη_z_zero z hz t 0)
  have hde12_rel : A - 3 / 2 * T + a₀ = 0 ∧ b₁ = 0 := by
    have h0 := hde12 z₀ hz₀ 0 0 (Set.mem_univ _)
    have h1 := hde12 z₀ hz₀ 0 1 (Set.mem_univ _)
    rw [hξ_deriv_const z₀ hz₀, hη_u_zero z₀ hz₀ 0 0, (hτ_lin 0).1, ha_const z₀ hz₀,
      hB_dz z₀ hz₀ 0, deriv_expConstitutive] at h0
    rw [hξ_deriv_const z₀ hz₀, hη_u_zero z₀ hz₀ 0 1, (hτ_lin 0).1, ha_const z₀ hz₀,
      hB_dz z₀ hz₀ 0, deriv_expConstitutive] at h1
    have hexp_diff : Real.exp (r * 1) - Real.exp (r * 0) ≠ 0 := by
      rw [mul_one, mul_zero, Real.exp_zero, sub_ne_zero]
      exact fun he ↦ hr (Real.exp_injective (by simpa using he))
    have hb₁0 : b₁ = 0 := (mul_eq_zero.mp (by
      linarith : b₁ * (E₀ * r * (Real.exp (r * 1) - Real.exp (r * 0))) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero hE₀ hr) hexp_diff)
    rw [hb₁0, zero_mul, sub_zero, sub_zero] at h0
    exact ⟨(mul_eq_zero.mp h0).resolve_right hβ, hb₁0⟩
  have hνξ₀ := reduced_xi_radial_const hz₀ (hΩz_ne z₀ hz₀) (Set.mem_univ (0 : ℝ)) hR' (hK_ne 0)
    hξ_aff rfl (hξ_zz_zero z₀ hz₀) (hη_z_zero z₀ hz₀ 0 0) (hη_zu_zero z₀ hz₀ 0 0)
  have hA_eq : A = c_η * ((2 * q - p) / 3) := by linarith
  have hT_eq : T = c_η * ((p + q) / 3) := by linarith
  have ha_eq : 1 / 2 * T + a₀ = c_η * p := by linarith
  have hr_cond : c_η * (r - (2 * q - 4 * p) / 3) = 0 := by
    have hcr : c_η * r = 2 * A - 2 * T := by dsimp only [c_η]; field_simp [hr]
    linarith
  refine ⟨c_η, ξ₀, τ 0, b₀, fun x hx ↦ ?_, hr_cond, hνξ₀⟩
  rw [eval_expCombo]; refine vec4_eq_of_coords ?_ ?_ ?_ ?_
  · rw [hV0 x hx (Set.mem_univ _), hξ_aff (x 0) hx]
    change A * x 0 + ξ₀ = c_η * ((2 * q - p) / 3 * x 0) + ξ₀; rw [hA_eq]; ring
  · rw [hV1 x hx (Set.mem_univ _), (hτ_lin (x 1)).2]
    change T * x 1 + τ 0 = c_η * ((p + q) / 3 * x 1) + τ 0; rw [hT_eq]; ring
  · rw [hV2 x hx (Set.mem_univ _), hη_const (x 0) hx (x 1) (x 2)]; rfl
  · rw [hV3 x hx (Set.mem_univ _), (hτ_lin (x 1)).1, ha_const (x 0) hx,
      hB_aff (x 0) hx (x 1), hde12_rel.2, zero_mul, zero_add]
    change (1 / 2 * T + a₀) * x 3 + b₀ = c_η * (p * x 3) + b₀; rw [ha_eq]; ring

/-- Exponent necessity for Case 1 (Eq. (43)): if `r ≠ 0`,
`C₀, K₀, E₀, β, γ ≠ 0`, and `V : SmoothVecField4` satisfies `SolvesDetSystemOn` for
`(expConstitutive C₀ p, expConstitutive K₀ q, expConstitutive E₀ r)` on `{x | 0 < x 0}` with
`V x 2 ≠ 0` at some `x` with `0 < x 0`, then necessarily `r = (2 * q - 4 * p) / 3`. -/
theorem exp_solvesDetSystemOn_exponent_necessity
    {C₀ K₀ E₀ ν γ ρ β p q r : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hr : r ≠ 0) {V : SmoothVecField4}
    (hdet : SolvesDetSystemOn (expConstitutive C₀ p) (expConstitutive K₀ q)
      (expConstitutive E₀ r) ν γ ρ β {x : Fin 4 → ℝ | 0 < x 0} V)
    (hnonker : ∃ x : Fin 4 → ℝ, 0 < x 0 ∧ V x 2 ≠ 0) :
    r = (2 * q - 4 * p) / 3 := by
  obtain ⟨c_η, _, _, _, hV, hrc, _⟩ := exp_reduced_on_open isOpen_Ioi isPreconnected_Ioi
    zero_lt_one (fun _ hz ↦ hz.ne') hC₀ hK₀ hE₀ hβ hγ hr hdet
  rcases hnonker with ⟨x, hx0, hx2⟩
  have hcη_ne : c_η ≠ 0 := fun hc0 ↦ hx2 (by
    simpa [hc0, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using congrFun (hV x hx0) 2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hrc).resolve_left hcη_ne)

private lemma exp_solvesDetSystemOn_ne_zero_extend {C₀ K₀ E₀ ν γ ρ β p q : ℝ}
    (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hr : 2 * q - 4 * p ≠ 0) {V : SmoothVecField4}
    (hdet : SolvesDetSystemOn (expConstitutive C₀ p) (expConstitutive K₀ q)
      (expConstitutive E₀ ((2 * q - 4 * p) / 3)) ν γ ρ β {x : Fin 4 → ℝ | x 0 ≠ 0} V) :
    ∃ (c_η τ₀ ξ₀ b₀ : ℝ),
      V = c_η • vfX1 p q + τ₀ • vfT + ξ₀ • vfZ + b₀ • vfW ∧ ν * ξ₀ = 0 := by
  have hr' : (2 * q - 4 * p) / 3 ≠ 0 := div_ne_zero hr (by norm_num)
  obtain ⟨c_pos, ξ_pos, τ_pos, b_pos, hV_pos, _, hν_pos⟩ := exp_reduced_on_open isOpen_Ioi
    isPreconnected_Ioi zero_lt_one (fun _ hz ↦ hz.ne') hC₀ hK₀ hE₀ hβ hγ hr'
    fun z t u w hz ↦ hdet z t u w hz.ne'
  obtain ⟨c_neg, ξ_neg, τ_neg, b_neg, hV_neg, _, _⟩ := exp_reduced_on_open isOpen_Iio
    isPreconnected_Iio (by norm_num : (-1 : ℝ) < 0) (fun _ hz ↦ ne_of_lt hz) hC₀ hK₀ hE₀ hβ hγ
    hr' fun z t u w hz ↦ hdet z t u w (ne_of_lt hz)
  let W_pos := c_pos • vfX1 p q + τ_pos • vfT + ξ_pos • vfZ + b_pos • vfW
  let W_neg := c_neg • vfX1 p q + τ_neg • vfT + ξ_neg • vfZ + b_neg • vfW
  have hcV : Continuous (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) := V.contDiff.continuous
  have hlim_eq : ∀ {S : Set ℝ} {W : SmoothVecField4}, (0 : ℝ) ∈ closure S →
      (∀ z ∈ S, V ![z, 0, 0, 0] = W ![z, 0, 0, 0]) → V 0 = W 0 := fun {S W} h0S hSW ↦ by
    have hcl := Set.EqOn.closure hSW (hcV.comp (contDiff_vec4_z 0 0 0).continuous)
      (W.contDiff.continuous.comp (contDiff_vec4_z 0 0 0).continuous)
    simpa [show (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 from by ext i; fin_cases i <;> rfl] using hcl h0S
  have heq0 : W_pos 0 = W_neg 0 :=
    (hlim_eq (by rw [closure_Ioi]; exact le_rfl) fun z hz ↦ hV_pos ![z, 0, 0, 0] hz).symm.trans
      (hlim_eq (by rw [closure_Iio]; exact le_rfl) fun z hz ↦ hV_neg ![z, 0, 0, 0] hz)
  have hc_eq : c_pos = c_neg := by
    simpa [W_pos, W_neg, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using congrFun heq0 2
  have hτ_eq : τ_pos = τ_neg := by
    simpa [W_pos, W_neg, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using congrFun heq0 1
  have hξ_eq : ξ_pos = ξ_neg := by
    simpa [W_pos, W_neg, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using congrFun heq0 0
  have hb_eq : b_pos = b_neg := by
    simpa [W_pos, W_neg, vecX1_apply, vecT_apply, vecZ_apply, vecW_apply] using congrFun heq0 3
  have hW_eq : W_neg = W_pos := by dsimp only [W_neg, W_pos]; rw [hc_eq, hτ_eq, hξ_eq, hb_eq]
  refine ⟨c_pos, τ_pos, ξ_pos, b_pos, SmoothVecField4.ext fun x ↦ ?_, hν_pos⟩
  rcases lt_trichotomy (x 0) 0 with hx | hx | hx
  · rw [hV_neg x hx]; exact congrFun (congrArg SmoothVecField4.toFun hW_eq) x
  · have hcl := Set.EqOn.closure (fun z (hz : z ∈ Set.Ioi (0 : ℝ)) ↦ hV_pos ![z, x 1, x 2, x 3] hz)
      (hcV.comp (contDiff_vec4_z (x 1) (x 2) (x 3)).continuous)
      (W_pos.contDiff.continuous.comp (contDiff_vec4_z (x 1) (x 2) (x 3)).continuous)
    rw [closure_Ioi] at hcl
    have hxm : x = ![0, x 1, x 2, x 3] := by ext i; fin_cases i <;> simp [hx]
    rw [hxm]; exact hcl (le_refl (0 : ℝ))
  · exact hV_pos x hx

/-- Bidirectional Case 1 classification (`ν ≠ 0`, Eq. (45)):
on `{x | x 0 ≠ 0}`, `V : SmoothVecField4` solves `SolvesDetSystemOn` for
`C = C₀ e^{p u}`, `K = K₀ e^{q u}`, `E = E₀ e^{(2q - 4p)/3 u}` (`2q - 4p ≠ 0`,
`C₀, K₀, E₀, β, γ, ν ≠ 0`) iff `V ∈ algG1_1 p q`. -/
theorem exp_solvesDetSystemOn_nu_nonzero_iff {C₀ K₀ E₀ ν γ ρ β p q : ℝ}
    (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hν : ν ≠ 0)
    (hr : 2 * q - 4 * p ≠ 0) (V : SmoothVecField4) :
    SolvesDetSystemOn (expConstitutive C₀ p) (expConstitutive K₀ q)
      (expConstitutive E₀ ((2 * q - 4 * p) / 3)) ν γ ρ β {x : Fin 4 → ℝ | x 0 ≠ 0} V ↔
    V ∈ algG1_1 p q := by
  constructor
  · intro hdet
    obtain ⟨c_η, τ₀, ξ₀, b₀, rfl, hνξ⟩ :=
      exp_solvesDetSystemOn_ne_zero_extend hC₀ hK₀ hE₀ hβ hγ hr hdet
    have hξ0 : ξ₀ = 0 := (mul_eq_zero.mp hνξ).resolve_left hν
    rw [hξ0, zero_smul, add_zero]
    exact (mem_lieSpan_iff_span (by ext; simp; tauto) (closed_G1_1 p q) _).mpr
      ⟨![c_η, τ₀, b₀], by simp [Fin.sum_univ_three]⟩
  · intro hV
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) (closed_G1_1 p q)
      (fun i ↦ by fin_cases i <;> intro z t u w hz <;>
        first | exact vecX1_solvesDeterminingEqs C₀ K₀ E₀ ν γ ρ β p q z t u w hC₀ hz
              | exact vecT_solvesDeterminingEqs _ _ _ ν γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs _ _ _ ν γ ρ β z t u w) hV

/-- Bidirectional Case 1 classification on `{x | 0 < x 0}` (`ν ≠ 0`):
`V` solves `SolvesDetSystemOn` on `{x | 0 < x 0}` iff `V` agrees on `0 < x 0` with some
`W ∈ algG1_1 p q`. -/
theorem exp_solvesDetSystemOn_nu_nonzero_pos_iff {C₀ K₀ E₀ ν γ ρ β p q : ℝ}
    (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hν : ν ≠ 0)
    (hr : 2 * q - 4 * p ≠ 0) (V : SmoothVecField4) :
    SolvesDetSystemOn (expConstitutive C₀ p) (expConstitutive K₀ q)
      (expConstitutive E₀ ((2 * q - 4 * p) / 3)) ν γ ρ β {x : Fin 4 → ℝ | 0 < x 0} V ↔
    ∃ W ∈ algG1_1 p q, ∀ x : Fin 4 → ℝ, 0 < x 0 → V x = W x := by
  constructor
  · intro hdet
    obtain ⟨c_η, ξ₀, τ₀, b₀, hV, _, hνξ⟩ := exp_reduced_on_open isOpen_Ioi isPreconnected_Ioi
      zero_lt_one (fun _ hz ↦ hz.ne') hC₀ hK₀ hE₀ hβ hγ (div_ne_zero hr (by norm_num)) hdet
    have hξ0 : ξ₀ = 0 := (mul_eq_zero.mp hνξ).resolve_left hν
    refine ⟨c_η • vfX1 p q + τ₀ • vfT + b₀ • vfW,
      (mem_lieSpan_iff_span (by ext; simp; tauto) (closed_G1_1 p q) _).mpr
        ⟨![c_η, τ₀, b₀], by simp [Fin.sum_univ_three]⟩, fun x hx ↦ ?_⟩
    rw [hV x hx, hξ0, zero_smul, add_zero]
  · rintro ⟨W, hW, hVW⟩
    refine (solvesDetSystemOn_congr (isOpen_Ioi.preimage (continuous_apply (0 : Fin 4))) hVW).mpr ?_
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) (closed_G1_1 p q)
      (fun i ↦ by fin_cases i <;> intro z t u w hz <;>
        first | exact vecX1_solvesDeterminingEqs C₀ K₀ E₀ ν γ ρ β p q z t u w hC₀ hz.ne'
              | exact vecT_solvesDeterminingEqs _ _ _ ν γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs _ _ _ ν γ ρ β z t u w) hW

/-- Bidirectional planar Case 1 classification (`ν = 0`, Eq. (46)):
on `{x | x 0 ≠ 0}`, `V : SmoothVecField4` solves `SolvesDetSystemOn` for `ν = 0` and
`C = C₀ e^{p u}`, `K = K₀ e^{q u}`, `E = E₀ e^{(2q - 4p)/3 u}` (`2q - 4p ≠ 0`,
`C₀, K₀, E₀, β, γ ≠ 0`) iff `V ∈ algG2_1 p q`. -/
theorem exp_solvesDetSystemOn_nu_zero_iff {C₀ K₀ E₀ γ ρ β p q : ℝ}
    (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hr : 2 * q - 4 * p ≠ 0) (V : SmoothVecField4) :
    SolvesDetSystemOn (expConstitutive C₀ p) (expConstitutive K₀ q)
      (expConstitutive E₀ ((2 * q - 4 * p) / 3)) 0 γ ρ β {x : Fin 4 → ℝ | x 0 ≠ 0} V ↔
    V ∈ algG2_1 p q := by
  constructor
  · intro hdet
    obtain ⟨c_η, τ₀, ξ₀, b₀, rfl, _⟩ :=
      exp_solvesDetSystemOn_ne_zero_extend hC₀ hK₀ hE₀ hβ hγ hr hdet
    exact (mem_lieSpan_iff_span (by ext; simp; tauto) (closed_G2_1 p q) _).mpr
      ⟨![c_η, τ₀, ξ₀, b₀], by simp [Fin.sum_univ_four]⟩
  · intro hV
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) (closed_G2_1 p q)
      (fun i ↦ by fin_cases i <;> intro z t u w hz <;>
        first | exact vecX1_solvesDeterminingEqs C₀ K₀ E₀ 0 γ ρ β p q z t u w hC₀ hz
              | exact vecT_solvesDeterminingEqs _ _ _ 0 γ ρ β z t u w
              | exact vecZ_solvesDeterminingEqs_nu_zero _ _ _ γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs _ _ _ 0 γ ρ β z t u w) hV

end ExponentialClassification

end Papers.arxiv_2607_02534
