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
public import Papers.arxiv_2607_02534.SymmetryCases

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-Law and Constant-Elasticity Bidirectional Lie Group Classification

Proves the Case 2 (power-law constitutive class) and Case 3 (general constant-elasticity `K = K₀ C²`
and shifted power-law class) bidirectional (`↔`) group classification theorems in Section 2 of
Manjit Singh and Radhika (`arXiv:2607.02534v1`), together with the explicit `de8Printed` collapse to
`r = 0` and the omitted Case 2 constant-elasticity symmetry `vfZW` (`z ∂_w`).

## Main declarations

* `Papers.arxiv_2607_02534.vfX2Gen`, `vfX2Gen_toFun`, `vfX2Gen_two_mul`
* `Papers.arxiv_2607_02534.power_solvesDetSystemOn_classification`,
  `Papers.arxiv_2607_02534.power_de8Printed_forces_r_zero`
* `Papers.arxiv_2607_02534.algG12WithZW`, `algG22WithZW`,
  `Papers.arxiv_2607_02534.power_r_zero_solvesDetSystemOn_nu_nonzero_iff`,
  `Papers.arxiv_2607_02534.power_r_zero_solvesDetSystemOn_nu_zero_iff`,
  `Papers.arxiv_2607_02534.vfZW_not_eq_on_power_algG1_2`
* `Papers.arxiv_2607_02534.constE_K_sq_classification`,
  `Papers.arxiv_2607_02534.shiftedPower_solvesDetSystemOn_nu_nonzero_iff`,
  `Papers.arxiv_2607_02534.shiftedPower_solvesDetSystemOn_nu_zero_iff`
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

/-! ### 1. Case 2: Power-Law Class
(Eq. (47)–(56)) -/
section PowerLawClassification

private def clmX2Gen (p q : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => ((2 * q - p) / 3) • .proj 0
    | 1 => ((p + q) / 3) • .proj 1
    | 2 => .proj 2
    | 3 => (p + 1) • .proj 3

private lemma contDiff_vecX2Gen (p q : ℝ) :
    ContDiff ℝ ⊤ (vecX2Gen ((2 * q - p) / 3) ((p + q) / 3) p) := by
  rw [show vecX2Gen ((2 * q - p) / 3) ((p + q) / 3) p = clmX2Gen p q from
    funext fun x ↦ by ext i; fin_cases i <;> simp [vecX2Gen_apply, clmX2Gen]]
  exact (clmX2Gen p q).contDiff

/-- Smooth vector field realization `vfX2Gen p q` of the repaired two-parameter power-law scaling
generator `vecX2Gen ((2*q - p)/3) ((p + q)/3) p` in `SmoothVecField4`. -/
@[expose] def vfX2Gen (p q : ℝ) : SmoothVecField4 :=
  ⟨vecX2Gen ((2 * q - p) / 3) ((p + q) / 3) p, by exact contDiff_vecX2Gen p q⟩

@[simp] theorem vfX2Gen_toFun (p q : ℝ) :
    (vfX2Gen p q).toFun = vecX2Gen ((2 * q - p) / 3) ((p + q) / 3) p := rfl

@[simp] theorem vfX2Gen_two_mul (p : ℝ) : vfX2Gen p (2 * p) = vfX2 p := by
  ext x i
  have h1 : (2 * (2 * p) - p) / 3 = p := by ring
  have h2 : (p + 2 * p) / 3 = p := by ring
  fin_cases i <;> simp [vfX2Gen_toFun, vecX2Gen_apply, vfX2_toFun, vecX2_apply, h1, h2]

private lemma rpow_pos_ne {u : ℝ} (hu : 0 < u) (a : ℝ) : u ^ a ≠ 0 :=
  (Real.rpow_pos_of_pos hu a).ne'

private lemma isOpen_pow : IsOpen {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < x 2} :=
  (isOpen_Ioi.preimage (continuous_apply (0 : Fin 4))).inter
    (isOpen_Ioi.preimage (continuous_apply (2 : Fin 4)))

private lemma eval_powCombo (c_η p q ξ₀ τ₀ b₁_c b₀ : ℝ) (x : Fin 4 → ℝ) :
    (c_η • vfX2Gen p q + τ₀ • vfT + ξ₀ • vfZ + b₁_c • vfZW + b₀ • vfW) x =
      ![c_η * ((2 * q - p) / 3 * x 0) + ξ₀, c_η * ((p + q) / 3 * x 1) + τ₀,
        c_η * x 2, c_η * ((p + 1) * x 3) + b₁_c * x 0 + b₀] := by
  ext i; fin_cases i <;>
    simp [vecX2Gen_apply, vecT_apply, vecZ_apply, vecZW_apply, vecW_apply]

/-- Full Case 2 (power-law ansatz `η = c_η u` on `Ω_pow := {x | 0 < x 0 ∧ 0 < x 2}`)
classification theorem: under `C₀, K₀, E₀, β, γ ≠ 0`, `SolvesDetSystemOn (powerConstitutive C₀ p)
(powerConstitutive K₀ q) (powerConstitutive E₀ r) ν γ ρ β Ω_pow V` with `∀ x ∈ Ω_pow,
V x 2 = c_η * x 2` yields:
- if `r ≠ 0` and `r ≠ 1`, then `c_η * (r - (2*q - 4*p)/3) = 0` and `V` agrees on `Ω_pow` with
  `c_η • vfX2Gen p q + τ₀ • vfT + ξ₀ • vfZ + b₀ • vfW` with `ν * ξ₀ = 0`;
- if `r = 0`, `c_η * (q - 2 * p) = 0` and `V` agrees on `Ω_pow` with
  `c_η • vfX2Gen p q + τ₀ • vfT + ξ₀ • vfZ + b₁ • vfZW + b₀ • vfW` with `ν * ξ₀ = 0`. -/
theorem power_solvesDetSystemOn_classification
    {C₀ K₀ E₀ ν γ ρ β p q r c_η : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) {V : SmoothVecField4}
    (hdet : SolvesDetSystemOn (powerConstitutive C₀ p) (powerConstitutive K₀ q)
      (powerConstitutive E₀ r) ν γ ρ β {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < x 2} V)
    (hη_ansatz : ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 → V x 2 = c_η * x 2) :
    (r ≠ 0 → r ≠ 1 → c_η * (r - (2 * q - 4 * p) / 3) = 0 ∧
      ∃ ξ₀ τ₀ b₀ : ℝ, ν * ξ₀ = 0 ∧
        ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 →
          V x = (c_η • vfX2Gen p q + τ₀ • vfT + ξ₀ • vfZ + b₀ • vfW) x) ∧
    (r = 0 → c_η * (q - 2 * p) = 0 ∧ ∃ ξ₀ τ₀ b₁ b₀ : ℝ, ν * ξ₀ = 0 ∧
      ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 →
        V x = (c_η • vfX2Gen p q + τ₀ • vfT + ξ₀ • vfZ + b₁ • vfZW + b₀ • vfW) x) := by
  obtain ⟨ξ, τ, a, η, B, hR⟩ := exists_reducedDeterminingSystem isOpen_Ioi isPreconnected_Ioi
    (zero_lt_one : (0 : ℝ) < 1) isOpen_Ioi isPreconnected_Ioi (zero_lt_one : (0 : ℝ) < 1) hdet
  have hτ_lin := reduced_tau_linear hR (zero_lt_one : (0 : ℝ) < 1) (zero_lt_one : (0 : ℝ) < 1) hγ
  have hR' := hR
  rcases hR with ⟨hξ_cd, _, ha_cd, _, _, _, hV0, hV1, hV2, hV3,
    hde1, hde2, _, _, hde8, hde9, _, hde12, hbranch⟩
  let T := deriv τ 0
  have hη_eq : ∀ {z}, 0 < z → ∀ t {u}, 0 < u → η z t u = c_η * u := fun {z} hz t {u} hu ↦ by
    simpa using (hV2 ![z, t, u, 0] hz hu).symm.trans (hη_ansatz ![z, t, u, 0] hz hu)
  have hη_u_eq : ∀ {z}, 0 < z → ∀ t {u}, 0 < u → deriv (fun u' ↦ η z t u') u = c_η :=
    fun {z} hz t {u} hu ↦ by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu)
        fun u' hu' ↦ hη_eq hz t hu').deriv_eq, deriv_const_mul_id]
  have hη_z_zero : ∀ {z}, 0 < z → ∀ t {u}, 0 < u → deriv (fun z' ↦ η z' t u) z = 0 :=
    fun {z} hz t {u} hu ↦ by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz)
        fun z' hz' ↦ hη_eq hz' t hu).deriv_eq, deriv_const']
  have hη_t_zero : ∀ {z}, 0 < z → ∀ t {u}, 0 < u → deriv (fun t' ↦ η z t' u) t = 0 :=
    fun {z} hz t {u} hu ↦ by
      rw [show (fun t' ↦ η z t' u) = fun _ ↦ c_η * u from funext fun t' ↦ hη_eq hz t' hu,
        deriv_const']
  have hη_zu_zero : ∀ {z}, 0 < z → ∀ t {u}, 0 < u →
      deriv (fun z' ↦ deriv (fun u' ↦ η z' t u') u) z = 0 := fun {z} hz t {u} hu ↦ by
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz)
      fun z' hz' ↦ hη_u_eq hz' t hu).deriv_eq, deriv_const']
  have ha_eval : ∀ z : ℝ, 0 < z → a z = c_η * (p + 1) - 1 / 2 * T := fun z hz ↦ by
    have h1 := hde1 z hz 0 1 zero_lt_one
    rw [hη_eq hz 0 zero_lt_one, hη_u_eq hz 0 zero_lt_one, (hτ_lin 0).1, powerConstitutive_apply,
      deriv_powerConstitutive _ _ one_ne_zero] at h1
    simp only [Real.one_rpow, mul_one] at h1
    have hC_rat : c_η * (C₀ * p) / C₀ = c_η * p := by field_simp [hC₀]
    linarith [hC_rat]
  have ha_deriv_zero : ∀ z : ℝ, 0 < z → deriv a z = 0 := fun z hz ↦ by
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz) fun z' hz' ↦ ha_eval z' hz').deriv_eq,
      deriv_const']
  have hξ_zz_zero : ∀ z : ℝ, 0 < z → deriv (deriv ξ) z = 0 := fun z hz ↦ by
    have h8 := hde8 z hz 0 1 zero_lt_one
    rw [ha_deriv_zero z hz, hη_z_zero hz 0 zero_lt_one, powerConstitutive_apply] at h8
    simp only [Real.one_rpow, mul_one, mul_zero, sub_zero, zero_mul] at h8
    exact (mul_eq_zero.mp h8).resolve_left hE₀
  have hξ_deriv_const : ∀ z : ℝ, 0 < z → deriv ξ z = deriv ξ 1 := fun z hz ↦
    eqOn_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (diff_deriv hξ_cd) hξ_zz_zero hz zero_lt_one
  let A := deriv ξ 1
  obtain ⟨ξ₀, hξ_aff⟩ := eqOn_affine_of_deriv_eq_const isOpen_Ioi isPreconnected_Ioi
    (diff_of_contDiff_top hξ_cd) hξ_deriv_const zero_lt_one
  have hde2_rel : A = c_η * (q - p) / 2 + 1 / 2 * T := by
    have h2 := hde2 1 zero_lt_one 0 1 zero_lt_one
    rw [hη_eq zero_lt_one 0 zero_lt_one, hξ_deriv_const 1 zero_lt_one, (hτ_lin 0).1,
      powerConstitutive_apply, powerConstitutive_apply, deriv_powerConstitutive _ _ one_ne_zero,
      deriv_powerConstitutive _ _ one_ne_zero] at h2
    simp only [Real.one_rpow, mul_one] at h2
    have hdiv : K₀ * c_η * (C₀ * p) / C₀ = K₀ * (c_η * p) := by field_simp [hC₀]
    linarith [(mul_eq_zero.mp
      (by linarith : K₀ * (c_η * p + 2 * A - T - c_η * q) = 0)).resolve_left hK₀]
  have hde9_rel : 2 * A - 2 * T = c_η * r := by
    have h9 := hde9 1 zero_lt_one 0 1 zero_lt_one
    rw [hη_eq zero_lt_one 0 zero_lt_one, hξ_deriv_const 1 zero_lt_one, (hτ_lin 0).1,
      powerConstitutive_apply, deriv_powerConstitutive _ _ one_ne_zero] at h9
    simp only [Real.one_rpow, mul_one] at h9
    linarith [(mul_eq_zero.mp (by linarith : E₀ * (2 * A - 2 * T - c_η * r) = 0)).resolve_left hE₀]
  have hνξ₀ := reduced_xi_radial_const (zero_lt_one : (0 : ℝ) < 1) one_ne_zero
    (zero_lt_one : (0 : ℝ) < 1) hR'
    (by rw [powerConstitutive_apply, Real.one_rpow, mul_one]; exact hK₀)
    hξ_aff rfl (hξ_zz_zero 1 zero_lt_one) (hη_z_zero zero_lt_one 0 zero_lt_one)
    (hη_zu_zero zero_lt_one 0 zero_lt_one)
  have hde12_rel : ∀ z : ℝ, 0 < z → ∀ t, ∀ u : ℝ, 0 < u →
      (A - c_η - 3 / 2 * T + (c_η * (p + 1) - 1 / 2 * T)) * β -
        deriv (fun z' ↦ B z' t) z * (E₀ * r * u ^ (r - 1)) = 0 := fun z hz t u hu ↦ by
    have h12 := hde12 z hz t u hu
    rw [hξ_deriv_const z hz, hη_u_eq hz t hu, (hτ_lin t).1, ha_eval z hz,
      deriv_powerConstitutive E₀ r hu.ne'] at h12
    exact h12
  obtain ⟨b₁, b₀, hB_aff, hb₁_eq⟩ := reduced_B_affine_of_eta_const_zt isOpen_Ioi isPreconnected_Ioi
    (zero_lt_one : (0 : ℝ) < 1) (zero_lt_one : (0 : ℝ) < 1) hR' hγ
    (by rw [powerConstitutive_apply, Real.one_rpow, mul_one]; exact hE₀)
    (fun z hz t ↦ hη_t_zero hz t zero_lt_one) (fun z hz t ↦ hη_z_zero hz t zero_lt_one)
  have finish : ∀ (b₁_c : ℝ),
      (A - c_η - 3 / 2 * T + (c_η * (p + 1) - 1 / 2 * T) = 0) →
      (∀ z ∈ Set.Ioi (0 : ℝ), ∀ t, B z t = b₁_c * z + b₀) →
      ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 →
        V x = (c_η • vfX2Gen p q + τ 0 • vfT + ξ₀ • vfZ + b₁_c • vfZW + b₀ • vfW) x :=
    fun b₁_c h12c hB' x hx0 hx2 ↦ by
      have hA_eq : A = c_η * ((2 * q - p) / 3) := by linarith
      have hT_eq : T = c_η * ((p + q) / 3) := by linarith
      rw [eval_powCombo]; refine vec4_eq_of_coords ?_ ?_ ?_ ?_
      · rw [hV0 x hx0 hx2, hξ_aff (x 0) hx0]
        change A * x 0 + ξ₀ = c_η * ((2 * q - p) / 3 * x 0) + ξ₀; rw [hA_eq]; ring
      · rw [hV1 x hx0 hx2, (hτ_lin (x 1)).2]
        change T * x 1 + τ 0 = c_η * ((p + q) / 3 * x 1) + τ 0; rw [hT_eq]; ring
      · rw [hV2 x hx0 hx2, hη_eq hx0 (x 1) hx2]; rfl
      · rw [hV3 x hx0 hx2, (hτ_lin (x 1)).1, ha_eval (x 0) hx0, hB' (x 0) hx0 (x 1)]
        change (1 / 2 * T + (c_η * (p + 1) - 1 / 2 * T)) * x 3 + (b₁_c * x 0 + b₀) =
          c_η * ((p + 1) * x 3) + b₁_c * x 0 + b₀
        ring
  constructor
  · intro hr0 hr1
    have hpow_ne : (2 : ℝ) ^ (r - 1) - 1 ≠ 0 := fun heq ↦ hr1 (by
      have h2r : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; linarith
      linarith [(Real.strictMono_rpow_of_base_gt_one (by norm_num)).injective h2r])
    have h1 := hde12_rel 1 zero_lt_one 0 1 zero_lt_one
    have h2 := hde12_rel 1 zero_lt_one 0 2 (by norm_num)
    rw [hb₁_eq 1 zero_lt_one 0, Real.one_rpow, mul_one] at h1; rw [hb₁_eq 1 zero_lt_one 0] at h2
    have hb₁0 : b₁ = 0 := (mul_eq_zero.mp (by
      linarith : b₁ * (E₀ * r * ((2 : ℝ) ^ (r - 1) - 1)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero hE₀ hr0) hpow_ne)
    rw [hb₁0, zero_mul, sub_zero] at h1
    have hde12_c := (mul_eq_zero.mp h1).resolve_right hβ
    refine ⟨by linarith, ξ₀, τ 0, b₀, hνξ₀, fun x hx0 hx2 ↦ ?_⟩
    have hV := finish 0 hde12_c (fun z hz t ↦ by simpa [hb₁0] using hB_aff z hz t) x hx0 hx2
    rw [zero_smul, add_zero] at hV; exact hV
  · intro hr0; subst hr0
    have h12 := hde12_rel 1 zero_lt_one 0 1 zero_lt_one
    simp only [mul_zero, zero_mul, sub_zero] at h12
    have hde12_c := (mul_eq_zero.mp h12).resolve_right hβ
    exact ⟨by linarith, ξ₀, τ 0, b₁, b₀, hνξ₀, finish b₁ hde12_c hB_aff⟩

/-- Algebraic proof that the printed Eq. (5k) (`de8Printed`) forces constant elasticity
`r = 0` under the power-law ansatz `η = u` (`V x 2 = x 2`, `V x 0 = ξ(x 0)`), explaining
Eq. (48) (`main.tex:640-650`). -/
theorem power_de8Printed_forces_r_zero {E₀ r z t u w : ℝ} (hE₀ : E₀ ≠ 0) (hu : 0 < u)
    {ξ φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hξ_zz : pdZ (pdZ ξ) z t u w = 0) (hφ_zw : pdZ (pdW φ) z t u w = 0)
    (hde8p : de8Printed (powerConstitutive E₀ r) ξ (fun _ _ u' _ ↦ u') φ z t u w) :
    r = 0 := by
  rw [de8Printed_iff, hξ_zz, hφ_zw] at hde8p
  have hηu : pdU (fun _ _ u' _ ↦ u') z t u w = 1 := by simp [pdU_apply]
  rw [hηu, deriv_powerConstitutive E₀ r hu.ne'] at hde8p
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (by
    linarith : E₀ * r * u ^ (r - 1) = 0)).resolve_right (rpow_pos_ne hu (r - 1)))).resolve_left hE₀

/-- Admitted `r = 0` power-law Lie algebra `⟨∂_t, ∂_w, z ∂_w, X^(2)⟩` (`ν ≠ 0`) including the
omitted generator `z ∂_w` (`algG1_2 p` extended by `vfZW`). -/
def algG12WithZW (p : ℝ) : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfW, vfZW, vfX2 p}

/-- Admitted `r = 0` planar power-law Lie algebra `⟨∂_t, ∂_z, ∂_w, z ∂_w, X^(2)⟩` (`ν = 0`)
including the omitted generator `z ∂_w` (`algG2_2 p` extended by `vfZW`). -/
def algG22WithZW (p : ℝ) : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfZ, vfW, vfZW, vfX2 p}

private lemma closed_G1_2WithZW (p : ℝ) : ∀ i j : Fin 4,
    ⁅![vfX2 p, vfT, vfW, vfZW] i, ![vfX2 p, vfT, vfW, vfZW] j⁆ ∈
      Submodule.span ℝ (Set.range ![vfX2 p, vfT, vfW, vfZW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp <;> first
    | exact span_zero_of_lie (lie_self _) | exact span_zero_of_lie lie_vfT_vfW
    | exact span_zero_of_lie lie_vfT_vfZW | exact span_zero_of_lie lie_vfW_vfZW
    | exact span_zero_of_lie_sym lie_vfT_vfW | exact span_zero_of_lie_sym lie_vfT_vfZW
    | exact span_zero_of_lie_sym lie_vfW_vfZW
    | exact span_smul_of_lie 1 (lie_vfX2_vfT p) | exact span_smul_of_lie 2 (lie_vfX2_vfW p)
    | exact span_smul_of_lie 3 (show ⁅vfX2 p, vfZW⁆ = (-1 : ℝ) • vfZW by
        rw [lie_vfX2_vfZW, neg_one_smul])
    | exact span_smul_of_lie_sym 1 (lie_vfX2_vfT p) | exact span_smul_of_lie_sym 2 (lie_vfX2_vfW p)
    | exact span_smul_of_lie_sym 3 (show ⁅vfX2 p, vfZW⁆ = (-1 : ℝ) • vfZW by
        rw [lie_vfX2_vfZW, neg_one_smul])

private lemma closed_G2_2WithZW (p : ℝ) : ∀ i j : Fin 5,
    ⁅![vfX2 p, vfT, vfZ, vfW, vfZW] i, ![vfX2 p, vfT, vfZ, vfW, vfZW] j⁆ ∈
      Submodule.span ℝ (Set.range ![vfX2 p, vfT, vfZ, vfW, vfZW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp <;> first
    | exact span_zero_of_lie (lie_self _) | exact span_zero_of_lie lie_vfT_vfZ
    | exact span_zero_of_lie lie_vfT_vfW | exact span_zero_of_lie lie_vfT_vfZW
    | exact span_zero_of_lie lie_vfZ_vfW | exact span_zero_of_lie lie_vfW_vfZW
    | exact span_zero_of_lie_sym lie_vfT_vfZ | exact span_zero_of_lie_sym lie_vfT_vfW
    | exact span_zero_of_lie_sym lie_vfT_vfZW | exact span_zero_of_lie_sym lie_vfZ_vfW
    | exact span_zero_of_lie_sym lie_vfW_vfZW
    | exact span_smul_of_lie 3 (show ⁅vfZ, vfZW⁆ = (1 : ℝ) • vfW by
        rw [lie_vfZ_vfZW, one_smul])
    | exact span_smul_of_lie_sym 3 (show ⁅vfZ, vfZW⁆ = (1 : ℝ) • vfW by
        rw [lie_vfZ_vfZW, one_smul])
    | exact span_smul_of_lie 1 (lie_vfX2_vfT p) | exact span_smul_of_lie 2 (lie_vfX2_vfZ p)
    | exact span_smul_of_lie 3 (lie_vfX2_vfW p)
    | exact span_smul_of_lie 4 (show ⁅vfX2 p, vfZW⁆ = (-1 : ℝ) • vfZW by
        rw [lie_vfX2_vfZW, neg_one_smul])
    | exact span_smul_of_lie_sym 1 (lie_vfX2_vfT p) | exact span_smul_of_lie_sym 2 (lie_vfX2_vfZ p)
    | exact span_smul_of_lie_sym 3 (lie_vfX2_vfW p)
    | exact span_smul_of_lie_sym 4 (show ⁅vfX2 p, vfZW⁆ = (-1 : ℝ) • vfZW by
        rw [lie_vfX2_vfZW, neg_one_smul])

/-- Bidirectional Case 2 (`r = 0, q = 2p`) classification (`ν ≠ 0`): under `V x 2 = c_η * x 2`
on `Ω_pow := {x | 0 < x 0 ∧ 0 < x 2}`, `V` satisfies `SolvesDetSystemOn (powerConstitutive C₀ p)
(powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀) ν γ ρ β Ω_pow` (`C₀, K₀, E₀, β, γ, ν ≠ 0`) iff
`V` agrees on `Ω_pow` with some `W ∈ algG12WithZW p` (the extension of `algG1_2 p` by `z ∂_w`). -/
theorem power_r_zero_solvesDetSystemOn_nu_nonzero_iff
    {C₀ K₀ E₀ ν γ ρ β p c_η : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hν : ν ≠ 0) {V : SmoothVecField4}
    (hη_ansatz : ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 → V x 2 = c_η * x 2) :
    SolvesDetSystemOn (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀)
      ν γ ρ β {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < x 2} V ↔
    ∃ W ∈ algG12WithZW p, ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 → V x = W x := by
  have hE_eq : (fun _ : ℝ ↦ E₀) = powerConstitutive E₀ 0 := by ext u; simp [powerConstitutive_apply]
  constructor
  · intro hdet; rw [hE_eq] at hdet
    obtain ⟨ξ₀, τ₀, b₁, b₀, hνξ, hV⟩ :=
      (power_solvesDetSystemOn_classification hC₀ hK₀ hE₀ hβ hγ hdet hη_ansatz).2 rfl |>.2
    have hξ0 : ξ₀ = 0 := (mul_eq_zero.mp hνξ).resolve_left hν
    refine ⟨c_η • vfX2 p + τ₀ • vfT + b₀ • vfW + b₁ • vfZW,
      (mem_lieSpan_iff_span (by ext; simp; tauto) (closed_G1_2WithZW p) _).mpr
        ⟨![c_η, τ₀, b₀, b₁], by simp [Fin.sum_univ_four]⟩, fun x hx0 hx2 ↦ ?_⟩
    rw [hV x hx0 hx2, vfX2Gen_two_mul, hξ0, zero_smul, add_zero]
    exact congrFun (congrArg SmoothVecField4.toFun (by abel)) x
  · rintro ⟨W, hW, hVW⟩
    refine (solvesDetSystemOn_congr isOpen_pow (fun x hx ↦ hVW x hx.1 hx.2)).mpr ?_
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) (closed_G1_2WithZW p)
      (fun i ↦ by fin_cases i <;> intro z t u w ⟨hz, hu⟩ <;>
        first | exact vecX2_solvesDeterminingEqs C₀ K₀ E₀ ν γ ρ β p z t u w hC₀ hz.ne' hu
              | exact vecT_solvesDeterminingEqs _ _ _ ν γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs _ _ _ ν γ ρ β z t u w
              | exact vecZW_solvesDeterminingEqs _ _ E₀ ν γ ρ β z t u w) hW

/-- Bidirectional planar Case 2 (`r = 0, q = 2p`) classification (`ν = 0`): under `V x 2 =
c_η * x 2` on `Ω_pow := {x | 0 < x 0 ∧ 0 < x 2}`, `V` satisfies `SolvesDetSystemOn
(powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀) 0 γ ρ β Ω_pow`
(`C₀, K₀, E₀, β, γ ≠ 0`) iff `V` agrees on `Ω_pow` with some `W ∈ algG22WithZW p` (the extension
of `algG2_2 p` by `z ∂_w`). -/
theorem power_r_zero_solvesDetSystemOn_nu_zero_iff
    {C₀ K₀ E₀ γ ρ β p c_η : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) {V : SmoothVecField4}
    (hη_ansatz : ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 → V x 2 = c_η * x 2) :
    SolvesDetSystemOn (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀)
      0 γ ρ β {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < x 2} V ↔
    ∃ W ∈ algG22WithZW p, ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 → V x = W x := by
  have hE_eq : (fun _ : ℝ ↦ E₀) = powerConstitutive E₀ 0 := by ext u; simp [powerConstitutive_apply]
  constructor
  · intro hdet; rw [hE_eq] at hdet
    obtain ⟨ξ₀, τ₀, b₁, b₀, _, hV⟩ :=
      (power_solvesDetSystemOn_classification hC₀ hK₀ hE₀ hβ hγ hdet hη_ansatz).2 rfl |>.2
    refine ⟨c_η • vfX2 p + τ₀ • vfT + ξ₀ • vfZ + b₀ • vfW + b₁ • vfZW,
      (mem_lieSpan_iff_span (by ext; simp; tauto) (closed_G2_2WithZW p) _).mpr
        ⟨![c_η, τ₀, ξ₀, b₀, b₁], by simp [Fin.sum_univ_five]⟩, fun x hx0 hx2 ↦ ?_⟩
    rw [hV x hx0 hx2, vfX2Gen_two_mul]
    exact congrFun (congrArg SmoothVecField4.toFun (by abel)) x
  · rintro ⟨W, hW, hVW⟩
    refine (solvesDetSystemOn_congr isOpen_pow (fun x hx ↦ hVW x hx.1 hx.2)).mpr ?_
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) (closed_G2_2WithZW p)
      (fun i ↦ by fin_cases i <;> intro z t u w ⟨hz, hu⟩ <;>
        first | exact vecX2_solvesDeterminingEqs C₀ K₀ E₀ 0 γ ρ β p z t u w hC₀ hz.ne' hu
              | exact vecT_solvesDeterminingEqs _ _ _ 0 γ ρ β z t u w
              | exact vecZ_solvesDeterminingEqs_nu_zero _ _ _ γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs _ _ _ 0 γ ρ β z t u w
              | exact vecZW_solvesDeterminingEqs _ _ E₀ 0 γ ρ β z t u w) hW

/-- Constant-elasticity symmetry witness: `vfZW` (`z ∂_w`) satisfies `SolvesDetSystemOn` for the
power-law `E = E₀` branch everywhere, yet does not agree on `Ω_pow := {x | 0 < x 0 ∧ 0 < x 2}`
with any element of `algG1_2 p`. -/
theorem vfZW_not_eq_on_power_algG1_2 (C₀ K₀ E₀ ν γ ρ β p : ℝ) :
    SolvesDetSystemOn (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀)
      ν γ ρ β {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < x 2} vfZW ∧
    ¬ ∃ W ∈ algG1_2 p, ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 2 → vfZW x = W x := by
  refine ⟨fun z t u w _ ↦ vecZW_solvesDeterminingEqs _ _ E₀ ν γ ρ β z t u w, ?_⟩
  rintro ⟨W, hW, heq⟩
  rcases (mem_lieSpan_iff_span (by ext; simp; tauto) (closed_G1_2 p) W).mp hW with ⟨c, rfl⟩
  have h1_3 := congrFun (heq ![1, 0, 1, 0] zero_lt_one zero_lt_one) 3
  have h2_3 := congrFun (heq ![2, 0, 1, 0] (by norm_num) zero_lt_one) 3
  simp [Fin.sum_univ_three, vfZW_toFun, vecZW_apply, vecX2_apply, vecT_apply, vecW_apply]
    at h1_3 h2_3
  linarith

end PowerLawClassification

/-! ### 2. Case 3: Constant Elasticity & Shifted Power-Law Class
(Eq. (57)–(68)) -/
section ConstantElasticityAndShiftedPower

/-- General constant-elasticity (`E = E₀`) classification (Eq. (57)
through Eq. (65), `main.tex:715-786`): on an open connected product
`Ω_C := {x | 0 < x 0 ∧ x 2 ∈ I}` with `C` differentiable on `I`, `C ≠ 0`, `C' ≠ 0`, `K = K₀ C²`,
`E = E₀` (`E₀, K₀, γ ≠ 0`), any `SolvesDetSystemOn` solution `V` forces `ξ(z) = p * z + ξ₀`,
`τ(t) = p * t + τ₀`, `η(u) = q * u + n`, `φ(z, t, w) = (p + q) * w + b₁ * z + b₀`,
`η(u) * (C'(u) / C(u)) = p` on `I`, and `ν * ξ₀ = 0`. -/
theorem constE_K_sq_classification
    {C : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hC_diff : ∀ u ∈ I, DifferentiableAt ℝ C u)
    (hC_ne : ∀ u ∈ I, C u ≠ 0) (hC'_ne : ∀ u ∈ I, deriv C u ≠ 0)
    {u₀ : ℝ} (hu₀ : u₀ ∈ I) {K₀ E₀ ν γ ρ β : ℝ} (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hγ : γ ≠ 0) {V : SmoothVecField4}
    (hdet : SolvesDetSystemOn C (fun u ↦ K₀ * (C u) ^ 2) (fun _ ↦ E₀) ν γ ρ β
      {x : Fin 4 → ℝ | 0 < x 0 ∧ x 2 ∈ I} V) :
    ∃ (p q n ξ₀ τ₀ b₁ b₀ : ℝ), ν * ξ₀ = 0 ∧
      (∀ u ∈ I, (q * u + n) * (deriv C u / C u) = p) ∧
      ∀ x : Fin 4 → ℝ, 0 < x 0 → x 2 ∈ I →
        V x = (p * x 0) • ![1, 0, 0, 0] + (p * x 1 + τ₀) • ![0, 1, 0, 0] +
          (ξ₀ • vecZ x + (q * x 2 + n) • ![0, 0, 1, 0] +
            ((p + q) * x 3 + b₁ * x 0 + b₀) • ![0, 0, 0, 1]) := by
  let K : ℝ → ℝ := fun u ↦ K₀ * (C u) ^ 2
  obtain ⟨ξ, τ, a, η, B, hR⟩ := exists_reducedDeterminingSystem isOpen_Ioi isPreconnected_Ioi
    (zero_lt_one : (0 : ℝ) < 1) hI_open hI_conn hu₀ hdet
  have hτ_lin := reduced_tau_linear hR (zero_lt_one : (0 : ℝ) < 1) hu₀ hγ
  have hR' := hR
  rcases hR with ⟨hξ_cd, _, ha_cd, hη_u_cd, _, _, hV0, hV1, hV2, hV3,
    hde1, hde2, _, _, hde8, hde9, _, _, _⟩
  let p := deriv τ 0
  have hK_ne : ∀ u ∈ I, K u ≠ 0 := fun u hu ↦ mul_ne_zero hK₀ (pow_ne_zero 2 (hC_ne u hu))
  have hderiv_K : ∀ u ∈ I, deriv K u = 2 * K₀ * C u * deriv C u := fun u hu ↦ by
    have hc : HasDerivAt (fun y ↦ K₀ * C y ^ 2) (K₀ * (2 * C u ^ (2 - 1) * deriv C u)) u :=
      ((hC_diff u hu).hasDerivAt.pow 2).const_mul K₀
    rw [hc.deriv]; ring
  have hK_ratio : ∀ u ∈ I, deriv K u / K u = 2 * (deriv C u / C u) := fun u hu ↦ by
    rw [hderiv_K u hu]; dsimp only [K]; field_simp [hK₀, hC_ne u hu]
  have hξ_deriv : ∀ z : ℝ, 0 < z → deriv ξ z = p := fun z hz ↦ by
    have h9 := hde9 z hz 0 u₀ hu₀
    rw [(hτ_lin 0).1, deriv_const u₀ E₀, mul_zero, sub_zero] at h9
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linarith : E₀ * (deriv ξ z - p) = 0)).resolve_left hE₀)
  obtain ⟨ξ₀, hξ_aff⟩ := eqOn_affine_of_deriv_eq_const isOpen_Ioi isPreconnected_Ioi
    (diff_of_contDiff_top hξ_cd) hξ_deriv zero_lt_one
  have hηC_rel : ∀ z : ℝ, 0 < z → ∀ t, ∀ u ∈ I,
      η z t u * (deriv C u / C u) = p := fun z hz t u hu ↦ by
    have h2 := hde2 z hz t u hu; rw [hξ_deriv z hz, (hτ_lin t).1] at h2
    have hK_div : K u * (deriv K u / K u) = deriv K u := mul_div_cancel₀ _ (hK_ne u hu)
    have hfac : K u * (η z t u * (deriv C u / C u) + p - η z t u * (deriv K u / K u)) = 0 := by
      calc K u * (η z t u * (deriv C u / C u) + p - η z t u * (deriv K u / K u))
        _ = K u * η z t u * deriv C u / C u + 2 * K u * p - p * K u -
            η z t u * (K u * (deriv K u / K u)) := by ring
        _ = 0 := by rw [hK_div]; exact h2
    have hsum := (mul_eq_zero.mp hfac).resolve_left (hK_ne u hu)
    rw [hK_ratio u hu] at hsum; linarith
  have hη_expr : ∀ z : ℝ, 0 < z → ∀ t, ∀ u ∈ I, η z t u = p * C u / deriv C u :=
    fun z hz t u hu ↦ by
      have hc := hηC_rel z hz t u hu; have hCu := hC_ne u hu; have hC'u := hC'_ne u hu
      have hmul : η z t u * deriv C u = p * C u := by
        calc η z t u * deriv C u = (η z t u * (deriv C u / C u)) * C u := by field_simp [hCu]
          _ = p * C u := by rw [hc]
      field_simp [hC'u]; linarith [hmul]
  have hη_z_zero : ∀ z : ℝ, 0 < z → ∀ t, ∀ u ∈ I, deriv (fun z' ↦ η z' t u) z = 0 :=
    fun z hz t u hu ↦ by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz)
        fun z' hz' ↦ hη_expr z' hz' t u hu).deriv_eq, deriv_const']
  have hη_t_zero : ∀ z : ℝ, 0 < z → ∀ t, ∀ u ∈ I, deriv (fun t' ↦ η z t' u) t = 0 :=
    fun z hz t u hu ↦ by
      rw [show (fun t' ↦ η z t' u) = fun _ ↦ p * C u / deriv C u from
        funext fun t' ↦ hη_expr z hz t' u hu, deriv_const']
  have hη_eq_slice : ∀ z : ℝ, 0 < z → ∀ t, ∀ u ∈ I, η z t u = η 1 0 u := fun z hz t u hu ↦
    (hη_expr z hz t u hu).trans (hη_expr 1 zero_lt_one 0 u hu).symm
  have ha_deriv_zero : ∀ z : ℝ, 0 < z → deriv a z = 0 := fun z hz ↦ by
    have h8 := hde8 z hz 0 u₀ hu₀
    have hξ_zz : deriv (deriv ξ) z = 0 := by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz) hξ_deriv).deriv_eq, deriv_const']
    rw [hξ_zz, deriv_const u₀ E₀] at h8
    exact (mul_eq_zero.mp (by linarith : E₀ * deriv a z = 0)).resolve_left hE₀
  have ha_const : ∀ z : ℝ, 0 < z → a z = a 1 := fun z hz ↦
    eqOn_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (diff_of_contDiff_top ha_cd) ha_deriv_zero hz zero_lt_one
  have hη_u_eq : ∀ z : ℝ, 0 < z → ∀ t, ∀ u ∈ I,
      deriv (fun u' ↦ η z t u') u = 1 / 2 * p + a 1 - p := fun z hz t u hu ↦ by
    have h1 := hde1 z hz t u hu
    have h1c : η z t u * deriv C u / C u = p := by
      calc η z t u * deriv C u / C u = η z t u * (deriv C u / C u) := by ring
        _ = p := hηC_rel z hz t u hu
    rw [h1c, (hτ_lin t).1, ha_const z hz] at h1; linarith
  let q := 1 / 2 * p + a 1 - p
  obtain ⟨n, hη_aff⟩ := eqOn_affine_of_deriv_eq_const hI_open hI_conn
    (diff_of_contDiff_top (hη_u_cd 1 0)) (fun u hu ↦ hη_u_eq 1 zero_lt_one 0 u hu) hu₀
  have hη_zu_zero : ∀ z : ℝ, 0 < z → ∀ t, ∀ u ∈ I,
      deriv (fun z' ↦ deriv (fun u' ↦ η z' t u') u) z = 0 := fun z hz t u hu ↦ by
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz)
      fun z' hz' ↦ hη_u_eq z' hz' t u hu).deriv_eq, deriv_const']
  have hνξ₀ := reduced_xi_radial_const (zero_lt_one : (0 : ℝ) < 1) one_ne_zero hu₀ hR'
    (hK_ne u₀ hu₀) hξ_aff (hξ_deriv 1 zero_lt_one)
    (by rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds zero_lt_one) hξ_deriv).deriv_eq,
      deriv_const'])
    (hη_z_zero 1 zero_lt_one 0 u₀ hu₀) (hη_zu_zero 1 zero_lt_one 0 u₀ hu₀)
  obtain ⟨b₁, b₀, hB_aff, _⟩ := reduced_B_affine_of_eta_const_zt isOpen_Ioi isPreconnected_Ioi
    (zero_lt_one : (0 : ℝ) < 1) hu₀ hR' hγ hE₀
    (fun z hz t ↦ hη_t_zero z hz t u₀ hu₀) (fun z hz t ↦ hη_z_zero z hz t u₀ hu₀)
  have hC_rel : ∀ u ∈ I, (q * u + n) * (deriv C u / C u) = p := fun u hu ↦ by
    rw [← hη_aff u hu, ← hηC_rel 1 zero_lt_one 0 u hu]
  have hpow_a : 1 / 2 * p + a 1 = p + q := by dsimp only [q]; ring
  refine ⟨p, q, n, ξ₀, τ 0, b₁, b₀, hνξ₀, hC_rel, fun x hx0 hxI ↦ vec4_eq_of_coords ?_ ?_ ?_ ?_⟩
  · rw [hV0 x hx0 hxI, hξ_aff (x 0) hx0]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecZ_apply]
    change p * x 0 + ξ₀ =
      p * x 0 * 1 + (p * x 1 + τ 0) * 0 + (ξ₀ * 1 + (q * x 2 + n) * 0 +
        ((p + q) * x 3 + b₁ * x 0 + b₀) * 0)
    ring
  · rw [hV1 x hx0 hxI, (hτ_lin (x 1)).2]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecZ_apply]
    change p * x 1 + τ 0 =
      p * x 0 * 0 + (p * x 1 + τ 0) * 1 + (ξ₀ * 0 + (q * x 2 + n) * 0 +
        ((p + q) * x 3 + b₁ * x 0 + b₀) * 0)
    ring
  · rw [hV2 x hx0 hxI, hη_eq_slice (x 0) hx0 (x 1) (x 2) hxI, hη_aff (x 2) hxI]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecZ_apply]
    change q * x 2 + n =
      p * x 0 * 0 + (p * x 1 + τ 0) * 0 + (ξ₀ * 0 + (q * x 2 + n) * 1 +
        ((p + q) * x 3 + b₁ * x 0 + b₀) * 0)
    ring
  · rw [hV3 x hx0 hxI, (hτ_lin (x 1)).1, ha_const (x 0) hx0, hB_aff (x 0) hx0 (x 1)]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecZ_apply]
    change (1 / 2 * p + a 1) * x 3 + (b₁ * x 0 + b₀) =
      p * x 0 * 0 + (p * x 1 + τ 0) * 0 + (ξ₀ * 0 + (q * x 2 + n) * 0 +
        ((p + q) * x 3 + b₁ * x 0 + b₀) * 1)
    rw [hpow_a]; ring

private lemma isOpen_sp (q n : ℝ) : IsOpen {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < q * x 2 + n} :=
  (isOpen_Ioi.preimage (continuous_apply (0 : Fin 4))).inter
    (isOpen_Ioi.preimage ((continuous_const.mul (continuous_apply (2 : Fin 4))).add
      continuous_const))

private lemma shiftedPower_reduced_from_constE
    {C₀ K₀ E₀ ν γ ρ β p q n : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hγ : γ ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) {V : SmoothVecField4}
    (hdet : SolvesDetSystemOn (shiftedPowerConstitutive C₀ p q n)
      (fun u ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u) ^ 2) (fun _ ↦ E₀) ν γ ρ β
      {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < q * x 2 + n} V) :
    ∃ (c_η ξ₀ τ₀ b₁ b₀ : ℝ), ν * ξ₀ = 0 ∧
      ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < q * x 2 + n →
        V x = (c_η • vfX3 p q n + τ₀ • vfT + ξ₀ • vfZ + b₀ • vfW + b₁ • vfZW) x := by
  let I : Set ℝ := {u : ℝ | 0 < q * u + n}
  let u₀ : ℝ := (1 - n) / q
  have hu₀ : u₀ ∈ I := by
    change 0 < q * ((1 - n) / q) + n
    rw [show q * ((1 - n) / q) + n = 1 from by field_simp [hq]; ring]; exact zero_lt_one
  have hI_open : IsOpen I :=
    isOpen_Ioi.preimage ((continuous_const.mul continuous_id).add continuous_const)
  have hI_conv : Convex ℝ I := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
    change 0 < q * (a * u₁ + b * u₂) + n
    rw [show q * (a * u₁ + b * u₂) + n = a * (q * u₁ + n) + b * (q * u₂ + n) from by
      calc q * (a * u₁ + b * u₂) + n = q * (a * u₁ + b * u₂) + (a + b) * n := by rw [hab, one_mul]
        _ = _ := by ring]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, one_mul, zero_mul, zero_add]; exact hu₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu₁) (mul_nonneg hb (le_of_lt hu₂))
  have hC_diff : ∀ u ∈ I, DifferentiableAt ℝ (shiftedPowerConstitutive C₀ p q n) u :=
    fun u hu ↦ (hasDerivAt_shiftedPowerConstitutive C₀ p hq n (ne_of_gt hu)).differentiableAt
  have hC_ne : ∀ u ∈ I, shiftedPowerConstitutive C₀ p q n u ≠ 0 :=
    fun u hu ↦ mul_ne_zero hC₀ (rpow_pos_ne hu (p / q))
  have hC_rat : ∀ u ∈ I,
      deriv (shiftedPowerConstitutive C₀ p q n) u / shiftedPowerConstitutive C₀ p q n u =
        p / (q * u + n) := fun u hu ↦ by
    have hu_pos : 0 < q * u + n := hu; have hu_ne := ne_of_gt hu_pos
    rw [deriv_shiftedPowerConstitutive C₀ p hq n hu_ne, shiftedPowerConstitutive_apply]
    have hsub : (q * u + n) * (q * u + n) ^ (p / q - 1) = (q * u + n) ^ (p / q) := by
      rw [Real.rpow_sub hu_pos, Real.rpow_one]; field_simp [hu_ne]
    calc C₀ * p * (q * u + n) ^ (p / q - 1) / (C₀ * (q * u + n) ^ (p / q))
      _ = C₀ * p * ((q * u + n) * (q * u + n) ^ (p / q - 1)) /
          (C₀ * (q * u + n) ^ (p / q) * (q * u + n)) := by
            field_simp [hC₀, rpow_pos_ne hu_pos (p / q), hu_ne]
      _ = p / (q * u + n) := by rw [hsub]; field_simp [hC₀, rpow_pos_ne hu_pos (p / q), hu_ne]
  have hC'_ne : ∀ u ∈ I, deriv (shiftedPowerConstitutive C₀ p q n) u ≠ 0 := fun u hu h0 ↦ by
    have hr := hC_rat u hu; rw [h0, zero_div] at hr; exact div_ne_zero hp (ne_of_gt hu) hr.symm
  obtain ⟨p_s, q_s, n_s, ξ₀, τ₀, b₁, b₀, hνξ, hrel, hV⟩ := constE_K_sq_classification hI_open
    hI_conv.isPreconnected hC_diff hC_ne hC'_ne hu₀ hK₀ hE₀ hγ hdet
  let u₁ : ℝ := (2 - n) / q
  have hu₁ : u₁ ∈ I := by
    change 0 < q * ((2 - n) / q) + n
    rw [show q * ((2 - n) / q) + n = 2 from by field_simp [hq]; ring]; norm_num
  have h0 := hrel u₀ hu₀; have h1 := hrel u₁ hu₁
  rw [hC_rat u₀ hu₀, show q * u₀ + n = 1 from by dsimp only [u₀]; field_simp [hq]; ring] at h0
  rw [hC_rat u₁ hu₁, show q * u₁ + n = 2 from by dsimp only [u₁]; field_simp [hq]; ring] at h1
  have hdiff : q_s * (u₁ - u₀) * p = p_s := by linarith
  have hu_diff : u₁ - u₀ = 1 / q := by dsimp only [u₁, u₀]; field_simp [hq]; ring
  rw [hu_diff] at hdiff
  let c_η := p_s / p
  have hqs_eq : q_s = c_η * q := by
    dsimp only [c_η]; have h1' : q_s * (1 / q) * p = p_s := hdiff
    field_simp [hp, hq] at h1' ⊢; linarith
  have hns_eq : n_s = c_η * n := by
    have hn0 : (q_s * u₀ + n_s) * p = p_s := by simpa using h0
    rw [hqs_eq, show c_η * q * u₀ + n_s = c_η * (1 - n) + n_s from by
      dsimp only [u₀]; field_simp [hq]] at hn0
    have hn1 : (c_η * (1 - n) + n_s) * p = c_η * p := by
      dsimp only [c_η] at hn0 ⊢; field_simp [hp] at hn0 ⊢; exact hn0
    linarith [mul_right_cancel₀ hp hn1]
  have hps_eq : p_s = c_η * p := by dsimp only [c_η]; field_simp [hp]
  refine ⟨c_η, ξ₀, τ₀, b₁, b₀, hνξ, fun x hx0 hx2 ↦ ?_⟩
  rw [hV x hx0 hx2]
  refine vec4_eq_of_coords ?_ ?_ ?_ ?_ <;>
    (simp [vecZ_apply, vecX3_apply, vecT_apply, vecW_apply, vecZW_apply, hps_eq, hqs_eq, hns_eq];
      ring)

/-- Bidirectional Case 3 (`ν ≠ 0`, Eq. (67)): on
`Ω_sp := {x | 0 < x 0 ∧ 0 < q * x 2 + n}`, `V : SmoothVecField4` satisfies `SolvesDetSystemOn`
for `C = C₀ (q u + n)^{p/q}`, `K = K₀ C(u)²`, `E = E₀` (`C₀, K₀, E₀, γ, p, q, ν ≠ 0`) iff
`V` agrees on `Ω_sp` with some `W ∈ algG13 p q n`. -/
theorem shiftedPower_solvesDetSystemOn_nu_nonzero_iff
    {C₀ K₀ E₀ ν γ ρ β p q n : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hγ : γ ≠ 0) (hν : ν ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (V : SmoothVecField4) :
    SolvesDetSystemOn (shiftedPowerConstitutive C₀ p q n)
      (fun u ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u) ^ 2) (fun _ ↦ E₀) ν γ ρ β
      {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < q * x 2 + n} V ↔
    ∃ W ∈ algG13 p q n, ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < q * x 2 + n → V x = W x := by
  constructor
  · intro hdet
    obtain ⟨c_η, ξ₀, τ₀, b₁, b₀, hνξ, hV⟩ :=
      shiftedPower_reduced_from_constE hC₀ hK₀ hE₀ hγ hp hq hdet
    have hξ0 : ξ₀ = 0 := (mul_eq_zero.mp hνξ).resolve_left hν
    refine ⟨c_η • vfX3 p q n + τ₀ • vfT + b₀ • vfW + b₁ • vfZW,
      (mem_lieSpan_iff_span (by ext; simp; tauto) (closed_G1_3 p q n) _).mpr
        ⟨![c_η, τ₀, b₀, b₁], by simp [Fin.sum_univ_four]⟩, fun x hx0 hx2 ↦ ?_⟩
    rw [hV x hx0 hx2, hξ0, zero_smul, add_zero]
  · rintro ⟨W, hW, hVW⟩
    refine (solvesDetSystemOn_congr (isOpen_sp q n) (fun x hx ↦ hVW x hx.1 hx.2)).mpr ?_
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) (closed_G1_3 p q n)
      (fun i ↦ by fin_cases i <;> intro z t u w ⟨hz, hu⟩ <;>
        first | exact vecX3_solvesDeterminingEqs C₀ K₀ E₀ ν γ ρ β p q n z t u w hC₀ hq hz.ne' hu
              | exact vecT_solvesDeterminingEqs _ _ _ ν γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs _ _ _ ν γ ρ β z t u w
              | exact vecZW_solvesDeterminingEqs _ _ E₀ ν γ ρ β z t u w) hW

/-- Bidirectional planar Case 3 (`ν = 0`, Eq. (68)): on
`Ω_sp := {x | 0 < x 0 ∧ 0 < q * x 2 + n}`, `V : SmoothVecField4` satisfies `SolvesDetSystemOn`
for `ν = 0`, `C = C₀ (q u + n)^{p/q}`, `K = K₀ C(u)²`, `E = E₀` (`C₀, K₀, E₀, γ, p, q ≠ 0`)
iff `V` agrees on `Ω_sp` with some `W ∈ algG23 p q n`. -/
theorem shiftedPower_solvesDetSystemOn_nu_zero_iff
    {C₀ K₀ E₀ γ ρ β p q n : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0)
    (hγ : γ ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (V : SmoothVecField4) :
    SolvesDetSystemOn (shiftedPowerConstitutive C₀ p q n)
      (fun u ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u) ^ 2) (fun _ ↦ E₀) 0 γ ρ β
      {x : Fin 4 → ℝ | 0 < x 0 ∧ 0 < q * x 2 + n} V ↔
    ∃ W ∈ algG23 p q n, ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < q * x 2 + n → V x = W x := by
  constructor
  · intro hdet
    obtain ⟨c_η, ξ₀, τ₀, b₁, b₀, _, hV⟩ :=
      shiftedPower_reduced_from_constE hC₀ hK₀ hE₀ hγ hp hq hdet
    exact ⟨c_η • vfX3 p q n + τ₀ • vfT + ξ₀ • vfZ + b₀ • vfW + b₁ • vfZW,
      (mem_lieSpan_iff_span (by ext; simp; tauto) (closed_G2_3 p q n) _).mpr
        ⟨![c_η, τ₀, ξ₀, b₀, b₁], by simp [Fin.sum_univ_five]⟩, hV⟩
  · rintro ⟨W, hW, hVW⟩
    refine (solvesDetSystemOn_congr (isOpen_sp q n) (fun x hx ↦ hVW x hx.1 hx.2)).mpr ?_
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) (closed_G2_3 p q n)
      (fun i ↦ by fin_cases i <;> intro z t u w ⟨hz, hu⟩ <;>
        first | exact vecX3_solvesDeterminingEqs C₀ K₀ E₀ 0 γ ρ β p q n z t u w hC₀ hq hz.ne' hu
              | exact vecT_solvesDeterminingEqs _ _ _ 0 γ ρ β z t u w
              | exact vecZ_solvesDeterminingEqs_nu_zero _ _ _ γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs _ _ _ 0 γ ρ β z t u w
              | exact vecZW_solvesDeterminingEqs _ _ E₀ 0 γ ρ β z t u w) hW

end ConstantElasticityAndShiftedPower

end Papers.arxiv_2607_02534
