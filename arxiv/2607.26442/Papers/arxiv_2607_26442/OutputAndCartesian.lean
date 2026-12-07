module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velimir Todorovski, Kwang Hak Kim,
   Alessandro Astolfi, Miroslav Krstic, "Global Exponential Stabilization of the Kinematic
   Bicycle Model of a Car in Polar Coordinates", arXiv:2607.26442 (v2),
   https://arxiv.org/abs/2607.26442. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26442.OutputBounds

/-!
# Cartesian Exponential Attractivity and Parallel Parking Benchmarks

Formalizes Sections 4.3 and 5 of *Global Exponential Stabilization of the Kinematic Bicycle Model
of a Car in Polar Coordinates* (`arXiv:2607.26442v2`):

1. **Corollary 1 & Remark 3 (`cartesian_exp_attractivity`)**: almost global uniform exponential
   attractivity and global uniform Lagrange stability (part of GULAS) in Cartesian coordinates on
   `{(x₀, y₀, θ₀, v₀) | x₀^2 + y₀^2 > 0}` with initial scale `X₀` and constant `C₀(k₁, k₂)`.
2. **Section 5**: exponential attraction of the velocity toward the positive manifold
   `v = k₁ N(k₂ δ) ρ` at rate `2λ` and parallel-parking benchmark instantiations (`L = 4.5`,
   forward and reverse maneuvers from `(0, ±1, 0, v₀)`).

## Main declarations

- `Papers.arxiv_2607_26442.cartesianInitialScale`,
  `Papers.arxiv_2607_26442.cartesianStateNorm`,
  `Papers.arxiv_2607_26442.cartesianScaleFactor`,
  `Papers.arxiv_2607_26442.cartesianOutputConst`: initial scale `X₀`, Cartesian $\ell^1$ norm,
  scale factor `c₄(k₁, k₂)`, and explicit Corollary 1 constant `C₀(k₁, k₂)`.
- `Papers.arxiv_2607_26442.cartesianStateNorm_polarToCartesian_le`,
  `Papers.arxiv_2607_26442.polarStateNorm_initial_le_cartesianInitialScale`: Remark 3 comparison
  bounds.
- `Papers.arxiv_2607_26442.cartesian_exp_attractivity_explicit`,
  `Papers.arxiv_2607_26442.cartesian_exp_attractivity`,
  `Papers.arxiv_2607_26442.cartesian_exp_attractivity_of_slitPlane`,
  `Papers.arxiv_2607_26442.cartesian_global_lagrange_and_attractivity`: Corollary 1 and Remark 3.
- `Papers.arxiv_2607_26442.velocity_attracted_to_positive_manifold`,
  `Papers.arxiv_2607_26442.parallelParkingForwardSpec`,
  `Papers.arxiv_2607_26442.parallelParkingReverseSpec`: Section 5 manifold attraction and
  parallel-parking benchmarks.

## Source correspondence

- Source: `CDC_Bicycle_Version2.tex` (`arXiv:2607.26442v2`),
  Sections 4.3 and 5:
  - , , Remark 3:
    `cartesian_exp_attractivity_explicit`, `cartesian_exp_attractivity`,
    `cartesian_exp_attractivity_of_slitPlane`, `cartesian_global_lagrange_and_attractivity`.
  - Section 5 (`fig:cartesian_pp_trajectories`, `fig:v_theta_trajectories`, `fig:inputs`):
    `velocity_attracted_to_positive_manifold`, `parallelParkingForwardSpec`,
    `parallelParkingReverseSpec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26442

open Filter Metric Set Topology

/-! ### Corollary 1 and Remark 3: Attractivity sans Stability in Cartesian Coordinates -/

section Corollary1AndRemark3

/-- Initial Cartesian scale `X₀ = (x₀^2 + y₀^2 + |θ₀| + |v₀| + 1) / √(x₀^2 + y₀^2)`. -/
noncomputable def cartesianInitialScale (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2.1 ^ 2 + |p.2.2.1| + |p.2.2.2| + 1) / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)

/-- Definitional unfolding of `cartesianInitialScale`. -/
theorem cartesianInitialScale_def (p : ℝ × ℝ × ℝ × ℝ) :
    cartesianInitialScale p =
      (p.1 ^ 2 + p.2.1 ^ 2 + |p.2.2.1| + |p.2.2.2| + 1) / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) := rfl

/-- Cartesian $\ell^1$ state norm `|x| + |y| + |θ| + |v|`. -/
def cartesianStateNorm (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  |p.1| + |p.2.1| + |p.2.2.1| + |p.2.2.2|

/-- Definitional unfolding of `cartesianStateNorm`. -/
theorem cartesianStateNorm_def (p : ℝ × ℝ × ℝ × ℝ) :
    cartesianStateNorm p = |p.1| + |p.2.1| + |p.2.2.1| + |p.2.2.2| := rfl

/-- Evaluation of `cartesianStateNorm` on explicit coordinates. -/
@[simp]
theorem cartesianStateNorm_apply (x y θ v : ℝ) :
    cartesianStateNorm (x, y, θ, v) = |x| + |y| + |θ| + |v| := rfl

/-- Explicit initial scale comparison factor `c₄(k₁, k₂) = 3 + 9π/2 + k₁ (1 + 2π k₂) / 2`
of Remark 3. -/
noncomputable def cartesianScaleFactor (k₁ k₂ : ℝ) : ℝ :=
  3 + 9 * Real.pi / 2 + k₁ * (1 + 2 * Real.pi * k₂) / 2

/-- Definitional unfolding of `cartesianScaleFactor`. -/
theorem cartesianScaleFactor_def (k₁ k₂ : ℝ) :
    cartesianScaleFactor k₁ k₂ = 3 + 9 * Real.pi / 2 + k₁ * (1 + 2 * Real.pi * k₂) / 2 := rfl

/-- Explicit Corollary 1 constant `C₀(k₁, k₂) = √2 * C(k₁, k₂) * c₄(k₁, k₂)^3` depending only on
`k₁, k₂`. -/
noncomputable def cartesianOutputConst (k₁ k₂ : ℝ) : ℝ :=
  Real.sqrt 2 * polarOutputConst k₁ k₂ * cartesianScaleFactor k₁ k₂ ^ 3

/-- Definitional unfolding of `cartesianOutputConst`. -/
theorem cartesianOutputConst_def (k₁ k₂ : ℝ) :
    cartesianOutputConst k₁ k₂ =
      Real.sqrt 2 * polarOutputConst k₁ k₂ * cartesianScaleFactor k₁ k₂ ^ 3 := rfl

private lemma cartesianScaleFactor_gt_two {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    2 < cartesianScaleFactor k₁ k₂ := by
  rw [cartesianScaleFactor_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkterm : 0 ≤ k₁ * (1 + 2 * Real.pi * k₂) / 2 := by positivity
  linarith

/-- Positivity of `cartesianOutputConst` whenever `0 < k₁` and `1 < k₂`. -/
theorem cartesianOutputConst_pos {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) :
    0 < cartesianOutputConst k₁ k₂ := by
  rw [cartesianOutputConst_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (polarOutputConst_pos k₂ hk₁))
    (pow_pos (by linarith [cartesianScaleFactor_gt_two hk₁.le (by linarith)]) 3)

/-- Remark 3 Cartesian-to-polar norm comparison:
`|x| + |y| + |θ| + |v| ≤ √2 * |(ρ, δ, γ, v)|_{\mathcal{S}}`. -/
theorem cartesianStateNorm_polarToCartesian_le {q : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ q.1) :
    cartesianStateNorm (polarToCartesian q) ≤ Real.sqrt 2 * polarStateNorm q := by
  rcases q with ⟨ρ, δ, γ, v⟩
  dsimp only at hρ
  rw [polarToCartesian_apply, cartesianStateNorm_apply, polarStateNorm_apply]
  have hcs : |Real.cos δ| + |Real.sin δ| ≤ Real.sqrt 2 := by
    have hsq : (|Real.cos δ| + |Real.sin δ|) ^ 2 ≤ 2 := by
      have h1 : 0 ≤ (|Real.cos δ| - |Real.sin δ|) ^ 2 := sq_nonneg _
      have hcs2 := Real.cos_sq_add_sin_sq δ
      have hc2 : |Real.cos δ| ^ 2 = Real.cos δ ^ 2 := sq_abs _
      have hs2 : |Real.sin δ| ^ 2 = Real.sin δ ^ 2 := sq_abs _
      nlinarith
    calc |Real.cos δ| + |Real.sin δ|
        = Real.sqrt ((|Real.cos δ| + |Real.sin δ|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq
  have hxy : |-ρ * Real.cos δ| + |-ρ * Real.sin δ| ≤ Real.sqrt 2 * ρ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hρ]
    calc ρ * |Real.cos δ| + ρ * |Real.sin δ|
        = ρ * (|Real.cos δ| + |Real.sin δ|) := by ring
      _ ≤ ρ * Real.sqrt 2 := mul_le_mul_of_nonneg_left hcs hρ
      _ = Real.sqrt 2 * ρ := mul_comm _ _
  have hsqrt1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hθ : |δ - γ| ≤ Real.sqrt 2 * (|δ| + |γ|) := by
    calc |δ - γ| ≤ |δ| + |γ| := abs_sub _ _
      _ = 1 * (|δ| + |γ|) := (one_mul _).symm
      _ ≤ Real.sqrt 2 * (|δ| + |γ|) := mul_le_mul_of_nonneg_right hsqrt1 (by positivity)
  have hv : |v| ≤ Real.sqrt 2 * |v| := by
    simpa using mul_le_mul_of_nonneg_right hsqrt1 (abs_nonneg v)
  linarith

private lemma cartesianInitialScale_components {p : ℝ × ℝ × ℝ × ℝ}
    (hp : 0 < p.1 ^ 2 + p.2.1 ^ 2) :
    let ρ₀ := Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)
    let X₀ := cartesianInitialScale p
    2 ≤ X₀ ∧ ρ₀ ≤ X₀ ∧ 1 / ρ₀ ≤ X₀ ∧ |p.2.2.1| / ρ₀ ≤ X₀ ∧ |p.2.2.2| / ρ₀ ≤ X₀ := by
  intro ρ₀ X₀
  have hρ₀ : 0 < ρ₀ := Real.sqrt_pos.mpr hp
  have hsq : p.1 ^ 2 + p.2.1 ^ 2 = ρ₀ ^ 2 := (Real.sq_sqrt hp.le).symm
  have hX₀ : X₀ = ρ₀ + (|p.2.2.1| + |p.2.2.2| + 1) / ρ₀ := by
    dsimp [X₀, cartesianInitialScale]
    rw [show Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) = ρ₀ from rfl, hsq]
    field_simp [hρ₀.ne']
    ring
  have hamgm : 2 ≤ ρ₀ + 1 / ρ₀ := by
    rw [← sub_nonneg]
    have heq : ρ₀ + 1 / ρ₀ - 2 = (ρ₀ - 1) ^ 2 / ρ₀ := by
      field_simp [hρ₀.ne']
      ring
    rw [heq]
    positivity
  have h1 : 1 / ρ₀ ≤ (|p.2.2.1| + |p.2.2.2| + 1) / ρ₀ :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg p.2.2.1, abs_nonneg p.2.2.2]) hρ₀.le
  have h2 : |p.2.2.1| / ρ₀ ≤ (|p.2.2.1| + |p.2.2.2| + 1) / ρ₀ :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg p.2.2.2]) hρ₀.le
  have h3 : |p.2.2.2| / ρ₀ ≤ (|p.2.2.1| + |p.2.2.2| + 1) / ρ₀ :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg p.2.2.1]) hρ₀.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hX₀]
  · linarith
  · linarith [show 0 ≤ (|p.2.2.1| + |p.2.2.2| + 1) / ρ₀ by positivity]
  · linarith
  · linarith
  · linarith

/-- Remark 3 normalized initial bound:
`|polarToNormalized k₁ k₂ (cartesianToPolar p₀)|_{\mathcal{S}} ≤ c₄(k₁, k₂) * X₀`. -/
theorem polarStateNorm_initial_le_cartesianInitialScale {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {p₀ : ℝ × ℝ × ℝ × ℝ} (hp₀ : 0 < p₀.1 ^ 2 + p₀.2.1 ^ 2) :
    polarStateNorm (polarToNormalized k₁ k₂ (cartesianToPolar p₀)) ≤
      cartesianScaleFactor k₁ k₂ * cartesianInitialScale p₀ := by
  obtain ⟨hX2, hρX, hinvX, hθX, hvX⟩ := cartesianInitialScale_components hp₀
  have hpol := cartesianToPolar_mem_polarStateSpace hp₀
  set q₀ := cartesianToPolar p₀
  set ρ₀ := q₀.1
  set δ₀ := q₀.2.1
  set γ₀ := q₀.2.2.1
  set v₀ := q₀.2.2.2
  have hρ₀_eq : ρ₀ = Real.sqrt (p₀.1 ^ 2 + p₀.2.1 ^ 2) := rfl
  have hρ₀ : 0 < ρ₀ := hpol.1
  have hδ₀_pos : 0 < δ₀ := hpol.2.1
  have hδ₀_le : δ₀ ≤ 2 * Real.pi := hpol.2.2
  have hδ₀_abs : |δ₀| ≤ 2 * Real.pi := by rwa [abs_of_nonneg hδ₀_pos.le]
  have hγ₀_eq : γ₀ = δ₀ - p₀.2.2.1 := rfl
  have hv₀_eq : v₀ = p₀.2.2.2 := rfl
  have h1 : |(polarToNormalized k₁ k₂ q₀).2.1| ≤ 2 * Real.pi * cartesianInitialScale p₀ := by
    change |δ₀ / ρ₀| ≤ _
    rw [abs_div, abs_of_nonneg hρ₀.le, abs_of_nonneg hδ₀_pos.le]
    calc δ₀ / ρ₀ = δ₀ * (1 / ρ₀) := by ring
      _ ≤ (2 * Real.pi) * cartesianInitialScale p₀ :=
          mul_le_mul hδ₀_le hinvX (by positivity) (by positivity)
  have h2 : |(polarToNormalized k₁ k₂ q₀).2.2.1| ≤
      (5 * Real.pi / 2 + 1) * cartesianInitialScale p₀ := by
    change |(γ₀ + Real.arctan (k₂ * δ₀)) / ρ₀| ≤ _
    rw [abs_div, abs_of_nonneg hρ₀.le, hγ₀_eq]
    have harct : |Real.arctan (k₂ * δ₀)| ≤ Real.pi / 2 := by
      have hlt1 := Real.neg_pi_div_two_lt_arctan (k₂ * δ₀)
      have hlt2 := Real.arctan_lt_pi_div_two (k₂ * δ₀)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnum : |δ₀ - p₀.2.2.1 + Real.arctan (k₂ * δ₀)| ≤
        5 * Real.pi / 2 + |p₀.2.2.1| := by
      have ha1 := abs_add_le (δ₀ - p₀.2.2.1) (Real.arctan (k₂ * δ₀))
      have ha2 := abs_sub δ₀ p₀.2.2.1
      linarith
    calc |δ₀ - p₀.2.2.1 + Real.arctan (k₂ * δ₀)| / ρ₀
        ≤ (5 * Real.pi / 2 + |p₀.2.2.1|) / ρ₀ :=
          div_le_div_of_nonneg_right hnum hρ₀.le
      _ = 5 * Real.pi / 2 * (1 / ρ₀) + |p₀.2.2.1| / ρ₀ := by ring
      _ ≤ 5 * Real.pi / 2 * cartesianInitialScale p₀ + cartesianInitialScale p₀ := by
          have := mul_le_mul_of_nonneg_left hinvX (by positivity : 0 ≤ 5 * Real.pi / 2)
          rw [← hρ₀_eq] at this hθX
          linarith
      _ = (5 * Real.pi / 2 + 1) * cartesianInitialScale p₀ := by ring
  have h3 : |(polarToNormalized k₁ k₂ q₀).2.2.2| ≤
      (1 + k₁ * (1 + 2 * Real.pi * k₂) / 2) * cartesianInitialScale p₀ := by
    change |v₀ / ρ₀ - k₁ * normFactor (k₂ * δ₀)| ≤ _
    have hN : normFactor (k₂ * δ₀) ≤ 1 + 2 * Real.pi * k₂ := by
      calc normFactor (k₂ * δ₀) ≤ 1 + |k₂ * δ₀| := normFactor_le_one_add_abs _
        _ = 1 + k₂ * |δ₀| := by rw [abs_mul, abs_of_nonneg hk₂]
        _ ≤ 1 + k₂ * (2 * Real.pi) := by nlinarith
        _ = 1 + 2 * Real.pi * k₂ := by ring
    have hdiv : |v₀ / ρ₀| ≤ cartesianInitialScale p₀ := by
      rw [abs_div, abs_of_nonneg hρ₀.le, hv₀_eq, hρ₀_eq]
      exact hvX
    have hone : 1 ≤ cartesianInitialScale p₀ / 2 := by linarith
    calc |v₀ / ρ₀ - k₁ * normFactor (k₂ * δ₀)|
        ≤ |v₀ / ρ₀| + |k₁ * normFactor (k₂ * δ₀)| := abs_sub _ _
      _ = |v₀ / ρ₀| + k₁ * normFactor (k₂ * δ₀) := by
          rw [abs_of_nonneg (mul_nonneg hk₁ (normFactor_pos _).le)]
      _ ≤ cartesianInitialScale p₀ +
            k₁ * (1 + 2 * Real.pi * k₂) * (cartesianInitialScale p₀ / 2) := by
          nlinarith [mul_nonneg hk₁ (by positivity : 0 ≤ 1 + 2 * Real.pi * k₂)]
      _ = (1 + k₁ * (1 + 2 * Real.pi * k₂) / 2) * cartesianInitialScale p₀ := by ring
  rw [polarStateNorm_def]
  change ρ₀ + |(polarToNormalized k₁ k₂ q₀).2.1| + |(polarToNormalized k₁ k₂ q₀).2.2.1| +
      |(polarToNormalized k₁ k₂ q₀).2.2.2| ≤ _
  have hρ_bound : ρ₀ ≤ cartesianInitialScale p₀ := hρX
  have hcoeff : 1 + 2 * Real.pi + (5 * Real.pi / 2 + 1) +
      (1 + k₁ * (1 + 2 * Real.pi * k₂) / 2) ≤ cartesianScaleFactor k₁ k₂ := by
    rw [cartesianScaleFactor_def]
    linarith [Real.pi_pos]
  calc ρ₀ + |(polarToNormalized k₁ k₂ q₀).2.1| + |(polarToNormalized k₁ k₂ q₀).2.2.1| +
        |(polarToNormalized k₁ k₂ q₀).2.2.2|
      ≤ cartesianInitialScale p₀ + 2 * Real.pi * cartesianInitialScale p₀ +
          (5 * Real.pi / 2 + 1) * cartesianInitialScale p₀ +
          (1 + k₁ * (1 + 2 * Real.pi * k₂) / 2) * cartesianInitialScale p₀ := by linarith
    _ = (1 + 2 * Real.pi + (5 * Real.pi / 2 + 1) +
          (1 + k₁ * (1 + 2 * Real.pi * k₂) / 2)) * cartesianInitialScale p₀ := by ring
    _ ≤ cartesianScaleFactor k₁ k₂ * cartesianInitialScale p₀ := by
          have hX0_nonneg : 0 ≤ cartesianInitialScale p₀ := by linarith
          exact mul_le_mul_of_nonneg_right hcoeff hX0_nonneg

/-- Explicit Corollary 1 exponential attractivity estimate in Cartesian coordinates: starting from
any `p₀ = (x₀, y₀, θ₀, v₀)` with `x₀^2 + y₀^2 > 0`, the polar closed-loop trajectory lifted back
via `p t = polarToCartesian (q t)` solves the Cartesian closed-loop bicycle ODE `(1)` and satisfies
`|x(t)| + |y(t)| + |θ(t)| + |v(t)| ≤ C₀(k₁, k₂) (1 + |X₀|^2) |X₀| e^{-λ(t - t₀)}` for all
`t ≥ t₀`. -/
theorem cartesian_exp_attractivity_explicit {L k₁ k₂ k₃ k₄ : ℝ}
    (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (t₀ : ℝ) {p₀ : ℝ × ℝ × ℝ × ℝ} (hp₀ : 0 < p₀.1 ^ 2 + p₀.2.1 ^ 2) :
    ∃ q p : ℝ → ℝ × ℝ × ℝ × ℝ,
      IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
        polarStateSpace t₀ (cartesianToPolar p₀) q ∧
      (∀ t, p t = polarToCartesian (q t)) ∧
      IsForwardODESolFrom (fun t ↦
          let Θ := polarToNormalized k₁ k₂ (q t)
          cartesianBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ)
            (closedLoopSteering L k₁ k₂ k₃ Θ))
        Set.univ t₀ p₀ p ∧
      ∀ t ≥ t₀,
        cartesianStateNorm (p t) ≤
          cartesianOutputConst k₁ k₂ *
            (1 + |cartesianInitialScale p₀| ^ 2) * |cartesianInitialScale p₀| *
            Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := by
  let q₀ := cartesianToPolar p₀
  have hq₀ : q₀ ∈ polarStateSpace := (cartesianToPolar_mem_polarStateSpace hp₀).1
  obtain ⟨q, hq, _⟩ := existsUnique_polarClosedLoop_sol hL.ne' hk₁ hk₂.le hk₃.le hk₄.le t₀ hq₀
  let p : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ polarToCartesian (q t)
  have hq_open : IsForwardODESolFrom (fun t ↦
      polarBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ (polarToNormalized k₁ k₂ (q t)))
        (closedLoopSteering L k₁ k₂ k₃ (polarToNormalized k₁ k₂ (q t))))
      polarStateSpace t₀ q₀ q := by
    refine ⟨hq.1, hq.2.1, fun t ht ↦ ?_⟩
    simpa only [polarClosedLoopField_def] using hq.2.2 t ht
  have hp_ode_raw := isForwardODESolFrom_cartesian_of_polar hq_open
  have hp_ode : IsForwardODESolFrom (fun t ↦
      let Θ := polarToNormalized k₁ k₂ (q t)
      cartesianBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ)
        (closedLoopSteering L k₁ k₂ k₃ Θ))
      Set.univ t₀ p₀ p := by
    refine ⟨?_, hp_ode_raw.2.1, hp_ode_raw.2.2⟩
    simpa [p, q₀, polarToCartesian_cartesianToPolar hp₀] using hp_ode_raw.1
  refine ⟨q, p, hq, fun _ ↦ rfl, hp_ode, fun t ht ↦ ?_⟩
  have hpol := (polar_output_exp_stability_explicit hL hk₁ hk₂ hk₃ hk₄ hq₀ hq t ht).1
  have hcart := cartesianStateNorm_polarToCartesian_le (q := q t) (hq.2.1 t ht).le
  have hnorm0 : polarStateNorm (polarToNormalized k₁ k₂ q₀) ≤
      cartesianScaleFactor k₁ k₂ * cartesianInitialScale p₀ :=
    polarStateNorm_initial_le_cartesianInitialScale hk₁.le (by linarith) hp₀
  have hc4 := cartesianScaleFactor_gt_two hk₁.le (by linarith : 0 ≤ k₂)
  set X₀ := cartesianInitialScale p₀
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (by norm_num) (cartesianInitialScale_components hp₀).1
  have hX₀_abs : |X₀| = X₀ := abs_of_pos hX₀_pos
  have hc4_one : (1 : ℝ) ≤ cartesianScaleFactor k₁ k₂ ^ 2 := by nlinarith
  have h1X : 1 + polarStateNorm (polarToNormalized k₁ k₂ q₀) ^ 2 ≤
      cartesianScaleFactor k₁ k₂ ^ 2 * (1 + X₀ ^ 2) := by
    have hp2 := pow_le_pow_left₀
      (polarStateNorm_nonneg (polarToNormalized_mem_polarStateSpace.mpr hq₀).le) hnorm0 2
    rw [mul_pow] at hp2
    linarith
  have hCpos : 0 < polarOutputConst k₁ k₂ := polarOutputConst_pos k₂ hk₁
  have hexp_pos : 0 < Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := Real.exp_pos _
  have hstep1 : polarStateNorm (q t) ≤
      polarOutputConst k₁ k₂ * cartesianScaleFactor k₁ k₂ ^ 3 * (1 + X₀ ^ 2) * X₀ *
        Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := by
    have hprod := mul_le_mul h1X hnorm0
      (polarStateNorm_nonneg (polarToNormalized_mem_polarStateSpace.mpr hq₀).le) (by positivity)
    calc polarStateNorm (q t)
        ≤ polarOutputConst k₁ k₂ * (1 + polarStateNorm (polarToNormalized k₁ k₂ q₀) ^ 2) *
            polarStateNorm (polarToNormalized k₁ k₂ q₀) *
            Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := hpol
      _ ≤ polarOutputConst k₁ k₂ *
            (cartesianScaleFactor k₁ k₂ ^ 2 * (1 + X₀ ^ 2) *
              (cartesianScaleFactor k₁ k₂ * X₀)) *
            Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := by
          have hA := mul_le_mul_of_nonneg_left hprod hCpos.le
          have hB : polarOutputConst k₁ k₂ *
              (1 + polarStateNorm (polarToNormalized k₁ k₂ q₀) ^ 2) *
              polarStateNorm (polarToNormalized k₁ k₂ q₀) =
              polarOutputConst k₁ k₂ *
                ((1 + polarStateNorm (polarToNormalized k₁ k₂ q₀) ^ 2) *
                  polarStateNorm (polarToNormalized k₁ k₂ q₀)) := by ring
          rw [hB]
          exact mul_le_mul_of_nonneg_right hA hexp_pos.le
      _ = polarOutputConst k₁ k₂ * cartesianScaleFactor k₁ k₂ ^ 3 * (1 + X₀ ^ 2) * X₀ *
            Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := by ring
  calc cartesianStateNorm (p t)
      ≤ Real.sqrt 2 * polarStateNorm (q t) := hcart
    _ ≤ Real.sqrt 2 * (polarOutputConst k₁ k₂ * cartesianScaleFactor k₁ k₂ ^ 3 *
          (1 + X₀ ^ 2) * X₀ * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀))) :=
        mul_le_mul_of_nonneg_left hstep1 (Real.sqrt_nonneg _)
    _ = cartesianOutputConst k₁ k₂ * (1 + |X₀| ^ 2) * |X₀| *
          Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := by
        rw [cartesianOutputConst_def, hX₀_abs]
        ring

/-- Corollary 1 (`eq:corollary`): for `L > 0`, `k₁, k₃, k₄ > 0`, `k₂ > 1`, there exist `C₀ > 0`
(explicitly `cartesianOutputConst k₁ k₂`, depending only on `k₁, k₂`) and `λ > 0` such that
every initial condition `(x₀, y₀, θ₀, v₀)` with `x₀^2 + y₀^2 > 0` generates a closed-loop Cartesian
trajectory satisfying `(44)`. -/
theorem cartesian_exp_attractivity {L k₁ k₂ k₃ k₄ : ℝ}
    (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    ∃ C₀ > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ t₀ : ℝ, ∀ p₀ : ℝ × ℝ × ℝ × ℝ,
      0 < p₀.1 ^ 2 + p₀.2.1 ^ 2 →
      ∃ q p : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
          polarStateSpace t₀ (cartesianToPolar p₀) q ∧
        (∀ t, p t = polarToCartesian (q t)) ∧
        IsForwardODESolFrom (fun t ↦
            let Θ := polarToNormalized k₁ k₂ (q t)
            cartesianBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ)
              (closedLoopSteering L k₁ k₂ k₃ Θ))
          Set.univ t₀ p₀ p ∧
        ∀ t ≥ t₀,
          cartesianStateNorm (p t) ≤
            C₀ * (1 + |cartesianInitialScale p₀| ^ 2) * |cartesianInitialScale p₀| *
              Real.exp (-lam * (t - t₀)) :=
  ⟨cartesianOutputConst k₁ k₂, cartesianOutputConst_pos hk₁ hk₂,
    decayRate k₁ k₂ k₃ k₄, decayRate_pos hk₁ hk₂ hk₃ hk₄, fun t₀ _ hp₀ ↦
    cartesian_exp_attractivity_explicit hL hk₁ hk₂ hk₃ hk₄ t₀ hp₀⟩

/-- Slit-plane Corollary 1: any forward Cartesian solution remaining in `ℂ \ (-∞, 0]` under the
Cartesian closed-loop feedback lifts directly to `polarStateSpace` and satisfies `(44)`. -/
theorem cartesian_exp_attractivity_of_slitPlane {L k₁ k₂ k₃ k₄ : ℝ}
    (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    {t₀ : ℝ} {p₀ : ℝ × ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hp : IsForwardODESolFrom (fun t ↦
        let Θ := polarToNormalized k₁ k₂ (cartesianToPolar (p t))
        cartesianBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ)
          (closedLoopSteering L k₁ k₂ k₃ Θ))
      Set.univ t₀ p₀ p)
    (hslit : ∀ t ∈ Set.Ici t₀, ((p t).1 : ℂ) + ((p t).2.1 : ℂ) * Complex.I ∈ Complex.slitPlane) :
    ∀ t ≥ t₀,
      cartesianStateNorm (p t) ≤
        cartesianOutputConst k₁ k₂ *
          (1 + |cartesianInitialScale p₀| ^ 2) * |cartesianInitialScale p₀| *
          Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := by
  have hp₀_ne : ((p₀.1 : ℂ) + (p₀.2.1 : ℂ) * Complex.I) ≠ 0 := by
    rw [← hp.1]
    exact Complex.slitPlane_ne_zero (hslit t₀ (Set.mem_Ici.mpr le_rfl))
  have hp₀ : 0 < p₀.1 ^ 2 + p₀.2.1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0 : p₀.1 = 0 := by nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2.1]
    have hy0 : p₀.2.1 = 0 := by nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2.1]
    exact hp₀_ne (by simp [hx0, hy0])
  have hpol_lift := isForwardODESolFrom_polar_of_cartesian_slitPlane hp hslit
  have hpol : IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ (cartesianToPolar p₀) (fun t ↦ cartesianToPolar (p t)) :=
    ⟨hpol_lift.1, hpol_lift.2.1, fun t ht ↦ hpol_lift.2.2 t ht⟩
  obtain ⟨q, p', hq, hp'_eq, _, hbound⟩ :=
    cartesian_exp_attractivity_explicit hL hk₁ hk₂ hk₃ hk₄ t₀ hp₀
  obtain ⟨q_u, _, huniq⟩ := existsUnique_polarClosedLoop_sol hL.ne' hk₁ hk₂.le hk₃.le hk₄.le
    t₀ (cartesianToPolar_mem_polarStateSpace hp₀).1
  intro t ht
  have heq1 : cartesianToPolar (p t) = q_u t := huniq (fun u ↦ cartesianToPolar (p u)) hpol ht
  have heq2 : q t = q_u t := huniq q hq ht
  have hne_t : ((p t).1 : ℂ) + ((p t).2.1 : ℂ) * Complex.I ≠ 0 :=
    Complex.slitPlane_ne_zero (hslit t ht)
  have hpos_t : 0 < (p t).1 ^ 2 + (p t).2.1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0 : (p t).1 = 0 := by nlinarith [sq_nonneg (p t).1, sq_nonneg (p t).2.1]
    have hy0 : (p t).2.1 = 0 := by nlinarith [sq_nonneg (p t).1, sq_nonneg (p t).2.1]
    exact hne_t (by simp [hx0, hy0])
  have hp_eq : p t = p' t := by
    rw [← polarToCartesian_cartesianToPolar hpos_t, heq1, ← heq2, ← hp'_eq t]
  rw [hp_eq]
  exact hbound t ht

private lemma tendsto_zero_of_cartesianStateNorm_exp_le {p : ℝ → ℝ × ℝ × ℝ × ℝ}
    {t₀ C lam : ℝ} (hlam : 0 < lam)
    (hbound : ∀ t ≥ t₀, cartesianStateNorm (p t) ≤ C * Real.exp (-lam * (t - t₀))) :
    Tendsto p atTop (𝓝 0) := by
  have htend : Tendsto (fun t : ℝ ↦ C * Real.exp (-lam * (t - t₀))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -lam * (t - t₀)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
        (Filter.tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  have hcomp : ∀ t ≥ t₀,
      |(p t).1| ≤ cartesianStateNorm (p t) ∧ |(p t).2.1| ≤ cartesianStateNorm (p t) ∧
        |(p t).2.2.1| ≤ cartesianStateNorm (p t) ∧ |(p t).2.2.2| ≤ cartesianStateNorm (p t) := by
    intro t _
    rw [cartesianStateNorm_def]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg (p t).1, abs_nonneg (p t).2.1,
      abs_nonneg (p t).2.2.1, abs_nonneg (p t).2.2.2]
  have h1 : Tendsto (fun t ↦ (p t).1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht
          exact (hcomp t ht).1.trans (hbound t ht)) htend
  have h2 : Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht
          exact (hcomp t ht).2.1.trans (hbound t ht)) htend
  have h3 : Tendsto (fun t ↦ (p t).2.2.1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht
          exact (hcomp t ht).2.2.1.trans (hbound t ht)) htend
  have h4 : Tendsto (fun t ↦ (p t).2.2.2) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop t₀] with t ht
          exact (hcomp t ht).2.2.2.trans (hbound t ht)) htend
  exact h1.prodMk_nhds (h2.prodMk_nhds (h3.prodMk_nhds h4))

/-- Remark 3 (GULAS components): global uniform Lagrange stability (boundedness in terms of
`|X₀|`) and global exponential attractivity `p(t) → 0` for the closed-loop Cartesian bicycle
trajectory lifted from any `p₀` with `x₀^2 + y₀^2 > 0`. -/
theorem cartesian_global_lagrange_and_attractivity {L k₁ k₂ k₃ k₄ : ℝ}
    (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (t₀ : ℝ) {p₀ : ℝ × ℝ × ℝ × ℝ} (hp₀ : 0 < p₀.1 ^ 2 + p₀.2.1 ^ 2) :
    ∃ q p : ℝ → ℝ × ℝ × ℝ × ℝ,
      IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
        polarStateSpace t₀ (cartesianToPolar p₀) q ∧
      (∀ t, p t = polarToCartesian (q t)) ∧
      IsForwardODESolFrom (fun t ↦
          let Θ := polarToNormalized k₁ k₂ (q t)
          cartesianBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ)
            (closedLoopSteering L k₁ k₂ k₃ Θ))
        Set.univ t₀ p₀ p ∧
      (∀ t ≥ t₀, cartesianStateNorm (p t) ≤
        cartesianOutputConst k₁ k₂ * (1 + |cartesianInitialScale p₀| ^ 2) *
          |cartesianInitialScale p₀|) ∧
      Tendsto p atTop (𝓝 0) := by
  obtain ⟨q, p, hq, hp_eq, hp_ode, hbound⟩ :=
    cartesian_exp_attractivity_explicit hL hk₁ hk₂ hk₃ hk₄ t₀ hp₀
  have hlam : 0 < decayRate k₁ k₂ k₃ k₄ := decayRate_pos hk₁ hk₂ hk₃ hk₄
  have hCpos : 0 < cartesianOutputConst k₁ k₂ := cartesianOutputConst_pos hk₁ hk₂
  have hM : 0 ≤ cartesianOutputConst k₁ k₂ * (1 + |cartesianInitialScale p₀| ^ 2) *
      |cartesianInitialScale p₀| := by positivity
  refine ⟨q, p, hq, hp_eq, hp_ode, fun t ht ↦ ?_,
    tendsto_zero_of_cartesianStateNorm_exp_le hlam hbound⟩
  have hexp : Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sub_nonneg.mpr ht]
  calc cartesianStateNorm (p t)
      ≤ cartesianOutputConst k₁ k₂ * (1 + |cartesianInitialScale p₀| ^ 2) *
          |cartesianInitialScale p₀| * Real.exp (-decayRate k₁ k₂ k₃ k₄ * (t - t₀)) := hbound t ht
    _ ≤ cartesianOutputConst k₁ k₂ * (1 + |cartesianInitialScale p₀| ^ 2) *
          |cartesianInitialScale p₀| * 1 := mul_le_mul_of_nonneg_left hexp hM
    _ = cartesianOutputConst k₁ k₂ * (1 + |cartesianInitialScale p₀| ^ 2) *
          |cartesianInitialScale p₀| := mul_one _

end Corollary1AndRemark3

/-! ### Section 5: Positive Velocity Manifold Attraction & Parallel Parking Benchmarks -/

section ParallelParking

/-- Section 5: along every closed-loop polar trajectory `q(t) = (ρ, δ, γ, v)` in
`polarStateSpace` with `k₁, k₃, k₄ > 0` and `k₂ > 1`, the decay rate `λ = decayRate k₁ k₂ k₃ k₄`
is positive and the velocity deviation `|v(t) - k₁ N(k₂ δ(t)) ρ(t)|` decays at twice the base
rate `2λ`: `|v(t) - k₁ N(k₂ δ(t)) ρ(t)| ≤ 4 |Θ₀|_{\mathcal{S}}^2 e^{-2λ(t - t₀)}`. -/
theorem velocity_attracted_to_positive_manifold {L k₁ k₂ k₃ k₄ : ℝ}
    (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    {t₀ : ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} (hq₀ : q₀ ∈ polarStateSpace) {q : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hq : IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ q₀ q) :
    let Θ₀ := polarToNormalized k₁ k₂ q₀
    let lam := decayRate k₁ k₂ k₃ k₄
    0 < lam ∧ ∀ t ≥ t₀,
      |(q t).2.2.2 - k₁ * normFactor (k₂ * (q t).2.1) * (q t).1| ≤
        4 * polarStateNorm Θ₀ ^ 2 * Real.exp (-2 * lam * (t - t₀)) := by
  intro Θ₀ lam
  refine ⟨decayRate_pos hk₁ hk₂ hk₃ hk₄, fun t ht ↦ ?_⟩
  have hΘ : IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ Θ₀ (fun u ↦ polarToNormalized k₁ k₂ (q u)) :=
    isForwardODESolFrom_normalizedClosedLoop_of_polarClosedLoop hL.ne' hk₁.ne' hq
  have hΘ₀ : Θ₀ ∈ polarStateSpace := polarToNormalized_mem_polarStateSpace.mpr hq₀
  have hnorm := normalized_exp_stability_explicit hΘ₀.le
    ⟨hΘ.1, fun _ _ ↦ Set.mem_univ _, hΘ.2.2⟩ t ht
  have hmem := hΘ.2.1 t ht
  have hc := coords_le_polarStateNorm hmem.le
  have hρt : 0 < (q t).1 := hq.2.1 t ht
  have heq : (q t).2.2.2 - k₁ * normFactor (k₂ * (q t).2.1) * (q t).1 =
      (q t).1 * (polarToNormalized k₁ k₂ (q t)).2.2.2 := by
    simp only [polarToNormalized_def]
    field_simp [hρt.ne']
  rw [heq, abs_mul, abs_of_nonneg hρt.le]
  have hρ_le : (q t).1 ≤ 2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) :=
    hc.1.trans hnorm
  have hvb_le : |(polarToNormalized k₁ k₂ (q t)).2.2.2| ≤
      2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) :=
    hc.2.2.2.trans hnorm
  have hΘ₀_nonneg : 0 ≤ polarStateNorm Θ₀ := polarStateNorm_nonneg hΘ₀.le
  have hpos_rhs : 0 ≤ 2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) := by positivity
  calc (q t).1 * |(polarToNormalized k₁ k₂ (q t)).2.2.2|
      ≤ (2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀))) *
          (2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀))) :=
        mul_le_mul hρ_le hvb_le (abs_nonneg _) hpos_rhs
    _ = 4 * polarStateNorm Θ₀ ^ 2 * Real.exp (-2 * lam * (t - t₀)) := by
        have hexp : Real.exp (-lam * (t - t₀)) * Real.exp (-lam * (t - t₀)) =
            Real.exp (-2 * lam * (t - t₀)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc (2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀))) *
              (2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)))
            = 4 * polarStateNorm Θ₀ ^ 2 *
                (Real.exp (-lam * (t - t₀)) * Real.exp (-lam * (t - t₀))) := by ring
          _ = 4 * polarStateNorm Θ₀ ^ 2 * Real.exp (-2 * lam * (t - t₀)) := by rw [hexp]

private lemma parallelParking_common {L k₁ k₂ k₃ k₄ lam : ℝ}
    (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hrate : decayRate k₁ k₂ k₃ k₄ = lam) {p₀ : ℝ × ℝ × ℝ × ℝ} (hp₀ : 0 < p₀.1 ^ 2 + p₀.2.1 ^ 2) :
    0 < p₀.1 ^ 2 + p₀.2.1 ^ 2 ∧
      decayRate k₁ k₂ k₃ k₄ = lam ∧
      ∃ q p : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
          polarStateSpace 0 (cartesianToPolar p₀) q ∧
        (∀ t, p t = polarToCartesian (q t)) ∧
        IsForwardODESolFrom (fun t ↦
            let Θ := polarToNormalized k₁ k₂ (q t)
            cartesianBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ)
              (closedLoopSteering L k₁ k₂ k₃ Θ))
          Set.univ 0 p₀ p ∧
        (∀ t ≥ (0 : ℝ), cartesianStateNorm (p t) ≤
          cartesianOutputConst k₁ k₂ *
            (1 + |cartesianInitialScale p₀| ^ 2) * |cartesianInitialScale p₀| *
            Real.exp (-lam * t)) ∧
        Tendsto p atTop (𝓝 0) := by
  have hlam : 0 < lam := by
    rw [← hrate]
    exact decayRate_pos hk₁ hk₂ hk₃ hk₄
  obtain ⟨q, p, hq, hp_eq, hp_ode, hbound⟩ :=
    cartesian_exp_attractivity_explicit hL hk₁ hk₂ hk₃ hk₄ 0 hp₀
  have hbound' : ∀ t ≥ (0 : ℝ), cartesianStateNorm (p t) ≤
      cartesianOutputConst k₁ k₂ * (1 + |cartesianInitialScale p₀| ^ 2) *
        |cartesianInitialScale p₀| * Real.exp (-lam * (t - 0)) := by
    simpa [hrate] using hbound
  exact ⟨hp₀, hrate, q, p, hq, hp_eq, hp_ode,
    fun t ht ↦ by simpa [sub_zero] using hbound' t ht,
    tendsto_zero_of_cartesianStateNorm_exp_le hlam hbound'⟩

/-- Section 5 forward parallel-parking benchmark (`L = 4.5`, `x₀ = 0`, `y₀ = ± 1`, `θ₀ = 0`,
`v₀ = 0`, gains `k = (0.6, 1.4, 1, 2)`): exhibits concrete polar and Cartesian closed-loop
bicycle trajectories with `λ = 0.24` converging exponentially to the origin. -/
theorem parallelParkingForwardSpec (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let L : ℝ := 4.5
    let k₁ : ℝ := 0.6
    let k₂ : ℝ := 1.4
    let k₃ : ℝ := 1
    let k₄ : ℝ := 2
    let p₀ : ℝ × ℝ × ℝ × ℝ := (0, s, 0, 0)
    0 < p₀.1 ^ 2 + p₀.2.1 ^ 2 ∧
      decayRate k₁ k₂ k₃ k₄ = 0.24 ∧
      ∃ q p : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
          polarStateSpace 0 (cartesianToPolar p₀) q ∧
        (∀ t, p t = polarToCartesian (q t)) ∧
        IsForwardODESolFrom (fun t ↦
            let Θ := polarToNormalized k₁ k₂ (q t)
            cartesianBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ)
              (closedLoopSteering L k₁ k₂ k₃ Θ))
          Set.univ 0 p₀ p ∧
        (∀ t ≥ (0 : ℝ), cartesianStateNorm (p t) ≤
          cartesianOutputConst k₁ k₂ *
            (1 + |cartesianInitialScale p₀| ^ 2) * |cartesianInitialScale p₀| *
            Real.exp (-(0.24 : ℝ) * t)) ∧
        Tendsto p atTop (𝓝 0) := by
  intro L k₁ k₂ k₃ k₄ p₀
  have hp₀ : 0 < p₀.1 ^ 2 + p₀.2.1 ^ 2 := by
    rcases hs with rfl | rfl <;> norm_num [p₀]
  exact parallelParking_common (L := L) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
    (lam := 0.24) (by norm_num [L]) (by norm_num [k₁]) (by norm_num [k₂])
    (by norm_num [k₃]) (by norm_num [k₄]) (by norm_num [decayRate_def, k₁, k₂, k₃, k₄]) hp₀

/-- Section 5 reverse parallel-parking benchmark (`L = 4.5`, `x₀ = 0`, `y₀ = ± 1`, `θ₀ = 0`,
`v₀ = -1.6`, gains `k = (1.2, 1.5, 0.4, 0.8)`): exhibits concrete polar and Cartesian closed-loop
bicycle trajectories with `λ = 0.4` converging exponentially to the origin. -/
theorem parallelParkingReverseSpec (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let L : ℝ := 4.5
    let k₁ : ℝ := 1.2
    let k₂ : ℝ := 1.5
    let k₃ : ℝ := 0.4
    let k₄ : ℝ := 0.8
    let p₀ : ℝ × ℝ × ℝ × ℝ := (0, s, 0, -1.6)
    0 < p₀.1 ^ 2 + p₀.2.1 ^ 2 ∧
      decayRate k₁ k₂ k₃ k₄ = 0.4 ∧
      ∃ q p : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
          polarStateSpace 0 (cartesianToPolar p₀) q ∧
        (∀ t, p t = polarToCartesian (q t)) ∧
        IsForwardODESolFrom (fun t ↦
            let Θ := polarToNormalized k₁ k₂ (q t)
            cartesianBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ)
              (closedLoopSteering L k₁ k₂ k₃ Θ))
          Set.univ 0 p₀ p ∧
        (∀ t ≥ (0 : ℝ), cartesianStateNorm (p t) ≤
          cartesianOutputConst k₁ k₂ *
            (1 + |cartesianInitialScale p₀| ^ 2) * |cartesianInitialScale p₀| *
            Real.exp (-(0.4 : ℝ) * t)) ∧
        Tendsto p atTop (𝓝 0) := by
  intro L k₁ k₂ k₃ k₄ p₀
  have hp₀ : 0 < p₀.1 ^ 2 + p₀.2.1 ^ 2 := by
    rcases hs with rfl | rfl <;> norm_num [p₀]
  exact parallelParking_common (L := L) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
    (lam := 0.4) (by norm_num [L]) (by norm_num [k₁]) (by norm_num [k₂])
    (by norm_num [k₃]) (by norm_num [k₄]) (by norm_num [decayRate_def, k₁, k₂, k₃, k₄]) hp₀

end ParallelParking

end Papers.arxiv_2607_26442
