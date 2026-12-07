module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katelynn Huneycutt, Samantha
   Sandberg-Clark, Liz Vivas, "A Non-Autonomous Model for Parabolic Implosion",
   arXiv:2601.16311, https://arxiv.org/abs/2601.16311. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16311.NonAutonomousImplosion

/-!
# Skew-Product Parabolic Bifurcation Examples

Section 6 formalization for `arXiv:2601.16311v1` (*A Non-Autonomous Model for Parabolic
Implosion*, by Katelynn Huneycutt, Samantha Sandberg-Clark, and Liz Vivas), proved under
standard Lean axioms.

We model skew-product maps `(z, w) ↦ (ρ(w) z / (1 - z) + ε(w)^2, g(w))` on `OnePoint ℂ × ℂ` via
`parabolicSkewStep`, relate their `N`-fold iterates to `parabolicCompMap`, and formalize all five
bifurcation examples of Section 6 (`L1039–1162`):

* `skewExmp_const`: constant base `F(z, w) = (exp(2πi w) z / (1 - z), w)` at `w₀ = 1 / N`.
* `skewExmp_alternating`: alternating multiplicative `H(z, w) = (exp(2πi (1/N + w)) z / (1 - z),
  -w)` at `w₀ = -1 / N^2`.
* `skewExmp_rotating`: rotating multiplicative `G(z, w) = (exp(2πi (1/N + w)) z / (1 - z),
  exp(2πi/N) w)` at `w₀ = exp(2πi/N) / N^2`.
* `skewExmp_const_add`: constant base with additive perturbation `F₁(z, w) = (exp(2πi w)
  z / (1 - z) + w^4, w)` at `w₀ = 1 / N`.
* `skewExmp_alternating_add`: alternating base with additive perturbation `G₁(z, w) =
  (exp(2πi (1/N + w)) z / (1 - z) + w^2, -w)` at `w₀ = -1 / N^2`.

## Source correspondence

`arXiv:2601.16311v1`, Section 6:

* `parabolicSkewStep`, `parabolicSkewStep_iterate`: general skew-product step and `N`-step
  fiber-base orbit formula (`L1007–1037`).
* `skewExmp_const`: Example 1 (`L1039–1057`).
* `skewExmp_alternating`: Example 2 (`\label{exmp:skew-alternating}`, `L1059–1085`).
* `skewExmp_rotating`: Example 3 (`L1087–1111`).
* `skewExmp_const_add`: Example 4 (`L1113–1138`).
* `skewExmp_alternating_add`: Example 5 (`L1140–1162`).

## Formalization Notes

None. Formalization note: in the proof prose for `\label{exmp:skew-alternating}` and Example 5
(`L1068–1078`, `L1149–1156`), the `k`-th fiber map (`1 ≤ k ≤ N`) evaluates at `w_{k-1} =
g^[k - 1] w₀ = (-1)^k / N^2`, matching `c_k = (-1)^k` (which satisfies `c_k + c_{k+1} = 0` for
all `k`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_16311

open Complex Filter Finset Topology
open scoped OnePoint

/-! ### General skew-product step and `N`-fold iterate formula -/

/-- One step of a parabolic skew-product map on `OnePoint ℂ × ℂ`:
`(z, w) ↦ (exp(2πi θFn(w)) * z / (1 - z) + εFn(w)^2, g(w))`. -/
def parabolicSkewStep (θFn εFn g : ℂ → ℂ) (p : OnePoint ℂ × ℂ) : OnePoint ℂ × ℂ :=
  (parabolicPerturbGL (Complex.exp (2 * Real.pi * Complex.I * θFn p.2)) (εFn p.2)
    (Complex.exp_ne_zero _) • p.1, g p.2)

theorem parabolicSkewStep_def (θFn εFn g : ℂ → ℂ) :
    parabolicSkewStep θFn εFn g = fun p ↦
      (parabolicPerturbGL (Complex.exp (2 * Real.pi * Complex.I * θFn p.2)) (εFn p.2)
        (Complex.exp_ne_zero _) • p.1, g p.2) := by rfl

@[simp]
theorem parabolicSkewStep_apply (θFn εFn g : ℂ → ℂ) (p : OnePoint ℂ × ℂ) :
    parabolicSkewStep θFn εFn g p =
      (parabolicPerturbGL (Complex.exp (2 * Real.pi * Complex.I * θFn p.2)) (εFn p.2)
        (Complex.exp_ne_zero _) • p.1, g p.2) := by rfl

theorem parabolicSkewStep_apply_coe (θFn εFn g : ℂ → ℂ) {z : ℂ} (hz : z ≠ 1) (w : ℂ) :
    parabolicSkewStep θFn εFn g ((z : OnePoint ℂ), w) =
      (((Complex.exp (2 * Real.pi * Complex.I * θFn w) * z / (1 - z) + εFn w ^ 2 : ℂ) :
        OnePoint ℂ), g w) := by
  rw [parabolicSkewStep_apply, parabolicPerturbGL_smul_coe _ _ _ hz]

theorem parabolicSkewStep_apply_one (θFn εFn g : ℂ → ℂ) (w : ℂ) :
    parabolicSkewStep θFn εFn g (((1 : ℂ) : OnePoint ℂ), w) = (∞, g w) := by
  rw [parabolicSkewStep_apply, parabolicPerturbGL_smul_one]

theorem parabolicSkewStep_apply_infty (θFn εFn g : ℂ → ℂ) (w : ℂ) :
    parabolicSkewStep θFn εFn g (∞, w) =
      (((-Complex.exp (2 * Real.pi * Complex.I * θFn w) + εFn w ^ 2 : ℂ) : OnePoint ℂ),
        g w) := by
  rw [parabolicSkewStep_apply, parabolicPerturbGL_smul_infty]

@[simp]
theorem parabolicSkewStep_iterate_snd (θFn εFn g : ℂ → ℂ) (N : ℕ) (z : OnePoint ℂ) (w₀ : ℂ) :
    ((parabolicSkewStep θFn εFn g)^[N] (z, w₀)).2 = g^[N] w₀ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', parabolicSkewStep_apply, ih, Function.iterate_succ_apply']

/-- Relating the `N`-fold iterate of `parabolicSkewStep θFn εFn g` at `(z, w₀)` to
`parabolicCompMap` for any parameter sequences `θ, ε` agreeing with `θFn (g^[k - 1] w₀)` and
`εFn (g^[k - 1] w₀)` on `1 ≤ k ≤ N`. -/
theorem parabolicSkewStep_iterate_eq (θFn εFn g : ℂ → ℂ) (θ ε : ℕ → ℂ) (w₀ : ℂ) {N : ℕ}
    (hθ : ∀ k ∈ Finset.Icc 1 N, θ k = θFn (g^[k - 1] w₀))
    (hε : ∀ k ∈ Finset.Icc 1 N, ε k = εFn (g^[k - 1] w₀)) (z : OnePoint ℂ) :
    (parabolicSkewStep θFn εFn g)^[N] (z, w₀) =
      (parabolicCompMap (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * θ k)) ε
        (fun _ ↦ Complex.exp_ne_zero _) N z, g^[N] w₀) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hθN : ∀ k ∈ Finset.Icc 1 N, θ k = θFn (g^[k - 1] w₀) :=
      fun k hk ↦ hθ k (Finset.Icc_subset_Icc_right (Nat.le_succ N) hk)
    have hεN : ∀ k ∈ Finset.Icc 1 N, ε k = εFn (g^[k - 1] w₀) :=
      fun k hk ↦ hε k (Finset.Icc_subset_Icc_right (Nat.le_succ N) hk)
    have hmem : N + 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hθ_step : θ (N + 1) = θFn (g^[N] w₀) := by simpa using hθ (N + 1) hmem
    have hε_step : ε (N + 1) = εFn (g^[N] w₀) := by simpa using hε (N + 1) hmem
    rw [Function.iterate_succ_apply', ih hθN hεN, parabolicSkewStep_apply]
    dsimp only
    rw [← hθ_step, ← hε_step, parabolicCompMap_succ]
    congr 1
    exact (Function.iterate_succ_apply' g N w₀).symm

private lemma parabolicPerturbGL_congr {ρ₁ ρ₂ ε₁ ε₂ : ℂ} (h₁ : ρ₁ ≠ 0) (h₂ : ρ₂ ≠ 0)
    (hρ : ρ₁ = ρ₂) (hε : ε₁ = ε₂) :
    parabolicPerturbGL ρ₁ ε₁ h₁ = parabolicPerturbGL ρ₂ ε₂ h₂ := by
  subst hρ hε
  rfl

private lemma parabolicCompMap_congr_Icc {ρ₁ ρ₂ ε₁ ε₂ : ℕ → ℂ}
    (hρ₁ : ∀ k, ρ₁ k ≠ 0) (hρ₂ : ∀ k, ρ₂ k ≠ 0) {N : ℕ}
    (hρ_eq : ∀ k ∈ Finset.Icc 1 N, ρ₁ k = ρ₂ k)
    (hε_eq : ∀ k ∈ Finset.Icc 1 N, ε₁ k = ε₂ k) (z : OnePoint ℂ) :
    parabolicCompMap ρ₁ ε₁ hρ₁ N z = parabolicCompMap ρ₂ ε₂ hρ₂ N z := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmem : N + 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [parabolicCompMap_succ, parabolicCompMap_succ,
      ih (fun k hk ↦ hρ_eq k (Finset.Icc_subset_Icc_right (Nat.le_succ N) hk))
        (fun k hk ↦ hε_eq k (Finset.Icc_subset_Icc_right (Nat.le_succ N) hk)),
      parabolicPerturbGL_congr (hρ₁ (N + 1)) (hρ₂ (N + 1))
        (hρ_eq (N + 1) hmem) (hε_eq (N + 1) hmem)]

/-- Exact `N`-fold iterate formula for `parabolicSkewStep θFn εFn g` in terms of
`parabolicCompMap` and `g^[N]`. -/
theorem parabolicSkewStep_iterate (θFn εFn g : ℂ → ℂ) (N : ℕ) (z : OnePoint ℂ) (w₀ : ℂ) :
    (parabolicSkewStep θFn εFn g)^[N] (z, w₀) =
      (parabolicCompMap
        (fun k ↦ if k = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I * θFn (g^[k - 1] w₀)))
        (fun k ↦ if k = 0 then 0 else εFn (g^[k - 1] w₀))
        (fun k ↦ by
          split_ifs
          · exact one_ne_zero
          · exact Complex.exp_ne_zero _) N z,
      g^[N] w₀) := by
  rw [parabolicSkewStep_iterate_eq θFn εFn g
    (fun k ↦ θFn (g^[k - 1] w₀)) (fun k ↦ εFn (g^[k - 1] w₀)) w₀
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) z]
  congr 1
  refine parabolicCompMap_congr_Icc _ _ (fun k hk ↦ ?_) (fun k hk ↦ ?_) z <;>
  · have hk0 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    simp [hk0]

/-! ### Private base-orbit and convergence helpers -/

private lemma tendsto_natCast_inv_zero : Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_inv, Complex.norm_natCast, Function.comp_def] using
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_natCast_sq_inv_zero :
    Tendsto (fun N : ℕ ↦ ((N : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
  simpa [inv_pow] using tendsto_natCast_inv_zero.pow 2

private lemma tendsto_neg_one_pow_mul_sq_inv_zero :
    Tendsto (fun N : ℕ ↦ (-1 : ℂ) ^ N * (-((N : ℂ) ^ 2)⁻¹)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun N : ℕ ↦ ‖(-1 : ℂ) ^ N * (-((N : ℂ) ^ 2)⁻¹)‖) =
      fun N : ℕ ↦ ‖((N : ℂ) ^ 2)⁻¹‖ := by
    ext N
    simp [norm_pow]
  rw [hnorm]
  exact tendsto_zero_iff_norm_tendsto_zero.mp tendsto_natCast_sq_inv_zero

private lemma neg_iterate (w : ℂ) (m : ℕ) : (Neg.neg : ℂ → ℂ)^[m] w = (-1 : ℂ) ^ m * w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    ring

private lemma mul_iterate (a w : ℂ) (m : ℕ) : (fun x ↦ a * x)^[m] w = a ^ m * w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    ring

private lemma skew_tendsto_of_fiber_base
    (θFn εFn g : ℕ → ℂ → ℂ) (w₀ : ℕ → ℂ) (θ ε : ℕ → ℕ → ℂ)
    (hθ_match : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, θ N k = θFn N ((g N)^[k - 1] (w₀ N)))
    (hε_match : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N, ε N k = εFn N ((g N)^[k - 1] (w₀ N)))
    (hfiber : ∀ {K : Set ℂ}, IsCompact K →
      let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
      (∀ᶠ N in atTop, ∀ z ∈ K,
        parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
      TendstoUniformlyOn
        (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
          (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ)))
        id atTop K)
    (hbase : Tendsto (fun N ↦ (g N)^[N] (w₀ N)) atTop (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) :
    let S N := parabolicSkewStep (θFn N) (εFn N) (g N)
    (∀ᶠ N in atTop, ∀ z ∈ K, ((S N)^[N] ((z : OnePoint ℂ), w₀ N)).1 ≠ ∞) ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ OnePoint.affineChart (((S N)^[N] ((z : OnePoint ℂ), w₀ N)).1))
      id atTop K ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ (OnePoint.affineChart (((S N)^[N] ((z : OnePoint ℂ), w₀ N)).1),
        ((S N)^[N] ((z : OnePoint ℂ), w₀ N)).2))
      (fun z ↦ (z, (0 : ℂ))) atTop K ∧
    (∀ z : OnePoint ℂ, Tendsto (fun N ↦ ((S N)^[N] (z, w₀ N)).2) atTop (𝓝 0)) := by
  intro S
  rcases hfiber hK with ⟨hf_ne, hf_unif⟩
  have hiter : ∀ᶠ N in atTop, ∀ z : OnePoint ℂ,
      (S N)^[N] (z, w₀ N) =
        (parabolicCompMap (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * θ N k)) (ε N)
          (fun _ ↦ Complex.exp_ne_zero _) N z, (g N)^[N] (w₀ N)) := by
    filter_upwards [hθ_match, hε_match] with N hθN hεN z
    exact parabolicSkewStep_iterate_eq (θFn N) (εFn N) (g N) (θ N) (ε N) (w₀ N) hθN hεN z
  have h_ne_inf : ∀ᶠ N in atTop, ∀ z ∈ K, ((S N)^[N] ((z : OnePoint ℂ), w₀ N)).1 ≠ ∞ := by
    filter_upwards [hf_ne, hiter] with N hN hS z hz
    rw [hS (z : OnePoint ℂ)]
    exact hN z hz
  have h_unif_z : TendstoUniformlyOn
      (fun N (z : ℂ) ↦ OnePoint.affineChart (((S N)^[N] ((z : OnePoint ℂ), w₀ N)).1))
      id atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hfδ := Metric.tendstoUniformlyOn_iff.mp hf_unif δ hδ
    filter_upwards [hfδ, hiter] with N hN hS z hz
    rw [hS (z : OnePoint ℂ)]
    exact hN z hz
  have h_unif_pair : TendstoUniformlyOn
      (fun N (z : ℂ) ↦ (OnePoint.affineChart (((S N)^[N] ((z : OnePoint ℂ), w₀ N)).1),
        ((S N)^[N] ((z : OnePoint ℂ), w₀ N)).2))
      (fun z ↦ (z, (0 : ℂ))) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hzδ := Metric.tendstoUniformlyOn_iff.mp h_unif_z δ hδ
    have hbδ : ∀ᶠ N in atTop, dist (0 : ℂ) ((g N)^[N] (w₀ N)) < δ := by
      filter_upwards [Metric.tendsto_nhds.mp hbase δ hδ] with N hN
      rwa [dist_comm]
    filter_upwards [hzδ, hbδ] with N hNz hNb z hz
    rw [Prod.dist_eq, parabolicSkewStep_iterate_snd]
    exact max_lt (hNz z hz) hNb
  refine ⟨h_ne_inf, h_unif_z, h_unif_pair, fun z ↦ ?_⟩
  dsimp only [S]
  simp_rw [parabolicSkewStep_iterate_snd]
  exact hbase

/-! ### Example 1: Constant base parameter (`L1039–1057`) -/

/-- Skew-product map `F(z, w) = (exp(2πi w) z / (1 - z), w)` with constant base parameter. -/
def skewConstMap : OnePoint ℂ × ℂ → OnePoint ℂ × ℂ :=
  parabolicSkewStep id 0 id

theorem skewConstMap_def : skewConstMap = parabolicSkewStep id 0 id := by rfl

@[simp]
theorem skewConstMap_apply (p : OnePoint ℂ × ℂ) :
    skewConstMap p =
      (parabolicPerturbGL (Complex.exp (2 * Real.pi * Complex.I * p.2)) 0
        (Complex.exp_ne_zero _) • p.1, p.2) := by rfl

theorem skewConstMap_apply_coe {z : ℂ} (hz : z ≠ 1) (w : ℂ) :
    skewConstMap ((z : OnePoint ℂ), w) =
      (((Complex.exp (2 * Real.pi * Complex.I * w) * z / (1 - z) : ℂ) : OnePoint ℂ), w) := by
  rw [skewConstMap_def, parabolicSkewStep_apply_coe _ _ _ hz]
  simp only [id_eq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]

/-- Exact `N`-fold iterate for `skewConstMap` at `w₀ = 1 / N` when `N ≥ 2`:
`F^[N] (z, 1 / N) = (z, 1 / N)`. -/
theorem skewConstMap_iterate_of_ge_two {N : ℕ} (hN : 2 ≤ N) (z : OnePoint ℂ) :
    skewConstMap^[N] (z, (N : ℂ)⁻¹) = (z, (N : ℂ)⁻¹) := by
  have hid : ∀ m : ℕ, (id : ℂ → ℂ)^[m] (N : ℂ)⁻¹ = (N : ℂ)⁻¹ :=
    fun m ↦ by simp only [Function.iterate_id, id_eq]
  rw [skewConstMap_def, parabolicSkewStep_iterate_eq id 0 id
    (fun _ ↦ (N : ℂ)⁻¹) 0 (N : ℂ)⁻¹ (fun k _ ↦ (hid (k - 1)).symm)
    (fun _ _ ↦ rfl) z, hid N]
  have hρ : (fun _ : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (N : ℂ)⁻¹)) =
      fun _ ↦ Complex.exp (2 * Real.pi * Complex.I / N) := by
    ext k
    rw [div_eq_mul_inv]
  have hcomp : parabolicCompMap
      (fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * (N : ℂ)⁻¹)) 0
      (fun _ ↦ Complex.exp_ne_zero _) N z = z := by
    simpa only [hρ] using (exmp_basic_parabolicCompMap hN).2 z
  rw [hcomp]

/-- **Section 6, Example 1 (Constant base parameter)**:
for `F(z, w) = (exp(2πi w) z / (1 - z), w)` and `w₀ = 1 / N`, `F^[N] (z, 1 / N) → (z, 0)` as
`N → ∞`, uniformly on compact subsets `K ⊆ ℂ`. -/
theorem skewExmp_const {K : Set ℂ} (hK : IsCompact K) :
    (∀ᶠ N in atTop, ∀ z ∈ K, (skewConstMap^[N] ((z : OnePoint ℂ), (N : ℂ)⁻¹)).1 ≠ ∞) ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ OnePoint.affineChart (skewConstMap^[N] ((z : OnePoint ℂ), (N : ℂ)⁻¹)).1)
      id atTop K ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ (OnePoint.affineChart (skewConstMap^[N] ((z : OnePoint ℂ), (N : ℂ)⁻¹)).1,
        (skewConstMap^[N] ((z : OnePoint ℂ), (N : ℂ)⁻¹)).2))
      (fun z ↦ (z, (0 : ℂ))) atTop K ∧
    (∀ z : OnePoint ℂ, Tendsto (fun N ↦ (skewConstMap^[N] (z, (N : ℂ)⁻¹)).2) atTop (𝓝 0)) := by
  have hid : ∀ N : ℕ, (id : ℂ → ℂ)^[N] (N : ℂ)⁻¹ = (N : ℂ)⁻¹ := fun _ ↦ by simp
  refine skew_tendsto_of_fiber_base (fun _ ↦ id) (fun _ ↦ 0) (fun _ ↦ id)
    (fun N ↦ (N : ℂ)⁻¹) (fun N _ ↦ (N : ℂ)⁻¹) 0
    (Eventually.of_forall fun N k _ ↦ by simp)
    (Eventually.of_forall fun _ _ _ ↦ rfl)
    (fun {K'} _ ↦ ?_)
    (by simpa only [hid] using tendsto_natCast_inv_zero) hK
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with N hN z _
    have hρ : (fun _ : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (N : ℂ)⁻¹)) =
        fun _ ↦ Complex.exp (2 * Real.pi * Complex.I / N) := by
      ext k; rw [div_eq_mul_inv]
    have hcomp : parabolicCompMap
        (fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * (N : ℂ)⁻¹)) ((0 : ℕ → ℕ → ℂ) N)
        (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
      simpa only [Pi.zero_apply, hρ] using (exmp_basic_parabolicCompMap hN).2 (z : OnePoint ℂ)
    rw [hcomp]
    exact OnePoint.coe_ne_infty z
  · rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [eventually_ge_atTop 2] with N hN z _
    have hρ : (fun _ : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (N : ℂ)⁻¹)) =
        fun _ ↦ Complex.exp (2 * Real.pi * Complex.I / N) := by
      ext k; rw [div_eq_mul_inv]
    have hcomp : parabolicCompMap
        (fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * (N : ℂ)⁻¹)) ((0 : ℕ → ℕ → ℂ) N)
        (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
      simpa only [Pi.zero_apply, hρ] using (exmp_basic_parabolicCompMap hN).2 (z : OnePoint ℂ)
    rw [hcomp, OnePoint.affineChart_coe, id_eq, dist_self]
    exact hδ

/-! ### Example 2: Alternating multiplicative perturbations (`L1059–1085`) -/

/-- Skew-product map `H(z, w) = (exp(2πi (1 / N + w)) z / (1 - z), -w)` with alternating
base dynamics. -/
def skewAltMap (N : ℕ) : OnePoint ℂ × ℂ → OnePoint ℂ × ℂ :=
  parabolicSkewStep (fun w ↦ (N : ℂ)⁻¹ + w) 0 Neg.neg

theorem skewAltMap_def (N : ℕ) :
    skewAltMap N = parabolicSkewStep (fun w ↦ (N : ℂ)⁻¹ + w) 0 Neg.neg := by rfl

@[simp]
theorem skewAltMap_apply (N : ℕ) (p : OnePoint ℂ × ℂ) :
    skewAltMap N p =
      (parabolicPerturbGL (Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ)⁻¹ + p.2))) 0
        (Complex.exp_ne_zero _) • p.1, -p.2) := by rfl

theorem skewAltMap_apply_coe (N : ℕ) {z : ℂ} (hz : z ≠ 1) (w : ℂ) :
    skewAltMap N ((z : OnePoint ℂ), w) =
      (((Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ)⁻¹ + w)) * z / (1 - z) : ℂ) :
        OnePoint ℂ), -w) := by
  rw [skewAltMap_def, parabolicSkewStep_apply_coe _ _ _ hz]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

/-- **Section 6, Example 2 (`\label{exmp:skew-alternating}`, Alternating multiplicative)**:
for `H(z, w) = (exp(2πi (1 / N + w)) z / (1 - z), -w)` and `w₀ = -1 / N^2`,
`H^[N] (z, -1 / N^2) → (z, 0)` as `N → ∞`, uniformly on compact subsets `K ⊆ ℂ`. -/
theorem skewExmp_alternating {K : Set ℂ} (hK : IsCompact K) :
    let w₀ : ℕ → ℂ := fun N ↦ -((N : ℂ) ^ 2)⁻¹
    (∀ᶠ N in atTop, ∀ z ∈ K, ((skewAltMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1 ≠ ∞) ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ OnePoint.affineChart ((skewAltMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1)
      id atTop K ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ (OnePoint.affineChart ((skewAltMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1,
        ((skewAltMap N)^[N] ((z : OnePoint ℂ), w₀ N)).2))
      (fun z ↦ (z, (0 : ℂ))) atTop K ∧
    (∀ z : OnePoint ℂ, Tendsto (fun N ↦ ((skewAltMap N)^[N] (z, w₀ N)).2) atTop (𝓝 0)) := by
  intro w₀
  let θ : ℕ → ℕ → ℂ := fun N k ↦ (N : ℂ)⁻¹ + (-1 : ℂ) ^ k / (N : ℂ) ^ 2
  let c : ℕ → ℕ → ℂ := fun _ k ↦ (-1 : ℂ) ^ k
  have hθ_match : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      θ N k = (N : ℂ)⁻¹ + (Neg.neg : ℂ → ℂ)^[k - 1] (w₀ N) := by
    refine Eventually.of_forall fun N k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [neg_iterate]
    dsimp only [θ, w₀]
    rw [div_eq_mul_inv, show (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k - 1 + 1) by congr 1; omega, pow_succ]
    ring
  have hfiber : ∀ {K' : Set ℂ}, IsCompact K' →
      let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
      (∀ᶠ N in atTop, ∀ z ∈ K',
        parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
      TendstoUniformlyOn
        (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) 0
          (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ)))
        id atTop K' := fun {K'} hK' ↦ by
    refine thm_A_2 θ c (Eventually.of_forall fun _ _ _ ↦ rfl) ⟨1, one_pos, ?_⟩ hK'
    refine Eventually.of_forall fun N ↦ ⟨fun k _ ↦ ?_, fun k _ _ ↦ ?_⟩
    · simp [c]
    · have hzero : c N k + c N (k + 1) = 0 := by
        dsimp only [c]
        rw [pow_succ]
        ring
      rw [hzero, norm_zero]
      positivity
  have hbase : Tendsto (fun N ↦ (Neg.neg : ℂ → ℂ)^[N] (w₀ N)) atTop (𝓝 0) := by
    simpa only [neg_iterate] using tendsto_neg_one_pow_mul_sq_inv_zero
  exact skew_tendsto_of_fiber_base (fun N w ↦ (N : ℂ)⁻¹ + w) (fun _ ↦ 0) (fun _ ↦ Neg.neg)
    w₀ θ 0 hθ_match (Eventually.of_forall fun _ _ _ ↦ rfl) hfiber hbase hK

/-! ### Example 3: Rotating multiplicative perturbations (`L1087–1111`) -/

/-- Skew-product map `G(z, w) = (exp(2πi (1 / N + w)) z / (1 - z), exp(2πi / N) w)` with
rotating base dynamics. -/
def skewRotMap (N : ℕ) : OnePoint ℂ × ℂ → OnePoint ℂ × ℂ :=
  parabolicSkewStep (fun w ↦ (N : ℂ)⁻¹ + w) 0
    (fun w ↦ Complex.exp (2 * Real.pi * Complex.I / N) * w)

theorem skewRotMap_def (N : ℕ) :
    skewRotMap N =
      parabolicSkewStep (fun w ↦ (N : ℂ)⁻¹ + w) 0
        (fun w ↦ Complex.exp (2 * Real.pi * Complex.I / N) * w) := by rfl

@[simp]
theorem skewRotMap_apply (N : ℕ) (p : OnePoint ℂ × ℂ) :
    skewRotMap N p =
      (parabolicPerturbGL (Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ)⁻¹ + p.2))) 0
        (Complex.exp_ne_zero _) • p.1,
        Complex.exp (2 * Real.pi * Complex.I / N) * p.2) := by rfl

theorem skewRotMap_apply_coe (N : ℕ) {z : ℂ} (hz : z ≠ 1) (w : ℂ) :
    skewRotMap N ((z : OnePoint ℂ), w) =
      (((Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ)⁻¹ + w)) * z / (1 - z) : ℂ) :
        OnePoint ℂ), Complex.exp (2 * Real.pi * Complex.I / N) * w) := by
  rw [skewRotMap_def, parabolicSkewStep_apply_coe _ _ _ hz]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

/-- **Section 6, Example 3 (Rotating multiplicative)**:
for `G(z, w) = (exp(2πi (1 / N + w)) z / (1 - z), exp(2πi / N) w)` and
`w₀ = exp(2πi / N) / N^2`, `G^[N] (z, w₀) → (z, 0)` as `N → ∞`, uniformly on compact subsets
`K ⊆ ℂ`. -/
theorem skewExmp_rotating {K : Set ℂ} (hK : IsCompact K) :
    let w₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N) / (N : ℂ) ^ 2
    (∀ᶠ N in atTop, ∀ z ∈ K, ((skewRotMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1 ≠ ∞) ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ OnePoint.affineChart ((skewRotMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1)
      id atTop K ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ (OnePoint.affineChart ((skewRotMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1,
        ((skewRotMap N)^[N] ((z : OnePoint ℂ), w₀ N)).2))
      (fun z ↦ (z, (0 : ℂ))) atTop K ∧
    (∀ z : OnePoint ℂ, Tendsto (fun N ↦ ((skewRotMap N)^[N] (z, w₀ N)).2) atTop (𝓝 0)) := by
  intro w₀
  let θ : ℕ → ℕ → ℂ := fun N k ↦
    (N : ℂ)⁻¹ + 1 * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2
  have hθ_match : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      θ N k = (N : ℂ)⁻¹ +
        (fun w ↦ Complex.exp (2 * Real.pi * Complex.I / N) * w)^[k - 1] (w₀ N) := by
    refine Eventually.of_forall fun N k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mul_iterate]
    dsimp only [θ, w₀]
    have hpow : Complex.exp (2 * Real.pi * Complex.I / N) ^ (k - 1) *
        Complex.exp (2 * Real.pi * Complex.I / N) =
        Complex.exp (2 * Real.pi * Complex.I * k / N) := by
      rw [← pow_succ, show k - 1 + 1 = k by omega, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [mul_div_assoc', ← hpow, one_mul]
  have hfiber : ∀ {K' : Set ℂ}, IsCompact K' →
      let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
      (∀ᶠ N in atTop, ∀ z ∈ K',
        parabolicCompMap (ρ N) 0 (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
      TendstoUniformlyOn
        (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) 0
          (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ)))
        id atTop K' := fun {K'} hK' ↦
    thm_A_3 θ 1 (Eventually.of_forall fun _ _ _ ↦ rfl) hK'
  have hbase : Tendsto
      (fun (N : ℕ) ↦ (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I / N) * w)^[N] (w₀ N))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun N : ℕ ↦
        ‖(fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I / N) * w)^[N] (w₀ N)‖) =
        fun N : ℕ ↦ ‖((N : ℂ) ^ 2)⁻¹‖ := by
      ext N
      rw [mul_iterate]
      dsimp only [w₀]
      rw [norm_mul, norm_div, norm_pow, norm_exp_two_pi_mul_I_div, one_pow, one_mul, one_div,
        norm_inv]
    rw [hnorm]
    exact tendsto_zero_iff_norm_tendsto_zero.mp tendsto_natCast_sq_inv_zero
  exact skew_tendsto_of_fiber_base (fun N w ↦ (N : ℂ)⁻¹ + w) (fun _ ↦ 0)
    (fun N w ↦ Complex.exp (2 * Real.pi * Complex.I / N) * w)
    w₀ θ 0 hθ_match (Eventually.of_forall fun _ _ _ ↦ rfl) hfiber hbase hK

/-! ### Example 4: Constant base with additive perturbation (`L1113–1138`) -/

/-- Skew-product map `F₁(z, w) = (exp(2πi w) z / (1 - z) + w^4, w)` with constant base
and additive perturbation. -/
def skewConstAddMap : OnePoint ℂ × ℂ → OnePoint ℂ × ℂ :=
  parabolicSkewStep id (fun w ↦ w ^ 2) id

theorem skewConstAddMap_def :
    skewConstAddMap = parabolicSkewStep id (fun w ↦ w ^ 2) id := by rfl

@[simp]
theorem skewConstAddMap_apply (p : OnePoint ℂ × ℂ) :
    skewConstAddMap p =
      (parabolicPerturbGL (Complex.exp (2 * Real.pi * Complex.I * p.2)) (p.2 ^ 2)
        (Complex.exp_ne_zero _) • p.1, p.2) := by rfl

theorem skewConstAddMap_apply_coe {z : ℂ} (hz : z ≠ 1) (w : ℂ) :
    skewConstAddMap ((z : OnePoint ℂ), w) =
      (((Complex.exp (2 * Real.pi * Complex.I * w) * z / (1 - z) + w ^ 4 : ℂ) : OnePoint ℂ),
        w) := by
  rw [skewConstAddMap_def, parabolicSkewStep_apply_coe _ _ _ hz]
  simp only [id_eq]
  congr 3
  ring

/-- **Section 6, Example 4 (Constant base with additive perturbation)**:
for `F₁(z, w) = (exp(2πi w) z / (1 - z) + w^4, w)` and `w₀ = 1 / N`,
`F₁^[N] (z, 1 / N) → (z, 0)` as `N → ∞`, uniformly on compact subsets `K ⊆ ℂ`. -/
theorem skewExmp_const_add {K : Set ℂ} (hK : IsCompact K) :
    (∀ᶠ N in atTop, ∀ z ∈ K, (skewConstAddMap^[N] ((z : OnePoint ℂ), (N : ℂ)⁻¹)).1 ≠ ∞) ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦
        OnePoint.affineChart (skewConstAddMap^[N] ((z : OnePoint ℂ), (N : ℂ)⁻¹)).1)
      id atTop K ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦
        (OnePoint.affineChart (skewConstAddMap^[N] ((z : OnePoint ℂ), (N : ℂ)⁻¹)).1,
        (skewConstAddMap^[N] ((z : OnePoint ℂ), (N : ℂ)⁻¹)).2))
      (fun z ↦ (z, (0 : ℂ))) atTop K ∧
    (∀ z : OnePoint ℂ,
      Tendsto (fun N ↦ (skewConstAddMap^[N] (z, (N : ℂ)⁻¹)).2) atTop (𝓝 0)) := by
  have hid : ∀ N : ℕ, (id : ℂ → ℂ)^[N] (N : ℂ)⁻¹ = (N : ℂ)⁻¹ := fun _ ↦ by simp
  let θ : ℕ → ℕ → ℂ := fun N _ ↦ (N : ℂ)⁻¹
  let ε : ℕ → ℕ → ℂ := fun N _ ↦ ((N : ℂ)⁻¹) ^ 2
  have hfiber : ∀ {K' : Set ℂ}, IsCompact K' →
      let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
      (∀ᶠ N in atTop, ∀ z ∈ K',
        parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
      TendstoUniformlyOn
        (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
          (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ)))
        id atTop K' := fun {K'} hK' ↦ by
    refine thm_B_1 θ ε ⟨1, one_pos, Eventually.of_forall fun _ _ _ ↦ by simp [θ]⟩
      ⟨1, one_pos, Eventually.of_forall fun N _ _ ↦ ?_⟩ hK'
    simp [ε, inv_pow, one_div]
  exact skew_tendsto_of_fiber_base (fun _ ↦ id) (fun _ w ↦ w ^ 2) (fun _ ↦ id)
    (fun N ↦ (N : ℂ)⁻¹) θ ε
    (Eventually.of_forall fun N k _ ↦ by simp [θ])
    (Eventually.of_forall fun N k _ ↦ by simp [ε])
    hfiber (by simpa only [hid] using tendsto_natCast_inv_zero) hK

/-! ### Example 5: Alternating base with additive perturbation (`L1140–1162`) -/

/-- Skew-product map `G₁(z, w) = (exp(2πi (1 / N + w)) z / (1 - z) + w^2, -w)` with
alternating base and additive perturbation. -/
def skewAltAddMap (N : ℕ) : OnePoint ℂ × ℂ → OnePoint ℂ × ℂ :=
  parabolicSkewStep (fun w ↦ (N : ℂ)⁻¹ + w) id Neg.neg

theorem skewAltAddMap_def (N : ℕ) :
    skewAltAddMap N = parabolicSkewStep (fun w ↦ (N : ℂ)⁻¹ + w) id Neg.neg := by rfl

@[simp]
theorem skewAltAddMap_apply (N : ℕ) (p : OnePoint ℂ × ℂ) :
    skewAltAddMap N p =
      (parabolicPerturbGL (Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ)⁻¹ + p.2))) p.2
        (Complex.exp_ne_zero _) • p.1, -p.2) := by rfl

theorem skewAltAddMap_apply_coe (N : ℕ) {z : ℂ} (hz : z ≠ 1) (w : ℂ) :
    skewAltAddMap N ((z : OnePoint ℂ), w) =
      (((Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ)⁻¹ + w)) * z / (1 - z) + w ^ 2 : ℂ) :
        OnePoint ℂ), -w) := by
  rw [skewAltAddMap_def, parabolicSkewStep_apply_coe _ _ _ hz]
  simp only [id_eq]

/-- **Section 6, Example 5 (Alternating base with additive perturbation)**:
for `G₁(z, w) = (exp(2πi (1 / N + w)) z / (1 - z) + w^2, -w)` and `w₀ = -1 / N^2`,
`G₁^[N] (z, -1 / N^2) → (z, 0)` as `N → ∞`, uniformly on compact subsets `K ⊆ ℂ`. -/
theorem skewExmp_alternating_add {K : Set ℂ} (hK : IsCompact K) :
    let w₀ : ℕ → ℂ := fun N ↦ -((N : ℂ) ^ 2)⁻¹
    (∀ᶠ N in atTop, ∀ z ∈ K, ((skewAltAddMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1 ≠ ∞) ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦
        OnePoint.affineChart ((skewAltAddMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1)
      id atTop K ∧
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦
        (OnePoint.affineChart ((skewAltAddMap N)^[N] ((z : OnePoint ℂ), w₀ N)).1,
        ((skewAltAddMap N)^[N] ((z : OnePoint ℂ), w₀ N)).2))
      (fun z ↦ (z, (0 : ℂ))) atTop K ∧
    (∀ z : OnePoint ℂ,
      Tendsto (fun N ↦ ((skewAltAddMap N)^[N] (z, w₀ N)).2) atTop (𝓝 0)) := by
  intro w₀
  let θ : ℕ → ℕ → ℂ := fun N k ↦ (N : ℂ)⁻¹ + (-1 : ℂ) ^ k / (N : ℂ) ^ 2
  let ε : ℕ → ℕ → ℂ := fun N k ↦ (-1 : ℂ) ^ k / (N : ℂ) ^ 2
  let c : ℕ → ℕ → ℂ := fun _ k ↦ (-1 : ℂ) ^ k
  have hε_match : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      ε N k = (Neg.neg : ℂ → ℂ)^[k - 1] (w₀ N) := by
    refine Eventually.of_forall fun N k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [neg_iterate]
    dsimp only [ε, w₀]
    rw [div_eq_mul_inv, show (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k - 1 + 1) by congr 1; omega, pow_succ]
    ring
  have hθ_match : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 N,
      θ N k = (N : ℂ)⁻¹ + (Neg.neg : ℂ → ℂ)^[k - 1] (w₀ N) := by
    filter_upwards [hε_match] with N hN k hk
    simpa only [θ, ε] using congrArg ((N : ℂ)⁻¹ + ·) (hN k hk)
  have hfiber : ∀ {K' : Set ℂ}, IsCompact K' →
      let ρ N k := Complex.exp (2 * Real.pi * Complex.I * θ N k)
      (∀ᶠ N in atTop, ∀ z ∈ K',
        parabolicCompMap (ρ N) (ε N) (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ) ≠ ∞) ∧
      TendstoUniformlyOn
        (fun N (z : ℂ) ↦ OnePoint.affineChart (parabolicCompMap (ρ N) (ε N)
          (fun _ ↦ Complex.exp_ne_zero _) N (z : OnePoint ℂ)))
        id atTop K' := fun {K'} hK' ↦ by
    refine thm_B_2 θ ε c (Eventually.of_forall fun _ _ _ ↦ rfl) ⟨1, one_pos, ?_⟩
      ⟨1, one_pos, Eventually.of_forall fun N k _ ↦ ?_⟩ hK'
    · refine Eventually.of_forall fun N ↦ ⟨fun k _ ↦ ?_, fun k _ _ ↦ ?_⟩
      · simp [c]
      · have hzero : c N k + c N (k + 1) = 0 := by
          dsimp only [c]
          rw [pow_succ]
          ring
        rw [hzero, norm_zero]
        positivity
    · simp [ε]
  have hbase : Tendsto (fun N ↦ (Neg.neg : ℂ → ℂ)^[N] (w₀ N)) atTop (𝓝 0) := by
    simpa only [neg_iterate] using tendsto_neg_one_pow_mul_sq_inv_zero
  exact skew_tendsto_of_fiber_base (fun N w ↦ (N : ℂ)⁻¹ + w) (fun _ ↦ id) (fun _ ↦ Neg.neg)
    w₀ θ ε hθ_match hε_match hfiber hbase hK

end Papers.arxiv_2601_16311

end
