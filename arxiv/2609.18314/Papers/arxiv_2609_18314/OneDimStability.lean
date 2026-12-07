module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2609_18314.LocalStability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# One-Dimensional Stability and Instability of Frozen Adam Dynamics

One-dimensional specialization of the frozen linearized Adam
stability criterion from `Papers.arxiv_2609_18314.LocalStability`:

1. **Effective and critical learning rates**: `etaEff`, `etaCrit`, and exact equivalences
   `etaEff_gt_etaCrit_iff` and `etaEff_lt_etaCrit_iff` relating `η_{eff, t} ≷ η_{crit, t}` to
   `((1 - β₁) / (1 + β₁)) * (λ_t / (√v̂_t + ε)) ≷ 2 / η`.
2. **One-dimensional instability and stability**: `adam_instability_1d` (producing a real root
   `r < -1`, non-Schur-stability, and exponentially growing mode `r ^ t` whenever
   `η_{eff, t} > η_{crit, t}` and `λ_t = L''(x_t) > 0`) and `adam_stability_1d`
   (Schur stability whenever `η_{eff, t} < η_{crit, t}`).
3. **Concrete 1D witnesses**: `witness_adam_instability_1d` (`L(x) = 50 x^2`, `η = 1`, `β₁ = 0`,
   `v̂ = 0`, `ε = 1`) and `witness_adam_stability_1d` (`L(x) = x^2 / 2`, `η = 1/10`, `β₁ = 9/10`,
   `v̂ = 1`, `ε = 1`).

## Main declarations

- `Papers.arxiv_2609_18314.etaEff`, `Papers.arxiv_2609_18314.etaCrit`,
  `Papers.arxiv_2609_18314.etaEff_gt_etaCrit_iff`,
  `Papers.arxiv_2609_18314.etaEff_lt_etaCrit_iff`,
  `Papers.arxiv_2609_18314.adam_instability_1d`,
  `Papers.arxiv_2609_18314.adam_stability_1d`,
  `Papers.arxiv_2609_18314.witness_adam_instability_1d`,
  `Papers.arxiv_2609_18314.witness_adam_stability_1d`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{cor:adam-stability-1d}`: `etaEff`, `etaCrit`, `etaEff_gt_etaCrit_iff`,
  `etaEff_lt_etaCrit_iff`, `adam_instability_1d`, `adam_stability_1d`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open scoped Matrix

/-! ### One-dimensional specialization -/

/-- Effective learning rate `η_{eff, t} = η / (√v̂_t + ε)` in one dimension. -/
noncomputable def etaEff (η vHat ε : ℝ) : ℝ :=
  η / (Real.sqrt vHat + ε)

/-- Definitional unfolding of `etaEff`. -/
theorem etaEff_def (η vHat ε : ℝ) :
    etaEff η vHat ε = η / (Real.sqrt vHat + ε) := by rfl

/-- Critical learning rate `η_{crit, t} = 2 (1 + β₁) / ((1 - β₁) λ_t)` in one dimension. -/
noncomputable def etaCrit (β₁ lam : ℝ) : ℝ :=
  2 * (1 + β₁) / ((1 - β₁) * lam)

/-- Definitional unfolding of `etaCrit`. -/
theorem etaCrit_def (β₁ lam : ℝ) :
    etaCrit β₁ lam = 2 * (1 + β₁) / ((1 - β₁) * lam) := by rfl

/-- Equivalence between `η_{eff, t} > η_{crit, t}` and the 1D preconditioned eigenvalue
instability threshold `((1 - β₁) / (1 + β₁)) * (λ_t / (√v̂_t + ε)) > 2 / η`. -/
theorem etaEff_gt_etaCrit_iff {η vHat ε β₁ lam : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hlam : 0 < lam) :
    etaCrit β₁ lam < etaEff η vHat ε ↔
      2 / η < ((1 - β₁) / (1 + β₁)) * (lam / (Real.sqrt vHat + ε)) := by
  have hden1 : 0 < Real.sqrt vHat + ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have h1β : 0 < 1 + β₁ := by linarith
  have h1mβ : 0 < 1 - β₁ := sub_pos.mpr hβ1_1
  have hden2 : 0 < (1 - β₁) * lam := mul_pos h1mβ hlam
  rw [etaCrit_def, etaEff_def, div_lt_div_iff₀ hden2 hden1, div_mul_div_comm,
    div_lt_div_iff₀ hη (mul_pos h1β hden1)]
  constructor <;> intro h <;> nlinarith

/-- Equivalence between `η_{eff, t} < η_{crit, t}` and the 1D preconditioned eigenvalue
stability threshold `((1 - β₁) / (1 + β₁)) * (λ_t / (√v̂_t + ε)) < 2 / η`. -/
theorem etaEff_lt_etaCrit_iff {η vHat ε β₁ lam : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hlam : 0 < lam) :
    etaEff η vHat ε < etaCrit β₁ lam ↔
      ((1 - β₁) / (1 + β₁)) * (lam / (Real.sqrt vHat + ε)) < 2 / η := by
  have hden1 : 0 < Real.sqrt vHat + ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have h1β : 0 < 1 + β₁ := by linarith
  have h1mβ : 0 < 1 - β₁ := sub_pos.mpr hβ1_1
  have hden2 : 0 < (1 - β₁) * lam := mul_pos h1mβ hlam
  rw [etaCrit_def, etaEff_def, div_lt_div_iff₀ hden1 hden2, div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos h1β hden1) hη]
  constructor <;> intro h <;> nlinarith

private lemma oneD_maxRealEigenvalue_eq (vHat_t ε lam_t : ℝ) :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ lam_t
    let v : Fin 1 → ℝ := fun _ ↦ vHat_t
    IsGreatest
      {r : ℝ | (r : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner v ε * H))}
      (lam_t / (Real.sqrt vHat_t + ε)) := by
  intro H v
  have hDH_eq : adamPreconditioner v ε * H =
      Matrix.diagonal (fun _ : Fin 1 ↦ lam_t / (Real.sqrt vHat_t + ε)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [adamPreconditioner_def, H, v, div_eq_inv_mul]
  rw [hDH_eq]
  refine ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq, Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff]
    exact ⟨0, rfl⟩
  · rintro r hr
    rw [Set.mem_ofPred_eq, Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff] at hr
    obtain ⟨_, h⟩ := hr
    exact (Complex.ofReal_inj.mp h).ge

/-- **One-Dimensional Adam Instability**:
for a one-dimensional loss `L : ℝ → ℝ` with positive curvature `λ_t = iteratedDeriv 2 L x_t > 0`,
when `η_{eff, t} > η_{crit, t}`, the 1D frozen linearized Adam operator has a real eigenvalue
`r < -1` (hence is not Schur stable) and admits an exponentially growing eigenmode `r ^ t`. -/
theorem adam_instability_1d (L : ℝ → ℝ) (x_t vHat_t η β₁ ε : ℝ)
    (hη : 0 < η) (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hε : 0 < ε)
    (hcurv : 0 < iteratedDeriv 2 L x_t)
    (hinstab : etaCrit β₁ (iteratedDeriv 2 L x_t) < etaEff η vHat_t ε) :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ iteratedDeriv 2 L x_t
    let v : Fin 1 → ℝ := fun _ ↦ vHat_t
    ∃ r : ℝ, r < -1 ∧
      ¬ (adamFrozenLinearMatrix H v η β₁ ε).IsSchurStable ∧
      ∀ t : ℕ,
        (adamFrozenLinearMatrix H v η β₁ ε *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ r ^ (t + 1)) (fun _ : Fin 1 ↦ r ^ t)) (Sum.inl 0) =
          r ^ (t + 2) := by
  intro H v
  have hH : H.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j; fin_cases i; fin_cases j; rfl
  have hmax := oneD_maxRealEigenvalue_eq vHat_t ε (iteratedDeriv 2 L x_t)
  have hgt := (etaEff_gt_etaCrit_iff hη hε hβ1_0 hβ1_1 hcurv).mp hinstab
  obtain ⟨_, r, hr_lt, _, hnot_schur, u, hu_ne, htraj⟩ :=
    adam_local_instability_of_maxEigenvalue_gt H hH v hη hβ1_0 hβ1_1 hε hmax hgt
  have hu0 : u 0 ≠ 0 := fun h0 ↦ hu_ne (funext fun i ↦ by fin_cases i; exact h0)
  refine ⟨r, hr_lt, hnot_schur, fun t ↦ ?_⟩
  have ht := congr_fun (htraj t) (Sum.inl 0)
  have hvec_smul :
      Sum.elim ((r ^ (t + 1)) • u) ((r ^ t) • u) =
        (u 0) • Sum.elim (fun _ : Fin 1 ↦ r ^ (t + 1)) (fun _ : Fin 1 ↦ r ^ t) := by
    ext x; rcases x with i | i <;> fin_cases i <;> simp [mul_comm]
  rw [hvec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at ht
  simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul] at ht
  exact mul_left_cancel₀ hu0 (ht.trans (mul_comm _ _))

/-- **One-Dimensional Adam Local Stability**:
for `λ_t = iteratedDeriv 2 L x_t > 0`, when `η_{eff, t} < η_{crit, t}`, the 1D frozen linearized
Adam operator is Schur stable. -/
theorem adam_stability_1d (L : ℝ → ℝ) (x_t vHat_t η β₁ ε : ℝ)
    (hη : 0 < η) (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hε : 0 < ε)
    (hcurv : 0 < iteratedDeriv 2 L x_t)
    (hstab : etaEff η vHat_t ε < etaCrit β₁ (iteratedDeriv 2 L x_t)) :
    (adamFrozenLinearMatrix (Matrix.of fun _ _ : Fin 1 ↦ iteratedDeriv 2 L x_t)
      (fun _ : Fin 1 ↦ vHat_t) η β₁ ε).IsSchurStable := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ iteratedDeriv 2 L x_t
  have hH_pd : H.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j; fin_cases i; fin_cases j; rfl
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue, H, Matrix.of_apply,
        star_trivial]
      nlinarith [sq_pos_of_ne_zero hx0]
  exact adam_local_stability_of_maxEigenvalue_lt H hH_pd (fun _ ↦ vHat_t) hη hβ1_0 hβ1_1 hε
    (oneD_maxRealEigenvalue_eq vHat_t ε (iteratedDeriv 2 L x_t))
    ((etaEff_lt_etaCrit_iff hη hε hβ1_0 hβ1_1 hcurv).mp hstab)

/-! ### Positive and negative concrete witnesses -/

/-- Concrete 1D instability witness on `L(x) = 50 * x^2` at `x = 1` (`λ = 100`), with
`η = 1`, `β₁ = 0`, `v̂ = 0`, `ε = 1`: `η_eff = 1 > 1 / 50 = η_crit` triggers instability. -/
theorem witness_adam_instability_1d :
    let L : ℝ → ℝ := fun x ↦ 50 * x ^ 2
    ∃ r : ℝ, r < -1 ∧
      ¬ (adamFrozenLinearMatrix (Matrix.of fun _ _ : Fin 1 ↦ iteratedDeriv 2 L 1)
        (fun _ : Fin 1 ↦ (0 : ℝ)) 1 0 1).IsSchurStable := by
  intro L
  have hcurv : iteratedDeriv 2 L 1 = 100 := by
    have hd1 : deriv L = fun x : ℝ ↦ 100 * x := by
      ext x
      have h : HasDerivAt L (50 * ((2 : ℕ) * x ^ (2 - 1))) x :=
        (hasDerivAt_pow 2 x).const_mul (50 : ℝ)
      have hd := h.deriv
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
      rw [hd]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd2 : HasDerivAt (fun x : ℝ ↦ (100 : ℝ) * x) 100 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (100 : ℝ)
    exact hd2.deriv
  obtain ⟨r, hr, hns, _⟩ := adam_instability_1d L 1 0 1 0 1 zero_lt_one le_rfl zero_lt_one
    zero_lt_one (by rw [hcurv]; norm_num)
    (by rw [hcurv, etaCrit_def, etaEff_def]; norm_num)
  exact ⟨r, hr, hns⟩

/-- Concrete 1D stability witness on `L(x) = x^2 / 2` (`λ = 1`), with `η = 1 / 10`,
`β₁ = 9 / 10`, `v̂ = 1`, `ε = 1`: `η_eff = 1 / 20 < 38 = η_crit` guarantees Schur stability. -/
theorem witness_adam_stability_1d :
    let L : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    (adamFrozenLinearMatrix (Matrix.of fun _ _ : Fin 1 ↦ iteratedDeriv 2 L 1)
      (fun _ : Fin 1 ↦ (1 : ℝ)) (1 / 10) (9 / 10) 1).IsSchurStable := by
  intro L
  have hcurv : iteratedDeriv 2 L 1 = 1 := by
    have hd1 : deriv L = fun x : ℝ ↦ x := by
      ext x
      have h : HasDerivAt L x x := by
        simpa [L] using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      exact h.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (hasDerivAt_id (1 : ℝ)).deriv
  exact adam_stability_1d L 1 1 (1 / 10) (9 / 10) 1 (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (by rw [hcurv]; norm_num)
    (by rw [hcurv, etaEff_def, etaCrit_def]; norm_num)

end Papers.arxiv_2609_18314
