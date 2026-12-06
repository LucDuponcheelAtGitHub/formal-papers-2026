/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11311.Defs
public import Papers.arxiv_2609_11311.ViscosityOperators
public import Papers.arxiv_2609_11311.ComparisonPrinciple
public import Papers.arxiv_2609_11311.PerronEnvelopes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# Upper and Lower Perron Classes and Perron Solutions

Formalization of Section 3.2 of Fejne (`arXiv:2609.11311`):
* Constant viscosity solutions and basic closure properties (`isViscositySubsol_const`,
  `isViscositySupersol_const`, `isViscositySol_const`, `isViscositySubsol_const_add_smul`,
  `isViscositySupersol_const_add_smul`, `isViscositySubsol_sup`).
* Definition 3.2: the upper and lower Perron classes
  `perronUpperClass` ($\mathcal{U}_g$), `perronLowerClass` ($\mathcal{L}_g$) and the upper and
  lower Perron solutions `upperPerronSol` ($\overline{H}_g$), `lowerPerronSol` ($\underline{H}_g$).
* Lemma 3.3: equality of `lowerPerronSol` and `upperPerronSol` with
  the suprema/infima over the boundary-attaining subclasses `perronLowerClassEq`
  ($\tilde{\mathcal{L}}_g$) and `perronUpperClassEq` ($\tilde{\mathcal{U}}_g$), ordering
  `lowerPerronSol ≤ upperPerronSol`, uniform bounds, and boundary attainment on
  $D_\Omega \setminus \Omega$.
* Lemma 3.4: viscosity supersolution / subsolution property of the
  lower / upper Perron envelopes.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_11311

section ConstantAndClosure

variable {n : ℕ}

/-- Every constant function $u \equiv c$ is a viscosity subsolution of
$\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$. -/
theorem isViscositySubsol_const {α : ℝ} (hα0 : 0 < α)
    (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (c : ℝ) :
    IsViscositySubsol α Ω 0 (fun _ ↦ c) := by
  refine ⟨upperSemicontinuousOn_const,
    hasSubAlphaGrowth_of_bdd hα0 (M := |c|) (fun _ _ _ ↦ le_rfl), ?_⟩
  intro x₀ t₀ _ N I _ hI hxI _ φ hφ heq hle hSN
  have hmin : IsLocalMin (fun t ↦ φ (x₀, t)) t₀ := by
    refine Filter.eventually_of_mem (hI.mem_nhds hxI.2) fun t ht ↦ ?_
    simpa [heq] using hle (x₀, t) ⟨hxI.1, ht⟩
  have hderiv : deriv (fun t ↦ φ (x₀, t)) t₀ = 0 :=
    IsLocalMin.deriv_eq_zero (f := fun t ↦ φ (x₀, t)) hmin
  have hlap : 0 ≤ nonlocalInfLap α (patchTestFun (fun _ ↦ c) N I φ) x₀ t₀ := by
    by_cases hn : n = 0
    · subst hn; simp [nonlocalInfLap_zero_dim]
    · obtain ⟨y₀, hy₀⟩ := nonempty_ne_point (Nat.pos_of_ne_zero hn) x₀
      have h0 : patchTestFun (fun _ ↦ c) N I φ (x₀, t₀) = c := by
        rw [patchTestFun_of_mem hxI, heq]
      have hnonneg : ∀ y,
          0 ≤ (patchTestFun (fun _ ↦ c) N I φ (y, t₀) -
            patchTestFun (fun _ ↦ c) N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α := by
        intro y
        rw [h0]
        refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) α)
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
          linarith [hle (y, t₀) ⟨hyN, hxI.2⟩]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          linarith
      rw [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def]
      have hpos : 0 ≤ sSup ((fun y ↦ (patchTestFun (fun _ ↦ c) N I φ (y, t₀) -
          patchTestFun (fun _ ↦ c) N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) :=
        (hnonneg y₀).trans (le_csSup hSN ⟨y₀, hy₀, rfl⟩)
      have hneg : 0 ≤ sInf ((fun y ↦ (patchTestFun (fun _ ↦ c) N I φ (y, t₀) -
          patchTestFun (fun _ ↦ c) N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
        refine le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_
        rintro _ ⟨y, _, rfl⟩
        exact hnonneg y
      linarith
  linarith

/-- Every constant function $v \equiv c$ is a viscosity supersolution of
$\partial_t v - (\mathcal{L}_\infty)^\alpha v = 0$ in $\Omega$. -/
theorem isViscositySupersol_const {α : ℝ} (hα0 : 0 < α)
    (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (c : ℝ) :
    IsViscositySupersol α Ω 0 (fun _ ↦ c) := by
  rw [isViscositySupersol_def, neg_zero]
  exact isViscositySubsol_const hα0 Ω (-c)

/-- Every constant function $u \equiv c$ is a viscosity solution of
$\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$. -/
theorem isViscositySol_const {α : ℝ} (hα0 : 0 < α)
    (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (c : ℝ) :
    IsViscositySol α Ω 0 (fun _ ↦ c) :=
  ⟨isViscositySubsol_const hα0 Ω c, isViscositySupersol_const hα0 Ω c⟩

/-- Positive scalar multiples and constant shifts preserve viscosity subsolutions. -/
theorem isViscositySubsol_const_add_smul {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub : IsViscositySubsol α Ω 0 u) (c : ℝ) {m : ℝ} (hm : 0 < m) :
    IsViscositySubsol α Ω 0 (fun p ↦ c + m * u p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp b hb
    have h1 := hsub.1 p hp ((b - c) / m) (by dsimp only at hb ⊢; rw [lt_div_iff₀ hm]; linarith)
    exact h1.mono fun q hq ↦ by dsimp only at hq ⊢; rw [lt_div_iff₀ hm] at hq; linarith
  · obtain ⟨C, hC_pos, β, hβ0, hβα, hC⟩ := hsub.2.1
    refine ⟨|c| + m * C + 1, by positivity, β, hβ0, hβα, fun x t ht ↦ ?_⟩
    have h1 : |c + m * u (x, t)| ≤ |c| + m * |u (x, t)| := by
      simpa [abs_mul, abs_of_pos hm] using abs_add_le c (m * u (x, t))
    have h2 : |u (x, t)| ≤ C * (1 + ‖x‖ ^ β) := hC x t ht
    have h3 : (0 : ℝ) ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) β
    have h4 : (0 : ℝ) ≤ (|c| + 1) * ‖x‖ ^ β := mul_nonneg (by positivity) h3
    dsimp only
    calc |c + m * u (x, t)|
        ≤ |c| + m * |u (x, t)| := h1
      _ ≤ |c| + m * (C * (1 + ‖x‖ ^ β)) := by gcongr
      _ ≤ (|c| + m * C + 1) * (1 + ‖x‖ ^ β) := by linarith
  · intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
    let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ (φ p - c) / m
    have hψ_cd : ContDiffOn ℝ 1 ψ (N ×ˢ I) := by
      have heq_mul : ψ = fun p ↦ (φ p - c) * m⁻¹ := by ext p; simp [ψ, div_eq_mul_inv]
      rw [heq_mul]
      exact ContDiffOn.mul (ContDiffOn.sub hφ contDiffOn_const) contDiffOn_const
    have hψ_eq : ψ (x₀, t₀) = u (x₀, t₀) := by
      dsimp [ψ]; rw [heq]; field_simp [hm.ne']; ring
    have hψ_le : ∀ p ∈ N ×ˢ I, u p ≤ ψ p := by
      intro p hp
      dsimp [ψ]
      rw [le_div_iff₀ hm]
      linarith [hle p hp]
    have hSN_ψ : BddAbove ((fun y ↦ (patchTestFun u N I ψ (y, t₀) -
        patchTestFun u N I ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      obtain ⟨Mb, hMb⟩ := hSN
      refine ⟨Mb / m, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hMb ⟨y, hy, rfl⟩
      dsimp only at h1
      rw [patchTestFun_of_mem hxI] at h1 ⊢
      have hq : (patchTestFun u N I ψ (y, t₀) - ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α =
          ((patchTestFun (fun p ↦ c + m * u p) N I φ (y, t₀) - φ (x₀, t₀)) /
            ‖x₀ - y‖ ^ α) / m := by
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
          dsimp [ψ]; field_simp [hm.ne']
          ring
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          dsimp [ψ]; field_simp [hm.ne']; ring
      dsimp only
      rw [hq]
      exact div_le_div_of_nonneg_right h1 hm.le
    have hsub_u := hsub.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ ψ hψ_cd hψ_eq hψ_le hSN_ψ
    have hderiv_ψ : deriv (fun t ↦ ψ (x₀, t)) t₀ =
        (deriv (fun t ↦ φ (x₀, t)) t₀) / m := by
      have heq_t : (fun t ↦ ψ (x₀, t)) = fun t ↦ (φ (x₀, t) - c) / m := by ext t; simp [ψ]
      rw [heq_t, deriv_div_const, deriv_sub_const]
    have hlap_ψ : nonlocalInfLap α (patchTestFun u N I ψ) x₀ t₀ =
        nonlocalInfLap α (patchTestFun (fun p ↦ c + m * u p) N I φ) x₀ t₀ / m := by
      by_cases hn : n = 0
      · subst hn; simp [nonlocalInfLap_zero_dim]
      · have hq : ∀ y,
            (patchTestFun u N I ψ (y, t₀) - patchTestFun u N I ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α =
            m⁻¹ • ((patchTestFun (fun p ↦ c + m * u p) N I φ (y, t₀) -
              patchTestFun (fun p ↦ c + m * u p) N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) := by
          intro y
          rw [patchTestFun_of_mem hxI, patchTestFun_of_mem hxI, smul_eq_mul]
          by_cases hyN : y ∈ N
          · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
            dsimp [ψ]; field_simp [hm.ne']; ring
          · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1),
              patchTestFun_of_notMem (fun h ↦ hyN h.1)]
            dsimp [ψ]; field_simp [hm.ne']; ring
        rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
          nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
        set S := ((fun y ↦ (patchTestFun (fun p ↦ c + m * u p) N I φ (y, t₀) -
            patchTestFun (fun p ↦ c + m * u p) N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) ''
              {y | y ≠ x₀})
        set Sψ := ((fun y ↦ (patchTestFun u N I ψ (y, t₀) -
            patchTestFun u N I ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀})
        obtain ⟨y₀, hy₀⟩ := nonempty_ne_point (Nat.pos_of_ne_zero hn) x₀
        have hS_ne : S.Nonempty := ⟨_, y₀, hy₀, rfl⟩
        have hsSup_eq : sSup Sψ = m⁻¹ * sSup S := by
          refine le_antisymm (csSup_le ⟨_, y₀, hy₀, rfl⟩ ?_) ?_
          · rintro _ ⟨y, hy, rfl⟩
            dsimp only
            rw [hq y, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (le_csSup hSN ⟨y, hy, rfl⟩) (inv_nonneg.2 hm.le)
          · rw [← le_div_iff₀' (inv_pos.2 hm), div_inv_eq_mul]
            refine csSup_le hS_ne ?_
            rintro _ ⟨y, hy, rfl⟩
            have h1 := le_csSup hSN_ψ ⟨y, hy, rfl⟩
            dsimp only at h1 ⊢
            rw [hq y, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀' hm] at h1
            linarith
        have hsInf_eq : sInf Sψ = m⁻¹ * sInf S := by
          by_cases hS_bddB : BddBelow S
          · have hSψ_bddB : BddBelow Sψ := by
              obtain ⟨Lb, hLb⟩ := hS_bddB
              refine ⟨m⁻¹ * Lb, ?_⟩
              rintro _ ⟨y, hy, rfl⟩
              dsimp only
              rw [hq y, smul_eq_mul]
              exact mul_le_mul_of_nonneg_left (hLb ⟨y, hy, rfl⟩) (inv_nonneg.2 hm.le)
            refine le_antisymm ?_ (le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_)
            · rw [← div_le_iff₀' (inv_pos.2 hm), div_inv_eq_mul]
              refine le_csInf hS_ne ?_
              rintro _ ⟨y, hy, rfl⟩
              have h1 := csInf_le hSψ_bddB ⟨y, hy, rfl⟩
              dsimp only at h1 ⊢
              rw [hq y, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀' hm] at h1
              linarith
            · rintro _ ⟨y, hy, rfl⟩
              dsimp only
              rw [hq y, smul_eq_mul]
              exact mul_le_mul_of_nonneg_left (csInf_le hS_bddB ⟨y, hy, rfl⟩) (inv_nonneg.2 hm.le)
          · have hSψ_not_bddB : ¬ BddBelow Sψ := by
              rintro ⟨Lb, hLb⟩
              refine hS_bddB ⟨m * Lb, ?_⟩
              rintro _ ⟨y, hy, rfl⟩
              have h1 := hLb ⟨y, hy, rfl⟩
              dsimp only at h1 ⊢
              rw [hq y, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀' hm] at h1
              linarith
            rw [Real.sInf_of_not_bddBelow hSψ_not_bddB, Real.sInf_of_not_bddBelow hS_bddB, mul_zero]
        rw [hsSup_eq, hsInf_eq]
        ring
    rw [hderiv_ψ, hlap_ψ, ← sub_div, div_le_iff₀ hm, zero_mul] at hsub_u
    exact hsub_u

/-- Positive scalar multiples and constant shifts preserve viscosity supersolutions. -/
theorem isViscositySupersol_const_add_smul {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsup : IsViscositySupersol α Ω 0 v) (c : ℝ) {m : ℝ} (hm : 0 < m) :
    IsViscositySupersol α Ω 0 (fun p ↦ c + m * v p) := by
  rw [isViscositySupersol_def, neg_zero] at hsup ⊢
  have heq : -(fun p ↦ c + m * v p) = fun p ↦ (-c) + m * (-v) p := by ext p; simp; ring
  rw [heq]
  exact isViscositySubsol_const_add_smul hsup (-c) hm

/-- The pointwise maximum of two viscosity subsolutions is a viscosity subsolution. -/
theorem isViscositySubsol_sup {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub₁ : IsViscositySubsol α Ω 0 u₁) (hsub₂ : IsViscositySubsol α Ω 0 u₂) :
    IsViscositySubsol α Ω 0 (fun p ↦ max (u₁ p) (u₂ p)) := by
  rw [isViscositySubsol_iff_strict hα0 hα1.le hopen hbdd 0 _]
  refine ⟨hsub₁.1.sup hsub₂.1, ?_, ?_⟩
  · obtain ⟨C₁, hC₁_pos, β₁, hβ₁0, hβ₁, hC₁⟩ := hsub₁.2.1
    obtain ⟨C₂, hC₂_pos, β₂, hβ₂0, hβ₂, hC₂⟩ := hsub₂.2.1
    let C := max (max C₁ C₂) 0
    let β := max (max β₁ β₂) 0
    refine ⟨2 * C + 1, by positivity, β, le_max_of_le_left (le_max_of_le_left hβ₁0),
      max_lt (max_lt hβ₁ hβ₂) hα0, fun x t ht ↦ ?_⟩
    have hx_le : 1 + ‖x‖ ^ β₁ ≤ 2 * (1 + ‖x‖ ^ β) ∧ 1 + ‖x‖ ^ β₂ ≤ 2 * (1 + ‖x‖ ^ β) := by
      have h3 : (0 : ℝ) ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) β
      by_cases hx1 : ‖x‖ ≤ 1
      · have h1 : ‖x‖ ^ β₁ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hx1 hβ₁0
        have h2 : ‖x‖ ^ β₂ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hx1 hβ₂0
        exact ⟨by linarith, by linarith⟩
      · push Not at hx1
        have h1 : ‖x‖ ^ β₁ ≤ ‖x‖ ^ β :=
          Real.rpow_le_rpow_of_exponent_le hx1.le ((le_max_left β₁ β₂).trans (le_max_left _ _))
        have h2 : ‖x‖ ^ β₂ ≤ ‖x‖ ^ β :=
          Real.rpow_le_rpow_of_exponent_le hx1.le ((le_max_right β₁ β₂).trans (le_max_left _ _))
        exact ⟨by linarith, by linarith⟩
    have hxβ0 : (0 : ℝ) ≤ 1 + ‖x‖ ^ β := by linarith [Real.rpow_nonneg (norm_nonneg x) β]
    have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
    have hC₂_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
    have hb₁ : |u₁ (x, t)| ≤ (2 * C + 1) * (1 + ‖x‖ ^ β) :=
      (hC₁ x t ht).trans (by nlinarith)
    have hb₂ : |u₂ (x, t)| ≤ (2 * C + 1) * (1 + ‖x‖ ^ β) :=
      (hC₂ x t ht).trans (by nlinarith)
    exact abs_max_le_max_abs_abs.trans (max_le hb₁ hb₂)
  · intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
    have hle' : ∀ p ∈ N ×ˢ I, max (u₁ p) (u₂ p) ≤ φ p := by
      intro p hp
      by_cases hp0 : p = (x₀, t₀)
      · rw [hp0, ← heq]
      · exact (hle p hp hp0).le
    rcases le_total (u₂ (x₀, t₀)) (u₁ (x₀, t₀)) with h12 | h21
    · have hm1 : max (u₁ (x₀, t₀)) (u₂ (x₀, t₀)) = u₁ (x₀, t₀) := max_eq_left h12
      have hSN₁ : BddAbove ((fun y ↦ (patchTestFun u₁ N I φ (y, t₀) -
          patchTestFun u₁ N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
        obtain ⟨Mb, hMb⟩ := hSN
        refine ⟨Mb, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hMb ⟨y, hy, rfl⟩
        dsimp only at h1
        rw [patchTestFun_of_mem hxI] at h1 ⊢
        refine (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)).trans h1
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          linarith [le_max_left (u₁ (y, t₀)) (u₂ (y, t₀))]
      have hsub := hsub₁.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ (heq.trans hm1)
        (fun p hp ↦ (le_max_left _ _).trans (hle' p hp)) hSN₁
      have hbnd₁ := bdd_diffQuot_of_subsol_touch hα0 hα1 hopen hbdd hsub₁ hΩ hN hI hxI hsubΩ
        hφ (heq.trans hm1) (fun p hp ↦ (le_max_left _ _).trans (hle' p hp))
      have hbnd₁' : BddBelow ((fun y ↦ (patchTestFun u₁ N I φ (y, t₀) -
          patchTestFun u₁ N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
        obtain ⟨L0, hL0⟩ := hbnd₁.2
        refine ⟨L0, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        refine (hL0 ⟨y, hy, rfl⟩).trans ?_
        rw [patchTestFun_of_mem hxI, heq, hm1]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
          linarith [(le_max_left (u₁ (y, t₀)) (u₂ (y, t₀))).trans (hle' (y, t₀) ⟨hyN, hxI.2⟩)]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      have hlap_mono : nonlocalInfLap α (patchTestFun u₁ N I φ) x₀ t₀ ≤
          nonlocalInfLap α (patchTestFun (fun p ↦ max (u₁ p) (u₂ p)) N I φ) x₀ t₀ := by
        refine nonlocalInfLap_le_of_pointwise_le
          (by rw [patchTestFun_of_mem hxI, patchTestFun_of_mem hxI]) (fun y ↦ ?_)
          hbnd₁' hSN
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          exact le_max_left _ _
      linarith
    · have hm2 : max (u₁ (x₀, t₀)) (u₂ (x₀, t₀)) = u₂ (x₀, t₀) := max_eq_right h21
      have hSN₂ : BddAbove ((fun y ↦ (patchTestFun u₂ N I φ (y, t₀) -
          patchTestFun u₂ N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
        obtain ⟨Mb, hMb⟩ := hSN
        refine ⟨Mb, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hMb ⟨y, hy, rfl⟩
        dsimp only at h1
        rw [patchTestFun_of_mem hxI] at h1 ⊢
        refine (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)).trans h1
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          linarith [le_max_right (u₁ (y, t₀)) (u₂ (y, t₀))]
      have hsub := hsub₂.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ (heq.trans hm2)
        (fun p hp ↦ (le_max_right _ _).trans (hle' p hp)) hSN₂
      have hbnd₂ := bdd_diffQuot_of_subsol_touch hα0 hα1 hopen hbdd hsub₂ hΩ hN hI hxI hsubΩ
        hφ (heq.trans hm2) (fun p hp ↦ (le_max_right _ _).trans (hle' p hp))
      have hbnd₂' : BddBelow ((fun y ↦ (patchTestFun u₂ N I φ (y, t₀) -
          patchTestFun u₂ N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
        obtain ⟨L0, hL0⟩ := hbnd₂.2
        refine ⟨L0, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        refine (hL0 ⟨y, hy, rfl⟩).trans ?_
        rw [patchTestFun_of_mem hxI, heq, hm2]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
          linarith [(le_max_right (u₁ (y, t₀)) (u₂ (y, t₀))).trans (hle' (y, t₀) ⟨hyN, hxI.2⟩)]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      have hlap_mono : nonlocalInfLap α (patchTestFun u₂ N I φ) x₀ t₀ ≤
          nonlocalInfLap α (patchTestFun (fun p ↦ max (u₁ p) (u₂ p)) N I φ) x₀ t₀ := by
        refine nonlocalInfLap_le_of_pointwise_le
          (by rw [patchTestFun_of_mem hxI, patchTestFun_of_mem hxI]) (fun y ↦ ?_)
          hbnd₂' hSN
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          exact le_max_right _ _
      linarith

end ConstantAndClosure

section PerronClasses

variable {n : ℕ}

/-- For a bounded open set $\Omega$, $\partial \Omega \subseteq D_\Omega \setminus \Omega$. -/
theorem frontier_subset_parabolicDomain_diff {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    frontier Ω ⊆ parabolicDomain Ω \ Ω := by
  have hcl : closure Ω ⊆ parabolicDomain Ω :=
    (isClosed_univ.prod isClosed_Icc).closure_subset_iff.2 (subset_parabolicDomain hopen hbdd)
  intro p hp
  rw [frontier_eq_closure_inter_closure, hopen.isClosed_compl.closure_eq] at hp
  exact ⟨hcl hp.1, hp.2⟩

/-- For a nonempty bounded open set $\Omega$, $(0, T_0) \in D_\Omega \setminus \Omega$. -/
theorem bottom_origin_mem_parabolicDomain_diff {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    (0, timeInf Ω) ∈ parabolicDomain Ω \ Ω := by
  have hT := timeInf_lt_timeSup hne hopen hbdd
  refine ⟨⟨trivial, ⟨le_rfl, hT.le⟩⟩, fun hΩ ↦ ?_⟩
  have h1 := (subset_spatialProj_prod_Ioo hopen hbdd hΩ).2.1
  linarith

/-- Definition 3.2: Upper Perron class $\mathcal{U}_g$ of
bounded continuous-in-$\Omega$ viscosity supersolutions $v$ satisfying
$\liminf_{\xi \to \xi_0, \xi \in \Omega} v(\xi) \ge g(\xi_0)$ on $\partial \Omega$ and
$v \ge g$ on $D_\Omega \setminus \Omega$. -/
@[nolint defsWithUnderscore]
def perronUpperClass (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
  {v | (∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |v p| ≤ M) ∧
    IsViscositySupersol α Ω 0 v ∧
    ContinuousOn v Ω ∧
    (∀ ξ₀ ∈ frontier Ω, g ξ₀ ≤ Filter.liminf v (𝓝[Ω] ξ₀)) ∧
    (∀ p ∈ parabolicDomain Ω \ Ω, g p ≤ v p)}

/-- Definition 3.2: Lower Perron class $\mathcal{L}_g$ of
bounded continuous-in-$\Omega$ viscosity subsolutions $u$ satisfying
$\limsup_{\xi \to \xi_0, \xi \in \Omega} u(\xi) \le g(\xi_0)$ on $\partial \Omega$ and
$u \le g$ on $D_\Omega \setminus \Omega$. -/
@[nolint defsWithUnderscore]
def perronLowerClass (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
  {u | (∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |u p| ≤ M) ∧
    IsViscositySubsol α Ω 0 u ∧
    ContinuousOn u Ω ∧
    (∀ ξ₀ ∈ frontier Ω, Filter.limsup u (𝓝[Ω] ξ₀) ≤ g ξ₀) ∧
    (∀ p ∈ parabolicDomain Ω \ Ω, u p ≤ g p)}

/-- Boundary-attaining subclass $\tilde{\mathcal{U}}_g = \{v \in \mathcal{U}_g : v = g \text{ on }
D_\Omega \setminus \Omega\}$ from Lemma 3.3. -/
@[nolint defsWithUnderscore]
def perronUpperClassEq (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
  {v ∈ perronUpperClass α Ω g | ∀ p ∈ parabolicDomain Ω \ Ω, v p = g p}

/-- Boundary-attaining subclass $\tilde{\mathcal{L}}_g = \{u \in \mathcal{L}_g : u = g \text{ on }
D_\Omega \setminus \Omega\}$ from Lemma 3.3. -/
@[nolint defsWithUnderscore]
def perronLowerClassEq (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
  {u ∈ perronLowerClass α Ω g | ∀ p ∈ parabolicDomain Ω \ Ω, u p = g p}

theorem mem_perronUpperClass_iff {α : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {g v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    v ∈ perronUpperClass α Ω g ↔
      (∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |v p| ≤ M) ∧
        IsViscositySupersol α Ω 0 v ∧
        ContinuousOn v Ω ∧
        (∀ ξ₀ ∈ frontier Ω, g ξ₀ ≤ Filter.liminf v (𝓝[Ω] ξ₀)) ∧
        (∀ p ∈ parabolicDomain Ω \ Ω, g p ≤ v p) :=
  Iff.rfl

theorem mem_perronLowerClass_iff {α : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {g u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    u ∈ perronLowerClass α Ω g ↔
      (∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |u p| ≤ M) ∧
        IsViscositySubsol α Ω 0 u ∧
        ContinuousOn u Ω ∧
        (∀ ξ₀ ∈ frontier Ω, Filter.limsup u (𝓝[Ω] ξ₀) ≤ g ξ₀) ∧
        (∀ p ∈ parabolicDomain Ω \ Ω, u p ≤ g p) :=
  Iff.rfl

theorem mem_perronUpperClassEq_iff {α : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {g v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    v ∈ perronUpperClassEq α Ω g ↔
      v ∈ perronUpperClass α Ω g ∧ ∀ p ∈ parabolicDomain Ω \ Ω, v p = g p :=
  Iff.rfl

theorem mem_perronLowerClassEq_iff {α : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {g u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    u ∈ perronLowerClassEq α Ω g ↔
      u ∈ perronLowerClass α Ω g ∧ ∀ p ∈ parabolicDomain Ω \ Ω, u p = g p :=
  Iff.rfl

/-- Upper Perron solution $\overline{H}_g(z) = \inf_{v \in \mathcal{U}_g} v(z)$
(Definition 3.2). -/
@[nolint defsWithUnderscore]
def upperPerronSol (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  pointwiseInfFun (perronUpperClass α Ω g)

theorem upperPerronSol_def (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    upperPerronSol α Ω g = pointwiseInfFun (perronUpperClass α Ω g) := by
  rfl

/-- Lower Perron solution $\underline{H}_g(z) = \sup_{u \in \mathcal{L}_g} u(z)$
(Definition 3.2). -/
@[nolint defsWithUnderscore]
def lowerPerronSol (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  pointwiseSupFun (perronLowerClass α Ω g)

theorem lowerPerronSol_def (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    lowerPerronSol α Ω g = pointwiseSupFun (perronLowerClass α Ω g) := by
  rfl

/-- Semicontinuous reduced-boundary upper Perron class $\mathcal{U}_g^{\mathrm{lsc}}$ of bounded
lower semicontinuous viscosity supersolutions $v$ satisfying
$\liminf_{\xi \to \xi_0, \xi \in \Omega} v(\xi) \ge g(\xi_0)$ on $\partial_p \Omega$ and
$v \ge g$ on $D_\Omega \setminus \Omega$. -/
@[nolint defsWithUnderscore]
def perronUpperClassIco (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
  {v | (∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |v p| ≤ M) ∧
    IsViscositySupersol α Ω 0 v ∧
    LowerSemicontinuousOn v Ω ∧
    (∀ ξ₀ ∈ reducedBoundary Ω, g ξ₀ ≤ Filter.liminf v (𝓝[Ω] ξ₀)) ∧
    (∀ p ∈ parabolicDomain Ω \ Ω, g p ≤ v p)}

/-- Semicontinuous reduced-boundary lower Perron class $\mathcal{L}_g^{\mathrm{usc}}$ of bounded
upper semicontinuous viscosity subsolutions $u$ satisfying
$\limsup_{\xi \to \xi_0, \xi \in \Omega} u(\xi) \le g(\xi_0)$ on $\partial_p \Omega$ and
$u \le g$ on $D_\Omega \setminus \Omega$. -/
@[nolint defsWithUnderscore]
def perronLowerClassIco (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
  {u | (∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |u p| ≤ M) ∧
    IsViscositySubsol α Ω 0 u ∧
    UpperSemicontinuousOn u Ω ∧
    (∀ ξ₀ ∈ reducedBoundary Ω, Filter.limsup u (𝓝[Ω] ξ₀) ≤ g ξ₀) ∧
    (∀ p ∈ parabolicDomain Ω \ Ω, u p ≤ g p)}

theorem mem_perronUpperClassIco_iff {α : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {g v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    v ∈ perronUpperClassIco α Ω g ↔
      (∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |v p| ≤ M) ∧
        IsViscositySupersol α Ω 0 v ∧
        LowerSemicontinuousOn v Ω ∧
        (∀ ξ₀ ∈ reducedBoundary Ω, g ξ₀ ≤ Filter.liminf v (𝓝[Ω] ξ₀)) ∧
        (∀ p ∈ parabolicDomain Ω \ Ω, g p ≤ v p) :=
  Iff.rfl

theorem mem_perronLowerClassIco_iff {α : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {g u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    u ∈ perronLowerClassIco α Ω g ↔
      (∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |u p| ≤ M) ∧
        IsViscositySubsol α Ω 0 u ∧
        UpperSemicontinuousOn u Ω ∧
        (∀ ξ₀ ∈ reducedBoundary Ω, Filter.limsup u (𝓝[Ω] ξ₀) ≤ g ξ₀) ∧
        (∀ p ∈ parabolicDomain Ω \ Ω, u p ≤ g p) :=
  Iff.rfl

/-- Upper Perron envelope $\overline{H}_g^{\mathrm{lsc}} = \inf \mathcal{U}_g^{\mathrm{lsc}}$. -/
@[nolint defsWithUnderscore]
def upperPerronSolIco (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  pointwiseInfFun (perronUpperClassIco α Ω g)

theorem upperPerronSolIco_def (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    upperPerronSolIco α Ω g = pointwiseInfFun (perronUpperClassIco α Ω g) := by
  rfl

/-- Lower Perron envelope $\underline{H}_g^{\mathrm{usc}} = \sup \mathcal{L}_g^{\mathrm{usc}}$. -/
@[nolint defsWithUnderscore]
def lowerPerronSolIco (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  pointwiseSupFun (perronLowerClassIco α Ω g)

theorem lowerPerronSolIco_def (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    lowerPerronSolIco α Ω g = pointwiseSupFun (perronLowerClassIco α Ω g) := by
  rfl

theorem perronUpperClass_subset_perronUpperClassIco {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    perronUpperClass α Ω g ⊆ perronUpperClassIco α Ω g :=
  fun _ hv ↦ ⟨hv.1, hv.2.1, hv.2.2.1.lowerSemicontinuousOn,
    fun ξ₀ hξ₀ ↦ hv.2.2.2.1 ξ₀ hξ₀.1, hv.2.2.2.2⟩

theorem perronLowerClass_subset_perronLowerClassIco {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    perronLowerClass α Ω g ⊆ perronLowerClassIco α Ω g :=
  fun _ hu ↦ ⟨hu.1, hu.2.1, hu.2.2.1.upperSemicontinuousOn,
    fun ξ₀ hξ₀ ↦ hu.2.2.2.1 ξ₀ hξ₀.1, hu.2.2.2.2⟩

/-- Constant lower bound $-M_g$ belongs to `perronLowerClass`. -/
theorem const_neg_mem_perronLowerClass {α : ℝ} (hα0 : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g) :
    (fun _ ↦ -M_g) ∈ perronLowerClass α Ω g := by
  refine ⟨⟨|M_g|, fun _ _ ↦ by simp⟩, isViscositySubsol_const hα0 Ω (-M_g),
    continuousOn_const, fun ξ₀ hξ₀ ↦ ?_, fun p hp ↦ ?_⟩
  · have hcompl := frontier_subset_parabolicDomain_diff hopen hbdd hξ₀
    have hle_g : -M_g ≤ g ξ₀ := (abs_le.1 (hg_bdd ξ₀ hcompl)).1
    have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1
    rw [Filter.limsup_const]
    exact hle_g
  · exact (abs_le.1 (hg_bdd p hp)).1

/-- Constant upper bound $M_g$ belongs to `perronUpperClass`. -/
theorem const_mem_perronUpperClass {α : ℝ} (hα0 : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g) :
    (fun _ ↦ M_g) ∈ perronUpperClass α Ω g := by
  refine ⟨⟨|M_g|, fun _ _ ↦ by simp⟩, isViscositySupersol_const hα0 Ω M_g,
    continuousOn_const, fun ξ₀ hξ₀ ↦ ?_, fun p hp ↦ ?_⟩
  · have hcompl := frontier_subset_parabolicDomain_diff hopen hbdd hξ₀
    have hge_g : g ξ₀ ≤ M_g := (abs_le.1 (hg_bdd ξ₀ hcompl)).2
    have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1
    rw [Filter.liminf_const]
    exact hge_g
  · exact (abs_le.1 (hg_bdd p hp)).2

/-- Boundary modification $\tilde{u}$ equal to $u$ in $\Omega$ and $g$ on $\Omega^c$
(Lemma 3.3). -/
@[nolint defsWithUnderscore]
def bdyModifyLower (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (u g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  @ite _ (p ∈ Ω) (Classical.propDecidable _) (u p) (g p)

/-- Value of `bdyModifyLower` inside $\Omega$. -/
theorem bdyModifyLower_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ Ω) :
    bdyModifyLower Ω u g p = u p := by
  dsimp [bdyModifyLower]; exact ite_eq_left hp

/-- Value of `bdyModifyLower` outside $\Omega$. -/
theorem bdyModifyLower_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∉ Ω) :
    bdyModifyLower Ω u g p = g p := by
  dsimp [bdyModifyLower]; exact ite_eq_right hp

/-- Boundary modification $\tilde{v}$ equal to $v$ in $\Omega$ and $g$ on $\Omega^c$
(Lemma 3.3). -/
@[nolint defsWithUnderscore]
def bdyModifyUpper (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (v g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  @ite _ (p ∈ Ω) (Classical.propDecidable _) (v p) (g p)

/-- Value of `bdyModifyUpper` inside $\Omega$. -/
theorem bdyModifyUpper_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {v g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ Ω) :
    bdyModifyUpper Ω v g p = v p := by
  dsimp [bdyModifyUpper]; exact ite_eq_left hp

/-- Value of `bdyModifyUpper` outside $\Omega$. -/
theorem bdyModifyUpper_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {v g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∉ Ω) :
    bdyModifyUpper Ω v g p = g p := by
  dsimp [bdyModifyUpper]; exact ite_eq_right hp

/-- If $u \in \mathcal{L}_g$, then $\tilde{u} \in \tilde{\mathcal{L}}_g$ and $u \le \tilde{u}$ on
$D_\Omega$ (Lemma 3.3). -/
theorem bdyModifyLower_mem_perronLowerClassEq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : u ∈ perronLowerClass α Ω g) :
    bdyModifyLower Ω u g ∈ perronLowerClassEq α Ω g ∧
      ∀ p ∈ parabolicDomain Ω, u p ≤ bdyModifyLower Ω u g p := by
  obtain ⟨⟨Mu, hMu⟩, hsub_u, hcont_u, hbdy_u, hcompl_u⟩ := hu
  have hle_u : ∀ p ∈ parabolicDomain Ω, u p ≤ bdyModifyLower Ω u g p := by
    intro p hp
    dsimp [bdyModifyLower]
    split_ifs with hpΩ
    · exact le_rfl
    · exact hcompl_u p ⟨hp, hpΩ⟩
  have hbnd_tilde : ∀ p ∈ parabolicDomain Ω, |bdyModifyLower Ω u g p| ≤ max Mu M_g := by
    intro p hp
    dsimp [bdyModifyLower]
    split_ifs with hpΩ
    · exact (hMu p hp).trans (le_max_left _ _)
    · exact (hg_bdd p ⟨hp, hpΩ⟩).trans (le_max_right _ _)
  have hcont_tilde : ContinuousOn (bdyModifyLower Ω u g) Ω :=
    hcont_u.congr fun p hp ↦ by dsimp [bdyModifyLower]; split_ifs; rfl
  have hbdy_tilde : ∀ ξ₀ ∈ frontier Ω, Filter.limsup (bdyModifyLower Ω u g) (𝓝[Ω] ξ₀) ≤ g ξ₀ := by
    intro ξ₀ hξ₀
    have heq : Filter.limsup (bdyModifyLower Ω u g) (𝓝[Ω] ξ₀) = Filter.limsup u (𝓝[Ω] ξ₀) :=
      Filter.limsup_congr (eventually_nhdsWithin_of_forall fun p hp ↦ by
        dsimp [bdyModifyLower]; split_ifs; rfl)
    rw [heq]
    exact hbdy_u ξ₀ hξ₀
  have hcompl_tilde : ∀ p ∈ parabolicDomain Ω \ Ω, bdyModifyLower Ω u g p = g p := by
    intro p hp
    dsimp [bdyModifyLower]
    split_ifs with hpΩ
    · exact absurd hpΩ hp.2
    · rfl
  have hsub_tilde : IsViscositySubsol α Ω 0 (bdyModifyLower Ω u g) := by
    rw [isViscositySubsol_iff_strict hα0 hα1.le hopen hbdd 0 _]
    refine ⟨hcont_tilde.upperSemicontinuousOn,
      hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hbnd_tilde (x, t) ⟨trivial, ht⟩), ?_⟩
    intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
    have heq0 : φ (x₀, t₀) = u (x₀, t₀) := heq.trans (by dsimp [bdyModifyLower]; split_ifs; rfl)
    have hle0 : ∀ p ∈ N ×ˢ I, u p ≤ φ p := by
      intro p hp
      by_cases hp0 : p = (x₀, t₀)
      · rw [hp0, ← heq0]
      · have h1 := hle p hp hp0
        dsimp [bdyModifyLower] at h1
        split_ifs at h1 with hpΩ
        · exact h1.le
        · exact absurd (hsubΩ hp) hpΩ
    have hSN0 : BddAbove ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
        patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      obtain ⟨Mb, hMb⟩ := hSN
      refine ⟨Mb, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hMb ⟨y, hy, rfl⟩
      dsimp only at h1
      rw [patchTestFun_of_mem hxI] at h1 ⊢
      refine (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)).trans h1
      by_cases hyN : y ∈ N
      · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
      · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
        have ht_slab : (y, t₀) ∈ parabolicDomain Ω :=
          ⟨trivial, (subset_parabolicDomain hopen hbdd hΩ).2⟩
        linarith [hle_u (y, t₀) ht_slab]
    have hsub0 := hsub_u.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq0 hle0 hSN0
    have hbnd0 := bdd_diffQuot_of_subsol_touch hα0 hα1 hopen hbdd hsub_u hΩ hN hI hxI hsubΩ
      hφ heq0 hle0
    have hbnd0' : BddBelow ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
        patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      obtain ⟨L0, hL0⟩ := hbnd0.2
      refine ⟨L0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      refine (hL0 ⟨y, hy, rfl⟩).trans ?_
      rw [patchTestFun_of_mem hxI, heq0]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)
      by_cases hyN : y ∈ N
      · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
        linarith [hle0 (y, t₀) ⟨hyN, hxI.2⟩]
      · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
    have hlap_mono : nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ ≤
        nonlocalInfLap α (patchTestFun (bdyModifyLower Ω u g) N I φ) x₀ t₀ := by
      refine nonlocalInfLap_le_of_pointwise_le
        (by rw [patchTestFun_of_mem hxI, patchTestFun_of_mem hxI]) (fun y ↦ ?_) hbnd0' hSN
      by_cases hyN : y ∈ N
      · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
      · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
        have ht_slab : (y, t₀) ∈ parabolicDomain Ω :=
          ⟨trivial, (subset_parabolicDomain hopen hbdd hΩ).2⟩
        exact hle_u (y, t₀) ht_slab
    linarith
  exact ⟨⟨⟨⟨max Mu M_g, hbnd_tilde⟩, hsub_tilde, hcont_tilde, hbdy_tilde,
    fun p hp ↦ (hcompl_tilde p hp).le⟩, hcompl_tilde⟩, hle_u⟩

private lemma limsup_neg_le_of_le_liminf {α : Type*} {F : Filter α}
    {v : α → ℝ} {c : ℝ} (hb : c ≤ Filter.liminf v F) :
    Filter.limsup (fun q ↦ -v q) F ≤ -c := by
  rw [Filter.limsup_eq]
  rw [Filter.liminf_eq] at hb
  have h := Real.sInf_neg {a : ℝ | ∀ᶠ q in F, a ≤ v q}
  have heq_set : {a : ℝ | ∀ᶠ q in F, -v q ≤ a} = -{a : ℝ | ∀ᶠ q in F, a ≤ v q} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_neg, neg_le]
  rw [heq_set, h]
  exact neg_le_neg hb

private lemma le_liminf_neg_of_limsup_le {α : Type*} {F : Filter α}
    {u : α → ℝ} {c : ℝ} (hb : Filter.limsup u F ≤ c) :
    -c ≤ Filter.liminf (fun q ↦ -u q) F := by
  rw [Filter.liminf_eq]
  rw [Filter.limsup_eq] at hb
  have h := Real.sSup_neg {a : ℝ | ∀ᶠ q in F, u q ≤ a}
  have heq_set : {a : ℝ | ∀ᶠ q in F, a ≤ -u q} = -{a : ℝ | ∀ᶠ q in F, u q ≤ a} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_neg, le_neg]
  rw [heq_set, h]
  exact neg_le_neg hb

/-- If $v \in \mathcal{U}_g$, then $\tilde{v} \in \tilde{\mathcal{U}}_g$ and $\tilde{v} \le v$ on
$D_\Omega$ (Lemma 3.3). -/
theorem bdyModifyUpper_mem_perronUpperClassEq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hv : v ∈ perronUpperClass α Ω g) :
    bdyModifyUpper Ω v g ∈ perronUpperClassEq α Ω g ∧
      ∀ p ∈ parabolicDomain Ω, bdyModifyUpper Ω v g p ≤ v p := by
  obtain ⟨⟨Mv, hMv⟩, hsup_v, hcont_v, hbdy_v, hcompl_v⟩ := hv
  have hneg_u : -v ∈ perronLowerClass α Ω (-g) := by
    refine ⟨⟨Mv, fun p hp ↦ by simpa using hMv p hp⟩, ?_, hcont_v.neg,
      fun ξ₀ hξ₀ ↦ limsup_neg_le_of_le_liminf (hbdy_v ξ₀ hξ₀),
      fun p hp ↦ neg_le_neg (hcompl_v p hp)⟩
    rw [isViscositySupersol_def, neg_zero] at hsup_v
    exact hsup_v
  have hneg_g_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |(-g) p| ≤ M_g := fun p hp ↦ by
    simpa using hg_bdd p hp
  obtain ⟨⟨hlow, hcompl⟩, hle_neg⟩ :=
    bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hneg_g_bdd hneg_u
  have heq_neg : -bdyModifyUpper Ω v g = bdyModifyLower Ω (-v) (-g) := by
    ext p; dsimp [bdyModifyUpper, bdyModifyLower]; split_ifs <;> simp
  obtain ⟨⟨M1, hM1⟩, hsub1, hcont1, hbdy1, hcompl1⟩ := hlow
  refine ⟨⟨⟨⟨M1, fun p hp ↦ ?_⟩, ?_, ?_, fun ξ₀ hξ₀ ↦ ?_,
      fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
  · have h2 := hM1 p hp
    rw [← heq_neg, Pi.neg_apply, abs_neg] at h2
    exact h2
  · rw [isViscositySupersol_def, neg_zero, heq_neg]; exact hsub1
  · have h2 := hcont1.neg
    rw [← heq_neg, neg_neg] at h2
    exact h2
  · have h1 := hbdy1 ξ₀ hξ₀
    rw [← heq_neg] at h1
    have h2 := le_liminf_neg_of_limsup_le h1
    simp only [Pi.neg_apply, neg_neg] at h2 ⊢
    exact h2
  · have h1 := hcompl1 p hp
    rw [← heq_neg, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff] at h1
    exact h1
  · have h1 := hcompl p hp
    rw [← heq_neg, Pi.neg_apply, Pi.neg_apply, neg_inj] at h1
    exact h1
  · have h1 := hle_neg p hp
    rw [← heq_neg, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff] at h1
    exact h1

/-- Upper semicontinuity of `bdyModifyLower Ω u g` on `parabolicDomain Ω` when $u \in \mathcal{L}_g$
and $g \in C(D_\Omega \setminus \Omega)$. -/
theorem upperSemicontinuousOn_bdyModifyLower {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : u ∈ perronLowerClass α Ω g) :
    UpperSemicontinuousOn (bdyModifyLower Ω u g) (parabolicDomain Ω) := by
  obtain ⟨⟨Mu, hMu⟩, _, hcont_u, hbdy_u, _⟩ := hu
  intro p₀ hp₀ b hb
  by_cases hp₀Ω : p₀ ∈ Ω
  · dsimp [bdyModifyLower] at hb
    split_ifs at hb
    have hnhds := (hcont_u.continuousAt (hopen.mem_nhds hp₀Ω)).upperSemicontinuousAt b hb
    refine nhdsWithin_le_nhds
      (Filter.mem_of_superset (Filter.inter_mem (hopen.mem_nhds hp₀Ω) hnhds) ?_)
    rintro p ⟨hpΩ, hpb⟩
    dsimp [bdyModifyLower]
    split_ifs
    exact hpb
  · dsimp [bdyModifyLower] at hb
    split_ifs at hb
    by_cases hp₀_cl : p₀ ∈ closure Ω
    · have hp₀_fr : p₀ ∈ frontier Ω := by
        rw [frontier_eq_closure_inter_closure, hopen.isClosed_compl.closure_eq]
        exact ⟨hp₀_cl, hp₀Ω⟩
      have h1 := hbdy_u p₀ hp₀_fr
      have hlt_b : Filter.limsup u (𝓝[Ω] p₀) < b := lt_of_le_of_lt h1 hb
      have hev_Ω : ∀ᶠ p in 𝓝[Ω] p₀, u p < b :=
        Filter.eventually_lt_of_limsup_lt hlt_b
          ⟨|Mu| + 1, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun p hpΩ ↦ by
            have h2 := abs_le.1 (hMu p (subset_parabolicDomain hopen hbdd hpΩ))
            linarith [le_abs_self Mu])⟩
      have hev_g : ∀ᶠ p in 𝓝[parabolicDomain Ω \ Ω] p₀, g p < b :=
        (hg_cont p₀ ⟨hp₀, hp₀Ω⟩).eventually (Iio_mem_nhds hb)
      rw [eventually_nhdsWithin_iff] at hev_Ω hev_g ⊢
      refine (hev_Ω.and hev_g).mono fun p ⟨hΩp, hgp⟩ hp_slab ↦ ?_
      dsimp [bdyModifyLower]
      split_ifs with hpΩ
      · exact hΩp hpΩ
      · exact hgp ⟨hp_slab, hpΩ⟩
    · have hev_g : ∀ᶠ p in 𝓝[parabolicDomain Ω \ Ω] p₀, g p < b :=
        (hg_cont p₀ ⟨hp₀, hp₀Ω⟩).eventually (Iio_mem_nhds hb)
      rw [eventually_nhdsWithin_iff] at hev_g ⊢
      refine Filter.Eventually.mono
        (Filter.inter_mem (isClosed_closure.isOpen_compl.mem_nhds hp₀_cl) hev_g)
        fun p ⟨hnot_cl, hgp⟩ hp_slab ↦ ?_
      have hpΩ : p ∉ Ω := fun h ↦ hnot_cl (subset_closure h)
      dsimp [bdyModifyLower]
      split_ifs
      exact hgp ⟨hp_slab, hpΩ⟩

/-- Lower semicontinuity of `bdyModifyUpper Ω v g` on `parabolicDomain Ω` when $v \in \mathcal{U}_g$
and $g \in C(D_\Omega \setminus \Omega)$. -/
theorem lowerSemicontinuousOn_bdyModifyUpper {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hv : v ∈ perronUpperClass α Ω g) :
    LowerSemicontinuousOn (bdyModifyUpper Ω v g) (parabolicDomain Ω) := by
  obtain ⟨⟨Mv, hMv⟩, hsup_v, hcont_v, hbdy_v, hcompl_v⟩ := hv
  have hneg_u : -v ∈ perronLowerClass α Ω (-g) := by
    refine ⟨⟨Mv, fun p hp ↦ by simpa using hMv p hp⟩, ?_, hcont_v.neg,
      fun ξ₀ hξ₀ ↦ limsup_neg_le_of_le_liminf (hbdy_v ξ₀ hξ₀),
      fun p hp ↦ neg_le_neg (hcompl_v p hp)⟩
    rw [isViscositySupersol_def, neg_zero] at hsup_v
    exact hsup_v
  have husc := upperSemicontinuousOn_bdyModifyLower hopen hbdd hg_cont.neg hneg_u
  have heq_neg : -bdyModifyUpper Ω v g = bdyModifyLower Ω (-v) (-g) := by
    ext p; dsimp [bdyModifyUpper, bdyModifyLower]; split_ifs <;> simp
  intro p hp a ha
  have h1 := husc p hp (-a) (by dsimp [Pi.neg_apply] at ha ⊢; rw [← heq_neg]; simp; linarith)
  refine h1.mono fun q hq ↦ ?_
  rw [← heq_neg] at hq
  simp only [Pi.neg_apply, neg_lt_neg_iff] at hq
  exact hq

/-- Any function agreeing with $g$ on $D_\Omega \setminus \Omega$ shares $g$'s spatial-infinity
limit along `atSpatialInf (timeInf Ω) (timeSup Ω)`. -/
theorem tendsto_atSpatialInf_of_eq_on_compl
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hbdd : Bornology.IsBounded Ω)
    {w g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {L : ℝ}
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (heq : ∀ p ∈ parabolicDomain Ω \ Ω, w p = g p) :
    Tendsto w (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)
  refine hg_lim.congr' ?_
  dsimp only [Filter.EventuallyEq]
  rw [atSpatialInf_def, Filter.eventually_prod_iff]
  refine ⟨fun x ↦ R < ‖x‖,
    Filter.eventually_comap.2 ((Filter.eventually_gt_atTop R).mono fun b hb a ha ↦ ha ▸ hb),
    fun t ↦ t ∈ Set.Icc (timeInf Ω) (timeSup Ω), Filter.mem_principal_self _,
    fun {x} hx {t} ht ↦ ?_⟩
  have hpΩ : (x, t) ∉ Ω := by
    intro hpΩ
    have hd : dist (x, t) 0 ≤ R := hR hpΩ
    have h1 : ‖x‖ ≤ dist (x, t) 0 := by
      simp [dist_zero_right]
    linarith [show R < ‖x‖ from hx]
  exact (heq (x, t) ⟨⟨trivial, ht⟩, hpΩ⟩).symm

private lemma limsup_le_liminf_atSpatialInf_of_tendsto
    {T₀ T L₁ L₂ : ℝ} (hT : T₀ ≤ T)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : Tendsto u (atSpatialInf T₀ T) (𝓝 L₁))
    (hv : Tendsto v (atSpatialInf T₀ T) (𝓝 L₂))
    (hL : 0 < n → L₁ ≤ L₂) :
    Filter.limsup u (atSpatialInf T₀ T) ≤ Filter.liminf v (atSpatialInf T₀ T) := by
  by_cases hn : 0 < n
  · have : NeBot (atSpatialInf (n := n) T₀ T) := atSpatialInf_neBot hT hn
    rw [hu.limsup_eq, hv.liminf_eq]
    exact hL hn
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hbot : atSpatialInf (n := 0) T₀ T = ⊥ := by
      rw [atSpatialInf_def, Filter.prod_eq_bot]
      left
      refine Filter.empty_mem_iff_bot.1
        (Filter.mem_comap.2 ⟨Set.Ioi 0, Filter.Ioi_mem_atTop 0, ?_⟩)
      intro x hx
      simp only [Set.mem_preimage, Set.mem_Ioi] at hx
      have h0 : x = 0 := Subsingleton.elim x 0
      rw [h0, norm_zero] at hx
      exact absurd hx (lt_irrefl 0)
    rw [hbot]
    simp [Filter.limsup_eq, Filter.liminf_eq]

/-- Every $u \in \mathcal{L}_g$ is bounded above on $D_\Omega$ by $M_g$. -/
theorem mem_perronLowerClass_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : u ∈ perronLowerClass α Ω g)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    u p ≤ M_g := by
  obtain ⟨hu_eq, hle_u⟩ := bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd hu
  obtain ⟨⟨M1, hM1⟩, hsub1, _, _, _⟩ := hu_eq.1
  let uTilde := bdyModifyLower Ω u g
  have hM_nonneg : 0 ≤ M_g :=
    (abs_nonneg _).trans (hg_bdd _ (bottom_origin_mem_parabolicDomain_diff hne hopen hbdd))
  have hT_lt : timeInf Ω < timeSup Ω := timeInf_lt_timeSup hne hopen hbdd
  have huTilde_lim : Tendsto uTilde (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L) :=
    tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hu_eq.2
  have hinf_cond : Filter.limsup uTilde (atSpatialInf (timeInf Ω) (timeSup Ω)) ≤
      Filter.liminf (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ M_g)
        (atSpatialInf (timeInf Ω) (timeSup Ω)) := by
    refine limsup_le_liminf_atSpatialInf_of_tendsto hT_lt.le huTilde_lim tendsto_const_nhds
      fun hn ↦ ?_
    have : NeBot (atSpatialInf (n := n) (timeInf Ω) (timeSup Ω)) := atSpatialInf_neBot hT_lt.le hn
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)
    have hev : ∀ᶠ q in atSpatialInf (timeInf Ω) (timeSup Ω), uTilde q ≤ M_g := by
      rw [atSpatialInf_def, Filter.eventually_prod_iff]
      refine ⟨fun x ↦ R < ‖x‖,
        Filter.eventually_comap.2 ((Filter.eventually_gt_atTop R).mono fun b hb a ha ↦ ha ▸ hb),
        fun t ↦ t ∈ Set.Icc (timeInf Ω) (timeSup Ω), Filter.mem_principal_self _,
        fun {x} hx {t} ht ↦ ?_⟩
      have hqΩ : (x, t) ∉ Ω := by
        intro hqΩ
        have hd : dist (x, t) 0 ≤ R := hR hqΩ
        have h1 : ‖x‖ ≤ dist (x, t) 0 := by
          simp [dist_zero_right]
        linarith [show R < ‖x‖ from hx]
      dsimp [uTilde]
      rw [hu_eq.2 (x, t) ⟨⟨trivial, ht⟩, hqΩ⟩]
      exact (abs_le.1 (hg_bdd (x, t) ⟨⟨trivial, ht⟩, hqΩ⟩)).2
    exact le_of_tendsto_of_tendsto huTilde_lim tendsto_const_nhds hev
  have hcomp := comparisonPrinciple hα0 hα1 hne hopen hbdd hsub1
    (isViscositySupersol_const hα0 Ω M_g)
    ⟨max M1 M_g, fun q hq ↦ ⟨(hM1 q hq).trans (le_max_left _ _),
      by simp [abs_of_nonneg hM_nonneg]⟩⟩
    (fun q hq ↦ by rw [hu_eq.2 q hq]; exact (abs_le.1 (hg_bdd q hq)).2)
    (upperSemicontinuousOn_bdyModifyLower hopen hbdd hg_cont hu)
    lowerSemicontinuousOn_const hinf_cond
  refine (hle_u p hp).trans ?_
  by_cases hpΩ : p ∈ Ω
  · exact hcomp p hpΩ
  · rw [hu_eq.2 p ⟨hp, hpΩ⟩]
    exact (abs_le.1 (hg_bdd p ⟨hp, hpΩ⟩)).2

/-- Every $v \in \mathcal{U}_g$ is bounded below on $D_\Omega$ by $-M_g$. -/
theorem mem_perronUpperClass_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hv : v ∈ perronUpperClass α Ω g)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    -M_g ≤ v p := by
  obtain ⟨⟨Mv, hMv⟩, hsup_v, hcont_v, hbdy_v, hcompl_v⟩ := hv
  have hneg_u : -v ∈ perronLowerClass α Ω (-g) := by
    refine ⟨⟨Mv, fun q hq ↦ by simpa using hMv q hq⟩, ?_, hcont_v.neg,
      fun ξ₀ hξ₀ ↦ limsup_neg_le_of_le_liminf (hbdy_v ξ₀ hξ₀),
      fun p hp ↦ neg_le_neg (hcompl_v p hp)⟩
    rw [isViscositySupersol_def, neg_zero] at hsup_v
    exact hsup_v
  have h1 := mem_perronLowerClass_le hα0 hα1 hne hopen hbdd hg_cont.neg
    (fun q hq ↦ by simpa using hg_bdd q hq) hg_lim.neg hneg_u hp
  simp only [Pi.neg_apply] at h1
  linarith

private lemma bddAbove_perronLowerClass_image {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    BddAbove ((fun u ↦ u p) '' perronLowerClass α Ω g) := by
  refine ⟨M_g, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact mem_perronLowerClass_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hu hp

private lemma bddBelow_perronUpperClass_image {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    BddBelow ((fun v ↦ v p) '' perronUpperClass α Ω g) := by
  refine ⟨-M_g, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact mem_perronUpperClass_ge hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hv hp

/-- Lemma 3.3 (lower Perron solution): $\underline{H}_g(z) =
\sup_{u \in \tilde{\mathcal{L}}_g} u(z)$ for all $z \in D_\Omega$. -/
theorem lowerPerronSol_eq_sSup_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    lowerPerronSol α Ω g p = sSup ((fun u ↦ u p) '' perronLowerClassEq α Ω g) := by
  have hbase_mem : bdyModifyLower Ω (fun _ ↦ -M_g) g ∈ perronLowerClassEq α Ω g :=
    (bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd
      (const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd)).1
  have hne_eq : ((fun u ↦ u p) '' perronLowerClassEq α Ω g).Nonempty := ⟨_, ⟨_, hbase_mem, rfl⟩⟩
  have hbdd_all := bddAbove_perronLowerClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨_, const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_eq, hle_u⟩ := bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd hu
    exact (hle_u p hp).trans (le_csSup (hbdd_all.mono (Set.image_mono fun _ h ↦ h.1))
      ⟨_, hu_eq, rfl⟩)
  · exact csSup_le_csSup hbdd_all hne_eq (Set.image_mono fun _ h ↦ h.1)

/-- Lemma 3.3 (upper Perron solution): $\overline{H}_g(z) =
\inf_{v \in \tilde{\mathcal{U}}_g} v(z)$ for all $z \in D_\Omega$. -/
theorem upperPerronSol_eq_sInf_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    upperPerronSol α Ω g p = sInf ((fun v ↦ v p) '' perronUpperClassEq α Ω g) := by
  have hbase_mem : bdyModifyUpper Ω (fun _ ↦ M_g) g ∈ perronUpperClassEq α Ω g :=
    (bdyModifyUpper_mem_perronUpperClassEq hα0 hα1 hopen hbdd hg_bdd
      (const_mem_perronUpperClass hα0 hopen hbdd hg_bdd)).1
  have hne_eq : ((fun v ↦ v p) '' perronUpperClassEq α Ω g).Nonempty := ⟨_, ⟨_, hbase_mem, rfl⟩⟩
  have hbdd_all := bddBelow_perronUpperClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf hbdd_all hne_eq
      (Set.image_mono fun _ (h : _ ∈ perronUpperClassEq α Ω g) ↦ h.1)
  · refine le_csInf ⟨_, ⟨_, const_mem_perronUpperClass hα0 hopen hbdd hg_bdd, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hv_eq, hge_v⟩ := bdyModifyUpper_mem_perronUpperClassEq hα0 hα1 hopen hbdd hg_bdd hv
    exact (csInf_le (hbdd_all.mono
      (Set.image_mono fun _ (h : _ ∈ perronUpperClassEq α Ω g) ↦ h.1)) ⟨_, hv_eq, rfl⟩).trans
      (hge_v p hp)

/-- Ordering between lower and upper Perron solutions: $\underline{H}_g \le \overline{H}_g$ on
$D_\Omega$. -/
theorem lowerPerronSol_le_upperPerronSol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    lowerPerronSol α Ω g p ≤ upperPerronSol α Ω g p := by
  rw [lowerPerronSol_eq_sSup_eq hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp,
    upperPerronSol_eq_sInf_eq hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp]
  have hbase_u := (bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd
    (const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd)).1
  have hbase_v := (bdyModifyUpper_mem_perronUpperClassEq hα0 hα1 hopen hbdd hg_bdd
    (const_mem_perronUpperClass hα0 hopen hbdd hg_bdd)).1
  have hne_u : ((fun u ↦ u p) '' perronLowerClassEq α Ω g).Nonempty := ⟨_, ⟨_, hbase_u, rfl⟩⟩
  have hne_v : ((fun v ↦ v p) '' perronUpperClassEq α Ω g).Nonempty := ⟨_, ⟨_, hbase_v, rfl⟩⟩
  refine csSup_le hne_u ?_
  rintro _ ⟨u, hu, rfl⟩
  refine le_csInf hne_v ?_
  rintro _ ⟨v, hv, rfl⟩
  by_cases hpΩ : p ∈ Ω
  · obtain ⟨⟨Mu, hMu⟩, hsub_u, _, _, _⟩ := hu.1
    obtain ⟨⟨Mv, hMv⟩, hsup_v, _, _, _⟩ := hv.1
    have hT_lt := timeInf_lt_timeSup hne hopen hbdd
    have hu_lim : Tendsto u (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L) :=
      tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hu.2
    have hv_lim : Tendsto v (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L) :=
      tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hv.2
    have hinf_cond : Filter.limsup u (atSpatialInf (timeInf Ω) (timeSup Ω)) ≤
        Filter.liminf v (atSpatialInf (timeInf Ω) (timeSup Ω)) :=
      limsup_le_liminf_atSpatialInf_of_tendsto hT_lt.le hu_lim hv_lim (fun _ ↦ le_rfl)
    have hu_usc : UpperSemicontinuousOn u (parabolicDomain Ω) := by
      intro q hq b hb
      have h1 := upperSemicontinuousOn_bdyModifyLower hopen hbdd hg_cont hu.1 q hq b (by
        dsimp [bdyModifyLower]
        split_ifs with hqΩ
        · exact hb
        · rw [hu.2 q ⟨hq, hqΩ⟩] at hb; exact hb)
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      refine h1.mono fun r hr hr_slab ↦ ?_
      have hr' := hr hr_slab
      dsimp [bdyModifyLower] at hr' ⊢
      split_ifs at hr' with hrΩ
      · exact hr'
      · rw [hu.2 r ⟨hr_slab, hrΩ⟩]; exact hr'
    have hv_lsc : LowerSemicontinuousOn v (parabolicDomain Ω) := by
      intro q hq a ha
      have h1 := lowerSemicontinuousOn_bdyModifyUpper hopen hbdd hg_cont hv.1 q hq a (by
        dsimp [bdyModifyUpper]
        split_ifs with hqΩ
        · exact ha
        · rw [hv.2 q ⟨hq, hqΩ⟩] at ha; exact ha)
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      refine h1.mono fun r hr hr_slab ↦ ?_
      have hr' := hr hr_slab
      dsimp [bdyModifyUpper] at hr' ⊢
      split_ifs at hr' with hrΩ
      · exact hr'
      · rw [hv.2 r ⟨hr_slab, hrΩ⟩]; exact hr'
    exact comparisonPrinciple hα0 hα1 hne hopen hbdd hsub_u hsup_v
      ⟨max Mu Mv, fun q hq ↦ ⟨(hMu q hq).trans (le_max_left _ _),
        (hMv q hq).trans (le_max_right _ _)⟩⟩
      (fun q hq ↦ by rw [hu.2 q hq, hv.2 q hq]) hu_usc hv_lsc hinf_cond p hpΩ
  · dsimp only; rw [hu.2 p ⟨hp, hpΩ⟩, hv.2 p ⟨hp, hpΩ⟩]

/-- Uniform bound $|\underline{H}_g| \le M_g$ on $D_\Omega$. -/
theorem abs_lowerPerronSol_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    |lowerPerronSol α Ω g p| ≤ M_g := by
  have hbdd_all := bddAbove_perronLowerClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  have hge : -M_g ≤ lowerPerronSol α Ω g p :=
    le_csSup hbdd_all ⟨_, const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd, rfl⟩
  have hle : lowerPerronSol α Ω g p ≤ M_g :=
    (lowerPerronSol_le_upperPerronSol hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp).trans
      (csInf_le (bddBelow_perronUpperClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp)
        ⟨_, const_mem_perronUpperClass hα0 hopen hbdd hg_bdd, rfl⟩)
  exact abs_le.2 ⟨hge, hle⟩

/-- Uniform bound $|\overline{H}_g| \le M_g$ on $D_\Omega$. -/
theorem abs_upperPerronSol_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    |upperPerronSol α Ω g p| ≤ M_g := by
  have hbdd_all := bddBelow_perronUpperClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  have hge : -M_g ≤ upperPerronSol α Ω g p :=
    (le_csSup (bddAbove_perronLowerClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp)
      ⟨_, const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd, rfl⟩).trans
      (lowerPerronSol_le_upperPerronSol hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp)
  have hle : upperPerronSol α Ω g p ≤ M_g :=
    csInf_le hbdd_all ⟨_, const_mem_perronUpperClass hα0 hopen hbdd hg_bdd, rfl⟩
  exact abs_le.2 ⟨hge, hle⟩

/-- Boundary agreement $\underline{H}_g = g$ on $D_\Omega \setminus \Omega$
(Lemma 3.3). -/
theorem lowerPerronSol_eq_on_compl {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω \ Ω) :
    lowerPerronSol α Ω g p = g p := by
  rw [lowerPerronSol_eq_sSup_eq hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp.1]
  have hbase := (bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd
    (const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd)).1
  have hne_eq : ((fun u ↦ u p) '' perronLowerClassEq α Ω g).Nonempty := ⟨_, ⟨_, hbase, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_eq ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hu.2 p hp).le
  · rw [← hbase.2 p hp]
    exact le_csSup ((bddAbove_perronLowerClass_image hα0 hα1 hne hopen hbdd
      hg_cont hg_bdd hg_lim hp.1).mono (Set.image_mono fun _ h ↦ h.1)) ⟨_, hbase, rfl⟩

/-- Boundary agreement $\overline{H}_g = g$ on $D_\Omega \setminus \Omega$
(Lemma 3.3). -/
theorem upperPerronSol_eq_on_compl {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω \ Ω) :
    upperPerronSol α Ω g p = g p := by
  rw [upperPerronSol_eq_sInf_eq hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp.1]
  have hbase := (bdyModifyUpper_mem_perronUpperClassEq hα0 hα1 hopen hbdd hg_bdd
    (const_mem_perronUpperClass hα0 hopen hbdd hg_bdd)).1
  have hne_eq : ((fun v ↦ v p) '' perronUpperClassEq α Ω g).Nonempty := ⟨_, ⟨_, hbase, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← hbase.2 p hp]
    exact csInf_le ((bddBelow_perronUpperClass_image hα0 hα1 hne hopen hbdd
      hg_cont hg_bdd hg_lim hp.1).mono (Set.image_mono fun _ h ↦ h.1)) ⟨_, hbase, rfl⟩
  · refine le_csInf hne_eq ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hv.2 p hp).ge

/-- $\underline{H}_g$ is lower semicontinuous in $\Omega$ (as the pointwise supremum of functions
continuous in $\Omega$). -/
theorem lowerSemicontinuousOn_lowerPerronSol_in {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L)) :
    LowerSemicontinuousOn (lowerPerronSol α Ω g) Ω := by
  intro p₀ hp₀ a ha
  have hp₀_slab : p₀ ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hp₀
  have hneA : ((fun u ↦ u p₀) '' perronLowerClass α Ω g).Nonempty :=
    ⟨_, ⟨_, const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd, rfl⟩⟩
  have hbddA :=
    bddAbove_perronLowerClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp₀_slab
  obtain ⟨_, ⟨u, hu, rfl⟩, hau⟩ := (lt_csSup_iff hbddA hneA).1 ha
  have hnhds := (hu.2.2.1.continuousAt (hopen.mem_nhds hp₀)).lowerSemicontinuousAt a hau
  rw [eventually_nhdsWithin_iff]
  refine hnhds.mono fun p hp hpΩ ↦ ?_
  have hp_slab : p ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hpΩ
  exact hp.trans_le (le_csSup (bddAbove_perronLowerClass_image hα0 hα1 hne hopen hbdd
    hg_cont hg_bdd hg_lim hp_slab) ⟨u, hu, rfl⟩)

/-- $\overline{H}_g$ is upper semicontinuous in $\Omega$ (as the pointwise infimum of functions
continuous in $\Omega$). -/
theorem upperSemicontinuousOn_upperPerronSol_in {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L)) :
    UpperSemicontinuousOn (upperPerronSol α Ω g) Ω := by
  intro p₀ hp₀ b hb
  have hp₀_slab : p₀ ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hp₀
  have hneA : ((fun v ↦ v p₀) '' perronUpperClass α Ω g).Nonempty :=
    ⟨_, ⟨_, const_mem_perronUpperClass hα0 hopen hbdd hg_bdd, rfl⟩⟩
  have hbddA :=
    bddBelow_perronUpperClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp₀_slab
  obtain ⟨_, ⟨v, hv, rfl⟩, hvb⟩ := (csInf_lt_iff hbddA hneA).1 hb
  have hnhds := (hv.2.2.1.continuousAt (hopen.mem_nhds hp₀)).upperSemicontinuousAt b hvb
  rw [eventually_nhdsWithin_iff]
  refine hnhds.mono fun p hp hpΩ ↦ ?_
  have hp_slab : p ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hpΩ
  exact (csInf_le (bddBelow_perronUpperClass_image hα0 hα1 hne hopen hbdd
    hg_cont hg_bdd hg_lim hp_slab) ⟨v, hv, rfl⟩).trans_lt hp

/-- Duality between upper and lower Perron solutions: $-\overline{H}_g = \underline{H}_{-g}$. -/
theorem neg_upperPerronSol_eq_lowerPerronSol_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω) :
    -upperPerronSol α Ω g p = lowerPerronSol α Ω (-g) p := by
  have hneg_g_bdd : ∀ q ∈ parabolicDomain Ω \ Ω, |(-g) q| ≤ M_g := fun q hq ↦ by
    simpa using hg_bdd q hq
  have hne_v : ((fun v ↦ v p) '' perronUpperClass α Ω g).Nonempty :=
    ⟨_, ⟨_, const_mem_perronUpperClass hα0 hopen hbdd hg_bdd, rfl⟩⟩
  have hbdd_v := bddBelow_perronUpperClass_image hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  have hne_u : ((fun u ↦ u p) '' perronLowerClass α Ω (-g)).Nonempty :=
    ⟨_, ⟨_, const_neg_mem_perronLowerClass hα0 hopen hbdd hneg_g_bdd, rfl⟩⟩
  have hbdd_u := bddAbove_perronLowerClass_image hα0 hα1 hne hopen hbdd
    hg_cont.neg hneg_g_bdd hg_lim.neg hp
  refine le_antisymm ?_ ?_
  · rw [neg_le]
    refine le_csInf hne_v ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [neg_le]
    have hneg_v : -v ∈ perronLowerClass α Ω (-g) := by
      refine ⟨⟨hv.1.choose, fun q hq ↦ by simpa using hv.1.choose_spec q hq⟩, ?_,
        hv.2.2.1.neg, fun ξ₀ hξ₀ ↦ limsup_neg_le_of_le_liminf (hv.2.2.2.1 ξ₀ hξ₀),
        fun q hq ↦ neg_le_neg (hv.2.2.2.2 q hq)⟩
      have h := hv.2.1; rw [isViscositySupersol_def, neg_zero] at h; exact h
    exact le_csSup hbdd_u ⟨-v, hneg_v, rfl⟩
  · refine csSup_le hne_u ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [le_neg]
    have hneg_u : -u ∈ perronUpperClass α Ω g := by
      refine ⟨⟨hu.1.choose, fun q hq ↦ by simpa using hu.1.choose_spec q hq⟩, ?_,
        hu.2.2.1.neg,
        fun ξ₀ hξ₀ ↦ by
          have h := le_liminf_neg_of_limsup_le (hu.2.2.2.1 ξ₀ hξ₀)
          simp only [Pi.neg_apply, neg_neg] at h
          exact h,
        fun q hq ↦ by simpa using neg_le_neg (hu.2.2.2.2 q hq)⟩
      rw [isViscositySupersol_def, neg_zero, neg_neg]; exact hu.2.1
    exact csInf_le hbdd_v ⟨-u, hneg_u, rfl⟩

/-- The boundary-attaining lower Perron subclass $\tilde{\mathcal{L}}_g$ is closed under binary
pointwise maxima. -/
theorem perronLowerClassEq_sup {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu₁ : u₁ ∈ perronLowerClassEq α Ω g) (hu₂ : u₂ ∈ perronLowerClassEq α Ω g) :
    (fun p ↦ max (u₁ p) (u₂ p)) ∈ perronLowerClassEq α Ω g := by
  obtain ⟨⟨M₁, hM₁⟩, hsub₁, hcont₁, hbdy₁, _⟩ := hu₁.1
  obtain ⟨⟨M₂, hM₂⟩, hsub₂, hcont₂, hbdy₂, _⟩ := hu₂.1
  refine ⟨⟨⟨max M₁ M₂, fun p hp ↦ abs_max_le_max_abs_abs.trans
    (max_le ((hM₁ p hp).trans (le_max_left _ _)) ((hM₂ p hp).trans (le_max_right _ _)))⟩,
    isViscositySubsol_sup hα0 hα1 hopen hbdd hsub₁ hsub₂, hcont₁.sup hcont₂,
    fun ξ₀ hξ₀ ↦ ?_, fun p hp ↦ by simp [hu₁.2 p hp, hu₂.2 p hp]⟩,
    fun p hp ↦ by simp [hu₁.2 p hp, hu₂.2 p hp]⟩
  rw [Filter.limsup_eq]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hlt₁ : Filter.limsup u₁ (𝓝[Ω] ξ₀) < b := (hbdy₁ ξ₀ hξ₀).trans_lt hb
  have hlt₂ : Filter.limsup u₂ (𝓝[Ω] ξ₀) < b := (hbdy₂ ξ₀ hξ₀).trans_lt hb
  have hev₁ : ∀ᶠ p in 𝓝[Ω] ξ₀, u₁ p < b :=
    Filter.eventually_lt_of_limsup_lt hlt₁ ⟨max (|M₁|) (|M₂|) + 1, Filter.eventually_map.2
      (eventually_nhdsWithin_of_forall fun p hpΩ ↦ by
        have h1 := abs_le.1 (hM₁ p (subset_parabolicDomain hopen hbdd hpΩ))
        linarith [le_abs_self M₁, le_max_left (|M₁|) (|M₂|)])⟩
  have hev₂ : ∀ᶠ p in 𝓝[Ω] ξ₀, u₂ p < b :=
    Filter.eventually_lt_of_limsup_lt hlt₂ ⟨max (|M₁|) (|M₂|) + 1, Filter.eventually_map.2
      (eventually_nhdsWithin_of_forall fun p hpΩ ↦ by
        have h2 := abs_le.1 (hM₂ p (subset_parabolicDomain hopen hbdd hpΩ))
        linarith [le_abs_self M₂, le_max_right (|M₁|) (|M₂|)])⟩
  have hev_max : ∀ᶠ p in 𝓝[Ω] ξ₀, max (u₁ p) (u₂ p) ≤ b :=
    (hev₁.and hev₂).mono fun p ⟨h1, h2⟩ ↦ (max_lt h1 h2).le
  refine csInf_le ⟨-(max (|M₁|) (|M₂|) + 1), ?_⟩ hev_max
  rintro a ha
  by_cases hΩ_ne : (𝓝[Ω] ξ₀).NeBot
  · have := hΩ_ne
    obtain ⟨p, hpa, hpΩ⟩ := (ha.and self_mem_nhdsWithin).exists
    have hp_slab := subset_parabolicDomain hopen hbdd hpΩ
    have h1 := abs_le.1 (hM₁ p hp_slab)
    have h2 := le_max_left (u₁ p) (u₂ p)
    linarith [le_abs_self M₁, le_max_left (|M₁|) (|M₂|)]
  · exact absurd (mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1) hΩ_ne

/-- Ordering $\underline{H}_g(p) \le \underline{H}_g^{\mathrm{usc}}(p)$ when
$\mathcal{L}_g^{\mathrm{usc}}$ is pointwise bounded above at $p$. -/
theorem lowerPerronSol_le_lowerPerronSolIco {α : ℝ} (hα0 : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hbdd_ico : BddAbove ((fun u ↦ u p) '' perronLowerClassIco α Ω g)) :
    lowerPerronSol α Ω g p ≤ lowerPerronSolIco α Ω g p := by
  rw [lowerPerronSol_def, lowerPerronSolIco_def, pointwiseSupFun_def, pointwiseSupFun_def]
  exact csSup_le_csSup hbdd_ico
    ⟨-M_g, _, const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd, rfl⟩
    (Set.image_mono perronLowerClass_subset_perronLowerClassIco)

/-- Ordering $\overline{H}_g^{\mathrm{lsc}}(p) \le \overline{H}_g(p)$ when
$\mathcal{U}_g^{\mathrm{lsc}}$ is pointwise bounded below at $p$. -/
theorem upperPerronSolIco_le_upperPerronSol {α : ℝ} (hα0 : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hbdd_ico : BddBelow ((fun v ↦ v p) '' perronUpperClassIco α Ω g)) :
    upperPerronSolIco α Ω g p ≤ upperPerronSol α Ω g p := by
  rw [upperPerronSolIco_def, upperPerronSol_def, pointwiseInfFun_def, pointwiseInfFun_def]
  exact csInf_le_csInf hbdd_ico
    ⟨M_g, _, const_mem_perronUpperClass hα0 hopen hbdd hg_bdd, rfl⟩
    (Set.image_mono perronUpperClass_subset_perronUpperClassIco)

/-- On $D_\Omega \setminus \Omega$, $\underline{H}_g^{\mathrm{usc}}$ agrees with $g$. -/
theorem lowerPerronSolIco_eq_on_compl {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω \ Ω) :
    lowerPerronSolIco α Ω g p = g p := by
  have hbase : bdyModifyLower Ω (fun _ ↦ -M_g) g ∈ perronLowerClassIco α Ω g :=
    perronLowerClass_subset_perronLowerClassIco
      (bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd
        (const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd)).1.1
  have hbase_val : bdyModifyLower Ω (fun _ ↦ -M_g) g p = g p := by
    dsimp [bdyModifyLower]; exact ite_eq_right hp.2
  rw [lowerPerronSolIco_def, pointwiseSupFun_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, _, hbase, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu.2.2.2.2 p hp
  · rw [← hbase_val]
    exact le_csSup ⟨g p, by rintro _ ⟨u, hu, rfl⟩; exact hu.2.2.2.2 p hp⟩ ⟨_, hbase, rfl⟩

/-- On $D_\Omega \setminus \Omega$, $\overline{H}_g^{\mathrm{lsc}}$ agrees with $g$. -/
theorem upperPerronSolIco_eq_on_compl {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ parabolicDomain Ω \ Ω) :
    upperPerronSolIco α Ω g p = g p := by
  have hbase : bdyModifyUpper Ω (fun _ ↦ M_g) g ∈ perronUpperClassIco α Ω g :=
    perronUpperClass_subset_perronUpperClassIco
      (bdyModifyUpper_mem_perronUpperClassEq hα0 hα1 hopen hbdd hg_bdd
        (const_mem_perronUpperClass hα0 hopen hbdd hg_bdd)).1.1
  have hbase_val : bdyModifyUpper Ω (fun _ ↦ M_g) g p = g p := by
    dsimp [bdyModifyUpper]; exact ite_eq_right hp.2
  rw [upperPerronSolIco_def, pointwiseInfFun_def]
  refine le_antisymm ?_ ?_
  · rw [← hbase_val]
    exact csInf_le ⟨g p, by rintro _ ⟨v, hv, rfl⟩; exact hv.2.2.2.2 p hp⟩ ⟨_, hbase, rfl⟩
  · refine le_csInf ⟨_, _, hbase, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hv.2.2.2.2 p hp

end PerronClasses

end Papers.arxiv_2609_11311
