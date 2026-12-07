module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Ranjan Pathy and Hamed Rahimian,
   "An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support",
   arXiv:2609.33946 (v1), https://arxiv.org/abs/2609.33946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33946.SubmodularCut

/-!
# Submodular Separation Algorithms, Concavity Residual, and Newton Counterexample

Formalizes Remark 4.1 (`main_R0.tex:519-535`), Section 6.1 (Algorithm 1), and Appendix EC.1.1
(Algorithms 3 and 4, `main_R0.tex:1503-1587`) of Soumya Ranjan Pathy and Hamed Rahimian, *An
Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support*
(`arXiv:2609.33946v1`), covering:

- **Ray residual concavity**: `submodularRayResidual` and
  `concaveOn_submodularRayResidual`.
- **Lovász greedy oracle and Algorithm 1 / 3 / 4 routines**: `lovaszGreedyPairOfEquiv`,
  `lovaszGreedyPair`, `lovaszGreedyPairOfEquiv_mem_epmSet`, `lovaszGreedyPairOfEquiv_fst_eq`,
  `sepCutSAStepOfEquiv`, `sepCutSAStateOfEquiv`, `sepCutSAStateOfEquiv_stable`,
  `sepCutSALambdaOfEquiv`, `sepCutSACoeffOfEquiv`, `sepCutSAIsCutFound`, and
  `not_sepCutSAIsCutFound_iff_extendedEnvFn_le`.
- **Discrepancy 3 counterexample**: `exists_sepCutSA_invalid_cut_fin_three` showing that tracking
  the non-convex envelope hypograph `{(y, z) | y ≤ extendedEnvFn h z}` across distinct supporting
  vectors `π^j ∈ epmSet h` along different rays can produce an invalid cut.

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `submodularRayResidual`, `concaveOn_submodularRayResidual`.
- `lovaszGreedyPairOfEquiv`, `lovaszGreedyPair`, `lovaszGreedyPairOfEquiv_mem_epmSet`,
  `lovaszGreedyPairOfEquiv_fst_eq`, `lovaszGreedyPair_fst_eq`.
- `sepCutSAStepOfEquiv`, `sepCutSAStateOfEquiv`, `sepCutSAStateOfEquiv_stable`,
  `sepCutSALambdaOfEquiv`, `sepCutSACoeffOfEquiv`, `sepCutSAIsCutFound`,
  `not_sepCutSAIsCutFound_iff_extendedEnvFn_le`, `exists_sepCutSA_invalid_cut_fin_three`.

## Formalization Notes

Documents Discrepancy 3 in `main_R0.tex` (`arXiv:2609.33946v1`): non-convexity of the
hypograph tracked by Algorithm 4 / Remark 4.1, yielding an invalid cut on `Fin 3`
(`exists_sepCutSA_invalid_cut_fin_three`).
-/

public section

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2609_33946

open Optimization.Combinatorial

/-! ### Algorithms 1, 3, 4 and Ray Residual Concavity -/

section SubmodularRayResidual

variable {Ω : Type*} [Fintype Ω]

/-- Ray residual `ζ^j(η) = (ybar + η * ry) - extendedEnvFn h (zbar + η • rz)` from Remark 4.1. -/
noncomputable def submodularRayResidual (h : Ω → ℝ) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) (η : ℝ) : ℝ :=
  (ybar + η * ry) - extendedEnvFn h (zbar + η • rz)

lemma submodularRayResidual_def (h : Ω → ℝ) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ) (rz : Ω → ℝ)
    (η : ℝ) :
    submodularRayResidual h ybar zbar ry rz η =
      (ybar + η * ry) - extendedEnvFn h (zbar + η • rz) := by
  rw [submodularRayResidual]

/-- When `0 ≤ h`, `submodularRayResidual h ybar zbar ry rz` is concave on `[0, ∞)`. -/
theorem concaveOn_submodularRayResidual {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) (ybar : ℝ)
    (zbar : Ω → ℝ) (ry : ℝ) (rz : Ω → ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (submodularRayResidual h ybar zbar ry rz) := by
  refine ⟨convex_Ici 0, fun η₁ _ η₂ _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_extendedEnvFn hh).2 (Set.mem_univ (zbar + η₁ • rz))
    (Set.mem_univ (zbar + η₂ • rz)) ha hb hab
  have hcomb : a • (zbar + η₁ • rz) + b • (zbar + η₂ • rz) = zbar + (a * η₁ + b * η₂) • rz := by
    ext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * (zbar ω + η₁ * rz ω) + b * (zbar ω + η₂ * rz ω) =
          (a + b) * zbar ω + (a * η₁ + b * η₂) * rz ω := by ring
      _ = zbar ω + (a * η₁ + b * η₂) * rz ω := by rw [hab, one_mul]
  have hlin : ybar + (a * η₁ + b * η₂) * ry = a * (ybar + η₁ * ry) + b * (ybar + η₂ * ry) := by
    calc
      ybar + (a * η₁ + b * η₂) * ry = 1 * ybar + (a * η₁ + b * η₂) * ry := by rw [one_mul]
      _ = (a + b) * ybar + (a * η₁ + b * η₂) * ry := by rw [hab]
      _ = a * (ybar + η₁ * ry) + b * (ybar + η₂ * ry) := by ring
  rw [hcomb] at hconv
  simp only [submodularRayResidual_def, smul_eq_mul] at hconv ⊢
  linarith

end SubmodularRayResidual

section SubmodularSeparation

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Algorithm 3 (`Lovász Greedy`)** parameterized by a scenario enumeration `ϑ`: returns the
value-subgradient pair `(π ⬝ᵥ zbar, π)` where `π = greedyVec (submodularReqFn h) ϑ`. -/
noncomputable def lovaszGreedyPairOfEquiv (h zbar : Ω → ℝ) (ϑ : Fin (Fintype.card Ω) ≃ Ω) :
    ℝ × (Ω → ℝ) :=
  let π := greedyVec (submodularReqFn h) ϑ
  (π ⬝ᵥ zbar, π)

lemma lovaszGreedyPairOfEquiv_def (h zbar : Ω → ℝ) (ϑ : Fin (Fintype.card Ω) ≃ Ω) :
    lovaszGreedyPairOfEquiv h zbar ϑ =
      (greedyVec (submodularReqFn h) ϑ ⬝ᵥ zbar, greedyVec (submodularReqFn h) ϑ) := by
  rw [lovaszGreedyPairOfEquiv]

@[simp, grind =]
lemma lovaszGreedyPairOfEquiv_snd (h zbar : Ω → ℝ) (ϑ : Fin (Fintype.card Ω) ≃ Ω) :
    (lovaszGreedyPairOfEquiv h zbar ϑ).2 = greedyVec (submodularReqFn h) ϑ := by
  rw [lovaszGreedyPairOfEquiv_def]

@[simp, grind =]
lemma lovaszGreedyPairOfEquiv_fst (h zbar : Ω → ℝ) (ϑ : Fin (Fintype.card Ω) ≃ Ω) :
    (lovaszGreedyPairOfEquiv h zbar ϑ).1 = greedyVec (submodularReqFn h) ϑ ⬝ᵥ zbar := by
  rw [lovaszGreedyPairOfEquiv_def]

/-- Canonical **Algorithm 3 (`Lovász Greedy`)** using the nonincreasing enumeration
`(exists_equiv_antitone zbar).choose`. -/
noncomputable def lovaszGreedyPair (h zbar : Ω → ℝ) : ℝ × (Ω → ℝ) :=
  lovaszGreedyPairOfEquiv h zbar (exists_equiv_antitone zbar).choose

lemma lovaszGreedyPair_def (h zbar : Ω → ℝ) :
    lovaszGreedyPair h zbar =
      lovaszGreedyPairOfEquiv h zbar (exists_equiv_antitone zbar).choose := by
  rw [lovaszGreedyPair]

/-- When `0 ≤ h`, `lovaszGreedyPairOfEquiv` returns an extreme point of `epmSet h` (and hence a
member of `epmSet h`). -/
theorem lovaszGreedyPairOfEquiv_mem_epmSet {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) (zbar : Ω → ℝ)
    (ϑ : Fin (Fintype.card Ω) ≃ Ω) :
    (lovaszGreedyPairOfEquiv h zbar ϑ).2 ∈ Set.extremePoints ℝ (epmSet h) ∧
      (lovaszGreedyPairOfEquiv h zbar ϑ).2 ∈ epmSet h := by
  have hext : (lovaszGreedyPairOfEquiv h zbar ϑ).2 ∈ Set.extremePoints ℝ (epmSet h) := by
    rw [epmSet_eq_extendedPolymatroid, lovaszGreedyPairOfEquiv_snd]
    exact greedyVec_mem_extremePoints_extendedPolymatroid (submodularReqFn_empty h)
      (isSubmodular_submodularReqFn hh) ϑ
  exact ⟨hext, hext.1⟩

/-- For any enumeration `ϑ` ordering `zbar` nonincreasingly (`Antitone (zbar ∘ ϑ)`), the value
returned by `lovaszGreedyPairOfEquiv` equals `extendedEnvFn h zbar` when `0 ≤ h`. -/
theorem lovaszGreedyPairOfEquiv_fst_eq {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) {zbar : Ω → ℝ}
    {ϑ : Fin (Fintype.card Ω) ≃ Ω} (hϑ : Antitone (zbar ∘ ϑ)) :
    (lovaszGreedyPairOfEquiv h zbar ϑ).1 = extendedEnvFn h zbar := by
  rw [lovaszGreedyPairOfEquiv_fst, extendedEnvFn_eq_lovaszExtension hh,
    lovaszExtension_eq_sum_greedyVec (submodularReqFn h) hϑ]
  exact Finset.sum_congr rfl fun ω _ ↦ mul_comm _ _

@[simp]
theorem lovaszGreedyPair_fst_eq {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω) (zbar : Ω → ℝ) :
    (lovaszGreedyPair h zbar).1 = extendedEnvFn h zbar :=
  lovaszGreedyPairOfEquiv_fst_eq hh (exists_equiv_antitone zbar).choose_spec

/-- One Newton iteration step of Algorithm 4 (`SepCut_{SA}`) along a single ray `(ry, rz)` from
`(ybar, zbar)`, maintaining `(λ, π, ζ)` in `ℝ≥0∞ × (Ω → ℝ) × ℝ` with a given tie-breaking rule
`chooseOrd`. -/
noncomputable def sepCutSAStepOfEquiv (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) (st : ℝ≥0∞ × (Ω → ℝ) × ℝ) : ℝ≥0∞ × (Ω → ℝ) × ℝ :=
  if st.2.2 < 0 ∧ st.1 ≠ ⊤ then
    let D := ry - st.2.1 ⬝ᵥ rz
    if D ≤ 0 then
      (⊤, st.2.1, st.2.2)
    else
      let lam' : ℝ := st.1.toReal - st.2.2 / D
      let z' := zbar + lam' • rz
      let y' := ybar + lam' * ry
      let pair := lovaszGreedyPairOfEquiv h z' (chooseOrd z')
      (ENNReal.ofReal lam', pair.2, y' - pair.1)
  else st

lemma sepCutSAStepOfEquiv_def (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) (st : ℝ≥0∞ × (Ω → ℝ) × ℝ) :
    sepCutSAStepOfEquiv h chooseOrd ybar zbar ry rz st =
      if st.2.2 < 0 ∧ st.1 ≠ ⊤ then
        let D := ry - st.2.1 ⬝ᵥ rz
        if D ≤ 0 then
          (⊤, st.2.1, st.2.2)
        else
          let lam' : ℝ := st.1.toReal - st.2.2 / D
          let z' := zbar + lam' • rz
          let y' := ybar + lam' * ry
          let pair := lovaszGreedyPairOfEquiv h z' (chooseOrd z')
          (ENNReal.ofReal lam', pair.2, y' - pair.1)
      else st := by
  rw [sepCutSAStepOfEquiv]

/-- `n`-step iterative state of Algorithm 4 (`SepCut_{SA}`) starting from `(0, π₀, ybar - ν₀)`
with `(ν₀, π₀) = lovaszGreedyPairOfEquiv h zbar (chooseOrd zbar)`. -/
noncomputable def sepCutSAStateOfEquiv (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) : ℕ → ℝ≥0∞ × (Ω → ℝ) × ℝ
  | 0 =>
    let pair := lovaszGreedyPairOfEquiv h zbar (chooseOrd zbar)
    (0, pair.2, ybar - pair.1)
  | n + 1 => sepCutSAStepOfEquiv h chooseOrd ybar zbar ry rz
    (sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz n)

@[simp]
lemma sepCutSAStateOfEquiv_zero (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) :
    sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz 0 =
      (0, (lovaszGreedyPairOfEquiv h zbar (chooseOrd zbar)).2,
        ybar - (lovaszGreedyPairOfEquiv h zbar (chooseOrd zbar)).1) := by
  rw [sepCutSAStateOfEquiv]

@[simp]
lemma sepCutSAStateOfEquiv_succ (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) (n : ℕ) :
    sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz (n + 1) =
      sepCutSAStepOfEquiv h chooseOrd ybar zbar ry rz
        (sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz n) := by
  rw [sepCutSAStateOfEquiv]

/-- Once `0 ≤ ζ` or `λ = ⊤`, `sepCutSAStateOfEquiv` stabilizes at all subsequent iterations. -/
theorem sepCutSAStateOfEquiv_stable (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) {n : ℕ}
    (hdone : 0 ≤ (sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz n).2.2 ∨
      (sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz n).1 = ⊤) :
    ∀ k ≥ n, sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz k =
      sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz n := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [sepCutSAStateOfEquiv_succ, ih, sepCutSAStepOfEquiv_def]
    rcases hdone with hζ | htop
    · simp [not_lt.mpr hζ]
    · simp [htop]

/-- Exit distance `η_j^*` produced after `n` iterations of Algorithm 4 (`SepCut_{SA}`). -/
noncomputable def sepCutSALambdaOfEquiv (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) (n : ℕ) : ℝ≥0∞ :=
  (sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz n).1

lemma sepCutSALambdaOfEquiv_def (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) (n : ℕ) :
    sepCutSALambdaOfEquiv h chooseOrd ybar zbar ry rz n =
      (sepCutSAStateOfEquiv h chooseOrd ybar zbar ry rz n).1 := by
  rw [sepCutSALambdaOfEquiv]

/-- Cut coefficient `ψ_j = (η_j^*)⁻¹.toReal` produced by Algorithm 4 (`SepCut_{SA}`). -/
noncomputable def sepCutSACoeffOfEquiv (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) (n : ℕ) : ℝ :=
  (sepCutSALambdaOfEquiv h chooseOrd ybar zbar ry rz n)⁻¹.toReal

lemma sepCutSACoeffOfEquiv_def (h : Ω → ℝ)
    (chooseOrd : (Ω → ℝ) → Fin (Fintype.card Ω) ≃ Ω) (ybar : ℝ) (zbar : Ω → ℝ) (ry : ℝ)
    (rz : Ω → ℝ) (n : ℕ) :
    sepCutSACoeffOfEquiv h chooseOrd ybar zbar ry rz n =
      (sepCutSALambdaOfEquiv h chooseOrd ybar zbar ry rz n)⁻¹.toReal := by
  rw [sepCutSACoeffOfEquiv]

/-- Algorithm 1 cut-trigger predicate `ybar < (lovaszGreedyPair h zbar).1`. -/
def sepCutSAIsCutFound (h zbar : Ω → ℝ) (ybar : ℝ) : Prop :=
  ybar < (lovaszGreedyPair h zbar).1

lemma sepCutSAIsCutFound_def (h zbar : Ω → ℝ) (ybar : ℝ) :
    sepCutSAIsCutFound h zbar ybar = (ybar < (lovaszGreedyPair h zbar).1) := by
  rw [sepCutSAIsCutFound]

@[simp, grind =]
lemma sepCutSAIsCutFound_iff {h zbar : Ω → ℝ} {ybar : ℝ} :
    sepCutSAIsCutFound h zbar ybar ↔ ybar < (lovaszGreedyPair h zbar).1 := by
  rw [sepCutSAIsCutFound]

/-- Failure of Algorithm 1 line 5 (`ybar ≥ νbar`, returning `CUTFOUND = FALSE`) holds if and only
if `extendedEnvFn h zbar ≤ ybar` when `0 ≤ h`. -/
theorem not_sepCutSAIsCutFound_iff_extendedEnvFn_le {h : Ω → ℝ} (hh : ∀ ω, 0 ≤ h ω)
    (zbar : Ω → ℝ) (ybar : ℝ) :
    ¬ sepCutSAIsCutFound h zbar ybar ↔ extendedEnvFn h zbar ≤ ybar := by
  rw [sepCutSAIsCutFound_iff, lovaszGreedyPair_fst_eq hh, not_lt]

private lemma greedyVec_const_one_fin_three (ϑ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    greedyVec (submodularReqFn (fun _ : Fin 3 ↦ (1 : ℝ))) ϑ = Pi.single (ϑ 0) 1 := by
  let h : Fin 3 → ℝ := fun _ ↦ 1
  ext ω
  by_cases hω : ω = ϑ 0
  · subst hω
    have hg := greedyVec_sigma (submodularReqFn h) ϑ 0
    have hp1 : chainPrefix ϑ (0 : Fin (Fintype.card (Fin 3))).succ = {ϑ 0} := by
      ext x
      rw [mem_chainPrefix_iff, Fin.val_succ, Fin.val_zero, Finset.mem_singleton]
      constructor
      · intro hlt
        have h0 : ϑ.symm x = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [← ϑ.apply_symm_apply x, h0]
      · rintro rfl
        simp
    have hp0 : chainPrefix ϑ (0 : Fin (Fintype.card (Fin 3))).castSucc = ∅ := by simp
    rw [hp1, hp0, submodularReqFn_singleton, submodularReqFn_empty, sub_zero] at hg
    simpa [h] using hg
  · have hpos : 0 < (ϑ.symm ω).val := by
      by_contra h0
      have h0' : ϑ.symm ω = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hω ((ϑ.apply_symm_apply ω).symm.trans (congrArg ϑ h0'))
    let i : Fin (Fintype.card (Fin 3)) := ϑ.symm ω
    have hi : ω = ϑ i := (ϑ.apply_symm_apply ω).symm
    have hg := greedyVec_sigma (submodularReqFn h) ϑ i
    have hi_ne : (chainPrefix ϑ i.castSucc).Nonempty :=
      ⟨ϑ 0, mem_chainPrefix_iff.mpr (by simpa [i] using hpos)⟩
    have hsucc_ne : (chainPrefix ϑ i.succ).Nonempty :=
      ⟨ϑ i, mem_chainPrefix_iff.mpr (by simp)⟩
    have hval1 : submodularReqFn h (chainPrefix ϑ i.succ) = 1 := by
      rw [submodularReqFn_of_nonempty h hsucc_ne]
      exact le_antisymm (Finset.sup'_le hsucc_ne _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' h hsucc_ne.choose_spec)
    have hval0 : submodularReqFn h (chainPrefix ϑ i.castSucc) = 1 := by
      rw [submodularReqFn_of_nonempty h hi_ne]
      exact le_antisymm (Finset.sup'_le hi_ne _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' h hi_ne.choose_spec)
    rw [← hi, hval1, hval0, sub_self] at hg
    dsimp only [h] at hg
    rw [hg, Pi.single_eq_of_ne hω]

private lemma argmax_fin3_eq_of_strict {z : Fin 3 → ℝ} (k : Fin 3) (hstrict : ∀ j ≠ k, z j < z k)
    {ϑ : Fin (Fintype.card (Fin 3)) ≃ Fin 3} (hϑ : Antitone (z ∘ ϑ)) : ϑ 0 = k := by
  have hge : z k ≤ z (ϑ 0) := by
    have := hϑ (show (0 : Fin (Fintype.card (Fin 3))) ≤ ϑ.symm k from Fin.zero_le _)
    simpa [Function.comp_apply, ϑ.apply_symm_apply] using this
  by_contra hne
  exact absurd hge (not_le_of_gt (hstrict (ϑ 0) hne))

private lemma sepCutSAStep_const_one_eq
    (chooseOrd : (Fin 3 → ℝ) → Fin (Fintype.card (Fin 3)) ≃ Fin 3)
    (ybar : ℝ) (zbar : Fin 3 → ℝ) (ry : ℝ) (rz : Fin 3 → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (k : Fin 3) (ζ : ℝ) (hζ : ζ < 0) (hD : 0 < ry - rz k) (k' : Fin 3)
    (hk' : (chooseOrd (zbar + (lam - ζ / (ry - rz k)) • rz)) 0 = k') :
    sepCutSAStepOfEquiv (fun _ : Fin 3 ↦ (1 : ℝ)) chooseOrd ybar zbar ry rz
        (ENNReal.ofReal lam, Pi.single k 1, ζ) =
      (ENNReal.ofReal (lam - ζ / (ry - rz k)), Pi.single k' 1,
        (ybar + (lam - ζ / (ry - rz k)) * ry) -
          (zbar + (lam - ζ / (ry - rz k)) • rz) k') := by
  rw [sepCutSAStepOfEquiv_def]
  have hcond : ζ < 0 ∧ ENNReal.ofReal lam ≠ ⊤ := ⟨hζ, ENNReal.ofReal_ne_top⟩
  have hdot_k : (Pi.single k (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ rz = rz k := by simp
  have hD_not : ¬ (ry - (Pi.single k (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ rz ≤ 0) := by
    rw [hdot_k]; exact not_le_of_gt hD
  have hlam_eq : (ENNReal.ofReal lam).toReal - ζ / (ry - (Pi.single k (1 : ℝ)) ⬝ᵥ rz) =
      lam - ζ / (ry - rz k) := by
    rw [ENNReal.toReal_ofReal hlam, hdot_k]
  simp only [hcond, ↓reduceIte, hD_not, hlam_eq]
  let lam' := lam - ζ / (ry - rz k)
  let z' := zbar + lam' • rz
  have hπ' : greedyVec (submodularReqFn (fun _ : Fin 3 ↦ (1 : ℝ))) (chooseOrd z') =
      Pi.single k' 1 := by
    rw [greedyVec_const_one_fin_three (chooseOrd z'), hk']
  rw [lovaszGreedyPairOfEquiv_def, hπ']
  simp only [single_dotProduct, one_mul]
  rfl

/-- **Discrepancy 3 counterexample**: on `Fin 3` with `h = ![1, 1, 1]`, `p = ![1/3, 1/3, 1/3]`,
`ε = 2/3`, `X = {x : Fin 1 → ℝ | 0 ≤ x 0}`, `A = 1`, fractional LP point
`(xbar, βbar) = (![0], ![1/2, 1/2, 1])`, rays `r 0 = (![1], ![-4/5, -1/5, 0])`,
`r 1 = (![1], ![-1/5, -4/5, 0])`, and tableau cone `P`, `(![1], ![0, 0, 1])` lies in `P` and
is `IsDetEquivFeasible` for Eq. (6), yet for every antitone `chooseOrd` and
`n ≥ 2`, Algorithm 4 (`SepCut_{SA}`) stops at `η₀^* = η₁^* = 5/2` and produces the invalid cut
`(2/5) * s 0 + (2/5) * s 1 < 1` at `(![1], ![0, 0, 1])`. -/
theorem exists_sepCutSA_invalid_cut_fin_three :
    ∃ (X : Set (Fin 1 → ℝ)) (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 3 → Fin 1 → ℝ)
      (p_prob : Fin 3 → ℝ) (ε : ℝ) (xbar : Fin 1 → ℝ) (βbar : Fin 3 → ℝ)
      (P : Set ((Fin 1 → ℝ) × (Fin 3 → ℝ))) (rx : Fin 2 → Fin 1 → ℝ)
      (rβ : Fin 2 → Fin 3 → ℝ) (φ : Fin 2 → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) → ℝ)
      (x_feas : Fin 1 → ℝ) (β_feas : Fin 3 → ℝ),
      (∀ ω, 0 < p_prob ω ∧ p_prob ω ≤ ε) ∧ ∑ ω, p_prob ω = 1 ∧ 0 < ε ∧ ε < 1 ∧
      (∀ ω k, 0 ≤ b ω k) ∧
      xbar ∈ X ∧ (∀ ω, 0 ≤ βbar ω ∧ βbar ω ≤ 1) ∧ ∑ ω, p_prob ω * βbar ω ≤ ε ∧
      (A *ᵥ xbar) 0 < extendedEnvFn (fun ω ↦ b ω 0) (fun ω ↦ 1 - βbar ω) ∧
      (∀ q ∈ P, ∀ j, 0 ≤ φ j q) ∧
      (∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j)) ∧
      (∀ j, φ j (xbar, βbar) = 0) ∧
      (x_feas, β_feas) ∈ P ∧
      IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p_prob ε x_feas β_feas ∧
      ∀ (chooseOrd : (Fin 3 → ℝ) → Fin 3 ≃ Fin 3),
        (∀ z, Antitone (z ∘ chooseOrd z)) →
        ∀ n ≥ 2,
          ∑ j : Fin 2, sepCutSACoeffOfEquiv (fun ω ↦ b ω 0) chooseOrd
            ((A *ᵥ xbar) 0) (fun ω ↦ 1 - βbar ω) (A 0 ⬝ᵥ rx j) (-rβ j) n *
            φ j (x_feas, β_feas) < 1 := by
  let X : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  let p_prob : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let ε : ℝ := 2 / 3
  let xbar : Fin 1 → ℝ := 0
  let βbar : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 2, 1]
  let rx : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let rβ : Fin 2 → Fin 3 → ℝ := ![fun ω ↦ ![-4 / 5, -1 / 5, 0] ω, fun ω ↦ ![-1 / 5, -4 / 5, 0] ω]
  let φ : Fin 2 → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) → ℝ :=
    ![fun q ↦ (4 * (1 - q.2 0 - 1 / 2) - (1 - q.2 1 - 1 / 2)) / 3,
      fun q ↦ (-(1 - q.2 0 - 1 / 2) + 4 * (1 - q.2 1 - 1 / 2)) / 3]
  let P : Set ((Fin 1 → ℝ) × (Fin 3 → ℝ)) :=
    {q | ∃ s : Fin 2 → ℝ, (∀ j, 0 ≤ s j) ∧ q = (xbar, βbar) + ∑ j, s j • (rx j, rβ j)}
  let x_feas : Fin 1 → ℝ := fun _ ↦ 1
  let β_feas : Fin 3 → ℝ := ![0, 0, 1]
  have hp_prob : ∀ ω, 0 < p_prob ω ∧ p_prob ω ≤ ε := fun _ ↦ by norm_num [p_prob, ε]
  have hsum_p : ∑ ω, p_prob ω = 1 := by norm_num [p_prob, Fin.sum_univ_three]
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hb_nn : ∀ ω k, 0 ≤ b ω k := fun _ _ ↦ zero_le_one
  have hxbar_X : xbar ∈ X := by simp [X, xbar]
  have hβbar_box : ∀ ω, 0 ≤ βbar ω ∧ βbar ω ≤ 1 := fun ω ↦ by
    fin_cases ω <;> norm_num [βbar]
  have hβbar_sum : ∑ ω, p_prob ω * βbar ω ≤ ε := by
    norm_num [p_prob, βbar, ε, Fin.sum_univ_three]
  have hlt_env : (A *ᵥ xbar) 0 < extendedEnvFn (fun ω ↦ b ω 0) (fun ω ↦ 1 - βbar ω) := by
    let h0 : Fin 3 → ℝ := fun ω ↦ b ω 0
    have hh0 : ∀ ω, 0 ≤ h0 ω := fun ω ↦ hb_nn ω 0
    let ϑ₀ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    have hanti : Antitone ((fun ω ↦ 1 - βbar ω) ∘ ϑ₀) := fun i j hij ↦ by
      change 1 - βbar (ϑ₀ j) ≤ 1 - βbar (ϑ₀ i)
      have hij' : ϑ₀ i ≤ ϑ₀ j := hij
      generalize ha : ϑ₀ i = a at hij' ⊢
      generalize hb' : ϑ₀ j = b' at hij' ⊢
      fin_cases a <;> fin_cases b' <;> first | exact absurd hij' (by decide) | norm_num [βbar]
    rw [extendedEnvFn_eq_lovaszExtension hh0,
      lovaszExtension_eq_sum_greedyVec (submodularReqFn h0) hanti]
    change (A *ᵥ xbar) 0 < (fun ω ↦ 1 - βbar ω) ⬝ᵥ
      greedyVec (submodularReqFn (fun _ : Fin 3 ↦ (1 : ℝ))) ϑ₀
    rw [greedyVec_const_one_fin_three ϑ₀, dotProduct_single, mul_one]
    have h0_eq : ϑ₀ 0 = 0 := rfl
    rw [h0_eq]
    norm_num [A, xbar, βbar]
  have hφ_of_s : ∀ (s : Fin 2 → ℝ) (j : Fin 2),
      φ j ((xbar, βbar) + ∑ k, s k • (rx k, rβ k)) = s j := fun s j ↦ by
    fin_cases j <;>
    · dsimp only [φ, βbar, rβ]; norm_num [Fin.sum_univ_two]; ring
  have hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q := by
    rintro q ⟨s, hs, rfl⟩ j
    rw [hφ_of_s s j]
    exact hs j
  have hrep : ∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j) := by
    rintro q ⟨s, -, rfl⟩
    simp only [hφ_of_s]
  have hqbar0 : ∀ j, φ j (xbar, βbar) = 0 := fun j ↦ by
    fin_cases j <;> norm_num [φ, βbar]
  have hfeas_P : (x_feas, β_feas) ∈ P := by
    refine ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, ?_⟩
    ext k
    · fin_cases k
      norm_num [x_feas, xbar, rx, Prod.fst_sum, Fin.sum_univ_two]
    · fin_cases k <;> norm_num [β_feas, βbar, rβ, Prod.snd_sum, Fin.sum_univ_two]
  have hfeas_det :
      IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p_prob ε x_feas β_feas := by
    simp only [isDetEquivFeasible_iff, mem_nonRecourseScenarioSet_iff]
    refine ⟨by norm_num [X, x_feas], fun ω ↦ by fin_cases ω <;> simp [β_feas], fun ω h0 i ↦ ?_,
      by norm_num [p_prob, β_feas, ε, Fin.sum_univ_three]⟩
    fin_cases i
    fin_cases ω
    · norm_num [A, x_feas, b]
    · norm_num [A, x_feas, b]
    · norm_num [β_feas] at h0
  refine ⟨X, A, b, p_prob, ε, xbar, βbar, P, rx, rβ, φ, x_feas, β_feas, hp_prob, hsum_p,
    hε0, hε1, hb_nn, hxbar_X, hβbar_box, hβbar_sum, hlt_env, hnn, hrep, hqbar0, hfeas_P,
    hfeas_det, fun chooseOrd hord n hn ↦ ?_⟩
  let ord : (Fin 3 → ℝ) → Fin (Fintype.card (Fin 3)) ≃ Fin 3 := chooseOrd
  have hord' : ∀ z, Antitone (z ∘ ord z) := hord
  let h : Fin 3 → ℝ := fun _ ↦ 1
  let ybar : ℝ := (A *ᵥ xbar) 0
  let zbar : Fin 3 → ℝ := fun ω ↦ 1 - βbar ω
  have hy0 : ybar = 0 := by simp [ybar, A, xbar]
  have hz0_val : zbar = ![(1 / 2 : ℝ), 1 / 2, 0] := by
    ext ω; fin_cases ω <;> norm_num [zbar, βbar]
  have hargmax0 : (ord zbar) 0 = 0 ∨ (ord zbar) 0 = 1 := by
    have hle : zbar 0 ≤ zbar ((ord zbar) 0) := by
      have h0le : (0 : Fin (Fintype.card (Fin 3))) ≤ (ord zbar).symm 0 := Fin.zero_le _
      have hanti := hord' zbar h0le
      dsimp [Function.comp_apply] at hanti
      rwa [(ord zbar).apply_symm_apply] at hanti
    match h0 : (ord zbar) 0 with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | 2 => rw [h0, hz0_val] at hle; norm_num at hle
  have hst0_eq : ∀ {ry : ℝ} {rz : Fin 3 → ℝ},
      sepCutSAStateOfEquiv h ord ybar zbar ry rz 0 =
        (ENNReal.ofReal 0, Pi.single ((ord zbar) 0) 1, -1 / 2) := fun {ry rz} ↦ by
    have hg : greedyVec (submodularReqFn h) (ord zbar) = Pi.single ((ord zbar) 0) 1 :=
      greedyVec_const_one_fin_three (ord zbar)
    rw [sepCutSAStateOfEquiv_zero, lovaszGreedyPairOfEquiv_def, hg, ENNReal.ofReal_zero, hy0,
      single_dotProduct, one_mul]
    rcases hargmax0 with h0 | h1
    · rw [h0, hz0_val]; norm_num
    · rw [h1, hz0_val]; norm_num
  have hstep_ray0 : ∀ k ≥ 2,
      sepCutSALambdaOfEquiv h ord ybar zbar (A 0 ⬝ᵥ rx 0) (-rβ 0) k =
        ENNReal.ofReal (5 / 2 : ℝ) := by
    let ry0 : ℝ := A 0 ⬝ᵥ rx 0
    let rz0 : Fin 3 → ℝ := -rβ 0
    have hry0 : ry0 = 1 := by simp [ry0, A, rx, dotProduct]
    have hrz0 : rz0 = ![(4 / 5 : ℝ), 1 / 5, 0] := by
      ext ω; fin_cases ω <;> norm_num [rz0, rβ]
    have hdone2 :
        sepCutSAStateOfEquiv h ord ybar zbar ry0 rz0 2 =
          (ENNReal.ofReal (5 / 2 : ℝ), Pi.single 0 1, 0) := by
      rcases hargmax0 with h0 | h1
      · have hst1 : sepCutSAStateOfEquiv h ord ybar zbar ry0 rz0 1 =
            (ENNReal.ofReal (5 / 2 : ℝ), Pi.single 0 1, 0) := by
          rw [sepCutSAStateOfEquiv_succ, hst0_eq, h0]
          have hst := sepCutSAStep_const_one_eq ord ybar zbar ry0 rz0 0 le_rfl 0 (-1 / 2)
            (by norm_num) (by rw [hry0, hrz0]; norm_num) 0
            (argmax_fin3_eq_of_strict 0 (fun j hj ↦ by
              fin_cases j <;> simp at hj <;> norm_num [hz0_val, hrz0, hry0]) (hord' _))
          rw [show (0 : ℝ) - (-1 / 2 : ℝ) / (ry0 - rz0 0) = 5 / 2 by
            rw [hry0, hrz0]; norm_num] at hst
          rw [hst, hy0, hry0, hz0_val, hrz0]
          exact Prod.ext rfl (Prod.ext rfl (by norm_num))
        rw [sepCutSAStateOfEquiv_succ, hst1, sepCutSAStepOfEquiv_def]
        simp
      · have hst1 : sepCutSAStateOfEquiv h ord ybar zbar ry0 rz0 1 =
            (ENNReal.ofReal (5 / 8 : ℝ), Pi.single 0 1, -3 / 8) := by
          rw [sepCutSAStateOfEquiv_succ, hst0_eq, h1]
          have hst := sepCutSAStep_const_one_eq ord ybar zbar ry0 rz0 0 le_rfl 1 (-1 / 2)
            (by norm_num) (by rw [hry0, hrz0]; norm_num) 0
            (argmax_fin3_eq_of_strict 0 (fun j hj ↦ by
              fin_cases j <;> simp at hj <;> norm_num [hz0_val, hrz0, hry0]) (hord' _))
          rw [show (0 : ℝ) - (-1 / 2 : ℝ) / (ry0 - rz0 1) = 5 / 8 by
            rw [hry0, hrz0]; norm_num] at hst
          rw [hst, hy0, hry0, hz0_val, hrz0]
          exact Prod.ext rfl (Prod.ext rfl (by norm_num))
        rw [sepCutSAStateOfEquiv_succ, hst1]
        have hst2 := sepCutSAStep_const_one_eq ord ybar zbar ry0 rz0 (5 / 8)
          (by norm_num) 0 (-3 / 8) (by norm_num) (by rw [hry0, hrz0]; norm_num) 0
          (argmax_fin3_eq_of_strict 0 (fun j hj ↦ by
            fin_cases j <;> simp at hj <;> norm_num [hz0_val, hrz0, hry0]) (hord' _))
        rw [show (5 / 8 : ℝ) - (-3 / 8 : ℝ) / (ry0 - rz0 0) = 5 / 2 by
          rw [hry0, hrz0]; norm_num] at hst2
        rw [hst2, hy0, hry0, hz0_val, hrz0]
        exact Prod.ext rfl (Prod.ext rfl (by norm_num))
    intro k hk
    have hstab := sepCutSAStateOfEquiv_stable h ord ybar zbar ry0 rz0
      (Or.inl (by rw [hdone2])) k hk
    rw [sepCutSALambdaOfEquiv_def, hstab, hdone2]
  have hstep_ray1 : ∀ k ≥ 2,
      sepCutSALambdaOfEquiv h ord ybar zbar (A 0 ⬝ᵥ rx 1) (-rβ 1) k =
        ENNReal.ofReal (5 / 2 : ℝ) := by
    let ry1 : ℝ := A 0 ⬝ᵥ rx 1
    let rz1 : Fin 3 → ℝ := -rβ 1
    have hry1 : ry1 = 1 := by simp [ry1, A, rx, dotProduct]
    have hrz1 : rz1 = ![(1 / 5 : ℝ), 4 / 5, 0] := by
      ext ω; fin_cases ω <;> norm_num [rz1, rβ]
    have hdone2 :
        sepCutSAStateOfEquiv h ord ybar zbar ry1 rz1 2 =
          (ENNReal.ofReal (5 / 2 : ℝ), Pi.single 1 1, 0) := by
      rcases hargmax0 with h0 | h1
      · have hst1 : sepCutSAStateOfEquiv h ord ybar zbar ry1 rz1 1 =
            (ENNReal.ofReal (5 / 8 : ℝ), Pi.single 1 1, -3 / 8) := by
          rw [sepCutSAStateOfEquiv_succ, hst0_eq, h0]
          have hst := sepCutSAStep_const_one_eq ord ybar zbar ry1 rz1 0 le_rfl 0 (-1 / 2)
            (by norm_num) (by rw [hry1, hrz1]; norm_num) 1
            (argmax_fin3_eq_of_strict 1 (fun j hj ↦ by
              fin_cases j <;> simp at hj <;> norm_num [hz0_val, hrz1, hry1]) (hord' _))
          rw [show (0 : ℝ) - (-1 / 2 : ℝ) / (ry1 - rz1 0) = 5 / 8 by
            rw [hry1, hrz1]; norm_num] at hst
          rw [hst, hy0, hry1, hz0_val, hrz1]
          exact Prod.ext rfl (Prod.ext rfl (by norm_num))
        rw [sepCutSAStateOfEquiv_succ, hst1]
        have hst2 := sepCutSAStep_const_one_eq ord ybar zbar ry1 rz1 (5 / 8)
          (by norm_num) 1 (-3 / 8) (by norm_num) (by rw [hry1, hrz1]; norm_num) 1
          (argmax_fin3_eq_of_strict 1 (fun j hj ↦ by
            fin_cases j <;> simp at hj <;> norm_num [hz0_val, hrz1, hry1]) (hord' _))
        rw [show (5 / 8 : ℝ) - (-3 / 8 : ℝ) / (ry1 - rz1 1) = 5 / 2 by
          rw [hry1, hrz1]; norm_num] at hst2
        rw [hst2, hy0, hry1, hz0_val, hrz1]
        exact Prod.ext rfl (Prod.ext rfl (by norm_num))
      · have hst1 : sepCutSAStateOfEquiv h ord ybar zbar ry1 rz1 1 =
            (ENNReal.ofReal (5 / 2 : ℝ), Pi.single 1 1, 0) := by
          rw [sepCutSAStateOfEquiv_succ, hst0_eq, h1]
          have hst := sepCutSAStep_const_one_eq ord ybar zbar ry1 rz1 0 le_rfl 1 (-1 / 2)
            (by norm_num) (by rw [hry1, hrz1]; norm_num) 1
            (argmax_fin3_eq_of_strict 1 (fun j hj ↦ by
              fin_cases j <;> simp at hj <;> norm_num [hz0_val, hrz1, hry1]) (hord' _))
          rw [show (0 : ℝ) - (-1 / 2 : ℝ) / (ry1 - rz1 1) = 5 / 2 by
            rw [hry1, hrz1]; norm_num] at hst
          rw [hst, hy0, hry1, hz0_val, hrz1]
          exact Prod.ext rfl (Prod.ext rfl (by norm_num))
        rw [sepCutSAStateOfEquiv_succ, hst1, sepCutSAStepOfEquiv_def]
        simp
    intro k hk
    have hstab := sepCutSAStateOfEquiv_stable h ord ybar zbar ry1 rz1
      (Or.inl (by rw [hdone2])) k hk
    rw [sepCutSALambdaOfEquiv_def, hstab, hdone2]
  have hcoef0 : sepCutSACoeffOfEquiv h ord ybar zbar (A 0 ⬝ᵥ rx 0) (-rβ 0) n = 2 / 5 := by
    rw [sepCutSACoeffOfEquiv_def, hstep_ray0 n hn, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hcoef1 : sepCutSACoeffOfEquiv h ord ybar zbar (A 0 ⬝ᵥ rx 1) (-rβ 1) n = 2 / 5 := by
    rw [sepCutSACoeffOfEquiv_def, hstep_ray1 n hn, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hφ0 : φ 0 (x_feas, β_feas) = 1 / 2 := by norm_num [φ, β_feas]
  have hφ1 : φ 1 (x_feas, β_feas) = 1 / 2 := by norm_num [φ, β_feas]
  rw [Fin.sum_univ_two]
  change sepCutSACoeffOfEquiv h ord ybar zbar (A 0 ⬝ᵥ rx 0) (-rβ 0) n *
      φ 0 (x_feas, β_feas) +
      sepCutSACoeffOfEquiv h ord ybar zbar (A 0 ⬝ᵥ rx 1) (-rβ 1) n *
      φ 1 (x_feas, β_feas) < 1
  rw [hcoef0, hcoef1, hφ0, hφ1]
  norm_num

end SubmodularSeparation

end Papers.arxiv_2609_33946
