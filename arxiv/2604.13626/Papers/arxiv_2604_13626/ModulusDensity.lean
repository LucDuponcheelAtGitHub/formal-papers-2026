module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. S. Behmanush, M. Küçükaslan, "A
   generalization of the Lebesgue density theorem via modulus density", arXiv:2604.13626v1,
   https://arxiv.org/abs/2604.13626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.DensityTopology
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Modulus Functions, Modulus Density Points, and Condition (A)

This module formalizes Section 1 (Definitions 1–4, Proposition 1, and Theorems 1–4) of
H. S. Behmanush and M. Küçükaslan, *A generalization of the Lebesgue density theorem via modulus
density* (`arXiv:2604.13626v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2604_13626.IsModulus`, `Papers.arxiv_2604_13626.ModulusFunction`: modulus
  functions $\gamma : [0, \infty) \to [0, \infty)$ together with basic subadditivity, monotonicity,
  and continuity lemmas and standard examples (`idModulus`, `rpowModulus`, `ratModulus`).
* `Papers.arxiv_2604_13626.rightModulusDensityAt`,
  `Papers.arxiv_2604_13626.leftModulusDensityAt`, `Papers.arxiv_2604_13626.modulusDensityAt`,
  `Papers.arxiv_2604_13626.modulusDensityPoints`,
  `Papers.arxiv_2604_13626.rightModulusDensityPoints`,
  `Papers.arxiv_2604_13626.leftModulusDensityPoints`,
  `Papers.arxiv_2604_13626.IsModulusDispersionPoint`: one-sided and two-sided $\gamma$-densities,
  $\gamma$-density points, and $\gamma$-dispersion points.
* `Papers.arxiv_2604_13626.mem_modulusDensityPoints_iff_mem_left_and_right`: characterization of
  $\gamma$-density points as simultaneous left and right $\gamma$-density points.
* `Papers.arxiv_2604_13626.modulusDensityPoints_eq_of_asymp_equiv`: invariance of
  $\mathcal{D}_\gamma(A)$ under asymptotic equivalence of modulus functions near $0^+$.
* `Papers.arxiv_2604_13626.modulusDensityPoints_subset_lebesgueDensityPoints`: every
  $\gamma$-density point of a Lebesgue-measurable set is a Lebesgue density point.
* `Papers.arxiv_2604_13626.SatisfiesConditionA`,
  `Papers.arxiv_2604_13626.lebesgueDensityPoints_subset_modulusDensityPoints_of_conditionA`,
  `Papers.arxiv_2604_13626.modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA`,
  `Papers.arxiv_2604_13626.measure_symmDiff_modulusDensityPoints_eq_zero`: Condition (A) and the
  modulus Lebesgue Density Theorem.

## Source correspondence

* `main.tex` (`arXiv:2604.13626v1`, Section 1):
  * Definition 1 (lines 113–126): `IsModulus`, `ModulusFunction`, `ModulusFunction.sub_le_sub_left`,
    `idModulus`, `rpowModulus`, `ratModulus`.
  * Definition 2 (lines 127–138): `rightModulusDensityAt`, `leftModulusDensityAt`,
    `modulusDensityAt`, `modulusDensityPoints`, `rightModulusDensityPoints`,
    `leftModulusDensityPoints`, `modulusDensityPoints_idModulus_eq_essentialInterior`.
  * Definition 3 (lines 139–142): `IsModulusDispersionPoint`.
  * Theorem 1 (lines 144–214): `mem_modulusDensityPoints_iff_mem_left_and_right`.
  * Proposition 1 (lines 222–238): `modulusDensityPoints_eq_of_asymp_equiv`.
  * Theorem 2 (lines 239–255): `modulusDensityPoints_subset_lebesgueDensityPoints`.
  * Definition 4 (lines 327–334): `SatisfiesConditionA`.
  * Theorem 3 (lines 335–364): `lebesgueDensityPoints_subset_modulusDensityPoints_of_conditionA`.
  * Theorem 4 (lines 366–384):
    `modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA`,
    `measure_symmDiff_modulusDensityPoints_eq_zero`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_13626

/-! ### Modulus functions -/

/-- A function `γ : ℝ → ℝ` is a **modulus function** on `[0, ∞)` if `γ(a) = 0 ↔ a = 0` on
`[0, ∞)`, `γ` is non-negative and subadditive on `[0, ∞)`, right-continuous at `0`, and
monotone (non-decreasing) on `[0, ∞)`. -/
@[expose] def IsModulus (γ : ℝ → ℝ) : Prop :=
  (∀ a : ℝ, 0 ≤ a → 0 ≤ γ a) ∧
  (∀ a : ℝ, 0 ≤ a → (γ a = 0 ↔ a = 0)) ∧
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → γ (a + b) ≤ γ a + γ b) ∧
  ContinuousWithinAt γ (Ici 0) 0 ∧
  MonotoneOn γ (Ici 0)

/-- Definitional unfolding of `IsModulus`. -/
theorem isModulus_def (γ : ℝ → ℝ) :
    IsModulus γ =
      ((∀ a : ℝ, 0 ≤ a → 0 ≤ γ a) ∧
        (∀ a : ℝ, 0 ≤ a → (γ a = 0 ↔ a = 0)) ∧
        (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → γ (a + b) ≤ γ a + γ b) ∧
        ContinuousWithinAt γ (Ici 0) 0 ∧
        MonotoneOn γ (Ici 0)) := rfl

/-- Bundled modulus function `γ : [0, ∞) → [0, ∞)` (extended to `ℝ → ℝ` by totalization). -/
@[ext]
structure ModulusFunction where
  /-- Underlying real-valued function. -/
  toFun : ℝ → ℝ
  /-- Non-negativity on `[0, ∞)`. -/
  nonneg' : ∀ a : ℝ, 0 ≤ a → 0 ≤ toFun a
  /-- Vanishing strictly at `0` on `[0, ∞)`. -/
  eq_zero_iff' : ∀ a : ℝ, 0 ≤ a → (toFun a = 0 ↔ a = 0)
  /-- Subadditivity on `[0, ∞)`. -/
  subadditive' : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → toFun (a + b) ≤ toFun a + toFun b
  /-- Right-continuity at `0`. -/
  continuousWithinAt_zero' : ContinuousWithinAt toFun (Ici 0) 0
  /-- Monotonicity (non-decreasingness) on `[0, ∞)`. -/
  monotoneOn' : MonotoneOn toFun (Ici 0)

instance instCoeFunModulusFunction : CoeFun ModulusFunction (fun _ ↦ ℝ → ℝ) where
  coe := ModulusFunction.toFun

namespace ModulusFunction

variable (γ : ModulusFunction)

/-- The underlying function of a `ModulusFunction` satisfies `IsModulus`. -/
theorem isModulus : IsModulus γ :=
  ⟨γ.nonneg', γ.eq_zero_iff', γ.subadditive', γ.continuousWithinAt_zero', γ.monotoneOn'⟩

/-- Non-negativity of `γ a` for `0 ≤ a`. -/
theorem nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ γ a := γ.nonneg' a ha

/-- Characterization of `γ a = 0` for `0 ≤ a`. -/
theorem eq_zero_iff {a : ℝ} (ha : 0 ≤ a) : γ a = 0 ↔ a = 0 := γ.eq_zero_iff' a ha

/-- Every modulus function vanishes at `0`. -/
@[simp] theorem apply_zero : γ 0 = 0 := (γ.eq_zero_iff le_rfl).2 rfl

/-- Every modulus function is strictly positive on `(0, ∞)`. -/
theorem pos_of_pos {a : ℝ} (ha : 0 < a) : 0 < γ a :=
  lt_of_le_of_ne (γ.nonneg ha.le) (fun h ↦ ha.ne' ((γ.eq_zero_iff ha.le).1 h.symm))

/-- Characterization of `0 < γ a` for `0 ≤ a`. -/
@[simp] theorem apply_pos_iff {a : ℝ} (ha : 0 ≤ a) : 0 < γ a ↔ 0 < a :=
  ⟨fun h ↦ lt_of_le_of_ne ha (fun h0 ↦ by subst h0; simp at h), γ.pos_of_pos⟩

/-- Subadditivity of `γ` on `[0, ∞)`. -/
theorem subadditive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : γ (a + b) ≤ γ a + γ b :=
  γ.subadditive' a b ha hb

/-- Right-continuity of `γ` at `0`. -/
theorem continuousWithinAt_zero : ContinuousWithinAt γ (Ici 0) 0 :=
  γ.continuousWithinAt_zero'

/-- Monotonicity of `γ` on `[0, ∞)`. -/
theorem monotoneOn : MonotoneOn γ (Ici 0) := γ.monotoneOn'

/-- Monotonicity evaluation helper on `[0, ∞)`. -/
theorem mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : γ a ≤ γ b :=
  γ.monotoneOn ha (ha.trans hab) hab

/-- Subadditivity implies `γ(a) - γ(b) ≤ γ(a - b)` for `0 ≤ b ≤ a`. -/
theorem sub_le_sub_left {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : γ a - γ b ≤ γ (a - b) := by
  have hsub : 0 ≤ a - b := sub_nonneg.2 hba
  have h := γ.subadditive hb hsub
  rw [add_sub_cancel] at h
  linarith

/-- Modulus bound `|γ(s) - γ(t)| ≤ γ(|s - t|)` for `s, t ≥ 0`. -/
theorem abs_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |γ s - γ t| ≤ γ |s - t| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.2 (γ.mono hs hst)), neg_sub,
      abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
    exact γ.sub_le_sub_left hs hst
  · rw [abs_of_nonneg (sub_nonneg.2 (γ.mono ht hts)), abs_of_nonneg (sub_nonneg.2 hts)]
    exact γ.sub_le_sub_left ht hts

/-- Right-hand limit `γ(h) → 0` as `h → 0⁺`. -/
theorem tendsto_nhdsWithin_zero : Tendsto γ (𝓝[>] 0) (𝓝 0) := by
  have h := γ.continuousWithinAt_zero.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  simpa only [apply_zero] using h

/-- Every modulus function is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici : ContinuousOn γ (Ici 0) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h0 := Metric.tendsto_nhdsWithin_nhds.1 γ.continuousWithinAt_zero ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := h0
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc
    |γ t - γ s| ≤ γ |t - s| := γ.abs_sub_le ht hs
    _ = |γ |t - s| - γ 0| := by
      rw [apply_zero, sub_zero, abs_of_nonneg (γ.nonneg (abs_nonneg _))]
    _ < ε := hδ_bound (abs_nonneg _) (by simpa only [Real.dist_eq, sub_zero, abs_abs] using hdist)

/-- Doubling bound `γ(2a) ≤ 2γ(a)` for `0 ≤ a`. -/
theorem two_mul_le {a : ℝ} (ha : 0 ≤ a) : γ (2 * a) ≤ 2 * γ a := by
  have h1 := γ.subadditive ha ha
  have h2 : a + a = 2 * a := (two_mul a).symm
  rw [h2] at h1
  linarith

/-- Natural-multiple subadditivity `γ(n * a) ≤ n * γ(a)` for `0 ≤ a`. -/
theorem nsmul_le : ∀ (n : ℕ) {a : ℝ}, 0 ≤ a → γ (n * a) ≤ n * γ a
  | 0, a, _ => by simp
  | n + 1, a, ha => by
    push_cast
    calc
      γ ((n + 1) * a) = γ (n * a + a) := by ring_nf
      _ ≤ γ (n * a) + γ a := γ.subadditive (mul_nonneg (Nat.cast_nonneg n) ha) ha
      _ ≤ n * γ a + γ a := add_le_add_left (nsmul_le n ha) _
      _ = (n + 1) * γ a := by ring

/-- If `0 < a ≤ N * x` with `0 ≤ x`, then `γ(a) ≤ N * γ(x)`. -/
theorem le_nat_mul_of_le {a x : ℝ} {N : ℕ} (ha : 0 < a) (hx : 0 ≤ x) (hax : a ≤ N * x) :
    γ a ≤ N * γ x :=
  (γ.mono ha.le hax).trans (γ.nsmul_le N hx)

end ModulusFunction

/-! ### Standard examples of modulus functions -/

/-- The identity modulus function `γ(t) = t` (recovering classical Lebesgue density). -/
@[expose] def idModulus : ModulusFunction where
  toFun := id
  nonneg' _ ha := ha
  eq_zero_iff' _ _ := Iff.rfl
  subadditive' _ _ _ _ := le_rfl
  continuousWithinAt_zero' := continuous_id.continuousWithinAt
  monotoneOn' _ _ _ _ hab := hab

@[simp] theorem idModulus_apply (t : ℝ) : idModulus t = t := rfl

/-- The fractional power modulus function `γ(t) = t ^ p` (`0 < p < 1`) on `[0, ∞)`. -/
@[expose] noncomputable def rpowModulus (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ModulusFunction where
  toFun t := if 0 ≤ t then t ^ p else 0
  nonneg' t ht := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact Real.rpow_nonneg ht p
  eq_zero_iff' t ht := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact Real.rpow_eq_zero ht hp0.ne'
  subadditive' a b ha hb := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (add_nonneg ha hb) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ha h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb h]
    exact Real.rpow_add_le_add_rpow ha hb hp0.le hp1.le
  continuousWithinAt_zero' := by
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ p) (Ici 0) 0 :=
      (Real.continuous_rpow_const hp0.le).continuousWithinAt
    refine hcont.congr (fun t ht ↦ ite_eq_left_iff.mpr fun (h : ¬ 0 ≤ t) ↦ absurd ht h) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  monotoneOn' a ha b hb hab := by
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha0 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb0 h]
    exact Real.rpow_le_rpow ha0 hab hp0.le

@[simp] theorem rpowModulus_apply_of_nonneg {p : ℝ} {hp0 : 0 < p} {hp1 : p < 1} {t : ℝ}
    (ht : 0 ≤ t) : rpowModulus p hp0 hp1 t = t ^ p :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- The rational concave modulus function `γ(t) = t / (1 + t)` on `[0, ∞)`. -/
@[expose] noncomputable def ratModulus : ModulusFunction where
  toFun t := if 0 ≤ t then t / (1 + t) else 0
  nonneg' t ht := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    positivity
  eq_zero_iff' t ht := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    have hden : 1 + t ≠ 0 := by linarith
    simp [hden]
  subadditive' a b ha hb := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (add_nonneg ha hb) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ha h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb h]
    have h1 : 0 < 1 + a := by linarith
    have h2 : 0 < 1 + b := by linarith
    have h12 : 0 < 1 + (a + b) := by linarith
    rw [div_le_iff₀ h12]
    have ha_eq : a / (1 + a) * (1 + (a + b)) = a + a * b / (1 + a) := by
      field_simp [h1.ne']
      ring
    have hb_eq : b / (1 + b) * (1 + (a + b)) = b + a * b / (1 + b) := by
      field_simp [h2.ne']
      ring
    rw [add_mul, ha_eq, hb_eq]
    have hpos1 : 0 ≤ a * b / (1 + a) := by positivity
    have hpos2 : 0 ≤ a * b / (1 + b) := by positivity
    linarith
  continuousWithinAt_zero' := by
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ t / (1 + t)) (Ici 0) 0 := by
      refine ContinuousAt.continuousWithinAt ?_
      exact continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    refine hcont.congr (fun t ht ↦ ite_eq_left_iff.mpr fun (h : ¬ 0 ≤ t) ↦ absurd ht h) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  monotoneOn' a ha b hb hab := by
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha0 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb0 h]
    have h1 : 0 < 1 + a := by linarith
    have h2 : 0 < 1 + b := by linarith
    rw [div_le_div_iff₀ h1 h2]
    nlinarith

@[simp] theorem ratModulus_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ratModulus t = t / (1 + t) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-! ### Modulus densities and modulus density points -/

/-- `A` has **right `γ`-density** `d` at `x` when
`γ(|(x, x + α) ∩ A|) / γ(α) → d` as `α → 0⁺`. -/
@[expose] def rightModulusDensityAt (γ : ModulusFunction) (A : Set ℝ) (x d : ℝ) : Prop :=
  Tendsto (fun α : ℝ ↦ γ (volume.real (Ioo x (x + α) ∩ A)) / γ α) (𝓝[>] 0) (𝓝 d)

/-- `A` has **left `γ`-density** `d` at `x` when
`γ(|(x - α, x) ∩ A|) / γ(α) → d` as `α → 0⁺`. -/
@[expose] def leftModulusDensityAt (γ : ModulusFunction) (A : Set ℝ) (x d : ℝ) : Prop :=
  Tendsto (fun α : ℝ ↦ γ (volume.real (Ioo (x - α) x ∩ A)) / γ α) (𝓝[>] 0) (𝓝 d)

/-- `A` has **`γ`-density** `d` at `x` when
`γ(|(x - α, x + α) ∩ A|) / γ(2α) → d` as `α → 0⁺`. -/
@[expose] def modulusDensityAt (γ : ModulusFunction) (A : Set ℝ) (x d : ℝ) : Prop :=
  Tendsto (fun α : ℝ ↦ γ (volume.real (Ioo (x - α) (x + α) ∩ A)) / γ (2 * α)) (𝓝[>] 0) (𝓝 d)

/-- The set $\mathcal{D}_\gamma(A)$ of **`γ`-density points** of `A`, i.e., points `x` at which
`Aᶜ` has `γ`-density `0`. -/
@[expose] def modulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) : Set ℝ :=
  {x : ℝ | modulusDensityAt γ Aᶜ x 0}

/-- Definitional unfolding of `modulusDensityPoints`. -/
theorem modulusDensityPoints_def (γ : ModulusFunction) (A : Set ℝ) :
    modulusDensityPoints γ A = {x : ℝ | modulusDensityAt γ Aᶜ x 0} := rfl

/-- Membership characterization of `modulusDensityPoints`. -/
@[simp, grind =] theorem mem_modulusDensityPoints {γ : ModulusFunction} {A : Set ℝ} {x : ℝ} :
    x ∈ modulusDensityPoints γ A ↔
      Tendsto (fun α : ℝ ↦ γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α))
        (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- The set $\mathcal{D}_\gamma^+(A)$ of **right `γ`-density points** of `A`. -/
@[expose] def rightModulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) : Set ℝ :=
  {x : ℝ | rightModulusDensityAt γ Aᶜ x 0}

/-- Membership characterization of `rightModulusDensityPoints`. -/
@[simp, grind =] theorem mem_rightModulusDensityPoints {γ : ModulusFunction} {A : Set ℝ} {x : ℝ} :
    x ∈ rightModulusDensityPoints γ A ↔
      Tendsto (fun α : ℝ ↦ γ (volume.real (Ioo x (x + α) ∩ Aᶜ)) / γ α) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- The set $\mathcal{D}_\gamma^-(A)$ of **left `γ`-density points** of `A`. -/
@[expose] def leftModulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) : Set ℝ :=
  {x : ℝ | leftModulusDensityAt γ Aᶜ x 0}

/-- Membership characterization of `leftModulusDensityPoints`. -/
@[simp, grind =] theorem mem_leftModulusDensityPoints {γ : ModulusFunction} {A : Set ℝ} {x : ℝ} :
    x ∈ leftModulusDensityPoints γ A ↔
      Tendsto (fun α : ℝ ↦ γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) / γ α) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- A point `x : ℝ` is a **`γ`-dispersion point** of `A` if `x` is a `γ`-density point of `Aᶜ`. -/
def IsModulusDispersionPoint (γ : ModulusFunction) (A : Set ℝ) (x : ℝ) : Prop :=
  x ∈ modulusDensityPoints γ Aᶜ

/-- Characterization of `IsModulusDispersionPoint`. -/
@[simp, grind =] theorem isModulusDispersionPoint_iff {γ : ModulusFunction} {A : Set ℝ} {x : ℝ} :
    IsModulusDispersionPoint γ A x ↔
      Tendsto (fun α : ℝ ↦ γ (volume.real (Ioo (x - α) (x + α) ∩ A)) / γ (2 * α))
        (𝓝[>] 0) (𝓝 0) := by
  simp only [IsModulusDispersionPoint, mem_modulusDensityPoints, compl_compl]

/-! ### Measure-theoretic helpers on intervals in `ℝ` -/

section IntervalHelpers

lemma volume_Ioo_inter_ne_top (x α : ℝ) (S : Set ℝ) :
    volume (Ioo (x - α) (x + α) ∩ S) ≠ ∞ := by
  refine ((measure_mono inter_subset_left).trans_lt ?_).ne
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

lemma volume_real_Ioo_inter_le (x α : ℝ) (hα : 0 < α) (S : Set ℝ) :
    volume.real (Ioo (x - α) (x + α) ∩ S) ≤ 2 * α := by
  have hle : volume (Ioo (x - α) (x + α) ∩ S) ≤ ENNReal.ofReal (2 * α) := by
    refine (measure_mono inter_subset_left).trans ?_
    rw [Real.volume_Ioo]
    have hlen : x + α - (x - α) = 2 * α := by ring
    rw [hlen]
  calc
    volume.real (Ioo (x - α) (x + α) ∩ S)
      ≤ (ENNReal.ofReal (2 * α)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 2 * α := ENNReal.toReal_ofReal (by linarith)

lemma volume_Ioo_inter_eq_closedBall_inter (x α : ℝ) (S : Set ℝ) :
    volume (Ioo (x - α) (x + α) ∩ S) = volume (S ∩ Metric.closedBall x α) := by
  rw [Real.closedBall_eq_Icc, inter_comm S]
  refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.2 (inter_subset_inter_left S Ioo_subset_Icc_self), measure_empty]
  · have hsub : (Icc (x - α) (x + α) ∩ S) \ (Ioo (x - α) (x + α) ∩ S) ⊆
        ({x - α, x + α} : Set ℝ) := by
      rintro y ⟨⟨hyIcc, hyS⟩, hyNot⟩
      rcases eq_or_lt_of_le hyIcc.1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hyIcc.2 with rfl | h2
        · exact Or.inr rfl
        · exact False.elim (hyNot ⟨⟨h1, h2⟩, hyS⟩)
    exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

lemma volume_Ioo_split_point (x : ℝ) {α : ℝ} (hα : 0 < α) (S : Set ℝ) :
    volume (Ioo (x - α) (x + α) ∩ S) =
      volume (Ioo (x - α) x ∩ S) + volume (Ioo x (x + α) ∩ S) := by
  have hunion : Ioo (x - α) (x + α) ∩ S =
      ((Ioo (x - α) x ∩ S) ∪ (Ioo x (x + α) ∩ S)) ∪ ({x} ∩ S) := by
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hyS⟩
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨⟨hy1, hlt⟩, hyS⟩)
      · exact Or.inr ⟨rfl, hyS⟩
      · exact Or.inl (Or.inr ⟨⟨hgt, hy2⟩, hyS⟩)
    · rintro ((⟨⟨hy1, hy2⟩, hyS⟩ | ⟨⟨hy1, hy2⟩, hyS⟩) | ⟨rfl, hyS⟩)
      · exact ⟨⟨hy1, hy2.trans (by linarith)⟩, hyS⟩
      · exact ⟨⟨(by linarith : x - α < x).trans hy1, hy2⟩, hyS⟩
      · exact ⟨⟨by linarith, by linarith⟩, hyS⟩
  have hnull : volume ({x} ∩ S) = 0 :=
    measure_mono_null inter_subset_left (measure_singleton x)
  have houter : volume (Ioo (x - α) (x + α) ∩ S) =
      volume ((Ioo (x - α) x ∩ S) ∪ (Ioo x (x + α) ∩ S)) := by
    rw [hunion]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hnull]))
      (measure_mono subset_union_left)
  rw [houter]
  refine le_antisymm (measure_union_le _ _) ?_
  let H := toMeasurable volume ((Ioo (x - α) x ∩ S) ∪ (Ioo x (x + α) ∩ S))
  have hH_meas : MeasurableSet H := measurableSet_toMeasurable _ _
  have hsub1 : Ioo (x - α) x ∩ S ⊆ H ∩ Ioo (x - α) x :=
    subset_inter (subset_union_left.trans (subset_toMeasurable _ _)) inter_subset_left
  have hsub2 : Ioo x (x + α) ∩ S ⊆ H ∩ Ioo x (x + α) :=
    subset_inter (subset_union_right.trans (subset_toMeasurable _ _)) inter_subset_left
  have hdisjH : Disjoint (H ∩ Ioo (x - α) x) (H ∩ Ioo x (x + α)) :=
    disjoint_left.2 fun _ hy1 hy2 ↦ lt_asymm hy1.2.2 hy2.2.1
  calc
    volume (Ioo (x - α) x ∩ S) + volume (Ioo x (x + α) ∩ S)
      ≤ volume (H ∩ Ioo (x - α) x) + volume (H ∩ Ioo x (x + α)) :=
        add_le_add (measure_mono hsub1) (measure_mono hsub2)
    _ = volume ((H ∩ Ioo (x - α) x) ∪ (H ∩ Ioo x (x + α))) :=
        (measure_union hdisjH (hH_meas.inter measurableSet_Ioo)).symm
    _ ≤ volume H := measure_mono (union_subset inter_subset_left inter_subset_left)
    _ = volume ((Ioo (x - α) x ∩ S) ∪ (Ioo x (x + α) ∩ S)) := measure_toMeasurable _

lemma volume_real_Ioo_split_point (x : ℝ) {α : ℝ} (hα : 0 < α) (S : Set ℝ) :
    volume.real (Ioo (x - α) (x + α) ∩ S) =
      volume.real (Ioo (x - α) x ∩ S) + volume.real (Ioo x (x + α) ∩ S) := by
  have h1 : volume (Ioo (x - α) x ∩ S) ≠ ∞ := by
    refine ((measure_mono (inter_subset_left.trans
      (Ioo_subset_Ioo_right (by linarith : x ≤ x + α)))).trans_lt ?_).ne
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have h2 : volume (Ioo x (x + α) ∩ S) ≠ ∞ := by
    refine ((measure_mono (inter_subset_left.trans
      (Ioo_subset_Ioo_left (by linarith : x - α ≤ x)))).trans_lt ?_).ne
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  simp only [measureReal_def, volume_Ioo_split_point x hα S]
  exact ENNReal.toReal_add h1 h2

end IntervalHelpers

/-! ### Equivalence with classical Lebesgue density for `idModulus` -/

/-- For `γ = idModulus`, `x ∈ modulusDensityPoints idModulus A` is equivalent to
`TauCeti.HasDensityAt volume A x 1` whenever `A` is Lebesgue measurable (`NullMeasurableSet`). -/
theorem mem_modulusDensityPoints_idModulus_iff_hasDensityAt_one {A : Set ℝ}
    (hA : NullMeasurableSet A volume) {x : ℝ} :
    x ∈ modulusDensityPoints idModulus A ↔ TauCeti.HasDensityAt volume A x 1 := by
  have hcomp : TauCeti.HasDensityAt volume A x 1 ↔
      Tendsto (fun α : ℝ ↦ volume.real (Ioo (x - α) (x + α) ∩ Aᶜ) / (2 * α)) (𝓝[>] 0) (𝓝 0) := by
    constructor
    · intro h1
      have h0 : TauCeti.HasDensityAt volume Aᶜ x 0 := by
        simpa using h1.compl hA (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x)
      have h0' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (TauCeti.hasDensityAt_iff.1 h0)
      rw [ENNReal.toReal_zero] at h0'
      refine h0'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      dsimp only [Function.comp_apply]
      rw [← volume_Ioo_inter_eq_closedBall_inter x α Aᶜ, ENNReal.toReal_div,
        Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
      rfl
    · intro ht
      have h0 : TauCeti.HasDensityAt volume Aᶜ x 0 := by
        rw [TauCeti.hasDensityAt_iff]
        have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
        rw [ENNReal.ofReal_zero] at hof
        refine hof.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        dsimp only [Function.comp_apply]
        rw [← volume_Ioo_inter_eq_closedBall_inter x α Aᶜ, Real.volume_closedBall]
        have hfin : volume (Ioo (x - α) (x + α) ∩ Aᶜ) ≠ ∞ := volume_Ioo_inter_ne_top x α Aᶜ
        rw [measureReal_def, ENNReal.ofReal_div_of_pos (by linarith),
          ENNReal.ofReal_toReal hfin]
      simpa using h0.compl hA.compl (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x)
  rw [mem_modulusDensityPoints]
  simpa only [idModulus_apply, id_eq] using hcomp.symm

/-- For `γ = idModulus` and any Lebesgue measurable `A`, `modulusDensityPoints idModulus A` equals
`TauCeti.essentialInterior volume A` (the classical set of Lebesgue density points $\Phi(A)$). -/
theorem modulusDensityPoints_idModulus_eq_essentialInterior {A : Set ℝ}
    (hA : NullMeasurableSet A volume) :
    modulusDensityPoints idModulus A = TauCeti.essentialInterior volume A := by
  ext x
  rw [TauCeti.mem_essentialInterior]
  exact mem_modulusDensityPoints_idModulus_iff_hasDensityAt_one hA

/-! ### Theorem 1: Two-sided vs. one-sided modulus density points -/

/-- **Theorem 1**: For any modulus function `γ` and subset `A ⊆ ℝ`, `x` is a `γ`-density point of
`A` if and only if `x` is both a left and a right `γ`-density point of `A`. -/
theorem mem_modulusDensityPoints_iff_mem_left_and_right (γ : ModulusFunction) (A : Set ℝ) (x : ℝ) :
    x ∈ modulusDensityPoints γ A ↔
      x ∈ leftModulusDensityPoints γ A ∧ x ∈ rightModulusDensityPoints γ A := by
  simp only [mem_modulusDensityPoints, mem_leftModulusDensityPoints, mem_rightModulusDensityPoints]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h.const_mul (2 : ℝ)) (Eventually.of_forall fun α ↦ ?_) ?_
    · by_cases hα : 0 ≤ α
      · exact div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg hα)
      · have hemp : Ioo (x - α) x = ∅ := Ioo_eq_empty (by linarith)
        simp [hemp]
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hsub : Ioo (x - α) x ∩ Aᶜ ⊆ Ioo (x - α) (x + α) ∩ Aᶜ :=
        inter_subset_inter_left Aᶜ (Ioo_subset_Ioo_right (by linarith))
      have hnum : γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) ≤
          γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) :=
        γ.mono measureReal_nonneg
          (ENNReal.toReal_mono (volume_Ioo_inter_ne_top x α Aᶜ) (measure_mono hsub))
      have hden : γ (2 * α) ≤ 2 * γ α := γ.two_mul_le hα.le
      have hgα : 0 < γ α := γ.pos_of_pos hα
      have hg2α : 0 < γ (2 * α) := γ.pos_of_pos (by linarith)
      calc
        γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) / γ α
          ≤ γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ α :=
            div_le_div_of_nonneg_right hnum hgα.le
        _ ≤ 2 * (γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hgα hg2α]
            nlinarith [γ.nonneg (measureReal_nonneg (μ := volume) (s := Ioo (x - α) (x + α) ∩ Aᶜ))]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h.const_mul (2 : ℝ)) (Eventually.of_forall fun α ↦ ?_) ?_
    · by_cases hα : 0 ≤ α
      · exact div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg hα)
      · have hemp : Ioo x (x + α) = ∅ := Ioo_eq_empty (by linarith)
        simp [hemp]
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hsub : Ioo x (x + α) ∩ Aᶜ ⊆ Ioo (x - α) (x + α) ∩ Aᶜ :=
        inter_subset_inter_left Aᶜ (Ioo_subset_Ioo_left (by linarith))
      have hnum : γ (volume.real (Ioo x (x + α) ∩ Aᶜ)) ≤
          γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) :=
        γ.mono measureReal_nonneg
          (ENNReal.toReal_mono (volume_Ioo_inter_ne_top x α Aᶜ) (measure_mono hsub))
      have hden : γ (2 * α) ≤ 2 * γ α := γ.two_mul_le hα.le
      have hgα : 0 < γ α := γ.pos_of_pos hα
      have hg2α : 0 < γ (2 * α) := γ.pos_of_pos (by linarith)
      calc
        γ (volume.real (Ioo x (x + α) ∩ Aᶜ)) / γ α
          ≤ γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ α :=
            div_le_div_of_nonneg_right hnum hgα.le
        _ ≤ 2 * (γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hgα hg2α]
            nlinarith [γ.nonneg (measureReal_nonneg (μ := volume) (s := Ioo (x - α) (x + α) ∩ Aᶜ))]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hl.add hr) (Eventually.of_forall fun α ↦ ?_) ?_
    · by_cases hα : 0 ≤ α
      · exact div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg (by linarith))
      · have hemp : Ioo (x - α) (x + α) = ∅ := Ioo_eq_empty (by linarith)
        simp [hemp]
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hsplit := volume_real_Ioo_split_point x hα Aᶜ
      have hnum : γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) ≤
          γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) + γ (volume.real (Ioo x (x + α) ∩ Aᶜ)) := by
        rw [hsplit]
        exact γ.subadditive measureReal_nonneg measureReal_nonneg
      have hden : γ α ≤ γ (2 * α) := γ.mono hα.le (by linarith)
      have hgα : 0 < γ α := γ.pos_of_pos hα
      have hg2α : 0 < γ (2 * α) := γ.pos_of_pos (by linarith)
      calc
        γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α)
          ≤ (γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) + γ (volume.real (Ioo x (x + α) ∩ Aᶜ))) /
              γ (2 * α) := div_le_div_of_nonneg_right hnum hg2α.le
        _ ≤ (γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) + γ (volume.real (Ioo x (x + α) ∩ Aᶜ))) /
              γ α := div_le_div_of_nonneg_left
                (add_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg measureReal_nonneg)) hgα hden
        _ = γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) / γ α +
              γ (volume.real (Ioo x (x + α) ∩ Aᶜ)) / γ α := add_div _ _ _

/-! ### Proposition 1: Equivalence of modulus density points under asymptotic ratio bounds -/

/-- **Proposition 1**: If there exist `a, b, δ > 0` such that `a ≤ γ₁(t) / γ₂(t) ≤ b` for all
`0 < t < δ`, then `modulusDensityPoints γ₁ A = modulusDensityPoints γ₂ A` for every `A : Set ℝ`. -/
theorem modulusDensityPoints_eq_of_asymp_equiv {γ₁ γ₂ : ModulusFunction}
    (h : ∃ a b δ : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → a ≤ γ₁ t / γ₂ t ∧ γ₁ t / γ₂ t ≤ b) (A : Set ℝ) :
    modulusDensityPoints γ₁ A = modulusDensityPoints γ₂ A := by
  obtain ⟨a, b, δ, ha, hb, hδ, hab⟩ := h
  have hle_pt : ∀ (γ₁ γ₂ : ModulusFunction) {a b δ : ℝ}, 0 < a → 0 < b → 0 < δ →
      (∀ t : ℝ, 0 < t → t < δ → a ≤ γ₁ t / γ₂ t ∧ γ₁ t / γ₂ t ≤ b) →
      modulusDensityPoints γ₁ A ⊆ modulusDensityPoints γ₂ A := by
    intro γ₁ γ₂ a b δ ha hb hδ hab x hx
    rw [mem_modulusDensityPoints] at hx ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hx.const_mul (b / a)) (Eventually.of_forall fun α ↦ ?_) ?_
    · by_cases hα : 0 ≤ α
      · exact div_nonneg (γ₂.nonneg measureReal_nonneg) (γ₂.nonneg (by linarith))
      · have hemp : Ioo (x - α) (x + α) = ∅ := Ioo_eq_empty (by linarith)
        simp [hemp]
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with α ⟨hα0, hαδ⟩
      have h2α_pos : 0 < 2 * α := by linarith
      have h2α_lt : 2 * α < δ := by linarith
      have hg₂_2α : 0 < γ₂ (2 * α) := γ₂.pos_of_pos h2α_pos
      have hg₁_2α : 0 < γ₁ (2 * α) := γ₁.pos_of_pos h2α_pos
      have hden_bounds := hab (2 * α) h2α_pos h2α_lt
      have hden_le : γ₁ (2 * α) ≤ b * γ₂ (2 * α) := (div_le_iff₀ hg₂_2α).1 hden_bounds.2
      set m := volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)
      have hm_nonneg : 0 ≤ m := measureReal_nonneg
      have hm_lt : m < δ := (volume_real_Ioo_inter_le x α hα0 Aᶜ).trans_lt h2α_lt
      have hnum_le : a * γ₂ m ≤ γ₁ m := by
        rcases eq_or_lt_of_le hm_nonneg with hm0 | hmpos
        · simp [← hm0]
        · exact (le_div_iff₀ (γ₂.pos_of_pos hmpos)).1 (hab m hmpos hm_lt).1
      calc
        γ₂ m / γ₂ (2 * α)
          = (a * γ₂ m) / (a * γ₂ (2 * α)) := by rw [mul_div_mul_left _ _ ha.ne']
        _ ≤ γ₁ m / (a * γ₂ (2 * α)) := div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ (b / a) * (γ₁ m / γ₁ (2 * α)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            have hg₁m : 0 ≤ γ₁ m := γ₁.nonneg hm_nonneg
            have hstep : γ₁ m * (a * γ₁ (2 * α)) ≤ γ₁ m * (a * (b * γ₂ (2 * α))) := by
              gcongr
            linarith
  exact Subset.antisymm (hle_pt γ₁ γ₂ ha hb hδ hab)
    (hle_pt γ₂ γ₁ (inv_pos.2 hb) (inv_pos.2 ha) hδ fun t ht0 htδ ↦ by
      obtain ⟨h1, h2⟩ := hab t ht0 htδ
      have hg₁ : 0 < γ₁ t := γ₁.pos_of_pos ht0
      have hg₂ : 0 < γ₂ t := γ₂.pos_of_pos ht0
      rw [le_div_iff₀ hg₁, inv_mul_le_iff₀ hb, mul_comm]
      rw [div_le_iff₀ hg₁, le_inv_mul_iff₀ ha, mul_comm]
      exact ⟨(div_le_iff₀ hg₂).1 h2, (le_div_iff₀ hg₂).1 h1⟩)

/-! ### Theorem 2: Every `γ`-density point is a Lebesgue density point -/

/-- **Theorem 2**: For any modulus function `γ` and any Lebesgue measurable set `A ⊆ ℝ`, every
`γ`-density point of `A` is a Lebesgue density point of `A`. -/
theorem modulusDensityPoints_subset_lebesgueDensityPoints (γ : ModulusFunction) {A : Set ℝ}
    (hA : NullMeasurableSet A volume) :
    modulusDensityPoints γ A ⊆ TauCeti.essentialInterior volume A := by
  intro x hx
  rw [TauCeti.mem_essentialInterior, ← mem_modulusDensityPoints_idModulus_iff_hasDensityAt_one hA,
    mem_modulusDensityPoints]
  rw [mem_modulusDensityPoints] at hx
  rw [Metric.tendsto_nhdsWithin_nhds] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    subst h0
    simp only [Nat.cast_zero] at hN
    linarith [one_div_pos.2 hε]
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  obtain ⟨δ, hδ, hδ_bound⟩ := hx (1 / (N : ℝ)) (one_div_pos.2 hN_real_pos)
  refine ⟨δ, hδ, fun α hα0 hdist ↦ ?_⟩
  have hα_pos : 0 < α := mem_Ioi.1 hα0
  have h2α_pos : 0 < 2 * α := by linarith
  have hγ_ratio : γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α) < 1 / (N : ℝ) := by
    have h := hδ_bound hα0 hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg h2α_pos.le))] at h
    exact h
  have hlt_eps : volume.real (Ioo (x - α) (x + α) ∩ Aᶜ) / (2 * α) < ε := by
    by_contra hge
    push Not at hge
    have h1_le : 1 ≤ (N : ℝ) * ε := by
      have := (div_lt_iff₀ hε).1 hN
      linarith
    have h2α_le : 2 * α ≤ (N : ℝ) * volume.real (Ioo (x - α) (x + α) ∩ Aᶜ) := by
      have hmul := (le_div_iff₀ h2α_pos).1 hge
      calc
        2 * α = 1 * (2 * α) := (one_mul _).symm
        _ ≤ ((N : ℝ) * ε) * (2 * α) := mul_le_mul_of_nonneg_right h1_le h2α_pos.le
        _ = (N : ℝ) * (ε * (2 * α)) := by ring
        _ ≤ (N : ℝ) * volume.real (Ioo (x - α) (x + α) ∩ Aᶜ) :=
            mul_le_mul_of_nonneg_left hmul hN_real_pos.le
    have hγ_le := γ.le_nat_mul_of_le h2α_pos measureReal_nonneg h2α_le
    have hg2α : 0 < γ (2 * α) := γ.pos_of_pos h2α_pos
    have hcontra : 1 / (N : ℝ) ≤ γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α) := by
      rw [div_le_div_iff₀ hN_real_pos hg2α, one_mul, mul_comm _ (N : ℝ)]
      exact hγ_le
    linarith
  simp only [idModulus_apply, Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (div_nonneg measureReal_nonneg h2α_pos.le)]
  exact hlt_eps

/-! ### Definition 4 and Theorems 3–4: Condition (A) and the Modulus Density Theorem -/

/-- **Condition (A)** (Definition 4): a modulus function `γ` satisfies Condition (A) if for every
`ε > 0` there exist `c ∈ (0, 1)` and `δ > 0` such that `γ(c * t) / γ(t) < ε` for all
`0 < t < δ`. -/
@[expose] def SatisfiesConditionA (γ : ModulusFunction) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c δ : ℝ, 0 < c ∧ c < 1 ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ → γ (c * t) / γ t < ε

/-- `idModulus` satisfies Condition (A). -/
theorem satisfiesConditionA_idModulus : SatisfiesConditionA idModulus := by
  intro ε hε
  refine ⟨min (ε / 2) (1 / 2), 1, lt_min (half_pos hε) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), zero_lt_one, fun t ht _ ↦ ?_⟩
  simp only [idModulus_apply, mul_div_cancel_right₀ _ ht.ne']
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- Every fractional power modulus `rpowModulus p hp0 hp1` satisfies Condition (A). -/
theorem satisfiesConditionA_rpowModulus (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    SatisfiesConditionA (rpowModulus p hp0 hp1) := by
  intro ε hε
  let c := min ((ε / 2) ^ (1 / p)) (1 / 2)
  have hc0 : 0 < c := lt_min (Real.rpow_pos_of_pos (half_pos hε) _) (by norm_num)
  have hc1 : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨c, 1, hc0, hc1, zero_lt_one, fun t ht _ ↦ ?_⟩
  rw [rpowModulus_apply_of_nonneg (mul_nonneg hc0.le ht.le),
    rpowModulus_apply_of_nonneg ht.le, Real.mul_rpow hc0.le ht.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht p).ne']
  calc
    c ^ p ≤ ((ε / 2) ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow hc0.le (min_le_left _ _) hp0.le
    _ = ε / 2 := by
      rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ < ε := half_lt_self hε

/-- **Theorem 3**: If `γ` satisfies Condition (A) and `A` is Lebesgue measurable, then every
Lebesgue density point of `A` is a `γ`-density point of `A`. -/
theorem lebesgueDensityPoints_subset_modulusDensityPoints_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) {A : Set ℝ} (hA : NullMeasurableSet A volume) :
    TauCeti.essentialInterior volume A ⊆ modulusDensityPoints γ A := by
  intro x hx
  rw [TauCeti.mem_essentialInterior, ← mem_modulusDensityPoints_idModulus_iff_hasDensityAt_one hA,
    mem_modulusDensityPoints] at hx
  rw [mem_modulusDensityPoints, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨c, δ₂, hc0, _, hδ₂, hcond⟩ := hγ ε hε
  obtain ⟨δ₁, hδ₁, hleb⟩ := Metric.tendsto_nhdsWithin_nhds.1 hx c hc0
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂), fun α hα0 hdist ↦ ?_⟩
  have hα_pos : 0 < α := mem_Ioi.1 hα0
  have h2α_pos : 0 < 2 * α := by linarith
  have hdist_abs : |α| < min δ₁ (δ₂ / 2) := by
    simpa only [Real.dist_eq, sub_zero] using hdist
  have hdist₁ : dist α 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero]
    exact hdist_abs.trans_le (min_le_left _ _)
  have h2α_lt : 2 * α < δ₂ := by
    have h1 : α < δ₂ / 2 :=
      (abs_of_pos hα_pos ▸ hdist_abs).trans_le (min_le_right _ _)
    linarith
  have hratio : volume.real (Ioo (x - α) (x + α) ∩ Aᶜ) / (2 * α) < c := by
    have h := hleb hα0 hdist₁
    simp only [idModulus_apply, Real.dist_eq, sub_zero] at h
    rwa [abs_of_nonneg (div_nonneg measureReal_nonneg h2α_pos.le)] at h
  have hmeas_lt : volume.real (Ioo (x - α) (x + α) ∩ Aᶜ) ≤ c * (2 * α) :=
    ((div_lt_iff₀ h2α_pos).1 hratio).le
  have hnum_le : γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) ≤ γ (c * (2 * α)) :=
    γ.mono measureReal_nonneg hmeas_lt
  have hbound : γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α) < ε :=
    (div_le_div_of_nonneg_right hnum_le (γ.nonneg h2α_pos.le)).trans_lt
      (hcond (2 * α) h2α_pos h2α_lt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg h2α_pos.le))]
  exact hbound

/-- **Theorem 4 (Part 1)**: If `γ` satisfies Condition (A) and `A` is Lebesgue measurable,
then $\mathcal{D}_\gamma(A) = \Phi(A)$. -/
theorem modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) {A : Set ℝ} (hA : NullMeasurableSet A volume) :
    modulusDensityPoints γ A = TauCeti.essentialInterior volume A :=
  Subset.antisymm (modulusDensityPoints_subset_lebesgueDensityPoints γ hA)
    (lebesgueDensityPoints_subset_modulusDensityPoints_of_conditionA hγ hA)

/-- **Theorem 4 (Part 2 — Modulus Lebesgue Density Theorem)**: If `γ` satisfies Condition (A)
and `A` is Lebesgue measurable, then $|A \Delta \mathcal{D}_\gamma(A)| = 0$. -/
theorem measure_symmDiff_modulusDensityPoints_eq_zero {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) {A : Set ℝ} (hA : NullMeasurableSet A volume) :
    volume (symmDiff A (modulusDensityPoints γ A)) = 0 := by
  rw [modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hA]
  exact measure_symmDiff_eq_zero_iff.2
    (HasClosedBallLebesgueDensity.essentialInterior_ae_eq hA).symm

end Papers.arxiv_2604_13626
