module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2610_13631.DPAlgorithm

/-!
# Finite Rademacher Trace Probability Space

Constructs the finite `T`-round product Rademacher (`± σ`) noise probability space used to build
explicit multi-round non-vacuity witnesses for Theorem 3 on the Section 7.1 industrial pump
experiment at full horizon `T = 150`.

## Main declarations

- `Papers.arxiv_2610_13631.RademacherRoundSpace`,
  `Papers.arxiv_2610_13631.RademacherTraceSpace`,
  `Papers.arxiv_2610_13631.rademacherRoundMeasure`,
  `Papers.arxiv_2610_13631.rademacherTraceMeasure`.
- `Papers.arxiv_2610_13631.rademacherXi`, `Papers.arxiv_2610_13631.rademacherZeta`,
  `Papers.arxiv_2610_13631.norm_rademacherXi_sq`, `Papers.arxiv_2610_13631.rademacherZeta_sq`,
  `Papers.arxiv_2610_13631.integral_rademacherXi`,
  `Papers.arxiv_2610_13631.integral_rademacherZeta`,
  `Papers.arxiv_2610_13631.indepFun_past_rademacherRound`.

## Source correspondence

- `main.tex`, Theorem 3 (lines 600–624) and Section 7.1 (lines 720–733).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_13631

section RademacherTraceSpace

private lemma rademacherBool_sq (b : Bool) : rademacherBool b ^ 2 = 1 := by
  cases b <;> simp

/-- Single-round sample space `(Fin G → Fin K × Fin P → Bool) × (Fin G → Bool)` for Rademacher
perturbations across `G` clients. -/
abbrev RademacherRoundSpace (G K P : ℕ) : Type :=
  (Fin G → Fin K × Fin P → Bool) × (Fin G → Bool)

/-- Finite `T`-round sample space `Fin T → RademacherRoundSpace G K P` for Rademacher noise. -/
abbrev RademacherTraceSpace (G K P T : ℕ) : Type :=
  Fin T → RademacherRoundSpace G K P

/-- Single-round uniform Rademacher probability measure on `RademacherRoundSpace G K P`. -/
@[expose]
noncomputable def rademacherRoundMeasure (G K P : ℕ) :
    Measure (RademacherRoundSpace G K P) :=
  (Measure.pi fun _ : Fin G ↦ Measure.pi fun _ : Fin K × Fin P ↦ fairBoolMeasure).prod
  (Measure.pi fun _ : Fin G ↦ fairBoolMeasure)

instance isProbabilityMeasure_rademacherRoundMeasure (G K P : ℕ) :
    IsProbabilityMeasure (rademacherRoundMeasure G K P) := by
  rw [rademacherRoundMeasure]
  infer_instance

/-- `T`-round i.i.d. uniform Rademacher probability measure on `RademacherTraceSpace G K P T`. -/
@[expose]
noncomputable def rademacherTraceMeasure (G K P T : ℕ) :
    Measure (RademacherTraceSpace G K P T) :=
  Measure.pi fun _ : Fin T ↦ rademacherRoundMeasure G K P

instance isProbabilityMeasure_rademacherTraceMeasure (G K P T : ℕ) :
    IsProbabilityMeasure (rademacherTraceMeasure G K P T) := by
  rw [rademacherTraceMeasure]
  infer_instance

/-- Bounded `± σ_{M,g}` Rademacher matrix perturbation sequence extracted from
`ω : RademacherTraceSpace G K P T`. -/
@[expose]
def rademacherXi {G K P T : ℕ} (σ_M : Fin G → ℝ) (ω : RademacherTraceSpace G K P T) :
    ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ
  | t => if h : t < T then
      fun g ↦ Matrix.of fun i j ↦ σ_M g * rademacherBool ((ω ⟨t, h⟩).1 g (i, j))
    else 0

/-- Bounded `± σ_{λ,g}` Rademacher scalar perturbation sequence extracted from
`ω : RademacherTraceSpace G K P T`. -/
@[expose]
def rademacherZeta {G K P T : ℕ} (σ_lam : Fin G → ℝ) (ω : RademacherTraceSpace G K P T) :
    ℕ → Fin G → ℝ
  | t => if h : t < T then fun g ↦ σ_lam g * rademacherBool ((ω ⟨t, h⟩).2 g) else 0

@[simp]
theorem rademacherXi_apply_lt {G K P T : ℕ} (σ_M : Fin G → ℝ)
    (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G) :
    rademacherXi σ_M ω t.1 g =
      Matrix.of fun i j ↦ σ_M g * rademacherBool ((ω t).1 g (i, j)) := by
  rw [rademacherXi, dite_eq_left t.isLt]

@[simp]
theorem rademacherZeta_apply_lt {G K P T : ℕ} (σ_lam : Fin G → ℝ)
    (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G) :
    rademacherZeta σ_lam ω t.1 g = σ_lam g * rademacherBool ((ω t).2 g) := by
  rw [rademacherZeta, dite_eq_left t.isLt]

private lemma measurePreserving_rademacherRound {G K P T : ℕ} (t : Fin T) :
    MeasurePreserving (fun ω : RademacherTraceSpace G K P T ↦ ω t)
      (rademacherTraceMeasure G K P T) (rademacherRoundMeasure G K P) :=
  measurePreserving_eval (fun _ : Fin T ↦ rademacherRoundMeasure G K P) t

private lemma measurePreserving_rademacherZetaBool {G K P T : ℕ} (t : Fin T) (g : Fin G) :
    MeasurePreserving (fun ω : RademacherTraceSpace G K P T ↦ (ω t).2 g)
      (rademacherTraceMeasure G K P T) fairBoolMeasure :=
  (measurePreserving_eval _ g).comp
    (measurePreserving_snd.comp (measurePreserving_rademacherRound t))

private lemma measurePreserving_rademacherXiBool {G K P T : ℕ} (t : Fin T) (g : Fin G)
    (p : Fin K × Fin P) :
    MeasurePreserving (fun ω : RademacherTraceSpace G K P T ↦ (ω t).1 g p)
      (rademacherTraceMeasure G K P T) fairBoolMeasure :=
  (measurePreserving_eval _ p).comp
    ((measurePreserving_eval _ g).comp
      (measurePreserving_fst.comp (measurePreserving_rademacherRound t)))

/-- Pointwise Frobenius norm squared `‖rademacherXi σ_M ω t.1 g‖_F^2 = K * P * σ_{M,g}^2`. -/
theorem norm_rademacherXi_sq {G K P T : ℕ} (σ_M : Fin G → ℝ)
    (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G) :
    ‖rademacherXi σ_M ω t.1 g‖ ^ 2 = (K * P : ℝ) * σ_M g ^ 2 := by
  rw [rademacherXi_apply_lt, Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Matrix.of_apply, Real.norm_eq_abs, sq_abs, mul_pow, rademacherBool_sq,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  ring

/-- Pointwise scalar square `(rademacherZeta σ_lam ω t.1 g)^2 = σ_{λ,g}^2`. -/
theorem rademacherZeta_sq {G K P T : ℕ} (σ_lam : Fin G → ℝ)
    (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G) :
    (rademacherZeta σ_lam ω t.1 g) ^ 2 = σ_lam g ^ 2 := by
  rw [rademacherZeta_apply_lt, mul_pow, rademacherBool_sq, mul_one]

private lemma integral_matrixFrobeniusEquiv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {K P : ℕ} (f : Ω → EuclideanSpace ℝ (Fin K × Fin P)) (hf : Integrable f μ) :
    ∫ ω, matrixFrobeniusEquiv K P (f ω) ∂μ = matrixFrobeniusEquiv K P (∫ ω, f ω ∂μ) :=
  (matrixFrobeniusEquiv K P).toContinuousLinearMap.integral_comp_comm hf

/-- Zero Bochner mean `∫ ω, rademacherXi σ_M ω t.1 g ∂P = 0` under `rademacherTraceMeasure`. -/
theorem integral_rademacherXi {G K P T : ℕ} (σ_M : Fin G → ℝ) (t : Fin T) (g : Fin G) :
    ∫ ω : RademacherTraceSpace G K P T, rademacherXi σ_M ω t.1 g
      ∂(rademacherTraceMeasure G K P T) = 0 := by
  let X_euclid : RademacherTraceSpace G K P T → EuclideanSpace ℝ (Fin K × Fin P) :=
    fun ω ↦ WithLp.toLp 2 fun p ↦ σ_M g * rademacherBool ((ω t).1 g p)
  have hint_euclid : Integrable X_euclid (rademacherTraceMeasure G K P T) := .of_finite
  have hxi_eq : (fun ω : RademacherTraceSpace G K P T ↦ rademacherXi σ_M ω t.1 g) =
      fun ω ↦ matrixFrobeniusEquiv K P (X_euclid ω) := by
    ext ω i' j'
    simp [X_euclid]
  have hint_zero : ∫ ω : RademacherTraceSpace G K P T, X_euclid ω
      ∂(rademacherTraceMeasure G K P T) = 0 := by
    ext p
    let pr : EuclideanSpace ℝ (Fin K × Fin P) →L[ℝ] ℝ := EuclideanSpace.proj p
    have hcoord := pr.integral_comp_comm hint_euclid
    change pr (∫ ω, X_euclid ω ∂rademacherTraceMeasure G K P T) = 0
    rw [← hcoord]
    have hfun : (fun ω : RademacherTraceSpace G K P T ↦ pr (X_euclid ω)) =
        fun ω ↦ σ_M g * rademacherBool ((ω t).1 g p) := rfl
    have mp : MeasurePreserving (fun ω : RademacherTraceSpace G K P T ↦ (ω t).1 g p) _ _ :=
      measurePreserving_rademacherXiBool t g p
    have hmp : ∫ ω : RademacherTraceSpace G K P T, rademacherBool ((ω t).1 g p)
        ∂(rademacherTraceMeasure G K P T) =
        ∫ b : Bool, rademacherBool b ∂fairBoolMeasure := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable
        (Measurable.aestronglyMeasurable (measurable_of_finite rademacherBool))]
    rw [hfun, integral_const_mul, hmp, integral_rademacherBool, mul_zero]
  rw [hxi_eq, integral_matrixFrobeniusEquiv X_euclid hint_euclid, hint_zero, map_zero]

/-- Zero Bochner mean `∫ ω, rademacherZeta σ_lam ω t.1 g ∂P = 0` under `rademacherTraceMeasure`. -/
theorem integral_rademacherZeta {G K P T : ℕ} (σ_lam : Fin G → ℝ) (t : Fin T) (g : Fin G) :
    ∫ ω : RademacherTraceSpace G K P T, rademacherZeta σ_lam ω t.1 g
      ∂(rademacherTraceMeasure G K P T) = 0 := by
  have hfun : (fun ω : RademacherTraceSpace G K P T ↦ rademacherZeta σ_lam ω t.1 g) =
      fun ω ↦ σ_lam g * rademacherBool ((ω t).2 g) := by
    ext ω
    exact rademacherZeta_apply_lt σ_lam ω t g
  have mp : MeasurePreserving (fun ω : RademacherTraceSpace G K P T ↦ (ω t).2 g) _ _ :=
    measurePreserving_rademacherZetaBool t g
  have hmp : ∫ ω : RademacherTraceSpace G K P T, rademacherBool ((ω t).2 g)
      ∂(rademacherTraceMeasure G K P T) =
      ∫ b : Bool, rademacherBool b ∂fairBoolMeasure := by
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable
      (Measurable.aestronglyMeasurable (measurable_of_finite rademacherBool))]
  rw [hfun, integral_const_mul, hmp, integral_rademacherBool, mul_zero]

/-- Any function on `RademacherTraceSpace` depending only on rounds strictly before `t` is
independent (`IndepFun`) of `ω t` under `rademacherTraceMeasure`. -/
theorem indepFun_past_rademacherRound {G K P T : ℕ} (t : Fin T)
    {β : Type*} [MeasurableSpace β] (Y : RademacherTraceSpace G K P T → β)
    (hY_dep : ∀ ω₁ ω₂ : RademacherTraceSpace G K P T,
      (∀ s : Fin T, s.1 < t.1 → ω₁ s = ω₂ s) → Y ω₁ = Y ω₂) :
    IndepFun Y (fun ω : RademacherTraceSpace G K P T ↦ ω t)
      (rademacherTraceMeasure G K P T) := by
  let P_rad := rademacherTraceMeasure G K P T
  let p : Fin T → Prop := fun s ↦ s.1 < t.1
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin T ↦ RademacherRoundSpace G K P) p
  have mp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin T ↦ rademacherRoundMeasure G K P) p
  have hind_split : IndepFun (Prod.fst ∘ e_split) (Prod.snd ∘ e_split) P_rad := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp e_split.measurable).aemeasurable
      (measurable_snd.comp e_split.measurable).aemeasurable).mpr ?_
    have hfst : P_rad.map (Prod.fst ∘ e_split) =
        Measure.pi fun _ : Subtype p ↦ rademacherRoundMeasure G K P :=
      (measurePreserving_fst.comp mp).map_eq
    have hsnd : P_rad.map (Prod.snd ∘ e_split) =
        Measure.pi fun _ : {s : Fin T // ¬ p s} ↦ rademacherRoundMeasure G K P :=
      (measurePreserving_snd.comp mp).map_eq
    rw [hfst, hsnd]
    exact mp.map_eq
  let extend : (∀ s : Subtype p, RademacherRoundSpace G K P) → RademacherTraceSpace G K P T :=
    fun η s ↦ if h : s.1 < t.1 then η ⟨s, h⟩ else (fun _ _ ↦ false, fun _ ↦ false)
  have hfactor : Y = (Y ∘ extend) ∘ (Prod.fst ∘ e_split) := by
    ext ω
    refine hY_dep ω (extend (Prod.fst (e_split ω))) fun s hs ↦ ?_
    change ω s = if h : s.1 < t.1 then (e_split ω).1 ⟨s, h⟩ else _
    split_ifs
    rfl
  have ht_eq : (fun ω : RademacherTraceSpace G K P T ↦ ω t) =
      (fun η : ∀ s : {s : Fin T // ¬ p s}, RademacherRoundSpace G K P ↦
        η ⟨t, Nat.lt_irrefl t.1⟩) ∘ (Prod.snd ∘ e_split) := by
    funext ω
    rfl
  rw [hfactor, ht_eq]
  exact hind_split.comp (measurable_of_finite _) (measurable_of_finite _)

end RademacherTraceSpace

end Papers.arxiv_2610_13631
