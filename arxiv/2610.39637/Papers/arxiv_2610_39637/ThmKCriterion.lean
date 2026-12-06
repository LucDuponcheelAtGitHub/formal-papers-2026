module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Papers.arxiv_2610_39637.ThmKCube
public import Papers.arxiv_2610_39637.ThmKSupport

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Cube Data and the Cube Criterion

This module formalizes Subsection 2.7 (`\label{K:ssec:criterion}`,
`sections/thmK.tex`, lines 925–1085) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), proved
unconditionally under standard Lean axioms:

1. Cube spaces `CubeSpace X m = (Fin m → Bool) → X`, codimension-`1` face maps `dimLowerFace` and
   `dimUpperFace` (matching `cubeLowerFace` and `cubeUpperFace` from `ThmKCube` for `m ≥ 1`), and
   cube concatenation `cubeMerge : CubeSpace X m × CubeSpace X m → CubeSpace X (m + 1)`.
2. `IsCubeDatum`, capturing all four conditions `(D1)`–`(D4)` — including
   `(D2)` for *every* vertex marginal `ε : Fin m → Bool` — together with the `0`-dimensional base
   case `isCubeDatum_zero`.
3. `claimB` (directions `i ≤ m` in the proof of `\label{K:prop:criterion}`), proved unconditionally
   via Halmos–von Neumann (`exists_isAbelianKroneckerMap`), Kronecker expectation splitting,
   translation continuity on `AbelianKroneckerGroup`, phase returns (`phase_returns`), and
   Wiener's lemma (`IsWeaklyMixingFunction.tendsto_corr_bounded`).
4. `prop_criterion`: from any `m`-dimensional cube datum `(w, λ, Ψ)`
   and open `E ⊆ X` with `0 < μ E`, constructs `x ∈ CubeSpace X m` such that `y = cubeMerge (w, x)`
   is an `(m + 1)`-dimensional Erdős cube with `y 0 = a` and `y 1 = x 1 ∈ E`.

## Main declarations

* `Papers.arxiv_2610_39637.CubeSpace`, `Papers.arxiv_2610_39637.dimLowerFace`,
  `Papers.arxiv_2610_39637.dimUpperFace`, `Papers.arxiv_2610_39637.cubeMerge`.
* `Papers.arxiv_2610_39637.IsCubeDatum`, `Papers.arxiv_2610_39637.isCubeDatum_zero`.
* `Papers.arxiv_2610_39637.claimB`, `Papers.arxiv_2610_39637.cube_criterion_abstract`,
  `Papers.arxiv_2610_39637.prop_criterion`.

## Source correspondence

* `sections/thmK.tex`:
  * Definition `\label{K:def:datum}` (lines 930–944): `IsCubeDatum`, `isCubeDatum_zero`.
  * Claim B in Proposition `\label{K:prop:criterion}` (lines 981–1049):
    `pos_integral_fiberMeasureReal`, `kronecker_face_estimate`, `claimB`.
  * Proposition `\label{K:prop:criterion}` (lines 959–980, 1051–1085): `nested_step`,
    `cube_criterion_abstract`, `prop_criterion`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Cube spaces, codimension-1 faces, `cubeMerge`, and `IsCubeDatum` -/

section CubeSpacesAndDatum

/-- The `m`-dimensional discrete cube space `X^{[m]} = (Fin m → Bool) → X`. -/
abbrev CubeSpace (X : Type*) (m : ℕ) : Type _ := (Fin m → Bool) → X

/-- Lower `i`-th codimension-`1` face `L_i : X^{[m]} → X^{[m-1]}` for `i : Fin m`, agreeing
definitionally with `cubeLowerFace` whenever `m = k + 1`. -/
def dimLowerFace {X : Type*} : {m : ℕ} → Fin m → CubeSpace X m → CubeSpace X (m - 1)
  | 0, i => i.elim0
  | _ + 1, i => cubeLowerFace i

/-- Upper `i`-th codimension-`1` face `U_i : X^{[m]} → X^{[m-1]}` for `i : Fin m`, agreeing
definitionally with `cubeUpperFace` whenever `m = k + 1`. -/
def dimUpperFace {X : Type*} : {m : ℕ} → Fin m → CubeSpace X m → CubeSpace X (m - 1)
  | 0, i => i.elim0
  | _ + 1, i => cubeUpperFace i

@[simp]
lemma dimLowerFace_succ {X : Type*} {k : ℕ} (i : Fin (k + 1)) :
    dimLowerFace (X := X) (m := k + 1) i = cubeLowerFace i := by rfl

@[simp]
lemma dimUpperFace_succ {X : Type*} {k : ℕ} (i : Fin (k + 1)) :
    dimUpperFace (X := X) (m := k + 1) i = cubeUpperFace i := by rfl

theorem continuous_dimLowerFace {X : Type*} [TopologicalSpace X] {m : ℕ} (i : Fin m) :
    Continuous (dimLowerFace (X := X) i) := by
  cases m with
  | zero => exact i.elim0
  | succ k => exact continuous_cubeLowerFace i

theorem continuous_dimUpperFace {X : Type*} [TopologicalSpace X] {m : ℕ} (i : Fin m) :
    Continuous (dimUpperFace (X := X) i) := by
  cases m with
  | zero => exact i.elim0
  | succ k => exact continuous_cubeUpperFace i

theorem dimLowerFace_vadd {Γ X : Type*} [VAdd Γ X] {m : ℕ} (i : Fin m) (γ : Γ)
    (y : CubeSpace X m) : dimLowerFace i (γ +ᵥ y) = γ +ᵥ dimLowerFace i y := by
  cases m with
  | zero => exact i.elim0
  | succ k => rfl

theorem dimUpperFace_vadd {Γ X : Type*} [VAdd Γ X] {m : ℕ} (i : Fin m) (γ : Γ)
    (y : CubeSpace X m) : dimUpperFace i (γ +ᵥ y) = γ +ᵥ dimUpperFace i y := by
  cases m with
  | zero => exact i.elim0
  | succ k => rfl

theorem dist_dimUpperFace_le {X : Type*} [MetricSpace X] {m : ℕ} (i : Fin m)
    (x y : CubeSpace X m) : dist (dimUpperFace i x) (dimUpperFace i y) ≤ dist x y := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    exact (dist_pi_le_iff dist_nonneg).mpr fun η ↦
      dist_le_pi_dist x y (i.insertNth (α := fun _ ↦ Bool) true η)

/-- Concatenation `(w, x) ↦ y ∈ X^{[m+1]}` splitting along the last coordinate `Fin.last m`. -/
def cubeMerge {X : Type*} {m : ℕ} (p : CubeSpace X m × CubeSpace X m) : CubeSpace X (m + 1) :=
  fun ε ↦ if ε (Fin.last m) then p.2 (Fin.init ε) else p.1 (Fin.init ε)

lemma cubeMerge_def {X : Type*} {m : ℕ} (p : CubeSpace X m × CubeSpace X m) :
    cubeMerge p = fun ε ↦ if ε (Fin.last m) then p.2 (Fin.init ε) else p.1 (Fin.init ε) := by rfl

theorem continuous_cubeMerge {X : Type*} [TopologicalSpace X] {m : ℕ} :
    Continuous (cubeMerge (X := X) (m := m)) := by
  refine continuous_pi fun ε ↦ ?_
  by_cases h : ε (Fin.last m)
  · simp only [cubeMerge_def, h, ↓reduceIte]
    exact (continuous_apply _).comp continuous_snd
  · simp only [cubeMerge_def, h, Bool.false_eq_true, ↓reduceIte]
    exact (continuous_apply _).comp continuous_fst

theorem cubeMerge_vadd {Γ X : Type*} [VAdd Γ X] {m : ℕ} (γ : Γ)
    (p : CubeSpace X m × CubeSpace X m) : cubeMerge (γ +ᵥ p) = γ +ᵥ cubeMerge p := by
  funext ε
  simp only [cubeMerge_def, Pi.vadd_apply, Prod.vadd_fst, Prod.vadd_snd]
  split_ifs <;> rfl

@[simp]
lemma cubeMerge_bot {X : Type*} {m : ℕ} (p : CubeSpace X m × CubeSpace X m) :
    cubeMerge p (fun _ ↦ false) = p.1 (fun _ ↦ false) := by rfl

@[simp]
lemma cubeMerge_top {X : Type*} {m : ℕ} (p : CubeSpace X m × CubeSpace X m) :
    cubeMerge p (fun _ ↦ true) = p.2 (fun _ ↦ true) := by rfl

/-- Lower `(m + 1)`-st face of `cubeMerge (w, x)` equals `w`. -/
@[simp]
theorem cubeLowerFace_last_cubeMerge {X : Type*} {m : ℕ} (p : CubeSpace X m × CubeSpace X m) :
    cubeLowerFace (Fin.last m) (cubeMerge p) = p.1 := by
  funext η
  simp [cubeLowerFace_apply, cubeMerge_def]

/-- Upper `(m + 1)`-st face of `cubeMerge (w, x)` equals `x`. -/
@[simp]
theorem cubeUpperFace_last_cubeMerge {X : Type*} {m : ℕ} (p : CubeSpace X m × CubeSpace X m) :
    cubeUpperFace (Fin.last m) (cubeMerge p) = p.2 := by
  funext η
  simp [cubeUpperFace_apply, cubeMerge_def]

private lemma insertNth_castSucc_apply_last {α : Type*} {k : ℕ} (j : Fin (k + 1)) (b : α)
    (η : Fin (k + 1) → α) :
    ((Fin.castSucc j).insertNth (α := fun _ ↦ α) b η) (Fin.last (k + 1)) = η (Fin.last k) := by
  have hsucc : (Fin.castSucc j).succAbove (Fin.last k) = Fin.last (k + 1) := by
    rw [Fin.succAbove_of_le_castSucc]
    · rfl
    · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)
  rw [← hsucc, Fin.insertNth_apply_succAbove]

private lemma fin_init_insertNth_castSucc {α : Type*} {k : ℕ} (j : Fin (k + 1)) (b : α)
    (η : Fin (k + 1) → α) :
    Fin.init ((Fin.castSucc j).insertNth (α := fun _ ↦ α) b η) =
      j.insertNth (α := fun _ ↦ α) b (Fin.init η) := by
  funext r
  refine @Fin.succAboveCases k (fun r ↦
    ((Fin.castSucc j).insertNth (α := fun _ ↦ α) b η) r.castSucc =
      (j.insertNth (α := fun _ ↦ α) b (Fin.init η)) r) j ?_ ?_ r
  · simp
  · intro s
    have hcs : (j.succAbove s).castSucc = (Fin.castSucc j).succAbove s.castSucc := by
      ext
      by_cases hlt : s.castSucc < j
      · have hlt' : s.castSucc.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
      · have hle : j ≤ s.castSucc := le_of_not_gt hlt
        have hle' : j.castSucc ≤ s.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hle
        rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hle']
        rfl
    rw [hcs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rfl

/-- Lower `j`-th face (`j < m`) of `cubeMerge (w, x)` equals
`cubeMerge (cubeLowerFace j w, cubeLowerFace j x)`. -/
theorem cubeLowerFace_castSucc_cubeMerge {X : Type*} {k : ℕ} (j : Fin (k + 1))
    (p : CubeSpace X (k + 1) × CubeSpace X (k + 1)) :
    cubeLowerFace (Fin.castSucc j) (cubeMerge p) =
      cubeMerge (cubeLowerFace j p.1, cubeLowerFace j p.2) := by
  funext η
  simp only [cubeLowerFace_apply, cubeMerge_def, insertNth_castSucc_apply_last,
    fin_init_insertNth_castSucc]

/-- Upper `j`-th face (`j < m`) of `cubeMerge (w, x)` equals
`cubeMerge (cubeUpperFace j w, cubeUpperFace j x)`. -/
theorem cubeUpperFace_castSucc_cubeMerge {X : Type*} {k : ℕ} (j : Fin (k + 1))
    (p : CubeSpace X (k + 1) × CubeSpace X (k + 1)) :
    cubeUpperFace (Fin.castSucc j) (cubeMerge p) =
      cubeMerge (cubeUpperFace j p.1, cubeUpperFace j p.2) := by
  funext η
  simp only [cubeUpperFace_apply, cubeMerge_def, insertNth_castSucc_apply_last,
    fin_init_insertNth_castSucc]

/-- Definition `\label{K:def:datum}`: an `m`-dimensional cube datum `(w, λ, Ψ)` for `(X, μ)` and
base point `a ∈ X`, satisfying:
* `(D1)` `λ` is an ergodic probability measure on `X^{[m]}`, `Ψ` is a Følner sequence,
  `w ∈ gen(λ, Ψ)`, and `w_{\vec 0} = a`;
* `(D2)` every vertex marginal `(fun y ↦ y ε)_* λ` (`ε : Fin m → Bool`) equals `μ`;
* `(D3)` `(L_i)_* λ = (U_i)_* λ` for every `i : Fin m`;
* `(D4)` `U_i(w) ∈ supp ((U_i)_* λ)` for every `i : Fin m`. -/
def IsCubeDatum (Γ : Type*) {X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction Γ X] (μ : Measure X) (a : X) (m : ℕ)
    (w : CubeSpace X m) (lam : Measure (CubeSpace X m)) (Ψ : ℕ → Finset Γ) : Prop :=
  (IsProbabilityMeasure lam ∧ ErgodicVAdd Γ (CubeSpace X m) lam ∧
    AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric lam Ψ w ∧ w (fun _ ↦ false) = a) ∧
  (∀ ε : Fin m → Bool, lam.map (fun y ↦ y ε) = μ) ∧
  (∀ i : Fin m, lam.map (dimLowerFace i) = lam.map (dimUpperFace i)) ∧
  (∀ i : Fin m, dimUpperFace i w ∈ (lam.map (dimUpperFace i)).support)

lemma isCubeDatum_def (Γ : Type*) {X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction Γ X] (μ : Measure X) (a : X) (m : ℕ)
    (w : CubeSpace X m) (lam : Measure (CubeSpace X m)) (Ψ : ℕ → Finset Γ) :
    IsCubeDatum Γ μ a m w lam Ψ =
      ((IsProbabilityMeasure lam ∧ ErgodicVAdd Γ (CubeSpace X m) lam ∧
        AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric lam Ψ w ∧ w (fun _ ↦ false) = a) ∧
      (∀ ε : Fin m → Bool, lam.map (fun y ↦ y ε) = μ) ∧
      (∀ i : Fin m, lam.map (dimLowerFace i) = lam.map (dimUpperFace i)) ∧
      (∀ i : Fin m, dimUpperFace i w ∈ (lam.map (dimUpperFace i)).support)) := by rfl

@[simp]
lemma isCubeDatum_iff {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    [MeasurableSpace X] [AddAction Γ X] {μ : Measure X} {a : X} {m : ℕ}
    {w : CubeSpace X m} {lam : Measure (CubeSpace X m)} {Ψ : ℕ → Finset Γ} :
    IsCubeDatum Γ μ a m w lam Ψ ↔
      (IsProbabilityMeasure lam ∧ ErgodicVAdd Γ (CubeSpace X m) lam ∧
        AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric lam Ψ w ∧ w (fun _ ↦ false) = a) ∧
      (∀ ε : Fin m → Bool, lam.map (fun y ↦ y ε) = μ) ∧
      (∀ i : Fin m, lam.map (dimLowerFace i) = lam.map (dimUpperFace i)) ∧
      (∀ i : Fin m, dimUpperFace i w ∈ (lam.map (dimUpperFace i)).support) := by rfl

/-- Canonical identification `X → X^{[0]}`. -/
def emb0 {X : Type*} (x : X) : CubeSpace X 0 := fun _ ↦ x

theorem continuous_emb0 {X : Type*} [TopologicalSpace X] : Continuous (emb0 (X := X)) :=
  continuous_pi fun _ ↦ continuous_id

/-- Base case (`m = 0`) of Definition `\label{K:def:datum}`: if `a ∈ gen(μ, Ψ)`, then
`(emb0 a, μ.map emb0, Ψ)` is a `0`-dimensional cube datum for `(X, μ)` and `a`. -/
theorem isCubeDatum_zero {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd Γ X μ]
    {Ψ : ℕ → Finset Γ} (hΨ : AddCommGroup.IsFolnerSeq Ψ) {a : X}
    (ha : IsFolnerGeneric μ Ψ a) :
    IsCubeDatum Γ μ a 0 (emb0 a) (μ.map emb0) Ψ := by
  have hemb_m : Measurable (emb0 (X := X)) := continuous_emb0.measurable
  have hprob : IsProbabilityMeasure (μ.map emb0) :=
    ⟨by rw [Measure.map_apply hemb_m .univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨⟨hprob, ErgodicVAdd.map hemb_m (fun _ _ ↦ rfl), hΨ,
    isFolnerGeneric_map_continuous ha continuous_emb0 (fun _ ↦ rfl), rfl⟩,
    fun ε ↦ ?_, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  rw [Measure.map_map (continuous_apply ε).measurable hemb_m]
  exact Measure.map_id

end CubeSpacesAndDatum

/-! ### 2. Claim B of Proposition `\label{K:prop:criterion}` -/

section ClaimB

/-- Positivity estimate (`\cite[Remark 2.2]{kra2026short}` in the proof of Claim B): if
`U(V) ⊆ S` and `0 < μ V`, then `0 < ∫ x in V, fiberMeasureReal ν ι S (ι (U x)) ∂μ`. -/
theorem pos_integral_fiberMeasureReal {Γ Y Z : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [AddAction Γ Z]
    {μ : Measure Y} [IsProbabilityMeasure μ] {ν : Measure Z} [IsProbabilityMeasure ν]
    {ι : Z → AbelianKroneckerGroup α} (hι : IsRotationFactor ν α ι)
    {U : Y → Z} (hUm : Measurable U) (hUν : μ.map U = ν) {S : Set Z} (hSm : MeasurableSet S)
    {V : Set Y} (hVm : MeasurableSet V) (hVpos : 0 < μ V) (hVS : ∀ x ∈ V, U x ∈ S) :
    0 < ∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x * fiberMeasureReal ν ι S (ι (U x)) ∂μ := by
  set G : AbelianKroneckerGroup α → ℝ := fiberMeasureReal ν ι S with hGdef
  have hGm : Measurable G := measurable_fiberMeasureReal hSm
  have hG0 : ∀ ξ, 0 ≤ G ξ := fiberMeasureReal_nonneg ν ι S
  have hG1 : ∀ ξ, G ξ ≤ 1 := fiberMeasureReal_le_one ν ι S
  set B := {ξ : AbelianKroneckerGroup α | G ξ ≤ 0} with hB
  have hBm : MeasurableSet B := measurableSet_le hGm measurable_const
  have hnull : ν (S ∩ ι ⁻¹' B) = 0 := by
    have h1 := graphMeasure_real_prod hι hSm hBm
    have h2 : graphMeasure ν ι (S ×ˢ B) = ν (S ∩ ι ⁻¹' B) := by
      rw [graphMeasure_def, Measure.map_apply (measurable_id'.prodMk hι.measurable)
        (hSm.prod hBm)]
      rfl
    have h3 : ∫ ξ, B.indicator (fun _ ↦ (1 : ℝ)) ξ * fiberMeasureReal ν ι S ξ
        ∂abelianKroneckerHaar α = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
      simp only [Set.indicator, hB, Set.mem_ofPred_eq, Pi.zero_apply]
      split_ifs with hle
      · have h0 := hG0 ξ
        simp only [hGdef] at hle h0 ⊢
        linarith
      · simp
    have _ : IsProbabilityMeasure (graphMeasure ν ι) :=
      isProbabilityMeasure_graphMeasure hι.measurable
    rw [h3, measureReal_eq_zero_iff, h2] at h1
    exact h1
  have hnullμ : μ (U ⁻¹' (S ∩ ι ⁻¹' B)) = 0 := by
    rw [← Measure.map_apply hUm (hSm.inter (hι.measurable hBm)), hUν, hnull]
  have hint : Integrable (fun x ↦ V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (U x))) μ :=
    Integrable.of_bound ((measurable_const.indicator hVm).mul
      (hGm.comp (hι.measurable.comp hUm))).aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hi : |V.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
          by_cases hx : x ∈ V <;> simp [hx]
        have hGx : |G (ι (U x))| ≤ 1 := by rw [abs_of_nonneg (hG0 _)]; exact hG1 _
        nlinarith [abs_nonneg (V.indicator (fun _ ↦ (1 : ℝ)) x), abs_nonneg (G (ι (U x)))])
  rw [integral_pos_iff_support_of_nonneg
    (fun _ ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hG0 _)) hint]
  refine hVpos.trans_le (le_trans ?_ (measure_mono (s := V \ U ⁻¹' (S ∩ ι ⁻¹' B)) ?_))
  · rw [measure_sdiff_null hnullμ]
  · intro x ⟨hxV, hxN⟩
    simp only [Function.mem_support, Set.indicator, hxV, ↓reduceIte, one_mul]
    have hxS := hVS x hxV
    intro h0
    exact hxN ⟨hxS, le_of_eq h0⟩

/-- Kronecker-part `L¹` translation bound in Claim B. -/
theorem kronecker_face_estimate {Γ Y Z : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}
    [MeasurableSpace Y] [MeasurableSpace Z] [AddAction Γ Y] [AddAction Γ Z]
    {μ : Measure Y} [IsProbabilityMeasure μ] {ν : Measure Z} {L U : Y → Z}
    (hL : IsFactorMap (Γ := Γ) μ ν L)
    {ι : Z → AbelianKroneckerGroup α} (hι : IsRotationFactor ν α ι)
    {r : AbelianKroneckerGroup α} (hr : ∀ᵐ x ∂μ, ι (U x) = ι (L x) + r)
    {G : AbelianKroneckerGroup α → ℝ} (hGm : Measurable G) (hGb : ∀ ξ, |G ξ| ≤ 1)
    {V : Set Y} (hVm : MeasurableSet V) (β : Γ) :
    |(∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L (β +ᵥ x))) ∂μ) -
      ∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (U x)) ∂μ| ≤
      ∫ z, |G (z + (abelianKroneckerHom α β - r)) - G z| ∂abelianKroneckerHaar α := by
  have hmapιL : μ.map (fun x ↦ ι (L x)) = abelianKroneckerHaar α := by
    rw [show (fun x ↦ ι (L x)) = ι ∘ L from rfl, ← Measure.map_map hι.measurable hL.measurable,
      hL.map_eq, hι.map_eq]
  have hiV : ∀ x, |V.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ V <;> simp [hx]
  have hbd : ∀ H : Y → ℝ, Measurable H → (∀ x, |H x| ≤ 1) → Integrable H μ := fun H hH hb ↦
    Integrable.of_bound hH.aestronglyMeasurable 1
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)
  have e1 : (∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L (β +ᵥ x))) ∂μ) =
      ∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L x) + abelianKroneckerHom α β) ∂μ :=
    integral_congr_ae ((hL.ae_equivariant_comp hι β).mono fun _ hx ↦ by simp only [hx])
  have e2 : (∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (U x)) ∂μ) =
      ∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L x) + r) ∂μ :=
    integral_congr_ae (hr.mono fun _ hx ↦ by simp only [hx])
  have hm1 : Measurable fun x ↦
      V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L x) + abelianKroneckerHom α β) :=
    (measurable_const.indicator hVm).mul
      (hGm.comp ((hι.measurable.comp hL.measurable).add_const _))
  have hm2 : Measurable fun x ↦ V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L x) + r) :=
    (measurable_const.indicator hVm).mul
      (hGm.comp ((hι.measurable.comp hL.measurable).add_const _))
  have hi1 : Integrable
      (fun x ↦ V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L x) + abelianKroneckerHom α β)) μ :=
    hbd _ hm1 fun x ↦ by
      rw [abs_mul]
      nlinarith [hiV x, hGb (ι (L x) + abelianKroneckerHom α β),
        abs_nonneg (V.indicator (fun _ ↦ (1 : ℝ)) x),
        abs_nonneg (G (ι (L x) + abelianKroneckerHom α β))]
  have hi2 : Integrable (fun x ↦ V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L x) + r)) μ :=
    hbd _ hm2 fun x ↦ by
      rw [abs_mul]
      nlinarith [hiV x, hGb (ι (L x) + r),
        abs_nonneg (V.indicator (fun _ ↦ (1 : ℝ)) x), abs_nonneg (G (ι (L x) + r))]
  rw [e1, e2, ← integral_sub hi1 hi2]
  refine abs_integral_le_integral_abs.trans ?_
  have hm3 : Measurable fun z : AbelianKroneckerGroup α ↦
      |G (z + abelianKroneckerHom α β) - G (z + r)| :=
    continuous_abs.measurable.comp
      ((hGm.comp (measurable_add_const _)).sub (hGm.comp (measurable_add_const _)))
  calc ∫ x, |V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L x) + abelianKroneckerHom α β) -
        V.indicator (fun _ ↦ (1 : ℝ)) x * G (ι (L x) + r)| ∂μ
      ≤ ∫ x, |G (ι (L x) + abelianKroneckerHom α β) - G (ι (L x) + r)| ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) ?_
          (.of_forall fun x ↦ ?_)
        · refine Integrable.of_bound
            (hm3.comp (hι.measurable.comp hL.measurable)).aestronglyMeasurable 2
            (.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans
            (by linarith [hGb (ι (L x) + abelianKroneckerHom α β), hGb (ι (L x) + r)])
        · dsimp only
          rw [← mul_sub, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hiV x)
    _ = ∫ z, |G (z + abelianKroneckerHom α β) - G (z + r)| ∂abelianKroneckerHaar α := by
        rw [← hmapιL, integral_map (φ := fun x ↦ ι (L x))
          (hι.measurable.comp hL.measurable).aemeasurable hm3.aestronglyMeasurable]
    _ = ∫ z, |G (z + (abelianKroneckerHom α β - r)) - G z| ∂abelianKroneckerHaar α := by
        rw [← integral_add_right_abelianKroneckerHaar α
          (fun z ↦ |G (z + (abelianKroneckerHom α β - r)) - G z|) r]
        congr 1; funext z
        rw [show z + r + (abelianKroneckerHom α β - r) = z + abelianKroneckerHom α β by abel]

private noncomputable def faceWM {Γ Y Z : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}
    [MeasurableSpace Z] [StandardBorelSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (ι : Z → AbelianKroneckerGroup α) (S : Set Z) (L : Y → Z) (x : Y) : ℂ :=
  S.indicator (fun _ ↦ (1 : ℂ)) (L x) - tilde ν ι (S.indicator fun _ ↦ (1 : ℂ)) (ι (L x))

private lemma isBoundedMeasurable_faceWM {Γ Y Z : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {ι : Z → AbelianKroneckerGroup α}
    (hι : Measurable ι) {S : Set Z} (hS : MeasurableSet S) {L : Y → Z} (hL : Measurable L) :
    IsBoundedMeasurable (faceWM ν ι S L) := by
  unfold faceWM
  exact ((IsBoundedMeasurable.indicator hS).sub
    ((IsBoundedMeasurable.indicator hS).tilde.comp hι)).comp hL

private lemma isWeaklyMixingFunction_faceWM {Γ Y Z : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} [MeasurableSpace Y] [AddAction Γ Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [AddAction Γ Z] [MeasurableConstVAdd Γ Z]
    {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure ν] [VAddInvariantMeasure Γ Z ν]
    {ι : Z → AbelianKroneckerGroup α} (hι : IsAbelianKroneckerMap ν α ι)
    {L : Y → Z} (hL : IsFactorMap (Γ := Γ) μ ν L) {S : Set Z} (hS : MeasurableSet S) :
    IsWeaklyMixingFunction Γ μ (faceWM ν ι S L) := by
  unfold faceWM
  have hwmν := isWeaklyMixingFunction_sub_tilde hι (.indicator hS)
  have hg_meas : Measurable (tilde ν ι (S.indicator fun _ ↦ (1 : ℂ))) :=
    (IsBoundedMeasurable.indicator hS).tilde.meas
  generalize tilde ν ι (S.indicator fun _ ↦ (1 : ℂ)) = g at hwmν hg_meas ⊢
  have hv : Measurable fun z ↦ S.indicator (fun _ ↦ (1 : ℂ)) z - g (ι z) :=
    (measurable_const.indicator hS).sub (hg_meas.comp hι.measurable)
  exact IsWeaklyMixingFunction.comp_ae (P := L)
    (v := fun z ↦ S.indicator (fun _ ↦ (1 : ℂ)) z - g (ι z))
    hL.measurable hL.ae_equivariant hv (by rw [hL.map_eq]; exact hwmν)

/-- Unconditional Claim B in the proof of Proposition `\label{K:prop:criterion}`: for an open set
`V ⊆ Y` with `0 < μ V`, open `S ⊆ Z` with `U(V) ⊆ S`, open `V' ∋ U w`, and finite forbidden set
`F ⊆ Γ`, there exists `β ∉ F` such that `β +ᵥ L w ∈ V'` and `0 < μ (V ∩ {x | β +ᵥ L x ∈ S})`. -/
theorem claimB {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [AddAction Γ Z] [ContinuousConstVAdd Γ Z]
    {μ : Measure Y} [IsProbabilityMeasure μ] [ErgodicVAdd Γ Y μ]
    {Ψ : ℕ → Finset Γ} {w : Y} (hw : IsFolnerGeneric μ Ψ w)
    {L U : Y → Z} (hLc : Continuous L) (hUc : Continuous U)
    (hLe : ∀ (γ : Γ) (y : Y), L (γ +ᵥ y) = γ +ᵥ L y)
    (hUe : ∀ (γ : Γ) (y : Y), U (γ +ᵥ y) = γ +ᵥ U y)
    (hface : μ.map L = μ.map U) (hsupp : U w ∈ (μ.map U).support)
    {V : Set Y} (hVo : IsOpen V) (hVpos : 0 < μ V)
    {S : Set Z} (hSo : IsOpen S) (hVS : ∀ x ∈ V, U x ∈ S)
    {V' : Set Z} (hV'o : IsOpen V') (hwV' : U w ∈ V') (F : Finset Γ) :
    ∃ β : Γ, β ∉ F ∧ β +ᵥ L w ∈ V' ∧ 0 < μ (V ∩ {x | β +ᵥ L x ∈ S}) := by
  classical
  have _ : IsProbabilityMeasure (μ.map U) :=
    ⟨by rw [Measure.map_apply hUc.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have _ : ErgodicVAdd Γ Z (μ.map U) := ErgodicVAdd.map hUc.measurable hUe
  obtain ⟨α, ι, hι⟩ := exists_isAbelianKroneckerMap (Γ := Γ) (μ.map U)
  have hιR := isRotationFactor_of_isAbelianKroneckerMap hι
  have hLf : IsFactorMap (Γ := Γ) μ (μ.map U) L :=
    IsFactorMap.of_equivariant hLc.measurable hLe hface
  have hUf : IsFactorMap (Γ := Γ) μ (μ.map U) U :=
    IsFactorMap.of_equivariant hUc.measurable hUe rfl
  obtain ⟨r, hr⟩ := phase_const hLf hUf hιR
  have hSm := hSo.measurableSet
  have hVm := hVo.measurableSet
  have hGm : Measurable (fiberMeasureReal (μ.map U) ι S) := measurable_fiberMeasureReal hSm
  have hGb : ∀ ξ, |fiberMeasureReal (μ.map U) ι S ξ| ≤ 1 :=
    abs_fiberMeasureReal_le_one (μ.map U) ι S
  have hGc : IsBoundedMeasurable fun ξ ↦ (fiberMeasureReal (μ.map U) ι S ξ : ℂ) :=
    ⟨Complex.continuous_ofReal.measurable.comp hGm, 1, fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hGb ξ⟩
  have hηpos := pos_integral_fiberMeasureReal hιR hUc.measurable rfl hSm hVm hVpos hVS
  set ηV := ∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x *
    fiberMeasureReal (μ.map U) ι S (ι (U x)) ∂μ
  obtain ⟨O, hOsub, hOo, hO0⟩ := eventually_nhds_iff.mp
    (eventually_integral_norm_translate_sub_lt hGc (show 0 < ηV / 4 by positivity))
  obtain ⟨Ω, hΩ, c0, hc0, hR⟩ :=
    phase_returns hw hLc hUc hLe hUe hface rfl hιR hr hsupp hV'o hwV' hOo hO0
  have hhb : IsBoundedMeasurable (faceWM (μ.map U) ι S L) :=
    isBoundedMeasurable_faceWM hιR.measurable hSm hLc.measurable
  have hwmμ : IsWeaklyMixingFunction Γ μ (faceWM (μ.map U) ι S L) :=
    isWeaklyMixingFunction_faceWM hι hLf hSm
  have hVb : IsBoundedMeasurable (V.indicator fun _ ↦ (1 : ℂ)) := .indicator hVm
  have hwmlim := hwmμ.tendsto_corr_bounded hhb hVb hΩ
  set R := {γ : Γ | γ +ᵥ L w ∈ V' ∧ abelianKroneckerHom α γ - r ∈ O}
  set R' := {γ : Γ | ηV / 4 ≤
    ‖∫ x, faceWM (μ.map U) ι S L (γ +ᵥ x) * conj (V.indicator (fun _ ↦ (1 : ℂ)) x) ∂μ‖}
    with hR'def
  have hR'lim : ∀ᶠ M in atTop, AddCommGroup.folnerRelDensity (Ω M) R' < c0 / 2 := by
    have hlim := hwmlim.const_mul (4 / ηV)
    rw [mul_zero] at hlim
    refine (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c0 / 2 by positivity))).mono
      fun M hM ↦ lt_of_le_of_lt ?_ hM
    rw [folnerRelDensity_eq_folnerSumAvg, ← smul_eq_mul, ← folnerSumAvg_smul]
    refine folnerSumAvg_mono fun γ _ ↦ ?_
    dsimp only [Pi.smul_apply, smul_eq_mul]
    by_cases hγ : γ ∈ R'
    · rw [Set.indicator_of_mem hγ]
      have hγ' : ηV / 4 ≤ _ := hγ
      have heq : 4 / ηV * (ηV / 4) = 1 := by field_simp
      calc (1 : ℝ) = 4 / ηV * (ηV / 4) := heq.symm
        _ ≤ 4 / ηV * _ := mul_le_mul_of_nonneg_left hγ' (by positivity)
    · rw [Set.indicator_of_notMem hγ]
      positivity
  have hRR' : ∀ᶠ M in atTop, c0 / 2 < AddCommGroup.folnerRelDensity (Ω M) (R \ R') := by
    filter_upwards [hR, hR'lim] with M h1 h2
    have hunion := AddCommGroup.folnerRelDensity_union_le (Ω M) (R \ R') R'
    have hsub : AddCommGroup.folnerRelDensity (Ω M) R ≤
        AddCommGroup.folnerRelDensity (Ω M) ((R \ R') ∪ R') :=
      AddCommGroup.folnerRelDensity_mono _ fun γ hγ ↦ by
        by_cases h' : γ ∈ R' <;> simp [h', hγ]
    linarith
  have hinf := infinite_of_eventually_lt_folnerRelDensity hΩ (half_pos hc0) hRR'
  obtain ⟨β, ⟨⟨hβV', hβO⟩, hβR'⟩, hβF⟩ := (hinf.sdiff F.finite_toSet).nonempty
  refine ⟨β, hβF, hβV', ?_⟩
  have hkr := kronecker_face_estimate hLf hιR hr hGm hGb hVm β
  have hO' : ∫ z, |fiberMeasureReal (μ.map U) ι S (z + (abelianKroneckerHom α β - r)) -
      fiberMeasureReal (μ.map U) ι S z| ∂abelianKroneckerHaar α < ηV / 4 := by
    have hsub := hOsub _ hβO
    simpa [← Complex.ofReal_sub, Complex.norm_real] using hsub
  have hR'β :
      ‖∫ x, faceWM (μ.map U) ι S L (β +ᵥ x) *
        conj (V.indicator (fun _ ↦ (1 : ℂ)) x) ∂μ‖ < ηV / 4 :=
    lt_of_not_ge hβR'
  have hdec : ((μ.real (V ∩ {x | β +ᵥ L x ∈ S}) : ℝ) : ℂ) =
      ((∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x *
        fiberMeasureReal (μ.map U) ι S (ι (L (β +ᵥ x))) ∂μ : ℝ) : ℂ) +
      ∫ x, faceWM (μ.map U) ι S L (β +ᵥ x) *
        conj (V.indicator (fun _ ↦ (1 : ℂ)) x) ∂μ := by
    have hmS : MeasurableSet {x | β +ᵥ L x ∈ S} :=
      hSm.preimage ((continuous_const_vadd β).comp hLc).measurable
    have hpt : ∀ x, (((V ∩ {x | β +ᵥ L x ∈ S}).indicator (1 : Y → ℝ) x : ℝ) : ℂ) =
        ((V.indicator (fun _ ↦ (1 : ℝ)) x *
          fiberMeasureReal (μ.map U) ι S (ι (L (β +ᵥ x))) : ℝ) : ℂ) +
        faceWM (μ.map U) ι S L (β +ᵥ x) *
          conj (V.indicator (fun _ ↦ (1 : ℂ)) x) := by
      intro x
      simp only [faceWM, tilde_indicator_eq_fiberMeasureReal (μ.map U) ι hSm, hLe]
      by_cases hV : x ∈ V <;> by_cases hS' : β +ᵥ L x ∈ S <;>
        simp [Set.indicator, hV, hS', Set.mem_inter_iff]
    have i1 : Integrable
        (fun x ↦ ((V.indicator (fun _ ↦ (1 : ℝ)) x *
          fiberMeasureReal (μ.map U) ι S (ι (L (β +ᵥ x))) : ℝ) : ℂ)) μ := by
      refine Integrable.of_bound ?_ 1 (.of_forall fun x ↦ ?_)
      · exact (Complex.continuous_ofReal.measurable.comp ((measurable_const.indicator hVm).mul
          (hGm.comp (hιR.measurable.comp (hLc.measurable.comp (measurable_const_vadd β))))))
          |>.aestronglyMeasurable
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hiV : |V.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
          by_cases hx : x ∈ V <;> simp [hx]
        nlinarith [hiV, hGb (ι (L (β +ᵥ x))),
          abs_nonneg (V.indicator (fun _ ↦ (1 : ℝ)) x),
          abs_nonneg (fiberMeasureReal (μ.map U) ι S (ι (L (β +ᵥ x))))]
    have i2 : Integrable
        (fun x ↦ faceWM (μ.map U) ι S L (β +ᵥ x) *
          conj (V.indicator (fun _ ↦ (1 : ℂ)) x)) μ :=
      ((hhb.comp (measurable_const_vadd β)).mul hVb.conj).integrable
    rw [← integral_indicator_one (hVm.inter hmS), ← integral_complex_ofReal,
      ← integral_complex_ofReal, ← integral_add i1 i2]
    congr 1; funext x; exact hpt x
  have hre := congrArg Complex.re hdec
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  set zWM : ℂ := ∫ x, faceWM (μ.map U) ι S L (β +ᵥ x) * conj (V.indicator (fun _ ↦ (1 : ℂ)) x) ∂μ
  have h2 := neg_abs_le zWM.re
  have h3 := Complex.abs_re_le_norm zWM
  have hk := abs_sub_lt_iff.mp (lt_of_le_of_lt hkr hO')
  have hpos : 0 < μ.real (V ∩ {x | β +ᵥ L x ∈ S}) := by linarith [hk.1, hk.2]
  rw [measureReal_def] at hpos
  exact (ENNReal.toReal_pos_iff.mp hpos).1

end ClaimB

/-! ### 3. Nested boxes / balls and Proposition `\label{K:prop:criterion}` -/

section NestedAndCriterion

private lemma exists_ball_pos {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {W : Set Y} (hW : IsOpen W) (hpos : 0 < μ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Y, ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ Metric.closedBall c r ⊆ W ∧ 0 < μ (Metric.ball c r) := by
  have hrad : ∀ x : W, ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ Metric.closedBall (x : Y) r ⊆ W := by
    intro x
    obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.mp hW x x.2
    refine ⟨min (s / 2) ε, lt_min (half_pos hs) hε, min_le_right _ _, ?_⟩
    exact (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs))).trans hsW
  choose r hr0 hrε hrW using hrad
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : W ↦ Metric.ball (x : Y) (r x)) fun _ ↦ Metric.isOpen_ball
  have hcover : W = ⋃ x ∈ T, Metric.ball (x : Y) (r x) := by
    rw [hTU]
    ext y; constructor
    · intro hy; exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr0 _)⟩
    · intro hy
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
      exact hrW x (Metric.ball_subset_closedBall hx)
  by_contra hne
  push Not at hne
  have h0 : μ W = 0 := by
    rw [hcover]
    refine (measure_biUnion_null_iff hTc).mpr fun x _ ↦ ?_
    exact le_antisymm (hne x (r x) (hr0 x) (hrε x) (hrW x)) bot_le
  exact hpos.ne' h0

private lemma nested_step {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [AddAction Γ Z] [ContinuousConstVAdd Γ Z]
    {μ : Measure Y} [IsProbabilityMeasure μ] [ErgodicVAdd Γ Y μ]
    {Ψ : ℕ → Finset Γ} (hΨ : AddCommGroup.IsFolnerSeq Ψ) {w : Y} (hw : IsFolnerGeneric μ Ψ w)
    {m : ℕ} (L U : Fin m → Y → Z) (hLc : ∀ i, Continuous (L i)) (hUc : ∀ i, Continuous (U i))
    (hLe : ∀ i (γ : Γ) y, L i (γ +ᵥ y) = γ +ᵥ L i y)
    (hUe : ∀ i (γ : Γ) y, U i (γ +ᵥ y) = γ +ᵥ U i y)
    (hUlip : ∀ i x y, dist (U i x) (U i y) ≤ dist x y)
    (hface : ∀ i, μ.map (L i) = μ.map (U i))
    (hsupp : ∀ i, U i w ∈ (μ.map (U i)).support)
    (n : ℕ) (d : Fin (m + 1)) (c : Y) (r : ℝ) (hr : 0 < μ (Metric.ball c r)) (F : Finset Γ) :
    ∃ β : Γ, β ∉ F ∧ ∃ c' : Y, ∃ r' : ℝ, 0 < r' ∧ r' ≤ 1 / ((n : ℝ) + 1) ∧
      Metric.closedBall c' r' ⊆ Metric.ball c r ∧ 0 < μ (Metric.ball c' r') ∧
      (d = Fin.last m → β +ᵥ w ∈ Metric.ball c r) ∧
      (∀ i : Fin m, d = Fin.castSucc i → dist (β +ᵥ L i w) (U i w) < 1 / ((n : ℝ) + 1) ∧
        ∀ x ∈ Metric.ball c' r', dist (β +ᵥ L i x) (U i x) < 1 / ((n : ℝ) + 1) + 2 * r) := by
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  induction d using Fin.lastCases with
  | last =>
    obtain ⟨c0, hc0, hev⟩ :=
      exists_eventually_lt_folnerRelDensity_of_isFolnerGeneric hw Metric.isOpen_ball hr
    have hinf := infinite_of_eventually_lt_folnerRelDensity hΨ hc0 hev
    obtain ⟨β, hβ, hβF⟩ := (hinf.sdiff F.finite_toSet).nonempty
    obtain ⟨c', r', hr'0, hr'n, hcl, hpos⟩ := exists_ball_pos Metric.isOpen_ball hr hδ
    refine ⟨β, hβF, c', r', hr'0, hr'n, hcl, hpos, fun _ ↦ hβ, fun i hi ↦ ?_⟩
    exact absurd hi.symm (Fin.castSucc_ne_last i)
  | cast i =>
    set S := Metric.thickening (1 / ((n : ℝ) + 1)) (U i '' Metric.ball c r)
    have hVS : ∀ x ∈ Metric.ball c r, U i x ∈ S := fun x hx ↦
      Metric.self_subset_thickening hδ _ ⟨x, hx, rfl⟩
    obtain ⟨β, hβF, hβV', hβpos⟩ := claimB hw (hLc i) (hUc i) (hLe i) (hUe i)
      (hface i) (hsupp i) Metric.isOpen_ball hr Metric.isOpen_thickening hVS
      (Metric.isOpen_ball (x := U i w) (ε := 1 / ((n : ℝ) + 1))) (Metric.mem_ball_self hδ) F
    have hWo : IsOpen (Metric.ball c r ∩ {x | β +ᵥ L i x ∈ S}) :=
      Metric.isOpen_ball.inter
        (Metric.isOpen_thickening.preimage ((continuous_const_vadd β).comp (hLc i)))
    obtain ⟨c', r', hr'0, hr'n, hcl, hpos⟩ := exists_ball_pos hWo hβpos hδ
    refine ⟨β, hβF, c', r', hr'0, hr'n, hcl.trans Set.inter_subset_left, hpos,
      fun h ↦ absurd h (Fin.castSucc_ne_last i), fun i' hi' ↦ ?_⟩
    have hii : i = i' := Fin.castSucc_injective _ hi'
    subst hii
    refine ⟨hβV', fun x hx ↦ ?_⟩
    have hxW := hcl (Metric.ball_subset_closedBall hx)
    obtain ⟨z, ⟨v, hv, rfl⟩, hz⟩ := Metric.mem_thickening_iff.mp hxW.2
    have h1 : dist (U i v) (U i x) < 2 * r := by
      refine (hUlip i v x).trans_lt ?_
      have htri := dist_triangle v c x
      rw [Metric.mem_ball] at hv
      have hx' : dist x c < r := hxW.1
      rw [dist_comm c x] at htri
      linarith
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hz h1)

/-- Abstract nested-ball criterion on compact metric `Γ`-systems `Y` and `Z`. -/
theorem cube_criterion_abstract {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [AddAction Γ Z] [ContinuousConstVAdd Γ Z]
    {μ : Measure Y} [IsProbabilityMeasure μ] [ErgodicVAdd Γ Y μ]
    {Ψ : ℕ → Finset Γ} (hΨ : AddCommGroup.IsFolnerSeq Ψ) {w : Y} (hw : IsFolnerGeneric μ Ψ w)
    {m : ℕ} (L U : Fin m → Y → Z) (hLc : ∀ i, Continuous (L i)) (hUc : ∀ i, Continuous (U i))
    (hLe : ∀ i (γ : Γ) y, L i (γ +ᵥ y) = γ +ᵥ L i y)
    (hUe : ∀ i (γ : Γ) y, U i (γ +ᵥ y) = γ +ᵥ U i y)
    (hUlip : ∀ i x y, dist (U i x) (U i y) ≤ dist x y)
    (hface : ∀ i, μ.map (L i) = μ.map (U i))
    (hsupp : ∀ i, U i w ∈ (μ.map (U i)).support)
    {V0 : Set Y} (hV0o : IsOpen V0) (hV0 : 0 < μ V0) :
    ∃ x ∈ V0, (∃ β : ℕ → Γ, Function.Injective β ∧ Tendsto (fun n ↦ β n +ᵥ w) atTop (𝓝 x)) ∧
      ∀ i : Fin m, ∃ β : ℕ → Γ, Function.Injective β ∧
        Tendsto (fun n ↦ β n +ᵥ L i w) atTop (𝓝 (U i w)) ∧
        Tendsto (fun n ↦ β n +ᵥ L i x) atTop (𝓝 (U i x)) := by
  classical
  have hstep := nested_step hΨ hw L U hLc hUc hLe hUe hUlip hface hsupp
  choose β hβF c' r' hr'0 hr'n hcl hpos hlast hfaceP using hstep
  obtain ⟨c0, r0, hr00, _, hcl0, hpos0⟩ := exists_ball_pos hV0o hV0 one_pos
  let dir : ℕ → Fin (m + 1) := fun n ↦ ⟨n % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  let St := {p : Y × ℝ × Finset Γ // 0 < μ (Metric.ball p.1 p.2.1)}
  let next : ℕ → St → St := fun n p ↦
    ⟨(c' n (dir n) p.1.1 p.1.2.1 p.2 p.1.2.2, r' n (dir n) p.1.1 p.1.2.1 p.2 p.1.2.2,
      insert (β n (dir n) p.1.1 p.1.2.1 p.2 p.1.2.2) p.1.2.2), hpos n (dir n) _ _ p.2 _⟩
  let seq : ℕ → St := fun n ↦ Nat.rec ⟨(c0, r0, ∅), hpos0⟩ (fun n p ↦ next n p) n
  have hseq : ∀ n, seq (n + 1) = next n (seq n) := fun _ ↦ rfl
  let cc : ℕ → Y := fun n ↦ (seq n).1.1
  let rr : ℕ → ℝ := fun n ↦ (seq n).1.2.1
  let used : ℕ → Finset Γ := fun n ↦ (seq n).1.2.2
  let bb : ℕ → Γ := fun n ↦ β n (dir n) (cc n) (rr n) (seq n).2 (used n)
  have hcc : ∀ n, cc (n + 1) = c' n (dir n) (cc n) (rr n) (seq n).2 (used n) := fun _ ↦ rfl
  have hrr : ∀ n, rr (n + 1) = r' n (dir n) (cc n) (rr n) (seq n).2 (used n) := fun _ ↦ rfl
  have hused : ∀ n, used (n + 1) = insert (bb n) (used n) := fun _ ↦ rfl
  have _ := hseq
  have hnest : ∀ n, Metric.closedBall (cc (n + 1)) (rr (n + 1)) ⊆ Metric.ball (cc n) (rr n) :=
    fun n ↦ by rw [hcc, hrr]; exact hcl _ _ _ _ _ _
  have hrr_le : ∀ n, rr (n + 1) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [hrr]; exact hr'n _ _ _ _ _ _
  have hrr_pos : ∀ n, 0 < rr n := by
    intro n; cases n with
    | zero => exact hr00
    | succ n => rw [hrr]; exact hr'0 _ _ _ _ _ _
  have hrr_lim : Tendsto rr atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact squeeze_zero (fun n ↦ (hrr_pos (n + 1)).le) hrr_le
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hused_mono : ∀ n n', n ≤ n' → used n ⊆ used n' := by
    intro n n' h
    induction n', h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => rw [hused]; exact ih.trans (Finset.subset_insert _ _)
  have hbb_inj : Function.Injective bb := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : bb a ∈ used b := hused_mono (a + 1) b h
        (by rw [hused]; exact Finset.mem_insert_self _ _)
      exact hβF b (dir b) (cc b) (rr b) (seq b).2 (used b) (show bb b ∈ used b by rwa [← hab])
    · have h1 : bb b ∈ used a := hused_mono (b + 1) a h
        (by rw [hused]; exact Finset.mem_insert_self _ _)
      exact hβF a (dir a) (cc a) (rr a) (seq a).2 (used a) (show bb a ∈ used a by rwa [hab])
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ Metric.closedBall (cc n) (rr n))
    (fun n ↦ (hnest n).trans Metric.ball_subset_closedBall)
    (fun n ↦ ⟨cc n, Metric.mem_closedBall_self (hrr_pos n).le⟩)
    Metric.isClosed_closedBall.isCompact (fun _ ↦ Metric.isClosed_closedBall)
  rw [Set.mem_iInter] at hx
  have hxball : ∀ n, x ∈ Metric.ball (cc n) (rr n) := fun n ↦ hnest n (hx (n + 1))
  let idx : Fin (m + 1) → ℕ → ℕ := fun j k ↦ (m + 1) * k + j.val
  have hdir : ∀ j k, dir (idx j k) = j := by
    intro j k; ext
    simp only [dir, idx]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hidx_inj : ∀ j, Function.Injective (idx j) := by
    intro j a b h
    simp only [idx] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (by linarith)
  have hidx_lim : ∀ j, Tendsto (idx j) atTop atTop := fun j ↦
    tendsto_atTop_mono (fun k ↦ show k ≤ (m + 1) * k + j.val by nlinarith) tendsto_id
  have hlimr : ∀ j, Tendsto (fun k ↦ rr (idx j k)) atTop (𝓝 0) := fun j ↦
    hrr_lim.comp (hidx_lim j)
  have hlim1 : ∀ j, Tendsto (fun k ↦ 1 / ((idx j k : ℝ) + 1)) atTop (𝓝 0) := fun j ↦
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hidx_lim j)
  refine ⟨x, hcl0 (hx 0),
    ⟨fun k ↦ bb (idx (Fin.last m) k), hbb_inj.comp (hidx_inj _), ?_⟩,
    fun i ↦ ⟨fun k ↦ bb (idx (Fin.castSucc i) k), hbb_inj.comp (hidx_inj _), ?_, ?_⟩⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have h2 : Tendsto (fun k ↦ 2 * rr (idx (Fin.last m) k)) atTop (𝓝 0) := by
      simpa using (hlimr (Fin.last m)).const_mul 2
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h2
    set n := idx (Fin.last m) k
    have h1 : bb n +ᵥ w ∈ Metric.ball (cc n) (rr n) :=
      hlast n (dir n) (cc n) (rr n) (seq n).2 (used n) (hdir _ _)
    have h3 := hxball n
    rw [Metric.mem_ball] at h1 h3
    have htri := dist_triangle (bb n +ᵥ w) (cc n) x
    rw [dist_comm (cc n) x] at htri
    linarith
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (hlim1 (Fin.castSucc i))
    set n := idx (Fin.castSucc i) k
    exact (hfaceP n (dir n) (cc n) (rr n) (seq n).2 (used n) i (hdir _ _)).1.le
  · rw [tendsto_iff_dist_tendsto_zero]
    have h2 : Tendsto
        (fun k ↦ 1 / ((idx (Fin.castSucc i) k : ℝ) + 1) + 2 * rr (idx (Fin.castSucc i) k))
        atTop (𝓝 0) := by
      simpa using (hlim1 (Fin.castSucc i)).add ((hlimr (Fin.castSucc i)).const_mul 2)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h2
    set n := idx (Fin.castSucc i) k
    have hxn : x ∈ Metric.ball (c' n (dir n) (cc n) (rr n) (seq n).2 (used n))
        (r' n (dir n) (cc n) (rr n) (seq n).2 (used n)) := by
      have hb := hxball (n + 1); rwa [hcc, hrr] at hb
    exact (hfaceP n (dir n) (cc n) (rr n) (seq n).2 (used n) i (hdir _ _)).2 x hxn |>.le

/-- Proposition `\label{K:prop:criterion}` (Cube criterion): if `(w, λ, Ψ)` is an `m`-dimensional
cube datum for `(X, μ)` and `a ∈ X`, and `E ⊆ X` is open with `0 < μ E`, then there exists
`x ∈ X^{[m]}` such that `y = cubeMerge (w, x) ∈ X^{[m+1]}` is an `(m + 1)`-dimensional Erdős cube
with `y_{\vec 0} = a` and `y_{\vec 1} = x_{\vec 1} ∈ E`. -/
theorem prop_criterion {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddAction Γ X] [ContinuousConstVAdd Γ X]
    {μ : Measure X} {a : X} {m : ℕ} {w : CubeSpace X m}
    {lam : Measure (CubeSpace X m)} {Ψ : ℕ → Finset Γ}
    (hd : IsCubeDatum Γ μ a m w lam Ψ) {E : Set X} (hEo : IsOpen E) (hE : 0 < μ E) :
    ∃ x : CubeSpace X m,
      IsErdosCube (Γ := Γ) (cubeMerge (w, x)) ∧
        cubeMerge (w, x) (fun _ ↦ false) = a ∧
        x (fun _ ↦ true) ∈ E ∧
        cubeMerge (w, x) (fun _ ↦ true) ∈ E := by
  rcases isCubeDatum_iff.mp hd with ⟨⟨hprob, herg, hΨ, hgen, hbot⟩, hmarg, hface, hsupp⟩
  have htopV_cont : Continuous fun y : CubeSpace X m ↦ y (fun _ ↦ true) :=
    continuous_apply (ι := Fin m → Bool) (A := fun _ ↦ X) (fun _ ↦ true)
  have hV0o : IsOpen ((fun y : CubeSpace X m ↦ y (fun _ ↦ true)) ⁻¹' E) :=
    hEo.preimage htopV_cont
  have hV0 : 0 < lam ((fun y : CubeSpace X m ↦ y (fun _ ↦ true)) ⁻¹' E) := by
    rw [← Measure.map_apply htopV_cont.measurable hEo.measurableSet, hmarg (fun _ ↦ true)]
    exact hE
  obtain ⟨x, hxV0, ⟨β, hβ, hlim⟩, hfaces⟩ :=
    cube_criterion_abstract (Y := CubeSpace X m) (Z := CubeSpace X (m - 1))
      hΨ hgen dimLowerFace dimUpperFace continuous_dimLowerFace continuous_dimUpperFace
      dimLowerFace_vadd dimUpperFace_vadd dist_dimUpperFace_le hface hsupp hV0o hV0
  refine ⟨x, isErdosCube_succ_iff_tendsto_faces.mpr fun i ↦ ?_, hbot, hxV0, hxV0⟩
  induction i using Fin.lastCases with
  | last =>
    refine ⟨β, hβ, ?_⟩
    simpa [cubeLowerFace_last_cubeMerge, cubeUpperFace_last_cubeMerge] using hlim
  | cast j =>
    cases m with
    | zero => exact j.elim0
    | succ k =>
      obtain ⟨β', hβ', h1, h2⟩ := hfaces j
      refine ⟨β', hβ', ?_⟩
      rw [cubeLowerFace_castSucc_cubeMerge, cubeUpperFace_castSucc_cubeMerge]
      have hlim_pair :=
        (continuous_cubeMerge.tendsto (cubeUpperFace j w, cubeUpperFace j x)).comp
          (h1.prodMk_nhds h2)
      refine hlim_pair.congr fun n ↦ ?_
      simp only [Function.comp_apply, ← cubeMerge_vadd]
      rfl

end NestedAndCriterion

end Papers.arxiv_2610_39637
