module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimal
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.Optimization.VariationalAnalysis.DefinableKL
public import Papers.arxiv_2609_37489.Subproblem

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# General O-Minimal Definability of `F`, `F_M`, and `S_M`

Establishes general o-minimal definability (`Real.OMinimalStructure.IsDefinableFun` and
`VariationalAnalysis.OMinimalDefinable.IsDefinableEReal`) for arbitrary definable learning
standard deviation functions `h` across:

1. **Piecewise-linear interpolation & `pwlObj` (`S_M`)**: definable in any
   `D : Real.OMinimalStructure` whenever `h_j(·; σ_j)` is `D`-definable on `[0, b]`.
2. **Sample average approximation `saaObj` (`F_M`)**: definable in any `D : Real.OMinimalStructure`
   whenever `h_j(·; σ_j)` is `D`-definable on `[0, b]`.
3. **Exact normal-loss objective `abstractObj` (`F`)**: proves `AnalyticOnNhd ℝ normalLoss univ`
   and deduces `D`-definability of `F` in any `D : Real.OMinimalStructure` expanding
   `Real.restrictedAnalyticFamily` (in particular `Real.anDivOMinimalStructure`) whenever
   `h_j(·; σ_j)` is `D`-definable and positively bounded below on `[0, b]`.

Both fixed-`x` (`n`-slice) and joint `(x, n)` formulations are provided.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Real.OMinimalStructure
open scoped Topology NNReal Interval

namespace Papers.arxiv_2609_37489

/-! ### General `D`-Definable Calculus Helpers -/

/-- The coordinate box `{v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}` is definable in every
geometric o-minimal structure `D`. -/
lemma isDefinable_box_fin (D : Real.OMinimalStructure) (k : ℕ) (b : ℝ) :
    D.IsDefinable {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} :=
  (isDefinable_pi_Icc D (fun _ ↦ 0) (fun _ ↦ b)).of_eq <| by
    ext v
    simp only [Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]

/-- Finite sums of `D`-definable functions on `U` are `D`-definable on `U`. -/
lemma isDefinableFun_sum_fin {D : Real.OMinimalStructure} {k : ℕ} {U : Set (Fin k → ℝ)}
    {ι : Type*} (s : Finset ι) {f : ι → (Fin k → ℝ) → ℝ}
    (hU : D.IsDefinable U) (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDefinableFun.const hU 0
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun v _ ↦ by simp [Finset.sum_insert ha]

/-- Every singleton `{c}` in `Fin m → ℝ` is definable in every geometric o-minimal structure `D`. -/
lemma isDefinable_singleton_fin (D : Real.OMinimalStructure) {m : ℕ} (c : Fin m → ℝ) :
    D.IsDefinable ({c} : Set (Fin m → ℝ)) := by
  have hcoord : ∀ i : Fin m, D.IsDefinable {u : Fin m → ℝ | u i = c i} := fun i ↦
    ((IsDefinable.coord_le_const D i (c i)).inter (IsDefinable.const_le_coord D (c i) i)).of_eq <|
      by ext u; simp [le_antisymm_iff]
  have hfin : ∀ s : Finset (Fin m), D.IsDefinable {u : Fin m → ℝ | ∀ i ∈ s, u i = c i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using IsDefinable.univ D m
    | insert i s _ ih =>
      exact ((hcoord i).inter ih).of_eq <| by
        ext u
        simp
  exact (hfin Finset.univ).of_eq <| by
    ext u
    simp [funext_iff]

/-- Every finite subset of `Fin m → ℝ` is definable in every geometric o-minimal structure `D`. -/
lemma isDefinable_of_finite (D : Real.OMinimalStructure) {m : ℕ} {U : Set (Fin m → ℝ)}
    (hU : U.Finite) : D.IsDefinable U := by
  classical
  have hfin : ∀ s : Finset (Fin m → ℝ), D.IsDefinable (s : Set (Fin m → ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using IsDefinable.empty D m
    | insert c s _ ih =>
      exact ((isDefinable_singleton_fin D c).union ih).of_eq <| by
        ext u
        simp
  exact (hfin hU.toFinset).of_eq <| by simp

/-- Every function on a finite subset `U ⊆ Fin m → ℝ` is definable in every geometric o-minimal
structure `D`. -/
lemma isDefinableFun_of_finite (D : Real.OMinimalStructure) {m : ℕ} {U : Set (Fin m → ℝ)}
    (hU : U.Finite) (f : (Fin m → ℝ) → ℝ) : D.IsDefinableFun U f := by
  classical
  have hfin : ∀ s : Finset (Fin m → ℝ), D.IsDefinableFun (s : Set (Fin m → ℝ)) f := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty]
      exact (IsDefinableFun.const (IsDefinable.empty D m) 0).congr fun _ hx ↦ False.elim hx
    | insert c s _ ih =>
      have hc : D.IsDefinable ({c} : Set (Fin m → ℝ)) := isDefinable_singleton_fin D c
      have hfc : D.IsDefinableFun ({c} : Set (Fin m → ℝ)) f :=
        (IsDefinableFun.const hc (f c)).congr fun u hu ↦ by simp [Set.mem_singleton_iff.1 hu]
      rw [Finset.coe_insert, Set.insert_eq]
      exact IsDefinableFun.glue hfc ih (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact (hfin hU.toFinset).mono (isDefinable_of_finite D hU) fun u hu ↦ by simpa using hu

/-- Extending a `D`-definable function `f` on a `D`-definable domain `U` by `charIndicator U`
produces a `VariationalAnalysis.OMinimalDefinable.IsDefinableEReal D` functional. -/
lemma isDefinableEReal_of_isDefinableFun {D : Real.OMinimalStructure} {k : ℕ}
    {U : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ} (hf : D.IsDefinableFun U f) :
    VariationalAnalysis.OMinimalDefinable.IsDefinableEReal D
      (fun v : Fin k → ℝ ↦ (f v : EReal) + VariationalAnalysis.charIndicator U v) := by
  classical
  have hU : D.IsDefinable U := hf.definable_domain
  let g : (Fin k → ℝ) → ℝ := fun v ↦ if v ∈ U then f v else 0
  have hg : D.IsDefinableFun Set.univ g := by
    rw [← Set.union_compl_self U]
    exact IsDefinableFun.glue hf (IsDefinableFun.const hU.compl 0)
      (fun v hv ↦ by simp [g, hv]) (fun v hv ↦ by simp [g, hv.2])
  have heq : (fun v : Fin k → ℝ ↦ (f v : EReal) + VariationalAnalysis.charIndicator U v) =
      fun v : Fin k → ℝ ↦ (g v : EReal) + VariationalAnalysis.charIndicator U v := by
    ext v
    by_cases hv : v ∈ U
    · simp [g, hv]
    · simp [VariationalAnalysis.charIndicator_of_notMem hv]
  rw [heq]
  exact VariationalAnalysis.OMinimalDefinable.isDefinableEReal_add
    (VariationalAnalysis.OMinimalDefinable.isDefinableEReal_coe hg)
    (VariationalAnalysis.OMinimalDefinable.isDefinableEReal_charIndicator hU)

/-- Pullback of a 1D `D`-definable function `u ↦ φ (u 0)` along a coordinate `v ↦ v j` on `U`. -/
lemma isDefinableFun_comp_coord {D : Real.OMinimalStructure} {k : ℕ} {U : Set (Fin k → ℝ)}
    {V : Set (Fin 1 → ℝ)} (hU : D.IsDefinable U) {φ : ℝ → ℝ}
    (hφ : D.IsDefinableFun V (fun u : Fin 1 → ℝ ↦ φ (u 0)))
    (j : Fin k) (hUV : ∀ v ∈ U, (fun _ : Fin 1 ↦ v j) ∈ V) :
    D.IsDefinableFun U (fun v : Fin k → ℝ ↦ φ (v j)) :=
  hφ.comp_map (f := fun v : Fin k → ℝ ↦ fun _ : Fin 1 ↦ v j)
    ⟨hU, fun _ ↦ IsDefinableFun.proj hU j⟩ hUV

/-- Any piecewise-linear interpolation `pwlInterp bp M f` composed with a `D`-definable scalar
function `z` on `U` is `D`-definable on `U`, in every o-minimal structure `D`. -/
lemma isDefinableFun_pwlInterp {D : Real.OMinimalStructure} {k : ℕ} {U : Set (Fin k → ℝ)}
    (hU : D.IsDefinable U) (bp : ℕ → ℝ) (M : ℕ) (f : ℝ → ℝ)
    {z : (Fin k → ℝ) → ℝ} (hz : D.IsDefinableFun U z) :
    D.IsDefinableFun U (fun v ↦ pwlInterp bp M f (z v)) := by
  induction M with
  | zero =>
    simpa [pwlInterp_zero] using IsDefinableFun.const hU (f (bp 0))
  | succ t ih =>
    have hle : D.IsDefinable {v ∈ U | z v ≤ bp t} :=
      IsDefinable.le_fun hz (IsDefinableFun.const hU (bp t))
    have hgt : D.IsDefinable {v ∈ U | bp t < z v} :=
      IsDefinable.lt_fun (IsDefinableFun.const hU (bp t)) hz
    have hUeq : {v ∈ U | z v ≤ bp t} ∪ {v ∈ U | bp t < z v} = U := by
      ext v
      simp only [mem_union, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hv ↦ (le_or_gt (z v) (bp t)).imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩
    have hlin : D.IsDefinableFun U (fun v ↦
        ((bp (t + 1) - z v) * f (bp t) + (z v - bp t) * f (bp (t + 1))) /
          (bp (t + 1) - bp t)) :=
      ((((IsDefinableFun.const hU (bp (t + 1))).sub hz).mul
          (IsDefinableFun.const hU (f (bp t)))).add
        ((hz.sub (IsDefinableFun.const hU (bp t))).mul
          (IsDefinableFun.const hU (f (bp (t + 1)))))).mul
        (IsDefinableFun.const hU ((bp (t + 1) - bp t)⁻¹))
      |>.congr fun v _ ↦ by rw [div_eq_mul_inv]
    rw [← hUeq]
    exact IsDefinableFun.glue (ih.mono hle fun _ h ↦ h.1) (hlin.mono hgt fun _ h ↦ h.1)
      (fun v hv ↦ by simp [pwlInterp_succ, hv.2])
      (fun v hv ↦ by simp [pwlInterp_succ, not_le.2 hv.1.2])

/-! ### Joint `(x, n)` Coordinate Equivalence and Definable Lifting -/

/-- Canonical continuous linear equivalence `(Fin (m + k) → ℝ) ≃L[ℝ] E_m × E_k` splitting a
stacked coordinate vector into `WithLp.toLp 2 (splitLeft z)` and `WithLp.toLp 2 (splitRight z)`.
-/
@[expose] noncomputable def splitEuclideanEquiv (m k : ℕ) :
    (Fin (m + k) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) :=
  let eFin : (Fin (m + k) → ℝ) ≃L[ℝ] (Fin m → ℝ) × (Fin k → ℝ) :=
    { toFun := fun z ↦ (splitLeft z, splitRight z)
      invFun := fun p ↦ Fin.append p.1 p.2
      left_inv := fun z ↦ by
        ext i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp [splitLeft]
        · simp [splitRight]
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun z₁ z₂ ↦ by ext <;> simp [splitLeft, splitRight]
      map_smul' := fun c z ↦ by ext <;> simp [splitLeft, splitRight]
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_apply (Fin.castAdd k i)).prodMk
          (continuous_pi fun j ↦ continuous_apply (Fin.natAdd m j))
      continuous_invFun := by
        refine continuous_pi fun i ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simpa only [Fin.append_left, Function.comp_def] using
            (continuous_apply (A := fun _ : Fin m ↦ ℝ) a).comp continuous_fst
        · simpa only [Fin.append_right, Function.comp_def] using
            (continuous_apply (A := fun _ : Fin k ↦ ℝ) b).comp continuous_snd }
  eFin.trans
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm)

@[simp] lemma splitEuclideanEquiv_apply (m k : ℕ) (z : Fin (m + k) → ℝ) :
    splitEuclideanEquiv m k z =
      (WithLp.toLp 2 (splitLeft z), WithLp.toLp 2 (splitRight z)) := rfl

/-- Product of `D`-definable sets `U_X ⊆ Fin m → ℝ` and `U_N ⊆ Fin k → ℝ` in `Fin (m + k) → ℝ`.
-/
lemma isDefinable_splitProd {D : Real.OMinimalStructure} {m k : ℕ}
    {U_X : Set (Fin m → ℝ)} {U_N : Set (Fin k → ℝ)}
    (hX : D.IsDefinable U_X) (hN : D.IsDefinable U_N) :
    D.IsDefinable {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N} := by
  have h1 : D.IsDefinable {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X} :=
    hX.preimage_coord (Fin.castAdd k)
  have h2 : D.IsDefinable {z : Fin (m + k) → ℝ | splitRight z ∈ U_N} :=
    hN.preimage_coord (Fin.natAdd m)
  exact (h1.inter h2).of_eq rfl

private lemma isDefinableFun_comp_splitLeft {D : Real.OMinimalStructure} {m k : ℕ}
    {U_X : Set (Fin m → ℝ)} {U_N : Set (Fin k → ℝ)}
    (hX : D.IsDefinable U_X) (hN : D.IsDefinable U_N)
    {φ : (Fin m → ℝ) → ℝ} (hφ : D.IsDefinableFun U_X φ) :
    D.IsDefinableFun {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N}
      (fun z ↦ φ (splitLeft z)) := by
  let S := {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N}
  have hS : D.IsDefinable S := isDefinable_splitProd hX hN
  exact hφ.comp_map ⟨hS, fun i ↦ IsDefinableFun.proj hS (Fin.castAdd k i)⟩ fun _ hz ↦ hz.1

private lemma isDefinableFun_comp_splitRight {D : Real.OMinimalStructure} {m k : ℕ}
    {U_X : Set (Fin m → ℝ)} {U_N : Set (Fin k → ℝ)}
    (hX : D.IsDefinable U_X) (hN : D.IsDefinable U_N)
    {ψ : (Fin k → ℝ) → ℝ} (hψ : D.IsDefinableFun U_N ψ) :
    D.IsDefinableFun {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N}
      (fun z ↦ ψ (splitRight z)) := by
  let S := {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N}
  have hS : D.IsDefinable S := isDefinable_splitProd hX hN
  exact hψ.comp_map ⟨hS, fun j ↦ IsDefinableFun.proj hS (Fin.natAdd m j)⟩ fun _ hz ↦ hz.2

/-! ### General `D`-Definability of `saaObj` (`F_M`) and `pwlObj` (`S_M`) -/

private lemma isDefinableFun_linearPart_n {D : Real.OMinimalStructure} {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin m)) :
    D.IsDefinableFun {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}
      (fun v ↦ e + (∑ j : Fin k, d j * v j) + inner ℝ r x) := by
  let S : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hS : D.IsDefinable S := isDefinable_box_fin D k b
  exact ((IsDefinableFun.const hS e).add
    (isDefinableFun_sum_fin (Finset.univ : Finset (Fin k)) hS fun j _ ↦
      (IsDefinableFun.const hS (d j)).mul (IsDefinableFun.proj hS j))).add
    (IsDefinableFun.const hS (inner ℝ r x))

/-- General `D`-definability of `n ↦ saaObj ... x (WithLp.toLp 2 v)` on `{v | ∀ j, v j ∈ [0, b]}`
in any o-minimal structure `D` in which each `u ↦ h j (u 0) (σ j)` is definable on `[0, b]`. -/
lemma isDefinableFun_saaObj_n {D : Real.OMinimalStructure} {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    D.IsDefinableFun {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}
      (fun v ↦ saaObj e d r h q g σ ζ M x (WithLp.toLp 2 v)) := by
  let S : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hS : D.IsDefinable S := isDefinable_box_fin D k b
  have h_def : ∀ j, D.IsDefinableFun S (fun v ↦ h j (v j) (σ j)) := fun j ↦
    isDefinableFun_comp_coord (φ := fun t ↦ h j t (σ j)) hS (hh_def j) j
      fun v hv ↦ hv j
  have h_ne : ∀ j, ∀ v ∈ S, h j (v j) (σ j) ≠ 0 := fun j v hv ↦ hh_ne j (v j) (hv j)
  have hlin := isDefinableFun_linearPart_n (D := D) e b d r x
  have hnl : D.IsDefinableFun S (fun v ↦
      saaNonlinearObj h q g σ ζ M x (WithLp.toLp 2 v)) := by
    refine (IsDefinableFun.const hS ((M : ℝ)⁻¹)).mul ?_
    refine isDefinableFun_sum_fin (Finset.range M) hS fun t _ ↦ ?_
    refine isDefinableFun_sum_fin (Finset.univ : Finset (Fin k)) hS fun j _ ↦ ?_
    refine (h_def j).mul ?_
    refine isDefinableFun_sum_fin (Finset.univ : Finset (Fin m)) hS fun i _ ↦ ?_
    refine (IsDefinableFun.const hS (q j i)).mul ?_
    exact IsDefinableFun.sup (IsDefinableFun.const hS (0 : ℝ))
      ((IsDefinableFun.const hS (ζ t)).add
        ((IsDefinableFun.const hS (g j i x)).div (h_def j) (h_ne j)))
  exact (hlin.add hnl).congr fun v _ ↦ by rw [saaObj_def]

private lemma isDefinableFun_h_joint {D : Real.OMinimalStructure} {m k : ℕ}
    (b : ℝ) {h : Fin k → ℝ → ℝ → ℝ} {σ : Fin k → ℝ}
    {U_X : Set (Fin m → ℝ)} (hU_X : D.IsDefinable U_X)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j))) :
    ∀ j, D.IsDefinableFun
      {z : Fin (m + k) → ℝ |
        splitLeft z ∈ U_X ∧ splitRight z ∈ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}}
      (fun z ↦ h j (splitRight z j) (σ j)) := fun j ↦ by
  let U_N : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hU_N : D.IsDefinable U_N := isDefinable_box_fin D k b
  exact isDefinableFun_comp_splitRight hU_X hU_N
    (isDefinableFun_comp_coord (φ := fun t ↦ h j t (σ j)) hU_N (hh_def j) j
      fun v hv ↦ hv j)

private lemma isDefinableFun_linearPart_joint {D : Real.OMinimalStructure} {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {U_X : Set (Fin m → ℝ)} (hU_X : D.IsDefinable U_X) :
    D.IsDefinableFun
      {z : Fin (m + k) → ℝ |
        splitLeft z ∈ U_X ∧ splitRight z ∈ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}}
      (fun z ↦ e + (∑ j : Fin k, d j * splitRight z j) +
        inner ℝ r (WithLp.toLp 2 (splitLeft z))) := by
  let U_N : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hU_N : D.IsDefinable U_N := isDefinable_box_fin D k b
  let S := {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N}
  have hS : D.IsDefinable S := isDefinable_splitProd hU_X hU_N
  have hr : D.IsDefinableFun S (fun z ↦ inner ℝ r (WithLp.toLp 2 (splitLeft z))) := by
    have hinner : D.IsDefinableFun U_X (fun u ↦ ∑ i : Fin m, u i * r i) :=
      isDefinableFun_sum_fin Finset.univ hU_X fun i _ ↦
        (IsDefinableFun.proj hU_X i).mul (IsDefinableFun.const hU_X (r i))
    exact (isDefinableFun_comp_splitLeft hU_X hU_N hinner).congr fun z _ ↦ by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hd : D.IsDefinableFun S (fun z ↦ ∑ j : Fin k, d j * splitRight z j) :=
    isDefinableFun_sum_fin Finset.univ hS fun j _ ↦
      (IsDefinableFun.const hS (d j)).mul (IsDefinableFun.proj hS (Fin.natAdd m j))
  exact ((IsDefinableFun.const hS e).add hd).add hr

/-- Joint `(x, n)` `D`-definability of `saaObj` on `U_X × [0, b]^k` in any `D`. -/
lemma isDefinableFun_saaObj_joint {D : Real.OMinimalStructure} {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) {U_X : Set (Fin m → ℝ)} (hU_X : D.IsDefinable U_X)
    (hg_def : ∀ j i, D.IsDefinableFun U_X (fun u ↦ g j i (WithLp.toLp 2 u)))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    D.IsDefinableFun
      {z : Fin (m + k) → ℝ |
        splitLeft z ∈ U_X ∧ splitRight z ∈ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}}
      (fun z ↦ saaObj e d r h q g σ ζ M
        (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z))) := by
  let U_N : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hU_N : D.IsDefinable U_N := isDefinable_box_fin D k b
  let S := {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N}
  have hS : D.IsDefinable S := isDefinable_splitProd hU_X hU_N
  have h_def : ∀ j, D.IsDefinableFun S (fun z ↦ h j (splitRight z j) (σ j)) :=
    isDefinableFun_h_joint b hU_X hh_def
  have h_ne : ∀ j, ∀ z ∈ S, h j (splitRight z j) (σ j) ≠ 0 :=
    fun j z hz ↦ hh_ne j (splitRight z j) (hz.2 j)
  have h_g : ∀ j i, D.IsDefinableFun S (fun z ↦ g j i (WithLp.toLp 2 (splitLeft z))) :=
    fun j i ↦ isDefinableFun_comp_splitLeft hU_X hU_N (hg_def j i)
  have hlin := isDefinableFun_linearPart_joint e b d r hU_X
  have hnl : D.IsDefinableFun S (fun z ↦
      saaNonlinearObj h q g σ ζ M
        (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z))) := by
    refine (IsDefinableFun.const hS ((M : ℝ)⁻¹)).mul ?_
    refine isDefinableFun_sum_fin (Finset.range M) hS fun t _ ↦ ?_
    refine isDefinableFun_sum_fin Finset.univ hS fun j _ ↦ ?_
    refine (h_def j).mul ?_
    refine isDefinableFun_sum_fin Finset.univ hS fun i _ ↦ ?_
    refine (IsDefinableFun.const hS (q j i)).mul ?_
    exact IsDefinableFun.sup (IsDefinableFun.const hS 0)
      ((IsDefinableFun.const hS (ζ t)).add ((h_g j i).div (h_def j) (h_ne j)))
  exact (hlin.add hnl).congr fun z _ ↦ by rw [saaObj_def]

/-- General `D`-definability of `n ↦ pwlObj ... x (WithLp.toLp 2 v)` on `{v | ∀ j, v j ∈ [0, b]}`
in any o-minimal structure `D` in which each `u ↦ h j (u 0) (σ j)` is definable on `[0, b]`. -/
lemma isDefinableFun_pwlObj_n {D : Real.OMinimalStructure} {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    D.IsDefinableFun {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}
      (fun v ↦ pwlObj e d r h q g σ bp M x (WithLp.toLp 2 v)) := by
  let S : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hS : D.IsDefinable S := isDefinable_box_fin D k b
  have h_def : ∀ j, D.IsDefinableFun S (fun v ↦ h j (v j) (σ j)) := fun j ↦
    isDefinableFun_comp_coord (φ := fun t ↦ h j t (σ j)) hS (hh_def j) j
      fun v hv ↦ hv j
  have h_ne : ∀ j, ∀ v ∈ S, h j (v j) (σ j) ≠ 0 := fun j v hv ↦ hh_ne j (v j) (hv j)
  have hlin := isDefinableFun_linearPart_n (D := D) e b d r x
  have hnl : D.IsDefinableFun S (fun v ↦
      ∑ j : Fin k, h j (v j) (σ j) *
        ∑ i : Fin m, q j i * pwlInterp bp M normalLoss (g j i x / h j (v j) (σ j))) := by
    refine isDefinableFun_sum_fin (Finset.univ : Finset (Fin k)) hS fun j _ ↦ ?_
    refine (h_def j).mul ?_
    refine isDefinableFun_sum_fin (Finset.univ : Finset (Fin m)) hS fun i _ ↦ ?_
    refine (IsDefinableFun.const hS (q j i)).mul ?_
    exact isDefinableFun_pwlInterp hS bp M normalLoss
      ((IsDefinableFun.const hS (g j i x)).div (h_def j) (h_ne j))
  exact (hlin.add hnl).congr fun v _ ↦ by rw [pwlObj_def]

/-- Joint `(x, n)` `D`-definability of `pwlObj` on `U_X × [0, b]^k` in any `D`. -/
lemma isDefinableFun_pwlObj_joint {D : Real.OMinimalStructure} {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) {U_X : Set (Fin m → ℝ)} (hU_X : D.IsDefinable U_X)
    (hg_def : ∀ j i, D.IsDefinableFun U_X (fun u ↦ g j i (WithLp.toLp 2 u)))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    D.IsDefinableFun
      {z : Fin (m + k) → ℝ |
        splitLeft z ∈ U_X ∧ splitRight z ∈ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}}
      (fun z ↦ pwlObj e d r h q g σ bp M
        (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z))) := by
  let U_N : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hU_N : D.IsDefinable U_N := isDefinable_box_fin D k b
  let S := {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N}
  have hS : D.IsDefinable S := isDefinable_splitProd hU_X hU_N
  have h_def : ∀ j, D.IsDefinableFun S (fun z ↦ h j (splitRight z j) (σ j)) :=
    isDefinableFun_h_joint b hU_X hh_def
  have h_ne : ∀ j, ∀ z ∈ S, h j (splitRight z j) (σ j) ≠ 0 :=
    fun j z hz ↦ hh_ne j (splitRight z j) (hz.2 j)
  have h_g : ∀ j i, D.IsDefinableFun S (fun z ↦ g j i (WithLp.toLp 2 (splitLeft z))) :=
    fun j i ↦ isDefinableFun_comp_splitLeft hU_X hU_N (hg_def j i)
  have hlin := isDefinableFun_linearPart_joint e b d r hU_X
  have hnl : D.IsDefinableFun S (fun z ↦
      ∑ j : Fin k, h j (splitRight z j) (σ j) *
        ∑ i : Fin m, q j i * pwlInterp bp M normalLoss
          (g j i (WithLp.toLp 2 (splitLeft z)) / h j (splitRight z j) (σ j))) := by
    refine isDefinableFun_sum_fin Finset.univ hS fun j _ ↦ ?_
    refine (h_def j).mul ?_
    refine isDefinableFun_sum_fin Finset.univ hS fun i _ ↦ ?_
    refine (IsDefinableFun.const hS (q j i)).mul ?_
    exact isDefinableFun_pwlInterp hS bp M normalLoss ((h_g j i).div (h_def j) (h_ne j))
  exact (hlin.add hnl).congr fun z _ ↦ by rw [pwlObj_def]

/-! ### Real-Analyticity of `normalLoss` and `D`-Definability of `abstractObj` (`F`) -/

private lemma analyticOnNhd_gaussianPDFReal_std :
    AnalyticOnNhd ℝ (gaussianPDFReal 0 1) Set.univ := by
  intro c _
  have hexp : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (-(t ^ 2) * (2 : ℝ)⁻¹)) c := by
    have hpoly : AnalyticAt ℝ (fun t : ℝ ↦ -(t ^ 2) * (2 : ℝ)⁻¹) c :=
      ((analyticAt_id.pow 2).neg).mul analyticAt_const
    exact hpoly.rexp'
  have hconst : AnalyticAt ℝ (fun _ : ℝ ↦ (√(2 * Real.pi))⁻¹) c := analyticAt_const
  refine (hconst.mul hexp).congr ?_
  filter_upwards with t
  simp [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, div_eq_mul_inv]

/-- The standard normal loss function `normalLoss` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_normalLoss : AnalyticOnNhd ℝ normalLoss Set.univ := by
  have hcdf : AnalyticOnNhd ℝ (cdf (gaussianReal 0 1)) Set.univ := by
    intro c _
    let f := gaussianPDFReal 0 1
    have hf_cont : Continuous f :=
      continuousOn_univ.mp analyticOnNhd_gaussianPDFReal_std.continuousOn
    let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
    have hL_meas : AEStronglyMeasurable L (volume.restrict (Ι (0 : ℝ) 1)) :=
      (continuous_id.smul continuous_const).aestronglyMeasurable
    have hL_norm : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 :=
      ae_of_all _ fun t ht ↦ by
        rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        simp only [L, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id,
          mul_one, abs_of_pos ht.1]
        exact ht.2
    have h_int : AnalyticAt ℝ (fun z : ℝ ↦ ∫ t in (0 : ℝ)..1, f (c + L t (z - c))) c :=
      (analyticOnNhd_gaussianPDFReal_std c (Set.mem_univ c)).intervalIntegral_comp hL_meas hL_norm
    have h_mul : AnalyticAt ℝ (fun z : ℝ ↦
        cdf (gaussianReal 0 1) c +
          (z - c) * ∫ t in (0 : ℝ)..1, f (c + L t (z - c))) c :=
      analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul h_int)
    refine h_mul.congr ?_
    filter_upwards with z
    have hftc : cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) c = ∫ u in c..z, f u := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
        (hf_cont.intervalIntegrable c z)
    have hsub : (z - c) * ∫ t in (0 : ℝ)..1, f (c + L t (z - c)) = ∫ u in c..z, f u := by
      have hL_eq : (fun t : ℝ ↦ f (c + L t (z - c))) = fun t ↦ f ((z - c) * t + c) := by
        ext t; simp [L, mul_comm, add_comm]
      rw [hL_eq, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_add f (z - c) c]
      simp [mul_zero, mul_one, zero_add]
    linarith
  intro z _
  exact (analyticAt_id.mul (hcdf z (Set.mem_univ z))).add
    (analyticOnNhd_gaussianPDFReal_std z (Set.mem_univ z))

/-- In any geometric o-minimal structure `D` expanding `Real.restrictedAnalyticFamily`,
`normalLoss` is `D`-definable on every compact interval `[-R, R]` (`0 < R`). -/
lemma isDefinableFun_normalLoss_Icc {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {R : ℝ} (hR : 0 < R) :
    D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-R) R} (fun u ↦ normalLoss (u 0)) := by
  have hab : ∀ i : Fin 1, (-R) < R := fun _ ↦ by linarith
  have hproj : AnalyticOnNhd ℝ (fun u : Fin 1 → ℝ ↦ u 0) Set.univ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticOnNhd Set.univ
  have han : AnalyticOnNhd ℝ (fun u : Fin 1 → ℝ ↦ normalLoss (u 0)) Set.univ :=
    analyticOnNhd_normalLoss.comp hproj fun _ _ ↦ Set.mem_univ _
  have hbox := Real.OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd
    hExp hab isOpen_univ (Set.subset_univ _) han
  have heq : Real.compactBox (fun _ : Fin 1 ↦ -R) (fun _ ↦ R) =
      {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-R) R} := by
    ext u
    simp [Real.compactBox, Pi.le_def, Fin.forall_fin_one]
  rwa [heq] at hbox

/-- General `D`-definability of `n ↦ abstractObj ... x (WithLp.toLp 2 v)` on
`{v | ∀ j, v j ∈ [0, b]}` in any o-minimal structure `D` expanding `Real.restrictedAnalyticFamily`,
whenever each `u ↦ h j (u 0) (σ j)` is `D`-definable and uniformly bounded below by a positive
constant on `[0, b]`. -/
lemma isDefinableFun_abstractObj_n {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_lb : ∀ j, ∃ c > (0 : ℝ), ∀ t ∈ Set.Icc 0 b, c ≤ h j t (σ j)) :
    D.IsDefinableFun {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}
      (fun v ↦ abstractObj e d r h q g σ x (WithLp.toLp 2 v)) := by
  let S : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hS : D.IsDefinable S := isDefinable_box_fin D k b
  choose c hc_pos hc_le using hh_lb
  have h_def : ∀ j, D.IsDefinableFun S (fun v ↦ h j (v j) (σ j)) := fun j ↦
    isDefinableFun_comp_coord (φ := fun t ↦ h j t (σ j)) hS (hh_def j) j
      fun v hv ↦ hv j
  have h_ne : ∀ j, ∀ v ∈ S, h j (v j) (σ j) ≠ 0 := fun j v hv ↦
    (lt_of_lt_of_le (hc_pos j) (hc_le j (v j) (hv j))).ne'
  have hlin := isDefinableFun_linearPart_n (D := D) e b d r x
  have hnl : D.IsDefinableFun S (fun v ↦
      abstractNonlinearObj h q g σ x (WithLp.toLp 2 v)) := by
    refine isDefinableFun_sum_fin (Finset.univ : Finset (Fin k)) hS fun j _ ↦ ?_
    refine (h_def j).mul ?_
    refine isDefinableFun_sum_fin (Finset.univ : Finset (Fin m)) hS fun i _ ↦ ?_
    refine (IsDefinableFun.const hS (q j i)).mul ?_
    let R : ℝ := 1 + |g j i x| / c j
    have hR : 0 < R := by
      have hpos : 0 ≤ |g j i x| / c j := div_nonneg (abs_nonneg _) (hc_pos j).le
      linarith
    have harg : D.IsDefinableFun S (fun v ↦ g j i x / h j (v j) (σ j)) :=
      (IsDefinableFun.const hS (g j i x)).div (h_def j) (h_ne j)
    have hmaps : ∀ v ∈ S, (fun _ : Fin 1 ↦ g j i x / h j (v j) (σ j)) ∈
        {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-R) R} := fun v hv ↦ by
      have hcj : c j ≤ h j (v j) (σ j) := hc_le j (v j) (hv j)
      have habs : |g j i x / h j (v j) (σ j)| ≤ R := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le (hc_pos j) hcj)]
        have hdiv : |g j i x| / h j (v j) (σ j) ≤ |g j i x| / c j :=
          div_le_div_of_nonneg_left (abs_nonneg _) (hc_pos j) hcj
        linarith
      exact abs_le.mp habs
    exact (isDefinableFun_normalLoss_Icc hExp hR).comp_map
      ⟨hS, fun _ ↦ harg⟩ fun v hv ↦ hmaps v hv
  exact (hlin.add hnl).congr fun v _ ↦ by rw [abstractObj_def]

/-- Joint `(x, n)` `D`-definability of `abstractObj` on `U_X × [0, b]^k` in any `D` expanding
`Real.restrictedAnalyticFamily`, whenever `g j i` is bounded on `U_X`. -/
lemma isDefinableFun_abstractObj_joint {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    {U_X : Set (Fin m → ℝ)} (hU_X : D.IsDefinable U_X)
    (hg_def : ∀ j i, D.IsDefinableFun U_X (fun u ↦ g j i (WithLp.toLp 2 u)))
    (hg_bdd : ∀ j i, ∃ M_g : ℝ, ∀ u ∈ U_X, |g j i (WithLp.toLp 2 u)| ≤ M_g)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_lb : ∀ j, ∃ c > (0 : ℝ), ∀ t ∈ Set.Icc 0 b, c ≤ h j t (σ j)) :
    D.IsDefinableFun
      {z : Fin (m + k) → ℝ |
        splitLeft z ∈ U_X ∧ splitRight z ∈ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}}
      (fun z ↦ abstractObj e d r h q g σ
        (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z))) := by
  let U_N : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hU_N : D.IsDefinable U_N := isDefinable_box_fin D k b
  let S := {z : Fin (m + k) → ℝ | splitLeft z ∈ U_X ∧ splitRight z ∈ U_N}
  have hS : D.IsDefinable S := isDefinable_splitProd hU_X hU_N
  choose c hc_pos hc_le using hh_lb
  have h_def : ∀ j, D.IsDefinableFun S (fun z ↦ h j (splitRight z j) (σ j)) :=
    isDefinableFun_h_joint b hU_X hh_def
  have h_ne : ∀ j, ∀ z ∈ S, h j (splitRight z j) (σ j) ≠ 0 :=
    fun j z hz ↦ (lt_of_lt_of_le (hc_pos j) (hc_le j (splitRight z j) (hz.2 j))).ne'
  have h_g : ∀ j i, D.IsDefinableFun S (fun z ↦ g j i (WithLp.toLp 2 (splitLeft z))) :=
    fun j i ↦ isDefinableFun_comp_splitLeft hU_X hU_N (hg_def j i)
  have hlin := isDefinableFun_linearPart_joint e b d r hU_X
  have hnl : D.IsDefinableFun S (fun z ↦
      abstractNonlinearObj h q g σ
        (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z))) := by
    refine isDefinableFun_sum_fin Finset.univ hS fun j _ ↦ ?_
    refine (h_def j).mul ?_
    refine isDefinableFun_sum_fin Finset.univ hS fun i _ ↦ ?_
    refine (IsDefinableFun.const hS (q j i)).mul ?_
    obtain ⟨M_g, hMg⟩ := hg_bdd j i
    let R : ℝ := 1 + max M_g 0 / c j
    have hR : 0 < R := by
      have hpos : 0 ≤ max M_g 0 / c j := div_nonneg (le_max_right M_g 0) (hc_pos j).le
      linarith
    have harg : D.IsDefinableFun S (fun z ↦
        g j i (WithLp.toLp 2 (splitLeft z)) / h j (splitRight z j) (σ j)) :=
      (h_g j i).div (h_def j) (h_ne j)
    have hmaps : ∀ z ∈ S, (fun _ : Fin 1 ↦
        g j i (WithLp.toLp 2 (splitLeft z)) / h j (splitRight z j) (σ j)) ∈
        {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-R) R} := fun z hz ↦ by
      have hcj : c j ≤ h j (splitRight z j) (σ j) := hc_le j (splitRight z j) (hz.2 j)
      have hgm : |g j i (WithLp.toLp 2 (splitLeft z))| ≤ max M_g 0 :=
        (hMg (splitLeft z) hz.1).trans (le_max_left M_g 0)
      have habs : |g j i (WithLp.toLp 2 (splitLeft z)) / h j (splitRight z j) (σ j)| ≤ R := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le (hc_pos j) hcj)]
        have h1 : |g j i (WithLp.toLp 2 (splitLeft z))| / h j (splitRight z j) (σ j) ≤
            max M_g 0 / h j (splitRight z j) (σ j) :=
          div_le_div_of_nonneg_right hgm (lt_of_lt_of_le (hc_pos j) hcj).le
        have h2 : max M_g 0 / h j (splitRight z j) (σ j) ≤ max M_g 0 / c j :=
          div_le_div_of_nonneg_left (le_max_right M_g 0) (hc_pos j) hcj
        linarith
      exact abs_le.mp habs
    exact (isDefinableFun_normalLoss_Icc hExp hR).comp_map
      ⟨hS, fun _ ↦ harg⟩ fun z hz ↦ hmaps z hz
  exact (hlin.add hnl).congr fun z _ ↦ by rw [abstractObj_def]

/-! ### General `D`-Definable Kurdyka–Łojasiewicz Regularity (`lem:KL`, Repaired) -/

/-- `benchmarkStdDev ω (·) σ` (`ω > 0`) is definable on `[0, b]` in every geometric o-minimal
structure `D : Real.OMinimalStructure`. -/
lemma isDefinableFun_benchmarkStdDev_on_Icc (D : Real.OMinimalStructure) {b ω σ : ℝ}
    (hω : 0 < ω) :
    D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ benchmarkStdDev ω (u 0) σ) := by
  let S : Set (Fin 1 → ℝ) := {u | u 0 ∈ Set.Icc 0 b}
  have hS : D.IsDefinable S := (isDefinable_box_fin D 1 b).of_eq <| by
    ext u; simp [S, Fin.forall_fin_one]
  have harg : D.IsDefinableFun S (fun u ↦ 1 + ω * u 0) :=
    (IsDefinableFun.const hS 1).add ((IsDefinableFun.const hS ω).mul (IsDefinableFun.proj hS 0))
  have hnn : ∀ u ∈ S, 0 ≤ 1 + ω * u 0 := fun u hu ↦ by
    have hu0 : 0 ≤ u 0 := hu.1
    positivity
  have hsqrt : D.IsDefinableFun S (fun u ↦ Real.sqrt (1 + ω * u 0)) :=
    IsDefinableFun.sqrt harg hnn
  have hne : ∀ u ∈ S, Real.sqrt (1 + ω * u 0) ≠ 0 := fun u hu ↦ by
    have hu0 : 0 ≤ u 0 := hu.1
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  exact ((IsDefinableFun.const hS σ).div hsqrt hne).congr fun _ _ ↦ rfl

private lemma isSubdiffKLFun_box_of_isDefinableFun {D : Real.OMinimalStructure} {k : ℕ} {b : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf : D.IsDefinableFun {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}
      (fun v ↦ f (WithLp.toLp 2 v))) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (f n : EReal) + VariationalAnalysis.charIndicator (learningBox k b) n) := by
  let equiv : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
  refine VariationalAnalysis.OMinimalDefinable.isSubdiffKLFun_of_isDefinableEReal_comp
    (D := D) equiv ?_
  have hfun : ((fun n : EuclideanSpace ℝ (Fin k) ↦
        (f n : EReal) + VariationalAnalysis.charIndicator (learningBox k b) n) ∘ equiv) =
      fun v : Fin k → ℝ ↦
        (f (WithLp.toLp 2 v) : EReal) +
          VariationalAnalysis.charIndicator {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} v := by
    ext v
    by_cases hv : ∀ j, v j ∈ Set.Icc 0 b
    · have hmem : WithLp.toLp 2 v ∈ learningBox k b := hv
      have hv_mem : v ∈ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} := hv
      dsimp only [Function.comp_apply, equiv]
      rw [PiLp.continuousLinearEquiv_symm_apply,
        VariationalAnalysis.charIndicator_of_mem hmem,
        VariationalAnalysis.charIndicator_of_mem hv_mem]
    · have hnot : WithLp.toLp 2 v ∉ learningBox k b := fun hmem ↦ hv fun j ↦ hmem j
      have hv_not : v ∉ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} := hv
      dsimp only [Function.comp_apply, equiv]
      rw [PiLp.continuousLinearEquiv_symm_apply,
        VariationalAnalysis.charIndicator_of_notMem hnot,
        VariationalAnalysis.charIndicator_of_notMem hv_not]
  rw [hfun]
  exact isDefinableEReal_of_isDefinableFun hf

private lemma isSubdiffKLFun_joint_of_isDefinableFun {D : Real.OMinimalStructure} {m k : ℕ}
    {b : ℝ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hF : D.IsDefinableFun
      {z : Fin (m + k) → ℝ |
        splitLeft z ∈ ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X) ∧
        splitRight z ∈ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}}
      (fun z ↦ F (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z)))) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (F p.1 p.2 : EReal) + VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) := by
  refine VariationalAnalysis.OMinimalDefinable.isSubdiffKLFun_of_isDefinableEReal_comp
    (D := D) (splitEuclideanEquiv m k) ?_
  let U := {z : Fin (m + k) → ℝ |
    splitLeft z ∈ ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X) ∧
    splitRight z ∈ {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b}}
  have hfun : ((fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (F p.1 p.2 : EReal) + VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) ∘
        splitEuclideanEquiv m k) =
      fun z : Fin (m + k) → ℝ ↦
        (F (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z)) : EReal) +
          VariationalAnalysis.charIndicator U z := by
    ext z
    dsimp only [Function.comp_apply]
    rw [splitEuclideanEquiv_apply]
    by_cases hz : z ∈ U
    · have hp : (WithLp.toLp 2 (splitLeft z), WithLp.toLp 2 (splitRight z)) ∈
          X ×ˢ learningBox k b := ⟨hz.1, fun j ↦ hz.2 j⟩
      rw [VariationalAnalysis.charIndicator_of_mem hp,
        VariationalAnalysis.charIndicator_of_mem hz]
    · have hp : (WithLp.toLp 2 (splitLeft z), WithLp.toLp 2 (splitRight z)) ∉
          X ×ˢ learningBox k b := fun hmem ↦ hz ⟨hmem.1, fun j ↦ hmem.2 j⟩
      rw [VariationalAnalysis.charIndicator_of_notMem hp,
        VariationalAnalysis.charIndicator_of_notMem hz]
  rw [hfun]
  exact isDefinableEReal_of_isDefinableFun hF

private lemma finite_preimage_toLp {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX : X.Finite) :
    ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X).Finite :=
  hX.preimage ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.injective.injOn)

private lemma hh_lb_of_isLearningStdDev {k : ℕ} {b : ℝ} {h : Fin k → ℝ → ℝ → ℝ} {σ : Fin k → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) :
    ∀ j, ∃ c > (0 : ℝ), ∀ t ∈ Set.Icc 0 b, c ≤ h j t (σ j) := by
  intro j
  by_cases hb : 0 ≤ b
  · refine ⟨h j b (σ j), (hh j).1 (σ j) (hσ j) b hb, fun t ht ↦ ?_⟩
    exact (hh j).2.2.1 (σ j) (hσ j) ht.1 hb ht.2
  · exact ⟨1, one_pos, fun t ht ↦ False.elim (hb (ht.1.trans ht.2))⟩

/-- General `D`-definable `lem:KL` (`F_M(x, ·) + i_N`): in any `D : Real.OMinimalStructure`, if
each `n_j ↦ h_j(n_j; σ_j)` is `D`-definable and nonzero on `[0, b]`, then `F_M(x, ·) + i_N`
pulls back to `IsDefinableEReal D`. -/
theorem isDefinableEReal_saaObj {D : Real.OMinimalStructure} {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    VariationalAnalysis.OMinimalDefinable.IsDefinableEReal D
      (fun v : Fin k → ℝ ↦
        (saaObj e d r h q g σ ζ M x (WithLp.toLp 2 v) : EReal) +
          VariationalAnalysis.charIndicator {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} v) :=
  isDefinableEReal_of_isDefinableFun (isDefinableFun_saaObj_n e b d r q g σ ζ M x hh_def hh_ne)

/-- General `D`-definable `lem:KL` (`F_M(x, ·) + i_N`): in any `D : Real.OMinimalStructure`, if
each `n_j ↦ h_j(n_j; σ_j)` is `D`-definable and nonzero on `[0, b]`, then `F_M(x, ·) + i_N` is
`VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_saaObj {D : Real.OMinimalStructure} {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (saaObj e d r h q g σ ζ M x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n) :=
  isSubdiffKLFun_box_of_isDefinableFun
    (isDefinableFun_saaObj_n e b d r q g σ ζ M x hh_def hh_ne)

/-- General joint `(x, n)` `D`-definable `lem:KL` (`F_M + i_{X × N}`): in any
`D : Real.OMinimalStructure`, if `X` and `g` are `D`-definable and each `h_j(·; σ_j)` is
`D`-definable and nonzero on `[0, b]`, then `(x, n) ↦ F_M(x, n) + i_{X × N}(x, n)` is
`VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_saaObj_joint {D : Real.OMinimalStructure} {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX_def : D.IsDefinable ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X))
    (hg_def : ∀ j i,
      D.IsDefinableFun ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X)
        (fun u ↦ g j i (WithLp.toLp 2 u)))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (saaObj e d r h q g σ ζ M p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) :=
  isSubdiffKLFun_joint_of_isDefinableFun
    (isDefinableFun_saaObj_joint e b d r q g σ ζ M hX_def hg_def hh_def hh_ne)

/-- General joint `(x, n)` `D`-definable `lem:KL` (`F_M + i_{X × N}`) for any finite `X`. -/
theorem isSubdiffKLFun_saaObj_joint_of_finite {D : Real.OMinimalStructure} {m k : ℕ} (e b : ℝ)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : Fin k → ℝ) (ζ : ℕ → ℝ) (M : ℕ) {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX_fin : X.Finite)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (saaObj e d r h q g σ ζ M p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) :=
  isSubdiffKLFun_saaObj_joint e b d r q g σ ζ M
    (isDefinable_of_finite D (finite_preimage_toLp hX_fin))
    (fun _ _ ↦ isDefinableFun_of_finite D (finite_preimage_toLp hX_fin) _) hh_def hh_ne

/-- General `D`-definable `lem:KL` (`S_M(x, ·) + i_N`): in any `D : Real.OMinimalStructure`, if
each `n_j ↦ h_j(n_j; σ_j)` is `D`-definable and nonzero on `[0, b]`, then `S_M(x, ·) + i_N`
pulls back to `IsDefinableEReal D`. -/
theorem isDefinableEReal_pwlObj {D : Real.OMinimalStructure} {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    VariationalAnalysis.OMinimalDefinable.IsDefinableEReal D
      (fun v : Fin k → ℝ ↦
        (pwlObj e d r h q g σ bp M x (WithLp.toLp 2 v) : EReal) +
          VariationalAnalysis.charIndicator {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} v) :=
  isDefinableEReal_of_isDefinableFun (isDefinableFun_pwlObj_n e b d r q g σ bp M x hh_def hh_ne)

/-- General `D`-definable `lem:KL` (`S_M(x, ·) + i_N`): in any `D : Real.OMinimalStructure`, if
each `n_j ↦ h_j(n_j; σ_j)` is `D`-definable and nonzero on `[0, b]`, then `S_M(x, ·) + i_N` is
`VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_pwlObj {D : Real.OMinimalStructure} {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (pwlObj e d r h q g σ bp M x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n) :=
  isSubdiffKLFun_box_of_isDefinableFun
    (isDefinableFun_pwlObj_n e b d r q g σ bp M x hh_def hh_ne)

/-- General joint `(x, n)` `D`-definable `lem:KL` (`S_M + i_{X × N}`): in any
`D : Real.OMinimalStructure`, if `X` and `g` are `D`-definable and each `h_j(·; σ_j)` is
`D`-definable and nonzero on `[0, b]`, then `(x, n) ↦ S_M(x, n) + i_{X × N}(x, n)` is
`VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_pwlObj_joint {D : Real.OMinimalStructure} {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX_def : D.IsDefinable ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X))
    (hg_def : ∀ j i,
      D.IsDefinableFun ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X)
        (fun u ↦ g j i (WithLp.toLp 2 u)))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (pwlObj e d r h q g σ bp M p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) :=
  isSubdiffKLFun_joint_of_isDefinableFun
    (isDefinableFun_pwlObj_joint e b d r q g σ bp M hX_def hg_def hh_def hh_ne)

/-- General joint `(x, n)` `D`-definable `lem:KL` (`S_M + i_{X × N}`) for any finite `X`. -/
theorem isSubdiffKLFun_pwlObj_joint_of_finite {D : Real.OMinimalStructure} {m k : ℕ} (e b : ℝ)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : Fin k → ℝ) (bp : ℕ → ℝ) (M : ℕ) {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX_fin : X.Finite)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (pwlObj e d r h q g σ bp M p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) :=
  isSubdiffKLFun_pwlObj_joint e b d r q g σ bp M
    (isDefinable_of_finite D (finite_preimage_toLp hX_fin))
    (fun _ _ ↦ isDefinableFun_of_finite D (finite_preimage_toLp hX_fin) _) hh_def hh_ne

/-- General `D`-definable `lem:KL` (`F(x, ·) + i_N`): in any `D : Real.OMinimalStructure`
expanding `Real.restrictedAnalyticFamily`, if each `h_j(·; σ_j)` is `D`-definable and positively
bounded below on `[0, b]`, then `F(x, ·) + i_N` pulls back to `IsDefinableEReal D`. -/
theorem isDefinableEReal_abstractObj {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_lb : ∀ j, ∃ c > (0 : ℝ), ∀ t ∈ Set.Icc 0 b, c ≤ h j t (σ j)) :
    VariationalAnalysis.OMinimalDefinable.IsDefinableEReal D
      (fun v : Fin k → ℝ ↦
        (abstractObj e d r h q g σ x (WithLp.toLp 2 v) : EReal) +
          VariationalAnalysis.charIndicator {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} v) :=
  isDefinableEReal_of_isDefinableFun
    (isDefinableFun_abstractObj_n hExp e b d r q g σ x hh_def hh_lb)

/-- General `D`-definable `lem:KL` (`F(x, ·) + i_N`): in any `D : Real.OMinimalStructure`
expanding `Real.restrictedAnalyticFamily`, if each `h_j(·; σ_j)` is `D`-definable and positively
bounded below on `[0, b]`, then `F(x, ·) + i_N` is `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_abstractObj {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_lb : ∀ j, ∃ c > (0 : ℝ), ∀ t ∈ Set.Icc 0 b, c ≤ h j t (σ j)) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r h q g σ x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n) :=
  isSubdiffKLFun_box_of_isDefinableFun
    (isDefinableFun_abstractObj_n hExp e b d r q g σ x hh_def hh_lb)

/-- General `D`-definable `lem:KL` (`F(x, ·) + i_N`) under Assumption 1 (`IsLearningStdDev`) and
`D`-definability of `h_j(·; σ_j)` on `[0, b]` (in any `D` expanding
`Real.restrictedAnalyticFamily`). -/
theorem isSubdiffKLFun_abstractObj_of_isLearningStdDev {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hσ : ∀ j, 0 < σ j) (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j))) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r h q g σ x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n) :=
  isSubdiffKLFun_abstractObj hExp e b d r q g σ x hh_def (hh_lb_of_isLearningStdDev hh hσ)

/-- Concrete `ℝ_{an, D, inv, (·)^{1/k}}` (`Real.anDivOMinimalStructure`) specialization of
`lem:KL` for `F(x, ·) + i_N`: holds for every `IsLearningStdDev` learning function `h` that is
definable in `Real.anDivOMinimalStructure` on `[0, b]`. -/
theorem isSubdiffKLFun_abstractObj_anDiv {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hσ : ∀ j, 0 < σ j) (x : EuclideanSpace ℝ (Fin m))
    (hh_def : ∀ j, Real.anDivOMinimalStructure.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j))) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r h q g σ x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n) :=
  isSubdiffKLFun_abstractObj_of_isLearningStdDev
    Real.isExpansion_anDivOMinimalStructure_restrictedAnalyticFamily e b d r hh q g hσ x hh_def

/-- General joint `(x, n)` `D`-definable `lem:KL` (`F + i_{X × N}`) in any `D` expanding
`Real.restrictedAnalyticFamily`. -/
theorem isSubdiffKLFun_abstractObj_joint {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX_def : D.IsDefinable ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X))
    (hg_def : ∀ j i,
      D.IsDefinableFun ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X)
        (fun u ↦ g j i (WithLp.toLp 2 u)))
    (hg_bdd : ∀ j i, ∃ M_g : ℝ, ∀ u ∈
      ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' X),
        |g j i (WithLp.toLp 2 u)| ≤ M_g)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_lb : ∀ j, ∃ c > (0 : ℝ), ∀ t ∈ Set.Icc 0 b, c ≤ h j t (σ j)) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r h q g σ p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) :=
  isSubdiffKLFun_joint_of_isDefinableFun
    (isDefinableFun_abstractObj_joint hExp e b d r q g σ hX_def hg_def hg_bdd hh_def hh_lb)

/-- General joint `(x, n)` `D`-definable `lem:KL` (`F + i_{X × N}`) for any finite `X` in any `D`
expanding `Real.restrictedAnalyticFamily`. -/
theorem isSubdiffKLFun_abstractObj_joint_of_finite {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (hh_lb : ∀ j, ∃ c > (0 : ℝ), ∀ t ∈ Set.Icc 0 b, c ≤ h j t (σ j)) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r h q g σ p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) := by
  have hpre_fin := finite_preimage_toLp hX_fin
  refine isSubdiffKLFun_abstractObj_joint hExp e b d r q g σ
    (isDefinable_of_finite D hpre_fin)
    (fun _ _ ↦ isDefinableFun_of_finite D hpre_fin _) (fun j i ↦ ?_) hh_def hh_lb
  obtain ⟨M_g, hMg⟩ := (hpre_fin.image (fun u ↦ |g j i (WithLp.toLp 2 u)|)).bddAbove
  exact ⟨M_g, fun u hu ↦ hMg (Set.mem_image_of_mem _ hu)⟩

/-- General joint `(x, n)` `D`-definable `lem:KL` (`F + i_{X × N}`) for finite `X`, Assumption 1
(`IsLearningStdDev`), and `D`-definable `h_j(·; σ_j)` on `[0, b]`. -/
theorem isSubdiffKLFun_abstractObj_joint_of_isLearningStdDev {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hσ : ∀ j, 0 < σ j) {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j))) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r h q g σ p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) :=
  isSubdiffKLFun_abstractObj_joint_of_finite hExp e b d r q g σ hX_fin hh_def
    (hh_lb_of_isLearningStdDev hh hσ)

/-- Concrete `Real.anDivOMinimalStructure` joint `(x, n)` specialization of `lem:KL` for
`F + i_{X × N}` over any finite `X` (e.g., `facilitySet m p`). -/
theorem isSubdiffKLFun_abstractObj_joint_anDiv {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hσ : ∀ j, 0 < σ j) {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh_def : ∀ j, Real.anDivOMinimalStructure.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j))) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r h q g σ p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) :=
  isSubdiffKLFun_abstractObj_joint_of_isLearningStdDev
    Real.isExpansion_anDivOMinimalStructure_restrictedAnalyticFamily e b d r hh q g hσ hX_fin hh_def

/-- Unconditional joint `(x, n)` `lem:KL` for `F + i_{X × N}` under `benchmarkStdDev` and finite
`X`. -/
theorem isSubdiffKLFun_abstractObj_joint_benchmark {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ} (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ p.1 p.2 : EReal) +
          VariationalAnalysis.charIndicator (X ×ˢ learningBox k b) p) :=
  isSubdiffKLFun_abstractObj_joint_anDiv e b d r
    (fun j ↦ isLearningStdDev_benchmarkStdDev (hω j)) q g hσ hX_fin
    (fun j ↦ isDefinableFun_benchmarkStdDev_on_Icc _ (hω j))

end Papers.arxiv_2609_37489
