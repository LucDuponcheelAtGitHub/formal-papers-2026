module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Lee, "A generalized Liouville theorem via
division", arXiv:2607.00863 (v1), https://arxiv.org/abs/2607.00863v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Distribution.Lizorkin
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic

import PaperLib.Analysis.Distribution.TemperedSupport
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous

/-!
# Quotient Duality and Kurokawa's Class of Admissible Symbols on Lizorkin Space

This module characterizes the restriction maps `𝓢'(E, ℂ) → Ψ'(E)` and `𝓢'(E, ℂ) → 𝒵'(E)` as
surjective quotient maps modulo distributions (or Fourier transforms) supported at `{0}`, proves
uniqueness of canonical tempered representatives avoiding `0` in their distributional (or frequency)
support, and develops Kurokawa's class of admissible symbols `SchwartzMap.IsAdmissibleSymbol`
together with its continuous multiplier action on `Ψ(E)` and pseudodifferential calculus `P(-i∇)` on
`𝒵(E)` and `P(i∇)` on `𝒵'(E)`.

## Main declarations

* `TemperedDistribution.surjective_toPsi`, `TemperedDistribution.surjective_toLizorkin`,
  `TemperedDistribution.toPsi_eq_zero_iff_dsupport_subset_zero`,
  `TemperedDistribution.toLizorkin_eq_zero_iff_dsupport_fourierPhysCLM_subset_zero`,
  `TemperedDistribution.toLizorkin_eq_iff_dsupport_fourierPhysCLM_sub_subset_zero`,
  `TemperedDistribution.eq_of_toPsi_eq_of_zero_notMem_dsupport`,
  `TemperedDistribution.eq_of_toLizorkin_eq_of_zero_notMem_dsupport_fourierPhysCLM`:
  Hahn–Banach surjectivity, kernel characterization, and canonical frequency representatives.
* `SchwartzMap.IsAdmissibleSymbol`, `SchwartzMap.IsAdmissibleSymbol.measurable`,
  `SchwartzMap.partialDerivMulti`, `SchwartzMap.isAdmissibleSymbol_euclidean_iff`:
  Kurokawa's class of admissible symbols, Borel measurability, and Euclidean multi-index partial
  derivative characterization.
* `SchwartzMap.isAdmissibleSymbol_const`, `SchwartzMap.IsAdmissibleSymbol.add`,
  `SchwartzMap.IsAdmissibleSymbol.neg`, `SchwartzMap.IsAdmissibleSymbol.sub`,
  `SchwartzMap.IsAdmissibleSymbol.smul`, `SchwartzMap.IsAdmissibleSymbol.mul`,
  `SchwartzMap.IsAdmissibleSymbol.pow`, `SchwartzMap.IsAdmissibleSymbol.comp_neg`,
  `SchwartzMap.IsAdmissibleSymbol.congr_compl_zero`,
  `Function.HasTemperateGrowth.isAdmissibleSymbol`,
  `SchwartzMap.isAdmissibleSymbol_logNormSq`, `SchwartzMap.isAdmissibleSymbol_rpow_norm`,
  `TauCeti.IsBernsteinFunction.isAdmissibleSymbol_comp_norm_sq`:
  `ℂ`-algebra closure and canonical logarithmic, homogeneous power, and radial Bernstein symbols.
* `SchwartzMap.admissibleMul_smooth_and_flat`, `SchwartzMap.admissibleMul_uniform_bound`,
  `SchwartzMap.admissibleMulCLM`, `SchwartzMap.admissibleOpNegLizorkinCLM`,
  `TemperedDistribution.admissibleMulPsi`, `TemperedDistribution.admissibleOpLizorkin`,
  `TemperedDistribution.fourierPhysLizorkinEquiv_admissibleOpLizorkin`,
  `TemperedDistribution.admissibleOpLizorkin_eq_logLaplacianLizorkin_of_eqOn`,
  `SchwartzMap.not_isAdmissibleSymbol_exp_norm_sq`:
  Kurokawa's continuity theorem (`[Kur02, Lemma 2.4]`), transpose pseudodifferential calculus on
  `𝒵'(E)`, compatibility with `log(-Δ)`, and negative super-polynomial witness `exp(‖ξ‖²)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### Hahn–Banach surjectivity, kernel characterization, and canonical representatives -/

namespace TemperedDistribution

section QuotientDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hahn–Banach surjectivity of restriction to `Ψ(E)`**: every continuous `ℂ`-linear functional on
`Ψ(E)` extends to a tempered distribution in `𝓢'(E, ℂ)`. -/
theorem surjective_toPsi : Function.Surjective (toPsi (E := E) (F := ℂ)) := by
  intro f
  let _ : PolynormableSpace ℂ 𝓢(E, ℂ) := (schwartz_withSeminorms ℂ E ℂ).toPolynormableSpace
  obtain ⟨g, hg⟩ := StrongDual.exists_extension (SchwartzMap.psiSubmodule E) f
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (.id ℂ) 𝓢(E, ℂ) ℂ g, by ext ψ; exact hg ψ⟩

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- **Kernel characterization for `toPsi`**: a tempered distribution `v : 𝓢'(E, ℂ)` restricts to
`0` on `Ψ(E)` if and only if its distributional support is contained in `{0}`. -/
theorem toPsi_eq_zero_iff_dsupport_subset_zero {v : 𝓢'(E, ℂ)} :
    toPsi v = 0 ↔ Distribution.dsupport v ⊆ {0} := by
  constructor
  · intro hv
    rw [← disjoint_compl_left_iff_subset,
      ← isVanishingOn_iff_disjoint_dsupport v isClosed_singleton.isOpen_compl]
    intro φ hφ
    have hmem : φ ∈ SchwartzMap.psiSubmodule E := SchwartzMap.psiSubmodule_def (E := E) ▸
      SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport (subset_compl_iff_disjoint_right.mp hφ)
    simpa using congrArg (fun f : PsiDistribution E ℂ ↦ f ⟨φ, hmem⟩) hv
  · intro hsupp
    ext ψ
    rw [toPsi_apply, zero_apply]
    exact mem_flatAnnihilator_iff.mp (mem_flatAnnihilator_of_support_subset hsupp) ψ.1
      (SchwartzMap.psiSubmodule_def (E := E) ▸ ψ.2)

/-- **Uniqueness of zero-avoiding tempered representatives on `Ψ(E)`**: if `v₁, v₂ : 𝓢'(E, ℂ)` both
avoid `0` in their distributional support and agree on `Ψ(E)`, then `v₁ = v₂`. -/
theorem eq_of_toPsi_eq_of_zero_notMem_dsupport {v₁ v₂ : 𝓢'(E, ℂ)} (heq : toPsi v₁ = toPsi v₂)
    (h₁ : (0 : E) ∉ Distribution.dsupport v₁) (h₂ : (0 : E) ∉ Distribution.dsupport v₂) :
    v₁ = v₂ := by
  have hsupp : Distribution.dsupport (v₁ - v₂) ⊆ {0} :=
    toPsi_eq_zero_iff_dsupport_subset_zero.mp (by rw [map_sub, heq, sub_self])
  obtain ⟨U₁, hU₁_van, hU₁_open, h0_U₁⟩ := (Distribution.notMem_dsupport_iff 0).mp h₁
  obtain ⟨U₂, hU₂_van, hU₂_open, h0_U₂⟩ := (Distribution.notMem_dsupport_iff 0).mp h₂
  have h0_notMem : (0 : E) ∉ Distribution.dsupport (v₁ - v₂) :=
    (Distribution.notMem_dsupport_iff 0).mpr ⟨U₁ ∩ U₂, fun φ hφ ↦ by
      change v₁ φ - v₂ φ = 0
      rw [hU₁_van φ (hφ.trans inter_subset_left), hU₂_van φ (hφ.trans inter_subset_right),
        sub_self], hU₁_open.inter hU₂_open, ⟨h0_U₁, h0_U₂⟩⟩
  have hempty : Distribution.dsupport (v₁ - v₂) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0_notMem (mem_singleton_iff.mp (hsupp hx) ▸ hx)
  exact sub_eq_zero.mp ((dsupport_eq_empty_iff (v₁ - v₂)).mp hempty)

section Borel

variable [MeasurableSpace E] [BorelSpace E]

/-- **Hahn–Banach surjectivity of restriction to `𝒵(E)`**: every Lizorkin distribution in `𝒵'(E)`
extends to a tempered distribution in `𝓢'(E, ℂ)`. -/
theorem surjective_toLizorkin : Function.Surjective (toLizorkin (E := E) (F := ℂ)) := by
  intro f
  let _ : PolynormableSpace ℂ 𝓢(E, ℂ) := (schwartz_withSeminorms ℂ E ℂ).toPolynormableSpace
  obtain ⟨g, hg⟩ := StrongDual.exists_extension (SchwartzMap.lizorkinSubmodule E) f
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (.id ℂ) 𝓢(E, ℂ) ℂ g, by ext φ; exact hg φ⟩

/-- **Kernel characterization for `toLizorkin`**: a tempered distribution `u : 𝓢'(E, ℂ)` restricts
to `0` in `𝒵'(E)` if and only if `dsupport (fourierPhysCLM E ℂ u) ⊆ {0}`. -/
theorem toLizorkin_eq_zero_iff_dsupport_fourierPhysCLM_subset_zero {u : 𝓢'(E, ℂ)} :
    toLizorkin u = 0 ↔ Distribution.dsupport (fourierPhysCLM E ℂ u) ⊆ {0} := by
  rw [← fourierPhysLizorkinEquiv.injective.eq_iff, map_zero, fourierPhysLizorkinEquiv_toLizorkin,
    toPsi_eq_zero_iff_dsupport_subset_zero]

/-- Two tempered distributions define the same Lizorkin distribution if and only if the physics
Fourier transform of their difference has distributional support contained in `{0}`. -/
theorem toLizorkin_eq_iff_dsupport_fourierPhysCLM_sub_subset_zero {u₁ u₂ : 𝓢'(E, ℂ)} :
    toLizorkin u₁ = toLizorkin u₂ ↔
      Distribution.dsupport (fourierPhysCLM E ℂ (u₁ - u₂)) ⊆ {0} := by
  rw [← sub_eq_zero, ← map_sub, toLizorkin_eq_zero_iff_dsupport_fourierPhysCLM_subset_zero]

/-- **Uniqueness of canonical zero-frequency-avoiding tempered representatives**: if
`u₁, u₂ : 𝓢'(E, ℂ)` satisfy `0 ∉ dsupport (fourierPhysCLM E ℂ u₁)`,
`0 ∉ dsupport (fourierPhysCLM E ℂ u₂)`, and `toLizorkin u₁ = toLizorkin u₂`, then `u₁ = u₂`. -/
theorem eq_of_toLizorkin_eq_of_zero_notMem_dsupport_fourierPhysCLM {u₁ u₂ : 𝓢'(E, ℂ)}
    (heq : toLizorkin u₁ = toLizorkin u₂)
    (h₁ : (0 : E) ∉ Distribution.dsupport (fourierPhysCLM E ℂ u₁))
    (h₂ : (0 : E) ∉ Distribution.dsupport (fourierPhysCLM E ℂ u₂)) : u₁ = u₂ := by
  have hpsi : toPsi (fourierPhysCLM E ℂ u₁) = toPsi (fourierPhysCLM E ℂ u₂) := by
    rw [← fourierPhysLizorkinEquiv_toLizorkin, ← fourierPhysLizorkinEquiv_toLizorkin, heq]
  simpa using congrArg (fourierPhysInvCLM E ℂ) (eq_of_toPsi_eq_of_zero_notMem_dsupport hpsi h₁ h₂)

end Borel
end FiniteDim
end QuotientDuality
end TemperedDistribution

/-! ### Kurokawa's class of admissible symbols and Euclidean partial derivatives -/

namespace SchwartzMap

section AdmissibleSymbolDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Kurokawa's class of admissible symbols** (`[Kur02, Section 2]`): a function `P : E → ℂ` is an
admissible symbol if it is `C^∞` away from `0` and all of its iterated Fréchet derivatives satisfy
polynomial growth for `1 ≤ ‖ξ‖` and inverse-polynomial growth for `0 < ‖ξ‖ < 1`. -/
def IsAdmissibleSymbol (P : E → ℂ) : Prop :=
  ContDiffOn ℝ ∞ P ({0}ᶜ) ∧
    ∀ n : ℕ, ∃ l : ℕ, ∃ C : ℝ, 0 < C ∧
      (∀ ξ : E, 1 ≤ ‖ξ‖ → ‖iteratedFDeriv ℝ n P ξ‖ ≤ C * ‖ξ‖ ^ l) ∧
      (∀ ξ : E, 0 < ‖ξ‖ → ‖ξ‖ < 1 → ‖iteratedFDeriv ℝ n P ξ‖ ≤ C * ‖ξ‖⁻¹ ^ l)

/-- Definitional unfolding of `SchwartzMap.IsAdmissibleSymbol`. -/
theorem isAdmissibleSymbol_def (P : E → ℂ) :
    IsAdmissibleSymbol P =
      (ContDiffOn ℝ ∞ P ({0}ᶜ) ∧
        ∀ n : ℕ, ∃ l : ℕ, ∃ C : ℝ, 0 < C ∧
          (∀ ξ : E, 1 ≤ ‖ξ‖ → ‖iteratedFDeriv ℝ n P ξ‖ ≤ C * ‖ξ‖ ^ l) ∧
          (∀ ξ : E, 0 < ‖ξ‖ → ‖ξ‖ < 1 → ‖iteratedFDeriv ℝ n P ξ‖ ≤ C * ‖ξ‖⁻¹ ^ l)) := rfl

@[simp, grind =]
theorem isAdmissibleSymbol_iff {P : E → ℂ} :
    IsAdmissibleSymbol P ↔
      ContDiffOn ℝ ∞ P ({0}ᶜ) ∧
        ∀ n : ℕ, ∃ l : ℕ, ∃ C : ℝ, 0 < C ∧
          (∀ ξ : E, 1 ≤ ‖ξ‖ → ‖iteratedFDeriv ℝ n P ξ‖ ≤ C * ‖ξ‖ ^ l) ∧
          (∀ ξ : E, 0 < ‖ξ‖ → ‖ξ‖ < 1 → ‖iteratedFDeriv ℝ n P ξ‖ ≤ C * ‖ξ‖⁻¹ ^ l) := Iff.rfl

/-- Every admissible symbol is `C^∞` on `{0}ᶜ`. -/
theorem IsAdmissibleSymbol.contDiffOn {P : E → ℂ} (hP : IsAdmissibleSymbol P) :
    ContDiffOn ℝ ∞ P ({0}ᶜ) := hP.1

/-- Every admissible symbol is Borel measurable on `E`. -/
theorem IsAdmissibleSymbol.measurable [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : E → ℂ} (hP : IsAdmissibleSymbol P) : Measurable P := by
  refine measurable_of_isOpen fun s hs ↦ ?_
  have hsplit : P ⁻¹' s = (({0} : Set E)ᶜ ∩ P ⁻¹' s) ∪ (P ⁻¹' s ∩ {0}) := by
    ext ξ; by_cases hξ : ξ = 0 <;> simp [hξ]
  rw [hsplit]
  refine MeasurableSet.union
    (hP.contDiffOn.continuousOn.isOpen_inter_preimage isClosed_singleton.isOpen_compl hs
      ).measurableSet ?_
  by_cases h0 : (0 : E) ∈ P ⁻¹' s
  · rw [show P ⁻¹' s ∩ {0} = ({0} : Set E) by ext ξ; simp [h0]]
    exact isClosed_singleton.measurableSet
  · rw [show P ⁻¹' s ∩ {0} = (∅ : Set E) by ext ξ; simp [h0]]
    exact MeasurableSet.empty

end AdmissibleSymbolDef

/-! ### Multi-index partial derivative characterization on `EuclideanSpace ℝ (Fin d)` -/

section EuclideanMultiIndex

/-- Multi-index partial derivative `∂_ξ^γ P` on `EuclideanSpace ℝ (Fin d)`, applying directional
Fréchet differentiation along `EuclideanSpace.single j 1` `γ j` times for `j = 0, …, d - 1`. -/
def partialDerivMulti {d : ℕ} (γ : Fin d → ℕ) (P : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  Fin.foldr d (fun j f ↦ (fun g ξ ↦ fderiv ℝ g ξ (EuclideanSpace.single j 1))^[γ j] f) P

/-- Definitional unfolding of `SchwartzMap.partialDerivMulti`. -/
theorem partialDerivMulti_def {d : ℕ} (γ : Fin d → ℕ) (P : EuclideanSpace ℝ (Fin d) → ℂ) :
    partialDerivMulti γ P =
      Fin.foldr d (fun j f ↦ (fun g ξ ↦ fderiv ℝ g ξ (EuclideanSpace.single j 1))^[γ j] f) P := rfl

@[simp, grind =]
theorem partialDerivMulti_zero {d : ℕ} (P : EuclideanSpace ℝ (Fin d) → ℂ) :
    partialDerivMulti 0 P = P := by
  rw [partialDerivMulti_def]
  suffices ∀ (k : ℕ) (f : Fin k → (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ i g, f i g = g) → Fin.foldr k f P = P from this d _ fun _ _ ↦ rfl
  intro k f hf
  induction k with
  | zero => rfl
  | succ k ih => rw [Fin.foldr_succ, ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ), hf 0]

private theorem coordinateDeriv_replicate {d : ℕ} (j : Fin d) (m : ℕ)
    (P : EuclideanSpace ℝ (Fin d) → ℂ) :
    TauCeti.coordinateDeriv (List.replicate m j) P =
      (fun g ξ ↦ fderiv ℝ g ξ (EuclideanSpace.single j 1))^[m] P := by
  induction m with
  | zero => simp [TauCeti.coordinateDeriv_nil]
  | succ m ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply', ← ih]
    exact funext fun ξ ↦ TauCeti.coordinateDeriv_cons j (List.replicate m j) P ξ

private def multiIndexWord {d : ℕ} (γ : Fin d → ℕ) : List (Fin d) :=
  Fin.foldr d (fun j acc ↦ List.replicate (γ j) j ++ acc) []

private theorem foldr_append_coordinateDeriv {d : ℕ} :
    ∀ (k : ℕ) (w : Fin k → List (Fin d)) (P : EuclideanSpace ℝ (Fin d) → ℂ),
      TauCeti.coordinateDeriv (Fin.foldr k (fun i acc ↦ w i ++ acc) []) P =
        Fin.foldr k (fun i f ↦ TauCeti.coordinateDeriv (w i) f) P
  | 0, _, _ => by rw [Fin.foldr_zero, Fin.foldr_zero, TauCeti.coordinateDeriv_nil]
  | k + 1, w, P => by
    rw [Fin.foldr_succ, Fin.foldr_succ, TauCeti.coordinateDeriv_append,
      foldr_append_coordinateDeriv k (fun i ↦ w i.succ) P]

private theorem partialDerivMulti_eq_coordinateDeriv {d : ℕ} (γ : Fin d → ℕ)
    (P : EuclideanSpace ℝ (Fin d) → ℂ) :
    partialDerivMulti γ P = TauCeti.coordinateDeriv (multiIndexWord γ) P := by
  rw [multiIndexWord, foldr_append_coordinateDeriv, partialDerivMulti_def]
  congr 1; funext j f; exact (coordinateDeriv_replicate j (γ j) f).symm

private theorem foldr_eq_list_foldr_finRange {α : Type*} :
    ∀ (k : ℕ) (f : Fin k → α → α) (init : α),
      Fin.foldr k f init = (List.finRange k).foldr f init
  | 0, _, _ => rfl
  | k + 1, f, init => by
    rw [Fin.foldr_succ, List.finRange_succ, List.foldr_cons, List.foldr_map,
      foldr_eq_list_foldr_finRange k (fun i ↦ f i.succ) init]

private theorem count_foldr_replicate {d : ℕ} (γ : Fin d → ℕ) (j : Fin d) :
    ∀ (L : List (Fin d)), L.Nodup →
      (L.foldr (fun i acc ↦ List.replicate (γ i) i ++ acc) []).count j =
        if j ∈ L then γ j else 0
  | [], _ => by simp
  | i :: is, hnd => by
    obtain ⟨hni, hnd_is⟩ := List.nodup_cons.mp hnd
    rw [List.foldr_cons, List.count_append, count_foldr_replicate γ j is hnd_is]
    by_cases hji : j = i
    · subst hji; simp [hni]
    · simp [hji, Ne.symm hji, List.count_replicate]

private theorem count_multiIndexWord {d : ℕ} (γ : Fin d → ℕ) (j : Fin d) :
    (multiIndexWord γ).count j = γ j := by
  rw [multiIndexWord, foldr_eq_list_foldr_finRange,
    count_foldr_replicate γ j (List.finRange d) (List.nodup_finRange d)]
  simp [List.mem_finRange]

private theorem exists_contDiff_eventuallyEq_of_contDiffOn_compl_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : E → ℂ} (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) {ξ : E} (hξ : ξ ≠ 0) :
    ∃ P_loc : E → ℂ, ContDiff ℝ ∞ P_loc ∧ P_loc =ᶠ[𝓝 ξ] P := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let χ : ContDiffBump ξ := ⟨‖ξ‖ / 4, ‖ξ‖ / 2, by linarith, by linarith⟩
  let P_loc : E → ℂ := fun y ↦ χ y • P y
  have hsub : closedBall ξ (‖ξ‖ / 2) ⊆ ({0} : Set E)ᶜ := fun y hy h0 ↦ by
    rw [h0, mem_closedBall, dist_zero_left] at hy; linarith
  refine ⟨P_loc, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · by_cases hy0 : y = 0
    · have hev : P_loc =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds fun hm ↦ hsub hm hy0) fun z hz ↦ by
          have hz' : z ∉ tsupport χ := by rwa [χ.tsupport_eq]
          simp [P_loc, image_eq_zero_of_notMem_tsupport hz']
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact χ.contDiff.contDiffAt.smul
        (hP.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy0))
  · filter_upwards [ball_mem_nhds ξ (by linarith : 0 < ‖ξ‖ / 4)] with y hy
    simp [P_loc, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]

/-- **Euclidean multi-index characterization of admissible symbols**: on `EuclideanSpace ℝ (Fin d)`,
`IsAdmissibleSymbol P` is equivalent to `C^∞` regularity away from `0` together with polynomial and
inverse-polynomial bounds on all multi-index partial derivatives `partialDerivMulti γ P`. -/
theorem isAdmissibleSymbol_euclidean_iff {d : ℕ} {P : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsAdmissibleSymbol P ↔
      ContDiffOn ℝ ∞ P ({0}ᶜ) ∧
        ∀ γ : Fin d → ℕ, ∃ l : ℕ, ∃ C : ℝ, 0 < C ∧
          (∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
            ‖partialDerivMulti γ P ξ‖ ≤ C * ‖ξ‖ ^ l) ∧
          (∀ ξ : EuclideanSpace ℝ (Fin d), 0 < ‖ξ‖ → ‖ξ‖ < 1 →
            ‖partialDerivMulti γ P ξ‖ ≤ C * ‖ξ‖⁻¹ ^ l) := by
  refine ⟨fun ⟨hP_cd, hP_bd⟩ ↦ ⟨hP_cd, fun γ ↦ ?_⟩, fun ⟨hP_cd, hP_bd⟩ ↦ ⟨hP_cd, fun n ↦ ?_⟩⟩
  · let w := multiIndexWord γ
    obtain ⟨l, C, hC, hlarge, hsmall⟩ := hP_bd w.length
    have hle_ifd (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ξ ≠ 0) :
        ‖partialDerivMulti γ P ξ‖ ≤ ‖iteratedFDeriv ℝ w.length P ξ‖ := by
      obtain ⟨P_loc, hPloc_cd, hev⟩ :=
        exists_contDiff_eventuallyEq_of_contDiffOn_compl_zero hP_cd hξ
      rw [partialDerivMulti_eq_coordinateDeriv, ← (hev.coordinateDeriv w).eq_of_nhds,
        ← (hev.iteratedFDeriv ℝ w.length).eq_of_nhds]
      exact TauCeti.norm_coordinateDeriv_le w (hPloc_cd.of_le (mod_cast le_top)) ξ
    exact ⟨l, C, hC,
      fun ξ hξ ↦ (hle_ifd ξ (norm_ne_zero_iff.mp (by linarith))).trans (hlarge ξ hξ),
      fun ξ hξ0 hξ1 ↦ (hle_ifd ξ (norm_ne_zero_iff.mp hξ0.ne')).trans (hsmall ξ hξ0 hξ1)⟩
  · choose lγ Cγ hCγ_pos hlarge hsmall using hP_bd
    let γOf : (Fin n → Fin d) → Fin d → ℕ := fun r j ↦ (List.ofFn r).count j
    let L : ℕ := Finset.univ.sup fun r : Fin n → Fin d ↦ lγ (γOf r)
    let C : ℝ := (∑ r : Fin n → Fin d, Cγ (γOf r)) + 1
    have hC_pos : 0 < C :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun r _ ↦ (hCγ_pos (γOf r)).le) zero_lt_one
    have hle_sum (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ξ ≠ 0) :
        ‖iteratedFDeriv ℝ n P ξ‖ ≤ ∑ r : Fin n → Fin d, ‖partialDerivMulti (γOf r) P ξ‖ := by
      obtain ⟨P_loc, hPloc_cd, hev⟩ :=
        exists_contDiff_eventuallyEq_of_contDiffOn_compl_zero hP_cd hξ
      rw [← (hev.iteratedFDeriv ℝ n).eq_of_nhds]
      refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hPloc_cd.of_le (mod_cast le_top)) ξ).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      have hperm : (List.ofFn r).Perm (multiIndexWord (γOf r)) :=
        List.perm_iff_count.mpr fun j ↦ (count_multiIndexWord (γOf r) j).symm
      rw [TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
        (hperm.map (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ))).iteratedFDerivAlong_eq
          hPloc_cd (by simp),
        ← TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
        (hev.coordinateDeriv (multiIndexWord (γOf r))).eq_of_nhds,
        ← partialDerivMulti_eq_coordinateDeriv]
    refine ⟨L, C, hC_pos, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
    · refine (hle_sum ξ (norm_ne_zero_iff.mp (by linarith))).trans ?_
      refine (Finset.sum_le_sum fun r _ ↦ (hlarge (γOf r) ξ hξ).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hξ (Finset.le_sup (f := fun s ↦ lγ (γOf s)) (Finset.mem_univ r)))
          (hCγ_pos _).le)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine (hle_sum ξ (norm_ne_zero_iff.mp hξ0.ne')).trans ?_
      have hinv1 : 1 ≤ ‖ξ‖⁻¹ := (one_le_inv₀ hξ0).mpr hξ1.le
      refine (Finset.sum_le_sum fun r _ ↦ (hsmall (γOf r) ξ hξ0 hξ1).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hinv1 (Finset.le_sup (f := fun s ↦ lγ (γOf s)) (Finset.mem_univ r)))
          (hCγ_pos _).le)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end EuclideanMultiIndex

/-! ### Algebraic closure and canonical admissible symbols -/

section AlgebraClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every constant function `ξ ↦ c` is an admissible symbol. -/
theorem isAdmissibleSymbol_const (c : ℂ) : IsAdmissibleSymbol (fun _ : E ↦ c) := by
  refine ⟨contDiffOn_const, fun n ↦ ⟨0, ‖c‖ + 1, by positivity, fun ξ _ ↦ ?_, fun ξ _ _ ↦ ?_⟩⟩ <;>
  · cases n with
    | zero => rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]; linarith
    | succ m =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]; positivity

/-- Admissibility depends only on values away from `0`: if `P` is admissible and
`Set.EqOn P Q ({0}ᶜ)`, then `Q` is admissible. -/
theorem IsAdmissibleSymbol.congr_compl_zero {P Q : E → ℂ} (hP : IsAdmissibleSymbol P)
    (hPQ : Set.EqOn P Q ({0}ᶜ)) : IsAdmissibleSymbol Q := by
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  refine ⟨hP.contDiffOn.congr hPQ.symm, fun n ↦ ?_⟩
  obtain ⟨l, C, hC, hlarge, hsmall⟩ := hP.2 n
  have heq_ifd (ξ : E) (hξ : ξ ≠ 0) : iteratedFDeriv ℝ n Q ξ = iteratedFDeriv ℝ n P ξ :=
    ((hPQ.symm.eventuallyEq_of_mem (hU.mem_nhds hξ)).iteratedFDeriv ℝ n).eq_of_nhds
  exact ⟨l, C, hC,
    fun ξ hξ ↦ by rw [heq_ifd ξ (norm_ne_zero_iff.mp (by linarith))]; exact hlarge ξ hξ,
    fun ξ hξ0 hξ1 ↦ by rw [heq_ifd ξ (norm_ne_zero_iff.mp hξ0.ne')]; exact hsmall ξ hξ0 hξ1⟩

/-- Admissible symbols are closed under addition. -/
theorem IsAdmissibleSymbol.add {P Q : E → ℂ} (hP : IsAdmissibleSymbol P)
    (hQ : IsAdmissibleSymbol Q) : IsAdmissibleSymbol (P + Q) := by
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  refine ⟨hP.contDiffOn.add hQ.contDiffOn, fun n ↦ ?_⟩
  obtain ⟨l₁, C₁, hC₁, hl₁, hs₁⟩ := hP.2 n
  obtain ⟨l₂, C₂, hC₂, hl₂, hs₂⟩ := hQ.2 n
  have hnorm_add (ξ : E) (hne : ξ ≠ 0) :
      ‖iteratedFDeriv ℝ n (P + Q) ξ‖ ≤ ‖iteratedFDeriv ℝ n P ξ‖ + ‖iteratedFDeriv ℝ n Q ξ‖ := by
    rw [iteratedFDeriv_add_apply
      ((hP.contDiffOn.contDiffAt (hU.mem_nhds hne)).of_le (mod_cast le_top))
      ((hQ.contDiffOn.contDiffAt (hU.mem_nhds hne)).of_le (mod_cast le_top))]
    exact norm_add_le _ _
  refine ⟨max l₁ l₂, C₁ + C₂, add_pos hC₁ hC₂, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
  · refine (hnorm_add ξ (norm_ne_zero_iff.mp (by linarith))).trans ?_
    exact (add_le_add
      ((hl₁ ξ hξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hξ (le_max_left ..)) hC₁.le))
      ((hl₂ ξ hξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hξ (le_max_right ..)) hC₂.le))
        ).trans_eq (by ring)
  · have hinv1 : 1 ≤ ‖ξ‖⁻¹ := (one_le_inv₀ hξ0).mpr hξ1.le
    refine (hnorm_add ξ (norm_ne_zero_iff.mp hξ0.ne')).trans ?_
    exact (add_le_add
      ((hs₁ ξ hξ0 hξ1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hinv1 (le_max_left ..)) hC₁.le))
      ((hs₂ ξ hξ0 hξ1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hinv1 (le_max_right ..)) hC₂.le))).trans_eq (by ring)

/-- Admissible symbols are closed under `ℂ`-scalar multiplication. -/
theorem IsAdmissibleSymbol.smul {P : E → ℂ} (hP : IsAdmissibleSymbol P) (c : ℂ) :
    IsAdmissibleSymbol (c • P) := by
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  refine ⟨hP.contDiffOn.const_smul c, fun n ↦ ?_⟩
  obtain ⟨l, C, hC, hlarge, hsmall⟩ := hP.2 n
  have hnorm_smul (ξ : E) (hne : ξ ≠ 0) :
      ‖iteratedFDeriv ℝ n (c • P) ξ‖ = ‖c‖ * ‖iteratedFDeriv ℝ n P ξ‖ := by
    change ‖iteratedFDeriv ℝ n (fun y ↦ c • P y) ξ‖ = _
    rw [iteratedFDeriv_const_smul_apply'
      ((hP.contDiffOn.contDiffAt (hU.mem_nhds hne)).of_le (mod_cast le_top)), norm_smul]
  refine ⟨l, (‖c‖ + 1) * C, by positivity, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
  · rw [hnorm_smul ξ (norm_ne_zero_iff.mp (by linarith))]
    exact (mul_le_mul (by linarith : ‖c‖ ≤ ‖c‖ + 1) (hlarge ξ hξ) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · rw [hnorm_smul ξ (norm_ne_zero_iff.mp hξ0.ne')]
    exact (mul_le_mul (by linarith : ‖c‖ ≤ ‖c‖ + 1) (hsmall ξ hξ0 hξ1) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)

/-- Admissible symbols are closed under negation. -/
theorem IsAdmissibleSymbol.neg {P : E → ℂ} (hP : IsAdmissibleSymbol P) :
    IsAdmissibleSymbol (-P) := by simpa using hP.smul (-1 : ℂ)

/-- Admissible symbols are closed under subtraction. -/
theorem IsAdmissibleSymbol.sub {P Q : E → ℂ} (hP : IsAdmissibleSymbol P)
    (hQ : IsAdmissibleSymbol Q) : IsAdmissibleSymbol (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

/-- Admissible symbols are closed under pointwise multiplication. -/
theorem IsAdmissibleSymbol.mul {P Q : E → ℂ} (hP : IsAdmissibleSymbol P)
    (hQ : IsAdmissibleSymbol Q) : IsAdmissibleSymbol (P * Q) := by
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  refine ⟨hP.contDiffOn.mul hQ.contDiffOn, fun n ↦ ?_⟩
  choose lP CP hCP hlP hsP using hP.2
  choose lQ CQ hCQ hlQ hsQ using hQ.2
  let L : ℕ := (Finset.range (n + 1)).sup fun i ↦ lP i + lQ (n - i)
  let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CP i * CQ (n - i)
  have hC_pos : 0 < C + 1 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCP i).le)
      (hCQ (n - i)).le) zero_lt_one
  have hle_leibniz (ξ : E) (hne : ξ ≠ 0) :
      ‖iteratedFDeriv ℝ n (P * Q) ξ‖ ≤
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i P ξ‖ * ‖iteratedFDeriv ℝ (n - i) Q ξ‖ := by
    have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := n)
      hP.contDiffOn hQ.contDiffOn hU.uniqueDiffOn hne (mod_cast le_top)
    change ‖iteratedFDerivWithin ℝ n (P * Q) ({0} : Set E)ᶜ ξ‖ ≤ _ at hle
    rw [iteratedFDerivWithin_of_isOpen n hU hne] at hle
    refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [iteratedFDerivWithin_of_isOpen i hU hne, iteratedFDerivWithin_of_isOpen (n - i) hU hne]
  refine ⟨L, C + 1, hC_pos, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
  · refine (hle_leibniz ξ (norm_ne_zero_iff.mp (by linarith))).trans ?_
    refine (Finset.sum_le_sum (g := fun i ↦ (n.choose i : ℝ) * CP i * CQ (n - i) * ‖ξ‖ ^ L)
      fun i hi ↦ ?_).trans ?_
    · have hCPi : 0 ≤ CP i := (hCP i).le
      have hCQi : 0 ≤ CQ (n - i) := (hCQ (n - i)).le
      have hpow : ‖ξ‖ ^ (lP i + lQ (n - i)) ≤ ‖ξ‖ ^ L :=
        pow_le_pow_right₀ hξ (Finset.le_sup (f := fun i ↦ lP i + lQ (n - i)) hi)
      exact ((mul_le_mul (mul_le_mul_of_nonneg_left (hlP i ξ hξ) (Nat.cast_nonneg _))
        (hlQ (n - i) ξ hξ) (norm_nonneg _) (by positivity)).trans_eq
        (by rw [pow_add]; ring)).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (hle_leibniz ξ (norm_ne_zero_iff.mp hξ0.ne')).trans ?_
    have hinv1 : 1 ≤ ‖ξ‖⁻¹ := (one_le_inv₀ hξ0).mpr hξ1.le
    refine (Finset.sum_le_sum (g := fun i ↦ (n.choose i : ℝ) * CP i * CQ (n - i) * ‖ξ‖⁻¹ ^ L)
      fun i hi ↦ ?_).trans ?_
    · have hCPi : 0 ≤ CP i := (hCP i).le
      have hCQi : 0 ≤ CQ (n - i) := (hCQ (n - i)).le
      have hpow : ‖ξ‖⁻¹ ^ (lP i + lQ (n - i)) ≤ ‖ξ‖⁻¹ ^ L :=
        pow_le_pow_right₀ hinv1 (Finset.le_sup (f := fun i ↦ lP i + lQ (n - i)) hi)
      exact ((mul_le_mul (mul_le_mul_of_nonneg_left (hsP i ξ hξ0 hξ1) (Nat.cast_nonneg _))
        (hsQ (n - i) ξ hξ0 hξ1) (norm_nonneg _) (by positivity)).trans_eq
        (by rw [pow_add]; ring)).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Admissible symbols are closed under natural powers `P ^ m`. -/
theorem IsAdmissibleSymbol.pow {P : E → ℂ} (hP : IsAdmissibleSymbol P) (m : ℕ) :
    IsAdmissibleSymbol (P ^ m) := by
  induction m with
  | zero => rw [pow_zero, Pi.one_def]; exact isAdmissibleSymbol_const 1
  | succ m ih => rw [pow_succ]; exact ih.mul hP

/-- Admissible symbols are closed under reflection `ξ ↦ P (-ξ)`. -/
theorem IsAdmissibleSymbol.comp_neg {P : E → ℂ} (hP : IsAdmissibleSymbol P) :
    IsAdmissibleSymbol (fun ξ : E ↦ P (-ξ)) := by
  let negLIE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  refine ⟨hP.contDiffOn.comp contDiff_neg.contDiffOn (fun _ hξ ↦ neg_ne_zero.mpr hξ), fun n ↦ ?_⟩
  obtain ⟨l, C, hC, hlarge, hsmall⟩ := hP.2 n
  have hnorm_eq (ξ : E) :
      ‖iteratedFDeriv ℝ n (fun y : E ↦ P (-y)) ξ‖ = ‖iteratedFDeriv ℝ n P (-ξ)‖ :=
    negLIE.norm_iteratedFDeriv_comp_right P ξ n
  refine ⟨l, C, hC, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
  · rw [hnorm_eq]; simpa [norm_neg] using hlarge (-ξ) (by simpa [norm_neg] using hξ)
  · rw [hnorm_eq]; simpa [norm_neg] using hsmall (-ξ) (by simpa [norm_neg] using hξ0)
      (by simpa [norm_neg] using hξ1)

/-- Every function `P : E → ℂ` of temperate growth is an admissible symbol. -/
theorem _root_.Function.HasTemperateGrowth.isAdmissibleSymbol {P : E → ℂ}
    (hP : P.HasTemperateGrowth) : IsAdmissibleSymbol P := by
  refine ⟨hP.1.contDiffOn, fun n ↦ ?_⟩
  obtain ⟨k, C, hC0, hC⟩ := hP.norm_iteratedFDeriv_le_uniform n
  refine ⟨k, (C + 1) * 2 ^ k, by positivity, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
  · exact ((hC n le_rfl ξ).trans (mul_le_mul (by linarith : C ≤ C + 1)
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖) k) (by positivity)
      (by positivity))).trans_eq (by rw [mul_pow]; ring)
  · have hinv : 1 ≤ ‖ξ‖⁻¹ ^ k := one_le_pow₀ ((one_le_inv₀ hξ0).mpr hξ1.le)
    calc ‖iteratedFDeriv ℝ n P ξ‖ ≤ C * (1 + ‖ξ‖) ^ k := hC n le_rfl ξ
      _ ≤ (C + 1) * 2 ^ k := mul_le_mul (by linarith : C ≤ C + 1)
          (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ξ‖ ≤ 2) k) (by positivity)
          (by positivity)
      _ = (C + 1) * 2 ^ k * 1 := (mul_one _).symm
      _ ≤ (C + 1) * 2 ^ k * ‖ξ‖⁻¹ ^ k := mul_le_mul_of_nonneg_left hinv (by positivity)

end AlgebraClosure

/-! ### Logarithmic, real-power, and radial Bernstein admissible symbols -/

section CanonicalExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For every `σ : ℝ`, the homogeneous real power `ξ ↦ (‖ξ‖ ^ σ : ℂ)` is an admissible symbol. -/
theorem isAdmissibleSymbol_rpow_norm (σ : ℝ) :
    IsAdmissibleSymbol (fun ξ : E ↦ ((‖ξ‖ ^ σ : ℝ) : ℂ)) := by
  let f : E → ℂ := fun ξ ↦ ((‖ξ‖ ^ σ : ℝ) : ℂ)
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  have heq_on : Set.EqOn f (fun ξ : E ↦ (((‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) ({0}ᶜ) := fun ξ _ ↦ by
    dsimp only [f]; rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]; congr 2; ring
  have hcd0 : ContDiffOn ℝ ∞ (fun ξ : E ↦ (((‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) ({0}ᶜ) := fun ξ hξ ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((Real.contDiffAt_rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))).comp ξ
        (contDiff_norm_sq ℝ).contDiffAt)).contDiffWithinAt
  have hcd : ContDiffOn ℝ ∞ f ({0}ᶜ) := hcd0.congr heq_on
  have hhom (t : ℝ) (ht : 0 < t) (ξ : E) : f (t • ξ) = t ^ σ • f ξ := by
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg ξ),
      Complex.ofReal_mul, Complex.real_smul]
  refine ⟨hcd, fun n ↦ ?_⟩
  have hcontOn : ContinuousOn (fun u : E ↦ ‖iteratedFDeriv ℝ n f u‖) ({0}ᶜ) :=
    ((hcd.continuousOn_iteratedFDerivWithin (m := n) (mod_cast le_top) hU.uniqueDiffOn).norm).congr
      fun u hu ↦ by dsimp only; rw [iteratedFDerivWithin_of_isOpen n hU hu]
  have hsph : Metric.sphere (0 : E) 1 ⊆ ({0} : Set E)ᶜ := fun u hu h0 ↦ by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu; exact zero_ne_one hu
  obtain ⟨M, hM⟩ :=
    ((isCompact_sphere (0 : E) 1).image_of_continuousOn (hcontOn.mono hsph)).bddAbove
  let C : ℝ := max 0 M + 1
  have hC_pos : 0 < C := by positivity
  let l : ℕ := Nat.ceil |σ - n|
  have hl_ge : |σ - n| ≤ (l : ℝ) := Nat.le_ceil _
  have hbound_ne (ξ : E) (hξ : 0 < ‖ξ‖) : ‖iteratedFDeriv ℝ n f ξ‖ ≤ C * ‖ξ‖ ^ (σ - n) := by
    let u : E := ‖ξ‖⁻¹ • ξ
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ.le), inv_mul_cancel₀ hξ.ne']
    have hMu : ‖iteratedFDeriv ℝ n f u‖ ≤ C :=
      ((hM ⟨u, by simpa [mem_sphere_zero_iff_norm] using hu_norm, rfl⟩).trans
        (le_max_right 0 M)).trans (by linarith)
    calc ‖iteratedFDeriv ℝ n f ξ‖
        = ‖iteratedFDeriv ℝ n f (‖ξ‖ • u)‖ := by rw [smul_inv_smul₀ hξ.ne' ξ]
      _ = ‖ξ‖ ^ (σ - n) * ‖iteratedFDeriv ℝ n f u‖ :=
          TauCeti.norm_iteratedFDeriv_smul_of_homogeneous hhom hξ
      _ ≤ C * ‖ξ‖ ^ (σ - n) := (mul_le_mul_of_nonneg_left hMu (Real.rpow_nonneg hξ.le _)).trans_eq
          (mul_comm _ _)
  refine ⟨l, C, hC_pos, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
  · refine (hbound_ne ξ (by linarith)).trans ?_
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hξ ((le_abs_self _).trans hl_ge)) hC_pos.le
  · refine (hbound_ne ξ hξ0).trans ?_
    have hrpow : ‖ξ‖ ^ (σ - n) ≤ ‖ξ‖ ^ (-(l : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1.le (by linarith [neg_abs_le (σ - n)])
    exact (mul_le_mul_of_nonneg_left hrpow hC_pos.le).trans_eq
      (by rw [Real.rpow_neg hξ0.le, Real.rpow_natCast, inv_pow])

/-- The logarithmic symbol `ξ ↦ (Real.log (‖ξ‖ ^ 2) : ℂ)` is an admissible symbol. -/
theorem isAdmissibleSymbol_logNormSq :
    IsAdmissibleSymbol (fun ξ : E ↦ ((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
  let f : E → ℂ := fun ξ ↦ ((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ)
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ f ({0}ᶜ) := fun x hx ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((Real.contDiffAt_log.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
        (contDiff_norm_sq ℝ).contDiffAt)).contDiffWithinAt
  refine ⟨hcd, fun n ↦ ?_⟩
  cases n with
  | zero =>
    refine ⟨2, 1, zero_lt_one, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
    · have hsq_pos : 0 < ‖ξ‖ ^ 2 := by positivity
      rw [norm_iteratedFDeriv_zero, one_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (one_le_pow₀ hξ))]
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    · have hsq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hξ0
      rw [norm_iteratedFDeriv_zero, one_mul]
      have hneg : Real.log (‖ξ‖ ^ 2) < 0 := Real.log_neg hsq_pos (by nlinarith)
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
      rw [← inv_pow] at hle
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← Real.log_inv, ← inv_pow]
      linarith
  | succ j =>
    have hcontOn : ContinuousOn (fun u : E ↦ ‖iteratedFDeriv ℝ (j + 1) f u‖) ({0}ᶜ) :=
      ((hcd.continuousOn_iteratedFDerivWithin (m := j + 1) (mod_cast le_top)
        hU.uniqueDiffOn).norm).congr fun u hu ↦ by
        dsimp only; rw [iteratedFDerivWithin_of_isOpen (j + 1) hU hu]
    have hsph : Metric.sphere (0 : E) 1 ⊆ ({0} : Set E)ᶜ := fun u hu h0 ↦ by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu; exact zero_ne_one hu
    obtain ⟨M, hM⟩ :=
      ((isCompact_sphere (0 : E) 1).image_of_continuousOn (hcontOn.mono hsph)).bddAbove
    let C : ℝ := max 0 M + 1
    have hC_pos : 0 < C := by positivity
    have hscale (ξ : E) (hξ : 0 < ‖ξ‖) :
        ‖iteratedFDeriv ℝ (j + 1) f ξ‖ ≤ C * ‖ξ‖⁻¹ ^ (j + 1) := by
      have hne : ξ ≠ 0 := norm_ne_zero_iff.mp hξ.ne'
      have hev : (fun y : E ↦ f (‖ξ‖⁻¹ • y)) =ᶠ[𝓝 ξ]
          (fun _ : E ↦ ((Real.log (‖ξ‖⁻¹ ^ 2) : ℝ) : ℂ)) + f := by
        filter_upwards [hU.mem_nhds hne] with y hy
        simp only [f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ.le), mul_pow, Pi.add_apply,
          ← Complex.ofReal_add]
        congr 1
        exact Real.log_mul (pow_ne_zero 2 (inv_ne_zero hξ.ne'))
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
      have hifd_eq : iteratedFDeriv ℝ (j + 1) (fun y : E ↦ f (‖ξ‖⁻¹ • y)) ξ =
          iteratedFDeriv ℝ (j + 1) f ξ := by
        rw [(hev.iteratedFDeriv ℝ (j + 1)).eq_of_nhds,
          iteratedFDeriv_add_apply contDiffAt_const
            ((hcd.contDiffAt (hU.mem_nhds hne)).of_le (mod_cast le_top)),
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, zero_add]
      have hgξ : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ.le),
          inv_mul_cancel₀ hξ.ne']
      have hMg : ‖iteratedFDeriv ℝ (j + 1) f (‖ξ‖⁻¹ • ξ)‖ ≤ C :=
        ((hM ⟨‖ξ‖⁻¹ • ξ, hgξ, rfl⟩).trans (le_max_right 0 M)).trans (by linarith)
      rw [← hifd_eq, TauCeti.norm_iteratedFDeriv_comp_const_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hξ.le), mul_comm]
      exact mul_le_mul_of_nonneg_right hMg (by positivity)
    refine ⟨j + 1, C, hC_pos, fun ξ hξ ↦ ?_, fun ξ hξ0 _ ↦ hscale ξ hξ0⟩
    exact (hscale ξ (by linarith)).trans (mul_le_mul_of_nonneg_left
      ((pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hξ)).trans (one_le_pow₀ hξ)) hC_pos.le)

end CanonicalExamples

end SchwartzMap

/-! ### Radial Bernstein symbols -/

section BernsteinAdmissible

private theorem contDiffOn_iteratedDeriv_Ioi {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ∀ m : ℕ, ContDiffOn ℝ ∞ (iteratedDeriv m g) (Ioi 0)
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiffOn_iteratedDeriv_Ioi hg m).deriv_of_isOpen isOpen_Ioi (by simp)

private theorem abs_iteratedDeriv_completelyMonotoneOnIoi_bound {g : ℝ → ℝ}
    (hg : TauCeti.IsCompletelyMonotoneOnIoi g) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (hg0 : ∀ t : ℝ, 0 < t → |g t| ≤ A₀ * (1 + t⁻¹)) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → |iteratedDeriv k g t| ≤ A * (1 + t⁻¹ ^ (k + 1)) := by
  have hφ_cd (m : ℕ) : ContDiffOn ℝ ∞ (fun s : ℝ ↦ (-1 : ℝ) ^ m * iteratedDeriv m g s) (Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_iteratedDeriv_Ioi hg.contDiffOn m)
  have hφ_deriv (m : ℕ) {s : ℝ} (hs : 0 < s) :
      deriv (fun u : ℝ ↦ (-1 : ℝ) ^ m * iteratedDeriv m g u) s =
        -((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g s) := by
    rw [deriv_const_mul _ (((contDiffOn_iteratedDeriv_Ioi hg.contDiffOn m).differentiableOn
      (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hs)), ← iteratedDeriv_succ, pow_succ]
    ring
  have hφ_anti (m : ℕ) : AntitoneOn (fun s : ℝ ↦ (-1 : ℝ) ^ m * iteratedDeriv m g s) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hφ_cd m).continuousOn
      (by simpa [interior_Ioi] using (hφ_cd m).differentiableOn (by simp)) fun s hs ↦ ?_
    rw [interior_Ioi] at hs
    rw [hφ_deriv m hs, Left.neg_nonpos_iff]
    exact hg.neg_one_pow_mul_iteratedDeriv_nonneg (m + 1) hs
  have hφ_abs (m : ℕ) {s : ℝ} (hs : 0 < s) :
      |iteratedDeriv m g s| = (-1 : ℝ) ^ m * iteratedDeriv m g s := by
    have habs : |(-1 : ℝ) ^ m * iteratedDeriv m g s| = |iteratedDeriv m g s| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs, abs_of_nonneg (hg.neg_one_pow_mul_iteratedDeriv_nonneg m hs)]
  induction k with
  | zero => exact ⟨A₀, hA₀, fun t ht ↦ by simpa [iteratedDeriv_zero, pow_one] using hg0 t ht⟩
  | succ k ih =>
    obtain ⟨Ak, hAk, hIk⟩ := ih
    refine ⟨4 * 2 ^ (k + 1) * Ak, by positivity, fun t ht ↦ ?_⟩
    have ht2 : 0 < t / 2 := by linarith
    let φk : ℝ → ℝ := fun s ↦ (-1 : ℝ) ^ k * iteratedDeriv k g s
    let φk1 : ℝ → ℝ := fun s ↦ (-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) g s
    have hsub : Icc (t / 2) t ⊆ Ioi 0 := fun s hs ↦ lt_of_lt_of_le ht2 hs.1
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φk (by linarith : t / 2 < t)
      ((hφ_cd k).continuousOn.mono hsub)
      (((hφ_cd k).differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans hsub))
    rw [hφ_deriv k (lt_trans ht2 hc_mem.1), show t - t / 2 = t / 2 by ring] at hc_eq
    have hstep1 : φk1 t ≤ φk1 c := hφ_anti (k + 1) (lt_trans ht2 hc_mem.1) ht hc_mem.2.le
    have hφkt_nn : 0 ≤ φk t := hg.neg_one_pow_mul_iteratedDeriv_nonneg k ht
    have hdiv : φk1 c * (t / 2) = φk (t / 2) - φk t := by
      have := congrArg (fun z ↦ -z * (t / 2)) hc_eq
      field_simp [ht2.ne'] at this; linarith
    have hle_prod : φk1 t * (t / 2) ≤ φk (t / 2) :=
      (mul_le_mul_of_nonneg_right hstep1 ht2.le).trans (by linarith)
    have hmvt : φk1 t ≤ 2 * t⁻¹ * φk (t / 2) := calc
      φk1 t = φk1 t * (t / 2) * (2 * t⁻¹) := by field_simp [ht.ne']
      _ ≤ 2 * t⁻¹ * φk (t / 2) := (mul_le_mul_of_nonneg_right hle_prod (by positivity)).trans_eq
          (mul_comm _ _)
    have hIk_half : φk (t / 2) ≤ Ak * 2 ^ (k + 1) * (1 + t⁻¹ ^ (k + 1)) := by
      change (-1 : ℝ) ^ k * iteratedDeriv k g (t / 2) ≤ _
      rw [← hφ_abs k ht2]
      refine (hIk (t / 2) ht2).trans ?_
      rw [inv_div, div_eq_mul_inv, mul_pow]
      have h1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      nlinarith [pow_nonneg (inv_nonneg.mpr ht.le) (k + 1)]
    have hinv_alg : t⁻¹ + t⁻¹ ^ (k + 2) ≤ 2 * (1 + t⁻¹ ^ (k + 2)) := by
      by_cases hs1 : t⁻¹ ≤ 1
      · linarith [pow_nonneg (inv_nonneg.mpr ht.le) (k + 2)]
      · have hpow : t⁻¹ ^ 1 ≤ t⁻¹ ^ (k + 2) := pow_le_pow_right₀ (le_of_not_ge hs1) (by omega)
        rw [pow_one] at hpow; linarith
    rw [hφ_abs (k + 1) ht]
    calc φk1 t ≤ 2 * t⁻¹ * (Ak * 2 ^ (k + 1) * (1 + t⁻¹ ^ (k + 1))) :=
          hmvt.trans (mul_le_mul_of_nonneg_left hIk_half (by positivity))
      _ = 2 * 2 ^ (k + 1) * Ak * (t⁻¹ + t⁻¹ ^ (k + 2)) := by rw [pow_succ']; ring
      _ ≤ 4 * 2 ^ (k + 1) * Ak * (1 + t⁻¹ ^ (k + 2)) :=
          (mul_le_mul_of_nonneg_left hinv_alg (by positivity)).trans_eq (by ring)

/-- **Radial Bernstein symbols are admissible**: for any Bernstein function `f : ℝ → ℝ` and any real
inner product space `E`, the radial symbol `ξ ↦ (f (‖ξ‖ ^ 2) : ℂ)` belongs to
`SchwartzMap.IsAdmissibleSymbol`. -/
theorem _root_.TauCeti.IsBernsteinFunction.isAdmissibleSymbol_comp_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) :
    SchwartzMap.IsAdmissibleSymbol (fun ξ : E ↦ ((f (‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
  have hf1_nn : 0 ≤ f 1 := hf.nonneg zero_le_one
  have hf0_bound {t : ℝ} (ht : 0 < t) : |f t| ≤ (f 1 + 1) * (t + 1) := by
    rw [abs_of_nonneg (hf.nonneg ht.le)]
    by_cases ht1 : 1 ≤ t
    · have hlin := hf.apply_le_div_mul_apply one_pos ht1; rw [div_one] at hlin; nlinarith
    · nlinarith [hf.monotoneOn (mem_Ici.mpr ht.le) (mem_Ici.mpr zero_le_one) (le_of_not_ge ht1)]
  have hg := hf.deriv_isCompletelyMonotoneOnIoi
  have hg0_bound (t : ℝ) (ht : 0 < t) : |deriv f t| ≤ (f 1 + 1) * (1 + t⁻¹) := by
    rw [abs_of_nonneg (hf.deriv_nonneg ht)]
    have hg_anti : AntitoneOn (deriv f) (Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0) hg.contDiffOn.continuousOn
        (by simpa [interior_Ioi] using hg.contDiffOn.differentiableOn (by simp)) fun x hx ↦
          hg.deriv_nonpos (by rwa [interior_Ioi] at hx)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f ht
      (hf.continuousOn.mono Icc_subset_Ici_self) (hf.differentiableOn.mono fun _ hx ↦ hx.1)
    have hle1 : deriv f t ≤ (f t - f 0) / t := by
      simpa [hc_eq, sub_zero] using hg_anti hc_mem.1 ht hc_mem.2.le
    have hf_le : f t ≤ (f 1 + 1) * (t + 1) := by
      simpa [abs_of_nonneg (hf.nonneg ht.le)] using hf0_bound ht
    calc deriv f t ≤ f t / t := hle1.trans (div_le_div_of_nonneg_right
          (by linarith [hf.nonneg le_rfl]) ht.le)
      _ ≤ (f 1 + 1) * (t + 1) / t := div_le_div_of_nonneg_right hf_le ht.le
      _ = (f 1 + 1) * (1 + t⁻¹) := by field_simp [ht.ne']
  have hf_deriv_bound (j : ℕ) :
      ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t → |iteratedDeriv j f t| ≤ B * (t + 1 + t⁻¹ ^ j) := by
    cases j with
    | zero =>
      refine ⟨f 1 + 1, by linarith, fun t ht ↦ ?_⟩
      rw [iteratedDeriv_zero, pow_zero]
      exact (hf0_bound ht).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    | succ k =>
      obtain ⟨A, hA, hAk⟩ := abs_iteratedDeriv_completelyMonotoneOnIoi_bound hg (by linarith)
        hg0_bound k
      exact ⟨A, hA, fun t ht ↦ by
        rw [iteratedDeriv_succ']
        exact (hAk t ht).trans (mul_le_mul_of_nonneg_left (by linarith) hA.le)⟩
  choose Bf hBf_pos hBf using hf_deriv_bound
  let gC : ℝ → ℂ := Complex.ofRealCLM ∘ f
  let q : E → ℝ := fun ξ ↦ ‖ξ‖ ^ 2
  have hmaps : MapsTo q ({0}ᶜ) (Ioi 0) := fun ξ hξ ↦ sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hcd : ContDiffOn ℝ ∞ (gC ∘ q) ({0}ᶜ) :=
    (Complex.ofRealCLM.contDiff.contDiffOn.comp hf.contDiffOn (mapsTo_univ _ _)).comp
      (contDiff_norm_sq ℝ).contDiffOn hmaps
  refine ⟨hcd, fun n ↦ ?_⟩
  have hq_tg : q.HasTemperateGrowth := by fun_prop
  obtain ⟨kq, Cq, hCq0, hCq⟩ := hq_tg.norm_iteratedFDeriv_le_uniform n
  let S_part : ℝ := ∑ c : OrderedFinpartition n, Bf c.length
  have hSp_nn : 0 ≤ S_part := Finset.sum_nonneg fun c _ ↦ (hBf_pos c.length).le
  let C_tot : ℝ := ((Cq + 1) * 2 ^ kq) ^ n * (3 * S_part + 1)
  have hCtot_pos : 0 < C_tot := by positivity
  let L : ℕ := max (n * kq + 2) (2 * n)
  have hgC_bound (j : ℕ) {t : ℝ} (ht : 0 < t) :
      ‖iteratedFDeriv ℝ j gC t‖ ≤ Bf j * (t + 1 + t⁻¹ ^ j) := by
    have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
      (hf.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)) (mod_cast le_top)]
    refine ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans ?_
    rw [one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hBf j t ht
  have hcomp_le (ξ : E) (hξ : ξ ≠ 0) :
      ‖iteratedFDeriv ℝ n (gC ∘ q) ξ‖ ≤
        ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n *
          ∑ c : OrderedFinpartition n, Bf c.length *
            (‖ξ‖ ^ 2 + 1 + (‖ξ‖ ^ 2)⁻¹ ^ c.length) := by
    have ht : 0 < q ξ := hmaps hξ
    have hgC_at : ContDiffAt ℝ n gC (q ξ) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (q ξ)
        (hf.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht))).of_le (mod_cast le_top)
    have hq_at : ContDiffAt ℝ n q ξ := ((contDiff_norm_sq ℝ).of_le (mod_cast le_top)).contDiffAt
    let Bξ : ℝ := (Cq + 1) * (1 + ‖ξ‖) ^ kq
    have h1B : 1 ≤ Bξ := calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Bξ := mul_le_mul (by linarith) (one_le_pow₀ (by linarith [norm_nonneg ξ])) zero_le_one
          (by positivity)
    have hfaa := hgC_at.norm_iteratedFDeriv_comp_le_sum hq_at (B := Bξ) fun k _ hk ↦
      (hCq k hk ξ).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [max_eq_right h1B] at hfaa
    exact hfaa.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun c _ ↦ hgC_bound c.length ht) (by positivity))
  have hsum_nn (ξ : E) : 0 ≤ ∑ c : OrderedFinpartition n,
      Bf c.length * (‖ξ‖ ^ 2 + 1 + (‖ξ‖ ^ 2)⁻¹ ^ c.length) :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hBf_pos c.length).le (by positivity)
  refine ⟨L, C_tot, hCtot_pos, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
  · refine (hcomp_le ξ (norm_ne_zero_iff.mp (by linarith))).trans ?_
    have hpref : ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n ≤
        ((Cq + 1) * 2 ^ kq) ^ n * ‖ξ‖ ^ (n * kq) := calc
      ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n ≤ ((Cq + 1) * (2 * ‖ξ‖) ^ kq) ^ n :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) kq) (by positivity)) n
      _ = ((Cq + 1) * 2 ^ kq) ^ n * ‖ξ‖ ^ (n * kq) := by
        rw [mul_pow 2 ‖ξ‖, ← mul_assoc, mul_pow, ← pow_mul, mul_comm kq n]
    have hsum : (∑ c : OrderedFinpartition n, Bf c.length *
        (‖ξ‖ ^ 2 + 1 + (‖ξ‖ ^ 2)⁻¹ ^ c.length)) ≤ (3 * S_part + 1) * ‖ξ‖ ^ 2 := by
      have hterm (c : OrderedFinpartition n) :
          ‖ξ‖ ^ 2 + 1 + (‖ξ‖ ^ 2)⁻¹ ^ c.length ≤ 3 * ‖ξ‖ ^ 2 := by
        have hsq1 : 1 ≤ ‖ξ‖ ^ 2 := one_le_pow₀ hξ
        linarith [pow_le_one₀ (n := c.length) (by positivity : 0 ≤ (‖ξ‖ ^ 2)⁻¹)
          (inv_le_one_of_one_le₀ hsq1)]
      calc ∑ c : OrderedFinpartition n, Bf c.length * (‖ξ‖ ^ 2 + 1 + (‖ξ‖ ^ 2)⁻¹ ^ c.length)
          ≤ ∑ c : OrderedFinpartition n, Bf c.length * (3 * ‖ξ‖ ^ 2) :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hterm c) (hBf_pos _).le
        _ = 3 * S_part * ‖ξ‖ ^ 2 := by rw [← Finset.sum_mul]; ring
        _ ≤ (3 * S_part + 1) * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact ((mul_le_mul hpref hsum (hsum_nn ξ) (by positivity)).trans_eq
      (by rw [pow_add]; ring)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hξ (le_max_left ..)) hCtot_pos.le)
  · refine (hcomp_le ξ (norm_ne_zero_iff.mp hξ0.ne')).trans ?_
    have hinv1 : 1 ≤ ‖ξ‖⁻¹ := (one_le_inv₀ hξ0).mpr hξ1.le
    have hpref : ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n ≤ ((Cq + 1) * 2 ^ kq) ^ n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) kq) (by positivity)) n
    have hsum : (∑ c : OrderedFinpartition n, Bf c.length *
        (‖ξ‖ ^ 2 + 1 + (‖ξ‖ ^ 2)⁻¹ ^ c.length)) ≤ (3 * S_part + 1) * ‖ξ‖⁻¹ ^ (2 * n) := by
      have hterm (c : OrderedFinpartition n) :
          ‖ξ‖ ^ 2 + 1 + (‖ξ‖ ^ 2)⁻¹ ^ c.length ≤ 3 * ‖ξ‖⁻¹ ^ (2 * n) := by
        have hinv_le : (‖ξ‖ ^ 2)⁻¹ ^ c.length ≤ ‖ξ‖⁻¹ ^ (2 * n) := by
          rw [← inv_pow, ← pow_mul]
          exact pow_le_pow_right₀ hinv1 (Nat.mul_le_mul_left 2 c.length_le)
        linarith [pow_le_one₀ hξ0.le hξ1.le (n := 2), one_le_pow₀ hinv1 (n := 2 * n)]
      calc ∑ c : OrderedFinpartition n, Bf c.length * (‖ξ‖ ^ 2 + 1 + (‖ξ‖ ^ 2)⁻¹ ^ c.length)
          ≤ ∑ c : OrderedFinpartition n, Bf c.length * (3 * ‖ξ‖⁻¹ ^ (2 * n)) :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hterm c) (hBf_pos _).le
        _ = 3 * S_part * ‖ξ‖⁻¹ ^ (2 * n) := by rw [← Finset.sum_mul]; ring
        _ ≤ (3 * S_part + 1) * ‖ξ‖⁻¹ ^ (2 * n) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact ((mul_le_mul hpref hsum (hsum_nn ξ) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv1 (le_max_right ..)) hCtot_pos.le)

end BernsteinAdmissible

/-! ### Kurokawa's continuity theorem and pseudodifferential calculus on `𝒵(E)` and `𝒵'(E)` -/

namespace SchwartzMap

section KurokawaMultiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_iteratedFDeriv_le_seminorm_mul_pow_at_zero {f : 𝓢(E, ℂ)}
    (hf : ∀ m : ℕ, iteratedFDeriv ℝ m f 0 = 0) (j r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ SchwartzMap.seminorm ℂ 0 (j + r) f * ‖x‖ ^ r := by
  induction r generalizing j x with
  | zero => simpa using norm_iteratedFDeriv_le_seminorm ℂ f j x
  | succ r ih =>
    have hmvt := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (C := SchwartzMap.seminorm ℂ 0 (j + (r + 1)) f * ‖x‖ ^ r)
      (fun z _ ↦ (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) z)
      (fun z hz ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        have hzy : ‖z‖ ≤ ‖x‖ := by simpa [dist_zero_right] using mem_closedBall.mp hz
        exact (ih (j + 1) z).trans (by rw [Nat.add_assoc, Nat.add_comm 1 r]; gcongr))
      (mem_closedBall_self (norm_nonneg x)) (mem_closedBall.mpr (by rw [dist_zero_right]))
    rw [hf j, sub_zero, sub_zero, mul_assoc, ← pow_succ] at hmvt
    exact hmvt

private theorem hasFDerivAt_zero_of_isBigO_sq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} (hf0 : f 0 = 0) (C : ℝ)
    (hbig : ∀ x : E, ‖x‖ ≤ 1 → ‖f x‖ ≤ C * ‖x‖ ^ 2) : HasFDerivAt f (0 : E →L[ℝ] G) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have hC0 : 0 < max 0 C + 1 := by positivity
  filter_upwards [ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hc hC0))] with y hy
  have hy_lt := mem_ball_zero_iff.mp hy
  rw [hf0, sub_zero, zero_apply, sub_zero, sub_zero]
  calc ‖f y‖ ≤ C * ‖y‖ ^ 2 := hbig y (hy_lt.le.trans (min_le_left ..))
    _ ≤ (max 0 C + 1) * (‖y‖ * ‖y‖) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 C]) (by positivity)
    _ ≤ (max 0 C + 1) * (c / (max 0 C + 1) * ‖y‖) := by
        gcongr; exact hy_lt.le.trans (min_le_right ..)
    _ = c * ‖y‖ := by field_simp [hC0.ne']

private theorem norm_iteratedFDeriv_admissible_mul_small {P : E → ℂ}
    (hP_cd : ContDiffOn ℝ ∞ P ({0}ᶜ)) {lP : ℕ → ℕ} {CP : ℕ → ℝ} (hCP_pos : ∀ i, 0 < CP i)
    (hCP_large : ∀ i (ξ : E), 1 ≤ ‖ξ‖ → ‖iteratedFDeriv ℝ i P ξ‖ ≤ CP i * ‖ξ‖ ^ lP i)
    (hCP_small : ∀ i (ξ : E), 0 < ‖ξ‖ → ‖ξ‖ < 1 →
      ‖iteratedFDeriv ℝ i P ξ‖ ≤ CP i * ‖ξ‖⁻¹ ^ lP i)
    (n : ℕ) {ψ : 𝓢(E, ℂ)} (hψ : ψ ∈ psiSubmodule E) {x : E} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) :
    ‖iteratedFDeriv ℝ n (fun y ↦ P y * ψ y) x‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CP i) *
        SchwartzMap.seminorm ℂ 0 (n + (Finset.range (n + 1)).sup lP + 2) ψ * ‖x‖ ^ 2 := by
  let Ln : ℕ := (Finset.range (n + 1)).sup lP
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := n)
    hP_cd (ψ.smooth ⊤).contDiffOn hU.uniqueDiffOn hx (mod_cast le_top)
  change ‖iteratedFDerivWithin ℝ n (fun y ↦ P y * ψ y) ({0} : Set E)ᶜ x‖ ≤ _ at hle
  rw [iteratedFDerivWithin_of_isOpen n hU hx] at hle
  refine hle.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hl_le : lP i ≤ Ln + i := (Finset.le_sup hi).trans (Nat.le_add_right Ln i)
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinv1 : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hr_pos).mpr hx1
  have hCPi : 0 ≤ CP i := (hCP_pos i).le
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (n - i) hU hx]
  have hP_i : ‖iteratedFDeriv ℝ i P x‖ ≤ CP i * ‖x‖⁻¹ ^ (Ln + i) := by
    rcases lt_or_eq_of_le hx1 with hlt | heq
    · exact (hCP_small i x hr_pos hlt).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv1 hl_le) hCPi)
    · simpa [heq] using hCP_large i x heq.symm.le
  have hψ_i := (norm_iteratedFDeriv_le_seminorm_mul_pow_at_zero (mem_psiSubmodule_iff.mp hψ)
    (n - i) (Ln + i + 2) x).trans_eq (by rw [show n - i + (Ln + i + 2) = n + Ln + 2 by omega])
  have hcancel : ‖x‖⁻¹ ^ (Ln + i) * ‖x‖ ^ (Ln + i + 2) = ‖x‖ ^ 2 := by
    rw [pow_add ‖x‖ (Ln + i) 2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow,
      one_mul]
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i P x‖ * ‖iteratedFDeriv ℝ (n - i) ψ x‖
      ≤ (n.choose i : ℝ) * (CP i * ‖x‖⁻¹ ^ (Ln + i)) *
          (SchwartzMap.seminorm ℂ 0 (n + Ln + 2) ψ * ‖x‖ ^ (Ln + i + 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP_i (Nat.cast_nonneg _)) hψ_i
          (norm_nonneg _) (by positivity)
    _ = (n.choose i : ℝ) * CP i * SchwartzMap.seminorm ℂ 0 (n + Ln + 2) ψ *
          (‖x‖⁻¹ ^ (Ln + i) * ‖x‖ ^ (Ln + i + 2)) := by ring
    _ = (n.choose i : ℝ) * CP i * SchwartzMap.seminorm ℂ 0 (n + Ln + 2) ψ * ‖x‖ ^ 2 := by
        rw [hcancel]

/-- Smoothness and flatness at `0` for `ξ ↦ P ξ * ψ ξ` when `P` is admissible and `ψ ∈ Ψ(E)`. -/
theorem admissibleMul_smooth_and_flat {P : E → ℂ} (hP : IsAdmissibleSymbol P)
    {ψ : 𝓢(E, ℂ)} (hψ : ψ ∈ psiSubmodule E) (n : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ n (fun y ↦ P y * ψ y)) ∧
      iteratedFDeriv ℝ n (fun y ↦ P y * ψ y) 0 = 0 := by
  classical
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  choose lP CP hCP_pos hCP_large hCP_small using hP.2
  have hdiff_ne (m : ℕ) {x : E} (hx : x ≠ 0) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ m (fun y ↦ P y * ψ y)) x :=
    ((hP.contDiffOn.contDiffAt (hU.mem_nhds hx)).mul
      (ψ.smooth ⊤).contDiffAt).differentiableAt_iteratedFDeriv (mod_cast ENat.natCast_lt_top m)
  have hhas_zero (m : ℕ) (hm0 : iteratedFDeriv ℝ m (fun y ↦ P y * ψ y) 0 = 0) :
      HasFDerivAt (iteratedFDeriv ℝ m (fun y ↦ P y * ψ y)) 0 0 :=
    hasFDerivAt_zero_of_isBigO_sq hm0
      ((∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * CP i) *
        SchwartzMap.seminorm ℂ 0 (m + (Finset.range (m + 1)).sup lP + 2) ψ) fun y hy1 ↦
      if hy0 : y = 0 then by subst hy0; simp [hm0]
      else norm_iteratedFDeriv_admissible_mul_small hP.contDiffOn hCP_pos hCP_large hCP_small
        m hψ hy0 hy1
  induction n with
  | zero =>
    have h0 : iteratedFDeriv ℝ 0 (fun y ↦ P y * ψ y) 0 = 0 := by
      ext v; simp [iteratedFDeriv_zero_apply, apply_zero_of_mem_psiSubmodule hψ]
    exact ⟨fun x ↦ if hx : x = 0 then hx ▸ (hhas_zero 0 h0).differentiableAt else hdiff_ne 0 hx,
      h0⟩
  | succ n ih =>
    have h0 : iteratedFDeriv ℝ (n + 1) (fun y ↦ P y * ψ y) 0 = 0 := by
      ext v; rw [iteratedFDeriv_succ_apply_left, (hhas_zero n ih.2).fderiv]; simp
    exact ⟨fun x ↦ if hx : x = 0 then hx ▸ (hhas_zero (n + 1) h0).differentiableAt
      else hdiff_ne (n + 1) hx, h0⟩

/-- Uniform Schwartz seminorm bound for multiplication by an admissible symbol on `Ψ(E)`. -/
theorem admissibleMul_uniform_bound {P : E → ℂ} (hP : IsAdmissibleSymbol P) (k n : ℕ) :
    ∃ (m : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ψ : 𝓢(E, ℂ), ψ ∈ psiSubmodule E → ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ P y * ψ y) x‖ ≤
        C * (Finset.Iic m).sup (schwartzSeminormFamily ℂ E ℂ) ψ := by
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  choose lP CP hCP_pos hCP_large hCP_small using hP.2
  let Ln : ℕ := (Finset.range (n + 1)).sup lP
  let m : ℕ × ℕ := (k + Ln, n + Ln + 2)
  let C_small : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CP i
  let C_large : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CP i * 2 ^ (k + Ln)
  have hCs : 0 ≤ C_small := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hCP_pos i).le
  have hCl : 0 ≤ C_large := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCP_pos i).le) (by positivity)
  refine ⟨m, C_small + C_large, add_nonneg hCs hCl, fun ψ hψ x ↦ ?_⟩
  let S := (Finset.Iic m).sup (schwartzSeminormFamily ℂ E ℂ) ψ
  have hS : 0 ≤ S := apply_nonneg _ _
  by_cases hx1 : ‖x‖ ≤ 1
  · by_cases hx0 : x = 0
    · subst hx0; rw [(admissibleMul_smooth_and_flat hP hψ n).2]
      simp only [norm_zero, mul_zero]; exact mul_nonneg (add_nonneg hCs hCl) hS
    · have hloc := norm_iteratedFDeriv_admissible_mul_small hP.contDiffOn hCP_pos hCP_large
        hCP_small n hψ hx0 hx1
      have hsem : SchwartzMap.seminorm ℂ 0 (n + Ln + 2) ψ ≤ S := Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (by simp [m] : (0, n + Ln + 2) ∈ _)) ψ
      exact ((mul_le_mul (pow_le_one₀ (norm_nonneg _) hx1)
        (hloc.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx1)
          (mul_nonneg hCs (apply_nonneg _ _)))) (norm_nonneg _) zero_le_one).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_left hsem hCs).trans
        (mul_le_mul_of_nonneg_right (by linarith) hS))
  · have hxgt : 1 < ‖x‖ := lt_of_not_ge hx1
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := n)
      hP.contDiffOn (ψ.smooth ⊤).contDiffOn hU.uniqueDiffOn hx0 (mod_cast le_top)
    change ‖iteratedFDerivWithin ℝ n (fun y ↦ P y * ψ y) ({0} : Set E)ᶜ x‖ ≤ _ at hle
    rw [iteratedFDerivWithin_of_isOpen n hU hx0] at hle
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ P y * ψ y) x‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i P x‖ *
            (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) ψ x‖) := by
          refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedFDerivWithin_of_isOpen i hU hx0,
            iteratedFDerivWithin_of_isOpen (n - i) hU hx0]; ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CP i * (2 ^ (k + Ln) * S) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hCPi : 0 ≤ CP i := (hCP_pos i).le
          have hPi : ‖iteratedFDeriv ℝ i P x‖ ≤ CP i * ‖x‖ ^ Ln :=
            (hCP_large i x hxgt.le).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxgt.le (Finset.le_sup hi)) hCPi)
          have h1x : ‖x‖ ^ Ln * ‖x‖ ^ k ≤ (1 + ‖x‖) ^ (k + Ln) := by
            rw [add_comm k Ln, ← pow_add]
            exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) (Ln + k)
          have hsup := (mul_le_mul_of_nonneg_right h1x (norm_nonneg _)).trans
            (one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := m) le_rfl
              (by have := Finset.mem_range_succ_iff.mp hi; omega : n - i ≤ n + Ln + 2) ψ x)
          exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPi (Nat.cast_nonneg _))
            (by positivity)).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_left hsup (mul_nonneg (Nat.cast_nonneg _) hCPi))
      _ = C_large * S := by
          simp only [C_large, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (C_small + C_large) * S := mul_le_mul_of_nonneg_right (by linarith) hS

/-- **Kurokawa's continuity theorem** (`[Kur02, Lemma 2.4]`): pointwise multiplication by an
admissible symbol `P` defines a continuous `ℂ`-linear operator `Ψ(E) →L[ℂ] Ψ(E)`. -/
def admissibleMulCLM {P : E → ℂ} (hP : IsAdmissibleSymbol P) :
    psiSubmodule E →L[ℂ] psiSubmodule E where
  toFun ψ :=
    ⟨{ toFun := fun ξ ↦ P ξ * (ψ : 𝓢(E, ℂ)) ξ
       smooth' := contDiff_of_differentiable_iteratedFDeriv fun m _ ↦
         (admissibleMul_smooth_and_flat hP ψ.2 m).1
       decay' := fun k n ↦ by
         obtain ⟨idx, C, _, hC⟩ := admissibleMul_uniform_bound hP k n
         exact ⟨C * (Finset.Iic idx).sup (schwartzSeminormFamily ℂ E ℂ) ψ.1, hC ψ.1 ψ.2⟩ },
      mem_psiSubmodule_iff.mpr fun n ↦ (admissibleMul_smooth_and_flat hP ψ.2 n).2⟩
  map_add' ψ₁ ψ₂ := by ext ξ; exact mul_add (P ξ) _ _
  map_smul' c ψ := by ext ξ; exact mul_left_comm (P ξ) c _
  cont := by
    refine Continuous.subtype_mk ?_ _
    let L : psiSubmodule E →ₗ[ℂ] 𝓢(E, ℂ) :=
      { toFun := fun ψ ↦
          { toFun := fun ξ ↦ P ξ * (ψ : 𝓢(E, ℂ)) ξ
            smooth' := contDiff_of_differentiable_iteratedFDeriv fun m _ ↦
              (admissibleMul_smooth_and_flat hP ψ.2 m).1
            decay' := fun k n ↦ by
              obtain ⟨idx, C, _, hC⟩ := admissibleMul_uniform_bound hP k n
              exact ⟨C * (Finset.Iic idx).sup (schwartzSeminormFamily ℂ E ℂ) ψ.1, hC ψ.1 ψ.2⟩ }
        map_add' := fun _ _ ↦ by ext ξ; exact mul_add (P ξ) _ _
        map_smul' := fun c _ ↦ by ext ξ; exact mul_left_comm (P ξ) c _ }
    refine WithSeminorms.continuous_of_isBounded
      (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ E ℂ)
        (f := (psiSubmodule E).subtype) .subtypeVal)
      (schwartz_withSeminorms ℂ E ℂ) L fun ⟨k, n⟩ ↦ ?_
    obtain ⟨idx, C, hC0, hC⟩ := admissibleMul_uniform_bound hP k n
    refine ⟨Finset.Iic idx, (⟨C, hC0⟩ : ℝ≥0), fun ψ ↦ ?_⟩
    simp only [Seminorm.comp_apply, schwartzSeminormFamily_apply, ← SeminormFamily.finset_sup_comp]
    exact seminorm_le_bound ℂ k n (L ψ) (mul_nonneg hC0 (apply_nonneg _ _)) (hC ψ.1 ψ.2)

/-- Evaluation formula for `SchwartzMap.admissibleMulCLM`. -/
theorem admissibleMulCLM_def {P : E → ℂ} (hP : IsAdmissibleSymbol P) (ψ : psiSubmodule E)
    (ξ : E) :
    ((admissibleMulCLM hP ψ : psiSubmodule E) : 𝓢(E, ℂ)) ξ = P ξ * (ψ : 𝓢(E, ℂ)) ξ := rfl

@[simp, grind =]
theorem admissibleMulCLM_apply_coe {P : E → ℂ} (hP : IsAdmissibleSymbol P) (ψ : psiSubmodule E)
    (ξ : E) :
    ((admissibleMulCLM hP ψ : psiSubmodule E) : 𝓢(E, ℂ)) ξ = P ξ * (ψ : 𝓢(E, ℂ)) ξ := rfl

/-- Multiplicativity of `admissibleMulCLM` with respect to symbol products. -/
theorem admissibleMulCLM_mul {P Q : E → ℂ} (hP : IsAdmissibleSymbol P)
    (hQ : IsAdmissibleSymbol Q) :
    admissibleMulCLM (hP.mul hQ) = admissibleMulCLM hP ∘L admissibleMulCLM hQ := by
  ext ψ ξ; simp [mul_assoc]

/-- Power functoriality of `admissibleMulCLM`. -/
theorem admissibleMulCLM_pow {P : E → ℂ} (hP : IsAdmissibleSymbol P) (m : ℕ) :
    admissibleMulCLM (hP.pow m) = admissibleMulCLM hP ^ m := by
  induction m with
  | zero => ext ψ ξ; simp
  | succ m ih =>
    have hmul : admissibleMulCLM (hP.pow (m + 1)) =
        admissibleMulCLM (hP.pow m) ∘L admissibleMulCLM hP := by
      ext ψ ξ; simp [pow_succ, mul_assoc]
    rw [hmul, ih, pow_succ]; rfl

end KurokawaMultiplier

section AdmissibleOpLizorkinTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The pseudodifferential operator `P(-i∇) : 𝒵(E) →L[ℂ] 𝒵(E)` with admissible symbol `P`,
defined via Fourier conjugation `𝓕_phys⁻¹ ∘ M_P ∘ 𝓕_phys`. -/
def admissibleOpNegLizorkinCLM {P : E → ℂ} (hP : IsAdmissibleSymbol P) :
    lizorkinSubmodule E →L[ℂ] lizorkinSubmodule E :=
  (lizorkinFourierPhysCLE E).symm.toContinuousLinearMap ∘L
    admissibleMulCLM hP ∘L (lizorkinFourierPhysCLE E).toContinuousLinearMap

/-- Definitional unfolding of `SchwartzMap.admissibleOpNegLizorkinCLM`. -/
theorem admissibleOpNegLizorkinCLM_def {P : E → ℂ} (hP : IsAdmissibleSymbol P) :
    admissibleOpNegLizorkinCLM hP =
      (lizorkinFourierPhysCLE E).symm.toContinuousLinearMap ∘L
        admissibleMulCLM hP ∘L (lizorkinFourierPhysCLE E).toContinuousLinearMap := rfl

@[simp, grind =]
theorem admissibleOpNegLizorkinCLM_apply_coe {P : E → ℂ} (hP : IsAdmissibleSymbol P)
    (φ : lizorkinSubmodule E) :
    ((admissibleOpNegLizorkinCLM hP φ : lizorkinSubmodule E) : 𝓢(E, ℂ)) =
      fourierPhysInvCLM E ℂ
        ((admissibleMulCLM hP (lizorkinFourierPhysCLE E φ) : psiSubmodule E) : 𝓢(E, ℂ)) := rfl

/-- Pointwise integral formula for `P(-i∇) φ` on `𝒵(E)`:
`(P(-i∇) φ)(x) = (2π)^{-d} • ∫ ξ, exp (I * ⟪x, ξ⟫) * P ξ * (𝓕_phys φ) ξ`. -/
theorem admissibleOpNegLizorkinCLM_apply_eq_integral {P : E → ℂ} (hP : IsAdmissibleSymbol P)
    (φ : lizorkinSubmodule E) (x : E) :
    ((admissibleOpNegLizorkinCLM hP φ : lizorkinSubmodule E) : 𝓢(E, ℂ)) x =
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) •
        ∫ ξ : E, Complex.exp (Complex.I * ⟪x, ξ⟫) * P ξ *
          fourierPhysCLM E ℂ (φ : 𝓢(E, ℂ)) ξ := by
  rw [admissibleOpNegLizorkinCLM_apply_coe, fourierPhysInvCLM_apply_eq_integral]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_assoc])

/-- Exact intertwining `P(-i∇) (𝓕_phys ψ) = 𝓕_phys (M_{P(-·)} ψ)` for `ψ ∈ Ψ(E)`. -/
theorem admissibleOpNegLizorkinCLM_psiToLizorkinPhysCLE {P : E → ℂ} (hP : IsAdmissibleSymbol P)
    (ψ : psiSubmodule E) :
    admissibleOpNegLizorkinCLM hP (psiToLizorkinPhysCLE E ψ) =
      psiToLizorkinPhysCLE E (admissibleMulCLM hP.comp_neg ψ) := by
  apply Subtype.ext
  rw [admissibleOpNegLizorkinCLM_apply_coe, psiToLizorkinPhysCLE_apply_coe]
  apply (fourierPhysCLE E ℂ).injective
  simp only [fourierPhysCLE_apply, fourierPhysCLM_fourierPhysInvCLM]
  ext ξ
  rw [admissibleMulCLM_apply_coe, lizorkinFourierPhysCLE_apply_coe,
    psiToLizorkinPhysCLE_apply_coe, fourierPhysCLM_fourierPhysCLM_apply,
    fourierPhysCLM_fourierPhysCLM_apply, admissibleMulCLM_apply_coe, neg_neg,
    Complex.real_smul, Complex.real_smul]
  ring

/-- Multiplicativity of `admissibleOpNegLizorkinCLM` with respect to symbol products. -/
theorem admissibleOpNegLizorkinCLM_mul {P Q : E → ℂ} (hP : IsAdmissibleSymbol P)
    (hQ : IsAdmissibleSymbol Q) :
    admissibleOpNegLizorkinCLM (hP.mul hQ) =
      admissibleOpNegLizorkinCLM hP ∘L admissibleOpNegLizorkinCLM hQ := by
  ext φ x
  rw [admissibleOpNegLizorkinCLM_def (hP.mul hQ), admissibleOpNegLizorkinCLM_def hP,
    admissibleOpNegLizorkinCLM_def hQ, admissibleMulCLM_mul hP hQ]
  simp

/-- Power functoriality of `admissibleOpNegLizorkinCLM`. -/
theorem admissibleOpNegLizorkinCLM_pow {P : E → ℂ} (hP : IsAdmissibleSymbol P) (m : ℕ) :
    admissibleOpNegLizorkinCLM (hP.pow m) = admissibleOpNegLizorkinCLM hP ^ m := by
  induction m with
  | zero =>
    ext φ x
    rw [admissibleOpNegLizorkinCLM_def, admissibleMulCLM_pow hP 0]
    simp
  | succ m ih =>
    have hmul : admissibleOpNegLizorkinCLM (hP.pow (m + 1)) =
        admissibleOpNegLizorkinCLM (hP.pow m) ∘L admissibleOpNegLizorkinCLM hP :=
      admissibleOpNegLizorkinCLM_mul (hP.pow m) hP
    rw [hmul, ih, pow_succ]; rfl

end AdmissibleOpLizorkinTest

end SchwartzMap

/-! ### Transpose pseudodifferential operators on `Ψ'(E)` and `𝒵'(E)` -/

namespace TemperedDistribution

section AdmissibleDistributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multiplication by an admissible symbol `P` on `Ψ'(E, ℂ)`, defined by duality against
`SchwartzMap.admissibleMulCLM`. -/
def admissibleMulPsi {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P) :
    PsiDistribution E ℂ →ₗ[ℂ] PsiDistribution E ℂ where
  toFun v := v.comp (SchwartzMap.admissibleMulCLM hP)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `TemperedDistribution.admissibleMulPsi`. -/
theorem admissibleMulPsi_def {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (v : PsiDistribution E ℂ) :
    admissibleMulPsi hP v = v.comp (SchwartzMap.admissibleMulCLM hP) := rfl

@[simp, grind =]
theorem admissibleMulPsi_apply {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (v : PsiDistribution E ℂ) (ψ : SchwartzMap.psiSubmodule E) :
    admissibleMulPsi hP v ψ = v (SchwartzMap.admissibleMulCLM hP ψ) := rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The transpose pseudodifferential operator `P(i∇)` on Lizorkin distributions `𝒵'(E, ℂ)`,
defined by duality against `SchwartzMap.admissibleOpNegLizorkinCLM hP`. -/
def admissibleOpLizorkin {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P) :
    LizorkinDistribution E ℂ →ₗ[ℂ] LizorkinDistribution E ℂ where
  toFun u := u.comp (SchwartzMap.admissibleOpNegLizorkinCLM hP)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `TemperedDistribution.admissibleOpLizorkin`. -/
theorem admissibleOpLizorkin_def {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (u : LizorkinDistribution E ℂ) :
    admissibleOpLizorkin hP u = u.comp (SchwartzMap.admissibleOpNegLizorkinCLM hP) := rfl

@[simp, grind =]
theorem admissibleOpLizorkin_apply {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (u : LizorkinDistribution E ℂ) (φ : SchwartzMap.lizorkinSubmodule E) :
    admissibleOpLizorkin hP u φ = u (SchwartzMap.admissibleOpNegLizorkinCLM hP φ) := rfl

/-- **Fourier intertwining for `P(i∇)` on Lizorkin distributions**:
`fourierPhysLizorkinEquiv (P(i∇) u) = M_{P(-·)}^* (fourierPhysLizorkinEquiv u)`. -/
theorem fourierPhysLizorkinEquiv_admissibleOpLizorkin {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (u : LizorkinDistribution E ℂ) :
    fourierPhysLizorkinEquiv (admissibleOpLizorkin hP u) =
      admissibleMulPsi hP.comp_neg (fourierPhysLizorkinEquiv u) := by
  ext ψ; simp [SchwartzMap.admissibleOpNegLizorkinCLM_psiToLizorkinPhysCLE]

/-- Vanishing characterization `P(i∇) u = 0 ↔ M_{P(-·)}^* (fourierPhysLizorkinEquiv u) = 0`. -/
theorem admissibleOpLizorkin_eq_zero_iff {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (u : LizorkinDistribution E ℂ) :
    admissibleOpLizorkin hP u = 0 ↔
      admissibleMulPsi hP.comp_neg (fourierPhysLizorkinEquiv u) = 0 := by
  rw [← fourierPhysLizorkinEquiv.injective.eq_iff, map_zero,
    fourierPhysLizorkinEquiv_admissibleOpLizorkin]

/-- Multiplicativity of `admissibleOpLizorkin` with respect to symbol products. -/
theorem admissibleOpLizorkin_mul {P Q : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (hQ : SchwartzMap.IsAdmissibleSymbol Q) :
    admissibleOpLizorkin (E := E) (hP.mul hQ) =
      admissibleOpLizorkin hP ∘ₗ admissibleOpLizorkin hQ := by
  ext u φ
  have hcomm : SchwartzMap.admissibleOpNegLizorkinCLM (E := E) (hP.mul hQ) =
      SchwartzMap.admissibleOpNegLizorkinCLM hQ ∘L SchwartzMap.admissibleOpNegLizorkinCLM hP := by
    rw [← SchwartzMap.admissibleOpNegLizorkinCLM_mul]
    congr 1; ext ξ; exact mul_comm (P ξ) (Q ξ)
  simp [hcomm]

/-- Power functoriality of `admissibleOpLizorkin`. -/
theorem admissibleOpLizorkin_pow {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P) (m : ℕ) :
    admissibleOpLizorkin (E := E) (hP.pow m) = admissibleOpLizorkin hP ^ m := by
  induction m with
  | zero =>
    ext u φ
    rw [admissibleOpLizorkin_apply, SchwartzMap.admissibleOpNegLizorkinCLM_pow hP 0]; rfl
  | succ m ih =>
    have hmul : admissibleOpLizorkin (E := E) (hP.pow (m + 1)) =
        admissibleOpLizorkin (hP.pow m) ∘ₗ admissibleOpLizorkin hP := by
      have hp : P ^ (m + 1) = P ^ m * P := pow_succ P m
      simpa only [hp] using admissibleOpLizorkin_mul (E := E) (hP.pow m) hP
    rw [hmul, ih, pow_succ]; rfl

/-- Compatibility with `logLaplacianLizorkin`: any admissible symbol agreeing with `log(‖ξ‖²)` for
all `ξ ≠ 0` induces `logLaplacianLizorkin E` on `𝒵'(E, ℂ)`. -/
theorem admissibleOpLizorkin_eq_logLaplacianLizorkin_of_eqOn {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P)
    (hEq : Set.EqOn P (fun ξ : E ↦ ((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ)) ({0}ᶜ)) :
    admissibleOpLizorkin hP = logLaplacianLizorkin E := by
  have hmul : SchwartzMap.admissibleMulCLM hP = SchwartzMap.logNormSqMulCLM E := by
    ext ψ ξ
    rw [SchwartzMap.admissibleMulCLM_apply_coe, SchwartzMap.logNormSqMulCLM_apply_coe,
      SchwartzMap.logNormSqMulFun_def]
    by_cases hξ : ξ = 0
    · subst hξ; simp [SchwartzMap.apply_zero_of_mem_psiSubmodule ψ.2]
    · rw [hEq hξ]
  have hop : SchwartzMap.admissibleOpNegLizorkinCLM hP = SchwartzMap.logLaplacianLizorkinCLM E := by
    ext φ x
    simp [SchwartzMap.admissibleOpNegLizorkinCLM_apply_coe,
      SchwartzMap.logLaplacianLizorkinCLM_apply_coe, hmul]
  ext u φ
  rw [admissibleOpLizorkin_apply, logLaplacianLizorkin_apply, hop]

end AdmissibleDistributions

end TemperedDistribution

/-! ### Negative sharpness witness: super-polynomial growth -/

namespace SchwartzMap

/-- **Negative sharpness witness**: on any nontrivial real normed space `E`, the super-polynomial
symbol `ξ ↦ Complex.exp (‖ξ‖ ^ 2)` does not belong to `IsAdmissibleSymbol`. -/
theorem not_isAdmissibleSymbol_exp_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ¬ IsAdmissibleSymbol (fun ξ : E ↦ Complex.exp (‖ξ‖ ^ 2)) := by
  rintro ⟨-, hbd⟩
  obtain ⟨l, C, _, hlarge, -⟩ := hbd 0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hle_exp (t : ℝ) (ht : 1 ≤ t) : Real.exp t / t ^ l ≤ C := by
    have hte : ‖t • e‖ = t := by rw [norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one]
    have h0 := hlarge (t • e) (by rw [hte]; exact ht)
    rw [norm_iteratedFDeriv_zero, hte] at h0
    have hnorm : ‖Complex.exp ((t : ℂ) ^ 2)‖ = Real.exp (t ^ 2) := by
      rw [show ((t : ℂ) ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp, Complex.ofReal_re]
    rw [hnorm] at h0
    have hexp_le : Real.exp t ≤ Real.exp (t ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    exact (div_le_iff₀ (by positivity)).mpr (hexp_le.trans h0)
  have htend := (Real.tendsto_exp_div_pow_atTop l).eventually (eventually_gt_atTop C)
  obtain ⟨t, ht1, htC⟩ := (eventually_ge_atTop (1 : ℝ)).and htend |>.exists
  linarith [hle_exp t ht1]

end SchwartzMap
