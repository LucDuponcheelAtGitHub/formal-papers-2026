module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Bosca, Robert Ghrist, "Neural
   Networks as Local-to-Global Computations", arXiv:2603.14831,
   https://arxiv.org/abs/2603.14831v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cellular.SheafDiffusion
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.HarmonicExtension

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul

/-!
# Block-Tridiagonal Restricted Laplacian and Uniform `[0,1]^K` Spectral Gap

Formalizes Appendix A.1 (`ap:block-structure`) of `arXiv:2603.14831` together with the uniform
continuous-gate `[0,1]^K` coercivity and Polyak–Łojasiewicz bounds used for convergent ReLU and
final-activation sheaf diffusion.

## Main declarations

- `Papers.arxiv_2603_14831.Red1LayerIdx`, `red1LayerEquiv`, `gateLaplacian1LayerMatrix`,
  `laplacian1LayerMatrix`, `redRestrictedLaplacian_1layer_apply`, `coord_dynamics_1layer_eq`:
  explicit `3×3` single-hidden-layer reduced Laplacian and coordinate dynamics (`eq:lap-1layer`,
  `eq:coord-dynamics-1layer`).
- `Papers.arxiv_2603_14831.LayerBlockIdx`, `redToLayerBlockEquiv`, `gateBlockDiagA`,
  `blockDiagA`, `blockSubC`, `blockEndD`, `gateLaplacianKLayerMatrix`, `laplacianKLayerMatrix`,
  `redRestrictedLaplacian_klayer_apply`,
  `redRestrictedLaplacianMatrix_reindex_redToLayerBlockEquiv`,
  `redRestrictedLaplacianMatrix_reindex_red1LayerEquiv`: general `k`-layer block-tridiagonal
  structure (`eq:block-defs`, `eq:lap-klayer`).
- `Papers.arxiv_2603_14831.redForwardSolve`, `minReducedSpectralGap`,
  `minReducedSpectralGap_pos`, `minReducedSpectralGap_mul_norm_sq_le_coboundary`,
  `minReducedSpectralGap_mul_norm_sq_le_adjoint`, `fullForwardSolve`, `minFullSpectralGap`,
  `minFullSpectralGap_pos`, `minFullSpectralGap_mul_norm_sq_le_coboundary`,
  `minFullSpectralGap_mul_norm_sq_le_adjoint`: uniform `[0,1]^K` coercivity and PL bounds.

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  - `\label{ap:block-structure}`, `\label{eq:lap-klayer}`: `gateLaplacian1LayerMatrix`,
    `laplacian1LayerMatrix`, `redRestrictedLaplacian_1layer_apply`, `coord_dynamics_1layer_eq`,
    `gateBlockDiagA`, `blockDiagA`, `blockSubC`, `blockEndD`, `gateLaplacianKLayerMatrix`,
    `laplacianKLayerMatrix`, `redRestrictedLaplacian_klayer_apply`,
    `redRestrictedLaplacianMatrix_reindex_redToLayerBlockEquiv`,
    `redRestrictedLaplacianMatrix_reindex_red1LayerEquiv`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2603_14831

private lemma sum_neuralEdge' {k : ℕ} {M : Type*} [AddCommMonoid M] (f : NeuralEdge k → M) :
    ∑ e : NeuralEdge k, f e =
      (∑ ℓ : Fin (k + 1), f (.ew ℓ)) + (∑ ℓ : Fin k, f (.ea ℓ)) + f .ey := by
  let e : NeuralEdge k ≃ Fin (k + 1) ⊕ Fin k ⊕ Unit :=
    { toFun := fun | .ew ℓ => .inl ℓ | .ea ℓ => .inr (.inl ℓ) | .ey => .inr (.inr ())
      invFun := fun | .inl ℓ => .ew ℓ | .inr (.inl ℓ) => .ea ℓ | .inr (.inr ()) => .ey
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ | ⟨⟩ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e, add_assoc]

private lemma sum_reducedEdge' {k : ℕ} {M : Type*} [AddCommMonoid M] (f : ReducedEdge k → M) :
    ∑ e : ReducedEdge k, f e = (∑ ℓ : Fin (k + 1), f (.rw ℓ)) + ∑ ℓ : Fin k, f (.ra ℓ) := by
  let e : ReducedEdge k ≃ Fin (k + 1) ⊕ Fin k :=
    { toFun := fun | .rw ℓ => .inl ℓ | .ra ℓ => .inr ℓ
      invFun := fun | .inl ℓ => .rw ℓ | .inr ℓ => .ra ℓ
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e]

private lemma reducedFreeSubspace_mem_eq_include {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : reducedFreeSubspace widths) :
    (x : ZeroCochain (vertexStalk widths)) =
      reducedFreeInclude widths (extractReducedFreeCoords widths (x : ZeroCochain _)) := by
  have hx := (mem_reducedFreeSubspace_iff (x : ZeroCochain (vertexStalk widths))).mp x.2
  ext v : 1; cases v with
  | vx => rw [hx.1, reducedFreeInclude_vx]
  | vz ℓ => rw [reducedFreeInclude_vz, extractReducedFreeCoords_rw]
  | va ℓ =>
      rw [reducedFreeInclude_va]; refine PiLp.ext fun | .inl _ => ?_ | .inr j => ?_
      · rw [extVec_inl, extractReducedFreeCoords_ra, projFirstLinear_apply]
      · rw [hx.2.1 ℓ j, extVec_inr, PiLp.zero_apply]
  | vy => rw [hx.2.2, reducedFreeInclude_vy]

private lemma toEuclideanLinear_eq_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ)
    (v : EuclideanSpace ℝ ι) : WithLp.toLp 2 (A *ᵥ v.ofLp) = toEuclideanLinear A v := by
  ext i; simp

private lemma inner_castEuclid_right {m n : ℕ} (h : m = n) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u (castEuclid h v) = inner ℝ (castEuclid h.symm u) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, castEuclid_ofLp]
  exact Fintype.sum_equiv (finCongr h.symm) _ _ fun i ↦ by simp [finCongr]

private noncomputable def redBasis {k : ℕ} {widths : Fin (k + 2) → ℕ} (e : ReducedEdge k)
    (i : EdgeStalkIdx widths e.toNeuralEdge) : ReducedFreeCoords widths :=
  (redCoordsToEuclidean widths).symm (EuclideanSpace.single ⟨e, i⟩ (1 : ℝ))

private lemma redBasis_ne {k : ℕ} {widths : Fin (k + 2) → ℕ} {e₁ e₂ : ReducedEdge k}
    (hne : e₁ ≠ e₂) (i₂ : EdgeStalkIdx widths e₂.toNeuralEdge) : redBasis e₂ i₂ e₁ = 0 := by
  ext j; simp [redBasis, EuclideanSpace.single, hne.symm]

private lemma redBasis_same_ofLp {k : ℕ} {widths : Fin (k + 2) → ℕ} (e : ReducedEdge k)
    (j i : EdgeStalkIdx widths e.toNeuralEdge) :
    (redBasis e i e).ofLp j = if j = i then 1 else 0 := by
  simp [redBasis, EuclideanSpace.single]

private theorem redGateCoboundary_apply_edge {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) (e : ReducedEdge k) :
    redGateCoboundary N s ω e =
      ((gateNeuralSheaf N s 0).coboundary (reducedFreeInclude N.widths ω)) e.toNeuralEdge := by
  rw [redGateCoboundary_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  cases e with | rw ℓ => rw [reducedPartCLM_rw]; rfl | ra ℓ => rw [reducedPartCLM_ra]; rfl

/-! ## 1. Explicit Block-Tridiagonal Laplacian (`ap:block-structure`) -/

section BlockStructureAppendix

/-- Single-hidden-layer (`k = 1`) reduced index type `Fin n₁ ⊕ Fin n₁ ⊕ Fin n₂`. -/
abbrev Red1LayerIdx (widths : Fin 3 → ℕ) : Type :=
  Fin (widths 1) ⊕ Fin (widths 1) ⊕ Fin (widths 2)

/-- Equivalence identifying `RedEdgeIdx widths` (`k = 1`) with `Red1LayerIdx widths`. -/
def red1LayerEquiv (widths : Fin 3 → ℕ) : RedEdgeIdx widths ≃ Red1LayerIdx widths where
  toFun
    | ⟨.rw ⟨0, _⟩, i⟩ => Sum.inl i | ⟨.ra ⟨0, _⟩, i⟩ => Sum.inr (Sum.inl i)
    | ⟨.rw ⟨1, _⟩, i⟩ => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl i => ⟨.rw 0, i⟩ | Sum.inr (Sum.inl i) => ⟨.ra 0, i⟩
    | Sum.inr (Sum.inr i) => ⟨.rw 1, i⟩
  left_inv x := by
    rcases x with ⟨e, i⟩; cases e with
    | rw ℓ => fin_cases ℓ <;> rfl | ra ℓ => fin_cases ℓ; rfl
  right_inv y := by rcases y with i | i | i <;> rfl

/-- Explicit `3×3` block matrix for `k = 1` and continuous gate `s`:
`(I + Dᵀ D, -D, 0; -D, I + W₂ᵀ W₂, -W₂ᵀ; 0, -W₂, I)`. -/
noncomputable def gateLaplacian1LayerMatrix (N : ReLUNetwork 1) (s : GatePattern N.widths) :
    Matrix (Red1LayerIdx N.widths) (Red1LayerIdx N.widths) ℝ :=
  let D : Matrix (Fin (N.widths 1)) (Fin (N.widths 1)) ℝ := gateDiagMatrix (s 0)
  Matrix.fromBlocks
    ((1 : Matrix (Fin (N.widths 1)) (Fin (N.widths 1)) ℝ) + Dᵀ * D) (Matrix.fromCols (-D) 0)
    (Matrix.fromRows (-D) 0)
    (Matrix.fromBlocks (1 + (N.weights 1)ᵀ * N.weights 1) (-(N.weights 1)ᵀ) (-N.weights 1) 1)

/-- Explicit `3×3` block matrix for `k = 1` and Boolean activation pattern `σ`, where `R² = R`. -/
noncomputable def laplacian1LayerMatrix (N : ReLUNetwork 1) (σ : ActPattern N.widths) :
    Matrix (Red1LayerIdx N.widths) (Red1LayerIdx N.widths) ℝ :=
  let R : Matrix (Fin (N.widths 1)) (Fin (N.widths 1)) ℝ := reluDiagMatrix (σ 0)
  Matrix.fromBlocks
    ((1 : Matrix (Fin (N.widths 1)) (Fin (N.widths 1)) ℝ) + R) (Matrix.fromCols (-R) 0)
    (Matrix.fromRows (-R) 0)
    (Matrix.fromBlocks (1 + (N.weights 1)ᵀ * N.weights 1) (-(N.weights 1)ᵀ) (-N.weights 1) 1)

/-- Specialization of `gateLaplacian1LayerMatrix` to `boolToGatePattern σ` equals
`laplacian1LayerMatrix`. -/
theorem gateLaplacian1LayerMatrix_boolToGatePattern (N : ReLUNetwork 1)
    (σ : ActPattern N.widths) :
    gateLaplacian1LayerMatrix N (boolToGatePattern σ) = laplacian1LayerMatrix N σ := by
  ext (i | i | i) (j | j | j) <;>
    simp [gateLaplacian1LayerMatrix, laplacian1LayerMatrix, gateDiagMatrix_boolToGatePattern]

/-- General `k`-layer action of `(redGateCoboundary N s).adjoint (redGateCoboundary N s ω)`
on each reduced coordinate block. -/
theorem redRestrictedLaplacian_klayer_apply {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) :
    let Lω := (redGateCoboundary N s).adjoint (redGateCoboundary N s ω)
    (∀ j : Fin k, Lω (.rw j.castSucc) =
      redGateCoboundary N s ω (.rw j.castSucc) +
        gateLinear (s j) (gateLinear (s j) (ω (.rw j.castSucc)) - ω (.ra j))) ∧
    Lω (.rw (Fin.last k)) = redGateCoboundary N s ω (.rw (Fin.last k)) ∧
    (∀ ℓ : Fin k, Lω (.ra ℓ) =
      (ω (.ra ℓ) - gateLinear (s ℓ) (ω (.rw ℓ.castSucc))) +
        castEuclid (congrArg N.widths (Fin.castSucc_succ ℓ))
          (toEuclideanLinear (N.weights ℓ.succ)ᵀ
            (WithLp.toLp 2 (N.weights ℓ.succ *ᵥ (ω (.ra ℓ)).ofLp) - ω (.rw ℓ.succ)))) := by
  let Lω := (redGateCoboundary N s).adjoint (redGateCoboundary N s ω)
  have hinner : ∀ η : ReducedFreeCoords N.widths, inner ℝ η Lω =
      (∑ ℓ : Fin (k + 1), inner ℝ (redGateCoboundary N s η (.rw ℓ))
        (redGateCoboundary N s ω (.rw ℓ))) +
      (∑ ℓ : Fin k, inner ℝ (redGateCoboundary N s η (.ra ℓ))
        (redGateCoboundary N s ω (.ra ℓ))) := fun η ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, sum_reducedEdge']
  have hrw_single : ∀ (ℓ₀ : Fin (k + 1)) (v : EuclideanSpace ℝ (Fin (N.widths ℓ₀.succ))),
      let η : ReducedFreeCoords N.widths :=
        mkReducedFreeCoords (fun ℓ ↦ if h : ℓ = ℓ₀ then h ▸ v else 0) (fun _ ↦ 0)
      inner ℝ v (Lω (.rw ℓ₀)) = inner ℝ v (redGateCoboundary N s ω (.rw ℓ₀)) +
        ∑ ℓ : Fin k, if h : ℓ.castSucc = ℓ₀ then
          inner ℝ (h ▸ v : EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc.succ)))
            (-gateLinear (s ℓ) (redGateCoboundary N s ω (.ra ℓ))) else 0 := by
    intro ℓ₀ v η
    have hη_L : inner ℝ η Lω = inner ℝ v (Lω (.rw ℓ₀)) := by
      rw [PiLp.inner_apply, sum_reducedEdge',
        Finset.sum_eq_single ℓ₀ (fun ℓ _ hℓ ↦ by simp [η, hℓ])
          (fun h ↦ absurd (Finset.mem_univ ℓ₀) h),
        Finset.sum_eq_zero (fun ℓ _ ↦ by simp [η]), add_zero]; simp [η]
    have hrw_s : (∑ ℓ : Fin (k + 1), inner ℝ (redGateCoboundary N s η (.rw ℓ))
        (redGateCoboundary N s ω (.rw ℓ))) = inner ℝ v (redGateCoboundary N s ω (.rw ℓ₀)) := by
      have hterm : ∀ ℓ : Fin (k + 1), redGateCoboundary N s η (.rw ℓ) = η (.rw ℓ) := fun ℓ ↦ by
        induction ℓ using Fin.cases with
        | zero => rw [redGateCoboundary_rw_zero]
        | succ j => simp [redGateCoboundary_rw_succ, η]
      simp_rw [hterm]; rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hℓ ↦ by simp [η, hℓ])
        (fun h ↦ absurd (Finset.mem_univ ℓ₀) h)]; simp [η]
    have hra_s : (∑ ℓ : Fin k, inner ℝ (redGateCoboundary N s η (.ra ℓ))
        (redGateCoboundary N s ω (.ra ℓ))) =
        ∑ ℓ : Fin k, if h : ℓ.castSucc = ℓ₀ then
          inner ℝ (h ▸ v : EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc.succ)))
            (-gateLinear (s ℓ) (redGateCoboundary N s ω (.ra ℓ))) else 0 := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hηa : η (.ra ℓ) = 0 := by simp [η]
      rw [redGateCoboundary_ra, hηa, zero_sub]
      by_cases h : ℓ.castSucc = ℓ₀
      · subst h; simp only [↓reduceDIte, η, mkReducedFreeCoords_rw, inner_neg_left, inner_neg_right]
        change -inner ℝ ((gateLinear (s ℓ)).toContinuousLinearMap v) _ =
          -inner ℝ v ((gateLinear (s ℓ)).toContinuousLinearMap _)
        rw [← ContinuousLinearMap.adjoint_inner_right, gateLinear_adjoint]
      · simp [η, h]
    rw [← hη_L, hinner η, hrw_s, hra_s]
  refine ⟨fun j ↦ ext_inner_left ℝ fun v ↦ ?_, ext_inner_left ℝ fun v ↦ ?_,
    fun ℓ ↦ ext_inner_left ℝ fun v ↦ ?_⟩
  · have h := hrw_single j.castSucc v
    rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [Fin.castSucc_inj.ne.mpr hm])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)] at h
    rw [dite_eq_left (rfl : j.castSucc = j.castSucc)] at h
    rw [h, inner_add_right, redGateCoboundary_ra, ← map_neg, neg_sub]
  · have h := hrw_single (Fin.last k) v
    have h0 : (∑ ℓ : Fin k, if h' : ℓ.castSucc = Fin.last k then
        inner ℝ (h' ▸ v : EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc.succ)))
          (-gateLinear (s ℓ) (redGateCoboundary N s ω (.ra ℓ))) else 0) = 0 :=
      Finset.sum_eq_zero fun ℓ _ ↦
        dite_eq_right (Fin.castSucc_lt_last ℓ).ne
    rw [h, h0, add_zero]
  · let η : ReducedFreeCoords N.widths :=
      mkReducedFreeCoords (fun _ ↦ 0) (fun m ↦ if h : m = ℓ then h ▸ v else 0)
    have hη_L : inner ℝ η Lω = inner ℝ v (Lω (.ra ℓ)) := by
      rw [PiLp.inner_apply, sum_reducedEdge', Finset.sum_eq_zero (fun m _ ↦ by simp [η]),
        zero_add, Finset.sum_eq_single ℓ (fun m _ hm ↦ by simp [η, hm])
          (fun h ↦ absurd (Finset.mem_univ ℓ) h)]; simp [η]
    have hrw_s : (∑ m : Fin (k + 1), inner ℝ (redGateCoboundary N s η (.rw m))
        (redGateCoboundary N s ω (.rw m))) =
        inner ℝ v (castEuclid (congrArg N.widths (Fin.castSucc_succ ℓ))
          (toEuclideanLinear (N.weights ℓ.succ)ᵀ
            (WithLp.toLp 2 (N.weights ℓ.succ *ᵥ (ω (.ra ℓ)).ofLp) - ω (.rw ℓ.succ)))) := by
      rw [Finset.sum_eq_single ℓ.succ]
      · have hηs : η (.rw ℓ.succ) = 0 := by simp [η]
        have hηℓ : η (.ra ℓ) = v := by simp [η]
        rw [redGateCoboundary_rw_succ, redGateCoboundary_rw_succ, hηs, zero_sub, hηℓ,
          toEuclideanLinear_eq_mulVec, inner_neg_left, ← inner_neg_right, neg_sub]
        have hadj : inner ℝ ((toEuclideanLinear (N.weights ℓ.succ)).toContinuousLinearMap v)
            (WithLp.toLp 2 (N.weights ℓ.succ *ᵥ (ω (.ra ℓ)).ofLp) - ω (.rw ℓ.succ)) =
            inner ℝ v (toEuclideanLinear (N.weights ℓ.succ)ᵀ
              (WithLp.toLp 2 (N.weights ℓ.succ *ᵥ (ω (.ra ℓ)).ofLp) - ω (.rw ℓ.succ))) := by
          rw [← ContinuousLinearMap.adjoint_inner_right, toEuclideanLinear_adjoint]; rfl
        rw [show inner ℝ (toEuclideanLinear (N.weights ℓ.succ) v) _ = inner ℝ v _ from hadj,
          inner_castEuclid_right]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, castEuclid_ofLp]
        exact Fintype.sum_equiv (finCongr (congrArg N.widths (Fin.castSucc_succ ℓ)).symm) _ _
          fun i ↦ rfl
      · intro m _ hm; induction m using Fin.cases with
        | zero => simp [redGateCoboundary_rw_zero, η]
        | succ j =>
            have hj : j ≠ ℓ := fun h ↦ hm (by subst h; rfl)
            simp [redGateCoboundary_rw_succ, η, hj]
      · exact fun h ↦ absurd (Finset.mem_univ ℓ.succ) h
    have hra_s : (∑ m : Fin k, inner ℝ (redGateCoboundary N s η (.ra m))
        (redGateCoboundary N s ω (.ra m))) =
        inner ℝ v (ω (.ra ℓ) - gateLinear (s ℓ) (ω (.rw ℓ.castSucc))) := by
      rw [Finset.sum_eq_single ℓ]
      · simp [redGateCoboundary_ra, η]
      · intro m _ hm; simp [redGateCoboundary_ra, η, hm]
      · exact fun h ↦ absurd (Finset.mem_univ ℓ) h
    rw [← hη_L, hinner η, hrw_s, hra_s, inner_add_right, add_comm]

/-- Single-hidden-layer specialization of `redRestrictedLaplacian_klayer_apply` giving the
explicit coordinatewise reduced Laplacian action. -/
theorem redRestrictedLaplacian_1layer_apply (N : ReLUNetwork 1) (s : GatePattern N.widths)
    (ω : ReducedFreeCoords N.widths) :
    let Lω := (redGateCoboundary N s).adjoint (redGateCoboundary N s ω)
    Lω (.rw 0) = ω (.rw 0) +
        castEuclid (congrArg N.widths (congrArg Fin.succ (Fin.castSucc_zero (n := 1))))
          (gateLinear (s 0) (gateLinear (s 0) (ω (.rw (0 : Fin 1).castSucc)) - ω (.ra 0))) ∧
      Lω (.ra 0) = (ω (.ra 0) - gateLinear (s 0) (ω (.rw (0 : Fin 1).castSucc))) +
        castEuclid (congrArg N.widths (Fin.castSucc_succ (0 : Fin 1)))
          (toEuclideanLinear (N.weights 1)ᵀ
            (WithLp.toLp 2 (N.weights 1 *ᵥ (ω (.ra 0)).ofLp) - ω (.rw 1))) ∧
      Lω (.rw 1) = ω (.rw 1) - WithLp.toLp 2 (N.weights 1 *ᵥ (ω (.ra 0)).ofLp) := by
  have ⟨h0, hlast, ha⟩ := redRestrictedLaplacian_klayer_apply N s ω
  refine ⟨?_, ?_, ?_⟩
  · have h := h0 0; change _ = redGateCoboundary N s ω (.rw 0) + _ at h
    rw [redGateCoboundary_rw_zero] at h
    simpa only [Fin.castSucc_zero, castEuclid_rfl] using h
  · have ha0 := ha 0
    change _ = _ + castEuclid _ (toEuclideanLinear (N.weights (0 : Fin 1).succ)ᵀ _) at ha0
    exact (by simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one] using ha0 :
      (redGateCoboundary N s).adjoint (redGateCoboundary N s ω) (.ra 0) = _)
  · change _ = redGateCoboundary N s ω (.rw (0 : Fin 1).succ) at hlast
    rwa [redGateCoboundary_rw_succ] at hlast

private lemma extractReducedFreeCoords_orthogonalProjectionOnto {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (u : ZeroCochain (vertexStalk widths)) :
    extractReducedFreeCoords widths
      (((reducedFreeSubspace widths).orthogonalProjectionOnto u :
        reducedFreeSubspace widths) : ZeroCochain (vertexStalk widths)) =
      extractReducedFreeCoords widths u := by
  have hmem := reducedFreeInclude_mem_subspace widths (extractReducedFreeCoords widths u)
  have horth : u - reducedFreeInclude widths (extractReducedFreeCoords widths u) ∈
      (reducedFreeSubspace widths)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro y hy
    have hy_eq := reducedFreeSubspace_mem_eq_include ⟨y, hy⟩; change y = _ at hy_eq
    rw [hy_eq, ZeroCochain.inner_eq_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_; cases v with
    | vx => simp | vz ℓ => simp
    | va ℓ =>
        simp only [reducedFreeInclude_va, PiLp.sub_apply]
        rw [← projFirstLinear_adjoint_apply, ContinuousLinearMap.adjoint_inner_left]; simp
    | vy => simp
  have hcoe : (((reducedFreeSubspace widths).orthogonalProjectionOnto u :
      reducedFreeSubspace widths) : ZeroCochain (vertexStalk widths)) =
      reducedFreeInclude widths (extractReducedFreeCoords widths u) := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  rw [hcoe, extractReducedFreeCoords_reducedFreeInclude]

private lemma inner_extractReducedFreeCoords_laplacian (N : ReLUNetwork 1)
    (s : GatePattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (η : ReducedFreeCoords N.widths) :
    inner ℝ η (extractReducedFreeCoords N.widths
        ((gateNeuralSheaf N s 0).laplacian (reducedBoundaryCochain N.widths xIn 0))) =
      inner ℝ (η (.rw 0)) (-(WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0)) +
      inner ℝ (η (.ra 0)) (toEuclideanLinear (N.weights 1)ᵀ (N.biases 1)) +
      inner ℝ (η (.rw 1)) (-N.biases 1) := by
  let F := gateNeuralSheaf N s 0
  let u := reducedBoundaryCochain N.widths xIn 0
  let P := (reducedFreeSubspace N.widths).orthogonalProjectionOnto (F.laplacian u)
  let η' : reducedFreeSubspace N.widths :=
    ⟨reducedFreeInclude N.widths η, reducedFreeInclude_mem_subspace N.widths η⟩
  have hinner_aux : inner ℝ η (extractReducedFreeCoords N.widths (F.laplacian u)) =
      inner ℝ (reducedFreeInclude N.widths η) (F.laplacian u) := by
    rw [← extractReducedFreeCoords_orthogonalProjectionOnto N.widths (F.laplacian u),
      ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left η' (F.laplacian u)]
    change inner ℝ η (extractReducedFreeCoords N.widths (P : ZeroCochain _)) =
      inner ℝ (reducedFreeInclude N.widths η) (P : ZeroCochain _)
    conv_rhs =>
      rw [reducedFreeSubspace_mem_eq_include P, (reducedFreeInclude N.widths).inner_map_map]
  have h0 : (F.coboundary u) (.ew 0) =
      -(WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0) := by
    rw [coboundary_gateNeuralSheaf_ew_zero]; simp [u, extWeightLinear_extVec_ones]
  have h1 : (F.coboundary u) (.ew 1) = -N.biases 1 := by
    change (F.coboundary u) (.ew (0 : Fin 1).succ) = -N.biases 1
    rw [coboundary_gateNeuralSheaf_ew_succ]; simp [u, extWeightLinear_extVec_ones]
  have ha : (F.coboundary u) (.ea 0) = 0 := by rw [coboundary_gateNeuralSheaf_ea]; simp [u]
  have hy : (F.coboundary u) .ey = 0 := by rw [coboundary_gateNeuralSheaf_ey]; simp [u]
  rw [hinner_aux, F.inner_laplacian_right (reducedFreeInclude N.widths η) u,
    OneCochain.inner_eq_sum, sum_neuralEdge', Fin.sum_univ_two, Fin.sum_univ_one, h0, h1, ha,
    hy, inner_zero_right, inner_zero_right, add_zero, add_zero]
  have hη0 : (F.coboundary (reducedFreeInclude N.widths η)) (.ew 0) = η (.rw 0) := by
    rw [← redGateCoboundary_apply_edge N s η (.rw 0), redGateCoboundary_rw_zero]
  have hη1 : (F.coboundary (reducedFreeInclude N.widths η)) (.ew 1) =
      η (.rw 1) - WithLp.toLp 2 (N.weights 1 *ᵥ (η (.ra 0)).ofLp) := by
    change (F.coboundary (reducedFreeInclude N.widths η))
      (ReducedEdge.rw (0 : Fin 1).succ).toNeuralEdge = _
    rw [← redGateCoboundary_apply_edge N s η (.rw (0 : Fin 1).succ), redGateCoboundary_rw_succ]
    rfl
  rw [hη0, hη1, inner_sub_left]
  have hadj : inner ℝ (WithLp.toLp 2 (N.weights 1 *ᵥ (η (.ra 0)).ofLp)) (-N.biases 1) =
      -inner ℝ (η (.ra 0)) (toEuclideanLinear (N.weights 1)ᵀ (N.biases 1)) := by
    rw [toEuclideanLinear_eq_mulVec]
    change inner ℝ ((toEuclideanLinear (N.weights 1)).toContinuousLinearMap (η (.ra 0)))
      (-N.biases 1) = _
    rw [← ContinuousLinearMap.adjoint_inner_right, toEuclideanLinear_adjoint, map_neg,
      inner_neg_right]; rfl
  rw [hadj]; ring

/-- Coordinatewise dynamics of the single-hidden-layer (`k = 1`) reduced restricted Laplacian plus
inhomogeneous boundary forcing from `xIn` and `biases`. -/
theorem coord_dynamics_1layer_eq (N : ReLUNetwork 1) (σ : ActPattern N.widths)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : ReducedFreeCoords N.widths) :
    let LΩ := (redGateCoboundary N (boolToGatePattern σ)).adjoint
      (redGateCoboundary N (boolToGatePattern σ) ω)
    let f := extractReducedFreeCoords N.widths
      (((gateNeuralSheaf N (boolToGatePattern σ) 0).restrictedLaplacianOp
          (reducedFreeSubspace N.widths)
          ⟨reducedFreeInclude N.widths ω, reducedFreeInclude_mem_subspace N.widths ω⟩ :
            reducedFreeSubspace N.widths) : ZeroCochain (vertexStalk N.widths)) +
      extractReducedFreeCoords N.widths
        (((reducedFreeSubspace N.widths).orthogonalProjectionOnto
          ((gateNeuralSheaf N (boolToGatePattern σ) 0).laplacian
            (reducedBoundaryCochain N.widths xIn 0)) :
              reducedFreeSubspace N.widths) : ZeroCochain (vertexStalk N.widths))
    f (.rw 0) = LΩ (.rw 0) - (WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0) ∧
      f (.ra 0) = LΩ (.ra 0) +
        castEuclid (congrArg N.widths (Fin.castSucc_succ (0 : Fin 1)))
          (toEuclideanLinear (N.weights 1)ᵀ (N.biases 1)) ∧
      f (.rw 1) = LΩ (.rw 1) - N.biases 1 := by
  let s := boolToGatePattern σ
  let b := extractReducedFreeCoords N.widths
    ((gateNeuralSheaf N s 0).laplacian (reducedBoundaryCochain N.widths xIn 0))
  have hb0 : b (.rw 0) = -(WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0) :=
    ext_inner_left ℝ fun v ↦ by
      let z : ∀ ℓ : Fin 2, EuclideanSpace ℝ (Fin (N.widths ℓ.succ)) :=
        fun ℓ ↦ if h : ℓ = 0 then h ▸ v else 0
      let η := mkReducedFreeCoords z (fun _ ↦ 0)
      have hb := inner_extractReducedFreeCoords_laplacian N s xIn η
      rw [PiLp.inner_apply, sum_reducedEdge', Fin.sum_univ_two, Fin.sum_univ_one] at hb
      simpa [b, η, z] using hb
  have hba : b (.ra 0) = castEuclid (congrArg N.widths (Fin.castSucc_succ (0 : Fin 1)))
      (toEuclideanLinear (N.weights 1)ᵀ (N.biases 1)) :=
    ext_inner_left ℝ fun v ↦ by
      let a : ∀ ℓ : Fin 1, EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc.succ)) :=
        fun ℓ ↦ if h : ℓ = 0 then h ▸ v else 0
      let η := mkReducedFreeCoords (fun _ ↦ 0) a
      have hb := inner_extractReducedFreeCoords_laplacian N s xIn η
      rw [PiLp.inner_apply, sum_reducedEdge', Fin.sum_univ_two, Fin.sum_univ_one] at hb
      simpa [b, η, a] using hb
  have hb1 : b (.rw 1) = -N.biases 1 :=
    ext_inner_left ℝ fun v ↦ by
      let z : ∀ ℓ : Fin 2, EuclideanSpace ℝ (Fin (N.widths ℓ.succ)) :=
        fun ℓ ↦ if h : ℓ = 1 then h ▸ v else 0
      let η := mkReducedFreeCoords z (fun _ ↦ 0)
      have hb := inner_extractReducedFreeCoords_laplacian N s xIn η
      rw [PiLp.inner_apply, sum_reducedEdge', Fin.sum_univ_two, Fin.sum_univ_one] at hb
      simpa [b, η, z] using hb
  dsimp only
  rw [← redGateCoboundary_adjoint_comp_self, extractReducedFreeCoords_orthogonalProjectionOnto]
  refine ⟨?_, ?_, ?_⟩
  · change ((redGateCoboundary N s).adjoint (redGateCoboundary N s ω) (.rw 0)) + b (.rw 0) = _
    rw [hb0, sub_eq_add_neg]
  · change ((redGateCoboundary N s).adjoint (redGateCoboundary N s ω) (.ra 0)) + b (.ra 0) = _
    rw [hba]
  · change ((redGateCoboundary N s).adjoint (redGateCoboundary N s ω) (.rw 1)) + b (.rw 1) = _
    rw [hb1, sub_eq_add_neg]

/-- Index type grouping reduced coordinates into layer blocks `(z^{(ℓ)}, a^{(ℓ)})` (`ℓ : Fin k`)
and final pre-activation block `z^{(k+1)}`. -/
abbrev LayerBlockIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) : Type :=
  (Σ ℓ : Fin k, Fin (widths ℓ.castSucc.succ) ⊕ Fin (widths ℓ.castSucc.succ)) ⊕
    Fin (widths (Fin.last (k + 1)))

/-- Equivalence between `RedEdgeIdx widths` and `LayerBlockIdx widths`. -/
def redToLayerBlockEquiv {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    RedEdgeIdx widths ≃ LayerBlockIdx widths where
  toFun
    | ⟨.rw ℓ, i⟩ =>
        Fin.lastCases (motive := fun ℓ : Fin (k + 1) ↦ Fin (widths ℓ.succ) → LayerBlockIdx widths)
          (fun i ↦ Sum.inr i) (fun ℓ' i ↦ Sum.inl ⟨ℓ', Sum.inl i⟩) ℓ i
    | ⟨.ra ℓ, i⟩ => Sum.inl ⟨ℓ, Sum.inr i⟩
  invFun
    | Sum.inl ⟨ℓ, Sum.inl i⟩ => ⟨.rw ℓ.castSucc, i⟩
    | Sum.inl ⟨ℓ, Sum.inr i⟩ => ⟨.ra ℓ, i⟩
    | Sum.inr i => ⟨.rw (Fin.last k), i⟩
  left_inv x := by
    rcases x with ⟨e, i⟩; cases e with
    | rw ℓ => induction ℓ using Fin.lastCases with | last => simp | cast _ => simp
    | ra _ => rfl
  right_inv y := by rcases y with (⟨ℓ, i | i⟩ | i) <;> simp

/-- Diagonal block `A_ℓ(s)` of the continuous-gate reduced restricted Laplacian. -/
noncomputable def gateBlockDiagA {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ℓ : Fin k) :
    Matrix (Fin (N.widths ℓ.castSucc.succ) ⊕ Fin (N.widths ℓ.castSucc.succ))
      (Fin (N.widths ℓ.castSucc.succ) ⊕ Fin (N.widths ℓ.castSucc.succ)) ℝ :=
  Matrix.fromBlocks (1 + (gateDiagMatrix (s ℓ))ᵀ * gateDiagMatrix (s ℓ)) (-(gateDiagMatrix (s ℓ)))
    (-(gateDiagMatrix (s ℓ))) (1 + (N.weights ℓ.succ)ᵀ * N.weights ℓ.succ)

/-- Diagonal block `A_ℓ` for Boolean activation pattern `σ`, where `R² = R`. -/
noncomputable def blockDiagA {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) (ℓ : Fin k) :
    Matrix (Fin (N.widths ℓ.castSucc.succ) ⊕ Fin (N.widths ℓ.castSucc.succ))
      (Fin (N.widths ℓ.castSucc.succ) ⊕ Fin (N.widths ℓ.castSucc.succ)) ℝ :=
  Matrix.fromBlocks (1 + reluDiagMatrix (σ ℓ)) (-reluDiagMatrix (σ ℓ)) (-reluDiagMatrix (σ ℓ))
    (1 + (N.weights ℓ.succ)ᵀ * N.weights ℓ.succ)

/-- Sub-diagonal coupling block `C_{ℓ+1}` between layer `ℓ` and `ℓ + 1`. -/
noncomputable def blockSubC {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin k) {m : ℕ}
    (hm : m = N.widths ℓ.succ.succ) :
    Matrix (Fin m ⊕ Fin m)
      (Fin (N.widths ℓ.castSucc.succ) ⊕ Fin (N.widths ℓ.castSucc.succ)) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun i j ↦ -(N.weights ℓ.succ (hm ▸ i) j)) 0 0

/-- Bottom coupling block `D_{k+1} = (0 | -W^{(k+1)})`. -/
noncomputable def blockEndD {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin (k + 1)) :
    Matrix (Fin (N.widths ℓ.succ))
      (Fin (N.widths ℓ.castSucc) ⊕ Fin (N.widths ℓ.castSucc)) ℝ :=
  Matrix.fromCols 0 (-N.weights ℓ)

private noncomputable def laplacianKLayerMatrixOf {k : ℕ} (N : ReLUNetwork k)
    (A : ∀ ℓ : Fin k,
      Matrix (Fin (N.widths ℓ.castSucc.succ) ⊕ Fin (N.widths ℓ.castSucc.succ))
        (Fin (N.widths ℓ.castSucc.succ) ⊕ Fin (N.widths ℓ.castSucc.succ)) ℝ) :
    Matrix (LayerBlockIdx N.widths) (LayerBlockIdx N.widths) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl ⟨ℓ₁, a₁⟩, Sum.inl ⟨ℓ₂, a₂⟩ =>
        if h : ℓ₁ = ℓ₂ then A ℓ₁ a₁ (h ▸ a₂)
        else if _ : ℓ₁.val = ℓ₂.val + 1 then
          blockSubC N ℓ₂ (by rw [show ℓ₁.castSucc.succ = ℓ₂.succ.succ by ext; simp; omega]) a₁ a₂
        else if _ : ℓ₂.val = ℓ₁.val + 1 then
          (blockSubC N ℓ₁ (by rw [show ℓ₂.castSucc.succ = ℓ₁.succ.succ by ext; simp; omega]))ᵀ
            a₁ a₂
        else 0
    | Sum.inr i₁, Sum.inl ⟨ℓ₂, a₂⟩ =>
        if h : k = ℓ₂.val + 1 then
          blockEndD N (Fin.last k) i₁ (Sum.elim
            (fun x ↦ Sum.inl (Fin.cast (by congr 1; ext; simp [h]) x))
            (fun x ↦ Sum.inr (Fin.cast (by congr 1; ext; simp [h]) x)) a₂)
        else 0
    | Sum.inl ⟨ℓ₁, a₁⟩, Sum.inr i₂ =>
        if h : k = ℓ₁.val + 1 then
          (blockEndD N (Fin.last k))ᵀ (Sum.elim
            (fun x ↦ Sum.inl (Fin.cast (by congr 1; ext; simp [h]) x))
            (fun x ↦ Sum.inr (Fin.cast (by congr 1; ext; simp [h]) x)) a₁) i₂
        else 0
    | Sum.inr i₁, Sum.inr i₂ => if i₁ = i₂ then 1 else 0

/-- Block-tridiagonal continuous-gate reduced Laplacian matrix on `LayerBlockIdx N.widths`. -/
noncomputable def gateLaplacianKLayerMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : Matrix (LayerBlockIdx N.widths) (LayerBlockIdx N.widths) ℝ :=
  laplacianKLayerMatrixOf N (gateBlockDiagA N s)

/-- Block-tridiagonal reduced Laplacian matrix on `LayerBlockIdx N.widths` for Boolean `σ`. -/
noncomputable def laplacianKLayerMatrix {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    Matrix (LayerBlockIdx N.widths) (LayerBlockIdx N.widths) ℝ :=
  laplacianKLayerMatrixOf N (blockDiagA N σ)

/-- Specialization of `gateLaplacianKLayerMatrix` to `boolToGatePattern σ` equals
`laplacianKLayerMatrix`. -/
theorem gateLaplacianKLayerMatrix_boolToGatePattern {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) :
    gateLaplacianKLayerMatrix N (boolToGatePattern σ) = laplacianKLayerMatrix N σ := by
  ext r c; rcases r with (⟨ℓ₁, a₁⟩ | i₁) <;> rcases c with (⟨ℓ₂, a₂⟩ | i₂) <;>
    simp only [gateLaplacianKLayerMatrix, laplacianKLayerMatrix, laplacianKLayerMatrixOf,
      Matrix.of_apply]
  split_ifs with h
  · subst h; rcases a₁ with i₁ | i₁ <;> rcases a₂ with i₂ | i₂ <;>
      simp [gateBlockDiagA, blockDiagA, gateDiagMatrix_boolToGatePattern]
  all_goals rfl

private lemma inner_redGateCoboundary_basis_eq {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (e₁ e₂ : ReducedEdge k)
    (i₁ : EdgeStalkIdx N.widths e₁.toNeuralEdge) (i₂ : EdgeStalkIdx N.widths e₂.toNeuralEdge) :
    redRestrictedLaplacianMatrix N s ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ =
      inner ℝ (redGateCoboundary N s (redBasis e₁ i₁))
        (redGateCoboundary N s (redBasis e₂ i₂)) := by
  have h := congrArg (fun v : EuclideanSpace ℝ (RedEdgeIdx N.widths) ↦ v.ofLp ⟨e₁, i₁⟩)
    (redRestrictedLaplacianMatrix_toEuclideanLin N s (redBasis e₂ i₂))
  have hL : (Matrix.toEuclideanLin (redRestrictedLaplacianMatrix N s)
      (redCoordsToEuclidean N.widths (redBasis e₂ i₂))).ofLp ⟨e₁, i₁⟩ =
      redRestrictedLaplacianMatrix N s ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ := by
    rw [redBasis, LinearIsometryEquiv.apply_symm_apply, Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  rw [← hL, h, redCoordsToEuclidean_apply, ← ContinuousLinearMap.adjoint_inner_right]
  refine Eq.symm ?_
  rw [PiLp.inner_apply, sum_reducedEdge']
  have h1 : ∀ ℓ : Fin (k + 1), inner ℝ (redBasis e₁ i₁ (.rw ℓ))
      ((redGateCoboundary N s).adjoint (redGateCoboundary N s (redBasis e₂ i₂)) (.rw ℓ)) =
      if h : e₁ = .rw ℓ then
        (((redGateCoboundary N s).adjoint (redGateCoboundary N s (redBasis e₂ i₂))) (.rw ℓ)).ofLp
          (h ▸ i₁)
      else 0 := fun ℓ ↦ by
    by_cases h : e₁ = .rw ℓ
    · subst h; simp [PiLp.inner_apply, redBasis_same_ofLp]
    · simp [h, redBasis_ne (Ne.symm h)]
  have h2 : ∀ ℓ : Fin k, inner ℝ (redBasis e₁ i₁ (.ra ℓ))
      ((redGateCoboundary N s).adjoint (redGateCoboundary N s (redBasis e₂ i₂)) (.ra ℓ)) =
      if h : e₁ = .ra ℓ then
        (((redGateCoboundary N s).adjoint (redGateCoboundary N s (redBasis e₂ i₂))) (.ra ℓ)).ofLp
          (h ▸ i₁)
      else 0 := fun ℓ ↦ by
    by_cases h : e₁ = .ra ℓ
    · subst h; simp [PiLp.inner_apply, redBasis_same_ofLp]
    · simp [h, redBasis_ne (Ne.symm h)]
  simp_rw [h1, h2]; cases e₁ with
  | rw ℓ₁ =>
      rw [Finset.sum_eq_single ℓ₁ (fun ℓ _ hℓ ↦ dite_eq_right (fun h ↦ hℓ (by cases h; rfl)))
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_zero (fun ℓ _ ↦ dite_eq_right (fun h ↦ by cases h)), add_zero,
        dite_eq_left rfl]
  | ra ℓ₁ =>
      rw [Finset.sum_eq_zero (fun ℓ _ ↦ dite_eq_right (fun h ↦ by cases h)), zero_add,
        Finset.sum_eq_single ℓ₁ (fun ℓ _ hℓ ↦ dite_eq_right (fun h ↦ hℓ (by cases h; rfl)))
        (fun h ↦ absurd (Finset.mem_univ _) h), dite_eq_left rfl]

private lemma redGateCoboundary_redBasis_rw {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ℓ₀ : Fin (k + 1)) (i₀ : Fin (N.widths ℓ₀.succ)) :
    (∀ ℓ : Fin (k + 1), redGateCoboundary N s (redBasis (.rw ℓ₀) i₀) (.rw ℓ) =
      if h : ℓ = ℓ₀ then h ▸ EuclideanSpace.single i₀ (1 : ℝ) else 0) ∧
    (∀ ℓ : Fin k, redGateCoboundary N s (redBasis (.rw ℓ₀) i₀) (.ra ℓ) =
      if h : ℓ.castSucc = ℓ₀ then -gateLinear (s ℓ) (h ▸ EuclideanSpace.single i₀ (1 : ℝ))
      else 0) := by
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · have hstep : redGateCoboundary N s (redBasis (.rw ℓ₀) i₀) (.rw ℓ) =
        redBasis (.rw ℓ₀) i₀ (.rw ℓ) := by
      induction ℓ using Fin.cases with
      | zero => rw [redGateCoboundary_rw_zero]
      | succ j =>
          rw [redGateCoboundary_rw_succ, redBasis_ne (e₁ := .ra j) (fun h ↦ by cases h)]
          simp
    rw [hstep]; by_cases h : ℓ = ℓ₀
    · subst h; rw [dite_eq_left rfl]; ext j; simp [redBasis_same_ofLp, EuclideanSpace.single]
    · rw [dite_eq_right h, redBasis_ne (fun h' ↦ h (by cases h'; rfl))]
  · rw [redGateCoboundary_ra, redBasis_ne (e₁ := .ra ℓ) (fun h ↦ by cases h), zero_sub]
    by_cases h : ℓ.castSucc = ℓ₀
    · subst h; rw [dite_eq_left rfl]; congr 2; ext j
      simp [redBasis_same_ofLp, EuclideanSpace.single]
    · rw [dite_eq_right h, redBasis_ne (fun h' ↦ h (by cases h'; rfl)), map_zero, neg_zero]

private lemma redGateCoboundary_redBasis_ra {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ℓ₀ : Fin k) (i₀ : Fin (N.widths ℓ₀.castSucc.succ)) :
    (∀ ℓ : Fin (k + 1), redGateCoboundary N s (redBasis (.ra ℓ₀) i₀) (.rw ℓ) =
      if h : ℓ = ℓ₀.succ then
        h ▸ -(WithLp.toLp 2 (N.weights ℓ₀.succ *ᵥ (EuclideanSpace.single i₀ (1 : ℝ)).ofLp))
      else 0) ∧
    (∀ ℓ : Fin k, redGateCoboundary N s (redBasis (.ra ℓ₀) i₀) (.ra ℓ) =
      if h : ℓ = ℓ₀ then h ▸ EuclideanSpace.single i₀ (1 : ℝ) else 0) := by
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · induction ℓ using Fin.cases with
    | zero =>
        rw [redGateCoboundary_rw_zero, redBasis_ne (e₁ := .rw 0) (fun h ↦ by cases h),
          dite_eq_right (Fin.succ_ne_zero ℓ₀).symm]
    | succ j =>
        rw [redGateCoboundary_rw_succ, redBasis_ne (e₁ := .rw j.succ) (fun h ↦ by cases h),
          zero_sub]
        by_cases h : j = ℓ₀
        · subst h; rw [dite_eq_left rfl]; congr 2; ext x
          simp only [Matrix.mulVec, dotProduct, redBasis_same_ofLp, EuclideanSpace.single,
            PiLp.single_apply]
        · rw [dite_eq_right (fun h' ↦ h (Fin.succ_inj.mp h')),
            redBasis_ne (fun h' ↦ h (by cases h'; rfl))]; simp
  · rw [redGateCoboundary_ra, redBasis_ne (e₁ := .rw ℓ.castSucc) (fun h ↦ by cases h), map_zero,
      sub_zero]
    by_cases h : ℓ = ℓ₀
    · subst h; rw [dite_eq_left rfl]; ext j; simp [redBasis_same_ofLp, EuclideanSpace.single]
    · rw [dite_eq_right h, redBasis_ne (fun h' ↦ h (by cases h'; rfl))]

private lemma inner_single_single {m : ℕ} (i₁ i₂ : Fin m) :
    inner ℝ (EuclideanSpace.single i₁ (1 : ℝ)) (EuclideanSpace.single i₂ (1 : ℝ)) =
      if i₁ = i₂ then (1 : ℝ) else 0 := by
  rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]

private lemma inner_gate_single_single {m : ℕ} (t : Fin m → ℝ) (i₁ i₂ : Fin m) :
    inner ℝ (-gateLinear t (EuclideanSpace.single i₁ (1 : ℝ)))
        (-gateLinear t (EuclideanSpace.single i₂ (1 : ℝ))) =
      if i₁ = i₂ then t i₁ * t i₁ else 0 := by
  rw [inner_neg_neg, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial,
    gateLinear_apply, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single i₁ (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : i₁ = i₂
  · subst h; simp
  · simp [h]

private lemma inner_single_neg_gate {m : ℕ} (t : Fin m → ℝ) (i₁ i₂ : Fin m) :
    inner ℝ (EuclideanSpace.single i₁ (1 : ℝ))
        (-gateLinear t (EuclideanSpace.single i₂ (1 : ℝ))) =
      if i₁ = i₂ then -t i₁ else 0 := by
  rw [inner_neg_right, EuclideanSpace.inner_single_left]
  simp [gateLinear_apply, EuclideanSpace.single]; split_ifs with h <;> simp [h]

private lemma inner_weights_single_single {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin k)
    (i₁ i₂ : Fin (N.widths ℓ.castSucc.succ)) :
    inner ℝ (-(WithLp.toLp 2 (N.weights ℓ.succ *ᵥ (EuclideanSpace.single i₁ (1 : ℝ)).ofLp)))
        (-(WithLp.toLp 2 (N.weights ℓ.succ *ᵥ (EuclideanSpace.single i₂ (1 : ℝ)).ofLp))) =
      ((N.weights ℓ.succ)ᵀ * N.weights ℓ.succ) i₁ i₂ := by
  rw [inner_neg_neg, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmul : ∀ i, (N.weights ℓ.succ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) r =
      N.weights ℓ.succ r i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hmul i₁, hmul i₂]; ring

private lemma inner_weights_single_cast {k : ℕ} (N : ReLUNetwork k) (ℓ₁ : Fin k)
    {ℓ₂ : Fin (k + 1)} (h : ℓ₂ = ℓ₁.succ) (i₁ : Fin (N.widths ℓ₁.castSucc.succ))
    (i₂ : Fin (N.widths ℓ₂.succ)) :
    inner ℝ (-(WithLp.toLp 2 (N.weights ℓ₁.succ *ᵥ (EuclideanSpace.single i₁ (1 : ℝ)).ofLp)))
        (h ▸ (EuclideanSpace.single i₂ (1 : ℝ) : EuclideanSpace ℝ (Fin (N.widths ℓ₂.succ)))) =
      -(N.weights ℓ₁.succ (Fin.cast (congrArg N.widths (congrArg Fin.succ h)) i₂) i₁) := by
  subst h; rw [inner_neg_left, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul, Matrix.mulVec, dotProduct, EuclideanSpace.single,
    PiLp.single_apply, Fin.cast_refl]
  have hmul : (∑ x, N.weights ℓ₁.succ i₂ x * if x = i₁ then 1 else 0) =
      N.weights ℓ₁.succ i₂ i₁ := by
    refine (Finset.sum_eq_single i₁ (fun x _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  rw [hmul]; rfl

private lemma inner_cast_weights_single {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin k)
    {ℓ' : Fin (k + 1)} (h : ℓ' = ℓ.succ) (i₁ : Fin (N.widths ℓ'.succ))
    (i₂ : Fin (N.widths ℓ.castSucc.succ)) :
    inner ℝ (h ▸ -(WithLp.toLp 2 (N.weights ℓ.succ *ᵥ (EuclideanSpace.single i₂ (1 : ℝ)).ofLp)))
        (EuclideanSpace.single i₁ (1 : ℝ)) =
      -(N.weights ℓ.succ (Fin.cast (congrArg N.widths (congrArg Fin.succ h)) i₁) i₂) := by
  subst h; rw [inner_neg_left, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul, Matrix.mulVec, dotProduct, EuclideanSpace.single,
    PiLp.single_apply, Fin.cast_refl]
  have hmul : (∑ x, N.weights ℓ.succ i₁ x * if x = i₂ then 1 else 0) =
      N.weights ℓ.succ i₁ i₂ := by
    refine (Finset.sum_eq_single i₂ (fun x _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  rw [hmul]; rfl

private lemma sum_inner_dite_rw {k : ℕ} {widths : Fin (k + 2) → ℕ} (ℓ₀ : Fin (k + 1))
    (u : EuclideanSpace ℝ (Fin (widths ℓ₀.succ)))
    (v : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ))) :
    (∑ ℓ : Fin (k + 1), ∑ x, ⟪(if h : ℓ = ℓ₀ then h ▸ u else 0).ofLp x, (v ℓ).ofLp x⟫_ℝ) =
      inner ℝ u (v ℓ₀) := by
  simp_rw [← PiLp.inner_apply]
  rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hℓ ↦ by rw [dite_eq_right hℓ, inner_zero_left])
    (fun h ↦ absurd (Finset.mem_univ _) h), dite_eq_left rfl]

private lemma sum_inner_dite_ra {k : ℕ} {widths : Fin (k + 2) → ℕ} (ℓ₀ : Fin k)
    (u : EuclideanSpace ℝ (Fin (widths ℓ₀.castSucc.succ)))
    (v : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) :
    (∑ ℓ : Fin k, ∑ x, ⟪(if h : ℓ = ℓ₀ then h ▸ u else 0).ofLp x, (v ℓ).ofLp x⟫_ℝ) =
      inner ℝ u (v ℓ₀) := by
  simp_rw [← PiLp.inner_apply]
  rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hℓ ↦ by rw [dite_eq_right hℓ, inner_zero_left])
    (fun h ↦ absurd (Finset.mem_univ _) h), dite_eq_left rfl]

private lemma sum_inner_dite_ra_cast {k : ℕ} {widths : Fin (k + 2) → ℕ} (ℓ₀ : Fin k)
    (u : ∀ ℓ : Fin k, ℓ.castSucc = ℓ₀.castSucc →
      EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)))
    (v : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) :
    (∑ ℓ : Fin k, ∑ x, ⟪(if h : ℓ.castSucc = ℓ₀.castSucc then u ℓ h else 0).ofLp x,
      (v ℓ).ofLp x⟫_ℝ) = inner ℝ (u ℓ₀ rfl) (v ℓ₀) := by
  simp_rw [← PiLp.inner_apply]
  rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hℓ ↦ by
    rw [dite_eq_right (Fin.castSucc_inj.ne.mpr hℓ), inner_zero_left])
    (fun h ↦ absurd (Finset.mem_univ _) h), dite_eq_left rfl]

private lemma diag_transpose_mul_diag {m : ℕ} (t : Fin m → ℝ) (i₁ i₂ : Fin m) :
    ((gateDiagMatrix t)ᵀ * gateDiagMatrix t) i₁ i₂ = if i₁ = i₂ then t i₁ * t i₁ else 0 := by
  simp only [gateDiagMatrix_def, Matrix.diagonal_transpose, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i₁ (fun x _ hx ↦ by simp [hx.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : i₁ = i₂ <;> simp [h]

private lemma fin_cast_eq_rec {m n : ℕ} (h1 h2 : m = n) (i : Fin m) :
    Fin.cast h1 i = h2 ▸ i := by subst h1; rfl

private lemma weights_cast_last_eq {k : ℕ} (N : ReLUNetwork k) {ℓ : Fin k}
    (h : k = ℓ.val + 1) (i₁ : Fin (N.widths (Fin.last (k + 1))))
    (i₂ : Fin (N.widths ℓ.castSucc.succ)) :
    N.weights (Fin.last k) i₁
        (Fin.cast (congrArg N.widths (by ext; simp [h])) i₂) =
      N.weights ℓ.succ (Fin.cast (congrArg N.widths (congrArg Fin.succ
        (Fin.ext (by simp [h]) : Fin.last k = ℓ.succ))) i₁) i₂ := by
  have heq : Fin.last k = ℓ.succ := Fin.ext (by simp [h])
  have hc : (Fin.last k).castSucc = ℓ.castSucc.succ := Fin.ext (by simp [h])
  have hw : ∀ (ℓ' : Fin (k + 1)) (h' : ℓ' = ℓ.succ) (hc' : ℓ'.castSucc = ℓ.castSucc.succ)
      (r : Fin (N.widths ℓ'.succ)) (c : Fin (N.widths ℓ.castSucc.succ)),
      N.weights ℓ' r (Fin.cast (congrArg N.widths hc'.symm) c) =
        N.weights ℓ.succ (Fin.cast (congrArg N.widths (congrArg Fin.succ h')) r) c := by
    intro ℓ' h'; subst h'; intro hc' r c; simp
  exact hw (Fin.last k) heq hc i₁ i₂

private lemma blockEndD_inl {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin (k + 1))
    (i : Fin (N.widths ℓ.succ)) (j : Fin (N.widths ℓ.castSucc)) :
    blockEndD N ℓ i (Sum.inl j) = 0 := by
  simp [blockEndD]

private lemma sum_inner_dite_last_zero_right {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (u : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)))
    (g : ∀ ℓ : Fin k, ℓ.castSucc = Fin.last k →
      EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) :
    (∑ ℓ : Fin k, ∑ x, ⟪(u ℓ).ofLp x,
      (if h : ℓ.castSucc = Fin.last k then g ℓ h else 0).ofLp x⟫_ℝ) = 0 :=
  Finset.sum_eq_zero fun ℓ _ ↦ by
    rw [dite_eq_right (Fin.castSucc_lt_last ℓ).ne]; simp

private lemma sum_inner_dite_last_zero_left {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (g : ∀ ℓ : Fin k, ℓ.castSucc = Fin.last k →
      EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)))
    (v : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) :
    (∑ ℓ : Fin k, ∑ x, ⟪(if h : ℓ.castSucc = Fin.last k then g ℓ h else 0).ofLp x,
      (v ℓ).ofLp x⟫_ℝ) = 0 :=
  Finset.sum_eq_zero fun ℓ _ ↦ by
    rw [dite_eq_right (Fin.castSucc_lt_last ℓ).ne]; simp

/-- Reindexing `redRestrictedLaplacianMatrix N s` by `redToLayerBlockEquiv` yields the
block-tridiagonal matrix `gateLaplacianKLayerMatrix N s`. -/
theorem redRestrictedLaplacianMatrix_reindex_redToLayerBlockEquiv {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) :
    (redRestrictedLaplacianMatrix N s).reindex (redToLayerBlockEquiv N.widths)
        (redToLayerBlockEquiv N.widths) =
      gateLaplacianKLayerMatrix N s := by
  ext r c; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases r with (⟨ℓ₁, i₁ | i₁⟩ | i₁) <;> rcases c with (⟨ℓ₂, i₂ | i₂⟩ | i₂) <;>
    simp only [redToLayerBlockEquiv, Equiv.coe_fn_symm_mk, inner_redGateCoboundary_basis_eq,
      gateLaplacianKLayerMatrix, laplacianKLayerMatrixOf, Matrix.of_apply, PiLp.inner_apply,
      sum_reducedEdge']
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_rw N s ℓ₁.castSucc i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_rw N s ℓ₂.castSucc i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_ra_cast]
    by_cases hℓ : ℓ₁ = ℓ₂
    · subst hℓ; rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl,
        inner_single_single, inner_gate_single_single]
      simp only [gateBlockDiagA, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply,
        diag_transpose_mul_diag]
    · have hne : ℓ₁.castSucc ≠ ℓ₂.castSucc := Fin.castSucc_inj.ne.mpr hℓ
      rw [dite_eq_right hne, dite_eq_right hne, dite_eq_right hℓ, inner_zero_right,
        inner_zero_right, add_zero]
      split_ifs <;> simp [blockSubC]
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_rw N s ℓ₁.castSucc i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_ra N s ℓ₂ i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_ra_cast]
    by_cases hℓ : ℓ₁ = ℓ₂
    · subst hℓ
      rw [dite_eq_right (Fin.castSucc_lt_succ (i := ℓ₁)).ne, dite_eq_left rfl, dite_eq_left rfl,
        inner_zero_right, zero_add, real_inner_comm, inner_single_neg_gate]
      simp only [gateBlockDiagA, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, gateDiagMatrix_def,
        Matrix.diagonal_apply]
      by_cases hi : i₁ = i₂ <;> simp [hi, eq_comm]
    · rw [dite_eq_right hℓ, inner_zero_right, add_zero]
      by_cases h12 : ℓ₁.val = ℓ₂.val + 1
      · have heq : ℓ₁.castSucc = ℓ₂.succ := Fin.ext (by simp [h12])
        rw [dite_eq_left heq, real_inner_comm, inner_cast_weights_single N ℓ₂ heq]
        simp only [dite_eq_right hℓ, dite_eq_left h12, blockSubC, Matrix.fromBlocks_apply₁₂,
          Matrix.of_apply, neg_inj]
        exact congrArg (fun x ↦ N.weights ℓ₂.succ x i₂) (fin_cast_eq_rec _ _ i₁)
      · have hne : ℓ₁.castSucc ≠ ℓ₂.succ := fun h ↦ h12 (by
          have := congrArg Fin.val h; simp at this; omega)
        rw [dite_eq_right hne, inner_zero_right, dite_eq_right hℓ, dite_eq_right h12]
        by_cases h21 : ℓ₂.val = ℓ₁.val + 1 <;> simp [h21, blockSubC]
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_rw N s ℓ₁.castSucc i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_rw N s (Fin.last k) i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_last_zero_right, add_zero,
      dite_eq_right (Fin.castSucc_lt_last ℓ₁).ne, inner_zero_right]
    by_cases hlast : k = ℓ₁.val + 1
    · rw [dite_eq_left hlast, Matrix.transpose_apply, Sum.elim_inl]
      exact (blockEndD_inl N (Fin.last k) i₂ _).symm
    · rw [dite_eq_right hlast]
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_ra N s ℓ₁ i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_rw N s ℓ₂.castSucc i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_ra]
    by_cases hℓ : ℓ₁ = ℓ₂
    · subst hℓ; rw [dite_eq_right (Fin.castSucc_lt_succ (i := ℓ₁)).ne.symm, dite_eq_left rfl,
        dite_eq_left rfl, inner_zero_right, zero_add, inner_single_neg_gate]
      simp [gateBlockDiagA, gateDiagMatrix_def, Matrix.diagonal]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · rw [dite_eq_right (Fin.castSucc_inj.ne.mpr hℓ), inner_zero_right, add_zero]
      by_cases h21 : ℓ₂.val = ℓ₁.val + 1
      · have heq : ℓ₂.castSucc = ℓ₁.succ := Fin.ext (by simp [h21])
        have h12 : ¬ℓ₁.val = ℓ₂.val + 1 := by omega
        rw [dite_eq_left heq.symm, inner_weights_single_cast N ℓ₁ heq]
        simp only [dite_eq_right hℓ, dite_eq_right h12, dite_eq_left h21, blockSubC,
          Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, neg_inj]
        exact congrArg (fun x ↦ N.weights ℓ₁.succ x i₁) (fin_cast_eq_rec _ _ i₂)
      · have hne : ℓ₁.succ ≠ ℓ₂.castSucc := fun h ↦ h21 (by
          have := congrArg Fin.val h; simp at this; omega)
        rw [dite_eq_right hne, inner_zero_right, dite_eq_right hℓ, dite_eq_right h21]
        by_cases h12 : ℓ₁.val = ℓ₂.val + 1 <;> simp [h12, blockSubC]
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_ra N s ℓ₁ i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_ra N s ℓ₂ i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_ra]
    by_cases hℓ : ℓ₁ = ℓ₂
    · subst hℓ; rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl,
        inner_weights_single_single, inner_single_single]
      simp [gateBlockDiagA, Matrix.one_apply, add_comm]
    · rw [dite_eq_right (Fin.succ_inj.ne.mpr hℓ), dite_eq_right hℓ, dite_eq_right hℓ,
        inner_zero_right, inner_zero_right, add_zero]
      split_ifs <;> simp [blockSubC]
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_ra N s ℓ₁ i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_rw N s (Fin.last k) i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_ra,
      dite_eq_right (Fin.castSucc_lt_last ℓ₁).ne, inner_zero_right, add_zero]
    by_cases hlast : k = ℓ₁.val + 1
    · have heq : Fin.last k = ℓ₁.succ := Fin.ext (by simp [hlast])
      rw [dite_eq_left heq.symm, dite_eq_left hlast, inner_weights_single_cast N ℓ₁ heq]
      simp only [blockEndD, Matrix.transpose_apply, Matrix.fromCols_apply_inr, Matrix.neg_apply,
        Sum.elim_inr, neg_inj]
      exact (weights_cast_last_eq N hlast i₂ i₁).symm
    · have hne : ℓ₁.succ ≠ Fin.last k := fun h ↦ hlast (by
        have := congrArg Fin.val h; simp at this; omega)
      rw [dite_eq_right hne, dite_eq_right hlast, inner_zero_right]
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_rw N s (Fin.last k) i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_rw N s ℓ₂.castSucc i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_last_zero_left, add_zero,
      dite_eq_right (Fin.castSucc_lt_last ℓ₂).ne.symm, inner_zero_right]
    by_cases hlast : k = ℓ₂.val + 1 <;> simp [hlast, blockEndD]
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_rw N s (Fin.last k) i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_ra N s ℓ₂ i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_last_zero_left, add_zero]
    by_cases hlast : k = ℓ₂.val + 1
    · have heq : Fin.last k = ℓ₂.succ := Fin.ext (by simp [hlast])
      rw [dite_eq_left heq, dite_eq_left hlast, real_inner_comm,
        inner_cast_weights_single N ℓ₂ heq]
      simp only [blockEndD, Matrix.fromCols_apply_inr, Matrix.neg_apply, Sum.elim_inr, neg_inj]
      exact (weights_cast_last_eq N hlast i₁ i₂).symm
    · have hne : Fin.last k ≠ ℓ₂.succ := fun h ↦ hlast (by
        have := congrArg Fin.val h; simp at this; omega)
      rw [dite_eq_right hne, dite_eq_right hlast, inner_zero_right]
  · obtain ⟨hrw1, hra1⟩ := redGateCoboundary_redBasis_rw N s (Fin.last k) i₁
    obtain ⟨hrw2, hra2⟩ := redGateCoboundary_redBasis_rw N s (Fin.last k) i₂
    simp_rw [hrw1, hrw2, hra1, hra2, sum_inner_dite_rw, sum_inner_dite_last_zero_left, add_zero]
    simp [inner_single_single]

/-- Reindexing `redRestrictedLaplacianMatrix N s` (`k = 1`) by `red1LayerEquiv` yields the
explicit `3×3` block matrix `gateLaplacian1LayerMatrix N s`. -/
theorem redRestrictedLaplacianMatrix_reindex_red1LayerEquiv (N : ReLUNetwork 1)
    (s : GatePattern N.widths) :
    (redRestrictedLaplacianMatrix N s).reindex (red1LayerEquiv N.widths)
        (red1LayerEquiv N.widths) =
      gateLaplacian1LayerMatrix N s := by
  let e12 : LayerBlockIdx N.widths ≃ Red1LayerIdx N.widths :=
    { toFun := fun
        | Sum.inl ⟨⟨0, _⟩, Sum.inl i⟩ => Sum.inl i
        | Sum.inl ⟨⟨0, _⟩, Sum.inr i⟩ => Sum.inr (Sum.inl i)
        | Sum.inr i => Sum.inr (Sum.inr i)
      invFun := fun
        | Sum.inl i => Sum.inl ⟨0, Sum.inl i⟩
        | Sum.inr (Sum.inl i) => Sum.inl ⟨0, Sum.inr i⟩
        | Sum.inr (Sum.inr i) => Sum.inr i
      left_inv := fun
        | Sum.inl ⟨ℓ, Sum.inl _⟩ => by fin_cases ℓ; rfl
        | Sum.inl ⟨ℓ, Sum.inr _⟩ => by fin_cases ℓ; rfl
        | Sum.inr _ => rfl
      right_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr (Sum.inl _) => rfl
        | Sum.inr (Sum.inr _) => rfl }
  have hcomp : red1LayerEquiv N.widths = (redToLayerBlockEquiv N.widths).trans e12 := by
    ext ⟨e, i⟩; cases e with
    | rw ℓ => fin_cases ℓ <;> rfl | ra ℓ => fin_cases ℓ; rfl
  rw [hcomp, Matrix.reindex_apply]
  have hsub1 : (redRestrictedLaplacianMatrix N s).submatrix
      ((redToLayerBlockEquiv N.widths).trans e12).symm
      ((redToLayerBlockEquiv N.widths).trans e12).symm =
      ((redRestrictedLaplacianMatrix N s).reindex (redToLayerBlockEquiv N.widths)
        (redToLayerBlockEquiv N.widths)).submatrix e12.symm e12.symm := by
    rw [Matrix.reindex_apply, Matrix.submatrix_submatrix]; rfl
  rw [hsub1, redRestrictedLaplacianMatrix_reindex_redToLayerBlockEquiv]
  ext (i₁ | i₁ | i₁) (i₂ | i₂ | i₂) <;>
    simp [e12, gateLaplacianKLayerMatrix, laplacianKLayerMatrixOf, gateBlockDiagA, blockEndD,
      gateLaplacian1LayerMatrix, Fin.last, Matrix.one_apply]

end BlockStructureAppendix

/-! ## 2. Uniform Spectral Gap and `[0,1]^K` Continuous-Gate PL Coercivity -/

section UniformSpectralGapAndPL

private noncomputable def redForwardSolveAux {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (y : ReducedFreeCoords N.widths) :
    ∀ m : ℕ, (hm : m < k + 1) →
      EuclideanSpace ℝ (Fin (N.widths ⟨m + 1, Nat.succ_lt_succ hm⟩))
  | 0, _ => y (.rw 0)
  | m + 1, hm =>
      let hmk : m < k := Nat.lt_of_succ_lt_succ hm
      let zprev := redForwardSolveAux N s y m (Nat.lt_succ_of_lt hmk)
      let a := y (.ra ⟨m, hmk⟩) + gateLinear (s ⟨m, hmk⟩) zprev
      y (.rw ⟨m + 1, hm⟩) + WithLp.toLp 2 (N.weights ⟨m + 1, hm⟩ *ᵥ a.ofLp)

/-- Exact forward-substitution inverse `(redGateCoboundaryEquiv N s).symm y`. -/
noncomputable def redForwardSolve {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (y : ReducedFreeCoords N.widths) : ReducedFreeCoords N.widths :=
  mkReducedFreeCoords (fun ℓ ↦ redForwardSolveAux N s y ℓ.val ℓ.isLt)
    (fun ℓ ↦ y (.ra ℓ) +
      gateLinear (s ℓ) (redForwardSolveAux N s y ℓ.val (Nat.lt_succ_of_lt ℓ.isLt)))

@[simp] theorem redForwardSolve_rw_zero {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (y : ReducedFreeCoords N.widths) : redForwardSolve N s y (.rw 0) = y (.rw 0) := by
  rw [redForwardSolve, mkReducedFreeCoords_rw]; rfl

@[simp] theorem redForwardSolve_ra {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (y : ReducedFreeCoords N.widths) (ℓ : Fin k) :
    redForwardSolve N s y (.ra ℓ) =
      y (.ra ℓ) + gateLinear (s ℓ) (redForwardSolve N s y (.rw ℓ.castSucc)) := by
  rw [redForwardSolve, mkReducedFreeCoords_ra, mkReducedFreeCoords_rw]; rfl

@[simp] theorem redForwardSolve_rw_succ {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (y : ReducedFreeCoords N.widths) (j : Fin k) :
    redForwardSolve N s y (.rw j.succ) =
      y (.rw j.succ) +
        WithLp.toLp 2 (N.weights j.succ *ᵥ (redForwardSolve N s y (.ra j)).ofLp) := by
  rw [redForwardSolve, mkReducedFreeCoords_rw, mkReducedFreeCoords_ra]; rfl

/-- `redForwardSolve N s` is a right inverse to `redGateCoboundary N s`. -/
theorem redGateCoboundary_redForwardSolve {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (y : ReducedFreeCoords N.widths) : redGateCoboundary N s (redForwardSolve N s y) = y := by
  ext e : 1; cases e with
  | rw ℓ =>
      induction ℓ using Fin.cases with
      | zero => rw [redGateCoboundary_rw_zero, redForwardSolve_rw_zero]
      | succ j => rw [redGateCoboundary_rw_succ, redForwardSolve_rw_succ, add_sub_cancel_right]
  | ra ℓ => rw [redGateCoboundary_ra, redForwardSolve_ra, add_sub_cancel_right]

/-- The inverse of `redGateCoboundaryEquiv N s` acts by `redForwardSolve N s`. -/
theorem redGateCoboundaryEquiv_symm_eq {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (y : ReducedFreeCoords N.widths) :
    (redGateCoboundaryEquiv N s).symm y = redForwardSolve N s y :=
  (redGateCoboundaryEquiv N s).injective (by simp [redGateCoboundary_redForwardSolve])

private lemma redForwardSolve_affine_in_coord {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (y : ReducedFreeCoords N.widths) (ℓ₀ : Fin k)
    (j₀ : Fin (N.widths ℓ₀.castSucc.succ)) (t : ℝ) :
    let sSet : ℝ → GatePattern N.widths :=
      fun r ℓ j ↦ if h : ℓ = ℓ₀ then (if h ▸ j = j₀ then r else s ℓ j) else s ℓ j
    redForwardSolve N (sSet t) y =
      (1 - t) • redForwardSolve N (sSet 0) y + t • redForwardSolve N (sSet 1) y := by
  intro sSet
  have hprefix : ∀ (m : ℕ) (hm : m < k + 1), m ≤ ℓ₀.val →
      redForwardSolveAux N (sSet t) y m hm = redForwardSolveAux N (sSet 0) y m hm ∧
      redForwardSolveAux N (sSet 1) y m hm = redForwardSolveAux N (sSet 0) y m hm := by
    intro m; induction m with
    | zero => exact fun _ _ ↦ ⟨rfl, rfl⟩
    | succ m ih =>
        intro hm hmle; have hmk : m < k := Nat.lt_of_succ_lt_succ hm
        obtain ⟨ih_t, ih_1⟩ := ih (Nat.lt_succ_of_lt hmk) (Nat.le_of_succ_le hmle)
        have hne : (⟨m, hmk⟩ : Fin k) ≠ ℓ₀ := fun h ↦ by
          rw [← h] at hmle; exact Nat.lt_irrefl m hmle
        have hs_t : sSet t ⟨m, hmk⟩ = sSet 0 ⟨m, hmk⟩ := by ext j; simp [sSet, hne]
        have hs_1 : sSet 1 ⟨m, hmk⟩ = sSet 0 ⟨m, hmk⟩ := by ext j; simp [sSet, hne]
        refine ⟨?_, ?_⟩
        · change y (.rw ⟨m + 1, hm⟩) + WithLp.toLp 2 (N.weights ⟨m + 1, hm⟩ *ᵥ
              (y (.ra ⟨m, hmk⟩) + gateLinear (sSet t ⟨m, hmk⟩)
                (redForwardSolveAux N (sSet t) y m (Nat.lt_succ_of_lt hmk))).ofLp) = _
          rw [hs_t, ih_t]; rfl
        · change y (.rw ⟨m + 1, hm⟩) + WithLp.toLp 2 (N.weights ⟨m + 1, hm⟩ *ᵥ
              (y (.ra ⟨m, hmk⟩) + gateLinear (sSet 1 ⟨m, hmk⟩)
                (redForwardSolveAux N (sSet 1) y m (Nat.lt_succ_of_lt hmk))).ofLp) = _
          rw [hs_1, ih_1]; rfl
  have hz_all : ∀ (m : ℕ) (hm : m < k + 1),
      redForwardSolveAux N (sSet t) y m hm =
        (1 - t) • redForwardSolveAux N (sSet 0) y m hm +
          t • redForwardSolveAux N (sSet 1) y m hm := by
    intro m; induction m with
    | zero =>
        intro _; change y (.rw 0) = (1 - t) • y (.rw 0) + t • y (.rw 0)
        rw [← add_smul, sub_add_cancel, one_smul]
    | succ m ih =>
        intro hm; have hmk : m < k := Nat.lt_of_succ_lt_succ hm
        by_cases hmle : m + 1 ≤ ℓ₀.val
        · obtain ⟨ht, h1⟩ := hprefix (m + 1) hm hmle
          rw [ht, h1, ← add_smul, sub_add_cancel, one_smul]
        · have ha : y (.ra ⟨m, hmk⟩) + gateLinear (sSet t ⟨m, hmk⟩)
              (redForwardSolveAux N (sSet t) y m (Nat.lt_succ_of_lt hmk)) =
              (1 - t) • (y (.ra ⟨m, hmk⟩) + gateLinear (sSet 0 ⟨m, hmk⟩)
                (redForwardSolveAux N (sSet 0) y m (Nat.lt_succ_of_lt hmk))) +
              t • (y (.ra ⟨m, hmk⟩) + gateLinear (sSet 1 ⟨m, hmk⟩)
                (redForwardSolveAux N (sSet 1) y m (Nat.lt_succ_of_lt hmk))) := by
            by_cases hmeq : (⟨m, hmk⟩ : Fin k) = ℓ₀
            · subst hmeq; obtain ⟨ht0, h10⟩ := hprefix m (Nat.lt_succ_of_lt hmk) le_rfl
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gateLinear_apply,
                ht0, h10]
              by_cases hi : i = j₀ <;> [subst hi; skip] <;> simp [sSet, *] <;> ring
            · have hs_t : sSet t ⟨m, hmk⟩ = sSet 0 ⟨m, hmk⟩ := by ext j; simp [sSet, hmeq]
              have hs_1 : sSet 1 ⟨m, hmk⟩ = sSet 0 ⟨m, hmk⟩ := by ext j; simp [sSet, hmeq]
              rw [hs_t, hs_1, ih (Nat.lt_succ_of_lt hmk), map_add, map_smul, map_smul]
              ext i; simp; ring
          have hrz : ∀ r : ℝ,
              redForwardSolveAux N (sSet r) y (m + 1) hm =
                y (.rw ⟨m + 1, hm⟩) + toEuclideanLinear (N.weights ⟨m + 1, hm⟩)
                  (y (.ra ⟨m, hmk⟩) + gateLinear (sSet r ⟨m, hmk⟩)
                    (redForwardSolveAux N (sSet r) y m (Nat.lt_succ_of_lt hmk))) := fun r ↦ by
            change y (.rw ⟨m + 1, hm⟩) + WithLp.toLp 2 (N.weights ⟨m + 1, hm⟩ *ᵥ
              (y (.ra ⟨m, hmk⟩) + gateLinear (sSet r ⟨m, hmk⟩)
                (redForwardSolveAux N (sSet r) y m (Nat.lt_succ_of_lt hmk))).ofLp) = _
            rw [toEuclideanLinear_eq_mulVec]
          rw [hrz t, hrz 0, hrz 1, ha, map_add, map_smul, map_smul]; ext i; simp; ring
  ext e : 1; cases e with
  | rw ℓ =>
      simp only [redForwardSolve, mkReducedFreeCoords_rw, PiLp.add_apply, PiLp.smul_apply]
      exact hz_all ℓ.val ℓ.isLt
  | ra ℓ =>
      simp only [redForwardSolve, mkReducedFreeCoords_ra, PiLp.add_apply, PiLp.smul_apply]
      by_cases hℓ : ℓ = ℓ₀
      · subst hℓ; obtain ⟨ht0, h10⟩ := hprefix ℓ.val (Nat.lt_succ_of_lt ℓ.isLt) le_rfl
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gateLinear_apply, ht0, h10]
        by_cases hi : i = j₀ <;> [subst hi; skip] <;> simp [sSet, *] <;> ring
      · have hs_t : sSet t ℓ = sSet 0 ℓ := by ext j; simp [sSet, hℓ]
        have hs_1 : sSet 1 ℓ = sSet 0 ℓ := by ext j; simp [sSet, hℓ]
        rw [hs_t, hs_1, hz_all ℓ.val (Nat.lt_succ_of_lt ℓ.isLt), map_add, map_smul, map_smul]
        ext i; simp; ring

private lemma exists_bool_norm_le_of_coord_affine {k : ℕ} {widths : Fin (k + 2) → ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : GatePattern widths → E)
    (haff : ∀ (s : GatePattern widths) (ℓ₀ : Fin k)
      (j₀ : Fin (widths ℓ₀.castSucc.succ)) (t : ℝ),
      let sSet : ℝ → GatePattern widths :=
        fun r ℓ j ↦ if h : ℓ = ℓ₀ then (if h ▸ j = j₀ then r else s ℓ j) else s ℓ j
      f (sSet t) = (1 - t) • f (sSet 0) + t • f (sSet 1))
    (s : GatePattern widths) (hs : IsGateInIcc s) :
    ∃ σ : ActPattern widths, ‖f s‖ ≤ ‖f (boolToGatePattern σ)‖ := by
  let P (n : ℕ) : Prop := ∀ s : GatePattern widths, IsGateInIcc s →
    (Finset.univ.filter (fun p : Σ ℓ : Fin k, Fin (widths ℓ.castSucc.succ) ↦
      s p.1 p.2 ≠ 0 ∧ s p.1 p.2 ≠ 1)).card ≤ n →
    ∃ σ : ActPattern widths, ‖f s‖ ≤ ‖f (boolToGatePattern σ)‖
  have hP : ∀ n, P n := by
    intro n; induction n with
    | zero =>
        intro s hs hcard
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
        let σ : ActPattern widths := fun ℓ j ↦ decide (s ℓ j = 1)
        refine ⟨σ, le_of_eq (congrArg (fun g ↦ ‖f g‖) ?_)⟩; ext ℓ j
        have h01 := hcard (Finset.mem_univ (⟨ℓ, j⟩ : Σ ℓ : Fin k, Fin (widths ℓ.castSucc.succ)))
        rw [not_and_or, not_not, not_not] at h01
        rcases h01 with h0 | h1 <;> simp [σ, *]
    | succ n ih =>
        intro s hs hcard
        let F := Finset.univ.filter (fun p : Σ ℓ : Fin k, Fin (widths ℓ.castSucc.succ) ↦
          s p.1 p.2 ≠ 0 ∧ s p.1 p.2 ≠ 1)
        by_cases hF : F.Nonempty
        · obtain ⟨⟨ℓ₀, j₀⟩, hp⟩ := hF
          let sSet : ℝ → GatePattern widths :=
            fun r ℓ j ↦ if h : ℓ = ℓ₀ then (if h ▸ j = j₀ then r else s ℓ j) else s ℓ j
          have hs_eq : s = sSet (s ℓ₀ j₀) := by
            ext ℓ j; by_cases hℓ : ℓ = ℓ₀
            · subst hℓ; by_cases hj : j = j₀ <;> simp [sSet, hj]
            · simp [sSet, hℓ]
          have hcard_lt : ∀ r ∈ ({0, 1} : Finset ℝ),
              (Finset.univ.filter (fun p : Σ ℓ : Fin k, Fin (widths ℓ.castSucc.succ) ↦
                sSet r p.1 p.2 ≠ 0 ∧ sSet r p.1 p.2 ≠ 1)).card ≤ n := fun r hr ↦ by
            have hsub : Finset.univ.filter (fun p : Σ ℓ : Fin k, Fin (widths ℓ.castSucc.succ) ↦
                  sSet r p.1 p.2 ≠ 0 ∧ sSet r p.1 p.2 ≠ 1) ⊆ F.erase ⟨ℓ₀, j₀⟩ := by
              intro p hp'; rw [Finset.mem_erase, Finset.mem_filter]
              have hp'' := (Finset.mem_filter.mp hp').2
              have hne : p ≠ ⟨ℓ₀, j₀⟩ := fun hpeq ↦ by
                subst hpeq; simp only [sSet, ↓reduceDIte, ↓reduceIte] at hp''
                rcases Finset.mem_insert.mp hr with rfl | hr1
                · exact hp''.1 rfl
                · rw [Finset.mem_singleton.mp hr1] at hp''; exact hp''.2 rfl
              refine ⟨hne, Finset.mem_univ _, ?_⟩
              have hval : sSet r p.1 p.2 = s p.1 p.2 := by
                by_cases h1 : p.1 = ℓ₀
                · rcases p with ⟨ℓ₁, j₁⟩; dsimp only at h1; subst h1
                  have hj1 : j₁ ≠ j₀ := fun hj ↦ hne (by subst hj; rfl)
                  simp [sSet, hj1]
                · simp [sSet, h1]
              rwa [← hval]
            exact Nat.le_of_lt_succ ((Finset.card_le_card hsub).trans_lt
              ((Finset.card_erase_lt_of_mem hp).trans_le hcard))
          have hs_r : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsGateInIcc (sSet r) := fun r hr ↦
            (isGateInIcc_def _).mpr fun ℓ j ↦ by
              by_cases hℓ : ℓ = ℓ₀
              · subst hℓ; by_cases hj : j = j₀ <;>
                  simp [sSet, hj, hr, (isGateInIcc_def s).mp hs ℓ j]
              · simp [sSet, hℓ, (isGateInIcc_def s).mp hs ℓ j]
          obtain ⟨σ₀, hσ₀⟩ := ih (sSet 0) (hs_r 0 (by simp)) (hcard_lt 0 (by simp))
          obtain ⟨σ₁, hσ₁⟩ := ih (sSet 1) (hs_r 1 (by simp)) (hcard_lt 1 (by simp))
          have hmem : s ℓ₀ j₀ ∈ Set.Icc (0 : ℝ) 1 := (isGateInIcc_def s).mp hs ℓ₀ j₀
          have h1t : 0 ≤ 1 - s ℓ₀ j₀ := sub_nonneg.mpr hmem.2
          have hconv : ‖f s‖ ≤ max ‖f (sSet 0)‖ ‖f (sSet 1)‖ := by
            conv_lhs => rw [hs_eq, haff s ℓ₀ j₀ (s ℓ₀ j₀)]
            calc ‖(1 - s ℓ₀ j₀) • f (sSet 0) + s ℓ₀ j₀ • f (sSet 1)‖
                ≤ ‖(1 - s ℓ₀ j₀) • f (sSet 0)‖ + ‖s ℓ₀ j₀ • f (sSet 1)‖ := norm_add_le _ _
              _ = (1 - s ℓ₀ j₀) * ‖f (sSet 0)‖ + s ℓ₀ j₀ * ‖f (sSet 1)‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t,
                    Real.norm_of_nonneg hmem.1]
              _ ≤ max ‖f (sSet 0)‖ ‖f (sSet 1)‖ := by
                  have h0 := mul_le_mul_of_nonneg_left (le_max_left ‖f (sSet 0)‖ ‖f (sSet 1)‖) h1t
                  have h1 := mul_le_mul_of_nonneg_left (le_max_right ‖f (sSet 0)‖ ‖f (sSet 1)‖)
                    hmem.1
                  linarith
          rcases le_total ‖f (sSet 0)‖ ‖f (sSet 1)‖ with hle | hle
          · exact ⟨σ₁, hconv.trans ((max_eq_right hle).symm ▸ hσ₁)⟩
          · exact ⟨σ₀, hconv.trans ((max_eq_left hle).symm ▸ hσ₀)⟩
        · have h0 : F.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hF)
          exact ih s hs (by dsimp only [F] at h0; exact h0.le.trans (Nat.zero_le n))
  exact hP _ s hs le_rfl

private lemma mul_norm_sq_le_adjoint_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E ≃L[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hcoerc : ∀ ω : E, c * ‖ω‖ ^ 2 ≤ ‖T ω‖ ^ 2) (y : E) :
    c * ‖y‖ ^ 2 ≤ ‖(T : E →L[ℝ] E).adjoint y‖ ^ 2 := by
  let ω := T.symm y
  have hT : T ω = y := T.apply_symm_apply y
  have hcω := hcoerc ω; rw [hT] at hcω
  have hcs : ‖y‖ ^ 2 ≤ ‖ω‖ * ‖(T : E →L[ℝ] E).adjoint y‖ := by
    calc ‖y‖ ^ 2 = inner ℝ y y := (real_inner_self_eq_norm_sq y).symm
      _ = inner ℝ ((T : E →L[ℝ] E) ω) y := by rw [← hT]; rfl
      _ = inner ℝ ω ((T : E →L[ℝ] E).adjoint y) :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ ≤ ‖ω‖ * ‖(T : E →L[ℝ] E).adjoint y‖ := real_inner_le_norm _ _
  have hsq : ‖y‖ ^ 4 ≤ ‖ω‖ ^ 2 * ‖(T : E →L[ℝ] E).adjoint y‖ ^ 2 := by
    have h4 := pow_le_pow_left₀ (sq_nonneg ‖y‖) hcs 2
    nlinarith [sq_nonneg ‖y‖, sq_nonneg ‖ω‖, sq_nonneg ‖(T : E →L[ℝ] E).adjoint y‖]
  by_cases hy : ‖y‖ = 0
  · simp [hy]
  · have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy
    have hmul : c * ‖y‖ ^ 4 ≤ (c * ‖ω‖ ^ 2) * ‖(T : E →L[ℝ] E).adjoint y‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hc; linarith
    have hmul2 : c * ‖y‖ ^ 4 ≤ ‖y‖ ^ 2 * ‖(T : E →L[ℝ] E).adjoint y‖ ^ 2 :=
      hmul.trans (mul_le_mul_of_nonneg_right hcω (sq_nonneg _))
    nlinarith

/-- Minimum restricted spectral gap across all Boolean activation patterns `σ` on the reduced
free coordinates `ReducedFreeCoords N.widths`. -/
noncomputable def minReducedSpectralGap {k : ℕ} (N : ReLUNetwork k) : ℝ :=
  let gaps := (Finset.univ : Finset (ActPattern N.widths)).image fun σ ↦
    (gateNeuralSheaf N (boolToGatePattern σ) 0).restrictedSpectralGap (reducedFreeSubspace N.widths)
  gaps.min' (Finset.univ_nonempty.image _)

theorem minReducedSpectralGap_le {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    minReducedSpectralGap N ≤
      (gateNeuralSheaf N (boolToGatePattern σ) 0).restrictedSpectralGap
        (reducedFreeSubspace N.widths) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))

theorem minReducedSpectralGap_nonneg {k : ℕ} (N : ReLUNetwork k) :
    0 ≤ minReducedSpectralGap N := by
  rw [minReducedSpectralGap, Finset.le_min'_iff]
  rintro μ hμ; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hμ
  exact Sheaf.restrictedSpectralGap_nonneg _ _

/-- Positivity of `minReducedSpectralGap N` whenever `ReducedFreeCoords N.widths` is nontrivial.
-/
theorem minReducedSpectralGap_pos {k : ℕ} (N : ReLUNetwork k)
    [Nontrivial (ReducedFreeCoords N.widths)] : 0 < minReducedSpectralGap N := by
  have : Nontrivial (reducedFreeSubspace N.widths) :=
    (reducedFreeCoordsEquiv N.widths).symm.toEquiv.nontrivial
  rw [minReducedSpectralGap, Finset.lt_min'_iff]
  rintro μ hμ; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hμ
  exact Sheaf.restrictedSpectralGap_pos _ _
    (subspaceRelativeCohomologyZero_gateNeuralSheaf_reduced N (boolToGatePattern σ))

/-- Positive final-layer width ensures `ReducedFreeCoords widths` is nontrivial. -/
theorem nontrivial_reducedFreeCoords_of_pos {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (h : 0 < widths (Fin.last (k + 1))) : Nontrivial (ReducedFreeCoords widths) := by
  let i0 : Fin (widths (Fin.last (k + 1))) := ⟨0, h⟩
  let ω1 : ReducedFreeCoords widths := mkReducedFreeCoords
    (Fin.lastCases (WithLp.toLp 2 (fun i ↦ if i = i0 then 1 else 0)) (fun _ ↦ 0)) (fun _ ↦ 0)
  refine ⟨⟨ω1, 0, fun heq ↦ ?_⟩⟩
  have h1 := congrArg (fun ω : ReducedFreeCoords widths ↦ (ω (.rw (Fin.last k))).ofLp i0) heq
  simp [ω1] at h1

/-- **Uniform coercivity over `[0, 1]^K`**: for every continuous gate pattern `s ∈ [0, 1]^K` and
every `ω : ReducedFreeCoords N.widths`,
`minReducedSpectralGap N * ‖ω‖² ≤ ‖redGateCoboundary N s ω‖²`. -/
theorem minReducedSpectralGap_mul_norm_sq_le_coboundary {k : ℕ} (N : ReLUNetwork k)
    {s : GatePattern N.widths} (hs : IsGateInIcc s) (ω : ReducedFreeCoords N.widths) :
    minReducedSpectralGap N * ‖ω‖ ^ 2 ≤ ‖redGateCoboundary N s ω‖ ^ 2 := by
  let y := redGateCoboundary N s ω
  have hω : ω = redForwardSolve N s y := by
    rw [← redGateCoboundaryEquiv_symm_eq N s y]
    exact ((redGateCoboundaryEquiv N s).symm_apply_apply ω).symm.trans
      (congrArg _ (redGateCoboundaryEquiv_apply N s ω))
  obtain ⟨σ, hσ⟩ := exists_bool_norm_le_of_coord_affine (fun g ↦ redForwardSolve N g y)
    (fun s' ℓ₀ j₀ t ↦ redForwardSolve_affine_in_coord N s' y ℓ₀ j₀ t) s hs
  let ωσ := redForwardSolve N (boolToGatePattern σ) y
  let ωσSub : reducedFreeSubspace N.widths :=
    ⟨reducedFreeInclude N.widths ωσ, reducedFreeInclude_mem_subspace N.widths ωσ⟩
  have hgap := (gateNeuralSheaf N (boolToGatePattern σ) 0).restrictedSpectralGap_mul_norm_sq_le
    (reducedFreeSubspace N.widths)
    (subspaceRelativeCohomologyZero_gateNeuralSheaf_reduced N (boolToGatePattern σ)) ωσSub
  change (gateNeuralSheaf N (boolToGatePattern σ) 0).restrictedSpectralGap
      (reducedFreeSubspace N.widths) * ‖reducedFreeInclude N.widths ωσ‖ ^ 2 ≤ _ at hgap
  rw [(reducedFreeInclude N.widths).norm_map,
    discord_gateNeuralSheaf_zero_reducedFreeInclude, redGateCoboundary_redForwardSolve] at hgap
  calc minReducedSpectralGap N * ‖ω‖ ^ 2 ≤ minReducedSpectralGap N * ‖ωσ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by rw [hω]; exact pow_le_pow_left₀ (norm_nonneg _) hσ 2)
        (minReducedSpectralGap_nonneg N)
    _ ≤ (gateNeuralSheaf N (boolToGatePattern σ) 0).restrictedSpectralGap
          (reducedFreeSubspace N.widths) * ‖ωσ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (minReducedSpectralGap_le N σ) (sq_nonneg _)
    _ ≤ ‖y‖ ^ 2 := hgap

/-- **Uniform Polyak–Łojasiewicz bound over `[0, 1]^K`**: for every continuous gate pattern
`s ∈ [0, 1]^K` and every `y : ReducedFreeCoords N.widths`,
`minReducedSpectralGap N * ‖y‖² ≤ ‖(redGateCoboundary N s).adjoint y‖²`. -/
theorem minReducedSpectralGap_mul_norm_sq_le_adjoint {k : ℕ} (N : ReLUNetwork k)
    {s : GatePattern N.widths} (hs : IsGateInIcc s) (y : ReducedFreeCoords N.widths) :
    minReducedSpectralGap N * ‖y‖ ^ 2 ≤ ‖(redGateCoboundary N s).adjoint y‖ ^ 2 := by
  have hcoe : (redGateCoboundaryEquiv N s :
      ReducedFreeCoords N.widths →L[ℝ] ReducedFreeCoords N.widths) = redGateCoboundary N s :=
    ContinuousLinearMap.ext (redGateCoboundaryEquiv_apply N s)
  rw [← hcoe]
  exact mul_norm_sq_le_adjoint_sq (redGateCoboundaryEquiv N s) (minReducedSpectralGap_nonneg N)
    (fun ω ↦ by
      rw [redGateCoboundaryEquiv_apply]
      exact minReducedSpectralGap_mul_norm_sq_le_coboundary N hs ω) y

/-- Exact forward-substitution inverse `(fullGateCoboundaryEquiv N s).symm y`. -/
noncomputable def fullForwardSolve {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (y : FreeCoords N.widths) : FreeCoords N.widths :=
  let ωRed := redForwardSolve N s (reducedPartCLM N.widths y)
  joinFreeCoords ωRed
    (y .ey + castEuclid (congrArg N.widths (Fin.succ_last k)) (ωRed (.rw (Fin.last k))))

/-- `fullForwardSolve N s` is a right inverse to `fullGateCoboundary N s`. -/
theorem fullGateCoboundary_fullForwardSolve {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (y : FreeCoords N.widths) :
    fullGateCoboundary N s (fullForwardSolve N s y) = y := by
  have hred := redGateCoboundary_redForwardSolve N s (reducedPartCLM N.widths y)
  ext e : 1; cases e with
  | ew ℓ =>
      induction ℓ using Fin.cases with
      | zero =>
          rw [fullGateCoboundary_ew_zero]
          have h0 := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.rw 0)) hred
          rw [redGateCoboundary_rw_zero, reducedPartCLM_rw] at h0
          change joinFreeCoords _ _ (.ew 0) = y (.ew 0); rw [joinFreeCoords_ew]; exact h0
      | succ j =>
          rw [fullGateCoboundary_ew_succ]
          have hj := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.rw j.succ)) hred
          rw [redGateCoboundary_rw_succ, reducedPartCLM_rw] at hj
          change joinFreeCoords _ _ (.ew j.succ) -
            WithLp.toLp 2 (N.weights j.succ *ᵥ (joinFreeCoords _ _ (.ea j)).ofLp) = y (.ew j.succ)
          rw [joinFreeCoords_ew, joinFreeCoords_ea]; exact hj
  | ea ℓ =>
      rw [fullGateCoboundary_ea]
      have hℓ := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.ra ℓ)) hred
      rw [redGateCoboundary_ra, reducedPartCLM_ra] at hℓ
      change joinFreeCoords _ _ (.ea ℓ) -
        gateLinear (s ℓ) (joinFreeCoords _ _ (.ew ℓ.castSucc)) = y (.ea ℓ)
      rw [joinFreeCoords_ea, joinFreeCoords_ew]; exact hℓ
  | ey =>
      rw [fullGateCoboundary_ey]
      change joinFreeCoords _ _ .ey -
        castEuclid (congrArg N.widths (Fin.succ_last k)) (joinFreeCoords _ _ (.ew (Fin.last k))) =
        y .ey
      rw [joinFreeCoords_ey, joinFreeCoords_ew, add_sub_cancel_right]

/-- The inverse of `fullGateCoboundaryEquiv N s` acts by `fullForwardSolve N s`. -/
theorem fullGateCoboundaryEquiv_symm_eq {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (y : FreeCoords N.widths) :
    (fullGateCoboundaryEquiv N s).symm y = fullForwardSolve N s y :=
  (fullGateCoboundaryEquiv N s).injective (by
    rw [ContinuousLinearEquiv.apply_symm_apply, fullGateCoboundaryEquiv_apply,
      fullGateCoboundary_fullForwardSolve])

/-- Uniform minimum restricted spectral gap across all Boolean activation patterns for the full
free coordinates `FreeCoords N.widths`. -/
noncomputable def minFullSpectralGap {k : ℕ} (N : ReLUNetwork k) : ℝ :=
  let gaps := (Finset.univ : Finset (ActPattern N.widths)).image fun σ ↦
    (neuralSheaf N σ LinearMap.id).restrictedSpectralGap (freeSubspace N.widths)
  gaps.min' (Finset.univ_nonempty.image _)

theorem minFullSpectralGap_nonneg {k : ℕ} (N : ReLUNetwork k) : 0 ≤ minFullSpectralGap N := by
  rw [minFullSpectralGap, Finset.le_min'_iff]
  rintro μ hμ; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hμ
  exact Sheaf.restrictedSpectralGap_nonneg _ _

/-- Positivity of `minFullSpectralGap N` whenever `FreeCoords N.widths` is nontrivial. -/
theorem minFullSpectralGap_pos {k : ℕ} (N : ReLUNetwork k)
    [Nontrivial (FreeCoords N.widths)] : 0 < minFullSpectralGap N := by
  have : Nontrivial (freeSubspace N.widths) := (freeCoordsEquiv N.widths).symm.toEquiv.nontrivial
  rw [minFullSpectralGap, Finset.lt_min'_iff]
  rintro μ hμ; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hμ
  exact Sheaf.restrictedSpectralGap_pos _ _ (subspaceRelativeCohomologyZero_neuralSheaf N σ)

/-- Uniform coercivity over `[0, 1]^K` for the full restricted coboundary `fullGateCoboundary`. -/
theorem minFullSpectralGap_mul_norm_sq_le_coboundary {k : ℕ} (N : ReLUNetwork k)
    {s : GatePattern N.widths} (hs : IsGateInIcc s) (ω : FreeCoords N.widths) :
    minFullSpectralGap N * ‖ω‖ ^ 2 ≤ ‖fullGateCoboundary N s ω‖ ^ 2 := by
  let y := fullGateCoboundary N s ω
  have hω : ω = fullForwardSolve N s y := by
    rw [← fullGateCoboundaryEquiv_symm_eq N s y]
    exact ((fullGateCoboundaryEquiv N s).symm_apply_apply ω).symm.trans
      (congrArg _ (fullGateCoboundaryEquiv_apply N s ω))
  have haff : ∀ (s' : GatePattern N.widths) (ℓ₀ : Fin k)
      (j₀ : Fin (N.widths ℓ₀.castSucc.succ)) (t : ℝ),
      let sSet : ℝ → GatePattern N.widths :=
        fun r ℓ j ↦ if h : ℓ = ℓ₀ then (if h ▸ j = j₀ then r else s' ℓ j) else s' ℓ j
      fullForwardSolve N (sSet t) y =
        (1 - t) • fullForwardSolve N (sSet 0) y + t • fullForwardSolve N (sSet 1) y := by
    intro s' ℓ₀ j₀ t sSet
    have hred_aff := redForwardSolve_affine_in_coord N s' (reducedPartCLM N.widths y) ℓ₀ j₀ t
    dsimp only at hred_aff
    ext e : 1; cases e with
    | ew ℓ =>
        change joinFreeCoords _ _ (.ew ℓ) =
          ((1 - t) • fullForwardSolve N (sSet 0) y +
            t • fullForwardSolve N (sSet 1) y) (.ew ℓ)
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, joinFreeCoords_ew]
        have hℓ := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.rw ℓ)) hred_aff
        simpa only [PiLp.add_apply, PiLp.smul_apply, fullForwardSolve, joinFreeCoords_ew] using hℓ
    | ea ℓ =>
        change joinFreeCoords _ _ (.ea ℓ) =
          ((1 - t) • fullForwardSolve N (sSet 0) y +
            t • fullForwardSolve N (sSet 1) y) (.ea ℓ)
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, joinFreeCoords_ea]
        have hℓ := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.ra ℓ)) hred_aff
        simpa only [PiLp.add_apply, PiLp.smul_apply, fullForwardSolve, joinFreeCoords_ea] using hℓ
    | ey =>
        have hlast := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.rw (Fin.last k))) hred_aff
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at hlast
        change joinFreeCoords _ _ .ey =
          ((1 - t) • fullForwardSolve N (sSet 0) y +
            t • fullForwardSolve N (sSet 1) y) .ey
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, joinFreeCoords_ey]
        have he0 : fullForwardSolve N (sSet 0) y .ey = y .ey +
            castEuclid (congrArg N.widths (Fin.succ_last k))
              (redForwardSolve N (sSet 0) (reducedPartCLM N.widths y) (.rw (Fin.last k))) := by
          simp [fullForwardSolve]
        have he1 : fullForwardSolve N (sSet 1) y .ey = y .ey +
            castEuclid (congrArg N.widths (Fin.succ_last k))
              (redForwardSolve N (sSet 1) (reducedPartCLM N.widths y) (.rw (Fin.last k))) := by
          simp [fullForwardSolve]
        rw [he0, he1, hlast, castEuclid_add, castEuclid_smul, castEuclid_smul]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨σ, hσ⟩ := exists_bool_norm_le_of_coord_affine (fun g ↦ fullForwardSolve N g y) haff s hs
  let ωσ := fullForwardSolve N (boolToGatePattern σ) y
  have hgap := (neuralSheaf N σ LinearMap.id).restrictedSpectralGap_mul_norm_sq_le
    (freeSubspace N.widths) (subspaceRelativeCohomologyZero_neuralSheaf N σ)
    (freeCoordsEquiv N.widths ωσ)
  change (neuralSheaf N σ LinearMap.id).restrictedSpectralGap (freeSubspace N.widths) *
      ‖((freeCoordsEquiv N.widths ωσ : freeSubspace N.widths) :
        ZeroCochain (vertexStalk N.widths))‖ ^ 2 ≤ _ at hgap
  rw [coe_freeCoordsEquiv, (freeInclude N.widths).norm_map, Sheaf.discord_def,
    ← gateNeuralSheaf_boolToGatePattern N LinearMap.id σ, ← fullGateCoboundary_apply,
    fullGateCoboundary_fullForwardSolve] at hgap
  have hmin : minFullSpectralGap N ≤
      (neuralSheaf N σ LinearMap.id).restrictedSpectralGap (freeSubspace N.widths) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  calc minFullSpectralGap N * ‖ω‖ ^ 2 ≤ minFullSpectralGap N * ‖ωσ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by rw [hω]; exact pow_le_pow_left₀ (norm_nonneg _) hσ 2)
        (minFullSpectralGap_nonneg N)
    _ ≤ (neuralSheaf N σ LinearMap.id).restrictedSpectralGap (freeSubspace N.widths) * ‖ωσ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
    _ ≤ ‖y‖ ^ 2 := by
        rw [← gateNeuralSheaf_boolToGatePattern N LinearMap.id σ]; exact hgap

/-- Uniform Polyak–Łojasiewicz bound over `[0, 1]^K` for the full restricted coboundary
`fullGateCoboundary`. -/
theorem minFullSpectralGap_mul_norm_sq_le_adjoint {k : ℕ} (N : ReLUNetwork k)
    {s : GatePattern N.widths} (hs : IsGateInIcc s) (y : FreeCoords N.widths) :
    minFullSpectralGap N * ‖y‖ ^ 2 ≤ ‖(fullGateCoboundary N s).adjoint y‖ ^ 2 := by
  have hcoe : (fullGateCoboundaryEquiv N s :
      FreeCoords N.widths →L[ℝ] FreeCoords N.widths) = fullGateCoboundary N s :=
    ContinuousLinearMap.ext (fullGateCoboundaryEquiv_apply N s)
  rw [← hcoe]
  exact mul_norm_sq_le_adjoint_sq (fullGateCoboundaryEquiv N s) (minFullSpectralGap_nonneg N)
    (fun ω ↦ by
      rw [fullGateCoboundaryEquiv_apply]
      exact minFullSpectralGap_mul_norm_sq_le_coboundary N hs ω) y

end UniformSpectralGapAndPL

end Papers.arxiv_2603_14831
