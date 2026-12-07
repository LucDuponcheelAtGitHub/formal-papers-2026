module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02534.LieAlgebras
public import Papers.arxiv_2607_02534.SymmetryClassification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Papers.arxiv_2607_02534.Equations

/-!
# Determining-System Predicate and Kernel Lie Algebra Classification

Connects `SmoothVecField4` (`LieAlgebras.lean`) to `SolvesDeterminingEqs`
(`SymmetryClassification.lean`), establishes linearity, domain-restriction congruence, and
`lieSpan` membership closure of `SolvesDetSystemOn`, and proves the bidirectional (`↔`) generic
constitutive kernel Lie algebra classifications (Eq. (33)) for both
`ν ≠ 0` and `ν = 0` in Section 2 of Manjit Singh and Radhika (`arXiv:2607.02534v1`).

## Main declarations

* `Papers.arxiv_2607_02534.SolvesDetSystemOn`, `solvesDetSystemOn_def`, `solvesDetSystemOn_iff`.
* `Papers.arxiv_2607_02534.solvesDetSystemOn_zero`, `solvesDetSystemOn_add`,
  `solvesDetSystemOn_smul`, `solvesDetSystemOn_congr`.
* `Papers.arxiv_2607_02534.algKernelNuNonzero`, `algKernelNuZero`.
* `Papers.arxiv_2607_02534.solvesDetSystemOn_kernel_nu_nonzero_iff`,
  `solvesDetSystemOn_kernel_nu_nonzero_pos_iff`, `solvesDetSystemOn_kernel_nu_zero_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open scoped ContDiff

/-! ### 1. Determining-System Predicate on `SmoothVecField4` and Linearity -/
section DetSystemPredicate

/-- Coordinates `(z, t, u, w) ↦ V ![z, t, u, w] i` of `V : SmoothVecField4` satisfy the
second-prolongation determining system on domain `Ω ⊆ ℝ⁴`. -/
@[expose] def SolvesDetSystemOn (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (Ω : Set (Fin 4 → ℝ))
    (V : SmoothVecField4) : Prop :=
  ∀ z t u w : ℝ, ![z, t, u, w] ∈ Ω →
    SolvesDeterminingEqs C K E ν γ ρ β
      (fun z' t' u' w' ↦ V ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ V ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ V ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ V ![z', t', u', w'] 3) z t u w

theorem solvesDetSystemOn_def (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (Ω : Set (Fin 4 → ℝ))
    (V : SmoothVecField4) :
    SolvesDetSystemOn C K E ν γ ρ β Ω V ↔
      ∀ z t u w : ℝ, ![z, t, u, w] ∈ Ω →
        SolvesDeterminingEqs C K E ν γ ρ β
          (fun z' t' u' w' ↦ V ![z', t', u', w'] 0) (fun z' t' u' w' ↦ V ![z', t', u', w'] 1)
          (fun z' t' u' w' ↦ V ![z', t', u', w'] 2) (fun z' t' u' w' ↦ V ![z', t', u', w'] 3)
          z t u w := Iff.rfl

theorem solvesDetSystemOn_iff (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (Ω : Set (Fin 4 → ℝ))
    (V : SmoothVecField4) :
    SolvesDetSystemOn C K E ν γ ρ β Ω V ↔
      ∀ z t u w : ℝ, ![z, t, u, w] ∈ Ω →
        SolvesDeterminingEqs C K E ν γ ρ β
          (fun z' t' u' w' ↦ V ![z', t', u', w'] 0) (fun z' t' u' w' ↦ V ![z', t', u', w'] 1)
          (fun z' t' u' w' ↦ V ![z', t', u', w'] 2) (fun z' t' u' w' ↦ V ![z', t', u', w'] 3)
          z t u w := Iff.rfl

lemma vec4_eq_of_coords {x y : Fin 4 → ℝ}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i; fin_cases i <;> assumption

/-- Directional Fréchet partial derivative `∂_{x_k} G` on `Fin 4 → ℝ`. -/
def pderiv4 (k : Fin 4) (G : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ G x (Pi.single k 1)

lemma contDiff_coord (V : SmoothVecField4) (i : Fin 4) :
    ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ V x i) := contDiff_pi.mp V.contDiff i

lemma contDiff_pderiv4 (k : Fin 4) {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) :
    ContDiff ℝ ⊤ (pderiv4 k G) := (hG.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

lemma diff_of_contDiff_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

lemma diff_iter_deriv (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Differentiable ℝ (deriv^[n] f) :=
  (ContDiff.iterate_deriv n (hf.of_le le_top)).differentiable (by simp)

private lemma hasDerivAt_vec4_coord (x : Fin 4 → ℝ) (i : Fin 4) (y : ℝ) :
    HasDerivAt (Function.update x i) (Pi.single i 1) y :=
  hasDerivAt_update x i y

private lemma hasDerivAt_vec4 (z t u w : ℝ) :
    HasDerivAt (fun z' : ℝ ↦ ![z', t, u, w]) (Pi.single 0 1) z ∧
    HasDerivAt (fun t' : ℝ ↦ ![z, t', u, w]) (Pi.single 1 1) t ∧
    HasDerivAt (fun u' : ℝ ↦ ![z, t, u', w]) (Pi.single 2 1) u ∧
    HasDerivAt (fun w' : ℝ ↦ ![z, t, u, w']) (Pi.single 3 1) w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [show Function.update ![z, t, u, w] 0 = fun z' ↦ ![z', t, u, w] from funext fun s ↦ by
      ext j; fin_cases j <;> rfl] using hasDerivAt_vec4_coord ![z, t, u, w] 0 z
  · simpa [show Function.update ![z, t, u, w] 1 = fun t' ↦ ![z, t', u, w] from funext fun s ↦ by
      ext j; fin_cases j <;> rfl] using hasDerivAt_vec4_coord ![z, t, u, w] 1 t
  · simpa [show Function.update ![z, t, u, w] 2 = fun u' ↦ ![z, t, u', w] from funext fun s ↦ by
      ext j; fin_cases j <;> rfl] using hasDerivAt_vec4_coord ![z, t, u, w] 2 u
  · simpa [show Function.update ![z, t, u, w] 3 = fun w' ↦ ![z, t, u, w'] from funext fun s ↦ by
      ext j; fin_cases j <;> rfl] using hasDerivAt_vec4_coord ![z, t, u, w] 3 w

lemma pd_pderiv4 {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) (z t u w : ℝ) :
    pdZ (fun z' t' u' w' ↦ G ![z', t', u', w']) z t u w = pderiv4 0 G ![z, t, u, w] ∧
    pdT (fun z' t' u' w' ↦ G ![z', t', u', w']) z t u w = pderiv4 1 G ![z, t, u, w] ∧
    pdU (fun z' t' u' w' ↦ G ![z', t', u', w']) z t u w = pderiv4 2 G ![z, t, u, w] ∧
    pdW (fun z' t' u' w' ↦ G ![z', t', u', w']) z t u w = pderiv4 3 G ![z, t, u, w] := by
  have hd := (hG.differentiable (by simp) ![z, t, u, w]).hasFDerivAt
  exact ⟨(hd.comp_hasDerivAt z (hasDerivAt_vec4 z t u w).1).deriv,
    (hd.comp_hasDerivAt t (hasDerivAt_vec4 z t u w).2.1).deriv,
    (hd.comp_hasDerivAt u (hasDerivAt_vec4 z t u w).2.2.1).deriv,
    (hd.comp_hasDerivAt w (hasDerivAt_vec4 z t u w).2.2.2).deriv⟩

lemma pdZ_pderiv4_fun {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) :
    (pdZ fun z t u w ↦ G ![z, t, u, w]) = fun z t u w ↦ pderiv4 0 G ![z, t, u, w] :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (pd_pderiv4 hG _ _ _ _).1
lemma pdT_pderiv4_fun {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) :
    (pdT fun z t u w ↦ G ![z, t, u, w]) = fun z t u w ↦ pderiv4 1 G ![z, t, u, w] :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (pd_pderiv4 hG _ _ _ _).2.1
lemma pdU_pderiv4_fun {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) :
    (pdU fun z t u w ↦ G ![z, t, u, w]) = fun z t u w ↦ pderiv4 2 G ![z, t, u, w] :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (pd_pderiv4 hG _ _ _ _).2.2.1
lemma pdW_pderiv4_fun {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) :
    (pdW fun z t u w ↦ G ![z, t, u, w]) = fun z t u w ↦ pderiv4 3 G ![z, t, u, w] :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (pd_pderiv4 hG _ _ _ _).2.2.2

lemma pderiv4_comm (j k : Fin 4) {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G)
    (x : Fin 4 → ℝ) : pderiv4 j (pderiv4 k G) x = pderiv4 k (pderiv4 j G) x := by
  have hd := (hG.fderiv_right (m := ⊤) (by simp)).differentiable (by simp) x
  have hf : ∀ v, fderiv ℝ (fun y ↦ fderiv ℝ G y v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) x) :=
    fun v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hsymm : IsSymmSndFDerivAt ℝ G x := hG.contDiffAt.isSymmSndFDerivAt (by simp)
  unfold pderiv4; rw [hf, hf]; exact hsymm.eq (Pi.single j 1) (Pi.single k 1)

private lemma coordDiff4_of_contDiff {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) :
    CoordDiff4 (fun z t u w ↦ G ![z, t, u, w]) :=
  have hd : ∀ x, HasFDerivAt G (fderiv ℝ G x) x :=
    fun x ↦ (hG.differentiable (by simp) x).hasFDerivAt
  ⟨fun t u w z ↦
     ((hd ![z, t, u, w]).comp_hasDerivAt z (hasDerivAt_vec4 z t u w).1).differentiableAt,
   fun z u w t ↦
     ((hd ![z, t, u, w]).comp_hasDerivAt t (hasDerivAt_vec4 z t u w).2.1).differentiableAt,
   fun z t w u ↦
     ((hd ![z, t, u, w]).comp_hasDerivAt u (hasDerivAt_vec4 z t u w).2.2.1).differentiableAt,
   fun z t u w ↦
     ((hd ![z, t, u, w]).comp_hasDerivAt w (hasDerivAt_vec4 z t u w).2.2.2).differentiableAt⟩

private lemma pderiv4_add (k : Fin 4) {G₁ G₂ : (Fin 4 → ℝ) → ℝ}
    (h₁ : ContDiff ℝ ⊤ G₁) (h₂ : ContDiff ℝ ⊤ G₂) :
    pderiv4 k (fun x ↦ G₁ x + G₂ x) = fun x ↦ pderiv4 k G₁ x + pderiv4 k G₂ x := by
  ext x
  have hf := ((h₁.differentiable (by simp) x).hasFDerivAt.fun_add
    (h₂.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ G₁ y + G₂ y) x (Pi.single k 1) = _; rw [hf]; rfl

private lemma pderiv4_smul (k : Fin 4) (c : ℝ) {G : (Fin 4 → ℝ) → ℝ} (h : ContDiff ℝ ⊤ G) :
    pderiv4 k (fun x ↦ c * G x) = fun x ↦ c * pderiv4 k G x := by
  ext x; rw [pderiv4, ((h.differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv]; rfl

lemma solvesDeterminingEqs_pderiv4 {C K E : ℝ → ℝ} {ν γ ρ β : ℝ}
    {G : Fin 4 → (Fin 4 → ℝ) → ℝ} (hG : ∀ i, ContDiff ℝ ⊤ (G i)) {z t u w : ℝ} :
    SolvesDeterminingEqs C K E ν γ ρ β
      (fun z' t' u' w' ↦ G 0 ![z', t', u', w']) (fun z' t' u' w' ↦ G 1 ![z', t', u', w'])
      (fun z' t' u' w' ↦ G 2 ![z', t', u', w']) (fun z' t' u' w' ↦ G 3 ![z', t', u', w'])
      z t u w ↔
    let x := ![z, t, u, w]
    (pderiv4 1 (G 0) x = 0 ∧ pderiv4 2 (G 0) x = 0 ∧ pderiv4 3 (G 0) x = 0) ∧
    (pderiv4 2 (G 1) x = 0 ∧ pderiv4 3 (G 1) x = 0 ∧ pderiv4 0 (G 1) x = 0) ∧
    (pderiv4 3 (G 2) x = 0 ∧ pderiv4 2 (G 3) x = 0) ∧
    (G 2 x * deriv C u / C u - pderiv4 3 (G 3) x + pderiv4 2 (G 2) x = 0) ∧
    (K u * G 2 x * deriv C u / C u + 2 * K u * pderiv4 0 (G 0) x -
      pderiv4 1 (G 1) x * K u - G 2 x * deriv K u = 0) ∧
    (pderiv4 1 (G 2) x * C u - pderiv4 0 (G 2) x * ν * K u / z - pderiv4 1 (G 3) x * γ -
      pderiv4 0 (pderiv4 0 (G 2)) x * K u = 0) ∧
    (G 2 x * deriv C u * deriv K u / C u - deriv K u * pderiv4 2 (G 2) x +
      2 * deriv K u * pderiv4 0 (G 0) x - pderiv4 1 (G 1) x * deriv K u -
      pderiv4 2 (pderiv4 2 (G 2)) x * K u - G 2 x * deriv (deriv K) u = 0) ∧
    (K u * pderiv4 0 (G 0) x * ν / z + G 0 x * ν * K u / z ^ 2 -
      K u * pderiv4 1 (G 1) x * ν / z - G 2 x * deriv K u * ν / z -
      2 * K u * pderiv4 0 (pderiv4 2 (G 2)) x + K u * pderiv4 0 (pderiv4 0 (G 0)) x -
      2 * pderiv4 0 (G 2) x * deriv K u + K u * G 2 x * deriv C u * ν / (z * C u) = 0) ∧
    (pderiv4 3 (pderiv4 3 (G 3)) x = 0) ∧
    (2 * pderiv4 3 (pderiv4 1 (G 3)) x - pderiv4 1 (pderiv4 1 (G 1)) x = 0) ∧
    (E u * pderiv4 0 (pderiv4 0 (G 0)) x - 2 * E u * pderiv4 0 (pderiv4 3 (G 3)) x -
      pderiv4 0 (G 2) x * deriv E u = 0) ∧
    (2 * E u * pderiv4 0 (G 0) x - 2 * E u * pderiv4 1 (G 1) x - G 2 x * deriv E u = 0) ∧
    (pderiv4 1 (pderiv4 1 (G 3)) x * ρ - pderiv4 0 (pderiv4 0 (G 3)) x * E u -
      pderiv4 0 (G 2) x * β = 0) ∧
    (2 * deriv E u * pderiv4 0 (G 0) x - G 2 x * deriv (deriv E) u -
      pderiv4 2 (G 2) x * deriv E u - 2 * deriv E u * pderiv4 1 (G 1) x = 0) ∧
    (pderiv4 0 (G 0) x * β - pderiv4 2 (G 2) x * β - pderiv4 0 (G 3) x * deriv E u -
      2 * pderiv4 1 (G 1) x * β + pderiv4 3 (G 3) x * β = 0) := by
  rw [solvesDeterminingEqs_iff, pdZ_pderiv4_fun (hG 0), pdT_pderiv4_fun (hG 0),
    pdU_pderiv4_fun (hG 0), pdW_pderiv4_fun (hG 0), pdZ_pderiv4_fun (hG 1),
    pdT_pderiv4_fun (hG 1), pdU_pderiv4_fun (hG 1), pdW_pderiv4_fun (hG 1),
    pdZ_pderiv4_fun (hG 2), pdT_pderiv4_fun (hG 2), pdU_pderiv4_fun (hG 2),
    pdW_pderiv4_fun (hG 2), pdZ_pderiv4_fun (hG 3), pdT_pderiv4_fun (hG 3),
    pdU_pderiv4_fun (hG 3), pdW_pderiv4_fun (hG 3),
    pdZ_pderiv4_fun (contDiff_pderiv4 0 (hG 0)), pdT_pderiv4_fun (contDiff_pderiv4 1 (hG 1)),
    pdZ_pderiv4_fun (contDiff_pderiv4 0 (hG 2)), pdU_pderiv4_fun (contDiff_pderiv4 2 (hG 2)),
    pdZ_pderiv4_fun (contDiff_pderiv4 2 (hG 2)), pdW_pderiv4_fun (contDiff_pderiv4 3 (hG 3)),
    pdW_pderiv4_fun (contDiff_pderiv4 1 (hG 3)), pdZ_pderiv4_fun (contDiff_pderiv4 3 (hG 3)),
    pdT_pderiv4_fun (contDiff_pderiv4 1 (hG 3)), pdZ_pderiv4_fun (contDiff_pderiv4 0 (hG 3))]

/-- The zero vector field satisfies `SolvesDetSystemOn` on every domain `Ω`. -/
theorem solvesDetSystemOn_zero (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (Ω : Set (Fin 4 → ℝ)) :
    SolvesDetSystemOn C K E ν γ ρ β Ω 0 := fun z t u w _ ↦ by
  rw [solvesDeterminingEqs_iff]; simp [pdZ_apply, pdT_apply, pdU_apply, pdW_apply]

/-- `SolvesDetSystemOn` is closed under vector-field addition. -/
theorem solvesDetSystemOn_add {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {Ω : Set (Fin 4 → ℝ)}
    {V₁ V₂ : SmoothVecField4}
    (h₁ : SolvesDetSystemOn C K E ν γ ρ β Ω V₁)
    (h₂ : SolvesDetSystemOn C K E ν γ ρ β Ω V₂) :
    SolvesDetSystemOn C K E ν γ ρ β Ω (V₁ + V₂) := by
  intro z t u w hx
  have hc1 := contDiff_coord V₁; have hc2 := contDiff_coord V₂
  have hc12 : ∀ i, ContDiff ℝ ⊤ (fun x ↦ V₁ x i + V₂ x i) := fun i ↦ (hc1 i).add (hc2 i)
  have hd1 := (solvesDeterminingEqs_pderiv4 hc1).mp (h₁ z t u w hx)
  have hd2 := (solvesDeterminingEqs_pderiv4 hc2).mp (h₂ z t u w hx)
  refine (solvesDeterminingEqs_pderiv4 hc12).mpr ?_; dsimp only at hd1 hd2 ⊢
  simp only [pderiv4_add 0 (hc1 _) (hc2 _), pderiv4_add 1 (hc1 _) (hc2 _),
    pderiv4_add 2 (hc1 _) (hc2 _), pderiv4_add 3 (hc1 _) (hc2 _),
    pderiv4_add 0 (contDiff_pderiv4 _ (hc1 _)) (contDiff_pderiv4 _ (hc2 _)),
    pderiv4_add 1 (contDiff_pderiv4 _ (hc1 _)) (contDiff_pderiv4 _ (hc2 _)),
    pderiv4_add 2 (contDiff_pderiv4 _ (hc1 _)) (contDiff_pderiv4 _ (hc2 _)),
    pderiv4_add 3 (contDiff_pderiv4 _ (hc1 _)) (contDiff_pderiv4 _ (hc2 _))]
  rcases hd1 with ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, ⟨a7, a8⟩,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩
  rcases hd2 with ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, ⟨b7, b8⟩,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩
  exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linear_combination e1 + f1, by linear_combination e2 + f2,
    by linear_combination e3 + f3, by linear_combination e4 + f4, by linear_combination e5 + f5,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `SolvesDetSystemOn` is closed under real scalar multiplication. -/
theorem solvesDetSystemOn_smul {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {Ω : Set (Fin 4 → ℝ)}
    (c : ℝ) {V : SmoothVecField4} (h : SolvesDetSystemOn C K E ν γ ρ β Ω V) :
    SolvesDetSystemOn C K E ν γ ρ β Ω (c • V) := by
  intro z t u w hx
  have hc := contDiff_coord V
  have hcs : ∀ i, ContDiff ℝ ⊤ (fun x ↦ c * V x i) := fun i ↦ contDiff_const.mul (hc i)
  have hd := (solvesDeterminingEqs_pderiv4 hc).mp (h z t u w hx)
  refine (solvesDeterminingEqs_pderiv4 hcs).mpr ?_; dsimp only at hd ⊢
  simp only [pderiv4_smul 0 c (hc _), pderiv4_smul 1 c (hc _),
    pderiv4_smul 2 c (hc _), pderiv4_smul 3 c (hc _),
    pderiv4_smul 0 c (contDiff_pderiv4 _ (hc _)), pderiv4_smul 1 c (contDiff_pderiv4 _ (hc _)),
    pderiv4_smul 2 c (contDiff_pderiv4 _ (hc _)), pderiv4_smul 3 c (contDiff_pderiv4 _ (hc _))]
  rcases hd with ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, ⟨a7, a8⟩,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩
  exact ⟨⟨by linear_combination c * a1, by linear_combination c * a2, by linear_combination c * a3⟩,
    ⟨by linear_combination c * a4, by linear_combination c * a5, by linear_combination c * a6⟩,
    ⟨by linear_combination c * a7, by linear_combination c * a8⟩,
    by linear_combination c * e1, by linear_combination c * e2, by linear_combination c * e3,
    by linear_combination c * e4, by linear_combination c * e5, by linear_combination c * e6,
    by linear_combination c * e7, by linear_combination c * e8, by linear_combination c * e9,
    by linear_combination c * e10, by linear_combination c * e11, by linear_combination c * e12⟩

private lemma solvesDetSystemOn_congr_mp {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {Ω : Set (Fin 4 → ℝ)}
    (hΩ : IsOpen Ω) {V W : SmoothVecField4} (hVW : ∀ x ∈ Ω, V x = W x)
    (hV : SolvesDetSystemOn C K E ν γ ρ β Ω V) : SolvesDetSystemOn C K E ν γ ρ β Ω W := by
  intro z t u w hx
  have hcV := contDiff_coord V; have hcW := contDiff_coord W
  have hp1 : ∀ (k i : Fin 4) {x}, x ∈ Ω →
      pderiv4 k (fun y ↦ V y i) x = pderiv4 k (fun y ↦ W y i) x := fun k i x hxm ↦
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1))
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hxm) fun y hy ↦ congrFun (hVW y hy) i).fderiv_eq
  have hp2 : ∀ (j k i : Fin 4) {x}, x ∈ Ω →
      pderiv4 j (pderiv4 k (fun y ↦ V y i)) x = pderiv4 j (pderiv4 k (fun y ↦ W y i)) x :=
    fun j k i x hxm ↦ congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hxm) fun y hy ↦ hp1 k i hy).fderiv_eq
  have hd := (solvesDeterminingEqs_pderiv4 hcV).mp (hV z t u w hx)
  refine (solvesDeterminingEqs_pderiv4 hcW).mpr ?_
  dsimp only at hd ⊢; simp only [← congrFun (hVW _ hx) _, ← hp1 _ _ hx, ← hp2 _ _ _ hx]; exact hd

/-- On an open domain `Ω`, `SolvesDetSystemOn` depends only on the restriction of `V` to `Ω`. -/
theorem solvesDetSystemOn_congr {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {Ω : Set (Fin 4 → ℝ)}
    (hΩ : IsOpen Ω) {V W : SmoothVecField4} (hVW : ∀ x ∈ Ω, V x = W x) :
    SolvesDetSystemOn C K E ν γ ρ β Ω V ↔ SolvesDetSystemOn C K E ν γ ρ β Ω W :=
  ⟨solvesDetSystemOn_congr_mp hΩ hVW, solvesDetSystemOn_congr_mp hΩ fun x hx ↦ (hVW x hx).symm⟩

lemma mem_lieSpan_iff_span {n : ℕ} {s : Set SmoothVecField4}
    {v : Fin n → SmoothVecField4} (hs : s = Set.range v)
    (hcl : ∀ i j : Fin n, ⁅v i, v j⁆ ∈ Submodule.span ℝ (Set.range v)) (V : SmoothVecField4) :
    V ∈ LieSubalgebra.lieSpan ℝ SmoothVecField4 s ↔ ∃ c : Fin n → ℝ, V = ∑ i, c i • v i := by
  have hsub : (LieSubalgebra.lieSpan ℝ SmoothVecField4 s).toSubmodule =
      Submodule.span ℝ (Set.range v) := by rw [hs]; exact lieSpan_toSubmodule_eq_span v hcl
  constructor
  · intro hV; have hV' : V ∈ Submodule.span ℝ (Set.range v) := by rw [← hsub]; exact hV
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hV'
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩; let L := LieSubalgebra.lieSpan ℝ SmoothVecField4 s
    exact L.sum_mem fun i _ ↦ L.smul_mem (c i)
      (LieSubalgebra.subset_lieSpan (by rw [hs]; exact ⟨i, rfl⟩))

private lemma solvesDetSystemOn_sum {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {Ω : Set (Fin 4 → ℝ)}
    {n : ℕ} {v : Fin n → SmoothVecField4} (hv : ∀ i, SolvesDetSystemOn C K E ν γ ρ β Ω (v i))
    (c : Fin n → ℝ) : SolvesDetSystemOn C K E ν γ ρ β Ω (∑ i, c i • v i) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simpa using solvesDetSystemOn_zero C K E ν γ ρ β Ω
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact solvesDetSystemOn_add (solvesDetSystemOn_smul (c a) (hv a)) ih

lemma solvesDetSystemOn_mem_lieSpan {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {Ω : Set (Fin 4 → ℝ)}
    {n : ℕ} {s : Set SmoothVecField4} {v : Fin n → SmoothVecField4} (hs : s = Set.range v)
    (hcl : ∀ i j : Fin n, ⁅v i, v j⁆ ∈ Submodule.span ℝ (Set.range v))
    (hv : ∀ i, SolvesDetSystemOn C K E ν γ ρ β Ω (v i))
    {W : SmoothVecField4} (hW : W ∈ LieSubalgebra.lieSpan ℝ SmoothVecField4 s) :
    SolvesDetSystemOn C K E ν γ ρ β Ω W := by
  rcases (mem_lieSpan_iff_span hs hcl W).mp hW with ⟨c, rfl⟩; exact solvesDetSystemOn_sum hv c

lemma span_zero_of_lie {k : ℕ} {v : Fin k → SmoothVecField4} {x y : SmoothVecField4}
    (h : ⁅x, y⁆ = 0) : ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range v) := h ▸ Submodule.zero_mem _

lemma span_zero_of_lie_sym {k : ℕ} {v : Fin k → SmoothVecField4} {x y : SmoothVecField4}
    (h : ⁅y, x⁆ = 0) : ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range v) := by
  rw [← lie_skew, h, neg_zero]; exact Submodule.zero_mem _

lemma span_smul_of_lie {k : ℕ} {v : Fin k → SmoothVecField4} (m : Fin k) {c : ℝ}
    {x y : SmoothVecField4} (h : ⁅x, y⁆ = c • v m) : ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range v) :=
  h ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨m, rfl⟩)

lemma span_smul_of_lie_sym {k : ℕ} {v : Fin k → SmoothVecField4} (m : Fin k) {c : ℝ}
    {x y : SmoothVecField4} (h : ⁅y, x⁆ = c • v m) : ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range v) := by
  rw [← lie_skew, h, ← neg_smul]; exact Submodule.smul_mem _ (-c) (Submodule.subset_span ⟨m, rfl⟩)

end DetSystemPredicate

/-! ### 2. Kernel Lie Algebra Classification (Eq. (33)) -/
section KernelClassification

/-- Generic constitutive kernel Lie algebra `g^ker = ⟨∂_t, ∂_w⟩` for `ν ≠ 0`. -/
def algKernelNuNonzero : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfW}

/-- Generic constitutive kernel Lie algebra `⟨∂_t, ∂_z, ∂_w⟩` for `ν = 0`. -/
def algKernelNuZero : LieSubalgebra ℝ SmoothVecField4 :=
  LieSubalgebra.lieSpan ℝ SmoothVecField4 {vfT, vfZ, vfW}

private lemma closed_kernel_nu_nonzero : ∀ i j : Fin 2, ⁅![vfT, vfW] i, ![vfT, vfW] j⁆ ∈
    Submodule.span ℝ (Set.range ![vfT, vfW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp <;> first
    | exact span_zero_of_lie (lie_self _) | exact span_zero_of_lie lie_vfT_vfW
    | exact span_zero_of_lie_sym lie_vfT_vfW

private lemma closed_kernel_nu_zero : ∀ i j : Fin 3, ⁅![vfT, vfZ, vfW] i, ![vfT, vfZ, vfW] j⁆ ∈
    Submodule.span ℝ (Set.range ![vfT, vfZ, vfW]) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> dsimp <;> first
    | exact span_zero_of_lie (lie_self _) | exact span_zero_of_lie lie_vfT_vfZ
    | exact span_zero_of_lie lie_vfT_vfW | exact span_zero_of_lie lie_vfZ_vfW
    | exact span_zero_of_lie_sym lie_vfT_vfZ | exact span_zero_of_lie_sym lie_vfT_vfW
    | exact span_zero_of_lie_sym lie_vfZ_vfW

/-- Kernel Lie algebra classification (`ν ≠ 0`, Eq. (33)):
`V : SmoothVecField4` solves `SolvesDetSystemOn C K E ν γ ρ β {x | x 0 ≠ 0}` for all smooth
positive `(C, K, E)` iff `V ∈ algKernelNuNonzero = ⟨∂_t, ∂_w⟩`. -/
theorem solvesDetSystemOn_kernel_nu_nonzero_iff {ν γ ρ β : ℝ} (hγ : γ ≠ 0) (hν : ν ≠ 0)
    (V : SmoothVecField4) :
    (∀ C K E : ℝ → ℝ, ContDiff ℝ ⊤ C → ContDiff ℝ ⊤ K → ContDiff ℝ ⊤ E →
      (∀ u, 0 < C u ∧ 0 < K u ∧ 0 < E u) →
      SolvesDetSystemOn C K E ν γ ρ β {x : Fin 4 → ℝ | x 0 ≠ 0} V) ↔
    V ∈ algKernelNuNonzero := by
  constructor
  · intro hall
    obtain ⟨hη, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨ξ₀, hξ₀, hνξ₀⟩⟩ := kernel_infinitesimals_classification hγ
      (coordDiff4_of_contDiff (contDiff_coord V 0)) (coordDiff4_of_contDiff (contDiff_coord V 1))
      (fun t u w ↦ ((coordDiff4_of_contDiff (contDiff_coord V 2)).1 t u w).continuous)
      (coordDiff4_of_contDiff (contDiff_coord V 3))
      fun C K E hC hK hE hpos z t u w hz ↦ hall C K E hC hK hE hpos z t u w hz
    have hξ0 : ξ₀ = 0 := (mul_eq_zero.mp hνξ₀).resolve_left hν
    refine (mem_lieSpan_iff_span (by ext; simp; tauto) closed_kernel_nu_nonzero V).mpr
      ⟨![c₁, c₂], SmoothVecField4.ext fun x ↦ ?_⟩
    rw [show x = ![x 0, x 1, x 2, x 3] from by ext i; fin_cases i <;> rfl]
    refine vec4_eq_of_coords ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_two, vecT_apply, vecW_apply, hξ0, hξ₀ (x 0) (x 1) (x 2) (x 3),
        hc₁ (x 0) (x 1) (x 2) (x 3), hη (x 0) (x 1) (x 2) (x 3), hc₂ (x 0) (x 1) (x 2) (x 3)]
  · intro hV C K E _ _ _ _
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) closed_kernel_nu_nonzero
      (fun i ↦ by fin_cases i <;> intro z t u w _ <;>
        first | exact vecT_solvesDeterminingEqs C K E ν γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs C K E ν γ ρ β z t u w) hV

/-- Kernel Lie algebra classification (`ν ≠ 0`, restricted to `0 < x 0`). -/
theorem solvesDetSystemOn_kernel_nu_nonzero_pos_iff {ν γ ρ β : ℝ} (hγ : γ ≠ 0) (hν : ν ≠ 0)
    (V : SmoothVecField4) :
    (∀ C K E : ℝ → ℝ, ContDiff ℝ ⊤ C → ContDiff ℝ ⊤ K → ContDiff ℝ ⊤ E →
      (∀ u, 0 < C u ∧ 0 < K u ∧ 0 < E u) →
      SolvesDetSystemOn C K E ν γ ρ β {x : Fin 4 → ℝ | 0 < x 0} V) ↔
    ∃ W ∈ algKernelNuNonzero, ∀ x : Fin 4 → ℝ, 0 < x 0 → V x = W x := by
  constructor
  · intro hall
    obtain ⟨hη, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨ξ₀, hξ₀, hνξ₀⟩⟩ := kernel_infinitesimals_on_pos hγ
      (coordDiff4_of_contDiff (contDiff_coord V 0)) (coordDiff4_of_contDiff (contDiff_coord V 1))
      (coordDiff4_of_contDiff (contDiff_coord V 3))
      fun C K E hC hK hE hpos z t u w hz ↦ hall C K E hC hK hE hpos z t u w hz
    have hξ0 : ξ₀ = 0 := (mul_eq_zero.mp hνξ₀).resolve_left hν
    refine ⟨c₁ • vfT + c₂ • vfW,
      (mem_lieSpan_iff_span (by ext; simp; tauto) closed_kernel_nu_nonzero _).mpr
        ⟨![c₁, c₂], by simp [Fin.sum_univ_two]⟩, fun x hx ↦ ?_⟩
    rw [show x = ![x 0, x 1, x 2, x 3] from by ext i; fin_cases i <;> rfl]
    refine vec4_eq_of_coords ?_ ?_ ?_ ?_ <;>
      simp [vecT_apply, vecW_apply, hξ0, hξ₀ (x 0) (x 1) (x 2) (x 3) hx,
        hc₁ (x 0) (x 1) (x 2) (x 3) hx, hη (x 0) (x 1) (x 2) (x 3) hx,
        hc₂ (x 0) (x 1) (x 2) (x 3) hx]
  · rintro ⟨W, hW, hVW⟩ C K E _ _ _ _
    refine (solvesDetSystemOn_congr (isOpen_Ioi.preimage (continuous_apply (0 : Fin 4))) hVW).mpr ?_
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) closed_kernel_nu_nonzero
      (fun i ↦ by fin_cases i <;> intro z t u w _ <;>
        first | exact vecT_solvesDeterminingEqs C K E ν γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs C K E ν γ ρ β z t u w) hW

/-- Planar kernel Lie algebra classification (`ν = 0`):
`V : SmoothVecField4` solves `SolvesDetSystemOn C K E 0 γ ρ β {x | x 0 ≠ 0}` for all smooth
positive `(C, K, E)` iff `V ∈ algKernelNuZero = ⟨∂_t, ∂_z, ∂_w⟩`. -/
theorem solvesDetSystemOn_kernel_nu_zero_iff {γ ρ β : ℝ} (hγ : γ ≠ 0) (V : SmoothVecField4) :
    (∀ C K E : ℝ → ℝ, ContDiff ℝ ⊤ C → ContDiff ℝ ⊤ K → ContDiff ℝ ⊤ E →
      (∀ u, 0 < C u ∧ 0 < K u ∧ 0 < E u) →
      SolvesDetSystemOn C K E 0 γ ρ β {x : Fin 4 → ℝ | x 0 ≠ 0} V) ↔
    V ∈ algKernelNuZero := by
  constructor
  · intro hall
    obtain ⟨hη, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨ξ₀, hξ₀, _⟩⟩ := kernel_infinitesimals_classification hγ
      (coordDiff4_of_contDiff (contDiff_coord V 0)) (coordDiff4_of_contDiff (contDiff_coord V 1))
      (fun t u w ↦ ((coordDiff4_of_contDiff (contDiff_coord V 2)).1 t u w).continuous)
      (coordDiff4_of_contDiff (contDiff_coord V 3))
      fun C K E hC hK hE hpos z t u w hz ↦ hall C K E hC hK hE hpos z t u w hz
    refine (mem_lieSpan_iff_span (by ext; simp; tauto) closed_kernel_nu_zero V).mpr
      ⟨![c₁, ξ₀, c₂], SmoothVecField4.ext fun x ↦ ?_⟩
    rw [show x = ![x 0, x 1, x 2, x 3] from by ext i; fin_cases i <;> rfl]
    refine vec4_eq_of_coords ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_three, vecZ_apply, vecT_apply, vecW_apply, hξ₀ (x 0) (x 1) (x 2) (x 3),
        hc₁ (x 0) (x 1) (x 2) (x 3), hη (x 0) (x 1) (x 2) (x 3), hc₂ (x 0) (x 1) (x 2) (x 3)]
  · intro hV C K E _ _ _ _
    exact solvesDetSystemOn_mem_lieSpan (by ext; simp; tauto) closed_kernel_nu_zero
      (fun i ↦ by fin_cases i <;> intro z t u w _ <;>
        first | exact vecT_solvesDeterminingEqs C K E 0 γ ρ β z t u w
              | exact vecZ_solvesDeterminingEqs_nu_zero C K E γ ρ β z t u w
              | exact vecW_solvesDeterminingEqs C K E 0 γ ρ β z t u w) hV

end KernelClassification

end Papers.arxiv_2607_02534
