module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_18978.SBPSplitForms

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multidimensional Volume-Term Design-Order Accuracy (Theorem 5.5)

Formalization of Theorem 5.5 (`5_sbp_cartesian.tex:191-207`) of Artiano–Ranocha
(`arXiv:2603.18978v3`) in the full `d`-dimensional setting (complementing the 1D directional
proof reduction in `Papers.arxiv_2603_18978.SBPSplitForms`), without assuming the SBP property.

## Main declarations

* **Multidimensional nonconservative volume sums**: `sbpNCVolMultidimForm1`–`4`.
* **Multidimensional norm-boundedness and design order**: `IsMultidimNormBoundedFamily`,
  `HasMultidimDesignOrder`, `hasMultidimDesignOrder_of_isMultidimSBPOperator`,
  `tensorNodes`, `tensorDiffMatrix`, `isMultidimNormBoundedFamily_tensorProduct`,
  `hasMultidimDesignOrder_tensorProduct`.
* **Multidimensional design-order accuracy (Theorem 5.5)**:
  `multidim_ncVolForm2_accuracy`, `multidim_ncVolForm3_accuracy`,
  `multidim_ncVolForm1_accuracy`, `multidim_ncVolForm4_accuracy`,
  `multidim_ncVolForm3_accuracy_scaledTrapezoidal_witness`.

## Source correspondence

* `5_sbp_cartesian.tex`, Section 5.2.1 (Theorem 5.5, L191–207) and Section 5.2 (Eqs. (198)–(201)).
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Topology

section MultidimVolumeAccuracy

private lemma differentiableAt_of_contDiff_succ {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ} {f : E → F}
    (hf : ContDiff ℝ (p + 1) f) (x : E) : DifferentiableAt ℝ f x :=
  (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))).differentiable one_ne_zero x

/-- Total `d`-dimensional Form 1 nonconservative volume term summed over coordinate directions
`j : Fin d`. -/
@[expose] noncomputable def sbpNCVolMultidimForm1 {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin r → ℝ)
    (i : Fin N) : Fin r → ℝ :=
  ∑ j : Fin d, sbpNCVolForm1 (D j) (H j) (g j) u i

theorem sbpNCVolMultidimForm1_def {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)) :
    sbpNCVolMultidimForm1 D H g =
      fun u i ↦ ∑ j : Fin d, sbpNCVolForm1 (D j) (H j) (g j) u i := rfl

@[simp, grind =] theorem sbpNCVolMultidimForm1_apply {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin r → ℝ) (i : Fin N) :
    sbpNCVolMultidimForm1 D H g u i = ∑ j : Fin d, sbpNCVolForm1 (D j) (H j) (g j) u i := rfl

/-- Total `d`-dimensional Form 2 nonconservative volume term summed over coordinate directions
`j : Fin d`. -/
@[expose] noncomputable def sbpNCVolMultidimForm2 {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (gVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin r → ℝ) (i : Fin N) : Fin r → ℝ :=
  ∑ j : Fin d, sbpNCVolForm2 (D j) (H j) (gVol j) u i

theorem sbpNCVolMultidimForm2_def {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (gVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → (Fin m → ℝ)) :
    sbpNCVolMultidimForm2 D H gVol =
      fun u i ↦ ∑ j : Fin d, sbpNCVolForm2 (D j) (H j) (gVol j) u i := rfl

@[simp, grind =] theorem sbpNCVolMultidimForm2_apply {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (gVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin r → ℝ) (i : Fin N) :
    sbpNCVolMultidimForm2 D H gVol u i =
      ∑ j : Fin d, sbpNCVolForm2 (D j) (H j) (gVol j) u i := rfl

/-- Total `d`-dimensional Form 3 nonconservative volume term summed over coordinate directions
`j : Fin d`. -/
@[expose] noncomputable def sbpNCVolMultidimForm3 {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin r → ℝ) (i : Fin N) : Fin r → ℝ :=
  ∑ j : Fin d, sbpNCVolForm3 (D j) (HVol j) (g j) u i

theorem sbpNCVolMultidimForm3_def {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)) :
    sbpNCVolMultidimForm3 D HVol g =
      fun u i ↦ ∑ j : Fin d, sbpNCVolForm3 (D j) (HVol j) (g j) u i := rfl

@[simp, grind =] theorem sbpNCVolMultidimForm3_apply {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin r → ℝ) (i : Fin N) :
    sbpNCVolMultidimForm3 D HVol g u i =
      ∑ j : Fin d, sbpNCVolForm3 (D j) (HVol j) (g j) u i := rfl

/-- Total `d`-dimensional Form 4 nonconservative volume term summed over coordinate directions
`j : Fin d`. -/
@[expose] noncomputable def sbpNCVolMultidimForm4 {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HgVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin r → ℝ) (i : Fin N) : Fin r → ℝ :=
  ∑ j : Fin d, sbpNCVolForm4 (D j) (HgVol j) (HVol j) (g j) u i

theorem sbpNCVolMultidimForm4_def {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HgVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)) :
    sbpNCVolMultidimForm4 D HgVol HVol g =
      fun u i ↦ ∑ j : Fin d, sbpNCVolForm4 (D j) (HgVol j) (HVol j) (g j) u i := rfl

@[simp, grind =] theorem sbpNCVolMultidimForm4_apply {d N r m : ℕ}
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HgVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ)
    (g : Fin d → (Fin r → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin r → ℝ) (i : Fin N) :
    sbpNCVolMultidimForm4 D HgVol HVol g u i =
      ∑ j : Fin d, sbpNCVolForm4 (D j) (HgVol j) (HVol j) (g j) u i := rfl

/-- Norm-boundedness of a `d`-dimensional family of differentiation operators `D n j` with mesh
scale `h n > 0`: `‖D n j‖_∞ ≤ C_D / h n` eventually in `l` for each `j : Fin d`. -/
@[expose] def IsMultidimNormBoundedFamily {ι : Type*} (l : Filter ι) {d : ℕ} (N : ι → ℕ)
    (D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) : Prop :=
  ∀ j : Fin d, IsNormBoundedFamily l N (fun n ↦ D n j) h

theorem isMultidimNormBoundedFamily_def {ι : Type*} (l : Filter ι) {d : ℕ} (N : ι → ℕ)
    (D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) :
    IsMultidimNormBoundedFamily l N D h =
      ∀ j : Fin d, IsNormBoundedFamily l N (fun n ↦ D n j) h := rfl

@[simp, grind =] theorem isMultidimNormBoundedFamily_iff {ι : Type*} (l : Filter ι) {d : ℕ}
    (N : ι → ℕ) (D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) :
    IsMultidimNormBoundedFamily l N D h ↔
      ∀ j : Fin d, IsNormBoundedFamily l N (fun n ↦ D n j) h := Iff.rfl

/-- Design-order-`p` accuracy for a `d`-dimensional family `(nodes, D)` at mesh scale `h`: for
every coordinate direction `j : Fin d` and every `C^{p+1}` function `φ : (Fin d → ℝ) → ℝ`,
`|(D n j *ᵥ (φ ∘ nodes n)) i - ∂_{x_j} φ(nodes n i)| ≤ C * |h n| ^ p` eventually in `l`. -/
@[expose] def HasMultidimDesignOrder {ι : Type*} (l : Filter ι) {d : ℕ} (N : ι → ℕ)
    (nodes : ∀ n, Fin (N n) → Fin d → ℝ)
    (D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) : Prop :=
  ∀ (j : Fin d) (φ : (Fin d → ℝ) → ℝ), ContDiff ℝ (p + 1) φ →
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
      |(D n j *ᵥ (φ ∘ nodes n)) i - fderiv ℝ φ (nodes n i) (Pi.single j 1)| ≤
        C * |h n| ^ p

theorem hasMultidimDesignOrder_def {ι : Type*} (l : Filter ι) {d : ℕ} (N : ι → ℕ)
    (nodes : ∀ n, Fin (N n) → Fin d → ℝ)
    (D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) :
    HasMultidimDesignOrder l N nodes D h p =
      ∀ (j : Fin d) (φ : (Fin d → ℝ) → ℝ), ContDiff ℝ (p + 1) φ →
        ∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
          |(D n j *ᵥ (φ ∘ nodes n)) i - fderiv ℝ φ (nodes n i) (Pi.single j 1)| ≤
            C * |h n| ^ p := rfl

@[simp, grind =] theorem hasMultidimDesignOrder_iff {ι : Type*} (l : Filter ι) {d : ℕ}
    (N : ι → ℕ) (nodes : ∀ n, Fin (N n) → Fin d → ℝ)
    (D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) :
    HasMultidimDesignOrder l N nodes D h p ↔
      ∀ (j : Fin d) (φ : (Fin d → ℝ) → ℝ), ContDiff ℝ (p + 1) φ →
        ∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
          |(D n j *ᵥ (φ ∘ nodes n)) i - fderiv ℝ φ (nodes n i) (Pi.single j 1)| ≤
            C * |h n| ^ p := Iff.rfl

/-- Multivariate monomial `z ↦ ∏ l, (z l) ^ (α l)` of exponent `α : Fin d → ℕ`. -/
private def mvMonomial {d : ℕ} (α : Fin d → ℕ) (z : Fin d → ℝ) : ℝ :=
  ∏ l : Fin d, (z l) ^ (α l)

private lemma contDiff_mvMonomial {d : ℕ} (p : ℕ) (α : Fin d → ℕ) :
    ContDiff ℝ p (mvMonomial α) := by
  have heq : mvMonomial α = ∏ l : Fin d, fun z : Fin d → ℝ ↦ (z l) ^ (α l) := by
    ext z; simp [mvMonomial]
  rw [heq]
  exact Finset.prod_induction (fun l ↦ fun z : Fin d → ℝ ↦ (z l) ^ (α l))
    (fun f ↦ ContDiff ℝ p f) (fun _ _ hf₁ hf₂ ↦ hf₁.mul hf₂) contDiff_const
    fun l _ ↦ (contDiff_pi.mp (contDiff_id : ContDiff ℝ p id) l).pow (α l)

private lemma hasDerivAt_single_line {d : ℕ} (y : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ y + t • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add y
  rwa [one_smul] at h

private lemma fderiv_mvMonomial_single {d : ℕ} (α : Fin d → ℕ) (y : Fin d → ℝ)
    (j : Fin d) :
    fderiv ℝ (mvMonomial α) y (Pi.single j 1) =
      (α j : ℝ) * (y j) ^ (α j - 1) * ∏ l ∈ Finset.univ.erase j, (y l) ^ (α l) := by
  have hcd : DifferentiableAt ℝ (mvMonomial α) y :=
    ((contDiff_mvMonomial 1 α).differentiable one_ne_zero) y
  have hline := hasDerivAt_single_line y j
  have hcd' : HasFDerivAt (mvMonomial α) (fderiv ℝ (mvMonomial α) y)
      (y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hcd.hasFDerivAt
  have hcomp : HasDerivAt (mvMonomial α ∘ fun t : ℝ ↦ y + t • Pi.single j (1 : ℝ))
      (fderiv ℝ (mvMonomial α) y (Pi.single j (1 : ℝ))) 0 :=
    hcd'.comp_hasDerivAt 0 hline
  have heq : (mvMonomial α ∘ fun t : ℝ ↦ y + t • Pi.single j (1 : ℝ)) =
      fun t : ℝ ↦ (y j + t) ^ (α j) * ∏ l ∈ Finset.univ.erase j, (y l) ^ (α l) := by
    ext t
    simp only [Function.comp_apply, mvMonomial,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hlj]
  have hpow : HasDerivAt (fun t : ℝ ↦ (y j + t) ^ (α j))
      ((α j : ℝ) * (y j) ^ (α j - 1)) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ y j + t) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add (y j)
    simpa using hadd.fun_pow (α j)
  have hdirect : HasDerivAt
      (fun t : ℝ ↦ (y j + t) ^ (α j) * ∏ l ∈ Finset.univ.erase j, (y l) ^ (α l))
      ((α j : ℝ) * (y j) ^ (α j - 1) * ∏ l ∈ Finset.univ.erase j, (y l) ^ (α l)) 0 :=
    hpow.mul_const _
  rw [heq] at hcomp
  exact hcomp.unique hdirect

private lemma iteratedDeriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {f : E → ℝ} (hf : ContDiff ℝ (p : WithTop ℕ∞) f) (y v : E)
    {m : ℕ} (hm : m ≤ p) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ f (y + s • v)) t =
      iteratedFDeriv ℝ m f (y + t • v) (fun _ ↦ v) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hmp : m ≤ p := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
    have hcd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f := hf.of_le (by exact_mod_cast hm)
    have ihfun : iteratedDeriv m (fun s : ℝ ↦ f (y + s • v)) =
        fun s ↦ iteratedFDeriv ℝ m f (y + s • v) (fun _ ↦ v) :=
      funext fun s ↦ ih hmp s
    rw [iteratedDeriv_succ, ihfun]
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (y + t • v) :=
      (hcd.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)) (y + t • v)
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      have h := ((hasDerivAt_id' t).smul_const v).const_add y
      rwa [one_smul] at h
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ m f (y + s • v))
        (fderiv ℝ (iteratedFDeriv ℝ m f) (y + t • v) v) t :=
      hdiff_iter.hasFDerivAt.comp_hasDerivAt t hline
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun L ↦ L (fun _ ↦ v)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        (‖v‖ ^ m) (fun L ↦ by
          simpa [Finset.prod_const, Finset.card_fin, mul_comm] using
            L.le_opNorm (fun _ : Fin m ↦ v))
    have happ : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ m f (y + s • v) (fun _ ↦ v))
        (fderiv ℝ (iteratedFDeriv ℝ m f) (y + t • v) v (fun _ ↦ v)) t :=
      evalCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    rw [happ.deriv]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := y + t • v)
      (m := fun _ ↦ v)).symm

private lemma continuousMultilinearMap_const_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m d : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ)
    (v : Fin d → E) (c : Fin d → ℝ) :
    L (fun _ : Fin m ↦ ∑ l : Fin d, c l • v l) =
      ∑ σ : Fin m → Fin d, (∏ r : Fin m, c (σ r)) * L (fun r ↦ v (σ r)) := by
  have hpi : L (fun r : Fin m ↦ ∑ l ∈ (Finset.univ : Finset (Fin d)), c l • v l) =
      ∑ σ ∈ (Finset.univ : Finset (Fin m → Fin d)),
        L (fun r ↦ c (σ r) • v (σ r)) := by
    simpa [Fintype.piFinset_univ] using
      L.toMultilinearMap.map_sum_finset
        (fun (_ : Fin m) (l : Fin d) ↦ c l • v l) (fun _ : Fin m ↦ Finset.univ)
  rw [hpi]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [L.map_smul_univ]; rfl

private lemma prod_sub_expand_mvMonomial {d m : ℕ} (σ : Fin m → Fin d) (y z : Fin d → ℝ) :
    ∏ r : Fin m, (z (σ r) - y (σ r)) =
      ∑ S : Finset (Fin m),
        (∏ r ∈ Sᶜ, (-y (σ r))) *
          mvMonomial (fun l : Fin d ↦ (S.filter (fun r ↦ σ r = l)).card) z := by
  have hsub : (∏ r : Fin m, (z (σ r) - y (σ r))) =
      ∏ r ∈ (Finset.univ : Finset (Fin m)), (z (σ r) + (-y (σ r))) := by
    refine Finset.prod_congr rfl fun r _ ↦ sub_eq_add_neg _ _
  rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.compl_eq_univ_sdiff]
  have hmon : (∏ r ∈ S, z (σ r)) =
      mvMonomial (fun l : Fin d ↦ (S.filter (fun r ↦ σ r = l)).card) z := by
    rw [mvMonomial]
    have hpart := Finset.prod_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin d)))
      (g := σ) (f := fun r ↦ z (σ r)) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hpart]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hcongr : ∏ x ∈ S.filter (fun r ↦ σ r = l), z (σ x) =
        ∏ _x ∈ S.filter (fun r ↦ σ r = l), z l :=
      Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.prod_const]
  rw [hmon, mul_comm]

private lemma card_filter_sum_le {d m : ℕ} (σ : Fin m → Fin d) (S : Finset (Fin m)) :
    (∑ l : Fin d, (S.filter (fun r ↦ σ r = l)).card) ≤ m := by
  have hpart : (∑ l : Fin d, (S.filter (fun r ↦ σ r = l)).card) = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r; simp
    · intro l₁ _ l₂ _ hne
      exact Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
        hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)
  exact hpart.symm ▸ (S.card_le_univ.trans_eq (Fintype.card_fin m))

private lemma hasFDerivAt_mvHigherTerm {d m : ℕ} (hm : 2 ≤ m)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ (Fin d → ℝ) × (Fin d → ℝ)) ℝ)
    (y : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ L (fun _ ↦ ((0 : Fin d → ℝ), z - y)))
      (0 : (Fin d → ℝ) →L[ℝ] ℝ) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.mpr
    ⟨min 1 (c / (‖L‖ + 1)), lt_min zero_lt_one (div_pos hc (by linarith [norm_nonneg L])),
      fun v hv ↦ ?_⟩
  rw [dist_zero_right] at hv
  have hv1 : ‖v‖ ≤ 1 := hv.le.trans (min_le_left _ _)
  have hvc : ‖L‖ * ‖v‖ ≤ c := by
    have h1 : ‖v‖ ≤ c / (‖L‖ + 1) := hv.le.trans (min_le_right _ _)
    have h2 : (‖L‖ + 1) * ‖v‖ ≤ c := (le_div_iff₀' (by linarith [norm_nonneg L])).mp h1
    nlinarith [norm_nonneg v, norm_nonneg L]
  have hnorm : ‖((0 : Fin d → ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hzero : L (fun _ ↦ ((0 : Fin d → ℝ), y - y)) = 0 := by
    rw [sub_self]; exact L.map_zero
  have hle : ‖L (fun _ ↦ ((0 : Fin d → ℝ), (y + v) - y))‖ ≤ ‖L‖ * ‖v‖ ^ m := by
    rw [add_sub_cancel_left]
    simpa [Finset.prod_const, Finset.card_fin, hnorm] using
      L.le_opNorm (fun _ : Fin m ↦ ((0 : Fin d → ℝ), v))
  have hpow : ‖v‖ ^ m ≤ ‖v‖ * ‖v‖ := by
    simpa [sq] using pow_le_pow_of_le_one (norm_nonneg _) hv1 hm
  rw [hzero, sub_zero, zero_apply, sub_zero]
  calc ‖L (fun _ ↦ ((0 : Fin d → ℝ), (y + v) - y))‖
      ≤ ‖L‖ * ‖v‖ ^ m := hle
    _ ≤ ‖L‖ * (‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left hpow (norm_nonneg L)
    _ = (‖L‖ * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hvc (norm_nonneg v)

/-- Uniform multidimensional truncation error engine: if `nodes n` stays in the box
`∏ l, [a l, b l]` with coordinatewise diameter `≤ h n`, `D` is norm-bounded
(`‖D n j‖_∞ ≤ C_D / h n`), and `D n j` has `O(|h n|^p)` truncation error on every multivariate
monomial of total degree `≤ p`, then for any `C^{p+1}` two-point function
`Fc : (Fin d → ℝ) × (Fin d → ℝ) → ℝ`, `∑ k, D n j i k * Fc (nodes n i, nodes n k)` approximates
`∂_{z_j} Fc (nodes n i, nodes n i)` to order `|h n|^p` uniformly in `n` and `i`. -/
private lemma uniform_multidim_truncation_of_monomial {ι : Type*} {l : Filter ι} {d p : ℕ}
    {a b : Fin d → ℝ} {N : ι → ℕ} {nodes : ∀ n, Fin (N n) → Fin d → ℝ}
    {D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ} {h : ι → ℝ}
    (hgeom : ∀ᶠ n in l,
      (∀ (i : Fin (N n)) (q : Fin d), nodes n i q ∈ Set.Icc (a q) (b q)) ∧
      (∀ (i k : Fin (N n)) (q : Fin d), |nodes n i q - nodes n k q| ≤ h n))
    (hNB : IsMultidimNormBoundedFamily l N D h)
    (hmon : ∀ (j : Fin d) (α : Fin d → ℕ), (∑ q : Fin d, α q) ≤ p →
      ∃ Cα ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
        |(D n j *ᵥ (mvMonomial α ∘ nodes n)) i -
          fderiv ℝ (mvMonomial α) (nodes n i) (Pi.single j 1)| ≤ Cα * |h n| ^ p)
    (j : Fin d) (Fc : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (hFc : ContDiff ℝ (p + 1) Fc) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
      |(∑ k : Fin (N n), D n j i k * Fc (nodes n i, nodes n k)) -
        fderiv ℝ (fun ξ ↦ Fc (nodes n i, ξ)) (nodes n i) (Pi.single j 1)| ≤
          C * |h n| ^ p := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun q ↦ Set.Icc (a q) (b q))
  have hK_compact : IsCompact K := isCompact_univ_pi fun q ↦ isCompact_Icc
  have hKK_compact : IsCompact (K ×ˢ K) := hK_compact.prod hK_compact
  have hK_conv : Convex ℝ K := convex_pi fun q _ ↦ convex_Icc (a q) (b q)
  have hRemBound : ∃ B ≥ 0, ∀ y ∈ K, ∀ w ∈ K,
      ‖iteratedFDeriv ℝ (p + 1) Fc (y, w)‖ ≤ B := by
    have hcont : Continuous (fun pq : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ‖iteratedFDeriv ℝ (p + 1) Fc pq‖) :=
      (hFc.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).norm
    by_cases hne : (K ×ˢ K).Nonempty
    · obtain ⟨pq₀, _, hmax⟩ := hKK_compact.exists_isMaxOn hne hcont.continuousOn
      refine ⟨‖iteratedFDeriv ℝ (p + 1) Fc pq₀‖, norm_nonneg _, fun y hy w hw ↦
        hmax ⟨hy, hw⟩⟩
    · refine ⟨0, le_rfl, fun y hy w hw ↦ False.elim (hne ⟨(y, w), hy, hw⟩)⟩
  obtain ⟨B, hB0, hB⟩ := hRemBound
  let R : ℝ := ∑ q : Fin d, max |a q| |b q| + 1
  have hR_coord : ∀ q : Fin d, ∀ y ∈ K, |y q| ≤ max |a q| |b q| := fun q y hy ↦ by
    have hyq := hy q trivial
    rw [abs_le]
    have ha : -max |a q| |b q| ≤ a q := by linarith [neg_abs_le (a q), le_max_left |a q| |b q|]
    have hb : b q ≤ max |a q| |b q| := (le_abs_self (b q)).trans (le_max_right |a q| |b q|)
    exact ⟨ha.trans hyq.1, hyq.2.trans hb⟩
  have hDerivBound : ∀ (m : ℕ), ∃ Mm ≥ 0, m ≤ p + 1 →
      ∀ (σ : Fin m → Fin d) (y : Fin d → ℝ), y ∈ K →
        |iteratedFDeriv ℝ m Fc (y, y)
          (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1))| ≤ Mm := by
    intro m
    by_cases hm : m ≤ p + 1
    · have hcont : Continuous (fun y : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ m Fc (y, y)‖) :=
        ((hFc.continuous_iteratedFDeriv (by exact_mod_cast hm)).comp
          (continuous_id.prodMk continuous_id)).norm
      by_cases hKne : K.Nonempty
      · obtain ⟨y₀, _, hmax⟩ := hK_compact.exists_isMaxOn hKne hcont.continuousOn
        refine ⟨‖iteratedFDeriv ℝ m Fc (y₀, y₀)‖, norm_nonneg _, fun _ σ y hy ↦ ?_⟩
        have hle :
            |iteratedFDeriv ℝ m Fc (y, y)
              (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1))| ≤
            ‖iteratedFDeriv ℝ m Fc (y, y)‖ := by
          have h1 := (iteratedFDeriv ℝ m Fc (y, y)).le_opNorm
            (fun r ↦ ((0 : Fin d → ℝ), (Pi.single (σ r) (1 : ℝ) : Fin d → ℝ)))
          have hunit :
              ∀ r : Fin m,
                ‖((0 : Fin d → ℝ), (Pi.single (σ r) (1 : ℝ) : Fin d → ℝ))‖ = 1 :=
            fun r ↦ by simp [Prod.norm_def, Pi.norm_single]
          simpa [Real.norm_eq_abs, hunit, Finset.prod_const_one, mul_one] using h1
        exact hle.trans (hmax hy)
      · exact ⟨0, le_rfl, fun _ _ y hy ↦ False.elim (hKne ⟨y, hy⟩)⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hm⟩
  choose Mm hMm0 hMm using hDerivBound
  have hMon_ex : ∀ (α : Fin d → ℕ), ∃ Cα ≥ 0, (∑ q : Fin d, α q) ≤ p →
      ∀ᶠ n in l, ∀ i : Fin (N n),
        |(D n j *ᵥ (mvMonomial α ∘ nodes n)) i -
          fderiv ℝ (mvMonomial α) (nodes n i) (Pi.single j 1)| ≤ Cα * |h n| ^ p := by
    intro α
    by_cases hα : (∑ q : Fin d, α q) ≤ p
    · obtain ⟨Cα, hCα0, hCα⟩ := hmon j α hα
      exact ⟨Cα, hCα0, fun _ ↦ hCα⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hα⟩
  choose Cα hCα0 hCα_ev using hMon_ex
  let Mbound : ℝ := ∑ q : Fin d, max |a q| |b q| + 1
  have hMbound_coord : ∀ q : Fin d, ∀ y ∈ K, |y q| ≤ Mbound := fun q y hy ↦
    (hR_coord q y hy).trans (by
      have hs : max |a q| |b q| ≤ ∑ q' : Fin d, max |a q'| |b q'| :=
        Finset.single_le_sum (f := fun q' ↦ max |a q'| |b q'|)
          (fun q' _ ↦ le_max_of_le_left (abs_nonneg (a q'))) (Finset.mem_univ q)
      linarith)
  have hMbound0 : 0 ≤ Mbound := by
    have hs : 0 ≤ ∑ q' : Fin d, max |a q'| |b q'| :=
      Finset.sum_nonneg fun q' _ ↦ le_max_of_le_left (abs_nonneg (a q'))
    linarith
  let C_poly : ℝ :=
    ∑ m ∈ Finset.range (p + 1), ∑ σ : Fin m → Fin d, ∑ S : Finset (Fin m),
      ((Mm m / (Nat.factorial m : ℝ)) * Mbound ^ Sᶜ.card) *
        Cα (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card)
  rcases hNB j with ⟨C_D, hCD0, hCD_ev⟩
  let C_rem : ℝ := C_D * (B / (Nat.factorial (p + 1) : ℝ)) + if p = 0 then Mm 1 else 0
  have hC_poly0 : 0 ≤ C_poly := by
    refine Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun S _ ↦ ?_
    exact mul_nonneg (mul_nonneg (div_nonneg (hMm0 m) (Nat.cast_nonneg _)) (pow_nonneg hMbound0 _))
      (hCα0 _)
  have hC_rem0 : 0 ≤ C_rem := by
    refine add_nonneg (mul_nonneg hCD0 (div_nonneg hB0 (Nat.cast_nonneg _))) ?_
    split_ifs <;> [exact hMm0 1; exact le_rfl]
  let monSet : Finset (Fin d → ℕ) :=
    (Finset.range (p + 1)).biUnion fun m ↦
      Finset.univ.biUnion fun σ : Fin m → Fin d ↦
        Finset.univ.image fun S : Finset (Fin m) ↦
          fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card
  have hmon_all : ∀ᶠ n in l, ∀ α ∈ monSet, ∀ i : Fin (N n),
      |(D n j *ᵥ (mvMonomial α ∘ nodes n)) i -
        fderiv ℝ (mvMonomial α) (nodes n i) (Pi.single j 1)| ≤ Cα α * |h n| ^ p := by
    rw [Filter.eventually_all_finset]
    intro α hα
    simp only [monSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, Finset.mem_image,
      true_and] at hα
    rcases hα with ⟨m, hm, σ, S, rfl⟩
    exact hCα_ev _ ((card_filter_sum_le σ S).trans (Nat.le_of_lt_succ hm))
  refine ⟨C_poly + C_rem, add_nonneg hC_poly0 hC_rem0, ?_⟩
  refine ((hgeom.and hCD_ev).and hmon_all).mono
    fun n ⟨⟨⟨hK, hdiam⟩, hhpos, hDbound⟩, hmon_n⟩ i ↦ ?_
  have hnodeK : ∀ k : Fin (N n), nodes n k ∈ K := fun k q _ ↦ hK k q
  let y : Fin d → ℝ := nodes n i
  have hyK : y ∈ K := hnodeK i
  let poly : (Fin d → ℝ) → ℝ := fun z ↦
    ∑ m ∈ Finset.range (p + 1), (1 / (Nat.factorial m : ℝ)) *
      iteratedFDeriv ℝ m Fc (y, y) (fun _ ↦ ((0 : Fin d → ℝ), z - y))
  have hpoly_expand : ∀ z : Fin d → ℝ,
      poly z = ∑ m ∈ Finset.range (p + 1), ∑ σ : Fin m → Fin d, ∑ S : Finset (Fin m),
        ((iteratedFDeriv ℝ m Fc (y, y) (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1)) /
          (Nat.factorial m : ℝ)) * (∏ r ∈ Sᶜ, (-y (σ r)))) *
          mvMonomial (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card) z := by
    intro z
    simp only [poly]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdiff_sum : ((0 : Fin d → ℝ), z - y) =
        ∑ q : Fin d, (z q - y q) • ((0 : Fin d → ℝ), (Pi.single q (1 : ℝ) : Fin d → ℝ)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; simp
      · ext c
        rw [Prod.snd_sum, Finset.sum_apply]
        simp [Pi.single_apply, Finset.mem_univ]
    have hL := continuousMultilinearMap_const_sum (iteratedFDeriv ℝ m Fc (y, y))
      (fun q : Fin d ↦ ((0 : Fin d → ℝ), (Pi.single q (1 : ℝ) : Fin d → ℝ)))
      (fun q : Fin d ↦ z q - y q)
    rw [← hdiff_sum] at hL
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [prod_sub_expand_mvMonomial σ y z, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  have hpoly_fderiv :
      |fderiv ℝ poly y (Pi.single j 1) -
          fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y (Pi.single j 1)| ≤
        (if p = 0 then Mm 1 else 0) * |h n| ^ p := by
    have hcomp_eq : fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y =
        fderiv ℝ Fc (y, y) ∘SL ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ) := by
      have hFc_diff : DifferentiableAt ℝ Fc (y, y) :=
        (hFc.differentiable (by simp)).differentiableAt
      have hinr : HasFDerivAt (fun ξ ↦ (y, ξ))
          (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ)) y :=
        (hasFDerivAt_const _ y).prodMk (hasFDerivAt_id y)
      exact (hFc_diff.hasFDerivAt.comp y hinr).fderiv
    have hterm_fd : ∀ m ∈ Finset.range (p + 1),
        HasFDerivAt (fun z : Fin d → ℝ ↦ (1 / (Nat.factorial m : ℝ)) *
          iteratedFDeriv ℝ m Fc (y, y) (fun _ ↦ ((0 : Fin d → ℝ), z - y)))
          (if m = 1 then fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y else 0) y := fun m _ ↦ by
      rcases m with _ | _ | k
      · simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedFDeriv_zero_apply,
          one_mul, zero_ne_one, ↓reduceIte]
        exact hasFDerivAt_const _ y
      · simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul, ↓reduceIte]
        have hf1 : (fun z : Fin d → ℝ ↦
            iteratedFDeriv ℝ 1 Fc (y, y) (fun _ ↦ ((0 : Fin d → ℝ), z - y))) =
            fun z : Fin d → ℝ ↦
              fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y z - fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y y := by
          ext z
          have hsub_pair :
              ((0 : Fin d → ℝ), z - y) = ((0 : Fin d → ℝ), z) - ((0 : Fin d → ℝ), y) := by
            ext <;> simp
          rw [iteratedFDeriv_one_apply, hcomp_eq, hsub_pair, map_sub]
          simp
        rw [hf1]
        simpa using (fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y).hasFDerivAt.sub_const
          (fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y y)
      · have hne1 : k + 2 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
        simpa using (hasFDerivAt_mvHigherTerm (by omega)
          (iteratedFDeriv ℝ (k + 2) Fc (y, y)) y).const_mul (1 / (Nat.factorial (k + 2) : ℝ))
    have hsum_fd := HasFDerivAt.fun_sum hterm_fd
    have heq_poly : (fun z ↦ ∑ m ∈ Finset.range (p + 1), (1 / (Nat.factorial m : ℝ)) *
        iteratedFDeriv ℝ m Fc (y, y) (fun _ ↦ ((0 : Fin d → ℝ), z - y))) = poly := rfl
    rw [heq_poly] at hsum_fd
    rw [hsum_fd.fderiv]
    simp only [sum_apply]
    rcases p with _ | p'
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, zero_ne_one, ↓reduceIte,
        zero_apply, zero_sub, abs_neg, pow_zero, mul_one]
      have hm1 := hMm 1 le_rfl (fun _ ↦ j) y hyK
      rw [iteratedFDeriv_one_apply] at hm1
      rw [hcomp_eq]
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hm1
    · have h1mem : (1 : ℕ) ∈ Finset.range (p' + 1 + 1) := Finset.mem_range.mpr (by omega)
      have hsum_eq : (∑ m ∈ Finset.range (p' + 1 + 1),
          (if m = 1 then fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y else 0) (Pi.single j 1)) =
          fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y (Pi.single j 1) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro m _ hm1; simp [hm1]
        · intro habs; exact absurd h1mem habs
      rw [hsum_eq, sub_self, abs_zero]
      exact mul_nonneg (by simp) (pow_nonneg (abs_nonneg _) _)
  have hpoly_fderiv_expand :
      fderiv ℝ poly y (Pi.single j 1) =
        ∑ m ∈ Finset.range (p + 1), ∑ σ : Fin m → Fin d, ∑ S : Finset (Fin m),
          ((iteratedFDeriv ℝ m Fc (y, y) (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1)) /
            (Nat.factorial m : ℝ)) * (∏ r ∈ Sᶜ, (-y (σ r)))) *
            fderiv ℝ (mvMonomial (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card)) y
              (Pi.single j 1) := by
    have hfun : poly = fun z ↦
        ∑ m ∈ Finset.range (p + 1), ∑ σ : Fin m → Fin d, ∑ S : Finset (Fin m),
          ((iteratedFDeriv ℝ m Fc (y, y) (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1)) /
            (Nat.factorial m : ℝ)) * (∏ r ∈ Sᶜ, (-y (σ r)))) *
            mvMonomial (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card) z :=
      funext hpoly_expand
    have hdiff_all : ∀ m ∈ Finset.range (p + 1), ∀ σ : Fin m → Fin d,
        ∀ S : Finset (Fin m),
          DifferentiableAt ℝ (fun z ↦
            ((iteratedFDeriv ℝ m Fc (y, y) (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1)) /
              (Nat.factorial m : ℝ)) * (∏ r ∈ Sᶜ, (-y (σ r)))) *
              mvMonomial (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card) z) y :=
      fun m _ σ S ↦
        ((contDiff_mvMonomial 1 _).differentiable one_ne_zero y).const_mul _
    rw [hfun]
    have hf1 : fderiv ℝ (fun z ↦
        ∑ m ∈ Finset.range (p + 1), ∑ σ : Fin m → Fin d, ∑ S : Finset (Fin m),
          ((iteratedFDeriv ℝ m Fc (y, y) (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1)) /
            (Nat.factorial m : ℝ)) * (∏ r ∈ Sᶜ, (-y (σ r)))) *
            mvMonomial (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card) z) y =
        ∑ m ∈ Finset.range (p + 1), ∑ σ : Fin m → Fin d, ∑ S : Finset (Fin m),
          ((iteratedFDeriv ℝ m Fc (y, y) (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1)) /
            (Nat.factorial m : ℝ)) * (∏ r ∈ Sᶜ, (-y (σ r)))) •
            fderiv ℝ (mvMonomial (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card)) y := by
      rw [fderiv_fun_sum (fun m hm ↦ DifferentiableAt.fun_sum fun σ _ ↦
        DifferentiableAt.fun_sum fun S _ ↦ hdiff_all m hm σ S)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [fderiv_fun_sum (fun σ _ ↦ DifferentiableAt.fun_sum fun S _ ↦ hdiff_all m hm σ S)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [fderiv_fun_sum (fun S _ ↦ hdiff_all m hm σ S)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hd := ((contDiff_mvMonomial 1
        (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card)).differentiable
          one_ne_zero y).hasFDerivAt
      exact (hd.const_mul _).fderiv
    rw [hf1]
    simp [sum_apply, smul_eq_mul]
  have hpoly_D_bound :
      |(∑ k : Fin (N n), D n j i k * poly (nodes n k)) - fderiv ℝ poly y (Pi.single j 1)| ≤
        C_poly * |h n| ^ p := by
    have hD_expand : (∑ k : Fin (N n), D n j i k * poly (nodes n k)) =
        ∑ m ∈ Finset.range (p + 1), ∑ σ : Fin m → Fin d, ∑ S : Finset (Fin m),
          ((iteratedFDeriv ℝ m Fc (y, y) (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1)) /
            (Nat.factorial m : ℝ)) * (∏ r ∈ Sᶜ, (-y (σ r)))) *
            (D n j *ᵥ (mvMonomial (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card) ∘
              nodes n)) i := by
      simp_rw [hpoly_expand, Finset.mul_sum, Matrix.mulVec, dotProduct, Function.comp_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hD_expand, hpoly_fderiv_expand, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hCpoly_mul : C_poly * |h n| ^ p =
        ∑ m ∈ Finset.range (p + 1), ∑ σ : Fin m → Fin d, ∑ S : Finset (Fin m),
          (((Mm m / (Nat.factorial m : ℝ)) * Mbound ^ Sᶜ.card) *
            Cα (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card)) * |h n| ^ p := by
      simp only [C_poly, Finset.sum_mul]
    rw [hCpoly_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hmp : m ≤ p + 1 := Nat.le_of_lt (Finset.mem_range.mp hm)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    have hcoeff :
        |((iteratedFDeriv ℝ m Fc (y, y) (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1)) /
            (Nat.factorial m : ℝ)) * (∏ r ∈ Sᶜ, (-y (σ r))))| ≤
          (Mm m / (Nat.factorial m : ℝ)) * Mbound ^ Sᶜ.card := by
      rw [abs_mul, abs_div, Nat.abs_cast, Finset.abs_prod]
      have h1 :
          |iteratedFDeriv ℝ m Fc (y, y)
            (fun r ↦ ((0 : Fin d → ℝ), Pi.single (σ r) 1))| ≤ Mm m :=
        hMm m hmp σ y hyK
      have h2 : (∏ r ∈ Sᶜ, |-y (σ r)|) ≤ Mbound ^ Sᶜ.card := by
        have hgen : ∀ T : Finset (Fin m),
            (∀ r ∈ T, |-y (σ r)| ≤ Mbound) → (∏ r ∈ T, |-y (σ r)|) ≤ Mbound ^ T.card := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a T ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hT a (Finset.mem_insert_self a T))
              (ih fun r hr ↦ hT r (Finset.mem_insert_of_mem hr))
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMbound0
        exact hgen Sᶜ fun r _ ↦ by simpa [abs_neg] using hMbound_coord (σ r) y hyK
      exact mul_le_mul (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)) h2
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (div_nonneg (hMm0 m) (Nat.cast_nonneg _))
    have hα_mem : (fun q : Fin d ↦ (S.filter (fun r ↦ σ r = q)).card) ∈ monSet := by
      simp only [monSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, Finset.mem_image,
        true_and]
      exact ⟨m, Finset.mem_range.mp hm, σ, S, rfl⟩
    have hmon_i := hmon_n _ hα_mem i
    rw [mul_assoc]
    exact mul_le_mul hcoeff hmon_i (abs_nonneg _)
      (mul_nonneg (div_nonneg (hMm0 m) (Nat.cast_nonneg _)) (pow_nonneg hMbound0 _))
  have hrem_point : ∀ k : Fin (N n), |Fc (y, nodes n k) - poly (nodes n k)| ≤
      (B / (Nat.factorial (p + 1) : ℝ)) * |h n| ^ (p + 1) := fun k ↦ by
    let z := nodes n k
    let ψ : ℝ → ℝ := fun t ↦ Fc (y, y + t • (z - y))
    have hψ_cd : ContDiff ℝ (p + 1) ψ :=
      hFc.comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hψ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv (p + 1) ψ t| ≤ B * |h n| ^ (p + 1) := fun t ht ↦ by
      have heq_t : ψ = fun s ↦ Fc ((y, y) + s • ((0 : Fin d → ℝ), z - y)) := by
        ext s; simp [ψ]
      have hpt : (y, y) + t • ((0 : Fin d → ℝ), z - y) = (y, y + t • (z - y)) := by simp
      rw [heq_t, iteratedDeriv_comp_add_smul (p := p + 1) hFc (y, y)
        ((0 : Fin d → ℝ), z - y) le_rfl t, hpt]
      have hconv_mem : y + t • (z - y) ∈ K := by
        have h1t : (1 - t) • y + t • z = y + t • (z - y) := by
          simp [sub_smul, smul_sub]; abel
        rw [← h1t]
        exact hK_conv hyK (hnodeK k) (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hnorm_v : ‖((0 : Fin d → ℝ), z - y)‖ ≤ |h n| := by
        have hzy : ‖z - y‖ ≤ |h n| := by
          rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
          intro q
          rw [Pi.sub_apply, Real.norm_eq_abs]
          exact (hdiam k i q).trans (le_abs_self _)
        simpa [Prod.norm_def] using hzy
      have h1 : |iteratedFDeriv ℝ (p + 1) Fc (y, y + t • (z - y))
            (fun _ : Fin (p + 1) ↦ ((0 : Fin d → ℝ), z - y))| ≤
          ‖iteratedFDeriv ℝ (p + 1) Fc (y, y + t • (z - y))‖ *
            ∏ _ : Fin (p + 1), ‖((0 : Fin d → ℝ), z - y)‖ := by
        simpa [Real.norm_eq_abs] using
          (iteratedFDeriv ℝ (p + 1) Fc (y, y + t • (z - y))).le_opNorm
            (fun _ : Fin (p + 1) ↦ ((0 : Fin d → ℝ), z - y))
      have hB_t := hB y hyK (y + t • (z - y)) hconv_mem
      have hpow : ∏ _ : Fin (p + 1), ‖((0 : Fin d → ℝ), z - y)‖ ≤ |h n| ^ (p + 1) := by
        rw [Finset.prod_const, Finset.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_v _
      exact h1.trans (mul_le_mul hB_t hpow (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB0)
    have hlag := Real.abs_sub_taylorPolyAt_le (f := ψ) (k := p) (a := (0 : ℝ)) (b := 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (fun t _ ↦ (hψ_cd.contDiffAt)) hψ_bound
    have hψ1 : ψ 1 = Fc (y, z) := by simp [ψ]
    have htaylor : Real.taylorPolyAt ψ p 0 1 = poly z := by
      rw [Real.taylorPolyAt_apply]
      simp only [poly, sub_zero, one_pow, mul_one]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have heq_t : ψ = fun s ↦ Fc ((y, y) + s • ((0 : Fin d → ℝ), z - y)) := by
        ext s; simp [ψ]
      rw [heq_t, iteratedDeriv_comp_add_smul (p := p + 1) hFc (y, y)
        ((0 : Fin d → ℝ), z - y) (Nat.le_of_lt (Finset.mem_range.mp hm)) 0]
      simp [div_eq_mul_inv, mul_comm]
    rw [hψ1, htaylor, sub_zero, abs_one, one_pow, mul_one] at hlag
    exact hlag.trans_eq (by ring)
  have hrem_D :
      |∑ k : Fin (N n), D n j i k * (Fc (y, nodes n k) - poly (nodes n k))| ≤
        (C_D * (B / (Nat.factorial (p + 1) : ℝ))) * |h n| ^ p := by
    have hle := abs_mulVec_le_matrixLinftyNorm (D n j)
      (v := fun k ↦ Fc (y, nodes n k) - poly (nodes n k))
      (mul_nonneg (div_nonneg hB0 (Nat.cast_nonneg _)) (pow_nonneg (abs_nonneg _) _))
      hrem_point i
    simp only [Matrix.mulVec, dotProduct] at hle
    have hh_abs : |h n| = h n := abs_of_pos hhpos
    have hpow : |h n| ^ (p + 1) = |h n| * |h n| ^ p := by rw [pow_succ']
    calc |∑ k : Fin (N n), D n j i k * (Fc (y, nodes n k) - poly (nodes n k))|
        ≤ matrixLinftyNorm (D n j) * ((B / (Nat.factorial (p + 1) : ℝ)) * |h n| ^ (p + 1)) := hle
      _ ≤ (C_D * (h n)⁻¹) * ((B / (Nat.factorial (p + 1) : ℝ)) * (|h n| * |h n| ^ p)) := by
          rw [hpow]
          exact mul_le_mul hDbound le_rfl
            (mul_nonneg (div_nonneg hB0 (Nat.cast_nonneg _))
              (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)))
            (mul_nonneg hCD0 (inv_nonneg.mpr hhpos.le))
      _ = (C_D * (B / (Nat.factorial (p + 1) : ℝ))) * |h n| ^ p := by
          rw [hh_abs]
          have hne : h n ≠ 0 := hhpos.ne'
          field_simp [hne]
  have hsplit : (∑ k : Fin (N n), D n j i k * Fc (y, nodes n k)) -
        fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y (Pi.single j 1) =
      ((∑ k : Fin (N n), D n j i k * poly (nodes n k)) - fderiv ℝ poly y (Pi.single j 1)) +
        (fderiv ℝ poly y (Pi.single j 1) - fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y (Pi.single j 1)) +
        (∑ k : Fin (N n), D n j i k * (Fc (y, nodes n k) - poly (nodes n k))) := by
    have hsum_split : (∑ k : Fin (N n), D n j i k * Fc (y, nodes n k)) =
        (∑ k : Fin (N n), D n j i k * poly (nodes n k)) +
          ∑ k : Fin (N n), D n j i k * (Fc (y, nodes n k) - poly (nodes n k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hsplit]
  have htri1 : |(∑ k : Fin (N n), D n j i k * poly (nodes n k) -
        fderiv ℝ poly y (Pi.single j 1)) +
      (fderiv ℝ poly y (Pi.single j 1) -
        fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y (Pi.single j 1)) +
      ∑ k : Fin (N n), D n j i k * (Fc (y, nodes n k) - poly (nodes n k))| ≤
      |∑ k : Fin (N n), D n j i k * poly (nodes n k) -
        fderiv ℝ poly y (Pi.single j 1)| +
      |fderiv ℝ poly y (Pi.single j 1) -
        fderiv ℝ (fun ξ ↦ Fc (y, ξ)) y (Pi.single j 1)| +
      |∑ k : Fin (N n), D n j i k * (Fc (y, nodes n k) - poly (nodes n k))| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  exact htri1.trans ((add_le_add (add_le_add hpoly_D_bound hpoly_fderiv) hrem_D).trans_eq
    (by simp only [C_rem]; ring))

/-- Any family of multidimensional SBP operators of degree `p` (whose nodes lie in a fixed compact
box with diameter `≤ h n` and whose differentiation matrices are norm-bounded) has
multidimensional design order `p`. -/
theorem hasMultidimDesignOrder_of_isMultidimSBPOperator {ι : Type*} {l : Filter ι} {d p : ℕ}
    {a b : Fin d → ℝ} {N Nb : ι → ℕ} {nodes : ∀ n, Fin (N n) → Fin d → ℝ}
    {D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {M : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {R : ∀ n, Matrix (Fin (Nb n)) (Fin (N n)) ℝ}
    {B : ∀ n, Matrix (Fin (Nb n)) (Fin (Nb n)) ℝ}
    {N_op : ∀ n, Fin d → Matrix (Fin (Nb n)) (Fin (Nb n)) ℝ} {h : ι → ℝ}
    (hgeom : ∀ᶠ n in l,
      (∀ (i : Fin (N n)) (q : Fin d), nodes n i q ∈ Set.Icc (a q) (b q)) ∧
      (∀ (i k : Fin (N n)) (q : Fin d), |nodes n i q - nodes n k q| ≤ h n))
    (hNB : IsMultidimNormBoundedFamily l N D h)
    (hSBP : ∀ᶠ n in l, IsMultidimSBPOperator p (D n) (M n) (R n) (B n) (N_op n) (nodes n)) :
    HasMultidimDesignOrder l N nodes D h p := by
  intro j φ hφ
  have hmon : ∀ (j' : Fin d) (α : Fin d → ℕ), (∑ q : Fin d, α q) ≤ p →
      ∃ Cα ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
        |(D n j' *ᵥ (mvMonomial α ∘ nodes n)) i -
          fderiv ℝ (mvMonomial α) (nodes n i) (Pi.single j' 1)| ≤ Cα * |h n| ^ p := by
    intro j' α hα
    refine ⟨0, le_rfl, hSBP.mono fun n hn i ↦ ?_⟩
    have hex : (D n j' *ᵥ (mvMonomial α ∘ nodes n)) i =
        fderiv ℝ (mvMonomial α) (nodes n i) (Pi.single j' 1) := by
      rw [fderiv_mvMonomial_single]
      exact (hn.exact_monomial j' hα i)
    rw [hex, sub_self, abs_zero, zero_mul]
  simpa only [Matrix.mulVec, dotProduct, Function.comp_apply] using
    uniform_multidim_truncation_of_monomial hgeom hNB hmon j
      (fun pq : (Fin d → ℝ) × (Fin d → ℝ) ↦ φ pq.2) (hφ.comp contDiff_snd)

/-- Tensor-product node coordinates in `Fin d → ℝ` from 1D directional grids `xDir`. -/
@[expose] noncomputable def tensorNodes {d : ℕ} (NDir : Fin d → ℕ)
    (xDir : ∀ j : Fin d, Fin (NDir j) → ℝ)
    (i : Fin (Fintype.card (∀ j : Fin d, Fin (NDir j)))) (j : Fin d) : ℝ :=
  xDir j ((Fintype.equivFin (∀ l : Fin d, Fin (NDir l))).symm i j)

/-- Tensor-product differentiation matrix in direction `j` from 1D differentiation matrices
`DDir j` (acting along coordinate `j` and as the identity along all coordinates `l ≠ j`). -/
@[expose] noncomputable def tensorDiffMatrix {d : ℕ} (NDir : Fin d → ℕ)
    (DDir : ∀ j : Fin d, Matrix (Fin (NDir j)) (Fin (NDir j)) ℝ) (j : Fin d) :
    Matrix (Fin (Fintype.card (∀ l : Fin d, Fin (NDir l))))
      (Fin (Fintype.card (∀ l : Fin d, Fin (NDir l)))) ℝ :=
  Matrix.of fun i k ↦
    let pi := (Fintype.equivFin (∀ l : Fin d, Fin (NDir l))).symm i
    let pk := (Fintype.equivFin (∀ l : Fin d, Fin (NDir l))).symm k
    if (∀ l : Fin d, l ≠ j → pk l = pi l) then DDir j (pi j) (pk j) else 0

private lemma sum_tensor_slice {d : ℕ} (NDir : Fin d → ℕ)
    (pi : ∀ l : Fin d, Fin (NDir l)) (j : Fin d) (f : Fin (NDir j) → ℝ) :
    (∑ pk : ∀ l : Fin d, Fin (NDir l),
        if (∀ l : Fin d, l ≠ j → pk l = pi l) then f (pk j) else 0) =
      ∑ r : Fin (NDir j), f r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun pk _ ↦ pk j) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro pk₁ h₁ pk₂ h₂ heq
    funext l
    by_cases hlj : l = j
    · subst hlj; exact heq
    · exact ((Finset.mem_filter.mp h₁).2 l hlj).trans ((Finset.mem_filter.mp h₂).2 l hlj).symm
  · intro r _
    refine ⟨Function.update pi j r, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun l hlj ↦ ?_⟩, ?_⟩
    · exact Function.update_of_ne hlj r pi
    · exact Function.update_self j r pi
  · intro pk _; rfl

private lemma matrixLinftyNorm_tensorDiffMatrix_le {d : ℕ} (NDir : Fin d → ℕ)
    (DDir : ∀ j : Fin d, Matrix (Fin (NDir j)) (Fin (NDir j)) ℝ) (j : Fin d) :
    matrixLinftyNorm (tensorDiffMatrix NDir DDir j) ≤ matrixLinftyNorm (DDir j) := by
  rw [matrixLinftyNorm_le_iff (matrixLinftyNorm_nonneg _)]
  intro i
  let e := Fintype.equivFin (∀ l : Fin d, Fin (NDir l))
  let pi := e.symm i
  have hsum : (∑ k : Fin (Fintype.card (∀ l : Fin d, Fin (NDir l))),
        |tensorDiffMatrix NDir DDir j i k|) =
      ∑ r : Fin (NDir j), |DDir j (pi j) r| := by
    rw [← Equiv.sum_comp e (fun k ↦ |tensorDiffMatrix NDir DDir j i k|)]
    have hite : ∀ pk : ∀ l : Fin d, Fin (NDir l),
        |tensorDiffMatrix NDir DDir j i (e pk)| =
          if (∀ l : Fin d, l ≠ j → pk l = pi l) then |DDir j (pi j) (pk j)| else 0 := by
      intro pk
      have hsymm : (Fintype.equivFin (∀ l : Fin d, Fin (NDir l))).symm (e pk) = pk :=
        e.symm_apply_apply pk
      simp only [tensorDiffMatrix, Matrix.of_apply]
      rw [hsymm]
      change |if (∀ l : Fin d, l ≠ j → pk l = pi l) then DDir j (pi j) (pk j) else 0| = _
      split_ifs <;> simp
    simp_rw [hite]
    exact sum_tensor_slice NDir pi j (fun r ↦ |DDir j (pi j) r|)
  rw [hsum]
  exact sum_abs_row_le_matrixLinftyNorm (DDir j) (pi j)

/-- A tensor product of 1D norm-bounded operator families is multidimensionally norm-bounded. -/
theorem isMultidimNormBoundedFamily_tensorProduct {ι : Type*} {l : Filter ι} {d : ℕ}
    (NDir : Fin d → ι → ℕ)
    (DDir : ∀ j : Fin d, ∀ n, Matrix (Fin (NDir j n)) (Fin (NDir j n)) ℝ) (h : ι → ℝ)
    (hNB : ∀ j : Fin d, IsNormBoundedFamily l (NDir j) (DDir j) h) :
    IsMultidimNormBoundedFamily l (fun n ↦ Fintype.card (∀ j : Fin d, Fin (NDir j n)))
      (fun n ↦ tensorDiffMatrix (fun j ↦ NDir j n) (fun j ↦ DDir j n)) h := by
  intro j
  rcases hNB j with ⟨C_D, hCD0, hCD_ev⟩
  refine ⟨C_D, hCD0, hCD_ev.mono fun n ⟨hhpos, hD⟩ ↦ ⟨hhpos, ?_⟩⟩
  exact (matrixLinftyNorm_tensorDiffMatrix_le _ _ j).trans hD

/-- A tensor product of 1D design-order-`p` operator families on `[a j, b j]` has
multidimensional design order `p` (without assuming the SBP property). -/
theorem hasMultidimDesignOrder_tensorProduct {ι : Type*} {l : Filter ι} {d p : ℕ}
    {a b : Fin d → ℝ} {NDir : Fin d → ι → ℕ} {xL xR : Fin d → ι → ℝ}
    {h : ι → ℝ} {xDir : ∀ j : Fin d, ∀ n, Fin (NDir j n) → ℝ}
    {DDir : ∀ j : Fin d, ∀ n, Matrix (Fin (NDir j n)) (Fin (NDir j n)) ℝ}
    (hgeom : ∀ j : Fin d, ∀ᶠ n in l, IsClosedGrid (xL j n) (xR j n) (xDir j n) ∧
      xL j n ∈ Set.Icc (a j) (b j) ∧ xR j n ∈ Set.Icc (a j) (b j) ∧
      xR j n - xL j n ≤ h n)
    (hNB : ∀ j : Fin d, IsNormBoundedFamily l (NDir j) (DDir j) h)
    (hord : ∀ j : Fin d, HasDesignOrder l (NDir j) (xDir j) (DDir j) h p) :
    HasMultidimDesignOrder l (fun n ↦ Fintype.card (∀ j : Fin d, Fin (NDir j n)))
      (fun n ↦ tensorNodes (fun j ↦ NDir j n) (fun j ↦ xDir j n))
      (fun n ↦ tensorDiffMatrix (fun j ↦ NDir j n) (fun j ↦ DDir j n)) h p := by
  intro j φ hφ
  have hgeom_mv : ∀ᶠ n in l,
      (∀ (i : Fin (Fintype.card (∀ q : Fin d, Fin (NDir q n)))) (q : Fin d),
        tensorNodes (fun l' ↦ NDir l' n) (fun l' ↦ xDir l' n) i q ∈ Set.Icc (a q) (b q)) ∧
      (∀ (i k : Fin (Fintype.card (∀ q : Fin d, Fin (NDir q n)))) (q : Fin d),
        |tensorNodes (fun l' ↦ NDir l' n) (fun l' ↦ xDir l' n) i q -
          tensorNodes (fun l' ↦ NDir l' n) (fun l' ↦ xDir l' n) k q| ≤ h n) := by
    have hgeom_all := Filter.eventually_all.mpr hgeom
    refine hgeom_all.mono fun n hn ↦ ⟨fun i q ↦ ?_, fun i k q ↦ ?_⟩
    · obtain ⟨hG, hxL, hxR, _⟩ := hn q
      exact Set.Icc_subset_Icc hxL.1 hxR.2 (hG.mem_Icc _)
    · obtain ⟨hG, _, _, hlen⟩ := hn q
      exact (hG.abs_sub_le _ _).trans hlen
  have hmon_mv : ∀ (j' : Fin d) (α : Fin d → ℕ), (∑ q : Fin d, α q) ≤ p →
      ∃ Cα ≥ 0, ∀ᶠ n in l,
        ∀ i : Fin (Fintype.card (∀ q : Fin d, Fin (NDir q n))),
          |(tensorDiffMatrix (fun q ↦ NDir q n) (fun q ↦ DDir q n) j' *ᵥ
              (mvMonomial α ∘ tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n))) i -
            fderiv ℝ (mvMonomial α)
              (tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) i) (Pi.single j' 1)| ≤
            Cα * |h n| ^ p := by
    intro j' α _
    obtain ⟨C1, hC10, hC1_ev⟩ := hord j' (fun t : ℝ ↦ t ^ (α j')) (contDiff_id.pow (α j'))
    let R_erase : ℝ := ∏ q ∈ Finset.univ.erase j', (max |a q| |b q|) ^ (α q)
    have hR_erase0 : 0 ≤ R_erase := Finset.prod_nonneg fun q _ ↦
      pow_nonneg (le_max_of_le_left (abs_nonneg (a q))) _
    refine ⟨R_erase * C1, mul_nonneg hR_erase0 hC10,
      (hC1_ev.and (hgeom_mv)).mono fun n ⟨h1d, hbox, _⟩ i ↦ ?_⟩
    let e := Fintype.equivFin (∀ q : Fin d, Fin (NDir q n))
    let pi := e.symm i
    have hmul :
        (tensorDiffMatrix (fun q ↦ NDir q n) (fun q ↦ DDir q n) j' *ᵥ
            (mvMonomial α ∘ tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n))) i =
          (∏ q ∈ Finset.univ.erase j',
              (tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) i q) ^ (α q)) *
            (DDir j' n *ᵥ nodalEval (xDir j' n) (fun t : ℝ ↦ t ^ (α j'))) (pi j') := by
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, nodalEval_apply]
      rw [← Equiv.sum_comp e (fun k ↦
        tensorDiffMatrix (fun q ↦ NDir q n) (fun q ↦ DDir q n) j' i k *
          mvMonomial α (tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) k))]
      have hite : ∀ pk : ∀ q : Fin d, Fin (NDir q n),
          tensorDiffMatrix (fun q ↦ NDir q n) (fun q ↦ DDir q n) j' i (e pk) *
            mvMonomial α (tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) (e pk)) =
            if (∀ q : Fin d, q ≠ j' → pk q = pi q) then
              DDir j' n (pi j') (pk j') *
                ((xDir j' n (pk j')) ^ (α j') *
                  ∏ q ∈ Finset.univ.erase j',
                    (tensorNodes (fun q' ↦ NDir q' n) (fun q' ↦ xDir q' n) i q) ^ (α q))
            else 0 := by
        intro pk
        have hsymm : (Fintype.equivFin (∀ q : Fin d, Fin (NDir q n))).symm (e pk) = pk :=
          e.symm_apply_apply pk
        simp only [tensorDiffMatrix, Matrix.of_apply, mvMonomial, tensorNodes]
        rw [hsymm]
        change (if (∀ q : Fin d, q ≠ j' → pk q = pi q) then
            DDir j' n (pi j') (pk j') else 0) *
            (∏ q : Fin d, (xDir q n (pk q)) ^ (α q)) = _
        split_ifs with hcond
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j')]
          congr 2
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          rw [hcond q (Finset.mem_erase.mp hq).1]
        · exact zero_mul _
      simp_rw [hite]
      rw [sum_tensor_slice (fun q ↦ NDir q n) pi j' (fun r ↦ DDir j' n (pi j') r *
        ((xDir j' n r) ^ (α j') *
          ∏ q ∈ Finset.univ.erase j',
            (tensorNodes (fun q' ↦ NDir q' n) (fun q' ↦ xDir q' n) i q) ^ (α q)))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hfd : fderiv ℝ (mvMonomial α)
          (tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) i) (Pi.single j' 1) =
        (∏ q ∈ Finset.univ.erase j',
            (tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) i q) ^ (α q)) *
          deriv (fun t : ℝ ↦ t ^ (α j')) (xDir j' n (pi j')) := by
      rw [fderiv_mvMonomial_single]
      have hpow_d : deriv (fun t : ℝ ↦ t ^ (α j')) (xDir j' n (pi j')) =
          (α j' : ℝ) * (xDir j' n (pi j')) ^ (α j' - 1) := by
        simp
      rw [hpow_d]
      simp only [tensorNodes, pi, e]
      ring
    rw [hmul, hfd, ← mul_sub, abs_mul]
    have hprod_le :
        |∏ q ∈ Finset.univ.erase j',
            (tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) i q) ^ (α q)| ≤ R_erase := by
      rw [Finset.abs_prod]
      have hgen : ∀ T : Finset (Fin d),
          (∀ q ∈ T,
            |(tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) i q) ^ (α q)| ≤
              (max |a q| |b q|) ^ (α q)) →
          (∏ q ∈ T,
            |(tensorNodes (fun q ↦ NDir q n) (fun q ↦ xDir q n) i q) ^ (α q)|) ≤
            ∏ q ∈ T, (max |a q| |b q|) ^ (α q) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert q T hq ih =>
          rw [Finset.prod_insert hq, Finset.prod_insert hq]
          exact mul_le_mul (hT q (Finset.mem_insert_self q T))
            (ih fun q' hq' ↦ hT q' (Finset.mem_insert_of_mem hq'))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (pow_nonneg (le_max_of_le_left (abs_nonneg (a q))) _)
      refine hgen (Finset.univ.erase j') fun q _ ↦ ?_
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
      have hq := hbox i q
      rw [abs_le]
      have ha : -max |a q| |b q| ≤ a q := by linarith [neg_abs_le (a q), le_max_left |a q| |b q|]
      have hb : b q ≤ max |a q| |b q| := (le_abs_self (b q)).trans (le_max_right |a q| |b q|)
      exact ⟨ha.trans hq.1, hq.2.trans hb⟩
    rw [mul_assoc]
    exact mul_le_mul hprod_le (h1d (pi j')) (abs_nonneg _) hR_erase0
  simpa only [Matrix.mulVec, dotProduct, Function.comp_apply] using
    uniform_multidim_truncation_of_monomial hgeom_mv
      (isMultidimNormBoundedFamily_tensorProduct NDir DDir h hNB) hmon_mv j
      (fun pq : (Fin d → ℝ) × (Fin d → ℝ) ↦ φ pq.2) (hφ.comp contDiff_snd)

/-- Uniform multidimensional componentwise accuracy engine for any `d`-dimensional two-point
volume operator `∑ j, ∑ k, D n j i k * Fc j c (nodes n i, nodes n k)` with
`target n i c = ∑ j, ∂_{z_j} Fc j c (nodes n i, nodes n i)`. -/
private lemma multidim_twoPoint_vec_accuracy {ι : Type*} {l : Filter ι} {d r p : ℕ}
    {a b : Fin d → ℝ} {N : ι → ℕ} {nodes : ∀ n, Fin (N n) → Fin d → ℝ}
    {D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ} {h : ι → ℝ}
    (hgeom : ∀ᶠ n in l,
      (∀ (i : Fin (N n)) (q : Fin d), nodes n i q ∈ Set.Icc (a q) (b q)) ∧
      (∀ (i k : Fin (N n)) (q : Fin d), |nodes n i q - nodes n k q| ≤ h n))
    (hNB : IsMultidimNormBoundedFamily l N D h)
    (hord : HasMultidimDesignOrder l N nodes D h p)
    (Fc : Fin d → Fin r → (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (hFc : ∀ j c, ContDiff ℝ (p + 1) (Fc j c))
    (vol target : ∀ n, Fin (N n) → Fin r → ℝ)
    (hsum : ∀ n i c, vol n i c =
      ∑ j : Fin d, ∑ k : Fin (N n), D n j i k * Fc j c (nodes n i, nodes n k))
    (hderiv : ∀ n i c, (∀ q : Fin d, nodes n i q ∈ Set.Icc (a q) (b q)) →
      target n i c = ∑ j : Fin d,
        fderiv ℝ (fun ξ ↦ Fc j c (nodes n i, ξ)) (nodes n i) (Pi.single j 1)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |vol n i c - target n i c| ≤ C * |h n| ^ p := by
  have hmon : ∀ (j : Fin d) (α : Fin d → ℕ), (∑ q : Fin d, α q) ≤ p →
      ∃ Cα ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
        |(D n j *ᵥ (mvMonomial α ∘ nodes n)) i -
          fderiv ℝ (mvMonomial α) (nodes n i) (Pi.single j 1)| ≤ Cα * |h n| ^ p :=
    fun j α _ ↦ hord j (mvMonomial α) (contDiff_mvMonomial (p + 1) α)
  have hcomp : ∀ (j : Fin d) (c : Fin r), ∃ Cjc ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
      |(∑ k : Fin (N n), D n j i k * Fc j c (nodes n i, nodes n k)) -
        fderiv ℝ (fun ξ ↦ Fc j c (nodes n i, ξ)) (nodes n i) (Pi.single j 1)| ≤
          Cjc * |h n| ^ p :=
    fun j c ↦ uniform_multidim_truncation_of_monomial hgeom hNB hmon j (Fc j c) (hFc j c)
  choose Cjc hCjc0 hCjc_ev using hcomp
  refine ⟨∑ c : Fin r, ∑ j : Fin d, Cjc j c,
    Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun j _ ↦ hCjc0 j c, ?_⟩
  have hev_all : ∀ᶠ n in l, ∀ (j : Fin d) (c : Fin r) (i : Fin (N n)),
      |(∑ k : Fin (N n), D n j i k * Fc j c (nodes n i, nodes n k)) -
        fderiv ℝ (fun ξ ↦ Fc j c (nodes n i, ξ)) (nodes n i) (Pi.single j 1)| ≤
          Cjc j c * |h n| ^ p :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun c ↦ hCjc_ev j c
  refine (hev_all.and hgeom).mono fun n ⟨hn, hbox, _⟩ i c ↦ ?_
  rw [hsum n i c, hderiv n i c (hbox i), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin d,
        |(∑ k : Fin (N n), D n j i k * Fc j c (nodes n i, nodes n k)) -
          fderiv ℝ (fun ξ ↦ Fc j c (nodes n i, ξ)) (nodes n i) (Pi.single j 1)|
      ≤ ∑ j : Fin d, Cjc j c * |h n| ^ p := Finset.sum_le_sum fun j _ ↦ hn j c i
    _ = (∑ j : Fin d, Cjc j c) * |h n| ^ p := (Finset.sum_mul ..).symm
    _ ≤ (∑ c' : Fin r, ∑ j : Fin d, Cjc j c') * |h n| ^ p :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun c' _ ↦ Finset.sum_nonneg fun j _ ↦ hCjc0 j c')
            (Finset.mem_univ c))
          (pow_nonneg (abs_nonneg _) _)

section MultidimFormsAccuracy

variable {ι : Type*} {l : Filter ι} {d r m p : ℕ} {a b : Fin d → ℝ} {N : ι → ℕ}
  {nodes : ∀ n, Fin (N n) → Fin d → ℝ}
  {D : ∀ n, Fin d → Matrix (Fin (N n)) (Fin (N n)) ℝ} {h : ι → ℝ}

private lemma fderiv_comp_single_eq_deriv_line {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : (Fin d → ℝ) → F} {y : Fin d → ℝ}
    (hφ : DifferentiableAt ℝ φ y) (j : Fin d) :
    fderiv ℝ φ y (Pi.single j 1) = deriv (fun t : ℝ ↦ φ (y + t • Pi.single j 1)) 0 := by
  have hline := hasDerivAt_single_line y j
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ y) (y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hφ.hasFDerivAt
  exact (hφ0.comp_hasDerivAt 0 hline).deriv.symm

private lemma hasDerivAt_line_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : (Fin d → ℝ) → F} {y : Fin d → ℝ} {j : Fin d} {f' : F}
    (hφ : HasDerivAt (fun t : ℝ ↦ φ (y + t • Pi.single j 1)) f' 0)
    (hdiff : DifferentiableAt ℝ φ y) :
    fderiv ℝ φ y (Pi.single j 1) = f' := by
  rw [fderiv_comp_single_eq_deriv_line hdiff j, hφ.deriv]

/-- Multidimensional order-`p` accuracy of `sbpNCVolMultidimForm2` (Theorem 5.5, Eq. (199))
without assuming the SBP property. -/
theorem multidim_ncVolForm2_accuracy {Ω : Set (Fin r → ℝ)}
    {H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)}
    {gVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → (Fin m → ℝ)}
    {u : (Fin d → ℝ) → Fin r → ℝ}
    (hgeom : ∀ᶠ n in l,
      (∀ (i : Fin (N n)) (q : Fin d), nodes n i q ∈ Set.Icc (a q) (b q)) ∧
      (∀ (i k : Fin (N n)) (q : Fin d), |nodes n i q - nodes n k q| ≤ h n))
    (hNB : IsMultidimNormBoundedFamily l N D h) (hord : HasMultidimDesignOrder l N nodes D h p)
    (hu : ContDiff ℝ (p + 1) u)
    (hH : ∀ j c l', ContDiff ℝ (p + 1) (fun v ↦ H j v c l'))
    (hΩ : ∀ y ∈ Set.pi Set.univ (fun q ↦ Set.Icc (a q) (b q)), Ω ∈ 𝓝 (u y))
    (hcons : ∀ j, IsConsistentFlux Ω (g j) (gVol j))
    (hsym : ∀ j, IsSymmetricFlux Ω (gVol j))
    (hgVol : ∀ j, ContDiff ℝ (p + 1) (Function.uncurry (gVol j))) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |sbpNCVolMultidimForm2 (D n) H gVol (u ∘ nodes n) i c -
        (∑ j : Fin d, H j (u (nodes n i)) *ᵥ
          fderiv ℝ (g j ∘ u) (nodes n i) (Pi.single j 1)) c| ≤ C * |h n| ^ p := by
  have hpair := (hu.comp contDiff_fst).prodMk (hu.comp contDiff_snd)
  refine multidim_twoPoint_vec_accuracy hgeom hNB hord
    (fun j c q ↦ ∑ l' : Fin m, H j (u q.1) c l' * (2 * gVol j (u q.1) (u q.2) l'))
    (fun j c ↦ ContDiff.sum fun l' _ ↦ ((hH j c l').comp (hu.comp contDiff_fst)).mul
      (contDiff_const.mul (contDiff_pi.mp ((hgVol j).comp hpair) l')))
    (fun n i c ↦ sbpNCVolMultidimForm2 (D n) H gVol (u ∘ nodes n) i c)
    (fun n i c ↦ (∑ j : Fin d, H j (u (nodes n i)) *ᵥ
      fderiv ℝ (g j ∘ u) (nodes n i) (Pi.single j 1)) c)
    (fun n i c ↦ ?_) (fun n i c hxi ↦ ?_)
  · simp only [sbpNCVolMultidimForm2_apply, sbpNCVolForm2_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l' _ ↦ by ring
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    let y := nodes n i
    let uLine : ℝ → Fin r → ℝ := fun t ↦ u (y + t • Pi.single j 1)
    have hdu : HasDerivAt uLine (fderiv ℝ u y (Pi.single j 1)) 0 := by
      have hu_at : HasFDerivAt u (fderiv ℝ u y) (y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using (differentiableAt_of_contDiff_succ hu y).hasFDerivAt
      exact hu_at.comp_hasDerivAt 0 (hasDerivAt_single_line y j)
    have hdgVol := differentiableAt_of_contDiff_succ (hgVol j) (u y, u y)
    have hy_mem : y ∈ Set.pi Set.univ (fun q ↦ Set.Icc (a q) (b q)) := fun q _ ↦ hxi q
    have hdgVol_line : HasFDerivAt (Function.uncurry (gVol j))
        (fderiv ℝ (Function.uncurry (gVol j)) (u y, u y)) (uLine 0, uLine 0) := by
      simpa only [uLine, zero_smul, add_zero] using hdgVol.hasFDerivAt
    have hΩ_line : Ω ∈ 𝓝 (uLine 0) := by
      simpa only [uLine, zero_smul, add_zero] using hΩ y hy_mem
    have hgu_line : HasDerivAt (g j ∘ uLine)
        (fderiv ℝ (g j) (u y) (fderiv ℝ u y (Pi.single j 1))) 0 :=
      (hasDerivAt_flux_comp_of_isConsistent_isSymmetric
        hdu hΩ_line (hcons j) (hsym j) hdgVol_line).congr_deriv
        (by simp only [uLine, zero_smul, add_zero])
    have hgu_diff : DifferentiableAt ℝ (g j ∘ u) y := by
      have hg_fdiff : DifferentiableAt ℝ (g j) (u y) := by
        have hev_eq : g j =ᶠ[𝓝 (u y)] (fun v ↦ gVol j v v) :=
          Filter.eventually_of_mem (hΩ y hy_mem) fun v hv ↦ ((hcons j).apply hv).symm
        have hdiag_diff : DifferentiableAt ℝ (fun v ↦ gVol j v v) (u y) :=
          differentiableAt_of_contDiff_succ ((hgVol j).comp (contDiff_id.prodMk contDiff_id)) (u y)
        exact hdiag_diff.congr_of_eventuallyEq hev_eq
      exact hg_fdiff.comp y (differentiableAt_of_contDiff_succ hu y)
    have hgu_single : fderiv ℝ (g j ∘ u) y (Pi.single j 1) = deriv (g j ∘ uLine) 0 :=
      fderiv_comp_single_eq_deriv_line hgu_diff j
    have hFc_diff : DifferentiableAt ℝ (fun ξ ↦
        ∑ l' : Fin m, H j (u y) c l' * (2 * gVol j (u y) (u ξ) l')) y :=
      differentiableAt_of_contDiff_succ
        (ContDiff.sum fun l' _ ↦ ((hH j c l').comp contDiff_const).mul
          (contDiff_const.mul (contDiff_pi.mp ((hgVol j).comp
            (contDiff_const.prodMk hu)) l'))) y
    refine (hasDerivAt_line_of_hasDerivAt ?_ hFc_diff).symm
    simp only [Matrix.mulVec, dotProduct]
    refine HasDerivAt.fun_sum fun l' _ ↦ ?_
    have hg_l' : HasDerivAt (fun t ↦ 2 * gVol j (u y) (uLine t) l')
        (fderiv ℝ (g j ∘ u) y (Pi.single j 1) l') 0 := by
      rw [hgu_single, hgu_line.deriv]
      have h2 := hasDerivAt_pi.mp
        (hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric
          hdu hΩ_line (hcons j) (hsym j) hdgVol_line) l'
      simpa only [uLine, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul] using h2
    exact hg_l'.const_mul (H j (u y) c l')

/-- Multidimensional order-`p` accuracy of `sbpNCVolMultidimForm3` (Theorem 5.5, Eq. (200))
without assuming the SBP property or symmetry of `HVol`. -/
theorem multidim_ncVolForm3_accuracy {Ω : Set (Fin r → ℝ)}
    {H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {HVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)} {u : (Fin d → ℝ) → Fin r → ℝ}
    (hgeom : ∀ᶠ n in l,
      (∀ (i : Fin (N n)) (q : Fin d), nodes n i q ∈ Set.Icc (a q) (b q)) ∧
      (∀ (i k : Fin (N n)) (q : Fin d), |nodes n i q - nodes n k q| ≤ h n))
    (hNB : IsMultidimNormBoundedFamily l N D h) (hord : HasMultidimDesignOrder l N nodes D h p)
    (hu : ContDiff ℝ (p + 1) u) (hg : ∀ j, ContDiff ℝ (p + 1) (g j))
    (hΩ : ∀ y ∈ Set.pi Set.univ (fun q ↦ Set.Icc (a q) (b q)), u y ∈ Ω)
    (hcons : ∀ j, IsConsistentFlux Ω (H j) (HVol j))
    (hHVol : ∀ j c l',
      ContDiff ℝ (p + 1) (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦ HVol j q.1 q.2 c l')) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |sbpNCVolMultidimForm3 (D n) HVol g (u ∘ nodes n) i c -
        (∑ j : Fin d, H j (u (nodes n i)) *ᵥ
          fderiv ℝ (g j ∘ u) (nodes n i) (Pi.single j 1)) c| ≤ C * |h n| ^ p := by
  have hpair := (hu.comp contDiff_fst).prodMk (hu.comp contDiff_snd)
  refine multidim_twoPoint_vec_accuracy hgeom hNB hord
    (fun j c q ↦ ∑ l' : Fin m, HVol j (u q.1) (u q.2) c l' * (g j (u q.2) l' - g j (u q.1) l'))
    (fun j c ↦ ContDiff.sum fun l' _ ↦ ((hHVol j c l').comp hpair).mul
      ((contDiff_pi.mp ((hg j).comp (hu.comp contDiff_snd)) l').sub
        (contDiff_pi.mp ((hg j).comp (hu.comp contDiff_fst)) l')))
    (fun n i c ↦ sbpNCVolMultidimForm3 (D n) HVol g (u ∘ nodes n) i c)
    (fun n i c ↦ (∑ j : Fin d, H j (u (nodes n i)) *ᵥ
      fderiv ℝ (g j ∘ u) (nodes n i) (Pi.single j 1)) c)
    (fun n i c ↦ ?_) (fun n i c hxi ↦ ?_)
  · simp only [sbpNCVolMultidimForm3_apply, sbpNCVolForm3_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, Matrix.mulVec, dotProduct, vecJump_apply, Pi.sub_apply]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    let y := nodes n i
    let uLine : ℝ → Fin r → ℝ := fun t ↦ u (y + t • Pi.single j 1)
    have hgu_diff : DifferentiableAt ℝ (g j ∘ u) y :=
      differentiableAt_of_contDiff_succ ((hg j).comp hu) y
    have hgu_line : HasDerivAt (g j ∘ uLine) (fderiv ℝ (g j ∘ u) y (Pi.single j 1)) 0 := by
      have hgu_at : HasFDerivAt (g j ∘ u) (fderiv ℝ (g j ∘ u) y)
          (y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using hgu_diff.hasFDerivAt
      exact hgu_at.comp_hasDerivAt 0 (hasDerivAt_single_line y j)
    have hFc_diff : DifferentiableAt ℝ (fun ξ ↦
        ∑ l' : Fin m, HVol j (u y) (u ξ) c l' * (g j (u ξ) l' - g j (u y) l')) y :=
      differentiableAt_of_contDiff_succ
        (ContDiff.sum fun l' _ ↦
          ((hHVol j c l').comp (contDiff_const.prodMk hu)).mul
            ((contDiff_pi.mp ((hg j).comp hu) l').sub contDiff_const)) y
    refine (hasDerivAt_line_of_hasDerivAt ?_ hFc_diff).symm
    simp only [Matrix.mulVec, dotProduct]
    refine HasDerivAt.fun_sum fun l' _ ↦ ?_
    have hH_diff : DifferentiableAt ℝ (fun ξ ↦ HVol j (u y) (u ξ) c l') y :=
      differentiableAt_of_contDiff_succ
        ((hHVol j c l').comp (contDiff_const (c := u y) |>.prodMk hu)) y
    have hH_at : HasFDerivAt (fun ξ ↦ HVol j (u y) (u ξ) c l')
        (fderiv ℝ (fun ξ ↦ HVol j (u y) (u ξ) c l') y)
        (y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
      rw [zero_smul, add_zero]
      exact hH_diff.hasFDerivAt
    have hH_line := hH_at.comp_hasDerivAt 0 (hasDerivAt_single_line y j)
    have hg_l' : HasDerivAt (fun t ↦ g j (uLine t) l' - g j (u y) l')
        (fderiv ℝ (g j ∘ u) y (Pi.single j 1) l') 0 := by
      simpa using (hasDerivAt_pi.mp hgu_line l').sub_const (g j (u y) l')
    have hcons_jl : HVol j (u y) (u y) c l' = H j (u y) c l' :=
      congr_fun (congr_fun ((hcons j).apply (hΩ y (fun q _ ↦ hxi q))) c) l'
    simpa [uLine, zero_smul, add_zero, hcons_jl] using hH_line.fun_mul hg_l'

/-- Multidimensional order-`p` accuracy of `sbpNCVolMultidimForm1` as the `HVol j v _ = H j v`
special case of `multidim_ncVolForm3_accuracy`. -/
theorem multidim_ncVolForm1_accuracy
    {H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)} {u : (Fin d → ℝ) → Fin r → ℝ}
    (hgeom : ∀ᶠ n in l,
      (∀ (i : Fin (N n)) (q : Fin d), nodes n i q ∈ Set.Icc (a q) (b q)) ∧
      (∀ (i k : Fin (N n)) (q : Fin d), |nodes n i q - nodes n k q| ≤ h n))
    (hNB : IsMultidimNormBoundedFamily l N D h) (hord : HasMultidimDesignOrder l N nodes D h p)
    (hu : ContDiff ℝ (p + 1) u) (hg : ∀ j, ContDiff ℝ (p + 1) (g j))
    (hH : ∀ j c l', ContDiff ℝ (p + 1) (fun v ↦ H j v c l')) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |sbpNCVolMultidimForm1 (D n) H g (u ∘ nodes n) i c -
        (∑ j : Fin d, H j (u (nodes n i)) *ᵥ
          fderiv ℝ (g j ∘ u) (nodes n i) (Pi.single j 1)) c| ≤ C * |h n| ^ p :=
  multidim_ncVolForm3_accuracy (Ω := Set.univ) (HVol := fun j v _ ↦ H j v)
    hgeom hNB hord hu hg (fun _ _ ↦ trivial) (fun _ _ _ ↦ rfl)
    (fun j c l' ↦ (hH j c l').comp contDiff_fst)

/-- Multidimensional order-`p` accuracy of `sbpNCVolMultidimForm4` (Theorem 5.5, Eq. (201))
without assuming the SBP property. -/
theorem multidim_ncVolForm4_accuracy {Ω : Set (Fin r → ℝ)}
    {H : Fin d → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {HgVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → (Fin r → ℝ)}
    {HVol : Fin d → (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {g : Fin d → (Fin r → ℝ) → (Fin m → ℝ)} {u : (Fin d → ℝ) → Fin r → ℝ}
    (hgeom : ∀ᶠ n in l,
      (∀ (i : Fin (N n)) (q : Fin d), nodes n i q ∈ Set.Icc (a q) (b q)) ∧
      (∀ (i k : Fin (N n)) (q : Fin d), |nodes n i q - nodes n k q| ≤ h n))
    (hNB : IsMultidimNormBoundedFamily l N D h) (hord : HasMultidimDesignOrder l N nodes D h p)
    (hu : ContDiff ℝ (p + 1) u) (hg : ∀ j, ContDiff ℝ (p + 1) (g j))
    (hΩ : ∀ y ∈ Set.pi Set.univ (fun q ↦ Set.Icc (a q) (b q)), Ω ∈ 𝓝 (u y))
    (hcons_Hg : ∀ j, IsConsistentFlux Ω (fun v ↦ H j v *ᵥ g j v) (HgVol j))
    (hsym_Hg : ∀ j, IsSymmetricFlux Ω (HgVol j))
    (hHgVol : ∀ j, ContDiff ℝ (p + 1) (Function.uncurry (HgVol j)))
    (hcons_H : ∀ j, IsConsistentFlux Ω (H j) (HVol j))
    (hsym_H : ∀ j, IsSymmetricFlux Ω (HVol j))
    (hHVol : ∀ j c l',
      ContDiff ℝ (p + 1) (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦ HVol j q.1 q.2 c l')) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |sbpNCVolMultidimForm4 (D n) HgVol HVol g (u ∘ nodes n) i c -
        (∑ j : Fin d, H j (u (nodes n i)) *ᵥ
          fderiv ℝ (g j ∘ u) (nodes n i) (Pi.single j 1)) c| ≤ C * |h n| ^ p := by
  have hpair := (hu.comp contDiff_fst).prodMk (hu.comp contDiff_snd)
  refine multidim_twoPoint_vec_accuracy hgeom hNB hord
    (fun j c q ↦ 2 * HgVol j (u q.1) (u q.2) c -
      ∑ l' : Fin m, (2 * HVol j (u q.1) (u q.2) c l') * g j (u q.1) l')
    (fun j c ↦ (contDiff_const.mul (contDiff_pi.mp ((hHgVol j).comp hpair) c)).sub
      (ContDiff.sum fun l' _ ↦ (contDiff_const.mul ((hHVol j c l').comp hpair)).mul
        (contDiff_pi.mp ((hg j).comp (hu.comp contDiff_fst)) l')))
    (fun n i c ↦ sbpNCVolMultidimForm4 (D n) HgVol HVol g (u ∘ nodes n) i c)
    (fun n i c ↦ (∑ j : Fin d, H j (u (nodes n i)) *ᵥ
      fderiv ℝ (g j ∘ u) (nodes n i) (Pi.single j 1)) c)
    (fun n i c ↦ ?_) (fun n i c hxi ↦ ?_)
  · simp only [sbpNCVolMultidimForm4_apply, sbpNCVolForm4_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Function.comp_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun l' _ ↦ by ring
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    let y := nodes n i
    let uLine : ℝ → Fin r → ℝ := fun t ↦ u (y + t • Pi.single j 1)
    have hdu : HasDerivAt uLine (fderiv ℝ u y (Pi.single j 1)) 0 := by
      have hu_at : HasFDerivAt u (fderiv ℝ u y) (y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using (differentiableAt_of_contDiff_succ hu y).hasFDerivAt
      exact hu_at.comp_hasDerivAt 0 (hasDerivAt_single_line y j)
    have hgu_diff : DifferentiableAt ℝ (g j ∘ u) y :=
      differentiableAt_of_contDiff_succ ((hg j).comp hu) y
    have hgu_line : HasDerivAt (g j ∘ uLine) (fderiv ℝ (g j ∘ u) y (Pi.single j 1)) 0 := by
      have hgu_at : HasFDerivAt (g j ∘ u) (fderiv ℝ (g j ∘ u) y)
          (y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using hgu_diff.hasFDerivAt
      exact hgu_at.comp_hasDerivAt 0 (hasDerivAt_single_line y j)
    have hdHgVol := differentiableAt_of_contDiff_succ (hHgVol j) (u y, u y)
    have hy_mem : y ∈ Set.pi Set.univ (fun q ↦ Set.Icc (a q) (b q)) := fun q _ ↦ hxi q
    have hΩ_line : Ω ∈ 𝓝 (uLine 0) := by
      simpa only [uLine, zero_smul, add_zero] using hΩ y hy_mem
    have hFc_diff : DifferentiableAt ℝ (fun ξ ↦
        2 * HgVol j (u y) (u ξ) c -
          ∑ l' : Fin m, (2 * HVol j (u y) (u ξ) c l') * g j (u y) l') y :=
      differentiableAt_of_contDiff_succ
        ((contDiff_const.mul (contDiff_pi.mp ((hHgVol j).comp
            (contDiff_const.prodMk hu)) c)).sub
          (ContDiff.sum fun l' _ ↦
            (contDiff_const.mul ((hHVol j c l').comp (contDiff_const.prodMk hu))).mul
              contDiff_const)) y
    refine (hasDerivAt_line_of_hasDerivAt ?_ hFc_diff).symm
    have hH_cl : ∀ l' : Fin m,
        HasDerivAt (fun t ↦ 2 * HVol j (u y) (uLine t) c l')
          (fderiv ℝ (fun v ↦ H j v c l') (u y) (fderiv ℝ u y (Pi.single j 1))) 0 ∧
        HasDerivAt (fun t ↦ H j (uLine t) c l')
          (fderiv ℝ (fun v ↦ H j v c l') (u y) (fderiv ℝ u y (Pi.single j 1))) 0 :=
      fun l' ↦ by
        have hcons_l : IsConsistentFlux Ω (fun v ↦ H j v c l') (fun v w ↦ HVol j v w c l') :=
          fun v hv ↦ congr_fun (congr_fun ((hcons_H j).apply hv) c) l'
        have hsym_l : IsSymmetricFlux Ω (fun v w ↦ HVol j v w c l') :=
          fun v hv w hw ↦ congr_fun (congr_fun ((hsym_H j).apply hv hw) c) l'
        have hd_l := differentiableAt_of_contDiff_succ (hHVol j c l') (u y, u y)
        have hd_l' : HasFDerivAt (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦ HVol j q.1 q.2 c l')
            (fderiv ℝ (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦ HVol j q.1 q.2 c l') (u y, u y))
            (uLine 0, uLine 0) := by
          simpa only [uLine, zero_smul, add_zero] using hd_l.hasFDerivAt
        refine ⟨?_, ?_⟩
        · simpa only [uLine, zero_smul, add_zero, smul_eq_mul] using
            hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric
              hdu hΩ_line hcons_l hsym_l hd_l'
        · simpa only [uLine, zero_smul, add_zero] using
            hasDerivAt_flux_comp_of_isConsistent_isSymmetric
              hdu hΩ_line hcons_l hsym_l hd_l'
    have hprod_sum : HasDerivAt (fun t ↦ (H j (uLine t) *ᵥ g j (uLine t)) c)
        (∑ l' : Fin m, (fderiv ℝ (fun v ↦ H j v c l') (u y) (fderiv ℝ u y (Pi.single j 1)) *
            g j (u y) l' + H j (u y) c l' * fderiv ℝ (g j ∘ u) y (Pi.single j 1) l')) 0 := by
      have hterm : ∀ l' ∈ (Finset.univ : Finset (Fin m)),
          HasDerivAt (fun t ↦ H j (uLine t) c l' * g j (uLine t) l')
            (fderiv ℝ (fun v ↦ H j v c l') (u y) (fderiv ℝ u y (Pi.single j 1)) *
                g j (u y) l' +
              H j (u y) c l' * fderiv ℝ (g j ∘ u) y (Pi.single j 1) l') 0 := fun l' _ ↦
        ((hH_cl l').2.fun_mul (hasDerivAt_pi.mp hgu_line l')).congr_deriv
          (by simp only [uLine, Function.comp_apply, zero_smul, add_zero])
      have hsum := HasDerivAt.fun_sum hterm
      simpa only [Matrix.mulVec, dotProduct, uLine, zero_smul, add_zero] using hsum
    have hdHg_line : HasFDerivAt (Function.uncurry (HgVol j))
        (fderiv ℝ (Function.uncurry (HgVol j)) (u y, u y)) (uLine 0, uLine 0) := by
      simpa only [uLine, zero_smul, add_zero] using hdHgVol.hasFDerivAt
    have hHg_comp := hasDerivAt_pi.mp (hasDerivAt_flux_comp_of_isConsistent_isSymmetric
      hdu hΩ_line (hcons_Hg j) (hsym_Hg j) hdHg_line) c
    have hHg_right : HasDerivAt (fun t ↦ 2 * HgVol j (u y) (uLine t) c)
        (fderiv ℝ (fun v ↦ H j v *ᵥ g j v) (u y) (fderiv ℝ u y (Pi.single j 1)) c) 0 := by
      have h2 := hasDerivAt_pi.mp
        (hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric
          hdu hΩ_line (hcons_Hg j) (hsym_Hg j) hdHg_line) c
      simpa only [uLine, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul] using h2
    have hHg_comp' : HasDerivAt (fun t ↦ (H j (uLine t) *ᵥ g j (uLine t)) c)
        (fderiv ℝ (fun v ↦ H j v *ᵥ g j v) (u y) (fderiv ℝ u y (Pi.single j 1)) c) 0 := by
      simpa only [uLine, zero_smul, add_zero] using hHg_comp
    rw [hHg_comp'.unique hprod_sum] at hHg_right
    have hsub := hHg_right.sub
      (HasDerivAt.fun_sum fun l' (_ : l' ∈ (Finset.univ : Finset (Fin m))) ↦
        (hH_cl l').1.mul_const (g j (u y) l'))
    have hval :
        (∑ l' : Fin m, (fderiv ℝ (fun v ↦ H j v c l') (u y) (fderiv ℝ u y (Pi.single j 1)) *
            g j (u y) l' + H j (u y) c l' * fderiv ℝ (g j ∘ u) y (Pi.single j 1) l')) -
          ∑ l' : Fin m, fderiv ℝ (fun v ↦ H j v c l') (u y) (fderiv ℝ u y (Pi.single j 1)) *
            g j (u y) l' =
          (H j (u y) *ᵥ fderiv ℝ (g j ∘ u) y (Pi.single j 1)) c := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, add_sub_cancel_left]
    rwa [hval] at hsub

end MultidimFormsAccuracy

/-- Concrete 2D non-vacuity witness for `multidim_ncVolForm3_accuracy`: on the tensor-product
rescaled trapezoidal SBP family on `[0, (n + 1)⁻¹]² ⊆ [0, 1]²`, `sbpNCVolMultidimForm3` with
`HVol_j(v, w) = {{v}}` approximates `∑ j, u ∂_{x_j}(u²)` for `u(x) = (x₀ + x₁)²` to first
order `O(h_n)`. -/
theorem multidim_ncVolForm3_accuracy_scaledTrapezoidal_witness :
    ∃ C ≥ 0, ∀ᶠ n in Filter.atTop,
      ∀ (i : Fin (Fintype.card (∀ _ : Fin 2, Fin 2))) (c : Fin 1),
        |sbpNCVolMultidimForm3
            (tensorDiffMatrix (fun _ : Fin 2 ↦ 2) (fun _ ↦ scaledTrapezoidalDiff n))
            (fun (_ : Fin 2) (v w : Fin 1 → ℝ) ↦
              Matrix.of fun (_ _ : Fin 1) ↦ scalarMean (v 0) (w 0))
            (fun (_ : Fin 2) (v : Fin 1 → ℝ) (_ : Fin 1) ↦ (v 0) ^ 2)
            ((fun (x : Fin 2 → ℝ) (_ : Fin 1) ↦ (x 0 + x 1) ^ 2) ∘
              tensorNodes (fun _ : Fin 2 ↦ 2) (fun _ ↦ scaledTrapezoidalGrid n)) i c -
          (∑ j : Fin 2,
            (Matrix.of fun (_ _ : Fin 1) ↦
              (tensorNodes (fun _ : Fin 2 ↦ 2) (fun _ ↦ scaledTrapezoidalGrid n) i 0 +
                tensorNodes (fun _ : Fin 2 ↦ 2) (fun _ ↦ scaledTrapezoidalGrid n) i 1) ^ 2) *ᵥ
              fderiv ℝ ((fun (v : Fin 1 → ℝ) (_ : Fin 1) ↦ (v 0) ^ 2) ∘
                (fun (x : Fin 2 → ℝ) (_ : Fin 1) ↦ (x 0 + x 1) ^ 2))
                (tensorNodes (fun _ : Fin 2 ↦ 2) (fun _ ↦ scaledTrapezoidalGrid n) i)
                (Pi.single j 1)) c| ≤
          C * |scaledTrapezoidalStep n| ^ 1 := by
  have hcoord : ContDiff ℝ (1 + 1) (fun v : Fin 1 → ℝ ↦ v 0) := contDiff_pi.mp contDiff_id 0
  have hx0 : ContDiff ℝ (1 + 1) (fun x : Fin 2 → ℝ ↦ x 0) := contDiff_pi.mp contDiff_id 0
  have hx1 : ContDiff ℝ (1 + 1) (fun x : Fin 2 → ℝ ↦ x 1) := contDiff_pi.mp contDiff_id 1
  have hu_cd : ContDiff ℝ (1 + 1) (fun (x : Fin 2 → ℝ) (_ : Fin 1) ↦ (x 0 + x 1) ^ 2) :=
    contDiff_pi.mpr fun _ ↦ (hx0.add hx1).pow 2
  have hgeom1 : ∀ j : Fin 2, ∀ᶠ n in Filter.atTop,
      IsClosedGrid 0 (scaledTrapezoidalStep n) (scaledTrapezoidalGrid n) ∧
        (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        scaledTrapezoidalStep n ∈ Set.Icc (0 : ℝ) 1 ∧
        scaledTrapezoidalStep n - 0 ≤ scaledTrapezoidalStep n := fun _ ↦
    Filter.Eventually.of_forall fun n ↦
      ⟨isClosedGrid_scaledTrapezoidalGrid n, ⟨le_rfl, zero_le_one⟩,
        ⟨(scaledTrapezoidalStep_pos n).le,
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩, by linarith⟩
  have hgeom_mv : ∀ᶠ n in Filter.atTop,
      (∀ (i : Fin (Fintype.card (∀ _ : Fin 2, Fin 2))) (q : Fin 2),
        tensorNodes (fun _ : Fin 2 ↦ 2) (fun _ ↦ scaledTrapezoidalGrid n) i q ∈
          Set.Icc (0 : ℝ) 1) ∧
      (∀ (i k : Fin (Fintype.card (∀ _ : Fin 2, Fin 2))) (q : Fin 2),
        |tensorNodes (fun _ : Fin 2 ↦ 2) (fun _ ↦ scaledTrapezoidalGrid n) i q -
          tensorNodes (fun _ : Fin 2 ↦ 2) (fun _ ↦ scaledTrapezoidalGrid n) k q| ≤
          scaledTrapezoidalStep n) :=
    Filter.Eventually.of_forall fun n ↦
      ⟨fun i q ↦ Set.Icc_subset_Icc le_rfl
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        ((isClosedGrid_scaledTrapezoidalGrid n).mem_Icc _),
       fun i k q ↦ by
         dsimp only [tensorNodes]
         simpa only [sub_zero] using (isClosedGrid_scaledTrapezoidalGrid n).abs_sub_le _ _⟩
  refine multidim_ncVolForm3_accuracy (Ω := Set.univ) (a := fun _ ↦ 0) (b := fun _ ↦ 1)
    (H := fun (_ : Fin 2) (v : Fin 1 → ℝ) ↦ Matrix.of fun (_ _ : Fin 1) ↦ v 0)
    (HVol := fun (_ : Fin 2) (v w : Fin 1 → ℝ) ↦
      Matrix.of fun (_ _ : Fin 1) ↦ scalarMean (v 0) (w 0))
    (g := fun (_ : Fin 2) (v : Fin 1 → ℝ) (_ : Fin 1) ↦ (v 0) ^ 2)
    (u := fun (x : Fin 2 → ℝ) (_ : Fin 1) ↦ (x 0 + x 1) ^ 2)
    hgeom_mv
    (isMultidimNormBoundedFamily_tensorProduct (fun _ _ ↦ 2)
      (fun _ ↦ scaledTrapezoidalDiff) scaledTrapezoidalStep
      (fun _ ↦ isNormBoundedFamily_scaledTrapezoidal))
    (hasMultidimDesignOrder_tensorProduct hgeom1
      (fun _ ↦ isNormBoundedFamily_scaledTrapezoidal)
      (fun _ ↦ hasDesignOrder_scaledTrapezoidal_one))
    hu_cd (fun _ ↦ contDiff_pi.mpr fun _ ↦ hcoord.pow 2)
    (fun _ _ ↦ trivial) (fun _ v _ ↦ by ext c j; simp) ?_
  intro _ c j
  change ContDiff ℝ (1 + 1) (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (q.2 0 + q.1 0) / 2)
  exact ((hcoord.comp contDiff_snd).add (hcoord.comp contDiff_fst)).div_const 2

end MultidimVolumeAccuracy

end Papers.arxiv_2603_18978
