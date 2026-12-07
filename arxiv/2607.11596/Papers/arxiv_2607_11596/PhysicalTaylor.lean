module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Mahmud, Rebekah Herrman,
   "Moment-Structured Block Encodings of Periodic Finite-Difference Operators", arXiv:2607.11596
   (v1), https://arxiv.org/abs/2607.11596v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11596.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Physical-Space Taylor-Moment Expansion and Continuum Recovery

Formalization of the physical-space Taylor expansion of periodic shift-stencil operators
$A_h = \sum_{t \in T} c_t S_t$ acting on sampled smooth $\mathbb{Z}^d$-periodic functions,
together with scaled $\ell_h^2$ remainder bounds and continuum differential-operator recovery at
moment order $m$ (and $m + \rho$ when intermediate moments vanish), following Section 3 of
Mahmud and Herrman (`arXiv:2607.11596v1`).

## Main declarations

- `Papers.arxiv_2607_11596.coordPartialDeriv`,
  `Papers.arxiv_2607_11596.mixedPartialDeriv`: coordinate and multi-index partial derivatives
  $\partial_i v$ and $\partial^\alpha v$ on $(\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{C}$,
  with $C^k$-regularity preservation, Schwarz commutativity, and multi-index additivity.
- `Papers.arxiv_2607_11596.taylor_integral_remainder_one`: 1D Taylor expansion with integral
  remainder on $\mathbb{R} \to \mathbb{C}$.
- `Papers.arxiv_2607_11596.iteratedDeriv_line_sub`: directional derivative formula
  $\frac{d^q}{ds^q} v(x - s y) = \sum_{|\alpha| = q} \frac{q!}{\alpha!} (-y)^\alpha
  \partial^\alpha v(x - s y)$.
- `Papers.arxiv_2607_11596.pointTaylorRemainder`,
  `Papers.arxiv_2607_11596.stencilTaylorRemainder`: per-offset and stencil Taylor remainders
  $R_{r+1}(hj, t, h)$ and $\mathcal{R}_{r+1,h}(j)$.
- `Papers.arxiv_2607_11596.stencilLM_sampleGrid_taylor`,
  `Papers.arxiv_2607_11596.scaledGridNorm_stencilTaylorRemainder_le`: **Theorem III.6**
  (`thm:taylor-reminder-physical`), physical-space Taylor-moment expansion and $\ell_h^2$ bound.
- `Papers.arxiv_2607_11596.diffOpAtMomentOrder`,
  `Papers.arxiv_2607_11596.stencilLM_sampleGrid_recovery`,
  `Papers.arxiv_2607_11596.scaledGridNorm_recoveryRemainder_le`: **Corollary III.7**
  (`cor:recovery`), continuum differential operator $D_m$ and $O(h^{m+1})$ recovery.
- `Papers.arxiv_2607_11596.stencilLM_sampleGrid_sharper_recovery`,
  `Papers.arxiv_2607_11596.scaledGridNorm_sharperRemainder_le`: **Corollary III.8**
  (`cor:sharper-expansion`), sharper two-term recovery with $O(h^{m+\rho+1})$ remainder.

## Source correspondence

- Section 3 (`sec:moments`):
  - Theorem `thm:taylor-reminder-physical`, Eqs. (`eq:taylor-moment-physical`),
    (`eq:multivariate-taylor`), (`eq:integral-remainder`), (`eq:taylor-reminder`):
    `pointTaylorRemainder`, `stencilTaylorRemainder`, `stencilLM_sampleGrid_taylor`,
    `scaledGridNorm_stencilTaylorRemainder_le`.
  - Corollary `cor:recovery`, Eqs. (`eq:Dm`), (`eq:recovery`):
    `diffOpAtMomentOrder`, `stencilLM_sampleGrid_recovery`, `scaledGridNorm_recoveryRemainder_le`.
  - Corollary `cor:sharper-expansion`:
    `stencilLM_sampleGrid_sharper_recovery`, `scaledGridNorm_sharperRemainder_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11596

open Finset

section PartialDerivatives

/-- First-order coordinate partial derivative $\partial_{x_i} v(x)$ of a complex-valued function
$v : \mathbb{R}^d \to \mathbb{C}$. -/
noncomputable def coordPartialDeriv {d : ℕ} (i : Fin d) (v : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ v (Function.update x i s)) (x i)

/-- Definitional formula for `coordPartialDeriv`. -/
theorem coordPartialDeriv_def {d : ℕ} (i : Fin d) (v : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    coordPartialDeriv i v x = deriv (fun s : ℝ ↦ v (Function.update x i s)) (x i) := by
  rfl

private lemma hasDerivAt_update_self {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i 1) (x i) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id (x j)
  · simp only [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    exact hasDerivAt_const (x i) (x j)

/-- For a $C^1$ function $v : \mathbb{R}^d \to \mathbb{C}$, the coordinate partial derivative
$\partial_{x_i} v(x)$ equals the Fréchet derivative $Dv(x)(e_i)$ along the $i$-th basis vector. -/
theorem coordPartialDeriv_eq_fderiv_single {d : ℕ} (i : Fin d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ 1 v) (x : Fin d → ℝ) :
    coordPartialDeriv i v x = fderiv ℝ v x (Pi.single i 1) := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ v (Function.update x i s))
      (fderiv ℝ v (Function.update x i (x i)) (Pi.single i 1)) (x i) :=
    (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update_self x i)
  simpa [coordPartialDeriv_def] using hcomp.deriv

/-- Differentiating a $C^{n+1}$ function along coordinate $i$ yields a $C^n$ function. -/
theorem contDiff_coordPartialDeriv {d n : ℕ} (i : Fin d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ (n + 1 : ℕ) v) :
    ContDiff ℝ n (coordPartialDeriv i v) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  have heq : coordPartialDeriv i v = fun x ↦ fderiv ℝ v x (Pi.single i 1) :=
    funext (coordPartialDeriv_eq_fderiv_single i hv1)
  rw [heq]
  exact (hv.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

/-- Iterating `coordPartialDeriv i` $k$ times on a $C^{n+k}$ function yields a $C^n$ function. -/
theorem contDiff_iterate_coordPartialDeriv {d n k : ℕ} (i : Fin d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ (n + k : ℕ) v) :
    ContDiff ℝ n ((coordPartialDeriv i)^[k] v) := by
  induction k generalizing v with
  | zero => simpa using hv
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (contDiff_coordPartialDeriv i (by convert hv using 2))

/-- **Schwarz's theorem**: coordinate partial derivatives $\partial_{x_i}$ and $\partial_{x_j}$
commute on $C^2$ functions $v : \mathbb{R}^d \to \mathbb{C}$. -/
theorem coordPartialDeriv_comm {d : ℕ} (i j : Fin d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ 2 v) (x : Fin d → ℝ) :
    coordPartialDeriv i (coordPartialDeriv j v) x =
      coordPartialDeriv j (coordPartialDeriv i v) x := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hvi : ContDiff ℝ 1 (coordPartialDeriv i v) := contDiff_coordPartialDeriv i hv
  have hvj : ContDiff ℝ 1 (coordPartialDeriv j v) := contDiff_coordPartialDeriv j hv
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have step (a b : Fin d) (hva : ContDiff ℝ 1 (coordPartialDeriv a v)) :
      coordPartialDeriv b (coordPartialDeriv a v) x =
        fderiv ℝ (fderiv ℝ v) x (Pi.single b 1) (Pi.single a 1) := by
    rw [coordPartialDeriv_eq_fderiv_single b hva x]
    have hfun : coordPartialDeriv a v = fun y ↦ fderiv ℝ v y (Pi.single a 1) :=
      funext (coordPartialDeriv_eq_fderiv_single a hv1)
    rw [hfun]
    have hclm := hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single a 1) x)
    simp [hclm.fderiv]
  rw [step j i hvj, step i j hvi]
  exact (hv.contDiffAt.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le).eq
    (Pi.single i 1) (Pi.single j 1)

private lemma coordPartialDeriv_iterate_comm {d a b : ℕ} (i j : Fin d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ (a + b : ℕ) v) :
    (coordPartialDeriv i)^[a] ((coordPartialDeriv j)^[b] v) =
      (coordPartialDeriv j)^[b] ((coordPartialDeriv i)^[a] v) := by
  have hsingle (k : ℕ) {w : (Fin d → ℝ) → ℂ} (hw : ContDiff ℝ (1 + k : ℕ) w) :
      coordPartialDeriv i ((coordPartialDeriv j)^[k] w) =
        (coordPartialDeriv j)^[k] (coordPartialDeriv i w) := by
    induction k generalizing w with
    | zero => rfl
    | succ k ihk =>
      have hwk : ContDiff ℝ 2 ((coordPartialDeriv j)^[k] w) :=
        contDiff_iterate_coordPartialDeriv j (n := 2) (k := k) (by convert hw using 2; omega)
      have h1 : coordPartialDeriv i ((coordPartialDeriv j)^[k + 1] w) =
          coordPartialDeriv j (coordPartialDeriv i ((coordPartialDeriv j)^[k] w)) := by
        rw [Function.iterate_succ_apply' (coordPartialDeriv j) k w]
        exact funext (coordPartialDeriv_comm i j hwk)
      rw [h1, ihk (hw.of_le (by exact_mod_cast (by omega : 1 + k ≤ 1 + (k + 1)))),
        ← Function.iterate_succ_apply' (coordPartialDeriv j) k (coordPartialDeriv i w)]
  induction a generalizing v with
  | zero => rfl
  | succ a iha =>
    have hv1 : ContDiff ℝ (a + b : ℕ) v :=
      hv.of_le (by exact_mod_cast (by omega : a + b ≤ a + 1 + b))
    rw [Function.iterate_succ_apply' (coordPartialDeriv i) a ((coordPartialDeriv j)^[b] v),
      iha hv1, Function.iterate_succ_apply' (coordPartialDeriv i) a v]
    exact hsingle b (contDiff_iterate_coordPartialDeriv i (n := 1 + b) (k := a)
      (by convert hv using 2; omega))

/-- Mixed partial derivative $\partial^\alpha v := \partial_{x_0}^{\alpha_0} \cdots
\partial_{x_{d-1}}^{\alpha_{d-1}} v$ of multi-index order $\alpha \in \mathbb{N}_0^d$. -/
noncomputable def mixedPartialDeriv {d : ℕ} (α : MultiIndex d) (v : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℂ :=
  (List.finRange d).foldl (fun g i ↦ (coordPartialDeriv i)^[α i] g) v

/-- Definitional formula for `mixedPartialDeriv`. -/
theorem mixedPartialDeriv_def {d : ℕ} (α : MultiIndex d) (v : (Fin d → ℝ) → ℂ) :
    mixedPartialDeriv α v =
      (List.finRange d).foldl (fun g i ↦ (coordPartialDeriv i)^[α i] g) v := by
  rfl

private lemma foldl_coordPartialDeriv_zero {d : ℕ} (l : List (Fin d)) (v : (Fin d → ℝ) → ℂ) :
    l.foldl (fun g i ↦ (coordPartialDeriv i)^[(0 : MultiIndex d) i] g) v = v := by
  induction l generalizing v with
  | nil => rfl
  | cons i tl ih => simp

/-- The zeroth mixed partial derivative $\partial^0 v$ is $v$ itself. -/
@[simp, grind =]
theorem mixedPartialDeriv_zero {d : ℕ} (v : (Fin d → ℝ) → ℂ) :
    mixedPartialDeriv 0 v = v :=
  foldl_coordPartialDeriv_zero (List.finRange d) v

private lemma foldl_coordPartialDeriv_single {d : ℕ} (l : List (Fin d)) (hl : l.Nodup)
    (i : Fin d) (k : ℕ) (v : (Fin d → ℝ) → ℂ) :
    l.foldl (fun g j ↦ (coordPartialDeriv j)^[(Pi.single i k : MultiIndex d) j] g) v =
      if i ∈ l then (coordPartialDeriv i)^[k] v else v := by
  induction l generalizing v with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    by_cases hai : a = i
    · subst hai; simp [hl.1]
    · simp [hai, Ne.symm hai]

/-- The mixed partial derivative $\partial^{k e_i} v$ along a single coordinate multi-index
$k e_i$ equals the $k$-fold coordinate partial derivative $\partial_{x_i}^k v$. -/
theorem mixedPartialDeriv_single {d : ℕ} (i : Fin d) (k : ℕ) (v : (Fin d → ℝ) → ℂ) :
    mixedPartialDeriv (Pi.single i k) v = (coordPartialDeriv i)^[k] v := by
  rw [mixedPartialDeriv_def,
    foldl_coordPartialDeriv_single (List.finRange d) (List.nodup_finRange d)]
  simp

private def listDeg {d : ℕ} (l : List (Fin d)) (α : MultiIndex d) : ℕ :=
  (l.map α).sum

private lemma listDeg_finRange {d : ℕ} (α : MultiIndex d) :
    listDeg (List.finRange d) α = MultiIndex.degree α := by
  rw [listDeg, ← List.ofFn_eq_map, List.sum_ofFn, MultiIndex.degree_def]

private lemma contDiff_foldl_coordPartialDeriv {d n : ℕ} (l : List (Fin d)) (α : MultiIndex d)
    {v : (Fin d → ℝ) → ℂ} (hv : ContDiff ℝ (n + listDeg l α : ℕ) v) :
    ContDiff ℝ n (l.foldl (fun g i ↦ (coordPartialDeriv i)^[α i] g) v) := by
  induction l generalizing v with
  | nil => simpa [listDeg] using hv
  | cons i tl ih =>
    rw [List.foldl_cons]
    have hv' : ContDiff ℝ ((n + listDeg tl α) + α i : ℕ) v := by
      convert hv using 2; simp [listDeg]; omega
    exact ih (contDiff_iterate_coordPartialDeriv i hv')

/-- Smoothness preservation for mixed partial derivatives: if $v$ is $C^{n + |\alpha|}$, then
$\partial^\alpha v$ is $C^n$. -/
theorem contDiff_mixedPartialDeriv {d n : ℕ} (α : MultiIndex d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ (n + MultiIndex.degree α : ℕ) v) :
    ContDiff ℝ n (mixedPartialDeriv α v) := by
  rw [mixedPartialDeriv_def]
  rw [← listDeg_finRange] at hv
  exact contDiff_foldl_coordPartialDeriv (List.finRange d) α hv

private lemma iterate_coordPartialDeriv_foldl_comm {d k : ℕ} (i : Fin d) (l : List (Fin d))
    (hi : i ∉ l) (β : MultiIndex d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ (k + listDeg l β : ℕ) v) :
    (coordPartialDeriv i)^[k] (l.foldl (fun g j ↦ (coordPartialDeriv j)^[β j] g) v) =
      l.foldl (fun g j ↦ (coordPartialDeriv j)^[β j] g) ((coordPartialDeriv i)^[k] v) := by
  induction l generalizing v with
  | nil => rfl
  | cons j tl ih =>
    rw [List.mem_cons, not_or] at hi
    rw [List.foldl_cons, List.foldl_cons]
    have hv1 : ContDiff ℝ (k + listDeg tl β : ℕ) ((coordPartialDeriv j)^[β j] v) :=
      contDiff_iterate_coordPartialDeriv j (by convert hv using 2; simp [listDeg]; omega)
    rw [ih hi.2 hv1]
    congr 1
    have hle : k + β j ≤ k + listDeg (j :: tl) β := by simp [listDeg]
    exact coordPartialDeriv_iterate_comm i j (hv.of_le (by exact_mod_cast hle))

private lemma foldl_coordPartialDeriv_add {d : ℕ} (l : List (Fin d)) (hl : l.Nodup)
    (α β : MultiIndex d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ (listDeg l α + listDeg l β : ℕ) v) :
    l.foldl (fun g i ↦ (coordPartialDeriv i)^[(α + β) i] g) v =
      l.foldl (fun g i ↦ (coordPartialDeriv i)^[α i] g)
        (l.foldl (fun g i ↦ (coordPartialDeriv i)^[β i] g) v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
      Pi.add_apply, Function.iterate_add_apply]
    have hcons (γ : MultiIndex d) : listDeg (i :: tl) γ = γ i + listDeg tl γ := rfl
    rw [hcons α, hcons β] at hv
    have hw : ContDiff ℝ (α i + listDeg tl β : ℕ) ((coordPartialDeriv i)^[β i] v) := by
      refine contDiff_iterate_coordPartialDeriv i ?_
      exact hv.of_le (by exact_mod_cast (by omega : α i + listDeg tl β + β i ≤
        (α i + listDeg tl α) + (β i + listDeg tl β)))
    rw [iterate_coordPartialDeriv_foldl_comm i tl hl.1 β hw]
    refine ih hl.2 ?_
    refine contDiff_iterate_coordPartialDeriv i (contDiff_iterate_coordPartialDeriv i ?_)
    convert hv using 2; omega

/-- Composition of mixed partial derivatives adds multi-indices on $C^{|\alpha| + |\beta|}$
functions: $\partial^{\alpha + \beta} v = \partial^\alpha (\partial^\beta v)$. -/
theorem mixedPartialDeriv_add {d : ℕ} (α β : MultiIndex d) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ (MultiIndex.degree α + MultiIndex.degree β : ℕ) v) :
    mixedPartialDeriv (α + β) v = mixedPartialDeriv α (mixedPartialDeriv β v) := by
  rw [mixedPartialDeriv_def, mixedPartialDeriv_def, mixedPartialDeriv_def]
  rw [← listDeg_finRange α, ← listDeg_finRange β] at hv
  exact foldl_coordPartialDeriv_add (List.finRange d) (List.nodup_finRange d) α β hv

end PartialDerivatives

section OneDimTaylorAndDirectional

private lemma hasDerivAt_oneSub_pow_div {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (r : ℕ) (s : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ -((1 - t) ^ (r + 1) / ((r + 1 : ℕ) : 𝕜))) ((1 - s) ^ r) s := by
  have hs1 : HasDerivAt (fun t : 𝕜 ↦ 1 - t) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : 𝕜)
  have hpow : HasDerivAt (fun t : 𝕜 ↦ (1 - t) ^ (r + 1))
      (((r + 1 : ℕ) : 𝕜) * (1 - s) ^ r * (-1)) s :=
    (hasDerivAt_pow (r + 1) (1 - s)).comp s hs1
  have hr1_ne : (((r + 1 : ℕ) : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  convert (hpow.div_const (((r + 1 : ℕ) : 𝕜))).neg using 1
  field_simp [hr1_ne]

/-- One-dimensional Taylor expansion with integral remainder on $\mathbb{R} \to \mathbb{C}$:
for $g \in C^{r+1}(\mathbb{R}, \mathbb{C})$,
$g(1) = \sum_{q=0}^r \frac{g^{(q)}(0)}{q!} + \frac{1}{r!} \int_0^1 (1 - s)^r g^{(r+1)}(s)\,ds$. -/
theorem taylor_integral_remainder_one {g : ℝ → ℂ} {r : ℕ}
    (hg : ContDiff ℝ (r + 1 : ℕ) g) :
    g 1 = (∑ q ∈ Finset.range (r + 1), iteratedDeriv q g 0 / (q.factorial : ℂ)) +
      (1 / (r.factorial : ℂ)) *
        ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r * iteratedDeriv (r + 1) g s := by
  induction r with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (iteratedDeriv 1 g s) s := by
      intro s _; rw [iteratedDeriv_one]; exact (hg.differentiable one_ne_zero s).hasDerivAt
    have hint : IntervalIntegrable (iteratedDeriv 1 g) MeasureTheory.volume 0 1 := by
      rw [iteratedDeriv_one]; exact (hg.continuous_deriv le_rfl).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  | succ r ih =>
    have hgr : ContDiff ℝ (r + 1 : ℕ) g := hg.of_le (by exact_mod_cast Nat.le_succ (r + 1))
    rw [Finset.sum_range_succ, ih hgr, add_assoc]
    congr 1
    let u : ℝ → ℂ := iteratedDeriv (r + 1) g
    let u' : ℝ → ℂ := iteratedDeriv (r + 2) g
    let v : ℝ → ℂ := fun s ↦ -((1 - (s : ℂ)) ^ (r + 1) / ((r + 1 : ℕ) : ℂ))
    let v' : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) ^ r
    have hu : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' s) s := by
      intro s _
      have hd := (hg.differentiable_iteratedDeriv' (r + 1) s).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    have hv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' s) s :=
      fun s _ ↦ (hasDerivAt_oneSub_pow_div r (s : ℂ)).comp_ofReal
    have hu' : IntervalIntegrable u' MeasureTheory.volume 0 1 :=
      (hg.continuous_iteratedDeriv' (r + 2)).intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' MeasureTheory.volume 0 1 :=
      ((continuous_const.sub Complex.continuous_ofReal).pow r).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hcomm : (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r * iteratedDeriv (r + 1) g s) =
        ∫ s in (0 : ℝ)..1, u s * v' s :=
      intervalIntegral.integral_congr fun s _ ↦ by
        simp only [Complex.ofReal_sub, Complex.ofReal_one, u, v']; ring
    rw [hcomm, hibp]
    have hv1 : v 1 = 0 := by simp [v]
    have hv0 : v 0 = -(1 / ((r + 1 : ℕ) : ℂ)) := by simp [v]
    have hneg_int : (∫ s in (0 : ℝ)..1, u' s * v s) =
        -(1 / ((r + 1 : ℕ) : ℂ)) *
          ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ (r + 1) * iteratedDeriv (r + 2) g s := by
      have hfun : (fun s : ℝ ↦ u' s * v s) = fun s : ℝ ↦
          (-(1 / ((r + 1 : ℕ) : ℂ))) *
            (((1 - s : ℝ) : ℂ) ^ (r + 1) * iteratedDeriv (r + 2) g s) := by
        ext s; simp only [Complex.ofReal_sub, Complex.ofReal_one, u', v]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hv1, hv0, hneg_int]
    have hr1_ne : (((r + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hfac : ((r + 1).factorial : ℂ) = (r.factorial : ℂ) * ((r + 1 : ℕ) : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    dsimp only [u]
    rw [hfac]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r), hr1_ne]
    ring

private lemma hasDerivAt_line_sub {d : ℕ} {v : (Fin d → ℝ) → ℂ} (hv : ContDiff ℝ 1 v)
    (x y : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ v (fun i ↦ x i - t * y i))
      (∑ i : Fin d, -(y i : ℂ) * coordPartialDeriv i v (fun i ↦ x i - s * y i)) s := by
  have hline : HasDerivAt (fun t : ℝ ↦ fun i : Fin d ↦ x i - t * y i) (-y) s := by
    rw [hasDerivAt_pi]
    intro i
    simpa using ((hasDerivAt_id s).mul_const (y i)).const_sub (x i)
  have hcomp : HasDerivAt (fun t : ℝ ↦ v (fun i ↦ x i - t * y i))
      (fderiv ℝ v (fun i ↦ x i - s * y i) (-y)) s :=
    (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hline
  convert hcomp using 1
  have hy_decomp : (-y : Fin d → ℝ) = ∑ i : Fin d, (-y i) • Pi.single i 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hy_decomp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, Complex.real_smul, coordPartialDeriv_eq_fderiv_single i hv]
  push_cast; ring

/-- Higher-order directional chain rule along the line $t \mapsto x - t y$: for $v \in C^q$,
$\frac{d^q}{ds^q} v(x - s y) = \sum_{|\alpha| = q} \frac{q!}{\alpha!} (-y)^\alpha
\partial^\alpha v(x - s y)$. -/
theorem iteratedDeriv_line_sub {d : ℕ} {v : (Fin d → ℝ) → ℂ} {q : ℕ}
    (hv : ContDiff ℝ q v) (x y : Fin d → ℝ) (s : ℝ) :
    iteratedDeriv q (fun t : ℝ ↦ v (fun i ↦ x i - t * y i)) s =
      ∑ α ∈ Finset.piAntidiag Finset.univ q,
        ((q.factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
          MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α *
          mixedPartialDeriv α v (fun i ↦ x i - s * y i) := by
  induction q generalizing s with
  | zero =>
    have hanti0 : Finset.piAntidiag (Finset.univ : Finset (Fin d)) 0 = {0} := by
      ext α; simp [funext_iff]
    simp [hanti0]
  | succ q ih =>
    rw [iteratedDeriv_succ]
    have hvq : ContDiff ℝ q v := hv.of_le (by exact_mod_cast Nat.le_succ q)
    have hfun_eq : iteratedDeriv q (fun t : ℝ ↦ v (fun i ↦ x i - t * y i)) = fun t : ℝ ↦
        ∑ α ∈ Finset.piAntidiag Finset.univ q,
          ((q.factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
            MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α *
            mixedPartialDeriv α v (fun i ↦ x i - t * y i) :=
      funext (ih hvq)
    rw [hfun_eq]
    have hsum_apply :
        (fun t : ℝ ↦ ∑ α ∈ Finset.piAntidiag Finset.univ q,
          ((q.factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
            MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α *
            mixedPartialDeriv α v (fun i ↦ x i - t * y i)) =
        ∑ α ∈ Finset.piAntidiag Finset.univ q, fun t : ℝ ↦
          ((q.factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
            MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α *
            mixedPartialDeriv α v (fun i ↦ x i - t * y i) := by
      ext t; simp
    have hsum_deriv :
        HasDerivAt (∑ α ∈ Finset.piAntidiag Finset.univ q, fun t : ℝ ↦
          ((q.factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
            MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α *
            mixedPartialDeriv α v (fun i ↦ x i - t * y i))
          (∑ α ∈ Finset.piAntidiag Finset.univ q,
            ((q.factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
              MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α *
              ∑ i : Fin d, -(y i : ℂ) *
                coordPartialDeriv i (mixedPartialDeriv α v) (fun j ↦ x j - s * y j)) s :=
      HasDerivAt.sum fun α hα ↦ by
        rw [Finset.mem_piAntidiag] at hα
        have hvα : ContDiff ℝ 1 (mixedPartialDeriv α v) := by
          refine contDiff_mixedPartialDeriv α ?_
          convert hv using 2
          change 1 + MultiIndex.degree α = q + 1
          have hdeg : MultiIndex.degree α = q := hα.1
          omega
        exact (hasDerivAt_line_sub hvα x y s).const_mul _
    rw [hsum_apply, hsum_deriv.deriv]
    let term : MultiIndex d → ℂ := fun β ↦
      (q.factorial : ℂ) * MultiIndex.monomial (fun j ↦ -(y j : ℂ)) β *
        mixedPartialDeriv β v (fun j ↦ x j - s * y j)
    have hrewrite :
        (∑ α ∈ Finset.piAntidiag Finset.univ q,
          ((q.factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
            MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α *
            ∑ i : Fin d, -(y i : ℂ) *
              coordPartialDeriv i (mixedPartialDeriv α v) (fun j ↦ x j - s * y j)) =
        ∑ α ∈ Finset.piAntidiag Finset.univ q, ∑ i : Fin d,
          ∑ β ∈ Finset.piAntidiag Finset.univ (q + 1),
            if α + Pi.single i 1 = β then term β / (MultiIndex.factorial α : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Finset.mem_piAntidiag] at hα
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem : α + Pi.single i 1 ∈ Finset.piAntidiag Finset.univ (q + 1) := by
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
        change MultiIndex.degree (α + Pi.single i 1) = q + 1
        rw [MultiIndex.degree_add, MultiIndex.degree_single]
        exact congrArg (· + 1) hα.1
      rw [Finset.sum_eq_single (α + Pi.single i 1)
        (fun β _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun hn ↦ absurd hmem hn), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hcoord : coordPartialDeriv i (mixedPartialDeriv α v) =
          mixedPartialDeriv (α + Pi.single i 1) v := by
        rw [add_comm, mixedPartialDeriv_add]
        · rw [mixedPartialDeriv_single]; rfl
        · convert hv using 2
          rw [MultiIndex.degree_single]
          have hdeg : MultiIndex.degree α = q := hα.1
          omega
      rw [hcoord]
      dsimp only [term]
      rw [MultiIndex.monomial_add_right, MultiIndex.monomial_single]
      ring
    rw [hrewrite, Finset.sum_comm]
    have hswap :
        (∑ y_1 : Fin d, ∑ x_1 ∈ Finset.piAntidiag Finset.univ q,
          ∑ β ∈ Finset.piAntidiag Finset.univ (q + 1),
            if x_1 + Pi.single y_1 1 = β then term β / (MultiIndex.factorial x_1 : ℂ) else 0) =
        ∑ β ∈ Finset.piAntidiag Finset.univ (q + 1), ∑ i : Fin d,
          ∑ α ∈ Finset.piAntidiag Finset.univ q,
            if α + Pi.single i 1 = β then term β / (MultiIndex.factorial α : ℂ) else 0 := by
      calc
        (∑ y_1 : Fin d, ∑ x_1 ∈ Finset.piAntidiag Finset.univ q,
            ∑ β ∈ Finset.piAntidiag Finset.univ (q + 1),
              if x_1 + Pi.single y_1 1 = β then term β / (MultiIndex.factorial x_1 : ℂ) else 0)
          = ∑ y_1 : Fin d, ∑ β ∈ Finset.piAntidiag Finset.univ (q + 1),
              ∑ x_1 ∈ Finset.piAntidiag Finset.univ q,
                if x_1 + Pi.single y_1 1 = β then term β / (MultiIndex.factorial x_1 : ℂ) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ β ∈ Finset.piAntidiag Finset.univ (q + 1), ∑ i : Fin d,
              ∑ α ∈ Finset.piAntidiag Finset.univ q,
                if α + Pi.single i 1 = β then term β / (MultiIndex.factorial α : ℂ) else 0 :=
            Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [Finset.mem_piAntidiag] at hβ
    have hinner :
        (∑ i : Fin d, ∑ α ∈ Finset.piAntidiag Finset.univ q,
          if α + Pi.single i 1 = β then term β / (MultiIndex.factorial α : ℂ) else 0) =
        ∑ i : Fin d, (β i : ℂ) * (term β / (MultiIndex.factorial β : ℂ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hbi : 1 ≤ β i
      · have hα_eq : β - Pi.single i 1 ∈ Finset.piAntidiag Finset.univ q := by
          rw [Finset.mem_piAntidiag]
          refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
          have hle : Pi.single i 1 ≤ β := fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa using hbi
            · simp [hji]
          change MultiIndex.degree (β - Pi.single i 1) = q
          rw [MultiIndex.degree_sub hle, MultiIndex.degree_single]
          have hdeg : MultiIndex.degree β = q + 1 := hβ.1
          omega
        have hadd_cancel : (β - Pi.single i 1) + Pi.single i 1 = β := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [Nat.sub_add_cancel hbi]
          · simp [hji]
        rw [Finset.sum_eq_single (β - Pi.single i 1)
          (fun α _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by
            ext j
            have hj := congrFun heq j
            dsimp at hj
            by_cases hji : j = i
            · subst hji; simp at hj ⊢; omega
            · simpa [hji] using hj) hne)
          (fun hn ↦ absurd hα_eq hn), ite_eq_left_iff.mpr fun h ↦ absurd hadd_cancel h]
        have hfac : (MultiIndex.factorial β : ℂ) =
            (β i : ℂ) * (MultiIndex.factorial (β - Pi.single i 1) : ℂ) := by
          have hfacN := MultiIndex.factorial_single_one_add i (β - Pi.single i 1)
          rw [add_comm, hadd_cancel, Pi.sub_apply, Pi.single_eq_same,
            Nat.sub_add_cancel hbi] at hfacN
          exact_mod_cast hfacN
        rw [hfac]
        field_simp [Nat.cast_ne_zero.mpr (by omega : β i ≠ 0),
          MultiIndex.cast_factorial_ne_zero (β - Pi.single i 1)]
      · have hbi0 : β i = 0 := by omega
        have hzero_sum :
            (∑ α ∈ Finset.piAntidiag Finset.univ q,
              if α + Pi.single i 1 = β then term β / (MultiIndex.factorial α : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun α _ ↦ ite_eq_right_iff.mpr fun heq ↦ by
            have hi := congrFun heq i; simp [hbi0] at hi
        rw [hzero_sum, hbi0]; simp
    rw [hinner, ← Finset.sum_mul]
    have hsum_β : (∑ i : Fin d, (β i : ℂ)) = ((q + 1 : ℕ) : ℂ) := by
      have hdeg : (∑ i : Fin d, β i) = q + 1 := hβ.1
      exact_mod_cast hdeg
    have hfac_succ : ((q + 1).factorial : ℂ) = ((q + 1 : ℕ) : ℂ) * (q.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hsum_β]
    dsimp only [term]
    rw [hfac_succ]
    ring

/-- Per-offset integral Taylor remainder $R_{r+1}(x, t, h)$ (Eq. `eq:integral-remainder`):
$R_{r+1}(x, t, h) = (r+1) \sum_{|\alpha| = r+1} \frac{(-ht)^\alpha}{\alpha!}
\int_0^1 (1 - s)^r \partial^\alpha v(x - h s t)\,ds$. -/
noncomputable def pointTaylorRemainder {d : ℕ} (r : ℕ) (v : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) (t : Fin d → ℤ) (h : ℝ) : ℂ :=
  ((r + 1 : ℕ) : ℂ) *
    ∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
      (MultiIndex.monomial (fun i ↦ -(h : ℂ) * (t i : ℂ)) α /
        (MultiIndex.factorial α : ℂ)) *
      ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r *
        mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ))

/-- Stencil-aggregated Taylor remainder $\mathcal{R}_{r+1,h}(j) = \sum_{t \in T} c_t
R_{r+1}(hj, t, h)$ at grid point $j \in G_N$. -/
noncomputable def stencilTaylorRemainder (d N : ℕ) (S : ShiftStencil d) (r : ℕ)
    (v : (Fin d → ℝ) → ℂ) (j : Fin d → ZMod N) : ℂ :=
  ∑ t ∈ S.offsets,
    S.coeff t *
      pointTaylorRemainder r v (fun i ↦ ((j i).val : ℝ) * gridStep N) t (gridStep N)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ} :
    (∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) →
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert k s hk ih =>
    intro hf
    simp only [Finset.sum_insert hk]
    have hfk := hf k (Finset.mem_insert_self k s)
    have hfs : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
      have hf' : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ih hf hfk hk k
      induction s using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | @insert m s' hm ih' =>
        simp only [Finset.sum_insert hm]
        exact (hf' m (Finset.mem_insert_self m s')).add
          (ih' fun i hi ↦ hf' i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hfk hfs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma point_taylor_expansion {d : ℕ} (r : ℕ) {v : (Fin d → ℝ) → ℂ}
    (hv : ContDiff ℝ (r + 1 : ℕ) v) (x : Fin d → ℝ) (t : Fin d → ℤ) (h : ℝ) :
    v (fun i ↦ x i - (t i : ℝ) * h) =
      (∑ q ∈ Finset.range (r + 1),
        (h : ℂ) ^ q *
          ∑ α ∈ Finset.piAntidiag Finset.univ q,
            (((-1 : ℂ) ^ MultiIndex.degree α * MultiIndex.monomial (fun i ↦ (t i : ℂ)) α) /
              (MultiIndex.factorial α : ℂ)) *
            mixedPartialDeriv α v x) +
        pointTaylorRemainder r v x t h := by
  let y : Fin d → ℝ := fun i ↦ h * (t i : ℝ)
  let g : ℝ → ℂ := fun s ↦ v (fun i ↦ x i - s * y i)
  have hg_cont : ContDiff ℝ (r + 1 : ℕ) g :=
    hv.comp (contDiff_pi.mpr fun i ↦ contDiff_const.sub (contDiff_id.mul contDiff_const))
  have hg1 : g 1 = v (fun i ↦ x i - (t i : ℝ) * h) := by
    dsimp only [g, y]; congr 1; ext i; ring
  rw [← hg1, taylor_integral_remainder_one hg_cont]
  congr 1
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have hq_le : ContDiff ℝ q v := hv.of_le (by exact_mod_cast (by omega : q ≤ r + 1))
    rw [iteratedDeriv_line_sub hq_le x y 0, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.mem_piAntidiag] at hα
    have hsub0 : (fun i : Fin d ↦ x i - (0 : ℝ) * y i) = x := by ext i; simp
    have hmon : MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α =
        (h : ℂ) ^ q * ((-1 : ℂ) ^ MultiIndex.degree α *
          MultiIndex.monomial (fun i ↦ (t i : ℂ)) α) := by
      have hfun : (fun i : Fin d ↦ -(y i : ℂ)) =
          ((-(h : ℂ)) • fun i : Fin d ↦ (t i : ℂ)) := by
        ext i; dsimp only [y]; push_cast; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hdeg : MultiIndex.degree α = q := hα.1
      rw [hfun, MultiIndex.monomial_smul, neg_pow, hdeg]
      ring
    rw [hsub0, hmon]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q),
      MultiIndex.cast_factorial_ne_zero α]
  · rw [pointTaylorRemainder, Finset.mul_sum]
    have hint_sum :
        (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r * iteratedDeriv (r + 1) g s) =
          ∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
            ((((r + 1).factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
              MultiIndex.monomial (fun i ↦ -(h : ℂ) * (t i : ℂ)) α) *
            ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r *
              mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ)) := by
      have hfun :
          (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ r * iteratedDeriv (r + 1) g s) =
            fun s : ℝ ↦ ∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
              ((((r + 1).factorial : ℂ) / (MultiIndex.factorial α : ℂ)) *
                MultiIndex.monomial (fun i ↦ -(h : ℂ) * (t i : ℂ)) α) *
              (((1 - s : ℝ) : ℂ) ^ r *
                mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ))) := by
        ext s; dsimp only [g]
        rw [iteratedDeriv_line_sub hv x y s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hmon_eq : MultiIndex.monomial (fun i ↦ -(y i : ℂ)) α =
            MultiIndex.monomial (fun i ↦ -(h : ℂ) * (t i : ℂ)) α := by
          congr 1; ext i; dsimp only [y]; push_cast; ring
        have harg_eq : (fun i : Fin d ↦ x i - s * y i) =
            (fun i : Fin d ↦ x i - h * s * (t i : ℝ)) := by
          ext i; dsimp only [y]; ring
        rw [hmon_eq, harg_eq]; ring
      rw [hfun, intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun α _ ↦ intervalIntegral.integral_const_mul _ _
      · intro α hα
        rw [Finset.mem_piAntidiag] at hα
        have hcont_α : Continuous (mixedPartialDeriv α v) := by
          refine (contDiff_mixedPartialDeriv (n := 0) α ?_).continuous
          convert hv using 2
          have hdeg : MultiIndex.degree α = r + 1 := hα.1
          omega
        refine (continuous_const.mul (((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).pow r).mul
            (hcont_α.comp (continuous_pi fun i ↦ continuous_const.sub
              ((continuous_const.mul continuous_id).mul continuous_const))))).intervalIntegrable 0 1
    rw [hint_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hfac_succ : ((r + 1).factorial : ℂ) = ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_succ]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
      MultiIndex.cast_factorial_ne_zero α]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 2
    ext i
    ring

end OneDimTaylorAndDirectional

section PhysicalTaylorAndRecovery

/-- **Theorem III.6** (`thm:taylor-reminder-physical`, expansion): for any $\mathbb{Z}^d$-periodic
$v \in C^{r+1}(\mathbb{R}^d, \mathbb{C})$ and every grid point $j \in G_N = \mathbb{Z}_N^d$,
$(A_h v_h)(j) = \sum_{q=0}^r h^q \sum_{|\alpha|=q} \frac{(-1)^{|\alpha|} \mu_\alpha}{\alpha!}
\partial^\alpha v(hj) + \mathcal{R}_{r+1,h}(j)$. -/
theorem stencilLM_sampleGrid_taylor {d N : ℕ} [NeZero N] (S : ShiftStencil d) (r : ℕ)
    {v : (Fin d → ℝ) → ℂ} (hv_per : IsZPeriodic d v) (hv_diff : ContDiff ℝ (r + 1 : ℕ) v)
    (j : Fin d → ZMod N) :
    (stencilLM d N S (WithLp.toLp 2 (sampleGrid N v))).ofLp j =
      (∑ q ∈ Finset.range (r + 1),
        (gridStep N : ℂ) ^ q *
          ∑ α ∈ Finset.piAntidiag Finset.univ q,
            (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
              (MultiIndex.factorial α : ℂ)) *
            mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) +
        stencilTaylorRemainder d N S r v j := by
  rw [stencilLM_apply]
  have hpoint :
      (∑ t ∈ S.offsets, S.coeff t *
        (WithLp.toLp 2 (sampleGrid N v)).ofLp (fun i ↦ j i - (t i : ZMod N))) =
      ∑ t ∈ S.offsets,
        (S.coeff t *
          (∑ q ∈ Finset.range (r + 1),
            (gridStep N : ℂ) ^ q *
              ∑ α ∈ Finset.piAntidiag Finset.univ q,
                (((-1 : ℂ) ^ MultiIndex.degree α *
                    MultiIndex.monomial (fun i ↦ (t i : ℂ)) α) /
                  (MultiIndex.factorial α : ℂ)) *
                mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) +
          S.coeff t *
            pointTaylorRemainder r v (fun i ↦ ((j i).val : ℝ) * gridStep N) t (gridStep N)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [WithLp.ofLp_toLp, sampleGrid_sub_intCast hv_per j t,
      point_taylor_expansion r hv_diff _ t (gridStep N), mul_add]
  rw [hpoint, Finset.sum_add_distrib, ← stencilTaylorRemainder]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [discreteMoment_def, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma norm_pointTaylorRemainder_le {d : ℕ} (r : ℕ) {v : (Fin d → ℝ) → ℂ}
    (hv_diff : ContDiff ℝ (r + 1 : ℕ) v) (x : Fin d → ℝ) (t : Fin d → ℤ) {h : ℝ} (hh : 0 ≤ h)
    {M : ℝ} (hbound : ∀ β ∈ Finset.piAntidiag Finset.univ (r + 1), ∀ z : Fin d → ℝ,
      ‖mixedPartialDeriv β v z‖ ≤ M) :
    ‖pointTaylorRemainder r v x t h‖ ≤
      h ^ (r + 1) * ((∑ i : Fin d, |(t i : ℝ)|) ^ (r + 1) / ((r + 1).factorial : ℝ)) * M := by
  by_cases hd0 : d = 0
  · subst hd0
    have hemp : Finset.piAntidiag (Finset.univ : Finset (Fin 0)) (r + 1) = ∅ := by
      ext α; simp
    simp [pointTaylorRemainder]
  · have hint_bound : ∀ α ∈ Finset.piAntidiag Finset.univ (r + 1),
        ‖∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r *
          mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ))‖ ≤
        (1 / ((r + 1 : ℕ) : ℝ)) * M := by
      intro α hα
      rw [Finset.mem_piAntidiag] at hα
      have hint_real : (∫ s in (0 : ℝ)..1, (1 - s) ^ r * M) = (1 / ((r + 1 : ℕ) : ℝ)) * M := by
        rw [intervalIntegral.integral_mul_const]
        congr 1
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ (r + 1) / ((r + 1 : ℕ) : ℝ))) ((1 - s) ^ r) s :=
          fun s _ ↦ hasDerivAt_oneSub_pow_div r s
        have hint_pow : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ r) MeasureTheory.volume 0 1 :=
          ((continuous_const.sub continuous_id).pow r).intervalIntegrable 0 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_pow]
        simp
      have hcont_α : Continuous (mixedPartialDeriv α v) := by
        refine (contDiff_mixedPartialDeriv (n := 0) α ?_).continuous
        convert hv_diff using 2
        have hdeg : MultiIndex.degree α = r + 1 := hα.1
        omega
      have hint_norm : IntervalIntegrable
          (fun s : ℝ ↦ ‖((1 - s : ℝ) : ℂ) ^ r *
            mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ))‖)
          MeasureTheory.volume 0 1 :=
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow r).mul
          (hcont_α.comp (continuous_pi fun i ↦
            continuous_const.sub
              ((continuous_const.mul continuous_id).mul continuous_const)))).norm.intervalIntegrable
          0 1
      have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ r * M)
          MeasureTheory.volume 0 1 :=
        ((continuous_const.sub continuous_id).pow r).mul continuous_const |>.intervalIntegrable 0 1
      have hα_mem : α ∈ Finset.piAntidiag Finset.univ (r + 1) := Finset.mem_piAntidiag.mpr hα
      calc
        ‖∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r *
            mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ))‖
          ≤ ∫ s in (0 : ℝ)..1, ‖((1 - s : ℝ) : ℂ) ^ r *
              mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ r * M := by
            refine intervalIntegral.integral_mono_on zero_le_one hint_norm hint_rhs fun s hs ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
            exact mul_le_mul_of_nonneg_left (hbound α hα_mem _) (pow_nonneg (sub_nonneg.mpr hs.2) r)
        _ = (1 / ((r + 1 : ℕ) : ℝ)) * M := hint_real
    have hsum_le :
        ‖∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
          (MultiIndex.monomial (fun i ↦ -(h : ℂ) * (t i : ℂ)) α /
            (MultiIndex.factorial α : ℂ)) *
          ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r *
            mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ))‖ ≤
        ∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
          ((h ^ (r + 1) * ∏ i : Fin d, |(t i : ℝ)| ^ (α i)) /
            (MultiIndex.factorial α : ℝ)) *
          ((1 / ((r + 1 : ℕ) : ℝ)) * M) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have hmon_norm : ‖MultiIndex.monomial (fun i ↦ -(h : ℂ) * (t i : ℂ)) α‖ =
          h ^ (r + 1) * ∏ i : Fin d, |(t i : ℝ)| ^ (α i) := by
        rw [Finset.mem_piAntidiag] at hα
        simp only [MultiIndex.monomial_def, norm_prod, norm_pow, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hh, Complex.norm_intCast, mul_pow,
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hdeg : (∑ i : Fin d, α i) = r + 1 := hα.1
        rw [hdeg]
      rw [hmon_norm]
      exact mul_le_mul_of_nonneg_left (hint_bound α hα)
        (div_nonneg (mul_nonneg (pow_nonneg hh _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _))
          (Nat.cast_nonneg _))
    have hmulti :
        (∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
          (∏ i : Fin d, |(t i : ℝ)| ^ (α i)) / (MultiIndex.factorial α : ℝ)) =
        (∑ i : Fin d, |(t i : ℝ)|) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Finset.mem_piAntidiag] at hα
      have hspec : (MultiIndex.factorial α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) =
          ((r + 1).factorial : ℝ) := by
        have hN := Nat.multinomial_spec (s := Finset.univ) (f := α)
        rw [hα.1] at hN
        exact_mod_cast hN
      have hmult_ne : (Nat.multinomial Finset.univ α : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.multinomial_pos (s := Finset.univ) (f := α)).ne'
      rw [← hspec, mul_comm (MultiIndex.factorial α : ℝ) (Nat.multinomial Finset.univ α : ℝ),
        mul_div_mul_left _ _ hmult_ne]
    have hr1_ne : (((r + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    rw [pointTaylorRemainder, norm_mul, Complex.norm_natCast]
    calc
      ((r + 1 : ℕ) : ℝ) *
          ‖∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
            (MultiIndex.monomial (fun i ↦ -(h : ℂ) * (t i : ℂ)) α /
              (MultiIndex.factorial α : ℂ)) *
            ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ r *
              mixedPartialDeriv α v (fun i ↦ x i - h * s * (t i : ℝ))‖
        ≤ ((r + 1 : ℕ) : ℝ) *
            ∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
              ((h ^ (r + 1) * ∏ i : Fin d, |(t i : ℝ)| ^ (α i)) /
                (MultiIndex.factorial α : ℝ)) *
              ((1 / ((r + 1 : ℕ) : ℝ)) * M) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = h ^ (r + 1) *
            (∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
              (∏ i : Fin d, |(t i : ℝ)| ^ (α i)) / (MultiIndex.factorial α : ℝ)) * M := by
          rw [← Finset.sum_mul]
          have hpull :
              (∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
                (h ^ (r + 1) * ∏ i : Fin d, |(t i : ℝ)| ^ (α i)) /
                  (MultiIndex.factorial α : ℝ)) =
              h ^ (r + 1) * ∑ α ∈ Finset.piAntidiag Finset.univ (r + 1),
                (∏ i : Fin d, |(t i : ℝ)| ^ (α i)) / (MultiIndex.factorial α : ℝ) := by
            simp_rw [mul_div_assoc, ← Finset.mul_sum]
          rw [hpull]
          field_simp [hr1_ne]
      _ = h ^ (r + 1) *
            ((∑ i : Fin d, |(t i : ℝ)|) ^ (r + 1) / ((r + 1).factorial : ℝ)) * M := by
          rw [hmulti]

/-- **Theorem III.6** (`thm:taylor-reminder-physical`, remainder bound): if every $(r+1)$-st mixed
partial derivative of $v \in C^{r+1}(\mathbb{R}^d, \mathbb{C})$ is uniformly bounded by $M$,
then $\|\mathcal{R}_{r+1,h}\|_{\ell_h^2} \le h^{r+1} \left(\sum_{t \in T} |c_t|
\frac{\|t\|_1^{r+1}}{(r+1)!}\right) M$. -/
theorem scaledGridNorm_stencilTaylorRemainder_le {d N : ℕ} [NeZero N] (S : ShiftStencil d)
    (r : ℕ) {v : (Fin d → ℝ) → ℂ} (hv_diff : ContDiff ℝ (r + 1 : ℕ) v) {M : ℝ}
    (hbound : ∀ β ∈ Finset.piAntidiag Finset.univ (r + 1), ∀ x : Fin d → ℝ,
      ‖mixedPartialDeriv β v x‖ ≤ M) :
    scaledGridNorm (stencilTaylorRemainder d N S r v) ≤
      (gridStep N) ^ (r + 1) *
        (∑ t ∈ S.offsets,
          ‖S.coeff t‖ * ((∑ i : Fin d, |(t i : ℝ)|) ^ (r + 1) / ((r + 1).factorial : ℝ))) * M := by
  refine scaledGridNorm_le_of_pointwise _ fun j ↦ ?_
  rw [stencilTaylorRemainder]
  calc
    ‖∑ t ∈ S.offsets, S.coeff t *
        pointTaylorRemainder r v (fun i ↦ ((j i).val : ℝ) * gridStep N) t (gridStep N)‖
      ≤ ∑ t ∈ S.offsets, ‖S.coeff t *
          pointTaylorRemainder r v (fun i ↦ ((j i).val : ℝ) * gridStep N) t (gridStep N)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ S.offsets, ‖S.coeff t‖ *
          ((gridStep N) ^ (r + 1) *
            ((∑ i : Fin d, |(t i : ℝ)|) ^ (r + 1) / ((r + 1).factorial : ℝ)) * M) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_pointTaylorRemainder_le r hv_diff _ t (gridStep_nonneg N) hbound)
          (norm_nonneg _)
    _ = (gridStep N) ^ (r + 1) *
          (∑ t ∈ S.offsets,
            ‖S.coeff t‖ * ((∑ i : Fin d, |(t i : ℝ)|) ^ (r + 1) / ((r + 1).factorial : ℝ))) *
          M := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring

/-- Continuum differential operator $D_m v(x) := (-1)^m \sum_{|\alpha| = m}
\frac{\mu_\alpha}{\alpha!} \partial^\alpha v(x)$ determined by the $m$-th discrete moments of
a shift stencil (Eq. `eq:Dm`). -/
noncomputable def diffOpAtMomentOrder {d : ℕ} (S : ShiftStencil d) (m : ℕ)
    (v : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (-1 : ℂ) ^ m *
    ∑ α ∈ Finset.piAntidiag Finset.univ m,
      (discreteMoment S α / (MultiIndex.factorial α : ℂ)) * mixedPartialDeriv α v x

/-- Definitional formula for `diffOpAtMomentOrder`. -/
theorem diffOpAtMomentOrder_def {d : ℕ} (S : ShiftStencil d) (m : ℕ)
    (v : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    diffOpAtMomentOrder S m v x =
      (-1 : ℂ) ^ m *
        ∑ α ∈ Finset.piAntidiag Finset.univ m,
          (discreteMoment S α / (MultiIndex.factorial α : ℂ)) *
            mixedPartialDeriv α v x := by rfl

private lemma taylor_order_term_eq_diffOp {d N : ℕ} (S : ShiftStencil d) (q : ℕ)
    (v : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    ((gridStep N : ℂ) ^ q *
      ∑ α ∈ Finset.piAntidiag Finset.univ q,
        (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
          (MultiIndex.factorial α : ℂ)) *
        mixedPartialDeriv α v x) =
      (gridStep N : ℂ) ^ q * diffOpAtMomentOrder S q v x := by
  rw [diffOpAtMomentOrder_def]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mem_piAntidiag] at hα
  have hdeg : MultiIndex.degree α = q := hα.1
  rw [hdeg]; ring

/-- **Corollary III.7** (`cor:recovery`, expansion): if $S$ has moment order $m \ge 1$ and
$v \in C^{m+1}(\mathbb{R}^d, \mathbb{C})$ is $\mathbb{Z}^d$-periodic, then
$(A_h v_h)(j) = h^m (D_m v)(hj) + \mathcal{R}_{m+1,h}(j)$. -/
theorem stencilLM_sampleGrid_recovery {d N : ℕ} [NeZero N] {S : ShiftStencil d} {m : ℕ}
    (hm : HasMomentOrder S m) (_hm1 : 1 ≤ m) {v : (Fin d → ℝ) → ℂ}
    (hv_per : IsZPeriodic d v) (hv_diff : ContDiff ℝ (m + 1 : ℕ) v)
    (j : Fin d → ZMod N) :
    (stencilLM d N S (WithLp.toLp 2 (sampleGrid N v))).ofLp j =
      (gridStep N : ℂ) ^ m *
        diffOpAtMomentOrder S m v (fun i ↦ ((j i).val : ℝ) * gridStep N) +
        stencilTaylorRemainder d N S m v j := by
  rw [stencilLM_sampleGrid_taylor S m hv_per hv_diff j, Finset.sum_range_succ]
  have hlt :
      (∑ q ∈ Finset.range m,
        (gridStep N : ℂ) ^ q *
          ∑ α ∈ Finset.piAntidiag Finset.univ q,
            (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
              (MultiIndex.factorial α : ℂ)) *
            mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have hinner :
        (∑ α ∈ Finset.piAntidiag Finset.univ q,
          (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
            (MultiIndex.factorial α : ℂ)) *
          mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [Finset.mem_piAntidiag] at hα
      have hdeg : MultiIndex.degree α = q := hα.1
      simp [hm.1 α (by omega)]
    rw [hinner, mul_zero]
  rw [hlt, zero_add, taylor_order_term_eq_diffOp]

/-- **Corollary III.7** (`cor:recovery`, remainder bound): explicit $O(h^{m+1})$ bound on the
continuum recovery remainder $\|\mathcal{R}_{m+1,h}\|_{\ell_h^2}$. -/
theorem scaledGridNorm_recoveryRemainder_le {d N : ℕ} [NeZero N] (S : ShiftStencil d)
    (m : ℕ) {v : (Fin d → ℝ) → ℂ} (hv_diff : ContDiff ℝ (m + 1 : ℕ) v) {M : ℝ}
    (hbound : ∀ β ∈ Finset.piAntidiag Finset.univ (m + 1), ∀ x : Fin d → ℝ,
      ‖mixedPartialDeriv β v x‖ ≤ M) :
    scaledGridNorm (stencilTaylorRemainder d N S m v) ≤
      (gridStep N) ^ (m + 1) *
        (∑ t ∈ S.offsets,
          ‖S.coeff t‖ * ((∑ i : Fin d, |(t i : ℝ)|) ^ (m + 1) / ((m + 1).factorial : ℝ))) * M :=
  scaledGridNorm_stencilTaylorRemainder_le S m hv_diff hbound

/-- **Corollary III.8** (`cor:sharper-expansion`, expansion): if $S$ has moment order $m$ and
$\mu_\alpha = 0$ for all $m < |\alpha| < m + \rho$ ($\rho \ge 1$), then for $\mathbb{Z}^d$-periodic
$v \in C^{m+\rho+1}(\mathbb{R}^d, \mathbb{C})$,
$(A_h v_h)(j) = h^m (D_m v)(hj) + h^{m+\rho} (D_{m+\rho} v)(hj) + \mathcal{R}_{m+\rho+1,h}(j)$. -/
theorem stencilLM_sampleGrid_sharper_recovery {d N : ℕ} [NeZero N] {S : ShiftStencil d}
    {m ρ : ℕ} (hm : HasMomentOrder S m) (hρ : 1 ≤ ρ)
    (hvanish : ∀ α : MultiIndex d,
      m < MultiIndex.degree α → MultiIndex.degree α < m + ρ → discreteMoment S α = 0)
    {v : (Fin d → ℝ) → ℂ} (hv_per : IsZPeriodic d v)
    (hv_diff : ContDiff ℝ (m + ρ + 1 : ℕ) v) (j : Fin d → ZMod N) :
    (stencilLM d N S (WithLp.toLp 2 (sampleGrid N v))).ofLp j =
      (gridStep N : ℂ) ^ m *
        diffOpAtMomentOrder S m v (fun i ↦ ((j i).val : ℝ) * gridStep N) +
      (gridStep N : ℂ) ^ (m + ρ) *
        diffOpAtMomentOrder S (m + ρ) v (fun i ↦ ((j i).val : ℝ) * gridStep N) +
      stencilTaylorRemainder d N S (m + ρ) v j := by
  rw [stencilLM_sampleGrid_taylor S (m + ρ) hv_per hv_diff j, Finset.sum_range_succ]
  have hsplit : m + ρ = (m + 1) + (ρ - 1) := by omega
  have hrange :
      (∑ q ∈ Finset.range (m + ρ),
        (gridStep N : ℂ) ^ q *
          ∑ α ∈ Finset.piAntidiag Finset.univ q,
            (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
              (MultiIndex.factorial α : ℂ)) *
            mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) =
      (gridStep N : ℂ) ^ m *
        diffOpAtMomentOrder S m v (fun i ↦ ((j i).val : ℝ) * gridStep N) := by
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
    have hlt :
        (∑ q ∈ Finset.range m,
          (gridStep N : ℂ) ^ q *
            ∑ α ∈ Finset.piAntidiag Finset.univ q,
              (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
                (MultiIndex.factorial α : ℂ)) *
              mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_range] at hq
      have hinner :
          (∑ α ∈ Finset.piAntidiag Finset.univ q,
            (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
              (MultiIndex.factorial α : ℂ)) *
            mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) = 0 := by
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        rw [Finset.mem_piAntidiag] at hα
        have hdeg : MultiIndex.degree α = q := hα.1
        simp [hm.1 α (by omega)]
      rw [hinner, mul_zero]
    have hmid :
        (∑ k ∈ Finset.range (ρ - 1),
          (gridStep N : ℂ) ^ (m + 1 + k) *
            ∑ α ∈ Finset.piAntidiag Finset.univ (m + 1 + k),
              (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
                (MultiIndex.factorial α : ℂ)) *
              mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hinner :
          (∑ α ∈ Finset.piAntidiag Finset.univ (m + 1 + k),
            (((-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α) /
              (MultiIndex.factorial α : ℂ)) *
            mixedPartialDeriv α v (fun i ↦ ((j i).val : ℝ) * gridStep N)) = 0 := by
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        rw [Finset.mem_piAntidiag] at hα
        have hdeg : MultiIndex.degree α = m + 1 + k := hα.1
        simp [hvanish α (by omega) (by omega)]
      rw [hinner, mul_zero]
    rw [hlt, zero_add, hmid, add_zero, taylor_order_term_eq_diffOp]
  rw [hrange, taylor_order_term_eq_diffOp]

/-- **Corollary III.8** (`cor:sharper-expansion`, remainder bound): explicit $O(h^{m+\rho+1})$
bound on $\|\mathcal{R}_{m+\rho+1,h}\|_{\ell_h^2}$. -/
theorem scaledGridNorm_sharperRemainder_le {d N : ℕ} [NeZero N] (S : ShiftStencil d)
    (m ρ : ℕ) {v : (Fin d → ℝ) → ℂ} (hv_diff : ContDiff ℝ (m + ρ + 1 : ℕ) v) {M : ℝ}
    (hbound : ∀ β ∈ Finset.piAntidiag Finset.univ (m + ρ + 1), ∀ x : Fin d → ℝ,
      ‖mixedPartialDeriv β v x‖ ≤ M) :
    scaledGridNorm (stencilTaylorRemainder d N S (m + ρ) v) ≤
      (gridStep N) ^ (m + ρ + 1) *
        (∑ t ∈ S.offsets,
          ‖S.coeff t‖ *
            ((∑ i : Fin d, |(t i : ℝ)|) ^ (m + ρ + 1) / ((m + ρ + 1).factorial : ℝ))) * M :=
  scaledGridNorm_stencilTaylorRemainder_le S (m + ρ) hv_diff hbound

/-- Continuum differential operator determined at moment order $m = 2$ by the 2D five-point
Laplacian stencil is the Euclidean Laplacian $D_2 v = \partial_{x_0}^2 v + \partial_{x_1}^2 v$. -/
theorem diffOpAtMomentOrder_laplacian5Stencil (v : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) :
    diffOpAtMomentOrder laplacian5Stencil 2 v x =
      (coordPartialDeriv 0)^[2] v x + (coordPartialDeriv 1)^[2] v x := by
  rw [diffOpAtMomentOrder_def]
  have hanti : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 =
      {![2, 0], ![1, 1], ![0, 2]} := by
    ext α
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_two, Finset.mem_univ, implies_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hcases : (α 0 = 2 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 1) ∨ (α 0 = 0 ∧ α 1 = 2) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hanti, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases laplacian5Stencil_moments_two with ⟨h20, h11, h02⟩
  have hf20 : MultiIndex.factorial ![2, 0] = 2 := by
    simp [MultiIndex.factorial_def, Fin.prod_univ_two]
  have hf02 : MultiIndex.factorial ![0, 2] = 2 := by
    simp [MultiIndex.factorial_def, Fin.prod_univ_two]
  have hm20 : mixedPartialDeriv ![2, 0] v = (coordPartialDeriv 0)^[2] v := by
    have hsingle : (![2, 0] : MultiIndex 2) = Pi.single 0 2 := by ext i; fin_cases i <;> rfl
    rw [hsingle, mixedPartialDeriv_single]
  have hm02 : mixedPartialDeriv ![0, 2] v = (coordPartialDeriv 1)^[2] v := by
    have hsingle : (![0, 2] : MultiIndex 2) = Pi.single 1 2 := by ext i; fin_cases i <;> rfl
    rw [hsingle, mixedPartialDeriv_single]
  rw [h20, h11, h02, hf20, hf02, hm20, hm02]
  norm_num

end PhysicalTaylorAndRecovery

end Papers.arxiv_2607_11596
