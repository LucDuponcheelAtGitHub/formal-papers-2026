module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Koch, Akhilesh P. Nandan,
   "Generalized saddle-node ghosts and their composite structures in dynamical systems",
   arXiv:2604.05194 (v3), https://arxiv.org/abs/2604.05194v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.HyperbolicSpectrum
public import PaperLib.Dynamics.Flow.SaddleNodeGhost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2604_05194.NormalForm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Theoretical Framework, Hyperbolic Persistence, and GhostID Diagnostics

Formalization of the dynamical-systems framework, hyperbolic fixed-point spectral persistence
(Supplementary Section 1.5, Theorem 1.1), GhostID trajectory diagnostics, and composite ghost
structures from D. Koch and A. P. Nandan (*Generalized saddle-node ghosts and their composite
structures in dynamical systems*, `arXiv:2604.05194v3`):

1. **Hyperbolic fixed-point classification and scalar normal form**: equilibria (`IsEquilibrium`),
   sinks (`IsSink`), repellers (`IsRepeller`), index-$k$ saddles (`IsHyperbolicSaddle`),
   non-hyperbolic equilibria (`IsNonHyperbolicEquilibrium`), the hyperbolic trichotomy on
   $\mathbb{R}^n$ ($n \ge 1$, `hyperbolicEquilibrium_trichotomy`), and the 1D fold normal form
   `scalarNormalForm` ($\dot{x} = \mu + x^2$).
2. **Hyperbolic fixed-point neighborhood eigenvalue persistence**: Supplementary Theorem 1.1
   (`eigenvalues_no_sign_change_near_hyperbolic_equilibrium`), proving both `Multiset.Rel`
   root-ball sign matching and intermediate-value branch sign constancy along integral curves in
   $B(x^*, \delta)$ around any hyperbolic singularity $x^*$.
3. **GhostID trajectory evaluation and composite ghost structures**: negative log-slowness
   `negLogSlowness` ($pQ_\rho(x) = -\log Q_\rho(x)$ on $Q_\rho(x) > 0$), `ExitsBallAfter`,
   `HasEigenvalueSignCrossingOn`, `GhostIDDetectsOn`, conditional sign-crossing along $j$ linearly
   independent directions under `Dynamics.GhostEigenvalueCrossingConjecture`
   (`exists_eigenvalueSignCrossing_of_conjecture`), joint ghost and GhostID detection witness on
   `scalarNormalForm` (`ghostIDDetectsOn_scalarNormalForm`), non-misidentification near hyperbolic
   equilibria (`not_ghostIDDetectsOn_near_hyperbolic_equilibrium`), and composite directed ghost
   transition graphs (`Digraph (Fin N)`), channels, and cycles (`ghostTransitionGraph`,
   `ghostTransitionGraph_mono`, `ghostTransitionGraph_directed_and_selfLoop`, `IsGhostChannel`,
   `IsGhostCycle`, `exists_ghostCycle_of_length_gt`).

## Source correspondence

* D. Koch and A. P. Nandan, *Generalized saddle-node ghosts and their composite structures in
  dynamical systems*, `arXiv:2604.05194v3` (2026), Sections 2.1–2.2 and Supplementary Sections
  1.1–1.2, 1.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05194

open Filter Metric Set Topology
open scoped ContDiff

/-! ### Hyperbolic fixed-point classification and scalar normal form -/

section HyperbolicClassification

section
variable {n : ℕ}

/-- Predicate that $x^* \in \mathbb{R}^n$ is an equilibrium of $f$, i.e., $f(x^*) = 0$. -/
def IsEquilibrium (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop := f xStar = 0

/-- Characterization of `IsEquilibrium`. -/
@[simp, grind =]
lemma isEquilibrium_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} : IsEquilibrium f xStar ↔ f xStar = 0 := by rfl

/-- Predicate that $x^* \in \mathbb{R}^n$ is a hyperbolic sink of $f$ ($\mathrm{Re}(z) < 0$ for
all $z \in \sigma_{\mathbb{C}}(D f(x^*)_{\mathbb{C}})$). -/
def IsSink (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  DifferentiableAt ℝ f xStar ∧ f xStar = 0 ∧
    ∀ z ∈ Dynamics.complexifiedSpectrum (fderiv ℝ f xStar).toLinearMap, z.re < 0

/-- Characterization of `IsSink`. -/
@[simp, grind =]
lemma isSink_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsSink f xStar ↔ DifferentiableAt ℝ f xStar ∧ f xStar = 0 ∧
      ∀ z ∈ Dynamics.complexifiedSpectrum (fderiv ℝ f xStar).toLinearMap, z.re < 0 := by rfl

/-- Predicate that $x^* \in \mathbb{R}^n$ is a hyperbolic repeller of $f$ ($0 < \mathrm{Re}(z)$ for
all $z \in \sigma_{\mathbb{C}}(D f(x^*)_{\mathbb{C}})$). -/
def IsRepeller (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  DifferentiableAt ℝ f xStar ∧ f xStar = 0 ∧
    ∀ z ∈ Dynamics.complexifiedSpectrum (fderiv ℝ f xStar).toLinearMap, 0 < z.re

/-- Characterization of `IsRepeller`. -/
@[simp, grind =]
lemma isRepeller_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsRepeller f xStar ↔ DifferentiableAt ℝ f xStar ∧ f xStar = 0 ∧
      ∀ z ∈ Dynamics.complexifiedSpectrum (fderiv ℝ f xStar).toLinearMap, 0 < z.re := by rfl

/-- Predicate that $x^* \in \mathbb{R}^n$ is a hyperbolic saddle of unstable index $k$
($0 < k < n$): a hyperbolic singularity with $k$ eigenvalues having $\mathrm{Re}(z) > 0$ and
$n - k$ having $\mathrm{Re}(z) < 0$. -/
def IsHyperbolicSaddle (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  Dynamics.IsHyperbolicSingularity f xStar ∧ (0 < k ∧ k < n) ∧
    Dynamics.posRealPartEigenCount (fderiv ℝ f xStar).toLinearMap = k ∧
    Dynamics.negRealPartEigenCount (fderiv ℝ f xStar).toLinearMap = n - k

/-- Characterization of `IsHyperbolicSaddle`. -/
@[simp, grind =]
lemma isHyperbolicSaddle_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    IsHyperbolicSaddle f xStar k ↔ Dynamics.IsHyperbolicSingularity f xStar ∧ (0 < k ∧ k < n) ∧
      Dynamics.posRealPartEigenCount (fderiv ℝ f xStar).toLinearMap = k ∧
      Dynamics.negRealPartEigenCount (fderiv ℝ f xStar).toLinearMap = n - k := by rfl

/-- Predicate that $x^* \in \mathbb{R}^n$ is a non-hyperbolic equilibrium of $f$. -/
def IsNonHyperbolicEquilibrium (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsEquilibrium f xStar ∧ ¬ Dynamics.IsHyperbolicSingularity f xStar

/-- Characterization of `IsNonHyperbolicEquilibrium`. -/
@[simp, grind =]
lemma isNonHyperbolicEquilibrium_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsNonHyperbolicEquilibrium f xStar ↔
      IsEquilibrium f xStar ∧ ¬ Dynamics.IsHyperbolicSingularity f xStar := by rfl

end

/-- Every hyperbolic equilibrium on $\mathbb{R}^n$ is a sink, a repeller, or a hyperbolic saddle
of some unstable index $k$ ($0 < k < n$). -/
theorem hyperbolicEquilibrium_trichotomy {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : Dynamics.IsHyperbolicSingularity f xStar) :
    IsSink f xStar ∨ IsRepeller f xStar ∨ ∃ k : ℕ, IsHyperbolicSaddle f xStar k := by
  rcases h with ⟨hdiff, hzero, hspec⟩
  let L := (fderiv ℝ f xStar).toLinearMap
  let p := Dynamics.complexCharpoly L
  have hsum : Dynamics.posRealPartEigenCount L + Dynamics.negRealPartEigenCount L = n := by
    simpa [finrank_euclideanSpace_fin] using
      Dynamics.posRealPartEigenCount_add_negRealPartEigenCount_of_re_ne_zero L hspec
  set k := Dynamics.posRealPartEigenCount L
  by_cases hk0 : k = 0
  · refine Or.inl (isSink_iff.mpr ⟨hdiff, hzero, fun z hz ↦
      lt_of_le_of_ne (not_lt.mp ?_) (hspec z hz)⟩)
    have hk0' : @Multiset.countP ℂ (fun w : ℂ ↦ 0 < w.re) (Classical.decPred _) p.roots = 0 := by
      rwa [← Dynamics.posRealPartEigenCount_def]
    exact (@Multiset.countP_eq_zero ℂ (fun w : ℂ ↦ 0 < w.re)
      (Classical.decPred _) p.roots).mp hk0' z ((Dynamics.mem_roots_complexCharpoly_iff L z).mpr hz)
  · by_cases hkn : k = n
    · refine Or.inr (Or.inl (isRepeller_iff.mpr ⟨hdiff, hzero, fun z hz ↦
        lt_of_le_of_ne (not_lt.mp ?_) (hspec z hz).symm⟩))
      have hneg0 : @Multiset.countP ℂ (fun w : ℂ ↦ w.re < 0) (Classical.decPred _) p.roots = 0 := by
        rw [← Dynamics.negRealPartEigenCount_def]; omega
      exact (@Multiset.countP_eq_zero ℂ (fun w : ℂ ↦ w.re < 0)
        (Classical.decPred _) p.roots).mp hneg0 z
        ((Dynamics.mem_roots_complexCharpoly_iff L z).mpr hz)
    · exact Or.inr (Or.inr ⟨k, isHyperbolicSaddle_iff.mpr ⟨⟨hdiff, hzero, hspec⟩,
        ⟨Nat.pos_of_ne_zero hk0, lt_of_le_of_ne (Nat.le.intro hsum) hkn⟩, rfl,
        Nat.eq_sub_of_add_eq' hsum⟩⟩)

/-- A hyperbolic equilibrium on $\mathbb{R}^n$ ($1 \le n$) cannot simultaneously be a sink and a
repeller. -/
theorem isSink_not_isRepeller {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hsink : IsSink f xStar) : ¬ IsRepeller f xStar := by
  intro hrep
  rcases isSink_iff.mp hsink with ⟨-, -, hs⟩
  rcases isRepeller_iff.mp hrep with ⟨-, -, hr⟩
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) hpos
  have hne : Dynamics.complexifiedSpectrum (fderiv ℝ f xStar).toLinearMap ≠ ∅ :=
    (Dynamics.complexifiedSpectrum_eq_empty_iff _).not.mpr (not_subsingleton_iff_nontrivial.mpr hnt)
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact lt_asymm (hs z hz) (hr z hz)

/-- The planar linear saddle `Dynamics.saddleField` has a hyperbolic saddle of index $1$ at the
origin. -/
theorem isHyperbolicSaddle_saddleField : IsHyperbolicSaddle Dynamics.saddleField 0 1 := by
  rw [isHyperbolicSaddle_iff]
  refine ⟨Dynamics.isHyperbolicSingularity_saddleField.2, ⟨one_pos, by omega⟩, ?_⟩
  simpa using Dynamics.eigenCount_saddleField 0

/-- The canonical one-dimensional saddle-node normal form $\dot{x} = \mu + x^2$ on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def scalarNormalForm (x μ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  multiDimNormalForm 1 1 0 x μ

/-- Definitional equality for `scalarNormalForm`. -/
lemma scalarNormalForm_def (x μ : EuclideanSpace ℝ (Fin 1)) :
    scalarNormalForm x μ = multiDimNormalForm 1 1 0 x μ := by rfl

/-- Coordinate evaluation of `scalarNormalForm`. -/
@[simp, grind =]
lemma scalarNormalForm_apply (x μ : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    scalarNormalForm x μ i = μ i + (x i) ^ 2 := by
  fin_cases i; simp [scalarNormalForm_def]

private lemma complexifiedSpectrum_scalarNormalForm (x μ : EuclideanSpace ℝ (Fin 1)) :
    Dynamics.complexifiedSpectrum (fderiv ℝ (fun y ↦ scalarNormalForm y μ) x).toLinearMap =
      {((2 * x 0 : ℝ) : ℂ)} := by
  ext z
  rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]
  have hfn : (fun y ↦ scalarNormalForm y μ) = fun y ↦ multiDimNormalForm 1 1 0 y μ :=
    funext fun y ↦ scalarNormalForm_def y μ
  rw [hfn, fderiv_multiDimNormalForm, charpoly_diagEuclideanCLM]
  simp [sub_eq_zero]

private lemma scalarNormalForm_root_eq_and_spec {μ : EuclideanSpace ℝ (Fin 1)}
    (s : ℝ) (hs : s ^ 2 = -μ 0) :
    DifferentiableAt ℝ (fun x ↦ scalarNormalForm x μ) (EuclideanSpace.single 0 s) ∧
      scalarNormalForm (EuclideanSpace.single 0 s) μ = 0 ∧
      ∀ z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (fun x ↦ scalarNormalForm x μ) (EuclideanSpace.single 0 s)).toLinearMap,
        z.re = 2 * s := by
  have hfn : (fun x ↦ scalarNormalForm x μ) = fun x ↦ multiDimNormalForm 1 1 0 x μ :=
    funext fun x ↦ scalarNormalForm_def x μ
  refine ⟨hfn ▸ (hasFDerivAt_multiDimNormalForm 1 1 0 _ μ).differentiableAt, ?_, ?_⟩
  · ext i; fin_cases i; simp [scalarNormalForm_apply]; nlinarith
  · intro z hz; rw [complexifiedSpectrum_scalarNormalForm] at hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    simp [EuclideanSpace.single]

/-- For $\mu < 0$, the one-dimensional normal form $\dot{x} = \mu + x^2$ has exactly two
equilibria $x^*_\pm = \pm\sqrt{-\mu}$, with $x^*_- = -\sqrt{-\mu}$ a sink and
$x^*_+ = +\sqrt{-\mu}$ a repeller. -/
theorem scalarNormalForm_equilibria_neg {μ : EuclideanSpace ℝ (Fin 1)} (hμ : μ 0 < 0) :
    (∀ x : EuclideanSpace ℝ (Fin 1),
      scalarNormalForm x μ = 0 ↔ x 0 = -Real.sqrt (-μ 0) ∨ x 0 = Real.sqrt (-μ 0)) ∧
      IsSink (fun x ↦ scalarNormalForm x μ) (EuclideanSpace.single 0 (-Real.sqrt (-μ 0))) ∧
      IsRepeller (fun x ↦ scalarNormalForm x μ) (EuclideanSpace.single 0 (Real.sqrt (-μ 0))) := by
  have hneg_pos : 0 < -μ 0 := neg_pos.mpr hμ
  have hsqrt_pos : 0 < Real.sqrt (-μ 0) := Real.sqrt_pos.mpr hneg_pos
  have hsq : (Real.sqrt (-μ 0)) ^ 2 = -μ 0 := Real.sq_sqrt hneg_pos.le
  obtain ⟨hd₁, hz₁, hs₁⟩ := scalarNormalForm_root_eq_and_spec (-Real.sqrt (-μ 0)) (by nlinarith)
  obtain ⟨hd₂, hz₂, hs₂⟩ := scalarNormalForm_root_eq_and_spec (Real.sqrt (-μ 0)) hsq
  refine ⟨fun x ↦ ?_, isSink_iff.mpr ⟨hd₁, hz₁, fun z hz ↦ by rw [hs₁ z hz]; linarith⟩,
    isRepeller_iff.mpr ⟨hd₂, hz₂, fun z hz ↦ by rw [hs₂ z hz]; linarith⟩⟩
  constructor
  · intro hx
    have h0 : μ 0 + (x 0) ^ 2 = 0 := by
      simpa [scalarNormalForm_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (x 0) ^ 2 = (Real.sqrt (-μ 0)) ^ 2)).symm
  · rintro (hx | hx) <;>
      · ext i; fin_cases i; rw [scalarNormalForm_apply, PiLp.zero_apply]; simp [hx]; nlinarith [hsq]

/-- At $\mu = 0$, the origin $x^* = 0$ is a $(1, 0)$ saddle-node equilibrium of `scalarNormalForm`
(hence a non-hyperbolic equilibrium) and is semi-stable: $\dot{x} > 0$ for all $x \neq 0$. -/
theorem scalarNormalForm_saddleNode_zero :
    Dynamics.IsSaddleNodeEquilibrium scalarNormalForm 1 0 0 0 ∧
      IsNonHyperbolicEquilibrium (fun x ↦ scalarNormalForm x 0) 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 → 0 < scalarNormalForm x 0 0 := by
  have hfn : scalarNormalForm = multiDimNormalForm 1 1 0 :=
    funext₂ fun x μ ↦ scalarNormalForm_def x μ
  have hsn : Dynamics.IsSaddleNodeEquilibrium scalarNormalForm 1 0 0 0 :=
    hfn ▸ multiDimNormalForm_saddleNode le_rfl le_rfl
  refine ⟨hsn, isNonHyperbolicEquilibrium_iff.mpr ⟨hsn.eq_zero, hsn.not_isHyperbolicSingularity⟩,
    fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun hzero ↦ hx (by ext i; fin_cases i; exact hzero)
  simp only [scalarNormalForm_apply, PiLp.zero_apply, zero_add]
  exact sq_pos_iff.mpr hx0

/-- For $\mu > 0$ and any radius $r > 0$, `scalarNormalForm` has no equilibria and exhibits an
attracting ghost at $x_g = 0$ on `Metric.closedBall 0 r`. -/
theorem scalarNormalForm_ghost_pos {μ : EuclideanSpace ℝ (Fin 1)} (hμ : 0 < μ 0)
    {r : ℝ} (hr : 0 < r) :
    (∀ x : EuclideanSpace ℝ (Fin 1), scalarNormalForm x μ ≠ 0) ∧
      Dynamics.IsAttractingGhost scalarNormalForm 1 μ (Metric.closedBall 0 r) 0 := by
  have hfn : scalarNormalForm = multiDimNormalForm 1 1 0 :=
    funext₂ fun x μ' ↦ scalarNormalForm_def x μ'
  refine ⟨fun x hx ↦ ?_,
    hfn ▸ multiDimNormalForm_attractingGhost le_rfl le_rfl hr fun i ↦ by fin_cases i; exact hμ⟩
  have h0 : μ 0 + (x 0) ^ 2 = 0 := by
    simpa [scalarNormalForm_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
  nlinarith [sq_nonneg (x 0)]

end HyperbolicClassification

/-! ### Supplementary Section 1.5 (Theorem 1.1): Eigenvalues near hyperbolic fixed points -/

section HyperbolicPersistence

/-- **Eigenvalues Along Trajectories in Neighborhoods of Hyperbolic Fixed Points.**
Let $\dot{x} = f(x)$ be a $C^1$ autonomous dynamical system on $\mathbb{R}^n$ with a hyperbolic
singularity $x^*$. Then there exist $\delta > 0$ and $\varepsilon > 0$ such that:
1. every ball $B(z_0, \varepsilon)$ around a Jacobian eigenvalue $z_0$ at $x^*$ stays strictly in
   the same open half-plane as $z_0$, and for every $x \in B(x^*, \delta)$ the root multiset of
   $\chi_{D f(x)}^{\mathbb{C}}$ is matched within $\varepsilon$ (`Multiset.Rel`) to that of
   $\chi_{D f(x^*)}^{\mathbb{C}}$, preserving $\mathrm{Re}(w) \neq 0$ and both half-plane
   multiplicity counts;
2. along any integral curve $\gamma$ of $f$ on a preconnected time set $I \subseteq \mathbb{R}$
   with $\gamma(I) \subseteq B(x^*, \delta)$, any continuous instantaneous eigenvalue branch
   $\lambda \colon \mathbb{R} \to \mathbb{C}$ satisfies $\mathrm{Re}(\lambda(t)) \neq 0$ and
   preserves its real-part sign across $I$. -/
theorem eigenvalues_no_sign_change_near_hyperbolic_equilibrium {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : Dynamics.IsHyperbolicSingularity f xStar) :
    ∃ δ > 0, ∃ ε > 0,
      (∀ z₀ ∈ (Dynamics.complexCharpoly (fderiv ℝ f xStar).toLinearMap).roots,
        ∀ w ∈ Metric.ball z₀ ε,
          w.re ≠ 0 ∧ (0 < w.re ↔ 0 < z₀.re) ∧ (w.re < 0 ↔ z₀.re < 0)) ∧
      (∀ x ∈ Metric.ball xStar δ,
        (Dynamics.complexCharpoly (fderiv ℝ f xStar).toLinearMap).roots.Rel
          (fun z w ↦ ‖z - w‖ < ε)
          (Dynamics.complexCharpoly (fderiv ℝ f x).toLinearMap).roots ∧
        (∀ w ∈ Dynamics.complexifiedSpectrum (fderiv ℝ f x).toLinearMap, w.re ≠ 0) ∧
        Dynamics.posRealPartEigenCount (fderiv ℝ f x).toLinearMap =
          Dynamics.posRealPartEigenCount (fderiv ℝ f xStar).toLinearMap ∧
        Dynamics.negRealPartEigenCount (fderiv ℝ f x).toLinearMap =
          Dynamics.negRealPartEigenCount (fderiv ℝ f xStar).toLinearMap) ∧
      (∀ {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {ev : ℝ → ℂ},
        IsPreconnected I → IsIntegralCurveOn γ (fun _ ↦ f) I →
        γ '' I ⊆ Metric.ball xStar δ → ContinuousOn ev I →
        (∀ t ∈ I, ev t ∈ Dynamics.complexifiedSpectrum (fderiv ℝ f (γ t)).toLinearMap) →
        (∀ t ∈ I, (ev t).re ≠ 0) ∧
        (∀ t₁ ∈ I, ∀ t₂ ∈ I,
          (0 < (ev t₁).re ↔ 0 < (ev t₂).re) ∧
          ((ev t₁).re < 0 ↔ (ev t₂).re < 0))) := by
  have hf_cont : ContinuousAt (fderiv ℝ f) xStar :=
    (hf.continuous_fderiv one_ne_zero).continuousAt
  obtain ⟨δ₁, hδ₁, ε, hε, hsign, hrel⟩ :=
    Dynamics.exists_pos_ball_roots_rel_of_isHyperbolicSingularity hf_cont hx
  obtain ⟨δ₂, hδ₂, hcounts⟩ :=
    Dynamics.exists_pos_ball_hyperbolic_of_isHyperbolicSingularity hf_cont hx
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, ε, hε, hsign, fun x hx_ball ↦ ?_, ?_⟩
  · exact ⟨hrel x (Metric.ball_subset_ball (min_le_left _ _) hx_ball),
      hcounts x (Metric.ball_subset_ball (min_le_right _ _) hx_ball)⟩
  · intro I γ ev hI _ hsub hcont hspec
    have hne : ∀ t ∈ I, (ev t).re ≠ 0 := fun t ht ↦
      (hcounts (γ t) (Metric.ball_subset_ball (min_le_right _ _)
        (hsub (Set.mem_image_of_mem γ ht)))).1 (ev t) (hspec t ht)
    have hre_cont : ContinuousOn (fun t ↦ (ev t).re) I :=
      Complex.continuous_re.comp_continuousOn hcont
    have hno_cross : ∀ {a b : ℝ}, a ∈ I → b ∈ I → (ev a).re < 0 → 0 < (ev b).re → False := by
      intro a b ha hb hneg hpos
      obtain ⟨c, hcI, hc0⟩ :=
        hI.intermediate_value₂ ha hb hre_cont continuousOn_const hneg.le hpos.le
      exact hne c hcI hc0
    refine ⟨hne, fun t₁ ht₁ t₂ ht₂ ↦ ⟨⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩, ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩⟩
    · rcases lt_or_gt_of_ne (hne t₂ ht₂) with hneg | hpos
      · exact False.elim (hno_cross ht₂ ht₁ hneg h1)
      · exact hpos
    · rcases lt_or_gt_of_ne (hne t₁ ht₁) with hneg | hpos
      · exact False.elim (hno_cross ht₁ ht₂ hneg h2)
      · exact hpos
    · rcases lt_or_gt_of_ne (hne t₂ ht₂) with hneg | hpos
      · exact hneg
      · exact False.elim (hno_cross ht₁ ht₂ h1 hpos)
    · rcases lt_or_gt_of_ne (hne t₁ ht₁) with hneg | hpos
      · exact hneg
      · exact False.elim (hno_cross ht₂ ht₁ h2 hpos)

end HyperbolicPersistence

/-! ### GhostID trajectory evaluation and composite ghost structures -/

section GhostIDAndCompositeStructures

section
variable {n m : ℕ}

/-- Negative log-slowness $pQ_\rho(x) = -\log Q_\rho(x)$ used by GhostID on non-equilibrium states
($Q_\rho(x) > 0$) to turn local slowness minima along trajectories into prominent peaks. -/
noncomputable def negLogSlowness
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.log (Dynamics.kineticSlowness f ρ x)

/-- Definitional equality for `negLogSlowness`. -/
lemma negLogSlowness_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) :
    negLogSlowness f ρ = fun x ↦ -Real.log (Dynamics.kineticSlowness f ρ x) := by rfl

/-- Pointwise evaluation of `negLogSlowness`. -/
@[simp, grind =]
lemma negLogSlowness_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    negLogSlowness f ρ x = -Real.log (Dynamics.kineticSlowness f ρ x) := by rfl

/-- On states with strictly positive kinetic slowness ($Q_\rho(x) > 0$, $Q_\rho(y) > 0$),
`negLogSlowness` reverses non-strict inequalities on `Dynamics.kineticSlowness`. -/
lemma negLogSlowness_le_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : 0 < Dynamics.kineticSlowness f ρ x) (hy : 0 < Dynamics.kineticSlowness f ρ y) :
    negLogSlowness f ρ y ≤ negLogSlowness f ρ x ↔
      Dynamics.kineticSlowness f ρ x ≤ Dynamics.kineticSlowness f ρ y := by
  rw [negLogSlowness_apply, negLogSlowness_apply, neg_le_neg_iff, Real.log_le_log_iff hx hy]

/-- On states with strictly positive kinetic slowness ($Q_\rho(x) > 0$, $Q_\rho(y) > 0$),
`negLogSlowness` reverses strict inequalities on `Dynamics.kineticSlowness`. -/
lemma negLogSlowness_lt_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : 0 < Dynamics.kineticSlowness f ρ x) (hy : 0 < Dynamics.kineticSlowness f ρ y) :
    negLogSlowness f ρ y < negLogSlowness f ρ x ↔
      Dynamics.kineticSlowness f ρ x < Dynamics.kineticSlowness f ρ y := by
  rw [negLogSlowness_apply, negLogSlowness_apply, neg_lt_neg_iff, Real.log_lt_log_iff hx hy]

/-- Predicate that a curve $\gamma \colon \mathbb{R} \to \mathbb{R}^n$ on $J \subseteq \mathbb{R}$
exits the open $\varepsilon$-ball around $x_{Q_{\min}}$ in forward time after $t_0$. -/
def ExitsBallAfter (J : Set ℝ) (t₀ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (xQmin : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Prop :=
  ∃ t ∈ J, t₀ < t ∧ γ t ∉ Metric.ball xQmin ε

/-- Characterization of `ExitsBallAfter`. -/
@[simp, grind =]
lemma exitsBallAfter_iff {J : Set ℝ} {t₀ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {xQmin : EuclideanSpace ℝ (Fin n)} {ε : ℝ} :
    ExitsBallAfter J t₀ γ xQmin ε ↔ ∃ t ∈ J, t₀ < t ∧ γ t ∉ Metric.ball xQmin ε := by rfl

/-- Predicate that along $\gamma \colon \mathbb{R} \to \mathbb{R}^n$ on $I \subseteq \mathbb{R}$,
some continuous instantaneous eigenvalue branch $\lambda \colon \mathbb{R} \to \mathbb{C}$ of
$D_x f(\gamma(t), \rho)$ crosses in real part from strictly negative at $t_1 \in I$ to strictly
positive at a later time $t_2 \in I$ ($t_1 < t_2$). -/
def HasEigenvalueSignCrossingOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (t₁ t₂ : ℝ) (ev : ℝ → ℂ), t₁ ∈ I ∧ t₂ ∈ I ∧ t₁ < t₂ ∧ ContinuousOn ev I ∧
    (∀ t ∈ I,
      ev t ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (fun x ↦ f x ρ) (γ t)).toLinearMap) ∧
    (ev t₁).re < 0 ∧ 0 < (ev t₂).re

/-- Characterization of `HasEigenvalueSignCrossingOn`. -/
@[simp, grind =]
lemma hasEigenvalueSignCrossingOn_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    HasEigenvalueSignCrossingOn f ρ I γ ↔ ∃ (t₁ t₂ : ℝ) (ev : ℝ → ℂ),
      t₁ ∈ I ∧ t₂ ∈ I ∧ t₁ < t₂ ∧ ContinuousOn ev I ∧ (∀ t ∈ I,
        ev t ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (fun x ↦ f x ρ) (γ t)).toLinearMap) ∧
      (ev t₁).re < 0 ∧ 0 < (ev t₂).re := by rfl

/-- Predicate that the GhostID algorithm detects a ghost along an integral curve $\gamma$ on domain
$J \subseteq \mathbb{R}$ across the preconnected segment $I \subseteq J$ around a non-equilibrium
local slowness minimum $x_{Q_{\min}} = \gamma(t_0)$ ($Q_\rho(x_{Q_{\min}}) > 0$) with forward exit
from $B(x_{Q_{\min}}, \varepsilon)$ after $t_0$ and negative-to-positive eigenvalue crossing on
$I$. -/
def GhostIDDetectsOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (J I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (xQmin : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Prop :=
  I ⊆ J ∧ IsPreconnected I ∧ IsIntegralCurveOn γ (fun _ x ↦ f x ρ) J ∧
  0 < Dynamics.kineticSlowness f ρ xQmin ∧
  (∃ t₀ ∈ I, γ t₀ = xQmin ∧
    (∀ t ∈ I, Dynamics.kineticSlowness f ρ xQmin ≤ Dynamics.kineticSlowness f ρ (γ t)) ∧
    ExitsBallAfter J t₀ γ xQmin ε) ∧
  γ '' I ⊆ Metric.ball xQmin ε ∧ HasEigenvalueSignCrossingOn f ρ I γ

/-- Characterization of `GhostIDDetectsOn`. -/
@[simp, grind =]
lemma ghostIDDetectsOn_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {J I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {xQmin : EuclideanSpace ℝ (Fin n)} {ε : ℝ} :
    GhostIDDetectsOn f ρ J I γ xQmin ε ↔
      I ⊆ J ∧ IsPreconnected I ∧ IsIntegralCurveOn γ (fun _ x ↦ f x ρ) J ∧
      0 < Dynamics.kineticSlowness f ρ xQmin ∧
      (∃ t₀ ∈ I, γ t₀ = xQmin ∧
        (∀ t ∈ I, Dynamics.kineticSlowness f ρ xQmin ≤ Dynamics.kineticSlowness f ρ (γ t)) ∧
        ExitsBallAfter J t₀ γ xQmin ε) ∧
      γ '' I ⊆ Metric.ball xQmin ε ∧ HasEigenvalueSignCrossingOn f ρ I γ := by rfl

end

/-- Conditional bridge theorem under standard Lean axioms: assuming
`Dynamics.GhostEigenvalueCrossingConjecture`, every interior $(j, k)$ saddle-node ghost
$x_g \in \mathrm{int}(\mathcal{A})$ admits $j$ linearly independent unit directions $u_i$ and radii
$\delta_i > 0$ such that every line segment $t \mapsto x_g + t u_i$ on $B(0, \delta_i)$ stays
inside $\mathcal{A}$ and satisfies the GhostID spectral criterion `HasEigenvalueSignCrossingOn`. -/
theorem exists_eigenvalueSignCrossing_of_conjecture
    (hconj : Dynamics.GhostEigenvalueCrossingConjecture) {n m j k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)}
    (hghost : Dynamics.IsSaddleNodeGhost f j k ρ A xg) (hint : xg ∈ interior A) :
    ∃ (u : Fin j → EuclideanSpace ℝ (Fin n)) (δ : Fin j → ℝ),
      LinearIndependent ℝ u ∧
      ∀ i : Fin j, ‖u i‖ = 1 ∧ 0 < δ i ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i), xg + t • u i ∈ A) ∧
        HasEigenvalueSignCrossingOn f ρ (Metric.ball (0 : ℝ) (δ i)) (fun t ↦ xg + t • u i) := by
  obtain ⟨u, δ, _, ev, hlin, hi⟩ :=
    Dynamics.ghostEigenvalueCrossingConjecture_iff.mp hconj n m j k f ρ A xg hghost hint
  refine ⟨u, δ, hlin, fun i ↦ ?_⟩
  rcases hi i with ⟨hu, hδ, -, hcont, -, hmemA, hspec, hneg, hpos, -⟩
  have hm_mem : -(δ i / 2) ∈ Metric.ball (0 : ℝ) (δ i) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hp_mem : δ i / 2 ∈ Metric.ball (0 : ℝ) (δ i) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  refine ⟨hu, hδ, hmemA, hasEigenvalueSignCrossingOn_iff.mpr
    ⟨-(δ i / 2), δ i / 2, fun t ↦ (ev i t : ℂ), hm_mem, hp_mem, by linarith,
      Complex.continuous_ofReal.comp_continuousOn hcont, hspec, ?_, ?_⟩⟩
  · simpa using hneg (-(δ i / 2)) hm_mem (by linarith)
  · simpa using hpos (δ i / 2) hp_mem (by linarith)

/-- Joint ghost and GhostID detection witness on the canonical scalar fold normal form
$\dot{x} = 1 + x^2$: the origin $x_g = 0$ is simultaneously a $1$-dimensional attracting
saddle-node ghost on $\overline{B}(0, 1)$ and detected by `GhostIDDetectsOn` along the exact
integral curve $\gamma(t) = \tan t$ on $J = (-\pi/3, \pi/3)$ across $I = [-\pi/6, \pi/6]$ with
slowness minimum $Q_1(0) = \frac{1}{2}$ at $t_0 = 0$, forward ball exit at $t = \pi/4 > 0$, and
continuous eigenvalue branch $2 \tan t$ crossing from negative ($t_1 = -\pi/6$) to positive
($t_2 = \pi/6$). -/
theorem ghostIDDetectsOn_scalarNormalForm :
    let μ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 (Real.tan t)
    Dynamics.IsAttractingGhost scalarNormalForm 1 μ (Metric.closedBall 0 1) 0 ∧
      GhostIDDetectsOn scalarNormalForm μ (Set.Ioo (-Real.pi / 3) (Real.pi / 3))
        (Set.Icc (-Real.pi / 6) (Real.pi / 6)) γ 0 1 := by
  dsimp only
  let μ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 (Real.tan t)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hμ_pos : 0 < μ 0 := by simp [μ]
  have hIJ : Set.Icc (-Real.pi / 6) (Real.pi / 6) ⊆ Set.Ioo (-Real.pi / 3) (Real.pi / 3) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ_sub : Set.Ioo (-Real.pi / 3) (Real.pi / 3) ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨(scalarNormalForm_ghost_pos hμ_pos one_pos).2, ghostIDDetectsOn_iff.mpr ?_⟩
  refine ⟨hIJ, isPreconnected_Icc, fun t ht ↦ ?_, ?_,
    ⟨0, ⟨by linarith, by linarith⟩, by ext i; fin_cases i; simp, fun t _ ↦ ?_,
      exitsBallAfter_iff.mpr ⟨Real.pi / 4, ⟨by linarith, by linarith⟩, by linarith, ?_⟩⟩, ?_, ?_⟩
  · have ht' := hJ_sub ht
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht'
    have htan_deriv : HasDerivAt Real.tan (1 + Real.tan t ^ 2) t := by
      convert Real.hasDerivAt_tan_of_mem_Ioo ht' using 1
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos.ne'),
        Real.cos_sq_add_sin_sq]
    have hd := (htan_deriv.smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasDerivWithinAt
      (s := Set.Ioo (-Real.pi / 3) (Real.pi / 3))
    change HasDerivWithinAt
      (fun s : ℝ ↦ Real.tan s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) _ _ _ at hd
    rw [show (fun s : ℝ ↦ Real.tan s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = γ from
        by ext s i; fin_cases i; simp [γ],
      show (1 + Real.tan t ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
        scalarNormalForm (γ t) μ from
        by ext i; fin_cases i; simp [γ, μ, scalarNormalForm_apply]] at hd
    exact hd
  · rw [Dynamics.kineticSlowness_pos_iff]
    exact (scalarNormalForm_ghost_pos hμ_pos one_pos).1 0
  · rw [Dynamics.kineticSlowness_apply, Dynamics.kineticSlowness_apply,
      mul_le_mul_iff_right₀ (by norm_num), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [scalarNormalForm_apply, PiLp.zero_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hμ_pos, sq_nonneg (γ t 0), sq_nonneg (γ t 0 ^ 2)]
  · rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.tan_pi_div_four, norm_one]
    exact lt_irrefl 1
  · rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_lt]
    have ht_ioo := hJ_sub (hIJ ht)
    have hlow := Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ht_ioo
      (by linarith [ht.1] : -(Real.pi / 4) < t)
    have hhigh := Real.strictMonoOn_tan ht_ioo ⟨by linarith, by linarith⟩
      (by linarith [ht.2] : t < Real.pi / 4)
    rw [Real.tan_neg, Real.tan_pi_div_four] at hlow
    rw [Real.tan_pi_div_four] at hhigh
    exact ⟨hlow, hhigh⟩
  · have hpos6 : 0 < Real.tan (Real.pi / 6) := by
      rw [← Real.tan_zero]
      exact Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    refine hasEigenvalueSignCrossingOn_iff.mpr
      ⟨-Real.pi / 6, Real.pi / 6, fun t : ℝ ↦ ((2 * Real.tan t : ℝ) : ℂ),
        ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, by linarith,
        Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (Real.continuousOn_tan_Ioo.mono (hIJ.trans hJ_sub))),
        fun t _ ↦ by rw [complexifiedSpectrum_scalarNormalForm]; simp, ?_, ?_⟩
    · simp only [Complex.ofReal_re, neg_div, Real.tan_neg]; linarith
    · simp only [Complex.ofReal_re]; linarith

/-- **Non-Misidentification of Hyperbolic Equilibria and Saddle Crawl-Bys by GhostID.**
Around any hyperbolic singularity $x^*$ of $x \mapsto f(x, \rho)$ ($C^1$), there exists $\delta > 0$
such that inside $B(x^*, \delta)$ no preconnected trajectory segment admits an eigenvalue sign
crossing, and hence `GhostIDDetectsOn` never triggers on trajectory segments inside
$B(x^*, \delta)$. -/
theorem not_ghostIDDetectsOn_near_hyperbolic_equilibrium {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ 1 (fun x ↦ f x ρ))
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Dynamics.IsHyperbolicSingularity (fun x ↦ f x ρ) xStar) :
    ∃ δ > 0,
      (∀ {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)},
        IsPreconnected I → IsIntegralCurveOn γ (fun _ x ↦ f x ρ) I →
        γ '' I ⊆ Metric.ball xStar δ → ¬ HasEigenvalueSignCrossingOn f ρ I γ) ∧
      (∀ {J I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
        {xQmin : EuclideanSpace ℝ (Fin n)} {ε : ℝ},
        γ '' I ⊆ Metric.ball xStar δ → ¬ GhostIDDetectsOn f ρ J I γ xQmin ε) := by
  obtain ⟨δ, hδ, -, -, -, -, hbranch⟩ :=
    eigenvalues_no_sign_change_near_hyperbolic_equilibrium hf hx
  have hnoCross : ∀ {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)},
      IsPreconnected I → IsIntegralCurveOn γ (fun _ x ↦ f x ρ) I →
      γ '' I ⊆ Metric.ball xStar δ → ¬ HasEigenvalueSignCrossingOn f ρ I γ := by
    intro I γ hI hγ hsub hc
    rcases hasEigenvalueSignCrossingOn_iff.mp hc with
      ⟨t₁, t₂, ev, ht₁, ht₂, _, hcont, hspec, hneg, hpos⟩
    exact lt_asymm (((hbranch hI hγ hsub hcont hspec).2 t₁ ht₁ t₂ ht₂).2.mp hneg) hpos
  exact ⟨δ, hδ, hnoCross, fun hsub hd ↦ by
    rcases ghostIDDetectsOn_iff.mp hd with ⟨hIJ, hI, hγ, _, _, _, hcross⟩
    exact hnoCross hI (hγ.mono hIJ) hsub hcross⟩

section
variable {N : ℕ}

/-- Directed ghost transition adjacency relation on `Fin N` induced by consecutive pairs
$(i, j)$ in a list of identified trajectory ghost sequences `seqs : List (List (Fin N))`. -/
def ghostTransitionAdj (seqs : List (List (Fin N))) (i j : Fin N) : Prop :=
  ∃ seq ∈ seqs, ∃ k : ℕ, ∃ hk : k + 1 < seq.length,
    seq[k]'(Nat.lt_of_succ_lt hk) = i ∧ seq[k + 1]'hk = j

/-- Characterization of `ghostTransitionAdj`. -/
@[simp, grind =]
lemma ghostTransitionAdj_iff {seqs : List (List (Fin N))} {i j : Fin N} :
    ghostTransitionAdj seqs i j ↔ ∃ seq ∈ seqs, ∃ k : ℕ, ∃ hk : k + 1 < seq.length,
      seq[k]'(Nat.lt_of_succ_lt hk) = i ∧ seq[k + 1]'hk = j := by rfl

/-- Directed ghost transition graph on `Fin N` induced by consecutive pairs in `seqs`. -/
def ghostTransitionGraph (seqs : List (List (Fin N))) : Digraph (Fin N) where
  Adj := ghostTransitionAdj seqs

/-- Definitional equality for `ghostTransitionGraph`. -/
lemma ghostTransitionGraph_def (seqs : List (List (Fin N))) :
    ghostTransitionGraph seqs = { Adj := ghostTransitionAdj seqs } := by rfl

/-- Adjacency characterization of `ghostTransitionGraph`. -/
@[simp, grind =]
lemma ghostTransitionGraph_adj {seqs : List (List (Fin N))} {i j : Fin N} :
    (ghostTransitionGraph seqs).Adj i j ↔ ghostTransitionAdj seqs i j := by rfl

/-- Predicate that `seqs : List (List (Fin N))` forms a ghost channel from ghost $i$ to distinct
ghost $j$ ($i \neq j$), i.e., a nontrivial directed walk in `ghostTransitionGraph seqs` from $i$
to $j$. -/
def IsGhostChannel (seqs : List (List (Fin N))) (i j : Fin N) : Prop :=
  i ≠ j ∧ Relation.TransGen (ghostTransitionGraph seqs).Adj i j

/-- Definitional characterization of `IsGhostChannel` in terms of `ghostTransitionGraph`. -/
lemma isGhostChannel_def {seqs : List (List (Fin N))} {i j : Fin N} :
    IsGhostChannel seqs i j ↔
      i ≠ j ∧ Relation.TransGen (ghostTransitionGraph seqs).Adj i j := by rfl

/-- Characterization of `IsGhostChannel`. -/
@[simp, grind =]
lemma isGhostChannel_iff {seqs : List (List (Fin N))} {i j : Fin N} :
    IsGhostChannel seqs i j ↔ i ≠ j ∧ Relation.TransGen (ghostTransitionAdj seqs) i j := by rfl

/-- Predicate that `seqs : List (List (Fin N))` forms a ghost cycle at ghost $i$, i.e., a
nontrivial directed walk in `ghostTransitionGraph seqs` from $i$ back to $i$. -/
def IsGhostCycle (seqs : List (List (Fin N))) (i : Fin N) : Prop :=
  Relation.TransGen (ghostTransitionGraph seqs).Adj i i

/-- Definitional characterization of `IsGhostCycle` in terms of `ghostTransitionGraph`. -/
lemma isGhostCycle_def {seqs : List (List (Fin N))} {i : Fin N} :
    IsGhostCycle seqs i ↔ Relation.TransGen (ghostTransitionGraph seqs).Adj i i := by rfl

/-- Characterization of `IsGhostCycle`. -/
@[simp, grind =]
lemma isGhostCycle_iff {seqs : List (List (Fin N))} {i : Fin N} :
    IsGhostCycle seqs i ↔ Relation.TransGen (ghostTransitionAdj seqs) i i := by rfl

end

/-- Adding trajectory ghost sequences monotonically enlarges the directed ghost transition graph
under the spanning-subgraph order on `Digraph (Fin N)`. -/
theorem ghostTransitionGraph_mono {N : ℕ} {seqs₁ seqs₂ : List (List (Fin N))}
    (hsub : seqs₁ ⊆ seqs₂) :
    ghostTransitionGraph seqs₁ ≤ ghostTransitionGraph seqs₂ := by
  intro i j hadj
  rcases ghostTransitionAdj_iff.mp (ghostTransitionGraph_adj.mp hadj) with
    ⟨seq, hmem, k, hk, hi, hj⟩
  exact ghostTransitionGraph_adj.mpr (ghostTransitionAdj_iff.mpr ⟨seq, hsub hmem, k, hk, hi, hj⟩)

/-- Concrete witness on `Fin 2` demonstrating that `ghostTransitionGraph` preserves both strict
one-way directed transitions (inducing a one-way `IsGhostChannel` without reverse adjacency) and
directed self-loops (inducing a single-state `IsGhostCycle`). -/
theorem ghostTransitionGraph_directed_and_selfLoop :
    (ghostTransitionGraph ([(0 : Fin 2), 1] :: [])).Adj 0 1 ∧
    ¬ (ghostTransitionGraph ([(0 : Fin 2), 1] :: [])).Adj 1 0 ∧
    IsGhostChannel [[(0 : Fin 2), 1]] 0 1 ∧
    (ghostTransitionGraph [[(0 : Fin 2), 0]]).Adj 0 0 ∧
    IsGhostCycle [[(0 : Fin 2), 0]] 0 := by
  have h01 : (ghostTransitionGraph [[(0 : Fin 2), 1]]).Adj 0 1 :=
    ghostTransitionGraph_adj.mpr
      (ghostTransitionAdj_iff.mpr ⟨[0, 1], List.mem_singleton_self _, 0, by decide, rfl, rfl⟩)
  have hnot10 : ¬ (ghostTransitionGraph [[(0 : Fin 2), 1]]).Adj 1 0 := by
    intro h
    rcases ghostTransitionAdj_iff.mp (ghostTransitionGraph_adj.mp h) with
      ⟨seq, hmem, k, hk, h1, -⟩
    rcases List.mem_singleton.mp hmem with rfl
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp at h1
  have h00 : (ghostTransitionGraph [[(0 : Fin 2), 0]]).Adj 0 0 :=
    ghostTransitionGraph_adj.mpr
      (ghostTransitionAdj_iff.mpr ⟨[0, 0], List.mem_singleton_self _, 0, by decide, rfl, rfl⟩)
  exact ⟨h01, hnot10, isGhostChannel_def.mpr ⟨by decide, Relation.TransGen.single h01⟩,
    h00, isGhostCycle_def.mpr (Relation.TransGen.single h00)⟩

/-- Composing a ghost channel from $i$ to $j$ with a ghost channel from $j$ to $m$ yields either
a ghost channel from $i$ to $m$ (if $i \neq m$) or a ghost cycle at $i$ (if $i = m$). -/
theorem isGhostChannel_trans_or_cycle {N : ℕ} {seqs : List (List (Fin N))} {i j m : Fin N}
    (hij : IsGhostChannel seqs i j) (hjm : IsGhostChannel seqs j m) :
    IsGhostChannel seqs i m ∨ IsGhostCycle seqs i := by
  have hwalk : Relation.TransGen (ghostTransitionGraph seqs).Adj i m :=
    (isGhostChannel_def.mp hij).2.trans (isGhostChannel_def.mp hjm).2
  rcases eq_or_ne i m with rfl | him
  · exact Or.inr (isGhostCycle_def.mpr hwalk)
  · exact Or.inl (isGhostChannel_def.mpr ⟨him, hwalk⟩)

private lemma transGen_ghostTransitionGraph_of_lt {N : ℕ} (seq : List (Fin N))
    {a b : ℕ} (hab : a < b) (hb : b < seq.length) :
    Relation.TransGen (ghostTransitionGraph [seq]).Adj
      (seq[a]'(Nat.lt_trans hab hb)) (seq[b]'hb) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + 1 + d := ⟨b - (a + 1), by omega⟩
  subst hd
  induction d with
  | zero =>
    exact Relation.TransGen.single (ghostTransitionGraph_adj.mpr
      (ghostTransitionAdj_iff.mpr ⟨seq, List.mem_singleton_self seq, a, hb, rfl, rfl⟩))
  | succ d ih =>
    have hb' : a + 1 + d < seq.length := Nat.lt_of_succ_lt hb
    exact (ih (by omega) hb').tail (ghostTransitionGraph_adj.mpr
      (ghostTransitionAdj_iff.mpr ⟨seq, List.mem_singleton_self seq, a + 1 + d, hb, rfl, rfl⟩))

/-- **Pigeonhole Ghost Cycle Theorem.** Any trajectory ghost sequence `seq : List (Fin N)` of
length strictly greater than $N$ contains at least one ghost cycle. -/
theorem exists_ghostCycle_of_length_gt {N : ℕ} (seq : List (Fin N)) (hN : N < seq.length) :
    ∃ i : Fin N, IsGhostCycle [seq] i := by
  have hnot_nodup : ¬ seq.Nodup := fun hnodup ↦ by
    have hle := hnodup.length_le_card; rw [Fintype.card_fin] at hle; omega
  rw [List.nodup_iff_injective_getElem] at hnot_nodup
  obtain ⟨p, q, heq, hpq⟩ := Function.not_injective_iff.mp hnot_nodup
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hpq_lt | hqp_lt
  · exact ⟨seq[p.1]'p.isLt,
      isGhostCycle_def.mpr (heq ▸ transGen_ghostTransitionGraph_of_lt seq hpq_lt q.isLt)⟩
  · exact ⟨seq[q.1]'q.isLt,
      isGhostCycle_def.mpr (heq.symm ▸ transGen_ghostTransitionGraph_of_lt seq hqp_lt p.isLt)⟩

end GhostIDAndCompositeStructures

end Papers.arxiv_2604_05194
