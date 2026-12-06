module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.CompactOpen

/-!
# History-Shift Operators and Banach-Valued Time-Regularity Spaces

This module formalizes the history-shift operator $a \mapsto a_t$ from $[0, T]$ to $[-T, 0]$
extended constantly by $a(0)$ on $[-T, -t]$, together with the compact-interval Banach-valued
differentiability spaces $C^1([0, T], E)$ and $C^2([0, T], E)$, fundamental theorem of calculus
identities, bounded linear operator transport, and order-reduction maps from Lukas Pflug, Michael
Stingl, and Max Zetzmann, *On the Convergence of the Mesh-Free Discretization of a Non-Linear
Bond-Based Peridynamic Model with a Bond-Breakage Criterion* (`arXiv:2610.13355`), verified under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.13355».historyShift`: the history segment $a_t \in C([-T, 0], E)$ of
  $a \in C([0, T], E)$ at $t \in [0, T]$, together with norm, prefix, continuity, and bounded
  linear composition identities.
- `Papers.«arxiv-2610.13355».C1Space`, `Papers.«arxiv-2610.13355».C2Space`: Banach-valued
  $C^1([0, T], E)$ and $C^2([0, T], E)$ function spaces, interval zero-extension APIs
  (`extend_subtype_apply`, `extend_Icc_of_mem`), fundamental theorem of calculus
  (`C1Space.ftc`, `C1Space.ofIntegral`), product isometry (`C1Space.prodEquiv`), and order
  reduction (`C2Space.toReduced`).
- `Papers.«arxiv-2610.13355».ContinuousLinearMap.mapC1`,
  `Papers.«arxiv-2610.13355».ContinuousLinearMap.mapC1_derivMap`,
  `Papers.«arxiv-2610.13355».ContinuousLinearMap.mapC1_ftc`: bounded linear operator transport on
  $C^1([0, T], E)$.

## Source correspondence

- History shift $a_t$ and second-order evolution space $C^2([0, T], E)$: Section 2
  (`cnt/contmod.tex`, lines 58–75).
- Transport Lemma (`\label{lemm:transport}`, `\label{eqn:transp2}`): Section 3
  (`cnt/semidiscr.tex`, lines 461–473).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_13355

/-! ### 1. History shift operator -/

/-- Clamped shifted time $(t, s) \mapsto \max(0, s + t) \in [0, T]$ for $t \in [0, T]$ and
$s \in [-T, 0]$. -/
def historyShiftTime {T : ℝ} (t : Set.Icc (0 : ℝ) T)
    (s : Set.Icc (-T) (0 : ℝ)) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (s.1 + t.1), le_max_left _ _,
    max_le (t.2.1.trans t.2.2) (by linarith [s.2.2, t.2.2])⟩

/-- Joint continuity of `historyShiftTime` on $[0, T] \times [-T, 0]$. -/
theorem continuous_historyShiftTime_uncurry {T : ℝ} :
    Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (-T) (0 : ℝ) =>
      historyShiftTime p.1 p.2) :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_snd.subtype_val.add continuous_fst.subtype_val)) _

/-- History-shift operator $a \mapsto a_t$ sending $a \in C([0, T], E)$ and $t \in [0, T]$ to
$a_t \in C([-T, 0], E)$, equal to $a(0)$ on $[-T, -t]$ and $a(s + t)$ on $[-t, 0]$. -/
def historyShift {T : ℝ} {E : Type*} [TopologicalSpace E]
    (a : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) : C(Set.Icc (-T) (0 : ℝ), E) where
  toFun s := a (historyShiftTime t s)
  continuous_toFun := a.continuous.comp
    (continuous_historyShiftTime_uncurry.comp (Continuous.prodMk_right t))

/-- Evaluation of `historyShift a t` in the clamped regime $s \le -t$. -/
theorem historyShift_apply_of_le {T : ℝ} {E : Type*} [TopologicalSpace E]
    (a : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) {s : Set.Icc (-T) (0 : ℝ)}
    (hs : s.1 ≤ -t.1) :
    historyShift a t s = a ⟨0, le_rfl, t.2.1.trans t.2.2⟩ := by
  change a (historyShiftTime t s) = _
  congr 1
  apply Subtype.ext
  exact max_eq_left (by linarith)

/-- Evaluation of `historyShift a t` in the active history regime $-t \le s$. -/
theorem historyShift_apply_of_ge {T : ℝ} {E : Type*} [TopologicalSpace E]
    (a : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) {s : Set.Icc (-T) (0 : ℝ)}
    (hs : -t.1 ≤ s.1) :
    historyShift a t s =
      a ⟨s.1 + t.1, by linarith, by linarith [s.2.2, t.2.2]⟩ := by
  change a (historyShiftTime t s) = _
  congr 1
  apply Subtype.ext
  exact max_eq_right (by linarith)

/-- Evaluating the shifted history $a_t$ at $s = 0$ recovers $a(t)$. -/
@[simp]
theorem historyShift_apply_zero {T : ℝ} {E : Type*} [TopologicalSpace E]
    (a : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    historyShift a t ⟨0, neg_nonpos.mpr (t.2.1.trans t.2.2), le_rfl⟩ = a t := by
  change a (historyShiftTime t _) = a t
  congr 1
  apply Subtype.ext
  change max 0 (0 + t.1) = t.1
  rw [zero_add]
  exact max_eq_right t.2.1

/-- The history shift of the zero map is identically zero. -/
@[simp]
theorem historyShift_zero_map {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (t : Set.Icc (0 : ℝ) T) :
    historyShift (0 : C(Set.Icc (0 : ℝ) T, E)) t = 0 := by
  ext s
  rfl

/-- Linearity of `historyShift` with respect to subtraction. -/
theorem historyShift_sub {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (a b : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    historyShift (a - b) t = historyShift a t - historyShift b t := by
  ext s
  rfl

/-- Prefix norm bound: if $\|a(\tau)\| \le C$ for all $\tau \in [0, t]$, then
$\|a_t\|_{C([-T, 0], E)} \le C$. -/
theorem norm_historyShift_le_of_prefix {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (a : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ τ : Set.Icc (0 : ℝ) T, τ.1 ≤ t.1 → ‖a τ‖ ≤ C) :
    ‖historyShift a t‖ ≤ C := by
  rw [ContinuousMap.norm_le _ hC]
  intro s
  exact h (historyShiftTime t s) (max_le t.2.1 (by linarith [s.2.2]))

/-- Converse prefix bound: for $\tau \le t$, $\|a(\tau)\| \le \|a_t\|_{C([-T, 0], E)}$. -/
theorem norm_le_norm_historyShift_of_le {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (a : C(Set.Icc (0 : ℝ) T, E)) {τ t : Set.Icc (0 : ℝ) T} (hτ : τ.1 ≤ t.1) :
    ‖a τ‖ ≤ ‖historyShift a t‖ := by
  let s : Set.Icc (-T) (0 : ℝ) := ⟨τ.1 - t.1, by linarith [τ.2.1, t.2.2], by linarith⟩
  have hs : historyShift a t s = a τ := by
    rw [historyShift_apply_of_ge a t (s := s) (by linarith [τ.2.1])]
    congr 1
    exact Subtype.ext (sub_add_cancel τ.1 t.1)
  rw [← hs]
  exact ContinuousMap.norm_coe_le_norm (historyShift a t) s

/-- Contractivity of `historyShift` in supremum norm. -/
theorem norm_historyShift_le {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (a : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    ‖historyShift a t‖ ≤ ‖a‖ :=
  norm_historyShift_le_of_prefix a t (norm_nonneg a)
    (fun τ _ => ContinuousMap.norm_coe_le_norm a τ)

/-- Non-expansiveness of `historyShift` on differences. -/
theorem norm_historyShift_sub_le {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (a b : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    ‖historyShift a t - historyShift b t‖ ≤ ‖a - b‖ := by
  rw [← historyShift_sub]
  exact norm_historyShift_le (a - b) t

/-- Continuity of the trajectory $t \mapsto a_t$ into $C([-T, 0], E)$. -/
theorem continuous_historyShift {T : ℝ} {E : Type*} [TopologicalSpace E]
    (a : C(Set.Icc (0 : ℝ) T, E)) :
    Continuous (historyShift a) :=
  ContinuousMap.continuous_of_continuous_uncurry (historyShift a)
    (a.continuous.comp continuous_historyShiftTime_uncurry)

/-- Post-composition with a continuous linear map commutes with `historyShift`. -/
theorem ContinuousLinearMap.comp_historyShift {T : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (a : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    (⟨L, L.continuous⟩ : C(E, F)).comp (historyShift a t) =
      historyShift ((⟨L, L.continuous⟩ : C(E, F)).comp a) t := by
  ext s
  rfl

/-! ### 2. Time-regularity spaces $C^1([0, T], E)$ and $C^2([0, T], E)$ -/

/-- Clamping map from $\mathbb{R}$ onto $[0, T]$ when $0 \le T$. -/
def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min T s), le_max_left _ _, max_le hT (min_le_left _ _)⟩

/-- Continuity of the interval clamping map `clampIcc`. -/
theorem continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- Clamping fixes every point already in $[0, T]$. -/
theorem clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    clampIcc hT s = ⟨s, hs⟩ := by
  apply Subtype.ext
  simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

/-- Evaluating the zero-extension of $f : [0, T] \to E$ at $t \in [0, T]$ recovers $f(t)$. -/
theorem extend_subtype_apply {T : ℝ} {E : Type*} [Zero E]
    (f : Set.Icc (0 : ℝ) T → E) (t : Set.Icc (0 : ℝ) T) :
    Function.extend Subtype.val f 0 t.1 = f t :=
  Subtype.val_injective.extend_apply f 0 t

/-- Evaluating the zero-extension of $f : [0, T] \to E$ at $s \in [0, T]$ recovers
$f(\langle s, hs\rangle)$. -/
theorem extend_Icc_of_mem {T : ℝ} {E : Type*} [Zero E]
    (f : Set.Icc (0 : ℝ) T → E) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Function.extend Subtype.val f 0 s = f ⟨s, hs⟩ :=
  Subtype.val_injective.extend_apply f 0 ⟨s, hs⟩

/-- Continuity on $[0, T]$ of the zero-extension of $g \in C([0, T], E)$. -/
theorem continuousOn_extend_Icc {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (g : C(Set.Icc (0 : ℝ) T, E)) :
    ContinuousOn (Function.extend Subtype.val g 0) (Set.Icc (0 : ℝ) T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Set.Icc (0 : ℝ) T).domRestrict (Function.extend Subtype.val g 0) = g :=
    funext fun x => Subtype.val_injective.extend_apply g 0 x
  rw [h]
  exact g.continuous

/-- Interval integrability between any two points of $[0, T]$ for the zero-extension of
$g \in C([0, T], E)$. -/
theorem intervalIntegrable_extend_Icc {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (g : C(Set.Icc (0 : ℝ) T, E)) (t₁ t₂ : Set.Icc (0 : ℝ) T) :
    IntervalIntegrable (Function.extend Subtype.val g 0) MeasureTheory.volume t₁.1 t₂.1 :=
  ((continuousOn_extend_Icc g).mono (Set.uIcc_subset_Icc t₁.2 t₂.2)).intervalIntegrable

private theorem extend_zero_eq {T : ℝ} {E : Type*} [Zero E] :
    Function.extend (Subtype.val : Set.Icc (0 : ℝ) T → ℝ) (0 : Set.Icc (0 : ℝ) T → E) 0 = 0 := by
  ext s
  classical
  by_cases hs : ∃ t : Set.Icc (0 : ℝ) T, t.1 = s
  · rcases hs with ⟨t, rfl⟩
    exact extend_subtype_apply 0 t
  · exact Function.extend_apply' _ _ _ hs

private theorem extend_add_eq {T : ℝ} {E : Type*} [AddZeroClass E]
    (f g : Set.Icc (0 : ℝ) T → E) :
    Function.extend Subtype.val (f + g) 0 =
      Function.extend Subtype.val f 0 + Function.extend Subtype.val g 0 := by
  ext s
  classical
  by_cases hs : ∃ t : Set.Icc (0 : ℝ) T, t.1 = s
  · rcases hs with ⟨t, rfl⟩
    simp
  · simp [Function.extend_apply' _ _ _ hs]

private theorem extend_neg_eq {T : ℝ} {E : Type*} [SubtractionMonoid E]
    (f : Set.Icc (0 : ℝ) T → E) :
    Function.extend Subtype.val (-f) 0 = -Function.extend Subtype.val f 0 := by
  ext s
  classical
  by_cases hs : ∃ t : Set.Icc (0 : ℝ) T, t.1 = s
  · rcases hs with ⟨t, rfl⟩
    simp
  · simp [Function.extend_apply' _ _ _ hs]

private theorem extend_smul_eq {T : ℝ} {E : Type*} [Zero E] [SMulZeroClass ℝ E]
    (c : ℝ) (f : Set.Icc (0 : ℝ) T → E) :
    Function.extend Subtype.val (c • f) 0 = c • Function.extend Subtype.val f 0 := by
  ext s
  classical
  by_cases hs : ∃ t : Set.Icc (0 : ℝ) T, t.1 = s
  · rcases hs with ⟨t, rfl⟩
    simp
  · simp [Function.extend_apply' _ _ _ hs]

private theorem extend_comp_map_zero {T : ℝ} {E F : Type*} [Zero E] [Zero F]
    (L : E → F) (hL0 : L 0 = 0) (f : Set.Icc (0 : ℝ) T → E) :
    Function.extend Subtype.val (fun t => L (f t)) 0 =
      fun s => L (Function.extend Subtype.val f 0 s) := by
  ext s
  classical
  by_cases hs : ∃ t : Set.Icc (0 : ℝ) T, t.1 = s
  · rcases hs with ⟨t, rfl⟩
    simp
  · simp [Function.extend_apply' _ _ _ hs, hL0]

private theorem extend_prod_eq {T : ℝ} {E F : Type*} [Zero E] [Zero F]
    (f : Set.Icc (0 : ℝ) T → E) (g : Set.Icc (0 : ℝ) T → F) :
    Function.extend Subtype.val (fun t => (f t, g t)) 0 =
      fun s => (Function.extend Subtype.val f 0 s, Function.extend Subtype.val g 0 s) := by
  ext s <;>
  · classical
    by_cases hs : ∃ t : Set.Icc (0 : ℝ) T, t.1 = s
    · rcases hs with ⟨t, rfl⟩
      simp
    · simp [Function.extend_apply' _ _ _ hs]

/-- Space $C^1([0, T], E)$ of continuously differentiable functions on $[0, T]$ with values in a
real normed space $E$, equipped with its continuous derivative within $[0, T]$. -/
structure C1Space (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying continuous trajectory in $C([0, T], E)$. -/
  toContinuousMap : C(Set.Icc (0 : ℝ) T, E)
  /-- Continuous first time derivative in $C([0, T], E)$. -/
  derivMap : C(Set.Icc (0 : ℝ) T, E)
  /-- Differentiability within $[0, T]$ of the zero-extended trajectory with derivative
  `derivMap`. -/
  hasDerivWithinAt_Icc : ∀ t : Set.Icc (0 : ℝ) T,
    HasDerivWithinAt (Function.extend Subtype.val toContinuousMap 0) (derivMap t)
      (Set.Icc (0 : ℝ) T) t.1

namespace C1Space

section Normed

variable {T : ℝ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise evaluation coercion on `C1Space T E`. -/
instance instCoeFun : CoeFun (C1Space T E) (fun _ => Set.Icc (0 : ℝ) T → E) where
  coe u := u.toContinuousMap

/-- Extensionality for `C1Space T E` via values and derivatives. -/
@[ext]
theorem ext {u v : C1Space T E} (hu : ∀ t, u t = v t)
    (hd : ∀ t, u.derivMap t = v.derivMap t) : u = v := by
  cases u; cases v
  congr
  · exact ContinuousMap.ext hu
  · exact ContinuousMap.ext hd

/-- On a non-degenerate interval ($0 < T$), equality of values determines equality in `C1Space`. -/
theorem ext_of_pos (hT : 0 < T) {u v : C1Space T E} (h : ∀ t, u t = v t) : u = v := by
  have hmap : u.toContinuousMap = v.toContinuousMap := ContinuousMap.ext h
  refine ext h (fun t => ?_)
  have hv : HasDerivWithinAt (Function.extend Subtype.val u.toContinuousMap 0) (v.derivMap t)
      (Set.Icc (0 : ℝ) T) t.1 := hmap ▸ v.hasDerivWithinAt_Icc t
  exact (uniqueDiffOn_Icc hT t.1 t.2).eq_deriv _ (u.hasDerivWithinAt_Icc t) hv

/-- Zero element of `C1Space T E`. -/
instance instZero : Zero (C1Space T E) where
  zero :=
    { toContinuousMap := 0
      derivMap := 0
      hasDerivWithinAt_Icc := fun t => by
        change HasDerivWithinAt (Function.extend Subtype.val (0 : Set.Icc (0 : ℝ) T → E) 0) 0 _ _
        rw [extend_zero_eq]
        exact hasDerivWithinAt_const t.1 (Set.Icc (0 : ℝ) T) 0 }

/-- Addition on `C1Space T E`. -/
instance instAdd : Add (C1Space T E) where
  add u v :=
    { toContinuousMap := u.toContinuousMap + v.toContinuousMap
      derivMap := u.derivMap + v.derivMap
      hasDerivWithinAt_Icc := fun t => by
        change HasDerivWithinAt
          (Function.extend Subtype.val (⇑u.toContinuousMap + ⇑v.toContinuousMap) 0) _ _ _
        rw [extend_add_eq]
        exact (u.hasDerivWithinAt_Icc t).add (v.hasDerivWithinAt_Icc t) }

/-- Negation on `C1Space T E`. -/
instance instNeg : Neg (C1Space T E) where
  neg u :=
    { toContinuousMap := -u.toContinuousMap
      derivMap := -u.derivMap
      hasDerivWithinAt_Icc := fun t => by
        change HasDerivWithinAt (Function.extend Subtype.val (-⇑u.toContinuousMap) 0) _ _ _
        rw [extend_neg_eq]
        exact (u.hasDerivWithinAt_Icc t).neg }

private theorem extend_sub_eq {T : ℝ} {E : Type*} [SubtractionMonoid E]
    (f g : Set.Icc (0 : ℝ) T → E) :
    Function.extend Subtype.val (f - g) 0 =
      Function.extend Subtype.val f 0 - Function.extend Subtype.val g 0 := by
  ext s
  classical
  by_cases hs : ∃ t : Set.Icc (0 : ℝ) T, t.1 = s
  · rcases hs with ⟨t, rfl⟩
    simp
  · simp [Function.extend_apply' _ _ _ hs]

/-- Subtraction on `C1Space T E`. -/
instance instSub : Sub (C1Space T E) where
  sub u v :=
    { toContinuousMap := u.toContinuousMap - v.toContinuousMap
      derivMap := u.derivMap - v.derivMap
      hasDerivWithinAt_Icc := fun t => by
        change HasDerivWithinAt
          (Function.extend Subtype.val (⇑u.toContinuousMap - ⇑v.toContinuousMap) 0) _ _ _
        rw [extend_sub_eq]
        exact (u.hasDerivWithinAt_Icc t).sub (v.hasDerivWithinAt_Icc t) }

/-- Scalar multiplication by $\mathbb{R}$ on `C1Space T E`. -/
instance instSMulReal : SMul ℝ (C1Space T E) where
  smul c u :=
    { toContinuousMap := c • u.toContinuousMap
      derivMap := c • u.derivMap
      hasDerivWithinAt_Icc := fun t => by
        change HasDerivWithinAt (Function.extend Subtype.val (c • ⇑u.toContinuousMap) 0) _ _ _
        rw [extend_smul_eq]
        exact (u.hasDerivWithinAt_Icc t).const_smul c }

/-- Pointwise evaluation of zero in `C1Space T E`. -/
theorem zero_apply (t : Set.Icc (0 : ℝ) T) : (0 : C1Space T E) t = 0 := by rfl

/-- Pointwise evaluation of addition in `C1Space T E`. -/
theorem add_apply (u v : C1Space T E) (t : Set.Icc (0 : ℝ) T) :
    (u + v) t = u t + v t := by rfl

/-- Pointwise evaluation of negation in `C1Space T E`. -/
theorem neg_apply (u : C1Space T E) (t : Set.Icc (0 : ℝ) T) :
    (-u) t = -u t := by rfl

/-- Pointwise evaluation of subtraction in `C1Space T E`. -/
theorem sub_apply (u v : C1Space T E) (t : Set.Icc (0 : ℝ) T) :
    (u - v) t = u t - v t := by rfl

/-- Pointwise evaluation of scalar multiplication in `C1Space T E`. -/
theorem smul_apply (c : ℝ) (u : C1Space T E) (t : Set.Icc (0 : ℝ) T) :
    (c • u) t = c • u t := by rfl

/-- Derivative map of zero in `C1Space T E`. -/
@[simp] theorem derivMap_zero : (0 : C1Space T E).derivMap = 0 := by rfl

/-- Derivative map of a sum in `C1Space T E`. -/
@[simp] theorem derivMap_add (u v : C1Space T E) :
    (u + v).derivMap = u.derivMap + v.derivMap := by rfl

/-- Derivative map of a negation in `C1Space T E`. -/
@[simp] theorem derivMap_neg (u : C1Space T E) :
    (-u).derivMap = -u.derivMap := by rfl

/-- Derivative map of a difference in `C1Space T E`. -/
@[simp] theorem derivMap_sub (u v : C1Space T E) :
    (u - v).derivMap = u.derivMap - v.derivMap := by rfl

/-- Derivative map of a scalar multiple in `C1Space T E`. -/
@[simp] theorem derivMap_smul (c : ℝ) (u : C1Space T E) :
    (c • u).derivMap = c • u.derivMap := by rfl

/-- Underlying continuous map of zero in `C1Space T E`. -/
@[simp] theorem toContinuousMap_zero : (0 : C1Space T E).toContinuousMap = 0 := by rfl

/-- Underlying continuous map of a sum in `C1Space T E`. -/
@[simp] theorem toContinuousMap_add (u v : C1Space T E) :
    (u + v).toContinuousMap = u.toContinuousMap + v.toContinuousMap := by rfl

/-- Underlying continuous map of a negation in `C1Space T E`. -/
@[simp] theorem toContinuousMap_neg (u : C1Space T E) :
    (-u).toContinuousMap = -u.toContinuousMap := by rfl

/-- Underlying continuous map of a difference in `C1Space T E`. -/
@[simp] theorem toContinuousMap_sub (u v : C1Space T E) :
    (u - v).toContinuousMap = u.toContinuousMap - v.toContinuousMap := by rfl

/-- Underlying continuous map of a scalar multiple in `C1Space T E`. -/
@[simp] theorem toContinuousMap_smul (c : ℝ) (u : C1Space T E) :
    (c • u).toContinuousMap = c • u.toContinuousMap := by rfl

/-- Additive commutative group structure on `C1Space T E`. -/
instance instAddCommGroup : AddCommGroup (C1Space T E) where
  add_assoc u v w := by ext t <;> exact add_assoc _ _ _
  zero_add u := by ext t <;> exact zero_add _
  add_zero u := by ext t <;> exact add_zero _
  neg_add_cancel u := by ext t <;> exact neg_add_cancel _
  add_comm u v := by ext t <;> exact add_comm _ _
  sub_eq_add_neg u v := by ext t <;> exact sub_eq_add_neg _ _
  nsmul n u := (n : ℝ) • u
  nsmul_zero u := by
    ext t
    · change ((0 : ℕ) : ℝ) • u t = 0; rw [Nat.cast_zero, zero_smul]
    · change ((0 : ℕ) : ℝ) • u.derivMap t = 0; rw [Nat.cast_zero, zero_smul]
  nsmul_succ n u := by
    ext t
    · change ((n + 1 : ℕ) : ℝ) • u t = (n : ℝ) • u t + u t; rw [Nat.cast_succ, add_smul, one_smul]
    · change ((n + 1 : ℕ) : ℝ) • u.derivMap t = (n : ℝ) • u.derivMap t + u.derivMap t
      rw [Nat.cast_succ, add_smul, one_smul]
  zsmul z u := (z : ℝ) • u
  zsmul_zero' u := by
    ext t
    · change ((0 : ℤ) : ℝ) • u t = 0; rw [Int.cast_zero, zero_smul]
    · change ((0 : ℤ) : ℝ) • u.derivMap t = 0; rw [Int.cast_zero, zero_smul]
  zsmul_succ' n u := by
    ext t
    · change ((Int.ofNat (n + 1) : ℤ) : ℝ) • u t = ((Int.ofNat n : ℤ) : ℝ) • u t + u t
      simp [add_smul]
    · change ((Int.ofNat (n + 1) : ℤ) : ℝ) • u.derivMap t =
        ((Int.ofNat n : ℤ) : ℝ) • u.derivMap t + u.derivMap t
      simp [add_smul]
  zsmul_neg' n u := by
    have hc : (Int.negSucc n : ℝ) = -(((Int.ofNat (n + 1) : ℤ) : ℝ)) := by simp [Int.negSucc_eq]
    ext t
    · change (Int.negSucc n : ℝ) • u t = -(((Int.ofNat (n + 1) : ℤ) : ℝ) • u t); rw [hc, neg_smul]
    · change (Int.negSucc n : ℝ) • u.derivMap t = -(((Int.ofNat (n + 1) : ℤ) : ℝ) • u.derivMap t)
      rw [hc, neg_smul]

/-- Norm $\|u\|_{C^1} = \max(\|u\|_{C^0}, \|\dot u\|_{C^0})$ on `C1Space T E`. -/
noncomputable instance instNorm : Norm (C1Space T E) where
  norm u := max ‖u.toContinuousMap‖ ‖u.derivMap‖

/-- Explicit formula for the $C^1([0, T], E)$ norm. -/
theorem norm_def (u : C1Space T E) : ‖u‖ = max ‖u.toContinuousMap‖ ‖u.derivMap‖ := by
  rfl

/-- Normed additive group structure on `C1Space T E` with norm
$\|u\|_{C^1} = \max(\|u\|_{C^0}, \|\dot u\|_{C^0})$. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (C1Space T E) where
  dist u v := dist (u.toContinuousMap, u.derivMap) (v.toContinuousMap, v.derivMap)
  dist_self u := dist_self (u.toContinuousMap, u.derivMap)
  dist_comm u v := dist_comm (u.toContinuousMap, u.derivMap) (v.toContinuousMap, v.derivMap)
  dist_triangle u v w :=
    dist_triangle (u.toContinuousMap, u.derivMap) (v.toContinuousMap, v.derivMap)
      (w.toContinuousMap, w.derivMap)
  eq_of_dist_eq_zero {u v} h := by
    have hp := eq_of_dist_eq_zero h
    exact ext (fun t => congrArg (fun p => p.1 t) hp) (fun t => congrArg (fun p => p.2 t) hp)
  dist_eq u v :=
    SeminormedAddGroup.dist_eq (u.toContinuousMap, u.derivMap) (v.toContinuousMap, v.derivMap)

/-- Real normed space structure on `C1Space T E`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (C1Space T E) where
  one_smul u := by ext t <;> exact one_smul ℝ _
  mul_smul a b u := by ext t <;> exact mul_smul a b _
  smul_zero a := by ext t <;> exact smul_zero a
  smul_add a u v := by ext t <;> exact smul_add a _ _
  add_smul a b u := by ext t <;> exact add_smul a b _
  zero_smul u := by ext t <;> exact zero_smul ℝ _
  norm_smul_le c u := norm_smul_le c (u.toContinuousMap, u.derivMap)

/-- Fundamental theorem of calculus for $u \in C^1([0, T], E)$ on $0 < T$. -/
theorem ftc (hT : 0 < T) [CompleteSpace E] (u : C1Space T E) (t : Set.Icc (0 : ℝ) T) :
    u t - u ⟨0, le_rfl, hT.le⟩ =
      ∫ s in (0 : ℝ)..t.1, Function.extend Subtype.val u.derivMap 0 s := by
  let f := Function.extend Subtype.val u.toContinuousMap 0
  let f' := Function.extend Subtype.val u.derivMap 0
  have hf_cont : ContinuousOn f (Set.Icc 0 t.1) :=
    (continuousOn_extend_Icc u.toContinuousMap).mono (fun _ hs => ⟨hs.1, hs.2.trans t.2.2⟩)
  have hf'_cont : ContinuousOn f' (Set.Icc 0 t.1) :=
    (continuousOn_extend_Icc u.derivMap).mono (fun _ hs => ⟨hs.1, hs.2.trans t.2.2⟩)
  have hderiv : ∀ s ∈ Set.Ioo 0 t.1, HasDerivWithinAt f (f' s) (Set.Ioi s) s := by
    intro s hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    have hd := (u.hasDerivWithinAt_Icc ⟨s, hsT⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2))
    simpa [f', extend_subtype_apply u.derivMap ⟨s, hsT⟩] using hd.hasDerivWithinAt
  have hint : IntervalIntegrable f' MeasureTheory.volume 0 t.1 :=
    intervalIntegrable_extend_Icc u.derivMap ⟨0, le_rfl, hT.le⟩ t
  have h_eq :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1 hf_cont hderiv hint
  have h0 : f 0 = u ⟨0, le_rfl, hT.le⟩ :=
    extend_subtype_apply u.toContinuousMap ⟨0, le_rfl, hT.le⟩
  have ht : f t.1 = u t := extend_subtype_apply u.toContinuousMap t
  rw [← h0, ← ht, h_eq]

/-- Increment bound $\|u(t) - u(t')\| \le M |t - t'|$ from a uniform derivative bound on
$[0, T]$. -/
theorem norm_sub_le_of_derivMap_le (hT : 0 < T) [CompleteSpace E] (u : C1Space T E) {M : ℝ}
    (hM : ∀ s : Set.Icc (0 : ℝ) T, ‖u.derivMap s‖ ≤ M) (t t' : Set.Icc (0 : ℝ) T) :
    ‖u t - u t'‖ ≤ M * |t.1 - t'.1| := by
  let f' := Function.extend Subtype.val u.derivMap 0
  have hint1 : IntervalIntegrable f' MeasureTheory.volume 0 t'.1 :=
    intervalIntegrable_extend_Icc u.derivMap ⟨0, le_rfl, hT.le⟩ t'
  have hint2 : IntervalIntegrable f' MeasureTheory.volume t'.1 t.1 :=
    intervalIntegrable_extend_Icc u.derivMap t' t
  have hsub : u t - u t' = ∫ s in t'.1..t.1, f' s := by
    have h1 := ftc hT u t
    have h2 := ftc hT u t'
    have hadj := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    calc u t - u t' = (u t - u ⟨0, le_rfl, hT.le⟩) - (u t' - u ⟨0, le_rfl, hT.le⟩) := by abel
      _ = (∫ s in (0 : ℝ)..t.1, f' s) - ∫ s in (0 : ℝ)..t'.1, f' s := by rw [h1, h2]
      _ = ∫ s in t'.1..t.1, f' s := by rw [hadj]; abel
  rw [hsub]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
  have hsIcc : s ∈ Set.Icc (0 : ℝ) T :=
    Set.uIcc_subset_Icc t'.2 t.2 (Set.uIoc_subset_uIcc hs)
  simpa [f', extend_subtype_apply u.derivMap ⟨s, hsIcc⟩] using hM ⟨s, hsIcc⟩

/-- Constructs an element of $C^1([0, T], E)$ as $t \mapsto u_0 + \int_0^t g(s)\,\mathrm{d}s$. -/
noncomputable def ofIntegral (hT : 0 ≤ T) [CompleteSpace E] (u₀ : E)
    (g : C(Set.Icc (0 : ℝ) T, E)) : C1Space T E :=
  let gClamp : ℝ → E := fun s => g (clampIcc hT s)
  have hg_cont : Continuous gClamp := g.continuous.comp (continuous_clampIcc hT)
  let F : ℝ → E := fun x => u₀ + ∫ s in (0 : ℝ)..x, gClamp s
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (gClamp x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
      hg_cont.continuousAt).const_add u₀
  have hF_cont : Continuous F :=
    Differentiable.continuous (fun x => (hF_deriv x).differentiableAt)
  { toContinuousMap := ⟨fun t => F t.1, hF_cont.comp continuous_subtype_val⟩
    derivMap := g
    hasDerivWithinAt_Icc := fun t => by
      have hd : HasDerivWithinAt F (g t) (Set.Icc (0 : ℝ) T) t.1 := by
        simpa [gClamp, clampIcc_of_mem hT t.2] using (hF_deriv t.1).hasDerivWithinAt
      exact hd.congr (fun s hs => extend_subtype_apply _ ⟨s, hs⟩)
        (extend_subtype_apply _ t) }

/-- Pointwise evaluation of `C1Space.ofIntegral` as a Bochner interval integral. -/
@[simp]
theorem ofIntegral_apply (hT : 0 ≤ T) [CompleteSpace E] (u₀ : E)
    (g : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    ofIntegral hT u₀ g t = u₀ + ∫ s in (0 : ℝ)..t.1, Function.extend Subtype.val g 0 s := by
  change u₀ + ∫ s in (0 : ℝ)..t.1, g (clampIcc hT s) = _
  congr 1
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [Set.uIcc_of_le t.2.1] at hs
  have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
  rw [clampIcc_of_mem hT hsT, extend_subtype_apply g ⟨s, hsT⟩]

/-- Derivative map of `C1Space.ofIntegral`. -/
@[simp]
theorem ofIntegral_derivMap (hT : 0 ≤ T) [CompleteSpace E] (u₀ : E)
    (g : C(Set.Icc (0 : ℝ) T, E)) :
    (ofIntegral hT u₀ g).derivMap = g := by
  rfl

/-- Isometric identification between $C^1([0, T], E \times F)$ and
$C^1([0, T], E) \times C^1([0, T], F)$. -/
noncomputable def prodEquiv (T : ℝ) : C1Space T (E × F) ≃ₗᵢ[ℝ] C1Space T E × C1Space T F where
  toFun U :=
    ( { toContinuousMap := ContinuousMap.fst.comp U.toContinuousMap
        derivMap := ContinuousMap.fst.comp U.derivMap
        hasDerivWithinAt_Icc := fun t => by
          change HasDerivWithinAt
            (Function.extend Subtype.val (fun s => (U s).1) 0) (U.derivMap t).1 _ _
          rw [extend_comp_map_zero Prod.fst rfl]
          exact (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t.1
            (U.hasDerivWithinAt_Icc t) },
      { toContinuousMap := ContinuousMap.snd.comp U.toContinuousMap
        derivMap := ContinuousMap.snd.comp U.derivMap
        hasDerivWithinAt_Icc := fun t => by
          change HasDerivWithinAt
            (Function.extend Subtype.val (fun s => (U s).2) 0) (U.derivMap t).2 _ _
          rw [extend_comp_map_zero Prod.snd rfl]
          exact (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t.1
            (U.hasDerivWithinAt_Icc t) } )
  invFun p :=
    { toContinuousMap := p.1.toContinuousMap.prodMk p.2.toContinuousMap
      derivMap := p.1.derivMap.prodMk p.2.derivMap
      hasDerivWithinAt_Icc := fun t => by
        change HasDerivWithinAt
          (Function.extend Subtype.val (fun s => (p.1 s, p.2 s)) 0) _ _ _
        rw [extend_prod_eq]
        exact (p.1.hasDerivWithinAt_Icc t).prodMk (p.2.hasDerivWithinAt_Icc t) }
  map_add' _ _ := by ext t <;> rfl
  map_smul' _ _ := by ext t <;> rfl
  left_inv U := by ext t <;> rfl
  right_inv p := by ext t <;> rfl
  norm_map' U := by
    have hnorm : ∀ (H : C(Set.Icc (0 : ℝ) T, E × F)),
        ‖H‖ = max ‖ContinuousMap.fst.comp H‖ ‖ContinuousMap.snd.comp H‖ := by
      intro H
      apply le_antisymm
      · rw [ContinuousMap.norm_le _ (by positivity)]
        intro t
        exact max_le_max
          (ContinuousMap.norm_coe_le_norm (ContinuousMap.fst.comp H) t)
          (ContinuousMap.norm_coe_le_norm (ContinuousMap.snd.comp H) t)
      · refine max_le ?_ ?_ <;> rw [ContinuousMap.norm_le _ (norm_nonneg H)] <;> intro t
        · exact (le_max_left ‖(H t).1‖ ‖(H t).2‖).trans (ContinuousMap.norm_coe_le_norm H t)
        · exact (le_max_right ‖(H t).1‖ ‖(H t).2‖).trans (ContinuousMap.norm_coe_le_norm H t)
    change max (max ‖ContinuousMap.fst.comp U.toContinuousMap‖
        ‖ContinuousMap.fst.comp U.derivMap‖)
      (max ‖ContinuousMap.snd.comp U.toContinuousMap‖
        ‖ContinuousMap.snd.comp U.derivMap‖) =
      max ‖U.toContinuousMap‖ ‖U.derivMap‖
    rw [hnorm U.toContinuousMap, hnorm U.derivMap, max_max_max_comm]

end Normed

end C1Space

/-- The $C^1([0, T], E)$ norm equals the $C^0([0, T], E \times E)$ norm of $(u, \dot u)$. -/
theorem norm_c1_eq_norm_reduced_c0 {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C1Space T E) :
    ‖u‖ = ‖u.toContinuousMap.prodMk u.derivMap‖ := by
  symm
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg u)]
    intro t
    exact max_le_max
      (ContinuousMap.norm_coe_le_norm u.toContinuousMap t)
      (ContinuousMap.norm_coe_le_norm u.derivMap t)
  · refine max_le ?_ ?_ <;>
      rw [ContinuousMap.norm_le _ (norm_nonneg (u.toContinuousMap.prodMk u.derivMap))] <;>
      intro t
    · exact (le_max_left ‖u t‖ ‖u.derivMap t‖).trans
        (ContinuousMap.norm_coe_le_norm (u.toContinuousMap.prodMk u.derivMap) t)
    · exact (le_max_right ‖u t‖ ‖u.derivMap t‖).trans
        (ContinuousMap.norm_coe_le_norm (u.toContinuousMap.prodMk u.derivMap) t)

/-- Bounded linear operator transport on $C^1([0, T], E)$ sending $u \mapsto L \circ u$. -/
noncomputable def ContinuousLinearMap.mapC1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (T : ℝ) :
    C1Space T E →L[ℝ] C1Space T F :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        { toContinuousMap := (⟨L, L.continuous⟩ : C(E, F)).comp u.toContinuousMap
          derivMap := (⟨L, L.continuous⟩ : C(E, F)).comp u.derivMap
          hasDerivWithinAt_Icc := fun t => by
            change HasDerivWithinAt
              (Function.extend Subtype.val (fun s => L (u s)) 0) (L (u.derivMap t)) _ _
            rw [extend_comp_map_zero L L.map_zero]
            exact L.hasFDerivAt.comp_hasDerivWithinAt t.1 (u.hasDerivWithinAt_Icc t) }
      map_add' := fun u v => by ext t <;> simp
      map_smul' := fun c u => by ext t <;> simp }
    ‖L‖
    (fun u => by
      have hcomp : ∀ f : C(Set.Icc (0 : ℝ) T, E),
          ‖(⟨L, L.continuous⟩ : C(E, F)).comp f‖ ≤ ‖L‖ * ‖f‖ := fun f => by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro t
        exact (L.le_opNorm (f t)).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f t) (norm_nonneg L))
      refine max_le ?_ ?_
      · exact (hcomp u.toContinuousMap).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg L))
      · exact (hcomp u.derivMap).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg L)))

/-- Pointwise evaluation of `ContinuousLinearMap.mapC1`. -/
@[simp]
theorem ContinuousLinearMap.mapC1_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (T : ℝ)
    (u : C1Space T E) (t : Set.Icc (0 : ℝ) T) :
    ContinuousLinearMap.mapC1 L T u t = L (u t) := by
  rfl

/-- Derivative map of `ContinuousLinearMap.mapC1` ($\frac{\mathrm{d}}{\mathrm{d}t}(L u)(t) =
L \dot u(t)$). -/
@[simp]
theorem ContinuousLinearMap.mapC1_derivMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (T : ℝ)
    (u : C1Space T E) (t : Set.Icc (0 : ℝ) T) :
    (ContinuousLinearMap.mapC1 L T u).derivMap t = L (u.derivMap t) := by
  rfl

/-- Integral transport identity $(L u)(t) - (L u)(0) = \int_0^t L \dot u(s)\,\mathrm{d}s$. -/
theorem ContinuousLinearMap.mapC1_ftc {T : ℝ} (hT : 0 < T) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : E →L[ℝ] F) (u : C1Space T E) (t : Set.Icc (0 : ℝ) T) :
    ContinuousLinearMap.mapC1 L T u t - ContinuousLinearMap.mapC1 L T u ⟨0, le_rfl, hT.le⟩ =
      ∫ s in (0 : ℝ)..t.1,
        Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T => L (u.derivMap τ)) 0 s := by
  exact C1Space.ftc hT (ContinuousLinearMap.mapC1 L T u) t

/-- Space $C^2([0, T], E)$ of twice continuously differentiable functions on $[0, T]$ with values
in a real normed space $E$. -/
structure C2Space (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying $C^1([0, T], E)$ trajectory. -/
  toC1Space : C1Space T E
  /-- Continuous second time derivative in $C([0, T], E)$. -/
  deriv2Map : C(Set.Icc (0 : ℝ) T, E)
  /-- Differentiability within $[0, T]$ of the zero-extended first derivative with derivative
  `deriv2Map`. -/
  hasDeriv2WithinAt_Icc : ∀ t : Set.Icc (0 : ℝ) T,
    HasDerivWithinAt (Function.extend Subtype.val toC1Space.derivMap 0) (deriv2Map t)
      (Set.Icc (0 : ℝ) T) t.1

namespace C2Space

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise evaluation coercion on `C2Space T E`. -/
instance instCoeFun : CoeFun (C2Space T E) (fun _ => Set.Icc (0 : ℝ) T → E) where
  coe u := u.toC1Space

/-- Underlying continuous trajectory of `u : C2Space T E`. -/
abbrev toContinuousMap (u : C2Space T E) : C(Set.Icc (0 : ℝ) T, E) :=
  u.toC1Space.toContinuousMap

/-- First continuous derivative map of `u : C2Space T E`. -/
abbrev derivMap (u : C2Space T E) : C(Set.Icc (0 : ℝ) T, E) :=
  u.toC1Space.derivMap

/-- Extensionality for `C2Space T E`. -/
@[ext]
theorem ext {u v : C2Space T E} (hu : ∀ t, u t = v t)
    (hd1 : ∀ t, u.derivMap t = v.derivMap t)
    (hd2 : ∀ t, u.deriv2Map t = v.deriv2Map t) : u = v := by
  cases u; cases v
  congr
  · exact C1Space.ext hu hd1
  · exact ContinuousMap.ext hd2

/-- On $0 < T$, pointwise equality of trajectories implies equality in `C2Space T E`. -/
theorem ext_of_pos (hT : 0 < T) {u v : C2Space T E} (h : ∀ t, u t = v t) : u = v := by
  have hc1 : u.toC1Space = v.toC1Space := C1Space.ext_of_pos hT h
  have hd1 : u.toC1Space.derivMap = v.toC1Space.derivMap := congrArg C1Space.derivMap hc1
  refine ext h (fun t => congrArg (· t) hd1) (fun t => ?_)
  have hv : HasDerivWithinAt (Function.extend Subtype.val u.toC1Space.derivMap 0) (v.deriv2Map t)
      (Set.Icc (0 : ℝ) T) t.1 := hd1 ▸ v.hasDeriv2WithinAt_Icc t
  exact (uniqueDiffOn_Icc hT t.1 t.2).eq_deriv _ (u.hasDeriv2WithinAt_Icc t) hv

/-- Order-reduction map sending $u \in C^2([0, T], E)$ to
$(u, \dot u) \in C^1([0, T], E \times E)$. -/
noncomputable def toReduced (u : C2Space T E) : C1Space T (E × E) :=
  (C1Space.prodEquiv T).symm
    (u.toC1Space,
      { toContinuousMap := u.derivMap
        derivMap := u.deriv2Map
        hasDerivWithinAt_Icc := u.hasDeriv2WithinAt_Icc })

/-- Pointwise evaluation of `C2Space.toReduced`. -/
@[simp]
theorem toReduced_apply (u : C2Space T E) (t : Set.Icc (0 : ℝ) T) :
    u.toReduced t = (u t, u.derivMap t) := by
  rfl

/-- Derivative map of `C2Space.toReduced`. -/
@[simp]
theorem toReduced_derivMap (u : C2Space T E) (t : Set.Icc (0 : ℝ) T) :
    u.toReduced.derivMap t = (u.derivMap t, u.deriv2Map t) := by
  rfl

end C2Space

/-- Lifts $U \in C^1([0, T], E \times E)$ satisfying $\dot U_1 = U_2$ to $C^2([0, T], E)$. -/
noncomputable def C1Space.toC2SpaceOfReduced {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U : C1Space T (E × E))
    (hvel : ∀ t : Set.Icc (0 : ℝ) T, (U.derivMap t).1 = (U t).2) : C2Space T E :=
  let p := C1Space.prodEquiv T U
  have hp : p.1.derivMap = p.2.toContinuousMap := ContinuousMap.ext hvel
  { toC1Space := p.1
    deriv2Map := p.2.derivMap
    hasDeriv2WithinAt_Icc := fun t => hp ▸ p.2.hasDerivWithinAt_Icc t }

/-- Reducing `U.toC2SpaceOfReduced hvel` on $0 < T$ recovers `U`. -/
@[simp]
theorem C1Space.toC2SpaceOfReduced_toReduced {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hT : 0 < T) (U : C1Space T (E × E))
    (hvel : ∀ t : Set.Icc (0 : ℝ) T, (U.derivMap t).1 = (U t).2) :
    (U.toC2SpaceOfReduced hvel).toReduced = U := by
  refine C1Space.ext_of_pos hT (fun t => ?_)
  ext
  · rfl
  · exact hvel t

end Papers.arxiv_2610_13355
