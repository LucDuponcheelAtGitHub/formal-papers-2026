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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pointwise Bounded Strongly Measurable Function Spaces

This module formalizes the Banach space $L^\infty_{\mathrm{ptw}}(A, B)$ of pointwise bounded
strongly measurable maps together with its continuous-map isometric embedding, subtype restriction
and zero-extension operators, and canonical continuous linear surjections onto essential-supremum
$L^\infty$ spaces from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the
Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage
Criterion* (`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.13355».LinftyPtw`: the Banach space $L^\infty_{\mathrm{ptw}}(A, B)$ of
  strongly measurable maps $f : A \to B$ with finite pointwise supremum norm
  $\sup_{x \in A} \|f(x)\|_B$.
- `Papers.«arxiv-2610.13355».LinftyPtw.norm_apply_le`,
  `Papers.«arxiv-2610.13355».LinftyPtw.norm_le`: pointwise evaluation bound and least-upper-bound
  norm characterization.
- `Papers.«arxiv-2610.13355».LinftyPtw.ofContinuousMapCLM`: isometric continuous linear embedding
  $C(X, B) \hookrightarrow L^\infty_{\mathrm{ptw}}(X, B)$ on compact second-countable spaces.
- `Papers.«arxiv-2610.13355».LinftyPtw.restrictCLM`,
  `Papers.«arxiv-2610.13355».LinftyPtw.extZeroCLM`: subtype restriction and zero-extension
  continuous linear operators between $L^\infty_{\mathrm{ptw}}(A, B)$ and
  $L^\infty_{\mathrm{ptw}}(\Omega, B)$.
- `Papers.«arxiv-2610.13355».LinftyPtw.iotaCLM`,
  `Papers.«arxiv-2610.13355».LinftyPtw.iotaCLM_surjective`,
  `Papers.«arxiv-2610.13355».LinftyPtw.iotaRestrictCLM`,
  `Papers.«arxiv-2610.13355».LinftyPtw.iotaRestrictCLM_surjective`: canonical continuous linear
  surjections onto $L^\infty(\mu; B)$ and $L^\infty(\mu|_{\Omega}; B)$.

## Source correspondence

- Pointwise bounded measurable function space $L^\infty_{\mathrm{ptw}}$: Section 3
  (`cnt/semidiscr.tex`).
- Canonical surjection $\iota : L^\infty_{\mathrm{ptw}}(\Omega)^d \to L^\infty(\Omega)^d$:
  Section 5 (`cnt/propcontsol.tex`).

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-- The Banach space $L^\infty_{\mathrm{ptw}}(A, B)$ of strongly measurable functions $f : A \to B$
with bounded pointwise norm $\sup_{x \in A} \|f(x)\|_B < \infty$. -/
structure LinftyPtw (A : Type*) [MeasurableSpace A] (B : Type*) [NormedAddCommGroup B] where
  /-- Underlying pointwise function $A \to B$. -/
  toFun : A → B
  /-- Strong measurability of `toFun`. -/
  stronglyMeasurable' : MeasureTheory.StronglyMeasurable toFun
  /-- Boundedness of the pointwise `nnnorm` range. -/
  bddAbove_range_nnnorm' : BddAbove (Set.range fun x ↦ ‖toFun x‖₊)

namespace LinftyPtw

section NormedAddCommGroup

variable {A : Type*} [MeasurableSpace A] {B : Type*} [NormedAddCommGroup B]

/-- Coercion of elements of `LinftyPtw A B` to functions `A → B`. -/
instance instFunLike : FunLike (LinftyPtw A B) A B where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise evaluation of an explicitly constructed element of `LinftyPtw A B`. -/
@[simp]
theorem mk_apply (f : A → B) (hf : StronglyMeasurable f)
    (hb : BddAbove (Set.range fun x ↦ ‖f x‖₊)) (x : A) :
    (⟨f, hf, hb⟩ : LinftyPtw A B) x = f x := by rfl

/-- Pointwise extensionality for `LinftyPtw A B`. -/
@[ext]
theorem ext {f g : LinftyPtw A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Strong measurability of any `f : LinftyPtw A B`. -/
protected theorem stronglyMeasurable (f : LinftyPtw A B) :
    MeasureTheory.StronglyMeasurable f :=
  f.stronglyMeasurable'

/-- Almost-everywhere strong measurability of any `f : LinftyPtw A B` with respect to any
measure. -/
protected theorem aestronglyMeasurable (f : LinftyPtw A B) (μ : Measure A) :
    MeasureTheory.AEStronglyMeasurable f μ :=
  f.stronglyMeasurable'.aestronglyMeasurable

/-- Pointwise supremum `nnnorm` on `LinftyPtw A B`. -/
noncomputable def supNNNorm (f : LinftyPtw A B) : ℝ≥0 :=
  sSup (insert 0 (Set.range fun x ↦ ‖f x‖₊))

/-- Explicit unfolding formula for `supNNNorm`. -/
theorem supNNNorm_def (f : LinftyPtw A B) :
    supNNNorm f = sSup (insert 0 (Set.range fun x ↦ ‖f x‖₊)) := by rfl

private theorem nnnorm_apply_le_supNNNorm (f : LinftyPtw A B) (x : A) :
    ‖f x‖₊ ≤ supNNNorm f :=
  le_csSup (f.bddAbove_range_nnnorm'.insert 0) (Set.mem_insert_of_mem 0 ⟨x, rfl⟩)

private theorem supNNNorm_le {f : LinftyPtw A B} {C : ℝ≥0} (h : ∀ x, ‖f x‖₊ ≤ C) :
    supNNNorm f ≤ C :=
  csSup_le ⟨0, Set.mem_insert 0 _⟩ (by rintro _ (rfl | ⟨x, rfl⟩); exacts [zero_le, h x])

private theorem nnnorm_nsmul_le_local (n : ℕ) (b : B) : ‖n • b‖₊ ≤ n • ‖b‖₊ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (nnNorm_add_le _ _).trans (add_le_add ih le_rfl)

/-- Zero element of `LinftyPtw A B`. -/
instance instZero : Zero (LinftyPtw A B) where
  zero := ⟨0, stronglyMeasurable_const, ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩⟩

/-- Pointwise addition on `LinftyPtw A B`. -/
instance instAdd : Add (LinftyPtw A B) where
  add f g :=
    ⟨f + g, f.stronglyMeasurable'.add g.stronglyMeasurable',
      ⟨supNNNorm f + supNNNorm g, by
        rintro _ ⟨x, rfl⟩
        exact (nnNorm_add_le (f x) (g x)).trans
          (add_le_add (nnnorm_apply_le_supNNNorm f x) (nnnorm_apply_le_supNNNorm g x))⟩⟩

/-- Pointwise negation on `LinftyPtw A B`. -/
instance instNeg : Neg (LinftyPtw A B) where
  neg f :=
    ⟨-f, f.stronglyMeasurable'.neg,
      ⟨supNNNorm f, by
        rintro _ ⟨x, rfl⟩
        simpa using nnnorm_apply_le_supNNNorm f x⟩⟩

/-- Pointwise subtraction on `LinftyPtw A B`. -/
instance instSub : Sub (LinftyPtw A B) where
  sub f g :=
    ⟨f - g, f.stronglyMeasurable'.sub g.stronglyMeasurable',
      ⟨supNNNorm f + supNNNorm g, by
        rintro _ ⟨x, rfl⟩
        exact (nnNorm_sub_le (f x) (g x)).trans
          (add_le_add (nnnorm_apply_le_supNNNorm f x) (nnnorm_apply_le_supNNNorm g x))⟩⟩

/-- Pointwise scalar multiplication by `ℕ` on `LinftyPtw A B`. -/
instance instSMulNat : SMul ℕ (LinftyPtw A B) where
  smul n f :=
    ⟨n • ⇑f, f.stronglyMeasurable'.const_smul n,
      ⟨n • supNNNorm f, by
        rintro _ ⟨x, rfl⟩
        exact (nnnorm_nsmul_le_local n (f x)).trans
          (nsmul_le_nsmul_right (nnnorm_apply_le_supNNNorm f x) n)⟩⟩

/-- Pointwise scalar multiplication by `ℤ` on `LinftyPtw A B`. -/
instance instSMulInt : SMul ℤ (LinftyPtw A B) where
  smul z f :=
    ⟨z • ⇑f, f.stronglyMeasurable'.const_smul z,
      ⟨z.natAbs • supNNNorm f, by
        rintro _ ⟨x, rfl⟩
        have hz : ‖z • f x‖₊ ≤ z.natAbs • ‖f x‖₊ := by
          cases z with
          | ofNat n => simpa using nnnorm_nsmul_le_local n (f x)
          | negSucc n =>
            rw [negSucc_zsmul, nnNorm_neg]
            exact nnnorm_nsmul_le_local (n + 1) (f x)
        exact hz.trans (nsmul_le_nsmul_right (nnnorm_apply_le_supNNNorm f x) z.natAbs)⟩⟩

/-- Pointwise scalar multiplication over a normed field on `LinftyPtw A B`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 B] :
    SMul 𝕜 (LinftyPtw A B) where
  smul c f :=
    ⟨c • ⇑f, f.stronglyMeasurable'.const_smul c,
      ⟨‖c‖₊ * supNNNorm f, by
        rintro _ ⟨x, rfl⟩
        exact (nnNorm_smul_le c (f x)).trans
          (mul_le_mul_of_nonneg_left (nnnorm_apply_le_supNNNorm f x) zero_le)⟩⟩

/-- Evaluation of `0` in `LinftyPtw A B`. -/
@[simp] theorem zero_apply (x : A) : (0 : LinftyPtw A B) x = 0 := by rfl

/-- Evaluation of `f + g` in `LinftyPtw A B`. -/
@[simp] theorem add_apply (f g : LinftyPtw A B) (x : A) : (f + g) x = f x + g x := by rfl

/-- Evaluation of `-f` in `LinftyPtw A B`. -/
@[simp] theorem neg_apply (f : LinftyPtw A B) (x : A) : (-f) x = -f x := by rfl

/-- Evaluation of `f - g` in `LinftyPtw A B`. -/
@[simp] theorem sub_apply (f g : LinftyPtw A B) (x : A) : (f - g) x = f x - g x := by rfl

/-- Evaluation of `ℕ`-scalar multiplication in `LinftyPtw A B`. -/
@[simp]
theorem nsmul_apply (n : ℕ) (f : LinftyPtw A B) (x : A) : (n • f) x = n • f x := by rfl

/-- Evaluation of `ℤ`-scalar multiplication in `LinftyPtw A B`. -/
@[simp]
theorem zsmul_apply (z : ℤ) (f : LinftyPtw A B) (x : A) : (z • f) x = z • f x := by rfl

/-- Evaluation of scalar multiplication in `LinftyPtw A B`. -/
@[simp]
theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 B]
    (c : 𝕜) (f : LinftyPtw A B) (x : A) : (c • f) x = c • f x := by rfl

/-- Additive commutative group structure on `LinftyPtw A B`. -/
instance instAddCommGroup : AddCommGroup (LinftyPtw A B) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Supremum norm $\|f\|_{\sup} = \sup_{x \in A} \|f(x)\|_B$ on `LinftyPtw A B`. -/
noncomputable instance instNorm : Norm (LinftyPtw A B) where
  norm f := (supNNNorm f : ℝ)

/-- Explicit expression of the norm on `LinftyPtw A B` via `supNNNorm`. -/
theorem norm_def (f : LinftyPtw A B) : ‖f‖ = (supNNNorm f : ℝ) := by rfl

/-- Normed additive commutative group structure on `LinftyPtw A B`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LinftyPtw A B) where
  dist f g := ‖-f + g‖
  dist_eq _ _ := rfl
  dist_self f := by
    change (supNNNorm (-f + f) : ℝ) = 0
    rw [neg_add_cancel]
    exact NNReal.coe_eq_zero.mpr <| le_antisymm (supNNNorm_le fun _ ↦ by simp) zero_le
  dist_comm f g := by
    change (supNNNorm (-f + g) : ℝ) = (supNNNorm (-g + f) : ℝ)
    congr 1
    refine le_antisymm (supNNNorm_le fun x ↦ ?_) (supNNNorm_le fun x ↦ ?_)
    · have h : ‖(-f + g) x‖₊ = ‖(-g + f) x‖₊ := by
        simp only [add_apply, neg_apply]
        rw [← nnNorm_neg]
        congr 1
        abel
      exact h ▸ nnnorm_apply_le_supNNNorm (-g + f) x
    · have h : ‖(-g + f) x‖₊ = ‖(-f + g) x‖₊ := by
        simp only [add_apply, neg_apply]
        rw [← nnNorm_neg]
        congr 1
        abel
      exact h ▸ nnnorm_apply_le_supNNNorm (-f + g) x
  dist_triangle f g h := by
    change (supNNNorm (-f + h) : ℝ) ≤ (supNNNorm (-f + g) : ℝ) + (supNNNorm (-g + h) : ℝ)
    have hsum : -f + h = (-f + g) + (-g + h) := by abel
    rw [hsum]
    exact_mod_cast supNNNorm_le fun x ↦ (nnNorm_add_le ((-f + g) x) ((-g + h) x)).trans
      (add_le_add (nnnorm_apply_le_supNNNorm _ x) (nnnorm_apply_le_supNNNorm _ x))
  eq_of_dist_eq_zero {f g} h := by
    ext x
    have hx : ‖(-f + g) x‖ ≤ (supNNNorm (-f + g) : ℝ) := by
      exact_mod_cast nnnorm_apply_le_supNNNorm (-f + g) x
    have h0 : (-f + g) x = 0 := norm_eq_zero.mp (le_antisymm (hx.trans_eq h) (norm_nonneg _))
    simpa [neg_add_eq_zero] using h0

/-- Pointwise evaluation bound $\|f(x)\|_B \le \|f\|_{\sup}$. -/
theorem norm_apply_le (f : LinftyPtw A B) (x : A) : ‖f x‖ ≤ ‖f‖ := by
  exact_mod_cast nnnorm_apply_le_supNNNorm f x

/-- Least upper bound characterization of the supremum norm on `LinftyPtw A B`. -/
theorem norm_le {f : LinftyPtw A B} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  have hnn : supNNNorm f ≤ C.toNNReal :=
    supNNNorm_le fun x ↦ (Real.le_toNNReal_iff_coe_le hC).mpr (h x)
  exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal C hC)

/-- Real normed vector space structure on `LinftyPtw A B`. -/
noncomputable instance instNormedSpace [NormedSpace ℝ B] : NormedSpace ℝ (LinftyPtw A B) where
  one_smul f := by ext x; simp
  mul_smul a b f := by ext x; simp [mul_smul]
  smul_zero a := by ext x; simp
  smul_add a f g := by ext x; simp [smul_add]
  add_smul a b f := by ext x; simp [add_smul]
  zero_smul f := by ext x; simp
  norm_smul_le c f := norm_le (mul_nonneg (norm_nonneg c) (norm_nonneg f)) fun x ↦ by
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le f x) (norm_nonneg c)

/-- Completeness of `LinftyPtw A B` whenever the target space `B` is a Banach space. -/
instance instCompleteSpace [CompleteSpace B] : CompleteSpace (LinftyPtw A B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hptw : ∀ x : A, CauchySeq (fun n ↦ u n x) := fun x ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hmk : dist (u m x) (u k x) ≤ dist (u m) (u k) := by
      simpa [dist_eq_norm] using norm_apply_le (u m - u k) x
    exact hmk.trans_lt (hN m hm k hk)
  choose limFun hlim using fun x ↦ cauchySeq_tendsto_of_complete (hptw x)
  have hsm : MeasureTheory.StronglyMeasurable limFun :=
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (u n).stronglyMeasurable')
      (tendsto_pi_nhds.mpr hlim)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hbdd : BddAbove (Set.range fun x ↦ ‖limFun x‖₊) := by
    refine ⟨(1 + ‖u N₀‖).toNNReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (add_nonneg zero_le_one (norm_nonneg (u N₀)))]
    refine le_of_tendsto (hlim x).norm ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    calc ‖u n x‖
        = ‖(u n x - u N₀ x) + u N₀ x‖ := by abel_nf
      _ ≤ ‖u n x - u N₀ x‖ + ‖u N₀ x‖ := norm_add_le _ _
      _ ≤ dist (u n) (u N₀) + ‖u N₀‖ := by
          rw [dist_eq_norm]
          exact add_le_add (norm_apply_le (u n - u N₀) x) (norm_apply_le (u N₀) x)
      _ ≤ 1 + ‖u N₀‖ := by linarith [hN₀ n hn N₀ le_rfl]
  let lim : LinftyPtw A B := ⟨limFun, hsm, hbdd⟩
  refine ⟨lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_le (half_pos hε).le fun x ↦ ?_).trans_lt (half_lt_self hε)
  refine le_of_tendsto ((tendsto_const_nhds.sub (hlim x)).norm) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (norm_apply_le (u n - u k) x).trans ((dist_eq_norm (u n) (u k)).symm ▸ (hN n hn k hk).le)

end NormedAddCommGroup

section ContinuousMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Continuous linear isometric embedding of $C(X, B)$ into $L^\infty_{\mathrm{ptw}}(X, B)$ on a
compact second-countable space $X$. -/
noncomputable def ofContinuousMapCLM : C(X, B) →L[ℝ] LinftyPtw X B :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨f, f.continuous.stronglyMeasurable,
          ⟨‖f‖₊, by rintro _ ⟨x, rfl⟩; exact f.norm_coe_le_norm x⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by simpa only [one_mul] using norm_le (norm_nonneg f) f.norm_coe_le_norm)

/-- Pointwise evaluation of `ofContinuousMapCLM`. -/
@[simp]
theorem ofContinuousMapCLM_apply (f : C(X, B)) (x : X) : ofContinuousMapCLM f x = f x := by rfl

/-- `ofContinuousMapCLM` preserves the supremum norm identically. -/
@[simp]
theorem norm_ofContinuousMapCLM (f : C(X, B)) : ‖ofContinuousMapCLM f‖ = ‖f‖ :=
  le_antisymm (norm_le (norm_nonneg f) f.norm_coe_le_norm)
    ((f.norm_le (norm_nonneg _)).mpr (norm_apply_le (ofContinuousMapCLM f)))

end ContinuousMap

section SubtypeExtension

variable {A : Type*} [MeasurableSpace A] {B : Type*} [NormedAddCommGroup B]

private theorem stronglyMeasurable_extend_zero {Ω : Set A} (hΩ : MeasurableSet Ω)
    (f : LinftyPtw Ω B) :
    StronglyMeasurable (Function.extend (Subtype.val : Ω → A) f (0 : A → B)) := by
  classical
  obtain ⟨fs, hfs⟩ := f.stronglyMeasurable
  have hemb : MeasurableEmbedding (Subtype.val : Ω → A) := MeasurableEmbedding.subtype_coe hΩ
  refine ⟨fun n ↦ (fs n).extend Subtype.val hemb 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · have hval : ∀ n, ((fs n).extend Subtype.val hemb 0) x = fs n ⟨x, hx⟩ := fun n ↦
      SimpleFunc.extend_apply (fs n) hemb 0 ⟨x, hx⟩
    have hlim : Function.extend (Subtype.val : Ω → A) f (0 : A → B) x = f ⟨x, hx⟩ :=
      Subtype.val_injective.extend_apply f (0 : A → B) ⟨x, hx⟩
    simpa only [hval, hlim] using hfs ⟨x, hx⟩
  · have hnot : ¬ ∃ y : Ω, (y : A) = x := by rintro ⟨y, rfl⟩; exact hx y.2
    have hval : ∀ n, ((fs n).extend Subtype.val hemb 0) x = 0 := fun n ↦ by
      simpa using SimpleFunc.extend_apply' (fs n) hemb 0 hnot
    have hlim : Function.extend (Subtype.val : Ω → A) f (0 : A → B) x = 0 := by
      simpa using @Function.extend_apply' Ω A B Subtype.val f (0 : A → B) x hnot
    simp only [hval, hlim, tendsto_const_nhds]

private theorem norm_extend_zero_le {Ω : Set A} (f : LinftyPtw Ω B) (x : A) :
    ‖Function.extend (Subtype.val : Ω → A) f (0 : A → B) x‖ ≤ ‖f‖ := by
  classical
  by_cases hx : x ∈ Ω
  · have hval : Function.extend (Subtype.val : Ω → A) f (0 : A → B) x = f ⟨x, hx⟩ :=
      Subtype.val_injective.extend_apply f (0 : A → B) ⟨x, hx⟩
    rw [hval]
    exact norm_apply_le f ⟨x, hx⟩
  · have hnot : ¬ ∃ y : Ω, (y : A) = x := by rintro ⟨y, rfl⟩; exact hx y.2
    have hval : Function.extend (Subtype.val : Ω → A) f (0 : A → B) x = 0 := by
      simpa using @Function.extend_apply' Ω A B Subtype.val f (0 : A → B) x hnot
    rw [hval, norm_zero]
    exact norm_nonneg f

private noncomputable def extZeroAux {Ω : Set A} (hΩ : MeasurableSet Ω)
    (f : LinftyPtw Ω B) : LinftyPtw A B :=
  ⟨Function.extend (Subtype.val : Ω → A) f (0 : A → B),
    stronglyMeasurable_extend_zero hΩ f,
    ⟨‖f‖₊, by
      rintro _ ⟨x, rfl⟩
      exact NNReal.coe_le_coe.mp (norm_extend_zero_le f x)⟩⟩

private theorem extZeroAux_apply {Ω : Set A} (hΩ : MeasurableSet Ω) (f : LinftyPtw Ω B) (x : A) :
    extZeroAux hΩ f x = Function.extend (Subtype.val : Ω → A) f (0 : A → B) x := rfl

variable [NormedSpace ℝ B]

/-- Continuous linear restriction operator $L^\infty_{\mathrm{ptw}}(A, B) \to
L^\infty_{\mathrm{ptw}}(\Omega, B)$ restricting a pointwise bounded strongly measurable map to a
subset $\Omega \subseteq A$. -/
noncomputable def restrictCLM (Ω : Set A) : LinftyPtw A B →L[ℝ] LinftyPtw Ω B :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun x ↦ f x.1, f.stronglyMeasurable'.comp_measurable measurable_subtype_coe,
          ⟨supNNNorm f, by rintro _ ⟨x, rfl⟩; exact nnnorm_apply_le_supNNNorm f x.1⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        norm_le (norm_nonneg f) fun x ↦ norm_apply_le f x.1)

/-- Pointwise evaluation of `restrictCLM`. -/
@[simp]
theorem restrictCLM_apply (Ω : Set A) (f : LinftyPtw A B) (x : Ω) :
    restrictCLM Ω f x = f x.1 := by rfl

/-- Restricting to a subset does not increase the supremum norm. -/
theorem norm_restrictCLM_apply_le (Ω : Set A) (f : LinftyPtw A B) :
    ‖restrictCLM Ω f‖ ≤ ‖f‖ :=
  norm_le (norm_nonneg f) fun x ↦ norm_apply_le f x.1

/-- The operator norm of `restrictCLM Ω` is at most $1$. -/
theorem norm_restrictCLM_le (Ω : Set A) :
    ‖(restrictCLM Ω : LinftyPtw A B →L[ℝ] LinftyPtw Ω B)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one
    (fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        norm_le (norm_nonneg f) fun x ↦ norm_apply_le f x.1)

/-- Continuous linear isometric zero-extension operator
$L^\infty_{\mathrm{ptw}}(\Omega, B) \to L^\infty_{\mathrm{ptw}}(A, B)$ extending a function on a
measurable subset $\Omega \subseteq A$ by $0$ on $A \setminus \Omega$. -/
noncomputable def extZeroCLM {Ω : Set A} (hΩ : MeasurableSet Ω) :
    LinftyPtw Ω B →L[ℝ] LinftyPtw A B :=
  LinearMap.mkContinuous
    { toFun := extZeroAux hΩ
      map_add' := fun f g ↦ by
        classical
        ext x
        rw [add_apply, extZeroAux_apply, extZeroAux_apply, extZeroAux_apply]
        by_cases hx : x ∈ Ω
        · rw [Subtype.val_injective.extend_apply _ (0 : A → B) ⟨x, hx⟩,
            Subtype.val_injective.extend_apply _ (0 : A → B) ⟨x, hx⟩,
            Subtype.val_injective.extend_apply _ (0 : A → B) ⟨x, hx⟩, add_apply]
        · have hnot : ¬ ∃ y : Ω, (y : A) = x := by rintro ⟨y, rfl⟩; exact hx y.2
          rw [@Function.extend_apply' Ω A B Subtype.val _ (0 : A → B) x hnot,
            @Function.extend_apply' Ω A B Subtype.val _ (0 : A → B) x hnot,
            @Function.extend_apply' Ω A B Subtype.val _ (0 : A → B) x hnot]
          simp
      map_smul' := fun c f ↦ by
        classical
        ext x
        rw [RingHom.id_apply, smul_apply, extZeroAux_apply, extZeroAux_apply]
        by_cases hx : x ∈ Ω
        · rw [Subtype.val_injective.extend_apply _ (0 : A → B) ⟨x, hx⟩,
            Subtype.val_injective.extend_apply _ (0 : A → B) ⟨x, hx⟩, smul_apply]
        · have hnot : ¬ ∃ y : Ω, (y : A) = x := by rintro ⟨y, rfl⟩; exact hx y.2
          rw [@Function.extend_apply' Ω A B Subtype.val _ (0 : A → B) x hnot,
            @Function.extend_apply' Ω A B Subtype.val _ (0 : A → B) x hnot]
          simp }
    1
    (fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        norm_le (norm_nonneg f) (norm_extend_zero_le f))

/-- Pointwise formula for `extZeroCLM` via `Function.extend`. -/
theorem extZeroCLM_apply {Ω : Set A} (hΩ : MeasurableSet Ω) (f : LinftyPtw Ω B) (x : A) :
    extZeroCLM hΩ f x = Function.extend (Subtype.val : Ω → A) f (0 : A → B) x := by rfl

/-- On $\Omega$, `extZeroCLM hΩ f` agrees with `f`. -/
@[simp]
theorem extZeroCLM_apply_coe {Ω : Set A} (hΩ : MeasurableSet Ω) (f : LinftyPtw Ω B) (x : Ω) :
    extZeroCLM hΩ f x.1 = f x :=
  Subtype.val_injective.extend_apply f (0 : A → B) x

/-- Pointwise evaluation of `extZeroCLM hΩ f` at a point $x \in \Omega$. -/
theorem extZeroCLM_apply_of_mem {Ω : Set A} (hΩ : MeasurableSet Ω) (f : LinftyPtw Ω B)
    {x : A} (hx : x ∈ Ω) :
    extZeroCLM hΩ f x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f (0 : A → B) ⟨x, hx⟩

/-- Outside $\Omega$, `extZeroCLM hΩ f` vanishes identically. -/
theorem extZeroCLM_apply_of_notMem {Ω : Set A} (hΩ : MeasurableSet Ω) (f : LinftyPtw Ω B)
    {x : A} (hx : x ∉ Ω) :
    extZeroCLM hΩ f x = 0 := by
  have hnot : ¬ ∃ y : Ω, (y : A) = x := by rintro ⟨y, rfl⟩; exact hx y.2
  simpa [extZeroCLM_apply] using @Function.extend_apply' Ω A B Subtype.val f (0 : A → B) x hnot

/-- Restricting the zero-extension of `f` back to $\Omega$ recovers `f`. -/
@[simp]
theorem restrictCLM_extZeroCLM {Ω : Set A} (hΩ : MeasurableSet Ω) (f : LinftyPtw Ω B) :
    restrictCLM Ω (extZeroCLM hΩ f) = f := by
  ext x
  simp

/-- `extZeroCLM hΩ` preserves the supremum norm identically. -/
@[simp]
theorem norm_extZeroCLM {Ω : Set A} (hΩ : MeasurableSet Ω) (f : LinftyPtw Ω B) :
    ‖extZeroCLM hΩ f‖ = ‖f‖ :=
  le_antisymm (norm_le (norm_nonneg f) (norm_extend_zero_le f))
    (norm_le (norm_nonneg _) fun x ↦ by
      simpa only [extZeroCLM_apply_coe] using norm_apply_le (extZeroCLM hΩ f) x.1)

end SubtypeExtension

section Lp

variable {A : Type*} [MeasurableSpace A] {B : Type*} [NormedAddCommGroup B]

private theorem memLp_top (μ : Measure A) (f : LinftyPtw A B) : MemLp f ⊤ μ :=
  memLp_top_of_bound f.stronglyMeasurable'.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (norm_apply_le f))

private theorem norm_toLp_le_norm (μ : Measure A) (f : LinftyPtw A B) :
    ‖(memLp_top μ f).toLp f‖ ≤ ‖f‖ := by
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg f) ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_top μ f)] with x hx
  rw [hx]
  exact norm_apply_le f x

variable [NormedSpace ℝ B]

/-- Canonical continuous linear quotient map
$\iota : L^\infty_{\mathrm{ptw}}(A, B) \to L^\infty(\mu; B)$ sending a pointwise bounded strongly
measurable map to its $\mu$-almost-everywhere class. -/
noncomputable def iotaCLM (μ : Measure A) : LinftyPtw A B →L[ℝ] MeasureTheory.Lp B ⊤ μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_top μ f).toLp f
      map_add' := fun f g ↦ MemLp.toLp_add (memLp_top μ f) (memLp_top μ g)
      map_smul' := fun c f ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (memLp_top μ (c • f)),
          Lp.coeFn_smul c ((memLp_top μ f).toLp f),
          MemLp.coeFn_toLp (memLp_top μ f)] with x hcf hsmul hf
        rw [hcf, hsmul, Pi.smul_apply, hf, smul_apply] }
    1
    (fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_toLp_le_norm μ f)

/-- Pointwise-to-$L^\infty$ norm bound $\|(\iota_\mu f)\|_{L^\infty(\mu)} \le \|f\|_{\sup}$. -/
theorem norm_iotaCLM_apply_le (μ : Measure A) (f : LinftyPtw A B) :
    ‖iotaCLM μ f‖ ≤ ‖f‖ :=
  norm_toLp_le_norm μ f

/-- The operator norm of `iotaCLM μ` is at most $1$. -/
theorem norm_iotaCLM_le (μ : Measure A) :
    ‖(iotaCLM μ : LinftyPtw A B →L[ℝ] MeasureTheory.Lp B ⊤ μ)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one
    (fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_toLp_le_norm μ f)

/-- `iotaCLM μ f` agrees $\mu$-almost everywhere with `f`. -/
theorem iotaCLM_ae_eq (μ : Measure A) (f : LinftyPtw A B) :
    (iotaCLM μ f : A → B) =ᵐ[μ] f := by
  change ((memLp_top μ f).toLp f : A → B) =ᵐ[μ] f
  exact MemLp.coeFn_toLp (memLp_top μ f)

/-- Surjectivity of the canonical map
$\iota : L^\infty_{\mathrm{ptw}}(A, B) \to L^\infty(\mu; B)$. -/
theorem iotaCLM_surjective (μ : Measure A) :
    Function.Surjective (iotaCLM μ : LinftyPtw A B →L[ℝ] MeasureTheory.Lp B ⊤ μ) := by
  classical
  intro g
  have hg_aesm : AEStronglyMeasurable g μ := Lp.aestronglyMeasurable g
  let g₀ : A → B := hg_aesm.mk g
  have hg₀_sm : StronglyMeasurable g₀ := hg_aesm.stronglyMeasurable_mk
  have hg_ae_le : ∀ᵐ x ∂μ, ‖g₀ x‖ ≤ ‖g‖ := by
    filter_upwards [hg_aesm.ae_eq_mk, Lp.ae_norm_le_norm_top g] with x hx hle
    dsimp only [g₀]
    rw [← hx]
    exact hle
  let N : Set A := {x : A | ‖g‖ < ‖g₀ x‖}
  have hN_meas : MeasurableSet N :=
    measurableSet_lt measurable_const hg₀_sm.norm.measurable
  have hN_null : μ N = 0 := by
    rw [ae_iff] at hg_ae_le
    simpa [N, not_le] using hg_ae_le
  let f₀ : A → B := Set.piecewise N (fun _ ↦ (0 : B)) g₀
  have hf₀_sm : StronglyMeasurable f₀ :=
    StronglyMeasurable.piecewise hN_meas stronglyMeasurable_const hg₀_sm
  have hf₀_le : ∀ x : A, ‖f₀ x‖₊ ≤ ‖g‖₊ := fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    by_cases hx : x ∈ N
    · simp [f₀, Set.piecewise_eq_of_mem _ _ _ hx, norm_nonneg g]
    · simpa [f₀, Set.piecewise_eq_of_notMem _ _ _ hx] using not_lt.mp hx
  let f : LinftyPtw A B := ⟨f₀, hf₀_sm, ⟨‖g‖₊, by rintro _ ⟨x, rfl⟩; exact hf₀_le x⟩⟩
  refine ⟨f, Lp.ext ?_⟩
  refine (iotaCLM_ae_eq μ f).trans <| EventuallyEq.trans ?_ hg_aesm.ae_eq_mk.symm
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx
  change f₀ x = g₀ x
  exact Set.piecewise_eq_of_notMem _ _ _ hx

/-- Canonical continuous linear quotient map
$\iota_{\Omega} : L^\infty_{\mathrm{ptw}}(\Omega, B) \to L^\infty(\mu|_{\Omega}; B)$ over a
measurable subset $\Omega \subseteq A$. -/
noncomputable def iotaRestrictCLM {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A) :
    LinftyPtw Ω B →L[ℝ] MeasureTheory.Lp B ⊤ (μ.restrict Ω) :=
  (iotaCLM (μ.restrict Ω)).comp (extZeroCLM hΩ)

/-- Explicit composition formula for `iotaRestrictCLM`. -/
theorem iotaRestrictCLM_def {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A) :
    (iotaRestrictCLM hΩ μ : LinftyPtw Ω B →L[ℝ] MeasureTheory.Lp B ⊤ (μ.restrict Ω)) =
      (iotaCLM (μ.restrict Ω)).comp (extZeroCLM hΩ) := by rfl

/-- Evaluation of `iotaRestrictCLM` via `iotaCLM` and `extZeroCLM`. -/
@[simp]
theorem iotaRestrictCLM_apply {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A)
    (f : LinftyPtw Ω B) :
    iotaRestrictCLM hΩ μ f = iotaCLM (μ.restrict Ω) (extZeroCLM hΩ f) := by rfl

/-- Norm bound $\|\iota_{\Omega} f\|_{L^\infty(\mu|_{\Omega})} \le \|f\|_{\sup}$. -/
theorem norm_iotaRestrictCLM_apply_le {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A)
    (f : LinftyPtw Ω B) :
    ‖iotaRestrictCLM hΩ μ f‖ ≤ ‖f‖ :=
  (norm_iotaCLM_apply_le (μ.restrict Ω) (extZeroCLM hΩ f)).trans_eq (norm_extZeroCLM hΩ f)

/-- The operator norm of `iotaRestrictCLM hΩ μ` is at most $1$. -/
theorem norm_iotaRestrictCLM_le {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A) :
    ‖(iotaRestrictCLM hΩ μ : LinftyPtw Ω B →L[ℝ] MeasureTheory.Lp B ⊤ (μ.restrict Ω))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_iotaRestrictCLM_apply_le hΩ μ f

/-- `iotaRestrictCLM hΩ μ f` agrees $\mu|_{\Omega}$-almost everywhere with the zero-extension of
`f`. -/
theorem iotaRestrictCLM_ae_eq {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A)
    (f : LinftyPtw Ω B) :
    (iotaRestrictCLM hΩ μ f : A → B) =ᵐ[μ.restrict Ω] extZeroCLM hΩ f :=
  iotaCLM_ae_eq (μ.restrict Ω) (extZeroCLM hΩ f)

/-- Almost everywhere with respect to $\mu|_{\Omega}$, `iotaRestrictCLM hΩ μ f` evaluates to
`f ⟨x, hx⟩` on $\Omega$. -/
theorem iotaRestrictCLM_ae_mem_eq {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A)
    (f : LinftyPtw Ω B) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ Ω, (iotaRestrictCLM hΩ μ f : A → B) x = f ⟨x, hx⟩ := by
  filter_upwards [iotaRestrictCLM_ae_eq hΩ μ f] with x hx hmem
  rw [hx, extZeroCLM_apply_of_mem hΩ f hmem]

/-- Almost everywhere with respect to $\mu$, for $x \in \Omega$, `iotaRestrictCLM hΩ μ f`
evaluates to `f ⟨x, hx⟩`. -/
theorem iotaRestrictCLM_ae_imp_eq {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A)
    (f : LinftyPtw Ω B) :
    ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, (iotaRestrictCLM hΩ μ f : A → B) x = f ⟨x, hx⟩ := by
  have h : ∀ᵐ x ∂μ, x ∈ Ω → ∀ hx : x ∈ Ω, (iotaRestrictCLM hΩ μ f : A → B) x = f ⟨x, hx⟩ :=
    (ae_restrict_iff' hΩ).mp (iotaRestrictCLM_ae_mem_eq hΩ μ f)
  filter_upwards [h] with x hx hmem
  exact hx hmem hmem

/-- Surjectivity of the canonical map
$\iota_{\Omega} : L^\infty_{\mathrm{ptw}}(\Omega, B) \to L^\infty(\mu|_{\Omega}; B)$. -/
theorem iotaRestrictCLM_surjective {Ω : Set A} (hΩ : MeasurableSet Ω) (μ : Measure A) :
    Function.Surjective
      (iotaRestrictCLM hΩ μ : LinftyPtw Ω B →L[ℝ] MeasureTheory.Lp B ⊤ (μ.restrict Ω)) := by
  intro g
  obtain ⟨F, hF⟩ := iotaCLM_surjective (μ.restrict Ω) g
  refine ⟨restrictCLM Ω F, ?_⟩
  rw [← hF, iotaRestrictCLM_apply]
  refine Lp.ext ?_
  refine (iotaCLM_ae_eq (μ.restrict Ω) _).trans <| EventuallyEq.trans ?_
    (iotaCLM_ae_eq (μ.restrict Ω) F).symm
  filter_upwards [ae_restrict_mem hΩ] with x hx
  rw [extZeroCLM_apply_of_mem hΩ (restrictCLM Ω F) hx, restrictCLM_apply]

end Lp

end LinftyPtw

end Papers.arxiv_2610_13355
