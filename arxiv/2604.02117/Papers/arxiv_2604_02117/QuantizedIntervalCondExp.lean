module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2604_02117.QuantizedInterval

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantized Interval: Ideal at Infinity, AF Filtration, and Conditional Expectations

Formalizes the AF-algebraic structure and conditional expectations on the quantized interval from
Section 4.1 of `arXiv:2604.02117v2` (`main2.tex`, lines 1145–1200):

1. The ideal at infinity `quantizedIdealInfty` inside $C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$
   and the range characterization of `unitizationToOnePoint ℕ (M_N(\mathbb{C}))`.
2. The monotone AF filtrations `quantizedFiltration` ($C_n^N$) and `quantizedScalarFiltration`
   ($C_n$), finite-dimensionality, norm-density of their union, and $C_0 = C_1$.
3. Explicit dyadic conditional expectations `quantizedCondExp` ($E_n^N$) and
   `quantizedScalarCondExp` ($E_n$), identified with `afCondExp`, plus $E_0 = E_1$.
4. Extended Lip-seminorms `quantizedAmbientLipSeminorm`, `quantizedLipSeminorm`, their scalar
   counterparts, compact quantum metric space / quantum Lipschitz triple theorems, and
   density-space total boundedness (Proposition at line 1195).

Indexing: the paper writes $\mathbb{N} = \{1, 2, \dots\}$ and $\mathbb{N}_0 = \{0, 1, 2, \dots\}$.
In Lean, `ℕ = {0, 1, 2, ...}`, so paper stage `n ≥ 1` corresponds to `(n - 1) + 1`, with point
`m : ℕ` carrying weight `2⁻¹ ^ (m + 1)`.

## Formalization Notes

In `arXiv:2604.02117v2` (`main2.tex` lines 1149–1152), $C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$
is identified with $I_\infty \oplus \mathbb{C} 1$; for $N \ge 2$, the minimal unitization embeds
as $\{f \mid f(\infty) \in \mathbb{C} 1\}$ (`mem_range_unitizationToOnePoint_nat_iff`).
-/

public section

open CStarAlgebra Filter Set Topology
open scoped BoundedContinuousFunction ComplexOrder ComplexStarModule CStarAlgebra ENNReal
  Matrix NNReal OnePoint ZeroAtInfty

namespace Papers.arxiv_2604_02117

open scoped PointwiseOrder

private lemma norm_dyadic_complex (m : ℕ) :
    ‖((2 : ℝ)⁻¹ ^ (m + 1) : ℂ)‖ = (2 : ℝ)⁻¹ ^ (m + 1) := by
  have h : ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) = (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma dyadic_complex_add (j m : ℕ) :
    ((2 : ℝ)⁻¹ ^ (j + m + 1) : ℂ) =
      ((2 : ℝ)⁻¹ ^ m : ℂ) * ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) := by
  rw [show j + m + 1 = m + (j + 1) by omega, pow_add]

section IdealAtInfinity

/-- The ideal at infinity `I_∞ = {f | f ∞ = 0}` inside `C(OnePoint ℕ, M_N(ℂ))`. -/
def quantizedIdealInfty (N : ℕ) :
    NonUnitalStarSubalgebra ℂ C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) where
  carrier := {f | f ∞ = 0}
  zero_mem' := rfl
  add_mem' {f g} hf hg := by dsimp at hf hg ⊢; simp [hf, hg]
  mul_mem' {f g} hf hg := by dsimp at hf hg ⊢; simp [hf, hg]
  smul_mem' c {f} hf := by dsimp at hf ⊢; simp [hf]
  star_mem' {f} hf := by dsimp at hf ⊢; simp [hf]

/-- Membership characterization for `quantizedIdealInfty N`. -/
@[simp, grind =]
theorem mem_quantizedIdealInfty_iff (N : ℕ)
    {f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)} :
    f ∈ quantizedIdealInfty N ↔ f ∞ = 0 := by rfl

/-- `quantizedIdealInfty N` coincides with the range of `zeroAtInftyToOnePoint ℕ (M_N(ℂ))`. -/
theorem quantizedIdealInfty_eq_range_zeroAtInftyToOnePoint (N : ℕ) :
    quantizedIdealInfty N =
      (zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)).range := by
  ext f
  simp only [mem_quantizedIdealInfty_iff, NonUnitalStarAlgHom.mem_range]
  refine ⟨fun hf ↦ ⟨f.toZeroAtInfty, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · ext x; induction x using OnePoint.rec <;> simp [hf]
  · rw [← hg]; simp

/-- Decomposition characterization of the minimal unitization inside `C(OnePoint ℕ, M_N(ℂ))`:
`f` lies in the range of `unitizationToOnePoint` iff `f - const (f ∞) ∈ I_∞` and `f ∞ ∈ ℂ 1`. -/
theorem mem_range_unitizationToOnePoint_nat_iff (N : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    f ∈ Set.range (unitizationToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)) ↔
      (f - ContinuousMap.const (OnePoint ℕ) (f ∞) ∈ quantizedIdealInfty N ∧
        ∃ α : ℂ, f ∞ = α • (1 : CStarMatrix (Fin N) (Fin N) ℂ)) := by
  rw [range_unitizationToOnePoint]
  exact ⟨fun h ↦ ⟨by simp, h⟩, fun h ↦ h.2⟩

end IdealAtInfinity

section FiltrationHelpers

private noncomputable def onePointFiltration (B : Type*) [CStarAlgebra B] :
    ℕ → StarSubalgebra ℂ C(OnePoint ℕ, B)
  | 0 => ⊥
  | m + 1 =>
    { carrier := {f | ∀ k ≥ m, f (k : OnePoint ℕ) = f (m : OnePoint ℕ)}
      mul_mem' := fun {f g} hf hg k hk ↦ by dsimp at hf hg ⊢; simp [hf k hk, hg k hk]
      add_mem' := fun {f g} hf hg k hk ↦ by dsimp at hf hg ⊢; simp [hf k hk, hg k hk]
      algebraMap_mem' := fun _ _ _ ↦ rfl
      star_mem' := fun {f} hf k hk ↦ by dsimp at hf ⊢; simp [hf k hk] }

private lemma mem_onePointFiltration_succ_infty {B : Type*} [CStarAlgebra B] {m : ℕ}
    {f : C(OnePoint ℕ, B)} (hf : f ∈ onePointFiltration B (m + 1)) :
    f ∞ = f (m : OnePoint ℕ) :=
  tendsto_nhds_unique ((OnePoint.continuous_iff_from_nat f).mp f.continuous)
    (tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦ hf k hk)

private lemma finiteDimensional_onePointFiltration {B : Type*} [CStarAlgebra B]
    [FiniteDimensional ℂ B] (n : ℕ) : FiniteDimensional ℂ (onePointFiltration B n) := by
  cases n with
  | zero =>
    change FiniteDimensional ℂ (⊥ : StarSubalgebra ℂ C(OnePoint ℕ, B))
    have htop : (⊤ : Submodule ℂ (⊥ : StarSubalgebra ℂ C(OnePoint ℕ, B))) =
        Submodule.span ℂ {(1 : _)} := by
      symm; rw [Submodule.eq_top_iff']; rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hx
      exact Submodule.mem_span_singleton.mpr
        ⟨c, Subtype.ext (Algebra.algebraMap_eq_smul_one c).symm⟩
    exact Module.finite_def.mpr (htop ▸ Submodule.fg_span (Set.finite_singleton _))
  | succ m =>
    let e : (Fin (m + 1) → B) ≃ₗ[ℂ] onePointFiltration B (m + 1) :=
      { toFun := fun v ↦
          ⟨{ toFun := OnePoint.rec (v ⟨m, Nat.lt_succ_self m⟩) fun k ↦
               v ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩
             continuous_toFun := (OnePoint.continuous_iff_from_nat _).mpr <|
               tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦ by
                 change v ⟨min k m, _⟩ = v ⟨m, _⟩; simp [Nat.min_eq_right hk] },
           fun k hk ↦ by change v ⟨min k m, _⟩ = v ⟨min m m, _⟩; simp [Nat.min_eq_right hk]⟩
        invFun := fun f i ↦ f.1 (i.1 : OnePoint ℕ)
        left_inv := fun v ↦ by
          ext i; change v ⟨min i.1 m, _⟩ = v i; simp [Nat.min_eq_left (Nat.lt_succ_iff.mp i.2)]
        right_inv := fun f ↦ Subtype.ext <| ContinuousMap.ext fun x ↦ by
          induction x using OnePoint.rec with
          | infty => exact (mem_onePointFiltration_succ_infty f.2).symm
          | coe k =>
            change f.1 ((min k m : ℕ) : OnePoint ℕ) = f.1 (k : OnePoint ℕ)
            by_cases hkm : k < m
            · rw [Nat.min_eq_left hkm.le]
            · rw [Nat.min_eq_right (not_lt.mp hkm)]; exact (f.2 k (not_lt.mp hkm)).symm
        map_add' := fun _ _ ↦ Subtype.ext <| ContinuousMap.ext fun x ↦ by
          induction x using OnePoint.rec <;> rfl
        map_smul' := fun _ _ ↦ Subtype.ext <| ContinuousMap.ext fun x ↦ by
          induction x using OnePoint.rec <;> rfl }
    exact Module.Finite.equiv e

private lemma monotone_onePointFiltration (B : Type*) [CStarAlgebra B] :
    Monotone (onePointFiltration B) := by
  intro a b hab f hf
  cases a with
  | zero =>
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hf
    exact (onePointFiltration B b).algebraMap_mem c
  | succ m =>
    cases b with
    | zero => omega
    | succ n =>
      have hmn : m ≤ n := Nat.succ_le_succ_iff.mp hab
      intro k hk; exact (hf k (hmn.trans hk)).trans (hf n hmn).symm

private lemma dense_iUnion_onePointFiltration (B : Type*) [CStarAlgebra B] :
    Dense (⋃ n : ℕ, (onePointFiltration B n : Set C(OnePoint ℕ, B))) := by
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp
    ((OnePoint.continuous_iff_from_nat f).mp f.continuous) (ε / 2) (by positivity)
  let g : C(OnePoint ℕ, B) :=
    { toFun := OnePoint.rec (f ∞) fun k ↦ if k < m then f (k : OnePoint ℕ) else f ∞
      continuous_toFun := (OnePoint.continuous_iff_from_nat _).mpr <|
        tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦ by
          change (if k < m then f (k : OnePoint ℕ) else f ∞) = f ∞; simp [not_lt.mpr hk] }
  have hg : g ∈ onePointFiltration B (m + 1) := fun k hk ↦ by
    change (if k < m then f (k : OnePoint ℕ) else f ∞) =
      (if m < m then f (m : OnePoint ℕ) else f ∞); simp [not_lt.mpr hk]
  have hdist : dist g f < ε := by
    rw [dist_eq_norm]
    refine ((ContinuousMap.norm_le (g - f) (by positivity : 0 ≤ ε / 2)).mpr fun x ↦ ?_).trans_lt
      (by linarith)
    induction x using OnePoint.rec with
    | infty => change ‖f ∞ - f ∞‖ ≤ ε / 2; simp [le_of_lt (by positivity : 0 < ε / 2)]
    | coe k =>
      change ‖(if k < m then f (k : OnePoint ℕ) else f ∞) - f (k : OnePoint ℕ)‖ ≤ ε / 2
      split_ifs with hkm
      · simp [le_of_lt (by positivity : 0 < ε / 2)]
      · rw [norm_sub_rev, ← dist_eq_norm]; exact (hm k (not_lt.mp hkm)).le
  exact ⟨g, hdist, Set.mem_iUnion.mpr ⟨m + 1, hg⟩⟩

end FiltrationHelpers

section QuantizedFiltrations

/-- The finite-dimensional AF filtration `C_n^N` on `C(OnePoint ℕ, M_N(ℂ))`: `0 ↦ ℂ 1` and
`m + 1 ↦ {f | ∀ k ≥ m, f k = f m}`. -/
noncomputable def quantizedFiltration (N : ℕ) :
    ℕ → StarSubalgebra ℂ C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) :=
  onePointFiltration (CStarMatrix (Fin N) (Fin N) ℂ)

/-- At stage `0`, `quantizedFiltration N 0` is the scalar subalgebra `⊥` (`ℂ 1`). -/
theorem quantizedFiltration_zero (N : ℕ) : quantizedFiltration N 0 = ⊥ := by rfl

/-- Membership characterization for `quantizedFiltration N (m + 1)`. -/
theorem mem_quantizedFiltration_succ_iff (N m : ℕ)
    {f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)} :
    f ∈ quantizedFiltration N (m + 1) ↔
      ∀ k ≥ m, f (k : OnePoint ℕ) = f (m : OnePoint ℕ) := by rfl

/-- Any function in `quantizedFiltration N (m + 1)` takes value `f m` at `∞`. -/
theorem mem_quantizedFiltration_succ_infty {N m : ℕ}
    {f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)}
    (hf : f ∈ quantizedFiltration N (m + 1)) :
    f ∞ = f (m : OnePoint ℕ) :=
  mem_onePointFiltration_succ_infty hf

/-- Each stage `quantizedFiltration N n` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalQuantizedFiltration (N n : ℕ) :
    FiniteDimensional ℂ (quantizedFiltration N n) :=
  have : FiniteDimensional ℂ (CStarMatrix (Fin N) (Fin N) ℂ) :=
    Module.Finite.equiv
      (CStarMatrix.ofMatrixL (m := Fin N) (n := Fin N) (A := ℂ)).toLinearEquiv
  finiteDimensional_onePointFiltration n

/-- The filtration `quantizedFiltration N` is monotone. -/
theorem monotone_quantizedFiltration (N : ℕ) : Monotone (quantizedFiltration N) :=
  monotone_onePointFiltration (CStarMatrix (Fin N) (Fin N) ℂ)

/-- The union of `quantizedFiltration N n` over `n : ℕ` is norm-dense in
`C(OnePoint ℕ, M_N(ℂ))`. -/
theorem dense_iUnion_quantizedFiltration (N : ℕ) :
    Dense (⋃ n : ℕ,
      (quantizedFiltration N n : Set C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ))) :=
  dense_iUnion_onePointFiltration (CStarMatrix (Fin N) (Fin N) ℂ)

/-- The scalar (`N = 1`) AF filtration `C_n` on `C(OnePoint ℕ, ℂ)`. -/
noncomputable def quantizedScalarFiltration : ℕ → StarSubalgebra ℂ C(OnePoint ℕ, ℂ) :=
  onePointFiltration ℂ

/-- At stage `0`, `quantizedScalarFiltration 0` is `⊥` (`ℂ 1`). -/
theorem quantizedScalarFiltration_zero : quantizedScalarFiltration 0 = ⊥ := by rfl

/-- Membership characterization for `quantizedScalarFiltration (m + 1)`. -/
theorem mem_quantizedScalarFiltration_succ_iff (m : ℕ) {f : C(OnePoint ℕ, ℂ)} :
    f ∈ quantizedScalarFiltration (m + 1) ↔
      ∀ k ≥ m, f (k : OnePoint ℕ) = f (m : OnePoint ℕ) := by rfl

/-- Any function in `quantizedScalarFiltration (m + 1)` takes value `f m` at `∞`. -/
theorem mem_quantizedScalarFiltration_succ_infty {m : ℕ} {f : C(OnePoint ℕ, ℂ)}
    (hf : f ∈ quantizedScalarFiltration (m + 1)) :
    f ∞ = f (m : OnePoint ℕ) :=
  mem_onePointFiltration_succ_infty hf

/-- In the scalar case `N = 1`, `C_1 = ℂ 1 = C_0`. -/
theorem quantizedScalarFiltration_one_eq_bot : quantizedScalarFiltration 1 = ⊥ := by
  refine le_antisymm (fun f hf ↦ ?_) bot_le
  rw [StarSubalgebra.mem_bot]
  refine ⟨f ((0 : ℕ) : OnePoint ℕ), ContinuousMap.ext fun x ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty => exact (mem_quantizedScalarFiltration_succ_infty hf).symm
  | coe k => exact (hf k (Nat.zero_le k)).symm

/-- Each stage `quantizedScalarFiltration n` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalQuantizedScalarFiltration (n : ℕ) :
    FiniteDimensional ℂ (quantizedScalarFiltration n) :=
  finiteDimensional_onePointFiltration n

/-- The scalar filtration `quantizedScalarFiltration` is monotone. -/
theorem monotone_quantizedScalarFiltration : Monotone quantizedScalarFiltration :=
  monotone_onePointFiltration ℂ

/-- The union of `quantizedScalarFiltration n` over `n : ℕ` is norm-dense in `C(OnePoint ℕ, ℂ)`.
-/
theorem dense_iUnion_quantizedScalarFiltration :
    Dense (⋃ n : ℕ, (quantizedScalarFiltration n : Set C(OnePoint ℕ, ℂ))) :=
  dense_iUnion_onePointFiltration ℂ

end QuantizedFiltrations

section CondExpHelpers

private lemma summable_norm_tailTerms {B : Type*} [CStarAlgebra B] (m : ℕ)
    (f : C(OnePoint ℕ, B)) :
    Summable (fun j : ℕ ↦ ‖((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f ((m + j : ℕ) : OnePoint ℕ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (summable_half_pow_succ.mul_right ‖f‖)
  rw [norm_smul, norm_dyadic_complex]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)

private lemma summable_tailTerms {B : Type*} [CStarAlgebra B] (m : ℕ)
    (f : C(OnePoint ℕ, B)) :
    Summable (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f ((m + j : ℕ) : OnePoint ℕ)) :=
  (summable_norm_tailTerms m f).of_norm

private noncomputable def tailAvg {B : Type*} [CStarAlgebra B] (m : ℕ)
    (f : C(OnePoint ℕ, B)) : B :=
  ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f ((m + j : ℕ) : OnePoint ℕ)

private lemma norm_tailAvg_le {B : Type*} [CStarAlgebra B] (m : ℕ) (f : C(OnePoint ℕ, B)) :
    ‖tailAvg m f‖ ≤ ‖f‖ := by
  refine (norm_tsum_le_tsum_norm (summable_norm_tailTerms m f)).trans ?_
  have hle : ∑' j : ℕ, ‖((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f ((m + j : ℕ) : OnePoint ℕ)‖ ≤
      ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * ‖f‖ :=
    (summable_norm_tailTerms m f).tsum_le_tsum (fun j ↦ by
      rw [norm_smul, norm_dyadic_complex]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity))
      (summable_half_pow_succ.mul_right ‖f‖)
  exact hle.trans_eq (by rw [tsum_mul_right, tsum_half_pow_succ, one_mul])

private noncomputable def tailCondExp (B : Type*) [CStarAlgebra B] (m : ℕ) :
    C(OnePoint ℕ, B) →L[ℂ] C(OnePoint ℕ, B) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := OnePoint.rec (tailAvg m f) fun k ↦
            if k < m then f (k : OnePoint ℕ) else tailAvg m f
          continuous_toFun := (OnePoint.continuous_iff_from_nat _).mpr <|
            tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦ by
              change (if k < m then f (k : OnePoint ℕ) else tailAvg m f) = tailAvg m f
              simp [not_lt.mpr hk] }
      map_add' := fun f g ↦ ContinuousMap.ext fun x ↦ by
        have hadd : tailAvg m (f + g) = tailAvg m f + tailAvg m g := by
          simp only [tailAvg, ContinuousMap.add_apply, smul_add]
          exact (summable_tailTerms m f).tsum_add (summable_tailTerms m g)
        induction x using OnePoint.rec with
        | infty => exact hadd
        | coe k =>
          change (if k < m then (f + g) (k : OnePoint ℕ) else tailAvg m (f + g)) =
            (if k < m then f (k : OnePoint ℕ) else tailAvg m f) +
              (if k < m then g (k : OnePoint ℕ) else tailAvg m g)
          split_ifs <;> simp [hadd]
      map_smul' := fun c f ↦ ContinuousMap.ext fun x ↦ by
        have hsmul : tailAvg m (c • f) = c • tailAvg m f := by
          simp only [tailAvg, ContinuousMap.smul_apply]
          have hcomm : (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) •
              (c • f ((m + j : ℕ) : OnePoint ℕ))) =
              fun j : ℕ ↦ c • (((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) •
                f ((m + j : ℕ) : OnePoint ℕ)) := funext fun j ↦ smul_comm _ _ _
          rw [hcomm]
          exact ((c • ContinuousLinearMap.id ℂ B).map_tsum (summable_tailTerms m f)).symm
        induction x using OnePoint.rec with
        | infty => exact hsmul
        | coe k =>
          change (if k < m then (c • f) (k : OnePoint ℕ) else tailAvg m (c • f)) =
            c • (if k < m then f (k : OnePoint ℕ) else tailAvg m f)
          split_ifs <;> simp [hsmul] }
    1 fun f ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
      induction x using OnePoint.rec with
      | infty => exact norm_tailAvg_le m f
      | coe k =>
        change ‖if k < m then f (k : OnePoint ℕ) else tailAvg m f‖ ≤ ‖f‖
        split_ifs
        · exact f.norm_coe_le_norm _
        · exact norm_tailAvg_le m f

private lemma tailCondExp_mem {B : Type*} [CStarAlgebra B] (m : ℕ) (f : C(OnePoint ℕ, B)) :
    tailCondExp B m f ∈ onePointFiltration B (m + 1) := fun k hk ↦ by
  change (if k < m then f (k : OnePoint ℕ) else tailAvg m f) =
    (if m < m then f (m : OnePoint ℕ) else tailAvg m f)
  simp [not_lt.mpr hk]

private lemma tailCondExp_eq_self_of_mem {B : Type*} [CStarAlgebra B] (m : ℕ)
    {f : C(OnePoint ℕ, B)} (hf : f ∈ onePointFiltration B (m + 1)) :
    tailCondExp B m f = f := by
  have havg : tailAvg m f = f (m : OnePoint ℕ) := by
    have hconst : (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f ((m + j : ℕ) : OnePoint ℕ)) =
        fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f (m : OnePoint ℕ) :=
      funext fun j ↦ by rw [hf (m + j) (Nat.le_add_right m j)]
    have hsum : (∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f (m : OnePoint ℕ)) =
        (∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ)) • f (m : OnePoint ℕ) :=
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (f (m : OnePoint ℕ))).map_tsum
        summable_complex_half_pow_succ).symm
    rw [tailAvg, hconst, hsum, tsum_complex_half_pow_succ, one_smul]
  refine ContinuousMap.ext fun x ↦ ?_
  induction x using OnePoint.rec with
  | infty => exact havg.trans (mem_onePointFiltration_succ_infty hf).symm
  | coe k =>
    change (if k < m then f (k : OnePoint ℕ) else tailAvg m f) = f (k : OnePoint ℕ)
    split_ifs with hkm
    · rfl
    · exact havg.trans (hf k (not_lt.mp hkm)).symm

private noncomputable def unitizedTraceProj {B : Type*} [CStarAlgebra B] [PartialOrder B]
    (τ : C(OnePoint ℕ, B) →P[ℂ] ℂ) (hτ_norm : ‖(τ : C(OnePoint ℕ, B) →L[ℂ] ℂ)‖ ≤ 1) :
    C(OnePoint ℕ, B) →L[ℂ] C(OnePoint ℕ, B) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ τ f • (1 : C(OnePoint ℕ, B))
      map_add' := fun f g ↦ by simp [add_smul]
      map_smul' := fun c f ↦ by simp [smul_smul] }
    1 fun f ↦ by
      change ‖τ f • (1 : C(OnePoint ℕ, B))‖ ≤ 1 * ‖f‖
      have h1 : ‖(1 : C(OnePoint ℕ, B))‖ ≤ 1 := by
        by_cases hnt : Nontrivial C(OnePoint ℕ, B)
        · exact CStarRing.norm_one.le
        · rw [not_nontrivial_iff_subsingleton] at hnt
          rw [Subsingleton.elim (1 : C(OnePoint ℕ, B)) 0, norm_zero]; exact zero_le_one
      rw [one_mul, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans
        (((τ : C(OnePoint ℕ, B) →L[ℂ] ℂ).le_opNorm f).trans
          (mul_le_of_le_one_left (norm_nonneg _) hτ_norm))

private lemma tailCondExp_inner_eq {B : Type*} [CStarAlgebra B]
    (φ : B →L[ℂ] ℂ) (τ : C(OnePoint ℕ, B) →L[ℂ] ℂ)
    (hτ : ∀ g, τ g = ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) : ℂ) * φ (g (k : OnePoint ℕ)))
    (hs : ∀ g : C(OnePoint ℕ, B),
      Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ (k + 1) : ℂ) * φ (g (k : OnePoint ℕ))))
    (m : ℕ) (f : C(OnePoint ℕ, B)) {b : C(OnePoint ℕ, B)}
    (hb : b ∈ onePointFiltration B (m + 1)) :
    τ (star b * tailCondExp B m f) = τ (star b * f) := by
  rw [hτ, hτ, ← (hs _).sum_add_tsum_nat_add m, ← (hs _).sum_add_tsum_nat_add m]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    change ((2 : ℝ)⁻¹ ^ (k + 1) : ℂ) * φ (star (b (k : OnePoint ℕ)) *
      (if k < m then f (k : OnePoint ℕ) else tailAvg m f)) = _
    simp [Finset.mem_range.mp hk]
  · have htail_l : (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ (j + m + 1) : ℂ) *
        φ ((star b * tailCondExp B m f) ((j + m : ℕ) : OnePoint ℕ))) = fun j : ℕ ↦
        ((2 : ℝ)⁻¹ ^ m : ℂ) * (((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) *
          φ (star (b (m : OnePoint ℕ)) * tailAvg m f)) := by
      ext j
      have hval : (tailCondExp B m f) ((j + m : ℕ) : OnePoint ℕ) = tailAvg m f := by
        change (if j + m < m then f ((j + m : ℕ) : OnePoint ℕ) else tailAvg m f) = _
        simp [not_lt.mpr (Nat.le_add_left m j)]
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply]
      rw [dyadic_complex_add j m, hb (j + m) (Nat.le_add_left m j), hval, mul_assoc]
    let ψ : B →L[ℂ] ℂ := φ.comp (ContinuousLinearMap.mul ℂ B (star (b (m : OnePoint ℕ))))
    have hψ : ψ (tailAvg m f) = ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1) : ℂ) *
        φ (star (b (m : OnePoint ℕ)) * f ((m + i : ℕ) : OnePoint ℕ)) := by
      rw [tailAvg, ψ.map_tsum (summable_tailTerms m f)]
      refine tsum_congr fun i ↦ ?_
      change φ (star (b (m : OnePoint ℕ)) *
        (((2 : ℝ)⁻¹ ^ (i + 1) : ℂ) • f ((m + i : ℕ) : OnePoint ℕ))) = _
      rw [mul_smul_comm, map_smul, smul_eq_mul]
    have htail_r : (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ (j + m + 1) : ℂ) *
        φ ((star b * f) ((j + m : ℕ) : OnePoint ℕ))) = fun j : ℕ ↦
        ((2 : ℝ)⁻¹ ^ m : ℂ) * (((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) *
          φ (star (b (m : OnePoint ℕ)) * f ((m + j : ℕ) : OnePoint ℕ))) := by
      ext j; simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply]
      rw [dyadic_complex_add j m, hb (j + m) (Nat.le_add_left m j), Nat.add_comm j m, mul_assoc]
    rw [htail_l, htail_r, tsum_mul_left, tsum_mul_left, tsum_mul_right,
      tsum_complex_half_pow_succ, one_mul]
    exact congrArg (((2 : ℝ)⁻¹ ^ m : ℂ) * ·) hψ

private lemma onePointCondExp_mem {B : Type*} [CStarAlgebra B] [PartialOrder B]
    (τ : C(OnePoint ℕ, B) →P[ℂ] ℂ) (E : ℕ → C(OnePoint ℕ, B) →L[ℂ] C(OnePoint ℕ, B))
    (hE0 : ∀ f, E 0 f = τ f • 1) (hES : ∀ m, E (m + 1) = tailCondExp B m)
    (n : ℕ) (f : C(OnePoint ℕ, B)) : E n f ∈ onePointFiltration B n := by
  cases n with
  | zero => rw [hE0]; exact StarSubalgebra.mem_bot.mpr ⟨τ f, Algebra.algebraMap_eq_smul_one _⟩
  | succ m => rw [hES]; exact tailCondExp_mem m f

private lemma onePointCondExp_eq_self {B : Type*} [CStarAlgebra B] [PartialOrder B]
    (τ : C(OnePoint ℕ, B) →P[ℂ] ℂ) (hτ_one : τ 1 = 1)
    (E : ℕ → C(OnePoint ℕ, B) →L[ℂ] C(OnePoint ℕ, B))
    (hE0 : ∀ f, E 0 f = τ f • 1) (hES : ∀ m, E (m + 1) = tailCondExp B m)
    (n : ℕ) {f : C(OnePoint ℕ, B)} (hf : f ∈ onePointFiltration B n) : E n f = f := by
  cases n with
  | zero =>
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hf
    rw [hE0, Algebra.algebraMap_eq_smul_one, map_smul, hτ_one, smul_eq_mul, mul_one]
  | succ m => rw [hES]; exact tailCondExp_eq_self_of_mem m hf

private lemma onePointCondExp_eq_afCondExp {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (φ : B →L[ℂ] ℂ) (τ : C(OnePoint ℕ, B) →P[ℂ] ℂ)
    (hτ_faith : IsFaithfulTrace τ) (hτ_one : τ 1 = 1)
    (hτ : ∀ g, τ g = ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) : ℂ) * φ (g (k : OnePoint ℕ)))
    (hs : ∀ g : C(OnePoint ℕ, B),
      Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ (k + 1) : ℂ) * φ (g (k : OnePoint ℕ))))
    (E : ℕ → C(OnePoint ℕ, B) →L[ℂ] C(OnePoint ℕ, B))
    (hE0 : ∀ f, E 0 f = τ f • 1) (hES : ∀ m, E (m + 1) = tailCondExp B m)
    (n : ℕ) [hfin : FiniteDimensional ℂ (onePointFiltration B n)] :
    E n = afCondExp τ hτ_faith.2 (onePointFiltration B n) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  cases n with
  | zero =>
    rw [hE0]
    exact (afCondExp_eq_smul_one_of_eq_bot τ hτ_faith.2 (onePointFiltration B 0) rfl hτ_one f).symm
  | succ m =>
    rw [hES]
    refine afCondExp_eq_of_mem_of_inner τ hτ_faith.2 (onePointFiltration B (m + 1))
      (tailCondExp_mem m f) fun b hb ↦ tailCondExp_inner_eq φ τ hτ hs m f hb

/-- Explicit conditional expectation `E_n^N` on `C(OnePoint ℕ, M_N(ℂ))`: `0 ↦ f ↦ ω^N(f) • 1`
and `m + 1` leaves `k < m` untouched while averaging `k ≥ m` to `∑' j, 2⁻¹ ^ (j + 1) • f (m + j)`.
-/
noncomputable def quantizedCondExp (N : ℕ) [NeZero N] :
    ℕ → C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ]
      C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)
  | 0 => unitizedTraceProj (quantizedUnitizedTrace N) (by rw [opNorm_quantizedUnitizedTrace N])
  | m + 1 => tailCondExp (CStarMatrix (Fin N) (Fin N) ℂ) m

/-- Evaluation of `quantizedCondExp N 0`. -/
@[simp]
theorem quantizedCondExp_zero_apply (N : ℕ) [NeZero N]
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedCondExp N 0 f = quantizedUnitizedTrace N f • 1 := by rfl

/-- Evaluation of `quantizedCondExp N (m + 1)` at `k < m`. -/
@[simp]
theorem quantizedCondExp_succ_apply_lt (N : ℕ) [NeZero N] (m : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) {k : ℕ} (hk : k < m) :
    quantizedCondExp N (m + 1) f (k : OnePoint ℕ) = f (k : OnePoint ℕ) := by
  change (if k < m then f (k : OnePoint ℕ) else tailAvg m f) = f (k : OnePoint ℕ); simp [hk]

/-- Evaluation of `quantizedCondExp N (m + 1)` at `k ≥ m`. -/
@[simp]
theorem quantizedCondExp_succ_apply_ge (N : ℕ) [NeZero N] (m : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) {k : ℕ} (hk : m ≤ k) :
    quantizedCondExp N (m + 1) f (k : OnePoint ℕ) =
      ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f ((m + j : ℕ) : OnePoint ℕ) := by
  change (if k < m then f (k : OnePoint ℕ) else tailAvg m f) = tailAvg m f; simp [not_lt.mpr hk]

/-- Evaluation of `quantizedCondExp N (m + 1)` at `∞`. -/
@[simp]
theorem quantizedCondExp_succ_apply_infty (N : ℕ) [NeZero N] (m : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedCondExp N (m + 1) f ∞ =
      ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) • f ((m + j : ℕ) : OnePoint ℕ) := by rfl

/-- `quantizedCondExp N n f` belongs to `quantizedFiltration N n`. -/
theorem quantizedCondExp_mem (N : ℕ) [NeZero N] (n : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedCondExp N n f ∈ quantizedFiltration N n :=
  onePointCondExp_mem (quantizedUnitizedTrace N) (quantizedCondExp N)
    (quantizedCondExp_zero_apply N) (fun _ ↦ rfl) n f

/-- `quantizedCondExp N n` fixes every element of `quantizedFiltration N n`. -/
theorem quantizedCondExp_eq_self_of_mem (N : ℕ) [NeZero N] (n : ℕ)
    {f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)} (hf : f ∈ quantizedFiltration N n) :
    quantizedCondExp N n f = f :=
  onePointCondExp_eq_self (quantizedUnitizedTrace N) (quantizedUnitizedTrace_one N)
    (quantizedCondExp N) (quantizedCondExp_zero_apply N) (fun _ ↦ rfl) n hf

/-- `quantizedCondExp N n` coincides with the `ω^N`-orthogonal projection `afCondExp` onto
`quantizedFiltration N n`. -/
theorem quantizedCondExp_eq_afCondExp (N : ℕ) [NeZero N] (n : ℕ) :
    quantizedCondExp N n =
      afCondExp (quantizedUnitizedTrace N) (isFaithfulTrace_quantizedUnitizedTrace N).2
        (quantizedFiltration N n) :=
  onePointCondExp_eq_afCondExp (normMatrixTrace N : CStarMatrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ)
    (quantizedUnitizedTrace N) (isFaithfulTrace_quantizedUnitizedTrace N)
    (quantizedUnitizedTrace_one N) (quantizedUnitizedTrace_apply N)
    (summable_quantizedUnitizedTrace_terms N) (quantizedCondExp N)
    (quantizedCondExp_zero_apply N) (fun _ ↦ rfl) n
    (hfin := instFiniteDimensionalQuantizedFiltration N n)

/-- `quantizedCondExp N n` preserves `star`. -/
theorem quantizedCondExp_star (N : ℕ) [NeZero N] (n : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedCondExp N n (star f) = star (quantizedCondExp N n f) := by
  rw [quantizedCondExp_eq_afCondExp]
  exact afCondExp_star (quantizedUnitizedTrace N) (isFaithfulTrace_quantizedUnitizedTrace N)
    (quantizedFiltration N n) f

/-- `quantizedCondExp N n` preserves the trace `quantizedUnitizedTrace N`. -/
theorem quantizedCondExp_map_trace (N : ℕ) [NeZero N] (n : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedUnitizedTrace N (quantizedCondExp N n f) = quantizedUnitizedTrace N f := by
  rw [quantizedCondExp_eq_afCondExp]
  exact afCondExp_map_trace (quantizedUnitizedTrace N)
    (isFaithfulTrace_quantizedUnitizedTrace N).2 (quantizedFiltration N n) f

/-- Explicit scalar (`N = 1`) conditional expectation `E_n` on `C(OnePoint ℕ, ℂ)`. -/
noncomputable def quantizedScalarCondExp : ℕ → C(OnePoint ℕ, ℂ) →L[ℂ] C(OnePoint ℕ, ℂ)
  | 0 => unitizedTraceProj quantizedScalarUnitizedTrace
      (by rw [opNorm_quantizedScalarUnitizedTrace])
  | m + 1 => tailCondExp ℂ m

/-- Evaluation of `quantizedScalarCondExp 0`. -/
@[simp]
theorem quantizedScalarCondExp_zero_apply (f : C(OnePoint ℕ, ℂ)) :
    quantizedScalarCondExp 0 f = quantizedScalarUnitizedTrace f • 1 := by rfl

/-- Evaluation of `quantizedScalarCondExp (m + 1)` at `k < m`. -/
@[simp]
theorem quantizedScalarCondExp_succ_apply_lt (m : ℕ) (f : C(OnePoint ℕ, ℂ))
    {k : ℕ} (hk : k < m) :
    quantizedScalarCondExp (m + 1) f (k : OnePoint ℕ) = f (k : OnePoint ℕ) := by
  change (if k < m then f (k : OnePoint ℕ) else tailAvg m f) = f (k : OnePoint ℕ); simp [hk]

/-- Evaluation of `quantizedScalarCondExp (m + 1)` at `k ≥ m`. -/
@[simp]
theorem quantizedScalarCondExp_succ_apply_ge (m : ℕ) (f : C(OnePoint ℕ, ℂ))
    {k : ℕ} (hk : m ≤ k) :
    quantizedScalarCondExp (m + 1) f (k : OnePoint ℕ) =
      ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) * f ((m + j : ℕ) : OnePoint ℕ) := by
  change (if k < m then f (k : OnePoint ℕ) else tailAvg m f) = _
  simp [not_lt.mpr hk, tailAvg, smul_eq_mul]

/-- Evaluation of `quantizedScalarCondExp (m + 1)` at `∞`. -/
@[simp]
theorem quantizedScalarCondExp_succ_apply_infty (m : ℕ) (f : C(OnePoint ℕ, ℂ)) :
    quantizedScalarCondExp (m + 1) f ∞ =
      ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1) : ℂ) * f ((m + j : ℕ) : OnePoint ℕ) := by
  change tailAvg m f = _; simp [tailAvg, smul_eq_mul]

/-- `quantizedScalarCondExp n f` belongs to `quantizedScalarFiltration n`. -/
theorem quantizedScalarCondExp_mem (n : ℕ) (f : C(OnePoint ℕ, ℂ)) :
    quantizedScalarCondExp n f ∈ quantizedScalarFiltration n :=
  onePointCondExp_mem quantizedScalarUnitizedTrace quantizedScalarCondExp
    quantizedScalarCondExp_zero_apply (fun _ ↦ rfl) n f

/-- `quantizedScalarCondExp n` fixes every element of `quantizedScalarFiltration n`. -/
theorem quantizedScalarCondExp_eq_self_of_mem (n : ℕ) {f : C(OnePoint ℕ, ℂ)}
    (hf : f ∈ quantizedScalarFiltration n) : quantizedScalarCondExp n f = f :=
  onePointCondExp_eq_self quantizedScalarUnitizedTrace quantizedScalarUnitizedTrace_one
    quantizedScalarCondExp quantizedScalarCondExp_zero_apply (fun _ ↦ rfl) n hf

/-- `quantizedScalarCondExp n` coincides with the `ω`-orthogonal projection `afCondExp` onto
`quantizedScalarFiltration n`. -/
theorem quantizedScalarCondExp_eq_afCondExp (n : ℕ) :
    quantizedScalarCondExp n =
      afCondExp quantizedScalarUnitizedTrace
        isFaithfulTrace_quantizedScalarUnitizedTrace.2 (quantizedScalarFiltration n) :=
  onePointCondExp_eq_afCondExp (ContinuousLinearMap.id ℂ ℂ) quantizedScalarUnitizedTrace
    isFaithfulTrace_quantizedScalarUnitizedTrace quantizedScalarUnitizedTrace_one
    quantizedScalarUnitizedTrace_apply summable_quantizedScalarUnitizedTrace_terms
    quantizedScalarCondExp quantizedScalarCondExp_zero_apply (fun _ ↦ rfl) n
    (hfin := instFiniteDimensionalQuantizedScalarFiltration n)

/-- `quantizedScalarCondExp n` preserves `star`. -/
theorem quantizedScalarCondExp_star (n : ℕ) (f : C(OnePoint ℕ, ℂ)) :
    quantizedScalarCondExp n (star f) = star (quantizedScalarCondExp n f) := by
  rw [quantizedScalarCondExp_eq_afCondExp]
  exact afCondExp_star quantizedScalarUnitizedTrace
    isFaithfulTrace_quantizedScalarUnitizedTrace (quantizedScalarFiltration n) f

/-- `quantizedScalarCondExp n` preserves the scalar trace `quantizedScalarUnitizedTrace`. -/
theorem quantizedScalarCondExp_map_trace (n : ℕ) (f : C(OnePoint ℕ, ℂ)) :
    quantizedScalarUnitizedTrace (quantizedScalarCondExp n f) = quantizedScalarUnitizedTrace f := by
  rw [quantizedScalarCondExp_eq_afCondExp]
  exact afCondExp_map_trace quantizedScalarUnitizedTrace
    isFaithfulTrace_quantizedScalarUnitizedTrace.2 (quantizedScalarFiltration n) f

/-- In the scalar case `N = 1`, `E_0 = E_1`. -/
theorem quantizedScalarCondExp_zero_eq_one :
    quantizedScalarCondExp 0 = quantizedScalarCondExp 1 := by
  ext f x
  induction x using OnePoint.rec with
  | infty => simp [quantizedScalarUnitizedTrace_apply]
  | coe k =>
    rw [quantizedScalarCondExp_succ_apply_ge 0 f (Nat.zero_le k), quantizedScalarCondExp_zero_apply]
    simp [quantizedScalarUnitizedTrace_apply]

private lemma dense_comapLip_onePointFiltration {B : Type*} [CStarAlgebra B]
    (E : ℕ → C(OnePoint ℕ, B) →L[ℂ] C(OnePoint ℕ, B))
    (hE_star : ∀ n f, E n (star f) = star (E n f))
    (hE_self : ∀ n f, f ∈ onePointFiltration B n → E n f = f)
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) :
    Dense ((comapLip (afExtendedLipSeminorm E hE_star β)
      (unitizationToOnePoint ℕ B)).lipschitzSubmodule : Set C₀(ℕ, B)⁺¹) := by
  rw [Metric.dense_iff]; intro x ε hε
  have hlim : Tendsto (fun k : ℕ ↦ ‖x.snd k‖) atTop (𝓝 0) := by
    simpa [cocompact_eq_atTop] using (tendsto_zero_iff_norm_tendsto_zero.mp x.snd.zero_at_infty')
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
  let fm : C₀(ℕ, B) :=
    { toFun := fun k ↦ if k < m then x.snd k else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := tendsto_nhds.mpr fun U _ h0U ↦ by
        filter_upwards [(Set.finite_lt_nat m).isCompact.compl_mem_cocompact] with k hk
        have hkm : ¬ k < m := by simpa using hk
        simpa [hkm] using h0U }
  let y : C₀(ℕ, B)⁺¹ := Unitization.mk (x.fst, fm)
  have hyx_eq : y - x = ((fm - x.snd : C₀(ℕ, B)) : C₀(ℕ, B)⁺¹) := by ext <;> simp [y]
  have hdist : dist y x < ε := by
    rw [dist_eq_norm, hyx_eq, Unitization.norm_inr, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine ((BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε / 2)).mpr fun k ↦
      ?_).trans_lt (by linarith)
    change ‖(if k < m then x.snd k else 0) - x.snd k‖ ≤ ε / 2
    split_ifs with hkm
    · rw [sub_self, norm_zero]; positivity
    · rw [zero_sub, norm_neg]; simpa [Real.dist_eq] using (hm k (not_lt.mp hkm)).le
  let g := unitizationToOnePoint ℕ B y
  have hg_mem : g ∈ onePointFiltration B (m + 1) := fun k hk ↦ by
    have hkm : ¬ k < m := not_lt.mpr hk; simp [g, y, fm, hkm]
  let bnd : ℕ → ℝ≥0 := fun n ↦
    ⟨(β n)⁻¹ * ‖g - E n g‖, mul_nonneg (inv_nonneg.mpr (hβ_pos n).le) (norm_nonneg _)⟩
  let M : ℝ≥0 := (Finset.range (m + 1)).sup bnd
  have hL_lt : comapLip (afExtendedLipSeminorm E hE_star β) (unitizationToOnePoint ℕ B) y < ⊤ := by
    rw [comapLip_apply, afExtendedLipSeminorm_apply]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.coe_lt_top (r := M))
    rcases lt_or_ge n (m + 1) with hn | hn
    · change ENNReal.ofReal (bnd n : ℝ) ≤ (M : ℝ≥0∞)
      rw [ENNReal.ofReal_coe_nnreal]
      exact ENNReal.coe_le_coe.mpr (Finset.le_sup (f := bnd) (Finset.mem_range.mpr hn))
    · rw [hE_self n g (monotone_onePointFiltration B hn hg_mem), sub_self, norm_zero, mul_zero,
        ENNReal.ofReal_zero]
      exact bot_le
  exact ⟨y, hdist, hL_lt⟩

private lemma isUnitalCQMS_onePoint {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B]
    (τ : C(OnePoint ℕ, B) →P[ℂ] ℂ) (hτ_faith : IsFaithfulTrace τ) (hτ_one : τ 1 = 1)
    (hF_fin : ∀ n, FiniteDimensional ℂ (onePointFiltration B n))
    (E : ℕ → C(OnePoint ℕ, B) →L[ℂ] C(OnePoint ℕ, B))
    (hE_star : ∀ n f, E n (star f) = star (E n f))
    (hE_eq : ∀ n, E n = afCondExp τ hτ_faith.2 (onePointFiltration B n))
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsUnitalCompactQuantumMetricSpace (afExtendedLipSeminorm E hE_star β) := by
  have heq : afExtendedLipSeminorm E hE_star β =
      afExtendedLipSeminorm
        (fun n ↦ afCondExp τ hτ_faith.2 (onePointFiltration B n))
        (fun n f ↦ afCondExp_star τ hτ_faith (onePointFiltration B n) f) β := by
    ext f; simp [afExtendedLipSeminorm_apply, hE_eq]
  rw [heq]
  exact isUnitalCompactQuantumMetricSpace_af_trace (onePointFiltration B) hF_fin rfl
    (monotone_onePointFiltration B) (dense_iUnion_onePointFiltration B) τ hτ_faith hτ_one
    β hβ_pos hβ_tend

private lemma isQuantumLipschitzTriple_onePoint {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Nontrivial B]
    (E : ℕ → C(OnePoint ℕ, B) →L[ℂ] C(OnePoint ℕ, B))
    (hE_star : ∀ n f, E n (star f) = star (E n f))
    (hE_self : ∀ n f, f ∈ onePointFiltration B n → E n f = f)
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n)
    (hL_cqms : IsUnitalCompactQuantumMetricSpace (afExtendedLipSeminorm E hE_star β)) :
    IsQuantumLipschitzTriple
      (comapLip (afExtendedLipSeminorm E hE_star β) (unitizationToOnePoint ℕ B))
      (scalarZeroAtInftySubalgebra ℕ B) := by
  have hcomap : IsUnitalCompactQuantumMetricSpace
      (comapLip (afExtendedLipSeminorm E hE_star β) (unitizationToOnePoint ℕ B)) :=
    isUnitalCompactQuantumMetricSpace_comapLip hL_cqms isometry_unitizationToOnePoint
      (dense_comapLip_onePointFiltration E hE_star hE_self β hβ_pos)
  exact ⟨⟨hcomap.isLipschitzPair, isClosed_scalarZeroAtInftySubalgebra,
    isMulCommutative_scalarZeroAtInftySubalgebra,
    containsApproximateUnit_scalarZeroAtInftySubalgebra⟩, hcomap.isCompactQuantumMetric⟩

/-- The ambient AF extended Lip-seminorm `L_β^N` on `C(OnePoint ℕ, M_N(ℂ))`. -/
noncomputable def quantizedAmbientLipSeminorm (N : ℕ) [NeZero N] (β : ℕ → ℝ) :
    ExtendedLipSeminorm C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) :=
  afExtendedLipSeminorm (quantizedCondExp N) (quantizedCondExp_star N) β

/-- Definitional unfolding of `quantizedAmbientLipSeminorm`. -/
theorem quantizedAmbientLipSeminorm_def (N : ℕ) [NeZero N] (β : ℕ → ℝ) :
    quantizedAmbientLipSeminorm N β =
      afExtendedLipSeminorm (quantizedCondExp N) (quantizedCondExp_star N) β := by rfl

/-- Evaluation formula for `quantizedAmbientLipSeminorm`. -/
@[simp, grind =]
theorem quantizedAmbientLipSeminorm_apply (N : ℕ) [NeZero N] (β : ℕ → ℝ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedAmbientLipSeminorm N β f =
      ⨆ n : ℕ, ENNReal.ofReal ((β n)⁻¹ * ‖f - quantizedCondExp N n f‖) := by rfl

/-- The pullback extended Lip-seminorm `L_β^N` on the minimal unitization `C₀(ℕ, M_N(ℂ))⁺¹`. -/
noncomputable def quantizedLipSeminorm (N : ℕ) [NeZero N] (β : ℕ → ℝ) :
    ExtendedLipSeminorm C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)⁺¹ :=
  comapLip (quantizedAmbientLipSeminorm N β)
    (unitizationToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ))

/-- Definitional unfolding of `quantizedLipSeminorm`. -/
theorem quantizedLipSeminorm_def (N : ℕ) [NeZero N] (β : ℕ → ℝ) :
    quantizedLipSeminorm N β =
      comapLip (quantizedAmbientLipSeminorm N β)
        (unitizationToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)) := by rfl

/-- Evaluation formula for `quantizedLipSeminorm`. -/
@[simp, grind =]
theorem quantizedLipSeminorm_apply (N : ℕ) [NeZero N] (β : ℕ → ℝ)
    (x : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)⁺¹) :
    quantizedLipSeminorm N β x =
      quantizedAmbientLipSeminorm N β
        (unitizationToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ) x) := by rfl

/-- `(C(OnePoint ℕ, M_N(ℂ)), quantizedAmbientLipSeminorm N β)` is a unital compact quantum
metric space whenever `β n > 0` and `β n → 0`. -/
theorem isUnitalCompactQuantumMetricSpace_quantizedAmbient (N : ℕ) [NeZero N]
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsUnitalCompactQuantumMetricSpace (quantizedAmbientLipSeminorm N β) :=
  isUnitalCQMS_onePoint (quantizedUnitizedTrace N) (isFaithfulTrace_quantizedUnitizedTrace N)
    (quantizedUnitizedTrace_one N) (fun n ↦ instFiniteDimensionalQuantizedFiltration N n)
    (quantizedCondExp N) (quantizedCondExp_star N) (quantizedCondExp_eq_afCondExp N)
    β hβ_pos hβ_tend

/-- `(C₀(ℕ, M_N(ℂ)), quantizedLipSeminorm N β, C₀(ℕ, ℂ 1))` is a quantum Lipschitz triple. -/
theorem isQuantumLipschitzTriple_quantized (N : ℕ) [NeZero N]
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsQuantumLipschitzTriple (quantizedLipSeminorm N β)
      (scalarZeroAtInftySubalgebra ℕ (CStarMatrix (Fin N) (Fin N) ℂ)) :=
  have : Nontrivial (CStarMatrix (Fin N) (Fin N) ℂ) :=
    nontrivial_of_ne 1 0 fun h ↦ by simpa using congrArg (normMatrixTrace N) h
  isQuantumLipschitzTriple_onePoint (quantizedCondExp N) (quantizedCondExp_star N)
    (fun n _ hf ↦ quantizedCondExp_eq_self_of_mem N n hf) β hβ_pos
    (isUnitalCompactQuantumMetricSpace_quantizedAmbient N β hβ_pos hβ_tend)

/-- The density space `densitySpace (quantizedTrace N)` is totally bounded under the quantum
metric induced by `quantizedLipSeminorm N β`. -/
theorem totallyBounded_quantized_quantumDensityMetricSpace (N : ℕ) [NeZero N]
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    @TotallyBounded (densitySpace (quantizedTrace N))
      (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
        (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace Set.univ :=
  totallyBounded_quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
    (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)

/-- The scalar (`N = 1`) ambient AF extended Lip-seminorm `L_β` on `C(OnePoint ℕ, ℂ)`. -/
noncomputable def quantizedScalarAmbientLipSeminorm (β : ℕ → ℝ) :
    ExtendedLipSeminorm C(OnePoint ℕ, ℂ) :=
  afExtendedLipSeminorm quantizedScalarCondExp quantizedScalarCondExp_star β

/-- Definitional unfolding of `quantizedScalarAmbientLipSeminorm`. -/
theorem quantizedScalarAmbientLipSeminorm_def (β : ℕ → ℝ) :
    quantizedScalarAmbientLipSeminorm β =
      afExtendedLipSeminorm quantizedScalarCondExp quantizedScalarCondExp_star β := by rfl

/-- Evaluation formula for `quantizedScalarAmbientLipSeminorm`. -/
@[simp, grind =]
theorem quantizedScalarAmbientLipSeminorm_apply (β : ℕ → ℝ) (f : C(OnePoint ℕ, ℂ)) :
    quantizedScalarAmbientLipSeminorm β f =
      ⨆ n : ℕ, ENNReal.ofReal ((β n)⁻¹ * ‖f - quantizedScalarCondExp n f‖) := by rfl

/-- The scalar (`N = 1`) pullback extended Lip-seminorm `L_β` on `C₀(ℕ, ℂ)⁺¹`. -/
noncomputable def quantizedScalarLipSeminorm (β : ℕ → ℝ) : ExtendedLipSeminorm C₀(ℕ, ℂ)⁺¹ :=
  comapLip (quantizedScalarAmbientLipSeminorm β) (unitizationToOnePoint ℕ ℂ)

/-- Definitional unfolding of `quantizedScalarLipSeminorm`. -/
theorem quantizedScalarLipSeminorm_def (β : ℕ → ℝ) :
    quantizedScalarLipSeminorm β =
      comapLip (quantizedScalarAmbientLipSeminorm β) (unitizationToOnePoint ℕ ℂ) := by rfl

/-- Evaluation formula for `quantizedScalarLipSeminorm`. -/
@[simp, grind =]
theorem quantizedScalarLipSeminorm_apply (β : ℕ → ℝ) (x : C₀(ℕ, ℂ)⁺¹) :
    quantizedScalarLipSeminorm β x =
      quantizedScalarAmbientLipSeminorm β (unitizationToOnePoint ℕ ℂ x) := by rfl

/-- `(C(OnePoint ℕ, ℂ), quantizedScalarAmbientLipSeminorm β)` is a unital compact quantum metric
space whenever `β n > 0` and `β n → 0`. -/
theorem isUnitalCompactQuantumMetricSpace_quantizedScalarAmbient
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsUnitalCompactQuantumMetricSpace (quantizedScalarAmbientLipSeminorm β) :=
  isUnitalCQMS_onePoint quantizedScalarUnitizedTrace
    isFaithfulTrace_quantizedScalarUnitizedTrace quantizedScalarUnitizedTrace_one
    (fun n ↦ instFiniteDimensionalQuantizedScalarFiltration n)
    quantizedScalarCondExp quantizedScalarCondExp_star quantizedScalarCondExp_eq_afCondExp
    β hβ_pos hβ_tend

/-- `(C₀(ℕ, ℂ), quantizedScalarLipSeminorm β, C₀(ℕ, ℂ 1))` is a quantum Lipschitz triple. -/
theorem isQuantumLipschitzTriple_quantizedScalar
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsQuantumLipschitzTriple (quantizedScalarLipSeminorm β) (scalarZeroAtInftySubalgebra ℕ ℂ) :=
  isQuantumLipschitzTriple_onePoint quantizedScalarCondExp quantizedScalarCondExp_star
    (fun n _ hf ↦ quantizedScalarCondExp_eq_self_of_mem n hf) β hβ_pos
    (isUnitalCompactQuantumMetricSpace_quantizedScalarAmbient β hβ_pos hβ_tend)

/-- The scalar density space `densitySpace quantizedScalarTrace` is totally bounded under the
quantum metric induced by `quantizedScalarLipSeminorm β`. -/
theorem totallyBounded_quantizedScalar_quantumDensityMetricSpace
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    @TotallyBounded (densitySpace quantizedScalarTrace)
      (quantumDensityMetricSpace isFaithfulTrace_quantizedScalarTrace
        (isQuantumLipschitzTriple_quantizedScalar β hβ_pos hβ_tend)).toUniformSpace Set.univ :=
  totallyBounded_quantumDensityMetricSpace isFaithfulTrace_quantizedScalarTrace
    (isQuantumLipschitzTriple_quantizedScalar β hβ_pos hβ_tend)

end CondExpHelpers

end Papers.arxiv_2604_02117
