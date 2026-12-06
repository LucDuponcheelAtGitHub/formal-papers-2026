module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Murphy, "Karhunen Loève Expansions
   of Hilbert Space-Valued Random Elements", arXiv:2604.12042 (v1),
   https://arxiv.org/abs/2604.12042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2604_12042.OptimalTruncation

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Vector Field KLE Truncation vs Component-wise KLE Truncation

Formalizes Section 3 (*Example: A Vector Field KLE (Japanese Mortality Data)*) of Trajan Murphy's
*Karhunen Loève Expansions of Hilbert Space-Valued Random Elements* (`arXiv:2604.12042v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_12042.VecFieldSpace`: canonical vector-field sequence Hilbert space
  $\ell^2(\mathcal{I}, \mathbb{R}^Q)$.
- `Papers.arxiv_2604_12042.coordProj`, `Papers.arxiv_2604_12042.coordIncl`: coordinate
  projections and isometric coordinate inclusions between $\ell^2(\mathcal{I}, \mathbb{R}^Q)$ and
  $\ell^2(\mathcal{I})$.
- `Papers.arxiv_2604_12042.vComp`, `Papers.arxiv_2604_12042.componentWiseTruncation`,
  `Papers.arxiv_2604_12042.componentWiseSubspace`,
  `Papers.arxiv_2604_12042.vectorFieldTruncation`: component-wise and vector-field KL
  truncations and the $(Q R_0)$-dimensional component-wise subspace.
- `Papers.arxiv_2604_12042.vectorFieldTruncation_mse_le`,
  `Papers.arxiv_2604_12042.vectorFieldTruncation_relError_le`: mean-squared and relative squared
  error optimality of the $(Q R_0)$-term vector-field KL truncation over the $R_0$-term
  component-wise KL truncation.
- `Papers.arxiv_2604_12042.japaneseMortality_strict_suboptimality`: explicit $\mathcal{I} =
  \mathrm{Fin}\, 111$, $Q = 5$, $R_0 = 1$ correlated random vector field where component-wise KL
  truncation incurs strictly larger mean-squared and relative squared error than vector-field KL
  truncation.

## Source correspondence

- `Example.tex`:
  - Equation (3) (Component-wise KLE, line 18): `vComp`, `componentWiseTruncation`,
    `componentWiseTruncation_eq_sum_comp`, `componentWiseSubspace`,
    `componentWiseTruncation_sub_expectation_eq_starProjection`
  - Equation (4) (Vector-field KL, line 32) and optimality comparison (lines 32–39):
    `vectorFieldTruncation`, `vectorFieldTruncation_mse_le`, `vectorFieldTruncation_relError_le`,
    `japaneseMortality_strict_suboptimality`

## Formalization notes

None in the mathematical inequality $\|v - \tilde{v}_{R_0}\|_{L^2}^2 \le \|v - v_{R_0}\|_{L^2}^2$
of Section 3 (note a minor prose inversion in the sentence immediately following that display in
`Example.tex` line 38, where the two quotients are verbally swapped before reiterating that the
component-wise expansion is suboptimal).
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2604_12042

open scoped KLE

section VectorFieldKLE

/-- The vector-field sequence Hilbert space $\ell^2(\mathcal{I}, \mathbb{R}^Q)$ of square-summable
$\mathbb{R}^Q$-valued sequences on $\mathcal{I}$. -/
abbrev VecFieldSpace (I : Type*) (Q : ℕ) : Type _ :=
  lp (fun _ : I ↦ EuclideanSpace ℝ (Fin Q)) 2

private theorem memℓp_coordProj {I : Type*} {Q : ℕ} (q : Fin Q) (x : VecFieldSpace I Q) :
    Memℓp (fun i : I ↦ (x i).ofLp q) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hx : Summable (fun i : I ↦ ‖x i‖ ^ 2) := by
    have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp x)
    simpa [Real.rpow_two] using h
  have hgoal : Summable (fun i : I ↦ ‖(x i).ofLp q‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (x i) q) 2) hx
  simpa [Real.rpow_two] using hgoal

/-- Coordinate projection $\pi_q : \ell^2(\mathcal{I}, \mathbb{R}^Q) \to_L \ell^2(\mathcal{I})$
extracting the $q$-th spatial/prefecture component. -/
noncomputable def coordProj (I : Type*) (Q : ℕ) (q : Fin Q) :
    VecFieldSpace I Q →L[ℝ] lp (fun _ : I ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ (x i).ofLp q, memℓp_coordProj q x⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
    1
    fun x ↦ by
      rw [one_mul]
      let fx : lp (fun _ : I ↦ ℝ) 2 := ⟨fun i ↦ (x i).ofLp q, memℓp_coordProj q x⟩
      change ‖fx‖ ≤ ‖x‖
      rw [← sq_le_sq₀ (norm_nonneg fx) (norm_nonneg x),
        ← real_inner_self_eq_norm_sq fx, ← real_inner_self_eq_norm_sq x,
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      have hs1 : Summable (fun i : I ↦ ⟪fx i, fx i⟫_ℝ) := by
        have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp fx)
        simpa [real_inner_self_eq_norm_sq, Real.rpow_two] using h
      have hs2 : Summable (fun i : I ↦ ⟪x i, x i⟫_ℝ) := by
        have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp x)
        simpa [real_inner_self_eq_norm_sq, Real.rpow_two] using h
      refine hs1.tsum_le_tsum (fun i ↦ ?_) hs2
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (x i) q) 2

/-- Pointwise evaluation formula for `coordProj`. -/
@[simp]
theorem coordProj_apply {I : Type*} {Q : ℕ} (q : Fin Q) (x : VecFieldSpace I Q) (i : I) :
    coordProj I Q q x i = (x i).ofLp q := by
  rfl

private theorem euclideanSingle_ofLp {Q : ℕ} (q q' : Fin Q) (a : ℝ) :
    (EuclideanSpace.single q a).ofLp q' = if q' = q then a else 0 :=
  PiLp.single_apply 2 ℝ q a q'

private theorem norm_euclideanSingle {Q : ℕ} (q : Fin Q) (a : ℝ) :
    ‖EuclideanSpace.single q a‖ = ‖a‖ :=
  PiLp.norm_single 2 (fun _ : Fin Q ↦ ℝ) q a

private theorem memℓp_coordIncl {I : Type*} {Q : ℕ} (q : Fin Q) (f : lp (fun _ : I ↦ ℝ) 2) :
    Memℓp (fun i : I ↦ EuclideanSpace.single q (f i)) 2 := by
  rw [← memℓp_norm_iff]
  have hnorm : (fun i : I ↦ ‖EuclideanSpace.single q (f i)‖) = fun i : I ↦ ‖f i‖ := by
    ext i
    exact norm_euclideanSingle q (f i)
  rw [hnorm, memℓp_norm_iff]
  exact lp.memℓp f

/-- Isometric coordinate inclusion $\iota_q : \ell^2(\mathcal{I}) \to_{\ell i}
\ell^2(\mathcal{I}, \mathbb{R}^Q)$ sending $f \mapsto f \mathbf{e}_q$. -/
noncomputable def coordIncl (I : Type*) (Q : ℕ) (q : Fin Q) :
    lp (fun _ : I ↦ ℝ) 2 →ₗᵢ[ℝ] VecFieldSpace I Q where
  toFun f := ⟨fun i ↦ EuclideanSpace.single q (f i), memℓp_coordIncl q f⟩
  map_add' f g := Subtype.ext (funext fun i ↦ PiLp.single_add 2 q)
  map_smul' c f := Subtype.ext (funext fun i ↦ by
    ext q'
    simp [mul_ite, mul_zero])
  norm_map' f := by
    let gf : VecFieldSpace I Q := ⟨fun i ↦ EuclideanSpace.single q (f i), memℓp_coordIncl q f⟩
    change ‖gf‖ = ‖f‖
    rw [← sq_eq_sq₀ (norm_nonneg gf) (norm_nonneg f),
      ← real_inner_self_eq_norm_sq gf, ← real_inner_self_eq_norm_sq f,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1 with i
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact congrArg (· ^ 2) (norm_euclideanSingle q (f i))

/-- Pointwise evaluation formula for `coordIncl`. -/
@[simp]
theorem coordIncl_apply {I : Type*} {Q : ℕ} (q : Fin Q) (f : lp (fun _ : I ↦ ℝ) 2) (i : I) :
    coordIncl I Q q f i = EuclideanSpace.single q (f i) := by
  rfl

/-- Projecting onto the $q$-th coordinate after including into the $q$-th coordinate is the
identity on $\ell^2(\mathcal{I})$. -/
@[simp]
theorem coordProj_coordIncl_self {I : Type*} {Q : ℕ} (q : Fin Q) (f : lp (fun _ : I ↦ ℝ) 2) :
    coordProj I Q q (coordIncl I Q q f) = f := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [coordProj_apply, coordIncl_apply, euclideanSingle_ofLp,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

/-- Projecting onto coordinate $q$ after including into a distinct coordinate $q' \ne q$ gives
zero. -/
theorem coordProj_coordIncl_of_ne {I : Type*} {Q : ℕ} {q q' : Fin Q} (hne : q ≠ q')
    (f : lp (fun _ : I ↦ ℝ) 2) :
    coordProj I Q q (coordIncl I Q q' f) = 0 := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [coordProj_apply, coordIncl_apply, euclideanSingle_ofLp,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
  rfl

/-- Mutual orthogonality and isometric inner-product preservation of `coordIncl` across
coordinates. -/
theorem inner_coordIncl {I : Type*} {Q : ℕ} (q q' : Fin Q) (f g : lp (fun _ : I ↦ ℝ) 2) :
    ⟪coordIncl I Q q f, coordIncl I Q q' g⟫_ℝ = if q = q' then ⟪f, g⟫_ℝ else 0 := by
  by_cases hqq : q = q'
  · subst hqq
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    exact (coordIncl I Q q).inner_map_map f g
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hqq h), lp.inner_eq_tsum]
    have hzero : ∀ i : I, ⟪(coordIncl I Q q f) i, (coordIncl I Q q' g) i⟫_ℝ = 0 := fun i ↦ by
      rw [coordIncl_apply, coordIncl_apply, EuclideanSpace.inner_single_right,
        euclideanSingle_ofLp, ite_eq_right_iff.mpr fun h ↦ False.elim (hqq h.symm),
        map_zero, mul_zero]
    simp_rw [hzero]
    exact tsum_zero

/-- Coordinate decomposition $x = \sum_{q < Q} (\pi_q x) \mathbf{e}_q$ in
$\ell^2(\mathcal{I}, \mathbb{R}^Q)$. -/
theorem sum_coordIncl_coordProj {I : Type*} {Q : ℕ} (x : VecFieldSpace I Q) :
    ∑ q : Fin Q, (coordIncl I Q q).toContinuousLinearMap (coordProj I Q q x) = x := by
  refine Subtype.ext (funext fun i ↦ ?_)
  have hsum_apply : ∀ s : Finset (Fin Q),
      ((∑ q ∈ s, (coordIncl I Q q).toContinuousLinearMap (coordProj I Q q x)) :
        VecFieldSpace I Q) i =
        ∑ q ∈ s, ((coordIncl I Q q).toContinuousLinearMap (coordProj I Q q x)) i := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum_apply Finset.univ]
  ext q'
  have hofLp : ∀ s : Finset (Fin Q),
      (∑ q ∈ s, ((coordIncl I Q q).toContinuousLinearMap (coordProj I Q q x)) i).ofLp q' =
        ∑ q ∈ s, (((coordIncl I Q q).toContinuousLinearMap (coordProj I Q q x)) i).ofLp q' := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
  rw [hofLp Finset.univ]
  have hterm : ∀ q : Fin Q,
      (((coordIncl I Q q).toContinuousLinearMap (coordProj I Q q x)) i).ofLp q' =
        if q' = q then (x i).ofLp q else 0 := fun q ↦
    euclideanSingle_ofLp q q' ((x i).ofLp q)
  simp_rw [hterm]
  simp

private theorem inner_coordIncl_left {I : Type*} {Q : ℕ} (q : Fin Q)
    (φ : lp (fun _ : I ↦ ℝ) 2) (x : VecFieldSpace I Q) :
    ⟪coordIncl I Q q φ, x⟫_ℝ = ⟪φ, coordProj I Q q x⟫_ℝ := by
  conv_lhs => rw [← sum_coordIncl_coordProj x]
  rw [inner_sum]
  have hterm : ∀ q' : Fin Q,
      ⟪coordIncl I Q q φ, (coordIncl I Q q').toContinuousLinearMap (coordProj I Q q' x)⟫_ℝ =
        if q = q' then ⟪φ, coordProj I Q q' x⟫_ℝ else 0 := fun q' ↦
    inner_coordIncl q q' φ (coordProj I Q q' x)
  simp_rw [hterm]
  simp

private theorem expectationLp_compLp {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsFiniteMeasure P] (T : E →L[ℝ] F) (u : Ω →₂[P] E) :
    expectationLp (T.compLp u) = T (expectationLp u) := by
  rw [expectationLp_def, expectationLp_def, integral_congr_ae (T.coeFn_compLp u)]
  exact ContinuousLinearMap.integral_comp_comm T ((Lp.memLp u).integrable one_le_two)

private theorem compLp_constLp {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsFiniteMeasure P] (T : E →L[ℝ] F) (x : E) :
    T.compLp (constLp P x) = constLp P (T x) := by
  ext1
  filter_upwards [T.coeFn_compLp (constLp P x), coeFn_constLp x, coeFn_constLp (P := P) (T x)]
    with ω h1 h2 h3
  rw [h1, h2, h3]

private theorem compLp_rankLp_local {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} (T : E →L[ℝ] F) (Y : Ω →₂[P] ℝ) (φ : E) :
    T.compLp (rankLp Y φ) = rankLp Y (T φ) := by
  ext1
  filter_upwards [T.coeFn_compLp (rankLp Y φ), coeFn_rankLp Y φ, coeFn_rankLp Y (T φ)]
    with ω h1 h2 h3
  rw [h1, h2, h3, map_smul]

private theorem compLp_sub_op {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} (A B : E →L[ℝ] F) (u : Ω →₂[P] E) :
    (A - B).compLp u = A.compLp u - B.compLp u := by
  ext1
  filter_upwards [(A - B).coeFn_compLp u, Lp.coeFn_sub (A.compLp u) (B.compLp u),
    A.coeFn_compLp u, B.coeFn_compLp u] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, sub_apply, h3, h4]

private theorem compLp_finset_sum_op {Ω ι E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} (s : Finset ι) (T : ι → E →L[ℝ] F) (u : Ω →₂[P] E) :
    (∑ i ∈ s, T i).compLp u = ∑ i ∈ s, (T i).compLp u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ext1
    filter_upwards [(0 : E →L[ℝ] F).coeFn_compLp u, Lp.coeFn_zero F 2 P] with ω h1 h2
    rw [h1, h2]
    rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext1
    filter_upwards [(T a + ∑ i ∈ s, T i).coeFn_compLp u,
      Lp.coeFn_add ((T a).compLp u) ((∑ i ∈ s, T i).compLp u),
      (T a).coeFn_compLp u, (∑ i ∈ s, T i).coeFn_compLp u] with ω h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, add_apply, h3, h4]

/-- The $q$-th scalar-field component $v^q = \pi_q \circ v \in L^2(\Omega, \ell^2(\mathcal{I}))$
of a random vector field $v \in L^2(\Omega, \ell^2(\mathcal{I}, \mathbb{R}^Q))$. -/
noncomputable def vComp {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : ℕ}
    (v : Ω →₂[P] VecFieldSpace I Q) (q : Fin Q) :
    Ω →₂[P] lp (fun _ : I ↦ ℝ) 2 :=
  (coordProj I Q q).compLp v

/-- Definitional formula for `vComp`. -/
theorem vComp_def {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : ℕ}
    (v : Ω →₂[P] VecFieldSpace I Q) (q : Fin Q) :
    vComp v q = (coordProj I Q q).compLp v := by
  rfl

section WithProbSpace

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℕ}

/-- Component-wise $R_0$-term KL truncation
$v_{R_0} = \mathbb{E}(v) + \sum_{q < Q} \sum_{r < R_0} \lambda_{q, r}^{1/2} Y_{q, r}
(\phi_{q, r} \mathbf{e}_q)$ in $L^2(\Omega, \ell^2(\mathcal{I}, \mathbb{R}^Q))$. -/
noncomputable def componentWiseTruncation (v : Ω →₂[P] VecFieldSpace I Q)
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    Ω →₂[P] VecFieldSpace I Q :=
  constLp P (expectationLp v) +
    ∑ q : Fin Q,
      ∑ r ∈ (Finset.range R₀).subtype (fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank),
        Real.sqrt ((Kq q).eigval r) •
          rankLp ((Kq q).stoch r) (coordIncl I Q q ((Kq q).basis r))

/-- Definitional formula for `componentWiseTruncation`. -/
theorem componentWiseTruncation_def (v : Ω →₂[P] VecFieldSpace I Q)
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    componentWiseTruncation v Kq R₀ =
      constLp P (expectationLp v) +
        ∑ q : Fin Q,
          ∑ r ∈ (Finset.range R₀).subtype (fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank),
            Real.sqrt ((Kq q).eigval r) •
              rankLp ((Kq q).stoch r) (coordIncl I Q q ((Kq q).basis r)) := by
  rfl

/-- Equivalence between the centered-sum formula and the component-sum formula
$\sum_{q < Q} (\mathbb{E}(v^q) + \sum_{r < R_0} \lambda_{q, r}^{1/2} Y_{q, r} \phi_{q, r})
\mathbf{e}_q$ of Equation (3) (`Example.tex`, line 18). -/
theorem componentWiseTruncation_eq_sum_comp (v : Ω →₂[P] VecFieldSpace I Q)
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    componentWiseTruncation v Kq R₀ =
      ∑ q : Fin Q, (coordIncl I Q q).toContinuousLinearMap.compLp
        (constLp P (expectationLp (vComp v q)) +
          ∑ r ∈ (Finset.range R₀).subtype (fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank),
            Real.sqrt ((Kq q).eigval r) • rankLp ((Kq q).stoch r) ((Kq q).basis r)) := by
  have hexp_sum :
      ∑ q : Fin Q,
          (coordIncl I Q q).toContinuousLinearMap.compLp
            (constLp P (expectationLp (vComp v q))) =
        constLp P (expectationLp v) := by
    have h1 : ∀ q : Fin Q,
        (coordIncl I Q q).toContinuousLinearMap.compLp
            (constLp P (expectationLp (vComp v q))) =
          constLp P ((coordIncl I Q q).toContinuousLinearMap
            (coordProj I Q q (expectationLp v))) := fun q ↦ by
      rw [compLp_constLp, vComp_def, expectationLp_compLp]
    simp_rw [h1, ← map_sum, sum_coordIncl_coordProj]
  rw [componentWiseTruncation_def, ← hexp_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let L := ((coordIncl I Q q).toContinuousLinearMap).compLpL 2 P
  change _ = L (constLp P (expectationLp (vComp v q)) + _)
  rw [map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul]
  exact congrArg (Real.sqrt ((Kq q).eigval r) • ·)
    (compLp_rankLp_local (coordIncl I Q q).toContinuousLinearMap ((Kq q).stoch r)
      ((Kq q).basis r)).symm

/-- Subspace $\mathcal{S} = \mathrm{Span}\{\phi_{q, r} \mathbf{e}_q : q < Q, r < R_0\} \subseteq
\ell^2(\mathcal{I}, \mathbb{R}^Q)$ spanned by the truncated component-wise principal modes. -/
noncomputable def componentWiseSubspace {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    Submodule ℝ (VecFieldSpace I Q) :=
  Submodule.span ℝ
    {w : VecFieldSpace I Q |
      ∃ (q : Fin Q) (r : {r : ℕ // (r : ℕ∞) < (Kq q).rank}),
        r.1 < R₀ ∧ w = coordIncl I Q q ((Kq q).basis r)}

/-- Definitional formula for `componentWiseSubspace`. -/
theorem componentWiseSubspace_def {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    componentWiseSubspace Kq R₀ =
      Submodule.span ℝ
        {w : VecFieldSpace I Q |
          ∃ (q : Fin Q) (r : {r : ℕ // (r : ℕ∞) < (Kq q).rank}),
            r.1 < R₀ ∧ w = coordIncl I Q q ((Kq q).basis r)} := by
  rfl

private abbrev CompModeIdx {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) : Type :=
  Σ q : Fin Q, (Finset.range R₀).subtype (fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank)

private noncomputable def compModeFamily {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) (idx : CompModeIdx Kq R₀) :
    VecFieldSpace I Q :=
  coordIncl I Q idx.1 ((Kq idx.1).basis idx.2.1)

private theorem componentWiseSubspace_eq_span_range {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    componentWiseSubspace Kq R₀ =
      Submodule.span ℝ (Set.range (compModeFamily Kq R₀)) := by
  rw [componentWiseSubspace_def]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_range, Sigma.exists, Subtype.exists,
    Finset.mem_subtype, Finset.mem_range, compModeFamily]
  constructor
  · rintro ⟨q, r, hr_rk, hr_lt, rfl⟩
    exact ⟨q, r, hr_rk, hr_lt, rfl⟩
  · rintro ⟨q, r, hr_rk, hr_lt, rfl⟩
    exact ⟨q, r, hr_rk, hr_lt, rfl⟩

private theorem orthonormal_compModeFamily {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    Orthonormal ℝ (compModeFamily Kq R₀) := by
  rw [orthonormal_iff_ite]
  rintro ⟨q₁, r₁, hr₁⟩ ⟨q₂, r₂, hr₂⟩
  simp only [compModeFamily, inner_coordIncl]
  by_cases hq : q₁ = q₂
  · subst hq
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    rw [(orthonormal_iff_ite.mp (Kq q₁).basis_orthonormal) r₁ r₂]
    by_cases hr : r₁ = r₂
    · subst hr; simp
    · have hne : (⟨q₁, r₁, hr₁⟩ : CompModeIdx Kq R₀) ≠ ⟨q₁, r₂, hr₂⟩ := fun h ↦ by
        injection h with _ h2
        exact hr (congrArg Subtype.val h2)
      simp [hr, hne]
  · have hne : (⟨q₁, r₁, hr₁⟩ : CompModeIdx Kq R₀) ≠ ⟨q₂, r₂, hr₂⟩ :=
      fun h ↦ hq (congrArg Sigma.fst h)
    simp [hq, hne]

/-- The component-wise truncation subspace is finite-dimensional. -/
scoped instance instFiniteDimensionalComponentWiseSubspace {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    FiniteDimensional ℝ (componentWiseSubspace Kq R₀) := by
  rw [componentWiseSubspace_eq_span_range]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The component-wise subspace has dimension at most $Q R_0$. -/
theorem finrank_componentWiseSubspace_le {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    Module.finrank ℝ (componentWiseSubspace Kq R₀) ≤ Q * R₀ := by
  classical
  rw [componentWiseSubspace_eq_span_range,
    finrank_span_eq_card (orthonormal_compModeFamily Kq R₀).linearIndependent,
    Fintype.card_sigma]
  calc ∑ q : Fin Q, Fintype.card ((Finset.range R₀).subtype fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank)
      ≤ ∑ _q : Fin Q, R₀ := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [Fintype.card_coe, Finset.card_subtype]
        exact (Finset.card_filter_le _ _).trans (by simp)
    _ = Q * R₀ := by simp

/-- When every component KLE has rank at least $R_0$, `componentWiseSubspace Kq R₀` has exact
dimension $Q R_0$. -/
theorem finrank_componentWiseSubspace_eq {v : Ω →₂[P] VecFieldSpace I Q}
    (Kq : ∀ q : Fin Q, KLE P (vComp v q)) {R₀ : ℕ}
    (hR₀ : ∀ q : Fin Q, (R₀ : ℕ∞) ≤ (Kq q).rank) :
    Module.finrank ℝ (componentWiseSubspace Kq R₀) = Q * R₀ := by
  classical
  rw [componentWiseSubspace_eq_span_range,
    finrank_span_eq_card (orthonormal_compModeFamily Kq R₀).linearIndependent,
    Fintype.card_sigma]
  have hcard : ∀ q : Fin Q,
      Fintype.card ((Finset.range R₀).subtype fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank) = R₀ :=
    fun q ↦ by
      rw [Fintype.card_coe, Finset.card_subtype, Finset.filter_true_of_mem]
      · simp
      · intro r hr
        rw [Finset.mem_range] at hr
        exact (Nat.cast_lt.mpr hr).trans_le (hR₀ q)
  simp [hcard]

/-- The centered component-wise KL truncation equals the orthogonal projection of
$v - \mathbb{E}(v)$ onto `componentWiseSubspace Kq R₀`. -/
theorem componentWiseTruncation_sub_expectation_eq_starProjection
    (v : Ω →₂[P] VecFieldSpace I Q) (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    componentWiseTruncation v Kq R₀ - constLp P (expectationLp v) =
      (componentWiseSubspace Kq R₀).starProjection.compLp
        (v - constLp P (expectationLp v)) := by
  let S := componentWiseSubspace Kq R₀
  let v₀ := v - constLp P (expectationLp v)
  have hspan : Submodule.span ℝ (Set.range (compModeFamily Kq R₀)) = S :=
    (componentWiseSubspace_eq_span_range Kq R₀).symm
  have hproj_apply : ∀ x : VecFieldSpace I Q,
      S.starProjection x =
        ∑ q : Fin Q,
          ∑ r ∈ ((Finset.range R₀).subtype fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank).attach,
            ⟪(Kq q).basis r.1, coordProj I Q q x⟫_ℝ •
              coordIncl I Q q ((Kq q).basis r.1) := fun x ↦ by
    rw [(orthonormal_compModeFamily Kq R₀).starProjection_apply_eq_sum hspan x,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [compModeFamily, inner_coordIncl_left]
  have hproj_clm : S.starProjection =
      ∑ q : Fin Q,
        ∑ r ∈ ((Finset.range R₀).subtype fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank).attach,
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (coordIncl I Q q ((Kq q).basis r.1))).comp
            ((innerSL ℝ ((Kq q).basis r.1)).comp (coordProj I Q q)) := by
    ext x : 1
    rw [hproj_apply x]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply]
  have hcomp_sum : S.starProjection.compLp v₀ =
      ∑ q : Fin Q,
        ∑ r ∈ (Finset.range R₀).subtype (fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank),
          Real.sqrt ((Kq q).eigval r) •
            rankLp ((Kq q).stoch r) (coordIncl I Q q ((Kq q).basis r)) := by
    rw [hproj_clm, compLp_finset_sum_op (F := VecFieldSpace I Q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [compLp_finset_sum_op (F := VecFieldSpace I Q)]
    rw [← Finset.sum_attach
      (s := (Finset.range R₀).subtype (fun r : ℕ ↦ (r : ℕ∞) < (Kq q).rank))
      (f := fun r ↦ Real.sqrt ((Kq q).eigval r) •
        rankLp ((Kq q).stoch r) (coordIncl I Q q ((Kq q).basis r)))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let φqr := coordIncl I Q q ((Kq q).basis r.1)
    let T₁ : VecFieldSpace I Q →L[ℝ] ℝ := (innerSL ℝ ((Kq q).basis r.1)).comp (coordProj I Q q)
    let T₂ : ℝ →L[ℝ] VecFieldSpace I Q := (ContinuousLinearMap.id ℝ ℝ).smulRight φqr
    have hcomp_v₀ : T₁.compLp v₀ = Real.sqrt ((Kq q).eigval r.1) • (Kq q).stoch r.1 := by
      have h1 : T₁.compLp v₀ =
          (innerSL ℝ ((Kq q).basis r.1)).compLp
            (vComp v q - constLp P (expectationLp (vComp v q))) := by
        have hsub : (coordProj I Q q).compLp v₀ =
            vComp v q - constLp P (expectationLp (vComp v q)) := by
          change ((coordProj I Q q).compLpL 2 P) (v - constLp P (expectationLp v)) = _
          rw [map_sub]
          change (coordProj I Q q).compLp v -
            (coordProj I Q q).compLp (constLp P (expectationLp v)) = _
          rw [compLp_constLp, ← expectationLp_compLp, ← vComp_def]
        rw [← hsub]
        ext1
        filter_upwards [T₁.coeFn_compLp v₀,
          (innerSL ℝ ((Kq q).basis r.1)).coeFn_compLp ((coordProj I Q q).compLp v₀),
          (coordProj I Q q).coeFn_compLp v₀] with ω hω1 hω2 hω3
        rw [hω1, hω2, hω3]
        rfl
      rw [h1, (Kq q).compLp_inner_basis r.1]
    have hstep : (T₂.comp T₁).compLp v₀ = T₂.compLp (T₁.compLp v₀) := by
      ext1
      filter_upwards [(T₂.comp T₁).coeFn_compLp v₀, T₂.coeFn_compLp (T₁.compLp v₀),
        T₁.coeFn_compLp v₀] with ω hω1 hω2 hω3
      rw [hω1, hω2, hω3]
      rfl
    change (T₂.comp T₁).compLp v₀ = _
    rw [hstep, hcomp_v₀]
    change (T₂.compLpL 2 P) (Real.sqrt ((Kq q).eigval r.1) • (Kq q).stoch r.1) = _
    rw [map_smul]
    rfl
  rw [componentWiseTruncation_def, add_sub_cancel_left, hcomp_sum]

/-- Vector-field $(Q R_0)$-term KL truncation
$\tilde{v}_{R_0} = \mathbb{E}(v) + \sum_{r < Q R_0} \tilde{\lambda}_r^{1/2} \tilde{Y}_r
\tilde{\phi}_r$. -/
noncomputable def vectorFieldTruncation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : Ω →₂[P] H) (Kvec : KLE P v) (Q R₀ : ℕ) : Ω →₂[P] H :=
  constLp P (expectationLp v) +
    ∑ r ∈ (Finset.range (Q * R₀)).subtype (fun r : ℕ ↦ (r : ℕ∞) < Kvec.rank),
      Real.sqrt (Kvec.eigval r) • rankLp (Kvec.stoch r) (Kvec.basis r)

/-- Definitional formula for `vectorFieldTruncation`. -/
theorem vectorFieldTruncation_def {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : Ω →₂[P] H) (Kvec : KLE P v) (Q R₀ : ℕ) :
    vectorFieldTruncation v Kvec Q R₀ =
      constLp P (expectationLp v) +
        ∑ r ∈ (Finset.range (Q * R₀)).subtype (fun r : ℕ ↦ (r : ℕ∞) < Kvec.rank),
          Real.sqrt (Kvec.eigval r) • rankLp (Kvec.stoch r) (Kvec.basis r) :=
  by rfl

private theorem sub_eq_id_sub_starProjection_compLp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u w : Ω →₂[P] H) (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (hw : w - constLp P (expectationLp u) =
      S.starProjection.compLp (u - constLp P (expectationLp u))) :
    u - w =
      (ContinuousLinearMap.id ℝ H - S.starProjection).compLp
        (u - constLp P (expectationLp u)) := by
  rw [compLp_sub_op]
  have hid : (ContinuousLinearMap.id ℝ H).compLp (u - constLp P (expectationLp u)) =
      u - constLp P (expectationLp u) := by
    ext1
    filter_upwards [(ContinuousLinearMap.id ℝ H).coeFn_compLp
      (u - constLp P (expectationLp u))] with ω hω
    simpa using hω
  rw [hid, ← hw]
  abel

/-- **Mean-Squared Error Optimality of Vector-Field KL Truncation**: for every random vector field
$v \in L^2(\Omega, \ell^2(\mathcal{I}, \mathbb{R}^Q))$, vector-field KLE `Kvec`, component KLEs
`Kq`, and truncation order $R_0 \in \mathbb{N}$,
$\|v - \tilde{v}_{R_0}\|_{L^2}^2 \le \|v - v_{R_0}\|_{L^2}^2$. -/
theorem vectorFieldTruncation_mse_le (v : Ω →₂[P] VecFieldSpace I Q)
    (Kvec : KLE P v) (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    ‖v - vectorFieldTruncation v Kvec Q R₀‖ ^ 2 ≤
      ‖v - componentWiseTruncation v Kq R₀‖ ^ 2 := by
  obtain ⟨hatt_proj, hatt_res⟩ := optimal_truncation_attained Kvec (Q * R₀)
  have hvec_sub :
      vectorFieldTruncation v Kvec Q R₀ - constLp P (expectationLp v) =
        (Kvec.principalSubspace (Q * R₀)).starProjection.compLp
          (v - constLp P (expectationLp v)) := by
    rw [vectorFieldTruncation_def, add_sub_cancel_left, hatt_proj]
  rw [sub_eq_id_sub_starProjection_compLp v (vectorFieldTruncation v Kvec Q R₀)
      (Kvec.principalSubspace (Q * R₀)) hvec_sub, hatt_res,
    sub_eq_id_sub_starProjection_compLp v (componentWiseTruncation v Kq R₀)
      (componentWiseSubspace Kq R₀)
      (componentWiseTruncation_sub_expectation_eq_starProjection v Kq R₀)]
  exact (optimal_truncation_ineq Kvec (Q * R₀) (componentWiseSubspace Kq R₀)
    (finrank_componentWiseSubspace_le Kq R₀)).2

/-- **Relative Squared Error Optimality of Vector-Field KL Truncation**: when $v \ne 0$,
$\|v - \tilde{v}_{R_0}\|_{L^2}^2 / \|v\|_{L^2}^2 \le
\|v - v_{R_0}\|_{L^2}^2 / \|v\|_{L^2}^2$. -/
theorem vectorFieldTruncation_relError_le {v : Ω →₂[P] VecFieldSpace I Q} (hv : v ≠ 0)
    (Kvec : KLE P v) (Kq : ∀ q : Fin Q, KLE P (vComp v q)) (R₀ : ℕ) :
    ‖v - vectorFieldTruncation v Kvec Q R₀‖ ^ 2 / ‖v‖ ^ 2 ≤
      ‖v - componentWiseTruncation v Kq R₀‖ ^ 2 / ‖v‖ ^ 2 := by
  have _hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact div_le_div_of_nonneg_right (vectorFieldTruncation_mse_le v Kvec Kq R₀) (sq_nonneg ‖v‖)

end WithProbSpace

section JapaneseMortalityWitness

private abbrev JMDΩ : Type := Fin 2 × Fin 2

private noncomputable def jmdMeasure : Measure JMDΩ :=
  (1 / 4 : ℝ≥0∞) • Measure.count

private instance instIsProbabilityMeasureJMD : IsProbabilityMeasure jmdMeasure := by
  refine ⟨?_⟩
  simp only [jmdMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]
  simpa using ENNReal.inv_mul_cancel (a := 4) (by norm_num) (by norm_num)

private def jmdRad0 (ω : JMDΩ) : ℝ := if ω.1 = 0 then 1 else -1
private def jmdRad1 (ω : JMDΩ) : ℝ := if ω.2 = 0 then 1 else -1

private noncomputable abbrev jmdY0 : JMDΩ →₂[jmdMeasure] ℝ :=
  (MemLp.of_discrete (f := jmdRad0)).toLp jmdRad0

private noncomputable abbrev jmdY1 : JMDΩ →₂[jmdMeasure] ℝ :=
  (MemLp.of_discrete (f := jmdRad1)).toLp jmdRad1

private theorem integral_jmdMeasure (f : JMDΩ → ℝ) :
    ∫ ω, f ω ∂jmdMeasure = (1 / 4 : ℝ) * ∑ ω : JMDΩ, f ω := by
  rw [integral_fintype (Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp [Measure.real, jmdMeasure, smul_eq_mul]

private theorem expectationLp_jmdY0 : expectationLp jmdY0 = 0 := by
  rw [expectationLp_def, integral_congr_ae (MemLp.of_discrete (f := jmdRad0)).coeFn_toLp,
    integral_jmdMeasure, Fintype.sum_prod_type]
  simp [jmdRad0, Fin.sum_univ_two]

private theorem expectationLp_jmdY1 : expectationLp jmdY1 = 0 := by
  rw [expectationLp_def, integral_congr_ae (MemLp.of_discrete (f := jmdRad1)).coeFn_toLp,
    integral_jmdMeasure, Fintype.sum_prod_type]
  simp [jmdRad1, Fin.sum_univ_two]

private theorem inner_jmdY0_self : ⟪jmdY0, jmdY0⟫_ℝ = 1 := by
  rw [L2.inner_def]
  have h0 : (jmdY0 : JMDΩ → ℝ) =ᵐ[jmdMeasure] jmdRad0 :=
    (MemLp.of_discrete (f := jmdRad0)).coeFn_toLp
  rw [integral_congr_ae (h0.mono fun ω hω ↦ by rw [hω, RCLike.inner_apply, conj_trivial]),
    integral_jmdMeasure, Fintype.sum_prod_type]
  simp [jmdRad0, Fin.sum_univ_two]
  norm_num

private theorem inner_jmdY1_self : ⟪jmdY1, jmdY1⟫_ℝ = 1 := by
  rw [L2.inner_def]
  have h1 : (jmdY1 : JMDΩ → ℝ) =ᵐ[jmdMeasure] jmdRad1 :=
    (MemLp.of_discrete (f := jmdRad1)).coeFn_toLp
  rw [integral_congr_ae (h1.mono fun ω hω ↦ by rw [hω, RCLike.inner_apply, conj_trivial]),
    integral_jmdMeasure, Fintype.sum_prod_type]
  simp [jmdRad1, Fin.sum_univ_two]
  norm_num

private theorem inner_jmdY0_jmdY1 : ⟪jmdY0, jmdY1⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have h0 : (jmdY0 : JMDΩ → ℝ) =ᵐ[jmdMeasure] jmdRad0 :=
    (MemLp.of_discrete (f := jmdRad0)).coeFn_toLp
  have h1 : (jmdY1 : JMDΩ → ℝ) =ᵐ[jmdMeasure] jmdRad1 :=
    (MemLp.of_discrete (f := jmdRad1)).coeFn_toLp
  rw [integral_congr_ae ((h0.and h1).mono fun ω ⟨hω0, hω1⟩ ↦ by
      rw [hω0, hω1, RCLike.inner_apply, conj_trivial]),
    integral_jmdMeasure, Fintype.sum_prod_type]
  simp [jmdRad0, jmdRad1, Fin.sum_univ_two]

private theorem twoMode_antitone {a b : ℝ} (hle : b ≤ a) :
    Antitone (fun r : {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)} ↦ if r.1 = 0 then a else b) := by
  intro r s hrs
  have hr : r.1 = 0 ∨ r.1 = 1 := by
    have hlt : r.1 < 2 := (by exact_mod_cast r.2)
    omega
  have hs : s.1 = 0 ∨ s.1 = 1 := by
    have hlt : s.1 < 2 := (by exact_mod_cast s.2)
    omega
  have hrs' : r.1 ≤ s.1 := hrs
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · simp [hr, hs]
  · simp [hr, hs, hle]
  · omega
  · simp [hr, hs]

private theorem twoMode_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} (ha : ⟪a, a⟫_ℝ = 1) (hb : ⟪b, b⟫_ℝ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    Orthonormal ℝ (fun r : {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)} ↦ if r.1 = 0 then a else b) := by
  rw [orthonormal_iff_ite]
  intro r s
  have hr : r.1 = 0 ∨ r.1 = 1 := by
    have hlt : r.1 < 2 := (by exact_mod_cast r.2)
    omega
  have hs : s.1 = 0 ∨ s.1 = 1 := by
    have hlt : s.1 < 2 := (by exact_mod_cast s.2)
    omega
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · have hEq : r = s := Subtype.ext (hr.trans hs.symm)
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hs),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq), ha]
  · have hNe : r ≠ s := fun h ↦ by have := congrArg Subtype.val h; omega
    have hs0 : ¬ (s.1 = 0) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hs0 h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hNe h), hab]
  · have hNe : r ≠ s := fun h ↦ by have := congrArg Subtype.val h; omega
    have hr0 : ¬ (r.1 = 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hr0 h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hs),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hNe h), real_inner_comm, hab]
  · have hEq : r = s := Subtype.ext (hr.trans hs.symm)
    have hr0 : ¬ (r.1 = 0) := by omega
    have hs0 : ¬ (s.1 = 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hr0 h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hs0 h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq), hb]

private def equivRank2 : {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)} ≃ Fin 2 where
  toFun r := ⟨r.1, by exact_mod_cast r.2⟩
  invFun i := ⟨i.1, by exact_mod_cast i.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl

private noncomputable def jmdU0 : lp (fun _ : Fin 111 ↦ ℝ) 2 := lp.single 2 0 1
private noncomputable def jmdU1 : lp (fun _ : Fin 111 ↦ ℝ) 2 := lp.single 2 1 1

private theorem norm_jmdU0 : ‖jmdU0‖ = 1 := by simp [jmdU0, lp.norm_single zero_lt_two]
private theorem norm_jmdU1 : ‖jmdU1‖ = 1 := by simp [jmdU1, lp.norm_single zero_lt_two]

private theorem inner_jmdU0_jmdU1 : ⟪jmdU0, jmdU1⟫_ℝ = 0 := by
  rw [lp.inner_eq_tsum]
  have hzero : ∀ i : Fin 111, ⟪jmdU0 i, jmdU1 i⟫_ℝ = 0 := fun i ↦ by
    simp only [jmdU0, jmdU1, lp.single_apply, RCLike.inner_apply, conj_trivial]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [Pi.single_eq_of_ne hi0]
  simp_rw [hzero]
  exact tsum_zero

private noncomputable def jmdPsi0 : VecFieldSpace (Fin 111) 5 :=
  (1 / Real.sqrt 5) • ∑ q : Fin 5, coordIncl (Fin 111) 5 q jmdU0

private noncomputable def jmdPsi1 : VecFieldSpace (Fin 111) 5 :=
  (1 / Real.sqrt 5) • ∑ q : Fin 5, coordIncl (Fin 111) 5 q jmdU1

private theorem inner_jmdPsi0_self : ⟪jmdPsi0, jmdPsi0⟫_ℝ = 1 := by
  rw [jmdPsi0, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    inner_sum]
  simp only [sum_inner, inner_coordIncl, real_inner_self_eq_norm_sq, norm_jmdU0, one_pow,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  linarith

private theorem inner_jmdPsi1_self : ⟪jmdPsi1, jmdPsi1⟫_ℝ = 1 := by
  rw [jmdPsi1, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    inner_sum]
  simp only [sum_inner, inner_coordIncl, real_inner_self_eq_norm_sq, norm_jmdU1, one_pow,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  linarith

private theorem inner_jmdPsi0_jmdPsi1 : ⟪jmdPsi0, jmdPsi1⟫_ℝ = 0 := by
  simp only [jmdPsi0, jmdPsi1, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, inner_sum, sum_inner, inner_coordIncl, inner_jmdU0_jmdU1, ite_self,
    Finset.sum_const_zero, mul_zero]

private theorem norm_jmdPsi0 : ‖jmdPsi0‖ = 1 := by
  have hsq : ‖jmdPsi0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_jmdPsi0_self]
  nlinarith [norm_nonneg jmdPsi0]

private theorem norm_jmdPsi1 : ‖jmdPsi1‖ = 1 := by
  have hsq : ‖jmdPsi1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_jmdPsi1_self]
  nlinarith [norm_nonneg jmdPsi1]

private noncomputable def jmdV : JMDΩ →₂[jmdMeasure] VecFieldSpace (Fin 111) 5 :=
  Real.sqrt 10 • rankLp jmdY0 jmdPsi0 + Real.sqrt 5 • rankLp jmdY1 jmdPsi1

private theorem expectationLp_jmdV : expectationLp jmdV = 0 := by
  rw [jmdV, ← expectationCLM_apply, map_add, map_smul, map_smul, expectationCLM_apply,
    expectationCLM_apply, expectationLp_rankLp, expectationLp_rankLp,
    expectationLp_jmdY0, expectationLp_jmdY1]
  simp

private theorem norm_jmdV_sq : ‖jmdV‖ ^ 2 = 15 := by
  have hy0_norm : ‖jmdY0‖ = 1 := by
    have hsq : ‖jmdY0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_jmdY0_self]
    nlinarith [norm_nonneg jmdY0]
  have hy1_norm : ‖jmdY1‖ = 1 := by
    have hsq : ‖jmdY1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_jmdY1_self]
    nlinarith [norm_nonneg jmdY1]
  rw [jmdV, norm_add_sq_real, inner_smul_left, inner_smul_right, inner_rankLp, inner_jmdY0_jmdY1,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_rankLp, norm_rankLp,
    hy0_norm, hy1_norm, norm_jmdPsi0, norm_jmdPsi1]
  norm_num [sq_abs, Real.sq_sqrt]

private noncomputable def jmdKvec : KLE jmdMeasure jmdV :=
  let instFin2 : Fintype {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)} := Fintype.ofEquiv (Fin 2) equivRank2.symm
  { rank := 2
    eigval := fun r ↦ if r.1 = 0 then 10 else 5
    stoch := fun r ↦ if r.1 = 0 then jmdY0 else jmdY1
    basis := fun r ↦ if r.1 = 0 then jmdPsi0 else jmdPsi1
    eigval_pos := fun _ ↦ by split_ifs <;> norm_num
    eigval_antitone := twoMode_antitone (by norm_num)
    summable_eigval := (hasSum_fintype _).summable
    tsum_eigval := by
      rw [expectationLp_jmdV, map_zero, sub_zero, norm_jmdV_sq, tsum_fintype,
        ← equivRank2.symm.sum_comp, Fin.sum_univ_two]
      simp [equivRank2]
      norm_num
    stoch_mean_zero := fun _ ↦ by
      split_ifs
      · exact expectationLp_jmdY0
      · exact expectationLp_jmdY1
    stoch_orthonormal :=
      twoMode_orthonormal inner_jmdY0_self inner_jmdY1_self inner_jmdY0_jmdY1
    basis_orthonormal :=
      twoMode_orthonormal inner_jmdPsi0_self inner_jmdPsi1_self inner_jmdPsi0_jmdPsi1
    hasSum_expansion := by
      rw [expectationLp_jmdV, map_zero, sub_zero]
      have hsum_eq :
          (∑ r : {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)},
              Real.sqrt (if r.1 = 0 then (10 : ℝ) else 5) •
                rankLp (if r.1 = 0 then jmdY0 else jmdY1)
                  (if r.1 = 0 then jmdPsi0 else jmdPsi1)) = jmdV := by
        rw [← equivRank2.symm.sum_comp, Fin.sum_univ_two]
        simp [equivRank2, jmdV]
      rw [← hsum_eq]
      exact hasSum_fintype _ }

private theorem vComp_jmdV_eq (q : Fin 5) :
    vComp jmdV q = Real.sqrt 2 • rankLp jmdY0 jmdU0 + rankLp jmdY1 jmdU1 := by
  have hp0 : coordProj (Fin 111) 5 q jmdPsi0 = (1 / Real.sqrt 5) • jmdU0 := by
    simp only [jmdPsi0, map_smul, map_sum]
    congr 1
    rw [Finset.sum_eq_single q]
    · exact coordProj_coordIncl_self q jmdU0
    · intro q' _ hne
      exact coordProj_coordIncl_of_ne hne.symm jmdU0
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ q))
  have hp1 : coordProj (Fin 111) 5 q jmdPsi1 = (1 / Real.sqrt 5) • jmdU1 := by
    simp only [jmdPsi1, map_smul, map_sum]
    congr 1
    rw [Finset.sum_eq_single q]
    · exact coordProj_coordIncl_self q jmdU1
    · intro q' _ hne
      exact coordProj_coordIncl_of_ne hne.symm jmdU1
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ q))
  rw [vComp_def]
  change ((coordProj (Fin 111) 5 q).compLpL 2 jmdMeasure) jmdV = _
  simp only [jmdV, map_add, map_smul]
  change Real.sqrt 10 • (coordProj (Fin 111) 5 q).compLp (rankLp jmdY0 jmdPsi0) +
    Real.sqrt 5 • (coordProj (Fin 111) 5 q).compLp (rankLp jmdY1 jmdPsi1) = _
  rw [compLp_rankLp_local, compLp_rankLp_local, hp0, hp1, rankLp_smul_right, rankLp_smul_right,
    smul_smul, smul_smul]
  have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hc10 : Real.sqrt 10 * (1 / Real.sqrt 5) = Real.sqrt 2 := by
    have hsplit : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsplit]
    field_simp
  have hc5 : Real.sqrt 5 * (1 / Real.sqrt 5) = 1 := by field_simp
  rw [hc10, hc5, one_smul]

private noncomputable def jmdKq (q : Fin 5) : KLE jmdMeasure (vComp jmdV q) :=
  let instFin2 : Fintype {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)} := Fintype.ofEquiv (Fin 2) equivRank2.symm
  { rank := 2
    eigval := fun r ↦ if r.1 = 0 then 2 else 1
    stoch := fun r ↦ if r.1 = 0 then jmdY0 else jmdY1
    basis := fun r ↦ if r.1 = 0 then jmdU0 else jmdU1
    eigval_pos := fun _ ↦ by split_ifs <;> norm_num
    eigval_antitone := twoMode_antitone (by norm_num)
    summable_eigval := (hasSum_fintype _).summable
    tsum_eigval := by
      have hy0_norm : ‖jmdY0‖ = 1 := by
        have hsq : ‖jmdY0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_jmdY0_self]
        nlinarith [norm_nonneg jmdY0]
      have hy1_norm : ‖jmdY1‖ = 1 := by
        have hsq : ‖jmdY1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_jmdY1_self]
        nlinarith [norm_nonneg jmdY1]
      have hexp_q : expectationLp (vComp jmdV q) = 0 := by
        rw [vComp_def, expectationLp_compLp, expectationLp_jmdV, map_zero]
      rw [hexp_q, map_zero, sub_zero, vComp_jmdV_eq q, norm_add_sq_real, inner_smul_left,
        inner_rankLp, inner_jmdY0_jmdY1, norm_smul, Real.norm_eq_abs, norm_rankLp, norm_rankLp,
        hy0_norm, hy1_norm, norm_jmdU0, norm_jmdU1, tsum_fintype, ← equivRank2.symm.sum_comp,
        Fin.sum_univ_two]
      simp [equivRank2, sq_abs, Real.sq_sqrt]
    stoch_mean_zero := fun _ ↦ by
      split_ifs
      · exact expectationLp_jmdY0
      · exact expectationLp_jmdY1
    stoch_orthonormal :=
      twoMode_orthonormal inner_jmdY0_self inner_jmdY1_self inner_jmdY0_jmdY1
    basis_orthonormal := twoMode_orthonormal
      (by rw [real_inner_self_eq_norm_sq, norm_jmdU0, one_pow])
      (by rw [real_inner_self_eq_norm_sq, norm_jmdU1, one_pow])
      inner_jmdU0_jmdU1
    hasSum_expansion := by
      have hexp_q : expectationLp (vComp jmdV q) = 0 := by
        rw [vComp_def, expectationLp_compLp, expectationLp_jmdV, map_zero]
      rw [hexp_q, map_zero, sub_zero, vComp_jmdV_eq q]
      have hsum_eq :
          (∑ r : {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)},
              Real.sqrt (if r.1 = 0 then (2 : ℝ) else 1) •
                rankLp (if r.1 = 0 then jmdY0 else jmdY1)
                  (if r.1 = 0 then jmdU0 else jmdU1)) =
            Real.sqrt 2 • rankLp jmdY0 jmdU0 + rankLp jmdY1 jmdU1 := by
        rw [← equivRank2.symm.sum_comp, Fin.sum_univ_two]
        simp [equivRank2]
      rw [← hsum_eq]
      exact hasSum_fintype _ }

/-- **Strict Suboptimality Witness on Japanese Mortality Dimensions ($\mathcal{I} = \mathrm{Fin}\,
111$, $Q = 5$, $R_0 = 1$)**: there exists a correlated random vector field $v \in L^2(\Omega,
\ell^2(\mathrm{Fin}\, 111, \mathbb{R}^5))$ across all $5$ prefectures and $111$ age groups ($0$ to
$110$) with $\|v\| > 0$ such that the $5$-term vector-field KL truncation achieves strictly smaller
mean-squared and relative squared error than the $(5 \times 1)$-term component-wise KL truncation.
-/
theorem japaneseMortality_strict_suboptimality :
    ∃ (P : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure P)
      (v : (Fin 2 × Fin 2) →₂[P] VecFieldSpace (Fin 111) 5)
      (Kvec : KLE P v) (Kq : ∀ q : Fin 5, KLE P (vComp v q)),
      0 < ‖v‖ ∧
      ‖v - vectorFieldTruncation v Kvec 5 1‖ ^ 2 <
        ‖v - componentWiseTruncation v Kq 1‖ ^ 2 ∧
      ‖v - vectorFieldTruncation v Kvec 5 1‖ ^ 2 / ‖v‖ ^ 2 <
        ‖v - componentWiseTruncation v Kq 1‖ ^ 2 / ‖v‖ ^ 2 := by
  have hv_pos : 0 < ‖jmdV‖ := by
    by_contra hle
    have h0 : ‖jmdV‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg jmdV)
    have hsq := norm_jmdV_sq
    rw [h0] at hsq
    norm_num at hsq
  have hvec_err_zero : ‖jmdV - vectorFieldTruncation jmdV jmdKvec 5 1‖ ^ 2 = 0 := by
    obtain ⟨hatt_proj, hatt_res⟩ := optimal_truncation_attained jmdKvec (5 * 1)
    have hvec_sub :
        vectorFieldTruncation jmdV jmdKvec 5 1 - constLp jmdMeasure (expectationLp jmdV) =
          (jmdKvec.principalSubspace (5 * 1)).starProjection.compLp
            (jmdV - constLp jmdMeasure (expectationLp jmdV)) := by
      rw [vectorFieldTruncation_def, add_sub_cancel_left, hatt_proj]
    rw [sub_eq_id_sub_starProjection_compLp jmdV (vectorFieldTruncation jmdV jmdKvec 5 1)
      (jmdKvec.principalSubspace (5 * 1)) hvec_sub, hatt_res]
    have hrank_vec : jmdKvec.rank = 2 := rfl
    have hemp : IsEmpty {r : {r : ℕ // (r : ℕ∞) < jmdKvec.rank} // 5 * 1 ≤ r.1} := by
      refine ⟨fun x ↦ ?_⟩
      have hlt2 : (x.1.1 : ℕ∞) < (2 : ℕ∞) := hrank_vec ▸ x.1.2
      have hlt : x.1.1 < 2 := Nat.cast_lt.mp hlt2
      have hge : 5 * 1 ≤ x.1.1 := x.2
      omega
    rw [tsum_empty]
  have hcomp_err : ‖jmdV - componentWiseTruncation jmdV jmdKq 1‖ ^ 2 = 5 := by
    have hrank_q : ∀ q : Fin 5, (jmdKq q).rank = 2 := fun _ ↦ rfl
    have h0_lt : ∀ q : Fin 5, ((0 : ℕ) : ℕ∞) < (jmdKq q).rank := fun q ↦ by
      rw [hrank_q q]; norm_num
    have hsub1 : ∀ q : Fin 5,
        (Finset.range 1).subtype (fun r : ℕ ↦ (r : ℕ∞) < (jmdKq q).rank) =
          {⟨0, h0_lt q⟩} := fun q ↦ by
      ext r
      simp only [Finset.mem_subtype, Finset.mem_range, Finset.mem_singleton, Subtype.ext_iff]
      omega
    have htrunc_eq :
        componentWiseTruncation jmdV jmdKq 1 = Real.sqrt 10 • rankLp jmdY0 jmdPsi0 := by
      rw [componentWiseTruncation_def, expectationLp_jmdV, map_zero, zero_add]
      have hq_term : ∀ q : Fin 5,
          (∑ r ∈ (Finset.range 1).subtype (fun r : ℕ ↦ (r : ℕ∞) < (jmdKq q).rank),
              Real.sqrt ((jmdKq q).eigval r) •
                rankLp ((jmdKq q).stoch r) (coordIncl (Fin 111) 5 q ((jmdKq q).basis r))) =
            Real.sqrt 2 • rankLp jmdY0 (coordIncl (Fin 111) 5 q jmdU0) := fun q ↦ by
        rw [hsub1 q, Finset.sum_singleton]
        rfl
      simp_rw [hq_term]
      have hsum_rank :
          ∑ q : Fin 5, Real.sqrt 2 • rankLp jmdY0 (coordIncl (Fin 111) 5 q jmdU0) =
            Real.sqrt 2 • rankLp jmdY0 (∑ q : Fin 5, coordIncl (Fin 111) 5 q jmdU0) := by
        rw [← Finset.smul_sum]
        congr 1
        let s : Finset (Fin 5) := Finset.univ
        change ∑ q ∈ s, rankLp jmdY0 _ = rankLp jmdY0 (∑ q ∈ s, _)
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, rankLp_add_right]
      rw [hsum_rank, jmdPsi0, rankLp_smul_right, smul_smul]
      congr 1
      have hsplit : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      rw [hsplit]
      field_simp
    have hy1_norm : ‖jmdY1‖ = 1 := by
      have hsq : ‖jmdY1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_jmdY1_self]
      nlinarith [norm_nonneg jmdY1]
    rw [htrunc_eq]
    have hdiff : jmdV - Real.sqrt 10 • rankLp jmdY0 jmdPsi0 = Real.sqrt 5 • rankLp jmdY1 jmdPsi1 :=
      add_sub_cancel_left _ _
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_rankLp, hy1_norm, norm_jmdPsi1]
    norm_num [sq_abs, Real.sq_sqrt]
  refine ⟨jmdMeasure, inferInstance, jmdV, jmdKvec, jmdKq, hv_pos, ?_, ?_⟩
  · linarith
  · rw [hvec_err_zero, hcomp_err, norm_jmdV_sq]
    norm_num

end JapaneseMortalityWitness

end VectorFieldKLE

end Papers.arxiv_2604_12042
