module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.BacksteppingKernels
public import Papers.arxiv_2607_04361.PartialSymmetrization
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Spatial Volterra Operators and Controller Kernel Constants

This module defines the explicit Proposition 1 constants $(D_K, C_K, \Upsilon_K)$ associated with
plant parameters $(D_f, \rho_f)$, the homogeneous order-$n$ spatial Volterra integral term on
$T_n(x)$, and the plant, exact-controller, truncated-controller, truncation-tail, and exact /
truncated backstepping spatial operators $F, K, K_N, \widetilde K_N, \mathcal{T}, \mathcal{T}_N$,
together with almost-everywhere congruence, zero-state vanishing, decomposition identities, and
strong measurability on $[0, 1]$.

## Main declarations

* `Papers.arxiv-2607.04361.controllerDK`, `Papers.arxiv-2607.04361.controllerCK`,
  `Papers.arxiv-2607.04361.controllerUpsilonK`: explicit positive kernel-bound constants depending
  only on $D_f$ and $\rho_f$.
* `Papers.arxiv-2607.04361.volterraTerm`: homogeneous order-$n$ simplex integral term
  $\int_{T_n(x)} g(x, \xi)\, u^{\otimes n}(\xi)\,d\xi$.
* `Papers.arxiv-2607.04361.plantF`, `Papers.arxiv-2607.04361.volterraK`,
  `Papers.arxiv-2607.04361.truncVolterraK`, `Papers.arxiv-2607.04361.tailVolterraK`,
  `Papers.arxiv-2607.04361.backsteppingT`, `Papers.arxiv-2607.04361.truncBacksteppingT`:
  spatial Volterra series and backstepping transformations.

## Source correspondence

Formalizes operator definitions and algebraic decompositions of `arXiv:2607.04361v1`:
* Section 2.1 (`sec:plant`), `eq:Fdef`, `eq:Kdef`, `eq:Uexact`: `volterraTerm`, `plantF`,
  `volterraK`, `backsteppingT`.
* Section 2.2 (`sec:assumption`), `prop:L2bound`: `controllerDK`, `controllerCK`,
  `controllerUpsilonK`.
* Section 2.3 (`sec:truncfeedback`), `eq:KNdef`: `truncVolterraK`.
* Section 10 (`sec:L2`), `eq:TNdef`, `eq:wN_bdy`, `eq:wN_decomp`: `tailVolterraK`,
  `truncBacksteppingT`, `truncBacksteppingT_eq_backsteppingT_add_tailVolterraK`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset Filter

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Explicit Controller Kernel Constants -/

/-- Explicit amplitude constant $D_K := D_f$ for the $L^2$ controller-kernel slice bound. -/
def controllerDK (D_f : ℝ) : ℝ := D_f

/-- Explicit geometric growth constant $C_K := (4 D_f + 2) / \rho_f$ for the $L^2$
controller-kernel slice bound. -/
noncomputable def controllerCK (D_f rho_f : ℝ) : ℝ := (4 * D_f + 2) / rho_f

/-- Explicit exponential growth rate $\Upsilon_K := 1$ for the $L^2$ controller-kernel slice
bound. -/
def controllerUpsilonK : ℝ := 1

theorem controllerDK_def (D_f : ℝ) : controllerDK D_f = D_f := by rfl

theorem controllerCK_def (D_f rho_f : ℝ) :
    controllerCK D_f rho_f = (4 * D_f + 2) / rho_f := by rfl

theorem controllerUpsilonK_def : controllerUpsilonK = 1 := by rfl

theorem controllerDK_pos {D_f : ℝ} (hD : 0 < D_f) : 0 < controllerDK D_f := by
  rw [controllerDK_def]
  exact hD

theorem controllerCK_pos {D_f rho_f : ℝ} (hD : 0 < D_f) (hrho : 0 < rho_f) :
    0 < controllerCK D_f rho_f := by
  rw [controllerCK_def]
  exact div_pos (by linarith) hrho

theorem controllerUpsilonK_pos : 0 < controllerUpsilonK := by
  rw [controllerUpsilonK_def]
  exact zero_lt_one

theorem PlantAssump.controllerDK_pos {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) : 0 < controllerDK D_f :=
  Papers.arxiv_2607_04361.controllerDK_pos hf.D_f_pos

theorem PlantAssump.controllerCK_pos {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) : 0 < controllerCK D_f rho_f :=
  Papers.arxiv_2607_04361.controllerCK_pos hf.D_f_pos hf.rho_f_pos

theorem inv_rho_f_le_controllerCK {D_f rho_f : ℝ} (hD : 0 < D_f) (hrho : 0 < rho_f) :
    1 / rho_f ≤ controllerCK D_f rho_f := by
  rw [controllerCK_def]
  exact div_le_div_of_nonneg_right (by linarith) hrho.le

theorem controllerCK_mul_rho_f {D_f rho_f : ℝ} (hrho : 0 < rho_f) :
    controllerCK D_f rho_f * rho_f = 4 * D_f + 2 := by
  rw [controllerCK_def, div_mul_cancel₀ _ hrho.ne']

/-! ## Section 2: Homogeneous Spatial Volterra Terms -/

/-- Homogeneous order-$n$ spatial Volterra integral term
$\int_{T_n(x)} g(x, \xi)\, u^{\otimes n}(\xi)\, d\xi$. -/
noncomputable def volterraTerm (n : ℕ) (g : ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in simplex n x, g x ξ * tensorProd n u ξ

theorem volterraTerm_def (n : ℕ) (g : ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) :
    volterraTerm n g u = fun x ↦ ∫ ξ in simplex n x, g x ξ * tensorProd n u ξ := by rfl

@[simp]
theorem volterraTerm_apply (n : ℕ) (g : ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    volterraTerm n g u x = ∫ ξ in simplex n x, g x ξ * tensorProd n u ξ := by rfl

theorem volterraTerm_zero {n : ℕ} (hn : 1 ≤ n) (g : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) :
    volterraTerm n g 0 x = 0 := by
  simp [volterraTerm, zero_pow (by omega : n ≠ 0)]

/-- Almost-everywhere congruence of `volterraTerm` on $[0, 1]$ with respect to
`unitIntervalMeasure`. -/
theorem volterraTerm_congr_ae {n : ℕ} (g : ℝ → (Fin n → ℝ) → ℝ) {u₁ u₂ : ℝ → ℝ}
    (hu : u₁ =ᵐ[unitIntervalMeasure] u₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    volterraTerm n g u₁ x = volterraTerm n g u₂ x := by
  rw [volterraTerm_apply, volterraTerm_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_forall_coord_of_ae_unitInterval (n := n) hx hu] with ξ hξ
  have htp : tensorProd n u₁ ξ = tensorProd n u₂ ξ :=
    Finset.prod_congr rfl fun i _ ↦ hξ i
  rw [htp]

/-- Cauchy--Schwarz bound on `|volterraTerm n g u x|` in terms of $L^2(T_n(x))$ norms. -/
theorem abs_volterraTerm_le_simplexL2Norm {n : ℕ} {g : ℝ → (Fin n → ℝ) → ℝ} {u : ℝ → ℝ}
    {x : ℝ} (hg : MemLp (g x) 2 (simplexMeasure n x))
    (hu : MemLp (tensorProd n u) 2 (simplexMeasure n x)) :
    |volterraTerm n g u x| ≤ simplexL2Norm n x (g x) * simplexL2Norm n x (tensorProd n u) := by
  rw [volterraTerm_apply, abs_le]
  refine ⟨?_, integral_mul_le_simplexL2Norm_mul_simplexL2Norm hg hu⟩
  have hneg := integral_mul_le_simplexL2Norm_mul_simplexL2Norm hg.neg hu
  have hnorm : simplexL2Norm n x (-g x) = simplexL2Norm n x (g x) := by
    rw [simplexL2Norm_def, simplexL2Norm_def, eLpNorm_neg]
  have hint : (∫ ξ in simplex n x, (-g x) ξ * tensorProd n u ξ) =
      -(∫ ξ in simplex n x, g x ξ * tensorProd n u ξ) := by
    simp_rw [Pi.neg_apply, neg_mul]
    exact integral_neg _
  rw [hint, hnorm] at hneg
  linarith

/-- $L^1$--$L^\infty$ bound on `|volterraTerm n g u x|` for $u \in L^\infty(0,1)$ and
$x \in [0, 1]$. -/
theorem abs_volterraTerm_le_simplexL1Norm_mul_pow {n : ℕ} {g : ℝ → (Fin n → ℝ) → ℝ}
    {u : ℝ → ℝ} {x : ℝ} (hg : IntegrableOn (g x) (simplex n x) volume)
    (hu : MemLinf01 u) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm n g u x| ≤ simplexL1Norm n x (g x) * linfNorm u ^ n := by
  have hu_ae : ∀ᵐ ξ ∂simplexMeasure n x, |tensorProd n u ξ| ≤ linfNorm u ^ n := by
    filter_upwards [ae_forall_coord_of_ae_unitInterval (n := n) hx (ae_abs_le_linfNorm hu)]
      with ξ hξ
    rw [abs_tensorProd]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hξ i)).trans_eq
      (by simp [Finset.prod_const])
  have htp_meas : AEStronglyMeasurable (tensorProd n u) (simplexMeasure n x) :=
    (integrableOn_tensorProd_simplex (memL101_of_memLinf01 hu) hx).aestronglyMeasurable
  have hprod_int : Integrable (fun ξ ↦ |g x ξ * tensorProd n u ξ|) (simplexMeasure n x) := by
    refine Integrable.mono' (hg.abs.mul_const (linfNorm u ^ n))
      (hg.aestronglyMeasurable.mul htp_meas).norm ?_
    filter_upwards [hu_ae] with ξ hξ
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
  rw [volterraTerm_apply]
  refine abs_integral_le_integral_abs.trans ?_
  have hle : (∫ ξ in simplex n x, |g x ξ * tensorProd n u ξ|) ≤
      ∫ ξ in simplex n x, |g x ξ| * linfNorm u ^ n := by
    refine integral_mono_ae hprod_int (hg.abs.mul_const (linfNorm u ^ n)) ?_
    filter_upwards [hu_ae] with ξ hξ
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
  refine hle.trans_eq ?_
  rw [integral_mul_const, simplexL1Norm_eq_integral hg]

/-- Multilinear telescoping difference bound on `|volterraTerm n g u₁ x - volterraTerm n g u₂ x|`
in terms of $\|g(x, \cdot)\|_{L^1(T_n(x))}$ and $L^\infty(0,1)$ norms. -/
theorem abs_volterraTerm_sub_le_simplexL1Norm {n : ℕ} {g : ℝ → (Fin n → ℝ) → ℝ}
    {u₁ u₂ : ℝ → ℝ} {x r : ℝ} (hg : IntegrableOn (g x) (simplex n x) volume)
    (hu₁ : MemLinf01 u₁) (hu₂ : MemLinf01 u₂)
    (hr₁ : linfNorm u₁ ≤ r) (hr₂ : linfNorm u₂ ≤ r) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm n g u₁ x - volterraTerm n g u₂ x| ≤
      simplexL1Norm n x (g x) * ((n : ℝ) * r ^ (n - 1) * linfNorm (u₁ - u₂)) := by
  set C := (n : ℝ) * r ^ (n - 1) * linfNorm (u₁ - u₂)
  have htp₁ : Integrable (fun ξ ↦ g x ξ * tensorProd n u₁ ξ) (simplexMeasure n x) := by
    have hbd : ∀ᵐ ξ ∂simplexMeasure n x, |tensorProd n u₁ ξ| ≤ r ^ n := by
      filter_upwards [ae_forall_coord_of_ae_unitInterval (n := n) hx
        ((ae_abs_le_linfNorm hu₁).mono fun _ hs ↦ hs.trans hr₁)] with ξ hξ
      rw [abs_tensorProd]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hξ i)).trans_eq
        (by simp [Finset.prod_const])
    refine Integrable.mono' (hg.abs.mul_const (r ^ n))
      (hg.aestronglyMeasurable.mul
        (integrableOn_tensorProd_simplex (memL101_of_memLinf01 hu₁) hx).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
  have htp₂ : Integrable (fun ξ ↦ g x ξ * tensorProd n u₂ ξ) (simplexMeasure n x) := by
    have hbd : ∀ᵐ ξ ∂simplexMeasure n x, |tensorProd n u₂ ξ| ≤ r ^ n := by
      filter_upwards [ae_forall_coord_of_ae_unitInterval (n := n) hx
        ((ae_abs_le_linfNorm hu₂).mono fun _ hs ↦ hs.trans hr₂)] with ξ hξ
      rw [abs_tensorProd]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hξ i)).trans_eq
        (by simp [Finset.prod_const])
    refine Integrable.mono' (hg.abs.mul_const (r ^ n))
      (hg.aestronglyMeasurable.mul
        (integrableOn_tensorProd_simplex (memL101_of_memLinf01 hu₂) hx).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
  have hsub_eq : volterraTerm n g u₁ x - volterraTerm n g u₂ x =
      ∫ ξ in simplex n x, g x ξ * (tensorProd n u₁ ξ - tensorProd n u₂ ξ) := by
    rw [volterraTerm_apply, volterraTerm_apply]
    change (∫ ξ, g x ξ * tensorProd n u₁ ξ ∂simplexMeasure n x) -
        (∫ ξ, g x ξ * tensorProd n u₂ ξ ∂simplexMeasure n x) =
      ∫ ξ, g x ξ * (tensorProd n u₁ ξ - tensorProd n u₂ ξ) ∂simplexMeasure n x
    rw [← integral_sub htp₁ htp₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    ring
  rw [hsub_eq]
  refine abs_integral_le_integral_abs.trans ?_
  have hdiff_int : Integrable (fun ξ ↦ |g x ξ * (tensorProd n u₁ ξ - tensorProd n u₂ ξ)|)
      (simplexMeasure n x) :=
    (htp₁.sub htp₂).abs.congr (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp; congr 1; ring)
  have hle : (∫ ξ in simplex n x, |g x ξ * (tensorProd n u₁ ξ - tensorProd n u₂ ξ)|) ≤
      ∫ ξ in simplex n x, |g x ξ| * C := by
    refine integral_mono_ae hdiff_int (hg.abs.mul_const C) ?_
    filter_upwards [ae_abs_tensorProd_sub_le_linfNorm (n := n) hx hu₁ hu₂ hr₁ hr₂] with ξ hξ
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
  refine hle.trans_eq ?_
  rw [integral_mul_const, simplexL1Norm_eq_integral hg]

private lemma measurableSet_uncurry_simplex (n : ℕ) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ simplex n p.1} := by
  have h1 : IsClosed {p : ℝ × (Fin n → ℝ) | ∀ i, p.2 i ∈ Set.Icc 0 p.1} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    have hEq : {p : ℝ × (Fin n → ℝ) | p.2 i ∈ Set.Icc 0 p.1} =
        {p : ℝ × (Fin n → ℝ) | (0 : ℝ) ≤ p.2 i} ∩ {p | p.2 i ≤ p.1} := by
      ext p; simp [Set.mem_Icc]
    rw [hEq]
    exact (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).inter
      (isClosed_le ((continuous_apply i).comp continuous_snd) continuous_fst)
  have h2 : IsClosed {p : ℝ × (Fin n → ℝ) | ∀ i j : Fin n, i ≤ j → p.2 j ≤ p.2 i} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply j).comp continuous_snd)
        ((continuous_apply i).comp continuous_snd)
  exact (h1.inter h2).measurableSet

/-- Joint Borel measurability of `g` and Borel measurability of `u` imply Borel measurability of
`volterraTerm n g u`. -/
theorem measurable_volterraTerm {n : ℕ} {g : ℝ → (Fin n → ℝ) → ℝ} {u : ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) (hu : Measurable u) :
    Measurable (volterraTerm n g u) := by
  set S : Set (ℝ × (Fin n → ℝ)) := {p | p.2 ∈ simplex n p.1}
  have hEq : volterraTerm n g u = fun x ↦
      ∫ ξ, S.indicator (fun p ↦ g p.1 p.2 * tensorProd n u p.2) (x, ξ) := by
    ext x
    rw [volterraTerm_apply, ← integral_indicator (measurableSet_simplex n x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    by_cases hξ : ξ ∈ simplex n x
    · have hp : (x, ξ) ∈ S := hξ
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hp]
    · have hp : (x, ξ) ∉ S := hξ
      rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hp]
  rw [hEq]
  have htp : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ tensorProd n u p.2) :=
    Finset.measurable_prod _ fun i _ ↦ hu.comp ((measurable_pi_apply i).comp measurable_snd)
  have hind : Measurable (Function.uncurry fun x ξ ↦
      S.indicator (fun p ↦ g p.1 p.2 * tensorProd n u p.2) (x, ξ)) :=
    (hg.mul htp).indicator (measurableSet_uncurry_simplex n)
  exact hind.stronglyMeasurable.integral_prod_right.measurable

/-- Strong measurability of `volterraTerm n g u` on `[0, 1]` whenever `g` is jointly Borel
measurable and `u` is a.e. strongly measurable on `[0, 1]`. -/
theorem aestronglyMeasurable_volterraTerm {n : ℕ} {g : ℝ → (Fin n → ℝ) → ℝ} {u : ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) (hu : AEStronglyMeasurable u unitIntervalMeasure) :
    AEStronglyMeasurable (volterraTerm n g u) unitIntervalMeasure := by
  have hmeas : Measurable (volterraTerm n g (hu.mk u)) :=
    measurable_volterraTerm hg hu.measurable_mk
  have hx01 : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def]
    exact self_mem_ae_restrict measurableSet_Icc
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards [hx01] with x hx
  exact (volterraTerm_congr_ae g hu.ae_eq_mk hx).symm

/-! ## Section 3: Spatial Volterra Operators and Backstepping Transformations -/

/-- The spatial Volterra plant nonlinearity
$F[u](x) = \sum_{n=2}^\infty \int_{T_n(x)} f_n(x, \xi)\, u^{\otimes n}(\xi)\, d\xi$. -/
noncomputable def plantF (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, volterraTerm (n + 2) (f (n + 2)) u x

/-- The infinite-series Volterra controller operator
$K[u](x) = \sum_{n=2}^\infty \int_{T_n(x)} k_n(x, \xi)\, u^{\otimes n}(\xi)\, d\xi$. -/
noncomputable def volterraK (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, volterraTerm (n + 2) (controllerKernel f (n + 2)) u x

/-- The order-$N$ truncated Volterra controller operator
$K_N[u](x) = \sum_{n=2}^N \int_{T_n(x)} k_n(x, \xi)\, u^{\otimes n}(\xi)\, d\xi$. -/
noncomputable def truncVolterraK (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, volterraTerm n (controllerKernel f n) u x

/-- The Volterra truncation tail operator
$\widetilde K_N[u](x) = \sum_{n=N+1}^\infty
\int_{T_n(x)} k_n(x, \xi)\, u^{\otimes n}(\xi)\,d\xi$. -/
noncomputable def tailVolterraK (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, volterraTerm (N + 1 + n) (controllerKernel f (N + 1 + n)) u x

/-- The exact Volterra backstepping transformation $\mathcal{T}[u] = u - K[u]$. -/
noncomputable def backsteppingT (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x - volterraK f u x

/-- The truncated Volterra backstepping transformation $\mathcal{T}_N[u] = u - K_N[u]$. -/
noncomputable def truncBacksteppingT (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x - truncVolterraK f N u x

theorem plantF_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    plantF f u x = ∑' n : ℕ, volterraTerm (n + 2) (f (n + 2)) u x := by rfl

theorem volterraK_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    volterraK f u x = ∑' n : ℕ, volterraTerm (n + 2) (controllerKernel f (n + 2)) u x := by rfl

theorem truncVolterraK_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    truncVolterraK f N u x =
      ∑ n ∈ Finset.Icc 2 N, volterraTerm n (controllerKernel f n) u x := by rfl

theorem tailVolterraK_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    tailVolterraK f N u x =
      ∑' n : ℕ, volterraTerm (N + 1 + n) (controllerKernel f (N + 1 + n)) u x := by rfl

theorem backsteppingT_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    backsteppingT f u x = u x - volterraK f u x := by rfl

theorem truncBacksteppingT_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u : ℝ → ℝ) (x : ℝ) :
    truncBacksteppingT f N u x = u x - truncVolterraK f N u x := by rfl

@[simp]
theorem plantF_zero (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) : plantF f 0 = 0 := by
  ext x
  rw [plantF_def, Pi.zero_apply]
  exact (tsum_congr fun n ↦ volterraTerm_zero (by omega) _ x).trans tsum_zero

@[simp]
theorem volterraK_zero (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) : volterraK f 0 = 0 := by
  ext x
  rw [volterraK_def, Pi.zero_apply]
  exact (tsum_congr fun n ↦ volterraTerm_zero (by omega) _ x).trans tsum_zero

@[simp]
theorem truncVolterraK_zero (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ) :
    truncVolterraK f N 0 = 0 := by
  ext x
  rw [truncVolterraK_def, Pi.zero_apply]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  exact volterraTerm_zero (by omega) _ x

@[simp]
theorem tailVolterraK_zero (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ) :
    tailVolterraK f N 0 = 0 := by
  ext x
  rw [tailVolterraK_def, Pi.zero_apply]
  exact (tsum_congr fun n ↦ volterraTerm_zero (by omega) _ x).trans tsum_zero

@[simp]
theorem backsteppingT_zero (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) : backsteppingT f 0 = 0 := by
  ext x
  rw [backsteppingT_def, volterraK_zero, Pi.zero_apply, sub_zero]

@[simp]
theorem truncBacksteppingT_zero (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ) :
    truncBacksteppingT f N 0 = 0 := by
  ext x
  rw [truncBacksteppingT_def, truncVolterraK_zero, Pi.zero_apply, sub_zero]

theorem plantF_congr_ae (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) {u₁ u₂ : ℝ → ℝ}
    (hu : u₁ =ᵐ[unitIntervalMeasure] u₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    plantF f u₁ x = plantF f u₂ x :=
  tsum_congr fun n ↦ volterraTerm_congr_ae (f (n + 2)) hu hx

theorem volterraK_congr_ae (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) {u₁ u₂ : ℝ → ℝ}
    (hu : u₁ =ᵐ[unitIntervalMeasure] u₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    volterraK f u₁ x = volterraK f u₂ x :=
  tsum_congr fun n ↦ volterraTerm_congr_ae (controllerKernel f (n + 2)) hu hx

theorem truncVolterraK_congr_ae (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ) {u₁ u₂ : ℝ → ℝ}
    (hu : u₁ =ᵐ[unitIntervalMeasure] u₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    truncVolterraK f N u₁ x = truncVolterraK f N u₂ x :=
  Finset.sum_congr rfl fun n _ ↦ volterraTerm_congr_ae (controllerKernel f n) hu hx

theorem tailVolterraK_congr_ae (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ) {u₁ u₂ : ℝ → ℝ}
    (hu : u₁ =ᵐ[unitIntervalMeasure] u₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    tailVolterraK f N u₁ x = tailVolterraK f N u₂ x :=
  tsum_congr fun n ↦ volterraTerm_congr_ae (controllerKernel f (N + 1 + n)) hu hx

theorem backsteppingT_congr_ae (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) {u₁ u₂ : ℝ → ℝ}
    (hu : u₁ =ᵐ[unitIntervalMeasure] u₂) :
    backsteppingT f u₁ =ᵐ[unitIntervalMeasure] backsteppingT f u₂ := by
  have hx01 : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def]
    exact self_mem_ae_restrict measurableSet_Icc
  filter_upwards [hu, hx01] with x hux hx
  rw [backsteppingT_def, backsteppingT_def, hux, volterraK_congr_ae f hu hx]

theorem truncBacksteppingT_congr_ae (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    {u₁ u₂ : ℝ → ℝ} (hu : u₁ =ᵐ[unitIntervalMeasure] u₂) :
    truncBacksteppingT f N u₁ =ᵐ[unitIntervalMeasure] truncBacksteppingT f N u₂ := by
  have hx01 : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def]
    exact self_mem_ae_restrict measurableSet_Icc
  filter_upwards [hu, hx01] with x hux hx
  rw [truncBacksteppingT_def, truncBacksteppingT_def, hux, truncVolterraK_congr_ae f N hu hx]

/-- Decomposition $K[u](x) = K_N[u](x) + \widetilde K_N[u](x)$ for $N \ge 2$ when the Volterra
series for $K[u](x)$ is summable. -/
theorem volterraK_eq_truncVolterraK_add_tailVolterraK
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {N : ℕ} (hN : 2 ≤ N) {u : ℝ → ℝ} {x : ℝ}
    (hsum : Summable (fun n : ℕ ↦ volterraTerm (n + 2) (controllerKernel f (n + 2)) u x)) :
    volterraK f u x = truncVolterraK f N u x + tailVolterraK f N u x := by
  rw [volterraK_def, ← hsum.sum_add_tsum_nat_add (N - 1)]
  congr 1
  · have hEq : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    have hsub : N + 1 - 2 = N - 1 := by omega
    rw [truncVolterraK_def, hEq, Finset.sum_Ico_eq_sum_range, hsub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 2 k]
  · rw [tailVolterraK_def]
    refine tsum_congr fun k ↦ ?_
    have hk : k + (N - 1) + 2 = N + 1 + k := by omega
    exact congrArg (fun m ↦ volterraTerm m (controllerKernel f m) u x) hk

/-- Residual identity $K[u](x) - K_N[u](x) = \widetilde K_N[u](x)$ for $N \ge 2$ under
summability. -/
theorem volterraK_sub_truncVolterraK_eq_tailVolterraK
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {N : ℕ} (hN : 2 ≤ N) {u : ℝ → ℝ} {x : ℝ}
    (hsum : Summable (fun n : ℕ ↦ volterraTerm (n + 2) (controllerKernel f (n + 2)) u x)) :
    volterraK f u x - truncVolterraK f N u x = tailVolterraK f N u x := by
  rw [volterraK_eq_truncVolterraK_add_tailVolterraK hN hsum, add_sub_cancel_left]

/-- Target decomposition $\mathcal{T}_N[u](x) = \mathcal{T}[u](x) + \widetilde K_N[u](x)$
(`eq:wN_decomp`) for $N \ge 2$ under summability. -/
theorem truncBacksteppingT_eq_backsteppingT_add_tailVolterraK
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {N : ℕ} (hN : 2 ≤ N) {u : ℝ → ℝ} {x : ℝ}
    (hsum : Summable (fun n : ℕ ↦ volterraTerm (n + 2) (controllerKernel f (n + 2)) u x)) :
    truncBacksteppingT f N u x = backsteppingT f u x + tailVolterraK f N u x := by
  rw [truncBacksteppingT_def, backsteppingT_def,
    volterraK_eq_truncVolterraK_add_tailVolterraK hN hsum]
  ring

private lemma aestronglyMeasurable_tsum_of_summable_Icc {F : ℕ → ℝ → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) unitIntervalMeasure)
    (hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1, Summable (fun n ↦ F n x)) :
    AEStronglyMeasurable (fun x ↦ ∑' n : ℕ, F n x) unitIntervalMeasure := by
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun k x ↦ ∑ n ∈ Finset.range k, F n x)
    (fun k ↦ (Finset.aestronglyMeasurable_sum (Finset.range k) fun n _ ↦ hF n).congr
      (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x (Finset.range k) F)) ?_
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun x hx ↦ (hsum x hx).hasSum.tendsto_sum_nat

theorem aestronglyMeasurable_truncVolterraK {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f : ℝ} (hf : PlantAssump f D_f rho_f) (N : ℕ) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u unitIntervalMeasure) :
    AEStronglyMeasurable (truncVolterraK f N u) unitIntervalMeasure := by
  have hEq : truncVolterraK f N u =
      ∑ n ∈ Finset.Icc 2 N, volterraTerm n (controllerKernel f n) u := by
    ext x; simp [truncVolterraK]
  rw [hEq]
  exact Finset.aestronglyMeasurable_sum _ fun n _ ↦
    aestronglyMeasurable_volterraTerm (measurable_controllerKernel hf n) hu

theorem aestronglyMeasurable_plantF {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f : ℝ} (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u unitIntervalMeasure)
    (hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ volterraTerm (n + 2) (f (n + 2)) u x)) :
    AEStronglyMeasurable (plantF f u) unitIntervalMeasure :=
  aestronglyMeasurable_tsum_of_summable_Icc
    (fun n ↦ aestronglyMeasurable_volterraTerm (hf.measurable_uncurry (n + 2)) hu) hsum

theorem aestronglyMeasurable_volterraK {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f : ℝ} (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u unitIntervalMeasure)
    (hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ volterraTerm (n + 2) (controllerKernel f (n + 2)) u x)) :
    AEStronglyMeasurable (volterraK f u) unitIntervalMeasure :=
  aestronglyMeasurable_tsum_of_summable_Icc
    (fun n ↦ aestronglyMeasurable_volterraTerm (measurable_controllerKernel hf (n + 2)) hu) hsum

theorem aestronglyMeasurable_tailVolterraK {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f : ℝ} (hf : PlantAssump f D_f rho_f) (N : ℕ) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u unitIntervalMeasure)
    (hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ volterraTerm (N + 1 + n) (controllerKernel f (N + 1 + n)) u x)) :
    AEStronglyMeasurable (tailVolterraK f N u) unitIntervalMeasure :=
  aestronglyMeasurable_tsum_of_summable_Icc
    (fun n ↦ aestronglyMeasurable_volterraTerm
      (measurable_controllerKernel hf (N + 1 + n)) hu) hsum

end Papers.arxiv_2607_04361
