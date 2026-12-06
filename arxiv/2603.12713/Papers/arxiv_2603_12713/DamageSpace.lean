module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral

/-!
# Damage-Structured $L^1([0, \infty))$ Spaces and Operators

This module establishes the measure-theoretic functional setting for the damage-structured
stem--TD lineage PDE model on the half-line $[0, \infty)$ inside
`namespace Papers.arxiv_2603_12713`:
1. The restricted Lebesgue measure `damageMeasure` on $[0, \infty)$, the Banach space
   `DamageDensity` ($L^1([0, \infty))$), the closed convex cone `IsNonnegDensity`, and the
   linear functional `totalMass` / `totalMassCLM`.
2. The product compartment space `DamagePair` and the finite-horizon state space
   `HorizonStateSpace` ($C([0, T]; L^1([0, \infty)) \times L^1([0, \infty)))$).
3. The isometric dilation operator `dilationCLM`, corresponding to the inheritance push-forward
   $[\mathcal{T}_\alpha f](x) = \alpha^{-1} f(x / \alpha)$, with $L^1$-mass preservation.
4. The characteristic right-shift operator `charShift` / `charShiftCLM`
   ($[S_a f](x) = f(x - a) \mathbf{1}_{x \ge a}$), with semigroup laws, joint continuity, norm
   contractivity/isometry, and mass conservation.
5. The bounded measurable multiplication operator `mulBoundedCLM` and a nontrivial normalized
   density witness `unitIntervalDensity`.

## Main declarations

- `damageMeasure`, `DamageDensity`: restricted Lebesgue measure on $[0, \infty)$ and
  $L^1([0, \infty); \mathbb{R})$.
- `IsNonnegDensity`, `isNonnegDensity_def`, `isNonnegDensity_iff_ae`, `isNonnegDensity_zero`,
  `IsNonnegDensity.add`, `IsNonnegDensity.smul`, `isClosed_isNonnegDensity`,
  `convex_isNonnegDensity`, `isNonnegDensity_intervalIntegral`: nonnegative cone
  $L^1_+([0, \infty))$ and closure under interval integration.
- `totalMass`, `totalMassCLM`, `totalMass_def`, `totalMassCLM_apply`, `totalMass_zero`,
  `totalMass_add`, `totalMass_sub`, `totalMass_smul`, `totalMass_intervalIntegral`,
  `abs_totalMass_le_norm`, `totalMass_nonneg_of_isNonnegDensity`,
  `totalMass_eq_norm_of_isNonnegDensity`, `continuous_totalMass`, `lipschitzWith_one_totalMass`:
  total compartment mass functional $\int_0^\infty f(x)\,dx$.
- `DamagePair`, `HorizonStateSpace`, `horizonStateSpace_norm_eq_iSup`, `norm_fst_add_norm_snd_le`,
  `horizonStateSpace_norm_le_iff`: compartment pair space and finite-horizon continuous path space.
- `dilationCLM`, `dilationCLM_ae_eq`, `norm_dilationCLM`, `totalMass_dilationCLM`,
  `isNonnegDensity_dilationCLM`: inheritance dilation operator $\mathcal{T}_\alpha$.
- `zeroExtendCLM`, `charShift`, `charShiftCLM`, `charShiftCLM_apply`, `charShift_ae_eq`,
  `charShift_zero`, `charShift_add`, `continuous_charShift`, `norm_charShift_le`,
  `norm_charShift_of_nonneg`, `totalMass_charShift_of_nonneg`, `isNonnegDensity_charShift`:
  characteristic transport shift operator $S_a$.
- `mulBoundedCLM`, `mulBoundedCLM_ae_eq`, `norm_mulBoundedCLM_le`, `opNorm_mulBoundedCLM_le`,
  `isNonnegDensity_mulBoundedCLM`, `totalMass_mulBoundedCLM`: bounded measurable multiplication
  operator on $L^1([0, \infty))$.
- `unitIntervalDensity`, `isNonnegDensity_unitIntervalDensity`, `norm_unitIntervalDensity`,
  `unitIntervalDensity_ne_zero`, `totalMass_unitIntervalDensity`,
  `totalMass_dilationCLM_unitIntervalDensity`, `totalMass_charShift_unitIntervalDensity`:
  explicit nonzero nonnegative witness on $[0, 1]$ preserving mass under dilation and shift.

## Source correspondence

- Section 2.1 (`subsec:state_processes`), Eq. (1) (`eq:totals_def`):
  `damageMeasure`, `DamageDensity`, `totalMass`, `totalMassCLM`.
- Assumption 2.1 (`ass:basic`, `(H3)`): `IsNonnegDensity`.
- Eq. (10) (`eq:XT_def`), Appendix A.1 (`app:notation_bounds`):
  `DamagePair`, `HorizonStateSpace`.
- Lemma A.1 (`lem:cov_identity`), Eq. (44) (`app:eq:cov`), Eq. (3)–(4) (`eq:birth_ops`):
  `dilationCLM`, `totalMass_dilationCLM`.
- Eq. (49)–(50) (`app:eq:mildP`, `app:eq:mildW`), Lemma A.3 (`lem:boundary_flux`):
  `charShift`, `charShiftCLM`, `mulBoundedCLM`.
-/

public section

namespace Papers.arxiv_2603_12713

open MeasureTheory Set Filter
open scoped ENNReal NNReal

/-! ### Measure and $L^1([0, \infty))$ Density Space -/

/-- Lebesgue measure restricted to the nonnegative damage coordinate $[0, \infty)$. -/
noncomputable abbrev damageMeasure : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))

/-- The Banach space $L^1([0, \infty); \mathbb{R})$ of integrable damage densities. -/
abbrev DamageDensity : Type := Lp ℝ 1 (volume.restrict (Set.Ici (0 : ℝ)))

private lemma damageMeasure_univ : damageMeasure Set.univ = ⊤ := by
  simp [damageMeasure, Real.volume_Ici]

private lemma neZero_damageMeasure : NeZero damageMeasure :=
  ⟨fun h ↦ by simpa [h] using damageMeasure_univ⟩

/-! ### Nonnegative Cone $L^1_+([0, \infty))$ -/

/-- The cone $L^1_+([0, \infty))$ of almost-everywhere nonnegative damage densities. -/
@[expose]
def IsNonnegDensity (f : DamageDensity) : Prop := 0 ≤ f

/-- Definitional characterization of `IsNonnegDensity`. -/
theorem isNonnegDensity_def (f : DamageDensity) : IsNonnegDensity f ↔ 0 ≤ f := Iff.rfl

/-- Characterization of `IsNonnegDensity` as almost-everywhere nonnegativity on $[0, \infty)$. -/
theorem isNonnegDensity_iff_ae (f : DamageDensity) :
    IsNonnegDensity f ↔ 0 ≤ᵐ[damageMeasure] f :=
  (Lp.coeFn_nonneg f).symm

/-- The zero density lies in the nonnegative cone. -/
@[simp]
theorem isNonnegDensity_zero : IsNonnegDensity (0 : DamageDensity) := le_rfl

/-- Sum of two nonnegative densities is nonnegative. -/
theorem IsNonnegDensity.add {f g : DamageDensity}
    (hf : IsNonnegDensity f) (hg : IsNonnegDensity g) : IsNonnegDensity (f + g) :=
  add_nonneg hf hg

/-- Scaling a nonnegative density by a nonnegative real scalar preserves nonnegativity. -/
theorem IsNonnegDensity.smul {c : ℝ} (hc : 0 ≤ c) {f : DamageDensity}
    (hf : IsNonnegDensity f) : IsNonnegDensity (c • f) := by
  rw [isNonnegDensity_iff_ae] at hf ⊢
  filter_upwards [Lp.coeFn_smul c f, hf] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc hx2

/-- The nonnegative cone $L^1_+([0, \infty))$ is closed in $L^1([0, \infty))$. -/
theorem isClosed_isNonnegDensity : IsClosed {f : DamageDensity | IsNonnegDensity f} :=
  isClosed_Ici

/-- The nonnegative cone $L^1_+([0, \infty))$ is convex. -/
theorem convex_isNonnegDensity : Convex ℝ {f : DamageDensity | IsNonnegDensity f} := by
  intro f hf g hg a b ha hb _
  exact (hf.smul ha).add (hg.smul hb)

/-- Interval integrals of curves taking values in $L^1_+([0, \infty))$ remain in
$L^1_+([0, \infty))$. -/
theorem isNonnegDensity_intervalIntegral {F : ℝ → DamageDensity} {a b : ℝ} (hab : a ≤ b)
    (hF_int : IntervalIntegrable F volume a b)
    (hF_nonneg : ∀ s ∈ Set.Icc a b, IsNonnegDensity (F s)) :
    IsNonnegDensity (∫ s in a..b, F s) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have h0 : volume (Set.Ioc a b) ≠ 0 := by
      simp [Real.volume_Ioc, hlt]
    have ht : volume (Set.Ioc a b) ≠ ∞ := by
      simp [Real.volume_Ioc]
    have havg : IsNonnegDensity (⨍ s in Set.Ioc a b, F s) := by
      refine convex_isNonnegDensity.set_average_mem isClosed_isNonnegDensity h0 ht ?_
        hF_int.1
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hF_nonneg s (Set.Ioc_subset_Icc_self hs)
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have hvol : volume.real (Set.Ioc a b) = b - a := by
      simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hba]
    have hint : ∫ s in a..b, F s = (b - a) • ⨍ s in Set.Ioc a b, F s := by
      rw [intervalIntegral.integral_of_le hab, setAverage_eq, hvol, smul_inv_smul₀ hne]
    rw [hint]
    exact havg.smul hba

/-! ### Total Mass Functional -/

/-- Total mass $\int_0^\infty f(x)\,dx$ of a damage density $f \in L^1([0, \infty))$. -/
@[expose]
noncomputable def totalMass (f : DamageDensity) : ℝ :=
  ∫ x in Set.Ici (0 : ℝ), (f : ℝ → ℝ) x

/-- Definitional formula for `totalMass`. -/
theorem totalMass_def (f : DamageDensity) :
    totalMass f = ∫ x in Set.Ici (0 : ℝ), (f : ℝ → ℝ) x := rfl

/-- Total mass as a continuous linear functional `DamageDensity →L[ℝ] ℝ`. -/
noncomputable def totalMassCLM : DamageDensity →L[ℝ] ℝ :=
  L1.integralCLM

/-- Evaluating `totalMassCLM` recovers `totalMass`. -/
@[simp, grind =]
theorem totalMassCLM_apply (f : DamageDensity) : totalMassCLM f = totalMass f := by
  rw [totalMassCLM, ← L1.integral_eq, L1.integral_eq_integral, totalMass_def]

/-- The total mass of the zero density is zero. -/
@[simp, grind =]
theorem totalMass_zero : totalMass (0 : DamageDensity) = 0 := by
  rw [← totalMassCLM_apply, map_zero]

/-- Total mass is additive. -/
theorem totalMass_add (f g : DamageDensity) :
    totalMass (f + g) = totalMass f + totalMass g := by
  simp only [← totalMassCLM_apply, map_add]

/-- Total mass commutes with real scalar multiplication. -/
theorem totalMass_smul (c : ℝ) (f : DamageDensity) :
    totalMass (c • f) = c * totalMass f := by
  simp only [← totalMassCLM_apply, map_smul, smul_eq_mul]

/-- Total mass commutes with subtraction. -/
theorem totalMass_sub (f g : DamageDensity) :
    totalMass (f - g) = totalMass f - totalMass g := by
  simp only [← totalMassCLM_apply, map_sub]

/-- Total mass commutes with Bochner interval integration of $L^1([0, \infty))$-valued paths. -/
theorem totalMass_intervalIntegral {F : ℝ → DamageDensity} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) :
    totalMass (∫ s in a..b, F s) = ∫ s in a..b, totalMass (F s) := by
  simp_rw [← totalMassCLM_apply]
  exact (totalMassCLM.intervalIntegral_comp_comm hF).symm

/-- The absolute value of total mass is bounded by the $L^1$ norm. -/
theorem abs_totalMass_le_norm (f : DamageDensity) : |totalMass f| ≤ ‖f‖ := by
  rw [← totalMassCLM_apply, totalMassCLM, ← L1.integral_eq]
  exact L1.norm_integral_le f

/-- Total mass of a nonnegative density is nonnegative. -/
theorem totalMass_nonneg_of_isNonnegDensity {f : DamageDensity}
    (hf : IsNonnegDensity f) : 0 ≤ totalMass f := by
  rw [totalMass_def]
  exact setIntegral_nonneg_of_ae_restrict ((isNonnegDensity_iff_ae f).mp hf)

/-- For a nonnegative density, its total mass coincides with its $L^1$ norm. -/
theorem totalMass_eq_norm_of_isNonnegDensity {f : DamageDensity}
    (hf : IsNonnegDensity f) : totalMass f = ‖f‖ := by
  rw [totalMass_def, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(isNonnegDensity_iff_ae f).mp hf] with x hx
  exact ((Real.norm_eq_abs _).trans (abs_of_nonneg hx)).symm

/-- Total mass is continuous on $L^1([0, \infty))$. -/
@[continuity]
theorem continuous_totalMass : Continuous totalMass := by
  have h : totalMass = totalMassCLM := funext fun f ↦ (totalMassCLM_apply f).symm
  rw [h]
  exact totalMassCLM.continuous

/-- Total mass is $1$-Lipschitz on $L^1([0, \infty))$. -/
theorem lipschitzWith_one_totalMass : LipschitzWith 1 totalMass := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← totalMass_sub]
  exact abs_totalMass_le_norm (f - g)

/-! ### Product Compartment Space and Finite-Horizon Path Space -/

/-- The $\ell^1$-product state space $L^1([0, \infty)) \times L^1([0, \infty))$ for stem and
terminally differentiated compartments. -/
abbrev DamagePair : Type := WithLp 1 (DamageDensity × DamageDensity)

/-- The finite-horizon Banach space
$\mathcal{X}_T = C([0, T]; L^1([0, \infty)) \times L^1([0, \infty)))$
of continuous compartment trajectories. -/
abbrev HorizonStateSpace (T : ℝ) : Type := ContinuousMap (Set.Icc (0 : ℝ) T) DamagePair

/-- The norm on $\mathcal{X}_T$ equals the supremum over $t \in [0, T]$ of
$\|P(t)\|_1 + \|W(t)\|_1$. -/
theorem horizonStateSpace_norm_eq_iSup {T : ℝ} (u : HorizonStateSpace T) :
    ‖u‖ = ⨆ t : Set.Icc (0 : ℝ) T, (‖(u t).fst‖ + ‖(u t).snd‖) := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t ↦ ?_
  exact WithLp.prod_norm_eq_of_L1 (u t)

/-- Pointwise sum of compartment $L^1$ norms is bounded by the $\mathcal{X}_T$ norm. -/
theorem norm_fst_add_norm_snd_le {T : ℝ} (u : HorizonStateSpace T) (t : Set.Icc (0 : ℝ) T) :
    ‖(u t).fst‖ + ‖(u t).snd‖ ≤ ‖u‖ := by
  rw [← WithLp.prod_norm_eq_of_L1 (u t)]
  exact ContinuousMap.norm_coe_le_norm u t

/-- A trajectory $u \in \mathcal{X}_T$ has norm at most $C$ if and only if
$\|u(t)_1\|_1 + \|u(t)_2\|_1 \le C$ for every $t \in [0, T]$ (for $0 \le T$). -/
theorem horizonStateSpace_norm_le_iff {T : ℝ} (hT : 0 ≤ T) (u : HorizonStateSpace T) {C : ℝ} :
    ‖u‖ ≤ C ↔ ∀ t : Set.Icc (0 : ℝ) T, ‖(u t).fst‖ + ‖(u t).snd‖ ≤ C := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩⟩
  simp_rw [← WithLp.prod_norm_eq_of_L1 (u _)]
  exact ContinuousMap.norm_le_of_nonempty u

/-! ### Dilation (Inheritance Push-Forward) Operator $\mathcal{T}_\alpha$ -/

private noncomputable def divEquiv {α : ℝ} (hα : 0 < α) : ℝ ≃ᵐ ℝ :=
  (Homeomorph.mulLeft₀ α⁻¹ (inv_ne_zero hα.ne')).toMeasurableEquiv

private lemma divEquiv_apply {α : ℝ} (hα : 0 < α) (x : ℝ) :
    divEquiv hα x = x / α := by
  simp [divEquiv, div_eq_inv_mul]

private lemma map_damageMeasure_divEquiv {α : ℝ} (hα : 0 < α) :
    Measure.map (divEquiv hα) damageMeasure = ENNReal.ofReal α • damageMeasure := by
  have hpre : (divEquiv hα) ⁻¹' Set.Ici (0 : ℝ) = Set.Ici (0 : ℝ) := by
    ext x
    simp [divEquiv_apply hα, le_div_iff₀ hα]
  calc
    Measure.map (divEquiv hα) (volume.restrict (Set.Ici (0 : ℝ)))
        = Measure.map (divEquiv hα) (volume.restrict ((divEquiv hα) ⁻¹' Set.Ici (0 : ℝ))) := by
      rw [hpre]
    _ = (Measure.map (divEquiv hα) volume).restrict (Set.Ici (0 : ℝ)) :=
      (Measure.restrict_map (divEquiv hα).measurable measurableSet_Ici).symm
    _ = (ENNReal.ofReal |(α⁻¹)⁻¹| • volume).restrict (Set.Ici (0 : ℝ)) := by
      change (Measure.map (α⁻¹ * ·) volume).restrict (Set.Ici (0 : ℝ)) = _
      rw [Real.map_volume_mul_left (inv_ne_zero hα.ne')]
    _ = ENNReal.ofReal α • damageMeasure := by
      rw [inv_inv, abs_of_pos hα, Measure.restrict_smul]

private lemma qmp_divEquiv {α : ℝ} (hα : 0 < α) :
    QuasiMeasurePreserving (divEquiv hα) damageMeasure damageMeasure :=
  ⟨(divEquiv hα).measurable.aemeasurable,
    by rw [map_damageMeasure_divEquiv hα]; exact Measure.smul_absolutelyContinuous⟩

private lemma integrable_dilation_fn {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ}
    (hg : Integrable g damageMeasure) :
    Integrable (fun x ↦ α⁻¹ * g (x / α)) damageMeasure := by
  have hsmul : Integrable g (ENNReal.ofReal α • damageMeasure) :=
    hg.smul_measure ENNReal.ofReal_ne_top
  rw [← map_damageMeasure_divEquiv hα] at hsmul
  have hcomp : Integrable (fun x ↦ g (x / α)) damageMeasure := by
    refine ((integrable_map_equiv (divEquiv hα) g).mp hsmul).congr ?_
    exact Eventually.of_forall fun x ↦ congrArg g (divEquiv_apply hα x)
  exact hcomp.const_mul α⁻¹

private lemma integral_dilation_fn {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    ∫ x in Set.Ici (0 : ℝ), α⁻¹ * g (x / α) = ∫ y in Set.Ici (0 : ℝ), g y := by
  calc
    ∫ x in Set.Ici (0 : ℝ), α⁻¹ * g (x / α)
        = α⁻¹ * ∫ x, g (divEquiv hα x) ∂damageMeasure := by
      simp_rw [divEquiv_apply hα]
      exact integral_const_mul α⁻¹ _
    _ = α⁻¹ * ∫ y, g y ∂(Measure.map (divEquiv hα) damageMeasure) := by
      rw [(divEquiv hα).measurableEmbedding.integral_map]
    _ = α⁻¹ * ∫ y, g y ∂(ENNReal.ofReal α • damageMeasure) := by
      rw [map_damageMeasure_divEquiv hα]
    _ = α⁻¹ * (α * ∫ y in Set.Ici (0 : ℝ), g y) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hα.le, smul_eq_mul]
    _ = ∫ y in Set.Ici (0 : ℝ), g y := by
      rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

private lemma norm_dilation_aux {α : ℝ} (hα : 0 < α) (f : DamageDensity) :
    ‖(integrable_dilation_fn hα (L1.integrable_coeFn f)).toL1
        (fun x ↦ α⁻¹ * (f : ℝ → ℝ) (x / α))‖ = ‖f‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hcoe : (integrable_dilation_fn hα (L1.integrable_coeFn f)).toL1
      (fun x ↦ α⁻¹ * (f : ℝ → ℝ) (x / α)) =ᵐ[damageMeasure]
      fun x ↦ α⁻¹ * (f : ℝ → ℝ) (x / α) :=
    Integrable.coeFn_toL1 _
  calc
    ∫ x, ‖((integrable_dilation_fn hα (L1.integrable_coeFn f)).toL1
        (fun x ↦ α⁻¹ * (f : ℝ → ℝ) (x / α))) x‖ ∂damageMeasure
        = ∫ x, α⁻¹ * ‖(f : ℝ → ℝ) (x / α)‖ ∂damageMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hα), Real.norm_eq_abs]
    _ = ∫ y, ‖(f : ℝ → ℝ) y‖ ∂damageMeasure :=
      integral_dilation_fn hα (fun y ↦ ‖(f : ℝ → ℝ) y‖)

/-- The inheritance dilation operator $[\mathcal{T}_\alpha f](x) = \alpha^{-1} f(x / \alpha)$ as
a continuous linear operator on $L^1([0, \infty))$ for any $\alpha > 0$. -/
noncomputable def dilationCLM {α : ℝ} (hα : 0 < α) : DamageDensity →L[ℝ] DamageDensity :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (integrable_dilation_fn hα (L1.integrable_coeFn f)).toL1
          (fun x ↦ α⁻¹ * (f : ℝ → ℝ) (x / α))
      map_add' := fun f g ↦ by
        ext1
        have hcomp := (qmp_divEquiv hα).ae_eq_comp (Lp.coeFn_add f g)
        filter_upwards [Integrable.coeFn_toL1
            (integrable_dilation_fn hα (L1.integrable_coeFn (f + g))),
          Integrable.coeFn_toL1 (integrable_dilation_fn hα (L1.integrable_coeFn f)),
          Integrable.coeFn_toL1 (integrable_dilation_fn hα (L1.integrable_coeFn g)),
          Lp.coeFn_add
            ((integrable_dilation_fn hα (L1.integrable_coeFn f)).toL1 _)
            ((integrable_dilation_fn hα (L1.integrable_coeFn g)).toL1 _),
          hcomp] with x hx1 hx2 hx3 hx4 hfg
        simp only [Function.comp_apply, divEquiv_apply hα, Pi.add_apply] at hfg
        rw [hx1, hx4, Pi.add_apply, hx2, hx3, hfg, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        have hcomp := (qmp_divEquiv hα).ae_eq_comp (Lp.coeFn_smul c f)
        filter_upwards [Integrable.coeFn_toL1
            (integrable_dilation_fn hα (L1.integrable_coeFn (c • f))),
          Integrable.coeFn_toL1 (integrable_dilation_fn hα (L1.integrable_coeFn f)),
          Lp.coeFn_smul c ((integrable_dilation_fn hα (L1.integrable_coeFn f)).toL1 _),
          hcomp] with x hx1 hx2 hx3 hcf
        simp only [Function.comp_apply, divEquiv_apply hα, Pi.smul_apply, smul_eq_mul] at hcf
        rw [RingHom.id_apply, hx1, hx3, Pi.smul_apply, smul_eq_mul, hx2, hcf, mul_left_comm] }
    1 (fun f ↦ by rw [one_mul]; exact (norm_dilation_aux hα f).le)

/-- Pointwise almost-everywhere formula for the dilation operator `dilationCLM`. -/
theorem dilationCLM_ae_eq {α : ℝ} (hα : 0 < α) (f : DamageDensity) :
    (dilationCLM hα f : ℝ → ℝ) =ᵐ[damageMeasure] fun x ↦ α⁻¹ * (f : ℝ → ℝ) (x / α) := by
  dsimp [dilationCLM]
  exact Integrable.coeFn_toL1 (integrable_dilation_fn hα (L1.integrable_coeFn f))

/-- The dilation operator `dilationCLM` is an isometry on $L^1([0, \infty))$. -/
@[simp, grind =]
theorem norm_dilationCLM {α : ℝ} (hα : 0 < α) (f : DamageDensity) :
    ‖dilationCLM hα f‖ = ‖f‖ := by
  dsimp [dilationCLM]
  exact norm_dilation_aux hα f

/-- The dilation operator `dilationCLM` preserves total $L^1$-mass for every
$f \in L^1([0, \infty))$. -/
@[simp, grind =]
theorem totalMass_dilationCLM {α : ℝ} (hα : 0 < α) (f : DamageDensity) :
    totalMass (dilationCLM hα f) = totalMass f := by
  rw [totalMass_def, totalMass_def]
  calc
    ∫ x in Set.Ici (0 : ℝ), (dilationCLM hα f : ℝ → ℝ) x
        = ∫ x in Set.Ici (0 : ℝ), α⁻¹ * (f : ℝ → ℝ) (x / α) :=
      integral_congr_ae (dilationCLM_ae_eq hα f)
    _ = ∫ y in Set.Ici (0 : ℝ), (f : ℝ → ℝ) y :=
      integral_dilation_fn hα (f : ℝ → ℝ)

/-- The dilation operator `dilationCLM` preserves the nonnegative cone $L^1_+([0, \infty))$. -/
theorem isNonnegDensity_dilationCLM {α : ℝ} (hα : 0 < α) {f : DamageDensity}
    (hf : IsNonnegDensity f) : IsNonnegDensity (dilationCLM hα f) := by
  rw [isNonnegDensity_iff_ae] at hf ⊢
  have hcomp := (qmp_divEquiv hα).ae hf
  filter_upwards [dilationCLM_ae_eq hα f, hcomp] with x hx1 hx2
  simp only [Pi.zero_apply, divEquiv_apply hα] at hx2
  rw [hx1]
  exact mul_nonneg (inv_nonneg.mpr hα.le) hx2

/-! ### Zero-Extension and Characteristic Shift Operator $S_a$ -/

private lemma memLp_zeroExtend (f : DamageDensity) :
    MemLp ((Set.Ici (0 : ℝ)).indicator (⇑f)) 1 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).mpr (Lp.memLp f)

private lemma norm_zeroExtend_aux (f : DamageDensity) :
    ‖(memLp_zeroExtend f).toLp ((Set.Ici (0 : ℝ)).indicator (⇑f))‖ = ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet]

/-- Isometric zero-extension of $f \in L^1([0, \infty))$ to $L^1(\mathbb{R})$. -/
noncomputable def zeroExtendCLM : DamageDensity →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_zeroExtend f).toLp ((Set.Ici (0 : ℝ)).indicator (⇑f))
      map_add' := fun f g ↦ by
        ext1
        have hind : (Set.Ici (0 : ℝ)).indicator (⇑(f + g)) =ᵐ[volume]
            fun x ↦ (Set.Ici (0 : ℝ)).indicator (⇑f) x +
              (Set.Ici (0 : ℝ)).indicator (⇑g) x := by
          filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp (Lp.coeFn_add f g)] with x hx
          by_cases hx0 : x ∈ Set.Ici (0 : ℝ)
          · simp only [Set.indicator_of_mem hx0]
            exact hx hx0
          · simp [hx0]
        filter_upwards [MemLp.coeFn_toLp (memLp_zeroExtend (f + g)),
          Lp.coeFn_add ((memLp_zeroExtend f).toLp _) ((memLp_zeroExtend g).toLp _),
          MemLp.coeFn_toLp (memLp_zeroExtend f), MemLp.coeFn_toLp (memLp_zeroExtend g),
          hind] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c f ↦ by
        ext1
        have hind : (Set.Ici (0 : ℝ)).indicator (⇑(c • f)) =ᵐ[volume]
            fun x ↦ c * (Set.Ici (0 : ℝ)).indicator (⇑f) x := by
          filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp (Lp.coeFn_smul c f)] with x hx
          by_cases hx0 : x ∈ Set.Ici (0 : ℝ)
          · simp only [Set.indicator_of_mem hx0]
            exact hx hx0
          · simp [hx0]
        filter_upwards [MemLp.coeFn_toLp (memLp_zeroExtend (c • f)),
          Lp.coeFn_smul c ((memLp_zeroExtend f).toLp _),
          MemLp.coeFn_toLp (memLp_zeroExtend f), hind] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4] }
    1 (fun f ↦ by rw [one_mul]; exact (norm_zeroExtend_aux f).le)

private lemma zeroExtendCLM_ae_eq (f : DamageDensity) :
    (zeroExtendCLM f : ℝ → ℝ) =ᵐ[volume] (Set.Ici (0 : ℝ)).indicator (⇑f) := by
  dsimp [zeroExtendCLM]
  exact MemLp.coeFn_toLp (memLp_zeroExtend f)

private lemma norm_zeroExtendCLM (f : DamageDensity) : ‖zeroExtendCLM f‖ = ‖f‖ := by
  dsimp [zeroExtendCLM]
  exact norm_zeroExtend_aux f

private lemma zeroExtendCLM_injective : Function.Injective zeroExtendCLM := by
  intro f g hfg
  have hnorm : ‖f - g‖ = 0 := by
    rw [← norm_zeroExtendCLM (f - g), map_sub, hfg, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private lemma restrictCLM_zeroExtendCLM (f : DamageDensity) :
    LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Set.Ici (0 : ℝ)) (zeroExtendCLM f) = f := by
  ext1
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Set.Ici (0 : ℝ)) (zeroExtendCLM f),
    ae_restrict_of_ae (zeroExtendCLM_ae_eq f),
    ae_restrict_mem measurableSet_Ici] with x hx1 hx2 hx3
  rw [hx1, hx2, Set.indicator_of_mem hx3]

/-- Characteristic right-shift operator $[S_a f](x) = f(x - a) \mathbf{1}_{x \ge a}$ on
$L^1([0, \infty))$, constructed by zero-extension to $L^1(\mathbb{R})$, domain translation, and
restriction back to $[0, \infty)$. -/
@[expose]
noncomputable def charShift (a : ℝ) (f : DamageDensity) : DamageDensity :=
  LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Set.Ici (0 : ℝ)) (DomAddAct.mk (-a) +ᵥ zeroExtendCLM f)

private lemma vadd_smul_Lp_eq (c : ℝᵈᵃᵃ) (r : ℝ) (g : Lp ℝ 1 (volume : Measure ℝ)) :
    c +ᵥ (r • g) = r • (c +ᵥ g) := by
  ext1
  have h1 : (fun x ↦ ((r • g : Lp ℝ 1 volume) : ℝ → ℝ) (DomAddAct.mk.symm c +ᵥ x)) =ᵐ[volume]
      fun x ↦ r * (g : ℝ → ℝ) (DomAddAct.mk.symm c +ᵥ x) := by
    have hqmp := (measurePreserving_add_left volume (DomAddAct.mk.symm c)).quasiMeasurePreserving
    exact hqmp.ae_eq_comp (Lp.coeFn_smul r g)
  filter_upwards [DomAddAct.vadd_Lp_ae_eq c (r • g), Lp.coeFn_smul r (c +ᵥ g),
    DomAddAct.vadd_Lp_ae_eq c g, h1] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]

/-- Additivity of `charShift a`. -/
theorem charShift_add_apply (a : ℝ) (f g : DamageDensity) :
    charShift a (f + g) = charShift a f + charShift a g := by
  simp only [charShift, map_add, DomAddAct.vadd_Lp_add]

/-- Scalar homogeneity of `charShift a`. -/
theorem charShift_smul_apply (a c : ℝ) (f : DamageDensity) :
    charShift a (c • f) = c • charShift a f := by
  simp only [charShift, map_smul, vadd_smul_Lp_eq]

/-- Operator norm bound `1 * ‖f‖` for `charShift a`. -/
theorem norm_charShift_le_one_mul (a : ℝ) (f : DamageDensity) :
    ‖charShift a f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, charShift]
  calc
    ‖LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Set.Ici (0 : ℝ))
        (DomAddAct.mk (-a) +ᵥ zeroExtendCLM f)‖
        ≤ ‖DomAddAct.mk (-a) +ᵥ zeroExtendCLM f‖ :=
      norm_Lp_toLp_restrict_le _ _
    _ = ‖zeroExtendCLM f‖ := DomAddAct.norm_vadd_Lp _ _
    _ = ‖f‖ := norm_zeroExtendCLM f

/-- Characteristic right-shift `charShift a` bundled as a continuous linear operator on
$L^1([0, \infty))$. -/
@[expose]
noncomputable def charShiftCLM (a : ℝ) : DamageDensity →L[ℝ] DamageDensity :=
  LinearMap.mkContinuous
    { toFun := charShift a
      map_add' := charShift_add_apply a
      map_smul' := charShift_smul_apply a }
    1 (norm_charShift_le_one_mul a)

/-- Evaluating `charShiftCLM a` recovers `charShift a`. -/
@[simp, grind =]
theorem charShiftCLM_apply (a : ℝ) (f : DamageDensity) :
    charShiftCLM a f = charShift a f := by rfl

/-- Almost-everywhere formula for the characteristic right-shift `charShift a f` on
$[0, \infty)$. -/
theorem charShift_ae_eq (a : ℝ) (f : DamageDensity) :
    (charShift a f : ℝ → ℝ) =ᵐ[damageMeasure]
      fun x ↦ if a ≤ x then (f : ℝ → ℝ) (x - a) else 0 := by
  have hshift : (fun x ↦ (zeroExtendCLM f : ℝ → ℝ) (-a + x)) =ᵐ[volume]
      fun x ↦ (Set.Ici (0 : ℝ)).indicator (⇑f) (-a + x) :=
    (measurePreserving_add_left volume (-a)).quasiMeasurePreserving.ae_eq_comp
      (zeroExtendCLM_ae_eq f)
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Set.Ici (0 : ℝ))
      (DomAddAct.mk (-a) +ᵥ zeroExtendCLM f),
    ae_restrict_of_ae (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-a)) (zeroExtendCLM f)),
    ae_restrict_of_ae hshift] with x hx1 hx2 hx3
  rw [charShift, hx1, hx2, DomAddAct.mk.symm_apply_apply, vadd_eq_add, hx3]
  simp only [Set.indicator, Set.mem_Ici, sub_eq_neg_add, le_neg_add_iff_add_le, add_zero]

/-- Shifting by $0$ acts as the identity on $L^1([0, \infty))$. -/
@[simp, grind =]
theorem charShift_zero (f : DamageDensity) : charShift 0 f = f := by
  simp [charShift, restrictCLM_zeroExtendCLM]

private lemma zeroExtendCLM_charShift_of_nonneg {a : ℝ} (ha : 0 ≤ a) (f : DamageDensity) :
    zeroExtendCLM (charShift a f) = DomAddAct.mk (-a) +ᵥ zeroExtendCLM f := by
  ext1
  have hshift : (fun x ↦ (zeroExtendCLM f : ℝ → ℝ) (-a + x)) =ᵐ[volume]
      fun x ↦ (Set.Ici (0 : ℝ)).indicator (⇑f) (-a + x) :=
    (measurePreserving_add_left volume (-a)).quasiMeasurePreserving.ae_eq_comp
      (zeroExtendCLM_ae_eq f)
  have hchar := (ae_restrict_iff' measurableSet_Ici).mp (charShift_ae_eq a f)
  filter_upwards [zeroExtendCLM_ae_eq (charShift a f),
    DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-a)) (zeroExtendCLM f),
    hshift, hchar] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, DomAddAct.mk.symm_apply_apply, vadd_eq_add, hx3]
  by_cases hx0 : x ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hx0, hx4 hx0]
    simp only [Set.indicator, Set.mem_Ici, sub_eq_neg_add, le_neg_add_iff_add_le, add_zero]
  · rw [Set.indicator_of_notMem hx0]
    have hxlt : x < 0 := lt_of_not_ge (by simpa using hx0)
    have hneg : ¬ (0 ≤ -a + x) := by linarith
    simp [Set.indicator, hneg]

/-- Semigroup property for nonnegative characteristic shifts on $L^1([0, \infty))$. -/
theorem charShift_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : DamageDensity) :
    charShift (a + b) f = charShift a (charShift b f) := by
  apply zeroExtendCLM_injective
  rw [zeroExtendCLM_charShift_of_nonneg (add_nonneg ha hb) f,
    zeroExtendCLM_charShift_of_nonneg ha (charShift b f),
    zeroExtendCLM_charShift_of_nonneg hb f]
  ext1
  have h1 := (measurePreserving_add_left volume (-a)).quasiMeasurePreserving.ae_eq_comp
    (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-b)) (zeroExtendCLM f))
  filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-(a + b))) (zeroExtendCLM f),
    DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-a)) (DomAddAct.mk (-b) +ᵥ zeroExtendCLM f),
    h1] with x hx1 hx2 hx3
  rw [hx1, hx2, DomAddAct.mk.symm_apply_apply, vadd_eq_add]
  simpa only [Function.comp_apply, DomAddAct.mk.symm_apply_apply, vadd_eq_add,
    show -(a + b) + x = -b + (-a + x) by ring] using hx3.symm

/-- Characteristic shifting $(a, f) \mapsto S_a f$ is jointly continuous in shift and density. -/
@[continuity]
theorem continuous_charShift :
    Continuous (fun p : ℝ × DamageDensity ↦ charShift p.1 p.2) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have h1 : Continuous (fun p : ℝ × DamageDensity ↦
      (DomAddAct.mk (-p.1), zeroExtendCLM p.2)) :=
    (DomAddAct.continuous_mk.comp (continuous_neg.comp continuous_fst)).prodMk
      (zeroExtendCLM.continuous.comp continuous_snd)
  have h2 : Continuous (fun p : ℝ × DamageDensity ↦
      DomAddAct.mk (-p.1) +ᵥ zeroExtendCLM p.2) :=
    continuous_vadd.comp h1
  exact (LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Set.Ici (0 : ℝ))).continuous.comp h2

/-- Characteristic shift never increases the $L^1([0, \infty))$ norm. -/
theorem norm_charShift_le (a : ℝ) (f : DamageDensity) : ‖charShift a f‖ ≤ ‖f‖ := by
  calc
    ‖charShift a f‖ ≤ ‖DomAddAct.mk (-a) +ᵥ zeroExtendCLM f‖ :=
      norm_Lp_toLp_restrict_le _ _
    _ = ‖zeroExtendCLM f‖ := DomAddAct.norm_vadd_Lp _ _
    _ = ‖f‖ := norm_zeroExtendCLM f

/-- Nonnegative characteristic shifts are $L^1([0, \infty))$ isometries. -/
theorem norm_charShift_of_nonneg {a : ℝ} (ha : 0 ≤ a) (f : DamageDensity) :
    ‖charShift a f‖ = ‖f‖ := by
  rw [← norm_zeroExtendCLM (charShift a f), zeroExtendCLM_charShift_of_nonneg ha f,
    DomAddAct.norm_vadd_Lp, norm_zeroExtendCLM]

/-- Nonnegative characteristic shifts preserve total mass on $L^1([0, \infty))$. -/
theorem totalMass_charShift_of_nonneg {a : ℝ} (ha : 0 ≤ a) (f : DamageDensity) :
    totalMass (charShift a f) = totalMass f := by
  have hint_eq : ∀ g : DamageDensity,
      totalMass g = ∫ x, (zeroExtendCLM g : ℝ → ℝ) x := fun g ↦ by
    rw [totalMass_def, ← integral_indicator measurableSet_Ici]
    exact integral_congr_ae (zeroExtendCLM_ae_eq g).symm
  rw [hint_eq (charShift a f), zeroExtendCLM_charShift_of_nonneg ha f, hint_eq f]
  calc
    ∫ x, (DomAddAct.mk (-a) +ᵥ zeroExtendCLM f : ℝ → ℝ) x
        = ∫ x, (zeroExtendCLM f : ℝ → ℝ) (-a + x) := by
      refine integral_congr_ae ?_
      filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-a)) (zeroExtendCLM f)] with x hx
      rw [hx, DomAddAct.mk.symm_apply_apply, vadd_eq_add]
    _ = ∫ x, (zeroExtendCLM f : ℝ → ℝ) x :=
      integral_add_left_eq_self (zeroExtendCLM f : ℝ → ℝ) (-a)

/-- Characteristic shifts preserve the nonnegative cone $L^1_+([0, \infty))$. -/
theorem isNonnegDensity_charShift (a : ℝ) {f : DamageDensity}
    (hf : IsNonnegDensity f) : IsNonnegDensity (charShift a f) := by
  rw [isNonnegDensity_iff_ae] at hf ⊢
  have hnonneg : ∀ᵐ x ∂volume, 0 ≤ -a + x → 0 ≤ (f : ℝ → ℝ) (-a + x) :=
    (measurePreserving_add_left volume (-a)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ici).mp hf)
  filter_upwards [charShift_ae_eq a f, ae_restrict_of_ae hnonneg] with x hx1 hx2
  rw [hx1]
  split_ifs with hax
  · rw [sub_eq_neg_add]
    exact hx2 (by linarith)
  · exact le_rfl

/-! ### Bounded Measurable Multiplication Operator -/

private lemma nonneg_of_ae_norm_le {g : ℝ → ℝ} {C : ℝ}
    (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) : 0 ≤ C := by
  have := neZero_damageMeasure
  obtain ⟨x, hx⟩ := hbd.exists
  exact le_trans (norm_nonneg (g x)) hx

private lemma integrable_mul_bounded {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g damageMeasure) (C : ℝ)
    (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) (f : DamageDensity) :
    Integrable (fun x ↦ g x * (f : ℝ → ℝ) x) damageMeasure :=
  (L1.integrable_coeFn f).bdd_mul hg hbd

private lemma norm_mul_bounded_aux {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g damageMeasure) (C : ℝ)
    (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) (f : DamageDensity) :
    ‖(integrable_mul_bounded hg C hbd f).toL1 (fun x ↦ g x * (f : ℝ → ℝ) x)‖ ≤ C * ‖f‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, ← integral_const_mul]
  have hint_mul : Integrable (fun x ↦ ‖g x‖ * ‖(f : ℝ → ℝ) x‖) damageMeasure := by
    refine (integrable_mul_bounded hg C hbd f).norm.congr (Eventually.of_forall fun x ↦ ?_)
    exact norm_mul (g x) _
  calc
    ∫ x, ‖((integrable_mul_bounded hg C hbd f).toL1 (fun x ↦ g x * (f : ℝ → ℝ) x)) x‖
        ∂damageMeasure
        = ∫ x, ‖g x‖ * ‖(f : ℝ → ℝ) x‖ ∂damageMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [Integrable.coeFn_toL1 (integrable_mul_bounded hg C hbd f)] with x hx
      rw [hx, norm_mul]
    _ ≤ ∫ x, C * ‖(f : ℝ → ℝ) x‖ ∂damageMeasure := by
      refine integral_mono_ae hint_mul ((L1.integrable_coeFn f).norm.const_mul C) ?_
      filter_upwards [hbd] with x hx
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Pointwise multiplication by an essentially bounded measurable function $g$ on
$[0, \infty)$ as a continuous linear operator on $L^1([0, \infty))$. -/
noncomputable def mulBoundedCLM (g : ℝ → ℝ)
    (hg : AEStronglyMeasurable g damageMeasure) (C : ℝ)
    (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) : DamageDensity →L[ℝ] DamageDensity :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (integrable_mul_bounded hg C hbd f).toL1 (fun x ↦ g x * (f : ℝ → ℝ) x)
      map_add' := fun f₁ f₂ ↦ by
        ext1
        filter_upwards [Integrable.coeFn_toL1 (integrable_mul_bounded hg C hbd (f₁ + f₂)),
          Integrable.coeFn_toL1 (integrable_mul_bounded hg C hbd f₁),
          Integrable.coeFn_toL1 (integrable_mul_bounded hg C hbd f₂),
          Lp.coeFn_add
            ((integrable_mul_bounded hg C hbd f₁).toL1 _)
            ((integrable_mul_bounded hg C hbd f₂).toL1 _),
          Lp.coeFn_add f₁ f₂] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [Integrable.coeFn_toL1 (integrable_mul_bounded hg C hbd (c • f)),
          Integrable.coeFn_toL1 (integrable_mul_bounded hg C hbd f),
          Lp.coeFn_smul c ((integrable_mul_bounded hg C hbd f).toL1 _),
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, smul_eq_mul, h2, h4,
          Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    C (norm_mul_bounded_aux hg C hbd)

/-- Pointwise almost-everywhere formula for `mulBoundedCLM`. -/
theorem mulBoundedCLM_ae_eq {g : ℝ → ℝ} (hg : AEStronglyMeasurable g damageMeasure)
    {C : ℝ} (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) (f : DamageDensity) :
    (mulBoundedCLM g hg C hbd f : ℝ → ℝ) =ᵐ[damageMeasure]
      fun x ↦ g x * (f : ℝ → ℝ) x := by
  dsimp [mulBoundedCLM]
  exact Integrable.coeFn_toL1 (integrable_mul_bounded hg C hbd f)

/-- $L^1([0, \infty))$ norm bound for `mulBoundedCLM` applied to a density. -/
theorem norm_mulBoundedCLM_le {g : ℝ → ℝ} (hg : AEStronglyMeasurable g damageMeasure)
    {C : ℝ} (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) (f : DamageDensity) :
    ‖mulBoundedCLM g hg C hbd f‖ ≤ C * ‖f‖ := by
  dsimp [mulBoundedCLM]
  exact norm_mul_bounded_aux hg C hbd f

/-- Operator norm bound for `mulBoundedCLM`. -/
theorem opNorm_mulBoundedCLM_le {g : ℝ → ℝ} (hg : AEStronglyMeasurable g damageMeasure)
    {C : ℝ} (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) :
    ‖mulBoundedCLM g hg C hbd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ (nonneg_of_ae_norm_le hbd) _

/-- Multiplication by a nonnegative essentially bounded function preserves $L^1_+([0, \infty))$. -/
theorem isNonnegDensity_mulBoundedCLM {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g damageMeasure) {C : ℝ}
    (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) (hg0 : 0 ≤ᵐ[damageMeasure] g)
    {f : DamageDensity} (hf : IsNonnegDensity f) :
    IsNonnegDensity (mulBoundedCLM g hg C hbd f) := by
  rw [isNonnegDensity_iff_ae] at hf ⊢
  filter_upwards [mulBoundedCLM_ae_eq hg hbd f, hg0, hf] with x hx1 hx2 hx3
  rw [hx1]
  exact mul_nonneg hx2 hx3

/-- Total mass formula for `mulBoundedCLM`. -/
theorem totalMass_mulBoundedCLM {g : ℝ → ℝ} (hg : AEStronglyMeasurable g damageMeasure)
    {C : ℝ} (hbd : ∀ᵐ x ∂damageMeasure, ‖g x‖ ≤ C) (f : DamageDensity) :
    totalMass (mulBoundedCLM g hg C hbd f) =
      ∫ x in Set.Ici (0 : ℝ), g x * (f : ℝ → ℝ) x := by
  rw [totalMass_def]
  exact integral_congr_ae (mulBoundedCLM_ae_eq hg hbd f)

/-! ### Explicit Nontrivial Density Witness -/

private lemma damageMeasure_Icc_zero_one :
    damageMeasure (Set.Icc (0 : ℝ) 1) = 1 := by
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) 1 :=
    Set.inter_eq_left.mpr fun _ hx ↦ hx.1
  rw [damageMeasure, Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc]
  norm_num

/-- Normalized indicator density $\mathbf{1}_{[0, 1]} \in L^1_+([0, \infty))$, providing a
nondegenerate witness with unit $L^1$ mass. -/
@[expose]
noncomputable def unitIntervalDensity : DamageDensity :=
  indicatorConstLp 1 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
    (by
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) 1 :=
        Set.inter_eq_left.mpr fun _ hx ↦ hx.1
      rw [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc]
      norm_num)
    (1 : ℝ)

/-- The unit-interval witness `unitIntervalDensity` is nonnegative. -/
theorem isNonnegDensity_unitIntervalDensity : IsNonnegDensity unitIntervalDensity := by
  rw [isNonnegDensity_iff_ae]
  have hcoe : (unitIntervalDensity : ℝ → ℝ) =ᵐ[damageMeasure]
      (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ) :=
    indicatorConstLp_coeFn
  filter_upwards [hcoe] with x hx
  rw [hx]
  simp only [Pi.zero_apply]
  exact Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x

/-- The unit-interval witness `unitIntervalDensity` has $L^1([0, \infty))$ norm equal to $1$. -/
theorem norm_unitIntervalDensity : ‖unitIntervalDensity‖ = 1 := by
  rw [unitIntervalDensity, norm_indicatorConstLp (c := (1 : ℝ)) one_ne_zero ENNReal.one_ne_top,
    measureReal_def]
  change ‖(1 : ℝ)‖ * (damageMeasure (Set.Icc (0 : ℝ) 1)).toReal ^ (1 / (1 : ℝ≥0∞).toReal) = 1
  rw [damageMeasure_Icc_zero_one]
  simp

/-- The unit-interval witness `unitIntervalDensity` is nonzero. -/
theorem unitIntervalDensity_ne_zero : unitIntervalDensity ≠ 0 := by
  intro h
  have hnorm : ‖unitIntervalDensity‖ = 0 := by rw [h, norm_zero]
  linarith [norm_unitIntervalDensity]

/-- The unit-interval witness `unitIntervalDensity` has total mass $1$. -/
theorem totalMass_unitIntervalDensity : totalMass unitIntervalDensity = 1 := by
  rw [totalMass_eq_norm_of_isNonnegDensity isNonnegDensity_unitIntervalDensity,
    norm_unitIntervalDensity]

/-- Dilating `unitIntervalDensity` by any $\alpha > 0$ preserves unit total mass. -/
theorem totalMass_dilationCLM_unitIntervalDensity {α : ℝ} (hα : 0 < α) :
    totalMass (dilationCLM hα unitIntervalDensity) = 1 := by
  rw [totalMass_dilationCLM, totalMass_unitIntervalDensity]

/-- Shifting `unitIntervalDensity` by any $a \ge 0$ preserves unit total mass. -/
theorem totalMass_charShift_unitIntervalDensity {a : ℝ} (ha : 0 ≤ a) :
    totalMass (charShift a unitIntervalDensity) = 1 := by
  rw [totalMass_charShift_of_nonneg ha, totalMass_unitIntervalDensity]

attribute [nolint defsWithUnderscore]
  damageMeasure DamageDensity IsNonnegDensity totalMass totalMassCLM
  DamagePair HorizonStateSpace dilationCLM zeroExtendCLM charShift
  charShiftCLM mulBoundedCLM unitIntervalDensity

end Papers.arxiv_2603_12713
