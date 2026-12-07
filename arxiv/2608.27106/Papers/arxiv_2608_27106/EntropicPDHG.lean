module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana-Elena Mirciu, Martin Benning, Elena
   Resmerita, "Primal-dual methods and acceleration for Morozov and equality constrained
   regularization", arXiv:2608.27106, https://arxiv.org/abs/2608.27106. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2608_27106.Defs
public import Papers.arxiv_2608_27106.HilbertCondatVu
public import TauCeti.MeasureTheory.Function.L1Space.Dual

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Section 6.2: Entropic PDHG (`L¹(μ) → L²(ν)`)

Formalization of Section 6.2 (Non-reflexive Banach spaces: Entropic PDHG, lines 1805–1921 of
the compiled manuscript) of Mirciu–Benning–Resmerita (`arXiv:2608.27106v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

See `README.md` (`## Formalization Notes`) for clarifications on the dual subproblem sign in
Section 6.2.1 (L1832 vs. L1844 / Alg. 5) and the convexity domain and `δ`-scaling in
Proposition 6.4 (L1858–1870, Eq. (75)) (`convexOn_entropicB_simplex`,
`exists_counterexample_entropicB_not_convex_univ`, `entropicPDHGSeq_ergodic_error_bound`,
`entropicPDHGSeq_ergodic_error_bound_unit_noise`, `entropicPDHGSeq_ergodic_error_bound_printed`).
-/

public section
open Filter Finset InformationTheory MeasureTheory Set Topology
open scoped InnerProductSpace NNReal ENNReal
namespace Papers.arxiv_2608_27106
/-! ### Part A: Adjoint on `L^∞`, Probability Simplex, Entropy, KL Divergence, and Pinsker -/
section EntropicPDHG
variable {Ω Γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace Γ] {ν : Measure Γ}
local notation "L1(" m ")" => Lp ℝ 1 m
local notation "L2(" m ")" => Lp ℝ 2 m
local notation "Linf(" m ")" => Lp ℝ ∞ m
local notation "Op12(" m ", " n ")" => Lp ℝ 1 m →L[ℝ] Lp ℝ 2 n
/-- Banach-space adjoint `K^* v ∈ L^∞(μ)` of `K : L¹(μ) →L[ℝ] L²(ν)` via `(L¹(μ))^* ≃ L^∞(μ)`. -/
@[expose] noncomputable def entropicAdjoint [IsFiniteMeasure μ] (K : Op12(μ, ν)) (v : L2(ν)) :
    Linf(μ) := (Lp.dualOneEquiv ℝ μ).symm ((InnerProductSpace.toDual ℝ L2(ν) v).comp K)
/-- Explicit formula for `entropicAdjoint`. -/
theorem entropicAdjoint_def [IsFiniteMeasure μ] (K : Op12(μ, ν)) (v : L2(ν)) :
    entropicAdjoint K v =
      (Lp.dualOneEquiv ℝ μ).symm ((InnerProductSpace.toDual ℝ L2(ν) v).comp K) := rfl
/-- Fundamental duality pairing `∫ entropicAdjoint K v * u ∂μ = ⟪v, K u⟫_ℝ`. -/
@[simp] theorem integral_entropicAdjoint_mul [IsFiniteMeasure μ] (K : Op12(μ, ν)) (v : L2(ν))
    (u : L1(μ)) : ∫ t, entropicAdjoint K v t * u t ∂μ = ⟪v, K u⟫_ℝ := by
  rw [entropicAdjoint_def, Lp.integral_dualOneEquiv_symm_mul]; rfl
/-- Pointwise almost-everywhere essential-supremum bound for `entropicAdjoint K v`. -/
theorem ae_abs_entropicAdjoint_le [IsFiniteMeasure μ] (K : Op12(μ, ν)) (v : L2(ν)) :
    ∀ᵐ t ∂μ, |entropicAdjoint K v t| ≤ ‖entropicAdjoint K v‖ := by
  have hnorm : eLpNormEssSup (entropicAdjoint K v : Ω → ℝ) μ =
      ENNReal.ofReal ‖entropicAdjoint K v‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ← Lp.eNorm_def, ofReal_norm]
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := (entropicAdjoint K v : Ω → ℝ))] with t ht
  rw [hnorm, Real.eNorm_eq_ofReal_abs] at ht
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 ht
/-- Probability simplex `Δ = {u ∈ L¹(μ) | u ≥ 0 a.e. ∧ ∫ u dμ = 1}`. -/
@[expose] def probSimplex (μ : Measure Ω) : Set L1(μ) :=
  {u | (∀ᵐ t ∂μ, 0 ≤ u t) ∧ ∫ t, u t ∂μ = 1}
/-- Set-builder characterization of `probSimplex`. -/
theorem probSimplex_def (μ : Measure Ω) :
    probSimplex μ = {u | (∀ᵐ t ∂μ, 0 ≤ u t) ∧ ∫ t, u t ∂μ = 1} := rfl
/-- Membership characterization of `probSimplex`. -/
@[simp, grind =] theorem mem_probSimplex_iff {u : L1(μ)} :
    u ∈ probSimplex μ ↔ (∀ᵐ t ∂μ, 0 ≤ u t) ∧ ∫ t, u t ∂μ = 1 := Iff.rfl
private lemma coeFn_combo_ae (a b : ℝ) (u₀ u₁ : L1(μ)) :
    (a • u₀ + b • u₁ : L1(μ)) =ᵐ[μ] fun t ↦ a * u₀ t + b * u₁ t := by
  filter_upwards [Lp.coeFn_add (a • u₀) (b • u₁), Lp.coeFn_smul a u₀, Lp.coeFn_smul b u₁] with
    t h1 h2 h3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3; rw [h1, h2, h3]
/-- Convexity of the probability simplex `probSimplex μ` in `L¹(μ)`. -/
theorem convex_probSimplex (μ : Measure Ω) : Convex ℝ (probSimplex μ) := by
  intro u hu v hv a b ha hb hab; rw [mem_probSimplex_iff] at hu hv ⊢
  refine ⟨(coeFn_combo_ae a b u v).mp (hu.1.mp (hv.1.mono fun t htv htu ht ↦
      ht ▸ add_nonneg (mul_nonneg ha htu) (mul_nonneg hb htv))),
    by rw [integral_congr_ae (coeFn_combo_ae a b u v),
      integral_add ((L1.integrable_coeFn u).const_mul a) ((L1.integrable_coeFn v).const_mul b),
      integral_const_mul, integral_const_mul, hu.2, hv.2, mul_one, mul_one, hab]⟩
private lemma integral_abs_sub_lp_eq_norm {u v : L1(μ)} : ∫ t, |u t - v t| ∂μ = ‖u - v‖ := by
  rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ((Lp.coeFn_sub u v).mono fun t ht ↦ ?_)
  dsimp only; simp only [Pi.sub_apply] at ht; rw [ht, Real.norm_eq_abs]
/-- Closedness of the probability simplex `probSimplex μ` in `L¹(μ)`. -/
theorem isClosed_probSimplex (μ : Measure Ω) : IsClosed (probSimplex μ) := by
  have hcont : Continuous (fun u : L1(μ) ↦ ∫ t, u t ∂μ) :=
    Metric.continuous_iff.2 fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ by
      rw [Real.dist_eq, ← integral_sub (L1.integrable_coeFn v) (L1.integrable_coeFn u)]
      exact (abs_integral_le_integral_abs.trans_eq integral_abs_sub_lp_eq_norm).trans_lt
        (by simpa [dist_eq_norm] using hv)⟩
  refine IsClosed.inter ((?_ : IsClosed {u : L1(μ) | ∀ᵐ t ∂μ, 0 ≤ u t}))
    (isClosed_eq hcont continuous_const)
  rw [← closure_subset_iff_isClosed]; intro u hu; rw [Metric.mem_closure_iff] at hu
  refine ae_nonneg_of_forall_setIntegral_nonneg (L1.integrable_coeFn u) fun s _ _ ↦
    le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv_mem, huv⟩ := hu ε hε
  have hdiff : |∫ t in s, v t ∂μ - ∫ t in s, u t ∂μ| ≤ ‖v - u‖ := by
    rw [← integral_sub (L1.integrable_coeFn v).integrableOn (L1.integrable_coeFn u).integrableOn]
    exact abs_integral_le_integral_abs.trans <| (setIntegral_le_integral
      ((L1.integrable_coeFn v).sub (L1.integrable_coeFn u)).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)).trans_eq integral_abs_sub_lp_eq_norm
  linarith [integral_nonneg_of_ae (ae_restrict_of_ae (s := s) hv_mem), (abs_le.mp hdiff).2,
    (by simpa [dist_eq_norm, norm_sub_rev] using huv : ‖v - u‖ < ε)]
/-- Every element of `probSimplex μ` has unit `L¹(μ)` norm. -/
theorem norm_eq_one_of_mem_probSimplex {u : L1(μ)} (hu : u ∈ probSimplex μ) : ‖u‖ = 1 := by
  rw [mem_probSimplex_iff] at hu; rw [L1.norm_eq_integral_norm, ← hu.2]
  exact integral_congr_ae (hu.1.mono fun t ht ↦ Real.norm_of_nonneg ht)
/-- Negative Boltzmann–Shannon entropy `φ(u) = ∫ u log u dμ` on `L¹(μ)`, extended by `⊤`. -/
@[expose] noncomputable def negBoltzmannEntropy (μ : Measure Ω) (u : L1(μ)) : EReal := by
  classical exact if (∀ᵐ t ∂μ, 0 ≤ u t) ∧ Integrable (fun t ↦ u t * Real.log (u t)) μ then
    ((∫ t, u t * Real.log (u t) ∂μ : ℝ) : EReal) else ⊤
/-- Explicit formula for `negBoltzmannEntropy`. -/
theorem negBoltzmannEntropy_def (μ : Measure Ω) (u : L1(μ)) : negBoltzmannEntropy μ u = by
  classical exact if (∀ᵐ t ∂μ, 0 ≤ u t) ∧ Integrable (fun t ↦ u t * Real.log (u t)) μ then
    ((∫ t, u t * Real.log (u t) ∂μ : ℝ) : EReal) else ⊤ := rfl
/-- Effective-domain characterization `negBoltzmannEntropy μ u ≠ ⊤`. -/
@[simp, grind =] theorem negBoltzmannEntropy_ne_top_iff {u : L1(μ)} :
    negBoltzmannEntropy μ u ≠ ⊤ ↔
      (∀ᵐ t ∂μ, 0 ≤ u t) ∧ Integrable (fun t ↦ u t * Real.log (u t)) μ := by
  classical rw [negBoltzmannEntropy_def]; split_ifs with h <;> simp [h]
/-- `negBoltzmannEntropy` never takes the value `⊥`. -/
theorem negBoltzmannEntropy_ne_bot (μ : Measure Ω) (u : L1(μ)) : negBoltzmannEntropy μ u ≠ ⊥ := by
  classical rw [negBoltzmannEntropy_def]; split_ifs <;> simp
/-- Real value of `negBoltzmannEntropy` on its effective domain. -/
theorem negBoltzmannEntropy_toReal_of_ne_top {u : L1(μ)} (hu : negBoltzmannEntropy μ u ≠ ⊤) :
    (negBoltzmannEntropy μ u).toReal = ∫ t, u t * Real.log (u t) ∂μ := by
  classical rw [negBoltzmannEntropy_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (negBoltzmannEntropy_ne_top_iff.1 hu) h, EReal.toReal_coe]
local notation "NBE" => negBoltzmannEntropy
private lemma mem_dom_negBoltzmannEntropy_add_smul [IsFiniteMeasure μ] {u₀ u₁ : L1(μ)}
    (hu₀ : NBE μ u₀ ≠ ⊤) (hu₁ : NBE μ u₁ ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : let u := a • u₀ + b • u₁
    NBE μ u ≠ ⊤ ∧ (NBE μ u).toReal ≤ a * (NBE μ u₀).toReal + b * (NBE μ u₁).toReal := by
  intro u; have h0 := negBoltzmannEntropy_ne_top_iff.1 hu₀
  have h1 := negBoltzmannEntropy_ne_top_iff.1 hu₁; have hcomb := coeFn_combo_ae a b u₀ u₁
  have hnn : ∀ᵐ t ∂μ, 0 ≤ u t := hcomb.mp (h0.1.mp (h1.1.mono fun t ht1 ht0 ht ↦
    ht ▸ add_nonneg (mul_nonneg ha ht0) (mul_nonneg hb ht1)))
  let rhs : Ω → ℝ := fun t ↦ a * (u₀ t * Real.log (u₀ t)) + b * (u₁ t * Real.log (u₁ t))
  have hhi_int : Integrable rhs μ :=
    ((h0.2.const_mul a).add (h1.2.const_mul b)).congr (ae_of_all _ fun _ ↦ rfl)
  have hconv_ae : ∀ᵐ t ∂μ, u t * Real.log (u t) ≤ rhs t := hcomb.mp (h0.1.mp (h1.1.mono
    fun t ht1 ht0 htu ↦ by simpa only [u, rhs, smul_eq_mul, htu] using
      Real.convexOn_mul_log.2 (Set.mem_Ici.2 ht0) (Set.mem_Ici.2 ht1) ha hb hab))
  have hu_int : Integrable (fun t ↦ u t * Real.log (u t)) μ :=
    (((L1.integrable_coeFn u).sub (integrable_const 1)).norm.add hhi_int.norm).mono'
      ((Lp.aestronglyMeasurable u).mul
        (Lp.aestronglyMeasurable u).aemeasurable.log.aestronglyMeasurable) <|
      hnn.mp (hconv_ae.mono fun t hhi htnn ↦ by
        have hkl := klFun_nonneg htnn; rw [klFun_apply] at hkl
        dsimp only [Pi.add_apply, Pi.sub_apply]; simp only [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [neg_abs_le (u t - 1), abs_nonneg (rhs t)],
          by linarith [le_abs_self (rhs t), abs_nonneg (u t - 1)]⟩)
  have hu_ne : NBE μ u ≠ ⊤ := negBoltzmannEntropy_ne_top_iff.2 ⟨hnn, hu_int⟩
  exact ⟨hu_ne, by
    rw [negBoltzmannEntropy_toReal_of_ne_top hu_ne, negBoltzmannEntropy_toReal_of_ne_top hu₀,
      negBoltzmannEntropy_toReal_of_ne_top hu₁, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h0.2.const_mul a) (h1.2.const_mul b)]
    exact integral_mono_ae hu_int hhi_int hconv_ae⟩
/-- Convexity of `negBoltzmannEntropy` on its effective domain. -/
theorem convexOn_negBoltzmannEntropy [IsFiniteMeasure μ] :
    ConvexOn ℝ {u : L1(μ) | NBE μ u ≠ ⊤} (fun u ↦ (NBE μ u).toReal) :=
  ⟨fun _ h0 _ h1 _ _ ha hb hab ↦ (mem_dom_negBoltzmannEntropy_add_smul h0 h1 ha hb hab).1,
   fun _ h0 _ h1 _ _ ha hb hab ↦ (mem_dom_negBoltzmannEntropy_add_smul h0 h1 ha hb hab).2⟩
/-- Regularity domain `dom ∂φ = {u ∈ L¹(μ) | ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ u ≤ c₂ a.e.}`. -/
@[expose] def entropicRegSet (μ : Measure Ω) : Set L1(μ) :=
  {u | ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᵐ t ∂μ, c₁ ≤ u t ∧ u t ≤ c₂}
/-- Set-builder characterization of `entropicRegSet`. -/
theorem entropicRegSet_def (μ : Measure Ω) :
    entropicRegSet μ = {u | ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᵐ t ∂μ, c₁ ≤ u t ∧ u t ≤ c₂} := rfl
/-- Membership characterization of `entropicRegSet`. -/
@[simp, grind =] theorem mem_entropicRegSet_iff {u : L1(μ)} :
    u ∈ entropicRegSet μ ↔ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᵐ t ∂μ, c₁ ≤ u t ∧ u t ≤ c₂ := Iff.rfl
/-- Nonemptiness of `entropicRegSet μ ∩ probSimplex μ` via uniform density `(μ.real univ)⁻¹`. -/
theorem entropicRegSet_inter_probSimplex_nonempty [IsFiniteMeasure μ] [NeZero μ] :
    (entropicRegSet μ ∩ probSimplex μ).Nonempty :=
  let hμ : 0 < μ.real Set.univ := ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ _)
  let c : ℝ := (μ.real Set.univ)⁻¹; let hmem : MemLp (fun _ : Ω ↦ c) 1 μ := memLp_const c
  ⟨hmem.toLp (fun _ ↦ c), ⟨c, c, inv_pos.2 hμ, hmem.coeFn_toLp.mono fun _ ht ↦
      ht ▸ ⟨le_rfl, le_rfl⟩⟩, hmem.coeFn_toLp.mono fun _ ht ↦ ht ▸ (inv_pos.2 hμ).le, by
    rw [integral_congr_ae hmem.coeFn_toLp, integral_const, smul_eq_mul, mul_inv_cancel₀ hμ.ne']⟩
/-- Nonemptiness of `probSimplex μ` for any nonzero finite measure `μ`. -/
theorem probSimplex_nonempty [IsFiniteMeasure μ] [NeZero μ] : (probSimplex μ).Nonempty :=
  let ⟨u, _, hu⟩ := entropicRegSet_inter_probSimplex_nonempty (μ := μ); ⟨u, hu⟩
private lemma abs_log_le_max_of_Icc {c₁ c₂ x : ℝ} (hc₁ : 0 < c₁) (hx : c₁ ≤ x ∧ x ≤ c₂) :
    |Real.log x| ≤ max |Real.log c₁| |Real.log c₂| := abs_le.mpr
  ⟨by linarith [Real.log_le_log hc₁ hx.1, neg_abs_le (Real.log c₁),
      le_max_left |Real.log c₁| |Real.log c₂|],
    by linarith [Real.log_le_log (hc₁.trans_le hx.1) hx.2, le_abs_self (Real.log c₂),
      le_max_right |Real.log c₁| |Real.log c₂|]⟩
/-- Essential boundedness of `log u` for `u ∈ entropicRegSet μ`. -/
theorem log_memLp_infty_of_mem_entropicRegSet {u : L1(μ)} (hu : u ∈ entropicRegSet μ) :
    MemLp (fun t ↦ Real.log (u t)) ∞ μ :=
  let ⟨c₁, c₂, hc₁, h⟩ := mem_entropicRegSet_iff.1 hu
  memLp_top_of_bound (Lp.aestronglyMeasurable u).aemeasurable.log.aestronglyMeasurable
    (max |Real.log c₁| |Real.log c₂|)
    (h.mono fun _ ht ↦ by rw [Real.norm_eq_abs]; exact abs_log_le_max_of_Icc hc₁ ht)
/-- Finiteness of `negBoltzmannEntropy` on `entropicRegSet μ`. -/
theorem negBoltzmannEntropy_ne_top_of_mem_entropicRegSet [IsFiniteMeasure μ] {u : L1(μ)}
    (hu : u ∈ entropicRegSet μ) : NBE μ u ≠ ⊤ :=
  let ⟨c₁, c₂, hc₁, h⟩ := mem_entropicRegSet_iff.1 hu
  negBoltzmannEntropy_ne_top_iff.2 ⟨h.mono fun _ ht ↦ hc₁.le.trans ht.1, Integrable.of_bound
    ((Lp.aestronglyMeasurable u).mul
      (Lp.aestronglyMeasurable u).aemeasurable.log.aestronglyMeasurable)
    (max 0 c₂ * max |Real.log c₁| |Real.log c₂|) (h.mono fun _ ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc₁.le.trans ht.1)]
      exact mul_le_mul (ht.2.trans (le_max_right 0 c₂)) (abs_log_le_max_of_Icc hc₁ ht)
        (abs_nonneg _) (le_max_left 0 c₂))⟩
/-- Kullback–Leibler divergence `klDivLp μ u v = ∫ (u log(u/v) - u + v) dμ` on `L¹(μ)`. -/
@[expose] noncomputable def klDivLp (μ : Measure Ω) (u v : L1(μ)) : ℝ :=
  ∫ t, (u t * Real.log (u t / v t) - u t + v t) ∂μ
/-- Explicit integral formula for `klDivLp`. -/
theorem klDivLp_def (μ : Measure Ω) (u v : L1(μ)) :
    klDivLp μ u v = ∫ t, (u t * Real.log (u t / v t) - u t + v t) ∂μ := rfl
/-- Vanishing of `klDivLp` along the diagonal. -/
@[simp, grind =] theorem klDivLp_self (μ : Measure Ω) (u : L1(μ)) : klDivLp μ u u = 0 := by
  rw [klDivLp_def, show (fun t ↦ u t * Real.log (u t / u t) - u t + u t) = fun _ ↦ 0 by
    ext t; by_cases ht : u t = 0 <;> simp [ht], integral_zero]
/-- On `probSimplex μ`, `klDivLp μ u v` simplifies to `∫ u log(u / v) ∂μ`. -/
theorem klDivLp_eq_integral_mul_log_div {u v : L1(μ)} (hu : u ∈ probSimplex μ)
    (hv : v ∈ probSimplex μ) (hint : Integrable (fun t ↦ u t * Real.log (u t / v t)) μ) :
    klDivLp μ u v = ∫ t, u t * Real.log (u t / v t) ∂μ := by
  have hneg : Integrable (fun t ↦ -u t) μ := (L1.integrable_coeFn u).neg
  have hrest : Integrable (fun t ↦ -u t + v t) μ := hneg.add (L1.integrable_coeFn v)
  rw [klDivLp_def, show (fun t ↦ u t * Real.log (u t / v t) - u t + v t) =
      fun t ↦ u t * Real.log (u t / v t) + (-u t + v t) by ext t; ring,
    integral_add hint hrest, integral_add hneg (L1.integrable_coeFn v), integral_neg,
    (mem_probSimplex_iff.1 hu).2, (mem_probSimplex_iff.1 hv).2]; ring
private lemma klDiv_withDensity_of_integrable [IsFiniteMeasure μ] {u v : L1(μ)}
    (hu : u ∈ probSimplex μ) (hv : v ∈ probSimplex μ) (hnull : ∀ᵐ t ∂μ, v t = 0 → u t = 0)
    (hint : Integrable (fun t ↦ u t * Real.log (u t / v t)) μ) :
    klDiv (μ.withDensity fun t ↦ ENNReal.ofReal (u t))
        (μ.withDensity fun t ↦ ENNReal.ofReal (v t)) ≠ ⊤ ∧
      (klDiv (μ.withDensity fun t ↦ ENNReal.ofReal (u t))
          (μ.withDensity fun t ↦ ENNReal.ofReal (v t))).toReal = klDivLp μ u v ∧
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 ≤ klDivLp μ u v := by
  have hu_m := mem_probSimplex_iff.1 hu; have hv_m := mem_probSimplex_iff.1 hv
  set um := (Lp.aestronglyMeasurable u).mk u; set vm := (Lp.aestronglyMeasurable v).mk v
  set g : Ω → ℝ := fun t ↦ max (vm t) 0
  set f : Ω → ℝ := fun t ↦ if g t = 0 then 0 else max (um t) 0
  have hg_m : Measurable g :=
    (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable.max measurable_const
  have hf_m : Measurable f := Measurable.ite (hg_m (measurableSet_singleton 0)) measurable_const
    ((Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable.max measurable_const)
  have hg_ae : v =ᵐ[μ] g := (Lp.aestronglyMeasurable v).ae_eq_mk.mp <|
    hv_m.1.mono fun t hnn hmk ↦ by dsimp [g, vm]; rw [← hmk, max_eq_left hnn]
  have hf_ae : u =ᵐ[μ] f := by
    filter_upwards [(Lp.aestronglyMeasurable u).ae_eq_mk, hu_m.1, hg_ae, hnull] with
      t hmk hnn hvg hnl
    dsimp [f, um]; split_ifs with h0; · exact hnl (hvg.trans h0)
    · rw [← hmk, max_eq_left hnn]
  have hf0 : ∀ t, 0 ≤ f t := fun t ↦ by dsimp [f]; split_ifs <;> simp
  have hg0 : ∀ t, 0 ≤ g t := fun _ ↦ le_max_right _ _
  have hnl_fg : ∀ t, g t = 0 → f t = 0 := fun t h0 ↦ by dsimp [f]; simp [h0]
  set ρf := μ.withDensity (fun t ↦ ENNReal.ofReal (f t))
  set ρg := μ.withDensity (fun t ↦ ENNReal.ofReal (g t))
  have mkProb : ∀ {h : Ω → ℝ}, (∀ t, 0 ≤ h t) → Integrable h μ → ∫ t, h t ∂μ = 1 →
      IsProbabilityMeasure (μ.withDensity fun t ↦ ENNReal.ofReal (h t)) := fun h0 hi h1 ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]⟩
  have hpf := mkProb hf0 ((L1.integrable_coeFn u).congr hf_ae)
    ((integral_congr_ae hf_ae.symm).trans hu_m.2)
  have hpg := mkProb hg0 ((L1.integrable_coeFn v).congr hg_ae)
    ((integral_congr_ae hg_ae.symm).trans hv_m.2)
  have hdiv_m : Measurable (fun t ↦ ENNReal.ofReal (f t / g t)) := (hf_m.div hg_m).ennreal_ofReal
  have hwd : ρf = ρg.withDensity (fun t ↦ ENNReal.ofReal (f t / g t)) := by
    dsimp [ρf, ρg]; rw [← withDensity_mul μ hg_m.ennreal_ofReal hdiv_m]; congr 1; ext t
    rcases (hg0 t).eq_or_lt with h0 | hp; · simp [h0.symm, hnl_fg t h0.symm]
    · rw [Pi.mul_apply, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
  have hac : ρf ≪ ρg := hwd ▸ withDensity_absolutelyContinuous _ _
  have hrn : ρf.rnDeriv ρg =ᵐ[ρg] fun t ↦ ENNReal.ofReal (f t / g t) :=
    hwd ▸ Measure.rnDeriv_withDensity ρg hdiv_m
  have hllr : llr ρf ρg =ᵐ[ρf] fun t ↦ Real.log (f t / g t) := by
    filter_upwards [hac.ae_le hrn] with t ht
    rw [llr_def]; dsimp only at ht ⊢; rw [ht, ENNReal.toReal_ofReal (div_nonneg (hf0 t) (hg0 t))]
  have hlt : ∀ᵐ t ∂μ, ENNReal.ofReal (f t) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_llr : Integrable (llr ρf ρg) ρf := (integrable_congr hllr).mpr <|
    (integrable_withDensity_iff_integrable_smul' hf_m.ennreal_ofReal hlt).2 <|
      hint.congr <| hf_ae.mp <| hg_ae.mono fun t hvg huf ↦ by
        dsimp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (hf0 t), huf, hvg]
  have hne_top : klDiv ρf ρg ≠ ⊤ := klDiv_ne_top hac hint_llr
  have htoReal : (klDiv ρf ρg).toReal = klDivLp μ u v := by
    rw [toReal_klDiv hac hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
      klDivLp_eq_integral_mul_log_div hu hv hint, integral_congr_ae hllr,
      integral_withDensity_eq_integral_toReal_smul hf_m.ennreal_ofReal hlt]
    exact integral_congr_ae (hf_ae.mp (hg_ae.mono fun t hvg huf ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hf0 t), smul_eq_mul, huf, hvg]))
  have htv_eq : tvDist ρf ρg = ‖u - v‖ := by
    rw [tvDist_eq_integral_abs_rnDeriv_of_ac hac, integral_congr_ae (hrn.mono fun t ht ↦ by
        rw [ht, ENNReal.toReal_ofReal (div_nonneg (hf0 t) (hg0 t))]),
      integral_withDensity_eq_integral_toReal_smul hg_m.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_abs_sub_lp_eq_norm]
    refine integral_congr_ae (hf_ae.mp (hg_ae.mono fun t hvg huf ↦ ?_))
    dsimp only; rw [ENNReal.toReal_ofReal (hg0 t), smul_eq_mul, huf, hvg]
    rcases (hg0 t).eq_or_lt with h0 | hp; · simp [h0.symm, hnl_fg t h0.symm]
    · rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, abs_sub_comm (f t) (g t)]
      congr 1; field_simp [hp.ne']
  rw [show (μ.withDensity fun t ↦ ENNReal.ofReal (u t)) = ρf from
      withDensity_congr_ae (hf_ae.mono fun _ ht ↦ by simp [ht]),
    show (μ.withDensity fun t ↦ ENNReal.ofReal (v t)) = ρg from
      withDensity_congr_ae (hg_ae.mono fun _ ht ↦ by simp [ht])]
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hne_top)
    (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := ρf) (ν := ρg))
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat, htoReal] at h1
  change tvDist ρf ρg ^ 2 ≤ 2 * klDivLp μ u v at h1; rw [htv_eq] at h1
  exact ⟨hne_top, htoReal, by linarith⟩
private lemma mul_log_div_eq_sub {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    a * Real.log (a / c) = a * Real.log a - a * Real.log c :=
  ha.eq_or_lt.elim (fun h ↦ by simp [← h]) fun hp ↦ by rw [Real.log_div hp.ne' hc.ne']; ring
private lemma integrable_mul_log_div_of_mem_entropicRegSet [IsFiniteMeasure μ]
    {u v : L1(μ)} (hu_ent : NBE μ u ≠ ⊤) (hv : v ∈ entropicRegSet μ) :
    Integrable (fun t ↦ u t * Real.log (u t / v t)) μ :=
  let hu := negBoltzmannEntropy_ne_top_iff.1 hu_ent
  let ⟨_, _, hc₁, hv_bnd⟩ := mem_entropicRegSet_iff.1 hv
  (hu.2.sub (((Lp.memLp u).mul
      (log_memLp_infty_of_mem_entropicRegSet hv)).integrable le_rfl)).congr
    (hu.1.mp (hv_bnd.mono fun _ htv htu ↦ (mul_log_div_eq_sub htu (hc₁.trans_le htv.1)).symm))
/-- Bridge between `InformationTheory.klDiv` of density measures and `klDivLp`. -/
theorem klDiv_withDensity_eq_klDivLp [IsFiniteMeasure μ] {u v : L1(μ)}
    (hu : u ∈ probSimplex μ) (hu_ent : NBE μ u ≠ ⊤) (hv : v ∈ entropicRegSet μ)
    (hv_simp : v ∈ probSimplex μ) :
    klDiv (μ.withDensity fun t ↦ ENNReal.ofReal (u t))
        (μ.withDensity fun t ↦ ENNReal.ofReal (v t)) ≠ ⊤ ∧
      (klDiv (μ.withDensity fun t ↦ ENNReal.ofReal (u t))
          (μ.withDensity fun t ↦ ENNReal.ofReal (v t))).toReal = klDivLp μ u v ∧
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 ≤ klDivLp μ u v :=
  let ⟨_, _, hc₁, hv_bnd⟩ := mem_entropicRegSet_iff.1 hv
  klDiv_withDensity_of_integrable hu hv_simp
    (hv_bnd.mono fun _ ht hv0 ↦ absurd hv0 (hc₁.trans_le ht.1).ne')
    (integrable_mul_log_div_of_mem_entropicRegSet hu_ent hv)
/-- **Pinsker's inequality on `probSimplex`**: `(1 / 2) ‖u - v‖_1^2 ≤ klDivLp μ u v`. -/
theorem pinsker_probSimplex_le_klDivLp [IsFiniteMeasure μ] {u v : L1(μ)}
    (hu : u ∈ probSimplex μ) (hu_ent : NBE μ u ≠ ⊤) (hv : v ∈ entropicRegSet μ)
    (hv_simp : v ∈ probSimplex μ) : (1 / 2 : ℝ) * ‖u - v‖ ^ 2 ≤ klDivLp μ u v :=
  (klDiv_withDensity_eq_klDivLp hu hu_ent hv hv_simp).2.2
/-- Nonnegativity of `klDivLp μ u v` when `u ≥ 0` a.e. and `v ∈ entropicRegSet μ`. -/
theorem klDivLp_nonneg_of_mem_entropicRegSet {u v : L1(μ)}
    (hu_nn : ∀ᵐ t ∂μ, 0 ≤ u t) (hv : v ∈ entropicRegSet μ) : 0 ≤ klDivLp μ u v := by
  obtain ⟨c₁, _, hc₁, hv_bnd⟩ := mem_entropicRegSet_iff.1 hv; rw [klDivLp_def]
  refine integral_nonneg_of_ae (hu_nn.mp (hv_bnd.mono fun t htv htu ↦ ?_))
  have hv_pos : 0 < v t := hc₁.trans_le htv.1
  have hkl := klFun_nonneg (div_nonneg htu hv_pos.le); rw [klFun_apply] at hkl
  have hmul := mul_le_mul_of_nonneg_left hkl hv_pos.le
  rw [mul_zero, mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hv_pos.ne'] at hmul
  dsimp only [Pi.zero_apply]; linarith
private lemma abs_mul_log_le_of_mul_le {a u v : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hle : a * u ≤ v) :
    a * |u * Real.log v| ≤ |v * Real.log v| := by
  rcases ((mul_nonneg ha.le hu).trans hle).eq_or_lt with h0 | hv_pos
  · simp [show u = 0 by nlinarith [hle.trans_eq h0.symm], h0.symm]
  · rcases le_or_gt v 1 with hv1 | hv1
    · have hl := Real.log_nonpos hv_pos.le hv1; have := mul_le_mul_of_nonpos_right hle hl
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hl),
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hv_pos.le hl)]; linarith
    · have hl := Real.log_pos hv1; have := mul_le_mul_of_nonneg_right hle hl.le
      rw [abs_of_nonneg (mul_nonneg hu hl.le), abs_of_nonneg (mul_nonneg hv_pos.le hl.le)]
      linarith
private lemma pinsker_midpoint_left [IsFiniteMeasure μ] {u₀ u₁ : L1(μ)}
    (hu₀ : u₀ ∈ probSimplex μ) (hu₀_ent : NBE μ u₀ ≠ ⊤) (hu₁ : u₁ ∈ probSimplex μ)
    (hu₁_ent : NBE μ u₁ ≠ ⊤) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let u_t : L1(μ) := (1 - t) • u₀ + t • u₁
    Integrable (fun x ↦ u₀ x * Real.log (u₀ x / u_t x)) μ ∧
      (1 / 2 : ℝ) * ‖u₀ - u_t‖ ^ 2 ≤ klDivLp μ u₀ u_t := by
  intro u_t; have ha_pos : 0 < 1 - t := sub_pos.2 ht1
  have hent₀ := negBoltzmannEntropy_ne_top_iff.1 hu₀_ent
  have hent_t := negBoltzmannEntropy_ne_top_iff.1
    (mem_dom_negBoltzmannEntropy_add_smul hu₀_ent hu₁_ent ha_pos.le ht0.le (by ring)).1
  have hle_ae : ∀ᵐ x ∂μ, (1 - t) * u₀ x ≤ u_t x := (coeFn_combo_ae (1 - t) t u₀ u₁).mp
    ((mem_probSimplex_iff.1 hu₁).1.mono fun x hx1 hx ↦
      hx ▸ le_add_of_nonneg_right (mul_nonneg ht0.le hx1))
  have hu₀_log_ut : Integrable (fun x ↦ u₀ x * Real.log (u_t x)) μ :=
    (hent_t.2.norm.const_mul (1 - t)⁻¹).mono' ((Lp.aestronglyMeasurable u₀).mul
      (Lp.aestronglyMeasurable u_t).aemeasurable.log.aestronglyMeasurable) <|
      hle_ae.mp <| (mem_probSimplex_iff.1 hu₀).1.mono fun x hx0 hle ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, show |u₀ x * Real.log (u_t x)| =
          (1 - t)⁻¹ * ((1 - t) * |u₀ x * Real.log (u_t x)|) by field_simp [ha_pos.ne']]
        exact mul_le_mul_of_nonneg_left (abs_mul_log_le_of_mul_le ha_pos hx0 hle) (by positivity)
  have hint_u : Integrable (fun x ↦ u₀ x * Real.log (u₀ x / u_t x)) μ :=
    (hent₀.2.sub hu₀_log_ut).congr <| hle_ae.mp <|
      (mem_probSimplex_iff.1 hu₀).1.mono fun _ hx0 hle ↦
        hx0.eq_or_lt.elim (fun h0 ↦ by simp [← h0]) fun hp ↦
          (mul_log_div_eq_sub hp.le ((mul_pos ha_pos hp).trans_le hle)).symm
  exact ⟨hint_u, (klDiv_withDensity_of_integrable hu₀
    (convex_probSimplex μ hu₀ hu₁ ha_pos.le ht0.le (by ring))
    (hle_ae.mp <| (mem_probSimplex_iff.1 hu₀).1.mono fun _ hx0 hle htx ↦
      (mul_eq_zero.1 (le_antisymm (hle.trans_eq htx)
        (mul_nonneg ha_pos.le hx0))).resolve_left ha_pos.ne') hint_u).2.2⟩
/-- Identity `(1-t)φ(u₀)+tφ(u₁)-φ((1-t)u₀+tu₁) = (1-t)KL(u₀,u_t)+tKL(u₁,u_t)`. -/
theorem negBoltzmannEntropy_convex_comb_eq_klDivLp [IsFiniteMeasure μ] {u₀ u₁ : L1(μ)}
    (hu₀ : u₀ ∈ probSimplex μ) (hu₀_ent : NBE μ u₀ ≠ ⊤) (hu₁ : u₁ ∈ probSimplex μ)
    (hu₁_ent : NBE μ u₁ ≠ ⊤) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let u_t : L1(μ) := (1 - t) • u₀ + t • u₁
    (1 - t) * (NBE μ u₀).toReal + t * (NBE μ u₁).toReal - (NBE μ u_t).toReal =
      (1 - t) * klDivLp μ u₀ u_t + t * klDivLp μ u₁ u_t := by
  intro u_t; have hleft := (pinsker_midpoint_left hu₀ hu₀_ent hu₁ hu₁_ent ht0 ht1).1
  have hu_t_simp := convex_probSimplex μ hu₀ hu₁ (sub_nonneg.2 ht1.le) ht0.le (by ring)
  have hu_t_ent := (mem_dom_negBoltzmannEntropy_add_smul hu₀_ent hu₁_ent
    (sub_nonneg.2 ht1.le) ht0.le (by ring)).1
  have hright : Integrable (fun x ↦ u₁ x * Real.log (u₁ x / u_t x)) μ := by
    have h := (pinsker_midpoint_left hu₁ hu₁_ent hu₀ hu₀_ent (sub_pos.2 ht1) (by linarith)).1
    rwa [show (1 - (1 - t)) • u₁ + (1 - t) • u₀ = u_t by dsimp [u_t]; module] at h
  have hent₀ := negBoltzmannEntropy_ne_top_iff.1 hu₀_ent
  have hent₁ := negBoltzmannEntropy_ne_top_iff.1 hu₁_ent
  have hent_t := negBoltzmannEntropy_ne_top_iff.1 hu_t_ent
  have hlhs_int : Integrable (fun x ↦
      (1 - t) * (u₀ x * Real.log (u₀ x)) + t * (u₁ x * Real.log (u₁ x))) μ :=
    ((hent₀.2.const_mul _).add (hent₁.2.const_mul _)).congr (ae_of_all _ fun _ ↦ rfl)
  rw [negBoltzmannEntropy_toReal_of_ne_top hu₀_ent, negBoltzmannEntropy_toReal_of_ne_top hu₁_ent,
    negBoltzmannEntropy_toReal_of_ne_top hu_t_ent, klDivLp_eq_integral_mul_log_div hu₀ hu_t_simp
      hleft, klDivLp_eq_integral_mul_log_div hu₁ hu_t_simp hright, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hent₀.2.const_mul _) (hent₁.2.const_mul _),
    ← integral_sub hlhs_int hent_t.2, ← integral_add (hleft.const_mul _) (hright.const_mul _)]
  refine integral_congr_ae <| (coeFn_combo_ae (1 - t) t u₀ u₁).mp <|
    hent₀.1.mp <| hent₁.1.mono fun x hx1 hx0 hxt ↦ ?_
  change (1 - t) * (u₀ x * Real.log (u₀ x)) + t * (u₁ x * Real.log (u₁ x)) -
    u_t x * Real.log (u_t x) = (1 - t) * (u₀ x * Real.log (u₀ x / u_t x)) +
      t * (u₁ x * Real.log (u₁ x / u_t x))
  have hsplit : ∀ {z a b : ℝ}, 0 ≤ z → 0 < a → 0 ≤ b → u_t x = a * z + b →
      z * Real.log (z / u_t x) = z * Real.log z - z * Real.log (u_t x) := fun hz ha _ _ ↦
    hz.eq_or_lt.elim (fun h0 ↦ by simp [← h0]) fun hp ↦
      mul_log_div_eq_sub hp.le (by linarith [mul_pos ha hp])
  rw [hsplit hx0 (sub_pos.2 ht1) (mul_nonneg ht0.le hx1) hxt,
    hsplit hx1 ht0 (mul_nonneg (sub_nonneg.2 ht1.le) hx0) (by linarith), hxt]; ring
/-- Strong convexity of `negBoltzmannEntropy` along `probSimplex` (Eq. (76), L1889). -/
theorem negBoltzmannEntropy_strong_convex_midpoint [IsFiniteMeasure μ] {u₀ u₁ : L1(μ)}
    (hu₀ : u₀ ∈ probSimplex μ) (hu₀_ent : NBE μ u₀ ≠ ⊤) (hu₁ : u₁ ∈ probSimplex μ)
    (hu₁_ent : NBE μ u₁ ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (NBE μ ((1 - t) • u₀ + t • u₁)).toReal ≤
      (1 - t) * (NBE μ u₀).toReal + t * (NBE μ u₁).toReal -
        t * (1 - t) / 2 * ‖u₁ - u₀‖ ^ 2 := by
  rcases ht0.eq_or_lt with rfl | ht0_p; · simp
  rcases ht1.eq_or_lt with rfl | ht1_l; · simp
  set u_t : L1(μ) := (1 - t) • u₀ + t • u₁
  have hid := negBoltzmannEntropy_convex_comb_eq_klDivLp hu₀ hu₀_ent hu₁ hu₁_ent ht0_p ht1_l
  have hleft := (pinsker_midpoint_left hu₀ hu₀_ent hu₁ hu₁_ent ht0_p ht1_l).2
  have hright : (1 / 2 : ℝ) * ‖u₁ - u_t‖ ^ 2 ≤ klDivLp μ u₁ u_t := by
    have h := (pinsker_midpoint_left hu₁ hu₁_ent hu₀ hu₀_ent (sub_pos.2 ht1_l) (by linarith)).2
    rwa [show (1 - (1 - t)) • u₁ + (1 - t) • u₀ = u_t by dsimp [u_t]; module] at h
  rw [show u₀ - u_t = (-t) • (u₁ - u₀) by dsimp [u_t]; module, norm_smul, norm_neg,
    Real.norm_of_nonneg ht0_p.le, mul_pow] at hleft
  rw [show u₁ - u_t = (1 - t) • (u₁ - u₀) by dsimp [u_t]; module, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.2 ht1_l.le), mul_pow] at hright
  linarith [add_le_add (mul_le_mul_of_nonneg_left hleft (sub_pos.2 ht1_l).le)
      (mul_le_mul_of_nonneg_left hright ht0_p.le),
    show (1 - t) * ((1 / 2 : ℝ) * (t ^ 2 * ‖u₁ - u₀‖ ^ 2)) +
      t * ((1 / 2 : ℝ) * ((1 - t) ^ 2 * ‖u₁ - u₀‖ ^ 2)) =
      t * (1 - t) / 2 * ‖u₁ - u₀‖ ^ 2 by ring]
/-- Three-point identity for `klDivLp`: `KL(u,v) + KL(v,w) - KL(u,w) = ∫ (u-v)(log w - log v)`. -/
theorem klDivLp_three_point [IsFiniteMeasure μ] {u v w : L1(μ)}
    (hu_ent : NBE μ u ≠ ⊤) (hv : v ∈ entropicRegSet μ) (hw : w ∈ entropicRegSet μ) :
    klDivLp μ u v + klDivLp μ v w - klDivLp μ u w =
      ∫ t, (u t - v t) * (Real.log (w t) - Real.log (v t)) ∂μ := by
  have hu := negBoltzmannEntropy_ne_top_iff.1 hu_ent
  obtain ⟨c₁, _, hc₁, hv_bnd⟩ := mem_entropicRegSet_iff.1 hv
  obtain ⟨d₁, _, hd₁, hw_bnd⟩ := mem_entropicRegSet_iff.1 hw
  have hint : ∀ {a b : L1(μ)}, NBE μ a ≠ ⊤ → b ∈ entropicRegSet μ →
      Integrable (fun t ↦ a t * Real.log (a t / b t) - a t + b t) μ := fun ha hb ↦
    ((integrable_mul_log_div_of_mem_entropicRegSet ha hb).sub
      (L1.integrable_coeFn _)).add (L1.integrable_coeFn _)
  have hv_e := negBoltzmannEntropy_ne_top_of_mem_entropicRegSet hv
  have hsum : Integrable (fun t ↦ (u t * Real.log (u t / v t) - u t + v t) +
      (v t * Real.log (v t / w t) - v t + w t)) μ :=
    ((hint hu_ent hv).add (hint hv_e hw)).congr (ae_of_all _ fun _ ↦ rfl)
  rw [klDivLp_def, klDivLp_def, klDivLp_def, ← integral_add (hint hu_ent hv) (hint hv_e hw),
    ← integral_sub hsum (hint hu_ent hw)]
  refine integral_congr_ae (hu.1.mp (hv_bnd.mp (hw_bnd.mono fun t htw htv htu ↦ ?_)))
  change (u t * Real.log (u t / v t) - u t + v t + (v t * Real.log (v t / w t) - v t + w t)) -
    (u t * Real.log (u t / w t) - u t + w t) = (u t - v t) * (Real.log (w t) - Real.log (v t))
  rw [mul_log_div_eq_sub htu (hc₁.trans_le htv.1),
    mul_log_div_eq_sub (hc₁.trans_le htv.1).le (hd₁.trans_le htw.1),
    mul_log_div_eq_sub htu (hd₁.trans_le htw.1)]; ring
end EntropicPDHG
/-! ### Part B: Proposition 6.3 (L1821–1825, Well-definedness & Updates) -/
section EntropicUpdatesAndConvergence
variable {Ω Γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace Γ] {ν : Measure Γ}
local notation "L1μ" => Lp ℝ 1 μ
local notation "L2ν" => Lp ℝ 2 ν
local notation "Op12" => Lp ℝ 1 μ →L[ℝ] Lp ℝ 2 ν
local notation "Conj2" => TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 ν))
local notation "Sub2" => TauCeti.subdifferential (innerₗ (Lp ℝ 2 ν))
local notation "Dual1" => LinearMap.flip (topDualPairing ℝ (Lp ℝ 1 μ))
local notation "IndΔ" => VariationalAnalysis.charIndicator (probSimplex μ)
local notation "NBE" => negBoltzmannEntropy
private lemma exp_neg_mul_le_norm {τ x M : ℝ} (hx : |x| ≤ M) :
    Real.exp (-τ * x) ≤ Real.exp (|τ| * M) := Real.exp_le_exp.2 <|
  (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg τ)
private lemma exp_neg_norm_le_neg_mul {τ x M : ℝ} (hx : |x| ≤ M) :
    Real.exp (-|τ| * M) ≤ Real.exp (-τ * x) := Real.exp_le_exp.2 <| by
  have h := mul_le_mul_of_nonneg_left hx (abs_nonneg τ)
  rw [← abs_neg τ, ← abs_mul] at h; rw [abs_neg] at h; linarith [neg_abs_le (-τ * x)]
/-- Normalization factor `Z = ∫ u exp(-τ K^* v) dμ` for the entropic primal update. -/
@[expose] noncomputable def entropicPrimalNormFactor (K : Op12) (τ : ℝ) (u : L1μ) (v : L2ν) : ℝ :=
  ∫ t, u t * Real.exp (-τ * entropicAdjoint K v t) ∂μ
/-- Explicit integral formula for `entropicPrimalNormFactor`. -/
theorem entropicPrimalNormFactor_def (K : Op12) (τ : ℝ) (u : L1μ) (v : L2ν) :
    entropicPrimalNormFactor K τ u v = ∫ t, u t * Real.exp (-τ * entropicAdjoint K v t) ∂μ := rfl
private lemma memLp_exp_neg_mul_entropicAdjoint (K : Op12) (τ : ℝ) (v : L2ν) :
    MemLp (fun t ↦ Real.exp (-τ * entropicAdjoint K v t)) ∞ μ :=
  memLp_top_of_bound (Real.continuous_exp.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (entropicAdjoint K v)).const_smul (-τ)))
    (Real.exp (|τ| * ‖entropicAdjoint K v‖)) ((ae_abs_entropicAdjoint_le K v).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_neg_mul_le_norm ht)
/-- `L¹` integrability of the unnormalized entropic primal update. -/
theorem memLp_entropicPrimalUnnorm (K : Op12) (τ : ℝ) (u : L1μ) (v : L2ν) :
    MemLp (fun t ↦ (entropicPrimalNormFactor K τ u v)⁻¹ *
      (u t * Real.exp (-τ * entropicAdjoint K v t))) 1 μ :=
  ((Lp.memLp u).mul (memLp_exp_neg_mul_entropicAdjoint K τ v)).const_smul
    (entropicPrimalNormFactor K τ u v)⁻¹
/-- Multiplicative softmax primal update `u^{k+1} = Z⁻¹ u^k exp(-τ K^* v^k)` in `L¹(μ)`. -/
@[expose] noncomputable def entropicPrimalUpdate (K : Op12) (τ : ℝ) (u : L1μ) (v : L2ν) : L1μ :=
  (memLp_entropicPrimalUnnorm K τ u v).toLp (fun t ↦
    (entropicPrimalNormFactor K τ u v)⁻¹ * (u t * Real.exp (-τ * entropicAdjoint K v t)))
/-- Explicit formula for `entropicPrimalUpdate`. -/
theorem entropicPrimalUpdate_def (K : Op12) (τ : ℝ) (u : L1μ) (v : L2ν) :
    entropicPrimalUpdate K τ u v = (memLp_entropicPrimalUnnorm K τ u v).toLp (fun t ↦
      (entropicPrimalNormFactor K τ u v)⁻¹ * (u t * Real.exp (-τ * entropicAdjoint K v t))) := rfl
/-- Pointwise almost-everywhere characterization of `entropicPrimalUpdate`. -/
theorem entropicPrimalUpdate_ae (K : Op12) (τ : ℝ) (u : L1μ) (v : L2ν) :
    entropicPrimalUpdate K τ u v =ᵐ[μ] fun t ↦
      (entropicPrimalNormFactor K τ u v)⁻¹ * (u t * Real.exp (-τ * entropicAdjoint K v t)) :=
  (memLp_entropicPrimalUnnorm K τ u v).coeFn_toLp
/-- Strict positivity `0 < Z` of `entropicPrimalNormFactor` for `u ∈ probSimplex μ`. -/
theorem entropicPrimalNormFactor_pos (K : Op12) (τ : ℝ) {u : L1μ} (hu : u ∈ probSimplex μ)
    (v : L2ν) : 0 < entropicPrimalNormFactor K τ u v := by
  have hu_mem := mem_probSimplex_iff.1 hu; set c : ℝ := Real.exp (-|τ| * ‖entropicAdjoint K v‖)
  refine (Real.exp_pos _).trans_le (show c ≤ entropicPrimalNormFactor K τ u v by
    rw [show c = ∫ t, c * u t ∂μ by rw [integral_const_mul, hu_mem.2, mul_one],
      entropicPrimalNormFactor_def]
    refine integral_mono_ae ((L1.integrable_coeFn u).const_mul c)
      (((Lp.memLp u).mul (memLp_exp_neg_mul_entropicAdjoint K τ v)).integrable le_rfl)
      (hu_mem.1.mp ((ae_abs_entropicAdjoint_le K v).mono fun t htg htu ↦
        (mul_le_mul_of_nonneg_right (exp_neg_norm_le_neg_mul htg) htu).trans_eq (mul_comm _ _))))
/-- Preservation of `probSimplex μ` under `entropicPrimalUpdate`. -/
theorem entropicPrimalUpdate_mem_probSimplex (K : Op12) (τ : ℝ) {u : L1μ} (hu : u ∈ probSimplex μ)
    (v : L2ν) : entropicPrimalUpdate K τ u v ∈ probSimplex μ := by
  have hZ := entropicPrimalNormFactor_pos K τ hu v
  refine ⟨(entropicPrimalUpdate_ae K τ u v).mp <|
      (mem_probSimplex_iff.1 hu).1.mono fun t htu ht ↦ by
        rw [ht]; exact mul_nonneg (inv_nonneg.2 hZ.le) (mul_nonneg htu (Real.exp_pos _).le),
    by rw [integral_congr_ae (entropicPrimalUpdate_ae K τ u v), integral_const_mul,
      ← entropicPrimalNormFactor_def, inv_mul_cancel₀ hZ.ne']⟩
/-- Preservation of `entropicRegSet μ ∩ probSimplex μ` under `entropicPrimalUpdate`. -/
theorem entropicPrimalUpdate_mem_entropicRegSet (K : Op12) (τ : ℝ) {u : L1μ}
    (hu : u ∈ entropicRegSet μ) (hu_simp : u ∈ probSimplex μ) (v : L2ν) :
    entropicPrimalUpdate K τ u v ∈ entropicRegSet μ ∩ probSimplex μ := by
  refine ⟨?_, entropicPrimalUpdate_mem_probSimplex K τ hu_simp v⟩
  obtain ⟨c₁, c₂, hc₁, h⟩ := mem_entropicRegSet_iff.1 hu
  set Z := entropicPrimalNormFactor K τ u v; have hZ := entropicPrimalNormFactor_pos K τ hu_simp v
  refine ⟨Z⁻¹ * (c₁ * Real.exp (-|τ| * ‖entropicAdjoint K v‖)),
    Z⁻¹ * (c₂ * Real.exp (|τ| * ‖entropicAdjoint K v‖)),
    mul_pos (inv_pos.2 hZ) (mul_pos hc₁ (Real.exp_pos _)), ?_⟩
  filter_upwards [entropicPrimalUpdate_ae K τ u v, h, ae_abs_entropicAdjoint_le K v]
    with t ht htu htg; rw [ht]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul htu.1 (exp_neg_norm_le_neg_mul htg)
      (Real.exp_pos _).le (hc₁.le.trans htu.1)) (inv_nonneg.2 hZ.le),
    mul_le_mul_of_nonneg_left (mul_le_mul htu.2 (exp_neg_mul_le_norm htg)
      (Real.exp_pos _).le (hc₁.le.trans (htu.1.trans htu.2))) (inv_nonneg.2 hZ.le)⟩
/-- Exact KL optimality identity: `τ⁻¹ KL(w, u) + ⟨v, K w⟩ = τ⁻¹ KL(w, uNext) - τ⁻¹ log Z`. -/
theorem entropicPrimalUpdate_klDivLp_identity (K : Op12) {τ : ℝ} (hτ : 0 < τ) {u : L1μ}
    (hu : u ∈ entropicRegSet μ) (hu_simp : u ∈ probSimplex μ) (v : L2ν) {w : L1μ}
    (hw : w ∈ probSimplex μ) (hw_ent : NBE μ w ≠ ⊤) :
    let uNext := entropicPrimalUpdate K τ u v
    τ⁻¹ * klDivLp μ w u + ⟪v, K w⟫_ℝ =
      τ⁻¹ * klDivLp μ w uNext - τ⁻¹ * Real.log (entropicPrimalNormFactor K τ u v) := by
  intro uNext; set Z := entropicPrimalNormFactor K τ u v
  have hZ := entropicPrimalNormFactor_pos K τ hu_simp v
  have huNext := entropicPrimalUpdate_mem_entropicRegSet K τ hu hu_simp v
  have hint_wu := integrable_mul_log_div_of_mem_entropicRegSet hw_ent hu
  have hint_wuN := integrable_mul_log_div_of_mem_entropicRegSet hw_ent huNext.1
  have hint_g : Integrable (fun t ↦ entropicAdjoint K v t * w t) μ :=
    ((Lp.memLp (entropicAdjoint K v)).mul (Lp.memLp w)).integrable le_rfl
  rw [klDivLp_eq_integral_mul_log_div hw hu_simp hint_wu,
    klDivLp_eq_integral_mul_log_div hw huNext.2 hint_wuN,
    ← integral_entropicAdjoint_mul K v w, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_wu.const_mul τ⁻¹) hint_g,
    show τ⁻¹ * Real.log Z = ∫ t, (τ⁻¹ * Real.log Z) * w t ∂μ by
      rw [integral_const_mul, (mem_probSimplex_iff.1 hw).2, mul_one],
    ← integral_sub (hint_wuN.const_mul τ⁻¹) ((L1.integrable_coeFn w).const_mul _)]
  obtain ⟨c₁, _, hc₁, htu_bnd⟩ := mem_entropicRegSet_iff.1 hu; refine integral_congr_ae ?_
  filter_upwards [entropicPrimalUpdate_ae K τ u v, (mem_probSimplex_iff.1 hw).1, htu_bnd]
    with t ht htw htu
  change τ⁻¹ * (w t * Real.log (w t / u t)) + entropicAdjoint K v t * w t =
    τ⁻¹ * (w t * Real.log (w t / uNext t)) - τ⁻¹ * Real.log Z * w t
  have hu_pos : 0 < u t := hc₁.trans_le htu.1
  rcases htw.eq_or_lt with hw0 | hw_pos; · simp [← hw0]
  · have hdiv : w t / uNext t = Z * Real.exp (τ * entropicAdjoint K v t) * (w t / u t) := by
      have ht' : uNext t = Z⁻¹ * (u t * Real.exp (-τ * entropicAdjoint K v t)) := ht
      rw [ht', show -τ * entropicAdjoint K v t = -(τ * entropicAdjoint K v t) by ring,
        Real.exp_neg]
      field_simp [hu_pos.ne', hZ.ne', (Real.exp_pos (τ * entropicAdjoint K v t)).ne']
    rw [hdiv, Real.log_mul (mul_pos hZ (Real.exp_pos _)).ne' (div_pos hw_pos hu_pos).ne',
      Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]; field_simp [hτ.ne']; ring
/-- **Proposition 6.3 (L1821–1825), part 1 (primal unique optimality)**. -/
theorem entropicPrimalUpdate_isMinOn_and_unique (K : Op12) {τ : ℝ} (hτ : 0 < τ) {u : L1μ}
    (hu : u ∈ entropicRegSet μ) (hu_simp : u ∈ probSimplex μ) (v : L2ν) :
    let uNext := entropicPrimalUpdate K τ u v
    (∀ w ∈ probSimplex μ, NBE μ w ≠ ⊤ →
      τ⁻¹ * klDivLp μ uNext u + ⟪v, K uNext⟫_ℝ ≤ τ⁻¹ * klDivLp μ w u + ⟪v, K w⟫_ℝ) ∧
    (∀ w ∈ probSimplex μ, NBE μ w ≠ ⊤ →
      τ⁻¹ * klDivLp μ w u + ⟪v, K w⟫_ℝ ≤ τ⁻¹ * klDivLp μ uNext u + ⟪v, K uNext⟫_ℝ →
      w = uNext) := by
  intro uNext; have huNext := entropicPrimalUpdate_mem_entropicRegSet K τ hu hu_simp v
  have hid_self := entropicPrimalUpdate_klDivLp_identity K hτ hu hu_simp v huNext.2
    (negBoltzmannEntropy_ne_top_of_mem_entropicRegSet huNext.1)
  dsimp only at hid_self; rw [klDivLp_self] at hid_self
  refine ⟨fun w hw hw_ent ↦ ?_, fun w hw hw_ent hle ↦ ?_⟩
  · have hid_w := entropicPrimalUpdate_klDivLp_identity K hτ hu hu_simp v hw hw_ent
    linarith [mul_nonneg (inv_nonneg.2 hτ.le)
      (klDivLp_nonneg_of_mem_entropicRegSet (mem_probSimplex_iff.1 hw).1 huNext.1)]
  · have hid_w := entropicPrimalUpdate_klDivLp_identity K hτ hu hu_simp v hw hw_ent
    dsimp only at hid_w
    have hnsq : ‖w - uNext‖ ^ 2 ≤ 0 := by
      linarith [pinsker_probSimplex_le_klDivLp hw hw_ent huNext.1 huNext.2, le_of_mul_le_mul_left
        (by linarith : τ⁻¹ * klDivLp μ w uNext ≤ τ⁻¹ * 0) (inv_pos.2 hτ)]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnsq (sq_nonneg _))))
/-- Subdifferential variational identity (Eq. (73), L1829):
`τ⁻¹ (KL(w, uNext) + KL(uNext, u) - KL(w, u)) = ⟨v, K (w - uNext)⟩` on `Δ ∩ dom φ`. -/
theorem entropicPrimalUpdate_klDivLp_three_point (K : Op12) {τ : ℝ} (hτ : 0 < τ) {u : L1μ}
    (hu : u ∈ entropicRegSet μ) (hu_simp : u ∈ probSimplex μ) (v : L2ν) {w : L1μ}
    (hw : w ∈ probSimplex μ) (hw_ent : NBE μ w ≠ ⊤) :
    let uNext := entropicPrimalUpdate K τ u v
    τ⁻¹ * (klDivLp μ w uNext + klDivLp μ uNext u - klDivLp μ w u) = ⟪v, K (w - uNext)⟫_ℝ := by
  intro uNext; have huNext := entropicPrimalUpdate_mem_entropicRegSet K τ hu hu_simp v
  have hw_id := entropicPrimalUpdate_klDivLp_identity K hτ hu hu_simp v hw hw_ent
  have huN_id := entropicPrimalUpdate_klDivLp_identity K hτ hu hu_simp v huNext.2
    (negBoltzmannEntropy_ne_top_of_mem_entropicRegSet huNext.1)
  dsimp only at hw_id huN_id; rw [klDivLp_self, mul_zero, zero_sub] at huN_id
  rw [map_sub, inner_sub_right]; linarith
omit [IsFiniteMeasure μ] in
/-- Dual proximal subdifferential optimality (Eq. (73), L1829, `-` sign) in `L²`. -/
theorem entropicDualUpdate_mem_subdifferential (K : Op12) {Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {σ : ℝ≥0} (hσ : 0 < σ) (u uNext : L1μ) (v : L2ν) :
    let vNext := VariationalAnalysis.proximalOp (Conj2 Hfs) σ
      (v + (σ : ℝ) • K ((2 : ℝ) • uNext - u))
    K ((2 : ℝ) • uNext - u) + (σ : ℝ)⁻¹ • (v - vNext) ∈ Sub2 (Conj2 Hfs) vNext := by
  intro vNext; obtain ⟨hP, hC, hL⟩ := VariationalAnalysis.fenchelConjugate_innerₗ_regularity
    hHfs.isProperPotential hHfs.convex_epigraph hHfs.lowerSemicontinuous
  have hp := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hP hC hL hσ
    (v + (σ : ℝ) • K ((2 : ℝ) • uNext - u))
  rwa [show (σ : ℝ)⁻¹ • (v + (σ : ℝ) • K ((2 : ℝ) • uNext - u) - vNext) =
      K ((2 : ℝ) • uNext - u) + (σ : ℝ)⁻¹ • (v - vNext) by
    rw [add_sub_right_comm, add_comm (v - vNext), smul_add, smul_smul,
      inv_mul_cancel₀ (NNReal.coe_pos.2 hσ).ne', one_smul]] at hp
omit [IsFiniteMeasure μ] in
/-- Unique global minimization of the dual proximal subproblem in `L²(ν)`. -/
theorem entropicDualUpdate_isMinOn_and_unique (K : Op12) {Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {σ : ℝ≥0} (hσ : 0 < σ) (u uNext : L1μ) (v : L2ν) :
    let z := K ((2 : ℝ) • uNext - u)
    let vNext := VariationalAnalysis.proximalOp (Conj2 Hfs) σ (v + (σ : ℝ) • z)
    let obj : L2ν → EReal := fun w ↦
      Conj2 Hfs w + (((2 * (σ : ℝ))⁻¹ * ‖w - v‖ ^ 2 - ⟪w, z⟫_ℝ : ℝ) : EReal)
    Conj2 Hfs vNext ≠ ⊤ ∧ (∀ w : L2ν, obj vNext ≤ obj w) ∧
      (∀ w : L2ν, obj w ≤ obj vNext → w = vNext) := by
  intro z vNext obj; have hsub := entropicDualUpdate_mem_subdifferential K hHfs hσ u uNext v
  change z + (σ : ℝ)⁻¹ • (v - vNext) ∈ Sub2 (Conj2 Hfs) vNext at hsub
  have hvN_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ L2ν) hsub
  have hvN_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ L2ν) hsub
  have hbot := fun w ↦ TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ L2ν) hsub w
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  let q : L2ν → ℝ := fun w ↦ (2 * (σ : ℝ))⁻¹ * ‖w - v‖ ^ 2 - ⟪w, z⟫_ℝ
  have hreal_le : ∀ {w : L2ν}, Conj2 Hfs w ≠ ⊤ → (Conj2 Hfs vNext).toReal + q vNext +
      (2 * (σ : ℝ))⁻¹ * ‖w - vNext‖ ^ 2 ≤ (Conj2 Hfs w).toReal + q w := fun {w} hw_top ↦ by
    have htan := TauCeti.add_le_of_mem_subdifferential (innerₗ L2ν) hsub w
    rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_toReal hvN_top hvN_bot,
      ← EReal.coe_toReal hw_top (hbot w), ← EReal.coe_add, EReal.coe_le_coe_iff] at htan
    have hq : q w - q vNext + ⟪z + (σ : ℝ)⁻¹ • (v - vNext), w - vNext⟫_ℝ =
        (2 * (σ : ℝ))⁻¹ * ‖w - vNext‖ ^ 2 := by
      have hn : ‖w - v‖ ^ 2 =
          ‖w - vNext‖ ^ 2 + ‖vNext - v‖ ^ 2 - 2 * ⟪v - vNext, w - vNext⟫_ℝ := by
        rw [show w - v = (w - vNext) - (v - vNext) by abel, norm_sub_sq_real,
          real_inner_comm (w - vNext) (v - vNext), norm_sub_rev v vNext]; ring
      dsimp [q]; rw [hn, inner_add_left, inner_smul_left, inner_sub_right z w vNext,
        real_inner_comm z w, real_inner_comm z vNext]
      simp only [starRingEnd_apply, star_trivial]; field_simp [hσ_pos.ne']; ring
    dsimp only [q, z] at hq; linarith
  refine ⟨hvN_top, fun w ↦ ?_, fun w hle ↦ ?_⟩
  · dsimp only [obj]; rcases eq_or_ne (Conj2 Hfs w) ⊤ with hw_top | hw_top
    · rw [hw_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · rw [← EReal.coe_toReal hvN_top hvN_bot, ← EReal.coe_toReal hw_top (hbot w),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hreal_le hw_top, show 0 ≤ (2 * (σ : ℝ))⁻¹ * ‖w - vNext‖ ^ 2 by positivity]
  · dsimp only [obj] at hle
    have hw_top : Conj2 Hfs w ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hle
      exact EReal.add_ne_top hvN_top (EReal.coe_ne_top _) (top_le_iff.1 hle)
    rw [← EReal.coe_toReal hvN_top hvN_bot, ← EReal.coe_toReal hw_top (hbot w),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hnsq : ‖w - vNext‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (a := (2 * (σ : ℝ))⁻¹)
      (by linarith [hreal_le hw_top]) (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnsq (sq_nonneg _))))
/-- One step of the Entropic PDHG algorithm (`R = i_Δ`, `G = 0`, `ψ = ½‖·‖₂²`). -/
@[expose] noncomputable def entropicPDHGStep (K : Op12) (Hfs : L2ν → EReal) (τ σ : ℝ≥0)
    (w : L1μ × L2ν) : L1μ × L2ν :=
  let uNext := entropicPrimalUpdate K (τ : ℝ) w.1 w.2
  (uNext, VariationalAnalysis.proximalOp (Conj2 Hfs) σ
    (w.2 + (σ : ℝ) • K ((2 : ℝ) • uNext - w.1)))
/-- Explicit formula for `entropicPDHGStep`. -/
theorem entropicPDHGStep_def (K : Op12) (Hfs : L2ν → EReal) (τ σ : ℝ≥0) (w : L1μ × L2ν) :
    entropicPDHGStep K Hfs τ σ w = (entropicPrimalUpdate K (τ : ℝ) w.1 w.2,
      VariationalAnalysis.proximalOp (Conj2 Hfs) σ
        (w.2 + (σ : ℝ) • K ((2 : ℝ) • entropicPrimalUpdate K (τ : ℝ) w.1 w.2 - w.1))) := rfl
/-- Entropic PDHG iterate sequence `k ↦ (u^k, v^k)`. -/
@[expose] noncomputable def entropicPDHGSeq (K : Op12) (Hfs : L2ν → EReal) (τ σ : ℝ≥0)
    (w₀ : L1μ × L2ν) (n : ℕ) : L1μ × L2ν := (entropicPDHGStep K Hfs τ σ)^[n] w₀
/-- Explicit iterate-power formula for `entropicPDHGSeq`. -/
theorem entropicPDHGSeq_def (K : Op12) (Hfs : L2ν → EReal) (τ σ : ℝ≥0) (w₀ : L1μ × L2ν) (n : ℕ) :
    entropicPDHGSeq K Hfs τ σ w₀ n = (entropicPDHGStep K Hfs τ σ)^[n] w₀ := rfl
/-- Initial iterate of `entropicPDHGSeq`. -/
@[simp, grind =] theorem entropicPDHGSeq_zero (K : Op12) (Hfs : L2ν → EReal) (τ σ : ℝ≥0)
    (w₀ : L1μ × L2ν) : entropicPDHGSeq K Hfs τ σ w₀ 0 = w₀ := rfl
/-- One-step recurrence of `entropicPDHGSeq`. -/
theorem entropicPDHGSeq_succ (K : Op12) (Hfs : L2ν → EReal) (τ σ : ℝ≥0) (w₀ : L1μ × L2ν) (k : ℕ) :
    entropicPDHGSeq K Hfs τ σ w₀ (k + 1) =
      entropicPDHGStep K Hfs τ σ (entropicPDHGSeq K Hfs τ σ w₀ k) :=
  Function.iterate_succ_apply' _ _ _
/-- Proposition 6.3 (L1821), part 2:
primal iterates stay in `entropicRegSet μ ∩ Δ`. -/
theorem entropicPDHGSeq_primal_mem (K : Op12) (Hfs : L2ν → EReal) (τ σ : ℝ≥0) {w₀ : L1μ × L2ν}
    (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) (k : ℕ) :
    (entropicPDHGSeq K Hfs τ σ w₀ k).1 ∈ entropicRegSet μ ∩ probSimplex μ := by
  induction k with | zero => exact hw₀ | succ k ih =>
    rw [entropicPDHGSeq_succ, entropicPDHGStep_def]
    exact entropicPrimalUpdate_mem_entropicRegSet K (τ : ℝ) ih.1 ih.2
      (entropicPDHGSeq K Hfs τ σ w₀ k).2
/-- Subdifferential inclusion for the dual iterate `v^{k+1}` of `entropicPDHGSeq`. -/
theorem entropicPDHGSeq_dual_mem_subdifferential (K : Op12) {Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {τ σ : ℝ≥0} (hσ : 0 < σ) (w₀ : L1μ × L2ν) (k : ℕ) :
    let w := entropicPDHGSeq K Hfs τ σ w₀
    K ((2 : ℝ) • (w (k + 1)).1 - (w k).1) + (σ : ℝ)⁻¹ • ((w k).2 - (w (k + 1)).2) ∈
      Sub2 (Conj2 Hfs) (w (k + 1)).2 := by
  dsimp only; rw [entropicPDHGSeq_succ, entropicPDHGStep_def]
  exact entropicDualUpdate_mem_subdifferential K hHfs hσ _ _ _
/-- Dual iterates `v^k` (`1 ≤ k`) belong to the effective domain `dom H_{f^δ}^*`. -/
theorem entropicPDHGSeq_dual_fenchelConjugate_ne_top (K : Op12) {Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) (τ : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : L1μ × L2ν)
    {k : ℕ} (hk : 1 ≤ k) : Conj2 Hfs (entropicPDHGSeq K Hfs τ σ w₀ k).2 ≠ ⊤ :=
  let ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  hm ▸ TauCeti.ne_top_of_mem_subdifferential (innerₗ L2ν)
    (entropicPDHGSeq_dual_mem_subdifferential K hHfs hσ w₀ m)
/-! ### Part C: Proposition 6.4 (L1858–1870, Convexity of `B`, Error Estimates, Rule) -/
/-- Entropic PDHG metric potential `B(u, v) = τ⁻¹ φ(u) + (2σ)⁻¹ ‖v‖₂² - ⟨v, K u⟩`. -/
@[expose] noncomputable def entropicB (K : Op12) (τ σ : ℝ) (w : L1μ × L2ν) : EReal :=
  ((τ⁻¹ : ℝ) : EReal) * NBE μ w.1 + (((2 * σ)⁻¹ * ‖w.2‖ ^ 2 - ⟪w.2, K w.1⟫_ℝ : ℝ) : EReal)
omit [IsFiniteMeasure μ] in
/-- Explicit formula for `entropicB`. -/
theorem entropicB_def (K : Op12) (τ σ : ℝ) (w : L1μ × L2ν) :
    entropicB K τ σ w = ((τ⁻¹ : ℝ) : EReal) * NBE μ w.1 +
      (((2 * σ)⁻¹ * ‖w.2‖ ^ 2 - ⟪w.2, K w.1⟫_ℝ : ℝ) : EReal) := rfl
omit [IsFiniteMeasure μ] in
/-- `entropicB` never takes the value `⊥`. -/
theorem entropicB_ne_bot (K : Op12) {τ : ℝ} (hτ : 0 < τ) (σ : ℝ) (w : L1μ × L2ν) :
    entropicB K τ σ w ≠ ⊥ := by
  rw [entropicB_def, EReal.add_ne_bot_iff]; refine ⟨?_, EReal.coe_ne_bot _⟩
  rcases eq_or_ne (NBE μ w.1) ⊤ with htop | hfin
  · rw [htop, EReal.coe_mul_top_of_pos (inv_pos.2 hτ)]; exact top_ne_bot
  · rw [← EReal.coe_toReal hfin (negBoltzmannEntropy_ne_bot μ w.1), ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
omit [IsFiniteMeasure μ] in
/-- Real value of `entropicB` when `negBoltzmannEntropy μ w.1 ≠ ⊤`. -/
theorem entropicB_toReal_of_ne_top (K : Op12) (τ σ : ℝ) {w : L1μ × L2ν} (hw : NBE μ w.1 ≠ ⊤) :
    (entropicB K τ σ w).toReal =
      τ⁻¹ * (NBE μ w.1).toReal + (2 * σ)⁻¹ * ‖w.2‖ ^ 2 - ⟪w.2, K w.1⟫_ℝ := by
  rw [entropicB_def]; conv_lhs => rw [← EReal.coe_toReal hw (negBoltzmannEntropy_ne_bot μ w.1)]
  rw [← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]; ring
/-- Bregman divergence `D_B(w₁, w₂)` of `entropicB` on `L¹(μ) × L²(ν)`. -/
@[expose] noncomputable def entropicDB (K : Op12) (τ σ : ℝ) (w₁ w₂ : L1μ × L2ν) : ℝ :=
  τ⁻¹ * klDivLp μ w₁.1 w₂.1 + (2 * σ)⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 - ⟪w₁.2 - w₂.2, K (w₁.1 - w₂.1)⟫_ℝ
omit [IsFiniteMeasure μ] in
/-- Explicit formula for `entropicDB`. -/
theorem entropicDB_def (K : Op12) (τ σ : ℝ) (w₁ w₂ : L1μ × L2ν) :
    entropicDB K τ σ w₁ w₂ = τ⁻¹ * klDivLp μ w₁.1 w₂.1 + (2 * σ)⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 -
      ⟪w₁.2 - w₂.2, K (w₁.1 - w₂.1)⟫_ℝ := rfl
omit [IsFiniteMeasure μ] in
/-- Vanishing of `entropicDB` along the diagonal. -/
@[simp, grind =] theorem entropicDB_self (K : Op12) (τ σ : ℝ) (w : L1μ × L2ν) :
    entropicDB K τ σ w w = 0 := by simp [entropicDB_def]
/-- **Proposition 6.4 (L1858–1870), part 1**: `B` is convex on `(Δ ∩ dom φ) ×ˢ univ`. -/
theorem convexOn_entropicB_simplex (K : Op12) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 < 1) :
    ConvexOn ℝ ((probSimplex μ ∩ {u : L1μ | NBE μ u ≠ ⊤}) ×ˢ Set.univ)
      (fun w : L1μ × L2ν ↦ (entropicB K τ σ w).toReal) := by
  have hS : Convex ℝ ((probSimplex μ ∩ {u : L1μ | NBE μ u ≠ ⊤}) ×ˢ (Set.univ : Set L2ν)) :=
    ((convex_probSimplex μ).inter convexOn_negBoltzmannEntropy.1).prod convex_univ
  refine ⟨hS, fun w₀ hw₀ w₁ hw₁ a b ha hb hab ↦ ?_⟩
  set c₁ : ℝ := (Real.sqrt (2 * σ))⁻¹; set c₂ : ℝ := Real.sqrt (2 * σ) / 2
  have hsq : Real.sqrt (2 * σ) ^ 2 = 2 * σ := Real.sq_sqrt (by positivity)
  have hc12 : 2 * (c₁ * c₂) = 1 := by
    dsimp [c₁, c₂]; field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * σ)).ne']
  have hsplit : ∀ w : L1μ × L2ν, NBE μ w.1 ≠ ⊤ → (entropicB K τ σ w).toReal =
      ‖c₁ • w.2 - c₂ • K w.1‖ ^ 2 + (τ⁻¹ * (NBE μ w.1).toReal - σ / 2 * ‖K w.1‖ ^ 2) :=
    fun w hw ↦ by
      rw [entropicB_toReal_of_ne_top K τ σ hw, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
        show c₁ ^ 2 = (2 * σ)⁻¹ by dsimp [c₁]; rw [inv_pow, hsq],
        show c₂ ^ 2 = σ / 2 by dsimp [c₂]; rw [div_pow, hsq]; ring]
      linear_combination ⟪w.2, K w.1⟫_ℝ * hc12
  have hquad_conv : ‖c₁ • (a • w₀ + b • w₁).2 - c₂ • K (a • w₀ + b • w₁).1‖ ^ 2 ≤
      a * ‖c₁ • w₀.2 - c₂ • K w₀.1‖ ^ 2 + b * ‖c₁ • w₁.2 - c₂ • K w₁.1‖ ^ 2 := by
    set z₀ := c₁ • w₀.2 - c₂ • K w₀.1; set z₁ := c₁ • w₁.2 - c₂ • K w₁.1
    rw [show c₁ • (a • w₀ + b • w₁).2 - c₂ • K (a • w₀ + b • w₁).1 = a • z₀ + b • z₁ by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, map_add, map_smul,
        z₀, z₁]; module]
    have htri : ‖a • z₀ + b • z₁‖ ^ 2 ≤ (a * ‖z₀‖ + b * ‖z₁‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]) 2
    nlinarith [sq_nonneg (‖z₀‖ - ‖z₁‖), mul_nonneg ha hb,
      show a * ‖z₀‖ ^ 2 + b * ‖z₁‖ ^ 2 - (a * ‖z₀‖ + b * ‖z₁‖) ^ 2 =
        a * b * (‖z₀‖ - ‖z₁‖) ^ 2 by
          linear_combination (a * ‖z₀‖ ^ 2 + b * ‖z₁‖ ^ 2) * hab.symm]
  have ha_eq : a = 1 - b := by linarith
  have hphi := negBoltzmannEntropy_strong_convex_midpoint hw₀.1.1 hw₀.1.2 hw₁.1.1 hw₁.1.2 hb
    (by linarith)
  rw [← ha_eq, ← Prod.smul_fst, ← Prod.smul_fst, ← Prod.fst_add] at hphi
  have hnorm_mid : ‖K (a • w₀ + b • w₁).1‖ ^ 2 =
      a * ‖K w₀.1‖ ^ 2 + b * ‖K w₁.1‖ ^ 2 - a * b * ‖K (w₁.1 - w₀.1)‖ ^ 2 := by
    have h2 : ‖K w₁.1‖ ^ 2 =
        ‖K w₀.1‖ ^ 2 + 2 * ⟪K w₀.1, K (w₁.1 - w₀.1)⟫_ℝ + ‖K (w₁.1 - w₀.1)‖ ^ 2 := by
      conv_lhs => rw [show K w₁.1 = K w₀.1 + K (w₁.1 - w₀.1) by rw [map_sub]; abel]
      rw [norm_add_sq_real]
    rw [show K (a • w₀ + b • w₁).1 = K w₀.1 + b • K (w₁.1 - w₀.1) by
        simp only [Prod.fst_add, Prod.smul_fst, ha_eq, map_add, map_smul, map_sub]; module,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg hb, mul_pow, real_inner_smul_right]
    linear_combination -b * h2 + (‖K w₀.1‖ ^ 2 - b * ‖K (w₁.1 - w₀.1)‖ ^ 2) * hab.symm
  have hK_bd : ‖K (w₁.1 - w₀.1)‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖w₁.1 - w₀.1‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2
  have hstep_le : σ * ‖K‖ ^ 2 - τ⁻¹ ≤ 0 := by
    have := mul_lt_mul_of_pos_right hstep (inv_pos.2 hτ)
    linarith [show τ * σ * ‖K‖ ^ 2 * τ⁻¹ = σ * ‖K‖ ^ 2 by field_simp [hτ.ne']]
  have hF_conv : τ⁻¹ * (NBE μ (a • w₀ + b • w₁).1).toReal - σ / 2 * ‖K (a • w₀ + b • w₁).1‖ ^ 2 ≤
      a * (τ⁻¹ * (NBE μ w₀.1).toReal - σ / 2 * ‖K w₀.1‖ ^ 2) +
        b * (τ⁻¹ * (NBE μ w₁.1).toReal - σ / 2 * ‖K w₁.1‖ ^ 2) := by
    have hphi_mul := mul_le_mul_of_nonneg_left hphi (inv_pos.2 hτ).le
    have htail : a * b * (σ / 2 * ‖K (w₁.1 - w₀.1)‖ ^ 2 - τ⁻¹ / 2 * ‖w₁.1 - w₀.1‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) <| by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hstep_le (sq_nonneg ‖w₁.1 - w₀.1‖)]
    nlinarith [hnorm_mid]
  dsimp only [smul_eq_mul]
  rw [hsplit (a • w₀ + b • w₁) (hS hw₀ hw₁ ha hb hab).1.2, hsplit w₀ hw₀.1.2, hsplit w₁ hw₁.1.2]
  linarith
private lemma entropicDB_ge_of_between (K : Op12) {τ σ εbar : ℝ} (hτ : 0 < τ) (hε : 0 < εbar)
    {w₁ w₂ : L1μ × L2ν} (hu₁ : w₁.1 ∈ probSimplex μ) (hu₁_ent : NBE μ w₁.1 ≠ ⊤)
    (hu₂_reg : w₂.1 ∈ entropicRegSet μ) (hu₂ : w₂.1 ∈ probSimplex μ) :
    (τ⁻¹ - εbar * ‖K‖ ^ 2) * ‖w₁.1 - w₂.1‖ ^ 2 / 2 +
        (σ⁻¹ - εbar⁻¹) * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ entropicDB K τ σ w₁ w₂ := by
  rw [entropicDB_def]
  have hpin := mul_le_mul_of_nonneg_left
    (pinsker_probSimplex_le_klDivLp hu₁ hu₁_ent hu₂_reg hu₂) (inv_pos.2 hτ).le
  have hcs : ⟪w₁.2 - w₂.2, K (w₁.1 - w₂.1)⟫_ℝ ≤ ‖w₁.2 - w₂.2‖ * (‖K‖ * ‖w₁.1 - w₂.1‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
  have hdiv := div_nonneg (sq_nonneg (‖w₁.2 - w₂.2‖ - εbar * (‖K‖ * ‖w₁.1 - w₂.1‖)))
    (mul_pos two_pos hε).le
  rw [show (‖w₁.2 - w₂.2‖ - εbar * (‖K‖ * ‖w₁.1 - w₂.1‖)) ^ 2 / (2 * εbar) =
      εbar⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 / 2 + εbar * ‖K‖ ^ 2 * ‖w₁.1 - w₂.1‖ ^ 2 / 2 -
        ‖w₁.2 - w₂.2‖ * (‖K‖ * ‖w₁.1 - w₂.1‖) by field_simp [hε.ne']; ring] at hdiv
  linarith [show τ⁻¹ * (1 / 2 * ‖w₁.1 - w₂.1‖ ^ 2) = τ⁻¹ * ‖w₁.1 - w₂.1‖ ^ 2 / 2 by ring,
    show (2 * σ)⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 = σ⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 / 2 by ring]
/-- Pinsker-induced dual coercivity of `entropicDB` under `τ * σ * ‖K‖ ^ 2 < 1`. -/
theorem exists_pos_norm_sq_le_entropicDB (K : Op12) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 < 1) :
    ∃ ν_B > 0, ν_B < σ⁻¹ ∧ ∀ {w₁ w₂ : L1μ × L2ν}, w₁.1 ∈ probSimplex μ → NBE μ w₁.1 ≠ ⊤ →
      w₂.1 ∈ entropicRegSet μ → w₂.1 ∈ probSimplex μ →
      ν_B * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ entropicDB K τ σ w₁ w₂ := by
  set d := τ * ‖K‖ ^ 2 + 1; have hd : 0 < d := by positivity
  set εbar := σ + (1 - τ * σ * ‖K‖ ^ 2) / d
  have hε_gt : σ < εbar := lt_add_of_pos_right σ (div_pos (sub_pos.2 hstep) hd)
  have hμB : 0 ≤ τ⁻¹ - εbar * ‖K‖ ^ 2 := by
    have h1 : 1 - τ * εbar * ‖K‖ ^ 2 = (1 - τ * σ * ‖K‖ ^ 2) / d := by
      dsimp [εbar, d]; field_simp [hd.ne']; ring
    rw [sub_nonneg, ← mul_le_mul_iff_right₀ hτ, mul_inv_cancel₀ hτ.ne']
    linarith [div_nonneg (sub_pos.2 hstep).le hd.le,
      show τ * (εbar * ‖K‖ ^ 2) = τ * εbar * ‖K‖ ^ 2 by ring]
  exact ⟨σ⁻¹ - εbar⁻¹, sub_pos.2 (inv_strictAnti₀ hσ hε_gt),
    by linarith [inv_pos.2 (hσ.trans hε_gt)], fun hu₁ hu₁_e hu₂_r hu₂ ↦
      (le_add_of_nonneg_left (by positivity)).trans
        (entropicDB_ge_of_between K hτ (hσ.trans hε_gt) hu₁ hu₁_e hu₂_r hu₂)⟩
/-- Nonnegativity of `entropicDB` on `(Δ ∩ dom φ) × (entropicRegSet μ ∩ Δ)` for `τσ‖K‖² < 1`. -/
theorem entropicDB_nonneg (K : Op12) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 < 1) {w₁ w₂ : L1μ × L2ν} (hu₁ : w₁.1 ∈ probSimplex μ)
    (hu₁_ent : NBE μ w₁.1 ≠ ⊤) (hu₂_reg : w₂.1 ∈ entropicRegSet μ) (hu₂ : w₂.1 ∈ probSimplex μ) :
    0 ≤ entropicDB K τ σ w₁ w₂ :=
  let ⟨_, _, _, hle⟩ := exists_pos_norm_sq_le_entropicDB K hτ hσ hstep
  le_trans (by positivity) (hle hu₁ hu₁_ent hu₂_reg hu₂)
/-- Source condition `(A6)` for `R = i_Δ`, `G = 0`: `-K^* v† ∈ ∂i_Δ(u†)`. -/
@[expose] def EntropicSourceCondition (K : Op12) (uDag : L1μ) (vDag : L2ν) : Prop :=
  -((InnerProductSpace.toDual ℝ L2ν vDag).comp K) ∈ TauCeti.subdifferential Dual1 IndΔ uDag
omit [IsFiniteMeasure μ] in
/-- Explicit subdifferential-membership formula for `EntropicSourceCondition`. -/
theorem entropicSourceCondition_def (K : Op12) (uDag : L1μ) (vDag : L2ν) :
    EntropicSourceCondition K uDag vDag =
      (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K) ∈
        TauCeti.subdifferential Dual1 IndΔ uDag) := rfl
omit [IsFiniteMeasure μ] in
/-- Variational characterization of `EntropicSourceCondition`. -/
@[simp, grind =] theorem entropicSourceCondition_iff {K : Op12} {uDag : L1μ} {vDag : L2ν} :
    EntropicSourceCondition K uDag vDag ↔
      uDag ∈ probSimplex μ ∧ ∀ u ∈ probSimplex μ, 0 ≤ ⟪vDag, K (u - uDag)⟫_ℝ := by
  rw [entropicSourceCondition_def, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  simp [LinearMap.flip_apply, topDualPairing_apply, map_sub, inner_sub_right]
/-- Anchored `(A7')` noise stability bound for `K : E →L[ℝ] Y` (`Y` Hilbert). -/
@[expose] def AnchoredSubdiffNoiseBoundDual {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (K : E →L[ℝ] Y) (Hf Hfs : Y → EReal)
    (uDag : E) (vDag : Y) (v : ℕ → Y) (C δ : ℝ) : Prop :=
  0 < C ∧ K uDag ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) Hf)
      vDag ∧
    ∃ ζd ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) Hfs) vDag,
      ∀ k : ℕ, ⟪ζd - K uDag, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖
/-- Explicit formula for `AnchoredSubdiffNoiseBoundDual`. -/
theorem anchoredSubdiffNoiseBoundDual_def {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (K : E →L[ℝ] Y) (Hf Hfs : Y → EReal)
    (uDag : E) (vDag : Y) (v : ℕ → Y) (C δ : ℝ) :
    AnchoredSubdiffNoiseBoundDual K Hf Hfs uDag vDag v C δ = (0 < C ∧
      K uDag ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) Hf) vDag ∧
      ∃ ζd ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) Hfs) vDag,
        ∀ k : ℕ, ⟪ζd - K uDag, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖) := rfl
/-- Logical equivalence for `AnchoredSubdiffNoiseBoundDual`. -/
@[simp, grind =] theorem anchoredSubdiffNoiseBoundDual_iff {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {K : E →L[ℝ] Y}
    {Hf Hfs : Y → EReal} {uDag : E} {vDag : Y} {v : ℕ → Y} {C δ : ℝ} :
    AnchoredSubdiffNoiseBoundDual K Hf Hfs uDag vDag v C δ ↔ 0 < C ∧
      K uDag ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) Hf) vDag ∧
      ∃ ζd ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) Hfs) vDag,
        ∀ k : ℕ, ⟪ζd - K uDag, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖ := Iff.rfl
/-- Remark (Sec 6.2.2): `D_{i_Δ}^{-K^* v†}(ū^n, u†) = ⟨v†, K(ū^n-u†)⟩ = ∫ (K^* v†)(ū^n-u†)`. -/
theorem bregmanDiv_probSimplex_eq_pairing (K : Op12) {uBar uDag : L1μ}
    (huBar : uBar ∈ probSimplex μ) (huDag : uDag ∈ probSimplex μ) (vDag : L2ν) :
    bregmanDiv Dual1 IndΔ (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) uBar uDag =
      ⟪vDag, K (uBar - uDag)⟫_ℝ ∧
    ⟪vDag, K (uBar - uDag)⟫_ℝ = ∫ t, entropicAdjoint K vDag t * (uBar t - uDag t) ∂μ :=
  ⟨by rw [bregmanDiv_def, VariationalAnalysis.charIndicator_of_mem huBar,
      VariationalAnalysis.charIndicator_of_mem huDag]
      simp [LinearMap.flip_apply, topDualPairing_apply, map_sub, inner_sub_right]; ring,
    by rw [← integral_entropicAdjoint_mul K vDag (uBar - uDag)]
       exact integral_congr_ae ((Lp.coeFn_sub uBar uDag).mono fun _ ht ↦ by
         dsimp only; simp only [Pi.sub_apply] at ht; rw [ht])⟩
/-- One-step symmetric-Bregman identity (Sec 6.2.2, display at L1912–1915, after Eq. (78)). -/
theorem entropicPDHGSeq_bregman_identity (K : Op12) {Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (w₀ : L1μ × L2ν) (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) {uDag : L1μ}
    (huDag : uDag ∈ probSimplex μ) (huDag_ent : NBE μ uDag ≠ ⊤) (vDag ζd : L2ν) (k : ℕ) :
    let w := entropicPDHGSeq K Hfs τ σ w₀
    ∃ ζd' ∈ Sub2 (Conj2 Hfs) (w (k + 1)).2,
      bregmanDiv Dual1 IndΔ (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) (w (k + 1)).1 uDag +
        symmBregmanDiv (innerₗ L2ν) (Conj2 Hfs) ζd' ζd (w (k + 1)).2 vDag =
        ⟪ζd - K uDag, vDag - (w (k + 1)).2⟫_ℝ -
          entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) (w (k + 1)) -
          entropicDB K (τ : ℝ) (σ : ℝ) (w (k + 1)) (w k) +
          entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) (w k) := by
  intro w
  set ζd' := K ((2 : ℝ) • (w (k + 1)).1 - (w k).1) + (σ : ℝ)⁻¹ • ((w k).2 - (w (k + 1)).2)
  refine ⟨ζd', entropicPDHGSeq_dual_mem_subdifferential K hHfs hσ w₀ k, ?_⟩
  have hwk := entropicPDHGSeq_primal_mem K Hfs τ σ hw₀ k
  have hwk1 := entropicPDHGSeq_primal_mem K Hfs τ σ hw₀ (k + 1)
  have hkl := entropicPrimalUpdate_klDivLp_three_point K (NNReal.coe_pos.2 hτ) hwk.1 hwk.2
    (w k).2 huDag huDag_ent
  dsimp only at hkl
  rw [← show (w (k + 1)).1 = entropicPrimalUpdate K (τ : ℝ) (w k).1 (w k).2 by
    dsimp [w]; rw [entropicPDHGSeq_succ, entropicPDHGStep_def]] at hkl
  rw [symmBregmanDiv_eq_pairing, innerₗ_apply_apply, real_inner_comm (ζd' - ζd),
    (bregmanDiv_probSimplex_eq_pairing K hwk1.2 huDag vDag).1]
  have hnorm_sq : (2 * (σ : ℝ))⁻¹ * (-‖vDag - (w (k + 1)).2‖ ^ 2 -
        ‖(w (k + 1)).2 - (w k).2‖ ^ 2 + ‖vDag - (w k).2‖ ^ 2) =
      (σ : ℝ)⁻¹ * ⟪(w k).2 - (w (k + 1)).2, (w (k + 1)).2 - vDag⟫_ℝ := by
    rw [show vDag - (w k).2 = (vDag - (w (k + 1)).2) + ((w (k + 1)).2 - (w k).2) by abel,
      norm_add_sq_real, show ⟪vDag - (w (k + 1)).2, (w (k + 1)).2 - (w k).2⟫_ℝ =
        ⟪(w k).2 - (w (k + 1)).2, (w (k + 1)).2 - vDag⟫_ℝ by
          rw [← inner_neg_neg, neg_sub, neg_sub, real_inner_comm]]
    field_simp [(NNReal.coe_pos.2 hσ).ne']; ring
  have hcross : ⟪vDag, K ((w (k + 1)).1 - uDag)⟫_ℝ +
        ⟪K ((2 : ℝ) • (w (k + 1)).1 - (w k).1) - ζd, (w (k + 1)).2 - vDag⟫_ℝ =
      ⟪ζd - K uDag, vDag - (w (k + 1)).2⟫_ℝ - ⟪(w k).2, K (uDag - (w (k + 1)).1)⟫_ℝ +
        ⟪vDag - (w (k + 1)).2, K (uDag - (w (k + 1)).1)⟫_ℝ +
        ⟪(w (k + 1)).2 - (w k).2, K ((w (k + 1)).1 - (w k).1)⟫_ℝ -
        ⟪vDag - (w k).2, K (uDag - (w k).1)⟫_ℝ := by
    rw [show (2 : ℝ) • (w (k + 1)).1 - (w k).1 =
          ((w (k + 1)).1 - uDag) + ((w (k + 1)).1 - (w k).1) + uDag by module,
      show uDag - (w k).1 = (uDag - (w (k + 1)).1) + ((w (k + 1)).1 - (w k).1) by abel,
      show ⟪ζd - K uDag, vDag - (w (k + 1)).2⟫_ℝ = ⟪K uDag - ζd, (w (k + 1)).2 - vDag⟫_ℝ by
        rw [← inner_neg_neg, neg_sub, neg_sub]]
    simp only [map_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      show K (uDag - (w (k + 1)).1) = -K ((w (k + 1)).1 - uDag) by rw [← map_neg, neg_sub],
      inner_neg_right, real_inner_comm (K _) _]; ring
  simp only [entropicDB_def]
  linarith [hkl, hnorm_sq, hcross, show ⟪ζd' - ζd, (w (k + 1)).2 - vDag⟫_ℝ =
    ⟪K ((2 : ℝ) • (w (k + 1)).1 - (w k).1) - ζd, (w (k + 1)).2 - vDag⟫_ℝ +
      (σ : ℝ)⁻¹ * ⟪(w k).2 - (w (k + 1)).2, (w (k + 1)).2 - vDag⟫_ℝ by
    dsimp [ζd']; rw [add_sub_right_comm, inner_add_left, real_inner_smul_left]]
private lemma sum_Icc_one_succ_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range n, g (k + 1) = ∑ k ∈ Finset.Icc 1 n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
private lemma sum_Icc_one_nat_cast (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]; push_cast; ring
private lemma schmidt_dual_bound {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    {C δ ν D0 : ℝ} (hC : 0 < C) (hδ : 0 ≤ δ) (hν : 0 < ν) (hD0 : 0 ≤ D0)
    (hineq : ∀ n, 1 ≤ n → a n ^ 2 ≤ (2 * C * δ / ν) * ∑ k ∈ Finset.Icc 1 n, a k + 2 / ν * D0)
    {n : ℕ} (hn : 1 ≤ n) : a n ≤ 2 * δ * (n : ℝ) * C / ν + Real.sqrt (2 * D0 / ν) := by
  have hs := lemma_schmidt (lam := fun _ ↦ 2 * C * δ / ν) (S := fun _ ↦ 2 / ν * D0) ha
    (fun _ _ ↦ by positivity) (fun _ _ _ _ ↦ le_rfl)
    (fun k hk ↦ by have := hineq k hk; simp only [← Finset.mul_sum] at *; linarith) n hn
  rw [show (1 / 2 : ℝ) * ∑ _ ∈ Finset.Icc 1 n, (2 * C * δ / ν) = δ * (n : ℝ) * C / ν by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring,
    show 2 / ν * D0 = 2 * D0 / ν by ring] at hs
  have hsqrt : Real.sqrt (2 * D0 / ν + (δ * (n : ℝ) * C / ν) ^ 2) ≤
      Real.sqrt (2 * D0 / ν) + δ * (n : ℝ) * C / ν := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * D0 / ν),
      mul_nonneg (Real.sqrt_nonneg (2 * D0 / ν)) (by positivity : 0 ≤ δ * (n : ℝ) * C / ν)]⟩
  linarith [show 2 * δ * (n : ℝ) * C / ν = δ * (n : ℝ) * C / ν + δ * (n : ℝ) * C / ν by ring]
private def entropicErgodicClaim (K : Op12) (Hfs : L2ν → EReal) (τ σ : ℝ≥0) (w₀ : L1μ × L2ν)
    (uDag : L1μ) (vDag ζd : L2ν) (rhs : ℕ → ℝ) (n : ℕ) : Prop :=
  let w := entropicPDHGSeq K Hfs τ σ w₀; let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
  let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
  uBar ∈ probSimplex μ ∧ Conj2 Hfs vBar ≠ ⊤ ∧
    bregmanDiv Dual1 IndΔ (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) uBar uDag +
      bregmanDiv (innerₗ L2ν) (Conj2 Hfs) ζd vBar vDag ≤ rhs n
private theorem entropicPDHGSeq_ergodic_core (K : Op12) {Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (w₀ : L1μ × L2ν)
    (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) {uDag : L1μ} (huDag_ent : NBE μ uDag ≠ ⊤)
    {vDag : L2ν} (hSC : EntropicSourceCondition K uDag vDag) {C δ ν_B : ℝ} (hC : 0 < C)
    (hδ : 0 ≤ δ) (hν : 0 < ν_B) (hB_lb : ∀ {w₁ w₂ : L1μ × L2ν}, w₁.1 ∈ probSimplex μ →
      NBE μ w₁.1 ≠ ⊤ → w₂.1 ∈ entropicRegSet μ → w₂.1 ∈ probSimplex μ →
      ν_B * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ entropicDB K (τ : ℝ) (σ : ℝ) w₁ w₂)
    (ζd : L2ν) (hζd : ζd ∈ Sub2 (Conj2 Hfs) vDag)
    (hbound : ∀ k : ℕ, ⟪ζd - K uDag, vDag - (entropicPDHGSeq K Hfs τ σ w₀ k).2⟫_ℝ ≤
      C * δ * ‖vDag - (entropicPDHGSeq K Hfs τ σ w₀ k).2‖) {n : ℕ} (hn : 1 ≤ n) :
    entropicErgodicClaim K Hfs τ σ w₀ uDag vDag ζd
      (fun m ↦ (m : ℝ)⁻¹ * entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ +
        (2 * C ^ 2 / ν_B) * δ ^ 2 * (m : ℝ) +
        2 * C * δ * Real.sqrt (entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ / ν_B)) n := by
  dsimp only [entropicErgodicClaim]; set w := entropicPDHGSeq K Hfs τ σ w₀
  have huDag : uDag ∈ probSimplex μ := (entropicSourceCondition_iff.1 hSC).1
  set ξDag : StrongDual ℝ L1μ := -((InnerProductSpace.toDual ℝ L2ν vDag).comp K)
  have hR : VariationalAnalysis.InGamma0 (IndΔ) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨w₀.1, hw₀.2⟩, isClosed_probSimplex μ, convex_probSimplex μ⟩
  obtain ⟨hP, hC_epi, _⟩ := VariationalAnalysis.fenchelConjugate_innerₗ_regularity
    hHfs.isProperPotential hHfs.convex_epigraph hHfs.lowerSemicontinuous
  set D : ℕ → ℝ := fun k ↦ entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) (w k)
  have hpm := entropicPDHGSeq_primal_mem K Hfs τ σ hw₀
  have hD_nn : ∀ k, 0 ≤ D k := fun k ↦ entropicDB_nonneg K (NNReal.coe_pos.2 hτ)
    (NNReal.coe_pos.2 hσ) hstep huDag huDag_ent (hpm k).1 (hpm k).2
  have hstep_div : ∀ k : ℕ, bregmanDiv Dual1 IndΔ ξDag (w (k + 1)).1 uDag +
        bregmanDiv (innerₗ L2ν) (Conj2 Hfs) ζd (w (k + 1)).2 vDag ≤
      C * δ * ‖vDag - (w (k + 1)).2‖ - (D (k + 1) - D k) := fun k ↦ by
    obtain ⟨ζd', hζd', hid⟩ := entropicPDHGSeq_bregman_identity K hHfs hτ hσ w₀ hw₀ huDag
      huDag_ent vDag ζd k
    have hB_wk := entropicDB_nonneg K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hstep
      (hpm (k + 1)).2 (negBoltzmannEntropy_ne_top_of_mem_entropicRegSet (hpm (k + 1)).1)
      (hpm k).1 (hpm k).2
    linarith [hbound (k + 1), hid, hB_wk, bregmanDiv_le_symmBregmanDiv (innerₗ L2ν) hζd' hζd]
  have htel_div : ∀ m : ℕ, D m ≤ C * δ * ∑ k ∈ Finset.Icc 1 m, ‖vDag - (w k).2‖ + D 0 := by
    intro m; have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦
      show D (k + 1) - D k ≤ C * δ * ‖vDag - (w (k + 1)).2‖ by
        have hR1 : IndΔ (w (k + 1)).1 ≠ ⊤ := by
          rw [VariationalAnalysis.charIndicator_of_mem (hpm (k + 1)).2]; exact EReal.zero_ne_top
        linarith [hstep_div k, bregmanDiv_nonneg_of_mem_subdifferential Dual1 hSC hR1,
          bregmanDiv_nonneg_of_mem_subdifferential (innerₗ L2ν) hζd
            (entropicPDHGSeq_dual_fenchelConjugate_ne_top K hHfs τ hσ w₀ (by omega : 1 ≤ k + 1))]
    rw [Finset.sum_range_sub D m,
      sum_Icc_one_succ_eq_sum_range (fun k ↦ C * δ * ‖vDag - (w k).2‖) m, ← Finset.mul_sum] at hs
    linarith
  have hdual_sq : ∀ m : ℕ, 1 ≤ m → ‖vDag - (w m).2‖ ^ 2 ≤
      (2 * C * δ / ν_B) * ∑ k ∈ Finset.Icc 1 m, ‖vDag - (w k).2‖ + 2 / ν_B * D 0 := fun m _ ↦ by
    have hmul := mul_le_mul_of_nonneg_left ((hB_lb (w₁ := (uDag, vDag)) (w₂ := w m) huDag
      huDag_ent (hpm m).1 (hpm m).2).trans (htel_div m)) (show 0 ≤ 2 / ν_B by positivity)
    rw [show (2 / ν_B) * (ν_B * ‖vDag - (w m).2‖ ^ 2 / 2) = ‖vDag - (w m).2‖ ^ 2 by
      field_simp [hν.ne']] at hmul
    linarith [show (2 / ν_B) * (C * δ * ∑ k ∈ Finset.Icc 1 m, ‖vDag - (w k).2‖ + D 0) =
      (2 * C * δ / ν_B) * ∑ k ∈ Finset.Icc 1 m, ‖vDag - (w k).2‖ + 2 / ν_B * D 0 by ring]
  have hsum_all := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
    (hstep_div k).trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (schmidt_dual_bound (fun _ _ ↦ norm_nonneg _) hC hδ hν (hD_nn 0) hdual_sq
        (by omega : 1 ≤ k + 1)) (by positivity)) _)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_range_sub D n,
    sum_Icc_one_succ_eq_sum_range (fun k ↦ bregmanDiv Dual1 IndΔ ξDag (w k).1 uDag) n,
    sum_Icc_one_succ_eq_sum_range (fun k ↦ bregmanDiv (innerₗ L2ν) (Conj2 Hfs) ζd (w k).2 vDag) n,
    sum_Icc_one_succ_eq_sum_range (fun k ↦ C * δ *
      (2 * δ * (k : ℝ) * C / ν_B + Real.sqrt (2 * D 0 / ν_B))) n,
    show ∑ k ∈ Finset.Icc 1 n, C * δ *
        (2 * δ * (k : ℝ) * C / ν_B + Real.sqrt (2 * D 0 / ν_B)) =
        C ^ 2 / ν_B * δ ^ 2 * (n : ℝ) * ((n : ℝ) + 1) +
        (n : ℝ) * (C * δ * Real.sqrt (2 * D 0 / ν_B)) by
      simp_rw [mul_add, Finset.sum_add_distrib, show ∀ k : ℕ,
        C * δ * (2 * δ * (k : ℝ) * C / ν_B) = (2 * C ^ 2 * δ ^ 2 / ν_B) * (k : ℝ) from
          fun _ ↦ by ring, ← Finset.mul_sum,
        sum_Icc_one_nat_cast, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hν.ne']] at hsum_all
  have hR_erg := bregmanDiv_ergodic_le (u := fun k ↦ (w k).1) Dual1 hR.ne_bot hR.convex_epigraph
    hn (fun k _ ↦
      by rw [VariationalAnalysis.charIndicator_of_mem (hpm k).2]; exact EReal.zero_ne_top)
    ξDag uDag
  have hH_erg := bregmanDiv_ergodic_le (u := fun k ↦ (w k).2) (innerₗ L2ν) hP.ne_bot hC_epi hn
    (fun k hk ↦ entropicPDHGSeq_dual_fenchelConjugate_ne_top K hHfs τ hσ w₀
      (Finset.mem_Icc.1 hk).1) ζd vDag
  refine ⟨by by_contra hnot; exact hR_erg.1 (VariationalAnalysis.charIndicator_of_notMem hnot),
    hH_erg.1, ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiv_n := (mul_le_mul_of_nonneg_left (hsum_all.trans (by linarith [hD_nn n] :
      _ ≤ C ^ 2 / ν_B * δ ^ 2 * (n : ℝ) * ((n : ℝ) + 1) +
        (n : ℝ) * (C * δ * Real.sqrt (2 * D 0 / ν_B)) + D 0)) (inv_nonneg.2 hn_pos.le)).trans_eq
    (by field_simp [hn_pos.ne']; ring :
      (n : ℝ)⁻¹ * (C ^ 2 / ν_B * δ ^ 2 * (n : ℝ) * ((n : ℝ) + 1) +
        (n : ℝ) * (C * δ * Real.sqrt (2 * D 0 / ν_B)) + D 0) =
      (n : ℝ)⁻¹ * D 0 + C ^ 2 / ν_B * δ ^ 2 * ((n : ℝ) + 1) + C * δ * Real.sqrt (2 * D 0 / ν_B))
  have h1_le : C ^ 2 / ν_B * δ ^ 2 * ((n : ℝ) + 1) ≤ 2 * C ^ 2 / ν_B * δ ^ 2 * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)] :
      (n : ℝ) + 1 ≤ 2 * (n : ℝ)) (by positivity)).trans_eq (by ring)
  have hsqrt_le : Real.sqrt (2 * D 0 / ν_B) ≤ 2 * Real.sqrt (D 0 / ν_B) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (hD_nn 0) hν.le)]
      linarith [div_nonneg (hD_nn 0) hν.le, show 2 * D 0 / ν_B = 2 * (D 0 / ν_B) by ring]⟩
  have h2_le := (mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hC.le hδ)).trans_eq
    (by ring : C * δ * (2 * Real.sqrt (D 0 / ν_B)) = 2 * C * δ * Real.sqrt (D 0 / ν_B))
  have hj_sum := add_le_add hR_erg.2 hH_erg.2; rw [← mul_add] at hj_sum
  dsimp only [D, w] at hdiv_n h2_le; rw [entropicPDHGSeq_zero] at hdiv_n h2_le
  linarith [hj_sum.trans hdiv_n]
/-- **Proposition 6.4 (Sec 6.2, L1858–1870, Eq. (75)), part 2**: corrected `δ`-scaled ergodic
estimate under `τ*σ*‖K‖² < 1`, `(A6)`, and `(A7')`. -/
theorem entropicPDHGSeq_ergodic_error_bound (K : Op12) {Hf Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (w₀ : L1μ × L2ν)
    (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) {uDag : L1μ} (huDag_ent : NBE μ uDag ≠ ⊤)
    {vDag : L2ν} (hSC : EntropicSourceCondition K uDag vDag) {C δ : ℝ} (hδ : 0 ≤ δ)
    (hA7' : AnchoredSubdiffNoiseBoundDual K Hf Hfs uDag vDag
      (fun k ↦ (entropicPDHGSeq K Hfs τ σ w₀ k).2) C δ) :
    ∃ ν_B > 0, ν_B < (σ : ℝ)⁻¹ ∧ ∃ ζd ∈ Sub2 (Conj2 Hfs) vDag,
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        let w := entropicPDHGSeq K Hfs τ σ w₀
        let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
        let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
        uBar ∈ probSimplex μ ∧ Conj2 Hfs vBar ≠ ⊤ ∧
          bregmanDiv Dual1 IndΔ (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) uBar uDag +
            bregmanDiv (innerₗ L2ν) (Conj2 Hfs) ζd vBar vDag ≤
            (n : ℝ)⁻¹ * entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ +
              (2 * C ^ 2 / ν_B) * δ ^ 2 * (n : ℝ) +
              2 * C * δ * Real.sqrt (entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ / ν_B) :=
  let ⟨ν_B, hν, hν_lt, hB_lb⟩ :=
    exists_pos_norm_sq_le_entropicDB K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hstep
  let ⟨hC, _, ζd, hζd, hbound⟩ := hA7'
  ⟨ν_B, hν, hν_lt, ζd, hζd, fun _ hn ↦
    entropicPDHGSeq_ergodic_core K hHfs hτ hσ hstep w₀ hw₀ huDag_ent hSC hC hδ hν hB_lb
      ζd hζd hbound hn⟩
/-- Printed form of Eq. (75) (L1868) holding whenever `0 ≤ δ ≤ 1` (`δ ≤ 1`). -/
theorem entropicPDHGSeq_ergodic_error_bound_unit_noise (K : Op12) {Hf Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (w₀ : L1μ × L2ν)
    (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) {uDag : L1μ} (huDag_ent : NBE μ uDag ≠ ⊤)
    {vDag : L2ν} (hSC : EntropicSourceCondition K uDag vDag) {C δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hA7' : AnchoredSubdiffNoiseBoundDual K Hf Hfs uDag vDag
      (fun k ↦ (entropicPDHGSeq K Hfs τ σ w₀ k).2) C δ) :
    ∃ ν_B > 0, ν_B < (σ : ℝ)⁻¹ ∧ ∃ ζd ∈ Sub2 (Conj2 Hfs) vDag, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (entropicPDHGSeq K Hfs τ σ w₀ k).1
      let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (entropicPDHGSeq K Hfs τ σ w₀ k).2
      uBar ∈ probSimplex μ ∧ Conj2 Hfs vBar ≠ ⊤ ∧
        bregmanDiv Dual1 IndΔ (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) uBar uDag +
          bregmanDiv (innerₗ L2ν) (Conj2 Hfs) ζd vBar vDag ≤
          (n : ℝ)⁻¹ * entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ +
            (2 * C ^ 2 / ν_B) * δ ^ 2 * (n : ℝ) +
            2 * C * Real.sqrt (entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ / ν_B) :=
  let ⟨ν_B, hν, hν_lt, ζd, hζd, hcore⟩ :=
    entropicPDHGSeq_ergodic_error_bound K hHfs hτ hσ hstep w₀ hw₀ huDag_ent hSC hδ0 hA7'
  ⟨ν_B, hν, hν_lt, ζd, hζd, fun _ hn ↦
    let ⟨h1, h2, hle⟩ := hcore hn
    ⟨h1, h2, hle.trans (by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ1
        (Real.sqrt_nonneg (entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ / ν_B))) hA7'.1.le
      linarith)⟩⟩
/-- Literally printed Eq. (75) (L1868) with existential `Cbar > 0` holding for all `0 ≤ δ`. -/
theorem entropicPDHGSeq_ergodic_error_bound_printed (K : Op12) {Hf Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (w₀ : L1μ × L2ν)
    (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) {uDag : L1μ} (huDag_ent : NBE μ uDag ≠ ⊤)
    {vDag : L2ν} (hSC : EntropicSourceCondition K uDag vDag) {C δ : ℝ} (hδ : 0 ≤ δ)
    (hA7' : AnchoredSubdiffNoiseBoundDual K Hf Hfs uDag vDag
      (fun k ↦ (entropicPDHGSeq K Hfs τ σ w₀ k).2) C δ) :
    ∃ ν_B > 0, ν_B < (σ : ℝ)⁻¹ ∧ ∃ Cbar > 0, ∃ ζd ∈ Sub2 (Conj2 Hfs) vDag, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (entropicPDHGSeq K Hfs τ σ w₀ k).1
      let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (entropicPDHGSeq K Hfs τ σ w₀ k).2
      uBar ∈ probSimplex μ ∧ Conj2 Hfs vBar ≠ ⊤ ∧
        bregmanDiv Dual1 IndΔ (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) uBar uDag +
          bregmanDiv (innerₗ L2ν) (Conj2 Hfs) ζd vBar vDag ≤
          (n : ℝ)⁻¹ * entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ +
            (2 * Cbar ^ 2 / ν_B) * δ ^ 2 * (n : ℝ) +
            2 * C * Real.sqrt (entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ / ν_B) := by
  obtain ⟨ν_B, hν, hν_lt, ζd, hζd, hcore⟩ :=
    entropicPDHGSeq_ergodic_error_bound K hHfs hτ hσ hstep w₀ hw₀ huDag_ent hSC hδ hA7'
  set D0 := entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀; have hC : 0 < C := hA7'.1
  have hsqrt_nn : 0 ≤ 2 * C * Real.sqrt (D0 / ν_B) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact ⟨ν_B, hν, hν_lt, C, hC, ζd, hζd, fun _ hn ↦
      let ⟨h1, h2, hle⟩ := hcore hn; ⟨h1, h2, hle.trans (by linarith)⟩⟩
  · refine ⟨ν_B, hν, hν_lt, Real.sqrt (C ^ 2 + C * ν_B * Real.sqrt (D0 / ν_B) / δ),
      Real.sqrt_pos.2 (by positivity), ζd, hζd, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2, hle⟩ := hcore hn
    have hsq := Real.sq_sqrt (show 0 ≤ C ^ 2 + C * ν_B * Real.sqrt (D0 / ν_B) / δ by positivity)
    have hterm : 2 * C * δ * Real.sqrt (D0 / ν_B) ≤ 2 * C * δ * Real.sqrt (D0 / ν_B) * (n : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)
    have halg : (2 * (C ^ 2 + C * ν_B * Real.sqrt (D0 / ν_B) / δ) / ν_B) * δ ^ 2 * (n : ℝ) =
        (2 * C ^ 2 / ν_B) * δ ^ 2 * (n : ℝ) + 2 * C * δ * Real.sqrt (D0 / ν_B) * (n : ℝ) := by
      field_simp [hν.ne', hδ_pos.ne']
    refine ⟨h1, h2, hle.trans ?_⟩; rw [hsq, halg]; linarith
private lemma entropic_fenchelConjugate_exactDataFidelity (f v : L2ν) :
    Conj2 (exactDataFidelity f) v = ((⟪f, v⟫_ℝ : ℝ) : EReal) := by
  rw [exactDataFidelity_def, VariationalAnalysis.fenchelConjugate_charIndicator,
    VariationalAnalysis.supportFun_apply]
  exact le_antisymm (iSup₂_le fun z hz ↦ by rw [Set.mem_singleton_iff.1 hz, innerₗ_apply_apply])
    (by simp [innerₗ_apply_apply])
private lemma entropic_subdifferential_fenchelConjugate_exactDataFidelity (f v : L2ν) :
    Sub2 (Conj2 (exactDataFidelity f)) v = {f} := by
  ext ζ; rw [show Conj2 (exactDataFidelity f) = fun z ↦ ((⟪f, z⟫_ℝ : ℝ) : EReal) from
    funext (entropic_fenchelConjugate_exactDataFidelity f), TauCeti.mem_subdifferential_coe_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
  · have h1 := h (v + (ζ - f))
    simp only [innerₗ_apply_apply, add_sub_cancel_left, inner_add_right, inner_sub_left,
      inner_sub_right] at h1
    have hsq : ‖f - ζ‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_comm f ζ]; linarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (f - ζ)]))).symm
  · subst h; rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm z ζ, real_inner_comm v ζ]
    linarith
omit [IsFiniteMeasure μ] in
/-- Entropic Remark 1: for `H_f = i_{\{f\}}` and `K u† = f`, literal `(A7)` coincides with
anchored `(A7')` (`AnchoredSubdiffNoiseBoundDual`). -/
theorem remark_particularCases_entropic_A7 (K : Op12) (Hfs : L2ν → EReal) {f : L2ν} {uDag : L1μ}
    (hKu : K uDag = f) (vDag : L2ν) (v : ℕ → L2ν) (C δ : ℝ) :
    SubdiffNoiseBound (exactDataFidelity f) Hfs vDag v C δ ↔
      AnchoredSubdiffNoiseBoundDual K (exactDataFidelity f) Hfs uDag vDag v C δ := by
  simp only [subdiffNoiseBound_iff, anchoredSubdiffNoiseBoundDual_iff,
    entropic_subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff, hKu]
  exact ⟨fun ⟨hC, ζd, hζd, ζ, hζ, hb⟩ ↦ ⟨hC, trivial, ζd, hζd, fun k ↦ hζ ▸ hb k⟩,
    fun ⟨hC, _, ζd, hζd, hb⟩ ↦ ⟨hC, ζd, hζd, f, rfl, hb⟩⟩
/-- **Proposition 6.4** (literal `(A7)` for `H_f = i_{\{f\}}`, `K u† = f`): Remark 1 reduces literal
`(A7)` (`SubdiffNoiseBound`) to anchored `(A7')`. -/
theorem entropicPDHGSeq_ergodic_error_bound_exactData (K : Op12) {Hfs : L2ν → EReal}
    (hHfs : VariationalAnalysis.InGamma0 Hfs) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (w₀ : L1μ × L2ν)
    (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) {uDag : L1μ} (huDag_ent : NBE μ uDag ≠ ⊤)
    {vDag f : L2ν} (hKu : K uDag = f) (hSC : EntropicSourceCondition K uDag vDag) {C δ : ℝ}
    (hδ : 0 ≤ δ) (hA7 : SubdiffNoiseBound (exactDataFidelity f) Hfs vDag
      (fun k ↦ (entropicPDHGSeq K Hfs τ σ w₀ k).2) C δ) :
    ∃ ν_B > 0, ν_B < (σ : ℝ)⁻¹ ∧ ∃ ζd ∈ Sub2 (Conj2 Hfs) vDag, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let w := entropicPDHGSeq K Hfs τ σ w₀
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
      let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
      uBar ∈ probSimplex μ ∧ Conj2 Hfs vBar ≠ ⊤ ∧ bregmanDiv Dual1 IndΔ
          (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) uBar uDag +
          bregmanDiv (innerₗ L2ν) (Conj2 Hfs) ζd vBar vDag ≤ (n : ℝ)⁻¹ *
          entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ + (2 * C ^ 2 / ν_B) * δ ^ 2 * (n : ℝ) +
          2 * C * δ * Real.sqrt (entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ / ν_B) :=
  entropicPDHGSeq_ergodic_error_bound K hHfs hτ hσ hstep w₀ hw₀ huDag_ent hSC hδ
    ((remark_particularCases_entropic_A7 K Hfs hKu vDag _ C δ).mp hA7)
/-- Exact-data (`δ = 0`) ergodic `O(1 / n)` rate for Entropic PDHG. -/
theorem entropicPDHGSeq_ergodic_exact_bound (K : Op12) {Hf : L2ν → EReal}
    (hHf : VariationalAnalysis.InGamma0 Hf) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (w₀ : L1μ × L2ν)
    (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) {uDag : L1μ} (huDag_ent : NBE μ uDag ≠ ⊤)
    {vDag : L2ν} (hSC : EntropicSourceCondition K uDag vDag)
    (hKu : K uDag ∈ Sub2 (Conj2 Hf) vDag) :
    ∃ ν_B > 0, ν_B < (σ : ℝ)⁻¹ ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let w := entropicPDHGSeq K Hf τ σ w₀
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
      let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
      uBar ∈ probSimplex μ ∧ Conj2 Hf vBar ≠ ⊤ ∧
        bregmanDiv Dual1 IndΔ (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) uBar uDag +
          bregmanDiv (innerₗ L2ν) (Conj2 Hf) (K uDag) vBar vDag ≤
          (n : ℝ)⁻¹ * entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀ :=
  let ⟨ν_B, hν, hν_lt, hB_lb⟩ :=
    exists_pos_norm_sq_le_entropicDB K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hstep
  ⟨ν_B, hν, hν_lt, fun _ hn ↦
    let hcore := entropicPDHGSeq_ergodic_core K hHf hτ hσ hstep w₀ hw₀ huDag_ent hSC
      zero_lt_one le_rfl hν hB_lb (K uDag) hKu (fun _ ↦ by simp) hn
    ⟨hcore.1, hcore.2.1, by simpa using hcore.2.2⟩⟩
/-- Stopping rule `n_δ = ⌈c / δ⌉` yields `O(δ)` ergodic Bregman convergence as `δ → 0+`. -/
theorem entropicPDHGSeq_ergodic_stopping_rule (K : Op12) {Hf : L2ν → EReal}
    (Hfs : ℝ → L2ν → EReal) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (w₀ : L1μ × L2ν)
    (hw₀ : w₀.1 ∈ entropicRegSet μ ∩ probSimplex μ) {uDag : L1μ} (huDag_ent : NBE μ uDag ≠ ⊤)
    {vDag : L2ν} {C : ℝ} (hC : 0 < C) (hSC : EntropicSourceCondition K uDag vDag)
    (hHfs : ∀ δ, 0 < δ → VariationalAnalysis.InGamma0 (Hfs δ))
    (hA7' : ∀ δ, 0 < δ → AnchoredSubdiffNoiseBoundDual K Hf (Hfs δ) uDag vDag
      (fun k ↦ (entropicPDHGSeq K (Hfs δ) τ σ w₀ k).2) C δ) {c : ℝ} (hc : 0 < c) :
    ∃ ζd : ℝ → L2ν, (∀ δ, 0 < δ → ζd δ ∈ Sub2 (Conj2 (Hfs δ)) vDag) ∧
      (fun δ : ℝ ↦
        let n := Nat.ceil (c / δ); let w := entropicPDHGSeq K (Hfs δ) τ σ w₀
        let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
        let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
        bregmanDiv Dual1 IndΔ (-((InnerProductSpace.toDual ℝ L2ν vDag).comp K)) uBar uDag +
          bregmanDiv (innerₗ L2ν) (Conj2 (Hfs δ)) (ζd δ) vBar vDag)
      =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ) := by
  classical
  obtain ⟨ν_B, hν, -, hB_lb⟩ :=
    exists_pos_norm_sq_le_entropicDB K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hstep
  let ζd : ℝ → L2ν := fun δ ↦ if h : 0 < δ then (hA7' δ h).2.2.choose else 0
  have hζd : ∀ δ, 0 < δ → ζd δ ∈ Sub2 (Conj2 (Hfs δ)) vDag :=
    fun δ hδ ↦ by simpa [ζd, hδ] using (hA7' δ hδ).2.2.choose_spec.1
  set D0 := entropicDB K (τ : ℝ) (σ : ℝ) (uDag, vDag) w₀
  have hD0_nn : 0 ≤ D0 := entropicDB_nonneg K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ)
    hstep (entropicSourceCondition_iff.1 hSC).1 huDag_ent hw₀.1 hw₀.2
  refine ⟨ζd, hζd, Asymptotics.IsBigO.of_bound
    (D0 / c + (2 * C ^ 2 / ν_B) * (c + 1) + 2 * C * Real.sqrt (D0 / ν_B)) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ ⟨hδ_pos, hδ_le⟩
  set n : ℕ := Nat.ceil (c / δ)
  have hcore := entropicPDHGSeq_ergodic_core K (hHfs δ hδ_pos) hτ hσ hstep w₀ hw₀ huDag_ent hSC
    hC hδ_pos.le hν hB_lb (ζd δ) (hζd δ hδ_pos)
    (fun k ↦ by simpa only [ζd, hδ_pos, ↓reduceDIte] using (hA7' δ hδ_pos).2.2.choose_spec.2 k)
    (Nat.ceil_pos.2 (div_pos hc hδ_pos))
  have hnonneg := add_nonneg
    (bregmanDiv_nonneg_of_mem_subdifferential Dual1 hSC <| by
      rw [VariationalAnalysis.charIndicator_of_mem hcore.1]; exact EReal.zero_ne_top)
    (bregmanDiv_nonneg_of_mem_subdifferential (innerₗ L2ν) (hζd δ hδ_pos) hcore.2.1)
  have hinv_le : (n : ℝ)⁻¹ ≤ δ / c := by
    rw [← one_div, div_le_div_iff₀ (by positivity) hc]
    linarith [(div_le_iff₀ hδ_pos).1 (Nat.le_ceil (c / δ))]
  have hdn_le : δ ^ 2 * (n : ℝ) ≤ (c + 1) * δ := (mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (div_pos hc hδ_pos).le).le (sq_nonneg δ)).trans
      (by rw [show δ ^ 2 * (c / δ + 1) = c * δ + δ ^ 2 by field_simp [hδ_pos.ne']]; nlinarith)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hδ_pos.le]
  linarith [hcore.2.2, (mul_le_mul_of_nonneg_right hinv_le hD0_nn).trans_eq (by ring :
      (δ / c) * D0 = (D0 / c) * δ), mul_le_mul_of_nonneg_left hdn_le (by positivity :
      0 ≤ 2 * C ^ 2 / ν_B),
    show 2 * C * δ * Real.sqrt (D0 / ν_B) = (2 * C * Real.sqrt (D0 / ν_B)) * δ by ring]
end EntropicUpdatesAndConvergence

/-- Counterexample showing `entropicB` is not convex off `probSimplex μ` — failing both
epigraph convexity and `ConvexOn` on the effective domain `dom negBoltzmannEntropy ×ˢ univ` —
even when `τ * σ * ‖K‖ ^ 2 < 1`: on `Fin 1` with counting measure, `K u = (∫ u) • 1`, and
`τ = σ = 1 / 2`, midpoint convexity fails on `(w0, w1) = ((16, 8), (64, 32))`. -/
theorem exists_counterexample_entropicB_not_convex_univ :
    ∃ (K : Lp ℝ 1 (Measure.count : Measure (Fin 1)) →L[ℝ]
        Lp ℝ 2 (Measure.count : Measure (Fin 1))),
      (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖K‖ ^ 2 < 1 ∧
      ¬ Convex ℝ
        {p : (Lp ℝ 1 (Measure.count : Measure (Fin 1)) ×
          Lp ℝ 2 (Measure.count : Measure (Fin 1))) × ℝ |
          entropicB K (1 / 2) (1 / 2) p.1 ≤ (p.2 : EReal)} ∧
      ¬ ConvexOn ℝ
        ({u : Lp ℝ 1 (Measure.count : Measure (Fin 1)) |
          negBoltzmannEntropy Measure.count u ≠ ⊤} ×ˢ Set.univ)
        (fun w ↦ (entropicB K (1 / 2) (1 / 2) w).toReal) := by
  let μ : Measure (Fin 1) := Measure.count
  obtain ⟨u1, hu1_ae⟩ : ∃ u1 : Lp ℝ 1 μ, (u1 : Fin 1 → ℝ) =ᵐ[μ] fun _ ↦ 1 :=
    ⟨(memLp_const (1 : ℝ)).toLp (fun _ ↦ 1), (memLp_const (1 : ℝ)).coeFn_toLp⟩
  obtain ⟨e1, he1_ae⟩ : ∃ e1 : Lp ℝ 2 μ, (e1 : Fin 1 → ℝ) =ᵐ[μ] fun _ ↦ 1 :=
    ⟨(memLp_const (1 : ℝ)).toLp (fun _ ↦ 1), (memLp_const (1 : ℝ)).coeFn_toLp⟩
  let intLin : Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∫ t, u t ∂μ
      map_add' := fun u v ↦ by
        rw [integral_congr_ae (Lp.coeFn_add u v)]
        exact integral_add (L1.integrable_coeFn u) (L1.integrable_coeFn v)
      map_smul' := fun c u ↦ by
        rw [integral_congr_ae (Lp.coeFn_smul c u)]
        exact integral_const_mul c _ }
  let intCLM : Lp ℝ 1 μ →L[ℝ] ℝ :=
    intLin.mkContinuous 1 fun u ↦ by
      rw [one_mul, Real.norm_eq_abs]
      calc |intLin u| = |∫ t, u t ∂μ| := rfl
        _ ≤ ∫ t, |u t| ∂μ := abs_integral_le_integral_abs
        _ = ∫ t, ‖u t‖ ∂μ := by simp only [Real.norm_eq_abs]
        _ = ‖u‖ := (L1.norm_eq_integral_norm u).symm
  let K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 2 μ := intCLM.smulRight e1
  have he1_sq : ‖e1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : ∫ t, ⟪e1 t, e1 t⟫_ℝ ∂μ = ∫ _ : Fin 1, (1 : ℝ) ∂μ :=
      integral_congr_ae (he1_ae.mono fun t ht ↦ by
        dsimp only; rw [ht, real_inner_self_eq_norm_sq, norm_one, one_pow])
    rw [h1, integral_const, smul_eq_mul]; simp [μ]
  have he1_norm : ‖e1‖ = 1 := by nlinarith [norm_nonneg e1]
  have hK_norm : ‖K‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound K zero_le_one fun u ↦ ?_
    rw [one_mul]; change ‖intCLM u • e1‖ ≤ ‖u‖
    rw [norm_smul, he1_norm, mul_one]
    exact (intCLM.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  have hstep : (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖K‖ ^ 2 < 1 := by
    have hsq : ‖K‖ ^ 2 ≤ 1 := by
      simpa only [sq, mul_one] using mul_le_mul hK_norm hK_norm (norm_nonneg K) zero_le_one
    linarith
  have hnbe_pos : ∀ c : ℝ, 0 < c → negBoltzmannEntropy μ (c • u1) ≠ ⊤ := fun c hc ↦ by
    have hcu : ((c • u1 : Lp ℝ 1 μ) : Fin 1 → ℝ) =ᵐ[μ] fun _ ↦ c :=
      (Lp.coeFn_smul c u1).trans (hu1_ae.mono fun t ht ↦ by dsimp only at ht ⊢; simp [ht])
    exact negBoltzmannEntropy_ne_top_of_mem_entropicRegSet
      (mem_entropicRegSet_iff.2 ⟨c, c, hc, hcu.mono fun _ ht ↦ ⟨ht.ge, ht.le⟩⟩)
  have hB_val : ∀ c : ℝ, 0 < c →
      (entropicB K (1 / 2) (1 / 2) (c • u1, (c / 2) • e1)).toReal =
        2 * c * Real.log c - c ^ 2 / 4 := by
    intro c hc
    have hcu : ((c • u1 : Lp ℝ 1 μ) : Fin 1 → ℝ) =ᵐ[μ] fun _ ↦ c :=
      (Lp.coeFn_smul c u1).trans (hu1_ae.mono fun t ht ↦ by dsimp only at ht ⊢; simp [ht])
    have hnbe := hnbe_pos c hc
    rw [entropicB_toReal_of_ne_top K (1 / 2) (1 / 2) hnbe,
      negBoltzmannEntropy_toReal_of_ne_top hnbe]
    have hint_log : ∫ t, (c • u1 : Lp ℝ 1 μ) t * Real.log ((c • u1 : Lp ℝ 1 μ) t) ∂μ =
        c * Real.log c := by
      have hfn : (fun t ↦ (c • u1 : Lp ℝ 1 μ) t * Real.log ((c • u1 : Lp ℝ 1 μ) t)) =ᵐ[μ]
          fun _ ↦ c * Real.log c := hcu.mono fun t (ht : (c • u1 : Lp ℝ 1 μ) t = c) ↦ by
        dsimp only; rw [ht]
      rw [integral_congr_ae hfn, integral_const, smul_eq_mul]; simp [μ]
    have hKc : K (c • u1) = c • e1 := by
      change intCLM (c • u1) • e1 = c • e1
      congr 1; change ∫ t, (c • u1 : Lp ℝ 1 μ) t ∂μ = c
      rw [integral_congr_ae hcu, integral_const, smul_eq_mul]; simp [μ]
    rw [hint_log, hKc, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he1_sq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, he1_sq]
    ring
  let w0 : Lp ℝ 1 μ × Lp ℝ 2 μ := ((16 : ℝ) • u1, (8 : ℝ) • e1)
  let w1 : Lp ℝ 1 μ × Lp ℝ 2 μ := ((64 : ℝ) • u1, (32 : ℝ) • e1)
  have hmid_eq : (1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1 = ((40 : ℝ) • u1, ((40 : ℝ) / 2) • e1) := by
    simp only [w0, w1, Prod.smul_mk, Prod.mk_add_mk, smul_smul]; norm_num; constructor <;> module
  have hmid_gt : (1 / 2 : ℝ) * (entropicB K (1 / 2) (1 / 2) w0).toReal +
      (1 / 2 : ℝ) * (entropicB K (1 / 2) (1 / 2) w1).toReal <
      (entropicB K (1 / 2) (1 / 2) ((1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1)).toReal := by
    have h16 : (entropicB K (1 / 2) (1 / 2) w0).toReal = 2 * 16 * Real.log 16 - 16 ^ 2 / 4 := by
      simpa [w0, show (16 : ℝ) / 2 = 8 by norm_num] using hB_val 16 (by norm_num)
    have h64 : (entropicB K (1 / 2) (1 / 2) w1).toReal = 2 * 64 * Real.log 64 - 64 ^ 2 / 4 := by
      simpa [w1, show (64 : ℝ) / 2 = 32 by norm_num] using hB_val 64 (by norm_num)
    have hl16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hl64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hl40 : Real.log 40 = Real.log 5 + 3 * Real.log 2 := by
      rw [show (40 : ℝ) = 5 * (2 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have hlog5 : 2 * Real.log 2 < Real.log 5 := by
      rw [show 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [hmid_eq, hB_val 40 (by norm_num), h16, h64, hl16, hl64, hl40]; linarith
  have hw0_dom : w0 ∈ {u : Lp ℝ 1 μ | negBoltzmannEntropy μ u ≠ ⊤} ×ˢ Set.univ :=
    ⟨hnbe_pos 16 (by norm_num), mem_univ _⟩
  have hw1_dom : w1 ∈ {u : Lp ℝ 1 μ | negBoltzmannEntropy μ u ≠ ⊤} ×ˢ Set.univ :=
    ⟨hnbe_pos 64 (by norm_num), mem_univ _⟩
  refine ⟨K, hstep, fun hepi ↦ ?_, fun hconv ↦ ?_⟩
  · have hB_coe : ∀ w : Lp ℝ 1 μ × Lp ℝ 2 μ, negBoltzmannEntropy μ w.1 ≠ ⊤ →
        entropicB K (1 / 2) (1 / 2) w = ((entropicB K (1 / 2) (1 / 2) w).toReal : EReal) :=
      fun w hw ↦ (EReal.coe_toReal (by
        rw [entropicB_def, ← EReal.coe_toReal hw (negBoltzmannEntropy_ne_bot μ w.1),
          ← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_ne_top _) (entropicB_ne_bot K (by norm_num) (1 / 2) w)).symm
    have hmem0 : (w0, (entropicB K (1 / 2) (1 / 2) w0).toReal) ∈
        {p : (Lp ℝ 1 μ × Lp ℝ 2 μ) × ℝ |
          entropicB K (1 / 2) (1 / 2) p.1 ≤ (p.2 : EReal)} :=
      le_of_eq (hB_coe w0 hw0_dom.1)
    have hmem1 : (w1, (entropicB K (1 / 2) (1 / 2) w1).toReal) ∈
        {p : (Lp ℝ 1 μ × Lp ℝ 2 μ) × ℝ |
          entropicB K (1 / 2) (1 / 2) p.1 ≤ (p.2 : EReal)} :=
      le_of_eq (hB_coe w1 hw1_dom.1)
    have hmid_epi := hepi hmem0 hmem1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    change entropicB K (1 / 2) (1 / 2) ((1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1) ≤
      (((1 / 2 : ℝ) * (entropicB K (1 / 2) (1 / 2) w0).toReal +
        (1 / 2 : ℝ) * (entropicB K (1 / 2) (1 / 2) w1).toReal : ℝ) : EReal) at hmid_epi
    have hmid_dom : negBoltzmannEntropy μ ((1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1).1 ≠ ⊤ := by
      rw [hmid_eq]; exact hnbe_pos 40 (by norm_num)
    rw [hB_coe _ hmid_dom, EReal.coe_le_coe_iff] at hmid_epi
    linarith
  · have hineq := hconv.2 hw0_dom hw1_dom (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    change (entropicB K (1 / 2) (1 / 2) ((1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1)).toReal ≤
      (1 / 2 : ℝ) * (entropicB K (1 / 2) (1 / 2) w0).toReal +
        (1 / 2 : ℝ) * (entropicB K (1 / 2) (1 / 2) w1).toReal at hineq
    linarith

end Papers.arxiv_2608_27106
