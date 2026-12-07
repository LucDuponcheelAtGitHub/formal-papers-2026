module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2608_02103.KernelSemigroup
public import Papers.arxiv_2608_02103.KozyrevWavelets
public import Papers.arxiv_2608_02103.MonnaMap
public import Papers.arxiv_2608_02103.MonnaMeasure

import PaperLib.NumberTheory.Padics.DigitPeriodicity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2608_02103.Wavelets
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-Adic Integral Operators and Diffusion Pull-Back via the Monna Map

Formalizes Section 3.1 (`teo 4.1`, eq. `eq:padicoperator`, Theorem `3.2` Part 1) of Bradley,
Halwas, Nitsche, and Morán Ledezma, *"$p$-Adic Diffusion and Random Walks on $[0, 1]$"*
(`arXiv:2608.02103v2`), under standard Lean axioms (see `PadicPullbackProcess` for Theorem `3.2`
Part 2):

- Radial $p$-adic integral operator `padicKernelOpLp` ($P_f$) on $L^2(\mathbb{Z}_p, \mu)$ and
  conjugate operator `monnaKernelOpLp` ($D_f$) on $L^2([0, 1], \lambda)$ via `padicMonnaKernel`,
  valid for all radial kernels satisfying $\sum_{k=0}^\infty p^{-k} |f(p^{-k})| < \infty$.
- **Theorem 3.1 (`teo 4.1`)**: Every generalized Haar wavelet `haarWaveletBasisI p (some ⟨r, n, j⟩)`
  (and Kozyrev wavelet `kozyrevWaveletIntLp p r a j`) is an eigenvector with eigenvalue
  $-\lambda_r = -\bigl((1 - p^{-1})\sum_{k=0}^{r-1} f(p^{-k}) p^{-k} + p^{-r} f(p^{-r})\bigr)$
  (`padicKernelOpLp_kozyrevWaveletIntLp`, `monnaKernelOpLp_haarWaveletBasisI`).
- **Theorem 3.2 (Part 1)**: Unitary semigroup equivalence `exp_monnaKernelOpLp_eq_conj`
  ($e^{t D_f} = (\rho^*)^{-1} e^{t P_f} \rho^*$), countable collision locus
  `monnaIntCollisionSet`, and pull-back process `pullbackJumpProcess` ($X_t^* = \rho^{-1}(X_t)$).
-/

public section

namespace Papers.arxiv_2608_02103

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped unitInterval ENNReal NNReal InnerProductSpace

noncomputable section

section RadialKernelAndOperator

variable (p : ℕ) [Fact p.Prime]

private lemma hp1''' : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma hp0''' : (0 : ℝ) < p := zero_lt_one.trans (hp1''' p)

/-- Kernel $k(x, y) = f(|\rho^{-1}(x) - \rho^{-1}(y)|_p)$ on $[0, 1]^2$. -/
def padicMonnaKernel (f : ℝ → ℝ) (q : I × I) : ℝ :=
  f ‖monnaIntInv p q.1 - monnaIntInv p q.2‖

/-- Definitional unfolding of `padicMonnaKernel`. -/
theorem padicMonnaKernel_def (f : ℝ → ℝ) (q : I × I) :
    padicMonnaKernel p f q = f ‖monnaIntInv p q.1 - monnaIntInv p q.2‖ := by rfl

/-- Pointwise evaluation of `padicMonnaKernel`. -/
@[simp, grind =] theorem padicMonnaKernel_apply (f : ℝ → ℝ) (x y : I) :
    padicMonnaKernel p f (x, y) = f ‖monnaIntInv p x - monnaIntInv p y‖ := by rfl

/-- $p$-adic sphere $\{z \in \mathbb{Z}_p \mid |z - a|_p = p^{-k}\}$ of radius $p^{-k}$. -/
def padicSphere (a : ℤ_[p]) (k : ℕ) : Set ℤ_[p] :=
  {z : ℤ_[p] | ‖z - a‖ = (p : ℝ) ^ (-(k : ℤ))}

/-- Definitional unfolding of `padicSphere`. -/
theorem padicSphere_def (a : ℤ_[p]) (k : ℕ) :
    padicSphere p a k = {z : ℤ_[p] | ‖z - a‖ = (p : ℝ) ^ (-(k : ℤ))} := by rfl

private lemma measurableSet_padicSphere (a : ℤ_[p]) (k : ℕ) :
    MeasurableSet (padicSphere p a k) := by
  have : SecondCountableTopology ℤ_[p] := secondCountable_of_proper
  exact (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
    (measurableSet_singleton _)

private lemma norm_padicInt_ne_zero {w : ℤ_[p]} (hw : w ≠ 0) :
    ∃ k : ℕ, ‖w‖ = (p : ℝ) ^ (-(k : ℤ)) := by
  have hwQ : (w : ℚ_[p]) ≠ 0 := fun h ↦ hw (Subtype.ext h)
  have hval : 0 ≤ (w : ℚ_[p]).valuation := by
    have hle : (p : ℝ) ^ (-(w : ℚ_[p]).valuation) ≤ 1 := by
      rw [← Padic.norm_eq_zpow_neg_valuation hwQ, ← PadicInt.norm_def]
      exact w.2
    have hneg := (zpow_le_one_iff_right₀ (hp1''' p)).mp hle
    omega
  refine ⟨(w : ℚ_[p]).valuation.toNat, ?_⟩
  rw [PadicInt.norm_def, Padic.norm_eq_zpow_neg_valuation hwQ, Int.toNat_of_nonneg hval]

private lemma ennr_zpow_neg_p (m : ℕ) :
    (p : ℝ≥0∞) ^ (-(m : ℤ)) = ENNReal.ofReal ((p : ℝ) ^ (-(m : ℤ))) := by
  rw [ENNReal.zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
    ENNReal.ofReal_inv_of_pos (pow_pos (hp0''' p) m), ENNReal.ofReal_pow (hp0''' p).le,
    ENNReal.ofReal_natCast]

private lemma padicSphere_eq_sdiff (a : ℤ_[p]) (k : ℕ) :
    padicSphere p a k =
      {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(k : ℤ))} \
        {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} := by
  ext z
  simp only [padicSphere_def, Set.mem_ofPred_eq, Set.mem_sdiff]
  refine ⟨fun heq ↦ ⟨heq.le, not_le.mpr ?_⟩, fun ⟨hle, hgt⟩ ↦ ?_⟩
  · rw [heq]; exact (zpow_lt_zpow_iff_right₀ (hp1''' p)).mpr (by omega)
  · have hne : z - a ≠ 0 := fun h0 ↦ hgt (by rw [h0, norm_zero]; positivity)
    obtain ⟨m, hm⟩ := norm_padicInt_ne_zero p hne
    rw [hm] at hle hgt ⊢
    have hm_le := (zpow_le_zpow_iff_right₀ (hp1''' p)).mp hle
    have hm_lt : (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(m : ℤ)) := not_le.mp hgt
    have hm_gt := (zpow_lt_zpow_iff_right₀ (hp1''' p)).mp hm_lt
    have hmk : m = k := by omega
    rw [hmk]

private lemma padicIntHaar_sphere (a : ℤ_[p]) (k : ℕ) :
    padicIntHaar p (padicSphere p a k) =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℤ))) := by
  rw [padicSphere_eq_sdiff]
  have hsub : {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} ⊆
      {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(k : ℤ))} := fun z hz ↦
    hz.trans ((zpow_le_zpow_iff_right₀ (hp1''' p)).mpr (by omega))
  have hmeas : MeasurableSet {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} :=
    measurableSet_closedBall (x := a) (ε := (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
  rw [measure_sdiff hsub hmeas.nullMeasurableSet (measure_ne_top _ _),
    padicIntHaar_closedBall p a k, padicIntHaar_closedBall p a (k + 1),
    ennr_zpow_neg_p p (k + 1), ennr_zpow_neg_p p k,
    ← ENNReal.ofReal_sub _ (zpow_nonneg (hp0''' p).le _)]
  congr 1
  rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (hp0''' p).ne', zpow_neg_one]; ring

private lemma pairwiseDisjoint_padicSphere (a : ℤ_[p]) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (padicSphere p a) :=
  fun i _ j _ hij ↦ Set.disjoint_left.mpr fun z hi hj ↦ hij <| by
    have heq := hi.symm.trans hj
    have hpow := (zpow_right_strictMono₀ (hp1''' p)).injective heq
    omega

private lemma iUnion_padicSphere_eq_compl (a : ℤ_[p]) :
    (⋃ k : ℕ, padicSphere p a k) = ({a} : Set ℤ_[p])ᶜ := by
  ext z
  simp only [Set.mem_iUnion, padicSphere_def, Set.mem_ofPred_eq, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ hza ↦ ?_, fun hne ↦ norm_padicInt_ne_zero p (sub_ne_zero.mpr hne)⟩
  subst hza; simp only [sub_self, norm_zero] at hk
  exact (zpow_pos (hp0''' p) (-(k : ℤ))).ne' hk.symm

private lemma padicIntHaar_sphere_real (a : ℤ_[p]) (k : ℕ) :
    (padicIntHaar p).real (padicSphere p a k) = (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℤ)) := by
  rw [Measure.real, padicIntHaar_sphere p a k, ENNReal.toReal_ofReal]
  exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp1''' p).le))
    (zpow_nonneg (hp0''' p).le _)

/-- Measurability of a radial function `f ‖q.1 - q.2‖` on `ℤ_[p] × ℤ_[p]`. -/
lemma measurable_padicRadial_prod (f : ℝ → ℝ) :
    Measurable (fun q : ℤ_[p] × ℤ_[p] ↦ f ‖q.1 - q.2‖) := by
  have : SecondCountableTopology ℤ_[p] := secondCountable_of_proper
  let S0 : Set (ℤ_[p] × ℤ_[p]) := {q | q.1 = q.2}
  let Sk : ℕ → Set (ℤ_[p] × ℤ_[p]) := fun k ↦ {q | ‖q.1 - q.2‖ = (p : ℝ) ^ (-(k : ℤ))}
  have hS0 : MeasurableSet S0 :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hSk : ∀ k, MeasurableSet (Sk k) := fun k ↦
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
      (measurableSet_singleton _)
  let g : ℕ → ℤ_[p] × ℤ_[p] → ℝ := fun N q ↦
    S0.indicator (fun _ ↦ f 0) q +
      ∑ k ∈ Finset.range N, (Sk k).indicator (fun _ ↦ f ((p : ℝ) ^ (-(k : ℤ)))) q
  have hg : ∀ N, Measurable (g N) := fun N ↦
    (measurable_const.indicator hS0).add
      (Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hSk k))
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr fun q ↦ ?_)
  by_cases hq : q.1 = q.2
  · refine tendsto_const_nhds.congr' (.of_forall fun N ↦ ?_)
    have hnot (k : ℕ) : q ∉ Sk k := fun h ↦ by
      simp only [Sk, Set.mem_ofPred_eq, hq, sub_self, norm_zero] at h
      exact (zpow_pos (hp0''' p) (-(k : ℤ))).ne' h.symm
    have hsum0 :
        (∑ k ∈ Finset.range N, (Sk k).indicator (fun _ ↦ f ((p : ℝ) ^ (-(k : ℤ)))) q) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hnot k) _
    dsimp only [g]
    rw [Set.indicator_of_mem hq, hsum0, add_zero, hq, sub_self, norm_zero]
  · obtain ⟨k₀, hk₀⟩ := norm_padicInt_ne_zero p (sub_ne_zero.mpr hq)
    refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
    have hnot0 : q ∉ S0 := hq
    have hnotk (k : ℕ) (hk : k ≠ k₀) : q ∉ Sk k := fun h ↦ hk <| by
      have heq := h.symm.trans hk₀
      have hpow := (zpow_right_strictMono₀ (hp1''' p)).injective heq
      omega
    have hmem : q ∈ Sk k₀ := hk₀
    dsimp only [g]
    rw [Set.indicator_of_notMem hnot0, zero_add,
      Finset.sum_eq_single k₀ (fun k _ hne ↦ Set.indicator_of_notMem (hnotk k hne) _)
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      Set.indicator_of_mem hmem, hk₀]

/-- `padicMonnaKernel p f` is Borel measurable on `[0, 1]^2` for any radial function `f`. -/
theorem measurable_padicMonnaKernel (f : ℝ → ℝ) :
    Measurable (padicMonnaKernel p f) :=
  (measurable_padicRadial_prod p f).comp
    (((measurable_monnaIntInv p).comp measurable_fst).prodMk
      ((measurable_monnaIntInv p).comp measurable_snd))

/-- Constant $C_f = (1 - p^{-1}) \sum_{k=0}^\infty p^{-k} |f(p^{-k})| = \int |f(|z|_p)| d\mu$. -/
def padicRadialNormSum (f : ℝ → ℝ) : ℝ :=
  (1 - (p : ℝ)⁻¹) * ∑' k : ℕ, (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|

omit [Fact p.Prime] in
/-- Definitional unfolding of `padicRadialNormSum`. -/
theorem padicRadialNormSum_def (f : ℝ → ℝ) :
    padicRadialNormSum p f =
      (1 - (p : ℝ)⁻¹) * ∑' k : ℕ, (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))| := by rfl

/-- Non-negativity of `padicRadialNormSum`. -/
lemma padicRadialNormSum_nonneg (f : ℝ → ℝ) : 0 ≤ padicRadialNormSum p f :=
  mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp1''' p).le))
    (tsum_nonneg fun _ ↦ mul_nonneg (zpow_nonneg (hp0''' p).le _) (abs_nonneg _))

/-- Exact Haar integral of the radial kernel norm `‖f ‖ξ - η‖‖ₑ`. -/
lemma lintegral_padicRadial_enorm (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (ξ : ℤ_[p]) :
    ∫⁻ η : ℤ_[p], ‖f ‖ξ - η‖‖ₑ ∂padicIntHaar p = ENNReal.ofReal (padicRadialNormSum p f) := by
  have hsing : padicIntHaar p {ξ} = 0 := measure_singleton ξ
  rw [← lintegral_add_compl _ (measurableSet_singleton ξ),
    Measure.restrict_singleton, hsing, zero_smul, lintegral_zero_measure, zero_add,
    ← iUnion_padicSphere_eq_compl p ξ,
    lintegral_iUnion (measurableSet_padicSphere p ξ)
      (fun i j hij ↦ pairwiseDisjoint_padicSphere p ξ (Set.mem_univ i) (Set.mem_univ j) hij)]
  have hterm (k : ℕ) :
      ∫⁻ η in padicSphere p ξ k, ‖f ‖ξ - η‖‖ₑ ∂padicIntHaar p =
        ENNReal.ofReal ((1 - (p : ℝ)⁻¹) *
          ((p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)) := by
    have hcon : Set.EqOn (fun η : ℤ_[p] ↦ ‖f ‖ξ - η‖‖ₑ)
        (fun _ ↦ ‖f ((p : ℝ) ^ (-(k : ℤ)))‖ₑ) (padicSphere p ξ k) := fun η hη ↦ by
      rw [padicSphere_def, Set.mem_ofPred_eq] at hη
      dsimp only
      rw [norm_sub_rev, hη]
    rw [setLIntegral_congr_fun (measurableSet_padicSphere p ξ k) hcon, setLIntegral_const,
      padicIntHaar_sphere p ξ k, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1; ring
  simp_rw [hterm]
  rw [padicRadialNormSum_def, ← tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp1''' p).le))
        (mul_nonneg (zpow_nonneg (hp0''' p).le _) (abs_nonneg _)))
      (hf.mul_left _)]

private lemma integrable_padicRadial_const (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (ξ : ℤ_[p]) :
    Integrable (fun η : ℤ_[p] ↦ (f ‖ξ - η‖ : ℂ)) (padicIntHaar p) := by
  refine ⟨(Complex.measurable_ofReal.comp
      ((measurable_padicRadial_prod p f).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun η : ℤ_[p] ↦ ‖(f ‖ξ - η‖ : ℂ)‖ₑ) = fun η ↦ ‖f ‖ξ - η‖‖ₑ :=
    funext fun η ↦ by rw [← ofReal_norm ((f ‖ξ - η‖ : ℝ) : ℂ), Complex.norm_real, ofReal_norm]
  rw [heq, lintegral_padicRadial_enorm p f hf ξ]
  exact ENNReal.ofReal_lt_top

/-- Raw integral expression for the $p$-adic operator $P_f$:
`(P_f h)(ξ) = ∫_{ℤ_p} f(|ξ - η|_p) (h(η) - h(ξ)) dμ(η)`. -/
def padicDiffFun (f : ℝ → ℝ) (h : ℤ_[p] → ℂ) (ξ : ℤ_[p]) : ℂ :=
  ∫ η : ℤ_[p], (f ‖ξ - η‖ : ℂ) * (h η - h ξ) ∂padicIntHaar p

/-- Definitional unfolding of `padicDiffFun`. -/
theorem padicDiffFun_def (f : ℝ → ℝ) (h : ℤ_[p] → ℂ) (ξ : ℤ_[p]) :
    padicDiffFun p f h ξ = ∫ η : ℤ_[p], (f ‖ξ - η‖ : ℂ) * (h η - h ξ) ∂padicIntHaar p := by rfl

private lemma measurable_padicRadial_left (f : ℝ → ℝ) (η : ℤ_[p]) :
    Measurable (fun ξ : ℤ_[p] ↦ ‖f ‖ξ - η‖‖ₑ) :=
  ((measurable_padicRadial_prod p f).comp
    (Measurable.prodMk measurable_id (measurable_const (a := η)))).eNorm

private lemma measurable_padicRadial_right (f : ℝ → ℝ) (ξ : ℤ_[p]) :
    Measurable (fun η : ℤ_[p] ↦ ‖f ‖ξ - η‖‖ₑ) :=
  ((measurable_padicRadial_prod p f).comp
    (Measurable.prodMk (measurable_const (a := ξ)) measurable_id)).eNorm

/-- Schur-test $L^2$ bound for the radial integral kernel on $\mathbb{Z}_p$. -/
lemma padicKernel_L2_bound (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    {h₀ : ℤ_[p] → ℂ} (hh₀ : StronglyMeasurable h₀) :
    (∫⁻ ξ : ℤ_[p], (∫⁻ η : ℤ_[p], ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ ∂padicIntHaar p) ^ (2 : ℝ)
        ∂padicIntHaar p) ≤
      ENNReal.ofReal (padicRadialNormSum p f) ^ (2 : ℝ) *
        ∫⁻ η : ℤ_[p], ‖h₀ η‖ₑ ^ (2 : ℝ) ∂padicIntHaar p := by
  let μ := padicIntHaar p
  have : SecondCountableTopology ℤ_[p] := secondCountable_of_proper
  have hmK : Measurable fun q : ℤ_[p] × ℤ_[p] ↦ ‖f ‖q.1 - q.2‖‖ₑ :=
    (measurable_padicRadial_prod p f).eNorm
  have hm_h : Measurable fun η : ℤ_[p] ↦ ‖h₀ η‖ₑ := hh₀.measurable.eNorm
  have hcs (ξ : ℤ_[p]) :
      (∫⁻ η : ℤ_[p], ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ ∂μ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (padicRadialNormSum p f) *
          ∫⁻ η : ℤ_[p], ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ ^ (2 : ℝ) ∂μ := by
    let u : ℤ_[p] → ℝ≥0∞ := fun η ↦ ‖f ‖ξ - η‖‖ₑ ^ (1 / 2 : ℝ)
    let v : ℤ_[p] → ℝ≥0∞ := fun η ↦ ‖f ‖ξ - η‖‖ₑ ^ (1 / 2 : ℝ) * ‖h₀ η‖ₑ
    have hu : Measurable u := (measurable_padicRadial_right p f ξ).pow_const _
    have hv : Measurable v := ((measurable_padicRadial_right p f ξ).pow_const _).mul hm_h
    have huv : (fun η : ℤ_[p] ↦ ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ) = u * v := funext fun η ↦ by
      dsimp only [Pi.mul_apply, u, v]
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hu.aemeasurable hv.aemeasurable
    rw [← huv] at hhold
    have hu2 : ∀ η, u η ^ (2 : ℝ) = ‖f ‖ξ - η‖‖ₑ := fun η ↦ by
      dsimp only [u]
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    have hv2 : ∀ η, v η ^ (2 : ℝ) = ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ ^ (2 : ℝ) := fun η ↦ by
      dsimp only [v]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    simp_rw [hu2, hv2] at hhold
    dsimp only [μ] at hhold
    rw [lintegral_padicRadial_enorm p f hf ξ] at hhold
    have hrpow := ENNReal.rpow_le_rpow hhold (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hrpow
    exact hrpow
  refine (lintegral_mono hcs).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  have hm_prod : AEMeasurable (fun q : ℤ_[p] × ℤ_[p] ↦ ‖f ‖q.1 - q.2‖‖ₑ * ‖h₀ q.2‖ₑ ^ (2 : ℝ))
      (μ.prod μ) :=
    (hmK.mul ((hm_h.pow_const 2).comp measurable_snd)).aemeasurable
  rw [lintegral_lintegral_swap hm_prod]
  have hinner (η : ℤ_[p]) :
      ∫⁻ ξ : ℤ_[p], ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (padicRadialNormSum p f) * ‖h₀ η‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_mul_const _ (measurable_padicRadial_left p f η)]
    have hsym : (fun ξ : ℤ_[p] ↦ ‖f ‖ξ - η‖‖ₑ) = fun ξ ↦ ‖f ‖η - ξ‖‖ₑ :=
      funext fun ξ ↦ by rw [norm_sub_rev]
    dsimp only [μ]
    rw [hsym, lintegral_padicRadial_enorm p f hf η, mul_comm]
  rw [lintegral_congr hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne, ← mul_assoc]
  have hsq : ENNReal.ofReal (padicRadialNormSum p f) * ENNReal.ofReal (padicRadialNormSum p f) =
      ENNReal.ofReal (padicRadialNormSum p f) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num,
      ENNReal.rpow_add_of_nonneg _ _ zero_le_one zero_le_one, ENNReal.rpow_one]
  rw [hsq]

private lemma ae_integrable_padicDiff (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (u : Lp ℂ 2 (padicIntHaar p)) :
    ∀ᵐ ξ ∂padicIntHaar p,
      Integrable (fun η : ℤ_[p] ↦ (f ‖ξ - η‖ : ℂ) * ((u : ℤ_[p] → ℂ) η - (u : ℤ_[p] → ℂ) ξ))
        (padicIntHaar p) := by
  let μ := padicIntHaar p
  let u₀ := (Lp.aestronglyMeasurable u).mk u
  have hu₀ : StronglyMeasurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have hae : (u : ℤ_[p] → ℂ) =ᵐ[μ] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hg_bound := padicKernel_L2_bound p f hf hu₀
  have hL2 : ∫⁻ η : ℤ_[p], ‖u₀ η‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    have he := (eLpNorm_congr_ae (p := 2) hae).symm
    have hl : eLpNorm u₀ 2 μ < ⊤ := he.symm ▸ Lp.eLpNorm_lt_top u
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hu₀.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at hl
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at hl
    exact lt_irrefl ⊤ hl
  have hmK : Measurable fun q : ℤ_[p] × ℤ_[p] ↦ ‖f ‖q.1 - q.2‖‖ₑ :=
    (measurable_padicRadial_prod p f).eNorm
  have hg_meas : Measurable (fun ξ : ℤ_[p] ↦ ∫⁻ η, ‖f ‖ξ - η‖‖ₑ * ‖u₀ η‖ₑ ∂μ) :=
    (hmK.mul (hu₀.measurable.eNorm.comp measurable_snd)).lintegral_prod_right'
  have hfin : ∫⁻ ξ, (∫⁻ η, ‖f ‖ξ - η‖‖ₑ * ‖u₀ η‖ₑ ∂μ) ^ (2 : ℝ) ∂μ < ⊤ :=
    hg_bound.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top) hL2)
  have hae_lt : ∀ᵐ ξ ∂μ, ∫⁻ η : ℤ_[p], ‖f ‖ξ - η‖‖ₑ * ‖u₀ η‖ₑ ∂μ < ⊤ := by
    filter_upwards [ae_lt_top (hg_meas.pow_const 2) hfin.ne] with ξ hξ
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at hξ
    exact lt_irrefl ⊤ hξ
  filter_upwards [hae_lt, hae] with ξ hξ hξu
  have hsm : AEStronglyMeasurable
      (fun η ↦ (f ‖ξ - η‖ : ℂ) * ((u : ℤ_[p] → ℂ) η - (u : ℤ_[p] → ℂ) ξ)) μ :=
    (Complex.measurable_ofReal.comp
      ((measurable_padicRadial_prod p f).comp
        (Measurable.prodMk (measurable_const (a := ξ)) measurable_id))).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).sub aestronglyMeasurable_const)
  refine ⟨hsm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle_ae :
      (fun η : ℤ_[p] ↦ ‖(f ‖ξ - η‖ : ℂ) * ((u : ℤ_[p] → ℂ) η - (u : ℤ_[p] → ℂ) ξ)‖ₑ)
        =ᵐ[μ] fun η ↦ ‖(f ‖ξ - η‖ : ℂ) * (u₀ η - u₀ ξ)‖ₑ := by
    filter_upwards [hae] with η hη
    rw [hη, hξu]
  rw [lintegral_congr_ae hle_ae]
  have hmono : ∫⁻ η : ℤ_[p], ‖(f ‖ξ - η‖ : ℂ) * (u₀ η - u₀ ξ)‖ₑ ∂μ ≤
      (∫⁻ η : ℤ_[p], ‖f ‖ξ - η‖‖ₑ * ‖u₀ η‖ₑ ∂μ) +
        ENNReal.ofReal (padicRadialNormSum p f) * ‖u₀ ξ‖ₑ := by
    have hle_pt (η : ℤ_[p]) : ‖(f ‖ξ - η‖ : ℂ) * (u₀ η - u₀ ξ)‖ₑ ≤
        ‖f ‖ξ - η‖‖ₑ * ‖u₀ η‖ₑ + ‖f ‖ξ - η‖‖ₑ * ‖u₀ ξ‖ₑ := by
      rw [eNorm_mul, ← ofReal_norm ((f ‖ξ - η‖ : ℝ) : ℂ), Complex.norm_real, ofReal_norm]
      calc ‖f ‖ξ - η‖‖ₑ * ‖u₀ η - u₀ ξ‖ₑ
          ≤ ‖f ‖ξ - η‖‖ₑ * (‖u₀ η‖ₑ + ‖u₀ ξ‖ₑ) := by gcongr; exact eNorm_sub_le
        _ = ‖f ‖ξ - η‖‖ₑ * ‖u₀ η‖ₑ + ‖f ‖ξ - η‖‖ₑ * ‖u₀ ξ‖ₑ := mul_add _ _ _
    refine (lintegral_mono hle_pt).trans ?_
    have hm_eta : Measurable (fun η : ℤ_[p] ↦ ‖f ‖ξ - η‖‖ₑ * ‖u₀ η‖ₑ) :=
      (measurable_padicRadial_right p f ξ).mul hu₀.measurable.eNorm
    rw [lintegral_add_left hm_eta, lintegral_mul_const _ (measurable_padicRadial_right p f ξ)]
    dsimp only [μ]
    rw [lintegral_padicRadial_enorm p f hf ξ]
  exact hmono.trans_lt (ENNReal.add_lt_top.mpr ⟨hξ,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top⟩)

/-- $L^2(\mathbb{Z}_p, \mu)$ membership and norm bound for `padicDiffFun p f h`. -/
lemma memLp_padicDiffFun (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (h : Lp ℂ 2 (padicIntHaar p)) :
    MemLp (padicDiffFun p f (h : ℤ_[p] → ℂ)) 2 (padicIntHaar p) ∧
      eLpNorm (padicDiffFun p f (h : ℤ_[p] → ℂ)) 2 (padicIntHaar p) ≤
        ENNReal.ofReal (2 * padicRadialNormSum p f) * eLpNorm h 2 (padicIntHaar p) := by
  let μ := padicIntHaar p
  let C := padicRadialNormSum p f
  have hC : 0 ≤ C := padicRadialNormSum_nonneg p f
  let h₀ := (Lp.aestronglyMeasurable h).mk h
  have hh₀ : StronglyMeasurable h₀ := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk
  have hae : (h : ℤ_[p] → ℂ) =ᵐ[μ] h₀ := (Lp.aestronglyMeasurable h).ae_eq_mk
  have hae_diff : padicDiffFun p f (h : ℤ_[p] → ℂ) =ᵐ[μ] padicDiffFun p f h₀ := by
    filter_upwards [hae] with ξ hξ
    refine integral_congr_ae ?_
    filter_upwards [hae] with η hη
    rw [hξ, hη]
  let g : ℤ_[p] → ℝ≥0∞ := fun ξ ↦ ∫⁻ η : ℤ_[p], ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ ∂μ
  have hmK : Measurable fun q : ℤ_[p] × ℤ_[p] ↦ ‖f ‖q.1 - q.2‖‖ₑ :=
    (measurable_padicRadial_prod p f).eNorm
  have hg_meas : Measurable g :=
    (hmK.mul (hh₀.measurable.eNorm.comp measurable_snd)).lintegral_prod_right'
  have hg_bound := padicKernel_L2_bound p f hf hh₀
  have hpt (ξ : ℤ_[p]) :
      ‖padicDiffFun p f h₀ ξ‖ₑ ≤ g ξ + ENNReal.ofReal C * ‖h₀ ξ‖ₑ := by
    have hnorm : ‖∫ η : ℤ_[p], (f ‖ξ - η‖ : ℂ) * (h₀ η - h₀ ξ) ∂μ‖ₑ ≤
        ∫⁻ η : ℤ_[p], ‖(f ‖ξ - η‖ : ℂ) * (h₀ η - h₀ ξ)‖ₑ ∂μ :=
      eNorm_integral_le_lintegral_eNorm _
    refine hnorm.trans ?_
    have hle_pt (η : ℤ_[p]) :
        ‖(f ‖ξ - η‖ : ℂ) * (h₀ η - h₀ ξ)‖ₑ ≤
          ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ + ‖f ‖ξ - η‖‖ₑ * ‖h₀ ξ‖ₑ := by
      rw [eNorm_mul, ← ofReal_norm ((f ‖ξ - η‖ : ℝ) : ℂ), Complex.norm_real, ofReal_norm]
      calc ‖f ‖ξ - η‖‖ₑ * ‖h₀ η - h₀ ξ‖ₑ
          ≤ ‖f ‖ξ - η‖‖ₑ * (‖h₀ η‖ₑ + ‖h₀ ξ‖ₑ) := by gcongr; exact eNorm_sub_le
        _ = ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ + ‖f ‖ξ - η‖‖ₑ * ‖h₀ ξ‖ₑ := mul_add _ _ _
    have hm_eta : Measurable (fun η : ℤ_[p] ↦ ‖f ‖ξ - η‖‖ₑ * ‖h₀ η‖ₑ) :=
      (measurable_padicRadial_right p f ξ).mul hh₀.measurable.eNorm
    refine (lintegral_mono hle_pt).trans ?_
    rw [lintegral_add_left hm_eta, lintegral_mul_const _ (measurable_padicRadial_right p f ξ)]
    dsimp only [μ, C]
    rw [lintegral_padicRadial_enorm p f hf ξ]
  have hL2_h₀ : ∫⁻ η : ℤ_[p], ‖h₀ η‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm h 2 μ ^ (2 : ℝ) := by
    have he := (eLpNorm_congr_ae (p := 2) hae).symm
    rw [← he, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hh₀.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
      ← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hC_pow : ENNReal.ofReal C ^ (2 : ℝ) * (eLpNorm h 2 μ ^ (2 : ℝ)) =
      (ENNReal.ofReal C * eLpNorm h 2 μ) ^ (2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hg_lt : ∀ᵐ ξ ∂μ, g ξ < ⊤ := by
    have hfin : ∫⁻ ξ : ℤ_[p], g ξ ^ (2 : ℝ) ∂μ < ⊤ := by
      refine hg_bound.trans_lt ?_
      rw [hL2_h₀]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top h))
    filter_upwards [ae_lt_top (hg_meas.pow_const 2) hfin.ne] with ξ hξ
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at hξ
    exact lt_irrefl ⊤ hξ
  have hg_elp : eLpNorm (fun ξ ↦ (g ξ).toReal) 2 μ ≤ ENNReal.ofReal C * eLpNorm h 2 μ := by
    have hnorm_eq : eLpNorm (fun ξ ↦ (g ξ).toReal) 2 μ =
        (∫⁻ ξ, g ξ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg_meas.ennreal_toReal.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hg_lt] with ξ hξ
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hξ.ne]
    rw [hnorm_eq]
    have hle := ENNReal.rpow_le_rpow (hg_bound.trans_eq (by rw [hL2_h₀, hC_pow]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hle
  have hnorm_sum : eLpNorm (padicDiffFun p f (h : ℤ_[p] → ℂ)) 2 μ ≤
      ENNReal.ofReal (2 * C) * eLpNorm h 2 μ := by
    rw [eLpNorm_congr_ae hae_diff]
    have hsm_diff : AEStronglyMeasurable (padicDiffFun p f h₀) μ := by
      have hm_prod : StronglyMeasurable
          (fun q : ℤ_[p] × ℤ_[p] ↦ (f ‖q.1 - q.2‖ : ℂ) * (h₀ q.2 - h₀ q.1)) :=
        (Complex.measurable_ofReal.comp (measurable_padicRadial_prod p f)).stronglyMeasurable.mul
          ((hh₀.comp_measurable measurable_snd).sub (hh₀.comp_measurable measurable_fst))
      change AEStronglyMeasurable (fun ξ ↦ ∫ η, (f ‖ξ - η‖ : ℂ) * (h₀ η - h₀ ξ) ∂μ) μ
      exact hm_prod.integral_prod_right'.aestronglyMeasurable
    have hrhs_le : eLpNorm (padicDiffFun p f h₀) 2 μ ≤
        eLpNorm (fun ξ ↦ (g ξ).toReal + C * ‖h₀ ξ‖) 2 μ := by
      refine eLpNorm_mono_eNorm_ae hsm_diff ?_
      filter_upwards [hg_lt] with ξ hξ
      have hge0 : 0 ≤ (g ξ).toReal + C * ‖h₀ ξ‖ :=
        add_nonneg ENNReal.toReal_nonneg (mul_nonneg hC (norm_nonneg _))
      rw [Real.eNorm_of_nonneg hge0, ENNReal.ofReal_add ENNReal.toReal_nonneg
        (mul_nonneg hC (norm_nonneg _)), ENNReal.ofReal_toReal hξ.ne,
        ENNReal.ofReal_mul hC, ofReal_norm]
      exact hpt ξ
    have htri : eLpNorm (fun ξ ↦ (g ξ).toReal + C * ‖h₀ ξ‖) 2 μ ≤
        eLpNorm (fun ξ ↦ (g ξ).toReal) 2 μ + eLpNorm (fun ξ ↦ C * ‖h₀ ξ‖) 2 μ :=
      eLpNorm_add_le (f := fun ξ ↦ (g ξ).toReal) (g := fun ξ ↦ C * ‖h₀ ξ‖) one_le_two
    have hc_elp : eLpNorm (fun ξ ↦ C * ‖h₀ ξ‖) 2 μ = ENNReal.ofReal C * eLpNorm h 2 μ := by
      rw [show (fun ξ ↦ C * ‖h₀ ξ‖) = C • fun ξ ↦ ‖h₀ ξ‖ from rfl, eLpNorm_const_smul,
        Real.eNorm_eq_ofReal hC, eLpNorm_norm, eLpNorm_congr_ae hae.symm]
      exact hh₀.aestronglyMeasurable
    refine hrhs_le.trans (htri.trans ?_)
    rw [hc_elp, two_mul, ENNReal.ofReal_add hC hC, add_mul]
    exact add_le_add hg_elp le_rfl
  exact ⟨hnorm_sum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top h)),
    hnorm_sum⟩

/-- The $p$-adic radial integral operator $P_f : L^2(\mathbb{Z}_p, \mu) \to L^2(\mathbb{Z}_p, \mu)$
defined for any radial kernel $f$ with $\sum_{k=0}^\infty p^{-k} |f(p^{-k})| < \infty$. -/
def padicKernelOpLp (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|) :
    Lp ℂ 2 (padicIntHaar p) →L[ℂ] Lp ℂ 2 (padicIntHaar p) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_padicDiffFun p f hf u).1.toLp (padicDiffFun p f (u : ℤ_[p] → ℂ))
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add (memLp_padicDiffFun p f hf u).1 (memLp_padicDiffFun p f hf v).1,
          MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add u v, ae_integrable_padicDiff p f hf u,
          ae_integrable_padicDiff p f hf v] with ξ hξ hu hv
        rw [Pi.add_apply, padicDiffFun_def, padicDiffFun_def, padicDiffFun_def,
          ← integral_add hu hv]
        refine integral_congr_ae ((Lp.coeFn_add u v).mono fun η hη ↦ ?_)
        dsimp only
        rw [hξ, hη]; simp only [Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_padicDiffFun p f hf u).1,
          MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c u] with ξ hξ
        rw [Pi.smul_apply, smul_eq_mul, padicDiffFun_def, padicDiffFun_def, ← integral_const_mul]
        refine integral_congr_ae ((Lp.coeFn_smul c u).mono fun η hη ↦ ?_)
        dsimp only
        rw [hξ, hη]; simp only [Pi.smul_apply, smul_eq_mul]; ring }
    (2 * padicRadialNormSum p f) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_padicDiffFun p f hf u).1),
        ← ENNReal.toReal_ofReal (mul_nonneg zero_le_two (padicRadialNormSum_nonneg p f)),
        Lp.norm_def (f := u), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
        (memLp_padicDiffFun p f hf u).2

/-- Almost-everywhere representative of `padicKernelOpLp`. -/
theorem padicKernelOpLp_coeFn (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (h : Lp ℂ 2 (padicIntHaar p)) :
    (padicKernelOpLp p f hf h : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] padicDiffFun p f (h : ℤ_[p] → ℂ) := by
  dsimp only [padicKernelOpLp]
  exact MemLp.coeFn_toLp (memLp_padicDiffFun p f hf h).1

/-- The $p$-adic integral operator $D_f : L^2([0, 1], \lambda) \to L^2([0, 1], \lambda)$
defined via conjugation of `padicKernelOpLp` by the Monna pullback `monnaPullbackLIE`. -/
def monnaKernelOpLp (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|) :
    Lp ℂ 2 (volume : Measure I) →L[ℂ] Lp ℂ 2 (volume : Measure I) :=
  ((monnaPullbackLIE p).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((padicKernelOpLp p f hf).comp (monnaPullbackLIE p).toLinearIsometry.toContinuousLinearMap)

/-- Definitional unfolding of `monnaKernelOpLp`. -/
theorem monnaKernelOpLp_def (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|) :
    monnaKernelOpLp p f hf =
      ((monnaPullbackLIE p).symm.toLinearIsometry.toContinuousLinearMap).comp
        ((padicKernelOpLp p f hf).comp
          (monnaPullbackLIE p).toLinearIsometry.toContinuousLinearMap) := by rfl

/-- Intertwining diagram of Theorem 3.1 (`teo 4.1`): `P_f ∘ ρ^* = ρ^* ∘ D_f`. -/
theorem monnaPullbackLIE_monnaKernelOpLp (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (u : Lp ℂ 2 (volume : Measure I)) :
    monnaPullbackLIE p (monnaKernelOpLp p f hf u) =
      padicKernelOpLp p f hf (monnaPullbackLIE p u) := by
  simp [monnaKernelOpLp_def]

/-- Almost-everywhere integral formula
`(D_f u)(x) = ∫_0^1 f(|ρ⁻¹(x) - ρ⁻¹(y)|_p)(u(y) - u(x)) dy`. -/
theorem monnaKernelOpLp_coeFn (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (u : Lp ℂ 2 (volume : Measure I)) :
    (monnaKernelOpLp p f hf u : I → ℂ) =ᵐ[volume]
      kernelOpℂ (padicMonnaKernel p f) (u : I → ℂ) := by
  have h1 : (monnaKernelOpLp p f hf u : I → ℂ) =ᵐ[volume]
      (padicKernelOpLp p f hf (monnaPullbackLIE p u) : ℤ_[p] → ℂ) ∘ monnaIntInv p := by
    rw [monnaKernelOpLp_def]
    exact monnaPullbackLIE_symm_coeFn p (padicKernelOpLp p f hf (monnaPullbackLIE p u))
  have h2 := (measurePreserving_monnaIntInv p).quasiMeasurePreserving.ae_eq_comp
    (padicKernelOpLp_coeFn p f hf (monnaPullbackLIE p u))
  have hu_int : (monnaPullbackLIE p u : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p]
      (u : I → ℂ) ∘ monnaInt p :=
    monnaPullbackLIE_coeFn p u
  have hu_ae : ((monnaPullbackLIE p u : ℤ_[p] → ℂ) ∘ monnaIntInv p) =ᵐ[volume] (u : I → ℂ) := by
    filter_upwards [(measurePreserving_monnaIntInv p).quasiMeasurePreserving.ae_eq_comp
      hu_int] with y hy
    change (monnaPullbackLIE p u : ℤ_[p] → ℂ) (monnaIntInv p y) = (u : I → ℂ) y
    simpa [Function.comp_apply, monnaInt_monnaIntInv p y] using hy
  filter_upwards [h1, h2, hu_ae] with x hx1 hx2 hxu
  dsimp only [Function.comp_apply] at hx1 hx2 hxu
  rw [hx1, hx2, padicDiffFun_def, kernelOpℂ_apply]
  have hint_congr :
      ∫ η : ℤ_[p], (f ‖monnaIntInv p x - η‖ : ℂ) *
        ((monnaPullbackLIE p u : ℤ_[p] → ℂ) η -
          (monnaPullbackLIE p u : ℤ_[p] → ℂ) (monnaIntInv p x)) ∂padicIntHaar p =
      ∫ η : ℤ_[p], (f ‖monnaIntInv p x - η‖ : ℂ) *
        ((u : I → ℂ) (monnaInt p η) - (u : I → ℂ) x) ∂padicIntHaar p := by
    refine integral_congr_ae ?_
    filter_upwards [hu_int] with η hη
    rw [hη, Function.comp_apply, show (monnaPullbackLIE p u : ℤ_[p] → ℂ) (monnaIntInv p x) =
      (u : I → ℂ) x from hxu]
  rw [hint_congr]
  have hsm : AEStronglyMeasurable
      (fun η : ℤ_[p] ↦ (f ‖monnaIntInv p x - η‖ : ℂ) *
        ((u : I → ℂ) (monnaInt p η) - (u : I → ℂ) x))
      (Measure.map (monnaIntInv p) volume) := by
    rw [(measurePreserving_monnaIntInv p).map_eq]
    exact (Complex.measurable_ofReal.comp
      ((measurable_padicRadial_prod p f).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable.mul
      (((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
        (measurePreserving_monnaInt p).quasiMeasurePreserving).sub
          aestronglyMeasurable_const)
  rw [← (measurePreserving_monnaIntInv p).map_eq,
    integral_map (measurable_monnaIntInv p).aemeasurable hsm]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [monnaInt_monnaIntInv p y, padicMonnaKernel_apply]

/-- For `f` bounded on `[0, 1]`, `monnaKernelOpLp p f hf` agrees with
`kernelOpLpCLM (padicMonnaKernel p f)`. -/
theorem monnaKernelOpLp_eq_kernelOpLpCLM (f : ℝ → ℝ) {M : ℝ}
    (hf_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|) :
    monnaKernelOpLp p f hf =
      kernelOpLpCLM (padicMonnaKernel p f) (measurable_padicMonnaKernel p f)
        (fun x y ↦ (padicMonnaKernel_apply p f x y).symm ▸
          hf_bdd _ ⟨norm_nonneg _, PadicInt.norm_le_one _⟩) := by
  ext1 u
  have hu := monnaKernelOpLp_coeFn p f hf u
  have hk := kernelOpLpCLM_coeFn (padicMonnaKernel p f) (measurable_padicMonnaKernel p f)
    (fun x y ↦ (padicMonnaKernel_apply p f x y).symm ▸
      hf_bdd _ ⟨norm_nonneg _, PadicInt.norm_le_one _⟩) u
  exact Lp.ext (hu.trans hk.symm)

end RadialKernelAndOperator

section Theorem3_1_Eigenvalues

variable (p : ℕ) [Fact p.Prime]

/-- Eigenvalue formula
$\lambda_r = (1 - p^{-1})\sum_{k=0}^{r-1} f(p^{-k}) p^{-k} + p^{-r} f(p^{-r})$
of Theorem 3.1 (`teo 4.1`). -/
def padicEigenvalue (f : ℝ → ℝ) (r : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) * ∑ k ∈ Finset.range r, f ((p : ℝ) ^ (-(k : ℤ))) * (p : ℝ) ^ (-(k : ℤ)) +
    (p : ℝ) ^ (-(r : ℤ)) * f ((p : ℝ) ^ (-(r : ℤ)))

omit [Fact p.Prime] in
/-- Definitional unfolding of `padicEigenvalue`. -/
theorem padicEigenvalue_def (f : ℝ → ℝ) (r : ℕ) :
    padicEigenvalue p f r =
      (1 - (p : ℝ)⁻¹) * ∑ k ∈ Finset.range r, f ((p : ℝ) ^ (-(k : ℤ))) * (p : ℝ) ^ (-(k : ℤ)) +
        (p : ℝ) ^ (-(r : ℤ)) * f ((p : ℝ) ^ (-(r : ℤ))) := by rfl

private lemma ultrametric_norm_sub_of_lt {x y : ℤ_[p]} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact (PadicInt.nonarchimedean x (-y)).trans (by simpa [norm_neg] using max_le le_rfl h.le)
  · have htri : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
      simpa [sub_add_cancel] using PadicInt.nonarchimedean (x - y) y
    rcases le_max_iff.mp htri with h1 | h2
    · exact h1
    · exact absurd h2 (not_le.mpr h)

/-- Every Kozyrev wavelet `kozyrevWaveletInt p r a j` has mean zero on its support ball. -/
theorem kozyrevWaveletInt_integral_eq_zero (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) :
    ∫ η in {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(r : ℤ))},
        kozyrevWaveletInt p r a j η ∂padicIntHaar p = 0 := by
  let B : Set ℤ_[p] := {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(r : ℤ))}
  let b := a.appr r
  have hb : b < p ^ r := a.appr_lt r
  let child : Fin p → Set ℤ_[p] := fun ℓ ↦
    {z : ℤ_[p] | ‖z - ((b + ℓ.1 * p ^ r : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ))}
  have hclt (ℓ : Fin p) : b + ℓ.1 * p ^ r < p ^ (r + 1) := by
    have h1 : ℓ.1 + 1 ≤ p := Nat.succ_le_of_lt ℓ.2
    calc b + ℓ.1 * p ^ r < p ^ r + ℓ.1 * p ^ r := Nat.add_lt_add_right hb _
      _ = (ℓ.1 + 1) * p ^ r := by ring
      _ ≤ p * p ^ r := Nat.mul_le_mul_right _ h1
      _ = p ^ (r + 1) := (pow_succ' p r).symm
  have hdig (ℓ : Fin p) {z : ℤ_[p]} (hz : z ∈ child ℓ) : z.digit r = ℓ.1 := by
    have hap := (PadicInt.appr_eq_iff_norm_sub_le z (hclt ℓ)).mpr hz
    rw [PadicInt.digit_eq_appr_div z r, hap,
      Nat.add_mul_div_right _ _ (pow_pos (Fact.out : p.Prime).pos r),
      Nat.div_eq_of_lt hb, zero_add]
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin p)) child :=
    fun ℓ₁ _ ℓ₂ _ hne ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦
      hne (Fin.ext ((hdig ℓ₁ hz1).symm.trans (hdig ℓ₂ hz2)))
  have hmeas (ℓ : Fin p) : MeasurableSet (child ℓ) :=
    measurableSet_closedBall (x := ((b + ℓ.1 * p ^ r : ℕ) : ℤ_[p]))
      (ε := (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)))
  have hunion : B = ⋃ ℓ ∈ (Finset.univ : Finset (Fin p)), child ℓ := by
    ext z
    simp only [B, Set.mem_ofPred_eq, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    refine ⟨fun hz ↦ ?_, fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
    · have hzb : ‖z - (b : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
        rw [show z - (b : ℤ_[p]) = (z - a) + (a - (b : ℤ_[p])) by ring]
        exact (PadicInt.nonarchimedean _ _).trans (max_le hz (PadicInt.norm_sub_appr_le a r))
      have hap : z.appr r = b := (PadicInt.appr_eq_iff_norm_sub_le z hb).mpr hzb
      refine ⟨⟨z.digit r, z.digit_lt r⟩, ?_⟩
      change ‖z - ((b + z.digit r * p ^ r : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ))
      rw [← hap, ← PadicInt.appr_succ_eq_add_digit_mul_pow z r]
      exact PadicInt.norm_sub_appr_le z (r + 1)
    · have hzb : ‖((b + ℓ.1 * p ^ r : ℕ) : ℤ_[p]) - (b : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
        rw [show ((b + ℓ.1 * p ^ r : ℕ) : ℤ_[p]) - (b : ℤ_[p]) =
            (p : ℤ_[p]) ^ r * (ℓ.1 : ℤ_[p]) by push_cast; ring,
          PadicInt.norm_def, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
          norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
        exact mul_le_of_le_one_right (by positivity) (ℓ.1 : ℤ_[p]).2
      have hpow : (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(r : ℤ)) :=
        (zpow_le_zpow_iff_right₀ (hp1''' p)).mpr (by omega)
      rw [show z - a = (z - ((b + ℓ.1 * p ^ r : ℕ) : ℤ_[p])) +
          (((b + ℓ.1 * p ^ r : ℕ) : ℤ_[p]) - (b : ℤ_[p])) + ((b : ℤ_[p]) - a) by ring]
      exact (PadicInt.nonarchimedean _ _).trans (max_le ((PadicInt.nonarchimedean _ _).trans
        (max_le (hℓ.trans hpow) hzb))
        (by simpa [norm_sub_rev] using PadicInt.norm_sub_appr_le a r))
  have hmem_B (ℓ : Fin p) {z : ℤ_[p]} (hz : z ∈ child ℓ) : z ∈ B := by
    rw [hunion]; exact Set.mem_biUnion (Finset.mem_univ _) hz
  have hint_fn (ℓ : Fin p) (_ : ℓ ∈ (Finset.univ : Finset (Fin p))) :
      IntegrableOn (kozyrevWaveletInt p r a j) (child ℓ) (padicIntHaar p) :=
    ((memLp_kozyrevWaveletInt p r a j).integrable one_le_two).integrableOn
  rw [show {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(r : ℤ))} = B from rfl, hunion,
    integral_biUnion_finset Finset.univ (fun ℓ _ ↦ hmeas ℓ)
      (fun ℓ₁ _ ℓ₂ _ h ↦ hdisj (Set.mem_univ ℓ₁) (Set.mem_univ ℓ₂) h) hint_fn]
  have hterm (ℓ : Fin p) :
      ∫ η in child ℓ, kozyrevWaveletInt p r a j η ∂padicIntHaar p =
        Complex.ofReal ((p : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) *
          Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
          padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) := by
    have hcon : Set.EqOn (kozyrevWaveletInt p r a j)
        (fun _ ↦ Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
          padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) (child ℓ) := fun η hη ↦ by
      rw [kozyrevWaveletInt_def]
      split_ifs with h
      · rw [hdig ℓ hη]
      · exact absurd (hmem_B ℓ hη) h
    rw [setIntegral_congr_fun (hmeas ℓ) hcon, setIntegral_const, Complex.real_smul,
      Measure.real, padicIntHaar_closedBall p _ (r + 1), ennr_zpow_neg_p p (r + 1),
      ENNReal.toReal_ofReal (zpow_nonneg (hp0''' p).le _), mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum, sum_padicWaveletChar_mean, mul_zero]

private lemma padicDiffFun_kozyrevWaveletInt (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) (ξ : ℤ_[p]) :
    padicDiffFun p f (kozyrevWaveletInt p r a j) ξ =
      (-padicEigenvalue p f r : ℂ) * kozyrevWaveletInt p r a j ξ := by
  let μ := padicIntHaar p
  let B : Set ℤ_[p] := {η : ℤ_[p] | ‖η - a‖ ≤ (p : ℝ) ^ (-(r : ℤ))}
  have hB : MeasurableSet B := measurableSet_closedBall (x := a) (ε := (p : ℝ) ^ (-(r : ℤ)))
  let Ψ := kozyrevWaveletInt p r a j
  have hΨ_bdd : ∀ η, ‖Ψ η‖ ≤ (p : ℝ) ^ ((r : ℝ) / 2) := fun η ↦ by
    dsimp only [Ψ]
    rw [kozyrevWaveletInt_def]
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hp0''' p).le _),
        padicWaveletChar_def, show (2 * Real.pi * Complex.I * (((j.1 + 1 : ℕ) : ℤ) : ℂ) *
          ((η.digit r : ℤ) : ℂ) / (p : ℂ)) =
          (((2 * Real.pi * (((j.1 + 1 : ℕ) : ℝ) * (η.digit r : ℝ) / p) : ℝ) : ℂ) * Complex.I)
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [norm_zero]; positivity
  have hint : Integrable (fun η : ℤ_[p] ↦ (f ‖ξ - η‖ : ℂ) * (Ψ η - Ψ ξ)) μ := by
    have hsm : AEStronglyMeasurable (fun η : ℤ_[p] ↦ Ψ η - Ψ ξ) μ :=
      ((memLp_kozyrevWaveletInt p r a j).integrable one_le_two).aestronglyMeasurable.sub
        aestronglyMeasurable_const
    simpa only [mul_comm] using (integrable_padicRadial_const p f hf ξ).bdd_mul hsm
      (.of_forall fun η ↦ (norm_sub_le _ _).trans (add_le_add (hΨ_bdd η) (hΨ_bdd ξ)))
  rw [padicDiffFun_def, ← integral_add_compl hB hint]
  by_cases hξ : ξ ∈ B
  · have hB_eq : Set.EqOn (fun η ↦ (f ‖ξ - η‖ : ℂ) * (Ψ η - Ψ ξ))
        (fun η ↦ (f ((p : ℝ) ^ (-(r : ℤ))) : ℂ) * (Ψ η - Ψ ξ)) B := fun η hη ↦ by
      by_cases hclose : ‖ξ - η‖ ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ))
      · have hdig : η.digit r = ξ.digit r := by
          have hξm : ‖ξ - (η.appr (r + 1) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
            rw [show ξ - (η.appr (r + 1) : ℤ_[p]) =
              (ξ - η) + (η - (η.appr (r + 1) : ℤ_[p])) by ring]
            exact (PadicInt.nonarchimedean _ _).trans
              (max_le hclose (PadicInt.norm_sub_appr_le η _))
          have hap := (PadicInt.appr_eq_iff_norm_sub_le ξ (η.appr_lt (r + 1))).mpr hξm
          rw [PadicInt.digit_eq_appr_div η r, PadicInt.digit_eq_appr_div ξ r, hap]
        have hΨ_eq : Ψ η = Ψ ξ := by
          dsimp only [Ψ]
          simp only [kozyrevWaveletInt_def]
          split_ifs with h1 h2 h3
          · rw [hdig]
          · exact absurd hξ h2
          · exact absurd hη h1
          · exact absurd hη h1
        dsimp only [Ψ] at hΨ_eq ⊢
        rw [hΨ_eq, sub_self, mul_zero, mul_zero]
      · have hle : ‖ξ - η‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
          rw [show ξ - η = (ξ - a) + (a - η) by ring]
          refine (PadicInt.nonarchimedean _ _).trans (max_le hξ ?_)
          rw [norm_sub_rev]
          exact hη
        have hs : η ∈ padicSphere p ξ r := by
          rw [padicSphere_eq_sdiff]
          refine ⟨?_, fun h ↦ hclose ?_⟩
          · change ‖η - ξ‖ ≤ _; rwa [norm_sub_rev]
          · change ‖η - ξ‖ ≤ _ at h; rwa [norm_sub_rev] at h
        rw [padicSphere_def, Set.mem_ofPred_eq, norm_sub_rev] at hs
        dsimp only
        rw [hs]
    have hIB : ∫ η in B, (f ‖ξ - η‖ : ℂ) * (Ψ η - Ψ ξ) ∂μ =
        -((p : ℝ) ^ (-(r : ℤ)) * f ((p : ℝ) ^ (-(r : ℤ))) : ℂ) * Ψ ξ := by
      rw [setIntegral_congr_fun hB hB_eq, integral_const_mul,
        integral_sub ((memLp_kozyrevWaveletInt p r a j).integrable one_le_two).integrableOn
          (integrableOn_const (measure_ne_top _ _)),
        kozyrevWaveletInt_integral_eq_zero p r a j, zero_sub, setIntegral_const,
        Measure.real, padicIntHaar_closedBall p a r, ennr_zpow_neg_p p r,
        ENNReal.toReal_ofReal (zpow_nonneg (hp0''' p).le _), Complex.real_smul]
      push_cast; ring
    have hBc_union : Bᶜ = ⋃ k ∈ Finset.range r, padicSphere p a k := by
      ext η
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
        padicSphere_def, exists_prop]
      refine ⟨fun hgt ↦ ?_, fun ⟨k, _, hnorm⟩ hle ↦ ?_⟩
      · have hne : η - a ≠ 0 := fun h0 ↦ hgt (by rw [h0, norm_zero]; positivity)
        obtain ⟨k, hk⟩ := norm_padicInt_ne_zero p hne
        have hlt : (p : ℝ) ^ (-(r : ℤ)) < (p : ℝ) ^ (-(k : ℤ)) := hk ▸ not_le.mp hgt
        have hkr := (zpow_lt_zpow_iff_right₀ (hp1''' p)).mp hlt
        exact ⟨k, by omega, hk⟩
      · rw [hnorm] at hle
        have hkr := (zpow_le_zpow_iff_right₀ (hp1''' p)).mp hle
        omega
    have hBc_eq : Set.EqOn (fun η ↦ (f ‖ξ - η‖ : ℂ) * (Ψ η - Ψ ξ))
        (fun η ↦ -(Ψ ξ) * (f ‖η - a‖ : ℂ)) Bᶜ := fun η hη ↦ by
      have hΨ0 : Ψ η = 0 := by
        dsimp only [Ψ]; rw [kozyrevWaveletInt_def]; split_ifs with h
        · exact absurd h hη
        · rfl
      have hlt : ‖ξ - a‖ < ‖η - a‖ := lt_of_le_of_lt hξ (not_le.mp hη)
      have hnorm : ‖ξ - η‖ = ‖η - a‖ := by
        rw [show ξ - η = -((η - a) - (ξ - a)) by ring, norm_neg]
        exact ultrametric_norm_sub_of_lt p hlt
      dsimp only; dsimp only [Ψ] at hΨ0 ⊢
      rw [hΨ0, zero_sub, hnorm]; ring
    have hint_Bc : ∀ k ∈ Finset.range r,
        IntegrableOn (fun η ↦ -(Ψ ξ) * (f ‖η - a‖ : ℂ)) (padicSphere p a k) μ := fun k _ ↦ by
      have hc : IntegrableOn (fun _ : ℤ_[p] ↦ (f ((p : ℝ) ^ (-(k : ℤ))) : ℂ))
          (padicSphere p a k) μ := integrableOn_const (measure_ne_top _ _)
      have hfk : IntegrableOn (fun η ↦ (f ‖η - a‖ : ℂ)) (padicSphere p a k) μ :=
        hc.congr_fun (fun η hη ↦ by
          rw [padicSphere_def, Set.mem_ofPred_eq] at hη
          exact (congrArg (Complex.ofReal ∘ f) hη).symm) (measurableSet_padicSphere p a k)
      exact hfk.const_mul (-(Ψ ξ))
    have hIBc : ∫ η in Bᶜ, (f ‖ξ - η‖ : ℂ) * (Ψ η - Ψ ξ) ∂μ =
        -(((1 - (p : ℝ)⁻¹) * ∑ k ∈ Finset.range r,
          f ((p : ℝ) ^ (-(k : ℤ))) * (p : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) * Ψ ξ := by
      rw [setIntegral_congr_fun hB.compl hBc_eq, hBc_union,
        integral_biUnion_finset (Finset.range r)
          (fun k _ ↦ measurableSet_padicSphere p a k)
          (fun i _ j _ h ↦ pairwiseDisjoint_padicSphere p a (Set.mem_univ i) (Set.mem_univ j) h)
          hint_Bc]
      have hsph (k : ℕ) :
          ∫ η in padicSphere p a k, -(Ψ ξ) * (f ‖η - a‖ : ℂ) ∂μ =
            -(Ψ ξ) * ((f ((p : ℝ) ^ (-(k : ℤ))) : ℂ) *
              (((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)) := by
        have hcon : Set.EqOn (fun η ↦ -(Ψ ξ) * (f ‖η - a‖ : ℂ))
            (fun _ ↦ -(Ψ ξ) * (f ((p : ℝ) ^ (-(k : ℤ))) : ℂ)) (padicSphere p a k) :=
          fun η hη ↦ by
            rw [padicSphere_def, Set.mem_ofPred_eq] at hη
            dsimp only
            rw [hη]
        rw [setIntegral_congr_fun (measurableSet_padicSphere p a k) hcon, setIntegral_const,
          Complex.real_smul, padicIntHaar_sphere_real p a k]; ring
      have hsub : ∑ k ∈ Finset.range r, (f ((p : ℝ) ^ (-(k : ℤ))) : ℂ) *
            (((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) =
          (1 - ((p : ℝ)⁻¹ : ℂ)) * ∑ k ∈ Finset.range r,
            (f ((p : ℝ) ^ (-(k : ℤ))) : ℂ) * ((p : ℝ) ^ (-(k : ℤ)) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      simp_rw [hsph, ← Finset.mul_sum, hsub]
      push_cast; ring
    rw [hIB, hIBc, padicEigenvalue_def]
    push_cast; ring
  · have hΨξ : Ψ ξ = 0 := by
      dsimp only [Ψ]; rw [kozyrevWaveletInt_def]; split_ifs with h
      · exact absurd h hξ
      · rfl
    have hBc_eq : Set.EqOn (fun η ↦ (f ‖ξ - η‖ : ℂ) * (Ψ η - Ψ ξ)) 0 Bᶜ := fun η hη ↦ by
      have hΨη : Ψ η = 0 := by
        dsimp only [Ψ]; rw [kozyrevWaveletInt_def]; split_ifs with h
        · exact absurd h hη
        · rfl
      change (f ‖ξ - η‖ : ℂ) * (Ψ η - Ψ ξ) = 0
      rw [hΨη, hΨξ, sub_zero, mul_zero]
    have hB_eq : Set.EqOn (fun η ↦ (f ‖ξ - η‖ : ℂ) * (Ψ η - Ψ ξ))
        (fun η ↦ (f ‖ξ - a‖ : ℂ) * Ψ η) B := fun η hη ↦ by
      have hlt : ‖η - a‖ < ‖ξ - a‖ := lt_of_le_of_lt hη (not_le.mp hξ)
      have hnorm : ‖ξ - η‖ = ‖ξ - a‖ := by
        rw [show ξ - η = (ξ - a) - (η - a) by ring]
        exact ultrametric_norm_sub_of_lt p hlt
      dsimp only; dsimp only [Ψ] at hΨξ ⊢
      rw [hnorm, hΨξ, sub_zero]
    rw [setIntegral_congr_fun hB hB_eq, setIntegral_congr_fun hB.compl hBc_eq,
      integral_const_mul, kozyrevWaveletInt_integral_eq_zero p r a j, mul_zero]
    dsimp only [Ψ] at hΨξ
    simp only [Pi.zero_apply, integral_zero, add_zero, hΨξ, mul_zero]

/-- **Eigenvalue property on $\mathbb{Z}_p$**: `kozyrevWaveletIntLp p r a j` is an eigenvector of
`padicKernelOpLp p f hf` with eigenvalue `-padicEigenvalue p f r`. -/
theorem padicKernelOpLp_kozyrevWaveletIntLp (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) :
    padicKernelOpLp p f hf (kozyrevWaveletIntLp p r a j) =
      ((-padicEigenvalue p f r : ℝ) : ℂ) • kozyrevWaveletIntLp p r a j := by
  ext1
  have h1 := padicKernelOpLp_coeFn p f hf (kozyrevWaveletIntLp p r a j)
  have h2 := kozyrevWaveletIntLp_coeFn p r a j
  have hsm := Lp.coeFn_smul ((-padicEigenvalue p f r : ℝ) : ℂ) (kozyrevWaveletIntLp p r a j)
  filter_upwards [h1, h2, hsm] with ξ hξ1 hξ2 hξsm
  rw [hξ1, hξsm, Pi.smul_apply, smul_eq_mul, hξ2, padicDiffFun_def]
  have hint_eq : ∫ η : ℤ_[p], (f ‖ξ - η‖ : ℂ) *
      ((kozyrevWaveletIntLp p r a j : ℤ_[p] → ℂ) η -
        (kozyrevWaveletIntLp p r a j : ℤ_[p] → ℂ) ξ) ∂padicIntHaar p =
      padicDiffFun p f (kozyrevWaveletInt p r a j) ξ := by
    rw [padicDiffFun_def]
    refine integral_congr_ae ?_
    filter_upwards [h2] with η hη
    rw [hη, hξ2]
  rw [hint_eq, padicDiffFun_kozyrevWaveletInt p f hf r a j ξ]
  push_cast; rfl

/-- Every Kozyrev basis wavelet `kozyrevWaveletBasisI p (some ⟨r, n, j⟩)` is an eigenvector of
`padicKernelOpLp p f hf` with eigenvalue `-padicEigenvalue p f r`. -/
theorem padicKernelOpLp_kozyrevWaveletBasisI_some (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (r : ℕ) (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    padicKernelOpLp p f hf (kozyrevWaveletBasisI p (some ⟨r, n, j⟩)) =
      ((-padicEigenvalue p f r : ℝ) : ℂ) • kozyrevWaveletBasisI p (some ⟨r, n, j⟩) := by
  rw [kozyrevWaveletBasisI_some_eq]
  exact padicKernelOpLp_kozyrevWaveletIntLp p f hf r _ j

/-- Constant functions (`kozyrevWaveletBasisI p none`) lie in the kernel of `padicKernelOpLp`. -/
theorem padicKernelOpLp_kozyrevWaveletBasisI_none (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|) :
    padicKernelOpLp p f hf (kozyrevWaveletBasisI p none) = 0 := by
  ext1
  have h1 := padicKernelOpLp_coeFn p f hf (kozyrevWaveletBasisI p none)
  have h2 := kozyrevWaveletBasisI_none p
  filter_upwards [h1, h2, Lp.coeFn_zero ℂ 2 (padicIntHaar p)] with ξ hξ1 hξ2 hξ0
  rw [hξ1, hξ0, Pi.zero_apply, padicDiffFun_def]
  have hae : (fun η : ℤ_[p] ↦ (f ‖ξ - η‖ : ℂ) *
      ((kozyrevWaveletBasisI p none : ℤ_[p] → ℂ) η -
        (kozyrevWaveletBasisI p none : ℤ_[p] → ℂ) ξ)) =ᵐ[padicIntHaar p] 0 := by
    filter_upwards [h2] with η hη
    simp only [hη, hξ2, Pi.one_apply, sub_self, mul_zero, Pi.zero_apply]
  rw [integral_congr_ae hae]
  simp only [Pi.zero_apply, integral_zero]

/-- **Theorem 3.1 (`teo 4.1`, repaired sign & scale)**: Every generalized Haar wavelet
`haarWaveletBasisI p (some ⟨r, n, j⟩)` (representing $\psi_{-r, n, j}^{(p)}$ supported in $[0, 1]$)
is an eigenvector of `monnaKernelOpLp p f hf` ($D_f$) with eigenvalue `-padicEigenvalue p f r`. -/
theorem monnaKernelOpLp_haarWaveletBasisI (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (r : ℕ) (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    monnaKernelOpLp p f hf (haarWaveletBasisI p (some ⟨r, n, j⟩)) =
      ((-padicEigenvalue p f r : ℝ) : ℂ) • haarWaveletBasisI p (some ⟨r, n, j⟩) := by
  apply (monnaPullbackLIE p).injective
  rw [monnaPullbackLIE_monnaKernelOpLp, map_smul, ← kozyrevWaveletBasisI_apply]
  exact padicKernelOpLp_kozyrevWaveletBasisI_some p f hf r n j

/-- The constant function `haarWaveletBasisI p none` lies in the kernel of `monnaKernelOpLp`. -/
theorem monnaKernelOpLp_haarWaveletBasisI_none (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|) :
    monnaKernelOpLp p f hf (haarWaveletBasisI p none) = 0 := by
  apply (monnaPullbackLIE p).injective
  rw [monnaPullbackLIE_monnaKernelOpLp, map_zero, ← kozyrevWaveletBasisI_apply]
  exact padicKernelOpLp_kozyrevWaveletBasisI_none p f hf

end Theorem3_1_Eigenvalues

section Theorem3_2_SemigroupAndPullback

variable (p : ℕ) [Fact p.Prime]

/-- **Theorem 3.2 (Part 1)**: Unitary semigroup equivalence
$e^{t D_f} = (\rho^*)^{-1} e^{t P_f} \rho^*$ on $L^2([0, 1], \lambda)$. -/
theorem exp_monnaKernelOpLp_eq_conj (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (t : ℝ) :
    NormedSpace.exp (t • monnaKernelOpLp p f hf) =
      ((monnaPullbackLIE p).symm.toLinearIsometry.toContinuousLinearMap).comp
        ((NormedSpace.exp (t • padicKernelOpLp p f hf)).comp
          (monnaPullbackLIE p).toLinearIsometry.toContinuousLinearMap) := by
  let E := (monnaPullbackLIE p).toLinearIsometry.toContinuousLinearMap
  let Einv := (monnaPullbackLIE p).symm.toLinearIsometry.toContinuousLinearMap
  let D := monnaKernelOpLp p f hf
  let P := padicKernelOpLp p f hf
  have hcomp_id : E.comp Einv = ContinuousLinearMap.id ℂ (Lp ℂ 2 (padicIntHaar p)) := by
    ext1 v; simp [E, Einv]
  have hpow (k : ℕ) : (t • D) ^ k = Einv.comp (((t • P) ^ k).comp E) := by
    induction k with
    | zero =>
      ext1 u
      simp [E, Einv]
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ih]
      ext1 u
      simp only [ContinuousLinearMap.comp_apply]
      have hid : E (Einv (((t • P) ^ k) (E u))) = ((t • P) ^ k) (E u) :=
        congrArg (fun L : Lp ℂ 2 (padicIntHaar p) →L[ℂ] Lp ℂ 2 (padicIntHaar p) ↦ L _) hcomp_id
      have hD : D = Einv.comp (P.comp E) := monnaKernelOpLp_def p f hf
      rw [hD]
      change t • Einv (P (E (Einv (((t • P) ^ k) (E u))))) = Einv (t • P (((t • P) ^ k) (E u)))
      rw [hid]
      exact (map_smul (Einv.restrictScalars ℝ) t _).symm
  let Φ : (Lp ℂ 2 (padicIntHaar p) →L[ℂ] Lp ℂ 2 (padicIntHaar p)) →L[ℂ]
      (Lp ℂ 2 (volume : Measure I) →L[ℂ] Lp ℂ 2 (volume : Measure I)) :=
    (ContinuousLinearMap.compL ℂ _ _ _ Einv).comp
      ((ContinuousLinearMap.compL ℂ _ _ _).flip E)
  have hΦ_apply (T : Lp ℂ 2 (padicIntHaar p) →L[ℂ] Lp ℂ 2 (padicIntHaar p)) :
      Φ T = Einv.comp (T.comp E) := by rfl
  have hsP := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • P)).mapL Φ
  have hsD := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • D)
  have heq_series : (fun k : ℕ ↦ Φ (((k.factorial : ℂ)⁻¹) • (t • P) ^ k)) =
      fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (t • D) ^ k := funext fun k ↦ by
    rw [map_smul, hΦ_apply, hpow]
  rw [heq_series] at hsP
  change NormedSpace.exp (t • D) = Einv.comp ((NormedSpace.exp (t • P)).comp E)
  rw [← hΦ_apply]
  exact hsD.unique hsP

/-- Spectral evolution of a wavelet basis mode under $e^{t D_f}$. -/
theorem exp_monnaKernelOpLp_haarWaveletBasisI (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (t : ℝ) (r : ℕ) (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    NormedSpace.exp (t • monnaKernelOpLp p f hf) (haarWaveletBasisI p (some ⟨r, n, j⟩)) =
      Complex.exp ((-(t * padicEigenvalue p f r) : ℝ) : ℂ) •
        haarWaveletBasisI p (some ⟨r, n, j⟩) := by
  have heig : (t • monnaKernelOpLp p f hf) (haarWaveletBasisI p (some ⟨r, n, j⟩)) =
      ((-(t * padicEigenvalue p f r) : ℝ) : ℂ) • haarWaveletBasisI p (some ⟨r, n, j⟩) := by
    change t • monnaKernelOpLp p f hf (haarWaveletBasisI p (some ⟨r, n, j⟩)) = _
    rw [monnaKernelOpLp_haarWaveletBasisI, ← smul_assoc, Complex.real_smul]
    congr 1; push_cast; ring
  rw [congrFun Complex.exp_eq_exp_ℂ]
  exact (t • monnaKernelOpLp p f hf).exp_apply_of_apply_eq_smul heig

/-- The constant mode `haarWaveletBasisI p none` is fixed by $e^{t D_f}$. -/
theorem exp_monnaKernelOpLp_haarWaveletBasisI_none (f : ℝ → ℝ)
    (hf : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))|)
    (t : ℝ) :
    NormedSpace.exp (t • monnaKernelOpLp p f hf) (haarWaveletBasisI p none) =
      haarWaveletBasisI p none :=
  ContinuousLinearMap.exp_apply_of_apply_eq_zero (by
    change t • monnaKernelOpLp p f hf (haarWaveletBasisI p none) = 0
    rw [monnaKernelOpLp_haarWaveletBasisI_none, smul_zero])

/-- Countable set of points in $\mathbb{Z}_p$ where `monnaInt` is not injective. -/
@[expose] def monnaIntCollisionSet : Set ℤ_[p] :=
  {z : ℤ_[p] | ∃ w : ℤ_[p], w ≠ z ∧ monnaInt p w = monnaInt p z}

/-- Definitional unfolding of `monnaIntCollisionSet`. -/
theorem monnaIntCollisionSet_def :
    monnaIntCollisionSet p =
      {z : ℤ_[p] | ∃ w : ℤ_[p], w ≠ z ∧ monnaInt p w = monnaInt p z} := by rfl

/-- `monnaIntCollisionSet p` is countable (hence Haar-null on $\mathbb{Z}_p$). -/
theorem countable_monnaIntCollisionSet : (monnaIntCollisionSet p).Countable := by
  have hsub (a : ℕ) :
      Subsingleton {z : ℤ_[p] | monnaInt p z = monnaInt p (a : ℤ_[p]) ∧
        ∀ b : ℕ, 0 < b → z ≠ (b : ℤ_[p])} :=
    ⟨fun ⟨_, hz1, hn1⟩ ⟨_, hz2, hn2⟩ ↦ Subtype.ext <| by
      rcases eq_or_natCast_of_monnaInt_eq p (hz1.trans hz2.symm) with
        rfl | ⟨b, hb, hzb⟩ | ⟨b, hb, hzb⟩
      exacts [rfl, absurd hzb (hn1 b hb), absurd hzb (hn2 b hb)]⟩
  refine ((Set.countable_range (Nat.cast : ℕ → ℤ_[p])).union
    (Set.countable_iUnion fun a : ℕ ↦
      Set.countable_univ.image (Subtype.val :
        {z : ℤ_[p] | monnaInt p z = monnaInt p (a : ℤ_[p]) ∧
          ∀ b : ℕ, 0 < b → z ≠ (b : ℤ_[p])} → ℤ_[p]))).mono fun z hz ↦ ?_
  by_cases hn : ∃ b : ℕ, 0 < b ∧ z = (b : ℤ_[p])
  · exact Or.inl (let ⟨b, _, hb⟩ := hn; ⟨b, hb.symm⟩)
  · push Not at hn
    obtain ⟨w, hwz, hmw⟩ := hz
    rcases eq_or_natCast_of_monnaInt_eq p hmw with rfl | ⟨a, _, ha⟩ | ⟨a, ha, hza⟩
    · exact absurd rfl hwz
    · refine Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨⟨z, ha ▸ hmw.symm, hn⟩, trivial, rfl⟩⟩)
    · exact absurd hza (hn a ha)

/-- Pull-back pure-jump process $X_t^* = \rho^{-1}(X_t)$ on $\mathbb{Z}_p$. -/
@[expose] noncomputable def pullbackJumpProcess (x : ℤ_[p]) (ω : (ℕ → I) × (ℕ → ℝ)) (t : ℝ) :
    ℤ_[p] :=
  monnaIntInv p (jumpProcess (monnaInt p x) ω t)

/-- Definitional unfolding of `pullbackJumpProcess`. -/
theorem pullbackJumpProcess_def (x : ℤ_[p]) (ω : (ℕ → I) × (ℕ → ℝ)) (t : ℝ) :
    pullbackJumpProcess p x ω t = monnaIntInv p (jumpProcess (monnaInt p x) ω t) := by rfl

end Theorem3_2_SemigroupAndPullback

end

end Papers.arxiv_2608_02103
