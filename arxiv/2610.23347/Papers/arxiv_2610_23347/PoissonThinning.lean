module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_23347.UniformTransport
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Poisson Thinning and Piecewise Uniform Transport Processes

Establishes the symmetric Bernoulli XOR bijection, Poisson thinning of `Exp(2 n^2)`-spaced
piecewise constant velocities into an `IsUniformTransportGenerator`, and the resulting
`HasUniformTransportLaw` and zero-mean identities.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_23347

/-! ### 1. Fair Bernoulli measures on `Bool` and `ℕ → Bool` -/

/-- Symmetric `Bernoulli(1 / 2)` probability measure on `Bool`. -/
def fairBoolMeasure : Measure Bool :=
  bernoulliMeasure false true ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional expansion of `fairBoolMeasure`. -/
theorem fairBoolMeasure_def :
    fairBoolMeasure = bernoulliMeasure false true ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

/-- `fairBoolMeasure` is a probability measure. -/
theorem isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  rw [fairBoolMeasure_def]; infer_instance

/-- Every singleton `{b}` has measure `1 / 2` under `fairBoolMeasure`. -/
theorem fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (1 / 2 : ℝ≥0∞) := by
  rw [fairBoolMeasure_def]
  cases b
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton false)
      (by simp) (by simp)]
    have hhalf : unitInterval.toNNReal ⟨1 / 2, by norm_num, by norm_num⟩ = (1 / 2 : ℝ≥0) := by
      ext; simp
    rw [hhalf]; norm_num
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton true)
      (by simp) (by simp)]
    have hhalf : unitInterval.toNNReal (σ ⟨1 / 2, by norm_num, by norm_num⟩) = (1 / 2 : ℝ≥0) := by
      ext; simp [unitInterval.coe_symm_eq]; norm_num
    rw [hhalf]; norm_num

/-- Infinite i.i.d. product of `fairBoolMeasure` on `ℕ → Bool`. -/
def fairBoolSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure

/-- Definitional expansion of `fairBoolSeqMeasure`. -/
theorem fairBoolSeqMeasure_def :
    fairBoolSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure := by rfl

/-- `fairBoolSeqMeasure` is a probability measure. -/
theorem isProbabilityMeasure_fairBoolSeqMeasure : IsProbabilityMeasure fairBoolSeqMeasure := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  rw [fairBoolSeqMeasure_def]; infer_instance

/-! ### 2. XOR sequence bijection and independence -/

/-- Forward XOR difference map on `ℕ → Bool`, sending `b` to
`0 ↦ b 0` and `m + 1 ↦ xor (b m) (b (m + 1))`. -/
def xorDiffSeq (b : ℕ → Bool) : ℕ → Bool
  | 0 => b 0
  | m + 1 => xor (b m) (b (m + 1))

/-- Definitional characterization of `xorDiffSeq`. -/
theorem xorDiffSeq_def (b : ℕ → Bool) (k : ℕ) :
    xorDiffSeq b k = match k with
      | 0 => b 0
      | m + 1 => xor (b m) (b (m + 1)) := by
  cases k <;> rfl

/-- Value of `xorDiffSeq` at `0`. -/
@[simp] theorem xorDiffSeq_zero (b : ℕ → Bool) : xorDiffSeq b 0 = b 0 := by rfl

/-- Value of `xorDiffSeq` at `m + 1`. -/
@[simp] theorem xorDiffSeq_succ (b : ℕ → Bool) (m : ℕ) :
    xorDiffSeq b (m + 1) = xor (b m) (b (m + 1)) := by rfl

/-- Inverse cumulative XOR map on `ℕ → Bool`, sending `d` to
`0 ↦ d 0` and `m + 1 ↦ xor (xorPartialSeq d m) (d (m + 1))`. -/
def xorPartialSeq (d : ℕ → Bool) : ℕ → Bool
  | 0 => d 0
  | m + 1 => xor (xorPartialSeq d m) (d (m + 1))

/-- Value of `xorPartialSeq` at `0`. -/
@[simp] theorem xorPartialSeq_zero (d : ℕ → Bool) : xorPartialSeq d 0 = d 0 := by rfl

/-- Value of `xorPartialSeq` at `m + 1`. -/
@[simp] theorem xorPartialSeq_succ (d : ℕ → Bool) (m : ℕ) :
    xorPartialSeq d (m + 1) = xor (xorPartialSeq d m) (d (m + 1)) := by rfl

/-- `xorPartialSeq` is a left inverse to `xorDiffSeq`. -/
theorem xorPartialSeq_xorDiffSeq (b : ℕ → Bool) : xorPartialSeq (xorDiffSeq b) = b := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorPartialSeq_succ, xorDiffSeq_succ, ih]
    cases b k <;> cases b (k + 1) <;> rfl

/-- `xorPartialSeq` is a right inverse to `xorDiffSeq`. -/
theorem xorDiffSeq_xorPartialSeq (d : ℕ → Bool) : xorDiffSeq (xorPartialSeq d) = d := by
  funext k
  induction k with
  | zero => rfl
  | succ k _ =>
    simp only [xorDiffSeq_succ, xorPartialSeq_succ]
    cases xorPartialSeq d k <;> cases d (k + 1) <;> rfl

private lemma measurable_xor_comp {α : Type*} [MeasurableSpace α] {f g : α → Bool}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ xor (f a) (g a)) :=
  (Measurable.of_discrete (f := fun p : Bool × Bool ↦ xor p.1 p.2)).comp (hf.prodMk hg)

/-- Measurability of `xorDiffSeq`. -/
theorem measurable_xorDiffSeq : Measurable xorDiffSeq := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  cases k with
  | zero => exact measurable_pi_apply 0
  | succ m =>
    simp only [xorDiffSeq_succ]
    exact measurable_xor_comp (measurable_pi_apply m) (measurable_pi_apply (m + 1))

/-- Measurability of `xorPartialSeq`. -/
theorem measurable_xorPartialSeq : Measurable xorPartialSeq := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  induction k with
  | zero => exact measurable_pi_apply 0
  | succ m ih =>
    simp only [xorPartialSeq_succ]
    exact measurable_xor_comp ih (measurable_pi_apply (m + 1))

private def resBool (N : ℕ) (b : ℕ → Bool) (i : Fin (N + 1)) : Bool := b i.1

private def xorDiffFin (N : ℕ) (v : Fin (N + 1) → Bool) (i : Fin (N + 1)) : Bool :=
  if _ : i.1 = 0 then v 0 else xor (v ⟨i.1 - 1, by omega⟩) (v i)

private lemma resBool_comp_xorDiffSeq (N : ℕ) :
    resBool N ∘ xorDiffSeq = xorDiffFin N ∘ resBool N := by
  funext b i; rcases i with ⟨_ | m, hm⟩ <;> simp [resBool, xorDiffFin, xorDiffSeq]

private lemma xorDiffFin_injective (N : ℕ) : Function.Injective (xorDiffFin N) := by
  have hxor_inj : ∀ a b c : Bool, xor a b = xor a c → b = c := by decide
  intro u v huv; funext i
  have hrec : ∀ k : ℕ, (hk : k < N + 1) → u ⟨k, hk⟩ = v ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simpa [xorDiffFin] using congrFun huv 0
    | succ m ih =>
      intro hk
      have hm_lt : m < N + 1 := by omega
      have hs := congrFun huv ⟨m + 1, hk⟩
      simp only [xorDiffFin, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hs
      have hm_eq : u ⟨m, hm_lt⟩ = v ⟨m, hm_lt⟩ := ih hm_lt
      rw [hm_eq] at hs; exact hxor_inj _ _ _ hs
  exact hrec i.1 i.2

/-- `xorDiffSeq` preserves the infinite fair Bernoulli product measure `fairBoolSeqMeasure`. -/
theorem measurePreserving_xorDiffSeq :
    MeasurePreserving xorDiffSeq fairBoolSeqMeasure fairBoolSeqMeasure := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have : IsProbabilityMeasure fairBoolSeqMeasure := isProbabilityMeasure_fairBoolSeqMeasure
  refine ⟨measurable_xorDiffSeq, ?_⟩
  rw [fairBoolSeqMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  let N : ℕ := s.sup id
  have hres_meas (n : ℕ) : Measurable (resBool n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let μN : Measure (Fin (N + 1) → Bool) := Measure.pi fun _ : Fin (N + 1) ↦ fairBoolMeasure
  have hmap_res : fairBoolSeqMeasure.map (resBool N) = μN := by
    rw [fairBoolSeqMeasure_def]
    change (Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure).map
      (fun b (i : Fin (N + 1)) ↦ b i.1) = μN
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hμN_sing (v : Fin (N + 1) → Bool) : μN {v} = (1 / 2 : ℝ≥0∞) ^ (N + 1) := by
    have hpi : ({v} : Set (Fin (N + 1) → Bool)) = Set.univ.pi fun i ↦ {v i} := by
      ext w; simp [funext_iff]
    rw [hpi, Measure.pi_pi]; simp [fairBoolMeasure_singleton]
  have hbij : Function.Bijective (xorDiffFin N) :=
    (Finite.injective_iff_bijective).mp (xorDiffFin_injective N)
  have hmap_xorFin : μN.map (xorDiffFin N) = μN := by
    refine Measure.ext_of_singleton fun w ↦ ?_
    obtain ⟨v, rfl⟩ := hbij.surjective w
    have hpre : xorDiffFin N ⁻¹' {xorDiffFin N v} = {v} := by
      ext u; simp [hbij.injective.eq_iff]
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre,
      hμN_sing v, hμN_sing (xorDiffFin N v)]
  have hmap_res_xor : (fairBoolSeqMeasure.map xorDiffSeq).map (resBool N) =
      fairBoolSeqMeasure.map (resBool N) := by
    rw [Measure.map_map (hres_meas N) measurable_xorDiffSeq, resBool_comp_xorDiffSeq,
      ← Measure.map_map Measurable.of_discrete (hres_meas N), hmap_res, hmap_xorFin]
  let s' : Finset (Fin (N + 1)) := s.preimage Fin.val Fin.val_injective.injOn
  let S : Set (Fin (N + 1) → Bool) := (s' : Set (Fin (N + 1))).pi fun i ↦ t i.1
  have hS_meas : MeasurableSet S := MeasurableSet.pi s'.countable_toSet fun i _ ↦ ht i.1
  have hpre_S : (resBool N) ⁻¹' S = (s : Set ℕ).pi t := by
    ext b
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_preimage, S, resBool]
    exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩ hi,
      fun h i hi ↦ h i.1 hi⟩
  rw [← fairBoolSeqMeasure_def, ← hpre_S, ← Measure.map_apply (hres_meas N) hS_meas,
    hmap_res_xor, Measure.map_apply (hres_meas N) hS_meas, hpre_S, fairBoolSeqMeasure_def,
    Measure.infinitePi_pi _ fun i _ ↦ ht i]

/-- Given an i.i.d. sequence `b` of fair `Bool` random variables under `P`, the XOR differences
`d j ω := xor (b j ω) (b (j + 1) ω)` form an i.i.d. fair `Bool` sequence independent of `b 0`. -/
theorem indepFun_xor_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : ℕ → Ω → Bool} (hb_meas : ∀ j, Measurable (b j)) (hb_indep : iIndepFun b P)
    (hb_law : ∀ j, HasLaw (b j) fairBoolMeasure P) :
    iIndepFun (fun j ω ↦ xor (b j ω) (b (j + 1) ω)) P ∧
      (∀ j, HasLaw (fun ω ↦ xor (b j ω) (b (j + 1) ω)) fairBoolMeasure P) ∧
      IndepFun (b 0) (fun ω j ↦ xor (b j ω) (b (j + 1) ω)) P := by
  have : IsProbabilityMeasure P := hb_indep.isProbabilityMeasure
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let Y : ℕ → Ω → Bool := fun k ω ↦ xorDiffSeq (fun j ↦ b j ω) k
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_xorDiffSeq.comp (measurable_pi_iff.mpr hb_meas))
  have hb_map : P.map (fun ω j ↦ b j ω) = fairBoolSeqMeasure := by
    rw [hb_indep.map_fun_eq_infinitePi_map hb_meas, fairBoolSeqMeasure_def]
    exact congrArg Measure.infinitePi (funext fun j ↦ (hb_law j).map_eq)
  have hY_map : P.map (fun ω k ↦ Y k ω) = fairBoolSeqMeasure := by
    change P.map (xorDiffSeq ∘ fun ω j ↦ b j ω) = fairBoolSeqMeasure
    rw [← Measure.map_map measurable_xorDiffSeq (measurable_pi_iff.mpr hb_meas), hb_map,
      measurePreserving_xorDiffSeq.map_eq]
  have hY_law : ∀ k, HasLaw (Y k) fairBoolMeasure P := fun k ↦ by
    refine ⟨(hY_meas k).aemeasurable, ?_⟩
    change P.map ((fun f : ℕ → Bool ↦ f k) ∘ fun ω j ↦ Y j ω) = fairBoolMeasure
    rw [← Measure.map_map (measurable_pi_apply k) (measurable_pi_iff.mpr hY_meas), hY_map,
      fairBoolSeqMeasure_def, Measure.infinitePi_map_eval]
  have hY_indep : iIndepFun Y P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY_meas, hY_map, fairBoolSeqMeasure_def]
    exact congrArg Measure.infinitePi (funext fun k ↦ (hY_law k).map_eq.symm)
  refine ⟨hY_indep.precomp Nat.succ_injective, fun j ↦ hY_law (j + 1), ?_⟩
  have hset := hY_indep.indepFun_set ({0} : Set ℕ) (Set.Ici 1) (by simp) hY_meas
  let φ : (({0} : Set ℕ) → Bool) → Bool := fun x ↦ x ⟨0, Set.mem_singleton 0⟩
  let ψ : (Set.Ici (1 : ℕ) → Bool) → (ℕ → Bool) := fun y j ↦ y ⟨j + 1, Nat.le_add_left 1 j⟩
  exact hset.comp (measurable_pi_apply _ : Measurable φ)
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _ : Measurable ψ)

/-! ### 3. Piecewise transport process and deterministic bounds -/

/-- Piecewise constant-velocity transport process with initial/switching signs `b : ℕ → Ω → Bool`,
holding durations `E : ℕ → Ω → ℝ≥0`, and speed `n : ℕ`. -/
def piecewiseTransport {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    (t : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ) * ∫ r in (0 : ℝ)..t,
    (if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1)

/-- Definitional expansion of `piecewiseTransport`. -/
theorem piecewiseTransport_def {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    (t : ℝ) (ω : Ω) :
    piecewiseTransport n b E t ω =
      (n : ℝ) * ∫ r in (0 : ℝ)..t,
        (if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1) := by
  rfl

/-- Pointwise evaluation of `piecewiseTransport`. -/
@[simp] theorem piecewiseTransport_apply {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool)
    (E : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) :
    piecewiseTransport n b E t ω =
      (n : ℝ) * ∫ r in (0 : ℝ)..t,
        (if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1) := by
  rfl

/-- `piecewiseTransport` vanishes at `t = 0`. -/
theorem piecewiseTransport_zero {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    (ω : Ω) : piecewiseTransport n b E 0 ω = 0 := by simp

/-- `piecewiseTransport` vanishes identically when speed `n = 0`. -/
theorem piecewiseTransport_zero_speed {Ω : Type*} (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    (t : ℝ) (ω : Ω) : piecewiseTransport 0 b E t ω = 0 := by simp

/-- The piecewise constant sign integrand is `IntervalIntegrable` on every `[a, c]`. -/
theorem intervalIntegrable_piecewiseSign {Ω : Type*} (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    (ω : Ω) (a c : ℝ) :
    IntervalIntegrable
      (fun r : ℝ ↦
        if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1)
      volume a c := by
  have hmono : Monotone fun r : ℝ ↦ TauCeti.Probability.renewalCountNat E r.toNNReal ω :=
    (TauCeti.Probability.monotone_renewalCountNat E ω).comp (fun _ _ h ↦ Real.toNNReal_mono h)
  have hm : Measurable
      (fun r : ℝ ↦
        if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1) :=
    (measurable_from_top (f := fun k ↦ if b k ω then (-1 : ℝ) else 1)).comp hmono.measurable
  refine IntervalIntegrable.mono_fun' (μ := volume) (a := a) (b := c)
    (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun r ↦ by dsimp only; split_ifs <;> simp

/-- Speed-`n` Lipschitz property `|piecewiseTransport n b E t ω - piecewiseTransport n b E t' ω|
≤ n |t - t'|`. -/
theorem abs_piecewiseTransport_sub_le {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    (t t' : ℝ) (ω : Ω) :
    |piecewiseTransport n b E t ω - piecewiseTransport n b E t' ω| ≤ (n : ℝ) * |t - t'| := by
  rw [piecewiseTransport_apply, piecewiseTransport_apply, ← mul_sub,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_piecewiseSign b E ω 0 t)
      (intervalIntegrable_piecewiseSign b E ω 0 t'),
    abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have h1 : ∀ r ∈ Set.uIoc t' t,
      ‖if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1‖ ≤
        (1 : ℝ) := fun r _ ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num
  simpa only [Real.norm_eq_abs, one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const h1

/-- Amplitude bound `|piecewiseTransport n b E t ω| ≤ n` on `[0, 1]`. -/
theorem abs_piecewiseTransport_le {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    |piecewiseTransport n b E t ω| ≤ (n : ℝ) := by
  have hsub := abs_piecewiseTransport_sub_le n b E t 0 ω
  rw [piecewiseTransport_zero, sub_zero, sub_zero, abs_of_nonneg ht.1] at hsub
  exact hsub.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) ht.2)

/-- Pathwise continuity of `piecewiseTransport n b E · ω`. -/
theorem continuous_piecewiseTransport {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    (ω : Ω) : Continuous (piecewiseTransport n b E · ω) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε / ((n : ℝ) + 1), by positivity, fun {t} ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  calc |piecewiseTransport n b E t ω - piecewiseTransport n b E t₀ ω|
      ≤ (n : ℝ) * |t - t₀| := abs_piecewiseTransport_sub_le n b E t t₀ ω
    _ ≤ (n : ℝ) * (ε / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Measurability of `piecewiseTransport n b E t` when `b` and `E` are coordinatewise
measurable. -/
theorem measurable_piecewiseTransport {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {b : ℕ → Ω → Bool} {E : ℕ → Ω → ℝ≥0}
    (hb : ∀ j, Measurable (b j)) (hE : ∀ j, Measurable (E j)) (t : ℝ) :
    Measurable (piecewiseTransport n b E t) := by
  let G : Set Ω := ⋂ M : ℕ, ⋃ k : ℕ, {ω | (M : ℝ≥0) ≤ TauCeti.Probability.arrival E k ω}
  have hG_eq : G = {ω | Tendsto (fun k ↦ TauCeti.Probability.arrival E k ω) atTop atTop} := by
    ext ω
    simp only [G, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Filter.tendsto_atTop_atTop]
    constructor
    · intro h r; obtain ⟨M, hM⟩ := exists_nat_ge r; obtain ⟨k, hk⟩ := h M
      exact ⟨k, fun m hm ↦ (hM.trans hk).trans (TauCeti.Probability.monotone_arrival E ω hm)⟩
    · intro h M; obtain ⟨k, hk⟩ := h (M : ℝ≥0); exact ⟨k, hk k le_rfl⟩
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun k ↦
      measurableSet_le measurable_const (TauCeti.Probability.measurable_arrival hE k)
  let rc : ℝ × Ω → ℕ := fun p ↦ TauCeti.Probability.renewalCountNat E p.1.toNNReal p.2
  have hrc_eq (k : ℕ) :
      rc ⁻¹' {k} =
        ((Prod.snd ⁻¹' G) ∩
            {p : ℝ × Ω | TauCeti.Probability.arrival E k p.2 ≤ p.1.toNNReal ∧
              p.1.toNNReal < TauCeti.Probability.arrival E (k + 1) p.2}) ∪
          (if k = 0 then (Prod.snd ⁻¹' G)ᶜ else ∅) := by
    ext ⟨r, ω⟩
    by_cases hω : ω ∈ G
    · have hω' : Tendsto (fun m ↦ TauCeti.Probability.arrival E m ω) atTop atTop := by
        rw [hG_eq] at hω; exact hω
      simp [rc, hω, TauCeti.Probability.renewalCountNat_eq_iff hω']
    · have hω' : ¬ Tendsto (fun m ↦ TauCeti.Probability.arrival E m ω) atTop atTop := by
        simpa [hG_eq] using hω
      by_cases hk : k = 0
      · subst hk; simp [rc, hω, TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hω']
      · simp [rc, hω, hk, ne_comm,
          TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hω']
  have hrc_meas : Measurable rc := by
    intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion s.to_countable fun k _ ↦ ?_
    rw [hrc_eq k]
    have hG_snd : MeasurableSet ((Prod.snd : ℝ × Ω → Ω) ⁻¹' G) := measurable_snd hG_meas
    have hA_le : MeasurableSet {p : ℝ × Ω | TauCeti.Probability.arrival E k p.2 ≤ p.1.toNNReal} :=
      measurableSet_le ((TauCeti.Probability.measurable_arrival hE k).comp measurable_snd)
        (measurable_real_toNNReal.comp measurable_fst)
    have hA_lt : MeasurableSet
        {p : ℝ × Ω | p.1.toNNReal < TauCeti.Probability.arrival E (k + 1) p.2} :=
      measurableSet_lt (measurable_real_toNNReal.comp measurable_fst)
        ((TauCeti.Probability.measurable_arrival hE (k + 1)).comp measurable_snd)
    refine (hG_snd.inter (hA_le.inter hA_lt)).union ?_
    split_ifs <;> [exact hG_snd.compl; exact MeasurableSet.empty]
  have hb_prod_meas : Measurable (fun p : ℝ × Ω ↦ b (rc p) p.2) := by
    intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion s.to_countable fun c _ ↦ ?_
    have hpre : (fun p : ℝ × Ω ↦ b (rc p) p.2) ⁻¹' {c} =
        ⋃ k : ℕ, (rc ⁻¹' {k}) ∩ (Prod.snd ⁻¹' (b k ⁻¹' {c})) := by ext p; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (hrc_meas (measurableSet_singleton k)).inter
      (measurable_snd ((hb k) (measurableSet_singleton c)))
  have hm_prod : Measurable (fun p : ℝ × Ω ↦ if b (rc p) p.2 then (-1 : ℝ) else 1) :=
    Measurable.ite (hb_prod_meas (measurableSet_singleton true)) measurable_const measurable_const
  have hm_int : Measurable (fun ω ↦ ∫ r in (0 : ℝ)..t,
      if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1) := by
    by_cases ht : 0 ≤ t
    · simp_rw [intervalIntegral.integral_of_le ht]
      exact (hm_prod.stronglyMeasurable.integral_prod_left').measurable
    · simp_rw [intervalIntegral.integral_of_ge (le_of_not_ge ht)]
      exact (hm_prod.stronglyMeasurable.integral_prod_left').measurable.neg
  change Measurable fun ω ↦ (n : ℝ) * ∫ r in (0 : ℝ)..t,
    if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1
  exact measurable_const.mul hm_int

private lemma integral_piecewiseSign_arrival_step {Ω : Type*} (b : ℕ → Ω → Bool)
    (E : ℕ → Ω → ℝ≥0) {ω : Ω}
    (hω : Tendsto (fun k ↦ TauCeti.Probability.arrival E k ω) atTop atTop) (k : ℕ) :
    ∫ r in (TauCeti.Probability.arrival E k ω : ℝ)..(TauCeti.Probability.arrival E (k + 1) ω : ℝ),
      (if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1) =
      (if b k ω then (-1 : ℝ) else 1) * (E k ω : ℝ) := by
  have harr_succ : (TauCeti.Probability.arrival E (k + 1) ω : ℝ) =
      (TauCeti.Probability.arrival E k ω : ℝ) + (E k ω : ℝ) := by
    rw [TauCeti.Probability.arrival_succ, NNReal.coe_add]
  have hle : (TauCeti.Probability.arrival E k ω : ℝ) ≤
      (TauCeti.Probability.arrival E (k + 1) ω : ℝ) := by
    rw [harr_succ]; exact le_add_of_nonneg_right (E k ω).coe_nonneg
  have hae_ne : ∀ᵐ r ∂volume, r ≠ (TauCeti.Probability.arrival E (k + 1) ω : ℝ) := by
    rw [ae_iff]; simp
  have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc (TauCeti.Probability.arrival E k ω : ℝ)
        (TauCeti.Probability.arrival E (k + 1) ω : ℝ) →
      (if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1) =
        (if b k ω then (-1 : ℝ) else 1) := by
    filter_upwards [hae_ne] with r hr_ne hr
    rw [Set.uIoc_of_le hle] at hr
    have hr_nn_ge : TauCeti.Probability.arrival E k ω ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe,
        Real.coe_toNNReal _ ((TauCeti.Probability.arrival E k ω).coe_nonneg.trans hr.1.le)]
      exact hr.1.le
    have hr_nn_lt : r.toNNReal < TauCeti.Probability.arrival E (k + 1) ω := by
      rw [← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ ((TauCeti.Probability.arrival E k ω).coe_nonneg.trans hr.1.le)]
      exact lt_of_le_of_ne hr.2 hr_ne
    rw [(TauCeti.Probability.renewalCountNat_eq_iff hω).mpr ⟨hr_nn_ge, hr_nn_lt⟩]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    harr_succ, add_sub_cancel_left, mul_comm]

/-- Explicit value of `piecewiseTransport` at the `m`-th arrival time on nonexplosive paths. -/
theorem piecewiseTransport_arrival {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    {ω : Ω} (hω : Tendsto (fun k ↦ TauCeti.Probability.arrival E k ω) atTop atTop) (m : ℕ) :
    piecewiseTransport n b E (TauCeti.Probability.arrival E m ω : ℝ) ω =
      (n : ℝ) * ∑ j ∈ Finset.range m, (if b j ω then (-1 : ℝ) else 1) * (E j ω : ℝ) := by
  rw [piecewiseTransport_apply]; congr 1
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_piecewiseSign b E ω 0 _) (intervalIntegrable_piecewiseSign b E ω _ _),
      integral_piecewiseSign_arrival_step b E hω k]

/-- Explicit value of `piecewiseTransport` at any nonnegative time `t ≥ 0` on nonexplosive
paths. -/
theorem piecewiseTransport_of_nonneg {Ω : Type*} (n : ℕ) (b : ℕ → Ω → Bool) (E : ℕ → Ω → ℝ≥0)
    {ω : Ω} (hω : Tendsto (fun k ↦ TauCeti.Probability.arrival E k ω) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    piecewiseTransport n b E t ω =
      (n : ℝ) *
        (∑ j ∈ Finset.range (TauCeti.Probability.renewalCountNat E t.toNNReal ω),
            (if b j ω then (-1 : ℝ) else 1) * (E j ω : ℝ) +
          (if b (TauCeti.Probability.renewalCountNat E t.toNNReal ω) ω then (-1 : ℝ) else 1) *
            (t - (TauCeti.Probability.arrival E
              (TauCeti.Probability.renewalCountNat E t.toNNReal ω) ω : ℝ))) := by
  let m := TauCeti.Probability.renewalCountNat E t.toNNReal ω
  obtain ⟨hm_le, hm_lt⟩ := (TauCeti.Probability.renewalCountNat_eq_iff hω).mp rfl
  have hm_le_real : (TauCeti.Probability.arrival E m ω : ℝ) ≤ t := by
    rw [← Real.coe_toNNReal t ht]; exact NNReal.coe_le_coe.mpr hm_le
  have h_eq_arr :
      ∫ r in (0 : ℝ)..(TauCeti.Probability.arrival E m ω : ℝ),
          (if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1) =
        ∑ j ∈ Finset.range m, (if b j ω then (-1 : ℝ) else 1) * (E j ω : ℝ) := by
    simpa [piecewiseTransport_apply] using piecewiseTransport_arrival 1 b E hω m
  have h_eq_tail :
      ∫ r in (TauCeti.Probability.arrival E m ω : ℝ)..t,
          (if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1) =
        (if b m ω then (-1 : ℝ) else 1) * (t - (TauCeti.Probability.arrival E m ω : ℝ)) := by
    have hcon : Set.EqOn
        (fun r : ℝ ↦
          if b (TauCeti.Probability.renewalCountNat E r.toNNReal ω) ω then (-1 : ℝ) else 1)
        (fun _ ↦ if b m ω then (-1 : ℝ) else 1)
        (Set.uIcc (TauCeti.Probability.arrival E m ω : ℝ) t) := by
      intro r hr; rw [Set.uIcc_of_le hm_le_real] at hr
      have hr0 : 0 ≤ r := (TauCeti.Probability.arrival E m ω).coe_nonneg.trans hr.1
      have hr_ge : TauCeti.Probability.arrival E m ω ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
      have hr_lt : r.toNNReal < TauCeti.Probability.arrival E (m + 1) ω :=
        lt_of_le_of_lt (Real.toNNReal_mono hr.2) hm_lt
      dsimp only; rw [(TauCeti.Probability.renewalCountNat_eq_iff hω).mpr ⟨hr_ge, hr_lt⟩]
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  rw [piecewiseTransport_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_piecewiseSign b E ω 0 _)
    (intervalIntegrable_piecewiseSign b E ω _ t), h_eq_arr, h_eq_tail]

/-! ### 4. Poisson thinning and `HasUniformTransportLaw` -/

/-- `HasUniformTransportLawOnHalfLine` is invariant under equality in process law on `ℝ≥0`. -/
theorem HasUniformTransportLawOnHalfLine.of_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {n : ℕ}
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : HasUniformTransportLawOnHalfLine P' n Y)
    (hXY : IdentDistrib (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω' (t : ℝ≥0) ↦ Y t ω') P P') :
    HasUniformTransportLawOnHalfLine P n X :=
  hasUniformTransportLawOnHalfLine_iff.mpr (hXY.trans hY.identDistrib)

/-- `HasUniformTransportLawOnHalfLine` is invariant under almost-everywhere path equality. -/
theorem HasUniformTransportLawOnHalfLine.congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : HasUniformTransportLawOnHalfLine P n X)
    (hXY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω) :
    HasUniformTransportLawOnHalfLine P n Y :=
  hasUniformTransportLawOnHalfLine_iff.mpr
    ((IdentDistrib.of_ae_eq hX.identDistrib.aemeasurable_fst
      (hXY.mono fun _ hω ↦ funext hω)).symm.trans hX.identDistrib)

/-- `HasUniformTransportLaw` is invariant under equality in process law on `[0, 1]`. -/
theorem HasUniformTransportLaw.of_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {n : ℕ}
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : HasUniformTransportLaw P' n Y)
    (hXY : IdentDistrib (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ X t.1 ω)
      (fun ω' (t : Set.Icc (0 : ℝ≥0) 1) ↦ Y t.1 ω') P P') :
    HasUniformTransportLaw P n X :=
  hasUniformTransportLaw_iff.mpr (hXY.trans hY.identDistrib)

/-- `HasUniformTransportLaw` is invariant under almost-everywhere path equality on `[0, 1]`. -/
theorem HasUniformTransportLaw.congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : HasUniformTransportLaw P n X)
    (hXY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → X t ω = Y t ω) :
    HasUniformTransportLaw P n Y :=
  hasUniformTransportLaw_iff.mpr
    ((IdentDistrib.of_ae_eq hX.identDistrib.aemeasurable_fst
      (hXY.mono fun _ hω ↦ funext fun t ↦ hω t.1 t.2.2)).symm.trans hX.identDistrib)

private lemma integrable_canonUniformTransport (n : ℕ) (t : ℝ≥0) :
    Integrable (canonUniformTransport n t) canonTransportMeasure := by
  have : IsProbabilityMeasure canonTransportMeasure := isProbabilityMeasure_canonTransportMeasure
  refine Integrable.of_bound (measurable_canonUniformTransport n t).aestronglyMeasurable
    ((n : ℝ) * (t : ℝ)) (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, canonUniformTransport_def, uniformTransportProcess_apply, abs_mul, abs_mul,
    Nat.abs_cast, abs_neg_one_pow, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have h1 : ∀ r ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      ‖(-1 : ℝ) ^ stdPoissonProcess ((n : ℝ) ^ 2 * r).toNNReal q.2‖ ≤ (1 : ℝ) := fun r _ ↦ by
    rw [Real.norm_eq_abs, abs_neg_one_pow]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg, one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const h1

private lemma integral_canonUniformTransport_eq_zero (n : ℕ) (t : ℝ≥0) :
    ∫ q, canonUniformTransport n t q ∂canonTransportMeasure = 0 := by
  let p0 : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp0 : unitInterval.toNNReal p0 = (1 / 2 : ℝ≥0) := by ext; simp [p0]
  have hσp0 : unitInterval.toNNReal (σ p0) = (1 / 2 : ℝ≥0) := by
    ext; simp [p0, unitInterval.coe_symm_eq]; norm_num
  let flipA : ℕ → ℕ := fun a ↦ 1 - a
  let flip : ℕ × (ℕ → ℝ) → ℕ × (ℕ → ℝ) := Prod.map flipA id
  have hber : bernoulliMeasure (0 : ℕ) 1 p0 = (bernoulliMeasure (0 : ℕ) 1 p0).map flipA := by
    rw [map_bernoulliMeasure]
    change bernoulliMeasure 0 1 p0 = bernoulliMeasure 1 0 p0
    simp only [bernoulliMeasure_def, hp0, hσp0, add_comm]
  have hmp_flip : MeasurePreserving flip canonTransportMeasure canonTransportMeasure := by
    rw [canonTransportMeasure_def]
    exact (⟨measurable_from_top, hber.symm⟩ : MeasurePreserving flipA _ _).prod
      (MeasurePreserving.id stdExpSpace)
  have hae_neg : ∀ᵐ q ∂canonTransportMeasure,
      canonUniformTransport n t (flip q) = -canonUniformTransport n t q := by
    have hm01 : MeasurableSet ({0, 1} : Set ℕ) := (measurableSet_singleton 1).insert 0
    have h01 : bernoulliMeasure (0 : ℕ) 1 p0 ({0, 1} : Set ℕ)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub hm01, bernoulliMeasure_apply_of_mem_of_mem _ hm01
        (by simp) (by simp), tsub_self]
    have hmp_fst : MeasurePreserving Prod.fst canonTransportMeasure
        (bernoulliMeasure (0 : ℕ) 1 p0) := by
      rw [canonTransportMeasure_def]; exact MeasureTheory.measurePreserving_fst
    have hfst : canonTransportMeasure {q : ℕ × (ℕ → ℝ) | q.1 = 0 ∨ q.1 = 1}ᶜ = 0 := by
      have hpre : ({q : ℕ × (ℕ → ℝ) | q.1 = 0 ∨ q.1 = 1}ᶜ) =
          Prod.fst ⁻¹' ({0, 1} : Set ℕ)ᶜ := by ext q; simp
      rw [hpre, hmp_fst.measure_preimage hm01.compl.nullMeasurableSet]
      exact h01
    filter_upwards [ae_iff.mpr hfst] with q hq
    have hq_pow : (-1 : ℝ) ^ (flip q).1 = -((-1 : ℝ) ^ q.1) := by
      rcases hq with h0 | h1 <;> [simp [flip, flipA, h0]; simp [flip, flipA, h1]]
    have hq_snd : (flip q).2 = q.2 := rfl
    simp only [canonUniformTransport_def, uniformTransportProcess_apply, hq_pow, hq_snd]
    ring
  have hint_sym : ∫ q, canonUniformTransport n t q ∂canonTransportMeasure =
      -∫ q, canonUniformTransport n t q ∂canonTransportMeasure := by
    calc ∫ q, canonUniformTransport n t q ∂canonTransportMeasure
        = ∫ y, canonUniformTransport n t y ∂(canonTransportMeasure.map flip) := by
          rw [hmp_flip.map_eq]
      _ = ∫ q, canonUniformTransport n t (flip q) ∂canonTransportMeasure :=
          integral_map hmp_flip.measurable.aemeasurable
            (hmp_flip.map_eq.symm ▸ (integrable_canonUniformTransport n t).aestronglyMeasurable)
      _ = ∫ q, -canonUniformTransport n t q ∂canonTransportMeasure := integral_congr_ae hae_neg
      _ = -∫ q, canonUniformTransport n t q ∂canonTransportMeasure := integral_neg _
  linarith

/-- Every process with the uniform transport law on `[0, 1]` has zero mean at all `t ≤ 1`. -/
theorem HasUniformTransportLaw.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : ℝ≥0 → Ω → ℝ}
    (hX : HasUniformTransportLaw P n X) {t : ℝ≥0} (ht : t ≤ 1) : P[X t] = 0 := by
  have hid_t : IdentDistrib (X t) (canonUniformTransport n t) P canonTransportMeasure :=
    hX.identDistrib.comp (measurable_pi_apply (⟨t, bot_le, ht⟩ : Set.Icc (0 : ℝ≥0) 1))
  rw [hid_t.integral_eq]
  exact integral_canonUniformTransport_eq_zero n t

private lemma indepFun_pair_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P ∧ IndepFun Y Z P := by
  have h1 := hXYZ.map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable
  rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable] at h1
  have h_assoc : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) =
      (P.map X).prod ((P.map Y).prod (P.map Z)) := by
    have heq : (fun ω ↦ (X ω, (Y ω, Z ω))) =
        MeasurableEquiv.prodAssoc ∘ fun ω ↦ ((X ω, Y ω), Z ω) := rfl
    rw [heq, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hX.prodMk hY).prodMk hZ),
      h1, Measure.prodAssoc_prod]
  have h_yz : P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).prod (P.map Z) := by
    have heq : (fun ω ↦ (Y ω, Z ω)) = Prod.snd ∘ fun ω ↦ (X ω, (Y ω, Z ω)) := rfl
    have : IsProbabilityMeasure (P.map X) := inferInstance
    rw [heq, ← Measure.map_map measurable_snd (hX.prodMk (hY.prodMk hZ)), h_assoc,
      ← Measure.snd, Measure.snd_prod]
  exact ⟨(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
      (hY.prodMk hZ).aemeasurable).mpr (by rw [h_assoc, h_yz]),
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mpr h_yz⟩

private lemma parity_xor_sum_mod_two (b : ℕ → Bool) (m : ℕ) :
    ((if b 0 then (1 : ℕ) else 0) +
        ∑ j ∈ Finset.range m, if xor (b j) (b (j + 1)) then (1 : ℕ) else 0) % 2 =
      if b m then 1 else 0 := by
  induction m with
  | zero => cases b 0 <;> simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, Nat.add_mod, ih]
    cases b k <;> cases b (k + 1) <;> decide

private lemma neg_one_pow_xor_sum (b : ℕ → Bool) (m : ℕ) :
    (-1 : ℝ) ^ (if b 0 then (1 : ℕ) else 0) *
        (-1 : ℝ) ^ (∑ j ∈ Finset.range m, if xor (b j) (b (j + 1)) then (1 : ℕ) else 0) =
      if b m then (-1 : ℝ) else 1 := by
  rw [← pow_add, ← Nat.div_add_mod ((if b 0 then 1 else 0) +
      ∑ j ∈ Finset.range m, if xor (b j) (b (j + 1)) then 1 else 0) 2,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul, parity_xor_sum_mod_two]
  cases b m <;> simp

private lemma ennreal_tsum_fintype_prod {r : ℕ} (f : Fin r → ℕ → ℝ≥0∞) :
    ∑' m : Fin r → ℕ, (∏ i : Fin r, f i (m i)) = ∏ i : Fin r, ∑' k : ℕ, f i k := by
  induction r with
  | zero => rw [Fin.prod_univ_zero, tsum_fintype]; simp
  | succ r ih =>
    let e : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) :=
      { toFun m := (m 0, fun i ↦ m i.succ)
        invFun p := Fin.cons p.1 p.2
        left_inv m := by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
        right_inv p := by ext <;> rfl }
    rw [← e.symm.tsum_eq]
    have hprod : (fun p : ℕ × (Fin r → ℕ) ↦ ∏ i : Fin (r + 1), f i (e.symm p i)) =
        fun p : ℕ × (Fin r → ℕ) ↦ f 0 p.1 * ∏ i : Fin r, f i.succ (p.2 i) := by
      ext p; rw [Fin.prod_univ_succ]; rfl
    rw [hprod, tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih (fun i ↦ f i.succ), ENNReal.tsum_mul_right,
      Fin.prod_univ_succ]

private lemma poisson_thinning_tsum (δ : ℝ≥0) (q : ℕ) :
    ∑' m : ℕ, ((m.choose q : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m * poissonMeasure (2 * δ) {m}) =
      poissonMeasure δ {q} := by
  let g (m : ℕ) : ℝ := (m.choose q : ℝ) * (1 / 2 : ℝ) ^ m *
    (Real.exp (-(2 * (δ : ℝ))) * (2 * (δ : ℝ)) ^ m / (Nat.factorial m : ℝ))
  have hg_nonneg (m : ℕ) : 0 ≤ g m := by positivity
  have hterm (m : ℕ) :
      ((m.choose q : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m * poissonMeasure (2 * δ) {m}) =
        ENNReal.ofReal (g m) := by
    rw [poissonMeasure_singleton, NNReal.coe_mul, NNReal.coe_ofNat,
      show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast (m.choose q),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  have hshift (j : ℕ) :
      g (j + q) = (Real.exp (-(δ : ℝ)) * (δ : ℝ) ^ q / (Nat.factorial q : ℝ)) *
        (Real.exp (-(δ : ℝ)) * ((δ : ℝ) ^ j / (Nat.factorial j : ℝ))) := by
    have hch : ((j + q).choose q : ℝ) / (Nat.factorial (j + q) : ℝ) =
        1 / ((Nat.factorial j : ℝ) * (Nat.factorial q : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q j)
      rw [add_tsub_cancel_right] at hnat
      have hcast : ((j + q).choose q : ℝ) * (Nat.factorial q : ℝ) * (Nat.factorial j : ℝ) =
          (Nat.factorial (j + q) : ℝ) := by exact_mod_cast hnat
      have hq0 : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hj0 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hjq0 : (Nat.factorial (j + q) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + q))
      rw [div_eq_div_iff hjq0 (mul_ne_zero hj0 hq0), one_mul]; linarith
    have hexp : Real.exp (-(2 * (δ : ℝ))) = Real.exp (-(δ : ℝ)) * Real.exp (-(δ : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : (1 / 2 : ℝ) ^ (j + q) * (2 * (δ : ℝ)) ^ (j + q) = (δ : ℝ) ^ j * (δ : ℝ) ^ q := by
      rw [← mul_pow, show (1 / 2 : ℝ) * (2 * (δ : ℝ)) = (δ : ℝ) by ring, pow_add, mul_comm]
    dsimp only [g]
    calc ((j + q).choose q : ℝ) * (1 / 2 : ℝ) ^ (j + q) *
          (Real.exp (-(2 * (δ : ℝ))) * (2 * (δ : ℝ)) ^ (j + q) / (Nat.factorial (j + q) : ℝ))
        = (((j + q).choose q : ℝ) / (Nat.factorial (j + q) : ℝ)) *
            ((1 / 2 : ℝ) ^ (j + q) * (2 * (δ : ℝ)) ^ (j + q)) * Real.exp (-(2 * (δ : ℝ))) := by
          ring
      _ = (1 / ((Nat.factorial j : ℝ) * (Nat.factorial q : ℝ))) * ((δ : ℝ) ^ j * (δ : ℝ) ^ q) *
            (Real.exp (-(δ : ℝ)) * Real.exp (-(δ : ℝ))) := by rw [hch, hpow, hexp]
      _ = (Real.exp (-(δ : ℝ)) * (δ : ℝ) ^ q / (Nat.factorial q : ℝ)) *
            (Real.exp (-(δ : ℝ)) * ((δ : ℝ) ^ j / (Nat.factorial j : ℝ))) := by ring
  have hsum_shift :
      HasSum (fun j ↦ g (j + q))
        (Real.exp (-(δ : ℝ)) * (δ : ℝ) ^ q / (Nat.factorial q : ℝ)) := by
    simp_rw [hshift]
    have h1 : HasSum (fun j ↦ Real.exp (-(δ : ℝ)) * ((δ : ℝ) ^ j / (Nat.factorial j : ℝ))) 1 := by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp (δ : ℝ)).mul_left (Real.exp (-(δ : ℝ)))
      simpa only [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using hexp
    simpa only [mul_one] using h1.mul_left _
  have hsum_full : HasSum g (Real.exp (-(δ : ℝ)) * (δ : ℝ) ^ q / (Nat.factorial q : ℝ)) := by
    have h0 : ∑ i ∈ Finset.range q, g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp [g, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    rw [← add_zero (Real.exp (-(δ : ℝ)) * (δ : ℝ) ^ q / (Nat.factorial q : ℝ)), ← h0,
      ← hasSum_nat_add_iff q]
    exact hsum_shift
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hsum_full.summable, hsum_full.tsum_eq,
    poissonMeasure_singleton]

private def cumCount {r : ℕ} (n₀ : ℕ) (m : Fin r → ℕ) (j : Fin (r + 1)) : ℕ :=
  n₀ + ∑ i : Fin r, if i.1 < j.1 then m i else 0

private lemma cumCount_succ {r : ℕ} (n₀ : ℕ) (m : Fin r → ℕ) (i : Fin r) :
    cumCount n₀ m i.succ = cumCount n₀ m i.castSucc + m i := by
  simp only [cumCount, Fin.val_succ, Fin.val_castSucc, add_assoc]; congr 1
  have hsplit : ∀ x : Fin r, (if x.1 < i.1 + 1 then m x else 0) =
      (if x.1 < i.1 then m x else 0) + (if x = i then m x else 0) := fun x ↦ by
    by_cases hx : x = i
    · subst hx; simp
    · have hv : x.1 ≠ i.1 := fun h ↦ hx (Fin.ext h)
      by_cases hlt : x.1 < i.1 <;> simp [hlt, hx, show x.1 < i.1 + 1 ↔ x.1 < i.1 by omega]
  rw [Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

private lemma cumCount_mono {r : ℕ} (n₀ : ℕ) (m : Fin r → ℕ) : Monotone (cumCount n₀ m) := by
  intro a b hab
  refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) n₀
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hab) h2
  · exact Nat.zero_le _
  · exact le_rfl

private def thinnedCount {Ω : Type*} (d : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range (TauCeti.Probability.renewalCountNat U t ω), if d j ω then 1 else 0

private lemma measurable_thinnedCount {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ≥0}
    (hd : ∀ j, Measurable (d j)) (hU : ∀ j, Measurable (U j)) (t : ℝ≥0) :
    Measurable (thinnedCount d U t) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion s.to_countable fun m _ ↦ ?_
  have hpre : thinnedCount d U t ⁻¹' {m} = ⋃ k : ℕ,
      (TauCeti.Probability.renewalCountNat U t ⁻¹' {k}) ∩
        ((fun ω ↦ ∑ j ∈ Finset.range k, if d j ω then (1 : ℕ) else 0) ⁻¹' {m}) := by
    ext ω; simp [thinnedCount]
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    ((TauCeti.Probability.measurable_renewalCountNat hU t) (measurableSet_singleton k)).inter
      ((Finset.measurable_fun_sum _ fun j _ ↦
        Measurable.ite ((hd j) (measurableSet_singleton true))
          measurable_const measurable_const) (measurableSet_singleton m))

private lemma monotone_thinnedCount {Ω : Type*} (d : ℕ → Ω → Bool) (U : ℕ → Ω → ℝ≥0)
    (ω : Ω) : Monotone (thinnedCount d U · ω) := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (TauCeti.Probability.monotone_renewalCountNat U ω hab))
    (fun _ _ _ ↦ Nat.zero_le _)

private lemma thinnedCount_zero {Ω : Type*} (d : ℕ → Ω → Bool) {U : ℕ → Ω → ℝ≥0}
    (hU_pos : ∀ j ω, 0 < U j ω) (ω : Ω) : thinnedCount d U 0 ω = 0 := by
  have hrc0 : TauCeti.Probability.renewalCountNat U 0 ω = 0 := by
    by_cases hω : Tendsto (fun k ↦ TauCeti.Probability.arrival U k ω) atTop atTop
    · refine (TauCeti.Probability.renewalCountNat_eq_iff hω).mpr ⟨by simp, ?_⟩
      simpa [TauCeti.Probability.arrival_def] using hU_pos 0 ω
    · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto U hω 0
  simp [thinnedCount, hrc0]

private lemma thinnedRenewal_d_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ → Ω → Bool} (hd_meas : ∀ j, Measurable (d j)) (hd_indep : iIndepFun d P)
    (hd_law : ∀ j, HasLaw (d j) fairBoolMeasure P)
    {r : ℕ} (k : Fin r → ℕ) (n₀ : ℕ) (m : Fin r → ℕ) :
    P {ω | ∀ i : Fin r,
        (∑ j ∈ Finset.Ico (cumCount n₀ m i.castSucc) (cumCount n₀ m i.succ),
          if d j ω then (1 : ℕ) else 0) = k i} =
      ∏ i : Fin r, (((m i).choose (k i) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (m i)) := by
  let J (i : Fin r) : Finset ℕ := Finset.Ico (cumCount n₀ m i.castSucc) (cumCount n₀ m i.succ)
  have hJ_card (i : Fin r) : (J i).card = m i := by simp [J, Nat.card_Ico, cumCount_succ]
  have hJ_disj : Pairwise fun i₁ i₂ : Fin r ↦ Disjoint (J i₁) (J i₂) := by
    intro i₁ i₂ hne; rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [J, Finset.mem_Ico] at hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := cumCount_mono n₀ m (Fin.succ_le_castSucc_iff.mpr hlt); omega
    · have hle := cumCount_mono n₀ m (Fin.succ_le_castSucc_iff.mpr hgt); omega
  let cfg : Finset (Fin r → Finset ℕ) :=
    Fintype.piFinset fun i : Fin r ↦ (J i).powersetCard (k i)
  let atom (f : Fin r → Finset ℕ) : Set Ω :=
    ⋂ i : Fin r, ⋂ j ∈ J i, d j ⁻¹' {decide (j ∈ f i)}
  have hD_union : {ω | ∀ i : Fin r,
      (∑ j ∈ J i, if d j ω then (1 : ℕ) else 0) = k i} = ⋃ f ∈ cfg, atom f := by
    ext ω; constructor
    · intro hω
      let fω : Fin r → Finset ℕ := fun i ↦ (J i).filter (fun j ↦ d j ω = true)
      refine Set.mem_iUnion₂.mpr ⟨fω, Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩,
        Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mpr fun j hj ↦ by simp [fω, hj]⟩
      rw [Finset.card_filter]
      exact (Finset.sum_congr rfl fun j _ ↦ by cases d j ω <;> rfl).trans (hω i)
    · intro hω; obtain ⟨f, hf, hmem⟩ := Set.mem_iUnion₂.mp hω; intro i
      have hfi := Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) i)
      have heq_f : ∀ j ∈ J i, d j ω = decide (j ∈ f i) := fun j hj ↦
        (Set.mem_iInter₂.mp (Set.mem_iInter.mp hmem i) j hj : _)
      have hsum_eq : (∑ j ∈ J i, if d j ω then (1 : ℕ) else 0) =
          ∑ j ∈ J i, if j ∈ f i then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [heq_f j hj]; simp only [decide_eq_true_eq]
      rw [hsum_eq, ← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hfi.1, hfi.2]
  have hatom_disj : Set.Pairwise (cfg : Set (Fin r → Finset ℕ))
      (fun f g ↦ Disjoint (atom f) (atom g)) := by
    intro f hf g hg hne; rw [Set.disjoint_left]; intro ω hωf hωg; apply hne; funext i
    have hf_sub := (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) i)).1
    have hg_sub := (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hg) i)).1
    have hpt : ∀ j ∈ J i, decide (j ∈ f i) = decide (j ∈ g i) := fun j hj ↦
      (Set.mem_iInter₂.mp (Set.mem_iInter.mp hωf i) j hj : _).symm.trans
        (Set.mem_iInter₂.mp (Set.mem_iInter.mp hωg i) j hj : _)
    ext j
    exact ⟨fun hj ↦ by simpa [hj] using hpt j (hf_sub hj),
      fun hj ↦ by simpa [hj] using (hpt j (hg_sub hj)).symm⟩
  have hatom_meas (f : Fin r → Finset ℕ) : MeasurableSet (atom f) :=
    MeasurableSet.iInter fun i ↦ MeasurableSet.biInter (J i).countable_toSet fun j _ ↦
      (hd_meas j) (measurableSet_singleton _)
  have hatom_prob (f : Fin r → Finset ℕ) :
      P (atom f) = ∏ i : Fin r, (1 / 2 : ℝ≥0∞) ^ (m i) := by
    let J_all : Finset ℕ := Finset.univ.biUnion J
    let g : ℕ → Set Bool := fun j ↦
      if h : ∃ i : Fin r, j ∈ J i then {decide (j ∈ f h.choose)} else Set.univ
    have hg_eq {i : Fin r} {j : ℕ} (hj : j ∈ J i) : g j = {decide (j ∈ f i)} := by
      have hchoose : ∃ i' : Fin r, j ∈ J i' := ⟨i, hj⟩
      have hi_eq : hchoose.choose = i := by
        by_contra hne; exact Finset.disjoint_left.mp (hJ_disj hne) hchoose.choose_spec hj
      simp only [g, hchoose, ↓reduceDIte, hi_eq]
    have hatom_eq : atom f = ⋂ j ∈ J_all, d j ⁻¹' g j := by
      ext ω
      simp only [atom, J_all, Set.mem_iInter, Set.mem_preimage, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      exact ⟨fun h j ⟨i, hi⟩ ↦ by rw [hg_eq hi]; exact h i j hi,
        fun h i j hj ↦ by have := h j ⟨i, hj⟩; rwa [hg_eq hj] at this⟩
    rw [hatom_eq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hd_indep) J_all
      (fun j _ ↦ MeasurableSet.of_discrete),
      Finset.prod_biUnion (fun i₁ _ i₂ _ hne ↦ hJ_disj hne)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hconst : ∀ j ∈ J i, P (d j ⁻¹' g j) = (1 / 2 : ℝ≥0∞) := fun j hj ↦ by
      rw [hg_eq hj, ← Measure.map_apply (hd_meas j) (measurableSet_singleton _),
        (hd_law j).map_eq, fairBoolMeasure_singleton]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hJ_card i]
  rw [hD_union, measure_biUnion_finset hatom_disj (fun f _ ↦ hatom_meas f)]
  have hcard_cfg : (cfg.card : ℝ≥0∞) = ∏ i : Fin r, ((m i).choose (k i) : ℝ≥0∞) := by
    have hnat : cfg.card = ∏ i : Fin r, (m i).choose (k i) := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Finset.card_powersetCard, hJ_card i]
    exact_mod_cast hnat
  calc ∑ f ∈ cfg, P (atom f)
      = ∑ _f ∈ cfg, ∏ i : Fin r, (1 / 2 : ℝ≥0∞) ^ (m i) :=
        Finset.sum_congr rfl fun f _ ↦ hatom_prob f
    _ = (cfg.card : ℝ≥0∞) * ∏ i : Fin r, (1 / 2 : ℝ≥0∞) ^ (m i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∏ i : Fin r, (((m i).choose (k i) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (m i)) := by
        rw [hcard_cfg, ← Finset.prod_mul_distrib]

private lemma thinnedRenewal_u_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ≥0} (hU_meas : ∀ j, Measurable (U j)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ j, HasLaw (fun ω ↦ (U j ω : ℝ)) (expMeasure 2) P)
    {q : ℕ} (t : Fin (q + 1) → ℝ≥0) (ht : Monotone t) (a₀ : ℕ) (v : Fin q → ℕ) :
    P {ω | TauCeti.Probability.renewalCountNat U (t 0) ω = a₀ ∧
        ∀ i : Fin q, TauCeti.Probability.renewalCountNat U (t i.succ) ω -
          TauCeti.Probability.renewalCountNat U (t i.castSucc) ω = v i} =
      poissonMeasure (2 * t 0) {a₀} *
        ∏ i : Fin q, poissonMeasure (2 * (t i.succ - t i.castSucc)) {v i} := by
  have hU_law' : ∀ j, HasLaw (fun ω ↦ (U j ω : ℝ)) (expMeasure ((2 : ℝ≥0) : ℝ)) P := by
    simpa only [NNReal.coe_ofNat] using hU_law
  induction q generalizing a₀ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hev : {ω | TauCeti.Probability.renewalCountNat U (t 0) ω = a₀ ∧
        ∀ i : Fin 0, TauCeti.Probability.renewalCountNat U (t i.succ) ω -
          TauCeti.Probability.renewalCountNat U (t i.castSucc) ω = v i} =
        {ω | TauCeti.Probability.renewalCountNat U (t 0) ω = a₀} := by ext ω; simp
    rw [hev]
    exact (TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure (r := (2 : ℝ≥0))
      hU_indep hU_law' (t 0)).measure_eq (measurableSet_singleton a₀)
  | succ q ih =>
    let u₀ : ℝ≥0 := t (Fin.last q).castSucc
    let δ : ℝ≥0 := t (Fin.last (q + 1)) - u₀
    have hu₀_add : u₀ + δ = t (Fin.last (q + 1)) := add_tsub_cancel_of_le (ht (Fin.le_last _))
    have hfut := TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      (r := (2 : ℝ≥0)) hU_meas hU_indep hU_law' u₀
    let pre_ev : Set Ω := {ω | TauCeti.Probability.renewalCountNat U (t 0) ω = a₀ ∧
      ∀ i : Fin q, TauCeti.Probability.renewalCountNat U (t i.castSucc.succ) ω -
        TauCeti.Probability.renewalCountNat U (t i.castSucc.castSucc) ω = v i.castSucc}
    let fut_ev : Set Ω := {ω | TauCeti.Probability.renewalCountNat U (u₀ + δ) ω -
      TauCeti.Probability.renewalCountNat U u₀ ω = v (Fin.last q)}
    have hinter : {ω | TauCeti.Probability.renewalCountNat U (t 0) ω = a₀ ∧
        ∀ i : Fin (q + 1), TauCeti.Probability.renewalCountNat U (t i.succ) ω -
          TauCeti.Probability.renewalCountNat U (t i.castSucc) ω = v i} =
        fut_ev ∩ pre_ev := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, fut_ev, pre_ev, hu₀_add]
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h1 (Fin.last q), h0, fun i ↦ h1 i.castSucc⟩
      · rintro ⟨hlast, h0, hpre⟩; refine ⟨h0, fun i ↦ ?_⟩
        by_cases hi : i = Fin.last q
        · subst hi; exact hlast
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; exact hpre j
    let S_fut : Set (ℝ≥0 → ℕ) := {f | f δ = v (Fin.last q)}
    have hS_fut : MeasurableSet S_fut := (measurable_pi_apply δ) (measurableSet_singleton _)
    let t0_mem : Set.Iic u₀ := ⟨t 0, ht (Fin.zero_le _)⟩
    let t_succ_mem (i : Fin q) : Set.Iic u₀ :=
      ⟨t i.castSucc.succ, ht (Fin.succ_le_castSucc_iff.mpr (Fin.castSucc_lt_last i))⟩
    let t_cast_mem (i : Fin q) : Set.Iic u₀ :=
      ⟨t i.castSucc.castSucc, ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.castSucc))⟩
    let S_pre : Set (Set.Iic u₀ → ℕ) :=
      {g | g t0_mem = a₀ ∧ ∀ i : Fin q, g (t_succ_mem i) - g (t_cast_mem i) = v i.castSucc}
    have hS_pre : MeasurableSet S_pre := by
      have heq : S_pre = ((fun g : Set.Iic u₀ → ℕ ↦ g t0_mem) ⁻¹' {a₀}) ∩
          ⋂ i : Fin q, (fun g : Set.Iic u₀ → ℕ ↦ g (t_succ_mem i) - g (t_cast_mem i)) ⁻¹'
            {v i.castSucc} := by ext g; simp [S_pre]
      rw [heq]
      exact ((measurable_pi_apply t0_mem) (measurableSet_singleton a₀)).inter
        (MeasurableSet.iInter fun i ↦ ((measurable_pi_apply (t_succ_mem i)).sub
          (measurable_pi_apply (t_cast_mem i))) (measurableSet_singleton (v i.castSucc)))
    have hind_mul : P (fut_ev ∩ pre_ev) = P fut_ev * P pre_ev :=
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hfut) S_fut S_pre hS_fut hS_pre
    have hP_pre := ih (fun i ↦ t i.castSucc) (fun _ _ h ↦ ht h) a₀ (fun i ↦ v i.castSucc)
    have hsc : ∀ i : Fin q, i.succ.castSucc = i.castSucc.succ := fun _ ↦ rfl
    simp only [Fin.castSucc_zero, hsc] at hP_pre
    have hP_fut : P fut_ev = poissonMeasure (2 * δ) {v (Fin.last q)} :=
      (TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure (r := (2 : ℝ≥0))
        hU_meas hU_indep hU_law' u₀ δ).measure_eq (measurableSet_singleton _)
    rw [hinter, hind_mul, hP_fut, hP_pre, mul_comm (poissonMeasure (2 * δ) _), mul_assoc]
    congr 1; rw [Fin.prod_univ_castSucc]; rfl

private lemma thinnedRenewal_fin_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ≥0}
    (hd_meas : ∀ j, Measurable (d j)) (hd_indep : iIndepFun d P)
    (hd_law : ∀ j, HasLaw (d j) fairBoolMeasure P)
    (hU_meas : ∀ j, Measurable (U j)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ j, HasLaw (fun ω ↦ (U j ω : ℝ)) (expMeasure 2) P)
    (hd_U_indep : IndepFun (fun ω j ↦ d j ω) (fun ω j ↦ U j ω) P)
    {r : ℕ} (s : Fin (r + 1) → ℝ≥0) (hs : Monotone s) (k : Fin r → ℕ) :
    P {ω | ∀ i : Fin r,
        thinnedCount d U (s i.succ) ω - thinnedCount d U (s i.castSucc) ω = k i} =
      ∏ i : Fin r, poissonMeasure (s i.succ - s i.castSucc) {k i} := by
  let C := TauCeti.Probability.renewalCountNat U
  let U_ev (n₀ : ℕ) (m : Fin r → ℕ) : Set Ω :=
    {ω | C (s 0) ω = n₀ ∧ ∀ i : Fin r, C (s i.succ) ω - C (s i.castSucc) ω = m i}
  let D_ev (n₀ : ℕ) (m : Fin r → ℕ) : Set Ω :=
    {ω | ∀ i : Fin r, (∑ j ∈ Finset.Ico (cumCount n₀ m i.castSucc) (cumCount n₀ m i.succ),
      if d j ω then (1 : ℕ) else 0) = k i}
  have hU_ev_eq (n₀ : ℕ) (m : Fin r → ℕ) {ω : Ω} (hω : ω ∈ U_ev n₀ m) :
      ∀ j : Fin (r + 1), C (s j) ω = cumCount n₀ m j := by
    rintro ⟨jv, hjv⟩
    induction jv with
    | zero => exact hω.1.trans (by simp [cumCount])
    | succ jv ih =>
      have hjv_lt : jv < r := Nat.lt_of_succ_lt_succ hjv
      let idx : Fin r := ⟨jv, hjv_lt⟩
      have hsub := hω.2 idx
      have hle : C (s idx.castSucc) ω ≤ C (s idx.succ) ω :=
        TauCeti.Probability.monotone_renewalCountNat U ω (hs (Fin.castSucc_le_succ idx))
      have hprev : C (s idx.castSucc) ω = cumCount n₀ m idx.castSucc :=
        ih (Nat.lt_succ_of_lt hjv_lt)
      change C (s idx.succ) ω = cumCount n₀ m idx.succ
      rw [cumCount_succ n₀ m idx, ← hprev]; omega
  have hM_sub_eq (a b : ℝ≥0) (hab : a ≤ b) (ω : Ω) :
      thinnedCount d U b ω - thinnedCount d U a ω =
        ∑ j ∈ Finset.Ico (C a ω) (C b ω), if d j ω then (1 : ℕ) else 0 := by
    have hsum := Finset.sum_range_add_sum_Ico (fun j ↦ if d j ω then (1 : ℕ) else 0)
      (TauCeti.Probability.monotone_renewalCountNat U ω hab)
    change thinnedCount d U a ω +
      ∑ j ∈ Finset.Ico (C a ω) (C b ω), (if d j ω then 1 else 0) = thinnedCount d U b ω at hsum
    omega
  have hE_eq :
      {ω | ∀ i : Fin r, thinnedCount d U (s i.succ) ω - thinnedCount d U (s i.castSucc) ω = k i} =
        ⋃ p : ℕ × (Fin r → ℕ), D_ev p.1 p.2 ∩ U_ev p.1 p.2 := by
    ext ω; constructor
    · intro hω
      refine Set.mem_iUnion.mpr
        ⟨(C (s 0) ω, fun i ↦ C (s i.succ) ω - C (s i.castSucc) ω), ?_, ⟨rfl, fun _ ↦ rfl⟩⟩
      intro i
      have hUω : ω ∈ U_ev (C (s 0) ω) (fun i ↦ C (s i.succ) ω - C (s i.castSucc) ω) :=
        ⟨rfl, fun _ ↦ rfl⟩
      rw [← hU_ev_eq _ _ hUω i.castSucc, ← hU_ev_eq _ _ hUω i.succ,
        ← hM_sub_eq _ _ (hs (Fin.castSucc_le_succ i)) ω]
      exact hω i
    · rintro hω i; obtain ⟨⟨n₀, m⟩, hD, hU⟩ := Set.mem_iUnion.mp hω
      rw [hM_sub_eq _ _ (hs (Fin.castSucc_le_succ i)) ω,
        hU_ev_eq n₀ m hU i.castSucc, hU_ev_eq n₀ m hU i.succ]
      exact hD i
  have hmeas_U (n₀ : ℕ) (m : Fin r → ℕ) : MeasurableSet (U_ev n₀ m) := by
    rw [show U_ev n₀ m = (C (s 0) ⁻¹' {n₀}) ∩
        ⋂ i : Fin r, (fun ω ↦ C (s i.succ) ω - C (s i.castSucc) ω) ⁻¹' {m i} by ext ω; simp [U_ev]]
    exact ((TauCeti.Probability.measurable_renewalCountNat hU_meas (s 0))
      (measurableSet_singleton n₀)).inter (MeasurableSet.iInter fun i ↦
        ((TauCeti.Probability.measurable_renewalCountNat hU_meas (s i.succ)).sub
          (TauCeti.Probability.measurable_renewalCountNat hU_meas (s i.castSucc)))
          (measurableSet_singleton (m i)))
  have hmeas_D (n₀ : ℕ) (m : Fin r → ℕ) : MeasurableSet (D_ev n₀ m) := by
    rw [show D_ev n₀ m = ⋂ i : Fin r,
        (fun ω ↦ ∑ j ∈ Finset.Ico (cumCount n₀ m i.castSucc) (cumCount n₀ m i.succ),
          if d j ω then (1 : ℕ) else 0) ⁻¹' {k i} by ext ω; simp [D_ev]]
    exact MeasurableSet.iInter fun i ↦ (Finset.measurable_fun_sum _ fun j _ ↦
      Measurable.ite ((hd_meas j) (measurableSet_singleton true))
        measurable_const measurable_const) (measurableSet_singleton (k i))
  have hdisj : Pairwise fun p q : ℕ × (Fin r → ℕ) ↦
      Disjoint (D_ev p.1 p.2 ∩ U_ev p.1 p.2) (D_ev q.1 q.2 ∩ U_ev q.1 q.2) := by
    intro p q hpq; rw [Set.disjoint_left]; intro ω hp hq; apply hpq; ext
    · exact hp.2.1.symm.trans hq.2.1
    · simp [← hp.2.2 _, ← hq.2.2 _]
  have hfactor (p : ℕ × (Fin r → ℕ)) :
      P (D_ev p.1 p.2 ∩ U_ev p.1 p.2) = P (D_ev p.1 p.2) * P (U_ev p.1 p.2) := by
    let SD : Set (ℕ → Bool) := {v | ∀ i : Fin r,
      (∑ j ∈ Finset.Ico (cumCount p.1 p.2 i.castSucc) (cumCount p.1 p.2 i.succ),
        if v j then (1 : ℕ) else 0) = k i}
    let C₀ : ℝ≥0 → (ℕ → ℝ≥0) → ℕ :=
      TauCeti.Probability.renewalCountNat (fun j (u : ℕ → ℝ≥0) ↦ u j)
    let SU : Set (ℕ → ℝ≥0) :=
      {u | C₀ (s 0) u = p.1 ∧ ∀ i : Fin r, C₀ (s i.succ) u - C₀ (s i.castSucc) u = p.2 i}
    have hSD : MeasurableSet SD := by
      rw [show SD = ⋂ i : Fin r, (fun v : ℕ → Bool ↦
          ∑ j ∈ Finset.Ico (cumCount p.1 p.2 i.castSucc) (cumCount p.1 p.2 i.succ),
            if v j then (1 : ℕ) else 0) ⁻¹' {k i} by ext v; simp [SD]]
      exact MeasurableSet.iInter fun i ↦ (Finset.measurable_fun_sum _ fun j _ ↦
        Measurable.ite ((measurable_pi_apply j) (measurableSet_singleton true))
          measurable_const measurable_const) (measurableSet_singleton (k i))
    have hSU : MeasurableSet SU := by
      have hm₀ (t : ℝ≥0) : Measurable (C₀ t) :=
        TauCeti.Probability.measurable_renewalCountNat (fun j ↦ measurable_pi_apply j) t
      rw [show SU = (C₀ (s 0) ⁻¹' {p.1}) ∩
          ⋂ i : Fin r, (fun u ↦ C₀ (s i.succ) u - C₀ (s i.castSucc) u) ⁻¹' {p.2 i} by
        ext u; simp [SU]]
      exact (hm₀ (s 0) (measurableSet_singleton p.1)).inter
        (MeasurableSet.iInter fun i ↦ ((hm₀ (s i.succ)).sub (hm₀ (s i.castSucc)))
          (measurableSet_singleton (p.2 i)))
    have hU_pre : U_ev p.1 p.2 = (fun ω j ↦ U j ω) ⁻¹' SU := by
      have hrc (t : ℝ≥0) (ω : Ω) : C t ω = C₀ t (fun j ↦ U j ω) :=
        TauCeti.Probability.renewalCountNat_comp
          (fun j (u : ℕ → ℝ≥0) ↦ u j) (fun ω j ↦ U j ω) t ω
      ext ω; simp [U_ev, SU, hrc]
    rw [show D_ev p.1 p.2 = (fun ω j ↦ d j ω) ⁻¹' SD from rfl, hU_pre]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hd_U_indep) SD SU hSD hSU
  rw [hE_eq, measure_iUnion hdisj (fun p ↦ (hmeas_D p.1 p.2).inter (hmeas_U p.1 p.2))]
  simp_rw [hfactor]; dsimp only [D_ev, U_ev, C]
  simp_rw [thinnedRenewal_d_prob hd_meas hd_indep hd_law k,
    thinnedRenewal_u_prob hU_meas hU_indep hU_law s hs]
  rw [tsum_prod']
  have hsum_n0 : ∑' n₀ : ℕ, poissonMeasure (2 * s 0) {n₀} = 1 := by
    rw [← measure_iUnion (fun i j hij ↦ by simp [hij]) (fun i ↦ measurableSet_singleton i),
      show (⋃ n₀ : ℕ, ({n₀} : Set ℕ)) = Set.univ by ext x; simp, measure_univ]
  calc ∑' n₀ : ℕ, ∑' m : Fin r → ℕ,
        (∏ i : Fin r, (((m i).choose (k i) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (m i))) *
          (poissonMeasure (2 * s 0) {n₀} *
            ∏ i : Fin r, poissonMeasure (2 * (s i.succ - s i.castSucc)) {m i})
      = ∑' n₀ : ℕ, poissonMeasure (2 * s 0) {n₀} *
          ∑' m : Fin r → ℕ, ∏ i : Fin r,
            (((m i).choose (k i) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (m i) *
              poissonMeasure (2 * (s i.succ - s i.castSucc)) {m i}) := by
        refine tsum_congr fun n₀ ↦ ?_; rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [← mul_assoc, mul_comm _ (poissonMeasure (2 * s 0) {n₀}), mul_assoc,
          ← Finset.prod_mul_distrib]
    _ = (∑' n₀ : ℕ, poissonMeasure (2 * s 0) {n₀}) *
          ∑' m : Fin r → ℕ, ∏ i : Fin r,
            (((m i).choose (k i) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (m i) *
              poissonMeasure (2 * (s i.succ - s i.castSucc)) {m i}) := ENNReal.tsum_mul_right
    _ = ∏ i : Fin r, ∑' m : ℕ, ((m.choose (k i) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m *
          poissonMeasure (2 * (s i.succ - s i.castSucc)) {m}) := by
        rw [hsum_n0, one_mul, ennreal_tsum_fintype_prod
          (fun i (q : ℕ) ↦ (q.choose (k i) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ q *
            poissonMeasure (2 * (s i.succ - s i.castSucc)) {q})]
    _ = ∏ i : Fin r, poissonMeasure (s i.succ - s i.castSucc) {k i} :=
        Finset.prod_congr rfl fun i _ ↦ poisson_thinning_tsum _ (k i)

private lemma isUnitPoissonProcess_thinnedRenewal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ≥0}
    (hU_pos : ∀ j ω, 0 < U j ω) (hd_meas : ∀ j, Measurable (d j)) (hd_indep : iIndepFun d P)
    (hd_law : ∀ j, HasLaw (d j) fairBoolMeasure P)
    (hU_meas : ∀ j, Measurable (U j)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ j, HasLaw (fun ω ↦ (U j ω : ℝ)) (expMeasure 2) P)
    (hd_U_indep : IndepFun (fun ω j ↦ d j ω) (fun ω j ↦ U j ω) P) :
    IsUnitPoissonProcess P (fun t ω ↦ (thinnedCount d U t.toNNReal ω : ℝ)) := by
  let M : ℝ≥0 → Ω → ℕ := thinnedCount d U
  let N : ℝ → Ω → ℝ := fun t ω ↦ (M t.toNNReal ω : ℝ)
  have hM_meas (t : ℝ≥0) : Measurable (M t) := measurable_thinnedCount hd_meas hU_meas t
  have hM_mono (ω : Ω) : Monotone (M · ω) := monotone_thinnedCount d U ω
  have hM_zero (ω : Ω) : M 0 ω = 0 := thinnedCount_zero d hU_pos ω
  have hM_fin_law : ∀ {r : ℕ} (s : Fin (r + 1) → ℝ≥0), Monotone s → ∀ k : Fin r → ℕ,
      P {ω | ∀ i : Fin r, M (s i.succ) ω - M (s i.castSucc) ω = k i} =
        ∏ i : Fin r, poissonMeasure (s i.succ - s i.castSucc) {k i} :=
    fun s hs k ↦
      thinnedRenewal_fin_law hd_meas hd_indep hd_law hU_meas hU_indep hU_law hd_U_indep s hs k
  have hM_sub_law {a b : ℝ≥0} (hab : a ≤ b) :
      HasLaw (fun ω ↦ M b ω - M a ω) (poissonMeasure (b - a)) P := by
    have hm_sub : Measurable (fun ω ↦ M b ω - M a ω) := (hM_meas b).sub (hM_meas a)
    refine ⟨hm_sub.aemeasurable, Measure.ext_of_singleton fun q ↦ ?_⟩
    rw [Measure.map_apply hm_sub (measurableSet_singleton q)]
    have hs : Monotone (![a, b] : Fin 2 → ℝ≥0) :=
      Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exact hab
    have hev : (fun ω ↦ M b ω - M a ω) ⁻¹' {q} =
        {ω | ∀ i : Fin 1,
          M (![a, b] i.succ) ω - M (![a, b] i.castSucc) ω = (![q] : Fin 1 → ℕ) i} := by
      ext ω; simp [Fin.forall_fin_one]
    rw [hev, hM_fin_law ![a, b] hs ![q], Fin.prod_univ_one]; rfl
  have hM_law (t : ℝ≥0) : HasLaw (M t) (poissonMeasure t) P := by
    simpa [hM_zero, tsub_zero] using hM_sub_law (bot_le : (0 : ℝ≥0) ≤ t)
  have hM_indep : HasIndepIncrements M P := by
    intro r s hs
    let inc (i : Fin r) (ω : Ω) : ℕ := M (s i.succ) ω - M (s i.castSucc) ω
    have hinc_meas (i : Fin r) : Measurable (inc i) :=
      (hM_meas (s i.succ)).sub (hM_meas (s i.castSucc))
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hinc_meas i).aemeasurable)]
    refine Measure.ext_of_singleton fun k ↦ ?_
    have hL : P.map (fun ω i ↦ inc i ω) {k} =
        P {ω | ∀ i : Fin r, M (s i.succ) ω - M (s i.castSucc) ω = k i} := by
      rw [Measure.map_apply (measurable_pi_iff.mpr hinc_meas) (measurableSet_singleton k)]
      congr 1; ext ω; simp [funext_iff]
    have hR : Measure.pi (fun i ↦ P.map (inc i)) {k} =
        ∏ i : Fin r, poissonMeasure (s i.succ - s i.castSucc) {k i} := by
      rw [show ({k} : Set (Fin r → ℕ)) = Set.univ.pi fun i ↦ {k i} by ext v; simp [funext_iff],
        Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [(hM_sub_law (hs (Fin.castSucc_le_succ i))).map_eq]
    rw [hL, hR, hM_fin_law s hs k]
  have hN_zero : ∀ ω, ∀ ⦃t : ℝ⦄, t ≤ 0 → N t ω = 0 := fun ω t ht ↦ by
    simp [N, Real.toNNReal_of_nonpos ht, hM_zero ω]
  have hN_mono : ∀ ω, MonotoneOn (N · ω) (Set.Ici 0) := fun ω _ _ _ _ hst ↦
    Nat.cast_le.mpr (hM_mono ω (Real.toNNReal_mono hst))
  have hN_meas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t) := fun t _ ↦
    measurable_from_top.comp (hM_meas t.toNNReal)
  have hN_law : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasLaw (N t) ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)) P := fun t _ ↦
    ⟨(hN_meas (by positivity : 0 ≤ t)).aemeasurable, by
      change P.map ((Nat.cast : ℕ → ℝ) ∘ M t.toNNReal) = _
      rw [← Measure.map_map measurable_from_top (hM_meas t.toNNReal), (hM_law t.toNNReal).map_eq]⟩
  have hN_cadlag : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ N (t : ℝ) ω) := fun ω ↦ by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hev : ∀ᶠ s in 𝓝[>] t,
          TauCeti.Probability.renewalCountNat U s ω = TauCeti.Probability.renewalCountNat U t ω :=
        (TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE U t ω).filter_mono
          (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
      have hev_N : ∀ᶠ (s : ℝ≥0) in 𝓝[>] t, N (s : ℝ) ω = N (t : ℝ) ω :=
        hev.mono fun s hs ↦ by simp only [N, M, thinnedCount, Real.toNNReal_coe, hs]
      exact tendsto_const_nhds.congr' (hev_N.mono fun _ h ↦ h.symm)
    · have hm : Monotone (fun s : ℝ≥0 ↦ N (s : ℝ) ω) := fun a b hab ↦ by
        simp only [N, Real.toNNReal_coe]; exact Nat.cast_le.mpr (hM_mono ω hab)
      exact ⟨_, hm.tendsto_nhdsLT t⟩
  have hN_indep : HasIndepIncrements (fun t : ℝ≥0 ↦ N (t : ℝ)) P := by
    intro r t ht
    have hsub_eq : (fun (i : Fin r) ω ↦ N (t i.succ : ℝ) ω - N (t i.castSucc : ℝ) ω) =
        fun (i : Fin r) ω ↦ ((M (t i.succ) ω - M (t i.castSucc) ω : ℕ) : ℝ) := by
      ext i ω; simp only [N, Real.toNNReal_coe]
      exact (Nat.cast_sub (hM_mono ω (ht (Fin.castSucc_le_succ i)))).symm
    rw [hsub_eq]
    exact (hM_indep r t ht).comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ measurable_from_top)
  have hN_map : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Measure.map (fun ω ↦ N t ω - N s ω) P = Measure.map (N (t - s)) P := by
    intro s t hs hst
    have heq : (fun ω ↦ N t ω - N s ω) =
        fun ω ↦ ((M t.toNNReal ω - M s.toNNReal ω : ℕ) : ℝ) := by
      ext ω; exact (Nat.cast_sub (hM_mono ω (Real.toNNReal_mono hst))).symm
    have hts : t.toNNReal - s.toNNReal = (t - s).toNNReal := by
      ext; rw [NNReal.coe_sub (Real.toNNReal_mono hst), Real.coe_toNNReal _ (hs.trans hst),
        Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
    have hm_sub : Measurable (fun ω ↦ M t.toNNReal ω - M s.toNNReal ω) :=
      (hM_meas _).sub (hM_meas _)
    rw [heq]
    change P.map ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ M t.toNNReal ω - M s.toNNReal ω) =
      P.map ((Nat.cast : ℕ → ℝ) ∘ M (t - s).toNNReal)
    rw [← Measure.map_map measurable_from_top hm_sub,
      ← Measure.map_map measurable_from_top (hM_meas _),
      (hM_sub_law (Real.toNNReal_mono hst)).map_eq, (hM_law _).map_eq, hts]
  have hN_tend : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ P {ω | ε < ‖N s ω - N t ω‖}) (𝓝[Set.Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    have hsub_bound (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
        P {ω | ε < ‖N u ω - N v ω‖} ≤ 1 - ENNReal.ofReal (Real.exp (-(v - u))) := by
      have hsub : {ω | ε < ‖N u ω - N v ω‖} ⊆ {ω | M v.toNNReal ω - M u.toNNReal ω ≠ 0} := by
        intro ω hω heq0
        have hle_n : M u.toNNReal ω ≤ M v.toNNReal ω := hM_mono ω (Real.toNNReal_mono huv)
        have h1 : M u.toNNReal ω = M v.toNNReal ω := by omega
        simp only [Set.mem_ofPred_eq, N, h1, sub_self, norm_zero] at hω; exact hε.not_ge hω.le
      have hm0 : MeasurableSet {ω | M v.toNNReal ω - M u.toNNReal ω = 0} :=
        ((hM_meas _).sub (hM_meas _)) (measurableSet_singleton 0)
      have h0 : P {ω | M v.toNNReal ω - M u.toNNReal ω = 0} =
          poissonMeasure (v.toNNReal - u.toNNReal) {0} :=
        (hM_sub_law (Real.toNNReal_mono huv)).measure_eq (measurableSet_singleton 0)
      refine (measure_mono hsub).trans ?_
      rw [show {ω | M v.toNNReal ω - M u.toNNReal ω ≠ 0} =
          {ω | M v.toNNReal ω - M u.toNNReal ω = 0}ᶜ from rfl,
        prob_compl_eq_one_sub hm0, h0, poissonMeasure_singleton, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_sub (Real.toNNReal_mono huv),
        Real.coe_toNNReal _ (hu.trans huv), Real.coe_toNNReal _ hu]
    have hle : ∀ s ∈ Set.Ici (0 : ℝ),
        P {ω | ε < ‖N s ω - N t ω‖} ≤ 1 - ENNReal.ofReal (Real.exp (-|s - t|)) := by
      intro s hs
      rcases le_total s t with hst | hts
      · simpa [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hsub_bound s t hs hst
      · simpa [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hts)] using hsub_bound t s ht hts
    have hlim : Tendsto (fun s : ℝ ↦ (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-|s - t|)))
        (𝓝[Set.Ici 0] t) (𝓝 0) := by
      have h0 : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-|t - t|)) = 0 := by simp
      rw [← h0]
      refine ENNReal.Tendsto.sub tendsto_const_nhds
        ((ENNReal.continuous_ofReal.continuousAt.comp
          (by fun_prop : Continuous fun s ↦ Real.exp (-|s - t|)).continuousAt).continuousWithinAt)
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) (eventually_mem_nhdsWithin.mono hle)
  rw [isUnitPoissonProcess_iff, isSubordinator_iff, isLevyProcess_iff, isLevyProcessInProb_iff]
  exact ⟨⟨⟨⟨inferInstance, hN_meas, Eventually.of_forall fun ω ↦ hN_zero ω le_rfl,
    hN_indep, hN_map, hN_tend⟩, hN_cadlag, fun ω ↦ hN_zero ω le_rfl⟩, hN_mono⟩,
    hN_zero, hN_law⟩

/-- Poisson thinning: given i.i.d. fair Bernoulli signs `b` independent of i.i.d. `Exp(2 n^2)`
holding times `E` (`0 < n`), constructs an `IsUniformTransportGenerator P A N` on `(Ω, P)`
whose `uniformTransportProcess` equals `piecewiseTransport n b E` a.e. for all `t : ℝ≥0`. -/
theorem exists_uniformTransportGenerator_of_piecewiseTransport
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {b : ℕ → Ω → Bool} {E : ℕ → Ω → ℝ≥0}
    (hb_meas : ∀ j, Measurable (b j)) (hb_indep : iIndepFun b P)
    (hb_law : ∀ j, HasLaw (b j) fairBoolMeasure P)
    (hE_meas : ∀ j, Measurable (E j)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ j, HasLaw (fun ω ↦ (E j ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hbE_indep : IndepFun (fun ω j ↦ b j ω) (fun ω j ↦ E j ω) P) :
    ∃ (A : Ω → ℕ) (N : ℝ → Ω → ℝ),
      IsUniformTransportGenerator P A N ∧ Measurable A ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          piecewiseTransport n b E (t : ℝ) ω =
            uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) (t : ℝ) ω := by
  have : IsProbabilityMeasure P := hb_indep.isProbabilityMeasure
  have hE_law' : ∀ j,
      HasLaw (fun ω ↦ (E j ω : ℝ)) (expMeasure (((2 : ℝ≥0) * (n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) P := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_natCast] using hE_law
  have hae_arr := TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
    (r := (2 : ℝ≥0) * (n : ℝ≥0) ^ 2) hE_indep hE_law'
  let U : ℕ → Ω → ℝ≥0 := fun j ω ↦
    if 0 < (n : ℝ≥0) ^ 2 * E j ω then (n : ℝ≥0) ^ 2 * E j ω else 1
  have hU_pos : ∀ j ω, 0 < U j ω := fun j ω ↦ by
    dsimp only [U]; split_ifs with h <;> [exact h; exact zero_lt_one]
  have hU_meas : ∀ j, Measurable (U j) := fun j ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul (hE_meas j)))
      (measurable_const.mul (hE_meas j)) measurable_const
  have hU_ae (j : ℕ) : U j =ᵐ[P] fun ω ↦ (n : ℝ≥0) ^ 2 * E j ω := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE_law j)] with ω hω
    have hE_pos : 0 < E j ω := by exact_mod_cast hω
    have hn2_pos : 0 < (n : ℝ≥0) ^ 2 := pow_pos (by exact_mod_cast hn) 2
    dsimp only [U]; split_ifs with h
    · rfl
    · exact absurd (mul_pos hn2_pos hE_pos) h
  have hU_indep : iIndepFun U P :=
    hE_indep.comp (fun _ x ↦ if 0 < (n : ℝ≥0) ^ 2 * x then (n : ℝ≥0) ^ 2 * x else 1) fun _ ↦
      Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
        (measurable_const.mul measurable_id) measurable_const
  have hU_law : ∀ j, HasLaw (fun ω ↦ (U j ω : ℝ)) (expMeasure 2) P := fun j ↦ by
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hm_e : Measurable (fun ω ↦ (E j ω : ℝ)) := measurable_coe_nnreal_real.comp (hE_meas j)
    have hmul : HasLaw (fun ω ↦ (n : ℝ) ^ 2 * (E j ω : ℝ)) (expMeasure 2) P := by
      refine ⟨(measurable_const_mul ((n : ℝ) ^ 2)).aemeasurable.comp_measurable hm_e, ?_⟩
      change P.map ((fun x : ℝ ↦ (n : ℝ) ^ 2 * x) ∘ fun ω ↦ (E j ω : ℝ)) = expMeasure 2
      rw [← Measure.map_map (measurable_const_mul ((n : ℝ) ^ 2)) hm_e, (hE_law j).map_eq,
        TauCeti.Probability.expMeasure_map_const_mul hn2_pos, mul_div_cancel_right₀ _ hn2_pos.ne']
    exact hmul.congr ((hU_ae j).mono fun ω hω ↦ by simp [hω])
  let d : ℕ → Ω → Bool := fun j ω ↦ xor (b j ω) (b (j + 1) ω)
  let A : Ω → ℕ := fun ω ↦ if b 0 ω then 1 else 0
  let N : ℝ → Ω → ℝ := fun t ω ↦ (thinnedCount d U t.toNNReal ω : ℝ)
  have hd_meas : ∀ j, Measurable (d j) := fun j ↦
    measurable_xor_comp (hb_meas j) (hb_meas (j + 1))
  have hA_meas : Measurable A :=
    (Measurable.of_discrete (f := fun x : Bool ↦ if x then (1 : ℕ) else 0)).comp (hb_meas 0)
  have hA_law : HasLaw A (bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩) P := by
    let fA : Bool → ℕ := fun x ↦ if x then 1 else 0
    have h0 := (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw fA (fairBoolMeasure.map fA) fairBoolMeasure).comp (hb_law 0)
    rwa [show fairBoolMeasure.map fA =
      bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩ by
      rw [fairBoolMeasure_def, map_bernoulliMeasure]; rfl] at h0
  obtain ⟨hd_indep, hd_law, hb0_d_indep⟩ := indepFun_xor_of_iIndepFun hb_meas hb_indep hb_law
  have hb0_dU_indep : IndepFun (fun ω ↦ (b 0 ω, fun j ↦ d j ω)) (fun ω j ↦ U j ω) P := by
    let Φ : (ℕ → Bool) → Bool × (ℕ → Bool) := fun f ↦ (f 0, fun j ↦ xor (f j) (f (j + 1)))
    let Ψ : (ℕ → ℝ≥0) → (ℕ → ℝ≥0) := fun u j ↦
      if 0 < (n : ℝ≥0) ^ 2 * u j then (n : ℝ≥0) ^ 2 * u j else 1
    have hΦ : Measurable Φ := (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun j ↦
        measurable_xor_comp (measurable_pi_apply j) (measurable_pi_apply (j + 1)))
    have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun j ↦
      Measurable.ite
        (measurableSet_lt measurable_const (measurable_const.mul (measurable_pi_apply j)))
        (measurable_const.mul (measurable_pi_apply j)) measurable_const
    exact hbE_indep.comp hΦ hΨ
  obtain ⟨hb0_dU, hd_U_indep⟩ := indepFun_pair_of_indepFun (hb_meas 0)
    (measurable_pi_iff.mpr hd_meas) (measurable_pi_iff.mpr hU_meas) hb0_d_indep hb0_dU_indep
  have hN_unit : IsUnitPoissonProcess P N :=
    isUnitPoissonProcess_thinnedRenewal hU_pos hd_meas hd_indep hd_law hU_meas hU_indep hU_law
      hd_U_indep
  have hAN_indep : IndepFun A (fun ω (t : ℝ) ↦ N t ω) P := by
    let C₀ : ℝ≥0 → (ℕ → ℝ≥0) → ℕ :=
      TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k)
    let ψ_M : (ℕ → Bool) × (ℕ → ℝ≥0) → ℝ → ℕ := fun p t ↦
      ∑ j ∈ Finset.range (C₀ t.toNNReal p.2), if p.1 j then 1 else 0
    have hψ_M (t : ℝ) : Measurable (fun p : (ℕ → Bool) × (ℕ → ℝ≥0) ↦ ψ_M p t) := by
      intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion s.to_countable fun m _ ↦ ?_
      have hC₀ : Measurable (C₀ t.toNNReal) :=
        TauCeti.Probability.measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) t.toNNReal
      have hpre : (fun p : (ℕ → Bool) × (ℕ → ℝ≥0) ↦ ψ_M p t) ⁻¹' {m} =
          ⋃ k : ℕ, (Prod.snd ⁻¹' (C₀ t.toNNReal ⁻¹' {k})) ∩
            (Prod.fst ⁻¹' {v : ℕ → Bool | (∑ j ∈ Finset.range k, if v j then 1 else 0) = m}) := by
        ext p; simp [ψ_M]
      rw [hpre]
      exact MeasurableSet.iUnion fun k ↦ (measurable_snd (hC₀ (measurableSet_singleton k))).inter
        (measurable_fst ((Finset.measurable_fun_sum _ fun j _ ↦
          Measurable.ite ((measurable_pi_apply j) (measurableSet_singleton true))
            measurable_const measurable_const) (measurableSet_singleton m)))
    let ψ_N : (ℕ → Bool) × (ℕ → ℝ≥0) → (ℝ → ℝ) := fun p t ↦ (ψ_M p t : ℝ)
    have hψ_N : Measurable ψ_N :=
      measurable_pi_iff.mpr fun t ↦ measurable_from_top.comp (hψ_M t)
    have heq_N : (fun ω t ↦ N t ω) = ψ_N ∘ fun ω ↦ (fun j ↦ d j ω, fun j ↦ U j ω) := by
      ext ω t
      have hrc : TauCeti.Probability.renewalCountNat U t.toNNReal ω =
          C₀ t.toNNReal (fun j ↦ U j ω) :=
        TauCeti.Probability.renewalCountNat_comp
          (fun k (u : ℕ → ℝ≥0) ↦ u k) (fun ω j ↦ U j ω) t.toNNReal ω
      simp only [Function.comp_apply, ψ_N, ψ_M, N, thinnedCount, hrc]
    rw [heq_N]
    exact hb0_dU.comp (Measurable.of_discrete : Measurable fun x : Bool ↦ if x then (1 : ℕ) else 0)
      hψ_N
  have hgen : IsUniformTransportGenerator P A N := ⟨inferInstance, hA_law, hN_unit, hAN_indep⟩
  have hae_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      piecewiseTransport n b E (t : ℝ) ω =
        uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) (t : ℝ) ω := by
    filter_upwards [ae_all_iff.mpr hU_ae, hae_arr] with ω hUω harrE t
    have harr_eq (m : ℕ) :
        TauCeti.Probability.arrival U m ω = (n : ℝ≥0) ^ 2 * TauCeti.Probability.arrival E m ω := by
      simp only [TauCeti.Probability.arrival_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hUω j
    have hn2_pos : 0 < (n : ℝ≥0) ^ 2 := pow_pos (by exact_mod_cast hn) 2
    have harrU : Tendsto (fun m ↦ TauCeti.Probability.arrival U m ω) atTop atTop := by
      simp_rw [harr_eq]; exact Tendsto.const_mul_atTop hn2_pos harrE
    have hrc_eq (r : ℝ≥0) :
        TauCeti.Probability.renewalCountNat U ((n : ℝ≥0) ^ 2 * r) ω =
          TauCeti.Probability.renewalCountNat E r ω := by
      obtain ⟨hm_le, hm_lt⟩ := (TauCeti.Probability.renewalCountNat_eq_iff harrE).mp rfl
      refine (TauCeti.Probability.renewalCountNat_eq_iff harrU).mpr ⟨?_, ?_⟩
      · rw [harr_eq]; exact mul_le_mul_of_nonneg_left hm_le hn2_pos.le
      · rw [harr_eq]; exact mul_lt_mul_of_pos_left hm_lt hn2_pos
    rw [piecewiseTransport_apply, uniformTransportProcess_apply, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hr
    have hnn_mul : ((n : ℝ) ^ 2 * r).toNNReal = (n : ℝ≥0) ^ 2 * r.toNNReal := by
      ext; rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hr.1), NNReal.coe_mul, NNReal.coe_pow,
        NNReal.coe_natCast, Real.coe_toNNReal _ hr.1]
    have hfl : ⌊N ((n : ℝ) ^ 2 * r) ω⌋₊ =
        ∑ j ∈ Finset.range (TauCeti.Probability.renewalCountNat E r.toNNReal ω),
          if xor (b j ω) (b (j + 1) ω) then (1 : ℕ) else 0 := by
      simp only [N, Nat.floor_natCast, hnn_mul, thinnedCount, hrc_eq]; rfl
    rw [hfl]
    exact (neg_one_pow_xor_sum (fun j ↦ b j ω)
      (TauCeti.Probability.renewalCountNat E r.toNNReal ω)).symm
  exact ⟨A, N, hgen, hA_meas, hae_eq⟩

/-- The identically zero process has `HasUniformTransportLawOnHalfLine P 0`. -/
theorem hasUniformTransportLawOnHalfLine_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    HasUniformTransportLawOnHalfLine P 0 (fun _ _ ↦ 0) := by
  have : IsProbabilityMeasure canonTransportMeasure := isProbabilityMeasure_canonTransportMeasure
  have hcanon0 : (fun (q : ℕ × (ℕ → ℝ)) (t : ℝ≥0) ↦ canonUniformTransport 0 t q) =
      fun _ _ ↦ (0 : ℝ) := by ext q t; simp [canonUniformTransport_def]
  rw [hasUniformTransportLawOnHalfLine_iff, hcanon0]
  exact ⟨measurable_const.aemeasurable, measurable_const.aemeasurable, by simp⟩

/-- The identically zero process has `HasUniformTransportLaw P 0`. -/
theorem hasUniformTransportLaw_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] : HasUniformTransportLaw P 0 (fun _ _ ↦ 0) :=
  hasUniformTransportLawOnHalfLine_zero.hasUniformTransportLaw

/-- The piecewise transport process `piecewiseTransport n b E` satisfies
`HasUniformTransportLawOnHalfLine P n` for every `n : ℕ` (including `n = 0`). -/
theorem hasUniformTransportLawOnHalfLine_piecewiseTransport
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {b : ℕ → Ω → Bool} {E : ℕ → Ω → ℝ≥0}
    (hb_meas : ∀ j, Measurable (b j)) (hb_indep : iIndepFun b P)
    (hb_law : ∀ j, HasLaw (b j) fairBoolMeasure P)
    (hE_meas : ∀ j, Measurable (E j)) (hE_indep : iIndepFun E P)
    (hE_law : 0 < n → ∀ j, HasLaw (fun ω ↦ (E j ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hbE_indep : IndepFun (fun ω j ↦ b j ω) (fun ω j ↦ E j ω) P) :
    HasUniformTransportLawOnHalfLine P n (fun t ω ↦ piecewiseTransport n b E (t : ℝ) ω) := by
  have : IsProbabilityMeasure P := hb_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun (t : ℝ≥0) (ω : Ω) ↦ piecewiseTransport 0 b E (t : ℝ) ω) = fun _ _ ↦ 0 := by
      ext t ω; exact piecewiseTransport_zero_speed b E (t : ℝ) ω
    rw [hzero]; exact hasUniformTransportLawOnHalfLine_zero
  · obtain ⟨A, N, hgen, _, hae⟩ := exists_uniformTransportGenerator_of_piecewiseTransport hn
      hb_meas hb_indep hb_law hE_meas hE_indep (hE_law hn) hbE_indep
    exact (hgen.hasUniformTransportLawOnHalfLine n).congr_ae (hae.mono fun _ hω t ↦ (hω t).symm)

/-- The piecewise transport process `piecewiseTransport n b E` satisfies
`HasUniformTransportLaw P n` on `[0, 1]` for every `n : ℕ` (including `n = 0`). -/
theorem hasUniformTransportLaw_piecewiseTransport
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {b : ℕ → Ω → Bool} {E : ℕ → Ω → ℝ≥0}
    (hb_meas : ∀ j, Measurable (b j)) (hb_indep : iIndepFun b P)
    (hb_law : ∀ j, HasLaw (b j) fairBoolMeasure P)
    (hE_meas : ∀ j, Measurable (E j)) (hE_indep : iIndepFun E P)
    (hE_law : 0 < n → ∀ j, HasLaw (fun ω ↦ (E j ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hbE_indep : IndepFun (fun ω j ↦ b j ω) (fun ω j ↦ E j ω) P) :
    HasUniformTransportLaw P n (fun t ω ↦ piecewiseTransport n b E (t : ℝ) ω) :=
  (hasUniformTransportLawOnHalfLine_piecewiseTransport
    hb_meas hb_indep hb_law hE_meas hE_indep hE_law hbE_indep).hasUniformTransportLaw

end Papers.arxiv_2610_23347
