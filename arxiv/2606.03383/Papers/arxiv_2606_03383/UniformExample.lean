module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_03383.UniformMoments
public import Papers.arxiv_2606_03383.Convergence
public import Papers.arxiv_2606_03383.Acceleration

/-!
# Convex-Hull Domain Approximation and Quadratic Convergence Rates (Section 5.1 & B.4)

Formalizes the convex-hull domain approximation process $\mathbf{D}^{\mathrm{CH}}$
(`EQ:exampleDomainApproximationProcessConvexHull`, `PRO:convexHullApproximationQuality`),
the quadratic objective $f(x) = (x - x^\star)^2$ with its exact curvature and Lipschitz constants,
and the resulting Section 5.1 convergence-rate corollaries for Kaiser–Sutter
(`arXiv:2606.03383v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped Topology Pointwise ENNReal NNReal RealInnerProductSpace

section ConvexHullEstimator

/-- Convex-hull lower endpoint estimator
$\mathbf{A}_n^{\mathrm{CH}} = \min_{i \in [n]} \mathbf{Y}_i$ (Section 5.1, L2029), totalized at
$n = 0$ by $\mathbf{Y}_0$. -/
def chLower {Ω : Type*} (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => Y 0 ω
  | k + 1, ω =>
      (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty (fun i ↦ Y i.1 ω)

/-- Convex-hull upper endpoint estimator
$\mathbf{B}_n^{\mathrm{CH}} = \max_{i \in [n]} \mathbf{Y}_i$ (Section 5.1, L2029), totalized at
$n = 0$ by $\mathbf{Y}_0$. -/
def chUpper {Ω : Type*} (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => Y 0 ω
  | k + 1, ω =>
      (Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty (fun i ↦ Y i.1 ω)

/-- `chLower ≤ chUpper` unconditionally. -/
theorem chLower_le_chUpper {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    chLower Y n ω ≤ chUpper Y n ω := by
  cases n with
  | zero => exact le_rfl
  | succ k =>
    exact (Finset.inf'_le (f := fun i : Fin (k + 1) ↦ Y i.1 ω) (Finset.mem_univ 0)).trans
      (Finset.le_sup' (f := fun i : Fin (k + 1) ↦ Y i.1 ω) (Finset.mem_univ 0))

/-- Convex-hull domain approximation process
$\mathbf{D}_n^{\mathrm{CH}} = [\mathbf{A}_n^{\mathrm{CH}}, \mathbf{B}_n^{\mathrm{CH}}]$
(`EQ:exampleDomainApproximationProcessConvexHull`, L2032). -/
def chDomainProc {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ConvexBody ℝ :=
  intervalBody (chLower Y n ω) (chUpper Y n ω) (chLower_le_chUpper Y n ω)

/-- For $n = k + 1 \ge 1$, the carrier of `chDomainProc` is the convex hull of the first $k + 1$
samples (`EQ:exampleDomainApproximationProcessConvexHull`, L2032). -/
theorem coe_chDomainProc_eq_convexHull {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (chDomainProc Y (k + 1) ω : Set ℝ) =
      convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ Y i.1 ω)) := by
  rw [chDomainProc, coe_intervalBody, chLower, chUpper]
  exact (convexHull_range_eq_Icc (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ Y i.1 ω)).symm

/-- Measurability of finite infimum `Finset.inf'` of measurable real functions. -/
private lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs fun i ↦ f i ω) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have heq : (fun ω ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) fun i ↦ f i ω) =
        fun ω ↦ min (f a ω) (t.inf' ht fun i ↦ f i ω) := by
      funext ω; exact Finset.inf'_cons (f := fun i ↦ f i ω) ht
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).min (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Measurability of finite supremum `Finset.sup'` of measurable real functions. -/
private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have heq : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) fun i ↦ f i ω) =
        fun ω ↦ max (f a ω) (t.sup' ht fun i ↦ f i ω) := by
      funext ω; exact Finset.sup'_cons (f := fun i ↦ f i ω) ht
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Measurability of `chLower`. -/
theorem measurable_chLower {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (n : ℕ) : Measurable (chLower Y n) := by
  cases n with
  | zero => exact hY 0
  | succ k => exact measurable_finset_inf' Finset.univ_nonempty fun i _ ↦ hY i.1

/-- Measurability of `chUpper`. -/
theorem measurable_chUpper {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (n : ℕ) : Measurable (chUpper Y n) := by
  cases n with
  | zero => exact hY 0
  | succ k => exact measurable_finset_sup' Finset.univ_nonempty fun i _ ↦ hY i.1

/-- Measurability of $\mathbf{D}_n^{\mathrm{CH}}$ into `ConvexBody ℝ` (Section 5.1, L2039). -/
theorem measurable_chDomainProc {Ω : Type*} [MeasurableSpace Ω]
    {mC : MeasurableSpace (ConvexBody ℝ)} (hB : BorelSpace (ConvexBody ℝ))
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (n : ℕ) :
    Measurable (chDomainProc Y n) :=
  measurable_intervalBody hB (measurable_chLower hY n) (measurable_chUpper hY n)
    (chLower_le_chUpper Y n)

/-- `D_CH` satisfies Assumption 6 (`AssumpInnerDomain`) with $\delta = 0$ (Section 5.1, L2095). -/
theorem assumpInnerDomain_chDomainProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P) :
    AssumpInnerDomain P (chDomainProc Y) (intervalBody a b hab.le) 0 := by
  rw [assumpInnerDomain_iff]
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  refine ofReal_one_sub_le_of_compl_le le_rfl ?_
  have hsub : {ω | ∀ k : ℕ, Y k ω ∈ Set.Ioc a b} ⊆
      eventInnerContainment (chDomainProc Y) (intervalBody a b hab.le) := by
    intro ω hω
    refine mem_eventInnerContainment_iff.mpr fun k x hx ↦ ?_
    simp only [chDomainProc, coe_intervalBody, chLower, chUpper, Set.mem_Icc] at hx ⊢
    have hlo : a ≤ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k + 1) ↦ Y i.1 ω) :=
      (Finset.le_inf'_iff _ _).mpr fun i _ ↦ (hω i.1).1.le
    have hhi : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (k + 1) ↦ Y i.1 ω) ≤ b :=
      (Finset.sup'_le_iff _ _).mpr fun i _ ↦ (hω i.1).2
    exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  have hnull : P (eventInnerContainment (chDomainProc Y) (intervalBody a b hab.le))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub)
      (ae_iff.mp (ae_forall_mem_Ioc_of_hasLaw_uniform hlaw))
  simp [hnull]

/-- `D_CH` satisfies Assumption 2 (`AssumpUnifDomainExt`) with $E^{\mathrm{CH}} = D$ and
$\varepsilon = 0$ (Section 5.1, L2041). -/
theorem assumpUnifDomainExt_chDomainProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P) :
    AssumpUnifDomainExt P (chDomainProc Y) (intervalBody a b hab.le)
      (intervalBody a b hab.le) Set.univ 0 := by
  rw [assumpUnifDomainExt_iff, ← eventInnerContainment_eq_eventNPlus]
  exact ⟨⟨le_rfl, zero_le_one⟩, Set.Subset.rfl, Set.subset_univ _,
    (assumpInnerDomain_iff.mp (assumpInnerDomain_chDomainProc hab hlaw)).2⟩

/-- Constant $c^{\mathrm{CH}} = (b - a)\left(\frac{2 \Gamma(1/s)}{s \beta}\right)^s$ ($s = 1 - r$)
from `PRO:convexHullApproximationQuality` (Section 5.1, L2052). -/
def chConst (a b r β : ℝ) : ℝ :=
  (b - a) * (2 * Real.Gamma (1 / (1 - r)) / ((1 - r) * β)) ^ (1 - r)

/-- Unfolding lemma for `chConst`. -/
theorem chConst_def (a b r β : ℝ) :
    chConst a b r β = (b - a) * (2 * Real.Gamma (1 / (1 - r)) / ((1 - r) * β)) ^ (1 - r) := by rfl

/-- Positivity of `chConst`. -/
theorem chConst_pos {a b r β : ℝ} (hab : a < b) (hr : r < 1) (hβ : 0 < β) :
    0 < chConst a b r β := by
  have hs : 0 < 1 - r := by linarith
  have hG : 0 < Real.Gamma (1 / (1 - r)) := Real.Gamma_pos_of_pos (by positivity)
  rw [chConst_def]
  exact mul_pos (sub_pos.mpr hab) (Real.rpow_pos_of_pos (by positivity) _)

/-- Exact factorial simplification of `chConst` for $r = (m - 1)/m$ and $\beta = 10^{-\tau}$
(Section 5.1, L2064–2071). -/
theorem chConst_eq_factorial {a b τ : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    chConst a b (((m : ℝ) - 1) / (m : ℝ)) ((10 : ℝ) ^ (-τ)) =
      (b - a) * (2 * (10 : ℝ) ^ τ * (Nat.factorial m : ℝ)) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 1 - ((m : ℝ) - 1) / (m : ℝ) = 1 / (m : ℝ) := by field_simp; ring
  have hGm : Real.Gamma (m : ℝ) * (m : ℝ) = (Nat.factorial m : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hnat : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hnat, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]; push_cast; ring
  rw [chConst_def, hs, one_div_one_div]
  congr 2
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
  have h10 : (10 : ℝ) ^ τ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) τ).ne'
  field_simp; linarith [hGm]

/-- Elementary exponential bound
$(\mathrm{ofReal}(1 - t/L))^{k+1} \le \mathrm{ofReal}(\exp(-(k+1)t/L))$ for all $t \in \mathbb{R}$
and $L > 0$ (valid both for $t \le L$ and $t > L$). -/
private lemma ofReal_one_sub_div_pow_le_exp {t L : ℝ} (hL : 0 < L) (k : ℕ) :
    (ENNReal.ofReal (1 - t / L)) ^ (k + 1) ≤
      ENNReal.ofReal (Real.exp (-(((k + 1 : ℕ) : ℝ) * t / L))) := by
  rcases le_or_gt t L with hle | hgt
  · have hnn : 0 ≤ 1 - t / L := sub_nonneg.mpr ((div_le_one hL).mpr hle)
    rw [← ENNReal.ofReal_pow hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 - t / L) ^ (k + 1)
        ≤ (Real.exp (-(t / L))) ^ (k + 1) :=
          pow_le_pow_left₀ hnn (by linarith [Real.add_one_le_exp (-(t / L))]) (k + 1)
      _ = Real.exp (-(((k + 1 : ℕ) : ℝ) * t / L)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((one_le_div hL).mpr hgt.le)),
      zero_pow (Nat.succ_ne_zero k)]
    exact bot_le

/-- `PRO:convexHullApproximationQuality` (Section 5.1, L2044–2055; Appendix B.4, L3503–3539):
for i.i.d. $\mathrm{Unif}(a, b)$ samples, the convex-hull domain approximation process satisfies
$\mathbb{P}[d_H(\mathbf{D}_n^{\mathrm{CH}}, D) \le c^{\mathrm{CH}} n^{-r}\ \forall n \ge 1]
\ge 1 - \beta$ for all $r \in [0, 1)$ and $\beta \in (0, 1]$. -/
theorem convexHullApproximationQuality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - β) ≤
      P {ω | ∀ n : ℕ, 1 ≤ n →
        dist (chDomainProc Y n ω) (intervalBody a b hab.le) ≤
          chConst a b r β * (n : ℝ) ^ (-r)} := by
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  set s := 1 - r
  have hs_pos : 0 < s := by linarith [hr.2]
  set c := chConst a b r β
  have hc_pos : 0 < c := chConst_pos hab hr.2 hβ.1
  set C := c / L
  have hC_pos : 0 < C := div_pos hc_pos hL
  set G : Set Ω := {ω | ∀ k : ℕ, Y k ω ∈ Set.Ioc a b}
  have hGc_zero : P Gᶜ = 0 := ae_iff.mp (ae_forall_mem_Ioc_of_hasLaw_uniform hlaw)
  let E : ℕ → Set Ω := fun k ↦
    {ω | c * ((k + 1 : ℕ) : ℝ) ^ (-r) < chLower Y (k + 1) ω - a} ∪
    {ω | c * ((k + 1 : ℕ) : ℝ) ^ (-r) < b - chUpper Y (k + 1) ω}
  have htail : ∀ k : ℕ,
      P (E k) ≤ ENNReal.ofReal (2 * Real.exp (-C * ((k + 1 : ℕ) : ℝ) ^ s)) := fun k ↦ by
    set t := c * ((k + 1 : ℕ) : ℝ) ^ (-r)
    have ht_nn : 0 ≤ t := by positivity
    have hYf_indep : iIndepFun (fun i : Fin (k + 1) ↦ Y i.1) P :=
      hindep.precomp Fin.val_injective
    have hlow_sub : {ω | t < chLower Y (k + 1) ω - a} ⊆
        ⋂ i : Fin (k + 1), (fun ω ↦ Y i.1 ω) ⁻¹' Set.Ici (a + t) := by
      intro ω hω
      have hω' : t < chLower Y (k + 1) ω - a := Set.mem_ofPred_eq.mp hω
      refine Set.mem_iInter.mpr fun i ↦ Set.mem_preimage.mpr ?_
      have hi : chLower Y (k + 1) ω ≤ Y i.1 ω :=
        Finset.inf'_le (f := fun j : Fin (k + 1) ↦ Y j.1 ω) (Finset.mem_univ i)
      exact show a + t ≤ Y i.1 ω by linarith
    have hlow_meas : P (⋂ i : Fin (k + 1), (fun ω ↦ Y i.1 ω) ⁻¹' Set.Ici (a + t)) =
        (ENNReal.ofReal (1 - t / L)) ^ (k + 1) := by
      rw [hYf_indep.meas_iInter (fun i ↦ ⟨Set.Ici (a + t), measurableSet_Ici, rfl⟩)]
      have hfac : ∀ i : Fin (k + 1),
          P ((fun ω ↦ Y i.1 ω) ⁻¹' Set.Ici (a + t)) = ENNReal.ofReal (1 - t / L) := fun i ↦ by
        have hm := (hlaw i.1).measure_eq (p := (· ∈ Set.Ici (a + t))) measurableSet_Ici
        change P ((fun ω ↦ Y i.1 ω) ⁻¹' Set.Ici (a + t)) =
          TauCeti.Probability.uniformMeasure a b (Set.Ici (a + t)) at hm
        rw [hm, TauCeti.Probability.uniformMeasure_Ici hab (by linarith)]
        congr 1; dsimp only [L]; field_simp; ring
      simp [hfac]
    have hhi_sub : {ω | t < b - chUpper Y (k + 1) ω} ⊆
        ⋂ i : Fin (k + 1), (fun ω ↦ Y i.1 ω) ⁻¹' Set.Iio (b - t) := by
      intro ω hω
      have hω' : t < b - chUpper Y (k + 1) ω := Set.mem_ofPred_eq.mp hω
      refine Set.mem_iInter.mpr fun i ↦ Set.mem_preimage.mpr ?_
      have hi : Y i.1 ω ≤ chUpper Y (k + 1) ω :=
        Finset.le_sup' (f := fun j : Fin (k + 1) ↦ Y j.1 ω) (Finset.mem_univ i)
      exact show Y i.1 ω < b - t by linarith
    have hhi_meas : P (⋂ i : Fin (k + 1), (fun ω ↦ Y i.1 ω) ⁻¹' Set.Iio (b - t)) =
        (ENNReal.ofReal (1 - t / L)) ^ (k + 1) := by
      rw [hYf_indep.meas_iInter (fun i ↦ ⟨Set.Iio (b - t), measurableSet_Iio, rfl⟩)]
      have hfac : ∀ i : Fin (k + 1),
          P ((fun ω ↦ Y i.1 ω) ⁻¹' Set.Iio (b - t)) = ENNReal.ofReal (1 - t / L) := fun i ↦ by
        have hm := (hlaw i.1).measure_eq (p := (· ∈ Set.Iio (b - t))) measurableSet_Iio
        change P ((fun ω ↦ Y i.1 ω) ⁻¹' Set.Iio (b - t)) =
          TauCeti.Probability.uniformMeasure a b (Set.Iio (b - t)) at hm
        rw [hm, TauCeti.Probability.uniformMeasure_Iio hab (by linarith)]
        congr 1; dsimp only [L]; field_simp; ring
      simp [hfac]
    have hexp_eq : -(((k + 1 : ℕ) : ℝ) * t / L) = -C * ((k + 1 : ℕ) : ℝ) ^ s := by
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hpow : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-r) = ((k + 1 : ℕ) : ℝ) ^ s := by
        conv_lhs => lhs; rw [← Real.rpow_one ((k + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hkpos, ← sub_eq_add_neg]
      dsimp only [t, C]; rw [← hpow]; ring
    have hpow_le := ofReal_one_sub_div_pow_le_exp (t := t) hL k
    rw [hexp_eq] at hpow_le
    calc P (E k)
        ≤ P {ω | t < chLower Y (k + 1) ω - a} + P {ω | t < b - chUpper Y (k + 1) ω} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-C * ((k + 1 : ℕ) : ℝ) ^ s)) +
            ENNReal.ofReal (Real.exp (-C * ((k + 1 : ℕ) : ℝ) ^ s)) :=
          add_le_add ((measure_mono hlow_sub).trans (hlow_meas.le.trans hpow_le))
            ((measure_mono hhi_sub).trans (hhi_meas.le.trans hpow_le))
      _ = ENNReal.ofReal (2 * Real.exp (-C * ((k + 1 : ℕ) : ℝ) ^ s)) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
  have hC_eq : C = (2 * Real.Gamma (1 / s) / (s * β)) ^ s := by
    dsimp only [C, c, chConst, L, s]; exact mul_div_cancel_left₀ _ hL.ne'
  have hunion := measure_iUnion_of_exp_rpow_tail hC_pos hs_pos hβ.1 htail hC_eq.symm.le
  have hcompl_sub : {ω | ∀ n : ℕ, 1 ≤ n →
        dist (chDomainProc Y n ω) (intervalBody a b hab.le) ≤ c * (n : ℝ) ^ (-r)}ᶜ ⊆
      Gᶜ ∪ ⋃ k : ℕ, E k := by
    intro ω hω
    by_cases hG : ω ∈ G
    · right
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      push Not at hω
      obtain ⟨n, hn1, hgt⟩ := hω
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      rw [chDomainProc, dist_intervalBody] at hgt
      have hlo_ge : a ≤ chLower Y (k + 1) ω :=
        (Finset.le_inf'_iff Finset.univ_nonempty (fun i : Fin (k + 1) ↦ Y i.1 ω)).mpr
          fun i _ ↦ (hG i.1).1.le
      have hhi_le : chUpper Y (k + 1) ω ≤ b :=
        (Finset.sup'_le_iff Finset.univ_nonempty (fun i : Fin (k + 1) ↦ Y i.1 ω)).mpr
          fun i _ ↦ (hG i.1).2
      rw [abs_of_nonneg (sub_nonneg.mpr hlo_ge),
        abs_of_nonpos (sub_nonpos.mpr hhi_le), neg_sub] at hgt
      exact Set.mem_iUnion.mpr ⟨k, lt_max_iff.mp hgt⟩
    · exact Or.inl hG
  refine ofReal_one_sub_le_of_compl_le hβ.1.le ?_
  calc P _ ≤ P (Gᶜ ∪ ⋃ k : ℕ, E k) := measure_mono hcompl_sub
    _ ≤ P Gᶜ + P (⋃ k : ℕ, E k) := measure_union_le _ _
    _ = P (⋃ k : ℕ, E k) := by rw [hGc_zero, zero_add]
    _ ≤ ENNReal.ofReal β := hunion

/-- `D_CH` satisfies Assumption 4 (`AssumpDomainRate`) with $r_1 = r$, $\beta_1 = \beta$,
$\eta_1 = 0$, $c_1 = c^{\mathrm{CH}}$ for all $r \in (0, 1)$ and $\beta \in (0, 1]$
(Section 5.1, L2058–2062). -/
theorem assumpDomainRate_chDomainProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    AssumpDomainRate P (chDomainProc Y) (intervalBody a b hab.le) β r 0 (chConst a b r β) := by
  rw [assumpDomainRate_iff, eventDomainRate_def]
  have hc_pos : 0 < chConst a b r β := chConst_pos hab hr.2 hβ.1
  refine ⟨⟨hβ.1.le, hβ.2⟩, ⟨hr.1, hr.2.le⟩, le_rfl, hc_pos, ?_⟩
  refine (convexHullApproximationQuality hab hindep hlaw ⟨hr.1.le, hr.2⟩ hβ).trans (measure_mono ?_)
  intro ω hω n _
  rw [add_zero]
  exact (hω (n + 1) (Nat.succ_pos n)).trans
    (mul_le_mul_of_nonneg_left (nat_add_one_rpow_neg_le_fwStepSize_rpow n hr.1.le) hc_pos.le)

end ConvexHullEstimator

section QuadraticObjectiveInstance

/-- Section 5.1 quadratic objective $f(x) = (x - x^\star)^2$ (L1922). -/
def quadObj (xstar x : ℝ) : ℝ :=
  (x - xstar) ^ 2

/-- Gradient $\nabla f(x) = 2(x - x^\star)$ of `quadObj xstar`. -/
def quadObjGrad (xstar x : ℝ) : ℝ :=
  2 * (x - xstar)

/-- `quadObj xstar` is `IsC1ConvexOn` all of $\mathbb{R}$. -/
theorem isC1ConvexOn_quadObj (xstar : ℝ) :
    IsC1ConvexOn Set.univ (quadObj xstar) (quadObjGrad xstar) := by
  refine isC1ConvexOn_of_hasFDerivAt isClosed_univ ?_ ?_ ?_
  · intro x _
    have hd : HasDerivAt (quadObj xstar) (quadObjGrad xstar x) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - xstar) 1 x := (hasDerivAt_id x).sub_const xstar
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - xstar) * (y - xstar))
          (1 * (x - xstar) + (x - xstar) * 1) x := h1.mul h1
      have hfun : (fun y : ℝ ↦ (y - xstar) * (y - xstar)) = quadObj xstar := by
        funext y; simp [quadObj, sq]
      rw [hfun] at h2
      exact h2.congr_deriv (by simp only [quadObjGrad]; ring)
    convert hd.hasFDerivAt using 1
    ext
    simp [innerSL_apply_apply]
  · exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  · intro x _ y _ t ht0 ht1 _
    simp only [quadObj, smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ht0 (sub_nonneg.mpr ht1)]

/-- `quadObj xstar` is $2$-strongly convex on $\mathbb{R}$ (Section 5.1, L2107). -/
theorem isStronglyConvexFunOn_quadObj (xstar : ℝ) :
    IsStronglyConvexFunOn 2 Set.univ (quadObj xstar) (quadObjGrad xstar) := by
  rw [isStronglyConvexFunOn_iff]
  refine ⟨two_pos, fun x _ y _ ↦ ?_⟩
  simp only [quadObj, quadObjGrad, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Exact gradient Lipschitz constant $L_\nabla = 2$ of `quadObjGrad xstar`. -/
theorem quadObjGrad_lipschitz (xstar x y : ℝ) :
    ‖quadObjGrad xstar x - quadObjGrad xstar y‖ = 2 * ‖x - y‖ := by
  simp only [quadObjGrad, Real.norm_eq_abs]
  rw [show 2 * (x - xstar) - 2 * (y - xstar) = 2 * (x - y) by ring, abs_mul,
    abs_of_pos (two_pos (α := ℝ))]

/-- Curvature bound $C_f \le 2(b - a)^2$ on $D = [a, b]$ (Section 5.1, L2079 & L2101). -/
theorem unifCurvConst_quadObj_intervalBody (xstar : ℝ) {a b : ℝ} (hab : a ≤ b) :
    unifCurvConst (quadObj xstar) (quadObjGrad xstar) (intervalBody a b hab) ≤
      (((2 * (b - a) ^ 2 : ℝ) : EReal)) := by
  have h := unifCurvConst_le_diam_sq_mul_lipschitz (E := intervalBody a b hab)
    (isC1ConvexOn_quadObj xstar) (Set.subset_univ _) (by norm_num : (0 : ℝ) ≤ 2)
    (fun x _ y _ ↦ (quadObjGrad_lipschitz xstar x y).le)
  rw [diam_intervalBody, mul_comm] at h
  exact h

/-- Curvature bound $C^{\mathrm{MB}} \le 72(|a| + |b|)^2$ on $E^{\mathrm{MB}}$
(Section 5.1, L2007). -/
theorem unifCurvConst_quadObj_mbExtDomain (xstar a b : ℝ) :
    unifCurvConst (quadObj xstar) (quadObjGrad xstar) (mbExtDomain a b) ≤
      (((72 * (|a| + |b|) ^ 2 : ℝ) : EReal)) := by
  have h := unifCurvConst_le_diam_sq_mul_lipschitz (E := mbExtDomain a b)
    (isC1ConvexOn_quadObj xstar) (Set.subset_univ _) (by norm_num : (0 : ℝ) ≤ 2)
    (fun x _ y _ ↦ (quadObjGrad_lipschitz xstar x y).le)
  rw [diam_mbExtDomain] at h
  have heq : (6 * (|a| + |b|)) ^ 2 * 2 = 72 * (|a| + |b|) ^ 2 := by ring
  rwa [heq] at h

/-- Exact gradient Lipschitz bound $L_f = 2 \max\{|a - x^\star|, |b - x^\star|\}$ on
$D = [a, b]$ (Section 5.1, L2081 & L2103). -/
theorem lipschitzBound_quadObjGrad_intervalBody (xstar : ℝ) {a b : ℝ} (hab : a ≤ b) :
    lipschitzBound (quadObjGrad xstar) (intervalBody a b hab) =
      2 * max |a - xstar| |b - xstar| := by
  have hcont : ContinuousOn (quadObjGrad xstar) (intervalBody a b hab : Set ℝ) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  apply le_antisymm
  · rw [lipschitzBound_def]
    have : Nonempty (intervalBody a b hab) := (intervalBody a b hab).nonempty.to_subtype
    refine ciSup_le fun x ↦ ?_
    have hx : a ≤ x.1 ∧ x.1 ≤ b := mem_intervalBody_iff.mp x.2
    simp only [quadObjGrad, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos (α := ℝ))]
    gcongr
    have hml := le_max_left |a - xstar| |b - xstar|
    have hmr := le_max_right |a - xstar| |b - xstar|
    exact abs_le.mpr ⟨by linarith [hx.1, neg_le_abs (a - xstar), hml],
      by linarith [hx.2, le_abs_self (b - xstar), hmr]⟩
  · have h1 := norm_grad_le_lipschitzBound hcont
      ((mem_intervalBody_iff).mpr (Set.left_mem_Icc.mpr hab))
    have h2 := norm_grad_le_lipschitzBound hcont
      ((mem_intervalBody_iff).mpr (Set.right_mem_Icc.mpr hab))
    simp only [quadObjGrad, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos (α := ℝ))] at h1 h2
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact max_le h1 h2

/-- Exact gradient Lipschitz bound $L^{\mathrm{MB}} = 6(|a| + |b|) + 2|x^\star|$ on
$E^{\mathrm{MB}}$ (Section 5.1, L2009). -/
theorem lipschitzBound_quadObjGrad_mbExtDomain (xstar a b : ℝ) :
    lipschitzBound (quadObjGrad xstar) (mbExtDomain a b) =
      6 * (|a| + |b|) + 2 * |xstar| := by
  rw [mbExtDomain_def, lipschitzBound_quadObjGrad_intervalBody]
  set R := 3 * (|a| + |b|)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hmax : max |-R - xstar| |R - xstar| = R + |xstar| := by
    rw [show -R - xstar = -(R + xstar) by ring, abs_neg]
    rcases le_total 0 xstar with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith),
        max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · rw [abs_of_nonpos hx, abs_of_nonneg (by linarith : 0 ≤ R - xstar),
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      ring
  rw [show -3 * (|a| + |b|) = -R by dsimp only [R]; ring, hmax]
  dsimp only [R]; ring

end QuadraticObjectiveInstance

section QuadraticRates

private lemma prob_eventN0Plus_of_assumpUnifDomainExt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Dproc : ℕ → Ω → ConvexBody ℝ}
    {D E : ConvexBody ℝ} (hExt : AssumpUnifDomainExt P Dproc D E Set.univ 0) :
    ENNReal.ofReal (1 - 0) ≤ P (eventN0Plus Dproc D (fun _ ↦ E) Set.univ) := by
  obtain ⟨_, hDE, _, hP⟩ := assumpUnifDomainExt_iff.mp hExt
  have hsub : eventNPlus Dproc E ⊆ eventN0Plus Dproc D (fun _ ↦ E) Set.univ := fun ω hω ↦
    mem_eventN0Plus_iff.mpr ⟨mem_eventNPlus_iff.mp hω, hDE, Set.subset_univ _⟩
  exact hP.trans (measure_mono hsub)

private def spanHomeo_intervalBody {a b : ℝ} (hab : a < b) :
    (affineSpan ℝ (Set.Icc a b)) ≃ₜ ℝ :=
  have hspan : affineSpan ℝ (Set.Icc a b) = ⊤ := affineSpan_eq_top_of_nonempty_interior
    ⟨(a + b) / 2, by
      rw [(convex_Icc a b).convexHull_eq, interior_Icc]
      exact ⟨by linarith, by linarith⟩⟩
  ⟨⟨Subtype.val, fun y ↦ ⟨y, hspan.symm ▸ AffineSubspace.mem_top ℝ ℝ y⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_subtype_val, continuous_id.subtype_mk _⟩

private lemma mem_intrinsicInterior_intervalBody {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Ioo a b) :
    x ∈ intrinsicInterior ℝ (intervalBody a b hab.le : Set ℝ) := by
  rw [coe_intervalBody, mem_intrinsicInterior]
  refine ⟨(spanHomeo_intervalBody hab).symm x, ?_, (spanHomeo_intervalBody hab).apply_symm_apply x⟩
  change _ ∈ interior (⇑(spanHomeo_intervalBody hab) ⁻¹' _)
  rw [← (spanHomeo_intervalBody hab).preimage_interior, Set.mem_preimage,
    (spanHomeo_intervalBody hab).apply_symm_apply, interior_Icc]
  exact hx

private lemma infDist_intrinsicFrontier_intervalBody_pos {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Ioo a b) :
    0 < Metric.infDist x (intrinsicFrontier ℝ (intervalBody a b hab.le : Set ℝ)) := by
  have hfr : intrinsicFrontier ℝ (intervalBody a b hab.le : Set ℝ) = {a, b} := by
    rw [coe_intervalBody, ← frontier_Icc hab.le]
    ext y
    rw [mem_intrinsicFrontier]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · change z ∈ frontier (⇑(spanHomeo_intervalBody hab) ⁻¹' Set.Icc a b) at hz
      rw [← (spanHomeo_intervalBody hab).preimage_frontier, Set.mem_preimage] at hz
      simpa [spanHomeo_intervalBody, hzy] using hz
    · refine ⟨(spanHomeo_intervalBody hab).symm y, ?_,
        (spanHomeo_intervalBody hab).apply_symm_apply y⟩
      change _ ∈ frontier (⇑(spanHomeo_intervalBody hab) ⁻¹' Set.Icc a b)
      rwa [← (spanHomeo_intervalBody hab).preimage_frontier, Set.mem_preimage,
        (spanHomeo_intervalBody hab).apply_symm_apply]
  rw [hfr]
  exact (lt_min (abs_pos.mpr (sub_ne_zero.mpr hx.1.ne'))
    (abs_pos.mpr (sub_ne_zero.mpr hx.2.ne))).trans_le
    ((Metric.le_infDist ⟨a, by simp⟩).mpr fun y hy ↦ by
      rcases hy with rfl | rfl <;> simp only [Real.dist_eq]
      · exact min_le_left _ _
      · exact min_le_right _ _)

/-- Section 5.1 moment-based convergence rate (L2011–2026): for i.i.d.
$\mathrm{Unif}(a, b)$ samples and the quadratic objective $f(x) = (x - x^\star)^2$,
$\mathbb{P}[|f(\mathbf{X}_n^{\mathrm{MB}}) - \mathrm{P}^\star| \le
A^{\mathrm{MB}} \lambda_n^r\ \forall n \ge 1] \ge 1 - \beta$ where
$A^{\mathrm{MB}} = 2 c^{\mathrm{MB}} (6(|a| + |b|) + 2|x^\star|) + 72(|a| + |b|)^2$. -/
theorem mbConvergenceRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) {a b xstar r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P)
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    {X0 : Ω → ℝ} (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (mbExtDomain a b : Set ℝ))
    (run : KnownObjFWRun (mbDomainProc Y) (intervalBody a b hab.le)
      (fun _ ↦ mbExtDomain a b) Set.univ (quadObjGrad xstar) X0) :
    ENNReal.ofReal (1 - β) ≤ P {ω | ∀ n : ℕ, 1 ≤ n →
      |quadObj xstar (run.Xproc n ω) - optVal (quadObj xstar) (intervalBody a b hab.le)| ≤
        (2 * mbConst a b r β * (6 * (|a| + |b|) + 2 * |xstar|) + 72 * (|a| + |b|) ^ 2) *
          (fwStepSize n) ^ r} := by
  let _ : MeasurableSpace (ConvexBody ℝ) := borel _
  have hB : BorelSpace (ConvexBody ℝ) := ⟨rfl⟩
  have hc_pos : 0 < mbConst a b r β := mbConst_pos hab hr.2 hβ.1
  have hPD0 : ENNReal.ofReal (1 - β) ≤ P {ω : Ω | ∀ n : ℕ,
      dist (mbDomainProc Y (n + 1) ω) (intervalBody a b hab.le) ≤
        mbConst a b r β * (fwStepSize n) ^ r + 0} := by
    refine (basicApproximationProperties hab hindep hlaw ⟨hr.1.le, hr.2⟩ hβ).trans
      (measure_mono fun ω hω n ↦ ?_)
    rw [add_zero]
    exact (hω (n + 1) (Nat.succ_pos n)).trans
      (mul_le_mul_of_nonneg_left (nat_add_one_rpow_neg_le_fwStepSize_rpow n hr.1.le) hc_pos.le)
  have hN0Plus := prob_eventN0Plus_of_assumpUnifDomainExt
    (assumpUnifDomainExt_mbDomainProc hab hlaw)
  have hrate := adaptedConvergenceRate_zero_ereal (isC1ConvexOn_quadObj xstar)
    (measurable_mbDomainProc hB hY) ⟨hr.1, by linarith [hr.2]⟩ hc_pos hPD0 hN0Plus
    hX0_ae run
  rw [add_zero] at hrate
  refine hrate.trans (measure_mono fun ω hω n hn ↦ ?_)
  set N0 := eventN0 (mbDomainProc Y) (intervalBody a b hab.le) (fun _ ↦ mbExtDomain a b)
    Set.univ X0
  set L := 6 * (|a| + |b|) + 2 * |xstar|
  set C := 72 * (|a| + |b|) ^ 2
  have hL_nn : 0 ≤ L := by positivity
  have hrandL : randLipschitzBound (quadObjGrad xstar) (fun _ ↦ mbExtDomain a b) N0 ω ≤ L := by
    classical
    by_cases hmem : ω ∈ N0
    · rw [randLipschitzBound_of_mem hmem, lipschitzBound_quadObjGrad_mbExtDomain]
    · rw [randLipschitzBound_of_notMem hmem]; exact hL_nn
  have hrandC : randCurvConst (quadObj xstar) (quadObjGrad xstar) (fun _ ↦ mbExtDomain a b)
      N0 ω ≤ (C : EReal) := by
    classical
    by_cases hmem : ω ∈ N0
    · rw [randCurvConst_of_mem hmem]; exact unifCurvConst_quadObj_mbExtDomain xstar a b
    · rw [randCurvConst_of_notMem hmem]; exact EReal.coe_nonneg.mpr (by dsimp [C]; positivity)
  have hωn := hω n hn
  rw [zero_mul, EReal.coe_zero, add_zero] at hωn
  have hstep_pos : 0 < (fwStepSize n) ^ r := Real.rpow_pos_of_pos (fwStepSize_pos n) r
  have hcoeff : ((2 * mbConst a b r β * randLipschitzBound (quadObjGrad xstar)
      (fun _ ↦ mbExtDomain a b) N0 ω : ℝ) : EReal) +
      randCurvConst (quadObj xstar) (quadObjGrad xstar) (fun _ ↦ mbExtDomain a b) N0 ω ≤
      ((2 * mbConst a b r β * L + C : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add (EReal.coe_le_coe_iff.mpr (by gcongr)) hrandC
  have htot := hωn.trans (mul_le_mul_of_nonneg_right hcoeff (EReal.coe_nonneg.mpr hstep_pos.le))
  rwa [← EReal.coe_mul, EReal.coe_le_coe_iff] at htot

/-- Section 5.1 convex-hull convergence rate (L2083–2092): for i.i.d.
$\mathrm{Unif}(a, b)$ samples and the quadratic objective $f(x) = (x - x^\star)^2$,
$\mathbb{P}[|f(\mathbf{X}_n^{\mathrm{CH}}) - \mathrm{P}^\star| \le
A^{\mathrm{CH}} \lambda_n^r\ \forall n \ge 1] \ge 1 - \beta$ where
$A^{\mathrm{CH}} = 2 c^{\mathrm{CH}} (2 \max\{|a - x^\star|, |b - x^\star|\}) + 2(b - a)^2$. -/
theorem chConvergenceRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) {a b xstar r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    {X0 : Ω → ℝ} (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (intervalBody a b hab.le : Set ℝ))
    (run : KnownObjFWRun (chDomainProc Y) (intervalBody a b hab.le)
      (fun _ ↦ intervalBody a b hab.le) Set.univ (quadObjGrad xstar) X0) :
    ENNReal.ofReal (1 - β) ≤ P {ω | ∀ n : ℕ, 1 ≤ n →
      |quadObj xstar (run.Xproc n ω) - optVal (quadObj xstar) (intervalBody a b hab.le)| ≤
        (2 * chConst a b r β * (2 * max |a - xstar| |b - xstar|) + 2 * (b - a) ^ 2) *
          (fwStepSize n) ^ r} := by
  let _ : MeasurableSpace (ConvexBody ℝ) := borel _
  have hB : BorelSpace (ConvexBody ℝ) := ⟨rfl⟩
  have hc_pos : 0 < chConst a b r β := chConst_pos hab hr.2 hβ.1
  have hPD0 : ENNReal.ofReal (1 - β) ≤ P {ω : Ω | ∀ n : ℕ,
      dist (chDomainProc Y (n + 1) ω) (intervalBody a b hab.le) ≤
        chConst a b r β * (fwStepSize n) ^ r + 0} := by
    refine (convexHullApproximationQuality hab hindep hlaw ⟨hr.1.le, hr.2⟩ hβ).trans
      (measure_mono fun ω hω n ↦ ?_)
    rw [add_zero]
    exact (hω (n + 1) (Nat.succ_pos n)).trans
      (mul_le_mul_of_nonneg_left (nat_add_one_rpow_neg_le_fwStepSize_rpow n hr.1.le) hc_pos.le)
  have hN0Plus := prob_eventN0Plus_of_assumpUnifDomainExt
    (assumpUnifDomainExt_chDomainProc hab hlaw)
  have hrate := adaptedConvergenceRate_zero_ereal (isC1ConvexOn_quadObj xstar)
    (measurable_chDomainProc hB hY) ⟨hr.1, hr.2.le⟩ hc_pos hPD0 hN0Plus hX0_ae run
  rw [add_zero] at hrate
  refine hrate.trans (measure_mono fun ω hω n hn ↦ ?_)
  set N0 := eventN0 (chDomainProc Y) (intervalBody a b hab.le)
    (fun _ ↦ intervalBody a b hab.le) Set.univ X0
  set L := 2 * max |a - xstar| |b - xstar|
  set C := 2 * (b - a) ^ 2
  have hL_nn : 0 ≤ L := by positivity
  have hrandL : randLipschitzBound (quadObjGrad xstar) (fun _ ↦ intervalBody a b hab.le)
      N0 ω ≤ L := by
    classical
    by_cases hmem : ω ∈ N0
    · rw [randLipschitzBound_of_mem hmem, lipschitzBound_quadObjGrad_intervalBody]
    · rw [randLipschitzBound_of_notMem hmem]; exact hL_nn
  have hrandC : randCurvConst (quadObj xstar) (quadObjGrad xstar)
      (fun _ ↦ intervalBody a b hab.le) N0 ω ≤ (C : EReal) := by
    classical
    by_cases hmem : ω ∈ N0
    · rw [randCurvConst_of_mem hmem]; exact unifCurvConst_quadObj_intervalBody xstar hab.le
    · rw [randCurvConst_of_notMem hmem]; exact EReal.coe_nonneg.mpr (by dsimp [C]; positivity)
  have hωn := hω n hn
  rw [zero_mul, EReal.coe_zero, add_zero] at hωn
  have hstep_pos : 0 < (fwStepSize n) ^ r := Real.rpow_pos_of_pos (fwStepSize_pos n) r
  have hcoeff : ((2 * chConst a b r β * randLipschitzBound (quadObjGrad xstar)
      (fun _ ↦ intervalBody a b hab.le) N0 ω : ℝ) : EReal) +
      randCurvConst (quadObj xstar) (quadObjGrad xstar) (fun _ ↦ intervalBody a b hab.le) N0 ω ≤
      ((2 * chConst a b r β * L + C : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add (EReal.coe_le_coe_iff.mpr (by gcongr)) hrandC
  have htot := hωn.trans (mul_le_mul_of_nonneg_right hcoeff (EReal.coe_nonneg.mpr hstep_pos.le))
  rwa [← EReal.coe_mul, EReal.coe_le_coe_iff] at htot

/-- Section 5.1 accelerated convex-hull convergence rate (L2093–2126): when $x^\star \in (a, b)$,
$\mathbf{D}^{\mathrm{CH}}$ satisfies Theorem 4 (`advancedConvergence`) with $\delta = 0$,
$\eta_1 = 0$, $\mu = 2$, and sharp set strong-convexity modulus $\alpha = 2/(b - a)$. -/
theorem chAcceleratedConvergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k))
    {a b xstar r β : ℝ} (hab : a < b) (hxstar : xstar ∈ Set.Ioo a b) (hindep : iIndepFun Y P)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    {X0 : Ω → ℝ} (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (intervalBody a b hab.le : Set ℝ))
    (run : KnownObjFWRun (chDomainProc Y) (intervalBody a b hab.le)
      (fun _ ↦ intervalBody a b hab.le) Set.univ (quadObjGrad xstar) X0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ B ≥ 0,
      ENNReal.ofReal (1 - (β + (P (eventGradZero (quadObjGrad xstar) run.Xproc)).toReal)) ≤
        P {ω | ∀ n : ℕ, N ≤ n →
          0 ≤ quadObj xstar (run.Xproc n ω) - optVal (quadObj xstar) (intervalBody a b hab.le) ∧
          quadObj xstar (run.Xproc n ω) - optVal (quadObj xstar) (intervalBody a b hab.le) ≤
            B * (fwStepSize (n - 1)) ^ (2 * r)} := by
  let _ : MeasurableSpace (ConvexBody ℝ) := borel _
  have hB : BorelSpace (ConvexBody ℝ) := ⟨rfl⟩
  have hx_mem : xstar ∈ intervalBody a b hab.le :=
    (mem_intervalBody_iff).mpr ⟨hxstar.1.le, hxstar.2.le⟩
  have hopt : quadObj xstar xstar = optVal (quadObj xstar) (intervalBody a b hab.le) := by
    apply le_antisymm
    · rw [optVal_def, show quadObj xstar xstar = 0 by dsimp [quadObj]; simp]
      exact le_csInf ((intervalBody a b hab.le).nonempty.image _) fun _ ⟨y, _, hy⟩ ↦ by
        rw [← hy]; dsimp [quadObj]; exact sq_nonneg _
    · exact optVal_le_of_mem
        ((isC1ConvexOn_quadObj xstar).continuousOn_val.mono (Set.subset_univ _)) hx_mem
  have hcurv : unifCurvConst (quadObj xstar) (quadObjGrad xstar) (intervalBody a b hab.le) < ⊤ :=
    (unifCurvConst_quadObj_intervalBody xstar hab.le).trans_lt (EReal.coe_lt_top _)
  have hdist_pos : 0 < Metric.infDist xstar
      (intrinsicFrontier ℝ (intervalBody a b hab.le : Set ℝ)) :=
    infDist_intrinsicFrontier_intervalBody_pos hab hxstar
  have hsc_fun : IsStronglyConvexFunOn 2 (intervalBody a b hab.le : Set ℝ)
      (quadObj xstar) (quadObjGrad xstar) :=
    isStronglyConvexFunOn_iff.mpr
      ⟨(isStronglyConvexFunOn_iff.mp (isStronglyConvexFunOn_quadObj xstar)).1,
      fun x _ y _ ↦ (isStronglyConvexFunOn_iff.mp (isStronglyConvexFunOn_quadObj xstar)).2 x
        (Set.mem_univ _) y (Set.mem_univ _)⟩
  have hacc := advancedConvergence (isC1ConvexOn_quadObj xstar) (Set.subset_univ _) hsc_fun
    (coe_intervalBody a b hab.le ▸ isStronglyConvexSet_Icc hab) hx_mem hopt
    (mem_intrinsicInterior_intervalBody hab hxstar) (by linarith : 3 * (0 : ℝ) < _)
    (measurable_chDomainProc hB hY) (assumpDomainRate_chDomainProc hab hindep hlaw hr hβ)
    (assumpInnerDomain_chDomainProc hab hlaw) hcurv hX0_ae run
  simpa only [mul_zero, zero_mul, add_zero] using hacc

end QuadraticRates

end Papers.arxiv_2606_03383
