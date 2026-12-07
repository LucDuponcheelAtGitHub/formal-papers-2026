module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.MildSolutions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Dissipation Measurability and the Timescale Tail-Transfer Lemma

This module proves measurability of the extended-real entropy dissipation functional $D(c(\tau))$
along cluster-continuous trajectories and establishes the timescale tail-mass transfer estimate
(Lemma 2.1, `timescale`) for mild solutions of the two-component Becker--Döring system under
standard Lean axioms.

## Main declarations

* `measurable_logDissKernel`, `measurable_dissipation_subtype`,
  `aemeasurable_dissipation_restrict`, `IsMildSolution.aemeasurable_dissipation_Icc`:
  Borel measurability of the logarithmic dissipation kernel and time-dependent dissipation.
* `tailCoagSup`, `tailCoagSup_nonneg`, `tailCoagSup_le_of_bound`,
  `HasIsotropicKinetics.hasSublinearCoag`, `tailCoagSup_le_of_hasIsotropicKinetics`:
  tail kinetic supremum $\sup_{r+s+1 \ge N} \max(a_{r,s}/(r+s), \dot{a}_{r,s}/(r+s))$ and its
  bounds under sublinear and isotropic kinetics.
* `tailMass_nonneg`, `tailMass_one_eq_bdNorm`:
  monotonicity and normalization properties of tail cluster mass.
* `timescale_ennreal`, `timescale`, `timescale_intervalIntegral`:
  tail-mass transfer bound between cluster sizes $N$ and $3N$ controlled by integrated dissipation.

## Source correspondence

* Lemma 2.1 (`timescale`) and its proof: `DissipationEstimates.tex` §2.1, `lemmas/timescale.tex`,
  `proofs/timescale.tex`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Interval

namespace Papers.arxiv_2609_29891

/-! ### Measurability of the Dissipation Functional -/

/-- The extended-real logarithmic dissipation kernel is jointly Borel measurable on
$\mathbb{R}^2$. -/
theorem measurable_logDissKernel : Measurable (fun xy : ℝ × ℝ ↦ logDissKernel xy.1 xy.2) := by
  have h1 : MeasurableSet {xy : ℝ × ℝ | xy.1 ≤ 0 ∧ xy.2 ≤ 0} :=
    isClosed_Iic.measurableSet.prod isClosed_Iic.measurableSet
  have h2 : MeasurableSet {xy : ℝ × ℝ | 0 < xy.1 ∧ 0 < xy.2} :=
    isOpen_Ioi.measurableSet.prod isOpen_Ioi.measurableSet
  have hfun : Measurable
      (fun xy : ℝ × ℝ ↦ ENNReal.ofReal ((xy.1 - xy.2) * Real.log (xy.1 / xy.2))) :=
    ((measurable_fst.sub measurable_snd).mul
      (Real.measurable_log.comp (measurable_fst.div measurable_snd))).ennreal_ofReal
  have heq : (fun xy : ℝ × ℝ ↦ logDissKernel xy.1 xy.2) = fun xy : ℝ × ℝ ↦
      if xy ∈ {xy : ℝ × ℝ | xy.1 ≤ 0 ∧ xy.2 ≤ 0} then (0 : ℝ≥0∞)
      else if xy ∈ {xy : ℝ × ℝ | 0 < xy.1 ∧ 0 < xy.2} then
        ENNReal.ofReal ((xy.1 - xy.2) * Real.log (xy.1 / xy.2))
      else ⊤ := funext fun xy ↦ by rw [logDissKernel_def]; rfl
  rw [heq]
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 hfun measurable_const)

/-- Along any trajectory whose cluster coordinates are continuous on $s \subseteq \mathbb{R}$,
the restricted dissipation map $\tau \mapsto D(c(\tau))$ on $s$ is Borel measurable. -/
theorem measurable_dissipation_subtype {a aDot b bDot : ℕ × ℕ → ℝ}
    {c : ℝ → ℕ × ℕ → ℝ} {s : Set ℝ}
    (hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) s) :
    Measurable (fun τ : s ↦ dissipation a aDot b bDot (c τ)) := by
  have hc : ∀ q ∈ Omega, Measurable (fun τ : s ↦ c τ q) :=
    fun q hq ↦ (continuousOn_iff_continuous_domRestrict.mp (hCont q hq)).measurable
  have h10 := hc (1, 0) one_zero_mem_Omega
  have h01 := hc (0, 1) zero_one_mem_Omega
  rw [show (fun τ : s ↦ dissipation a aDot b bDot (c τ)) = _ from
    funext fun τ ↦ dissipation_def a aDot b bDot (c τ)]
  refine Measurable.tsum fun p ↦ ?_
  have hp := hc p.1 p.2
  have hpR := hc (p.1.1 + 1, p.1.2) (succ_fst_mem_Omega p.1)
  have hpS := hc (p.1.1, p.1.2 + 1) (succ_snd_mem_Omega p.1)
  exact (measurable_logDissKernel.comp
      (((measurable_const.mul h10).mul hp).prodMk (measurable_const.mul hpR))).add
    (measurable_logDissKernel.comp
      (((measurable_const.mul h01).mul hp).prodMk (measurable_const.mul hpS)))

/-- Almost-everywhere measurability of $\tau \mapsto D(c(\tau))$ with respect to $\mu|_s$ when
$s$ is measurable and every cluster coordinate is continuous on $s$. -/
theorem aemeasurable_dissipation_restrict {a aDot b bDot : ℕ × ℕ → ℝ}
    {c : ℝ → ℕ × ℕ → ℝ} {s : Set ℝ} {μ : MeasureTheory.Measure ℝ}
    (hs : MeasurableSet s) (hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) s) :
    AEMeasurable (fun τ ↦ dissipation a aDot b bDot (c τ)) (μ.restrict s) :=
  aemeasurable_restrict_of_measurable_subtype hs (measurable_dissipation_subtype hCont)

/-- For any mild solution, $\tau \mapsto D(c(\tau))$ is almost-everywhere measurable on
$[t_1, t_2] \subseteq [0, T)$. -/
theorem IsMildSolution.aemeasurable_dissipation_Icc {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ} (hSol : IsMildSolution a aDot b bDot T c0 c)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ∈ timeDom T) :
    AEMeasurable (fun τ ↦ dissipation a aDot b bDot (c τ))
      (MeasureTheory.volume.restrict (Set.Icc t₁ t₂)) := by
  have hsub : Set.Icc t₁ t₂ ⊆ timeDom T :=
    (Set.Icc_subset_Icc_left ht₁).trans (Icc_subset_timeDom ht₂)
  exact aemeasurable_dissipation_restrict measurableSet_Icc
    fun p hp ↦ ((isMildSolution_def.mp hSol).2.2.2.1 p hp).mono hsub

/-! ### Tail Kinetic Supremum and Tail Mass Helpers -/

/-- Tail coagulation rate supremum
$\sup_{(r,s) \in \Omega,\, r+s+1 \ge N} \max\bigl(\frac{a_{r,s}}{r+s},
\frac{\dot{a}_{r,s}}{r+s}\bigr)$. -/
@[expose]
noncomputable def tailCoagSup (a aDot : ℕ × ℕ → ℝ) (N : ℕ) : ℝ :=
  sSup ((fun p : {p : ℕ × ℕ // p ∈ Omega ∧ N ≤ p.1 + p.2 + 1} ↦
    max (a p.1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))
      (aDot p.1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))) '' Set.univ)

lemma tailCoagSup_def (a aDot : ℕ × ℕ → ℝ) (N : ℕ) :
    tailCoagSup a aDot N =
      sSup ((fun p : {p : ℕ × ℕ // p ∈ Omega ∧ N ≤ p.1 + p.2 + 1} ↦
        max (a p.1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))
          (aDot p.1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))) '' Set.univ) := rfl

private lemma tailCoagRange_nonempty (a aDot : ℕ × ℕ → ℝ) (N : ℕ) :
    ((fun p : {p : ℕ × ℕ // p ∈ Omega ∧ N ≤ p.1 + p.2 + 1} ↦
      max (a p.1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))
        (aDot p.1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))) '' Set.univ).Nonempty :=
  ⟨_, ⟨⟨(N, 1), by rw [mem_Omega_iff]; omega, by omega⟩, Set.mem_univ _, rfl⟩⟩

private lemma max_div_le_of_add_le {a aDot : ℕ × ℕ → ℝ}
    (ha : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p) {C : ℝ}
    (hC : ∀ p ∈ Omega, a p + aDot p ≤ C * ((p.1 + p.2 : ℕ) : ℝ))
    {p : ℕ × ℕ} (hp : p ∈ Omega) :
    max (a p / ((p.1 + p.2 : ℕ) : ℝ)) (aDot p / ((p.1 + p.2 : ℕ) : ℝ)) ≤ C := by
  have hn_pos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by
    exact_mod_cast (by have := mem_Omega_iff.mp hp; omega : 0 < p.1 + p.2)
  obtain ⟨ha0, haDot0⟩ := ha p hp
  have hsum := hC p hp
  exact max_le ((div_le_iff₀ hn_pos).mpr (by linarith)) ((div_le_iff₀ hn_pos).mpr (by linarith))

private lemma bddAbove_tailCoagRange {a aDot : ℕ × ℕ → ℝ} (hCoag : HasSublinearCoag a aDot)
    (N : ℕ) :
    BddAbove ((fun p : {p : ℕ × ℕ // p ∈ Omega ∧ N ≤ p.1 + p.2 + 1} ↦
      max (a p.1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))
        (aDot p.1 / ((p.1.1 + p.1.2 : ℕ) : ℝ))) '' Set.univ) := by
  obtain ⟨ha, C, hC⟩ := hasSublinearCoag_def.mp hCoag
  exact ⟨C, by rintro _ ⟨p, _, rfl⟩; exact max_div_le_of_add_le ha hC p.2.1⟩

/-- Under sublinear coagulation, every tail index $r + s + 1 \ge N$ satisfies
$\max(a_{r,s}/(r+s), \dot{a}_{r,s}/(r+s)) \le \mathrm{tailCoagSup}(a, \dot{a}, N)$. -/
theorem max_div_le_tailCoagSup {a aDot : ℕ × ℕ → ℝ} (hCoag : HasSublinearCoag a aDot)
    {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ Omega) (hN : N ≤ p.1 + p.2 + 1) :
    max (a p / ((p.1 + p.2 : ℕ) : ℝ)) (aDot p / ((p.1 + p.2 : ℕ) : ℝ)) ≤
      tailCoagSup a aDot N :=
  le_csSup (bddAbove_tailCoagRange hCoag N) ⟨⟨p, hp, hN⟩, Set.mem_univ _, rfl⟩

/-- Non-negativity of `tailCoagSup` under non-negative sublinear coagulation kernels. -/
theorem tailCoagSup_nonneg {a aDot : ℕ × ℕ → ℝ} (hCoag : HasSublinearCoag a aDot) (N : ℕ) :
    0 ≤ tailCoagSup a aDot N := by
  have hp : (N, 1) ∈ Omega := by rw [mem_Omega_iff]; omega
  exact ((div_nonneg ((hasSublinearCoag_def.mp hCoag).1 (N, 1) hp).1 (Nat.cast_nonneg _)).trans
    (le_max_left _ _)).trans (max_div_le_tailCoagSup hCoag hp (by omega))

/-- Upper bound `tailCoagSup a aDot N ≤ C` whenever $a_{r,s} + \dot{a}_{r,s} \le C(r + s)$ on
$\Omega$. -/
theorem tailCoagSup_le_of_bound {a aDot : ℕ × ℕ → ℝ}
    (ha : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p) {C : ℝ}
    (hC : ∀ p ∈ Omega, a p + aDot p ≤ C * ((p.1 + p.2 : ℕ) : ℝ)) (N : ℕ) :
    tailCoagSup a aDot N ≤ C :=
  csSup_le (tailCoagRange_nonempty a aDot N) fun _ ⟨p, _, h⟩ ↦
    h ▸ max_div_le_of_add_le ha hC p.2.1

/-- Isotropic kinetics ($\alpha \in [0, 1]$) implies sublinear coagulation growth. -/
theorem HasIsotropicKinetics.hasSublinearCoag {a aDot : ℕ × ℕ → ℝ} {α cα Cα : ℝ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα) : HasSublinearCoag a aDot := by
  obtain ⟨_, hα1, hcα, hCα, hb⟩ := hasIsotropicKinetics_def.mp hKin
  rw [hasSublinearCoag_def]
  refine ⟨fun p hp ↦ ?_, 2 * Cα, fun p hp ↦ ?_⟩
  · obtain ⟨h1, _, h2, _⟩ := hb p hp
    exact ⟨le_trans (by positivity) h1, le_trans (by positivity) h2⟩
  · obtain ⟨_, h1, _, h2⟩ := hb p hp
    have hp1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast mem_Omega_iff.mp hp
    have hrpow := (Real.rpow_le_rpow_of_exponent_le hp1 hα1).trans_eq (Real.rpow_one _)
    linarith [mul_le_mul_of_nonneg_left hrpow hCα.le]

/-- Under isotropic kinetics ($\alpha \in [0, 1]$) and $N \ge 2$, the tail kinetic supremum decays
as $\mathrm{tailCoagSup}(a, \dot{a}, N) \le C_\alpha (N - 1)^{\alpha - 1}$. -/
theorem tailCoagSup_le_of_hasIsotropicKinetics {a aDot : ℕ × ℕ → ℝ} {α cα Cα : ℝ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα) {N : ℕ} (hN : 2 ≤ N) :
    tailCoagSup a aDot N ≤ Cα * ((N - 1 : ℕ) : ℝ) ^ (α - 1) := by
  obtain ⟨_, hα1, _, hCα, hb⟩ := hasIsotropicKinetics_def.mp hKin
  refine csSup_le (tailCoagRange_nonempty a aDot N) ?_
  rintro _ ⟨p, _, rfl⟩
  obtain ⟨_, ha_hi, _, haDot_hi⟩ := hb p.1 p.2.1
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hn_ge : ((N - 1 : ℕ) : ℝ) ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) := by
    exact_mod_cast (by have := p.2.2; omega : N - 1 ≤ p.1.1 + p.1.2)
  have hn_pos : (0 : ℝ) < ((p.1.1 + p.1.2 : ℕ) : ℝ) := hN1_pos.trans_le hn_ge
  have h_step : ∀ x : ℝ, x ≤ Cα * ((p.1.1 + p.1.2 : ℕ) : ℝ) ^ α →
      x / ((p.1.1 + p.1.2 : ℕ) : ℝ) ≤ Cα * ((N - 1 : ℕ) : ℝ) ^ (α - 1) := fun x hx ↦
    (div_le_div_of_nonneg_right hx hn_pos.le).trans <| by
      rw [mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hN1_pos hn_ge (by linarith))
        hCα.le
  exact max_le (h_step _ ha_hi) (h_step _ haDot_hi)

private lemma tailMass_eq_tsum_omega (M : ℕ) (c : ℕ × ℕ → ℝ) :
    tailMass M c = ∑' p : Omega,
      if M ≤ p.1.1 + p.1.2 then ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1 else 0 := by
  rw [tailMass_def]
  let j : {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ M ≤ p.1 + p.2} → Omega :=
    fun p ↦ ⟨p.1, mem_Omega_iff.mpr p.2.1⟩
  have hj : Function.Injective j := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hsupp : Function.support
      (fun p : Omega ↦ if M ≤ p.1.1 + p.1.2 then ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1 else 0) ⊆
        Set.range j := fun p hp ↦ by
    by_cases hge : M ≤ p.1.1 + p.1.2
    · exact ⟨⟨p.1, mem_Omega_iff.mp p.2, hge⟩, rfl⟩
    · simp [Function.mem_support, hge] at hp
  rw [← Function.Injective.tsum_eq hj hsupp]; exact tsum_congr fun p ↦ by simp [j, p.2.2]

private lemma summable_tail_ind {c : ℕ × ℕ → ℝ} (hc : InXPlus c) (M : ℕ) :
    Summable (fun p : Omega ↦
      if M ≤ p.1.1 + p.1.2 then ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1 else 0) :=
  Summable.of_nonneg_of_le
    (fun p ↦ by split_ifs; exacts [mul_nonneg (Nat.cast_nonneg _) (hc.nonneg p.2), le_rfl])
    (fun p ↦ by split_ifs; exacts [le_rfl, mul_nonneg (Nat.cast_nonneg _) (hc.nonneg p.2)])
    hc.summable_weighted

/-- Non-negativity of tail cluster mass for $c \in X^+$. -/
theorem tailMass_nonneg {c : ℕ × ℕ → ℝ} (hc : InXPlus c) (M : ℕ) : 0 ≤ tailMass M c :=
  tsum_nonneg fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc.nonneg (mem_Omega_iff.mpr p.2.1))

private lemma tailMass_anti_aux {c : ℕ × ℕ → ℝ} (hc : InXPlus c) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    tailMass M₂ c ≤ tailMass M₁ c := by
  rw [tailMass_eq_tsum_omega M₂ c, tailMass_eq_tsum_omega M₁ c]
  refine (summable_tail_ind hc M₂).tsum_le_tsum (fun p ↦ ?_) (summable_tail_ind hc M₁)
  by_cases h2 : M₂ ≤ p.1.1 + p.1.2
  · simp [h2, le_trans hM h2]
  · simp only [h2, ↓reduceIte]
    split_ifs; exacts [mul_nonneg (Nat.cast_nonneg _) (hc.nonneg p.2), le_rfl]

/-- At threshold $M = 1$, tail cluster mass coincides with `bdNorm` on $X^+$. -/
theorem tailMass_one_eq_bdNorm {c : ℕ × ℕ → ℝ} (hc : InXPlus c) :
    tailMass 1 c = bdNorm c := by
  have h0 := bdNorm_eq_trunc_add_tail hc 0
  have htI : typeIMassTrunc 0 c = 0 := by rw [typeIMassTrunc_def, omegaLe_zero, Finset.sum_empty]
  have htII : typeIIMassTrunc 0 c = 0 := by rw [typeIIMassTrunc_def, omegaLe_zero, Finset.sum_empty]
  linarith

/-! ### Harmonic Test Sequence and Proof of the Timescale Lemma -/

private noncomputable def harmBlock (N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc N n, (1 / (k : ℝ))

private lemma one_lt_harmBlock_three_mul {N : ℕ} (hN : 2 ≤ N) :
    1 < harmBlock N (3 * N - 1) := by
  have hIco : Finset.Ico N (3 * N) = Finset.Icc N (3 * N - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [harmBlock, ← hIco]
  have hlog_step : ∀ k ∈ Finset.Ico N (3 * N),
      Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    intro k hk
    have hk_ge : N ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hle := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hle
    have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      push_cast; field_simp [hk_pos.ne']; ring
    linarith
  have htel := Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (show N ≤ 3 * N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog3 : Real.log ((3 * N : ℕ) : ℝ) - Real.log (N : ℝ) = Real.log 3 := by
    rw [← Real.log_div (by positivity) hN_pos.ne']
    congr 1; push_cast; field_simp [hN_pos.ne']
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    have hexp := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    rwa [Real.log_exp] at hexp
  calc
    (1 : ℝ) < Real.log 3 := h1_lt_log3
    _ = ∑ k ∈ Finset.Ico N (3 * N), (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) := by
          rw [htel, hlog3]
    _ ≤ ∑ k ∈ Finset.Ico N (3 * N), (1 / (k : ℝ)) := Finset.sum_le_sum hlog_step

private noncomputable def harmCutoffSet (N : ℕ) : Finset ℕ :=
  (Finset.Ico N (3 * N)).filter (fun n ↦ harmBlock N n ≤ 1)

private lemma self_mem_harmCutoffSet {N : ℕ} (hN : 2 ≤ N) : N ∈ harmCutoffSet N := by
  simp only [harmCutoffSet, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨le_rfl, by omega⟩, ?_⟩
  rw [harmBlock, Finset.Icc_self, Finset.sum_singleton]
  exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)

private noncomputable def timescaleCutoff (N : ℕ) (hN : 2 ≤ N) : ℕ :=
  (harmCutoffSet N).max' ⟨N, self_mem_harmCutoffSet hN⟩

private lemma timescaleCutoff_spec {N : ℕ} (hN : 2 ≤ N) :
    N ≤ timescaleCutoff N hN ∧ timescaleCutoff N hN < 3 * N ∧
      harmBlock N (timescaleCutoff N hN) ≤ 1 ∧ 1 < harmBlock N (timescaleCutoff N hN + 1) := by
  have hmax_mem : timescaleCutoff N hN ∈ harmCutoffSet N :=
    Finset.max'_mem (harmCutoffSet N) ⟨N, self_mem_harmCutoffSet hN⟩
  have hgeN : N ≤ timescaleCutoff N hN :=
    Finset.le_max' (harmCutoffSet N) N (self_mem_harmCutoffSet hN)
  simp only [harmCutoffSet, Finset.mem_filter, Finset.mem_Ico] at hmax_mem
  refine ⟨hgeN, hmax_mem.1.2, hmax_mem.2, ?_⟩
  by_contra hle; push Not at hle
  by_cases hlt : timescaleCutoff N hN + 1 < 3 * N
  · have hsucc : timescaleCutoff N hN + 1 ∈ harmCutoffSet N := by
      simp only [harmCutoffSet, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hlt⟩, hle⟩
    have hbad : timescaleCutoff N hN + 1 ≤ timescaleCutoff N hN :=
      Finset.le_max' (harmCutoffSet N) _ hsucc
    omega
  · have hmono : harmBlock N (3 * N - 1) ≤ harmBlock N (timescaleCutoff N hN + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun _ _ _ ↦ by positivity
    linarith [one_lt_harmBlock_three_mul hN]

private noncomputable def timescaleWeight1D (N : ℕ) (hN : 2 ≤ N) (n : ℕ) : ℝ :=
  if n < N then 0 else if n ≤ timescaleCutoff N hN then (n : ℝ) * harmBlock N n else (n : ℝ)

private lemma timescaleWeight1D_properties {N : ℕ} (hN : 2 ≤ N) :
    timescaleWeight1D N hN 1 = 0 ∧ (∀ n : ℕ, 0 ≤ timescaleWeight1D N hN n) ∧
    (∀ n : ℕ, timescaleWeight1D N hN n ≤ if N ≤ n then (n : ℝ) else 0) ∧
    (∀ n : ℕ, 3 * N ≤ n → timescaleWeight1D N hN n = (n : ℝ)) ∧
    (∀ n : ℕ, n + 1 < N → timescaleWeight1D N hN (n + 1) - timescaleWeight1D N hN n = 0) ∧
    (∀ n : ℕ, 1 ≤ n → 0 ≤ timescaleWeight1D N hN (n + 1) - timescaleWeight1D N hN n ∧
      timescaleWeight1D N hN (n + 1) - timescaleWeight1D N hN n ≤ 2) := by
  obtain ⟨hgeN, hlt3N, hle1, hgt1⟩ := timescaleCutoff_spec hN
  have hb_nn : ∀ n : ℕ, 0 ≤ harmBlock N n := fun n ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hb_le1 : ∀ n : ℕ, n ≤ timescaleCutoff N hN → harmBlock N n ≤ 1 := fun n hn ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hn)
      fun _ _ _ ↦ by positivity).trans hle1
  have hb_succ : ∀ n : ℕ, N ≤ n + 1 →
      harmBlock N (n + 1) = harmBlock N n + 1 / ((n + 1 : ℕ) : ℝ) := fun n hn ↦ by
    simp only [harmBlock]
    have hins : Finset.Icc N (n + 1) = insert (n + 1) (Finset.Icc N n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), add_comm]
  refine ⟨by simp [timescaleWeight1D, show 1 < N by omega],
    fun n ↦ by
      rw [timescaleWeight1D]; split_ifs
      exacts [le_rfl, mul_nonneg (Nat.cast_nonneg _) (hb_nn n), Nat.cast_nonneg _],
    fun n ↦ ?_, fun n hn ↦ by
      rw [timescaleWeight1D]
      simp [show ¬ n < N by omega, show ¬ n ≤ timescaleCutoff N hN by omega],
    fun n hn ↦ by rw [timescaleWeight1D, timescaleWeight1D]; simp [hn, show n < N by omega],
    fun n hn1 ↦ ?_⟩
  · rw [timescaleWeight1D]
    by_cases h1 : n < N
    · simp [h1, show ¬ N ≤ n by omega]
    · have hge : N ≤ n := by omega
      by_cases h2 : n ≤ timescaleCutoff N hN
      · simp only [h1, h2, hge, ↓reduceIte]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hb_le1 n h2)
      · simp [h1, h2, hge]
  · rw [timescaleWeight1D, timescaleWeight1D]
    by_cases hcase1 : n + 1 < N
    · simp [hcase1, show n < N by omega]
    · by_cases hcase2 : n + 1 = N
      · have hbN : harmBlock N (n + 1) = 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [hcase2, harmBlock, Finset.Icc_self, Finset.sum_singleton]
        simp only [hcase1, show n < N by omega, show n + 1 ≤ timescaleCutoff N hN by omega,
          ↓reduceIte, hbN, sub_zero]
        rw [mul_one_div_cancel (by positivity)]; norm_num
      · have hn_not_lt : ¬ n < N := by omega
        by_cases hcase3 : n + 1 ≤ timescaleCutoff N hN
        · have hn_le : n ≤ timescaleCutoff N hN := by omega
          simp only [hcase1, hn_not_lt, hcase3, hn_le, ↓reduceIte]
          rw [hb_succ n (by omega)]
          have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hid : ((n + 1 : ℕ) : ℝ) * (harmBlock N n + 1 / ((n + 1 : ℕ) : ℝ)) -
              (n : ℝ) * harmBlock N n = harmBlock N n + 1 := by
            push_cast; field_simp [hn1_ne]; ring
          rw [hid]; exact ⟨by linarith [hb_nn n], by linarith [hb_le1 n hn_le]⟩
        · by_cases hcase4 : n = timescaleCutoff N hN
          · subst hcase4
            simp only [hcase1, hn_not_lt, hcase3, le_rfl, ↓reduceIte]
            set N₂ := timescaleCutoff N hN
            rw [hb_succ N₂ (by omega)] at hgt1
            have hmul_gt : ((N₂ + 1 : ℕ) : ℝ) * (1 - harmBlock N N₂) < 1 := by
              rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp (by linarith)
            have hN2_le : (N₂ : ℝ) * (1 - harmBlock N N₂) ≤ 1 := by
              have hle_cast : (N₂ : ℝ) ≤ ((N₂ + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact (mul_le_mul_of_nonneg_right hle_cast (sub_nonneg.mpr hle1)).trans hmul_gt.le
            have hexp : ((N₂ + 1 : ℕ) : ℝ) - (N₂ : ℝ) * harmBlock N N₂ =
                1 + (N₂ : ℝ) * (1 - harmBlock N N₂) := by push_cast; ring
            rw [hexp]; exact ⟨by nlinarith [hle1], by linarith⟩
          · simp only [hcase1, hn_not_lt, hcase3, show ¬ n ≤ timescaleCutoff N hN by omega,
              ↓reduceIte]
            push_cast; constructor <;> linarith

private lemma ofReal_max_sub_zero_le_sqrt_logDissKernel {x y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (max (x - y) 0) ≤
      (logDissKernel x y) ^ (1 / 2 : ℝ) * (ENNReal.ofReal x) ^ (1 / 2 : ℝ) := by
  by_cases hyx : y < x
  · have hsub_pos : 0 < x - y := sub_pos.mpr hyx
    rw [max_eq_left hsub_pos.le]
    have hrpow := ENNReal.rpow_le_rpow (sq_le_logDissKernel_mul hy hyx)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hrpow
    have hlhs : (ENNReal.ofReal ((x - y) ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (x - y) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hsub_pos.le]
    rwa [hlhs] at hrpow
  · rw [max_eq_right (by linarith)]; simp

private lemma tsum_omega_bool_sqrt_mul_sqrt_le (u v : Omega → Bool → ℝ≥0∞) :
    (∑' pb : Omega × Bool, u pb.1 pb.2 ^ (1 / 2 : ℝ) * v pb.1 pb.2 ^ (1 / 2 : ℝ)) ≤
      (∑' pb : Omega × Bool, u pb.1 pb.2) ^ (1 / 2 : ℝ) *
        (∑' pb : Omega × Bool, v pb.1 pb.2) ^ (1 / 2 : ℝ) := by
  have hholder := ENNReal.lintegral_mul_norm_pow_le
    (μ := MeasureTheory.Measure.count)
    (measurable_of_countable fun pb : Omega × Bool ↦ u pb.1 pb.2).aemeasurable
    (measurable_of_countable fun pb : Omega × Bool ↦ v pb.1 pb.2).aemeasurable
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simpa only [MeasureTheory.lintegral_count] using hholder

/-- **Timescale tail-transfer inequality (`ℝ≥0∞` form)**: for any mild solution $c$ under sublinear
coagulation and non-negative fragmentation rates, the cluster mass above $3N$ at time $t_2$ is
bounded by the cluster mass above $N$ at time $t_1$ plus a dissipation-controlled error term, with
no a priori finiteness hypothesis on $\int_{t_1}^{t_2} D(c(\tau))\,\mathrm{d}\tau$. -/
theorem timescale_ennreal {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hSol : IsMildSolution a aDot b bDot T c0 c)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ∈ timeDom T)
    {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal (tailMass (3 * N) (c t₂)) ≤
      ENNReal.ofReal (tailMass N (c t₁)) +
        ENNReal.ofReal (2 * (typeIMass c0 + typeIIMass c0)) *
          (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Real.sqrt ((t₂ - t₁) * tailCoagSup a aDot N)) := by
  have hRates : ∀ p ∈ Omega,
      0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) :=
    fun p hp ↦ ⟨((hasSublinearCoag_def.mp hCoag).1 p hp).1,
      ((hasSublinearCoag_def.mp hCoag).1 p hp).2, (hb p hp).1, (hb p hp).2⟩
  have ht₁_dom : t₁ ∈ timeDom T := Icc_subset_timeDom ht₂ ⟨ht₁, ht₁₂⟩
  have hc_t₁ : InXPlus (c t₁) := (isMildSolution_def.mp hSol).2.1 t₁ ht₁_dom
  have hc_t₂ : InXPlus (c t₂) := (isMildSolution_def.mp hSol).2.1 t₂ ht₂
  have hc0 : InXPlus c0 := hSol.inXPlus_init
  by_cases hN1 : N = 1
  · subst hN1
    have hbd₁ : bdNorm (c t₁) = typeIMass c0 + typeIIMass c0 := by
      rw [bdNorm_eq_add_masses hc_t₁, typeIMass_eq_of_isMildSolution hSol hRates ht₁_dom,
        typeIIMass_eq_of_isMildSolution hSol hRates ht₁_dom]
    have hbd₂ : bdNorm (c t₂) = typeIMass c0 + typeIIMass c0 := by
      rw [bdNorm_eq_add_masses hc_t₂, typeIMass_eq_of_isMildSolution hSol hRates ht₂,
        typeIIMass_eq_of_isMildSolution hSol hRates ht₂]
    have hle : tailMass 3 (c t₂) ≤ tailMass 1 (c t₁) := by
      calc
        tailMass 3 (c t₂) ≤ tailMass 1 (c t₂) := tailMass_anti_aux hc_t₂ (by omega)
        _ = bdNorm (c t₂) := tailMass_one_eq_bdNorm hc_t₂
        _ = bdNorm (c t₁) := by rw [hbd₂, hbd₁]
        _ = tailMass 1 (c t₁) := (tailMass_one_eq_bdNorm hc_t₁).symm
    exact (ENNReal.ofReal_le_ofReal hle).trans le_self_add
  · have hN2 : 2 ≤ N := by omega
    obtain ⟨hG1, hG_nn, hG_le, hG_eq3, hG_zero, hG_diff⟩ := timescaleWeight1D_properties hN2
    let gtilde : ℕ × ℕ → ℝ := fun p ↦ timescaleWeight1D N hN2 (p.1 + p.2)
    have hgt_10 : gtilde (1, 0) = 0 := hG1
    have hgt_01 : gtilde (0, 1) = 0 := hG1
    have hdelr_eq : ∀ p ∈ Omega,
        delr gtilde (p.1 + 1, p.2) =
          timescaleWeight1D N hN2 (p.1 + p.2 + 1) - timescaleWeight1D N hN2 (p.1 + p.2) :=
      fun p hp ↦ by
        rw [delr_succ_fst gtilde (mem_Omega_iff.mp hp)]
        dsimp only [gtilde]; rw [show p.1 + 1 + p.2 = p.1 + p.2 + 1 by omega]
    have hdels_eq : ∀ p ∈ Omega,
        dels gtilde (p.1, p.2 + 1) =
          timescaleWeight1D N hN2 (p.1 + p.2 + 1) - timescaleWeight1D N hN2 (p.1 + p.2) :=
      fun p hp ↦ by rw [dels_succ_snd gtilde (mem_Omega_iff.mp hp)]; rfl
    have hg_bd : ∃ C : ℝ, ∀ p ∈ Omega,
        |delr gtilde (p.1 + 1, p.2)| ≤ C ∧ |dels gtilde (p.1, p.2 + 1)| ≤ C := by
      refine ⟨2, fun p hp ↦ ?_⟩
      obtain ⟨hd0, hd2⟩ := hG_diff (p.1 + p.2) (mem_Omega_iff.mp hp)
      rw [hdelr_eq p hp, hdels_eq p hp, abs_of_nonneg hd0]; exact ⟨hd2, hd2⟩
    have hweak := mcBD_weak_form hSol hRates hg_bd ht₁ ht₁₂ ht₂
    have hsum_gt : ∀ d : ℕ × ℕ → ℝ, InXPlus d → Summable (fun p : Omega ↦ gtilde p.1 * d p.1) :=
      fun d hd ↦ Summable.of_nonneg_of_le
        (fun p ↦ mul_nonneg (hG_nn _) (hd.nonneg p.2))
        (fun p ↦ mul_le_mul_of_nonneg_right
          ((hG_le (p.1.1 + p.1.2)).trans
            (by split_ifs; exacts [le_rfl, Nat.cast_nonneg _]))
          (hd.nonneg p.2))
        hd.summable_weighted
    have htail_lo : tailMass (3 * N) (c t₂) ≤ ∑' p : Omega, gtilde p.1 * c t₂ p.1 := by
      rw [tailMass_eq_tsum_omega (3 * N) (c t₂)]
      refine (summable_tail_ind hc_t₂ (3 * N)).tsum_le_tsum (fun p ↦ ?_) (hsum_gt (c t₂) hc_t₂)
      split_ifs with h3
      · dsimp only [gtilde]; rw [hG_eq3 _ h3]
      · exact mul_nonneg (hG_nn _) (hc_t₂.nonneg p.2)
    have htail_hi : ∑' p : Omega, gtilde p.1 * c t₁ p.1 ≤ tailMass N (c t₁) := by
      rw [tailMass_eq_tsum_omega N (c t₁)]
      refine (hsum_gt (c t₁) hc_t₁).tsum_le_tsum (fun p ↦ ?_) (summable_tail_ind hc_t₁ N)
      have hle_p := mul_le_mul_of_nonneg_right (hG_le (p.1.1 + p.1.2)) (hc_t₁.nonneg p.2)
      split_ifs at hle_p ⊢ <;> simpa using hle_p
    let rhsInt : ℝ → ℝ := fun τ ↦ ∑' p : Omega,
      ((delr gtilde (p.1.1 + 1, p.1.2) - gtilde (1, 0)) * fluxR a b (c τ) p.1 +
        (dels gtilde (p.1.1, p.1.2 + 1) - gtilde (0, 1)) * fluxS aDot bDot (c τ) p.1)
    have hofReal_step : ENNReal.ofReal (tailMass (3 * N) (c t₂)) ≤
        ENNReal.ofReal (tailMass N (c t₁)) +
          ∫⁻ τ in Set.Icc t₁ t₂, ENNReal.ofReal (rhsInt τ) := by
      have hint_eq : ∫ τ in t₁..t₂, rhsInt τ = ∫ τ in Set.Icc t₁ t₂, rhsInt τ := by
        rw [intervalIntegral.integral_of_le ht₁₂, MeasureTheory.integral_Icc_eq_integral_Ioc]
      have h1 : tailMass (3 * N) (c t₂) ≤
          tailMass N (c t₁) + ∫ τ in Set.Icc t₁ t₂, rhsInt τ := by linarith [hweak, hint_eq]
      exact (ENNReal.ofReal_le_ofReal h1).trans
        (ENNReal.ofReal_add_le.trans
          (add_le_add le_rfl TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal))
    refine hofReal_step.trans (add_le_add le_rfl ?_)
    set M₀ : ℝ := typeIMass c0 + typeIIMass c0
    have hM₀_nn : 0 ≤ M₀ := add_nonneg (typeIMass_nonneg hc0) (typeIIMass_nonneg hc0)
    set S_N : ℝ := tailCoagSup a aDot N
    have hSN_nn : 0 ≤ S_N := tailCoagSup_nonneg hCoag N
    have hsub12 : Set.Icc t₁ t₂ ⊆ timeDom T :=
      (Set.Icc_subset_Icc_left ht₁).trans (Icc_subset_timeDom ht₂)
    obtain ⟨haeSum_0, _⟩ :=
      hSol.integrableOn_weighted_flux_tsum hRates (by norm_num : (0 : ℝ) ≤ 2)
        (wR := fun p ↦ delr gtilde (p.1 + 1, p.2) - gtilde (1, 0))
        (wS := fun p ↦ dels gtilde (p.1, p.2 + 1) - gtilde (0, 1))
        (fun p hp ↦ by
          obtain ⟨hd0, hd2⟩ := hG_diff (p.1 + p.2) (mem_Omega_iff.mp hp)
          rw [hgt_10, hgt_01, sub_zero, sub_zero, hdelr_eq p hp, hdels_eq p hp,
            abs_of_nonneg hd0]; exact ⟨hd2, hd2⟩) ht₂
    have haeSum : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc t₁ t₂)),
        Summable (fun p : Omega ↦
          (delr gtilde (p.1.1 + 1, p.1.2) - gtilde (1, 0)) * fluxR a b (c τ) p.1 +
            (dels gtilde (p.1.1, p.1.2 + 1) - gtilde (0, 1)) * fluxS aDot bDot (c τ) p.1) :=
      MeasureTheory.ae_mono
        (MeasureTheory.Measure.restrict_mono (Set.Icc_subset_Icc_left ht₁) le_rfl) haeSum_0
    have hae_ptwise : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc t₁ t₂)),
        ENNReal.ofReal (rhsInt τ) ≤
          (ENNReal.ofReal (2 * M₀) * ENNReal.ofReal (Real.sqrt S_N)) *
            (dissipation a aDot b bDot (c τ)) ^ (1 / 2 : ℝ) := by
      filter_upwards [haeSum, MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hsumτ hτ
      have hτ_dom : τ ∈ timeDom T := hsub12 hτ
      have hcτ : InXPlus (c τ) := (isMildSolution_def.mp hSol).2.1 τ hτ_dom
      have hbdτ : bdNorm (c τ) = M₀ := by
        rw [bdNorm_eq_add_masses hcτ, typeIMass_eq_of_isMildSolution hSol hRates hτ_dom,
          typeIIMass_eq_of_isMildSolution hSol hRates hτ_dom]
      have hmon_sum : c τ (1, 0) + c τ (0, 1) ≤ M₀ := by
        linarith [monomer_fst_le_typeIMass hcτ, monomer_snd_le_typeIIMass hcτ,
          bdNorm_eq_add_masses hcτ, hbdτ]
      let termPos : Omega → ℝ := fun p ↦
        if N ≤ p.1.1 + p.1.2 + 1 then
          2 * (max (fluxR a b (c τ) p.1) 0 + max (fluxS aDot bDot (c τ) p.1) 0)
        else 0
      have hterm_le : ∀ p : Omega,
          (delr gtilde (p.1.1 + 1, p.1.2) - gtilde (1, 0)) * fluxR a b (c τ) p.1 +
            (dels gtilde (p.1.1, p.1.2 + 1) - gtilde (0, 1)) * fluxS aDot bDot (c τ) p.1 ≤
              termPos p := fun p ↦ by
        dsimp only [termPos]
        rw [hgt_10, hgt_01, sub_zero, sub_zero, hdelr_eq p.1 p.2, hdels_eq p.1 p.2]
        by_cases hge : N ≤ p.1.1 + p.1.2 + 1
        · simp only [hge, ↓reduceIte]
          obtain ⟨hd0, hd2⟩ := hG_diff (p.1.1 + p.1.2) (mem_Omega_iff.mp p.2)
          have hstep : ∀ x : ℝ, (timescaleWeight1D N hN2 (p.1.1 + p.1.2 + 1) -
              timescaleWeight1D N hN2 (p.1.1 + p.1.2)) * x ≤ 2 * max x 0 := fun x ↦
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hd0).trans
              (mul_le_mul_of_nonneg_right hd2 (le_max_right _ _))
          linarith [hstep (fluxR a b (c τ) p.1), hstep (fluxS aDot bDot (c τ) p.1)]
        · simp [hge, hG_zero (p.1.1 + p.1.2) (by omega)]
      have hofReal_tsum : ENNReal.ofReal (rhsInt τ) ≤
          ENNReal.ofReal 2 * ∑' p : Omega,
            (if N ≤ p.1.1 + p.1.2 + 1 then
              ENNReal.ofReal (max (fluxR a b (c τ) p.1) 0) +
                ENNReal.ofReal (max (fluxS aDot bDot (c τ) p.1) 0)
            else 0) := by
        refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsumτ.hasSum)
          (Filter.Eventually.of_forall fun s ↦ ?_)
        calc
          ENNReal.ofReal (∑ p ∈ s, _)
              ≤ ENNReal.ofReal (∑ p ∈ s, termPos p) :=
                ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun p _ ↦ hterm_le p)
          _ = ∑ p ∈ s, ENNReal.ofReal (termPos p) :=
                ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by
                  dsimp only [termPos]; split_ifs <;> positivity
          _ ≤ ∑' p : Omega, ENNReal.ofReal (termPos p) := sum_le_tsum s
          _ = ENNReal.ofReal 2 * ∑' p : Omega, _ := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun p ↦ ?_
                dsimp only [termPos]
                split_ifs
                · rw [ENNReal.ofReal_mul (by norm_num),
                    ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
                · simp
      let U : Omega → Bool → ℝ≥0∞ := fun p b_fl ↦
        if N ≤ p.1.1 + p.1.2 + 1 then
          if b_fl then
            logDissKernel (a p.1 * c τ (1, 0) * c τ p.1)
              (b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2))
          else
            logDissKernel (aDot p.1 * c τ (0, 1) * c τ p.1)
              (bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))
        else 0
      let V : Omega → Bool → ℝ≥0∞ := fun p b_fl ↦
        if N ≤ p.1.1 + p.1.2 + 1 then
          if b_fl then ENNReal.ofReal (a p.1 * c τ (1, 0) * c τ p.1)
          else ENNReal.ofReal (aDot p.1 * c τ (0, 1) * c τ p.1)
        else 0
      have hpt_cs : (∑' p : Omega,
            (if N ≤ p.1.1 + p.1.2 + 1 then
              ENNReal.ofReal (max (fluxR a b (c τ) p.1) 0) +
                ENNReal.ofReal (max (fluxS aDot bDot (c τ) p.1) 0)
            else 0)) ≤
          ∑' pb : Omega × Bool, U pb.1 pb.2 ^ (1 / 2 : ℝ) * V pb.1 pb.2 ^ (1 / 2 : ℝ) := by
        rw [tsum_prod (f := fun p b_fl ↦ U p b_fl ^ (1 / 2 : ℝ) * V p b_fl ^ (1 / 2 : ℝ))]
        refine tsum_le_tsum fun p ↦ ?_
        rw [tsum_fintype, Fintype.sum_bool]
        by_cases hge : N ≤ p.1.1 + p.1.2 + 1
        · simp only [U, V, hge, ↓reduceIte, Bool.false_eq_true, fluxR_apply, fluxS_apply]
          obtain ⟨_, _, hbR, hbS⟩ := hRates p.1 p.2
          exact add_le_add
            (ofReal_max_sub_zero_le_sqrt_logDissKernel
              (mul_nonneg hbR (hcτ.nonneg (succ_fst_mem_Omega p.1))))
            (ofReal_max_sub_zero_le_sqrt_logDissKernel
              (mul_nonneg hbS (hcτ.nonneg (succ_snd_mem_Omega p.1))))
        · simp [U, V, hge]
      have hU_le : (∑' pb : Omega × Bool, U pb.1 pb.2) ≤ dissipation a aDot b bDot (c τ) := by
        rw [tsum_prod, dissipation_def]
        refine tsum_le_tsum fun p ↦ ?_
        rw [tsum_fintype, Fintype.sum_bool]
        by_cases hge : N ≤ p.1.1 + p.1.2 + 1 <;> simp [U, hge]
      have hV_le : (∑' pb : Omega × Bool, V pb.1 pb.2) ≤ ENNReal.ofReal (S_N * M₀ ^ 2) := by
        rw [tsum_prod]
        have hV_term : ∀ p : Omega, (∑' b_fl : Bool, V p b_fl) ≤
            ENNReal.ofReal (S_N * M₀ * (((p.1.1 + p.1.2 : ℕ) : ℝ) * c τ p.1)) := fun p ↦ by
          rw [tsum_fintype, Fintype.sum_bool]
          by_cases hge : N ≤ p.1.1 + p.1.2 + 1
          · simp only [V, hge, ↓reduceIte, Bool.false_eq_true]
            obtain ⟨ha0, haDot0, _, _⟩ := hRates p.1 p.2
            have hc10 := hcτ.nonneg one_zero_mem_Omega
            have hc01 := hcτ.nonneg zero_one_mem_Omega
            have hcp := hcτ.nonneg p.2
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hmax := max_div_le_tailCoagSup hCoag p.2 hge
            have hn_pos : (0 : ℝ) < ((p.1.1 + p.1.2 : ℕ) : ℝ) := by
              exact_mod_cast (mem_Omega_iff.mp p.2)
            have ha_le : a p.1 ≤ S_N * ((p.1.1 + p.1.2 : ℕ) : ℝ) :=
              (div_le_iff₀ hn_pos).mp ((le_max_left _ _).trans hmax)
            have haDot_le : aDot p.1 ≤ S_N * ((p.1.1 + p.1.2 : ℕ) : ℝ) :=
              (div_le_iff₀ hn_pos).mp ((le_max_right _ _).trans hmax)
            nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le hc10) hcp,
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haDot_le hc01) hcp,
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmon_sum hSN_nn)
                (mul_nonneg hn_pos.le hcp)]
          · simp [V, hge]
        refine (tsum_le_tsum hV_term).trans_eq ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun p ↦ mul_nonneg (mul_nonneg hSN_nn hM₀_nn)
              (mul_nonneg (Nat.cast_nonneg _) (hcτ.nonneg p.2)))
            (hcτ.summable_weighted.mul_left (S_N * M₀)), tsum_mul_left]
        have htsum_w : (∑' p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c τ p.1) = M₀ := by
          rw [← hbdτ, bdNorm_def]
          exact tsum_congr fun p ↦ by rw [abs_of_nonneg (hcτ.nonneg p.2)]
        rw [htsum_w]; congr 1; ring
      have hV_rpow : (ENNReal.ofReal (S_N * M₀ ^ 2)) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal M₀ * ENNReal.ofReal (Real.sqrt S_N) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul hSN_nn, Real.sqrt_sq hM₀_nn, mul_comm,
          ENNReal.ofReal_mul hM₀_nn]
      have hcs := (hpt_cs.trans (tsum_omega_bool_sqrt_mul_sqrt_le U V)).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow hU_le (by norm_num))
          (ENNReal.rpow_le_rpow hV_le (by norm_num)))
      refine (hofReal_tsum.trans (mul_le_mul_right hcs _)).trans_eq ?_
      rw [hV_rpow, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; ac_rfl
    have hlint_le := MeasureTheory.lintegral_mono_ae hae_ptwise
    rw [MeasureTheory.lintegral_const_mul'' _
      ((hSol.aemeasurable_dissipation_Icc ht₁ ht₂).pow_const (1 / 2 : ℝ))] at hlint_le
    have hcs_time : (∫⁻ τ in Set.Icc t₁ t₂, (dissipation a aDot b bDot (c τ)) ^ (1 / 2 : ℝ)) ≤
        (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Real.sqrt (t₂ - t₁)) := by
      have hholder := ENNReal.lintegral_mul_norm_pow_le
        (μ := MeasureTheory.volume.restrict (Set.Icc t₁ t₂))
        (hSol.aemeasurable_dissipation_Icc ht₁ ht₂) aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have hvol : (∫⁻ _ in Set.Icc t₁ t₂, (1 : ℝ≥0∞)) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (Real.sqrt (t₂ - t₁)) := by
        rw [MeasureTheory.setLIntegral_one, Real.volume_Icc,
          ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr ht₁₂) (by norm_num), Real.sqrt_eq_rpow]
      simpa only [ENNReal.one_rpow, mul_one, hvol] using hholder
    refine (hlint_le.trans (mul_le_mul_right hcs_time _)).trans_eq ?_
    rw [Real.sqrt_mul (sub_nonneg.mpr ht₁₂) S_N, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; ac_rfl

/-- **Timescale tail-transfer inequality (Lebesgue-integral form)**: when
$\int_{[t_1, t_2]} D(c(\tau))\,\mathrm{d}\tau < \infty$, the tail cluster mass above $3N$ at $t_2$
is bounded by the tail cluster mass above $N$ at $t_1$ plus
$2(\rho(c^0) + \sigma(c^0)) \sqrt{\int_{[t_1,t_2]} D(c(\tau))\,\mathrm{d}\tau}\,
\sqrt{(t_2 - t_1)\,\mathrm{tailCoagSup}(a, \dot{a}, N)}$. -/
theorem timescale {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hSol : IsMildSolution a aDot b bDot T c0 c)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ∈ timeDom T)
    {N : ℕ} (hN : 1 ≤ N)
    (hFin : ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≠ ⊤) :
    tailMass (3 * N) (c t₂) ≤ tailMass N (c t₁) +
      2 * (typeIMass c0 + typeIIMass c0) *
        Real.sqrt ((∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)).toReal) *
        Real.sqrt ((t₂ - t₁) * tailCoagSup a aDot N) := by
  have henn := timescale_ennreal hCoag hb hSol ht₁ ht₁₂ ht₂ hN
  have hc0 := hSol.inXPlus_init
  have hc_t₁ := (isMildSolution_def.mp hSol).2.1 t₁ (Icc_subset_timeDom ht₂ ⟨ht₁, ht₁₂⟩)
  have hM₀_nn : 0 ≤ 2 * (typeIMass c0 + typeIIMass c0) :=
    mul_nonneg (by norm_num) (add_nonneg (typeIMass_nonneg hc0) (typeIIMass_nonneg hc0))
  have hrpow_eq : (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal
        (Real.sqrt ((∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)).toReal)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hFin]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.sqrt_eq_rpow]
  rw [hrpow_eq, ← ENNReal.ofReal_mul hM₀_nn,
    ← ENNReal.ofReal_mul (mul_nonneg hM₀_nn (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_add (tailMass_nonneg hc_t₁ N)
      (mul_nonneg (mul_nonneg hM₀_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))] at henn
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (tailMass_nonneg hc_t₁ N)
      (mul_nonneg (mul_nonneg hM₀_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))).mp henn

/-- **Timescale tail-transfer inequality (Bochner interval-integral form)**: variant of
`timescale` written in terms of the real interval integral
$\int_{t_1}^{t_2} (D(c(\tau))).\mathrm{toReal}\,\mathrm{d}\tau$. -/
theorem timescale_intervalIntegral {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hSol : IsMildSolution a aDot b bDot T c0 c)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ∈ timeDom T)
    {N : ℕ} (hN : 1 ≤ N)
    (hFin : ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≠ ⊤) :
    tailMass (3 * N) (c t₂) ≤ tailMass N (c t₁) +
      2 * (typeIMass c0 + typeIIMass c0) *
        Real.sqrt (∫ τ in t₁..t₂, (dissipation a aDot b bDot (c τ)).toReal) *
        Real.sqrt ((t₂ - t₁) * tailCoagSup a aDot N) := by
  have hbase := timescale hCoag hb hSol ht₁ ht₁₂ ht₂ hN hFin
  have hint_eq : (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)).toReal =
      ∫ τ in t₁..t₂, (dissipation a aDot b bDot (c τ)).toReal := by
    rw [← MeasureTheory.integral_toReal (hSol.aemeasurable_dissipation_Icc ht₁ ht₂)
        (MeasureTheory.ae_lt_top' (hSol.aemeasurable_dissipation_Icc ht₁ ht₂) hFin),
      MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht₁₂]
  rwa [hint_eq] at hbase

end Papers.arxiv_2609_29891
