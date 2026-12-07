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

public import Papers.arxiv_2609_29891.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Free Energy Continuity, Relative Entropy Identities, and Steady-State Selection

This module establishes summability and continuity properties of the free energy $V(c)$, exact
identities connecting $V(c)$ and relative entropy $H[c \mid \bar{c}^{z,w}]$, and existence and
uniqueness of the steady-state parameter pair $(z, w) \in \mathcal{E}$ selected by the variational
inequality for prescribed initial masses $(\rho, \sigma) \in (0, \infty)^2$, all under standard
Lean axioms.

## Main declarations

* `HasRootBounds.exists_geom_bounds`, `HasRootBounds.exists_abs_log_le`: global geometric bounds
  $q_1^{r+s} \le Q_{r,s} \le q_2^{r+s}$ and linear logarithmic bound $|\ln Q_{r,s}| \le C (r + s)$
  on $\Omega$.
* `InXPlus.tendsto_tailMass_zero`: vanishing tail cluster mass $\mathrm{tailMass}_M(c) \to 0$ as
  $M \to \infty$ for $c \in X^+$.
* `summable_freeEnergy_term`: summability of $c_{r,s}(\ln(c_{r,s}/Q_{r,s}) - 1)$ on $\Omega$ for
  $c \in X^+$ under root bounds on $Q$.
* `tendsto_freeEnergy_of_uniform_tail`, `tendsto_freeEnergy_of_bdNorm`: continuity of `freeEnergy`
  under pointwise convergence with uniformly small tail mass, and under `bdNorm` convergence.
* `summable_relEntropy_equil`, `relEntropy_nonneg`, `relEntropyOn_nonneg`,
  `relEntropy_equil_eq`, `relEntropyOn_sub_relEntropyOn`: summability, non-negativity, free-energy
  decomposition of $H[c \mid \bar{c}^{z,w}]$, and finite-set Bregman difference identity.
* `IsSteadyStateLimit.masses_le`, `steadyStateLimit`: component mass bounds
  $\rho(\bar{c}^{z,w}) \le \rho$, $\sigma(\bar{c}^{z,w}) \le \sigma$ and unique existence of
  $(z, w) \in \mathcal{E}$ satisfying `IsSteadyStateLimit Q ρ σ z w`.

## Source correspondence

* Free energy $V(c)$, equilibria $\bar{c}^{z,w}$, region of existence $\mathcal{E}$, and relative
  entropy $H[c \mid \bar{c}^{z,w}]$: `Introduction.tex` §1.3–1.4,
  `definitions/regionOfExistence.tex`, `definitions/relativeEntropy.tex`.
* Steady-state selection (`steadyStateLimit`, Theorem 1.5, Equation `(1.10)`):
  `Introduction.tex` lines 111–116.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open Filter Topology

namespace Papers.arxiv_2609_29891

/-! ### Level Summation, Tail Mass, and Root-Bound Consequences -/

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Decomposition of a finite sum over `omegaLe N` into homogeneous slices `omegaEq n` for
$1 \le n \le N$. -/
lemma sum_omegaLe_eq_sum_Icc_omegaEq {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ omegaLe N, f p = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ omegaEq n, f p := by
  have hbij : omegaLe N = (Finset.Icc 1 N).biUnion omegaEq := by
    ext p; simp only [mem_omegaLe_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_omegaEq_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨p.1 + p.2, ⟨h1, h2⟩, rfl⟩,
      fun ⟨n, ⟨h1, h2⟩, hn⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hbij, Finset.sum_biUnion]
  intro n _ m _ hnm
  refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hnm ?_
  rw [mem_omegaEq_iff] at hp1 hp2; omega

/-- A non-negative radially indexed family $g(r + s)$ on $\Omega$ is summable whenever
$\sum_{n=0}^\infty (n + 1) g(n)$ converges. -/
lemma summable_omega_of_radial {g : ℕ → ℝ} (hg_nn : ∀ n, 1 ≤ n → 0 ≤ g n)
    (hg_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * g n)) :
    Summable (fun p : Omega ↦ g (p.1.1 + p.1.2)) := by
  let g' : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * g (if n = 0 then 1 else n)
  have hterm_nn : ∀ n : ℕ, 0 ≤ g' n := fun n ↦ by
    dsimp [g']; split_ifs <;> exact mul_nonneg (Nat.cast_nonneg _) (hg_nn _ (by omega))
  have hg_sum' : Summable g' := (summable_nat_add_iff 1).mp <|
    ((summable_nat_add_iff 1).mpr hg_sum).congr fun n ↦ by simp [g']
  refine summable_of_sum_le (fun p ↦ hg_nn _ p.2) (c := ∑' n, g' n) fun S ↦ ?_
  let N := S.sup (fun p ↦ p.1.1 + p.1.2)
  have hsub : S ⊆ omegaSubFinset N := fun p hp ↦
    mem_omegaSubFinset_iff.mpr (Finset.le_sup (f := fun q : Omega ↦ q.1.1 + q.1.2) hp)
  have hslice : ∑ p ∈ omegaLe N, g (p.1 + p.2) = ∑ n ∈ Finset.Icc 1 N, g' n := by
    rw [sum_omegaLe_eq_sum_Icc_omegaEq]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [sum_omegaEq, Finset.sum_congr rfl (g := fun _ ↦ g n) (fun r hr ↦ congrArg g
      (by have := Finset.mem_range.mp hr; omega)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    simp [g', hn0]
  calc
    ∑ p ∈ S, g (p.1.1 + p.1.2) ≤ ∑ p ∈ omegaSubFinset N, g (p.1.1 + p.1.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hg_nn _ p.2
    _ = ∑ n ∈ Finset.Icc 1 N, g' n :=
      (sum_omegaSubFinset N (fun q ↦ g (q.1 + q.2))).trans hslice
    _ ≤ ∑' n, g' n := hg_sum'.sum_le_tsum (Finset.Icc 1 N) fun n _ ↦ hterm_nn n

private lemma summable_inv_cube_omega :
    Summable (fun p : Omega ↦ (1 : ℝ) / ((p.1.1 + p.1.2 : ℕ) : ℝ) ^ 3) := by
  refine summable_omega_of_radial (g := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 3)
    (fun n _ ↦ by positivity) ?_
  have hsq : Summable (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2
  refine (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hsq)
  have hle : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    push_cast; linarith
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    ((n + 1 + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 3)
        ≤ (2 * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hle (by positivity)
    _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hne]

/-- Under `HasRootBounds Q`, there exist uniform positive constants $q_1 \le 1 \le q_2$ bounding
$q_1^{r+s} \le Q_{r,s} \le q_2^{r+s}$ on all of $\Omega$. -/
theorem HasRootBounds.exists_geom_bounds {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) :
    ∃ q₁ q₂ : ℝ, 0 < q₁ ∧ q₁ ≤ 1 ∧ 1 ≤ q₂ ∧
      ∀ p ∈ Omega, q₁ ^ (p.1 + p.2) ≤ Q p ∧ Q p ≤ q₂ ^ (p.1 + p.2) := by
  rw [hasRootBounds_def] at hQ
  obtain ⟨hQpos, ⟨qMin, hqMin, N₁, hN₁⟩, ⟨qMax, hqMax, N₂, hN₂⟩⟩ := hQ
  let N := max 1 (max N₁ N₂)
  have hne : (omegaLe N).Nonempty := ⟨(1, 0), mem_omegaLe_iff.mpr ⟨by omega, by omega⟩⟩
  let rootFn : (ℕ × ℕ) → ℝ := fun p ↦ Q p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))
  let q₁ := min (min qMin 1) ((omegaLe N).inf' hne rootFn)
  let q₂ := max (max qMax 1) ((omegaLe N).sup' hne rootFn)
  have hq₁_pos : 0 < q₁ := lt_min (lt_min hqMin zero_lt_one)
    ((Finset.lt_inf'_iff hne).mpr fun p hp ↦
      Real.rpow_pos_of_pos (hQpos p (mem_Omega_of_mem_omegaLe hp)) _)
  refine ⟨q₁, q₂, hq₁_pos, (min_le_left _ _).trans (min_le_right _ _),
    (le_max_right qMax 1).trans (le_max_left _ _), fun p hp ↦ ?_⟩
  have hn_pos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (mem_Omega_iff.mp hp)
  have hQp_pos : 0 < Q p := hQpos p hp
  have hrpow_id : rootFn p ^ (p.1 + p.2) = Q p := by
    dsimp [rootFn]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQp_pos.le, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one]
  have hlo : q₁ ≤ rootFn p := by
    by_cases hle : p.1 + p.2 ≤ N
    · exact (min_le_right _ _).trans (Finset.inf'_le rootFn (mem_omegaLe_iff.mpr ⟨hp, hle⟩))
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hN₁ p hp (by omega))
  have hhi : rootFn p ≤ q₂ := by
    by_cases hle : p.1 + p.2 ≤ N
    · exact (Finset.le_sup' rootFn (mem_omegaLe_iff.mpr ⟨hp, hle⟩)).trans (le_max_right _ _)
    · exact (hN₂ p hp (by omega)).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨hrpow_id ▸ pow_le_pow_left₀ hq₁_pos.le hlo _,
    hrpow_id ▸ pow_le_pow_left₀ (Real.rpow_nonneg hQp_pos.le _) hhi _⟩

/-- Under `HasRootBounds Q`, $|\ln Q_{r,s}|$ grows at most linearly in $r + s$ on $\Omega$. -/
theorem HasRootBounds.exists_abs_log_le {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Omega, |Real.log (Q p)| ≤ C * ((p.1 + p.2 : ℕ) : ℝ) := by
  obtain ⟨q₁, q₂, hq₁, _, _, hbd⟩ := hQ.exists_geom_bounds
  let C := max |Real.log q₁| |Real.log q₂|
  refine ⟨C, le_max_of_le_left (abs_nonneg _), fun p hp ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd p hp
  have hQp : 0 < Q p := (pow_pos hq₁ _).trans_le hlo
  have hlog_lo : ((p.1 + p.2 : ℕ) : ℝ) * Real.log q₁ ≤ Real.log (Q p) := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hq₁ _) hlo
  have hlog_hi : Real.log (Q p) ≤ ((p.1 + p.2 : ℕ) : ℝ) * Real.log q₂ := by
    rw [← Real.log_pow]; exact Real.log_le_log hQp hhi
  have hc1 : |Real.log q₁| * ((p.1 + p.2 : ℕ) : ℝ) ≤ C * ((p.1 + p.2 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have hc2 : |Real.log q₂| * ((p.1 + p.2 : ℕ) : ℝ) ≤ C * ((p.1 + p.2 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  have hl1 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log q₁)) (Nat.cast_nonneg (p.1 + p.2))
  have hl2 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log q₂)) (Nat.cast_nonneg (p.1 + p.2))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Non-negativity of `tailMass M c` for $c \in X^+$. -/
lemma InXPlus.tailMass_nonneg {c : ℕ × ℕ → ℝ} (hc : InXPlus c) (M : ℕ) : 0 ≤ tailMass M c := by
  rw [tailMass_def]; exact tsum_nonneg fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc.nonneg p.2.1)

/-- Monotonicity of `tailMass M c` in the cutoff $M$ for $c \in X^+$. -/
lemma InXPlus.tailMass_anti {c : ℕ × ℕ → ℝ} (hc : InXPlus c) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    tailMass M₂ c ≤ tailMass M₁ c := by
  have h01 : tailMass 0 c = tailMass 1 c := by
    rw [tailMass_def, tailMass_def]
    let e : {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ 0 ≤ p.1 + p.2} ≃
        {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ 1 ≤ p.1 + p.2} :=
      { toFun := fun q ↦ ⟨q.1, q.2.1, q.2.1⟩
        invFun := fun q ↦ ⟨q.1, q.2.1, by omega⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    exact e.tsum_eq (fun q ↦ ((q.1.1 + q.1.2 : ℕ) : ℝ) * c q.1)
  have hsucc : ∀ K, tailMass (K + 1) c = bdNorm c - (typeIMassTrunc K c + typeIIMassTrunc K c) :=
    fun K ↦ by linarith [bdNorm_eq_trunc_add_tail hc K]
  have hmono : ∀ {A B}, A ≤ B →
      typeIMassTrunc A c + typeIIMassTrunc A c ≤ typeIMassTrunc B c + typeIIMassTrunc B c := by
    intro A B hAB
    have hsub : omegaLe A ⊆ omegaLe B := fun p hp ↦
      mem_omegaLe_iff.mpr ⟨(mem_omegaLe_iff.mp hp).1, (mem_omegaLe_iff.mp hp).2.trans hAB⟩
    rw [typeIMassTrunc_def, typeIIMassTrunc_def, typeIMassTrunc_def, typeIIMassTrunc_def,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc.nonneg (mem_Omega_of_mem_omegaLe hp)))
        (mul_nonneg (Nat.cast_nonneg _) (hc.nonneg (mem_Omega_of_mem_omegaLe hp)))
  rcases M₁ with _ | K₁ <;> rcases M₂ with _ | K₂
  · exact le_rfl
  · rw [h01, hsucc 0, hsucc K₂]; linarith [hmono (Nat.zero_le K₂)]
  · omega
  · rw [hsucc K₁, hsucc K₂]; linarith [hmono (by omega : K₁ ≤ K₂)]

private lemma tendsto_tsum_compl_omegaSubFinset {f : Omega → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)}, f p.1)
      atTop (nhds 0) := by
  have hfin : Tendsto (fun N : ℕ ↦ ∑ p ∈ omegaSubFinset N, f p) atTop (nhds (∑' p, f p)) :=
    hf.hasSum.comp <| tendsto_atTop_finset_of_monotone
      (fun _ _ hAB _ hp ↦ mem_omegaSubFinset_iff.mpr ((mem_omegaSubFinset_iff.mp hp).trans hAB))
      (fun p ↦ ⟨p.1.1 + p.1.2, mem_omegaSubFinset_iff.mpr le_rfl⟩)
  have heq : (fun N : ℕ ↦ ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)}, f p.1) =
      fun N : ℕ ↦ (∑' p, f p) - ∑ p ∈ omegaSubFinset N, f p := by
    ext N
    exact eq_sub_of_add_eq' (hf.sum_add_tsum_compl (s := omegaSubFinset N))
  rw [heq, ← sub_self (∑' p, f p)]
  exact tendsto_const_nhds.sub hfin

/-- For $c \in X^+$, the tail cluster mass `tailMass M c` converges to $0$ as $M \to \infty$. -/
theorem InXPlus.tendsto_tailMass_zero {c : ℕ × ℕ → ℝ} (hc : InXPlus c) :
    Tendsto (fun M ↦ tailMass M c) atTop (nhds 0) := by
  have hsucc : Tendsto (fun N : ℕ ↦ tailMass (N + 1) c) atTop (nhds 0) := by
    refine (tendsto_tsum_compl_omegaSubFinset hc.summable_weighted).congr fun N ↦ ?_
    rw [tailMass_def]
    let e : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)} ≃
        {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ N + 1 ≤ p.1 + p.2} :=
      { toFun := fun q ↦ ⟨q.1.1, q.1.2, by
          have hq : ¬ q.1.1.1 + q.1.1.2 ≤ N := by simpa using q.2
          omega⟩
        invFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, by
          simp only [Finset.mem_coe, mem_omegaSubFinset_iff]; omega⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    exact e.tsum_eq (fun q ↦ ((q.1.1 + q.1.2 : ℕ) : ℝ) * c q.1)
  rw [Metric.tendsto_atTop] at hsucc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsucc ε hε
  refine ⟨N + 1, fun M hM ↦ ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  exact hN K (by omega)

/-! ### Free Energy Summability and Continuity -/

private lemma abs_mul_log_le_weighted {x B : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hxB : x ≤ B) (hn : 1 ≤ n) :
    |x * Real.log x| ≤ max B 6 * ((n : ℝ) * x) + 2 * (1 / (n : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB0 : 0 ≤ max B 6 := le_trans (by norm_num : (0 : ℝ) ≤ 6) (le_max_right B 6)
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp only [zero_mul, abs_zero, mul_zero, zero_add]; positivity
  · by_cases hx1 : x ≤ 1
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx_pos.le (Real.log_nonpos hx_pos.le hx1))]
      by_cases hsmall : x ≤ 1 / (n : ℝ) ^ 6
      · have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
        have hlog_sq : -(1 / 2) * Real.log x ≤ (Real.sqrt x)⁻¹ := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
          rw [Real.log_inv, Real.log_sqrt hx_pos.le] at h1; linarith
        have hmul_sq : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
          have h2 := mul_le_mul_of_nonneg_left hlog_sq (show 0 ≤ 2 * x by positivity)
          have hid : 2 * x * (Real.sqrt x)⁻¹ = 2 * Real.sqrt x := by
            calc 2 * x * (Real.sqrt x)⁻¹ = 2 * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
                  rw [Real.mul_self_sqrt hx_pos.le]
              _ = 2 * Real.sqrt x := by field_simp [hsq_pos.ne']
          linarith
        have hsq_le : Real.sqrt x ≤ 1 / (n : ℝ) ^ 3 := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 3)]
          exact Real.sqrt_le_sqrt (by convert hsmall using 1; ring)
        have hnn : 0 ≤ max B 6 * ((n : ℝ) * x) := by positivity
        linarith
      · push Not at hsmall
        have hinv_le : x⁻¹ ≤ (n : ℝ) ^ 6 := by
          rw [one_div] at hsmall
          have hlt := (inv_lt_inv₀ hx_pos (inv_pos.mpr (by positivity))).mpr hsmall
          rw [inv_inv] at hlt; exact hlt.le
        have hlog_inv : -Real.log x ≤ 6 * (n : ℝ) := by
          rw [← Real.log_inv]
          calc Real.log x⁻¹ ≤ Real.log ((n : ℝ) ^ 6) :=
                Real.log_le_log (inv_pos.mpr hx_pos) hinv_le
            _ = 6 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
            _ ≤ 6 * (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
        have h1 : -(x * Real.log x) ≤ 6 * ((n : ℝ) * x) := by
          have := mul_le_mul_of_nonneg_left hlog_inv hx_pos.le; linarith
        have h2 : 6 * ((n : ℝ) * x) ≤ max B 6 * ((n : ℝ) * x) :=
          mul_le_mul_of_nonneg_right (le_max_right B 6) (by positivity)
        have hcube : 0 ≤ 2 * (1 / (n : ℝ) ^ 3) := by positivity
        linarith
    · push Not at hx1
      rw [abs_of_nonneg (mul_nonneg hx_pos.le (Real.log_nonneg hx1.le))]
      have hlog_B : Real.log x ≤ max B 6 * (n : ℝ) := by
        calc Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
          _ ≤ max B 6 * 1 := by linarith [le_max_left B 6]
          _ ≤ max B 6 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 hB0
      have h1 := mul_le_mul_of_nonneg_left hlog_B hx_pos.le
      have hcube : 0 ≤ 2 * (1 / (n : ℝ) ^ 3) := by positivity
      linarith

private lemma abs_freeEnergy_term_le {Q : ℕ × ℕ → ℝ} {C B : ℝ}
    (hQpos : ∀ p ∈ Omega, 0 < Q p)
    (hQlog : ∀ p ∈ Omega, |Real.log (Q p)| ≤ C * ((p.1 + p.2 : ℕ) : ℝ))
    {c : ℕ × ℕ → ℝ} (hc : InXPlus c) (hB : bdNorm c ≤ B) (p : Omega) :
    |c p.1 * (Real.log (c p.1 / Q p.1) - 1)| ≤
      (max B 6 + C + 1) * (((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1) +
        2 * (1 / ((p.1.1 + p.1.2 : ℕ) : ℝ) ^ 3) := by
  have hcp_nn : 0 ≤ c p.1 := hc.nonneg p.2
  have hn1 : (1 : ℝ) ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) := by exact_mod_cast p.2
  have hcp_B : c p.1 ≤ B := by
    linarith [weighted_le_bdNorm hc p.2,
      show c p.1 ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1 by nlinarith]
  rcases hcp_nn.eq_or_lt with h0 | hcp_pos
  · rw [← h0]; simp only [zero_mul, abs_zero, mul_zero, zero_add]; positivity
  · have hQp_pos : 0 < Q p.1 := hQpos p.1 p.2
    have hsplit : c p.1 * (Real.log (c p.1 / Q p.1) - 1) =
        c p.1 * Real.log (c p.1) - c p.1 * Real.log (Q p.1) - c p.1 := by
      rw [Real.log_div hcp_pos.ne' hQp_pos.ne']; ring
    rw [hsplit]
    have h1 := abs_mul_log_le_weighted hcp_nn hcp_B p.2
    have h2 : |c p.1 * Real.log (Q p.1)| ≤ C * (((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1) := by
      rw [abs_mul, abs_of_nonneg hcp_nn]
      linarith [mul_le_mul_of_nonneg_left (hQlog p.1 p.2) hcp_nn]
    have h3 : |c p.1| ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1 := by rw [abs_of_nonneg hcp_nn]; nlinarith
    have htri := abs_sub (c p.1 * Real.log (c p.1) - c p.1 * Real.log (Q p.1)) (c p.1)
    have htri2 := abs_sub (c p.1 * Real.log (c p.1)) (c p.1 * Real.log (Q p.1))
    linarith

/-- Summability of the free energy summand $c_{r,s}(\ln(c_{r,s}/Q_{r,s}) - 1)$ on $\Omega$ for
any $c \in X^+$ under `HasRootBounds Q`. -/
theorem summable_freeEnergy_term {Q c : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) (hc : InXPlus c) :
    Summable (fun p : Omega ↦ c p.1 * (Real.log (c p.1 / Q p.1) - 1)) := by
  obtain ⟨C, _, hQlog⟩ := hQ.exists_abs_log_le
  have hQpos := (hasRootBounds_def.mp hQ).1
  have hdom := (hc.summable_weighted.mul_left (max (bdNorm c) 6 + C + 1)).add
    (summable_inv_cube_omega.mul_left 2)
  exact Summable.of_norm_bounded hdom fun p ↦ by
    rw [Real.norm_eq_abs]; exact abs_freeEnergy_term_le hQpos hQlog hc le_rfl p

private lemma continuous_freeEnergy_scalar {q : ℝ} (hq : 0 < q) :
    Continuous (fun x : ℝ ↦ x * (Real.log (x / q) - 1)) := by
  have heq : (fun x : ℝ ↦ x * (Real.log (x / q) - 1)) =
      fun x : ℝ ↦ q * ((x / q) * Real.log (x / q)) - x := by
    ext x; by_cases hx : x = 0; · subst hx; simp
    · field_simp [hq.ne', hx]
  rw [heq]
  exact (continuous_const.mul (Real.Continuous.mul_log (continuous_id.div_const q))).sub
    continuous_id

/-- Continuity of `freeEnergy Q` along sequences in $X^+$ converging pointwise on $\Omega$ with
uniformly vanishing tail mass. -/
theorem tendsto_freeEnergy_of_uniform_tail {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q)
    {cSeq : ℕ → ℕ × ℕ → ℝ} {c : ℕ × ℕ → ℝ}
    (hcSeq : ∀ k, InXPlus (cSeq k)) (hc : InXPlus c)
    (hpt : ∀ p ∈ Omega, Tendsto (fun k ↦ cSeq k p) atTop (nhds (c p)))
    (htail : ∀ ε > 0, ∃ M : ℕ, ∀ k, tailMass M (cSeq k) ≤ ε) :
    Tendsto (fun k ↦ freeEnergy Q (cSeq k)) atTop (nhds (freeEnergy Q c)) := by
  obtain ⟨C, hC0, hQlog⟩ := hQ.exists_abs_log_le
  have hQpos := (hasRootBounds_def.mp hQ).1
  obtain ⟨M₀, hM₀⟩ := htail 1 zero_lt_one
  have htrunc_conv : Tendsto (fun k ↦ typeIMassTrunc M₀ (cSeq k) + typeIIMassTrunc M₀ (cSeq k))
      atTop (nhds (typeIMassTrunc M₀ c + typeIIMassTrunc M₀ c)) := by
    simp only [typeIMassTrunc_def, typeIIMassTrunc_def]
    exact (tendsto_sum_finset fun p hp ↦ tendsto_const_nhds.mul
      (hpt p (mem_Omega_of_mem_omegaLe hp))).add
      (tendsto_sum_finset fun p hp ↦ tendsto_const_nhds.mul (hpt p (mem_Omega_of_mem_omegaLe hp)))
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htrunc_conv 1 zero_lt_one
  let B₀ := typeIMassTrunc M₀ c + typeIIMassTrunc M₀ c + 2
  let B := max (bdNorm c) ((Finset.range (K₀ + 1)).sup' ⟨0, by simp⟩
    (fun k ↦ bdNorm (cSeq k)) ⊔ B₀)
  have hB_c : bdNorm c ≤ B := le_max_left _ _
  have hB_seq : ∀ k, bdNorm (cSeq k) ≤ B := fun k ↦ by
    by_cases hk : k < K₀ + 1
    · exact (Finset.le_sup' (fun j ↦ bdNorm (cSeq j)) (Finset.mem_range.mpr hk)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hd := hK₀ k (by omega); rw [Real.dist_eq] at hd
      have hbd := bdNorm_eq_trunc_add_tail (hcSeq k) M₀
      have ht1 := ((hcSeq k).tailMass_anti (by omega : M₀ ≤ M₀ + 1)).trans (hM₀ k)
      have hle_B₀ : bdNorm (cSeq k) ≤ B₀ := by dsimp [B₀]; linarith [abs_lt.mp hd]
      exact hle_B₀.trans ((le_max_right _ _).trans (le_max_right _ _))
  let L := max B 6 + C + 1
  have hL_pos : 0 < L := by
    have : (0 : ℝ) ≤ max B 6 := le_trans (by norm_num : (0 : ℝ) ≤ 6) (le_max_right B 6)
    dsimp [L]; linarith
  have hcube_tail := tendsto_tsum_compl_omegaSubFinset (summable_inv_cube_omega.mul_left 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := htail (ε / (8 * L)) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hc.tendsto_tailMass_zero (ε / (8 * L)) (by positivity)
  obtain ⟨M₃, hM₃⟩ := Metric.tendsto_atTop.mp hcube_tail (ε / 8) (by positivity)
  let N := max M₁ (max M₂ M₃)
  have htail_est : ∀ d : ℕ × ℕ → ℝ, InXPlus d → bdNorm d ≤ B →
      |∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
        d p.1.1 * (Real.log (d p.1.1 / Q p.1.1) - 1)| ≤
      L * tailMass (N + 1) d +
        ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
          2 * (1 / ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) ^ 3) := by
    intro d hd hdB
    have hsum_d : Summable (fun p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)} ↦
        d p.1.1 * (Real.log (d p.1.1 / Q p.1.1) - 1)) :=
      ((summable_freeEnergy_term hQ hd).comp_injective Subtype.val_injective).congr fun _ ↦ rfl
    have hsum_w : Summable (fun p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)} ↦
        L * (((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * d p.1.1)) :=
      ((hd.summable_weighted.mul_left L).comp_injective Subtype.val_injective).congr fun _ ↦ rfl
    have hsum_c : Summable (fun p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)} ↦
        2 * (1 / ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) ^ 3)) :=
      ((summable_inv_cube_omega.mul_left 2).comp_injective Subtype.val_injective).congr
        fun _ ↦ rfl
    have hle1 : |∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
        d p.1.1 * (Real.log (d p.1.1 / Q p.1.1) - 1)| ≤
        ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
          |d p.1.1 * (Real.log (d p.1.1 / Q p.1.1) - 1)| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_d.norm
    have hle2 : ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
        |d p.1.1 * (Real.log (d p.1.1 / Q p.1.1) - 1)| ≤
        (∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
          L * (((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * d p.1.1)) +
        ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
          2 * (1 / ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) ^ 3) := by
      rw [← hsum_w.tsum_add hsum_c]
      exact hsum_d.abs.tsum_le_tsum (fun p ↦ abs_freeEnergy_term_le hQpos hQlog hd hdB p.1)
        (hsum_w.add hsum_c)
    have htail_eq : ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
        L * (((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) * d p.1.1) = L * tailMass (N + 1) d := by
      rw [tsum_mul_left, tailMass_def]; congr 1
      let e : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)} ≃
          {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ N + 1 ≤ p.1 + p.2} :=
        { toFun := fun q ↦ ⟨q.1.1, q.1.2, by
            have hq : ¬ q.1.1.1 + q.1.1.2 ≤ N := by simpa using q.2
            omega⟩
          invFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, by
            simp only [Finset.mem_coe, mem_omegaSubFinset_iff]; omega⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      exact e.tsum_eq (fun q ↦ ((q.1.1 + q.1.2 : ℕ) : ℝ) * d q.1)
    linarith
  have hhead_conv : Tendsto (fun k ↦ ∑ p ∈ omegaSubFinset N,
      cSeq k p.1 * (Real.log (cSeq k p.1 / Q p.1) - 1)) atTop
      (nhds (∑ p ∈ omegaSubFinset N, c p.1 * (Real.log (c p.1 / Q p.1) - 1))) :=
    tendsto_sum_finset fun p _ ↦
      (continuous_freeEnergy_scalar (hQpos p.1 p.2)).continuousAt.tendsto.comp (hpt p.1 p.2)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hhead_conv (ε / 4) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsplit_k : freeEnergy Q (cSeq k) =
      (∑ p ∈ omegaSubFinset N, cSeq k p.1 * (Real.log (cSeq k p.1 / Q p.1) - 1)) +
        ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
          cSeq k p.1.1 * (Real.log (cSeq k p.1.1 / Q p.1.1) - 1) := by
    rw [freeEnergy_def]
    exact ((summable_freeEnergy_term hQ (hcSeq k)).sum_add_tsum_compl (s := omegaSubFinset N)).symm
  have hsplit_c : freeEnergy Q c =
      (∑ p ∈ omegaSubFinset N, c p.1 * (Real.log (c p.1 / Q p.1) - 1)) +
        ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
          c p.1.1 * (Real.log (c p.1.1 / Q p.1.1) - 1) := by
    rw [freeEnergy_def]
    exact ((summable_freeEnergy_term hQ hc).sum_add_tsum_compl (s := omegaSubFinset N)).symm
  have hhd := hK k hk; rw [Real.dist_eq] at hhd ⊢
  have htk := htail_est (cSeq k) (hcSeq k) (hB_seq k)
  have htc := htail_est c hc hB_c
  have htk_le : L * tailMass (N + 1) (cSeq k) ≤ ε / 8 := by
    have hm := ((hcSeq k).tailMass_anti (by omega : M₁ ≤ N + 1)).trans (hM₁ k)
    have := mul_le_mul_of_nonneg_left hm hL_pos.le
    have hid : L * (ε / (8 * L)) = ε / 8 := by field_simp [hL_pos.ne']
    linarith
  have htc_le : L * tailMass (N + 1) c < ε / 8 := by
    have hm := hM₂ (N + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.tailMass_nonneg _)] at hm
    have := mul_lt_mul_of_pos_left hm hL_pos
    have hid : L * (ε / (8 * L)) = ε / 8 := by field_simp [hL_pos.ne']
    linarith
  have hcb_le : ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
      2 * (1 / ((p.1.1.1 + p.1.1.2 : ℕ) : ℝ) ^ 3) < ε / 8 := by
    have hm := hM₃ N (le_trans (le_max_right M₂ M₃) (le_max_right M₁ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hm
    exact hm
  rw [hsplit_k, hsplit_c]
  set A₁ := ∑ p ∈ omegaSubFinset N, cSeq k p.1 * (Real.log (cSeq k p.1 / Q p.1) - 1)
  set B₁ := ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
    cSeq k p.1.1 * (Real.log (cSeq k p.1.1 / Q p.1.1) - 1)
  set A₂ := ∑ p ∈ omegaSubFinset N, c p.1 * (Real.log (c p.1 / Q p.1) - 1)
  set B₂ := ∑' p : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)},
    c p.1.1 * (Real.log (c p.1.1 / Q p.1.1) - 1)
  have htri1 : |A₁ + B₁ - (A₂ + B₂)| ≤ |A₁ - A₂| + |B₁ - B₂| := by
    simpa [add_sub_add_comm] using abs_add_le (A₁ - A₂) (B₁ - B₂)
  linarith [abs_sub B₁ B₂]

/-- Continuity of `freeEnergy Q` under `bdNorm` convergence in $X^+$. -/
theorem tendsto_freeEnergy_of_bdNorm {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q)
    {cSeq : ℕ → ℕ × ℕ → ℝ} {c : ℕ × ℕ → ℝ}
    (hcSeq : ∀ k, InXPlus (cSeq k)) (hc : InXPlus c)
    (hNorm : Tendsto (fun k ↦ bdNorm (fun p ↦ cSeq k p - c p)) atTop (nhds 0)) :
    Tendsto (fun k ↦ freeEnergy Q (cSeq k)) atTop (nhds (freeEnergy Q c)) := by
  have hsum_diff : ∀ k, Summable (fun p : Omega ↦
      ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq k p.1 - c p.1|) := fun k ↦ by
    refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (fun p ↦ ?_) ((hcSeq k).summable_weighted.add hc.summable_weighted)
    have hle : |cSeq k p.1 - c p.1| ≤ cSeq k p.1 + c p.1 := by
      linarith [abs_sub (cSeq k p.1) (c p.1), abs_of_nonneg ((hcSeq k).nonneg p.2),
        abs_of_nonneg (hc.nonneg p.2)]
    simpa [mul_add] using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (p.1.1 + p.1.2))
  have hpt : ∀ p ∈ Omega, Tendsto (fun k ↦ cSeq k p) atTop (nhds (c p)) := fun p hp ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hNorm ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hd := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (bdNorm_nonneg _)] at hd
    have h1 := (hsum_diff k).le_tsum (⟨p, hp⟩ : Omega)
      fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    change ((p.1 + p.2 : ℕ) : ℝ) * |cSeq k p - c p| ≤ bdNorm (fun q ↦ cSeq k q - c q) at h1
    have hn1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast hp
    have hle1 : |cSeq k p - c p| ≤ ((p.1 + p.2 : ℕ) : ℝ) * |cSeq k p - c p| := by
      simpa using mul_le_mul_of_nonneg_right hn1 (abs_nonneg (cSeq k p - c p))
    rw [Real.dist_eq]; linarith
  refine tendsto_freeEnergy_of_uniform_tail hQ hcSeq hc hpt fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hNorm (ε / 2) (by positivity)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hc.tendsto_tailMass_zero (ε / 2) (by positivity)
  have hfin : ∀ j : ℕ, ∃ Mj : ℕ, tailMass Mj (cSeq j) ≤ ε := fun j ↦ by
    obtain ⟨Mj, hMj⟩ := Metric.tendsto_atTop.mp (hcSeq j).tendsto_tailMass_zero ε hε
    have hm := hMj Mj le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hcSeq j).tailMass_nonneg _)] at hm
    exact ⟨Mj, hm.le⟩
  choose Mfn hMfn using hfin
  let M := max M₀ ((Finset.range K).sup Mfn)
  refine ⟨M, fun k ↦ ?_⟩
  by_cases hk : k < K
  · exact ((hcSeq k).tailMass_anti
      ((Finset.le_sup (f := Mfn) (Finset.mem_range.mpr hk)).trans (le_max_right _ _))).trans
      (hMfn k)
  · let subM := {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ M ≤ p.1 + p.2}
    let emb : subM → Omega := fun q ↦ ⟨q.1, q.2.1⟩
    have hinj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (fun x : Omega ↦ x.1) h)
    have hsc : Summable (fun q : subM ↦ ((q.1.1 + q.1.2 : ℕ) : ℝ) * c q.1) :=
      (hc.summable_weighted.comp_injective hinj).congr fun _ ↦ rfl
    have hsk : Summable (fun q : subM ↦ ((q.1.1 + q.1.2 : ℕ) : ℝ) * cSeq k q.1) :=
      ((hcSeq k).summable_weighted.comp_injective hinj).congr fun _ ↦ rfl
    have hsd : Summable (fun q : subM ↦ ((q.1.1 + q.1.2 : ℕ) : ℝ) * |cSeq k q.1 - c q.1|) :=
      ((hsum_diff k).comp_injective hinj).congr fun _ ↦ rfl
    have hle_diff : (∑' q : subM, ((q.1.1 + q.1.2 : ℕ) : ℝ) * |cSeq k q.1 - c q.1|) ≤
        bdNorm (fun q ↦ cSeq k q - c q) := by
      rw [bdNorm_def]
      exact tsum_comp_le_tsum_of_inj (hsum_diff k)
        (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hinj
    have hle_k : (∑' q : subM, ((q.1.1 + q.1.2 : ℕ) : ℝ) * cSeq k q.1) ≤
        (∑' q : subM, ((q.1.1 + q.1.2 : ℕ) : ℝ) * c q.1) +
          ∑' q : subM, ((q.1.1 + q.1.2 : ℕ) : ℝ) * |cSeq k q.1 - c q.1| := by
      rw [← hsc.tsum_add hsd]
      refine hsk.tsum_le_tsum (fun q ↦ ?_) (hsc.add hsd)
      have hsub : cSeq k q.1 ≤ c q.1 + |cSeq k q.1 - c q.1| := by
        linarith [le_abs_self (cSeq k q.1 - c q.1)]
      simpa [mul_add] using mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg (q.1.1 + q.1.2))
    have hm1 := hM₀ M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.tailMass_nonneg _)] at hm1
    have hm2 := hK k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (bdNorm_nonneg _)] at hm2
    rw [tailMass_def] at hm1 ⊢; linarith

/-! ### Relative Entropy Summability and Exact Identities -/

/-- Pointwise identity $d \Psi(x / d) = x(\ln(x / d) - 1) + d$ for $x \ge 0$ and $d > 0$. -/
lemma mul_psi_div_eq {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    d * psi (x / d) = x * (Real.log (x / d) - 1) + d := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [psi_of_pos (div_pos hx_pos hd)]; field_simp [hd.ne']; ring

/-- Non-negativity of `relEntropy c d` whenever $d \ge 0$ on $\Omega$. -/
theorem relEntropy_nonneg (c : ℕ × ℕ → ℝ) {d : ℕ × ℕ → ℝ} (hd : ∀ p ∈ Omega, 0 ≤ d p) :
    0 ≤ relEntropy c d := by
  rw [relEntropy_def]; exact tsum_nonneg fun p ↦ mul_nonneg (hd p.1 p.2) (psi_nonneg _)

/-- Non-negativity of `relEntropyOn Γ c d` whenever $d \ge 0$ on $\Gamma$. -/
theorem relEntropyOn_nonneg {Γ : Finset (ℕ × ℕ)} (c : ℕ × ℕ → ℝ) {d : ℕ × ℕ → ℝ}
    (hd : ∀ p ∈ Γ, 0 ≤ d p) : 0 ≤ relEntropyOn Γ c d := by
  rw [relEntropyOn_def]; exact Finset.sum_nonneg fun p hp ↦ mul_nonneg (hd p hp) (psi_nonneg _)

/-- Summability of `equil Q z w` on $\Omega$ for $(z, w) \in \mathcal{E}$. -/
lemma summable_equil_of_mem_regionOfExistence {Q : ℕ × ℕ → ℝ} {z w : ℝ}
    (hzw : (z, w) ∈ regionOfExistence Q) :
    Summable (fun p : Omega ↦ equil Q z w p.1) := by
  have heq := (mem_regionOfExistence_iff.mp hzw).2.2
  refine Summable.of_nonneg_of_le (fun p ↦ heq.nonneg p.2) (fun p ↦ ?_) heq.summable_weighted
  have hn1 : (1 : ℝ) ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) := by exact_mod_cast p.2
  nlinarith [heq.nonneg p.2]

private lemma equil_mul_psi_div_eq {Q c : ℕ × ℕ → ℝ} (hQpos : ∀ p ∈ Omega, 0 < Q p)
    (hc : InXPlus c) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (p : Omega) :
    equil Q z w p.1 * psi (c p.1 / equil Q z w p.1) =
      c p.1 * (Real.log (c p.1 / Q p.1) - 1) - Real.log z * ((p.1.1 : ℝ) * c p.1) -
        Real.log w * ((p.1.2 : ℝ) * c p.1) + equil Q z w p.1 := by
  have hd_pos : 0 < equil Q z w p.1 := by
    rw [equil_apply]; exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _)) (hQpos p.1 p.2)
  rw [mul_psi_div_eq (hc.nonneg p.2) hd_pos]
  rcases (hc.nonneg p.2).eq_or_lt with h0 | hcp_pos
  · rw [← h0]; simp
  · have hlog : Real.log (c p.1 / equil Q z w p.1) =
        Real.log (c p.1 / Q p.1) - (p.1.1 : ℝ) * Real.log z - (p.1.2 : ℝ) * Real.log w := by
      rw [Real.log_div hcp_pos.ne' hd_pos.ne', equil_apply,
        Real.log_mul (mul_pos (pow_pos hz _) (pow_pos hw _)).ne' (hQpos p.1 p.2).ne',
        Real.log_mul (pow_pos hz _).ne' (pow_pos hw _).ne',
        Real.log_pow, Real.log_pow, Real.log_div hcp_pos.ne' (hQpos p.1 p.2).ne']
      ring
    rw [hlog]; ring

/-- Summability of the relative entropy summand against $\bar{c}^{z,w}$ for $(z, w) \in \mathcal{E}$
with $z, w > 0$ and $c \in X^+$. -/
theorem summable_relEntropy_equil {Q c : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) (hc : InXPlus c)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hzw : (z, w) ∈ regionOfExistence Q) :
    Summable (fun p : Omega ↦ equil Q z w p.1 * psi (c p.1 / equil Q z w p.1)) :=
  ((((summable_freeEnergy_term hQ hc).sub (hc.summable_fst.mul_left (Real.log z))).sub
    (hc.summable_snd.mul_left (Real.log w))).add
    (summable_equil_of_mem_regionOfExistence hzw)).congr
    fun p ↦ (equil_mul_psi_div_eq (hasRootBounds_def.mp hQ).1 hc hz hw p).symm

/-- Exact identity relating `relEntropy c (equil Q z w)` and `freeEnergy Q c` for
$(z, w) \in \mathcal{E}$ with $z, w > 0$ and $c \in X^+$. -/
theorem relEntropy_equil_eq {Q c : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) (hc : InXPlus c)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hzw : (z, w) ∈ regionOfExistence Q) :
    relEntropy c (equil Q z w) = freeEnergy Q c - typeIMass c * Real.log z -
      typeIIMass c * Real.log w + ∑' p : Omega, equil Q z w p.1 := by
  have h1 := summable_freeEnergy_term hQ hc
  have h2 := hc.summable_fst.mul_left (Real.log z)
  have h3 := hc.summable_snd.mul_left (Real.log w)
  have h4 := summable_equil_of_mem_regionOfExistence hzw
  rw [relEntropy_def, tsum_congr (equil_mul_psi_div_eq (hasRootBounds_def.mp hQ).1 hc hz hw),
    ((h1.sub h2).sub h3).tsum_add h4, (h1.sub h2).tsum_sub h3, h1.tsum_sub h2,
    tsum_mul_left, tsum_mul_left, freeEnergy_def, typeIMass_def, typeIIMass_def]
  ring

/-- Finite-set Bregman identity for `relEntropyOn Γ` between two positive reference profiles. -/
theorem relEntropyOn_sub_relEntropyOn {Γ : Finset (ℕ × ℕ)} {c d₁ d₂ : ℕ × ℕ → ℝ}
    (hc : ∀ p ∈ Γ, 0 ≤ c p) (hd₁ : ∀ p ∈ Γ, 0 < d₁ p) (hd₂ : ∀ p ∈ Γ, 0 < d₂ p) :
    relEntropyOn Γ c d₁ - relEntropyOn Γ c d₂ =
      ∑ p ∈ Γ, (c p * Real.log (d₂ p / d₁ p) + d₁ p - d₂ p) := by
  rw [relEntropyOn_def, relEntropyOn_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mul_psi_div_eq (hc p hp) (hd₁ p hp), mul_psi_div_eq (hc p hp) (hd₂ p hp)]
  rcases (hc p hp).eq_or_lt with h0 | hcp_pos
  · rw [← h0]; simp
  · rw [Real.log_div hcp_pos.ne' (hd₁ p hp).ne', Real.log_div hcp_pos.ne' (hd₂ p hp).ne',
      Real.log_div (hd₂ p hp).ne' (hd₁ p hp).ne']; ring

/-! ### Steady-State Selection (`steadyStateLimit`) -/

/-- Downward monotonicity of `regionOfExistence Q` on $[0, \infty)^2$. -/
lemma regionOfExistence_mono {Q : ℕ × ℕ → ℝ} {z₁ w₁ z₂ w₂ : ℝ}
    (hz₁ : 0 ≤ z₁) (hw₁ : 0 ≤ w₁) (hz : z₁ ≤ z₂) (hw : w₁ ≤ w₂)
    (h₂ : (z₂, w₂) ∈ regionOfExistence Q) :
    (z₁, w₁) ∈ regionOfExistence Q := by
  rw [mem_regionOfExistence_iff] at h₂ ⊢
  obtain ⟨_, _, heq₂⟩ := h₂
  refine ⟨hz₁, hw₁, ?_⟩
  have hle : ∀ p ∈ Omega, 0 ≤ equil Q z₁ w₁ p ∧ equil Q z₁ w₁ p ≤ equil Q z₂ w₂ p := by
    intro p hp
    have hpow : z₁ ^ p.1 * w₁ ^ p.2 ≤ z₂ ^ p.1 * w₂ ^ p.2 :=
      mul_le_mul (pow_le_pow_left₀ hz₁ hz _) (pow_le_pow_left₀ hw₁ hw _) (pow_nonneg hw₁ _)
        (pow_nonneg (hz₁.trans hz) _)
    by_cases h0 : z₂ ^ p.1 * w₂ ^ p.2 = 0
    · have h0' := le_antisymm (h0 ▸ hpow) (mul_nonneg (pow_nonneg hz₁ _) (pow_nonneg hw₁ _))
      simp [equil_apply, h0, h0']
    · have hpos₂ := lt_of_le_of_ne
        (mul_nonneg (pow_nonneg (hz₁.trans hz) _) (pow_nonneg (hw₁.trans hw) _)) (Ne.symm h0)
      have hQp : 0 ≤ Q p :=
        nonneg_of_mul_nonneg_right (by simpa [equil_apply] using heq₂.nonneg hp) hpos₂
      rw [equil_apply, equil_apply]
      exact ⟨mul_nonneg (mul_nonneg (pow_nonneg hz₁ _) (pow_nonneg hw₁ _)) hQp,
        mul_le_mul_of_nonneg_right hpow hQp⟩
  rw [inXPlus_def]
  exact ⟨fun p hp ↦ (hle p hp).1,
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hle p.1 p.2).1)
      (fun p ↦ mul_le_mul_of_nonneg_left (hle p.1 p.2).2 (Nat.cast_nonneg _)) heq₂.summable_fst,
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hle p.1 p.2).1)
      (fun p ↦ mul_le_mul_of_nonneg_left (hle p.1 p.2).2 (Nat.cast_nonneg _)) heq₂.summable_snd⟩

/-- Under `IsSteadyStateLimit Q ρ σ z w`, the equilibrium component masses do not exceed $(\rho,
\sigma)$. -/
theorem IsSteadyStateLimit.masses_le {Q : ℕ × ℕ → ℝ} {ρ σ z w : ℝ}
    (hLim : IsSteadyStateLimit Q ρ σ z w) :
    typeIMass (equil Q z w) ≤ ρ ∧ typeIIMass (equil Q z w) ≤ σ := by
  rw [isSteadyStateLimit_def] at hLim
  obtain ⟨hz, hw, hzw, hvar⟩ := hLim
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu := hvar (z / 2) w (by positivity) hw
    (regionOfExistence_mono (by positivity) hw.le (by linarith) le_rfl hzw)
  have hv := hvar z (w / 2) hz (by positivity)
    (regionOfExistence_mono hz.le (by positivity) le_rfl (by linarith) hzw)
  rw [show z / (z / 2) = 2 by field_simp [hz.ne'], div_self hw.ne', Real.log_one, zero_mul,
    add_zero] at hu
  rw [div_self hz.ne', Real.log_one, zero_mul, zero_add,
    show w / (w / 2) = 2 by field_simp [hw.ne']] at hv
  exact ⟨by nlinarith, by nlinarith⟩

/-- Small positive parameters $(z, w)$ lie in `regionOfExistence Q` under `HasRootBounds Q`. -/
lemma HasRootBounds.mem_regionOfExistence_of_small {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) :
    ∃ z₀ > 0, (z₀, z₀) ∈ regionOfExistence Q := by
  obtain ⟨q₁, q₂, hq₁, _, hq₂, hbd⟩ := hQ.exists_geom_bounds
  let z₀ := 1 / (2 * q₂)
  have hz₀ : 0 < z₀ := by positivity
  refine ⟨z₀, hz₀, mem_regionOfExistence_iff.mpr ⟨hz₀.le, hz₀.le, ?_⟩⟩
  have hrad : Summable (fun p : Omega ↦
      ((p.1.1 + p.1.2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (p.1.1 + p.1.2))) := by
    refine summable_omega_of_radial (g := fun n ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n)
      (fun n _ ↦ by positivity) ?_
    have hgeom := (summable_pow_mul_geometric_of_norm_lt_one 2
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left 2
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hle : ((n + 1 : ℕ) : ℝ) * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by push_cast; nlinarith
      calc ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ n)
          = (((n + 1 : ℕ) : ℝ) * (n : ℝ)) * (1 / 2 : ℝ) ^ n := by ring
        _ ≤ (2 * (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 2 * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
  have hle_eq : ∀ p : Omega, equil Q z₀ z₀ p.1 ≤ (1 / 2 : ℝ) ^ (p.1.1 + p.1.2) := fun p ↦ by
    rw [equil_apply, ← pow_add]
    calc z₀ ^ (p.1.1 + p.1.2) * Q p.1 ≤ (z₀ * q₂) ^ (p.1.1 + p.1.2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hbd p.1 p.2).2 (pow_nonneg hz₀.le _)
      _ = (1 / 2 : ℝ) ^ (p.1.1 + p.1.2) := by
          congr 1; dsimp [z₀]; field_simp [(zero_lt_one.trans_le hq₂).ne']
  have hnn : ∀ p ∈ Omega, 0 ≤ equil Q z₀ z₀ p := fun p hp ↦ by
    rw [equil_apply]; exact mul_nonneg (mul_nonneg (pow_nonneg hz₀.le _) (pow_nonneg hz₀.le _))
      ((pow_pos hq₁ _).trans_le (hbd p hp).1).le
  rw [inXPlus_def]
  refine ⟨hnn,
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2))
      (fun p ↦ ?_) hrad,
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p.1 p.2))
      (fun p ↦ ?_) hrad⟩
  · have h1 : (p.1.1 : ℝ) ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    exact (mul_le_mul_of_nonneg_right h1 (hnn p.1 p.2)).trans
      (mul_le_mul_of_nonneg_left (hle_eq p) (Nat.cast_nonneg _))
  · have h2 : (p.1.2 : ℝ) ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left _ _
    exact (mul_le_mul_of_nonneg_right h2 (hnn p.1 p.2)).trans
      (mul_le_mul_of_nonneg_left (hle_eq p) (Nat.cast_nonneg _))

private noncomputable def partFuncENN (Q : ℕ × ℕ → ℝ) (st : ℝ × ℝ) : ℝ≥0∞ :=
  ∑' p : Omega, ENNReal.ofReal (Q p.1 * Real.exp ((p.1.1 : ℝ) * st.1 + (p.1.2 : ℝ) * st.2))

private lemma equil_exp_eq (Q : ℕ × ℕ → ℝ) (s t : ℝ) (p : ℕ × ℕ) :
    equil Q (Real.exp s) (Real.exp t) p =
      Q p * Real.exp ((p.1 : ℝ) * s + (p.2 : ℝ) * t) := by
  rw [equil_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

private lemma coord_le_neg_log_of_ray {Q : ℕ × ℕ → ℝ} {q₁ x : ℝ} (hq₁ : 0 < q₁)
    (emb : ℕ ↪ Omega) {st : ℝ × ℝ} (hfin : partFuncENN Q st < ⊤)
    (hray : ∀ n : ℕ, (q₁ * Real.exp x) ^ (n + 1) ≤
      Q (emb n).1 * Real.exp (((emb n).1.1 : ℝ) * st.1 + ((emb n).1.2 : ℝ) * st.2)) :
    x ≤ -Real.log q₁ := by
  by_contra hgt; push Not at hgt
  have hbase : 1 ≤ q₁ * Real.exp x := by
    have := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hgt) hq₁
    rw [Real.exp_neg, Real.exp_log hq₁, mul_inv_cancel₀ hq₁.ne'] at this; exact this.le
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hfin.ne
  have hsum_le : (N : ℝ≥0∞) ≤ partFuncENN Q st := by
    calc (N : ℝ≥0∞) = ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal
            (Q (emb n).1 * Real.exp (((emb n).1.1 : ℝ) * st.1 + ((emb n).1.2 : ℝ) * st.2)) :=
          Finset.sum_le_sum fun n _ ↦ ENNReal.ofReal_one ▸
            ENNReal.ofReal_le_ofReal ((one_le_pow₀ hbase).trans (hray n))
      _ = ∑ p ∈ (Finset.range N).map emb,
            ENNReal.ofReal (Q p.1 * Real.exp ((p.1.1 : ℝ) * st.1 + (p.1.2 : ℝ) * st.2)) := by
          rw [Finset.sum_map]
      _ ≤ partFuncENN Q st := sum_le_tsum _
  exact (hN.trans_le hsum_le).false

private lemma partFuncENN_bounds_of_lt_top {Q : ℕ × ℕ → ℝ} {q₁ : ℝ} (hq₁ : 0 < q₁)
    (hlo : ∀ p ∈ Omega, q₁ ^ (p.1 + p.2) ≤ Q p) {st : ℝ × ℝ} (hfin : partFuncENN Q st < ⊤) :
    st.1 ≤ -Real.log q₁ ∧ st.2 ≤ -Real.log q₁ := by
  let emb1 : ℕ ↪ Omega := ⟨fun n ↦ ⟨(n + 1, 0), by simp⟩,
    fun _ _ h ↦ Nat.succ.inj (congrArg (fun x : Omega ↦ x.1.1) h)⟩
  let emb2 : ℕ ↪ Omega := ⟨fun n ↦ ⟨(0, n + 1), by simp⟩,
    fun _ _ h ↦ Nat.succ.inj (congrArg (fun x : Omega ↦ x.1.2) h)⟩
  refine ⟨coord_le_neg_log_of_ray hq₁ emb1 hfin fun n ↦ ?_,
    coord_le_neg_log_of_ray hq₁ emb2 hfin fun n ↦ ?_⟩
  · change (q₁ * Real.exp st.1) ^ (n + 1) ≤
      Q (n + 1, 0) * Real.exp (((n + 1 : ℕ) : ℝ) * st.1 + ((0 : ℕ) : ℝ) * st.2)
    rw [mul_pow, ← Real.exp_nat_mul]; simp only [Nat.cast_zero, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (hlo (n + 1, 0) (by simp)) (Real.exp_pos _).le
  · change (q₁ * Real.exp st.2) ^ (n + 1) ≤
      Q (0, n + 1) * Real.exp (((0 : ℕ) : ℝ) * st.1 + ((n + 1 : ℕ) : ℝ) * st.2)
    rw [mul_pow, ← Real.exp_nat_mul]; simp only [Nat.cast_zero, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_right (by simpa using hlo (0, n + 1) (by simp)) (Real.exp_pos _).le

private lemma summable_and_toReal_partFuncENN {Q : ℕ × ℕ → ℝ} (hQpos : ∀ p ∈ Omega, 0 < Q p)
    {s t : ℝ} (hfin : partFuncENN Q (s, t) < ⊤) :
    Summable (fun p : Omega ↦ equil Q (Real.exp s) (Real.exp t) p.1) ∧
      (partFuncENN Q (s, t)).toReal = ∑' p : Omega, equil Q (Real.exp s) (Real.exp t) p.1 := by
  have hnn : ∀ p : Omega, 0 ≤ equil Q (Real.exp s) (Real.exp t) p.1 := fun p ↦ by
    rw [equil_exp_eq]; exact mul_nonneg (hQpos p.1 p.2).le (Real.exp_pos _).le
  have hsum : Summable (fun p : Omega ↦ equil Q (Real.exp s) (Real.exp t) p.1) := by
    refine summable_of_sum_le hnn (c := (partFuncENN Q (s, t)).toReal) fun S ↦ ?_
    refine (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hnn p, Finset.sum_congr rfl fun p _ ↦
      congrArg ENNReal.ofReal (equil_exp_eq Q s t p.1)]
    exact sum_le_tsum S
  have heq_enn : partFuncENN Q (s, t) =
      ENNReal.ofReal (∑' p : Omega, equil Q (Real.exp s) (Real.exp t) p.1) := by
    rw [partFuncENN, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact tsum_congr fun p ↦ congrArg ENNReal.ofReal (equil_exp_eq Q s t p.1).symm
  exact ⟨hsum, by rw [heq_enn, ENNReal.toReal_ofReal (tsum_nonneg hnn)]⟩

private lemma abs_exp_diff_div_le {a b θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    |(Real.exp a - Real.exp ((1 - θ) * a + θ * b)) / θ| ≤
      |a - b| * (Real.exp a + Real.exp b) := by
  by_cases hab : a = b
  · subst hab; rw [show (1 - θ) * a + θ * a = a by ring]; simp
  · let u := min a ((1 - θ) * a + θ * b)
    let v := max a ((1 - θ) * a + θ * b)
    have huv : u < v := min_lt_max.mpr fun h ↦ hab (by nlinarith)
    obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp huv
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hdiff : Real.exp v - Real.exp u = Real.exp c * (v - u) :=
      ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hderiv).symm
    have habs_val : |Real.exp a - Real.exp ((1 - θ) * a + θ * b)| = Real.exp v - Real.exp u := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : a ≤ (1 - θ) * a + θ * b := by nlinarith
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)), neg_sub]
        dsimp [u, v]; rw [max_eq_right hle, min_eq_left hle]
      · have hle : (1 - θ) * a + θ * b ≤ a := by nlinarith
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))]
        dsimp [u, v]; rw [max_eq_left hle, min_eq_right hle]
    have hvu : v - u = θ * |a - b| := by
      dsimp [u, v]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : a ≤ (1 - θ) * a + θ * b := by nlinarith
        rw [max_eq_right hle, min_eq_left hle, abs_of_neg (sub_neg.mpr hlt)]; ring
      · have hle : (1 - θ) * a + θ * b ≤ a := by nlinarith
        rw [max_eq_left hle, min_eq_right hle, abs_of_pos (sub_pos.mpr hgt)]; ring
    have hexp_c : Real.exp c ≤ Real.exp a + Real.exp b := by
      rcases le_total a b with h | h
      · have hc_b : c ≤ b := hc.2.le.trans (max_le h (by nlinarith))
        linarith [Real.exp_le_exp.mpr hc_b, Real.exp_pos a]
      · have hc_a : c ≤ a := hc.2.le.trans (max_le le_rfl (by nlinarith))
        linarith [Real.exp_le_exp.mpr hc_a, Real.exp_pos b]
    rw [abs_div, abs_of_pos hθ0, habs_val, hdiff, hvu,
      show Real.exp c * (θ * |a - b|) / θ = |a - b| * Real.exp c by field_simp [hθ0.ne']]
    exact mul_le_mul_of_nonneg_left hexp_c (abs_nonneg _)

private lemma summable_moment_of_var_step {Q : ℕ × ℕ → ℝ} (hQpos : ∀ p ∈ Omega, 0 < Q p)
    {sStar tStar μ : ℝ} (hfin_star : partFuncENN Q (sStar, tStar) < ⊤)
    (w : ℕ × ℕ → ℕ) (step : ℝ → ℝ × ℝ)
    (hexp_step : ∀ ε : ℝ, ∀ p : Omega, (p.1.1 : ℝ) * (step ε).1 + (p.1.2 : ℝ) * (step ε).2 =
      ((p.1.1 : ℝ) * sStar + (p.1.2 : ℝ) * tStar) - (w p.1 : ℝ) * ε)
    (hvar_step : ∀ ε > 0, partFuncENN Q (step ε) < ⊤ →
      (partFuncENN Q (sStar, tStar)).toReal - (partFuncENN Q (step ε)).toReal ≤ μ * ε) :
    Summable (fun p : Omega ↦ (w p.1 : ℝ) * equil Q (Real.exp sStar) (Real.exp tStar) p.1) := by
  obtain ⟨hsum_star, htr_star⟩ := summable_and_toReal_partFuncENN hQpos hfin_star
  have hnn : ∀ p : Omega, 0 ≤ equil Q (Real.exp sStar) (Real.exp tStar) p.1 := fun p ↦ by
    rw [equil_exp_eq]; positivity [hQpos p.1 p.2]
  refine summable_of_sum_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn p)) (c := μ) fun S ↦ ?_
  have hlim : Tendsto (fun ε : ℝ ↦ ∑ p ∈ S, equil Q (Real.exp sStar) (Real.exp tStar) p.1 *
      ((1 - Real.exp (-(w p.1 : ℝ) * ε)) / ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ p ∈ S, (w p.1 : ℝ) * equil Q (Real.exp sStar) (Real.exp tStar) p.1)) := by
    refine tendsto_sum_finset fun p _ ↦ ?_
    have hd : HasDerivAt (fun ε : ℝ ↦ -Real.exp (-(w p.1 : ℝ) * ε)) (w p.1 : ℝ) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (-(w p.1 : ℝ))).exp.neg).congr_deriv (by simp)
    have hcongr : ∀ ε : ℝ, equil Q (Real.exp sStar) (Real.exp tStar) p.1 *
        ((1 - Real.exp (-(w p.1 : ℝ) * ε)) / ε) =
        equil Q (Real.exp sStar) (Real.exp tStar) p.1 *
          (ε⁻¹ • (-Real.exp (-(w p.1 : ℝ) * (0 + ε)) - -Real.exp (-(w p.1 : ℝ) * 0))) := by
      intro ε; congr 1
      simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero, div_eq_inv_mul]
      ring
    simpa [mul_comm] using (tendsto_const_nhds.mul hd.tendsto_slope_zero_right).congr
      fun ε ↦ (hcongr ε).symm
  refine le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun ε hε ↦ ?_)
  rw [Set.mem_Ioi] at hε
  have hfin_eps : partFuncENN Q (step ε) < ⊤ := by
    refine lt_of_le_of_lt (tsum_le_tsum fun p ↦ ENNReal.ofReal_le_ofReal ?_) hfin_star
    rw [hexp_step ε p]
    have hw_nn : (0 : ℝ) ≤ (w p.1 : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hQpos p.1 p.2).le
  obtain ⟨hsum_eps, htr_eps⟩ := summable_and_toReal_partFuncENN hQpos hfin_eps
  have hv := hvar_step ε hε hfin_eps
  rw [htr_star, htr_eps, ← hsum_star.tsum_sub hsum_eps] at hv
  have hS_le : ∑ p ∈ S, (equil Q (Real.exp sStar) (Real.exp tStar) p.1 -
      equil Q (Real.exp (step ε).1) (Real.exp (step ε).2) p.1) ≤ μ * ε := by
    refine ((hsum_star.sub hsum_eps).sum_le_tsum S fun p _ ↦ ?_).trans hv
    rw [equil_exp_eq, equil_exp_eq, hexp_step ε p]
    have hw_nn : (0 : ℝ) ≤ (w p.1 : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
    exact sub_nonneg.mpr <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (hQpos p.1 p.2).le
  have hterm_eq : ∀ p ∈ S, equil Q (Real.exp sStar) (Real.exp tStar) p.1 *
      ((1 - Real.exp (-(w p.1 : ℝ) * ε)) / ε) =
      (equil Q (Real.exp sStar) (Real.exp tStar) p.1 -
        equil Q (Real.exp (step ε).1) (Real.exp (step ε).2) p.1) / ε := fun p _ ↦ by
    rw [equil_exp_eq, equil_exp_eq, hexp_step ε p]
    have hexp_split : Real.exp (((p.1.1 : ℝ) * sStar + (p.1.2 : ℝ) * tStar) - (w p.1 : ℝ) * ε) =
        Real.exp ((p.1.1 : ℝ) * sStar + (p.1.2 : ℝ) * tStar) * Real.exp (-(w p.1 : ℝ) * ε) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]; ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div]
  exact (div_le_iff₀ hε).mpr hS_le

/-- Unique existence of the steady-state parameter pair $(z, w) \in \mathcal{E}$ selected by the
variational inequality for any initial masses $\rho, \sigma > 0$ under `HasRootBounds Q`. -/
theorem steadyStateLimit {Q : ℕ × ℕ → ℝ} (hQ : HasRootBounds Q) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃! zw : ℝ × ℝ, IsSteadyStateLimit Q ρ σ zw.1 zw.2 := by
  have hQpos := (hasRootBounds_def.mp hQ).1
  obtain ⟨q₁, _, hq₁, _, _, hbd⟩ := hQ.exists_geom_bounds
  have huniq : ∀ z₁ w₁ z₂ w₂ : ℝ, IsSteadyStateLimit Q ρ σ z₁ w₁ →
      IsSteadyStateLimit Q ρ σ z₂ w₂ → z₁ = z₂ ∧ w₁ = w₂ := by
    intro z₁ w₁ z₂ w₂ h₁ h₂
    rw [isSteadyStateLimit_def] at h₁ h₂
    obtain ⟨hz₁, hw₁, hzw₁, hvar₁⟩ := h₁
    obtain ⟨hz₂, hw₂, hzw₂, hvar₂⟩ := h₂
    have heq₁ := (mem_regionOfExistence_iff.mp hzw₁).2.2
    have heq₂ := (mem_regionOfExistence_iff.mp hzw₂).2.2
    have hi₁ := hvar₁ z₂ w₂ hz₂ hw₂ hzw₂
    have hi₂ := hvar₂ z₁ w₁ hz₁ hw₁ hzw₁
    rw [Real.log_div hz₁.ne' hz₂.ne', Real.log_div hw₁.ne' hw₂.ne'] at hi₁
    rw [Real.log_div hz₂.ne' hz₁.ne', Real.log_div hw₂.ne' hw₁.ne'] at hi₂
    let a := Real.log z₁ - Real.log z₂
    let b := Real.log w₁ - Real.log w₂
    let g : Omega → ℝ := fun p ↦ (a * (p.1.1 : ℝ) + b * (p.1.2 : ℝ)) *
      (equil Q z₁ w₁ p.1 - equil Q z₂ w₂ p.1)
    have hg_nn : ∀ p : Omega, 0 ≤ g p := fun p ↦ by
      let x₁ := (p.1.1 : ℝ) * Real.log z₁ + (p.1.2 : ℝ) * Real.log w₁
      let x₂ := (p.1.1 : ℝ) * Real.log z₂ + (p.1.2 : ℝ) * Real.log w₂
      have heq_diff : equil Q z₁ w₁ p.1 - equil Q z₂ w₂ p.1 =
          Q p.1 * (Real.exp x₁ - Real.exp x₂) := by
        have h1 := equil_exp_eq Q (Real.log z₁) (Real.log w₁) p.1
        have h2 := equil_exp_eq Q (Real.log z₂) (Real.log w₂) p.1
        rw [Real.exp_log hz₁, Real.exp_log hw₁] at h1
        rw [Real.exp_log hz₂, Real.exp_log hw₂] at h2
        rw [h1, h2]; dsimp [x₁, x₂]; ring
      change 0 ≤ (a * (p.1.1 : ℝ) + b * (p.1.2 : ℝ)) * (equil Q z₁ w₁ p.1 - equil Q z₂ w₂ p.1)
      rw [show a * (p.1.1 : ℝ) + b * (p.1.2 : ℝ) = x₁ - x₂ by dsimp [a, b, x₁, x₂]; ring,
        heq_diff, show (x₁ - x₂) * (Q p.1 * (Real.exp x₁ - Real.exp x₂)) =
          Q p.1 * ((x₁ - x₂) * (Real.exp x₁ - Real.exp x₂)) by ring]
      rcases le_total x₁ x₂ with hle | hle
      · exact mul_nonneg (hQpos p.1 p.2).le
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)))
      · exact mul_nonneg (hQpos p.1 p.2).le
          (mul_nonneg (by linarith) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)))
    have hs1 := (heq₁.summable_fst.sub heq₂.summable_fst).mul_left a
    have hs2 := (heq₁.summable_snd.sub heq₂.summable_snd).mul_left b
    have hg_sum : Summable g := (hs1.add hs2).congr fun p ↦ by dsimp [g]; ring
    have htsum_le : ∑' p : Omega, g p ≤ 0 := by
      have hcongr : ∑' p : Omega, g p =
          (∑' p : Omega, a * ((p.1.1 : ℝ) * equil Q z₁ w₁ p.1 -
            (p.1.1 : ℝ) * equil Q z₂ w₂ p.1)) +
          ∑' p : Omega, b * ((p.1.2 : ℝ) * equil Q z₁ w₁ p.1 -
            (p.1.2 : ℝ) * equil Q z₂ w₂ p.1) := by
        rw [← hs1.tsum_add hs2]; exact tsum_congr fun p ↦ by dsimp [g]; ring
      rw [hcongr, tsum_mul_left, tsum_mul_left,
        heq₁.summable_fst.tsum_sub heq₂.summable_fst,
        heq₁.summable_snd.tsum_sub heq₂.summable_snd,
        ← typeIMass_def, ← typeIMass_def, ← typeIIMass_def, ← typeIIMass_def]
      dsimp [a, b]; linarith
    have hg_zero : ∀ p : Omega, g p = 0 := fun p ↦
      le_antisymm ((hg_sum.le_tsum p fun q _ ↦ hg_nn q).trans htsum_le) (hg_nn p)
    have h10 := hg_zero ⟨(1, 0), one_zero_mem_Omega⟩
    have h01 := hg_zero ⟨(0, 1), zero_one_mem_Omega⟩
    simp only [g, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero, zero_add,
      equil_apply, pow_one, pow_zero, one_mul] at h10 h01
    refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [mul_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log hz₁ hlt))
          (show z₁ * Q (1, 0) - z₂ * Q (1, 0) < 0 by nlinarith [hQpos (1, 0) one_zero_mem_Omega])]
      · linarith [mul_pos (sub_pos.mpr (Real.log_lt_log hz₂ hgt))
          (show 0 < z₁ * Q (1, 0) - z₂ * Q (1, 0) by nlinarith [hQpos (1, 0) one_zero_mem_Omega])]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [mul_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log hw₁ hlt))
          (show w₁ * Q (0, 1) - w₂ * Q (0, 1) < 0 by nlinarith [hQpos (0, 1) zero_one_mem_Omega])]
      · linarith [mul_pos (sub_pos.mpr (Real.log_lt_log hw₂ hgt))
          (show 0 < w₁ * Q (0, 1) - w₂ * Q (0, 1) by nlinarith [hQpos (0, 1) zero_one_mem_Omega])]
  obtain ⟨z₀, hz₀, hzw₀⟩ := hQ.mem_regionOfExistence_of_small
  let s₀ := Real.log z₀
  have hsum₀ : Summable (fun p : Omega ↦ equil Q (Real.exp s₀) (Real.exp s₀) p.1) := by
    rw [Real.exp_log hz₀]; exact summable_equil_of_mem_regionOfExistence hzw₀
  have hfin₀ : partFuncENN Q (s₀, s₀) < ⊤ := by
    have heq : partFuncENN Q (s₀, s₀) =
        ENNReal.ofReal (∑' p : Omega, equil Q (Real.exp s₀) (Real.exp s₀) p.1) := by
      rw [partFuncENN, ENNReal.ofReal_tsum_of_nonneg
        (fun p ↦ by rw [Real.exp_log hz₀]; exact (mem_regionOfExistence_iff.mp hzw₀).2.2.nonneg p.2)
        hsum₀]
      exact tsum_congr fun p ↦ congrArg ENNReal.ofReal (equil_exp_eq Q s₀ s₀ p.1).symm
    rw [heq]; exact ENNReal.ofReal_lt_top
  let sMax := max s₀ (-Real.log q₁ + 1)
  let C_shift := (ρ + σ) * |sMax| + 1
  let obj : ℝ × ℝ → ℝ≥0∞ := fun st ↦
    partFuncENN Q st + ENNReal.ofReal (C_shift - ρ * st.1 - σ * st.2)
  have hshift_nn : ∀ st : ℝ × ℝ, st.1 ≤ sMax → st.2 ≤ sMax →
      0 ≤ C_shift - ρ * st.1 - σ * st.2 := fun st h1 h2 ↦ by
    dsimp [C_shift]; nlinarith [le_abs_self sMax]
  let M₀ := (partFuncENN Q (s₀, s₀)).toReal + (C_shift - ρ * s₀ - σ * s₀)
  have hobj₀ : obj (s₀, s₀) = ENNReal.ofReal M₀ := by
    dsimp [obj, M₀]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
      (hshift_nn (s₀, s₀) (le_max_left _ _) (le_max_left _ _)), ENNReal.ofReal_toReal hfin₀.ne]
  let sMin := min s₀ (min (-(M₀ - C_shift + σ * sMax) / ρ - 1)
    (-(M₀ - C_shift + ρ * sMax) / σ - 1))
  let K : Set (ℝ × ℝ) := Set.Icc sMin sMax ×ˢ Set.Icc sMin sMax
  have hs₀_K : (s₀, s₀) ∈ K :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩
  have hlsc : LowerSemicontinuousOn obj K :=
    (lowerSemicontinuousOn_tsum fun _ ↦ (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd))))).continuousOn.lowerSemicontinuousOn).add
      ((ENNReal.continuous_ofReal.comp
        ((continuous_const.sub (continuous_const.mul continuous_fst)).sub
          (continuous_const.mul continuous_snd))).continuousOn.lowerSemicontinuousOn)
  obtain ⟨stStar, hst_K, hmin⟩ := hlsc.exists_isMinOn ⟨(s₀, s₀), hs₀_K⟩
    (isCompact_Icc.prod isCompact_Icc)
  have hobj_star_le : obj stStar ≤ ENNReal.ofReal M₀ := hobj₀ ▸ hmin hs₀_K
  have hfin_star : partFuncENN Q stStar < ⊤ :=
    (le_self_add.trans hobj_star_le).trans_lt ENNReal.ofReal_lt_top
  have hvar_enn : ∀ st : ℝ × ℝ, partFuncENN Q st < ⊤ →
      (partFuncENN Q stStar).toReal - (partFuncENN Q st).toReal ≤
        ρ * (stStar.1 - st.1) + σ * (stStar.2 - st.2) := by
    intro st hfin
    obtain ⟨hst1_hi, hst2_hi⟩ := partFuncENN_bounds_of_lt_top hq₁ (fun p hp ↦ (hbd p hp).1) hfin
    have h1_sMax : st.1 ≤ sMax := (hst1_hi.trans (by linarith)).trans (le_max_right _ _)
    have h2_sMax : st.2 ≤ sMax := (hst2_hi.trans (by linarith)).trans (le_max_right _ _)
    have hobj_le : obj stStar ≤ obj st := by
      by_cases hmem : st ∈ K
      · exact hmin hmem
      · have hnot : ¬ (sMin ≤ st.1 ∧ sMin ≤ st.2) := fun h ↦ hmem ⟨⟨h.1, h1_sMax⟩, ⟨h.2, h2_sMax⟩⟩
        have hgt_M₀ : M₀ < C_shift - ρ * st.1 - σ * st.2 := by
          rcases not_and_or.mp hnot with hlt1 | hlt2
          · push Not at hlt1
            have h1 := mul_lt_mul_of_pos_left
              (hlt1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hρ
            rw [show ρ * (-(M₀ - C_shift + σ * sMax) / ρ - 1) =
              -(M₀ - C_shift + σ * sMax) - ρ by field_simp [hρ.ne']] at h1
            linarith [mul_le_mul_of_nonneg_left h2_sMax hσ.le]
          · push Not at hlt2
            have h2 := mul_lt_mul_of_pos_left
              (hlt2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hσ
            rw [show σ * (-(M₀ - C_shift + ρ * sMax) / σ - 1) =
              -(M₀ - C_shift + ρ * sMax) - σ by field_simp [hσ.ne']] at h2
            linarith [mul_le_mul_of_nonneg_left h1_sMax hρ.le]
        exact hobj_star_le.trans ((ENNReal.ofReal_le_ofReal hgt_M₀.le).trans le_add_self)
    have hobj_fin : obj st < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩
    have htr := ENNReal.toReal_mono hobj_fin.ne hobj_le
    dsimp [obj] at htr
    rw [ENNReal.toReal_add hfin_star.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hshift_nn stStar hst_K.1.2 hst_K.2.2),
      ENNReal.toReal_ofReal (hshift_nn st h1_sMax h2_sMax)] at htr
    linarith
  let sStar := stStar.1
  let tStar := stStar.2
  let zStar := Real.exp sStar
  let wStar := Real.exp tStar
  obtain ⟨hsum_star, htr_star⟩ := summable_and_toReal_partFuncENN hQpos hfin_star
  have hreg_star : (zStar, wStar) ∈ regionOfExistence Q := by
    rw [mem_regionOfExistence_iff, inXPlus_def]
    refine ⟨(Real.exp_pos sStar).le, (Real.exp_pos tStar).le,
      fun p hp ↦ by rw [equil_apply]; positivity [hQpos p hp],
      summable_moment_of_var_step (μ := ρ) hQpos hfin_star Prod.fst (fun ε ↦ (sStar - ε, tStar))
        (fun ε p ↦ by dsimp; ring) (fun ε _ hfin ↦ by
          have hv := hvar_enn (sStar - ε, tStar) hfin
          dsimp [sStar, tStar] at hv ⊢; linarith),
      summable_moment_of_var_step (μ := σ) hQpos hfin_star Prod.snd (fun ε ↦ (sStar, tStar - ε))
        (fun ε p ↦ by dsimp; ring) (fun ε _ hfin ↦ by
          have hv := hvar_enn (sStar, tStar - ε) hfin
          dsimp [sStar, tStar] at hv ⊢; linarith)⟩
  have hlim_star : IsSteadyStateLimit Q ρ σ zStar wStar := by
    rw [isSteadyStateLimit_def]
    refine ⟨Real.exp_pos sStar, Real.exp_pos tStar, hreg_star, fun u v hu hv huv ↦ ?_⟩
    let s := Real.log u
    let t := Real.log v
    have heq_star := (mem_regionOfExistence_iff.mp hreg_star).2.2
    have heq_uv := (mem_regionOfExistence_iff.mp huv).2.2
    let a : Omega → ℝ := fun p ↦ (p.1.1 : ℝ) * sStar + (p.1.2 : ℝ) * tStar
    let b : Omega → ℝ := fun p ↦ (p.1.1 : ℝ) * s + (p.1.2 : ℝ) * t
    let bound : Omega → ℝ := fun p ↦ (|sStar - s| + |tStar - t|) *
      (((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q zStar wStar p.1 +
        ((p.1.1 + p.1.2 : ℕ) : ℝ) * equil Q u v p.1)
    have hbound_sum : Summable bound :=
      (heq_star.summable_weighted.add heq_uv.summable_weighted).mul_left _
    have hpt_lim : ∀ p : Omega, Tendsto
        (fun θ : ℝ ↦ Q p.1 * (Real.exp (a p) - Real.exp ((1 - θ) * a p + θ * b p)) / θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((a p - b p) * equil Q zStar wStar p.1)) := fun p ↦ by
      have hd : HasDerivAt (fun θ : ℝ ↦ -Real.exp (a p + θ * (b p - a p)))
          ((a p - b p) * Real.exp (a p)) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const (b p - a p)).const_add (a p)).exp.neg).congr_deriv
          (by simp; ring)
      have hcongr : ∀ θ : ℝ, Q p.1 * (Real.exp (a p) - Real.exp ((1 - θ) * a p + θ * b p)) / θ =
          Q p.1 * (θ⁻¹ • (-Real.exp (a p + (0 + θ) * (b p - a p)) -
            -Real.exp (a p + 0 * (b p - a p)))) := fun θ ↦ by
        simp only [smul_eq_mul, zero_add, zero_mul, add_zero, div_eq_inv_mul]
        rw [show (1 - θ) * a p + θ * b p = a p + θ * (b p - a p) by ring]; ring
      rw [show (a p - b p) * equil Q zStar wStar p.1 = Q p.1 * ((a p - b p) * Real.exp (a p)) by
        rw [equil_exp_eq]; dsimp [a]; ring]
      exact (tendsto_const_nhds.mul hd.tendsto_slope_zero_right).congr fun θ ↦ (hcongr θ).symm
    have hexp_sum : ∀ p : Omega, Q p.1 * (Real.exp (a p) + Real.exp (b p)) =
        equil Q zStar wStar p.1 + equil Q u v p.1 := fun p ↦ by
      have hA := equil_exp_eq Q sStar tStar p.1
      have hB := equil_exp_eq Q s t p.1
      rw [Real.exp_log hu, Real.exp_log hv] at hB
      rw [hA, hB]; dsimp [a, b]; ring
    have hdom_ev : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ p : Omega,
        ‖Q p.1 * (Real.exp (a p) - Real.exp ((1 - θ) * a p + θ * b p)) / θ‖ ≤ bound p := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [gt_mem_nhds zero_lt_one] with θ hθ1 hθ0 p
      rw [Set.mem_Ioi] at hθ0
      rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_of_pos (hQpos p.1 p.2)]
      have h1 := abs_exp_diff_div_le hθ0 hθ1.le (a := a p) (b := b p)
      have hab : |a p - b p| ≤ (|sStar - s| + |tStar - t|) * ((p.1.1 + p.1.2 : ℕ) : ℝ) := by
        rw [show a p - b p = (p.1.1 : ℝ) * (sStar - s) + (p.1.2 : ℝ) * (tStar - t) by
          dsimp [a, b]; ring]
        have ht1 := abs_add_le ((p.1.1 : ℝ) * (sStar - s)) ((p.1.2 : ℝ) * (tStar - t))
        have hm1 : |(p.1.1 : ℝ) * (sStar - s)| = (p.1.1 : ℝ) * |sStar - s| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hm2 : |(p.1.2 : ℝ) * (tStar - t)| = (p.1.2 : ℝ) * |tStar - t| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hp1 : (p.1.1 : ℝ) ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) :=
          by exact_mod_cast Nat.le_add_right _ _
        have hp2 : (p.1.2 : ℝ) ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) :=
          by exact_mod_cast Nat.le_add_left _ _
        have hp1_nn : (0 : ℝ) ≤ (p.1.1 : ℝ) := Nat.cast_nonneg _
        have hp2_nn : (0 : ℝ) ≤ (p.1.2 : ℝ) := Nat.cast_nonneg _
        nlinarith [abs_nonneg (sStar - s), abs_nonneg (tStar - t)]
      calc Q p.1 * |(Real.exp (a p) - Real.exp ((1 - θ) * a p + θ * b p)) / θ|
          ≤ Q p.1 * (|a p - b p| * (Real.exp (a p) + Real.exp (b p))) :=
            mul_le_mul_of_nonneg_left h1 (hQpos p.1 p.2).le
        _ = |a p - b p| * (Q p.1 * (Real.exp (a p) + Real.exp (b p))) := by ring
        _ = |a p - b p| * (equil Q zStar wStar p.1 + equil Q u v p.1) := by rw [hexp_sum p]
        _ ≤ ((|sStar - s| + |tStar - t|) * ((p.1.1 + p.1.2 : ℕ) : ℝ)) *
              (equil Q zStar wStar p.1 + equil Q u v p.1) :=
            mul_le_mul_of_nonneg_right hab (add_nonneg (heq_star.nonneg p.2) (heq_uv.nonneg p.2))
        _ = bound p := by dsimp [bound]; ring
    have hdct := tendsto_tsum_of_dominated_convergence hbound_sum hpt_lim hdom_ev
    have hev_le : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∑' p : Omega, Q p.1 * (Real.exp (a p) - Real.exp ((1 - θ) * a p + θ * b p)) / θ) ≤
          ρ * (sStar - s) + σ * (tStar - t) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [gt_mem_nhds zero_lt_one] with θ hθ1 hθ0
      rw [Set.mem_Ioi] at hθ0
      let sθ := (1 - θ) * sStar + θ * s
      let tθ := (1 - θ) * tStar + θ * t
      have hfin_θ : partFuncENN Q (sθ, tθ) < ⊤ := by
        have hle_sum := hsum_star.add (summable_equil_of_mem_regionOfExistence huv)
        have htop : ENNReal.ofReal (∑' p : Omega,
            (equil Q zStar wStar p.1 + equil Q u v p.1)) < ⊤ := ENNReal.ofReal_lt_top
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun p ↦ add_nonneg (heq_star.nonneg p.2) (heq_uv.nonneg p.2)) hle_sum] at htop
        refine lt_of_le_of_lt (tsum_le_tsum fun p ↦ ENNReal.ofReal_le_ofReal ?_) htop
        have hconv_exp : Real.exp ((p.1.1 : ℝ) * sθ + (p.1.2 : ℝ) * tθ) ≤
            Real.exp (a p) + Real.exp (b p) := by
          rw [show (p.1.1 : ℝ) * sθ + (p.1.2 : ℝ) * tθ = (1 - θ) * a p + θ * b p by
            dsimp [sθ, tθ, a, b]; ring]
          rcases le_total (a p) (b p) with h | h
          · linarith [Real.exp_le_exp.mpr (show (1 - θ) * a p + θ * b p ≤ b p by nlinarith),
              Real.exp_pos (a p)]
          · linarith [Real.exp_le_exp.mpr (show (1 - θ) * a p + θ * b p ≤ a p by nlinarith),
              Real.exp_pos (b p)]
        exact hexp_sum p ▸ mul_le_mul_of_nonneg_left hconv_exp (hQpos p.1 p.2).le
      obtain ⟨hsum_θ, htr_θ⟩ := summable_and_toReal_partFuncENN hQpos hfin_θ
      have hv_θ := hvar_enn (sθ, tθ) hfin_θ
      dsimp only at hv_θ
      rw [htr_star, htr_θ, show sStar - sθ = θ * (sStar - s) by dsimp [sθ]; ring,
        show tStar - tθ = θ * (tStar - t) by dsimp [tθ]; ring, ← hsum_star.tsum_sub hsum_θ] at hv_θ
      have hdiv_le : (∑' p : Omega,
          (equil Q zStar wStar p.1 - equil Q (Real.exp sθ) (Real.exp tθ) p.1)) / θ ≤
          ρ * (sStar - s) + σ * (tStar - t) := (div_le_iff₀ hθ0).mpr (by linarith)
      rw [← tsum_div_const] at hdiv_le
      refine le_trans (le_of_eq (tsum_congr fun p ↦ ?_)) hdiv_le
      rw [equil_exp_eq, equil_exp_eq,
        show (p.1.1 : ℝ) * sθ + (p.1.2 : ℝ) * tθ = (1 - θ) * a p + θ * b p by
          dsimp [sθ, tθ, a, b]; ring]
      dsimp [a]; ring
    have hlim_le := le_of_tendsto hdct hev_le
    have hs1 := heq_star.summable_fst.mul_left (sStar - s)
    have hs2 := heq_star.summable_snd.mul_left (tStar - t)
    have htsum_eval : (∑' p : Omega, (a p - b p) * equil Q zStar wStar p.1) =
        (sStar - s) * typeIMass (equil Q zStar wStar) +
          (tStar - t) * typeIIMass (equil Q zStar wStar) := by
      rw [tsum_congr (fun p : Omega ↦ show (a p - b p) * equil Q zStar wStar p.1 =
          (sStar - s) * ((p.1.1 : ℝ) * equil Q zStar wStar p.1) +
            (tStar - t) * ((p.1.2 : ℝ) * equil Q zStar wStar p.1) by dsimp [a, b]; ring),
        hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, typeIMass_def, typeIIMass_def]
    rw [Real.log_div (Real.exp_pos sStar).ne' hu.ne', Real.log_exp,
      Real.log_div (Real.exp_pos tStar).ne' hv.ne', Real.log_exp]
    linarith
  exact ⟨(zStar, wStar), hlim_star, fun zw hzw ↦
    Prod.ext (huniq zw.1 zw.2 zStar wStar hzw hlim_star).1
      (huniq zw.1 zw.2 zStar wStar hzw hlim_star).2⟩

end Papers.arxiv_2609_29891
