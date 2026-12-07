module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doan Dai Nguyen, Ana Bušić, "Stability in
   stochastic hypergraph matching I: necessary and sufficient criteria", arXiv:2607.23778,
   https://arxiv.org/abs/2607.23778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23778.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessity of `(eq:onlcond)` for Online Assignment Policies (Section 3.2)

This module formalizes Lemma 3.1 of Doan Dai Nguyen and Ana Bušić, *Stability in stochastic
hypergraph matching I: necessary and sufficient criteria* (`arXiv:2607.23778`, `main.tex:292-375`).

## Main definitions

* `auxY`: the edge-centered auxiliary process `Y_{v, e} = X_{v, e} - (1/|e|) ∑_{u ∈ e} X_{u, e}`
  (`main.tex:297-310`).
* `lyapunovMinus`: the linear functional `L_-(Y) = ∑_p w_p Y_p` (`main.tex:339-342`).

## Main results

* `auxY_step` and `lyapunovMinus_step`: exact one-step increments under admissible dedicated-buffer
  transitions, showing that all realized matchings cancel identically.
* `exists_separating_weights_of_not_onlcond`: Hahn–Banach hyperplane separation producing nonzero
  nonnegative weights `w` supported on a violating support `U`.
* `lemma_necessity_online_assignment` (Lemma 3.1, `main.tex:292-375`): `IsOnlineStabilizable M →
  OnlCond M`, proved via optional stopping and dominated convergence on `L_-(Y(t))`.
-/

public section

namespace Papers.arxiv_2607_23778

universe u

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The edge-centered auxiliary quantity `Y_{u, f}(X) = X_{u, f} - (1/|f|) ∑_{v ∈ f} X_{v, f}`
(`main.tex:309`). -/
noncomputable def auxY (M : MatchingModel V) (X : AssignedBuffer M) (p : M.IncPair) : ℝ :=
  ((X p).card : ℝ) -
    (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), ((X q).card : ℝ)) /
      (M.edgeCard p.edge : ℝ)

/-- Formula for `auxY`. -/
theorem auxY_eq (M : MatchingModel V) (X : AssignedBuffer M) (p : M.IncPair) :
    auxY M X p = ((X p).card : ℝ) -
      (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), ((X q).card : ℝ)) /
        (M.edgeCard p.edge : ℝ) := by rfl

/-- `Y(0) = 0` (`main.tex:311`). -/
@[simp]
theorem auxY_zero (M : MatchingModel V) (p : M.IncPair) : auxY M 0 p = 0 := by
  rw [auxY_eq M 0 p]; simp

/-- Exact one-step increment of `auxY` under an admissible dedicated-buffer transition
(`main.tex:299-305`): matchings cancel identically, leaving only the assignment at `p₀`. -/
theorem auxY_step {M : MatchingModel V} {X X' : AssignedBuffer M} {p₀ : M.IncPair} {t : ℕ}
    (hstep : AdmissibleAssignedStep M X p₀ t X') (q : M.IncPair) :
    auxY M X' q - auxY M X q =
      (if q = p₀ then (1 : ℝ) else 0) -
        if q.edge = p₀.edge then 1 / (M.edgeCard q.edge : ℝ) else 0 := by
  rcases (admissibleAssignedStep_iff M X p₀ t X').1 hstep with ⟨m, _, hcard⟩
  have hreal : ∀ r : M.IncPair,
      ((X' r).card : ℝ) = ((X r).card : ℝ) + (if r = p₀ then 1 else 0) - (m r.edge : ℝ) := by
    intro r
    have hnat : (X' r).card + m r.edge = (X r).card + if r = p₀ then 1 else 0 := hcard r
    have hcast : ((X' r).card : ℝ) + (m r.edge : ℝ) =
        ((X r).card : ℝ) + if r = p₀ then 1 else 0 := by
      exact_mod_cast hnat
    linarith
  have hsum :
      ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), ((X' r).card : ℝ) =
      (∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), ((X r).card : ℝ)) +
        (if q.edge = p₀.edge then 1 else 0) - (M.edgeCard q.edge : ℝ) * (m q.edge : ℝ) := by
    have hrw :
        ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), ((X' r).card : ℝ) =
        ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge),
          (((X r).card : ℝ) + (if r = p₀ then 1 else 0) - (m q.edge : ℝ)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hreal r, (Finset.mem_filter.1 hr).2]
    rw [hrw, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_e : ((Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)).card : ℝ) =
        (M.edgeCard q.edge : ℝ) := by exact_mod_cast M.card_incPair_edge q.edge
    rw [hcard_e]
    have hite :
        ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge),
          (if r = p₀ then (1 : ℝ) else 0) = if q.edge = p₀.edge then 1 else 0 := by
      by_cases hqe : q.edge = p₀.edge
      · rw [ite_eq_left hqe, Finset.sum_ite_eq']
        have hmem : p₀ ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ p₀, hqe.symm⟩
        simp [hmem]
      · rw [ite_eq_right hqe]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrne : r ≠ p₀ := fun h => hqe ((Finset.mem_filter.1 hr).2.symm.trans
          (congrArg MatchingModel.IncPair.edge h))
        simp [hrne]
    rw [hite]
  have hpos : (M.edgeCard q.edge : ℝ) ≠ 0 := (M.edgeCard_cast_pos q.edge).ne'
  have hpos' : (M.edgeCard p₀.edge : ℝ) ≠ 0 := (M.edgeCard_cast_pos p₀.edge).ne'
  unfold auxY
  rw [hreal q, hsum]
  by_cases hqe : q.edge = p₀.edge
  · simp only [hqe, ↓reduceIte]
    field_simp [hpos, hpos']
    ring
  · simp only [hqe, ↓reduceIte]
    field_simp [hpos, hpos']
    ring

/-- Linear functional `L_-(Y) = ∑_p w_p Y_p` (`main.tex:339-342`). -/
noncomputable def lyapunovMinus (M : MatchingModel V) (w : M.IncPair → ℝ)
    (X : AssignedBuffer M) : ℝ :=
  ∑ p : M.IncPair, w p * auxY M X p

/-- `L_-(0) = 0`. -/
@[simp]
theorem lyapunovMinus_zero (M : MatchingModel V) (w : M.IncPair → ℝ) :
    lyapunovMinus M w 0 = 0 := by
  rw [lyapunovMinus, Finset.sum_eq_zero fun p _ => by rw [auxY_zero M p, mul_zero]]

/-- Exact one-step increment of `L_-(Y)` for any arriving assignment `p₀ : M.IncPair`
(correcting the edge-case omission at `main.tex:349`). -/
theorem lyapunovMinus_step {M : MatchingModel V} {w : M.IncPair → ℝ}
    {X X' : AssignedBuffer M} {p₀ : M.IncPair} {t : ℕ}
    (hstep : AdmissibleAssignedStep M X p₀ t X') :
    lyapunovMinus M w X' - lyapunovMinus M w X =
      w p₀ -
        (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p₀.edge), w q) /
          (M.edgeCard p₀.edge : ℝ) := by
  unfold lyapunovMinus
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ q : M.IncPair,
      w q * auxY M X' q - w q * auxY M X q =
        (if q = p₀ then w q else 0) -
          if q.edge = p₀.edge then w q / (M.edgeCard p₀.edge : ℝ) else 0 := by
    intro q
    rw [← mul_sub, auxY_step hstep q]
    by_cases hqp : q = p₀
    · subst hqp
      simp only [↓reduceIte, mul_sub, mul_one]
      ring
    · by_cases hqe : q.edge = p₀.edge
      · simp only [hqp, hqe, ↓reduceIte, zero_sub, mul_neg]
        ring
      · simp [hqp, hqe]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter, Finset.sum_div]

/-- Algebraic identity relating the `ν`-weighted expected `L_-` increment to `⟨w, Δν⟩`
(`main.tex:351-356`). -/
theorem sum_rate_lyapunovMinus_inc (M : MatchingModel V) (w ν : M.IncPair → ℝ) :
    ∑ p : M.IncPair,
      ν p * (w p - (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), w q) /
        (M.edgeCard p.edge : ℝ)) =
    ∑ p : M.IncPair, w p * (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  · rw [M.sum_incPair_eq_sum_edges, M.sum_incPair_eq_sum_edges]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hL :
        ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
          ν p * ((∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), w q) /
            (M.edgeCard p.edge : ℝ)) =
        edgeRate ν e *
          ((∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e), w q) /
            (M.edgeCard e : ℝ)) := by
      have hcongr :
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            ν p * ((∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), w q) /
              (M.edgeCard p.edge : ℝ)) =
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            ν p * ((∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e), w q) /
              (M.edgeCard e : ℝ)) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
      rw [hcongr, ← Finset.sum_mul, edgeRate_eq_sum]
    have hR :
        ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
          w p * (edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) =
        (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), w p) *
          (edgeRate ν e / (M.edgeCard e : ℝ)) := by
      have hcongr :
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            w p * (edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) =
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            w p * (edgeRate ν e / (M.edgeCard e : ℝ)) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
      rw [hcongr, ← Finset.sum_mul]
    rw [hL, hR]
    ring

/-- Hyperplane separation step of Lemma 3.1 (`main.tex:319-338`): if an assignment rate exists and
`(eq:onlcond)` fails at support `U`, there exists a nonzero nonnegative weight vector `w`
supported on `U` with `⟨w, Δν⟩ ≥ 0` for every assignment rate `ν`. -/
theorem exists_separating_weights_of_not_onlcond (M : MatchingModel V)
    (hRateEx : ∃ ν : M.IncPair → ℝ, IsAssignmentRate M ν)
    {U : Finset M.IncPair}
    (hfail : ∀ ν : M.IncPair → ℝ, IsAssignmentRate M ν →
      ∃ p ∈ U, edgeRate ν p.edge / (M.edgeCard p.edge : ℝ) ≤ ν p) :
    ∃ w : M.IncPair → ℝ,
      (∀ p : M.IncPair, 0 ≤ w p) ∧
      (∀ p : M.IncPair, p ∉ U → w p = 0) ∧
      (∃ p ∈ U, 0 < w p) ∧
      ∀ ν : M.IncPair → ℝ, IsAssignmentRate M ν →
        0 ≤ ∑ p : M.IncPair, w p * (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) := by
  let Δ : (M.IncPair → ℝ) →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun ν q => ν q.1 - edgeRate ν q.1.edge / (M.edgeCard q.1.edge : ℝ)
      map_add' := fun ν₁ ν₂ => by
        funext q
        simp only [Pi.add_apply, edgeRate_add]
        ring
      map_smul' := fun r ν => by
        funext q
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, edgeRate_smul]
        ring }
  let Pset : Set (M.IncPair → ℝ) := {ν | IsAssignmentRate M ν}
  have hPconv : Convex ℝ Pset := by
    intro ν₁ h₁ ν₂ h₂ a b ha hb hab
    rw [Set.mem_ofPred_eq, isAssignmentRate_iff]
    refine ⟨fun p => add_nonneg (mul_nonneg ha (h₁.nonneg p)) (mul_nonneg hb (h₂.nonneg p)),
      fun v => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h₁.sum_vertex v, h₂.sum_vertex v, ← add_mul, hab, one_mul]
  let Sopen : Set (U → ℝ) := Set.pi Set.univ fun _ => Set.Iio (0 : ℝ)
  have hSopen : IsOpen Sopen := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio
  have hSconv : Convex ℝ Sopen := convex_pi fun _ _ => convex_Iio 0
  let Timg : Set (U → ℝ) := Δ '' Pset
  have hTconv : Convex ℝ Timg := hPconv.linear_image Δ
  have hdisj : Disjoint Sopen Timg := by
    rw [Set.disjoint_left]
    rintro y hyS ⟨ν, hν, rfl⟩
    obtain ⟨p, hpU, hge⟩ := hfail ν hν
    have hlt : Δ ν ⟨p, hpU⟩ < 0 := hyS ⟨p, hpU⟩ (Set.mem_univ _)
    dsimp [Δ] at hlt
    linarith
  obtain ⟨f, c, hfS, hfT⟩ := geometric_hahn_banach_open hSconv hSopen hTconv hdisj
  let w : M.IncPair → ℝ := fun p => if h : p ∈ U then f (Pi.single ⟨p, h⟩ 1) else 0
  have hf_eq : ∀ x : U → ℝ, f x = ∑ q : U, x q * f (Pi.single q 1) := by
    intro x
    have hx : x = ∑ q : U, x q • Pi.single q (1 : ℝ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
  have hw_nonneg : ∀ p : M.IncPair, 0 ≤ w p := by
    intro p
    by_cases hp : p ∈ U
    · simp only [w, hp, ↓reduceDIte]
      by_contra hlt
      push Not at hlt
      let q₀ : U := ⟨p, hp⟩
      let y0 : U → ℝ := fun _ => -1
      let R : ℝ := max 1 ((|c - f y0| + 1) / (-f (Pi.single q₀ 1)))
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hRge : (|c - f y0| + 1) / (-f (Pi.single q₀ 1)) ≤ R := le_max_right _ _
      let y : U → ℝ := y0 - R • Pi.single q₀ (1 : ℝ)
      have hyS : y ∈ Sopen := by
        intro q _
        by_cases hq : q = q₀
        · subst hq
          simp only [y, y0, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            Set.mem_Iio]
          linarith
        · simp only [y, y0, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hq, smul_eq_mul,
            mul_zero, sub_zero, Set.mem_Iio]
          linarith
      have hfy : f y < c := hfS y hyS
      have hcalc : f y = f y0 - R * f (Pi.single q₀ 1) := by
        simp [y, map_sub, map_smul, smul_eq_mul]
      have hneg : 0 < -f (Pi.single q₀ 1) := by linarith
      have hmul : |c - f y0| + 1 ≤ R * (-f (Pi.single q₀ 1)) := (div_le_iff₀ hneg).1 hRge
      have habs : c - f y0 ≤ |c - f y0| := le_abs_self _
      linarith
    · simp [w, hp]
  have hc_nonneg : 0 ≤ c := by
    by_contra hlt
    push Not at hlt
    let y1 : U → ℝ := fun _ => -1
    have hcneg : 0 < -c := by linarith
    let ε : ℝ := (-c) / (2 * (|f y1| + 1))
    have hεpos : 0 < ε := div_pos hcneg (by positivity)
    have hyS : ε • y1 ∈ Sopen := by
      intro q _
      simp only [y1, Pi.smul_apply, smul_eq_mul, Set.mem_Iio]
      linarith
    have hlt' : f (ε • y1) < c := hfS _ hyS
    rw [map_smul, smul_eq_mul] at hlt'
    have hbound : -(|f y1| + 1) ≤ f y1 := by linarith [neg_abs_le (f y1)]
    have hεmul : ε * (|f y1| + 1) = (-c) / 2 := by
      dsimp [ε]
      have hden : |f y1| + 1 ≠ 0 := by positivity
      field_simp [hden]
    have : -(ε * (|f y1| + 1)) ≤ ε * f y1 := by nlinarith
    linarith
  have hw_pos : ∃ p ∈ U, 0 < w p := by
    by_contra hall
    push Not at hall
    have hw0 : ∀ q : U, f (Pi.single q 1) = 0 := by
      intro q
      have hle : w q.1 ≤ 0 := hall q.1 q.2
      have hge : 0 ≤ w q.1 := hw_nonneg q.1
      have : w q.1 = 0 := le_antisymm hle hge
      simpa [w, q.2] using this
    obtain ⟨ν₀, hν₀⟩ := hRateEx
    have hfT0 : c ≤ f (Δ ν₀) := hfT (Δ ν₀) ⟨ν₀, hν₀, rfl⟩
    have hfS0 : f (fun _ : U => (-1 : ℝ)) < c := hfS _ (fun _ _ => by simp)
    rw [hf_eq] at hfT0 hfS0
    simp only [hw0, mul_zero, Finset.sum_const_zero] at hfT0 hfS0
    linarith
  refine ⟨w, hw_nonneg, fun p hp => by simp [w, hp], hw_pos, fun ν hν => ?_⟩
  have hge : c ≤ f (Δ ν) := hfT (Δ ν) ⟨ν, hν, rfl⟩
  rw [hf_eq] at hge
  have hsum_eq :
      ∑ p : M.IncPair, w p * (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) =
      ∑ q : U, Δ ν q * f (Pi.single q 1) := by
    have hfilter :
        ∑ p : M.IncPair, w p * (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) =
        ∑ p ∈ U, w p * (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ U) fun p _ hp => ?_
      simp [w, hp]
    rw [hfilter, ← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [w, q.2, ↓reduceDIte, Δ, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [hsum_eq]
  linarith

/-- Helper: express `ENat.toENNReal (τ ω)` as the tail-indicator series `∑' n, 1_{n < τ ω}`. -/
theorem toENNReal_eq_tsum_indicator {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) :
    ENat.toENNReal (τ ω) =
      ∑' n : ℕ, {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  cases hτ : τ ω with
  | top =>
    have h1 : ∀ n : ℕ,
        {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := fun n =>
      Set.indicator_of_mem (by simp [hτ]) _
    simp_rw [h1]
    rw [ENNReal.tsum_one, ENat.card_eq_top_of_infinite]
    rfl
  | coe m =>
    have hfin :
        ∑' n : ℕ, {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω =
        ∑ n ∈ Finset.range m,
          {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      refine tsum_eq_sum fun n hn => ?_
      rw [Set.indicator_of_notMem]
      simp only [Finset.mem_range, not_lt] at hn
      simp [hτ, hn]
    rw [hfin]
    have h1 : ∀ n ∈ Finset.range m,
        {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
      fun n hn => Set.indicator_of_mem (by simp [hτ, Finset.mem_range.1 hn]) _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rfl

/-- Extract an `hist0`-measurable event `S` of positive probability on which `f` has finite
Lebesgue integral, given `P⁻[f | hist0] < ∞` almost surely. -/
theorem exists_pos_prob_restrict_lintegral_lt_top {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (hist0 : MeasurableSpace Ω) (hle : hist0 ≤ m₀)
    (f : Ω → ℝ≥0∞) (hf_cond : ∀ᵐ ω ∂P, P⁻[f | hist0] ω < ∞) :
    ∃ S : Set Ω, MeasurableSet[hist0] S ∧ 0 < P.real S ∧ ∫⁻ ω, f ω ∂(P.restrict S) < ∞ := by
  let _ : MeasurableSpace Ω := m₀
  let g : Ω → ℝ≥0∞ := P⁻[f | hist0]
  have hg_meas0 : Measurable[hist0] g := measurable_condLExp hist0 P f
  let Sset : ℕ → Set Ω := fun k => {ω | g ω ≤ (k : ℝ≥0∞)}
  have hex_k : ∃ k : ℕ, 0 < P (Sset k) := by
    by_contra hno
    push Not at hno
    have hzero : ∀ k : ℕ, P (Sset k) = 0 := fun k => le_antisymm (hno k) zero_le
    have hunion_zero : P (⋃ k : ℕ, Sset k) = 0 :=
      le_antisymm ((measure_iUnion_le Sset).trans (by simp [hzero])) zero_le
    have hsub : {ω | g ω < ∞} ⊆ ⋃ k : ℕ, Sset k := by
      intro ω hω
      obtain ⟨k, hk⟩ := exists_nat_gt (g ω).toReal
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      change g ω ≤ (k : ℝ≥0∞)
      rw [← ENNReal.ofReal_toReal hω.ne, ← ENNReal.ofReal_natCast k]
      exact ENNReal.ofReal_le_ofReal hk.le
    have hae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ k : ℕ, Sset k := hf_cond.mono fun _ h => hsub h
    have huniv : P (⋃ k : ℕ, Sset k) = 1 := by
      have hcompl : P (⋃ k : ℕ, Sset k)ᶜ = 0 := ae_iff.1 hae_union
      have hm_u : MeasurableSet (⋃ k : ℕ, Sset k) :=
        MeasurableSet.iUnion fun k => hle _ (hg_meas0 measurableSet_Iic)
      have h1 : P (⋃ k : ℕ, Sset k) + P (⋃ k : ℕ, Sset k)ᶜ = 1 := by
        rw [measure_add_measure_compl hm_u, measure_univ]
      rw [hcompl, add_zero] at h1
      exact h1
    exact absurd (hunion_zero.symm.trans huniv) zero_ne_one
  obtain ⟨k_S, hk_S⟩ := hex_k
  let S : Set Ω := Sset k_S
  have hS_hist0 : MeasurableSet[hist0] S := hg_meas0 measurableSet_Iic
  have hS_meas : MeasurableSet S := hle _ hS_hist0
  refine ⟨S, hS_hist0, ENNReal.toReal_pos hk_S.ne' (measure_ne_top P S), ?_⟩
  rw [← setLIntegral_condLExp hle P f hS_hist0]
  have hle_g : ∫⁻ ω in S, g ω ∂P ≤ ∫⁻ _ω in S, (k_S : ℝ≥0∞) ∂P :=
    lintegral_mono_ae (ae_restrict_of_forall_mem hS_meas fun _ hω => hω)
  refine lt_of_le_of_lt hle_g ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top k_S).lt_top (measure_lt_top P S)

/-- **Lemma 3.1 (`main.tex:292-375`)**:
Condition `(eq:onlcond)` is necessary for stability within the class of online assignment
policies. -/
theorem lemma_necessity_online_assignment (M : MatchingModel V)
    (hstab : IsOnlineStabilizable M) : OnlCond M := by
  rcases (isOnlineStabilizable_iff M).1 hstab with ⟨Φ, hΦ⟩
  have hRateEx : ∃ ν : M.IncPair → ℝ, IsAssignmentRate M ν := by
    let r0 := Φ.run 0
    let _ : MeasurableSpace r0.Ω := r0.mΩ
    have hprob0 : IsProbabilityMeasure r0.P := r0.isProb
    have hne : Nonempty r0.Ω := Set.nonempty_iff_univ_nonempty.2
      (nonempty_of_measure_ne_zero (μ := r0.P) (s := Set.univ) (by simp))
    exact ⟨r0.rate 0 (Classical.arbitrary r0.Ω), r0.rate_valid 0 (Classical.arbitrary r0.Ω)⟩
  by_contra hnot
  rw [onlCond_iff] at hnot
  push Not at hnot
  obtain ⟨U, hUsupp, hfail⟩ := hnot
  obtain ⟨w, hw_nonneg, hw_out, ⟨p_pos, hp_posU, hwp_pos⟩, hsep⟩ :=
    exists_separating_weights_of_not_onlcond M hRateEx hfail
  let e₀ : M.Edge := p_pos.edge
  let Ue₀ : Finset M.IncPair := U.filter (fun p : M.IncPair => p.edge = e₀)
  have hUe₀_ne : Ue₀.Nonempty := ⟨p_pos, Finset.mem_filter.2 ⟨hp_posU, rfl⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image Ue₀ w hUe₀_ne
  have hp₀e : p₀.edge = e₀ := (Finset.mem_filter.1 hp₀_mem).2
  have hwp₀_pos : 0 < w p₀ := lt_of_lt_of_le hwp_pos (hp₀_max p_pos (Finset.mem_filter.2
    ⟨hp_posU, rfl⟩))
  let X₀ : AssignedBuffer M := fun p => if p = p₀ then {0} else 0
  have hL0_pos : 0 < lyapunovMinus M w X₀ := by
    have h0_eq : lyapunovMinus M w X₀ =
        w p₀ - (∑ q ∈ Ue₀, w q) / (M.edgeCard e₀ : ℝ) := by
      have hstep0 : AdmissibleAssignedStep M 0 p₀ 0 X₀ := by
        rw [admissibleAssignedStep_iff]
        refine ⟨0, fun q => ?_, fun q => ?_⟩
        · by_cases hq : q = p₀ <;> simp [X₀, hq]
        · by_cases hq : q = p₀ <;> simp [X₀, hq]
      have hinc := lyapunovMinus_step (w := w) hstep0
      rw [lyapunovMinus_zero, sub_zero, hp₀e] at hinc
      rw [hinc]
      congr 2
      symm
      refine Finset.sum_subset (fun q hq => Finset.mem_filter.2
        ⟨Finset.mem_univ q, (Finset.mem_filter.1 hq).2⟩) fun q hq hqnot => ?_
      have hqe : q.edge = e₀ := (Finset.mem_filter.1 hq).2
      have hqU : q ∉ U := fun hU => hqnot (Finset.mem_filter.2 ⟨hU, hqe⟩)
      exact hw_out q hqU
    rw [h0_eq]
    have hsum_le : ∑ q ∈ Ue₀, w q ≤ (Ue₀.card : ℝ) * w p₀ := by
      calc
        ∑ q ∈ Ue₀, w q ≤ ∑ _q ∈ Ue₀, w p₀ := Finset.sum_le_sum fun q hq => hp₀_max q hq
        _ = (Ue₀.card : ℝ) * w p₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_lt : (Ue₀.card : ℝ) < (M.edgeCard e₀ : ℝ) :=
      Nat.cast_lt.2 (hUsupp.card_slice_lt e₀)
    have he_pos : (0 : ℝ) < (M.edgeCard e₀ : ℝ) := M.edgeCard_cast_pos e₀
    have hdiv_lt : (∑ q ∈ Ue₀, w q) / (M.edgeCard e₀ : ℝ) < w p₀ := by
      rw [div_lt_iff₀ he_pos, mul_comm (w p₀)]
      exact lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_right hcard_lt hwp₀_pos)
    linarith
  let r := Φ.run X₀
  let _ : MeasurableSpace r.Ω := r.mΩ
  have hprob : IsProbabilityMeasure r.P := r.isProb
  let τ : r.Ω → WithTop ℕ := clearingTime r.buffer 0
  have hτ_cond : ∀ᵐ ω ∂r.P,
      r.P⁻[fun ω' => ENat.toENNReal (τ ω') | r.hist 0] ω < ∞ :=
    (OnlineAssignmentRun.isStabilizing_iff r).1 (hΦ X₀) 0
  obtain ⟨S, hS_hist0, hS_real_pos, hτ_fin⟩ :=
    exists_pos_prob_restrict_lintegral_lt_top r.P (r.hist 0) (r.hist.le 0)
      (fun ω' => ENat.toENNReal (τ ω')) hτ_cond
  have hS_meas : MeasurableSet S := r.hist.le 0 _ hS_hist0
  let μS : Measure r.Ω := r.P.restrict S
  let Lproc : ℕ → r.Ω → ℝ := fun t ω => lyapunovMinus M w (r.buffer t ω)
  let K : ℝ := ∑ p : M.IncPair, w p
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun p _ => hw_nonneg p
  have hinc_bound : ∀ (t : ℕ) (ω : r.Ω), |Lproc (t + 1) ω - Lproc t ω| ≤ K := by
    intro t ω
    have hstep := lyapunovMinus_step (w := w) (r.buffer_step t ω)
    change |lyapunovMinus M w (r.buffer (t + 1) ω) - lyapunovMinus M w (r.buffer t ω)| ≤ K
    rw [hstep]
    set p := r.assigned (t + 1) ω
    have hwp_le : w p ≤ K := Finset.single_le_sum (fun q _ => hw_nonneg q) (Finset.mem_univ p)
    have havg_nonneg : 0 ≤
        (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), w q) /
          (M.edgeCard p.edge : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun q _ => hw_nonneg q) (M.edgeCard_cast_pos p.edge).le
    have havg_le :
        (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), w q) /
          (M.edgeCard p.edge : ℝ) ≤ K := by
      have h1 : ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), w q ≤ K :=
        Finset.sum_le_univ_sum_of_nonneg hw_nonneg
      have h2 : (1 : ℝ) ≤ (M.edgeCard p.edge : ℝ) := by
        exact_mod_cast M.edgeCard_pos p.edge
      exact (div_le_self (Finset.sum_nonneg fun q _ => hw_nonneg q) h2).trans h1
    rw [abs_le]
    constructor <;> linarith [hw_nonneg p]
  let E : ℕ → Set r.Ω := fun n => {ω | (n : WithTop ℕ) < τ ω}
  have hE_eq : ∀ n : ℕ, E n = ⋂ j ∈ Finset.range (n + 1), {ω | r.buffer j ω ≠ 0} := by
    intro n
    ext ω
    simp only [E, τ, clearingTime_eq, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro hlt j hj h0
      have hle : hittingAfter (fun k ω => r.buffer (k + 0) ω) {0} 0 ω ≤ (j : WithTop ℕ) :=
        hittingAfter_le_of_mem (Nat.zero_le j) (by simpa using h0)
      have hjn : (j : WithTop ℕ) ≤ (n : WithTop ℕ) := WithTop.coe_le_coe.2 (Nat.lt_succ_iff.1 hj)
      exact not_lt_of_ge (hle.trans hjn) hlt
    · intro hall
      by_contra hnot
      rw [not_lt] at hnot
      have hne : hittingAfter (fun k ω => r.buffer (k + 0) ω) {0} 0 ω ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hnot
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
      have hmle : m ≤ n := WithTop.coe_le_coe.1 (hm.symm ▸ hnot)
      have hex : ∃ j, 0 ≤ j ∧ r.buffer (j + 0) ω ∈ ({0} : Set (AssignedBuffer M)) := by
        by_contra hno
        rw [hittingAfter_def] at hm
        dsimp only at hm
        rw [ite_eq_right hno] at hm
        exact WithTop.coe_ne_top hm
      have hmem := hittingAfter_mem_set (u := fun k ω => r.buffer (k + 0) ω)
        (s := ({0} : Set (AssignedBuffer M))) (n := 0) (ω := ω) hex
      rw [← hm] at hmem
      have hbuf0 : r.buffer m ω = 0 := by
        change r.buffer (m + 0) ω ∈ ({0} : Set (AssignedBuffer M)) at hmem
        simpa using hmem
      exact hall m (by omega) hbuf0
  have hE_meas_hist : ∀ n : ℕ, MeasurableSet[r.hist n] (E n) := by
    intro n
    rw [hE_eq n]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact r.hist.mono hjle _ (r.buffer_adapted j 0).compl
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n => r.hist.le n _ (hE_meas_hist n)
  let incVal : M.IncPair → ℝ := fun p =>
    w p - (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), w q) /
      (M.edgeCard p.edge : ℝ)
  have hLdiff_eq : ∀ (t : ℕ) (ω : r.Ω),
      Lproc (t + 1) ω - Lproc t ω = incVal (r.assigned (t + 1) ω) :=
    fun t ω => lyapunovMinus_step (w := w) (r.buffer_step t ω)
  have hLdiff_meas : ∀ t : ℕ, Measurable (fun ω => Lproc (t + 1) ω - Lproc t ω) := by
    intro t
    have hfun : (fun ω => Lproc (t + 1) ω - Lproc t ω) =
        fun ω => ∑ p : M.IncPair, ({ω' | r.assigned (t + 1) ω' = p}).indicator
          (fun _ => incVal p) ω := by
      funext ω
      rw [hLdiff_eq t ω, Finset.sum_eq_single (r.assigned (t + 1) ω)]
      · simp
      · intro p _ hp
        rw [Set.indicator_of_notMem]
        exact fun h => hp h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfun]
    refine Finset.measurable_sum _ fun p _ => ?_
    exact measurable_const.indicator (r.hist.le (t + 1) _ (r.assigned_measurable t p))
  have hsub_step : ∀ t : ℕ, 0 ≤ ∫ ω in E t, (Lproc (t + 1) ω - Lproc t ω) ∂μS := by
    intro t
    have hEtS_hist : MeasurableSet[r.hist t] (E t ∩ S) :=
      (hE_meas_hist t).inter (r.hist.mono (Nat.zero_le t) _ hS_hist0)
    have hEtS_meas : MeasurableSet (E t ∩ S) := (hE_meas t).inter hS_meas
    change 0 ≤ ∫ ω, (Lproc (t + 1) ω - Lproc t ω) ∂(μS.restrict (E t))
    rw [show μS.restrict (E t) = r.P.restrict (E t ∩ S) from
      Measure.restrict_restrict (hE_meas t)]
    have hfun : ∀ ω : r.Ω, Lproc (t + 1) ω - Lproc t ω =
        ∑ p : M.IncPair, ({ω' | r.assigned (t + 1) ω' = p}).indicator (fun _ => incVal p) ω := by
      intro ω
      rw [hLdiff_eq t ω, Finset.sum_eq_single (r.assigned (t + 1) ω)]
      · simp
      · intro p _ hp
        rw [Set.indicator_of_notMem]
        exact fun h => hp h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfun]
    rw [integral_finsetSum _ fun p _ =>
      (integrable_const (incVal p)).indicator (r.hist.le (t + 1) _ (r.assigned_measurable t p))]
    have hterm_int : ∀ p : M.IncPair,
        ∫ ω in E t ∩ S, ({ω' | r.assigned (t + 1) ω' = p}).indicator (fun _ => incVal p) ω ∂r.P =
          ∫ ω in E t ∩ S, r.rate t ω p * incVal p ∂r.P := by
      intro p
      have hmeas_p : MeasurableSet {ω' : r.Ω | r.assigned (t + 1) ω' = p} :=
        r.hist.le (t + 1) _ (r.assigned_measurable t p)
      rw [setIntegral_indicator hmeas_p, setIntegral_const, smul_eq_mul, Measure.real]
      rw [r.assigned_law t (E t ∩ S) hEtS_hist p]
      have hr_meas : Measurable (fun ω => r.rate t ω p) :=
        (r.rate_measurable t p).mono (r.hist.le t) le_rfl
      have hr_int : IntegrableOn (fun ω => r.rate t ω p) (E t ∩ S) r.P := by
        refine Integrable.integrableOn (Integrable.of_bound hr_meas.aestronglyMeasurable 1 ?_)
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg ((r.rate_valid t ω).nonneg p)]
        exact (r.rate_valid t ω).le_one p
      have htoReal : (∫⁻ ω in E t ∩ S, ENNReal.ofReal (r.rate t ω p) ∂r.P).toReal =
          ∫ ω in E t ∩ S, r.rate t ω p ∂r.P :=
        (ofReal_integral_eq_lintegral_ofReal hr_int
          (ae_of_all _ fun ω => (r.rate_valid t ω).nonneg p)).symm ▸
          (ENNReal.toReal_ofReal (setIntegral_nonneg hEtS_meas
            fun ω _ => (r.rate_valid t ω).nonneg p))
      rw [htoReal, integral_mul_const]
    simp_rw [hterm_int]
    rw [← integral_finsetSum _ fun p _ => by
      have hr_meas : Measurable (fun ω => r.rate t ω p) :=
        (r.rate_measurable t p).mono (r.hist.le t) le_rfl
      refine ((Integrable.of_bound hr_meas.aestronglyMeasurable 1 ?_).mul_const
        (incVal p)).integrableOn
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg ((r.rate_valid t ω).nonneg p)]
      exact (r.rate_valid t ω).le_one p]
    refine setIntegral_nonneg hEtS_meas fun ω _ => ?_
    have hident := sum_rate_lyapunovMinus_inc M w (r.rate t ω)
    dsimp [incVal]
    rw [hident]
    exact hsep (r.rate t ω) (r.rate_valid t ω)
  let Sseq : ℕ → r.Ω → ℝ := fun n ω =>
    Lproc 0 ω + ∑ k ∈ Finset.range n, (E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω
  have hS_eq : ∀ (n : ℕ) (ω : r.Ω),
      Sseq n ω = match τ ω with
        | ⊤ => Lproc n ω
        | (m : ℕ) => Lproc (min n m) ω := by
    intro n ω
    induction n with
    | zero =>
      cases hτ : τ ω <;> simp [Sseq]
    | succ n ih =>
      simp only [Sseq, Finset.sum_range_succ, ← add_assoc]
      change Sseq n ω + (E n).indicator (fun ω => Lproc (n + 1) ω - Lproc n ω) ω = _
      rw [ih]
      cases hτ : τ ω with
      | top =>
        have hmem : ω ∈ E n := by simp [E, hτ]
        rw [Set.indicator_of_mem hmem]
        ring
      | coe m =>
        dsimp only
        by_cases hnm : n < m
        · have hmem : ω ∈ E n := by simp [E, hτ, hnm]
          rw [Set.indicator_of_mem hmem]
          have h1 : min n m = n := Nat.min_eq_left (le_of_lt hnm)
          have h2 : min (n + 1) m = n + 1 := Nat.min_eq_left hnm
          rw [h1, h2]
          ring
        · have hnot : ω ∉ E n := by simp [E, hτ, hnm]
          rw [Set.indicator_of_notMem hnot, add_zero]
          have h1 : min n m = m := Nat.min_eq_right (by omega)
          have h2 : min (n + 1) m = m := Nat.min_eq_right (by omega)
          rw [h1, h2]
  have hS_meas : ∀ n : ℕ, Measurable (Sseq n) := by
    intro n
    have h0 : ∀ ω, Lproc 0 ω = lyapunovMinus M w X₀ := fun ω => by simp [Lproc, r.buffer_init ω]
    change Measurable (fun ω => Lproc 0 ω +
      ∑ k ∈ Finset.range n, (E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω)
    simp_rw [h0]
    exact measurable_const.add (Finset.measurable_sum _ fun k _ =>
      (hLdiff_meas k).indicator (hE_meas k))
  have hS_int_ge : ∀ n : ℕ, r.P.real S * lyapunovMinus M w X₀ ≤ ∫ ω, Sseq n ω ∂μS := by
    intro n
    induction n with
    | zero =>
      have h0 : Sseq 0 = fun _ => lyapunovMinus M w X₀ := by
        funext ω; simp [Sseq, Lproc, r.buffer_init ω]
      rw [h0, integral_const, smul_eq_mul]
      simp [μS, Measure.real]
    | succ n ih =>
      have hstep_S : ∀ ω, Sseq (n + 1) ω =
          Sseq n ω + (E n).indicator (fun ω => Lproc (n + 1) ω - Lproc n ω) ω := by
        intro ω; simp [Sseq, Finset.sum_range_succ, add_assoc]
      simp_rw [hstep_S]
      have hSn_int : Integrable (Sseq n) μS := by
        refine Integrable.of_bound (hS_meas n).aestronglyMeasurable
          (|lyapunovMinus M w X₀| + (n : ℝ) * K) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        have h0 : Lproc 0 ω = lyapunovMinus M w X₀ := by simp [Lproc, r.buffer_init ω]
        have hsum_le : |∑ k ∈ Finset.range n,
            (E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω| ≤ (n : ℝ) * K := by
          calc
            |∑ k ∈ Finset.range n,
                (E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω|
                ≤ ∑ k ∈ Finset.range n,
                    |(E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range n, K := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  by_cases hk : ω ∈ E k
                  · rw [Set.indicator_of_mem hk]; exact hinc_bound k ω
                  · rw [Set.indicator_of_notMem hk, abs_zero]; exact hK_nonneg
            _ = (n : ℝ) * K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc
          |Sseq n ω| ≤ |Lproc 0 ω| +
              |∑ k ∈ Finset.range n,
                (E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω| := abs_add_le _ _
          _ ≤ |lyapunovMinus M w X₀| + (n : ℝ) * K := by rw [h0]; linarith
      have hdiff_int : Integrable ((E n).indicator (fun ω => Lproc (n + 1) ω - Lproc n ω)) μS := by
        refine Integrable.of_bound ((hLdiff_meas n).indicator (hE_meas n)).aestronglyMeasurable K ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        by_cases hn : ω ∈ E n
        · rw [Set.indicator_of_mem hn]; exact hinc_bound n ω
        · rw [Set.indicator_of_notMem hn, abs_zero]; exact hK_nonneg
      rw [integral_add hSn_int hdiff_int, integral_indicator (hE_meas n)]
      linarith [hsub_step n]
  have hτ_meas : Measurable (fun ω => ENat.toENNReal (τ ω)) := by
    have hfun : (fun ω => ENat.toENNReal (τ ω)) =
        fun ω => ⨆ N : ℕ, ∑ n ∈ Finset.range N, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      funext ω
      rw [toENNReal_eq_tsum_indicator τ ω, ENNReal.tsum_eq_iSup_nat]
    rw [hfun]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
      measurable_const.indicator (hE_meas n)
  have hτ_ae_ne_top : ∀ᵐ ω ∂μS, τ ω ≠ ⊤ := by
    filter_upwards [ae_lt_top' hτ_meas.aemeasurable hτ_fin.ne] with ω hω htop
    rw [htop] at hω
    exact lt_irrefl ⊤ hω
  let bound : r.Ω → ℝ := fun ω => |lyapunovMinus M w X₀| + K * (ENat.toENNReal (τ ω)).toReal
  have hτ_real_int : Integrable (fun ω => (ENat.toENNReal (τ ω)).toReal) μS :=
    integrable_toReal_of_lintegral_ne_top hτ_meas.aemeasurable hτ_fin.ne
  have hbound_int : Integrable bound μS :=
    (integrable_const _).add (hτ_real_int.const_mul K)
  have hS_bound : ∀ n : ℕ, ∀ᵐ ω ∂μS, ‖Sseq n ω‖ ≤ bound ω := by
    intro n
    filter_upwards [hτ_ae_ne_top] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hω
    rw [Real.norm_eq_abs]
    have h0 : Lproc 0 ω = lyapunovMinus M w X₀ := by simp [Lproc, r.buffer_init ω]
    have hsum_le : |∑ k ∈ Finset.range n,
        (E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω| ≤
        K * (ENat.toENNReal (τ ω)).toReal := by
      have hterm_le : ∀ k ∈ Finset.range n,
          |(E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω| ≤
            if k < m then K else 0 := by
        intro k _
        by_cases hkm : k < m
        · rw [ite_eq_left hkm, Set.indicator_of_mem (by simp [E, ← hm, hkm])]
          exact hinc_bound k ω
        · rw [ite_eq_right hkm, Set.indicator_of_notMem (by simp [E, ← hm, hkm]), abs_zero]
      calc
        |∑ k ∈ Finset.range n,
            (E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω|
            ≤ ∑ k ∈ Finset.range n,
                |(E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, (if k < m then K else 0) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ k ∈ Finset.range m, K := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
                Finset.mem_range.2 (Finset.mem_filter.1 hk).2) (fun _ _ _ => hK_nonneg)
        _ = K * (m : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ = K * (ENat.toENNReal (τ ω)).toReal := by
              have hto : ENat.toENNReal (τ ω) = (m : ℝ≥0∞) := by rw [← hm]; rfl
              rw [hto, ENNReal.toReal_natCast]
    calc
      |Sseq n ω| ≤ |Lproc 0 ω| +
          |∑ k ∈ Finset.range n,
            (E k).indicator (fun ω => Lproc (k + 1) ω - Lproc k ω) ω| := abs_add_le _ _
      _ ≤ |lyapunovMinus M w X₀| + K * (ENat.toENNReal (τ ω)).toReal := by rw [h0]; linarith
  have hS_lim : ∀ᵐ ω ∂μS, Tendsto (fun n => Sseq n ω) atTop (𝓝 0) := by
    filter_upwards [hτ_ae_ne_top] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hω
    have hex : ∃ j, 0 ≤ j ∧ r.buffer (j + 0) ω ∈ ({0} : Set (AssignedBuffer M)) := by
      by_contra hno
      have htop : τ ω = ⊤ := by
        simp only [τ, clearingTime_eq, hittingAfter_def]
        exact ite_eq_right hno
      exact hω htop
    have hmem := hittingAfter_mem_set (u := fun k ω => r.buffer (k + 0) ω)
      (s := ({0} : Set (AssignedBuffer M))) (n := 0) (ω := ω) hex
    have hm' : hittingAfter (fun k ω => r.buffer (k + 0) ω) {0} 0 ω = (m : WithTop ℕ) := by
      rw [← clearingTime_eq]; exact hm.symm
    rw [hm'] at hmem
    have hbuf0 : r.buffer m ω = 0 := by
      change r.buffer (m + 0) ω ∈ ({0} : Set (AssignedBuffer M)) at hmem
      simpa using hmem
    refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn => ?_
    rw [hS_eq n ω, ← hm]
    dsimp only
    rw [Nat.min_eq_right hn]
    simp [Lproc, hbuf0]
  have htend := tendsto_integral_of_dominated_convergence bound
    (fun n => (hS_meas n).aestronglyMeasurable) hbound_int hS_bound hS_lim
  rw [integral_zero] at htend
  have hle0 : r.P.real S * lyapunovMinus M w X₀ ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hS_int_ge)
  nlinarith

end Papers.arxiv_2607_23778

end
