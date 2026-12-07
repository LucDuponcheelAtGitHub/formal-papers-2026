module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2608_25349.Defs

import PaperLib.NumberTheory.DiophantineApproximation.Metric.DuffinSchaeffer
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.WellApproximable

/-!
# Khintchine's Theorem, Jarník–Besicovitch, Game Remarks, and Arithmetic Obstructions

Formalization of the classical background theorems, rapid-game remarks, and Section 6 arithmetic
obstructions in Mumtaz Hussain and David Simmons, *Well and badly approximable sets, and rapid
winning* (`arXiv:2608.25349`), proved under standard Lean axioms:

- **Khintchine's theorem** (`theorem_khintchine_zero`, `theorem_khintchine_one`,
  `theorem_khintchine`): $0$–$1$ law for $\lambda(\mathcal{W}(\psi) \cap [0, 1))$.
- **Jarník–Besicovitch theorem** (`theorem_jarnik_besicovitch`):
  $\dim_{\mathrm{H}} \mathcal{W}(\tau) = \frac{2}{\tau + 1}$ for $\tau \ge 1$.
- **Game and $\Bad$ remarks**: `wellApproxRpow_inter_badSet_eq_empty`,
  `isPsiRapidPlay_const_one_iff`, `IsStrongPsiRapidWinningOn.to_ordinary`, and
  `IsEventuallyStrongPsiRapidWinningOn.to_ordinary`.
- **Arithmetic obstructions** (Section 6): `inhomWellApproxSet_inter_inhomBadSet_eq_empty`,
  `inhomWellApproxCircleSet_inter_inhomBadCircleSet_eq_empty`, and
  `inhomWellApproxRpow_rat_inter_badSet_eq_empty`.

## Source correspondence

- Section 1 (`arXiv:2608.25349`): `\label{thm:khintchine}`, `\label{thm:jb}`,
  Remarks 1.4, 1.7, 1.8.
- Section 6 (`\label{conclusion}`): arithmetic obstructions for reversed inhomogeneous shifts.
-/

public section

open Filter Function MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_25349

private lemma distInt_nat_mul_le (k : ℕ) (y : ℝ) :
    Real.distInt ((k : ℝ) * y) ≤ (k : ℝ) * Real.distInt y := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq y; rw [hm]
  calc Real.distInt ((k : ℝ) * y)
      ≤ |(k : ℝ) * y - (((k : ℤ) * m : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(k : ℝ) * (y - (m : ℝ))| := by congr 1; push_cast; ring
    _ = (k : ℝ) * |y - (m : ℝ)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]

/-! ### Convergent Direction of Khintchine's Theorem -/

section KhintchineConvergent

/-- Convergent Khintchine theorem on $[0, 1)$: if $\psi(q) \ge 0$ for all $q \ge 1$ and
$\sum_{q=1}^\infty \psi(q) < \infty$, then $\lambda(\mathcal{W}(\psi) \cap [0, 1)) = 0$. -/
theorem theorem_khintchine_zero {ψ : ℕ → ℝ} (hψ_nn : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hψ_sum : Summable (fun q : ℕ ↦ ψ (q + 1))) :
    volume (wellApproxSet ψ ∩ Ico 0 1) = 0 := by
  have h1 : volume (TauCeti.psiApproximableSet (Fin 1) ψ) = 0 :=
    TauCeti.volume_psiApproximableSet_eq_zero_of_summable (ι := Fin 1) hψ_nn
      (by simpa using hψ_sum)
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hpre : wellApproxSet ψ ⊆
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' TauCeti.psiApproximableSet (Fin 1) ψ := by
    intro x hx; have hmem := wellApproxSet_subset_psiApproximableSet ψ hx
    have hfun : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm x = fun _ : Fin 1 ↦ x := by
      ext i; simp [MeasurableEquiv.funUnique]
    rwa [mem_preimage, hfun]
  exact measure_mono_null (inter_subset_left.trans hpre) (by rw [hmp.measure_preimage_equiv, h1])

end KhintchineConvergent

/-! ### Divergent Direction of Khintchine's Theorem -/

section KhintchineDivergent

private lemma sum_totient_div_ge (N : ℕ) :
    (N : ℝ) / 2 ≤ ∑ d ∈ Finset.Icc 1 N, (Nat.totient d : ℝ) / (d : ℝ) := by
  have hsum_nat : ∀ n : ℕ, n * n ≤ 2 * ∑ q ∈ Finset.Icc 1 n, q := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega)]; nlinarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hswap : ∑ q ∈ Finset.Icc 1 N, q ≤ ∑ d ∈ Finset.Icc 1 N, (N / d) * Nat.totient d := by
    calc ∑ q ∈ Finset.Icc 1 N, q
        = ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors, Nat.totient d :=
          Finset.sum_congr rfl fun q _ ↦ (Nat.sum_totient q).symm
      _ = ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ q then Nat.totient d else 0 :=
          Finset.sum_congr rfl fun q hq ↦ by
            have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hqpos,
              (Nat.le_of_dvd hqpos hd).trans (Finset.mem_Icc.mp hq).2⟩, hd⟩,
              fun ⟨_, hd⟩ ↦ ⟨hd, hqpos.ne'⟩⟩
      _ = ∑ d ∈ Finset.Icc 1 N,
            ((Finset.Icc 1 N).filter (fun q ↦ d ∣ q)).card * Nat.totient d := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (N / d) * Nat.totient d := Finset.sum_le_sum fun d hd ↦
          Nat.mul_le_mul_right _ ((Finset.card_le_card (α := ℕ)
            (s := (Finset.Icc 1 N).filter (fun q ↦ d ∣ q))
            (t := (Finset.Icc 1 (N / d)).image (d * ·)) fun q hq ↦ by
            obtain ⟨hqI, k, rfl⟩ := Finset.mem_filter.mp hq
            have hq1 := (Finset.mem_Icc.mp hqI).1; have hd1 := (Finset.mem_Icc.mp hd).1
            exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by nlinarith,
              (Nat.le_div_iff_mul_le hd1).mpr
                (by rw [mul_comm]; exact (Finset.mem_Icc.mp hqI).2)⟩, rfl⟩).trans
            ((Finset.card_image_le (f := (d * ·))).trans (by simp [Nat.card_Icc])))
  have h12 : (N : ℝ) * N / 2 ≤ ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * Nat.totient d := by
    have hR : ((N * N : ℕ) : ℝ) ≤
        ((2 * ∑ d ∈ Finset.Icc 1 N, (N / d) * Nat.totient d : ℕ) : ℝ) := by
      exact_mod_cast (hsum_nat N).trans (Nat.mul_le_mul_left 2 hswap)
    push_cast at hR; linarith
  have h3 : ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * Nat.totient d ≤
      N * ∑ d ∈ Finset.Icc 1 N, (Nat.totient d : ℝ) / d := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d :=
      (le_div_iff₀ hdpos).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
    exact (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)).trans_eq (by ring)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; nlinarith

private lemma abel_sum_totient_mul_ge {g : ℕ → ℝ} (hg_nn : ∀ q, 1 ≤ q → 0 ≤ g q)
    (hg_anti : AntitoneOn g (Ici 1)) (N : ℕ) :
    (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 N, g q ≤
      ∑ q ∈ Finset.Icc 1 N, ((Nat.totient q : ℝ) / q) * g q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  let S : ℕ → ℝ := fun n ↦ ∑ q ∈ Finset.Icc 1 n, (Nat.totient q : ℝ) / q
  have hdiff : ∀ q ∈ Finset.Icc 1 N,
      ((Nat.totient q : ℝ) / q) * g q = (S q - S (q - 1)) * g q := fun q hq ↦ by
    have hq1 := (Finset.mem_Icc.mp hq).1; have hqeq : q = (q - 1) + 1 := by omega
    have hSq : S q = S (q - 1) + (Nat.totient q : ℝ) / q := by
      dsimp only [S]; conv_lhs => rw [hqeq]
      rw [Finset.sum_Icc_succ_top (by omega), ← hqeq]
    rw [hSq, add_sub_cancel_left]
  have hpart : ∀ (F a : ℕ → ℝ) (m : ℕ), F 0 = 0 →
      ∑ q ∈ Finset.Icc 1 m, (F q - F (q - 1)) * a q =
        ∑ q ∈ Finset.Icc 1 (m - 1), F q * (a q - a (q + 1)) + F m * a m := fun F a m hF0 ↦ by
    induction m with
    | zero => simp [hF0]
    | succ k ih =>
      rcases k with _ | k
      · simp [hF0]
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2), ih]
        simp only [Nat.add_one_sub_one]; rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]; ring
  have hlin : ∑ q ∈ Finset.Icc 1 N, ((q : ℝ) / 2 - ((q - 1 : ℕ) : ℝ) / 2) * g q =
      (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 N, g q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q hq ↦ by
      rw [Nat.cast_sub (Finset.mem_Icc.mp hq).1, Nat.cast_one]; ring
  rw [Finset.sum_congr rfl hdiff, hpart S g N (by simp [S]), ← hlin,
    hpart (fun n ↦ (n : ℝ) / 2) g N (by simp)]
  exact add_le_add (Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right (sum_totient_div_ge q)
      (sub_nonneg.mpr (hg_anti (mem_Ici.mpr (Finset.mem_Icc.mp hq).1)
        (mem_Ici.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)) (by omega))))
    (mul_le_mul_of_nonneg_right (sum_totient_div_ge N) (hg_nn N (by omega)))

private def coprimeFinset (q : ℕ) : Finset ℕ := (Finset.Ico 1 q).filter (fun a ↦ Nat.Coprime a q)

private lemma card_coprimeFinset {q : ℕ} (hq : 2 ≤ q) :
    (coprimeFinset q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]; dsimp only [coprimeFinset]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hlt⟩, hcop⟩ ↦ ⟨hlt, hcop.symm⟩, fun ⟨hlt, hcop⟩ ↦ ⟨⟨?_, hlt⟩, hcop.symm⟩⟩
  by_contra! ha0; rw [Nat.lt_one_iff.mp ha0, Nat.coprime_zero_right] at hcop; omega

private noncomputable def coprimeArcSet (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  ⋃ a ∈ coprimeFinset q, Ioo (((a : ℝ) - ψ q) / q) (((a : ℝ) + ψ q) / q)

private lemma coprimeArcSet_subset_Ioo {ψ : ℕ → ℝ} {q : ℕ} (hψ_le : ψ q ≤ 1 / 4) :
    coprimeArcSet ψ q ⊆ Ioo 0 1 := fun x hx ↦ by
  simp only [coprimeArcSet, mem_iUnion, exists_prop] at hx; obtain ⟨a, ha, h1, h2⟩ := hx
  obtain ⟨ha1, haq⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have ha1R : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haqR : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
  exact ⟨lt_trans (div_pos (by linarith) hq_pos) h1,
    lt_trans h2 ((div_lt_one hq_pos).mpr (by linarith))⟩

private lemma measurableSet_coprimeArcSet (ψ : ℕ → ℝ) (q : ℕ) :
    MeasurableSet (coprimeArcSet ψ q) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo

private lemma volume_coprimeArcSet {ψ : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q) (hψ_le : ψ q ≤ 1 / 4) :
    volume (coprimeArcSet ψ q) = ENNReal.ofReal (2 * ((Nat.totient q : ℝ) / q) * ψ q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hdisj : Set.PairwiseDisjoint (coprimeFinset q : Set ℕ)
      (fun a ↦ Ioo (((a : ℝ) - ψ q) / q) (((a : ℝ) + ψ q) / q)) := by
    intro a₁ _ a₂ _ hne; rw [Function.onFun, Set.disjoint_left]; rintro x ⟨h1l, h1r⟩ ⟨h2l, h2r⟩
    have hstep : ∀ {u v : ℕ}, u < v → ((u : ℝ) + ψ q) / q ≤ ((v : ℝ) - ψ q) / q :=
      fun {u v} hlt ↦
        div_le_div_of_nonneg_right (by
          have h1 : (u : ℝ) + 1 ≤ v := by exact_mod_cast hlt
          linarith) hq_pos.le
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> linarith [hstep hlt]
  have hterm : ∀ a ∈ coprimeFinset q, volume (Ioo (((a : ℝ) - ψ q) / q) (((a : ℝ) + ψ q) / q)) =
      ENNReal.ofReal (2 * ψ q / q) := fun _ _ ↦ by rw [Real.volume_Ioo]; congr 1; ring
  rw [coprimeArcSet, measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo,
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_coprimeFinset hq,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; ring

private def diffPairs (p q m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 p ×ˢ Finset.Ico 1 q).filter (fun ab ↦ ab.1 * q = ab.2 * p + Nat.gcd p q * m)

private lemma card_diffPairs_le {p q : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (diffPairs p q m).card ≤ Nat.gcd p q := by
  set g := Nat.gcd p q; set p' := p / g; set q' := q / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hp_eq : g * p' = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq_eq : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hp'_pos : 0 < p' := by nlinarith
  have hcop : Nat.Coprime p' q' := by simpa [p', q', g] using Nat.coprime_div_gcd_div_gcd hg_pos
  have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦ ab.1 / p') (diffPairs p q m : Set (ℕ × ℕ)) := by
    intro ab₁ h1 ab₂ h2 hdiv
    simp only [Finset.mem_coe, diffPairs, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hred : ∀ a b, a * q = b * p + g * m → a * q' = b * p' + m := fun a b heq ↦
      mul_left_cancel₀ hg_pos.ne' (by
        calc g * (a * q') = a * (g * q') := by ring
          _ = b * (g * p') + g * m := by rw [hq_eq, heq, hp_eq]
          _ = g * (b * p' + m) := by ring)
    have hred1 := hred ab₁.1 ab₁.2 h1.2; have hred2 := hred ab₂.1 ab₂.2 h2.2
    have hmod : ab₁.1 % p' = ab₂.1 % p' := Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one (by
      change (ab₁.1 * q') % p' = (ab₂.1 * q') % p'
      rw [hred1, hred2, add_comm (ab₁.2 * p') m, add_comm (ab₂.2 * p') m,
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right])
    have ha_eq : ab₁.1 = ab₂.1 := by
      rw [← Nat.div_add_mod ab₁.1 p', ← Nat.div_add_mod ab₂.1 p',
        show ab₁.1 / p' = ab₂.1 / p' from hdiv, hmod]
    exact Prod.ext ha_eq (mul_right_cancel₀ hp'_pos.ne'
      (Nat.add_right_cancel ((ha_eq ▸ hred1).symm.trans hred2)))
  have him : (diffPairs p q m).image (fun ab : ℕ × ℕ ↦ ab.1 / p') ⊆ Finset.range g :=
    fun k hk ↦ by
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hk
      simp only [diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hab
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hp'_pos]; linarith [hab.1.1.2, hp_eq]
  exact ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card him)).trans_eq
    (Finset.card_range g)

private lemma volume_coprimeArcSet_inter_le {ψ : ℕ → ℝ} {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p ≠ q) (hψp_nn : 0 ≤ ψ p) (hψq_nn : 0 ≤ ψ q) :
    (volume (coprimeArcSet ψ p ∩ coprimeArcSet ψ q)).toReal ≤ 8 * ψ p * ψ q := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  set g := Nat.gcd p q; set L := Nat.lcm p q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp_pos
  have hL_pos : 0 < L := Nat.lcm_pos hp_pos hq_pos
  have hgLR : (g : ℝ) * L = (p : ℝ) * q := by exact_mod_cast Nat.gcd_mul_lcm p q
  set ra : ℝ := ψ p / p; set rb : ℝ := ψ q / q
  have hra_nn : 0 ≤ ra := div_nonneg hψp_nn hpR.le
  have hrb_nn : 0 ≤ rb := div_nonneg hψq_nn hqR.le
  let I : ℕ → ℕ → Set ℝ := fun n a ↦ Ioo (((a : ℝ) - ψ n) / n) (((a : ℝ) + ψ n) / n)
  let K : ℕ := Nat.floor ((L : ℝ) * (ra + rb))
  let Phit : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 K).biUnion (fun m ↦ diffPairs p q m ∪ (diffPairs q p m).image Prod.swap)
  have hsub : coprimeArcSet ψ p ∩ coprimeArcSet ψ q ⊆ ⋃ ab ∈ Phit, (I p ab.1 ∩ I q ab.2) := by
    intro x ⟨hxp, hxq⟩
    simp only [coprimeArcSet, mem_iUnion, exists_prop] at hxp hxq
    obtain ⟨a, ha, hxa⟩ := hxp; obtain ⟨b, hb, hxb⟩ := hxq
    have ha_Ico := (Finset.mem_filter.mp ha).1; have hb_Ico := (Finset.mem_filter.mp hb).1
    have hne : a * q ≠ b * p := fun heq ↦ hpq (Nat.dvd_antisymm
      ((Finset.mem_filter.mp ha).2.symm.dvd_of_dvd_mul_left ⟨b, heq.trans (mul_comm _ _)⟩)
      ((Finset.mem_filter.mp hb).2.symm.dvd_of_dvd_mul_left ⟨a, heq.symm.trans (mul_comm _ _)⟩))
    have hdist_lt : |(a : ℝ) / p - (b : ℝ) / q| < ra + rb := by
      have hsubI : ∀ {n c : ℕ}, x ∈ I n c → |x - (c : ℝ) / n| < ψ n / n := fun h ↦ by
        rw [abs_sub_lt_iff]; have h1 := h.1; have h2 := h.2
        rw [sub_div] at h1; rw [add_div] at h2; constructor <;> linarith
      calc |(a : ℝ) / p - (b : ℝ) / q|
          = |(x - (b : ℝ) / q) - (x - (a : ℝ) / p)| := by congr 1; ring
        _ ≤ |x - (b : ℝ) / q| + |x - (a : ℝ) / p| := abs_sub _ _
        _ < ra + rb := by linarith [hsubI hxa, hsubI hxb]
    have hgp : g ∣ b * p := dvd_mul_of_dvd_right (Nat.gcd_dvd_left p q) b
    have hgq : g ∣ a * q := dvd_mul_of_dvd_right (Nat.gcd_dvd_right p q) a
    have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    have hm_bound : ∀ m : ℕ, 1 ≤ m → |(a : ℝ) * q - (b : ℝ) * p| = (g : ℝ) * m →
        m ∈ Finset.Icc 1 K := fun m hm1 habs ↦ by
      have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
      have heqR : |(a : ℝ) / p - (b : ℝ) / q| = (m : ℝ) / L := by
        rw [div_sub_div _ _ hpR.ne' hqR.ne', abs_div, abs_of_pos (mul_pos hpR hqR),
          mul_comm (p : ℝ) (b : ℝ), habs, ← hgLR]
        field_simp [hgR.ne', hLR.ne']
      exact Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor
        (by linarith [(div_lt_iff₀ hLR).mp (heqR ▸ hdist_lt)])⟩
    refine mem_iUnion₂.mpr ⟨(a, b), Finset.mem_biUnion.mpr ?_, hxa, hxb⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨m, hm⟩ := Nat.dvd_sub hgp hgq
      have heq : b * p = a * q + g * m := by rw [← hm, Nat.add_sub_of_le hlt.le]
      have hm1 : 1 ≤ m := by
        by_contra! h0; rw [Nat.lt_one_iff.mp h0, mul_zero, add_zero] at heq; exact hne heq.symm
      have habs : |(a : ℝ) * q - (b : ℝ) * p| = (g : ℝ) * m := by
        have hcast : (b : ℝ) * p = (a : ℝ) * q + (g : ℝ) * m := by exact_mod_cast heq
        rw [abs_sub_comm, show (b : ℝ) * p - (a : ℝ) * q = (g : ℝ) * m by linarith,
          abs_of_nonneg (by positivity)]
      exact ⟨m, hm_bound m hm1 habs, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb_Ico, ha_Ico⟩,
          by simpa [Nat.gcd_comm q p] using heq⟩, rfl⟩)⟩
    · obtain ⟨m, hm⟩ := Nat.dvd_sub hgq hgp
      have heq : a * q = b * p + g * m := by rw [← hm, Nat.add_sub_of_le hlt.le]
      have hm1 : 1 ≤ m := by
        by_contra! h0; rw [Nat.lt_one_iff.mp h0, mul_zero, add_zero] at heq; exact hne heq
      have habs : |(a : ℝ) * q - (b : ℝ) * p| = (g : ℝ) * m := by
        have hcast : (a : ℝ) * q = (b : ℝ) * p + (g : ℝ) * m := by exact_mod_cast heq
        rw [show (a : ℝ) * q - (b : ℝ) * p = (g : ℝ) * m by linarith,
          abs_of_nonneg (by positivity)]
      exact ⟨m, hm_bound m hm1 habs, Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_Ico, hb_Ico⟩, heq⟩)⟩
  have hcard : Phit.card ≤ 2 * g * K := by
    calc Phit.card ≤ ∑ m ∈ Finset.Icc 1 K,
            (diffPairs p q m ∪ (diffPairs q p m).image Prod.swap).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.Icc 1 K, (2 * g) := Finset.sum_le_sum fun m _ ↦
          (Finset.card_union_le _ _).trans (by
            have h1 := card_diffPairs_le (p := p) (q := q) hp_pos m
            have h2 := (Finset.card_image_le (f := Prod.swap)).trans
              (card_diffPairs_le (p := q) (q := p) hq_pos m)
            rw [Nat.gcd_comm q p] at h2; omega)
      _ = 2 * g * K := by simp [Nat.card_Icc, mul_comm]
  have hvol_le : volume (coprimeArcSet ψ p ∩ coprimeArcSet ψ q) ≤
      ENNReal.ofReal ((Phit.card : ℝ) * min (2 * ra) (2 * rb)) := by
    have hpair : ∀ ab ∈ Phit,
        volume (I p ab.1 ∩ I q ab.2) ≤ ENNReal.ofReal (min (2 * ra) (2 * rb)) := fun _ _ ↦ by
      rcases le_total ra rb with h | h
      · rw [min_eq_left (by linarith)]
        exact (measure_mono inter_subset_left).trans_eq
          (by rw [Real.volume_Ioo]; congr 1; dsimp [ra]; ring)
      · rw [min_eq_right (by linarith)]
        exact (measure_mono inter_subset_right).trans_eq
          (by rw [Real.volume_Ioo]; congr 1; dsimp [rb]; ring)
    exact ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
      ((Finset.sum_le_sum hpair).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]))
  have hmin_nn : 0 ≤ min (2 * ra) (2 * rb) := le_min (by positivity) (by positivity)
  have htoReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hmin_nn))
  have hK_le : (K : ℝ) ≤ (L : ℝ) * (ra + rb) := Nat.floor_le (by positivity)
  have hcardR : (Phit.card : ℝ) ≤ 2 * (g : ℝ) * (K : ℝ) := by exact_mod_cast hcard
  have hprod : (ra + rb) * min (2 * ra) (2 * rb) ≤ 4 * ra * rb := by
    rcases le_total ra rb with h | h <;>
      [rw [min_eq_left (by linarith)]; rw [min_eq_right (by linarith)]] <;> nlinarith
  calc (volume (coprimeArcSet ψ p ∩ coprimeArcSet ψ q)).toReal
      ≤ (Phit.card : ℝ) * min (2 * ra) (2 * rb) := htoReal
    _ ≤ (2 * (g : ℝ) * ((L : ℝ) * (ra + rb))) * min (2 * ra) (2 * rb) :=
        mul_le_mul_of_nonneg_right
          (hcardR.trans (mul_le_mul_of_nonneg_left hK_le (by positivity))) hmin_nn
    _ = 2 * ((p : ℝ) * q) * ((ra + rb) * min (2 * ra) (2 * rb)) := by
        rw [show 2 * (g : ℝ) * ((L : ℝ) * (ra + rb)) =
          2 * ((g : ℝ) * L) * (ra + rb) by ring, hgLR]; ring
    _ ≤ 2 * ((p : ℝ) * q) * (4 * ra * rb) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 8 * ψ p * ψ q := by dsimp only [ra, rb]; field_simp [hpR.ne', hqR.ne']; ring

private lemma chung_erdos_finset {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i)) (hsub : ∀ i ∈ s, A i ⊆ Ioo 0 1)
    {C : ℝ} (hC : 0 < C) (hS_pos : 0 < ∑ i ∈ s, (volume (A i)).toReal)
    (hM2 : ∑ i ∈ s, ∑ j ∈ s, (volume (A i ∩ A j)).toReal ≤
      C * (∑ i ∈ s, (volume (A i)).toReal) ^ 2) :
    (1 / C : ℝ) ≤ (volume (⋃ i ∈ s, A i)).toReal := by
  set U := ⋃ i ∈ s, A i; have hU_meas := Finset.measurableSet_biUnion s hmeas
  have hU_fin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (iUnion₂_subset hsub))
  have hA_fin : ∀ i ∈ s, volume (A i) ≠ ⊤ := fun i hi ↦
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (hsub i hi))
  let f : ℝ → ℝ := fun x ↦ ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) x
  have hf_int' : ∀ i ∈ s, Integrable ((A i).indicator (fun _ ↦ (1 : ℝ))) volume := fun i hi ↦
    (integrableOn_const (hA_fin i hi)).integrable_indicator (hmeas i hi)
  have hf_int : Integrable f volume := integrable_finsetSum s hf_int'
  have hI1 : ∫ x, f x = ∑ i ∈ s, (volume (A i)).toReal :=
    (integral_finsetSum s hf_int').trans (Finset.sum_congr rfl fun i hi ↦ by
      rw [integral_indicator_const _ (hmeas i hi), smul_eq_mul, mul_one, measureReal_def])
  have hf2_eq : ∀ x, f x ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
  have hAij_int : ∀ i ∈ s, ∀ j ∈ s,
      Integrable ((A i ∩ A j).indicator (fun _ ↦ (1 : ℝ))) volume := fun i hi j hj ↦
    (integrableOn_const
      (ne_top_of_le_ne_top (hA_fin i hi) (measure_mono inter_subset_left))).integrable_indicator
      ((hmeas i hi).inter (hmeas j hj))
  have hsq_int : Integrable (fun x ↦ f x ^ 2) volume := by
    simp_rw [hf2_eq]
    exact integrable_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hAij_int i hi j hj
  have hI2 : ∫ x, f x ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (volume (A i ∩ A j)).toReal := by
    simp_rw [hf2_eq]
    exact (integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦
      hAij_int i hi j hj).trans (Finset.sum_congr rfl fun i hi ↦
        (integral_finsetSum s fun j hj ↦ hAij_int i hi j hj).trans
          (Finset.sum_congr rfl fun j hj ↦ by
            rw [integral_indicator_const _ ((hmeas i hi).inter (hmeas j hj)), smul_eq_mul,
              mul_one, measureReal_def]))
  have hf_supp : ∀ x, x ∉ U → f x = 0 := fun x hx ↦ Finset.sum_eq_zero fun i hi ↦ by
    simp [show x ∉ A i from fun h ↦ hx (mem_iUnion₂.mpr ⟨i, hi, h⟩)]
  set S := ∑ i ∈ s, (volume (A i)).toReal; set t := C * S
  let h1 : ℝ → ℝ := fun x ↦ t ^ 2 * U.indicator (fun _ ↦ (1 : ℝ)) x
  let h2 : ℝ → ℝ := fun x ↦ 2 * t * f x
  have hlin1 : Integrable h1 volume :=
    ((integrableOn_const hU_fin).integrable_indicator hU_meas).const_mul (t ^ 2)
  have hlin2 : Integrable h2 volume := hf_int.const_mul (2 * t)
  have hg_nonneg : 0 ≤ ∫ x, (t * U.indicator (fun _ ↦ (1 : ℝ)) x - f x) ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg _
  have hg_int_eq : ∫ x, (t * U.indicator (fun _ ↦ (1 : ℝ)) x - f x) ^ 2 =
      t ^ 2 * (volume U).toReal - 2 * t * S +
        ∑ i ∈ s, ∑ j ∈ s, (volume (A i ∩ A j)).toReal := by
    rw [show (fun x ↦ (t * U.indicator (fun _ ↦ (1 : ℝ)) x - f x) ^ 2) =
      fun x ↦ (h1 - h2) x + f x ^ 2 from funext fun x ↦ by
        by_cases hx : x ∈ U <;> simp [Pi.sub_apply, h1, h2, hx, hf_supp]; ring,
      integral_add (hlin1.sub hlin2) hsq_int]
    change (∫ x, h1 x - h2 x) + ∫ x, f x ^ 2 = _
    rw [integral_sub hlin1 hlin2]
    dsimp only [h1, h2]
    rw [integral_const_mul, integral_const_mul, integral_indicator_const _ hU_meas,
      smul_eq_mul, mul_one, measureReal_def, hI1, hI2]
  have hCS2_pos : 0 < C ^ 2 * S ^ 2 := by positivity
  have : 0 ≤ C ^ 2 * S ^ 2 * (volume U).toReal - C * S ^ 2 := by
    have : t ^ 2 * (volume U).toReal - 2 * t * S + C * S ^ 2 ≥ 0 := by linarith
    dsimp only [t] at this; nlinarith
  rw [div_le_iff₀ hC]; nlinarith

private lemma limsup_coprimeArcSet_pos_measure {ψ : ℕ → ℝ}
    (hψ_pos : ∀ q, 1 ≤ q → 0 < ψ q) (hψ_le : ∀ q, 1 ≤ q → ψ q ≤ 1 / 4)
    (hψ_anti : AntitoneOn ψ (Ici 1)) (hψ_div : ¬ Summable (fun q : ℕ ↦ ψ (q + 1))) :
    (1 / 33 : ℝ≥0∞) ≤ volume (limsup (coprimeArcSet ψ) atTop) := by
  have hψ_nn : ∀ q, 1 ≤ q → 0 ≤ ψ q := fun q hq ↦ (hψ_pos q hq).le
  have hT_unbdd : ∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ q ∈ Finset.Icc 1 N, ψ q := fun B ↦ by
    by_contra! hbd; apply hψ_div
    refine summable_of_sum_range_le (fun k ↦ hψ_nn (k + 1) (by omega)) (c := max B 0) fun n ↦ ?_
    have hshift : ∑ k ∈ Finset.range n, ψ (k + 1) = ∑ q ∈ Finset.Icc 1 n, ψ q := by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    rw [hshift]; exact (hbd n).le.trans (le_max_left B 0)
  have htail_ge : ∀ M : ℕ, 2 ≤ M →
      (1 / 33 : ℝ≥0∞) ≤ volume (⋃ q ∈ Ici M, coprimeArcSet ψ q) := fun M hM ↦ by
    obtain ⟨N, hN⟩ := hT_unbdd (max (4 * (M : ℝ)) 4)
    have hN_ge : M ≤ N := by
      by_contra! hlt
      have hsum_le : ∑ q ∈ Finset.Icc 1 N, ψ q ≤ (N : ℝ) :=
        (Finset.sum_le_sum fun q hq ↦ (hψ_le q (Finset.mem_Icc.mp hq).1).trans
          (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by simp [Nat.card_Icc])
      have : (N : ℝ) < M := by exact_mod_cast hlt
      linarith [(le_max_left (4 * (M : ℝ)) 4).trans hN]
    set T := ∑ q ∈ Finset.Icc 1 N, ψ q; set s := Finset.Icc M N
    have hT_ge_M : 4 * (M : ℝ) ≤ T := (le_max_left _ _).trans hN
    have hT_ge_4 : 4 ≤ T := (le_max_right _ _).trans hN
    have hS_eq : ∑ q ∈ s, (volume (coprimeArcSet ψ q)).toReal =
        2 * ∑ q ∈ s, ((Nat.totient q : ℝ) / q) * ψ q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq2 : 2 ≤ q := le_trans hM (Finset.mem_Icc.mp hq).1
      have hqnn := hψ_nn q (by omega)
      rw [volume_coprimeArcSet hq2 (hψ_le q (by omega)), ENNReal.toReal_ofReal (by positivity)]
      ring
    have hhead_le : ∑ q ∈ Finset.Icc 1 (M - 1), ((Nat.totient q : ℝ) / q) * ψ q ≤ M := by
      have hsub : ∑ q ∈ Finset.Icc 1 (M - 1), ((Nat.totient q : ℝ) / q) * ψ q ≤
          ∑ _q ∈ Finset.Icc 1 (M - 1), (1 : ℝ) := Finset.sum_le_sum fun q hq ↦ by
        have hq1 := (Finset.mem_Icc.mp hq).1
        have htot : (Nat.totient q : ℝ) / q ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr hq1)]; exact_mod_cast Nat.totient_le q
        nlinarith [hψ_nn q hq1, hψ_le q hq1]
      exact hsub.trans ((by simp [Nat.card_Icc] :
        ∑ _q ∈ Finset.Icc 1 (M - 1), (1 : ℝ) = ((M - 1 : ℕ) : ℝ)).trans_le
        (by exact_mod_cast Nat.sub_le M 1))
    have hsplit_tot : ∑ q ∈ Finset.Icc 1 N, ((Nat.totient q : ℝ) / q) * ψ q =
        ∑ q ∈ Finset.Icc 1 (M - 1), ((Nat.totient q : ℝ) / q) * ψ q +
        ∑ q ∈ s, ((Nat.totient q : ℝ) / q) * ψ q := by
      rw [← Finset.sum_union]
      · congr 1; ext q; simp only [Finset.mem_Icc, Finset.mem_union, s]; omega
      · rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_Icc, s] at h1 h2; omega
    have habel := abel_sum_totient_mul_ge hψ_nn hψ_anti N
    set S := ∑ q ∈ s, (volume (coprimeArcSet ψ q)).toReal
    have hS_ge_T : (1 / 2 : ℝ) * T ≤ S := by rw [hS_eq]; linarith
    have hS_ge_2 : 2 ≤ S := by linarith
    have hM2 : ∑ p ∈ s, ∑ q ∈ s,
        (volume (coprimeArcSet ψ p ∩ coprimeArcSet ψ q)).toReal ≤ 33 * S ^ 2 := by
      have hdiag : ∑ p ∈ s, ∑ q ∈ s,
          (volume (coprimeArcSet ψ p ∩ coprimeArcSet ψ q)).toReal ≤
          S + ∑ p ∈ s, ∑ q ∈ s, (8 * ψ p * ψ q) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp2 : 2 ≤ p := le_trans hM (Finset.mem_Icc.mp hp).1
        rw [← Finset.add_sum_erase _ _ hp, inter_self]; refine add_le_add_right ?_ _
        refine (Finset.sum_le_sum fun q hq ↦ volume_coprimeArcSet_inter_le hp2
            (le_trans hM (Finset.mem_Icc.mp (Finset.mem_erase.mp hq).2).1)
            (Finset.mem_erase.mp hq).1.symm (hψ_nn p (by omega))
            (hψ_nn q (by have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hq).2).1; omega))).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p s) fun q hq _ ↦
            mul_nonneg (mul_nonneg (by norm_num) (hψ_nn p (by omega)))
              (hψ_nn q (by have := (Finset.mem_Icc.mp hq).1; omega)))
      have hprod_le : ∑ p ∈ s, ∑ q ∈ s, (8 * ψ p * ψ q) ≤ 8 * T ^ 2 := by
        have hfac : ∑ p ∈ s, ∑ q ∈ s, (8 * ψ p * ψ q) = 8 * (∑ q ∈ s, ψ q) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        have hs_le : ∑ q ∈ s, ψ q ≤ T := Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hq).1; omega,
            (Finset.mem_Icc.mp hq).2⟩) fun q hq _ ↦ hψ_nn q (Finset.mem_Icc.mp hq).1
        have hs_nn : 0 ≤ ∑ q ∈ s, ψ q :=
          Finset.sum_nonneg fun q hq ↦ hψ_nn q (by have := (Finset.mem_Icc.mp hq).1; omega)
        rw [hfac]; nlinarith
      nlinarith
    have hce := chung_erdos_finset s (coprimeArcSet ψ)
      (fun q _ ↦ measurableSet_coprimeArcSet ψ q)
      (fun q hq ↦ coprimeArcSet_subset_Ioo (hψ_le q (by have := (Finset.mem_Icc.mp hq).1; omega)))
      (by norm_num : (0 : ℝ) < 33) (by linarith) hM2
    have hfin_u : volume (⋃ q ∈ s, coprimeArcSet ψ q) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (iUnion₂_subset fun q hq ↦
        coprimeArcSet_subset_Ioo (hψ_le q (by have := (Finset.mem_Icc.mp hq).1; omega))))
    have h33 : (1 / 33 : ℝ≥0∞) = ENNReal.ofReal (1 / 33) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 33), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    exact (h33 ▸ ENNReal.ofReal_le_ofReal hce).trans ((ENNReal.ofReal_toReal hfin_u).trans_le
      (measure_mono (iUnion₂_mono' fun q hq ↦ ⟨q, (Finset.mem_Icc.mp hq).1, Subset.rfl⟩)))
  rw [show limsup (coprimeArcSet ψ) atTop = ⋂ M : ℕ, ⋃ q ≥ M, coprimeArcSet ψ q from by
    rw [limsup_eq_iInf_iSup_of_nat]; rfl]
  exact ge_of_tendsto (tendsto_measure_iInter_atTop
    (fun _ ↦ (MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_coprimeArcSet ψ _).nullMeasurableSet)
    (fun _ _ hM ↦ iUnion₂_mono' fun q hq ↦ ⟨q, hM.trans hq, Subset.rfl⟩)
    ⟨2, ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (iUnion₂_subset fun q hq ↦ coprimeArcSet_subset_Ioo (hψ_le q (by omega))))⟩)
    (eventually_atTop.mpr ⟨2, htail_ge⟩)

/-- Divergent Khintchine theorem on $[0, 1)$: if $\psi : \mathbb{N} \to (0, \infty)$ is positive
and non-increasing on $\{q \ge 1\}$ and $\sum_{q=1}^\infty \psi(q) = \infty$, then
$\lambda(\mathcal{W}(\psi) \cap [0, 1)) = 1$. -/
theorem theorem_khintchine_one {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 1 ≤ q → 0 < ψ q)
    (hψ_anti : AntitoneOn ψ (Ici 1)) (hψ_div : ¬ Summable (fun q : ℕ ↦ ψ (q + 1))) :
    volume (wellApproxSet ψ ∩ Ico 0 1) = 1 := by
  let ψ' : ℕ → ℝ := fun q ↦ min (ψ q) (1 / 4)
  have hψ'_pos : ∀ q, 1 ≤ q → 0 < ψ' q := fun q hq ↦ lt_min (hψ_pos q hq) (by norm_num)
  have hψ'_le : ∀ q, 1 ≤ q → ψ' q ≤ 1 / 4 := fun _ _ ↦ min_le_right _ _
  have hψ'_anti : AntitoneOn ψ' (Ici 1) := fun _ ha _ hb hab ↦
    min_le_min (hψ_anti ha hb hab) le_rfl
  have hψ'_div : ¬ Summable (fun q : ℕ ↦ ψ' (q + 1)) := fun hsum ↦ by
    by_cases hbig : ∀ q : ℕ, 1 ≤ q → 1 / 4 ≤ ψ q
    · rw [show (fun q : ℕ ↦ ψ' (q + 1)) = fun _ ↦ (1 / 4 : ℝ) from
        funext fun q ↦ min_eq_right (hbig (q + 1) (by omega))] at hsum
      exact (by norm_num : (1 / 4 : ℝ) ≠ 0)
        (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
    · push Not at hbig; obtain ⟨q₀, hq₀1, hq₀lt⟩ := hbig
      have hev : (fun q : ℕ ↦ ψ' (q + 1)) =ᶠ[atTop] (fun q : ℕ ↦ ψ (q + 1)) :=
        eventually_atTop.mpr ⟨q₀, fun q hq ↦ min_eq_left
          ((hψ_anti (mem_Ici.mpr hq₀1) (mem_Ici.mpr (by omega)) (by omega)).trans hq₀lt.le)⟩
      exact hψ_div (hsum.congr_cofinite (by simpa [Nat.cofinite_eq_atTop] using hev))
  let δ : ℕ → ℝ := fun q ↦ ψ' q / q
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun q : ℕ ↦ (1 / 4 : ℝ) / q)
      (eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)
      (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hψ'_pos q hq).le (Nat.cast_nonneg q))]
    exact div_le_div_of_nonneg_right (hψ'_le q hq) (Nat.cast_nonneg q)
  have hpos := limsup_coprimeArcSet_pos_measure hψ'_pos hψ'_le hψ'_anti hψ'_div
  have hsub_circle : limsup (coprimeArcSet ψ') atTop ⊆
      ((↑) : ℝ → UnitAddCircle) ⁻¹' addWellApproximable UnitAddCircle δ ∩ Ioc 0 1 := by
    intro x hx; rw [limsup_eq_iInf_iSup_of_nat] at hx
    have hx_forall : ∀ M : ℕ, ∃ q ≥ M, x ∈ coprimeArcSet ψ' q := fun M ↦ by
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (mem_iInter.mp hx M); exact ⟨q, hq, hxq⟩
    refine ⟨?_, by obtain ⟨q, hq2, hxq⟩ := hx_forall 2
                   have h := coprimeArcSet_subset_Ioo (hψ'_le q (by omega)) hxq
                   exact ⟨h.1, h.2.le⟩⟩
    rw [mem_preimage, UnitAddCircle.mem_addWellApproximable_iff,
      ← Nat.frequently_atTop_iff_infinite, frequently_atTop]
    intro N; obtain ⟨q, hq, hxq⟩ := hx_forall (max N 2)
    have hqN := (le_max_left N 2).trans hq; have hq2 := (le_max_right N 2).trans hq
    simp only [coprimeArcSet, mem_iUnion, exists_prop] at hxq; obtain ⟨a, ha, h1, h2⟩ := hxq
    refine ⟨q, hqN, a, (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2,
      (Finset.mem_filter.mp ha).2, ?_⟩
    have hdist_lt : |x - (a : ℝ) / q| < ψ' q / q := by
      rw [abs_sub_lt_iff]; rw [sub_div] at h1; rw [add_div] at h2; constructor <;> linarith
    have hnorm_le : ‖(x : UnitAddCircle) - ↑((a : ℝ) / q)‖ ≤ |x - (a : ℝ) / q| := by
      rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, ← Real.distInt_def]
      simpa using Real.distInt_le_abs_sub_int (x - (a : ℝ) / q) 0
    exact lt_of_le_of_lt hnorm_le hdist_lt
  have hE_meas : MeasurableSet (addWellApproximable UnitAddCircle δ) :=
    MeasurableSet.measurableSet_blimsup fun _ _ ↦ isOpen_thickening.measurableSet
  have hE_pos : 0 < volume (addWellApproximable UnitAddCircle δ) := by
    rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hE_meas, zero_add]
    exact (by norm_num : (0 : ℝ≥0∞) < 1 / 33).trans_le (hpos.trans (measure_mono hsub_circle))
  have hE_ae : ∀ᵐ y : UnitAddCircle, y ∈ addWellApproximable UnitAddCircle δ := by
    rcases AddCircle.addWellApproximable_ae_empty_or_univ (T := (1 : ℝ)) δ hδ_tendsto with h | h
    · exfalso; have h1 := ae_iff.mp h
      rw [show {a : UnitAddCircle | ¬ a ∉ addWellApproximable UnitAddCircle δ} =
        addWellApproximable UnitAddCircle δ by ext a; simp] at h1
      exact hE_pos.ne' h1
    · exact h
  have hE_vol : volume (addWellApproximable UnitAddCircle δ) = 1 := by
    have hcompl : volume (addWellApproximable UnitAddCircle δ)ᶜ = 0 := by rwa [ae_iff] at hE_ae
    have htot := measure_add_measure_compl hE_meas (μ := (volume : Measure UnitAddCircle))
    rwa [hcompl, add_zero, UnitAddCircle.measure_univ] at htot
  have hpre_sub : ((↑) : ℝ → UnitAddCircle) ⁻¹' addWellApproximable UnitAddCircle δ ⊆
      wellApproxSet ψ := fun x hx ↦ by
    rw [mem_preimage, UnitAddCircle.mem_addWellApproximable_iff,
      ← Nat.frequently_atTop_iff_infinite] at hx
    rw [mem_wellApproxSet]
    refine hx.mono fun q ⟨a, ha_lt, _, hnorm⟩ ↦ ?_
    have hq_pos : 0 < q := pos_of_gt ha_lt; have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, ← Real.distInt_def] at hnorm
    have hdist_le : Real.distInt ((q : ℝ) * x) ≤ (q : ℝ) * Real.distInt (x - (a : ℝ) / q) := by
      have h := distInt_nat_mul_le q (x - (a : ℝ) / q)
      rwa [show (q : ℝ) * (x - (a : ℝ) / q) = (q : ℝ) * x - ((a : ℤ) : ℝ) by
        push_cast; field_simp [hqR.ne'], Real.distInt_sub_intCast] at h
    exact ⟨hq_pos, (lt_of_le_of_lt hdist_le ((mul_lt_mul_of_pos_left hnorm hqR).trans_eq
      (mul_div_cancel₀ _ hqR.ne'))).trans_le (min_le_left _ _)⟩
  have hIoc_eq : volume (wellApproxSet ψ ∩ Ioc 0 1) = 1 :=
    le_antisymm ((measure_mono inter_subset_right).trans_eq (by simp [Real.volume_Ioc])) (by
      rw [← hE_vol, AddCircle.add_projection_respects_measure (1 : ℝ) 0 hE_meas, zero_add]
      exact measure_mono (inter_subset_inter_left _ hpre_sub))
  have hIco_ae : Ico (0 : ℝ) 1 =ᵐ[volume] Ioc (0 : ℝ) 1 := Ico_ae_eq_Ioc
  have h_ae : wellApproxSet ψ ∩ Ico 0 1 =ᵐ[volume] wellApproxSet ψ ∩ Ioc 0 1 := by
    filter_upwards [hIco_ae] with x hx
    exact and_congr_right fun _ ↦ hx
  rw [measure_congr h_ae, hIoc_eq]

section KhintchineDichotomy

/-- Khintchine's metric theorem on $[0, 1)$: for any positive non-increasing function
$\psi : \mathbb{N} \to (0, \infty)$ on $\{q \ge 1\}$, $\lambda(\mathcal{W}(\psi) \cap [0, 1))$
equals $0$ if $\sum_{q=1}^\infty \psi(q) < \infty$ and $1$ if
$\sum_{q=1}^\infty \psi(q) = \infty$. -/
theorem theorem_khintchine {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 1 ≤ q → 0 < ψ q)
    (hψ_anti : AntitoneOn ψ (Ici 1)) [Decidable (Summable (fun q : ℕ ↦ ψ (q + 1)))] :
    volume (wellApproxSet ψ ∩ Ico 0 1) = if Summable (fun q : ℕ ↦ ψ (q + 1)) then 0 else 1 := by
  split_ifs with hsum
  · exact theorem_khintchine_zero (fun q hq ↦ (hψ_pos q hq).le) hsum
  · exact theorem_khintchine_one hψ_pos hψ_anti hsum

end KhintchineDichotomy
end KhintchineDivergent

/-! ### Jarník–Besicovitch Theorem -/
section JarnikBesicovitch

/-- Jarník–Besicovitch theorem: for every $\tau \ge 1$,
$\dim_{\mathrm{H}} \mathcal{W}(\tau) = \frac{2}{\tau + 1}$. -/
theorem theorem_jarnik_besicovitch {τ : ℝ} (hτ : 1 ≤ τ) :
    dimH (wellApproxRpow τ) = ENNReal.ofReal (2 / (τ + 1)) := by
  let S : ℝ → Set ℝ := fun s ↦
    {x : ℝ | ∃ᶠ q : ℕ in atTop, 0 < q ∧ ∃ a : ℤ, |(q : ℝ) * x - a| ≤ (q : ℝ) ^ (-s)}
  have hupper : dimH (wellApproxRpow τ) ≤ ENNReal.ofReal (2 / (τ + 1)) :=
    (dimH_mono fun x hx ↦ (mem_wellApproxRpow.mp hx).mono fun q ⟨hq, hlt⟩ ↦
      ⟨hq, round ((q : ℝ) * x), by simpa [Real.distInt_def] using hlt.le⟩).trans_eq
      (TauCeti.dimH_psiApproximableSet_fin_one_rpow_neg hτ)
  have hlower_each : ∀ τ' : ℝ, τ < τ' →
      ENNReal.ofReal (2 / (τ' + 1)) ≤ dimH (wellApproxRpow τ) := fun τ' hτ' ↦ by
    have hsub : S τ' ⊆ wellApproxRpow τ := fun x hx ↦ by
      rw [mem_wellApproxRpow]
      refine (hx.and_eventually (eventually_ge_atTop 2)).mono fun q ⟨⟨hq, a, ha⟩, hq2⟩ ↦ ⟨hq, ?_⟩
      have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
      exact (Real.distInt_le_abs_sub_int ((q : ℝ) * x) a).trans_lt
        (ha.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hq_gt (neg_lt_neg hτ')))
    exact (TauCeti.dimH_psiApproximableSet_fin_one_rpow_neg (hτ.trans hτ'.le)).symm.trans_le
      (dimH_mono hsub)
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 / ((τ + 1 / ((n : ℝ) + 1)) + 1)))
      atTop (𝓝 (ENNReal.ofReal (2 / (τ + 1)))) := by
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div ?_ (by linarith))
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.add h1).add tendsto_const_nhds
  exact le_antisymm hupper (le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
    hlower_each (τ + 1 / ((n : ℝ) + 1)) (lt_add_of_pos_right τ (by positivity))))

end JarnikBesicovitch

/-! ### Disjointness with $\Bad$, $\Psi \equiv 1$ Reduction, and Equality-Radius Game -/
section Remarks

/-- For $\tau > 1$, $\mathcal{W}(\tau) \cap \Bad = \emptyset$. -/
theorem wellApproxRpow_inter_badSet_eq_empty {τ : ℝ} (hτ : 1 < τ) :
    wellApproxRpow τ ∩ badSet = ∅ := by
  ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]; intro hxW hxB
  rw [mem_wellApproxRpow] at hxW; obtain ⟨c, hc_pos, hc⟩ := mem_badSet.mp hxB
  have hlim : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 - τ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (show 0 < τ - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop).congr fun q ↦ by simp only [comp_apply]; congr 1; ring
  obtain ⟨q, ⟨hq, hlt⟩, hqc⟩ := (hxW.and_eventually (hlim.eventually (gt_mem_nhds hc_pos))).exists
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h2 : (q : ℝ) * Real.distInt ((q : ℝ) * x) < (q : ℝ) ^ (1 - τ) :=
    (mul_lt_mul_of_pos_left hlt hqR).trans_eq
      (by rw [sub_eq_add_neg, Real.rpow_add hqR, Real.rpow_one])
  linarith [hc q hq]

/-- When $\Psi \equiv 1$, $\Psi$-rapidness reduces to $\liminf_{n \to \infty} \alpha_n = 0$
in $\overline{\mathbb{R}}$. -/
theorem isPsiRapidPlay_const_one_iff {X : Type*} (B : ℕ → BobMove X) :
    IsPsiRapidPlay (fun _ ↦ (1 : ℝ)) B ↔
      Filter.liminf (fun n : ℕ ↦ ((B n).alpha : EReal)) atTop = 0 := by
  simp [isPsiRapidPlay_iff]

/-- Equality-radius legality of Bob's stage-$(n + 1)$ reply $B_{n+1}$ to $A_n$ in the ordinary
$\Psi$-rapid game: $\rho_{n+1} = \beta \rho'_n$. -/
def IsOrdinaryLegalBobNext {X : Type*} [PseudoMetricSpace X] (α β : ℝ) (am : AliceMove X)
    (bm' : BobMove X) : Prop :=
  bm'.toSet ⊆ am.toSet ∧ bm'.radius = β * am.radius ∧ 0 < bm'.radius ∧
    0 < bm'.alpha ∧ bm'.alpha < α

/-- Unfolding equivalence for `IsOrdinaryLegalBobNext`. -/
@[simp, grind =]
theorem isOrdinaryLegalBobNext_iff {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {am : AliceMove X}
    {bm' : BobMove X} :
    IsOrdinaryLegalBobNext α β am bm' ↔ bm'.toSet ⊆ am.toSet ∧ bm'.radius = β * am.radius ∧
      0 < bm'.radius ∧ 0 < bm'.alpha ∧ bm'.alpha < α := Iff.rfl

/-- Every equality-radius legal reply by Bob is legal in the strong game. -/
theorem IsOrdinaryLegalBobNext.to_strong {X : Type*} [PseudoMetricSpace X] {α β : ℝ}
    {am : AliceMove X} {bm' : BobMove X} (h : IsOrdinaryLegalBobNext α β am bm') :
    IsLegalBobNext α β am bm' :=
  isLegalBobNext_iff.mpr ⟨h.1, h.2.1.symm.le, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Full legality of an infinite play $(B_n, A_n)_{n \ge 0}$ in the ordinary game on $I_0$. -/
def IsOrdinaryLegalPlay {X : Type*} [PseudoMetricSpace X] (α β : ℝ) (I₀ : Set X)
    (B : ℕ → BobMove X) (A : ℕ → AliceMove X) : Prop :=
  IsLegalBobInit α I₀ (B 0) ∧ (∀ n : ℕ, IsLegalAliceStep (B n) (A n)) ∧
    (∀ n : ℕ, IsOrdinaryLegalBobNext α β (A n) (B (n + 1)))

/-- Unfolding equivalence for `IsOrdinaryLegalPlay`. -/
theorem isOrdinaryLegalPlay_iff {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {I₀ : Set X}
    {B : ℕ → BobMove X} {A : ℕ → AliceMove X} :
    IsOrdinaryLegalPlay α β I₀ B A ↔ IsLegalBobInit α I₀ (B 0) ∧
      (∀ n : ℕ, IsLegalAliceStep (B n) (A n)) ∧
      (∀ n : ℕ, IsOrdinaryLegalBobNext α β (A n) (B (n + 1))) := Iff.rfl

/-- Every legal play in the ordinary game is a legal play in the strong game. -/
theorem IsOrdinaryLegalPlay.to_strong {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {I₀ : Set X}
    {B : ℕ → BobMove X} {A : ℕ → AliceMove X} (h : IsOrdinaryLegalPlay α β I₀ B A) :
    IsLegalPlay α β I₀ B A := isLegalPlay_iff.mpr ⟨h.1, h.2.1, fun n ↦ (h.2.2 n).to_strong⟩

/-- Legality of an Alice strategy in the ordinary (equality-radius) game on $I_0$. -/
def IsOrdinaryLegalAliceStrategy {X : Type*} [PseudoMetricSpace X] (α β : ℝ) (I₀ : Set X)
    (σ : AliceStrategy X) : Prop :=
  ∀ (n : ℕ) (B : Fin (n + 1) → BobMove X) (A : Fin n → AliceMove X),
    IsLegalBobInit α I₀ (B 0) → (∀ k : Fin n, IsLegalAliceStep (B k.castSucc) (A k)) →
    (∀ k : Fin n, IsOrdinaryLegalBobNext α β (A k) (B k.succ)) →
    IsLegalAliceStep (B (Fin.last n)) (σ n B A)

/-- Unfolding equivalence for `IsOrdinaryLegalAliceStrategy`. -/
theorem isOrdinaryLegalAliceStrategy_iff {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {I₀ : Set X}
    {σ : AliceStrategy X} :
    IsOrdinaryLegalAliceStrategy α β I₀ σ ↔
      ∀ (n : ℕ) (B : Fin (n + 1) → BobMove X) (A : Fin n → AliceMove X),
        IsLegalBobInit α I₀ (B 0) → (∀ k : Fin n, IsLegalAliceStep (B k.castSucc) (A k)) →
        (∀ k : Fin n, IsOrdinaryLegalBobNext α β (A k) (B k.succ)) →
        IsLegalAliceStep (B (Fin.last n)) (σ n B A) := Iff.rfl

/-- A target set $S \subseteq X$ is ordinary $(\Psi, \alpha, \beta)$-rapid winning on $I_0$. -/
def IsOrdinaryPsiRapidWinningOn {X : Type*} [MetricSpace X] (Ψ : ℝ → ℝ) (α β : ℝ)
    (I₀ : Set X) (S : Set X) : Prop :=
  ∃ σ : AliceStrategy X, IsOrdinaryLegalAliceStrategy α β I₀ σ ∧
    ∀ B : ℕ → BobMove X, IsOrdinaryLegalPlay α β I₀ B (aliceMovesOfSeq σ B) → AliceWinsPlay Ψ S B

/-- Unfolding equivalence for `IsOrdinaryPsiRapidWinningOn`. -/
theorem isOrdinaryPsiRapidWinningOn_iff {X : Type*} [MetricSpace X] {Ψ : ℝ → ℝ} {α β : ℝ}
    {I₀ S : Set X} :
    IsOrdinaryPsiRapidWinningOn Ψ α β I₀ S ↔
      ∃ σ : AliceStrategy X, IsOrdinaryLegalAliceStrategy α β I₀ σ ∧
        ∀ B : ℕ → BobMove X,
          IsOrdinaryLegalPlay α β I₀ B (aliceMovesOfSeq σ B) → AliceWinsPlay Ψ S B := Iff.rfl

/-- A target set $S \subseteq X$ is ordinary $\Psi$-rapid winning on $I_0$. -/
def IsEventuallyOrdinaryPsiRapidWinningOn {X : Type*} [MetricSpace X] (Ψ : ℝ → ℝ)
    (I₀ : Set X) (S : Set X) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, 0 < β → β < β₀ → IsOrdinaryPsiRapidWinningOn Ψ α β I₀ S

/-- Unfolding equivalence for `IsEventuallyOrdinaryPsiRapidWinningOn`. -/
theorem isEventuallyOrdinaryPsiRapidWinningOn_iff {X : Type*} [MetricSpace X] {Ψ : ℝ → ℝ}
    {I₀ S : Set X} :
    IsEventuallyOrdinaryPsiRapidWinningOn Ψ I₀ S ↔
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
        ∀ β : ℝ, 0 < β → β < β₀ → IsOrdinaryPsiRapidWinningOn Ψ α β I₀ S := Iff.rfl

/-- Strong $(\Psi, \alpha, \beta)$-rapid winning implies ordinary $(\Psi, \alpha, \beta)$-rapid
winning. -/
theorem IsStrongPsiRapidWinningOn.to_ordinary {X : Type*} [MetricSpace X] {Ψ : ℝ → ℝ} {α β : ℝ}
    {I₀ S : Set X} (h : IsStrongPsiRapidWinningOn Ψ α β I₀ S) :
    IsOrdinaryPsiRapidWinningOn Ψ α β I₀ S := by
  obtain ⟨σ, hσ_leg, hσ_win⟩ := isStrongPsiRapidWinningOn_iff.mp h
  refine isOrdinaryPsiRapidWinningOn_iff.mpr ⟨σ, ?_, fun B hB ↦ hσ_win B hB.to_strong⟩
  exact isOrdinaryLegalAliceStrategy_iff.mpr fun n B A h0 hA hB ↦
    (isLegalAliceStrategy_iff.mp hσ_leg) n B A h0 hA fun k ↦ (hB k).to_strong

/-- Strong $\Psi$-rapid winning implies ordinary $\Psi$-rapid winning. -/
theorem IsEventuallyStrongPsiRapidWinningOn.to_ordinary {X : Type*} [MetricSpace X] {Ψ : ℝ → ℝ}
    {I₀ S : Set X} (h : IsEventuallyStrongPsiRapidWinningOn Ψ I₀ S) :
    IsEventuallyOrdinaryPsiRapidWinningOn Ψ I₀ S := by
  obtain ⟨α, hα0, hα1, β₀, hβ₀, hwin⟩ := isEventuallyStrongPsiRapidWinningOn_iff.mp h
  exact isEventuallyOrdinaryPsiRapidWinningOn_iff.mpr
    ⟨α, hα0, hα1, β₀, hβ₀, fun β hβ0 hβ1 ↦ (hwin β hβ0 hβ1).to_ordinary⟩

end Remarks

/-! ### Arithmetic Obstructions for Reversed Inhomogeneous Shifts -/
section ArithmeticObstructions

/-- Arithmetic obstruction for reversed real shifts: if $\gamma_j - k \gamma_0 \in \mathbb{Z}$
with $k \ge 1$ and $q \psi(q) \to 0$, then
$W^{\gamma_0}(\psi) \cap \Bad^{\gamma_j} = \emptyset$. -/
theorem inhomWellApproxSet_inter_inhomBadSet_eq_empty {γ₀ γ_j : ℝ} {ψ : ℕ → ℝ} {k : ℕ}
    (hk : 1 ≤ k) {m : ℤ} (hrel : γ_j - (k : ℝ) * γ₀ = (m : ℝ))
    (hlim : Tendsto (fun q : ℕ ↦ (q : ℝ) * ψ q) atTop (𝓝 0)) :
    inhomWellApproxSet γ₀ ψ ∩ inhomBadSet γ_j = ∅ := by
  ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]; intro hxW hxB
  rw [mem_inhomWellApproxSet] at hxW; obtain ⟨c, hc_pos, hc⟩ := mem_inhomBadSet.mp hxB
  obtain ⟨q, ⟨hq, hlt⟩, hqc⟩ := (hxW.and_eventually
    ((by simpa using hlim.const_mul ((k : ℝ) ^ 2) :
      Tendsto (fun q : ℕ ↦ (k : ℝ) ^ 2 * ((q : ℝ) * ψ q)) atTop (𝓝 0)).eventually
      (gt_mem_nhds hc_pos))).exists
  have hshift : ((k * q : ℕ) : ℝ) * x - γ_j = (k : ℝ) * ((q : ℝ) * x - γ₀) - (m : ℝ) := by
    push_cast; linarith
  have hdist : Real.distInt (((k * q : ℕ) : ℝ) * x - γ_j) ≤
      (k : ℝ) * Real.distInt ((q : ℝ) * x - γ₀) := by
    rw [hshift, Real.distInt_sub_intCast]; exact distInt_nat_mul_le k _
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2 : ((k * q : ℕ) : ℝ) * Real.distInt (((k * q : ℕ) : ℝ) * x - γ_j) <
      (k : ℝ) ^ 2 * ((q : ℝ) * ψ q) :=
    (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hkR) (by positivity)).trans_eq
        (by push_cast; ring))
  linarith [hc (k * q) (Nat.mul_pos hk hq)]

/-- Arithmetic obstruction for reversed circle shifts: if $\gamma_j = k \gamma_0$ in
$\mathbb{R}/\mathbb{Z}$ with $k \ge 1$ and $q \psi(q) \to 0$, then
$W^{\gamma_0}(\psi) \cap \Bad^{\gamma_j} = \emptyset$. -/
theorem inhomWellApproxCircleSet_inter_inhomBadCircleSet_eq_empty {γ₀ γ_j : UnitAddCircle}
    {ψ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hrel : γ_j = k • γ₀)
    (hlim : Tendsto (fun q : ℕ ↦ (q : ℝ) * ψ q) atTop (𝓝 0)) :
    inhomWellApproxCircleSet γ₀ ψ ∩ inhomBadCircleSet γ_j = ∅ := by
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective γ₀
  obtain ⟨r_j, rfl⟩ := QuotientAddGroup.mk_surjective γ_j
  rw [inhomWellApproxCircleSet_coe, inhomBadCircleSet_coe]
  have hrel' : (r_j : UnitAddCircle) = (((k : ℝ) * r₀ : ℝ) : UnitAddCircle) := by
    simpa [nsmul_eq_mul] using hrel
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hrel'.symm)
  have hm' : r_j - (k : ℝ) * r₀ = (m : ℝ) := by
    have : (m : ℝ) = -((k : ℝ) * r₀) + r_j := by simpa [zsmul_eq_mul] using hm
    linarith
  exact inhomWellApproxSet_inter_inhomBadSet_eq_empty hk hm' hlim

/-- Rational specialization: for $\gamma_0 \in \mathbb{Q}$ and $\tau > 1$,
$W^{\gamma_0}(\tau) \cap \Bad = \emptyset$. -/
theorem inhomWellApproxRpow_rat_inter_badSet_eq_empty {r : ℚ} {τ : ℝ} (hτ : 1 < τ) :
    inhomWellApproxRpow (r : ℝ) τ ∩ badSet = ∅ := by
  rw [inhomWellApproxRpow_def, ← inhomBadSet_zero]
  have hrel : (0 : ℝ) - (r.den : ℝ) * (r : ℝ) = ((-r.num : ℤ) : ℝ) := by
    have hq : (r : ℝ) = (r.num : ℝ) / r.den := by exact_mod_cast r.num_div_den.symm
    rw [hq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.pos.ne')]; push_cast; ring
  have hlim : Tendsto (fun q : ℕ ↦ (q : ℝ) * (q : ℝ) ^ (-τ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (-(τ - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < τ - 1 by linarith)).comp tendsto_natCast_atTop_atTop
    refine hpow.congr' (eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    dsimp only; rw [show -(τ - 1) = (1 : ℝ) + (-τ) by ring, Real.rpow_add hqR, Real.rpow_one]
  exact inhomWellApproxSet_inter_inhomBadSet_eq_empty r.pos hrel hlim

end ArithmeticObstructions
end Papers.arxiv_2608_25349
